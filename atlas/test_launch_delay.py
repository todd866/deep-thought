import unittest

CYCLE_LEN = 512
PULSES = frozenset(1 << k for k in range(9))  # 1, 2, 4, ..., 256


def allowed_launches(d):
    return (0, 2) if d <= 2 else (0,)


def nearest_launch(phase, launches):
    for wait in range(4):
        launch_phase = (phase + wait) % 4
        if launch_phase in launches:
            return launch_phase, wait
    raise ValueError("No allowed launch phase")


def build_system(d):
    launches = allowed_launches(d)
    m = (CYCLE_LEN // 4) * len(launches)
    raw_to_state = {}
    state_to_raw = {}

    for phase in range(4):
        launch_phase, wait = nearest_launch(phase, launches)
        zero_raw = (launch_phase, (-wait) % CYCLE_LEN)
        phase_raws = [
            (L, t)
            for L in launches
            for t in range(CYCLE_LEN)
            if (L + t) % 4 == phase
        ]
        ordered = [zero_raw] + [raw for raw in phase_raws if raw != zero_raw]
        for slot, raw in enumerate(ordered):
            state = (phase, slot)
            raw_to_state[raw] = state
            state_to_raw[state] = raw

    step = {
        state: raw_to_state[(L, (t + 1) % CYCLE_LEN)]
        for state, (L, t) in state_to_raw.items()
    }
    output = {state: int(t in PULSES) for state, (_, t) in state_to_raw.items()}
    launch_flag = {state: (t == 0) for state, (_, t) in state_to_raw.items()}
    return launches, m, step, output, launch_flag


class TestReversiblePhaseCue(unittest.TestCase):
    def test_wait_budgets(self):
        for d in (1, 2, 3):
            with self.subTest(D=d):
                launches, m, step, output, launch_flag = build_system(d)
                self.assertEqual(m, 128 * len(launches))

                states = {(p, h) for p in range(4) for h in range(m)}
                self.assertEqual(len(states), 4 * m)
                self.assertEqual(set(step.keys()), states)
                self.assertEqual(set(step.values()), states)
                for (p, _), (np, _) in step.items():
                    self.assertEqual(np, (p + 1) % 4)

                # Disjoint 512-cycles, one per allowed launch phase.
                seen = set()
                cycle_lengths = []
                cycle_launches = []
                for start in states:
                    if start in seen:
                        continue
                    cur = start
                    length = 0
                    found_launches = []
                    while cur not in seen:
                        seen.add(cur)
                        if launch_flag[cur]:
                            found_launches.append(cur[0])
                        cur = step[cur]
                        length += 1
                    self.assertEqual(cur, start)
                    self.assertEqual(len(found_launches), 1)
                    cycle_lengths.append(length)
                    cycle_launches.append(found_launches[0])
                self.assertEqual(cycle_lengths, [CYCLE_LEN] * len(launches))
                self.assertEqual(sorted(cycle_launches), list(launches))

                # Slot-zero trajectories, silence before launch, 512 outputs, decoding.
                decoded = {}
                for p0 in range(4):
                    exp_launch, exp_wait = nearest_launch(p0, launches)
                    self.assertLessEqual(exp_wait, d)

                    s = (p0, 0)
                    for _ in range(exp_wait):
                        self.assertFalse(launch_flag[s])
                        self.assertEqual(output[s], 0)
                        s = step[s]

                    self.assertTrue(launch_flag[s])
                    self.assertEqual(s[0], exp_launch)
                    launch_state = s

                    for t in range(CYCLE_LEN):
                        self.assertEqual(launch_flag[s], t == 0)
                        self.assertEqual(output[s], int(t in PULSES))
                        s = step[s]
                    self.assertEqual(s, launch_state)

                    key = (launch_state, exp_wait)
                    self.assertNotIn(key, decoded)
                    decoded[key] = p0
                    self.assertEqual((launch_state[0] - exp_wait) % 4, p0)

                self.assertEqual(len(decoded), 4)



class TestDelayAccounting(unittest.TestCase):
    def test_all_short_permutations_and_delay_assignments(self):
        from itertools import permutations, product

        for update in permutations(range(4)):
            for waits in product(range(4), repeat=4):
                launches = []
                for origin, wait in enumerate(waits):
                    z = origin
                    for _ in range(wait):
                        z = update[z]
                    launches.append(z)
                self.assertEqual(len(set(zip(launches, waits))), 4)
                self.assertGreaterEqual(len(set(launches)) * (1 + max(waits)), 4)
                if len(set(launches)) == 1:
                    self.assertEqual(set(waits), set(range(4)))

    def test_immediate_with_recovery(self):
        for origin in range(4):
            phase, sender = origin, 0
            for t in range(512):
                self.assertEqual(phase, (origin + t) % 4)
                pulse = sender > 0 and (sender & (sender - 1)) == 0
                self.assertEqual(pulse, t > 0 and (t & (t - 1)) == 0)
                phase = (phase + 1) % 4
                sender = (sender + 1) % 511


if __name__ == "__main__":
    unittest.main()
