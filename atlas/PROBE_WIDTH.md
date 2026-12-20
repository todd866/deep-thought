# Three symbols, unbounded controller memory

In the [three-symbol detector](PROBE_THREE.md), a measurement can trigger
an alarm or return one of two signs. At error bound 0.101 and with d ≥ 2
readings, full capacity is N = 60 + 49(d−2) possible pulse locations.

**Any successful tree using this fixed quantizer at full capacity must
have at least ⌈N/60⌉ distinct two-reading continuations.** If a controller
chooses its remaining policy using only a finite internal state, that
state needs at least this many possible values just before the last two
readings. Past observations held elsewhere count towards this memory.

| Readings | Sites at capacity | Minimum states implied | Minimum bits implied |
| ---: | ---: | ---: | ---: |
| 22 | 1,040 | 18 | 5 |
| 102 | 4,960 | 83 | 7 |
| 1,002 | 49,060 | 818 | 10 |

These are lower bounds. The theorem does not assert that the state counts
are attainable. Both signs can occur at each step under silence. Thus
every continuing path in the decision tree is available to the adversary.

## Why the error bound matters

Both 0.100 and 0.101 give the same capacity at every horizon. We use
0.101 because 98 × 0.101² ≤ 1 < 99 × 0.101². The second inequality would
fail at 0.100. The memory conclusion is proved here at 0.101.

With K+49 candidates and K places available in each next branch, the
two branches together must omit at least 98 site memberships. Omitting
one membership costs at least 0.101² in squared weight, since a weaker
signal can yield either sign. Omitting both for one site requires a
weight above 0.202 in magnitude. That would consume more than the
remaining budget. Therefore both branches are full and their union
covers every candidate. This repeats down to two readings.

Finally, a fixed continuation that works on two sets separately also
works on their union. Its probes have a global squared weight bound.
Reusing a continuation across histories can therefore cover at most
60 distinct sites altogether. The bound follows by counting that union.

[ProbeWidth.lean](ProbeWidth.lean) verifies capacity, existence, the
union argument and the four-bit impossibility at 1,040 sites. Run
`sh atlas/check-probe-width.sh`. The model assumes one positive unit
pulse or silence, signed linear probes and bounded adversarial error.
