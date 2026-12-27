"""First positive nonblank answers. No deadline and no external tick input."""

from atlas.record_fit import compile_rows, reset_rows


def build(answers, earliest, blank=0, *, clock=False):
    """Compile a minimum machine, optionally retaining age on every run."""
    answers = tuple(answers)
    if type(earliest) is not int or earliest < 1 or blank in answers:
        raise ValueError("positive earliest step and nonblank answers required")
    column = list(answers)
    reset_rows(column, 0, blank)  # validate alphabet before indexing
    if not clock:
        for i, value in enumerate(answers):
            if i != blank and value == answers[blank]:
                column[i] = blank
                break
    return compile_rows(reset_rows(column, earliest-1, blank))


def observe(device, blank=0):
    """Follow each orbit to the first nonblank output, stopping at recurrence."""
    answer, times, seen = [], [], {}
    clock = True
    for start in device.start:
        q = start
        for age in range(len(device.step)):
            if seen.setdefault(q, age) != age:
                clock = False
            q = device.step[q]
            if device.read[q] != blank:
                answer.append(device.read[q])
                times.append(age+1)
                break
        else:
            raise ValueError("one preparation never answers")
    return tuple(answer), tuple(times), clock


if __name__ == "__main__":
    for b in ((1, 1, 2, 3), (2, 1, 1, 3)):
        for require in (False, True):
            m = build(b, 100, clock=require)
            print(len(m.step), *observe(m))
