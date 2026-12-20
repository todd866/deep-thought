# Which binary decisions survive measurement error?

Fix the [modified sensor](MOMENT_LENS.md), the zero-source chain and
any positive observation window. Let A be the allowed initial states
requiring yes and B those requiring no. States outside both sets carry
no requirement. A decision must tolerate some common positive error
allowance per reading for every allowed input.

[Lean](MomentDecision.lean) proves three equivalent conditions.

1. A decision is possible with finitely many samples on each reply path.
2. One fixed finite list of times suffices for all inputs.
3. The closures of A and B in the coordinatewise topology are disjoint.

A path means a possible stream of sensor replies, including streams
outside the promise. Each stream must have a finite set of times whose
values fix the answer on every matching stream. This covers deterministic
adaptive samplers terminating on every stream. It is an existence result
for decisions, with no computability or resource bound on the decoder.
Changing the physical dynamics during observation is outside this model.

## How the boundary matters

If both answers approach the same state, follow that state's noiseless
trace. Either class can mimic any finite set of readings on that path
within the error budget. Conversely, separated closed classes form a
compact set of opposing pairs. Each pair differs at some time, and a
finite subcover supplies a common schedule and positive margin. The
decoder accepts when some yes state fits every sample to half that margin.

* **Continuous amplitudes.** The full cube is connected. No nonconstant
  decision covering every state can tolerate a uniform positive error.
  Asking whether the first amplitude is positive has this problem.
  Promising it is at least 0.1 or at most −0.1 separates the classes.
* **Binary amplitudes.** A robust decision exists exactly when some finite
  prefix separates every opposing pair. Parity of the first hundred bits
  qualifies. Asking whether a positive bit occurs anywhere fails, since
  the first positive bit could be arbitrarily distant.

Thus the same sensor and dynamics can support very different decision
tasks. Adaptive timing might reduce cost. It does not enlarge the class
of robust tasks under these assumptions.

Run `sh atlas/check-moment-decision.sh` from the repository root.
