# When can the direction be read?

Given the initial unit phases and a known turn magnitude d, subtract
the predictable real part times cos(d) from the observed future cosine.
The remaining signal for the positive direction is aᵢ = −Im(uᵢ) sin(d).
The other direction negates it. Up to m coordinates may individually
reverse in either case, and additive noise has total squared norm ≤ r.

A correct direction decoder exists exactly when the sum of the smallest
max(n−2m,0) squared amplitudes exceeds r. Thus even enormous signals on
just 2m channels cannot guarantee recovery. Equal weak signals of
magnitude a suffice when (n−2m)a² > r and n > 2m.

Outside the union of the two dissent sets the candidate signals are
opposites. Any observation close to both must spend at least the
surviving squared amplitude on noise in the worse case. Conversely,
split the largest 2m coordinates between the two dissent sets. There
the candidates agree. On the remaining coordinates take their midpoint,
zero. This makes equality at the threshold ambiguous.

[Lean](DirectionMargin.lean) gives an existence criterion with exact
known initial phases. The noise constraint is global. Per-coordinate
bounded noise is a different model. This establishes distinguishability
without specifying a physical implementation.
