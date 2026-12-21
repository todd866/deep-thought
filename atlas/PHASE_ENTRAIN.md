# Moving control with unequal natural frequencies

The [moving memory](PHASE_MOVING.md) works at a common rotation rate.
Here the eight carrier phases start at arbitrary real values xᵢ and
have individual natural frequencies ωᵢ. Each phase responds to the
mean of the unwrapped phases with gain g > 0.

    θᵢ′ = ωᵢ + g(mean θ − θᵢ)

The mean phase advances at the mean natural frequency. Each difference
has the exact solution

    θᵢ(t) − θⱼ(t) = dᵢⱼ + exp(−gt)(xᵢ − xⱼ − dᵢⱼ)
    dᵢⱼ = (ωᵢ − ωⱼ)/g.

Relative phases can settle at nonzero offsets while the whole array
keeps rotating. For fixed frequencies and gain the phase map has an
exact inverse at every finite time. Backward evolution amplifies
errors exponentially. Invertibility says nothing about heat production
or physical time-reversal symmetry.

## When the control becomes reliable

If every neighbouring frequency difference has magnitude at most g/2,
a finite time T suffices for all subsequent sampled queries. The theorem
uses D = ∑ᵢⱼ |xᵢ − xⱼ − dᵢⱼ| and T = log(1 + 5D)/g. After T the transient
contributes at most 1/5 radian, so the phase difference is at most
0.7 radians in magnitude and its cosine is at least 3/4.

At a [successful visible trigger](PHASE_TRIGGER.md) the resulting
controller gives the intended answer for every sign mask, address and
fresh input with additive control error at most 1/1024. The frequency
condition and deadline are sufficient. Neither is claimed sharp.

## Assumptions that matter

The phase feedback uses a common unwrapped reference. It is sensitive
to turn counts. The stored signs multiply the carriers separately and
are excluded from the feedback. Coupling the signed phases themselves
could erase the program. The theorem checks the operation selected by
a sample at any time after T. It does not model detector back-action.
This supplies a specific coordination law without deriving its origin.

Run `atlas/check-phase-entrain.sh` for [PhaseEntrain.lean](PhaseEntrain.lean).
