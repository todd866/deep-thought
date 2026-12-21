# Gathering a circle phase product with two probes

This extension of [GATHER.md](GATHER.md) considers continuous
evolution starting at the identity on unit complex phases, targeting the
circle phase product P = ∏ z_j.

Fix all initial phases except one varying phase. Any single final phase
that initially ignores it evolves continuously from a constant map, so
homotopy lifting yields a continuous real angle on the circle. By the
intermediate value theorem it aliases an antipodal pair with opposite
products.

Likewise, any continuous circle-valued decoder from all but one final
coordinate is nullhomotopic in the omitted input phase while P winds
once, forcing a half-turn error on some input.

If the endpoint F is a homeomorphism, even a discontinuous decoder cannot
succeed on all inputs. Replace the missing final coordinate by 1, apply
the inverse of F, then take the product. This continuous decoder must be
wrong by half a turn somewhere. That input and the reconstructed input
agree on every visible output and have opposite initial products
(`hiddenPair`). The reversible discrete gather in GATHER.md therefore
cannot be reached by such a continuous evolution on the same torus
when gathering at least two inputs into one.

Two calibrated probe phases initially 1 suffice. Keep the inputs fixed
and reversibly rotate the probes by t Re(P) and t Im(P) for 0 ≤ t ≤ 1.
At t = 1, from final probes (q₁, q₂), the continuous complex-valued decoder
(arcsin(Im q₁) + i arcsin(Im q₂)) recovers P.

This uses global coupling to P, not a pairwise continuous-time bound.

The decoder takes values in the complex plane. It returns a unit phase
on calibrated reachable outputs only. The lower bound counts a single
final circle reading with a fixed initial value. Repeated observations
are outside that model. No noise tolerance or program selection is assumed.

Run `atlas/check-phase-probes.sh` to verify [PhaseProbes.lean](PhaseProbes.lean)
with the obstruction library and audit the axioms.
