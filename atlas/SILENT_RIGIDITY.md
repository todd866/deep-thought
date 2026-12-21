# A limit on bounded symplectic implementations

Could a different momentum update tame the [cotangent machine](SILENT_COTANGENT.md)? Fix the same eleven-coordinate map F and consider every differentiable map H on its canonical phase space satisfying both conditions below.

* The base component of H(x,p) is F(x) for every x and p.
* The derivative of H preserves the canonical symplectic form at every point.

These conditions leave room to shift momenta. They fix the separation between outputs from the same base point.

## From infinitesimal to finite differences

Write M(x,p) for the momentum component. Test the symplectic identity on a base displacement u and a pure momentum displacement v. The base derivative in the second direction vanishes. The remaining identity says that the derivative in p of M(x,p)[DF(x)u] acts on v as v[u]. Subtract p[u] and the derivative is zero everywhere. Constancy on the momentum space gives

    (M(x,p) − M(x,q))[DF(x)u] = (p − q)[u].

When F has a smooth inverse, M(x,p) equals the standard cotangent lift plus M(x,0). This is a necessary form. No claim is made that every shift works.

## A bound on operating tolerance

Take the same encoded input and zero initial archive for both runs. Let e denote the history direction and B = 4(4n + 1) for n control states. Lean proves

    (pₖ − qₖ)[e] = B^k (p₀ − q₀)[e].

Consequently all runs from that base point whose history momentum stays bounded forever must agree on its initial value. This is uniqueness of one scalar, with no guarantee that such a run exists. For a finite horizon, if both final readings lie in [−M,M], the initial gap is at most 2M/B^k by the triangle inequality.

The restriction comes from demanding the same base update everywhere, independently of momentum. Feedback into the underlying dynamics, other history encodings or extra coupled coordinates fall outside the theorem. The bound concerns a momentum component. It says nothing by itself about heat or energy.

[Seven Lean theorems](SilentRigidity.lean) are checked by `atlas/check-silent-rigidity.sh`. The finite-horizon inequality is a paper corollary of the verified gap identity.
