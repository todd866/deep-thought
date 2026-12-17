# Which errors can a fixed reader tolerate?

Use the [paired delay design](SQUARE_SPECTRUM.md) for 4,096 later ticks with activity 1/2. Keep the nominal final measurement even after perturbing the gates. All percentages below are fractions of the ideal optimal **advantage above chance**. The absolute ideal accuracy is about 54.6945%.

| Qubits | Nominal guarantee | Maximum fixed offset per angle | RMS jitter per angle at most | Guarantee with both errors |
|---:|---:|---:|---:|---:|
| 27 | 99.9112% | 0.05 µrad | 20 µrad | 99.9006% |
| 33 | 99.9862% | 0.5 µrad | 50 µrad | 99.9129% |

A section angle θ parameterizes a real reflection with rows (cos θ, sin θ) and (sin θ, −cos θ). Offsets are fixed across all active uses, including the target write. They can differ between sections. Jitters are independent across sections and active uses, symmetric about zero, with each section's law fixed. Errors are independent of the incoming sign. The sign flip, idle, preparation and final measurement are exact. The noisy guarantee averages over jitter and inputs for every allowed set of offsets. It describes structured errors in the real coordinate model. Compiling these reflections into physical gates introduces other error sources.

## Design and integer certificate

The 33-qubit row uses the earlier 64 real sections. The 27-qubit row uses 52. For x = 1/52,3/52,…,51/52, use a conjugate pair of radius 1−0.13(1−0.4x⁴)/64 and argument ±4.732x(1−0.04x⁴)/64. These values came from numerical tuning. Compute the two real coefficients as before and round each to denominator 2²⁴. The [integer certificate](square_tuning.py) bounds the achieved bias of these rounded designs. Neither row claims minimal memory.

## How the errors enter

Let m be the number of real sections, N=n+1 the number of coefficients and η a lower bound for the nominal fraction. Normalize the reversed binomial input vector to unit length. Apply the [delay recursion](SQUARE_DELAY.md), keeping all outgoing time ports, including the ones the final reader cannot see. Each step is orthogonal on the stored coordinates and its own time port. Embed the unit vector for the nominal readout by extending it by zero on discarded ports. Its inner product with the final vector gives the signed fraction of ideal bias. Consequently their nominal distance is at most √(2−2η).

**Fixed errors.** A single update changes by at most √m ε in operator norm for offsets bounded by ε. Interpolate all the angles together. In input coordinates the skew generator OᵀO′ is a sum of plane generators conjugated by the preceding reflections. Each plane contains a fresh coordinate untouched by all earlier operations and a unit vector in the earlier span. The generators are therefore orthogonal under the Frobenius inner product. Each contributes twice its squared angle speed to the squared Frobenius norm. A real skew matrix has its nonzero singular values in pairs, so its operator norm is at most its Frobenius norm divided by √2. Integrate along the path. Applying the bound over N steps gives a distance increase at most N√m ε.

**Fresh errors.** Averaging a reflection over symmetric angle noise multiplies its active plane by E cos(noise), leaving other coordinates alone. This changes the gate by at most σ²/2 in operator norm for RMS noise σ. Independence makes the mean update a product of the mean gates. The sign control acts first on the incoming port, followed by the same mean map for either sign. Thus the weighted recursion still computes the averaged signed perturbation. Telescoping over Nm contractions costs at most Nmσ²/2 in inner product.

Combining the two gives a lower bound with no retuning,

$$1 - \tfrac12(\sqrt{2-2η}+N\sqrt m\,ε)^2 - Nmσ²/2.$$

## A noise process that defeats the target

In a separate experiment mix a fraction 1−λ of the **entire** memory with the maximally mixed state after each active gate, including the target. No protected ancilla or reset is available. Each signed perturbation with k later active ticks is scaled by λ^(k+1). The [quantum norm bound and its attaining shift](SQUARE_QUANTUM.md) work for any positive weights. Thus even allowing arbitrary memory size and a redesigned readout the exact best fraction of noiseless bias is

$$\sqrt{\frac{\sum_k w_k^2 λ^{2(k+1)}}{\sum_k w_k^2}}.$$

For λ = 0.999999 the fraction is about 99.7953%, below the 99.9% target. This probability of global mixing is a different physical quantity from a rotation angle. The two error budgets cannot be converted into one another without a device model.

Run `python3 -B -m unittest models.test_square_tuning` for [tests](test_square_tuning.py) covering both certificates, the depolarization sum, small explicit noisy word averages with the nominal reader, and variations of both reflection angles. General perturbation estimates remain written proofs.

[Independent local mixing](SQUARE_EXPOSURE.md) can reverse the noiseless ranking between exact Pauli addresses and a smaller delay design.
