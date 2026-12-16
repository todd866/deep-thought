# What can one trace tell us about infinitely many phases?

Turn one dial all the way round while every other dial stays at its starting point. Repeat for each dial. Record a single output pointer throughout. Which features of its response to **simultaneous** turns have we learned?

Take countably many circles with the product topology. A sensor is any continuous map from that space to a circle. Winding counts how many signed revolutions the output completes as one input makes a full turn. Two sensors have the same winding class when one can be continuously deformed into the other through circle-valued sensors.

| Assumption | What the experiment determines |
| --- | --- |
| Continuity | The entire winding class, including a sharp limit on resistance to phase shifts |
| Continuity and f(xy) = f(x) f(y) | The sensor value for every possible input |
| Continuity alone, asking for exact values | A joint intervention can reverse the answer while leaving the entire experimental record unchanged |

The dimension of a measurement, the quantity of data in its history, and the dimension of the system producing it are different. These results make no assumption about the internal dimension of the reasoner proposing the model. A finite proof can quantify over an infinite input space.

## A single scan and its limits

[PhaseScan](PhaseScan.lean) starts dial i at time 1 − 1/(i+1) and completes it at the next start time. Each coordinate moves continuously, and all coordinates return to one at time 1. The path is continuous in the product topology. The speeds of the individual dials have no common bound. Giving each dial a full unit of time instead would require an unbounded observation horizon.

[PhaseMargin](PhaseMargin.lean) proves that two sensors in different winding classes give **opposite outputs at some point** of the scan. Conversely, identical traces imply equal winding classes. Every finite selection of sample times, even if it includes the final instant, misses all sufficiently late dials. A constant sensor and a projection onto any one of those dials agree on every sample and have different winding classes.

Even the complete record misses genuine interactions. For inputs z₀ and z₁ consider the output angle

    π ((1 − Re z₀)/2) ((1 − Re z₁)/2).

The angle is zero along the entire scan. Turn both inputs to −1 and it becomes π. [PhaseBlind](PhaseBlind.lean) extends the construction to any finite number of participating dials. [PhaseComplete](PhaseComplete.lean) checks the complete trace and the opposing output. This sensor can be deformed to the constant one simply by scaling the angle to zero.

## How the proof reconstructs the winding class

1. [PhaseLift](PhaseLift.lean) unwraps a sensor on the space of real angle sequences. Changing one representative by 2π increases the unwrapped result by 2π times an integer independent of the starting point. A full turn on a single ever more distant coordinate tends to zero in the product topology. Continuity and the integer spacing imply that only finitely many winding numbers can be nonzero.
2. [PhaseClass](PhaseClass.lean) subtracts two unwrapped outputs with matching windings. The difference is unchanged by changing any finite set of representatives. Taking a limit gives the same conclusion for arbitrary changes. This real-valued difference therefore descends to the torus. Scaling it to zero gives the deformation. The converse follows by restricting a deformation to each input circle.
3. [PhaseWeights](PhaseWeights.lean) represents the class by the character h(z) = ∏ zᵢ^kᵢ, where kᵢ are the signed winding numbers. [PhaseCharacter](PhaseCharacter.lean) proves that a sensor which respects multiplication must equal that representative exactly.

The classification is a special case of classical work on compact connected abelian groups. See [Clark and Fokkink, Theorem 2.3, crediting Gorin and Scheffer](https://sites.math.unt.edu/~alexc/CDSS_A_202699_O.pdf#page=3). The Lean development gives a direct proof for countably many circular inputs.

## A prediction for joint interventions

Let W = Σ |kᵢ|. Choose any joint phase displacement a. Every sensor f in the class of h has **some** starting point z at which

    f(az) = h(a) f(z).

Indeed, f/h has a continuous real angle u. The difference u(az) − u(z) is nonpositive at a maximum of u and nonnegative at the inverse translate of that maximum. Connectedness gives a zero. The starting point can depend on the displacement.

If the magnitude of each input shift is at most r radians, some sensor in the class avoids every exact output reversal **if and only if W r < π**. The character attains the guarantee. When W is positive and r reaches π/W, shift each participating input by π/W in the direction of its winding sign. The weighted phase moves by π. The previous result forces a reversal somewhere for every representative.

| Phase relation | W | First unavoidable reversal |
| --- | ---: | ---: |
| 5A − 7B | 12 | 15° per input |
| A + B − 2C | 4 | 45° per input |

[PhaseForce](PhaseForce.lean) proves the bound for arbitrary continuous deformations, including nonlinear ones. A particular sensor can reverse sooner. This compares adverse angular displacements with a freely chosen initial state. It says nothing about which states a given dynamics visits, how fast it settles or the effort required to implement the comparison.

## When can finite samples certify the answer?

Use turns as the unit. Let q count intervals, B bound the magnitude of the unwrapped change over each interval and δ bound the circular error on each reading. The endpoint is a separate measurement of the starting phase and can carry a different error. The underlying trajectory must close modulo a full turn.

[PhaseSamples](PhaseSamples.lean) and [PhaseAlias](PhaseAlias.lean) prove the exact condition for **all feasible records** with those bounds to have a unique winding.

    q B < 1     or     B + 2δ < 1/2.

The first condition forces winding zero. In the second, two competing lifts must keep the same integer offset from sample to sample, so they must close with the same winding. When both conditions fail, explicit piecewise-linear lifts of winding zero and one share a record. This includes equality. An individual record may still determine the winding outside the uniform guarantee. For background on phase unwrapping see [Itoh, Applied Optics (1982)](https://doi.org/10.1364/AO.21.002470).

To apply the finite result to the full space, [PhaseComplete.certificate](PhaseComplete.lean) requires an independent bound on each tested lifted increment and evidence that every untested single-dial response avoids the antipode of its baseline. Merely observing many quiet dials does not establish that tail condition.

### Try an ambiguous record

```sh
python3 -B models/phase_audit.py <<'JSON'
{"readings":[0,"1/2","2/3","5/6",0],"bound":"1/4","error":"1/8"}
JSON
```

The [checker](phase_audit.py) returns both windings and a rational lift for each. It keeps the bounds relating the current phase to the initial phase while exploring all integer representatives. A contradiction means no lift satisfies the stated errors, step bounds and closure. A resource limit leaves the answer unresolved.

The CLI accepts 2–129 readings including both endpoints, with B in [0,1] and δ in [0,1/2). Use integers or quoted fractions. Exit codes are 0 for unique, 1 for ambiguous, 2 for impossible and 3 for invalid input or exhausted resources. [Independent tests](test_phase_audit.py) clear denominators and enumerate a lattice. Simultaneous flooring preserves every integer difference constraint, so this check is exact on the tested instances. The implementation is tested separately from the Lean theorem.
