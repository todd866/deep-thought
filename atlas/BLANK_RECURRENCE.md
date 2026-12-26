# The reader can return while the universe never does

The [finite reader argument](DIAL_RETURN.md) used an exact return of the whole system. Drop that condition. A source may have infinitely many degrees of freedom and no repeating trajectories. Assume its initial state has a stationary probability law. Its evolution F preserves that law and need not be invertible. A K-state memory starts at a fixed blank b. Each source state x selects a permutation U(x) of memory. The reader does not feed back into the source.

Let A be the set of source states where the blank answer is wrong, of probability p. Assume the finite gap events below are measurable. Conditional on starting in A with p > 0, let T be the first positive update when the reader is blank again and the source is in A.

**The mean of T is at most K/p. Almost every initially wrong run makes errors infinitely often.** The next error can arrive earlier than T. If the reader eventually answers correctly at every update almost surely, its blank answer was already correct almost surely. The converse as an existence claim follows by ignoring memory and using stationarity at each of countably many updates.

This is a form of the classical Kac return bound. The useful point for Deep Thought is which event recurs. The same *kind* of error returns even when every underlying state is new.

## Counting the blank returns

For a fixed source path let Rᵢ be the permutation carrying initial memory to memory at update i. Attach the label Rᵢ⁻¹(b) to each visit to A. Equal labels at i and j, with i < j, mean that a reader started blank at i returns blank at j. Among H successive positions, only the last visit with each label can lack a later match within the window. There are at most K such positions.

Write Gₜ for the event that a start lies in A and has no matching return for the next t updates. Stationarity turns this pathwise count into

    sum over t = 0,…,H−1 of Pr(Gₜ) ≤ K.

Divide by p. This bounds the mean of min(T,H) conditional on A for every H. Taking the increasing limit gives the stated bound. The set of starts in A with no matching return has measure zero. A last matching visit would land in that null set at some finite update. Stationarity rules this out almost surely.

## Sharp even without any periodic trajectories

Take a uniform L-position dial, advancing one place per update. Mark position zero and advance memory by one modulo K only there. Require a positive answer at the mark and a negative answer elsewhere. Report positive only at the mark with nonblank memory. Then p = 1/L and T = KL for every marked start. Couple the dial to an independent uniform circle coordinate that advances by an irrational turn. No joint source state ever repeats. The return time stays exactly KL. This establishes sharpness for the given reader, even though a better reader could answer this particular task immediately.

There is no comparable pointwise deadline. With one memory state and the first half of a 2L-cycle marked, the conditional mean is two but the last marked start waits L+1 steps.

An infinite source alone does not avoid the bound. A specially prepared nonstationary source, memory initially correlated with the source, unrestricted memory, or feedback changing the source requires a fresh argument. The theorem concerns continuous reporting and assumes ordered updates.

[Lean](BlankRecurrence.lean) verifies the permutation composition, pathwise count, finite probability sums, almost-sure recurrence and reporting implication. The expectation limit and irrational extension are on paper. [Tests](test_blank_recurrence.py) enumerate small cycles and check equality and long waits. [Axiom audit](check-blank-recurrence.sh).
