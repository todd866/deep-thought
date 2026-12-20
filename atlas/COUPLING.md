# Identifying hidden feedback with uniform inputs

In the [temporal relay](TEMPORAL.md), fresh independent uniform inputs
hide every state update law, even across arbitrarily long public records.
Now change only the dependence between two successive inputs. Each input
still has the uniform distribution. The observer sees only the responses.

**The exact joint distribution of the two responses identifies the fixed
initial state s and the entire function y ↦ F(s,y).** The update law may
couple all sites. To identify its values at other starting states, run
the comparison at those states too.

## The intervention

For n positive, each input is a vector of n cells with N = 25^n possible
values. Mark just one vector p, with the [probe](SELECTOR.md) at every
site. For any nonnegative integer c define

    a(x) = N · 1[x = p] − 1
    W(x,z) = N + c + a(x) a(z)
    P(x,z) = W(x,z) / (N² (N + c)).

All weights are positive. Each row and each column sums to N(N + c).
The intervention favours matching answers to the question “is this the
marked vector?” while keeping every input pair possible.

## Reading the response distribution

Let H(y) count inputs producing y. This is independent of the state.
Write b(s) for the label vector produced by p in state s, which identifies
s uniquely. Define D(s,y) = N · 1[y = b(s)] − H(y).
Every label is attainable, and no label is constant, so D is never zero.

The unnormalised count for responses y then w is

    (N + c) H(y) H(w) + D(s,y) D(F(s,y),w).

The all-zero second response can never be the probe response, so its
second factor is known independently of F. That column reveals the
first factor for every y and hence the initial state. Dividing out the
first factor then reveals the next state for every y.

## A limit on experiments

The total variation distance of the input pair from independent uniform
inputs is 2(N − 1)² / (N² (N + c)). This follows by normalising the
absolute deviation proved in Lean. It tends to zero as c grows. Thus
arbitrarily weak dependence suffices for exact identification, while the
number of trials needed for a reliable estimate can grow. Two responses
in one trial do not give the distribution. The result assumes repeated
trials start in the same state and the input law is known.

[Lean](Coupling.lean) proves the count identities and equivalence for
all n ≥ 1. The [tests](test_slip_coupling.py) enumerate all 19,683
combinations of starting state and one-site transition row at three
coupling strengths. Run `sh atlas/check-coupling.sh` and
`sh atlas/check-tests.sh -p '*slip*.py'`.
