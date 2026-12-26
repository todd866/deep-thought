# A recording gap reverses the register

The [bounded register](REGISTER_VOLUME.md) has a consequence of its gap rule. Under uniform area almost every initial state lies on an **exact periodic orbit**. Even long runs of apparently fresh symbols can be a replay.

Write T for the machine and S for exchange of the two coordinates. The two identities that matter are

    T S T = S
    T z = S z whenever z is in a gap.

A gap at step i therefore gives T^(2i+1) z = S z. Two gaps at steps i < j give a return after 2(j−i) steps. More generally a gap after i steps from z and after j steps from S z gives a return after 2(i+j+1) steps. These need not be minimal periods.

## No independence assumption

Suppose each initial coordinate assigns at most D rⁿ probability to every interval of width 4⁻ⁿ. For n ≥ 1,

    Pr(no exact return by 4n updates) ≤ 2D (3r)ⁿ.

If both coordinates have fewer than n symbols available, the two gap times above are each below n. Otherwise at least one coordinate lies in the union of the 3ⁿ depth-n bands. Apply the previous covering bound twice. For r < 1/3, aperiodic runs have probability zero even with correlated starts and without assuming stationarity. Two uniform marginals suffice.

There is a second constraint even for singular initial laws. Under any stationary probability law, almost every aperiodic trajectory avoids gaps entirely. Aperiodic starts in a gap could never revisit that set, so recurrence makes their probability zero. This leaves room for the stationary Cantor example.

## How long is a typical replay?

With independent uniform coordinates, the two initial symbol counts have independent geometric tails (3/4)ⁿ. Each has mean three. The mean of the guaranteed return time is therefore 2(3+3+1) = 14 updates. Almost surely this is the first positive return. The two terminal gap values are distinct with probability one. Before the first swap the two stack depths move strictly in opposite directions. Between swaps the terminal values are exchanged. After the second swap the original depths must also be restored. Equal terminal values can allow shorter periods.

This exposes an assumption about the model. We chose a swap to make gap handling reversible. That choice also makes every gap a time reversal. Reversibility alone does not impose this replay mechanism.

[Lean](RegisterEcho.lean) checks the reversal identities, stationary restriction, period tail and almost-sure periodicity. The mean and minimal-period argument are on paper. [Tests](test_register_echo.py) check all splits through four symbols, a shorter symmetric orbit and long returns. [Axiom audit](check-register-echo.sh).
