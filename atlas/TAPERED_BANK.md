# How many one-bit interactions control an infinite bank?

The 42 [cue score](https://github.com/todd866/42-private/blob/6241dd4/docs/CUE_SCORE.md) uses a reversible tick (x,y) ↦ (−y,x−a) for a fixed pulse a. Its inverse sends (u,v) to (v+a,−u). Once timing and the pulse rule are fixed, a complete message and the final residual recover the initial pair. A streaming controller can use the current sign without ever keeping that message. On an exact reset family the residual is zero, so all distinctions between starts are in the history.

## Exact menu size

Give mode j an independent square [−r_j,r_j]² and require every final coordinate to have magnitude at most ε > 0. Each message selects a complete family of local pulse lists, pauses included. Modes can idle. We count messages, allowing an encoder to inspect the state. There is no distributional assumption or side channel.

Set m_j = max(1, ⌈r_j/ε⌉). If only finitely many m_j exceed one, the exact smallest menu has size

    M = ∏ m_j².

For the upper bound, split each active axis into m_j equal intervals. For centre (c,d) use pulses c and −d. The resulting pair (c−x,d−y) is inside tolerance. Leave other modes alone.

For the lower bound, take m_j equally spaced points including both endpoints of each active axis. Adjacent spacing is 2r_j/(m_j−1) > 2ε. Two different product-grid inputs sharing a message have some mode with that much separation in maximum norm. A common pulse list preserves it, while two successful endpoints differ by at most 2ε. Thus every grid point requires a separate message. Infinitely many active modes defeat any finite menu by restricting to arbitrarily large finite subpanels.

Consequently every positive tolerance is achievable with finite menus exactly when r_j tends to zero. This concerns the full product of squares. Correlations restricting admissible starts can change the answer. A total squared-amplitude budget of one alone still permits a unit spike at any index. Two different unit spikes are separated by one, so no finite menu guarantees ε below one half in that model.

## Dyadic sign feedback

For r_j = 2⁻ʲ, j starting at zero, and ε = 2⁻ⁿ, the active modes are j < n. The exact fixed-length budget is

    log₂ M = 2 ∑ (n−j) = n(n+1).

Here one comparison per contact attains the menu bound. Apply the 42 half-radius sign rule twice per round for n−j rounds on mode j. After two ticks the residual is within half the previous radius on each axis. No global state estimate is needed. Tightening the tolerance by another factor of two costs 2(n+1) extra contacts. A six-bit budget suffices for error 1/4 and 110 bits for 1/1024. This does not make an arbitrary exact infinite reset possible.

## Verified dyadic bounds

[BankController](BankController.lean) proves the per-mode error, replay and sum of word lengths for the countable bank. The schedule is fixed and the lengths are known independently of the input. Concatenating the local words in index order gives the fixed-length transcript.

[BankGeometry](BankGeometry.lean) proves the active grid separates under the very same pulse implementation. In units of tolerance one, a mode of radius m uses the m grid coordinates 2t+1−m+t/m for integer t from 0 through m−1. Each lies inside the interval and consecutive coordinates differ by strictly more than two. [TaperedBank](TaperedBank.lean) counts the product grid.

[BankLimit.lower](BankLimit.lean) embeds that finite grid into the countable bank by reversing the active indices, scaling by 2⁻ⁿ and setting the remaining modes to zero. It rescales pulse lists back to unit tolerance. The result applies to every selector from whole initial banks to fixed-width binary words, with an arbitrary finite pulse list per mode per word. This includes selectors that read the entire starting state.

Run `sh atlas/check_bank.sh` with Mathlib on LEAN_PATH to check the bank modules and their axiom reports. The general unequal-radius menu formula above remains a paper argument. The budget measures distinct control choices. Heat accounting would additionally require a distribution, a record and a reset protocol.

[Exact arithmetic tests](test_tapered_bank.py) exercise grid boundaries, arbitrary rational cell widths, inverse replay and all sign histories through n = 3. The centres used to exercise the controller differ from the endpoints used for the packing proof.

## What a hidden relation can save

Suppose a restricted source can reproduce every finite prefix of every admissible bank. [Prefix matching](PanelDensity.lean) places the full bank inside the topological closure of this source. For instance, a bank with finitely many nonzero modes but no common truncation index has this property.

[DenseBank](DenseBank.lean) proves the same n(n+1) bit lower bound for this restricted source. For any fixed drive, success is closed by continuity and the non-strict error threshold. A finite union of these sets is closed. Therefore a finite menu covering the restricted source also covers its closure. The selector itself need not be continuous.

A parity constraint on a finite group can exclude a combination detectable on the full group, however uninformative its proper subsets are. The distinction here is between every proper subset of one finite group and every finite subset of an infinite bank. The theorem concerns guaranteed control. It does not rule out lower average cost or a different probability law.
