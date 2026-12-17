# How much of the starting choice has to survive?

In the [short-record game](SQUARE_SHORT.md), count the number of possible public starting labels. A label chooses a deterministic binary decision tree on the four events. Its probability is independent of the preparation, and the reader knows which tree was used. Each comparison depends only on the current event and earlier recorded bits. Allow arbitrary label probabilities. No additional coins, row-dependent randomisation or hidden memory are available. We measure expected Fisher information including the label. This budget counts choices, not Shannon entropy.

| Available labels | Best uniform fraction over two trials |
|---|---:|
| 1 | 0 |
| 2 | 1/4 |
| 3 | 2/7 |
| 4 or more | 5/16 |

With just one label and **three** trials the exact value is 1/6. These fractions refer to the worst direction and preparation at one column and setting.

## Constructions

Write $0,1,2,3$ for $L+,L-,R+,R-$. A tree $abc$ asks whether event $a$ occurred, then tests $b$ after a hit or $c$ after a miss.

* Two labels choose 011 or 233 equally. This gives the [four-target cycle](SQUARE_FLOOR.md) in expectation.
* Three labels choose 010, 211, 323 with probabilities $2/7,3/7,2/7$. For either coordinate, orient it as $x=L$ or $x=-R$ so the initial target of the switching rule has probability $p=(1+x)/4$. The two expected singleton counts are $(4-2p)/7$ and $(3+2p)/7$. Using the [singleton information formula](SQUARE_FEEDBACK.md) and dividing by two trials gives the diagonal fraction
$$\frac{21-5x^2}{7(9-x^2)}=\frac27+\frac{3(1-x^2)}{7(9-x^2)}.$$
* Four labels choose each initial target equally and switch after a hit. The [unrestricted upper bound](SQUARE_SHORT.md) is attained.
* For three trials without a starting label, use the first bit to ask whether the event was in the left pair. This is a fair coin for every preparation. Test both signs of the selected coordinate on the next two trials. The first bit carries no parameter information, leaving two thirds of the four-target cycle's precision.

## Finite upper certificates

Take eight ordered limits. First let event $i$ become rare with the other coordinate interior, and evaluate its coordinate direction. As in the [fixed schedule argument](SQUARE_FLOOR.md), only a test isolating that event retains information in this limit. Now let the other coordinate approach an endpoint so event $j$ from the other pair becomes common. The remaining law puts half on the opposite of $i$ and half on $j$. The order matters because a merged event could be rare in a simultaneous limit.

A tree's vector across these limits gives its expected numbers of tests isolating $i$, multiplied by $2^{n-1}$ for depth $n$. To obtain a fraction divide by $n2^{n-1}$. Each node can use one of eight subsets up to exchanging yes and no. There are four singleton tests, three pair partitions and one constant. If the chosen subset contains $h$ of the two common events, the new vector entry is

$$2^{n-1}\mathbf1_{\text{isolates }i}+h\,v_{\rm yes}+(2-h)\,v_{\rm no}.$$

[Exact enumeration](square_seed.py) keeps one representative of each vector. This gives 5, 121 and 27,069 distinct vectors through depth three. The largest minimum entry is zero at depths one and two and two at depth three. This proves the one-label bounds.

For two trials discard coordinatewise dominated vectors, leaving 34. For each menu of two or three vectors the certificate finds a multiset of at most two or nine limiting directions respectively. Averaging over that same multiset bounds **every** member by the claimed fraction, hence also any probability mixture. This finite search covers all menus because replacing a dominated member by a dominating vector can only improve the score. [Tests](test_square_seed.py) check that no menu is left unresolved.

## Losing the label creates circular ambiguity

Run the four-label switching strategy but discard the initial target. Put $z=L^2+R^2$. The probabilities of answer words $11,10,01,00$ are respectively

$$\frac1{32}(2-z,\ 6+z,\ 6-z,\ 18+z).$$

For instance $11$ requires the target followed by its opposite, averaged over the four targets. The full answer-word law now depends only on squared radius. For $0<z<1$ every point of a circle in the overlap plane yields the same observations. The angular direction has zero Fisher information. The transcript still has the same two answer bits. It has lost the reference needed to interpret them.

This last calculation concerns discarding the label of a specific protocol. The deterministic-tree bounds do not optimise over encoders that store earlier unrecorded events or privately randomise their comparisons.

[Longer blocks](SQUARE_MOMENTS.md) recover the squared magnitudes one moment at a time. In three coordinates the four-bit law can leave a connected graph of thirteen independent loops.
