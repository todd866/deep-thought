# The memory price of using a decision again

Prepare the same unknown model independently on each run, with equal
prior probabilities for the two models. Require a fixed deterministic
encoder acting on each run separately. Its decoder may see the entire
list of encoded records. How many different values must the encoder keep
to match the full-data decision for every batch up to a given length?

| Maximum runs | Three readings per run | Twelve readings per run |
|---|---:|---:|
| 1 | 2 | 2 |
| 2 | 5 | 51 |
| 3 | 5 | 71 |
| 4 or more | 6 | 71 |

The columns use the [sharp cycle pair](SELECTOR_HORIZON.md) with one
spare state and t = 1 or 10 respectively. Each run starts with an
independent stationary phase. The table counts alphabet sizes, not bits.
For twelve readings this means 1, 6 and 7 fixed-width bits respectively.

## Why the first decision loses evidence

The three-state models cycle 10 plus a silent fixed state, or 100.
Over three readings their equally weighted hidden words are respectively
{101,010,000} and {100,010,001}. With the independent idle probes the
visible counts in binary order are A = (1,1,3,3,1,5,3,7) and
B = (0,2,2,4,2,4,4,6), each out of 24.

000 and 010 both favour A. After 001 the first favours A by 1 to 0,
the second favours B by 4 to 3. Keeping only endpoint agreement reduces
optimal two-run accuracy from 59/96 to 43/72. Both are decision
probabilities under the model, not empirical success rates.

## Exact criterion

Give each possible reading a row of decisions indexed by possible
companion records. Identical rows can share a label. Replace records one
at a time to see sufficiency. Different rows require different labels
because the same companions produce opposite decisions. For the lower
bounds the tests check strict comparisons, so tie-breaking cannot inflate
the required capacity. Multiplying likelihoods works for every batch
length, including outcomes with zero probability under B.

[Lean](SelectorReuse.lean) checks the two-run row criterion, counts from
the listed hidden words, no ties for nonempty small-model batches,
accuracy numerators, five-label minimum for two runs, five-label
sufficiency for three, and six-label necessity through four and
sufficiency forever. The six-label separation proof tests only single
companions and the triple (010,011,011). It applies also to the
finite four-run budget by the same witnesses.

[Exact tests](test_selector_reuse.py) derive the tables from the
permutations. In the larger example 4,096 readings give 71 distinct
likelihood pairs. Single companions distinguish 51 rows. Single and
double companions together distinguish all 71 without ties. Thus these
71 labels already suffice forever. Run atlas/check-selector-reuse.sh
and python3 -B -m unittest atlas.test_selector_reuse.
