# One bit per observation costs thirteen sites

Use the [positive pulse detection model](PROBE_SCALE.md) with absolute
error at most 0.1 and squared probe weights summing to at most one.
Each measurement now returns only one bit. The observer may change
both the weights and the Boolean encoding after every bit. No analogue
reply passes to the next step. The controller can remember the branch
it took and can use a precomputed decision tree.

| Readings | Fixed full replies | Adaptive binary replies | Adaptive full replies |
| ---: | ---: | ---: | ---: |
| 1 | 24 | 24 | 24 |
| 2 | 48 | 48 | 60 |
| 3 | 72 | 96 | 109 |
| 21 | 504 | 978 | 991 |
| 22 | 528 | 1,027 | 1,040 |

Entries count possible pulse locations for guaranteed presence detection.
Both adaptive observers need exactly 22 readings for 1,000 locations.
For 1,028 locations the binary observer needs 23. From three readings
onward the absolute capacity gap stays at thirteen sites for every horizon.

## Why the gap stops growing

If the remaining observations can handle K locations, the next bit raises
capacity to K + max(24, min(K, 49)). There are only two cases.

* Silence permits just one bit value. Every site excluded by that value
  needs a weight of magnitude above 0.2, so at most 24 sites are excluded.
  A threshold at 0.1 and positive weights of 0.201 attain this bound.
* Silence permits both bit values. Each branch can retain at most K sites,
  so at most 2K are possible. The full-reply bound also limits the gain
  to 49. Put weights +0.101 and −0.101 on two groups of up to 49 sites
  each, with all others zero. The sign of the reply rules out one group,
  even if the reply is compatible with silence. Each group has size at
  most K to keep the groups disjoint at the stated capacity.

After the initial stages, both adaptive strategies gain 49 sites per extra
reading. The early gap persists. The bit limit applies to the sensor output.
Neither the number of sites accessed nor the controller's internal memory
is limited to one bit. The constants depend on the chosen noise bound.

[ProbeBits.lean](ProbeBits.lean) formalises both cases, the exact recursion,
the thousand-site example and the gap. Run `sh atlas/check-probe-bits.sh`.
