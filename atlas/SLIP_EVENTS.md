# What a clock that counts only changes forgets

Take the [delayed pulse experiment](SLIP_WARM.md) after calibration.
Fix any initial wire, known to the observer. At the pulse boundary its
output bit is known too. Watch the next 2N updates. A registration occurs
exactly when the binary output changes. The observer gets the end marker
for free, even if nothing registered.

A change always toggles the last bit. Keeping the values of every changed
bit in order therefore conveys exactly the count k. The elapsed intervals
between successive changes are the missing data.

[SlipEvents](SlipEvents.lean) proves that for each fixed wire every subset
of the 2N possible change positions comes from exactly one prepared rotor
configuration. The pair (i,false) denotes update 2i+1 and (i,true) denotes
update 2i+2 after calibration, indexing i from zero. A known initial bit
and these positions reconstruct each pair of readings by induction.
The calibrated capture theorem then recovers the initial rotors.
Equal finite cardinalities give surjectivity.

Consequently exactly C(2N,k) initial rotor configurations share the same
untimed record. If k is given, a fixed-length supplementary binary code
of m bits exists exactly when 2^m ≥ C(2N,k). This counts distinguishable
states without a distributional assumption. It allows arbitrary encoding
after observation and says nothing about online storage or energetic cost.

For 100 rotors and 100 changes, 196 additional bits are necessary and
sufficient. Both extremes, no changes or a change at every update, identify
the state uniquely given the same known window. Thus the number of events
alone does not order how much remains unknown.

The update order, calibration and window endpoint are supplied. This
separates two ways of reading a clock within a reversible model. It does
not derive physical time. A second physical reference that distinguishes
the silent intervals would have to supply enough distinguishable records
to meet the same bound.

Run atlas/check-slip-events.sh and python3 -B -m unittest atlas/test_slip_events.py.
