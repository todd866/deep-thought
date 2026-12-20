# Counting writes without counting updates

The [stationary tape](STATIONARY_TAPE.md) lets a reader retrieve the last n observations if given n. Here a second tape records selected events and supplies its own length. Both tapes extend over all integer addresses. Each cell is blank or holds a bit.

## One fixed reversible rule

Shift the input left by one address on every update. If the departing symbol was blank, leave memory unchanged. If it was a bit b, shift memory right by one address and swap blank with b at the new head. The other bit stays unchanged.

The departing input can still be read at address −1. To undo an update, use it to undo the swap and memory shift if necessary, then shift the input back. The theorem `reversible` covers every state, including unprepared memory. The inverse uses the whole system.

## A clock that pauses

Starting with blank memory, the head contains the newest bit and successive addresses contain older bits. The first blank ends the record. For input 1, silence, silence, 0 the final memory begins 0, 1, blank. Its age is two. The identical memory results from input 1, 0 alone.

Theorems `evolution`, `address` and `recover` give the ordered record. The Lean decoder uses a mathematical inverse on valid tapes. The address formula gives a finite scan on these tapes. The theorem `clock` shows that the length advances by one exactly on a write. No update count or starting timestamp is supplied to the reader. The lengths of silent gaps cannot be reconstructed from this memory.

## The exact preparation requirement

After k writes the k bits and their terminating blank are correct **if and only if** initial memory addresses −k through 0 inclusive were blank. The theorem `blanks` leaves all other cells arbitrary. Each write consumes one previously unused blank, while the original head blank moves outward as the terminator. This is a requirement of this encoding. It is no universal lower bound on storage or energy.

With unrestricted initial memory, any final memory after silence can also result from writing a chosen bit to a different initial memory (`unprepared`). A cyclic simulation with four blank cells and repeated identical bits returns to blank after eight writes. Reversibility alone guarantees neither reliable registration nor unbounded storage.

The preparation singles out a starting condition. Indefinite recording requires an unbounded supply of unused blanks. The model assumes ordered updates and a distinction between silence and a bit. It explains how a count of registrations can be read internally given those assumptions. It does not derive physical time or irreversible thermodynamics.

[Lean proofs](RegistrationTape.lean) · [Finite controls](test_registration_tape.py)

Run `sh atlas/check-registration-tape.sh` and `python3 -B -m unittest atlas.test_registration_tape`.
