"""One-pass clock and reversible Hamming comparator, with no stored transcript."""
from atlas.dyadic_probes import schedule


class Observer:
    def __init__(self,states):
        self.period = 5*states//3
        self.target = {i-1: ((i & -i).bit_length()-1)%2 for i in schedule(states)}
        self.modulus = len(self.target)+1

    def step(self,phase,counter,bit,reverse=False):
        """Request bit only on an active phase. Reverse requires that same bit."""
        if reverse:
            phase = (phase-1)%self.period
        if phase in self.target:
            if bit not in (0,1):
                raise ValueError("missing binary observation")
            mismatch = bit != self.target[phase]
            counter = (counter+(-1 if reverse else 1)*mismatch)%self.modulus
        if not reverse:
            phase = (phase+1)%self.period
        return phase,counter
