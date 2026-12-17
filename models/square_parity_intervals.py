"""Propose exact accuracy intervals. Lean proves each from two kernel checks."""
import sys
from models.square_parity_order import accuracy


def emit(r):
    lo, hi = accuracy(r)
    lower, upper = ("Tail","Base") if r%2 else ("Base","Tail")
    print(f"""theorem interval{r} (z : ℝ) :
    achievable {r} z ↔
      {lo.numerator}/{lo.denominator} ≤ z ∧ z ≤ {hi.numerator}/{hi.denominator} := by
  rw [sharp order{r}{lower} order{r}{upper}]
  norm_num [max_def]
#print axioms interval{r}
""")


if __name__ == '__main__':
    print('import ParityRun\nimport SquareParityMix\nopen DeepThought.SquareParityKernel')
    print('namespace DeepThought.SquareParityMix')
    for r in (map(int,sys.argv[1:]) if sys.argv[1:] else range(1,65)):
        emit(r)
    print('end DeepThought.SquareParityMix')
