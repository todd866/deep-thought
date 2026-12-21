# A reversible whole with a machine that erases

Fix any finite binary tape program with n states. The [five-coordinate update](SILENT_AUTONOMY.md) F can forget its input. Add five scratch coordinates y and one history coordinate h. The resulting eleven-coordinate map is smooth and globally invertible with a smooth inverse.

## How the inverse works

On an encoded machine state x, T(x) labels the current control state and both stack tops. There are 4n possible labels. Set B = 4(4n + 1). With h in [0,B/4], adding h/B to an integer label shifts it by at most one quarter. Smooth plateau functions therefore recover the newest label exactly. D uses that label to reverse the corresponding stack operations. The update is

    u = F(x) + y
    v = T(x) + h/B
    w = x − D(v,u)
    output = (u,w,v)

For any output, first recover x = w + D(v,u), then y = u − F(x) and h = B(v − T(x)). This inversion works even away from encoded states. On encoded states starting with zero scratch, D recovers the old x exactly, so scratch returns to zero at every step. The projected computation, constant sensor pair and halt signal survive intact. A projected halt can coexist with continued history updates.

## Where the erased bit goes

A one-state program overwrites the current bit with zero and stays put. Two inputs differing only in that bit yield identical machine and scratch coordinates after one step. Their history labels differ. Each subsequent shared step divides that gap by 20. The initial difference remains recoverable by exact inversion after every finite run.

The factor 20 belongs to this encoding. The construction assumes exact real arithmetic and provides no uniform tolerance to state noise. A smooth inverse establishes mathematical reversibility. Energy conservation, thermodynamic reversibility and a physical implementation require separate arguments.

[Lean source](SilentRewind.lean) covers global inversion, smoothness, the bounded history interval for encoded runs, simulation, observations, recovery and the erasure example. Run `atlas/check-silent-rewind.sh` to check all 14 theorems and audit their axioms.
