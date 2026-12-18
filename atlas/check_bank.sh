#!/bin/sh
# Run from the project root with Mathlib on LEAN_PATH.
set -eu
out=.build/bank
mkdir -p "$out"
export LEAN_PATH="$out:${LEAN_PATH:?Mathlib required}"
for name in TaperedBank BankController BankGeometry BankLimit PanelDensity DenseBank StretchBudget FarBootstrap AngleBudget PairDepletion SegmentBudget InversionBudget RigidBudget PressureEscape QuarterAudit ScalarResponse PulseReturn PulseAlias ContinuousPulse PulseNoise CosineWindow ThreeSite PairedLoop MixedProbe OptimalProbe EventReadout SpatialReadout PhaseReturn JointReturn Dephasing PrimeDetuning PrimeCapture SelectiveLock ChainCut CaptureLift TravelCapture ModeCapture DiffusiveEcho ShearStretch PeriodicStretch GrowthWindow BrokenPair CellDrift DriftInterval PendulumReadout BalancedPendulum CollectiveReadout TwinGap TwinWindow TwinEscape TwinLaunch TwinHorizon TwinPolynomial TwinTurn TwinDetune PopulationGain PopulationWindow PopulationRigidity PopulationBudget PopulationPeak SparseLaunch FixedWindow PhaseOverlap PhaseMotion StationaryMinority TraceAmbiguity FrozenLimit FrozenOrbit FrozenGroup Replication SpeedMoments BoundedReadout PrecisionFloor HarmonicInverse QuantileRecord HiddenJoint SmoothJoint ThinJoint CriticalJoint PhaseTorus PrimeBeat ReversibleBeat BoundedBeat CoherenceCap HiddenHarmonic GradientBudget CurvatureBand PairTransfer PhaseEcho ReversibleRead; do
  src="atlas/$name.lean"
  {
    cat "$src"
    printf '\n'
    awk -v ns="$name" '/^theorem / {print "#print axioms DeepThought." ns "." $2}' "$src"
  } > "$out/$name.lean"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" > "$out/$name.log" 2>&1 || {
    head -30 "$out/$name.log"; exit 1;
  }
  python3 -B models/axioms.py "$src" "$out/$name.log"
done
