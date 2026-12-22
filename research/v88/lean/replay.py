#!/usr/bin/env python3
"""Replay V88 on top of the complete V87 build, in a fresh directory."""

import argparse
from contextlib import contextmanager
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "v87" / "lean"))
from books import BOOKS, get_books
from check import ABC, LOCAL, MATH, OPENAI, get_sources, run, HERE as PREVIOUS

MODULES = (
    "One",
    "Relay",
    "Six",
    "Local",
    "Matrix",
    "Network",
    "Crossing",
    "Rates",
    "Rigidity",
    "Metric",
    "Fixed",
    "Detector",
    "Gain",
    "Amplify",
    "Lift",
    "Integer",
    "Congruence",
    "Threshold",
    "Slope",
    "Pairs",
    "Minimum",
    "Degree",
    "Swap",
    "Weighted",
    "LogHull",
    "IntegralHull",
    "Change",
    "Extend",
    "Constants",
    "Trace",
    "House",
    "Ground",
    "Tower",
    "Scalar",
    "Visible",
    "Labels",
    "Signs",
    "Masks",
    "ComplexMasks",
    "Axis",
    "Ternary",
    "Decode",
    "Embedded",
    "Pieces",
    "Descent",
    "Grid",
    "FiniteImage",
    "Exchange",
    "Frame",
    "Factors",
    "Twins",
    "Interface",
    "SixChain",
    "Tail",
    "Squares",
    "Excess",
    "Between",
    "Distances",
    "Debt",
    "Position",
    "Children",
    "WordRanks",
    "Strips",
    "RankSum",
    "Format",
    "Legs",
    "Known",
    "Fraction",
    "Operations",
    "Kernel",
    "Orders",
    "Tag",
    "Untag",
    "FieldPrice",
    "RingPrice",
    "Radon",
    "Minkowski",
    "GaussianWidth",
    "Polygon",
    "AllWidths",
    "Dilation",
    "Cold",
    "Collect",
    "Tilt",
    "Retention",
    "Covers",
    "Carry",
    "TwoError",
    "Center",
    "SmallIdeal",
    "Charges",
    "LocalBounds",
    "Distinct",
    "PrimeFamily",
    "Liouville",
    "PrimeTests",
    "Unpinned",
    "Exposure",
    "Fiber",
    "Orthant",
    "Thresholds",
    "Saturation",
    "BinaryForms",
    "Degrees",
    "Intertwine",
    "Concave",
    "DualBlocks",
    "WordQuotient",
    "FarTerminals",
    "BlockSum",
    "SquareTest",
    "Escape",
    "Rays",
    "TiltedLimit",
    "Angles",
    "AppendLetter",
    "RelationBlock",
    "NextBlock",
    "FullAction",
    "Frames",
    "Normalize",
    "TowerBound",
    "Minorant",
    "SplitDigits",
    "Schedule",
    "PortFlux",
    "PortSigns",
    "PortRMS",
    "Upgrade",
    "PlaceBalance",
    "CommonMask",
    "LiftCaps",
    "FourSquares",
    "Pairing",
    "Shear",
    "Converter",
    "Polar",
    "Quadratic",
    "NaturalCopies",
    "ExtendPhase",
    "LocalPhase",
    "Nine",
    "FourierCode",
    "CharRank",
    "LossScale",
    "ProbeLoss",
    "Multipliers",
    "Intersections",
    "SteepLine",
    "Greedy",
    "TailCount",
    "Clip",
    "Optimal",
    "RequireColumn",
    "DeleteContract",
    "ReducePowers",
    "ColumnMaps",
    "RecordTest",
    "RecordInf",
    "StackBound",
    "StackTest",
    "RecordFamily",
    "RowIdeal",
    "BalancedRows",
    "JoinScore",
    "BestScore",
    "WordRows",
    "ScoreQuotient",
    "DigitCost",
    "CarryDigit",
    "CarryMoments",
    "CarryProduct",
    "CarrySeparate",
    "CarryDepth",
    "MinorTerm",
    "BasisPrice",
    "ThresholdMinor",
    "Extrusion",
    "TentRows",
    "DyadicLaw",
    "HingePrefix",
    "DemandRank",
    "DemandPick",
    "DemandColor",
    "DemandMix",
    "PairBalance",
    "TwoEnds",
    "PrimeMass",
    "MarkedProduct",
    "MarkedEstimate",
    "WedgeTail",
    "RankTail",
    "RankOneWord",
    "WordLine",
    "PairUpdate",
    "GapPolynomial",
    "SparseCuts",
    "DivisionRolle",
    "PositiveRays",
    "RayMoments",
    "RayChannel",
    "BinomialRatio",
    "LossGroups",
    "SixDivisor",
    "RadLog",
    "SixHeight",
    "SmithFour",
    "SixLoss",
    "SixWide",
    "SixSlope",
    "SixEndpoint",
    "SixCriterion",
    "SignedFour",
    "OneArray",
    "FourTest",
    "SharedAbc",
    "ContactBalance",
    "ContactMass",
    "ContactTriangle",
    "CoverRank",
    "CoverFiber",
    "CoverScore",
    "CoverRead",
    "CoverSubstitute",
    "SignedReading",
    "MassView",
    "DiskView",
    "MassPool",
    "MassInverse",
    "DiskPair",
    "DiskFamily",
    "ThreePositions",
    "PathRead",
    "PathExist",
    "WorstTwo",
    "PricePolynomial",
    "PrecisionRead",
    "PricePrecision",
    "PriceFactors",
    "PriceDecode",
    "PriceDigits",
    "LadderPrime",
    "LadderRound",
    "LadderTel",
    "LadderTail",
    "LadderLocal",
    "MatchWeights",
    "MatchRows",
    "MatchTest",
    "GateRatio",
    "GateLocal",
    "GateBound",
    "GateWires",
    "GateChoose",
    "GapSoft",
    "GapLaw",
    "GapUpper",
    "GapPeak",
    "GapApprox",
    "GapTail",
    "GapRecover",
    "BinaryGain",
    "BinarySlope",
    "BinaryScale",
    "BinaryLimit",
    "BinaryControl",
    "BinaryCompact",
    "TightIdentity",
    "TightWeights",
    "TightSpan",
    "TightFamily",
    "TightGram",
    "OrderRate",
    "OrderLog",
    "OrderScale",
    "OrderCompact",
    "OrderDecision",
    "OrderDense",
    "CycleSigned",
    "CycleProfiles",
    "CycleSeparate",
    "CycleBalance",
    "CycleSpan",
    "CycleLattice",
    "CycleDensity",
    "CycleMeasure",
    "CycleTriangle",
    "WireStrip",
    "WireBend",
    "WireSquare",
    "WireSlope",
    "WireGap",
    "WireCompact",
    "WireSmall",
    "TilePoly",
    "TileIdeal",
    "TileBudget",
    "TileValue",
    "TileCut",
    "TileFrame",
    "TileBoard",
    "TileEdge",
    "TileLoss",
    "TileHouse",
    "TileMass",
    "TileDeep",
    "TileSize",
    "MoveLine",
    "MoveSample",
    "MoveMany",
    "MoveKeep",
    "MoveWire",
    "MovePenalty",
    "MoveRead",
    "MoveProgram",
    "PairSlice",
    "PairLift",
    "PairCover",
    "PairTensor",
    "PairBinary",
    "PairDepth",
    "PairSwap",
    "PairNorm",
    "PairEight",
    "PairBlocks",
    "PairJoint",
    "PairPivot",
    "PairBasis",
    "PairAdapt",
    "PairRows",
    "PairFactor",
    "PairRaw",
    "PairProduct",
    "PairPrime",
    "WalshPlane",
    "WalshMove",
    "WalshSum",
    "WalshFour",
    "WalshWord",
    "WalshUpper",
    "WalshMass",
    "WalshBound",
    "WalshPrice",
    "WalshArray",
    "ShortBall",
    "ShortPack",
    "ShortBox",
    "ShortGap",
    "ShortCommon",
    "ShortMass",
    "ShortFrequent",
    "ExactProd",
    "ExactRows",
    "ExactColumn",
    "ExactBalance",
    "ExactEnergy",
    "ExactProject",
    "ExactComponent",
    "ExactRank",
    "ExactRead",
    "ExactPoly",
    "ExactMonomials",
    "ExactJoint",
    "ExactCramer",
    "ExactBasis",
    "ExactSign",
    "ExactWalsh",
    "VolumePivot",
    "VolumeHadamard",
    "VolumeMixed",
    "VolumeLower",
    "VolumeMod",
    "VolumeWords",
    "VolumeDiagonal",
    "VolumeDistance",
    "VolumeLabels",
    "PackDigits",
    "PackRead",
    "PackHeight",
    "PackTable",
    "PackImage",
    "LowerRule",
    "LowerRate",
    "LowerJoin",
    "LowerShift",
    "LowerSelect",
    "LowerMark",
    "FirstHigh",
    "FirstTilt",
    "FirstSplit",
    "FirstTest",
    "FirstPrice",
    "FirstAverage",
    "FirstGate",
    "FirstLane",
    "FirstCircuit",
    "FirstPath",
    "FirstResidue",
    "FirstJoint",
    "FirstTwo",
    "AscentLine",
    "AscentRat",
    "AscentDigits",
    "AscentRow",
    "AscentStep",
    "AscentStages",
    "AscentPrices",
    "AscentTrace",
    "AscentBase",
    "AscentIdeal",
    "AscentTogether",
    "LiftFuse",
    "LiftCompact",
    "LiftMean",
    "LiftCharge",
    "LiftTrace",
    "LiftCriterion",
    "LiftPeak",
    "LiftControl",
    "UnitEuclid",
    "UnitReal",
    "UnitReach",
    "UnitPeriod",
    "UnitRows",
    "UnitJoin",
    "UnitChoice",
    "UnitSquare",
    "UnitLoss",
    "UnitSharp",
    "QuadGroups",
    "QuadCombine",
    "QuadTree",
    "QuadCost",
    "QuadRoot",
    "QuadLeaf",
    "QuadAll",
    "QuadFee",
    "QuadEdge",
    "QuadLength",
    "QuadScale",
    "QuadDetect",
    "QuadPaid",
    "QuadWindow",
    "QuadInvisible",
    "ReadBasis",
    "ReadCount",
    "ReadForms",
    "ReadTest",
    "ReadRate",
    "ReadWitness",
    "ReadEquiv",
    "ReadExp",
    "ReadBound",
    "ReadSquare",
    "ReadInterval",
    "ReadProduct",
    "SameBits",
    "SameDigit",
    "SameExpand",
    "SameSymm",
    "SameNorm",
    "SamePull",
    "SamePrefix",
    "SameLower",
    "SameAffine",
    "SameOutput",
    "SameSize",
    "SameSchedule",
    "SameResult",
    "RayJoin",
    "RayTree",
    "RayGate",
    "RayThreshold",
    "RayUniform",
    "RayBudget",
    "RayMass",
    "RayRound",
    "RayProduct",
    "RayFree",
    "RayFactor",
    "WeightLimit",
    "WeightSlope",
    "WeightExact",
    "WeightRise",
    "WeightCompact",
    "WeightOptimal",
    "WeightRound",
    "WeightCut",
    "WeightResult",
    "WeightTogether",
    "WeightZero",
    "WeightExample",
    "TraceAlign",
    "TraceTilt",
    "TraceChange",
    "TraceRead",
    "TracePair",
    "TraceTail",
    "TraceIndicator",
    "MarkerSelect",
    "MarkerRead",
    "MarkerCount",
    "MarkerBox",
    "MarkerLine",
    "MarkerGrid",
    "MarkerMass",
    "MarkerScale",
)


def check_order(folder, modules):
    """Catch missing and late local imports before building the pinned dependencies."""
    seen = set()
    for mod in modules:
        if mod in seen:
            raise RuntimeError(f"Repeated module V88.{mod}")
        source = (folder / f"{mod}.lean").read_text(encoding="utf-8")
        for dep in re.findall(r"^\s*(?:public\s+)?import\s+(?:all\s+)?V88\.(\w+)", source, re.M):
            if dep not in seen:
                raise RuntimeError(f"V88.{mod} needs V88.{dep} earlier in MODULES")
        seen.add(mod)
    if {p.stem for p in folder.glob("*.lean")} != seen:
        raise RuntimeError("V88 module list is out of sync")


@contextmanager
def workdir(output):
    if output is None:
        with tempfile.TemporaryDirectory(prefix="v88-") as tmp:
            yield Path(tmp)
    else:
        folder = output.resolve()
        folder.mkdir(parents=True, exist_ok=False)
        yield folder


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("abc", type=Path, help="Checkout of lsernau/abc-lean at " + ABC)
    parser.add_argument(
        "--openai",
        type=Path,
        help="Read the pinned files from this local "
        "openai/math checkout instead of downloading them from the pinned commit",
    )
    parser.add_argument(
        "--roots",
        action="store_true",
        help="Also build and trace the upstream abc and RH proofs. This may take hours.",
    )
    parser.add_argument("--output", type=Path, help="Keep outputs at this NEW directory")
    args = parser.parse_args()
    check_order(HERE / "V88", MODULES)
    abc = args.abc.resolve()
    git = ["git", "-C", abc]
    if subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() != ABC:
        raise RuntimeError("Unexpected abc-lean commit")
    if subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=normal"]):
        raise RuntimeError("Use a clean abc-lean checkout")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "2")
    if os.name == "posix":
        import resource

        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024**2
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        if soft != resource.RLIM_INFINITY and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    run(
        abc,
        env,
        "lake",
        "build",
        "New.ModP.Family.Entropy",
        "New.Lift.FiltrationCone.LocalPairing",
        "New.Lift.Height.Lipschitz",
        "New.Model.Adelic.Main",
        "New.Model.Gaussian.Layout.Sums",
    )
    if args.roots:
        run(abc, env, "lake", "build", "Theorems.Abc", "Theorems.Riemann")
    # Use the compiler resolved for abc-lean, not the enclosing workspace.
    prefix = Path(
        subprocess.check_output(
            ["lake", "env", "lean", "--print-prefix"], text=True, cwd=abc, env=env
        ).strip()
    )
    lean = prefix / "bin" / "lean"
    checker = prefix / "bin" / "leanchecker"
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    version = subprocess.check_output([lean, "--version"], env=env, text=True)
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    base_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=abc, env=env, text=True
    ).strip()
    if set(p.stem for p in (PREVIOUS / "V87").glob("*.lean")) != set(LOCAL):
        raise RuntimeError("Module list is out of sync")
    with workdir(args.output) as folder:
        # Snapshot this round before the lengthy dependency and kernel replay.
        # The next checkpoint can then be edited while this build is running.
        (folder / "V88").mkdir()
        for mod in MODULES:
            name = Path("V88") / (mod + ".lean")
            shutil.copyfile(HERE / name, folder / name)
        check_order(folder / "V88", MODULES)
        shutil.copy2(HERE / "Audit88.lean", folder)
        if args.roots:
            shutil.copy2(HERE / "Source88.lean", folder)
        get_sources(folder, args.openai)
        get_books(folder, args.openai, MATH)
        (folder / "V87").mkdir()
        for mod in LOCAL:
            shutil.copyfile(PREVIOUS / f"V87/{mod}.lean", folder / f"V87/{mod}.lean")
        shutil.copy2(PREVIOUS / "Audit.lean", folder)
        env["LEAN_PATH"] = str(folder) + os.pathsep + base_path
        # leanchecker treats a target as a namespace prefix. Replay each
        # parent (notably Tensor.Layout) before any children are compiled,
        # so the invocation always sees exactly one target.
        for _, name in OPENAI + BOOKS:
            run(folder, env, lean, "-o", Path(name).with_suffix(".olean"), name)
            run(folder, env, checker, "-v", name[:-5].replace("/", "."))
        for mod in LOCAL:
            run(
                folder,
                env,
                lean,
                "-DwarningAsError=true",
                "-o",
                f"V87/{mod}.olean",
                f"V87/{mod}.lean",
            )
        run(folder, env, lean, "-DwarningAsError=true", "Audit.lean")
        # No local module name is a prefix of another.
        for mod in LOCAL:
            run(folder, env, checker, "-v", "V87." + mod)
        if args.roots:
            run(folder, env, lean, "-DwarningAsError=true", PREVIOUS / "Roots.lean")
        for mod in MODULES:
            name = Path("V88") / (mod + ".lean")
            run(folder, env, lean, "-DwarningAsError=true", "-o", name.with_suffix(".olean"), name)
        run(folder, env, lean, "-DwarningAsError=true", "Audit88.lean")
        for mod in MODULES:
            run(folder, env, checker, "-v", "V88." + mod)
        if args.roots:
            run(
                folder,
                env,
                lean,
                "-DwarningAsError=true",
                "-o",
                "Source88.olean",
                "Source88.lean",
            )
            run(folder, env, checker, "-v", "Source88")
    print("V87 and V88 proof replay completed")


if __name__ == "__main__":
    main()
