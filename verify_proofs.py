"""Build all four Lean libraries, audit every module and replay named results.

A replay checks the printed statements. Each project's lean/README.md
relates the formal hypotheses and conclusions to the paper.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

# Each group belongs to a single Lean library. A result replay checks the
# full dependency closure of these statements without printing every lemma.
RESULTS = {
    "ground": (
        "Dipolar.GroundStates.theorem_one",
        "Dipolar.CriticalField.theorem_two",
        "Dipolar.FermiGiuliani.conjecture_1_1",
    ),
    "field": (
        "Thermal.Grid.problem_one",
        "Thermal.FieldPressure.all_fields",
        "Thermal.FieldPressure.classical",
    ),
    "coexistence": (
        "Dipolar.OrbitInput.theorem_one",
        "Dipolar.Coexistence.transition",
        "Dipolar.FirstExcitation.spectrum",
        "Dipolar.FirstExcitation.selection",
        "Dipolar.OrdinarySelection.theorem_three",
        "Dipolar.StaggeredSelection.theorem_four",
        "Dipolar.SecondSelection.theorem_five",
        "Dipolar.EveryCrossing.theorem_six",
        "Dipolar.ExcitationDiagram.theorem_seven",
        "Dipolar.EveryHeat.all",
    ),
    "continuum": (
        "Continuum.SmoothEntropy.theorem_one",
        "Continuum.SmoothEntropy.operator",
    ),
    "lattice": (
        "Lattice.EdgeLaw.theorem_one",
        "Lattice.CrystalLaw.theorem_two",
        "Lattice.CrystalMain.sampling",
        "Lattice.Failure.theorem_three",
        "Lattice.FailureGap.robust",
        "Lattice.RationalSampling.criterion",
        "Lattice.RationalSampling.no_rational_normals",
        "Lattice.FiniteSampling.finite",
        "Lattice.FiniteSampling.bounded",
        "Lattice.ProbeLaw.universal_iff",
        "Lattice.ProbeLaw.witness",
        "Lattice.ProbeLaw.counts",
        "Lattice.EntropyProbe.generic",
        "Lattice.EntropyProbe.infinite_iff",
        "Lattice.EllipsoidModes.line",
        "Lattice.EllipsoidProbe.entropy",
        "Lattice.EllipsoidProbe.number",
        "Lattice.EllipsoidProbe.cooling",
        "Lattice.EllipsoidProbe.disk",
        "Lattice.RowTurns.scales",
        "Lattice.RowRate.both",
        "Lattice.RowMarginal.parseval_line",
        "Lattice.RowStrip.interior",
        "Lattice.RowSamples.cooling",
        "Lattice.RowFailure.common",
        "Lattice.RowDisk.formula",
        "Lattice.RowDisk.robust",
    ),
}

# Explicit names prevent silent loss of a proof when a module is edited.
TARGETS = {
    "Lattice.RowWords": [
        "count_pos", "label_lt", "read", "index_lt", "recover", "reconstruct", "many", "loss",
        "shift", "clear_spec", "robust",
    ],
    "Lattice.RowSigns": ["enlarge", "extend", "smooth"],
    "Lattice.RowTurns": [
        "site_add", "site_double", "density", "periodic", "stable", "available", "phases",
        "scales",
    ],
    "Lattice.RowRate": ["select", "recurrence", "lower", "both"],
    "Lattice.RowMarginal": [
        "measurable_vertical", "average", "character", "spectrum", "zero_coeff", "average_eq",
        "center", "parseval_line", "nonneg", "lower",
    ],
    "Lattice.RowStrip": ["measurable", "size", "supported", "bound", "inside", "full_mass", "interior"],
    "Lattice.RowGap": ["comparison", "first_variation", "zero", "variance_limit", "lower"],
    "Lattice.RowSamples": ["refine_pair", "fixed", "transfer", "cooling"],
    "Lattice.RowFailure": ["rigid", "no_fit", "every", "common"],
    "Lattice.RowDisk": ["one", "ht", "member", "slice", "second", "formula", "bound", "robust"],
    "Lattice.GenericSea": ["entire", "origin", "zeros", "scale", "bounded", "finite", "generic"],
    "Lattice.EntropyProbe": ["test", "smooth_scale", "generic", "small", "finite", "infinite_iff"],
    "Lattice.CapFold": [
        "outside", "inside", "nonneg", "regular", "window", "local_sum",
        "bounds", "endpoint", "expansion", "obstruction", "no_period",
    ],
    "Lattice.CapFourier": [
        "continuous", "vanishes", "summable", "shift", "translate", "difference",
        "period", "generate",
    ],
    "Lattice.BallSection": ["align", "positive", "cross_section", "slice", "marginal"],
    "Lattice.EllipsoidModes": [
        "translate", "pullback", "radial", "phase", "vec_ne", "transfer",
        "line", "generates",
    ],
    "Lattice.EllipsoidProbe": ["smooth", "counts", "entropy", "number", "cooling", "disk"],
    "Thermal.FieldMass": [
        "coefficient_pos", "damping_bound", "power", "shell_lower",
        "log_step", "log_floor", "logarithmic",
    ],
    "Thermal.FieldEnvelope": ["monotone", "positive", "scalar"],
    "Thermal.FieldModulus": ["factor_pos", "power_bound", "log_bound", "estimate"],
    "Thermal.FieldStrength": [
        "scale", "outer", "score_scale", "partition",
        "pressure", "mean", "ground",
    ],
    "Thermal.FieldPressure": [
        "limit", "unit_law", "regular", "derivative",
        "scaled", "spins", "ground_spins", "classical", "all_fields",
    ],
    "Lattice.LayerPeriods": ["forward", "zero_iff"],
    "Lattice.LayerGenerators": ["choose", "finite", "propagate"],
    "Lattice.LayerBasis": [
        "equation", "rank_bound", "generators", "avoid", "same_span", "position", "compress",
    ],
    "Lattice.FiniteSampling": ["determine", "criterion", "finite", "bounded", "universal"],
    "Lattice.BoxProbe": ["measurable", "arc_ne", "coefficient", "full", "specified"],
    "Lattice.CosineProbe": ["formula", "smooth", "step", "level", "regular", "sees"],
    "Lattice.ProbeLaw": ["exits_iff", "agreement", "universal_iff", "witness", "counts"],
    "Lattice.LayerAxis": ["decompose", "integer", "pair", "tied", "parallel", "test"],
    "Lattice.LayerHeights": ["measurable", "count", "bounded", "cyclic"],
    "Lattice.LayerOrthogonal": ["reversal_bound", "constant", "transfer"],
    "Lattice.LayerPacking": ["unique_height", "move_mass", "packed"],
    "Lattice.LayerSlice": ["measurable", "vanish", "slice", "narrow"],
    "Lattice.LayerSupport": ["transfer", "supported", "localized"],
    "Lattice.RationalSampling": ["automatic", "criterion", "agreement", "no_rational_normals"],
    "Lattice.FailureGap": [
        "moment", "area", "wave_int", "symmetric", "first_coefficient", "coefficient_bound",
        "lower", "slope", "obstruction", "robust",
    ],
    "Lattice.CrystalDefect": ["traces", "sampling", "number", "renyi", "result"],
    "Lattice.CrystalIncrement": ["exists_insertion", "limit", "compare"],
    "Lattice.CrystalMain": ["smooth", "occupation_shift", "sampling"],
    "Lattice.CrystalTrace": [
        "unique", "filled_trace", "entropy_trace", "entropy_iff", "number_trace", "number_iff",
    ],
    "Lattice.CrystalWindow": ["estimates", "all_shifts", "rotations"],
    "Lattice.LayerEmpirical": ["identify"],
    "Lattice.LayerExit": ["all_steps", "joint"],
    "Lattice.LayerLive": ["both", "unstable", "from_atoms", "all_near", "all_tied"],
    "Lattice.LayerMove": [
        "move_cont", "live_meas", "test_cont", "view_move", "biject", "tally", "estimate", "balance",
        "transport",
    ],
    "Lattice.LayerPair": ["meas", "symmetric", "evaluate", "integrate", "bound", "zero"],
    "Lattice.LayerStationary": ["tie_meas", "split_move", "shifted", "unchanged", "retain", "stationary"],
    "Lattice.CrystalLaw": ["polyhedral", "assemble", "theorem_two"],
    "Lattice.RotationCut": ["pullback", "preserve", "region_eq", "smooth", "op", "bounded", "inhabited"],
    "Lattice.RotationDirections": ["direction", "lattice_ne", "common"],
    "Lattice.RotationGroup": ["compact_orth", "haar_nonzero", "det", "mul", "inv", "continuous_apply"],
    "Lattice.RotationLaw": ["almost_every"],
    "Lattice.RotationLines": ["realize", "reflection", "lines", "proportional"],
    "Lattice.RotationNull": ["hyperplane", "fixed", "inverse"],
    "Lattice.RotationWidth": ["approximate", "equivariant", "flat"],
    "Lattice.TangentAverage": ["continuous", "sum", "bound", "mean", "limit"],
    "Lattice.TangentExit": ["vanishing", "prescribed", "exits"],
    "Lattice.TangentLaw": ["flat", "all_shifts", "regular"],
    "Lattice.TangentNull": ["flat_of_null", "forced", "constant", "transverse"],
    "Lattice.TangentPath": ["triangle", "count", "translate", "bound"],
    "Lattice.TangentStep": ["insert_one", "opposite", "vacant", "vanishes"],
    "Lattice.TangentWidth": ["cap", "flat", "integral_form", "zero"],
    "Lattice.RootAverage": ["at_root", "discrepancy", "test_cont", "localized"],
    "Lattice.RootBits": [
        "decode", "bit", "encode_cont", "encode_meas", "read", "gamma", "match_order", "continuous_cost",
    ],
    "Lattice.RootBorel": ["closed", "restrict", "pieces", "tiny"],
    "Lattice.RootCluster": ["support", "roots"],
    "Lattice.RootCompact": ["extract", "weak"],
    "Lattice.RootCost": ["layers", "regular_layers"],
    "Lattice.RootIdentity": ["below", "strict", "zero_at_complete", "zero_off", "active", "compare", "identity"],
    "Lattice.RootIntegral": ["supported", "identify", "limit", "entropy_limit", "variance_limit"],
    "Lattice.RootLayer": ["proj_meas", "occupied", "valid_meas", "cost_meas", "cost_bound"],
    "Lattice.RootLimit": ["state_borel", "weights", "extract", "localize", "formula"],
    "Lattice.RootMark": ["slow", "subsequence", "center", "live", "formula"],
    "Lattice.RootMix": ["ref_meas", "ref_on", "atom_meas", "apply_set", "mass", "integrate"],
    "Lattice.RootNormal": ["patch", "select", "eval", "height_meas", "order_meas"],
    "Lattice.RootNull": ["open_estimate", "vanish"],
    "Lattice.RootOrder": ["bounded", "partial_sum", "all_sum", "difference"],
    "Lattice.RootPlane": ["boundary", "plane"],
    "Lattice.RootProfile": ["inner", "profile", "from_atoms"],
    "Lattice.RootReference": ["open_split", "small", "full"],
    "Lattice.RootSelect": ["continuous_delta", "continuous_fixed", "cap", "close", "integrable", "replace"],
    "Lattice.RootSequence": ["mark_bound", "build", "pick"],
    "Lattice.RootSide": ["positive_unit", "high", "signs", "ordered", "nonconstant", "outer"],
    "Lattice.RootSlices": ["summable", "area", "estimate"],
    "Lattice.RootTransfer": ["entropy_cost", "variance_cost"],
    "Lattice.RootTypical": ["typical"],
    "Lattice.RootWeights": ["sweep", "weighted"],
    "Lattice.EdgeEuler": ["bound", "integrable", "derivative", "start", "infinity", "integral_delta"],
    "Lattice.EdgeExchange": [
        "double", "reflect", "mass", "inner", "inner_norm", "integrable", "swap", "symmetry", "whole",
    ],
    "Lattice.EdgeFormula": ["entropy_b", "variance_b", "angular", "split", "variance_formula", "entropy_formula"],
    "Lattice.EdgeGap": ["radius_pos", "spectrum", "integrable", "subtract", "gap"],
    "Lattice.EdgeLaw": ["smooth", "poly", "regular_dispersion", "theorem_one"],
    "Lattice.EdgeOscillation": ["eq", "price_nonneg", "lipschitz", "bound"],
    "Lattice.EdgeSampling": ["warm_entropy", "warm_variance", "resize", "entropy_estimate", "variance_estimate"],
    "Lattice.EdgeVariance": ["point", "integrable", "finite", "evaluate", "formula"],
    "Lattice.EdgeWindow": [
        "positive", "measurable", "even", "norm", "scaled_integrable", "unit", "relation", "integrable",
        "integral",
    ],
    "Lattice.Pulse": [
        "representation", "reflect", "equal", "ends", "positive", "integrable", "le_one", "near_zero",
        "near_one", "power",
    ],
    "Lattice.PulseBand": [
        "translate", "delta", "tails", "bounded", "measurable", "integrable", "price_nonneg", "tail",
        "volume_bound", "uniform", "quadratic",
    ],
    "Lattice.PulseBoundary": [
        "ready", "entropy_ready", "variance_ready", "occupation_eq", "local_formula", "direction",
        "formula", "identify",
    ],
    "Lattice.PulseBounds": ["reduce", "build", "subtract", "entropy_model", "variance_model", "excess"],
    "Lattice.PulseConstant": ["diff", "subtracted", "total_difference", "identity"],
    "Lattice.PulseContinuity": [
        "continuous_on", "sigmoid_unit", "spike_integrable", "continuous", "merge", "compare", "nonneg",
        "close",
    ],
    "Lattice.PulseExterior": ["away", "bound", "vanishes", "limit"],
    "Lattice.PulseHolder": ["exists_entropy", "diameter", "variance", "half", "bound"],
    "Lattice.PulseIntegral": [
        "majorant_integrable", "dominate", "local_bound", "global_bound", "measurable", "integrable",
        "even", "both",
    ],
    "Lattice.PulseKernel": [
        "logistic", "unit", "continuous", "reflect", "variance", "edge_unit", "edge_value", "edge_close",
        "far", "symmetric", "cancellation",
    ],
    "Lattice.PulseLaw": ["explicit", "smooth", "poly"],
    "Lattice.PulseLine": [
        "mass_nonneg", "indicator", "jump_integrable", "jump_mass", "measurable", "even", "residual",
        "integrable", "large", "small", "zero",
    ],
    "Lattice.PulseNormal": ["speed", "measurable", "integrable", "normal", "integrate"],
    "Lattice.PulseRay": ["measurable", "ray_measurable", "bound", "limit", "ray_bound", "area"],
    "Lattice.PulseScaling": ["density_zero", "rescale", "bound", "integrable", "integrate"],
    "Lattice.PulseSecant": [
        "distance", "secant", "squeeze", "density_close", "decay_close", "gap", "average", "chord",
    ],
    "Lattice.PulseSigned": ["split", "range", "part_integrable", "expand"],
    "Lattice.PulseSlice": [
        "decay_shift", "slope_scale", "norm_scale", "level", "bound", "measurable", "integrable",
        "undilated", "dilate",
    ],
    "Lattice.PulseSlope": [
        "mass_pos", "equal", "mass", "monotone", "scaled_mass", "price_pos", "variation", "weighted",
    ],
    "Lattice.PulseSmall": ["cost_pos", "product", "oscillation", "quadratic", "variance"],
    "Lattice.PulseSurface": ["split", "uniform", "convergence"],
    "Lattice.PulseTangent": ["shrink", "linear", "jacobian", "active", "tangent", "point", "limit"],
    "Lattice.CoolCriterion": ["smooth", "uniform_variance", "poly", "tail", "smooth_sequence"],
    "Lattice.CoolEndpoint": ["passage", "exists_endpoint", "smooth", "poly"],
    "Lattice.CoolEntropy": ["join", "smooth", "poly"],
    "Lattice.CoolLaw": ["smooth", "poly"],
    "Lattice.CoolLimit": ["tends", "sizes", "interval", "limit", "endpoint", "rate", "balance", "power"],
    "Lattice.CoolRate": ["shift", "cold", "lower", "both"],
    "Lattice.CoolSample": ["volume_bound", "cost"],
    "Lattice.CoolSequence": ["vanishing", "averaged", "point", "transfer"],
    "Lattice.CoolTrace": ["entry", "square_entry", "row", "rows", "variance_bound", "unit", "joint", "zero"],
    "Lattice.CoolVariance": ["smooth", "poly"],
    "Lattice.SampleDirection": ["moment", "formula", "warm", "combined"],
    "Lattice.SampleEstimate": [
        "of_all", "enlarge", "center", "mean_bound", "compose", "change", "shrink", "combine",
    ],
    "Lattice.SampleOscillation": ["changes", "lipschitz", "bound"],
    "Lattice.SampleRemainder": ["warm", "smooth", "poly"],
    "Lattice.SampleVariance": ["smooth", "poly"],
    "Lattice.SampleWarm": ["join", "smooth", "poly"],
    "Lattice.SlabFaces": [
        "norm_cast", "frame", "separation", "full", "close", "from_area", "stability", "union_cost",
        "boundary",
    ],
    "Lattice.SlabLocal": ["center", "cover", "count", "budget", "same_pattern", "both"],
    "Lattice.SlabResponse": ["shift", "control", "restrict_gap", "response", "bounds"],
    "Lattice.SlabThin": ["smooth", "flat", "region_window", "sampling"],
    "Lattice.BoxApprox": ["radius", "large", "rates"],
    "Lattice.BoxBoth": ["exterior", "both", "uniform"],
    "Lattice.BoxCharge": ["exists_cap", "target_pos", "weak", "hot", "near", "far"],
    "Lattice.BoxEnergy": [
        "positive", "reach", "span_bound", "span_product", "width", "slope", "cost_comparison",
        "mass_comparison",
    ],
    "Lattice.BoxIntegrated": ["square", "small", "estimate", "flat"],
    "Lattice.BoxMetrics": ["count", "separator", "edge_bound", "current", "summary"],
    "Lattice.BoxMoment": ["support", "raw", "mass_bound", "contraction", "smoothing", "pointwise", "moment"],
    "Lattice.BoxProfiles": [
        "inside", "card", "packet", "plan", "radius", "moment", "fixed", "in_unit", "tag_unit",
        "abs_unit", "convex", "logarithmic",
    ],
    "Lattice.BoxQuiet": [
        "join", "good_unit", "mask_unit", "off", "witness", "agree", "smoothed", "far_support", "inner",
    ],
    "Lattice.BoxResidual": ["mass_le", "second_le", "movement", "packing", "residue"],
    "Lattice.BoxSaving": ["count", "mass_bound", "second_bound", "first_bound", "save"],
    "Lattice.BoxScale": ["positive", "large", "two", "one", "cap", "bounds", "choose"],
    "Lattice.BoxScreen": ["bounds", "one", "site", "range", "separated", "radius", "count", "moment"],
    "Lattice.BoxSeries": [
        "injective", "card", "radius", "factors", "norm_one", "dir_unit", "telescope", "dir_decay",
        "unit", "coordinate", "decay", "series", "continuous", "square",
    ],
    "Lattice.BoxSmooth": [
        "constant", "mono", "range", "range_smooth", "fixed", "support", "translate", "average_on",
        "smooth_on",
    ],
    "Lattice.WaveAverage": ["int", "square", "mixture", "shifted"],
    "Lattice.WaveBare": ["total", "strong", "weak", "single", "local_bound"],
    "Lattice.WaveCone": ["floor_bound", "exists_line", "pack"],
    "Lattice.WaveData": ["exists_unit", "complement", "transfer", "estimate"],
    "Lattice.WaveDisjoint": ["cutoff", "double", "point", "count", "combine"],
    "Lattice.WaveEdge": ["skew", "selected", "remote", "combine"],
    "Lattice.WaveFrequency": ["angle", "oscillation", "lower", "translation"],
    "Lattice.WaveGenerator": ["realize", "defect", "bare", "mixed"],
    "Lattice.WaveInteraction": [
        "cost_symm", "cost_pos", "flip", "exact_phase", "vanish", "ordered", "phase_small", "below",
        "bounded", "change_pos", "change", "p_flip", "p_tail", "envelope", "increments",
    ],
    "Lattice.WaveKernel": [
        "bounded", "realize", "square", "site", "of_sites", "bound", "congr", "row_int", "sub", "add",
        "scale", "left", "right",
    ],
    "Lattice.WaveLift": ["project", "entry", "size", "small", "wrap_add", "wrap_sub", "linear", "mixed", "profile"],
    "Lattice.WaveMoments": ["row", "bound", "variation", "pointwise", "commute"],
    "Lattice.WavePacket": [
        "continuous_poly", "smooth", "symmetry", "vector", "entry", "acts", "parseval", "mass", "shift",
    ],
    "Lattice.WavePacking": ["budget_pos", "continuous_row", "charge", "packed", "remote", "integrated", "defect"],
    "Lattice.WavePhase": [
        "odd", "away", "identity", "one_le", "decreasing", "positive_gap", "gap", "clip", "radial",
        "clip_gap", "lipschitz", "continuous",
    ],
    "Lattice.WaveProduct": ["major", "product", "form", "skew", "orbit"],
    "Lattice.WaveThermal": ["scalar", "step_bound", "modulus"],
    "Lattice.HilbertFlow": [
        "batch_bound", "gronwall", "variation", "transport_bound", "transport_comm", "displacement",
    ],
    "Lattice.HilbertToll": [
        "squared", "mono", "test", "of_test", "zero", "add", "sub", "neg", "scale", "batch_mul", "left",
        "of_dual", "dual", "right",
    ],
    "Lattice.HilbertTransport": [
        "riccati_sub", "transformed", "evolution", "perturbed", "lipschitz", "forcing_bound", "estimate",
    ],
    "Lattice.SiteDiagonal": [
        "single", "unit", "scale", "add", "sub", "mul", "neg", "eq", "commute", "zero", "on_point",
        "norm", "exists_op", "star", "effect", "powers", "exponential",
    ],
    "Lattice.TiltAlgebra": ["first", "last", "inv", "push", "change", "from_factor", "compare", "compare_back"],
    "Lattice.TiltConclusion": ["reduce", "comparison", "screened"],
    "Lattice.TiltCorners": [
        "positive", "point_system", "point_fixed", "cut_sq", "sum_eq", "lower", "flip", "upper",
        "transport_inverse", "reverse", "difference",
    ],
    "Lattice.TiltFrame": [
        "inv", "root_bound", "mul_norm", "factor_bound", "entry_bound", "exit_bound", "solve",
        "approximation", "commutator",
    ],
    "Lattice.TiltGram": ["half", "column", "bounded", "base", "cut_frame", "pencil", "entry", "mass", "bare"],
    "Lattice.TiltInputs": ["contraction", "tagged", "probes", "screen", "setup", "zero_orbit", "response"],
    "Lattice.TiltLocal": [
        "transfer", "first", "last", "identity", "cost", "change_bound", "shift_norm", "estimate",
    ],
    "Lattice.TiltMass": ["amplitude", "factor", "exact_mass", "response"],
    "Lattice.TiltProbes": ["corners", "crop", "carried", "placed", "replace"],
    "Lattice.TiltProfile": [
        "profile_unit", "level", "level_bound", "exists_tilt", "root_acts", "shift_acts", "shift_eq",
        "weights_acts", "log_shift", "data",
    ],
    "Lattice.TiltRate": ["arithmetic", "flat"],
    "Lattice.TiltResolve": ["pair", "pulled", "push_bound", "resolvent", "scaled", "data"],
    "Lattice.TiltTransfer": [
        "fixed", "product", "difference", "extend", "move", "take", "product'", "base", "bracket_norm",
        "smooth",
    ],
    "Lattice.FiniteToll": ["rows", "adj", "basis_cost", "observed"],
    "Lattice.FlowBoth": ["disjoint_outside", "transfer"],
    "Lattice.FlowBudget": ["variance_bound", "marker_bound", "amplitude"],
    "Lattice.FlowConjugate": [
        "residual_zero", "exp_half_product", "exp_half_hasDerivAt", "exp_neg_half_hasDerivAt",
        "source_hasDerivAt", "factor_hasDerivAt", "residual_hasDerivAt", "exp_opposite", "transport_zero",
        "transport_fixed", "transport_add", "transport_sub", "transport_smul", "transport_mul",
        "transport_riccati", "transport_defect", "transport_hasDerivAt", "transport_hasDerivAt_riccati",
    ],
    "Lattice.FlowCrops": ["assemble", "transfer"],
    "Lattice.FlowEstimate": [
        "transport_bound", "coefficient_bound", "factor_bound", "residual_bound", "residual_eq_zero",
        "exp_sub_one_bound", "gronwall_zero_bound", "norm_bound_on", "norm_bound", "pow_norm_bound",
        "exp_norm_bound",
    ],
    "Lattice.FlowExterior": ["complement", "finite", "limit", "bound", "trace_remainder"],
    "Lattice.FlowFamily": ["inputs", "average", "sample", "smooth_limits", "poly_limits"],
    "Lattice.FlowLogistic": [
        "interaction_formula", "density_formula", "exp_half_le_two", "half_exp_sum_bound",
        "interaction_midpoint", "density_mass", "residue_pointwise", "residue_integrable",
        "residue_integral_bound", "p_continuous", "p_nonneg", "p_le_one", "interaction_nonneg", "c_zero",
        "c_odd", "c_bound_pos", "c_bound", "phase_identity", "residue_eq_zero", "residue_eq_interaction",
        "cδ_measurable",
    ],
    "Lattice.FlowMarker": [
        "self", "apply_sign", "twice", "commute", "plus", "minus", "separates", "union", "norm_add",
        "sign_difference",
    ],
    "Lattice.FlowMixed": ["mixed_trace", "mixed_residue"],
    "Lattice.FlowNormalization": ["log_lower", "allowance_pos", "budget", "shrink", "undo", "transfer"],
    "Lattice.FlowRank": ["low_card", "residual", "total", "uniform", "bounds"],
    "Lattice.FlowResponse": ["regular_frame", "regular", "average", "reference", "estimate", "controls"],
    "Lattice.FlowSpatial": ["project", "projection", "compact", "action", "represents"],
    "Lattice.Propagation": [
        "near_add", "local_mono", "local_mul", "acts_mul", "mon", "mul", "scalar", "add", "band",
        "injective", "unique", "op_acts",
    ],
    "Lattice.PropagationFaces": [
        "mem_layer", "covers_box", "card_face", "card_layer", "low_box", "covers_low", "normalized",
    ],
    "Lattice.PropagationFourier": [
        "shift_acts", "wave", "scaled", "real_wave", "sum", "partial_narrow", "partial_continuous",
    ],
    "Lattice.PropagationRange": [
        "observe", "outside", "support", "sign_bound", "comm_bound", "quotient", "approximate",
    ],
    "Lattice.PropagationResidue": ["point_bound", "rows", "difference", "cost"],
    "Lattice.PropagationScale": ["power_error", "choose", "squash"],
    "Lattice.PropagationSmooth": [
        "envelope_nn", "moment", "mem_cube", "beyond", "tail", "truncation", "dispersion",
    ],
    "Lattice.PropagationThermal": ["chart", "triangle", "clipping", "approximable"],
    "Lattice.RationalCenter": ["squash_unit", "squash_lipschitz", "series_bound", "core_bound"],
    "Lattice.RationalDegree": [
        "continuous", "neg", "sub", "div", "power", "sum", "prod", "taylor", "dyads", "degree",
        "radius_le", "bottom_pos", "fraction", "approx_continuous",
    ],
    "Lattice.RationalGate": ["gate_unit", "approx_unit", "gate_small", "gate_large", "crude", "error"],
    "Lattice.RationalTail": [
        "product_nn", "side_nn", "side_pos", "denominator", "step_unit", "step_neg", "weak", "strong",
        "dyadic", "step_small", "p_neg", "p_small", "step_bound",
    ],
    "Lattice.RationalThermal": ["growth", "p_order", "p_lip", "global", "thermal"],
    "Lattice.CropBalance": ["select", "rate"],
    "Lattice.CropCurvature": [
        "sum_bound", "second_scaled", "curvature", "pattern_full", "mixed_empty_left",
        "mixed_empty_right", "inactive_zero", "local_bound",
    ],
    "Lattice.CropDensity": [
        "variance_subextensive", "subextensive_of_bound", "entropy_subextensive", "entropyM_subextensive",
        "entropy_taylor", "entropy_integrable", "entropy_bounds", "variance_invariant", "variance_empty",
        "entropy_invariant", "entropy_empty", "entropyM_invariant", "entropyM_empty",
    ],
    "Lattice.CropDrift": ["constants", "abs_integrable", "close", "three", "fluctuation", "uncenter", "double"],
    "Lattice.CropGeometry": ["distance_eq", "shift_distance", "smooth", "smooth_short", "poly"],
    "Lattice.CropLimit": [
        "crop_value_limit", "value_limit", "estimate_limit", "mem_axisBox", "card_axisBox", "rect_eq",
        "mem_rect", "rect_card", "toNat_real", "floor_offset_limit", "anchor_card_limit",
        "rect_card_limit", "rect_card_bound", "rect_diameter", "retained_eq", "rect_retained_limit",
        "rect_crossing_limit", "pattern_filter_image", "bound_nonneg", "abs_le_bound", "crop_bound",
        "anchor_error", "crop_error", "score_eq",
    ],
    "Lattice.CropLocalRate": [
        "uniform", "pointwise", "radius_ge_one", "price_nonneg", "rect_card_max", "rect_radius",
        "cap_rect", "stencil_price", "normalized_price", "mean_value", "width_drift",
        "deviation_width_eq", "width_integrated", "width_pointwise", "scaled_pointwise",
        "scaled_integrated",
    ],
    "Lattice.CropLocalization": [
        "telescope", "rect_double", "value_double", "scaled_estimate", "scaled_double", "increment",
        "bound", "uniform",
    ],
    "Lattice.CropRate": ["average", "weaken", "sample"],
    "Lattice.CropRemainder": [
        "subextensive_sub_mul", "invariant_sub_mul", "q_invariant", "m_invariant", "q_empty", "m_empty",
        "q_subextensive", "m_subextensive", "rule_card_bound", "variance_card_bound",
        "entropy_card_bound", "entropyM_card_bound", "uniformConstant_nonneg", "uniform_abs_bound",
        "mean_sub_mul", "variance_mean", "q_mean_limit", "m_mean_limit",
    ],
    "Lattice.CropRemainderPoly": ["variance_mean", "q_mean_limit", "m_mean_limit", "uniform_tube"],
    "Lattice.CropSecond": [
        "second_eq", "second_eq_and_summable", "mem_rect", "mem_updated_rect", "width_add_one",
        "width_add_two", "width_ge_r", "step_self", "step_other", "mem_shifted_rect", "low_subset",
        "middle_subset", "high_subset", "low_high_separation", "disjoint_low_middle",
        "disjoint_middle_high", "disjoint_low_high", "partition", "middle_eq", "low_middle_eq",
        "high_middle_eq", "score_eq", "pattern_translate", "score_translate", "mixed_local_eq",
        "mixed_summable", "mixed_abs_summable", "mixed_sum",
    ],
    "Lattice.CropTransfer": [
        "mean_estimate", "deviation_all", "pointwise", "integrated", "mean_sites", "pointwise_sites",
        "integrated_sites", "mean_compare", "mean_sites_compare", "slope_valid", "delta_bound",
        "slope_integrable", "delta_integrable", "integral_delta", "delta_l1", "all_bound",
        "all_integrable", "integral_all", "all_l1", "all_sub", "all_factor",
    ],
    "Lattice.CropTube": [
        "active_of_thin", "common_radius", "active_smooth", "active_flat", "rect_bound",
        "shifted_rect_bound", "mem_active", "stable", "active_bound", "reach_pos", "shift_bound",
        "point_dist", "tube_measurable", "tube_volume", "tube_finite", "cover", "normalized_volume",
        "sample_norm", "sample_card", "difference_bound",
    ],
    "Lattice.FacetCrossover": [
        "crossover", "zero_crossover", "spatial_difference", "expression_bound", "regular_dispersion",
        "regular_energy",
    ],
    "Lattice.FlowHessian": [
        "potential_eq", "response_eq", "difference", "site", "identity", "frame_union", "weight_union",
        "weight_apply", "frame_apply", "frame_subtype", "weight_represents", "frame_symmetric",
        "frame_form", "effect_of_represents", "restricted_effect", "pencil_effect", "inverse_symmetric",
        "dressed_symmetric", "weighted_square",
    ],
    "Lattice.FlowRelative": [
        "distance_nonneg", "coeff_bound", "trace_bound_of_control", "trace_bound", "scalarMat_hermitian",
        "scalarMat_eigen", "scalar_bound_of_control", "entropy_integrable", "abs_diff_le_one",
        "bulk_bound_of_control", "excess_bound", "op_sub", "op_eigen", "represents", "op_column",
        "op_column_bound", "column_cost", "matrix_bound",
    ],
    "Lattice.FlowVariance": ["swap", "union_left", "union_right", "trace", "bulk", "formula"],
    "Lattice.PatternAverage": [
        "spatial_dyadic", "mean_dyadic", "periodization", "pattern_measurable", "spatialValue_measurable",
        "spatialValue_bound", "spatialValue_integrable", "sampled_value", "mean_eq",
    ],
    "Lattice.PatternBill": [
        "pool_nonempty", "pool_radius", "uniform", "continuum_linear", "crossing_linear",
        "amplified_difference", "bill_bound",
    ],
    "Lattice.PatternChord": [
        "alternating_stationary", "frontier_near", "zero_derivative_bound", "local_alternating",
        "uniform_alternating", "line_sub", "line_dist", "param_bound", "line_dist_bound", "zero_frontier",
        "line_taylor", "height_bound", "derivative_two_zeros", "foot_near", "uniform",
    ],
    "Lattice.PatternCompare": ["smoothing", "move", "stretch"],
    "Lattice.PatternContrast": [
        "summable_shift_difference", "summable_pool_difference", "sum_pool_difference",
        "difference_summable", "difference_bound", "contrast_empty", "contrast_summable",
        "contrast_shift", "second_difference_eq", "second_difference_summable", "second_difference_bound",
        "shifted_card", "shifted_diff_card", "diff_shifted_card", "pool_eq", "contrast_eq",
        "sum_diff_cancel", "contrast_difference_eq", "contrast_difference_pointwise",
    ],
    "Lattice.Pattern": [
        "changed_nonneg", "changed_sum", "row_lipschitz", "cost_lipschitz", "row_support", "row_summable",
        "cost_zero", "indicator_sum", "shiftStep_sum", "row_shift", "cost_shift", "row_double",
        "cost_double",
    ],
    "Lattice.PatternCube": [
        "box_card", "coordinate_norm", "box_norm_bound", "inside_box", "coordinate_card",
        "coordinate_card_real", "fraction_bounds", "fraction_deficit", "one_sub_prod_le_sum",
        "crossing_ratio", "crossings_bound",
    ],
    "Lattice.PatternDyadic": ["pool_ratio", "stretch_bound", "penalty_bound", "drift"],
    "Lattice.PatternExits": [
        "mem_spread", "mem_spreadFiber", "spread_count_generic", "fiber_index_bound", "spread_count",
        "fiber_start_bound", "spread_count_starts", "mem_exits", "mem_bad", "mem_good", "good_subset",
        "good_inner", "good_outer", "card_partition", "good_shift_mem", "good_shift_injective",
        "good_exits_bound", "exits_bound",
    ],
    "Lattice.PatternFluctuation": [
        "mean_absolute", "pointwise", "norm_difference", "double_sum_bound", "pool_ratio",
        "surrogate_pair", "deviation_reduction", "bounded_penalty", "mean_smoothing_bound",
        "global_short_bound", "pointwise_smoothing_bound",
    ],
    "Lattice.PatternLoss": [
        "contrast_lower", "loss_bound", "summable_hit", "hit_sum", "summable_hit_shift", "hit_shift_sum",
        "summable_hit_difference", "hit_difference_identity", "hit_difference_sum", "hit_image_sub",
        "distance_shift", "pool_real", "contrast_real", "summable_pool", "summable_pool_shift",
        "summable_contrast", "summable_contrast_abs", "loss_nonneg", "summable_shift_difference",
        "shift_difference_sum", "summable_loss", "loss_sum", "summable_variation",
        "variation_subadditive", "variation_nsmul", "variation_comparison", "contrast_variation",
        "hit_scaled_variation", "pool_error",
    ],
    "Lattice.PatternMeasure": [
        "score_stretch_pointwise", "mean_score_stretch", "mean_crossings", "mean_crossingDefect",
        "smoothing_pointwise", "mean_smoothing", "stretch_pointwise", "mean_stretch",
    ],
    "Lattice.PatternSection": [
        "amplified_positive", "short_discrepancy_of_bound", "uniform_short_discrepancy", "affine_site",
        "affine_next", "sampled_line", "exit_multiplicity", "nsmul_inj", "spread_card",
        "uniform_amplification", "point_step", "point_back", "point_step_scaled", "point_back_scaled",
        "bad_point_near", "physicalTube_measurable", "physicalTube_volume", "physicalTube_finite",
        "physicalTube_bound", "cardinal_near_frontier",
    ],
    "Lattice.PatternSort": [
        "levels_congr", "sorting_levels", "cost_eq_levels", "sorting", "count_le", "count_eq",
        "cross_le_cross", "count_erase", "cross_erase", "levels_min", "row_error", "summed_error",
        "discordance_erase", "count_pool", "cost_congr", "loss_eq_cross", "local_sorting",
    ],
    "Lattice.PatternSupport": [
        "empty_of_not_mem", "local_zero", "local_summable", "crop_summable", "translated",
        "translate_sum", "blur_summable", "blur_sum", "sum_estimate",
    ],
    "Lattice.SectionCrossover": [
        "thermal_variance", "zero_crossover", "crossover", "coordinates_crossover", "all_discrepancy",
        "aggregate_absolute", "uniform_sampling",
    ],
    "Lattice.CrossBalance": [
        "constant_ge_first", "balance_independent", "cold_independent", "balance", "cold", "scale_one", "scale_small", "scale_large", "scale_error", "scale_shift", "mismatch_const", "mismatch_bound_at_scale",
    ],
    "Lattice.CrossCooling": [
        "cooling_bound", "sq_difference", "square_increment_integrable", "deficit_difference", "pair_swap", "angular_mass", "average_difference",
    ],
    "Lattice.CrossCriterion": ["occupancy", "zero", "mean_error", "criterion", "extra_cost"],
    "Lattice.CrossDifference": [
        "deficit_range", "kernel_difference", "difference", "spatial_difference", "width_abs_scale", "width_normal_integrable", "rate_ratio", "line_cancel", "mean_cancel", "weighted_kernel", "width_bound", "slice_envelope", "adjustment_integrable",
    ],
    "Lattice.CrossKernel": [
        "difference_even", "frullani_eq_difference", "difference_half", "difference_integrable", "integrable", "integral_difference", "integral_abs_ordered", "integral_abs_difference", "integrable_abs_difference", "frullani_nonneg", "frullani_interval", "half_ordered", "half", "weight_continuous", "weight_locally_integrable", "weight_zero_limit", "weight_infty_limit", "sinh_le_x_cosh", "sinh_div_monotone", "weight_antitone", "kernel_even", "kernel_weight", "kernel_antitone",
    ],
    "Lattice.CrossLeading": ["leading_eq", "speed_inverse_bound", "spatial_difference"],
    "Lattice.CrossPoly": [
        "prism_measurable", "prism_bounded", "prism_finite", "base_finite", "base_measurable", "prism_volume", "part_finite", "area_finite", "area_formula", "half_area_width", "integrated_peak", "identity", "normalSeries_integral", "directional_monomial_integrable", "B_monomial", "loss_individual_limit", "gain_individual_limit", "surface_cancel", "loss_cancellation", "count_domination", "exists_cover", "sign_sq", "sign_abs", "normal_unit", "graph_height", "graph_height_abs", "graph_zero_iff", "foot_continuous", "foot_mem_plane", "foot_shift", "height_shift", "localBelow_open", "away_iff", "away_measurable", "face_measurable", "shape_frontier", "face_frontier", "face_bounded", "response_limit", "response_domination", "higher", "exit_norm", "slab_norm", "equality_off_edges", "point_error", "actual_measured", "actual_finite", "error_integral", "near_sides", "local_shape", "agrees_local", "nonconstant_shape", "shape_from_face", "near_of_plane", "unique_near", "only_plane", "foot_away", "displacement_bound", "exit_opposite", "exit_near", "exit_to_slab", "slab_shape", "slab_to_exit", "opposite_height", "slab_unique", "halfArea_finite", "positiveWidth_integrable", "positiveWidth_scale", "half_width", "peak_singleton", "positiveWidth_singleton", "loss_singleton", "small_positive", "loss_even", "small_width", "width_bound", "spectral_models", "exists_area_model", "peakWidth_nonneg", "peakWidth_le", "heights_measurable", "heights_bounded", "heights_bound", "heights_volume", "slab_measurable", "slab_finite", "slab_volume", "affine_shift", "mem_scaled", "local_exit_iff", "symm_polynomial_mean_limit", "symm_limit_of_pointwise", "symm_limit", "entropy_symmetric", "thermal_variance", "cold_variance", "uniform_long_defect", "short_discrepancy_of_bound", "all_discrepancy", "aggregate_absolute", "uniform_sampling", "uniform_turns", "faceTest_continuous", "prism_sum", "uniform", "uniform_loss", "uniform_gain", "first_variation", "loss_first_variation", "gain_first_variation", "one_linear_bound", "scaled_exit_union", "linear_bound", "warm_monomial_limit", "exteriorTerm_real", "exterior_monomial_limit", "monomial", "power", "polynomial", "variance_limit", "entropy_limit", "directional_polynomial_integrable", "B_polynomial", "B_variance_nonneg", "B_variance_formula", "B_sub", "B_bound_of_taylor", "entropy_approx_bound",
    ],
    "Lattice.CrossPsi": [
        "measurable_integrand", "integrable_inner", "inner_nonneg", "inner_bound", "measurable_inner", "integrable_outer", "psi_nonneg", "psi_bound", "gap_nonneg", "gap_even", "gap_zero", "gap_measurable", "sinh_le_t_cosh", "t_exp_neg_le_sinh", "primitive_range", "primitive_derivative", "gap_continuousOn", "interval_bound", "gap_one_integral", "gap_scale", "gap_integral",
    ],
    "Lattice.CrossUniversal": [
        "mean_abs_triangle", "crossover", "psi_linear_bound", "expression_bound", "zero_crossover",
    ],
    "Lattice.LevelCold": [
        "seaSet_measurable", "increment_periodic", "cost_nonneg", "local_residue", "width_bound", "profile", "projection", "profile_and_projection", "averaged_of_model", "smooth_averaged", "square_diff_le", "increment_square_integrable", "increment_difference", "cooling_increment_bound", "cooling_increment", "normalMap_measurable", "width_normals", "normal_projection", "normalTerm_measurable", "normalTerm_bound", "normalTerm_integrable", "mean_normal", "mean_normal_zero", "cooling_normal",
    ],
    "Lattice.CrossVariance": [
        "crossover_model", "crossover", "loss_upper", "normals_of_model", "normals", "mean_forecast", "forecast_expression", "averaged", "total_weight_le", "aggregate_negative", "bounded_shift", "unitCell_measurable", "unitCell_volume", "real_shift_mean", "mean_abs_from_lower", "smooth_absolute_sampling",
    ],
    "Lattice.LevelBounds": [
        "uniform_vertical", "uniform", "strip_compact", "strip_subset", "vertical_subset", "uniform_jacobian", "jacobian_upper", "contDiff_det", "signedJacobian_contDiffAt", "band_open", "maps_band", "jacobian_continuousAt", "derivative_inverse", "jacobian_pos",
    ],
    "Lattice.LevelChart": ["periodic", "exists_coordinates"],
    "Lattice.LevelCooling": [
        "tail_range", "tail_integrable", "tail_integral", "tail_le", "scalar_error", "tail_measurable", "tail_on_torus_integrable", "tail_volume", "cold_admissible", "distance_pointwise", "distance_integrable", "distance_bound", "variance_pointwise", "variance_integrable", "variance_bound", "constant_nonneg", "test_bound", "outside_level", "level_measurable", "level_volume", "zero_level",
    ],
    "Lattice.LevelCrossover": ["regular"],
    "Lattice.LevelExchange": [
        "band_open", "flip_band", "flip_involutive", "band_translate", "flip_translate", "flip_smooth", "smooth_invFunOn", "exchange_image", "swap_of_K", "exists_swap_of_K", "exists_swap",
    ],
    "Lattice.LevelIntegral": [
        "swap_integral", "cell_measurable", "band_measurable", "band_shift", "unitCell_unique", "cell_unique", "swap_band", "narrow_band", "image_mem_iff", "image_unique", "cell_derivative", "cell_injective", "band_translation_invariant", "domain_of_unique", "cell_finite", "periodic_integral",
    ],
    "Lattice.LevelInverse": [
        "fixed_of_radius_zero", "derivative_of_radius_zero", "derivative_band", "localPair_open", "localPair_injective", "diagonal_localPair", "collision_bound", "injectivity_band", "covering_band", "exists_band", "radius_nonneg", "radius_zero", "mem_band_iff", "radius_continuous", "band_open", "band_mono", "shift_cancel", "shift_inj", "radius_shift", "band_shift", "equivariant_shift", "representative", "compact_collar", "derivativeEquiv_coe", "local_homeomorph", "derivative_shift", "derivative_open",
    ],
    "Lattice.LevelLine": ["lines", "stable", "away"],
    "Lattice.LevelLineBase": [
        "turn_le", "in_band", "coordinate", "measurable", "support", "level", "scalar", "jac_estimate",
    ],
    "Lattice.LevelMid": [
        "K_smooth", "K_equivariant", "K_fixed", "K_relation", "K_displacement", "K_derivative", "K_derivative_bijective", "exists_K", "gradient_smooth", "derivative_periodic", "gradient_periodic", "coordinate_expansion", "derivative_gradient_pos", "gradient_bound",
    ],
    "Lattice.LevelSurface": [
        "vector_lower", "vector_bounded", "exists_surface", "turnMap_apply", "turn_back", "norm_comp_turn", "at_band", "at_zero", "continuous_point", "vector_norm", "vector_inner", "vector_continuous",
    ],
    "Lattice.LevelTaylor": [
        "derivative_bounds", "estimates", "cube_compact", "representative", "bounded_periodic", "periodic_fderiv", "regular_lower",
    ],
    "Lattice.LevelVariance": [
        "adjustment_limit_of_model", "adjustment_limit", "expression_limit", "density_eq", "directional_eq", "B_eq",
    ],
    "Lattice.LevelVolume": [
        "domain_eq", "integral_outside", "chart_volume", "measurable_cell", "base_measurable", "base_finite", "sigma_finite", "outside_finite", "measurable_wrap", "wrap_periodic", "integral_cell", "integral_base", "jac0_pos", "jac0_measurable", "density_measurable", "density_pos", "sigma_finite_of_swap", "slice_eq", "weighted_slice", "fubini", "integral_source", "transformed",
    ],
    "Lattice.WarmApprox": [
        "taylor_bound", "convex_concave", "entropy_approximation", "derivative_primitive", "derivative_twice", "polynomial_smooth", "residual_smooth", "residual_deriv2", "polynomial_approximation", "entropy_approx",
    ],
    "Lattice.WarmBilinear": [
        "cross", "pairing_conj", "phase_product", "increment_continuous", "pointwise", "pairing_bound", "mixed_summable", "mode_integrable", "mode_integral", "mode_norm_integral", "mode_norm_summable", "integrable", "formula", "square_moment_of_absolute",
    ],
    "Lattice.WarmBoundary": [
        "density_monomial_integrable", "directional_monomial", "directional_monomial_integrable", "B_monomial", "density_integrable_of_taylor", "directional_bound_of_taylor", "directional_integrable_of_taylor", "smooth_taylor", "U_pair_integrable_of_smooth", "density_integrable_of_smooth", "directional_integrable_of_smooth", "density_sub", "directional_sub", "B_variance_nonneg", "B_variance_formula", "B_sub", "B_bound_of_taylor", "entropy_approx_bound", "continuous_rotate", "measurable_density", "measurable_directional", "U_variance", "variance_density", "variance_density_nonneg", "variance_density_integrable", "variance_directional", "variance_directional_integrable", "variance_directional_nonneg", "square_increment_integrable", "U_pair_integrable", "density_bound_of_taylor", "absolute", "first_squared", "mixed_moment", "width_nonneg", "width_le", "term_bound", "term_integrable", "normalSeries_continuous", "normalSeries_integrable", "weighted_width_summable", "integral_series", "normalSeries_integral", "density_monomial", "inner_monomial_integrable", "density_polynomial", "density_polynomial_integrable", "directional_polynomial", "directional_polynomial_integrable", "B_polynomial", "B_polynomial_formula",
    ],
    "Lattice.WarmCoefficient": [
        "first", "monomial", "power", "polynomial_mean", "polynomial", "variance_limit", "entropy_limit",
    ],
    "Lattice.WarmFixed": ["exhaustion_limit", "symm_limit", "entropy_symmetric"],
    "Lattice.WarmGain": [
        "entry_preimage", "entry_volume", "entry_finite", "measured", "gain_finite", "mass", "layer", "uniform", "fixed", "limit", "linear_of_variation", "linear", "first_variation", "linear_bound", "reversed_peak", "line_gain", "fits",
    ],
    "Lattice.WarmGainCount": [
        "gainCount_le", "average", "normalized", "individual_limit", "domination", "domination_abs", "gainSet_finite", "count_exact", "average_exact", "average_geom", "average_nonneg", "complement_scale", "normalized_geom", "mem_gained", "gainCount_nonneg",
    ],
    "Lattice.WarmJensen": [
        "integrable_comp", "row_bound", "trace_bound_integrable", "trace_bound", "density_nonneg", "density_continuous", "integrable_density_mul", "norm_fourier_apply", "sum_density", "synth_ae", "weighted_norm", "ones", "mass_density", "rho_nonneg", "integrable_rho_mul", "integral_rho", "integral_a_rho", "level_mem", "sum_integral_rho", "integrable_rho", "gap_nonneg", "integrable_gap", "gap_eq", "sum_gap", "excess_variance_nonneg",
    ],
    "Lattice.WarmLocal": ["entropy_mean", "variance_mean"],
    "Lattice.WarmMeanApprox": [
        "variance_polynomial", "variance_limit", "limit_of_approximation", "entropy_limit", "integrable_on_range", "mean_add", "mean_sub", "mean_const_mul", "mean_add_continuousOn", "mean_sub_continuousOn", "mean_bound",
    ],
    "Lattice.WarmOperatorSea": [
        "v_norm", "cfc_split_frame", "symmetric_relative", "entropy_relative", "projection_square", "projection_selfAdjoint", "q_r", "r_q", "r_eq", "q_partition", "split_formula", "k_blocks", "q_u", "r_u", "u_norm", "q_p_u", "p_u", "q_v", "r_v", "q_p_v", "k_u", "k_v", "v_inner", "q_expansion", "k_expansion", "varpoly_eval", "varpoly_op", "k_selfAdjoint", "apply_poly_k", "annihilator_zero", "annihilator_k", "k_spectrum", "spectrum_of_split", "spectrum_of_projection", "symmetric_value", "endpoint_value", "interpolate_weight", "cfc_projection", "cfc_split_eq",
    ],
    "Lattice.WarmOperatorVariance": ["p_eval", "difference_weight", "variance_cfc", "variance_relative"],
    "Lattice.WarmOuterApprox": [
        "halfTriple_eq", "halfTriple_taylor", "entropy_pointwise_bound", "entropy_limit", "halfTriple_sub", "pointwise_bound_of_finite", "trace_poly_sum", "halfTriple_polynomial", "polynomial_tendsto", "mean_polynomial", "polynomial_mean_limit", "mean_error_bound", "entropy_limit_of_pointwise", "interior_variance_mean",
    ],
    "Lattice.WarmOuterMean": [
        "surfaceTerm_real", "monomial_limit_and_summability", "gainCount_bound", "gain_summable", "mean_excess_gain", "closedMass_neg", "real_tsum_neg", "offsetList_neg", "offsets_neg", "vectors_neg",
    ],
    "Lattice.WarmOuterWalk": [
        "finite_trace_delta", "outer_limit_and_summability", "outer_limit", "mem_affected", "zero_mem_offsets", "affected_union", "affected_card", "affected_card_le", "retained_sdiff_subset", "removed_eq", "removedCount_eq", "removedCount_bound", "removedCount_eventually",
    ],
    "Lattice.WarmSmooth": ["continuous", "powers", "thermal_data"],
    "Lattice.WarmSpitzer": [
        "prefix_eq", "prefix_zero", "prefix_succ", "prefix_le_peak", "peak_attained", "peak_zero", "peak_nonneg", "peak_succ", "value_rotate_lt", "value_rotate_last", "prefix_rotate_lt", "prefix_rotate_total", "peak_rotate", "sum_rotate", "weightedSum_adjacent", "weightedSum_constant", "weightedSum_total", "increase_zero", "increase_rotate", "sum_increase", "permutation_identity", "prefix_total_perm", "sum_closed_prefix", "sum_positive_closed", "closed_walk",
    ],
    "Lattice.WarmSplitJensen": [
        "triple_sub", "row_gap_nonneg", "row_gap_eq", "row_variance_eq", "row_bound", "column_trace", "triple_rows", "triple_variance", "variance_nonneg", "bound", "weight_nonneg", "eigen_action", "extend_restrict_subset", "row_weight_sum", "column_weight_sum", "norm_restrict", "split_column_weight_sum", "spectral_form", "compression_form", "eigen_form", "row_weight_mean",
    ],
    "Lattice.WarmU": [
        "term_end", "term_zero", "term_recurrence", "sum_recurrence", "monomial_sum", "monomial", "integrand_sum", "U_finsetSum", "polynomial", "U_congr", "measurable_integrand", "measurable_U", "clip_mem", "clip_eq", "clipped_continuous", "measurable_pair", "blend_mem", "point_bound", "bound", "integrable_of_taylor", "integrable", "integrand_add", "integrand_neg", "integrand_sub", "integrand_mul", "U_add", "U_sub", "U_const_mul", "U_const", "blend_continuous", "blend_derivative", "power_integrable", "blend_moment", "power_recurrence_point", "power_recurrence",
    ],
    "Lattice.WarmWalkAverage": [
        "identity", "average_summable", "average_identity", "lengthSum_nonneg", "peak_le", "peak_integrable", "peak_integral_le", "partial_norm_le", "width_le", "peak_summable", "width_summable", "half_width", "pointwise_peak", "integrate_sums", "integrated_peak", "list_prefix", "block_prefix", "singleton_peak", "directional_peak", "directional_prefix", "closedWeight_permute", "weighted_summable", "tsum_permute", "tsum_average",
    ],
    "Lattice.WarmWalk": [
        "blocks_partition", "blocks_length", "matrixProduct_blocks", "closed_mass_bulk", "monomial_limit_and_summability", "retained_term", "trace_product_retained", "trace_retained", "summable_retained", "complex_excess_loss", "real_excess", "sites_integrable_complex", "mean_excess_loss",
    ],
    "Lattice.WarmWalkPair": [
        "append_mass", "append_sum", "append_prefix", "fiber_at", "fiber_sum", "fiber_norm_sum", "fiber_norm_summable", "paired_norm_summable", "fiber_product_norm_summable", "fiber_factor", "fiber_product_sum", "paired_factorization", "paired_factorization_norm_summable", "vectorMap_apply", "displacement_bound", "factorization_add", "factorization",
    ],
    "Lattice.BadAlternation": [
        "two_step", "double_step", "obstruction", "periodic_osc", "available_osc",
    ],
    "Lattice.BadBumps": [
        "transition_exists", "positive_mono", "negative_mono", "sign_sets_disjoint", "exists_bad_bumps", "point_separation", "centers_disjoint", "add_grid", "finite_cover", "smooth_signs", "spare_pos", "budget_le", "budget_step", "measure_small", "add_centers",
    ],
    "Lattice.BadCell": [
        "nearby_candidates", "exists_sample", "frontier_null_scaled", "translated_boundary_ae", "stable_membership", "ae_stable",
    ],
    "Lattice.BadDisk": [
        "radius_pos", "radius_le", "region_ball", "opened", "coordinate_bound", "bounded", "nonempty", "interior", "interior_exists", "smooth", "horizontal_inner", "horizontal_phase", "horizontal_angle", "horizontal_lower", "volume_positive", "horizontal_re_positive", "horizontal_nonzero", "coordinateSwap_zero", "coordinateSwap_region", "coordinateSwap_integral", "second_inner", "second_phase", "harmonic_integrable", "harmonic_sum_positive", "harmonic_integral_swap", "second_integral_positive", "horizontalSecond_re_positive", "horizontalSecond_nonzero",
    ],
    "Lattice.BadGood": [
        "exists_stable_good", "crossing_mean", "defect_integrable", "defect_mean_zero", "defect_mean_abs", "finite_mean_abs", "exists_good_shift", "exists_small_scale",
    ],
    "Lattice.BadGrid": [
        "badBlocks_card_le", "goodBlocks_large", "free_grid_with_shift", "free_grid", "slice_disjoint", "slice_integral", "average_bad_bound", "exists_small_shift",
    ],
    "Lattice.BadLimits": ["plane", "transfer", "variance_split", "entropy_split"],
    "Lattice.BadLower": [
        "isolate", "real_large", "unit", "control", "sign", "horizontal_gap", "eval_var", "good_variance", "bad_variance", "bad_entropy", "good_entropy",
    ],
    "Lattice.BadResidual": [
        "simultaneous_dense", "simultaneous_precision", "simultaneous", "hit_open", "periodic_interior", "grid_round", "hit_dense", "hit_exists",
    ],
    "Lattice.BadTranslate": [
        "open_shift", "bounded_shift", "connected_shift", "nonempty_shift", "graph_shift", "region_shift", "smooth_shift", "smoothInf_shift", "scale_shift", "zero_cell", "sites_phase", "volumeLoss_shift", "volumeLoss_scaled_shift", "mem_translateSample", "crossings_translateSample", "shifted_sample",
    ],
    "Lattice.BadTwo": ["periodic", "available", "scales"],
    "Lattice.BadUniversal": ["Split.no_limit", "Split.add", "test_rule", "refine_scales", "universal"],
    "Lattice.BadWindow": [
        "vertical_chart", "right_cont", "left_cont", "right_smooth", "left_smooth", "right_nonnegative", "left_nonpositive", "side_mem", "side_center", "side_chart", "domain_smooth_inf", "domain_smooth", "exists_window", "height_zero", "height_one", "radicand_pos", "sqrt_smooth", "height_continuous", "height_smooth", "quadratic_continuous", "domain_open", "forward_continuous", "forward_backward", "backward_forward", "backward_dist", "backward_mem", "domain_image", "domain_bounded", "domain_connected", "strip", "coord_continuous", "coord_smooth", "axis_unit", "coord_shift_same", "coord_shift_other", "above_smooth", "below_smooth", "upper_cont", "lower_cont", "upper_smooth", "lower_smooth", "ends_order", "boundary_eq", "boundary_coord", "vertical_mem", "vertical_boundary",
    ],
    "Lattice.Failure": ["gap_pos", "separated", "theorem_three"],
    "Lattice.RuleCompact": ["extract", "change_bound", "estimate", "common"],
    "Lattice.WarmAssemble": ["difference_cost", "trace_series"],
    "Lattice.WarmCheb": ["abs_U_eval", "T_bound", "U_bound", "series", "weighted_series"],
    "Lattice.WarmCosine": [
        "extension_agrees", "extension_smooth", "local_expansion", "entropy_smooth", "shifted_entropy_smooth", "entropy_expansion", "coefficient_bounded", "periodic_derivative", "derivative_smooth", "coefficient_step", "coefficient_decay", "wave_smooth", "wave_periodic", "fourier_exp", "fourier_real", "circle_coe", "circle_coeff", "summable_fourier", "summable_coefficients", "fourier_pair", "cosine_sum_int", "cosine_sum", "chebyshev_sum", "smooth_expansion",
    ],
    "Lattice.WarmCut": [
        "mask_adjoint", "mask_mul", "mask_mul_comm", "mask_orthogonal", "mask_partition", "mask_square_norm", "trim_selfAdjoint", "split_selfAdjoint", "trim_apply", "trim_bound", "split_bound", "trim_commute", "trim_sub", "trim_add", "split_trim", "split_trim_difference", "split_difference", "torusCenter_acts", "center_intertwine", "center_bound", "center_selfAdjoint", "center_contract", "mask_limit", "trim_limit", "fixed_trim_limit", "split_trim_limit", "finset_exhaustion", "mask_finset_limit", "trim_finset_limit", "split_trim_finset_limit", "cutPoint_norm", "cutPoint_inner", "single_smul_cutPoint", "mask_rank_sum", "mask_cost", "mul_contraction", "corner_left_cost", "corner_right_cost", "split_cost",
    ],
    "Lattice.WarmDifference": [
        "chebyshev_cost", "chebyshev_cost_succ", "left_bound", "cost_sum", "sum_reverse", "term_cost", "difference_cost_general", "t_zero", "t_one", "u_zero", "u_one", "t_rec", "u_rec", "delta_rec", "expansion_rec", "difference_formula",
    ],
    "Lattice.WarmFinite": [
        "occupation_compression_matrix", "occupation_eigen_action", "center_eigen_action", "polynomial_eigen_action", "finiteDiagonal_center", "trace_identity", "spectral_interval", "latticeBasis_point", "trim_inter", "split_trim_subset", "trim_lift", "trim_lift_disjoint", "mask_point_zero", "trim_point_zero", "polynomial_intertwine", "polynomial_equal_on_zero", "diagonal_of_action", "split_action_left", "split_action_right", "finite_diagonal_identity",
    ],
    "Lattice.WarmFiniteSeries": [
        "identity_of_series", "entropy_identity", "entropy_relative_identity", "site_trace_series", "three_trace_series",
    ],
    "Lattice.WarmLink": [
        "mask_tendsto", "trim_tendsto", "split_trim_tendsto", "polynomial_tendsto_filter", "polynomial_tendsto", "aeval_sub_sum", "power_diagonal", "polynomial_value", "mul_contract", "pow_contract", "test_contract", "strong_mul", "test_strong", "polynomial_tendsto_of_strong",
    ],
    "Lattice.WarmMoment": [
        "rapid_decay", "summable", "differences_comp", "increment_smooth", "norm_differences", "character_bound", "coefficient_integrand", "increment_integrable", "coeff_increment", "coeff_differences", "norm_coeff_le", "norm_ge_one", "vector_ne_zero", "halfWave_norm", "halfWave_char", "torus_add", "torus_sub", "box_compact", "representative", "lifted_smooth", "derivative_bound", "measurable_of_smooth", "thermal_smooth", "thermal_summable", "thermal_interior", "thermal_gap",
    ],
    "Lattice.WarmOperator": [
        "entropy_centered", "entropy", "thermal_entropy", "split_one", "split_sub", "split_smul", "uncenter", "uncenter_split",
    ],
    "Lattice.WarmSeriesLimit": ["entropy_relative", "entropy", "entropy_tendsto", "trace_limit"],
    "Lattice.WarmTrace": [
        "weights_of_cost", "weights_summable", "weight_sum_apply", "represents_sum", "series", "sum_weight_bound", "diagonal_rank_bound", "diagonal_cost_bound", "rank_trace_value", "rank_weight_bound", "weight_of_cost", "weight_bound_of_cost", "strong_continuity",
    ],
    "Lattice.ColdAverage": [
        "atom", "cell_finite", "integrable", "norm_mean", "bounded", "expansion", "uniform",
    ],
    "Lattice.ColdBasis": [
        "entropy_reduced_limit", "delta_pair_bound", "delta_bound", "areaInv_positive", "variance_bound", "profile_zero", "profile_add", "profile_mul", "represents_zero", "represents_add", "represents_mul", "comparison_representation", "delta_integral", "delta_integrable", "delta_add", "delta_mul", "delta_zero", "eventually_polynomial_add", "eventually_polynomial_mul", "higher_span_limit", "variancePolynomial_eval", "polynomial_reduced_limit",
    ],
    "Lattice.ColdBound": ["budget_nn", "total", "factor_tight", "uniform"],
    "Lattice.ColdBridge": [
        "higher", "higher_difference", "higher_difference_integrable", "coarse_integrable", "fine_integrable", "difference_integrable", "higher_of_moments", "sites_integrable_complex", "matrixCumulant_integrable", "scale_area", "matrix_higher", "matrix_higher_scaled", "operatorDifference_eq", "partition_blocks", "coarse_eq", "fine_eq", "difference_eq", "coarse_finite", "fine_finite",
    ],
    "Lattice.ColdComparison": [
        "phase_eq", "row_projected", "project", "agreement", "average", "represents", "control",
    ],
    "Lattice.ColdConstant": [
        "window_ext", "spatial_scale", "scale_neg", "model_excess", "model_scaled", "dimension", "normalized_model", "halfArea_eq", "prediction_half", "prediction_double_integral", "limit", "prediction_independent",
    ],
    "Lattice.ColdCover": ["start", "finish", "distance", "outside", "card_cover", "constant", "uniform"],
    "Lattice.ColdCriterion": ["absolute", "transfer", "criterion", "extra_cost"],
    "Lattice.ColdCumulant": [
        "coefficient_cancel", "term_rotate", "spread_cancel", "peak_sum_reverse", "cancel", "noise_integrable", "scaled_expected_bound", "value_scaled_bound", "value_scaled_tendsto", "signed_chain_peak", "zero_mem_levels", "peak_mem_levels", "level_le_peak", "peak_nonneg", "peak_le", "peak_eq_of_mem", "peak_eq_vertex", "peak_eq_prefix", "prefix_le_peak", "vertex_scale", "sum_mem_levels", "peak_shift", "total_neg", "peak_cons_closed", "peak_append_closed", "spread_cons_closed", "spread_append_closed", "levels_reverse", "peak_reverse_closed",
    ],
    "Lattice.ColdCutoff": [
        "margin_pos", "margin_le", "margin_small", "cutoff_range", "cutoff_one", "box_compact", "box_inside", "support_inside", "tsupport_inside", "cutoff_compact", "cutoff_smooth", "euclidean_smooth", "euclidean_compact", "profile_apply", "schwartz_weight", "shift_decay", "shift_lipschitz", "coefficient_integral", "cube_bound", "uniform", "oneWeight_nonnegative", "oneWeight_summable", "product_summable_fin", "product_summable", "coordinate_norm", "lattice_norm", "product_bound", "envelope_decay", "envelope", "phase_continuous", "phase_norm", "lifted_measurable", "lifted_memLp", "series_L2", "coefficient_summable", "series_continuous", "series_ae", "openCell_subset", "cutoff_outside_cell", "character", "cell_measurable", "integral_euclidean", "torus_coefficient",
    ],
    "Lattice.ColdDecay": ["within_cube", "uniform", "ordinary", "summable"],
    "Lattice.ColdEntropy": ["coefficients", "two_terms"],
    "Lattice.ColdFrame": [
        "region_smul", "scaled_open", "spatial_region", "row_scale", "readout_scale", "weakReadout_scale", "kernel_weak", "spatial_jacobian", "continuum_average", "sampled_average", "weak_measurable", "weak_norm", "weak_integrable", "frame_average", "synth_apply", "synth_basis", "synth_adjoint", "frame_factor", "gram_factor", "eig_inner", "eig_zero", "normalized_orthonormal", "unnormalize", "frame_eig", "represents_frame", "embed_frame", "torusWave_ae", "torusR_embed", "torusR_represents", "torus_average", "phaseAt_norm", "phaseAt_bounded", "wave_ae", "wave_pair", "pair_measurable", "wave_norm_sq", "phaseAt_sub", "inner_wave", "weak_frame", "cell_measurable", "lift_preserving", "lifted_preserving", "torusMap_inner", "torusMap_wave", "rotate_toLp", "vec_neg", "character_phase", "wrap_lift", "coeff_wave", "represents",
    ],
    "Lattice.ColdGrid": [
        "offset_apply", "offset_mem", "join_apply", "join_digits_quotient", "digits_join", "quotient_join", "cast_join_offset", "cardinal", "unitCell_norm", "offset_distance", "refined_mem_iff", "siteEquiv_symm_val", "siteEquiv_symm_location", "mem_cell_iff", "cell_subset", "cell_measurable", "cell_disjoint", "iUnion_cell", "offsetEquiv_apply", "map_offset_volume", "map_offset_unitCell", "integrable_offset", "integral_cell", "integral_disintegration", "integral_disintegration_real",
    ],
    "Lattice.ColdGridRank": [
        "residue_card_pos", "sample_refined_expansion", "refined_refined_expansion", "sample_refined_rank", "norm_averageCoeff", "average_rank", "diff_summable", "diff_rank", "diff_norm_sum", "averaged_difference", "refined_norm", "refined_refined_rank",
    ],
    "Lattice.ColdLimit": ["accurate", "eval_eq", "higher_cumulants", "reduced"],
    "Lattice.ColdLocal": ["forward", "backward", "projections", "tight", "frame_mem", "grid_mem"],
    "Lattice.ColdLoss": [
        "average_nonneg", "individual_limit", "surface_cancel", "cancellation_partition", "cancellation", "domination", "domination_abs", "exitSet_union", "exitSet_measurable", "count_exact", "average_exact", "exitSet_region", "loss_real", "average", "region_scale", "exit_scale", "normalized", "offset_norm_le", "offset_levels", "mem_offsets", "peak_eq", "vector_norm", "vector_norm_sum", "failed_eq", "lossCount_eq", "lossCount_nonneg", "origin_mem", "offsetList_length", "offsets_card", "offsetList_add", "offsetList_translate", "path_iff", "total_used", "total_partition", "retained_path",
    ],
    "Lattice.ColdMatrix": ["matrix_sum", "entry_rank", "columns", "entry"],
    "Lattice.ColdMean": [
        "response_eq", "response_limit", "response_domination", "higher", "coeff_mul", "coeff_one", "occupation_pow", "power_coeff", "fourier_norm_point", "occupation_norm", "fourier_series_ae", "integrate_mass_count", "closedMass_summable", "lossBound_nonneg", "lossCount_le", "signedLoss_bound", "signed_retained", "path_empty_of_not_closed", "mean_signedLoss", "matrixProduct_coeff", "normalized_trace_eq", "signed_walk_sum", "signed_trace", "one_add_sum_le_prod", "summable_coeff_norm", "mass_moment", "weighted_tendsto",
    ],
    "Lattice.ColdOscillation": [
        "uniform", "uniform_cover", "jump_sum", "row_bound", "pair_sum_bound", "grid_distance", "link_difference", "switch_bound", "entry_difference", "jump_count",
    ],
    "Lattice.ColdPad": [
        "lift_measurable", "amp_measurable", "amp_norm", "amp_le", "applies", "norm_bound", "row_ae", "fourier", "diagonal", "full_sum",
    ],
    "Lattice.ColdPassage": ["reduce", "exact_value", "estimate", "limit_of_accurate"],
    "Lattice.ColdPolynomial": [
        "chain_expand", "chain_empty", "sum_parts", "chain_linear", "chain_insert", "cumulant_cut", "chain_card", "cumulant_card", "bern_univ", "bern_zero", "bern_succ", "bern_one", "cumulant_insert", "one_sub_X_ne_zero", "variancePolynomial_ne_zero", "variancePolynomial_degree", "bern_degree", "bern_endpoints", "derivative_bern_degree", "derivative_bern_ne_zero", "derivative_bern_span", "factor_variance", "eval_continuous", "eval_integrable", "evalIntegral_derivative", "evalIntegral_one", "evalIntegral_derivative_bern", "factor_quotient", "factor_quotient_ae", "mass_factor", "quotient_integrable", "mass_variance", "mass_higher_bern", "center_span", "higher_span", "higher_cumulant_mass", "integral_decomposition",
    ],
    "Lattice.ColdProjection": ["ext", "proj_inner", "repr_proj", "proj_bound", "factor", "frame_bound"],
    "Lattice.ColdRank": [
        "rank_norm", "rank_cost", "price_nn", "moment", "summable_price", "summable_blocks", "estimate",
    ],
    "Lattice.ColdRefine": [
        "weight_factor", "coarse_matrix", "fine_matrix", "coarse_prod", "fine_prod", "scale_sq", "scale_conj", "scaled_rank", "refined_frame", "grid_location", "grid_difference", "refined_entry", "mean_word_bound", "refined_word_bound", "sample_integrable", "refined_integrable", "refined_mean", "refined_contract", "partial_apply", "partial_rank_bound", "partial_mean_bound", "phase_add", "phase_sub", "character_lift", "row_phase", "weighted_inner", "padded_entry", "frame_eq", "padded_matrix", "padded_prod", "weight_sea", "sea_power", "sea_power_real", "matrix_action", "prod_action", "matrix_entry", "mixed_trace", "mixed_trace_of_ne_nil", "power_trace",
    ],
    "Lattice.ColdResidue": ["link_bound", "entry_bound", "sample", "common", "residue"],
    "Lattice.ColdSample": ["realize", "observable", "absolute", "projected", "criterion", "lower"],
    "Lattice.ColdSpectral": [
        "power_finite_trace", "word_constant", "word_finite", "word_finite_trace", "word_higher_finite_trace", "sea_word_finite_trace", "cumulant_eval", "cumulant_profile", "cumulant_functional", "partition_trace", "sea_partition_trace", "traceClass_of_cost", "sample_traceClass", "mean_traceClass", "refined_traceClass", "power_profile", "eigen_power", "power_hasSum", "power_summable", "power_trace", "traceClass_of_represents", "compress_power", "compressed_hasSum", "left_projection_power", "compressed_higher_hasSum", "traceClass_of_rank", "traceClass_add", "traceClass_sub", "traceClass_of_difference", "traceClass_of_rank_difference", "traceClass_finite_frame",
    ],
    "Lattice.ColdStability": ["difference", "lists", "word_bound"],
    "Lattice.ColdSurface": [
        "covers", "c_continuous", "link_continuous", "measurable", "entry_bound", "majorant", "absolute", "expand", "rank_sum",
    ],
    "Lattice.ColdSymbol": [
        "padding_occupation", "occupation_mul", "occupation_pow", "smoothed_occupation", "factor_occupation", "smoothed_power", "padding_one", "power_difference", "factor_difference", "factor_limit", "phase_smooth", "character_smooth", "approx_smooth", "smoothedEuclidean_smooth", "smoothedEuclidean_compact", "smoothedProfile_apply", "smoothed_transform", "refined_transform", "scaled_weight", "refined_decay", "refined_summable", "refined_absolute", "refined_lattice_moment", "refine_one", "smoothed_summable", "smoothed_absolute", "smoothed_lattice_moment", "wrap_measurable", "fineCell_measurable", "fineCell_scaled", "fineCell_expanded", "fineCell_subset", "refine_occupation", "vec_neg", "phase_cancel", "refine_coeff",
    ],
    "Lattice.ColdTelescope": [
        "word_nil", "word_cons", "contexts_length", "cyclicContexts_length", "contexts_get", "cyclicContexts_get", "word_difference", "mul_contract", "word_contract", "contexts_contract", "tr_of_hasSum", "finite_of_hasSum", "trace_contexts", "word_trace_difference", "word_context_summable", "context_sum_bound", "word_trace_bound", "context_sum_bound_of", "word_trace_bound_of", "rank_square", "rank_absolute", "rank_row", "rank_column", "rank_sandwich", "rank_context_bound", "rank_context_summable", "rank_context_tsum_bound", "rank_context_tsum_bound_of",
    ],
    "Lattice.ColdTight": [
        "window_add_subset", "basis_norm", "coefficient_norm_le", "contraction_apply_basis", "tail_product_bound", "tight_product", "convex_window", "tight_convexHull", "tight_empty", "tight_finset_union", "tight_one", "tight_products", "list_mem_products", "wordPairs_fst", "wordPairs_snd", "wordPairs_length", "contextPairs_fst", "contextPairs_snd", "contextPairs_length_le", "contextFamily_tight", "contextRelation_limit", "contextRelation_mem", "wordPairs_mem", "contextPairs_mem", "cyclic_context_replacement", "window_eq", "window_mem", "maskOp_apply", "maskOp_contract", "maskOp_norm", "maskOp_comp", "maskOp_compl_add", "maskOp_basis", "local_decomp", "local_tail_contract", "local_tail_mono", "local_tail_subset", "repr_single_smul", "local_clip_sum", "local_tail_basis_zero", "tight_mono", "tight_union", "tight_diag", "tight_mask", "envelopeVector_apply", "lp_square_sum", "lp_square_summable", "tail_envelope_bound", "tight_square_envelope", "square_summable_of_summable", "tight_envelope", "multiplier_entry", "tight_single_occupation", "basis_difference_norm", "basis_limit", "tight_range_limit", "tight_occupations", "tight_bounded_products", "list_mem_bounded_products", "list_difference_bound", "uniform_product_replace", "uniform_product_entries", "pair_limit_fixed", "pair_limit_single", "pair_limit_union", "pair_limit_finset_union", "finite_clip_replacement", "pair_uniform_on_tight", "uniform_replace", "replacement_pair_limit",
    ],
    "Lattice.ColdTransfer": [
        "simultaneous", "clamp_range", "clamp_interior", "clamp_variance", "clamp_equal", "clamp_error", "weighted_approximation", "unit_tails", "weight_integrable", "weight_integral_nonneg", "kernel_integral_bound", "entropy_derivative_bound", "entropy_derivative_continuous", "entropy_endpoint_zero", "weight_ge_one", "weight_ratio", "reference_derivative", "product_reference_continuous", "polynomial_log_finite", "polynomial_real_log_finite", "reference_polynomial", "scalar_cost", "polynomial_primitive", "polynomial_integrable", "polynomial_integral", "entropy_derivative_integrable", "entropy_derivative_integral", "normalized_polynomial", "polynomial_test", "polynomial_derivative_bounded", "polynomial_finite", "polynomial_profile", "coefficient_comparison", "massConstant_nonneg", "mass_scaling", "rank_cost",
    ],
    "Lattice.ColdVariance": [
        "logarithmic_cycles", "prediction_cycles", "chosen_model", "chosen_sea", "variance_mean", "trace_variance", "mean_bound", "mean_limit", "absolute_bound",
    ],
    "Lattice.ColdWalk": [
        "norm_traceTerm_le", "summable_traceTerm_norm", "extend_all", "mass_all", "trace_expansion", "total_used", "path_total", "path_closed", "count_zero_of_not_closed", "trace_expansion_closed", "summable_closed_traceTerm_norm", "summable_pathTerm_norm", "pathTerm_cons", "matrixProduct_entry", "summable_mass_norm", "kernel_eq_power", "summable_kernel_summand_norm", "power_zero", "power_succ", "extend_mem", "extend_join_left", "extend_join_right", "mass_eq_prod_extend", "mass_join", "step_extend", "step_join_head", "step_join_tail", "path_congr", "used_cons", "block_subset_used", "disjoint_used",
    ],
    "Lattice.EntropyAbsolute": [
        "eventual_lower", "mean_absolute", "target_iff", "error_integrable", "error_mean_zero", "mean_abs_from_lower", "target_comparison",
    ],
    "Lattice.MultiLoss": [
        "uniform", "fixed", "quadratic_error", "limit", "linear_of_variation", "linear", "first_variation", "linear_bound", "exit_subset", "exit_union", "mem_scaled", "exit_scaled", "measured", "mass", "layer", "line_zero", "line_loss", "fits", "maximum_nonneg", "le_maximum", "maximum_le", "maximum_mem", "maximum_empty", "maximum_insert", "maximum_approx", "maximum_scale", "maximum_continuous", "peak_continuous",
    ],
    "Lattice.PolyEntropy": [
        "observable_uniform", "bounds", "variance_iff", "criterion", "vanishing", "uniform_vanishing", "bad_bound", "entropy_comparison", "filled_bounds", "excess_cooling", "variance_cooling", "symmetric_cooling", "observable_cooling", "cost_uniform", "continuity_of_cost", "floor_uniform", "windowRadius_pos", "zero_cell", "anchor_dist", "window_near", "good_centers", "bad_slot", "summed_except", "comparison_except",
    ],
    "Lattice.SamplingPoly": [
        "strictPoly_flat", "strictPoly_convex", "regularize_flat", "regularize_regular", "poly_union", "cooling", "turns_bound", "edges_measurable", "edges_finite", "edges_quadratic", "edgeTube_measurable", "edgeTube_volume", "edgeTube_finite", "normalized_edges", "twoSlabs_measurable", "twoSlabs_finite", "distinct_slabs", "variation_scale", "long_defect", "uniform_exit", "exit_limit", "FlatBoundary.distinct_cover", "local_convex", "alternating_near_two", "derivative_of_linear", "flat_linear", "continuum_limit", "FlatBoundary.below", "FlatBoundary.whole", "FlatBoundary.empty", "FlatBoundary.compl", "FlatBoundary.inter", "FlatBoundary.union", "FlatBoundary.biInter", "FlatBoundary.biUnion", "FlatBoundary.thin", "common_exact", "flat_bound", "mem_turns", "add_crossings", "long_crossings",
    ],
    "Lattice.ActiveTube": [
        "candidate_set", "stable_membership", "common_exact", "common", "exists_active", "unit_bound", "reach_pos", "shift_bound", "point_dist", "tube_measurable", "tube_volume", "tube_finite", "cover", "normalized_volume",
    ],
    "Lattice.AtomLimit": ["limit"],
    "Lattice.BlockSlope": [
        "unit_schur", "inverse", "trace_difference", "matrix_trace_difference", "union_blocks", "union_trace_difference",
    ],
    "Lattice.ChargeComparison": [
        "lower_zero", "lower_of_domination", "additive_of_AC", "variance_charge_nonneg", "lower", "additive", "background_translate", "charge_translate", "zero_layer",
    ],
    "Lattice.ChargeLimit": [
        "batch_telescope", "stable_tendsto", "pattern", "charge_tendsto", "functional_apply", "functional_bound", "functional_tendsto_of_rule", "functional_tendsto",
    ],
    "Lattice.DiscrepancyBounds": ["vanishing", "limits", "transfer", "filled"],
    "Lattice.EditWindows": ["covered", "double", "weighted", "increment", "point_bound", "difference"],
    "Lattice.EntropyComparison": ["geometry", "error_sub", "error_scale", "uniform"],
    "Lattice.EntropySampling": [
        "cooling", "bounds", "variance_iff", "criterion_of_width", "criterion", "extra_cost",
    ],
    "Lattice.FejerSymbol": [
        "orthogonal", "polynomial_real", "average_integral", "average_coe", "raw_mass", "occupation", "coefficient", "box_mem", "box_nonempty", "weight_bounds", "weight_limit", "approx_occupation", "approx_coefficient", "vanishes_outside", "finite_support", "coefficient_limit", "vector_coeff", "L2_limit",
    ],
    "Lattice.InsertionBound": [
        "trace_insert", "trace_insert_centered", "trace_insert_difference", "excess_insert", "excess_insert_difference", "bulk_integrable_continuous", "entropy_trace_insert", "entropy_excess_insert", "entropy_excess_insert_all", "scalar_layer", "layer_integrable", "trace_layer", "matrix_bound", "matrix_single", "matrix_single_centered",
    ],
    "Lattice.InsertionLimit": [
        "crossover_of_limits", "exhaust_eventually", "approx_zero", "approx_matches", "compact_masks", "crossover_target", "target_modulus", "pattern_tendsto", "pattern_stable", "pattern_finite", "cap_target", "shift_view", "shift_zero", "shift_cost", "extend_masks", "crossover_subseq", "uniform_origin", "uniform",
    ],
    "Lattice.InsertionSpectrum": [
        "mem_above", "count_mono", "count_upper", "interlace", "spectral_form", "spectral_norm", "strict_lower", "nonpositive_upper", "compression", "isometry_matrix", "embed_at", "embed_outside", "restrict_at", "recover", "form_embed", "norm_embed",
    ],
    "Lattice.InsertionTest": [
        "zero", "one", "variance", "derivative_coordinate", "derivative_open", "derivative_integrable", "derivative_interval", "integral_between", "integral_formula", "slope_odd", "slope_nonneg", "slope_nonpos", "density_positive", "derivative_nonneg", "derivative_nonpos", "entropy_half", "variation_left", "variation_right", "total_variation",
    ],
    "Lattice.LatticeFourier": [
        "negative_basis", "range_neg", "basis_apply", "point_transform", "symbol_norm", "multiplier_acts", "multiplier_norm", "multiplier_selfAdjoint", "intertwine", "contract", "op_norm", "inner_transfer", "selfAdjoint", "entry", "quadratic", "effect", "multiplier_projection", "projection", "energy_difference", "strong",
    ],
    "Lattice.LayerElimination": [
        "mask_point", "restrict_mask", "compressed_schur", "compressed_tangent", "schur_restriction", "tangent_restriction", "compressed_norm", "compressed_positive", "compressed_complement_positive",
    ],
    "Lattice.LayerFactor": [
        "shifted_apply", "shifted_norm", "shift_apply", "shift_mul", "shift_commute", "shift_adjoint", "convolution_apply", "convolution_multiply", "convolution_commute", "convolution_adjoint", "point_inner", "point_apply", "convolution_entry", "ext_entries", "convolution_eq_op", "adjoint_exp", "adjoint_real_scale", "exp_nonnegative", "supported_inner_zero", "commute_supported", "strict_layer_disjoint", "exp_tangent_strict", "exp_tangent_layer", "real_factor", "minimum", "filtered_entry", "adjoint_entry", "upper_eq_adjoint", "tangent_selfAdjoint", "split", "scaled_commute", "exp_split", "supported_mask", "mask_supported", "supported_mono", "supported_smul", "supported_add", "supported_exp_sub", "supported_exp", "exp_inverse", "strict_subset", "layer_subset", "lower_support", "lower_strict", "lower_exp_strict", "lower_exp_closedLower", "lower_exp_layer", "lower_exp_mask_strict", "lower_exp_mask_layer", "lower_exp_affine", "tangent_commute", "tangent_strict", "tangent_layer", "tangent_exp_commute",
    ],
    "Lattice.LayerPick": [
        "adjoint_compressed", "adjoint_response", "column_identity", "row_identity", "column_diagonal", "row_diagonal", "signed_sum", "pick_identity", "pick_nonnegative", "quadratic_compressed", "rotated_unit_det", "exponential_unit_det", "compression_pick", "trace_compression", "trace_pick",
    ],
    "Lattice.LayerResponse": ["formula"],
    "Lattice.LayerSchur": [
        "schur_witness", "mask_disjoint", "exp_agrees_on", "layer_subset_upper", "strict_subset_upper", "upper_disjoint_strict", "upper_disjoint_layer", "upper_support", "upper_exp_layer", "layer_compress_action", "layer_exp_compress_action", "finite_elimination", "character_norm", "basis_energy", "fejer_point_limit", "fejer_finset_limit", "strong_fejer", "strong_apply_bounded", "exp_bound", "limit_elimination", "torus_exp_acts", "exp_transport", "scalar_sector", "exponential_sector", "diagonal_isUnit", "filled_exp", "elimination", "filled_elimination",
    ],
    "Lattice.LayerSequence": [
        "limitValue_tendsto", "bounded_limit", "exists_limit", "exists_positive_limit", "lower", "additive",
    ],
    "Lattice.LayerSlope": [
        "eigenvalue_bounds", "spectral_exponential", "spectral_compression", "spectral_derivative", "spectral_isometry", "exponential_unit_det", "trace_pick", "gram_square_sum", "diagonal_gram_sector", "spectral_gram", "gram_sector_bound", "trace_pick_unit_det", "quadratic_real_limit", "quadratic_norm", "gram_compression_limit", "mask_limit", "truncation_bound", "truncation_limit", "truncation_intertwine", "truncation_exponential_intertwine", "finiteOperator_positive", "finiteOperator_complement", "lift_finiteEmbedding", "finite_exponential_entry", "finite_derivative_entry", "lattice_entry", "gram_limit", "lattice_exponential_limit", "lattice_derivative_limit", "lattice_sector_bound", "lattice_strip_unit_det", "lattice_pick", "unit_det_of_sector", "continuousAt_inverse", "quadratic_limit", "trace_limit", "pick_limit", "finite_compression_limit", "matrix_entry", "matrix_comp", "matrix_adjoint", "matrix_one", "matrix_sub", "matrix_positive", "matrix_exp", "exponential_intertwine", "sectorMargin_positive", "scalar_sector", "rotated_quadratic", "isometry_square_sum", "diagonal_sector", "sector_bound", "strip_unit_det", "apply_strong_limit", "strong_pow_limit", "pow_apply_bound", "exponential_apply_series", "strong_exp_limit", "strong_derivative_limit", "apply_uniform_limit", "exponential_norm_bound", "derivative_norm_bound", "oneVector_basis", "oneVector_gram", "vector_sector_bound", "positive_contraction_norm", "positive_sector_bound", "positive_lattice_pick", "positive_strip_unit_det",
    ],
    "Lattice.LayerTransfer": [
        "variance_zero", "variance_nonnegative", "variance_smooth", "subset_interval", "Primitive.sub", "Primitive.smul", "Primitive.add", "primitive_boundary", "primitive_continuous", "primitive_hasDerivAt", "smooth_of_deriv", "primitive_smooth", "primitive_of_deriv", "variance_primitive", "norm_integral_interval", "primitive_bound", "smooth_zero", "approximate", "zero_of_variance", "uniform_error", "variance_of_zero", "smooth_primitive", "atom_smooth", "combination_smooth", "combination_positive", "constant_bound", "poisson_positive_compact", "additive_estimate", "ratioSlope_nonnegative", "ratio_deriv", "regularize_le_abs", "ratioSlope_mul_le_one", "ratioSlope_limit", "regularize_limit", "regularize_smooth", "variance_derivative", "interval_bound", "smooth_variance_bound", "strict_smooth_positive_of_atoms", "smooth_positive_of_atoms", "positive_of_atoms", "variance_iff_of_atoms", "additive_estimate_of_atoms", "step_pos", "step_limit", "regularize_nonneg", "regularize_zero", "sqrt_pos", "ratio_bound", "ratio_continuous", "regularize_deriv", "ratio_limit", "strict_positive_of_smooth", "positive_of_smooth", "variance_iff",
    ],
    "Lattice.LocalRule": [
        "Rule.bounded", "Rule.lipschitz", "penalty_nonneg", "penalty_sum", "Rule.modulus",
    ],
    "Lattice.OrderBulk": ["envelope", "past_pattern", "estimate", "limit", "vacancy"],
    "Lattice.OrderCost": ["outside", "telescope", "injective", "rooted"],
    "Lattice.OuterPurity": [
        "zero_limit", "zero_tendsto", "entropy_zero", "exterior_change", "functional_apply", "reflected_bound", "functional_bound", "exterior_change_sea", "entropyOuter_eq", "entropyM_eq", "exterior_matches", "outer_value", "atom_zero",
    ],
    "Lattice.OuterSchur": [
        "middle_projectors", "diagonal_projectors", "middle_solves", "schur_annihilates", "schur_inverse_factors", "tangent_factor", "restrict_mask_mul", "restrict_mask_right", "restrict_one", "restrict_mask", "schur_inside", "middle_inside_zero", "restrict_inverse_product", "restrict_outer_inverse", "restrict_outer_tangent", "restrict_outer_trace", "tilt_projection_right", "tilt_projection_left", "inverse_tilt_derivative", "restrict_tilt", "projection_square", "filled_tilt_inverse", "exterior_unit", "restrict_filled", "filled_outer_inverse", "filled_outer_unit", "filled_outer_derivative", "filled_outer_tangent", "filled_outer_trace",
    ],
    "Lattice.OuterTrace": [
        "qM_bulk_invariant", "outer_shift_continuity", "qM_shift_continuity", "entropyM_rule_cap", "entropyM_empty", "entropyM_tendsto", "entropyM_excess_eq", "entropyM_cost", "entropyM_shift_bound", "entropyM_uniform", "cooling_entropyOuter_uniform", "cooling_entropyM_uniform", "cooling_entropyM_shift", "exhausts_matches", "gamma_tendsto", "outer_tendsto", "outer_matches", "outer_empty", "cost_outer", "pattern_cost_tendsto", "gamma_difference", "reverse_view", "qM_empty", "qM_tendsto", "cost_qM", "outer_cost_bound", "qM_cost_bound", "exterior_difference", "symmetric_difference", "outer_uniform", "qM_uniform",
    ],
    "Lattice.OuterVariance": [
        "weight_symmetric", "trace_rows", "pair_sdiff", "finite_identity", "bulk_identity", "surface_rows", "row_limit", "variance_tendsto", "qM_eq", "qM_crossings",
    ],
    "Lattice.PlaneCut": [
        "sequential_good", "eventually_good", "null_fiber", "small_bad", "eventually_planar", "eventually_planar_exact",
    ],
    "Lattice.PlaneLimit": [
        "height_bound", "affine_uniform", "subsequential_halfspaces", "subsequential_halfspaces_sequential", "scaled_shift", "cell_norm", "inv_smul_zero", "boundary_subseq", "local_form", "near_uniform", "side_uniform", "linear_uniform",
    ],
    "Lattice.PoissonTest": [
        "finite_kernel_approximation", "atom_derivative", "finite_C1_approximation", "compact_regular", "uniform_approx", "physical_integral", "denominator", "continuous_kernel", "continuous_slope", "kernel_derivative", "kernel_location_derivative", "continuous_kernel_location", "continuous_slope_location", "support_radius", "slope_integral", "trim", "approximate_both",
    ],
    "Lattice.ResponseDerivative": [
        "inverse_derivative", "diagonal_derivative", "middle_derivative", "schur_derivative", "compressed_exponential",
    ],
    "Lattice.ResponseFinite": [
        "entry_apply", "restrict_sub", "restrict_add", "restrict_smul", "restrict_one", "mask_product", "middle_left", "middle_right", "restrict_middle", "restrict_occupation", "restrict_occupation_tilt", "restrict_occupation_derivative", "occupation_diagonal_unit", "occupation_trace_difference", "occupation_atom_difference", "sandwich", "restrict_schur", "restrict_tangent", "trace_difference",
    ],
    "Lattice.ResponseLimit": [
        "diagonal_sector", "middle_norm", "diagonal_inverse_strong", "middle_strong", "schur_strong", "tangent_strong", "restrict_strong", "restrict_schur_strong", "restrict_tangent_strong", "trace_inverse_mul_strong", "trace_response_limit",
    ],
    "Lattice.ResponseSign": [
        "restrict_eq", "restriction_pick", "restriction_strip_unit", "restriction_pick_upper",
    ],
    "Lattice.SamplingCooling": [
        "sea_excess_eq_trace", "surface_nonnegative", "surface_average_eq_mean", "sites_surface_average_eq_mean", "excess", "variance", "symmetric",
    ],
    "Lattice.SamplingDefect": [
        "defect_limit", "directional_nonneg", "cooling_limit", "smooth_directional_nonneg", "smooth_cooling_limit",
    ],
    "Lattice.SamplingFloor": ["changes_on", "uniform"],
    "Lattice.SectorInverse": [
        "inner_bound", "bounded_below", "isUnit", "inverse_bound", "norm_inverse_le", "inverse_difference", "tendsto_inverse", "sector_limit", "sector_padded", "padded_isUnit", "padded_inverse_bound", "projection_norm", "tendsto_apply_bounded", "tendsto_padded", "tendsto_padded_inverse", "rotation_norm", "rotation_re", "rotation_exp_re", "cosine_positive", "margin_positive", "margin_le_rotation", "margin_le_rotation_exp", "sector_tilt", "sector_tilt_positive", "tilt_isUnit", "tilt_inverse_bound",
    ],
    "Lattice.ShiftTrace": [
        "continuity_of_cost", "area_nonnegative", "compare_of_cost", "normalized_changes", "uniform", "entropy_uniform", "entropy_trace_uniform", "cell_measurable", "cell_const", "sample_integrable", "sites_integrable", "mean_sub", "against_mean",
    ],
    "Lattice.SiteBoxes": [
        "card_pos", "crossings_complement", "ratio_bounds", "ratio_eq_weight", "crossing_limit", "edge_card_bound", "edge_limit", "variance_limit", "projection_trace_limit",
    ],
    "Lattice.SiteChange": ["extend", "compare", "bound"],
    "Lattice.SiteMask": [
        "mask_apply", "contract", "norm_mask_le", "selfAdjoint", "mask_comp", "square", "mask_empty", "mask_univ", "mask_compl", "mask_finset_sum", "extend_apply", "extend_norm", "embed_apply", "embed_basis", "adjoint_apply", "range_projection", "adjoint_embed", "compression_entry", "exists_finset_approx", "sub_le_tail", "tendsto_mask",
    ],
    "Lattice.SitePower": [
        "moment_zero", "moment_pos", "tendsto_moment", "tr_sub", "tr_sum", "tr_mul_comm", "tr_comp_comm", "tr_mul_rankOne", "pow_diff", "tr_pow_diff_rankOne", "tr_rect_pow", "compression_toMatrix", "trace_compression", "point_inner", "mask_insert", "lower_mask_of_subset", "mask_lift", "maskedCompression_self", "maskedCompression_intertwine", "pow_intertwine", "maskedCompression_pow", "tr_maskedCompression", "insertion_rankOne", "trace_insertion", "matrix_trace_insertion",
    ],
    "Lattice.SiteTilt": [
        "invertible", "trace_scalar", "atom_trace", "spectrum_interval", "contraction_invertible", "contraction_atom_trace", "occupation_invertible", "occupation_trace", "scalar_reflection", "reflected", "exponential_im", "exponential", "angle", "scalar_atom", "denominator",
    ],
    "Lattice.SiteTrace": [
        "eigenvalue_mem", "trace_empty", "excess_empty", "trace_zero", "trace_add", "trace_sub", "trace_smul", "trace_const", "trace_congr", "trace_mono", "excess_add", "excess_sub", "excess_smul", "matrix_trace_power", "trace_pow", "trace_polynomial_coefficients", "trace_polynomial", "trace_variance", "excess_variance", "translationEquiv_apply", "translationEquiv_symm", "compression_translate", "trace_roots", "trace_translate", "excess_translate",
    ],
    "Lattice.TangentSign": ["sign", "tested"],
    "Lattice.TiedLayer": ["mem_frame", "le_height", "Cut.before", "Cut.at_top"],
    "Lattice.TraceLimit": [
        "trace_invariant", "excess_invariant", "primitive_eq", "variation_nonneg", "trace_crossover", "trace_uniform", "anti_deriv", "anti_zero", "anti_primitive", "polynomial_approx", "entropy_zeroBoundary", "entropy_primitive", "entropy_AC", "entropy_trace_rule_cap", "entropy_excess_rule_cap", "entropy_trace_uniform", "entropy_excess_uniform", "cooling_ae", "cooling_trace_uniform", "cooling_excess_uniform", "cooling_entropy_trace_uniform", "cooling_entropy_uniform", "primitive_continuousOn", "bulk_tendsto", "excess_cost", "excess_crossover", "excess_uniform", "compression_eq", "cost_power", "cost_polynomial", "polynomial_tendsto", "polynomial_crossover",
    ],
    "Lattice.WindowCharge": [
        "coeff_bound", "split", "prefix_difference", "level_estimate", "difference",
    ],
    "Lattice.WindowMean": [
        "exceptional", "restricted", "cell_finite", "one", "summed", "remainder", "comparison",
    ],
    "Lattice.WindowTests": [
        "entropy_vacancy", "variance_vacancy", "entropy_minus_variance", "scaled_variance_minus_entropy", "variance_rule", "subCharge", "smulCharge",
    ],
    "Continuum.OffBandLog": [
        "measurable_band", "measurable_ell", "measurable_divided", "log_square_root",
        "logDivided_ordered", "logDivided_symm", "logDivided_bound", "split", "domination",
        "root_integrable", "left_image", "right_image", "left_integrable_weight",
        "right_integrable_weight", "integrable_divided", "primitive_deriv", "primitive_limit",
        "right_integrable", "right_integral", "reflected", "neg_image", "neg_deriv",
        "left_integrable", "left_integral", "exterior", "integrable_kernel", "integral_kernel",
    ],
    "Continuum.HalfPhase": [
        "region", "finite", "simple", "estimate", "measurable", "unit", "acts", "unitary", "stable",
        "initial", "bound", "entry", "drift",
    ],
    "Continuum.HalfFinite": [
        "integrable", "form",
    ],
    "Continuum.HalfFlow": [
        "variation", "subtract", "strong", "differentiable", "derivative", "vanish", "occupation",
    ],
    "Continuum.HalfOscillation": [
        "unit", "finite", "decay",
    ],
    "Continuum.HalfKernel": [
        "identity", "modulus", "norm_rate", "derivative", "controlled", "speed_finite", "finite",
        "rate_finite", "pair", "differentiate", "twisted",
    ],
    "Continuum.HalfDifference": [
        "truncate", "form", "derivative",
    ],
    "Continuum.OffBandProjection": [
        "amp_square", "wave_symm", "backward_mem", "backward_integral", "backward_pair", "pad_eq",
        "trunc_mem", "trunc_integrable", "lifted_ae", "lifted_integral", "lifted_pair",
        "lifted_band", "same_time_pair", "nested_pair", "lifted_kernel", "eval_kernel",
        "lifted_norm", "lifted_increment", "increment_tail", "exists_lifted_limit", "lifted_limit",
        "full_band", "full_pair", "half_symmetric", "inner_split", "full_defect", "band_abs",
        "pole_separation", "pole_integrable", "oscillating_norm", "oscillating_integrable",
        "phase_split", "decay", "outside_oscillation", "finite_exterior_expansion",
        "pointwise_limit", "exterior_points", "exterior_ae", "exterior_mem", "form",
    ],
    "Continuum.OffBandForm": [
        "pairs_ae", "nonnegative", "norm_row", "measurable_realKernel", "real_integrable",
        "left_preserving", "right_preserving", "joint_measurable", "joint_integrable",
        "square_coefficient", "product_row", "exterior_form", "exterior_eq", "half_form",
    ],
    "Continuum.ChordSquare": [
        "band_measurable", "square_measurable", "upper_measurable", "lower_measurable",
        "twice_upper", "shear_preserving", "shear_upper", "separated_measurable",
        "triangle_coordinates", "phase_neg", "phase_argument", "profile_midpoint",
        "inner_phase_integral", "profile_zero", "symmetric", "diagonal", "inner_integral",
        "extend_integral", "formula", "measurable_integrand", "domination", "integrable",
        "formula_unconditional", "wave_pair", "wave_integral",
    ],
    "Continuum.HalfLocalTrace": [
        "row_test", "row_trace", "waveProduct_norm", "waveProduct_measurable", "off_diagonal",
        "joint_integrable", "row_form", "sine_ae", "sine_integrable", "formula",
    ],
    "Continuum.HalfIdentity": [
        "differential", "identity", "form", "trace",
    ],
    "Continuum.HalfSymmetry": [
        "reflected", "oscillating", "paired",
    ],
    "Continuum.HalfBoundary": [
        "finite", "both_sides", "combine", "identity",
    ],
    "Continuum.ChordPoint": [
        "integral_bound", "profile_modulus", "sine_bound", "sine_tail", "sine_scale", "sine_mass",
        "osc_measurable", "oscillatory_bound", "osc_integrable", "osc_eq", "osc_far_bound",
        "amplitude_modulus", "boundary_integral", "oscillation_tail", "estimate",
    ],
    "Continuum.IntervalDensity": [
        "centered_integrable", "centered_local", "centered_tails", "entropy_dominates",
        "centered_resolvent", "centered_variance", "centered_entropy", "entropy_scale",
        "entropy_growth", "moment", "tails", "variance", "entropy", "resolvent", "excess",
        "response_growth",
    ],
    "Continuum.IntervalCalibration": [
        "physical_tails", "entropy_finite", "variance_finite", "test_finite", "amplitude_growth",
        "tails", "coefficient_residual", "centered_resolvent", "estimate", "coefficient_limits",
        "identity",
    ],
    "Continuum.ChordDensity": [
        "primitive_measurable", "kernel_measurable", "kernel_nonneg", "kernel_finite",
        "primitive_bound", "primitive_finite", "eta_measurable", "density_measurable",
        "cubicConstant_nonneg", "eta_bound", "primitive_odd", "eta_odd", "reflect", "exchange",
        "transfer", "endpointConstant_nonneg", "pointwise_left", "pointwise_right",
        "finite_density", "budget_nonneg", "tails", "some_tails", "logistic_decay",
        "exponential_moment", "shifted_nonneg", "shifted_measurable", "shifted_finite_moment",
        "shifted_finite", "shifted_sin_finite", "shifted_cos_finite", "shifted_sine", "inner_value",
        "scaled_coefficient", "resolvent",
    ],
    "Continuum.ChordEuler": [
        "unitKernel_nonneg", "primitive_deriv", "unitKernel_continuousOn",
        "logDensity_continuousOn", "primitive_zero", "primitive_top", "integral_logDensity",
        "integrable_logDensity", "integrable_unitKernel", "integral_unitKernel", "kernel_rescale",
        "integrable_kernel", "integral_kernel",
    ],
    "Continuum.ChordEntropy": [
        "weight_integrable", "weight_limit", "finite_moment", "density_even", "sigmoid_tail",
        "density_bound", "density_derivative", "soft_derivative", "profile_derivative",
        "slope_derivative", "density_finite", "density_limit", "density_slope_bound",
        "density_slope_finite", "profile_bound", "profile_limit", "sigmoid_diff_bound",
        "slope_bound_other", "slope_finite", "slope_limit", "scaled_density_finite",
        "slope_second_finite", "cosine_integrable", "sine_integrable", "cosine_limit", "sine_limit",
        "sine_derivative", "cosine_derivative", "by_parts_sine", "by_parts_cosine",
        "logistic_inverse", "law_coordinate", "density_transform", "scaled_transform",
        "derivative_transform", "derivative_transform_value", "fourier_other", "fourier_one",
        "profile_transform", "variance_transform", "linear_limit_profile", "linear_limit_density",
        "by_parts_linear", "primitive_integral", "coordinate_derivative", "coefficient_formula",
        "entropy_integral", "variance_integral", "weight_eq", "kernel_relation",
        "excess_integrable", "paper_integrable", "difference_integral", "difference",
        "other_kernel", "one_kernel", "paper_constant_other", "paper_constant_one",
        "order_derivative", "order_slope_limit", "order_bound", "slope_measurable",
        "slope_eta_limit", "entropy_coordinate", "paper_eq_slope", "paper_continuous_at_one",
        "paper_one_limit",
    ],
    "Continuum.IntervalValue": [
        "field_cost", "response", "explicit",
    ],
    "Continuum.SmoothFormula": [
        "cosine_continuous", "chord_continuous", "cosine_integrable", "chord_integrable",
        "penalty_symmetry", "angular", "normalization", "formula", "expansion",
    ],
    "Continuum.SmoothEntropy": [
        "theorem_one", "operator",
    ],
    "Continuum.TiltBound": [
        "domain", "recover", "one", "positive", "tilt_bound", "field_bound", "cost_nonneg", "budget_bound", "identity", "divide_bound", "factor_bound", "multiplier_pos", "penalty_bound", "penalty_pos", "charge_pos", "combine",
    ],
    "Continuum.IntervalHalf": [
        "join", "disjoint", "increment", "tail_bound", "exists_limit", "point_limit", "contract", "strongFor", "effectFor", "reflectedFor", "strong", "effect", "reflected",
    ],
    "Continuum.ComplementSample": [
        "effect_complement", "factor", "complementary_resolvent", "identity", "scaled_occupation", "scaled_difference", "occupation_difference",
    ],
    "Continuum.StrongSample": ["bound", "difference", "strong", "weighted", "limit"],
    "Continuum.HalfResponse": [
        "local_limit", "reflection", "at_zero", "opposite", "opposite'", "expanding", "positive_limit", "negative_limit", "estimates", "estimate",
    ],
    "Continuum.HalfOccupation": [
        "reflected", "derivative", "complementary", "split", "baseline", "evaluate", "estimate",
    ],
    "Continuum.IntervalTransport": [
        "transport", "intertwine", "scaling", "ext", "scale_segment", "rescale", "interior", "exterior",
    ],
    "Continuum.IntervalSteps": [
        "range", "width", "inner_step", "outer_step", "tail_step", "telescope", "limits",
    ],
    "Continuum.IntervalBalance": [
        "base", "empty", "add", "loss_add", "gain_add", "gain_eq", "loss_eq", "tail", "exterior_sum",
    ],
    "Continuum.IntervalExterior": [
        "whole_integrable", "whole_energy", "integral_limit", "strong_limit", "trace_limit", "difference", "limit",
    ],
    "Continuum.IntervalMirror": [
        "kernel_congr", "sample_congr", "translation", "reference_reflect", "segment_mirror_ae", "mirror", "full_mirror", "halves", "exterior",
    ],
    "Continuum.IntervalShift": [
        "eigen", "level_formula", "sample_formula", "trace_difference", "substitution",
    ],
    "Continuum.IntervalResponse": [
        "ref", "inside", "twice", "split", "exhaustion", "outer_limit", "balance", "localization",
    ],
    "Continuum.LogChord": [
        "denominator", "positive", "inverse", "image", "injective", "jacobian", "sinh_positive", "jacobian_abs", "substitution",
    ],
    "Continuum.CosineAverage": [
        "integrable_kernel", "integral_kernel_full", "integral_kernel", "integrable_half_moment", "uniform_average_error",
    ],
    "Continuum.ChordPhase": [
        "positive", "quadratic", "increment", "chord_bound", "far", "bounded", "uniform", "decay", "near", "measurable", "profile_measurable",
    ],
    "Continuum.ChordProfile": [
        "finite", "holder", "value", "estimate", "integrable_correction", "uniform_bound", "cutoff", "profile_integrable",
    ],
    "Continuum.IntervalOscillation": ["joint", "average", "estimate"],
    "Lattice.TubeAbsolute": [
        "normalized_loss_bound", "negative_bound", "short_negative", "gaussianTail_range", "tailUnit_pos", "gaussianTail_lower", "all_negative", "aggregate_negative", "real_shift_mean", "mean_abs_from_lower", "smooth_absolute_sampling", "projector_mean_eq", "smooth_geometric_absolute", "smooth_sea_absolute",
    ],
    "Lattice.TubeCriterion": ["smooth_geometric_iff"],
    "Lattice.TubeSea": ["angularWidth", "profile_and_projection", "smooth_sea_geometric_iff"],
    "Continuum.RemoteResponse": ["distribute", "change", "model", "section_continuous", "estimate"],
    "Continuum.RemoteInterval": ["uniform", "linear", "cancel"],
    "Continuum.IntervalShells": ["variation", "inside", "outside", "tail", "summable"],
    "Lattice.TubeCounting": [
        "card_le_volume", "cellDiameter_pos", "shift_dist", "point_mem", "point_dist", "sampleTube_measurable", "sampleTube_volume", "sampleTube_finite", "tube_covers_site", "changes", "normalized_tube_bound", "smooth_bound", "direction_scale", "continuum_ray", "smooth_width", "smooth_cooling_criterion",
    ],
    "Lattice.TubeExpansion": ["smooth_model", "averaged_of_model", "smooth_averaged"],
    "Continuum.WeightedPolynomial": ["power", "small", "error", "approximate"],
    "Continuum.ExcessApproximation": [
        "regular", "approximate", "series", "moment_series", "polynomial", "comparison", "add", "term",
    ],
    "Continuum.CylinderMoment": ["shift", "uniform", "chord", "nonneg"],
    "Continuum.PolynomialFibre": ["add", "term", "integrable", "limit", "cylinder_error"],
    "Continuum.BallCalibration": ["nonneg", "integrable", "integral", "error", "law", "scalar_eq"],
    "Continuum.IntervalArea": ["normalization", "coefficient", "expansion"],
    "Continuum.SectionTensor": [
        "finite_tensor", "acts", "first", "last", "factor", "dot", "norm", "sub",
    ],
    "Continuum.TensorFourier": [
        "mass", "factor", "pairing", "fourier", "conjugate", "backward", "compression",
    ],
    "Continuum.PlaneRow": ["acts", "pairing", "measurable", "square", "factor", "energy", "integrable"],
    "Continuum.BandEnergy": ["operator", "compressed", "contract", "cost", "missing", "compare"],
    "Continuum.PlanePacket": ["square", "norm", "wave_pair", "row_value", "density", "integrate"],
    "Continuum.PacketLimit": ["sample", "of_square", "inside"],
    "Continuum.SliceLoss": ["measurable", "majorant", "bound", "formula", "vanish", "negligible"],
    "Continuum.BallFibre": ["stable", "agree", "thin", "replace", "apply_one"],
    "Continuum.RowMoment": [
        "contract", "bound", "finite_row", "vector", "integrable", "eigen", "formula",
    ],
    "Continuum.PacketPowers": ["propagate", "lift", "identity", "mark", "limit"],
    "Continuum.FibreMoment": [
        "measured", "bound", "pointwise", "integrable", "fibre", "slices", "limit",
    ],
    "Continuum.SectionCoordinates": [
        "preserves", "first", "next", "dot", "pythagoras", "coordinate", "add", "normal", "dimension",
    ],
    "Continuum.Cylinder": ["preserves_product", "mass", "integral", "lengths", "base_box", "section_eq"],
    "Continuum.BallChord": [
        "continuous", "nonneg", "positive", "member", "included", "base_mem", "criterion", "inverse", "disintegrate",
    ],
    "Continuum.BallProjection": ["length", "along", "loss_eq", "projection"],
    "Continuum.IntervalExcess": [
        "region", "translate", "equality", "limit", "bounded", "continuous", "chord",
    ],
    "Continuum.ChordAverage": ["limit", "law", "reduce"],
    "Continuum.AxisSection": [
        "measured", "closed", "lower", "higher", "formula", "support", "integral", "integrable", "shift", "interval",
    ],
    "Continuum.NormalMix": ["cuts", "gap", "identity", "uniform", "curvature"],
    "Continuum.NormalDifference": ["commute", "bound", "all"],
    "Continuum.SlabIncrement": ["step", "point", "integral", "compare"],
    "Continuum.SlabScale": ["linear", "curvature", "double", "rescale", "step"],
    "Continuum.SlabLimit": ["rescale", "volume", "limit", "compare"],
    "Continuum.SlabCalibration": ["directional", "dyadic", "identify"],
    "Continuum.ImageDomain": [
        "positive", "smooth", "leave_image", "loss_image", "projection", "commutes", "covariance",
    ],
    "Continuum.PoleEstimate": ["regular", "diagonal", "separate", "single", "cover", "integral"],
    "Continuum.RankOneLimit": ["control", "threshold", "limit"],
    "Continuum.RankOnePath": ["injective", "formula", "transpose", "dual_formula", "limit"],
    "Continuum.AreaRigidity": ["product", "directional", "calibration"],
    "Continuum.RoundWindow": ["vertical", "differentiable", "side", "smooth", "nonzero", "direction"],
    "Continuum.UniversalExcess": ["rigidity", "calibration", "test", "expansion"],
    "Continuum.TwoFaces": [
        "involutive", "antipodal", "split", "split_ae", "integrable", "sum", "continuous", "even", "support", "moved", "translate",
    ],
    "Continuum.ReverseAxes": ["reflection", "cuts", "reflected", "integral", "box_sum"],
    "Continuum.FaceMixed": ["union", "cuts", "thin", "variation", "identity", "point"],
    "Continuum.FaceDifference": ["restrict", "integral", "bound", "second_diff", "curvature"],
    "Continuum.FaceScale": ["dilation", "rescale", "change", "estimate"],
    "Continuum.WidthIntegral": [
        "step", "regular", "integrable", "commute", "add", "continuity", "even", "formula",
    ],
    "Continuum.PlanarDensity": ["uniform", "integrate", "represent", "exists_density"],
    "Continuum.SurfaceModel": ["sum_bound", "apply_bound", "local_error"],
    "Continuum.TwoScaleLimit": ["right", "error", "comparison", "converge", "flat_limit"],
    "Continuum.BalanceLimit": ["choose_length", "shift", "match_rate", "ratio", "transfer", "expansion"],
    "Continuum.ExcessLimit": [
        "estimate", "decay", "expansion", "local_formula", "remainder", "limit", "reciprocal",
    ],
    "Continuum.EntropyArea": ["decomposition", "combine", "expansion"],
    "Continuum.PlaneMask": ["measured", "difference", "sign", "variation", "continuous"],
    "Continuum.FlatSlice": [
        "measurable", "support", "bound", "majorant", "integrable", "continuous", "rescaled", "scaled_integrable",
    ],
    "Continuum.TangentSlice": ["agree", "positive", "distance", "center", "compare"],
    "Continuum.BoxLayer": ["measured", "support", "bound"],
    "Continuum.TangentBound": ["line_bound", "uniform"],
    "Continuum.GraphShift": ["width_le", "near", "side", "range", "quadratic"],
    "Continuum.ShiftLayer": [
        "continuous", "measurable", "mass", "layer", "zero", "line_loss", "fits", "small", "asymptotic",
    ],
    "Continuum.ProjectedArea": ["even", "average", "uniform", "linear", "shift", "quadratic", "models"],
    "Continuum.GraphVariance": ["chart", "prediction", "link", "expansion", "projection", "positive"],
    "Continuum.GraphWeights": ["plateau", "good", "cont", "fade", "assemble", "exists_partition"],
    "Continuum.SurfacePatch": [
        "projection", "inside", "compact", "range", "dir", "grad", "continuous", "weight_cont", "weight_pos",
    ],
    "Continuum.GraphArea": ["finite", "integral", "integrable", "formula"],
    "Continuum.GraphLayer": ["lip", "support", "cutoff"],
    "Continuum.LocalFibres": [
        "bound", "product", "integral", "along", "line_int", "freeze", "comparison",
    ],
    "Continuum.SurfaceTransfer": ["single", "sum", "bound"],
    "Continuum.WidthOperator": [
        "zero", "change", "sub", "factor", "dilate", "limit", "monomial", "volume", "all_limit",
    ],
    "Continuum.WidthChange": [
        "same", "different", "inherit_bound", "bound", "increment", "comparison", "simultaneous",
    ],
    "Continuum.BoxEstimator": ["card", "factor", "limit", "step"],
    "Continuum.AxisSlab": [
        "origin", "thin", "member", "join", "separate", "cover", "cuts", "gap", "joins",
    ],
    "Continuum.MixedSlice": ["left", "right", "union", "restrict", "gap", "identity", "integrate"],
    "Continuum.MixedSupport": ["near", "occupied", "radius", "support"],
    "Continuum.MixedBound": ["control", "variation", "point", "uniform"],
    "Continuum.BoxIncrement": ["second_diff", "curvature", "bound"],
    "Continuum.BoxLocalization": ["telescope", "uniform", "layer_eq", "equality", "approximation"],
    "Continuum.VarianceDensity": ["continuous", "count", "identity", "limit"],
    "Continuum.EntropyThreshold": ["endpoint", "bound"],
    "Continuum.EntropyDensity": ["limit", "remainder", "spatial"],
    "Continuum.Rectangles": ["coordinates", "measured", "norm_le", "mono", "mass", "ext", "scale_box"],
    "Continuum.BoxTube": ["half", "slab", "shifted", "origin", "null", "negligible"],
    "Continuum.WindowSlice": [
        "slice_mem", "crop_mem", "translate", "zoom", "energy", "scaled", "constant",
    ],
    "Continuum.SliceContinuity": ["translate", "change", "continuous", "support", "integrable"],
    "Continuum.BoxAverage": ["dilation", "translate", "point", "integrable", "integral"],
    "Continuum.GrowingMask": [
        "radius", "local_const", "member", "eventual", "uniform", "rescale", "limit", "reduced_limit",
    ],
    "Continuum.VolumeTransport": [
        "inverse", "ae", "integrate", "finite", "norm_eq", "action", "onto", "preserves",
    ],
    "Continuum.DualChange": ["amplitude", "diagonal", "conjugate", "transfer"],
    "Continuum.ScalarChange": ["restricted", "valid", "dilation", "reflect"],
    "Continuum.LinearChange": ["nonsingular", "valid", "bijective", "determinant", "transfer", "affine"],
    "Continuum.OppositeSea": ["opposite", "reflected", "gram", "intertwine"],
    "Continuum.ReflectionTrace": ["rows", "commute", "reflected", "even"],
    "Continuum.HeightIntegral": [
        "measurable", "measurable_moving", "line", "integrable", "shear", "translate", "along",
    ],
    "Continuum.HeightBand": ["measurable", "finite", "small", "bound"],
    "Continuum.GraphTube": ["compact", "estimate", "finite", "uniform", "thin"],
    "Continuum.TubeCuts": [
        "combine", "inter", "union", "compl", "whole", "hyperplane", "lower", "below",
    ],
    "Continuum.TubeVariation": ["identity", "crossing", "variation", "smooth"],
    "Continuum.EntropyBudget": ["estimate", "control", "bound"],
    "Continuum.TraceExcess": [
        "positive", "control", "free", "unique", "empty", "exchange", "move", "void",
    ],
    "Continuum.PowerEnvelope": [
        "nonneg", "exchange", "mono", "chart", "uniform", "scaled_volume", "maximum",
    ],
    "Continuum.SmallWindow": ["cost", "bound", "uniform", "difference"],
    "Continuum.TraceModulus": ["kernel_zero", "bounded", "holder", "agrees"],
    "Continuum.GraphWindow": ["patch", "vertical", "normal_size", "level", "dist_foot", "foot_shift"],
    "Continuum.GraphTaylor": ["vanish", "center", "quadratic", "unit", "inner", "tangent"],
    "Continuum.GraphChart": ["separation", "parametrize", "chart", "charts"],
    "Continuum.GraphAtlas": ["atlas", "uniform", "tangent", "mixed_entropy"],
    "Continuum.FrequencyBlocks": ["action", "inside", "adj", "norm", "contract", "compare"],
    "Continuum.PacketCells": ["tail", "represents"],
    "Continuum.PhaseTiles": ["unit", "contract", "packets"],
    "Continuum.TangentTiles": ["scheme", "supports"],
    "Continuum.LocalPacking": ["bound", "net", "overlap"],
    "Continuum.RadialCells": ["unique", "outside", "inside", "cells", "stable"],
    "Continuum.ShiftedRadii": [
        "Parameters.large", "Parameters.range", "Parameters.excluded", "good_cell",
    ],
    "Continuum.BallPartition": ["outside", "covers"],
    "Continuum.PatchGeometry": ["bounded", "one_scale", "assemble"],
    "Continuum.SlabSize": ["measurable", "finite", "separate", "copies", "bound"],
    "Continuum.PatchFlatness": ["positive", "boundary", "inside", "patch", "local_estimate"],
    "Continuum.DilatedTangent": ["reverse", "occupation", "scaled"],
    "Continuum.PatchScale": ["pos", "large", "power", "many", "cost", "rapid"],
    "Continuum.QuadraticEstimate": ["geometric", "supports", "mixed_entropy"],
    "Continuum.WavePrice": [
        "positive", "parameter", "inverse", "reciprocal", "direct", "log_bound", "cost", "scalar", "identity", "norm",
    ],
    "Continuum.ResponseNorm": ["inverse", "contraction", "bound", "weight", "sandwich"],
    "Continuum.WindowVariation": [
        "value", "integral", "size", "compare", "fourier_bound", "regular", "spatial", "origin",
    ],
    "Continuum.WindowLog": [
        "allowed", "left", "right", "rule", "value", "evaluate", "data", "transfer", "reverse",
    ],
    "Continuum.FullPotential": ["commute", "acts", "self_adjoint", "cutoff", "exponential", "bound"],
    "Continuum.MarkedSea": [
        "unit_cost", "price_pos", "base_norm", "actual_norm", "local_norm", "global_norm", "gain_norm", "direct_norm", "reverse_norm", "solve", "log_bound", "acts", "x_inside", "y_inside", "z_inside", "monotone",
    ],
    "Continuum.SeaFamily": [
        "control", "Control.frame", "Control.x", "Control.y", "Control.coefficient", "Control.localSize", "Control.actualSize", "Control.movable", "Control.logarithm", "Control.weight", "Control.exp",
    ],
    "Continuum.FlatModel": ["restrict", "block", "forward", "backward"],
    "Continuum.TangentFit": [
        "base_model", "response_model", "weight_model", "x", "y", "right_model", "left_model", "direct_model", "reverse_model",
    ],
    "Continuum.PatchComparison": ["balanced", "primary_error", "secondary_error"],
    "Continuum.PacketCost": [
        "component", "one", "top_right", "top_left", "top_bound", "bottom_bound", "first", "second", "evaluate", "total", "constant_bound", "coarse",
    ],
    "Continuum.UniformPacket": ["select", "uniform"],
    "Continuum.FiniteAverage": ["constant", "sub", "scale", "apply", "map", "cost"],
    "Continuum.AverageBalance": ["balanced", "primary", "secondary"],
    "Continuum.Exceptional": ["nonempty", "exists_good", "average"],
    "Continuum.PatchAverage": ["bound"],
    "Continuum.MixedPower": ["uniform", "reduction"],
    "Continuum.Rates": [
        "Scale.one", "Scale.pos", "Order.mono", "Order.le", "Order.product", "Order.sum", "Order.constant", "Order.scale", "Poly.constant", "Poly.self", "Poly.le", "Poly.product", "Poly.sum", "Rapid.poly", "Rapid.le", "Rapid.product", "Rapid.sum", "Poly.norm", "Poly.of_le", "Poly.congr", "Poly.add", "Poly.sub", "Poly.mul", "Poly.smul", "Poly.smul_right", "Poly.rpow", "Poly.sqrt", "Rapid.norm", "Rapid.of_le", "Rapid.congr", "Rapid.add", "Rapid.sub", "Rapid.mul", "Rapid.smul", "Rapid.smul_right", "Rapid.rpow", "Rapid.sqrt", "Rapid.zero", "Rapid.left", "Rapid.tends", "Poly.pow",
    ],
    "Continuum.PowerChoice": ["degree_two", "degree_pos", "degree_limit", "rapid", "uniform"],
    "Continuum.BallCharacter": [
        "continuous", "unit", "integrable", "transform", "decay", "identity", "lower",
    ],
    "Continuum.ShiftEnergy": ["nonneg", "integrable", "energy", "tail"],
    "Continuum.Modulus": ["maximum", "high", "low", "volume"],
    "Continuum.SmoothFamily": [
        "Movable.add", "Movable.sub", "Movable.smul", "Movable.projection", "Movable.error", "Movable.tail", "Movable.conjugate",
    ],
    "Continuum.SmoothingRadius": ["positive", "decay", "majorant", "choose"],
    "Continuum.ShiftedMultiplier": ["undo", "pass", "cost"],
    "Continuum.MultiplierFamily": ["apply", "rapid", "Spatial.movable", "pair"],
    "Continuum.RegularPacket": [
        "Regular.add", "Regular.sub", "Regular.smul", "Regular.projection", "bound", "Regular.spatial",
    ],
    "Continuum.BandError": ["thin", "bound", "rapid"],
    "Continuum.LipFamily": ["vector", "apply"],
    "Continuum.PhaseFamily": [
        "exponential", "angle_lip", "projection", "unitary", "weighted", "regular",
    ],
    "Continuum.PacketModel": [
        "Preserves.identity", "Preserves.spatial", "Preserves.band", "Preserves.mul", "Preserves.add", "Preserves.sub", "Preserves.smul", "exact_model", "Models.identity", "Models.add", "Models.sub", "Models.smul", "Models.mul", "Models.zero",
    ],
    "Continuum.ModelResponse": ["cutoff", "transport", "models"],
    "Continuum.PacketFrame": [
        "value", "amplitude", "wave", "norm", "commute", "label", "restore", "fourier_cut", "projection_bound",
    ],
    "Continuum.FrameModel": ["size", "adj", "identity", "multiplier", "frequency_projection", "label"],
    "Continuum.TangentResponse": ["model"],
    "Continuum.WholeSpace": [
        "cancel", "cancel'", "character", "available", "acts", "slide", "flip", "norm_translate", "norm_modulate", "add", "zero",
    ],
    "Continuum.FourierMotion": ["representative", "density", "translation", "modulated", "modulation"],
    "Continuum.FourierReflection": ["conjugate", "continuous", "reflection", "values", "shift_values"],
    "Continuum.BoundedMultiplier": [
        "available", "acts", "estimate", "conjugate", "star", "commute", "mul",
    ],
    "Continuum.SpatialCut": [
        "bounded", "acts", "apply", "bound", "norm", "symmetric", "idempotent", "complement", "energy", "split", "extension",
    ],
    "Continuum.FrequencyCut": [
        "transform", "values", "inj", "norm", "idempotent", "symmetric", "complement", "energy", "split", "commutes", "measurable", "conjugate",
    ],
    "Continuum.AngularBand": [
        "measurable", "jacobian", "conjugate", "coefficient", "energy", "compression",
    ],
    "Continuum.BandSupport": [
        "zero", "sub", "add", "scale", "translation", "projection", "fixed", "closed", "disjoint",
    ],
    "Continuum.BandProduct": ["integrable", "integral", "value", "flip", "spectrum"],
    "Continuum.ExponentialBand": ["summation", "acts", "power", "stable"],
    "Continuum.BallMean": [
        "positive", "continuous", "integrable", "spectrum", "error", "identity", "limit",
    ],
    "Continuum.LocalPairing": ["finite", "test", "norm", "shifted", "shift", "mean"],
    "Continuum.MeanValues": ["double", "average", "bound", "upper"],
    "Continuum.ExponentialLimit": ["strong", "bound", "converge", "preserve"],
    "Continuum.HardySplit": ["measurable", "left", "right", "null", "reflected", "split"],
    "Continuum.HardyLog": ["split", "estimate", "low", "high", "negative", "positive", "left", "right"],
    "Continuum.FactorIdentity": ["equation", "solves", "compare"],
    "Continuum.FlatResponse": [
        "factor", "reflected", "dual", "normal", "weighted", "theorem_one", "bound",
    ],
    "Continuum.FlatPhase": [
        "measurable", "norm", "bounded", "acts", "unitary", "cancel", "value", "scale", "dual", "transfer",
    ],
    "Continuum.TraceForm": [
        "unique", "zero", "smul", "add", "sub", "star", "weighted", "right", "left", "factor",
    ],
    "Continuum.SquareSum": ["matrix", "dual", "star", "from_basis", "left", "right", "from_gram"],
    "Continuum.TraceCycle": ["absolute", "row", "cycle"],
    "Continuum.TraceDefect": ["commute", "cyclic", "swap"],
    "Continuum.DressedProjection": ["identity", "reverse", "forward", "deformed", "undressed"],
    "Continuum.BalancedPair": ["sandwich", "scale", "add", "sum", "identity"],
    "Continuum.CompressionPair": ["push_one", "solved", "response"],
    "Continuum.CompressionAlgebra": ["transport", "commutation", "weights"],
    "Continuum.FrameIntegral": ["strong", "square", "sum", "mem", "diagonal"],
    "Continuum.PlaneRows": ["amplitude", "square", "length", "rows", "separable", "mem", "diagonal"],
    "Continuum.WaveMask": [
        "restrict", "compress", "square", "separate", "commutes", "all", "invertible",
    ],
    "Continuum.WaveResponse": ["trace", "resolvent", "base", "solves"],
    "Continuum.WaveComparison": ["square", "cancel"],
    "Continuum.PlaneExpectation": ["norm", "integrable", "bound", "translate", "inverse"],
    "Continuum.PlaneShell": ["skin_nonneg", "translation", "volume_bound", "difference"],
    "Continuum.PacketBound": [
        "positive", "nonneg", "left", "mode_right", "mode_left", "shell", "product", "multiples", "shift",
    ],
    "Continuum.PacketProducts": ["nonneg", "unit", "sub", "product"],
    "Continuum.PacketSeries": ["scaled", "multiplied", "commutator", "series"],
    "Continuum.PacketSwitch": ["unit", "complement", "product", "finite", "bump"],
    "Continuum.PacketLibrary": ["separate", "cover", "library", "common"],
    "Continuum.PlaneCriterion": ["positive", "normalized", "estimate", "reduction"],
    "Continuum.TraceWeight": ["bound", "converges", "value", "unique", "cyclic", "add", "smul"],
    "Continuum.WeightExpansion": ["square", "absolute", "row", "column", "represents"],
    "Continuum.SquareFTC": ["integrate", "ftc", "swap", "rectangle"],
    "Continuum.ResolventPath": ["regular", "derivative", "linear", "line", "affine", "cont"],
    "Continuum.LogPotential": ["radial", "transverse", "continuous", "integrable", "gradient"],
    "Continuum.MixedHessian": ["change", "difference"],
    "Continuum.PencilBound": [
        "add", "scale", "identity", "positive", "scalar", "form", "invertible", "path", "triple", "cube",
    ],
    "Continuum.RadialLog": ["denominator", "integral", "unit_path", "level", "eigen"],
    "Continuum.LogSpectrum": ["interval", "component", "formula"],
    "Continuum.SignedDuality": ["exchange", "represents", "effect", "potential_eq", "union"],
    "Continuum.SpectralHessian": ["simplify", "formula"],
    "Continuum.WindowHessian": ["realize", "combined_eq", "identity"],
    "Continuum.VariancePair": ["formula", "cross", "mixed"],
    "Continuum.WindowVariance": ["evaluation", "identity", "independence"],
    "Continuum.SquareAverage": ["integrable", "product", "sub", "bound", "error"],
    "Continuum.SeparableResponse": [
        "positive", "continuous", "regular", "integral", "average", "product",
    ],
    "Continuum.WindowResponse": ["regular", "average", "reference", "estimate"],
    "Continuum.VarianceBudget": ["estimate", "difference", "bound"],
    "Continuum.AreaVariance": ["estimate", "area"],
    "Continuum.ResponseTransfer": ["controls", "reduction"],
    "Continuum.Multipliers": [
        "congr", "unique", "zero", "one", "sub", "add", "scale", "product", "power", "bound", "exists_map", "duality", "adj", "unitary",
    ],
    "Continuum.MultiplierSeries": ["finite", "tail", "lift", "sum"],
    "Continuum.ZeroExtension": [
        "restrict_mem", "restrict_bound", "action", "extension", "cancel", "inner", "mask",
    ],
    "Continuum.SpatialMask": [
        "acts", "bound", "image", "back", "inner", "projection", "transform", "compression", "compression_trace", "represents",
    ],
    "Continuum.MarkedWindows": ["union", "constant", "commute", "marker"],
    "Continuum.MixedWindow": ["reduction", "boundary"],
    "Continuum.SampleDecay": ["integer", "compare", "weighted", "absolute", "periodize"],
    "Continuum.SwitchFunctions": ["norm", "unit", "complement", "product", "finite", "join"],
    "Continuum.DirectionalCut": ["phase_eq", "norm_freq", "sampled", "good"],
    "Continuum.SeparatingDirections": ["direction", "separate", "cover"],
    "Continuum.FiniteSelectors": ["row_active", "row_inactive", "assemble", "library"],
    "Continuum.ExponentialWeights": ["sum", "absolute", "ratio", "weighted"],
    "Continuum.SwitchPhase": ["measurable", "unit", "cost", "common"],
    "Continuum.UniformMixed": ["budget", "uniform"],
    "Continuum.PatchGrid": ["bin", "encode", "net"],
    "Continuum.PatchCover": ["size", "chart", "empty", "mono", "union", "glue", "compact"],
    "Continuum.ScaledMixed": ["frontier_eq", "cover", "reduction", "commutator"],
    "Continuum.AmbientTrace": ["summable", "complete"],
    "Continuum.OrthogonalJoin": ["compact", "symmetric", "expansion", "pair", "add"],
    "Continuum.Copies": [
        "first", "second", "separate", "fst", "snd", "action", "adj", "norm", "spectrum",
    ],
    "Continuum.RankBound": ["mono", "nonneg", "add", "scale", "sub", "sandwich", "positive"],
    "Continuum.RankSum": ["ordinary", "sum"],
    "Continuum.Mixer": [
        "unit_inner", "unit_norm", "anti_norm", "diff", "twice", "apply", "interchange", "multiply", "adj", "unit", "first", "second",
    ],
    "Continuum.PhaseDefect": ["diagonal", "reduce", "commutator", "contraction", "half_norm", "cost"],
    "Continuum.PhaseSwitch": ["intertwine", "cut", "merge", "difference", "defect", "bound"],
    "Continuum.UnitaryTrace": ["transport", "paired"],
    "Continuum.CutTrace": [
        "resolvent", "logarithm", "fluctuation", "entropy", "spectrum", "unitary", "join", "isometry",
    ],
    "Continuum.MixedReduction": ["exists_criterion", "mixed"],
    "Continuum.Band": ["finite", "exists_spectrum", "represents", "measured", "diagonal", "subtract"],
    "Continuum.ShiftedBand": ["inverse", "unit", "conjugate", "difference", "cover", "bound"],
    "Continuum.ProductCost": ["zero", "left", "right", "rule", "product", "power", "times"],
    "Continuum.UnitShell": ["plus", "times", "concatenate", "crosses", "weight_nonneg", "bound"],
    "Continuum.CommutatorSeries": ["series", "bound"],
    "Continuum.BoundaryControl": [
        "mono", "unit", "subtract", "complement", "product", "power", "series", "frequency", "fourier",
    ],
    "Continuum.BoseSum": [
        "positive", "potential_series", "energy_series", "power", "integral_term", "gamma", "integral_mode", "sum", "first", "second",
    ],
    "Continuum.FermiSum": ["double", "logarithm", "weighted", "integrate", "first", "second"],
    "Continuum.RenyiMean": [
        "reflect", "interior", "inverse", "strip", "real_soft", "one", "other", "half", "total",
    ],
    "Continuum.LogShift": [
        "measurable", "basic", "finite", "zero", "reflect", "cut", "left", "right", "cost", "tails", "entropy",
    ],
    "Continuum.LogisticCoordinate": [
        "inverse", "image", "jacobian", "finite", "integral", "transfer", "mass", "middle", "decay", "entropy",
    ],
    "Continuum.ReferenceValue": [
        "translated", "rescale", "centered", "resolvent", "reflect", "velocity", "primitive", "moment", "logarithm", "vanish", "variance",
    ],
    "Continuum.ReferenceShift": ["mass", "tails", "value"],
    "Continuum.TraceReduction": ["entropy", "fluctuation", "resolvent", "logarithm", "reduction"],
    "Continuum.LogResolvent": [
        "unit", "inverse", "move", "derivative", "residual", "error", "mass", "finite", "log_finite", "test_finite", "approximation", "transfer",
    ],
    "Continuum.LogAllowance": [
        "one", "mild", "tail", "exact_scale", "undo", "restore", "shrink", "combine", "reduction",
    ],
    "Continuum.VarianceResolvent": [
        "derivative", "residual", "finite", "approximation", "transfer", "reduction",
    ],
    "Continuum.SpectrumCount": [
        "measurable", "density_measurable", "density_finite", "expansion", "full", "local_bound", "tails", "derivative",
    ],
    "Continuum.SpectrumTrace": ["real", "large", "step", "sum", "evaluate"],
    "Continuum.TraceTests": [
        "den", "resolvent", "logarithm", "variance", "entropy", "ordinary", "formula",
    ],
    "Continuum.RankShift": [
        "finite", "interval", "tails", "levels", "formula", "ordinary", "resolvent", "logarithm", "entropy", "reduction",
    ],
    "Continuum.ResolventWeight": ["both", "positive", "crude", "vertical", "balance", "bound"],
    "Continuum.ResolventDerivative": ["derivative", "local_bound", "measurable", "measurable_D"],
    "Continuum.ShiftTransform": ["finite", "majorant", "integrable", "bound", "holomorphic"],
    "Continuum.TestDerivative": ["along", "pointwise", "derivative", "entropy", "formula"],
    "Continuum.ShiftIntegral": ["finite", "exchange", "formula"],
    "Continuum.ContourRate": ["integral", "rate"],
    "Continuum.EndpointShells": [
        "positive", "mono", "measurable", "disjoint", "inside", "cover", "ends", "weight_le", "identity", "summable",
    ],
    "Continuum.EndpointShift": ["bound", "local_mass", "weighted"],
    "Continuum.RealResolvent": [
        "positive", "derivative", "change_of_variable", "transform", "polynomial", "estimate", "reduction",
    ],
    "Continuum.StripTransfer": [
        "real", "imaginary", "slab", "edge", "regular", "transfer", "height", "interpolate",
    ],
    "Continuum.SimplePole": [
        "ne", "at_center", "away", "one", "quotient", "nonzero", "analytic", "split",
    ],
    "Continuum.ContourMass": ["integrable", "total", "kernel", "finite", "integral"],
    "Continuum.StripContour": ["rectangle", "translate", "ends"],
    "Continuum.LogisticContour": ["large", "sides", "identity"],
    "Continuum.LogisticResolvent": [
        "unit", "project", "positive", "scale_pos", "lower", "nonzero", "bounded", "derivative", "analytic", "continuous",
    ],
    "Continuum.LogisticTransform": ["ray_finite", "path_finite", "inverse", "rotate", "pair", "formula"],
    "Continuum.FermiLog": [
        "positive", "nonzero", "floor", "analytic", "analytic_fill", "argument", "reflect", "complement", "bound", "bound_fill", "tail",
    ],
    "Continuum.RenyiStrip": ["analytic", "reflect", "one", "tail", "other", "test"],
    "Continuum.RenyiTransform": ["soft_real", "log_real", "fill_real", "scaled", "value", "formula"],
    "Continuum.GramSeries": [
        "rank", "rank_sum", "converges", "compact", "action", "form", "positive", "symmetric", "trace",
    ],
    "Continuum.PositiveTrace": [
        "Spectrum.operator", "Spectrum.form", "Spectrum.nonneg", "Spectrum.trace", "Spectrum.unique", "construct", "add",
    ],
    "Continuum.LevelCount": [
        "heavy", "mem", "finite", "zero", "nonneg", "piece", "supported", "integral", "integrable",
    ],
    "Continuum.CountComparison": ["lower", "upper", "interlace", "mono"],
    "Continuum.ShiftBudget": ["summable", "ignore", "truncate", "cap"],
    "Continuum.LocalShift": ["capped", "one_side", "bound"],
    "Continuum.RankExpansion": ["estimate", "identity", "weights", "form", "shift"],
    "Continuum.CappedTrace": ["restrict", "cap", "bound"],
    "Continuum.PowerCaps": ["positive", "integral", "finite"],
    "Continuum.PowerComparison": ["formula", "finite_test", "moments"],
    "Continuum.TraceCover": ["estimate", "pieces", "finite", "form", "bound"],
    "Continuum.PhaseModulation": [
        "finite", "isometry", "bound", "action", "translate", "energy", "integrable",
    ],
    "Continuum.FermiCover": ["compare", "bound"],
    "Continuum.WindowPower": ["scale", "admissible", "entropy", "below"],
    "Dipolar.StaggeredMargin": ["first", "net", "line_bounds"],
    "Dipolar.SixSpin": ["ground", "excess", "pairs_cost", "formula", "eligible", "evaluate"],
    "Dipolar.SixBounds": [
        "second", "tiny", "distance", "close", "lower", "gap", "below_square", "below_thin", "below_tall", "cancellation", "exceptional",
    ],
    "Dipolar.WallShapes": ["different", "equal", "square", "here", "unique", "shape", "evaluate"],
    "Dipolar.ExceptionalHeights": ["tall", "through", "second", "exceptional"],
    "Dipolar.WallActivity": ["one", "both", "two_levels"],
    "Dipolar.StaggeredTerms": [
        "exceptional", "regular", "multiplicities", "activities", "expansion", "all",
    ],
    "Dipolar.HalfModes": [
        "axis_measurable", "measured", "fiber", "finite", "single", "split", "decay", "bound",
    ],
    "Dipolar.PulseScaling": ["mass", "rescale", "integral", "dominated", "domination", "asymptotic"],
    "Dipolar.StaggeredKernel": ["far", "leading", "shifted"],
    "Dipolar.StaggeredSplitting": ["lower", "line_limit", "splitting", "ratio"],
    "Dipolar.SquareIrrational": ["pi_sq", "slope"],
    "Dipolar.RotationMean": ["circle"],
    "Dipolar.FoldedRotation": ["range", "uniform", "perturb"],
    "Dipolar.LengthScale": [
        "slope", "pos", "irrational", "grows", "factor", "normalization", "line_bound", "line_error",
    ],
    "Dipolar.EdgeGradient": ["gradient"],
    "Dipolar.RunnerUp": [
        "adjacent", "valid", "value", "nonneg", "right", "left", "alternatives", "lower", "tie",
    ],
    "Dipolar.BondRounding": [
        "base_frac", "small", "large", "width", "middle", "left", "right", "round", "distance",
    ],
    "Dipolar.LengthSpacing": ["estimate", "small_gap", "convergence", "law"],
    "Dipolar.WideMargin": ["surplus", "columns_cut", "end_window", "through"],
    "Dipolar.EdgeOrbit": ["symm", "trans", "distinct", "frame", "anchored"],
    "Dipolar.ExcitationPair": ["unique", "realize", "classify", "levels"],
    "Dipolar.SpacingLaw": ["realize", "identify", "uniform"],
    "Dipolar.RunRemainder": ["exact_energy", "truncate", "vanishes", "difference", "source", "compare"],
    "Dipolar.TailBarrier": ["sandwich", "rough"],
    "Dipolar.RunExpansion": ["modes", "expansion"],
    "Dipolar.LengthProfile": ["weight_pos", "envelope", "quadratic", "optimum"],
    "Dipolar.LengthWindow": [
        "shift", "wide", "coarse", "estimate", "size", "limits", "inside", "outside",
    ],
    "Dipolar.LengthCount": ["cardinality", "coefficient", "bound", "count"],
    "Dipolar.CutoffRoom": ["buffer"],
    "Dipolar.OrdinaryTerms": ["mem", "multiplicities", "expansion", "terms", "all", "splitting"],
    "Thermal.HullSupport": ["support", "pairs", "identity", "interaction", "charge", "comparison"],
    "Thermal.WeightedLevels": ["isolated", "weighted", "reflect"],
    "Thermal.ReflectedSecant": ["lower", "bracket", "absorb"],
    "Thermal.ExpClose": [
        "same", "decay", "Close.symm", "sum_bound", "Close.trans", "Close.sub", "Close.mul", "Bounded.const", "Bounded.inv", "Close.bound", "Close.tends", "Close.multiply", "Close.scaled", "normalize", "Close.congr",
    ],
    "Dipolar.CellVariation": ["strength_nn", "envelope", "limited", "price", "change", "pair"],
    "Dipolar.CellComparison": ["accuracy"],
    "Dipolar.CellTangent": ["tilt", "reflect", "finite", "common", "count", "tangent"],
    "Dipolar.CellSecant": ["estimate", "both", "derivative", "calibrated"],
    "Dipolar.TangentLimit": ["prepared", "control"],
    "Dipolar.LevelConvexity": ["convex", "bounded"],
    "Dipolar.TangentTransfer": ["scaled", "derivative"],
    "Dipolar.ThermalSeries": ["tuned", "derivative", "expansion"],
    "Dipolar.PhaseEnergy": ["exchange", "identity", "asymptotic", "signed"],
    "Dipolar.LatentHeat": ["derivative", "constant", "counted", "positive", "leading", "isolated"],
    "Dipolar.HeatingFamilies": ["checker", "staggered", "first", "ordinary", "from_columns"],
    "Dipolar.EveryHeat": ["corollary", "all", "sign"],
    "Dipolar.OrbitUniqueness": ["compare", "unique", "point", "agree", "identify", "tuned"],
    "Dipolar.OrbitExpansion": ["tighten", "derivative", "expansion"],
    "Thermal.PowerJump": ["temperature_convex", "support", "lower", "change"],
    "Thermal.EnergyLaw": ["asymptotic", "signed"],
    "Dipolar.OrbitReadings": [
        "invariant_of_symmetry", "period", "signal", "supporting", "planes", "varies", "differential",
    ],
    "Dipolar.OrbitEnergy": ["exchange", "centered", "identity", "asymptotic", "signed"],
    "Dipolar.CargoBound": ["family", "total"],
    "Dipolar.CargoRealization": ["ground", "nonempty", "inj", "floor", "single", "realize"],
    "Dipolar.CargoRadius": ["project", "diameter", "size", "localized"],
    "Dipolar.FinitePattern": [
        "changed", "first", "live", "here", "exterior", "injective", "represent", "shrink", "independent", "balance", "translate", "periodic",
    ],
    "Dipolar.CompactSpectrum": [
        "location", "exists_tile", "bounded", "mem_patterns", "catalogue", "next_cost", "gap", "choose",
    ],
    "Dipolar.PeriodicTally": ["restrict", "slide", "compare", "bound", "transfer"],
    "Dipolar.PatternTally": [
        "mem", "local_eq", "average", "periodic", "floor", "bounded", "growth", "smooth",
    ],
    "Dipolar.PatternCounts": ["identifies", "upper", "lower", "data"],
    "Dipolar.LevelMultiplicity": ["finite", "zero", "nonzero", "fibre", "sum"],
    "Dipolar.PeriodAgreement": ["common", "periodic", "formula", "independent"],
    "Dipolar.OrbitCatalogue": ["catalogue", "sums", "both", "expansion"],
    "Dipolar.FirstContrast": ["missing", "derivative", "constant", "single", "lower", "leading"],
    "Dipolar.DensityRecovery": ["unique", "determine", "levels", "same", "within_orbit"],
    "Dipolar.TwoSeries": ["derivative", "expansion", "corollary"],
    "Dipolar.PowerTaylor": ["first_nn", "second_nn", "third_nn", "increment", "linear", "quadratic"],
    "Dipolar.Exponent": [
        "dim", "pos", "decomposition", "origin", "nonnegative", "radial", "kernel", "reflection", "coupling_sum", "summable", "converges",
    ],
    "Dipolar.PowerDecay": ["degree", "factor", "third", "increment"],
    "Dipolar.PowerGibbs": ["series", "one_row", "change"],
    "Dipolar.PowerMask": [
        "cubic", "translate", "effective_sum", "shifted_increment", "gradient", "rest_sum", "identity",
    ],
    "Dipolar.PowerPatch": ["envelope", "tends_to_zero", "estimate", "means", "limit", "minimum"],
    "Dipolar.OrbitPair": ["common", "enlarged", "setup", "lower", "tied", "neutral"],
    "Dipolar.StripeReflection": ["reflect_point", "inverse", "quotient", "value", "permute"],
    "Dipolar.OrbitSignal": ["repeats", "mean", "exchange", "separation"],
    "Dipolar.OrbitSlopes": [
        "choose_laws", "location", "branch", "horizontal", "vertical", "supporting", "planes", "exchange_continuous", "continuous", "varies", "zero",
    ],
    "Dipolar.OrbitCurve": [
        "common_energy", "bound", "derivative", "continuous", "regular", "flat", "jump",
    ],
    "Dipolar.TwoOrbits": ["injective", "ordered", "theorem_one"],
    "Dipolar.OrbitInput": [
        "forward", "independent", "multiples", "translation", "moved", "closed", "symmetric", "regular", "theorem_one",
    ],
    "Dipolar.EveryCrossing": ["narrow", "test", "theorem_six", "shift_and_selection", "ordinary"],
    "Dipolar.ExcitationDiagram": ["Lowest.move", "canonical", "unit", "frame", "row", "theorem_seven"],
    "Dipolar.LocalTranslation": [
        "pointwise", "refl", "move", "Covers.add", "Covers.scale", "Covers.trans",
    ],
    "Dipolar.SmallArithmetic": ["strict", "split", "pair", "band", "spin_step"],
    "Dipolar.SmallBits": [
        "size", "pop_value", "field_bit", "ink_bit", "count_turns", "count_same", "count_square",
    ],
    "Dipolar.SmallBlock": ["separate", "columns", "next", "interactions", "subtotal", "exclude"],
    "Dipolar.SmallCases330": ["verified"],
    "Dipolar.SmallCases331": ["verified"],
    "Dipolar.SmallCases332": ["verified"],
    "Dipolar.SmallCases340": ["verified"],
    "Dipolar.SmallCases341": ["verified"],
    "Dipolar.SmallCases342": ["verified"],
    "Dipolar.SmallCases343": ["verified"],
    "Dipolar.SmallCases440": ["verified"],
    "Dipolar.SmallCases441": ["verified"],
    "Dipolar.SmallCases442": ["verified"],
    "Dipolar.SmallCases443": ["verified"],
    "Dipolar.SmallCases450": ["verified"],
    "Dipolar.SmallCases451": ["verified"],
    "Dipolar.SmallCases452": ["verified"],
    "Dipolar.SmallCases453": ["verified"],
    "Dipolar.SmallCases454": ["verified"],
    "Dipolar.SmallCases550": ["verified"],
    "Dipolar.SmallCases551": ["verified"],
    "Dipolar.SmallCases552": ["verified"],
    "Dipolar.SmallCases553": ["verified"],
    "Dipolar.SmallCases554": ["verified"],
    "Dipolar.SmallCases560": ["verified"],
    "Dipolar.SmallCases561": ["verified"],
    "Dipolar.SmallCases562": ["verified"],
    "Dipolar.SmallCases563": ["verified"],
    "Dipolar.SmallCases564": ["verified"],
    "Dipolar.SmallCases565": ["verified"],
    "Dipolar.SmallCompression": ["scale", "shrink", "mono", "order", "window", "transport"],
    "Dipolar.SmallCost": ["injection", "value", "charge_bound"],
    "Dipolar.SmallCounting": ["count"],
    "Dipolar.SmallExchange": ["integrated", "hi", "upper", "high_exchange", "cutoff"],
    "Dipolar.SmallField": [
        "benefit", "reduce", "read_sign", "savings", "table", "interior", "endpoints", "lower", "nonneg", "boundary", "slope", "intercept", "truncate", "affine",
    ],
    "Dipolar.SmallLevels": ["choose", "representation"],
    "Dipolar.SmallMarks": ["valid", "identity", "few", "transitions", "interior"],
    "Dipolar.SmallOverlap": [
        "self", "bounds", "identity", "shift_bound", "accumulated", "absolute", "reduce", "level_test", "column", "contact",
    ],
    "Dipolar.SmallPair": ["single", "ordered", "joined", "exclude"],
    "Dipolar.SmallPayment": ["coefficient", "planar_bound", "aligned", "coverage"],
    "Dipolar.SmallPrice": ["align", "match_pair", "relocate", "mixed"],
    "Dipolar.SmallRange": ["verified"],
    "Dipolar.SmallReading": ["next", "relative", "decode", "read"],
    "Dipolar.SmallReserve": ["five", "certified", "endpoints", "mask", "boundary"],
    "Dipolar.SmallSearch": [
        "bill_head", "after", "reserve_bound", "sound", "initial", "minimum", "classify",
    ],
    "Dipolar.SmallShapes": ["order", "two", "rectangle", "classify"],
    "Dipolar.SmallSpin": ["rectangle_value", "line_value", "pair_value", "local_value"],
    "Dipolar.SmallWord": ["total", "initial", "final", "shape", "constant"],
    "Dipolar.MiddleFaces": ["face_ok", "tip_ok"],
    "Dipolar.MiddleTable": [
        "satellite", "ev", "cast_m", "cast_u", "cast_a", "cast_b", "enclosed", "verified",
    ],
    "Dipolar.Middle32": ["data", "face", "tip"],
    "Dipolar.Middle33": ["data", "face", "tip"],
    "Dipolar.Middle34": ["data", "face", "tip"],
    "Dipolar.Middle35": ["data", "face", "tip"],
    "Dipolar.Middle36": ["data", "face", "tip"],
    "Dipolar.Middle37": ["data", "face", "tip"],
    "Dipolar.Middle38": ["data", "face", "tip"],
    "Dipolar.Middle39": ["data", "face", "tip"],
    "Dipolar.Middle40": ["data", "face", "tip"],
    "Dipolar.Middle41": ["data", "face", "tip"],
    "Dipolar.Middle44": ["data"],
    "Dipolar.Middle59": ["data"],
    "Dipolar.MiddleShift": ["norm_sq", "dual", "shift", "point", "radius", "weighted", "bound"],
    "Dipolar.MiddleRates": [
        "pi", "length", "root_bound", "decay", "bounded", "point", "first", "second", "third",
    ],
    "Dipolar.MiddleSquare": ["nn", "upper", "antitone", "compare"],
    "Dipolar.MiddleRank": ["nonneg", "cap", "budget", "scheme", "evaluate", "estimate"],
    "Dipolar.MiddleCosts": ["sqrt_bound", "ceiling", "faces", "paid", "early", "later", "last"],
    "Dipolar.MiddleWindow": ["table", "ordered", "full", "first_range", "next_range"],
    "Dipolar.MiddleRange": ["short", "thin", "cut", "amount", "test_of", "test"],
    "Dipolar.BroadCrossing": ["test", "crossing", "band"],
    "Dipolar.Stencil": ["each", "positive", "signs", "eq", "swap", "canonical", "test"],
    "Dipolar.StencilAngle": ["inside", "outside", "transfer"],
    "Dipolar.StencilCode": ["core_eval", "fixed_eval", "row_eval", "block_eval", "sound"],
    "Dipolar.StencilChart": ["interior"],
    "Dipolar.StencilCover": [
        "smooth", "continuity", "point", "box", "Box.join", "Box.split", "swap", "close_left", "close_right", "verified",
    ],
    "Dipolar.StencilBounds": ["one", "bounds", "budget", "residue", "estimate", "cutoff"],
    "Dipolar.StencilBudget": ["valid", "amount", "sum", "both", "two", "scheme", "total_eq", "score_eq"],
    "Dipolar.StencilCutoff": ["below", "simple", "strict", "thin", "ranked"],
    "Dipolar.Stencil3": ["spectral"],
    "Dipolar.Stencil4": ["spectral"],
    "Dipolar.Stencil5": ["spectral"],
    "Dipolar.Stencil6": ["spectral"],
    "Dipolar.Stencil7": ["spectral"],
    "Dipolar.Stencil8": ["spectral"],
    "Dipolar.Stencil9": ["spectral"],
    "Dipolar.Stencil10": ["spectral"],
    "Dipolar.Stencil11": ["spectral"],
    "Dipolar.Stencil12": ["spectral"],
    "Dipolar.Stencil13": ["spectral"],
    "Dipolar.Stencil14": ["spectral"],
    "Dipolar.Stencil15": ["spectral"],
    "Dipolar.Stencil16": ["spectral"],
    "Dipolar.Stencil17": ["spectral"],
    "Dipolar.Stencil18": ["spectral"],
    "Dipolar.Stencil19": ["spectral"],
    "Dipolar.Stencil20": ["spectral"],
    "Dipolar.Stencil21": ["spectral"],
    "Dipolar.Stencil22": ["spectral"],
    "Dipolar.Stencil23": ["spectral"],
    "Dipolar.Stencil24": ["spectral"],
    "Dipolar.Stencil25": ["spectral"],
    "Dipolar.Stencil26": ["spectral"],
    "Dipolar.Stencil27": ["spectral"],
    "Dipolar.Stencil28": ["spectral"],
    "Dipolar.Stencil29": ["spectral"],
    "Dipolar.Stencil30": ["spectral"],
    "Dipolar.Stencil31": ["spectral"],
    "Dipolar.StencilFirst": [
        "test6", "test7", "test8", "test9", "test10", "test11", "test12", "test13", "test14", "test15", "test16",
    ],
    "Dipolar.StencilMiddle": ["test17", "test18", "test19", "test20", "test21", "test22", "test23"],
    "Dipolar.StencilLast": [
        "test24", "test25", "test26", "test27", "test28", "test29", "test30", "test31",
    ],
    "Dipolar.StencilRange": ["test", "crossing", "band"],
    "Dipolar.GaussianDual": ["gaussian_eq", "finite", "solve", "move", "increment"],
    "Dipolar.GaussianMass": ["point", "step", "shrink", "small", "decays", "bound"],
    "Dipolar.HeatDifference": ["monotone", "sign", "nn", "series", "ceiling", "mirror", "portion"],
    "Dipolar.HeatRetained": [
        "measure", "expression", "finite", "integral", "split", "decompose", "monotone", "recovery", "rpow", "point", "ceiling",
    ],
    "Dipolar.HeatCoefficients": [
        "nn", "upper", "finite", "total", "positive", "bound", "discarded", "covered", "product",
    ],
    "Dipolar.HeatSquare": ["factor", "minorant", "portion", "row", "finite", "compare"],
    "Dipolar.HeatMargin": ["uniform", "transfer", "radial", "perturb", "paired"],
    "Dipolar.HeatBalance": ["drift", "control", "bound", "positive", "paid", "five"],
    "Dipolar.HeatWindow": ["clip", "ordered", "canonical", "swap", "full", "pays"],
    "Dipolar.HeatReserve": ["tail", "step_le", "long", "close", "budget"],
    "Dipolar.HeatScheme": ["nonneg", "order", "cap", "budget", "scheme", "evaluate", "criterion"],
    "Dipolar.HeatBase": ["discount_eq", "rate", "point", "estimate", "first", "second"],
    "Dipolar.HeatShell": ["radial", "discount_le", "point", "row_le", "grow", "advance"],
    "Dipolar.HeatRange": [
        "base", "harmonic", "short", "middle", "high", "test", "classify", "crossing", "band",
    ],
    "Dipolar.MixedTile": ["nonneg", "response", "dot_freq", "average", "angles", "cont", "contF"],
    "Dipolar.MixedBudget": ["nn", "value", "law", "optimal", "bound", "continuous", "spectral"],
    "Dipolar.MixedAxis": ["pos", "turn_nn", "angles_nn", "fee_nn", "layers_sum", "bound"],
    "Dipolar.MixedStripe": [
        "inc", "covered", "below", "square", "unit", "affected", "member", "rows", "tile_value", "jump",
    ],
    "Dipolar.MixedHeights": ["outside", "shift_sum", "exact_turn", "count", "positive", "jump"],
    "Dipolar.MixedWeights": ["offset_sum", "weight", "stripe", "across"],
    "Dipolar.MixedRedistribution": ["defect", "total", "pair", "both", "nonneg"],
    "Dipolar.MixedEstimate": ["occupied", "local_bound", "two_columns", "basic", "test"],
    "Dipolar.MixedRank": [
        "initial", "extra", "successor", "interval", "outside", "selected", "weighted",
    ],
    "Dipolar.MixedMany": ["stripe", "across", "column", "lower", "bound"],
    "Dipolar.LayerCount": [
        "formula", "rev", "sum", "even", "positive", "interval", "diff", "step", "bound", "self",
    ],
    "Dipolar.LayerMoment": ["positive", "radical", "drop", "nn", "partial_sum", "finite", "bound"],
    "Dipolar.LayerKernel": ["bound", "both", "sum_form", "coupling_even", "vertical", "split"],
    "Dipolar.LayerRows": [
        "memF", "memG", "occupied", "regroup", "pair_sum", "expand", "collect", "level", "stable",
    ],
    "Dipolar.LayerEnergy": ["entry", "identity", "estimate", "lower", "stack", "minimum", "flat_nn"],
    "Dipolar.LayerPrice": [
        "mono", "succ", "nn", "covered", "majorant", "spread", "uniform", "basic", "apply_bound",
    ],
    "Dipolar.LayerCrossing": [
        "identity", "between", "distant", "far", "long_bound", "initial", "first", "harmonic", "lower", "coefficient", "satellite_fee", "upper",
    ],
    "Dipolar.LayerNarrow": [
        "pair", "segment", "enlarge", "small", "size", "comparison", "thin", "criterion",
    ],
    "Thermal.Mixed": [
        "Row.moved", "Row.outside", "Row.pair", "Row.second", "Row.weighted", "telescope", "redistribute", "two_columns", "finite_score",
    ],
    "Dipolar.SecondCases20": ["verified"],
    "Dipolar.SecondCases21": ["verified"],
    "Dipolar.SecondCases30": ["verified"],
    "Dipolar.SecondCases31": ["verified"],
    "Dipolar.SecondCases32": ["verified"],
    "Dipolar.SecondBits": [
        "byte_check", "truncate", "byte_value", "pop_value", "stripe_lt", "stripe_bit", "field_bit", "ink_bit",
    ],
    "Dipolar.SecondCounting": [
        "count_turns", "count_same", "count_square", "count_pair", "size", "count",
    ],
    "Dipolar.SecondReserve": ["four", "eight", "certified", "endpoints", "xor", "boundary"],
    "Dipolar.SecondSearch": [
        "bill_head", "after", "reserve_bound", "sound", "initial", "minimum", "classify",
    ],
    "Dipolar.SecondExhaustion": ["checks", "classify"],
    "Dipolar.SecondReading": ["residue_lt", "next", "relative", "decode", "read"],
    "Dipolar.SecondStencils": [
        "turn", "agree", "mixed", "testing", "square_value", "axial", "oblique", "local_value",
    ],
    "Dipolar.SecondCost": ["injection", "identify", "value", "charge_bound"],
    "Dipolar.SecondWord": ["total", "append", "ends", "initial", "final", "shape", "extent"],
    "Dipolar.SecondBars": [
        "interval", "order", "touch", "length", "membership", "within", "one", "two", "four",
    ],
    "Dipolar.SecondShapes": ["paired", "ordered", "blocks", "classify"],
    "Dipolar.SecondTail": ["nonnegative", "decreasing", "mass", "cube", "radial", "tail"],
    "Dipolar.SecondOrdered": ["forward", "backward", "cross", "separate", "ordered", "wide_cost"],
    "Dipolar.SecondRectangle": ["up", "benefit", "edge", "credit_floor", "value"],
    "Dipolar.SecondSquares": ["checked", "point", "slab_sum", "estimate", "pair", "narrow_cost"],
    "Dipolar.RunFrame": ["unique", "realize"],
    "Dipolar.SecondSelection": ["first", "second", "test", "theorem_five", "band"],
    "Dipolar.AngularCells": ["add_assoc", "join", "sum"],
    "Dipolar.AngularRatio": [
        "bounds", "monotone", "edge_mono", "unit", "normal", "product", "boundary", "compare",
    ],
    "Dipolar.AngularRounding": [
        "size", "mesh", "radix", "target", "floor", "power", "round_factor", "round", "factor_cap", "coefficients",
    ],
    "Dipolar.AngularEvaluation": [
        "positive", "plus", "scale", "multiply", "divide", "step", "nonnegative",
    ],
    "Dipolar.AngularLimit": ["advance", "next", "lower", "gaussian"],
    "Dipolar.AngularEndpoint": [
        "factor_mono", "coeff_mono", "raw_decreasing", "decreasing", "polynomial", "quarter",
    ],
    "Dipolar.AngularMeasure": [
        "log_bound", "integer", "squared", "bound", "frac_pos", "frac_lt", "cutoff_pos", "reverse", "width", "endpoints",
    ],
    "Dipolar.AngularArea": ["nonnegative", "rounding", "point", "subset", "cell"],
    "Dipolar.AngularQuadrature": ["region", "nonnegative", "integral", "rounded", "edge"],
    "Dipolar.SecondCore": [
        "positive", "discriminant", "linear", "outer", "comparison", "small", "middle",
    ],
    "Dipolar.SecondBorder": ["lower", "upper", "exterior"],
    "Dipolar.SecondQuarter": ["pair", "compare", "edge"],
    "Dipolar.SecondSymbol": ["left", "chord", "right", "full"],
    "Dipolar.SecondPrice": [
        "hn", "vn", "pn", "expansion", "minorant", "estimate", "optimal", "h_cont", "v_cont", "raw_cont",
    ],
    "Dipolar.SecondOrientation": [
        "mono_nn", "side_nn", "tr_nn", "is_nn", "nn", "average", "mean", "bound", "mono_cont", "side_cont", "tr_cont", "is_cont", "cont",
    ],
    "Dipolar.SecondWitness": [
        "same", "opposite", "wall", "equal", "witness_two", "wall_three", "witness_three",
    ],
    "Dipolar.SecondBoundary": ["jump", "band", "adjacent", "inward", "edge"],
    "Dipolar.SecondBudget": ["realization", "coverage", "count", "few_two", "few_three", "few"],
    "Dipolar.SecondJumps": ["pair", "accumulate", "transitions", "interior"],
    "Dipolar.SecondLevels": ["bits", "cuts", "representation", "blank", "support"],
    "Dipolar.SecondCompression": ["shrink", "mono", "order", "window", "transport"],
    "Dipolar.RunSeries": [
        "absolute", "summand", "integral", "domination", "ae", "finite", "evaluate", "endpoint", "strict", "positive", "decrease",
    ],
    "Dipolar.RunSite": [
        "long_sum", "short_sum", "four", "natural", "axis", "vertical", "radial", "point", "identity",
    ],
    "Dipolar.RunEnergy": [
        "energy", "symm", "point", "union", "mem", "axis", "interaction_sum", "extend", "succ", "one", "interval", "edge",
    ],
    "Dipolar.RunLength": [
        "hasSum", "vanishes", "delta", "strict", "exists_length", "positive", "test", "fails", "identify", "before", "after", "minimum", "multiplicity", "increment", "decline", "wider",
    ],
    "Dipolar.HarmonicLine": [
        "geometric", "valid_series", "norm_term", "summable", "integrable", "represents", "total", "basel", "main", "residue", "line",
    ],
    "Dipolar.CubeBounds": ["minor", "major", "lower", "upper", "enclosure", "has_tail", "bound"],
    "Dipolar.TransverseTail": ["comparison", "remainder", "first"],
    "Dipolar.HarmonicBounds": [
        "density", "central_bound", "corrections", "base", "enclosure", "one", "two", "three",
    ],
    "Dipolar.ExchangeTwo": ["second", "third", "value", "bounds"],
    "Dipolar.EdgeTwo": [
        "first_tail", "second_tail", "width_two", "width_three", "lengths_two", "lengths_three", "exact_two", "exact_three", "single_two", "single_three", "pair_three", "narrow", "wide",
    ],
    "Dipolar.ExchangeTest": ["average", "high", "lower", "monotone"],
    "Dipolar.MediumExchange": ["cert3", "bound3", "cert4", "bound4"],
    "Dipolar.LargeExchange": ["cert5", "bound5", "cert6", "bound6"],
    "Dipolar.InteriorField": [
        "cheap", "benefit", "residue", "position", "small", "decreases", "four", "seven", "next", "margin",
    ],
    "Dipolar.RunSeparation": [
        "sum", "linear", "diverges", "finite", "floor", "ceiling", "gap", "large", "order", "all", "two", "three",
    ],
    "Dipolar.SingleColumn": ["mono", "split", "separated", "run", "lower", "through"],
    "Dipolar.RunAnchors": ["split", "frequency", "anchor", "different", "equal", "unique", "same"],
    "Dipolar.RunCatalog": ["support", "price", "through", "reach", "shape", "gap"],
    "Dipolar.RunActivities": ["least", "empty", "count", "data"],
    "Dipolar.RunTransfer": ["compare", "count", "expand", "below", "consequence"],
    "Dipolar.RunBands": ["exact_cost", "starts", "from_cut", "from_first", "first_two", "minimum"],
    "Dipolar.ColumnCriterion": ["safe", "thermal", "displacement", "ordinary"],
    "Thermal.FrequencyGain": ["tail_size", "combine", "improve"],
    "Thermal.CountedLevels": ["bounds", "estimate"],
    "Thermal.ExponentialTransfer": ["absorb", "constant", "frequency", "transfer"],
    "Dipolar.FieldCharge": ["protect", "half"],
    "Dipolar.CellGain": ["shift", "price", "estimate"],
    "Dipolar.CellExpansion": ["bulk", "both"],
    "Dipolar.ColdLimit": ["vacant", "movement", "exact", "improved", "limits"],
    "Dipolar.EnergyList": ["counts", "measure", "displacement"],
    "Dipolar.LocalFamily": ["covered", "contained", "size_bound", "realize"],
    "Dipolar.LocalFrequency": ["chosen", "upper", "lower", "discrepancy", "disjoint"],
    "Dipolar.LocalSpectrum": ["eval", "floor", "data"],
    "Dipolar.OrdinaryDensity": ["shape", "density", "listed", "sum", "cancellation"],
    "Dipolar.SecondActivity": ["tighten", "coefficient"],
    "Dipolar.OrdinaryShift": ["narrow", "wide", "expand", "above", "transition", "selected"],
    "Dipolar.StripeFrame": [
        "mem", "push", "cancel", "different", "linear", "negative", "kernel", "covariance", "cost", "edges", "boundary", "frequency", "seed", "frame",
    ],
    "Dipolar.OrdinarySelection": ["unique", "list", "theorem_three"],
    "Dipolar.StripeStencil": [
        "next_bound", "lost_rev", "bend_rev", "symmetric", "seam_rev", "unchanged", "empty",
    ],
    "Dipolar.CenterScore": [
        "tri_cont", "plus_cont", "minus_cont", "cont", "tri_nn", "nn", "average", "reverse", "triangle_mean", "estimate", "cost",
    ],
    "Dipolar.StencilReading": ["equal", "corner", "closest", "square", "center", "readout"],
    "Dipolar.StripeStrip": [
        "inner_rev", "joint_rev", "step_sum", "bit", "match_row", "price", "estimate", "identical", "zero", "fits_empty",
    ],
    "Dipolar.StripCost": ["sound", "certified", "inequalities"],
    "Dipolar.StripMargins": [
        "split", "last", "telescope", "outside", "payment", "boundary", "transition",
    ],
    "Dipolar.StripBudget": ["spend", "exterior", "unique"],
    "Dipolar.StripBlocks": ["flat", "runs", "endpoint", "top", "bottom", "compress"],
    "Dipolar.StripWord": ["cheaper", "checked"],
    "Dipolar.StripDistance": ["verified"],
    "Dipolar.StripEnumeration": ["pass"],
    "Dipolar.StripSound": ["bound", "visit_sound", "complete", "classify"],
    "Dipolar.StripScan": ["tail", "scan", "bound", "final", "length", "cell", "seen"],
    "Dipolar.StripCharge": ["bits", "rows", "flank_sum", "assemble", "out", "equality"],
    "Dipolar.StripCatalog": ["active", "occurs", "list"],
    "Dipolar.StripShape": ["placed", "read", "physical", "exhaust"],
    "Dipolar.StripConstants": ["lower", "tail", "kernel_upper", "envelope", "exchange"],
    "Dipolar.FlipEnergy": ["single", "energy", "uniform", "translated"],
    "Dipolar.StripLinks": ["chain", "read", "product", "radial", "lower", "bound"],
    "Dipolar.StripPrices": ["checked", "lower", "only"],
    "Dipolar.OrdinaryTie": ["read", "member", "symm", "field", "stencil"],
    "Dipolar.OrdinaryShapes": ["anchor", "different", "equal", "identify", "read", "classified"],
    "Dipolar.OrdinarySpectrum": [
        "order", "same", "one", "diagonal_bond", "opposite", "pair", "exact_cost", "spectrum",
    ],
    "Dipolar.CentralProduct": ["between", "pos", "antitone", "recursion", "exact_product", "control"],
    "Dipolar.AngularTail": ["step", "pay", "next", "geometric", "partial_bound", "truncation"],
    "Dipolar.AngularPrefix": ["lower", "left", "right", "two", "extra"],
    "Dipolar.AngularFloor": ["three_even", "five_even", "nonneg", "left_bound", "right_bound"],
    "Dipolar.LowerIntercept": ["expand", "lower", "integrate"],
    "Dipolar.LowerSlope": ["expand", "lower", "integrate"],
    "Dipolar.UpperIntercept": ["expand", "lower", "integrate"],
    "Dipolar.UpperSlope": ["expand", "lower", "integrate"],
    "Dipolar.UpperCurvature": ["expand", "lower", "integrate"],
    "Dipolar.AngularMoments": [
        "left_formula", "right_formula", "left_sum", "right_sum", "left", "right",
    ],
    "Dipolar.ShortSums": ["first", "second", "ordinary"],
    "Dipolar.AngleConstants": ["first_le", "first_moment", "second_le", "second_moment"],
    "Dipolar.SharpEdge": [
        "combo_outer", "curvature", "combination", "fraction", "chord", "mean_bound", "left",
    ],
    "Dipolar.OrdinarySymbol": ["left_penalty", "right_penalty", "edge_left", "edge_right", "residual"],
    "Dipolar.OrdinaryPrice": [
        "raw", "triangle", "point", "estimate", "nearest", "mono", "triangles", "nonnegative", "bound", "finite",
    ],
    "Dipolar.OrdinaryWitness": [
        "triangle_sum", "unit", "extend", "price_count", "corner_eq", "mismatch_eq", "triangle_eq",
    ],
    "Dipolar.AxialSupport": [
        "optimal", "upper", "prev", "next", "same", "turned", "before", "after", "external", "marker", "entry",
    ],
    "Dipolar.CornerShape": [
        "present", "bounded", "nonzero", "mark", "four", "at_least_four", "rectangle",
    ],
    "Dipolar.AxialRight": ["flat", "reduce", "one_row", "many", "isolated", "endpoint", "minimum"],
    "Dipolar.FlipSlope": [
        "affine", "split", "between", "even_term", "multiple", "symmetry", "exact_slope", "integer", "dichotomy",
    ],
    "Dipolar.StaggeredBands": ["equal", "left", "right", "minimum", "attained"],
    "Dipolar.ExitCount": [
        "hits", "axes", "small", "pair", "singleton", "horizontal", "vertical", "classify",
    ],
    "Dipolar.NeelBoundary": [
        "support", "alternate", "opposite", "outgoing", "slope", "compare", "rectangle",
    ],
    "Dipolar.NeelShapes": ["dot", "adjacent", "one_eq", "two_eq", "four_eq", "large", "realize"],
    "Dipolar.NeelThresholds": ["first", "left", "tail", "estimate", "bounds", "order"],
    "Dipolar.NeelDiagram": [
        "first", "second", "le", "one_iff", "two_iff", "four_iff", "minimum", "attained",
    ],
    "Dipolar.LimitStripe": [
        "read", "flat", "periodic", "shifts", "optimal", "price", "changes", "extreme", "jump",
    ],
    "Dipolar.MarkedJump": ["walk", "ends", "rows", "columns"],
    "Dipolar.SixCorners": ["zero", "three", "unit_entry", "total", "units", "dimensions", "lines"],
    "Dipolar.LimitReduction": ["lower", "sparse", "column", "segment"],
    "Dipolar.LimitEnergy": [
        "representation", "positive", "horizontal", "tied", "auxiliary", "reference", "residual", "first_bound", "cutoff", "preferred",
    ],
    "Dipolar.UniformField": ["periodic", "rectangle"],
    "Dipolar.AxialMinimum": [
        "centered", "field", "alternating", "vertical", "double", "equal", "minimum",
    ],
    "Dipolar.AxialField": ["extend", "field", "point_cost", "pair_cost"],
    "Dipolar.AxialBand": ["inside", "left_iff", "right_iff", "steep", "minimum", "realize", "attained"],
    "Dipolar.QuadraticTheta": ["nonnegative", "damp", "polynomial", "angular", "strong", "estimate"],
    "Dipolar.DifferenceMoment": ["polynomial", "integrates", "numeric", "bound"],
    "Dipolar.GradientPrice": [
        "expand", "nonnegative", "Fourier", "expectation", "integrated", "mean", "stationary",
    ],
    "Dipolar.LocalPenalty": ["count", "limit", "transfer", "price"],
    "Dipolar.RowVariation": [
        "telescope", "integer", "norm", "unit", "both", "distance", "segment", "lower",
    ],
    "Dipolar.CornerArray": ["value", "integer", "square", "price_eq", "transpose", "integral.transpose"],
    "Dipolar.MarkedLines": ["choose", "row", "rows", "projects", "columns"],
    "Dipolar.StaggeredReduction": ["count", "lower", "small", "rectangle"],
    "Dipolar.WallConstants": ["transverse", "paired", "power", "second", "third"],
    "Dipolar.WallMargin": ["finite", "value", "polynomial", "pointwise", "lower", "above", "below"],
    "Dipolar.WallProfile": [
        "quotient", "square", "nonzero", "offset", "shift", "symmetry", "origin", "bound", "alternate", "first", "at_wall", "interior", "end_step", "next",
    ],
    "Dipolar.WallSeries": [
        "absolute", "series", "summand", "integral", "domination", "ae", "finite", "evaluate", "endpoint",
    ],
    "Dipolar.WallOrder": ["positive", "decrease", "two", "upper", "decay", "upper_sum", "nonnegative"],
    "Dipolar.SingleSite": ["long_sum", "short_sum", "four", "vertical", "radial", "point", "identity"],
    "Dipolar.BlockEnergy": [
        "at_site", "local_sum", "pair_values", "correction", "internal_sum", "total", "evaluate",
    ],
    "Dipolar.WallBox": ["column", "adjacent", "shape", "eligible", "one", "two"],
    "Dipolar.ThinCost": [
        "side_min", "corner_min", "exchange", "one_pair", "pair", "lower", "one", "horizontal",
    ],
    "Dipolar.WallSpectrum": [
        "decrease", "upper", "cutoff", "positive", "identity", "double", "square", "tall", "rest",
    ],
    "Dipolar.WallIsolation": ["block", "gap", "least", "derivative", "frequency"],
    "Dipolar.WiderCrossing": ["positive", "zero", "narrow", "wide", "expand", "below", "transition"],
    "Thermal.PhaseFraction": [
        "left", "right", "proportion", "either", "smaller", "errors", "low", "high",
    ],
    "Dipolar.FixedExchange": ["combine", "narrow", "wide", "staggered", "first"],
    "Dipolar.StaggeredSelection": ["vertical", "formula", "at_two", "order", "theorem_four"],
    "Dipolar.ThetaRemainder": ["symmetric", "step", "geometric", "local_bound", "bound", "series"],
    "Dipolar.ThetaMinorant": ["negative", "polynomial", "first", "angular", "product", "estimate"],
    "Dipolar.GaussianMoment": ["value", "monomial", "Moment.add", "Moment.scale", "lower", "upper"],
    "Dipolar.SharpSymbol": ["polynomial", "integrates", "numeric", "gap"],
    "Dipolar.StrongPlaquette": ["gap", "correlation_gap", "axial_lower", "stationary"],
    "Dipolar.SquareCharge": ["unit", "marked", "count", "background_exact", "lower"],
    "Dipolar.SparseCorners": ["swap", "endpoints", "pair", "three", "run", "rectangle"],
    "Dipolar.RectangleFlip": ["changed", "value", "points", "small", "rectangle_of_sparse", "rectangle"],
    "Dipolar.WindowIdentity": ["row", "boundary", "zero", "increment", "recurrence"],
    "Dipolar.WindowMinimum": ["decreasing", "compare", "finite", "limit", "minimum"],
    "Dipolar.IntervalPairs": [
        "card", "sum", "formula", "zero", "bound", "row", "series", "gaussian_loss",
    ],
    "Dipolar.CornerIntegral": [
        "bound", "summable", "integrable", "integral_eq", "norm_sum", "integral", "factorization", "finite", "minimum",
    ],
    "Dipolar.TiedBackground": ["member", "read", "one", "two", "symm", "field"],
    "Dipolar.ReversalEnergy": [
        "correlation", "turn", "site", "overlap_sum", "loss_eq", "pair_bound", "weighted_sum", "summable", "evaluate",
    ],
    "Dipolar.RectangleSplit": [
        "phase_one", "field", "base", "summable", "symmetric", "zero", "identity", "split",
    ],
    "Dipolar.SideSum": ["factor_eq", "exchange_cost", "radial", "sum"],
    "Dipolar.SideTransform": [
        "series", "sum", "integrable", "integral", "absolute", "ae", "finite", "representation",
    ],
    "Dipolar.SideGap": [
        "finite", "exchange", "integrable", "side_eq", "shortest", "pointwise", "strict", "positive", "short", "upper", "minimum",
    ],
    "Dipolar.RectangleGap": ["pos", "outside", "expand", "internal_two", "square", "sides", "isolated"],
    "Dipolar.AxisCutoff": [
        "point", "column", "summable", "even", "half", "natural", "tail", "estimate", "cutoff",
    ],
    "Dipolar.FirstExcitation": [
        "positive", "box", "one", "column", "adjacent", "two", "identify", "isolated", "spectrum", "selection",
    ],
    "Thermal.InsertionCost": ["between", "monotone", "shift_cost", "probability"],
    "Thermal.VacancyScan": ["split", "empty", "deletion", "scan"],
    "Thermal.ShapeTail": ["expensive", "tail", "length_le", "small_count"],
    "Thermal.ActivityWindow": ["hull", "pressure"],
    "Thermal.FirstLevel": ["distribute", "bounds", "estimate"],
    "Thermal.Arrhenius": ["scale", "residual"],
    "Thermal.Antialignment": ["support", "measurable", "nonnegative", "all", "local_bound", "bond"],
    "Thermal.NeelLaw": [
        "pattern", "translate", "twice", "rev", "propagate", "unique", "orbit", "support", "identify", "limit", "selection",
    ],
    "Dipolar.CellInsertion": ["suppression", "finite", "estimate"],
    "Dipolar.LevelDensity": ["bulk", "both"],
    "Dipolar.ActivityCooling": ["identity", "drift_nn", "drift_bound", "parameters", "constants"],
    "Dipolar.ThermalDisplacement": ["price_at_tie", "counts", "scaled", "shift"],
    "Dipolar.CrossingCoefficient": ["identify", "coefficient"],
    "Dipolar.BlockDefect": [
        "mem", "anchor", "close", "different", "same", "ext_pad", "closed", "covered", "ground", "nonempty", "injective", "contained", "size_bound", "realize", "shrink", "spent",
    ],
    "Dipolar.BlockCount": [
        "price", "fits", "chosen", "upper", "lower", "discrepancy", "full", "move", "half", "level_of_isolated",
    ],
    "Dipolar.CheckerSelection": ["expand", "above", "stable", "selection"],
    "Continuum.MarkedPartitions": [
        "unfold_chains", "nil", "cons", "membership", "split_sum", "sign_cons", "signed_count", "weight_empty", "weight_cons", "signed_product", "signed_difference",
    ],
    "Continuum.TailMoment": ["right", "left", "line", "joint", "inner", "first"],
    "Continuum.ThresholdMinimum": [
        "integrable", "tail", "measurable", "finite", "survival", "centered", "lower", "bound", "continuous",
    ],
    "Continuum.MarkedMinimum": [
        "fold", "vertex_eq", "continuous_vertices", "levels_eq", "weight_eq", "one", "reduce", "continuous_total", "higher",
    ],
    "Continuum.BlockRotation": [
        "used_iff", "member", "perm", "sum_rotate", "marked_head", "recover", "marked", "shift_index", "cut",
    ],
    "Continuum.ListMinimum": ["ofFn", "mean", "finite", "transfer", "shift_mean", "translate", "perm"],
    "Continuum.CyclicMinimum": [
        "base", "zero", "cons_levels", "start", "opening", "finish", "walk_neg", "signed", "total_weight", "close", "rotate", "decomposition", "cancel",
    ],
    "Continuum.BlockOrders": [
        "order_iff", "length", "count", "cut_split", "joined", "multiplicity", "cut_valid", "size_sum", "comp_iff", "fiber", "ways_pos",
    ],
    "Continuum.OrbitAverage": ["group", "grouped", "match_kernel", "higher"],
    "Continuum.SortThresholds": [
        "diffuse", "independent", "coordinate", "project", "distinct", "measurable_cone", "unique", "pull", "change", "unsort",
    ],
    "Continuum.OrderedPeak": ["rank", "peak_eq", "pointwise", "integrable", "expectation", "evaluate"],
    "Continuum.SimplexCancellation": [
        "evaluate", "number", "zero_levels", "size_limit", "at_partition", "reduction", "higher",
    ],
    "Continuum.EdgeVariance": ["boundary", "ratio", "at_zero", "both", "variance"],
    "Continuum.FrequencyLists": [
        "cut_sums", "orders_eq", "formula", "permutation_cancel", "four", "six",
    ],
    "Continuum.FourthIntegral": [
        "finite_peak", "add", "same_length", "both", "neg_sum", "neg_partials", "split", "balanced",
    ],
    "Continuum.LogisticDensity": [
        "measurable_phi", "representation", "product_nonneg", "product_density", "cons", "transport",
    ],
    "Continuum.SpacingCoordinates": [
        "shift", "order", "coordinate", "measurable_sector", "formula", "spacing",
    ],
    "Continuum.SpacingIntegral": [
        "finite", "translate", "recover", "identify", "vanish", "equation_4_81",
    ],
    "Lattice.FourPoint": ["propagate", "progression", "no_zeros", "positive", "relation", "addition"],
    "Lattice.Progression": ["positive", "twice", "recurrence", "doubling", "lower", "same", "multiples"],
    "Lattice.HyperbolicLine": [
        "addition", "solution", "ratio_eq", "derivative", "choose", "common", "fraction",
    ],
    "Lattice.CycleRigidity": [
        "continuous", "extend", "normalized", "unique_scale", "classify", "characterization",
    ],
    "Lattice.LogisticRigidity": ["continuous", "zero", "real", "evaluate", "determine"],
    "Continuum.OrderedBlocks": [
        "smaller", "expand", "empty", "sum", "linear", "insert_sum", "factor_ne", "shift_exp", "difference",
    ],
    "Continuum.EdgeCancellation": [
        "profile", "decay", "envelope", "measurable", "pair", "split", "integrable", "cancel", "higher",
    ],
    "Continuum.ThresholdSpectrum": ["symmetric", "translate", "square", "valid", "measurable", "gap"],
    "Continuum.ThresholdOverlap": [
        "limits", "bounded", "range", "monotone", "factor", "intersection", "length", "integrable", "dual", "finite",
    ],
    "Continuum.MovingInterval": [
        "nonneg", "indicator", "line", "finite", "swap", "compute", "integrable", "dominate",
    ],
    "Continuum.ThresholdProfile": ["scale", "off", "positive", "cap", "change", "extent_int", "average"],
    "Continuum.ThresholdError": ["contain", "covers", "estimate"],
    "Continuum.ThresholdWeight": ["estimate", "envelope", "quadratic"],
    "Continuum.ThresholdChart": ["frozen", "point", "total", "compare", "speed"],
    "Continuum.ThresholdBand": ["exterior", "interior", "local_bound"],
    "Continuum.ThresholdRays": ["local_model", "rescale", "correction"],
    "Continuum.LogisticLaw": [
        "measurable", "inverse", "mass", "tail", "value", "moments", "positive", "cap", "difference", "regular",
    ],
    "Continuum.LogisticWindow": ["integrable", "beta", "reflection", "transform", "multiplier", "decay"],
    "Lattice.ThresholdVariance": ["admissible", "template", "identify", "crossover"],
    "Lattice.FermiDirac": ["identification", "ray", "admissible", "local_estimate", "crossover"],
    "Continuum.WarmComparison": ["budget_le", "control", "remaining", "estimate", "compare"],
    "Continuum.MomentLimit": ["bound", "profile", "zoom", "linear", "limit", "transfer"],
    "Continuum.RayReference": [
        "divide", "restore", "quadratic", "ordinary", "dominate", "width_int", "integral_error", "restore_error",
    ],
    "Continuum.ThermalPair": ["ordinary", "reference", "difference", "estimate", "uniform"],
    "Continuum.LogControl": ["pointwise", "doubling", "iterate", "growth"],
    "Continuum.ReferenceMoment": ["close", "measured", "model", "inherit_moment", "valid"],
    "Continuum.ThermalRays": [
        "measurable", "weight_int", "image", "integrate", "line_norm", "first", "mass", "linear", "envelope",
    ],
    "Continuum.RayFormula": ["cancel", "evaluate_eq", "transform", "formula"],
    "Continuum.SinhWindow": ["even", "range", "decay", "identity", "rate_pos"],
    "Continuum.ThermalKernel": ["rescale", "change", "model_eq", "correction"],
    "Continuum.AbsoluteCosine": ["nonneg", "bound", "integrable", "regularized", "formula"],
    "Continuum.BoundaryMoment": ["scalar", "finite", "slice", "identity"],
    "Lattice.WarmShift": ["growth", "sampling"],
    "Lattice.ThermalVariance": ["model", "formula", "averaged", "uniform"],
    "Lattice.LocalIncrement": ["identity", "mass", "template"],
    "Lattice.FermiSurface": ["identify", "uniform"],
    "Lattice.WarmVariance": ["boundary", "crossover"],
    "Continuum.HilbertRows": ["square", "parseval", "sum", "countable", "gram"],
    "Continuum.RowOperator": ["bound", "finite", "norm_bound", "realizes", "unique"],
    "Continuum.FiniteKernel": [
        "section_m", "row_finite", "pairing", "measurable_pair", "energy_eq", "measurable_energy", "estimate", "energy_int", "row_int", "family", "apply_ae", "sum",
    ],
    "Continuum.KernelProduct": [
        "reverse", "integrable", "dual", "adjoint_eq", "symmetric", "rows", "representative", "column_norm",
    ],
    "Continuum.KernelTrace": [
        "measurable_product", "product_bound", "gram_integrable", "first", "second", "difference",
    ],
    "Continuum.FourierRows": [
        "phase_norm", "amplitude", "bounded", "correlation", "kernel_eq", "gram_kernel", "mass_eq", "square_eq",
    ],
    "Continuum.FourierTrace": [
        "integral_form", "bases", "self_adjoint", "first", "second", "variance_sum", "variance_trace",
    ],
    "Continuum.FourierContraction": [
        "square", "norm_eq", "integrable", "parseval", "identity", "full_energy", "contraction", "quadratic",
    ],
    "Continuum.TraceExpansion": ["finite", "identity", "expansion"],
    "Continuum.Diagonalization": ["orthogonal", "basis"],
    "Continuum.FiniteTail": ["by_vectors", "approximation", "compact"],
    "Continuum.SpectralCount": ["form", "norm", "energy", "dimension", "count"],
    "Continuum.PowerTail": ["budget", "summable", "rate", "powers"],
    "Continuum.TaylorBound": ["geometric"],
    "Continuum.WaveWords": ["card", "split", "norm_bound", "finite"],
    "Continuum.WaveMoments": ["monomial_int", "coefficient", "inner_moment", "power", "cancel"],
    "Continuum.WaveTail": [
        "norm_bound", "pair_bound", "error", "residual", "pointwise", "rapid", "compact", "compact_gram",
    ],
    "Continuum.FermiSpectrum": ["symmetric", "eigenvalue", "exists_decomposition", "trace", "count"],
    "Continuum.Renyi": ["reflect", "loss", "small", "one", "low", "power_le", "high", "admissible"],
    "Continuum.DiagonalTrace": ["norm", "converges", "action", "diagonal", "split", "exchange", "trace"],
    "Continuum.SpectralAction": ["orthogonal", "represents", "unique"],
    "Continuum.RenyiTrace": ["bounds", "operator", "basis", "measured", "sum_eq", "exists_unique"],
    "Continuum.FourierPairing": [
        "transposed", "length", "reverse", "swap", "conjugate", "intertwine", "level", "separate",
    ],
    "Continuum.FourierDuality": ["balance", "rows", "transport", "endpoint", "exchange"],
    "Continuum.EntropyGap": ["low", "high", "minimum", "variance", "small", "upper"],
    "Continuum.EntropyGrowth": ["compare", "bounds"],
    "Continuum.CauchyRay": [
        "density", "formula", "upper", "lower", "on_left", "on_right", "integrable", "compute", "transform", "invert", "cosine",
    ],
    "Continuum.ExponentialChord": [
        "evaluate", "mass", "supported", "logarithm", "log_finite", "tail", "lengths", "log_length", "chord", "mean", "identity", "formula", "bounds", "increasing", "lipschitz",
    ],
    "Continuum.SoftCutoff": [
        "measurable", "small", "large", "first", "second", "inverse", "first_integrable", "cancellation", "finite", "error", "comparison", "expansion", "whole",
    ],
    "Continuum.Directions": [
        "unit", "projection", "finite_width", "scale", "width_continuous", "image", "transform", "finite_rise", "model",
    ],
    "Continuum.CauchyPair": [
        "direction", "line_error", "integrable", "identity", "intercept_measurable", "bounded_width", "finite_intercept", "expansion",
    ],
    "Continuum.AngleTerm": [
        "range", "uniform", "measurable", "integrable", "read", "evaluation", "correction", "symmetry",
    ],
    "Continuum.PairedExpansion": ["matching", "linear", "dual", "residual", "combine", "expansion"],
    "Continuum.Cusp": ["zoom_error", "zoom_limit", "read"],
    "Continuum.SpectralMoment": [
        "weight_range", "finite_moment", "finite_poisson", "line_integral", "pointwise", "comparison", "tangent",
    ],
    "Continuum.AngularMeasure": ["measurable_angle", "recover", "identity", "limit"],
    "Continuum.NormalMeasure": ["basis_bound", "mass", "cluster", "represents", "exists_model"],
    "Continuum.TangentMeasure": ["represents", "same_width", "existence", "models", "formula"],
    "Continuum.GeometricExpansion": ["identity", "representation", "exists_projection", "coefficients"],
    "Continuum.VarianceArea": ["projection_iff", "existence", "expansion"],
    "Lattice.VarianceArea": ["existence", "averaged", "uniform", "convex"],
    "Continuum.ScaleDifference": [
        "large", "ge", "decay", "geometric", "converge", "slope", "remove_log", "limit_mixed", "propagate", "constant", "expansion",
    ],
    "Continuum.Cosine": [
        "amount", "swap", "bounded", "finite", "limit", "zero", "cap", "integral", "gaussian", "positive", "le_one", "paid", "integrable_heat",
    ],
    "Continuum.HeatTransfer": [
        "moment_one", "moment_two", "entry", "finite_blur", "transform", "at_zero", "tail_int", "small", "int", "transfer", "upper", "finite_both", "dual",
    ],
    "Continuum.BlurError": ["linear", "quadratic", "low", "split"],
    "Continuum.DampedPair": [
        "error_integral", "pointwise", "damped_int", "weighted_int", "replace", "remaining", "mixed_bound",
    ],
    "Continuum.ScaleSpectrum": [
        "image", "rescale", "left", "right", "bound", "control", "translated", "scaled_control", "match_pair",
    ],
    "Continuum.CosineLaw": ["local_bound", "identity", "mixed", "expansion"],
    "Continuum.Plancherel": ["continuous", "dual", "test", "identify", "square", "product", "translate"],
    "Continuum.SpectralBody": [
        "finite", "square", "integrable", "continuous", "spectral", "formula", "overlap", "total", "deficit_eq",
    ],
    "Continuum.ConvexSpectrum": ["subadditive", "unit", "linear", "shifted", "cancel", "profile"],
    "Continuum.CountKernel": [
        "density_eq", "integral_density", "scale", "total_density", "cut", "by_loss", "difference",
    ],
    "Continuum.NumberVariance": [
        "dual", "identity", "exchange", "formula_normalized", "expansion", "convex", "bounded",
    ],
    "Continuum.LocalProfile": ["positive", "shrink", "global_first", "extend", "transfer"],
    "Continuum.FirstMoment": ["scalar", "flat", "finite", "strict"],
    "Continuum.PositiveLoss": ["multiples", "separation", "coercive"],
    "Lattice.Atoms": [
        "finite", "evaluate", "size", "opened", "convex", "nonempty", "losses", "average_eq", "bounded",
    ],
    "Lattice.Angular": [
        "add", "add_angle", "valid", "angle", "character", "translate", "cross", "autocorrelation", "deficit_formula",
    ],
    "Lattice.Wrapped": ["loss_eq", "measurable", "inverse", "volume_cell", "local_loss"],
    "Lattice.Momentum": ["subadditive", "profile_of_local", "small", "inside", "comparison", "profile"],
    "Lattice.UniformVariance": [
        "growth", "transfer", "averaged", "uniform", "expansion", "projection", "convex", "periodic_lower", "positive",
    ],
    "Thermal.JointPressure": [
        "bond_scale", "row_scale", "energy_scale", "loss", "partition", "gibbs", "pressure_limit", "loss_limit", "support",
    ],
    "Thermal.PairReading": [
        "reads", "bounded", "pinned", "integrable", "expected_row", "expected_signal", "location", "exchange",
    ],
    "Thermal.EnergyProfile": [
        "bond_bound", "finite", "row_error", "signal_error", "compare", "pinned_energy", "pinned_response", "row_continuous", "energy_continuous", "response_continuous",
    ],
    "Thermal.SupportVector": ["row", "gain", "tangent"],
    "Thermal.Clapeyron": [
        "positive", "lower", "chord", "bracket", "lipschitz", "continuous", "derivative", "regular", "zero_gap", "speed",
    ],
    "Thermal.TwinSlopes": [
        "horizontal", "vertical", "supports", "planes", "continuous", "exchange_continuous",
    ],
    "Thermal.TangentCurve": [
        "limit", "common_energy", "bound", "derivative", "continuous", "regular", "flat", "positive",
    ],
    "Thermal.HeatJump": ["temperature_convex", "support", "lower", "change"],
    "Thermal.CoexistenceHeat": ["separated", "centered", "corner", "identity"],
    "Thermal.CylinderLimit": ["embedding", "weak", "value", "local_error", "estimate", "freeze"],
    "Dipolar.UniformCost": [
        "enlarge", "coeff", "grows", "shrinks", "budget_at", "eventually_small", "uniform",
    ],
    "Dipolar.UniformDeletion": ["remove", "stable", "far"],
    "Dipolar.StripeLimit": ["select", "phase", "approx", "local_limit", "transformed", "periodic"],
    "Dipolar.WindowReading": ["energy_continuous", "continuous", "identify", "varies", "limit"],
    "Dipolar.ThermalArc": ["track", "offset", "branch", "varies", "arc"],
    "Dipolar.SmoothCrossing": ["at_point", "crossings"],
    "Dipolar.PhasePath": ["full", "unique", "symmetry", "continuous", "zero"],
    "Dipolar.Coexistence": [
        "choose_laws", "branches", "smooth", "phases", "inject", "continuity", "transition",
    ],
    "Thermal.ObjectMean": [
        "free", "occupied", "probabilities", "split", "erase", "centered", "identity", "derivative", "between", "bound",
    ],
    "Thermal.SpatialDeletion": [
        "inherit_osc", "compare", "delete", "insertion", "stability", "remove", "pinned_valid",
    ],
    "Thermal.Reveal": [
        "constant", "outside", "smaller", "fixed", "bounded", "recenter", "combine", "decay",
    ],
    "Thermal.MatrixMass": [
        "enlarge", "entry", "add", "scale", "transpose", "empty", "multiply", "grow", "rows", "limit", "identity",
    ],
    "Thermal.Feedback": [
        "preserve", "grows", "okay", "more", "longer", "increasing", "above", "converge", "finite", "approximate", "dominates",
    ],
    "Thermal.SpatialCharge": ["positive", "associate", "transfer", "response", "swap", "spatial"],
    "Dipolar.FenceRange": [
        "width", "reach", "cardinal", "nn", "reflect", "section_bound", "finite", "row", "bound",
    ],
    "Dipolar.SpatialSuppression": ["count", "cover", "resolves", "input"],
    "Dipolar.CellMixing": ["resolves", "realize"],
    "Dipolar.SpinProbe": [
        "unchanged", "exact_spin", "bounded", "localize", "oscillation", "mean", "covariance",
    ],
    "Dipolar.SpinDecay": ["mass", "cost_eq", "control", "remove", "compare"],
    "Dipolar.CenteredSquares": [
        "mem", "closed", "grows", "covers", "at_zero", "at_one", "step", "back", "preserve", "transport", "undo", "inject", "keep", "bond_eq", "row_eq", "energy_eq",
    ],
    "Dipolar.SquareLaws": [
        "base_iff", "entry", "action", "score", "score_move", "integral", "area", "mean", "means_move",
    ],
    "Dipolar.ExpandingSquares": ["inside", "limits", "compare", "estimates", "ordered"],
    "Dipolar.PureCrossing": ["enlarge", "ordered", "reference", "transition", "unique", "crossings"],
    "Dipolar.OffsetMass": [
        "nn", "one_row", "row", "pos", "positive", "series", "bound", "single", "cost", "moment", "total",
    ],
    "Dipolar.PeriodMark": [
        "same", "value", "jump", "absent", "move_mem", "local_read", "actual", "vanish",
    ],
    "Dipolar.OffsetPairs": [
        "price", "empty_left", "empty_right", "bound", "series", "limit", "left", "right",
    ],
    "Dipolar.MarkEnergy": [
        "pick", "at_pair", "at_list", "rest_energy", "bulk_single", "bulk_row", "identity",
    ],
    "Dipolar.HeatKernels": [
        "flip_scale", "flip_half", "even_sum", "same", "nonneg", "even", "scaling", "finite", "total", "full", "half", "combine",
    ],
    "Dipolar.MarkEnvelope": [
        "weighted", "finite", "moment", "pos", "total", "series", "bound", "cutoff",
    ],
    "Dipolar.MarkPair": ["sym", "empty", "large", "small", "identity"],
    "Dipolar.PureKernel": ["swap", "constant", "total", "repeat_pair", "mean_pair", "zero", "identity"],
    "Dipolar.CoreFunctional": [
        "local_part", "same", "reference", "per_site", "pairs", "functional", "change",
    ],
    "Dipolar.LabelSlope": [
        "bond", "step_int", "step", "mean", "moved", "fixed", "members", "right", "formula",
    ],
    "Dipolar.SpinCutoff": [
        "closed", "exists_choice", "stencil_large", "neutral", "clean_at", "pure_energy", "tilt",
    ],
    "Dipolar.CellHamiltonian": [
        "on_cell", "pure_density", "reading_pure", "move_kind", "pure_reading", "localized", "affine", "physical",
    ],
    "Dipolar.BinaryEnergy": [
        "supported", "exact_local", "exact_pair", "physical_energy", "at_tie", "physical_flips",
    ],
    "Dipolar.StripCooling": [
        "linear", "poly", "rare", "inverse", "weighted", "small", "first_order", "exponential", "affine", "quadratic", "exterior", "rate", "cost", "toll", "boundary",
    ],
    "Dipolar.ThermalInput": [
        "area_pos", "positive", "base", "local_nn", "slope_one", "unit", "scale", "rate_eq", "cheap",
    ],
    "Dipolar.SpinRates": [
        "tends", "exponential", "rare", "nn", "small", "room", "rates", "slack", "bare",
    ],
    "Dipolar.GridMotion": [
        "mem", "inverse", "count", "back", "subset", "sym", "transport", "escape", "body", "part_image", "budget",
    ],
    "Dipolar.SquareMotion": [
        "apply", "plus", "twice", "inv", "undo", "recover", "restore", "graph", "cell", "exits_eq", "boundary", "sign", "cost", "edit", "energy",
    ],
    "Dipolar.SpinMotion": [
        "overlap", "regular_move", "regular_iff", "legal", "reverse_move", "inverse_move", "entry", "maps_to", "image", "weight", "integral", "partition", "logs",
    ],
    "Dipolar.LabelMotion": [
        "axes_point", "state_act", "mirror", "permute", "orbit_image", "symmetric", "generate", "from_rep", "map_slide", "carry", "fixed", "period", "opposite_move",
    ],
    "Dipolar.CellExpectation": ["collapse", "zero", "transport", "norm", "expectation"],
    "Dipolar.LabelPressure": ["periodic", "same"],
    "Dipolar.SpinReading": ["basis", "local_test", "total_read", "mean", "point", "average"],
    "Dipolar.ThermalSymmetry": ["reverse", "flip", "covers", "neutral"],
    "Dipolar.SpinCorner": ["estimates", "states", "distinct", "corner", "laws", "crossings"],
    "Dipolar.GridPotential": [
        "coord", "swap", "reverse", "self", "advance", "vertical", "horizontal", "axial", "difference",
    ],
    "Dipolar.GridPath": [
        "Link.left", "Link.right", "Link.join", "Link.back", "Link.widen", "Link.spread", "Link.const", "Link.cross", "path_iff", "connected_iff", "Link.horizontal", "Link.vertical", "everywhere",
    ],
    "Dipolar.FaceLabel": ["circulation", "on_support", "off_support", "test", "unique"],
    "Dipolar.GridOutside": [
        "high", "free", "follow", "row", "column", "unique", "exists_out", "inside", "mem", "outside", "contains", "area", "leaves", "raised",
    ],
    "Dipolar.HullNesting": [
        "apart.symm", "apart.disjoint", "apart.sub", "entrance", "stay", "within", "attached", "joined", "bank_part", "pass", "either", "separate", "asymmetric", "nested", "alternative",
    ],
    "Dipolar.GridParts": [
        "cell", "start", "subset", "same", "collect", "canonical", "recover", "component", "covered", "unique", "separated", "parts_sum", "top", "parent", "shelter", "isolated",
    ],
    "Dipolar.GridHoles": [
        "near", "covered", "size", "inner", "member", "across", "side", "touches", "project", "room_size", "total_area", "fence_edge", "cost", "shell", "total_perimeter",
    ],
    "Dipolar.SupportWalk": ["first", "height", "insert_step", "grow", "code"],
    "Dipolar.SupportCount": ["offsets", "price", "admits", "count"],
    "Dipolar.GridExterior": [
        "top", "exposed", "away", "along", "fill_bank", "step", "constant", "complement",
    ],
    "Dipolar.CellLabels": [
        "realize", "identify", "align", "bank_ok", "direction", "exterior", "extend", "fixed", "isolate_legal", "isolate_support",
    ],
    "Dipolar.SingleBody": [
        "exact_support", "contained", "full", "restrict", "on_body", "off_body", "along", "compatible", "retained", "take", "label_out", "alone",
    ],
    "Dipolar.Enclosed": [
        "under", "is_top", "maximal", "only", "room_exact", "cut_part", "reduced", "assignment", "bank_room", "hole", "collar",
    ],
    "Dipolar.GridAssembly": [
        "same", "agree", "empty", "beside", "lawful", "back", "defects", "grows", "origin", "smaller", "outer", "shells", "domains",
    ],
    "Dipolar.OuterTile": [
        "mark", "shell", "live", "joins", "inside", "active", "top", "location", "status", "identify", "restricted", "gaps", "local_gas",
    ],
    "Dipolar.TileMap": [
        "model", "law", "bad_set", "shells", "bounds", "recovers", "determines", "injection", "output", "onto",
    ],
    "Dipolar.ShapeRecord": [
        "length", "same", "same_on", "frozen", "count", "fillings", "square", "layout",
    ],
    "Dipolar.HoleCut": [
        "erase", "remain", "piece", "transfer", "unchanged", "earlier", "stays", "shape", "lost",
    ],
    "Dipolar.BareShape": ["split", "exists_tile", "unique", "account"],
    "Dipolar.PeelRecord": [
        "fiber", "retains", "pair", "advance", "integrate", "plan", "labels", "start", "projection",
    ],
    "Dipolar.CellScore": [
        "right", "sym", "add_field", "field_eq", "pure_zero", "row_agrees", "congr", "part", "reference", "remove",
    ],
    "Dipolar.CellChannels": ["short", "main", "rest", "exterior", "cell", "energy"],
    "Dipolar.CellGas": ["symmetric", "diagonal", "nearby", "legal", "pair", "shell", "fades", "bound"],
    "Dipolar.CellTable": ["inject", "entry", "empty", "live", "zero", "onto", "one"],
    "Dipolar.CellPartition": ["collapse", "pairs", "diagonal", "energy", "exact"],
    "Dipolar.TileComparison": ["bigger", "same", "previous", "image", "trim"],
    "Dipolar.CellPeel": ["fits", "after", "price", "surgery"],
    "Dipolar.CellShift": [
        "affine", "bounded", "difference", "near", "interaction", "cost_bound", "tilt",
    ],
    "Dipolar.BareCharge": [
        "covers", "boundary", "all_regular", "offset_eq", "volume", "collar", "shift", "charge",
    ],
    "Dipolar.CellTest": ["base", "layer", "tests", "stable", "pressure"],
    "Dipolar.FullCells": ["contains", "square", "covers", "all", "finite", "corner"],
    "Dipolar.SpinWindow": [
        "inside", "center", "large", "increase", "connected", "separates", "eventually", "read_lift", "overlaps", "legal_lift", "recover",
    ],
    "Dipolar.SpinTable": [
        "unpack", "pack", "binary", "output", "exterior", "plane_mem", "roundtrip", "change", "affected_self", "edit", "flips",
    ],
    "Dipolar.WindowCost": ["reads_iff", "large_bad", "exact_core", "size", "field", "charge", "bare"],
    "Thermal.RemoteRows": ["zero", "change", "restrict", "ray", "freeze", "cut"],
    "Thermal.DistributedTest": ["represent", "formula", "small", "along", "response"],
    "Thermal.PairBudget": ["collect", "bound", "exterior", "price", "dilute"],
    "Thermal.SoftChannel": ["inside", "triangle", "both", "bounded", "residual", "linear"],
    "Dipolar.BoundaryBudget": [
        "fromFirst", "together", "summable", "positive", "finite_sum", "row", "column", "term", "pos", "dominates", "squared", "absolute", "budget", "mono", "cap", "add",
    ],
    "Dipolar.TwoMoments": ["total", "positive", "cover", "dilute", "linear", "estimate", "source"],
    "Dipolar.StaticField": [
        "zero", "absent", "shrink", "restrict", "scale", "ray", "strength", "cover", "decompose",
    ],
    "Dipolar.MarkInteraction": [
        "shorter", "channels", "pay", "activate", "append", "freeze", "insert_all", "transfer", "dilute",
    ],
    "Dipolar.HoleField": ["mean", "field", "source"],
    "Thermal.ShapeSum": ["geo", "site", "price", "weighted"],
    "Thermal.FillingCode": [
        "poly", "body", "fence", "nn", "length_bound", "cancellation", "code", "nonnegative", "weighted", "word", "cost", "charge", "layer",
    ],
    "Dipolar.ShapePrice": ["row", "frequency", "code"],
    "Dipolar.MarkPressure": ["positive", "dilute", "row", "charge", "nn", "site", "fit", "field"],
    "Dipolar.RestrictedPressure": ["fit", "field", "site", "bulk"],
    "Thermal.ConditionalCut": ["split", "join", "conditional", "probability", "bound"],
    "Thermal.WholeHull": ["empty", "full", "average", "read", "localize"],
    "Dipolar.LocalErasure": ["append", "suppress"],
    "Thermal.Cavity": ["positive", "recover", "upper", "compare", "integrate"],
    "Dipolar.ErasureCost": ["add", "margin", "estimate"],
    "Dipolar.HoleSwap": ["perturb", "change", "upper", "lower"],
    "Dipolar.EraseContour": ["suppression"],
    "Dipolar.AreaStep": ["bounds", "pressure"],
    "Thermal.Catalogue": [
        "nn", "positive", "all", "norm", "excluded", "total_prob", "missing", "partition",
    ],
    "Thermal.RestrictedHull": ["visible", "bound", "localize"],
    "Dipolar.FrozenShape": ["source_ok", "conditional", "closed", "next"],
    "Dipolar.LayerCost": ["first", "last", "base", "le", "one", "scan", "compare"],
    "Thermal.ObjectTilt": ["tangent", "lower", "inclusion"],
    "Dipolar.BulkLimit": ["side", "length", "boundary", "vanishing", "compare", "unique", "nonneg"],
    "Dipolar.AreaCosts": ["zero", "layer", "tilt"],
    "Thermal.SecantRoot": ["mem", "center", "root", "positive", "fits", "telescope", "later", "walk"],
    "Thermal.StripPair": ["next"],
    "Dipolar.StripStep": ["zero", "fit", "extend", "tracks", "increment", "slope", "advance"],
    "Dipolar.TunedStrip": ["base", "construct", "bound", "inside", "vacancy", "live"],
    "Dipolar.FinalPressure": ["compare", "cluster", "common", "pressure"],
    "Thermal.TableLaw": ["positive", "unit", "mean", "balance", "pin", "infinite"],
    "Dipolar.TunedGibbs": ["gibbs", "kink"],
    "Thermal.Observation": [
        "mem", "refl", "swap", "trans", "same", "less", "union", "positive", "restricted", "exchange", "reduction", "empty",
    ],
    "Thermal.JoinedCode": ["local_mass", "compatible", "normalized"],
    "Thermal.BlockCode": ["budget", "multiple", "encode", "submodular"],
    "Thermal.Allocation": ["greedy", "entropy", "pressure"],
    "Thermal.LocalPressure": ["comparison", "above", "bulk"],
    "Dipolar.RegionShift": [
        "mem", "card", "sum", "sides", "boundary", "singleton", "difference", "small", "travel",
    ],
    "Dipolar.EntropySurface": ["combined", "bounded", "test", "bulk"],
    "Thermal.Hulls": [
        "Model.reduce", "Model.grow", "Model.separate", "Model.unique", "Model.remove", "Model.missing", "Model.put", "Model.vacant", "Model.none", "Model.occupied",
    ],
    "Thermal.HullGas": [
        "affine", "addition", "mem", "empty", "positive", "live", "unit", "nonneg", "raw", "physical",
    ],
    "Thermal.FreezeHull": ["exchange", "point", "weight", "conditional", "observation"],
    "Thermal.Occupancy": [
        "allowed", "empty", "partition", "centered", "ratio", "rescale", "deletion", "weighted", "off",
    ],
    "Thermal.HullResponse": ["identity", "derivative", "between", "distribute", "bound"],
    "Thermal.HullBounds": ["one", "small", "delete", "vary"],
    "Thermal.Influence": ["insertion", "site", "stability", "remove", "susceptibility"],
    "Thermal.HullTests": [
        "signed", "unit", "support", "point", "value", "expected", "deletion", "difference",
    ],
    "Thermal.HullRows": ["combination", "row", "rows"],
    "Thermal.HullTilt": ["along", "at_zero", "log_eq", "small", "curvature", "partition", "gain"],
    "Dipolar.CollarMean": ["short", "average", "pair", "cell"],
    "Thermal.PressureRemoval": ["log_price", "occupied", "site", "erase", "compare"],
    "Thermal.HullCut": [
        "outside", "available", "separated", "parts", "exterior", "inside", "subset", "interior", "empty_edge", "insert", "unpack", "reads", "agree", "detects",
    ],
    "Thermal.HullScore": ["anchor_mem", "pair", "single", "half", "sum", "allocated", "cut", "error"],
    "Thermal.CutWeights": ["allowed", "reindex", "point", "conditional", "probability", "log_prob"],
    "Thermal.SharedCode": [
        "norm", "pos", "nn", "nonneg", "budget", "product", "live_data", "cost", "upper",
    ],
    "Thermal.CutEntropy": ["nothing", "full", "observed", "point", "exact"],
    "Thermal.CutAverage": [
        "constant", "linear", "mono", "allocated", "one_exterior", "identity", "add", "sub", "half",
    ],
    "Thermal.PressureAllocation": ["inside", "outside", "simultaneous"],
    "Thermal.CrossingPrice": ["charge", "expected", "cost"],
    "Dipolar.CutSites": [
        "near", "length", "count", "leave", "exposed", "boundary", "hits_all", "blocked",
    ],
    "Dipolar.HullSurface": ["mass", "formula", "pointwise", "estimate", "simultaneous"],
    "Thermal.DomainField": ["total_eq", "score_eq", "partition", "gain"],
    "Dipolar.HullSource": ["positive", "means", "estimate", "source"],
    "Dipolar.ContourPressure": ["empty", "nonneg", "site", "fit", "bulk"],
    "Dipolar.LocalTaylor": ["factorization", "cost", "error"],
    "Dipolar.LatticeDecay": [
        "formula", "one", "positive", "eventually_large", "long", "change_bound", "small", "exact", "third", "increment",
    ],
    "Dipolar.DifferenceDegree": [
        "const", "shift", "add", "promote", "raise", "mul", "scale", "sq", "radius", "normalized", "taylor",
    ],
    "Dipolar.FiniteFilter": [
        "split", "decomposition", "degree_sum", "difference", "lower", "cancel", "sub", "shift",
    ],
    "Dipolar.MaskDecay": [
        "iterated", "series_sum", "weighted", "cubic", "translate", "shift_series", "effective_sum", "sub_series", "shifted_increment", "gradient",
    ],
    "Dipolar.FilteredPairs": ["raw", "shifted", "delta", "product", "box", "mean_bound", "step_bound"],
    "Dipolar.FilterSwap": ["weighted", "rest_sum", "swap", "box_sum", "identity"],
    "Dipolar.PeriodPath": [
        "opposite", "length", "add", "descend", "exists_path", "count", "terms", "slide", "expansion", "exact", "short", "local_core", "estimate",
    ],
    "Dipolar.DefectChannels": ["first", "second", "mass_bound", "jumps_bound", "residual_bound"],
    "Dipolar.DefectCore": [
        "member", "read", "affine", "expand", "weight_bound", "outside_bound", "summable_weight", "collect",
    ],
    "Dipolar.TailSplit": ["positive", "summable", "estimate", "converges", "identity", "tail", "small"],
    "Dipolar.NeutralStencil": [
        "anti", "repeats", "batch", "common", "periodic", "translates", "neutral", "plain", "all",
    ],
    "Dipolar.LocalizedEnergy": ["covered", "localization"],
    "Dipolar.HalfMoment": ["nonneg", "le", "compare", "raw", "shift", "main", "total"],
    "Dipolar.EdgeBoundary": ["compose", "step", "reduce", "count", "root", "dual"],
    "Dipolar.SurfaceLeak": ["converges", "dual", "square"],
    "Dipolar.CutRemainder": ["distance", "one_pair", "all_pairs", "positive", "series", "bounded"],
    "Dipolar.SurfaceSplit": ["removed", "small", "first", "pos", "mass", "square", "uniform"],
    "Thermal.SourceTilt": [
        "fraction", "partition", "numerator", "derivative", "response", "taylor", "upper", "lower",
    ],
    "Thermal.SourceCost": ["symmetric", "linear", "combine", "quadratic", "entry", "bound", "change"],
    "Dipolar.OuterPressure": ["norm", "root", "comparison"],
    "Thermal.BalanceTest": ["ratio", "estimate", "cost"],
    "Thermal.BalanceGap": ["conditional", "continuous_test", "block", "limit"],
    "Thermal.ExchangeTest": [
        "size", "cont", "sum_row", "bounded", "upper", "changed", "same", "far", "finite", "osc",
    ],
    "Thermal.ExchangeNoise": ["positive", "row_pos", "bound", "card", "weight", "aligned", "frequency"],
    "Thermal.ExchangeStrict": [
        "positive", "gain", "expected", "support", "tangent", "penalty_nonneg", "slope_pos", "quadratic", "increase", "strict", "unique",
    ],
    "Thermal.PressureInterval": [
        "tangent", "convex", "bound", "ordered", "lower", "upper", "exact_range", "disjoint",
    ],
    "Thermal.InverseResponse": [
        "single", "belongs", "at_response", "order", "monotone", "continuous", "fiber", "corner",
    ],
    "Thermal.BlockSignal": [
        "log_weight", "comparison", "bound", "cont", "normalized", "price_limit", "volume_limit", "vanishing",
    ],
    "Thermal.SignalTails": ["above", "below", "continuous_distance", "deviation", "small", "limit"],
    "Thermal.SignalVariance": [
        "response_bound", "range", "scalar", "integrate", "finite", "eventual", "lower_bound", "attain",
    ],
    "Thermal.VarianceCriterion": ["formula", "uniform", "sharp", "size", "criterion", "corner"],
    "Thermal.BlockAverage": [
        "positive", "cont", "at_zero", "square", "sum", "nonneg", "identity", "split",
    ],
    "Thermal.CellFluctuation": ["short", "compare", "total", "start", "fluctuation"],
    "Thermal.ScaleLoss": ["grow", "telescope", "summable", "bound", "test"],
    "Dipolar.ThermalScale": ["unique", "stationary", "location", "growing", "budget", "jump_bound"],
    "Thermal.TiltedBudget": [
        "continuous_signal", "continuous_field", "continuous_score", "row", "tilted", "pay", "gibbs",
    ],
    "Thermal.TiltedDensity": [
        "signal_mean", "field_mean", "number_mean", "score_mean", "boundary_limit", "estimate",
    ],
    "Thermal.CellAverage": [
        "coordinate", "reduce", "bijective", "shift", "signal_move", "signal_turn", "turn_mean", "mean",
    ],
    "Thermal.LocalSignal": [
        "local_read", "cont", "two", "mean", "good", "point", "expected", "selection",
    ],
    "Thermal.TwoSignals": [
        "positive", "lower", "upper", "distinct", "favored", "price", "bound", "exponential",
    ],
    "Thermal.StationaryResponse": [
        "exists_at", "fixed_of_invariant", "balance", "limit", "cont", "closed", "bracket",
    ],
    "Thermal.ResponseInterval": ["mean", "convex", "fill", "intermediate"],
    "Thermal.ResponseLayer": ["positive", "signals", "sides", "location", "attain", "half"],
    "Thermal.LayerOrder": [
        "center", "reserve", "density", "value_bound", "narrow", "rare", "proportion", "half",
    ],
    "Thermal.SignalField": ["mean", "bound", "level_bound", "fit", "square", "neighbor"],
    "Thermal.SignalCovariance": ["origin", "step", "closer", "telescope", "centered"],
    "Dipolar.ThermalResponse": ["price", "exists_midpoint", "interval", "profile", "selection"],
    "Thermal.Polarization": ["pair", "converges", "internal", "change"],
    "Thermal.Patterns": [
        "reference", "translates", "closed", "repeats", "opposite", "period_pos", "common",
    ],
    "Thermal.PeriodCode": ["unique", "bijective", "detection", "count", "factor", "generating"],
    "Thermal.CodedPressure": ["exact_cost", "lower", "comparison", "expectation", "exponential"],
    "Thermal.ExchangeError": ["two", "gain_lower", "score", "score_difference"],
    "Thermal.WindowTest": [
        "transfer", "local_eq", "continuous", "continuous_number", "equal", "bound", "contains",
    ],
    "Thermal.DefectBound": ["fill", "pay", "conditional", "gibbs"],
    "Thermal.BulkDensity": [
        "vol", "outer_size", "inner_size", "cover", "fraction", "limit", "bulk", "density",
    ],
    "Thermal.PeriodicDefects": [
        "measurable", "expectation", "uniform", "estimate", "sharp_rate", "stable",
    ],
    "Thermal.TranslationAverage": [
        "add", "cont", "closed", "preserving", "formula", "persists", "asymptotic",
    ],
    "Thermal.InvariantLaw": ["commute", "field", "balance", "next", "finite", "existence", "physical"],
    "Dipolar.GibbsEnergy": ["sign", "kernel", "reflection", "transport", "one_row", "difference"],
    "Dipolar.GibbsStripes": ["remainder", "axial", "canonical", "unique", "translate", "shape"],
    "Dipolar.GibbsStability": [
        "onto", "centers", "transfer", "side", "widths", "patterns", "crossing_cost",
    ],
    "Dipolar.ThermalWindows": ["shifted", "at_crossing"],
    "Dipolar.PhysicalLaw": [
        "continuous", "invariant", "inverse", "probability", "nonempty", "common", "cost", "bound",
    ],
    "Dipolar.ThermalSquares": ["area", "all_sizes", "exponential"],
    "Dipolar.TiltedHeat": ["weight", "point", "heat", "square_gap", "bound", "reserve", "lower"],
    "Dipolar.SupportMargin": ["point", "contraction", "small", "below", "crossing", "reserve", "enough"],
    "Dipolar.SymmetricTest": [
        "corners", "nonneg", "individual", "cont", "continuous_fee", "mean", "fee_mean", "upper",
    ],
    "Dipolar.SupportCurve": [
        "stable", "reference", "positive", "support", "affine", "left", "right", "pair", "cost_pos", "vanishing", "trial", "exchange", "energy_width", "frequency",
    ],
    "Dipolar.StationaryMix": [
        "probability", "finite", "invariant", "integral", "energy_value", "frequency",
    ],
    "Dipolar.ExactWindows": [
        "upper", "weights", "interpolation", "segment", "saturation", "zero", "locate", "all",
    ],
    "Dipolar.DiagonalTest": [
        "price", "geometry", "along_col", "along_row", "diagonal", "axis", "match_square",
    ],
    "Dipolar.DiagonalPrice": [
        "cont", "slope_mean", "change",
    ],
    "Dipolar.SeamPrice": [
        "positive", "prohibits", "divisible", "unique", "individual", "mean", "covers", "competitor", "strict",
    ],
    "Dipolar.SharpWindow": [
        "small", "gap", "sharp_side", "patterns", "stationary", "admissible", "necessary", "finite_changes",
    ],
    "Dipolar.WallSwitch": [
        "two_steps", "displacement", "controls", "local_bound", "step", "separated", "piece_iff", "read", "keep",
    ],
    "Dipolar.SwitchMean": [
        "measurable_event", "shift_mean", "uniform", "average", "bounded", "measurable_z", "recurrence", "reference_int", "z_int", "cost_bound",
    ],
    "Dipolar.SwitchKernel": [
        "integrable", "integral_rate", "positive", "formula", "geometric", "pointwise", "physical", "line",
    ],
    "Dipolar.RunTopology": [
        "piece", "event", "levels", "read", "extend", "walls", "continuous_value", "continuous_price",
    ],
    "Dipolar.RunContinuation": ["step", "future", "forward", "both"],
    "Dipolar.BoardLoss": [
        "clopen", "cont_fine", "cont", "fine_nn", "fine_zero", "positive", "nonnegative", "zero", "fine_mean", "estimate", "move", "balance", "bound", "tests", "rigid",
    ],
    "Dipolar.Peierls": ["rectangular", "checkerboards", "stripes", "all"],
    "Dipolar.PatchBoundary": [
        "agrees", "equals", "reverse", "neglect", "missing_neg", "displacement", "estimate",
    ],
    "Dipolar.DensityConverse": [
        "ratio", "interior", "retains", "compare", "mean", "averaged", "converse",
    ],
    "Dipolar.Accumulation": [
        "neutral", "local_bound", "slope_mean", "beats", "failure", "no_bound", "exact_criterion",
    ],
    "Dipolar.WindowGlue": [
        "distinguish", "good", "next_window", "propagate", "cover", "probability", "quadratic",
    ],
    "Dipolar.LocalStability": [
        "translated", "from_changes", "penalty_all", "uniform_sizes", "threshold_obstruction", "exact_criterion",
    ],
    "Dipolar.LocalTriangle": [
        "test_nn", "axial_mono", "axial_one", "cost_nn", "test_mean", "planar_mean", "change_mean", "axial_mean", "mean",
    ],
    "Dipolar.NodePenalty": ["window", "large", "small", "all", "formula"],
    "Dipolar.LocalLoss": [
        "nn", "zero", "formula", "integral_rest", "decomposition", "response", "charge", "estimate", "contact", "vanish", "sharp",
    ],
    "Dipolar.AdjacentPeriod": ["first", "rigid", "wrap_eq", "read", "detect", "from_period", "periodic"],
    "Dipolar.FirstLoss": [
        "nn", "estimate", "equation", "balanced", "four", "triangle", "planar_zero", "local_zero", "include_test",
    ],
    "Dipolar.BlockTest": ["closed", "rescale", "combine", "finite_cover", "bound", "penalty"],
    "Dipolar.StripeDefects": ["rigid", "witness", "crossing"],
    "Dipolar.FiniteChange": ["agrees", "bonds", "bound", "envelope", "converges", "limit"],
    "Dipolar.CellChange": [
        "same", "fixed_background", "translated", "insert_loss", "reindex_bonds", "formula", "count",
    ],
    "Dipolar.PeriodizeChange": [
        "aligned", "contains", "fits", "copies", "limit", "finite", "detect", "background", "lower", "transfer",
    ],
    "Dipolar.StripePeierls": [
        "periodic", "apply_test", "crossing", "affine", "interpolate", "widths", "meet", "interior", "strict_band",
    ],
    "Dipolar.FirstPeierls": [
        "plaquette", "alternating", "exclude", "width_one", "interior", "first_band", "endpoint_bounds", "patterns", "uniform",
    ],
    "Dipolar.TriangleDistance": [
        "bound", "complement", "initial", "shifted", "sum", "absolute",
        "series",
    ],
    "Dipolar.OrbitMixtures": [
        "self", "move", "contains", "disjoint", "count", "uniform",
        "decompose", "shifted", "invariant", "support", "equivalence",
    ],
    "Dipolar.PatternTable": [
        "interval", "max_width", "finite", "closed", "ordinary", "staggered",
        "translates", "explicit",
    ],
    "Dipolar.GroundStates": ["staircase", "rows", "accumulation", "neel", "laws", "theorem_one"],
    "Dipolar.RunPerturbation": [
        "probability", "translate", "invariant", "flat", "average", "change",
        "magnetic", "correlation",
    ],
    "Dipolar.OddHarmonic": [
        "phase", "moved", "reverse", "cancellation", "evaluation", "pair_shift",
        "longitudinal", "transverse",
    ],
    "Dipolar.TrialEnergy": ["step", "injective", "price_sum", "support", "axial", "cross", "trial"],
    "Dipolar.FieldTail": ["rate", "off", "residual", "odd", "leading", "term", "bound", "asymptotic"],
    "Dipolar.CriticalField": [
        "attained", "checker", "stripe_inf", "stripes", "first", "second",
        "regular", "closed", "below", "bounds", "theorem_two",
    ],
    "Dipolar.FieldMoment": [
        "moment", "total", "budget", "tangent", "reciprocal", "denominator",
        "quotient", "pointwise", "uniform",
    ],
    "Dipolar.FieldTests": ["positive", "Strong.weak", "Strong.test"],
    "Dipolar.StrongNode": ["near_ok", "high_ok", "verified"],
    "Dipolar.FieldAmplitude": ["positive", "small", "telescope", "off_axis", "triangle", "window"],
    "Dipolar.FieldShift": [
        "square", "cap", "multiple", "difference", "signed_difference", "half",
        "radial_difference", "transport",
    ],
    "Dipolar.FieldAssembly": [
        "retain", "radial_bound", "two", "one", "near", "ordered",
        "stable", "cost",
    ],
    "Dipolar.FieldWidth": ["near", "high", "broad"],
    "Dipolar.FieldClassification": ["strong", "cost", "penalizes", "endpoint", "band", "closed", "all"],
    "Dipolar.PeriodicEnergy": [
        "summable_cost", "density_sum", "formula", "support", "invariant_support", "exact_bound",
    ],
    "Dipolar.ImageSum": ["congruent", "recover", "reconstruct", "split", "series"],
    "Dipolar.TorusHamiltonian": ["distinct", "links", "identify", "shift_constant"],
    "Dipolar.StripePeriod": [
        "turn", "bits", "explicit", "reach", "valid", "minimal",
        "necessary", "compatible",
    ],
    "Dipolar.StripeCell": [
        "local_sum", "evaluation", "stripe_energy", "compatibility", "preserved", "sharp",
    ],
    "Dipolar.StripeCounting": ["orient", "phase", "distinct", "count", "disjoint", "consecutive"],
    "Dipolar.PeriodicLimit": ["formula", "finite", "attained", "lower", "upper", "limit"],
    "Dipolar.FirstUpper": ["term_tail", "first_kernel", "slope_bound", "second_regime"],
    "Dipolar.CompatibleSquare": ["fits", "members", "choose", "one_or_two", "width_test"],
    "Dipolar.FermiGiuliani": ["translates", "size", "energy", "families", "list", "conjecture_1_1"],
    "Dipolar.RadialCurve": ["small", "upper", "estimate", "initial", "side_initial"],
    "Dipolar.BillCurve": ["near", "side", "evaluation", "bound"],
    "Dipolar.ProfileMesh": ["regular", "uniform"],
    "Dipolar.OffsetDerivative": ["regular", "origin", "continuous_bound"],
    "Dipolar.OffsetTaylor": ["slope", "curve", "remainder"],
    "Dipolar.OffsetSum": ["increment", "telescope", "variation", "centered", "contribution"],
    "Dipolar.OffsetMix": ["pointwise", "average", "budget", "transfer"],
    "Dipolar.PriceControl": ["short", "near", "transverse", "side", "long"],
    "Dipolar.PriceTransfer": ["short_size", "long_size", "perturb", "room", "paired"],
    "Dipolar.JumpPair": ["short_sum", "long_sum", "opposite", "longer", "shorter", "legal_positions"],
    "Dipolar.PhysicalNode": [
        "actual", "drift", "recovery", "control", "identity", "estimate", "center_price",
        "side_price", "high_price", "margin",
    ],
    "Dipolar.ReferenceReduction": ["anchor", "interior", "face", "vertex", "reduction"],
    "Dipolar.SeriesTail": ["shrink", "majorize", "tail", "horizontal", "vertical", "diagonal"],
    "Dipolar.MixedTaylor": ["expansion", "ordinary", "cross", "mixed", "joint"],
    "Dipolar.TaylorPrice": ["product", "error"],
    "Dipolar.TaylorMesh": ["bound", "margin", "reference"],
    "Dipolar.ReferenceSeries": ["accumulate", "horner", "evaluate"],
    "Dipolar.ReferenceUnits": [
        "base", "reflected", "left", "right", "clear", "coefficient", "projection",
    ],
    "Dipolar.ReferenceMoments": ["weights", "upper", "lower", "power", "evaluated"],
    "Dipolar.ReferenceRadial": ["moment_sum", "decomposition", "radial_sum"],
    "Dipolar.ReferenceCharge": ["triangle_term", "side_term", "first_scale", "side_scale", "charge"],
    "Dipolar.ReferenceSigns": [
        "vertex", "face_left", "face_right", "interior_left", "interior_right", "all",
    ],
    "Dipolar.ReferencePolynomial": ["formula", "positive"],
    "Dipolar.ClosedReference": ["extend", "interior", "certified", "wide"],
    "Dipolar.ZeroField": ["corners", "crossing", "stripes", "selected", "ground_states"],
    "Dipolar.LateWeights": [
        "data22", "data23", "data24", "data25", "data26", "data27", "data28", "data29", "data30", "data31",
    ],
    "Dipolar.LateLower": [
        "width22", "width23", "width24", "width25", "width26", "width27", "margin22",
        "margin23", "margin24", "margin25", "margin26", "margin27",
    ],
    "Dipolar.LateUpper": [
        "width28", "width29", "width30", "width31", "margin28", "margin29", "margin30",
        "margin31",
    ],
    "Dipolar.LateBands": ["finite", "crossing", "through", "unbounded"],
    "Dipolar.OddMesh": ["series", "centered", "variance", "half_sum"],
    "Dipolar.MeshError": ["cell", "deviation", "refine_error", "comparison"],
    "Dipolar.TaylorControl": ["tangent", "quadratic", "control"],
    "Dipolar.Frequency": ["lipschitz", "curvature", "slope", "cancellation", "directional"],
    "Dipolar.FrequencyScale": ["mismatch", "rescaled", "drift"],
    "Dipolar.WindowProfile": ["Inside.limit", "residue_bound", "small"],
    "Dipolar.JumpCurve": ["Bound.mul", "oscillation", "motion"],
    "Dipolar.ProfileCurve": ["gradient", "jetA", "jetB"],
    "Dipolar.Majorants": [
        "F1_low", "F1_high", "F2_low", "F2_high", "B1_low", "B1_high", "B2_low", "B2_high", "weighted_length", "cost_error", "side_error", "long_cost", "near_cost", "side_cost", "shift_size", "shift_change", "shift_curve", "side_size", "side_change", "small_B",
    ],
    "Dipolar.MixedOrder": ["ordered", "increment", "first", "both"],
    "Dipolar.TriangleCap": ["three", "price_eight", "cap", "directional"],
    "Dipolar.NodeComparison": ["zeros", "positive", "clip", "canonical"],
    "Dipolar.NodeWindow": ["radius", "ordered", "corner", "reduce"],
    "Dipolar.RatioCheck": ["Holds.inv", "Holds.eval", "Holds.le"],
    "Dipolar.WideScale": ["error", "gap", "enclosure"],
    "Dipolar.ScaledMoment": ["single", "transform", "value"],
    "Dipolar.WideProfile": ["short_eval", "long_eval"],
    "Dipolar.ProfileBounds": ["short", "long", "size"],
    "Dipolar.WidePowers": ["long_jump", "short_jump", "mono"],
    "Dipolar.WideIntegrals": ["below", "above", "squeeze"],
    "Dipolar.WideEnclosure": ["short_estimate", "long_estimate", "satellite"],
    "Dipolar.WideControl": ["short_error", "long_error"],
    "Dipolar.WiderWeights": [
        "data10", "data11", "data12", "data13", "data14", "data15", "data16", "data17", "data18", "data19", "data20", "data21",
    ],
    "Dipolar.NodeLocation": ["sine", "cosine", "locate"],
    "Dipolar.ClippedRows": ["price", "combine", "sound"],
    "Dipolar.NodeChart": ["near_ok", "side_ok", "high_ok", "verified"],
    "Dipolar.WiderChecks": [
        "width10", "width11", "width12", "width13", "width14", "width15", "width16",
        "width17", "width18", "width19", "width20", "width21", "between", "margin10",
        "margin11", "margin12", "margin13", "margin14", "margin15", "margin16", "margin17",
        "margin18", "margin19", "margin20", "margin21",
    ],
    "Dipolar.WiderBands": ["crossing", "ties", "through", "unbounded"],
    "Dipolar.Radix": ["mask_bits", "compare", "sound"],
    "Dipolar.Monomials": ["convert_read", "convert_value", "compare"],
    "Dipolar.Packed": [
        "Gives.add", "Gives.mul", "Gives.pow", "Gives.nonneg", "read_pos", "Gives.trim", "Gives.lower", "Bounds.nonneg",
    ],
    "Dipolar.RadixPart": ["correct"],
    "Dipolar.Homogeneous": ["recurrence", "At.diff", "At.node"],
    "Dipolar.Reciprocal": ["polynomial", "formula", "bound"],
    "Dipolar.RationalMoments": ["shifted", "tilted", "line", "rest"],
    "Dipolar.EdgeIntervals": [
        "identity", "crude", "integrated", "remainder", "enclosure", "axial", "checked",
    ],
    "Dipolar.FiniteWeights": ["data3", "data4", "data5", "data6", "data7", "data8", "data9"],
    "Dipolar.CornerRows": ["triangle", "combine", "complete"],
    "Dipolar.CornerCore": ["identity", "near", "far", "pay", "corner", "stable", "tests"],
    "Dipolar.CornerCode": ["fixed_code", "sound"],
    "Dipolar.CornerChart": ["interior", "change_angles", "strip"],
    "Dipolar.FourierCover": ["certified", "assemble"],
    "Dipolar.FiniteCorners": [
        "square3", "square4", "square5", "square6", "square7", "square8", "square9", "check3", "check4", "check5", "check6", "check7", "check8", "check9",
    ],
    "Dipolar.FiniteBands": ["nine", "endpoint", "band", "through", "crossing_pattern", "ties", "ninth"],
    "Dipolar.WeightTails": ["components", "reflect", "low", "high", "average"],
    "Dipolar.TailMoments": ["sum₁", "sum₃", "sum₅", "sum₇", "lowerQ", "lowerR", "lowerT"],
    "Dipolar.TailCertificate": ["cubic", "joint", "combined"],
    "Dipolar.OddTail": ["powers", "hyperbolic", "expansion", "truncation", "rapid", "small_ratio"],
    "Dipolar.LogMoment": ["bounded", "fiber", "gamma", "value"],
    "Dipolar.Midpoint": ["error", "gap", "enclosure"],
    "Dipolar.ShiftedGamma": ["shift", "value", "first", "third", "fifth", "seventh", "enclosure"],
    "Dipolar.FourthTail": ["quarticBound"],
    "Dipolar.AllTails": ["estimate", "central_test", "nonnegative", "dominates"],
    "Dipolar.CornerReduction": ["lift", "field_test", "cost", "band", "reduce"],
    "Dipolar.QuarterEdge": ["quarter", "estimate", "compare", "constant", "edge"],
    "Dipolar.Quadrature": ["crude", "lower", "upper", "remainder"],
    "Dipolar.SecondEnclosures": [
        "oneBound", "twoBound", "threeBound", "thirdBound", "fourBound", "fourthBound", "radialBound", "gainBound",
    ],
    "Dipolar.SecondData": ["one", "valid_data", "admissible", "coarse", "fine"],
    "Dipolar.SecondPolynomial": ["node", "on_edge", "off_edge", "near_formula", "far_formula"],
    "Dipolar.SecondCentral": ["discriminant", "completion", "small", "middle"],
    "Dipolar.SecondOuter": ["strip", "exterior"],
    "Dipolar.SecondFilter": ["near", "strip", "exterior"],
    "Dipolar.SecondSquare": ["left", "strip", "right", "full"],
    "Dipolar.SecondTransition": [
        "corner", "stable", "tests", "cost", "penalized", "band", "uniform", "explicit", "at_crossing", "through",
    ],
    "Dipolar.Triangle": ["three", "nonnegative", "monotone"],
    "Dipolar.SineBlock": ["green", "symbol", "mass", "moment"],
    "Dipolar.HermiteWeights": ["scale_ge", "bounded", "integrable", "positive", "combine_all", "high"],
    "Dipolar.HermiteEdge": ["expand", "lower", "interpolate"],
    "Dipolar.HermiteMoments": ["total", "first"],
    "Dipolar.EdgeAverage": ["width", "line", "full", "high"],
    "Dipolar.StripeContact": [
        "calibrated", "integrated", "exact_edge", "positive", "contact", "origin", "price",
    ],
    "Dipolar.TriangleLift": ["legal", "transfer", "nonnegative"],
    "Dipolar.TriangleSymbol": ["expense", "lift", "identity", "symmetric"],
    "Dipolar.CrossingCost": ["bound", "corners", "first"],
    "Dipolar.EvenSignal": ["sum_response", "even", "expectation", "lower"],
    "Dipolar.Diagonal": ["formula", "length", "coercive", "certificate", "decreasing"],
    "Dipolar.BandCost": ["zero", "same", "interpolate", "band", "lower", "classify", "complete_band"],
    "Dipolar.StripeBands": ["zero_cost", "field_cost", "at_zero", "penalizes", "in_field", "reduce"],
    "Dipolar.AngularProduct": ["slope", "finite_comparison", "product_comparison", "finite", "product"],
    "Dipolar.EdgeMinorant": ["alternating", "tangent", "compare", "lower", "integrated"],
    "Dipolar.FourierSquare": ["integrated", "factorization", "edge"],
    "Dipolar.EdgeSeries": ["transverse", "geometric", "restriction"],
    "Dipolar.ZeroMode": ["off_center", "value", "power"],
    "Dipolar.FirstKernel": ["paired", "min_ordinary", "max_staggered", "first"],
    "Dipolar.EdgeConstants": ["first_le", "second_le", "combo_outer", "first_moment", "second_moment"],
    "Dipolar.EdgeMean": ["lower", "curvature", "combination", "cubic"],
    "Dipolar.EdgeInterpolation": ["left", "right_identity", "right", "left_mean", "right_mean", "tie"],
    "Dipolar.FirstSquare": ["left_penalty", "right_penalty", "hermite", "above"],
    "Dipolar.LinearFilter": ["covariance"],
    "Dipolar.Neighbours": ["average", "difference", "mixed", "W_response"],
    "Dipolar.FilterMoments": ["first", "exchange", "second", "squared", "plaquette", "tilted"],
    "Dipolar.DiscreteSpins": ["signed", "bounds", "grid", "charge", "field"],
    "Dipolar.Clipping": ["positive", "pointwise", "loss"],
    "Dipolar.FirstIntegral": ["point", "integral", "bound", "physical"],
    "Dipolar.StripeGeometry": ["split", "flat_of_profile", "explicit", "anti"],
    "Dipolar.StripeLaw": ["minimum", "local_iff", "neutral"],
    "Dipolar.StripeEnergy": ["radial_identity", "physical", "no_residual"],
    "Dipolar.StripeMinimum": ["axial", "sufficient", "stationary", "tied", "atom"],
    "Dipolar.FirstBand": ["first", "gap", "above", "one", "two", "minimum"],
    "Dipolar.FirstTransition": ["coercive", "lower", "all_flat", "classification"],
    "Dipolar.Plateau": ["start", "finish", "guaranteed", "matching", "interpolation", "full"],
    "Dipolar.StripeTheorem": [
        "of_stationary", "first_crossing", "first_uniform", "explicit", "at_crossing",
    ],
    "Dipolar.IntegerFilter": ["parity", "local_bound", "expectation", "covariance", "lower"],
    "Dipolar.PositiveFilters": ["lift", "polynomial"],
    "Dipolar.HeatPolynomial": ["expansion", "reserve", "lower_base", "reduced_eq", "stage_bound"],
    "Dipolar.FilterAverage": ["product", "combined", "finite", "approx_bound"],
    "Dipolar.HeatAverage": ["mean_eq", "full_eq", "converges", "integrated_limit", "lower"],
    "Dipolar.IntegratedHeat": ["energy_identity", "reserved_floor", "split_bound"],
    "Dipolar.ExactPowers": ["radical", "enclosure", "bound"],
    "Dipolar.QuarterTurn": ["doubled", "four", "truncate", "minorant"],
    "Dipolar.QuarterIntegral": ["integrate", "expand", "exact_floor", "quarter"],
    "Dipolar.StrongField": [
        "integrated", "residual_bound", "coercive", "lower", "uniform", "classification", "near_minimum", "sharp", "checkerboards",
    ],
    "Dipolar.TiledSquare": ["invariant", "integrate", "mean_eq", "pair_eq"],
    "Dipolar.OpenPairs": ["bounds", "vanishes", "boundary"],
    "Dipolar.OpenHamiltonian": ["nearest", "formula", "series", "open_series"],
    "Dipolar.BoundaryError": ["tends_to_zero", "uniform", "finite_lower", "arbitrary"],
    "Dipolar.MeanSquare": ["mean_pair", "bound", "converges"],
    "Dipolar.AtomicMinimum": ["atom_bound", "convergence", "orbit_atom"],
    "Dipolar.CheckerTheorem": ["atom", "near_minimum", "sharp", "checkerboards"],
    "Dipolar.Stationary": ["centered", "correlation", "spectrum", "line"],
    "Dipolar.AxialSum": ["radial", "with_exchange", "line_eq"],
    "Dipolar.PlaneEnergy": ["alternating_energy", "decomposition", "physical", "gap"],
    "Dipolar.Corners": ["identity", "around_mean", "mean", "field", "zero"],
    "Dipolar.LineGain": [
        "exists_choice", "width_minimum", "gain_bound", "margin_pos", "inactive", "local_bound",
    ],
    "Dipolar.CheckerBound": ["line_defect", "coercive", "lower", "small_field", "equality"],
    "Dipolar.CheckerGeometry": ["split", "flat_of_profile", "cross_length", "neutral", "no_residual"],
    "Dipolar.OrbitWidth": ["periodic", "constant", "alternating_phase"],
    "Dipolar.CheckerLaw": ["local_iff", "necessary", "sufficient", "classification"],
    "Dipolar.Board": ["full_turn", "patterned", "translate", "orbit", "constant"],
    "Dipolar.CheckerMinimum": [
        "stationary", "uniform", "tied", "limiting", "attained", "stationary_minimum",
    ],
    "Dipolar.BoardOrbit": ["explicit", "translates", "equal_mass"],
    "Dipolar.GaussianProduct": ["adjacent", "majorant", "coefficient_limit", "gaussian_sum"],
    "Dipolar.GaussianTheta": ["product_step", "converges", "minimum"],
    "Dipolar.ThetaGap": ["tail_bound", "finite", "strong"],
    "Dipolar.StaggerBound": [
        "second_sharp", "second", "exp_bound", "threshold_eq", "sharp_excess", "excess",
    ],
    "Dipolar.PlaneKernel": ["summable", "radial_eq", "norm_sum"],
    "Dipolar.MixedSymbol": ["factorization", "representation", "gap"],
    "Dipolar.Torus": ["orthogonal_product", "angles"],
    "Dipolar.SpectralDensity": ["nonnegative", "moment", "mass", "law_moment"],
    "Dipolar.SpectralLaw": ["pairs_eq", "limit", "exists_law"],
    "Dipolar.SpectralGap": ["gap", "paired", "correlation_gap"],
    "Lattice.Symbol": ["hermitian", "parseval", "projection", "variance", "zero_variance"],
    "Lattice.Gram": ["gram_eq", "positive", "complement_matrix", "contraction"],
    "Lattice.WeightLimit": ["scheffe", "against_bounded", "coefficient", "total_mass", "weights"],
    "Lattice.Surface": ["shift_sum", "discrepancy", "replace_symbol"],
    "Lattice.Cooling": ["pointwise", "limit", "empty_bulk", "criterion"],
    "Lattice.LastSite": ["unique", "monotone", "convex_monotone"],
    "Lattice.Sandwich": ["relative"],
    "Lattice.Relative": ["variance_sandwich", "count_error", "variance_error"],
    "Lattice.Rescale": ["continuum", "per_volume", "fixed_shift_limit"],
    "Lattice.ConvexSample": ["sampled", "projection_limit", "mean_limit", "variance_limit", "cooling"],
    "Continuum.Dilation": ["scaling", "centered", "upper", "lower"],
    "Continuum.Translates": ["volume_eq", "monotone"],
    "Continuum.Overlap": ["increment", "ray_mono", "linear_bound"],
    "Continuum.Subdivision": ["upper_steps", "lower_steps", "compare"],
    "Continuum.FirstVariation": ["upper_estimate", "lower_estimate", "quadratic", "derivative"],
    "Continuum.BodyRays": ["directional_limit", "measurable_loss", "measurable_variation", "expansion"],
    "Dipolar.HalfLaplace": ["laplace_eq", "laplace_squared"],
    "Dipolar.Wave": ["fourier_laplace", "modulus", "fourier_sum", "poisson"],
    "Dipolar.Periodization": ["kernel_eq", "overlap_integrable"],
    "Dipolar.PhysicalMix": ["valid", "representation"],
    "Dipolar.KernelBounds": ["kernel_pos", "kernel_sum", "staggered_decay", "ordinary_lower"],
    "Dipolar.Moments": [
        "mass", "data", "staggered_mass", "ordinary_mass", "ordinary_finite", "staggered_iff", "crossing_order",
    ],
    "Dipolar.LineSeries": ["generating_identity", "run_comparison", "measured_integral"],
    "Dipolar.PhysicalLine": ["kac", "sharp"],
    "Dipolar.LineOptimum": ["energy_eq", "optimum"],
    "Dipolar.UniformRun": ["invariant", "density", "rigid", "energy_width"],
    "Dipolar.LinePhase": [
        "ordinary_limit", "staggered_limit", "select", "compare", "minimum", "constant", "saturation",
    ],
    "Dipolar.Orbit": ["wall_pattern", "phase_wall", "width_unique", "phase_unique"],
    "Dipolar.LineLaw": ["classification", "uniform", "frozen_iff"],
    "Dipolar.SiteEnergy": ["site_average", "rigidity_iff", "line_lemma"],
    "Thermal.RootLimit": ["envelope_bound", "uniform_limit", "total_bound", "smooth_limit"],
    "Thermal.Implicit": ["segment", "implicit_derivative", "of_open_strip", "quotient_change"],
    "Thermal.Cooling": ["derivative_zero", "positive_derivative", "regular"],
    "Thermal.Curve": ["unique", "regularity", "location", "physical"],
    "Thermal.SmoothPressure": ["velocity_increments", "regular_exchange"],
    "Thermal.BlockSupport": ["inside_error", "conditional_support", "block_support", "row_support"],
    "Thermal.ExchangeBox": ["free_cube", "leak_limit", "thermodynamic_support"],
    "Thermal.SquareSignal": ["unit_iff", "gain_eq", "signal_error", "expected_gain"],
    "Thermal.Periodic": ["period_limit", "supports"],
    "Thermal.Kink": ["pressure_convex", "one_sided", "jump"],
    "Thermal.StripeSignal": ["repeats_stripe", "signal_mean", "gap", "stripe_jump"],
    "Thermal.Crossing": ["stripe_ne", "transition_of_estimates", "tuned_transition"],
    "Thermal.Mixing": ["mixture_lower_bound", "restrict_cov_limit", "pure_of_cylinders"],
    "Thermal.KernelMixing": ["spin_summable", "cost_tail", "cylinder_bound", "pure_of_kernel"],
    "Thermal.WeakLimit": ["moving_test", "gibbs_limit", "inversePower_affine", "inversePower_three"],
    "Thermal.Phase": ["kernel_limit", "ordered_limit", "exists_ordered", "pinned_boxes", "distinct"],
    "Thermal.Pure": [
        "means_injective", "continuous_means", "closed_gibbs", "pure_minimizer",
        "dipolar_pure", "separated_pure",
    ],
    "Lattice.BoundarySites": ["displacement_bound", "boundary_criterion"],
    "Continuum.Slicing": ["interval_loss", "slice_loss", "vertical_expansion"],
    "Dipolar.SpinEnergy": [
        "agreement_bounds", "spin_series", "step", "on_piece", "wall_identity", "spin_run_rigidity",
        "sharp_spin_bound",
    ],
    "Thermal.Specification": [
        "continuous_row", "energy_flip", "closed_balanced", "finite_balanced", "exists_balanced",
        "tilt_invariant", "sum_over_flips", "balanced_gibbs", "exists_gibbs", "dipolar_gibbs",
        "pinned_gibbs", "error_complement", "separated_gibbs",
    ],
    "Continuum.ConvexDeficit": ["quadratic_error", "integral_error", "section_error"],
    "Lattice.Amplification": [
        "crossings_add", "crossings_multiple", "crossings_change", "negative_part", "variance_criterion",
    ],
    "Dipolar.WidthKernel": [
        "profile_shape", "profile_bounds", "Data.shape", "Data.sublinear",
        "crossing_exists", "Data.select", "Data.threshold", "Data.finite_phase_iff",
    ],
    "Dipolar.WallAverage": [
        "siteLength_on_runSites", "measurable_siteLength", "measure_runSites", "finiteRunSites_ae_pastWall",
        "wall_to_site_lintegral", "wall_to_past_site_lintegral",
        "wall_to_past_site_conditional_lintegral", "integral_returnTime_eq_pastWall_mass",
        "wall_to_past_site_integral",
    ],
    "Continuum.ShortChords": [
        "integrable_log_of_linear_tail", "homothety_length_lower", "convex_linear_tail",
        "integrableOn_log_convex_projection", "integrableOn_log_section_length",
    ],
    "Dipolar.WallShift": [
        "nextWall_on_piece", "measurable_returnTime", "returnTime_pos_ae",
        "nextWall_measurePreserving", "wall_exponential_comparison",
    ],
    "Thermal.Cutoff": [
        "tune_and_converge", "roots_unique", "transfer_error",
        "summable_sqrt_exponential", "sqrt_exponential_tail", "freeze_cutoff",
    ],
    "Lattice.Sampling": [
        "shiftMean_eq_translation_sum", "trace_sub_mean_eq_defect",
        "variance_tendsto_shiftMean_iff", "crossingDefect_tendsto_zero_iff",
        "variance_tendsto_geometric_iff",
    ],
    "Continuum.Chords": [
        "chord_absolute_bound", "finitePart_eq_integral", "overlap_finitePart_eq_integral",
        "average_finitePart_eq_integral", "finitePart_nonnegative_length",
        "average_finitePart_nonnegative_length",
    ],
    "Dipolar.LineRigidity": [
        "run_identity", "bounded_recurrence_solution", "stationary_exponential_run_comparison",
        "exponential_run_comparison_exists", "exponential_mixture_comparison",
        "crossings_increase", "width_band_minimizers", "width_beats_constant",
        "unbounded_crossing_phase",
    ],
    "Thermal.Coexist": [
        "partition_insert", "hard_exclusion_pressure",
        "crossing_in_strip", "crossing_linear_error",
    ],
    "Lattice.Crystal": [
        "varianceTrace_sub_bulk_eq_crossings", "varianceTrace_eq_crossings",
        "weightedDefect_tendsto", "defect_tendsto_zero_iff",
        "shiftCrossings_integral", "finiteCrossings_integral",
        "averaged_varianceTrace_sub_bulk", "weightedDefect_tendsto_zero_iff",
        "renyiTwo_bounds", "finiteSamples_of_bounded",
    ],
    "Continuum.RayDeficit": [
        "integrable_centered", "cutoff_error", "scaled_cutoff_error",
        "interval_finitePart", "overlap_finitePart", "finitePart_eq_strict_cutoff",
        "averaged_cutoff_error", "dilation_cutoff", "normalized_geometric_error",
    ],
}
FIELD = ["Thermal.Grid." + name for name in (
    "no_jump", "ground_no_jump", "outside_iff", "exterior_ground_converges",
    "problem_one", "spin_limit", "ground_spin_limit",
)]


def run(*cmd, **kwargs):
    return subprocess.run(cmd, cwd=ROOT, check=True, **kwargs)


def audit():
    run("lake", "build")
    try:
        report = run("lake", "env", "lean", "Audit.lean", text=True, stdout=subprocess.PIPE)
    except subprocess.CalledProcessError as exc:
        print(exc.stdout)
        raise
    modules = set()
    theorems = set()
    for line in report.stdout.splitlines():
        if line.startswith("MODULE "):
            modules.add(line.split()[1])
        elif line.startswith("THEOREM "):
            theorems.add(line.split(maxsplit=2)[2])
        else:
            print(line)
    expected = {".".join(p.relative_to(src).with_suffix("").parts)
                for src in ROOT.glob("*/lean") for p in src.rglob("*.lean")}
    if expected != modules:
        raise RuntimeError(f"Mismatch between files and imported modules: {sorted(expected ^ modules)}")
    wanted = set(FIELD)
    for module, names in TARGETS.items():
        wanted.update(f"{module}.{name}" for name in names)
    for label, group in RESULTS.items():
        if not group or len(set(group)) != len(group) or len({n.split(".")[0] for n in group}) != 1:
            raise RuntimeError(f"Invalid result group: {label}")
        if not set(group) <= wanted:
            raise RuntimeError(f"Result missing from the main replay: {sorted(set(group) - wanted)}")
    if not wanted <= theorems:
        raise RuntimeError(f"Missing theorems: {sorted(wanted - theorems)}")
    print(f"PASS {len(modules)} modules, {len(wanted)} required theorems", flush=True)


def replay(module, names):
    prefix = run("lean", "--print-prefix", text=True, capture_output=True).stdout.strip()
    binary = Path(prefix) / "bin"
    with TemporaryDirectory(prefix="proof-") as temp:
        proof = Path(temp) / "proof.ndjson"
        with proof.open("wb") as output:
            # The exporter can report a missing declaration on stderr and
            # still return zero. Reject the stream before any kernel sees it.
            exported = run("lake", "env", binary / "leanexport", module, "--", *names,
                           stdout=output, stderr=subprocess.PIPE, text=True)
            if "PANIC" in exported.stderr:
                raise RuntimeError(exported.stderr)
            if exported.stderr:
                print(exported.stderr, end="", flush=True)
        with proof.open("rb") as source:
            print(module, "SHA256", file_digest(source, "sha256").hexdigest(), flush=True)
        config = Path(temp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_declars": names,
            "pp_to_stdout": True,
            "pp_options": {"proofs": False, "width": 118},
        }))
        commands = [
            (binary / "nanoda_bin", config),
            (binary / "leanchecker", "--from-export", proof),
            (binary / "leanchecker-paranoid", "--from-export", proof),
        ]
        with ThreadPoolExecutor(max_workers=3) as pool:
            checked = [pool.submit(run, *args, text=True, capture_output=True) for args in commands]
            for args, task in zip(commands, checked):
                try:
                    result = task.result()
                except subprocess.CalledProcessError as exc:
                    print(exc.stdout, exc.stderr, sep="\n")
                    raise
                print(result.stdout, result.stderr, sep="\n", end="")
                if args[0].name == "nanoda_bin":
                    if "with no errors" not in result.stdout:
                        raise RuntimeError("Missing success report from Nanoda")
                    for name in names:
                        if f"theorem {name} " not in result.stdout and f"theorem {name}.{{" not in result.stdout:
                            raise RuntimeError(f"Missing declaration {name}")
                print("PASS", module, args[0].name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-only", action="store_true", help="skip independent proof exports")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent proof exports, each with three checkers")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--result", choices=RESULTS, help="replay one result with all its dependencies")
    scope.add_argument("--only", choices=[*TARGETS, "Thermal.SpinLimit"], metavar="MODULE",
                       help="replay a single module listed in TARGETS or Thermal.SpinLimit")
    scope.add_argument("--by-library", action="store_true",
                       help="share common dependencies in one export per library")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Provide a positive job count.")
    audit()
    if args.audit_only:
        return
    if args.result:
        names = RESULTS[args.result]
        replay(names[0].split(".", 1)[0], names)
        return
    groups = {mod: [f"{mod}.{n}" for n in leaves] for mod, leaves in TARGETS.items()}
    groups["Thermal.SpinLimit"] = FIELD
    # A few namespaces are developed over several files. Import their final module.
    roots = {
        "Lattice.CropLocalization": "Lattice.CropLocalizationUniform",
        "Lattice.CropRemainder": "Lattice.CropRemainderMean",
        "Lattice.FacetCrossover": "Lattice.FacetCrossoverEnergy",
        "Lattice.Pattern": "Lattice.PatternCost",
        "Lattice.PatternSort": "Lattice.PatternSortLocal",
        "Lattice.CrossPoly": "Lattice",
        "Lattice.CrossUniversal": "Lattice.CrossUniversalZero",
        "Lattice.LevelExchange": "Lattice.LevelExchangeExists",
        "Lattice.WarmBilinear": "Lattice.WarmBilinearIntegral",
        "Lattice.WarmBoundary": "Lattice.WarmOuterApproxTransfer",
        "Lattice.WarmSpitzer": "Lattice.WarmSpitzerMean",
        "Lattice.WarmU": "Lattice.WarmUAlgebra",
        "Lattice.WarmWalk": "Lattice.WarmWalkLimit",
        "Lattice.BadDisk": "Lattice.BadDiskSecond",
        "Lattice.BadTranslate": "Lattice.BadTranslateSample",
        "Lattice.WarmCheb": "Lattice.WarmChebSeries",
        "Lattice.WarmCut": "Lattice",
        "Lattice.WarmMoment": "Lattice.WarmMomentThermal",
        "Lattice.ColdCutoff": "Lattice.ColdCutoffSeries",
        "Lattice.ColdFrame": "Lattice.ColdFrameTorus",
        "Lattice.ColdGrid": "Lattice.ColdGridIntegral",
        "Lattice.ColdGridRank": "Lattice.ColdGridRankOscillation",
        "Lattice.ColdPolynomial": "Lattice.ColdPolynomialIntegral",
        "Lattice.ColdRefine": "Lattice.ColdRefineMean",
        "Lattice.ColdSpectral": "Lattice.ColdSpectralCut",
        "Lattice.ColdSymbol": "Lattice.ColdSymbolDecay",
        "Lattice.ColdTight": "Lattice.ColdTightContexts",
        "Lattice.BlockSlope": "Lattice.BlockSlopeUnion",
        "Lattice.ChargeLimit": "Lattice.ChargeLimitFunctional",
        "Lattice.FejerSymbol": "Lattice.FejerSymbolL2",
        "Lattice.InsertionLimit": "Lattice.InsertionLimitUniform",
        "Lattice.LayerFactor": "Lattice.LayerFactorMinimum",
        "Lattice.LayerPick": "Lattice.LayerPickInvertible",
        "Lattice.LayerSchur": "Lattice.LayerSchurSector",
        "Lattice.LayerSlope": "Lattice.LayerSlopeVector",
        "Lattice.LayerTransfer": "Lattice.LayerTransferPoissonDensity",
        "Lattice.OuterPurity": "Lattice.OuterPuritySea",
        "Lattice.OuterSchur": "Lattice.OuterSchurProjection",
        "Lattice.PlaneCut": "Lattice.PlaneCutPlanar",
        "Lattice.ResponseFinite": "Lattice.ResponseFiniteOccupation",
        "Lattice.ResponseLimit": "Lattice.ResponseLimitTrace",
        "Lattice.SamplingDefect": "Lattice.SamplingDefectSmooth",
        "Lattice.SectorInverse": "Lattice.SectorInverseTilt",
        "Lattice.SiteBoxes": "Lattice.SiteBoxesTrace",
        "Lattice.SiteMask": "Lattice.SitePower",
        "Lattice.SitePower": "Lattice.SitePowerFinite",
        "Lattice.SiteTilt": "Lattice.SiteTiltReflect",
        "Lattice.SiteTrace": "Lattice.SiteTraceTranslate",
        "Lattice.TraceLimit": "Lattice.TraceLimitEntropy",
        "Thermal.Specification": "Thermal.Concentration",
        "Thermal.Mixing": "Thermal.Cylinder",
        "Continuum.OffBandLog": "Continuum.OffBandFormIdentity",
        "Continuum.OffBandForm": "Continuum.OffBandFormIdentity",
        "Continuum.ChordSquare": "Continuum.HalfBoundary",
        "Continuum.ChordDensity": "Continuum.ChordDensityResolvent",
        "Continuum.ChordEntropy": "Continuum.ChordEntropyContinuity",
    }
    if args.by_library:
        libraries = {}
        for module, names in groups.items():
            libraries.setdefault(module.split(".", 1)[0], []).extend(names)
        groups = libraries
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = []
        for namespace, names in groups.items():
            if args.only is None or args.only == namespace:
                module = roots.get(namespace, namespace)
                tasks.append(pool.submit(replay, module, names))
        for task in tasks:
            task.result()


if __name__ == "__main__":
    main()
