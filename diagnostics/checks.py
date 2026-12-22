"""Deterministic infrastructure and research diagnostics."""

from fractions import Fraction
from diagnostics.hamming import check_hamming
from diagnostics.check56 import check56
from diagnostics.check57 import check57
from diagnostics.check58 import check58
from diagnostics.check59 import check59
from diagnostics.check60 import check60
from diagnostics.check61 import check61
from diagnostics.check62 import check62
from diagnostics.check63 import check63
from diagnostics.check64 import check64
from diagnostics.check65 import check65
from diagnostics.check66 import check66
from diagnostics.check67 import check67
from diagnostics.check68 import check68
from diagnostics.check69 import check69
from diagnostics.check70 import check70
from diagnostics.check71 import check71
from diagnostics.check72 import check72
from diagnostics.check73 import check73
from diagnostics.check74 import check74
from diagnostics.check75 import check75
from diagnostics.check76 import check76
from diagnostics.check77 import check77
from diagnostics.check78 import check78
from diagnostics.check79 import check79
from diagnostics.check80 import check80
from diagnostics.check81 import check81
from diagnostics.check82 import check82
from diagnostics.check83 import check83
from diagnostics.check84 import check84
from diagnostics.check85 import check85
from diagnostics.check86 import check86
from diagnostics.check87 import check87
from diagnostics.derivative87 import check_derivative87
from diagnostics.geometry87 import check_geometry
from diagnostics.sampling87 import check_sampling
from diagnostics.planar87 import check_planar
from diagnostics.transfer87 import check_transfer
from diagnostics.regions87 import check_regions
from diagnostics.visibility87 import check_visibility
from diagnostics.seam87 import check_seam
from diagnostics.curvature87 import check_curvature
from diagnostics.check88 import check88
from diagnostics.crossing88 import check_crossing88
from diagnostics.linear88 import check_linear88
from diagnostics.group88 import check_group88
from diagnostics.limits88 import check_limits88
from diagnostics.comparison88 import check_comparison88
from diagnostics.slopes88 import check_slopes88
from diagnostics.gauss88 import check_gauss88
from diagnostics.operator88 import check_operator88
from diagnostics.digits88 import check_digits88
from diagnostics.relations88 import check_relations88
from diagnostics.states88 import check_states88
from diagnostics.boundary88 import check_boundary88
from diagnostics.paths88 import check_paths88
from diagnostics.links88 import check_links88
from diagnostics.slabs88 import check_slabs88
from diagnostics.motion88 import check_motion88
from diagnostics.carries88 import check_carries88
from diagnostics.perimeter88 import check_perimeter88
from diagnostics.axes88 import check_axes88
from diagnostics.precision88 import check_precision88
from diagnostics.window88 import check_window88
from diagnostics.orbit88 import check_orbit88
from diagnostics.laws88 import check_laws88
from diagnostics.conjugates88 import check_conjugates88
from diagnostics.arch88 import check_arch88
from diagnostics.response88 import check_response88
from diagnostics.envelope88 import check_envelope88
from diagnostics.fusion88 import check_fusion88
from diagnostics.oblique88 import check_oblique88
from diagnostics.ports88 import check_ports88
from diagnostics.caps88 import check_caps88
from diagnostics.quadratic88 import check_quadratic88
from diagnostics.profile88 import check_profile88
from diagnostics.alphabet88 import check_alphabet88
from diagnostics.record88 import check_record88
from diagnostics.charged88 import check_charged88
from diagnostics.valued88 import check_valued88
from diagnostics.sector88 import check_sector88
from diagnostics.marked88 import check_marked88
from diagnostics.paired88 import check_paired88
from diagnostics.mix88 import check_mix88
from diagnostics.fourtest88 import check_fourtest88
from diagnostics.contacts88 import check_contacts88
from diagnostics.covers88 import check_covers88
from diagnostics.views88 import check_views88
from diagnostics.padding88 import check_padding88
from diagnostics.ladder88 import check_ladder88
from diagnostics.match88 import check_match88
from diagnostics.gate88 import check_gate88
from diagnostics.gap88 import check_gap88
from diagnostics.binaryread88 import check_binaryread88
from diagnostics.tight88 import check_tight88
from diagnostics.ordercut88 import check_ordercut88
from diagnostics.cycle88 import check_cycle88
from diagnostics.wire88 import check_wire88
from diagnostics.deep88 import check_deep88
from diagnostics.move88 import check_move88
from diagnostics.eto88 import check_eto88
from diagnostics.pairpower88 import check_pairpower88
from diagnostics.walsh88 import check_walsh88
from diagnostics.short88 import check_short88
from diagnostics.exact88 import check_exact88
from diagnostics.volume88 import check_volume88
from diagnostics.lower88 import check_lower88
from diagnostics.tolerance88 import check_tolerance88
from diagnostics.ascent88 import check_ascent88
from diagnostics.fieldorder88 import check_fieldorder88
from diagnostics.unitrow88 import check_unitrow88
from diagnostics.quadgrid88 import check_quadgrid88
from diagnostics.matrixread88 import check_matrixread88
from diagnostics.repeat88 import check_repeat88
from diagnostics.stability88 import check_stability88
from diagnostics.frequency88 import check_frequency88
from diagnostics.tracegap88 import check_tracegap88
from diagnostics.lossgrid88 import check_lossgrid88


def run():
    # Compare independently calculated exact sums on a fixed range.
    checked = 0
    for n in range(1, 101):
        direct = sum((Fraction(1, k * (k + 1)) for k in range(1, n + 1)), Fraction())
        closed_form = Fraction(n, n + 1)
        if direct != closed_form:
            raise AssertionError(f"Telescoping sum mismatch at n={n}")
        checked += 1
    return [{
        "id": "NUM-INFRA-001",
        "kind": "infrastructure",
        "description": "Exact telescoping sum for n=1 through 100",
        "cases_checked": checked,
        "status": "passed",
    }, check_hamming(), check56(), check57(), check58(), check59(), check60(), check61(), check62(), check63(), check64(), check65(), check66(), check67(), check68(), check69(), check70(), check71(), check72(), check73(), check74(), check75(), check76(), check77(), check78(), check79(), check80(), check81(), check82(), check83(), check84(), check85(), check86(),
        check87(), check_derivative87(), check_geometry(), check_sampling(), check_planar(),
        check_transfer(), check_regions(), check_visibility(), check_seam(), check_curvature(),
        check88(), check_crossing88(), check_linear88(), check_group88(), check_limits88(),
        check_comparison88(), check_slopes88(), check_gauss88(), check_operator88(), check_digits88(),
        check_relations88(), check_states88(), check_boundary88(), check_paths88(), check_links88(), check_slabs88(), check_motion88(), check_carries88(), check_perimeter88(), check_axes88(), check_precision88(), check_window88(), check_orbit88(), check_laws88(), check_conjugates88(), check_arch88(), check_response88(), check_envelope88(), check_fusion88(), check_oblique88(), check_ports88(), check_caps88(), check_quadratic88(), check_profile88(), check_alphabet88(), check_record88(), check_charged88(), check_valued88(), check_sector88(), check_marked88(), check_paired88(), check_mix88(), check_fourtest88(), check_contacts88(), check_covers88(), check_views88(), check_padding88(), check_ladder88(), check_match88(), check_gate88(), check_gap88(), check_binaryread88(), check_tight88(), check_ordercut88(), check_cycle88(), check_wire88(), check_deep88(), check_move88(), check_eto88(), check_pairpower88(), check_walsh88(), check_short88(), check_exact88(), check_volume88(), check_lower88(), check_tolerance88(), check_ascent88(), check_fieldorder88(), check_unitrow88(), check_quadgrid88(), check_matrixread88(), check_repeat88(), check_stability88(), check_frequency88(), check_tracegap88(), check_lossgrid88()]
