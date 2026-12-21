# ==============================================================================
# Build & Verify All CompactMC Lean 4 Modules (L0-L6) + #print axioms Check
# ==============================================================================
$ErrorActionPreference = 'Stop'

# 1. Environment setup (matches local elan / mathlib cache)
$env:ELAN_HOME         = 'D:\Courses\n2+1 conjecture\.elan'
$env:XDG_STATE_HOME    = 'D:\Courses\n2+1 conjecture\.state'
$env:XDG_CACHE_HOME    = 'D:\Courses\n2+1 conjecture\.cache'
$env:MATHLIB_CACHE_DIR = 'D:\Courses\n2+1 conjecture\.cache\mathlib'
$env:GIT_CONFIG_GLOBAL = 'D:\Courses\n2+1 conjecture\.cache\gitconfig'
$env:LC_ALL            = 'C'
$env:PATH              = "D:\Courses\n2+1 conjecture\.elan\bin;$env:PATH"

$projLean  = 'd:\Courses\compactification-of-some-finite-reversible-Markov-chains\lean'
$pkgDir    = Join-Path $projLean 'CompactMC'
$lakeDir   = 'D:\Courses\n2+1 conjecture\goldbach-work\lean'

# 2. Dependency-ordered module list (L0 -> L1..L6)
$modules = @(
    'Core',                # L0
    'Weights',             # L1 (imports Core)
    'Realizations',        # L2 (standalone)
    'RayCompactification', # L3 (imports Core)
    'StrongFeller',        # L4 (imports Core)
    'StarNoGo',            # L5 (standalone)
    'MetricComparison'     # L6 (imports Core)
)

Push-Location $lakeDir
try {
    $lakeLeanPath = (& lake env powershell -NoProfile -Command 'Write-Output $env:LEAN_PATH') -join ''
    $env:LEAN_PATH = "$projLean;$lakeLeanPath"

    # 3. Compile each module to .olean
    Write-Host "=== Compiling CompactMC Modules (L0-L6) ===" -ForegroundColor Cyan
    foreach ($mod in $modules) {
        $src   = Join-Path $pkgDir "$mod.lean"
        $olean = Join-Path $pkgDir "$mod.olean"
        if (-not (Test-Path $src)) {
            throw "Missing source file: $src"
        }

        Write-Host -NoNewline "Building CompactMC/$mod.lean ... "
        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        & lean --root="$projLean" -o "$olean" "$src" 2>&1 | Tee-Object -Variable buildOut | Out-Null
        $sw.Stop()

        if ($LASTEXITCODE -ne 0) {
            Write-Host "FAILED ($($sw.Elapsed.ToString('mm\:ss')))" -ForegroundColor Red
            $buildOut | ForEach-Object { Write-Host $_ }
            exit $LASTEXITCODE
        }
        Write-Host "OK ($($sw.Elapsed.ToString('mm\:ss')))" -ForegroundColor Green
    }

    # 4. Run #print axioms across all main theorems via a temporary file
    Write-Host "`n=== Checking #print axioms ===" -ForegroundColor Cyan
    $axiomCheckFile = Join-Path $env:TEMP "compactmc_check_axioms_$([guid]::NewGuid().ToString('N')).lean"

    $axiomScript = @'
import CompactMC.Core
import CompactMC.Weights
import CompactMC.Realizations
import CompactMC.RayCompactification
import CompactMC.StrongFeller
import CompactMC.StarNoGo
import CompactMC.MetricComparison

-- L0: Core
#print axioms CompactMC.eq_zero_of_lam_one_eq_one
#print axioms CompactMC.two_atom_dichotomy
#print axioms CompactMC.pow_mul_W_le_c
#print axioms CompactMC.pow_le_c_div_W
#print axioms CompactMC.l2_diff_le_dw_div_W
#print axioms CompactMC.condUD_iff_exists_condA

-- L1: Weights
#print axioms CompactMC.integral_pow_mul_exp_neg
#print axioms CompactMC.aldous_spectral_identity_ennreal
#print axioms CompactMC.aldous_second_moment_iff
#print axioms CompactMC.logPow_admissible_iff
#print axioms CompactMC.logPow_aldous_diverges
#print axioms CompactMC.no_universal_weight
#print axioms CompactMC.no_universal_weight_real
#print axioms CompactMC.universal_repair_wStar
#print axioms CompactMC.universal_repair_wStar_sharp
#print axioms CompactMC.class_uniform_repair
#print axioms CompactMC.expInv_phase_boundary

-- L2: Realizations
#print axioms CompactMC.s_circle_concave
#print axioms CompactMC.exp_neg_convex
#print axioms CompactMC.fejer_nonneg
#print axioms CompactMC.circle_kernel_nonneg
#print axioms CompactMC.circle_pairwise_divergence
#print axioms CompactMC.bf_atom_count
#print axioms CompactMC.bf_atom_length_lb
#print axioms CompactMC.bf_nested
#print axioms CompactMC.bf_kernel_bound
#print axioms CompactMC.bf_kernel_integral
#print axioms CompactMC.bf_kernel_spectral_bound
#print axioms CompactMC.E_mul_E
#print axioms CompactMC.PiMat_mul_PiMat
#print axioms CompactMC.sum_PiMat
#print axioms CompactMC.PiMat_trace
#print axioms CompactMC.Q_N_transpose
#print axioms CompactMC.Q_N_row_sum
#print axioms CompactMC.Q_N_offdiag_pos
#print axioms CompactMC.Q_N_mul_PiMat
#print axioms CompactMC.P_N_add
#print axioms CompactMC.hasDerivAt_P_N
#print axioms CompactMC.finite_chain_aldous_divergence
#print axioms CompactMC.theorem_3_6_finite_chain

-- L3: RayCompactification
#print axioms CompactMC.B_tower_closure_R_invariant
#print axioms CompactMC.bochner_resolvent_norm_le
#print axioms CompactMC.resolvent_lip_rat
#print axioms CompactMC.resolvent_extend_real
#print axioms CompactMC.resolvent_extend_pos_conservative
#print axioms CompactMC.character_separation
#print axioms CompactMC.resolvent_range_norm_cont
#print axioms CompactMC.supermedian_monotone
#print axioms CompactMC.C1_diff_dense
#print axioms CompactMC.K0_isGδ
#print axioms CompactMC.K0_polishSpace
#print axioms CompactMC.P0_K0_eq_one
#print axioms CompactMC.Cb_feller_of_preserves_C
#print axioms CompactMC.not_C0_feller_of_branch_closed
#print axioms CompactMC.dense_range_U_one_of_K0_eq_univ
#print axioms CompactMC.resolvent_norm_tendsto_on_range
#print axioms CompactMC.resolvent_norm_tendsto_of_dense_range
#print axioms CompactMC.ker_U_eq_bot_of_norm_tendsto
#print axioms CompactMC.theorem_4_11_2_i_imp_ii

-- L4: StrongFeller
#print axioms CompactMC.isCompact_hilbertBox
#print axioms CompactMC.isCompact_closure_image_Phi
#print axioms CompactMC.lipschitz_extension_L2
#print axioms CompactMC.nonneg_and_mass_one_of_L2_limit
#print axioms CompactMC.strongFeller_lipschitz
#print axioms CompactMC.uniform_time_continuity_condA
#print axioms CompactMC.monomial_telescoping
#print axioms CompactMC.pos_op_cauchy_schwarz
#print axioms CompactMC.variance_identity_bound
#print axioms CompactMC.feller_at_zero_iff_sq_eigenfunctions

-- L5: StarNoGo
#print axioms CompactMC.no_locally_compact_C0_feller_realization
#print axioms CompactMC.star_root_in_bracket
#print axioms CompactMC.star_root_lt_four_thirds
#print axioms CompactMC.star_eigfn_norm_le_pow_two
#print axioms CompactMC.exp_star_condA_wStar_impossible
#print axioms CompactMC.sqrtstar_UD_diverges
#print axioms CompactMC.exp_neg_mul_one_sub_exp_neg_le
#print axioms CompactMC.leaf_jump_linf_bound

-- L6: MetricComparison
#print axioms CompactMC.infinite_dwStar_diameter
#print axioms CompactMC.l2_diff_tendsto_zero_of_dw_tendsto
#print axioms CompactMC.dw_tendsto_implies_resolvent_tendsto
#print axioms CompactMC.matrix_invertible_near_one
#print axioms CompactMC.bounded_prefixes_of_tail_tight
#print axioms CompactMC.bounded_prefixes_from_P1_and_tail_tight
#print axioms CompactMC.dw_tendsto_of_coord_tendsto_and_tail_tight
#print axioms CompactMC.dpsi_bound_pi_sq_div_four
#print axioms CompactMC.dPsi_triangle
#print axioms CompactMC.dPsi_continuous
#print axioms CompactMC.dpsi_continuous_pseudometric_and_uniform_equiv
'@

    [System.IO.File]::WriteAllText($axiomCheckFile, $axiomScript, (New-Object System.Text.UTF8Encoding($false)))
    try {
        $axiomOut = & lean --root="$env:TEMP" "$axiomCheckFile" 2>&1
        if ($LASTEXITCODE -ne 0) {
            Write-Host "AXIOM CHECK FAILED TO RUN:" -ForegroundColor Red
            $axiomOut | ForEach-Object { Write-Host $_ }
            exit $LASTEXITCODE
        }

        $allowed = @('propext', 'Classical.choice', 'Quot.sound')
        $badLines = @()
        foreach ($line in $axiomOut) {
            Write-Host $line
            if ($line -match "depends on axioms:\s*\[(.*)\]") {
                $used = $Matches[1].Split(',') | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' }
                $unexpected = $used | Where-Object { $allowed -notcontains $_ }
                if ($unexpected.Count -gt 0) {
                    $badLines += $line
                }
            } elseif ($line -match 'sorryAx|does not depend on any axioms') {
                if ($line -match 'sorryAx') {
                    $badLines += $line
                }
            }
        }

        if ($badLines.Count -gt 0) {
            Write-Host "`n[FAIL] Non-standard axioms or sorryAx detected:" -ForegroundColor Red
            $badLines | ForEach-Object { Write-Host "  $_" -ForegroundColor Red }
            exit 1
        }
        Write-Host "`n[PASS] All L0-L6 modules compiled and use only standard Lean axioms." -ForegroundColor Green
    } finally {
        if (Test-Path $axiomCheckFile) {
            Remove-Item $axiomCheckFile -Force
        }
    }
} finally {
    Pop-Location
}
