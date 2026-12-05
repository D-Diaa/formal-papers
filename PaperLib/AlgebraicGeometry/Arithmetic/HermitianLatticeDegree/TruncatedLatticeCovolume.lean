/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.AbelJetSummation
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.GramCovolumeRecursion
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.WhitenedFrameSlope

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Adelic Lattice Covolume and Bad-Locus Arakelov Slope Upper Bounds

Establishes explicit upper bounds on the normalized Arakelov slope $\widehat{\mu}(\overline{W})$
(and field-normalized slope $\widehat{\mu}_{\mathrm{norm}}(\overline{W})$, plus explicit covolume
lower bounds) of truncated integral section lattices $\overline{W}$ in terms of top geometric
intersection degree `degTop`, covering share $\theta$, and bad-locus defect $D_{\mathrm{bad}}/D$,
building on `GramCovolumeRecursion`, `AbelJetSummation`, and `WhitenedFrameSlope`.

## Main definitions & results
- `badLocusSlopeUpper`: explicit bad-locus and covering-share slope upper-bound functional.
- `HermitianLattice.arakelovDeg_threeStratum`: exact 3-stratum Arakelov degree additivity.
- `truncatedAdelicLattice_muHat_upper_of_badLocus`: main Arakelov slope upper bound chaining the
  dual Gram-trace recursion with the 3-stratum decomposition (plus field-normalized, covolume,
  exponential-trace, `muMax`-anchored, jet-filtration, and dual whitened-frame variants).
- Three closed `0`-binder ground realizations over $\mathbb{Q}$ and $\mathbb{Q}(i)$ plus three
  drop-one sharpness counterexamples.

## References
* J.-B. Bost, *Astérisque* **237** (1996), 115--161; *Publ. Math. IHÉS* **93** (2001), 161--221.
* G. Faltings, *Ann. of Math.* **133** (1991), 549--576; D. Bertrand, *J. Aust. Math. Soc.*
  **62** (1997), 198--216.
-/

noncomputable section

public section

open Arakelov.JetFiltrationSlope Finset IsDedekindDomain LinearMap MeasureTheory Module NumberField
open NumberField.InfinitePlace Real
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

/-! ### Section 1: Bad-Locus and Covering-Share Slope Upper-Bound Functional -/

/-- Explicit truncated Arakelov slope upper bound in terms of bad-locus defect
`datum.badDefect = dBad / D`, covering share `θ`, top geometric intersection degree `degTop`,
uncovered slope cap `M_uncov`, and bad-locus slope cap `M_bad`. -/
@[expose] def badLocusSlopeUpper (datum : FilteredGramTruncationDatum)
    (θ degTop M_uncov M_bad : ℝ) : ℝ :=
  (1 - datum.badDefect) * (θ * degTop + (1 - θ) * M_uncov) + datum.badDefect * M_bad

/-- Full-covering (`θ = 1`) specialization of `badLocusSlopeUpper`. -/
theorem badLocusSlopeUpper_eq_fullCover (datum : FilteredGramTruncationDatum)
    (degTop M_uncov M_bad : ℝ) :
    badLocusSlopeUpper datum 1 degTop M_uncov M_bad =
      (1 - datum.badDefect) * degTop + datum.badDefect * M_bad := by simp [badLocusSlopeUpper]

/-- Zero-bad-locus (`dBad = 0`, `0 < D`) specialization of `badLocusSlopeUpper`. -/
theorem badLocusSlopeUpper_eq_zeroBad (datum : FilteredGramTruncationDatum)
    (hbad : datum.dBad = 0) (_hD : 0 < datum.D) (θ degTop M_uncov M_bad : ℝ) :
    badLocusSlopeUpper datum θ degTop M_uncov M_bad = θ * degTop + (1 - θ) * M_uncov := by
  simp [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, hbad]

/-- Full-covering and zero-bad-locus (`dBad = 0`, `0 < D`, `θ = 1`) reduction to `degTop`. -/
theorem badLocusSlopeUpper_eq_fullCover_zeroBad (datum : FilteredGramTruncationDatum)
    (hbad : datum.dBad = 0) (_hD : 0 < datum.D) (degTop M_uncov M_bad : ℝ) :
    badLocusSlopeUpper datum 1 degTop M_uncov M_bad = degTop := by
  simp [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, hbad]

/-- Antitonicity of `badLocusSlopeUpper` in `θ` when `dBad ≤ D`, `0 < D`, `degTop ≤ M_uncov`. -/
theorem badLocusSlopeUpper_anti_theta (datum : FilteredGramTruncationDatum)
    (hle : datum.dBad ≤ datum.D) (hD : 0 < datum.D) {θ₁ θ₂ degTop M_uncov M_bad : ℝ}
    (hθ : θ₁ ≤ θ₂) (hdeg : degTop ≤ M_uncov) :
    badLocusSlopeUpper datum θ₂ degTop M_uncov M_bad ≤
      badLocusSlopeUpper datum θ₁ degTop M_uncov M_bad := by
  have h1 : 0 ≤ 1 - datum.badDefect := sub_nonneg.mpr (datum.badDefect_le_one hle hD)
  have h2 : θ₂ * degTop + (1 - θ₂) * M_uncov ≤ θ₁ * degTop + (1 - θ₁) * M_uncov := by nlinarith
  dsimp only [badLocusSlopeUpper]; linarith [mul_le_mul_of_nonneg_left h2 h1]

/-- Monotonicity of `badLocusSlopeUpper` in `badDefect` when the good-locus slope `≤ M_bad`. -/
theorem badLocusSlopeUpper_mono_badDefect {datum₁ datum₂ : FilteredGramTruncationDatum}
    (hdef : datum₁.badDefect ≤ datum₂.badDefect) {θ degTop M_uncov M_bad : ℝ}
    (hcap : θ * degTop + (1 - θ) * M_uncov ≤ M_bad) :
    badLocusSlopeUpper datum₁ θ degTop M_uncov M_bad ≤
      badLocusSlopeUpper datum₂ θ degTop M_uncov M_bad := by
  dsimp only [badLocusSlopeUpper]; nlinarith

/-- Monotonicity of `badLocusSlopeUpper` in `degTop` when `dBad ≤ D`, `0 < D`, and `0 ≤ θ`. -/
theorem badLocusSlopeUpper_mono_degTop (datum : FilteredGramTruncationDatum)
    (hle : datum.dBad ≤ datum.D) (hD : 0 < datum.D) {θ deg₁ deg₂ M_uncov M_bad : ℝ}
    (hθ : 0 ≤ θ) (hdeg : deg₁ ≤ deg₂) :
    badLocusSlopeUpper datum θ deg₁ M_uncov M_bad ≤
      badLocusSlopeUpper datum θ deg₂ M_uncov M_bad := by
  have h1 : 0 ≤ 1 - datum.badDefect := sub_nonneg.mpr (datum.badDefect_le_one hle hD)
  have h2 : θ * deg₁ ≤ θ * deg₂ := mul_le_mul_of_nonneg_left hdeg hθ
  dsimp only [badLocusSlopeUpper]; nlinarith

/-! ### Section 2: Three-Stratum Decomposition and Main Truncated-Lattice Slope Theorems -/

section TruncatedLatticeBounds

variable {K W : Type*} [Field K] [NumberField K]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- **Exact Three-Stratum Arakelov Degree Additivity**: for any nested pair of subspaces
`U_bad ≤ U_cov ≤ ⊤`, `W_lat.arakelovDeg` decomposes as bad-locus + covered + uncovered degrees. -/
theorem HermitianLattice.arakelovDeg_threeStratum (W_lat : HermitianLattice K W)
    {U_bad U_cov : Submodule K W} (hbad_le : U_bad ≤ U_cov) :
    W_lat.arakelovDeg =
      (W_lat.subspace U_bad).arakelovDeg + (W_lat.subquotient U_bad U_cov).arakelovDeg +
        (W_lat.quotient U_cov).arakelovDeg := by
  rw [W_lat.arakelovDeg_add U_cov, W_lat.arakelovDeg_subspace_eq_add_subquotient hbad_le]

/-- **Three-Stratum Arakelov Slope Upper Bound**: given bad-locus rank `dBad`, covered rank
`finrank K U_cov - dBad ≥ θ * (D - dBad)`, and stratum degree caps `M_bad`, `degTop ≤ M_uncov`,
and `M_uncov`, the normalized Arakelov slope `W_lat.muHat` obeys `badLocusSlopeUpper`. -/
theorem truncatedAdelicLattice_muHat_upper_of_stratumCaps
    (W_lat : HermitianLattice K W) (datum : FilteredGramTruncationDatum)
    (U_bad U_cov : Submodule K W) (hbad_le : U_bad ≤ U_cov)
    (hD : W_lat.rank = datum.D) (hD_pos : 0 < datum.D)
    (hDbad : Module.finrank K U_bad = datum.dBad)
    (θ degTop M_uncov M_bad : ℝ) (hdeg_le : degTop ≤ M_uncov)
    (hθ_cov : θ * ((datum.D - datum.dBad : ℕ) : ℝ) ≤
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ))
    (hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * M_bad)
    (hcov_deg : (W_lat.subquotient U_bad U_cov).arakelovDeg ≤
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) * degTop)
    (huncov_deg : (W_lat.quotient U_cov).arakelovDeg ≤
      ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) * M_uncov) :
    W_lat.muHat ≤
      (1 - (datum.dBad : ℝ) / (datum.D : ℝ)) * (θ * degTop + (1 - θ) * M_uncov) +
        ((datum.dBad : ℝ) / (datum.D : ℝ)) * M_bad := by
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice W_lat.lattice
  have hbad_le_cov : datum.dBad ≤ Module.finrank K U_cov := by
    rw [← hDbad]; exact Submodule.finrank_mono hbad_le
  have hcov_le_D : Module.finrank K U_cov ≤ datum.D := by
    rw [← hD, W_lat.rank_def]; exact Submodule.finrank_le U_cov
  have hsplit_real : ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) +
      ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) = ((datum.D - datum.dBad : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (Module.finrank K U_cov - datum.dBad) +
      (datum.D - Module.finrank K U_cov) = datum.D - datum.dBad)
  have hgood_bound :
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) * degTop +
          ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) * M_uncov ≤
        ((datum.D - datum.dBad : ℕ) : ℝ) * (θ * degTop + (1 - θ) * M_uncov) := by
    have hmul := mul_le_mul_of_nonneg_left hθ_cov (sub_nonneg.mpr hdeg_le)
    rw [show ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) = ((datum.D - datum.dBad : ℕ) : ℝ) -
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) by linarith]; linarith
  have hdeg_total : W_lat.arakelovDeg ≤
      ((datum.D - datum.dBad : ℕ) : ℝ) * (θ * degTop + (1 - θ) * M_uncov) +
        (datum.dBad : ℝ) * M_bad := by rw [W_lat.arakelovDeg_threeStratum hbad_le]; linarith
  have hD_real_pos : (0 : ℝ) < (datum.D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hgood_share := datum.goodShare_eq_one_sub_badDefect (hbad_le_cov.trans hcov_le_D) hD_pos
  rw [W_lat.muHat_def, hD, div_le_iff₀ hD_real_pos]
  have hrhs_mul :
      ((1 - (datum.dBad : ℝ) / (datum.D : ℝ)) * (θ * degTop + (1 - θ) * M_uncov) +
          ((datum.dBad : ℝ) / (datum.D : ℝ)) * M_bad) * (datum.D : ℝ) =
        ((datum.D - datum.dBad : ℕ) : ℝ) * (θ * degTop + (1 - θ) * M_uncov) +
          (datum.dBad : ℝ) * M_bad := by
    rw [FilteredGramTruncation.goodShare_def, FilteredGramTruncation.badDefect_def] at hgood_share
    rw [← hgood_share]; field_simp [hD_real_pos.ne']
  linarith

section BadLocusShared

variable (W_lat : HermitianLattice K W) (datum covDatum : FilteredGramTruncationDatum)
  (U_bad U_cov : Submodule K W) (hbad_le : U_bad ≤ U_cov)
  (hD : W_lat.rank = datum.D) (hD_pos : 0 < datum.D)
  (hDbad : Module.finrank K U_bad = datum.dBad)
  (θ degTop M_uncov : ℝ) (hdeg_le : degTop ≤ M_uncov)
  (hθ_cov : θ * ((datum.D - datum.dBad : ℕ) : ℝ) ≤
    ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ))
  (huncov_deg : (W_lat.quotient U_cov).arakelovDeg ≤
    ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) * M_uncov)
  (m : ℕ) (U_dual : ℕ → Submodule K (Module.Dual K (U_cov ⧸ U_bad.comap U_cov.subtype)))
  (hmono : ∀ k < m, U_dual k ≤ U_dual (k + 1)) (hUm : U_dual m = ⊤)
  (hcovD : (W_lat.subquotient U_bad U_cov).rank = covDatum.D)
  (htr_nn : ∀ k < m, 0 ≤ covDatum.trStep k)
  (hstep : HasStepLocalTraceBounds (W_lat.subquotient U_bad U_cov).dual covDatum m U_dual)

include hbad_le hD hD_pos hDbad hdeg_le hθ_cov huncov_deg hmono hUm hcovD htr_nn hstep

section BadLocusMainBundle

variable (M_bad : ℝ)
  (hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * M_bad)
  (hcovBad : Module.finrank K (U_dual 0) = covDatum.dBad)
  (hcovGood : covDatum.dBad < covDatum.D)
  (hcovAnchor : Real.log ((W_lat.subquotient U_bad U_cov).dual.subspace (U_dual 0)).covolume ≤
    covDatum.logCov0)
  (hcovDeg : covDatum.collapsedLogCovBound (Module.finrank ℚ K) m -
      (covDatum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ≤
    (covDatum.D : ℝ) * degTop)

include hbad_deg hcovBad hcovGood hcovAnchor hcovDeg

/-- **Main Theorem — Truncated Adelic Lattice Slope Upper Bound with Bad-Locus Defect**:
chains Module 1's dual Gram-trace covolume recursion on `W_lat.subquotient U_bad U_cov` with the
3-stratum decomposition to bound `W_lat.muHat` in terms of `degTop`, covering share `θ`, uncovered
cap `M_uncov`, bad-locus cap `M_bad`, and bad-locus defect `dBad / D`. -/
theorem truncatedAdelicLattice_muHat_upper_of_badLocus :
    W_lat.muHat ≤
      (1 - (datum.dBad : ℝ) / (datum.D : ℝ)) * (θ * degTop + (1 - θ) * M_uncov) +
        ((datum.dBad : ℝ) / (datum.D : ℝ)) * M_bad := by
  have hQ_rk : covDatum.D = Module.finrank K U_cov - datum.dBad := by
    rw [← hcovD, W_lat.rank_subquotient hbad_le, hDbad]
  have hdual := (adelicLattice_dual_arakelovDeg_le_from_localTrace_truncation
    (W_lat.subquotient U_bad U_cov) covDatum m U_dual hmono hUm hcovD hcovBad hcovGood
    hcovAnchor htr_nn hstep).1
  exact truncatedAdelicLattice_muHat_upper_of_stratumCaps W_lat datum U_bad U_cov hbad_le hD
    hD_pos hDbad θ degTop M_uncov M_bad hdeg_le hθ_cov hbad_deg
    (by rw [← hQ_rk]; exact hdual.trans hcovDeg) huncov_deg

/-- Field-normalized slope (`normMuHat = (1 / [K : ℚ]) * muHat`) form of
`truncatedAdelicLattice_muHat_upper_of_badLocus`. -/
theorem truncatedAdelicLattice_normMuHat_upper_of_badLocus :
    W_lat.normMuHat ≤
      (1 / (Module.finrank ℚ K : ℝ)) * badLocusSlopeUpper datum θ degTop M_uncov M_bad := by
  have hmu := truncatedAdelicLattice_muHat_upper_of_badLocus W_lat datum covDatum U_bad U_cov
    hbad_le hD hD_pos hDbad θ degTop M_uncov hdeg_le hθ_cov huncov_deg m U_dual hmono hUm hcovD
    htr_nn hstep M_bad hbad_deg hcovBad hcovGood hcovAnchor hcovDeg
  rw [W_lat.normMuHat_def]; exact mul_le_mul_of_nonneg_left hmu (by positivity)

/-- **Explicit Covolume Lower Bound**: translates `truncatedAdelicLattice_muHat_upper_of_badLocus`
into a lower bound on `Real.log W_lat.covolume` via `arakelovDeg = D/2 * log |Δ_K| - log covol`. -/
theorem truncatedAdelicLattice_logCovolume_lower_of_badLocus :
    (datum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| -
        badLocusSlopeUpper datum θ degTop M_uncov M_bad) ≤
      Real.log W_lat.covolume := by
  have hmu := truncatedAdelicLattice_muHat_upper_of_badLocus W_lat datum covDatum U_bad U_cov
    hbad_le hD hD_pos hDbad θ degTop M_uncov hdeg_le hθ_cov huncov_deg m U_dual hmono hUm hcovD
    htr_nn hstep M_bad hbad_deg hcovBad hcovGood hcovAnchor hcovDeg
  have hmul := mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg W_lat.rank)
  rw [W_lat.rank_mul_muHat (hD.symm ▸ hD_pos), W_lat.arakelovDeg_def, W_lat.chiHat_def, hD] at hmul
  rw [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def]; linarith

end BadLocusMainBundle

/-- **Exponential-Trace Form**: when the covered dual filtration starts at `⊥`
(`covDatum.dBad = 0`, `covDatum.logCov0 = 0`) and has total dual trace
`covDatum.totalTrace m ≤ (dK * covDatum.D) * Real.exp (2 * degTop / dK)`, `1 ≤ |Δ_K|` discharges
the `collapsedLogCovBound` degree hypothesis automatically. -/
theorem truncatedAdelicLattice_muHat_upper_of_expTrace (M_bad : ℝ)
    (hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * M_bad)
    (hU0 : U_dual 0 = ⊥) (hcovBad0 : covDatum.dBad = 0) (hcovLog0 : covDatum.logCov0 = 0)
    (hcovD_pos : 0 < covDatum.D) (htr_pos : 0 < covDatum.totalTrace m)
    (htr_exp : covDatum.totalTrace m ≤
      ((Module.finrank ℚ K * covDatum.D : ℕ) : ℝ) *
        Real.exp (2 * degTop / (Module.finrank ℚ K : ℝ))) :
    W_lat.muHat ≤ badLocusSlopeUpper datum θ degTop M_uncov M_bad := by
  have hU0_rk : Module.finrank K (U_dual 0) = covDatum.dBad := by rw [hU0, finrank_bot, hcovBad0]
  have hanchor : Real.log ((W_lat.subquotient U_bad U_cov).dual.subspace (U_dual 0)).covolume ≤
      covDatum.logCov0 := by
    rw [HermitianLattice.covolume_of_rank_zero _
      (by rw [HermitianLattice.rank_def, hU0_rk, hcovBad0]), Real.log_one, hcovLog0]
  have hdK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hN_pos : (0 : ℝ) < ((Module.finrank ℚ K * covDatum.D : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Module.finrank_pos hcovD_pos)
  have hlog_discr : 0 ≤ Real.log |(NumberField.discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))
  have hlog_tr : Real.log (covDatum.totalTrace m / ((Module.finrank ℚ K * covDatum.D : ℕ) : ℝ)) ≤
      2 * degTop / (Module.finrank ℚ K : ℝ) := by
    rw [← Real.log_exp (2 * degTop / (Module.finrank ℚ K : ℝ))]
    exact Real.log_le_log (div_pos htr_pos hN_pos) ((div_le_iff₀ hN_pos).mpr (by linarith))
  have hcovDeg : covDatum.collapsedLogCovBound (Module.finrank ℚ K) m -
      (covDatum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ≤
      (covDatum.D : ℝ) * degTop := by
    rw [FilteredGramTruncation.collapsedLogCovBound_def, FilteredGramTruncation.goodRank_def,
      hcovBad0, Nat.sub_zero, hcovLog0, zero_add]
    have hmul := mul_le_mul_of_nonneg_left hlog_tr
      (by positivity : (0 : ℝ) ≤ ((Module.finrank ℚ K * covDatum.D : ℕ) : ℝ) / 2)
    have halg : ((Module.finrank ℚ K * covDatum.D : ℕ) : ℝ) / 2 *
        (2 * degTop / (Module.finrank ℚ K : ℝ)) = (covDatum.D : ℝ) * degTop := by
      rw [Nat.cast_mul]; field_simp [hdK_pos.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg covDatum.D) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hlog_discr)]
  exact truncatedAdelicLattice_muHat_upper_of_badLocus W_lat datum covDatum U_bad U_cov hbad_le
    hD hD_pos hDbad θ degTop M_uncov hdeg_le hθ_cov huncov_deg m U_dual hmono hUm hcovD htr_nn
    hstep M_bad hbad_deg hU0_rk (hcovBad0.symm ▸ hcovD_pos) hanchor hcovDeg

/-- **`muMax`-Anchored Form**: discharges the bad-locus degree bound automatically with
`M_bad = W_lat.muMax` via `W_lat.subspace_muHat_le_muMax`. -/
theorem truncatedAdelicLattice_muHat_upper_of_muMax
    (hcovBad : Module.finrank K (U_dual 0) = covDatum.dBad)
    (hcovGood : covDatum.dBad < covDatum.D)
    (hcovAnchor : Real.log ((W_lat.subquotient U_bad U_cov).dual.subspace (U_dual 0)).covolume ≤
      covDatum.logCov0)
    (hcovDeg : covDatum.collapsedLogCovBound (Module.finrank ℚ K) m -
        (covDatum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ≤
      (covDatum.D : ℝ) * degTop) :
    W_lat.muHat ≤ badLocusSlopeUpper datum θ degTop M_uncov W_lat.muMax := by
  have hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * W_lat.muMax := by
    by_cases hbot : U_bad = ⊥
    · have h0 : datum.dBad = 0 := by rw [← hDbad, hbot, finrank_bot]
      rw [HermitianLattice.arakelovDeg_of_rank_zero _
        (by rw [HermitianLattice.rank_def, hDbad, h0]), h0, Nat.cast_zero, zero_mul]
    · have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice W_lat.lattice
      have hpos : 0 < (W_lat.subspace U_bad).rank := by
        rw [HermitianLattice.rank_def]; exact Submodule.one_le_finrank_iff.mpr hbot
      have hmul := mul_le_mul_of_nonneg_left (W_lat.subspace_muHat_le_muMax hbot)
        (Nat.cast_nonneg (W_lat.subspace U_bad).rank)
      rwa [(W_lat.subspace U_bad).rank_mul_muHat hpos, HermitianLattice.rank_def, hDbad] at hmul
  exact truncatedAdelicLattice_muHat_upper_of_badLocus W_lat datum covDatum U_bad U_cov hbad_le
    hD hD_pos hDbad θ degTop M_uncov hdeg_le hθ_cov huncov_deg m U_dual hmono hUm hcovD htr_nn
    hstep W_lat.muMax hbad_deg hcovBad hcovGood hcovAnchor hcovDeg

end BadLocusShared

/-- **Full-Covering Zero-Bad-Locus Specialization**: reduces directly to `W_lat.muHat ≤ degTop`. -/
theorem truncatedAdelicLattice_muHat_upper_of_fullCover_zeroBad
    (W_lat : HermitianLattice K W) (covDatum : FilteredGramTruncationDatum)
    (hD : W_lat.rank = covDatum.D) (hD_pos : 0 < covDatum.D) (degTop : ℝ)
    (m : ℕ) (U_dual : ℕ → Submodule K (Module.Dual K W))
    (hmono : ∀ k < m, U_dual k ≤ U_dual (k + 1)) (hUm : U_dual m = ⊤)
    (hcovBad : Module.finrank K (U_dual 0) = covDatum.dBad)
    (hcovGood : covDatum.dBad < covDatum.D)
    (hcovAnchor : Real.log (W_lat.dual.subspace (U_dual 0)).covolume ≤ covDatum.logCov0)
    (htr_nn : ∀ k < m, 0 ≤ covDatum.trStep k)
    (hstep : HasStepLocalTraceBounds W_lat.dual covDatum m U_dual)
    (hcovDeg : covDatum.collapsedLogCovBound (Module.finrank ℚ K) m -
        (covDatum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ≤
      (covDatum.D : ℝ) * degTop) :
    W_lat.muHat ≤ degTop := by
  have hdeg := (adelicLattice_dual_arakelovDeg_le_from_localTrace_truncation W_lat covDatum m
    U_dual hmono hUm hD hcovBad hcovGood hcovAnchor htr_nn hstep).1.trans hcovDeg
  rw [W_lat.muHat_def, hD, div_le_iff₀ (Nat.cast_pos.mpr hD_pos)]; linarith

/-! ### Section 3: Jet-Filtration `R ^ (1 / t)` and Dual Whitened-Frame Truncation Bounds -/

/-- **Bost–Faltings–Bertrand Jet-Filtration Slope Upper Bound with Bad-Locus Defect**:
combines a `T`-step Bost jet filtration on `W_lat.subquotient U_bad U_cov` obeying Hilbert–Samuel
jet capacities `jetHomogeneousDim m₀ t i` and linear Bost evaluation slopes `≤ β - α_pos * i`
with `AbelJetSummation.bost_linear_jet_sum_le_rpow` and the 3-stratum bad-locus decomposition. -/
theorem truncatedAdelicLattice_muHat_upper_of_jetFiltration
    (W_lat : HermitianLattice K W) (datum : FilteredGramTruncationDatum)
    (U_bad U_cov : Submodule K W) (hbad_le : U_bad ≤ U_cov)
    (hD : W_lat.rank = datum.D) (hD_pos : 0 < datum.D)
    (hDbad : Module.finrank K U_bad = datum.dBad)
    (θ M_uncov M_bad β α_pos : ℝ) (hα : 0 ≤ α_pos)
    (hθ_cov : θ * ((datum.D - datum.dBad : ℕ) : ℝ) ≤
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ))
    (hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * M_bad)
    (huncov_deg : (W_lat.quotient U_cov).arakelovDeg ≤
      ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) * M_uncov)
    (T m₀ t : ℕ) (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t)
    (hcov_ge : m₀ ≤ Module.finrank K U_cov - datum.dBad)
    (F : ℕ → Submodule K (U_cov ⧸ U_bad.comap U_cov.subtype))
    (hFmono : ∀ i < T, F i ≤ F (i + 1)) (hF0 : F 0 = ⊥) (hFT : F T = ⊤)
    (hcap : ∀ i, Module.finrank K (F (i + 1)) - Module.finrank K (F i) ≤
      jetHomogeneousDim m₀ t i)
    (hbost : ∀ i < T, ∃ (Ti : Type) (_ : AddCommGroup Ti) (_ : Module K Ti)
        (_ : Module (𝓞 K) Ti) (_ : IsScalarTower (𝓞 K) K Ti)
        (ET : HermitianLattice K Ti)
        (φ : (F (i + 1) ⧸ (F i).comap (F (i + 1)).subtype) →ₗ[K] Ti)
        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
        Function.Injective φ ∧
        (∀ x ∈ ((W_lat.subquotient U_bad U_cov).subquotient (F i) (F (i + 1))).lattice,
          φ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • ET.lattice) ∧
        ET.muMax + ((W_lat.subquotient U_bad U_cov).subquotient (F i) (F (i + 1))).arakelovHeight
          ET φ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
          β - α_pos * (i : ℝ))
    (hdeg_le : β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) *
        (((((Nat.factorial t : ℝ) * ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ)) /
          (m₀ : ℝ)) ^ (1 / (t : ℝ))) - ((t : ℝ) + 1)) ≤ M_uncov) :
    W_lat.muHat ≤
      badLocusSlopeUpper datum θ
        (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) *
          (((((Nat.factorial t : ℝ) * ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ)) /
            (m₀ : ℝ)) ^ (1 / (t : ℝ))) - ((t : ℝ) + 1)))
        M_uncov M_bad := by
  set Q := W_lat.subquotient U_bad U_cov
  have _ : FiniteDimensional K (U_cov ⧸ U_bad.comap U_cov.subtype) :=
    Module.Finite.of_isFullLattice Q.lattice
  have hQ_rk : Q.rank = Module.finrank K U_cov - datum.dBad := by
    rw [W_lat.rank_subquotient hbad_le, hDbad]
  have hF0_rk : Module.finrank K (F 0) = 0 := by rw [hF0, finrank_bot]
  have hanchor : (Q.subspace (F 0)).arakelovDeg ≤ (Module.finrank K (F 0) : ℝ) * 0 := by
    rw [HermitianLattice.arakelovDeg_of_rank_zero _ (by rw [HermitianLattice.rank_def, hF0_rk]),
      hF0_rk, Nat.cast_zero, zero_mul]
  have hdegQ := adelicLattice_bostFiltered_arakelovDeg_upper Q T F 0 (fun i ↦ β - α_pos * (i : ℝ))
    hFmono hFT hanchor hbost
  rw [hF0_rk, Nat.cast_zero, zero_mul, zero_add] at hdegQ
  let r : ℕ → ℝ := fun i ↦ ((Module.finrank K (F (i + 1)) - Module.finrank K (F i) : ℕ) : ℝ)
  have hsum_nat : ∑ i ∈ Finset.range T, (Module.finrank K (F (i + 1)) - Module.finrank K (F i)) =
      Module.finrank K U_cov - datum.dBad := by
    have htele : ∀ n ≤ T, ∑ i ∈ Finset.range n,
        (Module.finrank K (F (i + 1)) - Module.finrank K (F i)) = Module.finrank K (F n) := by
      intro n hn; induction n with
      | zero => simp [hF0_rk]
      | succ n ih =>
        have h1 := Submodule.finrank_mono (hFmono n (by omega))
        rw [Finset.sum_range_succ, ih (by omega)]; omega
    rw [htele T le_rfl, hFT, finrank_top, ← Q.rank_def, hQ_rk]
  have hsum_r : ∑ i ∈ Finset.range T, r i = ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) := by
    dsimp only [r]; rw [← Nat.cast_sum, hsum_nat]
  have hR_ge : (m₀ : ℝ) ≤ ∑ i ∈ Finset.range T, r i := by rw [hsum_r]; exact_mod_cast hcov_ge
  have hR_pos' : (0 : ℝ) < ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) :=
    hsum_r ▸ lt_of_lt_of_le (by exact_mod_cast hm₀) hR_ge
  have hjet := bost_linear_jet_sum_le_rpow (r := r) (μ_step := fun i ↦ β - α_pos * (i : ℝ))
    T hm₀ ht (fun _ ↦ Nat.cast_nonneg _) (fun i ↦ by dsimp only [r]; exact_mod_cast hcap i)
    (fun _ _ ↦ le_rfl) hα hR_ge
  rw [hsum_r] at hjet
  have hsum_le : ∑ i ∈ Finset.range T, r i * (β - α_pos * (i : ℝ)) ≤
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ) *
        (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) *
          (((((Nat.factorial t : ℝ) * ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ)) /
            (m₀ : ℝ)) ^ (1 / (t : ℝ))) - ((t : ℝ) + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hjet hR_pos'.le
    rw [← mul_assoc, mul_one_div_cancel hR_pos'.ne', one_mul] at hmul; exact hmul
  exact truncatedAdelicLattice_muHat_upper_of_stratumCaps W_lat datum U_bad U_cov hbad_le hD
    hD_pos hDbad θ _ M_uncov M_bad hdeg_le hθ_cov hbad_deg (hdegQ.trans hsum_le) huncov_deg

/-- **Dual Whitened-Frame Bad-Locus Slope Upper Bound (Real Place)**: applies
`hermitian_whitened_frame_bost_slope_loss_of_isReal` on `Q_cov.dual` and dualizes via
`Q_cov.arakelovDeg_dual` to bound `W_lat.muHat` with bad-locus defect `dBad / D`. -/
theorem truncatedAdelicLattice_muHat_upper_of_dualWhitenedFrame_isReal
    (W_lat : HermitianLattice K W) (datum : FilteredGramTruncationDatum)
    (U_bad U_cov : Submodule K W) (hbad_le : U_bad ≤ U_cov)
    (hD : W_lat.rank = datum.D) (hD_pos : 0 < datum.D)
    (hDbad : Module.finrank K U_bad = datum.dBad)
    (hcov_pos : 0 < Module.finrank K U_cov - datum.dBad) (θ M_uncov M_bad : ℝ)
    (hθ_cov : θ * ((datum.D - datum.dBad : ℕ) : ℝ) ≤
      ((Module.finrank K U_cov - datum.dBad : ℕ) : ℝ))
    (hbad_deg : (W_lat.subspace U_bad).arakelovDeg ≤ (datum.dBad : ℝ) * M_bad)
    (huncov_deg : (W_lat.quotient U_cov).arakelovDeg ≤
      ((datum.D - Module.finrank K U_cov : ℕ) : ℝ) * M_uncov)
    {ι : Type*} [Fintype ι] {Vi : ι → Type*} [∀ i, AddCommGroup (Vi i)] [∀ i, Module K (Vi i)]
    [∀ i, Module (𝓞 K) (Vi i)] [∀ i, IsScalarTower (𝓞 K) K (Vi i)]
    (Ei : ∀ i, HermitianLattice K (Vi i))
    (B : ∀ i, Vi i →ₗ[K] Module.Dual K (U_cov ⧸ U_bad.comap U_cov.subtype))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ i, ∀ v ∈ (Ei i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
        (W_lat.subquotient U_bad U_cov).dual.lattice)
    (h : ι → ℝ) (hh : ∀ i, (Ei i).arakelovHeight (W_lat.subquotient U_bad U_cov).dual (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (s u_cap H : ℝ) (hR : 0 < ∑ i : ι, ((Ei i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((Ei i).rank : ℝ) * ((Ei i).muHat - h i)) /
      (∑ i : ι, ((Ei i).rank : ℝ)))
    (hcap : ∀ i, 0 < (Ei i).rank → (Ei i).muMax - h i ≤ u_cap)
    (hH : (W_lat.subquotient U_bad U_cov).dual.slopeHorizon s ≤ H)
    (w : {w : InfinitePlace K // w.IsReal}) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (η : ℝ) (hη0 : 0 ≤ η)
    (hframe : let Q := W_lat.subquotient U_bad U_cov
      let _ : Module.Finite K (Module.Dual K (U_cov ⧸ U_bad.comap U_cov.subtype)) :=
        Module.Finite.of_isFullLattice Q.dual.lattice
      let _ (i) : Module.Finite K (Vi i) := Module.Finite.of_isFullLattice (Ei i).lattice
      let T := fun i ↦ ((Ei i).realFiberCLM Q.dual (B i) w).toLinearMap
      (∀ i, Function.Injective (T i)) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
        (Q.dual.metric.quotientRealSub (Q.dual.hnHorizonSubspace s τ) w) ≤ δ) ∧
      gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2)
    (hdeg_le : -(s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0) ≤ M_uncov) :
    W_lat.muHat ≤
      badLocusSlopeUpper datum θ (-(s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0))
        M_uncov M_bad := by
  set Q := W_lat.subquotient U_bad U_cov
  have _ : FiniteDimensional K (U_cov ⧸ U_bad.comap U_cov.subtype) :=
    Module.Finite.of_isFullLattice Q.lattice
  have hQ_rk : Q.rank = Module.finrank K U_cov - datum.dBad := by
    rw [W_lat.rank_subquotient hbad_le, hDbad]
  have hQd_rk : Q.dual.rank = Module.finrank K U_cov - datum.dBad := by
    rw [HermitianLattice.rank_def, Subspace.dual_finrank_eq, ← Q.rank_def, hQ_rk]
  have hdual_mu := hermitian_whitened_frame_bost_slope_loss_of_isReal Ei Q.dual B I hint h hh s
    u_cap H (hQd_rk.symm ▸ hcov_pos) hR hmean hcap hH w δ hδ0 hδ1 η hη0 hframe
  have hmul := mul_le_mul_of_nonneg_left hdual_mu (Nat.cast_nonneg Q.dual.rank)
  rw [Q.dual.rank_mul_muHat (hQd_rk.symm ▸ hcov_pos), Q.arakelovDeg_dual, hQd_rk] at hmul
  exact truncatedAdelicLattice_muHat_upper_of_stratumCaps W_lat datum U_bad U_cov hbad_le hD
    hD_pos hDbad θ (-(s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0)) M_uncov M_bad
    hdeg_le hθ_cov hbad_deg (by linarith) huncov_deg

end TruncatedLatticeBounds

/-! ### Section 4: Concrete Closed Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

private def botTopFilt (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ℕ → Submodule K V
  | 0 => ⊥
  | _ => ⊤

private lemma norm_cast_ambientArchSpace {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) : ‖cast (congrArg ambientArchSpace h) z‖ = ‖z‖ := by subst h; rfl

private lemma core_inner_zero_left {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (y : F) : c.inner 0 y = 0 := by
  have h := c.add_left 0 0 y; rw [zero_add] at h; exact left_eq_add.mp h

private lemma innerProductCore_ext_mod2 {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) : c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x); subst hfn; rfl

private lemma rat_not_isComplex_mod2 (w : {w : InfinitePlace ℚ // w.IsComplex}) : False := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hw_le := Finset.single_le_sum (f := fun u : InfinitePlace ℚ ↦ u.mult)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w.1)
  have hm := InfinitePlace.mult_isComplex w; omega

private lemma linearIndependent_fin_one_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module (𝓞 ℚ) V] [IsScalarTower (𝓞 ℚ) ℚ V] (Q : HermitianLattice ℚ V) (n : ℕ) (hn : n = 1)
    (v : V) (hv : v ≠ 0) : LinearIndependent ℝ (fun _ : Fin n ↦ Q.archEmbed v) := by
  subst hn; rw [linearIndependent_iff']; intro s g hsum j hj
  rw [show s = {j} by ext a; simp [Subsingleton.elim a j, hj], Finset.sum_singleton,
    smul_eq_zero] at hsum
  exact hsum.resolve_right fun h0 ↦ hv (Q.archEmbed_injective (h0.trans (map_zero _).symm))

private lemma hasStepLocalTrace_botTop_rat {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module (𝓞 ℚ) V] [IsScalarTower (𝓞 ℚ) ℚ V] (E : HermitianLattice ℚ V) (hrk : E.rank = 1)
    (f : V) (hf_mem : f ∈ E.lattice) (hf_ne : f ≠ 0) (datum : FilteredGramTruncationDatum)
    (htr : E.globalNormSq f ≤ datum.trStep 0) :
    HasStepLocalTraceBounds E datum 1 (botTopFilt ℚ V) := fun k hk _ ↦ by
  interval_cases k; have _ : FiniteDimensional ℚ V := Module.Finite.of_isFullLattice E.lattice
  have hsub_rk : (E.subquotient (botTopFilt ℚ V 0) (botTopFilt ℚ V 1)).rank = 1 := by
    rw [E.rank_subquotient (show botTopFilt ℚ V 0 ≤ botTopFilt ℚ V 1 from bot_le)]
    change Module.finrank ℚ (⊤ : Submodule ℚ V) - Module.finrank ℚ (⊥ : Submodule ℚ V) = 1
    rw [finrank_top, finrank_bot, ← E.rank_def, hrk]
  have hdim : Module.finrank ℚ ℚ * (E.subquotient (botTopFilt ℚ V 0) (botTopFilt ℚ V 1)).rank =
      1 := by rw [Module.finrank_self, hsub_rk]
  let wf : botTopFilt ℚ V 1 := ⟨f, trivial⟩
  let qf := ((botTopFilt ℚ V 0).comap (botTopFilt ℚ V 1).subtype).mkQ wf
  refine ⟨fun _ ↦ qf, fun _ ↦ (HermitianLattice.mem_quotient_lattice _ _ _).mpr
    ⟨wf, (HermitianLattice.mem_subspace_lattice E (botTopFilt ℚ V 1) _).mpr hf_mem, rfl⟩,
    linearIndependent_fin_one_rat _ _ hdim qf (fun h0 ↦ hf_ne ((Submodule.mem_bot ℚ).mp
      ((Submodule.Quotient.mk_eq_zero ((botTopFilt ℚ V 0).comap
        (botTopFilt ℚ V 1).subtype)).mp h0))), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, one_smul]
  exact (E.globalNormSq_subquotient_le (botTopFilt ℚ V 0) (botTopFilt ℚ V 1) wf).trans htr

private lemma dual_globalNormSq_mul_rat_rankOne {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module (𝓞 ℚ) V] [IsScalarTower (𝓞 ℚ) ℚ V] (Q : HermitianLattice ℚ V) (hrk : Q.rank = 1)
    (v : V) (hv : v ≠ 0) (f : Module.Dual ℚ V) :
    Q.dual.globalNormSq f * Q.globalNormSq v = (f v : ℝ) ^ 2 := by
  have _ : FiniteDimensional ℚ V := Module.Finite.of_isFullLattice Q.lattice
  have hdim : Module.finrank ℝ (ambientArchSpace Q.metric) = 1 := by
    rw [Q.finrank_ambientArchSpace, Module.finrank_self, hrk, mul_one]
  set x := Q.archEmbed v
  set y := HermitianMetric.dualArchIsometry Q.metric
    (cast (congrArg ambientArchSpace Q.dual_metric) (Q.dual.archEmbed f))
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (Q.archEmbed_injective (h0.trans (map_zero _).symm))
  have hspan_top : Submodule.span ℝ ({x} : Set (ambientArchSpace Q.metric)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hx_ne, hdim])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top (x := y))
  have hinner : inner ℝ x y = (f v : ℝ) := by
    have htr := Q.inner_archEmbed_dualArchIsometry v f; dsimp only at htr
    have htr_id : Algebra.trace ℚ ℚ (f v) = f v := by
      rw [Algebra.trace_apply, show Algebra.lmul ℚ ℚ (f v) = (f v) • LinearMap.id from
        LinearMap.ext fun z ↦ rfl, map_smul, LinearMap.trace_id, Module.finrank_self,
        Nat.cast_one, smul_eq_mul, mul_one]
    rwa [htr_id] at htr
  have hinner_c : inner ℝ x y = c * ‖x‖ ^ 2 := by
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq]
  have hy_norm : ‖y‖ ^ 2 = Q.dual.globalNormSq f := by
    dsimp only [y]; rw [(HermitianMetric.dualArchIsometry Q.metric).norm_map,
      norm_cast_ambientArchSpace Q.dual_metric, Q.dual.norm_archEmbed_sq]
  have hy_c : ‖y‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    rw [← hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← hy_norm, ← Q.norm_archEmbed_sq v, hy_c, ← hinner, hinner_c]; ring

private lemma arakelovDeg_quotient_top {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) : (E.quotient ⊤).arakelovDeg = 0 :=
  HermitianLattice.arakelovDeg_of_rank_zero _ (by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K V)
    rw [finrank_top] at h; rw [HermitianLattice.rank_def]; omega)

private lemma orthSum_subspace_inl_deg {K V₁ V₂ : Type*} [Field K] [NumberField K]
    [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    ((E₁.orthSum E₂).subspace (LinearMap.range (LinearMap.inl K V₁ V₂))).arakelovDeg =
      E₁.arakelovDeg := by
  let U₁ : Submodule K (V₁ × V₂) := LinearMap.range (LinearMap.inl K V₁ V₂)
  let e1 : V₁ ≃ₗ[K] U₁ :=
    { toFun := fun a ↦ ⟨(a, 0), a, rfl⟩, invFun := fun u ↦ u.1.1,
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, a, ha⟩ ↦ by ext <;> simp [← ha] }
  have hp : ∀ {𝕜 : Type} [RCLike 𝕜] (φ : K →+* 𝕜) (z : PlaceFiber φ V₁),
      placeFiberProd φ (placeFiberMap φ U₁.subtype (placeFiberEquiv φ e1 z)) = (z, 0) :=
    fun φ z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r a =>
        rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberProd_tmul]
        exact Prod.ext rfl (TensorProduct.tmul_zero _ _)
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, Prod.mk_add_mk, add_zero]
  have h1_eq : ((E₁.orthSum E₂).subspace U₁).comapEquiv e1 = E₁ := by
    ext1
    · ext a
      rw [HermitianLattice.comapEquiv_lattice, Submodule.mem_comap,
        HermitianLattice.mem_subspace_lattice, HermitianLattice.orthSum_lattice]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Submodule.zero_mem _⟩⟩
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext_mod2 <;> intro x y
      · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
          HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
          HermitianLattice.orthSum_metric, HermitianMetric.orthSum_realCore_inner,
          hp _ x, hp _ y, core_inner_zero_left, add_zero]
      · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner,
          HermitianLattice.subspace_metric, HermitianMetric.subspace_complexCore_inner,
          HermitianLattice.orthSum_metric, HermitianMetric.orthSum_complexCore_inner,
          hp _ x, hp _ y, core_inner_zero_left, add_zero]
  rw [← HermitianLattice.arakelovDeg_comapEquiv _ e1, h1_eq]

private lemma rat_ozSum_param_subspace_deg (l₁ l₂ l₃ : ℝ) :
    let W_lat := (ozBundle l₁).orthSum ((ozBundle l₂).orthSum (ozBundle l₃))
    let U₁ : Submodule ℚ (ℚ × (ℚ × ℚ)) := LinearMap.range (LinearMap.inl ℚ ℚ (ℚ × ℚ))
    let U₂ : Submodule ℚ (ℚ × (ℚ × ℚ)) :=
      LinearMap.ker ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
    U₁ ≤ U₂ ∧ Module.finrank ℚ U₁ = 1 ∧ Module.finrank ℚ U₂ = 2 ∧
      (W_lat.subspace U₁).arakelovDeg = l₁ ∧ (W_lat.subspace U₂).arakelovDeg = l₁ + l₂ ∧
      W_lat.arakelovDeg = l₁ + l₂ + l₃ ∧ W_lat.rank = 3 := by
  intro W_lat U₁ U₂
  let e2 : (ℚ × ℚ) ≃ₗ[ℚ] U₂ :=
    { toFun := fun p ↦ ⟨(p.1, (p.2, 0)), rfl⟩, invFun := fun u ↦ (u.1.1, u.1.2.1),
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨a, b, c⟩, hc⟩ ↦ by have hc0 : c = 0 := hc; subst hc0; rfl }
  have h2_eq : (W_lat.subspace U₂).comapEquiv e2 = (ozBundle l₁).orthSum (ozBundle l₂) := by
    ext1
    · ext p
      rw [HermitianLattice.comapEquiv_lattice, Submodule.mem_comap,
        HermitianLattice.mem_subspace_lattice, HermitianLattice.orthSum_lattice,
        HermitianLattice.orthSum_lattice, HermitianLattice.orthSum_lattice]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Submodule.zero_mem _⟩⟩
    · apply HermitianMetric.ext <;> funext w
      · apply innerProductCore_ext_mod2; intro x y
        rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
          HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
          HermitianLattice.orthSum_metric, HermitianMetric.orthSum_realCore_inner,
          HermitianLattice.orthSum_metric, HermitianMetric.orthSum_realCore_inner,
          HermitianLattice.orthSum_metric, HermitianMetric.orthSum_realCore_inner]
        let φ := w.1.embedding_of_isReal w.2
        have hp : ∀ z : PlaceFiber φ (ℚ × ℚ),
            (placeFiberProd φ (placeFiberMap φ U₂.subtype (placeFiberEquiv φ e2 z))).1 =
              (placeFiberProd φ z).1 ∧
            placeFiberProd φ
                (placeFiberProd φ (placeFiberMap φ U₂.subtype (placeFiberEquiv φ e2 z))).2 =
              ((placeFiberProd φ z).2, 0) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul r p =>
            rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberProd_tmul, placeFiberProd_tmul,
              placeFiberProd_tmul]
            exact ⟨rfl, Prod.ext rfl (TensorProduct.tmul_zero _ _)⟩
          | add u v hu hv =>
            refine ⟨by rw [map_add, map_add, map_add, map_add, Prod.fst_add, Prod.fst_add, hu.1,
              hv.1], by rw [map_add, map_add, map_add, map_add, Prod.snd_add, map_add, hu.2, hv.2,
              Prod.mk_add_mk, Prod.snd_add, add_zero]⟩
        rw [(hp x).1, (hp y).1, (hp x).2, (hp y).2, core_inner_zero_left, add_zero]
      · exact (rat_not_isComplex_mod2 w).elim
  exact ⟨by rintro _ ⟨a, rfl⟩; rfl,
    by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self],
    by rw [← e2.finrank_eq, Module.finrank_prod, Module.finrank_self],
    by rw [orthSum_subspace_inl_deg, arakelovDeg_ozBundle],
    by rw [← HermitianLattice.arakelovDeg_comapEquiv _ e2, h2_eq,
      HermitianLattice.arakelovDeg_orthSum, arakelovDeg_ozBundle, arakelovDeg_ozBundle],
    by rw [HermitianLattice.arakelovDeg_orthSum, HermitianLattice.arakelovDeg_orthSum,
      arakelovDeg_ozBundle, arakelovDeg_ozBundle, arakelovDeg_ozBundle]; ring,
    by rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self]⟩

/-- **Ground Realization 1 (Closed `0`-Binder Rank-3 Truncated Section Lattice over `ℚ`, Exact
Attainment)**: directly instantiates `truncatedAdelicLattice_muHat_upper_of_badLocus` (via
`truncatedAdelicLattice_muHat_upper_of_expTrace`) on `ozBundle 2 ⊕ ozBundle (-1) ⊕ ozBundle 0`
(`D = 3`, `dBad = 1`, `D_cov = 1`, `θ = 1/2`, `degTop = -1`, `M_uncov = 0`, `M_bad = 2`) with an
explicit dual integral frame on `Q_cov.dual`, attaining exact equality `W_lat.muHat = 1 / 3`. -/
theorem truncatedAdelicLattice_rat_rankThree_tight :
    let W_lat := (ozBundle 2).orthSum ((ozBundle (-1)).orthSum (ozBundle 0))
    let datum : FilteredGramTruncationDatum :=
      { D := 3, dBad := 1, trStep := fun _ ↦ Real.exp (-2), logCov0 := 0 }
    W_lat.rank = 3 ∧ datum.badDefect = 1 / 3 ∧ W_lat.muHat = 1 / 3 ∧
      badLocusSlopeUpper datum (1 / 2) (-1) 0 2 = 1 / 3 ∧
      W_lat.muHat ≤ badLocusSlopeUpper datum (1 / 2) (-1) 0 2 := by
  intro W_lat datum
  let U_bad : Submodule ℚ (ℚ × (ℚ × ℚ)) := LinearMap.range (LinearMap.inl ℚ ℚ (ℚ × ℚ))
  let U_cov : Submodule ℚ (ℚ × (ℚ × ℚ)) :=
    LinearMap.ker ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
  obtain ⟨hle, hbad_rk, hcov_rk, hdeg_bad, hdeg_cov, hdeg_W, hrk_W⟩ :=
    rat_ozSum_param_subspace_deg 2 (-1) 0
  norm_num at hdeg_cov hdeg_W
  set Q := W_lat.subquotient U_bad U_cov
  have hQ_rk : Q.rank = 1 := by rw [W_lat.rank_subquotient hle, hcov_rk, hbad_rk]
  have hQ_deg : Q.arakelovDeg = -1 := by
    linarith [W_lat.arakelovDeg_subspace_eq_add_subquotient hle]
  have huncov_deg : (W_lat.quotient U_cov).arakelovDeg = 0 := by
    linarith [W_lat.arakelovDeg_add U_cov]
  let w1 : U_cov := ⟨(0, (1, 0)), rfl⟩
  let q1 : U_cov ⧸ U_bad.comap U_cov.subtype := (U_bad.comap U_cov.subtype).mkQ w1
  have hq1_ne : q1 ≠ 0 := fun h0 ↦ by
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
    have h2 := congrArg (fun p : ℚ × (ℚ × ℚ) ↦ p.2.1) ha; simp [w1] at h2
  have hq1_mem : q1 ∈ Q.lattice := (HermitianLattice.mem_quotient_lattice _ _ _).mpr ⟨w1,
    (HermitianLattice.mem_subspace_lattice _ _ _).mpr (by
      rw [HermitianLattice.orthSum_lattice, HermitianLattice.orthSum_lattice]
      exact ⟨Submodule.zero_mem _, (mem_ozBundle_lattice (-1) 1).mpr ⟨1, by simp⟩,
        Submodule.zero_mem _⟩), rfl⟩
  let f1 : Module.Dual ℚ (U_cov ⧸ U_bad.comap U_cov.subtype) :=
    (U_bad.comap U_cov.subtype).liftQ
      (((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))).comp U_cov.subtype)
      (fun u hu ↦ by rcases hu with ⟨a, ha⟩; change (U_cov.subtype u).2.1 = 0; rw [← ha]; rfl)
  have hf1_mem : f1 ∈ Q.dual.lattice := (HermitianLattice.mem_dual_lattice _ _).mpr fun x hx ↦ by
    rcases (HermitianLattice.mem_quotient_lattice _ _ _).mp hx with ⟨u, hu, rfl⟩
    rw [HermitianLattice.mem_subspace_lattice, HermitianLattice.orthSum_lattice,
      HermitianLattice.orthSum_lattice] at hu
    obtain ⟨n, hn⟩ := (mem_ozBundle_lattice (-1) u.1.2.1).mp hu.2.1
    exact ⟨(n : 𝓞 ℚ), by change algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) = u.1.2.1; rw [map_intCast, hn]⟩
  have hQ_norm_ge : Real.exp 2 ≤ Q.globalNormSq q1 := by
    have hdim1 : Module.finrank ℚ ℚ * Q.rank = 1 := by rw [Module.finrank_self, hQ_rk]
    have hbd := Q.log_covolume_le_of_integralFrame_trace (by omega)
      (fun _ : Fin (Module.finrank ℚ ℚ * Q.rank) ↦ q1) (fun _ ↦ hq1_mem)
      (linearIndependent_fin_one_rat Q _ hdim1 q1 hq1_ne) (T := Q.globalNormSq q1)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim1, one_smul])
    rw [hdim1, Nat.cast_one, div_one] at hbd
    have hcov_log : Real.log Q.covolume = 1 := by
      have hdeg := Q.arakelovDeg_def
      rw [Q.chiHat_def, hQ_rk, NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one] at hdeg
      linarith
    have hpos : 0 < Q.globalNormSq q1 := lt_of_le_of_ne (Q.globalNormSq_nonneg _)
      (Ne.symm (mt (Q.globalNormSq_eq_zero_iff _).mp hq1_ne))
    exact (Real.log_le_log_iff (Real.exp_pos 2) hpos).mp (by rw [Real.log_exp]; linarith)
  have hf1_norm : Q.dual.globalNormSq f1 ≤ Real.exp (-2) := by
    have hprod := dual_globalNormSq_mul_rat_rankOne Q hQ_rk q1 hq1_ne f1
    rw [show f1 q1 = 1 from rfl, Rat.cast_one, one_pow] at hprod
    rw [eq_inv_of_mul_eq_one_left hprod, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 2) hQ_norm_ge
  let covDatum : FilteredGramTruncationDatum :=
    { D := 1, dBad := 0, trStep := fun _ ↦ Real.exp (-2), logCov0 := 0 }
  have hQd_rk : Q.dual.rank = 1 := by
    have _ : FiniteDimensional ℚ (U_cov ⧸ U_bad.comap U_cov.subtype) :=
      Module.Finite.of_isFullLattice Q.lattice
    rw [HermitianLattice.rank_def, Subspace.dual_finrank_eq, ← Q.rank_def, hQ_rk]
  have hmain := truncatedAdelicLattice_muHat_upper_of_expTrace W_lat datum covDatum U_bad U_cov
    hle hrk_W (by decide) hbad_rk (1 / 2) (-1) 0 (by norm_num) (by rw [hcov_rk]; norm_num [datum])
    (by rw [huncov_deg]; norm_num) 1 (botTopFilt ℚ _)
    (fun k hk ↦ by interval_cases k; exact bot_le) rfl hQ_rk
    (fun k hk ↦ by interval_cases k; exact (Real.exp_pos (-2)).le)
    (hasStepLocalTrace_botTop_rat Q.dual hQd_rk f1 hf1_mem
      (fun h0 ↦ one_ne_zero (by rw [← show f1 q1 = 1 from rfl, h0]; rfl)) covDatum hf1_norm)
    2 (by rw [hdeg_bad]; norm_num [datum]) rfl rfl rfl (by decide)
    (by rw [FilteredGramTruncation.totalTrace_def, Finset.sum_range_one]; exact Real.exp_pos (-2))
    (by rw [FilteredGramTruncation.totalTrace_def, Finset.sum_range_one, Module.finrank_self]
        dsimp only [covDatum]; norm_num)
  exact ⟨hrk_W, by simp [FilteredGramTruncation.badDefect_def, datum],
    by rw [W_lat.muHat_def, hdeg_W, hrk_W]; norm_num,
    by simp only [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, datum]; norm_num, hmain⟩

private abbrev gaussianI : CyclotomicField 4 ℚ :=
  (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ)

private lemma gaussian_finrank_two : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide

private lemma gaussian_sqrtd_sq_mod2 : gaussianI ^ 2 = -1 := by
  have h0 := congrArg (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ))
    gaussianIntEquivCyclotomicFour_sqrtd_sq
  rwa [map_pow, map_neg, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h0

private lemma gaussian_place_props (w : InfinitePlace (CyclotomicField 4 ℚ)) :
    w.IsComplex ∧ (w.embedding gaussianI).re = 0 ∧ (w.embedding gaussianI).im ^ 2 = 1 ∧
      ‖w.embedding gaussianI‖ = 1 := by
  have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp fun hw ↦ by
    have hsq : w.embedding_of_isReal hw gaussianI ^ 2 = -1 := by
      rw [← map_pow, gaussian_sqrtd_sq_mod2, map_neg, map_one]
    nlinarith [sq_nonneg (w.embedding_of_isReal hw gaussianI)]
  have hsq : w.embedding gaussianI ^ 2 = -1 := by
    rw [← map_pow, gaussian_sqrtd_sq_mod2, map_neg, map_one]
  have hre := congrArg Complex.re hsq; have him := congrArg Complex.im hsq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im, neg_zero] at hre him
  have hre0 : (w.embedding gaussianI).re = 0 := by nlinarith
  have hn2 : ‖w.embedding gaussianI‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre0]; nlinarith
  exact ⟨hc, hre0, by nlinarith, by nlinarith [norm_nonneg (w.embedding gaussianI)]⟩

private lemma gaussian_trace_one_and_ζ :
    Algebra.trace ℚ (CyclotomicField 4 ℚ) 1 = 2 ∧
      Algebra.trace ℚ (CyclotomicField 4 ℚ) gaussianI = 0 := by
  set K := CyclotomicField 4 ℚ
  have hli : LinearIndependent ℚ ![((1 : K)), gaussianI] := by
    rw [Fintype.linearIndependent_iff]; intro g hsum; rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hsum
    obtain ⟨w0⟩ := Finset.univ_nonempty (α := InfinitePlace K)
    have h0 := congrArg w0.embedding hsum
    have hrat : ∀ q : ℚ, w0.embedding (algebraMap ℚ K q) = (q : ℂ) := fun q ↦ by
      rw [show algebraMap ℚ K q = (q : K) from rfl, map_ratCast]
    rw [map_add, map_mul, map_zero, hrat, hrat] at h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ratCast_re,
      zero_mul, add_zero, Complex.zero_im] at him
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right
      fun hz ↦ by have h2 := (gaussian_place_props w0).2.2.1; rw [hz] at h2; norm_num at h2)
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at h0
      exact Rat.cast_eq_zero.mp (congrArg Complex.re h0)
    intro j; fin_cases j <;> assumption
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [Fintype.card_fin, gaussian_finrank_two]
  let b : Module.Basis (Fin 2) ℚ K := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = 1 := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 0
  have hb1 : b 1 = gaussianI := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 1
  refine ⟨by rw [Algebra.trace_apply, show Algebra.lmul ℚ K 1 = LinearMap.id from
      LinearMap.ext fun z ↦ one_mul z, LinearMap.trace_id, gaussian_finrank_two]; norm_num, ?_⟩
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr (gaussianI * b 0) 0 + b.repr (gaussianI * b 1) 1 = 0
  rw [hb0, hb1, mul_one, ← sq, gaussian_sqrtd_sq_mod2, ← hb0, ← hb1, map_neg, b.repr_self,
    b.repr_self, Finsupp.neg_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero, add_zero]

private lemma gaussian_orth_norm_li {V : Type*} [AddCommGroup V]
    [Module (CyclotomicField 4 ℚ) V] [Module (𝓞 (CyclotomicField 4 ℚ)) V]
    [IsScalarTower (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) V]
    (Q : HermitianLattice (CyclotomicField 4 ℚ) V) (n : ℕ) (hn : n = 2) (v : V) (hv : v ≠ 0) :
    inner ℝ (Q.archEmbed v) (Q.archEmbed (gaussianI • v)) = 0 ∧
      Q.globalNormSq (gaussianI • v) = Q.globalNormSq v ∧
      LinearIndependent ℝ
        (fun j : Fin n ↦ Q.archEmbed (if j.val = 0 then v else gaussianI • v)) := by
  classical
  subst hn; set K := CyclotomicField 4 ℚ
  set x0 := Q.archEmbed v; set x1 := Q.archEmbed (gaussianI • v)
  have htmul : ∀ w : InfinitePlace K, (1 : ScalarLift w.embedding) ⊗ₜ[K] (gaussianI • v) =
      (w.embedding gaussianI) • ((1 : ScalarLift w.embedding) ⊗ₜ[K] v) := fun w ↦ by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap K (ScalarLift w.embedding) gaussianI =
        (w.embedding gaussianI) • (1 : ScalarLift w.embedding) by ext; simp,
      ← TensorProduct.smul_tmul']
  have horth : inner ℝ x0 x1 = 0 := by
    rw [ambientArchSpace.inner_eq, Finset.sum_eq_zero fun w _ ↦
      ((InfinitePlace.not_isReal_iff_isComplex.mpr (gaussian_place_props w.1).1) w.2).elim,
      zero_add]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Q.archEmbed_complexPart, Q.archEmbed_complexPart, WeightedComplexFiber.inner_of_eq, htmul]
    change 2 * RCLike.re (inner ℂ (ArchComplexFiber.of (M := Q.metric) (w := w) ((1 : _) ⊗ₜ[K] v))
      ((w.1.embedding gaussianI) •
        ArchComplexFiber.of (M := Q.metric) (w := w) ((1 : _) ⊗ₜ[K] v))) = 0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re, Complex.mul_re,
      sq, Complex.mul_im]; simp [Complex.coe_algebraMap, (gaussian_place_props w.1).2.1]
  have hnorm_sq : Q.globalNormSq (gaussianI • v) = Q.globalNormSq v := by
    rw [Q.globalNormSq_def, Q.globalNormSq_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hwc := (gaussian_place_props w).1
    rw [Q.placeNorm_of_isComplex hwc, Q.placeNorm_of_isComplex hwc, htmul]
    change (w.mult : ℝ) * ‖(w.embedding gaussianI) • ArchComplexFiber.of (M := Q.metric)
      (w := ⟨w, hwc⟩) ((1 : _) ⊗ₜ[K] v)‖ ^ 2 = _
    rw [norm_smul, (gaussian_place_props w).2.2.2, one_mul]
  have hnorm_eq : ‖x1‖ ^ 2 = ‖x0‖ ^ 2 := by
    rw [Q.norm_archEmbed_sq, Q.norm_archEmbed_sq, hnorm_sq]
  have hx0_ne : x0 ≠ 0 := fun h0 ↦ hv (Q.archEmbed_injective (h0.trans (map_zero _).symm))
  have hx1_ne : x1 ≠ 0 := fun h0 ↦ hx0_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [← hnorm_eq, h0, norm_zero, zero_pow (by decide)])))
  refine ⟨horth, hnorm_sq, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hsum; rw [Fin.sum_univ_two] at hsum
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hsum
  have horth' : inner ℝ x1 x0 = 0 := by rw [real_inner_comm]; exact horth
  have h0 := congrArg (inner ℝ x0) hsum; have h1 := congrArg (inner ℝ x1) hsum
  rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, inner_zero_right] at h0
  rw [inner_add_right, inner_smul_right, inner_smul_right, horth', mul_zero, zero_add,
    real_inner_self_eq_norm_sq, inner_zero_right] at h1
  have hg0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0_ne))
  have hg1 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx1_ne))
  intro j; fin_cases j <;> assumption

private lemma dual_globalNormSq_mul_gaussian_rankOne {V : Type*} [AddCommGroup V]
    [Module (CyclotomicField 4 ℚ) V] [Module (𝓞 (CyclotomicField 4 ℚ)) V]
    [IsScalarTower (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) V]
    (Q : HermitianLattice (CyclotomicField 4 ℚ) V) (hrk : Q.rank = 1) (v : V) (hv : v ≠ 0)
    (f : Module.Dual (CyclotomicField 4 ℚ) V) :
    Q.dual.globalNormSq f * Q.globalNormSq v =
      (Algebra.trace ℚ (CyclotomicField 4 ℚ) (f v) : ℝ) ^ 2 +
        (Algebra.trace ℚ (CyclotomicField 4 ℚ) (f (gaussianI • v)) : ℝ) ^ 2 := by
  classical
  set K := CyclotomicField 4 ℚ
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice Q.lattice
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (ambientArchSpace Q.metric) := by
    rw [Fintype.card_fin, Q.finrank_ambientArchSpace, gaussian_finrank_two, hrk, mul_one]
  obtain ⟨horth, hnorm_sq, hli⟩ := gaussian_orth_norm_li Q 2 rfl v hv
  set x0 := Q.archEmbed v; set x1 := Q.archEmbed (gaussianI • v)
  have horth' : inner ℝ x1 x0 = 0 := by rw [real_inner_comm]; exact horth
  have hnorm_eq : ‖x1‖ ^ 2 = ‖x0‖ ^ 2 := by
    rw [Q.norm_archEmbed_sq, Q.norm_archEmbed_sq, hnorm_sq]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = x0 := by
    simpa only [Fin.val_zero, ↓reduceIte] using
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 0
  have hb1 : b 1 = x1 := by
    simpa only [Fin.val_one, one_ne_zero, ↓reduceIte] using
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 1
  set y := HermitianMetric.dualArchIsometry Q.metric
    (cast (congrArg ambientArchSpace Q.dual_metric) (Q.dual.archEmbed f))
  set c0 := b.repr y 0; set c1 := b.repr y 1
  have hy_eq : y = c0 • x0 + c1 • x1 := by
    have hs := (b.sum_repr y).symm; rw [Fin.sum_univ_two, hb0, hb1] at hs; exact hs
  have hin0 : inner ℝ x0 y = c0 * ‖x0‖ ^ 2 := by
    rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hin1 : inner ℝ x1 y = c1 * ‖x0‖ ^ 2 := by
    rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right, horth', mul_zero, zero_add,
      real_inner_self_eq_norm_sq, hnorm_eq]
  have hy_norm : ‖y‖ ^ 2 = (c0 ^ 2 + c1 ^ 2) * ‖x0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy_eq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, conj_trivial, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth', hnorm_eq]; ring
  have hy_dual : ‖y‖ ^ 2 = Q.dual.globalNormSq f := by
    dsimp only [y]; rw [(HermitianMetric.dualArchIsometry Q.metric).norm_map,
      norm_cast_ambientArchSpace Q.dual_metric, Q.dual.norm_archEmbed_sq]
  have htr0 : inner ℝ x0 y = (Algebra.trace ℚ K (f v) : ℝ) := by
    simpa only [x0, y] using Q.inner_archEmbed_dualArchIsometry v f
  have htr1 : inner ℝ x1 y = (Algebra.trace ℚ K (f (gaussianI • v)) : ℝ) := by
    simpa only [x1, y] using Q.inner_archEmbed_dualArchIsometry (gaussianI • v) f
  rw [← hy_dual, ← Q.norm_archEmbed_sq v, hy_norm, ← htr0, ← htr1, hin0, hin1]; ring

private lemma hasStepLocalTrace_botTop_gaussian {V : Type*} [AddCommGroup V]
    [Module (CyclotomicField 4 ℚ) V] [Module (𝓞 (CyclotomicField 4 ℚ)) V]
    [IsScalarTower (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) V]
    (E : HermitianLattice (CyclotomicField 4 ℚ) V) (hrk : E.rank = 1) (f : V)
    (hf_mem : f ∈ E.lattice) (hf_ne : f ≠ 0) (datum : FilteredGramTruncationDatum)
    (htr : E.globalNormSq f + E.globalNormSq (gaussianI • f) ≤ datum.trStep 0) :
    HasStepLocalTraceBounds E datum 1 (botTopFilt (CyclotomicField 4 ℚ) V) := fun k hk _ ↦ by
  interval_cases k
  set K := CyclotomicField 4 ℚ
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hsub_rk : (E.subquotient (botTopFilt K V 0) (botTopFilt K V 1)).rank = 1 := by
    rw [E.rank_subquotient (show botTopFilt K V 0 ≤ botTopFilt K V 1 from bot_le)]
    change Module.finrank K (⊤ : Submodule K V) - Module.finrank K (⊥ : Submodule K V) = 1
    rw [finrank_top, finrank_bot, ← E.rank_def, hrk]
  have hdim : Module.finrank ℚ K *
      (E.subquotient (botTopFilt K V 0) (botTopFilt K V 1)).rank = 2 := by
    rw [gaussian_finrank_two, hsub_rk]
  let ζ₀ : 𝓞 K := GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd
  let wf : botTopFilt K V 1 := ⟨f, trivial⟩
  let qf := ((botTopFilt K V 0).comap (botTopFilt K V 1).subtype).mkQ wf
  have hqf_ne : qf ≠ 0 := fun h0 ↦ hf_ne ((Submodule.mem_bot K).mp
    ((Submodule.Quotient.mk_eq_zero ((botTopFilt K V 0).comap (botTopFilt K V 1).subtype)).mp h0))
  have hζf_mem : gaussianI • f ∈ E.lattice := by
    rw [show gaussianI • f = ζ₀ • f from algebraMap_smul K ζ₀ f]
    exact Submodule.smul_mem _ ζ₀ hf_mem
  let vD : Fin (Module.finrank ℚ K * (E.subquotient (botTopFilt K V 0) (botTopFilt K V 1)).rank) →
      (↥(botTopFilt K V 1) ⧸ (botTopFilt K V 0).comap (botTopFilt K V 1).subtype) :=
    fun j ↦ if j.val = 0 then qf else gaussianI • qf
  refine ⟨vD, fun j ↦ by
    dsimp only [vD]; split_ifs
    · exact (HermitianLattice.mem_quotient_lattice _ _ _).mpr
        ⟨wf, (HermitianLattice.mem_subspace_lattice E (botTopFilt K V 1) _).mpr hf_mem, rfl⟩
    · exact (HermitianLattice.mem_quotient_lattice _ _ _).mpr
        ⟨gaussianI • wf, (HermitianLattice.mem_subspace_lattice E (botTopFilt K V 1) _).mpr hζf_mem,
          map_smul _ gaussianI wf⟩,
    (gaussian_orth_norm_li _ _ hdim qf hqf_ne).2.2, ?_⟩
  rw [← Equiv.sum_comp (finCongr hdim).symm, Fin.sum_univ_two]
  simp only [vD, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero]
  have h1 := E.globalNormSq_subquotient_le (botTopFilt K V 0) (botTopFilt K V 1) wf
  have h2 : (E.subquotient (botTopFilt K V 0) (botTopFilt K V 1)).globalNormSq (gaussianI • qf) ≤
      E.globalNormSq (gaussianI • f) := by
    rw [show gaussianI • qf = ((botTopFilt K V 0).comap (botTopFilt K V 1).subtype).mkQ
      (gaussianI • wf) from (map_smul _ gaussianI wf).symm]
    exact E.globalNormSq_subquotient_le (botTopFilt K V 0) (botTopFilt K V 1) (gaussianI • wf)
  linarith

/-- **Ground Realization 2 (Closed `0`-Binder over `ℚ(i)`, Exact Bad-Locus Attainment)**:
directly instantiates `truncatedAdelicLattice_muHat_upper_of_badLocus` on
`gaussianUnstableRankTwo` over `CyclotomicField 4 ℚ` (`[ℚ(i) : ℚ] = 2`, `|Δ| = 4`, `D = 2`,
`dBad = 1`, `θ = 1`, `degTop = -(2 * Real.log 2)`, `M_bad = 2 * Real.log 2`) using an explicit
dual Gaussian integral frame `(f₁, i · f₁)` on `Q_cov.dual` with trace `1`, attaining exact
equality `W_lat.muHat = 0`. -/
theorem truncatedAdelicLattice_gaussian_badLocus_tight :
    let W_lat := gaussianUnstableRankTwo
    let datum : FilteredGramTruncationDatum :=
      { D := 2, dBad := 1, trStep := fun _ ↦ 1, logCov0 := 0 }
    W_lat.rank = 2 ∧ datum.badDefect = 1 / 2 ∧ W_lat.muHat = 0 ∧
      badLocusSlopeUpper datum 1 (-(2 * Real.log 2)) 0 (2 * Real.log 2) = 0 ∧
      W_lat.muHat ≤ badLocusSlopeUpper datum 1 (-(2 * Real.log 2)) 0 (2 * Real.log 2) := by
  intro W_lat datum; set K := CyclotomicField 4 ℚ
  let ζ₀ : 𝓞 K := GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd
  let U_bad : Submodule K (K × K) := LinearMap.range (LinearMap.inl K K K)
  let U_cov : Submodule K (K × K) := ⊤
  have hbad_rk : Module.finrank K U_bad = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hcov_rk : Module.finrank K U_cov = 2 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_self]
  have hbad_deg : (W_lat.subspace U_bad).arakelovDeg = 2 * Real.log 2 := by
    dsimp only [W_lat]; rw [gaussianUnstableRankTwo_def, diagRankTwo_def, orthSum_subspace_inl_deg,
      HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
      HermitianLattice.rank_def, Module.finrank_self, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, gaussian_finrank_two, one_div, Real.log_inv]; norm_num
  set Q := W_lat.subquotient U_bad U_cov
  have hQ_rk : Q.rank = 1 := by rw [W_lat.rank_subquotient le_top, hcov_rk, hbad_rk]
  have hQ_deg : Q.arakelovDeg = -(2 * Real.log 2) := by
    have h1 := W_lat.arakelovDeg_subspace_eq_add_subquotient (U := U_bad) (W := U_cov) le_top
    rw [show (W_lat.subspace U_cov).arakelovDeg = W_lat.arakelovDeg by
      rw [← W_lat.subspaceDegree_def, W_lat.subspaceDegree_top],
      arakelovDeg_gaussianUnstableRankTwo, hbad_deg] at h1; linarith
  have huncov_deg : (W_lat.quotient U_cov).arakelovDeg = 0 := arakelovDeg_quotient_top W_lat
  let w1 : U_cov := ⟨(0, 1), trivial⟩
  let q1 : U_cov ⧸ U_bad.comap U_cov.subtype := (U_bad.comap U_cov.subtype).mkQ w1
  have hq1_ne : q1 ≠ 0 := fun h0 ↦ by
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
    have h2 := congrArg Prod.snd ha; simp [w1] at h2
  have hq1_mem : q1 ∈ Q.lattice := (HermitianLattice.mem_quotient_lattice _ _ _).mpr ⟨w1,
    (HermitianLattice.mem_subspace_lattice _ _ _).mpr (by
      change (0, (1 : K)) ∈ gaussianUnstableRankTwo.lattice
      rw [gaussianUnstableRankTwo_def, diagRankTwo_def, HermitianLattice.orthSum_lattice,
        Submodule.mem_prod, HermitianLattice.scaleMetric_lattice,
        HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
        HermitianLattice.ofArakelovDivisor_lattice]
      refine ⟨Submodule.zero_mem _, ?_⟩
      change (1 : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule
      rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩),
    rfl⟩
  have hζq1_mem : gaussianI • q1 ∈ Q.lattice := by
    rw [show gaussianI • q1 = ζ₀ • q1 from algebraMap_smul K ζ₀ q1]
    exact Submodule.smul_mem _ ζ₀ hq1_mem
  let f1 : Module.Dual K (U_cov ⧸ U_bad.comap U_cov.subtype) :=
    (U_bad.comap U_cov.subtype).liftQ ((LinearMap.snd K K K).comp U_cov.subtype)
      (fun u hu ↦ by rcases hu with ⟨a, ha⟩; change (U_cov.subtype u).2 = 0; rw [← ha]; rfl)
  have hf1_q1 : f1 q1 = 1 := rfl
  have hf1_mem : f1 ∈ Q.dual.lattice := (HermitianLattice.mem_dual_lattice _ _).mpr fun x hx ↦ by
    rcases (HermitianLattice.mem_quotient_lattice _ _ _).mp hx with ⟨u, hu, rfl⟩
    rw [HermitianLattice.mem_subspace_lattice] at hu
    change (u : K × K) ∈ gaussianUnstableRankTwo.lattice at hu
    rw [gaussianUnstableRankTwo_def, diagRankTwo_def, HermitianLattice.orthSum_lattice,
      Submodule.mem_prod, HermitianLattice.scaleMetric_lattice,
      HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
      HermitianLattice.ofArakelovDivisor_lattice] at hu
    have hu2 : (u : K × K).2 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := hu.2
    rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff] at hu2; exact hu2
  have hQ_norm_ge : 8 ≤ Q.globalNormSq q1 := by
    have hdim2 : Module.finrank ℚ K * Q.rank = 2 := by rw [gaussian_finrank_two, hQ_rk]
    obtain ⟨_, hQ_ζ_eq, hliQ⟩ := gaussian_orth_norm_li Q _ hdim2 q1 hq1_ne
    let vQ : Fin (Module.finrank ℚ K * Q.rank) → (U_cov ⧸ U_bad.comap U_cov.subtype) :=
      fun j ↦ if j.val = 0 then q1 else gaussianI • q1
    have hbd := Q.log_covolume_le_of_integralFrame_trace (by omega) vQ
      (fun j ↦ by dsimp only [vQ]; split_ifs <;> assumption) hliQ (T := 2 * Q.globalNormSq q1) (by
        rw [← Equiv.sum_comp (finCongr hdim2).symm, Fin.sum_univ_two]
        simp only [vQ, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero]; linarith)
    rw [hdim2] at hbd; norm_num at hbd
    have hcov_log : Real.log Q.covolume = Real.log 8 := by
      have hdeg := Q.arakelovDeg_def
      rw [Q.chiHat_def, hQ_rk, abs_discr_cyclotomicField_four, hQ_deg,
        show Real.log 4 = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring] at hdeg
      rw [show Real.log 8 = 3 * Real.log 2 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring]; linarith
    have hpos : 0 < Q.globalNormSq q1 := lt_of_le_of_ne (Q.globalNormSq_nonneg _)
      (Ne.symm (mt (Q.globalNormSq_eq_zero_iff _).mp hq1_ne))
    exact (Real.log_le_log_iff (by norm_num) hpos).mp (hcov_log ▸ hbd)
  obtain ⟨htr1, htrζ⟩ := gaussian_trace_one_and_ζ
  have hf1_sq : Q.dual.globalNormSq f1 ≤ 1 / 2 := by
    have h := dual_globalNormSq_mul_gaussian_rankOne Q hQ_rk q1 hq1_ne f1
    rw [map_smul, hf1_q1, smul_eq_mul, mul_one, htr1, htrζ] at h
    norm_num at h; nlinarith [Q.dual.globalNormSq_nonneg f1]
  have hζf1_sq : Q.dual.globalNormSq (gaussianI • f1) ≤ 1 / 2 := by
    have h := dual_globalNormSq_mul_gaussian_rankOne Q hQ_rk q1 hq1_ne (gaussianI • f1)
    rw [show (gaussianI • f1) q1 = gaussianI by rw [LinearMap.smul_apply, hf1_q1, smul_eq_mul,
        mul_one], show (gaussianI • f1) (gaussianI • q1) = -1 by
        simp only [LinearMap.smul_apply, map_smul, hf1_q1, smul_eq_mul, mul_one, ← sq]
        exact gaussian_sqrtd_sq_mod2, map_neg, htr1, htrζ] at h
    have h4 : Q.dual.globalNormSq (gaussianI • f1) * Q.globalNormSq q1 = (2 : ℝ) ^ 2 := by
      simpa [Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero] using h
    nlinarith [Q.dual.globalNormSq_nonneg (gaussianI • f1)]
  let covDatum : FilteredGramTruncationDatum :=
    { D := 1, dBad := 0, trStep := fun _ ↦ 1, logCov0 := 0 }
  have hQd_rk : Q.dual.rank = 1 := by
    have _ : FiniteDimensional K (U_cov ⧸ U_bad.comap U_cov.subtype) :=
      Module.Finite.of_isFullLattice Q.lattice
    rw [HermitianLattice.rank_def, Subspace.dual_finrank_eq, ← Q.rank_def, hQ_rk]
  have hcovDeg : covDatum.collapsedLogCovBound (Module.finrank ℚ K) 1 -
      (covDatum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ≤
      (covDatum.D : ℝ) * (-(2 * Real.log 2)) := by
    rw [FilteredGramTruncation.collapsedLogCovBound_def, FilteredGramTruncation.totalTrace_def,
      Finset.sum_range_one, FilteredGramTruncation.goodRank_def, gaussian_finrank_two,
      abs_discr_cyclotomicField_four]
    dsimp only [covDatum]; norm_num
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith
  have hmain := truncatedAdelicLattice_muHat_upper_of_badLocus W_lat datum covDatum U_bad U_cov
    le_top rank_gaussianUnstableRankTwo (by decide) hbad_rk 1 (-(2 * Real.log 2)) 0
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (by rw [hcov_rk]; norm_num [datum])
    (by rw [huncov_deg]; norm_num) 1 (botTopFilt K _)
    (fun k hk ↦ by interval_cases k; exact bot_le) rfl hQ_rk
    (fun k hk ↦ by interval_cases k; norm_num [covDatum])
    (hasStepLocalTrace_botTop_gaussian Q.dual hQd_rk f1 hf1_mem
      (fun h0 ↦ one_ne_zero (by rw [← hf1_q1, h0]; rfl)) covDatum
      (by dsimp only [covDatum]; linarith))
    (2 * Real.log 2) (by rw [hbad_deg]; norm_num [datum])
    (by change Module.finrank K (⊥ : Submodule K _) = 0; exact finrank_bot K _) (by decide)
    (by rw [HermitianLattice.covolume_of_rank_zero _
        (by rw [HermitianLattice.rank_def]; exact finrank_bot K _), Real.log_one]) hcovDeg
  exact ⟨rank_gaussianUnstableRankTwo,
    by simp only [FilteredGramTruncation.badDefect_def, datum]; norm_num,
    muHat_gaussianUnstableRankTwo,
    by simp only [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, datum]; norm_num,
    hmain⟩

private lemma arakelovHeight_id_one_le_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module (𝓞 ℚ) V] [IsScalarTower (𝓞 ℚ) ℚ V] (E : HermitianLattice ℚ V) :
    E.arakelovHeight E LinearMap.id
        (FractionalIdeal.absNorm ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
          FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0 := by
  have _ : FiniteDimensional ℚ V := Module.Finite.of_isFullLattice E.lattice
  rw [HermitianLattice.arakelovHeight_def, Units.val_one, FractionalIdeal.absNorm_one]
  simp only [Rat.cast_one, Real.log_one, sub_zero]
  refine Finset.sum_nonpos fun w _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (Real.log_nonpos (E.opNormAt_nonneg E LinearMap.id w)
      (E.opNormAt_le_of_bound E LinearMap.id (c := fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun u x ↦ by
          have hx : E.realFiberCLM E LinearMap.id u x = x := by
            apply ArchRealFiber.ext; rw [E.realFiberCLM_apply, placeFiberMap_id]; rfl
          rw [hx, one_mul])
        (fun u _ ↦ (rat_not_isComplex_mod2 u).elim) w))

private def ratThreeStepFilt {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S₁ S₂ : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => ⊥ | 1 => S₁ | 2 => S₂ | _ => ⊤

private lemma bost_step_id_of_rankOne {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module (𝓞 ℚ) V] [IsScalarTower (𝓞 ℚ) ℚ V] (Q : HermitianLattice ℚ V)
    {A B : Submodule ℚ V} (hrk : (Q.subquotient A B).rank = 1)
    {bound : ℝ} (hdeg : (Q.subquotient A B).arakelovDeg ≤ bound) :
    ∃ (Ti : Type) (_ : AddCommGroup Ti) (_ : Module ℚ Ti)
      (_ : Module (𝓞 ℚ) Ti) (_ : IsScalarTower (𝓞 ℚ) ℚ Ti)
      (ET : HermitianLattice ℚ Ti) (φ : (B ⧸ A.comap B.subtype) →ₗ[ℚ] Ti)
      (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ),
      Function.Injective φ ∧
      (∀ x ∈ (Q.subquotient A B).lattice,
        φ x ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule • ET.lattice) ∧
      ET.muMax + (Q.subquotient A B).arakelovHeight ET φ
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ bound := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    Q.subquotient A B, LinearMap.id, 1, Function.injective_id, fun x hx ↦ ?_, ?_⟩
  · rw [LinearMap.id_apply, Units.val_one]
    have h1 : (1 : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule := by
      rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩
    simpa using Submodule.smul_mem_smul h1 hx
  · have hht := arakelovHeight_id_one_le_zero (Q.subquotient A B)
    rw [(Q.subquotient A B).muMax_of_rank_one hrk]; linarith

/-- **Ground Realization 3 (Closed `0`-Binder Jet-Filtration Evaluation over `ℚ`)**:
directly instantiates `truncatedAdelicLattice_muHat_upper_of_jetFiltration` on
`ozBundle 0 ⊕ ozBundle (-1) ⊕ ozBundle (-2)` (`D = 3`, `dBad = 0`, `D_cov = 3`, `θ = 1`,
`t = 1`, `m₀ = 1`, `β = 0`, `α_pos = 1`), exercising the `AbelJetSummation` `R ^ (1 / t)` bound
along a 3-step jet filtration with strictly negative upper bound `-1 / 2`. -/
theorem truncatedAdelicLattice_jetFiltration_rat_eval :
    let W_lat := (ozBundle 0).orthSum ((ozBundle (-1)).orthSum (ozBundle (-2)))
    let datum : FilteredGramTruncationDatum :=
      { D := 3, dBad := 0, trStep := fun _ ↦ 1, logCov0 := 0 }
    W_lat.rank = 3 ∧ W_lat.muHat = -1 ∧
      badLocusSlopeUpper datum 1
        (0 - 1 * ((1 : ℝ) / ((1 : ℝ) + 1)) *
          (((((Nat.factorial 1 : ℝ) * ((3 : ℕ) : ℝ)) / (1 : ℝ)) ^ (1 / (1 : ℝ))) -
            ((1 : ℝ) + 1))) 0 0 = -(1 / 2) ∧
      W_lat.muHat ≤
        badLocusSlopeUpper datum 1
          (0 - 1 * ((1 : ℝ) / ((1 : ℝ) + 1)) *
            (((((Nat.factorial 1 : ℝ) * ((3 : ℕ) : ℝ)) / (1 : ℝ)) ^ (1 / (1 : ℝ))) -
              ((1 : ℝ) + 1))) 0 0 := by
  intro W_lat datum
  let U_bad : Submodule ℚ (ℚ × (ℚ × ℚ)) := ⊥
  let U_cov : Submodule ℚ (ℚ × (ℚ × ℚ)) := ⊤
  let U₁ : Submodule ℚ (ℚ × (ℚ × ℚ)) := LinearMap.range (LinearMap.inl ℚ ℚ (ℚ × ℚ))
  let U₂ : Submodule ℚ (ℚ × (ℚ × ℚ)) :=
    LinearMap.ker ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
  obtain ⟨h12, hU1_rk, hU2_rk, hdeg1, hdeg2, hdegW, hrkW⟩ :=
    rat_ozSum_param_subspace_deg 0 (-1) (-2)
  have hbad_rk : Module.finrank ℚ U_bad = 0 := finrank_bot ℚ _
  have hcov_rk : Module.finrank ℚ U_cov = 3 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  set Q := W_lat.subquotient U_bad U_cov
  let mkQ_bad := (U_bad.comap U_cov.subtype).mkQ
  have hmkQ_inj : Function.Injective mkQ_bad := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; ext x; simp [U_bad]
  set F := ratThreeStepFilt ((U₁.comap U_cov.subtype).map mkQ_bad)
    ((U₂.comap U_cov.subtype).map mkQ_bad)
  have hcomap_rk : ∀ M : Submodule ℚ (ℚ × (ℚ × ℚ)),
      Module.finrank ℚ ((M.comap U_cov.subtype).map mkQ_bad) = Module.finrank ℚ M := fun M ↦ by
    rw [(Submodule.equivMapOfInjective mkQ_bad hmkQ_inj _).symm.finrank_eq]
    have h := (Submodule.equivMapOfInjective U_cov.subtype U_cov.subtype_injective
      (M.comap U_cov.subtype)).finrank_eq
    rwa [Submodule.map_comap_eq_of_le (by simp [U_cov])] at h
  have hF_rk0 : Module.finrank ℚ (F 0) = 0 := finrank_bot ℚ _
  have hF_rk1 : Module.finrank ℚ (F 1) = 1 := (hcomap_rk U₁).trans hU1_rk
  have hF_rk2 : Module.finrank ℚ (F 2) = 2 := (hcomap_rk U₂).trans hU2_rk
  have hF_rk3 : Module.finrank ℚ (F 3) = 3 := by
    change Module.finrank ℚ (⊤ : Submodule ℚ _) = 3
    rw [finrank_top, ← Q.rank_def, W_lat.rank_subquotient bot_le, hcov_rk, hbad_rk]
  have hF_mono : ∀ i < 3, F i ≤ F (i + 1) := fun i hi ↦ by
    interval_cases i
    · exact bot_le
    · exact Submodule.map_mono (Submodule.comap_mono h12)
    · exact le_top
  have hsub_deg_map : ∀ M : Submodule ℚ (ℚ × (ℚ × ℚ)),
      (Q.subspace ((M.comap U_cov.subtype).map mkQ_bad)).arakelovDeg =
        (W_lat.subspace M).arakelovDeg := fun M ↦ by
    have h1 := (W_lat.subspace U_cov).subspaceDegree_quotient_eq_quotientArakelovDegree
      (U_bad.comap U_cov.subtype) ((M.comap U_cov.subtype).map mkQ_bad)
    have hbot_eq : U_bad.comap U_cov.subtype = ⊥ := by ext x; simp [U_bad]
    rw [HermitianLattice.subspaceDegree_def, Submodule.quotientArakelovDegree_def,
      Submodule.comap_map_eq_of_injective hmkQ_inj _,
      show (W_lat.subspace U_cov).subspaceDegree (U_bad.comap U_cov.subtype) = 0 by
        rw [hbot_eq, (W_lat.subspace U_cov).subspaceDegree_bot], sub_zero] at h1
    change (((W_lat.subspace U_cov).quotient _).subspace _).arakelovDeg = _
    rw [h1, HermitianLattice.subspaceDegree_def]
    let eM : M ≃ₗ[ℚ] (M.comap U_cov.subtype) :=
      { toFun := fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have heq : (((W_lat.subspace U_cov).subspace (M.comap U_cov.subtype)).comapEquiv eM) =
        W_lat.subspace M := by
      ext1
      · ext x; simp [HermitianLattice.comapEquiv_lattice]; rfl
      · apply HermitianMetric.ext <;> funext w
        · apply innerProductCore_ext_mod2; intro x y
          rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
            HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
            HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
            HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner]
          let φ := w.1.embedding_of_isReal w.2
          have hs : ∀ z : PlaceFiber φ M, placeFiberMap φ U_cov.subtype
              (placeFiberMap φ (M.comap U_cov.subtype).subtype (placeFiberEquiv φ eM z)) =
              placeFiberMap φ M.subtype z := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul r u =>
              rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul, placeFiberMap_tmul]
              rfl
            | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
          rw [hs x, hs y]
        · exact (rat_not_isComplex_mod2 w).elim
    rw [← HermitianLattice.arakelovDeg_comapEquiv _ eM, heq]
  have hQ_deg0 : (Q.subspace (F 0)).arakelovDeg = 0 :=
    HermitianLattice.arakelovDeg_of_rank_zero _ (by rw [HermitianLattice.rank_def, hF_rk0])
  have hQ_deg1 : (Q.subspace (F 1)).arakelovDeg = 0 := (hsub_deg_map U₁).trans hdeg1
  have hQ_deg2 : (Q.subspace (F 2)).arakelovDeg = -1 := by
    rw [show F 2 = (U₂.comap U_cov.subtype).map mkQ_bad from rfl, hsub_deg_map U₂, hdeg2]; norm_num
  have hQ_deg3 : (Q.subspace (F 3)).arakelovDeg = -3 := by
    have htop : F 3 = ((⊤ : Submodule ℚ (ℚ × (ℚ × ℚ))).comap U_cov.subtype).map mkQ_bad := by
      change (⊤ : Submodule ℚ _) = _; symm
      rw [Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
      exact Submodule.mkQ_surjective _
    rw [htop, hsub_deg_map ⊤, ← W_lat.subspaceDegree_def, W_lat.subspaceDegree_top, hdegW]; norm_num
  have hmain := truncatedAdelicLattice_muHat_upper_of_jetFiltration W_lat datum U_bad U_cov bot_le
    hrkW (by decide) hbad_rk 1 0 0 0 1 zero_le_one (by rw [hcov_rk]; norm_num [datum])
    (by rw [HermitianLattice.arakelovDeg_of_rank_zero _
          (by rw [HermitianLattice.rank_def, hbad_rk])]; norm_num [datum])
    (by rw [arakelovDeg_quotient_top W_lat]; norm_num) 3 1 1 le_rfl le_rfl (by rw [hcov_rk]; decide)
    F hF_mono rfl rfl (fun i ↦ by
      rw [jetHomogeneousDim_one_var]; match i with
      | 0 => change Module.finrank ℚ (F 1) - Module.finrank ℚ (F 0) ≤ 1; omega
      | 1 => change Module.finrank ℚ (F 2) - Module.finrank ℚ (F 1) ≤ 1; omega
      | 2 => change Module.finrank ℚ (F 3) - Module.finrank ℚ (F 2) ≤ 1; omega
      | n + 3 => rw [show F (n + 4) = F (n + 3) from rfl, Nat.sub_self]; exact Nat.zero_le 1)
    (fun i hi ↦ by
      have hadd := Q.arakelovDeg_subspace_eq_add_subquotient (hF_mono i hi)
      have hrk_i : (Q.subquotient (F i) (F (i + 1))).rank = 1 := by
        rw [Q.rank_subquotient (hF_mono i hi)]; interval_cases i <;> simp only [Nat.reduceAdd] <;>
          omega
      exact bost_step_id_of_rankOne Q hrk_i (by
        interval_cases i <;> simp only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] at hadd ⊢ <;> linarith))
    (by rw [hcov_rk]; norm_num [datum])
  rw [hcov_rk] at hmain; norm_num [datum] at hmain
  have hval : badLocusSlopeUpper datum 1
      (0 - 1 * ((1 : ℝ) / ((1 : ℝ) + 1)) *
        (((((Nat.factorial 1 : ℝ) * ((3 : ℕ) : ℝ)) / (1 : ℝ)) ^ (1 / (1 : ℝ))) -
          ((1 : ℝ) + 1))) 0 0 = -(1 / 2) := by
    simp only [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, datum]; norm_num
  exact ⟨hrkW, by rw [W_lat.muHat_def, hdegW, hrkW]; norm_num, hval,
    by rw [hval]
       simpa [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, datum] using hmain⟩

/-- **(Sharpness Counterexample 1 — Bad-Locus Slope Cap Cannot Be Dropped)**:
for every real threshold `B`, there exists a rank-2 adelic Hermitian lattice over `ℚ` with
`D = 2`, `dBad = 1`, `U_cov = ⊤` (`θ = 1`), covered subquotient rank `1` and degree `-1`
(`degTop = -1`), and uncovered quotient degree `0` (`M_uncov = 0`), whose `muHat` exceeds `B`. -/
theorem drop_badLocusCap_sharpness_rat (B : ℝ) :
    ∃ W_lat : HermitianLattice ℚ (ℚ × ℚ),
      let U_bad : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
      W_lat.rank = 2 ∧ Module.finrank ℚ U_bad = 1 ∧ (W_lat.subquotient U_bad ⊤).rank = 1 ∧
        (W_lat.subquotient U_bad ⊤).arakelovDeg = -1 ∧ (W_lat.quotient ⊤).arakelovDeg = 0 ∧
        B < W_lat.muHat := by
  let W_lat := (ozBundle (2 * B + 3)).orthSum (ozBundle (-1))
  let U_bad : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  have hdegW : W_lat.arakelovDeg = 2 * B + 2 := by
    rw [HermitianLattice.arakelovDeg_orthSum, arakelovDeg_ozBundle, arakelovDeg_ozBundle]; ring
  have hdegBad : (W_lat.subspace U_bad).arakelovDeg = 2 * B + 3 := by
    rw [orthSum_subspace_inl_deg, arakelovDeg_ozBundle]
  have hdegCov : (W_lat.subquotient U_bad ⊤).arakelovDeg = -1 := by
    have h := W_lat.arakelovDeg_subspace_eq_add_subquotient (U := U_bad) (W := ⊤) le_top
    rw [show (W_lat.subspace ⊤).arakelovDeg = W_lat.arakelovDeg by
      rw [← W_lat.subspaceDegree_def, W_lat.subspaceDegree_top], hdegW, hdegBad] at h; linarith
  refine ⟨W_lat, by rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self],
    by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self],
    by rw [HermitianLattice.rank_subquotient _ le_top, finrank_top, Module.finrank_prod,
        LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self],
    hdegCov, arakelovDeg_quotient_top W_lat, ?_⟩
  rw [W_lat.muHat_def, hdegW, HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self]
  norm_num; linarith

/-- **(Sharpness Counterexample 2 — Uncovered Quotient Slope Cap Cannot Be Dropped When `θ < 1`)**:
for every real threshold `B`, there exists a rank-2 adelic Hermitian lattice over `ℚ` with
`D = 2`, `dBad = 0`, covered subspace of rank `1` (`θ = 1 / 2`) and degree `-1` (`degTop = -1`),
whose `muHat` exceeds `B`. -/
theorem drop_uncoveredCap_sharpness_rat (B : ℝ) :
    ∃ W_lat : HermitianLattice ℚ (ℚ × ℚ),
      let U_cov : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
      W_lat.rank = 2 ∧ Module.finrank ℚ U_cov = 1 ∧ (W_lat.subspace ⊥).arakelovDeg = 0 ∧
        (W_lat.subquotient ⊥ U_cov).arakelovDeg = -1 ∧ B < W_lat.muHat := by
  let W_lat := (ozBundle (-1)).orthSum (ozBundle (2 * B + 3))
  let U_cov : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  have hdegBot : (W_lat.subspace ⊥).arakelovDeg = 0 :=
    HermitianLattice.arakelovDeg_of_rank_zero _ (by rw [HermitianLattice.rank_def, finrank_bot])
  have hdegCov : (W_lat.subquotient ⊥ U_cov).arakelovDeg = -1 := by
    have h := W_lat.arakelovDeg_subspace_eq_add_subquotient (U := ⊥) (W := U_cov) bot_le
    rw [orthSum_subspace_inl_deg, arakelovDeg_ozBundle, hdegBot, zero_add] at h; exact h.symm
  refine ⟨W_lat, by rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self],
    by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self],
    hdegBot, hdegCov, ?_⟩
  rw [W_lat.muHat_def, HermitianLattice.arakelovDeg_orthSum, arakelovDeg_ozBundle,
    arakelovDeg_ozBundle, HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self]
  norm_num; linarith

/-- **(Sharpness Counterexample 3 — Ordering `degTop ≤ M_uncov` Cannot Be Dropped)**:
when `degTop = 2 > 0 = M_uncov` with `D = 2`, `dBad = 0`, `θ = 1 / 2`, `U_cov = ⊤` (so
`D_cov = 2 ≥ θ * 2`), `W_lat = ozBundle 2 ⊕ ozBundle 2` satisfies all three stratum degree caps
`(0, 2 * 2, 0)` yet violates `W_lat.muHat ≤ badLocusSlopeUpper datum (1 / 2) 2 0 0` (`2 > 1`). -/
theorem drop_degTop_le_uncoveredCap_sharpness_rat :
    let W_lat := (ozBundle 2).orthSum (ozBundle 2)
    let datum : FilteredGramTruncationDatum :=
      { D := 2, dBad := 0, trStep := fun _ ↦ 1, logCov0 := 0 }
    W_lat.rank = 2 ∧ W_lat.muHat = 2 ∧ (W_lat.subspace ⊥).arakelovDeg = 0 ∧
      (W_lat.subquotient ⊥ ⊤).arakelovDeg = 4 ∧ (W_lat.quotient ⊤).arakelovDeg = 0 ∧
      badLocusSlopeUpper datum (1 / 2) 2 0 0 = 1 ∧
      badLocusSlopeUpper datum (1 / 2) 2 0 0 < W_lat.muHat := by
  intro W_lat datum
  have hrk : W_lat.rank = 2 := by
    rw [HermitianLattice.rank_def, Module.finrank_prod, Module.finrank_self]
  have hdeg : W_lat.arakelovDeg = 4 := by
    rw [HermitianLattice.arakelovDeg_orthSum, arakelovDeg_ozBundle]; norm_num
  have hbot : (W_lat.subspace ⊥).arakelovDeg = 0 :=
    HermitianLattice.arakelovDeg_of_rank_zero _ (by rw [HermitianLattice.rank_def, finrank_bot])
  have hsubq : (W_lat.subquotient ⊥ ⊤).arakelovDeg = 4 := by
    have h := W_lat.arakelovDeg_subspace_eq_add_subquotient (U := ⊥) (W := ⊤) bot_le
    rw [show (W_lat.subspace ⊤).arakelovDeg = W_lat.arakelovDeg by
      rw [← W_lat.subspaceDegree_def, W_lat.subspaceDegree_top], hdeg, hbot, zero_add] at h
    exact h.symm
  have hmu : W_lat.muHat = 2 := by rw [W_lat.muHat_def, hdeg, hrk]; norm_num
  have hbd : badLocusSlopeUpper datum (1 / 2) 2 0 0 = 1 := by
    simp only [badLocusSlopeUpper, FilteredGramTruncation.badDefect_def, datum]; norm_num
  exact ⟨hrk, hmu, hbot, hsubq, arakelovDeg_quotient_top W_lat, hbd, by linarith⟩

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Hermitian
