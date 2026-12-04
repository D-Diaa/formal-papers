/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.ScalePerturbation
public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic

import PaperLib.NumberTheory.LSeries.HurwitzZetaZero
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Atiyah–Patodi–Singer Eta Invariant, Spectral Boundary Projections, and Green Adjointness

Develops spectral eta regularization, nonlocal boundary projections, cylindrical APS Fredholmness,
spectral flow variation, smooth APS boundary domains, and circle Hurwitz eta evaluations:

1. **Dirichlet and Mellin–Gamma eta regularization and APS boundary subspaces**:
   `spectralEtaTerm`, `spectralEtaSeries`, `mellinEtaModeIntegrand`, `mellin_eta_mode_integral_eq`,
   `RegularizedDiracSpectrum`, `apsEtaInvariant` (with complex-analytic uniqueness
   `etaFun_zero_unique`), `apsReducedEta`, `apsBoundarySubmodule`, `apsAdjointBoundarySubmodule`.
2. **Cylindrical APS Fredholmness, orientation reversal, and spectral flow variation**:
   `apsModeXi`, `apsSpectralFlow`, and `aps_fredholm_spectral_flow` proved under standard Lean
   axioms.
3. **Smooth APS boundary domains and Green formal adjointness**:
   `HasCollarGreenFormula`, `IsBoundaryDiracEigenbasis`, `apsSmoothDomainPos`,
   `apsSmoothDomainNeg`, `apsComplexOpPos`, `apsComplexOpNeg`, `boundaryComplexOp`, and
   `integral_aps_green_adjoint` proved under standard Lean axioms.
4. **Circle Hurwitz eta evaluation and boundary sharpness counterexample**:
   `circleDiracEigenval`, `circleDiracSpectrum`, `apsEtaInvariant_circleDiracSpectrum`,
   `apsReducedEta_circleDiracSpectrum`, and `aps_sharpness_boundary_correction` proved under
   standard Lean axioms.

## Main definitions

- `PaperLib.Geometry.IndexTheory.RegularizedDiracSpectrum`,
  `PaperLib.Geometry.IndexTheory.apsEtaInvariant`, `PaperLib.Geometry.IndexTheory.apsReducedEta`,
  `PaperLib.Geometry.IndexTheory.apsBoundarySubmodule`,
  `PaperLib.Geometry.IndexTheory.apsAdjointBoundarySubmodule`,
  `PaperLib.Geometry.IndexTheory.apsSpectralFlow`.
- `PaperLib.Geometry.IndexTheory.HasCollarGreenFormula`,
  `PaperLib.Geometry.IndexTheory.IsBoundaryDiracEigenbasis`,
  `PaperLib.Geometry.IndexTheory.apsSmoothDomainPos`,
  `PaperLib.Geometry.IndexTheory.apsSmoothDomainNeg`,
  `PaperLib.Geometry.IndexTheory.circleDiracSpectrum`.

## Main results

- `PaperLib.Geometry.IndexTheory.mellin_eta_mode_integral_eq`: Mellin–Gamma identity for single
  eigenvalue modes.
- `PaperLib.Geometry.IndexTheory.RegularizedDiracSpectrum.etaFun_zero_unique`: analytic
  uniqueness of `η(A, 0)` from the spectrum `lam`.
- `PaperLib.Geometry.IndexTheory.apsBoundarySubmodule_orthogonal_eq`: Hilbert orthogonal
  complement duality `(ker P_{≥ 0}(A))ᗮ = ker P_{> 0}(-A)`.
- `PaperLib.Geometry.IndexTheory.aps_fredholm_spectral_flow`: cylindrical APS Fredholmness,
  adjoint index negation, orientation reversal, and spectral flow variation of `ξ(A_r)`.
- `PaperLib.Geometry.IndexTheory.integral_aps_green_adjoint`: Green's formal adjointness on
  smooth APS domains.
- `PaperLib.Geometry.IndexTheory.apsEtaInvariant_circleDiracSpectrum`,
  `PaperLib.Geometry.IndexTheory.aps_sharpness_boundary_correction`: Hurwitz evaluation
  `η(A_θ, 0) = 1 - 2θ` on `S¹` and necessity of the APS boundary correction.

## References

- M. F. Atiyah, V. K. Patodi, and I. M. Singer (1975–1976), *Spectral asymmetry and Riemannian
  geometry. I–III*, Math. Proc. Cambridge Philos. Soc. **77** (1975), 43–69; **78** (1975),
  405–432; **79** (1976), 71–99.
- R. B. Melrose (1993), *The Atiyah–Patodi–Singer Index Theorem*, A K Peters.
-/

public section

noncomputable section

open Bundle Complex Filter Function MeasureTheory Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.IndexTheory

open TauCeti

/-! ### 1. Dirichlet and Mellin Eta Regularization, Uniqueness, and APS Boundary Projections -/

section SpectralEtaRegularization

/-- Single-eigenvalue complex Dirichlet eta summand `sgn(lam) * |lam| ^ (-s)` (equal to `0` when
`lam = 0`). -/
def spectralEtaTerm (lam : ℝ) (s : ℂ) : ℂ :=
  if 0 < lam then (lam : ℂ) ^ (-s)
  else if lam < 0 then -((-lam : ℝ) : ℂ) ^ (-s)
  else 0

/-- Definitional unfolding of `spectralEtaTerm`. -/
theorem spectralEtaTerm_def (lam : ℝ) (s : ℂ) :
    spectralEtaTerm lam s =
      if 0 < lam then (lam : ℂ) ^ (-s)
      else if lam < 0 then -((-lam : ℝ) : ℂ) ^ (-s)
      else 0 := by
  rfl

/-- At `lam = 0`, `spectralEtaTerm` vanishes for every `s : ℂ`. -/
@[simp, grind =]
theorem spectralEtaTerm_zero_left (s : ℂ) : spectralEtaTerm 0 s = 0 := by
  simp [spectralEtaTerm]

/-- For `0 < lam`, `spectralEtaTerm lam s = (lam : ℂ) ^ (-s)`. -/
theorem spectralEtaTerm_of_pos {lam : ℝ} (h : 0 < lam) (s : ℂ) :
    spectralEtaTerm lam s = (lam : ℂ) ^ (-s) := by
  simp [spectralEtaTerm, h]

/-- For `lam < 0`, `spectralEtaTerm lam s = -((-lam : ℝ) : ℂ) ^ (-s)`. -/
theorem spectralEtaTerm_of_neg {lam : ℝ} (h : lam < 0) (s : ℂ) :
    spectralEtaTerm lam s = -((-lam : ℝ) : ℂ) ^ (-s) := by
  have hnp : ¬ 0 < lam := not_lt.mpr h.le
  simp [spectralEtaTerm, hnp, h]

/-- Negating the eigenvalue negates `spectralEtaTerm`. -/
@[simp, grind =]
theorem spectralEtaTerm_neg (lam : ℝ) (s : ℂ) :
    spectralEtaTerm (-lam) s = -spectralEtaTerm lam s := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · rw [spectralEtaTerm_of_pos (neg_pos.mpr hlt), spectralEtaTerm_of_neg hlt, neg_neg]
  · simp
  · rw [spectralEtaTerm_of_neg (neg_lt_zero.mpr hgt), spectralEtaTerm_of_pos hgt, neg_neg]

/-- At `s = 0`, `spectralEtaTerm lam 0` evaluates to `1`, `-1`, or `0` according to the sign of
`lam`. -/
@[simp]
theorem spectralEtaTerm_zero_right (lam : ℝ) :
    spectralEtaTerm lam 0 = if 0 < lam then 1 else if lam < 0 then -1 else 0 := by
  simp [spectralEtaTerm]

/-- Every single-mode Dirichlet eta summand is entire in `s : ℂ`. -/
theorem differentiable_spectralEtaTerm (lam : ℝ) :
    Differentiable ℂ (spectralEtaTerm lam) := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · have hpos : 0 < -lam := neg_pos.mpr hlt
    have hne : ((-lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hfun : spectralEtaTerm lam = fun s : ℂ ↦ -((-lam : ℝ) : ℂ) ^ (-s) :=
      funext fun s ↦ spectralEtaTerm_of_neg hlt s
    rw [hfun]
    exact fun s ↦ ((differentiableAt_id.neg).const_cpow (Or.inl hne)).neg
  · have hfun : spectralEtaTerm 0 = fun _ : ℂ ↦ (0 : ℂ) := funext spectralEtaTerm_zero_left
    rw [hfun]
    exact differentiable_const 0
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
    have hfun : spectralEtaTerm lam = fun s : ℂ ↦ (lam : ℂ) ^ (-s) :=
      funext fun s ↦ spectralEtaTerm_of_pos hgt s
    rw [hfun]
    exact fun s ↦ (differentiableAt_id.neg).const_cpow (Or.inl hne)

/-- Unregularized spectral eta Dirichlet series `∑' i, sgn(lam i) |lam i| ^ (-s)` of a real
spectrum `lam : ι → ℝ`. -/
def spectralEtaSeries {ι : Type*} (lam : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' i : ι, spectralEtaTerm (lam i) s

/-- Definitional unfolding of `spectralEtaSeries`. -/
theorem spectralEtaSeries_def {ι : Type*} (lam : ι → ℝ) (s : ℂ) :
    spectralEtaSeries lam s = ∑' i : ι, spectralEtaTerm (lam i) s := by
  rfl

/-- Negating the spectrum negates `spectralEtaSeries` for every `s : ℂ`. -/
@[simp, grind =]
theorem spectralEtaSeries_neg {ι : Type*} (lam : ι → ℝ) (s : ℂ) :
    spectralEtaSeries (-lam) s = -spectralEtaSeries lam s := by
  simp only [spectralEtaSeries_def, Pi.neg_apply, spectralEtaTerm_neg, tsum_neg]

/-- Single-mode real Mellin–heat integrand `t ^ ((s - 1) / 2) * (lam * exp (-t * lam ^ 2))`
appearing in `(Γ((s + 1)/2))⁻¹ ∫_0^∞ t^{(s - 1)/2} Tr(A e^{-t A²}) dt`. -/
def mellinEtaModeIntegrand (lam s t : ℝ) : ℝ :=
  t ^ ((s - 1) / 2) * (lam * Real.exp (-t * lam ^ 2))

/-- Definitional unfolding of `mellinEtaModeIntegrand`. -/
theorem mellinEtaModeIntegrand_def (lam s t : ℝ) :
    mellinEtaModeIntegrand lam s t = t ^ ((s - 1) / 2) * (lam * Real.exp (-t * lam ^ 2)) := by
  rfl

/-- Negating `lam` negates `mellinEtaModeIntegrand`. -/
@[simp, grind =]
theorem mellinEtaModeIntegrand_neg (lam s t : ℝ) :
    mellinEtaModeIntegrand (-lam) s t = -mellinEtaModeIntegrand lam s t := by
  simp only [mellinEtaModeIntegrand_def, neg_sq]; ring

/-- Exact Mellin–Gamma identity for each eigenvalue mode: for every `lam : ℝ` and real `s > -1`,
`(Γ((s + 1) / 2))⁻¹ * ∫_{t > 0} t ^ ((s - 1) / 2) * (lam * exp(-t * lam ^ 2)) dt` equals
`sgn(lam) * |lam| ^ (-s)`. -/
theorem mellin_eta_mode_integral_eq (lam : ℝ) {s : ℝ} (hs : -1 < s) :
    (Real.Gamma ((s + 1) / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), mellinEtaModeIntegrand lam s t =
      if 0 < lam then lam ^ (-s) else if lam < 0 then -((-lam) ^ (-s)) else 0 := by
  have hα : 0 < (s + 1) / 2 := by linarith
  have hGpos : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos hα
  by_cases h0 : lam = 0
  · subst h0
    simp [mellinEtaModeIntegrand]
  · have ha : 0 < lam ^ 2 := sq_pos_of_ne_zero h0
    have habs : 0 < |lam| := abs_pos.mpr h0
    let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ ((s + 1) / 2 - 1)
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi g 0 ha
    rw [mul_zero, smul_eq_mul] at hchg
    have hint_eq : (∫ t in Ioi (0 : ℝ), mellinEtaModeIntegrand lam s t) =
        lam * |lam| ^ (-s - 1) * ∫ u in Ioi (0 : ℝ), g u := by
      have hcongr : EqOn (mellinEtaModeIntegrand lam s)
          (fun t ↦ (lam * |lam| ^ (1 - s)) * g (lam ^ 2 * t)) (Ioi (0 : ℝ)) := fun t ht ↦ by
        have ht0 : 0 < t := ht
        have hexp : (s + 1) / 2 - 1 = (s - 1) / 2 := by ring
        have hmul_pow : (lam ^ 2 * t) ^ ((s - 1) / 2) =
            |lam| ^ (s - 1) * t ^ ((s - 1) / 2) := by
          rw [Real.mul_rpow (sq_nonneg lam) ht0.le, ← sq_abs,
            ← Real.rpow_natCast |lam| 2, ← Real.rpow_mul habs.le]
          congr 2; rw [Nat.cast_ofNat]; ring
        have hrpow_cancel : |lam| ^ (1 - s) * |lam| ^ (s - 1) = 1 := by
          rw [← Real.rpow_add habs, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero]
        dsimp only [mellinEtaModeIntegrand, g]
        rw [hexp, hmul_pow, show -(lam ^ 2 * t) = -t * lam ^ 2 by ring]
        calc t ^ ((s - 1) / 2) * (lam * Real.exp (-t * lam ^ 2))
            = lam * (|lam| ^ (1 - s) * |lam| ^ (s - 1)) *
                Real.exp (-t * lam ^ 2) * t ^ ((s - 1) / 2) := by
                rw [hrpow_cancel]; ring
          _ = (lam * |lam| ^ (1 - s)) *
                (Real.exp (-t * lam ^ 2) * (|lam| ^ (s - 1) * t ^ ((s - 1) / 2))) := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hchg]
      have hsq_inv : (lam ^ 2)⁻¹ = |lam| ^ (-2 : ℝ) := by
        rw [← sq_abs, ← Real.rpow_natCast |lam| 2, ← Real.rpow_neg habs.le]; norm_num
      rw [hsq_inv, ← mul_assoc, mul_assoc lam, ← Real.rpow_add habs,
        show (1 - s) + (-2 : ℝ) = -s - 1 by ring]
    rw [hint_eq, ← Real.Gamma_eq_integral hα]
    have hcancel : (Real.Gamma ((s + 1) / 2))⁻¹ *
        (lam * |lam| ^ (-s - 1) * Real.Gamma ((s + 1) / 2)) = lam * |lam| ^ (-s - 1) := by
      field_simp [hGpos.ne']
    rw [hcancel]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hnp : ¬ 0 < lam := not_lt.mpr hlt.le
      have habs_eq : |lam| = -lam := abs_of_neg hlt
      simp only [hnp, ↓reduceIte, hlt, habs_eq]
      have h1 : lam * (-lam) ^ (-s - 1) = -((-lam) ^ (1 : ℝ) * (-lam) ^ (-s - 1)) := by
        rw [Real.rpow_one]; ring
      rw [h1, ← Real.rpow_add (neg_pos.mpr hlt), show (1 : ℝ) + (-s - 1) = -s by ring]
    · simp only [hgt, ↓reduceIte, abs_of_pos hgt]
      have h1 : lam * lam ^ (-s - 1) = lam ^ (1 : ℝ) * lam ^ (-s - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hgt, show (1 : ℝ) + (-s - 1) = -s by ring]

/-- A **regularized Dirac spectrum** over an index type `ι`, bundling a real discrete spectrum
`lam : ι → ℝ` together with its meromorphic eta continuation `etaFun : ℂ → ℂ` on `ℂ \ poles`
that is regular and real-valued at `s = 0` and agrees with `spectralEtaSeries lam` on a right
half-plane `{s : ℂ | sigma0 < s.re}`. -/
structure RegularizedDiracSpectrum (ι : Type*) where
  /-- Discrete real eigenvalue sequence (counting multiplicity). -/
  lam : ι → ℝ
  /-- Finite set of complex poles of the meromorphic continuation (disjoint from `0`). -/
  poles : Finset ℂ
  /-- Regularity at the origin `s = 0` (Atiyah–Patodi–Singer I, §2). -/
  zero_notMem_poles : (0 : ℂ) ∉ poles
  /-- Abscissa `sigma0` above which the Dirichlet eta series converges to `etaFun`. -/
  sigma0 : ℝ
  /-- Meromorphically continued complex eta function `η(A, s)`. -/
  etaFun : ℂ → ℂ
  /-- Holomorphicity of `etaFun` away from `poles`. -/
  differentiableOn_etaFun : DifferentiableOn ℂ etaFun (poles : Set ℂ)ᶜ
  /-- Agreement with the convergent Dirichlet eta series on `{s ∉ poles | sigma0 < s.re}`. -/
  hasSum_etaFun : ∀ s : ℂ, sigma0 < s.re → s ∉ poles →
    HasSum (fun i : ι ↦ spectralEtaTerm (lam i) s) (etaFun s)
  /-- Reality of `η(A, 0)` for self-adjoint real spectra. -/
  eta_zero_im : (etaFun 0).im = 0

namespace RegularizedDiracSpectrum

/-- Trivial zero-mode spectrum on any index type `ι`, with `lam = 0` and `etaFun = 0`. -/
def zero (ι : Type*) : RegularizedDiracSpectrum ι where
  lam := 0
  poles := ∅
  zero_notMem_poles := Finset.notMem_empty 0
  sigma0 := 0
  etaFun := 0
  differentiableOn_etaFun := differentiableOn_const 0
  hasSum_etaFun _ _ _ := by simp
  eta_zero_im := Complex.zero_im

@[simp, grind =] theorem zero_lam (ι : Type*) : (zero ι).lam = 0 := by rfl
@[simp, grind =] theorem zero_poles (ι : Type*) : (zero ι).poles = ∅ := by rfl
@[simp, grind =] theorem zero_sigma0 (ι : Type*) : (zero ι).sigma0 = 0 := by rfl
@[simp, grind =] theorem zero_etaFun (ι : Type*) : (zero ι).etaFun = 0 := by rfl

/-- Default zero-spectrum inhabitant of `RegularizedDiracSpectrum ι`. -/
instance instInhabited (ι : Type*) : Inhabited (RegularizedDiracSpectrum ι) :=
  ⟨zero ι⟩

/-- Negation / orientation-reversal `-lam` of a `RegularizedDiracSpectrum`. -/
def neg {ι : Type*} (S : RegularizedDiracSpectrum ι) : RegularizedDiracSpectrum ι where
  lam := -S.lam
  poles := S.poles
  zero_notMem_poles := S.zero_notMem_poles
  sigma0 := S.sigma0
  etaFun := -S.etaFun
  differentiableOn_etaFun := S.differentiableOn_etaFun.neg
  hasSum_etaFun s hs hp := by
    simpa only [Pi.neg_apply, spectralEtaTerm_neg] using (S.hasSum_etaFun s hs hp).neg
  eta_zero_im := by simp [S.eta_zero_im]

@[simp, grind =] theorem neg_lam {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    S.neg.lam = -S.lam := by rfl
@[simp, grind =] theorem neg_poles {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    S.neg.poles = S.poles := by rfl
@[simp, grind =] theorem neg_sigma0 {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    S.neg.sigma0 = S.sigma0 := by rfl
@[simp, grind =] theorem neg_etaFun {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    S.neg.etaFun = -S.etaFun := by rfl

/-- Canonical entire eta continuation for any finite-dimensional spectrum `lam : ι → ℝ`
(`Fintype ι`). -/
def ofFintype {ι : Type*} [Fintype ι] (lam : ι → ℝ) : RegularizedDiracSpectrum ι where
  lam := lam
  poles := ∅
  zero_notMem_poles := Finset.notMem_empty 0
  sigma0 := 0
  etaFun s := ∑ i : ι, spectralEtaTerm (lam i) s
  differentiableOn_etaFun :=
    (Differentiable.fun_sum fun i _ ↦ differentiable_spectralEtaTerm (lam i)).differentiableOn
  hasSum_etaFun s _ _ := hasSum_fintype fun i ↦ spectralEtaTerm (lam i) s
  eta_zero_im := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [spectralEtaTerm_zero_right]
    split_ifs <;> simp

@[simp, grind =] theorem ofFintype_lam {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    (ofFintype lam).lam = lam := by rfl
@[simp, grind =] theorem ofFintype_poles {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    (ofFintype lam).poles = ∅ := by rfl
@[simp, grind =] theorem ofFintype_sigma0 {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    (ofFintype lam).sigma0 = 0 := by rfl
@[simp, grind =] theorem ofFintype_etaFun {ι : Type*} [Fintype ι] (lam : ι → ℝ) (s : ℂ) :
    (ofFintype lam).etaFun s = ∑ i : ι, spectralEtaTerm (lam i) s := by rfl

private theorem one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]
  norm_num

private theorem isPreconnected_compl_finset_complex (P : Finset ℂ) :
    IsPreconnected (P : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank one_lt_rank_real_complex
    P.countable_toSet).isPreconnected

/-- **Complex-analytic uniqueness of the meromorphic eta continuation**: any two
`RegularizedDiracSpectrum` structures sharing the same eigenvalue sequence `lam` agree at every
point outside the union of their pole sets. -/
theorem etaFun_eq_on_compl_union {ι : Type*}
    (S₁ S₂ : RegularizedDiracSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    EqOn S₁.etaFun S₂.etaFun ((S₁.poles ∪ S₂.poles : Finset ℂ) : Set ℂ)ᶜ := by
  classical
  let P : Finset ℂ := S₁.poles ∪ S₂.poles
  let U : Set ℂ := (P : Set ℂ)ᶜ
  have hU_open : IsOpen U := (P.finite_toSet.isClosed).isOpen_compl
  have hU_pre : IsPreconnected U := isPreconnected_compl_finset_complex P
  have hsub₁ : U ⊆ (S₁.poles : Set ℂ)ᶜ :=
    compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_left)
  have hsub₂ : U ⊆ (S₂.poles : Set ℂ)ᶜ :=
    compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_right)
  have han₁ : AnalyticOnNhd ℂ S₁.etaFun U :=
    (S₁.differentiableOn_etaFun.mono hsub₁).analyticOnNhd hU_open
  have han₂ : AnalyticOnNhd ℂ S₂.etaFun U :=
    (S₂.differentiableOn_etaFun.mono hsub₂).analyticOnNhd hU_open
  let M_pole : ℝ := ∑ z ∈ P, ‖z‖
  let σ_max : ℝ := max 0 (max S₁.sigma0 S₂.sigma0)
  let x₀ : ℝ := σ_max + M_pole + 2
  let z₀ : ℂ := (x₀ : ℂ)
  have hM_bound : ∀ z ∈ P, ‖z‖ ≤ M_pole := fun z hz ↦
    Finset.single_le_sum (fun w _ ↦ norm_nonneg w) hz
  have hM_nonneg : 0 ≤ M_pole := Finset.sum_nonneg fun w _ ↦ norm_nonneg w
  have hσ_nonneg : 0 ≤ σ_max := le_max_left 0 _
  have hσ₁ : S₁.sigma0 ≤ σ_max := (le_max_left _ _).trans (le_max_right 0 _)
  have hσ₂ : S₂.sigma0 ≤ σ_max := (le_max_right _ _).trans (le_max_right 0 _)
  let W : Set ℂ := Metric.ball z₀ 1
  have hW_re : ∀ w ∈ W, x₀ - 1 < w.re := fun w hw ↦ by
    have hd : ‖w - z₀‖ < 1 := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
    have hre : |w.re - x₀| ≤ ‖w - z₀‖ := by simpa [z₀] using Complex.abs_re_le_norm (w - z₀)
    linarith [abs_lt.mp (lt_of_le_of_lt hre hd)]
  have hW_not_P : ∀ w ∈ W, w ∉ P := fun w hw hp ↦ by
    have hbd := hM_bound w hp
    have hw_re := hW_re w hw
    have hle : w.re ≤ ‖w‖ := Complex.re_le_norm w
    dsimp only [x₀] at hw_re
    linarith
  have hz₀W : z₀ ∈ W := Metric.mem_ball_self zero_lt_one
  have hz₀U : z₀ ∈ U := fun hp ↦ hW_not_P z₀ hz₀W (by simpa using hp)
  have hev : S₁.etaFun =ᶠ[𝓝 z₀] S₂.etaFun := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun w hw ↦ ?_
    have hw_re := hW_re w hw
    have hnotP : w ∉ P := hW_not_P w hw
    have hp₁ : w ∉ S₁.poles := fun h ↦ hnotP (Finset.mem_union_left _ h)
    have hp₂ : w ∉ S₂.poles := fun h ↦ hnotP (Finset.mem_union_right _ h)
    have hs₁ := S₁.hasSum_etaFun w (by dsimp only [x₀] at hw_re; linarith) hp₁
    have hs₂ := S₂.hasSum_etaFun w (by dsimp only [x₀] at hw_re; linarith) hp₂
    rw [hlam] at hs₁
    exact hs₁.unique hs₂
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hU_pre hz₀U hev

/-- **Uniqueness of `η(A, 0)`**: the meromorphically continued value `etaFun 0` depends solely on
the eigenvalue sequence `lam`. -/
theorem etaFun_zero_unique {ι : Type*}
    (S₁ S₂ : RegularizedDiracSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    S₁.etaFun 0 = S₂.etaFun 0 := by
  classical
  refine etaFun_eq_on_compl_union S₁ S₂ hlam ?_
  simp [S₁.zero_notMem_poles, S₂.zero_notMem_poles]

end RegularizedDiracSpectrum

/-- The **Atiyah–Patodi–Singer eta invariant** `η(A, 0) = Re(etaFun 0)` of a regularized Dirac
spectrum `S`. -/
def apsEtaInvariant {ι : Type*} (S : RegularizedDiracSpectrum ι) : ℝ :=
  (S.etaFun 0).re

/-- Definitional unfolding of `apsEtaInvariant`. -/
theorem apsEtaInvariant_def {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    apsEtaInvariant S = (S.etaFun 0).re := by
  rfl

/-- Coercion of `apsEtaInvariant S` to `ℂ` recovers `S.etaFun 0`. -/
@[simp, grind =]
theorem ofReal_apsEtaInvariant {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    (apsEtaInvariant S : ℂ) = S.etaFun 0 := by
  apply Complex.ext
  · rfl
  · exact S.eta_zero_im.symm

/-- `apsEtaInvariant` is uniquely determined by the underlying spectrum `S.lam`. -/
theorem apsEtaInvariant_unique_of_lam_eq {ι : Type*}
    (S₁ S₂ : RegularizedDiracSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    apsEtaInvariant S₁ = apsEtaInvariant S₂ :=
  congrArg Complex.re (S₁.etaFun_zero_unique S₂ hlam)

/-- At the zero spectrum, `apsEtaInvariant` vanishes. -/
@[simp, grind =]
theorem apsEtaInvariant_zero (ι : Type*) :
    apsEtaInvariant (RegularizedDiracSpectrum.zero ι) = 0 := by
  rfl

/-- **Orientation-reversal antisymmetry**: negating the spectrum negates `apsEtaInvariant`. -/
@[simp, grind =]
theorem apsEtaInvariant_neg {ι : Type*} (S : RegularizedDiracSpectrum ι) :
    apsEtaInvariant S.neg = -apsEtaInvariant S := by
  simp [apsEtaInvariant]

/-- On a finite-dimensional spectrum `lam : ι → ℝ`, `apsEtaInvariant` equals the matrix signature
`#{i | 0 < lam i} - #{i | lam i < 0}`. -/
theorem apsEtaInvariant_ofFintype {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    apsEtaInvariant (RegularizedDiracSpectrum.ofFintype lam) =
      ((Finset.univ.filter fun i : ι ↦ 0 < lam i).card : ℝ) -
        ((Finset.univ.filter fun i : ι ↦ lam i < 0).card : ℝ) := by
  classical
  simp only [apsEtaInvariant, RegularizedDiracSpectrum.ofFintype, Complex.re_sum,
    spectralEtaTerm_zero_right]
  have hterm : ∀ i : ι, (if 0 < lam i then (1 : ℂ) else if lam i < 0 then -1 else 0).re =
      (if 0 < lam i then (1 : ℝ) else 0) - (if lam i < 0 then (1 : ℝ) else 0) := fun i ↦ by
    rcases lt_trichotomy (lam i) 0 with hlt | heq | hgt
    · have hnp : ¬ 0 < lam i := not_lt.mpr hlt.le
      simp [hnp, hlt]
    · simp [heq]
    · have hnn : ¬ lam i < 0 := not_lt.mpr hgt.le
      simp [hgt, hnn]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]

/-- The **reduced APS eta invariant** `ξ(A) = (η(A, 0) + dim ker A) / 2`. -/
def apsReducedEta {ι : Type*} (S : RegularizedDiracSpectrum ι) (dimKer : ℕ) : ℝ :=
  (apsEtaInvariant S + (dimKer : ℝ)) / 2

/-- Definitional unfolding of `apsReducedEta`. -/
theorem apsReducedEta_def {ι : Type*} (S : RegularizedDiracSpectrum ι) (dimKer : ℕ) :
    apsReducedEta S dimKer = (apsEtaInvariant S + (dimKer : ℝ)) / 2 := by
  rfl

/-- Sum of reduced eta invariants under sign reversal `A ↦ -A` equals `dim ker A`. -/
@[simp, grind =]
theorem apsReducedEta_add_neg {ι : Type*} (S : RegularizedDiracSpectrum ι) (dimKer : ℕ) :
    apsReducedEta S dimKer + apsReducedEta S.neg dimKer = (dimKer : ℝ) := by
  simp only [apsReducedEta_def, apsEtaInvariant_neg]
  ring

/-- Modulo `ℤ` (`AddCircle (1 : ℝ)`), reversing `A ↦ -A` negates `apsReducedEta`. -/
theorem coe_apsReducedEta_neg {ι : Type*} (S : RegularizedDiracSpectrum ι) (dimKer : ℕ) :
    (apsReducedEta S.neg dimKer : AddCircle (1 : ℝ)) =
      -(apsReducedEta S dimKer : AddCircle (1 : ℝ)) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← QuotientAddGroup.mk_add, apsReducedEta_add_neg]
  have hcast : ((dimKer : ℝ) : AddCircle (1 : ℝ)) = dimKer • ((1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one]
  rw [hcast, AddCircle.coe_period, smul_zero]

/-- The **APS nonlocal spectral boundary subspace** `ker P_{≥ 0}(A)` inside a boundary Hilbert
space `H_Y` with orthonormal eigenbasis `b : HilbertBasis ι ℂ H_Y` and eigenvalues `lam : ι → ℝ`,
consisting of boundary spinors orthogonal to all modes with `0 ≤ lam i`. -/
def apsBoundarySubmodule {ι H_Y : Type*} [NormedAddCommGroup H_Y] [InnerProductSpace ℂ H_Y]
    (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ) : Submodule ℂ H_Y :=
  ⨅ (i : ι) (_ : 0 ≤ lam i), LinearMap.ker (innerSL ℂ (b i)).toLinearMap

/-- Membership characterization of `apsBoundarySubmodule`: `P_{≥ 0}(u) = 0`. -/
theorem mem_apsBoundarySubmodule_iff {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ)
    (u : H_Y) :
    u ∈ apsBoundarySubmodule b lam ↔ ∀ i : ι, 0 ≤ lam i → ⟪b i, u⟫_ℂ = 0 := by
  simp [apsBoundarySubmodule]

/-- `apsBoundarySubmodule b lam` is a norm-closed subspace of `H_Y`. -/
theorem isClosed_apsBoundarySubmodule {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ) :
    IsClosed (apsBoundarySubmodule b lam : Set H_Y) := by
  have heq : (apsBoundarySubmodule b lam : Set H_Y) =
      ⋂ (i : ι) (_ : 0 ≤ lam i), (LinearMap.ker (innerSL ℂ (b i)).toLinearMap : Set H_Y) := by
    ext u; simp [mem_apsBoundarySubmodule_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ (innerSL ℂ (b i)).isClosed_ker

/-- The **adjoint APS spectral boundary subspace** `ker P_{> 0}(-A)` inside `H_Y`, consisting of
boundary spinors orthogonal to all strictly negative `A`-modes `lam i < 0` (equivalently, all
strictly positive `(-A)`-modes `0 < -lam i`). -/
def apsAdjointBoundarySubmodule {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ) :
    Submodule ℂ H_Y :=
  ⨅ (i : ι) (_ : lam i < 0), LinearMap.ker (innerSL ℂ (b i)).toLinearMap

/-- Membership characterization of `apsAdjointBoundarySubmodule`: `P_{> 0}(-A)(v) = 0`. -/
theorem mem_apsAdjointBoundarySubmodule_iff {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ)
    (v : H_Y) :
    v ∈ apsAdjointBoundarySubmodule b lam ↔ ∀ i : ι, lam i < 0 → ⟪b i, v⟫_ℂ = 0 := by
  simp [apsAdjointBoundarySubmodule]

/-- Boundary inner-product vanishing between `apsBoundarySubmodule` and
`apsAdjointBoundarySubmodule`. -/
theorem inner_eq_zero_of_mem_apsBoundarySubmodule {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ)
    {u v : H_Y} (hu : u ∈ apsBoundarySubmodule b lam)
    (hv : v ∈ apsAdjointBoundarySubmodule b lam) :
    ⟪u, v⟫_ℂ = 0 := by
  have hparseval := b.hasSum_inner_mul_inner u v
  have hzero : (fun i : ι ↦ ⟪u, b i⟫_ℂ * ⟪b i, v⟫_ℂ) = 0 := by
    ext i
    by_cases hi : 0 ≤ lam i
    · have hbu : ⟪b i, u⟫_ℂ = 0 := (mem_apsBoundarySubmodule_iff b lam u).mp hu i hi
      have hub : ⟪u, b i⟫_ℂ = 0 := by rw [← inner_conj_symm, hbu, map_zero]
      simp [hub]
    · have hbv : ⟪b i, v⟫_ℂ = 0 :=
        (mem_apsAdjointBoundarySubmodule_iff b lam v).mp hv i (lt_of_not_ge hi)
      simp [hbv]
  rw [hzero] at hparseval
  exact hparseval.unique hasSum_zero

/-- **Exact Hilbert orthogonal complement duality of APS boundary conditions**:
`(apsBoundarySubmodule b lam)ᗮ = apsAdjointBoundarySubmodule b lam`. -/
theorem apsBoundarySubmodule_orthogonal_eq {ι H_Y : Type*} [NormedAddCommGroup H_Y]
    [InnerProductSpace ℂ H_Y] (b : HilbertBasis ι ℂ H_Y) (lam : ι → ℝ) :
    (apsBoundarySubmodule b lam)ᗮ = apsAdjointBoundarySubmodule b lam := by
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [mem_apsAdjointBoundarySubmodule_iff]
    intro i hi
    have hbi_mem : b i ∈ apsBoundarySubmodule b lam := by
      rw [mem_apsBoundarySubmodule_iff]
      intro j hj
      have hne : j ≠ i := fun hji ↦ by linarith [hji ▸ hj]
      exact b.orthonormal.2 hne
    exact (Submodule.mem_orthogonal (apsBoundarySubmodule b lam) v).mp hv (b i) hbi_mem
  · intro v hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact inner_eq_zero_of_mem_apsBoundarySubmodule b lam hu hv

end SpectralEtaRegularization

/-! ### 2. Cylindrical APS Fredholmness, Spectral Flow Variation, and Orientation Reversal -/

section FredholmAndSpectralFlow

/-- Single-eigenvalue reduced-eta contribution `ξ_mode(x) = 1/2` for `x ≥ 0` and `-1/2` for `x < 0`
(matching `(sgn(x) + δ_{x, 0}) / 2`). -/
def apsModeXi (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 / 2 else -(1 / 2)

/-- Definitional unfolding of `apsModeXi`. -/
theorem apsModeXi_def (x : ℝ) :
    apsModeXi x = if 0 ≤ x then 1 / 2 else -(1 / 2) := by
  rfl

/-- Algebraic identity `apsModeXi x = (sgn(x) + δ_{x, 0}) / 2` for all `x : ℝ`. -/
theorem apsModeXi_eq_half_sign_add_zeroIndicator (x : ℝ) :
    apsModeXi x =
      ((if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) +
        (if x = 0 then (1 : ℝ) else 0)) / 2 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hnn : ¬ 0 ≤ x := not_le.mpr hlt
    have hnp : ¬ 0 < x := not_lt.mpr hlt.le
    simp [apsModeXi, hnn, hnp, hlt, hlt.ne]
    norm_num
  · simp [apsModeXi]
  · simp [apsModeXi, hgt.le, hgt, hgt.ne']

/-- **APS net spectral flow** across `[0, 1]` for a finite family of continuous eigenvalue tracks
`μ : κ → ℝ → ℝ`, following the Atiyah–Patodi–Singer `[0, ∞)` vs `(-∞, 0)` crossing convention
`#{j | μ j 0 < 0 ∧ 0 ≤ μ j 1} - #{j | 0 ≤ μ j 0 ∧ μ j 1 < 0}`. -/
def apsSpectralFlow {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ) : ℤ := by
  classical
  exact ((Finset.univ.filter fun j : κ ↦ μ j 0 < 0 ∧ 0 ≤ μ j 1).card : ℤ) -
    ((Finset.univ.filter fun j : κ ↦ 0 ≤ μ j 0 ∧ μ j 1 < 0).card : ℤ)

/-- When all tracks are non-zero at `r = 0` and `r = 1`, `apsSpectralFlow` coincides with
`Real.spectralFlowOfTracks`. -/
theorem apsSpectralFlow_eq_spectralFlowOfTracks {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ)
    (hend : ∀ j : κ, μ j 0 ≠ 0 ∧ μ j 1 ≠ 0) :
    apsSpectralFlow μ = Real.spectralFlowOfTracks μ := by
  classical
  rw [apsSpectralFlow, Real.spectralFlowOfTracks_eq_ncard]
  have hs1 : ((Finset.univ.filter fun j : κ ↦ μ j 0 < 0 ∧ 0 ≤ μ j 1) : Set κ) =
      {j : κ | μ j 0 < 0 ∧ 0 < μ j 1} := by
    ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 (hend j).2.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩⟩
  have hs2 : ((Finset.univ.filter fun j : κ ↦ 0 ≤ μ j 0 ∧ μ j 1 < 0) : Set κ) =
      {j : κ | 0 < μ j 0 ∧ μ j 1 < 0} := by
    ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 (hend j).1.symm, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hs1, hs2]

/-- Exact jump identity: summing `apsModeXi (μ j 1) - apsModeXi (μ j 0)` over `j : κ` recovers
`apsSpectralFlow μ`. -/
theorem sum_apsModeXi_sub_eq_apsSpectralFlow {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ) :
    (∑ j : κ, apsModeXi (μ j 1)) - (∑ j : κ, apsModeXi (μ j 0)) =
      (apsSpectralFlow μ : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib, apsSpectralFlow]
  have hpoint : ∀ j : κ, apsModeXi (μ j 1) - apsModeXi (μ j 0) =
      (if μ j 0 < 0 ∧ 0 ≤ μ j 1 then (1 : ℝ) else 0) -
        (if 0 ≤ μ j 0 ∧ μ j 1 < 0 then (1 : ℝ) else 0) := fun j ↦ by
    dsimp only [apsModeXi]
    by_cases h0 : 0 ≤ μ j 0 <;> by_cases h1 : 0 ≤ μ j 1
    · have hn0 : ¬ μ j 0 < 0 := not_lt.mpr h0
      have hn1 : ¬ μ j 1 < 0 := not_lt.mpr h1
      simp [h0, h1, hn0, hn1]
    · have hn0 : ¬ μ j 0 < 0 := not_lt.mpr h0
      have hlt1 : μ j 1 < 0 := lt_of_not_ge h1
      simp [h0, h1, hn0, hlt1]; norm_num
    · have hlt0 : μ j 0 < 0 := lt_of_not_ge h0
      have hn1 : ¬ μ j 1 < 0 := not_lt.mpr h1
      simp [h0, h1, hlt0, hn1]; norm_num
    · have hlt0 : μ j 0 < 0 := lt_of_not_ge h0
      have hlt1 : μ j 1 < 0 := lt_of_not_ge h1
      simp [h0, h1, hlt0, hlt1]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_boole]
  push_cast
  rfl

/-- **Fredholmness of the Cylindrical APS Dirac Operator, Orientation Reversal, and Spectral Flow
Variation of `ξ(A_r)`** (proved under standard Lean axioms):
1. Any Hilbert-realized APS boundary operator `D_APS : DomAPS →L[ℂ] H_neg` admitting a cylindrical
   collar parametrix `Q : H_neg →L[ℂ] DomAPS` with compact remainders `Q ∘ D_APS - 1` and
   `D_APS ∘ Q - 1` is Fredholm with Fredholm Hilbert adjoint `D_APS.adjoint` of index
   `-index D_APS`, and on the boundary Hilbert space `H_Y` the orthogonal complement of
   `ker P_{≥ 0}(A)` equals `ker P_{> 0}(-A)`.
2. Reversing boundary orientation negates the eta invariant: `η(-A, 0) = -η(A, 0)` and
   `ξ(A) + ξ(-A) = dim ker A`.
3. Along any `1`-parameter family `r ∈ [0, 1]` decomposing `ξ(r) = ∑_j ξ_mode(μ_j(r)) + ξ̄(r)`
   into finitely many crossing eigenvalue tracks `μ` plus a `C¹` high-energy Mellin remainder `ξ̄`
   with continuous derivative `ξ̄'` on `[0, 1]`,
   `ξ(1) - ξ(0) = sf({A_r}) + ∫_0^1 ξ̄'(r) dr`, and modulo `ℤ` in `AddCircle (1 : ℝ)` the jump
   term vanishes identically. -/
theorem aps_fredholm_spectral_flow
    {DomAPS H_neg H_Y ι κ : Type*} [Fintype κ]
    [NormedAddCommGroup DomAPS] [InnerProductSpace ℂ DomAPS] [CompleteSpace DomAPS]
    [NormedAddCommGroup H_neg] [InnerProductSpace ℂ H_neg] [CompleteSpace H_neg]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℂ H_Y]
    (D_APS : DomAPS →L[ℂ] H_neg) (Q : H_neg →L[ℂ] DomAPS)
    (hQD : IsCompactOperator (Q.comp D_APS - 1 : DomAPS →L[ℂ] DomAPS))
    (hDQ : IsCompactOperator (D_APS.comp Q - 1 : H_neg →L[ℂ] H_neg))
    (b : HilbertBasis ι ℂ H_Y) (S : RegularizedDiracSpectrum ι) (dimKer : ℕ)
    (μ : κ → ℝ → ℝ) (xiBar xiBarDeriv : ℝ → ℝ)
    (hderiv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt xiBar (xiBarDeriv r) r)
    (hcont : ContinuousOn xiBarDeriv (Icc (0 : ℝ) 1)) :
    ContinuousLinearMap.IsFredholm D_APS ∧
      ContinuousLinearMap.IsFredholm D_APS.adjoint ∧
      D_APS.adjoint.index = -D_APS.index ∧
      (apsBoundarySubmodule b S.lam)ᗮ = apsAdjointBoundarySubmodule b S.lam ∧
      apsEtaInvariant S.neg = -apsEtaInvariant S ∧
      apsReducedEta S dimKer + apsReducedEta S.neg dimKer = (dimKer : ℝ) ∧
      ((∑ j : κ, apsModeXi (μ j 1)) + xiBar 1) -
          ((∑ j : κ, apsModeXi (μ j 0)) + xiBar 0) =
        (apsSpectralFlow μ : ℝ) + ∫ r in (0 : ℝ)..1, xiBarDeriv r ∧
      ((((∑ j : κ, apsModeXi (μ j 1)) + xiBar 1 : ℝ) : AddCircle (1 : ℝ)) -
        (((∑ j : κ, apsModeXi (μ j 0)) + xiBar 0 : ℝ) : AddCircle (1 : ℝ))) =
        ((∫ r in (0 : ℝ)..1, xiBarDeriv r : ℝ) : AddCircle (1 : ℝ)) := by
  have hFred : ContinuousLinearMap.IsFredholm D_APS :=
    ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hQD hDQ
  have hAdjFred : ContinuousLinearMap.IsFredholm D_APS.adjoint := hFred.adjoint
  have hAdjIdx : D_APS.adjoint.index = -D_APS.index := D_APS.index_adjoint hFred
  have hftc : ∫ r in (0 : ℝ)..1, xiBarDeriv r = xiBar 1 - xiBar 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv r (by rwa [uIcc_of_le zero_le_one] at hr))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hjump := sum_apsModeXi_sub_eq_apsSpectralFlow μ
  have hvar : ((∑ j : κ, apsModeXi (μ j 1)) + xiBar 1) -
      ((∑ j : κ, apsModeXi (μ j 0)) + xiBar 0) =
      (apsSpectralFlow μ : ℝ) + ∫ r in (0 : ℝ)..1, xiBarDeriv r := by
    rw [hftc]; linarith
  have hmod : ((((∑ j : κ, apsModeXi (μ j 1)) + xiBar 1 : ℝ) : AddCircle (1 : ℝ)) -
      (((∑ j : κ, apsModeXi (μ j 0)) + xiBar 0 : ℝ) : AddCircle (1 : ℝ))) =
      ((∫ r in (0 : ℝ)..1, xiBarDeriv r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_sub, hvar, QuotientAddGroup.mk_add]
    have hsf_zero : ((apsSpectralFlow μ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have hz : ((apsSpectralFlow μ : ℝ) : AddCircle (1 : ℝ)) =
          apsSpectralFlow μ • ((1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one]
      rw [hz, AddCircle.coe_period, zsmul_zero]
    rw [hsf_zero, zero_add]
  exact ⟨hFred, hAdjFred, hAdjIdx, apsBoundarySubmodule_orthogonal_eq b S.lam,
    apsEtaInvariant_neg S, apsReducedEta_add_neg S dimKer, hvar, hmod⟩

end FredholmAndSpectralFlow

/-! ### 3. Smooth APS Boundary Domains and Green Formal Adjointness -/

section APSGreenAdjointness

section CollarGreenFormulaAPI

variable {E_X H_X X E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
  [TopologicalSpace X] [ChartedSpace H_X X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [IsManifold I_X ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I_X x)]
  [IsContinuousRiemannianBundle E_X (fun x : X ↦ TangentSpace I_X x)]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold I_Y ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
  [IsContinuousRiemannianBundle E_Y (fun y : Y ↦ TangentSpace I_Y y)]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
  {Spos : X → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
  {Sneg : X → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg]
  {S_Y : Y → Type*} [TopologicalSpace (TotalSpace Fpos S_Y)]
  [∀ y, NormedAddCommGroup (S_Y y)] [∀ y, InnerProductSpace ℂ (S_Y y)]

variable (I_X I_Y) in
/-- Collar Green's integration-by-parts formula linking `(Dpos, Dneg)` on `X` to the boundary
inner product along `Y` via unitary boundary identifications `trPos` and `trNeg`, together with
continuity of the restricted boundary traces. -/
def HasCollarGreenFormula
    (col : Y × EuclideanHalfSpace 1 → X)
    (Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y) : Prop :=
  (∀ (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯) (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯),
    ∫ x, ⟪Dpos.1 ψ x, χ x⟫_ℂ ∂riemannianVolume I_X X -
      ∫ x, ⟪ψ x, Dneg.1 χ x⟫_ℂ ∂riemannianVolume I_X X =
      -∫ y, ⟪trPos y 0 (ψ (col (y, 0))), trNeg y 0 (χ (col (y, 0)))⟫_ℂ
        ∂riemannianVolume I_Y Y) ∧
  (∀ (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯),
    Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trPos y 0 (ψ (col (y, 0)))))) ∧
  (∀ (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯),
    Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trNeg y 0 (χ (col (y, 0))))))

variable (I_X I_Y) in
/-- Unfolding characterization of `HasCollarGreenFormula`. -/
theorem hasCollarGreenFormula_iff
    (col : Y × EuclideanHalfSpace 1 → X)
    (Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y) :
    HasCollarGreenFormula I_X I_Y col Dpos Dneg trPos trNeg ↔
      (∀ (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯) (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯),
        ∫ x, ⟪Dpos.1 ψ x, χ x⟫_ℂ ∂riemannianVolume I_X X -
          ∫ x, ⟪ψ x, Dneg.1 χ x⟫_ℂ ∂riemannianVolume I_X X =
          -∫ y, ⟪trPos y 0 (ψ (col (y, 0))), trNeg y 0 (χ (col (y, 0)))⟫_ℂ
            ∂riemannianVolume I_Y Y) ∧
      (∀ (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯),
        Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trPos y 0 (ψ (col (y, 0)))))) ∧
      (∀ (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯),
        Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trNeg y 0 (χ (col (y, 0)))))) := by
  rfl

section Projections

variable {col : Y × EuclideanHalfSpace 1 → X}
  {Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1}
  {trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y}
  {trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y}

/-- Green integration-by-parts identity extracted from `HasCollarGreenFormula`. -/
theorem HasCollarGreenFormula.green_identity
    (h : HasCollarGreenFormula I_X I_Y col Dpos Dneg trPos trNeg)
    (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯) (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯) :
    ∫ x, ⟪Dpos.1 ψ x, χ x⟫_ℂ ∂riemannianVolume I_X X -
        ∫ x, ⟪ψ x, Dneg.1 χ x⟫_ℂ ∂riemannianVolume I_X X =
      -∫ y, ⟪trPos y 0 (ψ (col (y, 0))), trNeg y 0 (χ (col (y, 0)))⟫_ℂ
        ∂riemannianVolume I_Y Y :=
  h.1 ψ χ

/-- Continuity of the positive-chirality boundary trace extracted from `HasCollarGreenFormula`. -/
theorem HasCollarGreenFormula.continuous_trace_pos
    (h : HasCollarGreenFormula I_X I_Y col Dpos Dneg trPos trNeg)
    (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯) :
    Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trPos y 0 (ψ (col (y, 0))))) :=
  h.2.1 ψ

/-- Continuity of the negative-chirality boundary trace extracted from `HasCollarGreenFormula`. -/
theorem HasCollarGreenFormula.continuous_trace_neg
    (h : HasCollarGreenFormula I_X I_Y col Dpos Dneg trPos trNeg)
    (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯) :
    Continuous (fun y : Y ↦ TotalSpace.mk' Fpos y (trNeg y 0 (χ (col (y, 0))))) :=
  h.2.2 χ

end Projections

end CollarGreenFormulaAPI

section BoundaryDiracEigenbasis

variable {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [CompactSpace Y]
  [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold I_Y ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
  [IsContinuousRiemannianBundle E_Y (fun y : Y ↦ TangentSpace I_Y y)]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {S_Y : Y → Type*} [TopologicalSpace (TotalSpace Fpos S_Y)]
  [∀ y, NormedAddCommGroup (S_Y y)] [∀ y, InnerProductSpace ℂ (S_Y y)]
  [FiberBundle Fpos S_Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y]
  [ContMDiffVectorBundle ∞ Fpos S_Y I_Y]

variable (I_Y) in
/-- Complete `L²`-orthonormal smooth eigenbasis `φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯` of a `ℂ`-linear
elliptic formally self-adjoint boundary Dirac operator `A` on a closed manifold `Y`. -/
def IsBoundaryDiracEigenbasis
    (A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) : Prop :=
  IsEllipticDifferentialOperator A ∧
  (∀ (c : ℂ) (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯), A.1 (c • s) = c • A.1 s) ∧
  (∀ s t : Cₛ^∞⟮I_Y; Fpos, S_Y⟯,
    ∫ y, ⟪A.1 s y, t y⟫_ℂ ∂riemannianVolume I_Y Y =
      ∫ y, ⟪s y, A.1 t y⟫_ℂ ∂riemannianVolume I_Y Y) ∧
  (∀ i : ι, A.1 (φ i) = (lam i : ℂ) • φ i) ∧
  (∀ i : ι, ∫ y, ⟪φ i y, φ i y⟫_ℂ ∂riemannianVolume I_Y Y = 1) ∧
  (∀ i j : ι, i ≠ j → ∫ y, ⟪φ i y, φ j y⟫_ℂ ∂riemannianVolume I_Y Y = 0) ∧
  ∀ u v : Π y : Y, S_Y y,
    Continuous (fun y ↦ TotalSpace.mk' Fpos y (u y)) →
    Continuous (fun y ↦ TotalSpace.mk' Fpos y (v y)) →
    HasSum (fun i : ι ↦
      (starRingEnd ℂ (∫ y, ⟪φ i y, u y⟫_ℂ ∂riemannianVolume I_Y Y)) *
        (∫ y, ⟪φ i y, v y⟫_ℂ ∂riemannianVolume I_Y Y))
      (∫ y, ⟪u y, v y⟫_ℂ ∂riemannianVolume I_Y Y)

variable (I_Y) in
/-- Unfolding characterization of `IsBoundaryDiracEigenbasis`. -/
theorem isBoundaryDiracEigenbasis_iff
    (A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) :
    IsBoundaryDiracEigenbasis I_Y A φ lam ↔
      IsEllipticDifferentialOperator A ∧
      (∀ (c : ℂ) (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯), A.1 (c • s) = c • A.1 s) ∧
      (∀ s t : Cₛ^∞⟮I_Y; Fpos, S_Y⟯,
        ∫ y, ⟪A.1 s y, t y⟫_ℂ ∂riemannianVolume I_Y Y =
          ∫ y, ⟪s y, A.1 t y⟫_ℂ ∂riemannianVolume I_Y Y) ∧
      (∀ i : ι, A.1 (φ i) = (lam i : ℂ) • φ i) ∧
      (∀ i : ι, ∫ y, ⟪φ i y, φ i y⟫_ℂ ∂riemannianVolume I_Y Y = 1) ∧
      (∀ i j : ι, i ≠ j → ∫ y, ⟪φ i y, φ j y⟫_ℂ ∂riemannianVolume I_Y Y = 0) ∧
      ∀ u v : Π y : Y, S_Y y,
        Continuous (fun y ↦ TotalSpace.mk' Fpos y (u y)) →
        Continuous (fun y ↦ TotalSpace.mk' Fpos y (v y)) →
        HasSum (fun i : ι ↦
          (starRingEnd ℂ (∫ y, ⟪φ i y, u y⟫_ℂ ∂riemannianVolume I_Y Y)) *
            (∫ y, ⟪φ i y, v y⟫_ℂ ∂riemannianVolume I_Y Y))
          (∫ y, ⟪u y, v y⟫_ℂ ∂riemannianVolume I_Y Y) := by
  rfl

/-- Ellipticity of `A` extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.isElliptic
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) :
    IsEllipticDifferentialOperator A := h.1

/-- `ℂ`-linearity of `A` extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.map_smul
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) (c : ℂ) (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯) :
    A.1 (c • s) = c • A.1 s := h.2.1 c s

/-- Formal `L²` self-adjointness of `A` extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.integral_inner_eq
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) (s t : Cₛ^∞⟮I_Y; Fpos, S_Y⟯) :
    ∫ y, ⟪A.1 s y, t y⟫_ℂ ∂riemannianVolume I_Y Y =
      ∫ y, ⟪s y, A.1 t y⟫_ℂ ∂riemannianVolume I_Y Y := h.2.2.1 s t

/-- Eigenvalue equation `A (φ i) = lam i • φ i` extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.eigen_eq
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) (i : ι) :
    A.1 (φ i) = (lam i : ℂ) • φ i := h.2.2.2.1 i

/-- Unit `L²` normalization of each eigenmode `φ i` extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.norm_sq_eq_one
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) (i : ι) :
    ∫ y, ⟪φ i y, φ i y⟫_ℂ ∂riemannianVolume I_Y Y = 1 := h.2.2.2.2.1 i

/-- Mutual `L²` orthogonality of distinct eigenmodes extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.inner_eq_zero_of_ne
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) {i j : ι} (hij : i ≠ j) :
    ∫ y, ⟪φ i y, φ j y⟫_ℂ ∂riemannianVolume I_Y Y = 0 := h.2.2.2.2.2.1 i j hij

/-- Parseval identity for continuous sections extracted from `IsBoundaryDiracEigenbasis`. -/
theorem IsBoundaryDiracEigenbasis.hasSum_parseval
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (h : IsBoundaryDiracEigenbasis I_Y A φ lam) {u v : Π y : Y, S_Y y}
    (hu : Continuous (fun y ↦ TotalSpace.mk' Fpos y (u y)))
    (hv : Continuous (fun y ↦ TotalSpace.mk' Fpos y (v y))) :
    HasSum (fun i : ι ↦
      (starRingEnd ℂ (∫ y, ⟪φ i y, u y⟫_ℂ ∂riemannianVolume I_Y Y)) *
        (∫ y, ⟪φ i y, v y⟫_ℂ ∂riemannianVolume I_Y Y))
      (∫ y, ⟪u y, v y⟫_ℂ ∂riemannianVolume I_Y Y) :=
  h.2.2.2.2.2.2 u v hu hv

end BoundaryDiracEigenbasis

section SmoothAPSComplexOps

variable {E_X H_X X E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [TopologicalSpace H_X]
  {I_X : ModelWithCorners ℝ E_X H_X} [TopologicalSpace X] [ChartedSpace H_X X]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold I_Y ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
  [IsContinuousRiemannianBundle E_Y (fun y : Y ↦ TangentSpace I_Y y)]
  {Fpos Fneg : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
  [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
  {Spos : X → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  {Sneg : X → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  {S_Y : Y → Type*} [TopologicalSpace (TotalSpace Fpos S_Y)]
  [∀ y, NormedAddCommGroup (S_Y y)] [∀ y, InnerProductSpace ℂ (S_Y y)]
  [FiberBundle Fpos S_Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y]

variable (I_X I_Y) in
/-- Smooth positive-chirality APS boundary domain `{ψ ∈ Γ(S^+) | P_{≥ 0}(A)(ψ|_Y) = 0}`. -/
def apsSmoothDomainPos (col : Y × EuclideanHalfSpace 1 → X)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) :
    Submodule ℂ Cₛ^∞⟮I_X; Fpos, Spos⟯ where
  carrier := {ψ | ∀ i : ι, 0 ≤ lam i →
    Integrable (fun y : Y ↦ ⟪φ i y, trPos y 0 (ψ (col (y, 0)))⟫_ℂ) (riemannianVolume I_Y Y) ∧
    ∫ y, ⟪φ i y, trPos y 0 (ψ (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y = 0}
  zero_mem' i _ := by simp
  add_mem' {ψ₁ ψ₂} h₁ h₂ i hi := by
    obtain ⟨hint₁, hz₁⟩ := h₁ i hi; obtain ⟨hint₂, hz₂⟩ := h₂ i hi
    have hpt : ∀ y : Y, ⟪φ i y, trPos y 0 ((ψ₁ + ψ₂) (col (y, 0)))⟫_ℂ =
        ⟪φ i y, trPos y 0 (ψ₁ (col (y, 0)))⟫_ℂ + ⟪φ i y, trPos y 0 (ψ₂ (col (y, 0)))⟫_ℂ :=
      fun y ↦ by simp [inner_add_right]
    simp_rw [hpt]; exact ⟨hint₁.add hint₂, by rw [integral_add hint₁ hint₂, hz₁, hz₂, add_zero]⟩
  smul_mem' c {ψ} h i hi := by
    obtain ⟨hint, hz⟩ := h i hi
    have hpt : ∀ y : Y, ⟪φ i y, trPos y 0 ((c • ψ) (col (y, 0)))⟫_ℂ =
        c * ⟪φ i y, trPos y 0 (ψ (col (y, 0)))⟫_ℂ := fun y ↦ by simp [inner_smul_right]
    simp_rw [hpt]; exact ⟨hint.const_mul c, by rw [integral_const_mul, hz, mul_zero]⟩

omit [T2Space Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y] in
/-- Membership characterization for the smooth positive-chirality APS boundary domain. -/
theorem mem_apsSmoothDomainPos_iff (col : Y × EuclideanHalfSpace 1 → X)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ)
    (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯) :
    ψ ∈ apsSmoothDomainPos I_X I_Y col trPos φ lam ↔
      ∀ i : ι, 0 ≤ lam i →
        Integrable (fun y : Y ↦ ⟪φ i y, trPos y 0 (ψ (col (y, 0)))⟫_ℂ)
          (riemannianVolume I_Y Y) ∧
        ∫ y, ⟪φ i y, trPos y 0 (ψ (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y = 0 := by
  rfl

variable (I_X I_Y Fneg) in
/-- Smooth negative-chirality adjoint APS boundary domain
`{χ ∈ Γ(S^-) | P_{> 0}(-A)(σ^* χ|_Y) = 0}`. -/
def apsSmoothDomainNeg (col : Y × EuclideanHalfSpace 1 → X)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) :
    Submodule ℂ Cₛ^∞⟮I_X; Fneg, Sneg⟯ where
  carrier := {χ | ∀ i : ι, lam i < 0 →
    Integrable (fun y : Y ↦ ⟪φ i y, trNeg y 0 (χ (col (y, 0)))⟫_ℂ) (riemannianVolume I_Y Y) ∧
    ∫ y, ⟪φ i y, trNeg y 0 (χ (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y = 0}
  zero_mem' i _ := by simp
  add_mem' {χ₁ χ₂} h₁ h₂ i hi := by
    obtain ⟨hint₁, hz₁⟩ := h₁ i hi; obtain ⟨hint₂, hz₂⟩ := h₂ i hi
    have hpt : ∀ y : Y, ⟪φ i y, trNeg y 0 ((χ₁ + χ₂) (col (y, 0)))⟫_ℂ =
        ⟪φ i y, trNeg y 0 (χ₁ (col (y, 0)))⟫_ℂ + ⟪φ i y, trNeg y 0 (χ₂ (col (y, 0)))⟫_ℂ :=
      fun y ↦ by simp [inner_add_right]
    simp_rw [hpt]; exact ⟨hint₁.add hint₂, by rw [integral_add hint₁ hint₂, hz₁, hz₂, add_zero]⟩
  smul_mem' c {χ} h i hi := by
    obtain ⟨hint, hz⟩ := h i hi
    have hpt : ∀ y : Y, ⟪φ i y, trNeg y 0 ((c • χ) (col (y, 0)))⟫_ℂ =
        c * ⟪φ i y, trNeg y 0 (χ (col (y, 0)))⟫_ℂ := fun y ↦ by simp [inner_smul_right]
    simp_rw [hpt]; exact ⟨hint.const_mul c, by rw [integral_const_mul, hz, mul_zero]⟩

omit [T2Space Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y] in
/-- Membership characterization for the smooth negative-chirality adjoint APS boundary domain. -/
theorem mem_apsSmoothDomainNeg_iff (col : Y × EuclideanHalfSpace 1 → X)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ)
    (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯) :
    χ ∈ apsSmoothDomainNeg I_X I_Y Fneg col trNeg φ lam ↔
      ∀ i : ι, lam i < 0 →
        Integrable (fun y : Y ↦ ⟪φ i y, trNeg y 0 (χ (col (y, 0)))⟫_ℂ)
          (riemannianVolume I_Y Y) ∧
        ∫ y, ⟪φ i y, trNeg y 0 (χ (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y = 0 := by
  rfl

/-- Restriction of a `ℂ`-linear `Dpos` to the smooth APS domain `apsSmoothDomainPos`. -/
def apsComplexOpPos
    {Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1}
    (hlin : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯), Dpos.1 (c • ψ) = c • Dpos.1 ψ)
    (col : Y × EuclideanHalfSpace 1 → X)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) :
    apsSmoothDomainPos I_X I_Y col trPos φ lam →ₗ[ℂ] Cₛ^∞⟮I_X; Fneg, Sneg⟯ where
  toFun ψ := Dpos.1 ψ.1
  map_add' ψ₁ ψ₂ := map_add Dpos.1 ψ₁.1 ψ₂.1
  map_smul' c ψ := hlin c ψ.1

omit [T2Space Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y] in
/-- Evaluation of `apsComplexOpPos` on a smooth APS section. -/
theorem apsComplexOpPos_apply
    {Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1}
    (hlin : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I_X; Fpos, Spos⟯), Dpos.1 (c • ψ) = c • Dpos.1 ψ)
    (col : Y × EuclideanHalfSpace 1 → X)
    (trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ)
    (ψ : apsSmoothDomainPos I_X I_Y col trPos φ lam) :
    apsComplexOpPos hlin col trPos φ lam ψ = Dpos.1 ψ.1 := by
  rfl

/-- Restriction of a `ℂ`-linear `Dneg` to the smooth adjoint APS domain `apsSmoothDomainNeg`. -/
def apsComplexOpNeg
    {Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1}
    (hlin : ∀ (c : ℂ) (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯), Dneg.1 (c • χ) = c • Dneg.1 χ)
    (col : Y × EuclideanHalfSpace 1 → X)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ) :
    apsSmoothDomainNeg I_X I_Y Fneg col trNeg φ lam →ₗ[ℂ] Cₛ^∞⟮I_X; Fpos, Spos⟯ where
  toFun χ := Dneg.1 χ.1
  map_add' χ₁ χ₂ := map_add Dneg.1 χ₁.1 χ₂.1
  map_smul' c χ := hlin c χ.1

omit [T2Space Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y] in
/-- Evaluation of `apsComplexOpNeg` on a smooth adjoint APS section. -/
theorem apsComplexOpNeg_apply
    {Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1}
    (hlin : ∀ (c : ℂ) (χ : Cₛ^∞⟮I_X; Fneg, Sneg⟯), Dneg.1 (c • χ) = c • Dneg.1 χ)
    (col : Y × EuclideanHalfSpace 1 → X)
    (trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y)
    {ι : Type*} (φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯) (lam : ι → ℝ)
    (χ : apsSmoothDomainNeg I_X I_Y Fneg col trNeg φ lam) :
    apsComplexOpNeg hlin col trNeg φ lam χ = Dneg.1 χ.1 := by
  rfl

end SmoothAPSComplexOps

section BoundaryComplexOpAPI

variable {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
  [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
  {S_Y : Y → Type*} [TopologicalSpace (TotalSpace Fpos S_Y)]
  [∀ y, NormedAddCommGroup (S_Y y)] [∀ y, InnerProductSpace ℂ (S_Y y)]
  [FiberBundle Fpos S_Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y]

/-- Packaging of a `ℂ`-linear boundary Dirac operator `A` as a `ℂ`-linear endomorphism of smooth
boundary sections. -/
def boundaryComplexOp
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    (hlin : ∀ (c : ℂ) (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯), A.1 (c • s) = c • A.1 s) :
    Cₛ^∞⟮I_Y; Fpos, S_Y⟯ →ₗ[ℂ] Cₛ^∞⟮I_Y; Fpos, S_Y⟯ where
  toFun := A.1
  map_add' := map_add A.1
  map_smul' := hlin

/-- Evaluation of `boundaryComplexOp` on a smooth boundary section. -/
theorem boundaryComplexOp_apply
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    (hlin : ∀ (c : ℂ) (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯), A.1 (c • s) = c • A.1 s)
    (s : Cₛ^∞⟮I_Y; Fpos, S_Y⟯) :
    boundaryComplexOp hlin s = A.1 s := by
  rfl

end BoundaryComplexOpAPI

/-- **Green's Formal Adjointness on Smooth APS Domains** (proved under standard Lean axioms):
whenever `ψ ∈ apsSmoothDomainPos` (`P_{≥ 0}(A)(ψ|_Y) = 0`) and `χ ∈ apsSmoothDomainNeg`
(`P_{> 0}(-A)(σ^* χ|_Y) = 0`), the boundary flux integral in Green's formula vanishes identically
and `∫_X ⟪Dpos ψ, χ⟫ = ∫_X ⟪ψ, Dneg χ⟫`. -/
theorem integral_aps_green_adjoint {E_X H_X X E_Y H_Y Y : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
    [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
    [TopologicalSpace X] [ChartedSpace H_X X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsManifold I_X ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I_X x)]
    [IsContinuousRiemannianBundle E_X (fun x : X ↦ TangentSpace I_X x)]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
    [TopologicalSpace Y] [ChartedSpace H_Y Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold I_Y ∞ Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
    [IsContinuousRiemannianBundle E_Y (fun y : Y ↦ TangentSpace I_Y y)]
    {Fpos Fneg : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [FiniteDimensional ℂ Fpos] [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
    {Spos : X → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    {Sneg : X → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    {S_Y : Y → Type*} [TopologicalSpace (TotalSpace Fpos S_Y)]
    [∀ y, NormedAddCommGroup (S_Y y)] [∀ y, InnerProductSpace ℂ (S_Y y)]
    [FiberBundle Fpos S_Y] [VectorBundle ℝ Fpos S_Y] [VectorBundle ℂ Fpos S_Y]
    [ContMDiffVectorBundle ∞ Fpos S_Y I_Y]
    {col : Y × EuclideanHalfSpace 1 → X}
    {Dpos : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I_X, X; ℝ⟯ Cₛ^∞⟮I_X; Fneg, Sneg⟯ Cₛ^∞⟮I_X; Fpos, Spos⟯ 1}
    {A : differentialOperators ℝ C^∞⟮I_Y, Y; ℝ⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ Cₛ^∞⟮I_Y; Fpos, S_Y⟯ 1}
    {trPos : ∀ (y : Y) (u : EuclideanHalfSpace 1), Spos (col (y, u)) →ₗᵢ[ℂ] S_Y y}
    {trNeg : ∀ (y : Y) (u : EuclideanHalfSpace 1), Sneg (col (y, u)) →ₗᵢ[ℂ] S_Y y}
    (hGreen : HasCollarGreenFormula I_X I_Y col Dpos Dneg trPos trNeg)
    {ι : Type*} {φ : ι → Cₛ^∞⟮I_Y; Fpos, S_Y⟯} {lam : ι → ℝ}
    (hEig : IsBoundaryDiracEigenbasis I_Y A φ lam)
    (ψ : apsSmoothDomainPos I_X I_Y col trPos φ lam)
    (χ : apsSmoothDomainNeg I_X I_Y Fneg col trNeg φ lam) :
    ∫ x, ⟪Dpos.1 ψ.1 x, χ.1 x⟫_ℂ ∂riemannianVolume I_X X =
      ∫ x, ⟪ψ.1 x, Dneg.1 χ.1 x⟫_ℂ ∂riemannianVolume I_X X := by
  have hdiff := hGreen.1 ψ.1 χ.1
  have hparseval := hEig.2.2.2.2.2.2
    (fun y ↦ trPos y 0 (ψ.1 (col (y, 0)))) (fun y ↦ trNeg y 0 (χ.1 (col (y, 0))))
    (hGreen.2.1 ψ.1) (hGreen.2.2 χ.1)
  have hzero_term : (fun i : ι ↦
      (starRingEnd ℂ (∫ y, ⟪φ i y, trPos y 0 (ψ.1 (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y)) *
      (∫ y, ⟪φ i y, trNeg y 0 (χ.1 (col (y, 0)))⟫_ℂ ∂riemannianVolume I_Y Y)) = 0 := by
    ext i
    by_cases hi : 0 ≤ lam i
    · rw [(ψ.2 i hi).2, map_zero, zero_mul]; rfl
    · rw [(χ.2 i (lt_of_not_ge hi)).2, mul_zero]; rfl
  rw [hzero_term] at hparseval
  have hbdy_zero : ∫ y, ⟪trPos y 0 (ψ.1 (col (y, 0))), trNeg y 0 (χ.1 (col (y, 0)))⟫_ℂ
      ∂riemannianVolume I_Y Y = 0 := hparseval.unique hasSum_zero
  rw [hbdy_zero, neg_zero, sub_eq_zero] at hdiff; exact hdiff

end APSGreenAdjointness

/-! ### 4. Flat Circle Hurwitz Eta Witness and Boundary Sharpness Counterexample -/

section CircleHurwitzWitness

/-- Eigenvalue sequence `n + θ` (`n : ℤ`) of the twisted circle Dirac operator
`A_θ = -i ∂_x + θ` on `S¹ = ℝ / 2πℤ`. -/
def circleDiracEigenval (θ : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) + θ

/-- Definitional unfolding of `circleDiracEigenval`. -/
@[simp, grind =]
theorem circleDiracEigenval_apply (θ : ℝ) (n : ℤ) :
    circleDiracEigenval θ n = (n : ℝ) + θ := by
  rfl

/-- For `θ ∈ (0, 1)`, every eigenvalue `n + θ` (`n : ℤ`) is non-zero (`ker A_θ = 0`). -/
theorem circleDiracEigenval_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℤ) :
    circleDiracEigenval θ n ≠ 0 := by
  intro h0
  rw [circleDiracEigenval_apply] at h0
  rcases le_or_gt 0 n with hn | hn
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hθ.1]
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    linarith [hθ.2]

private lemma hasSum_int_of_nat_negSucc {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ℤ → α} {a b : α}
    (ha : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (hb : HasSum (fun m : ℕ ↦ f (Int.negSucc m)) b) :
    HasSum f (a + b) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Nat.cast Int.negSucc
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc m => Sum.inr m
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  have hsum : HasSum (f ∘ e) (a + b) := ha.sum hb
  exact e.hasSum_iff.mp hsum

/-- Canonical `RegularizedDiracSpectrum` for the flat circle Dirac operator `A_θ = -i ∂_x + θ`
(`θ ∈ (0, 1)`), with entire continuation `ζ_H(s, θ) - ζ_H(s, 1 - θ)`. -/
def circleDiracSpectrum (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) : RegularizedDiracSpectrum ℤ where
  lam := circleDiracEigenval θ
  poles := ∅
  zero_notMem_poles := Finset.notMem_empty 0
  sigma0 := 1
  etaFun s := HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) s -
    HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) s
  differentiableOn_etaFun :=
    (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta
      (θ : UnitAddCircle) ((1 - θ : ℝ) : UnitAddCircle)).differentiableOn
  hasSum_etaFun s hs _ := by
    have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
    have h1θ_oo : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h1θ_icc : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨h1θ_oo.1.le, h1θ_oo.2.le⟩
    have hpos : HasSum (fun n : ℕ ↦ spectralEtaTerm (circleDiracEigenval θ (n : ℤ)) s)
        (HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) s) := by
      refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hθ_icc hs).congr_fun fun n ↦ ?_
      have hn_pos : 0 < (n : ℝ) + θ := by linarith [Nat.cast_nonneg (α := ℝ) n, hθ.1]
      rw [circleDiracEigenval_apply, Int.cast_natCast, spectralEtaTerm_of_pos hn_pos,
        Complex.cpow_neg, one_div]
      push_cast; rfl
    have hneg : HasSum (fun m : ℕ ↦ spectralEtaTerm (circleDiracEigenval θ (Int.negSucc m)) s)
        (-HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) s) := by
      refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re h1θ_icc hs).neg.congr_fun fun m ↦ ?_
      have hm_eq : circleDiracEigenval θ (Int.negSucc m) = -((m : ℝ) + (1 - θ)) := by
        rw [circleDiracEigenval_apply, Int.cast_negSucc]
        push_cast; ring
      have hm_pos : 0 < (m : ℝ) + (1 - θ) := by linarith [Nat.cast_nonneg (α := ℝ) m, h1θ_oo.1]
      have hm_neg : -((m : ℝ) + (1 - θ)) < 0 := neg_lt_zero.mpr hm_pos
      rw [hm_eq, spectralEtaTerm_of_neg hm_neg, neg_neg, Complex.cpow_neg, one_div]
      push_cast; rfl
    simpa [sub_eq_add_neg] using hasSum_int_of_nat_negSucc hpos hneg
  eta_zero_im := by
    have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [HurwitzZeta.hurwitzZeta_zero_of_mem_Ioo hθ,
      HurwitzZeta.hurwitzZeta_zero_of_mem_Ioo h1θ]
    norm_num

@[simp, grind =]
theorem circleDiracSpectrum_lam {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleDiracSpectrum θ hθ).lam = circleDiracEigenval θ := by
  rfl

@[simp, grind =]
theorem circleDiracSpectrum_etaFun {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (s : ℂ) :
    (circleDiracSpectrum θ hθ).etaFun s =
      HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) s := by
  rfl

/-- **Eta Invariant of the Flat Circle Dirac Operator `A_θ = -i ∂_x + θ`**: for every
`θ ∈ (0, 1)`, `apsEtaInvariant (circleDiracSpectrum θ hθ) = 1 - 2 * θ`. -/
theorem apsEtaInvariant_circleDiracSpectrum {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    apsEtaInvariant (circleDiracSpectrum θ hθ) = 1 - 2 * θ := by
  have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have heta0 : (circleDiracSpectrum θ hθ).etaFun 0 = ((1 - 2 * θ : ℝ) : ℂ) := by
    rw [circleDiracSpectrum_etaFun, HurwitzZeta.hurwitzZeta_zero_of_mem_Ioo hθ,
      HurwitzZeta.hurwitzZeta_zero_of_mem_Ioo h1θ]
    push_cast; ring
  rw [apsEtaInvariant_def, heta0, Complex.ofReal_re]

/-- **Reduced Eta Invariant of `A_θ = -i ∂_x + θ`**: for `θ ∈ (0, 1)` (where `ker A_θ = 0`),
`apsReducedEta (circleDiracSpectrum θ hθ) 0 = 1 / 2 - θ`. -/
theorem apsReducedEta_circleDiracSpectrum {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    apsReducedEta (circleDiracSpectrum θ hθ) 0 = 1 / 2 - θ := by
  rw [apsReducedEta_def, apsEtaInvariant_circleDiracSpectrum hθ, Nat.cast_zero, add_zero]
  ring

example : apsSpectralFlow (fun _ : Unit ↦ fun r : ℝ ↦ -1 / 2 + r) = 1 := by
  classical
  simp only [apsSpectralFlow]
  have hf1 : (Finset.univ.filter fun _ : Unit ↦ (-1 / 2 + (0 : ℝ) < 0 ∧ 0 ≤ -1 / 2 + (1 : ℝ))) =
      Finset.univ := by
    ext u; simp; norm_num
  have hf2 : (Finset.univ.filter fun _ : Unit ↦ (0 ≤ -1 / 2 + (0 : ℝ) ∧ -1 / 2 + (1 : ℝ) < 0)) =
      ∅ := by
    ext u; simp; norm_num
  rw [hf1, hf2]; simp

/-- **Hypothesis-Sharpness Counterexample (Necessity of the APS Boundary Term `-ξ(A)`)**
(proved under standard Lean axioms):
1. For every `θ ∈ (0, 1)` with `θ ≠ 1 / 2`, `apsEtaInvariant (circleDiracSpectrum θ hθ) ≠ 0`, so
   the boundary spectral asymmetry does not vanish on non-bounding / non-time-reversal-symmetric
   flat connections.
2. On the compact interval `[0, 1]` with boundary `{0, 1}`, the Dirichlet-restricted derivative
   `iccDerivDirichlet` (`f(0) = f(1) = 0`, matching `P_{≥ 0}(0) = id` when both boundary zero modes
   vanish) has analytical index `-1 ≠ 0`, refuting the uncorrected closed-manifold index formula
   `ind = 0` when `∂X ≠ ∅`. -/
theorem aps_sharpness_boundary_correction :
    (∀ θ : ℝ, ∀ hθ : θ ∈ Ioo (0 : ℝ) 1, θ ≠ 1 / 2 →
      apsEtaInvariant (circleDiracSpectrum θ hθ) ≠ 0) ∧
      LinearMap.index (R := ℝ) (M := IccSmoothDirichlet) (N := IccSmooth) iccDerivDirichlet =
        -1 := by
  refine ⟨fun θ hθ hne ↦ ?_, index_iccDerivDirichlet_eq_neg_one⟩
  rw [apsEtaInvariant_circleDiracSpectrum hθ]
  intro h0
  apply hne
  linarith

end CircleHurwitzWitness

end PaperLib.Geometry.IndexTheory
