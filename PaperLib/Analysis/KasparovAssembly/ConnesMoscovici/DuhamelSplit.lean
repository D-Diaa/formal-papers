/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.TransgressionBracket

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted `s`-FTC and General Duhamel Endpoint Trimming for Shifted Simplex Brackets

Establishes arbitrary-radius uniform nuclear-norm bounds, Duhamel-integrand trace bounds,
continuity, integrability, Leibniz differentiation, exact interior-vs-tail Duhamel splitting,
and quantitative endpoint-trimming bounds for `δ`-shifted simplex heat-kernel brackets along a
bounded self-adjoint perturbation path `D_s = D + s V`.

## Main definitions

* `SummableDiracEigenbasis`, `SummableDiracEigenbasis.perturbSpectralConst`, `splitShiftGeneral`.

## Main results

* `uniform_nuclearENorm_heatS_radius`, `uniform_nuclearENorm_diracHeatS_radius`,
  `duhamelSlot_trace_bound_half`, `continuousOn_duhamelSlot_v`, `intervalIntegrable_duhamelSlot`,
  `continuousOn_duhamelSlot_joint`, `continuousOn_duhamelSlot_integral`,
  `hasDerivAt_shiftBracket`, `simplexIntegral_duhamelSlot_sub_shiftDiracBracket`,
  `norm_duhamelSlot_tails_le`, `norm_shiftBracket_weighted_ftc_split_le`,
  `tendsto_shiftBracket_weighted_ftc_split`, `shiftBracket_two_eps_ftc_split`.

## References

* Alain Connes and Henri Moscovici, *The local index formula in noncommutative geometry*,
  Geom. Funct. Anal. **5** (1995), 174–243, doi:10.1007/bf01895667.
* Ezra Getzler, John D. S. Jones, and Scott Petrack, *Differential forms on loop spaces and the
  cyclic bar complex*, Topology **30** (1991), 339–371, doi:10.1016/0040-9383(91)90019-z.
* José M. Gracia-Bondía, Joseph C. Várilly, and Héctor Figueroa,
  *Elements of Noncommutative Geometry*, Birkhäuser, 2001, doi:10.1007/978-1-4612-0005-5.
-/

noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open PaperLib TauCeti.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace PaperLib.Analysis.KasparovAssembly.ConnesMoscovici

/-! ### 1. Summable Dirac Eigenbasis Structure and Generalized Split Shift -/

/-- A self-adjoint operator `dirac` with compact resolvent equipped with an orthonormal eigenbasis
`(basis, eig)`, finite kernel, and `summabilityExp`-summable nonzero eigenvalues (`s₀ ≥ 0`). -/
public structure SummableDiracEigenbasis (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (κ : Type*) where
  /-- The underlying densely defined linear operator. -/
  dirac : H →ₗ.[ℂ] H
  /-- Self-adjointness of `dirac`. -/
  isSelfAdjoint_dirac : IsSelfAdjoint dirac
  /-- Compact resolvent of `dirac`. -/
  hasCompactResolvent_dirac : dirac.HasCompactResolvent
  /-- Orthonormal eigenbasis of `dirac`. -/
  basis : HilbertBasis κ ℂ H
  /-- Real eigenvalue sequence corresponding to `basis`. -/
  eig : κ → ℝ
  /-- Eigenvalue equation `D (b_k) = λ_k b_k` for each `k : κ`. -/
  eig_spec : ∀ k, ∃ hk : basis k ∈ dirac.domain, dirac ⟨basis k, hk⟩ = (eig k : ℂ) • basis k
  /-- Finiteness of the zero-eigenvalue index set. -/
  finite_ker : {k : κ | eig k = 0}.Finite
  /-- Nonnegative spectral summability exponent `s₀ ≥ 0`. -/
  summabilityExp : ℝ
  /-- Nonnegativity of `summabilityExp`. -/
  summabilityExp_nonneg : 0 ≤ summabilityExp
  /-- Summability of `|λ_k|^{-s₀}` over nonzero eigenvalues. -/
  summable_eig_rpow_neg :
    Summable (fun k : κ ↦ if eig k = 0 then (0 : ℝ) else |eig k| ^ (-summabilityExp))

section DuhamelSplit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Perturbation spectral constant `B(S, R, V)` controlling uniform resolvent and nuclear-norm
bounds along `D_s = D + s V` for `|s| ≤ R`. -/
@[expose] public def SummableDiracEigenbasis.perturbSpectralConst {κ : Type*}
    (S : SummableDiracEigenbasis H κ) (R : ℝ) (V : H →L[ℂ] H) : ℝ :=
  2 * ((S.finite_ker.toFinset.card : ℝ) +
    (∑' k : κ, if S.eig k = 0 then (0 : ℝ) else |S.eig k| ^ (-S.summabilityExp)) *
      ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (S.summabilityExp / 2))

/-- The perturbation spectral constant `S.perturbSpectralConst R V` is nonnegative. -/
public theorem SummableDiracEigenbasis.perturbSpectralConst_nonneg {κ : Type*}
    (S : SummableDiracEigenbasis H κ) (R : ℝ) (V : H →L[ℂ] H) :
    0 ≤ S.perturbSpectralConst R V :=
  mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))

/-- Split shift vector obtained from `δ : Fin (m + 1) → ℝ` by splitting slot `j` into left trim
`ηL` at `j.castSucc` and right trim `ηR` at `j.succ`, preserving all remaining entries of `δ`. -/
public def splitShiftGeneral {m : ℕ} (δ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (ηL ηR : ℝ) :
    Fin (m + 2) → ℝ :=
  Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j.succ ηR δ) j.castSucc ηL

/-- Value of `splitShiftGeneral` at `j.succ` is the right trim `ηR`. -/
@[simp] public theorem splitShiftGeneral_succ {m : ℕ} (δ : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (ηL ηR : ℝ) : splitShiftGeneral δ j ηL ηR j.succ = ηR := by
  have hne : j.succ ≠ j.castSucc := fun h ↦ by
    have hval := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hval; omega
  simp [splitShiftGeneral, Function.update_of_ne hne]

/-- Value of `splitShiftGeneral` at `j.castSucc` is the left trim `ηL`. -/
@[simp] public theorem splitShiftGeneral_castSucc {m : ℕ} (δ : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (ηL ηR : ℝ) : splitShiftGeneral δ j ηL ηR j.castSucc = ηL := by simp [splitShiftGeneral]

/-- Positivity of `splitShiftGeneral` whenever `δ`, `ηL`, and `ηR` are positive. -/
public theorem splitShiftGeneral_pos {m : ℕ} {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) (i : Fin (m + 2)) :
    0 < splitShiftGeneral δ j ηL ηR i := by
  by_cases hc : i = j.castSucc
  · subst hc; simpa using hηL
  · by_cases hs : i = j.succ
    · subst hs; simpa using hηR
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hs
      simpa [splitShiftGeneral, Function.update_of_ne hc] using hδ r

/-- Cyclic rotation identity for `splitShiftGeneral` matching the last-coordinate simplex split. -/
public theorem splitShiftGeneral_comp_finRotate_pow {m : ℕ} (δ : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) (ηL ηR : ℝ) :
    (fun i : Fin (m + 2) ↦
        splitShiftGeneral δ j ηL ηR ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) i)) =
      Fin.snoc (Fin.snoc (fun k : Fin m ↦
        δ ((finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) k.castSucc)) ηL) ηR := by
  funext i; refine Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_ (fun k ↦ ?_) r) i
  · rw [finRotate_pow_insert_last, splitShiftGeneral_succ, Fin.snoc_last]
  · rw [finRotate_pow_insert_last_castSucc, splitShiftGeneral_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    have hne : (finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) k.castSucc.castSucc ≠
        j.castSucc := by
      rw [← finRotate_pow_insert_last_castSucc j]; intro h
      have hval := congrArg Fin.val ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _).injective h)
      simp only [Fin.val_castSucc, Fin.val_last] at hval; exact Nat.ne_of_lt k.isLt hval
    unfold splitShiftGeneral
    rw [Function.update_of_ne hne, finRotate_pow_insert_castSucc, Fin.insertNth_apply_succAbove]

/-- Specialization of `splitShiftGeneral` to constant shift `2 * ε` and equal trims `ε, ε`
recovers `splitShift m j ε`. -/
public theorem splitShiftGeneral_const_two_mul {m : ℕ} (j : Fin (m + 1)) (ε : ℝ) :
    splitShiftGeneral (fun _ : Fin (m + 1) ↦ 2 * ε) j ε ε = splitShift m j ε := by
  set ρ : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (j.val + 2)
  have h := (splitShiftGeneral_comp_finRotate_pow (fun _ : Fin (m + 1) ↦ 2 * ε) j ε ε).trans
    (splitShift_comp_finRotate_pow j ε).symm
  funext i; simpa [ρ] using congrFun h (ρ.symm i)

/-! ### 2. Rescaling Helpers and Arbitrary-Radius Nuclear-Norm Bounds -/

private lemma isSelfAdjoint_real_smul {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (c : ℝ) :
    IsSelfAdjoint (c • V) := by rw [IsSelfAdjoint, star_smul, star_trivial, hV.star_eq]

omit [CompleteSpace H] in
private lemma perturbDirac_rescale (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) : perturbDirac D (c • V) (s / c) = perturbDirac D V s :=
  LinearPMap.ext rfl fun _ _ _ ↦ by
    simp only [perturbDirac_def, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
      smul_apply, smul_smul, div_mul_cancel₀ _ hc]

private lemma perturbEig_spec_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) :
    ∀ j, ∃ hj : perturbBasis hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) j ∈
        (perturbDirac D V s).domain,
      perturbDirac D V s ⟨perturbBasis hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) j, hj⟩ =
        (perturbEig hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) j : ℂ) •
          perturbBasis hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) j := by
  rw [← perturbDirac_rescale D V hc s]
  exact perturbEig_spec hD hcomp (isSelfAdjoint_real_smul hV c) (s / c)

private lemma heatS_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    heatS hD hcomp hV s u = heatS hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) u :=
  (heatS_eq_heatOp hD hcomp hV s _ _ (perturbEig_spec_rescale hD hcomp hV hc s) hu).trans
    (heatS_def ..).symm

private lemma diracHeatS_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) {u : ℝ} (hu : 0 < u) :
    diracHeatS hD hcomp hV s u = diracHeatS hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) u :=
  (diracHeatS_eq_diracHeat hD hcomp hV s _ _ (perturbEig_spec_rescale hD hcomp hV hc s) hu).trans
    (diracHeatS_def ..).symm

private lemma rawHeatChainS_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ), (∀ i, 0 ≤ u i) →
      rawHeatChainS hD hcomp hV s X u =
        rawHeatChainS hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) X u
  | 0, _, u, hu => by
      rw [rawHeatChainS_zero, rawHeatChainS_zero, heatS_rescale hD hcomp hV hc s (hu 0)]
  | m + 1, _, u, hu => by
      rw [rawHeatChainS_succ, rawHeatChainS_succ,
        rawHeatChainS_rescale hD hcomp hV hc s _ _ fun i ↦ hu i.castSucc,
        heatS_rescale hD hcomp hV hc s (hu (Fin.last (m + 1)))]

private lemma rawHeatChainSlotS_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ), (∀ i, 0 ≤ u i) →
      ∀ (j : Fin (m + 1)) (M : H →L[ℂ] H),
        rawHeatChainSlotS hD hcomp hV s X u j M =
          rawHeatChainSlotS hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) X u j M
  | 0, _, _, _, _, _ => by rw [rawHeatChainSlotS_zero, rawHeatChainSlotS_zero]
  | m + 1, _, u, hu, j, M => Fin.lastCases
      (by rw [rawHeatChainSlotS_last, rawHeatChainSlotS_last,
            rawHeatChainS_rescale hD hcomp hV hc s _ _ fun i ↦ hu i.castSucc])
      (fun j' ↦ by rw [rawHeatChainSlotS_castSucc, rawHeatChainSlotS_castSucc,
            rawHeatChainSlotS_rescale hD hcomp hV hc s _ _ (fun i ↦ hu i.castSucc) j' M,
            heatS_rescale hD hcomp hV hc s (hu (Fin.last (m + 1)))]) j

private lemma duhamelIntegrand_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) {u v : ℝ} (hv0 : 0 < v) (hvu : v < u) :
    duhamelIntegrand hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) u v =
      (c : ℂ) • duhamelIntegrand hD hcomp hV s u v := by
  have hsub : 0 < u - v := sub_pos.mpr hvu
  rw [duhamelIntegrand_def, duhamelIntegrand_def, ← diracHeatS_rescale hD hcomp hV hc s hv0,
    ← heatS_rescale hD hcomp hV hc s hsub.le, ← heatS_rescale hD hcomp hV hc s hv0.le,
    ← diracHeatS_rescale hD hcomp hV hc s hsub, show c • V = (c : ℂ) • V by ext x; simp]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma shiftBracket_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    shiftBracket hD hcomp hV s t X δ =
      shiftBracket hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) t X δ := by
  rw [shiftBracket_def, shiftBracket_def]
  exact simplexIntegral_congr zero_le_one fun σ hσ ↦ by
    rw [rawHeatChainS_rescale hD hcomp hV hc s X _ fun i ↦
      add_nonneg (mul_nonneg ht ((mem_simplexSet.mp hσ).1 i)) (hδ i)]

private lemma shiftDiracBracket_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {c : ℝ} (hc : c ≠ 0)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (j : Fin (m + 1)) :
    shiftDiracBracket hD hcomp hV s t X δ j =
      shiftDiracBracket hD hcomp (isSelfAdjoint_real_smul hV c) (s / c) t X δ j := by
  rw [shiftDiracBracket_def, shiftDiracBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hu : ∀ i, 0 < t * σ i + δ i := fun i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg ht ((mem_simplexSet.mp hσ).1 i)) (hδ i)
  rw [rawHeatChainSlotS_rescale hD hcomp hV hc s X _ (fun i ↦ (hu i).le) j,
    diracHeatS_rescale hD hcomp hV hc s (hu j)]

private lemma perturbEig_spec_unit_rescale {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ}
    (hs : |s| ≤ R) :
    ∃ r : ℝ, |r| ≤ 1 ∧ ∀ j,
      ∃ hj : perturbBasis hD hcomp hV s j ∈ (perturbDirac D (R • V) r).domain,
        perturbDirac D (R • V) r ⟨perturbBasis hD hcomp hV s j, hj⟩ =
          (perturbEig hD hcomp hV s j : ℂ) • perturbBasis hD hcomp hV s j := by
  rcases eq_or_lt_of_le ((abs_nonneg s).trans hs) with rfl | hR_pos
  · have hs0 : s = 0 := abs_nonpos_iff.mp hs; subst hs0
    refine ⟨0, by norm_num, ?_⟩
    rw [show perturbDirac D ((0 : ℝ) • V) 0 = perturbDirac D V 0 by simp [perturbDirac_zero]]
    exact perturbEig_spec hD hcomp hV 0
  · refine ⟨s / R, by rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact hs, ?_⟩
    rw [perturbDirac_rescale D V hR_pos.ne' s]; exact perturbEig_spec hD hcomp hV s

/-- **Arbitrary-radius uniform nuclear-norm bound for `heatS`** along `|s| ≤ R`, `u > 0`. -/
public theorem uniform_nuclearENorm_heatS_radius {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hs : |s| ≤ R) {u : ℝ} (hu : 0 < u) :
    let q₀ : ℝ := S.summabilityExp / 2 + 1
    IsTraceClass (heatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s u) ∧
    (heatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * S.perturbSpectralConst R V *
        Real.exp u * u ^ (-q₀) := by
  obtain ⟨r, hr, heig'⟩ := perturbEig_spec_unit_rescale S.isSelfAdjoint_dirac
    S.hasCompactResolvent_dirac hV hs
  simpa [heatS_def, SummableDiracEigenbasis.perturbSpectralConst] using
    uniform_nuclearENorm_heatOp_perturbDirac S.isSelfAdjoint_dirac S.basis S.eig S.eig_spec
      S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg hr _ _ heig' hu

/-- **Arbitrary-radius uniform nuclear-norm bound for `diracHeatS`** along `|s| ≤ R`, `u > 0`. -/
public theorem uniform_nuclearENorm_diracHeatS_radius {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hs : |s| ≤ R) {u : ℝ} (hu : 0 < u) :
    let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    IsTraceClass (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s u) ∧
    (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₁).factorial : ℝ)) * S.perturbSpectralConst R V *
        Real.exp u * u ^ (-q₁) := by
  obtain ⟨r, hr, heig'⟩ := perturbEig_spec_unit_rescale S.isSelfAdjoint_dirac
    S.hasCompactResolvent_dirac hV hs
  simpa [diracHeatS_def, SummableDiracEigenbasis.perturbSpectralConst] using
    uniform_nuclearENorm_diracHeat_perturbDirac S.isSelfAdjoint_dirac S.basis S.eig S.eig_spec
      S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg hr _ _ heig' hu

private lemma div_max_half_one_mem_Icc {R s : ℝ} (hs : s ∈ Set.Icc (-R) R) :
    s / max (R / 2) 1 ∈ Set.Icc (-2 : ℝ) 2 := by
  have hc : 0 < max (R / 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRc : R ≤ 2 * max (R / 2) 1 := by linarith [le_max_left (R / 2) 1]
  exact ⟨(le_div_iff₀ hc).mpr (by linarith [hs.1]), (div_le_iff₀ hc).mpr (by linarith [hs.2])⟩

private lemma tendsto_nuclearENorm_diracHeatS_sub_radius {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Icc (-R) R ×ˢ Set.Ioi (0 : ℝ)) :
    Tendsto (fun p : ℝ × ℝ ↦
      (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 p.2 -
        diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p₀.1 p₀.2
          ).nuclearENorm.toReal) (𝓝[Set.Icc (-R) R ×ˢ Set.Ioi (0 : ℝ)] p₀) (𝓝 0) :=
  (tendsto_nuclearENorm_diracHeatS_sub S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac
    S.basis S.eig S.eig_spec S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg
    hV ⟨trivial, hp₀.2⟩).mono_left <|
    nhdsWithin_mono p₀ fun _ hp ↦ ⟨trivial, hp.2⟩

private lemma hasDerivAt_hilbertTrace_rawHeatChainS_all {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (hu : ∀ i, 0 < u i) :
    HasDerivAt (fun r ↦ hilbertTrace
        (rawHeatChainS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV r X u))
      (∑ j : Fin (m + 1), -(∫ v in (0 : ℝ)..(u j),
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          u j (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v))))
      s := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  set c : ℝ := |s| + 1; have hc : 0 < c := by positivity
  have hsc : |s / c| < 2 := by rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]; linarith [abs_nonneg s]
  set hVc := isSelfAdjoint_real_smul hV c
  have hd := (hasDerivAt_hilbertTrace_rawHeatChainS hD hcomp S.basis S.eig S.eig_spec S.finite_ker
    S.summabilityExp_nonneg S.summable_eig_rpow_neg hVc hsc X u hu).scomp s
    (by simpa only [id_eq] using (hasDerivAt_id s).div_const c)
  rw [show (fun r ↦ hilbertTrace (rawHeatChainS hD hcomp hV r X u)) =
      (fun r ↦ hilbertTrace (rawHeatChainS hD hcomp hVc r X u)) ∘ fun x ↦ x / c from
    funext fun r ↦ by rw [Function.comp_apply,
      rawHeatChainS_rescale hD hcomp hV hc.ne' r X u fun i ↦ (hu i).le]]
  convert hd using 1
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_neg, neg_inj, ← intervalIntegral.integral_const_mul]; symm
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ v ∂volume, v ≠ u j)] with v hvu hv_mem
  rw [Set.uIoc_of_le (hu j).le] at hv_mem
  rw [← rawHeatChainSlotS_rescale hD hcomp hV hc.ne' s X u (fun i ↦ (hu i).le) j,
    duhamelIntegrand_rescale hD hcomp hV hc.ne' s hv_mem.1 (lt_of_le_of_ne hv_mem.2 hvu),
    rawHeatChainSlotS_smul, hilbertTrace_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

private lemma continuousOn_shiftBracket_radius {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) :
    ContinuousOn (fun s ↦ shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t X δ)
      (Set.Icc (-R) R) := by
  set c : ℝ := max (R / 2) 1; have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ((continuousOn_shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac S.basis S.eig
    S.eig_spec S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg
    (isSelfAdjoint_real_smul hV c) ht X hδ).comp (continuous_id.div_const c).continuousOn
    fun _ hs ↦ div_max_half_one_mem_Icc hs).congr fun s _ ↦
      shiftBracket_rescale S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV hc.ne' s ht X
        fun i ↦ (hδ i).le

private lemma continuousOn_shiftDiracBracket_radius {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) :
    ContinuousOn (fun s ↦ shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac
        hV s t X δ j) (Set.Icc (-R) R) := by
  set c : ℝ := max (R / 2) 1; have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ((continuousOn_shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac S.basis
    S.eig S.eig_spec S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg
    (isSelfAdjoint_real_smul hV c) ht X hδ j).comp (continuous_id.div_const c).continuousOn
    fun _ hs ↦ div_max_half_one_mem_Icc hs).congr fun s _ ↦
      shiftDiracBracket_rescale S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV hc.ne' s ht X
        hδ j

private lemma continuousOn_shiftBracket_integrand_all {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    ContinuousOn (fun σ ↦ hilbertTrace (rawHeatChainS S.isSelfAdjoint_dirac
        S.hasCompactResolvent_dirac hV s X (fun i ↦ t * σ i + δ i))) (simplexSet m 1) := by
  set c : ℝ := max (|s| / 2) 1; have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact (continuousOn_shiftBracket_integrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac
    S.basis S.eig S.eig_spec S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg
    (isSelfAdjoint_real_smul hV c) (abs_le.mpr (div_max_half_one_mem_Icc (abs_le.mp le_rfl)))
    ht X hδ).congr fun σ hσ ↦ by
      rw [rawHeatChainS_rescale S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV hc.ne' s X _
        fun i ↦ add_nonneg (mul_nonneg ht.le ((mem_simplexSet.mp hσ).1 i)) (hδ i)]

private lemma shiftDiracBracket_comp_finRotate_pow_all {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (j : Fin (m + 1)) (k : ℕ) :
    shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        (fun i ↦ δ ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        ((finRotate (m + 1) ^ k : Equiv.Perm _).symm j) =
      shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t X δ j := by
  set c : ℝ := max (|s| / 2) 1; have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [shiftDiracBracket_rescale S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV hc.ne' s
      ht _ (fun i ↦ hδ _) _,
    shiftDiracBracket_rescale S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV hc.ne' s
      ht X hδ j]
  exact shiftDiracBracket_comp_finRotate_pow S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac
    S.basis S.eig S.eig_spec S.finite_ker S.summabilityExp_nonneg S.summable_eig_rpow_neg
    (isSelfAdjoint_real_smul hV c) (abs_le.mpr (div_max_half_one_mem_Icc (abs_le.mp le_rfl)))
    ht X hδ j k

private lemma continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS_fixed {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) :
    ContinuousOn (fun u : Fin (m + 1) → ℝ ↦
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
          (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j))))
      {u | ∀ i, 0 < u i} :=
  (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS S.isSelfAdjoint_dirac
    S.hasCompactResolvent_dirac S.basis S.eig S.eig_spec S.finite_ker S.summabilityExp_nonneg
    S.summable_eig_rpow_neg hV X j).comp
    (((continuous_const (y := s)).prodMk continuous_id).continuousOn
      (s := {u : Fin (m + 1) → ℝ | ∀ i, 0 < u i}))
    fun _ hu ↦ ⟨trivial, hu⟩

/-! ### 3. Duhamel Slot Bounds, Continuity, and Integrability -/

private lemma norm_hilbertTrace_slot_rightTC {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    {A B : H →L[ℂ] H} {a c : ℝ} (ha : ‖A‖ ≤ a) (hB : IsTraceClass B)
    (hBc : B.nuclearENorm.toReal ≤ c) (hc : 0 ≤ c) :
    IsTraceClass (rawHeatChainSlotS hD hcomp hV s X u j (A * V * B)) ∧
    ‖hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j (A * V * B))‖ ≤
      (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ * (a * c) := by
  set P := rawHeatChainPrefixS hD hcomp hV s X u j; set Q := rawHeatChainSuffixS hD hcomp hV s X u j
  rw [show rawHeatChainSlotS hD hcomp hV s X u j (A * V * B) = (P * A * V) * B * Q by
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix]; noncomm_ring]
  have htc := isTraceClass_mul_right (isTraceClass_mul_left (P * A * V) hB) Q
  refine ⟨htc, ((norm_hilbertTrace_le htc).trans (nuclearENorm_toReal_mul_le _ _ _ hB)).trans ?_⟩
  have hPQ : ‖P‖ * ‖Q‖ ≤ ∏ i : Fin (m + 1), ‖X i‖ :=
    norm_prefix_mul_suffix_le _ _ X u j
  have hL : ‖P * A * V‖ ≤ ‖P‖ * a * ‖V‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (norm_nonneg _))
  have ha0 : 0 ≤ a := (norm_nonneg A).trans ha
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hL hBc ENNReal.toReal_nonneg (by positivity))
    (norm_nonneg Q)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPQ (norm_nonneg V))
    (mul_nonneg ha0 hc)]

private lemma norm_hilbertTrace_slot_leftTC {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    {A B : H →L[ℂ] H} {a c : ℝ} (hA : IsTraceClass A) (hAa : A.nuclearENorm.toReal ≤ a)
    (ha : 0 ≤ a) (hb : ‖B‖ ≤ c) :
    IsTraceClass (rawHeatChainSlotS hD hcomp hV s X u j (A * V * B)) ∧
    ‖hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j (A * V * B))‖ ≤
      (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ * (c * a) := by
  set P := rawHeatChainPrefixS hD hcomp hV s X u j; set Q := rawHeatChainSuffixS hD hcomp hV s X u j
  rw [show rawHeatChainSlotS hD hcomp hV s X u j (A * V * B) = P * A * (V * B * Q) by
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix]; noncomm_ring]
  have htc := isTraceClass_mul_right (isTraceClass_mul_left P hA) (V * B * Q)
  refine ⟨htc, ((norm_hilbertTrace_le htc).trans (nuclearENorm_toReal_mul_le _ _ _ hA)).trans ?_⟩
  have hPQ : ‖P‖ * ‖Q‖ ≤ ∏ i : Fin (m + 1), ‖X i‖ :=
    norm_prefix_mul_suffix_le _ _ X u j
  have hR : ‖V * B * Q‖ ≤ ‖V‖ * c * ‖Q‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _))
  have hc0 : 0 ≤ c := (norm_nonneg B).trans hb
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hAa (norm_nonneg P)) hR (norm_nonneg _)
    (by positivity)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPQ (norm_nonneg V))
    (mul_nonneg hc0 ha)]

private lemma nuclearENorm_le_box {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s a_min : ℝ} (a_max : ℝ) {w : ℝ} (hs : |s| ≤ R)
    (hmin : 0 < a_min) (h1 : a_min ≤ w) (h2 : w ≤ a_max) :
    let q₀ : ℝ := S.summabilityExp / 2 + 1; let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    let B : ℝ := S.perturbSpectralConst R V
    (IsTraceClass (heatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s w) ∧
      (heatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s w).nuclearENorm.toReal ≤
        (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₀)) ∧
    (IsTraceClass (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s w) ∧
      (diracHeatS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s w).nuclearENorm.toReal ≤
        (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₁)) := by
  have hB_nn := S.perturbSpectralConst_nonneg R V; have hs₀ := S.summabilityExp_nonneg
  have hw0 : 0 < w := lt_of_lt_of_le hmin h1
  have hH := uniform_nuclearENorm_heatS_radius S hV hs hw0
  have hDH := uniform_nuclearENorm_diracHeatS_radius S hV hs hw0
  exact ⟨⟨hH.1, hH.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2)
      (by positivity)) (Real.rpow_le_rpow_of_nonpos hmin h1 (by linarith)) (by positivity)
      (by positivity))⟩,
    ⟨hDH.1, hDH.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2)
      (by positivity)) (Real.rpow_le_rpow_of_nonpos hmin h1 (by linarith)) (by positivity)
      (by positivity))⟩⟩

private lemma norm_hilbertTrace_duhamel_box {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s a_min a_max : ℝ} (hs : |s| ≤ R)
    (hmin : 0 < a_min) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {v : ℝ} :
    let q₀ : ℝ := S.summabilityExp / 2 + 1; let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    let B : ℝ := S.perturbSpectralConst R V
    let CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₀)
    let CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₁)
    (0 < v → a_min ≤ u j - v → u j - v ≤ a_max →
      ‖hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v))‖ ≤
        (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ * (2 * CH * v ^ (-(1 / 2 : ℝ)) + CDH)) ∧
    (v < u j → a_min ≤ v → v ≤ a_max →
      ‖hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v))‖ ≤
        (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ * (2 * CH * (u j - v) ^ (-(1 / 2 : ℝ)) + CDH)) := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  have hB_nn := S.perturbSpectralConst_nonneg R V
  refine ⟨fun hv0 h1 h2 ↦ ?_, fun hvu h1 h2 ↦ ?_⟩
  · obtain ⟨⟨hH_tc, hH_bd⟩, ⟨hDH_tc, hDH_bd⟩⟩ := nuclearENorm_le_box S hV a_max hs hmin h1 h2
    have h1' := norm_hilbertTrace_slot_rightTC hD hcomp hV s X u j
      (by simpa only [neg_div] using norm_diracHeatS_le_two hD hcomp hV s hv0) hH_tc hH_bd
      (by positivity)
    have h2' := norm_hilbertTrace_slot_rightTC hD hcomp hV s X u j
      (norm_heatS_le_one hD hcomp hV s v) hDH_tc hDH_bd (by positivity)
    rw [duhamelIntegrand_def, rawHeatChainSlotS_add, hilbertTrace_add h1'.1 h2'.1]
    exact (norm_add_le _ _).trans (by linarith [h1'.2, h2'.2])
  · obtain ⟨⟨hH_tc, hH_bd⟩, ⟨hDH_tc, hDH_bd⟩⟩ := nuclearENorm_le_box S hV a_max hs hmin h1 h2
    have h1' := norm_hilbertTrace_slot_leftTC hD hcomp hV s X u j hDH_tc hDH_bd (by positivity)
      (norm_heatS_le_one hD hcomp hV s (u j - v))
    have h2' := norm_hilbertTrace_slot_leftTC hD hcomp hV s X u j hH_tc hH_bd (by positivity)
      (by simpa only [neg_div] using norm_diracHeatS_le_two hD hcomp hV s (sub_pos.mpr hvu))
    rw [duhamelIntegrand_def, rawHeatChainSlotS_add, hilbertTrace_add h1'.1 h2'.1]
    exact (norm_add_le _ _).trans (by linarith [h1'.2, h2'.2])

/-- **Midpoint trace bound for the `j`-th Duhamel slot** at arbitrary radius `R : ℝ` (`|s| ≤ R`). -/
public theorem duhamelSlot_trace_bound_half {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hs : |s| ≤ R)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    {v a_min a_max : ℝ} (hv0 : 0 < v) (hvu : v < u j)
    (hmin : 0 < a_min) (hlo : a_min ≤ u j / 2) (hhi : u j ≤ a_max) :
    let q₀ : ℝ := S.summabilityExp / 2 + 1
    let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    let B : ℝ := S.perturbSpectralConst R V
    let CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₀)
    let CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp a_max * a_min ^ (-q₁)
    ‖hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
        (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v))‖ ≤
      (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ *
        (2 * CH * (v ^ (-(1 / 2 : ℝ)) + (u j - v) ^ (-(1 / 2 : ℝ))) + CDH) := by
  have hB_nn := S.perturbSpectralConst_nonneg R V
  have hP_nn : 0 ≤ ∏ i : Fin (m + 1), ‖X i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hbox := norm_hilbertTrace_duhamel_box S hV (a_max := a_max) hs hmin X u j (v := v)
  have hCH_nn : 0 ≤ (1 + ((Nat.ceil (S.summabilityExp / 2 + 1)).factorial : ℝ)) *
      S.perturbSpectralConst R V * Real.exp a_max * a_min ^ (-(S.summabilityExp / 2 + 1)) := by
    positivity
  rcases le_or_gt v (u j / 2) with hv_le | hv_gt
  · have := hbox.1 hv0 (by linarith) (by linarith)
    have := Real.rpow_nonneg (sub_pos.mpr hvu).le (-(1 / 2 : ℝ))
    nlinarith [mul_nonneg (mul_nonneg hP_nn (norm_nonneg V)) hCH_nn]
  · have := hbox.2 hvu (by linarith) (by linarith)
    have := Real.rpow_nonneg hv0.le (-(1 / 2 : ℝ))
    nlinarith [mul_nonneg (mul_nonneg hP_nn (norm_nonneg V)) hCH_nn]

private lemma continuousOn_duhamelSlot_comp {κ α : Type*} [TopologicalSpace α]
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) {Dom : Set α}
    {sMap : α → ℝ} {uMap : α → Fin (m + 1) → ℝ} {vMap : α → ℝ}
    (hs_cont : Continuous sMap) (huj_cont : Continuous fun x ↦ uMap x j)
    (hv_cont : Continuous vMap)
    (hP : ContinuousOn (fun x ↦ rawHeatChainPrefixS S.isSelfAdjoint_dirac
      S.hasCompactResolvent_dirac hV (sMap x) X (uMap x) j) Dom)
    (hQ : ContinuousOn (fun x ↦ rawHeatChainSuffixS S.isSelfAdjoint_dirac
      S.hasCompactResolvent_dirac hV (sMap x) X (uMap x) j) Dom)
    (hs_mem : ∀ x ∈ Dom, sMap x ∈ Set.Icc (-R) R)
    (hv_pos : ∀ x ∈ Dom, 0 < vMap x) (hv_lt : ∀ x ∈ Dom, vMap x < uMap x j) :
    ContinuousOn (fun x : α ↦
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV
          (sMap x) X (uMap x) j (duhamelIntegrand S.isSelfAdjoint_dirac
            S.hasCompactResolvent_dirac hV (sMap x) (uMap x j) (vMap x)))) Dom := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  have hgc : Continuous (fun x ↦ uMap x j - vMap x) := huj_cont.sub hv_cont
  have hgc_pos : ∀ x ∈ Dom, 0 < uMap x j - vMap x := fun x hx ↦ sub_pos.mpr (hv_lt x hx)
  have hht : ∀ {g : α → ℝ}, Continuous g → (∀ x ∈ Dom, 0 < g x) →
      ContinuousOn (fun x ↦ heatS hD hcomp hV (sMap x) (g x)) Dom := fun hg hg_pos ↦
    (continuousOn_heatS_prod hD hcomp hV).comp ((hs_cont.prodMk hg).continuousOn (s := Dom))
      fun x hx ↦ ⟨trivial, hg_pos x hx⟩
  have hdh_tend : ∀ {g : α → ℝ}, Continuous g → (∀ x ∈ Dom, 0 < g x) →
      ∀ x₀ ∈ Dom, Tendsto (fun x ↦ (nuclearENorm (diracHeatS hD hcomp hV (sMap x) (g x) -
        diracHeatS hD hcomp hV (sMap x₀) (g x₀))).toReal) (𝓝[Dom] x₀) (𝓝 0) :=
    fun hg hg_pos x₀ hx₀ ↦ (tendsto_nuclearENorm_diracHeatS_sub_radius S hV R
      (p₀ := (sMap x₀, _)) ⟨hs_mem x₀ hx₀, hg_pos x₀ hx₀⟩).comp
      ((hs_cont.prodMk hg).continuousWithinAt.tendsto_nhdsWithin fun x hx ↦
        ⟨hs_mem x hx, hg_pos x hx⟩)
  have h1 := continuousOn_hilbertTrace_mul_of_nuclear hP
    (((continuousOn_const (c := V)).mul (hht hgc hgc_pos)).mul hQ)
    (fun x hx ↦ (uniform_nuclearENorm_diracHeatS_radius S hV (abs_le.mpr (hs_mem x hx))
      (hv_pos x hx)).1) (hdh_tend hv_cont hv_pos)
  have h2 := continuousOn_hilbertTrace_mul_of_nuclear
    ((hP.mul (hht hv_cont hv_pos)).mul (continuousOn_const (c := V))) hQ
    (fun x hx ↦ (uniform_nuclearENorm_diracHeatS_radius S hV (abs_le.mpr (hs_mem x hx))
      (hgc_pos x hx)).1) (hdh_tend hgc hgc_pos)
  refine (h1.add h2).congr fun x hx ↦ ?_
  have htc1 : IsTraceClass (rawHeatChainSlotS hD hcomp hV (sMap x) X (uMap x) j
      (diracHeatS hD hcomp hV (sMap x) (vMap x) * V *
        heatS hD hcomp hV (sMap x) (uMap x j - vMap x))) := by
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix]
    exact isTraceClass_mul_right (isTraceClass_mul_left _ (isTraceClass_mul_right
      (isTraceClass_mul_right (uniform_nuclearENorm_diracHeatS_radius S hV
        (abs_le.mpr (hs_mem x hx)) (hv_pos x hx)).1 _) _)) _
  have htc2 : IsTraceClass (rawHeatChainSlotS hD hcomp hV (sMap x) X (uMap x) j
      (heatS hD hcomp hV (sMap x) (vMap x) * V *
        diracHeatS hD hcomp hV (sMap x) (uMap x j - vMap x))) := by
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix]
    exact isTraceClass_mul_right (isTraceClass_mul_left _ (isTraceClass_mul_left _
      (uniform_nuclearENorm_diracHeatS_radius S hV (abs_le.mpr (hs_mem x hx))
        (hgc_pos x hx)).1)) _
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [duhamelIntegrand_def, rawHeatChainSlotS_add, hilbertTrace_add htc1 htc2]
  congr 2 <;> (rw [rawHeatChainSlotS_eq_prefix_mul_suffix]; simp only [mul_assoc])

/-- Continuity in `v ∈ (0, u j)` of the traced Duhamel slot integrand at any `s : ℝ`. -/
public theorem continuousOn_duhamelSlot_v {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ContinuousOn (fun v : ℝ ↦
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v)))
      (Set.Ioo (0 : ℝ) (u j)) :=
  continuousOn_duhamelSlot_comp S hV |s| X j (uMap := fun _ ↦ u) continuous_const continuous_const
    continuous_id continuousOn_const continuousOn_const (fun _ _ ↦ abs_le.mp le_rfl)
    (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2)

/-- Interval integrability on `[0, u j]` of the traced Duhamel slot integrand at any `s : ℝ`
and `u j > 0`. -/
public theorem intervalIntegrable_duhamelSlot {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (hu : 0 < u j) :
    IntervalIntegrable (fun v : ℝ ↦
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X u j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (u j) v)))
      volume 0 (u j) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
  have h1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) volume 0 (u j) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hbound_int : IntegrableOn (fun v : ℝ ↦ (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ *
      (2 * ((1 + ((Nat.ceil (S.summabilityExp / 2 + 1)).factorial : ℝ)) *
        S.perturbSpectralConst |s| V * Real.exp (u j) * (u j / 2) ^ (-(S.summabilityExp / 2 + 1))) *
        (v ^ (-(1 / 2 : ℝ)) + (u j - v) ^ (-(1 / 2 : ℝ))) +
      (1 + ((Nat.ceil (S.summabilityExp / 2 + 1 + 1 / 2)).factorial : ℝ)) *
        S.perturbSpectralConst |s| V * Real.exp (u j) *
        (u j / 2) ^ (-(S.summabilityExp / 2 + 1 + 1 / 2)))) (Set.Ioc 0 (u j)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp
      ((((h1.add (by simpa using (h1.comp_sub_left (u j)).symm)).const_mul _).add
        intervalIntegrable_const).const_mul _)
  refine hbound_int.mono' (by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (continuousOn_duhamelSlot_v S hV s X u j).aestronglyMeasurable measurableSet_Ioo) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ v ∂volume, v ≠ u j)] with v hvne hv
  exact duhamelSlot_trace_bound_half S hV (R := |s|) le_rfl X u j hv.1 (lt_of_le_of_ne hv.2 hvne)
    (half_pos hu) le_rfl le_rfl

/-- Joint continuity in `(s, σ) ∈ [-R, R] × Δ_m` of the rescaled Duhamel slot integrand at any
`τ ∈ (0, 1)`, arbitrary radius `R : ℝ`, `t ≥ 0`, and positive shift `δ : Fin (m + 1) → ℝ`. -/
public theorem continuousOn_duhamelSlot_joint {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 X
          (fun i ↦ t * p.2 i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1
            (t * p.2 j + δ j) ((t * p.2 j + δ j) * τ))))
      (Set.Icc (-R) R ×ˢ simplexSet m 1) := by
  have hu_pos : ∀ p ∈ Set.Icc (-R) R ×ˢ simplexSet m 1, ∀ i, 0 < t * p.2 i + δ i := fun p hp i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg ht ((mem_simplexSet.mp hp.2).1 i)) (hδ i)
  have hu_cont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ fun i ↦ t * p.2 i + δ i) :=
    continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const
  exact continuousOn_duhamelSlot_comp S hV R X j continuous_fst ((continuous_apply j).comp hu_cont)
    (((continuous_apply j).comp hu_cont).mul continuous_const)
    ((continuousOn_rawHeatChainPrefixS_prod S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV X
      j).comp ((continuous_fst.prodMk hu_cont).continuousOn) fun p hp ↦ ⟨trivial, hu_pos p hp⟩)
    ((continuousOn_rawHeatChainSuffixS_prod S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV X
      j).comp ((continuous_fst.prodMk hu_cont).continuousOn) fun p hp ↦ ⟨trivial, hu_pos p hp⟩)
    (fun _ hp ↦ hp.1) (fun p hp ↦ mul_pos (hu_pos p hp j) hτ.1)
    (fun p hp ↦ by nlinarith [hu_pos p hp j, hτ.2])

/-- Joint continuity in `(s, σ) ∈ [-R, R] × Δ_m` of the integrated `j`-th Duhamel slot for
arbitrary radius `R : ℝ`, `t ≥ 0`, and positive shift `δ : Fin (m + 1) → ℝ`. -/
public theorem continuousOn_duhamelSlot_integral {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (R : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) :
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        ∫ v in (0 : ℝ)..(t * p.2 j + δ j),
          hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 X
            (fun i ↦ t * p.2 i + δ i) j
            (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1
              (t * p.2 j + δ j) v)))
      (Set.Icc (-R) R ×ˢ simplexSet m 1) := by
  let Dom : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (-R) R ×ˢ simplexSet m 1
  let u : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun σ i ↦ t * σ i + δ i
  let F : ℝ × (Fin (m + 1) → ℝ) → ℝ → ℂ := fun p τ ↦ hilbertTrace (rawHeatChainSlotS
    S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 X (u p.2) j (duhamelIntegrand
      S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 (u p.2 j) (u p.2 j * τ)))
  have hu_bounds : ∀ σ ∈ simplexSet m 1, ∀ i, δ i ≤ u σ i ∧ u σ i ≤ t + δ i := fun σ hσ i ↦ by
    have hσ' := mem_simplexSet.mp hσ
    have hle1 : σ i ≤ 1 := by
      rw [← hσ'.2]; exact Finset.single_le_sum (fun k _ ↦ hσ'.1 k) (Finset.mem_univ i)
    exact ⟨by dsimp [u]; nlinarith [hσ'.1 i], by dsimp [u]; nlinarith⟩
  set q₀ : ℝ := S.summabilityExp / 2 + 1; set q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
  set B : ℝ := S.perturbSpectralConst R V; set a_min : ℝ := δ j / 2
  have ha_min : 0 < a_min := half_pos (hδ j)
  set CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ j) * a_min ^ (-q₀)
  set CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ j) * a_min ^ (-q₁)
  let bound : ℝ → ℝ := fun τ ↦ (∏ i : Fin (m + 1), ‖X i‖) * ‖V‖ *
    (2 * CH * ((δ j) ^ (-(1 / 2 : ℝ)) * (τ ^ (-(1 / 2 : ℝ)) + (1 - τ) ^ (-(1 / 2 : ℝ)))) + CDH)
  have hB_nn := S.perturbSpectralConst_nonneg R V; have hCH_nn : 0 ≤ CH := by positivity
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), τ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ))] with τ hτ1 hτ
    exact ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ1⟩
  have hF_meas : ∀ p ∈ Dom, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioc 0 1)) := by
    intro p hp; have hu0 : 0 < u p.2 j := lt_of_lt_of_le (hδ j) (hu_bounds p.2 hp.2 j).1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((continuousOn_duhamelSlot_v S hV p.1 X (u p.2) j).comp
      ((continuous_const.mul continuous_id).continuousOn (s := Set.Ioo 0 1)) fun τ hτ ↦
        ⟨mul_pos hu0 hτ.1, by change u p.2 j * τ < u p.2 j; nlinarith [hτ.2]⟩
      ).aestronglyMeasurable measurableSet_Ioo
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((((h1.add (by simpa using (h1.comp_sub_left 1).symm)).const_mul _).const_mul _ |>.add
        intervalIntegrable_const).const_mul _)
  have hF_bd : ∀ p ∈ Dom, ∀ᵐ τ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖F p τ‖ ≤ bound τ := by
    intro p hp; filter_upwards [hae] with τ hτ
    have hu_b := hu_bounds p.2 hp.2 j; have hu0 : 0 < u p.2 j := lt_of_lt_of_le (hδ j) hu_b.1
    refine (duhamelSlot_trace_bound_half S hV (abs_le.mpr hp.1) X (u p.2) j (mul_pos hu0 hτ.1)
      (by nlinarith [hτ.2]) ha_min (by dsimp [a_min]; linarith [hu_b.1]) hu_b.2).trans ?_
    have hr1 : (u p.2 j * τ) ^ (-(1 / 2 : ℝ)) ≤ (δ j) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hu0.le hτ.1.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hδ j) hu_b.1 (by norm_num))
        (Real.rpow_nonneg hτ.1.le _)
    have hr2 : (u p.2 j - u p.2 j * τ) ^ (-(1 / 2 : ℝ)) ≤
        (δ j) ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(1 / 2 : ℝ)) := by
      rw [show u p.2 j - u p.2 j * τ = u p.2 j * (1 - τ) by ring,
        Real.mul_rpow hu0.le (sub_pos.mpr hτ.2).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hδ j) hu_b.1 (by norm_num))
        (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
    dsimp only [bound]; refine mul_le_mul_of_nonneg_left (by nlinarith [hCH_nn])
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hcont_int : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      ∫ τ in Set.Ioc (0 : ℝ) 1, F p τ) Dom :=
    MeasureTheory.continuousOn_of_dominated hF_meas hF_bd hbound_int
      (by filter_upwards [hae] with τ hτ; exact continuousOn_duhamelSlot_joint S hV R ht X hδ j hτ)
  have hu_cont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ ((u p.2 j : ℝ) : ℂ)) Dom :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul ((continuous_apply j).comp
      continuous_snd)).add continuous_const)).continuousOn
  refine (hu_cont.mul hcont_int).congr fun p hp ↦ ?_
  have hu0 : 0 < u p.2 j := lt_of_lt_of_le (hδ j) (hu_bounds p.2 hp.2 j).1
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun v ↦ hilbertTrace (rawHeatChainSlotS
    S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 X (u p.2) j (duhamelIntegrand
      S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV p.1 (u p.2 j) v)))
    (a := (0 : ℝ)) (b := 1) hu0.ne'
  rw [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  dsimp only [Pi.mul_apply]; rw [(intervalIntegral.integral_of_le zero_le_one).symm, hsub,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu0.ne'), one_mul]

/-! ### 4. Differentiation and Exact Interior-vs-Tail Duhamel Splitting -/

/-- **Leibniz differentiation of `shiftBracket`** at arbitrary `s : ℝ`, `t > 0`, and positive
shift vector `δ : Fin (m + 1) → ℝ`. -/
public theorem hasDerivAt_shiftBracket {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) :
    HasDerivAt (fun r ↦ shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV r t X δ)
      (simplexIntegral m (fun σ ↦ ∑ j : Fin (m + 1),
        -(∫ v in (0 : ℝ)..(t * σ j + δ j),
          hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
            (fun i ↦ t * σ i + δ i) j
            (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
              (t * σ j + δ j) v)))) 1) s := by
  set R : ℝ := |s| + 1; have hab := abs_le.mp (le_rfl : |s| ≤ |s|)
  have hsub : Set.Icc (s - 1 / 2) (s + 1 / 2) ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by dsimp [R]; linarith [hab.1]) (by dsimp [R]; linarith [hab.2])
  simp_rw [shiftBracket_def]
  exact hasDerivAt_simplexIntegral zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
    (continuousOn_shiftBracket_integrand_all S hV s ht X fun i ↦ (hδ i).le)
    ((continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_duhamelSlot_integral S hV R ht.le X hδ j).neg).mono
      (Set.prod_mono hsub Set.Subset.rfl))
    (fun r _ σ hσ ↦ hasDerivAt_hilbertTrace_rawHeatChainS_all S hV r X (fun i ↦ t * σ i + δ i)
      fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg ht.le ((mem_simplexSet.mp hσ).1 i)) (hδ i))

private lemma continuousOn_duhamelSlot_mid {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) (hη_sum : ηL + ηR = δ j) :
    ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦ ∫ v in ηL..(t * σ j + ηL),
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j (duhamelIntegrand S.isSelfAdjoint_dirac
            S.hasCompactResolvent_dirac hV s (t * σ j + δ j) v))) (simplexSet m 1) := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  let F : (Fin (m + 1) → ℝ) × ℝ → ℂ := fun q ↦ ((t * q.1 j : ℝ) : ℂ) * hilbertTrace
    (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * q.1 i + δ i) j
      (duhamelIntegrand hD hcomp hV s (t * q.1 j + δ j) (ηL + t * q.1 j * q.2)))
  have hu_cont : Continuous (fun q : (Fin (m + 1) → ℝ) × ℝ ↦ fun i ↦ t * q.1 i + δ i) :=
    continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add continuous_const
  have hu_pos : ∀ q ∈ simplexSet m 1 ×ˢ Set.Icc (0 : ℝ) 1, ∀ i, 0 < t * q.1 i + δ i :=
    fun q hq i ↦ add_pos_of_nonneg_of_pos (mul_nonneg ht.le ((mem_simplexSet.mp hq.1).1 i)) (hδ i)
  have hF_cont : ContinuousOn F (simplexSet m 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_apply j).comp continuous_fst))).continuousOn).mul
      (continuousOn_duhamelSlot_comp S hV |s| X j continuous_const
        ((continuous_apply j).comp hu_cont) (continuous_const.add
          ((continuous_const.mul ((continuous_apply j).comp continuous_fst)).mul continuous_snd))
        ((continuousOn_rawHeatChainPrefixS_prod hD hcomp hV X j).comp
          ((continuous_const.prodMk hu_cont).continuousOn) fun q hq ↦ ⟨trivial, hu_pos q hq⟩)
        ((continuousOn_rawHeatChainSuffixS_prod hD hcomp hV X j).comp
          ((continuous_const.prodMk hu_cont).continuousOn) fun q hq ↦ ⟨trivial, hu_pos q hq⟩)
        (fun _ _ ↦ abs_le.mp le_rfl)
        (fun q hq ↦ by
          have := mul_nonneg ht.le ((mem_simplexSet.mp hq.1).1 j); nlinarith [hq.2.1])
        (fun q hq ↦ by
          have := mul_le_of_le_one_right (mul_nonneg ht.le ((mem_simplexSet.mp hq.1).1 j)) hq.2.2
          linarith))
  obtain ⟨MF, hMF⟩ := (((isCompact_simplexSet m 1).prod isCompact_Icc).image_of_continuousOn
    hF_cont.norm).bddAbove
  have hdom : ContinuousOn (fun σ ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, F (σ, τ)) (simplexSet m 1) :=
    MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max MF 0)
      (fun σ hσ ↦ (hF_cont.comp ((continuous_const.prodMk continuous_id).continuousOn
        (s := Set.Icc 0 1)) fun τ hτ ↦ ⟨hσ, hτ⟩).mono Set.Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc)
      (fun σ hσ ↦ by rw [ae_restrict_iff' measurableSet_Ioc]
                     exact Filter.Eventually.of_forall fun τ hτ ↦ (hMF ⟨(σ, τ),
                       ⟨hσ, Set.Ioc_subset_Icc_self hτ⟩, rfl⟩).trans (le_max_left _ _))
      (integrable_const (max MF 0))
      (by rw [ae_restrict_iff' measurableSet_Ioc]
          exact Filter.Eventually.of_forall fun τ hτ ↦ hF_cont.comp ((continuous_id.prodMk
            continuous_const).continuousOn (s := simplexSet m 1)) fun σ hσ ↦
              ⟨hσ, Set.Ioc_subset_Icc_self hτ⟩)
  refine (hdom.congr fun σ _ ↦ intervalIntegral.integral_of_le zero_le_one).congr fun σ _ ↦ ?_
  dsimp only [F]; by_cases hσj : σ j = 0
  · simp [hσj]
  · have htsj : t * σ j ≠ 0 := mul_ne_zero ht.ne' hσj
    have hsub := intervalIntegral.integral_comp_mul_add (f := fun v ↦ hilbertTrace
      (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ i + δ i) j
        (duhamelIntegrand hD hcomp hV s (t * σ j + δ j) v))) (a := (0 : ℝ)) (b := 1) htsj ηL
    simp only [mul_zero, zero_add, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
    rw [intervalIntegral.integral_const_mul, show (fun τ : ℝ ↦ hilbertTrace (rawHeatChainSlotS hD
      hcomp hV s X (fun i ↦ t * σ i + δ i) j (duhamelIntegrand hD hcomp hV s (t * σ j + δ j)
        (ηL + t * σ j * τ)))) = fun τ ↦ hilbertTrace (rawHeatChainSlotS hD hcomp hV s X
      (fun i ↦ t * σ i + δ i) j (duhamelIntegrand hD hcomp hV s (t * σ j + δ j)
        (t * σ j * τ + ηL))) by funext τ; rw [add_comm ηL],
      hsub, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr htsj), one_mul]

private lemma duhamelSlot_split_pointwise {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) (hη_sum : ηL + ηR = δ j)
    {σ : Fin (m + 1) → ℝ} (hσ : σ ∈ simplexSet m 1) :
    let f : ℝ → ℂ := fun v ↦ hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac
      S.hasCompactResolvent_dirac hV s X (fun i ↦ t * σ i + δ i) j
      (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s (t * σ j + δ j) v))
    (∫ v in (0 : ℝ)..(t * σ j + δ j), f v) - (∫ v in ηL..(t * σ j + ηL), f v) =
      (∫ v in (0 : ℝ)..ηL, f v) + (∫ v in (t * σ j + ηL)..(t * σ j + δ j), f v) := by
  have hσj_nn := (mem_simplexSet.mp hσ).1 j; have huj_pos : 0 < t * σ j + δ j := by nlinarith
  have hint_all := intervalIntegrable_duhamelSlot S hV s X (fun i ↦ t * σ i + δ i) j huj_pos
  have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ t * σ j + δ j → x ∈ Set.uIcc (0 : ℝ) (t * σ j + δ j) :=
    fun x h1 h2 ↦ by rw [Set.uIcc_of_le huj_pos.le]; exact ⟨h1, h2⟩
  have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc (hmem 0 le_rfl huj_pos.le)
    (hmem ηL hηL.le (by nlinarith)))
  have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc (hmem ηL hηL.le (by nlinarith))
    (hmem (t * σ j + ηL) (by nlinarith) (by linarith)))
  have hint3 := hint_all.mono_set (Set.uIcc_subset_uIcc
    (hmem (t * σ j + ηL) (by nlinarith) (by linarith)) (hmem (t * σ j + δ j) huj_pos.le le_rfl))
  linear_combination -(intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3)
    -(intervalIntegral.integral_add_adjacent_intervals hint1 hint2)

/-- **Exact interior-vs-tail Duhamel splitting** for arbitrary `s : ℝ`, `t > 0`, positive shift
`δ : Fin (m + 1) → ℝ`, slot `j`, and positive trims `ηL, ηR` with `ηL + ηR = δ j`. -/
public theorem simplexIntegral_duhamelSlot_sub_shiftDiracBracket {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (j : Fin (m + 1))
    {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) (hη_sum : ηL + ηR = δ j) :
    simplexIntegral m (fun σ ↦ ∫ v in (0 : ℝ)..(t * σ j + δ j),
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
            (t * σ j + δ j) v))) 1 -
      (t : ℂ) *
        (shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
            (Fin.insertNth j.succ V X) (splitShiftGeneral δ j ηL ηR) j.castSucc +
          shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
            (Fin.insertNth j.succ V X) (splitShiftGeneral δ j ηL ηR) j.succ) =
    simplexIntegral m (fun σ ↦
      (∫ v in (0 : ℝ)..ηL,
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
            (t * σ j + δ j) v))) +
      (∫ v in (t * σ j + ηL)..(t * σ j + δ j),
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
            (t * σ j + δ j) v)))) 1 := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  set ρ₁ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.val + 1)
  set ρ₁inv : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (m - j.val)
  set ρ₂ : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (j.val + 2)
  set Y : Fin (m + 1) → (H →L[ℂ] H) := fun r ↦ X (ρ₁ r)
  set d : Fin (m + 2) → ℝ := fun i ↦ splitShiftGeneral δ j ηL ηR (ρ₂ i)
  have hd_pos := splitShiftGeneral_pos hδ j hηL hηR
  have hρ₁_inv : ∀ r : Fin (m + 1), ρ₁inv (ρ₁ r) = r := fun r ↦ by
    ext; rw [val_finRotate_pow (Nat.succ_pos m) (m - j.val),
      val_finRotate_pow (Nat.succ_pos m) (j.val + 1), Nat.mod_add_mod,
      show r.val + (j.val + 1) + (m - j.val) = r.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hρ₁inv_j : ρ₁inv j = Fin.last m := by rw [← finRotate_pow_succ_last j, hρ₁_inv]
  have hpt_duhamel : ∀ (σ' : Fin (m + 1) → ℝ) (w : ℝ), 0 ≤ w → w ≤ σ' j →
      hilbertTrace (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ' i + δ i) j
          (duhamelIntegrand hD hcomp hV s (t * σ' j + δ j) (t * w + ηL))) =
        hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Y V)
          (Fin.snoc (Fin.snoc (fun r : Fin m ↦ t * σ' (ρ₁ r.castSucc) + δ (ρ₁ r.castSucc))
            (t * w + ηL)) (t * (σ' j - w) + ηR)) (Fin.last m).castSucc
          (diracHeatS hD hcomp hV s (t * w + ηL))) +
        hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Y V)
          (Fin.snoc (Fin.snoc (fun r : Fin m ↦ t * σ' (ρ₁ r.castSucc) + δ (ρ₁ r.castSucc))
            (t * w + ηL)) (t * (σ' j - w) + ηR)) (Fin.last (m + 1))
          (diracHeatS hD hcomp hV s (t * (σ' j - w) + ηR))) := fun σ' w hw1 hw2 ↦ by
    have ha : 0 < t * w + ηL := by nlinarith
    have hc : 0 < t * (σ' j - w) + ηR := by nlinarith
    rw [duhamelIntegrand_def, show t * σ' j + δ j - (t * w + ηL) = t * (σ' j - w) + ηR by linarith,
      rawHeatChainSlotS_add]
    have htc1 : IsTraceClass (diracHeatS hD hcomp hV s (t * w + ηL) * V *
        heatS hD hcomp hV s (t * (σ' j - w) + ηR)) := isTraceClass_mul_right
      (isTraceClass_mul_right (uniform_nuclearENorm_diracHeatS_radius S hV (R := |s|) le_rfl ha).1
        V) _
    have htc2 : IsTraceClass (heatS hD hcomp hV s (t * w + ηL) * V *
        diracHeatS hD hcomp hV s (t * (σ' j - w) + ηR)) := isTraceClass_mul_left _
      (uniform_nuclearENorm_diracHeatS_radius S hV (R := |s|) le_rfl hc).1
    rw [hilbertTrace_add
      (by rw [rawHeatChainSlotS_def]; exact isTraceClass_rawHeatChainSlot _ _ _ _ j htc1)
      (by rw [rawHeatChainSlotS_def]; exact isTraceClass_rawHeatChainSlot _ _ _ _ j htc2)]
    have hsym : ρ₁.symm j = Fin.last m :=
      ρ₁.injective (by rw [Equiv.apply_symm_apply, finRotate_pow_succ_last])
    have hr1 := (rawHeatChainSlot_hilbertTrace_finRotate_pow (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) X (fun i ↦ t * σ' i + δ i) j htc1 (j.val + 1)).symm
    have hr2 := (rawHeatChainSlot_hilbertTrace_finRotate_pow (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) X (fun i ↦ t * σ' i + δ i) j htc2 (j.val + 1)).symm
    rw [hsym] at hr1 hr2
    rw [rawHeatChainSlotS_def, rawHeatChainSlotS_def, hr1, hr2, ← rawHeatChainSlotS_def,
      ← rawHeatChainSlotS_def, rawHeatChainSlotS_snoc_last_castSucc (a := t * w + ηL),
      rawHeatChainSlotS_snoc_last_last (c := t * (σ' j - w) + ηR)]
  let g_full : (Fin (m + 1) → ℝ) → ℂ := fun σ ↦ ∫ v in (0 : ℝ)..(t * σ j + δ j),
    hilbertTrace (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ i + δ i) j
      (duhamelIntegrand hD hcomp hV s (t * σ j + δ j) v))
  let g_mid : (Fin (m + 1) → ℝ) → ℂ := fun σ ↦ ∫ v in ηL..(t * σ j + ηL),
    hilbertTrace (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ i + δ i) j
      (duhamelIntegrand hD hcomp hV s (t * σ j + δ j) v))
  have hcont_full : ContinuousOn g_full (simplexSet m 1) :=
    (continuousOn_duhamelSlot_integral S hV |s| ht.le X hδ j).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := simplexSet m 1))
      fun _ hσ ↦ ⟨abs_le.mp le_rfl, hσ⟩
  have hcont_mid := continuousOn_duhamelSlot_mid S hV s ht X hδ j hηL hηR hη_sum
  have hmid_eq : simplexIntegral m g_mid 1 = (t : ℂ) *
      (shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
          (splitShiftGeneral δ j ηL ηR) j.castSucc +
        shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
          (splitShiftGeneral δ j ηL ηR) j.succ) := by
    rw [← shiftDiracBracket_comp_finRotate_pow_all S hV s ht.le (Fin.insertNth j.succ V X)
        hd_pos j.castSucc (j.val + 2),
      ← shiftDiracBracket_comp_finRotate_pow_all S hV s ht.le (Fin.insertNth j.succ V X)
        hd_pos j.succ (j.val + 2), insertNth_succ_comp_finRotate_pow,
      ρ₂.injective (by rw [Equiv.apply_symm_apply, finRotate_pow_insert_last_castSucc] :
        ρ₂ (ρ₂.symm j.castSucc) = ρ₂ (Fin.last m).castSucc),
      ρ₂.injective (by rw [Equiv.apply_symm_apply, finRotate_pow_insert_last] :
        ρ₂ (ρ₂.symm j.succ) = ρ₂ (Fin.last (m + 1)))]
    have hcont_dh : ∀ k : Fin (m + 2), ContinuousOn (fun σ' : Fin (m + 2) → ℝ ↦
        hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Y V) (fun i ↦ t * σ' i + d i) k
          (diracHeatS hD hcomp hV s (t * σ' k + d k)))) (simplexSet (m + 1) 1) := fun k ↦
      (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS_fixed S hV s (Fin.snoc Y V) k).comp
        ((continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).add
          continuous_const).continuousOn (s := simplexSet (m + 1) 1))
        fun σ' hσ' i ↦ add_pos_of_nonneg_of_pos (mul_nonneg ht.le ((mem_simplexSet.mp hσ').1 i))
          (hd_pos (ρ₂ i))
    have hsplit := simplexIntegral_split_last zero_le_one (F := fun σ' : Fin (m + 2) → ℝ ↦
        (t : ℂ) * (hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Y V)
          (fun i ↦ t * σ' i + d i) (Fin.last m).castSucc
          (diracHeatS hD hcomp hV s (t * σ' (Fin.last m).castSucc + d (Fin.last m).castSucc))) +
        hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Y V)
          (fun i ↦ t * σ' i + d i) (Fin.last (m + 1))
          (diracHeatS hD hcomp hV s (t * σ' (Fin.last (m + 1)) + d (Fin.last (m + 1)))))))
      (continuousOn_const.mul ((hcont_dh (Fin.last m).castSucc).add (hcont_dh (Fin.last (m + 1)))))
    rw [shiftDiracBracket_def, shiftDiracBracket_def, ← simplexIntegral_add zero_le_one
      (hcont_dh (Fin.last m).castSucc) (hcont_dh (Fin.last (m + 1))), ← simplexIntegral_const_mul,
      hsplit, ← simplexIntegral_comp_finRotate_pow zero_le_one (m - j.val) hcont_mid]
    refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
    have hσj_eq : (σ ∘ ρ₁inv) j = σ (Fin.last m) := by change σ (ρ₁inv j) = _; rw [hρ₁inv_j]
    have hsub1 := intervalIntegral.integral_comp_mul_add (f := fun v ↦ hilbertTrace
      (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * (σ ∘ ρ₁inv) i + δ i) j
        (duhamelIntegrand hD hcomp hV s (t * (σ ∘ ρ₁inv) j + δ j) v)))
      (a := (0 : ℝ)) (b := σ (Fin.last m)) ht.ne' ηL
    rw [mul_zero, zero_add, Complex.real_smul, Complex.ofReal_inv] at hsub1
    change (∫ v in ηL..(t * (σ ∘ ρ₁inv) j + ηL), hilbertTrace (rawHeatChainSlotS hD hcomp hV s X
      (fun i ↦ t * (σ ∘ ρ₁inv) i + δ i) j
      (duhamelIntegrand hD hcomp hV s (t * (σ ∘ ρ₁inv) j + δ j) v))) = _
    rw [congrArg (fun x ↦ t * x + ηL) hσj_eq,
      show (∫ v in ηL..(t * σ (Fin.last m) + ηL), _) = (t : ℂ) * ∫ w in (0 : ℝ)..(σ (Fin.last m)), _
        by rw [hsub1, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne')],
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le ((mem_simplexSet.mp hσ).1 (Fin.last m))] at hw
    congr 1; rw [hpt_duhamel (σ ∘ ρ₁inv) w hw.1 (by rw [hσj_eq]; exact hw.2)]
    have hd_eq : d = Fin.snoc (Fin.snoc (fun k : Fin m ↦ δ (ρ₁ k.castSucc)) ηL) ηR :=
      splitShiftGeneral_comp_finRotate_pow δ j ηL ηR
    have hu_match : (fun i : Fin (m + 2) ↦ t * simplexSplitLast σ w i + d i) =
        Fin.snoc (Fin.snoc (fun r : Fin m ↦ t * (σ ∘ ρ₁inv) (ρ₁ r.castSucc) + δ (ρ₁ r.castSucc))
          (t * w + ηL)) (t * ((σ ∘ ρ₁inv) j - w) + ηR) := by
      funext i; refine Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_ (fun k ↦ ?_) r) i
      · rw [hd_eq]; simp only [simplexSplitLast_last, Fin.snoc_last]; rw [hσj_eq]
      · rw [hd_eq]; simp
      · rw [hd_eq]; simp only [simplexSplitLast_castSucc_castSucc, Fin.snoc_castSucc,
          Function.comp_apply, hρ₁_inv]
    rw [hu_match, show d (Fin.last m).castSucc = ηL by rw [hd_eq, Fin.snoc_castSucc, Fin.snoc_last],
      show d (Fin.last (m + 1)) = ηR by rw [hd_eq, Fin.snoc_last], hσj_eq]; simp
  rw [← hmid_eq, ← simplexIntegral_sub zero_le_one hcont_full hcont_mid]
  exact simplexIntegral_congr zero_le_one fun σ hσ ↦
    duhamelSlot_split_pointwise S hV s ht X δ j hηL hηR hη_sum hσ

/-! ### 5. Quantitative Endpoint-Tail and Weighted `s`-FTC Bounds -/

private lemma duhamel_tail_other_slot_pt {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {s η : ℝ} (hη0 : 0 < η) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ)
    {i₀ j : Fin (m + 1)} (hij : i₀ ≠ j) {w CH : ℝ} (hw0 : 0 < w) (hbig : η ≤ u j - w)
    (hCH_nn : 0 ≤ CH) (hHi₀_tc : IsTraceClass (heatS hD hcomp hV s (u i₀)))
    (hHi₀_bd : (heatS hD hcomp hV s (u i₀)).nuclearENorm.toReal ≤ CH) :
    let Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
    ‖hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j
        (duhamelIntegrand hD hcomp hV s (u j) w))‖ ≤
      Pnorm * (2 * ‖V‖) * CH * w ^ (-(1 / 2 : ℝ)) +
        Pnorm * (2 * ‖V‖ * η ^ (-(1 / 2 : ℝ))) * CH ∧
    ‖hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j
        (duhamelIntegrand hD hcomp hV s (u j) (u j - w)))‖ ≤
      Pnorm * (2 * ‖V‖) * CH * w ^ (-(1 / 2 : ℝ)) +
        Pnorm * (2 * ‖V‖ * η ^ (-(1 / 2 : ℝ))) * CH := by
  set Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
  have hPnorm_nn : 0 ≤ Pnorm := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hslot_bd : ∀ M : H →L[ℂ] H,
      ‖hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j M)‖ ≤ Pnorm * ‖M‖ * CH := fun M ↦ by
    rw [show rawHeatChainSlotS hD hcomp hV s X u j M = rawHeatChainSlot (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) (Function.update X j (X j * M)) (Function.update u j 0) i₀
      (heatS hD hcomp hV s (u i₀)) by rw [rawHeatChainSlotS_def,
        rawHeatChainSlot_eq_rawHeatChain_update, ← rawHeatChainSlot_heatOp _ _ _ _ i₀,
        Function.update_of_ne hij, heatS_def]]
    have hprod : (∏ i : Fin (m + 1), ‖Function.update X j (X j * M) i‖) ≤ Pnorm * ‖M‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
        show Pnorm * ‖M‖ = (‖X j‖ * ‖M‖) * ∏ i ∈ Finset.univ.erase j, ‖X i‖ by
          dsimp [Pnorm]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring,
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (Finset.prod_nonneg fun _ _ ↦ by simp)
    exact (norm_hilbertTrace_rawHeatChainSlot_le _ _ _ _ i₀ hHi₀_tc).trans
      (mul_le_mul hprod hHi₀_bd ENNReal.toReal_nonneg (by positivity))
  have hrbig : (u j - w) ^ (-(1 / 2 : ℝ)) ≤ η ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hη0 hbig (by norm_num)
  have hduh_bd : ∀ a c : ℝ, 0 < a → 0 < c →
      ‖diracHeatS hD hcomp hV s a * V * heatS hD hcomp hV s c +
        heatS hD hcomp hV s a * V * diracHeatS hD hcomp hV s c‖ ≤
        2 * ‖V‖ * (a ^ (-(1 / 2 : ℝ)) + c ^ (-(1 / 2 : ℝ))) := fun a c ha hc ↦ by
    have hda : ‖diracHeatS hD hcomp hV s a‖ ≤ 2 * a ^ (-(1 / 2 : ℝ)) := by
      simpa only [neg_div] using norm_diracHeatS_le_two hD hcomp hV s ha
    have hdc : ‖diracHeatS hD hcomp hV s c‖ ≤ 2 * c ^ (-(1 / 2 : ℝ)) := by
      simpa only [neg_div] using norm_diracHeatS_le_two hD hcomp hV s hc
    have h1 := (norm_mul_le (diracHeatS hD hcomp hV s a * V) _).trans (mul_le_mul (norm_mul_le _ _)
      (norm_heatS_le_one hD hcomp hV s c) (norm_nonneg _) (by positivity))
    have h2 := (norm_mul_le (heatS hD hcomp hV s a * V) _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_heatS_le_one hD hcomp hV s a)
        (norm_nonneg _))) hdc (norm_nonneg _) (by positivity))
    have := norm_add_le (diracHeatS hD hcomp hV s a * V * heatS hD hcomp hV s c)
      (heatS hD hcomp hV s a * V * diracHeatS hD hcomp hV s c)
    nlinarith [norm_nonneg V]
  have h2V_nn : 0 ≤ 2 * ‖V‖ := mul_nonneg (by norm_num) (norm_nonneg V)
  have hM1 : ‖duhamelIntegrand hD hcomp hV s (u j) w‖ ≤
      2 * ‖V‖ * (w ^ (-(1 / 2 : ℝ)) + η ^ (-(1 / 2 : ℝ))) := by
    rw [duhamelIntegrand_def]; exact (hduh_bd w (u j - w) hw0 (lt_of_lt_of_le hη0 hbig)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrbig) h2V_nn)
  have hM2 : ‖duhamelIntegrand hD hcomp hV s (u j) (u j - w)‖ ≤
      2 * ‖V‖ * (w ^ (-(1 / 2 : ℝ)) + η ^ (-(1 / 2 : ℝ))) := by
    rw [duhamelIntegrand_def, sub_sub_cancel]
    exact (hduh_bd (u j - w) w (lt_of_lt_of_le hη0 hbig) hw0).trans
      (mul_le_mul_of_nonneg_left (by rw [add_comm (w ^ _)]; exact add_le_add hrbig le_rfl) h2V_nn)
  exact ⟨(hslot_bd _).trans (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hPnorm_nn) hCH_nn
      linarith),
    (hslot_bd _).trans (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hPnorm_nn) hCH_nn
      linarith)⟩

private lemma norm_integral_tail_rpow_le {g : ℝ → ℂ} {η K₁ K₂ : ℝ} (hη : 0 < η)
    (hg : ∀ w ∈ Set.Ioo (0 : ℝ) η, ‖g w‖ ≤ K₁ * w ^ (-(1 / 2 : ℝ)) + K₂) :
    ‖∫ w in (0 : ℝ)..η, g w‖ ≤ 2 * K₁ * Real.sqrt η + K₂ * η := by
  have hint_rpow : (∫ v in (0 : ℝ)..η, v ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt η := by
    rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num]; ring
  have h1 : IntervalIntegrable (fun v : ℝ ↦ K₁ * v ^ (-(1 / 2 : ℝ))) volume 0 η :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K₁
  refine (intervalIntegral.norm_integral_le_of_norm_le hη.le (by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ v ∂volume, v ≠ η)] with v hvne hv
    exact hg v ⟨hv.1, lt_of_le_of_ne hv.2 hvne⟩) (h1.add intervalIntegrable_const)).trans ?_
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hint_rpow, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]; linarith

/-- **Quantitative endpoint-tail bound** for arbitrary radius `R : ℝ` (`|s| ≤ R`), `t > 0`,
positive shift `δ` bounded by `δ_max`, and positive trims `ηL, ηR` with `ηL + ηR = δ j`. -/
public theorem norm_duhamelSlot_tails_le {κ : Type*} (S : SummableDiracEigenbasis H κ)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hs : |s| ≤ R)
    {t δ_max : ℝ} (ht : 0 < t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ_pos : ∀ i, 0 < δ i) (hδ_le : ∀ i, δ i ≤ δ_max)
    (j : Fin (m + 1)) {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) (hη_sum : ηL + ηR = δ j)
    {σ : Fin (m + 1) → ℝ} (hσ : σ ∈ simplexSet m 1) :
    let q₀ : ℝ := S.summabilityExp / 2 + 1
    let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    let B : ℝ := S.perturbSpectralConst R V
    let a_min : ℝ := t / ((m + 1 : ℕ) : ℝ)
    let CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₀)
    let CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₁)
    let Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
    ‖(∫ v in (0 : ℝ)..ηL,
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
            (t * σ j + δ j) v))) +
     (∫ v in (t * σ j + ηL)..(t * σ j + δ j),
        hilbertTrace (rawHeatChainSlotS S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s X
          (fun i ↦ t * σ i + δ i) j
          (duhamelIntegrand S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s
            (t * σ j + δ j) v)))‖ ≤
      Pnorm * ‖V‖ *
        (4 * CH * (Real.sqrt ηL + Real.sqrt ηR) +
          (2 * CH + CDH) * (ηL + ηR) +
          2 * CH * (ηL / Real.sqrt ηR + ηR / Real.sqrt ηL)) := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  set q₀ : ℝ := S.summabilityExp / 2 + 1; set q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
  set B : ℝ := S.perturbSpectralConst R V; have hB_nn : 0 ≤ B := S.perturbSpectralConst_nonneg R V
  set a_min : ℝ := t / ((m + 1 : ℕ) : ℝ); have ha_min : 0 < a_min := div_pos ht (by positivity)
  set CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₀)
  set CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₁)
  have hCH_nn : 0 ≤ CH := by positivity
  have hCDH_nn : 0 ≤ CDH := by positivity
  set Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
  have hPnorm_nn : 0 ≤ Pnorm := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hσ' := mem_simplexSet.mp hσ; set u : Fin (m + 1) → ℝ := fun i ↦ t * σ i + δ i
  let f : ℝ → ℂ := fun v ↦ hilbertTrace (rawHeatChainSlotS hD hcomp hV s X u j
    (duhamelIntegrand hD hcomp hV s (u j) v))
  have hu_le : ∀ i, u i ≤ t + δ_max := fun i ↦ by
    have hle1 : σ i ≤ 1 := by
      rw [← hσ'.2]; exact Finset.single_le_sum (fun k _ ↦ hσ'.1 k) (Finset.mem_univ i)
    dsimp [u]; nlinarith [hδ_le i]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), 1 / ((m + 1 : ℕ) : ℝ) ≤ σ i₀ := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
    rw [hσ'.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))] at hlt; exact lt_irrefl _ hlt
  have hi₀_ts : a_min ≤ t * σ i₀ := by
    rw [show a_min = t * (1 / ((m + 1 : ℕ) : ℝ)) by dsimp [a_min]; ring]
    exact mul_le_mul_of_nonneg_left hi₀ ht.le
  have hshift_r :
      (∫ v in (t * σ j + ηL)..(t * σ j + δ j), f v) = ∫ w in (0 : ℝ)..ηR, f (u j - w) := by
    have h1 := intervalIntegral.integral_comp_sub_left f (u j) (a := (0 : ℝ)) (b := ηR)
    rw [show u j - ηR = t * σ j + ηL by dsimp [u]; linarith,
      show u j - 0 = t * σ j + δ j by dsimp [u]; ring] at h1; exact h1.symm
  change ‖(∫ v in (0 : ℝ)..ηL, f v) + (∫ v in (t * σ j + ηL)..(t * σ j + δ j), f v)‖ ≤ _
  rw [hshift_r]
  by_cases hij : i₀ = j
  · subst hij
    have hL_bd : ‖∫ v in (0 : ℝ)..ηL, f v‖ ≤
        Pnorm * ‖V‖ * (4 * CH * Real.sqrt ηL + (2 * CH + CDH) * ηL) := by
      have h := norm_integral_tail_rpow_le (g := f) hηL (K₁ := Pnorm * ‖V‖ * (2 * CH))
        (K₂ := Pnorm * ‖V‖ * (2 * CH + CDH)) fun w hw ↦ by
          have := (norm_hilbertTrace_duhamel_box S hV (a_max := t + δ_max) hs ha_min X u i₀
            (v := w)).1 hw.1 (by dsimp [u]; linarith [hw.2, hηR, hη_sum])
            (by linarith [hu_le i₀, hw.1])
          have : 0 ≤ Pnorm * ‖V‖ * (2 * CH) := (by positivity); linarith
      linarith
    have hR_bd : ‖∫ w in (0 : ℝ)..ηR, f (u i₀ - w)‖ ≤
        Pnorm * ‖V‖ * (4 * CH * Real.sqrt ηR + (2 * CH + CDH) * ηR) := by
      have h := norm_integral_tail_rpow_le (g := fun w ↦ f (u i₀ - w)) hηR
        (K₁ := Pnorm * ‖V‖ * (2 * CH)) (K₂ := Pnorm * ‖V‖ * (2 * CH + CDH)) fun w hw ↦ by
          have hpt := (norm_hilbertTrace_duhamel_box S hV (a_max := t + δ_max) hs ha_min X u i₀
            (v := u i₀ - w)).2 (by linarith [hw.1]) (by dsimp [u]; linarith [hw.2, hηL, hη_sum])
            (by linarith [hu_le i₀, hw.1])
          rw [sub_sub_cancel] at hpt
          have : 0 ≤ Pnorm * ‖V‖ * (2 * CH) := (by positivity); linarith
      linarith
    have : 0 ≤ Pnorm * ‖V‖ * (2 * CH * (ηL / Real.sqrt ηR + ηR / Real.sqrt ηL)) := by positivity
    linarith [norm_add_le (∫ v in (0 : ℝ)..ηL, f v) (∫ w in (0 : ℝ)..ηR, f (u i₀ - w))]
  · obtain ⟨⟨hHi₀_tc, hHi₀_bd⟩, _⟩ := nuclearENorm_le_box S hV (t + δ_max) (w := u i₀) hs ha_min
      (by dsimp [u]; linarith [hδ_pos i₀]) (hu_le i₀)
    have hrpow_div : ∀ {a b : ℝ}, 0 < b → b ^ (-(1 / 2 : ℝ)) * a = a / Real.sqrt b :=
      fun hb ↦ by rw [Real.sqrt_eq_rpow, Real.rpow_neg hb.le, inv_mul_eq_div]
    have hL_bd : ‖∫ v in (0 : ℝ)..ηL, f v‖ ≤
        Pnorm * ‖V‖ * (4 * CH * Real.sqrt ηL + 2 * CH * (ηL / Real.sqrt ηR)) := by
      have h := norm_integral_tail_rpow_le (g := f) hηL (K₁ := Pnorm * (2 * ‖V‖) * CH)
        (K₂ := Pnorm * (2 * ‖V‖ * ηR ^ (-(1 / 2 : ℝ))) * CH) fun w hw ↦
          (duhamel_tail_other_slot_pt hD hcomp hV hηR X u hij hw.1
            (by dsimp [u]; linarith [mul_nonneg ht.le (hσ'.1 j), hw.2, hη_sum])
            hCH_nn hHi₀_tc hHi₀_bd).1
      have : Pnorm * (2 * ‖V‖ * ηR ^ (-(1 / 2 : ℝ))) * CH * ηL =
          Pnorm * ‖V‖ * (2 * CH * (ηL / Real.sqrt ηR)) := by rw [← hrpow_div hηR]; ring
      linarith
    have hR_bd : ‖∫ w in (0 : ℝ)..ηR, f (u j - w)‖ ≤
        Pnorm * ‖V‖ * (4 * CH * Real.sqrt ηR + 2 * CH * (ηR / Real.sqrt ηL)) := by
      have h := norm_integral_tail_rpow_le (g := fun w ↦ f (u j - w)) hηR
        (K₁ := Pnorm * (2 * ‖V‖) * CH) (K₂ := Pnorm * (2 * ‖V‖ * ηL ^ (-(1 / 2 : ℝ))) * CH)
        fun w hw ↦ (duhamel_tail_other_slot_pt hD hcomp hV hηL X u hij hw.1
          (by dsimp [u]; linarith [mul_nonneg ht.le (hσ'.1 j), hw.2, hη_sum])
          hCH_nn hHi₀_tc hHi₀_bd).2
      have : Pnorm * (2 * ‖V‖ * ηL ^ (-(1 / 2 : ℝ))) * CH * ηR =
          Pnorm * ‖V‖ * (2 * CH * (ηR / Real.sqrt ηL)) := by rw [← hrpow_div hηL]; ring
      linarith
    have : 0 ≤ Pnorm * ‖V‖ * ((2 * CH + CDH) * (ηL + ηR)) := by positivity
    linarith [norm_add_le (∫ v in (0 : ℝ)..ηL, f v) (∫ w in (0 : ℝ)..ηR, f (u j - w))]

/-- **Quantitative weighted `s`-FTC endpoint-trimming bound** on any compact interval `[a, b]`
inside `[-R, R]`, for any `C¹` weight `w`, `t > 0`, positive shift `δ : Fin (m + 1) → ℝ`
bounded by `δ_max`, and positive split trims `ηL, ηR : Fin (m + 1) → ℝ` with
`ηL j + ηR j = δ j`. -/
public theorem norm_shiftBracket_weighted_ftc_split_le {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {R a b : ℝ} (hab : a ≤ b) (haR : |a| ≤ R) (hbR : |b| ≤ R)
    {t δ_max : ℝ} (ht : 0 < t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ ηL ηR : Fin (m + 1) → ℝ} (hηL : ∀ j, 0 < ηL j) (hηR : ∀ j, 0 < ηR j)
    (hη_sum : ∀ j, ηL j + ηR j = δ j) (hδ_le : ∀ i, δ i ≤ δ_max)
    {w w' : ℝ → ℂ} (hw_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc a b))
    {Mw : ℝ} (hMw_nn : 0 ≤ Mw) (hMw : ∀ s ∈ Set.Icc a b, ‖w s‖ ≤ Mw) :
    let q₀ : ℝ := S.summabilityExp / 2 + 1
    let q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
    let B : ℝ := S.perturbSpectralConst R V
    let a_min : ℝ := t / ((m + 1 : ℕ) : ℝ)
    let CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₀)
    let CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₁)
    let Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
    ‖(w b * shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV b t X δ -
        w a * shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV a t X δ) -
      ((∫ s in a..b, w' s *
          shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t X δ) -
        (t : ℂ) * ∑ j : Fin (m + 1),
          ∫ s in a..b, w s *
            (shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
                (Fin.insertNth j.succ V X) (splitShiftGeneral δ j (ηL j) (ηR j)) j.castSucc +
              shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
                (Fin.insertNth j.succ V X) (splitShiftGeneral δ j (ηL j) (ηR j)) j.succ))‖ ≤
      (b - a) * (Mw * (1 / (m.factorial : ℝ) * (Pnorm * ‖V‖ * ∑ j : Fin (m + 1),
        (4 * CH * (Real.sqrt (ηL j) + Real.sqrt (ηR j)) +
          (2 * CH + CDH) * δ j +
          2 * CH * (ηL j / Real.sqrt (ηR j) + ηR j / Real.sqrt (ηL j)))))) := by
  set hD := S.isSelfAdjoint_dirac; set hcomp := S.hasCompactResolvent_dirac
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by linarith [hηL i, hηR i, hη_sum i]
  have hab_sub : Set.Icc a b ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (abs_le.mp haR).1 (abs_le.mp hbR).2
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt
  let g_full : ℝ → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℂ := fun s j σ ↦
    ∫ v in (0 : ℝ)..(t * σ j + δ j), hilbertTrace (rawHeatChainSlotS hD hcomp hV s X
      (fun i ↦ t * σ i + δ i) j (duhamelIntegrand hD hcomp hV s (t * σ j + δ j) v))
  let Dfull : ℝ → (Fin (m + 1) → ℝ) → ℂ := fun s σ ↦ ∑ j : Fin (m + 1), -g_full s j σ
  have hD_s_cont : ContinuousOn (fun s ↦ simplexIntegral m (Dfull s) 1) (Set.Icc a b) :=
    (continuousOn_simplexIntegral_fixed (S := Set.Icc (-R) R) zero_le_one
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_duhamelSlot_integral S hV R ht.le X hδ_pos j).neg)).mono hab_sub
  have hB_cont : ContinuousOn (fun s ↦ shiftBracket hD hcomp hV s t X δ) (Set.Icc a b) :=
    (continuousOn_shiftBracket_radius S hV R ht.le X hδ_pos).mono hab_sub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (hw_deriv s (by rwa [Set.uIcc_of_le hab] at hs)).mul
      (hasDerivAt_shiftBracket S hV s ht X hδ_pos))
    ((hw'_cont.mul hB_cont |>.add (hw_cont.mul hD_s_cont)).intervalIntegrable_of_Icc hab)
  dsimp only [Pi.mul_apply] at hftc
  have hint1 : IntervalIntegrable (fun s ↦ w' s * shiftBracket hD hcomp hV s t X δ) volume a b :=
    (hw'_cont.mul hB_cont).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun s ↦ w s * simplexIntegral m (Dfull s) 1) volume a b :=
    (hw_cont.mul hD_s_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  let diracPair : Fin (m + 1) → ℝ → ℂ := fun j s ↦
    shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
      (splitShiftGeneral δ j (ηL j) (ηR j)) j.castSucc +
    shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
      (splitShiftGeneral δ j (ηL j) (ηR j)) j.succ
  have hmid_cont : ∀ j : Fin (m + 1), ContinuousOn (fun s ↦ w s * diracPair j s) (Set.Icc a b) :=
    fun j ↦ hw_cont.mul (((continuousOn_shiftDiracBracket_radius S hV R ht.le _
      (splitShiftGeneral_pos hδ_pos j (hηL j) (hηR j)) j.castSucc).add
      (continuousOn_shiftDiracBracket_radius S hV R ht.le _
        (splitShiftGeneral_pos hδ_pos j (hηL j) (hηR j)) j.succ)).mono hab_sub)
  let Mterm : ℝ → ℂ := fun s ↦ -(t : ℂ) * ∑ j : Fin (m + 1), diracPair j s
  have hdiff_eq :
      (w b * shiftBracket hD hcomp hV b t X δ - w a * shiftBracket hD hcomp hV a t X δ) -
      ((∫ s in a..b, w' s * shiftBracket hD hcomp hV s t X δ) -
        (t : ℂ) * ∑ j : Fin (m + 1), ∫ s in a..b, w s * diracPair j s) =
      ∫ s in a..b, w s * (simplexIntegral m (Dfull s) 1 - Mterm s) := by
    have hre : (fun s ↦ w s * Mterm s) =
        fun s ↦ -(t : ℂ) * ∑ j : Fin (m + 1), w s * diracPair j s := funext fun s ↦ by
      dsimp only [Mterm]; rw [← mul_assoc, mul_comm (w s), mul_assoc, Finset.mul_sum]
    have hsum_int : (∫ s in a..b, w s * Mterm s) =
        -(t : ℂ) * ∑ j : Fin (m + 1), ∫ s in a..b, w s * diracPair j s := by
      rw [hre, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun j _ ↦ (hmid_cont j).intervalIntegrable_of_Icc hab]
    have hM_int : IntervalIntegrable (fun s ↦ w s * Mterm s) volume a b := by
      rw [hre]; exact (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        hmid_cont j)).intervalIntegrable_of_Icc hab
    rw [show (fun s ↦ w s * (simplexIntegral m (Dfull s) 1 - Mterm s)) =
        fun s ↦ w s * simplexIntegral m (Dfull s) 1 - w s * Mterm s from funext fun _ ↦ mul_sub ..,
      intervalIntegral.integral_sub hint2 hM_int, hsum_int]; linear_combination -hftc
  change ‖(w b * shiftBracket hD hcomp hV b t X δ - w a * shiftBracket hD hcomp hV a t X δ) -
      ((∫ s in a..b, w' s * shiftBracket hD hcomp hV s t X δ) -
        (t : ℂ) * ∑ j : Fin (m + 1), ∫ s in a..b, w s * diracPair j s)‖ ≤ _; rw [hdiff_eq]
  set q₀ : ℝ := S.summabilityExp / 2 + 1; set q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
  set B : ℝ := S.perturbSpectralConst R V; set a_min : ℝ := t / ((m + 1 : ℕ) : ℝ)
  set CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₀)
  set CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₁)
  set Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
  have hB_nn := S.perturbSpectralConst_nonneg R V; have ha_min : 0 < a_min := by positivity
  have hCH_nn : 0 ≤ CH := (by positivity); have hCDH_nn : 0 ≤ CDH := by positivity
  have hPnorm_nn : 0 ≤ Pnorm := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  set tailTerm : Fin (m + 1) → ℝ := fun j ↦
    4 * CH * (Real.sqrt (ηL j) + Real.sqrt (ηR j)) + (2 * CH + CDH) * δ j +
      2 * CH * (ηL j / Real.sqrt (ηR j) + ηR j / Real.sqrt (ηL j))
  set Ctot : ℝ := Mw * (1 / (m.factorial : ℝ) * (Pnorm * ‖V‖ * ∑ j : Fin (m + 1), tailTerm j))
  have hpoint_bd : ∀ s ∈ Set.Icc a b, ‖w s * (simplexIntegral m (Dfull s) 1 - Mterm s)‖ ≤ Ctot :=
    fun s hs ↦ by
      have hsR : |s| ≤ R := abs_le.mpr (hab_sub hs)
      have hcont_full : ∀ j : Fin (m + 1), ContinuousOn (g_full s j) (simplexSet m 1) := fun j ↦
        (continuousOn_duhamelSlot_integral S hV R ht.le X hδ_pos j).comp
          ((continuous_const.prodMk continuous_id).continuousOn (s := simplexSet m 1))
          fun _ hσ ↦ ⟨hab_sub hs, hσ⟩
      have hslot_bd : ∀ j : Fin (m + 1),
          ‖simplexIntegral m (g_full s j) 1 - (t : ℂ) * diracPair j s‖ ≤
            1 / (m.factorial : ℝ) * (Pnorm * ‖V‖ * tailTerm j) := fun j ↦ by
        rw [simplexIntegral_duhamelSlot_sub_shiftDiracBracket S hV s ht X hδ_pos j (hηL j) (hηR j)
          (hη_sum j)]
        have hcont_tail := ((hcont_full j).sub (continuousOn_duhamelSlot_mid S hV s ht X hδ_pos j
          (hηL j) (hηR j) (hη_sum j))).congr fun σ hσ ↦
            (duhamelSlot_split_pointwise S hV s ht X δ j (hηL j) (hηR j) (hη_sum j) hσ).symm
        have htt : 0 ≤ tailTerm j := by have := hδ_pos j; have := hηL j; have := hηR j; positivity
        simpa only [one_pow, one_mul] using norm_simplexIntegral_le zero_le_one
          (mul_nonneg (mul_nonneg hPnorm_nn (norm_nonneg V)) htt) hcont_tail fun σ hσ ↦ by
            simpa only [hη_sum j] using norm_duhamelSlot_tails_le S hV hsR ht X hδ_pos hδ_le j
              (hηL j) (hηR j) (hη_sum j) hσ
      have hDfull_eq : simplexIntegral m (Dfull s) 1 - Mterm s =
          -∑ j : Fin (m + 1), (simplexIntegral m (g_full s j) 1 - (t : ℂ) * diracPair j s) := by
        have h1 :
            simplexIntegral m (Dfull s) 1 = ∑ j : Fin (m + 1), -simplexIntegral m (g_full s j) 1 :=
          by
            change simplexIntegral m (fun σ ↦ ∑ j : Fin (m + 1), (-g_full s j) σ) 1 = _
            rw [simplexIntegral_finset_sum Finset.univ zero_le_one fun j _ ↦ (hcont_full j).neg]
            exact Finset.sum_congr rfl fun j _ ↦ simplexIntegral_neg m 1 (g_full s j)
        rw [h1]; simp only [Mterm, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          neg_mul, neg_sub]; ring
      rw [norm_mul]; refine mul_le_mul (hMw s hs) ?_ (norm_nonneg _) hMw_nn
      rw [hDfull_eq, norm_neg]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hslot_bd j).trans (by
        rw [← Finset.mul_sum, ← Finset.mul_sum]))
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := Ctot)
    fun s hs ↦ by rw [Set.uIoc_of_le hab] at hs; exact hpoint_bd s ⟨hs.1.le, hs.2⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm Ctot (b - a)] at hfinal

/-! ### 6. Asymptotic `O(√ε)` Weighted `s`-FTC Splitting -/

/-- **Asymptotic weighted `s`-FTC splitting with `O(√ε)` endpoint trimming** on any compact
interval `[a, b]` (`a ≤ b`) and for any positive shift-split weights `α, β : Fin (m + 1) → ℝ`:
setting `δ_ε i = (α i + β i) * ε`, the trimmed remainder tends to `0` as `ε → 0⁺`. -/
public theorem tendsto_shiftBracket_weighted_ftc_split {κ : Type*}
    (S : SummableDiracEigenbasis H κ) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {α β : Fin (m + 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    {w w' : ℝ → ℂ} (hw_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc a b)) :
    Tendsto (fun ε : ℝ ↦
        (w b * shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV b t X
            (fun i ↦ (α i + β i) * ε) -
          w a * shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV a t X
            (fun i ↦ (α i + β i) * ε)) -
        ((∫ s in a..b, w' s *
            shiftBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t X
              (fun i ↦ (α i + β i) * ε)) -
          (t : ℂ) * ∑ j : Fin (m + 1),
            ∫ s in a..b, w s *
              (shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
                  (Fin.insertNth j.succ V X)
                  (splitShiftGeneral (fun i ↦ (α i + β i) * ε) j (α j * ε) (β j * ε)) j.castSucc +
                shiftDiracBracket S.isSelfAdjoint_dirac S.hasCompactResolvent_dirac hV s t
                  (Fin.insertNth j.succ V X)
                  (splitShiftGeneral (fun i ↦ (α i + β i) * ε) j (α j * ε) (β j * ε)) j.succ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc.image_of_continuousOn hw_cont.norm).bddAbove
  set Mw : ℝ := max Cw 0; have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw : ∀ s ∈ Set.Icc a b, ‖w s‖ ≤ Mw := fun s hs ↦ (hCw ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  set R : ℝ := max |a| |b|; set δ_max : ℝ := ∑ i : Fin (m + 1), (α i + β i)
  set q₀ : ℝ := S.summabilityExp / 2 + 1; set q₁ : ℝ := S.summabilityExp / 2 + 1 + 1 / 2
  set B : ℝ := S.perturbSpectralConst R V; set a_min : ℝ := t / ((m + 1 : ℕ) : ℝ)
  set CH : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₀)
  set CDH : ℝ := (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp (t + δ_max) * a_min ^ (-q₁)
  set Pnorm : ℝ := ∏ i : Fin (m + 1), ‖X i‖
  have hsq : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hmul_sq : ∀ {c : ℝ}, 0 < c → Tendsto (fun ε : ℝ ↦ Real.sqrt (c * ε)) (𝓝[>] 0) (𝓝 0) :=
    fun {c} hc ↦ by
      simpa [Real.sqrt_mul hc.le] using (tendsto_const_nhds (x := Real.sqrt c)).mul hsq
  have hdiv_sq : ∀ {c d : ℝ}, 0 < d →
      Tendsto (fun ε : ℝ ↦ (c * ε) / Real.sqrt (d * ε)) (𝓝[>] 0) (𝓝 0) := fun {c d} hd ↦ by
    refine (by simpa using (tendsto_const_nhds (x := c / Real.sqrt d)).mul hsq :
      Tendsto (fun ε : ℝ ↦ (c / Real.sqrt d) * Real.sqrt ε) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.sqrt_mul hd.le ε]; have h1 := (Real.sqrt_pos.mpr hε).ne'
    have h2 := (Real.sqrt_pos.mpr hd).ne'; field_simp [h1, h2]; rw [Real.sq_sqrt hε.le]
  have hfin_sum : ∀ (F : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℝ → ℝ),
      (∀ j ∈ F, Tendsto (f j) (𝓝[>] 0) (𝓝 0)) → Tendsto (fun ε ↦ ∑ j ∈ F, f j ε) (𝓝[>] 0) (𝓝 0) :=
    fun F f hf ↦ by
      classical induction F using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
          simp_rw [Finset.sum_insert hx]
          simpa using (hf x (Finset.mem_insert_self x s)).add
            (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hsum_lim := hfin_sum Finset.univ (fun j ε ↦
    4 * CH * (Real.sqrt (α j * ε) + Real.sqrt (β j * ε)) + (2 * CH + CDH) * ((α j + β j) * ε) +
      2 * CH * ((α j * ε) / Real.sqrt (β j * ε) + (β j * ε) / Real.sqrt (α j * ε))) fun j _ ↦ by
    have h3 : Tendsto (fun ε : ℝ ↦ (α j + β j) * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := α j + β j)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0))
    simpa using (((tendsto_const_nhds (x := 4 * CH)).mul ((hmul_sq (hα j)).add (hmul_sq (hβ j)))
      ).add ((tendsto_const_nhds (x := 2 * CH + CDH)).mul h3)).add
      ((tendsto_const_nhds (x := 2 * CH)).mul ((hdiv_sq (hβ j)).add (hdiv_sq (hα j))))
  refine squeeze_zero_norm' ?_ (by
    simpa only [mul_zero] using (tendsto_const_nhds (x := b - a)).mul
      ((tendsto_const_nhds (x := Mw)).mul ((tendsto_const_nhds (x := 1 / (m.factorial : ℝ))).mul
        ((tendsto_const_nhds (x := Pnorm * ‖V‖)).mul hsum_lim))))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  refine norm_shiftBracket_weighted_ftc_split_le S hV hab (le_max_left _ _) (le_max_right _ _)
    (δ_max := δ_max) ht X (δ := fun i ↦ (α i + β i) * ε) (ηL := fun j ↦ α j * ε)
    (ηR := fun j ↦ β j * ε) (fun j ↦ mul_pos (hα j) hε.1) (fun j ↦ mul_pos (hβ j) hε.1)
    (fun j ↦ by ring) (fun i ↦ ?_) hw_deriv hw'_cont hMw_nn hMw
  have := Finset.single_le_sum (f := fun k ↦ α k + β k) (fun k _ ↦ by linarith [hα k, hβ k])
    (Finset.mem_univ i); nlinarith [hα i, hβ i, hε.2]

/-- **Weighted `s`-FTC with `O(√ε)` endpoint trimming for uniform `2 * ε` shifts on `[0, 1]`**:
specialization of `tendsto_shiftBracket_weighted_ftc_split` to `[a, b] = [0, 1]` and
`α = β = 1`. -/
public theorem shiftBracket_two_eps_ftc_split {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {w w' : ℝ → ℂ} (hw_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc 0 1)) :
    Tendsto (fun ε : ℝ ↦
        (w 1 * shiftBracket hD hcomp hV 1 t X (fun _ ↦ 2 * ε) -
          w 0 * shiftBracket hD hcomp hV 0 t X (fun _ ↦ 2 * ε)) -
        ((∫ s in (0 : ℝ)..1, w' s * shiftBracket hD hcomp hV s t X (fun _ ↦ 2 * ε)) -
          (t : ℂ) * ∑ j : Fin (m + 1),
            ∫ s in (0 : ℝ)..1, w s *
              (shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
                  (splitShift m j ε) j.castSucc +
                shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ V X)
                  (splitShift m j ε) j.succ)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_shiftBracket_weighted_ftc_split
    (⟨D, hD, hcomp, b₀, lam₀, heig₀, hfin, s₀, hs₀, hsumm⟩ : SummableDiracEigenbasis H κ) hV
    zero_le_one ht X (α := fun _ ↦ (1 : ℝ)) (β := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (fun _ ↦ zero_lt_one) hw_deriv hw'_cont
  refine h.congr fun ε ↦ ?_
  have htwo : (fun _ : Fin (m + 1) ↦ ((1 : ℝ) + 1) * ε) = fun _ ↦ 2 * ε := by funext _; ring
  simp only [htwo, one_mul, splitShiftGeneral_const_two_mul]

end DuhamelSplit
end PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
end
