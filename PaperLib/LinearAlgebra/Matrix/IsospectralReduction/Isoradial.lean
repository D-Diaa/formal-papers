/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.IsospectralReduction.Basic
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Perron Complements, Isoradial Reduction, and Delay Companion Matrices

This module develops Meyer's generalized Perron complement and the Bunimovich--Webb isoradial
reduction `PaperLib.Matrix.isoradialReduction` of real square matrices
(`PaperLib.Matrix.isospectralReductionEval A S (perronRoot A)`), proving entrywise nonnegativity
and exact spectral-radius preservation on entrywise nonnegative matrices with nonsingular
complementary block pencil, establishing sharpness when entrywise nonnegativity is dropped, and
deriving explicit isoradial reductions and spectral-radius stability equivalences for higher-order
delay block-companion matrices `PaperLib.Matrix.delayCompanion`.

## Main definitions

* `PaperLib.Matrix.isoradialReduction`: scalar isospectral reduction evaluated at `perronRoot A`.
* `PaperLib.Matrix.delayCompanion`: delay block-companion matrix `C(B_0, ..., B_L)` on
  `Fin (L + 1) × ι`.

## Main results

* `PaperLib.Matrix.isoradialReduction_eq_sub_inv`: subtraction-inverse representation of
  `PaperLib.Matrix.isoradialReduction`.
* `PaperLib.Matrix.perronRoot_submatrix_compl_lt`,
  `PaperLib.Matrix.isEntrywiseNonneg_isoradialReduction`,
  `PaperLib.Matrix.isEntrywiseNonneg_isoradialReduction_of_isUnit_sub`,
  `PaperLib.Matrix.perronRoot_isoradialReduction_eq`,
  `PaperLib.Matrix.perronRoot_isoradialReduction_eq_of_isUnit_sub`: complementary Perron-root
  strict bound, entrywise nonnegativity, and spectral-radius preservation
  `perronRoot (PaperLib.Matrix.isoradialReduction A S) = perronRoot A`.
* `PaperLib.Matrix.isoradialReduction_fin_two_symm_counterexample`,
  `PaperLib.Matrix.exists_isSymm_isUnit_perronRoot_isoradialReduction_ne`: symmetric `2 × 2`
  sharpness counterexample showing that dropping entrywise nonnegativity breaks spectral-radius
  preservation.
* `PaperLib.Matrix.isEntrywiseNonneg_delayCompanion`,
  `PaperLib.Matrix.isEntrywiseNonneg_delayCompanion_iff`,
  `PaperLib.Matrix.isospectralReductionEval_delayCompanion_eq`,
  `PaperLib.Matrix.isoradialReduction_delayCompanion_eq`,
  `PaperLib.Matrix.perronRoot_delayCompanion_eq_zero_iff`,
  `PaperLib.Matrix.perronRoot_delayCompanion_lt_one_iff`: entrywise nonnegativity, explicit
  weighted-sum reduction formula, and spectral-radius zero and subcriticality criteria for delay
  block-companion matrices.
* `PaperLib.Matrix.exists_delayCompanion_perronRoot_lt_one_fin_two`,
  `PaperLib.Matrix.exists_delayCompanion_one_lt_perronRoot_fin_two`: concrete subcritical
  (`perronRoot < 1`) and supercritical (`perronRoot > 1`) coupled `2 × 2` delay-companion
  witnesses.

## References

* L. Bunimovich and B. Webb, *Isospectral Transformations: A New Approach to Analyzing
  Multidimensional Systems and Networks*, Springer Monographs in Mathematics, Springer, 2014,
  DOI `10.1007/978-1-4939-1375-6`.
* C. D. Meyer, *Stochastic Complementation, Uncoupling Markov Chains, and the Theory of Nearly
  Reducible Systems*, SIAM Review (1989), DOI `10.1137/1031050`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  DOI `10.1137/1.9781611971262`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI `10.1017/cbo9781139020411`.
-/

public section

open Filter Polynomial
open scoped Matrix ENNReal Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Isoradial reduction (generalized Perron complement) -/

section IsoradialDefs

private lemma nonsing_inv_neg_real {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℝ) :
    (-X)⁻¹ = -X⁻¹ := by
  by_cases h : IsUnit X.det
  · exact inv_eq_right_inv (by rw [neg_mul_neg, mul_nonsing_inv X h])
  · have h0 : X.det = 0 := by simpa [isUnit_iff_ne_zero] using h
    have hneg : ¬ IsUnit (-X).det := by
      rw [show -X = (-1 : ℝ) • X by ext; simp, det_smul, h0, mul_zero]
      exact not_isUnit_zero
    rw [nonsing_inv_apply_not_isUnit X h, nonsing_inv_apply_not_isUnit (-X) hneg, neg_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Isoradial reduction** (Meyer's generalized Perron complement) of a real square matrix `A`
onto `S : Set ι`, defined by evaluating `PaperLib.Matrix.isospectralReductionEval` at
`perronRoot A`. -/
noncomputable def isoradialReduction (A : Matrix ι ι ℝ) (S : Set ι) [DecidablePred (· ∈ S)] :
    Matrix ↥S ↥S ℝ :=
  isospectralReductionEval A S (perronRoot A)

/-- Definitional expansion of `PaperLib.Matrix.isoradialReduction` in terms of
`PaperLib.Matrix.isospectralReductionEval`. -/
theorem isoradialReduction_def (A : Matrix ι ι ℝ) (S : Set ι) [DecidablePred (· ∈ S)] :
    isoradialReduction A S = isospectralReductionEval A S (perronRoot A) := by
  unfold isoradialReduction; rfl

/-- Entrywise expansion of `PaperLib.Matrix.isoradialReduction`. -/
@[grind =]
theorem isoradialReduction_apply (A : Matrix ι ι ℝ) (S : Set ι) [DecidablePred (· ∈ S)]
    (i j : ↥S) :
    isoradialReduction A S i j =
      A i.1 j.1 +
        (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
          (perronRoot A • 1 -
            A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) i j := by
  rw [isoradialReduction_def, isospectralReductionEval_apply]

/-- Subtraction-inverse representation `A_SS - A_SW * (A_WW - perronRoot A • 1)⁻¹ * A_WS` of
`PaperLib.Matrix.isoradialReduction`, valid unconditionally on `Matrix ↥Sᶜ ↥Sᶜ ℝ`. -/
theorem isoradialReduction_eq_sub_inv (A : Matrix ι ι ℝ) (S : Set ι) [DecidablePred (· ∈ S)] :
    isoradialReduction A S =
      A.submatrix Subtype.val Subtype.val -
        A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
          (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - perronRoot A • 1)⁻¹ *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := by
  rw [isoradialReduction_def, isospectralReductionEval_def,
    show perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
        A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) =
      -(A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - perronRoot A • 1) by
      rw [neg_sub],
    nonsing_inv_neg_real, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]

end IsoradialDefs

/-! ### 2. Entrywise nonnegativity and spectral-radius preservation -/

section PerronPreservation

private lemma perronRoot_submatrix_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e : κ₁ ≃ κ₂) (N : Matrix κ₂ κ₂ ℝ) :
    perronRoot (N.submatrix e e) = perronRoot N := by
  classical
  have hmap : (N.submatrix e e).map Complex.ofReal =
      (N.map Complex.ofReal).reindex e.symm e.symm := by ext; rfl
  have hspec : spectrum ℂ ((N.submatrix e e).map Complex.ofReal) =
      spectrum ℂ (N.map Complex.ofReal) := by
    ext μ
    rw [hmap, mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      charpoly_reindex]
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    hspec]

private lemma perronRoot_eq_of_pos_mulVec {κ : Type*} [Fintype κ] [Nonempty κ]
    {N : Matrix κ κ ℝ} (hN : N.IsEntrywiseNonneg) {r : ℝ} (hr : 0 ≤ r)
    {v : κ → ℝ} (hv : ∀ i, 0 < v i) (hNv : N *ᵥ v = r • v) :
    perronRoot N = r := by
  rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ hN.apply i j) hv hNv,
    ENNReal.toReal_ofReal hr]

private lemma le_perronRoot_of_smul_le_mulVec {κ : Type*} [Fintype κ]
    {N : Matrix κ κ ℝ} (hN : N.IsEntrywiseNonneg) {y : κ → ℝ} {t : ℝ}
    (hy : 0 ≤ y) (hy0 : y ≠ 0) (h : t • y ≤ N *ᵥ y) :
    t ≤ perronRoot N := by
  have hle := ofReal_le_spectralRadius_of_smul_le_mulVec (fun i j ↦ hN.apply i j) hy hy0 h
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg N)).mp hle

private lemma multiset_pow_le_prod_map {α : Type*} (m : Multiset α) (f : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ m, c ≤ f a) : c ^ m.card ≤ (m.map f).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha : c ≤ f a := hf a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
      (pow_nonneg hc s.card) (hc.trans ha)

private lemma multiset_norm_prod (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map fun z ↦ ‖z‖).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma norm_det_smul_one_sub_ge_of_perronRoot_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : Matrix κ κ ℝ} {q μ : ℝ} (hq : perronRoot N ≤ q) (hμq : q ≤ μ) :
    (μ - q) ^ Fintype.card κ ≤ |(μ • (1 : Matrix κ κ ℝ) - N).det| := by
  set NC : Matrix κ κ ℂ := N.map Complex.ofReal
  set p : ℂ[X] := NC.charpoly
  have heval : ((μ • (1 : Matrix κ κ ℝ) - N).det : ℂ) = p.eval (μ : ℂ) := by
    rw [eval_charpoly]
    have hmap : ((μ • (1 : Matrix κ κ ℝ) - N).map Complex.ofReal).det =
        ((μ • (1 : Matrix κ κ ℝ) - N).det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix (μ • 1 - N)).det = Complex.ofRealHom (μ • 1 - N).det
      exact (RingHom.map_det Complex.ofRealHom (μ • 1 - N)).symm
    rw [← hmap]
    congr 1; ext i j; by_cases h : i = j <;> simp [NC, h]
  have hprod : p.eval (μ : ℂ) = (p.roots.map ((μ : ℂ) - ·)).prod :=
    (IsAlgClosed.splits p).eval_eq_prod_roots_of_monic NC.charpoly_monic (μ : ℂ)
  have hcard : p.roots.card = Fintype.card κ := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hμ0 : 0 ≤ μ := (perronRoot_nonneg N).trans (hq.trans hμq)
  have hbound : ∀ z ∈ p.roots, μ - q ≤ ‖(μ : ℂ) - z‖ := fun z hz ↦ by
    have hmem : z ∈ spectrum ℂ NC :=
      mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
    have hznorm : ‖z‖ ≤ perronRoot N := by
      have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ NC := by
        rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le z hmem le_rfl
      rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg N)).mp hle
    have htri : ‖(μ : ℂ)‖ - ‖z‖ ≤ ‖(μ : ℂ) - z‖ := norm_sub_norm_le (μ : ℂ) z
    rw [Complex.norm_real, Real.norm_of_nonneg hμ0] at htri
    linarith
  have hnorm : |(μ • (1 : Matrix κ κ ℝ) - N).det| =
      (p.roots.map fun z ↦ ‖(μ : ℂ) - z‖).prod := by
    calc |(μ • (1 : Matrix κ κ ℝ) - N).det|
        = ‖((μ • (1 : Matrix κ κ ℝ) - N).det : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(p.roots.map ((μ : ℂ) - ·)).prod‖ := by rw [heval, hprod]
      _ = (p.roots.map fun z ↦ ‖(μ : ℂ) - z‖).prod := by
          rw [multiset_norm_prod, Multiset.map_map]; rfl
  rw [hnorm, ← hcard]
  exact multiset_pow_le_prod_map p.roots (fun z ↦ ‖(μ : ℂ) - z‖) (sub_nonneg.mpr hμq) hbound

private lemma tendsto_perronRoot_add_const {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    Tendsto (fun m : ℕ ↦ perronRoot (A + of fun _ _ ↦ (1 / ((m : ℝ) + 1))))
      atTop (𝓝 (perronRoot A)) := by
  classical
  set ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  set Am : ℕ → Matrix ι ι ℝ := fun m ↦ A + of fun _ _ ↦ ε m
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hAm_nn : ∀ m, (Am m).IsEntrywiseNonneg := fun m ↦ by
    rw [isEntrywiseNonneg_iff]; exact fun i j ↦ add_nonneg (hA.apply i j) (hε_pos m).le
  have hge : ∀ m, perronRoot A ≤ perronRoot (Am m) := fun m ↦
    perronRoot_le_of_entrywise_le hA fun i j ↦ le_add_of_nonneg_right (hε_pos m).le
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun m ↦ hb.trans_le (hge m),
    fun b hb ↦ ?_⟩
  have hb_pos : 0 < b := lt_of_le_of_lt (perronRoot_nonneg A) hb
  set u : ι → ℝ := perronWeight A b
  have hu_pos : ∀ i, 0 < u i := perronWeight_pos hA hb
  have hAu_lt : ∀ i, (A *ᵥ u) i < b * u i := mulVec_perronWeight_lt hb
  set U : ℝ := ∑ j : ι, u j
  have hev_all : ∀ᶠ m in atTop, ∀ i : ι, (Am m *ᵥ u) i < b * u i := by
    rw [eventually_all]
    intro i
    have hlim_i : Tendsto (fun m ↦ (A *ᵥ u) i + ε m * U) atTop (𝓝 ((A *ᵥ u) i + 0 * U)) :=
      tendsto_const_nhds.add (hε_lim.mul_const U)
    rw [zero_mul, add_zero] at hlim_i
    filter_upwards [hlim_i.eventually (gt_mem_nhds (hAu_lt i))] with m hm
    have heq : (Am m *ᵥ u) i = (A *ᵥ u) i + ε m * U := by
      simp only [Am, mulVec, dotProduct, Matrix.add_apply, of_apply, add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, U]
    rwa [heq]
  filter_upwards [hev_all] with m hm
  exact perronRoot_lt_of_exists_pos_mulVec_lt (hAm_nn m) hb_pos hu_pos hm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a nonempty complement `↥Sᶜ`, nonsingularity of `perronRoot A • 1 - A_WW` for an entrywise
nonnegative matrix `A` forces the strict inequality `perronRoot A_WW < perronRoot A`. -/
theorem perronRoot_submatrix_compl_lt {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    (S : Set ι) [DecidablePred (· ∈ S)] [Nonempty ↥Sᶜ]
    (hWW : IsUnit (perronRoot A • 1 -
      A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    perronRoot (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)) < perronRoot A := by
  set A_WW : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hle : perronRoot A_WW ≤ perronRoot A := by
    rw [show A_WW = submatrixClass A Sᶜ from (submatrixClass_def A Sᶜ).symm]
    exact perronRoot_submatrixClass_le (fun i j ↦ hA.apply i j) Sᶜ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨rW, hrW0, hspecW, y, _, hy0, hAWWy⟩ :=
    exists_mulVec_eq_smul_of_nonneg (A := A_WW) (fun a b ↦ hA.apply a.1 b.1)
  have hrW_eq : perronRoot A_WW = rW := by
    rw [perronRoot_def, hspecW, ENNReal.toReal_ofReal hrW0]
  have hr_eq : rW = perronRoot A := hrW_eq.symm.trans heq
  have hker : (perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A_WW) *ᵥ y = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAWWy, hr_eq, sub_self]
  have hy_zero : y = 0 := by
    calc y = ((perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A_WW)⁻¹ *
              (perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A_WW)) *ᵥ y := by
            rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hWW), one_mulVec]
      _ = (perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A_WW)⁻¹ *ᵥ
            ((perronRoot A • (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A_WW) *ᵥ y) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hker, mulVec_zero]
  exact hy0 hy_zero

/-- **Entrywise nonnegativity of the isoradial reduction**: if `A` is entrywise nonnegative and
`perronRoot A • 1 - A_WW` is invertible, then `isoradialReduction A S` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_isoradialReduction {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (perronRoot A • 1 -
      A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    (isoradialReduction A S).IsEntrywiseNonneg := by
  rcases isEmpty_or_nonempty ↥Sᶜ with hEmp | _
  · rw [isEntrywiseNonneg_iff]
    intro i j
    rw [isoradialReduction_apply, Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]
    exact hA.apply i.1 j.1
  · have hlt := perronRoot_submatrix_compl_lt hA S hWW
    have hWW_nn :
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).IsEntrywiseNonneg := by
      rw [isEntrywiseNonneg_iff]; exact fun a b ↦ hA.apply a.1 b.1
    have hinv_nn := inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hWW_nn hlt
    have hSS : (A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)).IsEntrywiseNonneg := by
      rw [isEntrywiseNonneg_iff]; exact fun a b ↦ hA.apply a.1 b.1
    have hSW : (A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι)).IsEntrywiseNonneg := by
      rw [isEntrywiseNonneg_iff]; exact fun a b ↦ hA.apply a.1 b.1
    have hWS : (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι)).IsEntrywiseNonneg := by
      rw [isEntrywiseNonneg_iff]; exact fun a b ↦ hA.apply a.1 b.1
    rw [isoradialReduction_def, isospectralReductionEval_def]
    exact hSS.add ((hSW.mul hinv_nn).mul hWS)

/-- Entrywise nonnegativity of `isoradialReduction A S` under `IsUnit (A_WW - perronRoot A • 1)`. -/
theorem isEntrywiseNonneg_isoradialReduction_of_isUnit_sub {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) -
      perronRoot A • 1)) :
    (isoradialReduction A S).IsEntrywiseNonneg :=
  isEntrywiseNonneg_isoradialReduction hA S (by simpa [neg_sub] using hWW.neg)

/-- **Spectral-radius preservation under isoradial reduction**: for any entrywise nonnegative
matrix `A` and `S : Set ι` such that `perronRoot A • 1 - A_WW` is a unit,
`perronRoot (isoradialReduction A S) = perronRoot A`. -/
theorem perronRoot_isoradialReduction_eq {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (perronRoot A • 1 -
      A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    perronRoot (isoradialReduction A S) = perronRoot A := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty, perronRoot_eq_zero_of_isEmpty]
  rcases isEmpty_or_nonempty ↥Sᶜ with hEmp | _
  · let e : ↥S ≃ ι :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, by by_contra hi; exact isEmptyElim (⟨i, hi⟩ : ↥Sᶜ)⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ rfl }
    have hred : isoradialReduction A S = A.submatrix e e := by
      ext i j
      rw [isoradialReduction_apply, Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]; rfl
    rw [hred, perronRoot_submatrix_equiv]
  · set r : ℝ := perronRoot A
    set M : Matrix ↥S ↥S ℝ := isoradialReduction A S
    have hM_nn : M.IsEntrywiseNonneg := isEntrywiseNonneg_isoradialReduction hA S hWW
    obtain ⟨r₀, hr₀, hspecA, v, hv0, hv_ne, hAv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA.apply i j)
    have hr₀_eq : r₀ = r := by
      dsimp only [r]; rw [perronRoot_def, hspecA, ENNReal.toReal_ofReal hr₀]
    rw [hr₀_eq] at hAv
    obtain ⟨hMvS, hvW⟩ :=
      (mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW).mp hAv
    set vS : ↥S → ℝ := v ∘ Subtype.val
    have hvS_ne : vS ≠ 0 := fun hvS0 ↦ hv_ne <| by
      have hvW0 : v ∘ (Subtype.val : ↥Sᶜ → ι) = 0 := by
        rw [hvW, hvS0, mulVec_zero, mulVec_zero]
      ext i
      by_cases hi : i ∈ S
      · exact congrFun hvS0 ⟨i, hi⟩
      · exact congrFun hvW0 ⟨i, hi⟩
    obtain ⟨s₀, _⟩ := Function.ne_iff.mp hvS_ne
    have _ : Nonempty ↥S := ⟨s₀⟩
    have hr_le : r ≤ perronRoot M := by
      have hMvS' : M *ᵥ vS = r • vS := by
        change isoradialReduction A S *ᵥ vS = r • vS
        rwa [isoradialReduction_def]
      exact le_perronRoot_of_smul_le_mulVec hM_nn (fun s ↦ hv0 s.1) hvS_ne hMvS'.ge
    refine le_antisymm ?_ hr_le
    by_contra! hlt
    set μ : ℝ := perronRoot M
    obtain ⟨μ₀, hμ₀, hspecM, y, _, hy_ne, hMy⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun a b ↦ hM_nn.apply a b)
    have hμ₀_eq : μ₀ = μ := by
      dsimp only [μ]; rw [perronRoot_def, hspecM, ENNReal.toReal_ofReal hμ₀]
    rw [hμ₀_eq] at hMy
    have hdetM_zero : (μ • (1 : Matrix ↥S ↥S ℝ) - M).det = 0 :=
      exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, by rw [sub_mulVec, smul_mulVec, one_mulVec, hMy,
        sub_self]⟩
    set ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    set Am : ℕ → Matrix ι ι ℝ := fun m ↦ A + of fun _ _ ↦ ε m
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by positivity
    have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hAm_pos : ∀ m i j, 0 < Am m i j := fun m i j ↦
      add_pos_of_nonneg_of_pos (hA.apply i j) (hε_pos m)
    have hAm_nn : ∀ m, (Am m).IsEntrywiseNonneg := fun m ↦ by
      rw [isEntrywiseNonneg_iff]; exact fun i j ↦ (hAm_pos m i j).le
    have hrm_lim : Tendsto (fun m ↦ perronRoot (Am m)) atTop (𝓝 r) :=
      tendsto_perronRoot_add_const hA
    have hAm_lim : Tendsto Am atTop (𝓝 A) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
        simpa [Am] using tendsto_const_nhds.add hε_lim
    set P_WW : Matrix ↥Sᶜ ↥Sᶜ ℝ :=
      r • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)
    set Pm : ℕ → Matrix ↥Sᶜ ↥Sᶜ ℝ := fun m ↦
      perronRoot (Am m) • 1 - (Am m).submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)
    have hPm_lim : Tendsto Pm atTop (𝓝 P_WW) :=
      (hrm_lim.smul tendsto_const_nhds).sub
        ((continuous_id.matrix_submatrix (Subtype.val : ↥Sᶜ → ι)
          (Subtype.val : ↥Sᶜ → ι)).tendsto A |>.comp hAm_lim)
    have hPdet_ne : P_WW.det ≠ 0 := ((isUnit_iff_isUnit_det P_WW).mp hWW).ne_zero
    have hPmdet_lim : Tendsto (fun m ↦ (Pm m).det) atTop (𝓝 P_WW.det) :=
      (continuous_id.matrix_det.tendsto P_WW).comp hPm_lim
    have hev_unit : ∀ᶠ m in atTop, IsUnit (Pm m) := by
      filter_upwards [hPmdet_lim.eventually_ne hPdet_ne] with m hm
      exact (isUnit_iff_isUnit_det _).mpr hm.isUnit
    have hPminv_lim : Tendsto (fun m ↦ (Pm m)⁻¹) atTop (𝓝 P_WW⁻¹) := by
      have hcont_inv : ContinuousAt Ring.inverse P_WW.det := by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hPdet_ne
      exact (continuousAt_matrix_inv P_WW hcont_inv).tendsto.comp hPm_lim
    set Nm : ℕ → Matrix ↥S ↥S ℝ := fun m ↦ isoradialReduction (Am m) S
    have hNm_lim : Tendsto Nm atTop (𝓝 M) := by
      let Φ : Matrix ι ι ℝ × Matrix ↥Sᶜ ↥Sᶜ ℝ → Matrix ↥S ↥S ℝ := fun p ↦
        p.1.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι) +
          p.1.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) * p.2 *
            p.1.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι)
      have hΦ : Continuous Φ :=
        (continuous_fst.matrix_submatrix _ _).add
          (((continuous_fst.matrix_submatrix _ _).matrix_mul continuous_snd).matrix_mul
            (continuous_fst.matrix_submatrix _ _))
      simpa only [Φ, Function.comp_def, Nm, M, isoradialReduction_def,
        isospectralReductionEval_def, Pm, P_WW] using
        (hΦ.tendsto (A, P_WW⁻¹)).comp (hAm_lim.prodMk_nhds hPminv_lim)
    have hdetNm_lim : Tendsto (fun m ↦ |(μ • (1 : Matrix ↥S ↥S ℝ) - Nm m).det|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ (μ • (1 : Matrix ↥S ↥S ℝ) - Nm m).det) atTop
          (𝓝 (μ • (1 : Matrix ↥S ↥S ℝ) - M).det) :=
        (continuous_id.matrix_det.tendsto _).comp (tendsto_const_nhds.sub hNm_lim)
      rw [hdetM_zero] at h1
      simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto 0).comp h1
    set q : ℝ := (r + μ) / 2 with hq_def
    have hrq : r < q := by linarith [hq_def]
    have hqμ : q < μ := by linarith [hq_def]
    have hev_le_q : ∀ᶠ m in atTop, perronRoot (Nm m) ≤ q := by
      filter_upwards [hev_unit, hrm_lim.eventually (gt_mem_nhds hrq)] with m hm_unit hm_lt
      obtain ⟨rm, hrm_pos, wm, hwm_pos, hAm_wm⟩ := exists_mulVec_eq_smul_of_pos (hAm_pos m)
      have hrm_eq : perronRoot (Am m) = rm :=
        perronRoot_eq_of_pos_mulVec (hAm_nn m) hrm_pos.le hwm_pos hAm_wm
      rw [← hrm_eq] at hAm_wm
      have hNm_wm : Nm m *ᵥ (wm ∘ Subtype.val) = perronRoot (Am m) • (wm ∘ Subtype.val) := by
        change isoradialReduction (Am m) S *ᵥ (wm ∘ Subtype.val) = _
        rw [isoradialReduction_def]
        exact isospectralReductionEval_mulVec_of_mulVec_eq S hAm_wm hm_unit
      have hNm_nn : (Nm m).IsEntrywiseNonneg :=
        isEntrywiseNonneg_isoradialReduction (hAm_nn m) S hm_unit
      exact (perronRoot_eq_of_pos_mulVec hNm_nn (perronRoot_nonneg _)
        (fun s ↦ hwm_pos s.1) hNm_wm).trans_le hm_lt.le
    set δ : ℝ := (μ - q) ^ Fintype.card ↥S
    have hδ_pos : 0 < δ := pow_pos (sub_pos.mpr hqμ) _
    have hev_ge : ∀ᶠ m in atTop, δ ≤ |(μ • (1 : Matrix ↥S ↥S ℝ) - Nm m).det| := by
      filter_upwards [hev_le_q] with m hm
      exact norm_det_smul_one_sub_ge_of_perronRoot_le hm hqμ.le
    obtain ⟨m, hm_ge, hm_lt⟩ :=
      (hev_ge.and (hdetNm_lim.eventually (gt_mem_nhds hδ_pos))).exists
    linarith

/-- Spectral-radius preservation `perronRoot (isoradialReduction A S) = perronRoot A` under
`IsUnit (A_WW - perronRoot A • 1)`. -/
theorem perronRoot_isoradialReduction_eq_of_isUnit_sub {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) -
      perronRoot A • 1)) :
    perronRoot (isoradialReduction A S) = perronRoot A :=
  perronRoot_isoradialReduction_eq hA S (by simpa [neg_sub] using hWW.neg)

end PerronPreservation

/-! ### 3. Sharpness of entrywise nonnegativity -/

section SharpnessCounterexample

private lemma perronRoot_subsingleton {κ : Type*} [Fintype κ] (s₀ : κ)
    (huniq : ∀ s : κ, s = s₀) (N : Matrix κ κ ℝ) :
    perronRoot N = |N s₀ s₀| := by
  let e : Fin 1 ≃ κ :=
    { toFun := fun _ ↦ s₀
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim _ i
      right_inv := fun s ↦ (huniq s).symm }
  rw [← perronRoot_submatrix_equiv e N]
  set c : ℝ := N s₀ s₀
  have hspec : spectrum ℂ ((N.submatrix e e).map Complex.ofReal) = {(c : ℂ)} := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly, det_fin_one]
    simp [e, c, sub_eq_zero]
  rw [perronRoot_def, spectralRadius_eq_of_unital, hspec, iSup_singleton,
    ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Explicit symmetric `2 × 2` sharpness witness `M = ![![0, 1], ![1, -2]]` with `S = {0}`:
`M_WW - perronRoot M • 1` is invertible on `↥Sᶜ`, `perronRoot M = 1 + √2`, and
`perronRoot (isoradialReduction M S) = (3 - √2) / 7 ≠ perronRoot M`. -/
theorem isoradialReduction_fin_two_symm_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, -2]]
    let S : Set (Fin 2) := {0}
    M.IsSymm ∧
      IsUnit (M.submatrix (Subtype.val : ↥Sᶜ → Fin 2) (Subtype.val : ↥Sᶜ → Fin 2) -
        perronRoot M • 1) ∧
      perronRoot M = 1 + Real.sqrt 2 ∧
      perronRoot (isoradialReduction M S) = (3 - Real.sqrt 2) / 7 ∧
      perronRoot (isoradialReduction M S) ≠ perronRoot M := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, -2]]
  set S : Set (Fin 2) := {0}
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt_three : Real.sqrt 2 < 3 := by nlinarith [hsq2]
  have hsymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hprM : perronRoot M = 1 + Real.sqrt 2 := by
    set lam : ℝ := -1 - Real.sqrt 2
    set v : Fin 2 → ℝ := ![1, lam]
    have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
    have hMv : M *ᵥ v = lam • v := by
      ext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp [M, v, mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [M, v, lam, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
          smul_eq_mul]
        nlinarith [hsq2]
    have hbound : ∀ (μ : ℂ) (z : Fin 2 → ℂ), z ≠ 0 →
        M.map Complex.ofReal *ᵥ z = μ • z → ‖μ‖ ≤ 1 + Real.sqrt 2 := by
      intro μ z hz hMz
      have hmem : μ ∈ spectrum ℂ (M.map Complex.ofReal) :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hMz⟩
      have hroot : (scalar (Fin 2) μ - M.map Complex.ofReal).det = 0 := by
        simpa [Polynomial.IsRoot, eval_charpoly] using mem_spectrum_iff_isRoot_charpoly.mp hmem
      have hroot' : μ * (μ + 2) - 1 = 0 := by
        rw [det_fin_two] at hroot
        simpa [M, sub_neg_eq_add] using hroot
      have hfac : (μ - ((-1 + Real.sqrt 2 : ℝ) : ℂ)) *
          (μ - ((-1 - Real.sqrt 2 : ℝ) : ℂ)) = 0 := by
        have hsqC : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast hsq2
        push_cast; linear_combination hroot' - hsqC
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]
        have hge : 1 < Real.sqrt 2 := by nlinarith [hsq2]
        rw [abs_of_pos (by linarith)]; linarith
      · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
    have hspec_eq : spectralRadius ℂ (M.map Complex.ofReal) =
        ENNReal.ofReal (1 + Real.sqrt 2) := by
      have hz : (fun i ↦ (v i : ℂ)) ≠ 0 := fun h ↦
        hv_ne (funext fun i ↦ Complex.ofReal_injective (congrFun h i))
      have hMz : M.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) =
          (lam : ℂ) • (fun i ↦ (v i : ℂ)) := by
        ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMv i)
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
      · obtain ⟨z, hz0, hMz0⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hbound μ z hz0 hMz0)
      · refine le_iSup₂_of_le (lam : ℂ)
          (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hMz⟩) ?_
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
          show lam = -(1 + Real.sqrt 2) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [perronRoot_def, hspec_eq, ENNReal.toReal_ofReal (by linarith)]
  let w₀ : ↥Sᶜ := ⟨1, by simp [S]⟩
  have hw_uniq : ∀ w : ↥Sᶜ, w = w₀ := fun ⟨w, hw⟩ ↦ by
    fin_cases w; exacts [absurd (Set.mem_singleton 0) hw, rfl]
  let s₀ : ↥S := ⟨0, Set.mem_singleton 0⟩
  have hs_uniq : ∀ s : ↥S, s = s₀ := fun ⟨s, hs⟩ ↦ by
    fin_cases s; · rfl
    · simp [S] at hs
  set P : Matrix ↥Sᶜ ↥Sᶜ ℝ :=
    perronRoot M • 1 - M.submatrix (Subtype.val : ↥Sᶜ → Fin 2) (Subtype.val : ↥Sᶜ → Fin 2)
  set Q : Matrix ↥Sᶜ ↥Sᶜ ℝ := of fun _ _ ↦ (3 - Real.sqrt 2) / 7
  have hPQ : P * Q = 1 := by
    ext a b
    rw [hw_uniq a, hw_uniq b, Matrix.mul_apply,
      Finset.sum_eq_single w₀ (fun c _ hc ↦ absurd (hw_uniq c) hc)
        (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    change (perronRoot M * (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) w₀ w₀ - M w₀.1 w₀.1) *
      ((3 - Real.sqrt 2) / 7) = (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) w₀ w₀
    have hval : M w₀.1 w₀.1 = -2 := by simp [M, w₀]
    simp only [one_apply_eq, mul_one, hprM, hval]
    nlinarith [hsq2]
  have hQP : Q * P = 1 := by
    ext a b
    rw [hw_uniq a, hw_uniq b, Matrix.mul_apply,
      Finset.sum_eq_single w₀ (fun c _ hc ↦ absurd (hw_uniq c) hc)
        (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    change ((3 - Real.sqrt 2) / 7) *
      (perronRoot M * (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) w₀ w₀ - M w₀.1 w₀.1) =
      (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) w₀ w₀
    have hval : M w₀.1 w₀.1 = -2 := by simp [M, w₀]
    simp only [one_apply_eq, mul_one, hprM, hval]
    nlinarith [hsq2]
  have hP_unit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hWW_unit : IsUnit (M.submatrix (Subtype.val : ↥Sᶜ → Fin 2) (Subtype.val : ↥Sᶜ → Fin 2) -
      perronRoot M • 1) := by simpa [P, neg_sub] using hP_unit.neg
  have hred_entry : isoradialReduction M S s₀ s₀ = (3 - Real.sqrt 2) / 7 := by
    have hPinv : P⁻¹ = Q := inv_eq_right_inv hPQ
    rw [isoradialReduction_apply]
    change M s₀.1 s₀.1 +
      (M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → Fin 2) * P⁻¹ *
        M.submatrix (Subtype.val : ↥Sᶜ → Fin 2) Subtype.val) s₀ s₀ = _
    rw [hPinv, Matrix.mul_apply,
      Finset.sum_eq_single w₀ (fun c _ hc ↦ absurd (hw_uniq c) hc)
        (fun h ↦ absurd (Finset.mem_univ w₀) h),
      Matrix.mul_apply,
      Finset.sum_eq_single w₀ (fun c _ hc ↦ absurd (hw_uniq c) hc)
        (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    change M s₀.1 s₀.1 + (M s₀.1 w₀.1 * Q w₀ w₀) * M w₀.1 s₀.1 = _
    simp [M, s₀, w₀, Q]
  have hpr_red : perronRoot (isoradialReduction M S) = (3 - Real.sqrt 2) / 7 := by
    rw [perronRoot_subsingleton s₀ hs_uniq, hred_entry, abs_of_pos (by linarith)]
  exact ⟨hsymm, hWW_unit, hprM, hpr_red, by rw [hpr_red, hprM]; linarith⟩

/-- **Sharpness of entrywise nonnegativity for `perronRoot_isoradialReduction_eq`**: there exists a
real symmetric `2 × 2` matrix `M` such that on `S = {0}` the complementary pencil
`M_WW - perronRoot M • 1` is a unit, `perronRoot M = 1 + √2`, and
`perronRoot (isoradialReduction M S) = (3 - √2) / 7 ≠ perronRoot M`. -/
theorem exists_isSymm_isUnit_perronRoot_isoradialReduction_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      let S : Set (Fin 2) := {0}
      M.IsSymm ∧
        IsUnit (M.submatrix (Subtype.val : ↥Sᶜ → Fin 2) (Subtype.val : ↥Sᶜ → Fin 2) -
          perronRoot M • 1) ∧
        perronRoot M = 1 + Real.sqrt 2 ∧
        perronRoot (isoradialReduction M S) = (3 - Real.sqrt 2) / 7 ∧
        perronRoot (isoradialReduction M S) ≠ perronRoot M :=
  ⟨of ![![0, 1], ![1, -2]], isoradialReduction_fin_two_symm_counterexample⟩

end SharpnessCounterexample

/-! ### 4. Delay block-companion matrices, explicit reduction, and stability criteria -/

section DelayCompanion

section Defs

variable {L : ℕ} {ι : Type*} [DecidableEq ι]

/-- **Delay block-companion matrix** `C(B_0, ..., B_L)` on `Fin (L + 1) × ι` with top block row
`(B_0, ..., B_L)` and subdiagonal identity blocks `I_ι`. -/
def delayCompanion (B : Fin (L + 1) → Matrix ι ι ℝ) :
    Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℝ :=
  of fun p q ↦
    if p.1.val = 0 then B q.1 p.2 q.2
    else if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.delayCompanion`. -/
theorem delayCompanion_def (B : Fin (L + 1) → Matrix ι ι ℝ) :
    delayCompanion B =
      of fun p q ↦
        if p.1.val = 0 then B q.1 p.2 q.2
        else if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0 := by
  unfold delayCompanion; rfl

@[simp, grind =]
theorem delayCompanion_apply_zero (B : Fin (L + 1) → Matrix ι ι ℝ) (i : ι)
    (q : Fin (L + 1) × ι) :
    delayCompanion B (0, i) q = B q.1 i q.2 := by
  simp [delayCompanion_def]

@[simp, grind =]
theorem delayCompanion_apply_succ (B : Fin (L + 1) → Matrix ι ι ℝ) (k : Fin L) (i : ι)
    (q : Fin (L + 1) × ι) :
    delayCompanion B (k.succ, i) q = if q.1 = k.castSucc ∧ i = q.2 then 1 else 0 := by
  simp only [delayCompanion_def, of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_right_cancel_iff]
  exact if_congr (and_congr_left' ⟨fun h ↦ Fin.ext (h.trans (Fin.val_castSucc k).symm),
    fun h ↦ by rw [h, Fin.val_castSucc]⟩) rfl rfl

/-- If every coefficient matrix `B ℓ` is entrywise nonnegative, then `delayCompanion B` is
entrywise nonnegative. -/
theorem isEntrywiseNonneg_delayCompanion {B : Fin (L + 1) → Matrix ι ι ℝ}
    (hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg) :
    (delayCompanion B).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]
  intro p q
  rw [delayCompanion_def, of_apply]
  split_ifs with hp
  · exact (hB q.1).apply p.2 q.2
  · exact zero_le_one
  · exact le_rfl

/-- `delayCompanion B` is entrywise nonnegative if and only if every `B ℓ` is entrywise
nonnegative. -/
@[grind =]
theorem isEntrywiseNonneg_delayCompanion_iff {B : Fin (L + 1) → Matrix ι ι ℝ} :
    (delayCompanion B).IsEntrywiseNonneg ↔ ∀ ℓ, (B ℓ).IsEntrywiseNonneg := by
  refine ⟨fun hC ℓ ↦ ?_, isEntrywiseNonneg_delayCompanion⟩
  rw [isEntrywiseNonneg_iff]; intro i j; simpa using hC.apply (0, i) (ℓ, j)

end Defs

section ReductionAndSpectrum

private lemma delayCompanion_compl_pow_apply {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (L + 1) → Matrix ι ι ℝ) (n : ℕ) :
    ∀ (a b : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ)),
      (((delayCompanion B).submatrix
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)) ^ n) a b =
        if b.1.1.val + n = a.1.1.val ∧ a.1.2 = b.1.2 then 1 else 0 := by
  set S₀ : Set (Fin (L + 1) × ι) := {p | p.1 = 0}
  set N : Matrix ↥S₀ᶜ ↥S₀ᶜ ℝ :=
    (delayCompanion B).submatrix (Subtype.val : ↥S₀ᶜ → _) (Subtype.val : ↥S₀ᶜ → _)
  induction n with
  | zero =>
    intro a b
    change (N ^ 0) a b = _
    rw [pow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [one_apply_ne hab]
      have hnot : ¬ (b.1.1.val + 0 = a.1.1.val ∧ a.1.2 = b.1.2) := by
        rintro ⟨h1, h2⟩
        exact hab (Subtype.ext (Prod.ext (Fin.ext (by omega)) h2))
      simp only [hnot, ↓reduceIte]
  | succ n ih =>
    intro a b
    change (N ^ (n + 1)) a b = _
    rw [pow_succ, Matrix.mul_apply]
    by_cases hlt : b.1.1.val + 1 < L + 1
    · let c₀ : ↥S₀ᶜ := ⟨(⟨b.1.1.val + 1, hlt⟩, b.1.2), fun hc ↦
        Nat.succ_ne_zero _ (congrArg Fin.val hc)⟩
      rw [Finset.sum_eq_single c₀]
      · rw [ih a c₀]
        have hNc : N c₀ b = 1 := by simp [N, delayCompanion_def, c₀]
        rw [hNc, mul_one]
        have hiff : (b.1.1.val + 1 + n = a.1.1.val ∧ a.1.2 = b.1.2) ↔
            (b.1.1.val + (n + 1) = a.1.1.val ∧ a.1.2 = b.1.2) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        simp [c₀, hiff]
      · intro c _ hc
        have hNc0 : N c b = 0 := by
          have hc_ne : c.1.1.val ≠ 0 := fun h0 ↦ c.2 (Fin.ext h0)
          simp only [N, submatrix_apply, delayCompanion_def, of_apply, hc_ne, ↓reduceIte]
          split_ifs with hcond
          · exfalso
            refine hc (Subtype.ext (Prod.ext (Fin.ext ?_) hcond.2))
            exact hcond.1.symm
          · rfl
        rw [hNc0, mul_zero]
      · intro hc₀; exact absurd (Finset.mem_univ c₀) hc₀
    · have hsum0 : ∑ c : ↥S₀ᶜ, (N ^ n) a c * N c b = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hc_ne : c.1.1.val ≠ 0 := fun h0 ↦ c.2 (Fin.ext h0)
        have hNc0 : N c b = 0 := by
          simp only [N, submatrix_apply, delayCompanion_def, of_apply, hc_ne, ↓reduceIte]
          have h1 : b.1.1.val + 1 ≠ c.1.1.val := by have := c.1.1.isLt; omega
          simp [h1]
        rw [hNc0, mul_zero]
      rw [hsum0]
      have hnot : b.1.1.val + (n + 1) ≠ a.1.1.val := by have := a.1.1.isLt; omega
      simp [hnot]

private lemma delayCompanion_compl_pow_eq_zero {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (L + 1) → Matrix ι ι ℝ) :
    ((delayCompanion B).submatrix
      (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)
      (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)) ^ L = 0 := by
  ext a b
  rw [delayCompanion_compl_pow_apply, Matrix.zero_apply]
  have hb_pos : 1 ≤ b.1.1.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ b.2 (Fin.ext h0)
  have ha_lt : a.1.1.val < L + 1 := a.1.1.isLt
  have hne : b.1.1.val + L ≠ a.1.1.val := by omega
  simp [hne]

private lemma finite_neumann_inv_of_pow_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : Matrix κ κ ℝ} {L : ℕ} (hNL : N ^ L = 0) {ζ : ℝ} (hζ : ζ ≠ 0) :
    IsUnit (ζ • (1 : Matrix κ κ ℝ) - N) ∧
      (ζ • (1 : Matrix κ κ ℝ) - N)⁻¹ = ∑ n ∈ Finset.range L, (ζ⁻¹ ^ (n + 1)) • N ^ n := by
  have htel : ∀ m : ℕ,
      (ζ • (1 : Matrix κ κ ℝ) - N) * (∑ n ∈ Finset.range m, (ζ⁻¹ ^ (n + 1)) • N ^ n) =
        1 - (ζ⁻¹ ^ m) • N ^ m ∧
      (∑ n ∈ Finset.range m, (ζ⁻¹ ^ (n + 1)) • N ^ n) * (ζ • (1 : Matrix κ κ ℝ) - N) =
        1 - (ζ⁻¹ ^ m) • N ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hinv : ζ * ζ⁻¹ ^ (m + 1) = ζ⁻¹ ^ m := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
      constructor
      · rw [Finset.sum_range_succ, Matrix.mul_add, ih.1, sub_mul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul, hinv, ← pow_succ']; abel
      · rw [Finset.sum_range_succ, Matrix.add_mul, ih.2, mul_sub, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, smul_smul, hinv, ← pow_succ]; abel
  obtain ⟨hl, hr⟩ := htel L
  rw [hNL, smul_zero, sub_zero] at hl hr
  exact ⟨⟨⟨ζ • 1 - N, ∑ n ∈ Finset.range L, (ζ⁻¹ ^ (n + 1)) • N ^ n, hl, hr⟩, rfl⟩,
    inv_eq_right_inv hl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Explicit scalar isospectral reduction of a delay companion matrix**: for every `ζ ≠ 0`,
`ζ • 1 - C_WW` is invertible on `S₀ᶜ = {p | p.1 = 0}ᶜ`, and reindexing
`isospectralReductionEval (delayCompanion B) {p | p.1 = 0} ζ` along `i ↦ ⟨(0, i), rfl⟩` yields
`∑ ℓ : Fin (L + 1), (ζ⁻¹ ^ ℓ.val) • B ℓ`. -/
theorem isospectralReductionEval_delayCompanion_eq {L : ℕ} (B : Fin (L + 1) → Matrix ι ι ℝ)
    {ζ : ℝ} (hζ : ζ ≠ 0) :
    IsUnit (ζ • 1 -
        (delayCompanion B).submatrix
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)) ∧
      (isospectralReductionEval (delayCompanion B) {p | p.1 = 0} ζ).submatrix
          (fun i : ι ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin (L + 1) × ι | p.1 = 0}))
          (fun i : ι ↦ ⟨(0, i), rfl⟩) =
        ∑ ℓ : Fin (L + 1), (ζ⁻¹ ^ ℓ.val) • B ℓ := by
  obtain ⟨hunit, hinv⟩ := finite_neumann_inv_of_pow_eq_zero (delayCompanion_compl_pow_eq_zero B) hζ
  refine ⟨hunit, ?_⟩
  ext i j
  cases L with
  | zero =>
    set S₀ : Set (Fin 1 × ι) := {p | p.1 = 0}
    have hEmp : IsEmpty ↥S₀ᶜ := ⟨fun ⟨⟨a, _⟩, ha⟩ ↦ ha (Subsingleton.elim a 0)⟩
    rw [submatrix_apply, isospectralReductionEval_apply, Matrix.mul_apply, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.sum_univ_one]
    simp
  | succ L' =>
    set S₀ : Set (Fin (L' + 1 + 1) × ι) := {p | p.1 = 0}
    set C := delayCompanion B
    set N : Matrix ↥S₀ᶜ ↥S₀ᶜ ℝ := C.submatrix Subtype.val Subtype.val
    rw [submatrix_apply, isospectralReductionEval_apply]
    change C (0, i) (0, j) +
      (C.submatrix Subtype.val (Subtype.val : ↥S₀ᶜ → _) * (ζ • 1 - N)⁻¹ *
        C.submatrix (Subtype.val : ↥S₀ᶜ → _) Subtype.val) ⟨(0, i), rfl⟩ ⟨(0, j), rfl⟩ = _
    rw [show C (0, i) (0, j) = B 0 i j by simp [C],
      show (ζ • (1 : Matrix ↥S₀ᶜ ↥S₀ᶜ ℝ) - N)⁻¹ =
        ∑ n ∈ Finset.range (L' + 1), (ζ⁻¹ ^ (n + 1)) • N ^ n from hinv]
    let w₁ : ↥S₀ᶜ := ⟨(⟨1, by omega⟩, j), fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)⟩
    have hWS : ∀ b : ↥S₀ᶜ, C b.1 (0, j) = if b = w₁ then 1 else 0 := fun b ↦ by
      by_cases hbw : b = w₁
      · subst hbw; simp [C, delayCompanion_def, w₁]
      · simp only [hbw, ↓reduceIte]
        have hb_ne : b.1.1.val ≠ 0 := fun h0 ↦ b.2 (Fin.ext h0)
        simp only [C, delayCompanion_def, of_apply, hb_ne, ↓reduceIte, Fin.val_zero, zero_add]
        have hnot : ¬ (1 = b.1.1.val ∧ b.1.2 = j) := by
          rintro ⟨h1, h2⟩
          refine hbw (Subtype.ext (Prod.ext (Fin.ext ?_) h2))
          exact h1.symm
        simp only [hnot, ↓reduceIte]
    have hmul_WS : (C.submatrix Subtype.val (Subtype.val : ↥S₀ᶜ → _) *
        (∑ n ∈ Finset.range (L' + 1), (ζ⁻¹ ^ (n + 1)) • N ^ n) *
        C.submatrix (Subtype.val : ↥S₀ᶜ → _) Subtype.val) ⟨(0, i), rfl⟩ ⟨(0, j), rfl⟩ =
        ∑ k : Fin (L' + 1), ζ⁻¹ ^ (k.val + 1) *
          ∑ a : ↥S₀ᶜ, B a.1.1 i a.1.2 * (N ^ k.val) a w₁ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single w₁
        (fun b _ hbw ↦ by simp [hWS b, hbw])
        (fun hw₁ ↦ absurd (Finset.mem_univ w₁) hw₁)]
      simp only [submatrix_apply, hWS w₁, ↓reduceIte, mul_one, Matrix.mul_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hSW : C (0, i) a.1 = B a.1.1 i a.1.2 := by simp [C]
      rw [hSW]; ring
    rw [hmul_WS]
    have hinner : ∀ k : Fin (L' + 1),
        ∑ a : ↥S₀ᶜ, B a.1.1 i a.1.2 * (N ^ k.val) a w₁ = B k.succ i j := fun k ↦ by
      let aₖ : ↥S₀ᶜ := ⟨(k.succ, j), fun ha ↦ Fin.succ_ne_zero k ha⟩
      rw [Finset.sum_eq_single aₖ]
      · rw [delayCompanion_compl_pow_apply B k.val aₖ w₁]
        have hcond : w₁.1.1.val + k.val = aₖ.1.1.val ∧ aₖ.1.2 = w₁.1.2 :=
          ⟨Nat.add_comm 1 k.val, rfl⟩
        simp only [hcond, and_self, ↓reduceIte, mul_one]; rfl
      · intro a _ ha
        rw [delayCompanion_compl_pow_apply B k.val a w₁]
        have hnot : ¬ (w₁.1.1.val + k.val = a.1.1.val ∧ a.1.2 = w₁.1.2) := by
          rintro ⟨h1, h2⟩
          refine ha (Subtype.ext (Prod.ext (Fin.ext ?_) h2))
          change a.1.1.val = k.val + 1
          have hwval : w₁.1.1.val = 1 := rfl
          omega
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro haₖ; exact absurd (Finset.mem_univ aₖ) haₖ
    have hsum_eq : ∑ k : Fin (L' + 1), ζ⁻¹ ^ (k.val + 1) *
        ∑ a : ↥S₀ᶜ, B a.1.1 i a.1.2 * (N ^ k.val) a w₁ =
        ∑ k : Fin (L' + 1), ζ⁻¹ ^ (k.val + 1) * B k.succ i j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hinner k]
    rw [hsum_eq, Matrix.sum_apply,
      Fin.sum_univ_succ (f := fun ℓ : Fin (L' + 1 + 1) ↦ (ζ⁻¹ ^ ℓ.val • B ℓ) i j)]
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]

/-- **Explicit isoradial reduction of a delay companion matrix**: whenever
`0 < perronRoot (delayCompanion B)`, the complementary pencil on `{p | p.1 = 0}ᶜ` is a unit and
reindexing `isoradialReduction (delayCompanion B) {p | p.1 = 0}` along `i ↦ ⟨(0, i), rfl⟩` equals
`∑ ℓ : Fin (L + 1), (perronRoot (delayCompanion B))⁻¹ ^ ℓ.val • B ℓ`. -/
theorem isoradialReduction_delayCompanion_eq {L : ℕ} (B : Fin (L + 1) → Matrix ι ι ℝ)
    (hρ : 0 < perronRoot (delayCompanion B)) :
    IsUnit (perronRoot (delayCompanion B) • 1 -
        (delayCompanion B).submatrix
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)
          (Subtype.val : ↥({p : Fin (L + 1) × ι | p.1 = 0}ᶜ) → _)) ∧
      (isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
          (fun i : ι ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin (L + 1) × ι | p.1 = 0}))
          (fun i : ι ↦ ⟨(0, i), rfl⟩) =
        ∑ ℓ : Fin (L + 1), (perronRoot (delayCompanion B))⁻¹ ^ ℓ.val • B ℓ := by
  rw [isoradialReduction_def]
  exact isospectralReductionEval_delayCompanion_eq B hρ.ne'

private def delayTopEquiv (L : ℕ) (κ : Type*) :
    κ ≃ ↥({p : Fin (L + 1) × κ | p.1 = 0}) where
  toFun i := ⟨(0, i), rfl⟩
  invFun s := s.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl)

private lemma perronRoot_delayCompanion_weighted_sum_eq {L : ℕ}
    {B : Fin (L + 1) → Matrix ι ι ℝ} (hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg)
    (hρ : 0 < perronRoot (delayCompanion B)) :
    perronRoot (∑ ℓ : Fin (L + 1), (perronRoot (delayCompanion B))⁻¹ ^ ℓ.val • B ℓ) =
      perronRoot (delayCompanion B) := by
  obtain ⟨hunit, hred⟩ := isoradialReduction_delayCompanion_eq B hρ
  rw [← hred]
  change perronRoot ((isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
    (delayTopEquiv L ι) (delayTopEquiv L ι)) = perronRoot (delayCompanion B)
  rw [perronRoot_submatrix_equiv,
    perronRoot_isoradialReduction_eq (isEntrywiseNonneg_delayCompanion hB) _ hunit]

/-- **Spectral-radius zero equivalence for delay companion matrices**: for entrywise nonnegative
`B 0, ..., B L`, `perronRoot (delayCompanion B) = 0` iff `perronRoot (∑ ℓ, B ℓ) = 0`. -/
theorem perronRoot_delayCompanion_eq_zero_iff {L : ℕ} {B : Fin (L + 1) → Matrix ι ι ℝ}
    (hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg) :
    perronRoot (delayCompanion B) = 0 ↔ perronRoot (∑ ℓ : Fin (L + 1), B ℓ) = 0 := by
  set C := delayCompanion B
  set Ssum := ∑ ℓ : Fin (L + 1), B ℓ
  have hSsum_nn : Ssum.IsEntrywiseNonneg := isEntrywiseNonneg_sum fun ℓ _ ↦ hB ℓ
  constructor
  · intro hC0
    by_contra hS0
    have hμ_pos : 0 < perronRoot Ssum :=
      lt_of_le_of_ne (perronRoot_nonneg Ssum) (Ne.symm hS0)
    have _ : Nonempty ι := by
      rcases isEmpty_or_nonempty ι with _ | hne
      · rw [perronRoot_eq_zero_of_isEmpty] at hμ_pos; exact absurd hμ_pos (lt_irrefl 0)
      · exact hne
    obtain ⟨μ₀, hμ₀, hspecS, v, hv0, hv_ne, hSv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hSsum_nn.apply i j)
    have hμ_eq : μ₀ = perronRoot Ssum := by
      rw [perronRoot_def, hspecS, ENNReal.toReal_ofReal hμ₀]
    rw [hμ_eq] at hSv
    set c : ℝ := min 1 (perronRoot Ssum)
    have hc_pos : 0 < c := lt_min zero_lt_one hμ_pos
    have hc_le_one : c ≤ 1 := min_le_left 1 _
    have hc_le_μ : c ≤ perronRoot Ssum := min_le_right 1 _
    set u : Fin (L + 1) × ι → ℝ := fun p ↦ c ^ (L - p.1.val) * v p.2
    have hu0 : 0 ≤ u := fun p ↦ mul_nonneg (pow_nonneg hc_pos.le _) (hv0 p.2)
    have hu_ne : u ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      intro hu_zero
      have h0 := congrFun hu_zero (0, i₀)
      simp only [u, Fin.val_zero, Nat.sub_zero, Pi.zero_apply, mul_eq_zero] at h0
      exact hi₀ (h0.resolve_left (pow_ne_zero L hc_pos.ne'))
    have hCu : c • u ≤ C *ᵥ u := by
      rintro ⟨a, i⟩
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k, rfl⟩
      · have htop : (C *ᵥ u) (0, i) =
            ∑ ℓ : Fin (L + 1), ∑ j : ι, B ℓ i j * (c ^ (L - ℓ.val) * v j) := by
          simp only [C, mulVec, dotProduct, Fintype.sum_prod_type, delayCompanion_apply_zero, u]
        rw [htop]
        have hpow_ge : ∀ ℓ : Fin (L + 1), c ^ L ≤ c ^ (L - ℓ.val) := fun ℓ ↦
          pow_le_pow_of_le_one hc_pos.le hc_le_one (Nat.sub_le L ℓ.val)
        calc (c • u) (0, i)
            = c * (c ^ L * v i) := by simp [u]
          _ ≤ perronRoot Ssum * (c ^ L * v i) :=
              mul_le_mul_of_nonneg_right hc_le_μ (mul_nonneg (pow_nonneg hc_pos.le L) (hv0 i))
          _ = c ^ L * (Ssum *ᵥ v) i := by rw [hSv, Pi.smul_apply, smul_eq_mul]; ring
          _ = ∑ ℓ : Fin (L + 1), ∑ j : ι, B ℓ i j * (c ^ L * v j) := by
              simp only [Ssum, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ ℓ : Fin (L + 1), ∑ j : ι, B ℓ i j * (c ^ (L - ℓ.val) * v j) :=
              Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hpow_ge ℓ) (hv0 j)) ((hB ℓ).apply i j)
      · have hsub : (C *ᵥ u) (k.succ, i) = u (k.castSucc, i) := by
          simp only [C, mulVec, dotProduct]
          rw [Finset.sum_eq_single (k.castSucc, i)]
          · simp [delayCompanion_apply_succ]
          · intro q _ hq
            rw [delayCompanion_apply_succ]
            have hnot : ¬ (q.1 = k.castSucc ∧ i = q.2) := by
              rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2.symm)
            simp [hnot]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsub]
        have hexp : L - k.val = (L - (k.val + 1)) + 1 := by have hk := k.isLt; omega
        simp only [Pi.smul_apply, smul_eq_mul, u, Fin.val_castSucc, Fin.val_succ, hexp, pow_succ']
        exact le_of_eq (mul_assoc _ _ _).symm
    have hc_le_C : c ≤ perronRoot C :=
      le_perronRoot_of_smul_le_mulVec (isEntrywiseNonneg_delayCompanion hB) hu0 hu_ne hCu
    linarith
  · intro hS0
    by_contra hC_ne
    have hr_pos : 0 < perronRoot C :=
      lt_of_le_of_ne (perronRoot_nonneg C) (Ne.symm hC_ne)
    set r := perronRoot C
    have hM_pr : perronRoot (∑ ℓ : Fin (L + 1), r⁻¹ ^ ℓ.val • B ℓ) = r :=
      perronRoot_delayCompanion_weighted_sum_eq hB hr_pos
    set K : ℝ := max 1 r⁻¹ ^ L
    have hK_pos : 0 < K := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 r⁻¹)) L
    have hM_nn : (∑ ℓ : Fin (L + 1), r⁻¹ ^ ℓ.val • B ℓ).IsEntrywiseNonneg :=
      isEntrywiseNonneg_sum fun ℓ _ ↦ (hB ℓ).smul (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)
    have hM_le_K : ∀ i j, (∑ ℓ : Fin (L + 1), r⁻¹ ^ ℓ.val • B ℓ) i j ≤ (K • Ssum) i j := by
      intro i j
      simp only [Ssum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hpow_le : r⁻¹ ^ ℓ.val ≤ K :=
        (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) (le_max_right 1 r⁻¹) ℓ.val).trans
          (pow_le_pow_right₀ (le_max_left 1 r⁻¹) (Nat.le_of_lt_succ ℓ.isLt))
      exact mul_le_mul_of_nonneg_right hpow_le ((hB ℓ).apply i j)
    have hS_lt : perronRoot Ssum < r / K := by rw [hS0]; exact div_pos hr_pos hK_pos
    set w : ι → ℝ := perronWeight Ssum (r / K)
    have hw_pos : ∀ i, 0 < w i := perronWeight_pos hSsum_nn hS_lt
    have hSw_lt : ∀ i, (Ssum *ᵥ w) i < (r / K) * w i := mulVec_perronWeight_lt hS_lt
    have hKSw_lt : ∀ i, ((K • Ssum) *ᵥ w) i < r * w i := fun i ↦ by
      have hi := hSw_lt i
      have hmul : ((K • Ssum) *ᵥ w) i = K * (Ssum *ᵥ w) i := by simp [smul_mulVec]
      rw [hmul]
      have hcalc : K * (r / K * w i) = r * w i := by field_simp [hK_pos.ne']
      nlinarith
    have hKS_pr_lt : perronRoot (K • Ssum) < r :=
      perronRoot_lt_of_exists_pos_mulVec_lt (hSsum_nn.smul hK_pos.le) hr_pos hw_pos hKSw_lt
    have hr_le : r ≤ perronRoot (K • Ssum) :=
      hM_pr ▸ perronRoot_le_of_entrywise_le hM_nn hM_le_K
    linarith

/-- **Subcriticality equivalence (`perronRoot < 1`) for delay companion matrices**: for entrywise
nonnegative `B 0, ..., B L`, `perronRoot (delayCompanion B) < 1` holds if and only if
`perronRoot (∑ ℓ, B ℓ) < 1`. -/
theorem perronRoot_delayCompanion_lt_one_iff {L : ℕ} {B : Fin (L + 1) → Matrix ι ι ℝ}
    (hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg) :
    perronRoot (delayCompanion B) < 1 ↔ perronRoot (∑ ℓ : Fin (L + 1), B ℓ) < 1 := by
  set C := delayCompanion B
  set Ssum := ∑ ℓ : Fin (L + 1), B ℓ
  have hSsum_nn : Ssum.IsEntrywiseNonneg := isEntrywiseNonneg_sum fun ℓ _ ↦ hB ℓ
  constructor
  · intro hC1
    rcases eq_or_lt_of_le (perronRoot_nonneg C) with hC0 | hr_pos
    · rw [(perronRoot_delayCompanion_eq_zero_iff hB).mp hC0.symm]
      exact zero_lt_one
    · have hM_pr := perronRoot_delayCompanion_weighted_sum_eq hB hr_pos
      have hinv_ge : 1 ≤ (perronRoot C)⁻¹ := one_le_inv₀ hr_pos |>.mpr hC1.le
      have hS_le : ∀ i j, Ssum i j ≤
          (∑ ℓ : Fin (L + 1), (perronRoot C)⁻¹ ^ ℓ.val • B ℓ) i j := fun i j ↦ by
        simp only [Ssum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun ℓ _ ↦ by
          simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hinv_ge) ((hB ℓ).apply i j)
      exact (perronRoot_le_of_entrywise_le hSsum_nn hS_le).trans_lt (hM_pr.trans_lt hC1)
  · intro hS1
    by_contra! hC_ge
    have hr_pos : 0 < perronRoot C := lt_of_lt_of_le zero_lt_one hC_ge
    have hM_pr := perronRoot_delayCompanion_weighted_sum_eq hB hr_pos
    have hM_nn : (∑ ℓ : Fin (L + 1), (perronRoot C)⁻¹ ^ ℓ.val • B ℓ).IsEntrywiseNonneg :=
      isEntrywiseNonneg_sum fun ℓ _ ↦ (hB ℓ).smul (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)
    have hinv_le : (perronRoot C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_ge
    have hM_le : ∀ i j, (∑ ℓ : Fin (L + 1), (perronRoot C)⁻¹ ^ ℓ.val • B ℓ) i j ≤
        Ssum i j := fun i j ↦ by
      simp only [Ssum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hpow_le : (perronRoot C)⁻¹ ^ ℓ.val ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr hr_pos.le) hinv_le
      simpa using mul_le_mul_of_nonneg_right hpow_le ((hB ℓ).apply i j)
    have hr_le : perronRoot C ≤ perronRoot Ssum :=
      hM_pr ▸ perronRoot_le_of_entrywise_le hM_nn hM_le
    linarith

end ReductionAndSpectrum

/-! ### 5. Concrete subcritical and supercritical `Fin 2` delay-companion witnesses -/

section Witnesses

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- **Subcritical `Fin 2` delay-companion witness** (`L = 1`): for `B 0 = (1/6) I_2` and
`B 1 = ![![0, 1/6], ![1/6, 0]]`, both blocks are entrywise nonnegative,
`perronRoot (B 0 + B 1) = 1 / 3 < 1`, `perronRoot (delayCompanion B) = 1 / 2 < 1`, and the
reindexed isoradial reduction onto `{p | p.1 = 0}` equals `![![1/6, 1/3], ![1/3, 1/6]]`. -/
theorem exists_delayCompanion_perronRoot_lt_one_fin_two :
    ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ ℓ, (B ℓ).IsEntrywiseNonneg) ∧
      perronRoot (∑ ℓ : Fin 2, B ℓ) = 1 / 3 ∧
      perronRoot (delayCompanion B) = 1 / 2 ∧
      perronRoot (delayCompanion B) < 1 ∧
      (isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
          (fun i : Fin 2 ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin 2 × Fin 2 | p.1 = 0}))
          (fun i : Fin 2 ↦ ⟨(0, i), rfl⟩) =
        of ![![1 / 6, 1 / 3], ![1 / 3, 1 / 6]] := by
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![of ![![1 / 6, 0], ![0, 1 / 6]], of ![![0, 1 / 6], ![1 / 6, 0]]]
  have hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg := fun ℓ ↦ by
    rw [isEntrywiseNonneg_iff]
    intro i j; fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hS_nn : (∑ ℓ : Fin 2, B ℓ).IsEntrywiseNonneg := isEntrywiseNonneg_sum fun ℓ _ ↦ hB ℓ
  have hS_pr : perronRoot (∑ ℓ : Fin 2, B ℓ) = 1 / 3 := by
    refine perronRoot_eq_of_pos_mulVec hS_nn (by norm_num)
      (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) ?_
    ext i
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      · simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
          smul_eq_mul]
        norm_num
  have hC_pr : perronRoot (delayCompanion B) = 1 / 2 := by
    let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else 2
    have hu_pos : ∀ p, 0 < u p := fun p ↦ by simp only [u]; split_ifs <;> norm_num
    refine perronRoot_eq_of_pos_mulVec (isEntrywiseNonneg_delayCompanion hB) (by norm_num)
      hu_pos ?_
    ext ⟨a, i⟩
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rcases fin_two_eq_zero_or_one a with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      norm_num [B, u, delayCompanion_def, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  have hred : (isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
      (fun i : Fin 2 ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin 2 × Fin 2 | p.1 = 0}))
      (fun i : Fin 2 ↦ ⟨(0, i), rfl⟩) = of ![![1 / 6, 1 / 3], ![1 / 3, 1 / 6]] := by
    rw [(isoradialReduction_delayCompanion_eq (L := 1) B (by rw [hC_pr]; norm_num)).2, hC_pr]
    ext i j
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
      norm_num [B, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨B, hB, hS_pr, hC_pr, by rw [hC_pr]; norm_num, hred⟩

/-- **Supercritical `Fin 2` delay-companion witness** (`L = 1`): for `B 0 = (1/2) I_2` and
`B 1 = ![![0, 3], ![3, 0]]`, `perronRoot (B 0) = 1 / 2 < 1` individually, while
`perronRoot (B 0 + B 1) = 7 / 2 > 1`, `perronRoot (delayCompanion B) = 2 > 1` (hence
`¬ perronRoot (delayCompanion B) < 1`), and the reindexed isoradial reduction onto
`{p | p.1 = 0}` equals `![![1/2, 3/2], ![3/2, 1/2]]`. -/
theorem exists_delayCompanion_one_lt_perronRoot_fin_two :
    ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ ℓ, (B ℓ).IsEntrywiseNonneg) ∧
      perronRoot (B 0) = 1 / 2 ∧
      perronRoot (∑ ℓ : Fin 2, B ℓ) = 7 / 2 ∧
      perronRoot (delayCompanion B) = 2 ∧
      1 < perronRoot (delayCompanion B) ∧
      ¬ perronRoot (delayCompanion B) < 1 ∧
      (isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
          (fun i : Fin 2 ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin 2 × Fin 2 | p.1 = 0}))
          (fun i : Fin 2 ↦ ⟨(0, i), rfl⟩) =
        of ![![1 / 2, 3 / 2], ![3 / 2, 1 / 2]] := by
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![of ![![1 / 2, 0], ![0, 1 / 2]], of ![![0, 3], ![3, 0]]]
  have hB : ∀ ℓ, (B ℓ).IsEntrywiseNonneg := fun ℓ ↦ by
    rw [isEntrywiseNonneg_iff]
    intro i j; fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hB0_pr : perronRoot (B 0) = 1 / 2 := by
    refine perronRoot_eq_of_pos_mulVec (hB 0) (by norm_num)
      (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) ?_
    ext i
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      · simp only [B, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hS_nn : (∑ ℓ : Fin 2, B ℓ).IsEntrywiseNonneg := isEntrywiseNonneg_sum fun ℓ _ ↦ hB ℓ
  have hS_pr : perronRoot (∑ ℓ : Fin 2, B ℓ) = 7 / 2 := by
    refine perronRoot_eq_of_pos_mulVec hS_nn (by norm_num)
      (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) ?_
    ext i
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      · simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
          smul_eq_mul]
        norm_num
  have hC_pr : perronRoot (delayCompanion B) = 2 := by
    let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 2 else 1
    have hu_pos : ∀ p, 0 < u p := fun p ↦ by simp only [u]; split_ifs <;> norm_num
    refine perronRoot_eq_of_pos_mulVec (isEntrywiseNonneg_delayCompanion hB) (by norm_num)
      hu_pos ?_
    ext ⟨a, i⟩
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rcases fin_two_eq_zero_or_one a with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      norm_num [B, u, delayCompanion_def, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  have hred : (isoradialReduction (delayCompanion B) {p | p.1 = 0}).submatrix
      (fun i : Fin 2 ↦ (⟨(0, i), rfl⟩ : ↥{p : Fin 2 × Fin 2 | p.1 = 0}))
      (fun i : Fin 2 ↦ ⟨(0, i), rfl⟩) = of ![![1 / 2, 3 / 2], ![3 / 2, 1 / 2]] := by
    rw [(isoradialReduction_delayCompanion_eq (L := 1) B (by rw [hC_pr]; norm_num)).2, hC_pr]
    ext i j
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
      norm_num [B, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨B, hB, hB0_pr, hS_pr, hC_pr, by rw [hC_pr]; norm_num, by rw [hC_pr]; norm_num, hred⟩

end Witnesses

end DelayCompanion

end PaperLib.Matrix
