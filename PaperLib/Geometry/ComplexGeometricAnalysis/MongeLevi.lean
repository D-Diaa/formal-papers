/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeRegularity
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeYau

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Hermitian PosDef Bounds and Realified Levi Matrix Calculus

This module provides foundational algebraic and differential-calculus tools for the nonlinear
complex Monge–Ampère regularity bootstrap and Banach-space analysis:
1. Compact uniform quadratic bounds for continuous families of positive definite Hermitian matrices
   (`exists_posDef_quadForm_bounds_of_continuousOn`), Hermitian entry bounds via polarization
   (`norm_entry_le_of_posDef_quadForm`), and complex matrix-inverse Hölder regularity
   (`holderOnWith_matrix_inv_complex`).
2. Directional derivative helper along affine lines (`hasDerivAt_comp_add_smul`) and realified
   Levi matrix calculus (`realifyLeviMatrix`, `realifyLeviMatrix_apply`,
   `isHermitian_realifyLeviMatrix`,
   `sum_realifyHermitian_fderiv_fderiv_eq_four_trace_realifyLeviMatrix`,
   `holderOnWith_realifyLeviMatrix`, `isCkHolderOn_realifyLeviMatrix`,
   `hasDerivAt_realifyLeviMatrix`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti TauCeti.PDE
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Section 1: Hermitian PosDef Bounds and Matrix-Inverse Hölder Estimate -/

section HermitianBounds

private theorem continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    {s : Set X} (t : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On a compact set `K`, a continuous family of positive definite Hermitian matrices satisfies
uniform quadratic bounds `0 < lam ≤ Lam`. -/
theorem exists_posDef_quadForm_bounds_of_continuousOn {X : Type*} [TopologicalSpace X]
    {n : ℕ} {K : Set X} (hK : IsCompact K) {M : X → Matrix (Fin n) (Fin n) ℂ}
    (hcont : ∀ i j, ContinuousOn (fun x ↦ M x i j) K)
    (hpos : ∀ x ∈ K, (M x).PosDef) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ x ∈ K, ∀ v : Fin n → ℂ,
        lam * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M x *ᵥ v)).re ∧
          (star v ⬝ᵥ (M x *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun x _ v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  by_cases hKne : K.Nonempty
  · let S : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.sphere 0 1
    have hSc : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩
      simp [S]
    let q : X × EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun p ↦
      (star ((realifyComplex n).symm p.2) ⬝ᵥ (M p.1 *ᵥ (realifyComplex n).symm p.2)).re
    have hq_cont : ContinuousOn q (K ×ˢ S) := by
      have heq : q = fun p ↦ ∑ i : Fin n, ∑ j : Fin n,
          (star ((realifyComplex n).symm p.2 i) * M p.1 i j *
            (realifyComplex n).symm p.2 j).re := by
        funext p
        simp only [q, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
          Complex.re_sum, mul_assoc]
      rw [heq]
      refine continuousOn_finset_sum_aux Finset.univ fun i _ ↦
        continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
      have hcoord (k : Fin n) :
          Continuous (fun p : X × EuclideanSpace ℝ (Fin (2 * n)) ↦
            (realifyComplex n).symm p.2 k) :=
        (continuous_apply k).comp ((realifyComplex n).symm.continuous.comp continuous_snd)
      have hMij : ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin (2 * n)) ↦ M p.1 i j)
          (K ×ˢ S) :=
        (hcont i j).comp continuousOn_fst fun p hp ↦ hp.1
      have hstar : ContinuousOn
          (fun p : X × EuclideanSpace ℝ (Fin (2 * n)) ↦
            star ((realifyComplex n).symm p.2 i)) (K ×ˢ S) :=
        (continuous_star.comp (hcoord i)).continuousOn
      exact Complex.continuous_re.comp_continuousOn
        ((hstar.mul hMij).mul (hcoord j).continuousOn)
    obtain ⟨pmin, hpmin_mem, hpmin⟩ := (hK.prod hSc).exists_isMinOn (hKne.prod hSne) hq_cont
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := (hK.prod hSc).exists_isMaxOn (hKne.prod hSne) hq_cont
    set lam : ℝ := q pmin
    set Lam : ℝ := q pmax
    have hq_pos : ∀ p ∈ K ×ˢ S, 0 < q p := by
      intro p hp
      have hne : (realifyComplex n).symm p.2 ≠ 0 := by
        intro h0
        have h2 : p.2 = 0 := (realifyComplex n).symm.injective (by simpa using h0)
        have h1 : ‖p.2‖ = 1 := by simpa [S, Metric.mem_sphere] using hp.2
        rw [h2, norm_zero] at h1
        norm_num at h1
      simpa [q, RCLike.re_to_complex] using (hpos p.1 hp.1).re_dotProduct_pos hne
    have hlam_pos : 0 < lam := hq_pos pmin hpmin_mem
    have hlam_le : lam ≤ Lam := hpmin hpmax_mem
    refine ⟨lam, Lam, hlam_pos, hlam_le, fun x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let ξ : EuclideanSpace ℝ (Fin (2 * n)) := realifyComplex n v
      have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv ((realifyComplex n).injective (by simpa [ξ] using h0))
      have hc_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      let η : EuclideanSpace ℝ (Fin (2 * n)) := ‖ξ‖⁻¹ • ξ
      have hη_mem : η ∈ S := by
        simp [S, η, norm_smul, inv_mul_cancel₀ hc_pos.ne']
      have hη_symm : (realifyComplex n).symm η = ‖ξ‖⁻¹ • v := by
        change (realifyComplex n).symm (‖ξ‖⁻¹ • realifyComplex n v) = ‖ξ‖⁻¹ • v
        rw [map_smul, (realifyComplex n).symm_apply_apply]
      have hq_scale : q (x, η) = (‖ξ‖ ^ 2)⁻¹ * (star v ⬝ᵥ (M x *ᵥ v)).re := by
        dsimp only [q]
        rw [hη_symm]
        have hsm : ∀ w : Fin n → ℂ, (‖ξ‖⁻¹ : ℝ) • w = ((‖ξ‖⁻¹ : ℝ) : ℂ) • w := fun _ ↦ rfl
        have hst : star ((‖ξ‖⁻¹ : ℝ) • v) = ((‖ξ‖⁻¹ : ℝ) : ℂ) • star v := by
          ext k
          simp [Complex.real_smul]
        rw [hst, hsm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc]
        norm_cast
        simp [Complex.mul_re, sq]
      have hnorm_v : (star v ⬝ᵥ v).re = ‖ξ‖ ^ 2 := dotProduct_star_self_re_eq_norm_sq v
      have hlo : lam ≤ q (x, η) := hpmin ⟨hx, hη_mem⟩
      have hhi : q (x, η) ≤ Lam := hpmax ⟨hx, hη_mem⟩
      rw [hq_scale] at hlo hhi
      rw [hnorm_v]
      have hc2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hc_pos
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hlo hc2_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hc2_pos.ne', one_mul] at h1
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hhi hc2_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hc2_pos.ne', one_mul] at h1
        linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, 1, zero_lt_one, le_rfl, fun _ hx ↦ hx.elim⟩

/-- Polarization entry bound: a positive semidefinite Hermitian matrix `A` with quadratic upper
bound `μ` has every entry bounded in norm by `2 * μ`. -/
theorem norm_entry_le_of_posDef_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : A.IsHermitian) {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ v : Fin n → ℂ,
      0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧ (star v ⬝ᵥ (A *ᵥ v)).re ≤ μ * (star v ⬝ᵥ v).re)
    (i j : Fin n) : ‖A i j‖ ≤ 2 * μ := by
  let e : Fin n → (Fin n → ℂ) := fun k ↦ Pi.single k (1 : ℂ)
  have hAji : A j i = conj (A i j) := by
    have h := congrFun (congrFun hHerm.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hquad_e (k l : Fin n) : star (e k) ⬝ᵥ (A *ᵥ e l) = A k l := by
    simp only [e, dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single l]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcomb (a b : ℂ) :
      star (a • e i + b • e j) ⬝ᵥ (A *ᵥ (a • e i + b • e j)) =
        conj a * a * A i i + conj a * b * A i j + conj b * a * A j i + conj b * b * A j j := by
    have hst : star (a • e i + b • e j) = conj a • star (e i) + conj b • star (e j) := by
      ext k; simp [star_add, star_mul, mul_comm]
    rw [hst, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hquad_e i i, hquad_e i j, hquad_e j i, hquad_e j j]
    simp only [smul_eq_mul]
    ring
  have hnorm_comb (a b : ℂ) (ha : ‖a‖ = 1) (hb1 : ‖b‖ = 1) :
      (star (a • e i + b • e j) ⬝ᵥ (a • e i + b • e j)).re ≤ 4 := by
    rw [dotProduct_star_self_re_eq_norm_sq, map_add]
    have hnorm_one (c : ℂ) (hc : ‖c‖ = 1) (k : Fin n) : ‖realifyComplex n (c • e k)‖ = 1 := by
      have hsq : ‖realifyComplex n (c • e k)‖ ^ 2 = 1 := by
        rw [← dotProduct_star_self_re_eq_norm_sq]
        simp only [e, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, mul_one, RCLike.star_def,
            ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
            hc, one_pow]
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      nlinarith [norm_nonneg (realifyComplex n (c • e k))]
    have htri : ‖realifyComplex n (a • e i) + realifyComplex n (b • e j)‖ ≤ 2 := by
      calc ‖realifyComplex n (a • e i) + realifyComplex n (b • e j)‖
          ≤ ‖realifyComplex n (a • e i)‖ + ‖realifyComplex n (b • e j)‖ := norm_add_le _ _
        _ = 1 + 1 := by rw [hnorm_one a ha i, hnorm_one b hb1 j]
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (realifyComplex n (a • e i) + realifyComplex n (b • e j))]
  have hq_bdd (a b : ℂ) (ha : ‖a‖ = 1) (hb1 : ‖b‖ = 1) :
      0 ≤ (star (a • e i + b • e j) ⬝ᵥ (A *ᵥ (a • e i + b • e j))).re ∧
      (star (a • e i + b • e j) ⬝ᵥ (A *ᵥ (a • e i + b • e j))).re ≤ 4 * μ := by
    have h1 := hb (a • e i + b • e j)
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h2 := hnorm_comb a b ha hb1
    nlinarith
  have hre_pol :
      (star ((1 : ℂ) • e i + (1 : ℂ) • e j) ⬝ᵥ (A *ᵥ ((1 : ℂ) • e i + (1 : ℂ) • e j))).re -
      (star ((1 : ℂ) • e i + (-1 : ℂ) • e j) ⬝ᵥ (A *ᵥ ((1 : ℂ) • e i + (-1 : ℂ) • e j))).re =
        4 * (A i j).re := by
    rw [hcomb 1 1, hcomb 1 (-1), hAji]
    simp only [map_one, map_neg, one_mul, neg_mul, mul_neg, mul_one, neg_neg,
      Complex.add_re, Complex.neg_re, Complex.conj_re]
    ring
  have him_pol :
      (star ((1 : ℂ) • e i + Complex.I • e j) ⬝ᵥ (A *ᵥ ((1 : ℂ) • e i + Complex.I • e j))).re -
      (star ((1 : ℂ) • e i + (-Complex.I) • e j) ⬝ᵥ
        (A *ᵥ ((1 : ℂ) • e i + (-Complex.I) • e j))).re = -(4 * (A i j).im) := by
    rw [hcomb 1 Complex.I, hcomb 1 (-Complex.I), hAji]
    simp only [map_one, map_neg, Complex.conj_I, one_mul, neg_mul, mul_neg, mul_one, neg_neg,
      Complex.I_mul_I, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  have hre_le : |(A i j).re| ≤ μ := by
    have h1 := hq_bdd 1 1 (by simp) (by simp)
    have h2 := hq_bdd 1 (-1) (by simp) (by simp)
    rw [abs_le]
    constructor <;> linarith
  have him_le : |(A i j).im| ≤ μ := by
    have h1 := hq_bdd 1 Complex.I (by simp) (by simp)
    have h2 := hq_bdd 1 (-Complex.I) (by simp) (by simp)
    rw [abs_le]
    constructor <;> linarith
  calc ‖A i j‖ ≤ |(A i j).re| + |(A i j).im| := by
        have hdecomp : A i j = ((A i j).re : ℂ) + ((A i j).im : ℂ) * Complex.I :=
          (Complex.re_add_im (A i j)).symm
        conv_lhs => rw [hdecomp]
        calc ‖((A i j).re : ℂ) + ((A i j).im : ℂ) * Complex.I‖
            ≤ ‖((A i j).re : ℂ)‖ + ‖((A i j).im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |(A i j).re| + |(A i j).im| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ μ + μ := add_le_add hre_le him_le
    _ = 2 * μ := by ring

/-- Entrywise `α`-Hölder regularity for the inverse of a uniformly bounded invertible family of
complex matrices via the resolvent identity `P(x)⁻¹ - P(y)⁻¹ = P(x)⁻¹ (P(y) - P(x)) P(y)⁻¹`. -/
theorem holderOnWith_matrix_inv_complex {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {s : Set X} {α C : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) {P : X → Matrix (Fin n) (Fin n) ℂ}
    (hunit : ∀ x ∈ s, IsUnit (P x))
    (hbdd : ∀ x ∈ s, ∀ i j, ‖(P x)⁻¹ i j‖ ≤ L)
    (hhol : ∀ i j, HolderOnWith C α (fun x ↦ P x i j) s) (i j : Fin n) :
    HolderOnWith ((n : ℝ≥0) ^ 2 * L.toNNReal ^ 2 * C) α (fun x ↦ (P x)⁻¹ i j) s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have hres : (P x)⁻¹ - (P y)⁻¹ = (P x)⁻¹ * (P y - P x) * (P y)⁻¹ := by
    have hPx : IsUnit (P x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit x hx)
    have hPy : IsUnit (P y).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit y hy)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (P x)⁻¹ (P y) (P y)⁻¹,
      Matrix.mul_nonsing_inv _ hPy, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPx, Matrix.one_mul]
  have hentry : (P x)⁻¹ i j - (P y)⁻¹ i j =
      ∑ p : Fin n, ∑ q : Fin n, (P x)⁻¹ i p * (P y p q - P x p q) * (P y)⁻¹ q j := by
    have h := congrFun (congrFun hres i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    exact h
  rw [dist_eq_norm, hentry]
  have hterm (p q : Fin n) :
      ‖(P x)⁻¹ i p * (P y p q - P x p q) * (P y)⁻¹ q j‖ ≤
        L ^ 2 * (C : ℝ) * dist x y ^ (α : ℝ) := by
    have h1 := (holderOnWith_iff_dist_le.mp (hhol p q)) y hy x hx
    rw [dist_eq_norm, dist_comm] at h1
    rw [norm_mul, norm_mul]
    calc ‖(P x)⁻¹ i p‖ * ‖P y p q - P x p q‖ * ‖(P y)⁻¹ q j‖
        ≤ L * ((C : ℝ) * dist x y ^ (α : ℝ)) * L := by
            gcongr
            · exact hbdd x hx i p
            · exact hbdd y hy q j
      _ = L ^ 2 * (C : ℝ) * dist x y ^ (α : ℝ) := by ring
  calc ‖∑ p : Fin n, ∑ q : Fin n, (P x)⁻¹ i p * (P y p q - P x p q) * (P y)⁻¹ q j‖
      ≤ ∑ p : Fin n, ‖∑ q : Fin n, (P x)⁻¹ i p * (P y p q - P x p q) * (P y)⁻¹ q j‖ :=
          norm_sum_le _ _
    _ ≤ ∑ p : Fin n, ∑ q : Fin n, ‖(P x)⁻¹ i p * (P y p q - P x p q) * (P y)⁻¹ q j‖ :=
          Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, (L ^ 2 * (C : ℝ) * dist x y ^ (α : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm p q
    _ = ((n : ℝ) ^ 2 * L ^ 2 * (C : ℝ)) * dist x y ^ (α : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
    _ = (((n : ℝ≥0) ^ 2 * L.toNNReal ^ 2 * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast
          rw [Real.coe_toNNReal L hL]

end HermitianBounds

/-! ### Section 2: Realified Levi Matrix Calculus -/

section RealifiedLevi

/-- Directional derivative along an affine line `t ↦ x + t • e` at `t = 0`. -/
theorem hasDerivAt_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x e : E}
    (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (f' e) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • e) e (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • e) := by simpa using hf
  simpa [Function.comp_def] using hf'.comp_hasDerivAt (0 : ℝ) hpath

/-- The complex Levi matrix of a real function `u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ` evaluated
via `realifyComplex n`. -/
def realifyLeviMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : Matrix (Fin n) (Fin n) ℂ :=
  leviMatrix (Pi.basisFun ℂ (Fin n)) (u ∘ realifyComplex n) ((realifyComplex n).symm x)

/-- Defining equation of `realifyLeviMatrix`. -/
theorem realifyLeviMatrix_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    realifyLeviMatrix u x =
      leviMatrix (Pi.basisFun ℂ (Fin n)) (u ∘ realifyComplex n) ((realifyComplex n).symm x) := by
  rfl

/-- Second derivative pullback under `realifyComplex n`. -/
private theorem fderiv_fderiv_comp_realifyComplex {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} {x : EuclideanSpace ℝ (Fin (2 * n))}
    (hu : ContDiffAt ℝ 2 u x) (a b : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ (u ∘ realifyComplex n)) ((realifyComplex n).symm x) a b =
      fderiv ℝ (fderiv ℝ u) x (realifyComplex n a) (realifyComplex n b) := by
  let L : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) := realifyComplex n
  let z : Fin n → ℂ := (realifyComplex n).symm x
  have hLz : L z = x := (realifyComplex n).apply_symm_apply x
  have hv1 : ∀ᶠ w in 𝓝 z, fderiv ℝ (u ∘ L) w = (fderiv ℝ u (L w)).comp L := by
    have hu1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      (hu.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [L.continuous.continuousAt.tendsto.eventually (by rwa [hLz])] with w hw
    exact (hw.hasFDerivAt.comp w L.hasFDerivAt).fderiv
  have hcomp_der : fderiv ℝ (fderiv ℝ (u ∘ L)) z =
      ((ContinuousLinearMap.compL ℝ (Fin n → ℂ) (EuclideanSpace ℝ (Fin (2 * n))) ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ u) x).comp L) := by
    have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun w ↦ fderiv ℝ u (L w)) ((fderiv ℝ (fderiv ℝ u) x).comp L) z := by
      rw [← hLz] at hu2 ⊢
      simpa [Function.comp_def] using hu2.hasFDerivAt.comp z L.hasFDerivAt
    have hhas : HasFDerivAt (fun w ↦ (fderiv ℝ u (L w)).comp L)
        (((ContinuousLinearMap.compL ℝ (Fin n → ℂ) (EuclideanSpace ℝ (Fin (2 * n))) ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ u) x).comp L)) z := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.compL ℝ (Fin n → ℂ)
          (EuclideanSpace ℝ (Fin (2 * n))) ℝ).flip L).hasFDerivAt.comp z h1
    rw [Filter.EventuallyEq.fderiv_eq hv1, hhas.fderiv]
  change fderiv ℝ (fderiv ℝ (u ∘ L)) z a b = _
  rw [hcomp_der]
  simp [L]

/-- Explicit real-coordinate formula for the entries of `realifyLeviMatrix u x`. -/
theorem realifyLeviMatrix_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hu : ContDiffAt ℝ 2 u x) (p q : Fin n) :
    realifyLeviMatrix u x p q =
      (((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) +
      Complex.I *
        (((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) -
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) := by
  have hRe_single (r : Fin n) :
      realifyComplex n (Pi.single r (1 : ℂ)) = EuclideanSpace.single (realIdx r) 1 := by
    rw [← realifyComplex_symm_single_realIdx r, (realifyComplex n).apply_symm_apply]
  have hIm_single (r : Fin n) :
      realifyComplex n (Complex.I • Pi.single r (1 : ℂ)) =
        EuclideanSpace.single (imagIdx r) 1 := by
    have hI : Complex.I • Pi.single r (1 : ℂ) = Pi.single r Complex.I := by
      ext j; by_cases h : j = r <;> simp [h]
    rw [hI, ← realifyComplex_symm_single_imagIdx r, (realifyComplex n).apply_symm_apply]
  apply Complex.ext
  · simp [realifyLeviMatrix, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply,
      fderiv_fderiv_comp_realifyComplex hu, hRe_single, hIm_single]
  · simp [realifyLeviMatrix, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply,
      fderiv_fderiv_comp_realifyComplex hu, hRe_single, hIm_single]

/-- `realifyLeviMatrix u x` is Hermitian whenever `u` is `C²` at `x`. -/
theorem isHermitian_realifyLeviMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hu : ContDiffAt ℝ 2 u x) :
    (realifyLeviMatrix u x).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, RCLike.star_def, realifyLeviMatrix_apply hu,
    realifyLeviMatrix_apply hu]
  have hsymm := hu.isSymmSndFDerivAt (by norm_num)
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hsymm (EuclideanSpace.single (realIdx q) 1) (EuclideanSpace.single (realIdx p) 1),
      hsymm (EuclideanSpace.single (imagIdx q) 1) (EuclideanSpace.single (imagIdx p) 1)]
  · simp only [Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    rw [hsymm (EuclideanSpace.single (imagIdx q) 1) (EuclideanSpace.single (realIdx p) 1),
      hsymm (EuclideanSpace.single (realIdx q) 1) (EuclideanSpace.single (imagIdx p) 1)]
    ring

/-- Second-order realified trace identity expressed directly in terms of `realifyLeviMatrix`. -/
theorem sum_realifyHermitian_fderiv_fderiv_eq_four_trace_realifyLeviMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hu : ContDiffAt ℝ 2 u x) :
    ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
        realifyHermitian A k l *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      4 * ((A * realifyLeviMatrix u x).trace).re := by
  have hu' : ContDiffAt ℝ 2 (u ∘ realifyComplex n) ((realifyComplex n).symm x) := by
    have h1 : ContDiffAt ℝ 2 u (realifyComplex n ((realifyComplex n).symm x)) := by
      simpa using hu
    exact h1.comp _ (realifyComplex n).contDiff.contDiffAt
  have h := sum_realifyHermitian_fderiv_fderiv_eq_four_trace_leviMatrix A hu'
  have hfn : (u ∘ realifyComplex n) ∘ (realifyComplex n).symm = u := by
    funext y; simp
  have hx : realifyComplex n ((realifyComplex n).symm x) = x :=
    (realifyComplex n).apply_symm_apply x
  simpa only [hfn, hx, realifyLeviMatrix] using h

/-- If `fderiv ℝ (fderiv ℝ u)` is `(V, α)`-Hölder on `s ⊆ U`, then every entry of
`realifyLeviMatrix u` is `(V, α)`-Hölder on `s`. -/
theorem holderOnWith_realifyLeviMatrix {n : ℕ} {α V : ℝ≥0}
    {U s : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U) (hs : s ⊆ U)
    {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hhol : HolderOnWith V α (fderiv ℝ (fderiv ℝ u)) s) (p q : Fin n) :
    HolderOnWith V α (fun x ↦ realifyLeviMatrix u x p q) s := by
  rw [holderOnWith_iff_dist_le] at hhol ⊢
  intro x hx y hy
  have hdx := realifyLeviMatrix_apply (hu.contDiffAt (hU.mem_nhds (hs hx))) p q
  have hdy := realifyLeviMatrix_apply (hu.contDiffAt (hU.mem_nhds (hs hy))) p q
  rw [dist_eq_norm, hdx, hdy]
  have hdiff (a b : Fin (2 * n)) :
      |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤
        (V : ℝ) * dist x y ^ (α : ℝ) := by
    have h1 := hhol x hx y hy
    rw [dist_eq_norm] at h1
    have hsub : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := rfl
    rw [hsub, ← Real.norm_eq_abs]
    have ha : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
    have hb : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by simp
    calc ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (EuclideanSpace.single a 1)‖ *
            ‖EuclideanSpace.single b (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ *
            ‖EuclideanSpace.single a (1 : ℝ)‖) * ‖EuclideanSpace.single b (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by rw [ha, hb, mul_one, mul_one]
      _ ≤ (V : ℝ) * dist x y ^ (α : ℝ) := h1
  set r₁ := fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
    (EuclideanSpace.single (realIdx q) 1) -
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (realIdx p) 1)
      (EuclideanSpace.single (realIdx q) 1)
  set r₂ := fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
    (EuclideanSpace.single (imagIdx q) 1) -
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (imagIdx p) 1)
      (EuclideanSpace.single (imagIdx q) 1)
  set i₁ := fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
    (EuclideanSpace.single (realIdx q) 1) -
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (imagIdx p) 1)
      (EuclideanSpace.single (realIdx q) 1)
  set i₂ := fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
    (EuclideanSpace.single (imagIdx q) 1) -
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (realIdx p) 1)
      (EuclideanSpace.single (imagIdx q) 1)
  have hrewrite :
      (((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) +
      Complex.I *
        (((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) -
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) -
      ((((fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) +
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) +
      Complex.I *
        (((fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) -
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ)) =
      (((r₁ + r₂) / 4 : ℝ) : ℂ) + Complex.I * (((i₁ - i₂) / 4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [r₁, r₂, i₁, i₂] <;> ring
  rw [hrewrite]
  calc ‖(((r₁ + r₂) / 4 : ℝ) : ℂ) + Complex.I * (((i₁ - i₂) / 4 : ℝ) : ℂ)‖
      ≤ ‖(((r₁ + r₂) / 4 : ℝ) : ℂ)‖ + ‖Complex.I * (((i₁ - i₂) / 4 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |(r₁ + r₂) / 4| + |(i₁ - i₂) / 4| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
    _ = |r₁ + r₂| / 4 + |i₁ - i₂| / 4 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ (|r₁| + |r₂|) / 4 + (|i₁| + |i₂|) / 4 := by
          gcongr
          · exact abs_add_le r₁ r₂
          · exact abs_sub i₁ i₂
    _ ≤ ((V : ℝ) * dist x y ^ (α : ℝ) + (V : ℝ) * dist x y ^ (α : ℝ)) / 4 +
        ((V : ℝ) * dist x y ^ (α : ℝ) + (V : ℝ) * dist x y ^ (α : ℝ)) / 4 := by
          gcongr
          · exact hdiff (realIdx p) (realIdx q)
          · exact hdiff (imagIdx p) (imagIdx q)
          · exact hdiff (imagIdx p) (realIdx q)
          · exact hdiff (realIdx p) (imagIdx q)
    _ = (V : ℝ) * dist x y ^ (α : ℝ) := by ring

/-- If `u` is `IsCkHolderOn α U (m + 2)` on an open set `U`, then every entry of
`realifyLeviMatrix u` is `IsCkHolderOn α U m`. -/
theorem isCkHolderOn_realifyLeviMatrix {n m : ℕ} {α : ℝ≥0}
    {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hu : IsCkHolderOn α U (m + 2) u) (p q : Fin n) :
    IsCkHolderOn α U m (fun x ↦ realifyLeviMatrix u x p q) := by
  have hu_cd2 : ContDiffOn ℝ 2 u U :=
    (hu.of_le hU hα hα1 (by omega : 2 ≤ m + 2)).contDiffOn hU
  have hd2_reg (a b : Fin (2 * n)) :
      IsCkHolderOn α U m
        (fun x ↦ fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
    refine ((isCkHolderOn_succ.mp
      ((isCkHolderOn_succ.mp hu).2 (EuclideanSpace.single b 1))).2
        (EuclideanSpace.single a 1)).congr hU fun x hx ↦ ?_
    have h : HasFDerivAt (fun w ↦ fderiv ℝ u w (EuclideanSpace.single b 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          (fderiv ℝ (fderiv ℝ u) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp x
          ((hu_cd2.contDiffAt (hU.mem_nhds hx)).hasFDerivAt_fderiv le_rfl)
    dsimp only
    rw [h.fderiv]
    rfl
  have hre : IsCkHolderOn α U m
      (fun x ↦ ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ)) := by
    have h1 := ((hd2_reg (realIdx p) (realIdx q)).add hU
      (hd2_reg (imagIdx p) (imagIdx q))).smul_const hU ((4 : ℝ)⁻¹)
    exact h1.congr hU fun x _ ↦ by simp [div_eq_inv_mul]
  have him : IsCkHolderOn α U m
      (fun x ↦ ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) -
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ)) := by
    have h1 := ((hd2_reg (imagIdx p) (realIdx q)).sub hU
      (hd2_reg (realIdx p) (imagIdx q))).smul_const hU ((4 : ℝ)⁻¹)
    exact h1.congr hU fun x _ ↦ by simp [div_eq_inv_mul]
  have hcomb' : IsCkHolderOn α U m
      (fun x ↦ Complex.ofRealCLM ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) +
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Complex.I)
          ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (imagIdx p) 1)
              (EuclideanSpace.single (realIdx q) 1) -
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (realIdx p) 1)
              (EuclideanSpace.single (imagIdx q) 1)) / 4)) :=
    (hre.clm_comp hU Complex.ofRealCLM).add hU
      (him.clm_comp hU (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Complex.I))
  refine hcomb'.congr hU fun x hx ↦ ?_
  rw [realifyLeviMatrix_apply (hu_cd2.contDiffAt (hU.mem_nhds hx))]
  simp [Complex.real_smul, mul_comm]

/-- Directional derivative of `realifyLeviMatrix u` commutes with `fderiv` for `C³` `u`. -/
theorem hasDerivAt_realifyLeviMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    {x e : EuclideanSpace ℝ (Fin (2 * n))} (hu : ContDiffAt ℝ 3 u x) (p q : Fin n) :
    HasDerivAt (fun t : ℝ ↦ realifyLeviMatrix u (x + t • e) p q)
      (realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x p q) 0 := by
  have hu2_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
    (hu.eventually (by norm_num)).mono fun y hy ↦ hy.of_le (by norm_num)
  have hu_dir2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y e) x :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hcd2_fd : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have hd2_deriv (a b : Fin (2 * n)) :
      HasDerivAt
        (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x + t • e)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
        (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) 0 := by
    have h3_lhs : HasFDerivAt
        (fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
            (EuclideanSpace.single a (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
      have h3 := hcd2_fd.hasFDerivAt_fderiv le_rfl
      have h2 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
        (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x h3
      have h1 := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x h2
      simpa [Function.comp_def] using h1
    have h3_rhs_aux : ∀ᶠ y in 𝓝 x,
        fderiv ℝ (fun z ↦ fderiv ℝ u z e) y =
          (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) y) := by
      filter_upwards [hu2_ev] with y hy
      have h : HasFDerivAt (fun z ↦ fderiv ℝ u z e)
          ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) y)) y := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp y (hy.hasFDerivAt_fderiv le_rfl)
      exact h.fderiv
    have h3_rhs : HasFDerivAt (fderiv ℝ (fun z ↦ fderiv ℝ u z e))
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
            (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) ℝ)
            (ContinuousLinearMap.apply ℝ ℝ e)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x := by
      have h4 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
        (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) ℝ)
        (ContinuousLinearMap.apply ℝ ℝ e)).hasFDerivAt.comp x (hcd2_fd.hasFDerivAt_fderiv le_rfl)
      exact h4.congr_of_eventuallyEq h3_rhs_aux
    have hsymm_eq :
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x e (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1) =
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      rw [h3_rhs.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.compL_apply]
      have hsymm_12 :
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x e (EuclideanSpace.single a 1)
            (EuclideanSpace.single b 1) =
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single a 1) e
            (EuclideanSpace.single b 1) := by
        have h := hcd2_fd.isSymmSndFDerivAt (by norm_num) e (EuclideanSpace.single a 1)
        exact congrArg
          (fun L : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ ↦ L (EuclideanSpace.single b 1)) h
      have hsymm_23 :
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single a 1) e
            (EuclideanSpace.single b 1) =
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single a 1)
            (EuclideanSpace.single b 1) e := by
        have heq_fn : (fun y ↦ fderiv ℝ (fderiv ℝ u) y e (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single b 1) e := by
          filter_upwards [hu2_ev] with y hy
          exact hy.isSymmSndFDerivAt (by norm_num) e (EuclideanSpace.single b 1)
        have hL : HasFDerivAt
            (fun y ↦ fderiv ℝ (fderiv ℝ u) y e (EuclideanSpace.single b 1))
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) e).comp
                (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
                e).hasFDerivAt.comp x (hcd2_fd.hasFDerivAt_fderiv le_rfl))
        have hR : HasFDerivAt
            (fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single b 1) e)
            ((ContinuousLinearMap.apply ℝ ℝ e).comp
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
                (EuclideanSpace.single b (1 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
                (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x
                (hcd2_fd.hasFDerivAt_fderiv le_rfl))
        have hder_eq := heq_fn.fderiv_eq (𝕜 := ℝ)
        rw [hL.fderiv, hR.fderiv] at hder_eq
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
          congrArg (fun L : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single a 1)) hder_eq
      rw [hsymm_12, hsymm_23]
    have hcomp := hasDerivAt_comp_add_smul (e := e) h3_lhs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hsymm_eq] at hcomp
    exact hcomp
  have hev_t : (fun t : ℝ ↦ realifyLeviMatrix u (x + t • e) p q) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦
        (((fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) +
          fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) +
        Complex.I *
          (((fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (imagIdx p) 1)
              (EuclideanSpace.single (realIdx q) 1) -
            fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (realIdx p) 1)
              (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ) : ℂ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x + t • e) :=
      hcont.tendsto.eventually (by simpa using hu2_ev)
    filter_upwards [hmem] with t ht
    exact realifyLeviMatrix_apply ht p q
  have hRe_der : HasDerivAt
      (fun t : ℝ ↦ ((fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) +
          fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ))
      ((fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) +
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4) 0 :=
    ((hd2_deriv (realIdx p) (realIdx q)).add (hd2_deriv (imagIdx p) (imagIdx q))).div_const 4
  have hIm_der : HasDerivAt
      (fun t : ℝ ↦ ((fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (imagIdx p) 1)
            (EuclideanSpace.single (realIdx q) 1) -
          fderiv ℝ (fderiv ℝ u) (x + t • e) (EuclideanSpace.single (realIdx p) 1)
            (EuclideanSpace.single (imagIdx q) 1)) / 4 : ℝ))
      ((fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x (EuclideanSpace.single (imagIdx p) 1)
          (EuclideanSpace.single (realIdx q) 1) -
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x (EuclideanSpace.single (realIdx p) 1)
          (EuclideanSpace.single (imagIdx q) 1)) / 4) 0 :=
    ((hd2_deriv (imagIdx p) (realIdx q)).sub (hd2_deriv (realIdx p) (imagIdx q))).div_const 4
  have htot := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hRe_der).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hIm_der).const_mul Complex.I)
  rw [realifyLeviMatrix_apply hu_dir2 p q]
  exact htot.congr_of_eventuallyEq hev_t

end RealifiedLevi

end TauCeti.MongeAmpere

end
