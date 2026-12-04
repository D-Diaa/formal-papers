/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SchurAgler.CompletelyPositiveKernel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Cone-Separation Agler Decomposition for Admissible-Kernel Multipliers

Establishes the Hahn--Banach hyperplane-separation and Tychonoff-compactness Agler decomposition
lemma for operator-valued and scalar-valued $\Psi$-admissible kernel multipliers on an abstract
set `Ω : Type*` equipped with a test function family `Ψ : Set (Ω → ℂ)` (Dritschel--McCullough
2007, Ball--Guerra Huamán 2013, Bhattacharyya--Biswas--Chandel 2020):

* If `J : Ω → Ω → (Y →L[ℂ] Y)` satisfies `(J x y)† = J y x` and `schurTensorProd J K` is a
  positive kernel for every `K ∈ K_Ψ(Y)`, then there exists a completely positive kernel
  `Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y))` such that
  `J x y = Γ x y (1 - E x * star (E y))` for all `x, y : Ω`.
* Scalar specialization `exists_scalarCompletelyPositiveKernel_aglerDecomposition`.

## Main declarations

* `PaperLib.SchurAgler.exists_completelyPositiveKernel_aglerDecomposition`
* `PaperLib.SchurAgler.exists_scalarCompletelyPositiveKernel_aglerDecomposition`
-/

public section

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped BoundedContinuousFunction ComplexOrder InnerProduct Matrix.Norms.Elementwise
  MatrixOrder

section ConeSeparation

variable {Ω Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private lemma stein_telescoping_matrix {n : ℕ} {P D : Matrix (Fin n) (Fin n) ℂ}
    (hP_herm : P.IsHermitian) (hstep : (P - Dᴴ * P * D).PosSemidef)
    (hconv : ∀ x : Fin n → ℂ, Tendsto (fun k : ℕ ↦ (D ^ k) *ᵥ x) atTop (𝓝 0)) :
    P.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP_herm.eq fun x ↦ ?_
  have hdiff : ∀ k : ℕ, (star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x)).re ≤
      (star x ⬝ᵥ P *ᵥ x).re := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : 0 ≤ (star ((D ^ k) *ᵥ x) ⬝ᵥ (P - Dᴴ * P * D) *ᵥ ((D ^ k) *ᵥ x)).re := by
        simpa using (RCLike.le_iff_re_im.mp (hstep.dotProduct_mulVec_nonneg ((D ^ k) *ᵥ x))).1
      have hid : star ((D ^ k) *ᵥ x) ⬝ᵥ (P - Dᴴ * P * D) *ᵥ ((D ^ k) *ᵥ x) =
          star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x) -
            star ((D ^ (k + 1)) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ (k + 1)) *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; congr 1
        simp only [pow_succ', Matrix.star_mulVec, Matrix.conjTranspose_mul,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rw [hid, Complex.sub_re] at h0; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x)).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, star_zero, Matrix.mulVec_zero, dotProduct_zero, zero_re] using
      ((by fun_prop : Continuous fun y : Fin n → ℂ ↦
        (star y ⬝ᵥ P *ᵥ y).re).tendsto 0).comp (hconv x)
  exact RCLike.le_iff_re_im.mpr ⟨le_of_tendsto hlim (Eventually.of_forall hdiff),
    by simpa using (hP_herm.im_star_dotProduct_mulVec_self x).symm⟩

private lemma exists_hermitian_trace_pairing {n : ℕ}
    (f : StrongDual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      ∀ Z : selfAdjoint (Matrix (Fin n) (Fin n) ℂ),
        RCLike.re (H * (Z : Matrix (Fin n) (Fin n) ℂ)).trace = f Z := by
  classical
  let bM (a b : Fin n) (c : ℂ) := Matrix.of fun i j ↦ if i = a ∧ j = b then c else 0
  let E_re (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b 1 + bM b a 1, by
      change star (bM a b 1 + bM b a 1) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [add_comm]⟩
  let E_im (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b I + bM b a (-I), by
      change star (bM a b I + bM b a (-I)) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply, RCLike.star_def]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [conj_I, add_comm]⟩
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦
    ((1 / 2 : ℝ) * f (E_re a b) : ℂ) + I * ((1 / 2 : ℝ) * f (E_im a b) : ℂ)
  have hEre_symm (a b : Fin n) : E_re b a = E_re a b := by ext i j; simp [E_re, add_comm]
  have hEim_neg (a b : Fin n) : E_im b a = -E_im a b := by
    ext i j; simp only [E_im, AddSubgroup.coe_neg, Matrix.add_apply, Matrix.neg_apply, bM,
      Matrix.of_apply]
    by_cases h1 : i = b ∧ j = a <;> by_cases h2 : i = a ∧ j = b <;>
      simp [h1, h2, and_comm, eq_comm] <;> split_ifs <;> ring
  refine ⟨H, by ext a b; simp [H, conj_I, hEre_symm a b, hEim_neg a b], fun Z ↦ ?_⟩
  have hZ_herm : (Z : Matrix (Fin n) (Fin n) ℂ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Z.2
  have hre : ∀ a b, (Z.1 b a).re = (Z.1 a b).re := fun a b ↦
    (congrArg Complex.re (hZ_herm.apply b a)).symm
  have him : ∀ a b, (Z.1 b a).im = -(Z.1 a b).im := fun a b ↦
    (congrArg Complex.im (hZ_herm.apply b a)).symm
  have hZ_decomp : Z = ∑ a : Fin n, ∑ b : Fin n,
      (1 / 2 : ℝ) • ((Z.1 a b).re • E_re a b + (Z.1 a b).im • E_im a b) := by
    apply Subtype.ext; ext i j
    have hcoe (s : Finset (Fin n)) (g : Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
        ((∑ x ∈ s, g x : selfAdjoint _) : Matrix (Fin n) (Fin n) ℂ) =
          ∑ x ∈ s, (g x : Matrix (Fin n) (Fin n) ℂ) :=
      map_sum (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype g s
    simp only [hcoe, AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, E_re, E_im, bM, Matrix.of_apply, Complex.real_smul,
      mul_add, ← mul_assoc, Finset.sum_add_distrib, mul_ite, mul_zero, ite_and, one_div,
      ofReal_inv, ofReal_ofNat, mul_one, mul_neg, Finset.sum_ite_irrel, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    apply Complex.ext <;> simp [hre j i, him j i] <;> ring
  conv_rhs => rw [hZ_decomp]
  simp only [map_sum, map_smul, map_add, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [H, RCLike.re_to_complex, hre a b, him a b]; ring

private lemma finite_block_agler_approx {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    {n d : ℕ} {e : Fin n → Ω} (he : Function.Injective e)
    (b : Fin d → Y) (hb : Orthonormal ℂ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (ψ : Fin R → Ψ) (Γ : Fin R → Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ),
      (∀ r : Fin R, (Γ r).PosSemidef) ∧
        ∀ (i j : Fin n) (p q : Fin d),
          ‖⟪b p, J (e i) (e j) (b q)⟫_ℂ -
            ∑ r : Fin R,
              (1 - (ψ r).1 (e i) * star ((ψ r).1 (e j))) * Γ r (i, p) (j, q)‖ < ε := by
  classical
  by_cases hnd : n = 0 ∨ d = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun i j p q ↦ ?_⟩
    rcases hnd with rfl | rfl
    · exact i.elim0
    · exact p.elim0
  push Not at hnd
  have : NeZero n := ⟨hnd.1⟩
  have : NeZero d := ⟨hnd.2⟩
  let N : ℕ := n * d
  let eqv : Fin n × Fin d ≃ Fin N := finProdFinEquiv
  let J_mat : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun u v ↦
      ⟪b (eqv.symm u).2, J (e (eqv.symm u).1) (e (eqv.symm v).1) (b (eqv.symm v).2)⟫_ℂ
  have hJ_herm : J_mat.IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, J_mat, Matrix.of_apply, RCLike.star_def,
      inner_conj_symm, ← hJ_adj (e (eqv.symm u).1) (e (eqv.symm v).1),
      ContinuousLinearMap.adjoint_inner_right]
  let J_sa : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) := ⟨J_mat, hJ_herm.eq⟩
  let rawSet : Set (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    {Z | ∃ (R : ℕ) (ψ : Fin R → Ψ) (Γ : Fin R → Matrix (Fin N) (Fin N) ℂ),
      (∀ r, (Γ r).PosSemidef) ∧
        (Z : Matrix (Fin N) (Fin N) ℂ) =
          ∑ r : Fin R,
            (Matrix.of fun u v ↦
              1 - (ψ r).1 (e (eqv.symm u).1) * star ((ψ r).1 (e (eqv.symm v).1))) ⊙
              Γ r}
  let hSep : (C : ProperCone ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ))) →
      ∀ [ContinuousSMul ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ))]
        [LocallyConvexSpace ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ))]
        {x : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)},
      x ∉ C → ∃ f : StrongDual ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)),
        (∀ y ∈ C, 0 ≤ f y) ∧ f x < 0 :=
    fun C {_ _} _ hx ↦ C.hyperplane_separation_point hx
  let C_raw : PointedCone ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    { carrier := rawSet
      smul_mem' := fun c _ ⟨R, ψ, Γ, hΓ_psd, hZ_eq⟩ ↦
        ⟨R, ψ, fun r ↦ ((c : ℝ) : ℂ) • Γ r, fun r ↦ (hΓ_psd r).smul (by exact_mod_cast c.2), by
          have hsmul : ∀ Z : selfAdjoint (Matrix (Fin N) (Fin N) ℂ),
              ((c • Z : selfAdjoint _) : Matrix (Fin N) (Fin N) ℂ) =
                ((c : ℝ) : ℂ) • (Z : Matrix (Fin N) (Fin N) ℂ) := fun Z ↦ by
            ext u v; change (c : ℝ) • Z.1 u v = ((c : ℝ) : ℂ) * Z.1 u v; rw [real_smul]
          rw [hsmul, hZ_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (Matrix.hadamard_smul _ _ _).symm⟩
      add_mem' := fun {Z₁ Z₂} h₁ h₂ ↦ by
        obtain ⟨R₁, ψ₁, Γ₁, hΓ₁_psd, hZ₁_eq⟩ := h₁
        obtain ⟨R₂, ψ₂, Γ₂, hΓ₂_psd, hZ₂_eq⟩ := h₂
        refine ⟨R₁ + R₂, Fin.append ψ₁ ψ₂, Fin.append Γ₁ Γ₂, fun r ↦ ?_, ?_⟩
        · refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
          · simpa using hΓ₁_psd r₁
          · simpa using hΓ₂_psd r₂
        · rw [AddSubgroup.coe_add, hZ₁_eq, hZ₂_eq, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, by simp⟩ }
  have hContSmul : ContinuousSMul ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    { continuous_smul := Topology.IsInducing.subtypeVal.continuous_iff.mpr
        ((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) :
          Continuous fun p : ℝ × selfAdjoint (Matrix (Fin N) (Fin N) ℂ) ↦
            p.1 • (p.2 : Matrix (Fin N) (Fin N) ℂ)) }
  have hLocConv : LocallyConvexSpace ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    NormedSpace.toLocallyConvexSpace' ℝ
  let C_cl : ProperCone ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    { carrier := closure rawSet
      add_mem' := fun {x y} hx hy ↦
        map_mem_closure₂ continuous_add hx hy fun _ ha _ hb ↦ C_raw.add_mem ha hb
      zero_mem' := subset_closure C_raw.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        have hcont : Continuous fun y : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) ↦ c • y :=
          Topology.IsInducing.subtypeVal.continuous_iff.mpr
            ((continuous_const_smul c).comp continuous_subtype_val)
        refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)
        rintro _ ⟨y, hy, rfl⟩
        exact C_raw.smul_mem c.2 hy
      isClosed' := isClosed_closure }
  have hJ_mem : J_sa ∈ C_cl := by
    by_contra hJ_notMem
    obtain ⟨f, hf_nonneg, hf_neg⟩ := @hSep C_cl hContSmul hLocConv J_sa hJ_notMem
    obtain ⟨H, hH_herm, hf_eq⟩ := exists_hermitian_trace_pairing f
    let P : Matrix (Fin N) (Fin N) ℂ := Hᵀ
    have hP_herm : P.IsHermitian := by ext u v; simp [P, ← hH_herm.apply v u]
    have hstep : ∀ ψ : Ψ,
        let Dψ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun u ↦ ψ.1 (e (eqv.symm u).1)
        (P - Dψ * P * Dψᴴ).PosSemidef := by
      intro ψ Dψ
      have hH2 : (P - Dψ * P * Dψᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_herm.eq,
          Matrix.mul_assoc]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2.eq fun x ↦ ?_
      let Kψ : Matrix (Fin N) (Fin N) ℂ :=
        Matrix.of fun u v ↦ 1 - ψ.1 (e (eqv.symm u).1) * star (ψ.1 (e (eqv.symm v).1))
      let Γx : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun u v ↦ star (x u) * x v
      have hΓx_psd : Γx.PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (by ext u v; simp [Γx, mul_comm]) fun y ↦ ?_
        have hsum : star y ⬝ᵥ Γx *ᵥ y =
            star (∑ u, y u * x u) * (∑ u, y u * x u) := by
          simp only [dotProduct, Matrix.mulVec, Γx, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
            Finset.sum_mul, star_sum, star_mul']
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; exact star_mul_self_nonneg _
      have hZ_herm : (Kψ ⊙ Γx).IsHermitian := by
        ext u v
        simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Kψ, Matrix.of_apply,
          star_mul', star_sub, star_one, star_star, mul_comm]
        have h1 : star (Γx v u) = Γx u v := by simp [Γx, mul_comm]
        rw [h1]
      let Z : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) := ⟨Kψ ⊙ Γx, hZ_herm.eq⟩
      have hZ_mem : Z ∈ C_cl := subset_closure
        ⟨1, fun _ ↦ ψ, fun _ ↦ Γx, fun _ ↦ hΓx_psd, by simp [Z, Kψ]⟩
      have hnonneg := hf_nonneg Z hZ_mem
      rw [← hf_eq] at hnonneg
      change ((H * (Kψ ⊙ Γx)).trace).re ≥ 0 at hnonneg
      have hquad_tr : (H * (Kψ ⊙ Γx)).trace = star x ⬝ᵥ (P - Dψ * P * Dψᴴ) *ᵥ x := by
        have hDPD : ∀ a b, (Dψ * P * Dψᴴ) a b =
            ψ.1 (e (eqv.symm a).1) * P a b * star (ψ.1 (e (eqv.symm b).1)) := fun a b ↦ by
          simp only [Dψ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
            Matrix.mul_diagonal, Pi.star_apply]
        rw [Matrix.trace, Matrix.sub_mulVec, dotProduct_sub]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply, Kψ, Γx,
          Matrix.of_apply, dotProduct, Matrix.mulVec, hDPD, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hPba : H a b = P b a := rfl
        rw [hPba]; ring
      rw [hquad_tr] at hnonneg
      exact RCLike.le_iff_re_im.mpr ⟨hnonneg, (hH2.im_star_dotProduct_mulVec_self x).symm.trans rfl⟩
    obtain ⟨ψ₀, hψ₀⟩ := hΨ.1
    let Dψ₀ : Matrix (Fin N) (Fin N) ℂ :=
      (Matrix.diagonal fun u ↦ ψ₀ (e (eqv.symm u).1))ᴴ
    have hstep0 : (P - Dψ₀ᴴ * P * Dψ₀).PosSemidef := by
      have h0 := hstep ⟨ψ₀, hψ₀⟩
      dsimp only at h0
      rw [Matrix.conjTranspose_conjTranspose]
      exact h0
    have hP_psd : P.PosSemidef :=
      stein_telescoping_matrix (D := Dψ₀) hP_herm hstep0
        fun x ↦ tendsto_pi_nhds.mpr fun u ↦ by
          have hlt : ‖star (ψ₀ (e (eqv.symm u).1))‖ < 1 := by
            rw [norm_star]
            exact (hΨ.norm_apply_le_testRadius hψ₀ _).trans_lt (hΨ.testRadius_lt_one _)
          simpa [Dψ₀, Matrix.diagonal_conjTranspose, Matrix.diagonal_pow,
            Matrix.mulVec_diagonal] using
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (x u)
    rw [← hf_eq J_sa] at hf_neg
    change (H * J_mat).trace.re < 0 at hf_neg
    set gap : ℝ := -(H * J_mat).trace.re
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let δ : ℝ := gap / (2 * (‖J_mat.trace.re‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    let Hδ : Matrix (Fin N) (Fin N) ℂ := P + (δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have hHδ_psd : Hδ.PosSemidef :=
      hP_psd.add (Matrix.PosSemidef.one.smul (by exact_mod_cast hδ_pos.le))
    let K_fin : Ω → Ω → (Y →L[ℂ] Y) := fun a c ↦
      ∑ u : Fin N, ∑ v : Fin N,
        if e (eqv.symm u).1 = a ∧ e (eqv.symm v).1 = c then
          Hδ u v • rankOne ℂ (b (eqv.symm u).2) (b (eqv.symm v).2)
        else 0
    have hK_pos_gen : ∀ (w : Fin N → ℂ),
        IsPosKernel (fun a c ↦ ∑ u : Fin N, ∑ v : Fin N,
          if e (eqv.symm u).1 = a ∧ e (eqv.symm v).1 = c then
            (w u * star (w v) * Hδ u v) •
              rankOne ℂ (b (eqv.symm u).2) (b (eqv.symm v).2)
          else 0) := by
      intro w m z η
      let Q : Matrix (Fin N) (Fin N) ℂ :=
        Matrix.of fun u v ↦ (w u * star (w v)) * Hδ u v
      have hQ_psd : Q.PosSemidef := by
        have hW_psd : (Matrix.of fun u v ↦ w u * star (w v)).PosSemidef := by
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            (by ext u v; simp [mul_comm]) fun y ↦ ?_
          have hsum : star y ⬝ᵥ (Matrix.of fun u v ↦ w u * star (w v)) *ᵥ y =
              star (∑ u, star (w u) * y u) * (∑ u, star (w u) * y u) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
              Finset.sum_mul, star_sum, star_mul', star_star]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum]; exact star_mul_self_nonneg _
        exact hW_psd.hadamard hHδ_psd
      let vec : Fin N → ℂ := fun u ↦
        ∑ i : Fin m, if e (eqv.symm u).1 = z i then ⟪b (eqv.symm u).2, η i⟫_ℂ else 0
      have hquad : (∑ i : Fin m, ∑ j : Fin m,
          ⟪η i, (∑ u : Fin N, ∑ v : Fin N,
            if e (eqv.symm u).1 = z i ∧ e (eqv.symm v).1 = z j then
              (w u * star (w v) * Hδ u v) •
                rankOne ℂ (b (eqv.symm u).2) (b (eqv.symm v).2)
            else 0) (η j)⟫_ℂ) =
          star vec ⬝ᵥ Q *ᵥ vec := by
        simp only [sum_apply, inner_sum, dotProduct, Matrix.mulVec,
          Q, Matrix.of_apply, vec, Pi.star_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext u; arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext u; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : e (eqv.symm u).1 = z i <;> by_cases hj : e (eqv.symm v).1 = z j <;>
          simp [hi, hj, rankOne_apply, inner_smul_right, inner_conj_symm]
        ring
      rw [hquad]
      exact hQ_psd.dotProduct_mulVec_nonneg vec
    have hK_adm : IsAdmissibleKernel Ψ K_fin := by
      refine ⟨by simpa [K_fin] using hK_pos_gen (fun _ ↦ 1), fun ψ hψ ↦ ?_⟩
      let Dψ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun u ↦ ψ (e (eqv.symm u).1)
      have hHδ_step : (Hδ - Dψ * Hδ * Dψᴴ).PosSemidef := by
        have hid : Hδ - Dψ * Hδ * Dψᴴ =
            (P - Dψ * P * Dψᴴ) +
              (δ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - Dψ * Dψᴴ) := by
          simp only [Hδ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, smul_sub]; abel
        rw [hid]
        refine (hstep ⟨ψ, hψ⟩).add (Matrix.PosSemidef.smul ?_ (by exact_mod_cast hδ_pos.le))
        have hdiag_eq : (1 : Matrix (Fin N) (Fin N) ℂ) - Dψ * Dψᴴ =
            Matrix.diagonal fun u ↦ ((1 - ‖ψ (e (eqv.symm u).1)‖ ^ 2 : ℝ) : ℂ) := by
          ext u v
          by_cases huv : u = v <;>
            simp [Dψ, huv, RCLike.star_def, RCLike.mul_conj]
        rw [hdiag_eq]
        refine Matrix.PosSemidef.diagonal fun u ↦ RCLike.le_iff_re_im.mpr ⟨?_, ?_⟩
        · have hlt : ‖ψ (e (eqv.symm u).1)‖ < 1 :=
            (hΨ.norm_apply_le_testRadius hψ _).trans_lt (hΨ.testRadius_lt_one _)
          simp only [Pi.zero_apply, RCLike.re_to_complex, ofReal_re, zero_re]
          nlinarith [norm_nonneg (ψ (e (eqv.symm u).1))]
        · simp only [Pi.zero_apply, RCLike.im_to_complex, ofReal_im, zero_im]
      intro m z η
      let vec : Fin N → ℂ := fun u ↦
        ∑ i : Fin m, if e (eqv.symm u).1 = z i then ⟪b (eqv.symm u).2, η i⟫_ℂ else 0
      have hquad : (∑ i : Fin m, ∑ j : Fin m,
          ⟪η i, ((1 - ψ (z i) * star (ψ (z j))) • K_fin (z i) (z j)) (η j)⟫_ℂ) =
          star vec ⬝ᵥ (Hδ - Dψ * Hδ * Dψᴴ) *ᵥ vec := by
        simp only [K_fin, smul_apply, sum_apply, inner_smul_right, inner_sum,
          dotProduct, Matrix.mulVec, Matrix.sub_apply,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Dψ, vec,
          Pi.star_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext u; arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext u; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : e (eqv.symm u).1 = z i <;> by_cases hj : e (eqv.symm v).1 = z j <;>
          simp [hi, hj, rankOne_apply, inner_smul_right, inner_conj_symm]
        ring
      rw [hquad]
      exact hHδ_step.dotProduct_mulVec_nonneg vec
    have htest := hJ_pos K_fin hK_adm N
      (fun u ↦ e (eqv.symm u).1)
      (fun u ↦ HilbertTensor.tmul ℂ (b (eqv.symm u).2) (b (eqv.symm u).2))
    have htest_eq : (∑ u : Fin N, ∑ v : Fin N,
        ⟪HilbertTensor.tmul ℂ (b (eqv.symm u).2) (b (eqv.symm u).2),
          schurTensorProd J K_fin (e (eqv.symm u).1) (e (eqv.symm v).1)
            (HilbertTensor.tmul ℂ (b (eqv.symm v).2) (b (eqv.symm v).2))⟫_ℂ) =
        (H * J_mat).trace + (δ : ℂ) * J_mat.trace := by
      simp only [schurTensorProd_tmul, HilbertTensor.inner_tmul, K_fin,
        sum_apply, inner_sum]
      have horth : ∀ u v a c : Fin N,
          ⟪b (eqv.symm u).2,
            (if e (eqv.symm a).1 = e (eqv.symm u).1 ∧ e (eqv.symm c).1 = e (eqv.symm v).1 then
              Hδ a c • rankOne ℂ (b (eqv.symm a).2) (b (eqv.symm c).2)
            else 0) (b (eqv.symm v).2)⟫_ℂ =
          if a = u ∧ c = v then Hδ u v else 0 := by
        intro u v a c
        by_cases ha : a = u <;> by_cases hc : c = v
        · subst ha; subst hc
          simp [rankOne_apply, inner_smul_right, hb.1]
        · simp only [ha, hc, and_false, ↓reduceIte]
          split_ifs with hcond
          · have hneq : (eqv.symm c).2 ≠ (eqv.symm v).2 := fun h ↦ hc (eqv.symm.injective
              (Prod.ext (he hcond.2) h))
            simp [rankOne_apply, hb.2 hneq]
          · simp
        · simp only [ha, hc, false_and, ↓reduceIte]
          split_ifs with hcond
          · have hneq : (eqv.symm u).2 ≠ (eqv.symm a).2 := fun h ↦ ha (eqv.symm.injective
              (Prod.ext (he hcond.1) h.symm))
            simp [rankOne_apply, inner_smul_right, hb.2 hneq]
          · simp
        · simp only [ha, hc, and_self, ↓reduceIte]
          split_ifs with hcond
          · have hneq : (eqv.symm u).2 ≠ (eqv.symm a).2 := fun h ↦ ha (eqv.symm.injective
              (Prod.ext (he hcond.1) h.symm))
            simp [rankOne_apply, inner_smul_right, hb.2 hneq]
          · simp
      simp_rw [horth]
      have hcollapse : ∀ u v : Fin N,
          (∑ a : Fin N, ∑ c : Fin N, if a = u ∧ c = v then Hδ u v else 0) = Hδ u v := by
        intro u v
        rw [Finset.sum_eq_single u (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ u) h)]
        rw [Finset.sum_eq_single v (fun c _ hc ↦ by simp [hc])
          (fun h ↦ absurd (Finset.mem_univ v) h)]
        simp
      simp_rw [hcollapse]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Hδ, P, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J_mat,
        Matrix.of_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      have hterm_u : ∀ u x : Fin N,
          ⟪b (eqv.symm u).2, (J (e (eqv.symm u).1) (e (eqv.symm x).1)) (b (eqv.symm x).2)⟫_ℂ *
            (H x u + (δ : ℂ) * if u = x then 1 else 0) =
          H x u * ⟪b (eqv.symm u).2,
            (J (e (eqv.symm u).1) (e (eqv.symm x).1)) (b (eqv.symm x).2)⟫_ℂ +
            (if u = x then (δ : ℂ) * ⟪b (eqv.symm u).2,
              (J (e (eqv.symm u).1) (e (eqv.symm x).1)) (b (eqv.symm x).2)⟫_ℂ else 0) := by
        intro u x
        by_cases hux : u = x <;> simp [hux] <;> ring
      simp_rw [hterm_u, Finset.sum_add_distrib]
      congr 1
      · conv_lhs => rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single u
          (fun x _ hux ↦ by
            split_ifs with h
            · exact absurd h.symm hux
            · rfl)
          (fun h ↦ absurd (Finset.mem_univ u) h)]
        simp only [↓reduceIte]
    rw [htest_eq] at htest
    have hre := (RCLike.le_iff_re_im.mp htest).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, RCLike.re_to_complex, zero_re] at hre
    have hneg_re : (H * J_mat).trace.re = -gap := by dsimp [gap]; ring
    rw [hneg_re] at hre
    have hbound : δ * J_mat.trace.re ≤ gap / 2 := by
      have habs : δ * J_mat.trace.re ≤ δ * ‖J_mat.trace.re‖ :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
      have hlt : δ * ‖J_mat.trace.re‖ ≤ gap / 2 := by
        dsimp [δ]
        have hpos : 0 < |J_mat.trace.re| + 1 := by positivity
        have heq1 : gap / (2 * (|J_mat.trace.re| + 1)) * |J_mat.trace.re| =
            (gap / 2) * (|J_mat.trace.re| / (|J_mat.trace.re| + 1)) := by
          field_simp [hpos.ne']
        rw [heq1]
        calc (gap / 2) * (|J_mat.trace.re| / (|J_mat.trace.re| + 1))
            ≤ (gap / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one hpos]; linarith
          _ = gap / 2 := mul_one _
      linarith
    linarith
  have hJ_mem' : J_sa ∈ closure rawSet := hJ_mem
  have hJ_cl := mem_closure_iff_nhds.mp hJ_mem' {Z | dist Z J_sa < ε}
    (Metric.ball_mem_nhds J_sa hε)
  obtain ⟨Z, hZ_dist, hZ_mem⟩ := hJ_cl
  obtain ⟨R, ψ, Γ_N, hΓ_psd, hZ_eq⟩ := hZ_mem
  refine ⟨R, ψ, fun r ↦ Matrix.of fun p q ↦ Γ_N r (eqv p) (eqv q), fun r ↦ ?_, fun i j p q ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext a b
      have h1 := (hΓ_psd r).isHermitian.apply (eqv a) (eqv b)
      simpa using h1
    · have hsum : star c ⬝ᵥ (Matrix.of fun a b ↦ Γ_N r (eqv a) (eqv b)) *ᵥ c =
          star (fun u ↦ c (eqv.symm u)) ⬝ᵥ (Γ_N r) *ᵥ (fun u ↦ c (eqv.symm u)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
        rw [← Equiv.sum_comp eqv]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Equiv.sum_comp eqv]
        simp
      rw [hsum]
      exact (hΓ_psd r).dotProduct_mulVec_nonneg _
  · have hdist_uv : ‖J_mat (eqv (i, p)) (eqv (j, q)) - Z.1 (eqv (i, p)) (eqv (j, q))‖ < ε := by
      have h1 : ‖J_mat (eqv (i, p)) (eqv (j, q)) - Z.1 (eqv (i, p)) (eqv (j, q))‖ ≤
          ‖J_mat - Z.1‖ :=
        (norm_le_pi_norm (J_mat - Z.1) (eqv (i, p))).trans'
          (norm_le_pi_norm ((J_mat - Z.1) (eqv (i, p))) (eqv (j, q)))
      exact h1.trans_lt (by rw [norm_sub_rev]; simpa [dist_eq_norm, J_sa] using hZ_dist)
    have hZ_entry : Z.1 (eqv (i, p)) (eqv (j, q)) =
        ∑ r : Fin R,
          (1 - (ψ r).1 (e i) * star ((ψ r).1 (e j))) * Γ_N r (eqv (i, p)) (eqv (j, q)) := by
      rw [hZ_eq]
      simp [Matrix.sum_apply, Matrix.hadamard_apply]
    have hJ_entry : J_mat (eqv (i, p)) (eqv (j, q)) = ⟪b p, J (e i) (e j) (b q)⟫_ℂ := by
      simp [J_mat]
    rwa [hJ_entry, hZ_entry] at hdist_uv

private lemma opNorm_le_of_selfAdjoint_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_sa : T.adjoint = T)
    {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ u : E,
      0 ≤ (⟪u, T u⟫_ℂ).re ∧ (⟪u, T u⟫_ℂ).re ≤ C * ‖u‖ ^ 2 ∧ (⟪u, T u⟫_ℂ).im = 0) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  by_cases hTu : T u = 0
  · simp [hTu, mul_nonneg hC (norm_nonneg u)]
  · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    have hcs : ‖⟪T u, T u⟫_ℂ‖ ^ 2 ≤ (⟪T u, T (T u)⟫_ℂ).re * (⟪u, T u⟫_ℂ).re := by
      have hquad_t : ∀ t : ℝ,
          0 ≤ t ^ 2 * (⟪T u, T (T u)⟫_ℂ).re + 2 * t * ‖T u‖ ^ 2 + (⟪u, T u⟫_ℂ).re := by
        intro t
        have h0 := (hquad ((t : ℂ) • T u + u)).1
        have hexp : ⟪(t : ℂ) • T u + u, T ((t : ℂ) • T u + u)⟫_ℂ =
            ((t ^ 2 : ℝ) : ℂ) * ⟪T u, T (T u)⟫_ℂ +
              ((2 * t : ℝ) : ℂ) * ⟪T u, T u⟫_ℂ + ⟪u, T u⟫_ℂ := by
          have hsymm : ⟪u, T (T u)⟫_ℂ = ⟪T u, T u⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hT_sa]
          simp only [map_add, map_smul, inner_add_left, inner_add_right,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsymm]
          push_cast; ring
        rw [hexp, inner_self_eq_norm_sq_to_K] at h0
        have hnr : ((RCLike.ofReal ‖T u‖ : ℂ) ^ 2).re = ‖T u‖ ^ 2 := by simp [sq]
        simp only [Complex.add_re, Complex.re_ofReal_mul, hnr] at h0
        linarith
      by_cases ha : (⟪T u, T (T u)⟫_ℂ).re = 0
      · have h1 := hquad_t (-((⟪u, T u⟫_ℂ).re + 1) / (2 * ‖T u‖ ^ 2))
        rw [ha, mul_zero, zero_add] at h1
        have h2 : 2 * (-((⟪u, T u⟫_ℂ).re + 1) / (2 * ‖T u‖ ^ 2)) * ‖T u‖ ^ 2 +
            (⟪u, T u⟫_ℂ).re = -1 := by
          field_simp [hTu_pos.ne']; ring
        linarith
      · have ha_pos : 0 < (⟪T u, T (T u)⟫_ℂ).re :=
          lt_of_le_of_ne (hquad (T u)).1 (Ne.symm ha)
        have h1 := hquad_t (-(‖T u‖ ^ 2) / (⟪T u, T (T u)⟫_ℂ).re)
        have hmul := mul_nonneg ha_pos.le h1
        have hid : (⟪T u, T (T u)⟫_ℂ).re *
            ((-(‖T u‖ ^ 2) / (⟪T u, T (T u)⟫_ℂ).re) ^ 2 * (⟪T u, T (T u)⟫_ℂ).re +
              2 * (-(‖T u‖ ^ 2) / (⟪T u, T (T u)⟫_ℂ).re) * ‖T u‖ ^ 2 + (⟪u, T u⟫_ℂ).re) =
            (⟪T u, T (T u)⟫_ℂ).re * (⟪u, T u⟫_ℂ).re - (‖T u‖ ^ 2) ^ 2 := by
          field_simp [ha_pos.ne']; ring
        have hnorm_sq : ‖⟪T u, T u⟫_ℂ‖ = ‖T u‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real]
        rw [hnorm_sq]
        linarith
    have hnorm_sq : ‖⟪T u, T u⟫_ℂ‖ = ‖T u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real]
    rw [hnorm_sq] at hcs
    have h1 := (hquad (T u)).2.1
    have h2 := (hquad u).2.1
    have hprod : (‖T u‖ ^ 2) ^ 2 ≤ (C * ‖T u‖ ^ 2) * (C * ‖u‖ ^ 2) :=
      hcs.trans (mul_le_mul h1 h2 (hquad u).1 (mul_nonneg hC (sq_nonneg _)))
    have hsq_le : ‖T u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
      have hpos : 0 < ‖T u‖ ^ 2 := sq_pos_of_pos hTu_pos
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq_le

private noncomputable def approxSubmodule (S : Finset Y) : Submodule ℂ Y :=
  Submodule.span ℂ (S : Set Y)

private noncomputable instance instFiniteDimensionalApproxSubmodule (S : Finset Y) :
    FiniteDimensional ℂ (approxSubmodule S) :=
  FiniteDimensional.span_of_finite ℂ S.finite_toSet

private noncomputable def approxDim (S : Finset Y) : ℕ :=
  Module.finrank ℂ (approxSubmodule S)

private noncomputable def approxBasis (S : Finset Y) : Fin (approxDim S) → Y :=
  fun p ↦ (stdOrthonormalBasis ℂ (approxSubmodule S) p : Y)

omit [CompleteSpace Y] in
private lemma approxBasis_orthonormal (S : Finset Y) :
    Orthonormal ℂ (approxBasis (Y := Y) S) :=
  ⟨fun p ↦ by simpa [approxBasis] using (stdOrthonormalBasis ℂ (approxSubmodule S)).orthonormal.1 p,
   fun p q h ↦ by
     simpa [approxBasis] using (stdOrthonormalBasis ℂ (approxSubmodule S)).orthonormal.2 h⟩

omit [CompleteSpace Y] in
private lemma approxBasis_sum_repr (S : Finset Y) {u : Y} (hu : u ∈ S) :
    ∑ p : Fin (approxDim S), ⟪approxBasis (Y := Y) S p, u⟫_ℂ • approxBasis S p = u := by
  let b := stdOrthonormalBasis ℂ (approxSubmodule S)
  let uW : approxSubmodule S := ⟨u, Submodule.subset_span hu⟩
  have h1 := congrArg Subtype.val (b.sum_repr uW)
  rw [Submodule.coe_sum] at h1
  have hrep : ∀ p, b.repr uW p = ⟪approxBasis S p, u⟫_ℂ := fun p ↦ by
    simp [approxBasis, b, uW, OrthonormalBasis.repr_apply_apply]
  simp_rw [hrep] at h1
  exact h1

attribute [local irreducible] approxDim

private theorem approxData {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) :
    ∃ (R : ℕ) (ψ : Fin R → Ψ)
      (Γ : Fin R → Matrix (Fin α.1.card × Fin (approxDim (Y := Y) α.2.1))
        (Fin α.1.card × Fin (approxDim (Y := Y) α.2.1)) ℂ),
      (∀ r : Fin R, (Γ r).PosSemidef) ∧
        ∀ (i j : Fin α.1.card) (p q : Fin (approxDim (Y := Y) α.2.1)),
          ‖⟪approxBasis α.2.1 p,
              J (α.1.equivFin.symm i).1 (α.1.equivFin.symm j).1 (approxBasis α.2.1 q)⟫_ℂ -
            ∑ r : Fin R,
              (1 - (ψ r).1 (α.1.equivFin.symm i).1 * star ((ψ r).1 (α.1.equivFin.symm j).1)) *
                Γ r (i, p) (j, q)‖ <
            1 / (((α.2.2 : ℝ) + 1) * ((approxDim (Y := Y) α.2.1 : ℝ) + 1) ^ 2) :=
  finite_block_agler_approx hΨ hJ_adj hJ_pos
    (Subtype.val_injective.comp α.1.equivFin.symm.injective)
    (approxBasis α.2.1) (approxBasis_orthonormal α.2.1) (by positivity)

private noncomputable def approxKernelOfMem {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) {x y : Ω} (hx : x ∈ α.1) (hy : y ∈ α.1) :
    (Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y) := by
  classical
  let d := approxDim (Y := Y) α.2.1
  let b : Fin d → Y := approxBasis α.2.1
  let ex := approxData hΨ hJ_adj hJ_pos α
  let R := Classical.choose ex
  let ψ := Classical.choose (Classical.choose_spec ex)
  let Γ_mat := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  let i := α.1.equivFin ⟨x, hx⟩
  let j := α.1.equivFin ⟨y, hy⟩
  exact LinearMap.mkContinuous
    { toFun := fun g ↦
        ∑ r : Fin R, g (ψ r) •
          ∑ p : Fin d, ∑ q : Fin d,
            Γ_mat r (i, p) (j, q) • rankOne ℂ (b p) (b q)
      map_add' := fun g₁ g₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
    (∑ r : Fin R,
      ‖∑ p : Fin d, ∑ q : Fin d,
        Γ_mat r (i, p) (j, q) • rankOne ℂ (b p) (b q)‖)
    fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm g (ψ r)) (norm_nonneg _)

private noncomputable def approxKernelOf {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) (x y : Ω) : (Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y) := by
  classical
  exact if hx : x ∈ α.1 then
    if hy : y ∈ α.1 then approxKernelOfMem hΨ hJ_adj hJ_pos α hx hy else 0
  else 0

private lemma approxKernelOf_apply_mem {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) {x y : Ω} (hx : x ∈ α.1) (hy : y ∈ α.1)
    (g : Ψ →ᵇ ℂ) (u v : Y) :
    ⟪v, approxKernelOf hΨ hJ_adj hJ_pos α x y g u⟫_ℂ =
      ∑ r : Fin (Classical.choose (approxData hΨ hJ_adj hJ_pos α)),
        g (Classical.choose (Classical.choose_spec (approxData hΨ hJ_adj hJ_pos α)) r) *
          ∑ p : Fin (approxDim (Y := Y) α.2.1), ∑ q : Fin (approxDim (Y := Y) α.2.1),
            star ⟪approxBasis α.2.1 p, v⟫_ℂ * ⟪approxBasis α.2.1 q, u⟫_ℂ *
              Classical.choose (Classical.choose_spec (Classical.choose_spec
                (approxData hΨ hJ_adj hJ_pos α))) r
                (α.1.equivFin ⟨x, hx⟩, p) (α.1.equivFin ⟨y, hy⟩, q) := by
  classical
  simp only [approxKernelOf, approxKernelOfMem, hx, hy, ↓reduceDIte,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [rankOne_apply, inner_smul_right]
  have hconj : ⟪v, approxBasis α.2.1 p⟫_ℂ = star ⟪approxBasis α.2.1 p, v⟫_ℂ :=
    (inner_conj_symm (𝕜 := ℂ) v (approxBasis α.2.1 p)).symm
  rw [hconj]; ring

private lemma sum_move4 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum6_swap {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] [Fintype ι₅] [Fintype ι₆]
    (f : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ι₆ → ℂ) :
    (∑ u, ∑ v, ∑ p, ∑ q, ∑ i, ∑ j, f u v p q i j) =
      ∑ i, ∑ p, ∑ j, ∑ q, ∑ u, ∑ v, f u v p q i j := by
  calc (∑ u, ∑ v, ∑ p, ∑ q, ∑ i, ∑ j, f u v p q i j)
      = ∑ u, ∑ p, ∑ q, ∑ i, ∑ j, ∑ v, f u v p q i j := Finset.sum_congr rfl fun _ _ ↦ sum_move4 _
    _ = ∑ p, ∑ q, ∑ i, ∑ j, ∑ u, ∑ v, f u v p q i j := sum_move4 _
    _ = ∑ p, ∑ i, ∑ j, ∑ q, ∑ u, ∑ v, f u v p q i j := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ p, ∑ j, ∑ q, ∑ u, ∑ v, f u v p q i j := Finset.sum_comm

private lemma sum_quad_factor {n k d : ℕ} (A : Fin n → Fin k → Fin d → ℂ)
    (M : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ p : Fin d, ∑ q : Fin d,
      ∑ i : Fin k, ∑ j : Fin k, star (A u i p) * (M (i, p) (j, q) * A v j q)) =
      star (fun idx : Fin k × Fin d ↦ ∑ u : Fin n, A u idx.1 idx.2) ⬝ᵥ
        M *ᵥ (fun idx : Fin k × Fin d ↦ ∑ v : Fin n, A v idx.1 idx.2) := by
  rw [sum6_swap (fun u v p q i j ↦ star (A u i p) * (M (i, p) (j, q) * A v j q))]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma approxKernelOf_isCP {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) :
    IsCompletelyPositiveKernel (approxKernelOf hΨ hJ_adj hJ_pos α) := by
  classical
  let ex := approxData hΨ hJ_adj hJ_pos α
  have hΓ_psd := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))).1
  set R := Classical.choose ex
  set ψ := Classical.choose (Classical.choose_spec ex)
  set Γ_mat := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  intro n z a η
  have hterm : ∀ u v : Fin n,
      ⟪η u, approxKernelOf hΨ hJ_adj hJ_pos α (z u) (z v) (star (a u) * a v) (η v)⟫_ℂ =
      ∑ r : Fin R,
        if hu : z u ∈ α.1 then
          if hv : z v ∈ α.1 then
            ∑ p : Fin (approxDim (Y := Y) α.2.1), ∑ q : Fin (approxDim (Y := Y) α.2.1),
              (star ((a u) (ψ r) * ⟪approxBasis α.2.1 p, η u⟫_ℂ) *
                ((a v) (ψ r) * ⟪approxBasis α.2.1 q, η v⟫_ℂ)) *
                Γ_mat r (α.1.equivFin ⟨z u, hu⟩, p) (α.1.equivFin ⟨z v, hv⟩, q)
          else 0
        else 0 := by
    intro u v
    by_cases hu : z u ∈ α.1 <;> by_cases hv : z v ∈ α.1
    · rw [approxKernelOf_apply_mem hΨ hJ_adj hJ_pos α hu hv]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hu, hv, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change ((star (a u) * a v) (ψ r)) *
          (star ⟪approxBasis α.2.1 p, η u⟫_ℂ * ⟪approxBasis α.2.1 q, η v⟫_ℂ *
            Γ_mat r (α.1.equivFin ⟨z u, hu⟩, p) (α.1.equivFin ⟨z v, hv⟩, q)) =
        star (a u (ψ r) * ⟪approxBasis α.2.1 p, η u⟫_ℂ) *
          (a v (ψ r) * ⟪approxBasis α.2.1 q, η v⟫_ℂ) *
          Γ_mat r (α.1.equivFin ⟨z u, hu⟩, p) (α.1.equivFin ⟨z v, hv⟩, q)
      have hmul : (star (a u) * a v) (ψ r) = star (a u (ψ r)) * a v (ψ r) := rfl
      rw [hmul, star_mul']; ring
    · simp only [approxKernelOf, hu, hv, ↓reduceDIte, zero_apply, inner_zero_right,
        Finset.sum_const_zero]
    · simp only [approxKernelOf, hu, ↓reduceDIte, zero_apply, inner_zero_right,
        Finset.sum_const_zero]
    · simp only [approxKernelOf, hu, ↓reduceDIte, zero_apply, inner_zero_right,
        Finset.sum_const_zero]
  simp_rw [hterm]
  clear hterm
  suffices hgen : ∀ (R' d' k' : ℕ) (b' : Fin d' → Y) (e' : α.1 → Fin k')
      (ψ' : Fin R' → ↑Ψ)
      (Γ' : Fin R' → Matrix (Fin k' × Fin d') (Fin k' × Fin d') ℂ),
      (∀ r : Fin R', (Γ' r).PosSemidef) →
      (0 : ℂ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ r : Fin R',
        if hu : z u ∈ α.1 then if hv : z v ∈ α.1 then
          ∑ p : Fin d', ∑ q : Fin d',
            (star ((a u) (ψ' r) * ⟪b' p, η u⟫_ℂ) *
              ((a v) (ψ' r) * ⟪b' q, η v⟫_ℂ)) *
              Γ' r (e' ⟨z u, hu⟩, p) (e' ⟨z v, hv⟩, q)
        else 0 else 0 from
    hgen R (approxDim (Y := Y) α.2.1) α.1.card (approxBasis (Y := Y) α.2.1)
      (fun x ↦ α.1.equivFin x) ψ Γ_mat hΓ_psd
  clear hΓ_psd Γ_mat ψ R ex
  intro R d k b e ψ Γ_mat hΓ_psd
  let gterm : Fin n → Fin n → Fin R → ℂ := fun u v r ↦
    if hu : z u ∈ α.1 then if hv : z v ∈ α.1 then
      ∑ p : Fin d, ∑ q : Fin d,
        star (a u (ψ r) * ⟪b p, η u⟫_ℂ) *
          (a v (ψ r) * ⟪b q, η v⟫_ℂ) *
          Γ_mat r (e ⟨z u, hu⟩, p) (e ⟨z v, hv⟩, q)
    else 0 else 0
  have hswap : (∑ u : Fin n, ∑ v : Fin n, ∑ r : Fin R, gterm u v r) =
      ∑ r : Fin R, ∑ u : Fin n, ∑ v : Fin n, gterm u v r :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  change (0 : ℂ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ r : Fin R, gterm u v r
  rw [hswap]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  let A : Fin n → Fin k → Fin d → ℂ := fun u i p ↦
    if hu : z u ∈ α.1 then if e ⟨z u, hu⟩ = i then (a u) (ψ r) * ⟪b p, η u⟫_ℂ else 0 else 0
  have hterm_eq : ∀ u v : Fin n, gterm u v r =
      ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin k, ∑ j : Fin k,
        star (A u i p) * (Γ_mat r (i, p) (j, q) * A v j q) := fun u v ↦ by
    by_cases hu : z u ∈ α.1 <;> by_cases hv : z v ∈ α.1
    · simp only [gterm, A, hu, hv, ↓reduceDIte]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single (e ⟨z u, hu⟩) (fun i _ hi ↦ by simp [hi.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (e ⟨z v, hv⟩) (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp; ring
    · simp [gterm, A, hu, hv]
    · simp [gterm, A, hu, hv]
    · simp [gterm, A, hu, hv]
  simp_rw [hterm_eq]
  rw [sum_quad_factor A (Γ_mat r)]
  exact (hΓ_psd r).dotProduct_mulVec_nonneg _

private lemma approxKernelOf_diag_le {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) (z : Ω) :
    ‖approxKernelOf hΨ hJ_adj hJ_pos α z z 1‖ ≤
      (‖J z z‖ + 1) / (1 - (testRadius Ψ z) ^ 2) := by
  classical
  have hcp := approxKernelOf_isCP hΨ hJ_adj hJ_pos α
  have hcx_pos : 0 < 1 - (testRadius Ψ z) ^ 2 := by
    have hlt := hΨ.testRadius_lt_one z
    have hnn := testRadius_nonneg Ψ z
    nlinarith
  refine opNorm_le_of_selfAdjoint_inner_le (by simpa using hcp.adjoint_apply z z 1)
    (by positivity) fun u ↦ ?_
  have hpos_z := hcp 1 (fun _ ↦ z) (fun _ ↦ 1) (fun _ ↦ u)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_one,
    mul_one] at hpos_z
  refine ⟨(RCLike.le_iff_re_im.mp hpos_z).1, ?_, (RCLike.le_iff_re_im.mp hpos_z).2.symm⟩
  by_cases hz : z ∈ α.1
  · set F := α.1
    set S := α.2.1
    set k := α.2.2
    let e : Fin F.card → Ω := fun i ↦ (F.equivFin.symm i).1
    let d := approxDim (Y := Y) S
    let b : Fin d → Y := approxBasis S
    have hb := approxBasis_orthonormal (Y := Y) S
    let ε : ℝ := 1 / (((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2)
    have hε : 0 < ε := by positivity
    let ex := approxData hΨ hJ_adj hJ_pos α
    have hΓ_psd := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))).1
    have hΓ_err := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))).2
    set R := Classical.choose ex
    set ψ := Classical.choose (Classical.choose_spec ex)
    set Γ_mat := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
    let i := F.equivFin ⟨z, hz⟩
    let w : Fin d → ℂ := fun p ↦ ⟪b p, u⟫_ℂ
    let v : Y := ∑ p : Fin d, w p • b p
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ p : Fin d, ‖w p‖ ^ 2 := by
      have h1 : ⟪v, v⟫_ℂ = ∑ p : Fin d, ((‖w p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [hb.2 hqp, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ p) h)]
        have h1p : ⟪b p, b p⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hb.1 p]; simp
        rw [h1p, mul_one, mul_comm, RCLike.conj_mul]
        exact (Complex.ofReal_pow ‖w p‖ 2).symm
      have hre := congrArg Complex.re h1
      have hnr : ((RCLike.ofReal ‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by simp [sq]
      simp only [inner_self_eq_norm_sq_to_K, hnr, Complex.ofReal_re, Complex.re_sum] at hre
      exact hre
    have hv_le_u : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hv_norm_sq]; simpa [w] using hb.sum_inner_products_le u
    let Q : Fin R → ℂ := fun r ↦
      ∑ p : Fin d, ∑ q : Fin d, star (w p) * w q * Γ_mat r (i, p) (i, q)
    have hQ_nonneg : ∀ r : Fin R, (0 : ℂ) ≤ Q r := fun r ↦ by
      let c_r : Fin F.card × Fin d → ℂ := fun idx ↦ if idx.1 = i then w idx.2 else 0
      have hq : Q r = star c_r ⬝ᵥ (Γ_mat r) *ᵥ c_r := by
        simp only [Q, dotProduct, Matrix.mulVec, c_r, Pi.star_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hq]; exact (hΓ_psd r).dotProduct_mulVec_nonneg c_r
    have hinner_1 : ⟪u, approxKernelOf hΨ hJ_adj hJ_pos α z z 1 u⟫_ℂ = ∑ r : Fin R, Q r := by
      rw [approxKernelOf_apply_mem hΨ hJ_adj hJ_pos α hz hz]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ((1 : Ψ →ᵇ ℂ) (ψ r)) * _ = Q r
      rw [show (1 : Ψ →ᵇ ℂ) (ψ r) = 1 from rfl, one_mul]
    rw [hinner_1]
    set cx : ℝ := 1 - (testRadius Ψ z) ^ 2
    have hterm_le : cx * (∑ r : Fin R, Q r).re ≤
        (∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r).re := by
      simp only [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hQr_re : 0 ≤ (Q r).re := (RCLike.le_iff_re_im.mp (hQ_nonneg r)).1
      have hQr_im : (Q r).im = 0 := (RCLike.le_iff_re_im.mp (hQ_nonneg r)).2.symm
      have hpsi_re : cx ≤ (1 - (ψ r).1 z * star ((ψ r).1 z)).re := by
        have hle := hΨ.norm_apply_le_testRadius (ψ r).2 z
        have hnn := norm_nonneg ((ψ r).1 z)
        have hcm : (ψ r).1 z * star ((ψ r).1 z) = ((‖(ψ r).1 z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [Complex.sub_re, Complex.one_re, hcm, Complex.ofReal_re]
        dsimp [cx]
        nlinarith
      simp only [Complex.mul_re, hQr_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hpsi_re hQr_re
    have herr_sum : ‖⟪v, J z z v⟫_ℂ -
        ∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r‖ ≤ ‖u‖ ^ 2 := by
      have hvJ : ⟪v, J z z v⟫_ℂ =
          ∑ p : Fin d, ∑ q : Fin d, star (w p) * w q * ⟪b p, J (e i) (e i) (b q)⟫_ℂ := by
        have hei : e i = z := by simp [e, i]
        simp only [v, sum_inner, inner_sum, map_sum, map_smul, inner_smul_left,
          inner_smul_right, hei]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Complex.star_def]; ring
      have hQ_swap : (∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r) =
          ∑ p : Fin d, ∑ q : Fin d, star (w p) * w q *
            ∑ r : Fin R, (1 - (ψ r).1 (e i) * star ((ψ r).1 (e i))) * Γ_mat r (i, p) (i, q) := by
        have hei : e i = z := by simp [e, i]
        simp only [Q, hei, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hvJ, hQ_swap, ← Finset.sum_sub_distrib]
      calc ‖∑ p : Fin d, (∑ q : Fin d, star (w p) * w q * ⟪b p, J (e i) (e i) (b q)⟫_ℂ -
            ∑ q : Fin d, star (w p) * w q *
              ∑ r : Fin R, (1 - (ψ r).1 (e i) * star ((ψ r).1 (e i))) *
                Γ_mat r (i, p) (i, q))‖
          ≤ ∑ p : Fin d, ∑ q : Fin d, ‖w p‖ * ‖w q‖ * ε := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
            rw [← mul_sub, norm_mul, norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hΓ_err i i p q).le (by positivity)
        _ = ε * (∑ p : Fin d, ‖w p‖) ^ 2 := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        _ ≤ ε * ((d : ℝ) * ∑ p : Fin d, ‖w p‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p ↦ ‖w p‖)
        _ = (ε * (d : ℝ)) * (∑ p : Fin d, ‖w p‖ ^ 2) := by ring
        _ ≤ 1 * (∑ p : Fin d, ‖w p‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            dsimp [ε]
            rw [div_mul_eq_mul_div, div_le_one (by positivity)]
            have _hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have _hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
        _ ≤ ‖u‖ ^ 2 := by rw [one_mul, ← hv_norm_sq]; exact hv_le_u
    have hvJ_le : (⟪v, J z z v⟫_ℂ).re ≤ ‖J z z‖ * ‖u‖ ^ 2 := by
      calc (⟪v, J z z v⟫_ℂ).re ≤ ‖⟪v, J z z v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖J z z v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖J z z‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((J z z).le_opNorm _) (norm_nonneg _)
        _ = ‖J z z‖ * ‖v‖ ^ 2 := by ring
        _ ≤ ‖J z z‖ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hv_le_u (norm_nonneg _)
    have hdiff_re : (∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r).re -
        (⟪v, J z z v⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
      have h1 : ((∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r) - ⟪v, J z z v⟫_ℂ).re ≤
          ‖(∑ r : Fin R, (1 - (ψ r).1 z * star ((ψ r).1 z)) * Q r) - ⟪v, J z z v⟫_ℂ‖ :=
        Complex.re_le_norm _
      rw [norm_sub_rev] at h1
      simp only [Complex.sub_re] at h1
      linarith
    have _hmain : cx * (∑ r : Fin R, Q r).re ≤ (‖J z z‖ + 1) * ‖u‖ ^ 2 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hcx_pos]
    linarith
  · simp only [approxKernelOf, hz, ↓reduceDIte, zero_apply, inner_zero_right, Complex.zero_re]
    positivity

private lemma approxKernelOf_pair_close {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K))
    (α : Finset Ω × Finset Y × ℕ) {x y : Ω} (hx : x ∈ α.1) (hy : y ∈ α.1)
    {u v : Y} (hu : u ∈ α.2.1) (hv : v ∈ α.2.1) {δ : ℝ} (hδ : 0 < δ)
    (hk : 2 * (‖u‖ + 1) * (‖v‖ + 1) / δ ≤ (α.2.2 : ℝ)) :
    ‖⟪v, approxKernelOf hΨ hJ_adj hJ_pos α x y (1 - evalElt hΨ x * star (evalElt hΨ y)) u⟫_ℂ -
      ⟪v, J x y u⟫_ℂ‖ ≤ δ / 2 := by
  classical
  set F := α.1
  set S := α.2.1
  set k := α.2.2
  let e : Fin F.card → Ω := fun i ↦ (F.equivFin.symm i).1
  let d := approxDim (Y := Y) S
  let b : Fin d → Y := approxBasis S
  have hb := approxBasis_orthonormal (Y := Y) S
  let ε : ℝ := 1 / (((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2)
  have hε : 0 < ε := by positivity
  let ex := approxData hΨ hJ_adj hJ_pos α
  have hΓ_err := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))).2
  set R := Classical.choose ex
  set ψ := Classical.choose (Classical.choose_spec ex)
  set Γ_mat := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  let i := F.equivFin ⟨x, hx⟩
  let j := F.equivFin ⟨y, hy⟩
  have hei : e i = x := by simp [e, i]
  have hej : e j = y := by simp [e, j]
  have hinner_app : ⟪v, approxKernelOf hΨ hJ_adj hJ_pos α x y
      (1 - evalElt hΨ x * star (evalElt hΨ y)) u⟫_ℂ =
      ∑ p : Fin d, ∑ q : Fin d, star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ *
        ∑ r : Fin R, (1 - (ψ r).1 (e i) * star ((ψ r).1 (e j))) * Γ_mat r (i, p) (j, q) := by
    rw [approxKernelOf_apply_mem hΨ hJ_adj hJ_pos α hx hy]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    change ((1 - evalElt hΨ x * star (evalElt hΨ y)) (ψ r)) *
        (star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ * Γ_mat r (i, p) (j, q)) = _
    have hg : (1 - evalElt hΨ x * star (evalElt hΨ y)) (ψ r) =
        1 - (ψ r).1 (e i) * star ((ψ r).1 (e j)) := by
      simp [evalElt_apply, hei, hej]
    rw [hg]; ring
  have hinner_J : ⟪v, J x y u⟫_ℂ =
      ∑ p : Fin d, ∑ q : Fin d,
        star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ * ⟪b p, J (e i) (e j) (b q)⟫_ℂ := by
    calc ⟪v, J x y u⟫_ℂ
        = ⟪∑ p : Fin d, ⟪b p, v⟫_ℂ • b p,
            J x y (∑ q : Fin d, ⟪b q, u⟫_ℂ • b q)⟫_ℂ := by
          rw [approxBasis_sum_repr S hv, approxBasis_sum_repr S hu]
      _ = ∑ p : Fin d, ∑ q : Fin d,
            star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ * ⟪b p, J (e i) (e j) (b q)⟫_ℂ := by
          simp only [b, d, hei, hej, sum_inner, inner_sum, map_sum, map_smul, inner_smul_left,
            inner_smul_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Complex.star_def]; ring
  rw [hinner_app, hinner_J, ← Finset.sum_sub_distrib]
  calc ‖∑ p : Fin d, (∑ q : Fin d, star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ *
          ∑ r : Fin R, (1 - (ψ r).1 (e i) * star ((ψ r).1 (e j))) * Γ_mat r (i, p) (j, q) -
        ∑ q : Fin d, star ⟪b p, v⟫_ℂ * ⟪b q, u⟫_ℂ * ⟪b p, J (e i) (e j) (b q)⟫_ℂ)‖
      ≤ ∑ p : Fin d, ∑ q : Fin d, ‖⟪b p, v⟫_ℂ‖ * ‖⟪b q, u⟫_ℂ‖ * ε := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [← mul_sub, norm_mul, norm_mul, norm_star, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hΓ_err i j p q).le (by positivity)
    _ = ε * (∑ p : Fin d, ‖⟪b p, v⟫_ℂ‖) * (∑ q : Fin d, ‖⟪b q, u⟫_ℂ‖) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ ≤ ε * ((d : ℝ) * (‖v‖ + 1)) * ((d : ℝ) * (‖u‖ + 1)) := by
        have hbound_vec : ∀ w : Y, ∑ p : Fin d, ‖⟪b p, w⟫_ℂ‖ ≤ (d : ℝ) * (‖w‖ + 1) := fun w ↦ by
          calc ∑ p : Fin d, ‖⟪b p, w⟫_ℂ‖
              ≤ ∑ _ : Fin d, (‖w‖ + 1) := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                calc ‖⟪b p, w⟫_ℂ‖ ≤ ‖b p‖ * ‖w‖ := norm_inner_le_norm _ _
                  _ = 1 * ‖w‖ := by rw [hb.1 p]
                  _ ≤ ‖w‖ + 1 := by linarith
            _ = (d : ℝ) * (‖w‖ + 1) := by simp [mul_add]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hbound_vec v) hε.le)
          (hbound_vec u)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)
    _ ≤ δ / 2 := by
        dsimp [ε]
        have hd_pos : 0 < (d : ℝ) + 1 := by positivity
        have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
        have hd_div : (d : ℝ) ^ 2 / ((d : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have _hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have hstep1 : 1 / (((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2) * ((d : ℝ) * (‖v‖ + 1)) *
            ((d : ℝ) * (‖u‖ + 1)) ≤
            (1 / ((k : ℝ) + 1)) * ((‖u‖ + 1) * (‖v‖ + 1)) := by
          calc 1 / (((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2) * ((d : ℝ) * (‖v‖ + 1)) *
                ((d : ℝ) * (‖u‖ + 1))
              = ((1 / ((k : ℝ) + 1)) * ((‖u‖ + 1) * (‖v‖ + 1))) *
                  ((d : ℝ) ^ 2 / ((d : ℝ) + 1) ^ 2) := by field_simp [hk1_pos.ne', hd_pos.ne']
            _ ≤ ((1 / ((k : ℝ) + 1)) * ((‖u‖ + 1) * (‖v‖ + 1))) * 1 :=
                mul_le_mul_of_nonneg_left hd_div (by positivity)
            _ = (1 / ((k : ℝ) + 1)) * ((‖u‖ + 1) * (‖v‖ + 1)) := mul_one _
        have hstep2 : (1 / ((k : ℝ) + 1)) * ((‖u‖ + 1) * (‖v‖ + 1)) ≤ δ / 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ hk1_pos]
          have hmul := (div_le_iff₀ hδ).mp hk; linarith
        exact hstep1.trans hstep2

/-- **Lemma (`\label{lem:sa-exist-complete-pos}`(i))**: if `J : Ω → Ω → (Y →L[ℂ] Y)` satisfies
`(J x y)† = J y x` and `schurTensorProd J K` is a positive kernel for every `K ∈ K_Ψ(Y)`, then
`J x y = Γ x y (1 - E x * star (E y))` for some completely positive kernel
`Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y))`. -/
theorem exists_completelyPositiveKernel_aglerDecomposition {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ)
    {J : Ω → Ω → (Y →L[ℂ] Y)} (hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x)
    (hJ_pos : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K)) :
    ∃ Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y)),
      IsCompletelyPositiveKernel Γ ∧
        ∀ x y : Ω, J x y = Γ x y (1 - evalElt hΨ x * star (evalElt hΨ y)) := by
  classical
  let diagBound : Ω → ℝ := fun x ↦ (‖J x x‖ + 1) / (1 - (testRadius Ψ x) ^ 2)
  have _hdiagBound_pos : ∀ x : Ω, 0 < diagBound x := fun x ↦ by
    have hlt := hΨ.testRadius_lt_one x
    have hnn := testRadius_nonneg Ψ x
    have hden : 0 < 1 - (testRadius Ψ x) ^ 2 := by nlinarith
    dsimp [diagBound]; positivity
  let M : Ω → Ω → ℝ := fun x y ↦ Real.sqrt (diagBound x) * Real.sqrt (diagBound y)
  have hM_nonneg : ∀ x y : Ω, 0 ≤ M x y := fun x y ↦ by dsimp [M]; positivity
  let ι : Type _ := Finset Ω × Finset Y × ℕ
  let approxKernel := approxKernelOf hΨ hJ_adj hJ_pos
  have happrox_cp := approxKernelOf_isCP hΨ hJ_adj hJ_pos
  have happrox_norm : ∀ (α : ι) (x y : Ω) (g : Ψ →ᵇ ℂ),
      ‖approxKernel α x y g‖ ≤ M x y * ‖g‖ := fun α x y g ↦
    ((happrox_cp α).norm_apply_le x y g).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.sqrt_le_sqrt (approxKernelOf_diag_le hΨ hJ_adj hJ_pos α x))
          (Real.sqrt_le_sqrt (approxKernelOf_diag_le hΨ hJ_adj hJ_pos α y))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg g))
  let P := ∀ (p : Ω × Ω × (Ψ →ᵇ ℂ) × Y × Y),
    Metric.closedBall (0 : ℂ) (M p.1 p.2.1 * ‖p.2.2.1‖ * ‖p.2.2.2.1‖ * ‖p.2.2.2.2‖)
  have : CompactSpace P := Pi.compactSpace
  have : Nonempty ι := ⟨(∅, ∅, 0)⟩
  let Φ : ι → P := fun α p ↦
    ⟨⟪p.2.2.2.2, approxKernel α p.1 p.2.1 p.2.2.1 p.2.2.2.1⟫_ℂ, by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪p.2.2.2.2, approxKernel α p.1 p.2.1 p.2.2.1 p.2.2.2.1⟫_ℂ‖
          ≤ ‖p.2.2.2.2‖ * ‖approxKernel α p.1 p.2.1 p.2.2.1 p.2.2.2.1‖ := norm_inner_le_norm _ _
        _ ≤ ‖p.2.2.2.2‖ * (‖approxKernel α p.1 p.2.1 p.2.2.1‖ * ‖p.2.2.2.1‖) :=
            mul_le_mul_of_nonneg_left ((approxKernel α p.1 p.2.1 p.2.2.1).le_opNorm _)
              (norm_nonneg _)
        _ ≤ ‖p.2.2.2.2‖ * ((M p.1 p.2.1 * ‖p.2.2.1‖) * ‖p.2.2.2.1‖) := by
            gcongr; exact happrox_norm α p.1 p.2.1 p.2.2.1
        _ = M p.1 p.2.1 * ‖p.2.2.1‖ * ‖p.2.2.2.1‖ * ‖p.2.2.2.2‖ := by ring⟩
  obtain ⟨Φ₀, _, hΦ₀_cl⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map Φ atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  rw [clusterPt_iff_nonempty] at hΦ₀_cl
  let val : Ω → Ω → (Ψ →ᵇ ℂ) → Y → Y → ℂ := fun x y g u v ↦ (Φ₀ (x, y, g, u, v)).1
  have hcluster_fin : ∀ (S_p : Finset (Ω × Ω × (Ψ →ᵇ ℂ) × Y × Y))
      (α₀ : ι) {δ : ℝ} (_hδ : 0 < δ),
      ∃ α : ι, α₀ ≤ α ∧ ∀ p ∈ S_p,
        ‖⟪p.2.2.2.2, approxKernel α p.1 p.2.1 p.2.2.1 p.2.2.2.1⟫_ℂ -
          val p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2‖ < δ := by
    intro S_p α₀ δ _hδ
    let U : Set P := {q | ∀ p ∈ S_p, dist (q p) (Φ₀ p) < δ}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ p ∈ S_p, {q : P | dist (q p) (Φ₀ p) < δ} := by ext q; simp [U]
      rw [heq]
      refine isOpen_biInter_finset fun p _ ↦ ?_
      have hcont : Continuous fun q : P ↦ dist (q p) (Φ₀ p) := by fun_prop
      exact isOpen_lt hcont continuous_const
    have hΦ₀_U : Φ₀ ∈ U := fun p _ ↦ by simp [_hδ]
    have hne := hΦ₀_cl (hU_open.mem_nhds hΦ₀_U) (Filter.image_mem_map (Filter.mem_atTop α₀))
    obtain ⟨_, h1, α, hα_ge, rfl⟩ := hne
    exact ⟨α, hα_ge, fun p hp ↦ by simpa [val, Φ, Subtype.dist_eq, Complex.dist_eq] using h1 p hp⟩
  have hval_bound : ∀ x y g u v, ‖val x y g u v‖ ≤ M x y * ‖g‖ * ‖u‖ * ‖v‖ := fun x y g u v ↦ by
    simpa [val, dist_eq_norm] using Metric.mem_closedBall.mp (Φ₀ (x, y, g, u, v)).2
  have hlim_add : ∀ (p₁₂ p₁ p₂ : Ω × Ω × (Ψ →ᵇ ℂ) × Y × Y),
      (∀ α : ι,
        ⟪p₁₂.2.2.2.2, approxKernel α p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1⟫_ℂ =
          ⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ +
          ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ) →
      val p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1 p₁₂.2.2.2.2 =
        val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 +
        val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2 := by
    intro p₁₂ p₁ p₂ hlin
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    obtain ⟨α, _, hα⟩ :=
      hcluster_fin {p₁₂, p₁, p₂} (∅, ∅, 0) (div_pos hδ (by norm_num : (0 : ℝ) < 3))
    have h1 := hα p₁₂ (by simp)
    have h2 := hα p₁ (by simp)
    have h3 := hα p₂ (by simp)
    rw [hlin α, norm_sub_rev] at h1
    rw [dist_eq_norm]
    have hdiff : val p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1 p₁₂.2.2.2.2 -
          (val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 +
            val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2) =
        (val p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1 p₁₂.2.2.2.2 -
          (⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ +
            ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ)) +
          (⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ -
            val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2) +
          (⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ -
            val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2) := by ring
    calc ‖val p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1 p₁₂.2.2.2.2 -
            (val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 +
              val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2)‖
        ≤ ‖val p₁₂.1 p₁₂.2.1 p₁₂.2.2.1 p₁₂.2.2.2.1 p₁₂.2.2.2.2 -
              (⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ +
                ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ)‖ +
            ‖⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ -
              val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2‖ +
            ‖⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ -
              val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2‖ := by
          rw [hdiff]; refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ δ / 3 + δ / 3 + δ / 3 := by linarith
      _ = δ := by ring
  have hlim_smul : ∀ (c : ℂ) (p₁ p₂ : Ω × Ω × (Ψ →ᵇ ℂ) × Y × Y),
      (∀ α : ι,
        ⟪p₁.2.2.2.2, approxKernel α p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1⟫_ℂ =
          c * ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ) →
      val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 =
        c * val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2 := by
    intro c p₁ p₂ hlin
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    let C : ℝ := ‖c‖ + 1
    obtain ⟨α, _, hα⟩ :=
      hcluster_fin {p₁, p₂} (∅, ∅, 0) (div_pos hδ (show (0 : ℝ) < C + 1 by positivity))
    have h1 := hα p₁ (by simp); have h2 := hα p₂ (by simp)
    rw [hlin α, norm_sub_rev] at h1; rw [dist_eq_norm]
    have hdiff : val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 -
          c * val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2 =
        (val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 -
          c * ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ) +
          c * (⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ -
            val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2) := by ring
    calc ‖val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 -
            c * val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2‖
        ≤ ‖val p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2 -
              c * ⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ‖ +
            ‖c‖ * ‖⟪p₂.2.2.2.2, approxKernel α p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1⟫_ℂ -
              val p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2‖ := by
          rw [hdiff, ← norm_mul]; exact norm_add_le _ _
      _ ≤ δ / (C + 1) + ‖c‖ * (δ / (C + 1)) := by gcongr
      _ ≤ δ := by
          have : δ / (C + 1) + ‖c‖ * (δ / (C + 1)) = δ * ((‖c‖ + 1) / (‖c‖ + 2)) := by
            dsimp [C]; ring
          rw [this]
          exact mul_le_of_le_one_right hδ.le (by rw [div_le_one (by positivity)]; linarith)
  have hval_v_add : ∀ x y g u v₁ v₂, val x y g u (v₁ + v₂) = val x y g u v₁ + val x y g u v₂ :=
    fun x y g u v₁ v₂ ↦ hlim_add (x, y, g, u, v₁ + v₂) (x, y, g, u, v₁) (x, y, g, u, v₂)
      fun α ↦ inner_add_left _ _ _
  have hval_v_smul : ∀ x y g u (c : ℂ) v, val x y g u (c • v) = star c * val x y g u v :=
    fun x y g u c v ↦ hlim_smul (star c) (x, y, g, u, c • v) (x, y, g, u, v)
      fun α ↦ inner_smul_left _ _ _
  let vecOf : Ω → Ω → (Ψ →ᵇ ℂ) → Y → Y := fun x y g u ↦
    (InnerProductSpace.toDual ℂ Y).symm
      (LinearMap.mkContinuous
        { toFun := fun v ↦ star (val x y g u v)
          map_add' := fun v₁ v₂ ↦ by rw [hval_v_add, star_add]
          map_smul' := fun c v ↦ by
            rw [hval_v_smul, star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
        (M x y * ‖g‖ * ‖u‖)
        fun v ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          exact hval_bound x y g u v)
  have hvecOf_inner : ∀ x y g u v, ⟪v, vecOf x y g u⟫_ℂ = val x y g u v := fun x y g u v ↦ by
    rw [← inner_conj_symm]
    simp [vecOf]
  have hvecOf_norm : ∀ x y g u, ‖vecOf x y g u‖ ≤ M x y * ‖g‖ * ‖u‖ := fun x y g u ↦ by
    dsimp [vecOf]
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _
      (mul_nonneg (mul_nonneg (hM_nonneg x y) (norm_nonneg g)) (norm_nonneg u)) _
  have hval_u_add : ∀ x y g u₁ u₂ v,
      val x y g (u₁ + u₂) v = val x y g u₁ v + val x y g u₂ v := fun x y g u₁ u₂ v ↦
    hlim_add (x, y, g, u₁ + u₂, v) (x, y, g, u₁, v) (x, y, g, u₂, v)
      fun α ↦ by rw [map_add, inner_add_right]
  have hval_u_smul : ∀ x y g (c : ℂ) u v,
      val x y g (c • u) v = c * val x y g u v := fun x y g c u v ↦
    hlim_smul c (x, y, g, c • u, v) (x, y, g, u, v) fun α ↦ by rw [map_smul, inner_smul_right]
  have hval_g_add : ∀ x y g₁ g₂ u v,
      val x y (g₁ + g₂) u v = val x y g₁ u v + val x y g₂ u v := fun x y g₁ g₂ u v ↦
    hlim_add (x, y, g₁ + g₂, u, v) (x, y, g₁, u, v) (x, y, g₂, u, v)
      fun α ↦ by rw [map_add, add_apply, inner_add_right]
  have hval_g_smul : ∀ x y (c : ℂ) g u v,
      val x y (c • g) u v = c * val x y g u v := fun x y c g u v ↦
    hlim_smul c (x, y, c • g, u, v) (x, y, g, u, v)
      fun α ↦ by rw [map_smul, smul_apply, inner_smul_right]
  let opOf : Ω → Ω → (Ψ →ᵇ ℂ) → (Y →L[ℂ] Y) := fun x y g ↦
    LinearMap.mkContinuous
      { toFun := vecOf x y g
        map_add' := fun u₁ u₂ ↦ ext_inner_left ℂ fun v ↦ by
          simp only [inner_add_right, hvecOf_inner, hval_u_add]
        map_smul' := fun c u ↦ ext_inner_left ℂ fun v ↦ by
          simp only [hvecOf_inner, hval_u_smul, inner_smul_right, RingHom.id_apply] }
      (M x y * ‖g‖)
      (fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact hvecOf_norm x y g u)
  let Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y)) := fun x y ↦
    LinearMap.mkContinuous
      { toFun := opOf x y
        map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ by
          simp only [opOf, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            add_apply, inner_add_right, hvecOf_inner, hval_g_add]
        map_smul' := fun c g ↦ ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ by
          simp only [opOf, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            smul_apply, inner_smul_right, hvecOf_inner, hval_g_smul, RingHom.id_apply] }
      (M x y)
      fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hM_nonneg x y) (norm_nonneg g))
          fun u ↦ by
            simp only [opOf, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
            exact (hvecOf_norm x y g u).trans_eq (by ring)
  have hΓ_inner : ∀ x y g u v, ⟪v, Γ x y g u⟫_ℂ = val x y g u v := fun x y g u v ↦ by
    simp only [Γ, opOf, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      hvecOf_inner]
  refine ⟨Γ, ?_, fun x y ↦ ?_⟩
  · intro n z a η
    have hclosed : IsClosed {w : ℂ | (0 : ℂ) ≤ w} := by
      have hset : {w : ℂ | (0 : ℂ) ≤ w} = {w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | w.im = 0} := by
        ext w; simp [Complex.le_def, eq_comm]
      rw [hset]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    set q := ∑ i : Fin n, ∑ j : Fin n,
      ⟪η i, Γ (z i) (z j) (star (a i) * a j) (η j)⟫_ℂ
    suffices hcl : q ∈ closure {w : ℂ | (0 : ℂ) ≤ w} by rwa [hclosed.closure_eq] at hcl
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let S_p : Finset (Ω × Ω × (Ψ →ᵇ ℂ) × Y × Y) :=
      (Finset.univ.product Finset.univ).image fun ij : Fin n × Fin n ↦
        (z ij.1, z ij.2, star (a ij.1) * a ij.2, η ij.2, η ij.1)
    let m : ℝ := (n : ℝ) ^ 2 + 1
    obtain ⟨α, _, hα⟩ := hcluster_fin S_p (∅, ∅, 0) (δ := δ / m) (div_pos hδ (by positivity))
    refine ⟨∑ i : Fin n, ∑ j : Fin n, ⟪η i, approxKernel α (z i) (z j) (star (a i) * a j) (η j)⟫_ℂ,
      (happrox_cp α) n z a η, ?_⟩
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, (∑ j : Fin n, ⟪η i, approxKernel α (z i) (z j) (star (a i) * a j) (η j)⟫_ℂ -
          ∑ j : Fin n, ⟪η i, Γ (z i) (z j) (star (a i) * a j) (η j)⟫_ℂ)‖
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (δ / m) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [hΓ_inner]
          exact (hα (z i, z j, star (a i) * a j, η j, η i)
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)).le
      _ = δ * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) := by simp [m]; ring
      _ < δ * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hδ
      _ = δ := mul_one _
  · refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
    rw [hΓ_inner]
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    let g := 1 - evalElt hΨ x * star (evalElt hΨ y)
    let k₀ : ℕ := Nat.ceil (2 * (‖u‖ + 1) * (‖v‖ + 1) / δ) + 1
    obtain ⟨α, hα_ge, hα_cl⟩ := hcluster_fin {(x, y, g, u, v)} ({x, y}, {u, v}, k₀)
      (div_pos hδ (by norm_num : (0 : ℝ) < 2))
    have hcl := hα_cl (x, y, g, u, v) (by simp)
    have happrox_J := approxKernelOf_pair_close hΨ hJ_adj hJ_pos α
      (hα_ge.1 (Finset.mem_insert_self x {y}))
      (hα_ge.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      (hα_ge.2.1 (Finset.mem_insert_self u {v}))
      (hα_ge.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) hδ
      ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hα_ge.2.2))
    rw [dist_eq_norm, norm_sub_rev]
    have hcl' : ‖val x y g u v - ⟪v, approxKernel α x y g u⟫_ℂ‖ ≤ δ / 2 := by
      simpa only [norm_sub_rev] using hcl.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (⟪v, approxKernel α x y g u⟫_ℂ) _).trans
      (by linarith)

private lemma mul_one_adjoint_eq (c : ℂ) :
    (ContinuousLinearMap.mul ℂ ℂ c).adjoint = ContinuousLinearMap.mul ℂ ℂ (star c) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; simp [ContinuousLinearMap.mul_apply']; ring

/-- **Lemma (`\label{lem:sa-exist-complete-pos}`(ii))**: scalar specialization of
`exists_completelyPositiveKernel_aglerDecomposition`. -/
theorem exists_scalarCompletelyPositiveKernel_aglerDecomposition {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ)
    {j : Ω → Ω → ℂ} (hj_symm : ∀ x y : Ω, star (j x y) = j y x)
    (hj_pos : ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ j x y * k x y)) :
    ∃ Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ),
      IsScalarCompletelyPositiveKernel Γ ∧
        ∀ x y : Ω, j x y = Γ x y (1 - evalElt hΨ x * star (evalElt hΨ y)) := by
  let J : Ω → Ω → (ℂ →L[ℂ] ℂ) := fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (j x y)
  have hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x := fun x y ↦ by
    simp only [J, mul_one_adjoint_eq, hj_symm x y]
  have hJ_pos : ∀ (K : Ω → Ω → (ℂ →L[ℂ] ℂ)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd J K) := by
    intro K hK
    let k : Ω → Ω → ℂ := fun x y ↦ K x y 1
    have hK_eval : ∀ (x y : Ω) (w : ℂ), K x y w = w * k x y := fun x y w ↦ by
      dsimp [k]; rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hjk := hj_pos k ⟨fun n z c ↦ by convert hK.1 n z c using 3; simp [hK_eval]; ring,
      fun ψ hψ n z c ↦ by convert hK.2 ψ hψ n z c using 3; simp [smul_apply, hK_eval]; ring⟩
    intro n z η
    have heq : (∑ i : Fin n, ∑ m : Fin n, ⟪η i, schurTensorProd J K (z i) (z m) (η m)⟫_ℂ) =
        ∑ i : Fin n, ∑ m : Fin n, star (HilbertTensor.lidIsometry ℂ ℂ (η i)) *
          HilbertTensor.lidIsometry ℂ ℂ (η m) * (j (z i) (z m) * k (z i) (z m)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      have hηi : η i = HilbertTensor.tmul ℂ 1 (HilbertTensor.lidIsometry ℂ ℂ (η i)) := by
        rw [← HilbertTensor.lidIsometry_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      have hηm : η m = HilbertTensor.tmul ℂ 1 (HilbertTensor.lidIsometry ℂ ℂ (η m)) := by
        rw [← HilbertTensor.lidIsometry_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      conv_lhs => rw [hηi, hηm]
      rw [schurTensorProd_tmul, HilbertTensor.inner_tmul]
      simp only [J, ContinuousLinearMap.mul_apply', hK_eval, RCLike.inner_apply',
        RCLike.star_def, map_one, mul_one, one_mul]; ring
    rw [heq]; exact hjk n z (fun i ↦ HilbertTensor.lidIsometry ℂ ℂ (η i))
  obtain ⟨Γ₀, hΓ₀_cp, hΓ₀_eq⟩ := exists_completelyPositiveKernel_aglerDecomposition hΨ hJ_adj hJ_pos
  let Γ : Ω → Ω → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ) :=
    fun x y ↦ (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp (Γ₀ x y)
  refine ⟨Γ, ?_, fun x y ↦ by
    simpa [Γ, J, ContinuousLinearMap.mul_apply'] using
      congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hΓ₀_eq x y)⟩
  rw [isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul]
  have heq : (fun x y ↦ (ContinuousLinearMap.mul ℂ ℂ).comp (Γ x y)) = Γ₀ := by
    funext x y; ext a; simp [Γ, mul_comm]
  rwa [heq]

end ConeSeparation
end PaperLib.SchurAgler
