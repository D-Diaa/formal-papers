/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import PaperLib.Analysis.OperatorSpace.OperatorSystemTensor
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Quasicentral
import PaperLib.Analysis.InvariantSubspace.Universal
import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Dual Operator-System Realization on $\mathcal{B}(\ell^2)$ and Tensor-to-Lifting Bridge

Proved under standard Lean axioms:

1. **Concrete realization of finite-dimensional dual operator systems on $\mathcal{B}(\ell^2)$**
   (`PaperLib.Submodule.exists_dualSystem_embedding_ell2`): for every finite-dimensional operator
   system `S ≤ A` (`[Nontrivial A]`), there exist a faithful state `ω` on `S` and an injective
   unital complete order embedding
   `ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)` with `ι ω = 1`,
   `star (ι f) = ι (dualStarLin S hS f)`, and
   `PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι`.
2. **Level-1 algebraic maximal tensor sum representation**
   (`PaperLib.Submodule.exists_matrix_sum_of_mem_opSysTensorAlgMaxCone_one`): every element of
   `OpSysTensorAlgMaxCone S B 1` has `(0, 0)`-entry `∑ a, ∑ b, P a b ⊗ₜ Q a b` with
   `P ∈ M_N(S)_+` and `Q ∈ M_N(B)_+`.
3. **Approximate CP lifting from min–max tensor equality on $\mathcal{B}(\ell^2)$**
   (`PaperLib.Submodule.exists_approx_cp_lift_of_isMinMaxTensorEq_ell2`): given a
   finite-dimensional operator system `S ≤ A` satisfying
   $S \otimes_{\min} \mathcal{B}(\ell^2) = S \otimes_{\max} \mathcal{B}(\ell^2)$ and a dual
   system embedding `(ω, ι)`, every UCP map `φ : S → B ⧸ I` admits for every `ε > 0` a CP lift
   `ψε : S → B` with quotient `π (ψε s) = φ s + (2 * ε) • (ω s • 1)`.

## Main definitions

- `PaperLib.Submodule.dualStarLin`, `PaperLib.Submodule.dualEvalMat`

## Main results

- `PaperLib.Submodule.exists_dualSystem_embedding_ell2`
- `PaperLib.Submodule.exists_matrix_sum_of_mem_opSysTensorAlgMaxCone_one`
- `PaperLib.Submodule.exists_approx_cp_lift_of_isMinMaxTensorEq_ell2`

## References

- M.-D. Choi and E. G. Effros, *Injectivity and operator spaces*, J. Funct. Anal. **24** (1977),
  156–209.
- A. S. Kavruk, V. I. Paulsen, I. G. Todorov, and M. Tomforde, *Quotients, exactness, and
  nuclearity in the operator system category*, Adv. Math. **235** (2013), 321–360.
-/

public section

noncomputable section

open Submodule
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix TensorProduct Topology

namespace PaperLib.Submodule

/-! ### Section 1: Dual Involution and Matrix Evaluation API -/

section DualOps

variable {A : Type*} [CStarAlgebra A]

/-- The Choi–Effros dual involution `f^* s = star (f (star s))` on `S →ₗ[ℂ] ℂ` for an operator
system `S ≤ A`. -/
@[expose] def dualStarLin (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
  (f : S →ₗ[ℂ] ℂ) :
    S →ₗ[ℂ] ℂ where
  toFun s := star (f ⟨star (s : A), hS.star_mem s.2⟩)
  map_add' x y := by
    have h : (⟨star ((x + y : S) : A), hS.star_mem (x + y).2⟩ : S) =
        ⟨star (x : A), hS.star_mem x.2⟩ + ⟨star (y : A), hS.star_mem y.2⟩ := by ext; simp
    rw [h, map_add, star_add]
  map_smul' c x := by
    have h : (⟨star ((c • x : S) : A), hS.star_mem (c • x).2⟩ : S) =
        star c • ⟨star (x : A), hS.star_mem x.2⟩ := by ext; simp
    rw [h, map_smul, star_smul, star_star]; rfl

/-- Unfolding equation for the Choi–Effros dual involution `Submodule.dualStarLin`. -/
theorem dualStarLin_def (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (f : S →ₗ[ℂ] ℂ) :
    ⇑(dualStarLin S hS f) = fun s : S ↦ star (f ⟨star (s : A), hS.star_mem s.2⟩) := rfl

/-- Pointwise evaluation of `Submodule.dualStarLin`. -/
@[simp, grind =] theorem dualStarLin_apply (S : Submodule ℂ A)
  (hS : PaperLib.Submodule.IsOperatorSystem S)
    (f : S →ₗ[ℂ] ℂ) (s : S) :
    dualStarLin S hS f s = star (f ⟨star (s : A), hS.star_mem s.2⟩) := rfl

/-- Canonical matrix evaluation `s ↦ [Φ i j s]` viewing `Φ : CStarMatrix (Fin k) (Fin k)
(S →ₗ[ℂ] ℂ)` as a linear map `S →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ`. -/
@[expose] def dualEvalMat {S : Submodule ℂ A} {k : ℕ}
    (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)) :
    S →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ where
  toFun s := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ Φ i j s)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Unfolding equation for `Submodule.dualEvalMat`. -/
theorem dualEvalMat_def {S : Submodule ℂ A} {k : ℕ}
    (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)) :
    ⇑(dualEvalMat Φ) = fun s ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ Φ i j s) := rfl

/-- Entrywise evaluation of `Submodule.dualEvalMat`. -/
@[simp, grind =] theorem dualEvalMat_apply {S : Submodule ℂ A} {k : ℕ}
    (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)) (s : S) (i j : Fin k) :
    dualEvalMat Φ s i j = Φ i j s := rfl

end DualOps

/-! ### Section 2: Shared Matrix-Order, Spectral, and Faithful-State Helpers -/

private abbrev CSM (n R : Type*) := CStarMatrix n n R

section Helpers

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma sum_swap12 {ι₁ ι₂ ι₃ M : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [AddCommMonoid M] (f : ι₁ → ι₂ → ι₃ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap22 {ι₁ ι₂ ι₃ ι₄ M : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [AddCommMonoid M] (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_congr rfl fun _ _ ↦ sum_swap12 _, sum_swap12]

private lemma cstar_exists_star_mul_self_of_nonneg {x : B} (hx : 0 ≤ x) :
    ∃ r : B, x = star r * r := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

private lemma cstar_le_smul_one_of_sa_norm_le {x : B} (hx : IsSelfAdjoint x) {r : ℝ}
    (hr : ‖x‖ ≤ r) : 0 ≤ (r : ℂ) • (1 : B) - x := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact le_of_eq (Subsingleton.elim _ _)
  rw [show (r : ℂ) • (1 : B) - x = cfc (fun t : ℝ ↦ r - t) x by
    rw [show (fun t : ℝ ↦ r - t) = fun t ↦ r - id t from rfl,
      cfc_sub (f := fun _ : ℝ ↦ r) (g := id) (a := x)
        continuous_const.continuousOn continuous_id.continuousOn,
      cfc_const r x, cfc_id ℝ x hx, IsScalarTower.algebraMap_apply ℝ ℂ B,
      Algebra.algebraMap_eq_smul_one (R := ℂ), Complex.coe_algebraMap]]
  refine cfc_nonneg fun t ht ↦ sub_nonneg.mpr ?_
  have hn := spectrum.norm_le_norm_of_mem ht; rw [Real.norm_eq_abs] at hn
  exact ((le_abs_self t).trans hn).trans hr

private lemma cstar_add_norm_one_nonneg {x : B} (hx : IsSelfAdjoint x) :
    0 ≤ (‖x‖ : ℂ) • (1 : B) + x := by
  simpa [sub_neg_eq_add] using cstar_le_smul_one_of_sa_norm_le hx.neg (by rw [norm_neg])

omit [PartialOrder B] [StarOrderedRing B] in
private lemma cfc_mul_id_mul {x : B} (hx : IsSelfAdjoint x) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f x * x * cfc f x = cfc (fun t : ℝ ↦ f t * t * f t) x := by
  rw [show cfc f x * x = cfc (fun t : ℝ ↦ f t * t) x by
      conv_lhs => arg 2; rw [← cfc_id' ℝ x hx]
      exact (cfc_mul f id x hf.continuousOn continuous_id.continuousOn).symm,
    ← cfc_mul (fun t : ℝ ↦ f t * t) f x (hf.mul continuous_id).continuousOn hf.continuousOn]

private lemma exists_invSqrt_of_ge_eps_one {C : B} {ε : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C - (ε : ℂ) • (1 : B)) :
    ∃ (R S : B), IsSelfAdjoint R ∧ IsSelfAdjoint S ∧ R * S = 1 ∧ S * R = 1 ∧ R * C * R = 1 := by
  have hC_sa : IsSelfAdjoint C := by
    simpa [sub_add_cancel] using (IsSelfAdjoint.of_nonneg hC).add (show IsSelfAdjoint
      ((ε : ℂ) • (1 : B)) by rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal])
  have hspec : ∀ t ∈ spectrum ℝ C, ε ≤ t := fun t ht ↦ by
    have hmem : t - ε ∈ spectrum ℝ (C - (ε : ℂ) • (1 : B)) := by
      rw [spectrum.mem_iff] at ht ⊢
      rwa [show algebraMap ℝ B (t - ε) - (C - (ε : ℂ) • (1 : B)) = algebraMap ℝ B t - C by
        simp only [map_sub, IsScalarTower.algebraMap_apply ℝ ℂ B, Complex.coe_algebraMap,
          Algebra.algebraMap_eq_smul_one (R := ℂ), sub_smul]; abel]
    linarith [spectrum_nonneg_of_nonneg hC hmem]
  let f : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max ε t); let g : ℝ → ℝ := fun t ↦ Real.sqrt (max ε t)
  have hsp (t : ℝ) : 0 < Real.sqrt (max ε t) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hε (le_max_left ε t))
  have hf : Continuous f := continuous_const.div
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) fun t ↦ (hsp t).ne'
  have hg : Continuous g := Real.continuous_sqrt.comp (continuous_const.max continuous_id)
  refine ⟨cfc f C, cfc g C, cfc_predicate f C, cfc_predicate g C,
    by rw [← cfc_mul f g C hf.continuousOn hg.continuousOn, ← cfc_const_one ℝ C]
       exact cfc_congr fun t _ ↦ one_div_mul_cancel (hsp t).ne',
    by rw [← cfc_mul g f C hg.continuousOn hf.continuousOn, ← cfc_const_one ℝ C]
       exact cfc_congr fun t _ ↦ mul_one_div_cancel (hsp t).ne', ?_⟩
  rw [cfc_mul_id_mul hC_sa hf, ← cfc_const_one ℝ C]
  refine cfc_congr fun t ht ↦ ?_
  have hge := hspec t ht; have ht_pos : 0 < t := lt_of_lt_of_le hε hge
  dsimp only [f]; rw [max_eq_right hge]
  field_simp [(Real.sqrt_pos.mpr ht_pos).ne']; linarith [Real.mul_self_sqrt ht_pos.le]

private lemma cstarMatrix_scalarCongr_nonneg {k : ℕ} {R : CSM (Fin k) ℂ} (hR : IsSelfAdjoint R)
    {M : CSM (Fin k) B} (hM : 0 ≤ M) :
    0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
      ∑ u : Fin k, ∑ v : Fin k, (R i u * R v j) • M u v) : CSM (Fin k) B) := by
  let RB : CSM (Fin k) B := R.map (algebraMap ℂ B)
  have hRB_sa : star RB = RB := by
    ext a b; simp only [CStarMatrix.star_apply, RB, CStarMatrix.map_apply,
      Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    simpa [CStarMatrix.star_apply] using congrArg (fun z : ℂ ↦ z • (1 : B))
      (congrArg (fun X : CSM (Fin k) ℂ ↦ X a b) hR.star_eq)
  rw [show (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
      ∑ u : Fin k, ∑ v : Fin k, (R i u * R v j) • M u v) : CSM (Fin k) B) = star RB * M * RB by
    rw [hRB_sa]; ext a b
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply, RB,
      CStarMatrix.map_apply, Algebra.algebraMap_eq_smul_one, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_smul]; exact smul_comm _ _ _]
  exact star_left_conjugate_nonneg hM RB

private lemma cstarMatrix_scalarCongr_map {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (R : CSM (Fin k) ℂ) (M : CSM (Fin k) V) (f : V →ₗ[ℂ] ℂ) :
    (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
      ∑ u : Fin k, ∑ v : Fin k, (R i u * R v j) • M u v)).map f = R * (M.map f) * R := by
  ext a b; simp only [CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum,
    map_smul, smul_eq_mul, CStarMatrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cstarMatrix_scalarCongr_cancel {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    {R S : CSM (Fin k) ℂ} (hSR : S * R = 1) (hRS : R * S = 1) (M : Fin k → Fin k → V)
    (i j : Fin k) :
    (∑ a : Fin k, ∑ b : Fin k, (S i a * S b j) •
      (∑ u : Fin k, ∑ v : Fin k, (R a u * R v b) • M u v)) = M i j := by
  simp only [Finset.smul_sum, smul_smul]; rw [sum_swap22]
  have hstep (u v : Fin k) : (∑ a, ∑ b, (S i a * S b j * (R a u * R v b)) • M u v) =
      ((S * R) i u * (R * S) v j) • M u v := by
    simp only [CStarMatrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  simp_rw [hstep, hSR, hRS]
  rw [Finset.sum_eq_single i (fun _ _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hu])
    (by simp), Finset.sum_eq_single j (fun _ _ hv ↦ by simp [hv]) (by simp)]; simp

private def shiftDiag {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {k : ℕ}
    (M : CSM (Fin k) S) (t : ℝ) : CSM (Fin k) S :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    M i j + (t : ℂ) • Matrix.diagonal (fun _ : Fin k ↦ (⟨1, hS.one_mem⟩ : S)) i j)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma shiftDiag_map {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {k : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (f : S →ₗ[ℂ] W) (M : CSM (Fin k) S) (t : ℝ) :
    (shiftDiag hS M t).map f = M.map f +
      (t : ℂ) • (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦
        (⟨1, hS.one_mem⟩ : S))).map f := by
  ext i j
  simp only [shiftDiag, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.add_apply, CStarMatrix.smul_apply, map_add, map_smul]

private lemma exists_normalized_shift_congr {S : Submodule ℂ A}
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    {ω : S →ₗ[ℂ] ℂ} (hω1 : ω ⟨1, hS.one_mem⟩ =
      1) (hω_cp : PaperLib.Submodule.IsCompletelyPositiveOn S ω)
    {k : ℕ} (M : CSM (Fin k) S) (hM : 0 ≤ M.map S.subtype) {t : ℝ} (ht : 0 < t) :
    ∃ (M' : CSM (Fin k) S) (St : CSM (Fin k) ℂ),
      0 ≤ M'.map S.subtype ∧ M'.map ω = 1 ∧ IsSelfAdjoint St ∧
      ∀ i j, (∑ a : Fin k, ∑ b : Fin k, (St i a * St b j) • M' a b) = shiftDiag hS M t i j := by
  have hdiagA : (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦
      (⟨1, hS.one_mem⟩ : S))).map S.subtype = 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, CStarMatrix.one_apply]
  have hdiagC : (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦
      (⟨1, hS.one_mem⟩ : S))).map ω = 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hω1, CStarMatrix.one_apply]
  have hMt_nn : 0 ≤ (shiftDiag hS M t).map S.subtype := by
    rw [shiftDiag_map, hdiagA]
    exact add_nonneg hM (by rw [Complex.coe_smul]; exact smul_nonneg ht.le zero_le_one)
  have hCt_ge : 0 ≤ (shiftDiag hS M t).map ω - (t : ℂ) • 1 := by
    rw [shiftDiag_map, hdiagC, add_sub_cancel_right]; exact hω_cp k M hM
  obtain ⟨Dt, St, hDt_sa, hSt_sa, hDS, hSD, hDCD⟩ := exists_invSqrt_of_ge_eps_one ht hCt_ge
  let M' : CSM (Fin k) S := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    ∑ u : Fin k, ∑ v : Fin k, (Dt i u * Dt v j) • shiftDiag hS M t u v)
  refine ⟨M', St, ?_, ?_, hSt_sa, fun i j ↦
    cstarMatrix_scalarCongr_cancel hSD hDS (fun u v ↦ shiftDiag hS M t u v) i j⟩
  · rw [show M'.map S.subtype = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
        ∑ u, ∑ v, (Dt i u * Dt v j) • ((shiftDiag hS M t).map S.subtype) u v) by
      ext i j; simp [M', SetLike.val_smul]]
    exact cstarMatrix_scalarCongr_nonneg hDt_sa hMt_nn
  · change (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      ∑ u, ∑ v, (Dt i u * Dt v j) • shiftDiag hS M t u v)).map ω = 1
    rw [cstarMatrix_scalarCongr_map Dt (shiftDiag hS M t) ω, hDCD]

private lemma nonneg_of_forall_add_pos_smul {x y : B}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ x + (ε : ℂ) • y) : 0 ≤ x := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ x + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) • y) Filter.atTop
      (𝓝 (x + (0 : ℂ) • y)) :=
    tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).smul
      tendsto_const_nhds)
  rw [zero_smul, add_zero] at htend
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun m ↦ h ((m : ℝ) + 1)⁻¹ (by positivity))

private lemma map_cstarMatrix_nonneg_of_pos_func {S : Submodule ℂ A}
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    (ω : S →ₗ[ℂ] ℂ) (hω : ∀ x : S, 0 ≤ (x : A) →
      0 ≤ ω x) : PaperLib.Submodule.IsCompletelyPositiveOn S ω := by
  obtain ⟨g, hg_pos, hg_ext⟩ :=
    PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem S hS ω hω
  intro k M hM; rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  rw [show (∑ i : Fin k, ∑ j : Fin k, star (v i) * (M.map ω) i j * v j) =
      g (∑ i : Fin k, ∑ j : Fin k, star (v i • (1 : A)) * (M i j : A) * (v j • (1 : A))) by
    simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_smul, smul_eq_mul, CStarMatrix.map_apply, hg_ext]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact hg_pos _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun i ↦ v i • (1 : A)))

private lemma exists_faithful_state_lower_bound [Nontrivial A] (S : Submodule ℂ A)
    [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S) :
    ∃ (ω : S →ₗ[ℂ] ℂ) (c₀ : ℝ), 0 < c₀ ∧ ω ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) ∧ (∀ x : S, 0 ≤ (x : A) → c₀ * ‖x‖ ≤ (ω x).re) := by
  classical
  have _ : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  let K : Set S := {x : S | 0 ≤ (x : A) ∧ ‖x‖ = 1}
  have hK_cpt : IsCompact K := (show K = {x : S | 0 ≤ (x : A)} ∩ Metric.sphere (0 : S) 1 by
    ext; simp [K]) ▸ (isCompact_sphere (0 : S) 1).of_isClosed_subset
      ((CStarAlgebra.isClosed_nonneg.preimage continuous_subtype_val).inter Metric.isClosed_sphere)
      Set.inter_subset_right
  choose st hst_mem hst_val using fun x : S ↦ show ∃ s : WeakDual ℂ A, s ∈ TauCeti.stateSpace A ∧
      (0 ≤ (x : A) → s (x : A) = (‖(x : A)‖ : ℂ)) by
    by_cases hx : 0 ≤ (x : A)
    · obtain ⟨s, hs, hv⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hx
      exact ⟨s, hs.1, fun _ ↦ hv⟩
    · obtain ⟨s, hs, -⟩ :=
        TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm (zero_le_one : (0 : A) ≤ 1)
      exact ⟨s, hs.1, fun h ↦ (hx h).elim⟩
  let U (x : S) : Set S := {y : S | (1 / 2 : ℝ) < (st x (y : A)).re}
  obtain ⟨_, _, ht_fin, ht_cov⟩ := hK_cpt.elim_finite_subcover_image
    (fun x _ ↦ isOpen_lt continuous_const <| Complex.continuous_re.comp
      ((WeakDual.toStrongDual (st x)).continuous.comp continuous_subtype_val)) fun x hx ↦
    Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, by
      change (1 / 2 : ℝ) < (st x (x : A)).re
      rw [hst_val x hx.1, show ‖(x : A)‖ = 1 from hx.2]; norm_num⟩⟩
  let t : Finset S := ht_fin.toFinset
  have ht_ne : t.Nonempty := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp
      (ht_cov (a := ⟨1, hS.one_mem⟩) ⟨zero_le_one, by change ‖(1 : A)‖ = 1; exact norm_one⟩)
    exact ⟨x, ht_fin.mem_toFinset.mpr (Set.mem_iUnion.mp hx).1⟩
  have hm_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht_ne.card_pos
  let invCard : ℝ := (t.card : ℝ)⁻¹
  let ω : S →ₗ[ℂ] ℂ :=
    (invCard : ℂ) • ∑ x ∈ t, (WeakDual.toStrongDual (st x)).toLinearMap.comp S.subtype
  have hω_apply (y : S) : ω y = (invCard : ℂ) * ∑ x ∈ t, st x (y : A) := by
    simp [ω, LinearMap.sum_apply]
  refine ⟨ω, (2 * (t.card : ℝ))⁻¹, by positivity, ?_, fun y hy ↦ by
    rw [hω_apply]; exact mul_nonneg (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hm_pos.le, rfl⟩)
      (Finset.sum_nonneg fun x _ ↦ TauCeti.map_nonneg_of_mem_stateSpace (hst_mem x) hy),
    fun y hy ↦ ?_⟩
  · rw [hω_apply, show ∑ x ∈ t, st x (1 : A) = ((t.card : ℝ) : ℂ) by
      rw [Finset.sum_congr rfl fun x _ ↦ TauCeti.map_one_of_mem_stateSpace (hst_mem x)]; simp,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hm_pos.ne', Complex.ofReal_one]
  · by_cases hy0 : y = 0
    · simp [hy0]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0; let u : S := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have huK : u ∈ K := ⟨by change 0 ≤ ((‖y‖⁻¹ : ℝ) : ℂ) • (y : A); rw [Complex.coe_smul]
                              exact smul_nonneg (inv_nonneg.mpr hyn.le) hy,
        by change ‖((‖y‖⁻¹ : ℝ) : ℂ) • (y : A)‖ = 1
           rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le)]
           exact inv_mul_cancel₀ hyn.ne'⟩
      obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp (ht_cov huK)
      obtain ⟨hx₀t, huU⟩ := Set.mem_iUnion.mp hx₀
      have hre_ge : (1 / 2 : ℝ) ≤ (∑ x ∈ t, st x (u : A)).re := by
        rw [Complex.re_sum]; exact huU.le.trans (Finset.single_le_sum (fun x _ ↦
          (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace (hst_mem x) huK.1)).1)
          (ht_fin.mem_toFinset.mpr hx₀t))
      have hωu : (2 * (t.card : ℝ))⁻¹ ≤ ‖y‖⁻¹ * (ω y).re := by
        rw [show ‖y‖⁻¹ * (ω y).re = ((invCard : ℂ) * ∑ x ∈ t, st x (u : A)).re by
          rw [← hω_apply u]; dsimp only [u]; rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul],
          Complex.re_ofReal_mul, show (2 * (t.card : ℝ))⁻¹ = invCard * (1 / 2 : ℝ) by
          dsimp only [invCard]; field_simp [hm_pos.ne']]
        exact mul_le_mul_of_nonneg_left hre_ge (inv_nonneg.mpr hm_pos.le)
      calc (2 * (t.card : ℝ))⁻¹ * ‖y‖ ≤ (‖y‖⁻¹ * (ω y).re) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hωu hyn.le
        _ = (ω y).re := by field_simp [hyn.ne']

end Helpers

/-! ### Section 3: Concrete Realization of Finite-Dimensional Dual Operator Systems -/

section DualRealization

private lemma inner_toEuclideanCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x y : EuclideanSpace ℂ (Fin m)) :
    ⟪x, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) M y⟫_ℂ =
      ∑ i : Fin m, ∑ j : Fin m, star (x i) * M i j * y j := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Complex.star_def]; ring

private def evalMatCLM {A : Type*} [CStarAlgebra A] {S : Submodule ℂ A} {n : ℕ}
    (P : Fin (n + 1) → Fin (n + 1) → S) :
    (S →ₗ[ℂ] ℂ) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))) where
  toFun f := Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (Matrix.of fun i j ↦ f (P i j))
  map_add' _ _ := by rw [← map_add]; rfl
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; rfl

private lemma not_finiteDimensional_lp_prod_euclidean :
    ¬ FiniteDimensional ℂ (lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2) := by
  intro _
  let H := lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2
  let e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : e0 ≠ 0 := fun h ↦ by
    simpa [e0] using congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h
  let emb : (ℕ →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun k : ℕ ↦ lp.single 2 ((0, k) : ℕ × ℕ) e0)
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]; intro f hf; ext k
    have hk := congrArg (fun x : H ↦ x (0, k)) hf
    rw [show emb f (0, k) = f k • e0 by
      dsimp only [emb]; rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum,
        Finset.sum_apply]
      by_cases hkf : k ∈ f.support
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
            Pi.single_eq_of_ne (fun h ↦ hjk (Prod.mk.inj h).2.symm), smul_zero])
          (fun h ↦ absurd hkf h), lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_same]
      · rw [Finsupp.notMem_support_iff.mp hkf, zero_smul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
            Pi.single_eq_of_ne (fun h ↦ hkf (by rw [(Prod.mk.inj h).2]; exact hj)), smul_zero],
      lp.coeFn_zero, Pi.zero_apply, smul_eq_zero] at hk
    exact hk.resolve_right he0
  have := Module.Finite.of_injective emb hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

section DualRealHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma evalMatCLM_star {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S)
    {n : ℕ}
    {P : Fin (n + 1) → Fin (n + 1) → S} (hP : 0 ≤ (CStarMatrix.ofMatrix P).map S.subtype)
    (f : S →ₗ[ℂ] ℂ) : star (evalMatCLM P f) = evalMatCLM P (dualStarLin S hS f) := by
  have hPsa (i j : Fin (n + 1)) : ⟨star ((P i j : S) : A), hS.star_mem (P i j).2⟩ = P j i := by
    have h := congrArg (fun M : CSM (Fin (n + 1)) A ↦ M j i) (IsSelfAdjoint.of_nonneg hP).star_eq
    simp only [CStarMatrix.star_apply, CStarMatrix.map_apply, Submodule.coe_subtype] at h
    rw [congrFun (CStarMatrix.ofMatrix_apply (M := P)) j,
      congrFun (CStarMatrix.ofMatrix_apply (M := P)) i] at h
    exact Subtype.ext h
  change star (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) _) =
    Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) _
  rw [← map_star]; congr 1; ext i j; simp [dualStarLin_apply, hPsa]

private lemma evalMatCLM_map_nonneg {S : Submodule ℂ A} {n k : ℕ}
    {P : Fin (n + 1) → Fin (n + 1) → S} (hP : 0 ≤ (CStarMatrix.ofMatrix P).map S.subtype)
    {Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)}
    (hΦ : PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ)) :
    0 ≤ Φ.map (evalMatCLM P) := by
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ; simp only [CStarMatrix.map_apply]
  rw [show (∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, evalMatCLM P (Φ p q) (ξ q)⟫_ℂ) =
      ∑ u : Fin (n + 1) × Fin k, ∑ v : Fin (n + 1) × Fin k,
        star (ξ u.2 u.1) * CStarMatrix.blockNonUnitalStarAlgEquiv
          ((CStarMatrix.ofMatrix P).map (dualEvalMat Φ)) u v * ξ v.2 v.1 by
    simp_rw [evalMatCLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanCLM, Matrix.of_apply]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    simp_rw [sum_swap12 (fun q i j ↦ star (ξ _ i) * Φ _ q (P i j) * ξ q j)]
    rw [Finset.sum_comm]; rfl]
  exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
      (hΦ (n + 1) (CStarMatrix.ofMatrix P) hP)) (fun u : Fin (n + 1) × Fin k ↦ ξ u.2 u.1)

private lemma dual_uniform_norm_bound (S : Submodule ℂ A) [FiniteDimensional ℂ S]
    (hS : PaperLib.Submodule.IsOperatorSystem S) {ω : S →ₗ[ℂ] ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hω_lb : ∀ x : S, 0 ≤ (x : A) → c₀ * ‖x‖ ≤ (ω x).re) (f : S →ₗ[ℂ] ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → S),
      0 ≤ (CStarMatrix.ofMatrix P).map S.subtype →
      (CStarMatrix.ofMatrix P).map ω = 1 → ‖evalMatCLM P f‖ ≤ r := by
  have hsa (g : S →ₗ[ℂ] ℂ) (hg : dualStarLin S hS g = g) {n : ℕ}
      {P : Fin (n + 1) → Fin (n + 1) → S} (hP : 0 ≤ (CStarMatrix.ofMatrix P).map S.subtype)
      (hPω : (CStarMatrix.ofMatrix P).map ω = 1) :
      ‖evalMatCLM P g‖ ≤ ‖(⟨g, g.continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ)‖ / c₀ := by
    let gCLM : S →L[ℂ] ℂ := ⟨g, g.continuous_of_finiteDimensional⟩
    let r : ℝ := ‖gCLM‖ / c₀; let T := evalMatCLM P g
    have hr_nn : 0 ≤ r := div_nonneg (ContinuousLinearMap.opNorm_nonneg gCLM) hc₀.le
    have hT_sa : IsSelfAdjoint T := by rw [IsSelfAdjoint, evalMatCLM_star hS hP g, hg]
    have hquad (x : EuclideanSpace ℂ (Fin (n + 1))) : |(⟪x, T x⟫_ℂ).re| ≤ r * ‖x‖ ^ 2 := by
      let sx : S := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (star (x i) * x j) • P i j
      have hsx_nn : 0 ≤ (sx : A) := by
        rw [show (sx : A) = ∑ i, ∑ j, star (x i • (1 : A)) * (P i j : A) * (x j • (1 : A)) by
          simp only [sx, Submodule.coe_sum, SetLike.val_smul, star_smul, star_one, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one, mul_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _]
        exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hP (fun i ↦ x i • (1 : A))
      have hωsx : (ω sx).re = ‖x‖ ^ 2 := by
        have hPω' (i j : Fin (n + 1)) : ω (P i j) = if i = j then 1 else 0 := by
          have h := congrArg (fun M : CSM (Fin (n + 1)) ℂ ↦ M i j) hPω
          simp only [CStarMatrix.one_apply, CStarMatrix.map_apply] at h
          rwa [congrFun (CStarMatrix.ofMatrix_apply (M := P)) j] at h
        rw [show ω sx = ⟪x, x⟫_ℂ by
          simp only [sx, map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hPω', Ne.symm hji]) (by simp)]
          simp only [hPω', ↓reduceIte, mul_one]; rw [← Complex.star_def, mul_comm],
          inner_self_eq_norm_sq_to_K]; norm_cast
      have hsx_norm : ‖sx‖ ≤ c₀⁻¹ * ‖x‖ ^ 2 := by
        have h := hω_lb sx hsx_nn; rw [hωsx] at h
        calc ‖sx‖ = c₀⁻¹ * (c₀ * ‖sx‖) := by field_simp [hc₀.ne']
          _ ≤ c₀⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc₀.le)
      have hgx : ⟪x, T x⟫_ℂ = g sx := by
        rw [show T = evalMatCLM P g from rfl, evalMatCLM, LinearMap.coe_mk, AddHom.coe_mk,
          inner_toEuclideanCLM]; simp only [sx, map_sum, map_smul, smul_eq_mul, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      calc |(⟪x, T x⟫_ℂ).re| ≤ ‖g sx‖ := hgx ▸ Complex.abs_re_le_norm (g sx)
        _ ≤ ‖gCLM‖ * ‖sx‖ := gCLM.le_opNorm sx
        _ ≤ ‖gCLM‖ * (c₀⁻¹ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsx_norm
            (ContinuousLinearMap.opNorm_nonneg gCLM)
        _ = r * ‖x‖ ^ 2 := by dsimp only [r]; ring
    refine ContinuousLinearMap.opNorm_le_bound T hr_nn fun y ↦ ?_
    by_cases hTy : T y = 0
    · rw [hTy, norm_zero]; positivity
    · have hTy_pos : 0 < ‖T y‖ := norm_pos_iff.mpr hTy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ hTy (by simp [h])
      let x : EuclideanSpace ℂ (Fin (n + 1)) := ((‖y‖ / ‖T y‖ : ℝ) : ℂ) • T y
      have hsym (u v : EuclideanSpace ℂ (Fin (n + 1))) : (⟪v, T u⟫_ℂ).re = (⟪u, T v⟫_ℂ).re := by
        rw [show ⟪v, T u⟫_ℂ = star ⟪u, T v⟫_ℂ by
          rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq], Complex.star_def,
              Complex.conj_re]
      have hpol : 4 * (⟪x, T y⟫_ℂ).re = (⟪x + y, T (x + y)⟫_ℂ).re - (⟪x - y, T (x - y)⟫_ℂ).re := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, Complex.add_re, Complex.sub_re, hsym y x]; ring
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        have h := parallelogram_law_with_norm ℂ x y; nlinarith
      have hx_norm : ‖x‖ = ‖y‖ := by
        dsimp only [x]; rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hy_pos hTy_pos).le]; exact div_mul_cancel₀ _ hTy_pos.ne'
      have hx_in : (⟪x, T y⟫_ℂ).re = ‖y‖ * ‖T y‖ := by
        dsimp only [x]; rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal,
          Complex.re_ofReal_mul]
        change ‖y‖ / ‖T y‖ * ((‖T y‖ : ℂ) ^ 2).re = ‖y‖ * ‖T y‖
        rw [← Complex.ofReal_pow, Complex.ofReal_re]; field_simp [hTy_pos.ne']
      have h1 := (le_abs_self _).trans (hquad (x + y)); have h2 :=
        (neg_le_abs _).trans (hquad (x - y))
      have hsum : r * ‖x + y‖ ^ 2 + r * ‖x - y‖ ^ 2 = 4 * (r * ‖y‖ ^ 2) := by
        rw [← mul_add, hpar, hx_norm]; ring
      have h4 : 4 * (‖y‖ * ‖T y‖) ≤ 4 * (r * ‖y‖ ^ 2) := by rw [← hx_in, hpol]; linarith
      nlinarith
  let f₁ : S →ₗ[ℂ] ℂ := (2⁻¹ : ℂ) • (f + dualStarLin S hS f)
  let f₂ : S →ₗ[ℂ] ℂ := (-(Complex.I * 2⁻¹)) • (f - dualStarLin S hS f)
  have hf₁ : dualStarLin S hS f₁ = f₁ := by
    ext; simp [f₁, dualStarLin_apply, star_add, star_mul]; ring
  have hf₂ : dualStarLin S hS f₂ = f₂ := by
    ext; simp [f₂, dualStarLin_apply, star_sub, star_mul]; ring
  refine ⟨‖(⟨f₁, f₁.continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ)‖ / c₀ +
      ‖(⟨f₂, f₂.continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ)‖ / c₀, by positivity,
    fun n P hP hPω ↦ ?_⟩
  rw [show f = f₁ + Complex.I • f₂ by
    ext x; simp only [f₁, f₂, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring,
    map_add, map_smul (evalMatCLM P) Complex.I f₂]
  calc ‖evalMatCLM P f₁ + Complex.I • evalMatCLM P f₂‖
      ≤ ‖evalMatCLM P f₁‖ + ‖Complex.I • evalMatCLM P f₂‖ := norm_add_le _ _
    _ = ‖evalMatCLM P f₁‖ + ‖evalMatCLM P f₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ _ := add_le_add (hsa f₁ hf₁ hP hPω) (hsa f₂ hf₂ hP hPω)

private lemma isCompletelyPositiveOn_dualEvalMat_of_forall_evalMatCLM {S : Submodule ℂ A}
    (hS : PaperLib.Submodule.IsOperatorSystem S) {ω : S →ₗ[ℂ] ℂ} (hω1 : ω ⟨1, hS.one_mem⟩ = 1)
    (hω_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) {k : ℕ} {Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)}
    (hpos_all : ∀ (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → S),
      0 ≤ (CStarMatrix.ofMatrix P).map S.subtype →
      (CStarMatrix.ofMatrix P).map ω = 1 → 0 ≤ Φ.map (evalMatCLM P)) :
    PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) := by
  have hω_cp := map_cstarMatrix_nonneg_of_pos_func hS ω hω_pos
  intro m Q hQ; cases m with
  | zero =>
    have : Subsingleton (CSM (Fin 0) (CSM (Fin k) ℂ)) := ⟨fun _ _ ↦ by ext i; exact i.elim0⟩
    exact le_of_eq (Subsingleton.elim _ _)
  | succ n =>
    refine nonneg_of_forall_add_pos_smul (y := (CStarMatrix.ofMatrix (Matrix.diagonal fun _ :
      Fin (n + 1) ↦ (⟨1, hS.one_mem⟩ : S))).map (dualEvalMat Φ)) fun ε hε ↦ ?_
    obtain ⟨Pε, Smat, hPε_nn, hPε_ω, hS_sa, hcongr⟩ :=
      exists_normalized_shift_congr hS hω1 hω_cp Q hQ hε
    let Qε : CSM (Fin (n + 1)) S := shiftDiag hS Q ε
    rw [← shiftDiag_map hS (dualEvalMat Φ) Q ε]
    have hS_star (a i : Fin (n + 1)) : star (Smat a i) = Smat i a := by
      simpa [CStarMatrix.star_apply] using
        congrArg (fun M : CSM (Fin (n + 1)) ℂ ↦ M i a) hS_sa.star_eq
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    let ξ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin (n + 1))) :=
      WithLp.toLp 2 fun p : Fin k ↦ WithLp.toLp 2 fun a : Fin (n + 1) ↦
        ∑ i : Fin (n + 1), Smat a i * w (i, p)
    have hq := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp
      (hpos_all n (fun a b ↦ Pε a b) hPε_nn hPε_ω) ξ
    refine (show (∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, evalMatCLM (fun a b ↦ Pε a b) (Φ p q) (ξ q)⟫_ℂ) =
        ∑ u : Fin (n + 1) × Fin k, ∑ v : Fin (n + 1) × Fin k,
          star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv (Qε.map (dualEvalMat Φ)) u v * w v by
      have hterm (p q : Fin k) : ⟪ξ p, evalMatCLM (fun a b ↦ Pε a b) (Φ p q) (ξ q)⟫_ℂ =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (w (i, p)) * Φ p q (Qε i j) * w (j, q) := by
        rw [evalMatCLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanCLM]
        simp only [Matrix.of_apply]
        rw [show (∑ a, ∑ b, star (ξ p a) * Φ p q (Pε a b) * ξ q b) =
            ∑ a, ∑ b, ∑ i, ∑ j,
              star (w (i, p)) * (Smat i a * Smat b j * Φ p q (Pε a b)) * w (j, q) from
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            change star (∑ i, Smat a i * w (i, p)) * Φ p q (Pε a b) * (∑ j, Smat b j * w (j, q)) = _
            simp only [star_sum, star_mul, hS_star, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, sum_swap22]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Qε]; rw [← hcongr i j]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hterm]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      simp_rw [sum_swap12 (fun q i j ↦ star (w (i, _)) * Φ _ q (Qε i j) * w (j, q))]
      rw [Finset.sum_comm]; rfl) ▸ hq

private def lpEvalLin {S : Submodule ℂ A} (seq : ∀ n : ℕ, ℕ → Fin (n + 1) → Fin (n + 1) → S)
    (C : (S →ₗ[ℂ] ℂ) → ℝ) (hC_nn : ∀ f, 0 ≤ C f)
    (hC_le : ∀ f (p : ℕ × ℕ), ‖evalMatCLM (seq p.1 p.2) f‖ ≤ C f) :
    (S →ₗ[ℂ] ℂ) →ₗ[ℂ]
      (lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2 →L[ℂ]
       lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2) where
  toFun f := lp.mapCLM 2 (fun p : ℕ × ℕ ↦ evalMatCLM (seq p.1 p.2) f) (hC_nn f) (hC_le f)
  map_add' f g := by
    have hsum (p : ℕ × ℕ) : ‖evalMatCLM (seq p.1 p.2) f + evalMatCLM (seq p.1 p.2) g‖ ≤
        C f + C g := (norm_add_le _ _).trans (add_le_add (hC_le f p) (hC_le g p))
    rw [lp.mapCLM_congr (funext fun p ↦ map_add (evalMatCLM (seq p.1 p.2)) f g)
      (hC_nn (f + g)) (hC_le (f + g)) (add_nonneg (hC_nn f) (hC_nn g)) hsum]
    exact lp.mapCLM_add _ _ (hC_nn f) (hC_le f) (hC_nn g) (hC_le g)
      (add_nonneg (hC_nn f) (hC_nn g)) hsum
  map_smul' c f := by
    have hsm (p : ℕ × ℕ) : ‖c • evalMatCLM (seq p.1 p.2) f‖ ≤ ‖c‖ * C f := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC_le f p) (norm_nonneg c)
    rw [RingHom.id_apply, lp.mapCLM_congr (funext fun p ↦ map_smul (evalMatCLM (seq p.1 p.2)) c f)
      (hC_nn (c • f)) (hC_le (c • f)) (mul_nonneg (norm_nonneg c) (hC_nn f)) hsm]
    exact lp.mapCLM_smul c _ (hC_nn f) (hC_le f) (mul_nonneg (norm_nonneg c) (hC_nn f)) hsm

private lemma lpEvalLin_nonneg_of_cp {S : Submodule ℂ A}
    (seq : ∀ n : ℕ, ℕ → Fin (n + 1) → Fin (n + 1) → S)
    (C : (S →ₗ[ℂ] ℂ) → ℝ) (hC_nn : ∀ f, 0 ≤ C f)
    (hC_le : ∀ f (p : ℕ × ℕ), ‖evalMatCLM (seq p.1 p.2) f‖ ≤ C f)
    (hseq_nn : ∀ n m, 0 ≤ (CStarMatrix.ofMatrix (seq n m)).map S.subtype)
    {k : ℕ} {Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)}
      (hΦ : PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ)) :
    0 ≤ Φ.map (lpEvalLin seq C hC_nn hC_le) := by
  let ι₀ := lpEvalLin seq C hC_nn hC_le
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ; simp only [CStarMatrix.map_apply]
  have hterm_s (a b : Fin k) :
      Summable (fun p : ℕ × ℕ ↦ ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ) :=
    (lp.hasSum_inner (ξ a) (ι₀ (Φ a b) (ξ b))).summable
  simp_rw [show ∀ a b : Fin k, ⟪ξ a, lpEvalLin seq C hC_nn hC_le (Φ a b) (ξ b)⟫_ℂ =
      ∑' p : ℕ × ℕ, ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ from
    fun a b ↦ (lp.hasSum_inner (ξ a) (ι₀ (Φ a b) (ξ b))).tsum_eq.symm]
  rw [show (∑ a : Fin k, ∑ b : Fin k, ∑' p : ℕ × ℕ,
        ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ) =
      ∑' p : ℕ × ℕ, ∑ a : Fin k, ∑ b : Fin k,
        ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ by
    rw [Finset.sum_congr rfl fun a _ ↦ (Summable.tsum_finsetSum fun b _ ↦ hterm_s a b).symm]
    exact (Summable.tsum_finsetSum fun a _ ↦ summable_sum fun b _ ↦ hterm_s a b).symm]
  have hp_nn (p : ℕ × ℕ) : 0 ≤ ∑ a : Fin k, ∑ b : Fin k,
      ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ :=
    (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp
      (evalMatCLM_map_nonneg (hseq_nn p.1 p.2) hΦ) (WithLp.toLp 2 fun a : Fin k ↦ ξ a p)
  have hs := summable_sum fun a (_ : a ∈ Finset.univ) ↦
    summable_sum fun b (_ : b ∈ Finset.univ) ↦ hterm_s a b
  rw [Complex.nonneg_iff, Complex.re_tsum hs, Complex.im_tsum hs]
  refine ⟨tsum_nonneg fun p ↦ (Complex.nonneg_iff.mp (hp_nn p)).1, ?_⟩
  rw [show (fun p : ℕ × ℕ ↦ (∑ a : Fin k, ∑ b : Fin k,
      ⟪ξ a p, evalMatCLM (seq p.1 p.2) (Φ a b) (ξ b p)⟫_ℂ).im) = fun _ ↦ 0 from
    funext fun p ↦ (Complex.nonneg_iff.mp (hp_nn p)).2.symm, tsum_zero]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma evalMatCLM_nonneg_of_lpEvalLin_nonneg {S : Submodule ℂ A}
    (seq : ∀ n : ℕ, ℕ → Fin (n + 1) → Fin (n + 1) → S)
    (C : (S →ₗ[ℂ] ℂ) → ℝ) (hC_nn : ∀ f, 0 ≤ C f)
    (hC_le : ∀ f (p : ℕ × ℕ), ‖evalMatCLM (seq p.1 p.2) f‖ ≤ C f)
    {k : ℕ} {Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)}
    (hpos : 0 ≤ Φ.map (lpEvalLin seq C hC_nn hC_le)) (n m : ℕ) :
    0 ≤ Φ.map (evalMatCLM (seq n m)) := by
  let H : Type := lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2
  let ι₀ := lpEvalLin seq C hC_nn hC_le; rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro v
  let ξ : PiLp 2 (fun _ : Fin k ↦ H) :=
    WithLp.toLp 2 fun a : Fin k ↦ lp.single 2 ((n, m) : ℕ × ℕ) (v a)
  exact (show (∑ a : Fin k, ∑ b : Fin k, ⟪ξ a, ι₀ (Φ a b) (ξ b)⟫_ℂ) =
      ∑ a : Fin k, ∑ b : Fin k, ⟪v a, evalMatCLM (seq n m) (Φ a b) (v b)⟫_ℂ from
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [show ι₀ (Φ a b) (ξ b) = lp.single 2 ((n, m) : ℕ × ℕ) (evalMatCLM (seq n m) (Φ a b) (v b))
          from lp.mapCLM_single _ (hC_nn (Φ a b)) (hC_le (Φ a b)) (n, m) (v b),
        ← (lp.hasSum_inner (ξ a) _).tsum_eq, tsum_eq_single ((n, m) : ℕ × ℕ)]
      · simp [ξ]
      · intro p hp; simp [ξ, Pi.single_eq_of_ne hp]) ▸
    (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp hpos ξ

private lemma cp_of_approx_evalMatCLM_nonneg {S : Submodule ℂ A} [FiniteDimensional ℂ S]
    (hS : PaperLib.Submodule.IsOperatorSystem S) {ω : S →ₗ[ℂ] ℂ} (hω1 : ω ⟨1, hS.one_mem⟩ = 1)
    (hω_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) {k : ℕ} {Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)}
    (happrox : ∀ (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → S),
      0 ≤ (CStarMatrix.ofMatrix P).map S.subtype → (CStarMatrix.ofMatrix P).map ω = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ Q : Fin (n + 1) → Fin (n + 1) → S,
        (∀ i j, ‖Q i j - P i j‖ < ε) ∧ 0 ≤ Φ.map (evalMatCLM Q)) :
    PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) := by
  refine isCompletelyPositiveOn_dualEvalMat_of_forall_evalMatCLM hS hω1 hω_pos fun n P hP hPω ↦ ?_
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro v; simp only [CStarMatrix.map_apply]
  let g (Q : Fin (n + 1) → Fin (n + 1) → S) : ℂ :=
    ∑ a : Fin k, ∑ b : Fin k, ⟪v a, evalMatCLM Q (Φ a b) (v b)⟫_ℂ
  have hg_cont : Continuous g := by
    have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin (n + 1) → Fin (n + 1) → S) → ℂ)
        (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      induction s using Finset.cons_induction with
      | empty => simp [continuous_const]
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    rw [show g = fun Q ↦ ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        star (v a i) * Φ a b (Q i j) * v b j from funext fun Q ↦ by
      simp_rw [g, evalMatCLM, LinearMap.coe_mk, AddHom.coe_mk, inner_toEuclideanCLM,
        Matrix.of_apply]]
    refine hsum _ _ fun a _ ↦ hsum _ _ fun b _ ↦ hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ ?_
    exact (continuous_const.mul ((Φ a b).continuous_of_finiteDimensional.comp
      ((continuous_apply j).comp (continuous_apply i)))).mul continuous_const
  change g P ∈ {z : ℂ | 0 ≤ z}
  rw [← CStarAlgebra.isClosed_nonneg.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨ε, hε, hδ'⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt δ hδ
  obtain ⟨Q, hQP, hQpos⟩ := happrox n P hP hPω ε hε
  refine ⟨g Q, show 0 ≤ g Q by simpa only [g, CStarMatrix.map_apply] using
      (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp hQpos v, ?_⟩
  rw [dist_comm]
  exact hδ' ((dist_pi_lt_iff hε).mpr fun i ↦ (dist_pi_lt_iff hε).mpr fun j ↦ by
    simpa [dist_eq_norm] using hQP i j)

private lemma dual_embedding_injective_of_order {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S)
      (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] B)
    (hι_order : ∀ (k : ℕ) (Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)),
      PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔
        0 ≤ Φ.map ι) : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]; intro f hf
  let Φ₁ : CSM (Fin 1) (S →ₗ[ℂ] ℂ) := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ f)
  let Φ₂ : CSM (Fin 1) (S →ₗ[ℂ] ℂ) := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ -f)
  have hΦ₁ := (hι_order 1 Φ₁).mpr (by rw [show Φ₁.map ι = 0 by ext; simp [Φ₁, hf]])
  have hΦ₂ := (hι_order 1 Φ₂).mpr (by rw [show Φ₂.map ι = 0 by ext; simp [Φ₂, hf]])
  have hf_pos (x : S) (hx : 0 ≤ (x : A)) : f x = 0 := le_antisymm
    (neg_nonneg.mp (by simpa [Φ₂] using CStarMatrix.diag_nonneg_of_nonneg (hΦ₂.map_nonneg hx) 0))
    (by simpa [Φ₁] using CStarMatrix.diag_nonneg_of_nonneg (hΦ₁.map_nonneg hx) 0)
  have hf_sa (y : S) (hy : IsSelfAdjoint (y : A)) : f y = 0 := by
    rw [show y = ((‖(y : A)‖ : ℂ) • ⟨1, hS.one_mem⟩ + y) - (‖(y : A)‖ : ℂ) • ⟨1, hS.one_mem⟩
      by abel, map_sub, hf_pos _ (cstar_add_norm_one_nonneg hy), hf_pos _ (by
        change 0 ≤ (‖(y : A)‖ : ℂ) • (1 : A); rw [Complex.coe_smul]
        exact smul_nonneg (norm_nonneg _) zero_le_one), sub_self]
  ext x
  let x₁ : S := (2⁻¹ : ℂ) • (x + ⟨star (x : A), hS.star_mem x.2⟩)
  let x₂ : S := (-(Complex.I * 2⁻¹)) • (x - ⟨star (x : A), hS.star_mem x.2⟩)
  have hx1 : IsSelfAdjoint (x₁ : A) := by
    change star ((2⁻¹ : ℂ) • ((x : A) + star (x : A))) = (2⁻¹ : ℂ) • ((x : A) + star (x : A))
    rw [star_smul, star_add, star_star, star_inv₀, show star (2 : ℂ) = 2 by simp, add_comm]
  have hx2 : IsSelfAdjoint (x₂ : A) := by
    change star ((-(Complex.I * 2⁻¹)) • ((x : A) - star (x : A))) =
      (-(Complex.I * 2⁻¹)) • ((x : A) - star (x : A))
    rw [star_smul, star_sub, star_star, ← neg_sub, smul_neg, ← neg_smul]; congr 1; simp
  rw [show x = x₁ + Complex.I • x₂ from Subtype.ext (by
    change (x : A) = (2⁻¹ : ℂ) • ((x : A) + star (x : A)) +
      Complex.I • ((-(Complex.I * 2⁻¹)) • ((x : A) - star (x : A)))
    rw [smul_smul, show Complex.I * -(Complex.I * 2⁻¹) = (2⁻¹ : ℂ) by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; norm_num, ← smul_add, add_add_sub_cancel,
      ← two_smul ℂ (x : A), smul_smul]; norm_num),
    map_add, map_smul f Complex.I x₂, hf_sa x₁ hx1, hf_sa x₂ hx2]; simp

end DualRealHelpers

/-- **Concrete realization of finite-dimensional dual operator systems on $\mathcal{B}(\ell^2)$**:
for every finite-dimensional operator system `S ≤ A` inside a nontrivial unital $C^*$-algebra `A`,
there exist a faithful state `ω : S →ₗ[ℂ] ℂ` and an injective unital complete order embedding
`ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)` with `ι ω = 1`,
`star (ι f) = ι (dualStarLin S hS f)`, and
`PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι`. -/
theorem exists_dualSystem_embedding_ell2.{u}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S) :
    ∃ (ω : S →ₗ[ℂ] ℂ)
      (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)),
      ω ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) ∧
      (∀ x : S, 0 ≤ (x : A) → ω x = 0 → x = 0) ∧
      Function.Injective ι ∧
      ι ω = 1 ∧
      (∀ f : S →ₗ[ℂ] ℂ, star (ι f) = ι (dualStarLin S hS f)) ∧
      (∀ (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)),
        PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι) := by
  classical
  obtain ⟨ω, c₀, hc₀, hω1, hω_pos, hω_lb⟩ := exists_faithful_state_lower_bound S hS
  have hω_faith (x : S) (hx : 0 ≤ (x : A)) (h0 : ω x = 0) : x = 0 := by
    have hle := hω_lb x hx; rw [h0, Complex.zero_re] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc₀) (norm_nonneg x))
  let PSet (n : ℕ) : Set (Fin (n + 1) → Fin (n + 1) → S) :=
    {P | 0 ≤ (CStarMatrix.ofMatrix P).map S.subtype ∧ (CStarMatrix.ofMatrix P).map ω = 1}
  have hPSet_ne (n : ℕ) : Nonempty (PSet n) := by
    let P₀ : Fin (n + 1) → Fin (n + 1) → S := Matrix.diagonal fun _ ↦ (⟨1, hS.one_mem⟩ : S)
    exact ⟨⟨P₀, by rw [show (CStarMatrix.ofMatrix P₀).map S.subtype = 1 by
      ext i j; by_cases hij : i = j <;> simp [P₀, hij, CStarMatrix.one_apply]]; exact zero_le_one,
      by ext i j; by_cases hij : i = j <;> simp [P₀, hij, hω1, CStarMatrix.one_apply]⟩⟩
  have hPSet_sep (n : ℕ) : TopologicalSpace.SeparableSpace (PSet n) := by
    have _ : ProperSpace S := FiniteDimensional.proper_rclike ℂ S; exact inferInstance
  let seq (n : ℕ) : ℕ → PSet n := fun m ↦
    @TopologicalSpace.denseSeq (PSet n) _ (hPSet_sep n) (hPSet_ne n) m
  have hseq_dense (n : ℕ) : DenseRange (seq n) :=
    @TopologicalSpace.denseRange_denseSeq (PSet n) _ (hPSet_sep n) (hPSet_ne n)
  choose C hC_nn hC_le using fun f ↦ dual_uniform_norm_bound S hS hc₀ hω_lb f
  have hC_seq (f : S →ₗ[ℂ] ℂ) (p : ℕ × ℕ) : ‖evalMatCLM (seq p.1 p.2).1 f‖ ≤ C f :=
    hC_le f p.1 (seq p.1 p.2).1 (seq p.1 p.2).2.1 (seq p.1 p.2).2.2
  let H : Type := lp (fun p : ℕ × ℕ ↦ EuclideanSpace ℂ (Fin (p.1 + 1))) 2
  have _ : TopologicalSpace.SeparableSpace H := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨U⟩ :=
    ContinuousLinearMap.exists_linearIsometryEquiv_l2 H not_finiteDimensional_lp_prod_euclidean
  let ι₀ := lpEvalLin (fun n m ↦ (seq n m).1) C hC_nn hC_seq
  let ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) :=
    U.conjStarAlgEquiv.toAlgEquiv.toLinearMap.comp ι₀
  have hι_ω : ι ω = 1 := by
    have heq : (fun p : ℕ × ℕ ↦ evalMatCLM (seq p.1 p.2).1 ω) =
        (fun p : ℕ × ℕ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (p.1 + 1)))) := by
      funext p; change Matrix.toEuclideanCLM (n := Fin (p.1 + 1)) (𝕜 := ℂ) _ = _
      rw [show Matrix.of (fun i j ↦ ω ((seq p.1 p.2).1 i j)) = 1 by
        ext i j; have h := congrArg (fun M : CSM (Fin (p.1 + 1)) ℂ ↦ M i j) (seq p.1 p.2).2.2
        simp only [CStarMatrix.one_apply, CStarMatrix.map_apply] at h
        rw [congrFun (CStarMatrix.ofMatrix_apply (M := (seq p.1 p.2).1)) j] at h
        simpa [Matrix.one_apply] using h, map_one]
      rfl
    change U.conjStarAlgEquiv (ι₀ ω) = 1
    rw [show ι₀ ω = 1 by
      change lp.mapCLM 2 (fun p : ℕ × ℕ ↦ evalMatCLM (seq p.1 p.2).1 ω) (hC_nn ω) (hC_seq ω) = 1
      rw [lp.mapCLM_congr heq (hC_nn ω) (hC_seq ω) zero_le_one (fun _ ↦ by simp)]
      exact lp.mapCLM_id zero_le_one (fun _ ↦ by simp), map_one]
  have hι_star (f : S →ₗ[ℂ] ℂ) : star (ι f) = ι (dualStarLin S hS f) := by
    change star (U.conjStarAlgEquiv (ι₀ f)) = U.conjStarAlgEquiv (ι₀ (dualStarLin S hS f))
    rw [← map_star]; congr 1
    change star (lp.mapCLM 2 _ (hC_nn f) (hC_seq f)) =
      lp.mapCLM 2 _ (hC_nn (dualStarLin S hS f)) (hC_seq (dualStarLin S hS f))
    rw [lp.star_mapCLM _ (hC_nn f) (hC_seq f) (hC_nn f) (fun p ↦ by
      rw [norm_star]; exact hC_seq f p)]
    exact lp.mapCLM_congr (funext fun p ↦ evalMatCLM_star hS (seq p.1 p.2).2.1 f)
      (hC_nn f) _ (hC_nn (dualStarLin S hS f)) (hC_seq (dualStarLin S hS f))
  have hι_order (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)) :
      PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι := by
    let eU := CStarMatrix.mapₙₐ (n := Fin k) U.conjStarAlgEquiv.toNonUnitalStarAlgHom
    have heU_inj : Function.Injective eU := fun _ _ h ↦ CStarMatrix.ext fun i j ↦
      U.conjStarAlgEquiv.injective (congrArg (fun M ↦ M i j) h)
    rw [show (0 ≤ Φ.map ι ↔ 0 ≤ Φ.map ι₀) by
      rw [show Φ.map ι = eU (Φ.map ι₀) by ext; rfl, ← map_zero eU]
      exact NonUnitalStarAlgHom.map_le_map_iff eU heU_inj]
    refine ⟨lpEvalLin_nonneg_of_cp (fun n m ↦ (seq n m).1) C hC_nn hC_seq
        (fun n m ↦ (seq n m).2.1),
      fun hpos ↦ cp_of_approx_evalMatCLM_nonneg hS hω1 hω_pos fun n P hP hPω ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (hseq_dense n) ⟨P, hP, hPω⟩ ε hε
    refine ⟨(seq n m).1, fun i j ↦ ?_,
      evalMatCLM_nonneg_of_lpEvalLin_nonneg (fun r s ↦ (seq r s).1) C hC_nn hC_seq hpos n m⟩
    rw [← dist_eq_norm, dist_comm]
    exact (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp hm i) j
  exact ⟨ω, ι, hω1, hω_pos, hω_faith, dual_embedding_injective_of_order hS ι hι_order,
    hι_ω, hι_star, hι_order⟩

end DualRealization

/-! ### Section 4: Matrix-Sum Representation for Level-1 Algebraic Maximal Tensor Cone -/

section AlgMaxSum

private def blockDiagMat {N₁ N₂ : ℕ} {R : Type*} [Zero R]
    (P₁ : CSM (Fin N₁) R) (P₂ : CSM (Fin N₂) R) : CSM (Fin (N₁ + N₂)) R :=
  CStarMatrix.ofMatrix (Matrix.of fun a b ↦ match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl i, Sum.inl j => P₁ i j | Sum.inr i, Sum.inr j => P₂ i j | _, _ => 0)

private lemma blockDiagMat_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {N₁ N₂ : ℕ} {P₁ : CSM (Fin N₁) A} {P₂ : CSM (Fin N₂) A} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    0 ≤ blockDiagMat P₁ P₂ := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  simpa [blockDiagMat, show (∑ a : Fin (N₁ + N₂), ∑ b : Fin (N₁ + N₂),
      star (x a) * (match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
        | Sum.inl i, Sum.inl j => P₁ i j | Sum.inr i, Sum.inr j => P₂ i j | _, _ => 0) * x b) =
      (∑ i : Fin N₁, ∑ j : Fin N₁, star (x (finSumFinEquiv (Sum.inl i))) * P₁ i j *
        x (finSumFinEquiv (Sum.inl j))) +
      (∑ i : Fin N₂, ∑ j : Fin N₂, star (x (finSumFinEquiv (Sum.inr i))) * P₂ i j *
        x (finSumFinEquiv (Sum.inr j))) by
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp_rw [← Equiv.sum_comp finSumFinEquiv, Equiv.symm_apply_apply, Fintype.sum_sum_type]; simp]
    using add_nonneg
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hP₁ fun i ↦ x (finSumFinEquiv (Sum.inl i)))
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hP₂ fun i ↦ x (finSumFinEquiv (Sum.inr i)))

/-- Every matrix `M ∈ OpSysTensorAlgMaxCone S B 1` has its `(0, 0)`-entry expressible as a single
double sum `∑ a, ∑ b, P a b ⊗ₜ Q a b` with positive matrices `P ∈ M_N(S)_+` and `Q ∈ M_N(B)_+`. -/
theorem exists_matrix_sum_of_mem_opSysTensorAlgMaxCone_one
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {M : CStarMatrix (Fin 1) (Fin 1) (S ⊗[ℂ] B)}
    (hM : M ∈ OpSysTensorAlgMaxCone S B 1) :
    ∃ (N : ℕ) (P : CStarMatrix (Fin N) (Fin N) S) (Q : CStarMatrix (Fin N) (Fin N) B),
      0 ≤ P.map S.subtype ∧ 0 ≤ Q ∧ M 0 0 = ∑ a : Fin N, ∑ b : Fin N, P a b ⊗ₜ[ℂ] Q a b := by
  induction hM using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨p, q, P, Q, α, hP, hQ, rfl⟩; let e := finProdFinEquiv (m := p) (n := q)
    let P' : CSM (Fin (p * q)) S :=
      CStarMatrix.ofMatrix (Matrix.of fun a b ↦ P (e.symm a).1 (e.symm b).1)
    let Q' : CSM (Fin (p * q)) B := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
      (star (α (e.symm a) 0) * α (e.symm b) 0) • Q (e.symm a).2 (e.symm b).2)
    refine ⟨p * q, P', Q', CStarMatrix.submatrix_nonneg (fun a ↦ (e.symm a).1) hP, ?_, ?_⟩
    · let Qsub : CSM (Fin (p * q)) B := CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm Q).submatrix (fun a ↦ (e.symm a).2) (fun a ↦ (e.symm a).2))
      let D : CSM (Fin (p * q)) B := CStarMatrix.ofMatrix
        (Matrix.diagonal fun a : Fin (p * q) ↦ α (e.symm a) 0 • (1 : B))
      rw [show Q' = star D * Qsub * D by
        ext a b; simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, D, Qsub, Q',
          CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.submatrix_apply,
          CStarMatrix.ofMatrix_symm_apply]
        rw [Finset.sum_eq_single b (fun _ _ hd ↦ by simp [Matrix.diagonal_apply, hd]) (by simp),
          Finset.sum_eq_single a (fun _ _ hc ↦ by simp [hc]) (by simp)]
        simp only [Matrix.diagonal_apply_eq, star_smul, star_one, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]; rw [mul_smul, smul_comm]]
      exact star_left_conjugate_nonneg (CStarMatrix.submatrix_nonneg (fun a ↦ (e.symm a).2) hQ) D
    · rw [opSysTensorCongr_apply, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [P', Q', TensorProduct.tmul_smul]
  | zero =>
    exact ⟨0, 0, 0, by rw [show (0 : CSM (Fin 0) S).map S.subtype = 0 by ext; simp],
      by simp, by simp⟩
  | add _ _ _ _ h1 h2 =>
    rcases h1 with ⟨N₁, P₁, Q₁, hP₁, hQ₁, hX₁⟩; rcases h2 with ⟨N₂, P₂, Q₂, hP₂, hQ₂, hX₂⟩
    refine ⟨N₁ + N₂, blockDiagMat P₁ P₂, blockDiagMat Q₁ Q₂, ?_, blockDiagMat_nonneg hQ₁ hQ₂, ?_⟩
    · rw [show (blockDiagMat P₁ P₂).map S.subtype =
          blockDiagMat (P₁.map S.subtype) (P₂.map S.subtype) by
        ext a b; simp only [CStarMatrix.map_apply, blockDiagMat, CStarMatrix.ofMatrix_apply,
          Matrix.of_apply]; cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp]
      exact blockDiagMat_nonneg hP₁ hP₂
    · rw [CStarMatrix.add_apply, hX₁, hX₂]; symm; rw [← Equiv.sum_comp finSumFinEquiv]
      simp_rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [blockDiagMat]

end AlgMaxSum

/-! ### Section 5: Tensor-to-Lifting Bridge (Backward Direction of KPTT Theorem 8.6) -/

section TensorToLifting

private abbrev Ell2Op : Type := CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2

private abbrev BasisIdx : Type := Module.Basis.ofVectorSpaceIndex ℂ Ell2Op

private def kronEntry {K B : Type*} [CStarAlgebra K] [CStarAlgebra B] {k q : ℕ}
    (θ : K →ₗ[ℂ] CSM (Fin k) ℂ) (η : B →ₗ[ℂ] CSM (Fin q) ℂ) (i₁ j₁ : Fin k) (i₂ j₂ : Fin q) :
    (K ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
  TensorProduct.lift ({ toFun := fun T ↦ { toFun := fun b ↦ θ T i₁ j₁ * η b i₂ j₂
                                           map_add' := fun _ _ ↦ by simp [mul_add]
                                           map_smul' := fun _ _ ↦ by simp; ring }
                        map_add' := fun _ _ ↦ by ext; simp [add_mul]
                        map_smul' := fun _ _ ↦ by ext; simp; ring } : K →ₗ[ℂ] B →ₗ[ℂ] ℂ)

private def kronEval {K B : Type*} [CStarAlgebra K] [CStarAlgebra B] {k q : ℕ}
    (θ : K →ₗ[ℂ] CSM (Fin k) ℂ) (η : B →ₗ[ℂ] CSM (Fin q) ℂ) :
    (K ⊗[ℂ] B) →ₗ[ℂ] CSM (Fin k × Fin q) ℂ where
  toFun z := CStarMatrix.ofMatrix (Matrix.of fun r c ↦ kronEntry θ η r.1 c.1 r.2 c.2 z)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def kronLeftHom (k q : ℕ) : CSM (Fin k) ℂ →⋆ₙₐ[ℂ] CSM (Fin k × Fin q) ℂ where
  toFun A := CStarMatrix.ofMatrix (Matrix.of fun r c ↦ if r.2 = c.2 then A r.1 c.1 else 0)
  map_zero' := by ext; simp
  map_add' _ _ := by ext r c; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext r c; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.smul_apply]; split_ifs <;> simp
  map_mul' A B := by
    ext r c; simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases hrc : r.2 = c.2
    · simp only [hrc, ↓reduceIte]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single c.2 (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp
    · simp only [hrc, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases h1 : r.2 = j
        · simp [h1, show j ≠ c.2 from fun h ↦ hrc (h1.trans h)]
        · simp [h1]
  map_star' _ := by
    ext r c; simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hrc : r.2 = c.2 <;> simp [hrc, eq_comm]

private def kronSwapHom (k q : ℕ) : CSM (Fin q × Fin k) ℂ →⋆ₙₐ[ℂ] CSM (Fin k × Fin q) ℂ where
  toFun M := CStarMatrix.ofMatrix (Matrix.of fun r c ↦ M r.swap c.swap)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_mul' _ _ := by
    ext r c; simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    exact (Equiv.sum_comp (Equiv.prodComm (Fin k) (Fin q)) _).symm
  map_star' _ := by ext r c; simp [CStarMatrix.star_apply]

private lemma norm_kron_cstarMatrix_le {k q : ℕ} (X : CSM (Fin k) ℂ) (Y : CSM (Fin q) ℂ) :
    ‖(CStarMatrix.ofMatrix (Matrix.of fun r c : Fin k × Fin q ↦ X r.1 c.1 * Y r.2 c.2) :
      CSM (Fin k × Fin q) ℂ)‖ ≤ ‖X‖ * ‖Y‖ := by
  let fR := (kronSwapHom k q).comp (kronLeftHom q k)
  rw [show (CStarMatrix.ofMatrix (Matrix.of fun r c : Fin k × Fin q ↦ X r.1 c.1 * Y r.2 c.2) :
      CSM (Fin k × Fin q) ℂ) = kronLeftHom k q X * fR Y by
    ext r c; simp only [fR, CStarMatrix.mul_apply, kronLeftHom, kronSwapHom,
      NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_mk, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [Finset.sum_eq_single c.1 (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single r.2 (fun _ _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp]
  exact (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le _ X)
    (NonUnitalStarAlgHom.norm_apply_le _ Y) (norm_nonneg _) (norm_nonneg _))

private lemma kronEval_pos_sum_nonneg {N k q : ℕ}
    {X : CSM (Fin N) (CSM (Fin k) ℂ)} {Y : CSM (Fin N) (CSM (Fin q) ℂ)} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun r c : Fin k × Fin q ↦
      ∑ a : Fin N, ∑ b : Fin N, X a b r.1 c.1 * Y a b r.2 c.2) : CSM (Fin k × Fin q) ℂ) := by
  obtain ⟨R, hR⟩ := cstar_exists_star_mul_self_of_nonneg
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff X).mpr hX)
  obtain ⟨T, hT⟩ := cstar_exists_star_mul_self_of_nonneg
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Y).mpr hY)
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
  let coeff (uv : (Fin N × Fin k) × (Fin N × Fin q)) : ℂ :=
    ∑ bc : Fin N × (Fin k × Fin q), R uv.1 (bc.1, bc.2.1) * T uv.2 (bc.1, bc.2.2) * w bc.2
  have hX_ent (a b : Fin N) (i j : Fin k) :
      X a b i j = ∑ u : Fin N × Fin k, star (R u (a, i)) * R u (b, j) := by
    simpa [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply] using congrArg (fun M : CSM (Fin N × Fin k) ℂ ↦ M (a, i) (b, j)) hR
  have hY_ent (a b : Fin N) (i j : Fin q) :
      Y a b i j = ∑ v : Fin N × Fin q, star (T v (a, i)) * T v (b, j) := by
    simpa [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply] using congrArg (fun M : CSM (Fin N × Fin q) ℂ ↦ M (a, i) (b, j)) hT
  have h1 : (∑ uv, star (coeff uv) * coeff uv) = ∑ ar : Fin N × (Fin k × Fin q),
      ∑ bc : Fin N × (Fin k × Fin q),
        star (w ar.2) * (X ar.1 bc.1 ar.2.1 bc.2.1 * Y ar.1 bc.1 ar.2.2 bc.2.2) * w bc.2 := by
    rw [show (∑ uv, star (coeff uv) * coeff uv) = ∑ uv : (Fin N × Fin k) × (Fin N × Fin q),
        ∑ ar : Fin N × (Fin k × Fin q), ∑ bc : Fin N × (Fin k × Fin q),
          star (w ar.2) * (star (R uv.1 (ar.1, ar.2.1)) * R uv.1 (bc.1, bc.2.1) *
            (star (T uv.2 (ar.1, ar.2.2)) * T uv.2 (bc.1, bc.2.2))) * w bc.2 from
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [coeff, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, sum_swap12]
    refine Finset.sum_congr rfl fun ar _ ↦ Finset.sum_congr rfl fun bc _ ↦ ?_
    rw [hX_ent, hY_ent, Fintype.sum_prod_type]; simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [show (∑ r : Fin k × Fin q, ∑ c : Fin k × Fin q,
        star (w r) * (∑ a : Fin N, ∑ b : Fin N, X a b r.1 c.1 * Y a b r.2 c.2) * w c) =
      ∑ uv : (Fin N × Fin k) × (Fin N × Fin q), star (coeff uv) * coeff uv by
    rw [h1]; symm
    have hsp : (∑ ar : Fin N × (Fin k × Fin q), ∑ bc : Fin N × (Fin k × Fin q),
          star (w ar.2) * (X ar.1 bc.1 ar.2.1 bc.2.1 * Y ar.1 bc.1 ar.2.2 bc.2.2) * w bc.2) =
        ∑ a : Fin N, ∑ r : Fin k × Fin q, ∑ b : Fin N, ∑ c : Fin k × Fin q,
          star (w r) * (X a b r.1 c.1 * Y a b r.2 c.2) * w c := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [hsp, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum, Finset.sum_mul]]
  exact Finset.sum_nonneg fun uv _ ↦ star_mul_self_nonneg (coeff uv)

private lemma exists_tensor_ker_decomp {K B C : Type*}
    [AddCommGroup K] [Module ℂ K] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (f : B →ₗ[ℂ] C) {z : K ⊗[ℂ] B} (hz : TensorProduct.map LinearMap.id f z = 0) :
    ∃ (J : Finset (Module.Basis.ofVectorSpaceIndex ℂ K))
      (a : Module.Basis.ofVectorSpaceIndex ℂ K → B),
      z = ∑ j ∈ J, (Module.Basis.ofVectorSpace ℂ K) j ⊗ₜ[ℂ] a j ∧ ∀ j ∈ J, f (a j) = 0 := by
  classical
  let bK := Module.Basis.ofVectorSpace ℂ K; obtain ⟨U, hU⟩ := TensorProduct.exists_finset z
  let J := U.biUnion fun p ↦ (bK.repr p.1).support
  let a (j : Module.Basis.ofVectorSpaceIndex ℂ K) : B := ∑ p ∈ U, (bK.repr p.1 j) • p.2
  have hz_eq : z = ∑ j ∈ J, bK j ⊗ₜ[ℂ] a j := by
    rw [hU, Finset.sum_congr rfl fun p hp ↦ show p.1 ⊗ₜ[ℂ] p.2 =
        ∑ j ∈ J, bK j ⊗ₜ[ℂ] ((bK.repr p.1 j) • p.2) by
      conv_lhs => rw [show p.1 = ∑ j ∈ J, (bK.repr p.1 j) • bK j by
        conv_lhs => rw [← bK.linearCombination_repr p.1]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_subset (fun j hj ↦ Finset.mem_biUnion.mpr ⟨p, hp, hj⟩) fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.smul_tmul _ _ _,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.tmul_sum _ _ _).symm
  refine ⟨J, a, hz_eq, fun j hj ↦ ?_⟩
  let evalCoord : (K ⊗[ℂ] C) →ₗ[ℂ] C := TensorProduct.lift
    ({ toFun := fun T ↦ (bK.coord j T) • LinearMap.id
       map_add' := fun _ _ ↦ by ext; simp [add_smul]
       map_smul' := fun _ _ ↦ by ext; simp [mul_smul] } : K →ₗ[ℂ] C →ₗ[ℂ] C)
  have h0 : evalCoord (TensorProduct.map LinearMap.id f z) = 0 := by rw [hz, map_zero]
  rw [hz_eq, map_sum, map_sum, Finset.sum_eq_single j (fun l _ hlj ↦ by
      change (bK.coord j (bK l)) • f (a l) = 0
      rw [bK.coord_apply, bK.repr_self, Finsupp.single_eq_of_ne (Ne.symm hlj), zero_smul])
    (fun hj' ↦ absurd hj hj')] at h0
  change (bK.coord j (bK j)) • f (a j) = 0 at h0
  rwa [bK.coord_apply, bK.repr_self, Finsupp.single_eq_same, one_smul] at h0

section LiftBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)

private lemma exists_pos_cstarMatrix_lift (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {N : ℕ} {M : CSM (Fin N) (B ⧸ I)}
    (hM : 0 ≤ M) :
    ∃ W : CSM (Fin N) B, 0 ≤ W ∧ W.map (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) = M := by
  obtain ⟨R₀, hR₀⟩ := cstar_exists_star_mul_self_of_nonneg hM
  choose r hr using fun a b ↦ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (R₀ a b)
  let R : CSM (Fin N) B := CStarMatrix.ofMatrix (Matrix.of r)
  refine ⟨star R * R, star_mul_self_nonneg R, by
    ext a b; rw [hR₀]; simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, R, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_mul,
      map_star, hr]⟩

omit [PartialOrder B] [StarOrderedRing B] in
private lemma exists_star_linear_lift (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ) :
    ∃ ψ₀ : S →ₗ[ℂ] B,
      (∀ x : S, ψ₀ ⟨star (x : A), hS.star_mem x.2⟩ = star (ψ₀ x)) ∧
      (∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ₀ x) = φ x) := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I; let b := Module.finBasis ℂ S
  choose y hy using fun i ↦ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (φ (b i))
  let ψ₁ : S →ₗ[ℂ] B := b.constr ℂ y
  have hπψ₁ (x : S) : π (ψ₁ x) = φ x := congrArg (fun f : S →ₗ[ℂ] (B ⧸ I) ↦ f x)
    (b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ψ₁, Module.Basis.constr_basis]
      exact hy i : π.toLinearMap.comp ψ₁ = φ)
  let ψ₀ : S →ₗ[ℂ] B :=
    { toFun x := (2⁻¹ : ℂ) • (ψ₁ x + star (ψ₁ ⟨star (x : A), hS.star_mem x.2⟩))
      map_add' x z := by
        rw [show (⟨star ((x + z : S) : A), hS.star_mem (x + z).2⟩ : S) =
          ⟨star (x : A), hS.star_mem x.2⟩ + ⟨star (z : A), hS.star_mem z.2⟩ by ext; simp,
          map_add, map_add, star_add, smul_add]; simp only [smul_add]; abel
      map_smul' c x := by
        rw [show (⟨star ((c • x : S) : A), hS.star_mem (c • x).2⟩ : S) =
          star c • ⟨star (x : A), hS.star_mem x.2⟩ by ext; simp,
          map_smul, map_smul, star_smul, star_star, ← smul_add, smul_comm]; rfl }
  refine ⟨ψ₀, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (2⁻¹ : ℂ) • (ψ₁ ⟨star (x : A), _⟩ + star (ψ₁ ⟨star (star (x : A)), _⟩)) =
      star ((2⁻¹ : ℂ) • (ψ₁ x + star (ψ₁ ⟨star (x : A), _⟩)))
    rw [show (⟨star (star (x : A)), hS.star_mem (hS.star_mem x.2)⟩ : S) = x by ext; simp,
      star_smul, star_add, star_star, show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by norm_num, add_comm]
  · change π ((2⁻¹ : ℂ) • (ψ₁ x + star (ψ₁ ⟨star (x : A), hS.star_mem x.2⟩))) = φ x
    have hstar : φ ⟨star (x : A), hS.star_mem x.2⟩ = star (φ x) := hφ.map_star x.2
    rw [map_smul, map_add, map_star, hπψ₁ x, hπψ₁ ⟨star (x : A), hS.star_mem x.2⟩,
      hstar, star_star, Algebra.smul_def, show φ x + φ x = algebraMap ℂ (B ⧸ I) 2 * φ x by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, add_mul, one_mul],
      ← mul_assoc, ← map_mul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, map_one, one_mul]

private lemma canonicalTensor_mem_minCone (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] Ell2Op)
    (hι_cp : ∀ (k : ℕ) (Φ : CSM (Fin k) (S →ₗ[ℂ] ℂ)),
      PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι) :
    let b := Module.finBasis ℂ S
    (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦
      ∑ i : Fin (Module.finrank ℂ S), b i ⊗ₜ[ℂ] ι (b.dualBasis i))) ∈
      OpSysTensorMinCone S hS Ell2Op 1 := by
  intro b p q α β hα _
  let Φα : CSM (Fin p) (S →ₗ[ℂ] ℂ) := CStarMatrix.ofMatrix (Matrix.of fun i₁ j₁ ↦
    { toFun := fun s ↦ α s i₁ j₁, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp })
  have hblk := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
    (β.map_cstarMatrix_nonneg (Φα.map ι) ((hι_cp p Φα).mp (by
      rw [show dualEvalMat Φα = α by ext; rfl]; exact hα.2)))
  have hdual_sum (i₁ j₁ : Fin p) :
      (∑ m : Fin (Module.finrank ℂ S), α (b m) i₁ j₁ • b.dualBasis m) = Φα i₁ j₁ :=
    b.ext fun m ↦ by
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.dualBasis_apply_self]
      rw [Finset.sum_eq_single m (fun _ _ hrm ↦ by simp [Ne.symm hrm]) (by simp)]; simp [Φα]
  rw [show opSysTensorKronEval α β.toLinearMap (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦
        ∑ i : Fin (Module.finrank ℂ S), b i ⊗ₜ[ℂ] ι (b.dualBasis i))) =
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv ((Φα.map ι).map β))).submatrix Prod.snd Prod.snd) by
    ext r c; simp only [opSysTensorKronEval_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      map_sum, opSysTensorKronEntry_tmul, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply]
    change (∑ m, α (b m) r.2.1 c.2.1 * β (ι (b.dualBasis m)) r.2.2 c.2.2) = _
    rw [show (∑ m, α (b m) r.2.1 c.2.1 * β (ι (b.dualBasis m)) r.2.2 c.2.2) =
        β (ι (∑ m, α (b m) r.2.1 c.2.1 • b.dualBasis m)) r.2.2 c.2.2 by
      simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul],
      hdual_sum r.2.1 c.2.1]]
  exact CStarMatrix.submatrix_nonneg Prod.snd hblk

private lemma approx_cp_lift_kron_step (ω : S →ₗ[ℂ] ℂ) (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] Ell2Op) {ε : ℝ}
    (hε : 0 < ε) {N k q : ℕ} (Q : CSM (Fin N) Ell2Op) (hQ_nn : 0 ≤ Q) (W : CSM (Fin N) B)
    (hW_nn : 0 ≤ W) (ψ₀ : S →ₗ[ℂ] B) (e : B) (h1e_sa : IsSelfAdjoint ((1 : B) - e))
    (h1e_norm : ‖(1 : B) - e‖ ≤ 1) (ψε : S →ₗ[ℂ] B)
    (hψε_eq : ∀ s : S, ψε s = (1 - e) * ψ₀ s * (1 - e) + (ε : ℂ) • (ω s • ((1 - e) * (1 - e) + 1)))
    (hψε_star : ∀ s : S, ψε ⟨star (s : A), hS.star_mem s.2⟩ = star (ψε s))
    (J : Finset BasisIdx) (a : BasisIdx → B)
    (hRten_eq : (∑ p : Fin N, ∑ s : Fin N, Q p s ⊗ₜ[ℂ] W p s) -
      ((∑ i : Fin (Module.finrank ℂ S),
          ι ((Module.finBasis ℂ S).dualBasis i) ⊗ₜ[ℂ] ψ₀ ((Module.finBasis ℂ S) i)) +
        (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))) =
      ∑ j ∈ J, (Module.Basis.ofVectorSpace ℂ Ell2Op) j ⊗ₜ[ℂ] a j)
    (ha_small : ∀ j ∈ J,
      ‖(1 - e) * a j‖ < ε / (1 + ∑ l ∈ J, ‖(Module.Basis.ofVectorSpace ℂ Ell2Op) l‖))
    (M' : CSM (Fin k) S) (hM'_nn : 0 ≤ M'.map S.subtype) (hM'_ω : M'.map ω = 1)
    (θext : Ell2Op →CP CSM (Fin k) ℂ) (hθext_ι : ∀ f : S →ₗ[ℂ] ℂ, θext (ι f) = M'.map f)
    (hθext_1 : θext 1 = 1) (η : B →CP CSM (Fin q) ℂ) (hη1 : η 1 = 1) : 0 ≤ (M'.map ψε).map η := by
  let b := Module.finBasis ℂ S; let d := Module.finrank ℂ S; let bDual := b.dualBasis
  let bK := Module.Basis.ofVectorSpace ℂ Ell2Op; let denom : ℝ := 1 + ∑ l ∈ J, ‖bK l‖
  have hdenom_pos : 0 < denom := by
    linarith [Finset.sum_nonneg (s := J) fun j _ ↦ norm_nonneg (bK j)]
  let Γe : B →CP B := CompletelyPositiveMap.conj ((1 : B) - e)
  have hΓe (x : B) : Γe x = (1 - e) * x * (1 - e) := by
    rw [CompletelyPositiveMap.conj_apply, h1e_sa.star_eq]
  let Z : Ell2Op ⊗[ℂ] B := ∑ p : Fin N, ∑ s : Fin N, Q p s ⊗ₜ[ℂ] W p s
  let v : Ell2Op ⊗[ℂ] B :=
    (∑ i : Fin d, ι (bDual i) ⊗ₜ[ℂ] ψ₀ (b i)) + (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))
  let idΓ := TensorProduct.map (LinearMap.id : Ell2Op →ₗ[ℂ] Ell2Op) Γe.toLinearMap
  let ke := kronEval θext.toLinearMap η.toLinearMap
  have h11 : ke ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B)) = 1 := by
    ext r c; change θext 1 r.1 c.1 * η 1 r.2 c.2 = (1 : CSM (Fin k × Fin q) ℂ) r c
    rw [hθext_1, hη1]; simp only [CStarMatrix.one_apply, Prod.ext_iff]
    by_cases h1 : r.1 = c.1 <;> by_cases h2 : r.2 = c.2 <;> simp [h1, h2]
  have hA_nn : 0 ≤ ke (idΓ Z) := by
    rw [show ke (idΓ Z) = CStarMatrix.ofMatrix (Matrix.of fun r c : Fin k × Fin q ↦
        ∑ p : Fin N, ∑ s : Fin N, (Q.map θext) p s r.1 c.1 * ((W.map Γe).map η) p s r.2 c.2) by
      refine CStarMatrix.ext fun r c ↦ ?_
      change kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2 (idΓ Z) = _
      simp only [Z, idΓ, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.map_apply]; rfl]
    exact kronEval_pos_sum_nonneg (θext.map_cstarMatrix_nonneg Q hQ_nn)
      (η.map_cstarMatrix_nonneg (W.map Γe) (Γe.map_cstarMatrix_nonneg W hW_nn))
  have hB_eq : ke (idΓ v + (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))) =
      CStarMatrix.blockNonUnitalStarAlgEquiv ((M'.map ψε).map η) := by
    refine CStarMatrix.ext fun r c ↦ ?_
    change kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2
      (idΓ v + (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))) = η (ψε (M' r.1 c.1)) r.2 c.2
    have h1 : kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2
          (∑ i : Fin d, ι (bDual i) ⊗ₜ[ℂ] Γe (ψ₀ (b i))) =
        η ((1 - e) * ψ₀ (M' r.1 c.1) * (1 - e)) r.2 c.2 := by
      rw [map_sum]; simp_rw [show ∀ i : Fin d,
        kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2
          (ι (bDual i) ⊗ₜ[ℂ] Γe (ψ₀ (b i))) =
            bDual i (M' r.1 c.1) * η ((1 - e) * ψ₀ (b i) * (1 - e))
          r.2 c.2 from fun i ↦ by
        change θext (ι (bDual i)) r.1 c.1 * η (Γe (ψ₀ (b i))) r.2 c.2 = _
        rw [hθext_ι (bDual i), hΓe]; rfl]
      rw [show (∑ i : Fin d, bDual i (M' r.1 c.1) * η ((1 - e) * ψ₀ (b i) * (1 - e)) r.2 c.2) =
          η ((1 - e) * ψ₀ (∑ i : Fin d, bDual i (M' r.1 c.1) • b i) * (1 - e)) r.2 c.2 by
        simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
          smul_mul_assoc, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]]
      simp [bDual]
    rw [show idΓ v = (∑ i : Fin d, ι (bDual i) ⊗ₜ[ℂ] Γe (ψ₀ (b i))) +
        (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] Γe 1) by
      simp only [idΓ, v, map_add, map_sum, map_smul, TensorProduct.map_tmul,
        LinearMap.id_apply]; rfl,
      map_add, map_add, map_smul, map_smul, h1, hψε_eq (M' r.1 c.1),
      show kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2 ((1 : Ell2Op) ⊗ₜ[ℂ] Γe 1) =
        ω (M' r.1 c.1) * η ((1 - e) * (1 - e)) r.2 c.2 by
          change θext 1 r.1 c.1 * η (Γe 1) r.2 c.2 = _; rw [hθext_1, ← hM'_ω, hΓe, mul_one]; rfl,
      show kronEntry θext.toLinearMap η.toLinearMap r.1 c.1 r.2 c.2 ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B)) =
        ω (M' r.1 c.1) * η 1 r.2 c.2 by
          change θext 1 r.1 c.1 * η 1 r.2 c.2 = _; rw [hθext_1, ← hM'_ω]; rfl]
    simp only [map_add, map_smul, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]; ring
  let Emat := ke (idΓ (Z - v))
  have hEmat_sa : IsSelfAdjoint Emat := by
    have hB_sa : IsSelfAdjoint (CStarMatrix.blockNonUnitalStarAlgEquiv ((M'.map ψε).map η)) := by
      have hM'_sa (i j : Fin k) : M' j i = ⟨star ((M' i j : S) : A), hS.star_mem (M' i j).2⟩ :=
        Subtype.ext (by simpa [CStarMatrix.star_apply] using (congrArg
          (fun X : CSM (Fin k) A ↦ X j i) (IsSelfAdjoint.of_nonneg hM'_nn).star_eq).symm)
      have hη_star (y : B) : η (star y) = star (η y) := map_star_of_positive (S :=
        (⊤ : Submodule ℂ B))
        ⟨Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩
        (η.toLinearMap.comp (⊤ : Submodule ℂ B).subtype) (fun z hz ↦ by
          obtain ⟨u, hu⟩ := cstar_exists_star_mul_self_of_nonneg hz
          let U : CSM (Fin 1) B := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ u)
          exact CStarMatrix.diag_nonneg_of_nonneg (η.map_cstarMatrix_nonneg _ ((show
            CStarMatrix.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (z : B)) = star U * U by
            refine CStarMatrix.ext fun a b ↦ ?_; fin_cases a; fin_cases b
            simp [U, CStarMatrix.mul_apply, CStarMatrix.star_apply, hu]) ▸
            star_mul_self_nonneg U)) 0) (Submodule.mem_top (x := y))
      refine CStarMatrix.ext fun r c ↦ ?_
      simp only [CStarMatrix.star_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
        CStarMatrix.map_apply]
      have h1 := congrArg (fun X : CSM (Fin q) ℂ ↦ X r.2 c.2) (hη_star (ψε (M' c.1 r.1))).symm
      simp only [CStarMatrix.star_apply] at h1; rw [h1, ← hψε_star (M' c.1 r.1), ← hM'_sa c.1 r.1]
    rw [show Emat = ke (idΓ Z) - (ke (idΓ v + (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))) -
        (ε : ℂ) • (1 : CSM (Fin k × Fin q) ℂ)) by
          rw [map_add, map_smul, h11, add_sub_cancel_right, ← map_sub, ← map_sub], hB_eq]
    exact (IsSelfAdjoint.of_nonneg hA_nn).sub (hB_sa.sub (by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]))
  have hEmat_norm : ‖Emat‖ ≤ ε := by
    rw [show Emat = ∑ j ∈ J, ke (bK j ⊗ₜ[ℂ] Γe (a j)) by
      dsimp only [Emat]; rw [show Z - v =
        ∑ j ∈ J, bK j ⊗ₜ[ℂ] a j from hRten_eq, map_sum, map_sum]; rfl]
    calc ‖∑ j ∈ J, ke (bK j ⊗ₜ[ℂ] Γe (a j))‖
        ≤ ∑ j ∈ J, ‖ke (bK j ⊗ₜ[ℂ] Γe (a j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ J, ‖bK j‖ * (ε / denom) := Finset.sum_le_sum fun j hj ↦
          (norm_kron_cstarMatrix_le _ _).trans (mul_le_mul
            ((θext.norm_apply_le _).trans ((mul_le_mul_of_nonneg_right
              (hθext_1.symm ▸ CStarRing.norm_one_le) (norm_nonneg _)).trans_eq (one_mul _)))
            (calc ‖η (Γe (a j))‖ ≤ ‖η 1‖ * ‖Γe (a j)‖ := η.norm_apply_le _
              _ ≤ 1 * (‖(1 - e) * a j‖ * ‖1 - e‖) := mul_le_mul (hη1.symm ▸ CStarRing.norm_one_le)
                  (hΓe (a j) ▸ norm_mul_le _ _) (norm_nonneg _) zero_le_one
              _ ≤ 1 * ((ε / denom) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul
                  (ha_small j hj).le h1e_norm (norm_nonneg _)
                    (div_pos hε hdenom_pos).le) zero_le_one
              _ = ε / denom := by ring) (norm_nonneg _) (norm_nonneg _))
      _ = (∑ j ∈ J, ‖bK j‖) * (ε / denom) := (Finset.sum_mul _ _ _).symm
      _ ≤ denom * (ε / denom) := mul_le_mul_of_nonneg_right (by dsimp only [denom]; linarith)
          (div_pos hε hdenom_pos).le
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    show CStarMatrix.blockNonUnitalStarAlgEquiv ((M'.map ψε).map η) =
      ke (idΓ Z) + ((ε : ℂ) • (1 : CSM (Fin k × Fin q) ℂ) - Emat) by
        rw [← hB_eq, map_add, map_smul, h11]; dsimp only [Emat]; rw [map_sub, map_sub]; abel]
  exact add_nonneg hA_nn (cstar_le_smul_one_of_sa_norm_le hEmat_sa hEmat_norm)

end LiftBridge

/-- **Approximate CP lifting from min–max tensor equality on $\mathcal{B}(\ell^2)$** (proved under
standard Lean axioms): given a finite-dimensional operator system `S ≤ A` satisfying
$S \otimes_{\min} \mathcal{B}(\ell^2) = S \otimes_{\max} \mathcal{B}(\ell^2)$, a faithful
state `ω` and dual-system complete order embedding `ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] ℬ(ℓ²)` with `ι ω = 1`,
every UCP map `φ : S →ₗ[ℂ] B ⧸ I` admits for every `ε > 0` a completely positive lift
`ψε : S →ₗ[ℂ] B` with exact quotient image `π (ψε s) = φ s + (2 * ε) • (ω s • 1)`. -/
theorem exists_approx_cp_lift_of_isMinMaxTensorEq_ell2.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hEq : S.IsMinMaxTensorEq hS (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ)
    (ω : S →ₗ[ℂ] ℂ) (hω1 : ω ⟨1, hS.one_mem⟩ = 1) (hω_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x)
    (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (hι_inj : Function.Injective ι) (hιω : ι ω = 1)
    (hι_star : ∀ f : S →ₗ[ℂ] ℂ, star (ι f) = ι (dualStarLin S hS f))
    (hι_cp : ∀ (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)),
      PaperLib.Submodule.IsCompletelyPositiveOn S (dualEvalMat Φ) ↔ 0 ≤ Φ.map ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψε : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψε ∧
      ∀ s : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψε s) =
        φ s + ((2 * ε : ℝ) : ℂ) • (ω s • (1 : B ⧸ I)) := by
  classical
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I; have hφ1 : φ ⟨1, hS.one_mem⟩ = 1 := hφ.1
  let b := Module.finBasis ℂ S; let d := Module.finrank ℂ S; let bDual := b.dualBasis
  let u : S ⊗[ℂ] Ell2Op := ∑ i : Fin d, b i ⊗ₜ[ℂ] ι (bDual i)
  obtain ⟨N, P, Q, hP_nn, hQ_nn, hPQ_eq⟩ := exists_matrix_sum_of_mem_opSysTensorAlgMaxCone_one
    ((hEq 1 ▸ canonicalTensor_mem_minCone S hS ι hι_cp) ε hε)
  have hu_eq : u + (ε : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : Ell2Op)) =
      ∑ a : Fin N, ∑ b : Fin N, P a b ⊗ₜ[ℂ] Q a b := by
    rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, opSysTensorUnit_apply] at hPQ_eq
    simpa [u, b, bDual] using hPQ_eq
  obtain ⟨W, hW_nn, hW_lift⟩ := exists_pos_cstarMatrix_lift I (hφ.2 N P hP_nn)
  obtain ⟨ψ₀, hψ₀_star, hψ₀_lift⟩ := exists_star_linear_lift S hS I φ hφ
  let Z : Ell2Op ⊗[ℂ] B := ∑ a : Fin N, ∑ b : Fin N, Q a b ⊗ₜ[ℂ] W a b
  let v : Ell2Op ⊗[ℂ] B :=
    (∑ i : Fin d, ι (bDual i) ⊗ₜ[ℂ] ψ₀ (b i)) + (ε : ℂ) • ((1 : Ell2Op) ⊗ₜ[ℂ] (1 : B))
  have hRten_ker : TensorProduct.map LinearMap.id π.toLinearMap (Z - v) = 0 := by
    let sw := (TensorProduct.map LinearMap.id φ).comp (TensorProduct.comm ℂ S Ell2Op).toLinearMap
    have hZ : TensorProduct.map LinearMap.id π.toLinearMap Z =
        sw (∑ a : Fin N, ∑ b : Fin N, P a b ⊗ₜ[ℂ] Q a b) := by
      simp only [Z, sw, map_sum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg (Q a b ⊗ₜ[ℂ] ·)
        (congrArg (fun M : CSM (Fin N) (B ⧸ I) ↦ M a b) hW_lift)
    have hv : TensorProduct.map LinearMap.id π.toLinearMap v =
        sw (u + (ε : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : Ell2Op))) := by
      simp only [v, u, sw, map_add, map_sum, map_smul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one, hφ1]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ congrArg (ι (bDual i) ⊗ₜ[ℂ] ·) (hψ₀_lift (b i))
    rw [map_sub]; exact sub_eq_zero.mpr (hZ.trans ((congrArg sw hu_eq).symm.trans hv.symm))
  obtain ⟨J, a, hRten_eq, ha_ker⟩ := exists_tensor_ker_decomp π.toLinearMap hRten_ker
  have ha_mem (j : BasisIdx) (hj : j ∈ J) : a j ∈ I := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
    (by rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]; exact ha_ker j hj)
  let bK := Module.Basis.ofVectorSpace ℂ Ell2Op; let denom : ℝ := 1 + ∑ j ∈ J, ‖bK j‖
  have hdenom_pos : 0 < denom := by
    linarith [Finset.sum_nonneg (s := J) fun j _ ↦ norm_nonneg (bK j)]
  let F_I : Finset I := J.attach.image fun j ↦ ⟨a j.1, ha_mem j.1 j.2⟩
  obtain ⟨e, heI, he0, he1, he_approx, -, -⟩ :=
    TwoSidedIdeal.exists_quasicentral_approxUnit (I := I) ∅ F_I (div_pos hε hdenom_pos)
  have h1e_nn : 0 ≤ (1 : B) - e := sub_nonneg.mpr he1
  have h1e_sa : IsSelfAdjoint ((1 : B) - e) := IsSelfAdjoint.of_nonneg h1e_nn
  have h1e_norm : ‖(1 : B) - e‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self 1 he0) h1e_nn).trans
      CStarRing.norm_one_le
  let ψε : S →ₗ[ℂ] B := (CompletelyPositiveMap.conj ((1 : B) - e)).toLinearMap.comp ψ₀ +
    (ε : ℂ) • LinearMap.smulRight ω ((1 - e) * (1 - e) + 1)
  have hψε_eq (s : S) :
      ψε s = (1 - e) * ψ₀ s * (1 - e) + (ε : ℂ) • (ω s • ((1 - e) * (1 - e) + 1)) := by
    change star (1 - e) * ψ₀ s * (1 - e) + (ε : ℂ) • (ω s • ((1 - e) * (1 - e) + 1)) = _
    rw [h1e_sa.star_eq]
  have hω_cp := map_cstarMatrix_nonneg_of_pos_func hS ω hω_pos
  have hψε_star (s : S) : ψε ⟨star (s : A), hS.star_mem s.2⟩ = star (ψε s) := by
    rw [hψε_eq, hψε_eq, hψ₀_star s, map_star_of_positive hS ω hω_pos s.2, star_add, star_mul,
      star_mul, h1e_sa.star_eq, star_smul, star_smul, star_add, star_mul, h1e_sa.star_eq,
      star_one, Complex.star_def, Complex.conj_ofReal, mul_assoc]
  refine ⟨ψε, fun k M hM ↦ ?_, fun s ↦ ?_⟩
  · let T : Submodule ℂ Ell2Op := LinearMap.range ι
    have hT_sys : PaperLib.Submodule.IsOperatorSystem T :=
      ⟨⟨ω, hιω⟩, by rintro _ ⟨f, rfl⟩; exact ⟨dualStarLin S hS f, (hι_star f).symm⟩⟩
    let eι : (S →ₗ[ℂ] ℂ) ≃ₗ[ℂ] T := LinearEquiv.ofInjective ι hι_inj
    refine cstarMatrix_nonneg_of_forall_ucp_cstarMatrix (M.map ψε) fun q η hη1 ↦
      nonneg_of_forall_add_pos_smul (y := (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦
        (⟨1, hS.one_mem⟩ : S))).map (η.toLinearMap.comp ψε)) fun t ht ↦ ?_
    obtain ⟨M', St, hM'_nn, hM'_ω, hSt_sa, hcongr⟩ :=
      exists_normalized_shift_congr hS hω1 hω_cp M hM ht
    let Mt : CSM (Fin k) S := shiftDiag hS M t
    rw [show (M.map ψε).map η + (t : ℂ) • (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦
        (⟨1, hS.one_mem⟩ : S))).map (η.toLinearMap.comp ψε) = (Mt.map ψε).map η by
      rw [show (M.map ψε).map η = M.map (η.toLinearMap.comp ψε) by ext; rfl,
        show (Mt.map ψε).map η = Mt.map (η.toLinearMap.comp ψε) by ext; rfl,
        shiftDiag_map hS (η.toLinearMap.comp ψε) M t]]
    let θ : T →ₗ[ℂ] CSM (Fin k) ℂ :=
      { toFun := fun y ↦ M'.map (eι.symm y), map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    obtain ⟨θext, hθext_eq⟩ := PaperLib.Submodule.exists_cp_extension_cstarMatrix T hT_sys k θ
      fun m Nmat hNmat ↦ by
        let Φ : CSM (Fin m) (S →ₗ[ℂ] ℂ) := Nmat.map eι.symm
        rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
        exact CStarMatrix.submatrix_nonneg Prod.swap
          ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (((hι_cp m Φ).mpr
            ((CStarMatrix.ext fun i j ↦ congrArg Subtype.val
              (eι.apply_symm_apply (Nmat i j)) : Φ.map ι = Nmat.map T.subtype) ▸ hNmat))
            k M' hM'_nn))
    have hθext_ι (f : S →ₗ[ℂ] ℂ) : θext (ι f) = M'.map f := by
      have h := hθext_eq (eι f)
      change θext (ι f) = M'.map (eι.symm (eι f)) at h; rwa [eι.symm_apply_apply] at h
    have hM'_pos := approx_cp_lift_kron_step S hS ω ι hε Q hQ_nn W hW_nn ψ₀ e h1e_sa h1e_norm ψε
      hψε_eq hψε_star J a hRten_eq (fun j hj ↦ he_approx ⟨a j, ha_mem j hj⟩
        (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩)) M' hM'_nn hM'_ω θext hθext_ι
      (by rw [← hιω, hθext_ι ω, hM'_ω]) η hη1
    rw [show (Mt.map ψε).map η = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
        ∑ p : Fin k, ∑ s : Fin k, (St i p * St s j) • ((M'.map ψε).map η) p s) by
      refine CStarMatrix.ext fun i j ↦ ?_; change η (ψε (Mt i j)) = _; dsimp only [Mt]
      rw [← hcongr i j]; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        CStarMatrix.map_apply, map_sum, map_smul]]
    exact cstarMatrix_scalarCongr_nonneg hSt_sa hM'_pos
  · have hπ1e : π (1 - e) = 1 := by
      rw [map_sub, map_one, show π e = 0 by
        change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I e = 0
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
        exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr heI, sub_zero]
    rw [hψε_eq s, map_add, map_mul, map_mul, hπ1e, one_mul, mul_one, hψ₀_lift s, map_smul,
      map_smul, map_add, map_mul, hπ1e, map_one, one_mul,
      show (1 : B ⧸ I) + 1 = algebraMap ℂ (B ⧸ I) 2 by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]
    simp only [Algebra.smul_def, mul_one, ← mul_assoc, ← map_mul]
    congr 2; push_cast; ring

end TensorToLifting

end PaperLib.Submodule
