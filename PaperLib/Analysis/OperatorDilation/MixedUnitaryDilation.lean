/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.AndoDilation
public import PaperLib.Analysis.OperatorDilation.CommutingExtension
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Analysis.CStarAlgebra.Irreducible
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.WittstockExtension
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Simultaneous Commuting Unitary Dilation of Two Contractions and an Isometry

This module proves that any pairwise commuting triple `(T₁, T₂, V₃)` on a complex Hilbert space
`H : Type u` consisting of two contractions `‖T₁‖ ≤ 1`, `‖T₂‖ ≤ 1` and one isometry `Isometry V₃`
admits a simultaneous commuting unitary dilation `(U₁, U₂, U₃)` on a complex Hilbert space
`K : Type u`. The proof combines commuting unitary extension of `V₃`, Fuglede's theorem,
pure-state irreducible GNS representations, Schur's lemma, matrix-unit decomposition, Ando's
bidisc inequality, Wittstock's complete contraction extension theorem, and Stinespring's
dilation theorem.

## Main declarations

* `OperatorDilation.exists_commuting_unitary_dilation_two_contractions_isometry`: simultaneous
  commuting unitary dilation of two commuting contractions and one commuting isometry.
* `OperatorDilation.exists_commuting_unitary_dilation_two_contractions_isometry_witness`: concrete
  non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap WeakDual
open scoped InnerProductSpace InnerProduct CStarAlgebra ComplexOrder ENNReal Matrix

namespace OperatorDilation

universe u v

private lemma continuous_mvPolynomial_eval_fin' {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simpa using continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

private lemma isMulCommutative_cstarAdjoin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i) :
    IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure := by
  let _ : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range N)) :=
    CStarAlgebra.isMulCommutative_adjoin (by rintro _ ⟨i, rfl⟩; exact hnorm i)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)
  infer_instance

private noncomputable def linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩

private lemma coe_linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    (linearIsometryEquivOfUnitary u hu : K →L[ℂ] K) = u :=
  ContinuousLinearMap.ext fun x ↦ by
    let u_isom : K →ₗᵢ[ℂ] K := ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    have hsurj : Function.Surjective u_isom :=
      fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩
    change (LinearIsometryEquiv.ofSurjective u_isom hsurj) x = u x
    exact congr_fun (LinearIsometryEquiv.coe_ofSurjective u_isom hsurj) x

private lemma linearIsometryEquiv_mem_unitary' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have hadj : adjoint (U : K →L[ℂ] K) = (U.symm : K →L[ℂ] K) :=
    ((eq_adjoint_iff (U.symm : K →L[ℂ] K) (U : K →L[ℂ] K)).mpr fun _ _ ↦
      ((U.inner_map_map _ _).symm.trans (by simp))).symm
  rw [Unitary.mem_iff]
  change adjoint (U : K →L[ℂ] K) * U = 1 ∧ (U : K →L[ℂ] K) * adjoint (U : K →L[ℂ] K) = 1
  rw [hadj]; constructor <;> ext x <;> simp
/-! ### Section 4: Commuting Unitary Dilation of Two Contractions and One Isometry -/

section TwoContractionsIsometry

private noncomputable def torusPolyAlgHom :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] C(Fin 3 → Circle, ℂ) where
  toFun p := ⟨fun z ↦ MvPolynomial.eval (fun i ↦ (z i : ℂ)) p,
    (continuous_mvPolynomial_eval_fin' p).comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩
  map_one' := ContinuousMap.ext fun z ↦ map_one (MvPolynomial.eval fun i ↦ (z i : ℂ))
  map_mul' p q := ContinuousMap.ext fun z ↦ map_mul (MvPolynomial.eval fun i ↦ (z i : ℂ)) p q
  map_zero' := ContinuousMap.ext fun z ↦ map_zero (MvPolynomial.eval fun i ↦ (z i : ℂ))
  map_add' p q := ContinuousMap.ext fun z ↦ map_add (MvPolynomial.eval fun i ↦ (z i : ℂ)) p q
  commutes' c := ContinuousMap.ext fun _ ↦ by
    change MvPolynomial.eval _ (MvPolynomial.C c) = c; simp

private lemma torusPolyAlgHom_apply (p : MvPolynomial (Fin 3) ℂ) (z : Fin 3 → Circle) :
    torusPolyAlgHom p z = MvPolynomial.eval (fun i ↦ (z i : ℂ)) p := rfl

private noncomputable def cstarMatrixToContinuousMap {Ω : Type*} [TopologicalSpace Ω] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) C(Ω, ℂ) →⋆ₐ[ℂ] C(Ω, CStarMatrix (Fin k) (Fin k) ℂ) where
  toFun M := ⟨fun x ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ M i j x),
    (continuous_pi fun i ↦ continuous_pi fun j ↦ (M i j).continuous :
      Continuous fun x ↦ (Matrix.of fun i j : Fin k ↦ M i j x))⟩
  map_one' := ContinuousMap.ext fun _ ↦ by
    ext i j; by_cases hij : i = j <;> simp [CStarMatrix.one_apply, hij]
  map_mul' M N := ContinuousMap.ext fun x ↦ by
    ext i j
    change CStarMatrix.ofMatrix (Matrix.of fun a b ↦ (M * N) a b x) i j =
      ((CStarMatrix.ofMatrix (Matrix.of fun a b ↦ M a b x) : CStarMatrix (Fin k) (Fin k) ℂ) *
        CStarMatrix.ofMatrix (Matrix.of fun a b ↦ N a b x)) i j
    simp [CStarMatrix.mul_apply]
  map_zero' := ContinuousMap.ext fun _ ↦ by ext i j; simp
  map_add' M N := ContinuousMap.ext fun _ ↦ by ext i j; rfl
  map_star' M := ContinuousMap.ext fun _ ↦ by ext i j; rfl
  commutes' c := ContinuousMap.ext fun _ ↦ by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]

private lemma cstarMatrixToContinuousMap_injective {Ω : Type*} [TopologicalSpace Ω]
    (k : ℕ) : Function.Injective (cstarMatrixToContinuousMap (Ω := Ω) k) :=
  fun _ _ h ↦ by ext i j x; exact congrArg (fun F : C(Ω, CStarMatrix (Fin k) (Fin k) ℂ) ↦ F x i j) h

private lemma norm_eval_le_cstarMatrix_continuousMap {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C(Ω, ℂ)) (x : Ω) :
    ‖(CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦ M i j x) :
      CStarMatrix (Fin k) (Fin k) ℂ)‖ ≤ ‖M‖ := by
  rw [(NonUnitalStarAlgHom.norm_map (cstarMatrixToContinuousMap k).toNonUnitalStarAlgHom
    (cstarMatrixToContinuousMap_injective k) M).symm]
  exact ContinuousMap.norm_coe_le_norm (cstarMatrixToContinuousMap k M) x

private lemma norm_cstarMatrix_continuousMap_le {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C(Ω, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Ω, ‖(CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦ M i j x) :
      CStarMatrix (Fin k) (Fin k) ℂ)‖ ≤ C) : ‖M‖ ≤ C := by
  rw [(NonUnitalStarAlgHom.norm_map (cstarMatrixToContinuousMap k).toNonUnitalStarAlgHom
    (cstarMatrixToContinuousMap_injective k) M).symm]
  exact (ContinuousMap.norm_le _ hC).mpr h

private noncomputable def evalTupleInSubalg {B : Type*} [CStarAlgebra B] {n : ℕ}
    (t : Fin n → B) (p : MvPolynomial (Fin n) ℂ) : B :=
  p.support.sum fun α ↦ p.coeff α • ((List.finRange n).map fun i ↦ t i ^ α i).prod

private lemma map_evalTupleInSubalg {B K : Type*} [CStarAlgebra B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ}
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (t : Fin n → B) (p : MvPolynomial (Fin n) ℂ) :
    π (evalTupleInSubalg t p) = evalTuple (fun i ↦ π (t i)) p := by
  simp only [evalTupleInSubalg, evalTuple_def, evalMonomial_def, map_sum, map_smul, map_list_prod]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; simp [List.map_map]

private lemma blockCLMStarAlgEquiv_norm_eq {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀)) :
    ‖PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H₀) (Fin k) M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map
    (PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H₀) (Fin k)).toNonUnitalStarAlgHom
    (PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H₀) (Fin k)).injective M

private lemma matrixUnit_decomp {B : Type u} {K : Type v} [CStarAlgebra B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {k : ℕ} (hk : 0 < k) (π : CStarMatrix (Fin k) (Fin k) B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (H₀ : Type v) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (π₀ : B →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)),
      (∀ Y : CStarMatrix (Fin k) (Fin k) B,
        ‖π Y‖ = ‖(Y.map π₀ : CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀))‖) ∧
      (∀ (b : B) (ζ : ℂ),
        π (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ b)) = ζ • (1 : K →L[ℂ] K) →
          π₀ b = ζ • (1 : H₀ →L[ℂ] H₀)) := by
  classical
  let e : Fin k → Fin k → CStarMatrix (Fin k) (Fin k) B := fun i j ↦
    CStarMatrix.ofMatrix (Matrix.single i j (1 : B))
  let E : Fin k → Fin k → (K →L[ℂ] K) := fun i j ↦ π (e i j)
  have he_at : ∀ i j a b : Fin k, e i j a b = if i = a ∧ j = b then (1 : B) else 0 :=
    fun i j a b ↦ by
      change Matrix.single i j (1 : B) a b = _
      by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb]
  have he_mul : ∀ i j r s, e i j * e r s = if j = r then e i s else 0 := fun i j r s ↦ by
    ext a b; rw [CStarMatrix.mul_apply]
    by_cases hjr : j = r
    · subst hjr; rw [Finset.sum_eq_single j (fun t _ ht ↦ by simp [he_at, ht.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      by_cases hia : i = a <;> by_cases hsb : s = b <;> simp [he_at, hia, hsb]
    · simp only [hjr, ↓reduceIte, CStarMatrix.zero_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by
        by_cases hjt : j = t
        · subst hjt; simp [he_at, Ne.symm hjr]
        · simp [he_at, hjt]
  have hE_mul : ∀ i j r s, E i j ∘L E r s = if j = r then E i s else 0 := fun i j r s ↦ by
    change π (e i j) * π (e r s) = _; rw [← map_mul, he_mul]; split_ifs <;> simp [E]
  have hE_star : ∀ i j, (E i j)† = E j i := fun i j ↦ by
    rw [← star_eq_adjoint]; change star (π (e i j)) = π (e j i)
    rw [← map_star]; congr 1; ext a b
    by_cases hja : j = a <;> by_cases hib : i = b <;> simp [CStarMatrix.star_apply, he_at, hja, hib]
  have hE_sum : ∑ i : Fin k, E i i = 1 := by
    rw [← map_sum, ← map_one π]; congr 1; ext a b
    simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [he_at, hi])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp [he_at]
    · simp only [hab, ↓reduceIte]; exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hia : i = a <;> simp [he_at, hia, hab]
  let i₀ : Fin k := ⟨0, hk⟩; let H₀ : Submodule ℂ K := (E i₀ i₀).range
  have hE₀_idem : ∀ v : H₀, E i₀ i₀ v.1 = v.1 := fun v ↦ by
    rcases v.2 with ⟨w, hw⟩; rw [← hw]
    change (E i₀ i₀ ∘L E i₀ i₀) w = E i₀ i₀ w; rw [hE_mul]; simp
  have hH₀_closed : IsClosed (H₀ : Set K) := by
    rw [show (H₀ : Set K) = {v : K | E i₀ i₀ v = v} by
      ext v; exact ⟨fun hv ↦ hE₀_idem ⟨v, hv⟩, fun hv ↦ ⟨v, hv⟩⟩]
    exact isClosed_eq (E i₀ i₀).continuous continuous_id
  let _ : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  have hE₀_mem : ∀ (j : Fin k) (v : K), E i₀ j v ∈ H₀ := fun j v ↦
    ⟨E i₀ j v, by change (E i₀ i₀ ∘L E i₀ j) v = E i₀ j v; rw [hE_mul]; simp⟩
  let Φ : PiLp 2 (fun _ : Fin k ↦ H₀) ≃ₗᵢ[ℂ] K :=
    { toFun := fun ξ ↦ ∑ i : Fin k, E i i₀ (ξ i).1
      invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ⟨E i₀ i v, hE₀_mem i v⟩)
      left_inv := fun ξ ↦ by
        ext j; change E i₀ j (∑ i : Fin k, E i i₀ (ξ i).1) = (ξ j).1
        rw [map_sum, Finset.sum_eq_single j
          (fun i _ hij ↦ by rw [← comp_apply, hE_mul]; simp [hij.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj), ← comp_apply, hE_mul]; simp [hE₀_idem]
      right_inv := fun v ↦ by
        change ∑ i : Fin k, E i i₀ (E i₀ i v) = v
        have h1 : ∀ i, E i i₀ (E i₀ i v) = E i i v := fun i ↦ by rw [← comp_apply, hE_mul]; simp
        simp_rw [h1, ← sum_apply, hE_sum, one_apply_eq_self]
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum]
      norm_map' := fun ξ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, @InnerProductSpace.norm_sq_eq_re_inner ℂ K]
        have hin : ⟪∑ i : Fin k, E i i₀ (ξ i).1, ∑ i : Fin k, E i i₀ (ξ i).1⟫_ℂ =
            ∑ i : Fin k, ((‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [← adjoint_inner_right, hE_star, ← comp_apply, hE_mul]; simp [hji.symm])
            (fun hi ↦ absurd (Finset.mem_univ i) hi), ← adjoint_inner_right, hE_star,
            ← comp_apply, hE_mul]
          simp [hE₀_idem, inner_self_eq_norm_sq_to_K]
        change (⟪∑ i : Fin k, E i i₀ (ξ i).1, ∑ i : Fin k, E i i₀ (ξ i).1⟫_ℂ).re = _
        rw [hin, ← Complex.ofReal_sum, Complex.ofReal_re] }
  let diagB : B →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
    { toFun := fun b ↦ CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ b)
      map_one' := by ext i j; by_cases hij : i = j <;> simp [CStarMatrix.one_apply, hij]
      map_mul' := fun a b ↦ by
        ext i j; rw [CStarMatrix.mul_apply]; by_cases hij : i = j
        · subst hij; rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr.symm])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
        · simp only [CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, hij, ↓reduceIte]
          exact (Finset.sum_eq_zero fun r _ ↦ by
            by_cases hir : i = r
            · subst hir; simp [hij]
            · simp [hir]).symm
      map_zero' := by ext i j; simp
      map_add' := fun a b ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_star' := fun a ↦ by
        ext i j; by_cases hij : i = j <;> simp [CStarMatrix.star_apply, hij, eq_comm]
      commutes' := fun c ↦ by
        ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
  have hdiag_comm : ∀ b : B, diagB b * e i₀ i₀ = e i₀ i₀ * diagB b := fun b ↦ by
    ext i j; rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply,
      Finset.sum_eq_single i (fun r _ hr ↦ by simp [diagB, hr.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [diagB, hr])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    by_cases hi : i₀ = i <;> by_cases hj : i₀ = j <;> simp [diagB, he_at, hi, hj]
  have hdiag_mem : ∀ (b : B) (v : H₀), π (diagB b) v.1 ∈ H₀ := fun b v ↦ ⟨π (diagB b) v.1, by
    have hcomm : E i₀ i₀ ∘L π (diagB b) = π (diagB b) ∘L E i₀ i₀ := by
      change π (e i₀ i₀) * π (diagB b) = π (diagB b) * π (e i₀ i₀)
      rw [← map_mul, ← map_mul, hdiag_comm]
    change (E i₀ i₀ ∘L π (diagB b)) v.1 = _; rw [hcomm, comp_apply, hE₀_idem]⟩
  let π₀ : B →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀) :=
    { toFun := fun b ↦ (π (diagB b) ∘L H₀.subtypeL).codRestrict H₀ (fun v ↦ hdiag_mem b v)
      map_one' := by ext v; simp
      map_mul' := fun a b ↦ by ext v; change π (diagB (a * b)) v.1 = _; rw [map_mul, map_mul]; rfl
      map_zero' := by ext v; simp
      map_add' := fun a b ↦ by ext v; change π (diagB (a + b)) v.1 = _; rw [map_add, map_add]; rfl
      commutes' := fun c ↦ by
        ext v; change π (diagB (algebraMap ℂ B c)) v.1 = _
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one]; rfl
      map_star' := fun b ↦ by
        rw [star_eq_adjoint]; refine (eq_adjoint_iff _ _).mpr fun u v ↦ ?_
        change ⟪π (diagB (star b)) u.1, v.1⟫_ℂ = ⟪u.1, π (diagB b) v.1⟫_ℂ
        rw [map_star, map_star, star_eq_adjoint, adjoint_inner_left] }
  refine ⟨(H₀ : Type v), inferInstance, inferInstance, inferInstance, π₀, fun Y ↦ ?_,
    fun b ζ hζ ↦ by
      ext v; have hv : π (diagB b) v.1 = ζ • v.1 := by simpa [diagB] using DFunLike.congr_fun hζ v.1
      exact hv⟩
  let blk := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H₀) (Fin k)
  have hconj : (Φ.symm : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀)) ∘L π Y ∘L
      (Φ : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] K) = blk (Y.map π₀) := by
    refine ContinuousLinearMap.ext fun ξ ↦ WithLp.ofLp_injective 2 (funext fun i ↦ Subtype.ext ?_)
    have hL : (((Φ.symm : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀)) ∘L π Y ∘L
        (Φ : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] K)) ξ i).1 =
        E i₀ i (π Y (∑ j : Fin k, E j i₀ (ξ j).1)) := rfl
    have hR : (blk (Y.map π₀) ξ i).1 = ∑ j : Fin k, π (diagB (Y i j)) (ξ j).1 := by
      rw [PaperLib.CStarMatrix.blockCLMStarAlgEquiv_apply, ContinuousLinearMap.blockCLM_apply,
        Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hL, hR, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmid : e i₀ i * Y * e j i₀ = diagB (Y i j) * e i₀ i₀ := by
      ext a b; rw [CStarMatrix.mul_apply]
      have h1 : ∀ r, (e i₀ i * Y) a r = if i₀ = a then Y i r else 0 := fun r ↦ by
        rw [CStarMatrix.mul_apply, Finset.sum_eq_single i (fun t _ ht ↦ by simp [he_at, ht.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        by_cases ha : i₀ = a <;> simp [he_at, ha]
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [he_at]; simp [hr.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
        h1 j, CStarMatrix.mul_apply,
        Finset.sum_eq_single a (fun r _ hr ↦ by
          have h0 : (diagB (Y i j) : CStarMatrix (Fin k) (Fin k) B) a r = 0 := by
            change (Matrix.diagonal fun _ : Fin k ↦ Y i j) a r = 0
            exact Matrix.diagonal_apply_ne _ hr.symm
          rw [h0, zero_mul]) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      have hdiag : (diagB (Y i j) : CStarMatrix (Fin k) (Fin k) B) a a = Y i j := by
        change (Matrix.diagonal fun _ : Fin k ↦ Y i j) a a = Y i j
        exact Matrix.diagonal_apply_eq _ a
      by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [hdiag, he_at, ha, hb]
    calc E i₀ i (π Y (E j i₀ (ξ j).1)) = (π (e i₀ i * Y * e j i₀)) (ξ j).1 := by
            simp only [map_mul, mul_apply_eq_comp, E]
      _ = π (diagB (Y i j)) (E i₀ i₀ (ξ j).1) := by rw [hmid, map_mul, mul_apply_eq_comp]
      _ = π (diagB (Y i j)) (ξ j).1 := by rw [hE₀_idem]
  have hΦ : ‖(Φ : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] K)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hΦs : ‖(Φ.symm : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hnorm_conj : ‖π Y‖ = ‖blk (Y.map π₀)‖ := by
    rw [← hconj]; refine le_antisymm ?_ ?_
    · nth_rw 1 [show π Y = (Φ : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] K) ∘L
          ((Φ.symm : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀)) ∘L π Y ∘L
            (Φ : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] K)) ∘L
          (Φ.symm : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀)) by ext v; simp]
      exact (opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
        (norm_nonneg _)).trans <| (mul_le_mul hΦ (mul_le_mul_of_nonneg_left hΦs (norm_nonneg _))
        (by positivity) zero_le_one).trans_eq (by ring)
    · exact (opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
        (norm_nonneg _)).trans <| (mul_le_mul hΦs (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
        (by positivity) zero_le_one).trans_eq (by ring)
  rw [hnorm_conj]; exact blockCLMStarAlgEquiv_norm_eq k (Y.map π₀)

open scoped IsMulCommutative in
private lemma matrix_poly_norm_le_two_unitaries {K_a : Type*} [NormedAddCommGroup K_a]
    [InnerProductSpace ℂ K_a] [CompleteSpace K_a] (V₁ V₂ : K_a ≃ₗᵢ[ℂ] K_a)
    (hV_comm : (V₁ : K_a →L[ℂ] K_a) ∘L (V₂ : K_a →L[ℂ] K_a) =
      (V₂ : K_a →L[ℂ] K_a) ∘L (V₁ : K_a →L[ℂ] K_a))
    (ζ_c : Circle) (k : ℕ) (P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ)) :
    let v₁ : K_a →L[ℂ] K_a := V₁; let v₂ : K_a →L[ℂ] K_a := V₂
    let subζ : Fin 3 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (ζ_c : ℂ)]
    let Pζ : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 2) ℂ) := P.map (MvPolynomial.aeval subζ)
    ‖(CStarMatrix.ofMatrix (Pζ.map (evalTuple ![v₁, v₂])) :
        CStarMatrix (Fin k) (Fin k) (K_a →L[ℂ] K_a))‖ ≤
      ‖(CStarMatrix.ofMatrix (P.map torusPolyAlgHom) :
        CStarMatrix (Fin k) (Fin k) C(Fin 3 → Circle, ℂ))‖ := by
  intro v₁ v₂ subζ Pζ
  by_cases hsub : Subsingleton K_a
  · rw [show (CStarMatrix.ofMatrix (Pζ.map (evalTuple ![v₁, v₂])) :
        CStarMatrix (Fin k) (Fin k) (K_a →L[ℂ] K_a)) = 0 from Subsingleton.elim _ _, norm_zero]
    exact norm_nonneg _
  rw [not_subsingleton_iff_nontrivial] at hsub
  let S_V := (StarAlgebra.adjoin ℂ (Set.range ![v₁, v₂])).topologicalClosure
  have hVnorm : ∀ i : Fin 2, IsStarNormal (![v₁, v₂] i) := fun i ↦ by
    fin_cases i
    · exact isStarNormal_of_mem_unitary (linearIsometryEquiv_mem_unitary' V₁)
    · exact isStarNormal_of_mem_unitary (linearIsometryEquiv_mem_unitary' V₂)
  have hVcomm' : ∀ i j : Fin 2, ![v₁, v₂] i ∘L ![v₁, v₂] j = ![v₁, v₂] j ∘L ![v₁, v₂] i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [v₁, v₂, hV_comm]
  let _ : CStarAlgebra S_V :=
    StarSubalgebra.cstarAlgebra S_V (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let _ : IsMulCommutative S_V := isMulCommutative_cstarAdjoin hVnorm hVcomm'
  let _ : PartialOrder S_V := CStarAlgebra.spectralOrder S_V
  have _ : StarOrderedRing S_V := CStarAlgebra.spectralOrderedRing S_V
  let genV : Fin 2 → S_V := fun i ↦ ⟨![v₁, v₂] i, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
  let M_SV : CStarMatrix (Fin k) (Fin k) S_V :=
    CStarMatrix.ofMatrix (Pζ.map (MvPolynomial.aeval genV))
  let gelf : S_V ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ S_V, ℂ) := gelfandStarTransform S_V
  let mapInc :
      CStarMatrix (Fin k) (Fin k) S_V →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) (K_a →L[ℂ] K_a) :=
    CStarMatrix.mapₙₐ S_V.subtype.toNonUnitalStarAlgHom
  let mapGelf : CStarMatrix (Fin k) (Fin k) S_V →⋆ₙₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) C(WeakDual.characterSpace ℂ S_V, ℂ) :=
    CStarMatrix.mapₙₐ gelf.toNonUnitalStarAlgHom
  have hMV_eq : (CStarMatrix.ofMatrix (Pζ.map (evalTuple ![v₁, v₂])) :
      CStarMatrix (Fin k) (Fin k) (K_a →L[ℂ] K_a)) = mapInc M_SV := by
    ext i j x
    change evalTuple ![v₁, v₂] (Pζ i j) x = (S_V.subtype (MvPolynomial.aeval genV (Pζ i j))) x
    rw [← evalTuple_eq_aeval S_V.subtype genV (Pζ i j)]; rfl
  have hinc_norm : ‖mapInc M_SV‖ = ‖M_SV‖ := NonUnitalStarAlgHom.norm_map mapInc
    (fun _ _ h ↦ CStarMatrix.ext fun i j ↦ Subtype.ext (CStarMatrix.ext_iff.mpr h i j)) M_SV
  have hgelf_norm : ‖mapGelf M_SV‖ = ‖M_SV‖ := NonUnitalStarAlgHom.norm_map mapGelf
    (fun _ _ h ↦ CStarMatrix.ext fun i j ↦ gelf.injective (CStarMatrix.ext_iff.mpr h i j)) M_SV
  rw [hMV_eq, hinc_norm, ← hgelf_norm]
  refine norm_cstarMatrix_continuousMap_le k _ (norm_nonneg _) fun ψ ↦ ?_
  have hz_unit : ∀ i : Fin 2, ‖ψ (genV i)‖ = 1 := fun i ↦
    jointSpectrum_coord_norm_eq_one_of_isometry hVnorm hVcomm'
      (by fin_cases i
          · exact V₁.isometry
          · exact V₂.isometry) ⟨ψ, rfl⟩
  let z : Fin 3 → Circle :=
    ![⟨ψ (genV 0), mem_sphere_zero_iff_norm.mpr (hz_unit 0)⟩,
      ⟨ψ (genV 1), mem_sphere_zero_iff_norm.mpr (hz_unit 1)⟩, ζ_c]
  have hentry : CStarMatrix.ofMatrix
      (Matrix.of fun i j : Fin k ↦ (mapGelf M_SV) i j ψ) =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦
        (CStarMatrix.ofMatrix (P.map torusPolyAlgHom) :
          CStarMatrix (Fin k) (Fin k) C(Fin 3 → Circle, ℂ)) i j z) := by
    ext i j
    change (WeakDual.CharacterSpace.equivAlgHom ψ) (MvPolynomial.aeval genV (Pζ i j)) =
      MvPolynomial.eval (fun r ↦ (z r : ℂ)) (P i j)
    rw [MvPolynomial.comp_aeval_apply]
    change MvPolynomial.eval (fun r ↦ ψ (genV r)) (MvPolynomial.aeval subζ (P i j)) = _
    have heval : MvPolynomial.eval (fun r ↦ ψ (genV r)) (MvPolynomial.aeval subζ (P i j)) =
        MvPolynomial.eval (fun r ↦ MvPolynomial.eval (fun s ↦ ψ (genV s)) (subζ r)) (P i j) := by
      change (MvPolynomial.aeval (fun r ↦ ψ (genV r))) (MvPolynomial.bind₁ subζ (P i j)) =
        (MvPolynomial.aeval (fun r ↦ MvPolynomial.eval (fun s ↦ ψ (genV s)) (subζ r))) (P i j)
      rw [MvPolynomial.aeval_bind₁]; rfl
    rw [heval, show (fun r : Fin 3 ↦ MvPolynomial.eval (fun s ↦ ψ (genV s)) (subζ r)) =
      fun r : Fin 3 ↦ (z r : ℂ) from funext fun r ↦ by fin_cases r <;> simp [subζ, z]]
  rw [hentry]; exact norm_eval_le_cstarMatrix_continuousMap k _ z

private lemma matrix_poly_norm_le_of_scalar_w3 {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] (R₁ R₂ : H₀ →L[ℂ] H₀) (hR₁ : ‖R₁‖ ≤ 1)
    (hR₂ : ‖R₂‖ ≤ 1) (hR_comm : R₁ ∘L R₂ = R₂ ∘L R₁) (ζ_c : Circle)
    (k : ℕ) (P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ)) :
    ‖(CStarMatrix.ofMatrix (P.map (evalTuple ![R₁, R₂, (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀)])) :
        CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀))‖ ≤
      ‖(CStarMatrix.ofMatrix (P.map torusPolyAlgHom) :
        CStarMatrix (Fin k) (Fin k) C(Fin 3 → Circle, ℂ))‖ := by
  obtain ⟨K_a, _, _, _, I_a, V₁, V₂, hV_comm, hV_dil⟩ := ando_unitary_dilation R₁ R₂ hR₁ hR₂ hR_comm
  let v₁ : K_a →L[ℂ] K_a := V₁; let v₂ : K_a →L[ℂ] K_a := V₂
  let subζ : Fin 3 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (ζ_c : ℂ)]
  let Pζ : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 2) ℂ) := P.map (MvPolynomial.aeval subζ)
  have hR_eval : ∀ p : MvPolynomial (Fin 3) ℂ,
      evalTuple ![R₁, R₂, (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀)] p =
        evalTuple ![R₁, R₂] (MvPolynomial.aeval subζ p) := fun p ↦ by
    rw [MvPolynomial.aeval_eq_bind₁, ← evalTuple_bind₁ (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hR_comm])]
    congr 1; ext i; fin_cases i <;> simp [subζ]
  have hcomp_entry : ∀ i j : Fin k,
      I_a.toContinuousLinearMap† ∘L evalTuple ![v₁, v₂] (Pζ i j) ∘L I_a.toContinuousLinearMap =
        evalTuple ![R₁, R₂, (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀)] (P i j) := fun i j ↦ by
    change I_a.toContinuousLinearMap† ∘L evalTuple ![v₁, v₂] (MvPolynomial.aeval subζ (P i j)) ∘L
      I_a.toContinuousLinearMap = _
    rw [hR_eval]; refine evalTuple_compression (fun m ↦ ?_) (MvPolynomial.aeval subζ (P i j))
    have hmV : evalMonomial ![v₁, v₂] m = (v₁ ^ m 0) ∘L (v₂ ^ m 1) := by
      simp [evalMonomial_def, List.finRange_succ, mul_def]
    have hmR : evalMonomial ![R₁, R₂] m = (R₁ ^ m 0) ∘L (R₂ ^ m 1) := by
      simp [evalMonomial_def, List.finRange_succ, mul_def]
    rw [hmV, hmR]; exact hV_dil (m 0) (m 1)
  let I_k : PiLp 2 (fun _ : Fin k ↦ H₀) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K_a) :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ WithLp.toLp 2 (fun i ↦ I_a (ξ i))
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp } 1 fun ξ ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by simp)
  have hI_k_norm : ‖I_k‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hI_k_adj : ∀ η : PiLp 2 (fun _ : Fin k ↦ K_a),
      (I_k†) η = WithLp.toLp 2 (fun i ↦ (I_a.toContinuousLinearMap†) (η i)) := fun η ↦
    ext_inner_left ℂ fun ξ ↦ by
      rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦
        (adjoint_inner_right I_a.toContinuousLinearMap (ξ i) (η i)).symm
  let M_V : CStarMatrix (Fin k) (Fin k) (K_a →L[ℂ] K_a) :=
    CStarMatrix.ofMatrix (Pζ.map (evalTuple ![v₁, v₂]))
  let M_R : CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀) :=
    CStarMatrix.ofMatrix (P.map (evalTuple ![R₁, R₂, (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀)]))
  have hblock_comp :
      (I_k†) ∘L PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := K_a) (Fin k) M_V ∘L I_k =
      PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H₀) (Fin k) M_R := by
    ext ξ i; simp only [comp_apply, hI_k_adj, PaperLib.CStarMatrix.blockCLMStarAlgEquiv_apply,
      blockCLM_apply, CStarMatrix.ofMatrix_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (hcomp_entry i j) (ξ j)
  have hI_adj_norm : ‖I_k†‖ ≤ 1 := by simpa [adjoint.norm_map] using hI_k_norm
  have hnorm_le : ‖M_R‖ ≤ ‖M_V‖ := by
    rw [← blockCLMStarAlgEquiv_norm_eq k M_R, ← blockCLMStarAlgEquiv_norm_eq k M_V, ← hblock_comp]
    exact (opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
      (norm_nonneg _)).trans <| (mul_le_mul hI_adj_norm
      (mul_le_mul_of_nonneg_left hI_k_norm (norm_nonneg _)) (by positivity) zero_le_one).trans_eq
      (by ring)
  exact hnorm_le.trans (matrix_poly_norm_le_two_unitaries V₁ V₂ hV_comm ζ_c k P)

private lemma matrix_poly_norm_le_of_central_unitary {B : Type u} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Nontrivial B] (t₁ t₂ w₃ : B) (ht₁ : ‖t₁‖ ≤ 1) (ht₂ : ‖t₂‖ ≤ 1)
    (h12 : t₁ * t₂ = t₂ * t₁) (hw₃_unit : w₃ ∈ unitary B) (hw₃_central : ∀ b : B, w₃ * b = b * w₃)
    {k : ℕ} (hk : 0 < k) (P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ))
    (X_B : CStarMatrix (Fin k) (Fin k) B)
    (hX_def : ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      (π₀ : B →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)),
      (X_B.map π₀ : CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀)) =
        CStarMatrix.ofMatrix (P.map (evalTuple ![π₀ t₁, π₀ t₂, π₀ w₃]))) :
    ‖X_B‖ ≤ ‖(CStarMatrix.ofMatrix (P.map torusPolyAlgHom) :
      CStarMatrix (Fin k) (Fin k) C(Fin 3 → Circle, ℂ))‖ := by
  let M_B := CStarMatrix (Fin k) (Fin k) B
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have _ : Nontrivial M_B := inferInstance
  obtain ⟨φ, hφ_pure, hφ_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self X_B
  let ω := TauCeti.stateToPositiveLinearMap φ hφ_pure.1; let π := ω.gnsStarAlgHom
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ_pure.1
  have hπ_comm : π.toNonUnitalStarAlgHom.commutant = ⊥ :=
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
      ((TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_pure.1).mp hφ_pure)).2
  have hX_le_π : ‖X_B‖ ≤ ‖π X_B‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h1 : ((‖π X_B ω.gnsVector‖ : ℂ) ^ 2) = (‖X_B‖ : ℂ) ^ 2 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (π X_B ω.gnsVector)).symm ▸
        (by simpa [π] using ω.inner_gnsStarAlgHom_gnsVector X_B X_B :
          ⟪π X_B ω.gnsVector, π X_B ω.gnsVector⟫_ℂ = ω (star X_B * X_B)).trans
          (by simpa [ω] using hφ_val)
    have hvec : ‖π X_B ω.gnsVector‖ ^ 2 = ‖X_B‖ ^ 2 := by exact_mod_cast h1
    calc ‖X_B‖ ^ 2 = ‖π X_B ω.gnsVector‖ ^ 2 := hvec.symm
      _ ≤ (‖π X_B‖ * ‖ω.gnsVector‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((π X_B).le_opNorm _) 2
      _ = ‖π X_B‖ ^ 2 := by rw [ω.norm_gnsVector hω1, mul_one]
  let W_diag : M_B := CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ w₃)
  have hW_mem : π W_diag ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro Y
    change π W_diag * π Y = π Y * π W_diag; rw [← map_mul, ← map_mul]; congr 1
    ext i j; rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply,
      Finset.sum_eq_single i (fun r _ hr ↦ by simp [W_diag, hr.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun r _ hr ↦ by simp [W_diag, hr])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [W_diag, hw₃_central]
  rw [hπ_comm, VonNeumannAlgebra.mem_bot] at hW_mem
  obtain ⟨ζ, hζ_eq⟩ := hW_mem
  have hπW_eq : π W_diag = ζ • (1 : ω.GNS →L[ℂ] ω.GNS) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact hζ_eq.symm
  have hW_unit : star W_diag * W_diag = 1 := by
    ext i j; rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
    have hdiag_at : ∀ a b : Fin k, W_diag a b = if a = b then w₃ else 0 := fun _ _ ↦ rfl
    have hstar_at : ∀ a b : Fin k, (star W_diag) a b = if b = a then star w₃ else 0 :=
      fun a b ↦ by rw [CStarMatrix.star_apply, hdiag_at]; split_ifs <;> simp
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hdiag_at, hr])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simpa [hstar_at, hdiag_at] using (Unitary.mem_iff.mp hw₃_unit).1
    · simp only [hij, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ ↦ by
        by_cases hri : r = i
        · subst hri; simp [hdiag_at, hij]
        · simp [hstar_at, hri]
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : star (π W_diag) * π W_diag = 1 := by rw [← map_star, ← map_mul, hW_unit, map_one]
    rw [hπW_eq, star_smul, star_one, smul_mul_smul_comm, one_mul] at h1
    have hξ_ne : ω.gnsVector ≠ 0 := fun h0 ↦ by have := ω.norm_gnsVector hω1; simp [h0] at this
    have hmul : star ζ * ζ = 1 := smul_left_injective ℂ hξ_ne
      (by simpa using DFunLike.congr_fun h1 ω.gnsVector)
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      simpa [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using
        congrArg Complex.re hmul
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ζ])
  let ζ_c : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ_norm⟩
  obtain ⟨H₀, _, _, _, π₀, hπ₀_norm, hπ₀_diag⟩ := matrixUnit_decomp hk π
  have hπ₀_w₃ : π₀ w₃ = (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀) := hπ₀_diag w₃ ζ hπW_eq
  let R₁ : H₀ →L[ℂ] H₀ := π₀ t₁; let R₂ : H₀ →L[ℂ] H₀ := π₀ t₂
  have hR₁ : ‖R₁‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π₀.toNonUnitalStarAlgHom t₁).trans ht₁
  have hR₂ : ‖R₂‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π₀.toNonUnitalStarAlgHom t₂).trans ht₂
  have hR_comm : R₁ ∘L R₂ = R₂ ∘L R₁ := by
    change π₀ t₁ * π₀ t₂ = π₀ t₂ * π₀ t₁; rw [← map_mul, ← map_mul, h12]
  have hmap_eq : (X_B.map π₀ : CStarMatrix (Fin k) (Fin k) (H₀ →L[ℂ] H₀)) =
      CStarMatrix.ofMatrix (P.map (evalTuple ![R₁, R₂, (ζ_c : ℂ) • (1 : H₀ →L[ℂ] H₀)])) := by
    rw [hX_def H₀ π₀, hπ₀_w₃]
  exact (hX_le_π.trans_eq (hπ₀_norm X_B)).trans <| hmap_eq ▸
    matrix_poly_norm_le_of_scalar_w3 R₁ R₂ hR₁ hR₂ hR_comm ζ_c k P

open scoped IsMulCommutative in
private lemma exists_closed_subalg_central_unitary {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (T₁ T₂ : H →L[ℂ] H)
    (W₃ : H ≃ₗᵢ[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (h12 : T₁ ∘L T₂ = T₂ ∘L T₁)
    (h13 : T₁ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₁)
    (h23 : T₂ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₂) :
    ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B)
      (_ : StarOrderedRing B) (_ : Nontrivial B) (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (t₁ t₂ w₃ : B),
      Function.Injective ι ∧ ι t₁ = T₁ ∧ ι t₂ = T₂ ∧ ι w₃ = (W₃ : H →L[ℂ] H) ∧
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ t₁ * t₂ = t₂ * t₁ ∧ w₃ ∈ unitary B ∧
      ∀ b : B, w₃ * b = b * w₃ := by
  let w₃_op : H →L[ℂ] H := W₃
  have hw₃_unit : w₃_op ∈ unitary (H →L[ℂ] H) := linearIsometryEquiv_mem_unitary' W₃
  have hw₃_norm : IsStarNormal w₃_op := isStarNormal_of_mem_unitary hw₃_unit
  let B₀ := StarAlgebra.adjoin ℂ ({T₁, T₂, w₃_op} : Set (H →L[ℂ] H))
  let B : StarSubalgebra ℂ (H →L[ℂ] H) := B₀.topologicalClosure
  let instCS : CStarAlgebra B :=
    StarSubalgebra.cstarAlgebra B (h_closed := B₀.isClosed_topologicalClosure)
  let instPO : PartialOrder B := CStarAlgebra.spectralOrder B
  have instSOR : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have instNT : Nontrivial B := ⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  let t₁ : B := ⟨T₁, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩
  let t₂ : B := ⟨T₂, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩
  let w₃ : B := ⟨w₃_op, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩
  have hw₃_comm_op : ∀ x ∈ B, w₃_op * x = x * w₃_op := by
    have hgen : ∀ x ∈ B₀, w₃_op * x = x * w₃_op := fun x hx ↦ by
      refine StarAlgebra.adjoin_induction (fun z hz ↦ ?_) (fun c ↦ ?_) (fun a b _ _ ha hb ↦ ?_)
        (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx
      · rcases hz with rfl | rfl | rfl <;> [exact h13.symm; exact h23.symm; rfl]
      · simp [Algebra.commutes]
      · rw [mul_add, add_mul, ha, hb]
      · rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      · simpa [star_mul] using (congrArg star (hw₃_norm.commute_star_left ha).eq).symm
    exact fun x hx ↦ closure_minimal (fun y hy ↦ hgen y hy)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hx
  exact ⟨B, instCS, instPO, instSOR, instNT, B.subtype, t₁, t₂, w₃, Subtype.val_injective,
    rfl, rfl, rfl, hT₁, hT₂, Subtype.ext h12,
    Unitary.mem_iff.mpr ⟨Subtype.ext (Unitary.mem_iff.mp hw₃_unit).1,
      Subtype.ext (Unitary.mem_iff.mp hw₃_unit).2⟩,
    fun b ↦ Subtype.ext (hw₃_comm_op b.1 b.2)⟩

private lemma matrix_poly_norm_le_two_contractions_unitary {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (W₃ : H ≃ₗᵢ[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (h12 : T₁ ∘L T₂ = T₂ ∘L T₁)
    (h13 : T₁ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₁)
    (h23 : T₂ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₂)
    (k : ℕ) (P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ)) :
    ‖(CStarMatrix.ofMatrix (P.map (evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)])) :
        CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H))‖ ≤
      ‖(CStarMatrix.ofMatrix (P.map torusPolyAlgHom) :
        CStarMatrix (Fin k) (Fin k) C(Fin 3 → Circle, ℂ))‖ := by
  by_cases hsub : Subsingleton H
  · rw [show (CStarMatrix.ofMatrix (P.map (evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)])) :
        CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) = 0 from Subsingleton.elim _ _, norm_zero]
    exact norm_nonneg _
  rw [not_subsingleton_iff_nontrivial] at hsub
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (CStarMatrix.ofMatrix (P.map (evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)])) :
        CStarMatrix (Fin 0) (Fin 0) (H →L[ℂ] H)) = 0 from by ext i; exact i.elim0, norm_zero]
    exact norm_nonneg _
  obtain ⟨B, instCS, instPO, instSOR, instNT, ι, t₁, t₂, w₃, hι_inj, ht₁_eq, ht₂_eq, hw₃_eq,
    ht₁, ht₂, h12_B, hw₃_unit, hw₃_central⟩ :=
    exists_closed_subalg_central_unitary T₁ T₂ W₃ hT₁ hT₂ h12 h13 h23
  let := instCS; let := instPO; have := instSOR; have := instNT
  let t : Fin 3 → B := ![t₁, t₂, w₃]
  let X_B : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix (P.map (evalTupleInSubalg t))
  let mapSub : CStarMatrix (Fin k) (Fin k) B →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) :=
    CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom
  have hX_eq :
      CStarMatrix.ofMatrix (P.map (evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)])) = mapSub X_B := by
    ext i j x; change evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)] (P i j) x =
      (ι (evalTupleInSubalg t (P i j))) x
    rw [map_evalTupleInSubalg (B := B) (K := H)]; congr 2; ext r
    fin_cases r <;> simp [t, ht₁_eq, ht₂_eq, hw₃_eq]
  have hX_norm : ‖(CStarMatrix.ofMatrix (P.map (evalTuple ![T₁, T₂, (W₃ : H →L[ℂ] H)])) :
      CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H))‖ = ‖X_B‖ := by
    rw [hX_eq]
    exact NonUnitalStarAlgHom.norm_map mapSub
      (fun _ _ h ↦ CStarMatrix.ext fun i j ↦ hι_inj (CStarMatrix.ext_iff.mpr h i j)) X_B
  rw [hX_norm]
  refine matrix_poly_norm_le_of_central_unitary t₁ t₂ w₃ ht₁ ht₂ h12_B hw₃_unit hw₃_central
    hk P X_B fun H₀ _ _ _ π₀ ↦ ?_
  ext i j x
  change (π₀ (evalTupleInSubalg t (P i j))) x = evalTuple ![π₀ t₁, π₀ t₂, π₀ w₃] (P i j) x
  rw [map_evalTupleInSubalg]; congr 2; ext r; fin_cases r <;> rfl

private noncomputable def completelyPositiveOfUnitalCC {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : A →L[ℂ] (H →L[ℂ] H)) (hψ_cc : ψ.IsCompleteContraction ℂ) (hψ1 : ψ 1 = 1) :
    A →CP (H →L[ℂ] H) where
  toLinearMap := ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ]
    let e := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin k)
    let L₀ : CStarMatrix (Fin k) (Fin k) A →ₗ[ℂ] ℂ :=
      { toFun := fun N ↦ ⟪ξ, e (N.map ψ.toLinearMap) ξ⟫_ℂ
        map_add' := fun N₁ N₂ ↦ by
          rw [show (N₁ + N₂).map ψ.toLinearMap = N₁.map ψ.toLinearMap + N₂.map ψ.toLinearMap by
            ext i j; simp, map_add, add_apply, inner_add_right]
        map_smul' := fun c N ↦ by
          rw [show (c • N).map ψ.toLinearMap = c • N.map ψ.toLinearMap by ext i j; simp,
            map_smul, smul_apply, inner_smul_right]; rfl }
    have hL₀_bound : ∀ N : CStarMatrix (Fin k) (Fin k) A, ‖L₀ N‖ ≤ ‖ξ‖ ^ 2 * ‖N‖ := fun N ↦ by
      have hcc := (isCompleteContraction_iff_forall_matrixNorm_le ψ).mp hψ_cc k k
        (CStarMatrix.ofMatrix.symm N)
      rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq] at hcc
      have he_norm : ‖e (N.map ψ.toLinearMap)‖ = ‖N.map ψ.toLinearMap‖ := StarAlgEquiv.norm_map e _
      calc ‖⟪ξ, e (N.map ψ.toLinearMap) ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖e (N.map ψ.toLinearMap) ξ‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖e (N.map ψ.toLinearMap)‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left ((e _).le_opNorm ξ) (norm_nonneg ξ)
        _ = ‖ξ‖ ^ 2 * ‖N.map ψ.toLinearMap‖ := by rw [he_norm]; ring
        _ ≤ ‖ξ‖ ^ 2 * ‖N‖ := mul_le_mul_of_nonneg_left (by
            rwa [← show CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm N).map ψ) =
              N.map ψ.toLinearMap by ext i j; rfl]) (sq_nonneg _)
    let L : CStarMatrix (Fin k) (Fin k) A →L[ℂ] ℂ := L₀.mkContinuous (‖ξ‖ ^ 2) hL₀_bound
    have hL1 : L 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪ξ, e ((1 : CStarMatrix (Fin k) (Fin k) A).map ψ.toLinearMap) ξ⟫_ℂ = _
      rw [show (1 : CStarMatrix (Fin k) (Fin k) A).map ψ.toLinearMap = 1 by
          ext i j; by_cases hij : i = j <;> simp [CStarMatrix.one_apply, hij, hψ1],
        map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hnormL : ‖L‖ = ‖ξ‖ ^ 2 := by
      refine le_antisymm (LinearMap.mkContinuous_norm_le _ (sq_nonneg _) hL₀_bound) ?_
      have h1_le : ‖(1 : CStarMatrix (Fin k) (Fin k) A)‖ ≤ 1 := by
        have hsq : ‖(1 : CStarMatrix (Fin k) (Fin k) A)‖ ^ 2 =
            ‖(1 : CStarMatrix (Fin k) (Fin k) A)‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_one, one_mul]
        rcases (norm_nonneg (1 : CStarMatrix (Fin k) (Fin k) A)).eq_or_lt with h0 | hpos
        · exact h0 ▸ zero_le_one
        · exact (mul_left_cancel₀ hpos.ne' (by simpa [sq] using hsq)).le
      have hle := L.le_opNorm 1
      rw [hL1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hle
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg L) h1_le)
    have hLM : 0 ≤ L M := by
      simpa [map_zero] using (monotone_iff_opNorm_eq_map_one.mpr <| by rw [hnormL, hL1]) hM
    have hL_eq : L M = ∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, ψ (M p q) (ξ q)⟫_ℂ := by
      change ⟪ξ, e (M.map ψ.toLinearMap) ξ⟫_ℂ = _; simp [e, PiLp.inner_apply]
    simpa [hL_eq] using hLM

private theorem exists_commuting_unitary_dilation_two_contractions_unitary {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T₁ T₂ : H →L[ℂ] H) (W₃ : H ≃ₗᵢ[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (h12 : T₁ ∘L T₂ = T₂ ∘L T₁)
    (h13 : T₁ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₁)
    (h23 : T₂ ∘L (W₃ : H →L[ℂ] H) = (W₃ : H →L[ℂ] H) ∘L T₂) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U₁ U₂ U₃ : K ≃ₗᵢ[ℂ] K),
      (U₁ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) = (U₂ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₁ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₂ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) ∧
      ∀ m₁ m₂ m₃ : ℕ,
        (J.toContinuousLinearMap)† ∘L
          (((U₁ : K →L[ℂ] K) ^ m₁) ∘L ((U₂ : K →L[ℂ] K) ^ m₂) ∘L ((U₃ : K →L[ℂ] K) ^ m₃)) ∘L
          J.toContinuousLinearMap =
        (T₁ ^ m₁) ∘L (T₂ ^ m₂) ∘L ((W₃ : H →L[ℂ] H) ^ m₃) := by
  classical
  let A := C(Fin 3 → Circle, ℂ)
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : OperatorSpace ℂ A := CStarAlgebra.instOperatorSpace
  have _ : CStarAlgebra.IsCStarOperatorSpace A := ⟨rfl⟩
  let T : Fin 3 → H →L[ℂ] H := ![T₁, T₂, (W₃ : H →L[ℂ] H)]
  have hT_comm : ∀ i j : Fin 3, T i ∘L T j = T j ∘L T i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T, h12, h13, h23]
  have hscalar_bound : ∀ p : MvPolynomial (Fin 3) ℂ, ‖evalTuple T p‖ ≤ ‖torusPolyAlgHom p‖ := by
    intro p
    have h1 := matrix_poly_norm_le_two_contractions_unitary T₁ T₂ W₃ hT₁ hT₂ h12 h13 h23 1
      (Matrix.of fun _ _ ↦ p)
    have hL : ‖(CStarMatrix.ofMatrix ((Matrix.of fun _ _ : Fin 1 ↦ p).map (evalTuple T)) :
        CStarMatrix (Fin 1) (Fin 1) (H →L[ℂ] H))‖ = ‖evalTuple T p‖ := by
      rw [← CStarAlgebra.cstar_matrixNorm_eq, OperatorSpace.matrixNorm_one_one_eq]; rfl
    have hR : ‖(CStarMatrix.ofMatrix ((Matrix.of fun _ _ : Fin 1 ↦ p).map torusPolyAlgHom) :
        CStarMatrix (Fin 1) (Fin 1) A)‖ = ‖torusPolyAlgHom p‖ := by
      rw [← CStarAlgebra.cstar_matrixNorm_eq, OperatorSpace.matrixNorm_one_one_eq]; rfl
    rwa [hL, hR] at h1
  let E : Submodule ℂ A := LinearMap.range torusPolyAlgHom.toLinearMap
  have hwell : ∀ p q : MvPolynomial (Fin 3) ℂ,
      torusPolyAlgHom p = torusPolyAlgHom q → evalTuple T p = evalTuple T q := fun p q h ↦ by
    apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have hle := hscalar_bound (p - q)
    rw [show evalTuple T (p - q) = evalTuple T p - evalTuple T q by
        rw [sub_eq_add_neg, evalTuple_add, show -q = (-1 : ℂ) • q by simp, evalTuple_smul]
        simp [sub_eq_add_neg], map_sub, h, sub_self, norm_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  let pick : E → MvPolynomial (Fin 3) ℂ := fun f ↦ (LinearMap.mem_range.mp f.2).choose
  have hpick : ∀ f : E, torusPolyAlgHom (pick f) = (f : A) := fun f ↦
    (LinearMap.mem_range.mp f.2).choose_spec
  let φL : E →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun f ↦ evalTuple T (pick f)
      map_add' := fun f g ↦ by
        rw [← evalTuple_add]
        exact hwell _ _ ((hpick (f + g)).trans (by rw [map_add, hpick f, hpick g]; rfl))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← evalTuple_smul]
        exact hwell _ _ ((hpick (c • f)).trans (by rw [map_smul, hpick f]; rfl)) }
  have hφL_apply : ∀ p : MvPolynomial (Fin 3) ℂ,
      φL ⟨torusPolyAlgHom p, p, rfl⟩ = evalTuple T p := fun p ↦
    hwell _ _ (hpick ⟨torusPolyAlgHom p, p, rfl⟩)
  let φ : E →L[ℂ] (H →L[ℂ] H) := φL.mkContinuous 1 fun f ↦ by
    rw [one_mul]; change ‖evalTuple T (pick f)‖ ≤ ‖(f : A)‖; rw [← hpick f]; exact hscalar_bound _
  have hφ_cc : φ.IsCompleteContraction ℂ := by
    rw [isCompleteContraction_iff, ecbNorm_def]; refine iSup_le fun k ↦ ?_
    have hk_le : ‖φ.opAmplify k k‖ ≤ 1 := by
      rw [norm_opAmplify_le_iff _ zero_le_one]; intro X
      rw [one_mul, Submodule.matrixNorm_apply, CStarAlgebra.cstar_matrixNorm_eq,
        CStarAlgebra.cstar_matrixNorm_eq]
      let P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ) := Matrix.of fun i j ↦ pick (X i j)
      rw [show X.map φ = P.map (evalTuple T) by ext i j; rfl,
        show X.map E.subtype = P.map torusPolyAlgHom by
          ext i j z; exact congrArg (fun a : A ↦ a z) (hpick (X i j)).symm]
      exact matrix_poly_norm_le_two_contractions_unitary T₁ T₂ W₃ hT₁ hT₂ h12 h13 h23 k P
    exact_mod_cast hk_le
  obtain ⟨ψ, hψ_cc, hψ_ext⟩ := Submodule.exists_isCompleteContraction_extension_cstar E φ hφ_cc
  have hψ_poly : ∀ p : MvPolynomial (Fin 3) ℂ, ψ (torusPolyAlgHom p) = evalTuple T p := fun p ↦
    (hψ_ext ⟨torusPolyAlgHom p, p, rfl⟩).trans (hφL_apply p)
  have hψ1 : ψ 1 = 1 := by rw [← map_one torusPolyAlgHom, hψ_poly 1, evalTuple_one]
  let Φ : A →CP (H →L[ℂ] H) := completelyPositiveOfUnitalCC ψ hψ_cc hψ1
  let K : Type u := Φ.StinespringSpace; let π : A →⋆ₐ[ℂ] (K →L[ℂ] K) := Φ.stinespringRep
  let J : H →ₗᵢ[ℂ] K := ⟨Φ.stinespringOp.toLinearMap,
    (Φ.isometry_stinespringOp_iff.mpr hψ1).norm_map_of_map_zero (map_zero Φ.stinespringOp)⟩
  let coord : Fin 3 → A := fun r ↦ torusPolyAlgHom (MvPolynomial.X r)
  have hπ_unit : ∀ r : Fin 3, π (coord r) ∈ unitary (K →L[ℂ] K) := fun r ↦ by
    have h1 : ∀ z : Fin 3 → Circle, star (z r : ℂ) * (z r : ℂ) = 1 := fun z ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Circle.norm_coe]; simp
    have hcu : star (coord r) * coord r = 1 ∧ coord r * star (coord r) = 1 :=
      ⟨ContinuousMap.ext fun z ↦ by
          change star (torusPolyAlgHom (MvPolynomial.X r) z) *
            torusPolyAlgHom (MvPolynomial.X r) z = 1
          simpa [torusPolyAlgHom_apply] using h1 z,
       ContinuousMap.ext fun z ↦ by
          change torusPolyAlgHom (MvPolynomial.X r) z *
            star (torusPolyAlgHom (MvPolynomial.X r) z) = 1
          rw [mul_comm]; simpa [torusPolyAlgHom_apply] using h1 z⟩
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, hcu.1, hcu.2, map_one]; exact ⟨rfl, rfl⟩
  let U : Fin 3 → K ≃ₗᵢ[ℂ] K := fun r ↦ linearIsometryEquivOfUnitary (π (coord r)) (hπ_unit r)
  have hU_coe : ∀ r : Fin 3, (U r : K →L[ℂ] K) = π (coord r) := fun r ↦
    coe_linearIsometryEquivOfUnitary _ _
  have hU_comm : ∀ r s : Fin 3, (U r : K →L[ℂ] K) ∘L (U s : K →L[ℂ] K) =
      (U s : K →L[ℂ] K) ∘L (U r : K →L[ℂ] K) := fun r s ↦ by
    rw [hU_coe, hU_coe]; change π (coord r) * π (coord s) = π (coord s) * π (coord r)
    rw [← map_mul π, ← map_mul π, mul_comm]
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U 0, U 1, U 2,
    hU_comm 0 1, hU_comm 0 2, hU_comm 1 2, fun m₁ m₂ m₃ ↦ ?_⟩
  rw [show J.toContinuousLinearMap = Φ.stinespringOp from ContinuousLinearMap.ext fun _ ↦ rfl,
    hU_coe 0, hU_coe 1, hU_coe 2]
  let p : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 ^ m₁ * (MvPolynomial.X 1 ^ m₂ * MvPolynomial.X 2 ^ m₃)
  have hL : (π (coord 0) ^ m₁) ∘L (π (coord 1) ^ m₂) ∘L (π (coord 2) ^ m₃) =
      π (torusPolyAlgHom p) := by
    change π (coord 0) ^ m₁ * (π (coord 1) ^ m₂ * π (coord 2) ^ m₃) = _
    simp only [p, map_mul, map_pow, coord]
  rw [hL]; change Φ.stinespringOp†.comp ((π (torusPolyAlgHom p)).comp Φ.stinespringOp) = _
  rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp]
  change ψ (torusPolyAlgHom p) = _; rw [hψ_poly p]
  simp only [p, evalTuple_mul hT_comm, evalTuple_pow hT_comm, evalTuple_X, T]; rfl

/-- **Commuting unitary dilation of two commuting contractions and one commuting isometry.**
Given pairwise commuting operators `(T₁, T₂, V₃)` on a complex Hilbert space `H : Type u` with
`‖T₁‖ ≤ 1`, `‖T₂‖ ≤ 1`, and `Isometry V₃`, there exist a complex Hilbert space `K : Type u`, a
linear isometry `J : H →ₗᵢ[ℂ] K`, and pairwise commuting unitaries `U₁, U₂, U₃ : K ≃ₗᵢ[ℂ] K`
dilating all monomials `(T₁ ^ m₁) ∘L (T₂ ^ m₂) ∘L (V₃ ^ m₃)`. -/
theorem exists_commuting_unitary_dilation_two_contractions_isometry {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T₁ T₂ V₃ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hV₃ : Isometry V₃)
    (h12 : T₁ ∘L T₂ = T₂ ∘L T₁) (h13 : T₁ ∘L V₃ = V₃ ∘L T₁) (h23 : T₂ ∘L V₃ = V₃ ∘L T₂) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U₁ U₂ U₃ : K ≃ₗᵢ[ℂ] K),
      (U₁ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) = (U₂ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₁ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₂ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) ∧
      ∀ m₁ m₂ m₃ : ℕ,
        (J.toContinuousLinearMap)† ∘L
          (((U₁ : K →L[ℂ] K) ^ m₁) ∘L ((U₂ : K →L[ℂ] K) ^ m₂) ∘L ((U₃ : K →L[ℂ] K) ^ m₃)) ∘L
          J.toContinuousLinearMap =
        (T₁ ^ m₁) ∘L (T₂ ^ m₂) ∘L (V₃ ^ m₃) := by
  let fam : Fin 2 → H →L[ℂ] H := ![T₁, T₂]
  obtain ⟨K₀, _, _, _, J₀, W₃, S, hSW₃, hSS, hW₃_ext, hS_ext, hS_norm, -, -, -, -⟩ :=
    exists_unitary_extension_with_commuting_family V₃ hV₃ fam
      (fun i ↦ by fin_cases i
                  · exact h13
                  · exact h23)
  obtain ⟨K, _, _, _, J₁, U₁, U₂, U₃, hU12, hU13, hU23, hdil⟩ :=
    exists_commuting_unitary_dilation_two_contractions_unitary (S 0) (S 1) W₃
      ((hS_norm 0).trans hT₁) ((hS_norm 1).trans hT₂) (hSS 0 1 h12) (hSW₃ 0) (hSW₃ 1)
  have hpow_ext : ∀ (A : K₀ →L[ℂ] K₀) (B : H →L[ℂ] H),
      A ∘L J₀.toContinuousLinearMap = J₀.toContinuousLinearMap ∘L B →
      ∀ m : ℕ, (A ^ m) ∘L J₀.toContinuousLinearMap = J₀.toContinuousLinearMap ∘L (B ^ m) :=
    fun A B hAB m ↦ Nat.rec (by ext; simp) (fun _ ih ↦ by
      rw [pow_succ', pow_succ', mul_def, mul_def, comp_assoc, ih, ← comp_assoc, hAB, comp_assoc]) m
  refine ⟨K, inferInstance, inferInstance, inferInstance, J₁.comp J₀, U₁, U₂, U₃,
    hU12, hU13, hU23, fun m₁ m₂ m₃ ↦ ?_⟩
  change (J₁.toContinuousLinearMap ∘L J₀.toContinuousLinearMap)† ∘L
    (((U₁ : K →L[ℂ] K) ^ m₁) ∘L ((U₂ : K →L[ℂ] K) ^ m₂) ∘L ((U₃ : K →L[ℂ] K) ^ m₃)) ∘L
    (J₁.toContinuousLinearMap ∘L J₀.toContinuousLinearMap) = _
  rw [adjoint_comp]
  have hassoc : (J₀.toContinuousLinearMap† ∘L J₁.toContinuousLinearMap†) ∘L
      (((U₁ : K →L[ℂ] K) ^ m₁) ∘L ((U₂ : K →L[ℂ] K) ^ m₂) ∘L ((U₃ : K →L[ℂ] K) ^ m₃)) ∘L
      (J₁.toContinuousLinearMap ∘L J₀.toContinuousLinearMap) =
      J₀.toContinuousLinearMap† ∘L (J₁.toContinuousLinearMap† ∘L
        (((U₁ : K →L[ℂ] K) ^ m₁) ∘L ((U₂ : K →L[ℂ] K) ^ m₂) ∘L ((U₃ : K →L[ℂ] K) ^ m₃)) ∘L
        J₁.toContinuousLinearMap) ∘L J₀.toContinuousLinearMap := by simp only [comp_assoc]
  rw [hassoc, hdil m₁ m₂ m₃, comp_assoc (S 0 ^ m₁), comp_assoc (S 1 ^ m₂),
    hpow_ext _ _ hW₃_ext m₃, ← comp_assoc (S 1 ^ m₂), hpow_ext _ _ (hS_ext 1) m₂,
    comp_assoc J₀.toContinuousLinearMap, ← comp_assoc (S 0 ^ m₁), hpow_ext _ _ (hS_ext 0) m₁]
  calc J₀.toContinuousLinearMap† ∘L ((J₀.toContinuousLinearMap ∘L (fam 0 ^ m₁)) ∘L
        (fam 1 ^ m₂) ∘L (V₃ ^ m₃))
      = (J₀.toContinuousLinearMap† ∘L J₀.toContinuousLinearMap) ∘L
          ((fam 0 ^ m₁) ∘L (fam 1 ^ m₂) ∘L (V₃ ^ m₃)) := by simp only [comp_assoc]
    _ = (T₁ ^ m₁) ∘L (T₂ ^ m₂) ∘L (V₃ ^ m₃) := by
        rw [(isometry_iff_adjoint_comp_self J₀.toContinuousLinearMap).mp J₀.isometry]
        ext x; simp [fam]

end TwoContractionsIsometry

/-! ### Section 5: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℂ (Fin 2)` for commuting unitary dilation
of two commuting contractions and one commuting isometry. -/
theorem exists_commuting_unitary_dilation_two_contractions_isometry_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let T₁ : H →L[ℂ] H := (1 / 2 : ℂ) • (1 : H →L[ℂ] H)
    let T₂ : H →L[ℂ] H := (1 / 3 : ℂ) • (1 : H →L[ℂ] H)
    let V₃ : H →L[ℂ] H := -(1 : H →L[ℂ] H)
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U₁ U₂ U₃ : K ≃ₗᵢ[ℂ] K),
      Nontrivial K ∧
      (U₁ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) = (U₂ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₁ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K) ∧
      (U₂ : K →L[ℂ] K) ∘L (U₃ : K →L[ℂ] K) = (U₃ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) ∧
      (J.toContinuousLinearMap)† ∘L
        (((U₁ : K →L[ℂ] K) ^ 2) ∘L ((U₂ : K →L[ℂ] K) ^ 1) ∘L ((U₃ : K →L[ℂ] K) ^ 3)) ∘L
        J.toContinuousLinearMap =
      (T₁ ^ 2) ∘L (T₂ ^ 1) ∘L (V₃ ^ 3) := by
  intro H T₁ T₂ V₃
  have hcontr : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖((r : ℂ) • (1 : H →L[ℂ] H))‖ ≤ 1 := fun r hr0 hr1 ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      simp only [smul_apply, one_apply_eq_self, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr0, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) hr1
  obtain ⟨K, i₁, i₂, i₃, J, U₁, U₂, U₃, h12, h13, h23, hdil⟩ :=
    exists_commuting_unitary_dilation_two_contractions_isometry T₁ T₂ V₃
      (by simpa [T₁] using hcontr (1 / 2) (by norm_num) (by norm_num))
      (by simpa [T₂] using hcontr (1 / 3) (by norm_num) (by norm_num))
      (Isometry.of_dist_eq fun x y ↦ by simp [V₃, dist_eq_norm, neg_add_eq_sub, norm_sub_rev])
      (by ext x; simp [T₁, T₂, smul_smul, mul_comm]) (by ext x; simp [T₁, V₃])
      (by ext x; simp [T₂, V₃])
  have hnt : Nontrivial K := by
    let e₀ : H := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    exact ⟨J e₀, 0, fun h ↦
      (fun h0 ↦ by have := congrArg (fun v : H ↦ v.ofLp 0) h0; simp [e₀] at this)
        (J.injective (h.trans (map_zero J).symm))⟩
  exact ⟨K, i₁, i₂, i₃, J, U₁, U₂, U₃, hnt, h12, h13, h23, hdil 2 1 3⟩

end NonVacuityWitnesses

end OperatorDilation
