module

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Operator System Tensor Products, Completely Positive Radon–Nikodym, and $C^*$-Nuclearity

This module develops Arveson's completely positive Radon–Nikodym theorem and operator-system
tensor cones (`OpSysTensorMinCone`, `OpSysTensorAlgMaxCone`, `OpSysTensorMaxCone`) over
`OperatorSystemLifting`, `Stinespring`, and `Nuclear`, together with the nuclear-factorization
criterion for $S \otimes_{\min} B = S \otimes_{\max} B$ and $C^*$-nuclearity of nuclear unital
$C^*$-algebras.

## Main declarations

- `CStarAlgebra.exists_commutant_cp_of_le_compression`.
- `Submodule.opSysTensorKronEntry`, `Submodule.opSysTensorKronEval`,
  `Submodule.OpSysTensorMinCone`, `Submodule.opSysTensorCongr`,
  `Submodule.OpSysTensorAlgMaxCone`, `Submodule.opSysTensorUnit`,
  `Submodule.OpSysTensorMaxCone`, `Submodule.opSysTensorMaxCone_subset_minCone`.
- `Submodule.IsMinMaxTensorEq`, `Submodule.IsCStarNuclear`,
  `Submodule.IsUCOIso.isCStarNuclear_iff`,
  `Submodule.isMinMaxTensorEq_of_commuting_nuclear_extension`,
  `Submodule.isCStarNuclear_top_of_isNuclearCStarAlgebra`.
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct Topology

/-! ### Section 1: Arveson's Completely Positive Radon–Nikodym Theorem -/

namespace CStarAlgebra
section CPRadonNikodym

variable {B H K : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma norm_evalTensor_le_of_le_cp {Φ Ψ : B →CP (H →L[ℂ] H)}
    (hle : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B),
      0 ≤ M → 0 ≤ M.map (Ψ.toLinearMap - Φ.toLinearMap))
    {D : StinespringDilation Ψ.toLinearMap} (z : B ⊗[ℂ] H) :
    ‖Φ.toStinespringSpace z‖ ≤ ‖D.evalTensor z‖ := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  let n := S.card; let e := S.equivFin
  let b : Fin n → B := fun i ↦ (e.symm i).1.1
  let ξ : Fin n → H := fun i ↦ (e.symm i).1.2
  have hsum : ∑ x ∈ S, x.1 ⊗ₜ[ℂ] x.2 = ∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i :=
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp e.symm _).symm
  rw [hsum, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hlhs : ⟪Φ.toStinespringSpace (∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i),
      Φ.toStinespringSpace (∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i)⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (b i) * b j) (ξ j)⟫_ℂ := by
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ Φ.inner_toStinespringSpace_tmul _ _ _ _
  have hrhs : ⟪D.evalTensor (∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i),
      D.evalTensor (∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i)⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Ψ (star (b i) * b j) (ξ j)⟫_ℂ := by
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ D.inner_evalTensor_tmul _ _ _ _
  rw [hlhs, hrhs]
  by_cases hn : n = 0
  · have hzero : ∀ i : Fin n, False := fun i ↦ Nat.not_lt_zero i.1 (by simpa only [hn] using i.2)
    simp [Finset.univ_eq_empty_iff.mpr ⟨hzero⟩]
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let R : CStarMatrix (Fin n) (Fin n) B :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = i0 then b j else 0)
    have hR : (star R * R : CStarMatrix (Fin n) (Fin n) B) =
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦ star (b i) * b j) := by
      ext i j
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, R, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro r _ hr; simp [hr]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hpos := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp
      (hle n (star R * R) (star_mul_self_nonneg R)) (WithLp.toLp 2 ξ)
    have hdiff : (∑ i : Fin n, ∑ j : Fin n,
          ⟪ξ i, ((star R * R).map (Ψ.toLinearMap - Φ.toLinearMap)) i j (ξ j)⟫_ℂ) =
        (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Ψ (star (b i) * b j) (ξ j)⟫_ℂ) -
          (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (b i) * b j) (ξ j)⟫_ℂ) := by
      simp only [hR, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        LinearMap.sub_apply, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
      rfl
    have hre : 0 ≤ ((∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Ψ (star (b i) * b j) (ξ j)⟫_ℂ) -
        (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (b i) * b j) (ξ j)⟫_ℂ)).re :=
      (Complex.le_def.mp (hdiff ▸ hpos)).1
    simpa only [Complex.sub_re, RCLike.re_to_complex] using sub_nonneg.mp hre

/-- **Arveson's CP Radon–Nikodym theorem**: if `Φ, Ψ : B →CP (H →L[ℂ] H)` satisfy `Φ ≤ Ψ` in the
completely positive order (i.e., `Ψ - Φ` is completely positive) and `(K, π, V)` is a minimal
Stinespring dilation of `Ψ`, then there exists a unique operator `T : K →L[ℂ] K` such that
`0 ≤ T ≤ 1`, `T ∈ π.toNonUnitalStarAlgHom.commutant`, and `∀ b, Φ b = V† ∘ T ∘ π b ∘ V`. -/
theorem exists_commutant_cp_of_le_compression {Φ Ψ : B →CP (H →L[ℂ] H)}
    (hle : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B),
      0 ≤ M → 0 ≤ M.map (Ψ.toLinearMap - Φ.toLinearMap))
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)
    (hD_eq : IsStinespringDilation Ψ.toLinearMap π V)
    (hD_min : (StinespringDilation.mk (Space := K) π V hD_eq).IsMinimal) :
    ∃! T : K →L[ℂ] K, 0 ≤ T ∧ T ≤ 1 ∧ T ∈ π.toNonUnitalStarAlgHom.commutant ∧
      ∀ b : B, Φ b = V.adjoint.comp (T.comp ((π b).comp V)) := by
  let D : StinespringDilation Ψ.toLinearMap := ⟨K, π, V, hD_eq⟩
  have hdense : DenseRange D.evalTensor := D.isMinimal_iff_denseRange_evalTensor.mp hD_min
  let J : K →L[ℂ] Φ.StinespringSpace := Φ.toStinespringSpace.extendOfNorm D.evalTensor
  have hJ_bound : ∀ z : B ⊗[ℂ] H, ‖Φ.toStinespringSpace z‖ ≤ 1 * ‖D.evalTensor z‖ := fun z ↦ by
    simpa only [one_mul] using norm_evalTensor_le_of_le_cp hle z
  have hJ_eq (b : B) (ξ : H) : J (π b (V ξ)) = Φ.toStinespringSpace (b ⊗ₜ[ℂ] ξ) :=
    LinearMap.extendOfNorm_eq hdense ⟨1, hJ_bound⟩ (b ⊗ₜ[ℂ] ξ)
  have hJ_norm : ‖J‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hJ_bound
  have hJ_int (a : B) : J.comp (π a) = (Φ.stinespringRep a).comp J := by
    ext η; refine hdense.induction_on η (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul b ξ =>
      change J (π a (π b (V ξ))) = Φ.stinespringRep a (J (π b (V ξ)))
      rw [← mul_apply_eq_comp, ← map_mul, hJ_eq (a * b) ξ, hJ_eq b ξ,
        Φ.stinespringRep_apply_toStinespringSpace_tmul]
    | add _ _ hx hy =>
      simp only [map_add, ContinuousLinearMap.comp_apply] at hx hy ⊢; rw [hx, hy]
  let T : K →L[ℂ] K := J.adjoint.comp J
  have hT_nn : 0 ≤ T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self J)
  have hT_le : T ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg T hT_nn]
    calc ‖J.adjoint.comp J‖ ≤ ‖J.adjoint‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖J‖ * ‖J‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul hJ_norm hJ_norm (norm_nonneg J) zero_le_one
      _ = 1 := one_mul 1
  have hT_comm : T ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
    change (J.adjoint.comp J).comp (π a) = (π a).comp (J.adjoint.comp J)
    have h1 : (J.adjoint.comp J).comp (π a) = J.adjoint.comp ((Φ.stinespringRep a).comp J) := by
      rw [ContinuousLinearMap.comp_assoc, hJ_int a]
    have h2 : J.adjoint.comp ((Φ.stinespringRep a).comp J) =
        (J.adjoint.comp ((Φ.stinespringRep (star a)).comp J)).adjoint := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        star_star, ContinuousLinearMap.comp_assoc]
    have h3 : (J.adjoint.comp ((Φ.stinespringRep (star a)).comp J)).adjoint =
        ((J.adjoint.comp J).comp (π (star a))).adjoint := by
      rw [ContinuousLinearMap.comp_assoc, hJ_int (star a)]
    have h4 : ((J.adjoint.comp J).comp (π (star a))).adjoint = (π a).comp (J.adjoint.comp J) := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        star_star]
    exact h1.trans (h2.trans (h3.trans h4))
  have hT_rep (b : B) : Φ b = V.adjoint.comp (T.comp ((π b).comp V)) := by
    ext η; apply ext_inner_left ℂ; intro ξ
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have h1 : J (V ξ) = Φ.toStinespringSpace (1 ⊗ₜ[ℂ] ξ) := by
      simpa [map_one] using hJ_eq 1 ξ
    rw [h1, hJ_eq b η, Φ.inner_toStinespringSpace_tmul, star_one, one_mul]
  refine ⟨T, ⟨hT_nn, hT_le, hT_comm, hT_rep⟩, fun T' ⟨_, _, hT'_comm, hT'_rep⟩ ↦ ?_⟩
  ext w; apply ext_inner_left ℂ; intro v
  refine hdense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z₁ ↦ ?_
  refine hdense.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z₂ ↦ ?_
  induction z₁ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, inner_add_left, hx, hy]
  | tmul a ξ =>
    induction z₂ using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, inner_add_right, hx, hy]
    | tmul b η =>
      change ⟪π a (V ξ), T' (π b (V η))⟫_ℂ = ⟪π a (V ξ), T (π b (V η))⟫_ℂ
      have hcomm' (S : K →L[ℂ] K) (hS : S ∈ π.toNonUnitalStarAlgHom.commutant) :
          ⟪π a (V ξ), S (π b (V η))⟫_ℂ =
            ⟪ξ, (V.adjoint.comp (S.comp ((π (star a * b)).comp V))) η⟫_ℂ := by
        have hSc : S.comp (π (star a)) = (π (star a)).comp S :=
          NonUnitalStarAlgHom.mem_commutant_iff.mp hS (star a)
        calc ⟪π a (V ξ), S (π b (V η))⟫_ℂ
          _ = ⟪V ξ, (π a).adjoint (S (π b (V η)))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪V ξ, π (star a) (S (π b (V η)))⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
          _ = ⟪V ξ, S (π (star a) (π b (V η)))⟫_ℂ := by
              rw [← ContinuousLinearMap.comp_apply (π (star a)) S, ← hSc]; rfl
          _ = ⟪ξ, (V.adjoint.comp (S.comp ((π (star a * b)).comp V))) η⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp,
                ContinuousLinearMap.adjoint_inner_right]
      rw [hcomm' T' hT'_comm, hcomm' T hT_comm, ← hT'_rep (star a * b), ← hT_rep (star a * b)]

end CPRadonNikodym
end CStarAlgebra

/-! ### Section 2: Operator System Tensor Cones and $C^*$-Nuclearity -/

namespace Submodule
section OpSysTensor

/-- Entrywise Kronecker-product functional `(s ⊗ b) ↦ φ s i₁ j₁ * ψ b i₂ j₂` on `S ⊗[ℂ] B`. -/
def opSysTensorKronEntry {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {S : Submodule ℂ A}
    {p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ) (i₁ j₁ : Fin p) (i₂ j₂ : Fin q) :
    (S ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    ({ toFun := fun s ↦
        { toFun := fun b ↦ φ s i₁ j₁ * ψ b i₂ j₂
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp; ring }
       map_add' := fun _ _ ↦ by ext; simp [add_mul]
       map_smul' := fun _ _ ↦ by ext; simp; ring } : S →ₗ[ℂ] B →ₗ[ℂ] ℂ)

@[simp, grind =] theorem opSysTensorKronEntry_tmul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ) (i₁ j₁ : Fin p) (i₂ j₂ : Fin q)
    (s : S) (b : B) :
    opSysTensorKronEntry φ ψ i₁ j₁ i₂ j₂ (s ⊗ₜ[ℂ] b) = φ s i₁ j₁ * ψ b i₂ j₂ := rfl

/-- Kronecker-product evaluation of a matrix `M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)` under a
linear map `φ : S →ₗ[ℂ] M_p(ℂ)` and a linear map `ψ : B →ₗ[ℂ] M_q(ℂ)`, valued in
`CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ`. -/
def opSysTensorKronEval {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {S : Submodule ℂ A}
    {n p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ)
    (M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.of fun r c ↦ opSysTensorKronEntry φ ψ r.2.1 c.2.1 r.2.2 c.2.2 (M r.1 c.1))

@[simp, grind =] theorem opSysTensorKronEval_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {n p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ)
    (M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) (r c : Fin n × Fin p × Fin q) :
    opSysTensorKronEval φ ψ M r c =
      opSysTensorKronEntry φ ψ r.2.1 c.2.1 r.2.2 c.2.2 (M r.1 c.1) := rfl

theorem opSysTensorKronEval_tmul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {n p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ) (s : Fin n → Fin n → S) (b : Fin n → Fin n → B)
    (r c : Fin n × Fin p × Fin q) :
    opSysTensorKronEval φ ψ (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ s i j ⊗ₜ[ℂ] b i j)) r c =
      φ (s r.1 c.1) r.2.1 c.2.1 * ψ (b r.1 c.1) r.2.2 c.2.2 := rfl

private lemma opSysTensorKronEval_add {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {n p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ) (M N : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    opSysTensorKronEval φ ψ (M + N) = opSysTensorKronEval φ ψ M + opSysTensorKronEval φ ψ N := by
  ext r c; simp

private lemma opSysTensorKronEval_smul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {n p q : ℕ} (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
    (ψ : B →ₗ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ) (z : ℂ)
    (M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    opSysTensorKronEval φ ψ (z • M) = z • opSysTensorKronEval φ ψ M := by ext r c; simp

/-- The **minimal operator system tensor cone** $C_n^{\min}(S, B)$: matrices `M ∈ M_n(S ⊗ B)` whose
Kronecker amplification under every UCP `φ : S → M_p(ℂ)` and UCP `ψ : B → M_q(ℂ)` is positive. -/
def OpSysTensorMinCone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    Set (CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :=
  {M | ∀ (p q : ℕ) (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
      (ψ : B →CP CStarMatrix (Fin q) (Fin q) ℂ),
      S.IsUCPOn hS φ → ψ 1 = 1 → 0 ≤ opSysTensorKronEval φ ψ.toLinearMap M}

/-- Membership characterization for `Submodule.OpSysTensorMinCone`. -/
@[simp, grind =] theorem mem_opSysTensorMinCone_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} :
    M ∈ OpSysTensorMinCone S hS B n ↔
      ∀ (p q : ℕ) (φ : S →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ)
        (ψ : B →CP CStarMatrix (Fin q) (Fin q) ℂ),
        S.IsUCPOn hS φ → ψ 1 = 1 → 0 ≤ opSysTensorKronEval φ ψ.toLinearMap M := Iff.rfl

/-- Scalar congruence `α^* (P ⊗ Q) α` in `CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)` for matrices
`P ∈ M_p(S)`, `Q ∈ M_q(B)`, and `α : Matrix (Fin p × Fin q) (Fin n) ℂ`. -/
def opSysTensorCongr {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {S : Submodule ℂ A}
    {p q n : ℕ} (P : CStarMatrix (Fin p) (Fin p) S) (Q : CStarMatrix (Fin q) (Fin q) B)
    (α : Matrix (Fin p × Fin q) (Fin n) ℂ) : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    ∑ u : Fin p × Fin q, ∑ v : Fin p × Fin q,
      (star (α u i) * α v j) • (P u.1 v.1 ⊗ₜ[ℂ] Q u.2 v.2))

@[simp, grind =] theorem opSysTensorCongr_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {S : Submodule ℂ A} {p q n : ℕ} (P : CStarMatrix (Fin p) (Fin p) S)
    (Q : CStarMatrix (Fin q) (Fin q) B) (α : Matrix (Fin p × Fin q) (Fin n) ℂ) (i j : Fin n) :
    opSysTensorCongr P Q α i j =
      ∑ u : Fin p × Fin q, ∑ v : Fin p × Fin q,
        (star (α u i) * α v j) • (P u.1 v.1 ⊗ₜ[ℂ] Q u.2 v.2) := rfl

/-- The **algebraic maximal tensor cone** $D_n^{\max}(S, B)$: finite sums of scalar congruences
`α^* (P ⊗ Q) α` with `P ∈ M_p(S)_+` and `Q ∈ M_q(B)_+`. -/
def OpSysTensorAlgMaxCone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (n : ℕ) : Set (CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :=
  (AddSubmonoid.closure {X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) |
    ∃ (p q : ℕ) (P : CStarMatrix (Fin p) (Fin p) S) (Q : CStarMatrix (Fin q) (Fin q) B)
      (α : Matrix (Fin p × Fin q) (Fin n) ℂ),
      0 ≤ P.map S.subtype ∧ 0 ≤ Q ∧ X = opSysTensorCongr P Q α} : Set _)

/-- Definitional unfolding of `Submodule.OpSysTensorAlgMaxCone`. -/
theorem opSysTensorAlgMaxCone_def {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (n : ℕ) :
    OpSysTensorAlgMaxCone S B n =
      (AddSubmonoid.closure {X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) |
        ∃ (p q : ℕ) (P : CStarMatrix (Fin p) (Fin p) S) (Q : CStarMatrix (Fin q) (Fin q) B)
          (α : Matrix (Fin p × Fin q) (Fin n) ℂ),
          0 ≤ P.map S.subtype ∧ 0 ≤ Q ∧ X = opSysTensorCongr P Q α} : Set _) := rfl

/-- The identity matrix `I_n ⊗ (1_S ⊗ 1_B)` in `CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)`. -/
def opSysTensorUnit {A : Type*} [CStarAlgebra A] (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] (n : ℕ) : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ (⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B))

@[simp, grind =] theorem opSysTensorUnit_apply {A : Type*} [CStarAlgebra A] (S : Submodule ℂ A)
    (hS : PaperLib.Submodule.IsOperatorSystem S) (B : Type*) [CStarAlgebra B] (n : ℕ)
    (i j : Fin n) :
    opSysTensorUnit S hS B n i j =
      if i = j then (⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B) else 0 := by
  by_cases h : i = j
  · subst h; simp [opSysTensorUnit]
  · simp [opSysTensorUnit, h, Matrix.diagonal_apply_ne]

/-- The **Archimedean maximal operator system tensor cone** $C_n^{\max}(S, B)$: matrices `M` such
that `M + ε • (I_n ⊗ (1_S ⊗ 1_B)) ∈ D_n^{\max}(S, B)` for every `ε > 0`. -/
def OpSysTensorMaxCone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    Set (CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :=
  {M | ∀ ε : ℝ, 0 < ε → M + (ε : ℂ) • opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n}

/-- Membership characterization for `Submodule.OpSysTensorMaxCone`. -/
@[simp, grind =] theorem mem_opSysTensorMaxCone_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} :
    M ∈ OpSysTensorMaxCone S hS B n ↔
      ∀ ε : ℝ, 0 < ε → M + (ε : ℂ) • opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n :=
  Iff.rfl

private lemma kron_nonneg_of_nonneg {p q : ℕ} {X : CStarMatrix (Fin p) (Fin p) ℂ}
    {Y : CStarMatrix (Fin q) (Fin q) ℂ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun u v : Fin p × Fin q ↦ X u.1 v.1 * Y u.2 v.2) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY
  let K : CStarMatrix (Fin p × Fin q) (Fin p × Fin q) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun u v ↦ R u.1 v.1 * T u.2 v.2)
  have hK : star K * K = CStarMatrix.ofMatrix
      (Matrix.of fun u v : Fin p × Fin q ↦ (star R * R) u.1 v.1 * (star T * T) u.2 v.2) := by
    ext u v
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, K, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, star_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  exact hK ▸ star_mul_self_nonneg K

private lemma finProdFinEquiv_sum_congr {p q : ℕ}
    (M : CStarMatrix (Fin (p * q)) (Fin (p * q)) ℂ) (w : Fin (p * q) → ℂ)
    (X : CStarMatrix (Fin p × Fin q) (Fin p × Fin q) ℂ)
    (hX : ∀ i j, M (finProdFinEquiv i) (finProdFinEquiv j) = X i j) (hpos : 0 ≤ X) :
    0 ≤ ∑ i, ∑ j, star (w i) * M i j * w j := by
  have h1 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hpos (fun x ↦ w (finProdFinEquiv x))
  have heq : (∑ i, ∑ j, star (w i) * M i j * w j) =
      ∑ i, ∑ j, star (w (finProdFinEquiv i)) * X i j * w (finProdFinEquiv j) := by
    symm; rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hX i j]
  exact heq.symm ▸ h1

private lemma sum6_reorder {α₁ α₂ α₃ α₄ α₅ α₆ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype α₅] [Fintype α₆] (F : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
      ∑ e, ∑ b, ∑ f, ∑ d, ∑ a, ∑ c, F a b c d e f := by
  have h1 : ∀ a b c, (∑ d, ∑ e, ∑ f, F a b c d e f) = ∑ e, ∑ f, ∑ d, F a b c d e f := fun a b c ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ a, (∑ b, ∑ c, ∑ e, ∑ f, ∑ d, F a b c d e f) =
      ∑ e, ∑ b, ∑ f, ∑ d, ∑ c, F a b c d e f := fun a ↦ by
    calc (∑ b, ∑ c, ∑ e, ∑ f, ∑ d, F a b c d e f)
      _ = ∑ b, ∑ e, ∑ c, ∑ f, ∑ d, F a b c d e f := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, F a b c d e f := Finset.sum_comm
      _ = ∑ e, ∑ b, ∑ f, ∑ c, ∑ d, F a b c d e f :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e, ∑ b, ∑ f, ∑ d, ∑ c, F a b c d e f := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h2]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm

private lemma kronEval_congr_nonneg {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n p q p' q' : ℕ}
    (φ : S →ₗ[ℂ] CStarMatrix (Fin p') (Fin p') ℂ)
    (ψ : B →CP CStarMatrix (Fin q') (Fin q') ℂ)
    (hφ : PaperLib.Submodule.IsCompletelyPositiveOn S φ)
    {P : CStarMatrix (Fin p) (Fin p) S} {Q : CStarMatrix (Fin q) (Fin q) B}
    (hP : 0 ≤ P.map S.subtype) (hQ : 0 ≤ Q) (α : Matrix (Fin p × Fin q) (Fin n) ℂ) :
    0 ≤ opSysTensorKronEval φ ψ.toLinearMap (opSysTensorCongr P Q α) := by
  have hφP : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv (P.map φ) :=
    (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (hφ p P hP)
  have hψQ : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv (Q.map ψ) :=
    (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (ψ.map_cstarMatrix_nonneg Q hQ)
  have hK := kron_nonneg_of_nonneg
    (p := p * p') (q := q * q')
    (X := CStarMatrix.ofMatrix (Matrix.of fun u v : Fin (p * p') ↦
      CStarMatrix.blockNonUnitalStarAlgEquiv (P.map φ) (finProdFinEquiv.symm u)
        (finProdFinEquiv.symm v)))
    (Y := CStarMatrix.ofMatrix (Matrix.of fun u v : Fin (q * q') ↦
      CStarMatrix.blockNonUnitalStarAlgEquiv (Q.map ψ) (finProdFinEquiv.symm u)
        (finProdFinEquiv.symm v)))
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w ↦
      finProdFinEquiv_sum_congr _ w _ (fun i j ↦ by
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]) hφP)
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w ↦
      finProdFinEquiv_sum_congr _ w _ (fun i j ↦ by
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]) hψQ)
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
  let v : Fin (p * p') × Fin (q * q') → ℂ := fun idx ↦
    let ip := finProdFinEquiv.symm idx.1
    let jq := finProdFinEquiv.symm idx.2
    ∑ r : Fin n, α (ip.1, jq.1) r * w (r, ip.2, jq.2)
  have hqv := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hK v
  have hentry (r c : Fin n × Fin p' × Fin q') :
      opSysTensorKronEval φ ψ.toLinearMap (opSysTensorCongr P Q α) r c =
      ∑ u : Fin p × Fin q, ∑ v : Fin p × Fin q,
        star (α u r.1) * α v c.1 * (φ (P u.1 v.1) r.2.1 c.2.1 * ψ (Q u.2 v.2) r.2.2 c.2.2) := by
    simp only [opSysTensorKronEval_apply, opSysTensorCongr_apply, map_sum, map_smul,
      opSysTensorKronEntry_tmul, smul_eq_mul]; rfl
  let V (u : (Fin p × Fin p') × (Fin q × Fin q')) : ℂ :=
    ∑ r₁ : Fin n, α (u.1.1, u.2.1) r₁ * w (r₁, u.1.2, u.2.2)
  have hrhs_eq : (∑ idx₁, ∑ idx₂, star (v idx₁) *
        (CStarMatrix.blockNonUnitalStarAlgEquiv (P.map φ) (finProdFinEquiv.symm idx₁.1)
            (finProdFinEquiv.symm idx₂.1) *
          CStarMatrix.blockNonUnitalStarAlgEquiv (Q.map ψ) (finProdFinEquiv.symm idx₁.2)
            (finProdFinEquiv.symm idx₂.2)) * v idx₂) =
      ∑ a : (Fin p × Fin p') × (Fin q × Fin q'),
        ∑ b : (Fin p × Fin p') × (Fin q × Fin q'),
          star (V a) * (φ (P a.1.1 b.1.1) a.1.2 b.1.2 * ψ (Q a.2.1 b.2.1) a.2.2 b.2.2) * V b := by
    rw [← Equiv.sum_comp (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, v, V, Equiv.symm_apply_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply]
  have hmain : (∑ r, ∑ c, star (w r) *
        opSysTensorKronEval φ ψ.toLinearMap (opSysTensorCongr P Q α) r c * w c) =
      ∑ a : (Fin p × Fin p') × (Fin q × Fin q'),
        ∑ b : (Fin p × Fin p') × (Fin q × Fin q'),
          star (V a) * (φ (P a.1.1 b.1.1) a.1.2 b.1.2 * ψ (Q a.2.1 b.2.1) a.2.2 b.2.2) * V b := by
    have hsplit (f : (Fin p × Fin p') × (Fin q × Fin q') → ℂ) :
        ∑ a, f a = ∑ u : Fin p × Fin q, ∑ x : Fin p' × Fin q', f ((u.1, x.1), (u.2, x.2)) := by
      let e4 : (Fin p × Fin q) × (Fin p' × Fin q') ≃ (Fin p × Fin p') × (Fin q × Fin q') :=
        { toFun := fun t ↦ ((t.1.1, t.2.1), (t.1.2, t.2.2))
          invFun := fun t ↦ ((t.1.1, t.2.1), (t.1.2, t.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]; rfl
    rw [hsplit]
    conv_rhs => arg 2; ext u; arg 2; ext x; rw [hsplit]
    simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    conv_lhs => arg 2; ext r₁; arg 2; ext x; rw [Fintype.sum_prod_type]
    trans (∑ u : Fin p × Fin q, ∑ x : Fin p' × Fin q',
      ∑ v : Fin p × Fin q, ∑ y : Fin p' × Fin q',
        (∑ r₁ : Fin n, star (w (r₁, x)) * star (α u r₁)) *
          (φ (P u.1 v.1) x.1 y.1 * ψ (Q u.2 v.2) x.2 y.2) *
          (∑ c₁ : Fin n, α v c₁ * w (c₁, y)))
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ r₁ : Fin n, ∑ x : Fin p' × Fin q', ∑ c₁ : Fin n, ∑ y : Fin p' × Fin q',
              ∑ u : Fin p × Fin q, ∑ v : Fin p × Fin q,
                star (w (r₁, x)) * (star (α u r₁) * α v c₁ *
                  (φ (P u.1 v.1) x.1 y.1 * ψ (Q u.2 v.2) x.2 y.2)) * w (c₁, y))
        _ = ∑ r₁ : Fin n, ∑ x : Fin p' × Fin q', ∑ c₁ : Fin n, ∑ y : Fin p' × Fin q',
              ∑ u : Fin p × Fin q, ∑ v : Fin p × Fin q,
                star (w (r₁, x)) * star (α u r₁) *
                  (φ (P u.1 v.1) x.1 y.1 * ψ (Q u.2 v.2) x.2 y.2) *
                  (α v c₁ * w (c₁, y)) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ u : Fin p × Fin q, ∑ x : Fin p' × Fin q', ∑ v : Fin p × Fin q,
              ∑ y : Fin p' × Fin q', ∑ r₁ : Fin n, ∑ c₁ : Fin n,
                star (w (r₁, x)) * star (α u r₁) *
                  (φ (P u.1 v.1) x.1 y.1 * ψ (Q u.2 v.2) x.2 y.2) * (α v c₁ * w (c₁, y)) :=
            sum6_reorder _
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hstar : star (V ((u.1, x.1), (u.2, x.2))) =
          ∑ r₁ : Fin n, star (w (r₁, x)) * star (α u r₁) := by
        simp only [V, star_sum, star_mul]
      rw [hstar]
  exact (hmain.trans hrhs_eq.symm).symm ▸ hqv

/-- Every matrix in the maximal operator system tensor cone belongs to the minimal tensor cone:
$C_n^{\max}(S, B) \subseteq C_n^{\min}(S, B)$. -/
theorem opSysTensorMaxCone_subset_minCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    OpSysTensorMaxCone S hS B n ⊆ OpSysTensorMinCone S hS B n := by
  intro M hM p q φ ψ hφ hψ1
  have halg : ∀ X ∈ OpSysTensorAlgMaxCone S B n, 0 ≤ opSysTensorKronEval φ ψ.toLinearMap X := by
    intro X hX
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hX
    · rintro _ ⟨p₀, q₀, P, Q, α, hP, hQ, rfl⟩
      exact kronEval_congr_nonneg φ ψ hφ.2 hP hQ α
    · have h0 : opSysTensorKronEval φ ψ.toLinearMap
          (0 : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) = 0 := by ext r c; simp
      rw [h0]
    · intro X₁ X₂ _ _ h₁ h₂; rw [opSysTensorKronEval_add]; exact add_nonneg h₁ h₂
  have hunit : opSysTensorKronEval φ ψ.toLinearMap (opSysTensorUnit S hS B n) = 1 := by
    ext r c
    rw [opSysTensorKronEval_apply, opSysTensorUnit_apply]
    by_cases hrc : r.1 = c.1
    · simp only [hrc, ↓reduceIte, opSysTensorKronEntry_tmul]
      change φ ⟨1, hS.one_mem⟩ r.2.1 c.2.1 * ψ 1 r.2.2 c.2.2 =
        (1 : CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ) r c
      rw [hφ.1, hψ1]
      simp only [CStarMatrix.one_apply, Prod.ext_iff, hrc, true_and]
      split_ifs <;> simp_all
    · simp [hrc, Prod.ext_iff]
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
  let U : CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ :=
    opSysTensorKronEval φ ψ.toLinearMap M
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ ∑ r, ∑ c, star (w r) *
        (U + (((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
          (1 : CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ))) r c * w c)
      Filter.atTop (𝓝 (∑ r, ∑ c, star (w r) * U r c * w c)) := by
    refine tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun c _ ↦ ?_
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (((1 / (m + 1 : ℝ) : ℝ) : ℂ))) Filter.atTop (𝓝 0) := by
      have hr : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hEntry : Filter.Tendsto (fun m : ℕ ↦
        (U + (((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
          (1 : CStarMatrix (Fin n × Fin p × Fin q) (Fin n × Fin p × Fin q) ℂ))) r c)
        Filter.atTop (𝓝 (U r c)) := by
      simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    exact (tendsto_const_nhds.mul hEntry).mul tendsto_const_nhds
  exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ by
    have hpos := halg _ (hM (1 / (m + 1 : ℝ)) (by positivity))
    rw [opSysTensorKronEval_add, opSysTensorKronEval_smul, hunit] at hpos
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hpos w)

/-- Equality of the minimal and maximal operator system tensor cones for `(S, B)` at all matrix
levels `n : ℕ`. -/
def IsMinMaxTensorEq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : Prop :=
  ∀ n : ℕ, OpSysTensorMinCone S hS B n = OpSysTensorMaxCone S hS B n

theorem isMinMaxTensorEq_def {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    S.IsMinMaxTensorEq hS B ↔ ∀ n : ℕ, OpSysTensorMinCone S hS B n = OpSysTensorMaxCone S hS B n :=
  Iff.rfl

@[simp, grind =] theorem isMinMaxTensorEq_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    S.IsMinMaxTensorEq hS B ↔ ∀ n : ℕ, OpSysTensorMinCone S hS B n = OpSysTensorMaxCone S hS B n :=
  Iff.rfl

/-- An operator system `S ≤ A` is **$C^*$-nuclear** (at universe level `v`) if
$S \otimes_{\min} B = S \otimes_{\max} B$ for every unital $C^*$-algebra `B : Type v`. -/
def IsCStarNuclear.{u, v} {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) : Prop :=
  ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], S.IsMinMaxTensorEq hS B

theorem isCStarNuclear_def.{u, v} {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) :
    S.IsCStarNuclear.{u, v} hS ↔
      ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
        S.IsMinMaxTensorEq hS B := Iff.rfl

@[simp, grind =] theorem isCStarNuclear_iff.{u, v} {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) :
    S.IsCStarNuclear.{u, v} hS ↔
      ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
        S.IsMinMaxTensorEq hS B := Iff.rfl

private lemma isMinMaxTensorEq_of_isUCOIso {A₁ A₂ B : Type*} [CStarAlgebra A₁] [PartialOrder A₁]
    [StarOrderedRing A₁] [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A₁} {T : Submodule ℂ A₂} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {hT : PaperLib.Submodule.IsOperatorSystem T}
    {e : S ≃ₗ[ℂ] T} (he : IsUCOIso S T hS hT e) (hEq : S.IsMinMaxTensorEq hS B) :
    T.IsMinMaxTensorEq hT B := fun n ↦ by
  refine Set.Subset.antisymm ?_ (opSysTensorMaxCone_subset_minCone T hT B n)
  intro M hM
  let eB : (T ⊗[ℂ] B) →ₗ[ℂ] (S ⊗[ℂ] B) := TensorProduct.map e.symm.toLinearMap LinearMap.id
  let fB : (S ⊗[ℂ] B) →ₗ[ℂ] (T ⊗[ℂ] B) := TensorProduct.map e.toLinearMap LinearMap.id
  have hfBeB (z : T ⊗[ℂ] B) : fB (eB z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul t b => simp [fB, eB]
    | add _ _ hx hy => simp [hx, hy]
  have hM' : M.map eB ∈ OpSysTensorMinCone S hS B n := fun p q φ ψ hφ hψ1 ↦ by
    have hφ' : T.IsUCPOn hT (φ.comp e.symm.toLinearMap) :=
      ⟨(congrArg φ (he.symm).1).trans hφ.1, fun k X hX ↦ hφ.2 k (X.map e.symm) (he.2.2 k X hX)⟩
    have heq : opSysTensorKronEval φ ψ.toLinearMap (M.map eB) =
        opSysTensorKronEval (φ.comp e.symm.toLinearMap) ψ.toLinearMap M := by
      ext r c; simp only [opSysTensorKronEval_apply, CStarMatrix.map_apply]
      induction M r.1 c.1 using TensorProduct.inductionOn with
      | tmul t b => rfl
      | add _ _ hx hy => simp only [map_add, hx, hy]
    exact heq ▸ hM p q (φ.comp e.symm.toLinearMap) ψ hφ' hψ1
  rw [hEq n] at hM'
  intro ε hε
  have hmem := hM' ε hε
  have hmap : ∀ X ∈ OpSysTensorAlgMaxCone S B n, X.map fB ∈ OpSysTensorAlgMaxCone T B n := by
    intro X hX
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hX
    · rintro _ ⟨p, q, P, Q, α, hP, hQ, rfl⟩
      refine AddSubmonoid.subset_closure ⟨p, q, P.map e, Q, α, he.2.1 p P hP, hQ, ?_⟩
      ext i j; simp [opSysTensorCongr, fB, map_sum, map_smul]
    · have h0 : (0 : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)).map fB = 0 := by ext i j; simp
      exact h0 ▸ zero_mem _
    · intro X₁ X₂ _ _ h₁ h₂
      have ha : (X₁ + X₂).map fB = X₁.map fB + X₂.map fB := by ext i j; simp
      exact ha ▸ add_mem h₁ h₂
  have hrec : (M.map eB + (ε : ℂ) • opSysTensorUnit S hS B n).map fB =
      M + (ε : ℂ) • opSysTensorUnit T hT B n := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, map_add,
      map_smul, hfBeB, opSysTensorUnit, CStarMatrix.ofMatrix_apply]
    congr 2; by_cases hij : i = j
    · subst hij; simp [fB, he.1]
    · simp [Matrix.diagonal_apply_ne _ hij]
  exact hrec ▸ hmap _ hmem

/-- `IsCStarNuclear` is invariant under unital complete order isomorphisms. -/
theorem IsUCOIso.isCStarNuclear_iff.{u₁, u₂, v} {A₁ : Type u₁} {A₂ : Type u₂}
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    {S : Submodule ℂ A₁} {T : Submodule ℂ A₂} {hS : PaperLib.Submodule.IsOperatorSystem S}
    {hT : PaperLib.Submodule.IsOperatorSystem T}
    {e : S ≃ₗ[ℂ] T} (he : IsUCOIso S T hS hT e) :
    S.IsCStarNuclear.{u₁, v} hS ↔ T.IsCStarNuclear.{u₂, v} hT :=
  ⟨fun h B _ _ _ ↦ isMinMaxTensorEq_of_isUCOIso he (h B),
   fun h B _ _ _ ↦ isMinMaxTensorEq_of_isUCOIso he.symm (h B)⟩

private lemma opSysTensorUnit_mem_algMaxCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n := by
  let P : CStarMatrix (Fin n) (Fin n) S :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ ⟨1, hS.one_mem⟩)
  let α : Matrix (Fin n × Fin 1) (Fin n) ℂ := Matrix.of fun u j ↦ if u.1 = j then 1 else 0
  have hP : 0 ≤ P.map S.subtype := by
    have h1 : P.map S.subtype = 1 := by
      ext i j; by_cases hij : i = j <;> simp [P, CStarMatrix.one_apply, hij]
    exact h1 ▸ zero_le_one
  refine AddSubmonoid.subset_closure ⟨n, 1, P, (1 : CStarMatrix (Fin 1) (Fin 1) B), α, hP,
    zero_le_one, ?_⟩
  ext i j
  simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_one, α, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  by_cases hij : i = j
  · subst hij; simp [opSysTensorUnit, P]
  · simp [opSysTensorUnit, P, Matrix.diagonal_apply_ne _ hij]

private lemma smul_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} (hX : X ∈ OpSysTensorAlgMaxCone S B n) :
    (r : ℂ) • X ∈ OpSysTensorAlgMaxCone S B n := by
  refine AddSubmonoid.closure_induction ?_ (by rw [smul_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂) hX
  rintro _ ⟨p, q, P, Q, α, hP, hQ, rfl⟩
  refine AddSubmonoid.subset_closure ⟨p, q, P, Q, (Real.sqrt r : ℂ) • α, hP, hQ, ?_⟩
  ext i j; simp only [CStarMatrix.smul_apply, opSysTensorCongr_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1; rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr
  calc (r : ℂ) * (star (α u i) * α v j) =
        (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) * (star (α u i) * α v j) := by rw [hsq]
    _ = star (α u i) * (Real.sqrt r : ℂ) * ((Real.sqrt r : ℂ) * α v j) := by ring

private lemma cstarMatrix_sum_tmul_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n p : ℕ} (P : CStarMatrix (Fin p) (Fin p) S) (hP : 0 ≤ P.map S.subtype)
    (Q : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin p) (Fin p) B)) (hQ : 0 ≤ Q) :
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
      ∑ a : Fin p, ∑ b : Fin p, P a b ⊗ₜ[ℂ] Q i j a b) ∈ OpSysTensorAlgMaxCone S B n := by
  let Q' : CStarMatrix (Fin (n * p)) (Fin (n * p)) B :=
    CStarMatrix.ofMatrix (Matrix.of fun u v ↦
      CStarMatrix.blockNonUnitalStarAlgEquiv Q (finProdFinEquiv.symm u) (finProdFinEquiv.symm v))
  have hQ' : 0 ≤ Q' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w ↦ by
    have h1 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Q).mpr hQ) (fun x ↦ w (finProdFinEquiv x))
    have heq : (∑ u, ∑ v, star (w u) * Q' u v * w v) =
        ∑ u, ∑ v, star (w (finProdFinEquiv u)) *
          CStarMatrix.blockNonUnitalStarAlgEquiv Q u v * w (finProdFinEquiv v) := by
      rw [← Equiv.sum_comp finProdFinEquiv]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp finProdFinEquiv]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp only [Q', CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    exact heq.symm ▸ h1
  let α : Matrix (Fin p × Fin (n * p)) (Fin n) ℂ :=
    Matrix.of fun u j ↦ if u.2 = finProdFinEquiv (j, u.1) then 1 else 0
  refine AddSubmonoid.subset_closure ⟨p, n * p, P, Q', α, hP, hQ', ?_⟩
  ext i j
  simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, α, Matrix.of_apply,
    CStarMatrix.ofMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (i, a)) (fun _ _ hr ↦ by simp [hr])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (j, b)) (fun _ _ hc ↦ by simp [hc])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, star_one, mul_one, one_smul, Q', CStarMatrix.ofMatrix_apply,
    Matrix.of_apply, Equiv.symm_apply_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]

private lemma single_tmul_add_unit_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ} (i j : Fin n) (x : S)
    (y : B)
    (r : ℝ) (hr : 0 < r) (hx : ‖(x : A)‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    CStarMatrix.ofMatrix (Matrix.of fun u v ↦
      (if u = i ∧ v = j then x ⊗ₜ[ℂ] y else 0) +
      (if u = j ∧ v = i then ⟨star (x : A), hS.star_mem x.2⟩ ⊗ₜ[ℂ] star y else 0)) +
    ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n := by
  classical
  let s : S := ((r⁻¹ : ℝ) : ℂ) • x
  have hs : ‖(s : A)‖ ≤ 1 := by
    change ‖((r⁻¹ : ℝ) : ℂ) • (x : A)‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_one₀ hr).mpr hx
  let P₁ : CStarMatrix (Fin 2) (Fin 2) S :=
    CStarMatrix.twoByTwo ⟨1, hS.one_mem⟩ s ⟨star (s : A), hS.star_mem s.2⟩ ⟨1, hS.one_mem⟩
  let P₂ : CStarMatrix (Fin 2) (Fin 2) S :=
    CStarMatrix.twoByTwo ⟨1, hS.one_mem⟩ (-s) ⟨star (-s : A), hS.star_mem (-s).2⟩ ⟨1, hS.one_mem⟩
  let Q₁ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 y (star y) 1
  let Q₂ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 (-y) (star (-y)) 1
  have hP₁ : 0 ≤ P₁.map S.subtype := by
    have hsub : P₁.map S.subtype = CStarMatrix.twoByTwo 1 (s : A) (star (s : A)) 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    exact hsub ▸ (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one (s : A)).mpr hs
  have hP₂ : 0 ≤ P₂.map S.subtype := by
    have hsub : P₂.map S.subtype = CStarMatrix.twoByTwo 1 (-(s : A)) (star (-(s : A))) 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    exact hsub ▸ (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one _).mpr (by simpa using hs)
  have hQ₁ : 0 ≤ Q₁ := (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one y).mpr hy
  have hQ₂ : 0 ≤ Q₂ :=
    (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one (-y)).mpr (by simpa using hy)
  let α : Matrix (Fin 2 × Fin 2) (Fin n) ℂ := Matrix.of fun u k ↦
    (if u = (0, 0) ∧ k = i then 1 else 0) + (if u = (1, 1) ∧ k = j then 1 else 0)
  have hbase : opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α ∈
      OpSysTensorAlgMaxCone S B n :=
    add_mem (AddSubmonoid.subset_closure ⟨2, 2, P₁, Q₁, α, hP₁, hQ₁, rfl⟩)
      (AddSubmonoid.subset_closure ⟨2, 2, P₂, Q₂, α, hP₂, hQ₂, rfl⟩)
  let cDiag : Fin n → ℝ := fun u ↦ 4 - (if u = i then 1 else 0) - (if u = j then 1 else 0)
  have hcDiag_nn (u : Fin n) : 0 ≤ cDiag u := by
    dsimp only [cDiag]; split_ifs <;> norm_num
  let Pd : CStarMatrix (Fin n) (Fin n) S :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun u : Fin n ↦ ((cDiag u : ℝ) : ℂ) • ⟨1, hS.one_mem⟩)
  have hPd : 0 ≤ Pd.map S.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have hsum : (∑ u : Fin n, ∑ v : Fin n, star (w u) * (Pd.map S.subtype) u v * w v) =
        ∑ u : Fin n, cDiag u • (star (w u) * w u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Pd, Matrix.diagonal_apply_ne _ hv.symm])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      simp [Pd, Matrix.diagonal_apply_eq]
    rw [hsum]; exact Finset.sum_nonneg fun u _ ↦ smul_nonneg (hcDiag_nn u) (star_mul_self_nonneg _)
  let β : Matrix (Fin n × Fin 1) (Fin n) ℂ := Matrix.of fun u k ↦ if u.1 = k then 1 else 0
  have hPd_mem : opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β ∈
      OpSysTensorAlgMaxCone S B n :=
    AddSubmonoid.subset_closure ⟨n, 1, Pd, 1, β, hPd, zero_le_one, rfl⟩
  have hcomb : ((r / 2 : ℝ) : ℂ) • (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) +
      (r : ℂ) • opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β ∈
      OpSysTensorAlgMaxCone S B n :=
    add_mem (smul_mem_algMaxCone (r := r / 2) (by positivity) hbase)
      (smul_mem_algMaxCone (r := r) hr.le hPd_mem)
  have heq : ((r / 2 : ℝ) : ℂ) • (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) +
      (r : ℂ) • opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β =
      CStarMatrix.ofMatrix (Matrix.of fun u v ↦
        (if u = i ∧ v = j then x ⊗ₜ[ℂ] y else 0) +
        (if u = j ∧ v = i then ⟨star (x : A), hS.star_mem x.2⟩ ⊗ₜ[ℂ] star y else 0)) +
      ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n := by
    have hrs : (r : ℂ) • s = x := by
      ext; change (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • (x : A)) = (x : A)
      rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ hr.ne', one_smul]
    have hrs_star : (r : ℂ) • (⟨star (s : A), hS.star_mem s.2⟩ : S) =
        ⟨star (x : A), hS.star_mem x.2⟩ := by
      ext; change (r : ℂ) • star (((r⁻¹ : ℝ) : ℂ) • (x : A)) = star (x : A)
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_smul]
      norm_cast; rw [mul_inv_cancel₀ hr.ne', one_smul]
    have hneg1 : (-s) ⊗ₜ[ℂ] (-y) = s ⊗ₜ[ℂ] y := by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    have hneg2 : (⟨star (-s : A), hS.star_mem (-s).2⟩ : S) ⊗ₜ[ℂ] star (-y) =
        ⟨star (s : A), hS.star_mem s.2⟩ ⊗ₜ[ℂ] star y := by
      have hst : (⟨star (-s : A), hS.star_mem (-s).2⟩ : S) = -⟨star (s : A), hS.star_mem s.2⟩ := by
        ext; simp
      rw [hst, star_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    have h1s : (r : ℂ) • (s ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
      rw [TensorProduct.smul_tmul', hrs]
    have h1ss : (r : ℂ) • ((⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star y) =
        (⟨star (x : A), hS.star_mem x.2⟩ : S) ⊗ₜ[ℂ] star y := by
      rw [TensorProduct.smul_tmul', hrs_star]
    ext u v
    have hPd_uv : opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β u v =
        if u = v then ((cDiag u : ℝ) : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0 := by
      simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_one, β,
        Matrix.of_apply]
      rw [Finset.sum_eq_single u (fun _ _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun _ _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ v) h)]
      by_cases huv : u = v
      · subst huv; simp [Pd, TensorProduct.smul_tmul']
      · simp [Pd, huv]
    have hbase_uv : (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) u v =
        (if u = i ∧ v = i then (2 : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0) +
        (if u = j ∧ v = j then (2 : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0) +
        (if u = i ∧ v = j then (2 : ℂ) • (s ⊗ₜ[ℂ] y) else 0) +
        (if u = j ∧ v = i then
          (2 : ℂ) • (⟨star (s : A), hS.star_mem s.2⟩ ⊗ₜ[ℂ] star y) else 0) := by
      let u0 : Fin 2 × Fin 2 := (0, 0)
      let u1 : Fin 2 × Fin 2 := (1, 1)
      have hα_zero : ∀ p : Fin 2 × Fin 2, p ≠ u0 → p ≠ u1 → ∀ k : Fin n, α p k = 0 := by
        intro p hp0 hp1 k; simp [α, u0, u1, hp0, hp1]
      have hsum_alpha (P : CStarMatrix (Fin 2) (Fin 2) S) (Q : CStarMatrix (Fin 2) (Fin 2) B) :
          opSysTensorCongr P Q α u v =
            ∑ p ∈ ({u0, u1} : Finset (Fin 2 × Fin 2)),
              ∑ q ∈ ({u0, u1} : Finset (Fin 2 × Fin 2)),
                (star (α p u) * α q v) • (P p.1 q.1 ⊗ₜ[ℂ] Q p.2 q.2) := by
        rw [opSysTensorCongr_apply]
        calc (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
                (star (α p u) * α q v) • (P p.1 q.1 ⊗ₜ[ℂ] Q p.2 q.2))
          _ = ∑ p ∈ ({u0, u1} : Finset (Fin 2 × Fin 2)), ∑ q : Fin 2 × Fin 2,
                (star (α p u) * α q v) • (P p.1 q.1 ⊗ₜ[ℂ] Q p.2 q.2) := by
              refine (Finset.sum_subset (Finset.subset_univ ({u0, u1} : Finset (Fin 2 × Fin 2)))
                fun p _ hp ↦ ?_).symm
              have hp0 : p ≠ u0 := fun h ↦ hp (by simp [h])
              have hp1 : p ≠ u1 := fun h ↦ hp (by simp [h])
              exact Finset.sum_eq_zero fun q _ ↦ by simp [hα_zero p hp0 hp1 u]
          _ = ∑ p ∈ ({u0, u1} : Finset (Fin 2 × Fin 2)),
                ∑ q ∈ ({u0, u1} : Finset (Fin 2 × Fin 2)),
                  (star (α p u) * α q v) • (P p.1 q.1 ⊗ₜ[ℂ] Q p.2 q.2) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              refine (Finset.sum_subset (Finset.subset_univ ({u0, u1} : Finset (Fin 2 × Fin 2)))
                fun q _ hq ↦ ?_).symm
              have hq0 : q ≠ u0 := fun h ↦ hq (by simp [h])
              have hq1 : q ≠ u1 := fun h ↦ hq (by simp [h])
              simp [hα_zero q hq0 hq1 v]
      have hsum_alpha2 (P : CStarMatrix (Fin 2) (Fin 2) S) (Q : CStarMatrix (Fin 2) (Fin 2) B) :
          opSysTensorCongr P Q α u v =
            (star (α u0 u) * α u0 v) • (P 0 0 ⊗ₜ[ℂ] Q 0 0) +
            (star (α u0 u) * α u1 v) • (P 0 1 ⊗ₜ[ℂ] Q 0 1) +
            (star (α u1 u) * α u0 v) • (P 1 0 ⊗ₜ[ℂ] Q 1 0) +
            (star (α u1 u) * α u1 v) • (P 1 1 ⊗ₜ[ℂ] Q 1 1) := by
        rw [hsum_alpha P Q]
        have hu01 : u0 ≠ u1 := by decide
        simp only [Finset.sum_pair hu01, u0, u1]; abel
      rw [CStarMatrix.add_apply, hsum_alpha2 P₁ Q₁, hsum_alpha2 P₂ Q₂]
      have hP1 : P₁ 0 0 = ⟨1, hS.one_mem⟩ ∧ P₁ 0 1 = s ∧
          P₁ 1 0 = ⟨star (s : A), hS.star_mem s.2⟩ ∧ P₁ 1 1 = ⟨1, hS.one_mem⟩ :=
        ⟨rfl, rfl, rfl, rfl⟩
      have hP2 : P₂ 0 0 = ⟨1, hS.one_mem⟩ ∧ P₂ 0 1 = -s ∧
          P₂ 1 0 = ⟨star (-s : A), hS.star_mem (-s).2⟩ ∧ P₂ 1 1 = ⟨1, hS.one_mem⟩ :=
        ⟨rfl, rfl, rfl, rfl⟩
      have hQ1 : Q₁ 0 0 = 1 ∧ Q₁ 0 1 = y ∧ Q₁ 1 0 = star y ∧ Q₁ 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
      have hQ2 : Q₂ 0 0 = 1 ∧ Q₂ 0 1 = -y ∧ Q₂ 1 0 = star (-y) ∧ Q₂ 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
      rw [hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2, hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2,
        hQ1.1, hQ1.2.1, hQ1.2.2.1, hQ1.2.2.2, hQ2.1, hQ2.2.1, hQ2.2.2.1, hQ2.2.2.2, hneg1, hneg2]
      have hα_apply : α u0 u = (if u = i then 1 else 0) ∧ α u0 v = (if v = i then 1 else 0) ∧
          α u1 u = (if u = j then 1 else 0) ∧ α u1 v = (if v = j then 1 else 0) := by
        simp [α, u0, u1]
      have hpair (p q : Prop) [Decidable p] [Decidable q] (z : S ⊗[ℂ] B) :
          (star (if p then (1 : ℂ) else 0) * if q then (1 : ℂ) else 0) • z +
            (star (if p then (1 : ℂ) else 0) * if q then (1 : ℂ) else 0) • z =
            if p ∧ q then (2 : ℂ) • z else 0 := by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, two_smul]
      rw [hα_apply.1, hα_apply.2.1, hα_apply.2.2.1, hα_apply.2.2.2]
      have h4 (a b c d : S ⊗[ℂ] B) :
          (a + b + c + d) + (a + b + c + d) = (a + a) + (d + d) + (b + b) + (c + c) := by abel
      rw [h4, hpair, hpair, hpair, hpair]
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, hbase_uv, hPd_uv,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, opSysTensorUnit]
    have hsmul_if (p : Prop) [Decidable p] (z : S ⊗[ℂ] B) :
        ((r / 2 : ℝ) : ℂ) • (if p then (2 : ℂ) • z else 0) = if p then (r : ℂ) • z else 0 := by
      split_ifs with hp
      · rw [smul_smul]; congr 1; push_cast; ring
      · simp
    simp only [smul_add, hsmul_if, h1s, h1ss]
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      set e1 : S ⊗[ℂ] B := (⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)
      have hdiag_coeff :
          (if u = i ∧ u = i then (r : ℂ) else 0) + (if u = j ∧ u = j then (r : ℂ) else 0) +
            ((r : ℂ) * (cDiag u : ℂ)) = ((4 * r : ℝ) : ℂ) := by
        by_cases hui : u = i <;> by_cases huj : u = j <;> by_cases hij : i = j <;>
          simp [hui, huj, hij, Ne.symm, cDiag] <;> ring
      have hdiag_vec :
          ((if u = i ∧ u = i then (r : ℂ) • e1 else 0) +
            (if u = j ∧ u = j then (r : ℂ) • e1 else 0)) +
            (r : ℂ) • ((cDiag u : ℂ) • e1) = ((4 * r : ℝ) : ℂ) • e1 := by
        rw [← hdiag_coeff, add_smul, add_smul, smul_smul]
        congr 1; congr 1 <;> (split_ifs <;> simp)
      have h5 (a b c d e : S ⊗[ℂ] B) :
          a + b + c + d + e = (a + b + e) + (c + d) := by abel
      rw [h5, hdiag_vec]; abel
    · have h1 : ¬ (u = i ∧ v = i) := fun h ↦ huv (h.1.trans h.2.symm)
      have h2 : ¬ (u = j ∧ v = j) := fun h ↦ huv (h.1.trans h.2.symm)
      simp only [huv, h1, h2, ↓reduceIte, Matrix.diagonal_apply_ne _ huv, smul_zero, add_zero,
        zero_add]
  exact heq ▸ hcomb

private lemma cstar_eq_zero_of_forall_state {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (c : C) (hc : ∀ f : C →ₚ[ℂ] ℂ, f 1 = 1 → f c = 0) : c = 0 := by
  by_cases hnt : Nontrivial C
  · have hst : ∀ φ ∈ TauCeti.stateSpace C, φ c = 0 := fun φ hφ ↦ by
      obtain ⟨f, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
      exact hc f (TauCeti.map_one_of_mem_stateSpace hφ)
    have h1 : 0 ≤ c := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by rw [hst φ hφ]
    have h2 : 0 ≤ -c := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by
      rw [map_neg, hst φ hφ, neg_zero]
    exact le_antisymm (neg_nonneg.mp h2) h1
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim c 0

private lemma cstarMatrix_hermitian_add_unit_mem_algMaxCone {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (E : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) (ι : Type*) [Fintype ι]
    (a : Fin n → Fin n → ι → S) (b : Fin n → Fin n → ι → B)
    (hE : ∀ i j, E i j = ∑ t : ι, a i j t ⊗ₜ[ℂ] b i j t)
    (hE_sa : ∀ i j, E j i = ∑ t : ι, ⟨star (a i j t : A), hS.star_mem (a i j t).2⟩ ⊗ₜ[ℂ]
      star (b i j t))
    (r : ℝ) (hr : 0 < r) (ha : ∀ i j t, ‖(a i j t : A)‖ ≤ r) (hb : ∀ i j t, ‖b i j t‖ ≤ 1) :
    E + ((2 * (n * n * Fintype.card ι : ℕ) * r : ℝ) : ℂ) • opSysTensorUnit S hS B n ∈
      OpSysTensorAlgMaxCone S B n := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ∑ t : ι,
      (CStarMatrix.ofMatrix (Matrix.of fun u v ↦
        (if u = i ∧ v = j then a i j t ⊗ₜ[ℂ] b i j t else 0) +
        (if u = j ∧ v = i then
          ⟨star (a i j t : A), hS.star_mem (a i j t).2⟩ ⊗ₜ[ℂ] star (b i j t) else 0)) +
      ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n)) ∈ OpSysTensorAlgMaxCone S B n :=
    sum_mem fun i _ ↦ sum_mem fun j _ ↦ sum_mem fun t _ ↦
      single_tmul_add_unit_mem_algMaxCone hS i j (a i j t) (b i j t) r hr (ha i j t) (hb i j t)
  have hscaled := smul_mem_algMaxCone (r := 2⁻¹) (by positivity) hsum
  have heq : ((2⁻¹ : ℝ) : ℂ) • (∑ i : Fin n, ∑ j : Fin n, ∑ t : ι,
      (CStarMatrix.ofMatrix (Matrix.of fun u v ↦
        (if u = i ∧ v = j then a i j t ⊗ₜ[ℂ] b i j t else 0) +
        (if u = j ∧ v = i then
          ⟨star (a i j t : A), hS.star_mem (a i j t).2⟩ ⊗ₜ[ℂ] star (b i j t) else 0)) +
      ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n)) =
      E + ((2 * (n * n * Fintype.card ι : ℕ) * r : ℝ) : ℂ) • opSysTensorUnit S hS B n := by
    ext u v
    simp only [CStarMatrix.smul_apply, CStarMatrix.sum_apply, CStarMatrix.add_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ t : ι,
        if u = i ∧ v = j then a i j t ⊗ₜ[ℂ] b i j t else 0) = E u v := by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun t _ ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun j _ hj ↦ Finset.sum_eq_zero fun t _ ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ v) h)]
      simpa using (hE u v).symm
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ t : ι, if u = j ∧ v = i then
          ⟨star (a i j t : A), hS.star_mem (a i j t).2⟩ ⊗ₜ[ℂ] star (b i j t) else 0) = E u v := by
      rw [Finset.sum_eq_single v (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun t _ ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ v) h),
        Finset.sum_eq_single u (fun j _ hj ↦ Finset.sum_eq_zero fun t _ ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h)]
      simpa using (hE_sa v u).symm
    have h3 : (∑ _i : Fin n, ∑ _j : Fin n, ∑ _t : ι,
        ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n u v) =
        ((((n * n * Fintype.card ι : ℕ) : ℝ) * (4 * r) : ℝ) : ℂ) •
          opSysTensorUnit S hS B n u v := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      congr 1; push_cast; ring
    have h12 : E u v + E u v = (2 : ℂ) • E u v := (two_smul ℂ (E u v)).symm
    have hhalf2 : ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; ring
    have hcoeff : ((2⁻¹ : ℝ) : ℂ) *
        ((((n * n * Fintype.card ι : ℕ) : ℝ) * (4 * r) : ℝ) : ℂ) =
        ((2 * (n * n * Fintype.card ι : ℕ) * r : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h12, smul_add, smul_smul, hhalf2, one_smul, smul_smul, hcoeff]
  exact heq ▸ hscaled

private def rank1UCP {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (h : C →ₚ[ℂ] ℂ) : C →CP CStarMatrix (Fin 1) (Fin 1) ℂ where
  toLinearMap :=
    { toFun := fun c ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ h c)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  map_cstarMatrix_nonneg' := fun l Y hY ↦ by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have hY' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hY (fun p ↦ w (p, 0) • (1 : C))
    have hsum : (∑ p : Fin l × Fin 1, ∑ q : Fin l × Fin 1,
          star (w p) * CStarMatrix.blockNonUnitalStarAlgEquiv
            (Y.map fun c ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ h c)) p q * w q) =
        h (∑ p : Fin l, ∑ q : Fin l, star (w (p, 0) • (1 : C)) * Y p q *
          (w (q, 0) • (1 : C))) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, smul_smul, map_smul, smul_eq_mul,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    exact hsum.symm ▸ map_nonneg h hY'

/-- **CPAP / Nuclear-factorization criterion for operator system tensor equality**: if `S ≤ A`
admits approximate UCP-to-CP matrix factorizations `(ψ, η)` through `M_k(ℂ)`, then
$S \otimes_{\min} B = S \otimes_{\max} B$ for every unital $C^*$-algebra `B`. -/
theorem isMinMaxTensorEq_of_commuting_nuclear_extension {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (happrox : ∀ (F : Finset S) {δ : ℝ}, 0 < δ →
      ∃ (k : ℕ) (ψ : S →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
        (η : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] S),
        S.IsUCPOn hS ψ ∧
        (∀ (m : ℕ) (X : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) ℂ)),
          0 ≤ X → 0 ≤ (X.map η).map S.subtype) ∧
        ∀ s ∈ F, ‖(η (ψ s) : A) - (s : A)‖ < δ) :
    S.IsMinMaxTensorEq hS B := by
  classical
  intro n
  refine Set.Subset.antisymm ?_ (opSysTensorMaxCone_subset_minCone S hS B n)
  intro M hM ε hε
  have hex (i j : Fin n) : ∃ (m : ℕ) (s : Fin m → S) (b : Fin m → B),
      M i j = ∑ t : Fin m, s t ⊗ₜ[ℂ] b t := by
    obtain ⟨T, hT⟩ := TensorProduct.exists_finset (M i j)
    refine ⟨T.card, fun t ↦ (T.equivFin.symm t).1.1, fun t ↦ (T.equivFin.symm t).1.2,
      hT.trans ((Finset.sum_coe_sort T _).symm.trans (Equiv.sum_comp T.equivFin.symm _).symm)⟩
  choose mLen sRaw bRaw hM_raw using hex
  let N : ℕ := Finset.univ.sup fun p : Fin n × Fin n ↦ mLen p.1 p.2
  let sPad : Fin n → Fin n → Fin N → S := fun i j t ↦
    if ht : t.1 < mLen i j then
      let b0 := bRaw i j ⟨t.1, ht⟩
      if b0 = 0 then 0 else ((‖b0‖ : ℝ) : ℂ) • sRaw i j ⟨t.1, ht⟩
    else 0
  let bPad : Fin n → Fin n → Fin N → B := fun i j t ↦
    if ht : t.1 < mLen i j then
      let b0 := bRaw i j ⟨t.1, ht⟩
      if b0 = 0 then 0 else ((‖b0‖⁻¹ : ℝ) : ℂ) • b0
    else 0
  have hbPad_norm (i j : Fin n) (t : Fin N) : ‖bPad i j t‖ ≤ 1 := by
    dsimp only [bPad]; split_ifs with ht hb0
    · simp
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
    · simp
  have hM_pad (i j : Fin n) : M i j = ∑ t : Fin N, sPad i j t ⊗ₜ[ℂ] bPad i j t := by
    rw [hM_raw i j]
    have hle : mLen i j ≤ N := Finset.le_sup (f := fun p : Fin n × Fin n ↦ mLen p.1 p.2)
      (Finset.mem_univ (i, j))
    symm
    refine Finset.sum_bij_ne_zero (fun t _ ht ↦ ⟨t.1, by
        by_contra h; simp [sPad, h] at ht⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun t₁ t₂ _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ ht ↦ ?_)
      (fun t _ ht ↦ ?_)
    · have hlt : t.1 < N := lt_of_lt_of_le t.2 hle
      refine ⟨⟨t.1, hlt⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
      intro h0; apply ht
      have hb0 : bRaw i j t ≠ 0 := fun hb ↦ ht (by simp [hb])
      have hterm : sPad i j ⟨t.1, hlt⟩ ⊗ₜ[ℂ] bPad i j ⟨t.1, hlt⟩ = sRaw i j t ⊗ₜ[ℂ] bRaw i j t := by
        simp only [sPad, bPad, t.2, ↓reduceDIte, hb0, ↓reduceIte, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul]
        rw [show ((‖bRaw i j t‖⁻¹ : ℝ) : ℂ) * ((‖bRaw i j t‖ : ℝ) : ℂ) = 1 by
          exact_mod_cast inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul]
      exact hterm ▸ h0
    · have hlt : t.1 < mLen i j := by by_contra h; simp [sPad, h] at ht
      have hb0 : bRaw i j ⟨t.1, hlt⟩ ≠ 0 := fun hb ↦ by simp [sPad, hlt, hb] at ht
      simp only [sPad, bPad, hlt, ↓reduceDIte, hb0, ↓reduceIte, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul]
      rw [show ((‖bRaw i j ⟨t.1, hlt⟩‖⁻¹ : ℝ) : ℂ) * ((‖bRaw i j ⟨t.1, hlt⟩‖ : ℝ) : ℂ) = 1 by
        exact_mod_cast inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul]
  let Fset : Finset S :=
    (Finset.univ.biUnion fun i : Fin n ↦ Finset.univ.biUnion fun j : Fin n ↦
      Finset.univ.image fun t : Fin N ↦ sPad i j t) ∪
    (Finset.univ.biUnion fun i : Fin n ↦ Finset.univ.biUnion fun j : Fin n ↦
      Finset.univ.image fun t : Fin N ↦ (⟨star (sPad i j t : A), hS.star_mem (sPad i j t).2⟩ : S))
  let denom : ℝ := max 1 (2 * (n * n * N : ℕ))
  have hdenom_pos : 0 < denom := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := ε / denom
  have hδ : 0 < δ := div_pos hε hdenom_pos
  obtain ⟨k, ψ, η, hψ_ucp, hη_cp, hF⟩ := happrox Fset hδ
  let ψB : (S ⊗[ℂ] B) →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
    TensorProduct.lift
      { toFun := fun s ↦
          { toFun := fun b ↦ (ψ s).map (fun z : ℂ ↦ z • b)
            map_add' := fun _ _ ↦ by ext a c; simp [smul_add]
            map_smul' := fun _ _ ↦ by ext a c; simp [smul_smul, mul_comm] }
        map_add' := fun _ _ ↦ by ext b a c; simp [add_smul]
        map_smul' := fun _ _ ↦ by ext b a c; simp [smul_smul] }
  let Q : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) B) := M.map ψB
  have hQ_nn : 0 ≤ Q := by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    let Qflat : CStarMatrix (Fin (n * k)) (Fin (n * k)) B :=
      CStarMatrix.ofMatrix (Matrix.of fun u v ↦
        CStarMatrix.blockNonUnitalStarAlgEquiv Q (finProdFinEquiv.symm u) (finProdFinEquiv.symm v))
    have hQflat : 0 ≤ Qflat := by
      refine cstarMatrix_nonneg_of_forall_ucp_cstarMatrix Qflat fun q φB hφB1 ↦ ?_
      have hmin := hM k q ψ φB hψ_ucp hφB1
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro w
      let w' : Fin n × Fin k × Fin q → ℂ := fun p ↦ w (finProdFinEquiv (p.1, p.2.1), p.2.2)
      have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hmin w'
      have heq : (∑ u, ∑ v, star (w u) *
            CStarMatrix.blockNonUnitalStarAlgEquiv (Qflat.map φB) u v * w v) =
          ∑ r, ∑ c, star (w' r) * opSysTensorKronEval ψ φB.toLinearMap M r c * w' c := by
        let eIdx : (Fin n × Fin k × Fin q) ≃ (Fin (n * k) × Fin q) :=
          { toFun := fun p ↦ (finProdFinEquiv (p.1, p.2.1), p.2.2)
            invFun := fun p ↦
              ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.1).2, p.2)
            left_inv := fun ⟨i, a, b⟩ ↦ by simp only [Equiv.symm_apply_apply]
            right_inv := fun ⟨u, b⟩ ↦ by
              ext
              · exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply u)
              · rfl }
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hentry : CStarMatrix.blockNonUnitalStarAlgEquiv (Qflat.map φB) (eIdx r) (eIdx c) =
            opSysTensorKronEval ψ φB.toLinearMap M r c := by
          simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
            eIdx, Equiv.coe_fn_mk, Qflat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            Equiv.symm_apply_apply, Q, opSysTensorKronEval_apply]
          induction M r.1 c.1 using TensorProduct.inductionOn with
          | tmul s b =>
            change φB (ψ s r.2.1 c.2.1 • b) r.2.2 c.2.2 =
              ψ s r.2.1 c.2.1 * φB b r.2.2 c.2.2
            simp [map_smul]
          | add x y hx hy => simp only [map_add, CStarMatrix.add_apply, hx, hy]
        rw [hentry]; rfl
      exact heq.symm ▸ hq
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have h1 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hQflat
      (fun u ↦ w (finProdFinEquiv.symm u))
    have heq : (∑ u, ∑ v, star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv Q u v * w v) =
        ∑ u, ∑ v, star (w (finProdFinEquiv.symm u)) * Qflat u v * w (finProdFinEquiv.symm v) := by
      symm; rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp finProdFinEquiv]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp only [Qflat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    exact heq.symm ▸ h1
  let Pη : CStarMatrix (Fin k) (Fin k) S :=
    CStarMatrix.ofMatrix (Matrix.of fun a b ↦ η (CStarMatrix.stdBasis a b))
  have hPη : 0 ≤ Pη.map S.subtype := by
    have h1 := hη_cp k (CStarMatrix.universalChoi (Fin k)) CStarMatrix.universalChoi_nonneg
    have h2 : ((CStarMatrix.universalChoi (Fin k)).map η).map S.subtype = Pη.map S.subtype := by
      ext a b; rfl
    exact h2 ▸ h1
  have happrox_mem : CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
      ∑ a : Fin k, ∑ b : Fin k, Pη a b ⊗ₜ[ℂ] Q i j a b) ∈ OpSysTensorAlgMaxCone S B n :=
    cstarMatrix_sum_tmul_mem_algMaxCone Pη hPη Q hQ_nn
  let Mappr : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
      ∑ a : Fin k, ∑ b : Fin k, Pη a b ⊗ₜ[ℂ] Q i j a b)
  have hlin (z : S ⊗[ℂ] B) :
      (∑ a : Fin k, ∑ b : Fin k, Pη a b ⊗ₜ[ℂ] ψB z a b) =
      TensorProduct.map (η.comp ψ) LinearMap.id z := by
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      have hdecomp : η (ψ s) = ∑ a : Fin k, ∑ c : Fin k, ψ s a c • Pη a c := by
        conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis (ψ s)]
        simp [map_sum, map_smul, Pη]
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hdecomp,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      change Pη a c ⊗ₜ[ℂ] (ψ s a c • b) = (ψ s a c • Pη a c) ⊗ₜ[ℂ] b
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      simp only [map_add, CStarMatrix.add_apply, TensorProduct.tmul_add,
        Finset.sum_add_distrib, hx, hy]
  have hMappr_eq (i j : Fin n) :
      Mappr i j = ∑ t : Fin N, η (ψ (sPad i j t)) ⊗ₜ[ℂ] bPad i j t := by
    change (∑ a : Fin k, ∑ b : Fin k, Pη a b ⊗ₜ[ℂ] ψB (M i j) a b) = _
    rw [hlin (M i j), hM_pad i j, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ rfl
  have hηψ_star (s : S) :
      η (ψ ⟨star (s : A), hS.star_mem s.2⟩) = ⟨star (η (ψ s) : A), hS.star_mem (η (ψ s)).2⟩ := by
    have hη_pos : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ, 0 ≤ X → 0 ≤ (η X : A) := fun X hX ↦ by
      let X1 : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin k) (Fin k) ℂ) :=
        CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ X)
      have hX1 : 0 ≤ X1 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun v ↦ by
        simpa [Fin.sum_univ_one, X1] using star_left_conjugate_nonneg hX (v 0)
      simpa [X1] using CStarMatrix.nonneg_diag_of_nonneg (hη_cp 1 X1 hX1) 0
    have hη_star (X : CStarMatrix (Fin k) (Fin k) ℂ) :
        (η (star X) : A) = star (η X : A) := by
      let ηTop : (⊤ : Submodule ℂ (CStarMatrix (Fin k) (Fin k) ℂ)) →ₗ[ℂ] A :=
        (S.subtype.comp η).comp (⊤ : Submodule ℂ _).subtype
      exact map_star_of_positive PaperLib.Submodule.isOperatorSystem_top ηTop
        (fun Y hY ↦ hη_pos Y.1 hY) (Submodule.mem_top (x := X))
    ext; rw [hψ_ucp.map_star s.2]; exact hη_star (ψ s)
  let prodFunc (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) : (S ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      ({ toFun := fun s : S ↦
           { toFun := fun b : B ↦ f s * g b
             map_add' := fun _ _ ↦ by simp [mul_add]
             map_smul' := fun _ _ ↦ by simp; ring }
         map_add' := fun _ _ ↦ by ext; simp [add_mul]
         map_smul' := fun _ _ ↦ by ext; simp; ring } : S →ₗ[ℂ] B →ₗ[ℂ] ℂ)
  have htensor_sep (z : S ⊗[ℂ] B)
      (hz : ∀ (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ), f 1 = 1 → g 1 = 1 → prodFunc f g z = 0) :
      z = 0 := by
    let bB := Module.Basis.ofVectorSpace ℂ B
    obtain ⟨U, hU⟩ := TensorProduct.exists_finset z
    let Tfin : Finset (Module.Basis.ofVectorSpaceIndex ℂ B) :=
      U.biUnion fun p ↦ (bB.repr p.2).support
    let coeff (j : Module.Basis.ofVectorSpaceIndex ℂ B) : S :=
      ∑ p ∈ U, (bB.repr p.2 j) • p.1
    have hz_eq : z = ∑ j ∈ Tfin, coeff j ⊗ₜ[ℂ] bB j := by
      rw [hU]
      have hterm (p : S × B) (hp : p ∈ U) :
          p.1 ⊗ₜ[ℂ] p.2 = ∑ j ∈ Tfin, ((bB.repr p.2 j) • p.1) ⊗ₜ[ℂ] bB j := by
        have hrep : p.2 = ∑ j ∈ Tfin, (bB.repr p.2 j) • bB j := by
          conv_lhs => rw [← bB.linearCombination_repr p.2]
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_biUnion.mpr ⟨p, hp, hj⟩) fun j _ hj ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
        conv_lhs => rw [hrep]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (TensorProduct.smul_tmul _ _ _).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (TensorProduct.sum_tmul _ _ _).symm
    have hcoeff_zero (j : Module.Basis.ofVectorSpaceIndex ℂ B) (hj : j ∈ Tfin) : coeff j = 0 := by
      ext; refine cstar_eq_zero_of_forall_state (coeff j : A) fun f hf1 ↦ ?_
      have hb_zero : ∑ l ∈ Tfin, f (coeff l) • bB l = 0 := by
        refine cstar_eq_zero_of_forall_state _ fun g hg1 ↦ ?_
        have hfg := hz f g hf1 hg1
        rw [hz_eq, map_sum] at hfg
        simpa [prodFunc, map_sum, map_smul] using hfg
      exact (linearIndependent_iff'.mp bB.linearIndependent) Tfin (fun l ↦ f (coeff l))
        hb_zero j hj
    rw [hz_eq]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hcoeff_zero j hj, TensorProduct.zero_tmul]
  have hM_sa (i j : Fin n) :
      M j i = ∑ t : Fin N, ⟨star (sPad i j t : A), hS.star_mem (sPad i j t).2⟩ ⊗ₜ[ℂ]
        star (bPad i j t) := by
    rw [← sub_eq_zero]
    refine htensor_sep _ fun f g hf1 hg1 ↦ ?_
    let fCP := rank1UCP f
    let ψ1 := rank1UCP g
    let φ1 : S →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ := fCP.toLinearMap.comp S.subtype
    have hφ1_ucp : S.IsUCPOn hS φ1 :=
      ⟨by ext a b; fin_cases a; fin_cases b
          change f 1 = (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
          simpa [CStarMatrix.one_apply] using hf1,
        fun m X hX ↦ by
          have heq : X.map φ1 = (X.map S.subtype).map fCP := by ext a b; rfl
          exact heq ▸ fCP.map_cstarMatrix_nonneg (X.map S.subtype) hX⟩
    have hψ1_one : ψ1 1 = 1 := by
      ext a b; fin_cases a; fin_cases b
      change g 1 = (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
      simpa [CStarMatrix.one_apply] using hg1
    have hpos := hM 1 1 φ1 ψ1 hφ1_ucp hψ1_one
    have hsa_mat : star (opSysTensorKronEval φ1 ψ1.toLinearMap M) =
        opSysTensorKronEval φ1 ψ1.toLinearMap M := (IsSelfAdjoint.of_nonneg hpos).star_eq
    have hentry := congrArg (fun X : CStarMatrix _ _ ℂ ↦ X (j, 0, 0) (i, 0, 0)) hsa_mat
    rw [CStarMatrix.star_apply] at hentry
    have hfg_star_f (a : A) : f (star a) = star (f a) :=
      map_star_of_positive PaperLib.Submodule.isOperatorSystem_top
        (f.toLinearMap.comp (⊤ : Submodule ℂ A).subtype)
        (fun x hx ↦ map_nonneg f hx) (Submodule.mem_top (x := a))
    have hfg_star_g (b : B) : g (star b) = star (g b) :=
      map_star_of_positive PaperLib.Submodule.isOperatorSystem_top
        (g.toLinearMap.comp (⊤ : Submodule ℂ B).subtype)
        (fun x hx ↦ map_nonneg g hx) (Submodule.mem_top (x := b))
    rw [map_sub, sub_eq_zero]
    have hL : prodFunc f g (M j i) = opSysTensorKronEval φ1 ψ1.toLinearMap M (j, 0, 0) (i, 0, 0) :=
      rfl
    have hR : prodFunc f g
          (∑ t : Fin N, ⟨star (sPad i j t : A), hS.star_mem (sPad i j t).2⟩ ⊗ₜ[ℂ]
            star (bPad i j t)) =
        star (opSysTensorKronEval φ1 ψ1.toLinearMap M (i, 0, 0) (j, 0, 0)) := by
      have hMij : opSysTensorKronEval φ1 ψ1.toLinearMap M (i, 0, 0) (j, 0, 0) =
          ∑ t : Fin N, f (sPad i j t : A) * g (bPad i j t) := by
        rw [opSysTensorKronEval_apply, hM_pad i j, map_sum]; rfl
      rw [hMij, map_sum, star_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change f (star (sPad i j t : A)) * g (star (bPad i j t)) =
        star (f (sPad i j t : A) * g (bPad i j t))
      rw [hfg_star_f, hfg_star_g, star_mul, mul_comm]
    rw [hL, hR, hentry]
  let E : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) := M - Mappr
  have hE_eq (i j : Fin n) :
      E i j = ∑ t : Fin N, (sPad i j t - η (ψ (sPad i j t))) ⊗ₜ[ℂ] bPad i j t := by
    change M i j - Mappr i j = _
    rw [hM_pad i j, hMappr_eq i j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ (TensorProduct.sub_tmul _ _ _).symm
  have hE_sa (i j : Fin n) :
      E j i = ∑ t : Fin N,
        ⟨star ((sPad i j t - η (ψ (sPad i j t)) : S) : A),
          hS.star_mem (sPad i j t - η (ψ (sPad i j t))).2⟩ ⊗ₜ[ℂ] star (bPad i j t) := by
    change M j i - Mappr j i = _
    have hMappr_ji : Mappr j i =
        ∑ t : Fin N, η (ψ ⟨star (sPad i j t : A), hS.star_mem (sPad i j t).2⟩) ⊗ₜ[ℂ]
          star (bPad i j t) := by
      change (∑ a : Fin k, ∑ b : Fin k, Pη a b ⊗ₜ[ℂ] ψB (M j i) a b) = _
      rw [hlin (M j i), hM_sa i j, map_sum]; rfl
    rw [hM_sa i j, hMappr_ji, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← TensorProduct.sub_tmul]; congr 1
    ext; simp [hηψ_star (sPad i j t)]
  have hE_norm (i j : Fin n) (t : Fin N) : ‖((sPad i j t - η (ψ (sPad i j t)) : S) : A)‖ ≤ δ := by
    have hmem : sPad i j t ∈ Fset := Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩⟩)
    have hlt := hF (sPad i j t) hmem
    change ‖(sPad i j t : A) - (η (ψ (sPad i j t)) : A)‖ ≤ δ
    rw [norm_sub_rev]; exact hlt.le
  have hE_mem := cstarMatrix_hermitian_add_unit_mem_algMaxCone hS E (Fin N)
    (fun i j t ↦ sPad i j t - η (ψ (sPad i j t))) bPad hE_eq hE_sa δ hδ hE_norm hbPad_norm
  have hrem_nn : 0 ≤ ε - 2 * (n * n * Fintype.card (Fin N) : ℕ) * δ := by
    rw [sub_nonneg, Fintype.card_fin]
    have hle : (2 * (n * n * N : ℕ) : ℝ) ≤ denom := le_max_right _ _
    calc 2 * (n * n * N : ℕ) * δ = (2 * (n * n * N : ℕ) : ℝ) * (ε / denom) := rfl
      _ ≤ denom * (ε / denom) := mul_le_mul_of_nonneg_right hle (div_nonneg hε.le hdenom_pos.le)
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  have hfinal := add_mem (add_mem happrox_mem hE_mem)
    (smul_mem_algMaxCone hrem_nn (opSysTensorUnit_mem_algMaxCone S hS B n))
  have htot : Mappr + (E + ((2 * (n * n * Fintype.card (Fin N) : ℕ) * δ : ℝ) : ℂ) •
        opSysTensorUnit S hS B n) +
      ((ε - 2 * (n * n * Fintype.card (Fin N) : ℕ) * δ : ℝ) : ℂ) • opSysTensorUnit S hS B n =
      M + (ε : ℂ) • opSysTensorUnit S hS B n := by
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, E, CStarMatrix.sub_apply]
    rw [add_assoc, add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, ← add_assoc,
      add_sub_cancel]
  exact htot ▸ hfinal

/-- Every nuclear unital $C^*$-algebra `A` (`[CStarAlgebra.IsNuclearCStarAlgebra A]`) is
$C^*$-nuclear as the operator system `⊤ : Submodule ℂ A` (via CPAP factorization through
`M_k(ℂ)`). -/
theorem isCStarNuclear_top_of_isNuclearCStarAlgebra.{u, v} {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra.IsNuclearCStarAlgebra A] :
    (⊤ : Submodule ℂ A).IsCStarNuclear.{u, v} PaperLib.Submodule.isOperatorSystem_top := by
  intro B _ _ _
  refine isMinMaxTensorEq_of_commuting_nuclear_extension (⊤ : Submodule ℂ A)
    PaperLib.Submodule.isOperatorSystem_top ?_
  intro F δ hδ
  classical
  let FA : Finset A := insert (1 : A) (F.image Subtype.val)
  have hFA_one : (1 : A) ∈ FA := Finset.mem_insert_self 1 _
  let R : ℝ := 1 + ∑ s ∈ F, ‖(s : A)‖
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ s ∈ F, ‖(s : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hR_le (s : (⊤ : Submodule ℂ A)) (hs : s ∈ F) : ‖(s : A)‖ ≤ R := by
    have h1 : ‖(s : A)‖ ≤ ∑ x ∈ F, ‖(x : A)‖ :=
      Finset.single_le_sum (f := fun x : (⊤ : Submodule ℂ A) ↦ ‖(x : A)‖)
        (fun x _ ↦ norm_nonneg (x : A)) hs
    linarith
  let δ' : ℝ := min (1 / 2) (δ / (4 * R))
  have hδ' : 0 < δ' := lt_min (by norm_num) (div_pos hδ (by positivity))
  obtain ⟨k, ψ, η, hψ_c, hη_c, hcpap⟩ := CStarAlgebra.IsNuclearCStarAlgebra.approx_cpap FA hδ'
  by_cases hnt : Nontrivial A
  · obtain ⟨φ₀, hφ₀⟩ := TauCeti.stateSpace_nonempty (A := A)
    obtain ⟨ω, hω_norm, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ₀
    have hω1 : ω 1 = 1 := by
      have h1 := TauCeti.map_one_of_mem_stateSpace hφ₀
      simpa [← hω_eq] using h1
    have hω_le (a : A) : ‖ω a‖ ≤ ‖a‖ := by
      have h := (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ).le_opNorm a
      simpa [hω_norm] using h
    have hψ1_le : ψ 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ).mp hψ_c
    have hη1_le : η 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one η).mp hη_c
    have hrem_nn : 0 ≤ (1 : CStarMatrix (Fin k) (Fin k) ℂ) - ψ 1 := sub_nonneg.mpr hψ1_le
    let ψU : (⊤ : Submodule ℂ A) →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
      { toFun := fun s ↦ ψ s.1 + ω s.1 • (1 - ψ 1)
        map_add' := fun _ _ ↦ by simp [map_add, add_smul]; abel
        map_smul' := fun _ _ ↦ by simp [map_smul, smul_add, smul_smul] }
    have hψU_ucp : (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top ψU := by
      refine ⟨by simp [ψU, hω1], fun m X hX ↦ ?_⟩
      have h1 : 0 ≤ (X.map (⊤ : Submodule ℂ A).subtype).map ψ := ψ.map_cstarMatrix_nonneg _ hX
      have h2 : 0 ≤ ((X.map (⊤ : Submodule ℂ A).subtype).map ω).map
          (fun z : ℂ ↦ z • ((1 : CStarMatrix (Fin k) (Fin k) ℂ) - ψ 1)) := by
        refine cstarMatrix_smul_nonneg ?_ hrem_nn
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
        have hXw := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX (fun p ↦ w p • (1 : A))
        have hsum : (∑ p : Fin m, ∑ q : Fin m, star (w p) * ω (X p q : A) * w q) =
            ω (∑ p : Fin m, ∑ q : Fin m, star (w p • (1 : A)) * (X p q : A) * (w q • (1 : A))) := by
          simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_smul, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        exact hsum.symm ▸ map_nonneg ω hXw
      have hsum : X.map ψU = (X.map (⊤ : Submodule ℂ A).subtype).map ψ +
          ((X.map (⊤ : Submodule ℂ A).subtype).map ω).map
            (fun z : ℂ ↦ z • ((1 : CStarMatrix (Fin k) (Fin k) ℂ) - ψ 1)) := by
        ext i j; rfl
      exact hsum ▸ add_nonneg h1 h2
    let ηTop : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (⊤ : Submodule ℂ A) :=
      (Submodule.topEquiv (R := ℂ) (M := A)).symm.toLinearMap.comp η.toLinearMap
    have hη_rem_norm : ‖η (1 - ψ 1)‖ < δ' := by
      have h0 : 0 ≤ η (1 - ψ 1) := map_nonneg η hrem_nn
      have hle : η (1 - ψ 1) ≤ 1 - η (ψ 1) := by
        rw [map_sub]; exact sub_le_sub_right hη1_le _
      have hn : ‖η (1 - ψ 1)‖ ≤ ‖1 - η (ψ 1)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
      rw [norm_sub_rev] at hn
      exact hn.trans_lt (hcpap 1 hFA_one)
    refine ⟨k, ψU, ηTop, hψU_ucp, fun m X hX ↦ ?_, fun s hs ↦ ?_⟩
    · have heq : (X.map ηTop).map (⊤ : Submodule ℂ A).subtype = X.map η := by ext i j; rfl
      exact heq ▸ η.map_cstarMatrix_nonneg X hX
    · have h1 : ‖η (ψ s.1) - s.1‖ < δ' :=
        hcpap s.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
      have hdiff : (ηTop (ψU s) : A) - (s : A) = (η (ψ s.1) - s.1) + ω s.1 • η (1 - ψ 1) := by
        change η (ψ s.1 + ω s.1 • (1 - ψ 1)) - s.1 = _
        rw [map_add, map_smul]; abel
      rw [hdiff]
      have h2 : ‖ω s.1 • η (1 - ψ 1)‖ ≤ R * δ' := by
        rw [norm_smul]
        exact mul_le_mul ((hω_le s.1).trans (hR_le s hs)) hη_rem_norm.le (norm_nonneg _) hR_pos.le
      have hδ'_le : δ' ≤ δ / (4 * R) := min_le_right _ _
      have hR1 : 1 ≤ R := by
        have : 0 ≤ ∑ x ∈ F, ‖(x : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      calc ‖(η (ψ s.1) - s.1) + ω s.1 • η (1 - ψ 1)‖
        _ ≤ ‖η (ψ s.1) - s.1‖ + ‖ω s.1 • η (1 - ψ 1)‖ := norm_add_le _ _
        _ < δ' + R * δ' := add_lt_add_of_lt_of_le h1 h2
        _ ≤ R * δ' + R * δ' := by nlinarith
        _ = 2 * R * δ' := by ring
        _ ≤ 2 * R * (δ / (4 * R)) := by nlinarith
        _ = δ / 2 := by field_simp [hR_pos.ne']; ring
        _ < δ := half_lt_self hδ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, 0, 0, ⟨by ext i j; exact i.elim0, fun m X _ ↦ by
        have h0 : X.map (0 : (⊤ : Submodule ℂ A) →ₗ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by
          ext i j; rfl
        rw [h0]⟩, fun m X _ ↦ by
        have h0 : (X.map (0 : CStarMatrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] (⊤ : Submodule ℂ A))).map
            (⊤ : Submodule ℂ A).subtype = 0 := by ext i j; rfl
        rw [h0], fun s _ ↦ by rw [Subsingleton.elim (s : A) 0]; simpa using hδ⟩

end OpSysTensor
end Submodule

end
