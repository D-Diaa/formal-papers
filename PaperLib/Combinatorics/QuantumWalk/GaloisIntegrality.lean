/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.MatrixSpectralProj
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Lagrange Spectral Polynomials, Galois Invariance, and Godsil's Quadratic-Integer Criterion

Lagrange spectral interpolation polynomials `Matrix.lagrangeSpectralPoly`, Galois invariance of
spectral projections and vertex eigenvalue supports over subfields `K ⊆ ℝ` and `ℚ`, integrality
of rational algebraic integers and singleton Galois-closed supports, Godsil's quadratic-integer
criterion (`Matrix.SatisfiesRatioCondition`, `Matrix.godsil_quadratic_integer_criterion`), and
concrete `[Nontrivial]` positive and sharpness witnesses.

## Main declarations

- **Lagrange spectral polynomials**: `Matrix.lagrangeSpectralPoly`,
  `Matrix.lagrangeSpectralPoly_def`, `Matrix.eval_lagrangeSpectralPoly_self`,
  `Matrix.eval_lagrangeSpectralPoly_of_ne`, `Matrix.aeval_lagrangeSpectralPoly_eq_realSpectralProj`,
  `Matrix.lagrangeSpectralPoly_coeff_mem_adjoin`, `Matrix.realSpectralProj_apply_mem_adjoin`.
- **Galois invariance**: `Matrix.splits_charpoly_adjoin_roots`,
  `Matrix.isSplittingField_adjoin_roots`, `Matrix.normal_adjoin_roots`,
  `Matrix.finiteDimensional_adjoin_roots`, `Matrix.isGalois_adjoin_roots`,
  `Matrix.algEquiv_mem_roots_charpoly`, `Matrix.algEquiv_apply_rat_entry`,
  `Matrix.realSpectralProj_mem_adjoin_roots`, `Matrix.realSpectralProj_map_algEquiv`,
  `Matrix.eigenvalueSupport_map_algEquiv`, `Matrix.posEigenvalueSupport_map_algEquiv`,
  `Matrix.negEigenvalueSupport_map_algEquiv`, and `_subfield` generalizations.
- **Integrality & singleton closure**: `Matrix.isIntegral_rat_iff_mem_int`,
  `Matrix.rat_mem_int_of_isIntegral_real`, `Matrix.mem_range_intCast_of_mem_roots_singleton_galois`,
  `Matrix.mem_range_intCast_of_eigenvalueSupport_eq_singleton`,
  `Matrix.mem_range_intCast_of_posEigenvalueSupport_eq_singleton`,
  `Matrix.mem_range_intCast_of_negEigenvalueSupport_eq_singleton`.
- **Godsil's criterion**: `Matrix.SatisfiesRatioCondition`, `Matrix.satisfiesRatioCondition_def`,
  `Matrix.satisfiesRatioCondition_iff`, `Matrix.SatisfiesRatioCondition.mono`,
  `Matrix.godsil_quadratic_integer_criterion`, `Matrix.godsil_quadratic_cases_disjoint`,
  `Matrix.sub_eq_div_two_mul_sqrt_of_quadratic`,
  `Matrix.godsil_quadratic_integer_criterion_eigenvalueSupport`,
  `Matrix.godsil_quadratic_integer_criterion_posEigenvalueSupport`,
  `Matrix.godsil_quadratic_integer_criterion_negEigenvalueSupport`.
- **Concrete `[Nontrivial]` witnesses**: `Matrix.eigenvalueSupport_adjMatrix_pathGraph_three_zero`,
  `Matrix.satisfiesRatioCondition_eigenvalueSupport_adjMatrix_pathGraph_three_zero`,
  `Matrix.godsil_witness_adjMatrix_pathGraph_three_zero`, `Matrix.sharpnessMatrix3`,
  `Matrix.sharpnessMatrix3_isHermitian`, `Matrix.sharpnessMatrix3_charpoly`,
  `Matrix.exists_int_charpoly_sharpnessMatrix3`, `Matrix.eigenvalueSupport_sharpnessMatrix3_zero`,
  `Matrix.satisfiesRatioCondition_sharpnessMatrix3_zero`,
  `Matrix.sharpnessMatrix3_not_godsil_conclusion`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Matrix

/-! ### 1. Lagrange Spectral Polynomials -/

section LagrangeSpectralPoly
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Lagrange spectral interpolation polynomial `L_θ(t)` for `M` at `θ : ℝ`. -/
noncomputable def lagrangeSpectralPoly (M : Matrix V V ℝ) (θ : ℝ) : ℝ[X] :=
  ∏ μ ∈ M.charpoly.roots.toFinset.erase θ, (Polynomial.X - Polynomial.C μ) / Polynomial.C (θ - μ)

/-- Definitional expansion of `Matrix.lagrangeSpectralPoly`. -/
theorem lagrangeSpectralPoly_def (M : Matrix V V ℝ) (θ : ℝ) : M.lagrangeSpectralPoly θ =
    ∏ μ ∈ M.charpoly.roots.toFinset.erase θ,
      (Polynomial.X - Polynomial.C μ) / Polynomial.C (θ - μ) := rfl

/-- Evaluating `M.lagrangeSpectralPoly θ` at `θ` gives `1`. -/
@[simp, grind =] theorem eval_lagrangeSpectralPoly_self (M : Matrix V V ℝ) (θ : ℝ) :
    (M.lagrangeSpectralPoly θ).eval θ = 1 := by
  rw [lagrangeSpectralPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun μ hμ ↦ ?_
  rw [Polynomial.div_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C,
    mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)]

/-- Evaluating `M.lagrangeSpectralPoly θ` at any distinct root `μ` of `M.charpoly` gives `0`. -/
theorem eval_lagrangeSpectralPoly_of_ne (M : Matrix V V ℝ) {θ μ : ℝ}
    (hμ : μ ∈ M.charpoly.roots.toFinset) (hne : μ ≠ θ) :
    (M.lagrangeSpectralPoly θ).eval μ = 0 := by
  rw [lagrangeSpectralPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hμ⟩) ?_
  rw [Polynomial.div_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

/-- For real Hermitian `M` and `θ ∈ M.charpoly.roots.toFinset`,
`Polynomial.aeval M (M.lagrangeSpectralPoly θ) = M.realSpectralProj θ`. -/
theorem aeval_lagrangeSpectralPoly_eq_realSpectralProj {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {θ : ℝ} (hθ : θ ∈ M.charpoly.roots.toFinset) :
    Polynomial.aeval M (M.lagrangeSpectralPoly θ) = M.realSpectralProj θ := by
  rw [M.aeval_eq_sum_eval_smul_realSpectralProj hM (M.lagrangeSpectralPoly θ),
    Finset.sum_eq_single θ]
  · rw [M.eval_lagrangeSpectralPoly_self, one_smul]
  · intro μ hμ hne; rw [M.eval_lagrangeSpectralPoly_of_ne hμ hne, zero_smul]
  · exact absurd hθ
end LagrangeSpectralPoly

/-! ### 2. Galois Invariance -/

section GaloisHelpers

private lemma map_aeval_matrix {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix V V R) (p : R[X]) :
    (Polynomial.aeval M p).map f = Polynomial.aeval (M.map f) (p.map f) := by
  have h : (algebraMap S (Matrix V V S)).comp f =
      f.mapMatrix.comp (algebraMap R (Matrix V V R)) := by
    ext a i j; simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  simpa only [RingHom.mapMatrix_apply] using Polynomial.map_aeval_eq_aeval_map h p M

private lemma isSplittingField_adjoin_roots_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {p : k[X]} (hp : p.map (algebraMap k ℝ) = M.charpoly) :
    p.IsSplittingField k (IntermediateField.adjoin k (M.charpoly.roots.toFinset : Set ℝ)) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ M.charpoly_monic.ne_zero (by rw [← hp, h0, Polynomial.map_zero])
  have hrootSet : p.rootSet ℝ = (M.charpoly.roots.toFinset : Set ℝ) := by
    ext x; rw [Polynomial.mem_rootSet_of_ne hp_ne, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
      ← Polynomial.eval_map_algebraMap, hp]
  rw [← hrootSet]; exact IntermediateField.adjoin_rootSet_isSplittingField (hp ▸ hM.splits_charpoly)

private lemma isGalois_adjoin_roots_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {p : k[X]} (hp : p.map (algebraMap k ℝ) = M.charpoly) :
    IsGalois k (IntermediateField.adjoin k (M.charpoly.roots.toFinset : Set ℝ)) := by
  let F := IntermediateField.adjoin k (M.charpoly.roots.toFinset : Set ℝ)
  have : p.IsSplittingField k F := isSplittingField_adjoin_roots_aux hM hp
  have : CharZero k := RingHom.charZero (algebraMap k ℝ)
  have : FiniteDimensional k F := Polynomial.IsSplittingField.finiteDimensional F p
  have : Algebra.IsIntegral k F := Algebra.IsIntegral.of_finite k F
  exact { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField p }

private lemma algEquiv_mem_roots_charpoly_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] {M : Matrix V V ℝ} {p : k[X]}
    (hp : p.map (algebraMap k ℝ) = M.charpoly) {F : IntermediateField k ℝ}
    (ψ : F ≃ₐ[k] F) (θ : F) :
    (ψ θ : ℝ) ∈ M.charpoly.roots.toFinset ↔ (θ : ℝ) ∈ M.charpoly.roots.toFinset := by
  have step (φ : F ≃ₐ[k] F) (x : F) (hx : (x : ℝ) ∈ M.charpoly.roots.toFinset) :
      (φ x : ℝ) ∈ M.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots M.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def, ← hp, Polynomial.eval_map_algebraMap] at hx ⊢
    have hpx : Polynomial.aeval x p = 0 :=
      F.val.injective (by simpa [Polynomial.aeval_algHom_apply] using hx)
    have hpφ : Polynomial.aeval (φ x) p = 0 := by rw [Polynomial.aeval_algHom_apply, hpx, map_zero]
    simpa [Polynomial.aeval_algHom_apply] using congrArg F.val hpφ
  exact ⟨fun h ↦ by simpa using step ψ.symm (ψ θ) h, step ψ θ⟩

private noncomputable def rootsInField {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M : Matrix V V ℝ) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) : Finset F := by
  classical
  exact M.charpoly.roots.toFinset.attach.map
    ⟨fun μ ↦ ⟨μ.1, hF μ.1 μ.2⟩, fun _ _ h ↦ by simpa using h⟩

private lemma mem_rootsInField_iff {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M : Matrix V V ℝ) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (x : F) :
    x ∈ rootsInField M hF ↔ (x : ℝ) ∈ M.charpoly.roots.toFinset := by
  classical
  simp only [rootsInField, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩

private noncomputable def lagrangePolyInField {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M : Matrix V V ℝ) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (θ : F) : F[X] := by
  classical
  exact ∏ μ ∈ (rootsInField M hF).erase θ, (Polynomial.X - Polynomial.C μ) / Polynomial.C (θ - μ)

private lemma map_lagrangePolyInField_val {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M : Matrix V V ℝ) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (θ : F) :
    (lagrangePolyInField M hF θ).map F.val.toRingHom = M.lagrangeSpectralPoly (θ : ℝ) := by
  classical
  rw [lagrangePolyInField, M.lagrangeSpectralPoly_def, Polynomial.map_prod]
  refine Finset.prod_bij (fun μ _ ↦ (μ : ℝ)) (fun μ hμ ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun ν hν ↦ ?_) (fun μ _ ↦ ?_)
  · rw [Finset.mem_erase, mem_rootsInField_iff] at hμ
    exact Finset.mem_erase.mpr ⟨fun h ↦ hμ.1 (Subtype.ext h), hμ.2⟩
  · rw [Finset.mem_erase] at hν
    exact ⟨⟨ν, hF ν hν.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hν.1 (congrArg Subtype.val h),
      (mem_rootsInField_iff M hF _).mpr hν.2⟩, rfl⟩
  · rw [Polynomial.div_C, Polynomial.div_C, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]; simp

private lemma map_lagrangePolyInField_algEquiv {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] {M : Matrix V V ℝ} {p : k[X]}
    (hp : p.map (algebraMap k ℝ) = M.charpoly) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (ψ : F ≃ₐ[k] F) (θ : F) :
    (lagrangePolyInField M hF θ).map ψ.toRingHom = lagrangePolyInField M hF (ψ θ) := by
  classical
  rw [lagrangePolyInField, lagrangePolyInField, Polynomial.map_prod]
  refine Finset.prod_bij (fun μ _ ↦ ψ μ) (fun μ hμ ↦ ?_)
    (fun _ _ _ _ h ↦ ψ.injective h) (fun ν hν ↦ ?_) (fun μ _ ↦ ?_)
  · rw [Finset.mem_erase, mem_rootsInField_iff] at hμ ⊢
    exact ⟨fun h ↦ hμ.1 (ψ.injective h), (algEquiv_mem_roots_charpoly_aux hp ψ μ).mpr hμ.2⟩
  · rw [Finset.mem_erase, mem_rootsInField_iff] at hν
    exact ⟨ψ.symm ν, Finset.mem_erase.mpr ⟨fun h ↦ hν.1 (ψ.symm_apply_eq.mp h),
      (mem_rootsInField_iff M hF _).mpr
        ((algEquiv_mem_roots_charpoly_aux hp ψ (ψ.symm ν)).mp (by simpa using hν.2))⟩, by simp⟩
  · rw [Polynomial.div_C, Polynomial.div_C, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]; simp

private lemma realSpectralProj_mem_intermediateField_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (θ : ℝ) (i j : V) : (M_k.map (algebraMap k ℝ)).realSpectralProj θ i j ∈ F := by
  let M := M_k.map (algebraMap k ℝ)
  by_cases hθ : θ ∈ M.charpoly.roots.toFinset
  · let M_F : Matrix V V F := M_k.map (algebraMap k F)
    have hM_eq : M_F.map F.val.toRingHom = M := by ext a b; simp [M_F, M, Matrix.map_apply]
    have hspec : M.realSpectralProj θ =
        (Polynomial.aeval M_F (lagrangePolyInField M hF ⟨θ, hF θ hθ⟩)).map F.val.toRingHom := by
      rw [← aeval_lagrangeSpectralPoly_eq_realSpectralProj hM hθ, map_aeval_matrix, hM_eq,
        map_lagrangePolyInField_val]
    have hij := congrArg (fun N : Matrix V V ℝ ↦ N i j) hspec
    rw [Matrix.map_apply] at hij; exact hij ▸ SetLike.coe_mem _
  · rw [M.realSpectralProj_eq_zero_of_notMem hθ, Matrix.zero_apply]; exact F.zero_mem

private lemma realSpectralProj_map_algEquiv_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (ψ : F ≃ₐ[k] F) (θ : F) (i j : V) :
    (ψ ⟨(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) i j,
      realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) i j⟩ : ℝ) =
      (M_k.map (algebraMap k ℝ)).realSpectralProj (ψ θ : ℝ) i j := by
  let M := M_k.map (algebraMap k ℝ)
  have hp : M_k.charpoly.map (algebraMap k ℝ) = M.charpoly :=
    (M_k.charpoly_map (algebraMap k ℝ)).symm
  by_cases hθ : (θ : ℝ) ∈ M.charpoly.roots.toFinset
  · have hψθ := (algEquiv_mem_roots_charpoly_aux hp ψ θ).mpr hθ
    let M_F : Matrix V V F := M_k.map (algebraMap k F)
    have hM_eq : M_F.map F.val.toRingHom = M := by ext a b; simp [M_F, M, Matrix.map_apply]
    have hM_fix : M_F.map ψ.toRingHom = M_F := by ext a b; simp [M_F, Matrix.map_apply]
    have hspec (x : F) (hx : (x : ℝ) ∈ M.charpoly.roots.toFinset) : M.realSpectralProj (x : ℝ) =
        (Polynomial.aeval M_F (lagrangePolyInField M hF x)).map F.val.toRingHom := by
      rw [← aeval_lagrangeSpectralPoly_eq_realSpectralProj hM hx, map_aeval_matrix, hM_eq,
        map_lagrangePolyInField_val]
    have hsub_θ : (⟨M.realSpectralProj (θ : ℝ) i j,
        realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) i j⟩ : F) =
        Polynomial.aeval M_F (lagrangePolyInField M hF θ) i j := F.val.injective
      (by simpa [Matrix.map_apply] using congrArg (fun N : Matrix V V ℝ ↦ N i j) (hspec θ hθ))
    have hmap := congrArg (fun N : Matrix V V F ↦ N i j)
      (map_aeval_matrix ψ.toRingHom M_F (lagrangePolyInField M hF θ))
    rw [Matrix.map_apply, hM_fix, map_lagrangePolyInField_algEquiv hp hF ψ θ] at hmap
    rw [hsub_θ]
    change F.val (ψ.toRingHom (Polynomial.aeval M_F (lagrangePolyInField M hF θ) i j)) =
      M.realSpectralProj (ψ θ : ℝ) i j
    rw [hmap]
    simpa [Matrix.map_apply] using (congrArg (fun N : Matrix V V ℝ ↦ N i j) (hspec (ψ θ) hψθ)).symm
  · have hψθ : (ψ θ : ℝ) ∉ M.charpoly.roots.toFinset := by
      rwa [algEquiv_mem_roots_charpoly_aux hp ψ θ]
    have h1 : M.realSpectralProj (θ : ℝ) i j = 0 := by
      rw [M.realSpectralProj_eq_zero_of_notMem hθ, Matrix.zero_apply]
    have hsub : (⟨M.realSpectralProj (θ : ℝ) i j,
        realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) i j⟩ : F) = 0 := Subtype.ext h1
    rw [hsub, map_zero, ZeroMemClass.coe_zero, M.realSpectralProj_eq_zero_of_notMem hψθ,
      Matrix.zero_apply]

private lemma eigenvalueSupport_map_algEquiv_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (ψ : F ≃ₐ[k] F) (u : V) (θ : F) :
    (ψ θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).eigenvalueSupport u ↔
      (θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).eigenvalueSupport u := by
  rw [Matrix.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero,
    Matrix.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero,
    ← realSpectralProj_map_algEquiv_aux M_k hM hF ψ θ u u]
  simp [← Subtype.coe_inj]

private lemma realSpectralProj_mulVec_single_algEquiv_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (ψ : F ≃ₐ[k] F) (θ : F) (a w : V) :
    ((M_k.map (algebraMap k ℝ)).realSpectralProj (ψ θ : ℝ) *ᵥ Pi.single a 1) w =
      (ψ ⟨(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) w a,
        realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) w a⟩ : ℝ) := by
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  exact (realSpectralProj_map_algEquiv_aux M_k hM hF ψ θ w a).symm

private lemma posEigenvalueSupport_map_algEquiv_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (ψ : F ≃ₐ[k] F) (u v : V) (θ : F) :
    (ψ θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).posEigenvalueSupport u v ↔
      (θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).posEigenvalueSupport u v := by
  rw [Matrix.mem_posEigenvalueSupport_iff, Matrix.mem_posEigenvalueSupport_iff,
    eigenvalueSupport_map_algEquiv_aux M_k hM hF ψ u θ]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff, funext_iff]; refine forall_congr' fun w ↦ ?_
  rw [realSpectralProj_mulVec_single_algEquiv_aux M_k hM hF ψ θ u w,
    realSpectralProj_mulVec_single_algEquiv_aux M_k hM hF ψ θ v w]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  exact (Subtype.coe_injective.comp ψ.injective).eq_iff.trans Subtype.coe_inj.symm

private lemma negEigenvalueSupport_map_algEquiv_aux {V k : Type*} [Fintype V] [DecidableEq V]
    [Field k] [Algebra k ℝ] (M_k : Matrix V V k)
    (hM : (M_k.map (algebraMap k ℝ)).IsHermitian) {F : IntermediateField k ℝ}
    (hF : ∀ θ ∈ (M_k.map (algebraMap k ℝ)).charpoly.roots.toFinset, θ ∈ F)
    (ψ : F ≃ₐ[k] F) (u v : V) (θ : F) :
    (ψ θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).negEigenvalueSupport u v ↔
      (θ : ℝ) ∈ (M_k.map (algebraMap k ℝ)).negEigenvalueSupport u v := by
  rw [Matrix.mem_negEigenvalueSupport_iff, Matrix.mem_negEigenvalueSupport_iff,
    eigenvalueSupport_map_algEquiv_aux M_k hM hF ψ u θ]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff, funext_iff]; refine forall_congr' fun w ↦ ?_
  simp only [Pi.neg_apply]
  rw [realSpectralProj_mulVec_single_algEquiv_aux M_k hM hF ψ θ u w,
    realSpectralProj_mulVec_single_algEquiv_aux M_k hM hF ψ θ v w]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  have hneg1 : -(ψ ⟨(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) w v,
      realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) w v⟩ : ℝ) =
      (ψ (-⟨(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) w v,
        realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) w v⟩) : ℝ) := by
    rw [map_neg]; rfl
  have hneg2 : -(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) w v =
      ((-⟨(M_k.map (algebraMap k ℝ)).realSpectralProj (θ : ℝ) w v,
        realSpectralProj_mem_intermediateField_aux M_k hM hF (θ : ℝ) w v⟩ : F) : ℝ) := rfl
  rw [hneg1, hneg2]
  exact (Subtype.coe_injective.comp ψ.injective).eq_iff.trans Subtype.coe_inj.symm

end GaloisHelpers

section GaloisInvarianceRational
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F := IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)` is a splitting field
of `M_Q.charpoly`. -/
theorem isSplittingField_adjoin_roots (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) :
    M_Q.charpoly.IsSplittingField ℚ (IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :=
  isSplittingField_adjoin_roots_aux hM (M_Q.charpoly_map (algebraMap ℚ ℝ)).symm

/-- `M_Q.charpoly` splits over `IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)`. -/
theorem splits_charpoly_adjoin_roots (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) :
    (M_Q.charpoly.map (algebraMap ℚ (IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)))).Splits :=
  have := isSplittingField_adjoin_roots M_Q hM; Polynomial.IsSplittingField.splits _ M_Q.charpoly

/-- `IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)` is normal over `ℚ`. -/
theorem normal_adjoin_roots (M_Q : Matrix V V ℚ) (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) :
    Normal ℚ (IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :=
  have := isSplittingField_adjoin_roots M_Q hM; Normal.of_isSplittingField M_Q.charpoly

/-- `IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)` is finite dimensional
over `ℚ`. -/
theorem finiteDimensional_adjoin_roots (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :=
  have := isSplittingField_adjoin_roots M_Q hM
  Polynomial.IsSplittingField.finiteDimensional _ M_Q.charpoly

/-- `IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)` is Galois over `ℚ`. -/
theorem isGalois_adjoin_roots (M_Q : Matrix V V ℚ) (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) :
    IsGalois ℚ (IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :=
  isGalois_adjoin_roots_aux hM (M_Q.charpoly_map (algebraMap ℚ ℝ)).symm

/-- Every `ψ : F ≃ₐ[ℚ] F` permutes `M.charpoly.roots.toFinset`. -/
theorem algEquiv_mem_roots_charpoly (M_Q : Matrix V V ℚ)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ))
    (θ : IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :
    (ψ θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset ↔
      (θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset :=
  algEquiv_mem_roots_charpoly_aux (M_Q.charpoly_map (algebraMap ℚ ℝ)).symm ψ θ

/-- Every `ψ : F ≃ₐ[ℚ] F` fixes every entry of `M := M_Q.map (algebraMap ℚ ℝ)`. -/
theorem algEquiv_apply_rat_entry (M_Q : Matrix V V ℚ)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) (i j : V) :
    (ψ (algebraMap ℚ _ (M_Q i j)) : ℝ) = (M_Q.map (algebraMap ℚ ℝ)) i j := by
  rw [ψ.commutes]; simp

/-- Every entry of `M.realSpectralProj θ` lies in `F`. -/
theorem realSpectralProj_mem_adjoin_roots (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian) (θ : ℝ) (i j : V) :
    (M_Q.map (algebraMap ℚ ℝ)).realSpectralProj θ i j ∈ IntermediateField.adjoin ℚ
      ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ) :=
  realSpectralProj_mem_intermediateField_aux M_Q hM
    (fun _ h ↦ IntermediateField.subset_adjoin ℚ _ h) θ i j

/-- **Galois invariance of spectral projections** for `M := M_Q.map (algebraMap ℚ ℝ)`. -/
theorem realSpectralProj_map_algEquiv (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ))
    (θ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ))
    (i j : V) :
    (ψ ⟨(M_Q.map (algebraMap ℚ ℝ)).realSpectralProj (θ : ℝ) i j,
      realSpectralProj_mem_adjoin_roots M_Q hM (θ : ℝ) i j⟩ : ℝ) =
      (M_Q.map (algebraMap ℚ ℝ)).realSpectralProj (ψ θ : ℝ) i j :=
  realSpectralProj_map_algEquiv_aux M_Q hM (fun _ h ↦ IntermediateField.subset_adjoin ℚ _ h) ψ θ i j

/-- **Galois invariance of vertex eigenvalue support** for `M := M_Q.map (algebraMap ℚ ℝ)`. -/
theorem eigenvalueSupport_map_algEquiv (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) (u : V)
    (θ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :
    (ψ θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).eigenvalueSupport u ↔
      (θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).eigenvalueSupport u :=
  eigenvalueSupport_map_algEquiv_aux M_Q hM (fun _ h ↦ IntermediateField.subset_adjoin ℚ _ h) ψ u θ

/-- **Galois invariance of positive signed eigenvalue support** for
`M := M_Q.map (algebraMap ℚ ℝ)`. -/
theorem posEigenvalueSupport_map_algEquiv (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) (u v : V)
    (θ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :
    (ψ θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).posEigenvalueSupport u v ↔
      (θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).posEigenvalueSupport u v :=
  posEigenvalueSupport_map_algEquiv_aux M_Q hM
    (fun _ h ↦ IntermediateField.subset_adjoin ℚ _ h) ψ u v θ

/-- **Galois invariance of negative signed eigenvalue support** for
`M := M_Q.map (algebraMap ℚ ℝ)`. -/
theorem negEigenvalueSupport_map_algEquiv (M_Q : Matrix V V ℚ)
    (hM : (M_Q.map (algebraMap ℚ ℝ)).IsHermitian)
    (ψ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)
      ≃ₐ[ℚ] IntermediateField.adjoin ℚ
        ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) (u v : V)
    (θ : IntermediateField.adjoin ℚ ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)) :
    (ψ θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).negEigenvalueSupport u v ↔
      (θ : ℝ) ∈ (M_Q.map (algebraMap ℚ ℝ)).negEigenvalueSupport u v :=
  negEigenvalueSupport_map_algEquiv_aux M_Q hM
    (fun _ h ↦ IntermediateField.subset_adjoin ℚ _ h) ψ u v θ

end GaloisInvarianceRational

section GaloisInvarianceSubfield

private lemma subfield_matrix_eq {V : Type*} {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hMK : ∀ i j, M i j ∈ K) :
    (Matrix.of fun i j ↦ (⟨M i j, hMK i j⟩ : ↥K)).map (algebraMap (↥K) ℝ) = M := by
  ext i j; rfl

private lemma subfield_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V] {K : Subfield ℝ}
    {M : Matrix V V ℝ} (hMK : ∀ i j, M i j ∈ K) :
    (Matrix.of fun i j ↦ (⟨M i j, hMK i j⟩ : ↥K)).charpoly.map (algebraMap (↥K) ℝ) =
      M.charpoly := by
  rw [← Matrix.charpoly_map _ (algebraMap (↥K) ℝ), subfield_matrix_eq hMK]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For real Hermitian `M` with entries in `K : Subfield ℝ`, `K(σ(M))` is normal over `↥K`. -/
theorem normal_adjoin_roots_subfield {K : Subfield ℝ} {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hMK : ∀ i j, M i j ∈ K) :
    Normal (↥K) (IntermediateField.adjoin (↥K) (M.charpoly.roots.toFinset : Set ℝ)) :=
  let M_K : Matrix V V K := Matrix.of fun i j ↦ ⟨M i j, hMK i j⟩
  have : M_K.charpoly.IsSplittingField (↥K) _ :=
    isSplittingField_adjoin_roots_aux hM (subfield_charpoly_eq hMK)
  Normal.of_isSplittingField M_K.charpoly

/-- For real Hermitian `M` with entries in `K : Subfield ℝ`, `K(σ(M))` is finite dimensional over
`↥K`. -/
theorem finiteDimensional_adjoin_roots_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) :
    FiniteDimensional (↥K)
      (IntermediateField.adjoin (↥K) (M.charpoly.roots.toFinset : Set ℝ)) :=
  let M_K : Matrix V V K := Matrix.of fun i j ↦ ⟨M i j, hMK i j⟩
  have : M_K.charpoly.IsSplittingField (↥K) _ :=
    isSplittingField_adjoin_roots_aux hM (subfield_charpoly_eq hMK)
  Polynomial.IsSplittingField.finiteDimensional _ M_K.charpoly

/-- For real Hermitian `M` with entries in `K : Subfield ℝ`, `K(σ(M))` is Galois over `↥K`. -/
theorem isGalois_adjoin_roots_subfield {K : Subfield ℝ} {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hMK : ∀ i j, M i j ∈ K) :
    IsGalois (↥K) (IntermediateField.adjoin (↥K) (M.charpoly.roots.toFinset : Set ℝ)) :=
  isGalois_adjoin_roots_aux hM (subfield_charpoly_eq hMK)

/-- General-subfield version: every `ψ : F ≃ₐ[↥K] F` preserves `M.charpoly.roots.toFinset`. -/
theorem algEquiv_mem_roots_charpoly_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ} (ψ : F ≃ₐ[↥K] F) (θ : F) :
    (ψ θ : ℝ) ∈ M.charpoly.roots.toFinset ↔ (θ : ℝ) ∈ M.charpoly.roots.toFinset :=
  algEquiv_mem_roots_charpoly_aux (subfield_charpoly_eq hMK) ψ θ

/-- General-subfield version: every entry of `M.realSpectralProj θ` lies in `F`. -/
theorem realSpectralProj_mem_intermediateField_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (θ : ℝ) (i j : V) :
    M.realSpectralProj θ i j ∈ F := by
  have hMeq := subfield_matrix_eq hMK
  have h := realSpectralProj_mem_intermediateField_aux _ (hMeq.symm ▸ hM) (hMeq.symm ▸ hF) θ i j
  simp only [hMeq] at h; exact h

/-- General-subfield version of **Galois invariance of spectral projections**. -/
theorem realSpectralProj_map_algEquiv_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (ψ : F ≃ₐ[↥K] F) (θ : F) (i j : V) :
    (ψ ⟨M.realSpectralProj (θ : ℝ) i j,
      realSpectralProj_mem_intermediateField_subfield hM hMK hF (θ : ℝ) i j⟩ : ℝ) =
      M.realSpectralProj (ψ θ : ℝ) i j := by
  have hMeq := subfield_matrix_eq hMK
  have h := realSpectralProj_map_algEquiv_aux _ (hMeq.symm ▸ hM) (hMeq.symm ▸ hF) ψ θ i j
  simp only [hMeq] at h; exact h

/-- General-subfield version of **Galois invariance of vertex eigenvalue support**. -/
theorem eigenvalueSupport_map_algEquiv_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (ψ : F ≃ₐ[↥K] F) (u : V) (θ : F) :
    (ψ θ : ℝ) ∈ M.eigenvalueSupport u ↔ (θ : ℝ) ∈ M.eigenvalueSupport u := by
  have hMeq := subfield_matrix_eq hMK
  have h := eigenvalueSupport_map_algEquiv_aux _ (hMeq.symm ▸ hM) (hMeq.symm ▸ hF) ψ u θ
  simp only [hMeq] at h; exact h

/-- General-subfield version of **Galois invariance of positive eigenvalue support**. -/
theorem posEigenvalueSupport_map_algEquiv_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (ψ : F ≃ₐ[↥K] F) (u v : V) (θ : F) :
    (ψ θ : ℝ) ∈ M.posEigenvalueSupport u v ↔ (θ : ℝ) ∈ M.posEigenvalueSupport u v := by
  have hMeq := subfield_matrix_eq hMK
  have h := posEigenvalueSupport_map_algEquiv_aux _ (hMeq.symm ▸ hM) (hMeq.symm ▸ hF) ψ u v θ
  simp only [hMeq] at h; exact h

/-- General-subfield version of **Galois invariance of negative eigenvalue support**. -/
theorem negEigenvalueSupport_map_algEquiv_subfield {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {F : IntermediateField (↥K) ℝ}
    (hF : ∀ θ ∈ M.charpoly.roots.toFinset, θ ∈ F) (ψ : F ≃ₐ[↥K] F) (u v : V) (θ : F) :
    (ψ θ : ℝ) ∈ M.negEigenvalueSupport u v ↔ (θ : ℝ) ∈ M.negEigenvalueSupport u v := by
  have hMeq := subfield_matrix_eq hMK
  have h := negEigenvalueSupport_map_algEquiv_aux _ (hMeq.symm ▸ hM) (hMeq.symm ▸ hF) ψ u v θ
  simp only [hMeq] at h; exact h

/-- If `M` has entries in `K : Subfield ℝ` and `θ ∈ M.charpoly.roots.toFinset`, then every
coefficient of `M.lagrangeSpectralPoly θ` lies in `K(θ)`. -/
theorem lagrangeSpectralPoly_coeff_mem_adjoin {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) {θ : ℝ}
    (hθ : θ ∈ M.charpoly.roots.toFinset) (n : ℕ) :
    (M.lagrangeSpectralPoly θ).coeff n ∈ IntermediateField.adjoin (↥K) ({θ} : Set ℝ) := by
  let F := IntermediateField.adjoin (↥K) (M.charpoly.roots.toFinset : Set ℝ)
  have : FiniteDimensional (↥K) F := finiteDimensional_adjoin_roots_subfield hM hMK
  have : IsGalois (↥K) F := isGalois_adjoin_roots_subfield hM hMK
  let θ_F : F := ⟨θ, IntermediateField.subset_adjoin (↥K) _ hθ⟩
  let Kθ : IntermediateField (↥K) F := IntermediateField.adjoin (↥K) ({θ_F} : Set F)
  have hF_sub : ∀ x ∈ M.charpoly.roots.toFinset, x ∈ F :=
    fun _ hx ↦ IntermediateField.subset_adjoin (↥K) _ hx
  let L_F := lagrangePolyInField M hF_sub θ_F
  have hx_val : (L_F.coeff n : ℝ) = (M.lagrangeSpectralPoly θ).coeff n := by
    have hc := congrArg (fun q : ℝ[X] ↦ q.coeff n) (map_lagrangePolyInField_val M hF_sub θ_F)
    simpa [L_F, Polynomial.coeff_map] using hc
  have hx_mem_Kθ : L_F.coeff n ∈ Kθ := by
    have : IsGalois Kθ F := IsGalois.tower_top_intermediateField Kθ
    have : FiniteDimensional Kθ F := FiniteDimensional.right (↥K) Kθ F
    have hfix : ∀ φ : F ≃ₐ[Kθ] F, φ (L_F.coeff n) = L_F.coeff n := fun φ ↦ by
      let ψ : F ≃ₐ[↥K] F := φ.restrictScalars (↥K)
      have hψθ : ψ θ_F = θ_F := φ.commutes ⟨θ_F, IntermediateField.subset_adjoin (↥K) _ rfl⟩
      have hL := congrArg (fun q : F[X] ↦ q.coeff n)
        (map_lagrangePolyInField_algEquiv (subfield_charpoly_eq hMK) hF_sub ψ θ_F)
      rw [hψθ] at hL; simpa [L_F, ψ, Polynomial.coeff_map] using hL
    obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (L_F.coeff n)).mpr hfix
    exact hy ▸ y.2
  have hmap_le :
      Kθ ≤ IntermediateField.comap F.val (IntermediateField.adjoin (↥K) ({θ} : Set ℝ)) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy; exact IntermediateField.subset_adjoin (↥K) _ rfl
  rw [← hx_val]; exact hmap_le hx_mem_Kθ

/-- If `M` has entries in `K : Subfield ℝ`, then every entry of `M.realSpectralProj θ` lies in
`K(θ)`. -/
theorem realSpectralProj_apply_mem_adjoin {K : Subfield ℝ} {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMK : ∀ i j, M i j ∈ K) (θ : ℝ) (i j : V) :
    M.realSpectralProj θ i j ∈ IntermediateField.adjoin (↥K) ({θ} : Set ℝ) := by
  let Kθ := IntermediateField.adjoin (↥K) ({θ} : Set ℝ)
  by_cases hθ : θ ∈ M.charpoly.roots.toFinset
  · let M_Kθ : Matrix V V Kθ := Matrix.of fun a b ↦ ⟨M a b, Kθ.algebraMap_mem ⟨M a b, hMK a b⟩⟩
    let L := M.lagrangeSpectralPoly θ
    let L_Kθ : Kθ[X] := ∑ n ∈ L.support, Polynomial.monomial n
      ⟨L.coeff n, lagrangeSpectralPoly_coeff_mem_adjoin hM hMK hθ n⟩
    have hL_eq : L_Kθ.map Kθ.val.toRingHom = L := by
      dsimp only [L_Kθ]; rw [Polynomial.map_sum]; simp only [Polynomial.map_monomial]
      exact L.sum_monomial_eq
    have hspec := congrArg (fun N : Matrix V V ℝ ↦ N i j) (show M.realSpectralProj θ =
        (Polynomial.aeval M_Kθ L_Kθ).map Kθ.val.toRingHom by
      rw [← aeval_lagrangeSpectralPoly_eq_realSpectralProj hM hθ, map_aeval_matrix,
        show M_Kθ.map Kθ.val.toRingHom = M from by ext a b; rfl, hL_eq])
    rw [Matrix.map_apply] at hspec; exact hspec ▸ SetLike.coe_mem _
  · rw [M.realSpectralProj_eq_zero_of_notMem hθ, Matrix.zero_apply]; exact Kθ.zero_mem

end GaloisInvarianceSubfield

/-! ### 3. Integrality & Singleton Closure -/

section IntegralityAndSingleton

/-- Every rational algebraic integer belongs to `ℤ`. -/
theorem isIntegral_rat_iff_mem_int (q : ℚ) : IsIntegral ℤ q ↔ q ∈ Set.range ((↑) : ℤ → ℚ) :=
  IsIntegrallyClosed.isIntegral_iff

/-- Any real algebraic integer lying in `ℚ` belongs to `ℤ`. -/
theorem rat_mem_int_of_isIntegral_real {x : ℝ} (hx_int : IsIntegral ℤ x)
    (hx_rat : x ∈ Set.range ((↑) : ℚ → ℝ)) : x ∈ Set.range ((↑) : ℤ → ℝ) :=
  hx_int.mem_range_ratCast_iff.mp hx_rat

private lemma isIntegral_of_mem_roots_int_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {θ : ℝ} (hθ : θ ∈ M.charpoly.roots.toFinset) : IsIntegral ℤ θ := by
  obtain ⟨p, hp⟩ := hp
  have hlc : (p.map (Int.castRingHom ℝ)).leadingCoeff = ((p.leadingCoeff : ℤ) : ℝ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective p
  rw [hp, M.charpoly_monic] at hlc
  refine ⟨p, Int.cast_injective (by rw [← hlc, Int.cast_one]), ?_⟩
  rw [← Polynomial.eval_map]; change (p.map (Int.castRingHom ℝ)).eval θ = 0
  rw [hp, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots M.charpoly_monic.ne_zero,
    ← Multiset.mem_toFinset]
  exact hθ

private lemma isGalois_adjoin_roots_of_int {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)) ∧
      IsGalois ℚ (IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)) := by
  obtain ⟨p, hp_eq⟩ := hp
  let q : ℚ[X] := p.map (Int.castRingHom ℚ)
  have hq : q.map (algebraMap ℚ ℝ) = M.charpoly := by rw [← hp_eq, Polynomial.map_map]; rfl
  have := isSplittingField_adjoin_roots_aux hM hq
  exact ⟨Polynomial.IsSplittingField.finiteDimensional _ q, isGalois_adjoin_roots_aux hM hq⟩

private lemma galois_closed_of_rat_aux {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (P : Matrix V V ℝ → ℝ → Prop)
    (hinv : ∀ (M_Q : Matrix V V ℚ), (M_Q.map (algebraMap ℚ ℝ)).IsHermitian →
        ∀ (ψ : IntermediateField.adjoin ℚ
            ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ
            ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ))
        (θ : IntermediateField.adjoin ℚ
          ((M_Q.map (algebraMap ℚ ℝ)).charpoly.roots.toFinset : Set ℝ)),
        P (M_Q.map (algebraMap ℚ ℝ)) (ψ θ : ℝ) ↔ P (M_Q.map (algebraMap ℚ ℝ)) (θ : ℝ))
    (ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
        IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
    (θ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
    (hθ : P M (θ : ℝ)) : P M (ψ θ : ℝ) := by
  let M_Q : Matrix V V ℚ := Matrix.of fun i j ↦ Classical.choose (hM_rat i j)
  have hMeq : M_Q.map (algebraMap ℚ ℝ) = M := by ext i j; exact Classical.choose_spec (hM_rat i j)
  revert hM ψ θ hθ; rw [← hMeq]; intro hMQ ψ' θ' hθ'; exact (hinv M_Q hMQ ψ' θ').mpr hθ'

/-- If `M` is real Hermitian with `M.charpoly ∈ ℤ[X]` and `{θ} ⊆ M.charpoly.roots.toFinset` is
fixed by every `ψ : F ≃ₐ[ℚ] F`, then `θ ∈ ℤ`. -/
theorem mem_range_intCast_of_mem_roots_singleton_galois {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {θ : ℝ} (hθ : θ ∈ M.charpoly.roots.toFinset)
    (hgal : ∀ ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
        IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ),
      (ψ ⟨θ, IntermediateField.subset_adjoin ℚ _ hθ⟩ : ℝ) = θ) :
    θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨_, _⟩ := isGalois_adjoin_roots_of_int hM hp
  let θ_F : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) :=
    ⟨θ, IntermediateField.subset_adjoin ℚ _ hθ⟩
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed θ_F).mpr fun ψ ↦ Subtype.ext (hgal ψ)
  exact rat_mem_int_of_isIntegral_real (isIntegral_of_mem_roots_int_charpoly hp hθ)
    ⟨r, by simpa [θ_F] using congrArg Subtype.val hr⟩

/-- Specialization of singleton integrality to `M.eigenvalueSupport u = {θ}`. -/
theorem mem_range_intCast_of_eigenvalueSupport_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {u : V} {θ : ℝ} (hsupp : M.eigenvalueSupport u = {θ}) :
    θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hθ_supp : θ ∈ M.eigenvalueSupport u := hsupp ▸ Finset.mem_singleton_self θ
  refine mem_range_intCast_of_mem_roots_singleton_galois hM hp
    (M.eigenvalueSupport_subset_roots u hθ_supp) fun ψ ↦ Finset.mem_singleton.mp (hsupp ▸
      galois_closed_of_rat_aux hM hM_rat (fun N x ↦ x ∈ N.eigenvalueSupport u)
        (fun M_Q hMQ ψ' θ' ↦ eigenvalueSupport_map_algEquiv M_Q hMQ ψ' u θ') ψ _ hθ_supp)

/-- Specialization of singleton integrality to `M.posEigenvalueSupport u v = {θ}`. -/
theorem mem_range_intCast_of_posEigenvalueSupport_eq_singleton {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {u v : V} {θ : ℝ} (hsupp : M.posEigenvalueSupport u v = {θ}) :
    θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hθ_supp : θ ∈ M.posEigenvalueSupport u v := hsupp ▸ Finset.mem_singleton_self θ
  refine mem_range_intCast_of_mem_roots_singleton_galois hM hp
    (M.eigenvalueSupport_subset_roots u ((M.mem_posEigenvalueSupport_iff u v θ).mp hθ_supp).1)
    fun ψ ↦ Finset.mem_singleton.mp (hsupp ▸
      galois_closed_of_rat_aux hM hM_rat (fun N x ↦ x ∈ N.posEigenvalueSupport u v)
        (fun M_Q hMQ ψ' θ' ↦ posEigenvalueSupport_map_algEquiv M_Q hMQ ψ' u v θ') ψ _ hθ_supp)

/-- Specialization of singleton integrality to `M.negEigenvalueSupport u v = {θ}`. -/
theorem mem_range_intCast_of_negEigenvalueSupport_eq_singleton {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {u v : V} {θ : ℝ} (hsupp : M.negEigenvalueSupport u v = {θ}) :
    θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hθ_supp : θ ∈ M.negEigenvalueSupport u v := hsupp ▸ Finset.mem_singleton_self θ
  refine mem_range_intCast_of_mem_roots_singleton_galois hM hp
    (M.eigenvalueSupport_subset_roots u ((M.mem_negEigenvalueSupport_iff u v θ).mp hθ_supp).1)
    fun ψ ↦ Finset.mem_singleton.mp (hsupp ▸
      galois_closed_of_rat_aux hM hM_rat (fun N x ↦ x ∈ N.negEigenvalueSupport u v)
        (fun M_Q hMQ ψ' θ' ↦ negEigenvalueSupport_map_algEquiv M_Q hMQ ψ' u v θ') ψ _ hθ_supp)

end IntegralityAndSingleton

/-! ### 4. Godsil's Quadratic-Integer Criterion -/

section GodsilQuadraticCriterion

/-- **Godsil's ratio condition** on a finite set `S : Finset ℝ`. -/
def SatisfiesRatioCondition (S : Finset ℝ) : Prop :=
  ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ θ₃ ∈ S, ∀ θ₄ ∈ S, θ₃ ≠ θ₄ →
    (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ)

/-- Definitional expansion of `Matrix.SatisfiesRatioCondition`. -/
theorem satisfiesRatioCondition_def (S : Finset ℝ) :
    SatisfiesRatioCondition S ↔ ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ θ₃ ∈ S, ∀ θ₄ ∈ S, θ₃ ≠ θ₄ →
      (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ) := Iff.rfl

@[simp, grind =]
theorem satisfiesRatioCondition_iff (S : Finset ℝ) :
    SatisfiesRatioCondition S ↔ ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ θ₃ ∈ S, ∀ θ₄ ∈ S, θ₃ ≠ θ₄ →
      (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ) := Iff.rfl

/-- Downward monotonicity of `SatisfiesRatioCondition` under `Finset` inclusion. -/
theorem SatisfiesRatioCondition.mono {S T : Finset ℝ} (hT : SatisfiesRatioCondition T)
    (hsub : S ⊆ T) : SatisfiesRatioCondition S :=
  fun _ h₁ _ h₂ _ h₃ _ h₄ hne ↦ hT _ (hsub h₁) _ (hsub h₂) _ (hsub h₃) _ (hsub h₄) hne

/-- Any singleton satisfies `SatisfiesRatioCondition` vacuously. -/
theorem satisfiesRatioCondition_singleton (a : ℝ) : SatisfiesRatioCondition {a} := by
  intro _ _ _ _ θ₃ h₃ θ₄ h₄ hne
  rw [Finset.mem_singleton] at h₃ h₄; exact absurd (h₃.trans h₄.symm) hne

/-- Any two-element set `{a, b}` satisfies `SatisfiesRatioCondition`. -/
theorem satisfiesRatioCondition_pair (a b : ℝ) : SatisfiesRatioCondition {a, b} := by
  intro θ₁ h₁ θ₂ h₂ θ₃ h₃ θ₄ h₄ hne
  by_cases h12 : θ₁ = θ₂
  · exact ⟨0, by simp [h12]⟩
  · have hneg : ∀ x y : ℝ, x ≠ y → (x - y) / (y - x) = ((-1 : ℚ) : ℝ) := fun x y h ↦ by
      push_cast; rw [← neg_sub y x, neg_div, div_self (sub_ne_zero.mpr h.symm)]
    have hone : ∀ x y : ℝ, x ≠ y → (x - y) / (x - y) = ((1 : ℚ) : ℝ) := fun x y h ↦ by
      push_cast; exact div_self (sub_ne_zero.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃ h₄
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> try contradiction
    · exact ⟨1, (hone _ _ hne).symm⟩
    · exact ⟨-1, (hneg _ _ hne.symm).symm⟩
    · exact ⟨-1, (hneg _ _ hne.symm).symm⟩
    · exact ⟨1, (hone _ _ hne).symm⟩

private lemma sq_mul_nat_eq_int_imp_rat_mem_int {q : ℚ} {Δ : ℕ} (hΔ : Squarefree Δ)
    {k : ℤ} (hq : q ^ 2 * (Δ : ℚ) = (k : ℚ)) : q ∈ Set.range ((↑) : ℤ → ℚ) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (Δ : ℚ) = (k : ℚ) := by
    simpa [Rat.num_div_den] using hq
  have hint_eq : q.num ^ 2 * (Δ : ℤ) = k * ((q.den ^ 2 : ℕ) : ℤ) := Int.cast_injective (α := ℚ) (by
    push_cast; field_simp [hden_ne] at hq' ⊢; linarith)
  have hdvd : q.den * q.den ∣ Δ := by
    have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
    have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 * Δ := by
      rw [← Int.natCast_dvd_natCast]
      have hcast : ((q.num.natAbs ^ 2 * Δ : ℕ) : ℤ) = q.num ^ 2 * (Δ : ℤ) := by
        push_cast; rw [sq_abs]
      rw [hcast, hint_eq]; exact ⟨k, by ring⟩
    simpa [sq] using hcop.symm.dvd_of_dvd_mul_left hdvd_nat
  have hden_one := Nat.isUnit_iff.mp (hΔ q.den hdvd)
  exact ⟨q.num, by rw [← q.num_div_den, hden_one]; simp⟩

private lemma modEq_two_of_sq_mul_squarefree {a c n : ℤ} {Δ : ℕ} (hΔ : Squarefree Δ)
    (heq : c ^ 2 * (Δ : ℤ) = a ^ 2 - 4 * n) : c ≡ a [ZMOD 2] := by
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' c with ⟨m, rfl | rfl⟩
  · exact Int.modEq_iff_dvd.mpr ⟨k - m, by ring⟩
  · exfalso
    have h1 : (2 * m + 1) ^ 2 * (Δ : ℤ) = 4 * (m ^ 2 + m) * (Δ : ℤ) + (Δ : ℤ) := by ring
    have h2 : (2 * k) ^ 2 - 4 * n = 4 * (k ^ 2 - n) := by ring
    have hΔ4 : (Δ : ℤ) = 4 * (k ^ 2 - n - (m ^ 2 + m) * (Δ : ℤ)) := by linarith
    have hu := hΔ 2 (Int.natCast_dvd_natCast.mp ⟨k ^ 2 - n - (m ^ 2 + m) * (Δ : ℤ), by
      simpa [mul_assoc] using hΔ4⟩)
    norm_num at hu
  · exfalso
    have h1 : (2 * m) ^ 2 * (Δ : ℤ) = 4 * (m ^ 2 * (Δ : ℤ)) := by ring
    have h2 : (2 * k + 1) ^ 2 - 4 * n = 4 * (k ^ 2 + k - n) + 1 := by ring
    rw [h1, h2] at heq; omega
  · exact Int.modEq_iff_dvd.mpr ⟨k - m, by ring⟩

private lemma sqrt_nat_not_mem_range_ratCast {Δ : ℕ} (hΔ_gt : 1 < Δ) (hΔ : Squarefree Δ) :
    Real.sqrt Δ ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  have hq_sq : q ^ 2 * (1 : ℚ) = (Δ : ℚ) := Rat.cast_injective (α := ℝ) (by
    push_cast; rw [hq, Real.sq_sqrt (Nat.cast_nonneg Δ), mul_one])
  obtain ⟨k, hk⟩ := sq_mul_nat_eq_int_imp_rat_mem_int squarefree_one hq_sq
  have hk_sq : ((k ^ 2 : ℤ) : ℚ) = ((Δ : ℤ) : ℚ) := by push_cast; simpa [← hk] using hq_sq
  have hk_int : k.natAbs ^ 2 = Δ :=
    Int.ofNat.inj (by simpa [Int.natAbs_sq] using Int.cast_injective (α := ℚ) hk_sq)
  have hu := hΔ k.natAbs ⟨1, by rw [← sq, hk_int, mul_one]⟩
  rw [Nat.isUnit_iff.mp hu, one_pow] at hk_int; omega

private lemma mem_quadratic_field_of_mem_adjoin_sqrt {F : Type*} [Field F] [Algebra ℚ F]
    {s : F} {Δ : ℕ} (hs_sq : s ^ 2 = algebraMap ℚ F (Δ : ℚ))
    (hs_not_rat : s ∉ Set.range (algebraMap ℚ F))
    {x : F} (hx : x ∈ IntermediateField.adjoin ℚ ({s} : Set F)) :
    ∃ α β : ℚ, x = algebraMap ℚ F α + algebraMap ℚ F β * s := by
  have hmap_ne : ∀ r : ℚ, r ≠ 0 → algebraMap ℚ F r ≠ 0 := fun r hr h ↦
    hr ((RingHom.injective (algebraMap ℚ F)) (by simpa using h))
  let L : IntermediateField ℚ F :=
    { carrier := {y : F | ∃ α β : ℚ, y = algebraMap ℚ F α + algebraMap ℚ F β * s}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩; exact ⟨α₁ + α₂, β₁ + β₂, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩
        refine ⟨α₁ * α₂ + β₁ * β₂ * (Δ : ℚ), α₁ * β₂ + β₁ * α₂, ?_⟩
        calc _ = algebraMap ℚ F (α₁ * α₂) + algebraMap ℚ F (α₁ * β₂ + β₁ * α₂) * s +
                algebraMap ℚ F (β₁ * β₂) * s ^ 2 := by push_cast; ring
          _ = _ := by rw [hs_sq]; push_cast; ring
      inv_mem' := by
        rintro y ⟨α, β, rfl⟩
        by_cases hy : algebraMap ℚ F α + algebraMap ℚ F β * s = 0
        · rw [hy]; exact ⟨0, 0, by simp⟩
        · have hdenom_ne : α ^ 2 - β ^ 2 * (Δ : ℚ) ≠ 0 := by
            intro h0
            have hprod : (algebraMap ℚ F α + algebraMap ℚ F β * s) *
                (algebraMap ℚ F α - algebraMap ℚ F β * s) = 0 := by
              rw [show (algebraMap ℚ F α + algebraMap ℚ F β * s) *
                  (algebraMap ℚ F α - algebraMap ℚ F β * s) =
                  algebraMap ℚ F (α ^ 2) - algebraMap ℚ F (β ^ 2) * s ^ 2 by push_cast; ring,
                hs_sq, ← map_mul, ← map_sub, h0, map_zero]
            have hconj := (mul_eq_zero.mp hprod).resolve_left hy
            by_cases hβ : β = 0
            · rw [hβ, map_zero, zero_mul, sub_zero] at hconj
              rw [hβ, map_zero, zero_mul, add_zero] at hy; exact hy hconj
            · exact hs_not_rat ⟨α / β, by
                rw [map_div₀, div_eq_iff (hmap_ne β hβ), mul_comm]; exact sub_eq_zero.mp hconj⟩
          refine ⟨α / (α ^ 2 - β ^ 2 * (Δ : ℚ)), -β / (α ^ 2 - β ^ 2 * (Δ : ℚ)), ?_⟩
          rw [inv_eq_one_div, div_eq_iff hy]; symm
          simp only [map_div₀, map_neg]
          rw [show (algebraMap ℚ F α / algebraMap ℚ F (α ^ 2 - β ^ 2 * (Δ : ℚ)) +
              -(algebraMap ℚ F β) / algebraMap ℚ F (α ^ 2 - β ^ 2 * (Δ : ℚ)) * s) *
              (algebraMap ℚ F α + algebraMap ℚ F β * s) =
              (algebraMap ℚ F (α ^ 2) - algebraMap ℚ F (β ^ 2) * s ^ 2) /
              algebraMap ℚ F (α ^ 2 - β ^ 2 * (Δ : ℚ)) by push_cast; ring,
            hs_sq, ← map_mul, ← map_sub, div_self (hmap_ne _ hdenom_ne)]
      algebraMap_mem' := fun q ↦ ⟨q, 0, by simp⟩ }
  have hle : IntermediateField.adjoin ℚ ({s} : Set F) ≤ L :=
    IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨0, 1, by simp⟩
  exact hle hx

private lemma sum_mem_int_of_galois {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {S : Finset ℝ} (hS_sub : S ⊆ M.charpoly.roots.toFinset)
    (hS_gal : ∀ (ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
        (θ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)),
        (θ : ℝ) ∈ S → (ψ θ : ℝ) ∈ S) :
    (∑ θ ∈ S, θ) ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  let F := IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)
  obtain ⟨_, _⟩ := isGalois_adjoin_roots_of_int hM hp
  let S_F : Finset F := S.attach.map
    ⟨fun θ ↦ ⟨θ.1, IntermediateField.subset_adjoin ℚ _ (hS_sub θ.2)⟩, fun _ _ h ↦ by simpa using h⟩
  have hmem_SF (x : F) : x ∈ S_F ↔ (x : ℝ) ∈ S := by
    simp only [S_F, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
  let sumF : F := ∑ x ∈ S_F, x
  have hsum_val : (sumF : ℝ) = ∑ θ ∈ S, θ := by
    change F.val (∑ x ∈ S_F, x) = _
    rw [map_sum]; simp only [S_F, Finset.sum_map]; exact Finset.sum_attach S fun θ ↦ θ
  have hsum_fix : ∀ ψ : F ≃ₐ[ℚ] F, ψ sumF = sumF := fun ψ ↦ by
    simp only [sumF, map_sum]
    refine Finset.sum_bij (fun x _ ↦ ψ x)
      (fun x hx ↦ (hmem_SF (ψ x)).mpr (hS_gal ψ x ((hmem_SF x).mp hx)))
      (fun _ _ _ _ h ↦ ψ.injective h)
      (fun y hy ↦ ⟨ψ.symm y, (hmem_SF (ψ.symm y)).mpr
        (hS_gal ψ.symm y ((hmem_SF y).mp hy)), by simp⟩) (fun _ _ ↦ rfl)
  obtain ⟨sumQ, hsumQ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed sumF).mpr hsum_fix
  exact rat_mem_int_of_isIntegral_real
    (IsIntegral.sum id fun θ hθ ↦ isIntegral_of_mem_roots_int_charpoly hp (hS_sub hθ))
    ⟨sumQ, by simpa [hsum_val] using congrArg Subtype.val hsumQ⟩

private lemma diff_sq_mem_int_of_galois {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {S : Finset ℝ} (hS_sub : S ⊆ M.charpoly.roots.toFinset)
    (hS_gal : ∀ (ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
        (θ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)),
        (θ : ℝ) ∈ S → (ψ θ : ℝ) ∈ S)
    (hS_rat : SatisfiesRatioCondition S) {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S)
    (hne : x₀ ≠ x₁) :
    (x₁ - x₀) ^ 2 ∈ Set.range ((↑) : ℤ → ℝ) := by
  let F := IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)
  obtain ⟨_, _⟩ := isGalois_adjoin_roots_of_int hM hp
  have : Finite (F ≃ₐ[ℚ] F) := Finite.of_fintype (F ≃ₐ[ℚ] F)
  let x₀_F : F := ⟨x₀, IntermediateField.subset_adjoin ℚ _ (hS_sub hx₀)⟩
  let x₁_F : F := ⟨x₁, IntermediateField.subset_adjoin ℚ _ (hS_sub hx₁)⟩
  let δ_F : F := x₁_F - x₀_F
  have hδ_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hδ_F_ne : δ_F ≠ 0 := fun h ↦ hδ_ne (by simpa [δ_F] using congrArg Subtype.val h)
  have hκ_ex : ∀ ψ : F ≃ₐ[ℚ] F, ∃ k : ℚ, (k : ℝ) = (ψ δ_F : ℝ) / (x₁ - x₀) := fun ψ ↦ by
    simpa [δ_F] using hS_rat (ψ x₁_F : ℝ) (hS_gal ψ x₁_F hx₁) (ψ x₀_F : ℝ)
      (hS_gal ψ x₀_F hx₀) x₁ hx₁ x₀ hx₀ hne.symm
  let κ : (F ≃ₐ[ℚ] F) → ℚ := fun ψ ↦ Classical.choose (hκ_ex ψ)
  have hκ_spec : ∀ ψ : F ≃ₐ[ℚ] F, ψ δ_F = algebraMap ℚ F (κ ψ) * δ_F := fun ψ ↦
    F.val.injective (by
      change (ψ δ_F : ℝ) = (κ ψ : ℝ) * (x₁ - x₀)
      rw [Classical.choose_spec (hκ_ex ψ), div_mul_cancel₀ _ hδ_ne])
  have hκ_mul : ∀ ψ₁ ψ₂ : F ≃ₐ[ℚ] F, κ (ψ₁ * ψ₂) = κ ψ₁ * κ ψ₂ := fun ψ₁ ψ₂ ↦
    (RingHom.injective (algebraMap ℚ F)) (mul_right_cancel₀ hδ_F_ne (by
      rw [← hκ_spec (ψ₁ * ψ₂)]; change ψ₁ (ψ₂ δ_F) = _
      rw [hκ_spec ψ₂, map_mul, AlgEquiv.commutes, hκ_spec ψ₁, map_mul]; ring))
  have hκ_one : κ 1 = 1 := (RingHom.injective (algebraMap ℚ F)) (mul_right_cancel₀ hδ_F_ne (by
    rw [← hκ_spec 1, AlgEquiv.one_apply, map_one, one_mul]))
  have hκ_pow : ∀ (ψ : F ≃ₐ[ℚ] F) (n : ℕ), κ (ψ ^ n) = (κ ψ) ^ n := fun ψ n ↦ by
    induction n with | zero => simp [hκ_one] | succ n ih => rw [pow_succ, pow_succ, hκ_mul, ih]
  have hκ_sq : ∀ ψ : F ≃ₐ[ℚ] F, κ ψ = 1 ∨ κ ψ = -1 := fun ψ ↦ by
    obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite ψ)
    exact (abs_eq (by norm_num)).mp ((pow_eq_one_iff_of_nonneg (abs_nonneg _) hn_pos.ne').mp
      (by rw [← abs_pow, ← hκ_pow, hpow, hκ_one, abs_one]))
  obtain ⟨D_Q, hD_Q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (δ_F ^ 2)).mpr fun ψ ↦ by
    rw [map_pow, hκ_spec ψ, mul_pow, ← map_pow]; rcases hκ_sq ψ with h | h <;> simp [h]
  exact rat_mem_int_of_isIntegral_real
    ((IsIntegral.sub (isIntegral_of_mem_roots_int_charpoly hp (hS_sub hx₁))
      (isIntegral_of_mem_roots_int_charpoly hp (hS_sub hx₀))).pow 2)
    ⟨D_Q, by simpa [δ_F] using congrArg Subtype.val hD_Q⟩

private lemma quadratic_elem_rep {F : Type*} [Field F] [Algebra ℚ F] [Algebra F ℝ]
    [IsScalarTower ℚ F ℝ] {s_F : F} {Δ : ℕ} (hΔ_sf : Squarefree Δ)
    (hs_val : algebraMap F ℝ s_F = Real.sqrt Δ) (hs_sq : s_F ^ 2 = algebraMap ℚ F (Δ : ℚ))
    (hs_not_rat : s_F ∉ Set.range (algebraMap ℚ F)) (ψ₀ : F ≃ₐ[ℚ] F) (hψ₀ : ψ₀ s_F = -s_F)
    {θ_F : F} (hθ_K : θ_F ∈ IntermediateField.adjoin ℚ ({s_F} : Set F))
    (hint1 : IsIntegral ℤ (algebraMap F ℝ θ_F))
    (hint2 : IsIntegral ℤ (algebraMap F ℝ (ψ₀ θ_F))) :
    ∃ a_θ c_θ : ℤ, c_θ ≡ a_θ [ZMOD 2] ∧
      algebraMap F ℝ θ_F = ((a_θ : ℝ) + (c_θ : ℝ) * Real.sqrt Δ) / 2 ∧
      algebraMap F ℝ (θ_F + ψ₀ θ_F) = (a_θ : ℝ) := by
  obtain ⟨α, β, hαβ⟩ := mem_quadratic_field_of_mem_adjoin_sqrt hs_sq hs_not_rat hθ_K
  have hsum_F : θ_F + ψ₀ θ_F = algebraMap ℚ F (2 * α) := by
    rw [hαβ]; simp only [map_add, map_mul, map_ofNat, AlgEquiv.commutes, hψ₀]; ring
  have hprod_F : θ_F * ψ₀ θ_F = algebraMap ℚ F (α ^ 2 - β ^ 2 * (Δ : ℚ)) := by
    rw [hαβ]; simp only [map_add, map_mul, AlgEquiv.commutes, hψ₀]
    calc (algebraMap ℚ F α + algebraMap ℚ F β * s_F) *
          (algebraMap ℚ F α + algebraMap ℚ F β * -s_F)
        = algebraMap ℚ F (α ^ 2) - algebraMap ℚ F (β ^ 2) * s_F ^ 2 := by push_cast; ring
      _ = algebraMap ℚ F (α ^ 2 - β ^ 2 * (Δ : ℚ)) := by rw [hs_sq]; push_cast; ring
  have hsum_R : algebraMap F ℝ θ_F + algebraMap F ℝ (ψ₀ θ_F) = ((2 * α : ℚ) : ℝ) := by
    rw [← map_add, hsum_F, ← IsScalarTower.algebraMap_apply]; rfl
  have hprod_R : algebraMap F ℝ θ_F * algebraMap F ℝ (ψ₀ θ_F) =
      ((α ^ 2 - β ^ 2 * (Δ : ℚ) : ℚ) : ℝ) := by
    rw [← map_mul, hprod_F, ← IsScalarTower.algebraMap_apply]; rfl
  obtain ⟨a_θ, ha_θ⟩ := rat_mem_int_of_isIntegral_real (hint1.add hint2) ⟨2 * α, hsum_R.symm⟩
  obtain ⟨n_θ, hn_θ⟩ := rat_mem_int_of_isIntegral_real (hint1.mul hint2)
    ⟨α ^ 2 - β ^ 2 * (Δ : ℚ), hprod_R.symm⟩
  have ha_Q : (2 * α : ℚ) = (a_θ : ℚ) :=
    Rat.cast_injective (α := ℝ) (by rw [← hsum_R, ← ha_θ]; simp)
  have hn_Q : α ^ 2 - β ^ 2 * (Δ : ℚ) = (n_θ : ℚ) :=
    Rat.cast_injective (α := ℝ) (by rw [← hprod_R, ← hn_θ]; simp)
  have h2β_sq : (2 * β) ^ 2 * (Δ : ℚ) = ((a_θ ^ 2 - 4 * n_θ : ℤ) : ℚ) := by
    push_cast; rw [← ha_Q, ← hn_Q]; ring
  obtain ⟨c_θ, hc_θ⟩ := sq_mul_nat_eq_int_imp_rat_mem_int hΔ_sf h2β_sq
  have hZ_eq : c_θ ^ 2 * (Δ : ℤ) = a_θ ^ 2 - 4 * n_θ := by
    have hL : ((c_θ ^ 2 * (Δ : ℤ) : ℤ) : ℚ) = (2 * β) ^ 2 * (Δ : ℚ) := by push_cast; rw [hc_θ]
    exact Int.cast_injective (α := ℚ) (hL.trans h2β_sq)
  refine ⟨a_θ, c_θ, modEq_two_of_sq_mul_squarefree hΔ_sf hZ_eq, ?_,
    by rw [map_add, hsum_R, ha_Q]; simp⟩
  have hθ_R : algebraMap F ℝ θ_F = (α : ℝ) + (β : ℝ) * Real.sqrt Δ := by
    have h := congrArg (algebraMap F ℝ) hαβ
    rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      hs_val] at h
    simpa using h
  have h2α_R : ((a_θ : ℤ) : ℝ) = 2 * (α : ℝ) := by simpa using congrArg ((↑) : ℚ → ℝ) ha_Q.symm
  have h2β_R : ((c_θ : ℤ) : ℝ) = 2 * (β : ℝ) := by simpa using congrArg ((↑) : ℚ → ℝ) hc_θ
  rw [hθ_R, h2α_R, h2β_R]; ring

private lemma quadratic_case_of_godsil {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {S : Finset ℝ} (hS_sub : S ⊆ M.charpoly.roots.toFinset)
    (hS_gal : ∀ (ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
        (θ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)),
        (θ : ℝ) ∈ S → (ψ θ : ℝ) ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (h2 : 2 ≤ S.card) {sumZ : ℤ} (hsumZ : (sumZ : ℝ) = ∑ θ ∈ S, θ)
    {r : ℝ → ℚ} {R : ℚ} (hR : R = ∑ θ ∈ S, r θ) {δ : ℝ}
    (hδ_mem : δ ∈ IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
    (hr_spec : ∀ θ ∈ S, θ - x₀ = (r θ : ℝ) * δ)
    {Δ m : ℕ} (hΔ_gt : 1 < Δ) (hΔ_sf : Squarefree Δ)
    (hδ_pm : δ = (m : ℝ) * Real.sqrt Δ ∨ δ = -((m : ℝ) * Real.sqrt Δ)) (hm_pos : 0 < m) :
    2 ≤ S.card ∧
      (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _) S).card ≤ 1 ∧
      ∃ (a : ℤ) (Δ' : ℕ), 1 < Δ' ∧ Squarefree Δ' ∧
        ∃ c : ℝ → ℤ, ∀ θ ∈ S,
          c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ') / 2 := by
  classical
  let F := IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)
  obtain ⟨_, _⟩ := isGalois_adjoin_roots_of_int hM hp
  have hmemF : ∀ θ ∈ S, θ ∈ F := fun θ hθ ↦ IntermediateField.subset_adjoin ℚ _ (hS_sub hθ)
  have hint_S : ∀ θ ∈ S, IsIntegral ℤ θ :=
    fun θ hθ ↦ isIntegral_of_mem_roots_int_charpoly hp (hS_sub hθ)
  have hs_not_rat : Real.sqrt Δ ∉ Set.range ((↑) : ℚ → ℝ) :=
    sqrt_nat_not_mem_range_ratCast hΔ_gt hΔ_sf
  have hs_mem_F : Real.sqrt Δ ∈ F := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rcases hδ_pm with h | h
    · exact (show Real.sqrt Δ = δ / m by rw [h, mul_div_cancel_left₀ _ hm_ne]) ▸
        F.div_mem hδ_mem (F.algebraMap_mem (m : ℚ))
    · exact (show Real.sqrt Δ = -δ / m by rw [h, neg_neg, mul_div_cancel_left₀ _ hm_ne]) ▸
        F.div_mem (F.neg_mem hδ_mem) (F.algebraMap_mem (m : ℚ))
  let s_F : F := ⟨Real.sqrt Δ, hs_mem_F⟩
  have hs_sq : s_F ^ 2 = algebraMap ℚ F (Δ : ℚ) := F.val.injective (by simp [s_F])
  have hs_not_rat_F : s_F ∉ Set.range (algebraMap ℚ F) := fun ⟨q_s, hq_s⟩ ↦
    hs_not_rat ⟨q_s, by simpa [s_F] using congrArg Subtype.val hq_s⟩
  let K_Δ : IntermediateField ℚ F := IntermediateField.adjoin ℚ ({s_F} : Set F)
  let δ_F : F := ⟨δ, hδ_mem⟩
  have hδ_eq_F : δ_F = algebraMap ℚ F (m : ℚ) * s_F ∨
      δ_F = -(algebraMap ℚ F (m : ℚ) * s_F) := by
    rcases hδ_pm with h | h <;> [left; right] <;>
      exact F.val.injective (by simpa [δ_F, s_F] using h)
  have hx₀_mem_KΔ : (⟨x₀, hmemF x₀ hx₀⟩ : F) ∈ K_Δ := by
    rw [← IsGalois.fixedField_fixingSubgroup K_Δ, IntermediateField.mem_fixedField_iff]
    intro ψ hψ
    have hψs : ψ s_F = s_F := (IntermediateField.mem_fixingSubgroup_iff K_Δ ψ).mp hψ s_F
      (IntermediateField.subset_adjoin ℚ _ rfl)
    have hψδ : ψ δ_F = δ_F := by
      rcases hδ_eq_F with h | h <;> rw [h] <;> simp [map_mul, map_neg, hψs]
    have hrel_F : algebraMap ℚ F (sumZ : ℚ) -
        algebraMap ℚ F (S.card : ℚ) * ⟨x₀, hmemF x₀ hx₀⟩ = algebraMap ℚ F R * δ_F := by
      apply F.val.injective
      calc (sumZ : ℝ) - (S.card : ℝ) * x₀
          = ∑ θ ∈ S, (θ - x₀) := by
            rw [hsumZ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ θ ∈ S, (r θ : ℝ) * δ := Finset.sum_congr rfl fun θ hθ ↦ hr_spec θ hθ
        _ = (R : ℝ) * δ := by rw [hR, Rat.cast_sum, Finset.sum_mul]
    have hrel_ψ := congrArg ψ hrel_F
    rw [map_sub, map_mul, ψ.commutes, ψ.commutes, map_mul, ψ.commutes, hψδ, ← hrel_F] at hrel_ψ
    exact mul_left_cancel₀ (fun h ↦ (Nat.cast_ne_zero (R := ℚ)).mpr (by omega : S.card ≠ 0)
      ((RingHom.injective (algebraMap ℚ F)) (by simpa using h))) (sub_right_inj.mp hrel_ψ)
  have hmem_KΔ : ∀ (θ : ℝ) (hθ : θ ∈ S), (⟨θ, hmemF θ hθ⟩ : F) ∈ K_Δ := fun θ hθ ↦ by
    have hθ_eq : (⟨θ, hmemF θ hθ⟩ : F) =
        ⟨x₀, hmemF x₀ hx₀⟩ + algebraMap ℚ F (r θ) * δ_F := F.val.injective (by
      change θ = x₀ + (r θ : ℝ) * δ; linarith [hr_spec θ hθ])
    rw [hθ_eq]; refine K_Δ.add_mem hx₀_mem_KΔ (K_Δ.mul_mem (K_Δ.algebraMap_mem _) ?_)
    rcases hδ_eq_F with h | h <;> rw [h]
    · exact K_Δ.mul_mem (K_Δ.algebraMap_mem _) (IntermediateField.subset_adjoin ℚ _ rfl)
    · exact K_Δ.neg_mem
        (K_Δ.mul_mem (K_Δ.algebraMap_mem _) (IntermediateField.subset_adjoin ℚ _ rfl))
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : F ≃ₐ[ℚ] F, ψ₀ s_F = -s_F := by
    have hnot : ¬ ∀ ψ : F ≃ₐ[ℚ] F, ψ s_F = s_F := fun hall ↦
      hs_not_rat_F ((IsGalois.mem_range_algebraMap_iff_fixed s_F).mpr hall)
    push Not at hnot; obtain ⟨ψ₀, hψ₀⟩ := hnot
    exact ⟨ψ₀, (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hs_sq, ψ₀.commutes])).resolve_left hψ₀⟩
  have hrep_ex : ∀ (θ : ℝ) (hθ : θ ∈ S), ∃ a_θ c_θ : ℤ, c_θ ≡ a_θ [ZMOD 2] ∧
      θ = ((a_θ : ℝ) + (c_θ : ℝ) * Real.sqrt Δ) / 2 ∧
      ((⟨θ, hmemF θ hθ⟩ + ψ₀ ⟨θ, hmemF θ hθ⟩ : F) : ℝ) = (a_θ : ℝ) := fun θ hθ ↦
    quadratic_elem_rep hΔ_sf rfl hs_sq hs_not_rat_F ψ₀ hψ₀ (hmem_KΔ θ hθ) (hint_S θ hθ)
      (hint_S _ (hS_gal ψ₀ ⟨θ, hmemF θ hθ⟩ hθ))
  let a_fn : ℝ → ℤ := fun θ ↦ if hθ : θ ∈ S then (hrep_ex θ hθ).choose else 0
  let c_fn : ℝ → ℤ := fun θ ↦ if hθ : θ ∈ S then (hrep_ex θ hθ).choose_spec.choose else 0
  have hc_spec : ∀ (θ : ℝ) (hθ : θ ∈ S), c_fn θ ≡ a_fn θ [ZMOD 2] ∧
      θ = ((a_fn θ : ℝ) + (c_fn θ : ℝ) * Real.sqrt Δ) / 2 ∧
      ((⟨θ, hmemF θ hθ⟩ + ψ₀ ⟨θ, hmemF θ hθ⟩ : F) : ℝ) = (a_fn θ : ℝ) := fun θ hθ ↦ by
    simpa [a_fn, c_fn, hθ] using (hrep_ex θ hθ).choose_spec.choose_spec
  let a : ℤ := a_fn x₀
  have ha_const : ∀ (θ : ℝ) (hθ : θ ∈ S), a_fn θ = a := fun θ hθ ↦ by
    let θ_F : F := ⟨θ, hmemF θ hθ⟩; let x₀_F : F := ⟨x₀, hmemF x₀ hx₀⟩
    have hψ₀_diff : ψ₀ (θ_F - x₀_F) = -(θ_F - x₀_F) := by
      let coeff_Q : ℚ := r θ * (if δ = (m : ℝ) * Real.sqrt Δ then (m : ℚ) else -(m : ℚ))
      have hdiff_F : θ_F - x₀_F = algebraMap ℚ F coeff_Q * s_F := F.val.injective (by
        change θ - x₀ = (coeff_Q : ℝ) * Real.sqrt Δ; rw [hr_spec θ hθ]; dsimp [coeff_Q]
        split_ifs with hs <;> [rw [hs]; rw [hδ_pm.resolve_left hs]] <;> push_cast <;> ring)
      rw [hdiff_F, map_mul, ψ₀.commutes, hψ₀]; ring
    have heq_sum : ((θ_F + ψ₀ θ_F : F) : ℝ) = ((x₀_F + ψ₀ x₀_F : F) : ℝ) := by
      have hval := congrArg Subtype.val hψ₀_diff; rw [map_sub] at hval
      change (ψ₀ θ_F : ℝ) - (ψ₀ x₀_F : ℝ) = -(θ - x₀) at hval
      change θ + (ψ₀ θ_F : ℝ) = x₀ + (ψ₀ x₀_F : ℝ); linarith
    exact Int.cast_injective (α := ℝ) (by
      rw [← (hc_spec θ hθ).2.2, ← (hc_spec x₀ hx₀).2.2]; exact heq_sum)
  have hrat_card :
      (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _) S).card ≤ 1 := by
    rw [Finset.card_le_one]; intro θ₁ hθ₁ θ₂ hθ₂
    rw [Finset.mem_filter] at hθ₁ hθ₂; by_contra hne_θ
    obtain ⟨q₁, hq₁⟩ := hθ₁.2; obtain ⟨q₂, hq₂⟩ := hθ₂.2
    have h1 := (hc_spec θ₁ hθ₁.1).2.1; rw [ha_const θ₁ hθ₁.1] at h1
    have h2 := (hc_spec θ₂ hθ₂.1).2.1; rw [ha_const θ₂ hθ₂.1] at h2
    have hc_ne : (c_fn θ₁ : ℝ) - (c_fn θ₂ : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Int.cast_injective.ne fun hc_eq ↦ hne_θ (by rw [h1, h2, hc_eq]))
    have hdiff_eq : θ₁ - θ₂ = ((c_fn θ₁ : ℝ) - (c_fn θ₂ : ℝ)) / 2 * Real.sqrt Δ := by
      have : θ₁ - θ₂ = ((a : ℝ) + (c_fn θ₁ : ℝ) * Real.sqrt Δ) / 2 -
          ((a : ℝ) + (c_fn θ₂ : ℝ) * Real.sqrt Δ) / 2 := by rw [← h1, ← h2]
      rw [this]; ring
    exact hs_not_rat ⟨2 * (q₁ - q₂) / ((c_fn θ₁ - c_fn θ₂ : ℤ) : ℚ), by
      push_cast; rw [hq₁, hq₂, hdiff_eq]; field_simp [hc_ne]⟩
  exact ⟨h2, hrat_card, a, Δ, hΔ_gt, hΔ_sf, c_fn, fun θ hθ ↦
    ⟨by simpa [ha_const θ hθ] using (hc_spec θ hθ).1,
     by simpa [ha_const θ hθ] using (hc_spec θ hθ).2.1⟩⟩

/-- **Godsil's quadratic-integer criterion** on ratio-closed Galois-invariant eigenvalue sets. -/
theorem godsil_quadratic_integer_criterion {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {S : Finset ℝ} (hS_ne : S.Nonempty) (hS_sub : S ⊆ M.charpoly.roots.toFinset)
    (hS_gal : ∀ (ψ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ))
        (θ : IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)),
        (θ : ℝ) ∈ S → (ψ θ : ℝ) ∈ S)
    (hS_rat : SatisfiesRatioCondition S) :
    (∑ θ ∈ S, θ) ∈ Set.range ((↑) : ℤ → ℝ) ∧
      ((∀ θ ∈ S, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∨
        (2 ≤ S.card ∧
          (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _) S).card ≤ 1 ∧
          ∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
            ∃ c : ℝ → ℤ, ∀ θ ∈ S,
              c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2)) := by
  classical
  have hsum_int := sum_mem_int_of_galois hM hp hS_sub hS_gal
  refine ⟨hsum_int, ?_⟩
  by_cases hcard : S.card < 2
  · left; obtain ⟨θ₀, rfl⟩ := Finset.card_eq_one.mp
      (by have := Finset.Nonempty.card_pos hS_ne; omega : S.card = 1)
    intro θ hθ; rw [Finset.mem_singleton] at hθ; subst hθ; simpa using hsum_int
  · have h2 : 2 ≤ S.card := Nat.le_of_not_lt hcard
    obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (Nat.succ_le_iff.mp h2)
    let δ : ℝ := x₁ - x₀; have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hr_ex : ∀ θ ∈ S, ∃ r : ℚ, (r : ℝ) = (θ - x₀) / δ :=
      fun θ hθ ↦ hS_rat θ hθ x₀ hx₀ x₁ hx₁ x₀ hx₀ hne.symm
    let r : ℝ → ℚ := fun θ ↦ if hθ : θ ∈ S then Classical.choose (hr_ex θ hθ) else 0
    have hr_spec : ∀ θ ∈ S, θ - x₀ = (r θ : ℝ) * δ := fun θ hθ ↦ by
      have hrc : (r θ : ℝ) = (θ - x₀) / δ := by simp [r, hθ, Classical.choose_spec (hr_ex θ hθ)]
      rw [hrc, div_mul_cancel₀ _ hδ_ne]
    obtain ⟨D, hD⟩ := diff_sq_mem_int_of_galois hM hp hS_sub hS_gal hS_rat hx₀ hx₁ hne
    have hD_pos : 0 < D := Int.cast_pos.mp (hD.symm ▸ sq_pos_of_ne_zero hδ_ne)
    have hd_eq : (D.toNat : ℝ) = δ ^ 2 := by
      rw [← Int.cast_natCast D.toNat, Int.toNat_of_nonneg hD_pos.le, hD]
    obtain ⟨Δ, m, hΔ_pos, hm_pos, hmΔ, hΔ_sf⟩ :=
      Nat.sq_mul_squarefree_of_pos (Int.lt_toNat.mpr hD_pos)
    have hδ_pm : δ = (m : ℝ) * Real.sqrt Δ ∨ δ = -((m : ℝ) * Real.sqrt Δ) := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← hd_eq, ← hmΔ, mul_pow]
      push_cast; rw [Real.sq_sqrt (Nat.cast_nonneg Δ)]
    obtain ⟨sumZ, hsumZ⟩ := hsum_int
    by_cases hΔ_one : Δ = 1
    · left
      obtain ⟨δ_Z, hδ_Z⟩ : δ ∈ Set.range ((↑) : ℤ → ℝ) := by
        rcases hδ_pm with h | h <;> [exact ⟨m, by simp [h, hΔ_one]⟩;
          exact ⟨-(m : ℤ), by simp [h, hΔ_one]⟩]
      have hsum_rel : (∑ θ ∈ S, θ) - (S.card : ℝ) * x₀ = ((∑ θ ∈ S, r θ : ℚ) : ℝ) * δ := by
        calc (∑ θ ∈ S, θ) - (S.card : ℝ) * x₀
            = ∑ θ ∈ S, (θ - x₀) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ θ ∈ S, (r θ : ℝ) * δ := Finset.sum_congr rfl fun θ hθ ↦ hr_spec θ hθ
          _ = ((∑ θ ∈ S, r θ : ℚ) : ℝ) * δ := by rw [← Finset.sum_mul, ← Rat.cast_sum]
      obtain ⟨q₀, hq₀⟩ : x₀ ∈ Set.range ((↑) : ℚ → ℝ) := by
        refine ⟨((sumZ : ℚ) - (∑ θ ∈ S, r θ) * (δ_Z : ℚ)) / (S.card : ℚ), ?_⟩
        push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), ← Rat.cast_sum, hsumZ, hδ_Z]
        linarith [hsum_rel]
      exact fun θ hθ ↦ rat_mem_int_of_isIntegral_real
        (isIntegral_of_mem_roots_int_charpoly hp (hS_sub hθ))
        ⟨q₀ + r θ * (δ_Z : ℚ), by push_cast; rw [hq₀, hδ_Z, ← hr_spec θ hθ]; ring⟩
    · right
      exact quadratic_case_of_godsil hM hp hS_sub hS_gal hx₀ h2 hsumZ rfl
        ((IntermediateField.adjoin ℚ (M.charpoly.roots.toFinset : Set ℝ)).sub_mem
          (IntermediateField.subset_adjoin ℚ _ (hS_sub hx₁))
          (IntermediateField.subset_adjoin ℚ _ (hS_sub hx₀)))
        hr_spec (lt_of_le_of_ne hΔ_pos (Ne.symm hΔ_one)) hΔ_sf hδ_pm hm_pos

/-- The two cases in `godsil_quadratic_integer_criterion` are mutually exclusive. -/
theorem godsil_quadratic_cases_disjoint (S : Finset ℝ) :
    ¬ ((∀ θ ∈ S, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∧ (2 ≤ S.card ∧
        (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _) S).card ≤ 1)) := by
  classical
  rintro ⟨hint, h2, hle⟩
  rw [Finset.filter_eq_self.mpr fun θ hθ ↦
    let ⟨z, hz⟩ := hint θ hθ; ⟨(z : ℚ), by simpa using hz⟩] at hle; omega

/-- Difference identity in the quadratic case of `godsil_quadratic_integer_criterion`. -/
theorem sub_eq_div_two_mul_sqrt_of_quadratic {S : Finset ℝ} {a : ℤ} {Δ : ℕ} {c : ℝ → ℤ}
    (hc : ∀ θ ∈ S, c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2)
    {θ μ : ℝ} (hθ : θ ∈ S) (hμ : μ ∈ S) :
    (2 : ℤ) ∣ c θ - c μ ∧ θ - μ = (((c θ - c μ) / 2 : ℤ) : ℝ) * Real.sqrt Δ := by
  have hdvd : (2 : ℤ) ∣ c θ - c μ := by
    simpa only [sub_sub_sub_cancel_left] using
      dvd_sub (Int.modEq_iff_dvd.mp (hc μ hμ).1) (Int.modEq_iff_dvd.mp (hc θ hθ).1)
  refine ⟨hdvd, ?_⟩; obtain ⟨b, hb⟩ := hdvd
  have hb_real : ((c θ : ℝ) - (c μ : ℝ)) = 2 * (b : ℝ) := by simpa using congrArg ((↑) : ℤ → ℝ) hb
  rw [show (c θ - c μ) / 2 = b by rw [hb]; omega, (hc θ hθ).2, (hc μ hμ).2]
  calc ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2 - ((a : ℝ) + (c μ : ℝ) * Real.sqrt Δ) / 2
      = ((c θ : ℝ) - (c μ : ℝ)) / 2 * Real.sqrt Δ := by ring
    _ = (b : ℝ) * Real.sqrt Δ := by rw [hb_real]; ring

/-- Specialization of `godsil_quadratic_integer_criterion` to `M.eigenvalueSupport u`. -/
theorem godsil_quadratic_integer_criterion_eigenvalueSupport {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    (u : V) (h_rat : SatisfiesRatioCondition (M.eigenvalueSupport u)) :
    (∑ θ ∈ M.eigenvalueSupport u, θ) ∈ Set.range ((↑) : ℤ → ℝ) ∧
      ((∀ θ ∈ M.eigenvalueSupport u, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∨
        (2 ≤ (M.eigenvalueSupport u).card ∧
          (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _)
            (M.eigenvalueSupport u)).card ≤ 1 ∧
          ∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
            ∃ c : ℝ → ℤ, ∀ θ ∈ M.eigenvalueSupport u,
              c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2)) :=
  godsil_quadratic_integer_criterion hM hp (M.eigenvalueSupport_nonempty hM u)
    (M.eigenvalueSupport_subset_roots u) (fun ψ θ hθ ↦ galois_closed_of_rat_aux hM hM_rat
      (fun N x ↦ x ∈ N.eigenvalueSupport u)
      (fun M_Q hMQ ψ' θ' ↦ eigenvalueSupport_map_algEquiv M_Q hMQ ψ' u θ') ψ θ hθ) h_rat

/-- Specialization of `godsil_quadratic_integer_criterion` to nonempty
`M.posEigenvalueSupport u v`. -/
theorem godsil_quadratic_integer_criterion_posEigenvalueSupport {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {u v : V} (hne : (M.posEigenvalueSupport u v).Nonempty)
    (h_rat : SatisfiesRatioCondition (M.posEigenvalueSupport u v)) :
    (∑ θ ∈ M.posEigenvalueSupport u v, θ) ∈ Set.range ((↑) : ℤ → ℝ) ∧
      ((∀ θ ∈ M.posEigenvalueSupport u v, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∨
        (2 ≤ (M.posEigenvalueSupport u v).card ∧
          (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _)
            (M.posEigenvalueSupport u v)).card ≤ 1 ∧
          ∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
            ∃ c : ℝ → ℤ, ∀ θ ∈ M.posEigenvalueSupport u v,
              c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2)) :=
  godsil_quadratic_integer_criterion hM hp hne
    (fun θ hθ ↦ M.eigenvalueSupport_subset_roots u ((M.mem_posEigenvalueSupport_iff u v θ).mp hθ).1)
    (fun ψ θ hθ ↦ galois_closed_of_rat_aux hM hM_rat (fun N x ↦ x ∈ N.posEigenvalueSupport u v)
      (fun M_Q hMQ ψ' θ' ↦ posEigenvalueSupport_map_algEquiv M_Q hMQ ψ' u v θ') ψ θ hθ) h_rat

/-- Specialization of `godsil_quadratic_integer_criterion` to nonempty
`M.negEigenvalueSupport u v`. -/
theorem godsil_quadratic_integer_criterion_negEigenvalueSupport {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly)
    {u v : V} (hne : (M.negEigenvalueSupport u v).Nonempty)
    (h_rat : SatisfiesRatioCondition (M.negEigenvalueSupport u v)) :
    (∑ θ ∈ M.negEigenvalueSupport u v, θ) ∈ Set.range ((↑) : ℤ → ℝ) ∧
      ((∀ θ ∈ M.negEigenvalueSupport u v, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∨
        (2 ≤ (M.negEigenvalueSupport u v).card ∧
          (@Finset.filter _ (· ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.decPred _)
            (M.negEigenvalueSupport u v)).card ≤ 1 ∧
          ∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
            ∃ c : ℝ → ℤ, ∀ θ ∈ M.negEigenvalueSupport u v,
              c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2)) :=
  godsil_quadratic_integer_criterion hM hp hne
    (fun θ hθ ↦ M.eigenvalueSupport_subset_roots u ((M.mem_negEigenvalueSupport_iff u v θ).mp hθ).1)
    (fun ψ θ hθ ↦ galois_closed_of_rat_aux hM hM_rat (fun N x ↦ x ∈ N.negEigenvalueSupport u v)
      (fun M_Q hMQ ψ' θ' ↦ negEigenvalueSupport_map_algEquiv M_Q hMQ ψ' u v θ') ψ θ hθ) h_rat

end GodsilQuadraticCriterion

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- On `(SimpleGraph.pathGraph 3).adjMatrix ℝ`, the eigenvalue support of vertex `0` is
`{0, -Real.sqrt 2, Real.sqrt 2}`. -/
theorem eigenvalueSupport_adjMatrix_pathGraph_three_zero :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).eigenvalueSupport 0 =
      {0, -Real.sqrt 2, Real.sqrt 2} := by
  rw [← posEigenvalueSupport_union_negEigenvalueSupport
      areStronglyCospectral_adjMatrix_pathGraph_three_zero_two,
    posEigenvalueSupport_adjMatrix_pathGraph_three_zero_two,
    negEigenvalueSupport_adjMatrix_pathGraph_three_zero_two]
  ext θ; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- `{0, -Real.sqrt 2, Real.sqrt 2}` satisfies Godsil's ratio condition. -/
theorem satisfiesRatioCondition_eigenvalueSupport_adjMatrix_pathGraph_three_zero :
    SatisfiesRatioCondition (((SimpleGraph.pathGraph 3).adjMatrix ℝ).eigenvalueSupport 0) := by
  rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero]
  intro θ₁ h₁ θ₂ h₂ θ₃ h₃ θ₄ h₄ hne
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcoeff : ∀ x ∈ ({0, -Real.sqrt 2, Real.sqrt 2} : Finset ℝ),
      ∃ k : ℚ, x = (k : ℝ) * Real.sqrt 2 := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨-1, by simp⟩; exact ⟨1, by simp⟩]
  obtain ⟨k₁, rfl⟩ := hcoeff θ₁ h₁; obtain ⟨k₂, rfl⟩ := hcoeff θ₂ h₂
  obtain ⟨k₃, rfl⟩ := hcoeff θ₃ h₃; obtain ⟨k₄, rfl⟩ := hcoeff θ₄ h₄
  refine ⟨(k₁ - k₂) / (k₃ - k₄), ?_⟩; push_cast
  rw [show (k₁ : ℝ) * Real.sqrt 2 - (k₂ : ℝ) * Real.sqrt 2 = ((k₁ : ℝ) - k₂) * Real.sqrt 2 by ring,
    show (k₃ : ℝ) * Real.sqrt 2 - (k₄ : ℝ) * Real.sqrt 2 = ((k₃ : ℝ) - k₄) * Real.sqrt 2 by ring,
    mul_div_mul_right _ _ hs]

/-- Positive witness for `godsil_quadratic_integer_criterion_eigenvalueSupport` on
`(SimpleGraph.pathGraph 3).adjMatrix ℝ` at vertex `0` (`a = 0`, `Δ = 2`, `c ∈ {-2, 0, 2}`). -/
theorem godsil_witness_adjMatrix_pathGraph_three_zero :
    let A := (SimpleGraph.pathGraph 3).adjMatrix ℝ
    let c : ℝ → ℤ := fun θ ↦ if θ = Real.sqrt 2 then 2 else if θ = -Real.sqrt 2 then -2 else 0
    A.IsHermitian ∧ (∀ i j, A i j ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = A.charpoly) ∧
      SatisfiesRatioCondition (A.eigenvalueSupport 0) ∧ (∑ θ ∈ A.eigenvalueSupport 0, θ) = 0 ∧
      ¬ (∀ θ ∈ A.eigenvalueSupport 0, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      1 < (2 : ℕ) ∧ Squarefree (2 : ℕ) ∧ ∀ θ ∈ A.eigenvalueSupport 0,
        c θ ≡ 0 [ZMOD 2] ∧ θ = ((0 : ℝ) + (c θ : ℝ) * Real.sqrt 2) / 2 := by
  let c : ℝ → ℤ := fun θ ↦ if θ = Real.sqrt 2 then 2 else if θ = -Real.sqrt 2 then -2 else 0
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs_pos
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix,
    fun i j ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;>
      [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩],
    ⟨((SimpleGraph.pathGraph 3).adjMatrix ℤ).charpoly, by
      rw [← Matrix.charpoly_map _ (Int.castRingHom ℝ)]; congr 1; ext i j
      simp [SimpleGraph.adjMatrix_apply]⟩,
    satisfiesRatioCondition_eigenvalueSupport_adjMatrix_pathGraph_three_zero,
    by rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero,
        Finset.sum_insert (by simp [hs_ne.symm]), Finset.sum_pair (by linarith)]; ring,
    fun h ↦ by
      obtain ⟨z, hz⟩ := h (Real.sqrt 2)
        (by rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero]; simp)
      exact irrational_sqrt_two ⟨(z : ℚ), by simpa using hz⟩,
    by decide, Nat.squarefree_two, fun θ hθ ↦ ?_⟩
  rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero] at hθ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl | rfl
  · dsimp only [c]; split_ifs with h1 h2
    · exact absurd h1 hs_ne.symm
    · exact absurd h2 (neg_ne_zero.mpr hs_ne).symm
    · simp
  · dsimp only [c]; split_ifs with h1 h2
    · exfalso; linarith
    · exact ⟨by decide, by ring⟩
    · exact absurd rfl h2
  · dsimp only [c]
    split_ifs with h1 <;> [exact ⟨by decide, by ring⟩; exact absurd rfl h1; exact absurd rfl h1]

/-- Explicit `3 × 3` symmetric real matrix with irrational entries, `charpoly = X^3 - X^2 - 2X + 2`,
and vertex-`0` support `{1, Real.sqrt 2}`, proving sharpness of `M ∈ M_V(ℚ)`. -/
noncomputable def sharpnessMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then -Real.sqrt 2 else if i = 2 ∨ j = 2 then 0
    else if i = j then (1 + Real.sqrt 2) / 2 else (1 - Real.sqrt 2) / 2

/-- `sharpnessMatrix3` is real Hermitian (symmetric). -/
theorem sharpnessMatrix3_isHermitian : sharpnessMatrix3.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sharpnessMatrix3]

/-- The characteristic polynomial of `sharpnessMatrix3` is `X ^ 3 - X ^ 2 - 2 * X + 2`. -/
theorem sharpnessMatrix3_charpoly :
    sharpnessMatrix3.charpoly =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    sharpnessMatrix3, Matrix.of_apply, Fin.reduceEq, and_self, ↓reduceIte, or_self, or_false,
    and_false, false_and, map_zero, neg_zero, mul_zero, add_zero, sub_zero, map_neg,
    sub_neg_eq_add]
  set a : ℝ := (1 + Real.sqrt 2) / 2; set b : ℝ := (1 - Real.sqrt 2) / 2; set s : ℝ := Real.sqrt 2
  rw [show (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X + Polynomial.C s) -
      (-Polynomial.C b) * (-Polynomial.C b) * (Polynomial.X + Polynomial.C s) =
      (Polynomial.X ^ 2 - Polynomial.C (a + a) * Polynomial.X + Polynomial.C (a ^ 2 - b ^ 2)) *
        (Polynomial.X + Polynomial.C s) by
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_pow]; ring]
  rw [show a + a = 1 + s by simp [a, s], show a ^ 2 - b ^ 2 = s by simp only [a, b, s]; ring_nf,
    show (Polynomial.X ^ 2 - Polynomial.C (1 + s) * Polynomial.X + Polynomial.C s) *
        (Polynomial.X + Polynomial.C s) =
      Polynomial.X ^ 3 - Polynomial.C (1 + s - s) * Polynomial.X ^ 2 -
        Polynomial.C ((1 + s) * s - s) * Polynomial.X + Polynomial.C (s * s) by
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]; ring]
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show 1 + s - s = 1 by ring, show (1 + s) * s - s = 2 by linarith [hs2], hs2]; simp

/-- `sharpnessMatrix3.charpoly` lifts to `ℤ[X]`. -/
theorem exists_int_charpoly_sharpnessMatrix3 :
    ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = sharpnessMatrix3.charpoly :=
  ⟨Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 2, by
    rw [sharpnessMatrix3_charpoly]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_ofNat]⟩

private lemma sharpnessMatrix3_mulVec_v1 :
    sharpnessMatrix3 *ᵥ (![1, 1, 0] : Fin 3 → ℝ) = (1 : ℝ) • ![1, 1, 0] := by
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [sharpnessMatrix3] <;> ring

private lemma sharpnessMatrix3_mulVec_v2 :
    sharpnessMatrix3 *ᵥ (![1, -1, 0] : Fin 3 → ℝ) = Real.sqrt 2 • ![1, -1, 0] := by
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [sharpnessMatrix3] <;> ring

/-- The vertex-`0` eigenvalue support of `sharpnessMatrix3` is `{1, Real.sqrt 2}`. -/
theorem eigenvalueSupport_sharpnessMatrix3_zero :
    sharpnessMatrix3.eigenvalueSupport 0 = {1, Real.sqrt 2} := by
  have hchar : sharpnessMatrix3.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X ^ 2 - Polynomial.C 2) := by
    rw [sharpnessMatrix3_charpoly]; simp only [map_one]; ring
  refine Finset.Subset.antisymm (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_)
  · have hmem := sharpnessMatrix3.eigenvalueSupport_subset_roots 0 hθ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots sharpnessMatrix3.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | hsq
    · exact Or.inl rfl
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by rw [hsq, Real.sq_sqrt (by norm_num)] : θ ^ 2 = (Real.sqrt 2) ^ 2) with rfl | rfl
      · exact Or.inr rfl
      · exfalso
        have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have he0 : Pi.single (0 : Fin 3) (1 : ℝ) = (1 / 2 : ℝ) • (![1, 1, 0] : Fin 3 → ℝ) +
            (1 / 2 : ℝ) • (![1, -1, 0] : Fin 3 → ℝ) := by funext i; fin_cases i <;> simp; norm_num
        have h0_proj : sharpnessMatrix3.realSpectralProj (-Real.sqrt 2) *ᵥ Pi.single 0 1 = 0 := by
          rw [he0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            realSpectralProj_mulVec_eq_zero_of_ne sharpnessMatrix3_isHermitian
              sharpnessMatrix3_mulVec_v1 (by linarith),
            realSpectralProj_mulVec_eq_zero_of_ne sharpnessMatrix3_isHermitian
              sharpnessMatrix3_mulVec_v2 (by linarith), smul_zero, add_zero]
        exact (sharpnessMatrix3.mem_eigenvalueSupport_iff 0 (-Real.sqrt 2)).mp hθ h0_proj
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;> exact sharpnessMatrix3.mem_eigenvalueSupport_of_mulVec
      (by first | exact sharpnessMatrix3_mulVec_v1 | exact sharpnessMatrix3_mulVec_v2)
      (by norm_num)

/-- `{1, Real.sqrt 2}` satisfies `SatisfiesRatioCondition`. -/
theorem satisfiesRatioCondition_sharpnessMatrix3_zero :
    SatisfiesRatioCondition (sharpnessMatrix3.eigenvalueSupport 0) := by
  rw [eigenvalueSupport_sharpnessMatrix3_zero]; exact satisfiesRatioCondition_pair 1 (Real.sqrt 2)

/-- Sharpness witness for `godsil_quadratic_integer_criterion`: `sharpnessMatrix3` is Hermitian
with `charpoly ∈ ℤ[X]` and `SatisfiesRatioCondition`, yet violates sum integrality and (i)-(ii). -/
theorem sharpnessMatrix3_not_godsil_conclusion :
    (∑ θ ∈ sharpnessMatrix3.eigenvalueSupport 0, θ) ∉ Set.range ((↑) : ℤ → ℝ) ∧
      ¬ (∀ θ ∈ sharpnessMatrix3.eigenvalueSupport 0, θ ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      ¬ (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
          ∃ c : ℝ → ℤ, ∀ θ ∈ sharpnessMatrix3.eigenvalueSupport 0,
            c θ ≡ a [ZMOD 2] ∧ θ = ((a : ℝ) + (c θ : ℝ) * Real.sqrt Δ) / 2) := by
  rw [eigenvalueSupport_sharpnessMatrix3_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_pair (fun h ↦ irrational_sqrt_two ⟨1, by simpa using h.symm⟩)]
    rintro ⟨z, hz⟩; exact irrational_sqrt_two ⟨(z - 1 : ℚ), by push_cast; linarith⟩
  · intro h; obtain ⟨z, hz⟩ := h (Real.sqrt 2) (by simp)
    exact irrational_sqrt_two ⟨(z : ℚ), by simpa using hz⟩
  · rintro ⟨a, Δ, hΔ_gt, hΔ_sf, c, hc⟩
    have h1 := hc 1 (by simp); have h2 := hc (Real.sqrt 2) (by simp)
    have hc1_zero : c 1 = 0 := by
      by_contra hc1_ne
      exact sqrt_nat_not_mem_range_ratCast hΔ_gt hΔ_sf ⟨(2 - (a : ℚ)) / (c 1 : ℚ), by
        push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hc1_ne)]; linarith [h1.2]⟩
    have ha_two : a = 2 := Int.cast_injective (α := ℝ) (by
      have h1eq := h1.2
      rw [hc1_zero, Int.cast_zero, zero_mul, add_zero] at h1eq; push_cast; linarith)
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq, ha_two] using h2.1)
    have hsqrt_rel : Real.sqrt 2 - 1 = (k : ℝ) * Real.sqrt Δ := by
      have hk_real : (c (Real.sqrt 2) : ℝ) = 2 * (k : ℝ) := by simpa using congrArg ((↑) : ℤ → ℝ) hk
      rw [h2.2, ha_two, hk_real]; push_cast; ring
    have hsq_rel : 3 - 2 * Real.sqrt 2 = ((k ^ 2 * (Δ : ℤ) : ℤ) : ℝ) := by
      have hsq := congrArg (· ^ 2) hsqrt_rel
      rw [sub_sq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq
      push_cast; linarith
    push_cast at hsq_rel
    exact irrational_sqrt_two ⟨((3 - k ^ 2 * (Δ : ℤ) : ℤ) : ℚ) / 2, by push_cast; linarith⟩

end ConcreteWitnesses

end Matrix
