module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Basis
public import PaperLib.Algebra.Lie.KupershmidtOperator.TensorCYBE
public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct

/-!
# Bai's Semidirect Classical $r$-Matrix Equivalence for Kupershmidt $\mathcal{O}$-Operators

This module establishes Bai's unified equivalence between Kupershmidt $\mathcal{O}$-operators
$T : V \to L$ and skew-symmetric solutions $r_T = \tilde{T} - \tilde{T}^{21}$ of the classical
Yang–Baxter equation in the contragredient semidirect product $L \ltimes V^*$:

1. **Dual-basis identification $\mathrm{Hom}_R(V, L) \simeq_R L \otimes_R V^*$**:
   - `PaperLib.LieModule.homEquivLieTensorDual`: canonical $R$-linear equivalence for finitely
     generated projective $V$, with explicit dual-basis expansion
     `homEquivLieTensorDual_eq_sum_basis`.
2. **Antisymmetrized operator $r$-matrix $r_T = \tilde{T} - \tilde{T}^{21}$ and $3$-slot CYBE**:
   - `PaperLib.LieModule.oOperatorTensor` and `PaperLib.LieModule.oOperatorRMatrix`: embedding
     $\tilde{T}$ and its skew-symmetrization $r_T$ in $(L \ltimes V^*) \otimes_R (L \ltimes V^*)$.
   - `PaperLib.LieModule.cybeTensor_oOperatorRMatrix_eq_sum_basis`: cyclic $3$-slot basis
     expansion of $C(r_T)$ in terms of `PaperLib.LieModule.oOperatorCurvature T`.
3. **Bai's CYBE theorem and mixed skew-symmetric tensor classification**:
   - `PaperLib.LieModule.satisfiesCYBE_oOperatorRMatrix_iff` and
     `PaperLib.LieModule.satisfiesCYBE_oOperatorRMatrix_iff_field`: $r_T$ satisfies CYBE in
     $L \ltimes V^*$ if and only if $T$ is a Kupershmidt $\mathcal{O}$-operator.
   - `PaperLib.LieModule.oOperatorRMatrix_injective` and
     `PaperLib.LieModule.mem_mixedTensorSubmodule_and_isSkewSymmRMatrix_iff`: bijection between
     $\mathrm{Hom}_R(V, L)$ and skew-symmetric elements of
     $(L \otimes_R V^*) \oplus (V^* \otimes_R L)$.

## Main definitions

- `PaperLib.LieModule.homEquivLieTensorDual`
- `PaperLib.LieModule.oOperatorTensor`, `PaperLib.LieModule.oOperatorRMatrix`
- `PaperLib.LieModule.mixedTensorSubmodule`

## Main results

- `PaperLib.LieModule.homEquivLieTensorDual_eq_sum_basis`
- `PaperLib.LieModule.isSkewSymmRMatrix_oOperatorRMatrix`,
  `PaperLib.LieModule.oOperatorRMatrix_eq_sum_basis`,
  `PaperLib.LieModule.oOperatorRMatrix_injective`
- `PaperLib.LieModule.cybeTensor_oOperatorRMatrix_eq_sum_basis`,
  `PaperLib.LieModule.tripleDualEval_cybeTensor_oOperatorRMatrix`,
  `PaperLib.LieModule.satisfiesCYBE_oOperatorRMatrix_iff`,
  `PaperLib.LieModule.satisfiesCYBE_oOperatorRMatrix_iff_field`
- `PaperLib.LieModule.mem_mixedTensorSubmodule_and_isSkewSymmRMatrix_iff`
- `PaperLib.LieModule.exists_nontrivial_oOperatorRMatrix_affineLine`

## References

- C. Bai, *A unified algebraic approach to the classical Yang–Baxter equation*, J. Phys. A 40
  (2007), no. 36, 11073–11082. `doi:10.1088/1751-8113/40/36/007`
- B. A. Kupershmidt, *What a classical $r$-matrix really is*, J. Nonlinear Math. Phys. 6 (1999),
  no. 4, 448–488. `doi:10.2991/jnmp.1999.6.4.5`
- M. A. Semenov-Tian-Shansky, *What is a classical $r$-matrix?*, Funct. Anal. Appl. 17 (1983),
  no. 4, 259–272. `doi:10.1007/bf01076717`
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace LieModule

/-! ### 1. Dual-Basis Identification $\mathrm{Hom}_R(V, L) \simeq_R L \otimes_R V^*$ -/

section HomTensorEquiv

/-- Canonical $R$-linear equivalence $\mathrm{Hom}_R(V, L) \simeq_R L \otimes_R V^*$ for a finite
projective $R$-module $V$. -/
noncomputable def homEquivLieTensorDual (R L V : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V] :
    (V →ₗ[R] L) ≃ₗ[R] (L ⊗[R] Module.Dual R V) :=
  (dualTensorHomEquiv R V L).symm.trans (TensorProduct.comm R (Module.Dual R V) L)

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `PaperLib.LieModule.homEquivLieTensorDual`. -/
theorem homEquivLieTensorDual_def [Module.Finite R V] [Module.Projective R V] :
    homEquivLieTensorDual R L V =
      (dualTensorHomEquiv R V L).symm.trans (TensorProduct.comm R (Module.Dual R V) L) := by rfl

/-- Evaluation of `(homEquivLieTensorDual R L V).symm` on a pure tensor $x \otimes \alpha$. -/
@[simp, grind =]
theorem homEquivLieTensorDual_symm_tmul [Module.Finite R V] [Module.Projective R V]
    (x : L) (α : Module.Dual R V) (v : V) :
    (homEquivLieTensorDual R L V).symm (x ⊗ₜ[R] α) v = α v • x := by rfl

/-- Explicit dual-basis expansion $T = \sum_i T(v_i) \otimes v_i^*$ of a linear map $T : V \to L$
in $L \otimes_R V^*$. -/
theorem homEquivLieTensorDual_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    homEquivLieTensorDual R L V T = ∑ i : ι, T (b i) ⊗ₜ[R] b.coord i := by
  classical
  apply (homEquivLieTensorDual R L V).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  refine b.ext fun j ↦ ?_
  simp only [map_sum, LinearMap.sum_apply, homEquivLieTensorDual_symm_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end HomTensorEquiv

/-! ### 2. Semidirect $r$-Matrix $r_T = T - T^{21}$ and Main CYBE Equivalence -/

section SemidirectRMatrix

open PaperLib.LieAlgebra PaperLib.LieAlgebra.LieModuleSemidirect

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Embedding of $T \in \mathrm{Hom}_R(V, L) \simeq L \otimes_R V^*$ into
$(L \ltimes_{\rho^*} V^*) \otimes_R (L \ltimes_{\rho^*} V^*)$. -/
noncomputable def oOperatorTensor [Module.Finite R V] [Module.Projective R V]
    (T : V →ₗ[R] L) :
    LieModuleSemidirect L (Module.Dual R V) ⊗[R] LieModuleSemidirect L (Module.Dual R V) :=
  TensorProduct.map
    (inlLieHom R L (Module.Dual R V)).toLinearMap
    (inrLinearMap R L (Module.Dual R V))
    (homEquivLieTensorDual R L V T)

/-- Definitional unfolding of `PaperLib.LieModule.oOperatorTensor`. -/
theorem oOperatorTensor_def [Module.Finite R V] [Module.Projective R V] (T : V →ₗ[R] L) :
    oOperatorTensor T =
      TensorProduct.map
        (inlLieHom R L (Module.Dual R V)).toLinearMap
        (inrLinearMap R L (Module.Dual R V))
        (homEquivLieTensorDual R L V T) := by rfl

/-- Antisymmetrized semidirect $2$-tensor
$r_T = T - T^{21} \in (L \ltimes_{\rho^*} V^*) \otimes_R (L \ltimes_{\rho^*} V^*)$ associated to
$T : V \to L$. -/
noncomputable def oOperatorRMatrix [Module.Finite R V] [Module.Projective R V]
    (T : V →ₗ[R] L) :
    LieModuleSemidirect L (Module.Dual R V) ⊗[R] LieModuleSemidirect L (Module.Dual R V) :=
  oOperatorTensor T -
    rTensorSwap R (LieModuleSemidirect L (Module.Dual R V)) (oOperatorTensor T)

/-- Definitional unfolding of `PaperLib.LieModule.oOperatorRMatrix`. -/
theorem oOperatorRMatrix_def [Module.Finite R V] [Module.Projective R V] (T : V →ₗ[R] L) :
    oOperatorRMatrix T =
      oOperatorTensor T -
        rTensorSwap R (LieModuleSemidirect L (Module.Dual R V)) (oOperatorTensor T) := by rfl

/-- `PaperLib.LieModule.oOperatorRMatrix T` is always skew-symmetric ($r_T^{21} = -r_T$). -/
theorem isSkewSymmRMatrix_oOperatorRMatrix [Module.Finite R V] [Module.Projective R V]
    (T : V →ₗ[R] L) :
    IsSkewSymmRMatrix (oOperatorRMatrix T) := by
  exact isSkewSymmRMatrix_sub_rTensorSwap (oOperatorTensor T)

/-- Basis expansion $r_T = \sum_i (T(v_i) \otimes v_i^* - v_i^* \otimes T(v_i))$ in
$(L \ltimes_{\rho^*} V^*) \otimes_R (L \ltimes_{\rho^*} V^*)$. -/
theorem oOperatorRMatrix_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    oOperatorRMatrix T =
      ∑ i : ι,
        (inlLieHom R L (Module.Dual R V) (T (b i)) ⊗ₜ[R]
            inrLinearMap R L (Module.Dual R V) (b.coord i) -
          inrLinearMap R L (Module.Dual R V) (b.coord i) ⊗ₜ[R]
            inlLieHom R L (Module.Dual R V) (T (b i))) := by
  rw [oOperatorRMatrix_def, oOperatorTensor_def, homEquivLieTensorDual_eq_sum_basis b T,
    map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma dual_basis_expansion {ι : Type*} [Fintype ι] (b : Module.Basis ι R V)
    (α : Module.Dual R V) :
    α = ∑ k : ι, α (b k) • b.coord k := by
  ext v
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul, mul_comm]

private lemma sum_coadjoint_coord_smul {ι : Type*} [Fintype ι] {M : Type*}
    [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) (x : L)
    (F : L →ₗ[R] Module.Dual R V →ₗ[R] M) :
    ∑ j : ι, F (T (b j)) ⁅x, b.coord j⁆ =
      -∑ k : ι, F (T ⁅x, b k⁆) (b.coord k) := by
  have hexp : ∀ j : ι,
      F (T (b j)) ⁅x, b.coord j⁆ =
        -∑ k : ι, (b.repr ⁅x, b k⁆ j) • F (T (b j)) (b.coord k) := by
    intro j
    conv_lhs => rw [dual_basis_expansion b ⁅x, b.coord j⁆]
    rw [map_sum]
    simp_rw [map_smul]
    simp only [Module.Dual.lie_apply, Module.Basis.coord_apply, neg_smul, Finset.sum_neg_distrib]
  simp_rw [hexp, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∑ j : ι, (b.repr ⁅x, b k⁆ j) • F (T (b j)) (b.coord k) =
      F (T (∑ j : ι, (b.repr ⁅x, b k⁆ j) • b j)) (b.coord k) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hsum, b.sum_repr]

private lemma bilin_sum_diag {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (B : M →ₗ[R] M →ₗ[R] N) (g : ι → M) :
    B (∑ i : ι, g i) (∑ j : ι, g j) = ∑ i : ι, ∑ j : ι, B (g i) (g j) := by
  simp_rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

private lemma cybeBracket1213_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    cybeBracket1213 (oOperatorRMatrix T) (oOperatorRMatrix T) =
      ∑ p : ι, ∑ q : ι,
        (inlLieHom R L (Module.Dual R V) ⁅T (b p), T (b q)⁆ ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) -
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inlLieHom R L (Module.Dual R V) (T ⁅T (b q), b p⁆) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) +
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord q) ⊗ₜ[R]
              inlLieHom R L (Module.Dual R V) (T ⁅T (b q), b p⁆))) := by
  let inl := (inlLieHom R L (Module.Dual R V)).toLinearMap
  let inr := inrLinearMap R L (Module.Dual R V)
  let G := LieModuleSemidirect L (Module.Dual R V)
  let F₁ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inr β ⊗ₜ[R] (inr α ⊗ₜ[R] inl y))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
  let F₂ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inr β ⊗ₜ[R] (inl y ⊗ₜ[R] inr α))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
  rw [oOperatorRMatrix_eq_sum_basis b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply, cybeBracket1213_tmul, lie_inl_inl, lie_inl_inr,
    lie_inr_inl, lie_inr_inr, TensorProduct.zero_tmul, TensorProduct.neg_tmul, sub_zero,
    sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ i : ι, ∑ j : ι, F₁ (b.coord i) (T (b j)) ⁅T (b i), b.coord j⁆ =
      -∑ p : ι, ∑ q : ι, F₁ (b.coord q) (T ⁅T (b q), b p⁆) (b.coord p) := by
    simp_rw [sum_coadjoint_coord_smul b T _ (F₁ _), Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have hb : ∑ i : ι, ∑ j : ι, F₂ (b.coord j) (T (b i)) ⁅T (b j), b.coord i⁆ =
      -∑ p : ι, ∑ q : ι, F₂ (b.coord q) (T ⁅T (b q), b p⁆) (b.coord p) := by
    rw [Finset.sum_comm]
    simp_rw [sum_coadjoint_coord_smul b T _ (F₂ _), Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  dsimp only [F₁, F₂, LinearMap.mk₂_apply, inl, inr, LieHom.coe_toLinearMap] at ha hb
  rw [ha, hb]
  abel

private lemma cybeBracket1223_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    cybeBracket1223 (oOperatorRMatrix T) (oOperatorRMatrix T) =
      ∑ p : ι, ∑ q : ι,
        (inlLieHom R L (Module.Dual R V) (T ⁅T (b q), b p⁆) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) -
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inlLieHom R L (Module.Dual R V) ⁅T (b p), T (b q)⁆ ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) -
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord q) ⊗ₜ[R]
              inlLieHom R L (Module.Dual R V) (T ⁅T (b p), b q⁆))) := by
  let inl := (inlLieHom R L (Module.Dual R V)).toLinearMap
  let inr := inrLinearMap R L (Module.Dual R V)
  let G := LieModuleSemidirect L (Module.Dual R V)
  let F₃ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inl y ⊗ₜ[R] (inr β ⊗ₜ[R] inr α))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
  let F₄ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inr α ⊗ₜ[R] (inr β ⊗ₜ[R] inl y))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
  rw [oOperatorRMatrix_eq_sum_basis b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply, cybeBracket1223_tmul, lie_inl_inl, lie_inl_inr,
    lie_inr_inl, lie_inr_inr, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_zero, sub_sub_eq_add_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hc : ∑ i : ι, ∑ j : ι, F₃ (b.coord j) (T (b i)) ⁅T (b j), b.coord i⁆ =
      -∑ p : ι, ∑ q : ι, F₃ (b.coord q) (T ⁅T (b q), b p⁆) (b.coord p) := by
    rw [Finset.sum_comm]
    simp_rw [sum_coadjoint_coord_smul b T _ (F₃ _), Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have hd : ∑ i : ι, ∑ j : ι, F₄ (b.coord i) (T (b j)) ⁅T (b i), b.coord j⁆ =
      -∑ p : ι, ∑ q : ι, F₄ (b.coord p) (T ⁅T (b p), b q⁆) (b.coord q) := by
    simp_rw [sum_coadjoint_coord_smul b T _ (F₄ _), Finset.sum_neg_distrib]
  dsimp only [F₃, F₄, LinearMap.mk₂_apply, inl, inr, LieHom.coe_toLinearMap] at hc hd
  rw [hc, hd]
  abel

private lemma cybeBracket1323_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    cybeBracket1323 (oOperatorRMatrix T) (oOperatorRMatrix T) =
      ∑ p : ι, ∑ q : ι,
        (-(inlLieHom R L (Module.Dual R V) (T ⁅T (b p), b q⁆) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q))) +
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inlLieHom R L (Module.Dual R V) (T ⁅T (b p), b q⁆) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) +
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord q) ⊗ₜ[R]
              inlLieHom R L (Module.Dual R V) ⁅T (b p), T (b q)⁆)) := by
  let inl := (inlLieHom R L (Module.Dual R V)).toLinearMap
  let inr := inrLinearMap R L (Module.Dual R V)
  let G := LieModuleSemidirect L (Module.Dual R V)
  let F₅ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inl y ⊗ₜ[R] (inr α ⊗ₜ[R] inr β))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
  let F₆ (α : Module.Dual R V) : L →ₗ[R] Module.Dual R V →ₗ[R] (G ⊗[R] (G ⊗[R] G)) :=
    LinearMap.mk₂ R (fun y β ↦ inr α ⊗ₜ[R] (inl y ⊗ₜ[R] inr β))
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
  rw [oOperatorRMatrix_eq_sum_basis b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply, cybeBracket1323_tmul, lie_inl_inl, lie_inl_inr,
    lie_inr_inl, lie_inr_inr, TensorProduct.tmul_zero, TensorProduct.tmul_neg, zero_sub,
    sub_sub_eq_add_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have he : ∑ i : ι, ∑ j : ι, F₅ (b.coord j) (T (b i)) ⁅T (b j), b.coord i⁆ =
      -∑ p : ι, ∑ q : ι, F₅ (b.coord p) (T ⁅T (b p), b q⁆) (b.coord q) := by
    rw [Finset.sum_comm]
    simp_rw [sum_coadjoint_coord_smul b T _ (F₅ _), Finset.sum_neg_distrib]
  have hf : ∑ i : ι, ∑ j : ι, F₆ (b.coord i) (T (b j)) ⁅T (b i), b.coord j⁆ =
      -∑ p : ι, ∑ q : ι, F₆ (b.coord p) (T ⁅T (b p), b q⁆) (b.coord q) := by
    simp_rw [sum_coadjoint_coord_smul b T _ (F₆ _), Finset.sum_neg_distrib]
  dsimp only [F₅, F₆, LinearMap.mk₂_apply, inl, inr, LieHom.coe_toLinearMap] at he hf
  rw [he, hf]
  abel

/-- **Explicit $3$-slot basis expansion of $\mathrm{CYBE}(r_T)$**: for any finite basis `b` of $V$,
$\mathrm{CYBE}(r_T)$ decomposes along $(L \otimes V^* \otimes V^*) \oplus
(V^* \otimes L \otimes V^*) \oplus (V^* \otimes V^* \otimes L)$ with coefficients given by
`LieModule.oOperatorCurvature T`. -/
theorem cybeTensor_oOperatorRMatrix_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) :
    cybeTensor (oOperatorRMatrix T) =
      ∑ p : ι, ∑ q : ι,
        (inlLieHom R L (Module.Dual R V) (oOperatorCurvature T (b p) (b q)) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) -
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inlLieHom R L (Module.Dual R V) (oOperatorCurvature T (b p) (b q)) ⊗ₜ[R]
              inrLinearMap R L (Module.Dual R V) (b.coord q)) +
          inrLinearMap R L (Module.Dual R V) (b.coord p) ⊗ₜ[R]
            (inrLinearMap R L (Module.Dual R V) (b.coord q) ⊗ₜ[R]
              inlLieHom R L (Module.Dual R V) (oOperatorCurvature T (b p) (b q)))) := by
  rw [cybeTensor_def, cybeBracket1213_oOperatorRMatrix b T, cybeBracket1223_oOperatorRMatrix b T,
    cybeBracket1323_oOperatorRMatrix b T, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcurv : inlLieHom R L (Module.Dual R V) (oOperatorCurvature T (b p) (b q)) =
      inlLieHom R L (Module.Dual R V) ⁅T (b p), T (b q)⁆ -
        inlLieHom R L (Module.Dual R V) (T ⁅T (b p), b q⁆) +
        inlLieHom R L (Module.Dual R V) (T ⁅T (b q), b p⁆) := by
    simp only [oOperatorCurvature_apply, map_sub]
    abel
  rw [hcurv]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

private lemma tripleDualEval_cybeTensor_oOperatorRMatrix_of_basis {ι : Type*} [Finite ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (T : V →ₗ[R] L) (φ : Module.Dual R L) (u v : V) :
    let ψ₁ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      φ.comp (fstLieHom R L (Module.Dual R V)).toLinearMap
    let ψ₂ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ u).comp (sndLinearMap R L (Module.Dual R V))
    let ψ₃ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ v).comp (sndLinearMap R L (Module.Dual R V))
    tripleDualEval ψ₁ ψ₂ ψ₃ (cybeTensor (oOperatorRMatrix T)) =
      φ (oOperatorCurvature T u v) := by
  cases nonempty_fintype ι
  dsimp only
  rw [cybeTensor_oOperatorRMatrix_eq_sum_basis b T]
  simp only [map_sum, map_add, map_sub, tripleDualEval_tmul, LinearMap.comp_apply,
    LieHom.coe_toLinearMap, fstLieHom_apply, sndLinearMap_apply, liePart_inlLieHom,
    liePart_inrLinearMap, modPart_inrLinearMap, LinearMap.applyₗ_apply_apply, map_zero, zero_mul,
    sub_zero, add_zero, Module.Basis.coord_apply]
  have hsum :
      ∑ p : ι, ∑ q : ι, φ (oOperatorCurvature T (b p) (b q)) * (b.repr u p * b.repr v q) =
        φ (oOperatorCurvature T (∑ p : ι, b.repr u p • b p) (∑ q : ι, b.repr v q • b q)) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (f := fun q p ↦ b.repr v q * (b.repr u p * _))]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hsum, b.sum_repr u, b.sum_repr v]

/-- Pairing `cybeTensor (oOperatorRMatrix T)` against $(\varphi \circ \mathrm{fst},
\mathrm{eval}_u \circ \mathrm{snd}, \mathrm{eval}_v \circ \mathrm{snd})$ extracts
$\varphi(\mathrm{oOperatorCurvature}\ T\ u\ v)$. -/
theorem tripleDualEval_cybeTensor_oOperatorRMatrix [Module.Finite R V] [Module.Free R V]
    (T : V →ₗ[R] L) (φ : Module.Dual R L) (u v : V) :
    let ψ₁ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      φ.comp (fstLieHom R L (Module.Dual R V)).toLinearMap
    let ψ₂ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ u).comp (sndLinearMap R L (Module.Dual R V))
    let ψ₃ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ v).comp (sndLinearMap R L (Module.Dual R V))
    tripleDualEval ψ₁ ψ₂ ψ₃ (cybeTensor (oOperatorRMatrix T)) =
      φ (oOperatorCurvature T u v) :=
  tripleDualEval_cybeTensor_oOperatorRMatrix_of_basis (Module.Free.chooseBasis R V) T φ u v

/-- **Unified $\mathcal{O}$-Operator / Classical $r$-Matrix Theorem**: when $V$ is a finite free
$R$-module, $r_T = T - T^{21}$ satisfies the classical Yang–Baxter equation in
$L \ltimes_{\rho^*} V^*$ if and only if $T : V \to L$ is a Kupershmidt $\mathcal{O}$-operator
associated to $(V, \rho)$. -/
theorem satisfiesCYBE_oOperatorRMatrix_iff [Module.Finite R V] [Module.Free R V]
    (T : V →ₗ[R] L) :
    SatisfiesCYBE (oOperatorRMatrix T) ↔ IsKupershmidtOOperator T := by
  let b := Module.Free.chooseBasis R V
  let _ : Fintype (Module.Free.ChooseBasisIndex R V) := Module.Free.ChooseBasisIndex.fintype R V
  rw [satisfiesCYBE_iff, isKupershmidtOOperator_iff_oOperatorCurvature_eq_zero]
  refine ⟨fun hcybe ↦ ?_, fun hcurv ↦ ?_⟩
  · ext u v
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    let ψ₂ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ u).comp (sndLinearMap R L (Module.Dual R V))
    let ψ₃ : Module.Dual R (LieModuleSemidirect L (Module.Dual R V)) :=
      (LinearMap.applyₗ v).comp (sndLinearMap R L (Module.Dual R V))
    let proj : (LieModuleSemidirect L (Module.Dual R V) ⊗[R]
        (LieModuleSemidirect L (Module.Dual R V) ⊗[R]
          LieModuleSemidirect L (Module.Dual R V))) →ₗ[R] L :=
      (TensorProduct.lid R L).toLinearMap.comp
        (TensorProduct.comm R L R).toLinearMap |>.comp
        (TensorProduct.map (fstLieHom R L (Module.Dual R V)).toLinearMap (pairDualEval ψ₂ ψ₃))
    have hproj0 : proj (cybeTensor (oOperatorRMatrix T)) = 0 := by rw [hcybe, map_zero]
    rw [cybeTensor_oOperatorRMatrix_eq_sum_basis b T] at hproj0
    simp only [proj, ψ₂, ψ₃, map_sum, map_add, map_sub, LinearMap.comp_apply,
      TensorProduct.map_tmul, LieHom.coe_toLinearMap, fstLieHom_apply, liePart_inlLieHom,
      liePart_inrLinearMap, pairDualEval_tmul, sndLinearMap_apply, modPart_inrLinearMap,
      LinearMap.applyₗ_apply_apply, Module.Basis.coord_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, TensorProduct.lid_tmul, smul_zero, sub_zero, add_zero] at hproj0
    have hsum :
        ∑ p, ∑ q, (b.repr u p * b.repr v q) • oOperatorCurvature T (b p) (b q) =
          oOperatorCurvature T (∑ p, b.repr u p • b p) (∑ q, b.repr v q • b q) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
      rw [Finset.sum_comm (f := fun q p ↦ b.repr v q • (b.repr u p • _))]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_comm, mul_smul]
    rw [hsum, b.sum_repr u, b.sum_repr v] at hproj0
    exact hproj0
  · rw [cybeTensor_oOperatorRMatrix_eq_sum_basis b T, hcurv]
    simp

end SemidirectRMatrix

section MixedSubmoduleInit

open PaperLib.LieAlgebra PaperLib.LieAlgebra.LieModuleSemidirect

/-- **Field specialization of the Unified $\mathcal{O}$-Operator / Classical $r$-Matrix Theorem**:
over any field $K$ and finite-dimensional representation $(V, \rho)$ of a Lie algebra $L$,
$r_T = T - T^{21}$ is a skew-symmetric solution of CYBE in $L \ltimes_{\rho^*} V^*$ if and only if
$T : V \to L$ satisfies $[T(u), T(v)] = T(\rho(T(u))v - \rho(T(v))u)$. -/
theorem satisfiesCYBE_oOperatorRMatrix_iff_field {K L V : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (T : V →ₗ[K] L) :
    SatisfiesCYBE (oOperatorRMatrix T) ↔ IsKupershmidtOOperator T :=
  satisfiesCYBE_oOperatorRMatrix_iff T

/-- Mixed off-diagonal tensor submodule
$(L \otimes_R V^*) \oplus (V^* \otimes_R L) \subseteq
(L \ltimes_{\rho^*} V^*) \otimes_R (L \ltimes_{\rho^*} V^*)$. -/
def mixedTensorSubmodule (R L V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V] :
    Submodule R (LieModuleSemidirect L (Module.Dual R V) ⊗[R]
      LieModuleSemidirect L (Module.Dual R V)) :=
  LinearMap.range (TensorProduct.map (inlLieHom R L (Module.Dual R V)).toLinearMap
      (inrLinearMap R L (Module.Dual R V))) ⊔
    LinearMap.range (TensorProduct.map (inrLinearMap R L (Module.Dual R V))
      (inlLieHom R L (Module.Dual R V)).toLinearMap)

/-- Definitional unfolding of `PaperLib.LieModule.mixedTensorSubmodule`. -/
theorem mixedTensorSubmodule_def (R L V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V] :
    mixedTensorSubmodule R L V =
      LinearMap.range (TensorProduct.map (inlLieHom R L (Module.Dual R V)).toLinearMap
          (inrLinearMap R L (Module.Dual R V))) ⊔
        LinearMap.range (TensorProduct.map (inrLinearMap R L (Module.Dual R V))
          (inlLieHom R L (Module.Dual R V)).toLinearMap) := by rfl

end MixedSubmoduleInit

section SemidirectRMatrix

open PaperLib.LieAlgebra PaperLib.LieAlgebra.LieModuleSemidirect

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Membership characterization for `PaperLib.LieModule.mixedTensorSubmodule` via
$(L \otimes_R V^*)$- and $(V^* \otimes_R L)$-components. -/
@[grind =]
theorem mem_mixedTensorSubmodule_iff
    {r : LieModuleSemidirect L (Module.Dual R V) ⊗[R] LieModuleSemidirect L (Module.Dual R V)} :
    r ∈ mixedTensorSubmodule R L V ↔
      ∃ (t : L ⊗[R] Module.Dual R V) (s : Module.Dual R V ⊗[R] L),
        TensorProduct.map (inlLieHom R L (Module.Dual R V)).toLinearMap
            (inrLinearMap R L (Module.Dual R V)) t +
          TensorProduct.map (inrLinearMap R L (Module.Dual R V))
            (inlLieHom R L (Module.Dual R V)).toLinearMap s = r := by
  rw [mixedTensorSubmodule_def, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
    exact ⟨t, s, rfl⟩
  · rintro ⟨t, s, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨s, rfl⟩, rfl⟩

/-- `oOperatorRMatrix` is injective: $T_1 - T_1^{21} = T_2 - T_2^{21}$ implies $T_1 = T_2$. -/
theorem oOperatorRMatrix_injective [Module.Finite R V] [Module.Projective R V] :
    Function.Injective (oOperatorRMatrix : (V →ₗ[R] L) → _) := by
  let proj : (LieModuleSemidirect L (Module.Dual R V) ⊗[R]
        LieModuleSemidirect L (Module.Dual R V)) →ₗ[R] (L ⊗[R] Module.Dual R V) :=
    TensorProduct.map (fstLieHom R L (Module.Dual R V)).toLinearMap
      (sndLinearMap R L (Module.Dual R V))
  have hleft : ∀ T : V →ₗ[R] L, proj (oOperatorRMatrix T) = homEquivLieTensorDual R L V T := by
    intro T
    rw [oOperatorRMatrix_def, map_sub, oOperatorTensor_def]
    have h1 : proj (TensorProduct.map (inlLieHom R L (Module.Dual R V)).toLinearMap
        (inrLinearMap R L (Module.Dual R V)) (homEquivLieTensorDual R L V T)) =
        homEquivLieTensorDual R L V T := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, fstLieHom_comp_inlLieHom,
        sndLinearMap_comp_inrLinearMap, TensorProduct.map_id, LinearMap.id_apply]
    have h2 : ∀ t : L ⊗[R] Module.Dual R V,
        proj (rTensorSwap R _ (TensorProduct.map (inlLieHom R L (Module.Dual R V)).toLinearMap
          (inrLinearMap R L (Module.Dual R V)) t)) = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x α => simp [proj]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    rw [h1, h2, sub_zero]
  intro T₁ T₂ hEq
  exact (homEquivLieTensorDual R L V).injective
    ((hleft T₁).symm.trans ((congrArg proj hEq).trans (hleft T₂)))

/-- **Classification of Skew-Symmetric Mixed Tensors**: a $2$-tensor $r$ in
$(L \ltimes_{\rho^*} V^*) \otimes_R (L \ltimes_{\rho^*} V^*)$ lies in the mixed subspace
$(L \otimes_R V^*) \oplus (V^* \otimes_R L)$ and is skew-symmetric if and only if
$r = \mathrm{oOperatorRMatrix}\ T$ for some $T \in \mathrm{Hom}_R(V, L)$. -/
theorem mem_mixedTensorSubmodule_and_isSkewSymmRMatrix_iff
    [Module.Finite R V] [Module.Projective R V]
    (r : LieModuleSemidirect L (Module.Dual R V) ⊗[R] LieModuleSemidirect L (Module.Dual R V)) :
    (r ∈ mixedTensorSubmodule R L V ∧ IsSkewSymmRMatrix r) ↔
      ∃ T : V →ₗ[R] L, r = oOperatorRMatrix T := by
  let inl := (inlLieHom R L (Module.Dual R V)).toLinearMap
  let inr := inrLinearMap R L (Module.Dual R V)
  let fst := (fstLieHom R L (Module.Dual R V)).toLinearMap
  let snd := sndLinearMap R L (Module.Dual R V)
  have hcomm_swap : ∀ z : L ⊗[R] Module.Dual R V,
      TensorProduct.map inr inl ((TensorProduct.comm R L (Module.Dual R V)).toLinearMap z) =
        rTensorSwap R _ (TensorProduct.map inl inr z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x α => simp
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨hmem, hskew⟩
    rcases mem_mixedTensorSubmodule_iff.mp hmem with ⟨t, s, rfl⟩
    let proj₂₁ : (LieModuleSemidirect L (Module.Dual R V) ⊗[R]
          LieModuleSemidirect L (Module.Dual R V)) →ₗ[R] (Module.Dual R V ⊗[R] L) :=
      TensorProduct.map snd fst
    have hs_map : TensorProduct.map inr inl s =
        -TensorProduct.map inr inl ((TensorProduct.comm R L (Module.Dual R V)).toLinearMap t) := by
      have hswap_t : ∀ z : L ⊗[R] Module.Dual R V,
          proj₂₁ (rTensorSwap R _ (TensorProduct.map inl inr z)) =
            (TensorProduct.comm R L (Module.Dual R V)).toLinearMap z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x α => simp [proj₂₁, inl, inr, fst, snd]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
      have hswap_s : ∀ z : Module.Dual R V ⊗[R] L,
          proj₂₁ (rTensorSwap R _ (TensorProduct.map inr inl z)) = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul α x => simp [proj₂₁, inl, inr, fst, snd]
        | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
      have hproj_t : ∀ z : L ⊗[R] Module.Dual R V, proj₂₁ (TensorProduct.map inl inr z) = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x α => simp [proj₂₁, inl, inr, fst, snd]
        | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
      have hproj_s : proj₂₁ (TensorProduct.map inr inl s) = s := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, sndLinearMap_comp_inrLinearMap,
          fstLieHom_comp_inlLieHom, TensorProduct.map_id, LinearMap.id_apply]
      have hEq := congrArg proj₂₁ (isSkewSymmRMatrix_iff.mp hskew)
      rw [map_add, map_add, hswap_t, hswap_s, add_zero, map_neg, map_add, hproj_t, hproj_s,
        zero_add] at hEq
      have hsum : s + (TensorProduct.comm R L (Module.Dual R V)).toLinearMap t = 0 := by
        rw [hEq, add_neg_cancel]
      have hmap0 : TensorProduct.map inr inl s +
          TensorProduct.map inr inl ((TensorProduct.comm R L (Module.Dual R V)).toLinearMap t) =
          0 := by
        rw [← map_add, hsum, map_zero]
      exact eq_neg_of_add_eq_zero_left hmap0
    refine ⟨(homEquivLieTensorDual R L V).symm t, ?_⟩
    rw [hs_map, oOperatorRMatrix_def, oOperatorTensor_def, LinearEquiv.apply_symm_apply,
      hcomm_swap t, sub_eq_add_neg]
  · rintro ⟨T, rfl⟩
    refine ⟨?_, isSkewSymmRMatrix_oOperatorRMatrix T⟩
    rw [oOperatorRMatrix_def, sub_eq_add_neg]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨homEquivLieTensorDual R L V T, rfl⟩)
      (Submodule.neg_mem _ (Submodule.mem_sup_right ?_))
    exact ⟨(TensorProduct.comm R L (Module.Dual R V)).toLinearMap
      (homEquivLieTensorDual R L V T), by rw [oOperatorTensor_def]; exact hcomm_swap _⟩

end SemidirectRMatrix

/-! ### 3. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

open TauCeti.LieAlgebra PaperLib.LieAlgebra

/-- On the $2$-dimensional non-abelian affine-line Lie algebra `AffineLine K` over any field $K$,
the nonzero map $T^+(a, b) = (0, a)$ is a Kupershmidt $\mathcal{O}$-operator whose semidirect
$r$-matrix $r_{T^+} \neq 0$ satisfies CYBE, whereas $T^-(a, b) = (b, a)$ fails the
$\mathcal{O}$-operator identity and $r_{T^-}$ fails CYBE. -/
theorem exists_nontrivial_oOperatorRMatrix_affineLine (K : Type*) [Field K] :
    ∃ TPos TNeg : AffineLine K →ₗ[K] AffineLine K,
      TPos ≠ 0 ∧ IsKupershmidtOOperator TPos ∧
      oOperatorRMatrix TPos ≠ 0 ∧ SatisfiesCYBE (oOperatorRMatrix TPos) ∧
      ¬ IsKupershmidtOOperator TNeg ∧ ¬ SatisfiesCYBE (oOperatorRMatrix TNeg) := by
  let TPos : AffineLine K →ₗ[K] AffineLine K :=
    (LinearMap.inr K K K).comp (LinearMap.fst K K K)
  let TNeg : AffineLine K →ₗ[K] AffineLine K :=
    (LinearMap.snd K K K).prod (LinearMap.fst K K K)
  have hTPos_ne : TPos ≠ 0 := by
    intro h0
    have h := congrArg (fun f : AffineLine K →ₗ[K] AffineLine K ↦ (f (1, 0)).2) h0
    simp [TPos] at h
  have hTPos_op : IsKupershmidtOOperator TPos := by
    rw [isKupershmidtOOperator_iff]
    intro u v; ext <;> simp [TPos]
  have hTNeg_not : ¬ IsKupershmidtOOperator TNeg := by
    intro h
    have hTe₁ : TNeg (AffineLine.dilation K) = AffineLine.translation K := by
      ext <;> simp [TNeg]
    have hTe₂ : TNeg (AffineLine.translation K) = AffineLine.dilation K := by
      ext <;> simp [TNeg]
    have heq := isKupershmidtOOperator_iff.mp h (AffineLine.dilation K) (AffineLine.translation K)
    rw [hTe₁, hTe₂, lie_self, lie_self, sub_zero, map_zero, ← lie_skew,
      AffineLine.lie_dilation_translation] at heq
    exact AffineLine.translation_ne_zero K (neg_eq_zero.mp heq)
  refine ⟨TPos, TNeg, hTPos_ne, hTPos_op, ?_,
    (satisfiesCYBE_oOperatorRMatrix_iff_field TPos).mpr hTPos_op,
    hTNeg_not, mt (satisfiesCYBE_oOperatorRMatrix_iff_field TNeg).mp hTNeg_not⟩
  intro hr0
  have hrzero : oOperatorRMatrix TPos = oOperatorRMatrix (0 : AffineLine K →ₗ[K] AffineLine K) := by
    simpa [oOperatorRMatrix_def, oOperatorTensor_def] using hr0
  exact hTPos_ne (oOperatorRMatrix_injective hrzero)

end NontrivialWitnesses

end LieModule

end PaperLib
