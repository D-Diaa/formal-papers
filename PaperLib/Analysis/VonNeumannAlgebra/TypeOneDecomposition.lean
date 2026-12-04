module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.InfiniteDirectSum

import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
import PaperLib.Analysis.VonNeumannAlgebra.TypeOneAbelian

/-!
# Type I Von Neumann Algebra Decomposition (Takesaki V.1.27)

This module proves the global structure theorem for Murray–von Neumann Type $\mathrm{I}$ concrete
von Neumann algebras `M : VonNeumannAlgebra H` on an arbitrary complex Hilbert space `H`, working
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Spatial unitary conjugation yields canonical unital `⋆`-algebra and bounded linear
   isomorphisms `M ≃⋆ₐ[ℂ] N` and `M ≃L[ℂ] N` preserving operator norms, and Murray–von Neumann
   Type $\mathrm{I}$ is invariant under arbitrary unital `⋆`-algebra isomorphisms.
2. Every concrete von Neumann algebra `M : VonNeumannAlgebra H` is Murray–von Neumann Type
   $\mathrm{I}$ if and only if there exist an index type `Γ`, a nonempty index family `I α`,
   nontrivial complex Hilbert spaces `K α`, nontrivial commutative von Neumann algebras
   `A α : VonNeumannAlgebra (K α)`, and a Hilbert-space unitary equivalence
   `U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2` conjugating `M` onto the
   $\ell^\infty$-direct sum $\bigoplus_{\alpha \in \Gamma}^{\ell^\infty}
   (A_\alpha \bar{\otimes} \mathcal{B}(\ell^2(I_\alpha)))$.
3. Concrete non-vacuity and sharpness witnesses demonstrate both multi-block Type $\mathrm{I}$
   decompositions with varying block dimensions and non-factor commutative bases, as well as the
   canonical decomposition of the non-factor diagonal algebra on $\mathbb{C}^2$.

## Main declarations

* `VonNeumannAlgebra.unitaryConjVonNeumannStarAlgEquiv`,
  `VonNeumannAlgebra.unitaryConjVonNeumannStarAlgEquiv_apply`,
  `VonNeumannAlgebra.unitaryConjVonNeumannStarAlgEquiv_symm_apply`,
  `VonNeumannAlgebra.norm_unitaryConjVonNeumannStarAlgEquiv`,
  `VonNeumannAlgebra.unitaryConjVonNeumannContinuousLinearEquiv`,
  `VonNeumannAlgebra.unitaryConjVonNeumannContinuousLinearEquiv_apply`,
  `VonNeumannAlgebra.unitaryConjVonNeumannContinuousLinearEquiv_symm_apply`,
  `VonNeumannAlgebra.norm_unitaryConjVonNeumannContinuousLinearEquiv`: spatial unitary conjugation
  isomorphisms and norm preservation between concrete von Neumann algebras.
* `VonNeumannAlgebra.isTypeI_iff_of_starAlgEquiv`: invariance of Murray–von Neumann Type
  $\mathrm{I}$ under unital `⋆`-algebra isomorphisms.
* `VonNeumannAlgebra.isTypeI_of_unitaryEquiv_piInftyVNA_indexedMatrixVNA`,
  `VonNeumannAlgebra.exists_unitaryEquiv_piInftyVNA_indexedMatrixVNA_of_isTypeI`,
  `VonNeumannAlgebra.isTypeI_iff_unitaryEquiv_piInftyVNA_indexedMatrixVNA`: the full Type
  $\mathrm{I}$ classification theorem.
* `VonNeumannAlgebra.isTypeI_twoBlockMixedMatrixVNA_witness`,
  `VonNeumannAlgebra.exists_unitaryEquiv_diagVonNeumannAlgebra`: concrete non-vacuity and
  sharpness witnesses.

## Source correspondence

* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Ch. V.
-/

public section

open scoped ENNReal InnerProductSpace

namespace VonNeumannAlgebra

universe u v

/-! ### Unitary Conjugation Equivalences and Type I Invariance -/

section UnitaryConjugation

variable {H : Type u} {H' : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Canonical unital `⋆`-algebra isomorphism `M ≃⋆ₐ[ℂ] N` induced by conjugating operators by a
Hilbert-space unitary equivalence `U : H ≃ₗᵢ[ℂ] H'` preserving `M ↔ N`. -/
noncomputable def unitaryConjVonNeumannStarAlgEquiv
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) :
    M ≃⋆ₐ[ℂ] N where
  toFun T := ⟨U.conjStarAlgEquiv T.1, (hMN T.1).mp T.2⟩
  invFun S := ⟨U.conjStarAlgEquiv.symm S.1, (hMN _).mpr <| by
    simpa only [StarAlgEquiv.apply_symm_apply] using S.2⟩
  left_inv T := Subtype.ext (U.conjStarAlgEquiv.symm_apply_apply T.1)
  right_inv S := Subtype.ext (U.conjStarAlgEquiv.apply_symm_apply S.1)
  map_mul' S T := Subtype.ext (map_mul U.conjStarAlgEquiv S.1 T.1)
  map_add' S T := Subtype.ext (map_add U.conjStarAlgEquiv S.1 T.1)
  map_smul' c T := Subtype.ext (map_smul U.conjStarAlgEquiv c T.1)
  map_star' T := Subtype.ext (map_star U.conjStarAlgEquiv T.1)

/-- Definitional characterization of `unitaryConjVonNeumannStarAlgEquiv` on underlying
operators. -/
theorem unitaryConjVonNeumannStarAlgEquiv_def
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    ((unitaryConjVonNeumannStarAlgEquiv M N U hMN T : N) : H' →L[ℂ] H') =
      U.conjStarAlgEquiv (T : H →L[ℂ] H) := by
  rfl

@[simp] theorem unitaryConjVonNeumannStarAlgEquiv_apply
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    ((unitaryConjVonNeumannStarAlgEquiv M N U hMN T : N) : H' →L[ℂ] H') =
      U.conjStarAlgEquiv (T : H →L[ℂ] H) := by
  rfl

@[simp] theorem unitaryConjVonNeumannStarAlgEquiv_symm_apply
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (S : N) :
    (((unitaryConjVonNeumannStarAlgEquiv M N U hMN).symm S : M) : H →L[ℂ] H) =
      U.conjStarAlgEquiv.symm (S : H' →L[ℂ] H') := by
  rfl

/-- Conjugation by a Hilbert-space unitary equivalence preserves operator norms on `M`. -/
theorem norm_unitaryConjVonNeumannStarAlgEquiv
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    ‖unitaryConjVonNeumannStarAlgEquiv M N U hMN T‖ = ‖T‖ := by
  change ‖U.conjStarAlgEquiv (T : H →L[ℂ] H)‖ = ‖(T : H →L[ℂ] H)‖
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp U _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (T : H →L[ℂ] H) U.symm)

/-- Canonical continuous linear isomorphism `M ≃L[ℂ] N` induced by conjugating operators by a
Hilbert-space unitary equivalence `U : H ≃ₗᵢ[ℂ] H'` preserving `M ↔ N`. -/
noncomputable def unitaryConjVonNeumannContinuousLinearEquiv
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) :
    M ≃L[ℂ] N where
  toLinearEquiv := (unitaryConjVonNeumannStarAlgEquiv M N U hMN).toAlgEquiv.toLinearEquiv
  continuous_toFun := AddMonoidHomClass.continuous_of_bound
    (unitaryConjVonNeumannStarAlgEquiv M N U hMN).toAlgEquiv.toLinearMap 1 fun T ↦ by
      rw [one_mul]
      exact (norm_unitaryConjVonNeumannStarAlgEquiv M N U hMN T).le
  continuous_invFun := AddMonoidHomClass.continuous_of_bound
    (unitaryConjVonNeumannStarAlgEquiv M N U hMN).symm.toAlgEquiv.toLinearMap 1 fun S ↦ by
      rw [one_mul]
      have hnorm := norm_unitaryConjVonNeumannStarAlgEquiv M N U hMN
        ((unitaryConjVonNeumannStarAlgEquiv M N U hMN).symm S)
      rw [StarAlgEquiv.apply_symm_apply] at hnorm
      exact hnorm.symm.le

/-- Definitional characterization of `unitaryConjVonNeumannContinuousLinearEquiv`. -/
theorem unitaryConjVonNeumannContinuousLinearEquiv_def
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    unitaryConjVonNeumannContinuousLinearEquiv M N U hMN T =
      unitaryConjVonNeumannStarAlgEquiv M N U hMN T := by
  rfl

@[simp] theorem unitaryConjVonNeumannContinuousLinearEquiv_apply
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    unitaryConjVonNeumannContinuousLinearEquiv M N U hMN T =
      unitaryConjVonNeumannStarAlgEquiv M N U hMN T := by
  rfl

@[simp] theorem unitaryConjVonNeumannContinuousLinearEquiv_symm_apply
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (S : N) :
    (unitaryConjVonNeumannContinuousLinearEquiv M N U hMN).symm S =
      (unitaryConjVonNeumannStarAlgEquiv M N U hMN).symm S := by
  rfl

/-- `unitaryConjVonNeumannContinuousLinearEquiv` is an isometry preserving operator norms. -/
theorem norm_unitaryConjVonNeumannContinuousLinearEquiv
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra H') (U : H ≃ₗᵢ[ℂ] H')
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ U.conjStarAlgEquiv T ∈ N) (T : M) :
    ‖unitaryConjVonNeumannContinuousLinearEquiv M N U hMN T‖ = ‖T‖ :=
  norm_unitaryConjVonNeumannStarAlgEquiv M N U hMN T

end UnitaryConjugation

section TypeIInvariance

private lemma isTypeI_of_starAlgEquiv
    {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (e : M ≃⋆ₐ[ℂ] N) (hM : M.IsTypeI) : N.IsTypeI := by
  intro z hz hzc
  let z₀ : M := e.symm z
  have hz₀ : z₀ ≠ 0 := fun h0 ↦ hz <| by
    have h := congrArg e h0
    rwa [StarAlgEquiv.apply_symm_apply, map_zero] at h
  have hz₀_idem : z₀ * z₀ = z₀ :=
    (e.symm.map_mul' z z).symm.trans (congrArg e.symm hzc.1.isIdempotentElem.eq)
  have hz₀_sa : star z₀ = z₀ :=
    (e.symm.map_star' z).symm.trans (congrArg e.symm hzc.1.isSelfAdjoint.star_eq)
  have hz₀_proj : IsStarProjection z₀ := isStarProjection_iff'.mpr ⟨hz₀_idem, hz₀_sa⟩
  have hzc₀ : IsCentralProjection z₀ :=
    ⟨hz₀_proj, fun x ↦ e.injective <| by
      calc e (z₀ * x) = e z₀ * e x := e.map_mul' z₀ x
        _ = z * e x := by rw [e.apply_symm_apply]
        _ = e x * z := hzc.2 (e x)
        _ = e x * e z₀ := by rw [e.apply_symm_apply]
        _ = e (x * z₀) := (e.map_mul' x z₀).symm⟩
  obtain ⟨p₀, hp₀_ne, hp₀_le, hp₀_ab⟩ := hM z₀ hz₀ hzc₀
  let p : N := e p₀
  have hp_ne : p ≠ 0 := fun h0 ↦ hp₀_ne (e.injective (h0.trans (map_zero e).symm))
  have hp_le : ProjLe p z := by
    rw [projLe_iff]
    calc p * z = e p₀ * e z₀ := by simp only [p, z₀, e.apply_symm_apply]
      _ = e (p₀ * z₀) := (e.map_mul' p₀ z₀).symm
      _ = e p₀ := congrArg e ((projLe_iff _ _).mp hp₀_le)
  have hp_idem : p * p = p :=
    (e.map_mul' p₀ p₀).symm.trans (congrArg e hp₀_ab.1.isIdempotentElem.eq)
  have hp_sa : star p = p :=
    (e.map_star' p₀).symm.trans (congrArg e hp₀_ab.1.isSelfAdjoint.star_eq)
  have hp_proj : IsStarProjection p := isStarProjection_iff'.mpr ⟨hp_idem, hp_sa⟩
  refine ⟨p, hp_ne, hp_le, hp_proj, fun x y ↦ ?_⟩
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  change (e p₀ * e (e.symm x) * e p₀) * (e p₀ * e (e.symm y) * e p₀) =
    (e p₀ * e (e.symm y) * e p₀) * (e p₀ * e (e.symm x) * e p₀)
  simp only [← map_mul e]
  exact congrArg e (hp₀_ab.2 (e.symm x) (e.symm y))

/-- Murray–von Neumann Type $\mathrm{I}$ is invariant under unital `⋆`-algebra isomorphisms of
concrete von Neumann algebras. -/
theorem isTypeI_iff_of_starAlgEquiv
    {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (e : M ≃⋆ₐ[ℂ] N) : M.IsTypeI ↔ N.IsTypeI :=
  ⟨isTypeI_of_starAlgEquiv e, isTypeI_of_starAlgEquiv e.symm⟩

/-- Any concrete von Neumann algebra unitarily equivalent to an $\ell^\infty$-direct sum of
arbitrary-index matrix amplifications of commutative von Neumann algebras has Murray–von Neumann
Type $\mathrm{I}$. -/
theorem isTypeI_of_unitaryEquiv_piInftyVNA_indexedMatrixVNA
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Γ : Type*} {I : Γ → Type*} {K : Γ → Type*}
    [∀ α, NormedAddCommGroup (K α)] [∀ α, InnerProductSpace ℂ (K α)]
    [∀ α, CompleteSpace (K α)]
    (M : VonNeumannAlgebra H) (A : ∀ α, VonNeumannAlgebra (K α))
    (U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2)
    (hcomm : ∀ α (x y : A α), x * y = y * x)
    (hMN : ∀ T : H →L[ℂ] H,
      T ∈ M ↔ U.conjStarAlgEquiv T ∈ piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α))) :
    M.IsTypeI :=
  (isTypeI_iff_of_starAlgEquiv (unitaryConjVonNeumannStarAlgEquiv M _ U hMN)).mpr
    (isTypeI_piInftyVNA fun α ↦ isTypeI_indexedMatrixVNA (I α) (hcomm α))

end TypeIInvariance

/-! ### Internal Constructions for the Structure Theorem -/

section LpSigmaReindexing

variable {ι : Type*} {κ : ι → Type*} (F : (i : ι) → κ i → Type*)
  [∀ i j, NormedAddCommGroup (F i j)] [∀ i j, InnerProductSpace ℂ (F i j)]

private noncomputable def sigmaIncl (p : (i : ι) × κ i) :
    F p.1 p.2 →ₗᵢ[ℂ] lp (fun i ↦ lp (F i) 2) 2 where
  toLinearMap := ((piInftyVNAIncl (H := fun i ↦ lp (F i) 2) p.1).comp
    (piInftyVNAIncl p.2)).toLinearMap
  norm_map' x := (norm_piInftyVNAIncl_apply (H := fun i ↦ lp (F i) 2) p.1 _).trans
    (norm_piInftyVNAIncl_apply p.2 x)

private lemma sigmaIncl_apply (i : ι) (j : κ i) (x : F i j) :
    sigmaIncl F ⟨i, j⟩ x =
      piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (piInftyVNAIncl j x) := by
  rfl

private lemma isHilbertSum_sigmaIncl [∀ i j, CompleteSpace (F i j)] :
    IsHilbertSum ℂ (fun p : (i : ι) × κ i ↦ F p.1 p.2) (sigmaIncl F) := by
  refine IsHilbertSum.mk ?_ fun ξ _ ↦ ?_
  · rintro ⟨i, j₁⟩ ⟨i', j₂⟩ hpq x y
    rw [sigmaIncl_apply, sigmaIncl_apply,
      inner_piInftyVNAIncl_left (H := fun r ↦ lp (F r) 2) i,
      ← piInftyVNACoord_apply (H := fun r ↦ lp (F r) 2) i]
    by_cases h1 : i = i'
    · subst h1
      rw [piInftyVNACoord_piInftyVNAIncl_self,
        inner_piInftyVNAIncl_left (H := F i) j₁,
        ← piInftyVNACoord_apply (H := F i) j₁,
        piInftyVNACoord_piInftyVNAIncl_of_ne (H := F i) (fun h2 ↦ hpq (by subst h2; rfl)),
        inner_zero_right]
    · rw [piInftyVNACoord_piInftyVNAIncl_of_ne (H := fun r ↦ lp (F r) 2) h1, inner_zero_right]
  · let S : Submodule ℂ (lp (fun i ↦ lp (F i) 2) 2) :=
      (⨆ p : (i : ι) × κ i, LinearMap.range (sigmaIncl F p).toLinearMap).topologicalClosure
    have hc (i : ι) : piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (ξ i) ∈ S := by
      have hs := (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i).hasSum (hasSum_piInftyVNAIncl (ξ i))
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun _ ↦
        SetLike.mem_coe.mpr (sum_mem fun j _ ↦ Submodule.mem_iSup_of_mem ⟨i, j⟩ ⟨ξ i j, rfl⟩))
    rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
    exact mem_closure_of_tendsto (hasSum_piInftyVNAIncl ξ)
      (Filter.Eventually.of_forall fun _ ↦ SetLike.mem_coe.mpr (sum_mem fun i _ ↦ hc i))

private noncomputable def sigmaEquiv [∀ i j, CompleteSpace (F i j)] :
    lp (fun i ↦ lp (F i) 2) 2 ≃ₗᵢ[ℂ] lp (fun p : (i : ι) × κ i ↦ F p.1 p.2) 2 :=
  (isHilbertSum_sigmaIncl F).linearIsometryEquiv

private lemma sigmaEquiv_apply_nested [∀ i j, CompleteSpace (F i j)] (i : ι) (j : κ i)
    (x : F i j) :
    sigmaEquiv F (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (piInftyVNAIncl j x)) =
      piInftyVNAIncl ⟨i, j⟩ x := by
  rw [piInftyVNAIncl_apply]
  let _ := Classical.decEq ((i : ι) × κ i)
  have h := (isHilbertSum_sigmaIncl F).linearIsometryEquiv_symm_apply_single (i := ⟨i, j⟩) x
  exact ((isHilbertSum_sigmaIncl F).linearIsometryEquiv.symm_apply_eq.mp h).symm

end LpSigmaReindexing

section ZornCentralPartition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def HasAbelianBlockDecomp (M : VonNeumannAlgebra H) (z : M) : Prop :=
  IsCentralProjection z ∧ z ≠ 0 ∧
    ∃ (ι : Type u) (_ : Nonempty ι) (e : ι → M),
      (∀ i, e i ≠ 0 ∧ IsAbelianProjection (e i) ∧ ProjLe (e i) z) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) ∧
      (∀ x : H, HasSum (fun i : ι ↦ ((e i : M) : H →L[ℂ] H) x) (((z : M) : H →L[ℂ] H) x))

private lemma exists_central_orthogonal_abelian_partition {M : VonNeumannAlgebra H}
    (hM : M.IsTypeI) :
    ∃ Z : Set M,
      (∀ z ∈ Z, HasAbelianBlockDecomp M z) ∧
      (Z.Pairwise fun z₁ z₂ ↦ z₁ * z₂ = 0) ∧
      (∀ x : H, HasSum (fun z : Z ↦ ((z : M) : H →L[ℂ] H) x) x) := by
  classical
  let P : Set (Set M) :=
    {Z | (∀ z ∈ Z, HasAbelianBlockDecomp M z) ∧ Z.Pairwise fun z₁ z₂ ↦ z₁ * z₂ = 0}
  obtain ⟨Z, hZP, hZmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun z₁ ⟨T₁, hT₁, hz₁⟩ z₂ ⟨T₂, hT₂, hz₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hz₁) hz₂ hne) (fun h ↦ (hc hT₁).2 hz₁ (h hz₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let zSup : M := projSupFamily (fun z : Z ↦ z.1)
  have hz_proj (z : Z) : IsStarProjection z.1 := (hZP.1 z.1 z.2).1.1
  have hz_orth (z₁ z₂ : Z) (hne : z₁ ≠ z₂) : z₁.1 * z₂.1 = 0 :=
    hZP.2 z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hzSup_sum (x : H) : HasSum (fun z : Z ↦ (z.1 : H →L[ℂ] H) x) (zSup.1 x) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero_typeOne (fun z : Z ↦ z.1) hz_proj hz_orth x
  have hzSup_central : IsCentralProjection zSup := by
    refine ⟨isStarProjection_projSupFamily _, fun a ↦ Subtype.ext <| ContinuousLinearMap.ext
      fun x ↦ ?_⟩
    have h1 : HasSum (fun z : Z ↦ (a.1 * z.1.1) x) (a.1 (zSup.1 x)) :=
      (hzSup_sum x).map a.1.toLinearMap.toAddMonoidHom a.1.continuous
    have h2 : HasSum (fun z : Z ↦ (z.1.1 * a.1) x) (zSup.1 (a.1 x)) := hzSup_sum (a.1 x)
    have hterm (z : Z) : (z.1.1 * a.1) x = (a.1 * z.1.1) x :=
      DFunLike.congr_fun (congrArg Subtype.val ((hZP.1 z.1 z.2).1.2 a)) x
    simp_rw [hterm] at h2
    exact h2.unique h1
  have hzSup_mul (z : Z) : zSup * z.1 = z.1 := by
    apply Subtype.ext; ext x
    have hterm (z' : Z) : (z'.1 : H →L[ℂ] H) (z.1.1 x) =
        if z' = z then (z.1 : H →L[ℂ] H) x else 0 := by
      split_ifs with h
      · subst h
        exact DFunLike.congr_fun (congrArg Subtype.val (hz_proj z').isIdempotentElem.eq) x
      · change (z'.1 * z.1).1 x = 0
        rw [hz_orth z' z h, ZeroMemClass.coe_zero, zero_apply]
    have hs : HasSum (fun z' : Z ↦ (z'.1 : H →L[ℂ] H) (z.1.1 x)) ((z.1 : H →L[ℂ] H) x) := by
      have hsingle : HasSum (fun z' : Z ↦ if z' = z then (z.1 : H →L[ℂ] H) x else 0)
          (if z = z then (z.1 : H →L[ℂ] H) x else 0) :=
        hasSum_single z fun z' hz' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hz'
      simp only [↓reduceIte] at hsingle
      simpa only [← hterm] using hsingle
    exact (hzSup_sum (z.1.1 x)).unique hs
  let r : M := 1 - zSup
  have hr_central : IsCentralProjection r :=
    ⟨hzSup_central.1.one_sub, fun a ↦ by rw [sub_mul, mul_sub, one_mul, mul_one, hzSup_central.2 a]⟩
  have hr_mul (z : M) (hz : z ∈ Z) : r * z = 0 := by
    rw [sub_mul, one_mul, hzSup_mul ⟨z, hz⟩, sub_self]
  have hr0 : r = 0 := by
    by_contra hne
    obtain ⟨z', ι, hι, e, hz'_c, hz'_ne, hz'_le, he_prop, he_orth, he_equiv, _, he_sum, _⟩ :=
      exists_central_projSupFamily_abelian_of_isTypeI hM hr_central hne
    have hz'_le_eq : z' * r = z' := (projLe_iff _ _).mp hz'_le
    have hz'_not_mem : z' ∉ Z := fun hz'Z ↦ hz'_ne <| by
      calc z' = z' * r := hz'_le_eq.symm
        _ = r * z' := hz'_c.2 r
        _ = 0 := hr_mul z' hz'Z
    have hz'_orth (w : M) (hw : w ∈ Z) : z' * w = 0 := by
      rw [← hz'_le_eq, mul_assoc, hr_mul w hw, mul_zero]
    have hins : insert z' Z ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro w (rfl | hw)
        · exact ⟨hz'_c, hz'_ne, ι, hι, e, he_prop, he_orth, he_equiv, he_sum⟩
        · exact hZP.1 w hw
      · rintro w₁ (rfl | hw₁) w₂ (rfl | hw₂) h12
        · exact absurd rfl h12
        · exact hz'_orth w₂ hw₂
        · exact (hz'_c.2 w₁).symm.trans (hz'_orth w₁ hw₁)
        · exact hZP.2 hw₁ hw₂ h12
    exact hz'_not_mem (hZmax hins (Set.subset_insert z' Z) (Set.mem_insert z' Z))
  have hzSup_eq : zSup = 1 := (sub_eq_zero.mp hr0).symm
  refine ⟨Z, hZP.1, hZP.2, fun x ↦ ?_⟩
  simpa [hzSup_eq] using hzSup_sum x

end ZornCentralPartition

section BlockUnitaryDecomposition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma abelian_corner_mul_comm {M : VonNeumannAlgebra H} {p : M}
    (hp : IsAbelianProjection p)
    (a b : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp.1)) : a * b = b * a := by
  have hp' := isStarProjection_coe hp.1
  let a' : M := ⟨liftCornerOp p.1 a.1, a.2⟩
  let b' : M := ⟨liftCornerOp p.1 b.1, b.2⟩
  have ha' : p * a' * p = a' := Subtype.ext <| by
    change p.1 * liftCornerOp p.1 a.1 * p.1 = liftCornerOp p.1 a.1
    rw [(mul_liftCornerOp_eq hp' a.1).1, (mul_liftCornerOp_eq hp' a.1).2]
  have hb' : p * b' * p = b' := Subtype.ext <| by
    change p.1 * liftCornerOp p.1 b.1 * p.1 = liftCornerOp p.1 b.1
    rw [(mul_liftCornerOp_eq hp' b.1).1, (mul_liftCornerOp_eq hp' b.1).2]
  have hcomm := hp.2 a' b'
  rw [ha', hb'] at hcomm
  have hlift : liftCornerOp p.1 (a.1 * b.1) = liftCornerOp p.1 (b.1 * a.1) := by
    rw [liftCornerOp_mul, liftCornerOp_mul]
    exact congrArg Subtype.val hcomm
  exact Subtype.ext <| by
    have hc := congrArg (compressOp p.1) hlift
    rwa [compressOp_liftCornerOp, compressOp_liftCornerOp] at hc

private lemma cornerSubspace_nontrivial {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Nontrivial (cornerSubspace (p : H →L[ℂ] H)) := by
  have hpv : (p : H →L[ℂ] H) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
  obtain ⟨x, hx⟩ : ∃ x : H, (p : H →L[ℂ] H) x ≠ 0 := by
    by_contra! hall
    exact hpv (ContinuousLinearMap.ext hall)
  have hmem : (p : H →L[ℂ] H) x ∈ cornerSubspace (p : H →L[ℂ] H) := by
    rw [mem_cornerSubspace_iff]
    exact DFunLike.congr_fun (congrArg Subtype.val hp.isIdempotentElem.eq) x
  exact ⟨⟨⟨(p : H →L[ℂ] H) x, hmem⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩

private lemma cornerVonNeumannAlgebra_nontrivial {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Nontrivial (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) := by
  refine ⟨⟨1, 0, fun h10 ↦ hp0 (Subtype.ext ?_)⟩⟩
  have hlift := congrArg (fun S : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ↦
    liftCornerOp (p : H →L[ℂ] H) S.1) h10
  simpa [liftCornerOp_one (isStarProjection_coe hp), liftCornerOp_zero] using hlift

private lemma compressOp_mem_commutant_corner {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) {B : H →L[ℂ] H} (hB : B ∈ M.commutant) :
    compressOp p B ∈ (cornerVonNeumannAlgebra M hpM hp).commutant := by
  rw [mem_commutant_iff]
  intro A hA
  ext x
  refine Eq.trans (congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (A ((cornerSubspace p).orthogonalProjectionOnto (B x.1)))).symm) ?_
  change ((cornerSubspace p).orthogonalProjectionOnto ((liftCornerOp p A * B) x.1) : H) = _
  rw [mem_commutant_iff.mp hB (liftCornerOp p A) hA]
  exact congrArg (fun y ↦ ((cornerSubspace p).orthogonalProjectionOnto (B (A y : H)) : H))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)

section BlockSystem

variable {M : VonNeumannAlgebra H} {Γ : Type u} (z : Γ → M) (I : Γ → Type u)
  (i₀ : ∀ α, I α) (e : ∀ α, I α → M) (v : ∀ α, I α → M)

private lemma blockStarMul_eq_zero
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (hv_left : ∀ α i, e α i * v α i = v α i)
    {p₁ p₂ : (α : Γ) × I α} (hpne : p₁ ≠ p₂) :
    star (v p₁.1 p₁.2) * v p₂.1 p₂.2 = 0 := by
  rcases p₁ with ⟨α₁, i₁⟩
  rcases p₂ with ⟨α₂, i₂⟩
  have hstar_e (α : Γ) (i : I α) : star (v α i) * e α i = star (v α i) := by
    simpa [star_mul, (he_proj α i).isSelfAdjoint.star_eq] using congrArg star (hv_left α i)
  by_cases hα : α₁ = α₂
  · subst hα
    have hi : i₁ ≠ i₂ := fun h ↦ hpne (by subst h; rfl)
    calc star (v α₁ i₁) * v α₁ i₂
        = (star (v α₁ i₁) * e α₁ i₁) * (e α₁ i₂ * v α₁ i₂) := by rw [hstar_e, hv_left]
      _ = star (v α₁ i₁) * (e α₁ i₁ * e α₁ i₂) * v α₁ i₂ := by simp only [mul_assoc]
      _ = 0 := by rw [he_orth α₁ i₁ i₂ hi, mul_zero, zero_mul]
  · have hstar_z (α : Γ) (i : I α) : star (v α i) * z α = star (v α i) := by
      calc star (v α i) * z α = (star (v α i) * e α i) * z α := by rw [hstar_e]
        _ = star (v α i) * (e α i * z α) := by simp only [mul_assoc]
        _ = star (v α i) := by rw [(projLe_iff _ _).mp (he_le α i), hstar_e]
    have hz_v (α : Γ) (i : I α) : z α * v α i = v α i := by
      have hze : z α * e α i = e α i :=
        (projLe_iff_mul_left (he_proj α i) (hz_proj α)).mp (he_le α i)
      calc z α * v α i = z α * (e α i * v α i) := by rw [hv_left]
        _ = (z α * e α i) * v α i := by simp only [mul_assoc]
        _ = e α i * v α i := by rw [hze]
        _ = v α i := hv_left α i
    calc star (v α₁ i₁) * v α₂ i₂
        = (star (v α₁ i₁) * z α₁) * (z α₂ * v α₂ i₂) := by rw [hstar_z, hz_v]
      _ = star (v α₁ i₁) * (z α₁ * z α₂) * v α₂ i₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hz_orth α₁ α₂ hα, mul_zero, zero_mul]

private noncomputable def blockColumnIsometry
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α)) (p : (α : Γ) × I α) :
    cornerSubspace (e p.1 (i₀ p.1) : H →L[ℂ] H) →ₗᵢ[ℂ] H :=
  ((v p.1 p.2 : M) : H →L[ℂ] H).toLinearMap.comp
      (cornerSubspace (e p.1 (i₀ p.1) : H →L[ℂ] H)).subtype |>.isometryOfInner
    fun x y ↦ by
      change ⟪(v p.1 p.2 : H →L[ℂ] H) x.1, (v p.1 p.2 : H →L[ℂ] H) y.1⟫_ℂ = ⟪x.1, y.1⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      have hvv : (star (v p.1 p.2) * v p.1 p.2 : M).1 = (e p.1 (i₀ p.1) : H →L[ℂ] H) :=
        congrArg Subtype.val (hv_init p.1 p.2)
      change ⟪x.1, (star (v p.1 p.2) * v p.1 p.2 : M).1 y.1⟫_ℂ = ⟪x.1, y.1⟫_ℂ
      rw [hvv, mem_cornerSubspace_iff.mp y.2]

private lemma isHilbertSum_blockColumnIsometry
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (hz_sum : ∀ x : H, HasSum (fun α : Γ ↦ (z α : H →L[ℂ] H) x) x)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (he_sum : ∀ α x, HasSum (fun i : I α ↦ (e α i : H →L[ℂ] H) x) ((z α : H →L[ℂ] H) x))
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α))
    (hv_fin : ∀ α i, v α i * star (v α i) = e α i)
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (hv_right : ∀ α i, v α i * e α (i₀ α) = v α i) :
    IsHilbertSum ℂ (fun p : (α : Γ) × I α ↦ cornerSubspace (e p.1 (i₀ p.1) : H →L[ℂ] H))
      (blockColumnIsometry I i₀ e v hv_init) := by
  refine IsHilbertSum.mk (fun p₁ p₂ hpne x y ↦ ?_) (fun x _ ↦ ?_)
  · change ⟪(v p₁.1 p₁.2 : H →L[ℂ] H) x.1, (v p₂.1 p₂.2 : H →L[ℂ] H) y.1⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp]
    have h0 : (star (v p₁.1 p₁.2) * v p₂.1 p₂.2 : M).1 = 0 := congrArg Subtype.val
      (blockStarMul_eq_zero z I e v hz_proj hz_orth he_proj he_le he_orth hv_left hpne)
    change ⟪x.1, (star (v p₁.1 p₁.2) * v p₂.1 p₂.2 : M).1 y.1⟫_ℂ = 0
    rw [h0, zero_apply, inner_zero_right]
  · let S : Submodule ℂ H :=
      (⨆ p : (α : Γ) × I α,
        LinearMap.range (blockColumnIsometry I i₀ e v hv_init p).toLinearMap).topologicalClosure
    change x ∈ S
    have he_mem (α : Γ) (i : I α) : (e α i : H →L[ℂ] H) x ∈ S := by
      have hev : e α (i₀ α) * star (v α i) = star (v α i) := by
        simpa [star_mul, (he_proj α (i₀ α)).isSelfAdjoint.star_eq] using
          congrArg star (hv_right α i)
      have hmem : (star (v α i) : M).1 x ∈ cornerSubspace (e α (i₀ α) : H →L[ℂ] H) := by
        rw [mem_cornerSubspace_iff]
        exact DFunLike.congr_fun (congrArg Subtype.val hev) x
      refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨α, i⟩ ?_)
      refine ⟨⟨(star (v α i) : M).1 x, hmem⟩, ?_⟩
      change (v α i : H →L[ℂ] H) ((star (v α i) : M).1 x) = (e α i : H →L[ℂ] H) x
      exact DFunLike.congr_fun (congrArg Subtype.val (hv_fin α i)) x
    have hz_mem (α : Γ) : (z α : H →L[ℂ] H) x ∈ S := by
      rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
      exact mem_closure_of_tendsto (he_sum α x) (Filter.Eventually.of_forall fun F ↦
        SetLike.mem_coe.mpr (S.sum_mem fun i _ ↦ he_mem α i))
    rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
    exact mem_closure_of_tendsto (hz_sum x) (Filter.Eventually.of_forall fun F ↦
      SetLike.mem_coe.mpr (S.sum_mem fun α _ ↦ hz_mem α))

private noncomputable def blockUnitary
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (hz_sum : ∀ x : H, HasSum (fun α : Γ ↦ (z α : H →L[ℂ] H) x) x)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (he_sum : ∀ α x, HasSum (fun i : I α ↦ (e α i : H →L[ℂ] H) x) ((z α : H →L[ℂ] H) x))
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α))
    (hv_fin : ∀ α i, v α i * star (v α i) = e α i)
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (hv_right : ∀ α i, v α i * e α (i₀ α) = v α i) :
    H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) 2) 2 :=
  (isHilbertSum_blockColumnIsometry z I i₀ e v hz_proj hz_orth hz_sum he_proj he_le he_orth
    he_sum hv_init hv_fin hv_left hv_right).linearIsometryEquiv.trans
    (sigmaEquiv (fun (α : Γ) (_ : I α) ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H))).symm

private lemma blockUnitary_symm_incl
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (hz_sum : ∀ x : H, HasSum (fun α : Γ ↦ (z α : H →L[ℂ] H) x) x)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (he_sum : ∀ α x, HasSum (fun i : I α ↦ (e α i : H →L[ℂ] H) x) ((z α : H →L[ℂ] H) x))
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α))
    (hv_fin : ∀ α i, v α i * star (v α i) = e α i)
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (hv_right : ∀ α i, v α i * e α (i₀ α) = v α i)
    (α : Γ) (i : I α) (x : cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) :
    (blockUnitary z I i₀ e v hz_proj hz_orth hz_sum he_proj he_le he_orth he_sum
      hv_init hv_fin hv_left hv_right).symm (piInftyVNAIncl α (indexedMatrixVNAIncl i x)) =
      (v α i : H →L[ℂ] H) x.1 := by
  let hι := isHilbertSum_blockColumnIsometry z I i₀ e v hz_proj hz_orth hz_sum he_proj he_le
    he_orth he_sum hv_init hv_fin hv_left hv_right
  let F : (α : Γ) → I α → Type u := fun α _ ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)
  have h1 : sigmaEquiv F (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) α (indexedMatrixVNAIncl i x)) =
      piInftyVNAIncl ⟨α, i⟩ x := by
    change sigmaEquiv F (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) α
      (piInftyVNAIncl (H := F α) i x)) = _
    exact sigmaEquiv_apply_nested F α i x
  change hι.linearIsometryEquiv.symm (sigmaEquiv F
    (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) α (indexedMatrixVNAIncl i x))) = _
  rw [h1, piInftyVNAIncl_apply]
  let _ := Classical.decEq ((α : Γ) × I α)
  exact hι.linearIsometryEquiv_symm_apply_single (i := ⟨α, i⟩) x

private lemma blockUnitary_apply_val
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (hz_sum : ∀ x : H, HasSum (fun α : Γ ↦ (z α : H →L[ℂ] H) x) x)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (he_sum : ∀ α x, HasSum (fun i : I α ↦ (e α i : H →L[ℂ] H) x) ((z α : H →L[ℂ] H) x))
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α))
    (hv_fin : ∀ α i, v α i * star (v α i) = e α i)
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (hv_right : ∀ α i, v α i * e α (i₀ α) = v α i)
    (y : H) (α : Γ) (i : I α) :
    ((blockUnitary z I i₀ e v hz_proj hz_orth hz_sum he_proj he_le he_orth he_sum
      hv_init hv_fin hv_left hv_right y α i :
      cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) : H) = (star (v α i) : M).1 y := by
  let U := blockUnitary z I i₀ e v hz_proj hz_orth hz_sum he_proj he_le he_orth he_sum
    hv_init hv_fin hv_left hv_right
  have hev : e α (i₀ α) * star (v α i) = star (v α i) := by
    simpa [star_mul, (he_proj α (i₀ α)).isSelfAdjoint.star_eq] using congrArg star (hv_right α i)
  have hmem : (star (v α i) : M).1 y ∈ cornerSubspace (e α (i₀ α) : H →L[ℂ] H) := by
    rw [mem_cornerSubspace_iff]
    exact DFunLike.congr_fun (congrArg Subtype.val hev) y
  have hEq : U y α i = ⟨(star (v α i) : M).1 y, hmem⟩ := by
    refine ext_inner_right ℂ fun x ↦ ?_
    calc ⟪U y α i, x⟫_ℂ
        = ⟪U y α, indexedMatrixVNAIncl i x⟫_ℂ := (inner_indexedMatrixVNAIncl_right i x (U y α)).symm
      _ = ⟪U y, piInftyVNAIncl α (indexedMatrixVNAIncl i x)⟫_ℂ :=
          (inner_piInftyVNAIncl_right α (indexedMatrixVNAIncl i x) (U y)).symm
      _ = ⟪U.symm (U y), U.symm (piInftyVNAIncl α (indexedMatrixVNAIncl i x))⟫_ℂ :=
          (U.symm.inner_map_map _ _).symm
      _ = ⟪y, (v α i : H →L[ℂ] H) x.1⟫_ℂ := by
          rw [U.symm_apply_apply, blockUnitary_symm_incl]
      _ = ⟪(star (v α i) : M).1 y, x.1⟫_ℂ := by
          change ⟪y, (v α i : H →L[ℂ] H) x.1⟫_ℂ = ⟪(star (v α i : H →L[ℂ] H)) y, x.1⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪(⟨(star (v α i) : M).1 y, hmem⟩ :
          cornerSubspace (e α (i₀ α) : H →L[ℂ] H)), x⟫_ℂ := rfl
  exact congrArg Subtype.val hEq

private lemma mem_piInfty_indexedMatrix_of_mem
    (hz_central : ∀ α, IsCentralProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (hv_right : ∀ α i, v α i * e α (i₀ α) = v α i)
    (U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) 2) 2)
    (hU_symm : ∀ (α : Γ) (i : I α) (x : cornerSubspace (e α (i₀ α) : H →L[ℂ] H)),
      U.symm (piInftyVNAIncl α (indexedMatrixVNAIncl i x)) = (v α i : H →L[ℂ] H) x.1)
    (hU_val : ∀ (y : H) (α : Γ) (i : I α),
      ((U y α i : cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) : H) = (star (v α i) : M).1 y)
    {T : H →L[ℂ] H} (hT : T ∈ M) :
    U.conjStarAlgEquiv T ∈
      piInftyVNA (fun α ↦ indexedMatrixVNA (I α)
        (cornerVonNeumannAlgebra M (e α (i₀ α)).2 (isStarProjection_coe (he_proj α (i₀ α))))) := by
  classical
  let hz_proj := fun α ↦ (hz_central α).1
  have hentry {α₁ α₂ : Γ} {i₁ : I α₁} {i₂ : I α₂}
      (x : cornerSubspace (e α₂ (i₀ α₂) : H →L[ℂ] H)) :
      ((piInftyVNAEntry (U.conjStarAlgEquiv T) α₁ α₂ (indexedMatrixVNAIncl i₂ x)) i₁ : H) =
        ((star (v α₁ i₁) : M).1 * T * (v α₂ i₂ : M).1) x.1 := by
    rw [piInftyVNAEntry_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      hU_symm, hU_val]
    rfl
  rw [mem_piInftyVNA_iff]
  refine ⟨fun α₁ α₂ hα₁₂ ↦ ?_, fun α ↦ ?_⟩
  · refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun i₂ ↦ ?_
    ext x i₁
    change ((piInftyVNAEntry (U.conjStarAlgEquiv T) α₁ α₂ (indexedMatrixVNAIncl i₂ x)) i₁ : H) = 0
    rw [hentry]
    have hstar_z : star (v α₁ i₁) * z α₁ = star (v α₁ i₁) := by
      have hstar_e : star (v α₁ i₁) * e α₁ i₁ = star (v α₁ i₁) := by
        simpa [star_mul, (he_proj α₁ i₁).isSelfAdjoint.star_eq] using
          congrArg star (hv_left α₁ i₁)
      calc star (v α₁ i₁) * z α₁ = (star (v α₁ i₁) * e α₁ i₁) * z α₁ := by rw [hstar_e]
        _ = star (v α₁ i₁) * (e α₁ i₁ * z α₁) := by simp only [mul_assoc]
        _ = star (v α₁ i₁) := by rw [(projLe_iff _ _).mp (he_le α₁ i₁), hstar_e]
    have hz_v : z α₂ * v α₂ i₂ = v α₂ i₂ := by
      have hze : z α₂ * e α₂ i₂ = e α₂ i₂ :=
        (projLe_iff_mul_left (he_proj α₂ i₂) (hz_proj α₂)).mp (he_le α₂ i₂)
      calc z α₂ * v α₂ i₂ = z α₂ * (e α₂ i₂ * v α₂ i₂) := by rw [hv_left]
        _ = (z α₂ * e α₂ i₂) * v α₂ i₂ := by simp only [mul_assoc]
        _ = e α₂ i₂ * v α₂ i₂ := by rw [hze]
        _ = v α₂ i₂ := hv_left α₂ i₂
    have hprod : star (v α₁ i₁) * ⟨T, hT⟩ * v α₂ i₂ = 0 := by
      calc star (v α₁ i₁) * ⟨T, hT⟩ * v α₂ i₂
          = (star (v α₁ i₁) * z α₁) * ⟨T, hT⟩ * (z α₂ * v α₂ i₂) := by rw [hstar_z, hz_v]
        _ = star (v α₁ i₁) * ((z α₁ * ⟨T, hT⟩) * z α₂) * v α₂ i₂ := by simp only [mul_assoc]
        _ = star (v α₁ i₁) * ((⟨T, hT⟩ * z α₁) * z α₂) * v α₂ i₂ := by
            rw [(hz_central α₁).2 ⟨T, hT⟩]
        _ = star (v α₁ i₁) * (⟨T, hT⟩ * (z α₁ * z α₂)) * v α₂ i₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hz_orth α₁ α₂ hα₁₂, mul_zero, mul_zero, zero_mul]
    rw [show (star (v α₁ i₁) : M).1 * T * (v α₂ i₂ : M).1 = 0 from congrArg Subtype.val hprod,
      zero_apply]
  · rw [mem_indexedMatrixVNA_iff]
    intro i₁ i₂
    have hentry_eq :
        indexedMatrixVNAEntry (piInftyVNAEntry (U.conjStarAlgEquiv T) α α) i₁ i₂ =
          compressOp (e α (i₀ α) : H →L[ℂ] H)
            ((star (v α i₁) : M).1 * T * (v α i₂ : M).1) := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      rw [indexedMatrixVNAEntry_apply, hentry, compressOp_apply,
        ← Submodule.starProjection_apply,
        starProjection_cornerSubspace_eq (isStarProjection_coe (he_proj α (i₀ α)))]
      have hev : e α (i₀ α) * star (v α i₁) = star (v α i₁) := by
        simpa [star_mul, (he_proj α (i₀ α)).isSelfAdjoint.star_eq] using
          congrArg star (hv_right α i₁)
      have hev' : ((e α (i₀ α) : M).1 * (star (v α i₁) : M).1) = (star (v α i₁) : M).1 :=
        congrArg Subtype.val hev
      change _ = (e α (i₀ α) : H →L[ℂ] H) (((star (v α i₁) : M).1 * T * (v α i₂ : M).1) x.1)
      rw [← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc, hev']
    rw [hentry_eq]
    exact compressOp_mem_cornerVonNeumannAlgebra (e α (i₀ α)).2
      (isStarProjection_coe (he_proj α (i₀ α))) (mul_mem (mul_mem (star (v α i₁)).2 hT) (v α i₂).2)

private lemma mem_commutant_indexedMatrixVNA_of_entries_eq_compress
    {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {J : Type u} (A' : VonNeumannAlgebra H')
    {T S_op : lp (fun _ : J ↦ H') 2 →L[ℂ] lp (fun _ : J ↦ H') 2}
    {C : H' →L[ℂ] H'} (hC : C ∈ A'.commutant)
    (hS_eq : S_op = lp.ampliation J 2 C)
    (hTS : T = S_op) :
    T ∈ (indexedMatrixVNA J A').commutant := by
  rw [hTS, hS_eq, mem_commutant_iff]
  intro X hX
  exact (commute_indexedMatrixVNA_ampliation_iff X C).mpr fun i₁ i₂ ↦
    mem_commutant_iff.mp hC _ ((mem_indexedMatrixVNA_iff.mp hX) i₁ i₂)

private lemma ext_indexedMatrixVNAEntry_ampliation
    {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {J : Type u} (T : lp (fun _ : J ↦ H') 2 →L[ℂ] lp (fun _ : J ↦ H') 2) (C : H' →L[ℂ] H')
    (hdiag : ∀ i : J, indexedMatrixVNAEntry T i i = C)
    (hoff : ∀ i j : J, i ≠ j → indexedMatrixVNAEntry T i j = 0) :
    T = lp.ampliation J 2 C := by
  classical
  refine ext_indexedMatrixVNAEntry fun i₁ i₂ ↦ ?_
  rw [indexedMatrixVNAEntry_ampliation]
  by_cases hij : i₁ = i₂
  · subst hij; simp [hdiag i₁]
  · simp [hij, hoff i₁ i₂ hij]

private lemma mem_of_mem_piInfty_indexedMatrix
    (hz_proj : ∀ α, IsStarProjection (z α))
    (hz_orth : ∀ α β, α ≠ β → z α * z β = 0)
    (he_proj : ∀ α i, IsStarProjection (e α i))
    (he_le : ∀ α i, ProjLe (e α i) (z α))
    (he_orth : ∀ α i j, i ≠ j → e α i * e α j = 0)
    (hv_init : ∀ α i, star (v α i) * v α i = e α (i₀ α))
    (hv_left : ∀ α i, e α i * v α i = v α i)
    (U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) 2) 2)
    (hU_symm : ∀ (α : Γ) (i : I α) (x : cornerSubspace (e α (i₀ α) : H →L[ℂ] H)),
      U.symm (piInftyVNAIncl α (indexedMatrixVNAIncl i x)) = (v α i : H →L[ℂ] H) x.1)
    (hU_val : ∀ (y : H) (α : Γ) (i : I α),
      ((U y α i : cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) : H) = (star (v α i) : M).1 y)
    {T : H →L[ℂ] H}
    (hT : U.conjStarAlgEquiv T ∈
      piInftyVNA (fun α ↦ indexedMatrixVNA (I α)
        (cornerVonNeumannAlgebra M (e α (i₀ α)).2 (isStarProjection_coe (he_proj α (i₀ α)))))) :
    T ∈ M := by
  classical
  let A (α : Γ) :=
    cornerVonNeumannAlgebra M (e α (i₀ α)).2 (isStarProjection_coe (he_proj α (i₀ α)))
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro B hB
  have hB_diag : U.conjStarAlgEquiv B ∈
      piInftyVNA (fun α ↦ (indexedMatrixVNA (I α) (A α)).commutant) := by
    have hentry {α₁ α₂ : Γ} {i₁ : I α₁} {i₂ : I α₂}
        (x : cornerSubspace (e α₂ (i₀ α₂) : H →L[ℂ] H)) :
        ((piInftyVNAEntry (U.conjStarAlgEquiv B) α₁ α₂ (indexedMatrixVNAIncl i₂ x)) i₁ : H) =
          ((star (v α₁ i₁) : M).1 * (v α₂ i₂ : M).1 * B) x.1 := by
      rw [piInftyVNAEntry_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        hU_symm, hU_val]
      have hBv := (mem_commutant_iff.mp hB (v α₂ i₂).1 (v α₂ i₂).2).symm
      change (star (v α₁ i₁) : M).1 (B ((v α₂ i₂ : M).1 x.1)) = _
      calc (star (v α₁ i₁) : M).1 (B ((v α₂ i₂ : M).1 x.1))
          = (star (v α₁ i₁) : M).1 ((B * (v α₂ i₂ : M).1) x.1) := by rw [mul_apply_eq_comp]
        _ = (star (v α₁ i₁) : M).1 (((v α₂ i₂ : M).1 * B) x.1) := by rw [hBv]
        _ = ((star (v α₁ i₁) : M).1 * (v α₂ i₂ : M).1 * B) x.1 := by
            simp only [mul_apply_eq_comp]
    rw [mem_piInftyVNA_iff]
    refine ⟨fun α₁ α₂ hα₁₂ ↦ ?_, fun α ↦ ?_⟩
    · refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun i₂ ↦ ?_
      ext x i₁
      change ((piInftyVNAEntry (U.conjStarAlgEquiv B) α₁ α₂ (indexedMatrixVNAIncl i₂ x)) i₁ : H) = 0
      have h0 : (star (v α₁ i₁) : M).1 * (v α₂ i₂ : M).1 = 0 := by
        change ((star (v α₁ i₁) * v α₂ i₂ : M) : H →L[ℂ] H) = 0
        rw [blockStarMul_eq_zero z I e v hz_proj hz_orth he_proj he_le he_orth hv_left
          (p₁ := ⟨α₁, i₁⟩) (p₂ := ⟨α₂, i₂⟩) (fun h ↦ hα₁₂ (congrArg Sigma.fst h))]
        rfl
      rw [hentry, h0, zero_mul, zero_apply]
    · have hamp : piInftyVNAEntry (U.conjStarAlgEquiv B) α α =
          lp.ampliation (I α) 2 (compressOp (e α (i₀ α) : H →L[ℂ] H) B) := by
        refine ext_indexedMatrixVNAEntry_ampliation _ _ (fun i₁ ↦ ?_) (fun i₁ i₂ hij ↦ ?_)
        · refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
          rw [indexedMatrixVNAEntry_apply, hentry, compressOp_apply,
            ← Submodule.starProjection_apply,
            starProjection_cornerSubspace_eq (isStarProjection_coe (he_proj α (i₀ α)))]
          have hvv : (star (v α i₁) : M).1 * (v α i₁ : M).1 = (e α (i₀ α) : H →L[ℂ] H) :=
            congrArg Subtype.val (hv_init α i₁)
          change ((star (v α i₁) : M).1 * (v α i₁ : M).1 * B) x.1 =
            (e α (i₀ α) : H →L[ℂ] H) (B x.1)
          rw [hvv]
          rfl
        · refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
          have h0 : (star (v α i₁) : M).1 * (v α i₂ : M).1 = 0 := by
            change ((star (v α i₁) * v α i₂ : M) : H →L[ℂ] H) = 0
            rw [blockStarMul_eq_zero z I e v hz_proj hz_orth he_proj he_le he_orth hv_left
              (p₁ := ⟨α, i₁⟩) (p₂ := ⟨α, i₂⟩) (fun h ↦ hij (eq_of_heq (Sigma.ext_iff.mp h).2))]
            rfl
          rw [indexedMatrixVNAEntry_apply, hentry, h0, zero_mul, zero_apply]
          rfl
      exact mem_commutant_indexedMatrixVNA_of_entries_eq_compress (A α)
        (compressOp_mem_commutant_corner (e α (i₀ α)).2 (isStarProjection_coe (he_proj α (i₀ α)))
          hB)
        rfl hamp
  let Tm : piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α)) := ⟨U.conjStarAlgEquiv T, hT⟩
  let Bm : piInftyVNA (fun α ↦ (indexedMatrixVNA (I α) (A α)).commutant) :=
    ⟨U.conjStarAlgEquiv B, hB_diag⟩
  have hTm_eq := piInftyVNADiag_eq_self Tm
  have hBm_eq := piInftyVNADiag_eq_self Bm
  have hT_diag (ξ) (α : Γ) :
      U.conjStarAlgEquiv T ξ α = piInftyVNAEntry (U.conjStarAlgEquiv T) α α (ξ α) :=
    ((congrArg (fun S : piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α)) ↦ S.1 ξ α)
      hTm_eq).symm).trans (piInftyVNA_diag_apply _ _ ξ α)
  have hB_diag_apply (ξ) (α : Γ) :
      U.conjStarAlgEquiv B ξ α = piInftyVNAEntry (U.conjStarAlgEquiv B) α α (ξ α) :=
    ((congrArg (fun S : piInftyVNA (fun α ↦ (indexedMatrixVNA (I α) (A α)).commutant) ↦ S.1 ξ α)
      hBm_eq).symm).trans (piInftyVNA_diag_apply _ _ ξ α)
  have hcommU : U.conjStarAlgEquiv B * U.conjStarAlgEquiv T =
      U.conjStarAlgEquiv T * U.conjStarAlgEquiv B := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply lp.ext
    funext α
    have hBmem : piInftyVNAEntry (U.conjStarAlgEquiv B) α α ∈
        (indexedMatrixVNA (I α) (A α)).commutant := (mem_piInftyVNA_iff.mp hB_diag).2 α
    have hTmem : piInftyVNAEntry (U.conjStarAlgEquiv T) α α ∈
        indexedMatrixVNA (I α) (A α) := (mem_piInftyVNA_iff.mp hT).2 α
    have hmul : piInftyVNAEntry (U.conjStarAlgEquiv B) α α *
          piInftyVNAEntry (U.conjStarAlgEquiv T) α α =
        piInftyVNAEntry (U.conjStarAlgEquiv T) α α *
          piInftyVNAEntry (U.conjStarAlgEquiv B) α α :=
      (mem_commutant_iff.mp hBmem (piInftyVNAEntry (U.conjStarAlgEquiv T) α α) hTmem).symm
    have happ : piInftyVNAEntry (U.conjStarAlgEquiv B) α α
          (piInftyVNAEntry (U.conjStarAlgEquiv T) α α (ξ α)) =
        piInftyVNAEntry (U.conjStarAlgEquiv T) α α
          (piInftyVNAEntry (U.conjStarAlgEquiv B) α α (ξ α)) :=
      congrArg (fun F : lp (fun _ : I α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) 2 →L[ℂ]
          lp (fun _ : I α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)) 2 ↦ F (ξ α)) hmul
    calc (U.conjStarAlgEquiv B * U.conjStarAlgEquiv T) ξ α
        = U.conjStarAlgEquiv B (U.conjStarAlgEquiv T ξ) α := rfl
      _ = piInftyVNAEntry (U.conjStarAlgEquiv B) α α (U.conjStarAlgEquiv T ξ α) :=
          hB_diag_apply (U.conjStarAlgEquiv T ξ) α
      _ = piInftyVNAEntry (U.conjStarAlgEquiv B) α α
            (piInftyVNAEntry (U.conjStarAlgEquiv T) α α (ξ α)) :=
          congrArg _ (hT_diag ξ α)
      _ = piInftyVNAEntry (U.conjStarAlgEquiv T) α α
            (piInftyVNAEntry (U.conjStarAlgEquiv B) α α (ξ α)) := happ
      _ = piInftyVNAEntry (U.conjStarAlgEquiv T) α α (U.conjStarAlgEquiv B ξ α) :=
          congrArg _ (hB_diag_apply ξ α).symm
      _ = U.conjStarAlgEquiv T (U.conjStarAlgEquiv B ξ) α :=
          (hT_diag (U.conjStarAlgEquiv B ξ) α).symm
      _ = (U.conjStarAlgEquiv T * U.conjStarAlgEquiv B) ξ α := rfl
  have hback := congrArg U.conjStarAlgEquiv.symm hcommU
  simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using hback

end BlockSystem

end BlockUnitaryDecomposition

/-! ### Takesaki Type I Decomposition Theorem -/

section ClassificationTheorem

/-- **Takesaki's Type $\mathrm{I}$ Structure Theorem (forward direction):** every Type
$\mathrm{I}$ concrete von Neumann algebra on `H` is unitarily equivalent to an
$\ell^\infty$-direct sum of arbitrary-index matrix amplifications of nontrivial commutative von
Neumann algebras on nontrivial Hilbert spaces. -/
theorem exists_unitaryEquiv_piInftyVNA_indexedMatrixVNA_of_isTypeI
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsTypeI) :
    ∃ (Γ : Type u) (I : Γ → Type u) (K : Γ → Type u)
      (_ : ∀ α, NormedAddCommGroup (K α)) (_ : ∀ α, InnerProductSpace ℂ (K α))
      (_ : ∀ α, CompleteSpace (K α)) (A : ∀ α, VonNeumannAlgebra (K α))
      (U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2),
      (∀ α, Nonempty (I α)) ∧
      (∀ α, Nontrivial (K α)) ∧
      (∀ α, Nontrivial (A α)) ∧
      (∀ α (x y : A α), x * y = y * x) ∧
      (∀ T : H →L[ℂ] H, T ∈ M ↔
        U.conjStarAlgEquiv T ∈ piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α))) := by
  classical
  obtain ⟨Z, hZ_decomp, hZ_orth, hZ_sum⟩ := exists_central_orthogonal_abelian_partition hM
  let Γ : Type u := ↑Z
  let z : Γ → M := fun α ↦ α.1
  have hz_c (α : Γ) : IsCentralProjection (z α) := (hZ_decomp α.1 α.2).1
  have hz_proj (α : Γ) : IsStarProjection (z α) := (hz_c α).1
  have hz_orth (α β : Γ) (hαβ : α ≠ β) : z α * z β = 0 :=
    hZ_orth α.2 β.2 (Subtype.coe_ne_coe.mpr hαβ)
  let I : Γ → Type u := fun α ↦ (hZ_decomp α.1 α.2).2.2.choose
  have hI (α : Γ) : Nonempty (I α) := (hZ_decomp α.1 α.2).2.2.choose_spec.choose
  let e : ∀ α : Γ, I α → M := fun α ↦ (hZ_decomp α.1 α.2).2.2.choose_spec.choose_spec.choose
  have he_spec (α : Γ) :=
    (hZ_decomp α.1 α.2).2.2.choose_spec.choose_spec.choose_spec
  have he_ne (α : Γ) (i : I α) : e α i ≠ 0 := ((he_spec α).1 i).1
  have he_ab (α : Γ) (i : I α) : IsAbelianProjection (e α i) := ((he_spec α).1 i).2.1
  have he_proj (α : Γ) (i : I α) : IsStarProjection (e α i) := (he_ab α i).1
  have he_le (α : Γ) (i : I α) : ProjLe (e α i) (z α) := ((he_spec α).1 i).2.2
  have he_orth (α : Γ) (i j : I α) (hij : i ≠ j) : e α i * e α j = 0 := (he_spec α).2.1 i j hij
  have he_equiv (α : Γ) (i j : I α) : StarProjection.MurrayVonNeumannEquiv (e α i) (e α j) :=
    (he_spec α).2.2.1 i j
  have he_sum (α : Γ) (x : H) :
      HasSum (fun i : I α ↦ (e α i : H →L[ℂ] H) x) ((z α : H →L[ℂ] H) x) :=
    (he_spec α).2.2.2 x
  let i₀ : ∀ α : Γ, I α := fun α ↦ (hI α).some
  let v : ∀ α : Γ, I α → M := fun α i ↦
    if i = i₀ α then e α (i₀ α) else (he_equiv α (i₀ α) i).normalizedWitness
  have hv_init (α : Γ) (i : I α) : star (v α i) * v α i = e α (i₀ α) := by
    dsimp only [v]
    split_ifs with h
    · rw [(he_proj α (i₀ α)).isSelfAdjoint.star_eq, (he_proj α (i₀ α)).isIdempotentElem.eq]
    · exact (he_equiv α (i₀ α) i).star_normalizedWitness_mul_self
        (he_proj α (i₀ α)) (he_proj α i)
  have hv_fin (α : Γ) (i : I α) : v α i * star (v α i) = e α i := by
    dsimp only [v]
    split_ifs with h
    · subst h
      rw [(he_proj α (i₀ α)).isSelfAdjoint.star_eq, (he_proj α (i₀ α)).isIdempotentElem.eq]
    · exact (he_equiv α (i₀ α) i).normalizedWitness_mul_star_self
        (he_proj α (i₀ α)) (he_proj α i)
  have hv_left (α : Γ) (i : I α) : e α i * v α i = v α i := by
    dsimp only [v]
    split_ifs with h
    · subst h; exact (he_proj α (i₀ α)).isIdempotentElem.eq
    · exact (he_equiv α (i₀ α) i).left_mul_normalizedWitness (he_proj α i)
  have hv_right (α : Γ) (i : I α) : v α i * e α (i₀ α) = v α i := by
    dsimp only [v]
    split_ifs with h
    · exact (he_proj α (i₀ α)).isIdempotentElem.eq
    · exact (he_equiv α (i₀ α) i).normalizedWitness_mul_right (he_proj α (i₀ α))
  let K : Γ → Type u := fun α ↦ cornerSubspace (e α (i₀ α) : H →L[ℂ] H)
  let A : ∀ α : Γ, VonNeumannAlgebra (K α) := fun α ↦
    cornerVonNeumannAlgebra M (e α (i₀ α)).2 (isStarProjection_coe (he_proj α (i₀ α)))
  obtain ⟨U, hU_symm, hU_val⟩ :
      ∃ U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2,
        (∀ (α : Γ) (i : I α) (x : K α),
          U.symm (piInftyVNAIncl α (indexedMatrixVNAIncl i x)) = (v α i : H →L[ℂ] H) x.1) ∧
        (∀ (y : H) (α : Γ) (i : I α), ((U y α i : K α) : H) = (star (v α i) : M).1 y) :=
    ⟨blockUnitary z I i₀ e v hz_proj hz_orth hZ_sum he_proj he_le he_orth he_sum
        hv_init hv_fin hv_left hv_right,
      blockUnitary_symm_incl z I i₀ e v hz_proj hz_orth hZ_sum he_proj he_le he_orth he_sum
        hv_init hv_fin hv_left hv_right,
      blockUnitary_apply_val z I i₀ e v hz_proj hz_orth hZ_sum he_proj he_le he_orth he_sum
        hv_init hv_fin hv_left hv_right⟩
  refine ⟨Γ, I, K, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    A, U, hI,
    fun α ↦ cornerSubspace_nontrivial (he_proj α (i₀ α)) (he_ne α (i₀ α)),
    fun α ↦ cornerVonNeumannAlgebra_nontrivial (he_proj α (i₀ α)) (he_ne α (i₀ α)),
    fun α x y ↦ abelian_corner_mul_comm (he_ab α (i₀ α)) x y,
    fun T ↦ ⟨fun hTM ↦ mem_piInfty_indexedMatrix_of_mem z I i₀ e v hz_c hz_orth he_proj
      he_le hv_left hv_right U hU_symm hU_val hTM,
      fun hTU ↦ mem_of_mem_piInfty_indexedMatrix z I i₀ e v hz_proj hz_orth he_proj
      he_le he_orth hv_init hv_left U hU_symm hU_val hTU⟩⟩

/-- **Takesaki's Type $\mathrm{I}$ Structure Theorem:** a concrete von Neumann algebra `M` on `H`
has Murray–von Neumann Type $\mathrm{I}$ if and only if it is unitarily equivalent to an
$\ell^\infty$-direct sum of arbitrary-index matrix amplifications of nontrivial commutative von
Neumann algebras on nontrivial complex Hilbert spaces. -/
theorem isTypeI_iff_unitaryEquiv_piInftyVNA_indexedMatrixVNA
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    M.IsTypeI ↔
      ∃ (Γ : Type u) (I : Γ → Type u) (K : Γ → Type u)
        (_ : ∀ α, NormedAddCommGroup (K α)) (_ : ∀ α, InnerProductSpace ℂ (K α))
        (_ : ∀ α, CompleteSpace (K α)) (A : ∀ α, VonNeumannAlgebra (K α))
        (U : H ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2),
        (∀ α, Nonempty (I α)) ∧
        (∀ α, Nontrivial (K α)) ∧
        (∀ α, Nontrivial (A α)) ∧
        (∀ α (x y : A α), x * y = y * x) ∧
        (∀ T : H →L[ℂ] H, T ∈ M ↔
          U.conjStarAlgEquiv T ∈ piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α))) := by
  constructor
  · exact exists_unitaryEquiv_piInftyVNA_indexedMatrixVNA_of_isTypeI
  · rintro ⟨Γ, I, K, inst1, inst2, inst3, A, U, -, -, -, hcomm, hMN⟩
    exact @isTypeI_of_unitaryEquiv_piInftyVNA_indexedMatrixVNA H _ _ _ Γ I K inst1 inst2 inst3
      M A U hcomm hMN

end ClassificationTheorem

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Multi-block Type $\mathrm{I}$ non-vacuity and sharpness witness: taking $\Gamma = \mathrm{Bool}$
with block sizes $1$ and $2$, Hilbert fiber $\mathbb{C}^2$, and commutative bases
`diagVonNeumannAlgebra` (not a factor) and `⊥` yields a concrete Type $\mathrm{I}$ von Neumann
algebra that is neither a factor nor commutative, with nontrivial fibers and bases. -/
theorem isTypeI_twoBlockMixedMatrixVNA_witness :
    let I : Bool → Type := fun b ↦ cond b (Fin 2) (Fin 1)
    let K := EuclideanSpace ℂ (Fin 2)
    let A : Bool → VonNeumannAlgebra K := fun b ↦
      match b with
      | false => diagVonNeumannAlgebra
      | true => (⊥ : VonNeumannAlgebra K)
    let M : VonNeumannAlgebra (lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2) :=
      piInftyVNA (fun b ↦ indexedMatrixVNA (I b) (A b))
    M.IsTypeI ∧
      (∀ b, Nonempty (I b) ∧ Nontrivial K ∧ Nontrivial (A b) ∧
        ∀ x y : A b, x * y = y * x) ∧
      ¬ (A false).IsFactor ∧ ¬ M.IsFactor ∧ ¬ ∀ x y : M, x * y = y * x := by
  let I : Bool → Type := fun b ↦ cond b (Fin 2) (Fin 1)
  let K := EuclideanSpace ℂ (Fin 2)
  let A : Bool → VonNeumannAlgebra K := fun b ↦
    match b with
    | false => diagVonNeumannAlgebra
    | true => (⊥ : VonNeumannAlgebra K)
  let M : VonNeumannAlgebra (lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2) :=
    piInftyVNA (fun b ↦ indexedMatrixVNA (I b) (A b))
  have hcomm : ∀ (b : Bool) (x y : A b), x * y = y * x := by
    rintro (_ | _) x y
    · exact Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)
    · obtain ⟨cx, hcx⟩ := mem_bot.mp x.2
      obtain ⟨cy, hcy⟩ := mem_bot.mp y.2
      exact Subtype.ext (by
        change x.1 * y.1 = y.1 * x.1
        rw [← hcx, ← hcy, ← map_mul, ← map_mul, mul_comm])
  have hTypeI : M.IsTypeI := isTypeI_of_unitaryEquiv_piInftyVNA_indexedMatrixVNA M A
    (LinearIsometryEquiv.refl ℂ _) hcomm (fun _ ↦ Iff.rfl)
  have hntA : ∀ b, Nontrivial (A b) := fun b ↦
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := K →L[ℂ] K) (congrArg Subtype.val h01)⟩⟩
  have hnotFacA : ¬ (A false).IsFactor := not_isFactor_diagVonNeumannAlgebra
  have hnotFacM : ¬ M.IsFactor := by
    rw [isFactor_iff]
    intro hbot
    let fP0 : ∀ b : Bool, indexedMatrixVNA (I b) (A b) := fun b ↦
      match b with
      | false => 1
      | true => 0
    let P0 : M := piInftyVNADiag fP0 (C := 1) fun b ↦ by
      cases b
      · exact ContinuousLinearMap.norm_id_le
      · simp [fP0]
    have hP0_cent : (P0 : _ →L[ℂ] _) ∈ M.center := by
      rw [center_def, mem_inf]
      refine ⟨P0.2, mem_commutant_iff.mpr fun S hS ↦ ?_⟩
      let Sm : M := ⟨S, hS⟩
      have hSm := piInftyVNADiag_eq_self Sm
      have hP0 := piInftyVNADiag_eq_self P0
      apply ContinuousLinearMap.ext
      intro ξ
      apply lp.ext
      funext b
      have hS_app (η) : S η b = piInftyVNAEntry S b b (η b) :=
        (congrArg (fun R : M ↦ R.1 η b) hSm).symm.trans (piInftyVNA_diag_apply _ _ η b)
      have hP_app (η) : P0.1 η b = piInftyVNAEntry P0.1 b b (η b) :=
        (congrArg (fun R : M ↦ R.1 η b) hP0).symm.trans (piInftyVNA_diag_apply _ _ η b)
      change S (P0.1 ξ) b = P0.1 (S ξ) b
      rw [hS_app, hP_app, hP_app, hS_app]
      cases b
      · have hPf : piInftyVNAEntry P0.1 false false = 1 :=
          (piInftyVNA_diag_entry fP0 _ false).trans rfl
        simp only [hPf, one_apply_eq_self]
      · have hPt : piInftyVNAEntry P0.1 true true = 0 :=
          (piInftyVNA_diag_entry fP0 _ true).trans rfl
        simp only [hPt, zero_apply, map_zero]
    have hmem_bot : (P0 : _ →L[ℂ] _) ∈
        (⊥ : VonNeumannAlgebra (lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2)) := by
      rw [← hbot]; exact hP0_cent
    obtain ⟨c, hc⟩ := mem_bot.mp hmem_bot
    let iF0 : I false := (0 : Fin 1)
    let iT0 : I true := (0 : Fin 2)
    let v0 : K := EuclideanSpace.single 0 (1 : ℂ)
    have h0 := congrArg (fun R :
        lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 →L[ℂ]
          lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 ↦
      (piInftyVNAEntry R false false (indexedMatrixVNAIncl iF0 v0) iF0).ofLp 0) hc
    have h1 := congrArg (fun R :
        lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 →L[ℂ]
          lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 ↦
      (piInftyVNAEntry R true true (indexedMatrixVNAIncl iT0 v0) iT0).ofLp 0) hc
    have hP0_false : piInftyVNAEntry P0.1 false false = 1 :=
      (piInftyVNA_diag_entry fP0 _ false).trans rfl
    have hP0_true : piInftyVNAEntry P0.1 true true = 0 :=
      (piInftyVNA_diag_entry fP0 _ true).trans rfl
    have hv0 : v0.ofLp 0 = 1 := by simp [v0]
    have hL0 : (piInftyVNAEntry P0.1 false false (indexedMatrixVNAIncl iF0 v0) iF0).ofLp 0 = 1 := by
      rw [hP0_false, one_apply_eq_self, indexedMatrixVNAIncl_apply_self, hv0]
    have hL1 : (piInftyVNAEntry P0.1 true true (indexedMatrixVNAIncl iT0 v0) iT0).ofLp 0 = 0 := by
      rw [hP0_true, zero_apply]
      rfl
    have hR0 : (piInftyVNAEntry (algebraMap ℂ
        (lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 →L[ℂ]
          lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2) c) false false
        (indexedMatrixVNAIncl iF0 v0) iF0).ofLp 0 = c := by
      rw [Algebra.algebraMap_eq_smul_one, piInftyVNAEntry_smul, piInftyVNAEntry_one_self,
        smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply,
        indexedMatrixVNAIncl_apply_self]
      change c * v0.ofLp 0 = c
      rw [hv0, mul_one]
    have hR1 : (piInftyVNAEntry (algebraMap ℂ
        (lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2 →L[ℂ]
          lp (fun b : Bool ↦ lp (fun _ : I b ↦ K) 2) 2) c) true true
        (indexedMatrixVNAIncl iT0 v0) iT0).ofLp 0 = c := by
      rw [Algebra.algebraMap_eq_smul_one, piInftyVNAEntry_smul, piInftyVNAEntry_one_self,
        smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply,
        indexedMatrixVNAIncl_apply_self]
      change c * v0.ofLp 0 = c
      rw [hv0, mul_one]
    rw [hL0, hR0] at h0
    rw [hL1, hR1] at h1
    exact one_ne_zero (h0.symm.trans h1)
  have hnotCommM : ¬ ∀ x y : M, x * y = y * x := by
    classical
    intro hMcomm
    let iT0 : Fin 2 := 0
    let iT1 : Fin 2 := 1
    let e₀₁ : indexedMatrixVNA (I true) (A true) :=
      ⟨indexedMatrixVNAUnit (I := Fin 2) (K := K) iT0 iT1,
        indexedMatrixVNAUnit_mem_indexedMatrixVNA (I := Fin 2) (A true) iT0 iT1⟩
    let e₁₀ : indexedMatrixVNA (I true) (A true) :=
      ⟨indexedMatrixVNAUnit (I := Fin 2) (K := K) iT1 iT0,
        indexedMatrixVNAUnit_mem_indexedMatrixVNA (I := Fin 2) (A true) iT1 iT0⟩
    let fE01 : ∀ b : Bool, indexedMatrixVNA (I b) (A b) := fun b ↦
      match b with | false => 0 | true => e₀₁
    let fE10 : ∀ b : Bool, indexedMatrixVNA (I b) (A b) := fun b ↦
      match b with | false => 0 | true => e₁₀
    let E₀₁ : M := piInftyVNADiag fE01 (C := ‖e₀₁‖) fun b ↦ by cases b <;> simp [fE01]
    let E₁₀ : M := piInftyVNADiag fE10 (C := ‖e₁₀‖) fun b ↦ by cases b <;> simp [fE10]
    let x0 : lp (fun _ : Fin 2 ↦ K) 2 := indexedMatrixVNAIncl iT0 (EuclideanSpace.single 0 (1 : ℂ))
    have hE_comm := congrArg (fun R : M ↦ (R.1 (piInftyVNAIncl true x0) true iT0).ofLp 0)
      (hMcomm E₀₁ E₁₀)
    have hL : ((E₀₁ * E₁₀).1 (piInftyVNAIncl true x0) true iT0).ofLp 0 = 1 := by
      have happ : (E₀₁ * E₁₀).1 (piInftyVNAIncl true x0) true =
          (indexedMatrixVNAUnit (I := Fin 2) (K := K) iT0 iT1 *
            indexedMatrixVNAUnit (I := Fin 2) (K := K) iT1 iT0) x0 := by
        change E₀₁.1 (E₁₀.1 (piInftyVNAIncl true x0)) true = _
        rw [piInftyVNA_diag_apply, piInftyVNA_diag_apply, ← piInftyVNACoord_apply true,
          piInftyVNACoord_piInftyVNAIncl_self]
        rfl
      rw [happ, indexedMatrixVNAUnit_mul]
      simp only [↓reduceIte, indexedMatrixVNAUnit_apply, indexedMatrixVNAIncl_apply_self]
      change (x0 iT0).ofLp 0 = 1
      simp [x0]
    have hR : ((E₁₀ * E₀₁).1 (piInftyVNAIncl true x0) true iT0).ofLp 0 = 0 := by
      have happ : (E₁₀ * E₀₁).1 (piInftyVNAIncl true x0) true =
          (indexedMatrixVNAUnit (I := Fin 2) (K := K) iT1 iT0 *
            indexedMatrixVNAUnit (I := Fin 2) (K := K) iT0 iT1) x0 := by
        change E₁₀.1 (E₀₁.1 (piInftyVNAIncl true x0)) true = _
        rw [piInftyVNA_diag_apply, piInftyVNA_diag_apply, ← piInftyVNACoord_apply true,
          piInftyVNACoord_piInftyVNAIncl_self]
        rfl
      have hne : iT1 ≠ iT0 := by decide
      rw [happ, indexedMatrixVNAUnit_mul]
      simp only [↓reduceIte, indexedMatrixVNAUnit_apply, indexedMatrixVNAIncl_apply_ne hne.symm]
      rfl
    rw [hL, hR] at hE_comm
    exact one_ne_zero hE_comm
  exact ⟨hTypeI, fun b ↦
      ⟨by cases b with | false => exact ⟨(0 : Fin 1)⟩ | true => exact ⟨(0 : Fin 2)⟩,
        inferInstance, hntA b, hcomm b⟩,
    hnotFacA, hnotFacM, hnotCommM⟩

/-- Concrete decomposition witness on `diagVonNeumannAlgebra`: the diagonal algebra on
$\mathbb{C}^2$ is a non-factor commutative Type $\mathrm{I}$ von Neumann algebra and therefore
admits an explicit block-matrix $\ell^\infty$-direct-sum decomposition. -/
theorem exists_unitaryEquiv_diagVonNeumannAlgebra :
    ∃ (Γ : Type) (I : Γ → Type) (K : Γ → Type)
      (_ : ∀ α, NormedAddCommGroup (K α)) (_ : ∀ α, InnerProductSpace ℂ (K α))
      (_ : ∀ α, CompleteSpace (K α)) (A : ∀ α, VonNeumannAlgebra (K α))
      (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2),
      (∀ α, Nonempty (I α)) ∧
      (∀ α, Nontrivial (K α)) ∧
      (∀ α, Nontrivial (A α)) ∧
      (∀ α (x y : A α), x * y = y * x) ∧
      (∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        T ∈ diagVonNeumannAlgebra ↔
          U.conjStarAlgEquiv T ∈ piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α))) :=
  exists_unitaryEquiv_piInftyVNA_indexedMatrixVNA_of_isTypeI
    (isTypeI_of_mul_comm diagVonNeumannAlgebra fun x y ↦
      Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2))

end Witnesses

end VonNeumannAlgebra
