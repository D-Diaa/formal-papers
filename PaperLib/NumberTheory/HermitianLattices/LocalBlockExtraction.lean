module

public import PaperLib.NumberTheory.HermitianLattices.HyperbolicPlanes
public import PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
public import PaperLib.NumberTheory.HermitianLattices.LocalNormClasses
public import PaperLib.NumberTheory.HermitianLattices.ScaleNormIdeals
public import PaperLib.NumberTheory.HermitianLattices.UnimodularGram

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Modular Hermitian Bases and Characteristic-Free Local Block Reduction

This module develops `c`-modular Hermitian bases, finite orthogonal direct sums, characteristic-free
local rank-`1` and rank-`2` orthogonal block extraction, inductive unimodular and `c`-modular plane
reductions, and single-step minimal-scale modular block extraction over involutive discrete
valuation rings, following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441--465, §§3--4) and
G. Shimura (*Arithmetic of Quadratic Forms*, Springer, 2010, §14).

## Main declarations

* `HermitianLattices.LocalBlockExtraction.IsModularBasis`,
  `HermitianLattices.LocalBlockExtraction.IsModularBasis.exists_eq_smul_unimodular`,
  `HermitianLattices.LocalBlockExtraction.piOrthSumSesq`.
* `HermitianLattices.LocalBlockExtraction.exists_rankOne_orthCompl_splitting_of_isUnit_diag`,
  `HermitianLattices.LocalBlockExtraction.exists_binaryPlane_orthCompl_splitting_of_isUnit_pair`,
  `HermitianLattices.LocalBlockExtraction.exists_unimodular_block_splitting`,
  `HermitianLattices.LocalBlockExtraction.exists_subnormal_unimodular_plane_splitting`,
  `HermitianLattices.LocalBlockExtraction.exists_modular_plane_splitting`.
* `HermitianLattices.LocalBlockExtraction.isNondegenerate_top_iff_det_gramMatrix_ne_zero`,
  `HermitianLattices.LocalBlockExtraction.exists_dvr_minScale_orthSplit`.
-/

@[expose] public section

open scoped Matrix HermitianLattices.HyperbolicPlanes
open scoped PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open scoped HermitianLattices.LocalNormClasses HermitianLattices.ScaleNormIdeals
open scoped HermitianLattices.UnimodularGram
open PaperLib.NumberTheory.HermitianLattices

namespace HermitianLattices.LocalBlockExtraction

/-! ### 1. `c`-Modular Bases and Finite Orthogonal Direct Sums -/

section ModularBasesAndOrthSums

variable {R M M₁ M₂ ι κ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- A sesquilinear form `B` on `M` is *`c`-modular* on `b` if `B.IsSymm`, `c ≠ 0`, and
`gramMatrix b B = c • U` with `IsUnit U.det` (`\label{def:jbr-modular-basis-orthsum}`). -/
def IsModularBasis [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (c : R) (B : M →ₗ⋆[R] M →ₗ[R] R) : Prop :=
  B.IsSymm ∧ c ≠ 0 ∧ ∃ U : Matrix ι ι R, UnimodularGram.gramMatrix b B = c • U ∧ IsUnit U.det

/-- Definitional formula for `IsModularBasis` (`\label{def:jbr-modular-basis-orthsum}`). -/
theorem isModularBasis_def [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (c : R) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    IsModularBasis b c B = (B.IsSymm ∧ c ≠ 0 ∧ ∃ U : Matrix ι ι R,
      UnimodularGram.gramMatrix b B = c • U ∧ IsUnit U.det) := rfl

/-- `1`-modularity coincides with `IsUnimodularBasis` (`\label{def:jbr-modular-basis-orthsum}`). -/
@[simp]
theorem isModularBasis_one_iff [Nontrivial R] [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R} :
    IsModularBasis b 1 B ↔ UnimodularGram.IsUnimodularBasis b B := by
  rw [isModularBasis_def, UnimodularGram.isUnimodularBasis_iff]
  exact ⟨fun ⟨hs, _, U, hU, hu⟩ ↦ ⟨hs, by rwa [hU, one_smul]⟩,
    fun ⟨hs, hu⟩ ↦ ⟨hs, one_ne_zero, UnimodularGram.gramMatrix b B, (one_smul R _).symm, hu⟩⟩

/-- Isometry invariance of `IsModularBasis` (`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.of_hermitianIsometric [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b₁ : Module.Basis ι R M₁} {c : R} {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (b₂ : Module.Basis κ R M₂) (hiso : UnimodularGram.HermitianIsometric B₁ B₂)
    (h₁ : IsModularBasis b₁ c B₁) : IsModularBasis b₂ c B₂ := by
  rcases h₁ with ⟨hs₁, hc0, U, hU, hu⟩
  have hR : Nontrivial R := ⟨⟨c, 0, hc0⟩⟩
  obtain ⟨e, he⟩ := hiso
  let σ : ι ≃ κ := Fintype.equivOfCardEq <|
    @card_eq_of_linearEquiv R _ (@invariantBasisNumber_of_nontrivial_of_commRing R _ hR)
      ι κ _ _ (b₁.equivFun.symm.trans (e.trans b₂.equivFun))
  let b₁' : Module.Basis κ R M₂ := (b₁.map e).reindex σ
  have hP : IsUnit (b₁'.toMatrix b₂).det := IsUnit.of_mul_eq_one _ <| by
    rw [← Matrix.det_mul, b₁'.toMatrix_mul_toMatrix_flip b₂, Matrix.det_one]
  have hPH : IsUnit (b₁'.toMatrix b₂)ᴴ.det :=
    Matrix.det_conjTranspose (b₁'.toMatrix b₂) ▸ isUnit_star.mpr hP
  have hG₁' : UnimodularGram.gramMatrix b₁' B₂ = c • U.submatrix σ.symm σ.symm := by
    rw [UnimodularGram.gramMatrix_reindex (b₁.map e) σ B₂,
      UnimodularGram.gramMatrix_map b₁ e he, hU]
    exact Matrix.ext fun _ _ ↦ by simp
  refine ⟨(UnimodularGram.HermitianIsometric.isSymm_iff ⟨e, he⟩).mp hs₁, hc0,
    (b₁'.toMatrix b₂)ᴴ * U.submatrix σ.symm σ.symm * b₁'.toMatrix b₂, ?_, ?_⟩
  · rw [UnimodularGram.gramMatrix_toMatrix b₁' b₂ B₂, hG₁', Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    exact (hPH.mul hu).mul hP

/-- Basis independence of `IsModularBasis` (`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.of_basis [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : Module.Basis ι R M} {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (h : IsModularBasis b c B) (b' : Module.Basis κ R M) : IsModularBasis b' c B :=
  h.of_hermitianIsometric b' (UnimodularGram.HermitianIsometric.refl B)

/-- Scale ideal of a nonempty `c`-modular lattice (`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.scaleIdeal_top [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {b : Module.Basis ι R M} {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R} (h : IsModularBasis b c B) :
    ScaleNormIdeals.scaleIdeal B ⊤ = Ideal.span {c} := by
  rcases h with ⟨_, _, U, hU, hu⟩
  refine le_antisymm ?_ ?_
  · rw [ScaleNormIdeals.scaleIdeal_eq_span_of_eq_span_range B b.span_eq.symm, Ideal.span_le]
    rintro _ ⟨i, j, rfl⟩
    have hij : B (b i) (b j) = c * U i j := by
      simpa [UnimodularGram.gramMatrix_apply] using congrFun (congrFun hU i) j
    exact hij ▸ Ideal.mem_span_singleton.mpr ⟨U i j, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum : c = ∑ j : ι, U⁻¹ j i₀ * B (b i₀) (b j) := by
      have hmul : (U * U⁻¹) i₀ i₀ = 1 := by rw [Matrix.mul_nonsing_inv U hu, Matrix.one_apply_eq]
      calc c = c * ∑ j : ι, U i₀ j * U⁻¹ j i₀ := by rw [← Matrix.mul_apply, hmul, mul_one]
        _ = ∑ j : ι, U⁻¹ j i₀ * (c * U i₀ j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : ι, U⁻¹ j i₀ * B (b i₀) (b j) := Finset.sum_congr rfl fun j _ ↦ by
            have hij : B (b i₀) (b j) = c * U i₀ j := by
              simpa [UnimodularGram.gramMatrix_apply] using congrFun (congrFun hU i₀) j
            rw [hij]
    exact hsum ▸ Submodule.sum_mem _ fun j _ ↦
      Ideal.mul_mem_left _ _ (ScaleNormIdeals.apply_mem_scaleIdeal B trivial trivial)

/-- Gram determinant `(gramMatrix b B).det = u * c ^ |ι|`
(`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.det_gramMatrix [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R} (h : IsModularBasis b c B) :
    ∃ u : Rˣ, (UnimodularGram.gramMatrix b B).det = (u : R) * c ^ Fintype.card ι := by
  rcases h with ⟨_, _, U, hU, hu⟩
  exact ⟨hu.unit, by rw [hU, Matrix.det_smul, IsUnit.unit_spec hu, mul_comm]⟩

/-- Self-adjoint scaling of a unimodular form is `c`-modular
(`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.smul_of_isUnimodularBasis [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {B₀ : M →ₗ⋆[R] M →ₗ[R] R} {c : R}
    (h₀ : UnimodularGram.IsUnimodularBasis b B₀) (hc0 : c ≠ 0) (hsa : IsSelfAdjoint c) :
    IsModularBasis b c (c • B₀) := by
  rw [UnimodularGram.isUnimodularBasis_iff] at h₀
  exact ⟨ScaleNormIdeals.isSymm_smul_of_isSelfAdjoint h₀.1 hsa, hc0,
    UnimodularGram.gramMatrix b B₀,
    Matrix.ext fun _ _ ↦ by simp [UnimodularGram.gramMatrix_apply], h₀.2⟩

/-- Over a domain, every `c`-modular form with self-adjoint `c` factors as `B = c • B₀` for a
unimodular form `B₀` on the same basis (`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.exists_eq_smul_unimodular [IsDomain R] [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b c B) (hsa : IsSelfAdjoint c) :
    ∃ B₀ : M →ₗ⋆[R] M →ₗ[R] R, UnimodularGram.IsUnimodularBasis b B₀ ∧ B = c • B₀ := by
  rcases hmod with ⟨hB, hc0, U, hU, hu⟩
  let B₀ : M →ₗ⋆[R] M →ₗ[R] R := Matrix.toLinearMapₛₗ₂ (starRingEnd R) b b U
  have hG₀ : UnimodularGram.gramMatrix b B₀ = U := by
    rw [UnimodularGram.gramMatrix_def]
    exact LinearMap.toMatrix₂_toLinearMapₛₗ₂ b b U
  have hUH : Uᴴ = U := by
    have hGH := (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq b).mp hB
    rw [hU, Matrix.conjTranspose_smul, hsa.star_eq] at hGH
    exact Matrix.ext fun i j ↦ mul_left_cancel₀ hc0 (congrFun (congrFun hGH i) j)
  refine ⟨B₀, UnimodularGram.isUnimodularBasis_iff.mpr
    ⟨(UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq b).mpr (hG₀ ▸ hUH), hG₀ ▸ hu⟩, ?_⟩
  apply (LinearMap.toMatrix₂ b b).injective
  rw [← UnimodularGram.gramMatrix_def, hU, ← hG₀]
  exact Matrix.ext fun _ _ ↦ by simp [UnimodularGram.gramMatrix_def, LinearMap.toMatrix₂_apply]

/-- Orthogonal sum of `c`-modular forms is `c`-modular (`\label{prop:jbr-modular-invariance}`). -/
theorem IsModularBasis.orthSumSesq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b₁ : Module.Basis ι R M₁} {b₂ : Module.Basis κ R M₂} {c : R}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (h₁ : IsModularBasis b₁ c B₁) (h₂ : IsModularBasis b₂ c B₂) :
    IsModularBasis (b₁.prod b₂) c (LinearMap.orthSumSesq B₁ B₂) := by
  rcases h₁ with ⟨hs₁, hc0, U₁, hU₁, hu₁⟩
  rcases h₂ with ⟨hs₂, _, U₂, hU₂, hu₂⟩
  refine ⟨hs₁.orthSumSesq hs₂, hc0, Matrix.fromBlocks U₁ 0 0 U₂, ?_, ?_⟩
  · rw [UnimodularGram.gramMatrix_orthSumSesq, hU₁, hU₂]
    exact Matrix.ext fun i j ↦ Sum.casesOn i
      (fun _ ↦ Sum.casesOn j (fun _ ↦ by simp) fun _ ↦ by simp)
      (fun _ ↦ Sum.casesOn j (fun _ ↦ by simp) fun _ ↦ by simp)
  · rw [Matrix.det_fromBlocks_zero₂₁]
    exact hu₁.mul hu₂

/-- Rank-one `c`-modularity (`\label{prop:jbr-modular-invariance}`). -/
theorem isModularBasis_rankOneHermitian {u c : R} (hc0 : c ≠ 0) (hu : IsUnit u)
    (hsa : IsSelfAdjoint (u * c)) :
    IsModularBasis (Module.Basis.singleton PUnit R) c
      (UnimodularGram.rankOneHermitian (u * c)) := by
  refine ⟨UnimodularGram.isSymm_rankOneHermitian_iff.mpr hsa, hc0,
    Matrix.diagonal fun _ : PUnit ↦ u, Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_, ?_⟩
  · rw [UnimodularGram.gramMatrix_singleton_rankOneHermitian]
    simp [mul_comm]
  · rw [Matrix.det_unique]
    simpa using hu

/-- Diagonal `c`-modularity (`\label{prop:jbr-modular-invariance}`). -/
theorem isModularBasis_diagHermitian {n : ℕ} {u : Fin n → R} {c : R} (hc0 : c ≠ 0)
    (hu : ∀ i : Fin n, IsUnit (u i)) (hsa : ∀ i : Fin n, IsSelfAdjoint (u i * c)) :
    IsModularBasis (Pi.basisFun R (Fin n)) c
      (UnimodularGram.diagHermitian (fun i ↦ u i * c)) := by
  refine ⟨UnimodularGram.isSymm_diagHermitian hsa, hc0, Matrix.diagonal u, ?_, ?_⟩
  · rw [UnimodularGram.gramMatrix_diagHermitian]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · simp [hij]
  · rw [Matrix.det_diagonal]
    exact Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ hu i

/-- `hermitianHyperbolicForm c` is `c`-modular when `c ≠ 0` and `Associated c (star c)`
(`\label{prop:jbr-modular-invariance}`). -/
theorem isModularBasis_hermitianHyperbolicForm {c : R} (hc0 : c ≠ 0)
    (hass : Associated c (star c)) :
    IsModularBasis (HyperbolicPlanes.stdProdBasis R) c
      (HyperbolicPlanes.hermitianHyperbolicForm c) := by
  rcases hass with ⟨w, hw⟩
  refine ⟨HyperbolicPlanes.isSymm_hermitianHyperbolicForm c, hc0,
    Matrix.of ![![0, 1], ![(w : R), 0]], ?_, ?_⟩
  · rw [UnimodularGram.gramMatrix_def, HyperbolicPlanes.toMatrix_hermitianHyperbolicForm, ← hw]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  · simp [Matrix.det_fin_two_of]

/-- Finite orthogonal direct sum of an indexed family of sesquilinear forms `B j` on `∀ j : J, N j`
(`\label{def:jbr-modular-basis-orthsum}`). -/
def piOrthSumSesq {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (B : ∀ j : J, N j →ₗ⋆[R] N j →ₗ[R] R) :
    (∀ j : J, N j) →ₗ⋆[R] (∀ j : J, N j) →ₗ[R] R :=
  ∑ j : J, ((B j).comp (LinearMap.proj j)).compl₂ (LinearMap.proj j)

/-- Pointwise evaluation formula for `piOrthSumSesq` (`\label{def:jbr-modular-basis-orthsum}`). -/
@[simp]
theorem piOrthSumSesq_apply {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (B : ∀ j : J, N j →ₗ⋆[R] N j →ₗ[R] R) (x y : ∀ j : J, N j) :
    piOrthSumSesq B x y = ∑ j : J, B j (x j) (y j) := by simp [piOrthSumSesq]

/-- `piOrthSumSesq` of the zero family is `0` (`\label{def:jbr-modular-basis-orthsum}`). -/
@[simp]
theorem piOrthSumSesq_zero {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] :
    piOrthSumSesq (fun j : J ↦ (0 : N j →ₗ⋆[R] N j →ₗ[R] R)) = 0 :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- `piOrthSumSesq B` is Hermitian when each `B j` is Hermitian
(`\label{prop:jbr-modular-invariance}`). -/
theorem isSymm_piOrthSumSesq {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    {B : ∀ j : J, N j →ₗ⋆[R] N j →ₗ[R] R} (hB : ∀ j : J, (B j).IsSymm) :
    (piOrthSumSesq B).IsSymm where
  eq x y := by
    simp only [piOrthSumSesq_apply, starRingEnd_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hB j).eq (x j) (y j)

/-- Scale ideal additivity for `piOrthSumSesq` (`\label{prop:jbr-modular-invariance}`). -/
theorem scaleIdeal_piOrthSumSesq {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (B : ∀ j : J, N j →ₗ⋆[R] N j →ₗ[R] R) :
    ScaleNormIdeals.scaleIdeal (piOrthSumSesq B) ⊤ =
      ⨆ j : J, ScaleNormIdeals.scaleIdeal (B j) ⊤ := by
  classical
  refine le_antisymm (ScaleNormIdeals.scaleIdeal_le_iff.mpr fun x _ y _ ↦ ?_) (iSup_le fun j ↦ ?_)
  · rw [piOrthSumSesq_apply]
    exact Submodule.sum_mem _ fun j _ ↦ le_iSup (fun i ↦ ScaleNormIdeals.scaleIdeal (B i) ⊤) j
      (ScaleNormIdeals.apply_mem_scaleIdeal (B j) trivial trivial)
  · refine ScaleNormIdeals.scaleIdeal_le_iff.mpr fun x _ y _ ↦ ?_
    have hsingle : piOrthSumSesq B (Pi.single j x) (Pi.single j y) = B j x y := by
      rw [piOrthSumSesq_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    exact hsingle ▸ ScaleNormIdeals.apply_mem_scaleIdeal (piOrthSumSesq B) trivial trivial

/-- Norm ideal additivity for `piOrthSumSesq` (`\label{prop:jbr-modular-invariance}`). -/
theorem normIdeal_piOrthSumSesq {J : Type*} [Fintype J] {N : J → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (B : ∀ j : J, N j →ₗ⋆[R] N j →ₗ[R] R) :
    ScaleNormIdeals.normIdeal (piOrthSumSesq B) ⊤ =
      ⨆ j : J, ScaleNormIdeals.normIdeal (B j) ⊤ := by
  classical
  refine le_antisymm (ScaleNormIdeals.normIdeal_le_iff.mpr fun x _ ↦ ?_) (iSup_le fun j ↦ ?_)
  · rw [piOrthSumSesq_apply]
    exact Submodule.sum_mem _ fun j _ ↦ le_iSup (fun i ↦ ScaleNormIdeals.normIdeal (B i) ⊤) j
      (ScaleNormIdeals.self_mem_normIdeal (B j) trivial)
  · refine ScaleNormIdeals.normIdeal_le_iff.mpr fun x _ ↦ ?_
    have hsingle : piOrthSumSesq B (Pi.single j x) (Pi.single j x) = B j x x := by
      rw [piOrthSumSesq_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    exact hsingle ▸ ScaleNormIdeals.self_mem_normIdeal (piOrthSumSesq B) trivial

/-- Pointwise isometries of component forms induce an isometry of `piOrthSumSesq`
(`\label{prop:jbr-modular-invariance}`). -/
theorem hermitianIsometric_piOrthSumSesq {J : Type*} [Fintype J]
    {N₁ N₂ : J → Type*} [∀ j, AddCommGroup (N₁ j)] [∀ j, Module R (N₁ j)]
    [∀ j, AddCommGroup (N₂ j)] [∀ j, Module R (N₂ j)]
    {B₁ : ∀ j : J, N₁ j →ₗ⋆[R] N₁ j →ₗ[R] R} {B₂ : ∀ j : J, N₂ j →ₗ⋆[R] N₂ j →ₗ[R] R}
    (h : ∀ j : J, UnimodularGram.HermitianIsometric (B₁ j) (B₂ j)) :
    UnimodularGram.HermitianIsometric (piOrthSumSesq B₁) (piOrthSumSesq B₂) := by
  refine ⟨LinearEquiv.piCongrRight fun j ↦ (h j).choose, fun x y ↦ ?_⟩
  simp only [piOrthSumSesq_apply, LinearEquiv.piCongrRight_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (h j).choose_spec (x j) (y j)

/-- Head-tail splitting isometry for `piOrthSumSesq` on `Fin (s + 1)`
(`\label{prop:jbr-modular-invariance}`). -/
theorem piOrthSumSesq_cons_isometric {s : ℕ} {N : Fin (s + 1) → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (B : ∀ j : Fin (s + 1), N j →ₗ⋆[R] N j →ₗ[R] R) :
    UnimodularGram.HermitianIsometric
      (LinearMap.orthSumSesq (B 0) (piOrthSumSesq fun j : Fin s ↦ B j.succ))
      (piOrthSumSesq B) :=
  ⟨{ toFun := fun p ↦ @Fin.cons s N p.1 p.2
     invFun := fun f ↦ (f 0, Fin.tail f)
     left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
     right_inv := fun f ↦ Fin.cons_self_tail f
     map_add' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
     map_smul' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j },
   fun _ _ ↦ by simp [Fin.sum_univ_succ]⟩

/-- `piOrthSumSesq B` on `Fin s` is unimodular when each `B j` is unimodular
(`\label{prop:jbr-modular-invariance}`). -/
theorem isUnimodularBasis_piOrthSumSesq {s : ℕ} {N : Fin s → Type*} {κ : Fin s → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (b : ∀ j : Fin s, Module.Basis (κ j) R (N j)) {B : ∀ j : Fin s, N j →ₗ⋆[R] N j →ₗ[R] R}
    (hunim : ∀ j : Fin s, UnimodularGram.IsUnimodularBasis (b j) (B j)) :
    UnimodularGram.IsUnimodularBasis (Pi.basis b) (piOrthSumSesq B) := by
  induction s with
  | zero =>
    rw [UnimodularGram.isUnimodularBasis_iff]
    refine ⟨isSymm_piOrthSumSesq fun j ↦ Fin.elim0 j, ?_⟩
    rw [show UnimodularGram.gramMatrix (Pi.basis b) (piOrthSumSesq B) = 1 from
      Matrix.ext fun ⟨j, _⟩ ↦ Fin.elim0 j, Matrix.det_one]
    exact isUnit_one
  | succ s ih =>
    exact ((hunim 0).orthSumSesq (ih (fun j ↦ b j.succ) fun j ↦ hunim j.succ)).of_hermitianIsometric
      (Pi.basis b) (piOrthSumSesq_cons_isometric B)

/-- `piOrthSumSesq B` on `Fin s` is `c`-modular when each `B j` is `c`-modular
(`\label{prop:jbr-modular-invariance}`). -/
theorem isModularBasis_piOrthSumSesq {s : ℕ} {N : Fin s → Type*} {κ : Fin s → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (b : ∀ j : Fin s, Module.Basis (κ j) R (N j)) {c : R} (hc0 : c ≠ 0)
    {B : ∀ j : Fin s, N j →ₗ⋆[R] N j →ₗ[R] R}
    (hmod : ∀ j : Fin s, IsModularBasis (b j) c (B j)) :
    IsModularBasis (Pi.basis b) c (piOrthSumSesq B) := by
  induction s with
  | zero =>
    refine ⟨isSymm_piOrthSumSesq fun j ↦ Fin.elim0 j, hc0, 1,
      Matrix.ext fun ⟨j, _⟩ ↦ Fin.elim0 j, ?_⟩
    rw [Matrix.det_one]
    exact isUnit_one
  | succ s ih =>
    exact ((hmod 0).orthSumSesq (ih (fun j ↦ b j.succ) fun j ↦ hmod j.succ)).of_hermitianIsometric
      (Pi.basis b) (piOrthSumSesq_cons_isometric B)

end ModularBasesAndOrthSums

/-! ### 2. Characteristic-Free Local Extraction and Block Reduction -/

section MatrixSesqAndRightSchur

variable {R M ι : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

private lemma orthSumSesq_assoc {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) (FC : C →ₗ⋆[R] C →ₗ[R] R) :
    UnimodularGram.HermitianIsometric
      (LinearMap.orthSumSesq (LinearMap.orthSumSesq FA FB) FC)
      (LinearMap.orthSumSesq FA (LinearMap.orthSumSesq FB FC)) :=
  ⟨LinearEquiv.prodAssoc R A B C, fun _ _ ↦ (add_assoc _ _ _).symm⟩

private lemma orthSumSesq_comm {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) :
    UnimodularGram.HermitianIsometric (LinearMap.orthSumSesq FA FB)
      (LinearMap.orthSumSesq FB FA) :=
  ⟨LinearEquiv.prodComm R A B, fun _ _ ↦ add_comm _ _⟩

private lemma hermitianIsometric_of_subsingleton {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Subsingleton A] [Subsingleton B]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) :
    UnimodularGram.HermitianIsometric FA FB :=
  ⟨{ toFun := fun _ ↦ 0
     invFun := fun _ ↦ 0
     left_inv := fun _ ↦ Subsingleton.elim _ _
     right_inv := fun _ ↦ Subsingleton.elim _ _
     map_add' := fun _ _ ↦ Subsingleton.elim _ _
     map_smul' := fun _ _ ↦ Subsingleton.elim _ _ },
   fun x _ ↦ by
     rw [Subsingleton.elim x 0]
     simp⟩

private lemma orthSumSesq_subsingleton_left {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Subsingleton A]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) :
    UnimodularGram.HermitianIsometric (LinearMap.orthSumSesq FA FB) FB :=
  ⟨{ toFun := fun p ↦ p.2
     invFun := fun b ↦ (0, b)
     left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl },
   fun p q ↦ by
     change FB p.2 q.2 = FA p.1 q.1 + FB p.2 q.2
     rw [Subsingleton.elim p.1 0, map_zero, LinearMap.zero_apply, zero_add]⟩

omit [StarRing R] in
private lemma isUnit_add_of_mem_maximalIdeal_left [IsLocalRing R] {m u : R}
    (hm : m ∈ IsLocalRing.maximalIdeal R) (hu : IsUnit u) : IsUnit (m + u) := by
  by_contra hnu
  have hu_mem : u ∈ IsLocalRing.maximalIdeal R := by
    convert (IsLocalRing.maximalIdeal R).sub_mem
      ((IsLocalRing.mem_maximalIdeal (m + u)).mpr hnu) hm using 1
    ring
  exact ((IsLocalRing.mem_maximalIdeal u).mp hu_mem) hu

private noncomputable def sesqOfMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ R) : (κ → R) →ₗ⋆[R] (κ → R) →ₗ[R] R :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd R) (Pi.basisFun R κ) (Pi.basisFun R κ) G

private lemma gramMatrix_sesqOfMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (G : Matrix κ κ R) :
    UnimodularGram.gramMatrix (Pi.basisFun R κ) (sesqOfMatrix G) = G := by
  rw [UnimodularGram.gramMatrix_def]
  exact LinearMap.toMatrix₂_toLinearMapₛₗ₂ _ _ _

private lemma sesqOfMatrix_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ R) (x y : κ → R) :
    sesqOfMatrix G x y = ∑ i : κ, ∑ j : κ, star (x i) * G i j * y j := by
  conv_lhs => rw [← (Pi.basisFun R κ).sum_repr x, ← (Pi.basisFun R κ).sum_repr y]
  simp only [Pi.basisFun_repr, map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← UnimodularGram.gramMatrix_apply, gramMatrix_sesqOfMatrix]
  ring

private lemma hermitianIsometric_sesqOfMatrix [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    UnimodularGram.HermitianIsometric B (sesqOfMatrix (UnimodularGram.gramMatrix b B)) := by
  refine ⟨b.equivFun, fun x y ↦ ?_⟩
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sesqOfMatrix_apply, Module.Basis.equivFun_apply, UnimodularGram.gramMatrix_apply,
    map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate representation of a `c`-modular form `(M, b, B)` on `Fin (Fintype.card ι) → R`
(`\label{prop:jbr-modular-invariance}`). -/
theorem exists_fin_card_isModularBasis [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R M} {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R} (hmod : IsModularBasis b c B) :
    ∃ B₀ : (Fin (Fintype.card ι) → R) →ₗ⋆[R] (Fin (Fintype.card ι) → R) →ₗ[R] R,
      IsModularBasis (Pi.basisFun R (Fin (Fintype.card ι))) c B₀ ∧
        UnimodularGram.HermitianIsometric B B₀ := by
  let bFin := b.reindex (Fintype.equivFin ι)
  have hIso := hermitianIsometric_sesqOfMatrix bFin B
  exact ⟨_, hmod.of_hermitianIsometric _ hIso, hIso⟩

/-- Coordinate merging of `LinearMap.orthSumSesq B₁ B₂` of `c`-modular forms onto `Fin (d + r) → R`
(`\label{prop:jbr-modular-invariance}`). -/
theorem exists_fin_add_isModularBasis_orthSumSesq {d r : ℕ} {c : R}
    {B₁ : (Fin d → R) →ₗ⋆[R] (Fin d → R) →ₗ[R] R}
    {B₂ : (Fin r → R) →ₗ⋆[R] (Fin r → R) →ₗ[R] R}
    (h₁ : IsModularBasis (Pi.basisFun R (Fin d)) c B₁)
    (h₂ : IsModularBasis (Pi.basisFun R (Fin r)) c B₂) :
    ∃ B₁₂ : (Fin (d + r) → R) →ₗ⋆[R] (Fin (d + r) → R) →ₗ[R] R,
      IsModularBasis (Pi.basisFun R (Fin (d + r))) c B₁₂ ∧
        UnimodularGram.HermitianIsometric (LinearMap.orthSumSesq B₁ B₂) B₁₂ := by
  let bM := ((Pi.basisFun R (Fin d)).prod (Pi.basisFun R (Fin r))).reindex (@finSumFinEquiv d r)
  have hIso := hermitianIsometric_sesqOfMatrix bM (LinearMap.orthSumSesq B₁ B₂)
  exact ⟨_, (h₁.orthSumSesq h₂).of_hermitianIsometric _ hIso, hIso⟩

private lemma sesqOfMatrix_congr [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι R) {P Q : Matrix ι ι R} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    UnimodularGram.HermitianIsometric (sesqOfMatrix (Pᴴ * G * P)) (sesqOfMatrix G) := by
  refine ⟨LinearEquiv.ofLinearMap (Matrix.mulVecLin P) (Matrix.mulVecLin Q)
      (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, hPQ])
      (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, hQP]), fun x y ↦ ?_⟩
  have hdot (M₀ : Matrix ι ι R) (u v : ι → R) : sesqOfMatrix M₀ u v = star u ⬝ᵥ (M₀ *ᵥ v) := by
    simp only [sesqOfMatrix_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, hdot]
  change star (P *ᵥ x) ⬝ᵥ (G *ᵥ (P *ᵥ y)) = star x ⬝ᵥ ((Pᴴ * G * P) *ᵥ y)
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star x) Pᴴ,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma sesqOfMatrix_submatrix {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι) (G : Matrix ι ι R) :
    UnimodularGram.HermitianIsometric (sesqOfMatrix (G.submatrix σ σ)) (sesqOfMatrix G) := by
  refine ⟨LinearEquiv.funCongrLeft R R σ.symm, fun x y ↦ ?_⟩
  simp only [sesqOfMatrix_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Matrix.submatrix_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun i ↦ Fintype.sum_equiv σ.symm _ _ fun _ ↦ by simp

private lemma sesqOfMatrix_fromBlocks_zero {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (G₁ : Matrix ι ι R) (G₂ : Matrix κ κ R) :
    UnimodularGram.HermitianIsometric (sesqOfMatrix (Matrix.fromBlocks G₁ 0 0 G₂))
      (LinearMap.orthSumSesq (sesqOfMatrix G₁) (sesqOfMatrix G₂)) := by
  refine ⟨{ toFun := fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)
            invFun := fun p ↦ Sum.elim p.1 p.2
            left_inv := fun f ↦ funext fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl)
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }, fun _ _ ↦ ?_⟩
  rw [LinearMap.orthSumSesq_apply, sesqOfMatrix_apply, sesqOfMatrix_apply, sesqOfMatrix_apply]
  simp_rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]
  rfl

private lemma sesqOfMatrix_fin_one (M₀ : Matrix (Fin 1) (Fin 1) R) :
    UnimodularGram.HermitianIsometric (sesqOfMatrix M₀)
      (UnimodularGram.rankOneHermitian (M₀ 0 0)) :=
  ⟨LinearEquiv.funUnique (Fin 1) R R, fun _ _ ↦ by
    rw [sesqOfMatrix_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl⟩

private lemma sesqOfMatrix_fin_two (M₀ : Matrix (Fin 2) (Fin 2) R) (h10 : M₀ 1 0 = star (M₀ 0 1)) :
    UnimodularGram.HermitianIsometric (sesqOfMatrix M₀)
      (HyperbolicPlanes.binaryHermitianForm (M₀ 0 0) (M₀ 0 1) (M₀ 1 1)) := by
  refine ⟨HyperbolicPlanes.finTwoProdEquiv R, fun _ _ ↦ ?_⟩
  simp only [sesqOfMatrix_apply, Fin.sum_univ_two, h10, HyperbolicPlanes.finTwoProdEquiv_apply,
    HyperbolicPlanes.binaryHermitianForm_apply]
  ring

private lemma schur_split_right {m d : ℕ} {c : R}
    (G W : Matrix (Fin (m + d)) (Fin (m + d)) R) (hGH : Gᴴ = G) (hGW : G = c • W)
    {U₂₂ : Matrix (Fin d) (Fin d) R}
    (h22 : (W.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = U₂₂) (hU : IsUnit U₂₂.det) :
    ∃ (G' W' : Matrix (Fin m) (Fin m) R),
      G' = c • W' ∧ G'ᴴ = G' ∧ G.det = G'.det * (c • U₂₂).det ∧ (c • U₂₂)ᴴ = c • U₂₂ ∧
      (∀ (I : Ideal R), (∀ p q, G p q ∈ I) → ∀ p q, G' p q ∈ I) ∧
      UnimodularGram.HermitianIsometric (sesqOfMatrix G)
        (LinearMap.orthSumSesq (sesqOfMatrix G') (sesqOfMatrix (c • U₂₂))) := by
  let GB := G.submatrix (@finSumFinEquiv m d) (@finSumFinEquiv m d)
  let WB := W.submatrix (@finSumFinEquiv m d) (@finSumFinEquiv m d)
  let U₂₁ := WB.toBlocks₂₁
  have hGB_eq : GB = Matrix.fromBlocks (c • WB.toBlocks₁₁) GB.toBlocks₁₂ (c • U₂₁) (c • U₂₂) := by
    have h11 : GB.toBlocks₁₁ = c • WB.toBlocks₁₁ :=
      congrArg (fun M ↦ (M.submatrix (@finSumFinEquiv m d) (@finSumFinEquiv m d)).toBlocks₁₁) hGW
    have h21 : GB.toBlocks₂₁ = c • U₂₁ :=
      congrArg (fun M ↦ (M.submatrix (@finSumFinEquiv m d) (@finSumFinEquiv m d)).toBlocks₂₁) hGW
    have h22' : GB.toBlocks₂₂ = c • U₂₂ := h22 ▸
      congrArg (fun M ↦ (M.submatrix (@finSumFinEquiv m d) (@finSumFinEquiv m d)).toBlocks₂₂) hGW
    rw [← h11, ← h21, ← h22', Matrix.fromBlocks_toBlocks]
  have hGBH : GBᴴ = GB := by
    dsimp [GB]
    rw [Matrix.conjTranspose_submatrix, hGH]
  rw [hGB_eq] at hGBH
  let X : Matrix (Fin d) (Fin m) R := -(U₂₂⁻¹ * U₂₁)
  let W' : Matrix (Fin m) (Fin m) R := WB.toBlocks₁₁ + Xᴴ * U₂₁
  let G' : Matrix (Fin m) (Fin m) R := c • W'
  have hG'_eq : G' = c • WB.toBlocks₁₁ + Xᴴ * (c • U₂₁) := by
    dsimp [G', W']
    rw [smul_add, Matrix.mul_smul]
  let S : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R := Matrix.fromBlocks 1 0 X 1
  let Sinv : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R := Matrix.fromBlocks 1 0 (-X) 1
  have hSS : S * Sinv = 1 := by simp [S, Sinv, Matrix.fromBlocks_multiply]
  have hSinvS : Sinv * S = 1 := by simp [S, Sinv, Matrix.fromBlocks_multiply]
  have hlow : c • U₂₁ + (c • U₂₂) * X = 0 := by
    dsimp [X]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_nonsing_inv U₂₂ hU, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel]
  have h22H : (c • U₂₂)ᴴ = c • U₂₂ := by
    simpa [Matrix.fromBlocks_conjTranspose] using
      congrArg (fun M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R ↦ M.toBlocks₂₂) hGBH
  have h12H : (c • U₂₁)ᴴ = GB.toBlocks₁₂ := by
    simpa [Matrix.fromBlocks_conjTranspose] using
      congrArg (fun M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R ↦ M.toBlocks₁₂) hGBH
  have hup : GB.toBlocks₁₂ + Xᴴ * (c • U₂₂) = 0 := by
    have hc : (GB.toBlocks₁₂ + Xᴴ * (c • U₂₂))ᴴ = 0 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        h22H, ← h12H, Matrix.conjTranspose_conjTranspose]
      exact hlow
    simpa using congrArg Matrix.conjTranspose hc
  have hcong : Sᴴ * Matrix.fromBlocks (c • WB.toBlocks₁₁) GB.toBlocks₁₂ (c • U₂₁) (c • U₂₂) * S =
      Matrix.fromBlocks G' 0 0 (c • U₂₂) := by
    dsimp [S]
    rw [hG'_eq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hup, hlow]
  have hG'H : G'ᴴ = G' := by
    have hdiagH : (Matrix.fromBlocks G' 0 0 (c • U₂₂))ᴴ = Matrix.fromBlocks G' 0 0 (c • U₂₂) := by
      rw [← hcong, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hGBH, Matrix.mul_assoc]
    simpa [Matrix.fromBlocks_conjTranspose] using
      congrArg (fun M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R ↦ M.toBlocks₁₁) hdiagH
  have hdetS : S.det = 1 := by
    dsimp [S]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hdet : G.det = G'.det * (c • U₂₂).det := by
    have hd := congrArg Matrix.det hcong
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetS, star_one, one_mul,
      mul_one, Matrix.det_fromBlocks_zero₂₁, ← hGB_eq,
      Matrix.det_submatrix_equiv_self finSumFinEquiv G] at hd
  refine ⟨G', W', rfl, hG'H, hdet, h22H, fun I hI p q ↦ ?_, ?_⟩
  · rw [hG'_eq]
    refine I.add_mem ?_ ?_
    · have hpq : (c • WB.toBlocks₁₁) p q =
          G (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inl q)) := by
        rw [hGW]
        rfl
      exact hpq ▸ hI _ _
    · rw [Matrix.mul_apply]
      refine Submodule.sum_mem I fun r _ ↦ I.mul_mem_left _ ?_
      have hrq : (c • U₂₁) r q = G (finSumFinEquiv (Sum.inr r)) (finSumFinEquiv (Sum.inl q)) := by
        rw [hGW]
        rfl
      exact hrq ▸ hI _ _
  · have hstep1 : UnimodularGram.HermitianIsometric (sesqOfMatrix GB)
        (sesqOfMatrix (Matrix.fromBlocks G' 0 0 (c • U₂₂))) := by
      rw [hGB_eq, ← hcong]
      exact (sesqOfMatrix_congr _ hSS hSinvS).symm
    exact (sesqOfMatrix_submatrix finSumFinEquiv G).symm.trans
      (hstep1.trans (sesqOfMatrix_fromBlocks_zero G' (c • U₂₂)))

private lemma extract_scaled_unit_right {m : ℕ} {c : R}
    (G W : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hGH : Gᴴ = G) (hGW : G = c • W)
    {i : Fin (m + 1)} (hi : IsUnit (W i i)) :
    ∃ (G' W' : Matrix (Fin m) (Fin m) R) (U₂₂ : Matrix (Fin 1) (Fin 1) R),
      G' = c • W' ∧ G'ᴴ = G' ∧ G.det = G'.det * (c • U₂₂).det ∧ (c • U₂₂)ᴴ = c • U₂₂ ∧
      IsUnit U₂₂.det ∧ U₂₂ 0 0 = W i i ∧
      (∀ (I : Ideal R), (∀ p q, G p q ∈ I) → ∀ p q, G' p q ∈ I) ∧
      UnimodularGram.HermitianIsometric (sesqOfMatrix G)
        (LinearMap.orthSumSesq (sesqOfMatrix G') (sesqOfMatrix (c • U₂₂))) := by
  let τ := Equiv.swap (Fin.last m) i
  let GT := G.submatrix τ τ
  let WT := W.submatrix τ τ
  have hGTH : GTᴴ = GT := by
    dsimp [GT]
    rw [Matrix.conjTranspose_submatrix, hGH]
  have hGTW : GT = c • WT := by
    dsimp [GT, WT]
    rw [hGW]
    rfl
  let U₂₂ := (WT.submatrix (@finSumFinEquiv m 1) (@finSumFinEquiv m 1)).toBlocks₂₂
  have h00 : U₂₂ 0 0 = W i i := by
    change W (τ (@finSumFinEquiv m 1 (Sum.inr 0))) (τ (@finSumFinEquiv m 1 (Sum.inr 0))) = W i i
    have hinr0 : (@finSumFinEquiv m 1 (Sum.inr 0) : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp [finSumFinEquiv_apply_right])
    rw [hinr0, Equiv.swap_apply_left]
  have hU22 : IsUnit U₂₂.det := by rwa [Matrix.det_fin_one, h00]
  obtain ⟨G', W', hG'W', hG'H, hdetMul, h22H, hIdeal, hSplit⟩ :=
    schur_split_right GT WT hGTH hGTW rfl hU22
  rw [Matrix.det_submatrix_equiv_self τ G] at hdetMul
  exact ⟨G', W', U₂₂, hG'W', hG'H, hdetMul, h22H, hU22, h00,
    fun I hI a b ↦ hIdeal I (fun p q ↦ hI (τ p) (τ q)) a b,
    (sesqOfMatrix_submatrix τ G).symm.trans hSplit⟩

private lemma extract_scaled_pair_right [IsLocalRing R] {m' : ℕ} {c : R}
    (G W : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R) (hGH : Gᴴ = G) (hGW : G = c • W)
    (hdiag : ∀ i, ¬ IsUnit (W i i)) {p₀ q₀ : Fin (m' + 2)} (hWpq : IsUnit (W p₀ q₀))
    (h10_unit : ∃ u10 : R, W q₀ p₀ = u10 ∧ IsUnit u10) :
    ∃ (G' W' : Matrix (Fin m') (Fin m') R) (U₂₂ : Matrix (Fin 2) (Fin 2) R),
      G' = c • W' ∧ G'ᴴ = G' ∧ G.det = G'.det * (c • U₂₂).det ∧ (c • U₂₂)ᴴ = c • U₂₂ ∧
      IsUnit U₂₂.det ∧ U₂₂ 0 0 = W p₀ p₀ ∧ U₂₂ 0 1 = W p₀ q₀ ∧ U₂₂ 1 1 = W q₀ q₀ ∧
      (∀ (I : Ideal R), (∀ p q, G p q ∈ I) → ∀ p q, G' p q ∈ I) ∧
      UnimodularGram.HermitianIsometric (sesqOfMatrix G)
        (LinearMap.orthSumSesq (sesqOfMatrix G') (sesqOfMatrix (c • U₂₂))) := by
  have hpq_ne : p₀ ≠ q₀ := fun heq ↦ hdiag p₀ (heq ▸ hWpq)
  let idx0 : Fin (m' + 2) := @finSumFinEquiv m' 2 (Sum.inr 0)
  let idx1 : Fin (m' + 2) := @finSumFinEquiv m' 2 (Sum.inr 1)
  have h01_ne : idx0 ≠ idx1 := fun he ↦ by
    have hv := congrArg Fin.val he
    simp [idx0, idx1, finSumFinEquiv_apply_right] at hv
  let σ₁ := Equiv.swap idx0 p₀
  let σ₂ := Equiv.swap idx1 (σ₁.symm q₀)
  let τ := σ₂.trans σ₁
  have hq_ne : σ₁.symm q₀ ≠ idx0 := fun he ↦ hpq_ne <| by
    have h1 := congrArg σ₁ he
    simpa [σ₁] using h1.symm
  have hτ0 : τ idx0 = p₀ := by
    change σ₁ (σ₂ idx0) = p₀
    rw [Equiv.swap_apply_of_ne_of_ne h01_ne hq_ne.symm, Equiv.swap_apply_left]
  have hτ1 : τ idx1 = q₀ := by
    change σ₁ (σ₂ idx1) = q₀
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let GT : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R := G.submatrix τ τ
  let WT : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R := W.submatrix τ τ
  have hGTH : GTᴴ = GT := by
    dsimp [GT]
    rw [Matrix.conjTranspose_submatrix, hGH]
  have hGTW : GT = c • WT := by
    dsimp [GT, WT]
    rw [hGW]
    rfl
  let U₂₂ := (WT.submatrix (@finSumFinEquiv m' 2) (@finSumFinEquiv m' 2)).toBlocks₂₂
  have h00 : U₂₂ 0 0 = W p₀ p₀ := congrArg (fun x ↦ W x x) hτ0
  have h01 : U₂₂ 0 1 = W p₀ q₀ := congrArg₂ W hτ0 hτ1
  have h10 : U₂₂ 1 0 = W q₀ p₀ := congrArg₂ W hτ1 hτ0
  have h11 : U₂₂ 1 1 = W q₀ q₀ := congrArg (fun x ↦ W x x) hτ1
  obtain ⟨u10, hu10_eq, hu10⟩ := h10_unit
  have hU22 : IsUnit U₂₂.det := by
    rw [Matrix.det_fin_two, h00, h01, h10, hu10_eq, h11, sub_eq_add_neg]
    exact isUnit_add_of_mem_maximalIdeal_left
      ((IsLocalRing.maximalIdeal R).mul_mem_right _
        ((IsLocalRing.mem_maximalIdeal _).mpr (hdiag p₀)))
      (hWpq.mul hu10).neg
  obtain ⟨G', W', hG'W', hG'H, hdetMul, h22H, hIdeal, hSplit⟩ :=
    schur_split_right GT WT hGTH hGTW rfl hU22
  rw [Matrix.det_submatrix_equiv_self τ G] at hdetMul
  exact ⟨G', W', U₂₂, hG'W', hG'H, hdetMul, h22H, hU22, h00, h01, h11,
    fun I hI a b ↦ hIdeal I (fun p q ↦ hI (τ p) (τ q)) a b,
    (sesqOfMatrix_submatrix τ G).symm.trans hSplit⟩

end MatrixSesqAndRightSchur

section LocalExtractionAndBlockSplitting

variable {R M ι : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

/-- **Characteristic-free normal rank-1 line extraction** (Jacobowitz 1962, §3): if `B.IsSymm` and
`IsUnit (B v v)`, then `(M, B)` splits orthogonally as `⟨B v v⟩ ⊥ B|_{L⊥}`
(`\label{thm:jbr-local-extraction}`). -/
theorem exists_rankOne_orthCompl_splitting_of_isUnit_diag {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hB : B.IsSymm) {v : M} (hv : IsUnit (B v v)) :
    IsCompl (Submodule.span R {v}) ((Submodule.span R {v}).orthogonalBilin B) ∧
      UnimodularGram.HermitianIsometric
        (LinearMap.orthSumSesq (UnimodularGram.rankOneHermitian (B v v))
          (B.domRestrict₁₂ ((Submodule.span R {v}).orthogonalBilin B)
            ((Submodule.span R {v}).orthogonalBilin B))) B := by
  let f : R →ₗ[R] Submodule.span R {v} :=
    { toFun := fun r ↦ ⟨r • v, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b v) }
  have hf_bij : Function.Bijective f := ⟨fun a b hab ↦ sub_eq_zero.mp <| hv.mul_right_cancel <| by
      have h0 : (a - b) • v = 0 := sub_smul a b v ▸ sub_eq_zero.mpr (congrArg Subtype.val hab)
      calc (a - b) * B v v = B v ((a - b) • v) := by rw [map_smul, smul_eq_mul]
        _ = 0 * B v v := by rw [h0, map_zero, zero_mul],
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨r, rfl⟩⟩
  let eR : R ≃ₗ[R] Submodule.span R {v} := LinearEquiv.ofBijective f hf_bij
  let bL : Module.Basis Unit R (Submodule.span R {v}) := (Module.Basis.singleton Unit R).map eR
  have hLine : UnimodularGram.HermitianIsometric (UnimodularGram.rankOneHermitian (B v v))
      (B.domRestrict₁₂ (Submodule.span R {v}) (Submodule.span R {v})) := ⟨eR, fun r s ↦ by
    change B (r • v) (s • v) = star r * B v v * s
    simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring⟩
  have hdet : IsUnit (UnimodularGram.gramMatrix bL
      (B.domRestrict₁₂ (Submodule.span R {v}) (Submodule.span R {v}))).det := by
    rw [Matrix.det_unique, UnimodularGram.gramMatrix_apply, LinearMap.domRestrict₁₂_apply]
    simpa [bL, eR, f] using hv
  exact ⟨UnimodularGram.isCompl_orthogonalBilin_of_isUnit_det bL B hdet,
    (hLine.orthSumSesq (UnimodularGram.HermitianIsometric.refl _)).trans
      (UnimodularGram.hermitianIsometric_orthSum_orthogonalBilin bL hB.isRefl hdet)⟩

/-- **Characteristic-free subnormal rank-2 binary-plane extraction** (Jacobowitz 1962, §4): over a
local star ring `R`, if `B.IsSymm`, `B x x ∈ maximalIdeal R`, and `IsUnit (B x y)`, then
`P = span R {x, y}` splits `M` orthogonally as `A(B x x, B x y, B y y) ⊥ B|_{P⊥}`
(`\label{thm:jbr-local-extraction}`). -/
theorem exists_binaryPlane_orthCompl_splitting_of_isUnit_pair [IsLocalRing R]
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) {x y : M}
    (hxx : B x x ∈ IsLocalRing.maximalIdeal R) (hxy : IsUnit (B x y)) :
    IsUnit (B x x * B y y - StarAlgebra.starNorm (B x y)) ∧
      IsCompl (Submodule.span R {x, y}) ((Submodule.span R {x, y}).orthogonalBilin B) ∧
      UnimodularGram.HermitianIsometric
        (LinearMap.orthSumSesq (HyperbolicPlanes.binaryHermitianForm (B x x) (B x y) (B y y))
          (B.domRestrict₁₂ ((Submodule.span R {x, y}).orthogonalBilin B)
            ((Submodule.span R {x, y}).orthogonalBilin B))) B := by
  have hΔ : IsUnit (B x x * B y y - StarAlgebra.starNorm (B x y)) := by
    rw [sub_eq_add_neg]
    exact isUnit_add_of_mem_maximalIdeal_left ((IsLocalRing.maximalIdeal R).mul_mem_right _ hxx)
      (InvolutiveDvr.isUnit_starNorm_iff.mpr hxy).neg
  have hyx : B y x = star (B x y) := (hB.eq x y).symm
  let G : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![B x x, B x y], ![star (B x y), B y y]]
  have hGdet : IsUnit G.det := by rwa [Matrix.det_fin_two_of, ← StarAlgebra.starNorm_apply]
  let f : (R × R) →ₗ[R] Submodule.span R {x, y} :=
    { toFun := fun p ↦ ⟨p.1 • x + p.2 • y, Submodule.mem_span_pair.mpr ⟨p.1, p.2, rfl⟩⟩
      map_add' := fun p q ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p ↦ Subtype.ext (by simp [mul_smul, smul_add]) }
  have hf_bij : Function.Bijective f := ⟨fun p q hpq ↦ by
      have hr : (p.1 - q.1) • x + (p.2 - q.2) • y = 0 := by
        have hval := sub_eq_zero.mpr (congrArg Subtype.val hpq)
        simpa [f, sub_smul, add_sub_add_comm] using hval
      have hmul0 : G *ᵥ ![p.1 - q.1, p.2 - q.2] = 0 := funext fun i ↦ by
        fin_cases i
        · have hx0 : B x ((p.1 - q.1) • x + (p.2 - q.2) • y) = 0 := by rw [hr, map_zero]
          simpa [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hx0
        · have hy0 : B y ((p.1 - q.1) • x + (p.2 - q.2) • y) = 0 := by rw [hr, map_zero]
          simpa [G, hyx, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hy0
      have hv : ![p.1 - q.1, p.2 - q.2] = 0 := by
        rw [← Matrix.one_mulVec ![_, _], ← Matrix.nonsing_inv_mul G hGdet,
          ← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
      exact Prod.ext (sub_eq_zero.mp (congrFun hv 0)) (sub_eq_zero.mp (congrFun hv 1)),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
      exact ⟨(a, b), rfl⟩⟩
  let eP : (R × R) ≃ₗ[R] Submodule.span R {x, y} := LinearEquiv.ofBijective f hf_bij
  let bP := (HyperbolicPlanes.stdProdBasis R).map eP
  have hIsoP (u v : R × R) :
      B.domRestrict₁₂ (Submodule.span R {x, y}) (Submodule.span R {x, y}) (eP u) (eP v) =
        HyperbolicPlanes.binaryHermitianForm (B x x) (B x y) (B y y) u v := by
    change B (u.1 • x + u.2 • y) (v.1 • x + v.2 • y) = _
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hyx, HyperbolicPlanes.binaryHermitianForm_apply]
    ring
  have hdetP : IsUnit (UnimodularGram.gramMatrix bP
      (B.domRestrict₁₂ (Submodule.span R {x, y}) (Submodule.span R {x, y}))).det := by
    rw [UnimodularGram.gramMatrix_map _ eP hIsoP, UnimodularGram.gramMatrix_def,
      HyperbolicPlanes.det_toMatrix_binaryHermitianForm]
    exact hΔ
  have hPlane : UnimodularGram.HermitianIsometric
      (HyperbolicPlanes.binaryHermitianForm (B x x) (B x y) (B y y))
      (B.domRestrict₁₂ (Submodule.span R {x, y}) (Submodule.span R {x, y})) := ⟨eP, hIsoP⟩
  exact ⟨hΔ, UnimodularGram.isCompl_orthogonalBilin_of_isUnit_det bP B hdetP,
    (hPlane.orthSumSesq (UnimodularGram.HermitianIsometric.refl _)).trans
      (UnimodularGram.hermitianIsometric_orthSum_orthogonalBilin bP hB.isRefl hdetP)⟩

omit [StarRing R] in
private lemma exists_row_unit_of_isUnit_det [IsLocalRing R] {m : ℕ}
    {W : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hW : IsUnit W.det) :
    ∃ j : Fin (m + 1), IsUnit (W (Fin.last m) j) := by
  by_contra hno
  push Not at hno
  have h1 : (W * W⁻¹) (Fin.last m) (Fin.last m) = 1 := by
    rw [Matrix.mul_nonsing_inv W hW, Matrix.one_apply_eq]
  have hmem : (W * W⁻¹) (Fin.last m) (Fin.last m) ∈ IsLocalRing.maximalIdeal R := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun j _ ↦ (IsLocalRing.maximalIdeal R).mul_mem_right _
      ((IsLocalRing.mem_maximalIdeal _).mpr (hno j))
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ hmem) isUnit_one)

private lemma exists_basis_unit_diag_of_exists_unit [IsLocalRing R] {m : ℕ}
    {B : (Fin (m + 1) → R) →ₗ⋆[R] (Fin (m + 1) → R) →ₗ[R] R} (hB : B.IsSymm)
    (hv : ∃ z : Fin (m + 1) → R, IsUnit (B z z)) :
    ∃ (b' : Module.Basis (Fin (m + 1)) R (Fin (m + 1) → R)) (i : Fin (m + 1)),
      IsUnit (B (b' i) (b' i)) := by
  let b := Pi.basisFun R (Fin (m + 1))
  by_cases hdiag : ∃ i : Fin (m + 1), IsUnit (B (b i) (b i))
  · obtain ⟨i, hi⟩ := hdiag
    exact ⟨b, i, hi⟩
  · push Not at hdiag
    have hdiag_mem : ∀ i, B (b i) (b i) ∈ IsLocalRing.maximalIdeal R :=
      fun i ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hdiag i)
    obtain ⟨z, hz⟩ := hv
    have hval := ScaleNormIdeals.apply_sum_self_eq_diag_add_upper hB b (fun i ↦ b.repr z i)
    rw [b.sum_repr z] at hval
    have hex_pair : ∃ (i j : Fin (m + 1)) (a : R), i ≠ j ∧
        IsUnit (StarAlgebra.starTrace (a * B (b i) (b j))) := by
      by_contra hno
      push Not at hno
      exact ((IsLocalRing.mem_maximalIdeal _).not.mpr (not_not.mpr hz)) (hval ▸
        (IsLocalRing.maximalIdeal R).add_mem
          (Submodule.sum_mem _ fun p _ ↦ (IsLocalRing.maximalIdeal R).mul_mem_left _ (hdiag_mem p))
          (Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q hq ↦
            (IsLocalRing.mem_maximalIdeal _).mpr
              (hno p q (star (b.repr z p) * b.repr z q) (ne_of_lt (Finset.mem_filter.mp hq).2))))
    obtain ⟨i, j, a, hij, htr_u⟩ := hex_pair
    let f : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) :=
      (LinearMap.proj j).smulRight (star a • b i)
    have hf_sq (v : Fin (m + 1) → R) : f (f v) = 0 := by
      simp [f, b, Pi.single_eq_of_ne hij.symm]
    let sh : (Fin (m + 1) → R) ≃ₗ[R] (Fin (m + 1) → R) :=
      LinearEquiv.ofLinearMap (LinearMap.id + f) (LinearMap.id - f)
        (LinearMap.ext fun v ↦ by simp [LinearMap.sub_apply, hf_sq])
        (LinearMap.ext fun v ↦ by simp [LinearMap.sub_apply, hf_sq])
    have hsh_j : sh (b j) = b j + star a • b i := by simp [sh, f, b]
    refine ⟨b.map sh, j, ?_⟩
    rw [Module.Basis.map_apply, hsh_j, show B (b j + star a • b i) (b j + star a • b i) =
        (B (b j) (b j) + StarAlgebra.starNorm (star a) * B (b i) (b i)) +
          StarAlgebra.starTrace (a * B (b i) (b j)) from by
      have hji : B (b j) (b i) = star (B (b i) (b j)) := (hB.eq (b i) (b j)).symm
      simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, star_star, hji,
        StarAlgebra.starNorm_apply, StarAlgebra.starTrace_apply, star_mul]
      ring]
    exact isUnit_add_of_mem_maximalIdeal_left
      ((IsLocalRing.maximalIdeal R).add_mem (hdiag_mem j)
        ((IsLocalRing.maximalIdeal R).mul_mem_left _ (hdiag_mem i))) htr_u

private lemma unimodular_block_splitting_fin [IsLocalRing R] :
    ∀ (n : ℕ) (B : (Fin n → R) →ₗ⋆[R] (Fin n → R) →ₗ[R] R),
      UnimodularGram.IsUnimodularBasis (Pi.basisFun R (Fin n)) B →
      ∃ (r s : ℕ) (u : Fin r → LocalNormClasses.selfAdjointUnits R) (a c d : Fin s → R),
        r + 2 * s = n ∧
        (∀ j : Fin s, IsSelfAdjoint (a j) ∧ IsSelfAdjoint (d j) ∧ IsUnit (c j) ∧
          ∀ z : R × R, HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j) z z ∈
            IsLocalRing.maximalIdeal R) ∧
        UnimodularGram.HermitianIsometric B
          (LinearMap.orthSumSesq (UnimodularGram.diagHermitian (fun i ↦ ((u i).1 : R)))
            (piOrthSumSesq fun j : Fin s ↦
              HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hunim
    rcases n with _ | m
    · exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, rfl, fun j ↦ Fin.elim0 j,
        hermitianIsometric_of_subsingleton _ _⟩
    · rw [UnimodularGram.isUnimodularBasis_iff] at hunim
      rcases hunim with ⟨hB, hdet⟩
      by_cases hv : ∃ z : Fin (m + 1) → R, IsUnit (B z z)
      · obtain ⟨b', i, hi⟩ := exists_basis_unit_diag_of_exists_unit hB hv
        let G := UnimodularGram.gramMatrix b' B
        have hGH : Gᴴ = G := (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq b').mp hB
        have hGdet : IsUnit G.det := (UnimodularGram.IsUnimodularBasis.of_basis ⟨hB, hdet⟩ b').2
        have hGii : IsUnit (G i i) := by simpa [G, UnimodularGram.gramMatrix_apply] using hi
        obtain ⟨G', -, U₂₂, -, hG'H, hdetMul, -, -, h00, -, hSplit⟩ :=
          extract_scaled_unit_right G G hGH (one_smul R G).symm hGii
        have hunimG' : UnimodularGram.IsUnimodularBasis (Pi.basisFun R (Fin m))
            (sesqOfMatrix G') := by
          rw [UnimodularGram.isUnimodularBasis_iff,
            UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin m)),
            gramMatrix_sesqOfMatrix]
          exact ⟨hG'H, isUnit_of_mul_isUnit_left (hdetMul ▸ hGdet)⟩
        obtain ⟨r', s, u', a, c, d, _, hplanes, hIsoK⟩ :=
          ih m (Nat.lt_succ_self m) (sesqOfMatrix G') hunimG'
        have hu₀_sa : IsSelfAdjoint (hi.unit : R) := by
          rw [isSelfAdjoint_iff, IsUnit.unit_spec hi]
          exact hB.eq (b' i) (b' i)
        let u₀ : LocalNormClasses.selfAdjointUnits R := ⟨hi.unit, hu₀_sa⟩
        have h00u : ((1 : R) • U₂₂) 0 0 = (u₀.1 : R) := by
          rw [Matrix.smul_apply, one_smul, h00]
          exact (UnimodularGram.gramMatrix_apply b' B i i).trans (IsUnit.unit_spec hi).symm
        have hLine : UnimodularGram.HermitianIsometric (sesqOfMatrix ((1 : R) • U₂₂))
            (UnimodularGram.rankOneHermitian (u₀.1 : R)) :=
          h00u ▸ sesqOfMatrix_fin_one ((1 : R) • U₂₂)
        let uCons : Fin (r' + 1) → LocalNormClasses.selfAdjointUnits R := Fin.snoc u' u₀
        have hsnoc := UnimodularGram.diagHermitian_snoc_isometric_orthSum
          (fun k ↦ ((u' k).1 : R)) (u₀.1 : R)
        have hfn : Fin.snoc (fun k ↦ ((u' k).1 : R)) (u₀.1 : R) = fun k ↦ ((uCons k).1 : R) :=
          funext fun k ↦ Fin.lastCases (by simp [uCons]) (fun _ ↦ by simp [uCons]) k
        rw [hfn] at hsnoc
        let D' := UnimodularGram.diagHermitian (fun k ↦ ((u' k).1 : R))
        let P' := piOrthSumSesq fun j : Fin s ↦
          HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j)
        let L₀ := UnimodularGram.rankOneHermitian (u₀.1 : R)
        have hRearr := (orthSumSesq_assoc D' P' L₀).trans
          (((UnimodularGram.HermitianIsometric.refl D').orthSumSesq
            (orthSumSesq_comm P' L₀)).trans (orthSumSesq_assoc D' L₀ P').symm)
        exact ⟨r' + 1, s, uCons, a, c, d, by omega, hplanes,
          (hermitianIsometric_sesqOfMatrix b' B).trans (hSplit.trans
            ((hIsoK.orthSumSesq hLine).trans (hRearr.trans
              (hsnoc.symm.orthSumSesq (UnimodularGram.HermitianIsometric.refl P')))))⟩
      · push Not at hv
        have hv_mem : ∀ z, B z z ∈ IsLocalRing.maximalIdeal R :=
          fun z ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hv z)
        let b0 := Pi.basisFun R (Fin (m + 1))
        let G0 := UnimodularGram.gramMatrix b0 B
        obtain ⟨j, hj⟩ := exists_row_unit_of_isUnit_det hdet
        have hjL : Fin.last m ≠ j := fun hL ↦
          hv (b0 j) (UnimodularGram.gramMatrix_apply b0 B j j ▸ hL ▸ hj)
        rcases m with _ | m'
        · exact False.elim (hjL (Fin.ext (by omega)))
        · have hGH0 : G0ᴴ = G0 := (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq b0).mp hB
          have h10_u : ∃ u10 : R, G0 j (Fin.last (m' + 1)) = u10 ∧ IsUnit u10 :=
            ⟨star (G0 (Fin.last (m' + 1)) j), congrFun (congrFun hGH0.symm j) _, isUnit_star.mpr hj⟩
          have hdiag0 : ∀ i, ¬ IsUnit (G0 i i) := fun i hi ↦
            hv (b0 i) (UnimodularGram.gramMatrix_apply b0 B i i ▸ hi)
          obtain ⟨G', -, U₂₂, -, hG'H, hdetMul, h22H, _, h00, h01, h11, -, hSplit⟩ :=
            extract_scaled_pair_right G0 G0 hGH0 (one_smul R G0).symm hdiag0 hj h10_u
          have hunimG' : UnimodularGram.IsUnimodularBasis (Pi.basisFun R (Fin m'))
              (sesqOfMatrix G') := by
            rw [UnimodularGram.isUnimodularBasis_iff,
              UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin m')),
              gramMatrix_sesqOfMatrix]
            exact ⟨hG'H, isUnit_of_mul_isUnit_left (hdetMul ▸ hdet)⟩
          obtain ⟨r', s', u', a', c', d', _, hplanes', hIsoK⟩ :=
            ih m' (by omega) (sesqOfMatrix G') hunimG'
          let P₀ := HyperbolicPlanes.binaryHermitianForm (U₂₂ 0 0) (U₂₂ 0 1) (U₂₂ 1 1)
          have hPlane : UnimodularGram.HermitianIsometric (sesqOfMatrix ((1 : R) • U₂₂)) P₀ := by
            rw [one_smul]
            exact sesqOfMatrix_fin_two U₂₂ (by simpa [one_smul] using
              (congrFun (congrFun h22H 1) 0).symm)
          let aCons := @Fin.cons s' (fun _ ↦ R) (U₂₂ 0 0) a'
          let cCons := @Fin.cons s' (fun _ ↦ R) (U₂₂ 0 1) c'
          let dCons := @Fin.cons s' (fun _ ↦ R) (U₂₂ 1 1) d'
          let famCons : Fin (s' + 1) → (R × R) →ₗ⋆[R] (R × R) →ₗ[R] R := fun p ↦
            HyperbolicPlanes.binaryHermitianForm (aCons p) (cCons p) (dCons p)
          let D' := UnimodularGram.diagHermitian (fun i ↦ ((u' i).1 : R))
          let PS := piOrthSumSesq fun p : Fin s' ↦ famCons p.succ
          have hRearr := (orthSumSesq_assoc D' PS P₀).trans
            ((UnimodularGram.HermitianIsometric.refl D').orthSumSesq (orthSumSesq_comm PS P₀))
          refine ⟨r', s' + 1, u', aCons, cCons, dCons, by omega, fun p ↦ ?_,
            (hermitianIsometric_sesqOfMatrix b0 B).trans (hSplit.trans
              (((hIsoK.orthSumSesq hPlane).trans hRearr).trans
                ((UnimodularGram.HermitianIsometric.refl D').orthSumSesq
                  (piOrthSumSesq_cons_isometric famCons))))⟩
          cases p using Fin.cases with
          | zero =>
            have h00B : U₂₂ 0 0 = B (b0 (Fin.last (m' + 1))) (b0 (Fin.last (m' + 1))) :=
              h00.trans (UnimodularGram.gramMatrix_apply _ _ _ _)
            have h01B : U₂₂ 0 1 = B (b0 (Fin.last (m' + 1))) (b0 j) :=
              h01.trans (UnimodularGram.gramMatrix_apply _ _ _ _)
            have h11B : U₂₂ 1 1 = B (b0 j) (b0 j) :=
              h11.trans (UnimodularGram.gramMatrix_apply _ _ _ _)
            refine ⟨by
                change IsSelfAdjoint (U₂₂ 0 0)
                rw [h00B]
                exact hB.eq _ _,
              by
                change IsSelfAdjoint (U₂₂ 1 1)
                rw [h11B]
                exact hB.eq _ _,
              by
                change IsUnit (U₂₂ 0 1)
                rwa [h01],
              fun z ↦ ?_⟩
            have hz_eq : P₀ z z = B (z.1 • b0 (Fin.last (m' + 1)) + z.2 • b0 j)
                (z.1 • b0 (Fin.last (m' + 1)) + z.2 • b0 j) := by
              have h10B : B (b0 j) (b0 (Fin.last (m' + 1))) =
                  star (B (b0 (Fin.last (m' + 1))) (b0 j)) := (hB.eq _ _).symm
              simp only [P₀, h00B, h01B, h11B, HyperbolicPlanes.binaryHermitianForm_apply, map_add,
                LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul,
                LinearMap.smul_apply, smul_eq_mul, h10B]
              ring
            exact hz_eq ▸ hv_mem _
          | succ q => exact hplanes' q

/-- **Inductive unimodular block decomposition over local star rings** (Jacobowitz 1962, §4): every
rank-`n` unimodular Hermitian lattice splits orthogonally into `r` rank-1 unimodular lines and `s`
rank-2 unimodular subnormal binary planes (`\label{thm:jbr-unimodular-modular-planes}`). -/
theorem exists_unimodular_block_splitting [IsLocalRing R] {n : ℕ}
    (b : Module.Basis (Fin n) R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hunim : UnimodularGram.IsUnimodularBasis b B) :
    ∃ (r s : ℕ) (u : Fin r → LocalNormClasses.selfAdjointUnits R) (a c d : Fin s → R),
      r + 2 * s = n ∧
      (∀ j : Fin s, IsSelfAdjoint (a j) ∧ IsSelfAdjoint (d j) ∧ IsUnit (c j) ∧
        ∀ z : R × R, HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j) z z ∈
          IsLocalRing.maximalIdeal R) ∧
      UnimodularGram.HermitianIsometric B
        (LinearMap.orthSumSesq (UnimodularGram.diagHermitian (fun i ↦ ((u i).1 : R)))
          (piOrthSumSesq fun j : Fin s ↦
            HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j))) := by
  have hIso₀ := hermitianIsometric_sesqOfMatrix b B
  obtain ⟨r, s, u, a, c, d, hrs, hp, hIso₁⟩ :=
    unimodular_block_splitting_fin n _
      (hunim.of_hermitianIsometric (Pi.basisFun R (Fin n)) hIso₀)
  exact ⟨r, s, u, a, c, d, hrs, hp, hIso₀.trans hIso₁⟩

/-- Subnormal unimodular Hermitian lattices over a local star ring have **even rank** `n = 2 * s`
and decompose into `s` subnormal binary planes (`\label{thm:jbr-unimodular-modular-planes}`). -/
theorem exists_subnormal_unimodular_plane_splitting [IsLocalRing R] {n : ℕ}
    (b : Module.Basis (Fin n) R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hunim : UnimodularGram.IsUnimodularBasis b B)
    (hsub : ScaleNormIdeals.IsSubnormalLattice B ⊤) :
    ∃ (s : ℕ) (a c d : Fin s → R),
      n = 2 * s ∧
      (∀ j : Fin s, IsSelfAdjoint (a j) ∧ IsSelfAdjoint (d j) ∧ IsUnit (c j) ∧
        ∀ z : R × R, HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j) z z ∈
          IsLocalRing.maximalIdeal R) ∧
      UnimodularGram.HermitianIsometric B
        (piOrthSumSesq fun j : Fin s ↦
          HyperbolicPlanes.binaryHermitianForm (a j) (c j) (d j)) := by
  obtain ⟨r, s, u, a, c, d, hrs, hplanes, hiso⟩ := exists_unimodular_block_splitting b hunim
  have hr0 : r = 0 := by
    rcases r with _ | r0
    · rfl
    · obtain ⟨e, he⟩ := hiso.symm
      let w : M := e (Pi.single 0 1, 0)
      have hw : B w w = ((u 0).1 : R) := by
        have h1 := he (Pi.single 0 1, 0) (Pi.single 0 1, 0)
        rw [LinearMap.orthSumSesq_apply, UnimodularGram.diagHermitian_apply,
          Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [Pi.single_eq_of_ne hi0])
            (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim)] at h1
        simpa [w] using h1
      have htop : ScaleNormIdeals.normIdeal B ⊤ = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (ScaleNormIdeals.self_mem_normIdeal B trivial)
          (hw ▸ (u 0).1.isUnit)
      have hs := ScaleNormIdeals.isSubnormalLattice_iff.mp hsub
      rw [htop] at hs
      exact False.elim (not_top_lt hs)
  subst hr0
  exact ⟨s, a, c, d, by omega, hplanes, hiso.trans (orthSumSesq_subsingleton_left _ _)⟩

private lemma binaryHermitianForm_rescale_right (a c d : R) (w : Rˣ) :
    UnimodularGram.HermitianIsometric
      (HyperbolicPlanes.binaryHermitianForm a (c * (w : R)) d)
      (HyperbolicPlanes.binaryHermitianForm a c (star (↑w⁻¹ : R) * d * (↑w⁻¹ : R))) :=
  ⟨{ toFun := fun p ↦ (p.1, (w : R) * p.2)
     invFun := fun p ↦ (p.1, (↑w⁻¹ : R) * p.2)
     left_inv := fun p ↦ Prod.ext rfl (by simp [← mul_assoc])
     right_inv := fun p ↦ Prod.ext rfl (by simp [← mul_assoc])
     map_add' := fun _ _ ↦ Prod.ext rfl (mul_add _ _ _)
     map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [mul_left_comm]) },
   fun p q ↦ by
     have hw_inv : (w : R) * (↑w⁻¹ : R) = 1 := w.mul_inv
     have hstar_inv : star (w : R) * star (↑w⁻¹ : R) = 1 := by rw [← star_mul, w.inv_mul, star_one]
     have h4 : star ((w : R) * p.2) * (star (↑w⁻¹ : R) * d * (↑w⁻¹ : R)) * ((w : R) * q.2) =
         star p.2 * d * q.2 := by
       calc star ((w : R) * p.2) * (star (↑w⁻¹ : R) * d * (↑w⁻¹ : R)) * ((w : R) * q.2)
           = (star (w : R) * star (↑w⁻¹ : R)) * ((w : R) * (↑w⁻¹ : R)) * (star p.2 * d * q.2) := by
               rw [star_mul]
               ring
         _ = star p.2 * d * q.2 := by rw [hstar_inv, hw_inv, one_mul, one_mul]
     simp only [HyperbolicPlanes.binaryHermitianForm_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
       AddHom.coe_mk]
     rw [h4, star_mul (w : R) p.2, star_mul c (w : R)]
     ring⟩

private lemma modular_plane_splitting_matrix [IsDomain R] [IsLocalRing R] {c : R}
    (hass : Associated c (star c)) :
    ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) R),
      IsModularBasis (Pi.basisFun R (Fin n)) c (sesqOfMatrix G) →
      (∀ z : Fin n → R, ¬ ∃ u : Rˣ, sesqOfMatrix G z z = c * (u : R)) →
      ∃ (m : ℕ) (a d : Fin m → R),
        n = 2 * m ∧
        (∀ j : Fin m, IsSelfAdjoint (a j) ∧ IsSelfAdjoint (d j)) ∧
        UnimodularGram.HermitianIsometric (sesqOfMatrix G)
          (piOrthSumSesq fun j : Fin m ↦ HyperbolicPlanes.binaryHermitianForm (a j) c (d j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hmod hno
    rcases n with _ | m
    · exact ⟨0, Fin.elim0, Fin.elim0, rfl, fun j ↦ Fin.elim0 j,
        hermitianIsometric_of_subsingleton _ _⟩
    · rcases hmod with ⟨hSymm, hc0, W, hGW_gram, hWdet⟩
      have hGH : Gᴴ = G := by
        have h := (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq
          (Pi.basisFun R (Fin (m + 1)))).mp hSymm
        rwa [gramMatrix_sesqOfMatrix] at h
      have hGW : G = c • W := by rwa [gramMatrix_sesqOfMatrix] at hGW_gram
      have hdiag : ∀ i : Fin (m + 1), ¬ IsUnit (W i i) := fun i hi ↦
        hno (Pi.basisFun R (Fin (m + 1)) i) ⟨hi.unit, by
          rw [← UnimodularGram.gramMatrix_apply, gramMatrix_sesqOfMatrix, hGW,
            Matrix.smul_apply, smul_eq_mul, IsUnit.unit_spec hi]⟩
      obtain ⟨j, hj⟩ := exists_row_unit_of_isUnit_det hWdet
      have hjL : Fin.last m ≠ j := fun hL ↦ hdiag j (hL ▸ hj)
      rcases m with _ | m'
      · exact False.elim (hjL (Fin.ext (by omega)))
      · obtain ⟨η, hη⟩ := hass
        have h10_u : ∃ u10 : R, W j (Fin.last (m' + 1)) = u10 ∧ IsUnit u10 := by
          refine ⟨(η : R) * star (W (Fin.last (m' + 1)) j), ?_, η.isUnit.mul (isUnit_star.mpr hj)⟩
          have h1 : c * W j (Fin.last (m' + 1)) = G j (Fin.last (m' + 1)) :=
            (congrFun (congrFun hGW j) _).symm
          have h2 : G j (Fin.last (m' + 1)) = star (G (Fin.last (m' + 1)) j) :=
            congrFun (congrFun hGH.symm j) _
          have h3 : star (G (Fin.last (m' + 1)) j) =
              c * ((η : R) * star (W (Fin.last (m' + 1)) j)) := by
            rw [congrFun (congrFun hGW _) j, Matrix.smul_apply, smul_eq_mul, star_mul, ← hη]
            ring
          exact mul_left_cancel₀ hc0 (h1.trans (h2.trans h3))
        obtain ⟨G', W', U₂₂, hG'W', hG'H, hdetMul, h22H, _, _, h01, _, -, hSplit⟩ :=
          extract_scaled_pair_right G W hGH hGW hdiag hj h10_u
        have hW'det : IsUnit W'.det := by
          have hd : c ^ (m' + 2) * W.det = c ^ (m' + 2) * (W'.det * U₂₂.det) := by
            have h := hdetMul
            rw [hGW, hG'W', Matrix.det_smul, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
              Fintype.card_fin, Fintype.card_fin] at h
            linear_combination h
          exact isUnit_of_mul_isUnit_left
            (mul_left_cancel₀ (pow_ne_zero (m' + 2) hc0) hd ▸ hWdet)
        have hMod' : IsModularBasis (Pi.basisFun R (Fin m')) c (sesqOfMatrix G') :=
          ⟨(UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq
            (Pi.basisFun R (Fin m'))).mpr (by rwa [gramMatrix_sesqOfMatrix]),
            hc0, W', (gramMatrix_sesqOfMatrix G').trans hG'W', hW'det⟩
        have hno' : ∀ z : Fin m' → R, ¬ ∃ u : Rˣ, sesqOfMatrix G' z z = c * (u : R) := by
          rintro z ⟨u, hu⟩
          obtain ⟨e, he⟩ := hSplit.symm
          refine hno (e (z, 0)) ⟨u, ?_⟩
          rw [he, LinearMap.orthSumSesq_apply]
          dsimp only
          rw [map_zero, add_zero, hu]
        obtain ⟨m₀, a', d', _, hsa', hIso'⟩ := ih m' (by omega) G' hMod' hno'
        let w : Rˣ := (h01.symm ▸ hj).unit
        have hc01 : (c • U₂₂) 0 1 = c * (w : R) := by
          rw [Matrix.smul_apply, smul_eq_mul, IsUnit.unit_spec (h01.symm ▸ hj)]
        let a₀ : R := (c • U₂₂) 0 0
        let d₀ : R := star (↑w⁻¹ : R) * (c • U₂₂) 1 1 * (↑w⁻¹ : R)
        have hP₀ : UnimodularGram.HermitianIsometric (sesqOfMatrix (c • U₂₂))
            (HyperbolicPlanes.binaryHermitianForm a₀ c d₀) :=
          (hc01 ▸ sesqOfMatrix_fin_two (c • U₂₂) (congrFun (congrFun h22H.symm 1) 0)).trans
            (binaryHermitianForm_rescale_right a₀ c ((c • U₂₂) 1 1) w)
        let aCons := @Fin.cons m₀ (fun _ ↦ R) a₀ a'
        let dCons := @Fin.cons m₀ (fun _ ↦ R) d₀ d'
        let fam := fun p : Fin (m₀ + 1) ↦
          HyperbolicPlanes.binaryHermitianForm (aCons p) c (dCons p)
        have hIsoAll : UnimodularGram.HermitianIsometric (sesqOfMatrix G) (piOrthSumSesq fam) :=
          hSplit.trans (((hIso'.orthSumSesq hP₀).trans (orthSumSesq_comm _ _)).trans
            (piOrthSumSesq_cons_isometric fam))
        refine ⟨m₀ + 1, aCons, dCons, by omega, fun p ↦ ?_, hIsoAll⟩
        cases p using Fin.cases with
        | zero =>
          have hSymm22 : (sesqOfMatrix (c • U₂₂)).IsSymm :=
            (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin 2))).mpr
              (by rwa [gramMatrix_sesqOfMatrix])
          exact (HyperbolicPlanes.isSymm_binaryHermitianForm_iff a₀ c d₀).mp
            ((UnimodularGram.HermitianIsometric.isSymm_iff hP₀).mp hSymm22)
        | succ q => exact hsa' q

/-- **Modular subnormal plane decomposition** (Jacobowitz 1962, §4): over a local star domain `R`,
any `c`-modular Hermitian lattice with `Associated c (star c)` that represents no unit multiple of
`c` has **even rank** `|ι| = 2 * m` and decomposes into `m` binary planes `A(a_j, c, d_j)`
(`\label{thm:jbr-unimodular-modular-planes}`). -/
theorem exists_modular_plane_splitting [IsDomain R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) {c : R}
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hmod : IsModularBasis b c B)
    (hass : Associated c (star c)) (hno : ∀ x : M, ¬ ∃ u : Rˣ, B x x = c * (u : R)) :
    ∃ (m : ℕ) (a d : Fin m → R),
      Fintype.card ι = 2 * m ∧
      (∀ j : Fin m, IsSelfAdjoint (a j) ∧ IsSelfAdjoint (d j)) ∧
      UnimodularGram.HermitianIsometric B
        (piOrthSumSesq fun j : Fin m ↦ HyperbolicPlanes.binaryHermitianForm (a j) c (d j)) := by
  let bFin := b.reindex (Fintype.equivFin ι)
  have hIso₀ := hermitianIsometric_sesqOfMatrix bFin B
  have hno' : ∀ z : Fin (Fintype.card ι) → R, ¬ ∃ u : Rˣ,
      sesqOfMatrix (UnimodularGram.gramMatrix bFin B) z z = c * (u : R) := by
    rintro z ⟨u, hu⟩
    obtain ⟨e, he⟩ := hIso₀.symm
    exact hno (e z) ⟨u, (he z z).trans hu⟩
  obtain ⟨m, a, d, hm, hsa, hIso₁⟩ := modular_plane_splitting_matrix hass (Fintype.card ι) _
    (hmod.of_hermitianIsometric _ hIso₀) hno'
  exact ⟨m, a, d, hm, hsa, hIso₀.trans hIso₁⟩

end LocalExtractionAndBlockSplitting

/-! ### 3. Minimal-Scale DVR Extraction and Modular Dual Filtrations -/

section DvrExtractionAndDualFiltration

variable {R M ι : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

/-- Over a domain, `(⊤ : Submodule R M).IsNondegenerate B ↔ (gramMatrix b B).det ≠ 0`
(`\label{thm:jbr-dvr-minscale-split}`). -/
theorem isNondegenerate_top_iff_det_gramMatrix_ne_zero [IsDomain R] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    (⊤ : Submodule R M).IsNondegenerate B ↔ (UnimodularGram.gramMatrix b B).det ≠ 0 := by
  rw [Submodule.isNondegenerate_iff, ← not_iff_not, not_ne_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have hmul (y : M) (i : ι) :
      (UnimodularGram.gramMatrix b B *ᵥ b.equivFun y) i = B (b i) y := by
    conv_rhs => rw [← b.sum_repr y]
    simp only [Matrix.mulVec, dotProduct, UnimodularGram.gramMatrix_apply,
      Module.Basis.equivFun_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun hnot ↦ ?_, fun ⟨v, hv0, hgv⟩ hbot ↦ hv0 ?_⟩
  · have hex : ∃ y, y ∈ (⊤ : Submodule R M).orthogonalRadical B ∧ y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot (eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot R).mpr (hall y hy))
    obtain ⟨y, hy_mem, hy0⟩ := hex
    refine ⟨b.equivFun y, fun h0 ↦ hy0 (b.equivFun.injective (h0.trans (map_zero _).symm)),
      funext fun i ↦ ?_⟩
    rw [hmul]
    exact (Submodule.mem_orthogonalRadical_iff.mp hy_mem).2 (b i) trivial
  · let y : M := b.equivFun.symm v
    have hy_rad : y ∈ (⊤ : Submodule R M).orthogonalRadical B := by
      refine Submodule.mem_orthogonalRadical_iff.mpr ⟨trivial, fun x _ ↦ ?_⟩
      rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : B (b i) y = 0 := by
        rw [← hmul y i, LinearEquiv.apply_symm_apply]
        exact congrFun hgv i
      rw [hi, mul_zero]
    have hy0 : y = 0 := (Submodule.mem_bot R).mp (hbot ▸ hy_rad)
    rw [← b.equivFun.apply_symm_apply v, show b.equivFun.symm v = y from rfl, hy0, map_zero]

/-- **Minimal-scale modular block extraction over an involutive DVR** (Jacobowitz 1962, §4): every
nondegenerate Hermitian form `B` on `(M, b)` (`b : Module.Basis (Fin (m + 1)) R M`) over `(R, ϖ)`
splits orthogonally into a `ϖ ^ e₀`-modular form `B₁` of rank `d ∈ {1, 2}` and a nondegenerate
Hermitian form `B₂` of rank `m'` (`d + m' = m + 1`) with `scaleIdeal B₂ ⊤ ≤ Ideal.span {ϖ ^ e₀}`
(`\label{thm:jbr-dvr-minscale-split}`). -/
theorem exists_dvr_minScale_orthSplit [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) {m : ℕ} (b : Module.Basis (Fin (m + 1)) R M)
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) (hnd : (⊤ : Submodule R M).IsNondegenerate B) :
    ∃ (d m' e₀ : ℕ) (B₁ : (Fin d → R) →ₗ⋆[R] (Fin d → R) →ₗ[R] R)
      (B₂ : (Fin m' → R) →ₗ⋆[R] (Fin m' → R) →ₗ[R] R),
      (d = 1 ∨ d = 2) ∧ d + m' = m + 1 ∧
      IsModularBasis (Pi.basisFun R (Fin d)) (ϖ ^ e₀) B₁ ∧
      B₂.IsSymm ∧ (⊤ : Submodule R (Fin m' → R)).IsNondegenerate B₂ ∧
      ScaleNormIdeals.scaleIdeal B₂ ⊤ ≤ Ideal.span {ϖ ^ e₀} ∧
      UnimodularGram.HermitianIsometric B (LinearMap.orthSumSesq B₁ B₂) := by
  classical
  let G := UnimodularGram.gramMatrix b B
  have hGH : Gᴴ = G := (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq b).mp hB
  have hdet0 : G.det ≠ 0 := (isNondegenerate_top_iff_det_gramMatrix_ne_zero b B).mp hnd
  have hIsoB := hermitianIsometric_sesqOfMatrix b B
  have hG_ne : G ≠ 0 := fun h0 ↦ hdet0 (by simp [h0])
  let S : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun pq ↦ G pq.1 pq.2 ≠ 0
  have hS : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    refine hG_ne (Matrix.ext fun p q ↦ ?_)
    by_contra hpq
    have hmem : (p, q) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩
    rw [hEmp] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨⟨p₀, q₀⟩, hpqS, hmin⟩ :=
    Finset.exists_min_image S (fun pq ↦ IsDiscreteValuationRing.addVal R (G pq.1 pq.2)) hS
  have hpq0 : G p₀ q₀ ≠ 0 := (Finset.mem_filter.mp hpqS).2
  obtain ⟨e₀, u₀, hGp₀q₀⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpq0 hϖ
  have hval₀ : IsDiscreteValuationRing.addVal R (G p₀ q₀) = e₀ := by
    rw [hGp₀q₀, IsDiscreteValuationRing.addVal_def' u₀ hϖ e₀]
  have hmem_all (p q : Fin (m + 1)) : G p q ∈ Ideal.span {ϖ ^ e₀} := by
    by_cases hpq : G p q = 0
    · exact hpq ▸ (Ideal.span {ϖ ^ e₀}).zero_mem
    · have hle := hmin (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩)
      rwa [hval₀, ← TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
        hϖ.maximalIdeal_eq, Ideal.span_singleton_pow] at hle
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun p q ↦ (Ideal.mem_span_singleton.mp (hmem_all p q)).choose
  have hGW : G = (ϖ ^ e₀) • W := Matrix.ext fun p q ↦
    (Ideal.mem_span_singleton.mp (hmem_all p q)).choose_spec
  have hc0 : ϖ ^ e₀ ≠ 0 := pow_ne_zero e₀ hϖ.ne_zero
  have hWp₀q₀ : IsUnit (W p₀ q₀) := by
    have heq : ϖ ^ e₀ * W p₀ q₀ = ϖ ^ e₀ * (u₀ : R) :=
      (congrFun (congrFun hGW p₀) q₀).symm.trans (by rw [hGp₀q₀, mul_comm])
    exact mul_left_cancel₀ hc0 heq ▸ u₀.isUnit
  have hScaleBound {r : ℕ} (M' : Matrix (Fin r) (Fin r) R)
      (hM' : ∀ a b, M' a b ∈ Ideal.span {ϖ ^ e₀}) :
      ScaleNormIdeals.scaleIdeal (sesqOfMatrix M') ⊤ ≤ Ideal.span {ϖ ^ e₀} := by
    rw [ScaleNormIdeals.scaleIdeal_eq_span_of_eq_span_range _
      (Pi.basisFun R (Fin r)).span_eq.symm, Ideal.span_le]
    rintro _ ⟨a, b, rfl⟩
    have hab : sesqOfMatrix M' (Pi.basisFun R (Fin r) a) (Pi.basisFun R (Fin r) b) =
        M' a b := by rw [← UnimodularGram.gramMatrix_apply, gramMatrix_sesqOfMatrix]
    exact hab ▸ hM' a b
  by_cases hdiag : ∃ i : Fin (m + 1), IsUnit (W i i)
  · obtain ⟨i, hi⟩ := hdiag
    obtain ⟨G', -, U₂₂, -, hG'H, hdetMul, h22H, hU22, -, hIdeal, hSplit⟩ :=
      extract_scaled_unit_right G W hGH hGW hi
    have hMod₁ : IsModularBasis (Pi.basisFun R (Fin 1)) (ϖ ^ e₀) (sesqOfMatrix ((ϖ ^ e₀) • U₂₂)) :=
      ⟨(UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin 1))).mpr
        (by rwa [gramMatrix_sesqOfMatrix]), hc0, U₂₂, gramMatrix_sesqOfMatrix _, hU22⟩
    have hSymm₂ : (sesqOfMatrix G').IsSymm :=
      (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin m))).mpr
        (by rwa [gramMatrix_sesqOfMatrix])
    have hNd₂ : (⊤ : Submodule R (Fin m → R)).IsNondegenerate (sesqOfMatrix G') := by
      rw [isNondegenerate_top_iff_det_gramMatrix_ne_zero (Pi.basisFun R (Fin m)),
        gramMatrix_sesqOfMatrix]
      exact fun h0 ↦ hdet0 (by rw [hdetMul, h0, zero_mul])
    exact ⟨1, m, e₀, _, _, Or.inl rfl, Nat.one_add m, hMod₁, hSymm₂, hNd₂,
      hScaleBound G' (hIdeal _ hmem_all), hIsoB.trans (hSplit.trans (orthSumSesq_comm _ _))⟩
  · push Not at hdiag
    have hpq_ne : p₀ ≠ q₀ := fun heq ↦ hdiag p₀ (heq ▸ hWp₀q₀)
    rcases m with _ | m'
    · exact False.elim (hpq_ne (Fin.ext (by omega)))
    · obtain ⟨η, hη⟩ : Associated (ϖ ^ e₀) (star (ϖ ^ e₀)) := by
        rw [← IsDiscreteValuationRing.addVal_eq_iff_associated, InvolutiveDvr.addVal_star]
      have h10_u : ∃ u10 : R, W q₀ p₀ = u10 ∧ IsUnit u10 := by
        refine ⟨(η : R) * star (W p₀ q₀), ?_, η.isUnit.mul (isUnit_star.mpr hWp₀q₀)⟩
        have h1 : ϖ ^ e₀ * W q₀ p₀ = G q₀ p₀ := (congrFun (congrFun hGW q₀) p₀).symm
        have h2 : G q₀ p₀ = star (G p₀ q₀) := congrFun (congrFun hGH.symm q₀) p₀
        have h3 : star (G p₀ q₀) = ϖ ^ e₀ * ((η : R) * star (W p₀ q₀)) := by
          rw [congrFun (congrFun hGW p₀) q₀, Matrix.smul_apply, smul_eq_mul, star_mul, ← hη]
          ring
        exact mul_left_cancel₀ hc0 (h1.trans (h2.trans h3))
      obtain ⟨G', -, U₂₂, -, hG'H, hdetMul, h22H, hU22, -, -, -, hIdeal, hSplit⟩ :=
        extract_scaled_pair_right G W hGH hGW hdiag hWp₀q₀ h10_u
      have hMod₂ : IsModularBasis (Pi.basisFun R (Fin 2)) (ϖ ^ e₀)
          (sesqOfMatrix ((ϖ ^ e₀) • U₂₂)) :=
        ⟨(UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin 2))).mpr
          (by rwa [gramMatrix_sesqOfMatrix]), hc0, U₂₂, gramMatrix_sesqOfMatrix _, hU22⟩
      have hSymm' : (sesqOfMatrix G').IsSymm :=
        (UnimodularGram.isSymm_iff_conjTranspose_gramMatrix_eq (Pi.basisFun R (Fin m'))).mpr
          (by rwa [gramMatrix_sesqOfMatrix])
      have hNd' : (⊤ : Submodule R (Fin m' → R)).IsNondegenerate (sesqOfMatrix G') := by
        rw [isNondegenerate_top_iff_det_gramMatrix_ne_zero (Pi.basisFun R (Fin m')),
          gramMatrix_sesqOfMatrix]
        exact fun h0 ↦ hdet0 (by rw [hdetMul, h0, zero_mul])
      exact ⟨2, m', e₀, _, _, Or.inr rfl, by omega, hMod₂, hSymm', hNd',
        hScaleBound G' (hIdeal _ hmem_all), hIsoB.trans (hSplit.trans (orthSumSesq_comm _ _))⟩

end DvrExtractionAndDualFiltration

end HermitianLattices.LocalBlockExtraction
