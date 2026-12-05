/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Supersolvable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic

import PaperLib.AlgebraicTopology.EilenbergMacLane.Delooping
import PaperLib.AlgebraicTopology.EilenbergMacLane.PuncturedPlane
import PaperLib.AlgebraicTopology.FundamentalGroup.FreeClassification
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Fiber-Type Hyperplane Arrangements and Terao's Asphericity Theorem

Topology of central and affine hyperplane arrangement complements, coning product homeomorphisms,
Falk--Randell fiber-type arrangements, and Terao's $K(\pi, 1)$ asphericity theorem for
supersolvable central and coned affine complex arrangements.

## Main declarations

- **Central complements**: `centralComplement`, `centralComplement_def`,
  `mem_centralComplement_iff`, `centralComplement_empty`, `centralComplement_singleton`,
  `centralComplement_mono`, `centralComplement_mapCentral`, `centralComplement_prodCentral`,
  `nonempty_centralComplement_of_infinite`, `centralComplementMapHomeomorph`,
  `centralComplementProdHomeomorph`, `centralComplementEssentializeHomeomorph`.
- **Affine complements & coning**: `affineComplement`, `affineComplement_def`,
  `mem_affineComplement_iff`, `affineComplement_isEmpty`, `affineComplementMapHomeomorph`,
  `mem_centralComplement_cone_iff`, `nonempty_affineComplement_of_isNonzeroAffine`,
  `centralComplementConeHomeomorph`, `centralComplementConeCoordHomeomorph`.
- **Fiber-type & asphericity**: `IsFiberType`, `isFiberType_empty`, `IsFiberType.mapCentral`,
  `isFiberType_mapCentral_iff`, `IsFiberType.nonempty_centralComplement`,
  `IsFiberType.isAspherical_centralComplement`, `IsSupersolvable.isFiberType`,
  `IsSupersolvable.nonempty_centralComplement`, `IsSupersolvable.isAspherical_centralComplement`,
  `isAspherical_affineComplement_of_isSupersolvable_cone`,
  `isAspherical_affineComplement_of_isSupersolvable_coneCoord`.
- **Witnesses**: `isFiberType_braidCentral`, `isAspherical_centralComplement_braidCentral`,
  `not_simplyConnectedSpace_centralComplement_singleton`, `affineComplement_zero_eq_empty`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset Topology
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

universe u

/-! ### 1. Central arrangement complements -/

section CentralComplement
variable {K V W V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- The complement `V \ ⋃ H ∈ A, hyperplane H` of a finite central hyperplane arrangement `A`. -/
@[expose] def centralComplement (A : Finset (ℙ K (Dual K V))) : Set V :=
  {v : V | ∀ H ∈ A, v ∉ hyperplane H}

lemma centralComplement_def (A : Finset (ℙ K (Dual K V))) :
    centralComplement A = {v : V | ∀ H ∈ A, v ∉ hyperplane H} := by rfl

@[simp, grind =] theorem mem_centralComplement_iff {A : Finset (ℙ K (Dual K V))} {v : V} :
    v ∈ centralComplement A ↔ ∀ H ∈ A, v ∉ hyperplane H := by rfl

@[simp] theorem centralComplement_empty :
    centralComplement (∅ : Finset (ℙ K (Dual K V))) = Set.univ := by ext v; simp

@[simp] theorem centralComplement_singleton (H : ℙ K (Dual K V)) :
    centralComplement ({H} : Finset (ℙ K (Dual K V))) = (hyperplane H : Set V)ᶜ := by ext v; simp

/-- Passing to a subarrangement enlarges the complement. -/
theorem centralComplement_mono {A B : Finset (ℙ K (Dual K V))} (h : A ⊆ B) :
    centralComplement B ⊆ centralComplement A := fun _ hv H hH ↦ hv H (h hH)

theorem mem_centralComplement_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    {w : W} : w ∈ centralComplement (mapCentral e A) ↔ e.symm w ∈ centralComplement A := by
  simp only [mem_centralComplement_iff, mem_mapCentral_iff_exists, forall_exists_index, and_imp]
  exact ⟨fun h H hH ↦ by
      have hw := h (mapDual e H) H hH rfl
      rwa [hyperplane_mapDual, Submodule.mem_map_equiv] at hw,
    fun h _ H hH heq ↦ by rw [← heq, hyperplane_mapDual, Submodule.mem_map_equiv]; exact h H hH⟩

theorem centralComplement_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    centralComplement (mapCentral e A) = e '' centralComplement A := by
  ext w; rw [mem_centralComplement_mapCentral_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv⟩

theorem mem_centralComplement_prodCentral_iff {A₁ : Finset (ℙ K (Dual K V₁))}
    {A₂ : Finset (ℙ K (Dual K V₂))} {p : V₁ × V₂} :
    p ∈ centralComplement (prodCentral A₁ A₂) ↔
      p.1 ∈ centralComplement A₁ ∧ p.2 ∈ centralComplement A₂ := by
  rcases p with ⟨v₁, v₂⟩; simp only [mem_centralComplement_iff, mem_prodCentral_iff]
  refine ⟨fun h ↦ ⟨fun H₁ hH₁ ↦ ?_, fun H₂ hH₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ H hH ↦ ?_⟩
  · simpa [hyperplane_inlDual, Submodule.mem_prod] using h (inlDual H₁) (Or.inl ⟨H₁, hH₁, rfl⟩)
  · simpa [hyperplane_inrDual, Submodule.mem_prod] using h (inrDual H₂) (Or.inr ⟨H₂, hH₂, rfl⟩)
  · rcases hH with ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, rfl⟩
    · simpa [hyperplane_inlDual, Submodule.mem_prod] using h₁ H₁ hH₁
    · simpa [hyperplane_inrDual, Submodule.mem_prod] using h₂ H₂ hH₂

theorem centralComplement_prodCentral (A₁ : Finset (ℙ K (Dual K V₁)))
    (A₂ : Finset (ℙ K (Dual K V₂))) :
    centralComplement (prodCentral A₁ A₂) = centralComplement A₁ ×ˢ centralComplement A₂ := by
  ext p; exact mem_centralComplement_prodCentral_iff

/-- Over an infinite field `K`, the complement of every finite central arrangement is nonempty. -/
theorem nonempty_centralComplement_of_infinite [Infinite K] (A : Finset (ℙ K (Dual K V))) :
    (centralComplement A).Nonempty := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert H A _ ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ : ∃ w : V, H.rep w ≠ 0 := by
      by_contra h; push Not at h; exact H.rep_ne_zero (LinearMap.ext h)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert H A).image fun H' ↦ -(H'.rep v) / H'.rep w)
    refine ⟨v + t • w, fun H' hH' hmem ↦ ?_⟩
    rw [mem_hyperplane_iff_rep, map_add, map_smul, smul_eq_mul] at hmem
    by_cases h0 : H'.rep w = 0
    · rw [h0, mul_zero, add_zero] at hmem
      rcases Finset.mem_insert.mp hH' with rfl | hA'
      · exact hw h0
      · exact hv H' hA' (mem_hyperplane_iff_rep.mpr hmem)
    · exact ht (Finset.mem_image.mpr ⟨H', hH',
        (eq_div_of_mul_eq h0 (by linear_combination hmem)).symm⟩)
end CentralComplement

section CentralComplementHomeomorphs
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

/-- Homeomorphism between complements of linearly equivalent central arrangements along `e`. -/
def centralComplementMapHomeomorph (e : V ≃L[K] W) (A : Finset (ℙ K (Dual K V))) :
    ↥(centralComplement A) ≃ₜ ↥(centralComplement (mapCentral e.toLinearEquiv A)) where
  toFun v := ⟨e v.1, (mem_centralComplement_mapCentral_iff e.toLinearEquiv A).mpr (by simp)⟩
  invFun w := ⟨e.symm w.1, (mem_centralComplement_mapCentral_iff e.toLinearEquiv A).mp w.2⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem centralComplementMapHomeomorph_apply (e : V ≃L[K] W)
    (A : Finset (ℙ K (Dual K V))) (v : ↥(centralComplement A)) :
    (centralComplementMapHomeomorph e A v : W) = e v.1 := by rfl

@[simp, grind =] theorem centralComplementMapHomeomorph_symm_apply (e : V ≃L[K] W)
    (A : Finset (ℙ K (Dual K V))) (w : ↥(centralComplement (mapCentral e.toLinearEquiv A))) :
    ((centralComplementMapHomeomorph e A).symm w : V) = e.symm w.1 := by rfl

/-- Homeomorphism splitting the complement of a direct product of central arrangements. -/
def centralComplementProdHomeomorph (A₁ : Finset (ℙ K (Dual K V)))
    (A₂ : Finset (ℙ K (Dual K W))) :
    ↥(centralComplement (prodCentral A₁ A₂)) ≃ₜ
      ↥(centralComplement A₁) × ↥(centralComplement A₂) where
  toFun p := (⟨p.1.1, (mem_centralComplement_prodCentral_iff.mp p.2).1⟩,
    ⟨p.1.2, (mem_centralComplement_prodCentral_iff.mp p.2).2⟩)
  invFun q := ⟨(q.1.1, q.2.1), mem_centralComplement_prodCentral_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp, grind =] theorem centralComplementProdHomeomorph_apply_fst (A₁ : Finset (ℙ K (Dual K V)))
    (A₂ : Finset (ℙ K (Dual K W))) (p : ↥(centralComplement (prodCentral A₁ A₂))) :
    ((centralComplementProdHomeomorph A₁ A₂ p).1 : V) = p.1.1 := by rfl

@[simp, grind =] theorem centralComplementProdHomeomorph_apply_snd (A₁ : Finset (ℙ K (Dual K V)))
    (A₂ : Finset (ℙ K (Dual K W))) (p : ↥(centralComplement (prodCentral A₁ A₂))) :
    ((centralComplementProdHomeomorph A₁ A₂ p).2 : W) = p.1.2 := by rfl

@[simp, grind =] theorem centralComplementProdHomeomorph_symm_apply (A₁ : Finset (ℙ K (Dual K V)))
    (A₂ : Finset (ℙ K (Dual K W))) (q : ↥(centralComplement A₁) × ↥(centralComplement A₂)) :
    ((centralComplementProdHomeomorph A₁ A₂).symm q : V × W) = (q.1.1, q.2.1) := by rfl
end CentralComplementHomeomorphs

/-- Essentialization splitting: the complement of `A` splits as
`center A × centralComplement (essentialize A)`. -/
noncomputable def centralComplementEssentializeHomeomorph {K V : Type*}
    [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup V] [NormedSpace K V]
    [FiniteDimensional K V] (A : Finset (ℙ K (Dual K V))) :
    ↥(centralComplement A) ≃ₜ ↥(center A) × ↥(centralComplement (essentialize A)) := by
  have : IsClosed (center A : Set V) := (center A).isClosed_of_finiteDimensional
  have : NormedAddCommGroup (V ⧸ center A) := Submodule.Quotient.normedAddCommGroup (center A)
  let h₁ := (centralComplementMapHomeomorph
    (exists_linearEquiv_prod_essentialize A).choose.toContinuousLinearEquiv A).trans
    (Homeomorph.setCongr (congrArg centralComplement
      (exists_linearEquiv_prod_essentialize A).choose_spec))
  let h₂ : ↥(centralComplement (∅ : Finset (ℙ K (Dual K ↥(center A))))) ≃ₜ ↥(center A) :=
    (Homeomorph.setCongr centralComplement_empty).trans (Homeomorph.Set.univ ↥(center A))
  exact ((h₁.trans (centralComplementProdHomeomorph (essentialize A) ∅)).trans
    ((Homeomorph.refl _).prodCongr h₂)).trans (Homeomorph.prodComm _ _)

/-! ### 2. Affine complements and coning product homeomorphisms -/

section AffineComplement
variable {K V W ι : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W]

/-- The complement `{v ∈ V | ∀ i, (A i).1 v ≠ (A i).2}` of an indexed affine arrangement `A`. -/
@[expose] def affineComplement (A : ι → (V →ₗ[K] K) × K) : Set V :=
  {v : V | ∀ i, (A i).1 v ≠ (A i).2}

lemma affineComplement_def (A : ι → (V →ₗ[K] K) × K) :
    affineComplement A = {v : V | ∀ i, (A i).1 v ≠ (A i).2} := by rfl

@[simp, grind =] theorem mem_affineComplement_iff {A : ι → (V →ₗ[K] K) × K} {v : V} :
    v ∈ affineComplement A ↔ ∀ i, (A i).1 v ≠ (A i).2 := by rfl

@[simp] theorem affineComplement_isEmpty [IsEmpty ι] (A : ι → (V →ₗ[K] K) × K) :
    affineComplement A = Set.univ := by ext v; simp

/-- Transport of an affine arrangement complement along a continuous linear equivalence. -/
def affineComplementMapHomeomorph [TopologicalSpace V] [TopologicalSpace W] (e : V ≃L[K] W)
    (A : ι → (V →ₗ[K] K) × K) : ↥(affineComplement A) ≃ₜ
      ↥(affineComplement fun i ↦ ((A i).1.comp e.toLinearEquiv.symm.toLinearMap, (A i).2)) where
  toFun v := ⟨e v.1, mem_affineComplement_iff.mpr fun i ↦ by simpa using v.2 i⟩
  invFun w := ⟨e.symm w.1, mem_affineComplement_iff.mpr fun i ↦ w.2 i⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem affineComplementMapHomeomorph_apply [TopologicalSpace V]
    [TopologicalSpace W] (e : V ≃L[K] W) (A : ι → (V →ₗ[K] K) × K) (v : ↥(affineComplement A)) :
    (affineComplementMapHomeomorph e A v : W) = e v.1 := by rfl

@[simp, grind =] theorem affineComplementMapHomeomorph_symm_apply [TopologicalSpace V]
    [TopologicalSpace W] (e : V ≃L[K] W) (A : ι → (V →ₗ[K] K) × K)
    (w : ↥(affineComplement fun i ↦ ((A i).1.comp e.toLinearEquiv.symm.toLinearMap, (A i).2))) :
    ((affineComplementMapHomeomorph e A).symm w : V) = e.symm w.1 := by rfl
end AffineComplement

section ConingHomeomorph
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mem_centralComplement_cone_iff [Fintype ι] {A : ι → (V →ₗ[K] K) × K}
    (hA : IsNonzeroAffine A) {p : V × K} :
    p ∈ centralComplement (cone A) ↔ p.2 ≠ 0 ∧ p.2⁻¹ • p.1 ∈ affineComplement A := by
  have hA' : ∀ i, (A i).1 ≠ 0 := (isNonzeroAffine_def A).mp hA
  rw [mem_centralComplement_iff, mem_affineComplement_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨hz, hv⟩ H hH ↦ ?_⟩
  · have hz : p.2 ≠ 0 := fun h0 ↦ hp (infHyperplane K V) (infHyperplane_mem_cone A)
      ((mem_infHyperplane_iff p).mpr h0)
    refine ⟨hz, fun i hEq ↦ hp (Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero (hA' i)))
      (mem_cone_iff.mpr (Or.inr ⟨i, hA' i, rfl⟩)) ?_⟩
    rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, sub_eq_zero]
    rw [map_smul, smul_eq_mul] at hEq
    rw [← mul_inv_cancel_left₀ hz ((A i).1 p.1), hEq, mul_comm]
  · rcases mem_cone_iff.mp hH with rfl | ⟨i, _, rfl⟩
    · rwa [mem_infHyperplane_iff]
    · rw [hyperplane_mk, LinearMap.mem_ker, coneForm_apply, sub_eq_zero]; intro hEq
      exact hv i (by rw [map_smul, smul_eq_mul, hEq, mul_comm, mul_inv_cancel_right₀ hz])

/-- Over an infinite field `K`, every finite nonzero affine arrangement has nonempty complement. -/
theorem nonempty_affineComplement_of_isNonzeroAffine [Infinite K] [Finite ι]
    {A : ι → (V →ₗ[K] K) × K} (hA : IsNonzeroAffine A) : (affineComplement A).Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := nonempty_centralComplement_of_infinite (cone A)
  exact ⟨p.2⁻¹ • p.1, ((mem_centralComplement_cone_iff hA).mp hp).2⟩

section ConeTop
variable [Fintype ι] [TopologicalSpace K] [ContinuousInv₀ K]

section GeneralSpace
variable [TopologicalSpace V] [ContinuousSMul K V] {A : ι → (V →ₗ[K] K) × K}
/-- Coning product homeomorphism `centralComplement (cone A) ≃ₜ affineComplement A × (K \ {0})`
for any finite nonzero affine hyperplane arrangement `A`. -/
def centralComplementConeHomeomorph (hA : IsNonzeroAffine A) :
    ↥(centralComplement (cone A)) ≃ₜ ↥(affineComplement A) × ↥(({(0 : K)}ᶜ : Set K)) where
  toFun p := (⟨p.1.2⁻¹ • p.1.1, ((mem_centralComplement_cone_iff hA).mp p.2).2⟩,
    ⟨p.1.2, ((mem_centralComplement_cone_iff hA).mp p.2).1⟩)
  invFun q := ⟨(q.2.1 • q.1.1, q.2.1), (mem_centralComplement_cone_iff hA).mpr
    ⟨q.2.2, by simp [inv_smul_smul₀ (show q.2.1 ≠ 0 from q.2.2)]⟩⟩
  left_inv p := Subtype.ext <| Prod.ext
    (smul_inv_smul₀ ((mem_centralComplement_cone_iff hA).mp p.2).1 p.1.1) rfl
  right_inv q := Prod.ext (Subtype.ext (inv_smul_smul₀ (show q.2.1 ≠ 0 from q.2.2) q.1.1)) rfl
  continuous_toFun := ((continuous_iff_continuousAt.mpr fun p ↦
      ((continuous_snd.comp continuous_subtype_val).continuousAt).inv₀
        ((mem_centralComplement_cone_iff hA).mp p.2).1).smul
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _ |>.prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp, grind =] theorem centralComplementConeHomeomorph_apply_fst (hA : IsNonzeroAffine A)
    (p : ↥(centralComplement (cone A))) :
    ((centralComplementConeHomeomorph hA p).1 : V) = p.1.2⁻¹ • p.1.1 := by rfl

@[simp, grind =] theorem centralComplementConeHomeomorph_apply_snd (hA : IsNonzeroAffine A)
    (p : ↥(centralComplement (cone A))) :
    ((centralComplementConeHomeomorph hA p).2 : K) = p.1.2 := by rfl

@[simp, grind =] theorem centralComplementConeHomeomorph_symm_apply (hA : IsNonzeroAffine A)
    (q : ↥(affineComplement A) × ↥(({(0 : K)}ᶜ : Set K))) :
    ((centralComplementConeHomeomorph hA).symm q : V × K) = (q.2.1 • q.1.1, q.2.1) := by rfl
end GeneralSpace

private def snocContinuousLinearEquiv (ℓ : ℕ) : ((Fin ℓ → K) × K) ≃L[K] (Fin (ℓ + 1) → K) where
  __ := snocLinearEquiv K ℓ
  continuous_toFun := continuous_pi fun i ↦ Fin.lastCases
    (by change Continuous (fun p : (Fin ℓ → K) × K ↦ snocLinearEquiv K ℓ p (Fin.last ℓ))
        simp only [snocLinearEquiv_apply, Fin.snoc_last]; exact continuous_snd)
    (fun j ↦ by change Continuous (fun p : (Fin ℓ → K) × K ↦ snocLinearEquiv K ℓ p j.castSucc)
                simp only [snocLinearEquiv_apply, Fin.snoc_castSucc]
                exact (continuous_apply j).comp continuous_fst) i
  continuous_invFun := by
    change Continuous (fun x : Fin (ℓ + 1) → K ↦ (snocLinearEquiv K ℓ).symm x)
    simp only [snocLinearEquiv_symm_apply]
    exact (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk (continuous_apply (Fin.last ℓ))

section CoordSpace
variable [ContinuousMul K] {ℓ : ℕ} {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K}
/-- Coordinate coning product homeomorphism
`centralComplement (coneCoord A) ≃ₜ affineComplement A × (K \ {0})` on `Fin ℓ → K`. -/
noncomputable def centralComplementConeCoordHomeomorph (hA : IsNonzeroAffine A) :
    ↥(centralComplement (coneCoord A)) ≃ₜ ↥(affineComplement A) × ↥(({(0 : K)}ᶜ : Set K)) :=
  ((Homeomorph.setCongr (by rw [coneCoord_def]; rfl)).trans
    (centralComplementMapHomeomorph (snocContinuousLinearEquiv ℓ) (cone A)).symm).trans
    (centralComplementConeHomeomorph hA)

@[simp, grind =] theorem centralComplementConeCoordHomeomorph_apply_fst (hA : IsNonzeroAffine A)
    (w : ↥(centralComplement (coneCoord A))) :
    ((centralComplementConeCoordHomeomorph hA w).1 : Fin ℓ → K) =
      (w.1 (Fin.last ℓ))⁻¹ • Fin.init w.1 := by
  change (((snocLinearEquiv K ℓ).symm w.1).2)⁻¹ • ((snocLinearEquiv K ℓ).symm w.1).1 = _
  rw [snocLinearEquiv_symm_apply]

@[simp, grind =] theorem centralComplementConeCoordHomeomorph_apply_snd (hA : IsNonzeroAffine A)
    (w : ↥(centralComplement (coneCoord A))) :
    ((centralComplementConeCoordHomeomorph hA w).2 : K) = w.1 (Fin.last ℓ) := by
  change ((snocLinearEquiv K ℓ).symm w.1).2 = _; rw [snocLinearEquiv_symm_apply]

@[simp, grind =] theorem centralComplementConeCoordHomeomorph_symm_apply (hA : IsNonzeroAffine A)
    (q : ↥(affineComplement A) × ↥(({(0 : K)}ᶜ : Set K))) :
    ((centralComplementConeCoordHomeomorph hA).symm q : Fin (ℓ + 1) → K) =
      Fin.snoc (q.2.1 • q.1.1) q.2.1 := by
  change snocLinearEquiv K ℓ (q.2.1 • q.1.1, q.2.1) = _; rw [snocLinearEquiv_apply]
end CoordSpace
end ConeTop
end ConingHomeomorph

/-! ### 3. Disk cone-stretch and local trivialization of punctured-plane families -/

section PuncturedFamilyTrivialization

private noncomputable def diskPush (r : ℝ) (v z : ℂ) : ℂ := z + (max 0 (1 - ‖z‖ / r) : ℝ) • v

private noncomputable def diskPullCoeff (r : ℝ) (v w : ℂ) : ℝ :=
  if ‖w‖ ≤ r then
    ((r ^ 2 - (w.re * v.re + w.im * v.im)) -
      Real.sqrt ((r ^ 2 - (w.re * v.re + w.im * v.im)) ^ 2 -
        (r ^ 2 - ‖v‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2))) / (r ^ 2 - ‖v‖ ^ 2)
  else 0

private noncomputable def diskPull (r : ℝ) (v w : ℂ) : ℂ := w - diskPullCoeff r v w • v

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma complex_norm_sub_smul_sq (w v : ℂ) (s : ℝ) :
    ‖w - s • v‖ ^ 2 = ‖w‖ ^ 2 - 2 * s * (w.re * v.re + w.im * v.im) + s ^ 2 * ‖v‖ ^ 2 := by
  rw [complex_norm_sq_eq, complex_norm_sq_eq w, complex_norm_sq_eq v]
  simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring

private lemma complex_inner_le (w v : ℂ) : w.re * v.re + w.im * v.im ≤ ‖w‖ * ‖v‖ :=
  le_of_sq_le_sq (by rw [mul_pow, complex_norm_sq_eq w, complex_norm_sq_eq v]
                     nlinarith [sq_nonneg (w.re * v.im - w.im * v.re)])
    (mul_nonneg (norm_nonneg w) (norm_nonneg v))

private lemma diskPush_eq_self {r : ℝ} (hr : 0 < r) (v : ℂ) {z : ℂ} (hz : r ≤ ‖z‖) :
    diskPush r v z = z := by
  have : 1 - ‖z‖ / r ≤ 0 := by have := (one_le_div hr).mpr hz; linarith
  simp [diskPush, max_eq_left this]

private lemma norm_diskPush_lt {r : ℝ} (hr : 0 < r) {v z : ℂ} (hv : ‖v‖ < r) (hz : ‖z‖ < r) :
    ‖diskPush r v z‖ < r := by
  have hpos : 0 < 1 - ‖z‖ / r := by have := (div_lt_one hr).mpr hz; linarith
  calc ‖diskPush r v z‖ ≤ ‖z‖ + ‖(1 - ‖z‖ / r) • v‖ := by
        rw [diskPush, max_eq_right hpos.le]; exact norm_add_le _ _
    _ = ‖z‖ + (1 - ‖z‖ / r) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hpos.le]
    _ < ‖z‖ + (1 - ‖z‖ / r) * r := by nlinarith
    _ = r := by field_simp [hr.ne']; ring

private lemma diskPull_quad_aux {r : ℝ} (hr : 0 < r) {v w : ℂ} (hv : ‖v‖ < r) (hw : ‖w‖ ≤ r) :
    let A := r ^ 2 - ‖v‖ ^ 2; let B := r ^ 2 - (w.re * v.re + w.im * v.im); let C := r ^ 2 - ‖w‖ ^ 2
    0 < A ∧ 0 < B ∧ 0 ≤ C ∧ 0 ≤ B ^ 2 - A * C ∧ A - 2 * B + C ≤ 0 := by
  intro A B C
  have hA : 0 < A := by dsimp [A]; nlinarith [norm_nonneg v]
  have hB : 0 < B := by
    dsimp [B]; have := complex_inner_le w v; nlinarith [norm_nonneg w, norm_nonneg v]
  have hC : 0 ≤ C := by dsimp [C]; nlinarith [norm_nonneg w]
  have hQ1 : A - 2 * B + C ≤ 0 := by
    rw [show A - 2 * B + C = -(‖w - (1 : ℝ) • v‖ ^ 2) by
      rw [complex_norm_sub_smul_sq]; dsimp [A, B, C]; ring]; nlinarith [sq_nonneg ‖w - (1 : ℝ) • v‖]
  have hdisc : 0 ≤ B ^ 2 - A * C := by
    have : 4 * (B ^ 2 - A * C) = (2 * B - A - C) * (2 * B + A + C) + (A - C) ^ 2 := by ring
    nlinarith [sq_nonneg (A - C)]
  exact ⟨hA, hB, hC, hdisc, hQ1⟩

private lemma diskPullCoeff_eq_zero_of_ge {r : ℝ} (hr : 0 < r) {v w : ℂ} (hv : ‖v‖ < r)
    (hw : r ≤ ‖w‖) : diskPullCoeff r v w = 0 := by
  unfold diskPullCoeff; by_cases hle : ‖w‖ ≤ r
  · rw [ite_eq_left hle]; have ⟨_, hB, _, _, _⟩ := diskPull_quad_aux hr hv hle
    rw [show r ^ 2 - ‖w‖ ^ 2 = 0 by rw [le_antisymm hle hw]; ring,
      mul_zero, sub_zero, Real.sqrt_sq hB.le, sub_self, zero_div]
  · rw [ite_eq_right hle]

private lemma diskPull_diskPush {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : ‖v‖ < r) (z : ℂ) :
    diskPull r v (diskPush r v z) = z := by
  by_cases hz : r ≤ ‖z‖
  · rw [diskPush_eq_self hr v hz]; simp [diskPull, diskPullCoeff_eq_zero_of_ge hr hv hz]
  · push Not at hz; have hw_lt := norm_diskPush_lt hr hv hz; let s₀ : ℝ := 1 - ‖z‖ / r
    have hs₀ : 0 < s₀ := by dsimp [s₀]; have := (div_lt_one hr).mpr hz; linarith
    have hw_eq : diskPush r v z = z + s₀ • v := by simp [diskPush, s₀, max_eq_right hs₀.le]
    have hz_eq : z = diskPush r v z - s₀ • v := by rw [hw_eq, add_sub_cancel_right]
    suffices diskPullCoeff r v (diskPush r v z) = s₀ by rw [diskPull, this, ← hz_eq]
    set w := diskPush r v z; unfold diskPullCoeff; rw [ite_eq_left hw_lt.le]
    set A := r ^ 2 - ‖v‖ ^ 2; set B := r ^ 2 - (w.re * v.re + w.im * v.im); set C := r ^ 2 - ‖w‖ ^ 2
    have ⟨hA, _, _, _, _⟩ := diskPull_quad_aux hr hv hw_lt.le
    have hnz : ‖z‖ = r * (1 - s₀) := by dsimp [s₀]; field_simp [hr.ne']; ring
    have hquad : A * s₀ ^ 2 - 2 * B * s₀ + C = 0 := by
      have h1 := complex_norm_sub_smul_sq w v s₀; rw [← hz_eq, hnz] at h1; dsimp [A, B, C]; linarith
    have hBAs : 0 ≤ B - A * s₀ := by
      rw [show B - A * s₀ = r * ‖z‖ - (z.re * v.re + z.im * v.im) by
        dsimp [A, B]; rw [hw_eq, complex_norm_sq_eq v, hnz]; simp [Complex.real_smul]; ring]
      have := complex_inner_le z v; nlinarith [norm_nonneg z]
    rw [← show (B - A * s₀) ^ 2 = B ^ 2 - A * C by linear_combination A * hquad,
      Real.sqrt_sq hBAs, sub_sub_cancel, mul_div_cancel_left₀ _ hA.ne']

private lemma diskPush_diskPull {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : ‖v‖ < r) (w : ℂ) :
    diskPush r v (diskPull r v w) = w := by
  by_cases hw : r ≤ ‖w‖
  · rw [show diskPull r v w = w by simp [diskPull, diskPullCoeff_eq_zero_of_ge hr hv hw],
      diskPush_eq_self hr v hw]
  · push Not at hw; set s := diskPullCoeff r v w
    set A := r ^ 2 - ‖v‖ ^ 2; set B := r ^ 2 - (w.re * v.re + w.im * v.im); set C := r ^ 2 - ‖w‖ ^ 2
    have ⟨hA, hB, _, hdisc, hQ1⟩ := diskPull_quad_aux hr hv hw.le
    have hs_eq : s = (B - Real.sqrt (B ^ 2 - A * C)) / A := by
      dsimp [s, diskPullCoeff]; rw [ite_eq_left hw.le]
    have hs_pos : 0 < s := by
      have hC : 0 < C := by dsimp [C]; nlinarith [norm_nonneg w]
      have := Real.sqrt_lt_sqrt hdisc (by nlinarith : B ^ 2 - A * C < B ^ 2)
      rw [Real.sqrt_sq hB.le] at this; rw [hs_eq]; exact div_pos (by linarith) hA
    have hs_le : s ≤ 1 := by
      rw [hs_eq, div_le_one hA]; by_cases hBA : B - A ≤ 0
      · linarith [Real.sqrt_nonneg (B ^ 2 - A * C)]
      · push Not at hBA
        have := Real.sqrt_le_sqrt (by nlinarith : (B - A) ^ 2 ≤ B ^ 2 - A * C)
        rw [Real.sqrt_sq hBA.le] at this; linarith
    have hquad : A * s ^ 2 - 2 * B * s + C = 0 := by
      have hsq : (B - A * s) ^ 2 = B ^ 2 - A * C := by
        rw [show B - A * s = Real.sqrt (B ^ 2 - A * C) by
          rw [hs_eq, mul_div_cancel₀ _ hA.ne']; ring, Real.sq_sqrt hdisc]
      exact (mul_eq_zero.mp (show A * (A * s ^ 2 - 2 * B * s + C) = 0 by
        linear_combination hsq)).resolve_left hA.ne'
    have hnorm : ‖w - s • v‖ = r * (1 - s) := by
      rw [← Real.sqrt_sq (norm_nonneg _), show ‖w - s • v‖ ^ 2 = (r * (1 - s)) ^ 2 by
        rw [complex_norm_sub_smul_sq]; dsimp [A, B, C] at hquad; linear_combination -hquad,
        Real.sqrt_sq (mul_nonneg hr.le (by linarith))]
    change (w - s • v) + (max 0 (1 - ‖w - s • v‖ / r)) • v = w
    rw [hnorm, mul_div_cancel_left₀ _ hr.ne', sub_sub_cancel, max_eq_right hs_pos.le,
      sub_add_cancel]

private lemma norm_diskPull_lt {r : ℝ} (hr : 0 < r) {v w : ℂ} (hv : ‖v‖ < r) (hw : ‖w‖ < r) :
    ‖diskPull r v w‖ < r := by
  by_contra hge; push Not at hge
  have h1 := diskPush_diskPull hr hv w; rw [diskPush_eq_self hr v hge] at h1; rw [h1] at hge
  linarith

private lemma continuous_diskPullCoeff {r : ℝ} (hr : 0 < r) :
    Continuous (fun q : {v : ℂ // ‖v‖ < r} × ℂ ↦ diskPullCoeff r q.1.1 q.2) := by
  unfold diskPullCoeff
  refine Continuous.if_le ?_ continuous_const (continuous_norm.comp continuous_snd) continuous_const
    fun q hq ↦ ?_
  · have hB : Continuous (fun q : {v : ℂ // ‖v‖ < r} × ℂ ↦
        r ^ 2 - (q.2.re * q.1.1.re + q.2.im * q.1.1.im)) := by fun_prop
    have hA : Continuous (fun q : {v : ℂ // ‖v‖ < r} × ℂ ↦ r ^ 2 - ‖q.1.1‖ ^ 2) := by fun_prop
    have hC : Continuous (fun q : {v : ℂ // ‖v‖ < r} × ℂ ↦ r ^ 2 - ‖q.2‖ ^ 2) := by fun_prop
    refine Continuous.div (hB.sub (Real.continuous_sqrt.comp ((hB.pow 2).sub (hA.mul hC)))) hA
      fun q ↦ by have := q.1.2; nlinarith [norm_nonneg q.1.1]
  · have ⟨_, hB, _, _, _⟩ := diskPull_quad_aux hr q.1.2 hq.le
    rw [show r ^ 2 - ‖q.2‖ ^ 2 = 0 by rw [hq]; ring,
      mul_zero, sub_zero, Real.sqrt_sq hB.le, sub_self, zero_div]

private noncomputable def stdPuncturesFinset (n : ℕ) : Finset ℂ := by
  classical exact (Finset.range n).image ((↑) : ℕ → ℂ)

private lemma exists_separation_radius {ι : Type*} [Finite ι] {p : ι → ℂ}
    (hp : Function.Injective p) : ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2 * r ≤ ‖p i - p j‖ := by
  classical
  have := Fintype.ofFinite ι
  let pairs : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1 ≠ q.2
  by_cases hne : pairs.Nonempty
  · let dists := pairs.image fun q ↦ ‖p q.1 - p q.2‖
    have hdpos : 0 < dists.min' (hne.image _) := by
      obtain ⟨q, hq, hqd⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
      rw [← hqd]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (Finset.mem_filter.mp hq).2))
    refine ⟨dists.min' (hne.image _) / 2, half_pos hdpos, fun i j hij ↦ ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Finset.min'_le dists _ (Finset.mem_image.mpr ⟨(i, j), by simp [pairs, hij], rfl⟩)
  · exact ⟨1, zero_lt_one, fun i j hij ↦ False.elim (hne ⟨(i, j), by simp [pairs, hij]⟩)⟩

private lemma multiDisk_inv_props {ι : Type*} [Fintype ι] {p v : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (hrad : ∀ i j, i ≠ j → 2 * r ≤ ‖p i - p j‖) (hv : ∀ i, ‖v i‖ < r) :
    let Φ : ℂ → ℂ := fun z ↦ z + ∑ i : ι, (max 0 (1 - ‖z - p i‖ / r) : ℝ) • v i
    let Ψ : ℂ → ℂ := fun w ↦ w - ∑ i : ι, diskPullCoeff r (v i) (w - p i) • v i
    (∀ z, Ψ (Φ z) = z) ∧ (∀ w, Φ (Ψ w) = w) ∧ (∀ i, Φ (p i) = p i + v i) := by
  intro Φ Ψ
  have hdisj : ∀ {z : ℂ} {i j : ι}, ‖z - p i‖ < r → i ≠ j → r ≤ ‖z - p j‖ := fun {z i j} hi hij ↦ by
    have : ‖p i - p j‖ ≤ ‖z - p i‖ + ‖z - p j‖ := by
      rw [show p i - p j = (z - p j) - (z - p i) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith [hrad i j hij]
  have hzeroΦ : ∀ {z : ℂ} {j : ι}, r ≤ ‖z - p j‖ → (max 0 (1 - ‖z - p j‖ / r) : ℝ) • v j = 0 :=
    fun {z j} h ↦ by
      have : 1 - ‖z - p j‖ / r ≤ 0 := by have := (one_le_div hr).mpr h; linarith
      simp [max_eq_left this]
  have hΦ_ball : ∀ i {z : ℂ}, ‖z - p i‖ < r → Φ z = p i + diskPush r (v i) (z - p i) :=
    fun i {z} hi ↦ by
      change z + ∑ j, _ = p i + ((z - p i) + _)
      rw [Finset.sum_eq_single i (fun _ _ hji ↦ hzeroΦ (hdisj hi hji.symm)) (by simp)]; abel
  have hΦ_out : ∀ {z : ℂ}, (∀ i, r ≤ ‖z - p i‖) → Φ z = z := fun {z} hout ↦ by
    change z + ∑ j, _ = z; rw [Finset.sum_eq_zero fun j _ ↦ hzeroΦ (hout j), add_zero]
  have hΨ_ball : ∀ i {w : ℂ}, ‖w - p i‖ < r → Ψ w = p i + diskPull r (v i) (w - p i) :=
    fun i {w} hi ↦ by
      change w - ∑ j, _ = p i + ((w - p i) - _)
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [diskPullCoeff_eq_zero_of_ge hr (hv j) (hdisj hi hji.symm), zero_smul]) (by simp)]; abel
  have hΨ_out : ∀ {w : ℂ}, (∀ i, r ≤ ‖w - p i‖) → Ψ w = w := fun {w} hout ↦ by
    change w - ∑ j, _ = w
    rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [diskPullCoeff_eq_zero_of_ge hr (hv j) (hout j), zero_smul], sub_zero]
  refine ⟨fun z ↦ ?_, fun w ↦ ?_,
    fun i ↦ by rw [hΦ_ball i (by simpa using hr), sub_self]; simp [diskPush]⟩
  · by_cases hex : ∃ i, ‖z - p i‖ < r
    · obtain ⟨i, hi⟩ := hex; rw [hΦ_ball i hi,
        hΨ_ball i (by rw [add_sub_cancel_left]; exact norm_diskPush_lt hr (hv i) hi),
        add_sub_cancel_left, diskPull_diskPush hr (hv i)]; abel
    · push Not at hex; rw [hΦ_out hex, hΨ_out hex]
  · by_cases hex : ∃ i, ‖w - p i‖ < r
    · obtain ⟨i, hi⟩ := hex; rw [hΨ_ball i hi,
        hΦ_ball i (by rw [add_sub_cancel_left]; exact norm_diskPull_lt hr (hv i) hi),
        add_sub_cancel_left, diskPush_diskPull hr (hv i)]; abel
    · push Not at hex; rw [hΨ_out hex, hΦ_out hex]

private lemma exists_trivialization_puncturedFamily {B : Type*} [TopologicalSpace B] {ι : Type*}
    [Fintype ι] (s : ι → C(B, ℂ)) (hsep : ∀ b i j, i ≠ j → s i b ≠ s j b) (b₀ : B) :
    ∃ e : Bundle.Trivialization ↥((stdPuncturesFinset (Fintype.card ι) : Set ℂ)ᶜ)
        (fun q : {q : B × ℂ // ∀ i : ι, q.2 ≠ s i q.1} ↦ q.1.1), b₀ ∈ e.baseSet := by
  classical
  let E := {q : B × ℂ // ∀ i : ι, q.2 ≠ s i q.1}; let proj : E → B := fun q ↦ q.1.1
  let p : ι → ℂ := fun i ↦ s i b₀
  have hp_inj : Function.Injective p := fun i j h ↦ by by_contra hne; exact hsep b₀ i j hne h
  obtain ⟨r, hr, hrad⟩ := exists_separation_radius hp_inj
  let U : Set B := ⋂ i : ι, {b : B | ‖s i b - p i‖ < r}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((s i).continuous.sub continuous_const).norm continuous_const
  have hb₀U : b₀ ∈ U := Set.mem_iInter.mpr fun i ↦ by simp [p, hr]
  have hU_lt : ∀ {b}, b ∈ U → ∀ i, ‖s i b - p i‖ < r := fun hb i ↦ Set.mem_iInter.mp hb i
  let Φ : B → ℂ → ℂ := fun b z ↦ z + ∑ i : ι, (max 0 (1 - ‖z - p i‖ / r) : ℝ) • (s i b - p i)
  let Ψ : B → ℂ → ℂ :=
    fun b w ↦ w - ∑ i : ι, diskPullCoeff r (s i b - p i) (w - p i) • (s i b - p i)
  have hΨΦ : ∀ {b}, b ∈ U → ∀ z, Ψ b (Φ b z) = z := fun hb ↦
    (multiDisk_inv_props hr hrad (hU_lt hb)).1
  have hΦΨ : ∀ {b}, b ∈ U → ∀ w, Φ b (Ψ b w) = w := fun hb ↦
    (multiDisk_inv_props hr hrad (hU_lt hb)).2.1
  have hΦp : ∀ {b}, b ∈ U → ∀ i, Φ b (p i) = s i b := fun hb i ↦ by
    simpa [Φ, add_sub_cancel] using (multiDisk_inv_props hr hrad (hU_lt hb)).2.2 i
  obtain ⟨hF⟩ := (TauCeti.nonempty_compl_homeomorph_iff_ncard_eq (Set.finite_range p)
    (stdPuncturesFinset (Fintype.card ι)).finite_toSet).mpr <| by
    rw [Set.ncard_range_of_injective hp_inj, Nat.card_eq_fintype_card, Set.ncard_coe_finset,
      stdPuncturesFinset, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  let F₀ := ↥((Set.range p)ᶜ : Set ℂ); obtain ⟨z₀, hz₀⟩ := (Set.finite_range p).exists_notMem
  have hΨ_mem : ∀ {b}, b ∈ U → ∀ {w : ℂ}, (∀ i, w ≠ s i b) → Ψ b w ∈ (Set.range p)ᶜ :=
    fun {b} hb {w} hw ⟨i, hi⟩ ↦ by
      have h1 := hΦΨ hb w; rw [← hi, hΦp hb i] at h1; exact hw i h1.symm
  have hΦ_mem : ∀ {b}, b ∈ U → ∀ {z : ℂ}, z ∈ (Set.range p)ᶜ → ∀ i, Φ b z ≠ s i b :=
    fun {b} hb {z} hz i heq ↦ by
      have h1 := hΨΦ hb z; rw [heq, ← hΦp hb i, hΨΦ hb] at h1; exact hz ⟨i, h1⟩
  have hΦ_cont : Continuous (fun q : B × ℂ ↦ Φ q.1 q.2) := continuous_snd.add <|
    continuous_finsetSum _ fun i _ ↦
      (show Continuous (fun q : B × ℂ ↦ max (0 : ℝ) (1 - ‖q.2 - p i‖ / r)) by fun_prop).smul
        (((s i).continuous.comp continuous_fst).sub continuous_const)
  have hΨ_cont : ContinuousOn (fun q : B × ℂ ↦ Ψ q.1 q.2) (U ×ˢ Set.univ) := by
    refine continuous_snd.continuousOn.sub (continuousOn_finsetSum _ fun i _ ↦ ?_)
    have hc : ContinuousOn (fun q : B × ℂ ↦ diskPullCoeff r (s i q.1 - p i) (q.2 - p i))
        (U ×ˢ Set.univ) := continuousOn_iff_continuous_domRestrict.mpr <|
      (continuous_diskPullCoeff hr).comp <|
        ((((s i).continuous.comp (continuous_fst.comp continuous_subtype_val)).sub
          continuous_const).subtype_mk (fun q ↦ hU_lt q.2.1 i)).prodMk
          ((continuous_snd.comp continuous_subtype_val).sub continuous_const)
    exact hc.smul (((s i).continuous.comp continuous_fst).sub continuous_const).continuousOn
  let toF : E → B × F₀ := fun x ↦
    if h : proj x ∈ U then (proj x, ⟨Ψ (proj x) x.1.2, hΨ_mem h x.2⟩) else (proj x, ⟨z₀, hz₀⟩)
  let invF : B × F₀ → E := fun q ↦
    if h : q.1 ∈ U then ⟨(q.1, Φ q.1 q.2.1), hΦ_mem h q.2.2⟩
    else ⟨(b₀, z₀), fun i h ↦ hz₀ ⟨i, h.symm⟩⟩
  let eRaw : Bundle.Trivialization F₀ proj :=
    { toFun := toF, invFun := invF, source := proj ⁻¹' U, target := U ×ˢ Set.univ
      map_source' := fun x hx ↦ by simp [toF, Set.mem_preimage.mp hx]
      map_target' := fun q hq ↦ by simp [invF, proj, hq.1]
      left_inv' := fun x hx ↦ by simp [toF, invF, Set.mem_preimage.mp hx, proj, hΦΨ hx]
      right_inv' := fun q hq ↦ by simp [toF, invF, hq.1, proj, hΨΦ hq.1]
      open_source := hU_open.preimage (continuous_fst.comp continuous_subtype_val)
      open_target := hU_open.prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict, show (proj ⁻¹' U).domRestrict toF =
          fun x : ↥(proj ⁻¹' U) ↦ (proj x.1, (⟨Ψ (proj x.1) x.1.1.2, hΨ_mem x.2 x.1.2⟩ : F₀)) from
          funext fun x ↦ dite_eq_left (Set.mem_preimage.mp x.2)]
        exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((hΨ_cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            fun x ↦ ⟨x.2, trivial⟩).subtype_mk _)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict, show (U ×ˢ (Set.univ : Set F₀)).domRestrict
          invF = fun q : ↥(U ×ˢ (Set.univ : Set F₀)) ↦
            (⟨(q.1.1, Φ q.1.1 q.1.2.1), hΦ_mem q.2.1 q.1.2.2⟩ : E) from
          funext fun q ↦ dite_eq_left q.2.1]
        have h1 : Continuous (fun q : ↥(U ×ˢ (Set.univ : Set F₀)) ↦ q.1.1) :=
          continuous_fst.comp continuous_subtype_val
        exact (h1.prodMk (hΦ_cont.comp (h1.prodMk (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))))).subtype_mk _
      baseSet := U, open_baseSet := hU_open, source_eq := rfl, target_eq := rfl
      proj_toFun := fun x hx ↦ by simp [toF, Set.mem_preimage.mp hx] }
  let hProd := (Homeomorph.refl B).prodCongr hF
  refine ⟨{ toOpenPartialHomeomorph := eRaw.toOpenPartialHomeomorph.transHomeomorph hProd
            baseSet := U, open_baseSet := hU_open, source_eq := rfl
            target_eq := by
              change hProd.symm ⁻¹' (U ×ˢ Set.univ) = U ×ˢ Set.univ; ext ⟨b, z⟩; simp [hProd]
            proj_toFun := fun x hx ↦ by
              change (hProd (eRaw x)).1 = proj x; simpa [hProd] using eRaw.proj_toFun x hx }, hb₀U⟩

private def trivialization_comp_homeomorph {B E₁ E₂ F : Type*} [TopologicalSpace B]
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F]
    {proj₁ : E₁ → B} {proj₂ : E₂ → B} (h : E₁ ≃ₜ E₂) (hcomm : ∀ x, proj₂ (h x) = proj₁ x)
    (e : Bundle.Trivialization F proj₂) : Bundle.Trivialization F proj₁ where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph
  baseSet := e.baseSet; open_baseSet := e.open_baseSet
  source_eq := by ext x; simp [e.source_eq, hcomm]
  target_eq := by simp [e.target_eq]
  proj_toFun x hx := (e.proj_toFun (h x) hx.2).trans (hcomm x)
end PuncturedFamilyTrivialization

/-! ### 4. Fiber-type arrangements and Terao's $K(\pi, 1)$ theorem -/

section FiberTypeDef
/-- A finite central complex hyperplane arrangement `A` in a finite-dimensional complex normed space
`V` is *fiber-type* (Falk--Randell) if it is empty or admits a surjective `ℂ`-linear map
`p : V →ₗ[ℂ] W` with `1`-dimensional kernel mapping `centralComplement A` into `centralComplement B`
for a fiber-type arrangement `B` in `W` as a locally trivial fiber bundle with finitely punctured
complex plane fiber `ℂ \ S`. -/
inductive IsFiberType :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V],
      Finset (ℙ ℂ (Dual ℂ V)) → Prop
  | empty {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
      IsFiberType (∅ : Finset (ℙ ℂ (Dual ℂ V)))
  | step {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      {A : Finset (ℙ ℂ (Dual ℂ V))} {B : Finset (ℙ ℂ (Dual ℂ W))}
      (p : V →ₗ[ℂ] W) (hsurj : Function.Surjective p) (hker : finrank ℂ (LinearMap.ker p) = 1)
      (hmaps : Set.MapsTo p (centralComplement A) (centralComplement B)) (S : Finset ℂ)
      (htriv : ∀ b : ↥(centralComplement B),
        ∃ e : Bundle.Trivialization ↥((S : Set ℂ)ᶜ) (hmaps.restrict p _ _), b ∈ e.baseSet)
      (hB : IsFiberType B) : IsFiberType A

/-- The empty central complex arrangement is fiber-type. -/
@[simp] theorem isFiberType_empty {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : IsFiberType (∅ : Finset (ℙ ℂ (Dual ℂ V))) := IsFiberType.empty

/-- Fiber-type status transports along any linear equivalence of finite-dimensional complex normed
vector spaces. -/
theorem IsFiberType.mapCentral {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (e : V ≃ₗ[ℂ] W) {A : Finset (ℙ ℂ (Dual ℂ V))} (hA : IsFiberType A) :
    IsFiberType (HyperplaneArrangement.mapCentral e A) := by
  cases hA with
  | empty => rw [mapCentral_empty]; exact IsFiberType.empty
  | @step _ W' _ _ _ _ _ _ _ B p hsurj hker hmaps S htriv hB =>
    let p' : W →ₗ[ℂ] W' := p.comp e.symm.toLinearMap
    have hker' : finrank ℂ (LinearMap.ker p') = 1 := by
      have hke : LinearMap.ker p' = (LinearMap.ker p).map e.toLinearMap := by
        ext w; simp [p', LinearMap.mem_ker, Submodule.mem_map_equiv]
      rw [hke, (e.submoduleMap (LinearMap.ker p)).symm.finrank_eq, hker]
    have hmaps' : Set.MapsTo p' (centralComplement (HyperplaneArrangement.mapCentral e A))
        (centralComplement B) := fun w hw ↦ hmaps ((mem_centralComplement_mapCentral_iff e A).mp hw)
    refine IsFiberType.step p' (hsurj.comp e.symm.surjective) hker' hmaps' S (fun b ↦ ?_) hB
    obtain ⟨t, hb⟩ := htriv b
    exact ⟨trivialization_comp_homeomorph
      (centralComplementMapHomeomorph e.toContinuousLinearEquiv A).symm (fun _ ↦ rfl) t, hb⟩

/-- Fiber-type status is invariant under linear equivalence of finite-dimensional complex normed
vector spaces. -/
theorem isFiberType_mapCentral_iff {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (e : V ≃ₗ[ℂ] W) (A : Finset (ℙ ℂ (Dual ℂ V))) :
    IsFiberType (mapCentral e A) ↔ IsFiberType A :=
  ⟨fun h ↦ by simpa [mapCentral_symm_mapCentral] using h.mapCentral e.symm, fun h ↦ h.mapCentral e⟩

/-- Every fiber-type complex central arrangement has nonempty complement. -/
theorem IsFiberType.nonempty_centralComplement {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : Finset (ℙ ℂ (Dual ℂ V))}
    (hA : IsFiberType A) : Nonempty ↥(centralComplement A) := by
  induction hA with
  | empty => exact ⟨⟨0, by simp⟩⟩
  | step _ _ _ _ S htriv _ ih =>
    obtain ⟨b⟩ := ih; obtain ⟨e, hb⟩ := htriv b; obtain ⟨z, hz⟩ := S.finite_toSet.exists_notMem
    exact ⟨((e.preimageSingletonHomeomorph hb).symm ⟨z, hz⟩).1⟩

/-- **Falk--Randell / Terao $K(\pi, 1)$ theorem for fiber-type arrangements**: the complement of
every fiber-type complex central hyperplane arrangement is aspherical at every basepoint. -/
theorem IsFiberType.isAspherical_centralComplement {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : Finset (ℙ ℂ (Dual ℂ V))}
    (hA : IsFiberType A) (x : ↥(centralComplement A)) :
    TauCeti.IsAspherical ↥(centralComplement A) x := by
  induction hA with
  | @empty V _ _ _ =>
    let e : ↥(centralComplement (∅ : Finset (ℙ ℂ (Dual ℂ V)))) ≃ₜ ↥(Set.univ : Set V) :=
      Homeomorph.setCongr centralComplement_empty
    have : ContractibleSpace ↥(Set.univ : Set V) :=
      (convex_univ (𝕜 := ℝ) (E := V)).contractibleSpace Set.univ_nonempty
    exact (e.isAspherical_iff x (e x)).mpr (TauCeti.isAspherical_of_contractibleSpace (e x))
  | @step V W _ _ _ _ _ _ A B p _ _ hmaps S htriv _ ih =>
    let pTop : TopCat.of ↥(centralComplement A) ⟶ TopCat.of ↥(centralComplement B) :=
      TopCat.ofHom ⟨hmaps.restrict p _ _,
        (p.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
    have hp := TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (p := pTop) htriv
    let b := pTop x; obtain ⟨e, hb⟩ := htriv b
    let hfib : pTop.fiber b ≃ₜ ↥((S : Set ℂ)ᶜ) := e.preimageSingletonHomeomorph hb
    have hF : TauCeti.IsAspherical (pTop.fiber b) ⟨x, rfl⟩ :=
      (hfib.isAspherical_iff ⟨x, rfl⟩ (hfib ⟨x, rfl⟩)).mpr
        (TauCeti.isAspherical_compl_finite_complex S.finite_toSet (hfib ⟨x, rfl⟩))
    exact TauCeti.TopCat.isAspherical_total_of_isAspherical hp ⟨x, rfl⟩ hF (ih b)
end FiberTypeDef

section QuotientHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma mem_map_mkQ_iff_of_le {S T : Submodule K V} (h : S ≤ T) {v : V} :
    S.mkQ v ∈ T.map S.mkQ ↔ v ∈ T :=
  ⟨fun hv ↦ by obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
               simpa [add_sub_cancel] using Submodule.add_mem T hu
                 (h ((Submodule.Quotient.eq S).mp huv.symm)), Submodule.mem_map_of_mem⟩

private lemma le_ker_rep_of_le_center {A : Finset (ℙ K (Dual K V))} {L : Submodule K V}
    (hL : L ≤ center A) {H : ℙ K (Dual K V)} (hH : H ∈ A) : L ≤ LinearMap.ker H.rep :=
  fun _ hv ↦ mem_hyperplane_iff_rep.mp (center_le_hyperplane hH (hL hv))

private noncomputable def quotPoint {A : Finset (ℙ K (Dual K V))} (L : Submodule K V)
    (hL : L ≤ center A) {H : ℙ K (Dual K V)} (hH : H ∈ A) : ℙ K (Dual K (V ⧸ L)) :=
  Projectivization.mk K (L.liftQ H.rep (le_ker_rep_of_le_center hL hH)) fun hz ↦
    H.rep_ne_zero (LinearMap.ext fun v ↦ by
      simpa using LinearMap.congr_fun hz (Submodule.Quotient.mk v))

private lemma mem_quotPoint_hyperplane_iff {A : Finset (ℙ K (Dual K V))} {L : Submodule K V}
    (hL : L ≤ center A) {H : ℙ K (Dual K V)} (hH : H ∈ A) {v : V} :
    L.mkQ v ∈ hyperplane (quotPoint L hL hH) ↔ v ∈ hyperplane H := by
  change Submodule.Quotient.mk v ∈ hyperplane (quotPoint L hL hH) ↔ _
  rw [quotPoint, hyperplane_mk, LinearMap.mem_ker, Submodule.liftQ_apply, ← mem_hyperplane_iff_rep]

private noncomputable def quotCentral (A : Finset (ℙ K (Dual K V))) (L : Submodule K V)
    (hL : L ≤ center A) : Finset (ℙ K (Dual K (V ⧸ L))) := by
  classical exact A.attach.image fun x ↦ quotPoint L hL x.2

private lemma mem_quotCentral_iff {A : Finset (ℙ K (Dual K V))} {L : Submodule K V}
    (hL : L ≤ center A) {H' : ℙ K (Dual K (V ⧸ L))} :
    H' ∈ quotCentral A L hL ↔ ∃ H, ∃ (hH : H ∈ A), quotPoint L hL hH = H' := by
  classical simp [quotCentral]

private lemma mem_centralComplement_quotCentral_iff {A : Finset (ℙ K (Dual K V))}
    {L : Submodule K V} (hL : L ≤ center A) {v : V} :
    L.mkQ v ∈ centralComplement (quotCentral A L hL) ↔ v ∈ centralComplement A := by
  simp only [mem_centralComplement_iff, mem_quotCentral_iff, forall_exists_index]
  exact ⟨fun h H hH ↦ (mem_quotPoint_hyperplane_iff hL hH).not.mp (h _ H hH rfl),
    fun h _ H hH heq ↦ heq ▸ (mem_quotPoint_hyperplane_iff hL hH).not.mpr (h H hH)⟩

private lemma center_quotCentral (A : Finset (ℙ K (Dual K V))) (L : Submodule K V)
    (hL : L ≤ center A) : center (quotCentral A L hL) = (center A).map L.mkQ := by
  ext q; induction q using Submodule.Quotient.induction_on with | H v =>
  change L.mkQ v ∈ center (quotCentral A L hL) ↔ L.mkQ v ∈ (center A).map L.mkQ
  rw [mem_center_iff, mem_map_mkQ_iff_of_le hL, mem_center_iff]
  exact ⟨fun h H hH ↦ (mem_quotPoint_hyperplane_iff hL hH).mp
      (h _ ((mem_quotCentral_iff hL).mpr ⟨H, hH, rfl⟩)),
    fun h H' hH' ↦ by obtain ⟨H, hH, rfl⟩ := (mem_quotCentral_iff hL).mp hH'
                      exact (mem_quotPoint_hyperplane_iff hL hH).mpr (h H hH)⟩

private lemma essentialize_quotCentral_eq (A : Finset (ℙ K (Dual K V))) (L : Submodule K V)
    (hL : L ≤ center A) :
    let e : ((V ⧸ L) ⧸ center (quotCentral A L hL)) ≃ₗ[K] (V ⧸ center A) :=
      (Submodule.quotEquivOfEq _ _ (center_quotCentral A L hL)).trans
        (Submodule.quotientQuotientEquivQuotient L (center A) hL)
    mapCentral e (essentialize (quotCentral A L hL)) = essentialize A := by
  intro e
  have hpt : ∀ {H : ℙ K (Dual K V)} (hH : H ∈ A),
      mapDual e (essentializePoint (quotCentral A L hL)
        ((mem_quotCentral_iff hL).mpr ⟨H, hH, rfl⟩)) = essentializePoint A hH := fun {H} hH ↦ by
    apply hyperplane_injective; ext q
    induction q using Submodule.Quotient.induction_on with | H v =>
    change (center A).mkQ v ∈ _ ↔ (center A).mkQ v ∈ hyperplane (essentializePoint A hH)
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_essentializePoint,
      hyperplane_essentializePoint, mem_map_mkQ_iff_of_le (center_le_hyperplane hH),
      show e.symm ((center A).mkQ v) = (center (quotCentral A L hL)).mkQ (L.mkQ v) from
        (LinearEquiv.symm_apply_eq e).mpr rfl,
      mem_map_mkQ_iff_of_le (center_le_hyperplane ((mem_quotCentral_iff hL).mpr ⟨H, hH, rfl⟩)),
      mem_quotPoint_hyperplane_iff hL hH]
  ext H'; rw [mem_mapCentral_iff_exists, mem_essentialize_iff]
  refine ⟨?_, fun ⟨H, hH, h⟩ ↦ ⟨_, mem_essentialize_iff.mpr
    ⟨_, (mem_quotCentral_iff hL).mpr ⟨H, hH, rfl⟩, rfl⟩, (hpt hH).trans h⟩⟩
  rintro ⟨K', hK', rfl⟩; obtain ⟨J, hJ, rfl⟩ := mem_essentialize_iff.mp hK'
  obtain ⟨H, hH, rfl⟩ := (mem_quotCentral_iff hL).mp hJ; exact ⟨H, hH, (hpt hH).symm⟩
end QuotientHelpers

section SplittingAndTerao
private lemma exists_splitting_of_finrank_ker_eq_one {V W : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (p : V →ₗ[ℂ] W) (hsurj : Function.Surjective p)
    (hker : finrank ℂ (LinearMap.ker p) = 1) :
    ∃ φ : (W × ℂ) ≃L[ℂ] V, (∀ w t, p (φ (w, t)) = w) ∧
      LinearMap.ker p = Submodule.span ℂ {φ (0, 1)} := by
  obtain ⟨Q, hQ⟩ := (LinearMap.ker p).exists_isCompl
  let eQ : Q ≃ₗ[ℂ] W := (Submodule.quotientEquivOfIsCompl (LinearMap.ker p) Q hQ).symm.trans
    (p.quotKerEquivOfSurjective hsurj)
  let eL : ℂ ≃ₗ[ℂ] ↥(LinearMap.ker p) :=
    LinearEquiv.ofFinrankEq ℂ ↥(LinearMap.ker p) (by rw [Module.finrank_self, hker])
  let φ : (W × ℂ) ≃L[ℂ] V := ((eQ.symm.prodCongr eL).trans
    (Submodule.prodEquivOfIsCompl Q (LinearMap.ker p) hQ.symm)).toContinuousLinearEquiv
  have hp_eQ : ∀ w, p (eQ.symm w : V) = w := fun w ↦ by
    have hmk : (LinearMap.ker p).mkQ (eQ.symm w : V) = (p.quotKerEquivOfSurjective hsurj).symm w :=
      Submodule.mk_quotientEquivOfIsCompl_apply hQ _
    change p.quotKerEquivOfSurjective hsurj ((LinearMap.ker p).mkQ (eQ.symm w : V)) = w
    rw [hmk, LinearEquiv.apply_symm_apply]
  have hu₁ : φ (0, 1) = (eL 1 : V) := by
    change (eQ.symm 0 : V) + (eL 1 : V) = _; rw [map_zero, Submodule.coe_zero, zero_add]
  refine ⟨φ, fun w t ↦ by
      change p ((eQ.symm w : V) + (eL t : V)) = w
      rw [map_add, hp_eQ, LinearMap.mem_ker.mp (eL t).2, add_zero],
    le_antisymm (fun u hu ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hu₁ ▸ (eL 1).2)))⟩
  rw [← show (eL.symm ⟨u, hu⟩) • φ (0, 1) = u by
    rw [hu₁]; change ((eL.symm ⟨u, hu⟩ • eL 1 : ↥(LinearMap.ker p)) : V) = u
    rw [← map_smul, smul_eq_mul, mul_one, eL.apply_symm_apply]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma splitting_mem_hyperplane_iff {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : (W × ℂ) ≃L[ℂ] V) {H : ℙ ℂ (Dual ℂ V)}
    (hne : H.rep (φ (0, 1)) ≠ 0) (w : W) (t : ℂ) :
    φ (w, t) ∈ hyperplane H ↔ t = -(H.rep (φ (w, 0))) / H.rep (φ (0, 1)) := by
  have hsplit : φ (w, t) = φ (w, 0) + t • φ (0, 1) := by
    conv_lhs => rw [show (w, t) = (w, 0) + t • (0, (1 : ℂ)) by ext <;> simp]
    rw [map_add, map_smul]
  rw [mem_hyperplane_iff_rep, hsplit, map_add, map_smul, smul_eq_mul]
  exact ⟨fun h ↦ eq_div_of_mul_eq hne (by linear_combination h),
    fun h ↦ by rw [h]; field_simp [hne]; ring⟩

private lemma isFiberType_of_rank_eq :
    ∀ (r : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (A : Finset (ℙ ℂ (Dual ℂ V))), rank A = r → IsSupersolvable A → IsFiberType A := by
  intro r; induction r with
  | zero => intro V _ _ _ A hr _; rw [(rank_eq_zero_iff A).mp hr]; exact IsFiberType.empty
  | succ k ih =>
    intro V _ _ _ A hr hss; classical
    obtain ⟨X, hco, hXmod, hlocSS⟩ := (isSupersolvable_iff_exists_modular_coatom (by omega)).mp hss
    let A' := localize A X.subspace; have hcA' : center A' = X.subspace := center_localize_flat X
    have hlt : center A < X.subspace := lt_of_le_of_ne X.center_le_subspace fun heq ↦ by
      have h1 := Flat.rank_def X; rw [← heq, ← rank_def] at h1; omega
    obtain ⟨u₀, hu₀X, hu₀not⟩ : ∃ u₀ ∈ X.subspace, u₀ ∉ center A := by
      by_contra h; push Not at h; exact hlt.ne (le_antisymm hlt.le h)
    let L : Submodule ℂ V := Submodule.span ℂ {u₀}
    have hLleX : L ≤ X.subspace := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀X)
    have hLleA' : L ≤ center A' := hcA' ▸ hLleX
    have hLfin : finrank ℂ L = 1 :=
      finrank_span_singleton fun h0 ↦ hu₀not (h0 ▸ Submodule.zero_mem _)
    have hsupX : center A ⊔ L = X.subspace := by
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left : center A ≤ _ ⊔ L)
        fun heq ↦ hu₀not (heq ▸ (le_sup_right : L ≤ _) (Submodule.subset_span rfl)))
      have := Submodule.finrank_mono (sup_le X.center_le_subspace hLleX)
      have := Submodule.finrank_quotient_add_finrank X.subspace
      have := rank_add_finrank_center A; rw [Flat.rank_def] at hco
      exact Submodule.eq_of_le_of_finrank_eq (sup_le X.center_le_subspace hLleX) (by omega)
    have : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
    let _ : NormedAddCommGroup (V ⧸ L) := Submodule.Quotient.normedAddCommGroup L
    let _ : NormedSpace ℂ (V ⧸ L) := Submodule.Quotient.normedSpace L ℂ
    let p : V →ₗ[ℂ] (V ⧸ L) := L.mkQ; let B := quotCentral A' L hLleA'
    have hBft : IsFiberType B := ih (V := V ⧸ L) B
      (by have := congrArg rank (essentialize_quotCentral_eq A' L hLleA')
          simp only [rank_mapCentral, rank_essentialize] at this; rw [this, rank_localize_flat]
          omega)
      (by have := congrArg IsSupersolvable (essentialize_quotCentral_eq A' L hLleA')
          rw [isSupersolvable_mapCentral_iff, isSupersolvable_essentialize_iff,
            isSupersolvable_essentialize_iff] at this; exact this.mpr hlocSS)
    have hmaps : Set.MapsTo p (centralComplement A) (centralComplement B) := fun v hv ↦
      (mem_centralComplement_quotCentral_iff hLleA').mpr
        (centralComplement_mono (localize_subset A X.subspace) hv)
    obtain ⟨φ, hpφ, hker_span⟩ := exists_splitting_of_finrank_ker_eq_one p
      (Submodule.mkQ_surjective L) (by rw [Submodule.ker_mkQ]; exact hLfin)
    have hL_eq : L = Submodule.span ℂ {φ (0, 1)} := (Submodule.ker_mkQ L).symm.trans hker_span
    let ι := {H : ℙ ℂ (Dual ℂ V) // H ∈ A \ A'}
    have hrep_ne : ∀ i : ι, i.1.rep (φ (0, 1)) ≠ 0 := fun i h0 ↦
      (Finset.mem_sdiff.mp i.2).2 (mem_localize_iff.mpr ⟨(Finset.mem_sdiff.mp i.2).1,
        hsupX ▸ sup_le (center_le_hyperplane (Finset.mem_sdiff.mp i.2).1)
          (hL_eq ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (mem_hyperplane_iff_rep.mpr h0)))⟩)
    let s : ι → C(↥(centralComplement B), ℂ) := fun i ↦
      ⟨fun b ↦ -(i.1.rep (φ (b.1, 0))) / i.1.rep (φ (0, 1)),
        ((i.1.rep.continuous_of_finiteDimensional.comp (φ.continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).neg).div_const _⟩
    have hsep : ∀ b i j, i ≠ j → s i b ≠ s j b := fun b i j hij heq ↦ by
      obtain ⟨H₃, hH₃A', hle₃⟩ := (isModularFlat_iff_of_rank_eq_sub_one hco).mp hXmod
        i.1 (Finset.mem_sdiff.mp i.2).1 j.1 (Finset.mem_sdiff.mp j.2).1
        (fun h ↦ hij (Subtype.ext h)) (Finset.mem_sdiff.mp i.2).2 (Finset.mem_sdiff.mp j.2).2
      exact ((mem_centralComplement_quotCentral_iff hLleA').mp
        (show p (φ (b.1, s i b)) ∈ centralComplement B by rw [hpφ]; exact b.2)) H₃ hH₃A'
        (hle₃ ⟨(splitting_mem_hyperplane_iff φ (hrep_ne i) _ _).mpr rfl,
          (splitting_mem_hyperplane_iff φ (hrep_ne j) _ _).mpr heq⟩)
    let E := {q : ↥(centralComplement B) × ℂ // ∀ i : ι, q.2 ≠ s i q.1}
    have hφ_rec : ∀ v : V, φ (p v, (φ.symm v).2) = v := fun v ↦ by
      have := hpφ (φ.symm v).1 (φ.symm v).2; rw [φ.apply_symm_apply] at this
      rw [this]; exact φ.apply_symm_apply v
    let hE : ↥(centralComplement A) ≃ₜ E :=
      { toFun := fun v ↦ ⟨(⟨p v.1, hmaps v.2⟩, (φ.symm v.1).2), fun i hEq ↦
          v.2 i.1 (Finset.mem_sdiff.mp i.2).1
            (hφ_rec v.1 ▸ (splitting_mem_hyperplane_iff φ (hrep_ne i) _ _).mpr hEq)⟩
        invFun := fun q ↦ ⟨φ (q.1.1.1, q.1.2), fun H hHA hmem ↦ by
          by_cases hHA' : H ∈ A'
          · exact ((mem_centralComplement_quotCentral_iff hLleA').mp
              (show p (φ (q.1.1.1, q.1.2)) ∈ centralComplement B by rw [hpφ]; exact q.1.1.2))
              H hHA' hmem
          · exact q.2 ⟨H, Finset.mem_sdiff.mpr ⟨hHA, hHA'⟩⟩
              ((splitting_mem_hyperplane_iff φ (hrep_ne ⟨H, Finset.mem_sdiff.mpr ⟨hHA, hHA'⟩⟩)
                _ _).mp hmem)⟩
        left_inv := fun v ↦ Subtype.ext (hφ_rec v.1)
        right_inv := fun q ↦ Subtype.ext <| Prod.ext (Subtype.ext (hpφ q.1.1.1 q.1.2))
          (by change (φ.symm (φ (q.1.1.1, q.1.2))).2 = q.1.2; rw [φ.symm_apply_apply])
        continuous_toFun :=
          (((p.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp (φ.symm.continuous.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun := (φ.continuous.comp ((continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    refine IsFiberType.step p (Submodule.mkQ_surjective L) (by rw [Submodule.ker_mkQ]; exact hLfin)
      hmaps (stdPuncturesFinset (Fintype.card ι)) (fun b₀ ↦ ?_) hBft
    obtain ⟨e, hb₀⟩ := exists_trivialization_puncturedFamily s hsep b₀
    exact ⟨trivialization_comp_homeomorph hE (fun _ ↦ rfl) e, hb₀⟩

/-- Every supersolvable complex central hyperplane arrangement is fiber-type. -/
theorem IsSupersolvable.isFiberType {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {A : Finset (ℙ ℂ (Dual ℂ V))} (hss : IsSupersolvable A) :
    IsFiberType A := isFiberType_of_rank_eq (rank A) A rfl hss

/-- Every supersolvable complex central hyperplane arrangement has nonempty complement. -/
theorem IsSupersolvable.nonempty_centralComplement {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : Finset (ℙ ℂ (Dual ℂ V))}
    (hss : IsSupersolvable A) : Nonempty ↥(centralComplement A) :=
  hss.isFiberType.nonempty_centralComplement

/-- **Terao / Falk--Randell $K(\pi, 1)$ theorem**: the complement of every supersolvable complex
central hyperplane arrangement (without essentiality restriction) is aspherical at every
basepoint. -/
theorem IsSupersolvable.isAspherical_centralComplement {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : Finset (ℙ ℂ (Dual ℂ V))}
    (hss : IsSupersolvable A) (x : ↥(centralComplement A)) :
    TauCeti.IsAspherical ↥(centralComplement A) x :=
  hss.isFiberType.isAspherical_centralComplement x

private lemma isAspherical_fst_of_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (h : TauCeti.IsAspherical (X × Y) (x, y)) : TauCeti.IsAspherical X x := by
  have := h.pathConnectedSpace
  refine TauCeti.IsAspherical.mk
    ((show Function.Surjective (Prod.fst : X × Y → X) from fun a ↦ ⟨(a, y), rfl⟩).pathConnectedSpace
      continuous_fst) fun n ↦ ?_
  have hprod : Subsingleton (π_ (n + 2) X x × π_ (n + 2) Y y) :=
    (HomotopyGroup.prodEquiv (N := Fin (n + 2)) x y).subsingleton_congr.mp
      (h.subsingleton_homotopyGroup n)
  exact ⟨fun a b ↦ (Prod.mk.inj (hprod.elim (a, 1) (b, 1))).1⟩

/-- **Affine cone descent for $K(\pi, 1)$ asphericity**: if a finite nonzero complex affine
arrangement `A` has a supersolvable cone `cone A`, then `affineComplement A` is aspherical at
every basepoint. -/
theorem isAspherical_affineComplement_of_isSupersolvable_cone {V : Type u} {ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Fintype ι]
    {A : ι → (V →ₗ[ℂ] ℂ) × ℂ} (hA : IsNonzeroAffine A) (hss : IsSupersolvable (cone A))
    (x : ↥(affineComplement A)) : TauCeti.IsAspherical ↥(affineComplement A) x := by
  let y : ↥(({(0 : ℂ)}ᶜ : Set ℂ)) := ⟨1, one_ne_zero⟩
  let h := centralComplementConeHomeomorph hA
  exact isAspherical_fst_of_prod
    ((h.isAspherical_iff (h.symm (x, y)) (x, y)).mp (hss.isAspherical_centralComplement _))

/-- **Coordinate affine cone descent**: if a finite nonzero complex affine arrangement `A` on
`Fin ℓ → ℂ` has supersolvable coordinate cone `coneCoord A`, then `affineComplement A` is
aspherical at every basepoint. -/
theorem isAspherical_affineComplement_of_isSupersolvable_coneCoord {ι : Type*} [Fintype ι]
    {ℓ : ℕ} {A : ι → ((Fin ℓ → ℂ) →ₗ[ℂ] ℂ) × ℂ} (hA : IsNonzeroAffine A)
    (hss : IsSupersolvable (coneCoord A)) (x : ↥(affineComplement A)) :
    TauCeti.IsAspherical ↥(affineComplement A) x :=
  isAspherical_affineComplement_of_isSupersolvable_cone hA
    ((isSupersolvable_mapCentral_iff (snocLinearEquiv ℂ ℓ) (cone A)).mp
      (by rwa [← coneCoord_def])) x
end SplittingAndTerao

/-! ### 5. Positive and negative witnesses -/

section Witnesses
/-- Positive witness: the complex braid arrangement `braidCentral ℂ n` is fiber-type. -/
theorem isFiberType_braidCentral (n : ℕ) : IsFiberType (braidCentral ℂ n) :=
  (isSupersolvable_braidCentral ℂ n).isFiberType

/-- Positive topological witness: the complement of the complex braid arrangement `braidCentral ℂ n`
is aspherical ($K(\pi, 1)$) at every basepoint. -/
theorem isAspherical_centralComplement_braidCentral (n : ℕ)
    (x : ↥(centralComplement (braidCentral ℂ n))) :
    TauCeti.IsAspherical ↥(centralComplement (braidCentral ℂ n)) x :=
  (isSupersolvable_braidCentral ℂ n).isAspherical_centralComplement x

/-- Negative topological witness: the complement of the rank-`1` central hyperplane `{0}` in `ℂ`
is not simply connected. -/
theorem not_simplyConnectedSpace_centralComplement_singleton :
    ¬ SimplyConnectedSpace ↥(centralComplement
      ({Projectivization.mk ℂ (LinearMap.id : Dual ℂ ℂ) one_ne_zero} :
        Finset (ℙ ℂ (Dual ℂ ℂ)))) := fun hsc ↦ by
  have hset : centralComplement
      ({Projectivization.mk ℂ (LinearMap.id : Dual ℂ ℂ) one_ne_zero} :
        Finset (ℙ ℂ (Dual ℂ ℂ))) = ({(0 : ℂ)}ᶜ : Set ℂ) := by ext z; simp [hyperplane_mk]
  exact TauCeti.not_simplyConnectedSpace_compl_singleton_complex 0
    (Homeomorph.setCongr hset).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Sharpness witness for `IsNonzeroAffine`: the degenerate zero affine hyperplane `0 = 0` on
`Fin 2 → ℂ` has empty complement. -/
theorem affineComplement_zero_eq_empty :
    affineComplement (fun _ : Fin 1 ↦ ((0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ), (0 : ℂ))) = ∅ := by
  ext v; simp
end Witnesses

end HyperplaneArrangement
