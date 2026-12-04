module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
public import PaperLib.GroupTheory.GraphOfGroups.GeneralizedBaumslagSolitar
public import PaperLib.GroupTheory.GroupHomology.FiveTerm.ExactSequence
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import TauCeti.GroupTheory.HNNExtension

import PaperLib.GroupTheory.GroupHomology.DimensionShift
import PaperLib.GroupTheory.GroupHomology.HopfFormula.FreeGroup
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import TauCeti.Combinatorics.Graph.Serre.Dist
import TauCeti.GroupTheory.GraphOfGroups.OneEdge
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Rational Homology Euler Characteristic of Finite Graphs of Groups and One-Relator Betti Bounds

This module proves, solely under standard Lean axioms, low-degree rational group homology
dimension bounds for virtually cyclic groups, finite graphs of groups with vertex groups of
rational homological dimension at most `1`, generalized Baumslag–Solitar groups, ascending HNN
extensions of finitely generated free groups, and finitely generated one-relator groups, and
derives homological obstructions showing that no one-relator group on `n ≥ 3` generators is
virtually cyclic, generalized Baumslag–Solitar, or an ascending HNN extension of a finitely
generated free group.

## Main results

* `PaperLib.Module.finrank_alternating_exact_seven`: alternating dimension identity for a
  seven-term exact sequence of finite-dimensional vector spaces over a field.
* `PaperLib.Group.moduleFinite_ratHomology_one_of_isCyclic`,
  `PaperLib.Group.finrank_ratHomology_one_le_one_of_isCyclic`: for any cyclic group `C`,
  `H₁(C, ℚ)` is finite-dimensional of dimension at most `1`.
* `PaperLib.Group.moduleFinite_ratHomology_one_of_isVirtuallyCyclic`,
  `PaperLib.Group.finrank_ratHomology_one_le_one_of_isVirtuallyCyclic`: for any virtually cyclic
  group `G`, `H₁(G, ℚ)` is finite-dimensional of dimension at most `1`.
* `PaperLib.Group.finrank_ratHomology_one_of_isFreeGroup`,
  `PaperLib.Group.isZero_ratHomology_two_of_isFreeGroup`: for any finitely generated free group
  `F`, `H₁(F, ℚ)` has dimension `Nat.card (IsFreeGroup.Generators F)` and `H₂(F, ℚ) = 0`.
* `PaperLib.Group.finrank_ratHomology_presentedGroup_singleton`: for every `n : ℕ` and
  `r : FreeGroup (Fin n)`, `H₁(⟨Fin n | r⟩, ℚ)` and `H₂(⟨Fin n | r⟩, ℚ)` are finite-dimensional
  with `b₂ + n ≤ b₁ + 1`.
* `PaperLib.GraphOfGroups.finrank_ratHomology_euler_piOne`: rational homology Euler characteristic
  identity for a finite connected graph of groups whose vertex groups satisfy `H₂(A_v, ℚ) = 0`
  and whose vertex and edge groups have finite-dimensional `H₁(-, ℚ)`, proved via the cellular
  short exact sequence of the Bass–Serre tree and Shapiro's lemma.
* `PaperLib.Group.finrank_ratHomology_one_eq_two_add_one_of_isGeneralizedBaumslagSolitar`,
  `PaperLib.Group.finrank_ratHomology_one_eq_two_add_one_of_ascendingHNN_freeGroup`:
  every generalized Baumslag–Solitar group and every ascending HNN extension of a finitely
  generated free group satisfies `b₁(G) = b₂(G) + 1`.
* `PaperLib.Group.not_isVirtuallyCyclic_presentedGroup_fin_singleton`,
  `PaperLib.Group.not_isGeneralizedBaumslagSolitar_presentedGroup_fin_singleton`,
  `PaperLib.Group.not_ascendingHNN_freeGroup_presentedGroup_fin_singleton`:
  no one-relator group on `n ≥ 3` generators is virtually cyclic, generalized Baumslag–Solitar, or
  an ascending HNN extension of a finitely generated free group.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer-Verlag, New
  York, 1982, Chapters III and VII. DOI: `10.1007/978-1-4684-9327-6`.
* I. M. Chiswell, *Exact sequences associated with a graph of groups*, J. Pure Appl. Algebra 8
  (1976), no. 1, 63–74. DOI: `10.1016/0022-4049(76)90025-6`.
* J.-P. Serre, *Trees*, Springer Monographs in Mathematics, Springer-Verlag, Berlin, 1980.
  DOI: `10.1007/978-3-642-61856-7`.
-/

namespace PaperLib

public section

open CategoryTheory Limits
open scoped TensorProduct

/-! ### 1. Exact-sequence dimension arithmetic -/

namespace Module

/-- Alternating `Module.finrank` identity for a seven-term exact sequence
`0 → V₆ → V₅ → V₄ → V₃ → V₂ → V₁ → V₀ → 0` of finite-dimensional vector spaces over a field `K`. -/
theorem finrank_alternating_exact_seven {K : Type*} [Field K]
    {V₀ V₁ V₂ V₃ V₄ V₅ V₆ : Type*}
    [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    [AddCommGroup V₃] [Module K V₃] [Module.Finite K V₃]
    [AddCommGroup V₄] [Module K V₄] [Module.Finite K V₄]
    [AddCommGroup V₅] [Module K V₅] [Module.Finite K V₅]
    [AddCommGroup V₆] [Module K V₆] [Module.Finite K V₆]
    (f₆ : V₆ →ₗ[K] V₅) (f₅ : V₅ →ₗ[K] V₄) (f₄ : V₄ →ₗ[K] V₃)
    (f₃ : V₃ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₁) (f₁ : V₁ →ₗ[K] V₀)
    (hinj : Function.Injective f₆)
    (hex₅ : LinearMap.range f₆ = LinearMap.ker f₅)
    (hex₄ : LinearMap.range f₅ = LinearMap.ker f₄)
    (hex₃ : LinearMap.range f₄ = LinearMap.ker f₃)
    (hex₂ : LinearMap.range f₃ = LinearMap.ker f₂)
    (hex₁ : LinearMap.range f₂ = LinearMap.ker f₁)
    (hsurj : Function.Surjective f₁) :
    _root_.Module.finrank K V₆ + _root_.Module.finrank K V₄ +
        _root_.Module.finrank K V₂ + _root_.Module.finrank K V₀ =
      _root_.Module.finrank K V₅ + _root_.Module.finrank K V₃ + _root_.Module.finrank K V₁ := by
  have h6 := f₆.finrank_range_add_finrank_ker
  have h5 := f₅.finrank_range_add_finrank_ker
  have h4 := f₄.finrank_range_add_finrank_ker
  have h3 := f₃.finrank_range_add_finrank_ker
  have h2 := f₂.finrank_range_add_finrank_ker
  have h1 := f₁.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at h6
  rw [← hex₅] at h5
  rw [← hex₄] at h4
  rw [← hex₃] at h3
  rw [← hex₂] at h2
  rw [← hex₁, LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
  omega

end Module

/-! ### 2. Low-degree rational homology of cyclic, virtually cyclic, free, and one-relator groups -/

section LowDegreeHelpers

private noncomputable def ratHomologyIsoOfMulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    groupHomology (Rep.trivial ℚ G ℚ) n ≅ groupHomology (Rep.trivial ℚ H ℚ) n :=
  groupHomology.mapIso e (LinearEquiv.refl ℚ ℚ) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n

private theorem finrank_ratHomology_congr {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) n) =
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ H ℚ) n) :=
  (ratHomologyIsoOfMulEquiv e n).toLinearEquiv.finrank_eq

private theorem moduleFinite_ratHomology_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ)
    [Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) n)] :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ H ℚ) n) :=
  Module.Finite.equiv (ratHomologyIsoOfMulEquiv e n).toLinearEquiv

private theorem isZero_ratHomology_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ)
    (h : IsZero (groupHomology (Rep.trivial ℚ G ℚ) n)) :
    IsZero (groupHomology (Rep.trivial ℚ H ℚ) n) :=
  h.of_iso (ratHomologyIsoOfMulEquiv e n).symm

private noncomputable def ratH1LinearEquivTensorAb (G : Type) [Group G] :
    groupHomology (Rep.trivial ℚ G ℚ) 1 ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization G)) :=
  let eAdd : groupHomology (Rep.trivial ℚ G ℚ) 1 ≃+
      (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization G)) :=
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℚ G ℚ)).trans
      (TensorProduct.comm ℤ (Additive (_root_.Group.Abelianization G)) ℚ).toAddEquiv
  { eAdd with
    map_smul' := fun q x ↦ by
      change eAdd.toAddMonoidHom.toRatLinearMap (q • x) = q • eAdd.toAddMonoidHom.toRatLinearMap x
      exact map_smul eAdd.toAddMonoidHom.toRatLinearMap q x }

private theorem finrank_ratHomology_zero (G : Type) [Group G] :
    _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 0) = 1 ∧
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 0) := by
  let eCoinv : (Rep.coinvariantsFunctor ℚ G).obj (Rep.trivial ℚ G ℚ) ≃ₗ[ℚ] ℚ :=
    LinearEquiv.ofLinearMap
      (Representation.Coinvariants.lift (Rep.trivial ℚ G ℚ).ρ LinearMap.id
        fun _ ↦ LinearMap.ext fun _ ↦ rfl)
      (Representation.Coinvariants.mk (Rep.trivial ℚ G ℚ).ρ)
      (LinearMap.ext fun _ ↦ rfl)
      (Representation.Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)
  let e : groupHomology (Rep.trivial ℚ G ℚ) 0 ≃ₗ[ℚ] ℚ :=
    (groupHomology.H0Iso (Rep.trivial ℚ G ℚ)).toLinearEquiv.trans eCoinv
  exact ⟨e.finrank_eq.trans (_root_.Module.finrank_self ℚ), Module.Finite.equiv e.symm⟩

private noncomputable def freeGroupUnitEquivInt : FreeGroup Unit ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
    (zpowersHom (FreeGroup Unit) (FreeGroup.of ()))
    (FreeGroup.ext_hom _ _ fun u ↦ by cases u; simp)
    (by ext; simp)

private theorem exists_surjective_rat_to_tensor_ab_of_isCyclic (C : Type) [Group C] [IsCyclic C] :
    ∃ f : ℚ →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization C)), Function.Surjective f := by
  obtain ⟨c, hc⟩ := ‹IsCyclic C›
  let f : ℚ →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization C)) :=
    LinearMap.toSpanSingleton ℚ _
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of c))
  refine ⟨f, fun z ↦ ?_⟩
  have hmem : z ∈ LinearMap.range f := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem hx hy
    | tmul q a =>
      obtain ⟨g, hg⟩ := _root_.Group.Abelianization.surjective_of C a.toMul
      obtain ⟨k, rfl⟩ := hc g
      refine ⟨q * (k : ℚ), ?_⟩
      change (q * (k : ℚ)) •
          ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of c)) = q ⊗ₜ[ℤ] a
      have ha : a = k • Additive.ofMul (_root_.Group.Abelianization.of c) := by
        apply Additive.toMul.injective
        rw [← hg, toMul_zsmul, toMul_ofMul, map_zpow]
      rw [ha, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.smul_tmul', zsmul_eq_mul, mul_comm (k : ℚ) q]
  exact hmem

end LowDegreeHelpers

namespace Group

/-- For any cyclic group `C`, `H₁(C, ℚ)` is a finite-dimensional `ℚ`-vector space. -/
theorem moduleFinite_ratHomology_one_of_isCyclic (C : Type) [Group C] [IsCyclic C] :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ C ℚ) 1) := by
  obtain ⟨f, hsurj⟩ := exists_surjective_rat_to_tensor_ab_of_isCyclic C
  have hfin : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization C)) :=
    Module.Finite.of_surjective f hsurj
  exact Module.Finite.equiv (ratH1LinearEquivTensorAb C).symm

/-- For any cyclic group `C`, `dim_ℚ H₁(C, ℚ) ≤ 1`. -/
theorem finrank_ratHomology_one_le_one_of_isCyclic (C : Type) [Group C] [IsCyclic C] :
    _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ C ℚ) 1) ≤ 1 := by
  obtain ⟨f, hsurj⟩ := exists_surjective_rat_to_tensor_ab_of_isCyclic C
  rw [(ratH1LinearEquivTensorAb C).finrank_eq]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa only [_root_.Module.finrank_self] using hle

/-- For any virtually cyclic group `G`, `H₁(G, ℚ)` is finite-dimensional over `ℚ`. -/
theorem moduleFinite_ratHomology_one_of_isVirtuallyCyclic (G : Type) [Group G]
    [_root_.Group.IsVirtuallyCyclic G] :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) := by
  obtain ⟨C, hcyc, hfi⟩ := _root_.Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  have hpos : (C.index : ℕ) ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hunit : IsUnit ((C.index : ℕ) : ℚ) := Ne.isUnit (Nat.cast_ne_zero.mpr hpos)
  have hsurj := groupHomology.cores_surjective_of_isUnit_index
    (A := Rep.trivial ℚ G ℚ) (S := C) hunit 1
  have hfinC : Module.Finite ℚ (groupHomology (Rep.res C.subtype (Rep.trivial ℚ G ℚ)) 1) := by
    have : Module.Finite ℚ (groupHomology (Rep.trivial ℚ C ℚ) 1) :=
      moduleFinite_ratHomology_one_of_isCyclic C
    exact this
  exact Module.Finite.of_surjective _ hsurj

/-- For any virtually cyclic group `G`, `dim_ℚ H₁(G, ℚ) ≤ 1`. -/
theorem finrank_ratHomology_one_le_one_of_isVirtuallyCyclic (G : Type) [Group G]
    [_root_.Group.IsVirtuallyCyclic G] :
    _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) ≤ 1 := by
  obtain ⟨C, hcyc, hfi⟩ := _root_.Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  have hpos : (C.index : ℕ) ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hunit : IsUnit ((C.index : ℕ) : ℚ) := Ne.isUnit (Nat.cast_ne_zero.mpr hpos)
  have hsurj := groupHomology.cores_surjective_of_isUnit_index
    (A := Rep.trivial ℚ G ℚ) (S := C) hunit 1
  have hfinC : Module.Finite ℚ (groupHomology (Rep.res C.subtype (Rep.trivial ℚ G ℚ)) 1) :=
    moduleFinite_ratHomology_one_of_isCyclic C
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  exact hle.trans (finrank_ratHomology_one_le_one_of_isCyclic C)

/-- For any finitely generated free group `F`, `H₁(F, ℚ)` is finite-dimensional of dimension
`Nat.card (IsFreeGroup.Generators F)`. -/
theorem finrank_ratHomology_one_of_isFreeGroup (F : Type) [Group F] [IsFreeGroup F]
    [Finite (IsFreeGroup.Generators F)] :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ F ℚ) 1) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ F ℚ) 1) =
        Nat.card (IsFreeGroup.Generators F) := by
  have _ : Fintype (IsFreeGroup.Generators F) := Fintype.ofFinite _
  let eFG : FreeGroup (IsFreeGroup.Generators F) ≃* F := (IsFreeGroup.toFreeGroup (G := F)).symm
  let e1 : groupHomology (Rep.trivial ℚ (FreeGroup (IsFreeGroup.Generators F)) ℚ) 1 ≃ₗ[ℚ]
      (IsFreeGroup.Generators F →₀ ℚ) :=
    groupHomology.H1FreeGroupLinearEquiv (Rep.trivial ℚ (FreeGroup (IsFreeGroup.Generators F)) ℚ)
  let eTot : groupHomology (Rep.trivial ℚ F ℚ) 1 ≃ₗ[ℚ] (IsFreeGroup.Generators F → ℚ) :=
    (ratHomologyIsoOfMulEquiv eFG.symm 1).toLinearEquiv.trans
      (e1.trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (IsFreeGroup.Generators F)))
  refine ⟨Module.Finite.equiv eTot.symm, ?_⟩
  rw [eTot.finrank_eq, _root_.Module.finrank_pi, Nat.card_eq_fintype_card]

/-- For any free group `F`, `H₂(F, ℚ) = 0`. -/
theorem isZero_ratHomology_two_of_isFreeGroup (F : Type) [Group F] [IsFreeGroup F] :
    IsZero (groupHomology (Rep.trivial ℚ F ℚ) 2) :=
  isZero_ratHomology_of_mulEquiv (IsFreeGroup.toFreeGroup (G := F)).symm 2
    (groupHomology.isZero_freeGroup_add_two (Rep.trivial ℚ (FreeGroup (IsFreeGroup.Generators F)) ℚ)
      0)

/-- For every `n : ℕ` and relator `r : FreeGroup (Fin n)`, the one-relator group
`H = PresentedGroup {r}` has finite-dimensional `H₁(H, ℚ)` and `H₂(H, ℚ)` satisfying
`b₂(H) + n ≤ b₁(H) + 1`. -/
theorem finrank_ratHomology_presentedGroup_singleton (n : ℕ) (r : FreeGroup (Fin n)) :
    let H := PresentedGroup ({r} : Set (FreeGroup (Fin n)))
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ H ℚ) 1) ∧
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ H ℚ) 2) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ H ℚ) 2) + n ≤
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ H ℚ) 1) + 1 := by
  let F := FreeGroup (Fin n)
  let N : Subgroup F := Subgroup.normalClosure ({r} : Set F)
  let A : Rep.{0, 0, 0} ℚ F := Rep.trivial ℚ F ℚ
  -- 1. Identify `A.quotientToCoinvariants N` with `Rep.trivial ℚ (F ⧸ N) ℚ`.
  let eCoinv : (A.quotientToCoinvariants N).V ≃ₗ[ℚ] (Rep.trivial ℚ (F ⧸ N) ℚ).V :=
    LinearEquiv.ofLinearMap
      (Representation.Coinvariants.lift (A.ρ.comp N.subtype) LinearMap.id
        fun _ ↦ LinearMap.ext fun _ ↦ rfl)
      (Representation.Coinvariants.mk (A.ρ.comp N.subtype))
      (LinearMap.ext fun _ ↦ rfl)
      (Representation.Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)
  have heCoinv_comm : ∀ q : F ⧸ N,
      eCoinv.toLinearMap ∘ₗ (A.quotientToCoinvariants N).ρ q =
        (Rep.trivial ℚ (F ⧸ N) ℚ).ρ q ∘ₗ eCoinv.toLinearMap := fun q ↦
    QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun v ↦ by
      obtain ⟨_, rfl⟩ := Representation.Coinvariants.mk_surjective _ v
      rfl
  let eH1Q : groupHomology (A.quotientToCoinvariants N) 1 ≃ₗ[ℚ]
      groupHomology (Rep.trivial ℚ (F ⧸ N) ℚ) 1 :=
    (groupHomology.mapIso (MulEquiv.refl (F ⧸ N)) eCoinv heCoinv_comm 1).toLinearEquiv
  let eH2Q : groupHomology (A.quotientToCoinvariants N) 2 ≃ₗ[ℚ]
      groupHomology (Rep.trivial ℚ (F ⧸ N) ℚ) 2 :=
    (groupHomology.mapIso (MulEquiv.refl (F ⧸ N)) eCoinv heCoinv_comm 2).toLinearEquiv
  -- 2. `H₁(F, ℚ) ≃ₗ[ℚ] (Fin n → ℚ)` has finrank `n`, and `H₂(F, ℚ) = 0`.
  let eH1F : groupHomology A 1 ≃ₗ[ℚ] (Fin n → ℚ) :=
    (groupHomology.H1FreeGroupLinearEquiv A).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin n))
  have hfinF : Module.Finite ℚ (groupHomology A 1) := Module.Finite.equiv eH1F.symm
  have hrankF : _root_.Module.finrank ℚ (groupHomology A 1) = n := by
    rw [eH1F.finrank_eq, _root_.Module.finrank_pi, Fintype.card_fin]
  have hH2F : IsZero (groupHomology A 2) := groupHomology.isZero_freeGroup_add_two A 0
  -- 3. `conjCoinvariants A N 1` is spanned over `ℚ` by the single class of `r`.
  have hrN : r ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton r)
  let rClass : groupHomology.conjCoinvariants A N 1 :=
    (groupHomology.conjCoinvariantsMk A N 1).hom
      ((ratH1LinearEquivTensorAb N).symm
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of (⟨r, hrN⟩ : N))))
  let spanR : ℚ →ₗ[ℚ] groupHomology.conjCoinvariants A N 1 :=
    LinearMap.toSpanSingleton ℚ _ rClass
  have hspanR_surj : Function.Surjective spanR := by
    have hN : N.Normal := inferInstance
    let φ : (ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization N)) →ₗ[ℚ]
        groupHomology.conjCoinvariants A N 1 :=
      (groupHomology.conjCoinvariantsMk A N 1).hom.comp
        (ratH1LinearEquivTensorAb N).symm.toLinearMap
    -- Conjugation invariance: `φ (q ⊗ ofMul (of ⟨g * x * g⁻¹, _⟩)) = φ (q ⊗ ofMul (of x))`.
    have hconj : ∀ (g : F) (x : N) (q : ℚ),
        φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of
            (⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩ : N))) =
          φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of x)) := by
      intro g x q
      let z : groupHomology (Rep.res N.subtype A) 1 :=
        (ratH1LinearEquivTensorAb N).symm
          (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of x))
      have hact : (groupHomology.conjActMap A N g 1).hom z =
          (ratH1LinearEquivTensorAb N).symm
            (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of
              (⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩ : N))) := by
        apply (ratH1LinearEquivTensorAb N).injective
        rw [LinearEquiv.apply_symm_apply]
        change (TensorProduct.comm ℤ (Additive (_root_.Group.Abelianization N)) ℚ)
          (groupHomology.H1AddEquivOfIsTrivial (Rep.res N.subtype A)
            ((groupHomology.conjActMap A N g 1).hom z)) = _
        rw [groupHomology.H1AddEquivOfIsTrivial_conjActMap]
        have hz : groupHomology.H1AddEquivOfIsTrivial (Rep.res N.subtype A) z =
            Additive.ofMul (_root_.Group.Abelianization.of x) ⊗ₜ[ℤ] q := by
          have h1 := (ratH1LinearEquivTensorAb N).apply_symm_apply
            (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of x))
          have h2 : (TensorProduct.comm ℤ (Additive (_root_.Group.Abelianization N)) ℚ)
              (groupHomology.H1AddEquivOfIsTrivial (Rep.res N.subtype A) z) =
              q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of x) := h1
          exact (TensorProduct.comm ℤ (Additive (_root_.Group.Abelianization N)) ℚ).injective h2
        rw [hz, TensorProduct.map_tmul, TensorProduct.comm_tmul]
        have hnc : groupHomology.normalConjHom N g x = ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩ :=
          Subtype.ext (groupHomology.coe_normalConjHom_apply N g x)
        simp [A, hnc]
      have hcoinv : (groupHomology.conjCoinvariantsMk A N 1).hom
          ((groupHomology.conjActMap A N g 1).hom z) =
          (groupHomology.conjCoinvariantsMk A N 1).hom z := by
        rw [groupHomology.conjCoinvariantsMk_def]
        have hρ : (groupHomology.conjActMap A N g 1).hom z =
            (groupHomology.quotientHomologyRep A N 1).ρ (QuotientGroup.mk g) z :=
          (LinearMap.congr_fun (groupHomology.quotientHomologyRep_ρ_mk A N 1 g) z).symm
        rw [hρ]
        exact Representation.Coinvariants.mk_self_apply
          (groupHomology.quotientHomologyRep A N 1).ρ (QuotientGroup.mk g) z
      rw [hact] at hcoinv
      exact hcoinv
    -- Every `x : N` maps into `LinearMap.range spanR` via a normal subgroup `K ≤ N` containing `r`.
    let K : Subgroup F :=
      { carrier := {y : F | ∃ hy : y ∈ N, ∀ q : ℚ,
          φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of (⟨y, hy⟩ : N))) ∈
            LinearMap.range spanR}
        one_mem' := ⟨N.one_mem, fun q ↦ by
          have h0 : (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of (1 : N)) :
              ℚ ⊗[ℤ] Additive (_root_.Group.Abelianization N)) = 0 := by
            rw [map_one, ofMul_one, TensorProduct.tmul_zero]
          change φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of (1 : N))) ∈ _
          rw [h0, map_zero]
          exact zero_mem _⟩
        mul_mem' := by
          rintro y₁ y₂ ⟨hy₁, ih₁⟩ ⟨hy₂, ih₂⟩
          refine ⟨N.mul_mem hy₁ hy₂, fun q ↦ ?_⟩
          have hmul : (⟨y₁ * y₂, N.mul_mem hy₁ hy₂⟩ : N) = ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := rfl
          rw [hmul, map_mul, ofMul_mul, TensorProduct.tmul_add, map_add]
          exact add_mem (ih₁ q) (ih₂ q)
        inv_mem' := by
          rintro y ⟨hy, ih⟩
          refine ⟨N.inv_mem hy, fun q ↦ ?_⟩
          have hinv : (⟨y⁻¹, N.inv_mem hy⟩ : N) = (⟨y, hy⟩ : N)⁻¹ := rfl
          rw [hinv, map_inv, ofMul_inv, TensorProduct.tmul_neg, map_neg]
          exact neg_mem (ih q) }
    have hKnorm : K.Normal :=
      { conj_mem := fun y hy g ↦ by
          rcases hy with ⟨hyN, ih⟩
          refine ⟨hN.conj_mem y hyN g, fun q ↦ ?_⟩
          rw [hconj g ⟨y, hyN⟩ q]
          exact ih q }
    have hNleK : N ≤ K := by
      refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      have hyr : y = r := Set.mem_singleton_iff.mp hy
      rw [hyr]
      refine ⟨hrN, fun q ↦ ⟨q, ?_⟩⟩
      change q • φ ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of ⟨r, hrN⟩)) =
        φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of ⟨r, hrN⟩))
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hmem_of : ∀ (x : N) (q : ℚ),
        φ (q ⊗ₜ[ℤ] Additive.ofMul (_root_.Group.Abelianization.of x)) ∈ LinearMap.range spanR :=
      fun x q ↦ (hNleK x.2).2 q
    -- Conclude surjectivity of `spanR`.
    intro u
    obtain ⟨w, rfl⟩ :=
      (ModuleCat.epi_iff_surjective _).1 (groupHomology.epi_conjCoinvariantsMk A N 1) u
    have hmem : (groupHomology.conjCoinvariantsMk A N 1).hom w ∈ LinearMap.range spanR := by
      let t := ratH1LinearEquivTensorAb N w
      have hw : (groupHomology.conjCoinvariantsMk A N 1).hom w = φ t :=
        (congrArg (groupHomology.conjCoinvariantsMk A N 1).hom
          (LinearEquiv.symm_apply_apply (ratH1LinearEquivTensorAb N) w)).symm
      rw [hw]
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul q a =>
        obtain ⟨x, hx⟩ := _root_.Group.Abelianization.surjective_of N a.toMul
        have ha : a = Additive.ofMul (_root_.Group.Abelianization.of x) := by
          apply Additive.toMul.injective
          rw [toMul_ofMul, hx]
        rw [ha]
        exact hmem_of x q
    exact hmem
  have hfinCoinv : Module.Finite ℚ (groupHomology.conjCoinvariants A N 1) :=
    Module.Finite.of_surjective spanR hspanR_surj
  have hrankCoinv : _root_.Module.finrank ℚ (groupHomology.conjCoinvariants A N 1) ≤ 1 := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hspanR_surj
    simpa only [_root_.Module.finrank_self] using hle
  -- 4. Finite-dimensionality of `H₁(F ⧸ N, ℚ)` and `H₂(F ⧸ N, ℚ)`.
  have hfinH1Q : Module.Finite ℚ (groupHomology (A.quotientToCoinvariants N) 1) :=
    Module.Finite.of_surjective (groupHomology.coinf A N 1).hom
      (groupHomology.coinf_one_surjective A N)
  have hfinH2Q : Module.Finite ℚ (groupHomology (A.quotientToCoinvariants N) 2) :=
    Module.Finite.equiv (groupHomology.transgressionKerLinearEquivOfIsZero A N hH2F).symm
  -- 5. Apply `groupHomology.finrank_H2_quotient_add_finrank_H1`.
  have hrange_zero : _root_.Module.finrank ℚ
      (LinearMap.range (groupHomology.coinf A N 2).hom) = 0 := by
    have hsub : Subsingleton (groupHomology A 2) :=
      (ModuleCat.isZero_iff_subsingleton (M := groupHomology A 2)).1 hH2F
    have hbot : LinearMap.range (groupHomology.coinf A N 2).hom = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
    rw [hbot, finrank_bot]
  have hfive := groupHomology.finrank_H2_quotient_add_finrank_H1 A N
  rw [hrankF, hrange_zero, zero_add] at hfive
  refine ⟨Module.Finite.equiv eH1Q, Module.Finite.equiv eH2Q, ?_⟩
  change _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (F ⧸ N) ℚ) 2) + n ≤
    _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (F ⧸ N) ℚ) 1) + 1
  rw [← eH1Q.finrank_eq, ← eH2Q.finrank_eq]
  omega

end Group

/-! ### 3. Additivity of group homology, permutation decompositions, and tree cellular sequence -/

section TreeHomologyHelpers

private lemma chainsFunctor_map_add (k G : Type) [CommRing k] [Group G]
    {X Y : Rep.{0, 0, 0} k G} (f g : X ⟶ Y) :
    (groupHomology.chainsFunctor k G).map (f + g) =
      (groupHomology.chainsFunctor k G).map f + (groupHomology.chainsFunctor k G).map g := by
  ext n : 2
  apply Finsupp.lhom_ext
  intro x a
  change (Finsupp.mapRange.linearMap (f + g).hom.toLinearMap)
      (Finsupp.lmapDomain X k (fun t : Fin n → G ↦ t) (Finsupp.single x a)) =
    (Finsupp.mapRange.linearMap f.hom.toLinearMap)
      (Finsupp.lmapDomain X k (fun t : Fin n → G ↦ t) (Finsupp.single x a)) +
    (Finsupp.mapRange.linearMap g.hom.toLinearMap)
      (Finsupp.lmapDomain X k (fun t : Fin n → G ↦ t) (Finsupp.single x a))
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  change Finsupp.single x (f.hom a + g.hom a) =
    Finsupp.single x (f.hom a) + Finsupp.single x (g.hom a)
  exact Finsupp.single_add _ _ _

private lemma groupHomology_functor_additive (k G : Type) [CommRing k] [Group G] (n : ℕ) :
    (groupHomology.functor k G n).Additive where
  map_add {X Y f g} := by
    change HomologicalComplex.homologyMap ((groupHomology.chainsFunctor k G).map (f + g)) n =
      HomologicalComplex.homologyMap ((groupHomology.chainsFunctor k G).map f) n +
        HomologicalComplex.homologyMap ((groupHomology.chainsFunctor k G).map g) n
    rw [chainsFunctor_map_add]
    exact (HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_add

private noncomputable def monoidAlgebraLsum {k X M : Type} [CommRing k] [AddCommMonoid M]
    [Module k M] (f : X → k →ₗ[k] M) : MonoidAlgebra k X →ₗ[k] M :=
  (Finsupp.lsum k f).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma monoidAlgebraLsum_single {k X M : Type} [CommRing k] [AddCommMonoid M]
    [Module k M] (f : X → k →ₗ[k] M) (x : X) (r : k) :
    monoidAlgebraLsum f (MonoidAlgebra.single x r) = f x r := by
  simp [monoidAlgebraLsum]

private lemma monoidAlgebra_lhom_ext {k X M : Type} [CommRing k] [AddCommMonoid M]
    [Module k M] {f g : MonoidAlgebra k X →ₗ[k] M}
    (h : ∀ (x : X) (r : k), f (MonoidAlgebra.single x r) = g (MonoidAlgebra.single x r)) :
    f = g :=
  MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext fun r ↦ h x r

/-- For a transitive `G`-set `X` with basepoint `x₀`, `Rep.ofMulAction k G X` is isomorphic to
the induced representation `Rep.ind (MulAction.stabilizer G x₀).subtype (Rep.trivial k _ k)`. -/
private noncomputable def ofMulActionIsoIndOfTransitive {k G X : Type} [CommRing k] [Group G]
    [MulAction G X] (x₀ : X) (htrans : ∀ x : X, ∃ g : G, g • x₀ = x) :
    Rep.ofMulAction k G X ≅
      Rep.ind (MulAction.stabilizer G x₀).subtype
        (Rep.trivial k (MulAction.stabilizer G x₀) k) := by
  let S := MulAction.stabilizer G x₀
  let A := Rep.trivial k S k
  let B := Rep.ofMulAction k G X
  -- Forward map `Ind_S^G k ⟶ k[X]` via Frobenius reciprocity on `1 ↦ single x₀ 1`.
  let unitVec : A ⟶ Rep.res S.subtype B :=
    Rep.ofHom
      ⟨LinearMap.toSpanSingleton k (MonoidAlgebra k X) (MonoidAlgebra.single x₀ (1 : k)),
       fun s ↦ LinearMap.ext fun r ↦ by
        change r • MonoidAlgebra.single x₀ (1 : k) =
          (Representation.ofMulAction k G X s.1) (r • MonoidAlgebra.single x₀ (1 : k))
        rw [map_smul, Representation.ofMulAction_single]
        exact congrArg (fun y ↦ r • MonoidAlgebra.single y (1 : k)) s.2.symm⟩
  let invHom : Rep.ind S.subtype A ⟶ B := (Rep.indResHomEquiv S.subtype A B).symm unitVec
  have hinv_mk : ∀ (h : G) (r : k),
      invHom.hom (Representation.IndV.mk S.subtype A.ρ h r) =
        MonoidAlgebra.single (h⁻¹ • x₀) r := by
    intro h r
    have hgoal : invHom.hom (Representation.IndV.mk S.subtype A.ρ h r) =
        B.ρ h⁻¹ (unitVec.hom r) := by
      simp [invHom, Representation.IndV.mk]
    rw [hgoal]
    change (Representation.ofMulAction k G X h⁻¹) (r • MonoidAlgebra.single x₀ (1 : k)) = _
    rw [map_smul, Representation.ofMulAction_single, MonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
  -- Left-multiplication invariance of `IndV.mk` under `S`.
  have hmk_stab : ∀ (s : S) (h : G) (r : k),
      Representation.IndV.mk S.subtype A.ρ (s.1 * h) r =
        Representation.IndV.mk S.subtype A.ρ h r := by
    intro s h r
    have hself := Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular k G).comp S.subtype) A.ρ) s
      (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] r)
    have hleft : Representation.leftRegular k G s.1 (MonoidAlgebra.single h (1 : k)) =
        MonoidAlgebra.single (s.1 * h) (1 : k) :=
      Representation.ofMulAction_single s.1 h (1 : k)
    have htriv : A.ρ s r = r := rfl
    simpa only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      Subgroup.coe_subtype, hleft, htriv] using hself
  -- Choose `chooseG x : G` with `chooseG x • x₀ = x`.
  let chooseG : X → G := fun x ↦ (htrans x).choose
  have hchooseG : ∀ x : X, chooseG x • x₀ = x := fun x ↦ (htrans x).choose_spec
  have hmk_eq_of_smul : ∀ (g₁ g₂ : G) (r : k), g₁ • x₀ = g₂ • x₀ →
      Representation.IndV.mk S.subtype A.ρ g₁⁻¹ r =
        Representation.IndV.mk S.subtype A.ρ g₂⁻¹ r := by
    intro g₁ g₂ r hEq
    have hs : g₁⁻¹ * g₂ ∈ S := by
      change (g₁⁻¹ * g₂) • x₀ = x₀
      rw [mul_smul, ← hEq, inv_smul_smul]
    have hmul : (⟨g₁⁻¹ * g₂, hs⟩ : S).1 * g₂⁻¹ = g₁⁻¹ := by simp [mul_assoc]
    rw [← hmul, hmk_stab ⟨g₁⁻¹ * g₂, hs⟩ g₂⁻¹ r]
  -- Backward map `k[X] ⟶ Ind_S^G k`: `single x r ↦ IndV.mk (chooseG x)⁻¹ r`.
  let fwdLin : MonoidAlgebra k X →ₗ[k] Representation.IndV S.subtype A.ρ :=
    monoidAlgebraLsum fun x ↦ Representation.IndV.mk S.subtype A.ρ (chooseG x)⁻¹
  let fwdHom : B ⟶ Rep.ind S.subtype A :=
    Rep.ofHom
      ⟨fwdLin, fun g ↦ monoidAlgebra_lhom_ext fun x r ↦ by
        change fwdLin ((Representation.ofMulAction k G X g) (MonoidAlgebra.single x r)) =
          (Representation.ind S.subtype A.ρ g) (fwdLin (MonoidAlgebra.single x r))
        rw [Representation.ofMulAction_single]
        simp only [fwdLin, monoidAlgebraLsum_single, Representation.ind_mk]
        have hsmul : chooseG (g • x) • x₀ = (g * chooseG x) • x₀ := by
          rw [hchooseG, mul_smul, hchooseG]
        simpa only [mul_inv_rev] using hmk_eq_of_smul (chooseG (g • x)) (g * chooseG x) r hsmul⟩
  refine
    { hom := fwdHom
      inv := invHom
      hom_inv_id := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply monoidAlgebra_lhom_ext
        intro x r
        change invHom.hom (fwdHom.hom (MonoidAlgebra.single x r)) = MonoidAlgebra.single x r
        change invHom.hom (monoidAlgebraLsum _ (MonoidAlgebra.single x r)) = _
        rw [monoidAlgebraLsum_single, hinv_mk, inv_inv, hchooseG]
      inv_hom_id := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply Representation.IndV.hom_ext
        intro h
        apply LinearMap.ext
        intro r
        change fwdHom.hom (invHom.hom (Representation.IndV.mk S.subtype A.ρ h r)) =
          Representation.IndV.mk S.subtype A.ρ h r
        rw [hinv_mk]
        change monoidAlgebraLsum _ (MonoidAlgebra.single (h⁻¹ • x₀) r) = _
        rw [monoidAlgebraLsum_single]
        have hsmul : chooseG (h⁻¹ • x₀) • x₀ = h⁻¹ • x₀ := hchooseG (h⁻¹ • x₀)
        simpa only [inv_inv] using hmk_eq_of_smul (chooseG (h⁻¹ • x₀)) h⁻¹ r hsmul }

/-- Decomposing `Hₙ(G, k[X])` across finitely many `G`-orbits via `p : X → ι` (`[Fintype ι]`),
where each fiber `p ⁻¹' {i}` is a single `G`-orbit with basepoint `rep i`. -/
private noncomputable def groupHomologyOfMulActionOrbitEquiv
    {k G X ι : Type} [CommRing k] [Group G] [MulAction G X] [Fintype ι] [DecidableEq ι]
    (p : X → ι) (hp : ∀ (g : G) (x : X), p (g • x) = p x)
    (rep : ι → X) (hrep : ∀ i : ι, p (rep i) = i)
    (horbit : ∀ x : X, ∃ g : G, g • rep (p x) = x) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X) n ≃ₗ[k]
      ∀ i : ι, groupHomology
        (Rep.trivial k (MulAction.stabilizer G (rep i)) k) n := by
  let F := groupHomology.functor k G n
  have hAdd : F.Additive := groupHomology_functor_additive k G n
  let fiber : ι → Type := fun i ↦ {x : X // p x = i}
  let instAct : ∀ i : ι, MulAction G (fiber i) := fun i ↦
    { smul := fun g x ↦ ⟨g • x.1, (hp g x.1).trans x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  let M : ι → Rep.{0, 0, 0} k G := fun i ↦ @Rep.ofMulAction k G _ _ (fiber i) (instAct i)
  let ιMap : ∀ i : ι, M i ⟶ Rep.ofMulAction k G X := fun i ↦
    Rep.ofHom
      ⟨monoidAlgebraLsum fun x : fiber i ↦ MonoidAlgebra.lsingle x.1,
       fun g ↦ monoidAlgebra_lhom_ext fun x r ↦ by
        change monoidAlgebraLsum _
            ((@Representation.ofMulAction k _ G _ (fiber i) (instAct i) g)
              (MonoidAlgebra.single x r)) =
          (Representation.ofMulAction k G X g)
            (monoidAlgebraLsum _ (MonoidAlgebra.single x r))
        rw [Representation.ofMulAction_single, monoidAlgebraLsum_single, monoidAlgebraLsum_single,
          MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single]
        rfl⟩
  let πMap : ∀ i : ι, Rep.ofMulAction k G X ⟶ M i := fun i ↦
    Rep.ofHom
      ⟨monoidAlgebraLsum fun x : X ↦
          if h : p x = i then MonoidAlgebra.lsingle (⟨x, h⟩ : fiber i) else 0,
       fun g ↦ monoidAlgebra_lhom_ext fun x r ↦ by
        change monoidAlgebraLsum _
            ((Representation.ofMulAction k G X g) (MonoidAlgebra.single x r)) =
          (@Representation.ofMulAction k _ G _ (fiber i) (instAct i) g)
            (monoidAlgebraLsum _ (MonoidAlgebra.single x r))
        rw [Representation.ofMulAction_single, monoidAlgebraLsum_single, monoidAlgebraLsum_single]
        by_cases h : p x = i
        · have hg : p (g • x) = i := (hp g x).trans h
          simp only [h, hg, ↓reduceDIte, MonoidAlgebra.lsingle_apply,
            Representation.ofMulAction_single]
          rfl
        · have hg : p (g • x) ≠ i := fun h' ↦ h ((hp g x).symm.trans h')
          simp only [h, hg, ↓reduceDIte, LinearMap.zero_apply, map_zero]⟩
  have hcomp_same : ∀ i : ι, ιMap i ≫ πMap i = 𝟙 (M i) := fun i ↦ by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply monoidAlgebra_lhom_ext
    intro x r
    change (πMap i).hom ((ιMap i).hom (MonoidAlgebra.single x r)) = MonoidAlgebra.single x r
    change monoidAlgebraLsum _ (monoidAlgebraLsum _ (MonoidAlgebra.single x r)) = _
    rw [monoidAlgebraLsum_single, MonoidAlgebra.lsingle_apply, monoidAlgebraLsum_single]
    simp only [x.2, ↓reduceDIte]
    rfl
  have hcomp_ne : ∀ {i j : ι}, i ≠ j → ιMap i ≫ πMap j = 0 := fun {i j} hij ↦ by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply monoidAlgebra_lhom_ext
    intro x r
    change (πMap j).hom ((ιMap i).hom (MonoidAlgebra.single x r)) = 0
    change monoidAlgebraLsum _ (monoidAlgebraLsum _ (MonoidAlgebra.single x r)) = 0
    have hne : p x.1 ≠ j := by rw [x.2]; exact hij
    rw [monoidAlgebraLsum_single, MonoidAlgebra.lsingle_apply, monoidAlgebraLsum_single]
    simp only [hne, ↓reduceDIte, LinearMap.zero_apply]
  have hsum_id : (∑ i : ι, πMap i ≫ ιMap i) = 𝟙 (Rep.ofMulAction k G X) := by
    apply Rep.hom_ext
    rw [Rep.sum_hom]
    apply Representation.IntertwiningMap.ext
    apply monoidAlgebra_lhom_ext
    intro x r
    have hsum_apply : ∀ (s : Finset ι)
        (f : ι → (Rep.ofMulAction k G X).ρ.IntertwiningMap (Rep.ofMulAction k G X).ρ),
        (∑ i ∈ s, f i).toLinearMap (MonoidAlgebra.single x r) =
          ∑ i ∈ s, (f i).toLinearMap (MonoidAlgebra.single x r) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((f a).toLinearMap (MonoidAlgebra.single x r) + ·) ih
    rw [hsum_apply]
    change (∑ i : ι, (ιMap i).hom ((πMap i).hom (MonoidAlgebra.single x r))) =
      MonoidAlgebra.single x r
    rw [Finset.sum_eq_single (p x)]
    · change monoidAlgebraLsum _ (monoidAlgebraLsum _ (MonoidAlgebra.single x r)) = _
      rw [monoidAlgebraLsum_single]
      simp only [↓reduceDIte, MonoidAlgebra.lsingle_apply, monoidAlgebraLsum_single]
    · intro i _ hi
      have hne : p x ≠ i := Ne.symm hi
      change monoidAlgebraLsum _ (monoidAlgebraLsum _ (MonoidAlgebra.single x r)) = 0
      rw [monoidAlgebraLsum_single]
      simp only [hne, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  -- Direct-sum `LinearEquiv` for `F = groupHomology.functor k G n`.
  let eSplit : groupHomology (Rep.ofMulAction k G X) n ≃ₗ[k]
      ∀ i : ι, groupHomology (M i) n :=
    { toFun := fun v i ↦ (F.map (πMap i)).hom v
      map_add' := fun u v ↦ funext fun i ↦ map_add _ u v
      map_smul' := fun c v ↦ funext fun i ↦ map_smul _ c v
      invFun := fun f ↦ ∑ i : ι, (F.map (ιMap i)).hom (f i)
      left_inv := fun v ↦ by
        have hFsum : (∑ i : ι, F.map (πMap i) ≫ F.map (ιMap i)) = 𝟙 (F.obj _) := by
          calc ∑ i : ι, F.map (πMap i) ≫ F.map (ιMap i)
              = ∑ i : ι, F.map (πMap i ≫ ιMap i) := by
                refine Finset.sum_congr rfl fun i _ ↦ (F.map_comp _ _).symm
            _ = F.map (∑ i : ι, πMap i ≫ ιMap i) := (F.map_sum _ _).symm
            _ = 𝟙 _ := by rw [hsum_id, F.map_id]
        have hv := congrArg (fun m : F.obj _ ⟶ F.obj _ ↦ m.hom v) hFsum
        simpa [ModuleCat.hom_sum, ModuleCat.hom_comp] using hv
      right_inv := fun f ↦ funext fun j ↦ by
        dsimp only
        rw [map_sum, Finset.sum_eq_single j]
        · have hj : F.map (ιMap j) ≫ F.map (πMap j) = 𝟙 (F.obj (M j)) := by
            rw [← F.map_comp, hcomp_same j, F.map_id]
          simpa [ModuleCat.hom_comp] using
            congrArg (fun m : F.obj (M j) ⟶ F.obj (M j) ↦ m.hom (f j)) hj
        · intro i _ hij
          have h0 : F.map (ιMap i) ≫ F.map (πMap j) = 0 := by
            rw [← F.map_comp, hcomp_ne hij, F.map_zero]
          simpa [ModuleCat.hom_comp] using
            congrArg (fun m : F.obj (M i) ⟶ F.obj (M j) ↦ m.hom (f i)) h0
        · intro h
          exact (h (Finset.mem_univ _)).elim }
  -- Identify each fiber's homology with `Hₙ(stabilizer G (rep i), k)` via Shapiro's lemma.
  let eFiber : ∀ i : ι, groupHomology (M i) n ≃ₗ[k]
      groupHomology (Rep.trivial k (MulAction.stabilizer G (rep i)) k) n := fun i ↦ by
    let x₀ : fiber i := ⟨rep i, hrep i⟩
    have htrans : ∀ x : fiber i, ∃ g : G, (instAct i).smul g x₀ = x := fun x ↦ by
      obtain ⟨g, hg⟩ := horbit x.1
      rw [x.2] at hg
      exact ⟨g, Subtype.ext hg⟩
    let isoInd := @ofMulActionIsoIndOfTransitive k G (fiber i) _ _ (instAct i) x₀ htrans
    let S₁ := @MulAction.stabilizer G (fiber i) _ (instAct i) x₀
    let S₂ := MulAction.stabilizer G (rep i)
    have hSeq : S₁ = S₂ := by
      ext g
      change (instAct i).smul g x₀ = x₀ ↔ g • rep i = rep i
      exact Subtype.ext_iff
    let eS : S₁ ≃* S₂ := MulEquiv.subgroupCongr hSeq
    let isoShap := (F.mapIso isoInd).trans (groupHomology.indIso S₁ (Rep.trivial k S₁ k) n)
    let isoTriv := groupHomology.mapIso (A := Rep.trivial k S₁ k) (B := Rep.trivial k S₂ k)
      eS (LinearEquiv.refl k k) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
    exact (isoShap.trans isoTriv).toLinearEquiv
  exact eSplit.trans (LinearEquiv.piCongrRight eFiber)

/-- Cellular boundary map `∂ : (E⁺ →₀ ℚ) →ₗ[ℚ] (T.V →₀ ℚ)` on a Serre graph `T` with orientation
predicate `pos : T.E → Prop`. -/
private noncomputable def treeBoundaryLinearMap (T : TauCeti.SerreGraph.{0, 0}) (pos : T.E → Prop) :
    ({d : T.E // pos d} →₀ ℚ) →ₗ[ℚ] (T.V →₀ ℚ) :=
  Finsupp.lsum ℚ fun d ↦
    LinearMap.toSpanSingleton ℚ (T.V →₀ ℚ)
      (Finsupp.single (T.tgt d.1) (1 : ℚ) - Finsupp.single (T.src d.1) (1 : ℚ))

/-- Cellular augmentation map `ε : (T.V →₀ ℚ) →ₗ[ℚ] ℚ`. -/
private noncomputable def treeAugmentationLinearMap (T : TauCeti.SerreGraph.{0, 0}) :
    (T.V →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ ↦ LinearMap.id

private lemma treeAugmentation_comp_treeBoundary (T : TauCeti.SerreGraph.{0, 0})
    (pos : T.E → Prop) :
    (treeAugmentationLinearMap T).comp (treeBoundaryLinearMap T pos) = 0 := by
  apply Finsupp.lhom_ext
  intro d r
  change treeAugmentationLinearMap T (treeBoundaryLinearMap T pos (Finsupp.single d r)) = 0
  rw [treeBoundaryLinearMap, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_smul,
    map_sub]
  simp [treeAugmentationLinearMap]

private lemma treeAugmentation_surjective (T : TauCeti.SerreGraph.{0, 0}) (x₀ : T.V) :
    Function.Surjective (treeAugmentationLinearMap T) := fun q ↦
  ⟨Finsupp.single x₀ q, by simp [treeAugmentationLinearMap]⟩

/-- Connectedness implies `ker ε ≤ range ∂` when `pos` selects at least one dart of each geometric
edge of `T`. -/
private lemma ker_treeAugmentation_le_range_treeBoundary (T : TauCeti.SerreGraph.{0, 0})
    (hconn : T.Connected) (pos : T.E → Prop) (hpos : ∀ d : T.E, pos d ∨ pos (T.rev d)) :
    LinearMap.ker (treeAugmentationLinearMap T) ≤
      LinearMap.range (treeBoundaryLinearMap T pos) := by
  obtain ⟨x₀⟩ := (T.connected_iff.mp hconn).1
  have hdiff : ∀ x : T.V,
      Finsupp.single x (1 : ℚ) - Finsupp.single x₀ (1 : ℚ) ∈
        LinearMap.range (treeBoundaryLinearMap T pos) := by
    intro x
    obtain ⟨p⟩ := (T.preconnected_iff.mp (T.connected_iff.mp hconn).2) x₀ x
    induction p with
    | nil =>
      rw [sub_self]
      exact zero_mem _
    | @cons y z q e ih =>
      have hstep : Finsupp.single z (1 : ℚ) - Finsupp.single y (1 : ℚ) ∈
          LinearMap.range (treeBoundaryLinearMap T pos) := by
        rcases hpos e.1 with h | h
        · refine ⟨Finsupp.single ⟨e.1, h⟩ (1 : ℚ), ?_⟩
          simp [treeBoundaryLinearMap, e.2.1, e.2.2]
        · refine ⟨Finsupp.single ⟨T.rev e.1, h⟩ (-1 : ℚ), ?_⟩
          simp only [treeBoundaryLinearMap, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
            neg_smul, one_smul, T.src_rev, T.tgt_rev, e.2.1, e.2.2, neg_sub]
      have hdecomp : Finsupp.single z (1 : ℚ) - Finsupp.single x₀ (1 : ℚ) =
          (Finsupp.single z (1 : ℚ) - Finsupp.single y (1 : ℚ)) +
            (Finsupp.single y (1 : ℚ) - Finsupp.single x₀ (1 : ℚ)) := by abel
      rw [hdecomp]
      exact add_mem hstep ih
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have hsum : f =
      ∑ x ∈ f.support, f x • (Finsupp.single x (1 : ℚ) - Finsupp.single x₀ (1 : ℚ)) := by
    have hf_eq : f = ∑ x ∈ f.support, f x • Finsupp.single x (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have haug : ∑ x ∈ f.support, f x = 0 := by
      simpa only [treeAugmentationLinearMap, Finsupp.lsum_apply, Finsupp.sum, LinearMap.id_apply]
        using hf
    calc f = ∑ x ∈ f.support, f x • Finsupp.single x (1 : ℚ) -
              (∑ x ∈ f.support, f x) • Finsupp.single x₀ (1 : ℚ) := by
            rw [haug, zero_smul, sub_zero, ← hf_eq]
      _ = ∑ x ∈ f.support, f x • (Finsupp.single x (1 : ℚ) - Finsupp.single x₀ (1 : ℚ)) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ (smul_sub _ _ _).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (hdiff x)

/-- Acyclicity of a tree `T` implies that `∂ : (E⁺ →₀ ℚ) →ₗ[ℚ] (T.V →₀ ℚ)` is injective whenever
`pos` picks at most one dart from every geometric edge (`∀ d, pos d → ¬ pos (T.rev d)`). -/
private lemma treeBoundary_injective (T : TauCeti.SerreGraph.{0, 0})
    (htree : T.IsTree) (pos : T.E → Prop) (hdisj : ∀ d : T.E, pos d → ¬ pos (T.rev d)) :
    Function.Injective (treeBoundaryLinearMap T pos) := by
  classical
  obtain ⟨x₀⟩ := (T.connected_iff.mp htree.connected).1
  -- In a tree, for every dart `e : T.E`, the distances `T.dist x₀ (T.src e)` and
  -- `T.dist x₀ (T.tgt e)` differ by `1`, and the dart entering the farther endpoint is the unique
  -- last dart of the unique reduced path from `x₀` to that endpoint.
  have hstep : ∀ (e : T.E),
      (T.dist x₀ (T.tgt e) = T.dist x₀ (T.src e) + 1 ∧
        ∃ p : T.Path x₀ (T.tgt e), TauCeti.SerreGraph.Path.IsReduced T p ∧
          (TauCeti.SerreGraph.Path.darts T p).getLast? = some e) ∨
      (T.dist x₀ (T.src e) = T.dist x₀ (T.tgt e) + 1 ∧
        ∃ p : T.Path x₀ (T.src e), TauCeti.SerreGraph.Path.IsReduced T p ∧
          (TauCeti.SerreGraph.Path.darts T p).getLast? = some (T.rev e)) := by
    intro e
    obtain ⟨p₀⟩ := (T.preconnected_iff.mp (T.connected_iff.mp htree.connected).2) x₀ (T.src e)
    let p := TauCeti.SerreGraph.Path.reduce T p₀
    have hp : TauCeti.SerreGraph.Path.IsReduced T p := TauCeti.SerreGraph.Path.isReduced_reduce T p₀
    have hplen : T.dist x₀ (T.src e) = p.length := htree.isAcyclic.dist_eq_length hp
    by_cases hred : TauCeti.SerreGraph.Path.IsReduced T (p.cons (T.dart e))
    · left
      refine ⟨?_, p.cons (T.dart e), hred, ?_⟩
      · rw [htree.isAcyclic.dist_eq_length hred, Quiver.Path.length_cons, hplen]
      · simp [TauCeti.SerreGraph.Path.darts_cons]
    · right
      -- `p` is reduced while `p.cons (T.dart e)` is not, so the last dart of `p` is `T.rev e`.
      revert hp hplen hred
      cases p with
      | nil =>
        intro _ _ hred
        exact (hred (TauCeti.SerreGraph.Path.isReduced_toPath T (T.dart e))).elim
      | @cons y z q d =>
        intro hp hplen hred
        have hq : TauCeti.SerreGraph.Path.IsReduced T q :=
          TauCeti.SerreGraph.Path.IsReduced.of_cons T hp
        have hd_rev : d.1 = T.rev e := by
          by_contra hne
          apply hred
          rw [TauCeti.SerreGraph.Path.isReduced_cons_cons]
          exact ⟨hp, fun hrev ↦ hne (by rw [← T.rev_rev d.1, ← hrev, T.dart_val])⟩
        have hy : y = T.tgt e := by
          rw [← d.2.1, hd_rev, T.src_rev]
        subst hy
        have hqlen : T.dist x₀ (T.tgt e) = q.length := htree.isAcyclic.dist_eq_length hq
        refine ⟨?_, q.cons d, hp, ?_⟩
        · rw [hplen, Quiver.Path.length_cons, hqlen]
        · simp [TauCeti.SerreGraph.Path.darts_cons, hd_rev]
  -- Prove injectivity by contradiction on a nonzero `c ∈ ker ∂`.
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  by_contra hc_ne
  have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
  let wt : {d : T.E // pos d} → ℕ := fun d ↦ max (T.dist x₀ (T.src d.1)) (T.dist x₀ (T.tgt d.1))
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image c.support wt hsupp
  -- Identify the farther endpoint `w` of `d₀` and the unique last dart `e₀` entering `w`.
  have hfar : ∃ (w : T.V) (e₀ : T.E),
      (w = T.tgt d₀.1 ∧ e₀ = d₀.1 ∧ T.dist x₀ w = wt d₀ ∧
        T.dist x₀ (T.src d₀.1) + 1 = T.dist x₀ w ∧
        ∃ p : T.Path x₀ w, TauCeti.SerreGraph.Path.IsReduced T p ∧
          (TauCeti.SerreGraph.Path.darts T p).getLast? = some e₀) ∨
      (w = T.src d₀.1 ∧ e₀ = T.rev d₀.1 ∧ T.dist x₀ w = wt d₀ ∧
        T.dist x₀ (T.tgt d₀.1) + 1 = T.dist x₀ w ∧
        ∃ p : T.Path x₀ w, TauCeti.SerreGraph.Path.IsReduced T p ∧
          (TauCeti.SerreGraph.Path.darts T p).getLast? = some e₀) := by
    rcases hstep d₀.1 with ⟨hdist, p, hp, hlast⟩ | ⟨hdist, p, hp, hlast⟩
    · refine ⟨T.tgt d₀.1, d₀.1, Or.inl ⟨rfl, rfl, ?_, hdist.symm, p, hp, hlast⟩⟩
      simp only [wt, hdist]; omega
    · refine ⟨T.src d₀.1, T.rev d₀.1, Or.inr ⟨rfl, rfl, ?_, hdist.symm, p, hp, hlast⟩⟩
      simp only [wt, hdist]; omega
  obtain ⟨w, e₀, hcase⟩ := hfar
  -- Any `d ∈ c.support` incident to `w` must equal `d₀`.
  have huniq : ∀ d ∈ c.support, (T.tgt d.1 = w ∨ T.src d.1 = w) → d = d₀ := by
    intro d hd hinc
    have hle : wt d ≤ wt d₀ := hd₀_max d hd
    have hdist_w : T.dist x₀ w = wt d₀ := by
      rcases hcase with ⟨_, _, hw, _, _⟩ | ⟨_, _, hw, _, _⟩ <;> exact hw
    obtain ⟨p₀, hp₀, hlast₀⟩ : ∃ p : T.Path x₀ w, TauCeti.SerreGraph.Path.IsReduced T p ∧
        (TauCeti.SerreGraph.Path.darts T p).getLast? = some e₀ := by
      rcases hcase with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h
    have he_eq : d.1 = e₀ ∨ T.rev d.1 = e₀ := by
      rcases hinc with htgt | hsrc
      · rcases hstep d.1 with ⟨hdist, p, hp, hlast⟩ | ⟨hdist, _, _, _⟩
        · subst htgt
          have hp_eq : p = p₀ := htree.isAcyclic.eq_of_isReduced hp hp₀
          rw [hp_eq, hlast₀] at hlast
          exact Or.inl (Option.some.inj hlast).symm
        · exfalso
          have h1 : T.dist x₀ (T.src d.1) ≤ wt d := le_max_left _ _
          rw [htgt, hdist_w] at hdist
          omega
      · rcases hstep d.1 with ⟨hdist, _, _, _⟩ | ⟨hdist, p, hp, hlast⟩
        · exfalso
          have h1 : T.dist x₀ (T.tgt d.1) ≤ wt d := le_max_right _ _
          rw [hsrc, hdist_w] at hdist
          omega
        · subst hsrc
          have hp_eq : p = p₀ := htree.isAcyclic.eq_of_isReduced hp hp₀
          rw [hp_eq, hlast₀] at hlast
          exact Or.inr (Option.some.inj hlast).symm
    rcases hcase with ⟨_, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩
    · rcases he_eq with h | h
      · exact Subtype.ext h
      · exfalso
        exact hdisj d.1 d.2 (h.symm ▸ d₀.2)
    · rcases he_eq with h | h
      · exfalso
        exact hdisj d₀.1 d₀.2 (h ▸ d.2)
      · exact Subtype.ext (T.rev_injective h)
  -- Evaluate `(∂ c) w = 0` to deduce `c d₀ = 0`, contradicting `d₀ ∈ c.support`.
  have hzero : (treeBoundaryLinearMap T pos c) w = 0 := by
    rw [LinearMap.mem_ker.mp hc, Finsupp.zero_apply]
  have heval : (treeBoundaryLinearMap T pos c) w =
      ∑ d ∈ c.support,
        c d * ((Finsupp.single (T.tgt d.1) (1 : ℚ)) w -
          (Finsupp.single (T.src d.1) (1 : ℚ)) w) := by
    rw [treeBoundaryLinearMap, Finsupp.lsum_apply, Finsupp.sum, ← Finsupp.applyAddHom_apply,
      map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [LinearMap.toSpanSingleton_apply]
  rw [heval, Finset.sum_eq_single d₀] at hzero
  · have hcoeff : (Finsupp.single (T.tgt d₀.1) (1 : ℚ)) w -
        (Finsupp.single (T.src d₀.1) (1 : ℚ)) w ≠ 0 := by
      have hne_end : T.src d₀.1 ≠ T.tgt d₀.1 := by
        intro heq
        rcases hcase with ⟨rfl, _, _, hdist, _⟩ | ⟨rfl, _, _, hdist, _⟩ <;>
          rw [heq] at hdist <;> omega
      rcases hcase with ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩
      · simp [hne_end]
      · simp [Ne.symm hne_end]
    have hc0 : c d₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hcoeff
    exact (Finsupp.mem_support_iff.mp hd₀_mem) hc0
  · intro d hd hne
    have hnot : ¬ (T.tgt d.1 = w ∨ T.src d.1 = w) := fun hinc ↦ hne (huniq d hd hinc)
    push Not at hnot
    simp [hnot.1, hnot.2]
  · intro h
    exact (h hd₀_mem).elim

end TreeHomologyHelpers

/-! ### 4. Rational homology Euler characteristic of finite graphs of groups -/

namespace GraphOfGroups

/-- Seven-term rational homology Euler characteristic identity for any short exact sequence
`0 → X₁ → X₂ → X₃ → 0` in `Rep ℚ G` with `H₂(G, X₂) = 0`. -/
private lemma finrank_euler_of_shortExact_ratHomology {G : Type} [Group G]
    (S : ShortComplex (Rep.{0, 0, 0} ℚ G)) (hSE : S.ShortExact)
    (hH2 : Subsingleton (groupHomology S.X₂ 2))
    [Module.Finite ℚ (groupHomology S.X₁ 1)] [Module.Finite ℚ (groupHomology S.X₂ 1)]
    [Module.Finite ℚ (groupHomology S.X₁ 0)] [Module.Finite ℚ (groupHomology S.X₂ 0)] :
    Module.Finite ℚ (groupHomology S.X₃ 1) ∧ Module.Finite ℚ (groupHomology S.X₃ 2) ∧
      _root_.Module.finrank ℚ (groupHomology S.X₃ 2) +
          _root_.Module.finrank ℚ (groupHomology S.X₂ 1) +
          _root_.Module.finrank ℚ (groupHomology S.X₁ 0) +
          _root_.Module.finrank ℚ (groupHomology S.X₃ 0) =
        _root_.Module.finrank ℚ (groupHomology S.X₁ 1) +
          _root_.Module.finrank ℚ (groupHomology S.X₃ 1) +
          _root_.Module.finrank ℚ (groupHomology S.X₂ 0) := by
  let f₆ : groupHomology S.X₃ 2 →ₗ[ℚ] groupHomology S.X₁ 1 := (groupHomology.δ hSE 2 1 rfl).hom
  let f₅ : groupHomology S.X₁ 1 →ₗ[ℚ] groupHomology S.X₂ 1 :=
    (groupHomology.map (MonoidHom.id G) S.f 1).hom
  let f₄ : groupHomology S.X₂ 1 →ₗ[ℚ] groupHomology S.X₃ 1 :=
    (groupHomology.map (MonoidHom.id G) S.g 1).hom
  let f₃ : groupHomology S.X₃ 1 →ₗ[ℚ] groupHomology S.X₁ 0 := (groupHomology.δ hSE 1 0 rfl).hom
  let f₂ : groupHomology S.X₁ 0 →ₗ[ℚ] groupHomology S.X₂ 0 :=
    (groupHomology.map (MonoidHom.id G) S.f 0).hom
  let f₁ : groupHomology S.X₂ 0 →ₗ[ℚ] groupHomology S.X₃ 0 :=
    (groupHomology.map (MonoidHom.id G) S.g 0).hom
  have hex₆ : LinearMap.range (groupHomology.map (MonoidHom.id G) S.g 2).hom = LinearMap.ker f₆ :=
    (groupHomology.mapShortComplex₃_exact hSE (i := 2) (j := 1) rfl).moduleCat_range_eq_ker
  have hinj₆ : Function.Injective f₆ := by
    rw [← LinearMap.ker_eq_bot, ← hex₆, Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  have hex₅ : LinearMap.range f₆ = LinearMap.ker f₅ :=
    (groupHomology.mapShortComplex₁_exact hSE (i := 2) (j := 1) rfl).moduleCat_range_eq_ker
  have hex₄ : LinearMap.range f₅ = LinearMap.ker f₄ :=
    (groupHomology.mapShortComplex₂_exact hSE 1).moduleCat_range_eq_ker
  have hex₃ : LinearMap.range f₄ = LinearMap.ker f₃ :=
    (groupHomology.mapShortComplex₃_exact hSE (i := 1) (j := 0) rfl).moduleCat_range_eq_ker
  have hex₂ : LinearMap.range f₃ = LinearMap.ker f₂ :=
    (groupHomology.mapShortComplex₁_exact hSE (i := 1) (j := 0) rfl).moduleCat_range_eq_ker
  have hex₁ : LinearMap.range f₂ = LinearMap.ker f₁ :=
    (groupHomology.mapShortComplex₂_exact hSE 0).moduleCat_range_eq_ker
  have hsurj₁ : Function.Surjective f₁ := by
    have : Epi S.g := hSE.epi_g
    have : Epi (groupHomology.map (MonoidHom.id G) S.g 0) := groupHomology.epi_map_0_of_epi S.g
    exact (ModuleCat.epi_iff_surjective _).1 this
  have hfin2 : Module.Finite ℚ (groupHomology S.X₃ 2) := Module.Finite.of_injective f₆ hinj₆
  have hfin1 : Module.Finite ℚ (groupHomology S.X₃ 1) := by
    have : Module.Finite ℚ (LinearMap.ker f₃) := hex₃ ▸ Module.Finite.range f₄
    have : Module.Finite ℚ (groupHomology S.X₃ 1 ⧸ LinearMap.ker f₃) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange f₃).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f₃)
  exact ⟨hfin1, hfin2, Module.finrank_alternating_exact_seven f₆ f₅ f₄ f₃ f₂ f₁
    hinj₆ hex₅ hex₄ hex₃ hex₂ hex₁ hsurj₁⟩

/-- **Rational Homology Euler Characteristic of a Finite Graph of Groups**
(Chiswell 1976, *J. Pure Appl. Algebra* 8, 63–74; Brown, *Cohomology of Groups*, Ch. VII):
for any connected Serre graph `Γ` with finitely many vertices and darts, any graph of groups `𝔸`
over `Γ`, and any base vertex `a : Γ.V`, if every vertex group satisfies `H₂(A_v, ℚ) = 0` and
every vertex and edge group has finite-dimensional `H₁(-, ℚ)`, then `H₁(π₁(𝔸, a), ℚ)` and
`H₂(π₁(𝔸, a), ℚ)` are finite-dimensional over `ℚ` and satisfy
`b₂(π₁) + ∑ v, b₁(A_v) + |GeomEdge| + 1 = ∑ y, b₁(A_y) + b₁(π₁) + |V|`. -/
theorem finrank_ratHomology_euler_piOne {Γ : TauCeti.SerreGraph.{0, 0}} (hconn : Γ.Connected)
    [Finite Γ.V] [Finite Γ.E] (𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} Γ) (a : Γ.V)
    (hH2 : ∀ v : Γ.V, IsZero (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 2))
    (hfinV : ∀ v : Γ.V, Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1))
    (hfinE : ∀ y : Γ.GeomEdge,
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1)) :
    let G := 𝔸.π₁ a
    let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
    let _ : Fintype Γ.GeomEdge := Fintype.ofFinite Γ.GeomEdge
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) ∧
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) +
          (∑ v : Γ.V,
            _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1)) +
          Fintype.card Γ.GeomEdge + 1 =
        (∑ y : Γ.GeomEdge,
          _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1)) +
          _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) +
          Fintype.card Γ.V := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let _ : Fintype Γ.GeomEdge := Fintype.ofFinite Γ.GeomEdge
  let G := 𝔸.π₁ a
  let T := 𝔸.bassSerreGraph a
  have htree : T.IsTree := 𝔸.bassSerreGraph_isTree a
  -- 1. Choose a representative dart `repDart y : Γ.E` for each geometric edge `y : Γ.GeomEdge`.
  let repDart : Γ.GeomEdge → Γ.E := fun y ↦ (Γ.toGeomEdge_surjective y).choose
  have hrepDart : ∀ y : Γ.GeomEdge, Γ.toGeomEdge (repDart y) = y :=
    fun y ↦ (Γ.toGeomEdge_surjective y).choose_spec
  let pos : T.E → Prop := fun d ↦ ∃ y : Γ.GeomEdge, (𝔸.bassSerreProj a).mapE d = repDart y
  have hpos_smul : ∀ (g : G) (d : T.E), pos d → pos (g • d) := fun g d ⟨y, hy⟩ ↦
    ⟨y, (𝔸.bassSerreProj_mapE_smul a g d).trans hy⟩
  have hpos_or : ∀ d : T.E, pos d ∨ pos (T.rev d) := fun d ↦ by
    let e := (𝔸.bassSerreProj a).mapE d
    let y := Γ.toGeomEdge e
    have hq : Γ.toGeomEdge e = Γ.toGeomEdge (repDart y) := (hrepDart y).symm
    rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp hq with he | he
    · exact Or.inl ⟨y, he.symm⟩
    · refine Or.inr ⟨y, ?_⟩
      rw [(𝔸.bassSerreProj a).map_rev d, he]
  have hpos_disj : ∀ d : T.E, pos d → ¬ pos (T.rev d) := by
    rintro d ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    have hrev : Γ.rev ((𝔸.bassSerreProj a).mapE d) = repDart y₂ :=
      ((𝔸.bassSerreProj a).map_rev d).symm.trans hy₂
    have hy : y₁ = y₂ := by
      rw [← hrepDart y₁, ← hy₁, ← Γ.toGeomEdge_rev, hrev, hrepDart y₂]
    subst hy
    rw [hy₁] at hrev
    exact Γ.rev_ne (repDart y₁) hrev
  -- 2. Build the cellular short exact sequence `0 → ℚ[E⁺] → ℚ[V(T)] → ℚ → 0` in `Rep ℚ G`.
  let EPos := {d : T.E // pos d}
  let instActEPos : MulAction G EPos :=
    { smul := fun g d ↦ ⟨g • d.1, hpos_smul g d.1 d.2⟩
      one_smul := fun d ↦ Subtype.ext (one_smul G d.1)
      mul_smul := fun g₁ g₂ d ↦ Subtype.ext (mul_smul g₁ g₂ d.1) }
  let C₁ : Rep.{0, 0, 0} ℚ G := @Rep.ofMulAction ℚ G _ _ EPos instActEPos
  let C₀ : Rep.{0, 0, 0} ℚ G := Rep.ofMulAction ℚ G T.V
  let C_triv : Rep.{0, 0, 0} ℚ G := Rep.trivial ℚ G ℚ
  let bdryLin : MonoidAlgebra ℚ EPos →ₗ[ℚ] MonoidAlgebra ℚ T.V :=
    monoidAlgebraLsum fun d ↦
      LinearMap.toSpanSingleton ℚ (MonoidAlgebra ℚ T.V)
        (MonoidAlgebra.single (T.tgt d.1) (1 : ℚ) - MonoidAlgebra.single (T.src d.1) (1 : ℚ))
  have hbdryLin_eq : bdryLin =
      (MonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap.comp
        ((treeBoundaryLinearMap T pos).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) :=
    monoidAlgebra_lhom_ext fun d r ↦ by
      have h1 : (MonoidAlgebra.coeffLinearEquiv ℚ) (MonoidAlgebra.single d r) =
          Finsupp.single d r := rfl
      rw [monoidAlgebraLsum_single, LinearMap.toSpanSingleton_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, h1,
        treeBoundaryLinearMap, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_smul,
        map_sub]
      rfl
  let εLin : MonoidAlgebra ℚ T.V →ₗ[ℚ] ℚ :=
    (treeAugmentationLinearMap T).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  let bdryHom : C₁ ⟶ C₀ :=
    Rep.ofHom
      ⟨bdryLin, fun g ↦ monoidAlgebra_lhom_ext fun d r ↦ by
        change bdryLin
            ((@Representation.ofMulAction ℚ _ G _ EPos instActEPos g)
              (MonoidAlgebra.single d r)) =
          (Representation.ofMulAction ℚ G T.V g) (bdryLin (MonoidAlgebra.single d r))
        rw [Representation.ofMulAction_single]
        simp only [bdryLin, monoidAlgebraLsum_single, LinearMap.toSpanSingleton_apply,
          map_smul, map_sub, Representation.ofMulAction_single]
        change r • (MonoidAlgebra.single (T.tgt (g • d.1)) (1 : ℚ) -
            MonoidAlgebra.single (T.src (g • d.1)) (1 : ℚ)) =
          r • (MonoidAlgebra.single (g • T.tgt d.1) (1 : ℚ) -
            MonoidAlgebra.single (g • T.src d.1) (1 : ℚ))
        rw [𝔸.bassSerreGraph_tgt_smul a g d.1, 𝔸.bassSerreGraph_src_smul a g d.1]⟩
  let εHom : C₀ ⟶ C_triv :=
    Rep.ofHom
      ⟨εLin, fun g ↦ monoidAlgebra_lhom_ext fun x r ↦ by
        change εLin ((Representation.ofMulAction ℚ G T.V g) (MonoidAlgebra.single x r)) =
          (Rep.trivial ℚ G ℚ).ρ g (εLin (MonoidAlgebra.single x r))
        rw [Representation.ofMulAction_single]
        simp [εLin, treeAugmentationLinearMap]⟩
  have hcompLin : εLin.comp bdryLin = 0 := by
    rw [hbdryLin_eq]
    apply LinearMap.ext; intro v
    change treeAugmentationLinearMap T
        (treeBoundaryLinearMap T pos ((MonoidAlgebra.coeffLinearEquiv ℚ) v)) = 0
    exact LinearMap.congr_fun (treeAugmentation_comp_treeBoundary T pos) _
  have hcomp0 : bdryHom ≫ εHom = 0 :=
    Rep.hom_ext (Representation.IntertwiningMap.ext hcompLin)
  let S : ShortComplex (Rep.{0, 0, 0} ℚ G) := ShortComplex.mk bdryHom εHom hcomp0
  have hmono : Mono bdryHom := by
    rw [Rep.mono_iff_injective]; change Function.Injective bdryLin; rw [hbdryLin_eq]
    exact (MonoidAlgebra.coeffLinearEquiv ℚ).symm.injective.comp
      ((treeBoundary_injective T htree pos hpos_disj).comp
        (MonoidAlgebra.coeffLinearEquiv ℚ).injective)
  have hepi : Epi εHom := by
    rw [Rep.epi_iff_surjective]
    exact (treeAugmentation_surjective T (𝔸.bassSerreBaseVertex a)).comp
      (MonoidAlgebra.coeffLinearEquiv ℚ).surjective
  have hexS : S.Exact := by
    rw [Rep.exact_iff_function_exact]
    change Function.Exact bdryLin εLin
    rw [LinearMap.exact_iff]
    refine le_antisymm ?_ ?_
    · intro y hy
      obtain ⟨x, hx⟩ := ker_treeAugmentation_le_range_treeBoundary T htree.connected pos hpos_or hy
      refine ⟨(MonoidAlgebra.coeffLinearEquiv ℚ).symm x, ?_⟩
      rw [hbdryLin_eq]
      change (MonoidAlgebra.coeffLinearEquiv ℚ).symm
          (treeBoundaryLinearMap T pos
            ((MonoidAlgebra.coeffLinearEquiv ℚ) ((MonoidAlgebra.coeffLinearEquiv ℚ).symm x))) = y
      rw [LinearEquiv.apply_symm_apply, hx, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun hcompLin x
  have hSE : S.ShortExact := { exact := hexS, mono_f := hmono, epi_g := hepi }
  -- 3. Identify `H_k(G, C₀)` and `H_k(G, C₁)` via orbit decomposition + Shapiro's lemma.
  have hpathV : ∀ v : Γ.V, Nonempty (𝔸.Path ⟨a⟩ ⟨v⟩) := fun v ↦ by
    obtain ⟨p⟩ := (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) a v
    induction p with
    | nil => exact ⟨.nil⟩
    | cons _ e ih => exact ⟨ih.some.cons (.dart e)⟩
  let pathV : ∀ v : Γ.V, 𝔸.Path ⟨a⟩ ⟨v⟩ := fun v ↦ (hpathV v).some
  let repV : Γ.V → T.V := fun v ↦ 𝔸.bassSerreVertexMk a (pathV v)
  have hrepV : ∀ v : Γ.V, (𝔸.bassSerreProj a).mapV (repV v) = v := fun v ↦
    𝔸.bassSerreProj_mapV_mk a (pathV v)
  have horbV : ∀ x : T.V, ∃ g : G, g • repV ((𝔸.bassSerreProj a).mapV x) = x := fun x ↦
    (𝔸.orbit_bassSerreVertex_eq_iff a _ x).mpr (hrepV _)
  let eC₀ : ∀ k : ℕ, groupHomology C₀ k ≃ₗ[ℚ]
      ∀ v : Γ.V, groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) k := fun k ↦
    (groupHomologyOfMulActionOrbitEquiv (k := ℚ) (G := G) (X := T.V) (ι := Γ.V)
      (𝔸.bassSerreProj a).mapV (𝔸.bassSerreProj_mapV_smul a) repV hrepV horbV k).trans
      (LinearEquiv.piCongrRight fun v ↦
        (ratHomologyIsoOfMulEquiv (𝔸.stabilizerVertexEquiv a (pathV v)).symm k).toLinearEquiv)
  let projEPos : EPos → Γ.GeomEdge := fun d ↦ Γ.toGeomEdge ((𝔸.bassSerreProj a).mapE d.1)
  have hprojEPos_smul : ∀ (g : G) (d : EPos),
      projEPos (instActEPos.smul g d) = projEPos d := fun g d ↦
    congrArg Γ.toGeomEdge (𝔸.bassSerreProj_mapE_smul a g d.1)
  let repEPos : Γ.GeomEdge → EPos := fun y ↦
    ⟨𝔸.bassSerreDartMk a (repDart y) (pathV (Γ.src (repDart y))),
      ⟨y, 𝔸.bassSerreProj_mapE_mk a (repDart y) _⟩⟩
  have hrepEPos : ∀ y : Γ.GeomEdge, projEPos (repEPos y) = y := fun y ↦ by
    change Γ.toGeomEdge ((𝔸.bassSerreProj a).mapE (𝔸.bassSerreDartMk a (repDart y) _)) = y
    rw [𝔸.bassSerreProj_mapE_mk, hrepDart y]
  have horbEPos : ∀ d : EPos, ∃ g : G, instActEPos.smul g (repEPos (projEPos d)) = d := fun d ↦ by
    obtain ⟨y, hy⟩ := d.2
    have hpy : projEPos d = y := by
      change Γ.toGeomEdge ((𝔸.bassSerreProj a).mapE d.1) = y
      rw [hy, hrepDart y]
    have hEq : (𝔸.bassSerreProj a).mapE (repEPos (projEPos d)).1 =
        (𝔸.bassSerreProj a).mapE d.1 := by
      rw [hpy, hy]
      exact 𝔸.bassSerreProj_mapE_mk a (repDart y) _
    obtain ⟨g, hg⟩ := (𝔸.orbit_bassSerreDart_eq_iff a _ d.1).mpr hEq
    exact ⟨g, Subtype.ext hg⟩
  let eC₁ : ∀ k : ℕ, groupHomology C₁ k ≃ₗ[ℚ]
      ∀ y : Γ.GeomEdge, groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) k := fun k ↦
    (@groupHomologyOfMulActionOrbitEquiv ℚ G EPos Γ.GeomEdge _ _ instActEPos _ _
      projEPos hprojEPos_smul repEPos hrepEPos horbEPos k).trans
      (LinearEquiv.piCongrRight fun y ↦ by
        let eStab : (@MulAction.stabilizer G EPos _ instActEPos (repEPos y)) ≃*
            MulAction.stabilizer G (repEPos y).1 :=
          MulEquiv.subgroupCongr (by
            ext g
            change instActEPos.smul g (repEPos y) = repEPos y ↔ g • (repEPos y).1 = (repEPos y).1
            exact Subtype.ext_iff)
        let eDart := 𝔸.stabilizerDartEquiv a (repDart y) (pathV (Γ.src (repDart y)))
        let eCast : 𝔸.edgeGroup (Γ.toGeomEdge (repDart y)) ≃* 𝔸.edgeGroup y :=
          MulEquiv.cast (M := 𝔸.edgeGroup) (hrepDart y)
        exact (ratHomologyIsoOfMulEquiv (eStab.trans (eDart.symm.trans eCast)) k).toLinearEquiv)
  -- 4. Compute finiteness and dimensions and invoke the 7-term homology identity.
  have hH2C₀_zero : Subsingleton (groupHomology C₀ 2) := by
    have : ∀ v : Γ.V, Subsingleton (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 2) :=
      fun v ↦ ModuleCat.isZero_iff_subsingleton.1 (hH2 v)
    exact (eC₀ 2).injective.subsingleton
  have : ∀ v : Γ.V, Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 0) :=
    fun v ↦ (finrank_ratHomology_zero (𝔸.vertexGroup v)).2
  have : ∀ y : Γ.GeomEdge,
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 0) :=
    fun y ↦ (finrank_ratHomology_zero (𝔸.edgeGroup y)).2
  have _ : Module.Finite ℚ (groupHomology C₀ 1) := Module.Finite.equiv (eC₀ 1).symm
  have _ : Module.Finite ℚ (groupHomology C₁ 1) := Module.Finite.equiv (eC₁ 1).symm
  have _ : Module.Finite ℚ (groupHomology C₀ 0) := Module.Finite.equiv (eC₀ 0).symm
  have _ : Module.Finite ℚ (groupHomology C₁ 0) := Module.Finite.equiv (eC₁ 0).symm
  obtain ⟨hfinH1G, hfinH2G, halt⟩ := finrank_euler_of_shortExact_ratHomology S hSE hH2C₀_zero
  have hrankH1C₀ : _root_.Module.finrank ℚ (groupHomology C₀ 1) =
      ∑ v : Γ.V, _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1) := by
    rw [(eC₀ 1).finrank_eq, _root_.Module.finrank_pi_fintype]
  have hrankH1C₁ : _root_.Module.finrank ℚ (groupHomology C₁ 1) =
      ∑ y : Γ.GeomEdge,
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1) := by
    rw [(eC₁ 1).finrank_eq, _root_.Module.finrank_pi_fintype]
  have hrankH0C₀ : _root_.Module.finrank ℚ (groupHomology C₀ 0) = Fintype.card Γ.V := by
    rw [(eC₀ 0).finrank_eq, _root_.Module.finrank_pi_fintype]
    simp only [fun v ↦ (finrank_ratHomology_zero (𝔸.vertexGroup v)).1, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  have hrankH0C₁ : _root_.Module.finrank ℚ (groupHomology C₁ 0) = Fintype.card Γ.GeomEdge := by
    rw [(eC₁ 0).finrank_eq, _root_.Module.finrank_pi_fintype]
    simp only [fun y ↦ (finrank_ratHomology_zero (𝔸.edgeGroup y)).1, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  rw [hrankH1C₀, hrankH1C₁, hrankH0C₀, hrankH0C₁, (finrank_ratHomology_zero G).1] at halt
  exact ⟨hfinH1G, hfinH2G, halt⟩

end GraphOfGroups

/-! ### 5. GBS groups, ascending free-HNN extensions, and one-relator obstructions -/

namespace Group

/-- Every generalized Baumslag–Solitar group `G` has finite-dimensional `H₁(G, ℚ)` and `H₂(G, ℚ)`
satisfying `b₁(G) = b₂(G) + 1`. -/
theorem finrank_ratHomology_one_eq_two_add_one_of_isGeneralizedBaumslagSolitar
    (G : Type) [Group G] (hGBS : _root_.Group.IsGeneralizedBaumslagSolitar G) :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) ∧
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) =
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) + 1 := by
  rw [_root_.Group.isGeneralizedBaumslagSolitar_iff] at hGBS
  obtain ⟨Γ, hconn, 𝔸, T, hGBS', ⟨iso⟩⟩ := hGBS
  rw [TauCeti.GraphOfGroups.isGBS_iff] at hGBS'
  obtain ⟨hFV, hFE, hV, hE⟩ := hGBS'
  obtain ⟨a⟩ := (Γ.connected_iff.mp hconn).1
  have hInt1 : Module.Finite ℚ (groupHomology (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1) = 1 := by
    let eF1 : groupHomology (Rep.trivial ℚ (FreeGroup Unit) ℚ) 1 ≃ₗ[ℚ] (Unit → ℚ) :=
      (groupHomology.H1FreeGroupLinearEquiv (Rep.trivial ℚ (FreeGroup Unit) ℚ)).trans
        (Finsupp.linearEquivFunOnFinite ℚ ℚ Unit)
    have _ : Module.Finite ℚ (groupHomology (Rep.trivial ℚ (FreeGroup Unit) ℚ) 1) :=
      Module.Finite.equiv eF1.symm
    refine ⟨moduleFinite_ratHomology_of_mulEquiv freeGroupUnitEquivInt 1, ?_⟩
    rw [← finrank_ratHomology_congr freeGroupUnitEquivInt 1, eF1.finrank_eq,
      _root_.Module.finrank_pi, Fintype.card_unit]
  have _ : Module.Finite ℚ (groupHomology (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1) := hInt1.1
  have hInt2 : IsZero (groupHomology (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 2) :=
    isZero_ratHomology_of_mulEquiv freeGroupUnitEquivInt 2
      (groupHomology.isZero_freeGroup_add_two (Rep.trivial ℚ (FreeGroup Unit) ℚ) 0)
  have hH2 : ∀ v : Γ.V, IsZero (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 2) := fun v ↦
    isZero_ratHomology_of_mulEquiv (hV v).some.symm 2 hInt2
  have hfinV : ∀ v : Γ.V, Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1) :=
    fun v ↦ moduleFinite_ratHomology_of_mulEquiv (hV v).some.symm 1
  have hfinE : ∀ y : Γ.GeomEdge,
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1) :=
    fun y ↦ moduleFinite_ratHomology_of_mulEquiv (hE y).some.symm 1
  obtain ⟨hfin1, hfin2, heuler⟩ :=
    GraphOfGroups.finrank_ratHomology_euler_piOne hconn 𝔸 a hH2 hfinV hfinE
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.GeomEdge := Fintype.ofFinite Γ.GeomEdge
  have hsumV : (∑ v : Γ.V,
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1)) =
      Fintype.card Γ.V := by
    have h1 : ∀ v : Γ.V,
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1) = 1 :=
      fun v ↦ (finrank_ratHomology_congr (hV v).some 1).trans hInt1.2
    simp [h1]
  have hsumE : (∑ y : Γ.GeomEdge,
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1)) =
      Fintype.card Γ.GeomEdge := by
    have h1 : ∀ y : Γ.GeomEdge,
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1) = 1 :=
      fun y ↦ (finrank_ratHomology_congr (hE y).some 1).trans hInt1.2
    simp [h1]
  rw [hsumV, hsumE] at heuler
  let eG : 𝔸.π₁ a ≃* G := (T.π₁Equivπ₁Tree a 𝔸).trans iso.symm
  refine ⟨moduleFinite_ratHomology_of_mulEquiv eG 1,
    moduleFinite_ratHomology_of_mulEquiv eG 2, ?_⟩
  rw [← finrank_ratHomology_congr eG 1, ← finrank_ratHomology_congr eG 2]
  omega

/-- Every ascending HNN extension of a finitely generated free group `F` along an injective
endomorphism `φ : F →* F` has finite-dimensional `H₁(G, ℚ)` and `H₂(G, ℚ)` satisfying
`b₁(G) = b₂(G) + 1`. -/
theorem finrank_ratHomology_one_eq_two_add_one_of_ascendingHNN_freeGroup
    (G : Type) [Group G] (F : Type) [Group F] [IsFreeGroup F]
    [Finite (IsFreeGroup.Generators F)] (φ : F →* F) (hφ : Function.Injective φ)
    (e : G ≃* HNNExtension F ⊤ φ.range
      (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) ∧
      Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) ∧
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 1) =
        _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2) + 1 := by
  let 𝔸 := TauCeti.GraphOfGroups.loop (MonoidHom.id F) φ Function.injective_id hφ
  let T := TauCeti.SerreGraph.roseTree Unit
  let v₀ : (TauCeti.SerreGraph.rose Unit).V := PUnit.unit
  have hT : T.darts = ∅ := TauCeti.SerreGraph.roseTree_darts Unit
  have hconn : (TauCeti.SerreGraph.rose Unit).Connected :=
    (TauCeti.SerreGraph.rose Unit).nonempty_spanningTree_iff.mp ⟨T⟩
  have hF := finrank_ratHomology_one_of_isFreeGroup F
  have hF2 : IsZero (groupHomology (Rep.trivial ℚ F ℚ) 2) :=
    isZero_ratHomology_two_of_isFreeGroup F
  obtain ⟨hfin1, hfin2, heuler⟩ :=
    GraphOfGroups.finrank_ratHomology_euler_piOne hconn 𝔸 v₀
      (fun _ ↦ hF2) (fun _ ↦ hF.1) (fun _ ↦ hF.1)
  -- Identify `HNNExtension F ⊤ φ.range (topEquiv.trans (ofInjective hφ))` with `π₁(loop, T.darts)`.
  let toLoop : HNNExtension F ⊤ φ.range
      (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)) →*
      TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts :=
    HNNExtension.lift (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀)
      (TauCeti.GraphOfGroups.π₁Tree.edge T.darts ((), false)) fun x ↦ by
        have hrel := TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω (𝔸 := 𝔸) (T := T.darts)
          ((), false) x.1
        dsimp only [𝔸] at hrel
        rw [TauCeti.GraphOfGroups.loop_ω_false, TauCeti.GraphOfGroups.loop_α_false] at hrel
        exact hrel
  let ofLoop : TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts →*
      HNNExtension F ⊤ φ.range (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)) :=
    TauCeti.GraphOfGroups.π₁Tree.lift (fun _ ↦ HNNExtension.of)
      (fun d ↦ cond d.2 HNNExtension.t⁻¹ HNNExtension.t) (fun _ h ↦ (hT ▸ h).elim)
      (fun d ↦ by obtain ⟨⟨⟩, _ | _⟩ := d <;> simp)
      (fun d (c : F) ↦ by
        obtain ⟨⟨⟩, _ | _⟩ := d
        · have h := HNNExtension.equiv_eq_conj
            (φ := Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))
            (⟨c, Subgroup.mem_top c⟩ : (⊤ : Subgroup F))
          dsimp only [𝔸, Bool.cond_false]
          rw [TauCeti.GraphOfGroups.loop_ω_false, TauCeti.GraphOfGroups.loop_α_false]
          exact h.symm
        · have h := HNNExtension.equiv_symm_eq_conj
            (φ := Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))
            (MonoidHom.ofInjective hφ c)
          dsimp only [𝔸, Bool.cond_true]
          rw [TauCeti.GraphOfGroups.loop_ω_true, TauCeti.GraphOfGroups.loop_α_true, inv_inv]
          rw [MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply] at h
          exact h.symm)
  have hto_of : ∀ a : F, toLoop (HNNExtension.of a) =
      TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀ a := fun a ↦ HNNExtension.lift_of ..
  have hto_t : toLoop HNNExtension.t =
      TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts ((), false) := HNNExtension.lift_t ..
  have hof_of : ∀ a : F, ofLoop (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀ a) =
      HNNExtension.of a :=
    fun a ↦ TauCeti.GraphOfGroups.π₁Tree.lift_of (𝔸 := 𝔸) (T := T.darts) _ _ _ _ _ v₀ a
  have hof_false : ofLoop (TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts ((), false)) =
      HNNExtension.t :=
    TauCeti.GraphOfGroups.π₁Tree.lift_edge (𝔸 := 𝔸) (T := T.darts) _ _ _ _ _ ((), false)
  have hof_true : ofLoop (TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts ((), true)) =
      HNNExtension.t⁻¹ :=
    TauCeti.GraphOfGroups.π₁Tree.lift_edge (𝔸 := 𝔸) (T := T.darts) _ _ _ _ _ ((), true)
  let eHNNLoop : HNNExtension F ⊤ φ.range
      (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)) ≃*
      TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts :=
    MonoidHom.toMulEquiv toLoop ofLoop
      (HNNExtension.hom_ext
        (MonoidHom.ext fun a ↦ (congrArg ofLoop (hto_of a)).trans (hof_of a))
        ((congrArg ofLoop hto_t).trans hof_false))
      (TauCeti.GraphOfGroups.π₁Tree.hom_ext
        (fun v ↦ MonoidHom.ext fun a ↦ by
          rcases v with ⟨⟩
          exact (congrArg toLoop (hof_of a)).trans (hto_of a))
        (fun d ↦ by
          obtain ⟨⟨⟩, _ | _⟩ := d
          · exact (congrArg toLoop hof_false).trans hto_t
          · refine (congrArg toLoop hof_true).trans ?_
            rw [map_inv, hto_t]
            exact (TauCeti.GraphOfGroups.π₁Tree.edge_rev (𝔸 := 𝔸) (T := T.darts)
              ((), false)).symm))
  let eG : 𝔸.π₁ v₀ ≃* G := (T.π₁Equivπ₁Tree v₀ 𝔸).trans (eHNNLoop.symm.trans e.symm)
  let y₀ : (TauCeti.SerreGraph.rose Unit).GeomEdge :=
    (TauCeti.SerreGraph.rose Unit).toGeomEdge ((), false)
  have hy₀ : ∀ y : (TauCeti.SerreGraph.rose Unit).GeomEdge, y = y₀ := fun y ↦ by
    obtain ⟨⟨⟨⟩, b⟩, rfl⟩ := (TauCeti.SerreGraph.rose Unit).toGeomEdge_surjective y
    cases b
    · rfl
    · exact (TauCeti.SerreGraph.rose Unit).toGeomEdge_rev ((), false)
  have hunivV : @Finset.univ (TauCeti.SerreGraph.rose Unit).V (Fintype.ofFinite _) = {v₀} := by
    ext x; cases x
    exact ⟨fun _ ↦ Finset.mem_singleton_self v₀, fun _ ↦ @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  have hunivE : @Finset.univ (TauCeti.SerreGraph.rose Unit).GeomEdge (Fintype.ofFinite _) =
      {y₀} := by
    ext y
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (hy₀ y),
      fun _ ↦ @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  have hcardV : @Fintype.card (TauCeti.SerreGraph.rose Unit).V (Fintype.ofFinite _) = 1 := by
    change (@Finset.univ (TauCeti.SerreGraph.rose Unit).V (Fintype.ofFinite _)).card = 1
    rw [hunivV, Finset.card_singleton]
  have hcardE : @Fintype.card (TauCeti.SerreGraph.rose Unit).GeomEdge (Fintype.ofFinite _) = 1 := by
    change (@Finset.univ (TauCeti.SerreGraph.rose Unit).GeomEdge (Fintype.ofFinite _)).card = 1
    rw [hunivE, Finset.card_singleton]
  have hsumV : (@Finset.univ (TauCeti.SerreGraph.rose Unit).V (Fintype.ofFinite _)).sum
      (fun v ↦ _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.vertexGroup v) ℚ) 1)) =
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ F ℚ) 1) := by
    rw [hunivV, Finset.sum_singleton]; rfl
  have hsumE : (@Finset.univ (TauCeti.SerreGraph.rose Unit).GeomEdge (Fintype.ofFinite _)).sum
      (fun y ↦ _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ (𝔸.edgeGroup y) ℚ) 1)) =
      _root_.Module.finrank ℚ (groupHomology (Rep.trivial ℚ F ℚ) 1) := by
    rw [hunivE, Finset.sum_singleton]; rfl
  rw [hcardV, hcardE, hsumV, hsumE] at heuler
  refine ⟨moduleFinite_ratHomology_of_mulEquiv eG 1,
    moduleFinite_ratHomology_of_mulEquiv eG 2, ?_⟩
  rw [← finrank_ratHomology_congr eG 1, ← finrank_ratHomology_congr eG 2]
  omega

/-- No one-relator group on `n ≥ 3` generators is virtually cyclic. -/
theorem not_isVirtuallyCyclic_presentedGroup_fin_singleton {n : ℕ} (hn : 3 ≤ n)
    (r : FreeGroup (Fin n)) :
    ¬ _root_.Group.IsVirtuallyCyclic (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := by
  intro hvc
  have h1 := finrank_ratHomology_one_le_one_of_isVirtuallyCyclic
    (PresentedGroup ({r} : Set (FreeGroup (Fin n))))
  have h2 := (finrank_ratHomology_presentedGroup_singleton n r).2.2
  omega

/-- No one-relator group on `n ≥ 3` generators is a generalized Baumslag–Solitar group. -/
theorem not_isGeneralizedBaumslagSolitar_presentedGroup_fin_singleton {n : ℕ} (hn : 3 ≤ n)
    (r : FreeGroup (Fin n)) :
    ¬ _root_.Group.IsGeneralizedBaumslagSolitar
      (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := by
  intro hgbs
  have h1 := (finrank_ratHomology_one_eq_two_add_one_of_isGeneralizedBaumslagSolitar _ hgbs).2.2
  have h2 := (finrank_ratHomology_presentedGroup_singleton n r).2.2
  omega

/-- No one-relator group on `n ≥ 3` generators is isomorphic to an ascending HNN extension of a
finitely generated free group along an injective endomorphism. -/
theorem not_ascendingHNN_freeGroup_presentedGroup_fin_singleton {n : ℕ} (hn : 3 ≤ n)
    (r : FreeGroup (Fin n)) :
    ¬ ∃ (F : Type) (_ : Group F) (_ : IsFreeGroup F) (_ : Finite (IsFreeGroup.Generators F))
        (φ : F →* F) (hφ : Function.Injective φ),
        Nonempty (PresentedGroup ({r} : Set (FreeGroup (Fin n))) ≃* HNNExtension F ⊤ φ.range
          (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) := by
  rintro ⟨F, _, _, _, φ, hφ, ⟨e⟩⟩
  have h1 := (finrank_ratHomology_one_eq_two_add_one_of_ascendingHNN_freeGroup _ F φ hφ e).2.2
  have h2 := (finrank_ratHomology_presentedGroup_singleton n r).2.2
  omega

end Group

end

end PaperLib
