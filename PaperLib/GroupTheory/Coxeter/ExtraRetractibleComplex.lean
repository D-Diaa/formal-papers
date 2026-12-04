/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Coxeter.ExtraRetractibleExtension

/-!
# Coset Complexes and Extra Retractible Complexes of Finite Groups

This module formalizes the coset complex `Subgroup.cosetComplex` of a family of subgroups
`H : ι → Subgroup G`, its canonical `ι`-coloring (`Subgroup.cosetComplexColoring`), purity of
dimension `d - 1` for finite index families `Fin d` (`Subgroup.isPure_cosetComplex`), reduced
involution systems (`Subgroup.IsReducedInvolutionSystem`), the Januszkiewicz–Świątkowski (2003)
extra retractible complex theorem (`Subgroup.januszkiewicz_swiatkowski_exists_extraRetractible`),
its coset-complex specialization (`Subgroup.exists_finite_cosetComplex_isPure_isFlagNoSquare`),
and low-dimensional base-case and sharpness witnesses under standard Lean axioms.

## Main definitions

* `Subgroup.cosetSet`: left-coset realization of vertices `Σ i, G ⧸ H i`.
* `Subgroup.cosetComplex`: nerve simplicial complex of left cosets.
* `Subgroup.cosetComplexColoring`: canonical proper vertex coloring by `ι`.
* `Subgroup.IsReducedInvolutionSystem`: finite involution-generated extra retractible subgroup
  systems on `Finset α`.
* `Subgroup.zmodTwoFinOneSystem`, `Subgroup.dihedralFinTwoSystem`: concrete `d = 1` and `d = 2`
  involution systems on `ULift.{u} (Multiplicative (ZMod 2))` and `ULift.{u} (DihedralGroup n)`.

## Main results

* `Subgroup.cosetSet_injective`, `Subgroup.mem_cosetComplex_iff_iInter_nonempty`,
  `Subgroup.cosetComplex_oneSkeleton_adj_iff`, `Subgroup.isPure_cosetComplex`: injectivity of the
  coset map for pairwise distinct subgroups, nerve characterization, `1`-skeleton adjacency, and
  purity in dimension `d - 1` for `Fin d` (`1 ≤ d`).
* `Subgroup.IsReducedInvolutionSystem.mono`,
  `Subgroup.IsReducedInvolutionSystem.exists_mem_sdiff`,
  `Subgroup.IsReducedInvolutionSystem.pairwise_ne_compl`: monotonicity, coordinate involution
  witnesses, and pairwise distinctness of facet subgroups `i ↦ F ({i}ᶜ)`.
* `Subgroup.januszkiewicz_swiatkowski_exists_extraRetractible`,
  `Subgroup.exists_finite_cosetComplex_isPure_isFlagNoSquare`: Januszkiewicz–Świątkowski (2003)
  existence of finite reduced involution systems with pure flag-no-square coset complexes in every
  dimension `d ≥ 1`.
* `Subgroup.isReducedInvolutionSystem_zmod_two_fin_one`,
  `Subgroup.isFlagNoSquare_cosetComplex_zmod_two_fin_one`,
  `Subgroup.isReducedInvolutionSystem_dihedral_three_fin_two`,
  `Subgroup.isFlagNoSquare_cosetComplex_dihedral_three_fin_two`,
  `Subgroup.not_isFlagNoSquare_cosetComplex_dihedral_two_fin_two`,
  `Subgroup.not_isReducedInvolutionSystem_constant_top_fin_two`: positive `d = 1, 2` witnesses
  and sharpness counterexamples under standard Lean axioms.

## References

* T. Januszkiewicz and J. Świątkowski, *Hyperbolic Coxeter groups of large dimension*,
  Comment. Math. Helv. **78** (2003), 555–583.
-/

public section

namespace Subgroup

section CosetComplex

variable {G : Type*} [Group G] {ι : Type*}

private lemma coset_inv_mul_mem_of_eq {H : ι → Subgroup G} {x y : G}
    {v : Σ i : ι, G ⧸ H i} {j : ι}
    (hj : v.1 = j) (hx : (x : G ⧸ H v.1) = v.2) (hy : (y : G ⧸ H v.1) = v.2) :
    x⁻¹ * y ∈ H j := by
  rcases v with ⟨i, q⟩
  dsimp only at hj hx hy
  subst hj
  exact QuotientGroup.eq.mp (hx.trans hy.symm)

private lemma sigma_eq_of_coset_eq {H : ι → Subgroup G} {u v : Σ i : ι, G ⧸ H i}
    (hidx : u.1 = v.1) {x y : G}
    (hx : (x : G ⧸ H u.1) = u.2) (hy : (y : G ⧸ H v.1) = v.2) (hmem : x⁻¹ * y ∈ H u.1) :
    u = v := by
  rcases u with ⟨i, q₁⟩
  rcases v with ⟨j, q₂⟩
  dsimp only at hidx hx hy
  subst hidx
  rw [← hx, ← hy, QuotientGroup.eq.mpr hmem]

/-- Left-coset realization of a vertex `v = (i, q)` in the coset complex of `H : ι → Subgroup G`,
consisting of all group elements `g : G` projecting to `q` in `G ⧸ H i`. -/
@[expose] def cosetSet (H : ι → Subgroup G) (v : Σ i : ι, G ⧸ H i) : Set G :=
  {g : G | (g : G ⧸ H v.1) = v.2}

/-- Definitional equation for `Subgroup.cosetSet`. -/
lemma cosetSet_def (H : ι → Subgroup G) (v : Σ i : ι, G ⧸ H i) :
    cosetSet H v = {g : G | (g : G ⧸ H v.1) = v.2} := rfl

/-- Membership characterization for `Subgroup.cosetSet`: `g ∈ cosetSet H v` if and only if
`(g : G ⧸ H v.1) = v.2`. -/
@[simp] theorem mem_cosetSet_iff {H : ι → Subgroup G} {v : Σ i : ι, G ⧸ H i} {g : G} :
    g ∈ cosetSet H v ↔ (g : G ⧸ H v.1) = v.2 := Iff.rfl

/-- If the subgroups `H i` are pairwise distinct, then the left-coset map `Subgroup.cosetSet H`
on `Σ i : ι, G ⧸ H i` is injective. -/
theorem cosetSet_injective {H : ι → Subgroup G} (hH : Pairwise fun i j ↦ H i ≠ H j) :
    Function.Injective (cosetSet H) := by
  rintro ⟨i, q₁⟩ ⟨j, q₂⟩ hEq
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  have hg₁_mem : g₁ ∈ cosetSet H ⟨j, q₂⟩ := by
    rw [← hEq]
    exact (rfl : (g₁ : G ⧸ H i) = (g₁ : G ⧸ H i))
  have hg₁ : (g₁ : G ⧸ H j) = q₂ := hg₁_mem
  have hsub : H i = H j := by
    ext x
    have hmem : g₁ * x ∈ cosetSet H ⟨i, (g₁ : G ⧸ H i)⟩ ↔ g₁ * x ∈ cosetSet H ⟨j, q₂⟩ := by
      rw [hEq]
    rw [mem_cosetSet_iff, mem_cosetSet_iff, ← hg₁, QuotientGroup.eq, QuotientGroup.eq] at hmem
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.inv_mem_iff] using hmem
  have hij : i = j := by_contra fun hne ↦ hH hne hsub
  subst hij
  rw [hg₁]

/-- The coset complex `Subgroup.cosetComplex H` of a family of subgroups `H : ι → Subgroup G`,
whose vertices are `Σ i : ι, G ⧸ H i` and whose simplices are nonempty finite vertex sets whose
corresponding left cosets have nonempty intersection. -/
@[expose] def cosetComplex (H : ι → Subgroup G) : AbstractSimplicialComplex (Σ i : ι, G ⧸ H i) where
  faces := {σ | σ.Nonempty ∧ ∃ g : G, ∀ v ∈ σ, (g : G ⧸ H v.1) = v.2}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, g, hg⟩
    refine ⟨hσne, fun τ hτσ hτne ↦ ⟨hτne, g, fun v hv ↦ hg v (hτσ hv)⟩⟩
  singleton_mem v := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.2
    exact ⟨Finset.singleton_nonempty v, g, fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact hg⟩

/-- Definitional equation for `Subgroup.cosetComplex`. -/
lemma cosetComplex_def (H : ι → Subgroup G) :
    (cosetComplex H).faces = {σ | σ.Nonempty ∧ ∃ g : G, ∀ v ∈ σ, (g : G ⧸ H v.1) = v.2} := rfl

/-- Membership characterization for `Subgroup.cosetComplex`: a finite vertex set `σ` is a face
if and only if `σ` is nonempty and there exists `g : G` projecting to `v.2` for all `v ∈ σ`. -/
@[simp] theorem mem_cosetComplex_iff {H : ι → Subgroup G} {σ : Finset (Σ i : ι, G ⧸ H i)} :
    σ ∈ cosetComplex H ↔ σ.Nonempty ∧ ∃ g : G, ∀ v ∈ σ, (g : G ⧸ H v.1) = v.2 := Iff.rfl

/-- Nerve characterization of `Subgroup.cosetComplex`: `σ ∈ cosetComplex H` if and only if `σ` is
nonempty and the intersection `⋂ v ∈ σ, cosetSet H v` is nonempty. -/
theorem mem_cosetComplex_iff_iInter_nonempty {H : ι → Subgroup G}
    {σ : Finset (Σ i : ι, G ⧸ H i)} :
    σ ∈ cosetComplex H ↔ σ.Nonempty ∧ (⋂ v ∈ σ, cosetSet H v).Nonempty := by
  simp [mem_cosetComplex_iff, Set.Nonempty]

/-- Adjacency characterization in `(Subgroup.cosetComplex H).oneSkeleton`: two vertices
`u, v : Σ i, G ⧸ H i` are adjacent if and only if they have distinct indices `u.1 ≠ v.1` and share
a group element `g : G` in both left cosets. -/
theorem cosetComplex_oneSkeleton_adj_iff {H : ι → Subgroup G} {u v : Σ i : ι, G ⧸ H i} :
    (cosetComplex H).oneSkeleton.Adj u v ↔
      u.1 ≠ v.1 ∧ ∃ g : G, (g : G ⧸ H u.1) = u.2 ∧ (g : G ⧸ H v.1) = v.2 := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_cosetComplex_iff]
  constructor
  · rintro ⟨hne, -, g, hg⟩
    have hgu : (g : G ⧸ H u.1) = u.2 := hg u (Finset.mem_insert_self u {v})
    have hgv : (g : G ⧸ H v.1) = v.2 :=
      hg v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    exact ⟨fun hidx ↦ hne (sigma_eq_of_coset_eq hidx hgu hgv (by simp)), g, hgu, hgv⟩
  · rintro ⟨hidx, g, hgu, hgv⟩
    refine ⟨fun heq ↦ hidx (congrArg Sigma.fst heq), Finset.insert_nonempty u {v}, g, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hgu
    · rw [Finset.mem_singleton.mp hw]
      exact hgv

/-- Canonical proper `ι`-coloring of `(Subgroup.cosetComplex H).oneSkeleton` sending `(i, q)` to
`i`. -/
@[expose] def cosetComplexColoring (H : ι → Subgroup G) : (cosetComplex H).oneSkeleton.Coloring ι :=
  SimpleGraph.Coloring.mk Sigma.fst fun hadj ↦ (cosetComplex_oneSkeleton_adj_iff.mp hadj).1

/-- Definitional equation for `Subgroup.cosetComplexColoring`. -/
lemma cosetComplexColoring_def (H : ι → Subgroup G) :
    cosetComplexColoring H =
      SimpleGraph.Coloring.mk Sigma.fst fun {_ _} hadj ↦
        (cosetComplex_oneSkeleton_adj_iff.mp hadj).1 := rfl

/-- Evaluation of `Subgroup.cosetComplexColoring` on a vertex `v = (i, q)`. -/
@[simp] theorem cosetComplexColoring_apply (H : ι → Subgroup G) (v : Σ i : ι, G ⧸ H i) :
    cosetComplexColoring H v = v.1 := rfl

/-- For `1 ≤ d` and any family `H : Fin d → Subgroup G`, the coset complex `Subgroup.cosetComplex H`
is pure of dimension `d - 1`. -/
theorem isPure_cosetComplex {d : ℕ} (hd : 1 ≤ d) (H : Fin d → Subgroup G) :
    (cosetComplex H).toPreAbstractSimplicialComplex.IsPure (d - 1) := by
  classical
  rw [PreAbstractSimplicialComplex.isPure_iff]
  rintro σ ⟨-, g, hg⟩
  let τ : Finset (Σ i : Fin d, G ⧸ H i) :=
    Finset.univ.image fun i : Fin d ↦ ⟨i, (g : G ⧸ H i)⟩
  have hτmem : τ ∈ cosetComplex H := by
    refine ⟨Finset.Nonempty.image ?_ _, g, fun v hv ↦ ?_⟩
    · exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      rfl
  refine ⟨τ, hτmem, fun v hv ↦ Finset.mem_image.mpr ?_, ?_⟩
  · refine ⟨v.1, Finset.mem_univ _, ?_⟩
    have hgv := hg v hv
    rcases v with ⟨i, q⟩
    dsimp only at hgv ⊢
    rw [hgv]
  · rw [Finset.card_image_of_injective _ (fun i j hij ↦ congrArg Sigma.fst hij),
      Finset.card_fin]
    omega

end CosetComplex

section ReducedInvolutionSystem

variable {G : Type*} [Group G] {α : Type*} [Fintype α] [DecidableEq α]

/-- A map `F : Finset α → Subgroup G` is a reduced involution system if `F univ = ⊤`, `F ∅ = ⊥`,
`F` preserves binary intersections, and each singleton subgroup `F {i}` has cardinality `2` (so
it is generated by an involution). This captures the finite subgroup poset of a reduced extra
retractible complex of groups on the cube poset `{0, 1}^α`. -/
@[expose] def IsReducedInvolutionSystem (F : Finset α → Subgroup G) : Prop :=
  F Finset.univ = ⊤ ∧ F ∅ = ⊥ ∧ (∀ A B : Finset α, F A ⊓ F B = F (A ∩ B)) ∧
    ∀ i : α, Nat.card (F {i}) = 2

/-- Definitional equation for `Subgroup.IsReducedInvolutionSystem`. -/
lemma isReducedInvolutionSystem_def (F : Finset α → Subgroup G) :
    IsReducedInvolutionSystem F =
      (F Finset.univ = ⊤ ∧ F ∅ = ⊥ ∧ (∀ A B : Finset α, F A ⊓ F B = F (A ∩ B)) ∧
        ∀ i : α, Nat.card (F {i}) = 2) := rfl

/-- Characterization of `Subgroup.IsReducedInvolutionSystem`. -/
lemma isReducedInvolutionSystem_iff {F : Finset α → Subgroup G} :
    IsReducedInvolutionSystem F ↔
      F Finset.univ = ⊤ ∧ F ∅ = ⊥ ∧ (∀ A B : Finset α, F A ⊓ F B = F (A ∩ B)) ∧
        ∀ i : α, Nat.card (F {i}) = 2 := Iff.rfl

/-- A reduced involution system `F` is monotone with respect to subset inclusion. -/
theorem IsReducedInvolutionSystem.mono {F : Finset α → Subgroup G}
    (hF : IsReducedInvolutionSystem F) {A B : Finset α} (hAB : A ⊆ B) : F A ≤ F B := by
  have hcap := hF.2.2.1 A B
  rw [Finset.inter_eq_left.mpr hAB] at hcap
  rw [← hcap]
  exact inf_le_right

/-- For every coordinate `i : α` in a reduced involution system `F`, the generator `z` of `F {i}`
is an involution belonging to `(⋂ j ≠ i, F ({j}ᶜ)) \ F ({i}ᶜ)`. -/
theorem IsReducedInvolutionSystem.exists_mem_sdiff {F : Finset α → Subgroup G}
    (hF : IsReducedInvolutionSystem F) (i : α) :
    ∃ z : G, z ^ 2 = 1 ∧ (∀ j : α, j ≠ i → z ∈ F ({j}ᶜ)) ∧ z ∉ F ({i}ᶜ) := by
  classical
  have hcard : Nat.card (F {i}) = 2 := hF.2.2.2 i
  have hfin : Finite (F {i}) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial (F {i}) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := exists_ne (1 : F {i})
  have hz1 : z ≠ 1 := fun h ↦ hz_ne (Subtype.ext h)
  have : Fintype (F {i}) := Fintype.ofFinite (F {i})
  have hft : Fintype.card (F {i}) = 2 := (Nat.card_eq_fintype_card (α := F {i})).symm.trans hcard
  have hpow : (⟨z, hz_mem⟩ : F {i}) ^ 2 = 1 := hft ▸ pow_card_eq_one
  refine ⟨z, congrArg Subtype.val hpow, fun j hji ↦ hF.mono ?_ hz_mem, fun hcompl ↦ ?_⟩
  · exact Finset.singleton_subset_iff.mpr
      (Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hji.symm))
  · have hbot : z ∈ F {i} ⊓ F ({i}ᶜ) := ⟨hz_mem, hcompl⟩
    have hinter : ({i} : Finset α) ∩ {i}ᶜ = ∅ := by simp
    rw [hF.2.2.1, hinter, hF.2.1] at hbot
    exact hz1 (Subgroup.mem_bot.mp hbot)

/-- In any reduced involution system `F`, the complementary subgroups `i ↦ F ({i}ᶜ)` are
pairwise distinct. -/
theorem IsReducedInvolutionSystem.pairwise_ne_compl {F : Finset α → Subgroup G}
    (hF : IsReducedInvolutionSystem F) : Pairwise fun i j : α ↦ F ({i}ᶜ) ≠ F ({j}ᶜ) := by
  intro i j hij hEq
  obtain ⟨z, -, hzj, hzi⟩ := hF.exists_mem_sdiff i
  have hj := hzj j hij.symm
  rw [← hEq] at hj
  exact hzi hj

end ReducedInvolutionSystem

section WitnessesAndSharpness

/-- Canonical `d = 1` reduced involution system on `ULift.{u} (Multiplicative (ZMod 2))`. -/
@[expose] def zmodTwoFinOneSystem.{u} (A : Finset (Fin 1)) :
    Subgroup (ULift.{u} (Multiplicative (ZMod 2))) :=
  if (0 : Fin 1) ∈ A then ⊤ else ⊥

/-- Definitional equation for `Subgroup.zmodTwoFinOneSystem`. -/
lemma zmodTwoFinOneSystem_def.{u} (A : Finset (Fin 1)) :
    zmodTwoFinOneSystem.{u} A = if (0 : Fin 1) ∈ A then ⊤ else ⊥ := rfl

private lemma natCard_ulift_zmod_two.{u} :
    Nat.card (ULift.{u} (Multiplicative (ZMod 2))) = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_of_bijective
    (f := Multiplicative.toAdd) (Multiplicative.toAdd.bijective)]
  exact ZMod.card 2

/-- For `d = 1`, `ULift.{u} (Multiplicative (ZMod 2))` admits a reduced involution system. -/
theorem isReducedInvolutionSystem_zmod_two_fin_one.{u} :
    IsReducedInvolutionSystem (zmodTwoFinOneSystem.{u}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [zmodTwoFinOneSystem]
  · simp [zmodTwoFinOneSystem]
  · intro A B
    by_cases hA : (0 : Fin 1) ∈ A <;> by_cases hB : (0 : Fin 1) ∈ B <;>
      simp [zmodTwoFinOneSystem, hA, hB]
  · intro i
    fin_cases i
    have htop : zmodTwoFinOneSystem.{u} {(0 : Fin 1)} = ⊤ := by simp [zmodTwoFinOneSystem]
    change Nat.card (zmodTwoFinOneSystem.{u} {(0 : Fin 1)}) = 2
    rw [htop]
    have e : (⊤ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) ≃
        ULift.{u} (Multiplicative (ZMod 2)) :=
      (Subgroup.topEquiv).toEquiv
    rw [Nat.card_congr e, natCard_ulift_zmod_two.{u}]

/-- For `d = 1`, the coset complex of the `ULift.{u} (Multiplicative (ZMod 2))` system is
flag-no-square. -/
theorem isFlagNoSquare_cosetComplex_zmod_two_fin_one.{u} :
    (cosetComplex (fun i : Fin 1 ↦ zmodTwoFinOneSystem.{u} ({i}ᶜ))).IsFlagNoSquare := by
  let H : Fin 1 → Subgroup (ULift.{u} (Multiplicative (ZMod 2))) :=
    fun i ↦ zmodTwoFinOneSystem.{u} ({i}ᶜ)
  have hAdjFalse : ∀ u v, ¬ (cosetComplex H).oneSkeleton.Adj u v := by
    intro u v hadj
    have hidx := (cosetComplex_oneSkeleton_adj_iff.mp hadj).1
    exact hidx (Subsingleton.elim u.1 v.1)
  have h1sk : (cosetComplex H).oneSkeleton = ⊥ := by
    ext u v
    simp [hAdjFalse u v]
  refine ⟨?_, ?_⟩
  · rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff]
    refine le_antisymm ?_ (AbstractSimplicialComplex.le_flagClosure _)
    intro σ hσ
    obtain ⟨hσne, hσcl⟩ := AbstractSimplicialComplex.mem_flagClosure_iff.mp hσ
    have hsub : σ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      exact hAdjFalse a b (hσcl ha hb hne)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hsub (Finset.card_pos.mpr hσne))
    exact (cosetComplex H).singleton_mem v
  · rw [h1sk]
    exact SimpleGraph.hasChordalFourCycles_bot

/-- Canonical reflection system in `ULift.{u} (DihedralGroup n)` indexed by `Fin 2`. -/
@[expose] def dihedralFinTwoSystem.{u} (n : ℕ) (A : Finset (Fin 2)) :
    Subgroup (ULift.{u} (DihedralGroup n)) :=
  if (0 : Fin 2) ∈ A ∧ (1 : Fin 2) ∈ A then ⊤
  else if (0 : Fin 2) ∈ A then Subgroup.closure {⟨DihedralGroup.sr 0⟩}
  else if (1 : Fin 2) ∈ A then Subgroup.closure {⟨DihedralGroup.sr 1⟩}
  else ⊥

/-- Definitional equation for `Subgroup.dihedralFinTwoSystem`. -/
lemma dihedralFinTwoSystem_def.{u} (n : ℕ) (A : Finset (Fin 2)) :
    dihedralFinTwoSystem.{u} n A =
      if (0 : Fin 2) ∈ A ∧ (1 : Fin 2) ∈ A then ⊤
      else if (0 : Fin 2) ∈ A then Subgroup.closure {⟨DihedralGroup.sr 0⟩}
      else if (1 : Fin 2) ∈ A then Subgroup.closure {⟨DihedralGroup.sr 1⟩}
      else ⊥ := rfl

private lemma mem_closure_involution_iff {G : Type*} [Group G] {s : G} (hs : s * s = 1)
    {x : G} : x ∈ Subgroup.closure ({s} : Set G) ↔ x = 1 ∨ x = s := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Or.inr (Set.mem_singleton_iff.mp hy)
    | one => exact Or.inl rfl
    | mul y z _ _ hy hz =>
      rcases hy with hy1 | hys <;> rcases hz with hz1 | hzs
      · exact Or.inl (by rw [hy1, hz1, mul_one])
      · exact Or.inr (by rw [hy1, hzs, one_mul])
      · exact Or.inr (by rw [hys, hz1, mul_one])
      · exact Or.inl (by rw [hys, hzs, hs])
    | inv y _ hy =>
      rcases hy with hy1 | hys
      · exact Or.inl (by rw [hy1, inv_one])
      · exact Or.inr (by rw [hys]; exact inv_eq_of_mul_eq_one_right hs)
  · rintro (rfl | hxs)
    · exact (Subgroup.closure ({s} : Set G)).one_mem
    · rw [hxs]
      exact Subgroup.subset_closure (Set.mem_singleton s)

private lemma natCard_closure_involution {G : Type*} [Group G] {s : G}
    (hs : s * s = 1) (hs1 : s ≠ 1) : Nat.card (Subgroup.closure ({s} : Set G)) = 2 := by
  classical
  let e : Subgroup.closure ({s} : Set G) ≃ ({x : G // x ∈ ({1, s} : Finset G)}) :=
    { toFun := fun x ↦ ⟨x.1, by
        rcases (mem_closure_involution_iff hs).mp x.2 with h | h <;> simp [h]⟩
      invFun := fun x ↦ ⟨x.1, by
        rcases Finset.mem_insert.mp x.2 with h | h
        · rw [h]; exact (Subgroup.closure ({s} : Set G)).one_mem
        · rw [Finset.mem_singleton.mp h]
          exact Subgroup.subset_closure (Set.mem_singleton s)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_pair hs1.symm

private lemma isReducedInvolutionSystem_dihedral_of_ge_two.{u} {n : ℕ} (hn : 2 ≤ n) :
    IsReducedInvolutionSystem (dihedralFinTwoSystem.{u} n) := by
  have : NeZero n := ⟨by omega⟩
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_zero] at hval
    have h1 : (1 : ZMod n).val = 1 := by rw [@ZMod.val_one n ⟨by omega⟩]
    omega
  let s₀ : ULift.{u} (DihedralGroup n) := ⟨DihedralGroup.sr 0⟩
  let s₁ : ULift.{u} (DihedralGroup n) := ⟨DihedralGroup.sr 1⟩
  have hs₀ : s₀ * s₀ = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr 0 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hs₁ : s₁ * s₁ = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (1 : ZMod n) * DihedralGroup.sr 1 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hs₀_ne1 : s₀ ≠ 1 := by
    intro h
    have hdown := congrArg ULift.down h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r 0 at hdown
    cases hdown
  have hs₁_ne1 : s₁ ≠ 1 := by
    intro h
    have hdown := congrArg ULift.down h
    change DihedralGroup.sr (1 : ZMod n) = DihedralGroup.r 0 at hdown
    cases hdown
  have hinf : Subgroup.closure {s₀} ⊓ Subgroup.closure {s₁} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₀, hx₁⟩
    rcases (mem_closure_involution_iff hs₀).mp hx₀ with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · rcases (mem_closure_involution_iff hs₁).mp hx₁ with h | h
      · exact Subgroup.mem_bot.mpr h
      · exfalso
        have hdown := congrArg ULift.down h
        change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.sr 1 at hdown
        exact h01 (DihedralGroup.sr.inj hdown)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dihedralFinTwoSystem]
  · simp [dihedralFinTwoSystem]
  · intro A B
    by_cases hA0 : (0 : Fin 2) ∈ A <;> by_cases hA1 : (1 : Fin 2) ∈ A <;>
      by_cases hB0 : (0 : Fin 2) ∈ B <;> by_cases hB1 : (1 : Fin 2) ∈ B <;>
      simp only [dihedralFinTwoSystem, Finset.mem_inter, hA0, hA1, hB0, hB1,
        and_self, and_true, and_false, ↓reduceIte,
        top_inf_eq, inf_top_eq, bot_inf_eq, inf_bot_eq, inf_idem]
    · exact hinf
    · rw [inf_comm]
      exact hinf
  · intro i
    fin_cases i
    · have h0 : dihedralFinTwoSystem.{u} n {(0 : Fin 2)} = Subgroup.closure {s₀} := by
        have hm0 : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Finset (Fin 2)) := by decide
        have hm1 : (1 : Fin 2) ∉ ({(0 : Fin 2)} : Finset (Fin 2)) := by decide
        simp [dihedralFinTwoSystem, hm0, hm1, s₀]
      change Nat.card (dihedralFinTwoSystem.{u} n {(0 : Fin 2)}) = 2
      rw [h0]
      exact natCard_closure_involution hs₀ hs₀_ne1
    · have h1 : dihedralFinTwoSystem.{u} n {(1 : Fin 2)} = Subgroup.closure {s₁} := by
        have hm0 : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
        have hm1 : (1 : Fin 2) ∈ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
        simp [dihedralFinTwoSystem, hm0, hm1, s₁]
      change Nat.card (dihedralFinTwoSystem.{u} n {(1 : Fin 2)}) = 2
      rw [h1]
      exact natCard_closure_involution hs₁ hs₁_ne1

private lemma isFlag_cosetComplex_fin_two {G : Type*} [Group G] (H : Fin 2 → Subgroup G) :
    (cosetComplex H).IsFlag := by
  classical
  rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff]
  refine le_antisymm ?_ (AbstractSimplicialComplex.le_flagClosure _)
  intro σ hσ
  obtain ⟨hσne, hσcl⟩ := AbstractSimplicialComplex.mem_flagClosure_iff.mp hσ
  have hcard : σ.card ≤ 2 := by
    have hinj : Set.InjOn Sigma.fst (σ : Set (Σ i : Fin 2, G ⧸ H i)) := by
      intro u hu v hv hfst
      by_contra hne
      exact (cosetComplex_oneSkeleton_adj_iff.mp (hσcl hu hv hne)).1 hfst
    have hle := Finset.card_image_of_injOn hinj ▸
      Finset.card_le_univ (σ.image Sigma.fst)
    simpa [Fintype.card_fin] using hle
  have hpos : 0 < σ.card := Finset.card_pos.mpr hσne
  rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    exact (cosetComplex H).singleton_mem v
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    have hadj : (cosetComplex H).oneSkeleton.Adj u v :=
      hσcl (Finset.mem_insert_self u {v})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    exact (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2

/-- For `d = 2`, `ULift.{u} (DihedralGroup 3)` admits a reduced involution system. -/
theorem isReducedInvolutionSystem_dihedral_three_fin_two.{u} :
    IsReducedInvolutionSystem (dihedralFinTwoSystem.{u} 3) :=
  isReducedInvolutionSystem_dihedral_of_ge_two.{u} (by omega)

private lemma dihedral_three_fourCycle_false.{u}
    {u₀ u₁ u₂ u₃ : Σ i : Fin 2, ULift.{u} (DihedralGroup 3) ⧸
      (fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ)) i}
    (i0 : u₀.1 = 0) (i1 : u₁.1 = 1) (i2 : u₂.1 = 0) (i3 : u₃.1 = 1)
    (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃)
    (b01 : (cosetComplex (fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ))).oneSkeleton.Adj u₀ u₁)
    (b12 : (cosetComplex (fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ))).oneSkeleton.Adj u₁ u₂)
    (b23 : (cosetComplex (fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ))).oneSkeleton.Adj u₂ u₃)
    (b30 : (cosetComplex (fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ))).oneSkeleton.Adj u₃ u₀) :
    False := by
  let H : Fin 2 → Subgroup (ULift.{u} (DihedralGroup 3)) :=
    fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ)
  obtain ⟨-, g₀₁, hg₀₁_0, hg₀₁_1⟩ := cosetComplex_oneSkeleton_adj_iff.mp b01
  obtain ⟨-, g₁₂, hg₁₂_1, hg₁₂_2⟩ := cosetComplex_oneSkeleton_adj_iff.mp b12
  obtain ⟨-, g₂₃, hg₂₃_2, hg₂₃_3⟩ := cosetComplex_oneSkeleton_adj_iff.mp b23
  obtain ⟨-, g₃₀, hg₃₀_3, hg₃₀_0⟩ := cosetComplex_oneSkeleton_adj_iff.mp b30
  let s₀ : ULift.{u} (DihedralGroup 3) := ⟨DihedralGroup.sr 0⟩
  let s₁ : ULift.{u} (DihedralGroup 3) := ⟨DihedralGroup.sr 1⟩
  have hs₀ : s₀ * s₀ = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.sr 0 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hs₁ : s₁ * s₁ = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (1 : ZMod 3) * DihedralGroup.sr 1 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hH0 : H 0 = Subgroup.closure {s₁} := by
    change dihedralFinTwoSystem.{u} 3 ({(0 : Fin 2)}ᶜ) = _
    have hc : ({(0 : Fin 2)}ᶜ : Finset (Fin 2)) = {1} := by decide
    rw [hc]
    simp [dihedralFinTwoSystem, s₁]
  have hH1 : H 1 = Subgroup.closure {s₀} := by
    change dihedralFinTwoSystem.{u} 3 ({(1 : Fin 2)}ᶜ) = _
    have hc : ({(1 : Fin 2)}ᶜ : Finset (Fin 2)) = {0} := by decide
    rw [hc]
    simp [dihedralFinTwoSystem, s₀]
  have ha_mem : g₀₁⁻¹ * g₃₀ ∈ H 0 := coset_inv_mul_mem_of_eq i0 hg₀₁_0 hg₃₀_0
  have hb_mem : g₃₀⁻¹ * g₂₃ ∈ H 1 := coset_inv_mul_mem_of_eq i3 hg₃₀_3 hg₂₃_3
  have hc_mem : g₂₃⁻¹ * g₁₂ ∈ H 0 := coset_inv_mul_mem_of_eq i2 hg₂₃_2 hg₁₂_2
  have hd_mem : g₁₂⁻¹ * g₀₁ ∈ H 1 := coset_inv_mul_mem_of_eq i1 hg₁₂_1 hg₀₁_1
  have ha_ne1 : g₀₁⁻¹ * g₃₀ ≠ 1 := fun h1 ↦
    h13 (sigma_eq_of_coset_eq (i1.trans i3.symm) hg₀₁_1 hg₂₃_3
      (by rw [i1, eq_of_inv_mul_eq_one h1]; exact hb_mem))
  have hb_ne1 : g₃₀⁻¹ * g₂₃ ≠ 1 := fun h1 ↦
    h02 (sigma_eq_of_coset_eq (i0.trans i2.symm) hg₀₁_0 hg₂₃_2
      (by rw [i0, ← eq_of_inv_mul_eq_one h1]; exact ha_mem))
  have hc_ne1 : g₂₃⁻¹ * g₁₂ ≠ 1 := fun h1 ↦
    h13.symm (sigma_eq_of_coset_eq (i3.trans i1.symm) hg₃₀_3 hg₁₂_1
      (by rw [i3, ← eq_of_inv_mul_eq_one h1]; exact hb_mem))
  have hd_ne1 : g₁₂⁻¹ * g₀₁ ≠ 1 := fun h1 ↦
    h02.symm (sigma_eq_of_coset_eq (i2.trans i0.symm) hg₂₃_2 hg₀₁_0
      (by rw [i2, ← eq_of_inv_mul_eq_one h1]; exact hc_mem))
  rw [hH0] at ha_mem hc_mem
  rw [hH1] at hb_mem hd_mem
  have ha_eq := ((mem_closure_involution_iff hs₁).mp ha_mem).resolve_left ha_ne1
  have hb_eq := ((mem_closure_involution_iff hs₀).mp hb_mem).resolve_left hb_ne1
  have hc_eq := ((mem_closure_involution_iff hs₁).mp hc_mem).resolve_left hc_ne1
  have hd_eq := ((mem_closure_involution_iff hs₀).mp hd_mem).resolve_left hd_ne1
  have hprod : (g₀₁⁻¹ * g₃₀) * (g₃₀⁻¹ * g₂₃) * (g₂₃⁻¹ * g₁₂) * (g₁₂⁻¹ * g₀₁) = 1 := by
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
  rw [ha_eq, hb_eq, hc_eq, hd_eq] at hprod
  have hdown := congrArg ULift.down hprod
  change (DihedralGroup.sr (1 : ZMod 3) * DihedralGroup.sr 0) *
    DihedralGroup.sr 1 * DihedralGroup.sr 0 = 1 at hdown
  exact absurd hdown (by decide)

/-- For `d = 2`, the coset complex of the `ULift.{u} (DihedralGroup 3)` system is flag-no-square
(its `1`-skeleton is a `6`-cycle). -/
theorem isFlagNoSquare_cosetComplex_dihedral_three_fin_two.{u} :
    (cosetComplex (fun i : Fin 2 ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ))).IsFlagNoSquare := by
  let H : Fin 2 → Subgroup (ULift.{u} (DihedralGroup 3)) :=
    fun i ↦ dihedralFinTwoSystem.{u} 3 ({i}ᶜ)
  refine ⟨isFlag_cosetComplex_fin_two H, ?_⟩
  intro v₀ v₁ v₂ v₃ _ h02 _ _ h13 _ a01 a12 a23 a30
  exfalso
  have h01_c := (cosetComplex_oneSkeleton_adj_iff.mp a01).1
  have h12_c := (cosetComplex_oneSkeleton_adj_iff.mp a12).1
  have h23_c := (cosetComplex_oneSkeleton_adj_iff.mp a23).1
  have fin_two_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by intro x; fin_cases x <;> simp
  rcases fin_two_cases v₀.1 with h0 | h0
  · have h1 : v₁.1 = 1 :=
      (fin_two_cases v₁.1).resolve_left fun c ↦ h01_c (h0.trans c.symm)
    have h2 : v₂.1 = 0 :=
      (fin_two_cases v₂.1).resolve_right fun c ↦ h12_c (h1.trans c.symm)
    have h3 : v₃.1 = 1 :=
      (fin_two_cases v₃.1).resolve_left fun c ↦ h23_c (h2.trans c.symm)
    exact dihedral_three_fourCycle_false h0 h1 h2 h3 h02 h13 a01 a12 a23 a30
  · have h1 : v₁.1 = 0 :=
      (fin_two_cases v₁.1).resolve_right fun c ↦ h01_c (h0.trans c.symm)
    have h2 : v₂.1 = 1 :=
      (fin_two_cases v₂.1).resolve_left fun c ↦ h12_c (h1.trans c.symm)
    have h3 : v₃.1 = 0 :=
      (fin_two_cases v₃.1).resolve_right fun c ↦ h23_c (h2.trans c.symm)
    exact dihedral_three_fourCycle_false h1 h2 h3 h0 h13 h02.symm a12 a23 a30 a01

/-- Under standard Lean axioms, sharpness counterexample: on `ULift.{u} (DihedralGroup 2)`
(isomorphic to `(ℤ/2ℤ)²`), the coordinate reflections satisfy `Subgroup.IsReducedInvolutionSystem`,
yet the resulting coset complex fails `IsFlagNoSquare` because its `1`-skeleton is a `4`-cycle. -/
theorem not_isFlagNoSquare_cosetComplex_dihedral_two_fin_two.{u} :
    IsReducedInvolutionSystem (dihedralFinTwoSystem.{u} 2) ∧
      ¬ (cosetComplex (fun i : Fin 2 ↦ dihedralFinTwoSystem.{u} 2 ({i}ᶜ))).IsFlagNoSquare := by
  refine ⟨isReducedInvolutionSystem_dihedral_of_ge_two.{u} (by omega), fun hnsq ↦ ?_⟩
  let G := ULift.{u} (DihedralGroup 2)
  let H : Fin 2 → Subgroup G := fun i ↦ dihedralFinTwoSystem.{u} 2 ({i}ᶜ)
  let r0 : G := ⟨DihedralGroup.r 0⟩
  let sr0 : G := ⟨DihedralGroup.sr 0⟩
  let sr1 : G := ⟨DihedralGroup.sr 1⟩
  let sr01 : G := ⟨DihedralGroup.sr 0 * DihedralGroup.sr 1⟩
  have hr0_one : r0 = 1 := rfl
  let v₀ : Σ i : Fin 2, G ⧸ H i := ⟨0, (r0 : G ⧸ H 0)⟩
  let v₁ : Σ i : Fin 2, G ⧸ H i := ⟨1, (r0 : G ⧸ H 1)⟩
  let v₂ : Σ i : Fin 2, G ⧸ H i := ⟨0, (sr0 : G ⧸ H 0)⟩
  let v₃ : Σ i : Fin 2, G ⧸ H i := ⟨1, (sr01 : G ⧸ H 1)⟩
  have hH0 : H 0 = Subgroup.closure {sr1} := by
    change dihedralFinTwoSystem.{u} 2 ({(0 : Fin 2)}ᶜ) = _
    have hc : ({(0 : Fin 2)}ᶜ : Finset (Fin 2)) = {1} := by decide
    rw [hc]
    simp [dihedralFinTwoSystem, sr1]
  have hH1 : H 1 = Subgroup.closure {sr0} := by
    change dihedralFinTwoSystem.{u} 2 ({(1 : Fin 2)}ᶜ) = _
    have hc : ({(1 : Fin 2)}ᶜ : Finset (Fin 2)) = {0} := by decide
    rw [hc]
    simp [dihedralFinTwoSystem, sr0]
  have hsr0_sq : sr0 * sr0 = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (0 : ZMod 2) * DihedralGroup.sr 0 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hsr1_sq : sr1 * sr1 = 1 := by
    apply ULift.ext
    change DihedralGroup.sr (1 : ZMod 2) * DihedralGroup.sr 1 = 1
    simp [DihedralGroup.sr_mul_sr]
  have hv02 : v₀ ≠ v₂ := by
    intro h
    have hq : (r0 : G ⧸ H 0) = (sr0 : G ⧸ H 0) :=
      eq_of_heq ((Sigma.ext_iff.mp h).2)
    rw [QuotientGroup.eq, hr0_one, inv_one, one_mul, hH0,
      mem_closure_involution_iff hsr1_sq] at hq
    rcases hq with h1 | h2
    · exact absurd (congrArg ULift.down h1) (by decide)
    · exact absurd (congrArg ULift.down h2) (by decide)
  have hv13 : v₁ ≠ v₃ := by
    intro h
    have hq : (r0 : G ⧸ H 1) = (sr01 : G ⧸ H 1) :=
      eq_of_heq ((Sigma.ext_iff.mp h).2)
    rw [QuotientGroup.eq, hr0_one, inv_one, one_mul, hH1,
      mem_closure_involution_iff hsr0_sq] at hq
    rcases hq with h1 | h2
    · exact absurd (congrArg ULift.down h1) (by decide)
    · exact absurd (congrArg ULift.down h2) (by decide)
  have hv01 : v₀ ≠ v₁ := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  have hv03 : v₀ ≠ v₃ := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  have hv12 : v₁ ≠ v₂ := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  have hv23 : v₂ ≠ v₃ := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  have a01 : (cosetComplex H).oneSkeleton.Adj v₀ v₁ :=
    cosetComplex_oneSkeleton_adj_iff.mpr ⟨by decide, r0, rfl, rfl⟩
  have a12 : (cosetComplex H).oneSkeleton.Adj v₁ v₂ := by
    refine cosetComplex_oneSkeleton_adj_iff.mpr ⟨by decide, sr0, ?_, rfl⟩
    change (sr0 : G ⧸ H 1) = (r0 : G ⧸ H 1)
    rw [QuotientGroup.eq, hH1, mem_closure_involution_iff hsr0_sq]
    right
    apply ULift.ext
    change (DihedralGroup.sr (0 : ZMod 2))⁻¹ * DihedralGroup.r 0 = DihedralGroup.sr 0
    decide
  have a23 : (cosetComplex H).oneSkeleton.Adj v₂ v₃ := by
    refine cosetComplex_oneSkeleton_adj_iff.mpr ⟨by decide, sr01, ?_, rfl⟩
    change (sr01 : G ⧸ H 0) = (sr0 : G ⧸ H 0)
    rw [QuotientGroup.eq, hH0, mem_closure_involution_iff hsr1_sq]
    right
    apply ULift.ext
    change (DihedralGroup.sr (0 : ZMod 2) * DihedralGroup.sr 1)⁻¹ * DihedralGroup.sr 0 =
      DihedralGroup.sr 1
    decide
  have a30 : (cosetComplex H).oneSkeleton.Adj v₃ v₀ := by
    refine cosetComplex_oneSkeleton_adj_iff.mpr ⟨by decide, sr1, ?_, ?_⟩
    · change (sr1 : G ⧸ H 1) = (sr01 : G ⧸ H 1)
      rw [QuotientGroup.eq, hH1, mem_closure_involution_iff hsr0_sq]
      right
      apply ULift.ext
      change (DihedralGroup.sr (1 : ZMod 2))⁻¹ *
        (DihedralGroup.sr 0 * DihedralGroup.sr 1) = DihedralGroup.sr 0
      decide
    · change (sr1 : G ⧸ H 0) = (r0 : G ⧸ H 0)
      rw [QuotientGroup.eq, hH0, mem_closure_involution_iff hsr1_sq]
      right
      apply ULift.ext
      change (DihedralGroup.sr (1 : ZMod 2))⁻¹ * DihedralGroup.r 0 = DihedralGroup.sr 1
      decide
  rcases hnsq.hasChordalFourCycles_oneSkeleton hv01 hv02 hv03 hv12 hv13 hv23 a01 a12 a23 a30 with
    d02 | d13
  · exact absurd (cosetComplex_oneSkeleton_adj_iff.mp d02).1 (by decide)
  · exact absurd (cosetComplex_oneSkeleton_adj_iff.mp d13).1 (by decide)

/-- Under standard Lean axioms, sharpness counterexample: on `ULift.{u} (Multiplicative (ZMod 2))`
with `α = Fin 2`, the constant-`⊤` system on nonempty subsets fails the intersection axiom
`F A ⊓ F B = F (A ∩ B)` of `Subgroup.IsReducedInvolutionSystem`. -/
theorem not_isReducedInvolutionSystem_constant_top_fin_two.{u} :
    ¬ IsReducedInvolutionSystem
      (fun A : Finset (Fin 2) ↦
        if A.Nonempty then (⊤ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) else ⊥) := by
  intro hF
  have hcap := hF.2.2.1 {0} {1}
  have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  rw [hinter] at hcap
  dsimp only at hcap
  have h0 : (if ({0} : Finset (Fin 2)).Nonempty
      then (⊤ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) else ⊥) = ⊤ := by
    simp [Finset.singleton_nonempty]
  have h1 : (if ({1} : Finset (Fin 2)).Nonempty
      then (⊤ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) else ⊥) = ⊤ := by
    simp [Finset.singleton_nonempty]
  have he : (if (∅ : Finset (Fin 2)).Nonempty
      then (⊤ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) else ⊥) = ⊥ := by
    simp [Finset.not_nonempty_empty]
  rw [h0, h1, he, top_inf_eq] at hcap
  have hbot : (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
      ULift.{u} (Multiplicative (ZMod 2))) ∈
      (⊥ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))) := by
    rw [← hcap]
    trivial
  rw [Subgroup.mem_bot] at hbot
  have hdown := congrArg (fun x : ULift.{u} (Multiplicative (ZMod 2)) ↦ Multiplicative.toAdd x.down)
    hbot
  exact absurd hdown (by decide)

end WitnessesAndSharpness

section JanuszkiewiczSwiatkowskiTheorem

private lemma isReducedInvolutionSystem_range_retract {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [Group G] {gen : α → G} {retract : Finset α → G →* G}
    (hR : IsInvolutionRetract gen retract) :
    IsReducedInvolutionSystem (fun A ↦ (retract A).range) :=
  ⟨hR.range_retract_univ, hR.range_retract_empty, hR.range_retract_inf,
    hR.natCard_range_retract_singleton⟩

private lemma isFlag_cosetComplex_of_isInvolutionRetract {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [Group G] {gen : α → G} {retract : Finset α → G →* G}
    (hR : IsInvolutionRetract gen retract) :
    (cosetComplex (fun i : α ↦ (retract ({i}ᶜ)).range)).IsFlag := by
  let H : α → Subgroup G := fun i ↦ (retract ({i}ᶜ)).range
  rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff]
  refine le_antisymm ?_ (AbstractSimplicialComplex.le_flagClosure _)
  intro σ hσ
  classical
  obtain ⟨hσne, hσcl⟩ := AbstractSimplicialComplex.mem_flagClosure_iff.mp hσ
  have hinj : Set.InjOn Sigma.fst (σ : Set (Σ i : α, G ⧸ H i)) := by
    intro u hu v hv hfst
    by_contra hne
    exact (cosetComplex_oneSkeleton_adj_iff.mp (hσcl hu hv hne)).1 hfst
  let I : Finset α := σ.image Sigma.fst
  have hIne : I.Nonempty := hσne.image Sigma.fst
  have hrep : ∀ i : α, ∃ g : G, ∀ v ∈ σ, v.1 = i → (g : G ⧸ H v.1) = v.2 := by
    intro i
    by_cases hi : ∃ v ∈ σ, v.1 = i
    · obtain ⟨⟨i₀, q₀⟩, hv, rfl⟩ := hi
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q₀
      refine ⟨g, fun w hw hwi ↦ ?_⟩
      have hEq : w = ⟨i₀, q₀⟩ := hinj hw hv hwi
      subst hEq
      exact hg
    · exact ⟨1, fun v hv hvi ↦ False.elim (hi ⟨v, hv, hvi⟩)⟩
  choose g hg using hrep
  have hpair : ∀ i ∈ I, ∀ j ∈ I,
      ∃ x : G, (g i)⁻¹ * x ∈ H i ∧ (g j)⁻¹ * x ∈ H j := by
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    by_cases huv : u = v
    · subst huv
      exact ⟨g u.1, by simp, by simp⟩
    · obtain ⟨-, x, hxu, hxv⟩ := cosetComplex_oneSkeleton_adj_iff.mp (hσcl hu hv huv)
      have hgu : (g u.1 : G ⧸ H u.1) = u.2 := hg u.1 u hu rfl
      have hgv : (g v.1 : G ⧸ H v.1) = v.2 := hg v.1 v hv rfl
      exact ⟨x, QuotientGroup.eq.mp (hgu.trans hxu.symm),
        QuotientGroup.eq.mp (hgv.trans hxv.symm)⟩
  obtain ⟨x, hx⟩ := hR.exists_mem_iInter_coset hIne g hpair
  refine mem_cosetComplex_iff.mpr ⟨hσne, x, fun v hv ↦ ?_⟩
  have hxv : (g v.1)⁻¹ * x ∈ H v.1 := hx v.1 (Finset.mem_image_of_mem Sigma.fst hv)
  have hgv : (g v.1 : G ⧸ H v.1) = v.2 := hg v.1 v hv rfl
  exact (QuotientGroup.eq.mpr hxv).symm.trans hgv

private lemma hasChordalFourCycles_cosetComplex_of_isExtraRetractible {α : Type*} [Fintype α]
    [DecidableEq α] {G : Type*} [Group G] {gen : α → G} {retract : Finset α → G →* G}
    (hS : IsExtraRetractible gen retract) :
    (cosetComplex (fun i : α ↦ (retract ({i}ᶜ)).range)).oneSkeleton.HasChordalFourCycles := by
  let H : α → Subgroup G := fun i ↦ (retract ({i}ᶜ)).range
  intro v₀ v₁ v₂ v₃ _ hv02 _ _ hv13 _ a01 a12 a23 a30
  obtain ⟨h01, x₀₁, hx01_0, hx01_1⟩ := cosetComplex_oneSkeleton_adj_iff.mp a01
  obtain ⟨h12, x₁₂, hx12_1, hx12_2⟩ := cosetComplex_oneSkeleton_adj_iff.mp a12
  obtain ⟨-, x₂₃, hx23_2, hx23_3⟩ := cosetComplex_oneSkeleton_adj_iff.mp a23
  obtain ⟨-, x₃₀, hx30_3, hx30_0⟩ := cosetComplex_oneSkeleton_adj_iff.mp a30
  let a : G := x₀₁⁻¹ * x₃₀
  let b : G := x₃₀⁻¹ * x₂₃
  let c : G := x₂₃⁻¹ * x₁₂
  let e : G := x₁₂⁻¹ * x₀₁
  have ha : a ∈ H v₀.1 := QuotientGroup.eq.mp (hx01_0.trans hx30_0.symm)
  have hb : b ∈ H v₃.1 := QuotientGroup.eq.mp (hx30_3.trans hx23_3.symm)
  have hc : c ∈ H v₂.1 := QuotientGroup.eq.mp (hx23_2.trans hx12_2.symm)
  have he : e ∈ H v₁.1 := QuotientGroup.eq.mp (hx12_1.trans hx01_1.symm)
  have hprod : a * b * c * e = 1 := by dsimp only [a, b, c, e]; group
  rcases hS.exists_mul_eq_or_exists_mul_eq_of_mul_four_eq_one h01 h12 ha hb hc he hprod with
    ⟨u, hu, y, hy, huy⟩ | ⟨u, hu, y, hy, huy⟩
  · left
    let w : G := x₃₀ * u
    have hw₀ : (w : G ⧸ H v₀.1) = v₀.2 := by
      refine (QuotientGroup.eq.mpr ?_).symm.trans hx01_0
      have hEq : x₀₁⁻¹ * w = a * u := by dsimp only [w, a]; group
      rw [hEq]
      exact Subgroup.mul_mem _ ha hu
    have hw₂ : (w : G ⧸ H v₂.1) = v₂.2 := by
      refine (QuotientGroup.eq.mpr ?_).symm.trans hx12_2
      have hEq : x₁₂⁻¹ * w = c⁻¹ * y⁻¹ := by
        calc x₁₂⁻¹ * w = (x₂₃⁻¹ * x₁₂)⁻¹ * ((x₃₀⁻¹ * x₂₃)⁻¹ * u) := by dsimp only [w]; group
          _ = c⁻¹ * (b⁻¹ * u) := rfl
          _ = c⁻¹ * y⁻¹ := by rw [← huy]; group
      rw [hEq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) (Subgroup.inv_mem _ hy)
    have hc02 : v₀.1 ≠ v₂.1 := fun hc02 ↦
      hv02 (sigma_eq_of_coset_eq hc02 hw₀ hw₂ (by simp))
    exact cosetComplex_oneSkeleton_adj_iff.mpr ⟨hc02, w, hw₀, hw₂⟩
  · right
    let w : G := x₀₁ * u
    have hw₁ : (w : G ⧸ H v₁.1) = v₁.2 := by
      refine (QuotientGroup.eq.mpr ?_).symm.trans hx01_1
      have hEq : x₀₁⁻¹ * w = u := by dsimp only [w]; group
      rw [hEq]
      exact hu
    have hw₃ : (w : G ⧸ H v₃.1) = v₃.2 := by
      refine (QuotientGroup.eq.mpr ?_).symm.trans hx30_3
      have hEq : x₃₀⁻¹ * w = y⁻¹ := by
        calc x₃₀⁻¹ * w = (x₀₁⁻¹ * x₃₀)⁻¹ * u := by dsimp only [w]; group
          _ = a⁻¹ * u := rfl
          _ = y⁻¹ := by rw [← huy]; group
      rw [hEq]
      exact Subgroup.inv_mem _ hy
    have hc13 : v₁.1 ≠ v₃.1 := fun hc13 ↦
      hv13 (sigma_eq_of_coset_eq hc13 hw₁ hw₃ (by simp))
    exact cosetComplex_oneSkeleton_adj_iff.mpr ⟨hc13, w, hw₁, hw₃⟩

/-- **Januszkiewicz–Świątkowski Extra Retractible Complex Theorem** (T. Januszkiewicz and
J. Świątkowski, *Hyperbolic Coxeter groups of large dimension*, Comment. Math. Helv. **78** (2003),
555–583, Sections 3–6, Propositions 3.2, 4.1, 5.12, and 6): for every dimension `d ≥ 1`, there
exists a finite group `G` and a reduced involution system `F : Finset (Fin d) → Subgroup G`
whose associated coset complex `Subgroup.cosetComplex (fun i ↦ F ({i}ᶜ))` is flag-no-square. -/
theorem januszkiewicz_swiatkowski_exists_extraRetractible.{u} {d : ℕ} (hd : 1 ≤ d) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (F : Finset (Fin d) → Subgroup G),
      IsReducedInvolutionSystem F ∧
        (cosetComplex (fun i : Fin d ↦ F ({i}ᶜ))).IsFlagNoSquare := by
  obtain ⟨G, hGrp, hFin, gen, retract, hS⟩ := exists_finite_isExtraRetractible.{u} hd
  exact ⟨G, hGrp, hFin, fun A ↦ (retract A).range,
    isReducedInvolutionSystem_range_retract hS.1,
    ⟨isFlag_cosetComplex_of_isInvolutionRetract hS.1,
      hasChordalFourCycles_cosetComplex_of_isExtraRetractible hS⟩⟩

/-- Finite coset-complex specialization of
`Subgroup.januszkiewicz_swiatkowski_exists_extraRetractible`: for every `d ≥ 1`, there exists a
finite group `G` and `d` subgroups `H : Fin d → Subgroup G` such that each `i` admits an
involution `z ∈ (⋂ j ≠ i, H j) \ H i` and `Subgroup.cosetComplex H` is pure of dimension `d - 1`
and flag-no-square. -/
theorem exists_finite_cosetComplex_isPure_isFlagNoSquare.{u} {d : ℕ} (hd : 1 ≤ d) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (H : Fin d → Subgroup G),
      (∀ i : Fin d, ∃ z : G, z ^ 2 = 1 ∧ (∀ j : Fin d, j ≠ i → z ∈ H j) ∧ z ∉ H i) ∧
        (cosetComplex H).toPreAbstractSimplicialComplex.IsPure (d - 1) ∧
        (cosetComplex H).IsFlagNoSquare := by
  obtain ⟨G, _, _, F, hF, hnsq⟩ := januszkiewicz_swiatkowski_exists_extraRetractible.{u} hd
  exact ⟨G, inferInstance, inferInstance, fun i ↦ F ({i}ᶜ),
    fun i ↦ hF.exists_mem_sdiff i, isPure_cosetComplex hd _, hnsq⟩

end JanuszkiewiczSwiatkowskiTheorem

end Subgroup
