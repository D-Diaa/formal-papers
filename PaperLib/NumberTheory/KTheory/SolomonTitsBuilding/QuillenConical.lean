module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.ConicalPoset
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.Sphere.Zero
public import TauCeti.Topology.WedgeSum

/-!
# Quillen's Star Subposet, Opposite Hyperplanes, and Inductive Building Structure

Following D. Quillen (1973), *Finite generation of the groups K_i of rings of algebraic integers*,
LNM 341, §2 (Proof of Theorem 2), and C. A. Weibel (2013), *The K-Book*, GSM 145, Ch. IV.8–9,
this module formalizes under standard Lean axioms Quillen's conical decomposition of the spherical
Tits building `T(V)` relative to a line `L₀`:

* `NonComplementarySubposet` and `OppositeHyperplane`: the partition of `ProperSubspace F V` into
  subspaces failing complementarity with `L₀` (`L₀ ≤ W` or `L₀ ⊔ W ≠ ⊤`) and subspaces
  complementary to `L₀`.
* `sup_ne_top_of_not_isCompl`, `supLineOrderHom`, `nonComplementaryConicalContraction`, and
  `contractibleSpace_nonComplementarySubposet`: Quillen's one-step algebraic closure contraction
  `W ↦ W ⊔ L₀` making `NonComplementarySubposet F V L₀` conically contractible for all `dim V ≥ 2`
  (with `eq_baseLine_of_finrank_eq_two` handling the degenerate singleton case `dim V = 2`).
* `not_lt_of_oppositeHyperplane`, `not_le_of_ne_oppositeHyperplane`, `lowerLinkSubspaceEquiv`,
  `lowerLinkEquiv`, `face_subset_nonComplementary_or_existsUnique_oppositeHyperplane`, and
  `link_titsBuilding_oppositeHyperplane`: maximality and pairwise incomparability of opposite
  hyperplanes together with the canonical lower-link order isomorphism `{W // W < H.1} ≃o P(H)`.
* Rank-two discrete topology and explicit homeomorphism/homotopy equivalence
  `titsBuildingStdTwoHomeomorphSphereWedge` / `titsBuildingStdTwoHomotopyEquivSphereWedge` of
  `(titsBuildingStd F 2).Realization` with the `OppositeChamber F 2`-indexed `0`-sphere wedge,
  inductive opposite-chamber product decomposition `oppositeChamberSuccEquiv` across all `n ≥ 2`,
  and Quillen's cofibrant contractible star subpolyhedron and link-cone decomposition of `|T(V)|`.
* Unconditional rational witnesses on `ℚ^2` and `ℚ^3` and the rank-two sharpness counterexample
  `not_nonempty_conicalContraction_properSubspacePoset_rat_two`.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

open AbstractSimplicialComplex Set Topology
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u v w

/-! ### 1. Quillen's star subposet `P'(L₀)` and opposite hyperplanes `H(L₀)` -/

/-- Quillen's non-complementary star subposet `P'(L₀)` of proper nonzero subspaces not
complementary to `L₀` (`\label{def:stb-noncomplementary-opposite}`). -/
def NonComplementarySubposet (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (L₀ : ProperSubspace F V) : Type v :=
  {W : ProperSubspace F V // ¬ IsCompl L₀.toSubmodule W.toSubmodule}

namespace NonComplementarySubposet

variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
  {L₀ : ProperSubspace F V}

instance instPartialOrder : PartialOrder (NonComplementarySubposet F V L₀) :=
  Subtype.partialOrder _

@[ext]
theorem ext {W₁ W₂ : NonComplementarySubposet F V L₀} (h : W₁.1 = W₂.1) : W₁ = W₂ :=
  Subtype.ext h

@[simp]
theorem le_iff {W₁ W₂ : NonComplementarySubposet F V L₀} : W₁ ≤ W₂ ↔ W₁.1 ≤ W₂.1 :=
  Iff.rfl

@[simp]
theorem lt_iff {W₁ W₂ : NonComplementarySubposet F V L₀} : W₁ < W₂ ↔ W₁.1 < W₂.1 :=
  Iff.rfl

end NonComplementarySubposet

/-- Opposite subspaces (hyperplanes when `L₀.subspaceRank = 1`) complementary to `L₀` in `V`
(`\label{def:stb-noncomplementary-opposite}`). -/
def OppositeHyperplane (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (L₀ : ProperSubspace F V) : Type v :=
  {H : ProperSubspace F V // IsCompl L₀.toSubmodule H.toSubmodule}

namespace OppositeHyperplane

variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
  {L₀ : ProperSubspace F V}

@[ext]
theorem ext {H₁ H₂ : OppositeHyperplane F V L₀} (h : H₁.1 = H₂.1) : H₁ = H₂ :=
  Subtype.ext h

theorem isCompl (H : OppositeHyperplane F V L₀) :
    IsCompl L₀.toSubmodule H.1.toSubmodule :=
  H.2

end OppositeHyperplane

section LineDecomposition

variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]

/-- Every `1`-dimensional subspace `L₀` is either contained in `M` or disjoint from `M`
(`\label{thm:stb-noncomplementary-conical}`). -/
theorem le_or_disjoint_of_subspaceRank_eq_one [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1) (M : Submodule F V) :
    L₀.toSubmodule ≤ M ∨ Disjoint L₀.toSubmodule M := by
  let N : Submodule F L₀.toSubmodule := Submodule.comap L₀.toSubmodule.subtype M
  have hfin : Module.finrank F L₀.toSubmodule = 1 := hL₀
  have hle : Module.finrank F N ≤ 1 := hfin ▸ Submodule.finrank_le N
  rcases Nat.eq_zero_or_pos (Module.finrank F N) with h0 | hpos
  · right
    rw [Submodule.disjoint_def]
    intro x hxL hxM
    have hxN : (⟨x, hxL⟩ : L₀.toSubmodule) ∈ N := hxM
    rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hxN
    exact congrArg Subtype.val hxN
  · left
    have hNtop : N = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    intro x hxL
    have hxN : (⟨x, hxL⟩ : L₀.toSubmodule) ∈ N := hNtop ▸ trivial
    exact hxN

/-- For a line `L₀`, `W` fails to be complementary to `L₀` iff `L₀ ≤ W` or `L₀ ⊔ W ≠ ⊤`
(`\label{def:stb-noncomplementary-opposite}`). -/
theorem not_isCompl_iff_le_or_sup_ne_top [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1) (W : ProperSubspace F V) :
    ¬ IsCompl L₀.toSubmodule W.toSubmodule ↔
      L₀ ≤ W ∨ L₀.toSubmodule ⊔ W.toSubmodule ≠ ⊤ := by
  refine ⟨fun hnc ↦ ?_, ?_⟩
  · rcases le_or_disjoint_of_subspaceRank_eq_one hL₀ W.toSubmodule with hle | hdis
    · exact Or.inl hle
    · exact Or.inr fun hsup ↦ hnc ⟨hdis, codisjoint_iff.mpr hsup⟩
  · rintro (hle | hsup) hcompl
    · exact L₀.ne_bot (disjoint_self.mp (hcompl.disjoint.mono_right hle))
    · exact hsup hcompl.codisjoint.eq_top

/-- **One-Step Closure Lemma** (Quillen 1973, §2): for `L₀.subspaceRank = 1` and `W` not
complementary to `L₀`, the sum `W ⊔ L₀` is automatically proper (`≠ ⊤`)
(`\label{thm:stb-noncomplementary-conical}`). -/
theorem sup_ne_top_of_not_isCompl [FiniteDimensional F V]
    {L₀ W : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (hnc : ¬ IsCompl L₀.toSubmodule W.toSubmodule) :
    W.toSubmodule ⊔ L₀.toSubmodule ≠ ⊤ := by
  rcases le_or_disjoint_of_subspaceRank_eq_one hL₀ W.toSubmodule with hle | hdis
  · rw [sup_eq_left.mpr hle]
    exact W.ne_top
  · intro hsup
    rw [sup_comm] at hsup
    exact hnc ⟨hdis, codisjoint_iff.mpr hsup⟩

/-- `L₀` as an element of `NonComplementarySubposet F V L₀`
(`\label{thm:stb-noncomplementary-conical}`). -/
def baseLineNonComplementary (L₀ : ProperSubspace F V) :
    NonComplementarySubposet F V L₀ :=
  ⟨L₀, fun hc ↦ L₀.ne_bot (disjoint_self.mp hc.disjoint)⟩

@[simp]
theorem baseLineNonComplementary_val (L₀ : ProperSubspace F V) :
    (baseLineNonComplementary L₀).1 = L₀ :=
  rfl

/-- Monotone closure operator `W ↦ W ⊔ L₀` on `NonComplementarySubposet F V L₀`
(`\label{thm:stb-noncomplementary-conical}`). -/
def supLineOrderHom [FiniteDimensional F V] (L₀ : ProperSubspace F V)
    (hL₀ : L₀.subspaceRank = 1) :
    NonComplementarySubposet F V L₀ →o NonComplementarySubposet F V L₀ where
  toFun W :=
    ⟨⟨W.1.toSubmodule ⊔ L₀.toSubmodule,
      ⟨fun hbot ↦ L₀.ne_bot (le_bot_iff.mp (le_sup_right.trans hbot.le)),
       sup_ne_top_of_not_isCompl hL₀ W.2⟩⟩,
     fun hc ↦ L₀.ne_bot (disjoint_self.mp (hc.disjoint.mono_right le_sup_right))⟩
  monotone' _ _ hle := sup_le_sup_right hle L₀.toSubmodule

@[simp]
theorem supLineOrderHom_toSubmodule [FiniteDimensional F V] (L₀ : ProperSubspace F V)
    (hL₀ : L₀.subspaceRank = 1) (W : NonComplementarySubposet F V L₀) :
    ((supLineOrderHom L₀ hL₀ W).1).toSubmodule = W.1.toSubmodule ⊔ L₀.toSubmodule :=
  rfl

theorem le_supLineOrderHom [FiniteDimensional F V] (L₀ : ProperSubspace F V)
    (hL₀ : L₀.subspaceRank = 1) (W : NonComplementarySubposet F V L₀) :
    W ≤ supLineOrderHom L₀ hL₀ W :=
  show W.1.toSubmodule ≤ W.1.toSubmodule ⊔ L₀.toSubmodule from le_sup_left

theorem baseLine_le_supLineOrderHom [FiniteDimensional F V] (L₀ : ProperSubspace F V)
    (hL₀ : L₀.subspaceRank = 1) (W : NonComplementarySubposet F V L₀) :
    baseLineNonComplementary L₀ ≤ supLineOrderHom L₀ hL₀ W :=
  show L₀.toSubmodule ≤ W.1.toSubmodule ⊔ L₀.toSubmodule from le_sup_right

/-- Quillen's canonical upper conical contraction on `NonComplementarySubposet F V L₀`
(`\label{thm:stb-noncomplementary-conical}`). -/
def nonComplementaryConicalContraction [FiniteDimensional F V] (L₀ : ProperSubspace F V)
    (hL₀ : L₀.subspaceRank = 1) :
    ConicalContraction (NonComplementarySubposet F V L₀) :=
  ConicalContraction.ofUpper (baseLineNonComplementary L₀) (supLineOrderHom L₀ hL₀)
    (le_supLineOrderHom L₀ hL₀) (baseLine_le_supLineOrderHom L₀ hL₀)

@[simp]
theorem nonComplementaryConicalContraction_apex [FiniteDimensional F V]
    (L₀ : ProperSubspace F V) (hL₀ : L₀.subspaceRank = 1) :
    (nonComplementaryConicalContraction L₀ hL₀).apex = baseLineNonComplementary L₀ :=
  rfl

theorem isConicalPoset_nonComplementarySubposet [FiniteDimensional F V]
    (L₀ : ProperSubspace F V) (hL₀ : L₀.subspaceRank = 1) :
    IsConicalPoset (NonComplementarySubposet F V L₀) :=
  ⟨nonComplementaryConicalContraction L₀ hL₀⟩

/-- **Contractibility of `Δ(P'(L₀))`** (Quillen 1973, §2): `(orderComplex P'(L₀)).Realization` is
contractible (`\label{thm:stb-noncomplementary-conical}`). -/
theorem contractibleSpace_nonComplementarySubposet [FiniteDimensional F V]
    (L₀ : ProperSubspace F V) (hL₀ : L₀.subspaceRank = 1) :
    ContractibleSpace (orderComplex (NonComplementarySubposet F V L₀)).Realization :=
  (nonComplementaryConicalContraction L₀ hL₀).contractibleSpace

/-- Every opposite hyperplane `H` to a line `L₀` satisfies `H.subspaceRank + 1 = finrank V`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem subspaceRank_oppositeHyperplane_add_one [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (H : OppositeHyperplane F V L₀) :
    H.1.subspaceRank + 1 = Module.finrank F V := by
  have hadd : L₀.subspaceRank + H.1.subspaceRank = Module.finrank F V :=
    Submodule.finrank_add_eq_of_isCompl H.2
  omega

/-- Every opposite hyperplane `H` is maximal in `ProperSubspace F V`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem not_lt_of_oppositeHyperplane [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (H : OppositeHyperplane F V L₀) (W : ProperSubspace F V) :
    ¬ (H.1 < W) := by
  intro hlt
  have hstrict := ProperSubspace.subspaceRank_strictMono hlt
  have hW := W.subspaceRank_lt_finrank
  have hH := subspaceRank_oppositeHyperplane_add_one hL₀ H
  omega

/-- Distinct opposite hyperplanes `H₁ ≠ H₂` are pairwise incomparable in `ProperSubspace F V`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem not_le_of_ne_oppositeHyperplane [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    {H₁ H₂ : OppositeHyperplane F V L₀} (hne : H₁ ≠ H₂) :
    ¬ (H₁.1 ≤ H₂.1) := by
  intro hle
  have hne1 : H₁.1 ≠ H₂.1 := fun h ↦ hne (OppositeHyperplane.ext h)
  exact not_lt_of_oppositeHyperplane hL₀ H₁ H₂.1 (lt_of_le_of_ne hle hne1)

/-- Every proper subspace strictly below an opposite hyperplane lies in `P'(L₀)`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem not_isCompl_of_lt_oppositeHyperplane [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (H : OppositeHyperplane F V L₀) {W : ProperSubspace F V} (hlt : W < H.1) :
    ¬ IsCompl L₀.toSubmodule W.toSubmodule :=
  fun hc ↦ not_lt_of_oppositeHyperplane hL₀ ⟨W, hc⟩ H.1 hlt

/-- Pullback of `W < U` along `U.subtype` (`\label{prop:stb-opposite-hyperplane-link}`). -/
def comapProperSubspace {U : ProperSubspace F V} (W : {W : ProperSubspace F V // W < U}) :
    ProperSubspace F U.toSubmodule :=
  ⟨Submodule.comap U.toSubmodule.subtype W.1.toSubmodule, by
    refine ⟨fun hbot ↦ W.1.ne_bot (eq_bot_iff.mpr fun x hxW ↦ ?_),
      fun htop ↦ W.2.ne (ProperSubspace.ext (le_antisymm W.2.le fun x hxU ↦ ?_))⟩
    · have hmem : (⟨x, W.2.le hxW⟩ : U.toSubmodule) ∈
          Submodule.comap U.toSubmodule.subtype W.1.toSubmodule := hxW
      rw [hbot, Submodule.mem_bot] at hmem
      exact Submodule.mem_bot F |>.mpr (congrArg Subtype.val hmem)
    · have hmem : (⟨x, hxU⟩ : U.toSubmodule) ∈
          Submodule.comap U.toSubmodule.subtype W.1.toSubmodule := htop ▸ trivial
      exact hmem⟩

/-- Pushforward of `M : ProperSubspace F U` into `{W : ProperSubspace F V // W < U}`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
def mapProperSubspace (U : ProperSubspace F V) (M : ProperSubspace F U.toSubmodule) :
    {W : ProperSubspace F V // W < U} :=
  ⟨⟨Submodule.map U.toSubmodule.subtype M.toSubmodule,
    ⟨fun hbot ↦ M.ne_bot (eq_bot_iff.mpr fun y hy ↦ by
      have h0 : (y : V) ∈ (⊥ : Submodule F V) := hbot ▸ Submodule.mem_map_of_mem hy
      exact Submodule.mem_bot F |>.mpr (Subtype.ext (Submodule.mem_bot F |>.mp h0))),
     fun htop ↦ U.ne_top (eq_top_iff.mpr fun x _ ↦ by
      have hx : x ∈ Submodule.map U.toSubmodule.subtype M.toSubmodule := htop.symm ▸ trivial
      rcases hx with ⟨y, _, rfl⟩
      exact y.2)⟩⟩,
   lt_of_le_of_ne
     (by
       rintro _ ⟨y, _, rfl⟩
       exact y.2)
     (fun heq ↦ M.ne_top (eq_top_iff.mpr fun y _ ↦ by
       have hsub : Submodule.map U.toSubmodule.subtype M.toSubmodule = U.toSubmodule :=
         congrArg ProperSubspace.toSubmodule heq
       have hyM : (y : V) ∈ Submodule.map U.toSubmodule.subtype M.toSubmodule :=
         hsub.symm.le y.2
       rcases hyM with ⟨z, hz, hzy⟩
       exact Subtype.ext hzy ▸ hz))⟩

/-- Canonical order isomorphism `{W : ProperSubspace F V // W < U} ≃o ProperSubspace F U`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
def lowerLinkSubspaceEquiv (U : ProperSubspace F V) :
    {W : ProperSubspace F V // W < U} ≃o ProperSubspace F U.toSubmodule where
  toFun := comapProperSubspace
  invFun := mapProperSubspace U
  left_inv W := by
    apply Subtype.ext
    apply ProperSubspace.ext
    change Submodule.map U.toSubmodule.subtype
      (Submodule.comap U.toSubmodule.subtype W.1.toSubmodule) = W.1.toSubmodule
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr W.2.le]
  right_inv M := by
    apply ProperSubspace.ext
    exact Submodule.comap_map_eq_of_injective U.toSubmodule.injective_subtype M.toSubmodule
  map_rel_iff' := by
    intro W₁ W₂
    exact ⟨fun hle x hx1 ↦ hle (show (⟨x, W₁.2.le hx1⟩ : U.toSubmodule) ∈ _ from hx1),
      fun hle ↦ Submodule.comap_mono hle⟩

/-- Canonical lower-link order isomorphism for an opposite hyperplane `H`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
def lowerLinkEquiv {L₀ : ProperSubspace F V} (H : OppositeHyperplane F V L₀) :
    {W : ProperSubspace F V // W < H.1} ≃o ProperSubspace F H.1.toSubmodule :=
  lowerLinkSubspaceEquiv H.1

@[simp]
theorem lowerLinkEquiv_apply_toSubmodule {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀) (W : {W : ProperSubspace F V // W < H.1}) :
    (lowerLinkEquiv H W).toSubmodule =
      Submodule.comap H.1.toSubmodule.subtype W.1.toSubmodule :=
  rfl

@[simp]
theorem lowerLinkEquiv_symm_toSubmodule {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀) (M : ProperSubspace F H.1.toSubmodule) :
    ((lowerLinkEquiv H).symm M).1.toSubmodule =
      Submodule.map H.1.toSubmodule.subtype M.toSubmodule :=
  rfl

/-- Every face `σ` of `titsBuilding F V` is either contained in `P'(L₀)` or contains a unique
opposite hyperplane `H` with all remaining vertices strictly below `H`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem face_subset_nonComplementary_or_existsUnique_oppositeHyperplane [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    {σ : Finset (ProperSubspace F V)} (hσ : σ ∈ titsBuilding F V) :
    ((σ : Set (ProperSubspace F V)) ⊆
      {W : ProperSubspace F V | ¬ IsCompl L₀.toSubmodule W.toSubmodule}) ∨
      ∃! H : OppositeHyperplane F V L₀, H.1 ∈ σ ∧ ∀ W ∈ σ, W ≠ H.1 → W < H.1 := by
  by_cases hsub : (σ : Set (ProperSubspace F V)) ⊆
      {W : ProperSubspace F V | ¬ IsCompl L₀.toSubmodule W.toSubmodule}
  · exact Or.inl hsub
  · right
    rw [Set.not_subset] at hsub
    rcases hsub with ⟨H₀, hH₀σ, hnc⟩
    rw [Set.mem_ofPred_eq, not_not] at hnc
    let H : OppositeHyperplane F V L₀ := ⟨H₀, hnc⟩
    have hchain := (mem_orderComplex_iff.mp hσ).2
    have hbelow : ∀ W ∈ σ, W ≠ H.1 → W < H.1 := fun W hWσ hne ↦
      (hchain.total hWσ hH₀σ).elim (fun hle ↦ lt_of_le_of_ne hle hne) fun hge ↦
        absurd (lt_of_le_of_ne hge hne.symm) (not_lt_of_oppositeHyperplane hL₀ H W)
    refine ⟨H, ⟨hH₀σ, hbelow⟩, fun H' ⟨hH'σ, _⟩ ↦ ?_⟩
    by_contra hne
    exact not_le_of_ne_oppositeHyperplane hL₀ hne
      (hbelow H'.1 hH'σ (fun heq ↦ hne (OppositeHyperplane.ext heq))).le

/-- The simplicial link of `{H.1}` in `titsBuilding F V` is the image of
`titsBuilding F H.1.toSubmodule` under `(lowerLinkEquiv H).symm`
(`\label{prop:stb-opposite-hyperplane-link}`). -/
theorem link_titsBuilding_oppositeHyperplane [FiniteDimensional F V]
    [DecidableEq (ProperSubspace F V)]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (H : OppositeHyperplane F V L₀) :
    (titsBuilding F V).toPreAbstractSimplicialComplex.link {H.1} =
      (titsBuilding F H.1.toSubmodule).toPreAbstractSimplicialComplex.map
        (fun M ↦ ((lowerLinkEquiv H).symm M).1) := by
  classical
  apply SetLike.ext
  intro ρ
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hne, hdis, hρH⟩
    rw [Finset.disjoint_singleton_right] at hdis
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, titsBuilding_def,
      mem_orderComplex_iff] at hρH
    have hltH : ∀ W ∈ ρ, W < H.1 := fun W hW ↦ by
      have hWH : W ≠ H.1 := fun heq ↦ hdis (heq ▸ hW)
      exact (hρH.2.total (Finset.mem_union_left _ hW)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))).elim
        (fun hle ↦ lt_of_le_of_ne hle hWH) fun hge ↦
        absurd (lt_of_le_of_ne hge hWH.symm) (not_lt_of_oppositeHyperplane hL₀ H W)
    let τ : Finset (ProperSubspace F H.1.toSubmodule) :=
      ρ.attach.image fun W ↦ lowerLinkEquiv H ⟨W.1, hltH W.1 W.2⟩
    refine ⟨τ, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, titsBuilding_def,
        mem_orderComplex_iff]
      refine ⟨hne.attach.image _, fun M₁ hM₁ M₂ hM₂ _ ↦ ?_⟩
      rcases Finset.mem_image.mp hM₁ with ⟨W₁, _, rfl⟩
      rcases Finset.mem_image.mp hM₂ with ⟨W₂, _, rfl⟩
      exact (hρH.2.total (Finset.mem_union_left _ W₁.2) (Finset.mem_union_left _ W₂.2)).elim
        (fun hle ↦ Or.inl ((lowerLinkEquiv H).monotone hle))
        (fun hge ↦ Or.inr ((lowerLinkEquiv H).monotone hge))
    · ext W
      simp only [τ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨?_, fun hW ↦ ?_⟩
      · rintro ⟨_, ⟨W', hW', rfl⟩, hEq⟩
        have hEq' : W' = W := by simpa using hEq
        exact hEq' ▸ hW'
      · refine ⟨lowerLinkEquiv H ⟨W, hltH W hW⟩, ⟨W, hW, rfl⟩, ?_⟩
        exact congrArg Subtype.val ((lowerLinkEquiv H).symm_apply_apply ⟨W, hltH W hW⟩)
  · rintro ⟨τ, hτ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, titsBuilding_def,
      mem_orderComplex_iff] at hτ
    refine ⟨hτ.1.image _, Finset.disjoint_singleton_right.mpr ?_, ?_⟩
    · rw [Finset.mem_image]
      rintro ⟨M, _, hM⟩
      exact (((lowerLinkEquiv H).symm M).2).ne hM
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, titsBuilding_def,
        mem_orderComplex_iff]
      refine ⟨Finset.Nonempty.mono Finset.subset_union_left (hτ.1.image _),
        fun W₁ hW₁ W₂ hW₂ _ ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] at hW₁ hW₂
      rcases hW₁ with hW₁ | rfl
      · rcases Finset.mem_image.mp hW₁ with ⟨M₁, hM₁, rfl⟩
        rcases hW₂ with hW₂ | rfl
        · rcases Finset.mem_image.mp hW₂ with ⟨M₂, hM₂, rfl⟩
          exact (hτ.2.total hM₁ hM₂).elim
            (fun hle ↦ Or.inl ((lowerLinkEquiv H).symm.monotone hle))
            (fun hge ↦ Or.inr ((lowerLinkEquiv H).symm.monotone hge))
        · exact Or.inl (((lowerLinkEquiv H).symm M₁).2).le
      · rcases hW₂ with hW₂ | rfl
        · rcases Finset.mem_image.mp hW₂ with ⟨M₂, _, rfl⟩
          exact Or.inr (((lowerLinkEquiv H).symm M₂).2).le
        · exact Or.inl le_rfl

end LineDecomposition

/-! ### 2. Rank-two discrete `0`-sphere wedge and basepoint identification -/

section RankTwo

theorem subspaceRank_eq_one_of_finrank_eq_two {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) (W : ProperSubspace F V) :
    W.subspaceRank = 1 := by
  have h1 := W.one_le_subspaceRank
  have h2 := W.subspaceRank_lt_finrank
  omega

theorem eq_of_le_of_finrank_eq_two {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) {W₁ W₂ : ProperSubspace F V} (hle : W₁ ≤ W₂) :
    W₁ = W₂ := by
  by_contra hne
  have hlt := ProperSubspace.subspaceRank_strictMono (lt_of_le_of_ne hle hne)
  rw [subspaceRank_eq_one_of_finrank_eq_two hV W₁,
    subspaceRank_eq_one_of_finrank_eq_two hV W₂] at hlt
  omega

theorem eq_baseLine_of_finrank_eq_two {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) (L₀ : ProperSubspace F V)
    (W : NonComplementarySubposet F V L₀) :
    W = baseLineNonComplementary L₀ := by
  by_cases hWL : W.1 = L₀
  · exact NonComplementarySubposet.ext hWL
  · exfalso
    have hL₀ : L₀.subspaceRank = 1 := subspaceRank_eq_one_of_finrank_eq_two hV L₀
    rcases le_or_disjoint_of_subspaceRank_eq_one hL₀ W.1.toSubmodule with hle | hdis
    · exact hWL (eq_of_le_of_finrank_eq_two hV hle).symm
    · have hlt : L₀.toSubmodule < L₀.toSubmodule ⊔ W.1.toSubmodule :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hWL (eq_of_le_of_finrank_eq_two hV (le_sup_right.trans heq.symm.le))
      have hsup : L₀.toSubmodule ⊔ W.1.toSubmodule = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hgt := Submodule.finrank_lt_finrank_of_lt hlt
        have hle2 := Submodule.finrank_le (L₀.toSubmodule ⊔ W.1.toSubmodule)
        have hL0dim : Module.finrank F L₀.toSubmodule = 1 := hL₀
        omega
      exact W.2 ⟨hdis, codisjoint_iff.mpr hsup⟩

/-- When `finrank F V = 2`, `titsBuilding F V` is the discrete `0`-complex `⊥`
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
theorem titsBuilding_eq_bot_of_finrank_eq_two {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) :
    titsBuilding F V = ⊥ :=
  orderComplex_eq_bot_of_discrete fun _ _ hle ↦ eq_of_le_of_finrank_eq_two hV hle

theorem titsBuildingStd_two_eq_bot (F : Type u) [DivisionRing F] :
    titsBuildingStd F 2 = ⊥ :=
  titsBuilding_eq_bot_of_finrank_eq_two (by simp)

/-- When `finrank F V = 2`, `(titsBuilding F V).Realization` carries the discrete topology
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
theorem discreteTopology_realization_titsBuilding_of_finrank_eq_two {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 2) :
    DiscreteTopology (titsBuilding F V).Realization :=
  discreteTopology_realization_orderComplex_of_discrete
    fun _ _ hle ↦ eq_of_le_of_finrank_eq_two hV hle

theorem discreteTopology_realization_titsBuildingStd_two (F : Type u) [DivisionRing F] :
    DiscreteTopology (titsBuildingStd F 2).Realization :=
  discreteTopology_realization_titsBuilding_of_finrank_eq_two (by simp)

theorem standardSubspace_one_eq_span_single (F : Type u) [DivisionRing F] (n : ℕ) (hn : 1 ≤ n) :
    standardSubspace F n 1 = Submodule.span F {Pi.single (⟨0, hn⟩ : Fin n) (1 : F)} := by
  let i₀ : Fin n := ⟨0, hn⟩
  change Submodule.span F {v : Fin n → F | ∃ i : Fin n, i.val < 1 ∧ v = Pi.single i (1 : F)} =
    Submodule.span F {Pi.single i₀ (1 : F)}
  congr 1
  ext v
  refine ⟨fun ⟨i, hi, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hi0 : i = i₀ := Fin.ext (by
      change i.val = 0
      omega)
    rw [hv, hi0]
    rfl
  · rw [Set.mem_singleton_iff] at hv
    exact ⟨i₀, Nat.zero_lt_one, hv⟩

theorem stdBasisZero_ne_zero (F : Type u) [DivisionRing F] (n : ℕ) (hn : 1 ≤ n) :
    Pi.single (M := fun _ : Fin n ↦ F) ⟨0, hn⟩ (1 : F) ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- Standard first coordinate line `U_1 = F · e_0` in `Fin n → F` for `2 ≤ n`
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
def stdLine (F : Type u) [DivisionRing F] (n : ℕ) (hn : 2 ≤ n) : ProperSubspacePoset F n :=
  ⟨standardSubspace F n 1, by
    have hn1 : 1 ≤ n := by omega
    rw [standardSubspace_one_eq_span_single F n hn1]
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · have hmem : Pi.single (M := fun _ : Fin n ↦ F) ⟨0, hn1⟩ 1 ∈
          (⊥ : Submodule F (Fin n → F)) :=
        hbot ▸ Submodule.mem_span_singleton_self _
      exact stdBasisZero_ne_zero F n hn1 ((Submodule.mem_bot F).mp hmem)
    · have hmem : Pi.single (M := fun _ : Fin n ↦ F) ⟨1, hn⟩ 1 ∈
          (⊤ : Submodule F (Fin n → F)) := trivial
      rw [← htop, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, hn1⟩ := by
        intro h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega
      have h1 : c * (Pi.single (M := fun _ : Fin n ↦ F) ⟨0, hn1⟩ 1) ⟨1, hn⟩ =
          (Pi.single (M := fun _ : Fin n ↦ F) ⟨1, hn⟩ 1) ⟨1, hn⟩ := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨1, hn⟩
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, mul_zero] at h1
      exact zero_ne_one h1⟩

@[simp]
theorem stdLine_toSubmodule (F : Type u) [DivisionRing F] (n : ℕ) (hn : 2 ≤ n) :
    (stdLine F n hn).toSubmodule = standardSubspace F n 1 :=
  rfl

theorem subspaceRank_stdLine (F : Type u) [DivisionRing F] (n : ℕ) (hn : 2 ≤ n) :
    (stdLine F n hn).subspaceRank = 1 := by
  have hn1 : 1 ≤ n := by omega
  change Module.finrank F (standardSubspace F n 1) = 1
  rw [standardSubspace_one_eq_span_single F n hn1]
  exact finrank_span_singleton (stdBasisZero_ne_zero F n hn1)

/-- Canonical bijection between opposite lines to `stdLine F 2` and `OppositeChamber F 2`
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
def oppositeHyperplaneEquivOppositeChamber2 (F : Type u) [DivisionRing F] :
    OppositeHyperplane F (Fin 2 → F) (stdLine F 2 le_rfl) ≃ OppositeChamber F 2 where
  toFun H :=
    ⟨{ flag := fun _ ↦ H.1
       strictMono_flag := fun _ _ hij ↦ absurd hij (by omega)
       finrank_flag := fun j ↦ by
         have hj : j.val = 0 := by omega
         rw [hj]
         exact subspaceRank_eq_one_of_finrank_eq_two (by simp) H.1 },
     fun j ↦ by
       obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
       exact H.2.disjoint⟩
  invFun C :=
    ⟨C.1.flag ⟨0, Nat.zero_lt_one⟩, by
      let W₀ := C.1.flag ⟨0, Nat.zero_lt_one⟩
      have hdis : Disjoint (standardSubspace F 2 1) W₀.toSubmodule := C.2 ⟨0, Nat.zero_lt_one⟩
      refine ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (standardSubspace F 2 1) W₀.toSubmodule
      rw [hdis.eq_bot, finrank_bot] at hadd
      have h1 : Module.finrank F (standardSubspace F 2 1) = 1 := subspaceRank_stdLine F 2 le_rfl
      have h2 : Module.finrank F W₀.toSubmodule = 1 := C.1.finrank_flag ⟨0, Nat.zero_lt_one⟩
      have hV : Module.finrank F (Fin 2 → F) = 2 := by simp
      change Module.finrank F ↥(standardSubspace F 2 1 ⊔ W₀.toSubmodule) =
        Module.finrank F (Fin 2 → F)
      omega⟩
  left_inv _ := OppositeHyperplane.ext rfl
  right_inv C := by
    apply Subtype.ext
    apply CompleteFlag.ext
    funext j
    obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rfl

/-- Auxiliary classifier sending `stdLine F 2` to `none` and complementary lines to `some`. -/
noncomputable def properSubspaceToOption2 (F : Type u) [DivisionRing F]
    (W : ProperSubspacePoset F 2) : Option (OppositeChamber F 2) :=
  @dite _ (IsCompl (stdLine F 2 le_rfl).toSubmodule W.toSubmodule) (Classical.propDecidable _)
    (fun h ↦ some (oppositeHyperplaneEquivOppositeChamber2 F ⟨W, h⟩))
    (fun _ ↦ none)

/-- Canonical bijection `ProperSubspacePoset F 2 ≃ Option (OppositeChamber F 2)` sending
`stdLine F 2` to `none` (`\label{thm:stb-rank-two-discrete-wedge}`). -/
noncomputable def properSubspacePosetTwoEquivOption (F : Type u) [DivisionRing F] :
    ProperSubspacePoset F 2 ≃ Option (OppositeChamber F 2) where
  toFun := properSubspaceToOption2 F
  invFun o :=
    match o with
    | none => stdLine F 2 le_rfl
    | some C => ((oppositeHyperplaneEquivOppositeChamber2 F).symm C).1
  left_inv W := by
    dsimp only [properSubspaceToOption2]
    split_ifs with h
    · exact congrArg Subtype.val ((oppositeHyperplaneEquivOppositeChamber2 F).symm_apply_apply _)
    · symm
      exact congrArg Subtype.val
        (eq_baseLine_of_finrank_eq_two (by simp) (stdLine F 2 le_rfl) ⟨W, h⟩)
  right_inv o := by
    cases o with
    | none =>
      dsimp only [properSubspaceToOption2]
      split_ifs with h
      · exact absurd h (baseLineNonComplementary (stdLine F 2 le_rfl)).2
      · rfl
    | some C =>
      dsimp only [properSubspaceToOption2]
      split_ifs with h
      · exact congrArg some ((oppositeHyperplaneEquivOppositeChamber2 F).apply_symm_apply C)
      · exact absurd ((oppositeHyperplaneEquivOppositeChamber2 F).symm C).2 h

/-- **Rank-Two Building Homeomorphism**: `(titsBuildingStd F 2).Realization` is canonically
homeomorphic to the `0`-sphere wedge indexed by `OppositeChamber F 2` over any division ring `F`
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
noncomputable def titsBuildingStdTwoHomeomorphSphereWedge (F : Type u) [DivisionRing F] :
    (titsBuildingStd F 2).Realization ≃ₜ
      TauCeti.WedgeSum (fun _ : OppositeChamber F 2 ↦ quillenSphereBasepoint.{u} 0) :=
  orderComplexHomeomorphSphereZeroWedge
    (fun _ _ hle ↦ eq_of_le_of_finrank_eq_two (by simp) hle)
    (properSubspacePosetTwoEquivOption F)

/-- **Rank-Two Solomon–Tits Homotopy Equivalence**: `(titsBuildingStd F 2).Realization` is homotopy
equivalent to the `0`-sphere wedge indexed by `OppositeChamber F 2`
(`\label{thm:stb-rank-two-discrete-wedge}`). -/
noncomputable def titsBuildingStdTwoHomotopyEquivSphereWedge (F : Type u) [DivisionRing F] :
    (titsBuildingStd F 2).Realization ≃ₕ
      TauCeti.WedgeSum (fun _ : OppositeChamber F 2 ↦ quillenSphereBasepoint.{u} 0) :=
  (titsBuildingStdTwoHomeomorphSphereWedge F).toHomotopyEquiv

end RankTwo

/-! ### 3. Inductive opposite-chamber decomposition and Quillen's cone-star structure -/

section InductiveSuspension

/-- Every `F`-linear equivalence `e : V₁ ≃ₗ[F] V₂` induces an order isomorphism
`ProperSubspace F V₁ ≃o ProperSubspace F V₂` (`\label{thm:stb-inductive-suspension}`). -/
def ProperSubspace.orderIsoOfLinearEquiv {F : Type u} [DivisionRing F]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] (e : V₁ ≃ₗ[F] V₂) :
    ProperSubspace F V₁ ≃o ProperSubspace F V₂ where
  toFun W := ⟨Submodule.map (e : V₁ →ₗ[F] V₂) W.1,
    ⟨fun hbot ↦ W.ne_bot (eq_bot_iff.mpr fun x hx ↦ by
      have h0 : e x ∈ (⊥ : Submodule F V₂) := hbot ▸ Submodule.mem_map_of_mem hx
      exact Submodule.mem_bot F |>.mpr (e.injective (by simpa using h0))),
     fun htop ↦ W.ne_top (eq_top_iff.mpr fun x _ ↦ by
      have hy : e x ∈ Submodule.map (e : V₁ →ₗ[F] V₂) W.1 := htop ▸ trivial
      rcases hy with ⟨z, hz, hzx⟩
      exact e.injective hzx ▸ hz)⟩⟩
  invFun W := ⟨Submodule.map (e.symm : V₂ →ₗ[F] V₁) W.1,
    ⟨fun hbot ↦ W.ne_bot (eq_bot_iff.mpr fun x hx ↦ by
      have h0 : e.symm x ∈ (⊥ : Submodule F V₁) := hbot ▸ Submodule.mem_map_of_mem hx
      exact Submodule.mem_bot F |>.mpr (e.symm.injective (by simpa using h0))),
     fun htop ↦ W.ne_top (eq_top_iff.mpr fun x _ ↦ by
      have hy : e.symm x ∈ Submodule.map (e.symm : V₂ →ₗ[F] V₁) W.1 := htop ▸ trivial
      rcases hy with ⟨z, hz, hzx⟩
      exact e.symm.injective hzx ▸ hz)⟩⟩
  left_inv W := ProperSubspace.ext (by
    ext x
    simp only [Submodule.mem_map]
    refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    have hzx : z = x := by simpa using h
    exact hzx ▸ hz)
  right_inv W := ProperSubspace.ext (by
    ext y
    simp only [Submodule.mem_map]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    have hzy : z = y := by simpa using h
    exact hzy ▸ hz)
  map_rel_iff' := ⟨fun hle x hx ↦ by
      rcases hle (Submodule.mem_map_of_mem hx) with ⟨z, hz, hzx⟩
      exact e.injective hzx ▸ hz,
    fun hle ↦ Submodule.map_mono hle⟩

@[simp]
theorem ProperSubspace.orderIsoOfLinearEquiv_toSubmodule {F : Type u} [DivisionRing F]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    (e : V₁ ≃ₗ[F] V₂) (W : ProperSubspace F V₁) :
    (ProperSubspace.orderIsoOfLinearEquiv e W).toSubmodule =
      Submodule.map (e : V₁ →ₗ[F] V₂) W.toSubmodule :=
  rfl

@[simp]
theorem ProperSubspace.orderIsoOfLinearEquiv_symm_toSubmodule {F : Type u} [DivisionRing F]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    (e : V₁ ≃ₗ[F] V₂) (W : ProperSubspace F V₂) :
    ((ProperSubspace.orderIsoOfLinearEquiv e).symm W).toSubmodule =
      Submodule.map (e.symm : V₂ →ₗ[F] V₁) W.toSubmodule :=
  rfl

/-- Linear equivalence of ambient spaces induces a homeomorphism of spherical Tits building
realizations (`\label{thm:stb-inductive-suspension}`). -/
noncomputable def titsBuildingHomeomorphOfLinearEquiv {F : Type u} [DivisionRing F]
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] (e : V₁ ≃ₗ[F] V₂) :
    (titsBuilding F V₁).Realization ≃ₜ (titsBuilding F V₂).Realization := by
  classical
  exact orderComplexHomeomorphOfOrderIso (ProperSubspace.orderIsoOfLinearEquiv e)

/-- Coordinate-tail `F`-linear isomorphism `H ≃ₗ[F] (Fin m → F)` for any opposite hyperplane `H`
to `stdLine F (m + 1)` (`\label{thm:stb-inductive-suspension}`). -/
noncomputable def hyperplaneTailLinearEquiv {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega))) :
    H.1.toSubmodule ≃ₗ[F] (Fin m → F) :=
  LinearMap.linearEquivOfInjective
    ((LinearMap.funLeft F F Fin.succ).domRestrict H.1.toSubmodule)
    (by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro h hh
      have hmemL : (h : Fin (m + 1) → F) ∈ standardSubspace F (m + 1) 1 := by
        rw [standardSubspace_one_eq_span_single F (m + 1) (by omega),
          Submodule.mem_span_singleton]
        refine ⟨h.1 0, ?_⟩
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          have hj0 : h.1 j.succ = 0 := congrFun hh j
          simpa using hj0.symm
      have h0 : (h : Fin (m + 1) → F) = 0 :=
        Submodule.disjoint_def.mp H.2.disjoint h.1 hmemL h.2
      exact Submodule.mem_bot F |>.mpr (Subtype.ext h0))
    (by
      have hH := subspaceRank_oppositeHyperplane_add_one
        (subspaceRank_stdLine F (m + 1) (by omega)) H
      have h1 : Module.finrank F (Fin (m + 1) → F) = m + 1 := by simp
      have h2 : Module.finrank F (Fin m → F) = m := by simp
      rw [ProperSubspace.subspaceRank_def, h1] at hH
      rw [h2]
      change Module.finrank F H.1.1 = m
      omega)

@[simp]
theorem hyperplaneTailLinearEquiv_apply {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (y : H.1.toSubmodule) (l : Fin m) :
    hyperplaneTailLinearEquiv hm H y l = y.1 l.succ := by
  simp [hyperplaneTailLinearEquiv]

/-- Induced order isomorphism `{W : ProperSubspacePoset F (m + 1) // W < H.1} ≃o
ProperSubspacePoset F m` via `hyperplaneTailLinearEquiv`
(`\label{thm:stb-inductive-suspension}`). -/
noncomputable def hyperplaneLowerPosetOrderIso {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega))) :
    {W : ProperSubspacePoset F (m + 1) // W < H.1} ≃o ProperSubspacePoset F m :=
  (lowerLinkEquiv H).trans (ProperSubspace.orderIsoOfLinearEquiv (hyperplaneTailLinearEquiv hm H))

@[simp]
theorem hyperplaneLowerPosetOrderIso_apply_toSubmodule {F : Type u} [DivisionRing F] {m : ℕ}
    (hm : 2 ≤ m) (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (W : {W : ProperSubspacePoset F (m + 1) // W < H.1}) :
    (hyperplaneLowerPosetOrderIso hm H W).toSubmodule =
      Submodule.map (hyperplaneTailLinearEquiv hm H : H.1.toSubmodule →ₗ[F] (Fin m → F))
        (Submodule.comap H.1.toSubmodule.subtype W.1.toSubmodule) :=
  rfl

@[simp]
theorem hyperplaneLowerPosetOrderIso_symm_toSubmodule {F : Type u} [DivisionRing F] {m : ℕ}
    (hm : 2 ≤ m) (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (M : ProperSubspacePoset F m) :
    ((hyperplaneLowerPosetOrderIso hm H).symm M).1.toSubmodule =
      Submodule.map H.1.toSubmodule.subtype
        (Submodule.map ((hyperplaneTailLinearEquiv hm H).symm : (Fin m → F) →ₗ[F] H.1.toSubmodule)
          M.toSubmodule) :=
  rfl

theorem hyperplaneLowerPosetOrderIso_congr {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    {H₁ H₂ : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega))}
    (hH : H₁ = H₂) {W : ProperSubspacePoset F (m + 1)} (hlt₁ : W < H₁.1) (hlt₂ : W < H₂.1) :
    hyperplaneLowerPosetOrderIso hm H₁ ⟨W, hlt₁⟩ =
      hyperplaneLowerPosetOrderIso hm H₂ ⟨W, hlt₂⟩ := by
  subst hH
  rfl

theorem tail_mem_standardSubspace {F : Type u} [DivisionRing F] {m k : ℕ}
    {v : Fin (m + 1) → F} (hv : v ∈ standardSubspace F (m + 1) (k + 1)) :
    (fun i : Fin m ↦ v i.succ) ∈ standardSubspace F m k := by
  let f : (Fin (m + 1) → F) →ₗ[F] (Fin m → F) := LinearMap.funLeft F F Fin.succ
  change f v ∈ standardSubspace F m k
  have hmap : Submodule.map f (standardSubspace F (m + 1) (k + 1)) ≤ standardSubspace F m k := by
    change Submodule.map f
      (Submodule.span F {v | ∃ i : Fin (m + 1), i.val < k + 1 ∧ v = Pi.single i 1}) ≤ _
    rw [Submodule.map_span_le]
    rintro _ ⟨i, hik, rfl⟩
    cases i using Fin.cases with
    | zero =>
      have hf0 : f (Pi.single 0 (1 : F)) = 0 := by
        ext j
        simp [f]
      rw [hf0]
      exact Submodule.zero_mem _
    | succ j =>
      have hjk : j.val < k := by
        rw [Fin.val_succ] at hik
        omega
      refine Submodule.subset_span ⟨j, hjk, ?_⟩
      ext l
      by_cases hlj : l = j
      · subst hlj
        simp [f]
      · have hne : l.succ ≠ j.succ := Fin.succ_injective _ |>.ne hlj
        simp [f, Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hne]
  exact hmap (Submodule.mem_map_of_mem hv)

theorem cons_zero_mem_standardSubspace {F : Type u} [DivisionRing F] {m k : ℕ}
    {w : Fin m → F} (hw : w ∈ standardSubspace F m k) :
    @Fin.cons m (fun _ ↦ F) 0 w ∈ standardSubspace F (m + 1) (k + 1) := by
  let g : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
    { toFun := @Fin.cons m (fun _ ↦ F) 0
      map_add' := fun x y ↦ funext fun i ↦ Fin.cases (by simp) (fun l ↦ by simp) i
      map_smul' := fun c x ↦ funext fun i ↦ Fin.cases (by simp) (fun l ↦ by simp) i }
  change g w ∈ standardSubspace F (m + 1) (k + 1)
  have hmap : Submodule.map g (standardSubspace F m k) ≤ standardSubspace F (m + 1) (k + 1) := by
    change Submodule.map g
      (Submodule.span F {v | ∃ i : Fin m, i.val < k ∧ v = Pi.single i 1}) ≤ _
    rw [Submodule.map_span_le]
    rintro _ ⟨j, hjk, rfl⟩
    have hjk1 : j.succ.val < k + 1 := by
      rw [Fin.val_succ]
      omega
    refine Submodule.subset_span ⟨j.succ, hjk1, ?_⟩
    ext i
    cases i using Fin.cases with
    | zero => simp [g]
    | succ l =>
      by_cases hlj : l = j
      · subst hlj
        simp [g]
      · have hne : l.succ ≠ j.succ := Fin.succ_injective _ |>.ne hlj
        simp [g, Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hne]
  exact hmap (Submodule.mem_map_of_mem hw)

theorem isCompl_topFlag_of_opposite {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (C : OppositeChamber F (m + 1)) :
    IsCompl (stdLine F (m + 1) (by omega)).toSubmodule
      (C.1.flag ⟨m - 1, by omega⟩).toSubmodule := by
  let topIdx : Fin m := ⟨m - 1, by omega⟩
  have hdis0 := C.2 topIdx
  have hidx : m + 1 - 1 - topIdx.val = 1 := by
    change m + 1 - 1 - (m - 1) = 1
    omega
  rw [hidx] at hdis0
  refine ⟨hdis0, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (standardSubspace F (m + 1) 1) (C.1.flag topIdx).toSubmodule
  rw [hdis0.eq_bot, finrank_bot] at hadd
  have h1 : Module.finrank F (standardSubspace F (m + 1) 1) = 1 :=
    subspaceRank_stdLine F (m + 1) (by omega)
  have h2 := C.1.finrank_flag topIdx
  have hV : Module.finrank F (Fin (m + 1) → F) = m + 1 := by simp
  change Module.finrank F ↥(standardSubspace F (m + 1) 1 ⊔ (C.1.flag topIdx).toSubmodule) =
    Module.finrank F (Fin (m + 1) → F)
  omega

/-- Lifted `j`-th flag subspace in `Fin (m + 1) → F` from `(H, C')`
(`\label{thm:stb-inductive-suspension}`). -/
noncomputable def oppositeChamberLiftSubspace {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (C' : OppositeChamber F m) (j : Fin (m + 1 - 1)) : ProperSubspacePoset F (m + 1) :=
  if hj : j.val < m - 1 then
    ((hyperplaneLowerPosetOrderIso hm H).symm (C'.1.flag ⟨j.val, hj⟩)).1
  else
    H.1

theorem oppositeChamberLiftSubspace_of_lt {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (C' : OppositeChamber F m) {j : Fin (m + 1 - 1)} (hj : j.val < m - 1) :
    oppositeChamberLiftSubspace hm H C' j =
      ((hyperplaneLowerPosetOrderIso hm H).symm (C'.1.flag ⟨j.val, hj⟩)).1 := by
  simp [oppositeChamberLiftSubspace, hj]

theorem oppositeChamberLiftSubspace_of_not_lt {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)))
    (C' : OppositeChamber F m) {j : Fin (m + 1 - 1)} (hj : ¬ j.val < m - 1) :
    oppositeChamberLiftSubspace hm H C' j = H.1 := by
  simp [oppositeChamberLiftSubspace, hj]

/-- Lift `(H, C')` to an `OppositeChamber F (m + 1)` (`\label{thm:stb-inductive-suspension}`). -/
noncomputable def oppositeChamberLift {F : Type u} [DivisionRing F] {m : ℕ} (hm : 2 ≤ m)
    (p : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) ×
      OppositeChamber F m) : OppositeChamber F (m + 1) :=
  ⟨{ flag := oppositeChamberLiftSubspace hm p.1 p.2
     strictMono_flag := fun i j hij ↦ by
       by_cases hi : i.val < m - 1
       · by_cases hj : j.val < m - 1
         · rw [oppositeChamberLiftSubspace_of_lt hm p.1 p.2 hi,
             oppositeChamberLiftSubspace_of_lt hm p.1 p.2 hj]
           exact (hyperplaneLowerPosetOrderIso hm p.1).symm.strictMono (p.2.1.strictMono_flag hij)
         · rw [oppositeChamberLiftSubspace_of_lt hm p.1 p.2 hi,
             oppositeChamberLiftSubspace_of_not_lt hm p.1 p.2 hj]
           exact ((hyperplaneLowerPosetOrderIso hm p.1).symm (p.2.1.flag ⟨i.val, hi⟩)).2
       · exfalso
         have hlt : i.val < j.val := hij
         have hj_lt : j.val < m + 1 - 1 := j.2
         omega
     finrank_flag := fun j ↦ by
       by_cases hj : j.val < m - 1
       · refine (congrArg (fun W ↦ Module.finrank F W.toSubmodule)
           (oppositeChamberLiftSubspace_of_lt hm p.1 p.2 hj)).trans ?_
         rw [hyperplaneLowerPosetOrderIso_symm_toSubmodule, Submodule.finrank_map_subtype_eq,
           LinearEquiv.finrank_map_eq]
         exact p.2.1.finrank_flag ⟨j.val, hj⟩
       · refine (congrArg (fun W ↦ Module.finrank F W.toSubmodule)
           (oppositeChamberLiftSubspace_of_not_lt hm p.1 p.2 hj)).trans ?_
         have hj_lt : j.val < m + 1 - 1 := j.2
         have hH := subspaceRank_oppositeHyperplane_add_one
           (subspaceRank_stdLine F (m + 1) (by omega)) p.1
         have hV : Module.finrank F (Fin (m + 1) → F) = m + 1 := by simp
         rw [ProperSubspace.subspaceRank_def, hV] at hH
         change Module.finrank F p.1.1.1 = j.val + 1
         omega },
   fun j ↦ by
     dsimp only
     by_cases hj : j.val < m - 1
     · rw [oppositeChamberLiftSubspace_of_lt hm p.1 p.2 hj,
         hyperplaneLowerPosetOrderIso_symm_toSubmodule, Submodule.disjoint_def]
       intro v hvU hvF
       rcases hvF with ⟨y, hyM, rfl⟩
       rcases hyM with ⟨w, hwC, rfl⟩
       have htailU : w ∈ standardSubspace F m (m - 1 - j.val) := by
         have hk : m + 1 - 1 - j.val = (m - 1 - j.val) + 1 := by omega
         rw [hk] at hvU
         rw [← (hyperplaneTailLinearEquiv hm p.1).apply_symm_apply w]
         exact tail_mem_standardSubspace hvU
       have hw0 : w = 0 := Submodule.disjoint_def.mp (p.2.2 ⟨j.val, hj⟩) w htailU hwC
       rw [hw0, map_zero, map_zero]
     · rw [oppositeChamberLiftSubspace_of_not_lt hm p.1 p.2 hj]
       have hj_lt : j.val < m + 1 - 1 := j.2
       have hjeq : m + 1 - 1 - j.val = 1 := by omega
       rw [hjeq]
       exact p.1.2.disjoint⟩

/-- **Inductive Opposite-Chamber Product Decomposition**: for `m ≥ 2`, chambers opposite to the
standard flag in `F^(m + 1)` decompose bijectively as pairs `(H, C')` of a hyperplane opposite to
`U_1 = F · e_0` and an opposite chamber in `F^m` (`\label{thm:stb-inductive-suspension}`). -/
noncomputable def oppositeChamberSuccEquiv (F : Type u) [DivisionRing F] {m : ℕ} (hm : 2 ≤ m) :
    OppositeChamber F (m + 1) ≃
      OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) ×
        OppositeChamber F m where
  toFun C :=
    let topIdx : Fin (m + 1 - 1) := ⟨m - 1, by omega⟩
    let H : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) :=
      ⟨C.1.flag topIdx, isCompl_topFlag_of_opposite hm C⟩
    let subFlag : Fin (m - 1) → ProperSubspacePoset F m := fun j ↦
      hyperplaneLowerPosetOrderIso hm H ⟨C.1.flag ⟨j.val, by omega⟩,
        C.1.strictMono_flag (show (⟨j.val, by omega⟩ : Fin (m + 1 - 1)) < topIdx by
          change j.val < m - 1
          exact j.2)⟩
    (H, ⟨{ flag := subFlag
           strictMono_flag := fun i j hij ↦
             (hyperplaneLowerPosetOrderIso hm H).strictMono
               (C.1.strictMono_flag (show (⟨i.val, _⟩ : Fin (m + 1 - 1)) < ⟨j.val, _⟩ from hij))
           finrank_flag := fun j ↦ by
             dsimp only [subFlag]
             have hlt : (⟨j.val, by omega⟩ : Fin (m + 1 - 1)) < topIdx := j.2
             have hle : (C.1.flag ⟨j.val, by omega⟩).toSubmodule ≤ H.1.toSubmodule :=
               (C.1.strictMono_flag hlt).le
             rw [hyperplaneLowerPosetOrderIso_apply_toSubmodule, LinearEquiv.finrank_map_eq,
               (Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
               C.1.finrank_flag ⟨j.val, by omega⟩] },
         fun j ↦ by
           dsimp only [subFlag]
           rw [hyperplaneLowerPosetOrderIso_apply_toSubmodule, Submodule.disjoint_def]
           intro w hwU hwF
           rcases hwF with ⟨y, hyW, rfl⟩
           have hy_mem : (y : Fin (m + 1) → F) ∈ (C.1.flag ⟨j.val, by omega⟩).toSubmodule := hyW
           have hdecomp : (y : Fin (m + 1) → F) =
               y.1 0 • Pi.single 0 1 +
                 @Fin.cons m (fun _ ↦ F) 0 (hyperplaneTailLinearEquiv hm H y) := by
             ext i
             cases i using Fin.cases with
             | zero => simp
             | succ l => simp
           have h0lt : (0 : Fin (m + 1)).val < m - j.val := by
             rw [Fin.val_zero]
             omega
           have he0 : y.1 0 • Pi.single (0 : Fin (m + 1)) (1 : F) ∈
               standardSubspace F (m + 1) (m - j.val) :=
             Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, h0lt, rfl⟩)
           have hcons : @Fin.cons m (fun _ ↦ F) 0 (hyperplaneTailLinearEquiv hm H y) ∈
               standardSubspace F (m + 1) (m - j.val) := by
             have hk : m - j.val = (m - 1 - j.val) + 1 := by omega
             rw [hk]
             exact cons_zero_mem_standardSubspace hwU
           have hyU : (y : Fin (m + 1) → F) ∈ standardSubspace F (m + 1) (m - j.val) :=
             hdecomp ▸ Submodule.add_mem _ he0 hcons
           have hdisj := C.2 ⟨j.val, by omega⟩
           rw [show m + 1 - 1 - j.val = m - j.val by omega, Submodule.disjoint_def] at hdisj
           have hy_zero : y = 0 := Subtype.ext (hdisj y.1 hyU hy_mem)
           rw [hy_zero, map_zero]⟩)
  invFun := oppositeChamberLift hm
  left_inv C := by
    apply Subtype.ext
    apply CompleteFlag.ext
    funext j
    change oppositeChamberLiftSubspace hm _ _ j = C.1.flag j
    by_cases hj : j.val < m - 1
    · rw [oppositeChamberLiftSubspace_of_lt hm _ _ hj]
      exact congrArg Subtype.val ((hyperplaneLowerPosetOrderIso hm _).symm_apply_apply _)
    · rw [oppositeChamberLiftSubspace_of_not_lt hm _ _ hj]
      have hj_lt : j.val < m + 1 - 1 := j.2
      have hj_eq : j.val = m - 1 := by omega
      have htop : j = ⟨m - 1, by omega⟩ := Fin.ext hj_eq
      rw [htop]
  right_inv p := by
    rcases p with ⟨H, C'⟩
    have htop_eq : oppositeChamberLiftSubspace hm H C' ⟨m - 1, by omega⟩ = H.1 :=
      oppositeChamberLiftSubspace_of_not_lt hm H C' (lt_irrefl (m - 1))
    refine Prod.ext (OppositeHyperplane.ext htop_eq) ?_
    apply Subtype.ext
    apply CompleteFlag.ext
    funext j
    have hj : j.val < m - 1 := j.2
    have hH2 : (⟨oppositeChamberLiftSubspace hm H C' ⟨m - 1, by omega⟩,
        isCompl_topFlag_of_opposite hm (oppositeChamberLift hm (H, C'))⟩ :
          OppositeHyperplane _ _ _) = H :=
      OppositeHyperplane.ext htop_eq
    have hlt_orig : ((hyperplaneLowerPosetOrderIso hm H).symm (C'.1.flag j)).1 < H.1 :=
      ((hyperplaneLowerPosetOrderIso hm H).symm (C'.1.flag j)).2
    have hval : (oppositeChamberLift hm (H, C')).1.flag ⟨j.val, by omega⟩ =
        ((hyperplaneLowerPosetOrderIso hm H).symm (C'.1.flag j)).1 :=
      oppositeChamberLiftSubspace_of_lt hm H C' hj
    have hlt2 : (oppositeChamberLift hm (H, C')).1.flag ⟨j.val, by omega⟩ < H.1 := by
      rw [hval]
      exact hlt_orig
    refine ((hyperplaneLowerPosetOrderIso_congr hm hH2 _ hlt2).trans ?_).trans
      ((hyperplaneLowerPosetOrderIso hm H).apply_symm_apply (C'.1.flag j))
    congr 1
    exact Subtype.ext hval

/-- Full subpolyhedron `A(L₀) ⊆ |T(V)|` supported on `NonComplementarySubposet F V L₀`
(`\label{thm:stb-inductive-suspension}`). -/
def nonComplementaryRealizationSet (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (L₀ : ProperSubspace F V) :
    Set (titsBuilding F V).Realization :=
  orderSubposetRealizationSet (ProperSubspace F V)
    {W : ProperSubspace F V | ¬ IsCompl L₀.toSubmodule W.toSubmodule}

/-- Canonical homeomorphism `A(L₀) ≃ₜ |Δ(P'(L₀))|` (`\label{thm:stb-inductive-suspension}`). -/
noncomputable def nonComplementaryRealizationHomeomorph {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] (L₀ : ProperSubspace F V) :
    nonComplementaryRealizationSet F V L₀ ≃ₜ
      (orderComplex (NonComplementarySubposet F V L₀)).Realization := by
  classical
  let eIso : {W : ProperSubspace F V | ¬ IsCompl L₀.toSubmodule W.toSubmodule} ≃o
      NonComplementarySubposet F V L₀ :=
    { toFun := fun W ↦ ⟨W.1, W.2⟩
      invFun := fun W ↦ ⟨W.1, W.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (orderSubposetRealizationHomeomorph (ProperSubspace F V) _).trans
    (orderComplexHomeomorphOfOrderIso eIso)

/-- `nonComplementaryRealizationSet F V L₀` is contractible when `L₀.subspaceRank = 1`
(`\label{thm:stb-inductive-suspension}`). -/
theorem contractibleSpace_nonComplementaryRealizationSet {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L₀ : ProperSubspace F V) (hL₀ : L₀.subspaceRank = 1) :
    ContractibleSpace (nonComplementaryRealizationSet F V L₀) :=
  let _ := contractibleSpace_nonComplementarySubposet L₀ hL₀
  (nonComplementaryRealizationHomeomorph L₀).contractibleSpace

/-- `nonComplementaryRealizationSet F V L₀` has the homotopy extension property in `|T(V)|`
(`\label{thm:stb-inductive-suspension}`). -/
theorem hasHomotopyExtensionProperty_nonComplementaryRealizationSet
    {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
    (L₀ : ProperSubspace F V) :
    TauCeti.HasHomotopyExtensionProperty (nonComplementaryRealizationSet F V L₀) :=
  hasHomotopyExtensionProperty_orderSubposetRealizationSet (ProperSubspace F V) _

/-- Monotone subspace-inclusion embedding `ProperSubspace F H →o ProperSubspace F V`
(`\label{thm:stb-inductive-suspension}`). -/
def hyperplaneInclusionOrderHom {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀) :
    ProperSubspace F H.1.toSubmodule →o ProperSubspace F V :=
  ⟨fun M ↦ ((lowerLinkEquiv H).symm M).1, fun _ _ hle ↦ (lowerLinkEquiv H).symm.monotone hle⟩

/-- Continuous cone-join map `I × |T(H)| → |T(V)|` sending `(t, y)` to `(1 - t) ι_H(y) + t e_H`
(`\label{thm:stb-inductive-suspension}`). -/
noncomputable def hyperplaneConeMap {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀) :
    C(unitInterval × (titsBuilding F H.1.toSubmodule).Realization,
      (titsBuilding F V).Realization) :=
  posetConeMap (hyperplaneInclusionOrderHom H) H.1 fun M ↦ (((lowerLinkEquiv H).symm M).2).le

theorem hyperplaneConeMap_val {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀)
    (t : unitInterval) (y : (titsBuilding F H.1.toSubmodule).Realization) :
    (hyperplaneConeMap H (t, y)).1 =
      (1 - (t : ℝ)) • Finsupp.mapDomain (hyperplaneInclusionOrderHom H) y.1 +
        (t : ℝ) • Finsupp.single H.1 (1 : ℝ) :=
  rfl

theorem hyperplaneConeMap_zero_mem_nonComplementary {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (H : OppositeHyperplane F V L₀) (y : (titsBuilding F H.1.toSubmodule).Realization) :
    hyperplaneConeMap H (0, y) ∈ nonComplementaryRealizationSet F V L₀ :=
  posetConeMap_zero_mem_orderSubposet (hyperplaneInclusionOrderHom H) H.1 _
    (fun M ↦ not_isCompl_of_lt_oppositeHyperplane hL₀ H (((lowerLinkEquiv H).symm M).2)) y

theorem hyperplaneConeMap_one_eq_vertex {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {L₀ : ProperSubspace F V}
    (H : OppositeHyperplane F V L₀) (y : (titsBuilding F H.1.toSubmodule).Realization) :
    hyperplaneConeMap H (1, y) = vertex (titsBuilding F V) H.1 :=
  posetConeMap_one_eq_vertex (hyperplaneInclusionOrderHom H) H.1 _ y

/-- **Quillen's Cone-Star Decomposition of `|T(V)|`**: every point `x ∈ |T(V)|` either lies in the
contractible cofibrant subpolyhedron `nonComplementaryRealizationSet F V L₀`, equals `vertex H.1`
for a unique `H ∈ OppositeHyperplane F V L₀`, or equals `hyperplaneConeMap H (t, y)` with
`0 < t < 1` for a unique `H ∈ OppositeHyperplane F V L₀` (`\label{thm:stb-inductive-suspension}`).
-/
theorem realization_mem_nonComplementary_or_cone {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {L₀ : ProperSubspace F V} (hL₀ : L₀.subspaceRank = 1)
    (x : (titsBuilding F V).Realization) :
    x ∈ nonComplementaryRealizationSet F V L₀ ∨
      ∃! H : OppositeHyperplane F V L₀,
        x = vertex (titsBuilding F V) H.1 ∨
          ∃ (t : unitInterval) (y : (titsBuilding F H.1.toSubmodule).Realization),
            0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ hyperplaneConeMap H (t, y) = x := by
  classical
  by_cases hx : x ∈ nonComplementaryRealizationSet F V L₀
  · exact Or.inl hx
  · right
    rcases face_subset_nonComplementary_or_existsUnique_oppositeHyperplane hL₀
      (support_mem (titsBuilding F V) x) with hsub | ⟨H, ⟨hHmem, hbelow⟩, huniq⟩
    · exact absurd hsub hx
    · have hex : x = vertex (titsBuilding F V) H.1 ∨
          ∃ (t : unitInterval) (y : (titsBuilding F H.1.toSubmodule).Realization),
            0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ hyperplaneConeMap H (t, y) = x := by
        by_cases ht1 : x.1 H.1 = 1
        · exact Or.inl ((Realization.eq_vertex_iff (titsBuilding F V) x H.1).mpr ht1)
        · exact Or.inr (exists_posetConeMap_of_max_support (lowerLinkEquiv H) hHmem ht1 hbelow)
      refine ⟨H, hex, fun H' hH' ↦ ?_⟩
      have hH'mem : H'.1 ∈ x.1.support :=
        mem_support_of_posetConeMap (hyperplaneInclusionOrderHom H') H'.1 _ hH'
      have hH'below : ∀ W ∈ x.1.support, W ≠ H'.1 → W < H'.1 := fun W hW hne ↦
        ((mem_orderComplex_iff.mp (support_mem _ x)).2.total hW hH'mem).elim
          (fun hle ↦ lt_of_le_of_ne hle hne) fun hge ↦
          absurd (lt_of_le_of_ne hge hne.symm) (not_lt_of_oppositeHyperplane hL₀ H' W)
      exact huniq H' ⟨hH'mem, hH'below⟩

end InductiveSuspension

/-! ### 4. Concrete rational witnesses on `ℚ^2` and `ℚ^3` and rank-two sharpness -/

section RationalWitnesses

/-- First unconditional conical contraction witness: `NonComplementarySubposet ℚ (Fin 2 → ℚ)
ratStdLine2` (`\label{prop:stb-conical-witnesses}`). -/
noncomputable def ratNonComplementaryConical2 :
    ConicalContraction (NonComplementarySubposet ℚ (Fin 2 → ℚ) ratStdLine2) :=
  nonComplementaryConicalContraction ratStdLine2
    (subspaceRank_eq_one_of_finrank_eq_two (by simp) ratStdLine2)

/-- Standard basis vector `e_0 = (1, 0, 0)` of `ℚ^3`. -/
def ratVec3E0 : Fin 3 → ℚ :=
  Pi.single 0 (1 : ℚ)

/-- Standard basis vector `e_1 = (0, 1, 0)` of `ℚ^3`. -/
def ratVec3E1 : Fin 3 → ℚ :=
  Pi.single 1 (1 : ℚ)

/-- Standard basis vector `e_2 = (0, 0, 1)` of `ℚ^3`. -/
def ratVec3E2 : Fin 3 → ℚ :=
  Pi.single 2 (1 : ℚ)

/-- Standard line `ℚ · e_0` in `ℚ^3` (`\label{prop:stb-conical-witnesses}`). -/
def ratStdLine3 : ProperSubspacePoset ℚ 3 :=
  stdLine ℚ 3 (by omega)

/-- Second coordinate line `ℚ · e_1` in `ℚ^3` (`\label{prop:stb-conical-witnesses}`). -/
def ratSecondLine3 : ProperSubspacePoset ℚ 3 :=
  ⟨Submodule.span ℚ {ratVec3E1}, by
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · have hmem : ratVec3E1 ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) :=
        hbot ▸ Submodule.mem_span_singleton_self _
      have h1 := congrFun (Submodule.mem_bot ℚ |>.mp hmem) 1
      simp [ratVec3E1] at h1
    · have hmem : ratVec3E2 ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)) := trivial
      rw [← htop, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h2 := congrFun hc 2
      simp [ratVec3E1, ratVec3E2] at h2⟩

@[simp]
theorem ratSecondLine3_toSubmodule :
    ratSecondLine3.toSubmodule = Submodule.span ℚ {ratVec3E1} :=
  rfl

/-- Second unconditional conical contraction witness: `NonComplementarySubposet ℚ (Fin 3 → ℚ)
ratStdLine3` (`\label{prop:stb-conical-witnesses}`). -/
noncomputable def ratNonComplementaryConical3 :
    ConicalContraction (NonComplementarySubposet ℚ (Fin 3 → ℚ) ratStdLine3) :=
  nonComplementaryConicalContraction ratStdLine3 (subspaceRank_stdLine ℚ 3 (by omega))

/-- First element `ℚ · e_0` in `NonComplementarySubposet ℚ (Fin 3 → ℚ) ratStdLine3`
(`\label{prop:stb-conical-witnesses}`). -/
def ratNonComplementary3One : NonComplementarySubposet ℚ (Fin 3 → ℚ) ratStdLine3 :=
  baseLineNonComplementary ratStdLine3

/-- Second distinct element `ℚ · e_1` in `NonComplementarySubposet ℚ (Fin 3 → ℚ) ratStdLine3`
(`\label{prop:stb-conical-witnesses}`). -/
def ratNonComplementary3Two : NonComplementarySubposet ℚ (Fin 3 → ℚ) ratStdLine3 :=
  ⟨ratSecondLine3, by
    intro hc
    have hmem : ratVec3E2 ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)) := Submodule.mem_top
    rw [← hc.codisjoint.eq_top] at hmem
    change ratVec3E2 ∈ standardSubspace ℚ 3 1 ⊔ Submodule.span ℚ {ratVec3E1} at hmem
    rw [standardSubspace_one_eq_span_single ℚ 3 (by omega), Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    have h2 := congrFun huv 2
    simp [ratVec3E1, ratVec3E2] at h2⟩

theorem ratNonComplementary3WitnessNe : ratNonComplementary3One ≠ ratNonComplementary3Two := by
  intro heq
  have hsub : ratStdLine3.toSubmodule = ratSecondLine3.toSubmodule :=
    congrArg (fun W ↦ W.1.toSubmodule) heq
  have hmem : ratVec3E1 ∈ ratSecondLine3.toSubmodule := Submodule.mem_span_singleton_self _
  rw [← hsub] at hmem
  change ratVec3E1 ∈ standardSubspace ℚ 3 1 at hmem
  rw [standardSubspace_one_eq_span_single ℚ 3 (by omega), Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp [ratVec3E1] at h1

/-- First opposite hyperplane witness in `ℚ^2` (`\label{prop:stb-conical-witnesses}`). -/
def ratOppHyperplane2One : OppositeHyperplane ℚ (Fin 2 → ℚ) (stdLine ℚ 2 le_rfl) :=
  (oppositeHyperplaneEquivOppositeChamber2 ℚ).symm ratOppositeWitnessOne

/-- Second distinct opposite hyperplane witness in `ℚ^2` (`\label{prop:stb-conical-witnesses}`). -/
def ratOppHyperplane2Two : OppositeHyperplane ℚ (Fin 2 → ℚ) (stdLine ℚ 2 le_rfl) :=
  (oppositeHyperplaneEquivOppositeChamber2 ℚ).symm ratOppositeWitnessTwo

theorem ratOppHyperplane2One_ne_two : ratOppHyperplane2One ≠ ratOppHyperplane2Two := by
  intro h
  have hch := (oppositeHyperplaneEquivOppositeChamber2 ℚ).symm.injective h
  have hline : ratOppLine2 = ratDiagLine2 :=
    congrArg (fun C : OppositeChamber ℚ 2 ↦ C.1.flag ⟨0, Nat.zero_lt_one⟩) hch
  have hmem : ratVecDiag ∈ ratDiagLine2.toSubmodule := Submodule.mem_span_singleton_self _
  rw [← hline] at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have he1 : ratVecE1 0 = 0 := Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ)
  have hd : ratVecDiag 0 = 1 := rfl
  have h0 : c * ratVecE1 0 = ratVecDiag 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc 0
  rw [he1, hd, mul_zero] at h0
  exact zero_ne_one h0

/-- Sheared linear functional `v ↦ v 0 + b * v 1` on `ℚ^3`. -/
def ratShearForm3 (b : ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := v 0 + b * v 1
  map_add' u v := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem ratShearForm3_apply (b : ℚ) (v : Fin 3 → ℚ) :
    ratShearForm3 b v = v 0 + b * v 1 :=
  rfl

/-- Kernel plane `{v ∈ ℚ^3 | v 0 + b * v 1 = 0}` (`\label{prop:stb-conical-witnesses}`). -/
def ratKernelPlane3 (b : ℚ) : ProperSubspacePoset ℚ 3 :=
  ⟨LinearMap.ker (ratShearForm3 b), ⟨fun hbot ↦ by
    have hmem : ratVec3E2 ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) :=
      hbot ▸ (by simp [ratVec3E2] : ratVec3E2 ∈ LinearMap.ker (ratShearForm3 b))
    have h2 := congrFun ((Submodule.mem_bot ℚ).mp hmem) 2
    simp [ratVec3E2] at h2,
   fun htop ↦ by
    have hmem : ratVec3E0 ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)) := Submodule.mem_top
    rw [← htop] at hmem
    simp [ratVec3E0] at hmem⟩⟩

/-- Parametric opposite hyperplane `{v ∈ ℚ^3 | v 0 + b * v 1 = 0}` to `ratStdLine3`
(`\label{prop:stb-conical-witnesses}`). -/
def ratOppHyperplaneOfSlope3 (b : ℚ) : OppositeHyperplane ℚ (Fin 3 → ℚ) ratStdLine3 :=
  ⟨ratKernelPlane3 b, ⟨Submodule.disjoint_def.mpr fun x hxL hxP ↦ by
    change x ∈ standardSubspace ℚ 3 1 at hxL
    rw [standardSubspace_one_eq_span_single ℚ 3 (by omega), Submodule.mem_span_singleton] at hxL
    rcases hxL with ⟨c, rfl⟩
    have hc0 : c = 0 := by simpa [ratKernelPlane3] using hxP
    rw [hc0, zero_smul],
   codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ by
    rw [(add_sub_cancel ((v 0 + b * v 1) • ratVec3E0) v).symm]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · change (v 0 + b * v 1) • ratVec3E0 ∈ standardSubspace ℚ 3 1
      rw [standardSubspace_one_eq_span_single ℚ 3 (by omega)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · change ratShearForm3 b (v - (v 0 + b * v 1) • ratVec3E0) = 0
      have hne10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [ratShearForm3_apply, ratVec3E0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hne10]
      ring)⟩⟩

/-- Plane `{v | v 0 = 0}` opposite to `ratStdLine3` (`\label{prop:stb-conical-witnesses}`). -/
def ratOppHyperplane3One : OppositeHyperplane ℚ (Fin 3 → ℚ) ratStdLine3 :=
  ratOppHyperplaneOfSlope3 0

/-- Plane `{v | v 0 = v 1}` opposite to `ratStdLine3` (`\label{prop:stb-conical-witnesses}`). -/
def ratOppHyperplane3Two : OppositeHyperplane ℚ (Fin 3 → ℚ) ratStdLine3 :=
  ratOppHyperplaneOfSlope3 (-1)

theorem ratOppHyperplane3One_ne_two : ratOppHyperplane3One ≠ ratOppHyperplane3Two := by
  intro h
  have hsub : (ratKernelPlane3 0).toSubmodule = (ratKernelPlane3 (-1)).toSubmodule :=
    congrArg (fun H : OppositeHyperplane ℚ (Fin 3 → ℚ) ratStdLine3 ↦ H.1.toSubmodule) h
  have hmem : ratVec3E1 ∈ (ratKernelPlane3 (-1)).toSubmodule := by
    rw [← hsub]
    change ratShearForm3 0 ratVec3E1 = 0
    simp [ratVec3E1]
  change ratShearForm3 (-1) ratVec3E1 = 0 at hmem
  simp [ratVec3E1] at hmem

/-- **Sharpness Counterexample**: `ProperSubspacePoset ℚ 2` does NOT admit a `ConicalContraction`
(`\label{prop:stb-conical-witnesses}`). -/
theorem not_nonempty_conicalContraction_properSubspacePoset_rat_two :
    ¬ Nonempty (ConicalContraction (ProperSubspacePoset ℚ 2)) := by
  refine not_nonempty_conicalContraction_of_discrete
    (fun _ _ hle ↦ eq_of_le_of_finrank_eq_two (by simp) hle)
    (x₁ := ratStdLine2) (x₂ := ratOppLine2) fun heq ↦ ?_
  have hmem : ratVecE0 ∈ ratOppLine2.toSubmodule :=
    heq ▸ Submodule.mem_span_singleton_self ratVecE0
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have he1 : ratVecE1 0 = 0 := Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ)
  have he0 : ratVecE0 0 = 1 := Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℚ) 0 (1 : ℚ)
  have h0 : a * ratVecE1 0 = ratVecE0 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun ha 0
  rw [he1, he0, mul_zero] at h0
  exact zero_ne_one h0

theorem not_isConicalPoset_properSubspacePoset_rat_two :
    ¬ IsConicalPoset (ProperSubspacePoset ℚ 2) :=
  not_nonempty_conicalContraction_properSubspacePoset_rat_two

end RationalWitnesses

end NumberTheory.KTheory.SolomonTitsBuilding
