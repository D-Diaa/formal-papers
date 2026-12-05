module

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.WedgeSum

import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Topological Discrete Morse Theory: Collapsibility and Wedge-of-Spheres Theorem

Topological consequences of acyclic partial matchings on finite abstract simplicial precomplexes,
following Forman (1998) and Jonsson (2008, Chapter 4): the augmented face family, acyclic block
filtrations, Forman–Jonsson's simplicial collapsibility theorem when no critical faces remain,
and Forman–Jonsson's homotopy equivalence with a wedge sum of spheres when all critical faces
share a common dimension `d`.

## Main declarations

- `PreAbstractSimplicialComplex.augmentedFaces`,
  `PreAbstractSimplicialComplex.mem_augmentedFaces_iff`,
  `PreAbstractSimplicialComplex.empty_mem_augmentedFaces`,
  `PreAbstractSimplicialComplex.mem_augmentedFaces_of_mem`,
  `PreAbstractSimplicialComplex.mem_of_mem_augmentedFaces_ne_empty`.
- `PreAbstractSimplicialComplex.PartialMatching.IsAcyclic.collapsible_of_criticalFaces_eq_empty`,
  `PartialMatching.IsAcyclic.contractibleSpace_of_criticalFaces_eq_empty`,
  `PreAbstractSimplicialComplex.PartialMatching.IsAcyclic.homotopyEquiv_wedgeSum_sphere`,
  `PreAbstractSimplicialComplex.PartialMatching.IsAcyclic.homotopyEquiv_wedgeSum_topCatSphere`.
- `PreAbstractSimplicialComplex.collapsible_simplex_fin_three`,
  `PreAbstractSimplicialComplex.nonempty_homotopyEquiv_simplexBoundary_fin_three_sphere_one`,
  `PreAbstractSimplicialComplex.nonempty_homotopyEquiv_twoPoints_fin_three_sphere_zero`.
-/
@[expose] public noncomputable section
open Finset
namespace PreAbstractSimplicialComplex

private lemma exists_cycle_of_transGen_self {α : Type*} {R : α → α → Prop} {x₀ : α}
    (h : Relation.TransGen R x₀ x₀) (hirr : ∀ a, ¬ R a a) :
    ∃ (t : ℕ) (_ : 2 ≤ t) (c : Fin t → α),
      ∀ i : Fin t, R (c i) (c ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩) := by
  have hex : ∀ {x y : α}, Relation.TransGen R x y →
      ∃ L : List α, 2 ≤ L.length ∧ L[0]? = some x ∧ L[L.length - 1]? = some y ∧
        ∀ k (hk : k + 1 < L.length), R L[k] L[k + 1] := by
    intro x y hxy
    induction hxy with
    | @single b hxb =>
      exact ⟨[x, b], by simp, by simp, by simp, fun k hk ↦ by
        simp only [List.length_cons, List.length_nil] at hk
        exact (by omega : k = 0) ▸ hxb⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hlen, h0, hlast, hchain⟩ := ih
      refine ⟨L ++ [c], by simp; omega,
        by rwa [List.getElem?_append_left (by omega)], ?_, fun k hk ↦ ?_⟩
      · have h1 : (L ++ [c]).length - 1 = L.length := by simp
        rw [h1, List.getElem?_append_right le_rfl]; simp
      · simp only [List.length_append, List.length_singleton] at hk
        by_cases hkL : k + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hkL]
          exact hchain k hkL
        · obtain rfl : k = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem?_eq_getElem (by omega)] at *
          simp [Option.some.inj hlast, hbc]
  obtain ⟨L, hlen, h0, hlast, hchain⟩ := hex h
  have hL0 : L[0]'(by omega) = x₀ :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h0)
  have hLlast : L[L.length - 1]'(by omega) = x₀ :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hlast)
  have hlen3 : 3 ≤ L.length := by
    by_contra hlt; have hs := hchain 0 (by omega)
    have h1 : L[1]'(by omega) = x₀ := by convert hLlast using 2; omega
    rw [hL0, h1] at hs; exact hirr x₀ hs
  let t := L.length - 1
  refine ⟨t, by omega, fun i ↦ L[i.val]'(by omega), fun i ↦ ?_⟩
  by_cases hi : i.val + 1 < t
  · simp only [Nat.mod_eq_of_lt hi]; exact hchain i.val (by omega)
  · have hit : i.val + 1 = t := by omega
    have hmod : (i.val + 1) % t = 0 := by rw [hit, Nat.mod_self]
    have hzero_eq : L[(i.val + 1) % t]'(by omega) = L[0]'(by omega) := by congr 1
    have hlast_eq : L[L.length - 1]'(by omega) = L[i.val + 1]'(by omega) := by congr 1; omega
    dsimp only; rw [hzero_eq, hL0, ← hLlast, hlast_eq]; exact hchain i.val (by omega)

/-! ### 3. Augmented face family, block filtration, and simplicial collapsibility -/

section BlockFiltration
variable {ι : Type*} [DecidableEq ι]

/-- The augmented face family `insert ∅ hfin.toFinset` of a finite abstract simplicial precomplex,
adjoining the empty set so that `0`-simplices can be paired with `∅` in a partial matching. -/
def augmentedFaces (K : _root_.PreAbstractSimplicialComplex ι)
    (hfin : K.faces.Finite) : Finset (Finset ι) :=
  insert ∅ hfin.toFinset

@[simp] theorem mem_augmentedFaces_iff {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {σ : Finset ι} :
    σ ∈ K.augmentedFaces hfin ↔ σ = ∅ ∨ σ ∈ K := by
  simp only [augmentedFaces, Finset.mem_insert, Set.Finite.mem_toFinset]; rfl

theorem empty_mem_augmentedFaces (K : _root_.PreAbstractSimplicialComplex ι)
    (hfin : K.faces.Finite) : ∅ ∈ K.augmentedFaces hfin :=
  mem_augmentedFaces_iff.mpr (Or.inl rfl)

theorem mem_augmentedFaces_of_mem {K : _root_.PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K) : σ ∈ K.augmentedFaces hfin :=
  mem_augmentedFaces_iff.mpr (Or.inr hσ)

theorem mem_of_mem_augmentedFaces_ne_empty {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {σ : Finset ι}
    (hσ : σ ∈ K.augmentedFaces hfin) (hne : σ ≠ ∅) : σ ∈ K :=
  (mem_augmentedFaces_iff.mp hσ).resolve_left hne

private def insertFace (L : _root_.PreAbstractSimplicialComplex ι) (ω : Finset ι)
    (hne : ω.Nonempty) (hbdry : ∀ η, η ⊂ ω → η.Nonempty → η ∈ L) :
    _root_.PreAbstractSimplicialComplex ι where
  faces := insert ω L.faces
  isRelLowerSet_faces := by
    rintro α (rfl | hα)
    · exact ⟨hne, fun β hβα hβ ↦ (eq_or_ssubset_of_subset hβα).elim Or.inl fun h ↦ Or.inr
      (hbdry β h hβ)⟩
    · obtain ⟨hneα, hdown⟩ := L.isRelLowerSet_faces hα
      exact ⟨hneα, fun β hβα hβ ↦ Or.inr (hdown hβα hβ)⟩

omit [DecidableEq ι] in
private theorem insertFace_le {K L : _root_.PreAbstractSimplicialComplex ι} {ω : Finset ι}
    {hne : ω.Nonempty} {hbdry : ∀ η, η ⊂ ω → η.Nonempty → η ∈ L}
    (hω : ω ∈ K) (hL : L ≤ K) : insertFace L ω hne hbdry ≤ K := by
  rintro α (rfl | hα); exacts [hω, hL hα]

private def insertPair (L : _root_.PreAbstractSimplicialComplex ι) (σ τ : Finset ι)
    (hne : σ.Nonempty) (hcov : σ ⋖ τ) (hsub_σ : ∀ η, η ⊂ σ → η.Nonempty → η ∈ L)
    (hsub_τ : ∀ η, η ⊂ τ → η.Nonempty → η ≠ σ → η ∈ L) :
    _root_.PreAbstractSimplicialComplex ι where
  faces := insert τ (insert σ L.faces)
  isRelLowerSet_faces := by
    rintro α (rfl | rfl | hα)
    · refine ⟨hne.mono hcov.1.subset, fun β hβα hβ ↦ ?_⟩
      rcases eq_or_ssubset_of_subset hβα with rfl | hssub
      · exact Or.inl rfl
      · exact by_cases (fun h : β = σ ↦ Or.inr (Or.inl h))
          (fun h ↦ Or.inr (Or.inr (hsub_τ β hssub hβ h)))
    · exact ⟨hne, fun β hβα hβ ↦ (eq_or_ssubset_of_subset hβα).elim
        (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (hsub_σ β h hβ)))⟩
    · obtain ⟨hneα, hdown⟩ := L.isRelLowerSet_faces hα
      exact ⟨hneα, fun β hβα hβ ↦ Or.inr (Or.inr (hdown hβα hβ))⟩

omit [DecidableEq ι] in
private theorem insertPair_le {K L : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    {hne : σ.Nonempty} {hcov : σ ⋖ τ} {hsub_σ : ∀ η, η ⊂ σ → η.Nonempty → η ∈ L}
    {hsub_τ : ∀ η, η ⊂ τ → η.Nonempty → η ≠ σ → η ∈ L}
    (hσ : σ ∈ K) (hτ : τ ∈ K) (hL : L ≤ K) : insertPair L σ τ hne hcov hsub_σ hsub_τ ≤ K := by
  rintro α (rfl | rfl | hα); exacts [hτ, hσ, hL hα]

omit [DecidableEq ι] in
private theorem elementaryCollapsesTo_insertPair {L : _root_.PreAbstractSimplicialComplex ι}
    {σ τ : Finset ι} {hne : σ.Nonempty} {hcov : σ ⋖ τ} {hsub_σ : ∀ η, η ⊂ σ → η.Nonempty → η ∈ L}
    {hsub_τ : ∀ η, η ⊂ τ → η.Nonempty → η ≠ σ → η ∈ L}
    (hσL : σ ∉ L) (hτL : τ ∉ L) (hno_sup : ∀ ω ∈ L, ¬ σ ⊆ ω) :
    ElementaryCollapsesTo (insertPair L σ τ hne hcov hsub_σ hsub_τ) L := by
  have hfree : IsFreePair (insertPair L σ τ hne hcov hsub_σ hsub_τ) σ τ := {
    lower_mem := Or.inr (Or.inl rfl), upper_mem := Or.inl rfl, lower_ssubset_upper := hcov.1
    eq_lower_or_eq_upper := by
      rintro ω (rfl | rfl | hω) hσω; exacts [Or.inr rfl, Or.inl rfl, absurd hσω (hno_sup ω hω)] }
  refine ElementaryCollapsesTo.of_isFreePair hfree (SetLike.ext fun ω ↦ ?_)
  rw [mem_deletion]; change ω ∈ L ↔ (ω = τ ∨ ω = σ ∨ ω ∈ L) ∧ ¬ σ ⊆ ω
  refine ⟨fun hω ↦ ⟨Or.inr (Or.inr hω), hno_sup ω hω⟩, ?_⟩; rintro ⟨rfl | rfl | hω, hnot⟩
  exacts [absurd hcov.1.subset hnot, absurd Finset.Subset.rfl hnot, hω]

private inductive MorseBlock (ι : Type*) where
  | crit (ω : Finset ι) | pair (σ τ : Finset ι)
  deriving DecidableEq

private def MorseBlock.faces : MorseBlock ι → Finset (Finset ι)
  | .crit ω => {ω} | .pair σ τ => {σ, τ}

private def morseBlocks (F : Finset (Finset ι)) (M : PartialMatching F) :
    Finset (MorseBlock ι) :=
  (M.criticalFaces F).image MorseBlock.crit ∪
    F.biUnion fun σ ↦ match M.pair σ with | some τ => {MorseBlock.pair σ τ} | none => ∅

private theorem mem_morseBlocks_iff {F : Finset (Finset ι)}
    {M : PartialMatching F} {B : MorseBlock ι} :
    B ∈ morseBlocks F M ↔
      (∃ ω ∈ M.criticalFaces F, B = .crit ω) ∨ (∃ σ τ, M.pair σ = some τ ∧ B = .pair σ τ) := by
  simp only [morseBlocks, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]; refine ⟨?_, ?_⟩
  · rintro (⟨ω, hω, rfl⟩ | ⟨σ, _, hB⟩)
    · exact Or.inl ⟨ω, hω, rfl⟩
    · cases hp : M.pair σ with
      | none => simp [hp] at hB
      | some τ => simp only [hp, Finset.mem_singleton] at hB; exact Or.inr ⟨σ, τ, hp, hB⟩
  · rintro (⟨ω, hω, rfl⟩ | ⟨σ, τ, hp, rfl⟩)
    exacts [Or.inl ⟨ω, hω, rfl⟩, Or.inr ⟨σ, M.lower_mem hp, by simp [hp]⟩]

private theorem exists_unique_morseBlock {F : Finset (Finset ι)}
    {M : PartialMatching F} {α : Finset ι} (hα : α ∈ F) :
    ∃ B ∈ morseBlocks F M, α ∈ B.faces ∧ ∀ B' ∈ morseBlocks F M, α ∈ B'.faces → B' = B := by
  by_cases hcrit : α ∈ M.criticalFaces F
  · refine ⟨.crit α, mem_morseBlocks_iff.mpr (Or.inl ⟨α, hcrit, rfl⟩),
      Finset.mem_singleton_self α, fun B' hB' hα' ↦ ?_⟩
    rcases mem_morseBlocks_iff.mp hB' with ⟨ω, _, rfl⟩ | ⟨σ, τ, hp, rfl⟩
    · simp only [MorseBlock.faces, Finset.mem_singleton] at hα'; rw [hα']
    · simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hα'
      rcases hα' with rfl | rfl
      exacts [absurd (Or.inl ⟨τ, hp⟩) (PartialMatching.mem_criticalFaces_iff.mp hcrit).2,
        absurd (Or.inr ⟨σ, hp⟩) (PartialMatching.mem_criticalFaces_iff.mp hcrit).2]
  · have hm : M.IsMatched α :=
      not_not.mp fun hm ↦ hcrit (PartialMatching.mem_criticalFaces_iff.mpr ⟨hα, hm⟩)
    rcases hm with ⟨τ, hp⟩ | ⟨σ, hp⟩
    · refine ⟨.pair α τ, mem_morseBlocks_iff.mpr (Or.inr ⟨α, τ, hp, rfl⟩),
        Finset.mem_insert_self α {τ}, fun B' hB' hα' ↦ ?_⟩
      rcases mem_morseBlocks_iff.mp hB' with ⟨ω, hω, rfl⟩ | ⟨σ', τ', hp', rfl⟩
      · simp only [MorseBlock.faces, Finset.mem_singleton] at hα'; subst hα'
        exact absurd (Or.inl ⟨τ, hp⟩) (PartialMatching.mem_criticalFaces_iff.mp hω).2
      · simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hα'
        rcases hα' with rfl | rfl
        · rw [hp] at hp'; obtain rfl := Option.some.inj hp'; rfl
        · have hnone := M.upper_not_lower hp'; rw [hnone] at hp; cases hp
    · refine ⟨.pair σ α, mem_morseBlocks_iff.mpr (Or.inr ⟨σ, α, hp, rfl⟩),
        by simp [MorseBlock.faces], fun B' hB' hα' ↦ ?_⟩
      rcases mem_morseBlocks_iff.mp hB' with ⟨ω, hω, rfl⟩ | ⟨σ', τ', hp', rfl⟩
      · simp only [MorseBlock.faces, Finset.mem_singleton] at hα'; subst hα'
        exact absurd (Or.inr ⟨σ, hp⟩) (PartialMatching.mem_criticalFaces_iff.mp hω).2
      · simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hα'
        rcases hα' with rfl | rfl
        · have hnone := M.upper_not_lower hp; rw [hnone] at hp'; cases hp'
        · obtain rfl := M.pair_inj hp' hp; rfl

private def BlockPrec {F : Finset (Finset ι)} (M : PartialMatching F)
    (B₁ B₂ : MorseBlock ι) : Prop :=
  B₁ ∈ morseBlocks F M ∧ B₂ ∈ morseBlocks F M ∧ B₁ ≠ B₂ ∧
    ∃ α ∈ B₁.faces, ∃ β ∈ B₂.faces, α ⊂ β

private lemma iterate_modStep_val {t : ℕ} (ht : 0 < t) (r : ℕ) (i : Fin t) :
    (((fun j : Fin t ↦ (⟨(j.val + 1) % t, Nat.mod_lt _ ht⟩ : Fin t))^[r] i)).val =
      (i.val + r) % t := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']; dsimp only
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem not_transGen_blockPrec_self {F : Finset (Finset ι)}
    {M : PartialMatching F} (hM : M.IsAcyclic) (B₀ : MorseBlock ι) :
    ¬ Relation.TransGen (BlockPrec M) B₀ B₀ := by
  intro hcyc; obtain ⟨t, ht, B, hBstep⟩ := exists_cycle_of_transGen_self hcyc fun _ h ↦ h.2.2.1 rfl
  let step : Fin t → Fin t := fun i ↦ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  let prev : Fin t → Fin t := fun i ↦ ⟨(i.val + (t - 1)) % t, Nat.mod_lt _ (by omega)⟩
  have hstep_prev : ∀ i, step (prev i) = i := fun i ↦ Fin.ext <| by
    dsimp only [step, prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + (t - 1) + 1 = i.val + t := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hprev_step : ∀ i, prev (step i) = i := fun i ↦ Fin.ext <| by
    dsimp only [step, prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + 1 + (t - 1) = i.val + t := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hBmem : ∀ i : Fin t, B i ∈ morseBlocks F M := fun i ↦ (hBstep i).1
  choose α hα β' hβ' hαβ' using fun i : Fin t ↦ (hBstep i).2.2.2
  let β : Fin t → Finset ι := fun i ↦ β' (prev i)
  have hβ : ∀ i : Fin t, β i ∈ (B i).faces := fun i ↦ by
    have h : β' (prev i) ∈ (B (step (prev i))).faces := hβ' (prev i); rwa [hstep_prev i] at h
  have hαβ : ∀ i : Fin t, α i ⊂ β (step i) := fun i ↦ by
    dsimp only [β]; rw [hprev_step i]; exact hαβ' i
  let IsTurn : Fin t → Prop := fun i ↦ ∃ σ τ, B i = .pair σ τ ∧ β i = τ ∧ α i = σ
  have hnot_turn : ∀ i : Fin t, ¬ IsTurn i → β i ⊆ α i := by
    intro i hnt; have h1 := hβ i; have h2 := hα i
    rcases mem_morseBlocks_iff.mp (hBmem i) with ⟨ω, _, hBi⟩ | ⟨σ, τ, hp, hBi⟩
    · rw [hBi, MorseBlock.faces, Finset.mem_singleton] at h1 h2; rw [h1, h2]
    · rw [hBi, MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      exacts [(h1.trans h2.symm).subset, h1 ▸ h2 ▸ (M.covBy hp).1.subset,
        absurd ⟨σ, τ, hBi, h1, h2⟩ hnt, (h1.trans h2.symm).subset]
  have hex_turn : ∃ i : Fin t, IsTurn i := by
    by_contra hall; push Not at hall
    have hlt_card : ∀ k (hk : k < t), (β ⟨0, by omega⟩).card + k ≤ (β ⟨k, hk⟩).card := by
      intro k; induction k with | zero => intro _; simp | succ k ih =>
        intro hk; have h1 := lt_of_le_of_lt (hnot_turn _ (hall _)) (hαβ ⟨k, by omega⟩)
        have hst : step ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
        rw [hst] at h1; have hc := Finset.card_lt_card h1; have ihk := ih (by omega); omega
    have hlast : step ⟨t - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
      have h1 : t - 1 + 1 = t := by omega
      simp [step, h1]
    have hlast_lt := hlast ▸
      lt_of_le_of_lt (hnot_turn _ (hall ⟨t - 1, by omega⟩)) (hαβ ⟨t - 1, by omega⟩)
    have hc1 := hlt_card (t - 1) (by omega); have hc2 := Finset.card_lt_card hlast_lt; omega
  have hMp_of_eq : ∀ k σ τ, B k = .pair σ τ → M.pair σ = some τ := fun k σ τ hBk ↦ by
    rcases mem_morseBlocks_iff.mp (hBmem k) with ⟨_, _, h⟩ | ⟨_, _, hp, h⟩
    · rw [hBk] at h; cases h
    · rw [hBk] at h; cases h; exact hp
  have hturn_step : ∀ i : Fin t, IsTurn i →
      ∃ m : ℕ, 1 ≤ m ∧ IsTurn (step^[m] i) ∧ ∀ r, 1 ≤ r → r < m → ¬ IsTurn (step^[r] i) := by
    intro i hi; classical
    have hpow : step^[t] i = i := Fin.ext <| by
      rw [iterate_modStep_val (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hex : ∃ m : ℕ, 1 ≤ m ∧ IsTurn (step^[m] i) := ⟨t, by omega, by rwa [hpow]⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun r hr1 hrm htr ↦ Nat.find_min hex hrm ⟨hr1, htr⟩⟩
  have hturn_grad : ∀ i : Fin t, IsTurn i → ∃ j : Fin t, IsTurn j ∧
      ∀ σ₁ τ₁, B i = .pair σ₁ τ₁ → ∀ σ₂ τ₂, B j = .pair σ₂ τ₂ → M.GradStep σ₁ σ₂ := by
    intro i hi; obtain ⟨m, hm1, hmj, hmin⟩ := hturn_step i hi
    refine ⟨step^[m] i, hmj, fun σ₁ τ₁ hBi σ₂ τ₂ hBj ↦ ?_⟩
    obtain ⟨_, _, hBi', hβi, hαi⟩ := hi; rw [hBi] at hBi'; cases hBi'
    obtain ⟨_, _, hBj', hβj, hαj⟩ := hmj; rw [hBj] at hBj'; cases hBj'
    have hMp₁ := hMp_of_eq i σ₁ τ₁ hBi; have hMp₂ := hMp_of_eq (step^[m] i) σ₂ τ₂ hBj
    have hwalk_sub : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ m → β (step^[a] i) ⊆ β (step^[b] i) := by
      intro a b ha hab hbm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with | zero => exact Finset.Subset.rfl | succ d ihd =>
        have hst : step^[a + (d + 1)] i = step (step^[a + d] i) := by
          rw [show a + (d + 1) = (a + d) + 1 by omega, Function.iterate_succ_apply']
        rw [hst]; exact (ihd (by omega) (by omega)).trans
          ((hnot_turn _ (hmin (a + d) (by omega) (by omega))).trans (hαβ _).subset)
    have hσ₁_lt_1 : σ₁ ⊂ β (step^[1] i) := by rw [Function.iterate_one, ← hαi]; exact hαβ i
    refine ⟨τ₂, hMp₂, hβj ▸ lt_of_lt_of_le hσ₁_lt_1 (hwalk_sub le_rfl hm1 le_rfl), fun heq ↦ ?_⟩
    subst heq; rw [hMp₁] at hMp₂; obtain rfl := Option.some.inj hMp₂
    obtain ⟨x, hxσ₁, rfl⟩ := PartialMatching.covBy_iff_exists_insert.mp (M.covBy hMp₁)
    have hβ1_eq : β (step^[1] i) = insert x σ₁ := Finset.eq_of_subset_of_card_le
      (hβj ▸ hwalk_sub le_rfl hm1 le_rfl)
      (by rw [Finset.card_insert_of_notMem hxσ₁]; exact Finset.card_lt_card hσ₁_lt_1)
    by_cases hm_eq : m = 1
    · subst hm_eq; exact (hBstep i).2.2.1 (hBi.trans hBj.symm)
    · have h1 : insert x σ₁ ⊂ β (step^[2] i) := by
        rw [← hβ1_eq, Function.iterate_succ_apply' step 1 i]
        exact lt_of_le_of_lt (hnot_turn _ (hmin 1 le_rfl (by omega))) (hαβ _)
      have hlt := lt_of_lt_of_le h1 (hwalk_sub (by omega) (by omega) le_rfl)
      rw [hβj] at hlt; exact hlt.false
  obtain ⟨i₀, hi₀⟩ := hex_turn
  classical
  let TurnIdx := {i : Fin t // IsTurn i}
  choose nextIdx hnext_turn hnext_grad using fun u : TurnIdx ↦ hturn_grad u.1 u.2
  let f : TurnIdx → TurnIdx := fun u ↦ ⟨nextIdx u, hnext_turn u⟩
  obtain ⟨rank, hrank⟩ := M.isAcyclic_iff_exists_rank.mp hM
  obtain ⟨umax, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun u : TurnIdx ↦ rank u.2.choose) ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
  have hlt := hrank (hnext_grad umax umax.2.choose umax.2.choose_spec.choose
    umax.2.choose_spec.choose_spec.1 (f umax).2.choose (f umax).2.choose_spec.choose
    (f umax).2.choose_spec.choose_spec.1)
  have hle := hmax (f umax) (Finset.mem_univ _); omega

private theorem exists_blockFiltration_induction
    {K : _root_.PreAbstractSimplicialComplex ι} {hfin : K.faces.Finite}
    {M : PartialMatching (K.augmentedFaces hfin)} (hM : M.IsAcyclic)
    (h0 : ∅ ∉ M.criticalFaces (K.augmentedFaces hfin))
    (P : _root_.PreAbstractSimplicialComplex ι → ℕ → Prop)
    (hbase : ∀ v₀ : ι, ({v₀} : Finset ι) ∈ K → P (point v₀) 0)
    (hpair : ∀ (L : _root_.PreAbstractSimplicialComplex ι) (σ τ : Finset ι)
      (hne : σ.Nonempty) (hcov : σ ⋖ τ) (hsub_σ : ∀ η, η ⊂ σ → η.Nonempty → η ∈ L)
      (hsub_τ : ∀ η, η ⊂ τ → η.Nonempty → η ≠ σ → η ∈ L) (j : ℕ),
      ElementaryCollapsesTo (insertPair L σ τ hne hcov hsub_σ hsub_τ) L →
      insertPair L σ τ hne hcov hsub_σ hsub_τ ≤ K → P L j →
      P (insertPair L σ τ hne hcov hsub_σ hsub_τ) j)
    (hcrit : ∀ (L : _root_.PreAbstractSimplicialComplex ι) (ω : Finset ι)
      (hne : ω.Nonempty) (hbdry : ∀ η, η ⊂ ω → η.Nonempty → η ∈ L) (j : ℕ),
      ω ∈ M.criticalFaces (K.augmentedFaces hfin) → ω ∉ L → insertFace L ω hne hbdry ≤ K →
      P L j → P (insertFace L ω hne hbdry) (j + 1)) :
    P K (M.criticalFaces (K.augmentedFaces hfin)).card := by
  classical
  let F := K.augmentedFaces hfin
  have hempty_matched : M.IsMatched ∅ := not_not.mp fun hm ↦
    h0 (PartialMatching.mem_criticalFaces_iff.mpr ⟨empty_mem_augmentedFaces K hfin, hm⟩)
  obtain ⟨τ₀, hp₀⟩ : ∃ τ₀, M.pair ∅ = some τ₀ :=
    hempty_matched.elim id fun ⟨_, hp⟩ ↦ absurd (M.covBy hp).1.not_subset (by simp)
  obtain ⟨v₀, _, hv₀_eq⟩ := PartialMatching.covBy_iff_exists_insert.mp (M.covBy hp₀)
  have hv₀_sing : insert v₀ (∅ : Finset ι) = {v₀} := rfl; rw [← hv₀_eq, hv₀_sing] at hp₀
  have hv₀_mem : ({v₀} : Finset ι) ∈ K :=
    mem_of_mem_augmentedFaces_ne_empty (M.upper_mem hp₀) (Finset.singleton_ne_empty v₀)
  let blocks := morseBlocks F M; let rank : MorseBlock ι → ℕ := fun B ↦
    (blocks.filter fun B' ↦ Relation.TransGen (BlockPrec M) B' B).card
  have hrank : ∀ {B₁ B₂}, BlockPrec M B₁ B₂ → rank B₁ < rank B₂ := fun {B₁ B₂} hprec ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun B' hB' ↦ by
      simp only [Finset.mem_filter] at hB' ⊢; exact ⟨hB'.1, hB'.2.tail hprec⟩, fun heq ↦ by
      have hmem : B₁ ∈ blocks.filter fun B' ↦ Relation.TransGen (BlockPrec M) B' _ :=
        Finset.mem_filter.mpr ⟨hprec.1, Relation.TransGen.single hprec⟩
      rw [← heq, Finset.mem_filter] at hmem; exact not_transGen_blockPrec_self hM B₁ hmem.2⟩)
  let B₀ : MorseBlock ι := .pair ∅ {v₀}
  have hB₀_mem : B₀ ∈ blocks := mem_morseBlocks_iff.mpr (Or.inr ⟨∅, {v₀}, hp₀, rfl⟩)
  let r : MorseBlock ι → MorseBlock ι → Prop := fun A B ↦ rank A ≤ rank B
  have : Std.Total r := ⟨fun _ _ ↦ Nat.le_total _ _⟩
  have : IsTrans (MorseBlock ι) r := ⟨fun _ _ _ ↦ Nat.le_trans⟩
  let rest : List (MorseBlock ι) := (blocks.erase B₀).toList.mergeSort (fun A B ↦ rank A ≤ rank B)
  have hrest_nodup : rest.Nodup := (Finset.nodup_toList _).perm (List.mergeSort_perm _ _).symm
  have hrest_sorted : rest.Pairwise r := (List.pairwise_mergeSort
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact Nat.le_trans hab hbc)
    (fun a b ↦ Bool.or_eq_true_iff.mpr ((Nat.le_total _ _).imp decide_eq_true decide_eq_true))
    _).imp fun h ↦ of_decide_eq_true h
  have hrest_mem_iff : ∀ B, B ∈ rest ↔ B ∈ blocks ∧ B ≠ B₀ := fun B ↦ by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_erase, and_comm]
  have hall_blocks : ∀ B ∈ blocks, B = B₀ ∨ B ∈ rest := fun B hB ↦
    by_cases (fun h : B = B₀ ↦ Or.inl h) (fun h ↦ Or.inr ((hrest_mem_iff B).mpr ⟨hB, h⟩))
  have hB₀_no_pred : ∀ B', ¬ BlockPrec M B' B₀ := by
    intro B' ⟨hB'mem, _, hne, α, hα, β, hβ, hαβ⟩
    simp only [B₀, MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl
    · exact Finset.not_ssubset_empty α hαβ
    · obtain rfl : α = ∅ := Finset.ssubset_singleton_iff.mp hαβ
      obtain ⟨_, _, _, huniq⟩ := exists_unique_morseBlock (empty_mem_augmentedFaces K hfin)
      exact hne ((huniq B' hB'mem hα).trans
        (huniq B₀ hB₀_mem (by simp [B₀, MorseBlock.faces])).symm)
  let isCrit : MorseBlock ι → Bool | .crit _ => true | .pair _ _ => false
  have hprefix : ∀ (pre : List (MorseBlock ι)), pre <+: rest →
      ∃ (L : _root_.PreAbstractSimplicialComplex ι) (hL : L ≤ K),
        (∀ ω, (ω = ∅ ∨ ω ∈ L) ↔ ω ∈ B₀.faces ∨ ∃ B ∈ pre, ω ∈ B.faces) ∧
        P L (pre.filter isCrit).length := by
    intro pre; induction pre using List.reverseRecOn with
    | nil =>
      intro _; refine ⟨point v₀, point_le_iff.mpr hv₀_mem, fun ω ↦ ?_, hbase v₀ hv₀_mem⟩
      simp [B₀, MorseBlock.faces, mem_point]
    | append_singleton pre B ih =>
      intro hpre; obtain ⟨L, hL, hLfaces, hPL⟩ := ih (List.IsPrefix.trans ⟨[B], rfl⟩ hpre)
      obtain ⟨suf, hsuf⟩ := hpre
      have hrest_eq : rest = pre ++ B :: suf := by simpa [List.append_assoc] using hsuf.symm
      obtain ⟨hB_mem, hB_ne_B₀⟩ := (hrest_mem_iff B).mp (hrest_eq ▸ by simp)
      have hB_notin_pre : B ∉ pre := fun hB_pre ↦
        (List.nodup_append.mp (hrest_eq ▸ hrest_nodup)).2.2 B hB_pre B (List.mem_cons_self ..) rfl
      have hB_notin_L : ∀ {ω}, ω ∈ B.faces → ω ≠ ∅ → ω ∉ L := by
        intro ω hωB _ hωL; obtain ⟨_, _, _, huniq⟩ :=
          exists_unique_morseBlock (mem_augmentedFaces_of_mem hfin (hL hωL))
        rcases (hLfaces ω).mp (Or.inr hωL) with hωB₀ | ⟨B', hB'pre, hωB'⟩
        · exact hB_ne_B₀ ((huniq B hB_mem hωB).trans (huniq B₀ hB₀_mem hωB₀).symm)
        · exact hB_notin_pre (((huniq B hB_mem hωB).trans (huniq B'
            ((hrest_mem_iff B').mp (hrest_eq ▸
              List.mem_append_left _ hB'pre)).1 hωB').symm) ▸ hB'pre)
      have hsub_of_B : ∀ {β η}, β ∈ B.faces → β ∈ K → η ⊂ β → η.Nonempty → η ∉ B.faces → η ∈ L := by
        intro β η hβB hβK hηβ hηne hηB; obtain ⟨B', hB'mem, hηB', _⟩ := exists_unique_morseBlock
          (mem_augmentedFaces_of_mem hfin ((K.isRelLowerSet_faces hβK).2 hηβ.1 hηne))
        refine ((hLfaces η).mpr ?_).resolve_left hηne.ne_empty
        rcases hall_blocks B' hB'mem with rfl | hB'rest; · exact Or.inl hηB'
        · refine Or.inr ⟨B', ?_, hηB'⟩
          have hr_lt := hrank ⟨hB'mem, hB_mem, fun h ↦ hηB (h ▸ hηB'), η, hηB', β, hβB, hηβ⟩
          refine (List.mem_append.mp (hrest_eq ▸ hB'rest)).resolve_right fun h2 ↦ ?_
          have hpw := hrest_sorted; rw [hrest_eq] at hpw
          have hle : rank B ≤ rank B' := (List.mem_cons.mp h2).elim (fun h ↦ h ▸ le_rfl)
            fun h3 ↦ (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 B' h3
          omega
      rcases mem_morseBlocks_iff.mp hB_mem with ⟨ω, hω_crit, rfl⟩ | ⟨σ, τ, hp, rfl⟩
      · have hωne : ω ≠ ∅ := fun h ↦ h0 (h ▸ hω_crit)
        have hω_nonempty : ω.Nonempty := Finset.nonempty_iff_ne_empty.mpr hωne
        have hω_mem_K := mem_of_mem_augmentedFaces_ne_empty
          (PartialMatching.criticalFaces_subset M hω_crit) hωne
        have hbdry : ∀ η, η ⊂ ω → η.Nonempty → η ∈ L := fun η hηω hηne ↦
          hsub_of_B (Finset.mem_singleton_self ω) hω_mem_K hηω hηne
            fun h ↦ hηω.ne (Finset.mem_singleton.mp h)
        refine ⟨insertFace L ω hω_nonempty hbdry, insertFace_le hω_mem_K hL, fun α ↦ ?_, ?_⟩
        · change α = ∅ ∨ (α = ω ∨ α ∈ L) ↔ _
          simp only [List.mem_append, List.mem_singleton]
          refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
          · rcases hα with rfl | rfl | h
            · exact Or.inl (by simp [B₀, MorseBlock.faces])
            · exact Or.inr ⟨.crit α, Or.inr rfl, by simp [MorseBlock.faces]⟩
            · exact ((hLfaces α).mp (Or.inr h)).imp_right
                fun ⟨B', hB'pre, hαB'⟩ ↦ ⟨B', Or.inl hB'pre, hαB'⟩
          · rcases hα with h1 | ⟨B', hB'pre | rfl, hαB'⟩
            · exact ((hLfaces α).mpr (Or.inl h1)).imp_right Or.inr
            · exact ((hLfaces α).mpr (Or.inr ⟨B', hB'pre, hαB'⟩)).imp_right Or.inr
            · simp only [MorseBlock.faces, Finset.mem_singleton] at hαB'
              exact Or.inr (Or.inl hαB')
        · simp only [List.filter_append, List.filter_cons, List.filter_nil, isCrit,
            List.length_append]
          exact hcrit L ω hω_nonempty hbdry _ hω_crit
            (hB_notin_L (Finset.mem_singleton_self ω) hωne) (insertFace_le hω_mem_K hL) hPL
      · have hσne : σ ≠ ∅ := fun hσ0 ↦ by
          subst hσ0; rw [hp₀] at hp; obtain rfl := Option.some.inj hp; exact hB_ne_B₀ rfl
        have hσ_nonempty : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hσne
        have hσ_mem_K := mem_of_mem_augmentedFaces_ne_empty (M.lower_mem hp) hσne
        have hτ_mem_K := mem_of_mem_augmentedFaces_ne_empty (M.upper_mem hp)
          (hσ_nonempty.mono (M.covBy hp).1.subset).ne_empty
        have hsub_σ : ∀ η, η ⊂ σ → η.Nonempty → η ∈ L := fun η hησ hηne ↦
          hsub_of_B (Finset.mem_insert_self σ {τ}) hσ_mem_K hησ hηne fun h ↦ by
            simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl; exacts [hησ.false, not_lt_of_gt (M.covBy hp).1 hησ]
        have hsub_τ : ∀ η, η ⊂ τ → η.Nonempty → η ≠ σ → η ∈ L := fun η hητ hηne hησ ↦
          hsub_of_B (by simp [MorseBlock.faces]) hτ_mem_K hητ hηne fun h ↦ by
            simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl; exacts [hησ rfl, hητ.false]
        have hσ_notin_L := hB_notin_L (Finset.mem_insert_self σ {τ}) hσne
        have hτ_notin_L := hB_notin_L (by simp [MorseBlock.faces])
          (hσ_nonempty.mono (M.covBy hp).1.subset).ne_empty
        have hno_sup : ∀ α ∈ L, ¬ σ ⊆ α := by
          intro α hαL hσα; have hssub : σ ⊂ α := lt_of_le_of_ne hσα (fun h ↦ hσ_notin_L (h ▸ hαL))
          obtain ⟨B', hB'mem, hαB', huniq⟩ :=
            exists_unique_morseBlock (M := M) (mem_augmentedFaces_of_mem hfin (hL hαL))
          have hne_BB' : .pair σ τ ≠ B' := fun h ↦ by
            subst h; simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hαB'
            rcases hαB' with rfl | rfl; exacts [hσ_notin_L hαL, hτ_notin_L hαL]
          have hprec : BlockPrec M (.pair σ τ) B' :=
            ⟨hB_mem, hB'mem, hne_BB', σ, Finset.mem_insert_self σ {τ}, α, hαB', hssub⟩
          rcases (hLfaces α).mp (Or.inr hαL) with hαB₀ | ⟨B'', hB''pre, hαB''⟩
          · exact hB₀_no_pred (.pair σ τ)
              (((huniq B' hB'mem hαB').trans (huniq B₀ hB₀_mem hαB₀).symm) ▸ hprec)
          · have hr_lt := hrank (((huniq B' hB'mem hαB').trans (huniq B''
              ((hrest_mem_iff B'').mp (hrest_eq ▸ List.mem_append_left _ hB''pre)).1 hαB'').symm) ▸
              hprec)
            have hpw := hrest_sorted; rw [hrest_eq] at hpw
            have hle : rank B'' ≤ rank (.pair σ τ) :=
              (List.pairwise_append.mp hpw).2.2 B'' hB''pre (.pair σ τ) (List.mem_cons_self ..)
            omega
        have hcoll := elementaryCollapsesTo_insertPair
          (hne := hσ_nonempty) (hcov := M.covBy hp) (hsub_σ := hsub_σ) (hsub_τ := hsub_τ)
          hσ_notin_L hτ_notin_L hno_sup
        have hL'K := insertPair_le
          (hne := hσ_nonempty) (hcov := M.covBy hp) (hsub_σ := hsub_σ) (hsub_τ := hsub_τ)
          hσ_mem_K hτ_mem_K hL
        refine ⟨insertPair L σ τ hσ_nonempty (M.covBy hp) hsub_σ hsub_τ, hL'K, fun α ↦ ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton]; refine ⟨?_, ?_⟩
          · rintro (rfl | hατ | hασ | hαL)
            exacts [Or.inl (by simp [B₀, MorseBlock.faces]),
              Or.inr ⟨.pair σ τ, Or.inr rfl, by simp [MorseBlock.faces, hατ]⟩,
              Or.inr ⟨.pair σ τ, Or.inr rfl, by simp [MorseBlock.faces, hασ]⟩,
              ((hLfaces α).mp (Or.inr hαL)).imp_right
                fun ⟨B', hB'pre, hαB'⟩ ↦ ⟨B', Or.inl hB'pre, hαB'⟩]
          · rintro (h1 | ⟨B', hB'pre | rfl, hαB'⟩)
            · exact ((hLfaces α).mpr (Or.inl h1)).imp_right (fun h ↦ Or.inr (Or.inr h))
            · exact ((hLfaces α).mpr (Or.inr ⟨B', hB'pre, hαB'⟩)).imp_right
                (fun h ↦ Or.inr (Or.inr h))
            · simp only [MorseBlock.faces, Finset.mem_insert, Finset.mem_singleton] at hαB'
              rcases hαB' with rfl | rfl
              exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)]
        · simp only [List.filter_append, List.filter_cons, List.filter_nil, isCrit,
            List.length_append]
          exact hpair L σ τ hσ_nonempty (M.covBy hp) hsub_σ hsub_τ _ hcoll hL'K hPL
  obtain ⟨L, hLK, hLfaces, hPL⟩ := hprefix rest (List.prefix_refl rest)
  have hL_eq_K : L = K := le_antisymm hLK fun ω hω ↦ by
    have hωne : ω ≠ ∅ := (K.isRelLowerSet_faces hω).1.ne_empty
    obtain ⟨B, hBmem, hωB, _⟩ := exists_unique_morseBlock (mem_augmentedFaces_of_mem hfin hω)
    exact ((hLfaces ω).mpr ((hall_blocks B hBmem).elim
      (fun h ↦ Or.inl (h ▸ hωB)) (fun h ↦ Or.inr ⟨B, h, hωB⟩))).resolve_left hωne
  have hcrit_len : (rest.filter isCrit).length = (M.criticalFaces F).card := by
    rw [← List.toFinset_card_of_nodup (hrest_nodup.filter isCrit)]; symm
    refine Finset.card_bij (fun (ω : Finset ι) _ ↦ MorseBlock.crit ω) (fun ω hω ↦ ?_)
      (fun _ _ _ _ h ↦ MorseBlock.crit.inj h) (fun B hB ↦ ?_)
    · rw [List.mem_toFinset, List.mem_filter, hrest_mem_iff]
      exact ⟨⟨mem_morseBlocks_iff.mpr (Or.inl ⟨ω, hω, rfl⟩), by simp⟩, rfl⟩
    · rw [List.mem_toFinset, List.mem_filter, hrest_mem_iff] at hB
      cases B with
      | crit ω =>
        rcases mem_morseBlocks_iff.mp hB.1.1 with ⟨ω', hω', h⟩ | ⟨_, _, _, h⟩
        exacts [by cases h; exact ⟨ω, hω', rfl⟩, by cases h]
      | pair _ _ => simp [isCrit] at hB
  rw [hL_eq_K, hcrit_len] at hPL; exact hPL

namespace PartialMatching.IsAcyclic

/-- **Forman–Jonsson Collapsibility Theorem**: if a finite non-void simplicial precomplex admits
an acyclic partial matching on its augmented face family with no critical faces (in particular `∅`
is matched with a vertex), then `K` collapses simplicially to a single vertex. -/
theorem collapsible_of_criticalFaces_eq_empty {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {M : PartialMatching (K.augmentedFaces hfin)}
    (hM : M.IsAcyclic) (hcrit : M.criticalFaces (K.augmentedFaces hfin) = ∅) :
    K.Collapsible :=
  exists_blockFiltration_induction hM (by simp [hcrit]) (fun L _ ↦ L.Collapsible)
    (fun v₀ _ ↦ Collapsible.point v₀)
    (fun _ _ _ _ _ _ _ _ hcoll _ hL ↦ Collapsible.of_elementaryCollapsesTo hcoll hL)
    (fun _ ω _ _ _ hω_crit _ _ _ ↦ by simp [hcrit] at hω_crit)

/-- The geometric realization of a finite simplicial precomplex admitting an acyclic partial
matching on its augmented faces with no critical faces is contractible. -/
theorem contractibleSpace_of_criticalFaces_eq_empty {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {M : PartialMatching (K.augmentedFaces hfin)}
    (hM : M.IsAcyclic) (hcrit : M.criticalFaces (K.augmentedFaces hfin) = ∅) :
    ContractibleSpace
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
        x.1.support ∈ K} :=
  (hM.collapsible_of_criticalFaces_eq_empty hcrit).contractibleSpace fun _ hx ↦
    (K.isRelLowerSet_faces hx).1

end PartialMatching.IsAcyclic
end BlockFiltration

/-! ### 4. Homotopy equivalence with a wedge of spheres -/
section HomotopyType
open CategoryTheory Limits TauCeti Topology Topology.RelCWComplex
open scoped ContinuousMap OnePoint

universe u
variable {ι : Type u} [DecidableEq ι]

private abbrev PolySpace (L : _root_.PreAbstractSimplicialComplex ι) : Type u :=
  {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ L}

omit [DecidableEq ι] in
private theorem exists_diskHomeomorphStandardSimplex {d : ℕ} {ω : Finset ι}
    (hω : ω.card = d + 1) :
    ∃ φ : TopCat.disk.{u} d ≃ₜ AbstractSimplicialComplex.StandardSimplex ω,
      ∀ z : TopCat.disk.{u} d,
        (φ z).1.support = ω ↔ z ∉ Set.range (TopCat.diskBoundaryInclusion.{u} d) := by
  classical
  let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    Classical.choice (AffineBasis.exists_affineBasis_of_finiteDimensional (by simp))
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range b)
  have hP_closed : IsClosed P := ((Set.finite_range b).isCompact_convexHull ℝ).isClosed
  obtain ⟨h, _, hclosure, hfrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (Set.range b)) ⟨_, b.centroid_mem_interior_convexHull⟩
    (isBounded_convexHull.mpr (Set.finite_range b).isBounded)
  rw [hP_closed.closure_eq] at hclosure
  let e : Fin (d + 1) ≃ ω := Fintype.equivOfCardEq (by simp [hω])
  have hsum : ∀ w : Convexity.StdSimplex ℝ ω, ∑ i : Fin (d + 1), w.weights (e i) = 1 := fun w ↦
    (Equiv.sum_comp e fun a : ω ↦ w.weights a).trans
      ((Finsupp.sum_fintype _ _ fun _ ↦ rfl).symm.trans w.total)
  let toStd : P → Convexity.StdSimplex ℝ ω := fun y ↦ {
    weights := Finsupp.equivFunOnFinite.symm fun a : ω ↦ b.coord (e.symm a) y.1
    nonneg := fun a ↦ (b.convexHull_eq_nonneg_coord.subset y.2) (e.symm a)
    total := (Finsupp.sum_fintype _ _ fun _ ↦ rfl).trans <|
      (Equiv.sum_comp e.symm (fun i ↦ b.coord i y.1)).trans (b.sum_coord_apply_eq_one y.1) }
  let fromStd : Convexity.StdSimplex ℝ ω → P := fun w ↦
    ⟨Finset.univ.affineCombination ℝ b (fun i : Fin (d + 1) ↦ w.weights (e i)),
      b.convexHull_eq_nonneg_coord.ge fun i ↦ by
        rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) (hsum w)]; exact w.nonneg (e i)⟩
  let homeoStd : P ≃ₜ Convexity.StdSimplex ℝ ω := {
    toFun := toStd, invFun := fromStd
    left_inv := fun y ↦ Subtype.ext <| by
      dsimp only [toStd, fromStd]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
        Equiv.symm_apply_apply]; exact b.affineCombination_coord_eq_self y.1
    right_inv := fun w ↦ Convexity.StdSimplex.ext <| Finsupp.ext fun a ↦ by
      simp only [toStd, fromStd, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [b.coord_apply_combination_of_mem (Finset.mem_univ _) (hsum w), Equiv.apply_symm_apply]
    continuous_toFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ω).continuous_iff.mpr
      (continuous_pi fun a ↦
        (continuous_barycentric_coord b (e.symm a)).comp continuous_subtype_val)
    continuous_invFun := by
      rw [continuous_induced_rng]
      have hlin : (Subtype.val ∘ fromStd : Convexity.StdSimplex ℝ ω → EuclideanSpace ℝ (Fin d)) =
          fun w ↦ ∑ i : Fin (d + 1), w.weights (e i) • b i :=
        funext fun w ↦ Finset.affineCombination_eq_linear_combination _ _ _ (hsum w)
      rw [hlin]; have hcoord (i : Fin (d + 1)) :=
        Convexity.StdSimplex.continuous_weights_apply ℝ (e i); fun_prop }
  have hsymm_img : h.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = P :=
    hclosure ▸ h.symm_image_image P
  let φ : TopCat.disk.{u} d ≃ₜ AbstractSimplicialComplex.StandardSimplex ω :=
    Homeomorph.ulift.trans (((Homeomorph.image h.symm (Metric.closedBall 0 1)).trans
      (Homeomorph.setCongr hsymm_img)).trans
      (homeoStd.trans (Finset.standardSimplexHomeomorph ω).symm))
  refine ⟨φ, fun z ↦ ?_⟩; let y : P := ⟨h.symm z.down.1, hsymm_img ▸ ⟨z.down.1, z.down.2, rfl⟩⟩
  have hcoord_eq (a : ω) : (φ z).1 a.1 = b.coord (e.symm a) y.1 := by
    have hw := Finset.standardSimplexHomeomorph_weights ω (φ z) a
    change (ω.standardSimplexHomeomorph
      (ω.standardSimplexHomeomorph.symm (homeoStd _))).weights a = (φ z).1 a.1 at hw
    rw [Homeomorph.apply_symm_apply] at hw; exact hw.symm
  have hsupp_iff : (φ z).1.support = ω ↔ ∀ i : Fin (d + 1), b.coord i y.1 ≠ 0 :=
    ⟨fun hsupp i ↦ by
      have hm : (e i).1 ∈ (φ z).1.support := by rw [hsupp]; exact (e i).2
      simpa [hcoord_eq (e i)] using Finsupp.mem_support_iff.mp hm,
      fun hall ↦ Finset.Subset.antisymm (AbstractSimplicialComplex.StandardSimplex.support_subset _)
        fun v hv ↦ Finsupp.mem_support_iff.mpr (by
          simpa [hcoord_eq ⟨v, hv⟩] using hall (e.symm ⟨v, hv⟩))⟩
  have hfront_iff : y.1 ∈ frontier P ↔ ∃ i : Fin (d + 1), b.coord i y.1 = 0 := by
    rw [frontier, hP_closed.closure_eq, b.interior_convexHull]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, y.2, true_and, not_forall, not_lt]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, le_antisymm hi ((b.convexHull_eq_nonneg_coord.subset y.2) i)⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, hi.le⟩⟩
  rw [hsupp_iff, ← not_exists, ← hfront_iff]
  refine ⟨fun hnf ⟨s, hs⟩ ↦ hnf ?_, fun hnot hfront ↦ hnot ⟨ULift.up ⟨z.down.1, ?_⟩, rfl⟩⟩
  · have hs' : z.down.1 = s.down.1 := congrArg (fun a : TopCat.disk.{u} d ↦ a.down.1) hs.symm
    have hmem : z.down.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := hs' ▸ s.down.2
    rw [← hfrontier] at hmem; obtain ⟨w, hw, hwz⟩ := hmem
    have hwy : w = y.1 := h.injective (hwz.trans (Homeomorph.apply_symm_apply h z.down.1).symm)
    exact hwy ▸ hw
  · dsimp only [P] at hfront
    rw [← hfrontier]; exact ⟨y.1, hfront, Homeomorph.apply_symm_apply h z.down.1⟩

omit [DecidableEq ι] in
private theorem exists_homeomorph_polySpace_insertFace {d : ℕ}
    {L : _root_.PreAbstractSimplicialComplex ι} {ω : Finset ι}
    (hne : ω.Nonempty) (hbdry : ∀ η, η ⊂ ω → η.Nonempty → η ∈ L)
    (hωL : ω ∉ L) (hωcard : ω.card = d + 1) :
    ∃ a : ∀ _ : PUnit.{u + 1}, C(TopCat.diskBoundary.{u} d, PolySpace L),
      let _ := sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d)
      Nonempty (PolySpace (insertFace L ω hne hbdry) ≃ₜ relCWAdjunctionSpace
        (Set.univ.sigma fun _ : PUnit.{u + 1} ↦ (Set.univ : Set (TopCat.disk.{u} d)))
        (sigmaDiskAttachingMap a)) := by
  obtain ⟨φ, hφ⟩ := exists_diskHomeomorphStandardSimplex hωcard
  let L' := insertFace L ω hne hbdry
  let D := TopCat.disk.{u} d
  let B := TopCat.diskBoundary.{u} d
  let iD : B ⟶ D := TopCat.diskBoundaryInclusion.{u} d
  have hfatt_mem : ∀ s : B,
      (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩
        (φ ((ConcreteCategory.hom iD) s))).1.support ∈ L := fun s ↦ by
    let φs := φ ((ConcreteCategory.hom iD) s)
    have hne_s := AbstractSimplicialComplex.support_mem ⊤
      (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ φs)
    rw [AbstractSimplicialComplex.faceInclusion_val] at hne_s ⊢
    exact hbdry _ (lt_of_le_of_ne (AbstractSimplicialComplex.StandardSimplex.support_subset φs)
      fun heq ↦ (hφ ((ConcreteCategory.hom iD) s)).mp heq ⟨s, rfl⟩) hne_s
  let fatt : C(B, PolySpace L) :=
    { toFun := fun s ↦ ⟨AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩
        (φ ((ConcreteCategory.hom iD) s)), hfatt_mem s⟩
      continuous_toFun :=
        ((AbstractSimplicialComplex.continuous_faceInclusion ⊤ ⟨ω, hne⟩).comp
          (φ.continuous.comp (ConcreteCategory.hom iD).continuous)).subtype_mk hfatt_mem }
  refine ⟨fun _ ↦ fatt, ?_⟩
  let incL : TopCat.of (PolySpace L) ⟶ TopCat.of (PolySpace L') :=
    TopCat.ofHom
      { toFun := fun x : PolySpace L ↦ (⟨x.1, Or.inr x.2⟩ : PolySpace L')
        continuous_toFun := continuous_subtype_val.subtype_mk fun x : PolySpace L ↦ Or.inr x.2 }
  have hincL : IsClosedEmbedding incL := by
    have hcl := AbstractSimplicialComplex.isClosed_setOf_support_mem (P := L) (L := ⊤)
      fun _ h ↦ Set.mem_ofPred.mpr (L.isRelLowerSet_faces h).1
    have hpre : Set.range incL = Subtype.val ⁻¹' {x : AbstractSimplicialComplex.Realization
        (⊤ : AbstractSimplicialComplex ι) | x.1.support ∈ L} :=
      Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ by cases hy; exact y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    exact {
      eq_induced := by
        have hcomp : (Subtype.val : PolySpace L' → _) ∘ ⇑(ConcreteCategory.hom incL) =
            (Subtype.val : PolySpace L → _) := rfl
        change TopologicalSpace.induced (Subtype.val : PolySpace L → _) _ =
          TopologicalSpace.induced ⇑(ConcreteCategory.hom incL)
            (TopologicalSpace.induced (Subtype.val : PolySpace L' → _) _)
        rw [← hcomp, induced_compose]
      injective := fun _ _ h ↦ Subtype.ext (congrArg (fun w : PolySpace L' ↦ w.1) h)
      isClosed_range := hpre ▸ hcl.preimage continuous_subtype_val }
  have hfω_mem : ∀ z : D,
      (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ z)).1.support ∈ L' := fun z ↦ by
    have hne_s := AbstractSimplicialComplex.support_mem ⊤
      (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ z))
    rw [AbstractSimplicialComplex.faceInclusion_val] at hne_s ⊢
    rcases eq_or_ssubset_of_subset
      (AbstractSimplicialComplex.StandardSimplex.support_subset (φ z)) with heq | hssub
    exacts [Or.inl heq, Or.inr (hbdry _ hssub hne_s)]
  let fω : C(D, PolySpace L') :=
    { toFun := fun z ↦ ⟨AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ z), hfω_mem z⟩
      continuous_toFun :=
        ((AbstractSimplicialComplex.continuous_faceInclusion ⊤ ⟨ω, hne⟩).comp
          φ.continuous).subtype_mk hfω_mem }
  let incω : D ⟶ TopCat.of (PolySpace L') := TopCat.ofHom fω
  have hincω : IsClosedEmbedding incω := fω.continuous.isClosedEmbedding fun z₁ z₂ h ↦
    φ.injective <| Subtype.ext <| by
      have hv := congrArg (fun a : PolySpace L' ↦ a.1.1) h
      simpa only [fω, ContinuousMap.coe_mk, AbstractSimplicialComplex.faceInclusion_val] using hv
  let att : B ⟶ TopCat.of (PolySpace L) := TopCat.ofHom fatt
  have hsq : IsPushout (Sigma.desc fun _ : PUnit.{u + 1} ↦ att)
      (Limits.Sigma.map fun _ : PUnit.{u + 1} ↦ iD) incL
      (Sigma.desc fun _ : PUnit.{u + 1} ↦ incω) := by
    refine IsPushout.of_isClosedEmbedding (fun _ ↦ rfl) hincL (fun _ ↦ hincω) ?_
      (fun a b h ↦ absurd (Subsingleton.elim a b) h) ?_
    · refine Set.eq_univ_of_forall fun x ↦ ?_; rcases x.2 with hωx | hLx
      · right; refine Set.mem_iUnion.mpr ⟨⟨⟩, ?_⟩
        let sx : AbstractSimplicialComplex.StandardSimplex ω :=
          ⟨x.1.1, by simpa [hωx] using AbstractSimplicialComplex.mem_convexHull_carrier ⊤ x.1⟩
        refine ⟨φ.symm sx, Subtype.ext (Subtype.ext ?_)⟩
        change (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ (φ.symm sx))).1 = x.1.1
        rw [AbstractSimplicialComplex.faceInclusion_val]
        exact congrArg Subtype.val (φ.apply_symm_apply sx)
      · exact Or.inl ⟨⟨x.1, hLx⟩, rfl⟩
    · intro _ a z haz
      have hv : a.1.1 = (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ z)).1 :=
        congrArg (fun w : PolySpace L' ↦ w.1.1) haz
      rw [AbstractSimplicialComplex.faceInclusion_val] at hv
      have hsupp : ((φ z).1 : ι →₀ ℝ).support = a.1.1.support := congrArg Finsupp.support hv.symm
      obtain ⟨s, hs⟩ := not_not.mp ((hφ z).not.mp fun heq ↦ hωL (heq ▸ hsupp ▸ a.2))
      refine ⟨s, Subtype.ext (Subtype.ext ?_), hs⟩
      change (AbstractSimplicialComplex.faceInclusion ⊤ ⟨ω, hne⟩ (φ (iD s))).1 = a.1.1
      rw [AbstractSimplicialComplex.faceInclusion_val, hs]
      exact hv.symm
  let eIso := hsq.isoPushout ≪≫
    (TauCeti.sigmaDiskAdjunctionIsoPushout (fun _ : PUnit.{u + 1} ↦ att)).symm
  exact ⟨{
    toFun := ConcreteCategory.hom eIso.hom
    invFun := ConcreteCategory.hom eIso.inv
    left_inv := ConcreteCategory.congr_hom eIso.hom_inv_id
    right_inv := ConcreteCategory.congr_hom eIso.inv_hom_id }⟩

private abbrev BasePtSpace : Type u := ULift.{u, 0} Unit

private abbrev ModelSpace (d j : ℕ) : Type u :=
  let _ := sigmaDiskRelCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d); relCWAdjunctionSpace
    (Set.univ.sigma fun _ : ULift.{u, 0} (Fin j) ↦ (Set.univ : Set (TopCat.disk.{u} d)))
    (sigmaDiskAttachingMap fun _ : ULift.{u, 0} (Fin j) ↦
      ContinuousMap.const (TopCat.diskBoundary.{u} d) (ULift.up () : BasePtSpace.{u}))

private def modelBasePt (d j : ℕ) : ModelSpace.{u} d j :=
  let _ := sigmaDiskRelCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d)
  (ConcreteCategory.hom (pushout.inr
    (relCWBaseInclusion
      (Set.univ.sigma fun _ : ULift.{u, 0} (Fin j) ↦ (Set.univ : Set (TopCat.disk.{u} d))))
    (TopCat.ofHom (sigmaDiskAttachingMap fun _ : ULift.{u, 0} (Fin j) ↦
      ContinuousMap.const (TopCat.diskBoundary.{u} d) (ULift.up () : BasePtSpace.{u})))))
    (ULift.up ())

private lemma basePt_mem_skeletonLT_succ (m : ℕ) :
    (ULift.up () : BasePtSpace.{u}) ∈
      (skeletonLT (Set.univ : Set BasePtSpace.{u}) (m + 1) : Set BasePtSpace.{u}) := by
  obtain ⟨n, c, hc⟩ : ∃ n, ∃ c : cell (Set.univ : Set BasePtSpace.{u}) n,
      ULift.up () ∈ openCell n c := by
    simpa using (CWComplex.iUnion_openCell_eq_complex
      (C := (Set.univ : Set BasePtSpace.{u}))).symm.subset (Set.mem_univ (ULift.up ()))
  cases n with
  | zero =>
    exact CWComplex.mem_skeletonLT_iff.mpr ⟨0, by exact_mod_cast Nat.zero_lt_succ m, c, hc⟩
  | succ r => exact ((isEmpty_cell_univ_succ r).false c).elim

private theorem eq_modelBasePt_of_mem_skeletonLT (d j : ℕ) :
    let hb : ∀ (_ : ULift.{u, 0} (Fin j)) (x : TopCat.diskBoundary.{u} d),
        ContinuousMap.const _ (ULift.up () : BasePtSpace.{u}) x ∈
          (skeletonLT (Set.univ : Set BasePtSpace.{u}) d : Set BasePtSpace.{u}) :=
      fun _ x ↦ by
        cases d with
        | zero => exact (IsEmpty.false x).elim
        | succ m => exact basePt_mem_skeletonLT_succ m
    let _ := sigmaDiskRelCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d)
    let _ := sigmaDiskAdjunctionCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d)
      (fun _ : ULift.{u, 0} (Fin j) ↦ ContinuousMap.const _ (ULift.up () : BasePtSpace.{u})) hb
    ∀ {y : ModelSpace.{u} d j},
      y ∈ (skeletonLT (Set.univ : Set (ModelSpace.{u} d j)) d : Set (ModelSpace.{u} d j)) →
      y = modelBasePt d j := by
  intro hb _ _
  cases d with
  | zero =>
    intro y hy
    exact ((@zeroSkeletonPreviousIsEmpty (ModelSpace.{u} 0 j) _ _
      (Set.univ : Set (ModelSpace.{u} 0 j)) _).false ⟨y, hy⟩).elim
  | succ m =>
    intro y hy
    obtain ⟨l, hl, c, hc⟩ := CWComplex.mem_skeletonLT_iff.mp hy
    have hl' : l < m + 1 := WithTop.coe_lt_coe.mp hl
    rcases hcell : (sigmaDiskAdjunctionCWComplexCellEquiv
      (fun _ : ULift.{u, 0} (Fin j) ↦ m + 1)
      (fun _ : ULift.{u, 0} (Fin j) ↦ ContinuousMap.const _ (ULift.up () : BasePtSpace.{u}))
      hb l) c with c₀ | ⟨_, hdim⟩
    · cases l with
      | zero =>
        rw [CWComplex.openCell_zero_eq_singleton (j := c)] at hc
        have heq : c = (sigmaDiskAdjunctionCWComplexCellEquiv
            (fun _ : ULift.{u, 0} (Fin j) ↦ m + 1)
            (fun _ : ULift.{u, 0} (Fin j) ↦ ContinuousMap.const _ (ULift.up () : BasePtSpace.{u}))
            hb 0).symm (Sum.inl c₀) :=
          hcell ▸ ((sigmaDiskAdjunctionCWComplexCellEquiv
            (fun _ : ULift.{u, 0} (Fin j) ↦ m + 1)
            (fun _ : ULift.{u, 0} (Fin j) ↦ ContinuousMap.const _ (ULift.up () : BasePtSpace.{u}))
            hb 0).symm_apply_apply c).symm
        rw [hc, heq, sigmaDiskAdjunctionCWComplex_map_inl]
        exact congrArg _ (Subsingleton.elim (α := BasePtSpace.{u}) _ _)
      | succ r => exact ((isEmpty_cell_univ_succ r).false c₀).elim
    · omega

private theorem nonempty_modelSpace_attach_homeomorph (d j : ℕ) :
    let _ := sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d); Nonempty
      (relCWAdjunctionSpace
        (Set.univ.sigma fun _ : PUnit.{u + 1} ↦ (Set.univ : Set (TopCat.disk.{u} d)))
        (sigmaDiskAttachingMap fun _ : PUnit.{u + 1} ↦
          ContinuousMap.const (TopCat.diskBoundary.{u} d) (modelBasePt.{u} d j)) ≃ₜ
        ModelSpace.{u} d (j + 1)) := by
  let B := TopCat.diskBoundary.{u} d
  let D := TopCat.disk.{u} d
  let iD : B ⟶ D := TopCat.diskBoundaryInclusion.{u} d
  let aPt (α : Type u) : α → (B ⟶ TopCat.of BasePtSpace.{u}) :=
    fun _ ↦ TopCat.ofHom (ContinuousMap.const B (ULift.up ()))
  let a1 : PUnit.{u + 1} → (B ⟶ TopCat.of (ModelSpace.{u} d j)) :=
    fun _ ↦ TopCat.ofHom (ContinuousMap.const B (modelBasePt.{u} d j))
  let ej := TauCeti.sigmaDiskAdjunctionIsoPushout (aPt (ULift.{u, 0} (Fin j)))
  let ej1 := TauCeti.sigmaDiskAdjunctionIsoPushout (aPt (ULift.{u, 0} (Fin (j + 1))))
  let elhs := TauCeti.sigmaDiskAdjunctionIsoPushout a1
  let fPj := Sigma.desc (aPt (ULift.{u, 0} (Fin j)))
  let gPj := Limits.Sigma.map fun _ : ULift.{u, 0} (Fin j) ↦ iD
  let Pj := pushout fPj gPj
  let fPj1 := Sigma.desc (aPt (ULift.{u, 0} (Fin (j + 1))))
  let gPj1 := Limits.Sigma.map fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ iD
  let Pj1 := pushout fPj1 gPj1
  let fQ := Sigma.desc a1
  let gQ := Limits.Sigma.map fun _ : PUnit.{u + 1} ↦ iD
  let Q := pushout fQ gQ
  let inlPj : TopCat.of BasePtSpace.{u} ⟶ Pj := pushout.inl fPj gPj
  let inrPj : (∐ fun _ : ULift.{u, 0} (Fin j) ↦ D) ⟶ Pj := pushout.inr fPj gPj
  let inlPj1 : TopCat.of BasePtSpace.{u} ⟶ Pj1 := pushout.inl fPj1 gPj1
  let inrPj1 : (∐ fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ D) ⟶ Pj1 := pushout.inr fPj1 gPj1
  let inlQ : TopCat.of (ModelSpace.{u} d j) ⟶ Q := pushout.inl fQ gQ
  let inrQ : (∐ fun _ : PUnit.{u + 1} ↦ D) ⟶ Q := pushout.inr fQ gQ
  have hej_pt : ej.hom (modelBasePt.{u} d j) =
      (ConcreteCategory.hom inlPj) (ULift.up ()) :=
    ConcreteCategory.congr_hom
      (TauCeti.inr_sigmaDiskAdjunctionIsoPushout_hom (aPt (ULift.{u, 0} (Fin j)))) (ULift.up ())
  let ejInv : Pj ⟶ TopCat.of (ModelSpace.{u} d j) := ej.inv
  let fM : Pj ⟶ Pj1 := pushout.desc inlPj1
    (Sigma.desc fun i : ULift.{u, 0} (Fin j) ↦
      Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ D) (ULift.up i.down.castSucc) ≫ inrPj1)
    (Sigma.hom_ext _ _ fun i ↦ by
      rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      have hc := Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ B) (ULift.up i.down.castSucc) ≫=
        (pushout.condition (f := fPj1) (g := gPj1))
      rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hc
      exact hc)
  let f : Q ⟶ Pj1 := pushout.desc (ej.hom ≫ fM)
    (Sigma.desc fun _ : PUnit.{u + 1} ↦
      Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ D) (ULift.up (Fin.last j)) ≫ inrPj1)
    (Sigma.hom_ext _ _ fun x ↦ by
      rw [Subsingleton.elim x PUnit.unit, Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc,
        Sigma.ι_comp_desc]
      ext s
      have hlhs : (ConcreteCategory.hom
          ((a1 PUnit.unit : B ⟶ TopCat.of (ModelSpace.{u} d j)) ≫ ej.hom ≫ fM)) s =
          (ConcreteCategory.hom inlPj1) (ULift.up ()) := by
        dsimp only [a1]
        change fM (ej.hom (modelBasePt.{u} d j)) = _
        rw [hej_pt]; dsimp only [fM]
        exact ConcreteCategory.congr_hom
          (pushout.inl_desc (f := fPj) (g := gPj) inlPj1 _ _) (ULift.up ())
      have hc := ConcreteCategory.congr_hom
        (Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ B) (ULift.up (Fin.last j)) ≫=
          (pushout.condition (f := fPj1) (g := gPj1))) s
      rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hc
      exact hlhs.trans hc)
  let g : Pj1 ⟶ Q := pushout.desc (inlPj ≫ ejInv ≫ inlQ)
    (Sigma.desc fun k : ULift.{u, 0} (Fin (j + 1)) ↦ Fin.lastCases
      (Sigma.ι (fun _ : PUnit.{u + 1} ↦ D) PUnit.unit ≫ inrQ)
      (fun i ↦ Sigma.ι (fun _ : ULift.{u, 0} (Fin j) ↦ D) (ULift.up i) ≫
        inrPj ≫ ejInv ≫ inlQ) k.down)
    (Sigma.hom_ext _ _ fun ⟨k⟩ ↦ by
      rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        ext s
        have hpt : ejInv ((ConcreteCategory.hom inlPj) (ULift.up ())) = modelBasePt.{u} d j :=
          hej_pt ▸ ConcreteCategory.congr_hom ej.hom_inv_id _
        have hlhs : (ConcreteCategory.hom
            ((aPt (ULift.{u, 0} (Fin (j + 1))) (ULift.up (Fin.last j)) :
                B ⟶ TopCat.of BasePtSpace.{u}) ≫ inlPj ≫ ejInv ≫ inlQ)) s =
            (ConcreteCategory.hom inlQ) (modelBasePt.{u} d j) := by
          change (ConcreteCategory.hom inlQ)
            (ejInv ((ConcreteCategory.hom inlPj) (ULift.up ()))) = _
          rw [hpt]
        have hc := ConcreteCategory.congr_hom
          (Sigma.ι (fun _ : PUnit.{u + 1} ↦ B) PUnit.unit ≫=
            (pushout.condition (f := fQ) (g := gQ))) s
        rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hc
        exact hlhs.trans hc
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        have ha_eq : aPt (ULift.{u, 0} (Fin (j + 1))) (ULift.up i.castSucc) =
            aPt (ULift.{u, 0} (Fin j)) (ULift.up i) := rfl
        have hc := Sigma.ι (fun _ : ULift.{u, 0} (Fin j) ↦ B) (ULift.up i) ≫=
          (pushout.condition (f := fPj) (g := gPj))
        rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hc
        rw [ha_eq, ← Category.assoc (aPt (ULift.{u, 0} (Fin j)) (ULift.up i)) inlPj,
          ← Category.assoc iD (Sigma.ι (fun _ : ULift.{u, 0} (Fin j) ↦ D) (ULift.up i)), hc]
        simp only [inrPj, Category.assoc])
  have hfMg : fM ≫ g = ejInv ≫ inlQ := pushout.hom_ext
    (by dsimp only [fM, g, inlPj, inlPj1, inlQ]; simp)
    (Sigma.hom_ext _ _ fun i ↦ by
      dsimp only [fM, g, inrPj, inrPj1, inlQ]; simp [Category.assoc])
  have hfg : f ≫ g = 𝟙 Q := pushout.hom_ext
    (by dsimp only [f, inlQ]
        rw [← Category.assoc (pushout.inl fQ gQ), pushout.inl_desc, Category.assoc, hfMg,
          ← Category.assoc ej.hom ejInv inlQ, ej.hom_inv_id, Category.id_comp, Category.comp_id])
    (Sigma.hom_ext _ _ fun x ↦ by
      rw [Subsingleton.elim x PUnit.unit]
      dsimp only [f, g, inrPj1, inrQ]
      rw [← Category.assoc (pushout.inr fQ gQ), pushout.inr_desc, Sigma.ι_comp_desc_assoc,
        Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc, Fin.lastCases_last,
        Category.comp_id])
  have h_inl_f : inlQ ≫ f = ej.hom ≫ fM := pushout.inl_desc _ _ _
  have h_inr_f : Sigma.ι (fun _ : PUnit.{u + 1} ↦ D) PUnit.unit ≫ inrQ ≫ f =
      Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ D) (ULift.up (Fin.last j)) ≫ inrPj1 := by
    rw [pushout.inr_desc, Sigma.ι_comp_desc]
  have h_inl_fM : inlPj ≫ fM = inlPj1 := pushout.inl_desc _ _ _
  have h_inr_fM (i) : Sigma.ι (fun _ : ULift.{u, 0} (Fin j) ↦ D) i ≫ inrPj ≫ fM =
      Sigma.ι (fun _ : ULift.{u, 0} (Fin (j + 1)) ↦ D) (ULift.up i.down.castSucc) ≫ inrPj1 := by
    rw [pushout.inr_desc, Sigma.ι_comp_desc]
  have hgf : g ≫ f = 𝟙 Pj1 := by
    refine pushout.hom_ext
      (by dsimp only [g, inlPj1]
          rw [← Category.assoc (pushout.inl fPj1 gPj1), pushout.inl_desc, Category.assoc,
            Category.assoc, h_inl_f, ← Category.assoc ejInv ej.hom fM, ej.inv_hom_id,
            Category.id_comp, h_inl_fM, Category.comp_id])
      (Sigma.hom_ext _ _ fun ⟨k⟩ ↦ ?_)
    induction k using Fin.lastCases with
    | last =>
      dsimp only [g, inrPj1]
      rw [← Category.assoc (pushout.inr fPj1 gPj1), pushout.inr_desc, Sigma.ι_comp_desc_assoc,
        Fin.lastCases_last, Category.assoc, h_inr_f, Category.comp_id]
    | cast i =>
      dsimp only [g, inrPj1]
      rw [← Category.assoc (pushout.inr fPj1 gPj1), pushout.inr_desc, Sigma.ι_comp_desc_assoc,
        Fin.lastCases_castSucc, Category.assoc, Category.assoc, Category.assoc, h_inl_f,
        ← Category.assoc ejInv ej.hom fM, ej.inv_hom_id, Category.id_comp, h_inr_fM,
        Category.comp_id]
  let eMid : Q ≅ Pj1 := { hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }
  let eAll := elhs ≪≫ eMid ≪≫ ej1.symm
  exact ⟨{
    toFun := ConcreteCategory.hom eAll.hom
    invFun := ConcreteCategory.hom eAll.inv
    left_inv := ConcreteCategory.congr_hom eAll.hom_inv_id
    right_inv := ConcreteCategory.congr_hom eAll.inv_hom_id }⟩

private abbrev SphereU (d : ℕ) : Type u :=
  Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u, 0} (Fin (d + 1)))) 1

private def spherePoleU (d : ℕ) : SphereU.{u} d :=
  ⟨TauCeti.spherePole.{u} (n := d) (ι := ULift.{u, 0} (Fin (d + 1))) (by simp),
    TauCeti.spherePole_mem_sphere (n := d) (ι := ULift.{u, 0} (Fin (d + 1))) (by simp)⟩

private lemma sphere_unique_eq_or_neg {α : Type*} [Unique α]
    (p y : Metric.sphere (0 : EuclideanSpace ℝ α) 1) :
    y = p ∨ y = ⟨-p.1, by simp [mem_sphere_zero_iff_norm.mp p.2]⟩ := by
  have hp : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hp0 : p.1 default ≠ 0 := fun h0 ↦ by
    have hv0 : p.1 = 0 := PiLp.ext fun i ↦ Unique.eq_default i ▸ h0; simp [hv0] at hp
  have hy' : y.1 = (y.1 default / p.1 default) • p.1 := PiLp.ext fun i ↦ by
    rw [Unique.eq_default i]; simp [div_mul_cancel₀ _ hp0]
  have hnorm : |y.1 default / p.1 default| = 1 := by
    have := congrArg norm hy'
    rwa [norm_smul, Real.norm_eq_abs, hp, mul_one, mem_sphere_zero_iff_norm.mp y.2, eq_comm] at this
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with h1 | hm1
  exacts [Or.inl (Subtype.ext (hy'.trans (by rw [h1, one_smul]))),
    Or.inr (Subtype.ext (hy'.trans (by rw [hm1, neg_one_smul])))]

private lemma sphere_unique_ne_neg {α : Type*} [Unique α]
    (p : Metric.sphere (0 : EuclideanSpace ℝ α) 1) :
    (⟨-p.1, by simp [mem_sphere_zero_iff_norm.mp p.2]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ α) 1) ≠ p := fun h ↦ by
  have hn := congrArg norm (add_eq_zero_iff_neg_eq.mpr (congrArg Subtype.val h))
  rw [← two_smul ℝ, norm_smul, Real.norm_ofNat, mem_sphere_zero_iff_norm.mp p.2, norm_zero] at hn
  norm_num at hn

private lemma onePointEquivSphere_succ_infty_eq_spherePole {α : Type*} [Fintype α] (m : ℕ)
    (h : Fintype.card α = m + 1 + 1) :
    onePointEquivSphereOfFinrankEq (V := Fin (m + 1) → ℝ) (ι := α) (by simp [h]) ∞ =
      ⟨TauCeti.spherePole h, TauCeti.spherePole_mem_sphere h⟩ := by
  apply Subtype.ext
  let x₀ : Fin (m + 1) → ℝ := fun _ ↦ 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, pi_norm_const]
  have h1 := TauCeti.sphereTopCellMap_apply_of_norm_eq_one h hx₀
  rw [TauCeti.sphereTopCellMap_apply,
    TauCeti.unitBallToOnePoint_apply_of_one_le_norm hx₀.ge] at h1
  exact h1

private def diskToSphereData (d : ℕ) :
    {diskToS : C(TopCat.disk.{u} d, SphereU.{u} d) //
      (∀ s : TopCat.diskBoundary.{u} d,
        diskToS (TopCat.diskBoundaryInclusion.{u} d s) = spherePoleU.{u} d) ∧
      (∀ {z₁ z₂ : TopCat.disk.{u} d},
        z₁ ∉ Set.range (TopCat.diskBoundaryInclusion.{u} d) →
          diskToS z₁ = diskToS z₂ → z₁ = z₂) ∧
      (∀ y : SphereU.{u} d, y ≠ spherePoleU.{u} d → ∃ z : TopCat.disk.{u} d, diskToS z = y) ∧
      (∀ z : TopCat.disk.{u} d,
        z ∉ Set.range (TopCat.diskBoundaryInclusion.{u} d) → diskToS z ≠ spherePoleU.{u} d)} := by
  cases d with
  | zero =>
    let : Unique (ULift.{u, 0} (Fin 1)) :=
      { default := ULift.up 0, uniq := fun x ↦ ULift.ext (Fin.ext (by omega)) }
    let p₀ : SphereU.{u} 0 := spherePoleU.{u} 0
    let q₀ : SphereU.{u} 0 := ⟨-p₀.1, by simp [mem_sphere_zero_iff_norm.mp p₀.2]⟩
    refine ⟨ContinuousMap.const _ q₀,
      fun s ↦ (IsEmpty.false s).elim,
      fun {z₁ z₂} _ _ ↦ ULift.ext (Subtype.ext (PiLp.ext fun i ↦ Fin.elim0 i)),
      fun y hy ↦ ⟨TauCeti.diskCenter.{u} 0, ?_⟩,
      fun _ _ ↦ sphere_unique_ne_neg p₀⟩
    rcases sphere_unique_eq_or_neg p₀ y with rfl | rfl
    · exact (hy rfl).elim
    · rfl
  | succ m =>
    let p₀ : SphereU.{u} (m + 1) := spherePoleU.{u} (m + 1)
    let eS : OnePoint (Fin (m + 1) → ℝ) ≃ₜ SphereU.{u} (m + 1) :=
      onePointEquivSphereOfFinrankEq (V := Fin (m + 1) → ℝ)
        (ι := ULift.{u, 0} (Fin (m + 1 + 1))) (by simp)
    let f : C(TopCat.disk.{u} (m + 1), SphereU.{u} (m + 1)) :=
      { toFun := fun z ↦
          eS (TauCeti.unitBallToOnePoint (TauCeti.diskHomeomorphClosedBall (m + 1) z :
            Fin (m + 1) → ℝ))
        continuous_toFun := eS.continuous.comp (TauCeti.continuous_unitBallToOnePoint.comp
          (continuous_subtype_val.comp (TauCeti.diskHomeomorphClosedBall (m + 1)).continuous)) }
    have hS_inf : eS ∞ = spherePoleU.{u} (m + 1) :=
      onePointEquivSphere_succ_infty_eq_spherePole m (α := ULift.{u, 0} (Fin (m + 1 + 1))) (by simp)
    refine ⟨f, fun s ↦ ?_, fun {z₁ z₂} hz₁ heq ↦ ?_, fun y hy ↦ ?_, fun z hz h ↦ ?_⟩
    · have h1 := (TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff _).mpr ⟨s, rfl⟩
      simp only [f, ContinuousMap.coe_mk,
        TauCeti.unitBallToOnePoint_apply_of_one_le_norm h1.ge, hS_inf]
    · have hx₁ := (TauCeti.diskHomeomorphClosedBall_mem_ball_iff z₁).mpr hz₁
      have h12 := eS.injective heq
      have hne_inf : TauCeti.unitBallToOnePoint
          (TauCeti.diskHomeomorphClosedBall (m + 1) z₂ : Fin (m + 1) → ℝ) ≠ ∞ := by
        rw [← h12, TauCeti.unitBallToOnePoint_apply_of_norm_lt (mem_ball_zero_iff.mp hx₁)]
        exact OnePoint.coe_ne_infty _
      have hx₂ : (TauCeti.diskHomeomorphClosedBall (m + 1) z₂ : Fin (m + 1) → ℝ) ∈
          Metric.ball 0 1 :=
        mem_ball_zero_iff.mpr
          (not_le.mp (mt TauCeti.unitBallToOnePoint_apply_of_one_le_norm hne_inf))
      have hval := congrArg TauCeti.unitBallToOnePoint.symm h12
      rw [TauCeti.unitBallToOnePoint.left_inv (by rwa [TauCeti.unitBallToOnePoint_source]),
        TauCeti.unitBallToOnePoint.left_inv (by rwa [TauCeti.unitBallToOnePoint_source])] at hval
      exact (TauCeti.diskHomeomorphClosedBall (m + 1)).injective (Subtype.ext hval)
    · have hy' : eS.symm y ∈ (TauCeti.unitBallToOnePoint (E := Fin (m + 1) → ℝ)).target := by
        rw [TauCeti.unitBallToOnePoint_target, Set.mem_compl_singleton_iff]
        intro h; exact hy (eS.symm.injective (h.trans (by rw [← hS_inf, eS.symm_apply_apply])))
      have hy_ball : TauCeti.unitBallToOnePoint.symm (eS.symm y) ∈
          Metric.ball (0 : Fin (m + 1) → ℝ) 1 := by
        rw [← TauCeti.unitBallToOnePoint_source (E := Fin (m + 1) → ℝ)]
        exact TauCeti.unitBallToOnePoint.map_target hy'
      refine ⟨(TauCeti.diskHomeomorphClosedBall (m + 1)).symm
        ⟨_, Metric.ball_subset_closedBall hy_ball⟩, ?_⟩
      simp only [f, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
      rw [TauCeti.unitBallToOnePoint.right_inv hy', eS.apply_symm_apply]
    · have hinf : TauCeti.unitBallToOnePoint
          (TauCeti.diskHomeomorphClosedBall (m + 1) z : Fin (m + 1) → ℝ) = ∞ :=
        eS.injective (h.trans hS_inf.symm)
      rw [TauCeti.unitBallToOnePoint_apply_of_norm_lt
        (mem_ball_zero_iff.mp ((TauCeti.diskHomeomorphClosedBall_mem_ball_iff z).mpr hz))] at hinf
      exact OnePoint.coe_ne_infty _ hinf

omit [DecidableEq ι] in
private def modelSpaceHomeomorphWedgeSum (d k : ℕ) :
    ModelSpace.{u} d k ≃ₜ WedgeSum (fun _ : ULift.{u, 0} (Fin k) ↦ spherePoleU.{u} d) := by
  let S := SphereU.{u} d
  let p₀ : S := spherePoleU.{u} d
  let W := WedgeSum (fun _ : ULift.{u, 0} (Fin k) ↦ p₀)
  let diskToS : C(TopCat.disk.{u} d, S) := (diskToSphereData.{u} d).1
  have hdisk_bdry := (diskToSphereData.{u} d).2.1
  have hdisk_inj : ∀ {z₁ z₂ : TopCat.disk.{u} d},
      z₁ ∉ Set.range (TopCat.diskBoundaryInclusion.{u} d) →
        diskToS z₁ = diskToS z₂ → z₁ = z₂ := (diskToSphereData.{u} d).2.2.1
  have hdisk_surj := (diskToSphereData.{u} d).2.2.2.1
  have hnot_pole := (diskToSphereData.{u} d).2.2.2.2
  let ak : ULift.{u, 0} (Fin k) → (TopCat.diskBoundary.{u} d ⟶ TopCat.of BasePtSpace.{u}) :=
    fun _ ↦ TopCat.ofHom (ContinuousMap.const _ (ULift.up ()))
  let ek := TauCeti.sigmaDiskAdjunctionIsoPushout ak
  let wf : ULift.{u, 0} (Fin k) → S := fun _ ↦ p₀
  let inlPk := pushout.inl (Sigma.desc ak)
    (Limits.Sigma.map fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.diskBoundaryInclusion.{u} d)
  let inrPk := pushout.inr (Sigma.desc ak)
    (Limits.Sigma.map fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.diskBoundaryInclusion.{u} d)
  let mor : pushout (Sigma.desc ak)
      (Limits.Sigma.map fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.diskBoundaryInclusion.{u} d) ⟶
      TopCat.of W :=
    pushout.desc
      (TopCat.ofHom (ContinuousMap.const BasePtSpace.{u} (WedgeSum.base wf)))
      (Sigma.desc fun i : ULift.{u, 0} (Fin k) ↦
        TopCat.ofHom diskToS ≫ TopCat.ofHom (WedgeSum.incl wf i))
      (Limits.Sigma.hom_ext _ _ fun i ↦ TopCat.hom_ext (ContinuousMap.ext fun s ↦ by
        rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
        simp only [ConcreteCategory.comp_apply, ak]
        exact (WedgeSum.incl_apply_self (x := wf) i).symm.trans
          (congrArg (WedgeSum.incl wf i) (hdisk_bdry s).symm)))
  let toW : C(ModelSpace.{u} d k, W) := (ek.hom ≫ mor).hom
  have hcov := TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma
    (IsPushout.of_hasPushout (Sigma.desc ak)
      (Limits.Sigma.map fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.diskBoundaryInclusion.{u} d))
  have hcomp_Pk : CompactSpace _ := isCompact_univ_iff.mp (by
    have hdisk_comp : CompactSpace (TopCat.disk.{u} d) := Homeomorph.ulift.symm.compactSpace
    rw [← hcov]
    refine (isCompact_range (ConcreteCategory.hom inlPk).continuous).union ?_
    refine isCompact_iUnion fun i ↦ ?_
    let fi := Limits.Sigma.ι (fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.disk.{u} d) i ≫ inrPk
    exact isCompact_range (ConcreteCategory.hom fi).continuous)
  have hcomp_M : CompactSpace (ModelSpace.{u} d k) := { isCompact_univ := (by
    have himg : (ConcreteCategory.hom ek.symm.hom) '' Set.univ =
        (Set.univ : Set (ModelSpace.{u} d k)) :=
      Set.eq_univ_of_forall fun x ↦
        ⟨ek.hom x, Set.mem_univ _, ConcreteCategory.congr_hom ek.hom_inv_id x⟩
    rw [← himg]; exact isCompact_univ.image (ConcreteCategory.hom ek.symm.hom).continuous) }
  have hrep : ∀ x : ModelSpace.{u} d k, x = modelBasePt.{u} d k ∨
      ∃ (i : ULift.{u, 0} (Fin k)) (z : TopCat.disk.{u} d),
        z ∉ Set.range (TopCat.diskBoundaryInclusion.{u} d) ∧
        ek.hom x = inrPk ((ConcreteCategory.hom
          (Limits.Sigma.ι (fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.disk.{u} d) i)) z) := by
    intro x; have hmem : ek.hom x ∈ Set.range inlPk ∪
        ⋃ i : ULift.{u, 0} (Fin k), Set.range
          (Limits.Sigma.ι (fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.disk.{u} d) i ≫ inrPk) := by
      rw [hcov]; trivial
    rcases hmem with ⟨u, hu⟩ | hdisk_mem
    · left; obtain rfl : u = ULift.up () := Subsingleton.elim _ _
      have heq : (ConcreteCategory.hom ek.hom) x =
          (ConcreteCategory.hom ek.hom) (modelBasePt.{u} d k) :=
        hu.symm.trans (ConcreteCategory.congr_hom
          (TauCeti.inr_sigmaDiskAdjunctionIsoPushout_hom ak) (ULift.up ())).symm
      exact (ConcreteCategory.congr_hom ek.hom_inv_id x).symm.trans
        ((congrArg (ConcreteCategory.hom ek.inv) heq).trans
          (ConcreteCategory.congr_hom ek.hom_inv_id (modelBasePt.{u} d k)))
    · obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hdisk_mem
      by_cases hzb : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} d)
      · left; obtain ⟨s, rfl⟩ := hzb
        have hcond := ConcreteCategory.congr_hom (Sigma.ι _ i ≫= (pushout.condition
          (f := Sigma.desc ak) (g := Limits.Sigma.map fun _ : ULift.{u, 0} (Fin k) ↦
            TopCat.diskBoundaryInclusion.{u} d))) s
        simp only [Limits.Sigma.ι_map_assoc, ConcreteCategory.comp_apply, ak] at hcond
        have heq : (ConcreteCategory.hom ek.hom) x =
            (ConcreteCategory.hom ek.hom) (modelBasePt.{u} d k) :=
          hz.symm.trans (hcond.symm.trans (ConcreteCategory.congr_hom
            (TauCeti.inr_sigmaDiskAdjunctionIsoPushout_hom ak) (ULift.up ())).symm)
        exact (ConcreteCategory.congr_hom ek.hom_inv_id x).symm.trans
          ((congrArg (ConcreteCategory.hom ek.inv) heq).trans
            (ConcreteCategory.congr_hom ek.hom_inv_id (modelBasePt.{u} d k)))
      · exact Or.inr ⟨i, z, hzb, hz.symm⟩
  have htoW_base : toW (modelBasePt.{u} d k) = WedgeSum.base wf := by
    have heq : (ConcreteCategory.hom ek.hom) (modelBasePt.{u} d k) =
        (ConcreteCategory.hom inlPk) (ULift.up ()) := by
      dsimp only [modelBasePt, ek, ak, TopCat.hom_ofHom]
      exact ConcreteCategory.congr_hom
        (TauCeti.inr_sigmaDiskAdjunctionIsoPushout_hom (fun _ : ULift.{u, 0} (Fin k) ↦
          TopCat.ofHom (ContinuousMap.const (TopCat.diskBoundary.{u} d)
            (ULift.up () : BasePtSpace.{u})))) (ULift.up ())
    change (ConcreteCategory.hom mor) ((ConcreteCategory.hom ek.hom) (modelBasePt.{u} d k)) =
      WedgeSum.base wf
    rw [heq]; simp [mor, inlPk]
  have htoW_disk : ∀ (i : ULift.{u, 0} (Fin k)) (z : TopCat.disk.{u} d),
      mor (inrPk ((ConcreteCategory.hom
        (Limits.Sigma.ι (fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.disk.{u} d) i)) z)) =
        WedgeSum.incl wf i (diskToS z) := fun _ _ ↦ by
    simp [mor, inrPk]; rfl
  refine Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toW ⟨fun x₁ x₂ h12 ↦ ?_, fun w ↦ ?_⟩) toW.continuous
  · rcases hrep x₁ with rfl | ⟨i₁, z₁, hz₁, hx₁⟩ <;> rcases hrep x₂ with rfl | ⟨i₂, z₂, hz₂, hx₂⟩
    · rfl
    · exfalso; refine hnot_pole z₂ hz₂ ((WedgeSum.incl_eq_base_iff (x := wf) (i := i₂)).mp ?_)
      rw [← htoW_disk i₂ z₂, ← hx₂, ← htoW_base]; exact h12.symm
    · exfalso; refine hnot_pole z₁ hz₁ ((WedgeSum.incl_eq_base_iff (x := wf) (i := i₁)).mp ?_)
      rw [← htoW_disk i₁ z₁, ← hx₁, ← htoW_base]; exact h12
    · have hw : WedgeSum.incl wf i₁ (diskToS z₁) =
          WedgeSum.incl wf i₂ (diskToS z₂) := by
        have h1 : toW x₁ = WedgeSum.incl wf i₁ (diskToS z₁) := by
          change mor (ek.hom x₁) = _; rw [hx₁, htoW_disk]
        have h2 : toW x₂ = WedgeSum.incl wf i₂ (diskToS z₂) := by
          change mor (ek.hom x₂) = _; rw [hx₂, htoW_disk]
        rwa [← h1, ← h2]
      rcases (WedgeSum.incl_eq_incl_iff).mp hw with ⟨hd₁, _⟩ | hpair
      · exact (hnot_pole z₁ hz₁ hd₁).elim
      · obtain ⟨rfl, hdz⟩ := Sigma.mk.inj hpair
        obtain rfl := hdisk_inj hz₁ (eq_of_heq hdz)
        exact (ConcreteCategory.congr_hom ek.hom_inv_id x₁).symm.trans
          ((congrArg (ConcreteCategory.hom ek.inv) (hx₁.trans hx₂.symm)).trans
            (ConcreteCategory.congr_hom ek.hom_inv_id x₂))
  · induction w using WedgeSum.ind with
    | base => exact ⟨modelBasePt.{u} d k, htoW_base⟩
    | incl i y =>
      by_cases hyp : y = p₀
      · subst hyp
        exact ⟨modelBasePt.{u} d k, htoW_base.trans (WedgeSum.incl_apply_self (x := wf) i).symm⟩
      · obtain ⟨z, rfl⟩ := hdisk_surj y hyp
        let pt := inrPk ((ConcreteCategory.hom
          (Limits.Sigma.ι (fun _ : ULift.{u, 0} (Fin k) ↦ TopCat.disk.{u} d) i)) z)
        refine ⟨ek.inv pt, ?_⟩
        change mor (ek.hom (ek.inv pt)) = _
        have h1 : ek.hom (ek.inv pt) = pt := ConcreteCategory.congr_hom ek.inv_hom_id _
        rw [h1, htoW_disk]

private def wedgeSumHomeomorphOfPointedEquiv {α β X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (ei : α ≃ β) (ep : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hep : ep x₀ = y₀) :
    WedgeSum (fun _ : α ↦ x₀) ≃ₜ WedgeSum (fun _ : β ↦ y₀) :=
  let f : C(WedgeSum (fun _ : α ↦ x₀), WedgeSum (fun _ : β ↦ y₀)) :=
    WedgeSum.lift (fun i ↦ (WedgeSum.incl _ (ei i)).comp ⟨ep, ep.continuous⟩) (WedgeSum.base _)
      (fun _ ↦ (congrArg _ hep).trans (WedgeSum.incl_apply_self _))
  let g : C(WedgeSum (fun _ : β ↦ y₀), WedgeSum (fun _ : α ↦ x₀)) :=
    WedgeSum.lift (fun j ↦ (WedgeSum.incl _ (ei.symm j)).comp ⟨ep.symm, ep.symm.continuous⟩)
      (WedgeSum.base _)
      (fun _ ↦ (congrArg _ (ep.symm_apply_eq.mpr hep.symm)).trans (WedgeSum.incl_apply_self _))
  { toFun := f, invFun := g, continuous_toFun := f.continuous, continuous_invFun := g.continuous,
    left_inv := fun x ↦ by induction x using WedgeSum.ind <;> simp [f, g]
    right_inv := fun x ↦ by induction x using WedgeSum.ind <;> simp [f, g] }

namespace PartialMatching.IsAcyclic

/-- **Forman–Jonsson Wedge-of-Spheres Theorem** (Jonsson 2008, Theorem 4.8): if `M` is an acyclic
partial matching on the augmented face family of a finite non-void simplicial precomplex `K` such
that `∅` is matched with a vertex and all critical faces have the same dimension `d`
(`card = d + 1`), then the geometric realization of `K` is homotopy equivalent to a wedge sum of
`k` copies of the unit `d`-sphere, where `k` is the number of critical faces. -/
theorem homotopyEquiv_wedgeSum_sphere {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {M : PartialMatching (K.augmentedFaces hfin)}
    (hM : M.IsAcyclic) (h0 : ∅ ∉ M.criticalFaces (K.augmentedFaces hfin))
    {d : ℕ} (hdim : ∀ τ ∈ M.criticalFaces (K.augmentedFaces hfin), τ.card = d + 1) :
    Nonempty
      ({x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
        x.1.support ∈ K} ≃ₕ
        WedgeSum (fun _ : ULift.{u, 0} (Fin (M.criticalFaces (K.augmentedFaces hfin)).card) ↦
          (⟨TauCeti.spherePole.{u} (n := d) (ι := ULift.{u, 0} (Fin (d + 1))) (by simp),
            TauCeti.spherePole_mem_sphere (n := d) (ι := ULift.{u, 0} (Fin (d + 1))) (by simp)⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u, 0} (Fin (d + 1)))) 1))) := by
  have hind := exists_blockFiltration_induction hM h0
    (fun L j ↦ Nonempty (ModelSpace.{u} d j ≃ₕ PolySpace L)) (fun v₀ _ ↦ by
      have : Subsingleton (WedgeSum (fun _ : ULift.{u, 0} (Fin 0) ↦ spherePoleU.{u} d)) :=
        ⟨fun a b ↦ by
          induction a using WedgeSum.ind with
          | base => induction b using WedgeSum.ind with
            | base => rfl | incl i _ => exact Fin.elim0 i.down
          | incl i _ => exact Fin.elim0 i.down⟩
      have : Subsingleton (ModelSpace.{u} d 0) :=
        (modelSpaceHomeomorphWedgeSum.{u} d 0).subsingleton
      obtain ⟨φ₀, _⟩ := exists_diskHomeomorphStandardSimplex (d := 0) (ω := {v₀})
        (Finset.card_singleton v₀)
      have : Subsingleton (TopCat.disk.{u} 0) :=
        ⟨fun a b ↦ ULift.ext (Subtype.ext (PiLp.ext fun i ↦ Fin.elim0 i))⟩
      have hsub_std : Subsingleton (AbstractSimplicialComplex.StandardSimplex ({v₀} : Finset ι)) :=
        φ₀.symm.subsingleton
      have hsub_poly : Subsingleton (PolySpace (point v₀)) := ⟨fun x y ↦ by
        let sx : AbstractSimplicialComplex.StandardSimplex ({v₀} : Finset ι) :=
          ⟨x.1.1, by simpa [mem_point.mp x.2] using
            AbstractSimplicialComplex.mem_convexHull_carrier ⊤ x.1⟩
        let sy : AbstractSimplicialComplex.StandardSimplex ({v₀} : Finset ι) :=
          ⟨y.1.1, by simpa [mem_point.mp y.2] using
            AbstractSimplicialComplex.mem_convexHull_carrier ⊤ y.1⟩
        exact Subtype.ext (Subtype.ext (congrArg
          (fun w : AbstractSimplicialComplex.StandardSimplex ({v₀} : Finset ι) ↦ w.1)
          (@Subsingleton.elim _ hsub_std sx sy)))⟩
      let pt₀ : PolySpace (point v₀) :=
        ⟨AbstractSimplicialComplex.faceInclusion ⊤ ⟨{v₀}, Finset.singleton_nonempty v₀⟩
          (φ₀ (TauCeti.diskCenter.{u} 0)), by
          have hne := AbstractSimplicialComplex.support_mem ⊤
            (AbstractSimplicialComplex.faceInclusion ⊤ ⟨{v₀}, Finset.singleton_nonempty v₀⟩
              (φ₀ (TauCeti.diskCenter.{u} 0)))
          rw [AbstractSimplicialComplex.faceInclusion_val] at hne ⊢
          exact mem_point.mpr ((Finset.Nonempty.subset_singleton_iff hne).mp
            (φ₀ (TauCeti.diskCenter.{u} 0)).support_subset)⟩
      let uM : Unique (ModelSpace.{u} d 0) := ⟨⟨modelBasePt.{u} d 0⟩, fun x ↦ Subsingleton.elim x _⟩
      let uP : Unique (PolySpace (point v₀)) :=
        ⟨⟨pt₀⟩, fun x ↦ @Subsingleton.elim _ hsub_poly x _⟩
      exact ⟨(@Homeomorph.homeomorphOfUnique _ _ _ _ uM uP).toHomotopyEquiv⟩)
    (fun L σ τ hne hcov hsub_σ hsub_τ j hcoll _ ⟨ih⟩ ↦ by
      let L' := insertPair L σ τ hne hcov hsub_σ hsub_τ
      obtain ⟨r, hr, hR⟩ := (CollapsesTo.single hcoll).exists_strong_deformation_retraction
        (A := ⊤) (fun _ h ↦ (L'.isRelLowerSet_faces h).1)
      let inc : C(PolySpace L, PolySpace L') :=
        ⟨fun x ↦ ⟨x.1, hcoll.le x.2⟩, continuous_subtype_val.subtype_mk _⟩
      have heq : PolySpace L' ≃ₕ PolySpace L := ⟨r, inc, hR.homotopic.symm, by
        have hr_eq : r.comp inc = ContinuousMap.id (PolySpace L) := ContinuousMap.ext fun x ↦ hr x
        rw [hr_eq]⟩
      exact ⟨ih.trans heq.symm⟩)
    (fun L ω hne hbdry j hω_crit hωL _ ⟨ih⟩ ↦ by
      obtain ⟨a, ⟨ha⟩⟩ := exists_homeomorph_polySpace_insertFace hne hbdry hωL (hdim ω hω_crit)
      let hb0 : ∀ (_ : ULift.{u, 0} (Fin j)) (x : TopCat.diskBoundary.{u} d),
          ContinuousMap.const _ (ULift.up () : BasePtSpace.{u}) x ∈
            (skeletonLT (Set.univ : Set BasePtSpace.{u}) d : Set BasePtSpace.{u}) :=
        fun _ x ↦ by
          cases d with
          | zero => exact (IsEmpty.false x).elim
          | succ m => exact basePt_mem_skeletonLT_succ m
      let _ := sigmaDiskRelCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d)
      let _ := sigmaDiskAdjunctionCWComplex (fun _ : ULift.{u, 0} (Fin j) ↦ d)
        (fun _ : ULift.{u, 0} (Fin j) ↦ ContinuousMap.const _ (ULift.up () : BasePtSpace.{u})) hb0
      obtain ⟨b, hb, _, ⟨hPhi⟩⟩ := ih.exists_homotopyEquiv_sigmaDiskAdjunction a
      have hb_const : b = fun _ : PUnit.{u + 1} ↦
          ContinuousMap.const (TopCat.diskBoundary.{u} d) (modelBasePt.{u} d j) := by
        funext i; ext s; exact eq_modelBasePt_of_mem_skeletonLT d j (hb i s)
      subst hb_const; obtain ⟨hatt⟩ := nonempty_modelSpace_attach_homeomorph.{u} d j
      exact ⟨hatt.symm.toHomotopyEquiv.trans (hPhi.trans ha.symm.toHomotopyEquiv)⟩)
  obtain ⟨hfinal⟩ := hind
  exact ⟨hfinal.symm.trans (modelSpaceHomeomorphWedgeSum.{u} d _).toHomotopyEquiv⟩

private def spherePoleTransportZero (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    {ep : SphereU.{u} 0 ≃ₜ ↥(TopCat.sphere.{u} 0) // ep (spherePoleU.{u} 0) = ULift.up p₀} := by
  classical
  let : Unique (ULift.{u, 0} (Fin 1)) :=
    { default := ULift.up 0, uniq := fun x ↦ ULift.ext (Fin.ext (by omega)) }
  let pS : SphereU.{u} 0 := spherePoleU.{u} 0; let pT : ↥(TopCat.sphere.{u} 0) := ULift.up p₀
  let qS : SphereU.{u} 0 := ⟨-pS.1, by simp [mem_sphere_zero_iff_norm.mp pS.2]⟩
  let qT : ↥(TopCat.sphere.{u} 0) := ULift.up ⟨-p₀.1, by simp [mem_sphere_zero_iff_norm.mp p₀.2]⟩
  have hqS : qS ≠ pS := sphere_unique_ne_neg pS
  have hqT : qT ≠ pT := fun h ↦ sphere_unique_ne_neg p₀ (congrArg ULift.down h)
  have hS_eq : ∀ y : SphereU.{u} 0, y = pS ∨ y = qS := sphere_unique_eq_or_neg pS
  have hT_eq : ∀ z : ↥(TopCat.sphere.{u} 0), z = pT ∨ z = qT := fun z ↦
    (sphere_unique_eq_or_neg p₀ z.down).imp (ULift.ext ·) (ULift.ext ·)
  have : T2Space ↥(TopCat.sphere.{u} 0) :=
    inferInstanceAs (T2Space (ULift.{u, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))
  let e : SphereU.{u} 0 ≃ ↥(TopCat.sphere.{u} 0) :=
    { toFun := fun y ↦ if y = pS then pT else qT, invFun := fun z ↦ if z = pT then pS else qS
      left_inv := fun y ↦ by rcases hS_eq y with rfl | rfl <;> simp [hqS, hqT]
      right_inv := fun z ↦ by rcases hT_eq z with rfl | rfl <;> simp [hqS, hqT] }
  have hcS : Continuous e := continuous_iff_isClosed.mpr fun _ _ ↦
    ((Set.toFinite ({pS, qS} : Set _)).subset fun y _ ↦ by simpa using hS_eq y).isCompact.isClosed
  have hcT : Continuous e.symm := continuous_iff_isClosed.mpr fun _ _ ↦
    ((Set.toFinite ({pT, qT} : Set _)).subset fun z _ ↦ by simpa using hT_eq z).isCompact.isClosed
  exact ⟨{ toEquiv := e, continuous_toFun := hcS, continuous_invFun := hcT },
    by simp [e, pS, pT]; rfl⟩

private def spherePoleTransport : (d : ℕ) → {ep : SphereU.{u} d ≃ₜ ↥(TopCat.sphere.{u} d) //
    ep (spherePoleU.{u} d) = (ULift.up ⟨TauCeti.spherePole.{0} (n := d) (ι := Fin (d + 1))
      (by simp), TauCeti.spherePole_mem_sphere (n := d) (ι := Fin (d + 1)) (by simp)⟩ :
      ↥(TopCat.sphere.{u} d))}
  | 0 => spherePoleTransportZero _
  | m + 1 => by
    let pS := spherePoleU.{u} (m + 1)
    let pT : ↥(TopCat.sphere.{u} (m + 1)) := ULift.up ⟨TauCeti.spherePole.{0} (n := m + 1)
      (ι := Fin (m + 1 + 1)) (by simp),
      TauCeti.spherePole_mem_sphere (n := m + 1) (ι := Fin (m + 1 + 1)) (by simp)⟩
    let eS := onePointEquivSphereOfFinrankEq (V := Fin (m + 1) → ℝ)
      (ι := ULift.{u, 0} (Fin (m + 1 + 1))) (by simp)
    let eT := (onePointEquivSphereOfFinrankEq (V := Fin (m + 1) → ℝ)
      (ι := Fin (m + 1 + 1)) (by simp)).trans Homeomorph.ulift.symm
    have hS_inf : eS ∞ = pS := onePointEquivSphere_succ_infty_eq_spherePole m (by simp)
    have hT_inf : eT ∞ = pT :=
      ULift.ext (onePointEquivSphere_succ_infty_eq_spherePole m (by simp))
    refine ⟨eS.symm.trans eT, ?_⟩
    change eT (eS.symm pS) = pT; rw [← hS_inf, eS.symm_apply_apply, hT_inf]

/-- Corollary of `homotopyEquiv_wedgeSum_sphere` stated on `TopCat.sphere d`. -/
theorem homotopyEquiv_wedgeSum_topCatSphere {K : _root_.PreAbstractSimplicialComplex ι}
    {hfin : K.faces.Finite} {M : PartialMatching (K.augmentedFaces hfin)}
    (hM : M.IsAcyclic) (h0 : ∅ ∉ M.criticalFaces (K.augmentedFaces hfin))
    {d : ℕ} (hdim : ∀ τ ∈ M.criticalFaces (K.augmentedFaces hfin), τ.card = d + 1) :
    Nonempty ({x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
      x.1.support ∈ K} ≃ₕ
      WedgeSum (fun _ : ULift.{u, 0} (Fin (M.criticalFaces (K.augmentedFaces hfin)).card) ↦
        (ULift.up ⟨TauCeti.spherePole.{0} (n := d) (ι := Fin (d + 1)) (by simp),
          TauCeti.spherePole_mem_sphere (n := d) (ι := Fin (d + 1)) (by simp)⟩ :
          ULift.{u, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))) := by
  obtain ⟨h⟩ := hM.homotopyEquiv_wedgeSum_sphere h0 hdim
  obtain ⟨ePT, hep⟩ := spherePoleTransport.{u} d
  exact ⟨h.trans (wedgeSumHomeomorphOfPointedEquiv
    (Y := ULift.{u, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (Equiv.refl _) ePT hep).toHomotopyEquiv⟩
end PartialMatching.IsAcyclic
end HomotopyType
/-! ### 5. Concrete non-vacuity and sharpness witnesses -/
section Witnesses
open scoped ContinuousMap OnePoint
private lemma criticalFaces_elementMatchingSeq_zero_eq {F C : Finset (Finset (Fin 3))}
    (h : ∀ ω : Finset (Fin 3), (ω ∈ F ∧ (ω.erase 0 ∉ F ∨ insert 0 ω ∉ F)) ↔ ω ∈ C) :
    (elementMatchingSeq F [0]).criticalFaces F = C := by
  rw [criticalFaces_elementMatchingSeq]; ext ω
  simp only [elementMatchingRem_cons, elementMatchingRem_nil, PartialMatching.mem_criticalFaces_iff]
  exact ⟨fun ⟨hω, hm⟩ ↦ (h ω).mp ⟨hω, (mem_criticalFaces_elementMatching_iff hω).mp
    (PartialMatching.mem_criticalFaces_iff.mpr ⟨hω, hm⟩)⟩, fun hC ↦ let ⟨hω, hm⟩ := (h ω).mpr hC
      PartialMatching.mem_criticalFaces_iff.mp ((mem_criticalFaces_elementMatching_iff hω).mpr hm)⟩

private theorem nonempty_homotopyEquiv_wedgeSum_of_unique_crit {d : ℕ}
    {K : _root_.PreAbstractSimplicialComplex (Fin 3)} {hfin : K.faces.Finite}
    {M : PartialMatching (K.augmentedFaces hfin)} (hM : M.IsAcyclic)
    {ω₀ : Finset (Fin 3)} (hcrit : M.criticalFaces (K.augmentedFaces hfin) = {ω₀})
    (hne0 : ω₀ ≠ ∅) (hcard_ω : ω₀.card = d + 1) :
    Nonempty ({x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3)) //
      x.1.support ∈ K} ≃ₕ TauCeti.WedgeSum (fun _ : ULift.{0, 0} (Fin 1) ↦
        (⟨TauCeti.spherePole (n := d) (ι := Fin (d + 1)) (by simp),
          TauCeti.spherePole_mem_sphere (n := d) (ι := Fin (d + 1)) (by simp)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) := by
  have hcard : (M.criticalFaces (K.augmentedFaces hfin)).card = 1 := by rw [hcrit]; simp
  obtain ⟨h⟩ := hM.homotopyEquiv_wedgeSum_sphere (d := d)
    (by rw [hcrit, Finset.mem_singleton]; exact hne0.symm)
    (fun τ hτ ↦ by rw [hcrit, Finset.mem_singleton] at hτ; exact hτ ▸ hcard_ω)
  let ⟨ePT, hep0⟩ := PartialMatching.IsAcyclic.spherePoleTransport.{0} d
  exact ⟨h.trans (wedgeSumHomeomorphOfPointedEquiv
    (Equiv.ulift.trans ((finCongr hcard).trans Equiv.ulift.symm))
    (ePT.trans Homeomorph.ulift) (congrArg ULift.down hep0)).toHomotopyEquiv⟩

/-- The solid `2`-simplex on `Fin 3` collapses simplicially via iterated element matchings. -/
theorem collapsible_simplex_fin_three :
    (_root_.PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 3))).Collapsible := by
  let K := _root_.PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 3))
  have hfin : K.faces.Finite := Set.toFinite _
  have haug : K.augmentedFaces hfin = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
    ext ω; simp only [K, mem_augmentedFaces_iff, PreAbstractSimplicialComplex.mem_simplex,
      Finset.mem_insert, Finset.mem_singleton]; fin_cases ω <;> decide
  refine (elementMatchingSeq_isAcyclic (K.augmentedFaces hfin)
    [0]).collapsible_of_criticalFaces_eq_empty (haug ▸ criticalFaces_elementMatchingSeq_zero_eq
      fun ω ↦ by fin_cases ω <;> decide)

/-- The boundary `1`-sphere of the `2`-simplex on `Fin 3` is homotopy equivalent to `S¹`. -/
theorem nonempty_homotopyEquiv_simplexBoundary_fin_three_sphere_one :
    let K := _root_.PreAbstractSimplicialComplex.simplexBoundary ({0, 1, 2} : Finset (Fin 3))
    Nonempty ({x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3)) //
      x.1.support ∈ K} ≃ₕ TauCeti.WedgeSum (fun _ : ULift.{0, 0} (Fin 1) ↦
        (⟨TauCeti.spherePole (n := 1) (ι := Fin 2) (by simp),
          TauCeti.spherePole_mem_sphere (n := 1) (ι := Fin 2) (by simp)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  intro K; have hfin : K.faces.Finite := Set.toFinite _
  have haug : K.augmentedFaces hfin = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by
    ext ω; simp only [K, mem_augmentedFaces_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
      Finset.mem_insert, Finset.mem_singleton, Finset.ssubset_iff_subset_ne, ne_eq]
    fin_cases ω <;> decide
  exact nonempty_homotopyEquiv_wedgeSum_of_unique_crit (ω₀ := {1, 2})
    (elementMatchingSeq_isAcyclic (K.augmentedFaces hfin) [0])
    (haug ▸ criticalFaces_elementMatchingSeq_zero_eq fun ω ↦ by fin_cases ω <;> decide)
    (by decide) (by decide)

/-- The discrete two-point complex `{0} ⊔ {1}` on `Fin 3` is homotopy equivalent to `S⁰`. -/
theorem nonempty_homotopyEquiv_twoPoints_fin_three_sphere_zero :
    let K : _root_.PreAbstractSimplicialComplex (Fin 3) :=
      { faces := ({({0} : Finset (Fin 3)), {1}} : Set (Finset (Fin 3)))
        isRelLowerSet_faces := by
          rintro α (rfl | rfl) <;> refine ⟨by decide, fun β hβα hβ ↦ ?_⟩
          · exact Or.inl ((Finset.subset_singleton_iff.mp hβα).resolve_left hβ.ne_empty)
          · exact Or.inr ((Finset.subset_singleton_iff.mp hβα).resolve_left hβ.ne_empty) }
    Nonempty ({x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3)) //
      x.1.support ∈ K} ≃ₕ TauCeti.WedgeSum (fun _ : ULift.{0, 0} (Fin 1) ↦
        (⟨TauCeti.spherePole (n := 0) (ι := Fin 1) (by simp),
          TauCeti.spherePole_mem_sphere (n := 0) (ι := Fin 1) (by simp)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))) := by
  intro K; have hfin : K.faces.Finite := Set.toFinite _
  have haug : K.augmentedFaces hfin = insert ∅ {{0}, {1}} := by
    ext ω; rw [mem_augmentedFaces_iff]
    change ω = ∅ ∨ ω ∈ ({({0} : Finset (Fin 3)), {1}} : Set (Finset (Fin 3))) ↔ _; simp
  exact nonempty_homotopyEquiv_wedgeSum_of_unique_crit (ω₀ := {1})
    (elementMatchingSeq_isAcyclic (K.augmentedFaces hfin) [0])
    (haug ▸ criticalFaces_elementMatchingSeq_zero_eq fun ω ↦ by fin_cases ω <;> decide)
    (by decide) (by decide)
end Witnesses
end PreAbstractSimplicialComplex
