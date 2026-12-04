module

public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Legitimate Hypergraph Colorings and the Erdős–Faber–Lovász Conjecture

This module develops color multiplicity profiles, legitimate colorings
(`Hypergraph.IsLegitimateColoring`), `k`-legitimate colorings and colorability, the legitimate
chromatic number `Hypergraph.legitimateChromaticNumber` (Rosa; Alon–Füredi 1989), strong
(rainbow-edge) colorings (`Hypergraph.IsStrongColoring`, `Hypergraph.IsKStrongColorable`), and the
canonical Erdős–Faber–Lovász conjecture predicates (`Hypergraph.ErdosFaberLovaszAt`,
`Hypergraph.ErdosFaberLovaszConjecture`).

For set-based hypergraphs `H : Hypergraph V`, we prove finite multiplicity-sum identities,
subhypergraph monotonicity, palette-composition and isomorphism invariance, upper bounds by
`H.order` and `1` on subsingleton hyperedge sets (including `r`-uniform hypergraphs of rank
`r ≤ 1`), and the lower bound `2 ≤ H.legitimateChromaticNumber` on uniform hypergraphs with at
least two hyperedges. For strong colorings and the Erdős–Faber–Lovász conjecture we establish
equivalence with colorability of `(H.primalGraph.induce V(H))`, universe-polymorphic equivalences
(with and without isolated vertices or exact size equality for `1 ≤ n`), unconditional proofs of
`ErdosFaberLovaszAt n` for all `n ≤ 3`, and `[Nontrivial]` sharpness witnesses separating every
standing hypothesis.

## Main declarations

- `Hypergraph.colorMult`, `Hypergraph.colorProfile`, `Hypergraph.sum_colorMult_eq_ncard`,
  `Hypergraph.finsum_colorMult_eq_ncard`: color multiplicity profiles and cardinality identities.
- `Hypergraph.IsLegitimateColoring`, `Hypergraph.IsKLegitimateColoring`,
  `Hypergraph.IsKLegitimateColorable`, `Hypergraph.legitimateChromaticNumber`: profile-injective
  colorings, `Fin k` / `encard` characterizations, and legitimate chromatic numbers.
- `Hypergraph.IsUniform.two_le_legitimateChromaticNumber_iff`,
  `Hypergraph.IsUniform.legitimateChromaticNumber_le_one_of_zero`,
  `Hypergraph.IsUniform.legitimateChromaticNumber_le_one_of_le_one`: uniform dichotomy separating
  rank `≤ 1` and single-edge hypergraphs from nontrivial uniform hypergraphs.
- `Hypergraph.IsStrongColoring`, `Hypergraph.IsKStrongColoring`, `Hypergraph.IsKStrongColorable`,
  `Hypergraph.isKStrongColorable_iff_primalGraph_colorable`: strong colorings and primal bridge.
- `Hypergraph.ErdosFaberLovaszAt`, `Hypergraph.ErdosFaberLovaszConjecture`,
  `Hypergraph.erdosFaberLovaszAt_iff`, `Hypergraph.erdosFaberLovaszAt_iff_of_pos`,
  `Hypergraph.erdosFaberLovaszAt_iff_size_eq`, `Hypergraph.erdosFaberLovaszAt_of_le_two`,
  `Hypergraph.erdosFaberLovaszAt_three`: Erdős–Faber–Lovász predicates and `n ≤ 3` base cases.
- `Hypergraph.exists_legitimateChromaticNumber_witnesses`,
  `Hypergraph.exists_not_isKLegitimateColorable_two_nonlinear`,
  `Hypergraph.exists_erdosFaberLovasz_sharpness_witnesses`: `[Nontrivial]` positive and
  hypothesis-sharpness witnesses.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

private lemma encard_Iio (k : ℕ) : (Set.Iio k).encard = (k : ℕ∞) := by
  simpa [Set.Iio_def] using Set.Nat.encard_range k

private lemma exists_injOn_Iio_of_ncard_le {V : Type*} {s : Set V} {k : ℕ}
    (hs : s.Finite) (hle : s.ncard ≤ k) : ∃ f : V → ℕ, s ⊆ f ⁻¹' Set.Iio k ∧ Set.InjOn f s :=
  hs.exists_injOn_of_encard_le
    (by rw [encard_Iio, ← hs.cast_ncard_eq]; exact Nat.cast_le.mpr hle)

section ColorProfiles

variable {V C C' : Type*}

/-- The *color multiplicity* of color `γ` on vertex subset `e` under `c : V → C`, defined as
`({v ∈ e | c v = γ}).ncard`. -/
noncomputable def colorMult (c : V → C) (e : Set V) (γ : C) : ℕ :=
  ({v ∈ e | c v = γ} : Set V).ncard

/-- Definitional unfolding of `Hypergraph.colorMult`. -/
lemma colorMult_def (c : V → C) (e : Set V) (γ : C) :
    colorMult c e γ = ({v ∈ e | c v = γ} : Set V).ncard := rfl

/-- Expression of `colorMult c e γ` as `(e ∩ c ⁻¹' {γ}).ncard`. -/
theorem colorMult_eq_ncard_inter (c : V → C) (e : Set V) (γ : C) :
    colorMult c e γ = (e ∩ c ⁻¹' {γ}).ncard := rfl

@[simp]
theorem colorMult_empty (c : V → C) (γ : C) : colorMult c ∅ γ = 0 := by simp [colorMult_def]

/-- Any color outside `c '' e` has color multiplicity `0` on `e`. -/
theorem colorMult_eq_zero_of_notMem_image {c : V → C} {e : Set V} {γ : C} (hγ : γ ∉ c '' e) :
    colorMult c e γ = 0 := by
  have hemp : ({v ∈ e | c v = γ} : Set V) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hve, hcv⟩ ↦ hγ ⟨v, hve, hcv⟩
  rw [colorMult_def, hemp, Set.ncard_empty]

/-- On a finite vertex subset `e`, `0 < colorMult c e γ` if and only if `γ ∈ c '' e`. -/
theorem colorMult_pos_iff {c : V → C} {e : Set V} (he : e.Finite) {γ : C} :
    0 < colorMult c e γ ↔ γ ∈ c '' e := by
  rw [colorMult_def, Set.ncard_pos (he.sep _)]
  exact ⟨fun ⟨v, hve, hcv⟩ ↦ ⟨v, hve, hcv⟩, fun ⟨v, hve, hcv⟩ ↦ ⟨v, hve, hcv⟩⟩

/-- On a finite vertex subset `e`, `colorMult c e γ ≤ e.ncard`. -/
theorem colorMult_le_ncard {c : V → C} {e : Set V} (he : e.Finite) (γ : C) :
    colorMult c e γ ≤ e.ncard := Set.ncard_le_ncard (fun _ hv ↦ hv.1) he

/-- If `c` is constant with value `γ` on `e`, then `colorMult c e γ = e.ncard`. -/
theorem colorMult_eq_ncard_of_forall_eq {c : V → C} {e : Set V} {γ : C}
    (h : ∀ v ∈ e, c v = γ) : colorMult c e γ = e.ncard := by
  have heq : ({v ∈ e | c v = γ} : Set V) = e := by
    ext v; exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, h v hv⟩⟩
  rw [colorMult_def, heq]

/-- Colorings agreeing on `e` have identical color multiplicities on `e`. -/
theorem colorMult_congr {c₁ c₂ : V → C} {e : Set V} (heq : Set.EqOn c₁ c₂ e) (γ : C) :
    colorMult c₁ e γ = colorMult c₂ e γ := by
  have hset : ({v ∈ e | c₁ v = γ} : Set V) = {v ∈ e | c₂ v = γ} := by
    ext v; exact and_congr_right fun hv ↦ by rw [heq hv]
  rw [colorMult_def, colorMult_def, hset]

/-- Post-composing `c` with `f` injective on `s ⊇ c '' e` preserves `colorMult` on `γ ∈ s`. -/
theorem colorMult_comp_of_injOn {c : V → C} {f : C → C'} {e : Set V} {s : Set C}
    (hs : c '' e ⊆ s) (hf : Set.InjOn f s) {γ : C} (hγ : γ ∈ s) :
    colorMult (f ∘ c) e (f γ) = colorMult c e γ := by
  have hset : ({v ∈ e | (f ∘ c) v = f γ} : Set V) = {v ∈ e | c v = γ} := by
    ext v; exact and_congr_right fun hv ↦ ⟨fun h ↦ hf (hs ⟨v, hv, rfl⟩) hγ h, congrArg f⟩
  rw [colorMult_def, colorMult_def, hset]

/-- On a finite subset `e` with `c '' e ⊆ s`, color multiplicities over `s` sum to `e.ncard`. -/
theorem sum_colorMult_eq_ncard {c : V → C} {e : Set V} (he : e.Finite) {s : Finset C}
    (hs : c '' e ⊆ (s : Set C)) : ∑ γ ∈ s, colorMult c e γ = e.ncard := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (fun v hv ↦ hs ⟨v, (Set.Finite.mem_toFinset he).mp hv, rfl⟩)
  rw [← Set.ncard_coe_finset he.toFinset, he.coe_toFinset] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hset : ({v ∈ e | c v = γ} : Set V) =
      ((he.toFinset.filter fun v ↦ c v = γ : Finset V) : Set V) := by
    ext v; simp [Set.Finite.mem_toFinset]
  rw [colorMult_def, hset, Set.ncard_coe_finset]

/-- On a finite vertex subset `e`, `∑ᶠ γ : C, colorMult c e γ = e.ncard`. -/
theorem finsum_colorMult_eq_ncard {c : V → C} {e : Set V} (he : e.Finite) :
    (∑ᶠ γ : C, colorMult c e γ) = e.ncard := by
  classical
  let s : Finset C := (he.image c).toFinset
  have hs : c '' e ⊆ (s : Set C) := fun _ h ↦ (Set.Finite.mem_toFinset (he.image c)).mpr h
  have hsupp : Function.support (fun γ : C ↦ colorMult c e γ) ⊆ (s : Set C) := fun γ hγ ↦ by
    by_contra hns; exact hγ (colorMult_eq_zero_of_notMem_image fun hmem ↦ hns (hs hmem))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact sum_colorMult_eq_ncard he hs

/-- The *color multiplicity profile* `γ ↦ colorMult c e γ` of `e : Set V` under `c : V → C`. -/
noncomputable def colorProfile (c : V → C) (e : Set V) : C → ℕ :=
  fun γ ↦ colorMult c e γ

/-- Definitional unfolding of `Hypergraph.colorProfile`. -/
lemma colorProfile_def (c : V → C) (e : Set V) :
    colorProfile c e = fun γ ↦ colorMult c e γ := rfl

@[simp, grind =]
theorem colorProfile_apply (c : V → C) (e : Set V) (γ : C) :
    colorProfile c e γ = colorMult c e γ := rfl

/-- Colorings agreeing on `e` induce identical color profiles on `e`. -/
theorem colorProfile_congr {c₁ c₂ : V → C} {e : Set V} (heq : Set.EqOn c₁ c₂ e) :
    colorProfile c₁ e = colorProfile c₂ e := funext fun γ ↦ colorMult_congr heq γ

/-- Finite sets with equal color profiles have equal cardinalities. -/
theorem ncard_eq_of_colorProfile_eq {c : V → C} {e₁ e₂ : Set V} (h₁ : e₁.Finite) (h₂ : e₂.Finite)
    (heq : colorProfile c e₁ = colorProfile c e₂) : e₁.ncard = e₂.ncard := by
  rw [← finsum_colorMult_eq_ncard h₁, ← finsum_colorMult_eq_ncard h₂]
  exact congrArg finsum heq

/-- Finite sets with equal color profiles have equal color images. -/
theorem image_eq_of_colorProfile_eq {c : V → C} {e₁ e₂ : Set V} (h₁ : e₁.Finite) (h₂ : e₂.Finite)
    (heq : colorProfile c e₁ = colorProfile c e₂) : c '' e₁ = c '' e₂ := by
  ext γ; rw [← colorMult_pos_iff h₁, ← colorMult_pos_iff h₂, ← colorProfile_apply,
    ← colorProfile_apply, heq]

end ColorProfiles

section LegitimateColorings

variable {U V C C' : Type*}

/-- A coloring `c : V → C` is a *legitimate coloring* of `H` if `colorProfile c` is injective on
`E(H)`. -/
def IsLegitimateColoring (H : Hypergraph V) (c : V → C) : Prop :=
  E(H).InjOn (colorProfile c)

/-- Definitional unfolding of `Hypergraph.IsLegitimateColoring`. -/
lemma isLegitimateColoring_def (H : Hypergraph V) (c : V → C) :
    H.IsLegitimateColoring c ↔ E(H).InjOn (colorProfile c) := Iff.rfl

@[simp, grind =]
theorem isLegitimateColoring_iff {H : Hypergraph V} {c : V → C} :
    H.IsLegitimateColoring c ↔
      ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), (∀ γ : C, colorMult c e₁ γ = colorMult c e₂ γ) → e₁ = e₂ := by
  rw [isLegitimateColoring_def, Set.InjOn]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hm ↦ h (funext hm), fun h hp ↦ h (fun γ ↦ congrFun hp γ)⟩

theorem bot_isLegitimateColoring (c : V → C) : (⊥ : Hypergraph V).IsLegitimateColoring c := by simp

theorem trivialOn_isLegitimateColoring (s : Set V) (c : V → C) :
    (trivialOn s).IsLegitimateColoring c := by simp

/-- Any hypergraph with at most one hyperedge is legitimately colored by every map `c`. -/
theorem IsLegitimateColoring.of_subsingleton_edgeSet {H : Hypergraph V} (hsub : E(H).Subsingleton)
    (c : V → C) : H.IsLegitimateColoring c := fun _ he₁ _ he₂ _ ↦ hsub he₁ he₂

/-- Legitimate colorings restrict to subhypergraphs. -/
theorem IsLegitimateColoring.mono_subhypergraph {H₁ H₂ : Hypergraph V} {c : V → C}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.IsLegitimateColoring c) :
    H₁.IsLegitimateColoring c := hc.mono hsub.2

/-- Two colorings agreeing on `V(H)` have the same legitimacy status on `H`. -/
theorem IsLegitimateColoring.congr {H : Hypergraph V} {c₁ c₂ : V → C}
    (heq : Set.EqOn c₁ c₂ V(H)) (hc : H.IsLegitimateColoring c₁) : H.IsLegitimateColoring c₂ := by
  intro e₁ he₁ e₂ he₂ hp
  apply hc he₁ he₂
  rwa [colorProfile_congr (heq.mono (H.subset_vertexSet_of_mem_edgeSet he₁)),
    colorProfile_congr (heq.mono (H.subset_vertexSet_of_mem_edgeSet he₂))]

/-- Post-composing a legitimate coloring `c` with `f` injective on `c '' V(H)` is legitimate. -/
theorem IsLegitimateColoring.comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsLegitimateColoring c) (hf : Set.InjOn f (c '' V(H))) :
    H.IsLegitimateColoring (f ∘ c) := by
  rw [isLegitimateColoring_iff]
  intro e₁ he₁ e₂ he₂ hp
  refine (isLegitimateColoring_iff.mp hc) e₁ he₁ e₂ he₂ fun γ ↦ ?_
  by_cases hγ : γ ∈ c '' V(H)
  · rw [← colorMult_comp_of_injOn (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he₁)) hf hγ,
      ← colorMult_comp_of_injOn (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he₂)) hf hγ]
    exact hp (f γ)
  · have h1 : γ ∉ c '' e₁ := fun h ↦ hγ (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he₁) h)
    have h2 : γ ∉ c '' e₂ := fun h ↦ hγ (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he₂) h)
    rw [colorMult_eq_zero_of_notMem_image h1, colorMult_eq_zero_of_notMem_image h2]

/-- Post-composing a legitimate coloring with an injective map preserves legitimacy. -/
theorem IsLegitimateColoring.comp_of_injective {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsLegitimateColoring c) (hf : Function.Injective f) :
    H.IsLegitimateColoring (f ∘ c) := hc.comp_of_injOn hf.injOn

/-- Any coloring injective on `V(H)` is a legitimate coloring of `H`. -/
theorem IsLegitimateColoring.of_injOn {H : Hypergraph V} {c : V → C} (hinj : Set.InjOn c V(H)) :
    H.IsLegitimateColoring c := by
  rw [isLegitimateColoring_iff]
  intro e₁ he₁ e₂ he₂ hp
  by_contra hne
  have hnot : (∃ v ∈ e₁, v ∉ e₂) ∨ (∃ v ∈ e₂, v ∉ e₁) := by
    by_contra hall; push Not at hall; exact hne (Set.Subset.antisymm hall.1 hall.2)
  have hsep : ∀ {a b : Set V}, a ∈ E(H) → b ∈ E(H) → ∀ v ∈ a, v ∉ b →
      colorMult c a (c v) ≠ colorMult c b (c v) := by
    intro a b ha hb v hva hvb
    have hvV := H.mem_vertexSet_of_mem_edgeSet ha hva
    have ha_eq : ({u ∈ a | c u = c v} : Set V) = {v} := by
      ext u; refine ⟨fun ⟨hua, hcu⟩ ↦ hinj (H.mem_vertexSet_of_mem_edgeSet ha hua) hvV hcu, ?_⟩
      rintro rfl; exact ⟨hva, rfl⟩
    have hb_eq : ({u ∈ b | c u = c v} : Set V) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hub, hcu⟩ ↦
        hvb (by rwa [← hinj (H.mem_vertexSet_of_mem_edgeSet hb hub) hvV hcu])
    rw [colorMult_def, ha_eq, Set.ncard_singleton, colorMult_def, hb_eq, Set.ncard_empty]
    decide
  rcases hnot with ⟨v, hv₁, hv₂⟩ | ⟨v, hv₂, hv₁⟩
  · exact hsep he₁ he₂ v hv₁ hv₂ (hp (c v))
  · exact hsep he₂ he₁ v hv₂ hv₁ (hp (c v)).symm

/-- A map `c : V → C` is a *`k`-legitimate coloring* of `H` if it is legitimate and
`(c '' V(H)).encard ≤ k`. -/
def IsKLegitimateColoring (H : Hypergraph V) (k : ℕ) (c : V → C) : Prop :=
  H.IsLegitimateColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞)

lemma isKLegitimateColoring_def (H : Hypergraph V) (k : ℕ) (c : V → C) :
    H.IsKLegitimateColoring k c ↔ H.IsLegitimateColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞) :=
  Iff.rfl

@[grind =]
theorem isKLegitimateColoring_iff {H : Hypergraph V} {k : ℕ} {c : V → C} :
    H.IsKLegitimateColoring k c ↔ H.IsLegitimateColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞) :=
  Iff.rfl

theorem IsKLegitimateColoring.mono {H : Hypergraph V} {k₁ k₂ : ℕ} {c : V → C} (hk : k₁ ≤ k₂)
    (hc : H.IsKLegitimateColoring k₁ c) : H.IsKLegitimateColoring k₂ c :=
  ⟨hc.1, hc.2.trans (Nat.cast_le.mpr hk)⟩

theorem IsKLegitimateColoring.mono_subhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ} {c : V → C}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.IsKLegitimateColoring k c) :
    H₁.IsKLegitimateColoring k c :=
  ⟨hc.1.mono_subhypergraph hsub, (Set.encard_le_encard (Set.image_mono hsub.1)).trans hc.2⟩

theorem IsKLegitimateColoring.comp_of_injOn {H : Hypergraph V} {k : ℕ} {c : V → C} {f : C → C'}
    (hc : H.IsKLegitimateColoring k c) (hf : Set.InjOn f (c '' V(H))) :
    H.IsKLegitimateColoring k (f ∘ c) :=
  ⟨hc.1.comp_of_injOn hf, by rw [Set.image_comp, hf.encard_image]; exact hc.2⟩

/-- A hypergraph `H` is *`k`-legitimate-colorable* if some `c : V → ℕ` is legitimate on `H` and
satisfies `c v < k` for all `v ∈ V(H)`. -/
def IsKLegitimateColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, H.IsLegitimateColoring c ∧ ∀ v ∈ V(H), c v < k

lemma isKLegitimateColorable_def (H : Hypergraph V) (k : ℕ) :
    H.IsKLegitimateColorable k ↔ ∃ c : V → ℕ, H.IsLegitimateColoring c ∧ ∀ v ∈ V(H), c v < k :=
  Iff.rfl

@[grind =]
theorem isKLegitimateColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.IsKLegitimateColorable k ↔ ∃ c : V → ℕ, H.IsLegitimateColoring c ∧ ∀ v ∈ V(H), c v < k :=
  Iff.rfl

theorem IsKLegitimateColorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hc : H.IsKLegitimateColorable k₁) : H.IsKLegitimateColorable k₂ :=
  let ⟨c, hleg, hlt⟩ := hc; ⟨c, hleg, fun v hv ↦ lt_of_lt_of_le (hlt v hv) hk⟩

theorem IsKLegitimateColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.IsKLegitimateColorable k) :
    H₁.IsKLegitimateColorable k :=
  let ⟨c, hleg, hlt⟩ := hc; ⟨c, hleg.mono_subhypergraph hsub, fun v hv ↦ hlt v (hsub.1 hv)⟩

/-- Any `k`-legitimate coloring into an arbitrary `C` witnesses `H.IsKLegitimateColorable k`. -/
theorem IsKLegitimateColoring.isKLegitimateColorable {H : Hypergraph V} {k : ℕ} {c : V → C}
    (hc : H.IsKLegitimateColoring k c) : H.IsKLegitimateColorable k := by
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_le_coe hc.2
  have hle : (c '' V(H)).encard ≤ (Set.Iio k).encard := by rw [encard_Iio k]; exact hc.2
  obtain ⟨f, hpre, hinj⟩ := hfin.exists_injOn_of_encard_le hle
  exact ⟨f ∘ c, hc.1.comp_of_injOn hinj, fun v hv ↦ hpre (Set.mem_image_of_mem c hv)⟩

theorem isKLegitimateColorable_iff_encard {H : Hypergraph V} {k : ℕ} :
    H.IsKLegitimateColorable k ↔ ∃ c : V → ℕ, H.IsKLegitimateColoring k c := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ hc.isKLegitimateColorable⟩
  rintro ⟨c, hleg, hlt⟩
  exact ⟨c, hleg,
    (Set.encard_le_encard (by rintro _ ⟨v, hv, rfl⟩; exact hlt v hv)).trans_eq (encard_Iio k)⟩

/-- Finite-palette characterization for `0 < k`. -/
theorem isKLegitimateColorable_iff_fin {H : Hypergraph V} {k : ℕ} (hk : 0 < k) :
    H.IsKLegitimateColorable k ↔ ∃ c : V → Fin k, H.IsLegitimateColoring c := by
  constructor
  · rintro ⟨c, hleg, hlt⟩
    let toFin : ℕ → Fin k := fun n ↦ ⟨n % k, Nat.mod_lt n hk⟩
    have hinj : Set.InjOn toFin (c '' V(H)) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      have hmod := congrArg Fin.val huv
      dsimp only [toFin] at hmod
      rwa [Nat.mod_eq_of_lt (hlt u hu), Nat.mod_eq_of_lt (hlt v hv)] at hmod
    exact ⟨toFin ∘ c, hleg.comp_of_injOn hinj⟩
  · rintro ⟨c, hleg⟩
    exact ⟨Fin.val ∘ c, hleg.comp_of_injective Fin.val_injective, fun v _ ↦ (c v).isLt⟩

theorem isKLegitimateColorable_zero_iff {H : Hypergraph V} :
    H.IsKLegitimateColorable 0 ↔ V(H) = ∅ := by
  constructor
  · rintro ⟨c, -, hlt⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ Nat.not_lt_zero _ (hlt v hv)
  · intro hV
    refine ⟨fun _ ↦ 0, IsLegitimateColoring.of_subsingleton_edgeSet ?_ _,
      fun v hv ↦ False.elim (by simp [hV] at hv)⟩
    intro e₁ he₁ e₂ he₂
    have h1 : e₁ = ∅ := Set.subset_empty_iff.mp (hV ▸ H.subset_vertexSet_of_mem_edgeSet he₁)
    have h2 : e₂ = ∅ := Set.subset_empty_iff.mp (hV ▸ H.subset_vertexSet_of_mem_edgeSet he₂)
    exact h1.trans h2.symm

@[simp]
theorem bot_isKLegitimateColorable (k : ℕ) : (⊥ : Hypergraph V).IsKLegitimateColorable k :=
  (isKLegitimateColorable_zero_iff.mpr rfl).mono (Nat.zero_le k)

theorem isKLegitimateColorable_of_subsingleton_edgeSet {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (hsub : E(H).Subsingleton) : H.IsKLegitimateColorable k :=
  ⟨fun _ ↦ 0, IsLegitimateColoring.of_subsingleton_edgeSet hsub _, fun _ _ ↦ hk⟩

theorem trivialOn_isKLegitimateColorable (s : Set V) {k : ℕ} (hk : 1 ≤ k) :
    (trivialOn s).IsKLegitimateColorable k :=
  isKLegitimateColorable_of_subsingleton_edgeSet hk (by simp [Set.Subsingleton])

theorem isKLegitimateColorable_ncard_of_finite {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsKLegitimateColorable H.order := by
  obtain ⟨c, hpre, hinj⟩ := exists_injOn_Iio_of_ncard_le hV (le_refl H.order)
  exact ⟨c, IsLegitimateColoring.of_injOn hinj, fun v hv ↦ hpre hv⟩

private theorem iso_isKLegitimateColorable_mp {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H)
    {k : ℕ} (hc : G.IsKLegitimateColorable k) : H.IsKLegitimateColorable k := by
  classical
  obtain ⟨c, hleg, hlt⟩ := hc
  let c' : V → ℕ := fun w ↦ if hw : w ∈ V(H) then c (φ.toEquiv.symm ⟨w, hw⟩ : U) else 0
  have hmult : ∀ {f : Set V}, f ∈ E(H) → ∀ γ : ℕ,
      colorMult c' f γ = colorMult c (φ.symm.mapSet f) γ := by
    intro f hf γ
    let g : V(H) → U := fun w ↦ (φ.toEquiv.symm w : U)
    have hginj : Function.Injective g := Subtype.val_injective.comp φ.toEquiv.symm.injective
    have himg_coe : (Subtype.val '' (Subtype.val ⁻¹' {w ∈ f | c' w = γ} : Set V(H))) =
        {w ∈ f | c' w = γ} := by
      ext w
      exact ⟨fun ⟨_, hw, hwe⟩ ↦ hwe ▸ hw,
        fun hw ↦ ⟨⟨w, H.mem_vertexSet_of_mem_edgeSet hf hw.1⟩, hw, rfl⟩⟩
    have himg_g : g '' (Subtype.val ⁻¹' {w ∈ f | c' w = γ} : Set V(H)) =
        {u ∈ φ.symm.mapSet f | c u = γ} := by
      ext u
      constructor
      · rintro ⟨⟨w, hw⟩, ⟨hwf, hcw⟩, rfl⟩
        exact ⟨φ.symm.apply_mem_mapSet_iff.mpr hwf, by simpa [c', hw] using hcw⟩
      · rintro ⟨hum, hcu⟩
        rw [Iso.mapSet_def, mem_mapSet_iff] at hum
        obtain ⟨⟨w, hw⟩, hwf, hwu⟩ := hum
        have hcw' : c' w = γ := by dsimp [c']; split_ifs; exact hwu ▸ hcu
        exact ⟨⟨w, hw⟩, ⟨hwf, hcw'⟩, hwu⟩
    rw [colorMult_def, colorMult_def, ← himg_coe, Set.InjOn.ncard_image Subtype.val_injective.injOn,
      ← himg_g, Set.InjOn.ncard_image hginj.injOn]
  refine ⟨c', ?_, fun w hw ↦ ?_⟩
  · rw [isLegitimateColoring_iff]
    intro f₁ hf₁ f₂ hf₂ hp
    have heq := (isLegitimateColoring_iff.mp hleg) _ (φ.symm_mapSet_mem_edgeSet hf₁) _
      (φ.symm_mapSet_mem_edgeSet hf₂) fun γ ↦ by rw [← hmult hf₁ γ, ← hmult hf₂ γ]; exact hp γ
    have hres := congrArg φ.mapSet heq
    rwa [φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf₁),
      φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf₂)] at hres
  · dsimp only [c']
    split_ifs
    exact hlt _ (φ.toEquiv.symm ⟨w, hw⟩).2

theorem Iso.isKLegitimateColorable_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H)
    {k : ℕ} : G.IsKLegitimateColorable k ↔ H.IsKLegitimateColorable k :=
  ⟨iso_isKLegitimateColorable_mp φ, iso_isKLegitimateColorable_mp φ.symm⟩

/-- The *legitimate chromatic number* `χ_L(H)`: the least `k : ℕ` for which `H` is
`k`-legitimate-colorable (`0` if none exists). -/
noncomputable def legitimateChromaticNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | H.IsKLegitimateColorable k}

lemma legitimateChromaticNumber_def (H : Hypergraph V) :
    H.legitimateChromaticNumber = sInf {k : ℕ | H.IsKLegitimateColorable k} := rfl

theorem legitimateChromaticNumber_mem {H : Hypergraph V}
    (hne : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty) :
    H.IsKLegitimateColorable H.legitimateChromaticNumber := Nat.sInf_mem hne

theorem legitimateChromaticNumber_le {H : Hypergraph V} {k : ℕ}
    (hc : H.IsKLegitimateColorable k) : H.legitimateChromaticNumber ≤ k := Nat.sInf_le hc

theorem legitimateChromaticNumber_le_iff {H : Hypergraph V}
    (hne : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty) {k : ℕ} :
    H.legitimateChromaticNumber ≤ k ↔ H.IsKLegitimateColorable k :=
  ⟨fun hle ↦ (legitimateChromaticNumber_mem hne).mono hle, legitimateChromaticNumber_le⟩

theorem le_legitimateChromaticNumber_iff {H : Hypergraph V}
    (hne : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty) {k : ℕ} :
    k ≤ H.legitimateChromaticNumber ↔ ∀ m < k, ¬ H.IsKLegitimateColorable m := by
  refine ⟨fun hk m hm hcol ↦ absurd ((legitimateChromaticNumber_le hcol).trans_lt hm)
    (not_lt.mpr hk), fun hnone ↦ ?_⟩
  by_contra hlt
  exact hnone H.legitimateChromaticNumber (not_le.mp hlt) (legitimateChromaticNumber_mem hne)

theorem legitimateChromaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.legitimateChromaticNumber ≤ H.order :=
  legitimateChromaticNumber_le (isKLegitimateColorable_ncard_of_finite hV)

theorem legitimateChromaticNumber_le_one_of_subsingleton_edgeSet {H : Hypergraph V}
    (hsub : E(H).Subsingleton) : H.legitimateChromaticNumber ≤ 1 :=
  legitimateChromaticNumber_le (isKLegitimateColorable_of_subsingleton_edgeSet le_rfl hsub)

@[simp]
theorem bot_legitimateChromaticNumber : (⊥ : Hypergraph V).legitimateChromaticNumber = 0 :=
  Nat.eq_zero_of_le_zero (legitimateChromaticNumber_le (bot_isKLegitimateColorable 0))

theorem one_le_legitimateChromaticNumber {H : Hypergraph V} (hV : V(H).Nonempty)
    (hne : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty) : 1 ≤ H.legitimateChromaticNumber := by
  rw [le_legitimateChromaticNumber_iff hne]
  intro m hm hc
  obtain rfl : m = 0 := by omega
  exact hV.ne_empty (isKLegitimateColorable_zero_iff.mp hc)

theorem Iso.legitimateChromaticNumber_eq {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) :
    G.legitimateChromaticNumber = H.legitimateChromaticNumber := by
  simp only [legitimateChromaticNumber_def]
  congr 1; ext k; exact φ.isKLegitimateColorable_iff

/-- An `n`-uniform hypergraph with at least two distinct hyperedges is not
`1`-legitimate-colorable. -/
theorem IsUniform.not_isKLegitimateColorable_one {H : Hypergraph V} {n : ℕ}
    (hu : H.IsUniform n) (hne : E(H).Nontrivial) : ¬ H.IsKLegitimateColorable 1 := by
  rintro ⟨c, hleg, hlt⟩
  obtain ⟨e₁, he₁, e₂, he₂, hneE⟩ := hne
  have hc0 : ∀ {e : Set V}, e ∈ E(H) → ∀ v ∈ e, c v = 0 := fun he v hv ↦
    Nat.lt_one_iff.mp (hlt v (H.mem_vertexSet_of_mem_edgeSet he hv))
  have hp : colorProfile c e₁ = colorProfile c e₂ := by
    ext γ; simp only [colorProfile_apply]
    rcases eq_or_ne γ 0 with rfl | hγ0
    · rw [colorMult_eq_ncard_of_forall_eq (hc0 he₁),
        colorMult_eq_ncard_of_forall_eq (hc0 he₂), hu.ncard_eq he₁, hu.ncard_eq he₂]
    · have h1 : γ ∉ c '' e₁ := fun ⟨v, hv, h⟩ ↦ hγ0 (h ▸ hc0 he₁ v hv)
      have h2 : γ ∉ c '' e₂ := fun ⟨v, hv, h⟩ ↦ hγ0 (h ▸ hc0 he₂ v hv)
      rw [colorMult_eq_zero_of_notMem_image h1, colorMult_eq_zero_of_notMem_image h2]
  exact hneE (hleg he₁ he₂ hp)

theorem IsUniform.two_le_legitimateChromaticNumber {H : Hypergraph V} {n : ℕ}
    (hu : H.IsUniform n) (hne_col : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty)
    (hne : E(H).Nontrivial) : 2 ≤ H.legitimateChromaticNumber := by
  rw [le_legitimateChromaticNumber_iff hne_col]
  intro m hm hc
  exact hu.not_isKLegitimateColorable_one hne (hc.mono (by omega))

/-- On an `n`-uniform hypergraph with finite `V(H)`,
`2 ≤ H.legitimateChromaticNumber ↔ 2 ≤ E(H).ncard`. -/
theorem IsUniform.two_le_legitimateChromaticNumber_iff {H : Hypergraph V} {n : ℕ}
    (hu : H.IsUniform n) (hV : V(H).Finite) :
    2 ≤ H.legitimateChromaticNumber ↔ 2 ≤ E(H).ncard := by
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have hne_col : {k : ℕ | H.IsKLegitimateColorable k}.Nonempty :=
    ⟨H.order, isKLegitimateColorable_ncard_of_finite hV⟩
  rw [show (2 : ℕ) ≤ E(H).ncard ↔ 1 < E(H).ncard from by omega, Set.one_lt_ncard_iff hEfin]
  refine ⟨fun h2 ↦ ?_, fun ⟨e₁, e₂, he₁, he₂, hne⟩ ↦
    hu.two_le_legitimateChromaticNumber hne_col ⟨e₁, he₁, e₂, he₂, hne⟩⟩
  by_contra hnot
  have hsub : E(H).Subsingleton := fun e₁ he₁ e₂ he₂ ↦ by
    by_contra hne; exact hnot ⟨e₁, e₂, he₁, he₂, hne⟩
  have hle := legitimateChromaticNumber_le_one_of_subsingleton_edgeSet hsub
  omega

/-- Every `0`-uniform hypergraph has at most one hyperedge (`∅`) and satisfies
`H.legitimateChromaticNumber ≤ 1`. -/
theorem IsUniform.legitimateChromaticNumber_le_one_of_zero {H : Hypergraph V}
    (hu : H.IsUniform 0) : H.legitimateChromaticNumber ≤ 1 := by
  refine legitimateChromaticNumber_le_one_of_subsingleton_edgeSet fun e₁ he₁ e₂ he₂ ↦ ?_
  have h1 : e₁ = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he₁)).mp (hu.ncard_eq he₁)
  have h2 : e₂ = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he₂)).mp (hu.ncard_eq he₂)
  exact h1.trans h2.symm

/-- Every `n`-uniform hypergraph with `n ≤ 1` and `H.size = n` satisfies
`H.legitimateChromaticNumber ≤ 1`. -/
theorem IsUniform.legitimateChromaticNumber_le_one_of_le_one {H : Hypergraph V} {n : ℕ}
    (hu : H.IsUniform n) (hn : n ≤ 1) (hsize : H.size = n) :
    H.legitimateChromaticNumber ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact hu.legitimateChromaticNumber_le_one_of_zero
  · rw [size_def] at hsize
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hsize
    exact legitimateChromaticNumber_le_one_of_subsingleton_edgeSet (by rw [he]; simp)

end LegitimateColorings

section ErdosFaberLovasz

variable {U V C C' : Type*}

/-- A coloring `c : V → C` is a *strong* (rainbow-edge) coloring of `H` if `c` is injective on
every hyperedge `e ∈ E(H)`. -/
def IsStrongColoring (H : Hypergraph V) (c : V → C) : Prop :=
  ∀ e ∈ E(H), Set.InjOn c e

lemma isStrongColoring_def (H : Hypergraph V) (c : V → C) :
    H.IsStrongColoring c ↔ ∀ e ∈ E(H), Set.InjOn c e := Iff.rfl

@[simp, grind =]
theorem isStrongColoring_iff {H : Hypergraph V} {c : V → C} :
    H.IsStrongColoring c ↔ ∀ e ∈ E(H), Set.InjOn c e := Iff.rfl

/-- Strong coloring is equivalent to properly coloring all edges of `H.primalGraph`. -/
theorem isStrongColoring_iff_primalGraph {H : Hypergraph V} {c : V → C} :
    H.IsStrongColoring c ↔ ∀ ⦃u v : V⦄, H.primalGraph.Adj u v → c u ≠ c v := by
  refine ⟨fun hs _ _ hadj hcu ↦ ?_, fun hp e he u hu v hv hcu ↦ ?_⟩
  · obtain ⟨hne, e, he, hu, hv⟩ := primalGraph_adj.mp hadj
    exact hne ((hs e he) hu hv hcu)
  · by_contra huv
    exact hp (primalGraph_adj.mpr ⟨huv, e, he, hu, hv⟩) hcu

theorem bot_isStrongColoring (c : V → C) : (⊥ : Hypergraph V).IsStrongColoring c := by simp

theorem trivialOn_isStrongColoring (s : Set V) (c : V → C) :
    (trivialOn s).IsStrongColoring c := by simp

theorem IsStrongColoring.mono_subhypergraph {H₁ H₂ : Hypergraph V} {c : V → C}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.IsStrongColoring c) : H₁.IsStrongColoring c :=
  fun e he ↦ hc e (hsub.2 he)

theorem IsStrongColoring.congr {H : Hypergraph V} {c₁ c₂ : V → C} (heq : Set.EqOn c₁ c₂ V(H))
    (hc : H.IsStrongColoring c₁) : H.IsStrongColoring c₂ := by
  intro e he u hu v hv hcu
  have heV := H.subset_vertexSet_of_mem_edgeSet he
  rw [← heq (heV hu), ← heq (heV hv)] at hcu
  exact hc e he hu hv hcu

theorem IsStrongColoring.comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsStrongColoring c) (hf : Set.InjOn f (c '' V(H))) : H.IsStrongColoring (f ∘ c) := by
  intro e he u hu v hv hfc
  have heV := H.subset_vertexSet_of_mem_edgeSet he
  exact hc e he hu hv (hf (Set.mem_image_of_mem c (heV hu)) (Set.mem_image_of_mem c (heV hv)) hfc)

/-- A map `c : V → C` is a *`k`-strong coloring* of `H` if `c` is strong and
`(c '' V(H)).encard ≤ k`. -/
def IsKStrongColoring (H : Hypergraph V) (k : ℕ) (c : V → C) : Prop :=
  H.IsStrongColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞)

lemma isKStrongColoring_def (H : Hypergraph V) (k : ℕ) (c : V → C) :
    H.IsKStrongColoring k c ↔ H.IsStrongColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞) := Iff.rfl

@[grind =]
theorem isKStrongColoring_iff {H : Hypergraph V} {k : ℕ} {c : V → C} :
    H.IsKStrongColoring k c ↔ H.IsStrongColoring c ∧ (c '' V(H)).encard ≤ (k : ℕ∞) := Iff.rfl

theorem IsKStrongColoring.mono {H : Hypergraph V} {k₁ k₂ : ℕ} {c : V → C} (hk : k₁ ≤ k₂)
    (hc : H.IsKStrongColoring k₁ c) : H.IsKStrongColoring k₂ c :=
  ⟨hc.1, hc.2.trans (Nat.cast_le.mpr hk)⟩

/-- A hypergraph `H` is *strongly `k`-colorable* if some `c : V → ℕ` is strong on `H` and
satisfies `c v < k` for all `v ∈ V(H)`. -/
def IsKStrongColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, H.IsStrongColoring c ∧ ∀ v ∈ V(H), c v < k

lemma isKStrongColorable_def (H : Hypergraph V) (k : ℕ) :
    H.IsKStrongColorable k ↔ ∃ c : V → ℕ, H.IsStrongColoring c ∧ ∀ v ∈ V(H), c v < k := Iff.rfl

@[grind =]
theorem isKStrongColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.IsKStrongColorable k ↔ ∃ c : V → ℕ, H.IsStrongColoring c ∧ ∀ v ∈ V(H), c v < k := Iff.rfl

theorem IsKStrongColorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hc : H.IsKStrongColorable k₁) : H.IsKStrongColorable k₂ :=
  let ⟨c, hstr, hlt⟩ := hc; ⟨c, hstr, fun v hv ↦ lt_of_lt_of_le (hlt v hv) hk⟩

theorem IsKStrongColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.IsKStrongColorable k) : H₁.IsKStrongColorable k :=
  let ⟨c, hstr, hlt⟩ := hc; ⟨c, hstr.mono_subhypergraph hsub, fun v hv ↦ hlt v (hsub.1 hv)⟩

theorem IsKStrongColoring.isKStrongColorable {H : Hypergraph V} {k : ℕ} {c : V → C}
    (hc : H.IsKStrongColoring k c) : H.IsKStrongColorable k := by
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_le_coe hc.2
  have hle : (c '' V(H)).encard ≤ (Set.Iio k).encard := by rw [encard_Iio k]; exact hc.2
  obtain ⟨f, hpre, hinj⟩ := hfin.exists_injOn_of_encard_le hle
  exact ⟨f ∘ c, hc.1.comp_of_injOn hinj, fun v hv ↦ hpre (Set.mem_image_of_mem c hv)⟩

theorem isKStrongColorable_iff_encard {H : Hypergraph V} {k : ℕ} :
    H.IsKStrongColorable k ↔ ∃ c : V → ℕ, H.IsKStrongColoring k c := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ hc.isKStrongColorable⟩
  rintro ⟨c, hstr, hlt⟩
  exact ⟨c, hstr,
    (Set.encard_le_encard (by rintro _ ⟨v, hv, rfl⟩; exact hlt v hv)).trans_eq (encard_Iio k)⟩

theorem isKStrongColorable_iff_fin {H : Hypergraph V} {k : ℕ} (hk : 0 < k) :
    H.IsKStrongColorable k ↔ ∃ c : V → Fin k, H.IsStrongColoring c := by
  constructor
  · rintro ⟨c, hstr, hlt⟩
    let toFin : ℕ → Fin k := fun n ↦ ⟨n % k, Nat.mod_lt n hk⟩
    have hinj : Set.InjOn toFin (c '' V(H)) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      have hmod := congrArg Fin.val huv
      dsimp only [toFin] at hmod
      rwa [Nat.mod_eq_of_lt (hlt u hu), Nat.mod_eq_of_lt (hlt v hv)] at hmod
    exact ⟨toFin ∘ c, hstr.comp_of_injOn hinj⟩
  · rintro ⟨c, hstr⟩
    exact ⟨Fin.val ∘ c, fun e he u hu v hv hcu ↦ hstr e he hu hv (Fin.ext hcu),
      fun v _ ↦ (c v).isLt⟩

/-- Strong `k`-colorability of `H` is equivalent to `SimpleGraph.Colorable` of
`H.primalGraph.induce V(H)` for every `k : ℕ`. -/
theorem isKStrongColorable_iff_primalGraph_colorable {H : Hypergraph V} {k : ℕ} :
    H.IsKStrongColorable k ↔ (H.primalGraph.induce V(H)).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hstr, hlt⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v : V(H) ↦ ⟨c v.1, hlt v.1 v.2⟩) ?_⟩
    intro u v hadj heq
    rw [SimpleGraph.induce_adj, primalGraph_adj] at hadj
    obtain ⟨hne, e, he, hu, hv⟩ := hadj
    exact hne ((hstr e he) hu hv (congrArg Fin.val heq))
  · rintro ⟨f⟩
    refine ⟨fun v ↦ if hv : v ∈ V(H) then (f ⟨v, hv⟩).val else 0, ?_, fun v hv ↦ by
      simp only [hv, ↓reduceDIte]; exact (f ⟨v, hv⟩).isLt⟩
    intro e he u hu v hv hcu
    have huV := H.mem_vertexSet_of_mem_edgeSet he hu
    have hvV := H.mem_vertexSet_of_mem_edgeSet he hv
    simp only [huV, hvV, ↓reduceDIte] at hcu
    by_contra huv
    exact f.valid (SimpleGraph.induce_adj.mpr (primalGraph_adj.mpr ⟨huv, e, he, hu, hv⟩))
      (Fin.ext hcu)

theorem isKStrongColorable_zero_iff {H : Hypergraph V} :
    H.IsKStrongColorable 0 ↔ V(H) = ∅ := by
  rw [isKStrongColorable_iff_primalGraph_colorable, SimpleGraph.colorable_zero_iff, isEmpty_subtype]
  exact Set.eq_empty_iff_forall_notMem.symm

private theorem iso_isKStrongColorable_mp {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H)
    {k : ℕ} (hc : G.IsKStrongColorable k) : H.IsKStrongColorable k := by
  classical
  obtain ⟨c, hstr, hlt⟩ := hc
  refine ⟨fun w ↦ if hw : w ∈ V(H) then c (φ.toEquiv.symm ⟨w, hw⟩ : U) else 0, ?_, fun w hw ↦ by
    simp only [hw, ↓reduceDIte]; exact hlt _ (φ.toEquiv.symm ⟨w, hw⟩).2⟩
  intro f hf u hu v hv hcu
  have huV := H.mem_vertexSet_of_mem_edgeSet hf hu
  have hvV := H.mem_vertexSet_of_mem_edgeSet hf hv
  simp only [huV, hvV, ↓reduceDIte] at hcu
  have heq := hstr (φ.symm.mapSet f) (φ.symm_mapSet_mem_edgeSet hf)
    (φ.symm.apply_mem_mapSet_iff.mpr hu) (φ.symm.apply_mem_mapSet_iff.mpr hv) hcu
  exact congrArg Subtype.val (φ.toEquiv.symm.injective (Subtype.ext heq))

theorem Iso.isKStrongColorable_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H)
    {k : ℕ} : G.IsKStrongColorable k ↔ H.IsKStrongColorable k :=
  ⟨iso_isKStrongColorable_mp φ, iso_isKStrongColorable_mp φ.symm⟩

private lemma iso_isBounded_mp {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) {s : ℕ} (hb : X.IsBounded s) : Y.IsBounded s := by
  intro f hf
  rw [← ψ.map_edgeSet] at hf
  obtain ⟨e, he, rfl⟩ := hf
  have hsub := X.subset_vertexSet_of_mem_edgeSet he
  rw [finite_mapSet_iff ψ.toEquiv hsub, ncard_mapSet ψ.toEquiv hsub]
  exact hb e he

private lemma iso_isBounded_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) {s : ℕ} :
    G.IsBounded s ↔ H.IsBounded s := ⟨iso_isBounded_mp φ, iso_isBounded_mp φ.symm⟩

private lemma iso_sUnion_eq_mp {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) (hX : ⋃₀ E(X) = V(X)) : ⋃₀ E(Y) = V(Y) := by
  refine Set.Subset.antisymm Y.sUnion_edgeSet_subset_vertexSet fun w hw ↦ ?_
  have hxV : (ψ.toEquiv.symm ⟨w, hw⟩ : A) ∈ ⋃₀ E(X) := by
    rw [hX]; exact (ψ.toEquiv.symm ⟨w, hw⟩).2
  obtain ⟨e, he, hxe⟩ := hxV
  exact ⟨ψ.mapSet e, ψ.mapSet_mem_edgeSet he, ψ.mem_mapSet_iff.mpr ⟨hw, hxe⟩⟩

private lemma iso_sUnion_eq_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) :
    ⋃₀ E(G) = V(G) ↔ ⋃₀ E(H) = V(H) := ⟨iso_sUnion_eq_mp φ, iso_sUnion_eq_mp φ.symm⟩

/-- **Erdős–Faber–Lovász Conjecture at parameter `n`**: every finite linear `n`-bounded hypergraph
`H : Hypergraph (Fin m)` with `H.size ≤ n` and no isolated vertices (`⋃₀ E(H) = V(H)`) is
strongly `n`-colorable. -/
def ErdosFaberLovaszAt (n : ℕ) : Prop :=
  ∀ (m : ℕ) (H : Hypergraph (Fin m)),
    H.IsLinear → H.IsBounded n → H.size ≤ n → ⋃₀ E(H) = V(H) → H.IsKStrongColorable n

lemma erdosFaberLovaszAt_def (n : ℕ) :
    ErdosFaberLovaszAt n =
      ∀ (m : ℕ) (H : Hypergraph (Fin m)),
        H.IsLinear → H.IsBounded n → H.size ≤ n → ⋃₀ E(H) = V(H) → H.IsKStrongColorable n :=
  rfl

@[simp, grind =]
lemma erdosFaberLovaszAt_iff_fin (n : ℕ) :
    ErdosFaberLovaszAt n ↔
      ∀ (m : ℕ) (H : Hypergraph (Fin m)),
        H.IsLinear → H.IsBounded n → H.size ≤ n → ⋃₀ E(H) = V(H) → H.IsKStrongColorable n :=
  Iff.rfl

private def trimIsolated (H : Hypergraph V) : Hypergraph V where
  vertexSet := ⋃₀ E(H)
  edgeSet := E(H)
  subset_vertexSet_of_mem_edgeSet' _ he := Set.subset_sUnion_of_mem he

/-- Universe-polymorphic elimination of `Hypergraph.ErdosFaberLovaszAt` for hypergraphs without
isolated vertices. -/
theorem ErdosFaberLovaszAt.isKStrongColorable_of_sUnion_eq.{u} {n : ℕ}
    (h : ErdosFaberLovaszAt n) {V : Type u} {H : Hypergraph V} (hlin : H.IsLinear)
    (hb : H.IsBounded n) (hE : E(H).Finite) (hsize : H.size ≤ n) (hnoiso : ⋃₀ E(H) = V(H)) :
    H.IsKStrongColorable n := by
  have hV : V(H).Finite := hnoiso ▸ hE.sUnion fun e he ↦ hb.finite_of_mem he
  let φ := H.transportToUnivIso hV.equivFin
  have h' := h _ (H.transportToUniv hV.equivFin) (φ.isLinear_iff.mp hlin)
    ((iso_isBounded_iff φ).mp hb) (by rwa [← φ.size_eq]) ((iso_sUnion_eq_iff φ).mp hnoiso)
  exact φ.isKStrongColorable_iff.mpr h'

/-- Universe-polymorphic elimination of `Hypergraph.ErdosFaberLovaszAt` for `1 ≤ n` without
isolated-vertex or vertex-finiteness hypotheses. -/
theorem ErdosFaberLovaszAt.isKStrongColorable.{u} {n : ℕ} (h : ErdosFaberLovaszAt n)
    (hn : 1 ≤ n) {V : Type u} {H : Hypergraph V} (hlin : H.IsLinear) (hb : H.IsBounded n)
    (hE : E(H).Finite) (hsize : H.size ≤ n) : H.IsKStrongColorable n := by
  classical
  let H' : Hypergraph V := trimIsolated H
  have hlin' : H'.IsLinear := by
    rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne; exact hlin.inter_subsingleton he₁ he₂ hne
  have hb' : H'.IsBounded n := by rw [isBounded_def]; exact hb
  obtain ⟨c, hstr, hlt⟩ := h.isKStrongColorable_of_sUnion_eq hlin' hb' hE hsize rfl
  refine ⟨fun v ↦ if v ∈ ⋃₀ E(H) then c v else 0, ?_, fun v _ ↦ ?_⟩
  · intro e he u hu v hv hcu
    have hue : u ∈ ⋃₀ E(H) := Set.subset_sUnion_of_mem he hu
    have hve : v ∈ ⋃₀ E(H) := Set.subset_sUnion_of_mem he hv
    dsimp only at hcu
    split_ifs at hcu
    exact hstr e he hu hv hcu
  · dsimp only
    split_ifs with hv
    · exact hlt v hv
    · exact hn

/-- Universe-polymorphic characterization of `Hypergraph.ErdosFaberLovaszAt`. -/
theorem erdosFaberLovaszAt_iff.{u} {n : ℕ} :
    ErdosFaberLovaszAt n ↔
      ∀ (V : Type u) (H : Hypergraph V),
        H.IsLinear → H.IsBounded n → E(H).Finite → H.size ≤ n →
          ⋃₀ E(H) = V(H) → H.IsKStrongColorable n := by
  refine ⟨fun h V H hlin hb hE hsize hnoiso ↦
    h.isKStrongColorable_of_sUnion_eq hlin hb hE hsize hnoiso, fun h m H hlin hb hsize hnoiso ↦ ?_⟩
  let eEquiv : V(H) ≃ V(H.image ULift.up.{u}) :=
    { toFun := fun x ↦ ⟨ULift.up x.1, Set.mem_image_of_mem ULift.up x.2⟩
      invFun := fun y ↦ ⟨y.1.down, by
        obtain ⟨x, hx, hxy⟩ := y.2; exact (congrArg ULift.down hxy) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have himg : ∀ e ∈ E(H), mapSet eEquiv e = ULift.up '' e := fun e he ↦ by
    ext y; simp only [mem_mapSet_iff, Set.mem_image, Equiv.coe_fn_mk, Subtype.exists, eEquiv]
    exact ⟨fun ⟨x, _, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx, hx, hxy⟩⟩
  let φ : H.Iso (H.image ULift.up.{u}) :=
    { toEquiv := eEquiv
      map_edgeSet' := by
        ext f; simp only [Set.mem_image, image_edgeSet]
        exact ⟨fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).symm.trans hf⟩,
          fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).trans hf⟩⟩ }
  have hEfin : E(H.image ULift.up.{u}).Finite := (Set.toFinite _).image _
  have h' := h (ULift.{u} (Fin m)) (H.image ULift.up.{u}) (φ.isLinear_iff.mp hlin)
    ((iso_isBounded_iff φ).mp hb) hEfin (by rwa [← φ.size_eq]) ((iso_sUnion_eq_iff φ).mp hnoiso)
  exact φ.isKStrongColorable_iff.mpr h'

/-- Universe-polymorphic characterization of `Hypergraph.ErdosFaberLovaszAt` for `1 ≤ n`
without isolated-vertex or vertex-finiteness hypotheses. -/
theorem erdosFaberLovaszAt_iff_of_pos.{u} {n : ℕ} (hn : 1 ≤ n) :
    ErdosFaberLovaszAt n ↔
      ∀ (V : Type u) (H : Hypergraph V),
        H.IsLinear → H.IsBounded n → E(H).Finite → H.size ≤ n → H.IsKStrongColorable n := by
  refine ⟨fun h V H hlin hb hE hsize ↦ h.isKStrongColorable hn hlin hb hE hsize, fun h ↦ ?_⟩
  rw [erdosFaberLovaszAt_iff.{u}]
  exact fun V H hlin hb hE hsize _ ↦ h V H hlin hb hE hsize

/-- Exact-size equivalence (`H.size = n`) for `Hypergraph.ErdosFaberLovaszAt` when `1 ≤ n`. -/
theorem erdosFaberLovaszAt_iff_size_eq.{u} {n : ℕ} (hn : 1 ≤ n) :
    ErdosFaberLovaszAt n ↔
      ∀ (V : Type u) (H : Hypergraph V),
        H.IsLinear → H.IsBounded n → E(H).Finite → H.size = n →
          ⋃₀ E(H) = V(H) → H.IsKStrongColorable n := by
  rw [erdosFaberLovaszAt_iff.{u}]
  refine ⟨fun h V H hlin hb hE hsize hnoiso ↦ h V H hlin hb hE hsize.le hnoiso,
    fun h V H hlin hb hE hsize hnoiso ↦ ?_⟩
  let d : ℕ := n - H.size
  let sing : Fin d → Set (V ⊕ ULift.{u} (Fin d)) := fun i ↦ {Sum.inr (ULift.up i)}
  let E_sing : Set (Set (V ⊕ ULift.{u} (Fin d))) := Set.range sing
  let E' := (Set.image Sum.inl '' E(H)) ∪ E_sing
  let H' : Hypergraph (V ⊕ ULift.{u} (Fin d)) :=
    { vertexSet := ⋃₀ E', edgeSet := E',
      subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he }
  have hsing_inj : Function.Injective sing := fun i j hij ↦ by
    have hmem : Sum.inr (ULift.up i) ∈ sing j := hij ▸ Set.mem_singleton _
    exact ULift.up_injective (Sum.inr.inj (Set.mem_singleton_iff.mp hmem))
  have hdisj_E : Disjoint (Set.image Sum.inl '' E(H)) E_sing := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨i, hi⟩
    have hmem : Sum.inr (ULift.up i) ∈ Sum.inl '' e := hi ▸ Set.mem_singleton _
    rcases hmem with ⟨_, -, hbad⟩
    exact Sum.inl_ne_inr hbad
  have hlin' : H'.IsLinear := by
    rw [isLinear_def]; rintro f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
    rcases hf₁ with ⟨e₁, he₁, rfl⟩ | ⟨i, rfl⟩ <;> rcases hf₂ with ⟨e₂, he₂, rfl⟩ | ⟨j, rfl⟩
    · rcases hx₁ with ⟨x₀, hx₀e₁, rfl⟩; rcases hx₂ with ⟨x₀', hx₀'e₂, hx₀eq⟩
      rcases hy₁ with ⟨y₀, hy₀e₁, rfl⟩; rcases hy₂ with ⟨y₀', hy₀'e₂, hy₀eq⟩
      rw [hlin.inter_subsingleton he₁ he₂ (fun heq ↦ hne (congrArg _ heq))
        ⟨hx₀e₁, Sum.inl.inj hx₀eq ▸ hx₀'e₂⟩ ⟨hy₀e₁, Sum.inl.inj hy₀eq ▸ hy₀'e₂⟩]
    · rcases hx₁ with ⟨_, -, hbad⟩; exact (Sum.inl_ne_inr (hbad.trans hx₂)).elim
    · rcases hx₂ with ⟨_, -, hbad⟩; exact (Sum.inl_ne_inr (hbad.trans hx₁)).elim
    · exact hx₁.trans hy₁.symm
  have hb' : H'.IsBounded n := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hb.finite_of_mem he).image _,
        (Set.ncard_image_le (hb.finite_of_mem he)).trans (hb.ncard_le he)⟩
    · exact ⟨Set.finite_singleton _, by simpa [sing] using hn⟩
  have hsize' : H'.size = n := by
    rw [size_def]; change E'.ncard = n
    rw [Set.ncard_union_eq hdisj_E (hE.image _) (Set.finite_range _),
      (Set.image_injective.mpr Sum.inl_injective).injOn.ncard_image,
      Set.ncard_range_of_injective hsing_inj, Nat.card_fin, ← size_def]
    omega
  obtain ⟨c', hstr', hlt'⟩ := h _ H' hlin' hb' ((hE.image _).union (Set.finite_range _)) hsize' rfl
  refine ⟨c' ∘ Sum.inl, fun e he u hu v hv hcu ↦
    Sum.inl.inj (hstr' _ (Or.inl ⟨e, he, rfl⟩) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hcu), fun v hv ↦ ?_⟩
  rw [← hnoiso] at hv; obtain ⟨e, he, hve⟩ := hv
  exact hlt' (Sum.inl v) ⟨Sum.inl '' e, Or.inl ⟨e, he, rfl⟩, ⟨v, hve, rfl⟩⟩

/-- **Erdős–Faber–Lovász Conjecture**: `ErdosFaberLovaszAt n` holds for all `n : ℕ`. -/
def ErdosFaberLovaszConjecture : Prop := ∀ n : ℕ, ErdosFaberLovaszAt n

lemma erdosFaberLovaszConjecture_def :
    ErdosFaberLovaszConjecture = ∀ n : ℕ, ErdosFaberLovaszAt n := rfl

@[simp, grind =]
lemma erdosFaberLovaszConjecture_iff_fin :
    ErdosFaberLovaszConjecture ↔ ∀ n : ℕ, ErdosFaberLovaszAt n := Iff.rfl

theorem erdosFaberLovaszConjecture_iff.{u} :
    ErdosFaberLovaszConjecture ↔
      ∀ n : ℕ, ∀ (V : Type u) (H : Hypergraph V),
        H.IsLinear → H.IsBounded n → E(H).Finite → H.size ≤ n →
          ⋃₀ E(H) = V(H) → H.IsKStrongColorable n :=
  forall_congr' fun _ ↦ erdosFaberLovaszAt_iff.{u}

/-- Base case `n = 0` of the Erdős–Faber–Lovász conjecture. -/
theorem erdosFaberLovaszAt_zero : ErdosFaberLovaszAt 0 := by
  intro m H _ _ hsize hnoiso
  have h0 : E(H).ncard = 0 := Nat.eq_zero_of_le_zero (by simpa [size_def] using hsize)
  have hemp : E(H) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(H))).mp h0
  rw [isKStrongColorable_zero_iff, ← hnoiso, hemp, Set.sUnion_empty]

theorem erdosFaberLovaszConjecture_iff_pos :
    ErdosFaberLovaszConjecture ↔ ∀ n : ℕ, 1 ≤ n → ErdosFaberLovaszAt n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact erdosFaberLovaszAt_zero
  · exact h n hn

/-- Base case `n = 1` of the Erdős–Faber–Lovász conjecture. -/
theorem erdosFaberLovaszAt_one : ErdosFaberLovaszAt 1 := by
  intro m H _ hb _ _
  refine ⟨fun _ ↦ 0, fun e he ↦ ?_, fun _ _ ↦ Nat.zero_lt_one⟩
  exact Set.Subsingleton.injOn ((Set.ncard_le_one (hb.finite_of_mem he)).mp (hb.ncard_le he)) _

/-- Base case `n = 2` of the Erdős–Faber–Lovász conjecture. -/
theorem erdosFaberLovaszAt_two : ErdosFaberLovaszAt 2 := by
  classical
  intro m H _ hb hsize _
  have hE : E(H).Finite := Set.toFinite E(H)
  rw [size_def] at hsize
  rcases Nat.lt_or_eq_of_le hsize with hlt | heq
  · rcases (Set.ncard_le_one_iff_eq hE).mp (by omega : E(H).ncard ≤ 1) with hemp | ⟨e, he_eq⟩
    · exact ⟨fun _ ↦ 0, fun e he ↦ False.elim (by simp [hemp] at he),
        fun _ _ ↦ (by decide : 0 < 2)⟩
    · have heE : e ∈ E(H) := by rw [he_eq]; exact Set.mem_singleton e
      obtain ⟨f, hpre, hinj⟩ :=
        exists_injOn_Iio_of_ncard_le (hb.finite_of_mem heE) (hb.ncard_le heE)
      refine ⟨fun v ↦ if v ∈ e then f v else 0, fun e' he' ↦ ?_, fun v _ ↦ ?_⟩
      · have he'eq : e' = e := by rw [he_eq] at he'; exact he'
        subst he'eq; exact hinj.congr fun v hv ↦ by simp [hv]
      · dsimp only; split_ifs with hv
        · exact hpre hv
        · decide
  · obtain ⟨e₁, e₂, hne, hEeq⟩ :=
      Finset.card_eq_two.mp (by rw [← Set.ncard_eq_toFinset_card E(H) hE]; exact heq)
    have hEset : E(H) = {e₁, e₂} := by rw [← hE.coe_toFinset, hEeq]; simp
    have he₁ : e₁ ∈ E(H) := by rw [hEset]; exact Or.inl rfl
    have he₂ : e₂ ∈ E(H) := by rw [hEset]; exact Or.inr rfl
    by_cases hinter : (e₁ ∩ e₂).Nonempty
    · obtain ⟨x, hx₁, hx₂⟩ := hinter
      refine ⟨fun v ↦ if v = x then 0 else 1, fun e he u hu v hv hcu ↦ ?_, fun v _ ↦ by
        dsimp only; split_ifs <;> decide⟩
      have hxmem : x ∈ e := by
        rcases (show e = e₁ ∨ e = e₂ by simpa [hEset] using he) with rfl | rfl <;> assumption
      by_cases hux : u = x <;> by_cases hvx : v = x
      · exact hux.trans hvx.symm
      · simp [hux, hvx] at hcu
      · simp [hux, hvx] at hcu
      · by_contra huv
        have hsub : {x, u, v} ⊆ e := by rintro z (rfl | rfl | rfl) <;> assumption
        have h3 : ({x, u, v} : Set (Fin m)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hux, Ne.symm hvx]), Set.ncard_pair huv]
        have := Set.ncard_le_ncard hsub (hb.finite_of_mem he)
        have := hb.ncard_le he
        omega
    · have hdisj : Disjoint e₁ e₂ :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
      obtain ⟨f₁, hpre₁, hinj₁⟩ :=
        exists_injOn_Iio_of_ncard_le (hb.finite_of_mem he₁) (hb.ncard_le he₁)
      obtain ⟨f₂, hpre₂, hinj₂⟩ :=
        exists_injOn_Iio_of_ncard_le (hb.finite_of_mem he₂) (hb.ncard_le he₂)
      refine ⟨fun v ↦ if v ∈ e₁ then f₁ v else if v ∈ e₂ then f₂ v else 0,
        fun e he ↦ ?_, fun v _ ↦ ?_⟩
      · rcases (show e = e₁ ∨ e = e₂ by simpa [hEset] using he) with rfl | rfl
        · exact hinj₁.congr fun v hv ↦ by simp [hv]
        · exact hinj₂.congr fun v hv ↦ by simp [hv, Set.disjoint_right.mp hdisj hv]
      · dsimp only; split_ifs with h1 h2
        · exact hpre₁ h1
        · exact hpre₂ h2
        · decide

theorem erdosFaberLovaszAt_of_le_two {n : ℕ} (hn : n ≤ 2) : ErdosFaberLovaszAt n := by
  match n with
  | 0 => exact erdosFaberLovaszAt_zero
  | 1 => exact erdosFaberLovaszAt_one
  | 2 => exact erdosFaberLovaszAt_two

/-- Base case `n = 3` of the Erdős–Faber–Lovász conjecture. -/
theorem erdosFaberLovaszAt_three : ErdosFaberLovaszAt 3 := by
  classical
  intro m H hlin hb hsize _
  have hEfin : E(H).Finite := Set.toFinite E(H)
  let E₀ : Finset (Set (Fin m)) := hEfin.toFinset
  have hE₀card : E₀.card ≤ 3 := by
    rw [← Set.ncard_eq_toFinset_card E(H) hEfin]; simpa [size_def] using hsize
  let S : Set (Fin m) := {v | ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂}
  have hS_le : S.ncard ≤ 3 := by
    rcases Nat.lt_or_ge E₀.card 2 with h01 | h23
    · have hS0 : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v ⟨e₁, he₁, e₂, he₂, hne, _⟩ ↦ by
        have h2c : 2 ≤ E₀.card := Finset.one_lt_card.mpr
          ⟨e₁, hEfin.mem_toFinset.mpr he₁, e₂, hEfin.mem_toFinset.mpr he₂, hne⟩
        omega
      rw [hS0, Set.ncard_empty]; exact Nat.zero_le 3
    · rcases eq_or_lt_of_le h23 with h2 | hgt2
      · obtain ⟨e₁, e₂, hne, hEeq⟩ := Finset.card_eq_two.mp h2.symm
        have he₁ : e₁ ∈ E(H) := hEfin.mem_toFinset.mp (show e₁ ∈ E₀ by rw [hEeq]; simp)
        have he₂ : e₂ ∈ E(H) := hEfin.mem_toFinset.mp (show e₂ ∈ E₀ by rw [hEeq]; simp)
        have hsub : S ⊆ e₁ ∩ e₂ := by
          rintro v ⟨a, ha, b, hb, hab, hva, hvb⟩
          have ha' : a = e₁ ∨ a = e₂ := by
            have hm : a ∈ E₀ := hEfin.mem_toFinset.mpr ha; rw [hEeq] at hm; simpa using hm
          have hb' : b = e₁ ∨ b = e₂ := by
            have hm : b ∈ E₀ := hEfin.mem_toFinset.mpr hb; rw [hEeq] at hm; simpa using hm
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨hva, hvb⟩
          · exact ⟨hvb, hva⟩
          · exact (hab rfl).elim
        exact (Set.ncard_le_ncard hsub).trans
          (((Set.ncard_le_one (Set.toFinite _)).mpr
            (hlin.inter_subsingleton he₁ he₂ hne)).trans (by decide))
      · obtain ⟨e₁, e₂, e₃, h12, h13, h23', hEeq⟩ :=
          Finset.card_eq_three.mp (by omega : E₀.card = 3)
        have he₁ : e₁ ∈ E(H) := hEfin.mem_toFinset.mp (show e₁ ∈ E₀ by rw [hEeq]; simp)
        have he₂ : e₂ ∈ E(H) := hEfin.mem_toFinset.mp (show e₂ ∈ E₀ by rw [hEeq]; simp)
        have he₃ : e₃ ∈ E(H) := hEfin.mem_toFinset.mp (show e₃ ∈ E₀ by rw [hEeq]; simp)
        have hsub : S ⊆ (e₁ ∩ e₂) ∪ (e₂ ∩ e₃) ∪ (e₁ ∩ e₃) := by
          rintro v ⟨a, ha, b, hb, hab, hva, hvb⟩
          have ha' : a = e₁ ∨ a = e₂ ∨ a = e₃ := by
            have hm : a ∈ E₀ := hEfin.mem_toFinset.mpr ha; rw [hEeq] at hm; simpa using hm
          have hb' : b = e₁ ∨ b = e₂ ∨ b = e₃ := by
            have hm : b ∈ E₀ := hEfin.mem_toFinset.mpr hb; rw [hEeq] at hm; simpa using hm
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl (Or.inl ⟨hva, hvb⟩)
          · exact Or.inr ⟨hva, hvb⟩
          · exact Or.inl (Or.inl ⟨hvb, hva⟩)
          · exact (hab rfl).elim
          · exact Or.inl (Or.inr ⟨hva, hvb⟩)
          · exact Or.inr ⟨hvb, hva⟩
          · exact Or.inl (Or.inr ⟨hvb, hva⟩)
          · exact (hab rfl).elim
        calc S.ncard ≤ ((e₁ ∩ e₂) ∪ (e₂ ∩ e₃) ∪ (e₁ ∩ e₃)).ncard := Set.ncard_le_ncard hsub
          _ ≤ ((e₁ ∩ e₂) ∪ (e₂ ∩ e₃)).ncard + (e₁ ∩ e₃).ncard := Set.ncard_union_le _ _
          _ ≤ (e₁ ∩ e₂).ncard + (e₂ ∩ e₃).ncard + (e₁ ∩ e₃).ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
          _ ≤ 1 + 1 + 1 := by
            gcongr
            · exact (Set.ncard_le_one (Set.toFinite _)).mpr (hlin.inter_subsingleton he₁ he₂ h12)
            · exact (Set.ncard_le_one (Set.toFinite _)).mpr (hlin.inter_subsingleton he₂ he₃ h23')
            · exact (Set.ncard_le_one (Set.toFinite _)).mpr (hlin.inter_subsingleton he₁ he₃ h13)
  obtain ⟨fS, hfS_pre, hfS_inj⟩ := exists_injOn_Iio_of_ncard_le (Set.toFinite S) hS_le
  have hex_g : ∀ e ∈ E(H), ∃ g : Fin m → ℕ,
      e \ S ⊆ g ⁻¹' (Set.Iio 3 \ (fS '' (e ∩ S))) ∧ Set.InjOn g (e \ S) := by
    intro e he
    have hdiff : e \ (e ∩ S) = e \ S := by ext x; simp
    have hsum_e : (e \ S).encard + (e ∩ S).encard = e.encard := by
      rw [← hdiff]; exact Set.encard_sdiff_add_encard_of_subset Set.inter_subset_left
    have hsum_3 : (Set.Iio 3 \ (fS '' (e ∩ S))).encard + (fS '' (e ∩ S)).encard =
        (Set.Iio 3).encard :=
      Set.encard_sdiff_add_encard_of_subset
        (by rintro _ ⟨v, ⟨_, hvS⟩, rfl⟩; exact hfS_pre hvS)
    have hfin_eS : (e ∩ S).encard ≠ ⊤ := (Set.toFinite (e ∩ S)).encard_lt_top.ne
    have he_le : e.encard ≤ (Set.Iio 3).encard := by
      rw [encard_Iio 3, ← (hb.finite_of_mem he).cast_ncard_eq]
      exact Nat.cast_le.mpr (hb.ncard_le he)
    have hle_diff : (e \ S).encard ≤ (Set.Iio 3 \ (fS '' (e ∩ S))).encard := by
      have hadd : (e \ S).encard + (e ∩ S).encard ≤
          (Set.Iio 3 \ (fS '' (e ∩ S))).encard + (e ∩ S).encard := calc
        (e \ S).encard + (e ∩ S).encard = e.encard := hsum_e
        _ ≤ (Set.Iio 3).encard := he_le
        _ = (Set.Iio 3 \ (fS '' (e ∩ S))).encard + (fS '' (e ∩ S)).encard := hsum_3.symm
        _ ≤ (Set.Iio 3 \ (fS '' (e ∩ S))).encard + (e ∩ S).encard := by
          gcongr; exact Set.encard_image_le _ _
      exact (ENat.add_le_add_iff_right hfin_eS).mp hadd
    exact (Set.toFinite (e \ S)).exists_injOn_of_encard_le hle_diff
  choose g hg_pre hg_inj using hex_g
  let c : Fin m → ℕ := fun v ↦
    if v ∈ S then fS v else if hv : ∃ e ∈ E(H), v ∈ e then g hv.choose hv.choose_spec.1 v else 0
  have hc_notS : ∀ {e : Set (Fin m)} (he : e ∈ E(H)) {v : Fin m}, v ∈ e → v ∉ S →
      c v = g e he v := by
    intro e he v hve hvS
    have hvE : ∃ e' ∈ E(H), v ∈ e' := ⟨e, he, hve⟩
    have hce : hvE.choose = e := by
      by_contra hne; exact hvS ⟨hvE.choose, hvE.choose_spec.1, e, he, hne, hvE.choose_spec.2, hve⟩
    dsimp [c]; simp only [hvS, ↓reduceIte, hvE, ↓reduceDIte]; congr 1
  refine ⟨c, fun e he u hu v hv hcu ↦ ?_, fun v _ ↦ ?_⟩
  · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact hfS_inj huS hvS (by simpa [c, huS, hvS] using hcu)
    · have hmem : fS u ∈ Set.Iio 3 \ (fS '' (e ∩ S)) := by
        rw [← show c u = fS u by simp [c, huS], hcu, hc_notS he hv hvS]
        exact hg_pre e he ⟨hv, hvS⟩
      exact absurd ⟨u, ⟨hu, huS⟩, rfl⟩ hmem.2
    · have hmem : fS v ∈ Set.Iio 3 \ (fS '' (e ∩ S)) := by
        rw [← show c v = fS v by simp [c, hvS], ← hcu, hc_notS he hu huS]
        exact hg_pre e he ⟨hu, huS⟩
      exact absurd ⟨v, ⟨hv, hvS⟩, rfl⟩ hmem.2
    · rw [hc_notS he hu huS, hc_notS he hv hvS] at hcu
      exact hg_inj e he ⟨hu, huS⟩ ⟨hv, hvS⟩ hcu
  · dsimp [c]; split_ifs with hvS hvE
    · exact hfS_pre hvS
    · exact (hg_pre _ hvE.choose_spec.1 ⟨hvE.choose_spec.2, hvS⟩).1
    · decide

theorem erdosFaberLovaszAt_of_le_three {n : ℕ} (hn : n ≤ 3) : ErdosFaberLovaszAt n := by
  match n with
  | 0 => exact erdosFaberLovaszAt_zero
  | 1 => exact erdosFaberLovaszAt_one
  | 2 => exact erdosFaberLovaszAt_two
  | 3 => exact erdosFaberLovaszAt_three

end ErdosFaberLovasz

section Witnesses

private lemma ne_of_mem_notMem {α : Type*} {s t : Set α} (x : α) (hx1 : x ∈ s) (hx2 : x ∉ t) :
    s ≠ t := fun h ↦ hx2 (h ▸ hx1)

private lemma ncard_three {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

private lemma colorMult_finset_sum {V : Type*} (c : V → ℕ) (f : Finset V) (γ : ℕ) :
    colorMult c (f : Set V) γ = ∑ v ∈ f, (if c v = γ then 1 else 0) := by
  classical
  have hset : ({v ∈ (f : Set V) | c v = γ} : Set V) =
      ((f.filter fun v ↦ c v = γ : Finset V) : Set V) := by
    ext v; simp
  rw [colorMult_def, hset, Set.ncard_coe_finset, Finset.card_filter]

private lemma colorMult_pair {V : Type*} (c : V → ℕ) {a b : V} (hab : a ≠ b) (γ : ℕ) :
    colorMult c ({a, b} : Set V) γ = (if c a = γ then 1 else 0) + (if c b = γ then 1 else 0) := by
  classical
  have h : ({a, b} : Set V) = (({a, b} : Finset V) : Set V) := by simp
  rw [h, colorMult_finset_sum, Finset.sum_pair hab]

private lemma colorMult_triple {V : Type*} (c : V → ℕ) {a b d : V} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (γ : ℕ) : colorMult c ({a, b, d} : Set V) γ =
      (if c a = γ then 1 else 0) + (if c b = γ then 1 else 0) + (if c d = γ then 1 else 0) := by
  classical
  have h : ({a, b, d} : Set V) = (({a, b, d} : Finset V) : Set V) := by simp
  rw [h, colorMult_finset_sum, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]
  omega

/-- Positive `[Nontrivial]` witnesses for `legitimateChromaticNumber` on `Fin 2`, `Fin 3`, and
`Fin 6`. -/
theorem exists_legitimateChromaticNumber_witnesses :
    (∃ H : Hypergraph (Fin 2), H.IsUniform 1 ∧ H.size = 1 ∧ H.legitimateChromaticNumber = 1) ∧
    (∃ H : Hypergraph (Fin 3), H.IsUniform 2 ∧ H.IsLinear ∧ H.size = 2 ∧
      H.legitimateChromaticNumber = 2) ∧
    (∃ H : Hypergraph (Fin 6), H.IsUniform 3 ∧ H.IsLinear ∧ H.size = 3 ∧
      H.legitimateChromaticNumber = 2) := by
  let H₁ : Hypergraph (Fin 2) := ⟨Set.univ, {{0}}, fun _ _ ↦ Set.subset_univ _⟩
  let H₂ : Hypergraph (Fin 3) := ⟨Set.univ, {{0, 1}, {1, 2}}, fun _ _ ↦ Set.subset_univ _⟩
  let H₃ : Hypergraph (Fin 6) :=
    ⟨Set.univ, {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}, fun _ _ ↦ Set.subset_univ _⟩
  have h1u : H₁.IsUniform 1 := fun e he ↦ by
    rw [show e = {0} from he]; exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  have h1s : H₁.size = 1 := by simp [size_def, H₁]
  have h2u : H₂.IsUniform 2 := fun e he ↦ by
    rcases he with rfl | rfl <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  have h2s : H₂.size = 2 := by
    rw [size_def]; exact Set.ncard_pair (ne_of_mem_notMem (0 : Fin 3) (by simp) (by simp))
  have h3u : H₃.IsUniform 3 := fun e he ↦ by
    rcases he with rfl | rfl | rfl <;>
      exact ⟨Set.toFinite _, ncard_three (by decide) (by decide) (by decide)⟩
  have h3s : H₃.size = 3 := by
    rw [size_def]; change ({({0, 1, 2} : Set (Fin 6)), {0, 3, 4}, {1, 3, 5}} : Set _).ncard = 3
    exact ncard_three (ne_of_mem_notMem (1 : Fin 6) (by simp) (by simp))
      (ne_of_mem_notMem (0 : Fin 6) (by simp) (by simp))
      (ne_of_mem_notMem (0 : Fin 6) (by simp) (by simp))
  refine ⟨⟨H₁, h1u, h1s, ?_⟩, ⟨H₂, h2u, ?_, h2s, ?_⟩, ⟨H₃, h3u, ?_, h3s, ?_⟩⟩
  · exact le_antisymm (h1u.legitimateChromaticNumber_le_one_of_le_one le_rfl h1s)
      (one_le_legitimateChromaticNumber (by simp [H₁])
        ⟨1, isKLegitimateColorable_of_subsingleton_edgeSet le_rfl (by simp [H₁])⟩)
  · rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne x hx y hy
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> try exact (hne rfl).elim
    all_goals fin_cases x <;> fin_cases y <;> simp_all
  · let c₂ : Fin 3 → ℕ := fun i ↦ if i = 2 then 1 else 0
    have h2col : H₂.IsKLegitimateColorable 2 := by
      refine ⟨c₂, ?_, fun v _ ↦ by fin_cases v <;> decide⟩
      rw [isLegitimateColoring_iff]; intro e₁ he₁ e₂ he₂ hp
      have hp0 := hp 0
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> try rfl
      all_goals rw [colorMult_pair c₂ (by decide), colorMult_pair c₂ (by decide)] at hp0
      all_goals simp [c₂] at hp0
    exact le_antisymm (legitimateChromaticNumber_le h2col)
      ((h2u.two_le_legitimateChromaticNumber_iff (Set.toFinite _)).mpr (by rw [← size_def, h2s]))
  · rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne x hx y hy
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> try exact (hne rfl).elim
    all_goals fin_cases x <;> fin_cases y <;> simp_all
  · let c₃ : Fin 6 → ℕ := fun i ↦ if i = 3 ∨ i = 4 then 1 else 0
    have h3col : H₃.IsKLegitimateColorable 2 := by
      refine ⟨c₃, ?_, fun v _ ↦ by fin_cases v <;> decide⟩
      rw [isLegitimateColoring_iff]; intro e₁ he₁ e₂ he₂ hp
      have hp0 := hp 0
      rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> try rfl
      all_goals rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at hp0
      all_goals simp [c₃] at hp0
    exact le_antisymm (legitimateChromaticNumber_le h3col)
      ((h3u.two_le_legitimateChromaticNumber_iff (Set.toFinite _)).mpr
        (by rw [← size_def, h3s]; decide))

/-- Negative sharpness witness for linearity in `legitimateChromaticNumber` on `Fin 5`. -/
theorem exists_not_isKLegitimateColorable_two_nonlinear :
    ∃ H : Hypergraph (Fin 5), H.IsUniform 3 ∧ H.size = 3 ∧ ¬ H.IsLinear ∧
      ¬ H.IsKLegitimateColorable 2 ∧ H.legitimateChromaticNumber = 3 := by
  let H : Hypergraph (Fin 5) :=
    ⟨Set.univ, {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}}, fun _ _ ↦ Set.subset_univ _⟩
  have h12 : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 1, 3} :=
    ne_of_mem_notMem (2 : Fin 5) (by simp) (by simp)
  have h13 : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 1, 4} :=
    ne_of_mem_notMem (2 : Fin 5) (by simp) (by simp)
  have h23 : ({0, 1, 3} : Set (Fin 5)) ≠ {0, 1, 4} :=
    ne_of_mem_notMem (3 : Fin 5) (by simp) (by simp)
  have hnot2 : ¬ H.IsKLegitimateColorable 2 := by
    rintro ⟨c, hleg, hlt⟩
    have hp_eq : ∀ {a b : Fin 5}, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → c a = c b →
        colorProfile c ({0, 1, a} : Set (Fin 5)) = colorProfile c ({0, 1, b} : Set (Fin 5)) := by
      intro a b ha0 ha1 hb0 hb1 hab
      ext γ; simp only [colorProfile_apply]
      rw [colorMult_triple c (by decide) ha0.symm ha1.symm γ,
        colorMult_triple c (by decide) hb0.symm hb1.symm γ, hab]
    have h2l := hlt 2 (Set.mem_univ _); have h3l := hlt 3 (Set.mem_univ _)
    have h4l := hlt 4 (Set.mem_univ _)
    rcases (by omega : c 2 = c 3 ∨ c 2 = c 4 ∨ c 3 = c 4) with h | h | h
    · exact h12 (hleg (Or.inl rfl) (Or.inr (Or.inl rfl))
        (hp_eq (by decide) (by decide) (by decide) (by decide) h))
    · exact h13 (hleg (Or.inl rfl) (Or.inr (Or.inr rfl))
        (hp_eq (by decide) (by decide) (by decide) (by decide) h))
    · exact h23 (hleg (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (hp_eq (by decide) (by decide) (by decide) (by decide) h))
  let c₃ : Fin 5 → ℕ := fun i ↦ if i = 3 then 1 else if i = 4 then 2 else 0
  have hcol3 : H.IsKLegitimateColorable 3 := by
    refine ⟨c₃, ?_, fun v _ ↦ by fin_cases v <;> decide⟩
    rw [isLegitimateColoring_iff]; intro e₁ he₁ e₂ he₂ hp
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> try rfl
    · have h := hp 1
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
    · have h := hp 2
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
    · have h := hp 1
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
    · have h := hp 1
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
    · have h := hp 2
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
    · have h := hp 1
      rw [colorMult_triple c₃ (by decide) (by decide) (by decide),
        colorMult_triple c₃ (by decide) (by decide) (by decide)] at h; simp [c₃] at h
  refine ⟨H, ?_, ?_, ?_, hnot2, ?_⟩
  · rintro e (rfl | rfl | rfl) <;>
      exact ⟨Set.toFinite _, ncard_three (by decide) (by decide) (by decide)⟩
  · rw [size_def]; change ({({0, 1, 2} : Set (Fin 5)), {0, 1, 3}, {0, 1, 4}} : Set _).ncard = 3
    exact ncard_three h12 h13 h23
  · exact fun hlin ↦ absurd (hlin.inter_subsingleton (Or.inl rfl) (Or.inr (Or.inl rfl)) h12
      (x := (0 : Fin 5)) (y := (1 : Fin 5)) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩) (by decide)
  · refine le_antisymm (legitimateChromaticNumber_le hcol3) ?_
    rw [le_legitimateChromaticNumber_iff ⟨3, hcol3⟩]
    exact fun k hk hc ↦ hnot2 (hc.mono (by omega))

/-- Sharpness witnesses separating every hypothesis of `ErdosFaberLovaszAt` (`IsLinear`,
`IsBounded n`, `H.size ≤ n`, and `⋃₀ E(H) = V(H)` at `n = 0`). -/
theorem exists_erdosFaberLovasz_sharpness_witnesses :
    (∃ H : Hypergraph (Fin 4), H.IsBounded 3 ∧ H.size = 3 ∧ ⋃₀ E(H) = V(H) ∧
      ¬ H.IsLinear ∧ ¬ H.IsKStrongColorable 3) ∧
    (∃ H : Hypergraph (Fin 4), H.IsLinear ∧ H.size = 1 ∧ ⋃₀ E(H) = V(H) ∧
      ¬ H.IsBounded 3 ∧ ¬ H.IsKStrongColorable 3) ∧
    (∃ H : Hypergraph (Fin 3), H.IsLinear ∧ H.IsBounded 2 ∧ ⋃₀ E(H) = V(H) ∧
      H.size = 3 ∧ ¬ H.IsKStrongColorable 2) ∧
    (∃ H : Hypergraph (Fin 1), H.IsLinear ∧ H.IsBounded 0 ∧ H.size = 0 ∧
      ⋃₀ E(H) ≠ V(H) ∧ ¬ H.IsKStrongColorable 0) := by
  let H_nl : Hypergraph (Fin 4) :=
    ⟨Set.univ, {{0, 1, 2}, {0, 1, 3}, {2, 3}}, fun _ _ ↦ Set.subset_univ _⟩
  let H_unb : Hypergraph (Fin 4) := ⟨Set.univ, {{0, 1, 2, 3}}, fun _ _ ↦ Set.subset_univ _⟩
  let H_sz : Hypergraph (Fin 3) :=
    ⟨Set.univ, {{0, 1}, {1, 2}, {0, 2}}, fun _ _ ↦ Set.subset_univ _⟩
  refine ⟨⟨H_nl, ?_, ?_, ?_, ?_, ?_⟩, ⟨H_unb, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨H_sz, ?_, ?_, ?_, ?_, ?_⟩, ⟨trivialOn Set.univ, ?_, trivialOn_isBounded _ 0,
      trivialOn_size _, ?_, ?_⟩⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨Set.toFinite _, (ncard_three (by decide) (by decide) (by decide)).le⟩
    · exact ⟨Set.toFinite _, (ncard_three (by decide) (by decide) (by decide)).le⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]; decide⟩
  · rw [size_def]; change ({({0, 1, 2} : Set (Fin 4)), {0, 1, 3}, {2, 3}} : Set _).ncard = 3
    exact ncard_three (ne_of_mem_notMem (2 : Fin 4) (by simp) (by simp))
      (ne_of_mem_notMem (0 : Fin 4) (by simp) (by simp))
      (ne_of_mem_notMem (0 : Fin 4) (by simp) (by simp))
  · refine Set.Subset.antisymm H_nl.sUnion_edgeSet_subset_vertexSet fun v _ ↦ ?_
    fin_cases v <;> [exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩; exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 3}, Or.inr (Or.inl rfl), by simp⟩]
  · exact fun hlin ↦ absurd (hlin.inter_subsingleton (Or.inl rfl) (Or.inr (Or.inl rfl))
      (ne_of_mem_notMem (2 : Fin 4) (by simp) (by simp))
      (x := (0 : Fin 4)) (y := (1 : Fin 4)) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩) (by decide)
  · rintro ⟨c, hstr, hlt⟩
    have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hstr _ (Or.inl rfl) (by simp) (by simp) h) (by decide)
    have h02 : c 0 ≠ c 2 := fun h ↦ absurd (hstr _ (Or.inl rfl) (by simp) (by simp) h) (by decide)
    have h12 : c 1 ≠ c 2 := fun h ↦ absurd (hstr _ (Or.inl rfl) (by simp) (by simp) h) (by decide)
    have h03 : c 0 ≠ c 3 := fun h ↦
      absurd (hstr _ (Or.inr (Or.inl rfl)) (by simp) (by simp) h) (by decide)
    have h13 : c 1 ≠ c 3 := fun h ↦
      absurd (hstr _ (Or.inr (Or.inl rfl)) (by simp) (by simp) h) (by decide)
    have h23 : c 2 ≠ c 3 := fun h ↦
      absurd (hstr _ (Or.inr (Or.inr rfl)) (by simp) (by simp) h) (by decide)
    have l0 := hlt 0 (Set.mem_univ _); have l1 := hlt 1 (Set.mem_univ _)
    have l2 := hlt 2 (Set.mem_univ _); have l3 := hlt 3 (Set.mem_univ _)
    omega
  · rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne
    rw [show e₁ = {0, 1, 2, 3} from he₁, show e₂ = {0, 1, 2, 3} from he₂] at hne
    exact (hne rfl).elim
  · simp [size_def, H_unb]
  · refine Set.Subset.antisymm H_unb.sUnion_edgeSet_subset_vertexSet fun v _ ↦
      ⟨{0, 1, 2, 3}, rfl, by fin_cases v <;> simp⟩
  · intro hb
    have h4 := hb.ncard_le (e := {0, 1, 2, 3}) rfl
    have hc4 : ({0, 1, 2, 3} : Set (Fin 4)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp), ncard_three (by decide) (by decide) (by decide)]
    omega
  · rintro ⟨c, hstr, hlt⟩
    have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have h02 : c 0 ≠ c 2 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have h03 : c 0 ≠ c 3 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have h12 : c 1 ≠ c 2 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have h13 : c 1 ≠ c 3 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have h23 : c 2 ≠ c 3 := fun h ↦ absurd (hstr _ rfl (by simp) (by simp) h) (by decide)
    have l0 := hlt 0 (Set.mem_univ _); have l1 := hlt 1 (Set.mem_univ _)
    have l2 := hlt 2 (Set.mem_univ _); have l3 := hlt 3 (Set.mem_univ _)
    omega
  · rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne x hx y hy
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> try exact (hne rfl).elim
    all_goals fin_cases x <;> fin_cases y <;> simp_all
  · rintro e (rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, (Set.ncard_pair (by decide)).le⟩
  · refine Set.Subset.antisymm H_sz.sUnion_edgeSet_subset_vertexSet fun v _ ↦ ?_
    fin_cases v <;> [exact ⟨{0, 1}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1}, Or.inl rfl, by simp⟩; exact ⟨{1, 2}, Or.inr (Or.inl rfl), by simp⟩]
  · rw [size_def]; change ({({0, 1} : Set (Fin 3)), {1, 2}, {0, 2}} : Set _).ncard = 3
    exact ncard_three (ne_of_mem_notMem (0 : Fin 3) (by simp) (by simp))
      (ne_of_mem_notMem (1 : Fin 3) (by simp) (by simp))
      (ne_of_mem_notMem (1 : Fin 3) (by simp) (by simp))
  · rintro ⟨c, hstr, hlt⟩
    have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hstr _ (Or.inl rfl) (by simp) (by simp) h) (by decide)
    have h12 : c 1 ≠ c 2 := fun h ↦
      absurd (hstr _ (Or.inr (Or.inl rfl)) (by simp) (by simp) h) (by decide)
    have h02 : c 0 ≠ c 2 := fun h ↦
      absurd (hstr _ (Or.inr (Or.inr rfl)) (by simp) (by simp) h) (by decide)
    have l0 := hlt 0 (Set.mem_univ _); have l1 := hlt 1 (Set.mem_univ _)
    have l2 := hlt 2 (Set.mem_univ _)
    omega
  · simp [isLinear_def]
  · simp [Set.empty_ne_univ]
  · rw [isKStrongColorable_zero_iff]; simp [Set.univ_nonempty.ne_empty]

end Witnesses

end Hypergraph
