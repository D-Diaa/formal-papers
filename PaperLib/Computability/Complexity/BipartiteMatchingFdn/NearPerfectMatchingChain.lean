module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain

open scoped BigOperators
open Matrix

section BipartiteMatchings

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- An edge subset `M` is a matching in the bipartite edge set `E` if `M ⊆ E` and no two
distinct edges of `M` share a left or right endpoint. -/
def IsMatching (E M : Finset (U × V)) : Prop :=
  M ⊆ E ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- A matching `M` in `E` is perfect if it covers every left and right vertex. -/
def IsPerfectMatching (E M : Finset (U × V)) : Prop :=
  IsMatching E M ∧ M.image Prod.fst = Finset.univ ∧ M.image Prod.snd = Finset.univ

/-- A matching `M` in `E` is near-perfect with holes `(u, v)` if it covers every vertex
except `u` on the left and `v` on the right. -/
def IsNearPerfectMatching (E M : Finset (U × V)) (u : U) (v : V) : Prop :=
  IsMatching E M ∧
    M.image Prod.fst = Finset.univ.erase u ∧
    M.image Prod.snd = Finset.univ.erase v

/-- The union of perfect and near-perfect matchings of a bipartite edge set `E`. -/
def IsMatchingState (E M : Finset (U × V)) : Prop :=
  IsPerfectMatching E M ∨ ∃ u : U, ∃ v : V, IsNearPerfectMatching E M u v

/-- The finite state space of perfect and near-perfect matchings in `E`. -/
abbrev MatchingState (E : Finset (U × V)) :=
  { M : Finset (U × V) // IsMatchingState E M }

/-- Finiteness instance on the state space of perfect and near-perfect matchings. -/
noncomputable instance instFintypeMatchingState (E : Finset (U × V)) :
    Fintype (MatchingState E) :=
  letI := Classical.decPred (IsMatchingState E)
  Subtype.fintype _

/-- A perfect matching and a near-perfect matching are mutually exclusive. -/
private lemma not_isNearPerfectMatching_of_isPerfectMatching {E M : Finset (U × V)}
    (hP : IsPerfectMatching E M) (u : U) (v : V) :
    ¬ IsNearPerfectMatching E M u v := by
  intro ⟨_, hL, _⟩
  have hmem : u ∈ Finset.univ.erase u := by
    rw [← hL, hP.2.1]
    exact Finset.mem_univ u
  exact Finset.notMem_erase u Finset.univ hmem

/-- The unmatched hole pair `(u, v)` of a near-perfect matching is uniquely determined. -/
private lemma isNearPerfectMatching_unique_holes {E M : Finset (U × V)} {u₁ u₂ : U} {v₁ v₂ : V}
    (h₁ : IsNearPerfectMatching E M u₁ v₁) (h₂ : IsNearPerfectMatching E M u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · by_contra hne
    have hmem : u₁ ∈ Finset.univ.erase u₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u₁⟩
    rw [← h₂.2.1, h₁.2.1] at hmem
    exact Finset.notMem_erase u₁ Finset.univ hmem
  · by_contra hne
    have hmem : v₁ ∈ Finset.univ.erase v₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v₁⟩
    rw [← h₂.2.2, h₁.2.2] at hmem
    exact Finset.notMem_erase v₁ Finset.univ hmem

/-- Removing an edge `(u, v)` from a perfect matching yields a near-perfect matching
with holes `(u, v)`. -/
lemma isNearPerfectMatching_erase_of_isPerfectMatching {E M : Finset (U × V)}
    (hP : IsPerfectMatching E M) {u : U} {v : V} (he : (u, v) ∈ M) :
    IsNearPerfectMatching E (M.erase (u, v)) u v := by
  refine ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hP.1.1,
    fun e₁ he₁ e₂ he₂ =>
      hP.1.2.1 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂),
    fun e₁ he₁ e₂ he₂ =>
      hP.1.2.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)⟩,
    ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨e, ⟨hne, hmem⟩, rfl⟩ hxu
      exact hne (hP.1.2.1 e hmem (u, v) he hxu)
    · intro hne
      have hx : x ∈ M.image Prod.fst := hP.2.1 ▸ Finset.mem_univ x
      rcases Finset.mem_image.mp hx with ⟨e, hmem, rfl⟩
      exact ⟨e, ⟨fun h => hne (congrArg Prod.fst h), hmem⟩, rfl⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨e, ⟨hne, hmem⟩, rfl⟩ hyv
      exact hne (hP.1.2.2 e hmem (u, v) he hyv)
    · intro hne
      have hy : y ∈ M.image Prod.snd := hP.2.2 ▸ Finset.mem_univ y
      rcases Finset.mem_image.mp hy with ⟨e, hmem, rfl⟩
      exact ⟨e, ⟨fun h => hne (congrArg Prod.snd h), hmem⟩, rfl⟩

/-- Inserting the hole edge `(u, v) ∈ E` into a near-perfect matching with holes `(u, v)`
yields a perfect matching. -/
lemma isPerfectMatching_insert_of_isNearPerfectMatching {E M : Finset (U × V)} {u : U} {v : V}
    (hN : IsNearPerfectMatching E M u v) (he : (u, v) ∈ E) :
    IsPerfectMatching E (insert (u, v) M) := by
  rcases hN with ⟨⟨hME, hL, hR⟩, hImgL, hImgR⟩
  have hu : ∀ e ∈ M, e.1 ≠ u := by
    intro e heM h
    have hmem : u ∈ Finset.univ.erase u := by
      rw [← hImgL]
      exact Finset.mem_image.mpr ⟨e, heM, h⟩
    exact Finset.notMem_erase u Finset.univ hmem
  have hv : ∀ e ∈ M, e.2 ≠ v := by
    intro e heM h
    have hmem : v ∈ Finset.univ.erase v := by
      rw [← hImgR]
      exact Finset.mem_image.mpr ⟨e, heM, h⟩
    exact Finset.notMem_erase v Finset.univ hmem
  refine ⟨⟨Finset.insert_subset_iff.mpr ⟨he, hME⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hEq
    rcases Finset.mem_insert.mp he₁ with rfl | he₁ <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂
    · rfl
    · exact absurd hEq.symm (hu e₂ he₂)
    · exact absurd hEq (hu e₁ he₁)
    · exact hL e₁ he₁ e₂ he₂ hEq
  · intro e₁ he₁ e₂ he₂ hEq
    rcases Finset.mem_insert.mp he₁ with rfl | he₁ <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂
    · rfl
    · exact absurd hEq.symm (hv e₂ he₂)
    · exact absurd hEq (hv e₁ he₁)
    · exact hR e₁ he₁ e₂ he₂ hEq
  · rw [Finset.image_insert, hImgL, Finset.insert_erase (Finset.mem_univ u)]
  · rw [Finset.image_insert, hImgR, Finset.insert_erase (Finset.mem_univ v)]

/-- Symmetric adjacency relation on `MatchingState E` corresponding to single-edge
additions, removals, and shifts between perfect and near-perfect matchings. -/
def matchingAdj (E : Finset (U × V)) (x y : MatchingState E) : Prop :=
  x ≠ y ∧
    ((x.1 ⊂ y.1 ∧ (y.1 \ x.1).card = 1) ∨
     (y.1 ⊂ x.1 ∧ (x.1 \ y.1).card = 1) ∨
     ((x.1 \ y.1).card = 1 ∧ (y.1 \ x.1).card = 1 ∧
       ∃ e₁ ∈ x.1 \ y.1, ∃ e₂ ∈ y.1 \ x.1, e₁.1 = e₂.1 ∨ e₁.2 = e₂.2))

/-- The matching adjacency relation is symmetric. -/
private lemma matchingAdj_symm (E : Finset (U × V)) {x y : MatchingState E}
    (h : matchingAdj E x y) : matchingAdj E y x := by
  rcases h with ⟨hne, h1 | h2 | ⟨hc1, hc2, e₁, he₁, e₂, he₂, hsh⟩⟩
  · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
  · exact ⟨hne.symm, Or.inl h2⟩
  · exact ⟨hne.symm, Or.inr (Or.inr ⟨hc2, hc1, e₂, he₂, e₁, he₁, hsh.imp Eq.symm Eq.symm⟩)⟩

/-- Every state in `MatchingState E` has at most `E.card` adjacent matching states. -/
lemma card_matchingAdj_le_card_edges (E : Finset (U × V)) (x : MatchingState E) :
    open Classical in
    (Finset.univ.filter (fun y : MatchingState E => matchingAdj E x y)).card ≤ E.card := by
  classical
  have hM : ∀ z : MatchingState E, IsMatching E z.1 := by
    intro z
    rcases z.2 with hP | ⟨u, v, hN⟩
    · exact hP.1
    · exact hN.1
  by_cases hE : E.Nonempty
  · obtain ⟨e₀, he₀⟩ := hE
    let f : MatchingState E → U × V := fun y =>
      if h1 : (y.1 \ x.1).Nonempty then h1.choose
      else if h2 : (x.1 \ y.1).Nonempty then h2.choose
      else e₀
    have hsing_of_nonempty : ∀ {s : Finset (U × V)} (h : s.Nonempty),
        s.card = 1 → s = {h.choose} := by
      intro s h hc
      rcases Finset.card_eq_one.mp hc with ⟨w, hw⟩
      have hmem : h.choose ∈ ({w} : Finset (U × V)) := hw ▸ h.choose_spec
      rw [Finset.mem_singleton] at hmem
      rw [hmem]
      exact hw
    have hcard_yx : ∀ {y : MatchingState E}, matchingAdj E x y → (y.1 \ x.1).Nonempty →
        (y.1 \ x.1).card = 1 := by
      intro y hadj h1
      rcases hadj.2 with ⟨_, hc⟩ | ⟨hss, _⟩ | ⟨_, hc, _⟩
      · exact hc
      · exfalso
        obtain ⟨e, he⟩ := h1
        rw [Finset.mem_sdiff] at he
        exact he.2 (hss.subset he.1)
      · exact hc
    have hcard_xy : ∀ {y : MatchingState E}, matchingAdj E x y → ¬ (y.1 \ x.1).Nonempty →
        (x.1 \ y.1).card = 1 := by
      intro y hadj h1
      rcases hadj.2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc, _⟩
      · exfalso; exact h1 (Finset.card_pos.mp (by omega))
      · exact hc
      · exfalso; exact h1 (Finset.card_pos.mp (by omega))
    have heq_of_sdiff : ∀ {y₁ y₂ : MatchingState E},
        y₁.1 \ x.1 = y₂.1 \ x.1 → x.1 \ y₁.1 = x.1 \ y₂.1 → y₁ = y₂ := by
      intro y₁ y₂ h1 h2
      apply Subtype.ext
      ext w
      by_cases hw : w ∈ x.1
      · have := Finset.ext_iff.mp h2 w
        simp only [Finset.mem_sdiff, hw, true_and, not_iff_not] at this
        exact this
      · have := Finset.ext_iff.mp h1 w
        simp only [Finset.mem_sdiff, hw, not_false_eq_true, and_true] at this
        exact this
    have hsub : ∀ {y₁ y₂ : MatchingState E} {e : U × V},
        matchingAdj E x y₁ → y₁.1 \ x.1 = {e} → e ∈ y₂.1 → e ∉ x.1 →
        x.1 \ y₁.1 ⊆ x.1 \ y₂.1 := by
      intro y₁ y₂ e hadj₁ hdiff₁ he_y₂ hex z hz
      rw [Finset.mem_sdiff] at hz ⊢
      refine ⟨hz.1, fun hz₂ => ?_⟩
      have hne : z ≠ e := fun h => hex (h ▸ hz.1)
      rcases hadj₁.2 with ⟨hss, _⟩ | ⟨hss, _⟩ | ⟨hc₁, _, e₁, he₁, e₂, he₂, hsh⟩
      · exact hz.2 (hss.subset hz.1)
      · have he_mem : e ∈ y₁.1 \ x.1 := by rw [hdiff₁]; exact Finset.mem_singleton_self e
        rw [Finset.mem_sdiff] at he_mem
        exact he_mem.2 (hss.subset he_mem.1)
      · have hz_eq : z = e₁ := by
          rcases Finset.card_eq_one.mp hc₁ with ⟨w, hw⟩
          have h1 : z ∈ ({w} : Finset (U × V)) := hw ▸ Finset.mem_sdiff.mpr hz
          have h2 : e₁ ∈ ({w} : Finset (U × V)) := hw ▸ he₁
          rw [Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        have he_eq : e = e₂ := by
          rw [hdiff₁, Finset.mem_singleton] at he₂
          exact he₂.symm
        rw [← hz_eq, ← he_eq] at hsh
        rcases hsh with hfst | hsnd
        · exact hne ((hM y₂).2.1 z hz₂ e he_y₂ hfst)
        · exact hne ((hM y₂).2.2 z hz₂ e he_y₂ hsnd)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro y _
      dsimp only [f]
      split_ifs with h1 h2
      · exact (hM y).1 (Finset.mem_sdiff.mp h1.choose_spec).1
      · exact (hM x).1 (Finset.mem_sdiff.mp h2.choose_spec).1
      · exact he₀
    · intro y₁ hy₁ y₂ hy₂ hfeq
      rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
      have hadj₁ : matchingAdj E x y₁ := hy₁.2
      have hadj₂ : matchingAdj E x y₂ := hy₂.2
      by_cases h1₁ : (y₁.1 \ x.1).Nonempty <;> by_cases h1₂ : (y₂.1 \ x.1).Nonempty
      · have hf₁ : f y₁ = h1₁.choose := dite_eq_left h1₁
        have hf₂ : f y₂ = h1₂.choose := dite_eq_left h1₂
        have hch : h1₁.choose = h1₂.choose := hf₁.symm.trans (hfeq.trans hf₂)
        have hd₁ : y₁.1 \ x.1 = {h1₁.choose} := hsing_of_nonempty h1₁ (hcard_yx hadj₁ h1₁)
        have hd₂ : y₂.1 \ x.1 = {h1₂.choose} := hsing_of_nonempty h1₂ (hcard_yx hadj₂ h1₂)
        have hspec₁ := Finset.mem_sdiff.mp h1₁.choose_spec
        have hspec₂ := Finset.mem_sdiff.mp h1₂.choose_spec
        apply heq_of_sdiff
        · rw [hd₁, hd₂, hch]
        · apply Finset.Subset.antisymm
          · exact hsub hadj₁ hd₁ (hch ▸ hspec₂.1) hspec₁.2
          · exact hsub hadj₂ hd₂ (hch.symm ▸ hspec₁.1) hspec₂.2
      · have h2₂ : (x.1 \ y₂.1).Nonempty := Finset.card_pos.mp (by rw [hcard_xy hadj₂ h1₂]; omega)
        have hf₁ : f y₁ = h1₁.choose := dite_eq_left h1₁
        have hf₂ : f y₂ = h2₂.choose := by
          dsimp only [f]
          rw [dite_eq_right h1₂, dite_eq_left h2₂]
        have hmem₁ := Finset.mem_sdiff.mp h1₁.choose_spec
        have hmem₂ := Finset.mem_sdiff.mp h2₂.choose_spec
        exfalso
        exact hmem₁.2 ((hf₁.symm.trans (hfeq.trans hf₂)) ▸ hmem₂.1)
      · have h2₁ : (x.1 \ y₁.1).Nonempty := Finset.card_pos.mp (by rw [hcard_xy hadj₁ h1₁]; omega)
        have hf₁ : f y₁ = h2₁.choose := by
          dsimp only [f]
          rw [dite_eq_right h1₁, dite_eq_left h2₁]
        have hf₂ : f y₂ = h1₂.choose := dite_eq_left h1₂
        have hmem₁ := Finset.mem_sdiff.mp h2₁.choose_spec
        have hmem₂ := Finset.mem_sdiff.mp h1₂.choose_spec
        exfalso
        exact hmem₂.2 ((hf₂.symm.trans (hfeq.symm.trans hf₁)) ▸ hmem₁.1)
      · have h2₁ : (x.1 \ y₁.1).Nonempty := Finset.card_pos.mp (by rw [hcard_xy hadj₁ h1₁]; omega)
        have h2₂ : (x.1 \ y₂.1).Nonempty := Finset.card_pos.mp (by rw [hcard_xy hadj₂ h1₂]; omega)
        have hf₁ : f y₁ = h2₁.choose := by
          dsimp only [f]
          rw [dite_eq_right h1₁, dite_eq_left h2₁]
        have hf₂ : f y₂ = h2₂.choose := by
          dsimp only [f]
          rw [dite_eq_right h1₂, dite_eq_left h2₂]
        have hch : h2₁.choose = h2₂.choose := hf₁.symm.trans (hfeq.trans hf₂)
        have hd₁ : x.1 \ y₁.1 = {h2₁.choose} := hsing_of_nonempty h2₁ (hcard_xy hadj₁ h1₁)
        have hd₂ : x.1 \ y₂.1 = {h2₂.choose} := hsing_of_nonempty h2₂ (hcard_xy hadj₂ h1₂)
        apply heq_of_sdiff
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1₁, Finset.not_nonempty_iff_eq_empty.mp h1₂]
        · rw [hd₁, hd₂, hch]
  · have hE0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hfilt : (Finset.univ.filter (fun y : MatchingState E => matchingAdj E x y)) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hadj
      have hx0 : x.1 = ∅ := Finset.subset_empty.mp (hE0 ▸ (hM x).1)
      have hy0 : y.1 = ∅ := Finset.subset_empty.mp (hE0 ▸ (hM y).1)
      exact hadj.1 (Subtype.ext (hx0.trans hy0.symm))
    rw [hfilt, Finset.card_empty]
    exact Nat.zero_le _

/-- Positive vertex-hole state weight on `MatchingState E`: perfect matchings have
weight `1`, and near-perfect matchings with holes `(u, v)` have weight `w u v`. -/
noncomputable def stateWeight (E : Finset (U × V)) (w : U → V → ℝ)
    (x : MatchingState E) : ℝ :=
  open Classical in
  if hP : IsPerfectMatching E x.1 then 1
  else
    let h : ∃ p : U × V, IsNearPerfectMatching E x.1 p.1 p.2 := by
      rcases x.2 with hP' | ⟨u, v, hN⟩
      · exact False.elim (hP hP')
      · exact ⟨(u, v), hN⟩
    w (Classical.choose h).1 (Classical.choose h).2

/-- On a perfect matching, `stateWeight` evaluates to `1`. -/
private lemma stateWeight_of_isPerfectMatching (E : Finset (U × V)) (w : U → V → ℝ)
    (x : MatchingState E) (hP : IsPerfectMatching E x.1) :
    stateWeight E w x = 1 := by
  simp [stateWeight, hP]

/-- On a near-perfect matching with holes `(u, v)`, `stateWeight` evaluates to `w u v`. -/
private lemma stateWeight_of_isNearPerfectMatching (E : Finset (U × V)) (w : U → V → ℝ)
    (x : MatchingState E) {u : U} {v : V} (hN : IsNearPerfectMatching E x.1 u v) :
    stateWeight E w x = w u v := by
  have hnotP : ¬ IsPerfectMatching E x.1 := fun hP =>
    not_isNearPerfectMatching_of_isPerfectMatching hP u v hN
  simp only [stateWeight, hnotP, ↓reduceDIte]
  have hspec := Classical.choose_spec
    (show ∃ p : U × V, IsNearPerfectMatching E x.1 p.1 p.2 from ⟨(u, v), hN⟩)
  obtain ⟨hu, hv⟩ := isNearPerfectMatching_unique_holes hspec hN
  rw [hu, hv]

/-- If all vertex-hole weights are positive, then `stateWeight` is everywhere positive. -/
private lemma stateWeight_pos (E : Finset (U × V)) {w : U → V → ℝ}
    (hw : ∀ u v, 0 < w u v) (x : MatchingState E) :
    0 < stateWeight E w x := by
  rcases x.2 with hP | ⟨u, v, hN⟩
  · rw [stateWeight_of_isPerfectMatching E w x hP]; norm_num
  · rw [stateWeight_of_isNearPerfectMatching E w x hN]; exact hw u v

end BipartiteMatchings

section ReversibleMarkovChains

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A real square matrix is row-stochastic if all entries are nonnegative and every row
sums to `1`. -/
def IsStochasticMatrix (P : Matrix S S ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y : S, P x y = 1

/-- A function `π : S → ℝ` is a probability distribution if it is nonnegative and sums
to `1`. -/
def IsProbDist (π : S → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x : S, π x = 1

/-- Detailed balance (reversibility) of a transition matrix `P` with respect to `π`. -/
def IsReversible (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

/-- Stationarity of `π` for a transition matrix `P`. -/
def IsStationary (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ y, ∑ x : S, π x * P x y = π y

omit [DecidableEq S] in
/-- Every reversible distribution for a stochastic matrix is stationary. -/
private lemma isStationary_of_isReversible {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) :
    IsStationary P π := by
  intro y
  calc
    ∑ x : S, π x * P x y = ∑ x : S, π y * P y x := by
      refine Finset.sum_congr rfl fun x _ => hrev x y
    _ = π y * ∑ x : S, P y x := by rw [Finset.mul_sum]
    _ = π y := by rw [hP.2 y, mul_one]

/-- The lazy version `lazyChain P = (1/2) I + (1/2) P` of a transition matrix `P`. -/
noncomputable def lazyChain (P : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix S S ℝ) + (1 / 2 : ℝ) • P

/-- Total variation distance between two distributions on `S`. -/
noncomputable def tvDist (μ ν : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|

/-- The ε-mixing time of a Markov chain `P` with respect to stationary distribution `π`. -/
noncomputable def mixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∀ x : S, tvDist (fun y => (P ^ t) x y) π ≤ ε}

/-- Normalized probability distribution associated with a positive weight function `W`. -/
noncomputable def normalizedWeight (W : S → ℝ) (x : S) : ℝ :=
  W x / ∑ y : S, W y

omit [DecidableEq S] in
/-- A positive weight function on a nonempty finite state space normalizes to a
strictly positive probability distribution. -/
lemma normalizedWeight_isProbDist [Nonempty S] {W : S → ℝ} (hW : ∀ x, 0 < W x) :
    IsProbDist (normalizedWeight W) ∧ ∀ x, 0 < normalizedWeight W x := by
  have hsum : 0 < ∑ y : S, W y :=
    Finset.sum_pos (fun y _ => hW y) Finset.univ_nonempty
  have hpos : ∀ x, 0 < normalizedWeight W x := fun x => div_pos (hW x) hsum
  refine ⟨⟨fun x => (hpos x).le, ?_⟩, hpos⟩
  simp only [normalizedWeight, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Uniform lazy proposal matrix over a symmetric adjacency relation `adj` with
denominator `D`. -/
noncomputable def uniformAdjProposal (adj : S → S → Prop) [DecidableRel adj]
    (D : ℝ) : Matrix S S ℝ :=
  fun x y =>
    if x = y then
      1 - ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) / D
    else if adj x y then 1 / D else 0

/-- For a symmetric relation with maximum degree at most `D > 0`, `uniformAdjProposal`
is a symmetric stochastic matrix. -/
private lemma uniformAdjProposal_isStochastic_and_symm {adj : S → S → Prop} [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) {D : ℝ} (hD : 0 < D)
    (hdeg : ∀ x, ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) ≤ D) :
    IsStochasticMatrix (uniformAdjProposal adj D) ∧
      (uniformAdjProposal adj D).IsSymm := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp only [uniformAdjProposal]
    split_ifs with hxy hadj
    · have hle : ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) / D ≤ 1 :=
        (div_le_one hD).mpr (hdeg x)
      linarith
    · positivity
    · exact le_refl 0
  · intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hdiag : uniformAdjProposal adj D x x =
        1 - ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) / D := by
      simp [uniformAdjProposal]
    have hoff : ∑ y ∈ Finset.univ.erase x, uniformAdjProposal adj D x y =
        ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) / D := by
      calc
        ∑ y ∈ Finset.univ.erase x, uniformAdjProposal adj D x y
            = ∑ y ∈ Finset.univ.erase x, (if adj x y then (1 : ℝ) / D else 0) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
              simp [uniformAdjProposal, hne]
        _ = (((Finset.univ.erase x).filter (fun y => adj x y)).card : ℝ) * (1 / D) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ.filter (fun z => adj x z ∧ z ≠ x)).card : ℝ) / D := by
              have hfilt : (Finset.univ.erase x).filter (fun y => adj x y) =
                  Finset.univ.filter (fun z => adj x z ∧ z ≠ x) := by
                ext z
                simp [and_comm]
              rw [hfilt, mul_one_div]
    rw [hdiag, hoff]
    ring
  · ext x y
    simp only [Matrix.transpose_apply, uniformAdjProposal]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases hadj : adj x y
      · have hadj' : adj y x := hsym x y hadj
        simp [hadj, hadj']
      · have hadj' : ¬ adj y x := fun h => hadj (hsym y x h)
        simp [hadj, hadj']

/-- The Metropolis transition kernel for a symmetric proposal matrix `Q` and positive
target weight function `W`. -/
noncomputable def metropolisKernel (Q : Matrix S S ℝ) (W : S → ℝ) : Matrix S S ℝ :=
  fun x y =>
    if x = y then
      1 - ∑ z ∈ Finset.univ.erase x, Q x z * min 1 (W z / W x)
    else
      Q x y * min 1 (W y / W x)

/-- The Metropolis kernel is a stochastic matrix whenever `Q` is stochastic and `W > 0`. -/
lemma metropolisKernel_isStochasticMatrix {Q : Matrix S S ℝ} {W : S → ℝ}
    (hQ : IsStochasticMatrix Q) (hW : ∀ x, 0 < W x) :
    IsStochasticMatrix (metropolisKernel Q W) := by
  constructor
  · intro x y
    simp only [metropolisKernel]
    split_ifs with hxy
    · refine sub_nonneg.mpr ?_
      calc
        ∑ z ∈ Finset.univ.erase x, Q x z * min 1 (W z / W x)
            ≤ ∑ z ∈ Finset.univ.erase x, Q x z * 1 := by
              refine Finset.sum_le_sum fun z _ => ?_
              exact mul_le_mul_of_nonneg_left (min_le_left 1 _) (hQ.1 x z)
        _ = ∑ z ∈ Finset.univ.erase x, Q x z := by simp only [mul_one]
        _ ≤ ∑ z : S, Q x z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
              fun z _ _ => hQ.1 x z
        _ = 1 := hQ.2 x
    · exact mul_nonneg (hQ.1 x y) (le_min zero_le_one (div_nonneg (hW y).le (hW x).le))
  · intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hsum : ∑ y ∈ Finset.univ.erase x, metropolisKernel Q W x y =
        ∑ z ∈ Finset.univ.erase x, Q x z * min 1 (W z / W x) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      simp only [metropolisKernel, hne, ↓reduceIte]
    rw [hsum]
    simp only [metropolisKernel, ↓reduceIte]
    exact sub_add_cancel 1 _

/-- Detailed balance for the Metropolis kernel with respect to the normalized target
distribution when the proposal matrix `Q` is symmetric. -/
theorem metropolisKernel_isReversible {Q : Matrix S S ℝ} {W : S → ℝ}
    (hSym : Q.IsSymm) (hW : ∀ x, 0 < W x) :
    IsReversible (metropolisKernel Q W) (normalizedWeight W) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [normalizedWeight, metropolisKernel, hxy, hyx, ↓reduceIte]
    have hQ : Q x y = Q y x := hSym.apply y x
    have hWx : 0 < W x := hW x
    have hWy : 0 < W y := hW y
    have hmin : W x * min 1 (W y / W x) = W y * min 1 (W x / W y) := by
      rw [mul_min_of_nonneg _ _ hWx.le, mul_min_of_nonneg _ _ hWy.le]
      have hx : W x * (W y / W x) = W y := by field_simp
      have hy : W y * (W x / W y) = W x := by field_simp
      rw [mul_one, mul_one, hx, hy, min_comm]
    rw [hQ]
    calc
      W x / (∑ z : S, W z) * (Q y x * min 1 (W y / W x))
          = (W x * min 1 (W y / W x)) * Q y x / (∑ z : S, W z) := by ring
      _ = (W y * min 1 (W x / W y)) * Q y x / (∑ z : S, W z) := by rw [hmin]
      _ = W y / (∑ z : S, W z) * (Q y x * min 1 (W x / W y)) := by ring

/-- The normalized target distribution is stationary for the Metropolis kernel. -/
theorem metropolisKernel_isStationary {Q : Matrix S S ℝ} {W : S → ℝ}
    (hQ : IsStochasticMatrix Q) (hSym : Q.IsSymm) (hW : ∀ x, 0 < W x) :
    IsStationary (metropolisKernel Q W) (normalizedWeight W) :=
  isStationary_of_isReversible
    (metropolisKernel_isStochasticMatrix hQ hW)
    (metropolisKernel_isReversible hSym hW)

/-- The weighted near-perfect matching Metropolis transition kernel on `MatchingState E`. -/
noncomputable def matchingMetropolisKernel {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (E : Finset (U × V)) (w : U → V → ℝ) :
    Matrix (MatchingState E) (MatchingState E) ℝ :=
  letI : DecidableRel (matchingAdj E) := Classical.decRel _
  metropolisKernel
    (uniformAdjProposal (matchingAdj E) (max 1 (E.card : ℝ)))
    (stateWeight E w)

/-- The weighted near-perfect matching Metropolis kernel is stochastic, reversible,
and has the normalized vertex-hole weight distribution as its stationary distribution. -/
theorem matchingMetropolisKernel_isReversible {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (E : Finset (U × V))
    {w : U → V → ℝ} (hw : ∀ u v, 0 < w u v) :
    IsStochasticMatrix (matchingMetropolisKernel E w) ∧
      IsReversible (matchingMetropolisKernel E w) (normalizedWeight (stateWeight E w)) ∧
      IsStationary (matchingMetropolisKernel E w) (normalizedWeight (stateWeight E w)) := by
  let : DecidableRel (matchingAdj E) := Classical.decRel _
  have hD : (0 : ℝ) < max 1 (E.card : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdeg : ∀ x : MatchingState E,
      ((Finset.univ.filter (fun z => matchingAdj E x z ∧ z ≠ x)).card : ℝ) ≤
        max 1 (E.card : ℝ) := by
    intro x
    have hle : (Finset.univ.filter (fun z => matchingAdj E x z ∧ z ≠ x)).card ≤ E.card := by
      refine le_trans ?_ (card_matchingAdj_le_card_edges E x)
      refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.1
    exact le_trans (Nat.cast_le.mpr hle) (le_max_right _ _)
  obtain ⟨hQ, hSym⟩ :=
    uniformAdjProposal_isStochastic_and_symm
      (fun _ _ h => matchingAdj_symm E h) hD hdeg
  have hW : ∀ x : MatchingState E, 0 < stateWeight E w x := stateWeight_pos E hw
  exact ⟨metropolisKernel_isStochasticMatrix hQ hW,
    metropolisKernel_isReversible hSym hW,
    metropolisKernel_isStationary hQ hSym hW⟩

end ReversibleMarkovChains

section CanonicalPaths

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Directed edges traversed along a vertex list `γ`. -/
def pathEdges (γ : List S) : List (S × S) :=
  γ.zip γ.tail

/-- A simple canonical path system for a Markov transition matrix `P` assigns to every
ordered pair `(x, y)` a vertex list starting at `x`, ending at `y`, with no repeated
directed edge, using only transitions of strictly positive probability. -/
structure CanonicalPathSystem (P : Matrix S S ℝ) where
  /-- The canonical path from `x` to `y`. -/
  path : S → S → List S
  /-- Each canonical path `path x y` starts at `x`. -/
  head_eq : ∀ x y, (path x y).head? = some x
  /-- Each canonical path `path x y` ends at `y`. -/
  getLast_eq : ∀ x y, (path x y).getLast? = some y
  /-- Each canonical path traverses no directed edge more than once. -/
  edges_nodup : ∀ x y, (pathEdges (path x y)).Nodup
  /-- Every directed edge along a canonical path has strictly positive transition
  probability under `P`. -/
  edge_pos : ∀ x y, ∀ e ∈ pathEdges (path x y), 0 < P e.1 e.2

/-- Discrete Dirichlet energy of a function `f` with respect to `(P, π)`. -/
noncomputable def dirichletForm (P : Matrix S S ℝ) (π : S → ℝ) (f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : S, ∑ v : S, π u * P u v * (f u - f v) ^ 2

/-- Stationary variance of a function `f` expressed as a double sum over `S × S`. -/
noncomputable def stationaryVar (π : S → ℝ) (f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2

/-- Variational spectral gap of `(P, π)` defined as the infimum of the Rayleigh quotient
`dirichletForm P π f / stationaryVar π f` over non-constant functions `f`. -/
noncomputable def spectralGap (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  sInf ((fun f => dirichletForm P π f / stationaryVar π f) ''
    {f : S → ℝ | 0 < stationaryVar π f})

/-- Congestion bound predicate: `ρ > 0` bounds the weighted path load divided by ergodic
edge capacity across all positive-probability transitions of `P`. -/
def HasCongestionBound {P : Matrix S S ℝ} (Γ : CanonicalPathSystem P)
    (π : S → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    ∀ u v : S, 0 < P u v →
      ∑ p ∈ Finset.univ.filter (fun p : S × S => (u, v) ∈ pathEdges (Γ.path p.1 p.2)),
        π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ) ≤
          ρ * (π u * P u v)

omit [Fintype S] [DecidableEq S] in
/-- Telescoping identity along the edges of a vertex list. -/
private lemma pathEdges_telescope (f : S → ℝ) {γ : List S} {x y : S}
    (hx : γ.head? = some x) (hy : γ.getLast? = some y) :
    f x - f y = ((pathEdges γ).map (fun e => f e.1 - f e.2)).sum := by
  induction γ generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hx hy
      simp [pathEdges]
    | cons b t' =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      have hy' : (b :: t').getLast? = some y := by
        simpa using hy
      have hih := ih (x := b) rfl hy'
      simp only [pathEdges, List.tail_cons, List.zip_cons_cons, List.map_cons,
        List.sum_cons] at hih ⊢
      linarith

/-- Cauchy-Schwarz inequality for the sum of a list of real numbers. -/
private lemma list_sum_sq_le_length_mul_sum_sq (l : List ℝ) :
    l.sum ^ 2 ≤ (l.length : ℝ) * (l.map (fun a => a ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      set n : ℝ := (t'.length : ℝ) + 1
      have hn : 0 < n := by positivity
      have hsq : 0 ≤ (n * a - (b + t'.sum)) ^ 2 := sq_nonneg _
      have hmul :
          0 ≤ n * ((n + 1) * (a ^ 2 + (b ^ 2 + (t'.map (fun x => x ^ 2)).sum)) -
            (a + (b + t'.sum)) ^ 2) := by
        nlinarith
      nlinarith

omit [Fintype S] in
/-- Squared endpoint difference bounded by path length times edge energy along a
canonical path. -/
private lemma sq_sub_le_pathEdges_energy {P : Matrix S S ℝ} (Γ : CanonicalPathSystem P)
    (f : S → ℝ) (x y : S) :
    (f x - f y) ^ 2 ≤
      ((pathEdges (Γ.path x y)).length : ℝ) *
        ∑ e ∈ (pathEdges (Γ.path x y)).toFinset, (f e.1 - f e.2) ^ 2 := by
  rw [pathEdges_telescope f (Γ.head_eq x y) (Γ.getLast_eq x y)]
  calc
    (((pathEdges (Γ.path x y)).map (fun e => f e.1 - f e.2)).sum) ^ 2
      ≤ (((pathEdges (Γ.path x y)).map (fun e => f e.1 - f e.2)).length : ℝ) *
          (((pathEdges (Γ.path x y)).map (fun e => f e.1 - f e.2)).map (fun a => a ^ 2)).sum :=
        list_sum_sq_le_length_mul_sum_sq _
    _ = ((pathEdges (Γ.path x y)).length : ℝ) *
          ((pathEdges (Γ.path x y)).map (fun e => (f e.1 - f e.2) ^ 2)).sum := by
        simp only [List.length_map, List.map_map, Function.comp_def]
    _ = ((pathEdges (Γ.path x y)).length : ℝ) *
          ∑ e ∈ (pathEdges (Γ.path x y)).toFinset, (f e.1 - f e.2) ^ 2 := by
        rw [← List.sum_toFinset (fun e => (f e.1 - f e.2) ^ 2) (Γ.edges_nodup x y)]

/-- Canonical-paths Poincaré inequality: if `Γ` has congestion bound `ρ`, then
`stationaryVar π f ≤ ρ * dirichletForm P π f` for every `f : S → ℝ`. -/
theorem canonicalPaths_poincare_inequality {P : Matrix S S ℝ} {π : S → ℝ}
    (Γ : CanonicalPathSystem P) {ρ : ℝ} (hρ : HasCongestionBound Γ π ρ)
    (hP : ∀ u v, 0 ≤ P u v) (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    stationaryVar π f ≤ ρ * dirichletForm P π f := by
  unfold stationaryVar dirichletForm
  rw [← mul_assoc, mul_comm ρ (1 / 2 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 :
      ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 ≤
        ∑ p : S × S,
          ∑ e : S × S,
            if e ∈ pathEdges (Γ.path p.1 p.2) then
              π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ) * (f e.1 - f e.2) ^ 2
            else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_le_sum fun p _ => ?_
    have hstep := mul_le_mul_of_nonneg_left (sq_sub_le_pathEdges_energy Γ f p.1 p.2)
      (mul_nonneg (hπ p.1) (hπ p.2))
    have heq :
        π p.1 * π p.2 *
            (((pathEdges (Γ.path p.1 p.2)).length : ℝ) *
              ∑ e ∈ (pathEdges (Γ.path p.1 p.2)).toFinset, (f e.1 - f e.2) ^ 2) =
          ∑ e : S × S,
            if e ∈ pathEdges (Γ.path p.1 p.2) then
              π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ) * (f e.1 - f e.2) ^ 2
            else 0 := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun e _ => rfl
      ext e
      simp
    linarith
  have h2 :
      (∑ p : S × S,
        ∑ e : S × S,
          if e ∈ pathEdges (Γ.path p.1 p.2) then
            π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ) * (f e.1 - f e.2) ^ 2
          else 0) =
        ∑ u : S, ∑ v : S,
          (∑ p ∈ Finset.univ.filter (fun p : S × S => (u, v) ∈ pathEdges (Γ.path p.1 p.2)),
            π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ)) * (f u - f v) ^ 2 := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  have h3 :
      ∑ u : S, ∑ v : S,
        (∑ p ∈ Finset.univ.filter (fun p : S × S => (u, v) ∈ pathEdges (Γ.path p.1 p.2)),
          π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ)) * (f u - f v) ^ 2 ≤
      ρ * ∑ u : S, ∑ v : S, π u * P u v * (f u - f v) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : 0 < P u v
    · have hload := hρ.2 u v huv
      calc
        (∑ p ∈ Finset.univ.filter (fun p : S × S => (u, v) ∈ pathEdges (Γ.path p.1 p.2)),
            π p.1 * π p.2 * ((pathEdges (Γ.path p.1 p.2)).length : ℝ)) * (f u - f v) ^ 2
          ≤ (ρ * (π u * P u v)) * (f u - f v) ^ 2 :=
              mul_le_mul_of_nonneg_right hload (sq_nonneg _)
        _ = ρ * (π u * P u v * (f u - f v) ^ 2) := by ring
    · have hempty :
          Finset.univ.filter (fun p : S × S => (u, v) ∈ pathEdges (Γ.path p.1 p.2)) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hmem
        exact huv (Γ.edge_pos p.1 p.2 (u, v) hmem)
      rw [hempty, Finset.sum_empty, zero_mul]
      exact mul_nonneg hρ.1.le (mul_nonneg (mul_nonneg (hπ u) (hP u v)) (sq_nonneg _))
  linarith

/-- Canonical-paths spectral gap lower bound: if a reversible finite Markov chain `P`
admits a canonical path system with congestion bound `ρ > 0`, then
`ρ⁻¹ ≤ spectralGap P π`. -/
theorem canonicalPaths_spectralGap_ge [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) (hπ : ∀ x, 0 < π x) (Γ : CanonicalPathSystem P) {ρ : ℝ}
    (hρ : HasCongestionBound Γ π ρ) :
    ρ⁻¹ ≤ spectralGap P π := by
  apply le_csInf
  · obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne S
    let f : S → ℝ := fun z => if z = x₀ then 1 else 0
    refine ⟨dirichletForm P π f / stationaryVar π f, f, ?_, rfl⟩
    change 0 < stationaryVar π f
    unfold stationaryVar
    have hterm : 0 < π x₀ * π y₀ * (f x₀ - f y₀) ^ 2 := by
      simp only [f, ↓reduceIte, hne.symm, sub_zero, one_pow, mul_one]
      exact mul_pos (hπ x₀) (hπ y₀)
    have hinner : π x₀ * π y₀ * (f x₀ - f y₀) ^ 2 ≤
        ∑ y : S, π x₀ * π y * (f x₀ - f y) ^ 2 :=
      Finset.single_le_sum
        (f := fun y => π x₀ * π y * (f x₀ - f y) ^ 2)
        (fun y _ => mul_nonneg (mul_nonneg (hπ x₀).le (hπ y).le) (sq_nonneg (f x₀ - f y)))
        (Finset.mem_univ y₀)
    have houter : ∑ y : S, π x₀ * π y * (f x₀ - f y) ^ 2 ≤
        ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 :=
      Finset.single_le_sum
        (f := fun x => ∑ y : S, π x * π y * (f x - f y) ^ 2)
        (fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hπ x).le (hπ y).le) (sq_nonneg (f x - f y)))
        (Finset.mem_univ x₀)
    linarith
  · rintro _ ⟨f, hf, rfl⟩
    have hpoin := canonicalPaths_poincare_inequality Γ hρ hP (fun x => (hπ x).le) f
    rw [le_div_iff₀ hf, inv_mul_le_iff₀ hρ.1]
    exact hpoin

omit [DecidableEq S] in
/-- Weighted `L²(π)` inner-product representation of `stationaryVar` and `dirichletForm`
for a reversible stochastic matrix. -/
private lemma stationaryVar_and_dirichletForm_l2 {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (f : S → ℝ) :
    stationaryVar π f = ∑ x : S, π x * (f x - ∑ y : S, π y * f y) ^ 2 ∧
      dirichletForm P π f =
        ∑ x : S, π x * f x * (f x - (P *ᵥ f) x) := by
  constructor
  · have h1 :
        ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 =
          2 * (∑ x : S, π x * f x ^ 2) - 2 * (∑ x : S, π x * f x) ^ 2 := by
      have hexp : ∀ x y : S,
          π x * π y * (f x - f y) ^ 2 =
            π x * f x ^ 2 * π y - 2 * (π x * f x * (π y * f y)) + π x * (π y * f y ^ 2) := by
        intro x y; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hπ_prob.2, mul_one, one_mul]
      ring
    have h2 :
        ∑ x : S, π x * (f x - ∑ y : S, π y * f y) ^ 2 =
          (∑ x : S, π x * f x ^ 2) - (∑ x : S, π x * f x) ^ 2 := by
      have hexp : ∀ x : S,
          π x * (f x - ∑ y : S, π y * f y) ^ 2 =
            π x * f x ^ 2 - 2 * (∑ y : S, π y * f y) * (π x * f x) +
              (∑ y : S, π y * f y) ^ 2 * π x := by
        intro x; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hπ_prob.2, mul_one]
      ring
    rw [stationaryVar, h1, h2]
    ring
  · have hstat : IsStationary P π := isStationary_of_isReversible hP hrev
    have h1 :
        ∑ u : S, ∑ v : S, π u * P u v * (f u - f v) ^ 2 =
          2 * (∑ u : S, π u * f u ^ 2) - 2 * (∑ u : S, π u * f u * (P *ᵥ f) u) := by
      have hexp : ∀ u v : S,
          π u * P u v * (f u - f v) ^ 2 =
            π u * f u ^ 2 * P u v - 2 * (π u * f u * (P u v * f v)) + π u * P u v * f v ^ 2 := by
        intro u v; ring
      have hterm3 : ∑ u : S, ∑ v : S, π u * P u v * f v ^ 2 = ∑ v : S, π v * f v ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul, hstat v]
      have hterm1 : ∑ u : S, ∑ v : S, π u * f u ^ 2 * P u v = ∑ u : S, π u * f u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, hP.2 u, mul_one]
      have hterm2 :
          ∑ u : S, ∑ v : S, 2 * (π u * f u * (P u v * f v)) =
            2 * ∑ u : S, π u * f u * (P *ᵥ f) u := by
        simp_rw [← Finset.mul_sum, Matrix.mulVec, dotProduct]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hterm1, hterm2, hterm3]
      ring
    have h2 :
        ∑ x : S, π x * f x * (f x - (P *ᵥ f) x) =
          (∑ x : S, π x * f x ^ 2) - ∑ x : S, π x * f x * (P *ᵥ f) x := by
      have hexp : ∀ x : S,
          π x * f x * (f x - (P *ᵥ f) x) = π x * f x ^ 2 - π x * f x * (P *ᵥ f) x := by
        intro x; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
    rw [dirichletForm, h1, h2]
    ring

omit [DecidableEq S] in
/-- Contraction of a stochastic reversible operator in `L²(π)`:
`∑ x, π x * ((P *ᵥ g) x)^2 ≤ ∑ x, π x * (g x)^2`. -/
private lemma l2_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ : ∀ x, 0 ≤ π x) (g : S → ℝ) :
    ∑ x : S, π x * ((P *ᵥ g) x) ^ 2 ≤ ∑ x : S, π x * g x ^ 2 := by
  have hstat : IsStationary P π := isStationary_of_isReversible hP hrev
  have hpoint : ∀ x : S, ((P *ᵥ g) x) ^ 2 ≤ ∑ y : S, P x y * g y ^ 2 := by
    intro x
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun y : S => Real.sqrt (P x y))
      (g := fun y : S => Real.sqrt (P x y) * g y)
    have h1 : ∀ y : S, Real.sqrt (P x y) * (Real.sqrt (P x y) * g y) = P x y * g y := by
      intro y
      rw [← mul_assoc, Real.mul_self_sqrt (hP.1 x y)]
    have h2 : ∀ y : S, Real.sqrt (P x y) ^ 2 = P x y := fun y => Real.sq_sqrt (hP.1 x y)
    have h3 : ∀ y : S, (Real.sqrt (P x y) * g y) ^ 2 = P x y * g y ^ 2 := by
      intro y
      rw [mul_pow, Real.sq_sqrt (hP.1 x y)]
    simp_rw [h1, h2, h3] at hcs
    rw [hP.2 x, one_mul] at hcs
    exact hcs
  calc
    ∑ x : S, π x * ((P *ᵥ g) x) ^ 2
        ≤ ∑ x : S, π x * ∑ y : S, P x y * g y ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hπ x)
    _ = ∑ x : S, ∑ y : S, π x * P x y * g y ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y : S, (∑ x : S, π x * P x y) * g y ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
    _ = ∑ y : S, π y * g y ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by rw [hstat y]

omit [DecidableEq S] in
/-- The Dirichlet form of a reversible stochastic matrix is at most twice the
stationary variance. -/
private lemma dirichletForm_le_two_mul_stationaryVar {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (f : S → ℝ) :
    dirichletForm P π f ≤ 2 * stationaryVar π f := by
  let g : S → ℝ := fun x => f x - ∑ y : S, π y * f y
  have hdir_eq : dirichletForm P π f = dirichletForm P π g := by
    simp only [dirichletForm, g, sub_sub_sub_cancel_right]
  have hvar : stationaryVar π f = ∑ x : S, π x * g x ^ 2 :=
    (stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob f).1
  have hdir : dirichletForm P π g = ∑ x : S, π x * g x * (g x - (P *ᵥ g) x) :=
    (stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob g).2
  have hstep :
      ∑ x : S, π x * g x * (g x - (P *ᵥ g) x) ≤
        (3 / 2 : ℝ) * ∑ x : S, π x * g x ^ 2 +
          (1 / 2 : ℝ) * ∑ x : S, π x * ((P *ᵥ g) x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsq : 0 ≤ π x * (g x + (P *ᵥ g) x) ^ 2 :=
      mul_nonneg (hπ_prob.1 x) (sq_nonneg _)
    have hid :
        (3 / 2 : ℝ) * (π x * g x ^ 2) + (1 / 2 : ℝ) * (π x * ((P *ᵥ g) x) ^ 2) -
          π x * g x * (g x - (P *ᵥ g) x) =
        (1 / 2 : ℝ) * (π x * (g x + (P *ᵥ g) x) ^ 2) := by
      ring
    linarith
  have hl2 : ∑ x : S, π x * ((P *ᵥ g) x) ^ 2 ≤ ∑ x : S, π x * g x ^ 2 :=
    l2_mulVec_le hP hrev hπ_prob.1 g
  linarith

/-- One-step variance dissipation identity for the lazy chain:
`stationaryVar π (lazyChain P *ᵥ f) ≤ stationaryVar π f - (1 / 2) * dirichletForm P π f`. -/
private lemma stationaryVar_lazyChain_le_sub_half_dirichlet {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (f : S → ℝ) :
    stationaryVar π (lazyChain P *ᵥ f) ≤
      stationaryVar π f - (1 / 2 : ℝ) * dirichletForm P π f := by
  set μ : ℝ := ∑ y : S, π y * f y
  let g : S → ℝ := fun x => f x - μ
  have hstat : IsStationary P π := isStationary_of_isReversible hP hrev
  have hPg : ∀ x : S, (P *ᵥ g) x = (P *ᵥ f) x - μ := by
    intro x
    simp only [Matrix.mulVec, dotProduct, g, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hP.2 x, one_mul]
  have hLf : ∀ x : S, (lazyChain P *ᵥ f) x = (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * (P *ᵥ f) x := by
    intro x
    simp [lazyChain, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hmeanP : ∑ x : S, π x * (P *ᵥ f) x = μ := by
    calc
      ∑ x : S, π x * (P *ᵥ f) x
          = ∑ x : S, ∑ y : S, π x * (P x y * f y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ y : S, ∑ x : S, π x * P x y * f y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y : S, (∑ x : S, π x * P x y) * f y := by
              refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
      _ = μ := by
              refine Finset.sum_congr rfl fun y _ => by rw [hstat y]
  have hmeanL : ∑ x : S, π x * (lazyChain P *ᵥ f) x = μ := by
    calc
      ∑ x : S, π x * (lazyChain P *ᵥ f) x
          = ∑ x : S, ((1 / 2 : ℝ) * (π x * f x) + (1 / 2 : ℝ) * (π x * (P *ᵥ f) x)) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hLf x]; ring
      _ = (1 / 2 : ℝ) * (∑ x : S, π x * f x) + (1 / 2 : ℝ) * (∑ x : S, π x * (P *ᵥ f) x) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = μ := by rw [hmeanP]; ring
  have hdir_g : dirichletForm P π g = dirichletForm P π f := by
    simp only [dirichletForm, g, sub_sub_sub_cancel_right]
  have hvarL : stationaryVar π (lazyChain P *ᵥ f) =
      (1 / 4 : ℝ) * (∑ x : S, π x * g x ^ 2) +
      (1 / 2 : ℝ) * (∑ x : S, π x * g x * (P *ᵥ g) x) +
      (1 / 4 : ℝ) * (∑ x : S, π x * ((P *ᵥ g) x) ^ 2) := by
    rw [(stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob (lazyChain P *ᵥ f)).1, hmeanL]
    calc
      ∑ x : S, π x * ((lazyChain P *ᵥ f) x - μ) ^ 2
          = ∑ x : S, ((1 / 4 : ℝ) * (π x * g x ^ 2) +
              (1 / 2 : ℝ) * (π x * g x * (P *ᵥ g) x) +
              (1 / 4 : ℝ) * (π x * ((P *ᵥ g) x) ^ 2)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hx : (lazyChain P *ᵥ f) x - μ = (1 / 2 : ℝ) * (g x + (P *ᵥ g) x) := by
                rw [hLf x, hPg x]; dsimp [g]; ring
              rw [hx]; ring
      _ = (1 / 4 : ℝ) * (∑ x : S, π x * g x ^ 2) +
          (1 / 2 : ℝ) * (∑ x : S, π x * g x * (P *ᵥ g) x) +
          (1 / 4 : ℝ) * (∑ x : S, π x * ((P *ᵥ g) x) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hl2 : ∑ x : S, π x * ((P *ᵥ g) x) ^ 2 ≤ ∑ x : S, π x * g x ^ 2 :=
    l2_mulVec_le hP hrev hπ_prob.1 g
  have hvarf : stationaryVar π f = ∑ x : S, π x * g x ^ 2 :=
    (stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob f).1
  have hdirf : dirichletForm P π f =
      (∑ x : S, π x * g x ^ 2) - ∑ x : S, π x * g x * (P *ᵥ g) x := by
    rw [← hdir_g, (stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob g).2]
    calc
      ∑ x : S, π x * g x * (g x - (P *ᵥ g) x)
          = ∑ x : S, (π x * g x ^ 2 - π x * g x * (P *ᵥ g) x) := by
              refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : S, π x * g x ^ 2) - ∑ x : S, π x * g x * (P *ᵥ g) x :=
              Finset.sum_sub_distrib _ _
  linarith

/-- Multi-step variance contraction of the lazy chain under a Poincaré inequality
`stationaryVar π f ≤ ρ * dirichletForm P π f`. -/
private lemma stationaryVar_lazyChain_pow_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hpoin : ∀ f : S → ℝ, stationaryVar π f ≤ ρ * dirichletForm P π f)
    (t : ℕ) (f : S → ℝ) :
    stationaryVar π ((lazyChain P ^ t) *ᵥ f) ≤
      (1 - 1 / (2 * ρ)) ^ t * stationaryVar π f := by
  have hvar_nonneg : ∀ g : S → ℝ, 0 ≤ stationaryVar π g := fun g => by
    unfold stationaryVar
    exact mul_nonneg (by norm_num) <|
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hπ_prob.1 x) (hπ_prob.1 y)) (sq_nonneg _)
  have hdir_nonneg : ∀ g : S → ℝ, 0 ≤ dirichletForm P π g := fun g => by
    unfold dirichletForm
    exact mul_nonneg (by norm_num) <|
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (hπ_prob.1 u) (hP.1 u v)) (sq_nonneg _)
  rcases eq_or_lt_of_le (hvar_nonneg f) with h0 | hpos
  · have hmono : ∀ n : ℕ, stationaryVar π ((lazyChain P ^ n) *ᵥ f) ≤ stationaryVar π f := by
      intro n
      induction n with
      | zero => simp [pow_zero, Matrix.one_mulVec]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have hstep := stationaryVar_lazyChain_le_sub_half_dirichlet hP hrev hπ_prob
          ((lazyChain P ^ n) *ᵥ f)
        have hdir := hdir_nonneg ((lazyChain P ^ n) *ᵥ f)
        linarith
    have hle := hmono t
    rw [← h0, mul_zero]
    linarith
  · have h2ρ : 1 ≤ 2 * ρ := by
      have h1 := hpoin f
      have h2 := dirichletForm_le_two_mul_stationaryVar hP hrev hπ_prob f
      nlinarith
    have hfac_nonneg : 0 ≤ 1 - 1 / (2 * ρ) := by
      have hle : 1 / (2 * ρ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact h2ρ
      linarith
    induction t with
    | zero => simp [pow_zero, Matrix.one_mulVec]
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hstep := stationaryVar_lazyChain_le_sub_half_dirichlet hP hrev hπ_prob
        ((lazyChain P ^ t) *ᵥ f)
      have hpoin_t := hpoin ((lazyChain P ^ t) *ᵥ f)
      have hdiv : stationaryVar π ((lazyChain P ^ t) *ᵥ f) / ρ ≤
          dirichletForm P π ((lazyChain P ^ t) *ᵥ f) :=
        (div_le_iff₀ hρ_pos).mpr (by linarith)
      have hone :
          stationaryVar π (lazyChain P *ᵥ ((lazyChain P ^ t) *ᵥ f)) ≤
            (1 - 1 / (2 * ρ)) * stationaryVar π ((lazyChain P ^ t) *ᵥ f) := by
        calc
          stationaryVar π (lazyChain P *ᵥ ((lazyChain P ^ t) *ᵥ f))
              ≤ stationaryVar π ((lazyChain P ^ t) *ᵥ f) -
                  (1 / 2 : ℝ) * dirichletForm P π ((lazyChain P ^ t) *ᵥ f) := hstep
          _ ≤ stationaryVar π ((lazyChain P ^ t) *ᵥ f) -
                  (1 / 2 : ℝ) * (stationaryVar π ((lazyChain P ^ t) *ᵥ f) / ρ) := by linarith
          _ = (1 - 1 / (2 * ρ)) * stationaryVar π ((lazyChain P ^ t) *ᵥ f) := by ring
      calc
        stationaryVar π (lazyChain P *ᵥ ((lazyChain P ^ t) *ᵥ f))
            ≤ (1 - 1 / (2 * ρ)) * stationaryVar π ((lazyChain P ^ t) *ᵥ f) := hone
        _ ≤ (1 - 1 / (2 * ρ)) * ((1 - 1 / (2 * ρ)) ^ t * stationaryVar π f) :=
            mul_le_mul_of_nonneg_left ih hfac_nonneg
        _ = (1 - 1 / (2 * ρ)) ^ (t + 1) * stationaryVar π f := by
            rw [← mul_assoc, ← pow_succ']

/-- Reversibility and stochasticity are preserved by powers of `lazyChain P`. -/
private lemma lazyChain_pow_isStochastic_and_isReversible {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (t : ℕ) :
    IsStochasticMatrix (lazyChain P ^ t) ∧ IsReversible (lazyChain P ^ t) π := by
  have hL_stoch : IsStochasticMatrix (lazyChain P) := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [lazyChain, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hPxy := hP.1 x y
      split_ifs <;> linarith
    · simp only [lazyChain, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hP.2 x]
      norm_num
  have hL_rev : IsReversible (lazyChain P) π := by
    intro x y
    simp only [lazyChain, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := Ne.symm h
      simp only [h, h', ↓reduceIte, mul_zero, zero_add]
      have := hrev x y
      linarith
  induction t with
  | zero =>
    rw [pow_zero]
    refine ⟨⟨fun x y => ?_, fun x => ?_⟩, fun x y => ?_⟩
    · by_cases h : x = y <;> simp [Matrix.one_apply, h]
    · simp [Matrix.one_apply]
    · by_cases h : x = y
      · subst h; rfl
      · simp [h, Ne.symm h]
  | succ t ih =>
    refine ⟨⟨fun x y => ?_, fun x => ?_⟩, fun x y => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih.1.1 x z) (hL_stoch.1 z y)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ z : S, ∑ y : S, (lazyChain P ^ t) x z * lazyChain P z y
            = ∑ z : S, (lazyChain P ^ t) x z * ∑ y : S, lazyChain P z y := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ z : S, (lazyChain P ^ t) x z * 1 := by
              refine Finset.sum_congr rfl fun z _ => by rw [hL_stoch.2 z]
        _ = 1 := by simp [ih.1.2 x]
    · calc
        π x * (lazyChain P ^ (t + 1)) x y
            = π x * (lazyChain P ^ t * lazyChain P) x y := by rw [pow_succ]
        _ = ∑ z : S, π x * ((lazyChain P ^ t) x z * lazyChain P z y) := by
              rw [Matrix.mul_apply, Finset.mul_sum]
        _ = ∑ z : S, π y * (lazyChain P y z * (lazyChain P ^ t) z x) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have h1 := ih.2 x z
              have h2 := hL_rev z y
              calc
                π x * ((lazyChain P ^ t) x z * lazyChain P z y)
                    = (π x * (lazyChain P ^ t) x z) * lazyChain P z y := by ring
                _ = (π z * (lazyChain P ^ t) z x) * lazyChain P z y := by rw [h1]
                _ = (π z * lazyChain P z y) * (lazyChain P ^ t) z x := by ring
                _ = (π y * lazyChain P y z) * (lazyChain P ^ t) z x := by rw [h2]
                _ = π y * (lazyChain P y z * (lazyChain P ^ t) z x) := by ring
        _ = π y * (lazyChain P * lazyChain P ^ t) y x := by
              rw [Matrix.mul_apply, Finset.mul_sum]
        _ = π y * (lazyChain P ^ (t + 1)) y x := by rw [pow_succ']

/-- Cauchy-Schwarz upper bound relating total variation distance from stationarity to
the `L²(π)` variance of the density ratio. -/
private lemma tvDist_pow_le_half_sqrt_var {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (t : ℕ) (x : S) :
    tvDist (fun y => (lazyChain P ^ t) x y) π ≤
      (1 / 2 : ℝ) *
        Real.sqrt (stationaryVar π
          ((lazyChain P ^ t) *ᵥ (fun y => if y = x then (π x)⁻¹ else 0))) := by
  set Q : Matrix S S ℝ := lazyChain P ^ t
  set f : S → ℝ := fun y => if y = x then (π x)⁻¹ else 0
  set g : S → ℝ := Q *ᵥ f
  obtain ⟨hQ_stoch, hQ_rev⟩ := lazyChain_pow_isStochastic_and_isReversible hP hrev t
  have hπg : ∀ y, π y * g y = Q x y := by
    intro y
    have hxne : π x ≠ 0 := ne_of_gt (hπ x)
    have hgy : g y = Q y x * (π x)⁻¹ := by
      simp [g, f, Matrix.mulVec, dotProduct]
    rw [hgy, ← mul_assoc, ← hQ_rev x y, mul_comm (π x), mul_assoc, mul_inv_cancel₀ hxne, mul_one]
  have hmean : ∑ y : S, π y * g y = 1 := by
    simp_rw [hπg]
    exact hQ_stoch.2 x
  have hvar : stationaryVar π g = ∑ y : S, π y * (g y - 1) ^ 2 := by
    rw [(stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob g).1, hmean]
  have habs : ∀ y, |Q x y - π y| = π y * |g y - 1| := by
    intro y
    rw [← hπg y, show π y * g y - π y = π y * (g y - 1) by ring, abs_mul, abs_of_pos (hπ y)]
  rw [tvDist, hvar]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  simp_rw [habs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun y : S => Real.sqrt (π y))
    (g := fun y : S => Real.sqrt (π y) * |g y - 1|)
  have h1 : ∀ y : S, Real.sqrt (π y) * (Real.sqrt (π y) * |g y - 1|) = π y * |g y - 1| := by
    intro y
    rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (hπ y))]
  have h2 : ∀ y : S, Real.sqrt (π y) ^ 2 = π y := fun y => Real.sq_sqrt (le_of_lt (hπ y))
  have h3 : ∀ y : S, (Real.sqrt (π y) * |g y - 1|) ^ 2 = π y * (g y - 1) ^ 2 := by
    intro y
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hπ y)), sq_abs]
  simp_rw [h1, h2, h3] at hcs
  rw [hπ_prob.2, one_mul] at hcs
  exact hcs

/-- Canonical-paths total-variation decay bound for the lazy chain `lazyChain P`:
if `P` is reversible with positive stationary distribution `π` and admits a canonical
path system with congestion bound `ρ > 0`, then for every state `x` and step `t`,
`tvDist (fun y => (lazyChain P ^ t) x y) π ≤ (1/2) * √((1 - π x) / π x) * exp(-t / (4ρ))`. -/
theorem canonicalPaths_lazyChain_tvDist_le [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (Γ : CanonicalPathSystem P) {ρ : ℝ}
    (hρ : HasCongestionBound Γ π ρ) (t : ℕ) (x : S) :
    tvDist (fun y => (lazyChain P ^ t) x y) π ≤
      (1 / 2 : ℝ) * Real.sqrt ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (4 * ρ)) := by
  let f : S → ℝ := fun y => if y = x then (π x)⁻¹ else 0
  have htv := tvDist_pow_le_half_sqrt_var hP hrev hπ_prob hπ t x
  have hpoin : ∀ g : S → ℝ, stationaryVar π g ≤ ρ * dirichletForm P π g :=
    fun g => canonicalPaths_poincare_inequality Γ hρ hP.1 (fun y => (hπ y).le) g
  have hvar_pow := stationaryVar_lazyChain_pow_le hP hrev hπ_prob hρ.1 hpoin t f
  have hπx_pos : 0 < π x := hπ x
  have hπx_ne : π x ≠ 0 := hπx_pos.ne'
  have hmean : ∑ y : S, π y * f y = 1 := by
    simp [f, mul_inv_cancel₀ hπx_ne]
  have hvar_f : stationaryVar π f = (1 - π x) / π x := by
    rw [(stationaryVar_and_dirichletForm_l2 hP hrev hπ_prob f).1, hmean]
    have hsplit :
        ∑ y : S, π y * (f y - 1) ^ 2 =
          π x * ((π x)⁻¹ - 1) ^ 2 + ∑ y ∈ Finset.univ.erase x, π y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      congr 1
      · simp [f]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        simp [f, hyx]
    have herase : ∑ y ∈ Finset.univ.erase x, π y = 1 - π x := by
      have hsum := hπ_prob.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum
      linarith
    rw [hsplit, herase]
    field_simp [hπx_ne]
    ring
  have hπx_lt : π x < 1 := by
    obtain ⟨y, hyx⟩ := exists_ne x
    have hle : π x + π y ≤ ∑ z : S, π z := by
      have hsub : ({x, y} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (hπ z).le)
      rw [Finset.sum_pair hyx.symm] at hsum
      exact hsum
    linarith [hπ y, hπ_prob.2]
  have hvar_f_pos : 0 < stationaryVar π f := by
    rw [hvar_f]
    exact div_pos (by linarith) hπx_pos
  have hbase_nonneg : 0 ≤ 1 - 1 / (2 * ρ) := by
    have h1 : stationaryVar π f ≤ ρ * dirichletForm P π f := hpoin f
    have h2 : dirichletForm P π f ≤ 2 * stationaryVar π f :=
      dirichletForm_le_two_mul_stationaryVar hP hrev hπ_prob f
    have h3 : stationaryVar π f ≤ (2 * ρ) * stationaryVar π f := by
      nlinarith [hρ.1]
    have h4 : 1 ≤ 2 * ρ := by nlinarith
    have h5 : 1 / (2 * ρ) ≤ 1 := by
      rw [div_le_one (by linarith [hρ.1])]
      exact h4
    linarith
  have hpow_le : (1 - 1 / (2 * ρ)) ^ t ≤ Real.exp (-(t : ℝ) / (2 * ρ)) := by
    have h1 : 1 - 1 / (2 * ρ) ≤ Real.exp (-(1 / (2 * ρ))) := by
      have := Real.add_one_le_exp (-(1 / (2 * ρ)))
      linarith
    calc
      (1 - 1 / (2 * ρ)) ^ t ≤ (Real.exp (-(1 / (2 * ρ)))) ^ t :=
        pow_le_pow_left₀ hbase_nonneg h1 t
      _ = Real.exp ((t : ℝ) * -(1 / (2 * ρ))) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp (-(t : ℝ) / (2 * ρ)) := by
        congr 1; ring
  have hvar_le :
      stationaryVar π ((lazyChain P ^ t) *ᵥ f) ≤
        ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (2 * ρ)) := by
    calc
      stationaryVar π ((lazyChain P ^ t) *ᵥ f)
          ≤ (1 - 1 / (2 * ρ)) ^ t * stationaryVar π f := hvar_pow
      _ = (1 - 1 / (2 * ρ)) ^ t * ((1 - π x) / π x) := by rw [hvar_f]
      _ ≤ Real.exp (-(t : ℝ) / (2 * ρ)) * ((1 - π x) / π x) :=
        mul_le_mul_of_nonneg_right hpow_le (by rw [← hvar_f]; exact hvar_f_pos.le)
      _ = ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (2 * ρ)) := mul_comm _ _
  have hsqrt_le :
      Real.sqrt (stationaryVar π ((lazyChain P ^ t) *ᵥ f)) ≤
        Real.sqrt ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (4 * ρ)) := by
    calc
      Real.sqrt (stationaryVar π ((lazyChain P ^ t) *ᵥ f))
          ≤ Real.sqrt (((1 - π x) / π x) * Real.exp (-(t : ℝ) / (2 * ρ))) :=
            Real.sqrt_le_sqrt hvar_le
      _ = Real.sqrt ((1 - π x) / π x) * Real.sqrt (Real.exp (-(t : ℝ) / (2 * ρ))) :=
            Real.sqrt_mul (by rw [← hvar_f]; exact hvar_f_pos.le) _
      _ = Real.sqrt ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (4 * ρ)) := by
            congr 1
            rw [show -(t : ℝ) / (2 * ρ) = -(t : ℝ) / (4 * ρ) + -(t : ℝ) / (4 * ρ) by ring,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
  calc
    tvDist (fun y => (lazyChain P ^ t) x y) π
        ≤ (1 / 2 : ℝ) * Real.sqrt (stationaryVar π ((lazyChain P ^ t) *ᵥ f)) := htv
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (4 * ρ))) := by
        gcongr
    _ = (1 / 2 : ℝ) * Real.sqrt ((1 - π x) / π x) * Real.exp (-(t : ℝ) / (4 * ρ)) := by
        ring

/-- Canonical-paths total-variation mixing time upper bound for the lazy chain
`lazyChain P`: for every `ε > 0`,
`mixingTime (lazyChain P) π ε ≤ ⌈4 * ρ * log (1 / (2 * ε * √(min_x π x)))⌉₊`. -/
theorem canonicalPaths_lazyChain_mixingTime_le [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversible P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (Γ : CanonicalPathSystem P) {ρ : ℝ}
    (hρ : HasCongestionBound Γ π ρ) {ε : ℝ} (hε : 0 < ε) :
    mixingTime (lazyChain P) π ε ≤
      ⌈(4 * ρ) * Real.log (1 / (2 * ε *
        Real.sqrt (Finset.univ.inf' Finset.univ_nonempty π)))⌉₊ := by
  apply Nat.sInf_le
  intro x
  set πmin := Finset.univ.inf' Finset.univ_nonempty π
  set t₀ := ⌈(4 * ρ) * Real.log (1 / (2 * ε * Real.sqrt πmin))⌉₊
  have hπmin_pos : 0 < πmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun y _ => hπ y
  have hπmin_le : πmin ≤ π x := Finset.inf'_le π (Finset.mem_univ x)
  have hsqrt_pos : 0 < Real.sqrt πmin := Real.sqrt_pos.mpr hπmin_pos
  have h4ρ_pos : 0 < 4 * ρ := by linarith [hρ.1]
  have hsqrt_le : Real.sqrt ((1 - π x) / π x) ≤ 1 / Real.sqrt πmin := by
    calc Real.sqrt ((1 - π x) / π x)
        ≤ Real.sqrt (1 / πmin) := by
          apply Real.sqrt_le_sqrt
          calc (1 - π x) / π x ≤ 1 / π x := by
                apply div_le_div_of_nonneg_right _ (le_of_lt (hπ x))
                linarith [hπ x]
            _ ≤ 1 / πmin := one_div_le_one_div_of_le hπmin_pos hπmin_le
      _ = 1 / Real.sqrt πmin := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hexp_le : Real.exp (-(t₀ : ℝ) / (4 * ρ)) ≤ 2 * ε * Real.sqrt πmin := by
    have ht₀ : (4 * ρ) * Real.log (1 / (2 * ε * Real.sqrt πmin)) ≤ (t₀ : ℝ) := Nat.le_ceil _
    have hdiv : Real.log (1 / (2 * ε * Real.sqrt πmin)) ≤ (t₀ : ℝ) / (4 * ρ) :=
      (le_div_iff₀' h4ρ_pos).mpr ht₀
    have hneg : -(t₀ : ℝ) / (4 * ρ) ≤ -Real.log (1 / (2 * ε * Real.sqrt πmin)) := by
      rw [neg_div]
      linarith
    calc Real.exp (-(t₀ : ℝ) / (4 * ρ))
        ≤ Real.exp (-Real.log (1 / (2 * ε * Real.sqrt πmin))) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (1 / (2 * ε * Real.sqrt πmin))))⁻¹ := Real.exp_neg _
      _ = (1 / (2 * ε * Real.sqrt πmin))⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = 2 * ε * Real.sqrt πmin := by simp
  calc tvDist (fun y => (lazyChain P ^ t₀) x y) π
      ≤ (1 / 2 : ℝ) * Real.sqrt ((1 - π x) / π x) * Real.exp (-(t₀ : ℝ) / (4 * ρ)) :=
        canonicalPaths_lazyChain_tvDist_le hP hrev hπ_prob hπ Γ hρ t₀ x
    _ ≤ (1 / 2 : ℝ) * (1 / Real.sqrt πmin) * (2 * ε * Real.sqrt πmin) := by gcongr
    _ = ε := by
        have hne : Real.sqrt πmin ≠ 0 := ne_of_gt hsqrt_pos
        field_simp

end CanonicalPaths

end PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain
