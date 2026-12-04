module

public import Mathlib.Data.Finset.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TauCeti.Topology.WedgeSum

/-!
# Combinatorial Discrete Morse Theory: Partial Matchings and Element Matchings

Combinatorial discrete Morse theory on finite families of finite sets, following Forman (1998)
and Jonsson (2008, Chapter 4): downward-to-upward partial matchings, gradient paths and acyclicity,
strict topological-order rankings, element matchings, Jonsson's union lemma, and iterated
element-matching sequences.

## Main declarations

- `PreAbstractSimplicialComplex.PartialMatching`, `PartialMatching.empty`,
  `PartialMatching.domain`, `PartialMatching.IsLowerMatched`, `PartialMatching.IsUpperMatched`,
  `PartialMatching.IsMatched`, `PartialMatching.matchedPairs`, `PartialMatching.criticalFaces`,
  `PartialMatching.GradStep`, `PartialMatching.IsAcyclic`,
  `PartialMatching.isAcyclic_iff_exists_rank`.
- `PreAbstractSimplicialComplex.elementMatching`, `mem_criticalFaces_elementMatching_iff`,
  `elementMatching_isAcyclic`, `PartialMatching.union`, `PartialMatching.criticalFaces_union`,
  `PartialMatching.union_of_isAcyclic`, `elementMatchingRem`, `elementMatchingSeq`,
  `criticalFaces_elementMatchingSeq`, `elementMatchingSeq_isAcyclic`,
  `elementMatchingRem_anti`, `elementMatchingRem_take_anti`,
  `mem_elementMatchingRem_succ_iff`, `mem_elementMatchingRem_of_forall`.
-/

@[expose] public noncomputable section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Partial matchings and acyclicity on finite set families -/

section PartialMatchingSection

variable {ι : Type*}

/-- A downward-to-upward partial matching on a finite family `F` of finite sets, pairing lower
faces `σ ∈ F` with upper cofaces `τ ∈ F` covering them (`σ ⋖ τ`) in pairwise disjoint pairs. -/
@[ext]
structure PartialMatching (F : Finset (Finset ι)) where
  /-- Downward-to-upward pairing map sending a lower matched face `σ` to `some τ`. -/
  pair : Finset ι → Option (Finset ι)
  /-- Every lower matched face belongs to `F`. -/
  lower_mem : ∀ {σ τ}, pair σ = some τ → σ ∈ F
  /-- Every upper matched face belongs to `F`. -/
  upper_mem : ∀ {σ τ}, pair σ = some τ → τ ∈ F
  /-- Every matched pair `(σ, τ)` is a cover relation `σ ⋖ τ`. -/
  covBy : ∀ {σ τ}, pair σ = some τ → σ ⋖ τ
  /-- Different lower faces are never matched with the same upper face. -/
  pair_inj : ∀ {σ₁ σ₂ τ}, pair σ₁ = some τ → pair σ₂ = some τ → σ₁ = σ₂
  /-- An upper matched face is never itself a lower matched face. -/
  upper_not_lower : ∀ {σ τ}, pair σ = some τ → pair τ = none

namespace PartialMatching

variable {F : Finset (Finset ι)}

/-- The empty partial matching on `F` in which every face is critical. -/
def empty (F : Finset (Finset ι)) : PartialMatching F where
  pair _ := none
  lower_mem h := by simp at h
  upper_mem h := by simp at h
  covBy h := by simp at h
  pair_inj h := by simp at h
  upper_not_lower h := by simp at h

@[simp] theorem empty_pair (σ : Finset ι) : (empty F).pair σ = none := rfl

/-- The finite set of lower matched faces of `M`. -/
def domain (M : PartialMatching F) : Finset (Finset ι) :=
  F.filter fun σ ↦ (M.pair σ).isSome

@[simp]
theorem mem_domain_iff {M : PartialMatching F} {σ : Finset ι} :
    σ ∈ M.domain ↔ ∃ τ, M.pair σ = some τ := by
  simp only [domain, Finset.mem_filter, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨τ, h⟩ ↦ ⟨M.lower_mem h, τ, h⟩⟩

/-- Predicate asserting that `σ` is the lower face of a matched pair in `M`. -/
def IsLowerMatched (M : PartialMatching F) (σ : Finset ι) : Prop := ∃ τ, M.pair σ = some τ

/-- Predicate asserting that `τ` is the upper face of a matched pair in `M`. -/
def IsUpperMatched (M : PartialMatching F) (τ : Finset ι) : Prop := ∃ σ, M.pair σ = some τ

/-- Predicate asserting that `ω` participates in some matched pair of `M`. -/
def IsMatched (M : PartialMatching F) (ω : Finset ι) : Prop :=
  M.IsLowerMatched ω ∨ M.IsUpperMatched ω

theorem IsLowerMatched.mem {M : PartialMatching F} {σ : Finset ι} (h : M.IsLowerMatched σ) :
    σ ∈ F := let ⟨_, hτ⟩ := h; M.lower_mem hτ

theorem IsUpperMatched.mem {M : PartialMatching F} {τ : Finset ι} (h : M.IsUpperMatched τ) :
    τ ∈ F := let ⟨_, hσ⟩ := h; M.upper_mem hσ

theorem IsMatched.mem {M : PartialMatching F} {ω : Finset ι} (h : M.IsMatched ω) : ω ∈ F :=
  h.elim IsLowerMatched.mem IsUpperMatched.mem

/-- The finite set of matched pairs `(σ, τ)` of `M`. -/
def matchedPairs [DecidableEq ι] (M : PartialMatching F) : Finset (Finset ι × Finset ι) :=
  F.biUnion fun σ ↦ match M.pair σ with
    | none => ∅
    | some τ => {(σ, τ)}

@[simp]
theorem mem_matchedPairs_iff [DecidableEq ι] {M : PartialMatching F} {p : Finset ι × Finset ι} :
    p ∈ M.matchedPairs ↔ M.pair p.1 = some p.2 := by
  simp only [matchedPairs, Finset.mem_biUnion]
  refine ⟨?_, fun hp ↦ ⟨p.1, M.lower_mem hp, by simp [hp]⟩⟩
  rintro ⟨σ, _, hp⟩
  cases h : M.pair σ with
  | none => simp [h] at hp
  | some τ =>
    simp only [h, Finset.mem_singleton] at hp
    cases hp
    exact h

/-- The critical (unmatched) faces of `M` in `F`. -/
noncomputable def criticalFaces (F : Finset (Finset ι)) (M : PartialMatching F) :
    Finset (Finset ι) := by
  classical
  exact F.filter fun ω ↦ ¬ M.IsMatched ω

@[simp]
theorem mem_criticalFaces_iff {M : PartialMatching F} {ω : Finset ι} :
    ω ∈ criticalFaces F M ↔ ω ∈ F ∧ ¬ M.IsMatched ω := by
  simp [criticalFaces]

theorem criticalFaces_subset (M : PartialMatching F) : criticalFaces F M ⊆ F :=
  fun _ hω ↦ (mem_criticalFaces_iff.mp hω).1

@[simp]
theorem criticalFaces_empty (F : Finset (Finset ι)) :
    criticalFaces F (empty F) = F := by
  ext ω
  simp [IsMatched, IsLowerMatched, IsUpperMatched]

lemma card_eq_of_covBy {σ τ : Finset ι} (h : σ ⋖ τ) : τ.card = σ.card + 1 := by
  classical
  obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset h.1
  have heq : insert x σ = τ :=
    eq_of_le_of_not_lt (Finset.insert_subset hxτ h.1.subset) (h.2 (Finset.ssubset_insert hxσ))
  rw [← heq, Finset.card_insert_of_notMem hxσ]

lemma covBy_iff_exists_insert [DecidableEq ι] {σ τ : Finset ι} :
    σ ⋖ τ ↔ ∃ x ∉ σ, insert x σ = τ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset h.1
    exact ⟨x, hxσ,
      eq_of_le_of_not_lt (Finset.insert_subset hxτ h.1.subset) (h.2 (Finset.ssubset_insert hxσ))⟩
  · rintro ⟨x, hxσ, rfl⟩
    refine ⟨Finset.ssubset_insert hxσ, fun ω hσω hωτ ↦ ?_⟩
    obtain ⟨y, hyω, hyσ⟩ := Finset.exists_of_ssubset hσω
    obtain rfl : y = x := (Finset.mem_insert.mp (hωτ.subset hyω)).resolve_right hyσ
    exact hωτ.not_subset (Finset.insert_subset hyω hσω.subset)

/-- One step along a gradient path of `M`: `σ' ≺ σ` means `M.pair σ = some τ` for a coface `τ`
properly containing `σ'` with `σ' ≠ σ`. -/
def GradStep (M : PartialMatching F) (σ' σ : Finset ι) : Prop :=
  ∃ τ, M.pair σ = some τ ∧ σ' ⊂ τ ∧ σ' ≠ σ

theorem GradStep.mem_domain {M : PartialMatching F} {σ' σ : Finset ι} (h : M.GradStep σ' σ) :
    σ ∈ M.domain := let ⟨τ, hτ, _, _⟩ := h; mem_domain_iff.mpr ⟨τ, hτ⟩

theorem GradStep.ne {M : PartialMatching F} {σ' σ : Finset ι} (h : M.GradStep σ' σ) :
    σ' ≠ σ := let ⟨_, _, _, hne⟩ := h; hne

theorem GradStep.card_le {M : PartialMatching F} {σ' σ : Finset ι} (h : M.GradStep σ' σ) :
    σ'.card ≤ σ.card := by
  obtain ⟨τ, hτ, hsub, _⟩ := h
  have := Finset.card_lt_card hsub
  have := card_eq_of_covBy (M.covBy hτ)
  omega

/-- A partial matching `M` is **acyclic** if it admits no closed directed gradient cycle
`σ₀, σ₁, ..., σ_{t-1}` (`t ≥ 2`) with `σ_{i+1 mod t} ⊂ τ_i` and `σ_{i+1 mod t} ≠ σ_i` where
`M.pair σ_i = some τ_i`. -/
def IsAcyclic (M : PartialMatching F) : Prop :=
  ∀ (t : ℕ) (ht : 2 ≤ t) (γ : Fin t → Finset ι),
    ¬ ∀ i : Fin t, M.GradStep (γ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩) (γ i)

theorem empty_isAcyclic (F : Finset (Finset ι)) : (empty F).IsAcyclic := by
  intro t _ γ hγ
  obtain ⟨_, hτ, _, _⟩ := hγ ⟨0, by omega⟩
  simp at hτ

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
        rw [h1, List.getElem?_append_right le_rfl]
        simp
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
    by_contra hlt
    have hs := hchain 0 (by omega)
    have h1 : L[1]'(by omega) = x₀ := by convert hLlast using 2; omega
    rw [hL0, h1] at hs
    exact hirr x₀ hs
  let t := L.length - 1
  refine ⟨t, by omega, fun i ↦ L[i.val]'(by omega), fun i ↦ ?_⟩
  by_cases hi : i.val + 1 < t
  · simp only [Nat.mod_eq_of_lt hi]
    exact hchain i.val (by omega)
  · have hit : i.val + 1 = t := by omega
    have hmod : (i.val + 1) % t = 0 := by rw [hit, Nat.mod_self]
    have hzero_eq : L[(i.val + 1) % t]'(by omega) = L[0]'(by omega) := by congr 1
    have hlast_eq : L[L.length - 1]'(by omega) = L[i.val + 1]'(by omega) := by congr 1; omega
    dsimp only
    rw [hzero_eq, hL0, ← hLlast, hlast_eq]
    exact hchain i.val (by omega)

private lemma not_cycle_of_strict_decreases {t : ℕ} (ht : 2 ≤ t) {f : Fin t → ℕ}
    (hstep : ∀ i : Fin t, f ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ < f i) : False := by
  have hdec : ∀ k (hk : k < t), f ⟨k, hk⟩ ≤ f ⟨0, by omega⟩ - k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hs := hstep ⟨k, by omega⟩
      simp only [Nat.mod_eq_of_lt hk] at hs
      have ihk := ih (by omega)
      omega
  have hlast := hstep ⟨t - 1, by omega⟩
  have hmod : (t - 1 + 1) % t = 0 := by
    have : t - 1 + 1 = t := by omega
    simp [this]
  simp only [hmod] at hlast
  have ihlast := hdec (t - 1) (by omega)
  omega

/-- An acyclic partial matching admits no nonempty closed gradient walk. -/
theorem IsAcyclic.not_transGen_self {M : PartialMatching F} (hM : M.IsAcyclic) (σ : Finset ι) :
    ¬ Relation.TransGen M.GradStep σ σ := by
  intro hcycle
  obtain ⟨t, ht, c, hc⟩ := exists_cycle_of_transGen_self hcycle fun _ h ↦ h.ne rfl
  let γ : Fin t → Finset ι := fun i ↦ c ⟨t - 1 - i.val, by omega⟩
  refine hM t ht γ fun i ↦ ?_
  by_cases hi : i.val + 1 < t
  · have h1 : γ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ = c ⟨t - 1 - (i.val + 1), by omega⟩ :=
      congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt hi]))
    have h2 : γ i = c ⟨((t - 1 - (i.val + 1)) + 1) % t, Nat.mod_lt _ (by omega)⟩ :=
      congrArg c (Fin.ext (by
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega))
    rw [h1, h2]
    exact hc _
  · have hit : i.val + 1 = t := by omega
    have h1 : γ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ = c ⟨t - 1, by omega⟩ :=
      congrArg c (Fin.ext (by simp [hit]))
    have h2 : γ i = c ⟨((t - 1) + 1) % t, Nat.mod_lt _ (by omega)⟩ :=
      congrArg c (Fin.ext (by
        dsimp only
        have : t - 1 + 1 = t := by omega
        simp [this]
        omega))
    rw [h1, h2]
    exact hc _

/-- Acyclicity of a partial matching on a finite family is equivalent to the existence of a
strict topological-order ranking decreasing along every gradient step. -/
theorem isAcyclic_iff_exists_rank (M : PartialMatching F) :
    M.IsAcyclic ↔ ∃ rank : Finset ι → ℕ, ∀ ⦃σ' σ⦄, M.GradStep σ' σ → rank σ' < rank σ := by
  constructor
  · intro hM
    classical
    let rank : Finset ι → ℕ := fun σ ↦
      (M.domain.filter fun ω ↦ Relation.TransGen M.GradStep ω σ).card +
        if σ ∈ M.domain then 1 else 0
    refine ⟨rank, fun σ' σ hstep ↦ ?_⟩
    have hσdom : σ ∈ M.domain := hstep.mem_domain
    by_cases hσ'dom : σ' ∈ M.domain
    · have hsub : (M.domain.filter fun ω ↦ Relation.TransGen M.GradStep ω σ') ⊂
          (M.domain.filter fun ω ↦ Relation.TransGen M.GradStep ω σ) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun ω hω ↦ by
          simp only [Finset.mem_filter] at hω ⊢
          exact ⟨hω.1, hω.2.tail hstep⟩, fun heq ↦ by
          have hmem : σ' ∈ M.domain.filter fun ω ↦ Relation.TransGen M.GradStep ω σ :=
            Finset.mem_filter.mpr ⟨hσ'dom, Relation.TransGen.single hstep⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact hM.not_transGen_self σ' hmem.2⟩
      simp only [rank, hσ'dom, hσdom, ↓reduceIte]
      exact Nat.add_lt_add_right (Finset.card_lt_card hsub) 1
    · have hempty : (M.domain.filter fun ω ↦ Relation.TransGen M.GradStep ω σ') = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ htr
        cases htr with
        | single h1 => exact hσ'dom h1.mem_domain
        | tail _ h2 => exact hσ'dom h2.mem_domain
      simp only [rank, hempty, Finset.card_empty, hσ'dom, hσdom, ↓reduceIte, zero_add]
      omega
  · rintro ⟨rank, hrank⟩ t ht γ hγ
    exact not_cycle_of_strict_decreases (f := fun i ↦ rank (γ i)) ht (fun i ↦ hrank (hγ i))

end PartialMatching

/-! ### 2. Element matchings, Jonsson's lemma, and iterated element matchings -/

section ElementMatching

variable {ι : Type*} [DecidableEq ι]

/-- The **element matching** on `F` with respect to `x : ι`: pairs `σ` with `insert x σ`
whenever `x ∉ σ`, `σ ∈ F`, and `insert x σ ∈ F`. -/
def elementMatching (F : Finset (Finset ι)) (x : ι) : PartialMatching F where
  pair σ := if x ∉ σ ∧ σ ∈ F ∧ insert x σ ∈ F then some (insert x σ) else none
  lower_mem h := by split_ifs at h with c; exact c.2.1
  upper_mem h := by split_ifs at h with c; obtain rfl := Option.some.inj h; exact c.2.2
  covBy h := by
    split_ifs at h with c; obtain rfl := Option.some.inj h
    exact PartialMatching.covBy_iff_exists_insert.mpr ⟨x, c.1, rfl⟩
  pair_inj h₁ h₂ := by
    split_ifs at h₁ with c₁; split_ifs at h₂ with c₂; obtain rfl := Option.some.inj h₁
    have he := congrArg (fun s : Finset ι ↦ s.erase x) (Option.some.inj h₂)
    simpa only [Finset.erase_insert c₁.1, Finset.erase_insert c₂.1] using he.symm
  upper_not_lower {σ τ} h := by
    split_ifs at h with c; obtain rfl := Option.some.inj h; simp [Finset.mem_insert_self x σ]

@[simp]
theorem elementMatching_pair_eq_some_iff {F : Finset (Finset ι)} {x : ι} {σ τ : Finset ι} :
    (elementMatching F x).pair σ = some τ ↔ x ∉ σ ∧ σ ∈ F ∧ insert x σ = τ ∧ τ ∈ F := by
  simp only [elementMatching]
  split_ifs with cond
  · obtain ⟨hx, hσ, hτ⟩ := cond
    simp only [Option.some.injEq]
    exact ⟨fun h ↦ ⟨hx, hσ, h, h ▸ hτ⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  · simp only [false_iff, not_and]
    rintro hx hσ rfl hτ
    exact cond ⟨hx, hσ, hτ⟩

/-- A face `ω ∈ F` remains critical under `elementMatching F x` if and only if either
`ω.erase x ∉ F` or `insert x ω ∉ F` (Jonsson 2008, Lemma 4.1). -/
theorem mem_criticalFaces_elementMatching_iff {F : Finset (Finset ι)} {x : ι}
    {ω : Finset ι} (hω : ω ∈ F) :
    ω ∈ PartialMatching.criticalFaces F (elementMatching F x) ↔
      ω.erase x ∉ F ∨ insert x ω ∉ F := by
  rw [PartialMatching.mem_criticalFaces_iff, PartialMatching.IsMatched,
    PartialMatching.IsLowerMatched, PartialMatching.IsUpperMatched]
  simp only [hω, true_and]
  by_cases hxω : x ∈ ω
  · have hins : insert x ω ∈ F := by rwa [Finset.insert_eq_of_mem hxω]
    simp only [hins, not_true_eq_false, or_false]
    refine ⟨fun h her ↦ h (Or.inr ⟨ω.erase x, elementMatching_pair_eq_some_iff.mpr
      ⟨Finset.notMem_erase x ω, her, Finset.insert_erase hxω, hω⟩⟩), fun her ↦ ?_⟩
    rintro (⟨_, h⟩ | ⟨σ, h⟩)
    · exact (elementMatching_pair_eq_some_iff.mp h).1 hxω
    · obtain ⟨hxσ, hσ, rfl, _⟩ := elementMatching_pair_eq_some_iff.mp h
      rw [Finset.erase_insert hxσ] at her
      exact her hσ
  · have her : ω.erase x ∈ F := by rwa [Finset.erase_eq_of_notMem hxω]
    simp only [her, not_true_eq_false, false_or]
    refine ⟨fun h hins ↦ h (Or.inl ⟨insert x ω, elementMatching_pair_eq_some_iff.mpr
      ⟨hxω, hω, rfl, hins⟩⟩), fun hins ↦ ?_⟩
    rintro (⟨τ, h⟩ | ⟨σ, h⟩)
    · obtain ⟨_, _, rfl, hτ⟩ := elementMatching_pair_eq_some_iff.mp h; exact hins hτ
    · obtain ⟨_, _, rfl, _⟩ := elementMatching_pair_eq_some_iff.mp h
      exact hxω (Finset.mem_insert_self x σ)

/-- Every element matching is acyclic. -/
theorem elementMatching_isAcyclic (F : Finset (Finset ι)) (x : ι) :
    (elementMatching F x).IsAcyclic := by
  intro t ht γ hγ
  refine PartialMatching.not_cycle_of_strict_decreases (f := fun i ↦ (γ i).card) ht fun i ↦ ?_
  obtain ⟨τ, hτ, hsub, hne⟩ := hγ i
  obtain ⟨_, _, rfl, _⟩ := elementMatching_pair_eq_some_iff.mp hτ
  obtain ⟨hx_next, _, _, _⟩ := elementMatching_pair_eq_some_iff.mp
    (hγ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩).choose_spec.1
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, hne⟩)
  exact (Finset.mem_insert.mp (hsub.subset hy)).resolve_left fun hyx ↦ hx_next (hyx ▸ hy)

private lemma iterate_modStep_val {t : ℕ} (ht : 0 < t) (r : ℕ) (i : Fin t) :
    (((fun j : Fin t ↦ (⟨(j.val + 1) % t, Nat.mod_lt _ ht⟩ : Fin t))^[r] i)).val =
      (i.val + r) % t := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma exists_iterate_step_eq_zero {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    ∃ r : ℕ, ((fun j : Fin t ↦ (⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t))^[r] i) =
      ⟨0, by omega⟩ := by
  refine ⟨t - i.val, Fin.ext ?_⟩
  rw [iterate_modStep_val (by omega)]
  have : i.val + (t - i.val) = t := by omega
  simp [this]

namespace PartialMatching

variable {F : Finset (Finset ι)}

/-- Combine a partial matching `M₁` on `F` with a partial matching `M₂` on `criticalFaces F M₁`. -/
def union (M₁ : PartialMatching F) (M₂ : PartialMatching (criticalFaces F M₁)) :
    PartialMatching F where
  pair σ := match M₁.pair σ with
    | some τ => some τ
    | none => M₂.pair σ
  lower_mem {σ τ} h := by
    cases h₁ : M₁.pair σ with
    | none => simp only [h₁] at h; exact criticalFaces_subset M₁ (M₂.lower_mem h)
    | some τ' => exact M₁.lower_mem h₁
  upper_mem {σ τ} h := by
    cases h₁ : M₁.pair σ with
    | none => simp only [h₁] at h; exact criticalFaces_subset M₁ (M₂.upper_mem h)
    | some τ' => simp only [h₁, Option.some.injEq] at h; exact h ▸ M₁.upper_mem h₁
  covBy {σ τ} h := by
    cases h₁ : M₁.pair σ with
    | none => simp only [h₁] at h; exact M₂.covBy h
    | some τ' => simp only [h₁, Option.some.injEq] at h; exact h ▸ M₁.covBy h₁
  pair_inj {σ₁ σ₂ τ} h₁ h₂ := by
    cases hp₁ : M₁.pair σ₁ with
    | none =>
      cases hp₂ : M₁.pair σ₂ with
      | none =>
        simp only [hp₁] at h₁
        simp only [hp₂] at h₂
        exact M₂.pair_inj h₁ h₂
      | some τ₂ =>
        simp only [hp₁] at h₁
        simp only [hp₂, Option.some.injEq] at h₂
        subst h₂
        exact ((mem_criticalFaces_iff.mp (M₂.upper_mem h₁)).2 (Or.inr ⟨_, hp₂⟩)).elim
    | some τ₁ =>
      cases hp₂ : M₁.pair σ₂ with
      | none =>
        simp only [hp₁, Option.some.injEq] at h₁
        simp only [hp₂] at h₂
        subst h₁
        exact ((mem_criticalFaces_iff.mp (M₂.upper_mem h₂)).2 (Or.inr ⟨_, hp₁⟩)).elim
      | some τ₂ =>
        simp only [hp₁, Option.some.injEq] at h₁
        simp only [hp₂, Option.some.injEq] at h₂
        subst h₁
        exact M₁.pair_inj hp₁ (hp₂.trans (congrArg some h₂))
  upper_not_lower {σ τ} h := by
    cases hp₁ : M₁.pair σ with
    | some τ₁ =>
      simp only [hp₁, Option.some.injEq] at h
      subst h
      have hnone₂ : M₂.pair τ₁ = none := by
        cases hp₂ : M₂.pair τ₁ with
        | none => rfl
        | some ω =>
          exact ((mem_criticalFaces_iff.mp (M₂.lower_mem hp₂)).2 (Or.inr ⟨σ, hp₁⟩)).elim
      simp [M₁.upper_not_lower hp₁, hnone₂]
    | none =>
      simp only [hp₁] at h
      have hnone₁ : M₁.pair τ = none := by
        cases hτ₁ : M₁.pair τ with
        | none => rfl
        | some ω =>
          exact ((mem_criticalFaces_iff.mp (M₂.upper_mem h)).2 (Or.inl ⟨ω, hτ₁⟩)).elim
      simp [hnone₁, M₂.upper_not_lower h]

omit [DecidableEq ι] in
@[simp]
theorem criticalFaces_union (M₁ : PartialMatching F)
    (M₂ : PartialMatching (criticalFaces F M₁)) :
    criticalFaces F (M₁.union M₂) = criticalFaces (criticalFaces F M₁) M₂ := by
  ext ω
  simp only [mem_criticalFaces_iff, IsMatched, IsLowerMatched, IsUpperMatched, union]
  refine ⟨fun ⟨hω, hnot⟩ ↦ ⟨⟨hω, fun h₁ ↦ hnot ?_⟩, fun h₂ ↦ hnot ?_⟩,
    fun ⟨⟨hω, hnot₁⟩, hnot₂⟩ ↦ ⟨hω, fun h ↦ ?_⟩⟩
  · rcases h₁ with ⟨τ, hτ⟩ | ⟨σ, hσ⟩
    exacts [Or.inl ⟨τ, by simp [hτ]⟩, Or.inr ⟨σ, by simp [hσ]⟩]
  · rcases h₂ with ⟨τ, hτ⟩ | ⟨σ, hσ⟩
    · cases h₁ : M₁.pair ω with
      | some τ₁ => exact Or.inl ⟨τ₁, by simp⟩
      | none => exact Or.inl ⟨τ, by simp [hτ]⟩
    · cases h₁ : M₁.pair σ with
      | some τ₁ =>
        exact ((mem_criticalFaces_iff.mp (M₂.lower_mem hσ)).2 (Or.inl ⟨τ₁, h₁⟩)).elim
      | none => exact Or.inr ⟨σ, by simp [h₁, hσ]⟩
  · rcases h with ⟨τ, hτ⟩ | ⟨σ, hσ⟩
    · cases h₁ : M₁.pair ω with
      | some τ₁ => exact hnot₁ (Or.inl ⟨τ₁, h₁⟩)
      | none => simp only [h₁] at hτ; exact hnot₂ (Or.inl ⟨τ, hτ⟩)
    · cases h₁ : M₁.pair σ with
      | some τ₁ =>
        simp only [h₁, Option.some.injEq] at hσ
        subst hσ
        exact hnot₁ (Or.inr ⟨σ, h₁⟩)
      | none =>
        simp only [h₁] at hσ
        exact hnot₂ (Or.inr ⟨σ, hσ⟩)

/-- **Jonsson's Lemma** (Jonsson 2008, Lemma 4.1): combining an element matching `M₁` on `F` with
any acyclic partial matching `M₂` on `criticalFaces F M₁` yields an acyclic partial matching on
`F`. -/
theorem union_of_isAcyclic {F : Finset (Finset ι)} (x : ι)
    {M₂ : PartialMatching (criticalFaces F (elementMatching F x))} (hM₂ : M₂.IsAcyclic) :
    ((elementMatching F x).union M₂).IsAcyclic := by
  let M₁ := elementMatching F x
  let M := M₁.union M₂
  intro t ht γ hγ
  let step : Fin t → Fin t := fun j ↦ ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hstep_lt : ∀ {k} (hk : k + 1 < t), step ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
    fun hk ↦ Fin.ext (Nat.mod_eq_of_lt hk)
  have hstep_iter : ∀ (P : Fin t → Prop), (∀ j, P j → P (step j)) →
      ∀ r j, P j → P (step^[r] j) := fun P hP r j hj ↦ by
    induction r with
    | zero => exact hj
    | succ r ih => rw [Function.iterate_succ_apply']; exact hP _ ih
  have hcard : ∀ i : Fin t, (γ i).card = (γ ⟨0, by omega⟩).card := by
    have hle : ∀ k (hk : k < t), (γ ⟨k, hk⟩).card ≤ (γ ⟨0, by omega⟩).card := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        have hs := (hγ ⟨k, by omega⟩).card_le
        simp only [Nat.mod_eq_of_lt hk] at hs
        exact hs.trans (ih (by omega))
    intro i
    refine le_antisymm (hle i.val i.isLt) ?_
    obtain ⟨r, hr⟩ := exists_iterate_step_eq_zero ht i
    have hmono := hstep_iter (fun j ↦ (γ j).card ≤ (γ i).card)
      (fun j hj ↦ (hγ j).card_le.trans hj) r i le_rfl
    rwa [hr] at hmono
  have hM₂_iff : ∀ {σ τ}, M₂.pair σ = some τ → (x ∈ σ ↔ x ∈ τ) := by
    intro σ τ hτ
    refine ⟨fun hx ↦ (M₂.covBy hτ).1.subset hx, fun hxτ ↦ ?_⟩
    by_contra hxσ
    obtain ⟨y, hyσ, rfl⟩ := covBy_iff_exists_insert.mp (M₂.covBy hτ)
    obtain rfl : y = x := ((Finset.mem_insert.mp hxτ).resolve_right hxσ).symm
    exact (mem_criticalFaces_iff.mp (M₂.lower_mem hτ)).2 (Or.inl ⟨insert y σ,
      elementMatching_pair_eq_some_iff.mpr ⟨hxσ, criticalFaces_subset M₁ (M₂.lower_mem hτ), rfl,
        criticalFaces_subset M₁ (M₂.upper_mem hτ)⟩⟩)
  have hstep_mem : ∀ i : Fin t,
      (x ∈ γ i → x ∈ γ (step i)) ∧ (x ∉ γ i → M₁.pair (γ i) = none → x ∉ γ (step i)) := by
    intro i
    obtain ⟨τ, hτ, hsub, _⟩ := hγ i
    have hcij : (γ (step i)).card = (γ i).card := (hcard (step i)).trans (hcard i).symm
    cases hp₁ : M₁.pair (γ i) with
    | some τ₁ =>
      dsimp only [M, union] at hτ
      rw [hp₁] at hτ
      obtain rfl := Option.some.inj hτ
      exact ⟨fun hx ↦ absurd hx (elementMatching_pair_eq_some_iff.mp hp₁).1, fun _ h ↦ by simp at h⟩
    | none =>
      dsimp only [M, union] at hτ
      rw [hp₁] at hτ
      have hxiff := hM₂_iff hτ
      refine ⟨fun hxγi ↦ ?_, fun hxσ _ hxγj ↦ hxσ (hxiff.mpr (hsub.subset hxγj))⟩
      have hxτ : x ∈ τ := hxiff.mp hxγi
      by_contra hxγj
      have hsub_erase : γ (step i) ⊆ τ.erase x := fun y hy ↦
        Finset.mem_erase.mpr ⟨fun hyx ↦ hxγj (hyx ▸ hy), hsub.subset hy⟩
      have hcard_erase : (τ.erase x).card = (γ (step i)).card := by
        rw [Finset.card_erase_of_mem hxτ, card_eq_of_covBy (M₂.covBy hτ), hcij]
        omega
      have hstep_mem_F : γ (step i) ∈ F :=
        let ⟨_, h⟩ := mem_domain_iff.mp (hγ (step i)).mem_domain; M.lower_mem h
      exact (mem_criticalFaces_iff.mp (M₂.upper_mem hτ)).2 (Or.inr ⟨τ.erase x,
        elementMatching_pair_eq_some_iff.mpr ⟨Finset.notMem_erase x τ,
          (Finset.eq_of_subset_of_card_le hsub_erase hcard_erase.le) ▸ hstep_mem_F,
          Finset.insert_erase hxτ, criticalFaces_subset M₁ (M₂.upper_mem hτ)⟩⟩)
  have hno_M₁ : ∀ i : Fin t, M₁.pair (γ i) = none := by
    by_cases hx0 : x ∈ γ ⟨0, by omega⟩
    · have hxall : ∀ k (hk : k < t), x ∈ γ ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact hx0
        | succ k ih =>
          intro hk
          have h1 := (hstep_mem ⟨k, by omega⟩).1 (ih (by omega))
          rwa [hstep_lt hk] at h1
      intro i
      cases hp₁ : M₁.pair (γ i) with
      | none => rfl
      | some τ₁ => exact absurd (hxall i.val i.isLt) (elementMatching_pair_eq_some_iff.mp hp₁).1
    · have hnot_mem_and_none : ∀ i : Fin t, x ∉ γ i → M₁.pair (γ i) = none := by
        intro i hxi
        cases hp₁ : M₁.pair (γ i) with
        | none => rfl
        | some τ₁ =>
          exfalso
          obtain ⟨τ, hτ, hsub, hne⟩ := hγ i
          dsimp only [M, union] at hτ
          rw [hp₁] at hτ
          obtain rfl := Option.some.inj hτ
          obtain ⟨_, _, rfl, _⟩ := elementMatching_pair_eq_some_iff.mp hp₁
          have hcij : (γ (step i)).card = (γ i).card := (hcard (step i)).trans (hcard i).symm
          have hxstep : x ∈ γ (step i) := by
            by_contra hxstep
            have hsub' : γ (step i) ⊆ γ i := fun y hy ↦
              (Finset.mem_insert.mp (hsub.subset hy)).resolve_left (fun hyx ↦ hxstep (hyx ▸ hy))
            exact hne (Finset.eq_of_subset_of_card_le hsub' hcij.symm.le)
          obtain ⟨r, hr⟩ := exists_iterate_step_eq_zero ht (step i)
          have hxback := hstep_iter (fun j ↦ x ∈ γ j) (fun j hj ↦ (hstep_mem j).1 hj)
            r (step i) hxstep
          rw [hr] at hxback
          exact hx0 hxback
      have hnotall : ∀ k (hk : k < t), x ∉ γ ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact hx0
        | succ k ih =>
          intro hk
          have hxk := ih (by omega)
          have h1 := (hstep_mem ⟨k, by omega⟩).2 hxk (hnot_mem_and_none ⟨k, by omega⟩ hxk)
          rwa [hstep_lt hk] at h1
      exact fun i ↦ hnot_mem_and_none i (hnotall i.val i.isLt)
  refine hM₂ t ht γ fun i ↦ ?_
  obtain ⟨τ, hτ, hsub, hne⟩ := hγ i
  dsimp only [M, union] at hτ
  rw [hno_M₁ i] at hτ
  exact ⟨τ, hτ, hsub, hne⟩

end PartialMatching

/-- The remaining critical faces after applying element matchings along a list `xs : List ι`
successively starting from `F`. -/
def elementMatchingRem (F : Finset (Finset ι)) : List ι → Finset (Finset ι)
  | [] => F
  | x :: xs => elementMatchingRem (PartialMatching.criticalFaces F (elementMatching F x)) xs

/-- The partial matching obtained by successively applying element matchings along `xs : List ι`
starting from `F`. -/
def elementMatchingSeq (F : Finset (Finset ι)) : List ι → PartialMatching F
  | [] => PartialMatching.empty F
  | x :: xs =>
    (elementMatching F x).union
      (elementMatchingSeq (PartialMatching.criticalFaces F (elementMatching F x)) xs)

@[simp] theorem elementMatchingRem_nil (F : Finset (Finset ι)) : elementMatchingRem F [] = F := rfl

@[simp]
theorem elementMatchingRem_cons (F : Finset (Finset ι)) (x : ι) (xs : List ι) :
    elementMatchingRem F (x :: xs) =
      elementMatchingRem (PartialMatching.criticalFaces F (elementMatching F x)) xs := rfl

theorem elementMatchingRem_append (F : Finset (Finset ι)) (xs ys : List ι) :
    elementMatchingRem F (xs ++ ys) = elementMatchingRem (elementMatchingRem F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => exact ih _

@[simp]
theorem criticalFaces_elementMatchingSeq (F : Finset (Finset ι)) (xs : List ι) :
    PartialMatching.criticalFaces F (elementMatchingSeq F xs) = elementMatchingRem F xs := by
  induction xs generalizing F with
  | nil => exact PartialMatching.criticalFaces_empty F
  | cons x xs ih =>
    simp only [elementMatchingSeq, PartialMatching.criticalFaces_union, elementMatchingRem_cons]
    exact ih _

/-- Any iterated sequence of element matchings produces an acyclic partial matching. -/
theorem elementMatchingSeq_isAcyclic (F : Finset (Finset ι)) (xs : List ι) :
    (elementMatchingSeq F xs).IsAcyclic := by
  induction xs generalizing F with
  | nil => exact PartialMatching.empty_isAcyclic F
  | cons x xs ih => exact PartialMatching.union_of_isAcyclic x (ih _)

/-- Appending more elements shrinks (or preserves) the remaining critical-face family. -/
theorem elementMatchingRem_anti (F : Finset (Finset ι)) (xs ys : List ι) :
    elementMatchingRem F (xs ++ ys) ⊆ elementMatchingRem F xs := by
  rw [elementMatchingRem_append]
  generalize elementMatchingRem F xs = C
  induction ys generalizing C with
  | nil => exact Finset.Subset.rfl
  | cons y ys ih => exact (ih _).trans (PartialMatching.criticalFaces_subset _)

/-- Prefix-indexed monotonicity: for `i ≤ j`, `C_j ⊆ C_i`. -/
theorem elementMatchingRem_take_anti (F : Finset (Finset ι)) (xs : List ι)
    {i j : ℕ} (hij : i ≤ j) :
    elementMatchingRem F (xs.take j) ⊆ elementMatchingRem F (xs.take i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add]
  exact elementMatchingRem_anti F (xs.take i) ((xs.drop i).take k)

/-- One-step membership characterization along an iterated element-matching sequence
(Jonsson 2008, Lemma 4.1(i)): for `σ ∈ C_i`,
`σ ∈ C_{i+1} ↔ σ.erase x_i ∉ C_i ∨ insert x_i σ ∉ C_i`. -/
theorem mem_elementMatchingRem_succ_iff (F : Finset (Finset ι)) (xs : List ι)
    {i : ℕ} (hi : i < xs.length) {σ : Finset ι} (hσ : σ ∈ elementMatchingRem F (xs.take i)) :
    σ ∈ elementMatchingRem F (xs.take (i + 1)) ↔
      σ.erase xs[i] ∉ elementMatchingRem F (xs.take i) ∨
        insert xs[i] σ ∉ elementMatchingRem F (xs.take i) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    elementMatchingRem_append, elementMatchingRem_cons, elementMatchingRem_nil]
  exact mem_criticalFaces_elementMatching_iff hσ

/-- Multi-step survival criterion (Jonsson 2008, Lemma 4.1(ii)): if `σ ∈ C_i` and for every `r`
in `i .. j` either `σ.erase x_r ∉ C_i` or `insert x_r σ ∉ C_i`, then `σ ∈ C_{j+1}`. -/
theorem mem_elementMatchingRem_of_forall (F : Finset (Finset ι)) (xs : List ι)
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) {σ : Finset ι}
    (hσ : σ ∈ elementMatchingRem F (xs.take i)) (hall : ∀ (r : ℕ) (_hir : i ≤ r) (_hrj : r ≤ j),
      σ.erase (xs[r]'(by omega)) ∉ elementMatchingRem F (xs.take i) ∨
        insert (xs[r]'(by omega)) σ ∉ elementMatchingRem F (xs.take i)) :
    σ ∈ elementMatchingRem F (xs.take (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    rw [Nat.add_zero] at hj ⊢
    exact (mem_elementMatchingRem_succ_iff F xs hj hσ).mpr (hall i le_rfl le_rfl)
  | succ d ih =>
    have hprev := ih (by omega) (by omega) fun r hir _ ↦ hall r hir (by omega)
    have hsub := elementMatchingRem_take_anti F xs (i := i) (j := i + d + 1) (by omega)
    exact (mem_elementMatchingRem_succ_iff F xs (by omega) hprev).mpr
      ((hall (i + d + 1) (by omega) le_rfl).imp (fun h h' ↦ h (hsub h')) (fun h h' ↦ h (hsub h')))

end ElementMatching

end PartialMatchingSection

end PreAbstractSimplicialComplex
