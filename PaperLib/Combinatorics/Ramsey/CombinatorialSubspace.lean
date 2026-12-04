module

public import Mathlib.Combinatorics.HalesJewett

/-!
# Combinatorial Lines and Subspaces

This module develops set-theoretic combinatorial lines and `ℓ`-dimensional combinatorial
subspaces in ambient function spaces `M → Λ` without `DecidableEq` or `Fintype` hypotheses:

1. **Combinatorial lines**: `Combinatorics.combLineSet`, `Combinatorics.IsCombinatorialLine`,
   equivalence with `Combinatorics.Line`
   (`Combinatorics.isCombinatorialLine_iff_exists_range_line`),
   and nonemptiness over nonempty alphabets.
2. **Combinatorial subspaces**: `Combinatorics.subspaceSet`, `Combinatorics.IsCombSubspace`,
   `Combinatorics.combSubspace`, `Combinatorics.subspaceIn`, equivalence with
   `Combinatorics.Subspace` (`Combinatorics.isCombSubspace_iff_exists_range_subspace`), subspace
   composition (`Combinatorics.Subspace.comp`), hereditary nonemptiness
   (`Combinatorics.subspaceIn_nonempty_of_le`), and identification of combinatorial lines with
   `1`-dimensional subspaces (`Combinatorics.isCombinatorialLine_iff_isCombSubspace_one`).

## Main declarations

- `Combinatorics.combLineSet`, `Combinatorics.IsCombinatorialLine`,
  `Combinatorics.isCombinatorialLine_iff_exists_range_line`,
  `Combinatorics.IsCombinatorialLine.nonempty_of_nonempty`
- `Combinatorics.subspaceSet`, `Combinatorics.IsCombSubspace`, `Combinatorics.combSubspace`,
  `Combinatorics.subspaceIn`, `Combinatorics.isCombSubspace_iff_exists_range_subspace`
- `Combinatorics.Subspace.comp`, `Combinatorics.Subspace.comp_apply`,
  `Combinatorics.Subspace.range_comp_subset`, `Combinatorics.subspaceIn_nonempty_of_le`,
  `Combinatorics.isCombinatorialLine_iff_isCombSubspace_one`
-/

public section

namespace Combinatorics

section LinesAndSubspaces

variable {M Λ : Type*}

/-- The subset of `M → Λ` determined by a wildcard set `u : Set M` and fixed letters
`η : {i : M // i ∉ u} → Λ` on the complement of `u`. -/
def combLineSet (u : Set M) (η : {i : M // i ∉ u} → Λ) : Set (M → Λ) :=
  {ρ | (∀ (i : M) (hi : i ∉ u), ρ i = η ⟨i, hi⟩) ∧ ∀ i ∈ u, ∀ j ∈ u, ρ i = ρ j}

/-- Definitional equality for `Combinatorics.combLineSet`. -/
theorem combLineSet_def (u : Set M) (η : {i : M // i ∉ u} → Λ) :
    combLineSet u η =
      {ρ | (∀ (i : M) (hi : i ∉ u), ρ i = η ⟨i, hi⟩) ∧ ∀ i ∈ u, ∀ j ∈ u, ρ i = ρ j} := by
  rfl

/-- Membership characterization for `Combinatorics.combLineSet`. -/
@[simp, grind =] theorem mem_combLineSet_iff {u : Set M} {η : {i : M // i ∉ u} → Λ}
    {ρ : M → Λ} :
    ρ ∈ combLineSet u η ↔
      (∀ (i : M) (hi : i ∉ u), ρ i = η ⟨i, hi⟩) ∧ ∀ i ∈ u, ∀ j ∈ u, ρ i = ρ j := by
  rfl

/-- A subset `L : Set (M → Λ)` is a *combinatorial line* if it equals `combLineSet u η` for
some nonempty coordinate set `u : Set M` and fixed-coordinate assignment `η`. -/
def IsCombinatorialLine (L : Set (M → Λ)) : Prop :=
  ∃ (u : Set M) (_ : u.Nonempty) (η : {i : M // i ∉ u} → Λ), combLineSet u η = L

/-- Definitional equality for `Combinatorics.IsCombinatorialLine`. -/
theorem isCombinatorialLine_def (L : Set (M → Λ)) :
    IsCombinatorialLine L =
      ∃ (u : Set M) (_ : u.Nonempty) (η : {i : M // i ∉ u} → Λ), combLineSet u η = L := by
  rfl

/-- Characterization of `Combinatorics.IsCombinatorialLine`. -/
theorem isCombinatorialLine_iff {L : Set (M → Λ)} :
    IsCombinatorialLine L ↔
      ∃ (u : Set M) (_ : u.Nonempty) (η : {i : M // i ∉ u} → Λ), combLineSet u η = L := by
  rfl

/-- Equivalence between `Combinatorics.IsCombinatorialLine` and existence of a `Line Λ M` whose
range is `L`. -/
theorem isCombinatorialLine_iff_exists_range_line {L : Set (M → Λ)} :
    IsCombinatorialLine L ↔ ∃ l : Line Λ M, Set.range l = L := by
  classical
  constructor
  · rintro ⟨u, ⟨i₀, hi₀⟩, η, rfl⟩
    refine ⟨⟨fun i ↦ if hi : i ∈ u then none else some (η ⟨i, hi⟩),
      ⟨i₀, by simp [hi₀]⟩⟩, Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      refine mem_combLineSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · simp [hi]
      · simp [hi, hj]
    · intro hmem
      obtain ⟨hfix, hconst⟩ := mem_combLineSet_iff.mp hmem
      refine ⟨ρ i₀, funext fun i ↦ ?_⟩
      by_cases hi : i ∈ u
      · simp [hi, hconst i hi i₀ hi₀]
      · simp [hi, hfix i hi]
  · rintro ⟨l, rfl⟩
    let u : Set M := {i | l.idxFun i = none}
    have hu : u.Nonempty := l.proper
    let η : {i : M // i ∉ u} → Λ := fun ⟨i, hi⟩ ↦
      (l.idxFun i).get (Option.isSome_iff_ne_none.mpr fun h ↦ hi (by simpa [u] using h))
    have hsome : ∀ (i : M) (hi : i ∉ u), l.idxFun i = some (η ⟨i, hi⟩) := fun i hi ↦
      (Option.some_get _).symm
    refine ⟨u, hu, η, Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · intro hmem
      obtain ⟨hfix, hconst⟩ := mem_combLineSet_iff.mp hmem
      obtain ⟨i₀, hi₀⟩ := hu
      refine ⟨ρ i₀, funext fun i ↦ ?_⟩
      by_cases hi : i ∈ u
      · have hli : l.idxFun i = none := by simpa [u] using hi
        simp [hli, hconst i hi i₀ hi₀]
      · simp [hsome i hi, hfix i hi]
    · rintro ⟨x, rfl⟩
      refine mem_combLineSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · simp [hsome i hi]
      · have hi' : l.idxFun i = none := by simpa [u] using hi
        have hj' : l.idxFun j = none := by simpa [u] using hj
        simp [hi', hj']

/-- Every combinatorial line over a nonempty alphabet is nonempty. -/
theorem IsCombinatorialLine.nonempty_of_nonempty [Nonempty Λ] {L : Set (M → Λ)}
    (hL : IsCombinatorialLine L) : L.Nonempty := by
  obtain ⟨l, rfl⟩ := isCombinatorialLine_iff_exists_range_line.mp hL
  exact ⟨l (Classical.arbitrary Λ), ⟨_, rfl⟩⟩

/-- The `ℓ`-dimensional subspace of `M → Λ` determined by pairwise disjoint nonempty wildcard
blocks `u : Fin ℓ → Set M` and fixed letters `η` on `M \ ⋃ m, u m`. -/
def subspaceSet (ℓ : ℕ) (u : Fin ℓ → Set M)
    (η : {i : M // i ∉ ⋃ m, u m} → Λ) : Set (M → Λ) :=
  {ρ | (∀ (i : M) (hi : i ∉ ⋃ m, u m), ρ i = η ⟨i, hi⟩) ∧
    ∀ m : Fin ℓ, ∀ i ∈ u m, ∀ j ∈ u m, ρ i = ρ j}

/-- Definitional equality for `Combinatorics.subspaceSet`. -/
theorem subspaceSet_def (ℓ : ℕ) (u : Fin ℓ → Set M)
    (η : {i : M // i ∉ ⋃ m, u m} → Λ) :
    subspaceSet ℓ u η =
      {ρ | (∀ (i : M) (hi : i ∉ ⋃ m, u m), ρ i = η ⟨i, hi⟩) ∧
        ∀ m : Fin ℓ, ∀ i ∈ u m, ∀ j ∈ u m, ρ i = ρ j} := by
  rfl

/-- Membership characterization for `Combinatorics.subspaceSet`. -/
@[simp, grind =] theorem mem_subspaceSet_iff {ℓ : ℕ} {u : Fin ℓ → Set M}
    {η : {i : M // i ∉ ⋃ m, u m} → Λ} {ρ : M → Λ} :
    ρ ∈ subspaceSet ℓ u η ↔
      (∀ (i : M) (hi : i ∉ ⋃ m, u m), ρ i = η ⟨i, hi⟩) ∧
        ∀ m : Fin ℓ, ∀ i ∈ u m, ∀ j ∈ u m, ρ i = ρ j := by
  rfl

/-- A subset `Γ : Set (M → Λ)` is an *`ℓ`-subspace* if it equals `subspaceSet ℓ u η` for
some sequence of pairwise disjoint nonempty subsets `u : Fin ℓ → Set M` and fixed assignment `η`. -/
def IsCombSubspace (ℓ : ℕ) (Γ : Set (M → Λ)) : Prop :=
  ∃ (u : Fin ℓ → Set M) (_ : ∀ m, (u m).Nonempty)
    (_ : Pairwise fun m₁ m₂ ↦ Disjoint (u m₁) (u m₂))
    (η : {i : M // i ∉ ⋃ m, u m} → Λ),
    subspaceSet ℓ u η = Γ

/-- Definitional equality for `Combinatorics.IsCombSubspace`. -/
theorem isCombSubspace_def (ℓ : ℕ) (Γ : Set (M → Λ)) :
    IsCombSubspace ℓ Γ =
      ∃ (u : Fin ℓ → Set M) (_ : ∀ m, (u m).Nonempty)
        (_ : Pairwise fun m₁ m₂ ↦ Disjoint (u m₁) (u m₂))
        (η : {i : M // i ∉ ⋃ m, u m} → Λ),
        subspaceSet ℓ u η = Γ := by
  rfl

/-- Characterization of `Combinatorics.IsCombSubspace`. -/
theorem isCombSubspace_iff {ℓ : ℕ} {Γ : Set (M → Λ)} :
    IsCombSubspace ℓ Γ ↔
      ∃ (u : Fin ℓ → Set M) (_ : ∀ m, (u m).Nonempty)
        (_ : Pairwise fun m₁ m₂ ↦ Disjoint (u m₁) (u m₂))
        (η : {i : M // i ∉ ⋃ m, u m} → Λ),
        subspaceSet ℓ u η = Γ := by
  rfl

/-- The set of all `ℓ`-subspaces of `M → Λ` (`subspace(V, ℓ)`). -/
def combSubspace (M Λ : Type*) (ℓ : ℕ) : Set (Set (M → Λ)) :=
  {Γ | IsCombSubspace ℓ Γ}

/-- Definitional equality for `Combinatorics.combSubspace`. -/
theorem combSubspace_def (M Λ : Type*) (ℓ : ℕ) :
    combSubspace M Λ ℓ = {Γ | IsCombSubspace ℓ Γ} := by
  rfl

/-- Membership characterization for `Combinatorics.combSubspace`. -/
@[simp, grind =] theorem mem_combSubspace_iff {M Λ : Type*} {ℓ : ℕ} {Γ : Set (M → Λ)} :
    Γ ∈ combSubspace M Λ ℓ ↔ IsCombSubspace ℓ Γ := by
  rfl

/-- The set of all `k`-subspaces contained in a given set `Γ ⊆ M → Λ` (`subspace(Γ, k)`). -/
def subspaceIn (Γ : Set (M → Λ)) (k : ℕ) : Set (Set (M → Λ)) :=
  {Γ' ∈ combSubspace M Λ k | Γ' ⊆ Γ}

/-- Definitional equality for `Combinatorics.subspaceIn`. -/
theorem subspaceIn_def (Γ : Set (M → Λ)) (k : ℕ) :
    subspaceIn Γ k = {Γ' ∈ combSubspace M Λ k | Γ' ⊆ Γ} := by
  rfl

/-- Membership characterization for `Combinatorics.subspaceIn`. -/
@[simp, grind =] theorem mem_subspaceIn_iff {Γ Γ' : Set (M → Λ)} {k : ℕ} :
    Γ' ∈ subspaceIn Γ k ↔ IsCombSubspace k Γ' ∧ Γ' ⊆ Γ := by
  rfl

/-- Equivalence between `Combinatorics.IsCombSubspace ℓ Γ` and existence of a
`Subspace (Fin ℓ) Λ M` whose range is `Γ`. -/
theorem isCombSubspace_iff_exists_range_subspace {ℓ : ℕ} {Γ : Set (M → Λ)} :
    IsCombSubspace ℓ Γ ↔ ∃ s : Subspace (Fin ℓ) Λ M, Set.range s = Γ := by
  classical
  constructor
  · rintro ⟨u, hne, hdisj, η, rfl⟩
    let idx : M → Λ ⊕ Fin ℓ := fun i ↦
      if h : ∃ m, i ∈ u m then Sum.inr h.choose else Sum.inl (η ⟨i, by simpa using h⟩)
    have hidx_inr : ∀ {i : M} {m : Fin ℓ}, i ∈ u m → idx i = Sum.inr m := by
      intro i m him
      have h : ∃ m', i ∈ u m' := ⟨m, him⟩
      have heq : h.choose = m := by
        by_contra hne_m
        exact (hdisj hne_m).le_bot ⟨h.choose_spec, him⟩
      simp [idx, h, heq]
    have hproper : ∀ m : Fin ℓ, ∃ i : M, idx i = Sum.inr m := fun m ↦
      let ⟨i, hi⟩ := hne m
      ⟨i, hidx_inr hi⟩
    refine ⟨⟨idx, hproper⟩, Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      refine mem_subspaceSet_iff.mpr ⟨fun i hi ↦ ?_, fun m i hi j hj ↦ ?_⟩
      · have hnot : ¬ ∃ m, i ∈ u m := by simpa using hi
        simp [Subspace.coe_apply, idx, hnot]
      · simp [Subspace.coe_apply, hidx_inr hi, hidx_inr hj]
    · intro hmem
      obtain ⟨hfix, hconst⟩ := mem_subspaceSet_iff.mp hmem
      refine ⟨fun m ↦ ρ (hne m).choose, funext fun i ↦ ?_⟩
      by_cases h : ∃ m, i ∈ u m
      · obtain ⟨m, hm⟩ := h
        simp [Subspace.coe_apply, hidx_inr hm, hconst m i hm _ (hne m).choose_spec]
      · have hi : i ∉ ⋃ m, u m := by simpa using h
        simp [Subspace.coe_apply, idx, h, hfix i hi]
  · rintro ⟨s, rfl⟩
    let u : Fin ℓ → Set M := fun m ↦ {i | s.idxFun i = Sum.inr m}
    have hne : ∀ m, (u m).Nonempty := fun m ↦ s.proper m
    have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (u m₁) (u m₂) := by
      intro m₁ m₂ hne_m
      rw [Set.disjoint_left]
      intro i hi₁ hi₂
      have h1 : s.idxFun i = Sum.inr m₁ := by simpa [u] using hi₁
      have h2 : s.idxFun i = Sum.inr m₂ := by simpa [u] using hi₂
      exact hne_m (Sum.inr.inj (h1.symm.trans h2))
    let η : {i : M // i ∉ ⋃ m, u m} → Λ := fun ⟨i, hi⟩ ↦
      ((s.idxFun i).elim some fun _ ↦ none).get (by
        cases h : s.idxFun i with
        | inl a => simp
        | inr m => exact absurd (Set.mem_iUnion.mpr ⟨m, h⟩) hi)
    have hinl : ∀ (i : M) (hi : i ∉ ⋃ m, u m), s.idxFun i = Sum.inl (η ⟨i, hi⟩) := by
      intro i hi
      cases h : s.idxFun i with
      | inl a => simp [η, h]
      | inr m => exact absurd (Set.mem_iUnion.mpr ⟨m, h⟩) hi
    refine ⟨u, hne, hdisj, η, Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · intro hmem
      obtain ⟨hfix, hconst⟩ := mem_subspaceSet_iff.mp hmem
      refine ⟨fun m ↦ ρ (hne m).choose, funext fun i ↦ ?_⟩
      cases h : s.idxFun i with
      | inl a =>
        have hi : i ∉ ⋃ m, u m := by simp [u, h]
        have ha : η ⟨i, hi⟩ = a := by simp [η, h]
        simp [Subspace.coe_apply, h, hfix i hi, ha]
      | inr m =>
        have hm : i ∈ u m := by simpa [u] using h
        simp [Subspace.coe_apply, h, hconst m i hm _ (hne m).choose_spec]
    · rintro ⟨x, rfl⟩
      refine mem_subspaceSet_iff.mpr ⟨fun i hi ↦ ?_, fun m i hi j hj ↦ ?_⟩
      · simp [Subspace.coe_apply, hinl i hi]
      · have hi' : s.idxFun i = Sum.inr m := by simpa [u] using hi
        have hj' : s.idxFun j = Sum.inr m := by simpa [u] using hj
        simp [Subspace.coe_apply, hi', hj']

/-- Composition of combinatorial subspaces `l₂ : Subspace η₂ Λ M` and
`l₁ : Subspace η₁ Λ η₂`. -/
def Subspace.comp {η₁ η₂ α ι : Type*} (l₂ : Subspace η₂ α ι) (l₁ : Subspace η₁ α η₂) :
    Subspace η₁ α ι where
  idxFun i := (l₂.idxFun i).elim Sum.inl l₁.idxFun
  proper e :=
    let ⟨j, hj⟩ := l₁.proper e
    let ⟨i, hi⟩ := l₂.proper j
    ⟨i, by simp [hi, hj]⟩

/-- Evaluation of a composite combinatorial subspace `l₂.comp l₁`. -/
@[simp] theorem Subspace.comp_apply {η₁ η₂ α ι : Type*} (l₂ : Subspace η₂ α ι)
    (l₁ : Subspace η₁ α η₂) (x : η₁ → α) :
    ⇑(l₂.comp l₁) x = l₂ (l₁ x) := by
  ext i
  cases h : l₂.idxFun i <;> simp [Subspace.comp, Subspace.coe_apply, h]

/-- The range of `l₂.comp l₁` is contained in the range of `l₂`. -/
theorem Subspace.range_comp_subset {η₁ η₂ α ι : Type*} (l₂ : Subspace η₂ α ι)
    (l₁ : Subspace η₁ α η₂) :
    Set.range (l₂.comp l₁) ⊆ Set.range l₂ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨l₁ x, (Subspace.comp_apply l₂ l₁ x).symm⟩

/-- Every `ℓ`-subspace contains at least one `k`-subspace whenever `1 ≤ k ≤ ℓ`. -/
theorem subspaceIn_nonempty_of_le {Γ : Set (M → Λ)} {k ℓ : ℕ}
    (hΓ : Γ ∈ combSubspace M Λ ℓ) (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    (subspaceIn Γ k).Nonempty := by
  obtain ⟨s, rfl⟩ := isCombSubspace_iff_exists_range_subspace.mp (mem_combSubspace_iff.mp hΓ)
  have hs : ∃ s₁ : Subspace (Fin k) Λ (Fin ℓ), True := by
    by_cases hΛ : Nonempty Λ
    · obtain ⟨a₀⟩ := hΛ
      refine ⟨⟨fun m ↦ if h : m.1 < k then Sum.inr ⟨m.1, h⟩ else Sum.inl a₀, fun m ↦ ?_⟩, trivial⟩
      exact ⟨⟨m.1, lt_of_lt_of_le m.2 hkℓ⟩, by simp [m.2]⟩
    · refine ⟨⟨fun m ↦ if h : m.1 < k then Sum.inr ⟨m.1, h⟩ else Sum.inr ⟨0, hk⟩,
        fun m ↦ ?_⟩, trivial⟩
      exact ⟨⟨m.1, lt_of_lt_of_le m.2 hkℓ⟩, by simp [m.2]⟩
  obtain ⟨s₁, _⟩ := hs
  refine ⟨Set.range (s.comp s₁), mem_subspaceIn_iff.mpr
    ⟨isCombSubspace_iff_exists_range_subspace.mpr ⟨s.comp s₁, rfl⟩,
      Subspace.range_comp_subset s s₁⟩⟩

/-- Combinatorial lines coincide with `1`-dimensional combinatorial subspaces. -/
theorem isCombinatorialLine_iff_isCombSubspace_one {L : Set (M → Λ)} :
    IsCombinatorialLine L ↔ IsCombSubspace 1 L := by
  rw [isCombinatorialLine_iff_exists_range_line, isCombSubspace_iff_exists_range_subspace]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l.toSubspaceUnit.reindex (finOneEquiv.symm) (Equiv.refl Λ) (Equiv.refl M),
      Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, funext fun i ↦ ?_⟩
      simp [Subspace.reindex_apply, Line.toSubspaceUnit_apply, finOneEquiv]
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ ↦ a, funext fun i ↦ ?_⟩
      simp [Subspace.reindex_apply, Line.toSubspaceUnit_apply]
  · rintro ⟨s, rfl⟩
    let idx : M → Option Λ := fun i ↦
      match s.idxFun i with
      | Sum.inl a => some a
      | Sum.inr _ => none
    obtain ⟨i₀, hi₀⟩ := s.proper 0
    refine ⟨⟨idx, ⟨i₀, by simp [idx, hi₀]⟩⟩, Set.ext fun ρ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ ↦ a, funext fun i ↦ ?_⟩
      cases h : s.idxFun i <;> simp [idx, h, Line.coe_apply, Subspace.coe_apply]
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, funext fun i ↦ ?_⟩
      cases h : s.idxFun i with
      | inl a => simp [idx, h, Line.coe_apply, Subspace.coe_apply]
      | inr m =>
        have hm : m = 0 := Subsingleton.elim m 0
        simp [idx, h, hm, Line.coe_apply, Subspace.coe_apply]

end LinesAndSubspaces

end Combinatorics
