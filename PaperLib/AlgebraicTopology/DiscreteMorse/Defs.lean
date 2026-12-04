module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Wedge

/-!
# Discrete Morse Matchings, Alternating Paths, Critical Simplices, and Generalised Paths

Foundational combinatorial definitions and equivalences for Forman's discrete Morse theory on
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: discrete Morse matchings,
alternating paths and single-step relations, acyclicity equivalences (transitivity irreflexivity,
modified directed Hasse diagram irreflexivity, and finite well-foundedness), critical simplices
and critical face counts, empty-face unpairing, existence of a critical `0`-simplex on finite
nonempty complexes, generalised Morse paths and maximal-face obstructions, subcomplex restriction
and vertex-relabeling transport, and concrete `Fin 3` benchmark witnesses.

## Main declarations

- `PreAbstractSimplicialComplex.IsMorseMatching`, `PreAbstractSimplicialComplex.MorseStep`,
  `PreAbstractSimplicialComplex.IsMorsePath`, `PreAbstractSimplicialComplex.IsAcyclicMatching`,
  `PreAbstractSimplicialComplex.ModifiedHasseStep`,
  `PreAbstractSimplicialComplex.transGen_morseStep_iff_exists_isMorsePath`,
  `PreAbstractSimplicialComplex.isAcyclicMatching_iff_irrefl_transGen_morseStep`,
  `PreAbstractSimplicialComplex.IsMorseMatching.isAcyclicMatching_iff_irrefl_modifiedHasseStep`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.wellFounded_morseStep`,
  `PreAbstractSimplicialComplex.isAcyclicMatching_iff_wellFounded_morseStep`.
- `PreAbstractSimplicialComplex.IsCritical`, `PreAbstractSimplicialComplex.unpairEmpty`,
  `PreAbstractSimplicialComplex.IsMaximalFace`, `PreAbstractSimplicialComplex.criticalCount`,
  `PreAbstractSimplicialComplex.IsMorseMatching.isCritical_iff_forall_mem`,
  `PreAbstractSimplicialComplex.IsMorseMatching.isCritical_singleton_of_isMaximalFace`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.exists_isCritical_singleton`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.one_le_criticalCount_zero`.
- `PreAbstractSimplicialComplex.IsGenMorsePath`,
  `PreAbstractSimplicialComplex.GenMorseReachable`,
  `PreAbstractSimplicialComplex.IsMorseMatching.genMorseReachable_unpairEmpty_iff`,
  `PreAbstractSimplicialComplex.IsMorseMatching.eq_of_genMorseReachable_of_isMaximalFace`.
- `PreAbstractSimplicialComplex.restrictMatching`, `PreAbstractSimplicialComplex.mapMatching`,
  `PreAbstractSimplicialComplex.IsMorseMatching.isCritical_restrictMatching_iff`,
  `PreAbstractSimplicialComplex.criticalCount_map`.
- `AbstractSimplicialComplex.IsMorseMatching`, `AbstractSimplicialComplex.IsAcyclicMatching`,
  `AbstractSimplicialComplex.IsCritical`, `AbstractSimplicialComplex.IsMaximalFace`,
  `AbstractSimplicialComplex.criticalCount`,
  `PreAbstractSimplicialComplex.finThreeSimplexMatching`,
  `PreAbstractSimplicialComplex.finThreeBoundaryAcyclicMatching`,
  `PreAbstractSimplicialComplex.finThreeBoundaryCyclicMatching`.
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Discrete Morse matchings -/

section Matchings

variable {ι : Type*}

/-- A discrete Morse matching on a simplicial precomplex `K` is a set `M` of ordered pairs
`(α, β)` of finite vertex sets such that `β ∈ K`, `α ⊆ β`, `|β| = |α| + 1`, and every finite set
occurs in at most one pair of `M`. -/
def IsMorseMatching (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : Prop :=
  (∀ p ∈ M, p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
    ∀ p₁ ∈ M, ∀ p₂ ∈ M, (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsMorseMatching`. -/
theorem isMorseMatching_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) :
    K.IsMorseMatching M ↔
      (∀ p ∈ M, p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
        ∀ p₁ ∈ M, ∀ p₂ ∈ M,
          (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂ := by rfl

/-- Characterization of `K.IsMorseMatching M` in terms of codimension-`1` face pairs in `K` and
pairwise disjointness of matched pairs. -/
theorem isMorseMatching_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} :
    K.IsMorseMatching M ↔
      (∀ p ∈ M, p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
        ∀ p₁ ∈ M, ∀ p₂ ∈ M,
          (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂ := by rfl

/-- The empty set of pairs is a discrete Morse matching on every simplicial precomplex. -/
@[simp] theorem isMorseMatching_empty (K : PreAbstractSimplicialComplex ι) :
    K.IsMorseMatching ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- Any subset of a discrete Morse matching on `K` is again a discrete Morse matching on `K`. -/
theorem IsMorseMatching.subset {K : PreAbstractSimplicialComplex ι}
    {M M' : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) (hsub : M' ⊆ M) :
    K.IsMorseMatching M' :=
  ⟨fun p hp ↦ hM.1 p (hsub hp), fun p₁ hp₁ p₂ hp₂ h ↦ hM.2 p₁ (hsub hp₁) p₂ (hsub hp₂) h⟩

/-- The upper simplex of any pair in a discrete Morse matching on `K` belongs to `K`. -/
theorem IsMorseMatching.snd_mem {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.2 ∈ K :=
  (hM.1 p hp).1

/-- In any pair of a discrete Morse matching, the first simplex is a subset of the second. -/
theorem IsMorseMatching.fst_subset_snd {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.1 ⊆ p.2 :=
  (hM.1 p hp).2.1

/-- In any pair of a discrete Morse matching, `|p.2| = |p.1| + 1`. -/
theorem IsMorseMatching.card_snd_eq {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.2.card = p.1.card + 1 :=
  (hM.1 p hp).2.2

/-- The lower component of a matched pair in `M` is either `∅` or a face of `K`. -/
theorem IsMorseMatching.fst_eq_empty_or_mem {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.1 = ∅ ∨ p.1 ∈ K :=
  p.1.eq_empty_or_nonempty.imp_right
    ((K.isRelLowerSet_faces (hM.snd_mem hp)).2 (hM.fst_subset_snd hp))

/-- The two components of a matched pair are distinct. -/
theorem IsMorseMatching.fst_ne_snd {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.1 ≠ p.2 := by
  intro heq; have hc := hM.card_snd_eq hp; rw [heq] at hc; omega

/-- In any pair of a discrete Morse matching, `p.1 ⊂ p.2`. -/
theorem IsMorseMatching.fst_ssubset_snd {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) : p.1 ⊂ p.2 :=
  Finset.ssubset_iff_subset_ne.mpr ⟨hM.fst_subset_snd hp, hM.fst_ne_snd hp⟩

/-- Two pairs in a discrete Morse matching with equal first components are equal. -/
theorem IsMorseMatching.pair_eq_of_fst_eq {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p₁ p₂ : Finset ι × Finset ι} (hp₁ : p₁ ∈ M) (hp₂ : p₂ ∈ M) (h : p₁.1 = p₂.1) :
    p₁ = p₂ :=
  hM.2 p₁ hp₁ p₂ hp₂ (Or.inl h)

/-- Two pairs in a discrete Morse matching with equal second components are equal. -/
theorem IsMorseMatching.pair_eq_of_snd_eq {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p₁ p₂ : Finset ι × Finset ι} (hp₁ : p₁ ∈ M) (hp₂ : p₂ ∈ M) (h : p₁.2 = p₂.2) :
    p₁ = p₂ :=
  hM.2 p₁ hp₁ p₂ hp₂ (Or.inr (Or.inr (Or.inr h)))

/-- The upper simplex `p.2` of `p ∈ M` never occurs as the first component of a pair in `M`. -/
theorem IsMorseMatching.not_snd_mem_fst {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) {τ : Finset ι} : (p.2, τ) ∉ M := fun hτ ↦
  hM.fst_ne_snd hp (congrArg Prod.fst (hM.2 p hp (p.2, τ) hτ (Or.inr (Or.inr (Or.inl rfl)))))

/-- The lower simplex `p.1` of `p ∈ M` never occurs as the second component of a pair in `M`. -/
theorem IsMorseMatching.not_fst_mem_snd {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ M) {σ : Finset ι} : (σ, p.1) ∉ M :=
  fun hσ ↦ hM.not_snd_mem_fst (p := (σ, p.1)) hσ hp

end Matchings

/-! ### 2. Alternating `M`-paths, acyclicity equivalences, and well-foundedness -/

section PathsAndAcyclicity

variable {ι : Type*}

/-- Single alternating step along `M`: from `α` up to `β` with `(α, β) ∈ M` and down to a distinct
codimension-`1` face `α' ⊂ β`. -/
def MorseStep (M : Set (Finset ι × Finset ι)) (α α' : Finset ι) : Prop :=
  ∃ β, (α, β) ∈ M ∧ α' ⊂ β ∧ α' ≠ α ∧ β.card = α'.card + 1

/-- Definitional characterization of `PreAbstractSimplicialComplex.MorseStep`. -/
theorem morseStep_def (M : Set (Finset ι × Finset ι)) (α α' : Finset ι) :
    MorseStep M α α' ↔ ∃ β, (α, β) ∈ M ∧ α' ⊂ β ∧ α' ≠ α ∧ β.card = α'.card + 1 := by rfl

/-- Characterization of a single alternating step `MorseStep M α α'`. -/
@[simp, grind =] theorem morseStep_iff {M : Set (Finset ι × Finset ι)} {α α' : Finset ι} :
    MorseStep M α α' ↔ ∃ β, (α, β) ∈ M ∧ α' ⊂ β ∧ α' ≠ α ∧ β.card = α'.card + 1 := by rfl

/-- Along a discrete Morse matching, `MorseStep` preserves simplex cardinality. -/
theorem MorseStep.card_eq {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α α' : Finset ι}
    (h : MorseStep M α α') (hM : K.IsMorseMatching M) : α'.card = α.card := by
  obtain ⟨β, hβ, _, _, hcard⟩ := h
  have hβcard : β.card = α.card + 1 := hM.card_snd_eq hβ
  omega

/-- Along a discrete Morse matching, the source of a `MorseStep` cannot be `∅`. -/
theorem MorseStep.ne_empty_left {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α α' : Finset ι}
    (h : MorseStep M α α') (hM : K.IsMorseMatching M) : α ≠ ∅ := by
  rintro rfl
  have hc := h.card_eq hM
  rw [Finset.card_empty, Finset.card_eq_zero] at hc
  obtain ⟨_, _, _, hne, _⟩ := h
  exact hne hc

/-- Along a discrete Morse matching, the source of a `MorseStep` is nonempty. -/
theorem MorseStep.nonempty_left {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α α' : Finset ι}
    (h : MorseStep M α α') (hM : K.IsMorseMatching M) : α.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (h.ne_empty_left hM)

/-- Along a discrete Morse matching on `K`, both endpoints of a `MorseStep` belong to `K`. -/
theorem MorseStep.mem_of_isMorseMatching {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α α' : Finset ι}
    (h : MorseStep M α α') (hM : K.IsMorseMatching M) : α ∈ K ∧ α' ∈ K := by
  have hne : α.Nonempty := h.nonempty_left hM
  have hne' : α'.Nonempty :=
    Finset.card_pos.mp ((h.card_eq hM).symm ▸ Finset.card_pos.mpr hne)
  obtain ⟨β, hβ, hα'β, _, _⟩ := h
  have hβK : β ∈ K := hM.snd_mem hβ
  exact ⟨(K.isRelLowerSet_faces hβK).2 (hM.fst_subset_snd hβ) hne,
    (K.isRelLowerSet_faces hβK).2 hα'β.subset hne'⟩

/-- An alternating `M`-path `α₀, β₀, α₁, β₁, …, β_r, α_{r + 1}` of `r + 1 ≥ 1` steps. -/
def IsMorsePath (M : Set (Finset ι × Finset ι)) {r : ℕ}
    (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι) : Prop :=
  ∀ i : Fin (r + 1),
    (α i.castSucc, β i) ∈ M ∧ α i.succ ⊂ β i ∧ α i.succ ≠ α i.castSucc ∧
      (β i).card = (α i.succ).card + 1

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsMorsePath`. -/
theorem isMorsePath_def (M : Set (Finset ι × Finset ι)) {r : ℕ}
    (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι) :
    IsMorsePath M α β ↔
      ∀ i : Fin (r + 1), (α i.castSucc, β i) ∈ M ∧ α i.succ ⊂ β i ∧ α i.succ ≠ α i.castSucc ∧
        (β i).card = (α i.succ).card + 1 := by rfl

/-- Characterization of `IsMorsePath M α β`. -/
theorem isMorsePath_iff {M : Set (Finset ι × Finset ι)} {r : ℕ}
    {α : Fin (r + 2) → Finset ι} {β : Fin (r + 1) → Finset ι} :
    IsMorsePath M α β ↔
      ∀ i : Fin (r + 1), (α i.castSucc, β i) ∈ M ∧ α i.succ ⊂ β i ∧ α i.succ ≠ α i.castSucc ∧
        (β i).card = (α i.succ).card + 1 := by rfl

private lemma isMorsePath_to_transGen {M : Set (Finset ι × Finset ι)} :
    ∀ {r : ℕ} (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι),
      IsMorsePath M α β → Relation.TransGen (MorseStep M) (α 0) (α (Fin.last (r + 1)))
  | 0, α, β, hpath => .single ⟨β 0, hpath 0⟩
  | r + 1, α, β, hpath =>
      (isMorsePath_to_transGen (fun j : Fin (r + 2) ↦ α j.castSucc)
        (fun j : Fin (r + 1) ↦ β j.castSucc)
        (fun j ↦ by simpa only [Fin.succ_castSucc] using hpath j.castSucc)).tail
        ⟨β (Fin.last (r + 1)), by simpa only [Fin.succ_last] using hpath (Fin.last (r + 1))⟩

/-- Transitive closure of `MorseStep M` is equivalent to existence of a nonempty alternating
`M`-path. -/
theorem transGen_morseStep_iff_exists_isMorsePath {M : Set (Finset ι × Finset ι)}
    {α₀ α' : Finset ι} :
    Relation.TransGen (MorseStep M) α₀ α' ↔
      ∃ (r : ℕ) (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι),
        IsMorsePath M α β ∧ α 0 = α₀ ∧ α (Fin.last (r + 1)) = α' := by
  refine ⟨fun h ↦ ?_, fun ⟨r, α, β, hpath, h0, hlast⟩ ↦
    h0 ▸ hlast ▸ isMorsePath_to_transGen α β hpath⟩
  induction h with
  | @single b hstep =>
      obtain ⟨β₀, hβ₀⟩ := hstep
      refine ⟨0, ![α₀, b], fun _ ↦ β₀, fun i ↦ ?_, rfl, rfl⟩
      rw [Fin.eq_zero i]; exact hβ₀
  | @tail b c _ hstep ih =>
      obtain ⟨r, α, β, hpath, h0, hlast⟩ := ih
      obtain ⟨β_end, hβ_end⟩ := hstep
      refine ⟨r + 1, Fin.snoc α c, Fin.snoc β β_end, ?_, ?_, by simp⟩
      · intro i; refine i.lastCases ?_ fun j ↦ ?_
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast] using hβ_end
        · simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using hpath j
      · rw [show (0 : Fin (r + 3)) = (0 : Fin (r + 2)).castSucc from rfl, Fin.snoc_castSucc, h0]

/-- A discrete Morse matching `M` on `K` is acyclic if no alternating `M`-path forms a cycle. -/
def IsAcyclicMatching (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : Prop :=
  K.IsMorseMatching M ∧
    ∀ (r : ℕ) (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι),
      IsMorsePath M α β → α (Fin.last (r + 1)) ≠ α 0

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsAcyclicMatching`. -/
theorem isAcyclicMatching_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) :
    K.IsAcyclicMatching M ↔
      K.IsMorseMatching M ∧ ∀ (r : ℕ) (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι),
        IsMorsePath M α β → α (Fin.last (r + 1)) ≠ α 0 := by rfl

/-- Characterization of `K.IsAcyclicMatching M`. -/
theorem isAcyclicMatching_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} :
    K.IsAcyclicMatching M ↔
      K.IsMorseMatching M ∧ ∀ (r : ℕ) (α : Fin (r + 2) → Finset ι) (β : Fin (r + 1) → Finset ι),
        IsMorsePath M α β → α (Fin.last (r + 1)) ≠ α 0 := by rfl

/-- The empty set of pairs is an acyclic matching on every simplicial precomplex. -/
@[simp] theorem isAcyclicMatching_empty (K : PreAbstractSimplicialComplex ι) :
    K.IsAcyclicMatching ∅ :=
  ⟨K.isMorseMatching_empty, fun _ _ _ h ↦ (h 0).1.elim⟩

/-- Underlying discrete Morse matching of an acyclic matching. -/
theorem IsAcyclicMatching.isMorseMatching {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M) : K.IsMorseMatching M :=
  hM.1

/-- Any subset of an acyclic matching on `K` is again an acyclic matching on `K`. -/
theorem IsAcyclicMatching.subset {K : PreAbstractSimplicialComplex ι}
    {M M' : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M) (hsub : M' ⊆ M) :
    K.IsAcyclicMatching M' :=
  ⟨hM.1.subset hsub, fun r α β hpath ↦ hM.2 r α β fun i ↦ ⟨hsub (hpath i).1, (hpath i).2⟩⟩

/-- Acyclicity of `M` on `K` is equivalent to `K.IsMorseMatching M` together with irreflexivity of
the transitive closure of `MorseStep M`. -/
theorem isAcyclicMatching_iff_irrefl_transGen_morseStep {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} :
    K.IsAcyclicMatching M ↔
      K.IsMorseMatching M ∧ Std.Irrefl (Relation.TransGen (MorseStep M)) := by
  rw [isAcyclicMatching_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x hx ↦ ?_⟩, fun h r α β hpath heq ↦ ?_⟩
  · obtain ⟨r, α, β, hpath, rfl, hlast⟩ := transGen_morseStep_iff_exists_isMorsePath.mp hx
    exact h r α β hpath hlast
  · exact h.irrefl (α 0) (transGen_morseStep_iff_exists_isMorsePath.mpr ⟨r, α, β, hpath, rfl, heq⟩)

/-- Directed step in the modified Hasse diagram of `K` with respect to `M`: either an upward edge
`(x, y) ∈ M` or an unpaired downward cover relation `y ⊂ x` with `|x| = |y| + 1`, `x ∈ K`,
`y = ∅ ∨ y ∈ K`, and `(y, x) ∉ M`. -/
def ModifiedHasseStep (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (x y : Finset ι) : Prop :=
  ((x, y) ∈ M) ∨ (x ∈ K ∧ (y = ∅ ∨ y ∈ K) ∧ y ⊂ x ∧ x.card = y.card + 1 ∧ (y, x) ∉ M)

/-- Definitional characterization of `PreAbstractSimplicialComplex.ModifiedHasseStep`. -/
theorem modifiedHasseStep_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (x y : Finset ι) :
    K.ModifiedHasseStep M x y ↔
      ((x, y) ∈ M) ∨ (x ∈ K ∧ (y = ∅ ∨ y ∈ K) ∧ y ⊂ x ∧ x.card = y.card + 1 ∧ (y, x) ∉ M) := by
  rfl

/-- Characterization of `K.ModifiedHasseStep M x y`. -/
@[simp, grind =] theorem modifiedHasseStep_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {x y : Finset ι} :
    K.ModifiedHasseStep M x y ↔
      ((x, y) ∈ M) ∨ (x ∈ K ∧ (y = ∅ ∨ y ∈ K) ∧ y ⊂ x ∧ x.card = y.card + 1 ∧ (y, x) ∉ M) := by
  rfl

private lemma transGen_to_fin_walk {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) :
    ∃ (n : ℕ) (f : Fin (n + 2) → α),
      f 0 = x ∧ f (Fin.last (n + 1)) = y ∧ ∀ i : Fin (n + 1), R (f i.castSucc) (f i.succ) := by
  induction h with
  | @single b hstep =>
      refine ⟨0, ![x, b], rfl, rfl, fun i ↦ ?_⟩
      rw [Fin.eq_zero i]; exact hstep
  | @tail b c _ hstep ih =>
      obtain ⟨n, f, h0, hlast, hwalk⟩ := ih
      refine ⟨n + 1, Fin.snoc f c, ?_, by simp, ?_⟩
      · rw [show (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc from rfl, Fin.snoc_castSucc, h0]
      · intro i; refine i.lastCases ?_ fun j ↦ ?_
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast] using hstep
        · simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using hwalk j

private lemma morseStep_n_steps_transGen {M : Set (Finset ι × Finset ι)}
    (g : ℕ → Finset ι) (hg : ∀ m, MorseStep M (g m) (g (m + 1))) :
    ∀ n, Relation.TransGen (MorseStep M) (g 0) (g (n + 1))
  | 0 => .single (hg 0)
  | n + 1 => (morseStep_n_steps_transGen g hg n).tail (hg (n + 1))

private lemma transGen_modifiedHasseStep_of_morseStep {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {x y : Finset ι}
    (hxy : Relation.TransGen (MorseStep M) x y) :
    Relation.TransGen (K.ModifiedHasseStep M) x y := by
  have hone : ∀ {a b}, MorseStep M a b → Relation.TransGen (K.ModifiedHasseStep M) a b := by
    intro a b hab
    have hbK : b ∈ K := (hab.mem_of_isMorseMatching hM).2
    obtain ⟨β, hβ, hss, hne, hcd⟩ := hab
    have h1 : K.ModifiedHasseStep M a β := Or.inl hβ
    have h2 : K.ModifiedHasseStep M β b := Or.inr ⟨hM.snd_mem hβ, Or.inr hbK, hss, hcd,
      fun hbβ ↦ hne (congrArg Prod.fst (hM.pair_eq_of_snd_eq hbβ hβ rfl))⟩
    exact (Relation.TransGen.single h1).tail h2
  induction hxy with
  | single hs => exact hone hs
  | tail _ hs ih => exact ih.trans (hone hs)

/-- For a discrete Morse matching `M` on `K`, `M` is acyclic if and only if the modified directed
Hasse graph has no directed cycles. -/
theorem IsMorseMatching.isAcyclicMatching_iff_irrefl_modifiedHasseStep
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) :
    K.IsAcyclicMatching M ↔ Std.Irrefl (Relation.TransGen (K.ModifiedHasseStep M)) := by
  rw [isAcyclicMatching_iff_irrefl_transGen_morseStep, and_iff_right hM]
  refine ⟨fun h ↦ ⟨fun x₀ hx₀ ↦ ?_⟩,
    fun h ↦ ⟨fun α hα ↦ h.irrefl α (transGen_modifiedHasseStep_of_morseStep hM hα)⟩⟩
  classical
  obtain ⟨n, f, hf0, hflast, hwalk⟩ := transGen_to_fin_walk hx₀
  let L := n + 1
  have : NeZero L := ⟨Nat.succ_ne_zero n⟩
  let c : ZMod L → Finset ι := fun k ↦ f ⟨k.val, Nat.lt_succ_of_lt (ZMod.val_lt k)⟩
  have hc_step : ∀ k : ZMod L, K.ModifiedHasseStep M (c k) (c (k + 1)) := by
    intro k
    have hk := ZMod.val_lt k
    have hw := hwalk ⟨k.val, hk⟩
    by_cases hlt : k.val + 1 < L
    · have h1L : 1 < L := by omega
      have hval : (k + 1).val = k.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1L, Nat.mod_eq_of_lt hlt]
      simpa only [c, Fin.castSucc_mk, Fin.succ_mk, hval] using hw
    · have heqL : k.val + 1 = L := by omega
      have hk1 : k + 1 = 0 := ZMod.val_injective L <| by
        rw [ZMod.val_add, ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, heqL,
          Nat.mod_self]
      have hfin1 : (⟨k.val + 1, Nat.succ_lt_succ hk⟩ : Fin (L + 1)) = Fin.last L := Fin.ext heqL
      have hfin0 : (⟨(0 : ZMod L).val, Nat.lt_succ_of_lt (ZMod.val_lt 0)⟩ : Fin (L + 1)) = 0 := by
        ext; simp
      dsimp only [c]; rw [hk1, hfin0]
      simpa only [Fin.castSucc_mk, Fin.succ_mk, hfin1, show f (Fin.last L) = x₀ from hflast,
        hf0] using hw
  let U : Finset (ZMod L) := Finset.univ.filter fun k ↦ (c k, c (k + 1)) ∈ M
  let D : Finset (ZMod L) := Finset.univ.filter fun k ↦ (c k, c (k + 1)) ∉ M
  have hdisj : Disjoint U D := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : U ∪ D = Finset.univ := by ext k; simp [U, D, em]
  have hD_prop : ∀ k ∈ D,
      c (k + 1) ⊂ c k ∧ (c k).card = (c (k + 1)).card + 1 ∧ (c (k + 1), c k) ∉ M := by
    intro k hk
    rcases hc_step k with hup | ⟨_, _, hss, hcd, hnM⟩
    · exact absurd hup (Finset.mem_filter.mp hk).2
    · exact ⟨hss, hcd, hnM⟩
  have hsum_zero : ∑ k : ZMod L, (((c (k + 1)).card : ℤ) - (c k).card) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L))
      (fun k ↦ ((c (k + 1)).card : ℤ)) (fun k ↦ ((c k).card : ℤ)) (fun _ ↦ rfl)
  have hsum_UD :
      ∑ k : ZMod L, (((c (k + 1)).card : ℤ) - (c k).card) = (U.card : ℤ) - (D.card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hU_sum : ∑ k ∈ U, (((c (k + 1)).card : ℤ) - (c k).card) = U.card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun k hk ↦ by
        have hc : (c (k + 1)).card = (c k).card + 1 := hM.card_snd_eq (Finset.mem_filter.mp hk).2
        omega]
      simp
    have hD_sum : ∑ k ∈ D, (((c (k + 1)).card : ℤ) - (c k).card) = -(D.card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun k hk ↦ by
        have hc := (hD_prop k hk).2.1; omega]
      simp
    rw [hU_sum, hD_sum]; ring
  have hUD_card : U.card = D.card := by omega
  have hcard_tot : U.card + D.card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hshift_sub : U.image (· + 1) ⊆ D := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [add_assoc]
    exact hM.not_snd_mem_fst (p := (c k, c (k + 1))) (Finset.mem_filter.mp hk).2
  have hshift_eq : U.image (· + 1) = D :=
    Finset.eq_of_subset_of_card_le hshift_sub
      (by rw [Finset.card_image_of_injective _ (add_left_injective 1), hUD_card])
  have hU_plus2 : ∀ k ∈ U, k + 2 ∈ U := by
    intro k hk
    by_contra hk2
    have hk2D : k + 1 + 1 ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring]
      exact fun hm ↦ hk2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    rw [← hshift_eq] at hk2D
    obtain ⟨j, hjU, hj_eq⟩ := Finset.mem_image.mp hk2D
    have hjk : j = k + 1 := add_right_cancel hj_eq
    subst hjk
    exact Finset.disjoint_left.mp hdisj hjU (hshift_sub (Finset.mem_image_of_mem _ hk))
  have hmorse_U : ∀ k ∈ U, MorseStep M (c k) (c (k + 2)) := by
    intro k hk
    have hkM : (c k, c (k + 1)) ∈ M := (Finset.mem_filter.mp hk).2
    obtain ⟨hss, hcd, hnM⟩ := hD_prop (k + 1) (hshift_sub (Finset.mem_image_of_mem _ hk))
    rw [show k + 1 + 1 = k + 2 by ring] at hss hcd hnM
    exact ⟨c (k + 1), hkM, hss, fun heq ↦ hnM (heq ▸ hkM), hcd⟩
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have hg_mem : ∀ m : ℕ, k₀ + (2 * m : ℕ) ∈ U := fun m ↦ by
    induction m with
    | zero => simpa using hk₀
    | succ m ih =>
        rw [show k₀ + ((2 * (m + 1) : ℕ) : ZMod L) = (k₀ + (2 * m : ℕ)) + 2 by push_cast; ring]
        exact hU_plus2 _ ih
  let g : ℕ → Finset ι := fun m ↦ c (k₀ + (2 * m : ℕ))
  have htg := morseStep_n_steps_transGen g
    (fun m ↦ by
      dsimp only [g]
      rw [show k₀ + ((2 * (m + 1) : ℕ) : ZMod L) = (k₀ + (2 * m : ℕ)) + 2 by push_cast; ring]
      exact hmorse_U _ (hg_mem m)) n
  have hg0 : g 0 = c k₀ := by simp [g]
  have hgL : g L = c k₀ := by
    dsimp only [g]; rw [Nat.cast_mul, CharP.cast_eq_zero (ZMod L) L, mul_zero, add_zero]
  rw [hg0, hgL] at htg
  exact h.irrefl (c k₀) htg

/-- On a simplicial precomplex with finitely many faces, `MorseStep M` terminates (its converse
relation is well-founded) whenever `M` is an acyclic matching on `K`. -/
theorem IsAcyclicMatching.wellFounded_morseStep {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M) :
    WellFounded (fun α' α ↦ MorseStep M α α') := by
  have hirr := (isAcyclicMatching_iff_irrefl_transGen_morseStep.mp hM).2
  have hfin : ∀ α, {β : Finset ι | Relation.TransGen (MorseStep M) α β}.Finite := fun α ↦
    hK.subset fun β hβ ↦ by
      rcases hβ with ⟨hstep⟩ | ⟨_, hstep⟩ <;> exact (hstep.mem_of_isMorseMatching hM.1).2
  refine Subrelation.wf (r := InvImage (· < ·)
    (fun α ↦ Set.ncard {β : Finset ι | Relation.TransGen (MorseStep M) α β})) ?_
    (InvImage.wf _ wellFounded_lt)
  intro α' α hstep
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun β hβ ↦ hβ.head hstep, ?_⟩) (hfin α)
  intro heq
  have hmem : α' ∈ {β : Finset ι | Relation.TransGen (MorseStep M) α β} := .single hstep
  rw [← heq] at hmem
  exact hirr.irrefl α' hmem

/-- On a finite simplicial precomplex `K`, a discrete Morse matching `M` is acyclic if and only if
the converse of `MorseStep M` is well-founded. -/
theorem isAcyclicMatching_iff_wellFounded_morseStep {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hM : K.IsMorseMatching M) :
    K.IsAcyclicMatching M ↔ WellFounded (fun α' α ↦ MorseStep M α α') := by
  refine ⟨fun h ↦ h.wellFounded_morseStep hK, fun hwf ↦ ?_⟩
  rw [isAcyclicMatching_iff_irrefl_transGen_morseStep]
  exact ⟨hM, ⟨fun α hα ↦ hwf.transGen.irrefl.irrefl α (Relation.transGen_swap.mp hα)⟩⟩

end PathsAndAcyclicity

/-! ### 3. Critical simplices, `unpairEmpty`, maximal faces, and critical counts -/

section CriticalSimplices

variable {ι : Type*}

/-- A simplex `α` is `M`-critical in `K` if `α ∈ K` and either `(∅, α) ∈ M` or `α` appears in no
pair of `M`. -/
def IsCritical (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (α : Finset ι) : Prop :=
  α ∈ K ∧ ((∅, α) ∈ M ∨ ∀ p ∈ M, p.1 ≠ α ∧ p.2 ≠ α)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsCritical`. -/
theorem isCritical_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (α : Finset ι) :
    K.IsCritical M α ↔ α ∈ K ∧ ((∅, α) ∈ M ∨ ∀ p ∈ M, p.1 ≠ α ∧ p.2 ≠ α) := by rfl

/-- Characterization of `K.IsCritical M α`. -/
theorem isCritical_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α : Finset ι} :
    K.IsCritical M α ↔ α ∈ K ∧ ((∅, α) ∈ M ∨ ∀ p ∈ M, p.1 ≠ α ∧ p.2 ≠ α) := by rfl

/-- For a discrete Morse matching `M` on `K`, a simplex `α` is critical if and only if `α ∈ K`
and `α` is paired with no face `σ ∈ K`. -/
theorem IsMorseMatching.isCritical_iff_forall_mem {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {α : Finset ι} :
    K.IsCritical M α ↔ α ∈ K ∧ ∀ σ ∈ K, (α, σ) ∉ M ∧ (σ, α) ∉ M := by
  rw [isCritical_iff]
  refine and_congr_right fun _ ↦ ⟨fun h σ hσ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hempty | hunp
    · refine ⟨hM.not_snd_mem_fst (p := (∅, α)) hempty, fun hσα ↦ ?_⟩
      exact (K.isRelLowerSet_faces hσ).1.ne_empty
        (congrArg Prod.fst (hM.pair_eq_of_snd_eq hσα hempty rfl))
    · exact ⟨fun hασ ↦ (hunp (α, σ) hασ).1 rfl, fun hσα ↦ (hunp (σ, α) hσα).2 rfl⟩
  · by_cases hempty : (∅, α) ∈ M
    · exact Or.inl hempty
    · refine Or.inr fun ⟨p1, p2⟩ hp ↦ ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
      · subst hp1; exact (h p2 (hM.snd_mem hp)).1 hp
      · subst hp2
        rcases hM.fst_eq_empty_or_mem hp with (hp1 : p1 = ∅) | (hp1 : p1 ∈ K)
        · subst hp1; exact hempty hp
        · exact (h p1 hp1).2 hp

/-- Removes any pair of the form `(∅, α)` from a matching `M`. -/
def unpairEmpty (M : Set (Finset ι × Finset ι)) : Set (Finset ι × Finset ι) :=
  {p ∈ M | p.1 ≠ ∅}

/-- Definitional equation for `PreAbstractSimplicialComplex.unpairEmpty`. -/
theorem unpairEmpty_def (M : Set (Finset ι × Finset ι)) :
    unpairEmpty M = {p ∈ M | p.1 ≠ ∅} := by rfl

/-- Membership in `unpairEmpty M`. -/
@[simp, grind =] theorem mem_unpairEmpty_iff {M : Set (Finset ι × Finset ι)}
    {p : Finset ι × Finset ι} : p ∈ unpairEmpty M ↔ p ∈ M ∧ p.1 ≠ ∅ := by rfl

/-- Both components of any pair in `unpairEmpty M` belong to `K` when `M` is a discrete Morse
matching on `K`. -/
theorem IsMorseMatching.both_mem_of_mem_unpairEmpty {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {p : Finset ι × Finset ι} (hp : p ∈ unpairEmpty M) : p.1 ∈ K ∧ p.2 ∈ K :=
  ⟨(hM.fst_eq_empty_or_mem hp.1).resolve_left hp.2, hM.snd_mem hp.1⟩

/-- Removing empty-face pairs preserves `IsMorseMatching`. -/
theorem IsMorseMatching.unpairEmpty {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) :
    K.IsMorseMatching (PreAbstractSimplicialComplex.unpairEmpty M) :=
  hM.subset fun _ hp ↦ hp.1

/-- Characterization of `K.IsMorseMatching (unpairEmpty M)` on pairs with nonempty first
component. -/
theorem isMorseMatching_unpairEmpty_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} :
    K.IsMorseMatching (unpairEmpty M) ↔
      (∀ p ∈ M, p.1 ≠ ∅ → p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
        ∀ p₁ ∈ M, p₁.1 ≠ ∅ → ∀ p₂ ∈ M, p₂.1 ≠ ∅ →
          (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂ := by
  simp only [isMorseMatching_iff, mem_unpairEmpty_iff, and_imp]

/-- For a discrete Morse matching `M` on `K`, `MorseStep (unpairEmpty M) = MorseStep M`. -/
theorem morseStep_unpairEmpty {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) :
    MorseStep (unpairEmpty M) = MorseStep M := by
  ext α α'
  refine ⟨fun ⟨β, hβ, hrest⟩ ↦ ⟨β, hβ.1, hrest⟩, fun hstep ↦ ?_⟩
  have hne : α ≠ ∅ := hstep.ne_empty_left hM
  obtain ⟨β, hβ, hrest⟩ := hstep
  exact ⟨β, ⟨hβ, hne⟩, hrest⟩

/-- For a discrete Morse matching `M` on `K`, `unpairEmpty M` is acyclic iff `M` is acyclic. -/
theorem isAcyclicMatching_unpairEmpty_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) :
    K.IsAcyclicMatching (unpairEmpty M) ↔ K.IsAcyclicMatching M := by
  rw [isAcyclicMatching_iff_irrefl_transGen_morseStep,
    isAcyclicMatching_iff_irrefl_transGen_morseStep, morseStep_unpairEmpty hM,
    and_iff_right hM.unpairEmpty, and_iff_right hM]

/-- Removing empty-face pairs preserves `IsAcyclicMatching`. -/
theorem IsAcyclicMatching.unpairEmpty {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M) :
    K.IsAcyclicMatching (PreAbstractSimplicialComplex.unpairEmpty M) :=
  (isAcyclicMatching_unpairEmpty_iff hM.1).mpr hM

/-- Unpairing `∅` preserves criticality of every simplex in `K`. -/
theorem IsMorseMatching.isCritical_unpairEmpty_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {α : Finset ι} :
    K.IsCritical (PreAbstractSimplicialComplex.unpairEmpty M) α ↔ K.IsCritical M α := by
  rw [hM.unpairEmpty.isCritical_iff_forall_mem, hM.isCritical_iff_forall_mem]
  refine and_congr_right fun hα ↦ forall₂_congr fun σ hσ ↦ ?_
  have hα_ne : α ≠ ∅ := (K.isRelLowerSet_faces hα).1.ne_empty
  have hσ_ne : σ ≠ ∅ := (K.isRelLowerSet_faces hσ).1.ne_empty
  simp [mem_unpairEmpty_iff, hα_ne, hσ_ne]

/-- A simplex `α` is an inclusion-maximal face (facet) of `K` if `α ∈ K` and no strictly larger
face of `K` contains `α`. -/
def IsMaximalFace (K : PreAbstractSimplicialComplex ι) (α : Finset ι) : Prop :=
  α ∈ K ∧ ∀ β ∈ K, α ⊆ β → α = β

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsMaximalFace`. -/
theorem isMaximalFace_def (K : PreAbstractSimplicialComplex ι) (α : Finset ι) :
    K.IsMaximalFace α ↔ α ∈ K ∧ ∀ β ∈ K, α ⊆ β → α = β := by rfl

/-- Characterization of `K.IsMaximalFace α`. -/
@[simp, grind =] theorem isMaximalFace_iff {K : PreAbstractSimplicialComplex ι} {α : Finset ι} :
    K.IsMaximalFace α ↔ α ∈ K ∧ ∀ β ∈ K, α ⊆ β → α = β := by rfl

/-- Every inclusion-maximal `0`-simplex `{v}` of `K` is critical with respect to any discrete Morse
matching on `K`. -/
theorem IsMorseMatching.isCritical_singleton_of_isMaximalFace
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {v : ι} (hv : K.IsMaximalFace {v}) :
    K.IsCritical M {v} := by
  rw [hM.isCritical_iff_forall_mem]
  refine ⟨hv.1, fun σ hσ ↦ ⟨fun hvσ ↦ hM.fst_ne_snd hvσ (hv.2 σ hσ (hM.fst_subset_snd hvσ)),
    fun hσv ↦ ?_⟩⟩
  have hc : ({v} : Finset ι).card = σ.card + 1 := hM.card_snd_eq hσv
  have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
  rw [Finset.card_singleton] at hc; omega

/-- Number `f_d^M(K)` of `d`-dimensional `M`-critical simplices of `K` (taking value `0` when
infinite). -/
noncomputable def criticalCount (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : ℕ :=
  Set.ncard {α : Finset ι | K.IsCritical M α ∧ α.card = d + 1}

/-- Definitional equation for `PreAbstractSimplicialComplex.criticalCount`. -/
theorem criticalCount_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    K.criticalCount M d = Set.ncard {α : Finset ι | K.IsCritical M α ∧ α.card = d + 1} := by rfl

/-- On a finite simplicial precomplex `K`, `K.criticalCount M d ≤ K.faceCount d`. -/
theorem criticalCount_le_faceCount {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    K.criticalCount M d ≤ K.faceCount d := by
  rw [criticalCount_def, faceCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨hc, hd⟩ ↦ ⟨hc.1, hd⟩) (hK.subset fun _ h ↦ h.1)

/-- Unpairing `∅` leaves every critical face count unchanged. -/
theorem IsMorseMatching.criticalCount_unpairEmpty {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) (d : ℕ) :
    K.criticalCount (PreAbstractSimplicialComplex.unpairEmpty M) d = K.criticalCount M d := by
  simp only [criticalCount_def, hM.isCritical_unpairEmpty_iff]

/-- The void precomplex `⊥` has zero critical simplices in every dimension. -/
@[simp, grind =] theorem criticalCount_bot (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    (⊥ : PreAbstractSimplicialComplex ι).criticalCount M d = 0 := by
  have heq : {α : Finset ι | (⊥ : PreAbstractSimplicialComplex ι).IsCritical M α ∧
      α.card = d + 1} = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ h.1.1
  rw [criticalCount_def, heq, Set.ncard_empty]

/-- With respect to `∅`, every `d`-simplex of `K` is critical, so
`K.criticalCount ∅ d = K.faceCount d`. -/
@[simp, grind =] theorem criticalCount_empty_matching (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) : K.criticalCount ∅ d = K.faceCount d := by
  have heq : {α : Finset ι | K.IsCritical ∅ α ∧ α.card = d + 1} =
      {α : Finset ι | α ∈ K ∧ α.card = d + 1} := by ext α; simp [isCritical_iff]
  rw [criticalCount_def, heq, faceCount_def]

/-- Every acyclic matching on a finite nonempty simplicial precomplex admits at least one critical
`0`-simplex. -/
theorem IsAcyclicMatching.exists_isCritical_singleton {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hne : K ≠ ⊥)
    (hM : K.IsAcyclicMatching M) : ∃ v : ι, K.IsCritical M {v} := by
  have hfaces_ne : K.faces.Nonempty := by
    by_contra hemp
    exact hne (PreAbstractSimplicialComplex.ext (Set.not_nonempty_iff_eq_empty.mp hemp))
  obtain ⟨σ₀, hσ₀⟩ := hfaces_ne
  obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hσ₀).1
  let S : Set (Finset ι) := {α : Finset ι | ∃ v : ι, α = {v} ∧ ({v} : Finset ι) ∈ K}
  obtain ⟨_, ⟨v, rfl, hvK⟩, hmin⟩ :=
    (hM.wellFounded_morseStep hK).has_min S ⟨{v₀}, v₀, rfl, singleton_mem_of_mem hσ₀ hv₀⟩
  refine ⟨v, ?_⟩
  by_contra hnot
  rw [hM.1.isCritical_iff_forall_mem] at hnot
  push Not at hnot
  obtain ⟨τ, hτK, hpair⟩ := hnot hvK
  have hvτ : ({v}, τ) ∈ M := by
    by_cases h1 : ({v}, τ) ∈ M
    · exact h1
    · exfalso
      have hc : ({v} : Finset ι).card = τ.card + 1 := hM.1.card_snd_eq (hpair h1)
      have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hτK).1
      rw [Finset.card_singleton] at hc; omega
  have hτcard : τ.card = 2 := by
    have hc : τ.card = ({v} : Finset ι).card + 1 := hM.1.card_snd_eq hvτ
    rwa [Finset.card_singleton] at hc
  have hnot_sub : ¬ τ ⊆ {v} := fun hsub ↦ by
    have hle := Finset.card_le_card hsub; rw [hτcard, Finset.card_singleton] at hle; omega
  obtain ⟨w, hwτ, hwv⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_singleton] at hwv
  refine hmin {w} ⟨w, rfl, singleton_mem_of_mem hτK hwτ⟩
    ⟨τ, hvτ, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hwτ, ?_⟩,
      fun heq ↦ hwv (Finset.singleton_inj.mp heq), by rw [hτcard, Finset.card_singleton]⟩
  intro heq; have hc := congrArg Finset.card heq; rw [Finset.card_singleton, hτcard] at hc; omega

/-- Every acyclic matching on a finite nonempty simplicial precomplex has
`1 ≤ K.criticalCount M 0`. -/
theorem IsAcyclicMatching.one_le_criticalCount_zero {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hne : K ≠ ⊥)
    (hM : K.IsAcyclicMatching M) : 1 ≤ K.criticalCount M 0 := by
  obtain ⟨v, hv⟩ := hM.exists_isCritical_singleton hK hne
  have hfin : {α : Finset ι | K.IsCritical M α ∧ α.card = 0 + 1}.Finite :=
    hK.subset fun _ h ↦ h.1.1
  rw [criticalCount_def]
  exact (Set.ncard_pos hfin).mpr ⟨{v}, hv, Finset.card_singleton v⟩

end CriticalSimplices

/-! ### 4. Generalised `M`-paths and reachability -/

section GenMorsePaths

variable {ι : Type*}

/-- A generalised `M`-path starting from `τ₀`: a sequence `τ₀, σ₀, τ₁, …, τ_{k-1}, σ_k` with
`σ 0 ⊂ τ₀`, `(σ i.castSucc, τ i) ∈ M`, `σ i.succ ⊂ τ i`, and `σ i.succ ≠ σ i.castSucc` for all
`i : Fin k`. -/
def IsGenMorsePath (M : Set (Finset ι × Finset ι)) {k : ℕ}
    (τ₀ : Finset ι) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι) : Prop :=
  σ 0 ⊂ τ₀ ∧ (∀ i : Fin k, (σ i.castSucc, τ i) ∈ M) ∧
    ∀ i : Fin k, σ i.succ ⊂ τ i ∧ σ i.succ ≠ σ i.castSucc

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsGenMorsePath`. -/
theorem isGenMorsePath_def (M : Set (Finset ι × Finset ι)) {k : ℕ}
    (τ₀ : Finset ι) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι) :
    IsGenMorsePath M τ₀ σ τ ↔
      σ 0 ⊂ τ₀ ∧ (∀ i : Fin k, (σ i.castSucc, τ i) ∈ M) ∧
        ∀ i : Fin k, σ i.succ ⊂ τ i ∧ σ i.succ ≠ σ i.castSucc := by rfl

/-- Characterization of `IsGenMorsePath M τ₀ σ τ`. -/
theorem isGenMorsePath_iff {M : Set (Finset ι × Finset ι)} {k : ℕ}
    {τ₀ : Finset ι} {σ : Fin (k + 1) → Finset ι} {τ : Fin k → Finset ι} :
    IsGenMorsePath M τ₀ σ τ ↔
      σ 0 ⊂ τ₀ ∧ (∀ i : Fin k, (σ i.castSucc, τ i) ∈ M) ∧
        ∀ i : Fin k, σ i.succ ⊂ τ i ∧ σ i.succ ≠ σ i.castSucc := by rfl

/-- `γ` is reachable from `α` via generalised `M`-paths if `α = γ` or there exists a generalised
`M`-path starting at `α` and ending at `γ`. -/
def GenMorseReachable (M : Set (Finset ι × Finset ι)) (α γ : Finset ι) : Prop :=
  α = γ ∨ ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
    IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = γ

/-- Definitional characterization of `PreAbstractSimplicialComplex.GenMorseReachable`. -/
theorem genMorseReachable_def (M : Set (Finset ι × Finset ι)) (α γ : Finset ι) :
    GenMorseReachable M α γ ↔
      α = γ ∨ ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = γ := by rfl

/-- Characterization of `GenMorseReachable M α γ`. -/
theorem genMorseReachable_iff {M : Set (Finset ι × Finset ι)} {α γ : Finset ι} :
    GenMorseReachable M α γ ↔
      α = γ ∨ ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = γ := by rfl

/-- Every simplex is reachable from itself via generalised `M`-paths. -/
@[refl] theorem GenMorseReachable.refl {M : Set (Finset ι × Finset ι)} (α : Finset ι) :
    GenMorseReachable M α α :=
  Or.inl rfl

/-- Along a discrete Morse matching `M`, generalised `unpairEmpty M`-paths coincide with
generalised `M`-paths. -/
theorem IsMorseMatching.isGenMorsePath_unpairEmpty_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {k : ℕ}
    {τ₀ : Finset ι} {σ : Fin (k + 1) → Finset ι} {τ : Fin k → Finset ι} :
    IsGenMorsePath (PreAbstractSimplicialComplex.unpairEmpty M) τ₀ σ τ ↔
      IsGenMorsePath M τ₀ σ τ := by
  refine ⟨fun ⟨h0, hm, hstep⟩ ↦ ⟨h0, fun i ↦ (hm i).1, hstep⟩,
    fun ⟨h0, hm, hstep⟩ ↦ ⟨h0, fun i ↦ ⟨hm i, ?_⟩, hstep⟩⟩
  intro (hempty : σ i.castSucc = ∅)
  have hτcard : (τ i).card = 1 := by
    have hc : (τ i).card = (σ i.castSucc).card + 1 := hM.card_snd_eq (hm i)
    rwa [hempty, Finset.card_empty] at hc
  have hlt : (σ i.succ).card < 1 := hτcard ▸ Finset.card_lt_card (hstep i).1
  exact (hstep i).2 ((Finset.card_eq_zero.mp (by omega)).trans hempty.symm)

/-- Along a discrete Morse matching `M`, reachability via generalised `unpairEmpty M`-paths
coincides with reachability via generalised `M`-paths. -/
theorem IsMorseMatching.genMorseReachable_unpairEmpty_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {α γ : Finset ι} :
    GenMorseReachable (PreAbstractSimplicialComplex.unpairEmpty M) α γ ↔
      GenMorseReachable M α γ := by
  simp only [genMorseReachable_iff, hM.isGenMorsePath_unpairEmpty_iff]

/-- If `α ∈ K` and `γ` is an inclusion-maximal face of `K` reachable from `α` via generalised
`M`-paths for a discrete Morse matching `M` on `K`, then `α = γ`. -/
theorem IsMorseMatching.eq_of_genMorseReachable_of_isMaximalFace
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {α γ : Finset ι} (hα : α ∈ K) (hγ : K.IsMaximalFace γ)
    (hreach : GenMorseReachable M α γ) : α = γ := by
  rcases hreach with heq | ⟨k, σ, τ, ⟨h0, hm, hstep⟩, hlast⟩
  · exact heq
  · exfalso
    cases k with
    | zero =>
        rw [Fin.last_zero] at hlast; rw [hlast] at h0
        exact h0.ne (hγ.2 α hα h0.subset)
    | succ m =>
        have hss : γ ⊂ τ (Fin.last m) := by
          rw [← hlast, ← Fin.succ_last]; exact (hstep (Fin.last m)).1
        exact hss.ne (hγ.2 (τ (Fin.last m)) (hM.snd_mem (hm (Fin.last m))) hss.subset)

end GenMorsePaths

/-! ### 5. Subcomplex restriction and relabeling transport -/

section RestrictionAndTransport

variable {ι : Type*}

/-- Restricts a matching `M` to a subcomplex `L` by retaining pairs whose upper simplex belongs
to `L`. -/
def restrictMatching (L : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : Set (Finset ι × Finset ι) :=
  {p ∈ M | p.2 ∈ L}

/-- Definitional equation for `PreAbstractSimplicialComplex.restrictMatching`. -/
theorem restrictMatching_def (L : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : L.restrictMatching M = {p ∈ M | p.2 ∈ L} := by rfl

/-- Membership in `L.restrictMatching M`. -/
@[simp, grind =] theorem mem_restrictMatching_iff {L : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {p : Finset ι × Finset ι} :
    p ∈ L.restrictMatching M ↔ p ∈ M ∧ p.2 ∈ L := by rfl

/-- Restricting a discrete Morse matching on `K` to any precomplex `L` yields a discrete Morse
matching on `L`. -/
theorem IsMorseMatching.restrictMatching {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    (L : PreAbstractSimplicialComplex ι) : L.IsMorseMatching (L.restrictMatching M) :=
  ⟨fun p hp ↦ ⟨hp.2, (hM.1 p hp.1).2⟩, fun p₁ hp₁ p₂ hp₂ h ↦ hM.2 p₁ hp₁.1 p₂ hp₂.1 h⟩

/-- Restricting an acyclic matching on `K` to any precomplex `L` yields an acyclic matching on
`L`. -/
theorem IsAcyclicMatching.restrictMatching {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M)
    (L : PreAbstractSimplicialComplex ι) : L.IsAcyclicMatching (L.restrictMatching M) :=
  ⟨hM.1.restrictMatching L, fun r α β hpath ↦ hM.2 r α β fun i ↦ ⟨(hpath i).1.1, (hpath i).2⟩⟩

/-- When `L ≤ K` and no nonempty matched pair of `M` straddles `L`, a simplex `α` is critical in
`L` for `L.restrictMatching M` if and only if `α ∈ L` and `α` is critical in `K` for `M`. -/
theorem IsMorseMatching.isCritical_restrictMatching_iff {K L : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) (hLK : L ≤ K)
    (hstraddle : ∀ p ∈ M, p.1 ≠ ∅ → (p.1 ∈ L ↔ p.2 ∈ L)) {α : Finset ι} :
    L.IsCritical (L.restrictMatching M) α ↔ α ∈ L ∧ K.IsCritical M α := by
  rw [(hM.restrictMatching L).isCritical_iff_forall_mem, hM.isCritical_iff_forall_mem]
  by_cases hαL : α ∈ L
  · have hαK : α ∈ K := hLK hαL
    have hα_ne : α ≠ ∅ := (L.isRelLowerSet_faces hαL).1.ne_empty
    refine ⟨fun ⟨_, h⟩ ↦ ⟨hαL, hαK, fun σ hσK ↦ ⟨fun hασ ↦ ?_, fun hσα ↦ ?_⟩⟩,
      fun ⟨_, _, h⟩ ↦ ⟨hαL, fun σ hσL ↦
        ⟨fun hασ ↦ (h σ (hLK hσL)).1 hασ.1, fun hσα ↦ (h σ (hLK hσL)).2 hσα.1⟩⟩⟩
    · have hσL : σ ∈ L := (hstraddle (α, σ) hασ hα_ne).mp hαL
      exact (h σ hσL).1 ⟨hασ, hσL⟩
    · have hσ_ne : σ ≠ ∅ := (K.isRelLowerSet_faces hσK).1.ne_empty
      have hσL : σ ∈ L := (hstraddle (σ, α) hσα hσ_ne).mpr hαL
      exact (h σ hσL).2 ⟨hσα, hαL⟩
  · simp [hαL]

/-- If every vertex in `S` spans a maximal `0`-simplex of `K`, then every matched pair `p ∈ M`
with `p.1 ≠ ∅` lies entirely in `K.induceOn Sᶜ`. -/
theorem IsMorseMatching.mem_restrict_compl_of_isMaximalFace_singleton
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {S : Set ι} (hS : ∀ v ∈ S, K.IsMaximalFace {v})
    {p : Finset ι × Finset ι} (hp : p ∈ M) (hne : p.1 ≠ ∅) :
    p.1 ∈ K.induceOn Sᶜ ∧ p.2 ∈ K.induceOn Sᶜ := by
  have hp1_ne : p.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hp1K : p.1 ∈ K := (K.isRelLowerSet_faces (hM.snd_mem hp)).2 (hM.fst_subset_snd hp) hp1_ne
  have hp2_sub : (p.2 : Set ι) ⊆ Sᶜ := fun v hv hvS ↦ by
    have heq := (hS v hvS).2 p.2 (hM.snd_mem hp) (Finset.singleton_subset_iff.mpr hv)
    have hc := hM.card_snd_eq hp
    have hpos := Finset.card_pos.mpr hp1_ne
    rw [← heq, Finset.card_singleton] at hc; omega
  exact ⟨mem_induceOn_iff.mpr ⟨hp1K, (Finset.coe_subset.mpr (hM.fst_subset_snd hp)).trans hp2_sub⟩,
    mem_induceOn_iff.mpr ⟨hM.snd_mem hp, hp2_sub⟩⟩

/-- Deleting any set `S` of maximal `0`-simplices preserves criticality of remaining simplices. -/
theorem IsMorseMatching.isCritical_restrict_compl_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {S : Set ι}
    (hS : ∀ v ∈ S, K.IsMaximalFace {v}) {α : Finset ι} :
    (K.induceOn Sᶜ).IsCritical ((K.induceOn Sᶜ).restrictMatching M) α ↔
      α ∈ K.induceOn Sᶜ ∧ K.IsCritical M α :=
  hM.isCritical_restrictMatching_iff (K.induceOn_le Sᶜ) fun _ hp hne ↦ by
    obtain ⟨h1, h2⟩ := hM.mem_restrict_compl_of_isMaximalFace_singleton hS hp hne
    exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- Deleting a set `S` of maximal `0`-simplices leaves `criticalCount` unchanged in all positive
dimensions `d + 1`. -/
theorem IsMorseMatching.criticalCount_succ_restrict_compl {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {S : Set ι}
    (hS : ∀ v ∈ S, K.IsMaximalFace {v}) (d : ℕ) :
    (K.induceOn Sᶜ).criticalCount ((K.induceOn Sᶜ).restrictMatching M) (d + 1) =
      K.criticalCount M (d + 1) := by
  have heq : {α : Finset ι |
      (K.induceOn Sᶜ).IsCritical ((K.induceOn Sᶜ).restrictMatching M) α ∧ α.card = d + 2} =
      {α : Finset ι | K.IsCritical M α ∧ α.card = d + 2} := by
    ext α; simp only [Set.mem_ofPred_eq, hM.isCritical_restrict_compl_iff hS]
    refine ⟨fun ⟨⟨_, hcrit⟩, hc⟩ ↦ ⟨hcrit, hc⟩, fun ⟨hcrit, hc⟩ ↦ ⟨⟨?_, hcrit⟩, hc⟩⟩
    refine mem_induceOn_iff.mpr ⟨hcrit.1, fun v hv hvS ↦ ?_⟩
    have hsing := (hS v hvS).2 α hcrit.1 (Finset.singleton_subset_iff.mpr hv)
    rw [← hsing, Finset.card_singleton] at hc; omega
  rw [criticalCount_def, criticalCount_def, heq]

/-- Image of a matching `M` along a vertex map `f : ι → κ`. -/
def mapMatching {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (M : Set (Finset ι × Finset ι)) : Set (Finset κ × Finset κ) :=
  (fun p ↦ (p.1.image f, p.2.image f)) '' M

/-- Definitional equation for `PreAbstractSimplicialComplex.mapMatching`. -/
theorem mapMatching_def {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (M : Set (Finset ι × Finset ι)) :
    mapMatching f M = (fun p ↦ (p.1.image f, p.2.image f)) '' M := by rfl

/-- Membership in `mapMatching f M`. -/
@[simp, grind =] theorem mem_mapMatching_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    {M : Set (Finset ι × Finset ι)} {q : Finset κ × Finset κ} :
    q ∈ mapMatching f M ↔ ∃ p ∈ M, (p.1.image f, p.2.image f) = q := by rfl

private lemma pair_image_injective {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) :
    Function.Injective (fun p : Finset ι × Finset ι ↦ (p.1.image f, p.2.image f)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Finset.image_injective hf (congrArg Prod.fst h))
    (Finset.image_injective hf (congrArg Prod.snd h))

/-- Relabeling a simplicial precomplex along `e : ι ≃ κ` preserves and reflects `IsMorseMatching`.
-/
theorem isMorseMatching_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)} (e : ι ≃ κ) :
    (K.map e).IsMorseMatching (mapMatching e M) ↔ K.IsMorseMatching M := by
  have hinj := Finset.image_injective (f := e) e.injective
  simp only [isMorseMatching_iff, mem_mapMatching_iff, forall_exists_index, and_imp]
  refine and_congr ?_ ?_
  · refine ⟨fun h p hp ↦ ?_, fun h _ p hp heq ↦ ?_⟩
    · obtain ⟨h2K, hsub, hcard⟩ := h (p.1.image e, p.2.image e) p hp rfl
      obtain ⟨σ, hσK, hσeq⟩ := mem_map_iff.mp h2K
      rw [hinj hσeq] at hσK
      rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective] at hcard
      exact ⟨hσK, (Finset.image_subset_image_iff e.injective).mp hsub, hcard⟩
    · subst heq; obtain ⟨h2K, hsub, hcard⟩ := h p hp
      exact ⟨mem_map_iff.mpr ⟨p.2, h2K, rfl⟩, Finset.image_subset_image hsub, by
        rw [Finset.card_image_of_injective _ e.injective,
          Finset.card_image_of_injective _ e.injective, hcard]⟩
  · refine ⟨fun h p₁ hp₁ p₂ hp₂ hor ↦ pair_image_injective e.injective
      (h _ p₁ hp₁ rfl _ p₂ hp₂ rfl ?_), fun h _ p₁ hp₁ heq₁ _ p₂ hp₂ heq₂ hor ↦ ?_⟩
    · exact hor.imp (congrArg (Finset.image e)) fun h' ↦ h'.imp (congrArg (Finset.image e))
        fun h'' ↦ h''.imp (congrArg (Finset.image e)) (congrArg (Finset.image e))
    · subst heq₁; subst heq₂
      rw [h p₁ hp₁ p₂ hp₂ (hor.imp (fun h' ↦ hinj h') fun h' ↦ h'.imp (fun h'' ↦ hinj h'')
        fun h'' ↦ h''.imp (fun h''' ↦ hinj h''') fun h''' ↦ hinj h''')]

private lemma morseStep_mapMatching_iff {κ : Type*} [DecidableEq κ]
    {M : Set (Finset ι × Finset ι)} (e : ι ≃ κ) {α α' : Finset ι} :
    MorseStep (mapMatching e M) (α.image e) (α'.image e) ↔ MorseStep M α α' := by
  have hinj := Finset.image_injective (f := e) e.injective
  simp only [morseStep_iff, mem_mapMatching_iff]
  refine ⟨fun ⟨β', ⟨p, hp, hpeq⟩, hss, hne, hcd⟩ ↦ ?_, fun ⟨β, hβ, hss, hne, hcd⟩ ↦ ?_⟩
  · have hp1 : p.1 = α := hinj (congrArg Prod.fst hpeq)
    have hp2 : p.2.image e = β' := congrArg Prod.snd hpeq
    subst hp1; subst hp2
    rw [Finset.card_image_of_injective _ e.injective,
      Finset.card_image_of_injective _ e.injective] at hcd
    exact ⟨p.2, hp, (Finset.image_ssubset_image e.injective).mp hss,
      fun heq ↦ hne (congrArg (Finset.image e) heq), hcd⟩
  · refine ⟨β.image e, ⟨(α, β), hβ, rfl⟩, (Finset.image_ssubset_image e.injective).mpr hss,
      fun heq ↦ hne (hinj heq), ?_⟩
    rw [Finset.card_image_of_injective _ e.injective,
      Finset.card_image_of_injective _ e.injective, hcd]

private lemma image_map_symm {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (τ : Finset κ) :
    (τ.map e.symm.toEmbedding).image e = τ := by
  ext y; simp only [Finset.mem_image, Finset.mem_map_equiv]
  exact ⟨fun ⟨_, hx, hxe⟩ ↦ hxe ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩

/-- Relabeling a simplicial precomplex along `e : ι ≃ κ` preserves and reflects `IsAcyclicMatching`.
-/
theorem isAcyclicMatching_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)} (e : ι ≃ κ) :
    (K.map e).IsAcyclicMatching (mapMatching e M) ↔ K.IsAcyclicMatching M := by
  have hpush : ∀ {x y : Finset ι}, Relation.TransGen (MorseStep M) x y →
      Relation.TransGen (MorseStep (mapMatching e M)) (x.image e) (y.image e) := fun hxy ↦ by
    induction hxy with
    | single hs => exact .single ((morseStep_mapMatching_iff e).mpr hs)
    | tail _ hs ih => exact ih.tail ((morseStep_mapMatching_iff e).mpr hs)
  have hpull : ∀ {x y : Finset κ}, Relation.TransGen (MorseStep (mapMatching e M)) x y →
      Relation.TransGen (MorseStep M) (x.map e.symm.toEmbedding) (y.map e.symm.toEmbedding) := by
    intro x y hxy
    induction hxy with
    | @single w huw =>
        rw [← image_map_symm e x, ← image_map_symm e w, morseStep_mapMatching_iff e] at huw
        exact .single huw
    | @tail v w _ hvw ih =>
        rw [← image_map_symm e v, ← image_map_symm e w, morseStep_mapMatching_iff e] at hvw
        exact ih.tail hvw
  rw [isAcyclicMatching_iff_irrefl_transGen_morseStep,
    isAcyclicMatching_iff_irrefl_transGen_morseStep, isMorseMatching_map_iff e]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun α hα ↦ h.irrefl (α.image e) (hpush hα)⟩,
    fun h ↦ ⟨fun τ hτ ↦ h.irrefl (τ.map e.symm.toEmbedding) (hpull hτ)⟩⟩

/-- Relabeling along `e : ι ≃ κ` preserves and reflects criticality on image simplices. -/
theorem isCritical_map_image_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (e : ι ≃ κ) {α : Finset ι} :
    (K.map e).IsCritical (mapMatching e M) (α.image e) ↔ K.IsCritical M α := by
  have hinj := Finset.image_injective (f := e) e.injective
  simp only [isCritical_iff, mem_map_iff, mem_mapMatching_iff]
  have hmem : (∃ σ, σ ∈ K ∧ σ.image e = α.image e) ↔ α ∈ K :=
    ⟨fun ⟨_, hσ, heq⟩ ↦ hinj heq ▸ hσ, fun hα ↦ ⟨α, hα, rfl⟩⟩
  have hempty : (∃ p ∈ M, (p.1.image e, p.2.image e) = (∅, α.image e)) ↔ (∅, α) ∈ M :=
    ⟨fun ⟨p, hp, heq⟩ ↦ Finset.image_eq_empty.mp (congrArg Prod.fst heq) ▸
      hinj (congrArg Prod.snd heq) ▸ hp, fun h ↦ ⟨(∅, α), h, by simp⟩⟩
  have hunp : (∀ q, (∃ p ∈ M, (p.1.image e, p.2.image e) = q) →
      q.1 ≠ α.image e ∧ q.2 ≠ α.image e) ↔ ∀ p ∈ M, p.1 ≠ α ∧ p.2 ≠ α := by
    refine ⟨fun h p hp ↦ ⟨fun h1 ↦ (h _ ⟨p, hp, rfl⟩).1 (congrArg (Finset.image e) h1),
      fun h2 ↦ (h _ ⟨p, hp, rfl⟩).2 (congrArg (Finset.image e) h2)⟩, fun h _ ⟨p, hp, heq⟩ ↦ ?_⟩
    subst heq; exact ⟨fun h1 ↦ (h p hp).1 (hinj h1), fun h2 ↦ (h p hp).2 (hinj h2)⟩
  rw [hmem, hempty, hunp]

/-- Characterization of `(K.map e).IsCritical (mapMatching e M) τ` for `τ : Finset κ`. -/
theorem isCritical_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (e : ι ≃ κ) {τ : Finset κ} :
    (K.map e).IsCritical (mapMatching e M) τ ↔ K.IsCritical M (τ.map e.symm.toEmbedding) := by
  conv_lhs => rw [← image_map_symm e τ]
  exact isCritical_map_image_iff e

/-- Relabeling along `e : ι ≃ κ` preserves `criticalCount` in every dimension `d`. -/
theorem criticalCount_map {κ : Type*} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι))
    (e : ι ≃ κ) (d : ℕ) :
    (K.map e).criticalCount (mapMatching e M) d = K.criticalCount M d := by
  have heq : {τ : Finset κ | (K.map e).IsCritical (mapMatching e M) τ ∧ τ.card = d + 1} =
      (Finset.image e) '' {α : Finset ι | K.IsCritical M α ∧ α.card = d + 1} := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hcrit, hc⟩ ↦ ⟨τ.map e.symm.toEmbedding,
      ⟨(isCritical_map_iff e).mp hcrit, by simpa using hc⟩, image_map_symm e τ⟩, ?_⟩
    rintro ⟨α, ⟨hcrit, hc⟩, rfl⟩
    exact ⟨(isCritical_map_image_iff e).mpr hcrit, by
      rw [Finset.card_image_of_injective _ e.injective, hc]⟩
  rw [criticalCount_def, criticalCount_def, heq,
    Set.ncard_image_of_injective _ (Finset.image_injective e.injective)]

/-- A simplicial equivalence `e : K.SimplicialEquiv L` preserves and reflects `IsAcyclicMatching`.
-/
theorem SimplicialEquiv.isAcyclicMatching_mapMatching_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : K.SimplicialEquiv L) {M : Set (Finset ι × Finset ι)} :
    L.IsAcyclicMatching (mapMatching e M) ↔ K.IsAcyclicMatching M := by
  have hmap : K.map e.toEquiv = L := e.map_eq
  change L.IsAcyclicMatching (mapMatching e.toEquiv M) ↔ K.IsAcyclicMatching M
  generalize he₀ : e.toEquiv = e₀ at hmap ⊢
  rw [← hmap]; exact isAcyclicMatching_map_iff e₀

/-- A simplicial equivalence `e : K.SimplicialEquiv L` preserves `criticalCount`. -/
theorem SimplicialEquiv.criticalCount_mapMatching_eq {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : K.SimplicialEquiv L) (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    L.criticalCount (mapMatching e M) d = K.criticalCount M d := by
  have hmap : K.map e.toEquiv = L := e.map_eq
  change L.criticalCount (mapMatching e.toEquiv M) d = K.criticalCount M d
  generalize he₀ : e.toEquiv = e₀ at hmap ⊢
  rw [← hmap]; exact criticalCount_map K M e₀ d

end RestrictionAndTransport

end PreAbstractSimplicialComplex

/-! ### 6. `AbstractSimplicialComplex` discrete Morse API -/

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Discrete Morse matching on an abstract simplicial complex `K`. -/
def IsMorseMatching (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) : Prop :=
  K.toPreAbstractSimplicialComplex.IsMorseMatching M

theorem isMorseMatching_def (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) :
    K.IsMorseMatching M ↔ K.toPreAbstractSimplicialComplex.IsMorseMatching M := by rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_isMorseMatching
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) :
    K.toPreAbstractSimplicialComplex.IsMorseMatching M ↔ K.IsMorseMatching M := by rfl

@[simp] theorem isMorseMatching_empty (K : AbstractSimplicialComplex ι) : K.IsMorseMatching ∅ :=
  K.toPreAbstractSimplicialComplex.isMorseMatching_empty

/-- Acyclic discrete Morse matching on an abstract simplicial complex `K`. -/
def IsAcyclicMatching (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) : Prop :=
  K.toPreAbstractSimplicialComplex.IsAcyclicMatching M

theorem isAcyclicMatching_def (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) :
    K.IsAcyclicMatching M ↔ K.toPreAbstractSimplicialComplex.IsAcyclicMatching M := by rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_isAcyclicMatching
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) :
    K.toPreAbstractSimplicialComplex.IsAcyclicMatching M ↔ K.IsAcyclicMatching M := by rfl

@[simp] theorem isAcyclicMatching_empty (K : AbstractSimplicialComplex ι) :
    K.IsAcyclicMatching ∅ := K.toPreAbstractSimplicialComplex.isAcyclicMatching_empty

/-- Underlying discrete Morse matching of an acyclic matching on `K`. -/
theorem IsAcyclicMatching.isMorseMatching {K : AbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M) : K.IsMorseMatching M := hM.1

/-- `M`-critical simplex of an abstract simplicial complex `K`. -/
def IsCritical (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι))
    (α : Finset ι) : Prop := K.toPreAbstractSimplicialComplex.IsCritical M α

theorem isCritical_def (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι))
    (α : Finset ι) : K.IsCritical M α ↔ K.toPreAbstractSimplicialComplex.IsCritical M α := by rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_isCritical
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) (α : Finset ι) :
    K.toPreAbstractSimplicialComplex.IsCritical M α ↔ K.IsCritical M α := by rfl

/-- Inclusion-maximal face (facet) of an abstract simplicial complex `K`. -/
def IsMaximalFace (K : AbstractSimplicialComplex ι) (α : Finset ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsMaximalFace α

theorem isMaximalFace_def (K : AbstractSimplicialComplex ι) (α : Finset ι) :
    K.IsMaximalFace α ↔ K.toPreAbstractSimplicialComplex.IsMaximalFace α := by rfl

@[simp, grind =] theorem isMaximalFace_iff {K : AbstractSimplicialComplex ι} {α : Finset ι} :
    K.IsMaximalFace α ↔ α ∈ K ∧ ∀ β ∈ K, α ⊆ β → α = β := by rfl

/-- Bridge between `K.toPreAbstractSimplicialComplex.IsMaximalFace` and `K.IsMaximalFace`. -/
theorem toPreAbstractSimplicialComplex_isMaximalFace (K : AbstractSimplicialComplex ι)
    (α : Finset ι) : K.toPreAbstractSimplicialComplex.IsMaximalFace α ↔ K.IsMaximalFace α := by rfl

/-- Number `f_d^M(K)` of `d`-dimensional `M`-critical simplices of `K`. -/
noncomputable def criticalCount (K : AbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : ℕ :=
  K.toPreAbstractSimplicialComplex.criticalCount M d

theorem criticalCount_def (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι))
    (d : ℕ) : K.criticalCount M d = K.toPreAbstractSimplicialComplex.criticalCount M d := by rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_criticalCount
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    K.toPreAbstractSimplicialComplex.criticalCount M d = K.criticalCount M d := by rfl

@[simp, grind =] theorem criticalCount_empty_matching (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.criticalCount ∅ d = K.faceCount d := by
  rw [criticalCount_def, faceCount_def]
  exact K.toPreAbstractSimplicialComplex.criticalCount_empty_matching d

/-- On an abstract simplicial complex with finitely many faces,
`K.criticalCount M d ≤ K.faceCount d`. -/
theorem criticalCount_le_faceCount {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    K.criticalCount M d ≤ K.faceCount d := by
  rw [criticalCount_def, faceCount_def]
  exact PreAbstractSimplicialComplex.criticalCount_le_faceCount hK M d

private lemma faces_finite_of_finite [Finite ι] (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.faces.Finite := by
  classical let _ := Fintype.ofFinite ι; exact Set.toFinite _

private lemma toPre_ne_bot_of_nonempty [Nonempty ι] (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex ≠ ⊥ := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  intro hbot; have hv : ({v} : Finset ι) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem v
  rw [hbot] at hv; exact hv

/-- Every acyclic matching on an abstract simplicial complex over a finite nonempty vertex type
admits a critical `0`-simplex. -/
theorem IsAcyclicMatching.exists_isCritical_singleton [Finite ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) : ∃ v : ι, K.IsCritical M {v} :=
  PreAbstractSimplicialComplex.IsAcyclicMatching.exists_isCritical_singleton
    (faces_finite_of_finite K) (toPre_ne_bot_of_nonempty K) hM

/-- Every acyclic matching on an abstract simplicial complex over a finite nonempty vertex type has
`1 ≤ K.criticalCount M 0`. -/
theorem IsAcyclicMatching.one_le_criticalCount_zero [Finite ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) : 1 ≤ K.criticalCount M 0 :=
  PreAbstractSimplicialComplex.IsAcyclicMatching.one_le_criticalCount_zero
    (faces_finite_of_finite K) (toPre_ne_bot_of_nonempty K) hM

end AbstractSimplicialComplex

/-! ### 7. Concrete `Fin 3` benchmark witnesses -/

namespace PreAbstractSimplicialComplex

section FinThreeBenchmarks

/-- Cone discrete Morse matching around apex `0` on the full `2`-simplex on `Fin 3`, pairing
`{1} ↔ {0, 1}`, `{2} ↔ {0, 2}`, and `{1, 2} ↔ {0, 1, 2}` and leaving `{0}` critical. -/
def finThreeSimplexMatching : Set (Finset (Fin 3) × Finset (Fin 3)) :=
  (({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
    Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3)))

/-- Definitional equation for `PreAbstractSimplicialComplex.finThreeSimplexMatching`. -/
theorem finThreeSimplexMatching_def :
    finThreeSimplexMatching =
      (({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3))) := by
  rfl

private lemma morseStep_finThreeSimplexMatching_false {α α' α'' : Finset (Fin 3)}
    (h1 : MorseStep finThreeSimplexMatching α α')
    (h2 : MorseStep finThreeSimplexMatching α' α'') : False := by
  obtain ⟨β₁, hβ₁, hss₁, hne₁, hcd₁⟩ := h1
  obtain ⟨β₂, hβ₂, _, _, _⟩ := h2
  rw [finThreeSimplexMatching_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hβ₁ hβ₂
  rcases hβ₁ with h1 | h1 | h1 <;> rcases hβ₂ with h2 | h2 | h2 <;>
    cases h1 <;> cases h2 <;> revert hss₁ hne₁ hcd₁ <;> decide

/-- `finThreeSimplexMatching` is an acyclic matching on `(⊤ : AbstractSimplicialComplex (Fin 3))`.
-/
theorem isAcyclicMatching_finThreeSimplexMatching :
    (⊤ : AbstractSimplicialComplex (Fin 3)).IsAcyclicMatching finThreeSimplexMatching := by
  rw [AbstractSimplicialComplex.isAcyclicMatching_def,
    isAcyclicMatching_iff_irrefl_transGen_morseStep]
  refine ⟨?_, ⟨fun α hα ↦ ?_⟩⟩
  · rw [isMorseMatching_iff, finThreeSimplexMatching_def]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hor ↦ ?_⟩
    · change p.2.Nonempty ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1
      rcases hp with rfl | rfl | rfl <;> decide
    · rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;> revert hor <;> decide
  · rcases hα with ⟨⟨_, _, _, hne, _⟩⟩ | ⟨hprev, hstep⟩
    · exact hne rfl
    · rcases hprev with ⟨hfirst⟩ | ⟨_, hpenult⟩
      · exact morseStep_finThreeSimplexMatching_false hfirst hstep
      · exact morseStep_finThreeSimplexMatching_false hpenult hstep

private lemma isCritical_finThreeSimplexMatching_iff (α : Finset (Fin 3)) :
    (⊤ : AbstractSimplicialComplex (Fin 3)).IsCritical finThreeSimplexMatching α ↔ α = {0} := by
  rw [AbstractSimplicialComplex.isCritical_def, isCritical_iff,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex, finThreeSimplexMatching_def]
  change (α.Nonempty ∧ ((∅, α) ∈ ({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
    Finset (Finset (Fin 3) × Finset (Fin 3))) ∨
    ∀ p ∈ ({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
      Finset (Finset (Fin 3) × Finset (Fin 3))), p.1 ≠ α ∧ p.2 ≠ α)) ↔ α = {0}
  revert α; decide

/-- `finThreeSimplexMatching` has `criticalCount = 1` in dimension `0` on `⊤`. -/
theorem criticalCount_finThreeSimplexMatching_zero :
    (⊤ : AbstractSimplicialComplex (Fin 3)).criticalCount finThreeSimplexMatching 0 = 1 := by
  rw [AbstractSimplicialComplex.criticalCount_def, criticalCount_def]
  have heq : {α : Finset (Fin 3) |
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsCritical
        finThreeSimplexMatching α ∧ α.card = 1} = {{0}} := by
    ext α
    simp only [Set.mem_ofPred_eq,
      AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isCritical,
      isCritical_finThreeSimplexMatching_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [heq, Set.ncard_singleton]

/-- `finThreeSimplexMatching` has `criticalCount = 0` in all dimensions `d ≥ 1` on `⊤`. -/
theorem criticalCount_finThreeSimplexMatching_of_pos {d : ℕ} (hd : 1 ≤ d) :
    (⊤ : AbstractSimplicialComplex (Fin 3)).criticalCount finThreeSimplexMatching d = 0 := by
  rw [AbstractSimplicialComplex.criticalCount_def, criticalCount_def]
  have heq : {α : Finset (Fin 3) |
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsCritical
        finThreeSimplexMatching α ∧ α.card = d + 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun α ⟨hcrit, hc⟩ ↦ ?_
    have h0 : α = {0} := (isCritical_finThreeSimplexMatching_iff α).mp hcrit
    rw [h0, Finset.card_singleton] at hc; omega
  rw [heq, Set.ncard_empty]

/-- Concrete acyclic matching `{({1}, {0, 1}), ({2}, {0, 2})}` on
`simplexBoundary (Finset.univ : Finset (Fin 3))`, with critical simplices `{0}` and `{1, 2}`. -/
def finThreeBoundaryAcyclicMatching : Set (Finset (Fin 3) × Finset (Fin 3)) :=
  (({({1}, {0, 1}), ({2}, {0, 2})} :
    Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3)))

/-- Definitional equation for `PreAbstractSimplicialComplex.finThreeBoundaryAcyclicMatching`. -/
theorem finThreeBoundaryAcyclicMatching_def :
    finThreeBoundaryAcyclicMatching =
      (({({1}, {0, 1}), ({2}, {0, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3))) := by
  rfl

private lemma morseStep_finThreeBoundaryAcyclicMatching_false {α α' α'' : Finset (Fin 3)}
    (h1 : MorseStep finThreeBoundaryAcyclicMatching α α')
    (h2 : MorseStep finThreeBoundaryAcyclicMatching α' α'') : False := by
  obtain ⟨β₁, hβ₁, hss₁, hne₁, _⟩ := h1
  obtain ⟨β₂, hβ₂, _, _, _⟩ := h2
  rw [finThreeBoundaryAcyclicMatching_def, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hβ₁ hβ₂
  rcases hβ₁ with h1 | h1 <;> rcases hβ₂ with h2 | h2 <;>
    cases h1 <;> cases h2 <;> revert hss₁ hne₁ <;> decide

/-- `finThreeBoundaryAcyclicMatching` is an acyclic matching on
`simplexBoundary (Finset.univ : Finset (Fin 3))`. -/
theorem isAcyclicMatching_finThreeBoundaryAcyclicMatching :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).IsAcyclicMatching
      finThreeBoundaryAcyclicMatching := by
  rw [isAcyclicMatching_iff_irrefl_transGen_morseStep]
  refine ⟨?_, ⟨fun α hα ↦ ?_⟩⟩
  · rw [isMorseMatching_iff, finThreeBoundaryAcyclicMatching_def]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, mem_simplexBoundary]
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hor ↦ ?_⟩
    · rcases hp with rfl | rfl <;> decide
    · rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> revert hor <;> decide
  · rcases hα with ⟨⟨_, _, _, hne, _⟩⟩ | ⟨hprev, hstep⟩
    · exact hne rfl
    · rcases hprev with ⟨hfirst⟩ | ⟨_, hpenult⟩
      · exact morseStep_finThreeBoundaryAcyclicMatching_false hfirst hstep
      · exact morseStep_finThreeBoundaryAcyclicMatching_false hpenult hstep

private lemma isCritical_finThreeBoundaryAcyclicMatching_iff (α : Finset (Fin 3)) :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).IsCritical
      finThreeBoundaryAcyclicMatching α ↔ α = {0} ∨ α = {1, 2} := by
  rw [isCritical_iff, mem_simplexBoundary, finThreeBoundaryAcyclicMatching_def]
  change ((α.Nonempty ∧ α ⊂ Finset.univ) ∧
    ((∅, α) ∈ ({({1}, {0, 1}), ({2}, {0, 2})} : Finset (Finset (Fin 3) × Finset (Fin 3))) ∨
      ∀ p ∈ ({({1}, {0, 1}), ({2}, {0, 2})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        p.1 ≠ α ∧ p.2 ≠ α)) ↔ α = {0} ∨ α = {1, 2}
  revert α; decide

/-- `finThreeBoundaryAcyclicMatching` has `criticalCount = 1` at `d = 0`. -/
theorem criticalCount_finThreeBoundaryAcyclicMatching_zero :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).criticalCount
      finThreeBoundaryAcyclicMatching 0 = 1 := by
  rw [criticalCount_def]
  have heq : {α : Finset (Fin 3) |
      (simplexBoundary (Finset.univ : Finset (Fin 3))).IsCritical
        finThreeBoundaryAcyclicMatching α ∧ α.card = 1} = {{0}} := by
    ext α
    simp only [Set.mem_ofPred_eq, isCritical_finThreeBoundaryAcyclicMatching_iff,
      Set.mem_singleton_iff]
    revert α; decide
  rw [heq, Set.ncard_singleton]

/-- `finThreeBoundaryAcyclicMatching` has `criticalCount = 1` at `d = 1`. -/
theorem criticalCount_finThreeBoundaryAcyclicMatching_one :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).criticalCount
      finThreeBoundaryAcyclicMatching 1 = 1 := by
  rw [criticalCount_def]
  have heq : {α : Finset (Fin 3) |
      (simplexBoundary (Finset.univ : Finset (Fin 3))).IsCritical
        finThreeBoundaryAcyclicMatching α ∧ α.card = 2} = {{1, 2}} := by
    ext α
    simp only [Set.mem_ofPred_eq, isCritical_finThreeBoundaryAcyclicMatching_iff,
      Set.mem_singleton_iff]
    revert α; decide
  rw [heq, Set.ncard_singleton]

/-- `finThreeBoundaryAcyclicMatching` has `criticalCount = 0` for all `d ≥ 2`. -/
theorem criticalCount_finThreeBoundaryAcyclicMatching_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).criticalCount
      finThreeBoundaryAcyclicMatching d = 0 := by
  rw [criticalCount_def]
  have heq : {α : Finset (Fin 3) |
      (simplexBoundary (Finset.univ : Finset (Fin 3))).IsCritical
        finThreeBoundaryAcyclicMatching α ∧ α.card = d + 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun α ⟨hcrit, hc⟩ ↦ ?_
    rcases (isCritical_finThreeBoundaryAcyclicMatching_iff α).mp hcrit with rfl | rfl
    · rw [Finset.card_singleton] at hc; omega
    · have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      omega
  rw [heq, Set.ncard_empty]

/-- Forman's cyclic `3`-pair matching `{({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})}` on
`simplexBoundary (Finset.univ : Finset (Fin 3))`. -/
def finThreeBoundaryCyclicMatching : Set (Finset (Fin 3) × Finset (Fin 3)) :=
  (({({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})} :
    Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3)))

/-- Definitional equation for `PreAbstractSimplicialComplex.finThreeBoundaryCyclicMatching`. -/
theorem finThreeBoundaryCyclicMatching_def :
    finThreeBoundaryCyclicMatching =
      (({({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))) : Set (Finset (Fin 3) × Finset (Fin 3))) := by
  rfl

/-- `finThreeBoundaryCyclicMatching` is a discrete Morse matching on
`simplexBoundary (Finset.univ : Finset (Fin 3))`. -/
theorem isMorseMatching_finThreeBoundaryCyclicMatching :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).IsMorseMatching
      finThreeBoundaryCyclicMatching := by
  rw [isMorseMatching_iff, finThreeBoundaryCyclicMatching_def]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, mem_simplexBoundary]
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hor ↦ ?_⟩
  · rcases hp with rfl | rfl | rfl <;> decide
  · rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;> revert hor <;> decide

/-- `finThreeBoundaryCyclicMatching` is NOT acyclic on
`simplexBoundary (Finset.univ : Finset (Fin 3))`, witnessed by the closed `3`-step path
`{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}, {0}`. -/
theorem not_isAcyclicMatching_finThreeBoundaryCyclicMatching :
    ¬ (simplexBoundary (Finset.univ : Finset (Fin 3))).IsAcyclicMatching
      finThreeBoundaryCyclicMatching := by
  intro hacyc
  let α : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, {0}]
  let β : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  have hpath : IsMorsePath finThreeBoundaryCyclicMatching α β := by
    rw [isMorsePath_iff, finThreeBoundaryCyclicMatching_def]
    intro i
    change (α i.castSucc, β i) ∈
      ({({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))) ∧
      α i.succ ⊂ β i ∧ α i.succ ≠ α i.castSucc ∧ (β i).card = (α i.succ).card + 1
    fin_cases i <;> decide
  exact hacyc.2 2 α β hpath rfl

end FinThreeBenchmarks

end PreAbstractSimplicialComplex
