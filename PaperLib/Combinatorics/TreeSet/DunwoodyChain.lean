module

public import PaperLib.Combinatorics.TreeSet.TightCuts

/-!
# The Dicks–Dunwoody Canonical Tree-Set Chain

This module constructs and proves the fundamental properties of the Dicks–Dunwoody canonical
nested cut chain $E_1 \subseteq E_2 \subseteq \cdots$ and its union $E = \bigcup_{n \ge 1} E_n$ on
a multigraph `Y : Graph α β`:

1. **Canonical definitions**: `TreeSet.thinCutsOfCapacity`, `TreeSet.IsOptimallyNested`,
   `TreeSet.dunwoodyChain`, and `TreeSet.dunwoodyUnion`, together with complement invariance,
   monotonicity, and tight-cut inclusions.
2. **Isomorphism transport**: `TreeSet.image_mapCut_thinCutsOfCapacity`,
   `TreeSet.isOptimallyNested_mapCut_iff`, `TreeSet.image_mapCut_dunwoodyChain`, and
   `TreeSet.image_mapCut_dunwoodyUnion` along any multigraph isomorphism `φ : Graph.Iso Y Y'`.
3. **Tree-set property**: opposite-corner separation, absence of crossing among optimally nested
   cuts (`TreeSet.not_crosses_of_isOptimallyNested`), and proofs that `TreeSet.dunwoodyChain Y n`
   is an undirected tree set for every connected multigraph `Y` and `n : ℕ`
   (`TreeSet.isUndirectedTreeSet_dunwoodyChain`), as is `TreeSet.dunwoodyUnion Y` whenever vertex
   separation is finite (`TreeSet.isUndirectedTreeSet_dunwoodyUnion`).
-/

@[expose] public section

open scoped Graph symmDiff

namespace TreeSet

/-! ### 1. Canonical Dunwoody Chain Definitions and Basic API -/

section DunwoodyChainDefs
variable {α β : Type*}

/-- The set $C_n$ of thin cuts `s ∈ booleanRing Y` of exact capacity `n`. -/
def thinCutsOfCapacity (Y : Graph α β) (n : ℕ) : Set (V(Y) → ZMod 2) :=
  {s ∈ booleanRing Y | IsThinCut Y s ∧ cutCapacity Y s = n}

/-- Definitional unfolding of `TreeSet.thinCutsOfCapacity`. -/
lemma thinCutsOfCapacity_def (Y : Graph α β) (n : ℕ) :
    thinCutsOfCapacity Y n = {s ∈ booleanRing Y | IsThinCut Y s ∧ cutCapacity Y s = n} := rfl

@[simp, grind =] lemma mem_thinCutsOfCapacity_iff {Y : Graph α β} {n : ℕ} {s : V(Y) → ZMod 2} :
    s ∈ thinCutsOfCapacity Y n ↔ s ∈ booleanRing Y ∧ IsThinCut Y s ∧ cutCapacity Y s = n := Iff.rfl

lemma thinCutsOfCapacity_subset_booleanRing (Y : Graph α β) (n : ℕ) :
    thinCutsOfCapacity Y n ⊆ booleanRing Y := fun _ hs ↦ hs.1

lemma thinCutsOfCapacity_subset_cutsOfCapacityLe (Y : Graph α β) (n : ℕ) :
    thinCutsOfCapacity Y n ⊆ cutsOfCapacityLe Y n := fun _ hs ↦ ⟨hs.1, le_of_eq hs.2.2⟩

@[grind =] lemma cutCompl_mem_thinCutsOfCapacity_iff {Y : Graph α β} {n : ℕ}
    {s : V(Y) → ZMod 2} : cutCompl s ∈ thinCutsOfCapacity Y n ↔ s ∈ thinCutsOfCapacity Y n := by
  simp [mem_thinCutsOfCapacity_iff]

lemma isUndirected_thinCutsOfCapacity (Y : Graph α β) (n : ℕ) :
    IsUndirected (thinCutsOfCapacity Y n) := fun _ hs ↦ cutCompl_mem_thinCutsOfCapacity_iff.mpr hs

@[simp] lemma thinCutsOfCapacity_zero {Y : Graph α β} (hY : Y.Connected) :
    thinCutsOfCapacity Y 0 = ∅ := by
  ext s; simp only [mem_thinCutsOfCapacity_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hthin, hcap⟩; have := hthin.isGraphCut.cutCapacity_pos hY; omega

/-- A cut `s ∈ D` is optimally nested within `D` when there is a pair `(u, v)` in
`V(Y) ⊕ Omega Y` for which `s` is thin and minimizes `crossingCount · D` among all cuts in `D`
that are thin for `(u, v)`. -/
def IsOptimallyNested (Y : Graph α β) (D : Set (V(Y) → ZMod 2)) (s : V(Y) → ZMod 2) : Prop :=
  s ∈ D ∧ ∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v ∧
    ∀ t ∈ D, IsThinFor Y t u v → crossingCount s D ≤ crossingCount t D

/-- Definitional unfolding of `TreeSet.IsOptimallyNested`. -/
lemma isOptimallyNested_def (Y : Graph α β) (D : Set (V(Y) → ZMod 2)) (s : V(Y) → ZMod 2) :
    IsOptimallyNested Y D s =
      (s ∈ D ∧ ∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v ∧
        ∀ t ∈ D, IsThinFor Y t u v → crossingCount s D ≤ crossingCount t D) := rfl

lemma isOptimallyNested_iff {Y : Graph α β} {D : Set (V(Y) → ZMod 2)} {s : V(Y) → ZMod 2} :
    IsOptimallyNested Y D s ↔
      s ∈ D ∧ ∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v ∧
        ∀ t ∈ D, IsThinFor Y t u v → crossingCount s D ≤ crossingCount t D := Iff.rfl

lemma IsOptimallyNested.mem {Y : Graph α β} {D : Set (V(Y) → ZMod 2)} {s : V(Y) → ZMod 2}
    (h : IsOptimallyNested Y D s) : s ∈ D := h.1

lemma IsOptimallyNested.isThinCut {Y : Graph α β} {D : Set (V(Y) → ZMod 2)} {s : V(Y) → ZMod 2}
    (h : IsOptimallyNested Y D s) : IsThinCut Y s := let ⟨u, v, huv, _⟩ := h.2; ⟨u, v, huv⟩

@[simp, grind =] lemma isOptimallyNested_cutCompl_iff {Y : Graph α β} {D : Set (V(Y) → ZMod 2)}
    (hD : IsUndirected D) {s : V(Y) → ZMod 2} :
    IsOptimallyNested Y D (cutCompl s) ↔ IsOptimallyNested Y D s := by
  simp only [isOptimallyNested_iff, hD.cutCompl_mem_iff, isThinFor_cutCompl_iff,
    crossingCount_cutCompl]

/-- The Dicks–Dunwoody canonical nested cut chain $E_0 \subseteq E_1 \subseteq E_2 \subseteq \cdots$
on a multigraph `Y`, where $E_0 = \emptyset$ and $E_{n+1}$ adjoins all optimally nested cuts in
$\{t \in C_{n+1} \mid \mu(t, E_n) = 0\}$. -/
def dunwoodyChain (Y : Graph α β) : ℕ → Set (V(Y) → ZMod 2)
  | 0 => ∅
  | n + 1 =>
    dunwoodyChain Y n ∪
      {s | IsOptimallyNested Y
        {t ∈ thinCutsOfCapacity Y (n + 1) | crossingCount t (dunwoodyChain Y n) = 0} s}

/-- Definitional base case `dunwoodyChain Y 0 = ∅`. -/
@[simp] lemma dunwoodyChain_zero (Y : Graph α β) : dunwoodyChain Y 0 = ∅ := rfl

/-- Definitional step unfolding of `TreeSet.dunwoodyChain`. -/
lemma dunwoodyChain_succ (Y : Graph α β) (n : ℕ) :
    dunwoodyChain Y (n + 1) =
      dunwoodyChain Y n ∪
        {s | IsOptimallyNested Y
          {t ∈ thinCutsOfCapacity Y (n + 1) | crossingCount t (dunwoodyChain Y n) = 0} s} := rfl

/-- The union $E = \bigcup_{n \in \mathbb{N}} E_n$ of the Dicks–Dunwoody canonical cut chain. -/
def dunwoodyUnion (Y : Graph α β) : Set (V(Y) → ZMod 2) := ⋃ n : ℕ, dunwoodyChain Y n

/-- Definitional unfolding of `TreeSet.dunwoodyUnion`. -/
lemma dunwoodyUnion_def (Y : Graph α β) : dunwoodyUnion Y = ⋃ n : ℕ, dunwoodyChain Y n := rfl

@[simp, grind =] lemma mem_dunwoodyUnion_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    s ∈ dunwoodyUnion Y ↔ ∃ n : ℕ, s ∈ dunwoodyChain Y n := Set.mem_iUnion

lemma dunwoodyChain_subset_dunwoodyUnion (Y : Graph α β) (n : ℕ) :
    dunwoodyChain Y n ⊆ dunwoodyUnion Y := Set.subset_iUnion (dunwoodyChain Y) n

/-- Monotonicity `dunwoodyChain Y m ⊆ dunwoodyChain Y n` for `m ≤ n`. -/
theorem dunwoodyChain_mono {Y : Graph α β} {m n : ℕ} (hmn : m ≤ n) :
    dunwoodyChain Y m ⊆ dunwoodyChain Y n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- Every level `dunwoodyChain Y n` is closed under `TreeSet.cutCompl`. -/
theorem isUndirected_dunwoodyChain (Y : Graph α β) (n : ℕ) : IsUndirected (dunwoodyChain Y n) := by
  induction n with
  | zero => exact isUndirected_empty
  | succ n ih =>
    let D := {t ∈ thinCutsOfCapacity Y (n + 1) | crossingCount t (dunwoodyChain Y n) = 0}
    have hD : IsUndirected D := fun t ht ↦
      ⟨cutCompl_mem_thinCutsOfCapacity_iff.mpr ht.1, by simp [ht.2]⟩
    rintro s (hs | hs)
    · exact Or.inl (ih s hs)
    · exact Or.inr ((isOptimallyNested_cutCompl_iff hD).mpr hs)

@[simp, grind =] lemma cutCompl_mem_dunwoodyChain_iff {Y : Graph α β} {n : ℕ} {s : V(Y) → ZMod 2} :
    cutCompl s ∈ dunwoodyChain Y n ↔ s ∈ dunwoodyChain Y n :=
  (isUndirected_dunwoodyChain Y n).cutCompl_mem_iff

/-- `TreeSet.dunwoodyUnion Y` is closed under `TreeSet.cutCompl`. -/
theorem isUndirected_dunwoodyUnion (Y : Graph α β) : IsUndirected (dunwoodyUnion Y) := fun s hs ↦ by
  obtain ⟨n, hn⟩ := mem_dunwoodyUnion_iff.mp hs
  exact mem_dunwoodyUnion_iff.mpr ⟨n, cutCompl_mem_dunwoodyChain_iff.mpr hn⟩

@[grind =] lemma cutCompl_mem_dunwoodyUnion_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    cutCompl s ∈ dunwoodyUnion Y ↔ s ∈ dunwoodyUnion Y :=
  (isUndirected_dunwoodyUnion Y).cutCompl_mem_iff

/-- Every cut in `dunwoodyChain Y n` belongs to `booleanRing Y`, is thin, and has capacity `≤ n`. -/
theorem dunwoodyChain_subset_thinCuts (Y : Graph α β) (n : ℕ) :
    dunwoodyChain Y n ⊆ {s ∈ booleanRing Y | IsThinCut Y s ∧ cutCapacity Y s ≤ n} := by
  induction n with
  | zero => intro _ h; exact h.elim
  | succ n ih =>
    rintro s (hs | hs)
    · obtain ⟨hsB, hthin, hle⟩ := ih hs; exact ⟨hsB, hthin, Nat.le_succ_of_le hle⟩
    · obtain ⟨hsB, hthin, heq⟩ := hs.1.1; exact ⟨hsB, hthin, le_of_eq heq⟩

lemma dunwoodyChain_subset_tightCuts_le {Y : Graph α β} (hY : Y.Connected) (n : ℕ) :
    dunwoodyChain Y n ⊆ {s | IsTightCut Y s ∧ cutCapacity Y s ≤ n} := fun _ hs ↦
  let ⟨_, hthin, hle⟩ := dunwoodyChain_subset_thinCuts Y n hs; ⟨hthin.isTightCut hY, hle⟩

lemma dunwoodyChain_subset_cutsOfCapacityLe (Y : Graph α β) (n : ℕ) :
    dunwoodyChain Y n ⊆ cutsOfCapacityLe Y n := fun _ hs ↦
  let ⟨hsB, _, hle⟩ := dunwoodyChain_subset_thinCuts Y n hs; ⟨hsB, hle⟩

lemma dunwoodyChain_subset_boundedBooleanRing (Y : Graph α β) (n : ℕ) :
    dunwoodyChain Y n ⊆ boundedBooleanRing Y n :=
  (dunwoodyChain_subset_cutsOfCapacityLe Y n).trans (subset_boundedBooleanRing Y n)

lemma dunwoodyUnion_subset_thinCuts (Y : Graph α β) :
    dunwoodyUnion Y ⊆ {s ∈ booleanRing Y | IsThinCut Y s} := fun _ hs ↦ by
  obtain ⟨n, hn⟩ := mem_dunwoodyUnion_iff.mp hs
  obtain ⟨hsB, hthin, _⟩ := dunwoodyChain_subset_thinCuts Y n hn; exact ⟨hsB, hthin⟩

lemma dunwoodyUnion_subset_tightCuts {Y : Graph α β} (hY : Y.Connected) :
    dunwoodyUnion Y ⊆ {s | IsTightCut Y s} := fun _ hs ↦
  (dunwoodyUnion_subset_thinCuts Y hs).2.isTightCut hY

lemma dunwoodyUnion_subset_booleanRing (Y : Graph α β) :
    dunwoodyUnion Y ⊆ booleanRing Y := fun _ hs ↦ (dunwoodyUnion_subset_thinCuts Y hs).1

end DunwoodyChainDefs

/-! ### 2. Canonical `Graph.Iso` Invariance -/

section IsomorphismInvariance
variable {α β α' β' : Type*} {Y : Graph α β} {Y' : Graph α' β'}

/-- `TreeSet.thinCutsOfCapacity` is invariant under pushforward along `φ : Graph.Iso Y Y'`. -/
@[simp, grind =] theorem image_mapCut_thinCutsOfCapacity (φ : Graph.Iso Y Y') (n : ℕ) :
    mapCut φ.vertexEquiv '' thinCutsOfCapacity Y n = thinCutsOfCapacity Y' n := by
  ext t
  simp only [Set.mem_image, mem_thinCutsOfCapacity_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨hsB, hthin, hcap⟩, rfl⟩
    exact ⟨(mem_booleanRing_mapCut_iff φ).mpr hsB,
      (isThinCut_mapCut_iff φ).mpr hthin, by simpa using hcap⟩
  · rintro ⟨htB, hthin, hcap⟩
    refine ⟨mapCut φ.vertexEquiv.symm t, ⟨?_, ?_, ?_⟩, mapCut_mapCut_symm φ.vertexEquiv t⟩
    · rw [← iso_symm_vertexEquiv φ]; exact (mem_booleanRing_mapCut_iff φ.symm).mpr htB
    · rw [← iso_symm_vertexEquiv φ]; exact (isThinCut_mapCut_iff φ.symm).mpr hthin
    · rw [← iso_symm_vertexEquiv φ, cutCapacity_mapCut]; exact hcap

/-- `TreeSet.IsOptimallyNested` is invariant under pushforward along `φ : Graph.Iso Y Y'`. -/
@[simp, grind =] theorem isOptimallyNested_mapCut_iff (φ : Graph.Iso Y Y')
    {D : Set (V(Y) → ZMod 2)} {s : V(Y) → ZMod 2} :
    IsOptimallyNested Y' (mapCut φ.vertexEquiv '' D) (mapCut φ.vertexEquiv s) ↔
      IsOptimallyNested Y D s := by
  let f : V(Y) ⊕ Omega Y ≃ V(Y') ⊕ Omega Y' := Equiv.sumCongr φ.vertexEquiv (mapOmegaEquiv φ)
  have hf_apply : ∀ x : V(Y) ⊕ Omega Y, f x = Sum.map φ.vertexEquiv (mapOmega φ) x :=
    fun x ↦ by rcases x with u | ω <;> rfl
  rw [isOptimallyNested_iff, isOptimallyNested_iff,
    (mapCut_injective φ.vertexEquiv).mem_set_image]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u', v', huv', hmin'⟩
    refine ⟨f.symm u', f.symm v', (isThinFor_mapCut_iff φ).mp ?_, fun t htD ht_thin ↦ ?_⟩
    · rwa [← hf_apply, ← hf_apply, f.apply_symm_apply, f.apply_symm_apply]
    · have hthin' : IsThinFor Y' (mapCut φ.vertexEquiv t) u' v' := by
        rw [← f.apply_symm_apply u', ← f.apply_symm_apply v', hf_apply, hf_apply]
        exact (isThinFor_mapCut_iff φ).mpr ht_thin
      simpa only [crossingCount_mapCut] using hmin' (mapCut φ.vertexEquiv t) ⟨t, htD, rfl⟩ hthin'
  · rintro ⟨u, v, huv, hmin⟩
    refine ⟨f u, f v, ?_, ?_⟩
    · rw [hf_apply, hf_apply]; exact (isThinFor_mapCut_iff φ).mpr huv
    · rintro _ ⟨t, htD, rfl⟩ ht_thin'
      rw [hf_apply, hf_apply, isThinFor_mapCut_iff φ] at ht_thin'
      simpa only [crossingCount_mapCut] using hmin t htD ht_thin'

/-- Every level `dunwoodyChain Y n` commutes with `mapCut φ.vertexEquiv`. -/
@[simp, grind =] theorem image_mapCut_dunwoodyChain (φ : Graph.Iso Y Y') (n : ℕ) :
    mapCut φ.vertexEquiv '' dunwoodyChain Y n = dunwoodyChain Y' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dunwoodyChain_succ, dunwoodyChain_succ, Set.image_union, ih]
    congr 1
    let D := {t ∈ thinCutsOfCapacity Y (n + 1) | crossingCount t (dunwoodyChain Y n) = 0}
    let D' := {t ∈ thinCutsOfCapacity Y' (n + 1) | crossingCount t (dunwoodyChain Y' n) = 0}
    have hD_img : mapCut φ.vertexEquiv '' D = D' := by
      ext t'; simp only [D, D', Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ⟨htC, ht0⟩, rfl⟩
        exact ⟨image_mapCut_thinCutsOfCapacity φ (n + 1) ▸ ⟨t, htC, rfl⟩,
          by rw [← ih, crossingCount_mapCut, ht0]⟩
      · rintro ⟨htC', ht0'⟩
        obtain ⟨t, htC, rfl⟩ := image_mapCut_thinCutsOfCapacity φ (n + 1) ▸ htC'
        exact ⟨t, ⟨htC, by rwa [← ih, crossingCount_mapCut] at ht0'⟩, rfl⟩
    ext s'; simp only [Set.mem_image, Set.mem_ofPred_eq]
    change (∃ s, IsOptimallyNested Y D s ∧ mapCut φ.vertexEquiv s = s') ↔
      IsOptimallyNested Y' D' s'
    refine ⟨?_, fun hs' ↦ ⟨mapCut φ.vertexEquiv.symm s', ?_, mapCut_mapCut_symm φ.vertexEquiv s'⟩⟩
    · rintro ⟨s, hs, rfl⟩; rw [← hD_img]; exact (isOptimallyNested_mapCut_iff φ).mpr hs
    · apply (isOptimallyNested_mapCut_iff φ).mp; rwa [mapCut_mapCut_symm, hD_img]

/-- `TreeSet.dunwoodyUnion` commutes with `mapCut φ.vertexEquiv` along `φ : Graph.Iso Y Y'`. -/
@[simp, grind =] theorem image_mapCut_dunwoodyUnion (φ : Graph.Iso Y Y') :
    mapCut φ.vertexEquiv '' dunwoodyUnion Y = dunwoodyUnion Y' := by
  rw [dunwoodyUnion_def, dunwoodyUnion_def, Set.image_iUnion]
  exact Set.iUnion_congr (image_mapCut_dunwoodyChain φ)

end IsomorphismInvariance

/-! ### 3. Tree-Set Property of the Dunwoody Chain -/

section TreeSetProperty
variable {α β : Type*}

private lemma separates_corner_pair_of_separates {Y : Graph α β}
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y)
    {u v : V(Y) ⊕ Omega Y} (hua : Separates Y a u v) :
    (Separates Y (a * b) u v ∧ Separates Y (cutCompl a * cutCompl b) u v) ∨
      (Separates Y (a * cutCompl b) u v ∧ Separates Y (cutCompl a * b) u v) ∨
      (Separates Y (a * b) u v ∧ Separates Y (cutCompl a * b) u v) ∨
      (Separates Y (a * cutCompl b) u v ∧ Separates Y (cutCompl a * cutCompl b) u v) := by
  have hac : cutCompl a ∈ booleanRing Y := cutCompl_mem_booleanRing ha
  have hbc : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hb
  have h1 : a * b ∈ booleanRing Y := (booleanRing Y).mul_mem ha hb
  have h2 : cutCompl a * cutCompl b ∈ booleanRing Y := (booleanRing Y).mul_mem hac hbc
  have h3 : a * cutCompl b ∈ booleanRing Y := (booleanRing Y).mul_mem ha hbc
  have h4 : cutCompl a * b ∈ booleanRing Y := (booleanRing Y).mul_mem hac hb
  have hne_a := (separates_iff_of_mem_booleanRing ha).mp hua
  rw [separates_iff_of_mem_booleanRing h1, separates_iff_of_mem_booleanRing h2,
    separates_iff_of_mem_booleanRing h3, separates_iff_of_mem_booleanRing h4]
  rw [extendedEval_mul ha hb h1, extendedEval_mul hac hbc h2,
    extendedEval_mul ha hbc h3, extendedEval_mul hac hb h4,
    extendedEval_cutCompl Y hac, extendedEval_cutCompl Y hbc]
  simp only [Pi.mul_apply, cutCompl_apply]
  set xa := extendedEval Y a ha u
  set ya := extendedEval Y a ha v
  set xb := extendedEval Y b hb u
  set yb := extendedEval Y b hb v
  rcases zmod_two_eq_zero_or_one xa with hxa | hxa <;>
    rcases zmod_two_eq_zero_or_one ya with hya | hya <;>
    rcases zmod_two_eq_zero_or_one xb with hxb | hxb <;>
    rcases zmod_two_eq_zero_or_one yb with hyb | hyb <;>
    simp_all

/-- **Opposite-corner separation**: if `a, b ∈ booleanRing Y` both separate `u, v : V(Y) ⊕ Omega Y`,
then either both `a * b` and `cutCompl a * cutCompl b` separate `u, v`, or both `a * cutCompl b`
and `cutCompl a * b` separate `u, v`. -/
theorem separates_opposite_corners_of_separates_both {Y : Graph α β}
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y)
    {u v : V(Y) ⊕ Omega Y} (hua : Separates Y a u v) (hub : Separates Y b u v) :
    (Separates Y (a * b) u v ∧ Separates Y (cutCompl a * cutCompl b) u v) ∨
      (Separates Y (a * cutCompl b) u v ∧ Separates Y (cutCompl a * b) u v) := by
  have hb' := separates_corner_pair_of_separates hb ha hub
  simp only [mul_comm b a, mul_comm (cutCompl b) (cutCompl a),
    mul_comm b (cutCompl a), mul_comm (cutCompl b) a] at hb'
  rcases separates_corner_pair_of_separates ha hb hua with
    h | h | ⟨h1, h4⟩ | ⟨h3, h2⟩
  · exact Or.inl h
  · exact Or.inr h
  · rcases hb' with ⟨_, hb2⟩ | ⟨_, hb3⟩ | ⟨_, hb3⟩ | ⟨_, hb2⟩
    · exact Or.inl ⟨h1, hb2⟩
    · exact Or.inr ⟨hb3, h4⟩
    · exact Or.inr ⟨hb3, h4⟩
    · exact Or.inl ⟨h1, hb2⟩
  · rcases hb' with ⟨hb1, _⟩ | ⟨hb4, _⟩ | ⟨hb1, _⟩ | ⟨hb4, _⟩
    · exact Or.inl ⟨hb1, h2⟩
    · exact Or.inr ⟨h3, hb4⟩
    · exact Or.inl ⟨hb1, h2⟩
    · exact Or.inr ⟨h3, hb4⟩

/-- **Dunwoody's uncrossing theorem for optimally nested cuts**: if `D` is an undirected family
of tight cuts of capacity `≤ k` closed under equal-capacity thin corners of crossing pairs, then
no two optimally nested cuts in `D` cross. -/
theorem not_crosses_of_isOptimallyNested {Y : Graph α β} (hY : Y.Connected)
    {k : ℕ} {D : Set (V(Y) → ZMod 2)} (hD_undir : IsUndirected D)
    (hD_tight : D ⊆ {t | IsTightCut Y t ∧ cutCapacity Y t ≤ k})
    (hD_corner : ∀ a ∈ D, ∀ b ∈ D, Crosses a b →
      ∀ c ∈ ({a * b, cutCompl a * cutCompl b, a * cutCompl b, cutCompl a * b} :
        Set (V(Y) → ZMod 2)),
      IsThinCut Y c → (cutCapacity Y c = cutCapacity Y a ∨ cutCapacity Y c = cutCapacity Y b) →
      c ∈ D)
    {a b : V(Y) → ZMod 2} (ha_opt : IsOptimallyNested Y D a) (hb_opt : IsOptimallyNested Y D b) :
    ¬ Crosses a b := by
  intro hab
  obtain ⟨haD, ua, va, ha_thin, ha_min⟩ := ha_opt
  obtain ⟨hbD, ub, vb, hb_thin, hb_min⟩ := hb_opt
  have haB : a ∈ booleanRing Y := (hD_tight haD).1.mem_booleanRing
  have hbB : b ∈ booleanRing Y := (hD_tight hbD).1.mem_booleanRing
  have hbcD : cutCompl b ∈ D := hD_undir b hbD
  have hbcB : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hbB
  have hfa : {c ∈ D | Crosses a c}.Finite := finite_crosses_of_subset_tightCuts_le hY haB hD_tight
  have hfb : {c ∈ D | Crosses b c}.Finite := finite_crosses_of_subset_tightCuts_le hY hbB hD_tight
  have hfbc : {c ∈ D | Crosses (cutCompl b) c}.Finite :=
    finite_crosses_of_subset_tightCuts_le hY hbcB hD_tight
  have hsub1 := cutCapacity_mul_add_cutCapacity_cutCompl_mul_le haB hbB
  have hsub2 : cutCapacity Y (a * cutCompl b) + cutCapacity Y (cutCompl a * b) ≤
      cutCapacity Y a + cutCapacity Y b := by
    have h := cutCapacity_mul_add_cutCapacity_cutCompl_mul_le haB hbcB
    simpa only [cutCompl_cutCompl, cutCapacity_cutCompl] using h
  have hdrop1 := crossingCount_opposite_corners_lt hD_undir haD hbD hab hfa hfb
  have hdrop2 : crossingCount (a * cutCompl b) D + crossingCount (cutCompl a * b) D + 4 ≤
      crossingCount a D + crossingCount b D := by
    have h := crossingCount_opposite_corners_lt hD_undir haD hbcD
      (crosses_cutCompl_right.mpr hab) hfa hfbc
    simpa only [cutCompl_cutCompl, crossingCount_cutCompl] using h
  let C : Set (V(Y) → ZMod 2) := {a * b, cutCompl a * cutCompl b, a * cutCompl b, cutCompl a * b}
  have hbound_a : ∀ {c}, c ∈ C → cutCapacity Y c ≤ cutCapacity Y a → Separates Y c ua va →
      crossingCount a D ≤ crossingCount c D := by
    intro c hm hca hs
    have := ha_thin.2 _ hs
    have ht : IsThinFor Y c ua va := ⟨hs, fun t ht ↦ by have := ha_thin.2 t ht; omega⟩
    exact ha_min c (hD_corner a haD b hbD hab c hm ⟨ua, va, ht⟩ (Or.inl (by omega))) ht
  have hbound_b : ∀ {c}, c ∈ C → cutCapacity Y c ≤ cutCapacity Y b → Separates Y c ub vb →
      crossingCount b D ≤ crossingCount c D := by
    intro c hm hcb hs
    have := hb_thin.2 _ hs
    have ht : IsThinFor Y c ub vb := ⟨hs, fun t ht ↦ by have := hb_thin.2 t ht; omega⟩
    exact hb_min c (hD_corner a haD b hbD hab c hm ⟨ub, vb, ht⟩ (Or.inr (by omega))) ht
  have hresolve : ∀ {c₁ c₂}, c₁ ∈ C → c₂ ∈ C →
      cutCapacity Y c₁ + cutCapacity Y c₂ ≤ cutCapacity Y a + cutCapacity Y b →
      crossingCount c₁ D + crossingCount c₂ D + 4 ≤ crossingCount a D + crossingCount b D →
      Separates Y c₁ ua va → Separates Y c₂ ub vb → False := by
    intro c₁ c₂ hm₁ hm₂ hcap hdrop hs₁ hs₂
    have := ha_thin.2 _ hs₁; have := hb_thin.2 _ hs₂
    have := hbound_a hm₁ (by omega) hs₁; have := hbound_b hm₂ (by omega) hs₂; omega
  have h4way : ∀ {c₁ c₂ c₃ c₄}, c₁ ∈ C → c₂ ∈ C → c₃ ∈ C → c₄ ∈ C →
      cutCapacity Y c₁ + cutCapacity Y c₂ ≤ cutCapacity Y a + cutCapacity Y b →
      cutCapacity Y c₃ + cutCapacity Y c₄ ≤ cutCapacity Y a + cutCapacity Y b →
      crossingCount c₁ D + crossingCount c₂ D + 4 ≤ crossingCount a D + crossingCount b D →
      crossingCount c₃ D + crossingCount c₄ D + 4 ≤ crossingCount a D + crossingCount b D →
      Separates Y c₁ ua va → Separates Y c₂ ua va →
      Separates Y c₃ ub vb → Separates Y c₄ ub vb → False := by
    intro c₁ c₂ c₃ c₄ hm1 hm2 hm3 hm4 hcap12 hcap34 hdr12 hdr34 hs1 hs2 hs3 hs4
    have := ha_thin.2 _ hs1; have := ha_thin.2 _ hs2
    have := hb_thin.2 _ hs3; have := hb_thin.2 _ hs4
    have := hbound_a hm1 (by omega) hs1; have := hbound_a hm2 (by omega) hs2
    have := hbound_b hm3 (by omega) hs3; have := hbound_b hm4 (by omega) hs4; omega
  have hcases_b := separates_corner_pair_of_separates hbB haB hb_thin.separates
  simp only [mul_comm b a, mul_comm (cutCompl b) (cutCompl a),
    mul_comm b (cutCompl a), mul_comm (cutCompl b) a] at hcases_b
  rcases separates_corner_pair_of_separates haB hbB ha_thin.separates with
    ⟨ha1, ha2⟩ | ⟨ha3, ha4⟩ | ⟨ha1, ha4⟩ | ⟨ha3, ha2⟩ <;>
    rcases hcases_b with ⟨hb1, hb2⟩ | ⟨hb4, hb3⟩ | ⟨hb1, hb3⟩ | ⟨hb4, hb2⟩
  all_goals
    first
    | exact hresolve (by simp [C]) (by simp [C]) (by omega) (by omega) ha1 hb2
    | exact hresolve (by simp [C]) (by simp [C]) (by omega) (by omega) ha2 hb1
    | exact hresolve (by simp [C]) (by simp [C]) (by omega) (by omega) ha3 hb4
    | exact hresolve (by simp [C]) (by simp [C]) (by omega) (by omega) ha4 hb3
    | exact h4way (by simp [C]) (by simp [C]) (by simp [C]) (by simp [C])
        (by omega) (by omega) (by omega) (by omega) ha1 ha2 hb3 hb4
    | exact h4way (by simp [C]) (by simp [C]) (by simp [C]) (by simp [C])
        (by omega) (by omega) (by omega) (by omega) ha3 ha4 hb1 hb2

private lemma not_crosses_of_crossingCount_eq_zero {Y : Graph α β} (hY : Y.Connected)
    {k : ℕ} {E : Set (V(Y) → ZMod 2)} (hE : E ⊆ {t | IsTightCut Y t ∧ cutCapacity Y t ≤ k})
    {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) (h0 : crossingCount s E = 0)
    {r : V(Y) → ZMod 2} (hr : r ∈ E) : ¬ Crosses s r := by
  have hfin : {t ∈ E | Crosses s t}.Finite := finite_crosses_of_subset_tightCuts_le hY hs hE
  rw [crossingCount_def, Set.ncard_eq_zero hfin] at h0
  intro hcr
  have hmem : r ∈ {t ∈ E | Crosses s t} := ⟨hr, hcr⟩
  rw [h0] at hmem; exact Set.notMem_empty r hmem

/-- **Pairwise nesting of the Dunwoody chain**: for any connected multigraph `Y` and `n : ℕ`,
every two cuts in `dunwoodyChain Y n` are nested. -/
theorem isNested_dunwoodyChain {Y : Graph α β} (hY : Y.Connected) (n : ℕ) :
    ∀ a ∈ dunwoodyChain Y n, ∀ b ∈ dunwoodyChain Y n, IsNested a b := by
  induction n with
  | zero => intro _ h; exact h.elim
  | succ n ih =>
    let E := dunwoodyChain Y n
    let D := {t ∈ thinCutsOfCapacity Y (n + 1) | crossingCount t E = 0}
    have hE_tight : E ⊆ {t | IsTightCut Y t ∧ cutCapacity Y t ≤ n} :=
      dunwoodyChain_subset_tightCuts_le hY n
    have hD_undir : IsUndirected D := fun t ht ↦
      ⟨cutCompl_mem_thinCutsOfCapacity_iff.mpr ht.1, by simp [ht.2]⟩
    have hD_tight : D ⊆ {t | IsTightCut Y t ∧ cutCapacity Y t ≤ n + 1} := fun t ht ↦
      ⟨ht.1.2.1.isTightCut hY, le_of_eq ht.1.2.2⟩
    have hD_corner : ∀ a ∈ D, ∀ b ∈ D, Crosses a b →
        ∀ c ∈ ({a * b, cutCompl a * cutCompl b, a * cutCompl b, cutCompl a * b} :
          Set (V(Y) → ZMod 2)),
        IsThinCut Y c → (cutCapacity Y c = cutCapacity Y a ∨ cutCapacity Y c = cutCapacity Y b) →
        c ∈ D := by
      intro a ha b hb hab c hc_mem hc_thin hc_cap
      have haB : a ∈ booleanRing Y := ha.1.1
      have hbB : b ∈ booleanRing Y := hb.1.1
      have hcaB : cutCompl a ∈ booleanRing Y := cutCompl_mem_booleanRing haB
      have hcbB : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hbB
      have hcap_c : cutCapacity Y c = n + 1 := hc_cap.elim (· ▸ ha.1.2.2) (· ▸ hb.1.2.2)
      have hcB : c ∈ booleanRing Y := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
        rcases hc_mem with rfl | rfl | rfl | rfl
        · exact (booleanRing Y).mul_mem haB hbB
        · exact (booleanRing Y).mul_mem hcaB hcbB
        · exact (booleanRing Y).mul_mem haB hcbB
        · exact (booleanRing Y).mul_mem hcaB hbB
      have hc_zero : crossingCount c E = 0 := by
        have hfin : {r ∈ E | Crosses c r}.Finite :=
          finite_crosses_of_subset_tightCuts_le hY hcB hE_tight
        rw [crossingCount_def, Set.ncard_eq_zero hfin]
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hrE hcr
        have hna : ¬ Crosses a r := not_crosses_of_crossingCount_eq_zero hY hE_tight haB ha.2 hrE
        have hnb : ¬ Crosses b r := not_crosses_of_crossingCount_eq_zero hY hE_tight hbB hb.2 hrE
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
        rcases hc_mem with rfl | rfl | rfl | rfl
        · exact not_crosses_inter_of_not_cross hab hna hnb hcr
        · exact not_crosses_inter_of_not_cross
            (crosses_cutCompl_left.mpr (crosses_cutCompl_right.mpr hab))
            (by rwa [crosses_cutCompl_left]) (by rwa [crosses_cutCompl_left]) hcr
        · exact not_crosses_inter_of_not_cross (crosses_cutCompl_right.mpr hab)
            hna (by rwa [crosses_cutCompl_left]) hcr
        · exact not_crosses_inter_of_not_cross (crosses_cutCompl_left.mpr hab)
            (by rwa [crosses_cutCompl_left]) hnb hcr
      exact ⟨⟨hcB, hc_thin, hcap_c⟩, hc_zero⟩
    intro a ha b hb
    rcases ha with haE | haN <;> rcases hb with hbE | hbN
    · exact ih a haE b hbE
    · exact not_crosses_iff_isNested.mp
        (fun hcr ↦ not_crosses_of_crossingCount_eq_zero hY hE_tight hbN.1.1.1 hbN.1.2 haE hcr.symm)
    · exact not_crosses_iff_isNested.mp
        (not_crosses_of_crossingCount_eq_zero hY hE_tight haN.1.1.1 haN.1.2 hbE)
    · exact not_crosses_iff_isNested.mp
        (not_crosses_of_isOptimallyNested hY hD_undir hD_tight hD_corner haN hbN)

/-- **Dicks–Dunwoody bounded tree-set theorem**: for every connected multigraph `Y` and `n : ℕ`,
`dunwoodyChain Y n` is an undirected tree set on `V(Y)`. -/
theorem isUndirectedTreeSet_dunwoodyChain {Y : Graph α β} (hY : Y.Connected) (n : ℕ) :
    IsUndirectedTreeSet (dunwoodyChain Y n) := by
  refine ⟨⟨isNested_dunwoodyChain hY n, ?_, ?_⟩, isUndirected_dunwoodyChain Y n⟩
  · intro a ha
    exact (dunwoodyChain_subset_thinCuts Y n ha).2.1.isGraphCut.not_isConstantCut
  · refine finite_separating_of_finite_cutting_edge hY fun e he ↦ ?_
    exact (finite_tightCuts_cutting_edge_le he n).subset fun s ⟨hsE, hec⟩ ↦
      ⟨(dunwoodyChain_subset_tightCuts_le hY n hsE).1,
        (dunwoodyChain_subset_tightCuts_le hY n hsE).2, hec⟩

/-- Every two cuts in `dunwoodyUnion Y` are nested when `Y` is connected. -/
theorem isNested_dunwoodyUnion {Y : Graph α β} (hY : Y.Connected) :
    ∀ a ∈ dunwoodyUnion Y, ∀ b ∈ dunwoodyUnion Y, IsNested a b := by
  intro a ha b hb
  obtain ⟨m, hm⟩ := mem_dunwoodyUnion_iff.mp ha
  obtain ⟨n, hn⟩ := mem_dunwoodyUnion_iff.mp hb
  exact isNested_dunwoodyChain hY (max m n)
    a (dunwoodyChain_mono (le_max_left m n) hm)
    b (dunwoodyChain_mono (le_max_right m n) hn)

/-- Every cut in `dunwoodyUnion Y` is non-constant. -/
theorem not_isConstantCut_dunwoodyUnion {Y : Graph α β} :
    ∀ a ∈ dunwoodyUnion Y, ¬ IsConstantCut a :=
  fun _ ha ↦ (dunwoodyUnion_subset_thinCuts Y ha).2.isGraphCut.not_isConstantCut

/-- **Dicks–Dunwoody full tree-set theorem**: for a connected multigraph `Y`, `dunwoodyUnion Y` is
an undirected tree set whenever every pair of actual vertices is separated by only finitely many
cuts of `dunwoodyUnion Y`. -/
theorem isUndirectedTreeSet_dunwoodyUnion {Y : Graph α β} (hY : Y.Connected)
    (hfin : ∀ u v : V(Y), {s : dunwoodyUnion Y | s.1 u ≠ s.1 v}.Finite) :
    IsUndirectedTreeSet (dunwoodyUnion Y) :=
  ⟨⟨isNested_dunwoodyUnion hY, not_isConstantCut_dunwoodyUnion, hfin⟩,
    isUndirected_dunwoodyUnion Y⟩

/-- On any connected multigraph with finitely many actual vertices, `dunwoodyUnion Y` is
unconditionally an undirected tree set. -/
theorem isUndirectedTreeSet_dunwoodyUnion_of_finite {Y : Graph α β} [Finite V(Y)]
    (hY : Y.Connected) : IsUndirectedTreeSet (dunwoodyUnion Y) :=
  isUndirectedTreeSet_dunwoodyUnion hY fun _ _ ↦ Set.toFinite _

/-- Whenever `dunwoodyUnion Y` stabilizes at some finite stage `dunwoodyChain Y n` (in particular
whenever `booleanRing Y = boundedBooleanRing Y n`), `dunwoodyUnion Y` is an undirected tree set. -/
theorem isUndirectedTreeSet_dunwoodyUnion_of_exists_dunwoodyChain_eq {Y : Graph α β}
    (hY : Y.Connected) (hstab : ∃ n : ℕ, dunwoodyUnion Y = dunwoodyChain Y n) :
    IsUndirectedTreeSet (dunwoodyUnion Y) := by
  obtain ⟨n, hn⟩ := hstab
  rw [hn]
  exact isUndirectedTreeSet_dunwoodyChain hY n

end TreeSetProperty

end TreeSet
