module

public import PaperLib.SetTheory.Descriptive.BorelGraph
public import TauCeti.SetTheory.Descriptive.BorelColoring

/-!
# Kechris–Solecki–Todorcevic Borel `(d + 1)`-Coloring and Borel Edge Decomposition

Kechris–Solecki–Todorcevic Borel `(d + 1)`-vertex colorings and `d²`-piece `PartialEquiv X X`
Borel partial edge decompositions for bounded-degree Borel graphs on standard Borel spaces:
1. **Borel proper colorings and functional / countable Borel colorings (`SimpleGraph`)**:
   `SimpleGraph.IsBorelProperColoring`, bridges to Mathlib's `SimpleGraph.Coloring`,
   `SimpleGraph.IsIndepSet`, and `TauCeti`'s `SetRel.HasCountableBorelColoring`, point-separating
   rational half-line preimages `SimpleGraph.borelSepSet`, the canonical functional Borel coloring
   `SimpleGraph.fnBorelColoring : X → ℕ` and functional graph `SimpleGraph.functionalGraph`, and
   the countable Borel coloring `SimpleGraph.countableBorelColoring` for bounded-degree Borel
   graphs.
2. **Kechris–Solecki–Todorcevic stagewise recoloring (`SimpleGraph`)**:
   available neighbor colors `SimpleGraph.IsUnusedNeighborColor`,
   `SimpleGraph.unusedNeighborColorFinset`, and `SimpleGraph.minUnusedNeighborColor`, inductive
   stage recolorings `SimpleGraph.kstStageColoring`, and `SimpleGraph.kstColoring : X → Fin (d + 1)`
   proving that every Borel graph of degree at most `d` on a standard Borel space admits a Borel
   proper `(d + 1)`-coloring (including functional Borel `3`-coloring for injective self-maps).
3. **Canonical `PartialEquiv X X` Borel edge decomposition (`SimpleGraph`, `Descriptive`)**:
   least neighbor index `SimpleGraph.IsFirstNeighborIndex`, measurable domains and targets
   `SimpleGraph.borelEdgeDom` and `SimpleGraph.borelEdgeIm`, canonical identity-extended partial
   equivalences `SimpleGraph.borelEdgeBijection : Fin (d * d) → PartialEquiv X X` satisfying
   `G.IsBorelPartialBijection`, pairwise disjointness of directed and symmetrized graphs via
   `Set.graphOn`, full decomposition of `G.borelOrientation` and `G.adjSet`, and `[Nontrivial]`
   witnesses on `ℤ`.

## Main declarations

- `SimpleGraph.IsBorelProperColoring`, `SimpleGraph.isBorelProperColoring_iff`,
  `SimpleGraph.IsBorelProperColoring.toColoring`,
  `SimpleGraph.hasCountableBorelColoring_adj_iff_exists_isBorelProperColoring_nat`.
- `SimpleGraph.borelSepSet`, `SimpleGraph.FnBorelColoringPred`, `SimpleGraph.fnBorelColoring`,
  `SimpleGraph.functionalGraph`, `SimpleGraph.countableBorelColoring`,
  `SimpleGraph.IsBorelGraph.isBorelProperColoring_countableBorelColoring`.
- `SimpleGraph.IsUnusedNeighborColor`, `SimpleGraph.unusedNeighborColorFinset`,
  `SimpleGraph.minUnusedNeighborColor`, `SimpleGraph.kstStageColoring`, `SimpleGraph.kstColoring`,
  `SimpleGraph.IsBorelGraph.isBorelProperColoring_kstColoring`,
  `SimpleGraph.IsBorelGraph.exists_isBorelProperColoring_fin`,
  `SimpleGraph.exists_isBorelProperColoring_functionalGraph_fin_three`.
- `SimpleGraph.IsFirstNeighborIndex`, `SimpleGraph.borelEdgeDom`, `SimpleGraph.borelEdgeIm`,
  `SimpleGraph.borelEdgeBijection`,
  `SimpleGraph.IsBorelGraph.isBorelPartialBijection_borelEdgeBijection`,
  `SimpleGraph.disjoint_graphOn_graphOn_symm_borelEdgeBijection`,
  `SimpleGraph.pairwise_disjoint_borelEdgeBijection`,
  `SimpleGraph.iUnion_graphOn_borelEdgeBijection`,
  `SimpleGraph.iUnion_graphOn_union_symm_borelEdgeBijection`.
- `Descriptive.isBorelProperColoring_kstColoring_intSingleEdgeGraph`,
  `Descriptive.not_isBorelProperColoring_const_intSingleEdgeGraph`,
  `Descriptive.isBorelPartialBijection_borelEdgeBijection_intSingleEdgeGraph`,
  `Descriptive.exists_nontrivial_isBorelProperColoring`,
  `Descriptive.exists_nontrivial_borelEdgeDecomposition`.
-/

@[expose] public section

open Descriptive Function MeasureTheory Set

namespace PartialEquiv

variable {X : Type*}

/-- For any `φ : PartialEquiv X X`, `φ.target.graphOn φ.symm` coincides with
`Prod.swap '' (φ.source.graphOn φ) = {(φ x, x) | x ∈ φ.source}`. -/
lemma target_graphOn_symm (φ : PartialEquiv X X) :
    φ.target.graphOn φ.symm = Prod.swap '' (φ.source.graphOn φ) := by
  ext ⟨y, x⟩
  simp only [mem_graphOn, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨fun ⟨hy, hsymm⟩ ↦ ⟨x, y, ⟨?_, ?_⟩, rfl, rfl⟩, ?_⟩
  · rw [← hsymm]; exact φ.map_target hy
  · rw [← hsymm]; exact φ.right_inv hy
  · rintro ⟨x', y', ⟨hx', rfl⟩, rfl, rfl⟩
    exact ⟨φ.map_source hx', φ.left_inv hx'⟩

/-- Coordinate swap maps `φ.target.graphOn φ.symm` onto `φ.source.graphOn φ`. -/
@[simp, grind =]
lemma swap_image_target_graphOn_symm (φ : PartialEquiv X X) :
    Prod.swap '' (φ.target.graphOn φ.symm) = φ.source.graphOn φ := by
  rw [target_graphOn_symm, image_image]; simp
end PartialEquiv

namespace SimpleGraph
section BorelProperColoring

variable {X : Type*} [MeasurableSpace X]

/-- A map `c : X → α` into a measurable color space `α` is a **Borel proper coloring**
(`G.IsBorelProperColoring c`) of `G : SimpleGraph X` if `c` is measurable and assigns distinct
colors to adjacent vertices. -/
def IsBorelProperColoring (G : SimpleGraph X) {α : Type*} [MeasurableSpace α] (c : X → α) : Prop :=
  Measurable c ∧ ∀ ⦃x y : X⦄, G.Adj x y → c x ≠ c y

lemma isBorelProperColoring_def (G : SimpleGraph X) {α : Type*} [MeasurableSpace α] (c : X → α) :
    G.IsBorelProperColoring c = (Measurable c ∧ ∀ ⦃x y : X⦄, G.Adj x y → c x ≠ c y) := rfl

@[simp, grind =]
lemma isBorelProperColoring_iff {G : SimpleGraph X} {α : Type*} [MeasurableSpace α] {c : X → α} :
    G.IsBorelProperColoring c ↔ Measurable c ∧ ∀ ⦃x y : X⦄, G.Adj x y → c x ≠ c y := Iff.rfl

lemma IsBorelProperColoring.measurable {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    {c : X → α} (hc : G.IsBorelProperColoring c) : Measurable c := hc.1

lemma IsBorelProperColoring.ne_of_adj {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    {c : X → α} (hc : G.IsBorelProperColoring c) {x y : X} (hadj : G.Adj x y) : c x ≠ c y :=
  hc.2 hadj

/-- Canonical projection from `G.IsBorelProperColoring c` to Mathlib's `G.Coloring α`. -/
def IsBorelProperColoring.toColoring {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    {c : X → α} (hc : G.IsBorelProperColoring c) : G.Coloring α :=
  Coloring.mk c hc.ne_of_adj

@[simp, grind =]
lemma IsBorelProperColoring.coe_toColoring {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    {c : X → α} (hc : G.IsBorelProperColoring c) : (hc.toColoring : X → α) = c := rfl

/-- A vertex coloring `C : G.Coloring α` is Borel proper iff `(C : X → α)` is measurable. -/
lemma isBorelProperColoring_coe_iff {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    (C : G.Coloring α) : G.IsBorelProperColoring C ↔ Measurable C :=
  ⟨IsBorelProperColoring.measurable, fun h ↦ ⟨h, fun _ _ hadj ↦ C.valid hadj⟩⟩

/-- Antitonicity of `SimpleGraph.IsBorelProperColoring` in the graph order `G ≤ H`. -/
lemma IsBorelProperColoring.anti {G H : SimpleGraph X} (hle : G ≤ H) {α : Type*}
    [MeasurableSpace α] {c : X → α} (hc : H.IsBorelProperColoring c) :
    G.IsBorelProperColoring c :=
  ⟨hc.measurable, fun _ _ hadj ↦ hc.ne_of_adj (hle hadj)⟩

/-- Postcomposition of a Borel proper coloring with an injective measurable map. -/
lemma IsBorelProperColoring.comp_injective {G : SimpleGraph X} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {c : X → α} (hc : G.IsBorelProperColoring c) {f : α → β}
    (hf_meas : Measurable f) (hf_inj : Injective f) : G.IsBorelProperColoring (f ∘ c) :=
  ⟨hf_meas.comp hc.measurable, fun _ _ hadj heq ↦ hc.ne_of_adj hadj (hf_inj heq)⟩

/-- Every color class `c ⁻¹' {a}` into a `[MeasurableSingletonClass α]` space is measurable. -/
lemma IsBorelProperColoring.measurableSet_preimage_singleton {G : SimpleGraph X} {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {c : X → α} (hc : G.IsBorelProperColoring c)
    (a : α) : MeasurableSet (c ⁻¹' {a}) :=
  hc.measurable (measurableSet_singleton a)

/-- Every color class `c ⁻¹' {a}` of a Borel proper coloring is a `G.IsIndepSet`. -/
lemma IsBorelProperColoring.isIndepSet_preimage_singleton {G : SimpleGraph X} {α : Type*}
    [MeasurableSpace α] {c : X → α} (hc : G.IsBorelProperColoring c) (a : α) :
    G.IsIndepSet (c ⁻¹' {a}) :=
  fun _ hx _ hy _ hadj ↦ hc.ne_of_adj hadj (hx.trans hy.symm)

/-- A constant function into any measurable space is a Borel proper coloring of `⊥`. -/
lemma isBorelProperColoring_bot_const {α : Type*} [MeasurableSpace α] (a : α) :
    (⊥ : SimpleGraph X).IsBorelProperColoring (fun _ : X ↦ a) :=
  ⟨measurable_const, fun _ _ h ↦ False.elim h⟩

/-- Bridge to `SetRel.HasCountableBorelColoring` (`TauCeti.SetTheory.Descriptive.BorelColoring`). -/
theorem hasCountableBorelColoring_adj_iff_exists_isBorelProperColoring_nat {G : SimpleGraph X} :
    SetRel.HasCountableBorelColoring {p : X × X | G.Adj p.1 p.2} ↔
      ∃ c : X → ℕ, G.IsBorelProperColoring c :=
  SetRel.hasCountableBorelColoring_iff
end BorelProperColoring
section FunctionalAndCountableBorelColoring

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

variable (X) in
/-- The `n`-th canonical point-separating measurable subset of a standard Borel space `X`, decoding
`n : ℕ` as `Option (ℚ × Bool)` and pulling back rational half-lines along
`MeasureTheory.embeddingReal X`. -/
noncomputable def borelSepSet (n : ℕ) : Set X :=
  match (Encodable.decode n : Option (ℚ × Bool)) with
  | some (q, true) => {x : X | embeddingReal X x < (q : ℝ)}
  | some (q, false) => {x : X | ¬ embeddingReal X x < (q : ℝ)}
  | none => ∅

lemma borelSepSet_def (n : ℕ) :
    borelSepSet X n =
      match (Encodable.decode n : Option (ℚ × Bool)) with
      | some (q, true) => {x : X | embeddingReal X x < (q : ℝ)}
      | some (q, false) => {x : X | ¬ embeddingReal X x < (q : ℝ)}
      | none => ∅ := rfl

lemma measurableSet_borelSepSet (n : ℕ) : MeasurableSet (borelSepSet X n) := by
  rw [borelSepSet_def]
  cases (Encodable.decode n : Option (ℚ × Bool)) with
  | none => exact MeasurableSet.empty
  | some p =>
    rcases p with ⟨q, _ | _⟩
    · exact (measurableSet_lt (measurable_embeddingReal X) measurable_const).compl
    · exact measurableSet_lt (measurable_embeddingReal X) measurable_const

/-- Any two distinct points `x ≠ y` in `X` are separated by `borelSepSet X n` for some `n : ℕ`. -/
lemma exists_borelSepSet_mem_and_notMem {x y : X} (hne : x ≠ y) :
    ∃ n : ℕ, x ∈ borelSepSet X n ∧ y ∉ borelSepSet X n := by
  rcases borelLT_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn (borelLT_iff.mp hlt)
    exact ⟨Encodable.encode (q, true), by simp [borelSepSet_def, hxq],
      by simp [borelSepSet_def, le_of_lt hqy]⟩
  · exact False.elim (hne rfl)
  · obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn (borelLT_iff.mp hgt)
    exact ⟨Encodable.encode (q, false), by simp [borelSepSet_def, le_of_lt hqx],
      by simp [borelSepSet_def, hyq]⟩

/-- Separating predicate for `f : X → X`: `0` records `f x = x`, and `m + 1` records
`x ∈ borelSepSet X m ∧ f x ∉ borelSepSet X m`. -/
def FnBorelColoringPred (f : X → X) (x : X) : ℕ → Prop
  | 0 => f x = x
  | m + 1 => x ∈ borelSepSet X m ∧ f x ∉ borelSepSet X m

@[simp, grind =]
lemma fnBorelColoringPred_zero (f : X → X) (x : X) : FnBorelColoringPred f x 0 ↔ f x = x := Iff.rfl

@[simp, grind =]
lemma fnBorelColoringPred_succ (f : X → X) (x : X) (m : ℕ) :
    FnBorelColoringPred f x (m + 1) ↔ x ∈ borelSepSet X m ∧ f x ∉ borelSepSet X m := Iff.rfl

lemma exists_fnBorelColoringPred (f : X → X) (x : X) : ∃ n : ℕ, FnBorelColoringPred f x n := by
  by_cases h : f x = x
  · exact ⟨0, h⟩
  · obtain ⟨m, hm⟩ := exists_borelSepSet_mem_and_notMem (Ne.symm h); exact ⟨m + 1, hm⟩

/-- For measurable `f : X → X`, `{x : X | FnBorelColoringPred f x n}` is measurable. -/
lemma measurableSet_fnBorelColoringPred {f : X → X} (hf : Measurable f) (n : ℕ) :
    MeasurableSet {x : X | FnBorelColoringPred f x n} := by
  cases n with
  | zero => exact hf.measurableSet_eq_of_standardBorel measurable_id
  | succ m =>
    change MeasurableSet ({x : X | x ∈ borelSepSet X m ∧ f x ∉ borelSepSet X m})
    rw [Set.ofPred_and]
    exact (measurableSet_borelSepSet m).inter (hf (measurableSet_borelSepSet m).compl)

/-- Canonical countable Borel coloring `fnBorelColoring f : X → ℕ` of the functional graph of
`f : X → X` on a standard Borel space `X`. -/
noncomputable def fnBorelColoring (f : X → X) (x : X) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_fnBorelColoringPred f x)

lemma fnBorelColoring_def (f : X → X) (x : X) :
    fnBorelColoring f x = @Nat.find _ (Classical.decPred _) (exists_fnBorelColoringPred f x) := rfl

lemma fnBorelColoring_spec (f : X → X) (x : X) :
    FnBorelColoringPred f x (fnBorelColoring f x) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_fnBorelColoringPred f x)

@[simp, grind =]
lemma fnBorelColoring_eq_zero_iff {f : X → X} {x : X} : fnBorelColoring f x = 0 ↔ f x = x := by
  classical rw [fnBorelColoring_def, Nat.find_eq_zero, fnBorelColoringPred_zero]

/-- If `f : X → X` is measurable on `X`, then `fnBorelColoring f : X → ℕ` is measurable. -/
theorem measurable_fnBorelColoring {f : X → X} (hf : Measurable f) :
    Measurable (fnBorelColoring f) := by
  classical
  refine measurable_to_countable' fun n ↦ ?_
  have heq : fnBorelColoring f ⁻¹' {n} =
      {x : X | FnBorelColoringPred f x n} \ ⋃ k < n, {x : X | FnBorelColoringPred f x k} := by
    ext x; simp [fnBorelColoring_def, Nat.find_eq_iff]
  rw [heq]
  exact (measurableSet_fnBorelColoringPred hf n).diff
    (MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_fnBorelColoringPred hf k)

/-- For any `f : X → X` and `f x ≠ x`, `fnBorelColoring f x ≠ fnBorelColoring f (f x)`. -/
theorem fnBorelColoring_ne_of_ne (f : X → X) {x : X} (hne : f x ≠ x) :
    fnBorelColoring f x ≠ fnBorelColoring f (f x) := by
  have hx := fnBorelColoring_spec f x
  have hfx := fnBorelColoring_spec f (f x)
  intro heq; rw [← heq] at hfx
  cases h : fnBorelColoring f x with
  | zero => rw [h] at hx; exact hne hx
  | succ m => rw [h] at hx hfx; exact hx.2 hfx.1

/-- Symmetrized loop-free **functional graph** (`SimpleGraph.functionalGraph f`) of `f : Y → Y`, in
which distinct vertices `x ≠ y` are adjacent iff `f x = y ∨ f y = x`. -/
def functionalGraph {Y : Type*} (f : Y → Y) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma functionalGraph_def {Y : Type*} (f : Y → Y) (x y : Y) :
    (functionalGraph f).Adj x y = (x ≠ y ∧ (f x = y ∨ f y = x)) := rfl

@[simp, grind =]
lemma functionalGraph_adj {Y : Type*} {f : Y → Y} {x y : Y} :
    (functionalGraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := Iff.rfl

/-- For measurable `f : X → X` on `X`, `functionalGraph f` is a Borel graph. -/
theorem isBorelGraph_functionalGraph {f : X → X} (hf : Measurable f) :
    (functionalGraph f).IsBorelGraph := by
  rw [isBorelGraph_iff]
  have heq : {p : X × X | (functionalGraph f).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩ ({p : X × X | f p.1 = p.2} ∪ {p : X × X | f p.2 = p.1}) := by
    ext p; simp [functionalGraph_adj]
  rw [heq]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter
    (((hf.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd).union
      ((hf.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst))

/-- For measurable `f : X → X`, `fnBorelColoring f` Borel properly colors `functionalGraph f`. -/
theorem isBorelProperColoring_fnBorelColoring {f : X → X} (hf : Measurable f) :
    (functionalGraph f).IsBorelProperColoring (fnBorelColoring f) := by
  refine ⟨measurable_fnBorelColoring hf, fun x y ⟨hne, hor⟩ ↦ ?_⟩
  rcases hor with rfl | rfl
  · exact fnBorelColoring_ne_of_ne f hne.symm
  · exact (fnBorelColoring_ne_of_ne f hne).symm

/-- For injective `f : Y → Y`, `functionalGraph f` has bounded degree `2`. -/
lemma hasBoundedDegree_two_functionalGraph_of_injective {Y : Type*} {f : Y → Y}
    (hf_inj : Injective f) : (functionalGraph f).HasBoundedDegree 2 := by
  classical
  rw [hasBoundedDegree_iff_finite_ncard_le]
  intro x
  by_cases hex : ∃ z : Y, f z = x
  · obtain ⟨z, hz⟩ := hex
    have hsub : (functionalGraph f).neighborSet x ⊆ ({f x, z} : Set Y) := by
      rintro y ⟨_, rfl | hfy⟩
      · exact mem_insert (f x) {z}
      · exact mem_insert_of_mem (f x) (mem_singleton_iff.mpr (hf_inj (hfy.trans hz.symm)))
    have hfin : ({f x, z} : Set Y).Finite := (finite_singleton z).insert (f x)
    exact ⟨hfin.subset hsub,
      (ncard_le_ncard hsub hfin).trans ((ncard_insert_le _ _).trans (by simp))⟩
  · have hsub : (functionalGraph f).neighborSet x ⊆ ({f x} : Set Y) := by
      rintro y ⟨_, rfl | hfy⟩
      · exact mem_singleton (f x)
      · exact False.elim (hex ⟨y, hfy⟩)
    exact ⟨(finite_singleton (f x)).subset hsub,
      (ncard_le_ncard hsub (finite_singleton _)).trans (by simp)⟩

/-- Canonical injection from `Fin m → ℕ` into `ℕ`. -/
noncomputable def finNatEncode (m : ℕ) : (Fin m → ℕ) → ℕ :=
  ((countable_iff_exists_injective (Fin m → ℕ)).mp inferInstance).choose

lemma injective_finNatEncode (m : ℕ) : Injective (finNatEncode m) :=
  ((countable_iff_exists_injective (Fin m → ℕ)).mp inferInstance).choose_spec

/-- Canonical countable Borel proper coloring `G.countableBorelColoring d : X → ℕ` of a Borel graph
`G` of degree at most `d` on a nonempty standard Borel space `X`. -/
noncomputable def countableBorelColoring [Nonempty X] (G : SimpleGraph X) (d : ℕ) (x : X) : ℕ :=
  finNatEncode (d + 1) (fun i : Fin (d + 1) ↦ fnBorelColoring (G.borelBallOneFn d i) x)

lemma countableBorelColoring_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (x : X) :
    G.countableBorelColoring d x =
      finNatEncode (d + 1) (fun i : Fin (d + 1) ↦ fnBorelColoring (G.borelBallOneFn d i) x) := rfl

/-- If `G` is a Borel graph of bounded degree `d` on a nonempty standard Borel space `X`, then
`G.countableBorelColoring d : X → ℕ` is a Borel proper coloring of `G`. -/
theorem IsBorelGraph.isBorelProperColoring_countableBorelColoring [Nonempty X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) :
    G.IsBorelProperColoring (G.countableBorelColoring d) := by
  have hd_enc : ∀ x : X, (G.neighborSet x).encard ≤ d := hd.encard_neighborSet_le
  refine ⟨(measurable_of_countable _).comp (Measurable.of_eval fun i ↦
    measurable_fnBorelColoring (hG.measurable_borelBallOneFn hd_enc i)), ?_⟩
  intro x y hadj heq
  have hmem : y ∈ insert x (G.neighborSet x) := mem_insert_of_mem x hadj
  rw [← range_borelBallOneFn_eq_insert_neighborSet hd_enc x] at hmem
  rcases hmem with ⟨i, rfl⟩
  have hne : G.borelBallOneFn d i x ≠ x := (G.ne_of_adj hadj).symm
  exact fnBorelColoring_ne_of_ne (G.borelBallOneFn d i) hne
    (congr_fun (injective_finNatEncode (d + 1) heq) i)
end FunctionalAndCountableBorelColoring
section KSTColoring

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Predicate stating that color `a : Fin (d + 1)` is unused by `g` on all neighbors of `x` of
strictly smaller `c₀`-color than `x`. -/
def IsUnusedNeighborColor [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) (a : Fin (d + 1)) : Prop :=
  ∀ i : Fin (d + 1), G.Adj x (G.borelBallOneFn d i x) →
    c₀ (G.borelBallOneFn d i x) < c₀ x → g (G.borelBallOneFn d i x) ≠ a

lemma isUnusedNeighborColor_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) (a : Fin (d + 1)) :
    G.IsUnusedNeighborColor d c₀ g x a =
      ∀ i : Fin (d + 1), G.Adj x (G.borelBallOneFn d i x) →
        c₀ (G.borelBallOneFn d i x) < c₀ x → g (G.borelBallOneFn d i x) ≠ a := rfl

@[simp, grind =]
lemma isUnusedNeighborColor_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ} {c₀ : X → ℕ}
    {g : X → Fin (d + 1)} {x : X} {a : Fin (d + 1)} :
    G.IsUnusedNeighborColor d c₀ g x a ↔
      ∀ i : Fin (d + 1), G.Adj x (G.borelBallOneFn d i x) →
        c₀ (G.borelBallOneFn d i x) < c₀ x → g (G.borelBallOneFn d i x) ≠ a := Iff.rfl

lemma measurableSet_isUnusedNeighborColor [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) {c₀ : X → ℕ} (hc₀ : Measurable c₀)
    {g : X → Fin (d + 1)} (hg : Measurable g) (a : Fin (d + 1)) :
    MeasurableSet {x : X | G.IsUnusedNeighborColor d c₀ g x a} := by
  have heq : {x : X | G.IsUnusedNeighborColor d c₀ g x a} =
      ⋂ i : Fin (d + 1),
        ({x : X | G.Adj x (G.borelBallOneFn d i x)} ∩
          {x : X | c₀ (G.borelBallOneFn d i x) < c₀ x} ∩
          {x : X | g (G.borelBallOneFn d i x) = a})ᶜ := by
    ext x
    simp only [isUnusedNeighborColor_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff,
      mem_inter_iff, not_and, and_imp, ne_eq]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.compl ?_
  have hfi : Measurable (G.borelBallOneFn d i) :=
    hG.measurable_borelBallOneFn hd.encard_neighborSet_le i
  exact ((measurable_id.prodMk hfi hG.measurableSet_adj).inter
    (measurableSet_lt (hc₀.comp hfi) hc₀)).inter ((hg.comp hfi) (measurableSet_singleton a))

/-- The `Finset (Fin (d + 1))` of colors unused by `g` on lower-`c₀` neighbors of `x`. -/
noncomputable def unusedNeighborColorFinset [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) : Finset (Fin (d + 1)) :=
  @Finset.filter (Fin (d + 1)) (fun a ↦ G.IsUnusedNeighborColor d c₀ g x a)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma unusedNeighborColorFinset_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) :
    G.unusedNeighborColorFinset d c₀ g x =
      @Finset.filter (Fin (d + 1)) (fun a ↦ G.IsUnusedNeighborColor d c₀ g x a)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
lemma mem_unusedNeighborColorFinset [Nonempty X] {G : SimpleGraph X} {d : ℕ} {c₀ : X → ℕ}
    {g : X → Fin (d + 1)} {x : X} {a : Fin (d + 1)} :
    a ∈ G.unusedNeighborColorFinset d c₀ g x ↔ G.IsUnusedNeighborColor d c₀ g x a := by
  classical simp [unusedNeighborColorFinset_def]

/-- When `G.HasBoundedDegree d`, `G.unusedNeighborColorFinset d c₀ g x` is nonempty. -/
lemma nonempty_unusedNeighborColorFinset [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    (hd : G.HasBoundedDegree d) (c₀ : X → ℕ) (g : X → Fin (d + 1)) (x : X) :
    (G.unusedNeighborColorFinset d c₀ g x).Nonempty := by
  classical
  have hfin : (G.neighborSet x).Finite := hd.finite_neighborSet x
  have hsub : (G.unusedNeighborColorFinset d c₀ g x)ᶜ ⊆ hfin.toFinset.image g := by
    intro a ha
    rw [Finset.mem_compl, mem_unusedNeighborColorFinset, isUnusedNeighborColor_iff] at ha
    push Not at ha
    rcases ha with ⟨i, hadj, _, rfl⟩
    exact Finset.mem_image.mpr ⟨G.borelBallOneFn d i x, hfin.mem_toFinset.mpr hadj, rfl⟩
  have hcard : ((G.unusedNeighborColorFinset d c₀ g x)ᶜ).card <
      (Finset.univ : Finset (Fin (d + 1))).card := by
    have h1 := Finset.card_le_card hsub
    have h2 : (hfin.toFinset.image g).card ≤ hfin.toFinset.card := Finset.card_image_le
    have h3 : hfin.toFinset.card ≤ d := by
      rw [← ENat.natCast_le_natCast, ← hfin.encard_eq_coe_toFinset_card]
      exact hd.encard_neighborSet_le x
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  refine Finset.nonempty_of_ne_empty fun hemp ↦ (ne_of_lt hcard) ?_
  rw [hemp, Finset.compl_empty]

/-- Least available color in `Fin (d + 1)` unused by `g` on lower-`c₀` neighbors of `x`. -/
noncomputable def minUnusedNeighborColor [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) : Fin (d + 1) :=
  @dite _ (G.unusedNeighborColorFinset d c₀ g x).Nonempty (Classical.propDecidable _)
    (fun h ↦ (G.unusedNeighborColorFinset d c₀ g x).min' h) (fun _ ↦ 0)

lemma minUnusedNeighborColor_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (g : X → Fin (d + 1)) (x : X) :
    G.minUnusedNeighborColor d c₀ g x =
      @dite _ (G.unusedNeighborColorFinset d c₀ g x).Nonempty (Classical.propDecidable _)
        (fun h ↦ (G.unusedNeighborColorFinset d c₀ g x).min' h) (fun _ ↦ 0) := rfl

lemma isUnusedNeighborColor_minUnusedNeighborColor [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    (hd : G.HasBoundedDegree d) (c₀ : X → ℕ) (g : X → Fin (d + 1)) (x : X) :
    G.IsUnusedNeighborColor d c₀ g x (G.minUnusedNeighborColor d c₀ g x) := by
  have hne := nonempty_unusedNeighborColorFinset hd c₀ g x
  rw [← mem_unusedNeighborColorFinset, minUnusedNeighborColor_def,
    dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.min'_mem _ hne

lemma measurable_minUnusedNeighborColor [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) {c₀ : X → ℕ} (hc₀ : Measurable c₀)
    {g : X → Fin (d + 1)} (hg : Measurable g) :
    Measurable (G.minUnusedNeighborColor d c₀ g) := by
  refine measurable_to_countable' fun a ↦ ?_
  have heq : G.minUnusedNeighborColor d c₀ g ⁻¹' {a} =
      {x : X | G.IsUnusedNeighborColor d c₀ g x a} ∩
        ⋂ (b : Fin (d + 1)) (_ : b < a), {x : X | G.IsUnusedNeighborColor d c₀ g x b}ᶜ := by
    ext x
    have hne := nonempty_unusedNeighborColorFinset hd c₀ g x
    simp only [mem_preimage, mem_singleton_iff, minUnusedNeighborColor_def,
      dite_eq_left_of_eq_true (eq_true hne), mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_compl_iff, ← mem_unusedNeighborColorFinset]
    exact ⟨fun h ↦ h ▸ ⟨Finset.min'_mem _ hne,
        fun b hb hmem ↦ not_le_of_gt hb (Finset.min'_le _ b hmem)⟩,
      fun ⟨ha, hlt⟩ ↦ le_antisymm (Finset.min'_le _ a ha)
        (not_lt.mp fun hgt ↦ hlt _ hgt (Finset.min'_mem _ hne))⟩
  rw [heq]
  exact (measurableSet_isUnusedNeighborColor hG hd hc₀ hg a).inter
    (MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_isUnusedNeighborColor hG hd hc₀ hg b).compl)

/-- Stage-`n` KST greedy recoloring `X → Fin (d + 1)` along `c₀ : X → ℕ`. -/
noncomputable def kstStageColoring [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ) :
    ℕ → X → Fin (d + 1)
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦
      if c₀ x = n then G.minUnusedNeighborColor d c₀ (G.kstStageColoring d c₀ n) x
      else G.kstStageColoring d c₀ n x

@[simp, grind =]
lemma kstStageColoring_zero [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ) (x : X) :
    G.kstStageColoring d c₀ 0 x = 0 := rfl

@[simp, grind =]
lemma kstStageColoring_succ [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ) (n : ℕ) (x : X) :
    G.kstStageColoring d c₀ (n + 1) x =
      if c₀ x = n then G.minUnusedNeighborColor d c₀ (G.kstStageColoring d c₀ n) x
      else G.kstStageColoring d c₀ n x := rfl

/-- Every stage `G.kstStageColoring d c₀ n` is measurable. -/
theorem measurable_kstStageColoring [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : G.HasBoundedDegree d) {c₀ : X → ℕ} (hc₀ : Measurable c₀) (n : ℕ) :
    Measurable (G.kstStageColoring d c₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (hc₀ (measurableSet_singleton n))
      (measurable_minUnusedNeighborColor hG hd hc₀ ih) ih

/-- Stabilization of `kstStageColoring` once `c₀ x < m ≤ n`. -/
theorem kstStageColoring_eq_of_lt [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ) {x : X}
    {m n : ℕ} (hx : c₀ x < m) (hmn : m ≤ n) :
    G.kstStageColoring d c₀ n x = G.kstStageColoring d c₀ m x := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · have hne : c₀ x ≠ n := ne_of_lt (lt_of_lt_of_le hx hle)
      simp only [kstStageColoring_succ, hne, ↓reduceIte, ih hle]
    · rfl

lemma kstStageColoring_succ_apply_self [Nonempty X] (G : SimpleGraph X) (d : ℕ) (c₀ : X → ℕ)
    (x : X) :
    G.kstStageColoring d c₀ (c₀ x + 1) x =
      G.minUnusedNeighborColor d c₀ (G.kstStageColoring d c₀ (c₀ x)) x := by simp

/-- **Kechris–Solecki–Todorcevic Borel `(d + 1)`-coloring** (`G.kstColoring d : X → Fin (d + 1)`).
-/
noncomputable def kstColoring (G : SimpleGraph X) (d : ℕ) (x : X) : Fin (d + 1) :=
  have : Nonempty X := ⟨x⟩
  G.kstStageColoring d (G.countableBorelColoring d) (G.countableBorelColoring d x + 1) x

lemma kstColoring_def (G : SimpleGraph X) (d : ℕ) (x : X) :
    G.kstColoring d x =
      @kstStageColoring X _ _ ⟨x⟩ G d (@countableBorelColoring X _ _ ⟨x⟩ G d)
        (@countableBorelColoring X _ _ ⟨x⟩ G d x + 1) x := rfl

lemma kstColoring_apply [Nonempty X] (G : SimpleGraph X) (d : ℕ) (x : X) :
    G.kstColoring d x =
      G.kstStageColoring d (G.countableBorelColoring d) (G.countableBorelColoring d x + 1) x := rfl

/-- **Kechris–Solecki–Todorcevic theorem**: if `G : SimpleGraph X` is a Borel graph of bounded
degree `d` on a standard Borel space `X`, then `G.kstColoring d : X → Fin (d + 1)` is a Borel proper
`(d + 1)`-coloring of `G`. -/
theorem IsBorelGraph.isBorelProperColoring_kstColoring {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) :
    G.IsBorelProperColoring (G.kstColoring d) := by
  by_cases hne : Nonempty X
  · let c₀ := G.countableBorelColoring d
    have hc₀ : G.IsBorelProperColoring c₀ := hG.isBorelProperColoring_countableBorelColoring hd
    refine ⟨?_, ?_⟩
    · refine measurable_to_countable' fun a ↦ ?_
      have heq : G.kstColoring d ⁻¹' {a} =
          ⋃ n : ℕ, {x : X | c₀ x = n} ∩ {x : X | G.kstStageColoring d c₀ (n + 1) x = a} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, kstColoring_apply, mem_iUnion,
          mem_inter_iff, mem_ofPred_eq, c₀]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun n ↦ (hc₀.measurable (measurableSet_singleton n)).inter ?_
      exact (measurable_kstStageColoring hG hd hc₀.measurable (n + 1)) (measurableSet_singleton a)
    · have hne_lt : ∀ {x y : X}, G.Adj x y → c₀ y < c₀ x →
          G.kstColoring d x ≠ G.kstColoring d y := by
        intro x y hadj hlt heq
        have hmem : y ∈ insert x (G.neighborSet x) := mem_insert_of_mem x hadj
        rw [← range_borelBallOneFn_eq_insert_neighborSet hd.encard_neighborSet_le x] at hmem
        rcases hmem with ⟨i, rfl⟩
        have hunused := isUnusedNeighborColor_minUnusedNeighborColor hd c₀
          (G.kstStageColoring d c₀ (c₀ x)) x i hadj hlt
        rw [← kstStageColoring_succ_apply_self, ← kstColoring_apply] at hunused
        have hstab : G.kstStageColoring d c₀ (c₀ x) (G.borelBallOneFn d i x) =
            G.kstColoring d (G.borelBallOneFn d i x) := by
          rw [kstColoring_apply]
          exact kstStageColoring_eq_of_lt G d c₀ (Nat.lt_succ_self _) hlt
        rw [hstab] at hunused
        exact hunused heq.symm
      intro x y hadj
      rcases lt_trichotomy (c₀ x) (c₀ y) with hlt | heq | hgt
      · exact (hne_lt hadj.symm hlt).symm
      · exact False.elim (hc₀.ne_of_adj hadj heq)
      · exact hne_lt hadj hgt
  · refine ⟨fun _ _ ↦ ?_, fun x ↦ False.elim (hne ⟨x⟩)⟩
    convert MeasurableSet.empty; ext x; exact False.elim (hne ⟨x⟩)

/-- Existential form of the **Kechris–Solecki–Todorcevic theorem**: every Borel graph `G` of bounded
degree `d` on a standard Borel space `X` admits a Borel proper coloring `c : X → Fin (d + 1)`. -/
theorem IsBorelGraph.exists_isBorelProperColoring_fin {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) : ∃ c : X → Fin (d + 1), G.IsBorelProperColoring c :=
  ⟨G.kstColoring d, hG.isBorelProperColoring_kstColoring hd⟩

/-- Bundled `SimpleGraph.Coloring` form of the Kechris–Solecki–Todorcevic theorem. -/
theorem IsBorelGraph.exists_measurable_coloring_fin {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) : ∃ C : G.Coloring (Fin (d + 1)), Measurable C :=
  let hc := hG.isBorelProperColoring_kstColoring hd; ⟨hc.toColoring, hc.measurable⟩

/-- Functional Borel `3`-coloring for injective measurable self-maps on standard Borel spaces. -/
theorem exists_isBorelProperColoring_functionalGraph_fin_three {f : X → X} (hf : Measurable f)
    (hf_inj : Injective f) : ∃ c : X → Fin 3, (functionalGraph f).IsBorelProperColoring c :=
  (isBorelGraph_functionalGraph hf).exists_isBorelProperColoring_fin
    (hasBoundedDegree_two_functionalGraph_of_injective hf_inj)
end KSTColoring
section BorelEdgeDecomposition

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Predicate stating that `i : Fin d` is the least index in `Fin d` at which
`G.borelNeighborFn d i x = y`. -/
def IsFirstNeighborIndex [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin d) (x y : X) : Prop :=
  G.borelNeighborFn d i x = y ∧ ∀ i' : Fin d, i' < i → G.borelNeighborFn d i' x ≠ y

lemma isFirstNeighborIndex_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin d) (x y : X) :
    G.IsFirstNeighborIndex d i x y =
      (G.borelNeighborFn d i x = y ∧ ∀ i' : Fin d, i' < i → G.borelNeighborFn d i' x ≠ y) := rfl

@[simp, grind =]
lemma isFirstNeighborIndex_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ} {i : Fin d} {x y : X} :
    G.IsFirstNeighborIndex d i x y ↔
      G.borelNeighborFn d i x = y ∧ ∀ i' : Fin d, i' < i → G.borelNeighborFn d i' x ≠ y := Iff.rfl

lemma isFirstNeighborIndex_unique [Nonempty X] {G : SimpleGraph X} {d : ℕ} {i₁ i₂ : Fin d}
    {x y : X} (h₁ : G.IsFirstNeighborIndex d i₁ x y) (h₂ : G.IsFirstNeighborIndex d i₂ x y) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 i₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 i₂ hgt h₂.1)

lemma exists_isFirstNeighborIndex_of_adj [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    (hd : G.HasBoundedDegree d) {x y : X} (hadj : G.Adj x y) :
    ∃ i : Fin d, G.IsFirstNeighborIndex d i x y := by
  classical
  have hy : y ∈ range (fun i : Fin d ↦ G.borelNeighborFn d i x) := by
    rw [range_borelNeighborFn_eq_neighborSet hd.encard_neighborSet_le ⟨y, hadj⟩]; exact hadj
  rcases hy with ⟨i₀, hi₀⟩
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ G.borelNeighborFn d i x = y
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
    fun i' hlt heq ↦
      not_le_of_gt hlt (Finset.min'_le S i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))⟩

lemma measurableSet_isFirstNeighborIndex [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : G.HasBoundedDegree d) (i : Fin d) {f g : X → X}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : X | G.IsFirstNeighborIndex d i (f x) (g x)} := by
  have hdeg := hd.encard_neighborSet_le
  have heq : {x : X | G.IsFirstNeighborIndex d i (f x) (g x)} =
      {x : X | G.borelNeighborFn d i (f x) = g x} ∩
        ⋂ (i' : Fin d) (_ : i' < i), {x : X | G.borelNeighborFn d i' (f x) = g x}ᶜ := by ext x; simp
  rw [heq]
  exact (((hG.measurable_borelNeighborFn hdeg i).comp hf).measurableSet_eq_of_standardBorel
    hg).inter (MeasurableSet.iInter fun i' ↦ MeasurableSet.iInter fun _ ↦
      (((hG.measurable_borelNeighborFn hdeg i').comp hf).measurableSet_eq_of_standardBorel
        hg).compl)

/-- Source domain `G.borelEdgeDom d i j` of the `(i, j)`-th canonical Borel edge partial bijection.
-/
def borelEdgeDom [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) : Set X :=
  {x : X | G.Adj x (G.borelNeighborFn d i x) ∧ BorelLT x (G.borelNeighborFn d i x) ∧
    G.IsFirstNeighborIndex d i x (G.borelNeighborFn d i x) ∧
    G.IsFirstNeighborIndex d j (G.borelNeighborFn d i x) x}

lemma borelEdgeDom_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) :
    G.borelEdgeDom d i j =
      {x : X | G.Adj x (G.borelNeighborFn d i x) ∧ BorelLT x (G.borelNeighborFn d i x) ∧
        G.IsFirstNeighborIndex d i x (G.borelNeighborFn d i x) ∧
        G.IsFirstNeighborIndex d j (G.borelNeighborFn d i x) x} := rfl

@[simp, grind =]
lemma mem_borelEdgeDom_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ} {i j : Fin d} {x : X} :
    x ∈ G.borelEdgeDom d i j ↔
      G.Adj x (G.borelNeighborFn d i x) ∧ BorelLT x (G.borelNeighborFn d i x) ∧
        G.IsFirstNeighborIndex d i x (G.borelNeighborFn d i x) ∧
        G.IsFirstNeighborIndex d j (G.borelNeighborFn d i x) x := Iff.rfl

/-- Target image `G.borelEdgeIm d i j` of the `(i, j)`-th canonical Borel edge partial bijection. -/
def borelEdgeIm [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) : Set X :=
  {y : X | G.Adj (G.borelNeighborFn d j y) y ∧ BorelLT (G.borelNeighborFn d j y) y ∧
    G.IsFirstNeighborIndex d i (G.borelNeighborFn d j y) y ∧
    G.IsFirstNeighborIndex d j y (G.borelNeighborFn d j y)}

lemma borelEdgeIm_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) :
    G.borelEdgeIm d i j =
      {y : X | G.Adj (G.borelNeighborFn d j y) y ∧ BorelLT (G.borelNeighborFn d j y) y ∧
        G.IsFirstNeighborIndex d i (G.borelNeighborFn d j y) y ∧
        G.IsFirstNeighborIndex d j y (G.borelNeighborFn d j y)} := rfl

@[simp, grind =]
lemma mem_borelEdgeIm_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ} {i j : Fin d} {y : X} :
    y ∈ G.borelEdgeIm d i j ↔
      G.Adj (G.borelNeighborFn d j y) y ∧ BorelLT (G.borelNeighborFn d j y) y ∧
        G.IsFirstNeighborIndex d i (G.borelNeighborFn d j y) y ∧
        G.IsFirstNeighborIndex d j y (G.borelNeighborFn d j y) := Iff.rfl

theorem IsBorelGraph.measurableSet_borelEdgeDom [Nonempty X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) (i j : Fin d) :
    MeasurableSet (G.borelEdgeDom d i j) := by
  have hfi : Measurable (G.borelNeighborFn d i) :=
    hG.measurable_borelNeighborFn hd.encard_neighborSet_le i
  rw [borelEdgeDom_def, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (measurable_id.prodMk hfi hG.measurableSet_adj).inter
    ((Measurable.measurableSet_borelLT measurable_id hfi).inter
      ((measurableSet_isFirstNeighborIndex hG hd i measurable_id hfi).inter
        (measurableSet_isFirstNeighborIndex hG hd j hfi measurable_id)))

theorem IsBorelGraph.measurableSet_borelEdgeIm [Nonempty X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) (i j : Fin d) :
    MeasurableSet (G.borelEdgeIm d i j) := by
  have hfj : Measurable (G.borelNeighborFn d j) :=
    hG.measurable_borelNeighborFn hd.encard_neighborSet_le j
  rw [borelEdgeIm_def, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (hfj.prodMk measurable_id hG.measurableSet_adj).inter
    ((Measurable.measurableSet_borelLT hfj measurable_id).inter
      ((measurableSet_isFirstNeighborIndex hG hd i hfj measurable_id).inter
        (measurableSet_isFirstNeighborIndex hG hd j measurable_id hfj)))

private lemma mapsTo_borelEdgeDom [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) :
    MapsTo (G.borelNeighborFn d i) (G.borelEdgeDom d i j) (G.borelEdgeIm d i j) := by
  rintro x ⟨hadj, hlt, hi, hj⟩
  have hji : G.borelNeighborFn d j (G.borelNeighborFn d i x) = x := hj.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hji] <;> assumption

private lemma mapsTo_borelEdgeIm [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i j : Fin d) :
    MapsTo (G.borelNeighborFn d j) (G.borelEdgeIm d i j) (G.borelEdgeDom d i j) := by
  rintro y ⟨hadj, hlt, hi, hj⟩
  have hij : G.borelNeighborFn d i (G.borelNeighborFn d j y) = y := hi.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hij] <;> assumption

/-- The `(i, j)`-th canonical Borel partial bijection `G.borelEdgeBijectionPair d i j` on a nonempty
standard Borel space `X`, extending `G.borelNeighborFn d i` and `G.borelNeighborFn d j` by the
identity map outside `G.borelEdgeDom d i j` and `G.borelEdgeIm d i j`. -/
noncomputable def borelEdgeBijectionPair [Nonempty X] (G : SimpleGraph X) (d : ℕ)
    (i j : Fin d) : PartialEquiv X X where
  toFun x := @ite _ (x ∈ G.borelEdgeDom d i j) (Classical.propDecidable _)
    (G.borelNeighborFn d i x) x
  invFun y := @ite _ (y ∈ G.borelEdgeIm d i j) (Classical.propDecidable _)
    (G.borelNeighborFn d j y) y
  source := G.borelEdgeDom d i j
  target := G.borelEdgeIm d i j
  map_source' x hx := by
    classical simpa [hx] using mapsTo_borelEdgeDom G d i j hx
  map_target' y hy := by
    classical simpa [hy] using mapsTo_borelEdgeIm G d i j hy
  left_inv' x hx := by
    classical
    have hy : G.borelNeighborFn d i x ∈ G.borelEdgeIm d i j := mapsTo_borelEdgeDom G d i j hx
    simp only [hx, hy, ↓reduceIte]; exact hx.2.2.2.1
  right_inv' y hy := by
    classical
    have hx : G.borelNeighborFn d j y ∈ G.borelEdgeDom d i j := mapsTo_borelEdgeIm G d i j hy
    simp only [hy, hx, ↓reduceIte]; exact hy.2.2.1.1

/-- The `k`-th canonical Borel partial bijection `G.borelEdgeBijection d k : PartialEquiv X X`
(`k : Fin (d * d)`), extending `G.borelNeighborFn d i` on `G.borelEdgeDom d i j` and
`G.borelNeighborFn d j` on `G.borelEdgeIm d i j` by the identity map outside `source` and `target`.
-/
noncomputable def borelEdgeBijection (G : SimpleGraph X) (d : ℕ) (k : Fin (d * d)) :
    PartialEquiv X X :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun _ ↦ G.borelEdgeBijectionPair d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ ↦ PartialEquiv.ofSet ∅)

lemma borelEdgeBijection_eq_pair [Nonempty X] (G : SimpleGraph X) (d : ℕ) (k : Fin (d * d)) :
    G.borelEdgeBijection d k =
      G.borelEdgeBijectionPair d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  dite_eq_left (inferInstance : Nonempty X)

@[simp, grind =]
lemma source_borelEdgeBijection [Nonempty X] (G : SimpleGraph X) (d : ℕ) (k : Fin (d * d)) :
    (G.borelEdgeBijection d k).source =
      G.borelEdgeDom d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [borelEdgeBijection_eq_pair]; rfl

@[simp, grind =]
lemma target_borelEdgeBijection [Nonempty X] (G : SimpleGraph X) (d : ℕ) (k : Fin (d * d)) :
    (G.borelEdgeBijection d k).target =
      G.borelEdgeIm d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [borelEdgeBijection_eq_pair]; rfl

lemma borelEdgeBijection_apply_of_mem [Nonempty X] {G : SimpleGraph X} {d : ℕ} {k : Fin (d * d)}
    {x : X} (hx : x ∈ (G.borelEdgeBijection d k).source) :
    G.borelEdgeBijection d k x = G.borelNeighborFn d (finProdFinEquiv.symm k).1 x := by
  rw [source_borelEdgeBijection] at hx
  rw [borelEdgeBijection_eq_pair]
  exact ite_eq_left hx

lemma borelEdgeBijection_apply_of_notMem {G : SimpleGraph X} {d : ℕ} {k : Fin (d * d)} {x : X}
    (hx : x ∉ (G.borelEdgeBijection d k).source) :
    G.borelEdgeBijection d k x = x := by
  have : Nonempty X := ⟨x⟩
  rw [source_borelEdgeBijection] at hx
  rw [borelEdgeBijection_eq_pair]
  exact ite_eq_right hx

lemma borelEdgeBijection_symm_apply_of_mem [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    {k : Fin (d * d)} {y : X} (hy : y ∈ (G.borelEdgeBijection d k).target) :
    (G.borelEdgeBijection d k).symm y = G.borelNeighborFn d (finProdFinEquiv.symm k).2 y := by
  rw [target_borelEdgeBijection] at hy
  rw [borelEdgeBijection_eq_pair]
  exact ite_eq_left hy

lemma borelEdgeBijection_symm_apply_of_notMem {G : SimpleGraph X} {d : ℕ} {k : Fin (d * d)}
    {y : X} (hy : y ∉ (G.borelEdgeBijection d k).target) :
    (G.borelEdgeBijection d k).symm y = y := by
  have : Nonempty X := ⟨y⟩
  rw [target_borelEdgeBijection] at hy
  rw [borelEdgeBijection_eq_pair]
  exact ite_eq_right hy

/-- **Borel partial bijection theorem for `borelEdgeBijection`**: if `G : SimpleGraph X` is a Borel
graph of bounded degree `d` on a standard Borel space `X`, then each `G.borelEdgeBijection d k`
(`k : Fin (d * d)`) satisfies `G.IsBorelPartialBijection`. -/
theorem IsBorelGraph.isBorelPartialBijection_borelEdgeBijection {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) (k : Fin (d * d)) :
    G.IsBorelPartialBijection (G.borelEdgeBijection d k) := by
  classical
  rw [isBorelPartialBijection_iff]
  let p := finProdFinEquiv.symm k
  by_cases hne : Nonempty X
  · have hdom := hG.measurableSet_borelEdgeDom hd p.1 p.2
    have him := hG.measurableSet_borelEdgeIm hd p.1 p.2
    rw [borelEdgeBijection_eq_pair]
    refine ⟨hdom, him,
      Measurable.ite hdom
        (hG.measurable_borelNeighborFn hd.encard_neighborSet_le p.1) measurable_id,
      Measurable.ite him
        (hG.measurable_borelNeighborFn hd.encard_neighborSet_le p.2) measurable_id,
      fun x hx ↦ ?_⟩
    have hx' : x ∈ G.borelEdgeDom d p.1 p.2 := hx
    change G.Adj x (@ite _ (x ∈ G.borelEdgeDom d p.1 p.2) _ (G.borelNeighborFn d p.1 x) x)
    rw [ite_eq_left hx']; exact hx'.1
  · have hφ : G.borelEdgeBijection d k = PartialEquiv.ofSet ∅ := dite_eq_right hne
    rw [hφ]
    exact ⟨MeasurableSet.empty, MeasurableSet.empty, measurable_id, measurable_id,
      fun _ hx ↦ False.elim hx⟩

/-- Characterization of `(x, y)` in the forward graph
`(G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k)`. -/
lemma mem_graphOn_borelEdgeBijection_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    {k : Fin (d * d)} {x y : X} :
    (x, y) ∈ (G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k) ↔
      G.Adj x y ∧ BorelLT x y ∧
        G.IsFirstNeighborIndex d (finProdFinEquiv.symm k).1 x y ∧
        G.IsFirstNeighborIndex d (finProdFinEquiv.symm k).2 y x := by
  rw [mem_graphOn]
  refine ⟨fun ⟨hx, hfy⟩ ↦ ?_, fun ⟨hadj, hlt, hi, hj⟩ ↦ ?_⟩
  · rw [borelEdgeBijection_apply_of_mem hx] at hfy
    rw [source_borelEdgeBijection, mem_borelEdgeDom_iff, hfy] at hx; exact hx
  · have hx : x ∈ (G.borelEdgeBijection d k).source := by
      rw [source_borelEdgeBijection, mem_borelEdgeDom_iff, hi.1]; exact ⟨hadj, hlt, hi, hj⟩
    exact ⟨hx, (borelEdgeBijection_apply_of_mem hx).trans hi.1⟩

/-- Characterization of `(x, y)` in the inverse graph
`(G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm`. -/
lemma mem_graphOn_symm_borelEdgeBijection_iff [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    {k : Fin (d * d)} {x y : X} :
    (x, y) ∈ (G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm ↔
      G.Adj y x ∧ BorelLT y x ∧
        G.IsFirstNeighborIndex d (finProdFinEquiv.symm k).1 y x ∧
        G.IsFirstNeighborIndex d (finProdFinEquiv.symm k).2 x y := by
  rw [PartialEquiv.target_graphOn_symm]
  simp only [mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨?_, fun h ↦ ⟨y, x, mem_graphOn_borelEdgeBijection_iff.mpr h, rfl, rfl⟩⟩
  rintro ⟨a, b, hab, rfl, rfl⟩
  exact mem_graphOn_borelEdgeBijection_iff.mp hab

/-- Every forward graph `(G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k)` is
disjoint from every inverse graph
`(G.borelEdgeBijection d l).target.graphOn (G.borelEdgeBijection d l).symm`. -/
theorem disjoint_graphOn_graphOn_symm_borelEdgeBijection (G : SimpleGraph X) (d : ℕ)
    (k l : Fin (d * d)) :
    Disjoint ((G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k))
      ((G.borelEdgeBijection d l).target.graphOn (G.borelEdgeBijection d l).symm) := by
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨hfg, hig⟩
  have : Nonempty X := ⟨x⟩
  rw [mem_graphOn_borelEdgeBijection_iff] at hfg
  rw [mem_graphOn_symm_borelEdgeBijection_iff] at hig
  exact borelLT_asymm hfg.2.1 hig.2.1

/-- The directed graphs `(G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k)` are
pairwise disjoint across `k : Fin (d * d)`. -/
theorem pairwise_disjoint_graphOn_borelEdgeBijection (G : SimpleGraph X) (d : ℕ) :
    Pairwise fun k l : Fin (d * d) ↦
      Disjoint ((G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k))
        ((G.borelEdgeBijection d l).source.graphOn (G.borelEdgeBijection d l)) := by
  intro k l hne
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨hk, hl⟩
  have : Nonempty X := ⟨x⟩
  rw [mem_graphOn_borelEdgeBijection_iff] at hk hl
  exact hne (finProdFinEquiv.symm.injective
    (Prod.ext (isFirstNeighborIndex_unique hk.2.2.1 hl.2.2.1)
      (isFirstNeighborIndex_unique hk.2.2.2 hl.2.2.2)))

/-- The symmetrized edge sets
`φ_k.source.graphOn φ_k ∪ φ_k.target.graphOn φ_k.symm` (`φ_k = G.borelEdgeBijection d k`) are
pairwise disjoint across `k : Fin (d * d)`. -/
theorem pairwise_disjoint_borelEdgeBijection (G : SimpleGraph X) (d : ℕ) :
    Pairwise fun k l : Fin (d * d) ↦
      Disjoint
        ((G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k) ∪
          (G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm)
        ((G.borelEdgeBijection d l).source.graphOn (G.borelEdgeBijection d l) ∪
          (G.borelEdgeBijection d l).target.graphOn (G.borelEdgeBijection d l).symm) := by
  intro k l hne
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨hk, hl⟩
  have : Nonempty X := ⟨x⟩
  rcases hk with hk_f | hk_i <;> rcases hl with hl_f | hl_i
  · exact Set.disjoint_iff.mp (G.pairwise_disjoint_graphOn_borelEdgeBijection d hne) ⟨hk_f, hl_f⟩
  · exact Set.disjoint_iff.mp (G.disjoint_graphOn_graphOn_symm_borelEdgeBijection d k l)
      ⟨hk_f, hl_i⟩
  · exact Set.disjoint_iff.mp (G.disjoint_graphOn_graphOn_symm_borelEdgeBijection d l k)
      ⟨hl_f, hk_i⟩
  · rw [mem_graphOn_symm_borelEdgeBijection_iff] at hk_i hl_i
    exact hne (finProdFinEquiv.symm.injective
      (Prod.ext (isFirstNeighborIndex_unique hk_i.2.2.1 hl_i.2.2.1)
        (isFirstNeighborIndex_unique hk_i.2.2.2 hl_i.2.2.2)))

/-- **Oriented Borel edge decomposition**: for any graph `G` of bounded degree `d` on a standard
Borel space `X`, the forward graphs of `G.borelEdgeBijection d k` partition `G.borelOrientation`. -/
theorem iUnion_graphOn_borelEdgeBijection {G : SimpleGraph X} {d : ℕ}
    (hd : G.HasBoundedDegree d) :
    (⋃ k : Fin (d * d),
      (G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k)) =
      G.borelOrientation := by
  ext ⟨x, y⟩
  have : Nonempty X := ⟨x⟩
  simp only [mem_iUnion, mem_graphOn_borelEdgeBijection_iff, mem_borelOrientation]
  refine ⟨fun ⟨_, hadj, hlt, _, _⟩ ↦ ⟨hadj, hlt⟩, fun ⟨hadj, hlt⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_isFirstNeighborIndex_of_adj hd hadj
  obtain ⟨j, hj⟩ := exists_isFirstNeighborIndex_of_adj hd hadj.symm
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  rw [Equiv.symm_apply_apply]; exact ⟨hadj, hlt, hi, hj⟩

/-- **Symmetric Borel edge decomposition**: if `G` has bounded degree `d` on a standard Borel space
`X`, then `G.adjSet` decomposes into the `d²` pairwise disjoint symmetrized partial-bijection graphs
`(G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k) ∪
(G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm`. -/
theorem iUnion_graphOn_union_symm_borelEdgeBijection {G : SimpleGraph X} {d : ℕ}
    (hd : G.HasBoundedDegree d) :
    (⋃ k : Fin (d * d),
      ((G.borelEdgeBijection d k).source.graphOn (G.borelEdgeBijection d k) ∪
        (G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm)) =
      G.adjSet := by
  rw [iUnion_union_distrib]
  have hswap : (⋃ k : Fin (d * d),
      (G.borelEdgeBijection d k).target.graphOn (G.borelEdgeBijection d k).symm) =
      Prod.swap '' G.borelOrientation := by
    simp only [PartialEquiv.target_graphOn_symm, ← image_iUnion,
      iUnion_graphOn_borelEdgeBijection hd]
  rw [iUnion_graphOn_borelEdgeBijection hd, hswap, borelOrientation_union_swap]
end BorelEdgeDecomposition
end SimpleGraph

namespace Descriptive
section WitnessesOnInt

open SimpleGraph

/-- Positive `[Nontrivial]` witness on `ℤ`: `intSingleEdgeGraph.kstColoring 1 : ℤ → Fin 2` is a
Borel proper `2`-coloring of `intSingleEdgeGraph`. -/
lemma isBorelProperColoring_kstColoring_intSingleEdgeGraph :
    intSingleEdgeGraph.IsBorelProperColoring (intSingleEdgeGraph.kstColoring 1) :=
  isBorelGraph_intSingleEdgeGraph.isBorelProperColoring_kstColoring
    hasBoundedDegree_intSingleEdgeGraph

/-- Negative witness on `ℤ`: a constant map `ℤ → Fin 2` is not a Borel proper coloring of
`intSingleEdgeGraph`. -/
lemma not_isBorelProperColoring_const_intSingleEdgeGraph :
    ¬ intSingleEdgeGraph.IsBorelProperColoring (fun _ : ℤ ↦ (0 : Fin 2)) :=
  fun h ↦ h.ne_of_adj (intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)) rfl

lemma exists_isUnusedNeighborColor_intSingleEdgeGraph :
    ∃ a : Fin 2, intSingleEdgeGraph.IsUnusedNeighborColor 1 Int.natAbs (fun _ ↦ 0) 1 a :=
  ⟨1, fun _ _ _ ↦ Fin.zero_ne_one⟩

lemma exists_not_isUnusedNeighborColor_intSingleEdgeGraph :
    ∃ a : Fin 2, ¬ intSingleEdgeGraph.IsUnusedNeighborColor 1 Int.natAbs (fun _ ↦ 0) 1 a := by
  refine ⟨0, ?_⟩
  have hadj01 : intSingleEdgeGraph.Adj 0 1 := intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  have hmem : (0 : ℤ) ∈ range (fun i : Fin 2 ↦ intSingleEdgeGraph.borelBallOneFn 1 i 1) := by
    rw [range_borelBallOneFn_eq_insert_neighborSet
      hasBoundedDegree_intSingleEdgeGraph.encard_neighborSet_le 1]
    exact mem_insert_of_mem 1 hadj01.symm
  rcases hmem with ⟨i, hi⟩
  dsimp only at hi
  exact fun h ↦ h i (hi ▸ hadj01.symm) (by rw [hi]; decide) rfl

/-- Positive witness on `ℤ`: each `intSingleEdgeGraph.borelEdgeBijection 1 k` is a Borel partial
bijection of `intSingleEdgeGraph`. -/
lemma isBorelPartialBijection_borelEdgeBijection_intSingleEdgeGraph (k : Fin (1 * 1)) :
    intSingleEdgeGraph.IsBorelPartialBijection (intSingleEdgeGraph.borelEdgeBijection 1 k) :=
  isBorelGraph_intSingleEdgeGraph.isBorelPartialBijection_borelEdgeBijection
    hasBoundedDegree_intSingleEdgeGraph k

lemma exists_isFirstNeighborIndex_intSingleEdgeGraph :
    ∃ i : Fin 1, intSingleEdgeGraph.IsFirstNeighborIndex 1 i 0 1 :=
  exists_isFirstNeighborIndex_of_adj hasBoundedDegree_intSingleEdgeGraph
    (intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩))

lemma exists_not_isFirstNeighborIndex_intSingleEdgeGraph :
    ∃ x y : ℤ, ¬ intSingleEdgeGraph.IsFirstNeighborIndex 1 0 x y :=
  ⟨0, intSingleEdgeGraph.borelNeighborFn 1 0 0 + 1, fun h ↦ by have := h.1; omega⟩

/-- Positive `[Nontrivial]` witness for Kechris–Solecki–Todorcevic `(d + 1)`-coloring using the
functional graph of the integer shift `z ↦ z + 1` on `ℤ` (degree `2`, Borel `3`-colored). -/
theorem exists_nontrivial_isBorelProperColoring :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : Nontrivial X)
      (G : SimpleGraph X) (c : X → Fin 3),
      G.IsBorelGraph ∧ G.HasBoundedDegree 2 ∧ G.IsBorelProperColoring c := by
  let f : ℤ → ℤ := fun z ↦ z + 1
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_inj : Injective f := fun _ _ h ↦ by dsimp [f] at h; omega
  exact ⟨ℤ, inferInstance, inferInstance, inferInstance, functionalGraph f,
    (functionalGraph f).kstColoring 2, isBorelGraph_functionalGraph hf_meas,
    hasBoundedDegree_two_functionalGraph_of_injective hf_inj,
    (isBorelGraph_functionalGraph hf_meas).isBorelProperColoring_kstColoring
      (hasBoundedDegree_two_functionalGraph_of_injective hf_inj)⟩

/-- Positive `[Nontrivial]` witness for the `PartialEquiv X X` Borel edge decomposition on `ℤ`. -/
theorem exists_nontrivial_borelEdgeDecomposition :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : Nontrivial X)
      (G : SimpleGraph X) (φ : Fin 4 → PartialEquiv X X),
      G.adjSet.Nonempty ∧ (∀ k : Fin 4, G.IsBorelPartialBijection (φ k)) ∧
      (⋃ k : Fin 4, ((φ k).source.graphOn (φ k) ∪ (φ k).target.graphOn (φ k).symm)) = G.adjSet := by
  let f : ℤ → ℤ := fun z ↦ z + 1
  let G : SimpleGraph ℤ := functionalGraph f
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_inj : Injective f := fun _ _ h ↦ by dsimp [f] at h; omega
  have hB : G.IsBorelGraph := isBorelGraph_functionalGraph hf_meas
  have hd : G.HasBoundedDegree 2 := hasBoundedDegree_two_functionalGraph_of_injective hf_inj
  refine ⟨ℤ, inferInstance, inferInstance, inferInstance, G, G.borelEdgeBijection 2,
    ⟨(0, 1), ?_⟩, fun k ↦ hB.isBorelPartialBijection_borelEdgeBijection hd k,
    iUnion_graphOn_union_symm_borelEdgeBijection hd⟩
  rw [mem_adjSet, functionalGraph_adj]
  exact ⟨by decide, Or.inl rfl⟩
end WitnessesOnInt
end Descriptive
