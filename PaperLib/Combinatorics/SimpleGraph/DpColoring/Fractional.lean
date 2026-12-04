module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.DpColoring.Basic

/-!
# Fractional and Strong Fractional Choice and DP-Chromatic Numbers

Definitions, bridges, non-vacuity bounds, comparison hierarchy, and concrete witnesses
for multiple coloring, multiple list coloring, fractional choice number, strong fractional choice
number, fractional DP-chromatic number, and strong fractional DP-chromatic number on `SimpleGraph`.

## Main declarations

* Multiple colorings and list colorings: `SimpleGraph.IsMultiColoring`,
  `SimpleGraph.IsAbColorable`, `SimpleGraph.IsMultiListColoring`,
  `SimpleGraph.IsMultiListColorable`, `SimpleGraph.IsMultiChoosable`.
* Bridges: `SimpleGraph.DpCover.ofListAssignment`,
  `SimpleGraph.IsMultiDpColorable.isMultiChoosable`,
  `SimpleGraph.IsMultiChoosable.isAbColorable`,
  `SimpleGraph.IsMultiDpColorable.isAbColorable`,
  `SimpleGraph.IsAbColorable.fractionalChromaticNumber_le`.
* Fractional and strong fractional invariants: `SimpleGraph.fractionalChoiceNumber`,
  `SimpleGraph.strongFractionalChoiceNumber`, `SimpleGraph.fractionalDpChromaticNumber`,
  `SimpleGraph.strongFractionalDpChromaticNumber`, with `isMultiDpColorable_of_card_mul_le`,
  nonemptiness, lower-boundedness, and nonnegativity guards.
* Comparison hierarchy: `SimpleGraph.fractionalChromaticNumber_le_fractionalChoiceNumber`,
  `SimpleGraph.fractionalChoiceNumber_le_fractionalDpChromaticNumber`,
  `SimpleGraph.strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber`,
  `SimpleGraph.fractionalChoiceNumber_le_strongFractionalChoiceNumber`,
  `SimpleGraph.fractionalDpChromaticNumber_le_strongFractionalDpChromaticNumber`,
  `SimpleGraph.strongFractionalDpChromaticNumber_le_of_forall`,
  `SimpleGraph.strongFractionalChoiceNumber_le_of_forall`.
* Witnesses on `K₂`: `SimpleGraph.isMultiDpColorable_completeGraph_fin_two`,
  `SimpleGraph.strongFractionalChoiceNumber_completeGraph_fin_two_le`,
  `SimpleGraph.strongFractionalChoiceNumber_completeGraph_fin_two`,
  `SimpleGraph.strongFractionalDpChromaticNumber_completeGraph_fin_two`,
  `SimpleGraph.not_isAbColorable_completeGraph_fin_two`.
-/

universe u

@[expose] public section

namespace SimpleGraph

/-! ### 1. Multiple Colorings and Multiple List Colorings -/

section MultiColoring

variable {V : Type*}

/-- A `b`-fold coloring of `G : SimpleGraph V` into color type `C` assigns a `b`-element finset
`φ v` to every vertex `v` such that adjacent vertices receive disjoint color sets. -/
def IsMultiColoring (G : SimpleGraph V) {C : Type*} (b : ℕ) (φ : V → Finset C) : Prop :=
  (∀ v, (φ v).card = b) ∧ ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)

theorem isMultiColoring_def (G : SimpleGraph V) {C : Type*} (b : ℕ) (φ : V → Finset C) :
    G.IsMultiColoring b φ =
      ((∀ v, (φ v).card = b) ∧ ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)) := rfl

@[simp, grind =] theorem isMultiColoring_iff {G : SimpleGraph V} {C : Type*} {b : ℕ}
    {φ : V → Finset C} :
    G.IsMultiColoring b φ ↔
      (∀ v, (φ v).card = b) ∧ ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v) := Iff.rfl

/-- A graph `G` is `(a, b)`-colorable if it admits a `b`-fold coloring into `Fin a`. -/
def IsAbColorable (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ φ : V → Finset (Fin a), G.IsMultiColoring b φ

theorem isAbColorable_def (G : SimpleGraph V) (a b : ℕ) :
    G.IsAbColorable a b = ∃ φ : V → Finset (Fin a), G.IsMultiColoring b φ := rfl

@[simp, grind =] theorem isAbColorable_iff {G : SimpleGraph V} {a b : ℕ} :
    G.IsAbColorable a b ↔ ∃ φ : V → Finset (Fin a), G.IsMultiColoring b φ := Iff.rfl

/-- A multiple `(L, g)`-list coloring of `G` chooses `φ v ⊆ L v` of size `g v` at each vertex `v`
so that adjacent vertices receive disjoint color sets. -/
def IsMultiListColoring (G : SimpleGraph V) (L : V → Finset ℕ) (g : V → ℕ)
    (φ : V → Finset ℕ) : Prop :=
  (∀ v, φ v ⊆ L v) ∧ (∀ v, (φ v).card = g v) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)

theorem isMultiListColoring_def (G : SimpleGraph V) (L : V → Finset ℕ) (g : V → ℕ)
    (φ : V → Finset ℕ) :
    G.IsMultiListColoring L g φ =
      ((∀ v, φ v ⊆ L v) ∧ (∀ v, (φ v).card = g v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)) := rfl

@[simp, grind =] theorem isMultiListColoring_iff {G : SimpleGraph V} {L : V → Finset ℕ}
    {g : V → ℕ} {φ : V → Finset ℕ} :
    G.IsMultiListColoring L g φ ↔
      (∀ v, φ v ⊆ L v) ∧ (∀ v, (φ v).card = g v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v) := Iff.rfl

/-- A graph `G` is `(L, g)`-list-colorable if it admits a multiple `(L, g)`-list coloring. -/
def IsMultiListColorable (G : SimpleGraph V) (L : V → Finset ℕ) (g : V → ℕ) : Prop :=
  ∃ φ : V → Finset ℕ, G.IsMultiListColoring L g φ

theorem isMultiListColorable_def (G : SimpleGraph V) (L : V → Finset ℕ) (g : V → ℕ) :
    G.IsMultiListColorable L g = ∃ φ : V → Finset ℕ, G.IsMultiListColoring L g φ := rfl

@[simp, grind =] theorem isMultiListColorable_iff {G : SimpleGraph V} {L : V → Finset ℕ}
    {g : V → ℕ} :
    G.IsMultiListColorable L g ↔ ∃ φ : V → Finset ℕ, G.IsMultiListColoring L g φ := Iff.rfl

/-- A graph `G` is `(a, b)`-choosable if every `a`-uniform list assignment `L : V → Finset ℕ`
admits a `b`-fold `L`-coloring. -/
def IsMultiChoosable (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = a) → G.IsMultiListColorable L (fun _ ↦ b)

theorem isMultiChoosable_def (G : SimpleGraph V) (a b : ℕ) :
    G.IsMultiChoosable a b =
      ∀ L : V → Finset ℕ, (∀ v, (L v).card = a) → G.IsMultiListColorable L (fun _ ↦ b) := rfl

@[simp, grind =] theorem isMultiChoosable_iff {G : SimpleGraph V} {a b : ℕ} :
    G.IsMultiChoosable a b ↔
      ∀ L : V → Finset ℕ, (∀ v, (L v).card = a) → G.IsMultiListColorable L (fun _ ↦ b) := Iff.rfl

end MultiColoring

/-! ### 2. Bridges Between DP-Coloring, Choosability, Colorability, and Fractional Coloring -/

namespace DpCover

section ListAssignment

variable {V : Type*}

/-- The canonical DP-cover associated to a list assignment `L : V → Finset ℕ`, with vertices
`{p : V × ℕ // p.2 ∈ L p.1}` and cross-edges joining `(u, c)` to `(v, c)` over edges of `G`. -/
def ofListAssignment (G : SimpleGraph V) (L : V → Finset ℕ) :
    DpCover G {p : V × ℕ // p.2 ∈ L p.1} where
  graph :=
    { Adj x y := x ≠ y ∧ (x.1.1 = y.1.1 ∨ (G.Adj x.1.1 y.1.1 ∧ x.1.2 = y.1.2))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm)
        (fun ⟨hadj, hc⟩ ↦ Or.inr ⟨hadj.symm, hc.symm⟩)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  list v := (L v).attach.map
    ⟨fun c ↦ ⟨(v, c.1), c.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h))⟩
  existsUnique_mem x := by
    refine ⟨x.1.1, Finset.mem_map.mpr ⟨⟨x.1.2, x.2⟩, Finset.mem_attach _ _, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨_, _, hc⟩ := Finset.mem_map.mp hv
    exact congrArg (fun p ↦ p.1.1) hc
  adj_imp x y u v hxy hxu hyv := by
    obtain ⟨_, _, hcx⟩ := Finset.mem_map.mp hxu; obtain ⟨_, _, hcy⟩ := Finset.mem_map.mp hyv
    have hxu' : u = x.1.1 := congrArg (fun p ↦ p.1.1) hcx
    have hyv' : v = y.1.1 := congrArg (fun p ↦ p.1.1) hcy
    rcases hxy.2 with heq | ⟨hadj, _⟩
    · exact Or.inl (hxu'.trans (heq.trans hyv'.symm))
    · exact Or.inr (hxu' ▸ hyv' ▸ hadj)
  complete_part u x y hxu hyv hne := by
    obtain ⟨_, _, hcx⟩ := Finset.mem_map.mp hxu; obtain ⟨_, _, hcy⟩ := Finset.mem_map.mp hyv
    exact ⟨hne, Or.inl ((congrArg (fun p ↦ p.1.1) hcx).symm.trans
      (congrArg (fun p ↦ p.1.1) hcy))⟩
  matching_between u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ := by
    obtain ⟨_, _, hcx⟩ := Finset.mem_map.mp hxu
    obtain ⟨_, _, hcy₁⟩ := Finset.mem_map.mp hy₁; obtain ⟨_, _, hcy₂⟩ := Finset.mem_map.mp hy₂
    have hxu' : x.1.1 = u := (congrArg (fun p ↦ p.1.1) hcx).symm
    have hy₁' : y₁.1.1 = v := (congrArg (fun p ↦ p.1.1) hcy₁).symm
    have hy₂' : y₂.1.1 = v := (congrArg (fun p ↦ p.1.1) hcy₂).symm
    have hc₁ := (hx₁.2.resolve_left (by rw [hxu', hy₁']; exact huv.ne)).2
    have hc₂ := (hx₂.2.resolve_left (by rw [hxu', hy₂']; exact huv.ne)).2
    exact Subtype.ext (Prod.ext (hy₁'.trans hy₂'.symm) (hc₁.symm.trans hc₂))

@[simp, grind =] theorem ofListAssignment_adj {G : SimpleGraph V} {L : V → Finset ℕ}
    {x y : {p : V × ℕ // p.2 ∈ L p.1}} :
    (DpCover.ofListAssignment G L).graph.Adj x y ↔
      x ≠ y ∧ (x.1.1 = y.1.1 ∨ (G.Adj x.1.1 y.1.1 ∧ x.1.2 = y.1.2)) := Iff.rfl

@[simp, grind =] theorem mem_ofListAssignment_list_iff {G : SimpleGraph V} {L : V → Finset ℕ}
    {v : V} {x : {p : V × ℕ // p.2 ∈ L p.1}} :
    x ∈ (DpCover.ofListAssignment G L).list v ↔ x.1.1 = v := by
  refine ⟨fun hx ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨_, _, hcx⟩ := Finset.mem_map.mp hx
    exact (congrArg (fun p ↦ p.1.1) hcx).symm
  · exact Finset.mem_map.mpr
      ⟨⟨x.1.2, hv ▸ x.2⟩, Finset.mem_attach _ _, Subtype.ext (Prod.ext hv.symm rfl)⟩

@[simp] theorem card_ofListAssignment_list (G : SimpleGraph V) (L : V → Finset ℕ) (v : V) :
    ((DpCover.ofListAssignment G L).list v).card = (L v).card := by
  dsimp [ofListAssignment]; rw [Finset.card_map, Finset.card_attach]

theorem isCoverSize_ofListAssignment_iff {G : SimpleGraph V} {L : V → Finset ℕ} {f : V → ℕ} :
    (DpCover.ofListAssignment G L).IsCoverSize f ↔ ∀ v, (L v).card = f v := by
  simp [DpCover.isCoverSize_iff]

end ListAssignment
end DpCover

section Bridges

variable {V : Type*}

/-- Every `(a, b)`-DP-colorable graph on a finite vertex type is `(a, b)`-choosable. -/
theorem IsMultiDpColorable.isMultiChoosable [Finite V] {G : SimpleGraph V} {a b : ℕ}
    (h : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) : G.IsMultiChoosable a b := by
  intro L hL
  let ℋ := DpCover.ofListAssignment G L
  have hcov : ℋ.IsCoverSize (fun _ ↦ a) := DpCover.isCoverSize_ofListAssignment_iff.mpr hL
  obtain ⟨ψ, hψ⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (isMultiDpColorable_iff_forall_type.mp h ℋ hcov)
  rw [DpCover.isVertexColoring_iff] at hψ
  let φ : V → Finset ℕ := fun v ↦ (ψ v).image fun x ↦ x.1.2
  have hinj : ∀ v : V, Set.InjOn (fun x : {p : V × ℕ // p.2 ∈ L p.1} ↦ x.1.2) (ψ v) := by
    intro v x hx y hy hxy
    have hxv : x.1.1 = v := DpCover.mem_ofListAssignment_list_iff.mp (hψ.1 v hx)
    have hyv : y.1.1 = v := DpCover.mem_ofListAssignment_list_iff.mp (hψ.1 v hy)
    exact Subtype.ext (Prod.ext (hxv.trans hyv.symm) hxy)
  refine ⟨φ, isMultiListColoring_iff.mpr ⟨fun v c hc ↦ ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxv : x.1.1 = v := DpCover.mem_ofListAssignment_list_iff.mp (hψ.1 v hx)
    exact hxv ▸ x.2
  · rw [Finset.card_image_of_injOn (hinj v), hψ.2.1 v]
  · refine Finset.disjoint_left.mpr fun c hcu hcv ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcu
    obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp hcv
    have hxv : x.1.1 = u := DpCover.mem_ofListAssignment_list_iff.mp (hψ.1 u hx)
    have hyv : y.1.1 = v := DpCover.mem_ofListAssignment_list_iff.mp (hψ.1 v hy)
    have hne : x ≠ y := fun heq ↦ huv.ne (hxv.symm.trans ((congrArg (fun z ↦ z.1.1) heq).trans hyv))
    exact hψ.2.2 huv x hx y hy
      (DpCover.ofListAssignment_adj.mpr ⟨hne, Or.inr ⟨hxv ▸ hyv ▸ huv, hcy.symm⟩⟩)

/-- Every `(a, b)`-choosable graph is `(a, b)`-colorable. -/
theorem IsMultiChoosable.isAbColorable {G : SimpleGraph V} {a b : ℕ}
    (h : G.IsMultiChoosable a b) : G.IsAbColorable a b := by
  obtain ⟨φ, hφ⟩ := h (fun _ ↦ Finset.range a) (fun _ ↦ Finset.card_range a)
  rw [isMultiListColoring_iff] at hφ
  let ψ : V → Finset (Fin a) := fun v ↦
    (φ v).attach.map ⟨fun c ↦ ⟨c.1, Finset.mem_range.mp (hφ.1 v c.2)⟩,
      fun _ _ hc ↦ Subtype.ext (congrArg Fin.val hc)⟩
  refine ⟨ψ, isMultiColoring_iff.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · simp [ψ, hφ.2.1 v]
  · refine Finset.disjoint_left.mpr fun c hcu hcv ↦ ?_
    obtain ⟨⟨x, hx⟩, _, hcx⟩ := Finset.mem_map.mp hcu
    obtain ⟨⟨y, hy⟩, _, hcy⟩ := Finset.mem_map.mp hcv
    have hxy : x = y := (congrArg Fin.val hcx).trans (congrArg Fin.val hcy).symm
    exact Finset.disjoint_left.mp (hφ.2.2 huv) hx (hxy ▸ hy)

/-- Every `(a, b)`-DP-colorable graph on a finite vertex type is `(a, b)`-colorable. -/
theorem IsMultiDpColorable.isAbColorable [Finite V] {G : SimpleGraph V} {a b : ℕ}
    (h : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) : G.IsAbColorable a b :=
  h.isMultiChoosable.isAbColorable

/-- Any `(a, b)`-coloring with `0 < b` bounds the fractional chromatic number above by `a / b`. -/
theorem IsAbColorable.fractionalChromaticNumber_le [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (hb : 0 < b) (h : G.IsAbColorable a b) : G.fractionalChromaticNumber ≤ (a : ℝ) / b := by
  classical
  obtain ⟨φ, hφ⟩ := h
  rw [isMultiColoring_iff] at hφ
  let colorClass : Fin a → Finset V := fun c ↦ Finset.univ.filter fun v : V ↦ c ∈ φ v
  have hind : ∀ c : Fin a, G.IsIndepSet (colorClass c : Set V) := by
    intro c u hu v hv _ hadj
    simp only [colorClass, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu hv
    exact Finset.disjoint_left.mp (hφ.2 hadj) hu hv
  let γ : Finset V → ℝ := fun S ↦
    ((Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card : ℝ) / (b : ℝ)
  have hsum_div : ∀ (T : Finset (Finset V)) (f : Finset V → ℕ),
      ∑ S ∈ T, (f S : ℝ) / (b : ℝ) = (∑ S ∈ T, (f S : ℝ)) / (b : ℝ) := by
    intro T f; induction T using Finset.cons_induction with
    | empty => simp
    | cons S T _ ih => simp only [Finset.sum_cons, ih, add_div]
  have hcast_sum : ∀ (T : Finset (Finset V)) (f : Finset V → ℕ),
      (∑ S ∈ T, (f S : ℝ)) = ((∑ S ∈ T, f S : ℕ) : ℝ) := by
    intro T f; induction T using Finset.cons_induction with
    | empty => simp
    | cons S T _ ih => simp only [Finset.sum_cons, ih, Nat.cast_add]
  have hsum_card : ∀ T : Finset (Finset V),
      ∑ S ∈ T, ((Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card : ℝ) =
        ((Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ T).card : ℝ) := by
    intro T
    have hnat : ∑ S ∈ T, (Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card =
        (Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ T).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨S, hST, hEq⟩ ↦ hEq ▸ hST, fun hcT ↦ ⟨colorClass c, hcT, rfl⟩⟩
      · intro S₁ _ S₂ _ hne
        refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne ?_
        rw [Finset.mem_filter] at hc₁ hc₂; exact hc₁.2.symm.trans hc₂.2
    rw [hcast_sum, hnat]
  have hγ : G.IsFractionalColoring γ := by
    rw [isFractionalColoring_def]
    refine ⟨fun S _ ↦ by positivity, fun v ↦ ?_⟩
    let Tv := (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hEq_filter : (Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ Tv) = φ v := by
      ext c
      simp only [Tv, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and, colorClass]
      exact ⟨fun hmem ↦ hmem.2, fun hc ↦ ⟨hind c, hc⟩⟩
    have hvw : G.vertexWeight γ v = 1 := by
      calc G.vertexWeight γ v = ∑ S ∈ Tv, γ S := by rw [vertexWeight_def]
        _ = (∑ S ∈ Tv, ((Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card : ℝ)) /
              (b : ℝ) := by
            simpa only [γ] using
              hsum_div Tv (fun S ↦ (Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card)
        _ = ((Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ Tv).card : ℝ) / (b : ℝ) := by
            rw [hsum_card Tv]
        _ = ((φ v).card : ℝ) / (b : ℝ) := by rw [hEq_filter]
        _ = (b : ℝ) / (b : ℝ) := by rw [hφ.1 v]
        _ = 1 := div_self (Nat.cast_ne_zero.mpr hb.ne')
    exact hvw.ge
  have htot : G.totalWeight γ = (a : ℝ) / b := by
    have hEq_indep :
        (Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ G.indepSets) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_indepSets_iff, iff_true]
      exact hind c
    calc G.totalWeight γ = ∑ S ∈ G.indepSets, γ S := by rw [totalWeight_def]
      _ = (∑ S ∈ G.indepSets,
            ((Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card : ℝ)) / (b : ℝ) := by
          simpa only [γ] using hsum_div G.indepSets
            (fun S ↦ (Finset.univ.filter fun c : Fin a ↦ colorClass c = S).card)
      _ = ((Finset.univ.filter fun c : Fin a ↦ colorClass c ∈ G.indepSets).card : ℝ) /
            (b : ℝ) := by rw [hsum_card G.indepSets]
      _ = ((Finset.univ : Finset (Fin a)).card : ℝ) / (b : ℝ) := by rw [hEq_indep]
      _ = (a : ℝ) / b := by simp
  exact (fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot

end Bridges

/-! ### 3. Fractional and Strong Fractional Choice & DP-Chromatic Numbers -/

section Invariants

variable {V : Type*}

/-- The fractional choice number $\mathrm{ch}_f(G)$, defined as the infimum of ratios `a / b`
(`b > 0`) for which `G` is `(a, b)`-choosable. -/
noncomputable def fractionalChoiceNumber (G : SimpleGraph V) : ℝ :=
  sInf {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : G.IsMultiChoosable a b)}

theorem fractionalChoiceNumber_def (G : SimpleGraph V) :
    G.fractionalChoiceNumber =
      sInf {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : G.IsMultiChoosable a b)} := rfl

/-- The strong fractional choice number $\mathrm{ch}_f^*(G)$, defined as the infimum of reals `r`
such that `G` is `(a, b)`-choosable for all `a, b : ℕ` with `0 < b` and `r ≤ a / b`. -/
noncomputable def strongFractionalChoiceNumber (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b}

theorem strongFractionalChoiceNumber_def (G : SimpleGraph V) :
    G.strongFractionalChoiceNumber =
      sInf {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b} := rfl

/-- The fractional DP-chromatic number $\chi_{\mathrm{DP}}^*(G)$, defined as the infimum of
ratios `a / b` (`b > 0`) for which `G` is `(a, b)`-DP-colorable. -/
noncomputable def fractionalDpChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
    (_ : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b))}

theorem fractionalDpChromaticNumber_def (G : SimpleGraph V) :
    G.fractionalDpChromaticNumber =
      sInf {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
        (_ : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b))} := rfl

/-- The strong fractional DP-chromatic number $\chi_{\mathrm{DP}}^{**}(G)$, defined as the infimum
of reals `r` such that `G` is `(a, b)`-DP-colorable for all `a, b : ℕ` with `0 < b` and
`r ≤ a / b`. -/
noncomputable def strongFractionalDpChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
    G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)}

theorem strongFractionalDpChromaticNumber_def (G : SimpleGraph V) :
    G.strongFractionalDpChromaticNumber =
      sInf {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
        G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)} := rfl

end Invariants

/-! ### 4. Non-Vacuity, Boundedness Below, and Empty-Graph Values -/

section Guards

private theorem isMultiDpColorable_of_card_mul_le_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ},
      Fintype.card V = n → Fintype.card V * b ≤ a →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro V _ G a b hcard hle
    rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
    · exact IsMultiDpColorable.of_isEmpty G _ _
    · have hlt : Fintype.card ({v₀}ᶜ : Set V) < n := by
        rw [← hcard, ← Set.toFinset_card, ← Finset.card_univ]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro hEq; have hv₀ : v₀ ∈ ({v₀}ᶜ : Set V).toFinset := hEq ▸ Finset.mem_univ v₀
        simp at hv₀
      have hInd : (G.induce ({v₀}ᶜ : Set V)).IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
        ih _ hlt rfl (le_trans (Nat.mul_le_mul_right b (by omega)) hle)
      have hcard_nb : (G.neighborFinset v₀).card + 1 ≤ Fintype.card V := by
        rw [← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀)]
        exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
      have hsafe : ∑ _u ∈ G.neighborFinset v₀, b + b ≤ a := by
        rw [Finset.sum_const, smul_eq_mul, ← Nat.succ_mul]
        exact (Nat.mul_le_mul_right b hcard_nb).trans hle
      intro C ℋ hf; exact IsMultiDpColorable.cons_vertex_of_safe hInd hsafe ℋ hf

variable {V : Type*}

/-- Every finite graph `G` is `(a, b)`-DP-colorable whenever `Fintype.card V * b ≤ a`. -/
theorem isMultiDpColorable_of_card_mul_le [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (h : Fintype.card V * b ≤ a) : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := by
  intro C ℋ hf
  exact isMultiDpColorable_of_card_mul_le_aux (Fintype.card V) rfl h ℋ hf

private lemma isMultiChoosable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (a b : ℕ) :
    G.IsMultiChoosable a b := fun _ _ ↦ ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v,
  isMultiListColoring_iff.mpr ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v,
    fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun u ↦ IsEmpty.elim ‹IsEmpty V› u⟩⟩

/-- `(Fintype.card V : ℝ)` belongs to the weak DP-chromatic infimum set of `G`. -/
theorem card_mem_fractionalDpSet [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ∈ {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
      (_ : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b))} :=
  ⟨Fintype.card V, 1, Nat.zero_lt_one,
    isMultiDpColorable_of_card_mul_le (G := G) (by rw [Nat.mul_one]), by simp⟩

/-- `(Fintype.card V : ℝ)` belongs to the weak choice infimum set of `G`. -/
theorem card_mem_fractionalChoiceSet [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ∈ {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
      (_ : G.IsMultiChoosable a b)} := by
  have hdp : G.IsMultiDpColorable (fun _ ↦ Fintype.card V) (fun _ ↦ 1) :=
    isMultiDpColorable_of_card_mul_le (by rw [Nat.mul_one])
  exact ⟨Fintype.card V, 1, Nat.zero_lt_one, hdp.isMultiChoosable, by simp⟩

/-- `(Fintype.card V : ℝ)` belongs to the strong DP-chromatic infimum set of `G`. -/
theorem card_mem_strongFractionalDpSet [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ∈ {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)} := by
  intro a b hb hle
  have hmul : Fintype.card V * b ≤ a := by
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hb)).mp hle
  intro C ℋ hf; exact isMultiDpColorable_of_card_mul_le hmul ℋ hf

/-- `(Fintype.card V : ℝ)` belongs to the strong choice infimum set of `G`. -/
theorem card_mem_strongFractionalChoiceSet [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ∈ {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiChoosable a b} := by
  intro a b hb hle
  have hdp : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
    card_mem_strongFractionalDpSet G a b hb hle
  exact hdp.isMultiChoosable

/-- The weak DP-chromatic infimum set of a finite graph is nonempty. -/
theorem nonempty_fractionalDpSet [Finite V] (G : SimpleGraph V) :
    {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
      (_ : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b))}.Nonempty := by
  have := Fintype.ofFinite V; exact ⟨_, card_mem_fractionalDpSet G⟩

/-- The weak choice infimum set of a finite graph is nonempty. -/
theorem nonempty_fractionalChoiceSet [Finite V] (G : SimpleGraph V) :
    {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : G.IsMultiChoosable a b)}.Nonempty := by
  have := Fintype.ofFinite V; exact ⟨_, card_mem_fractionalChoiceSet G⟩

/-- The strong DP-chromatic infimum set of a finite graph is nonempty. -/
theorem nonempty_strongFractionalDpSet [Finite V] (G : SimpleGraph V) :
    {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)}.Nonempty := by
  have := Fintype.ofFinite V; exact ⟨_, card_mem_strongFractionalDpSet G⟩

/-- The strong choice infimum set of a finite graph is nonempty. -/
theorem nonempty_strongFractionalChoiceSet [Finite V] (G : SimpleGraph V) :
    {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b}.Nonempty := by
  have := Fintype.ofFinite V; exact ⟨_, card_mem_strongFractionalChoiceSet G⟩

/-- The weak DP-chromatic infimum set is bounded below by `0`. -/
theorem bddBelow_fractionalDpSet (G : SimpleGraph V) :
    BddBelow {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b)
      (_ : G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b))} :=
  ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩

/-- The weak choice infimum set is bounded below by `0`. -/
theorem bddBelow_fractionalChoiceSet (G : SimpleGraph V) :
    BddBelow {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : G.IsMultiChoosable a b)} :=
  ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩

/-- Any element of the strong choice infimum set of a nonempty graph is nonnegative. -/
theorem zero_le_of_mem_strongFractionalChoiceSet [Nonempty V] {G : SimpleGraph V} {r : ℝ}
    (hr : ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b) : 0 ≤ r := by
  by_contra! hneg; obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨φ, hφ⟩ := hr 0 1 Nat.zero_lt_one (by simpa using hneg.le)
    (fun _ ↦ ∅) (fun _ ↦ Finset.card_empty)
  rw [isMultiListColoring_iff] at hφ
  have hcard : (φ v₀).card = 1 := hφ.2.1 v₀
  rw [Finset.subset_empty.mp (hφ.1 v₀), Finset.card_empty] at hcard; omega

/-- Any element of the strong DP-chromatic infimum set of a nonempty graph is nonnegative. -/
theorem zero_le_of_mem_strongFractionalDpSet {V : Type u} [Nonempty V] {G : SimpleGraph V}
    {r : ℝ} (hr : ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) : 0 ≤ r := by
  by_contra! hneg; obtain ⟨v₀⟩ := ‹Nonempty V›
  let ℋ : DpCover G PEmpty.{u + 1} :=
    { graph := ⊥, list _ := ∅, existsUnique_mem x := x.elim, adj_imp _ _ _ _ h := False.elim h,
      complete_part _ _ _ hx := False.elim (Finset.notMem_empty _ hx),
      matching_between _ _ _ _ _ _ hx := False.elim (Finset.notMem_empty _ hx) }
  obtain ⟨S, hS⟩ := hr 0 1 Nat.zero_lt_one (by simpa using hneg.le) ℋ (fun _ ↦ Finset.card_empty)
  rw [DpCover.isColoring_iff] at hS
  have hcard := hS.2 v₀; rw [Finset.inter_empty, Finset.card_empty] at hcard; omega

/-- The strong choice infimum set of a nonempty graph is bounded below by `0`. -/
theorem bddBelow_strongFractionalChoiceSet [Nonempty V] (G : SimpleGraph V) :
    BddBelow {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b} :=
  ⟨0, fun _ hr ↦ zero_le_of_mem_strongFractionalChoiceSet hr⟩

/-- The strong DP-chromatic infimum set of a nonempty graph is bounded below by `0`. -/
theorem bddBelow_strongFractionalDpSet [Nonempty V] (G : SimpleGraph V) :
    BddBelow {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)} :=
  ⟨0, fun _ hr ↦ zero_le_of_mem_strongFractionalDpSet hr⟩

/-- The fractional choice number is nonnegative. -/
theorem fractionalChoiceNumber_nonneg (G : SimpleGraph V) : 0 ≤ G.fractionalChoiceNumber :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hEq⟩ ↦ hEq ▸ by positivity

/-- The fractional DP-chromatic number is nonnegative. -/
theorem fractionalDpChromaticNumber_nonneg (G : SimpleGraph V) :
    0 ≤ G.fractionalDpChromaticNumber :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hEq⟩ ↦ hEq ▸ by positivity

/-- Any graph on an empty vertex type has fractional choice number `0`. -/
theorem fractionalChoiceNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fractionalChoiceNumber = 0 :=
  le_antisymm (csInf_le (bddBelow_fractionalChoiceSet G)
    ⟨0, 1, Nat.zero_lt_one, isMultiChoosable_of_isEmpty G 0 1, by simp⟩)
    (fractionalChoiceNumber_nonneg G)

/-- Any graph on an empty vertex type has fractional DP-chromatic number `0`. -/
theorem fractionalDpChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fractionalDpChromaticNumber = 0 :=
  le_antisymm (csInf_le (bddBelow_fractionalDpSet G)
    ⟨0, 1, Nat.zero_lt_one, IsMultiDpColorable.of_isEmpty G _ _, by simp⟩)
    (fractionalDpChromaticNumber_nonneg G)

/-- Any graph on an empty vertex type has strong fractional choice number `0`. -/
theorem strongFractionalChoiceNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.strongFractionalChoiceNumber = 0 := by
  have hEq : {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiChoosable a b} = Set.univ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro a b _ _; exact isMultiChoosable_of_isEmpty G a b
  rw [strongFractionalChoiceNumber_def, hEq, Real.sInf_univ]

/-- Any graph on an empty vertex type has strong fractional DP-chromatic number `0`. -/
theorem strongFractionalDpChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.strongFractionalDpChromaticNumber = 0 := by
  have hEq : {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b →
      G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)} = Set.univ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro _ _ _ _; exact IsMultiDpColorable.of_isEmpty G _ _
  rw [strongFractionalDpChromaticNumber_def, hEq, Real.sInf_univ]

/-- The strong fractional choice number is nonnegative. -/
theorem strongFractionalChoiceNumber_nonneg (G : SimpleGraph V) :
    0 ≤ G.strongFractionalChoiceNumber := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [strongFractionalChoiceNumber_of_isEmpty]
  · exact Real.sInf_nonneg fun _ hr ↦ zero_le_of_mem_strongFractionalChoiceSet hr

/-- The strong fractional DP-chromatic number is nonnegative. -/
theorem strongFractionalDpChromaticNumber_nonneg (G : SimpleGraph V) :
    0 ≤ G.strongFractionalDpChromaticNumber := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [strongFractionalDpChromaticNumber_of_isEmpty]
  · exact Real.sInf_nonneg fun _ hr ↦ zero_le_of_mem_strongFractionalDpSet hr

end Guards

/-! ### 5. Comparison Hierarchy and Universal Upper-Bound Criteria -/

section Hierarchy

variable {V : Type*}

/-- The fractional chromatic number is at most the fractional choice number. -/
theorem fractionalChromaticNumber_le_fractionalChoiceNumber [Fintype V] (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ G.fractionalChoiceNumber := by
  refine le_csInf ⟨_, card_mem_fractionalChoiceSet G⟩ ?_
  rintro _ ⟨a, b, hb, hch, rfl⟩
  exact hch.isAbColorable.fractionalChromaticNumber_le hb

/-- The fractional choice number is at most the fractional DP-chromatic number. -/
theorem fractionalChoiceNumber_le_fractionalDpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.fractionalChoiceNumber ≤ G.fractionalDpChromaticNumber := by
  have := Fintype.ofFinite V
  refine csInf_le_csInf (bddBelow_fractionalChoiceSet G) ⟨_, card_mem_fractionalDpSet G⟩ ?_
  rintro _ ⟨a, b, hb, hdp, rfl⟩
  exact ⟨a, b, hb, hdp.isMultiChoosable, rfl⟩

/-- The strong fractional choice number is at most the strong fractional DP-chromatic number. -/
theorem strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber [Finite V]
    (G : SimpleGraph V) :
    G.strongFractionalChoiceNumber ≤ G.strongFractionalDpChromaticNumber := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [strongFractionalChoiceNumber_of_isEmpty, strongFractionalDpChromaticNumber_of_isEmpty]
  · have := Fintype.ofFinite V
    refine csInf_le_csInf (bddBelow_strongFractionalChoiceSet G)
      ⟨_, card_mem_strongFractionalDpSet G⟩ ?_
    intro r hr a b hb hle
    exact IsMultiDpColorable.isMultiChoosable (hr a b hb hle)

private theorem weak_sInf_le_strong_sInf_aux {P : ℕ → ℕ → Prop}
    (hstrong_ne : {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → P a b}.Nonempty)
    (hnonneg : ∀ r : ℝ, (∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → P a b) → 0 ≤ r) :
    sInf {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : P a b)} ≤
      sInf {r : ℝ | ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → P a b} := by
  refine le_csInf hstrong_ne fun r hr ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr0 : 0 ≤ r := hnonneg r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let b : ℕ := n + 1
  have hb : 0 < b := Nat.succ_pos n
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let a : ℕ := Nat.ceil (r * (b : ℝ))
  have hP : P a b := hr a b hb ((le_div_iff₀ hb_pos).mpr (Nat.le_ceil _))
  have hbdd : BddBelow {(a : ℝ) / b | (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : P a b)} :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩
  have hinf_le := csInf_le hbdd ⟨a, b, hb, hP, rfl⟩
  have hlt_ceil : (a : ℝ) < r * (b : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hr0 hb_pos.le)
  have hdiv_lt : (a : ℝ) / b < r + ε := by
    rw [div_lt_iff₀ hb_pos]
    have h1 : (1 : ℝ) < ε * (b : ℝ) := (div_lt_iff₀ hb_pos).mp (by simpa [b] using hn)
    linarith
  exact hinf_le.trans hdiv_lt.le

/-- The fractional choice number is at most the strong fractional choice number. -/
theorem fractionalChoiceNumber_le_strongFractionalChoiceNumber [Finite V] (G : SimpleGraph V) :
    G.fractionalChoiceNumber ≤ G.strongFractionalChoiceNumber := by
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [fractionalChoiceNumber_of_isEmpty, strongFractionalChoiceNumber_of_isEmpty]
  · exact weak_sInf_le_strong_sInf_aux ⟨_, card_mem_strongFractionalChoiceSet G⟩
      fun _ hr ↦ zero_le_of_mem_strongFractionalChoiceSet hr

/-- The fractional DP-chromatic number is at most the strong fractional DP-chromatic number. -/
theorem fractionalDpChromaticNumber_le_strongFractionalDpChromaticNumber [Finite V]
    (G : SimpleGraph V) :
    G.fractionalDpChromaticNumber ≤ G.strongFractionalDpChromaticNumber := by
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [fractionalDpChromaticNumber_of_isEmpty, strongFractionalDpChromaticNumber_of_isEmpty]
  · exact weak_sInf_le_strong_sInf_aux ⟨_, card_mem_strongFractionalDpSet G⟩
      fun _ hr ↦ zero_le_of_mem_strongFractionalDpSet hr

/-- Universal upper-bound criterion for the strong fractional DP-chromatic number on nonempty
graphs: if `G` is `(a, b)`-DP-colorable whenever `r ≤ a / b` (`0 < b`), then `χ_DP**(G) ≤ r`. -/
theorem strongFractionalDpChromaticNumber_le_of_forall [Nonempty V] {G : SimpleGraph V} {r : ℝ}
    (h : ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) :
    G.strongFractionalDpChromaticNumber ≤ r :=
  csInf_le (bddBelow_strongFractionalDpSet G) h

/-- Universal upper-bound criterion for the strong fractional choice number on nonempty finite
graphs: if `G` is `(a, b)`-DP-colorable whenever `r ≤ a / b` (`0 < b`), then `ch_f*(G) ≤ r`. -/
theorem strongFractionalChoiceNumber_le_of_forall [Finite V] [Nonempty V] {G : SimpleGraph V}
    {r : ℝ}
    (h : ∀ a b : ℕ, 0 < b → r ≤ (a : ℝ) / b → G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) :
    G.strongFractionalChoiceNumber ≤ r :=
  (strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber G).trans
    (strongFractionalDpChromaticNumber_le_of_forall h)

end Hierarchy

/-! ### 6. Nontrivial Witnesses on `K₂` -/

section Witnesses

/-- `K₂` is `(2 * b, b)`-DP-colorable for every `b : ℕ`. -/
theorem isMultiDpColorable_completeGraph_fin_two (b : ℕ) :
    (completeGraph (Fin 2)).IsMultiDpColorable (fun _ ↦ 2 * b) (fun _ ↦ b) :=
  isMultiDpColorable_of_card_mul_le (by simp)

/-- `K₂` has strong fractional DP-chromatic number at most `2`. -/
theorem strongFractionalDpChromaticNumber_completeGraph_fin_two_le :
    (completeGraph (Fin 2)).strongFractionalDpChromaticNumber ≤ 2 := by
  refine strongFractionalDpChromaticNumber_le_of_forall fun a b hb hle ↦ ?_
  have hmul : 2 * b ≤ a := by exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hb)).mp hle
  intro C ℋ hf; exact isMultiDpColorable_of_card_mul_le (by simpa using hmul) ℋ hf

/-- `K₂` has strong fractional choice number at most `2`. -/
theorem strongFractionalChoiceNumber_completeGraph_fin_two_le :
    (completeGraph (Fin 2)).strongFractionalChoiceNumber ≤ 2 :=
  (strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber _).trans
    strongFractionalDpChromaticNumber_completeGraph_fin_two_le

/-- `K₂` has strong fractional DP-chromatic number `2`. -/
theorem strongFractionalDpChromaticNumber_completeGraph_fin_two :
    (completeGraph (Fin 2)).strongFractionalDpChromaticNumber = 2 := by
  refine le_antisymm strongFractionalDpChromaticNumber_completeGraph_fin_two_le ?_
  calc (2 : ℝ) = (completeGraph (Fin 2)).fractionalChromaticNumber := by
        rw [completeGraph_eq_top, fractionalChromaticNumber_top_fin_two]
    _ ≤ (completeGraph (Fin 2)).fractionalChoiceNumber :=
        fractionalChromaticNumber_le_fractionalChoiceNumber _
    _ ≤ (completeGraph (Fin 2)).fractionalDpChromaticNumber :=
        fractionalChoiceNumber_le_fractionalDpChromaticNumber _
    _ ≤ (completeGraph (Fin 2)).strongFractionalDpChromaticNumber :=
        fractionalDpChromaticNumber_le_strongFractionalDpChromaticNumber _

/-- `K₂` has strong fractional choice number `2`. -/
theorem strongFractionalChoiceNumber_completeGraph_fin_two :
    (completeGraph (Fin 2)).strongFractionalChoiceNumber = 2 := by
  refine le_antisymm strongFractionalChoiceNumber_completeGraph_fin_two_le ?_
  calc (2 : ℝ) = (completeGraph (Fin 2)).fractionalChromaticNumber := by
        rw [completeGraph_eq_top, fractionalChromaticNumber_top_fin_two]
    _ ≤ (completeGraph (Fin 2)).fractionalChoiceNumber :=
        fractionalChromaticNumber_le_fractionalChoiceNumber _
    _ ≤ (completeGraph (Fin 2)).strongFractionalChoiceNumber :=
        fractionalChoiceNumber_le_strongFractionalChoiceNumber _

/-- For `a < 2 * b`, `K₂` is not `(a, b)`-colorable. -/
theorem not_isAbColorable_completeGraph_fin_two_of_lt {a b : ℕ} (h : a < 2 * b) :
    ¬ (completeGraph (Fin 2)).IsAbColorable a b := by
  rintro ⟨φ, hφ⟩; rw [isMultiColoring_iff] at hφ
  have hcard_union : (φ 0 ∪ φ 1).card = 2 * b := by
    rw [Finset.card_union_of_disjoint (hφ.2 (by decide)), hφ.1 0, hφ.1 1, two_mul]
  have hle : (φ 0 ∪ φ 1).card ≤ a :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin a)
  omega

/-- For `0 < b`, `K₂` is not `(2 * b - 1, b)`-colorable. -/
theorem not_isAbColorable_completeGraph_fin_two {b : ℕ} (hb : 0 < b) :
    ¬ (completeGraph (Fin 2)).IsAbColorable (2 * b - 1) b :=
  not_isAbColorable_completeGraph_fin_two_of_lt (by omega)

/-- For `0 < b`, `K₂` is not `(2 * b - 1, b)`-choosable. -/
theorem not_isMultiChoosable_completeGraph_fin_two {b : ℕ} (hb : 0 < b) :
    ¬ (completeGraph (Fin 2)).IsMultiChoosable (2 * b - 1) b :=
  fun h ↦ not_isAbColorable_completeGraph_fin_two hb h.isAbColorable

end Witnesses

end SimpleGraph
