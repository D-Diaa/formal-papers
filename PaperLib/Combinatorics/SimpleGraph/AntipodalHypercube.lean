module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Antipodal Edge-Labelings of Hypercubes and Norine's Conjecture Hierarchy

This module develops monochromatic walks, color-switch counts along graph walks, antipodal edge
labelings on graphs equipped with automorphisms, and the hierarchy of four open combinatorial
conjectures surrounding Norine's antipodal hypercube conjecture on `SimpleGraph.hypercubeGraph n`,
with all proved results established unconditionally under standard Lean axioms:

1. **Walk color lists, monochromatic walks, and color-switch calculus (`SimpleGraph.Walk`)**:
   `SimpleGraph.Walk.colorList`, `SimpleGraph.Walk.IsColoredBy`,
   `SimpleGraph.Walk.IsMonochromatic`, and `SimpleGraph.Walk.colorSwitches` (defined without any
   `DecidableEq` assumption on the palette), together with path-shortcutting preservation
   (`IsColoredBy.toPath`, `IsMonochromatic.toPath`), monochromatic subgraph reachability
   (`SimpleGraph.EdgeLabeling.reachable_labelGraph_iff_exists_isPath`), and the characterization
   `SimpleGraph.Walk.colorSwitches_le_one_iff` splitting walks with at most one color switch into
   two concatenated monochromatic walks.
2. **Antipodal edge labelings and one-switch splicing (`SimpleGraph.EdgeLabeling`)**:
   `SimpleGraph.EdgeLabeling.IsAntipodalWith` and
   `SimpleGraph.EdgeLabeling.IsAntipodalHypercube`, walk transport under automorphisms, the
   one-switch antipodal walk/path/geodesic splice theorems
   (`IsAntipodalWith.exists_monochromatic_walk`, `IsAntipodalWith.exists_monochromatic_isPath`,
   `IsAntipodalWith.exists_monochromatic_isGeodesic`), and the dimension characterization
   `SimpleGraph.EdgeLabeling.exists_isAntipodalHypercube_iff` (`n ≠ 1`).
3. **Norine, Feder–Subi, and Leader–Long conjectures (`SimpleGraph`)**:
   `SimpleGraph.NorineConjectureFor`, `SimpleGraph.NorineConjecture`,
   `SimpleGraph.NorineGeodesicConjectureFor`, `SimpleGraph.NorineGeodesicConjecture`,
   `SimpleGraph.FederSubiOneSwitchConjectureFor`, `SimpleGraph.FederSubiOneSwitchConjecture`,
   `SimpleGraph.LeaderLongOneSwitchConjectureFor`, and `SimpleGraph.LeaderLongOneSwitchConjecture`,
   the complete four-conjecture implication diamond, unconditional proofs for dimensions `n ≤ 2`,
   and a counterexample on `hypercubeGraph 2` showing sharpness of the antipodality hypothesis.

## Main declarations

- **Walk color lists and switches**: `SimpleGraph.Walk.colorList`,
  `SimpleGraph.Walk.IsColoredBy`, `SimpleGraph.Walk.IsMonochromatic`,
  `SimpleGraph.Walk.colorSwitches`, `SimpleGraph.Walk.colorSwitches_eq_zero_iff`,
  `SimpleGraph.Walk.colorSwitches_le_one_iff`,
  `SimpleGraph.EdgeLabeling.reachable_labelGraph_iff_exists_walk`,
  `SimpleGraph.EdgeLabeling.reachable_labelGraph_iff_exists_isPath`.
- **Antipodal labelings**: `SimpleGraph.EdgeLabeling.IsAntipodalWith`,
  `SimpleGraph.EdgeLabeling.IsAntipodalHypercube`,
  `SimpleGraph.EdgeLabeling.IsAntipodalWith.exists_monochromatic_walk`,
  `SimpleGraph.EdgeLabeling.IsAntipodalWith.exists_monochromatic_isPath`,
  `SimpleGraph.EdgeLabeling.IsAntipodalWith.exists_monochromatic_isGeodesic`,
  `SimpleGraph.EdgeLabeling.IsAntipodalHypercube.exists_monochromatic_isPath`,
  `SimpleGraph.EdgeLabeling.IsAntipodalHypercube.exists_monochromatic_isGeodesic`,
  `SimpleGraph.EdgeLabeling.exists_isAntipodalHypercube_iff`.
- **Open conjectures and unconditional implications**:
  `SimpleGraph.NorineConjectureFor`, `SimpleGraph.NorineConjecture`,
  `SimpleGraph.NorineGeodesicConjectureFor`, `SimpleGraph.NorineGeodesicConjecture`,
  `SimpleGraph.FederSubiOneSwitchConjectureFor`, `SimpleGraph.FederSubiOneSwitchConjecture`,
  `SimpleGraph.LeaderLongOneSwitchConjectureFor`, `SimpleGraph.LeaderLongOneSwitchConjecture`,
  `SimpleGraph.LeaderLongOneSwitchConjectureFor.federSubiOneSwitchConjectureFor`,
  `SimpleGraph.LeaderLongOneSwitchConjectureFor.norineGeodesicConjectureFor`,
  `SimpleGraph.NorineGeodesicConjectureFor.norineConjectureFor`,
  `SimpleGraph.FederSubiOneSwitchConjectureFor.norineConjectureFor`,
  `SimpleGraph.leaderLongOneSwitchConjectureFor_of_le_two`,
  `SimpleGraph.exists_edgeLabeling_hypercubeGraph_two_not_monochromatic`.
-/

public section

namespace SimpleGraph

/-! ### 1. Monochromatic Walks and Color-Switch Calculus -/

namespace Walk

section ColorListAndMonochromatic

variable {V K : Type*} {G : SimpleGraph V}

/-- Ordered list of edge labels traversed along a walk `p : G.Walk u v` under `C`. -/
@[expose] def colorList (C : G.EdgeLabeling K) : ∀ {u v : V}, G.Walk u v → List K
  | _, _, .nil => []
  | _, _, .cons h q => C.get _ _ h :: q.colorList C

@[simp, grind =]
theorem colorList_nil (C : G.EdgeLabeling K) (u : V) : (.nil : G.Walk u u).colorList C = [] := rfl

@[simp, grind =]
theorem colorList_cons (C : G.EdgeLabeling K) {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    (Walk.cons h q).colorList C = C.get u v h :: q.colorList C := rfl

/-- Color list of a single-edge walk `h.toWalk`. -/
theorem colorList_toWalk (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    h.toWalk.colorList C = [C.get u v h] := rfl

@[simp, grind =]
theorem colorList_copy (C : G.EdgeLabeling K) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).colorList C = p.colorList C := by
  subst hu hv; rfl

@[simp, grind =]
theorem colorList_append (C : G.EdgeLabeling K) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).colorList C = p.colorList C ++ q.colorList C := by
  induction p with
  | nil => rfl
  | cons h p' ih => simp [ih]

private lemma colorList_reverseAux (C : G.EdgeLabeling K) {u v w : V} (p : G.Walk u v)
    (q : G.Walk u w) :
    (Walk.reverseAux p q).colorList C = (p.colorList C).reverse ++ q.colorList C := by
  induction p generalizing w with
  | nil => rfl
  | cons h p' ih =>
    simp only [Walk.reverseAux, ih, colorList_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, C.get_comm _ _ h.symm]

@[simp, grind =]
theorem colorList_reverse (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) :
    p.reverse.colorList C = (p.colorList C).reverse := by
  simpa [Walk.reverse] using colorList_reverseAux C p .nil

@[simp, grind =]
theorem length_colorList (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) :
    (p.colorList C).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A color `k` appears in `p.colorList C` if and only if some edge of `p` has color `k`. -/
theorem mem_colorList_iff_exists_adj_mem_edges {C : G.EdgeLabeling K} {u v : V} {p : G.Walk u v}
    {k : K} :
    k ∈ p.colorList C ↔ ∃ (x y : V) (h : G.Adj x y), s(x, y) ∈ p.edges ∧ C.get x y h = k := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [colorList_cons, List.mem_cons, edges_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨x, y, hxy, hmem, rfl⟩)
      · exact ⟨_, _, h, Or.inl rfl, rfl⟩
      · exact ⟨x, y, hxy, Or.inr hmem, rfl⟩
    · rintro ⟨x, y, hxy, hmem | hmem, rfl⟩
      · rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl (C.get_comm _ _ hxy)
      · exact Or.inr ⟨x, y, hxy, hmem, rfl⟩

/-- Every edge traversed by `p : G.Walk u v` receives color `k` under `C`. -/
@[expose] def IsColoredBy (C : G.EdgeLabeling K) (k : K) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ c ∈ p.colorList C, c = k

/-- Definitional expansion of `SimpleGraph.Walk.IsColoredBy`. -/
theorem isColoredBy_def (C : G.EdgeLabeling K) (k : K) {u v : V} (p : G.Walk u v) :
    p.IsColoredBy C k = ∀ c ∈ p.colorList C, c = k := rfl

@[grind =]
theorem isColoredBy_iff {C : G.EdgeLabeling K} {k : K} {u v : V} {p : G.Walk u v} :
    p.IsColoredBy C k ↔ ∀ c ∈ p.colorList C, c = k := Iff.rfl

/-- Edge-membership characterization of `SimpleGraph.Walk.IsColoredBy`. -/
theorem isColoredBy_iff_forall_edges {C : G.EdgeLabeling K} {k : K} {u v : V} {p : G.Walk u v} :
    p.IsColoredBy C k ↔ ∀ ⦃x y : V⦄ (h : G.Adj x y), s(x, y) ∈ p.edges → C.get x y h = k := by
  simp only [isColoredBy_iff, mem_colorList_iff_exists_adj_mem_edges]
  exact ⟨fun hp x y h hmem ↦ hp _ ⟨x, y, h, hmem, rfl⟩,
    fun hp _ ⟨x, y, h, hmem, hc⟩ ↦ hc ▸ hp h hmem⟩

@[simp]
theorem isColoredBy_nil (C : G.EdgeLabeling K) (k : K) (u : V) :
    (.nil : G.Walk u u).IsColoredBy C k := by
  simp [isColoredBy_iff]

@[simp, grind =]
theorem isColoredBy_cons {C : G.EdgeLabeling K} {k : K} {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) :
    (Walk.cons h q).IsColoredBy C k ↔ C.get u v h = k ∧ q.IsColoredBy C k := by
  simp [isColoredBy_iff]

/-- A single-edge walk `h.toWalk` is `k`-colored iff its edge has color `k`. -/
theorem isColoredBy_toWalk {C : G.EdgeLabeling K} {k : K} {u v : V} (h : G.Adj u v) :
    h.toWalk.IsColoredBy C k ↔ C.get u v h = k := by
  simp [Adj.toWalk]

@[simp, grind =]
theorem isColoredBy_copy {C : G.EdgeLabeling K} {k : K} {u v u' v' : V} {p : G.Walk u v}
    (hu : u = u') (hv : v = v') : (p.copy hu hv).IsColoredBy C k ↔ p.IsColoredBy C k := by
  subst hu hv; rfl

@[simp, grind =]
theorem isColoredBy_append {C : G.EdgeLabeling K} {k : K} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} :
    (p.append q).IsColoredBy C k ↔ p.IsColoredBy C k ∧ q.IsColoredBy C k := by
  simp only [isColoredBy_iff, colorList_append, List.mem_append]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩,
    fun ⟨hp, hq⟩ c hc ↦ hc.elim (hp c) (hq c)⟩

@[simp, grind =]
theorem isColoredBy_reverse {C : G.EdgeLabeling K} {k : K} {u v : V} {p : G.Walk u v} :
    p.reverse.IsColoredBy C k ↔ p.IsColoredBy C k := by
  simp [isColoredBy_iff]

/-- Reversing a `k`-colored walk preserves `IsColoredBy C k`. -/
theorem IsColoredBy.reverse {C : G.EdgeLabeling K} {k : K} {u v : V} {p : G.Walk u v}
    (hp : p.IsColoredBy C k) : p.reverse.IsColoredBy C k :=
  isColoredBy_reverse.mpr hp

/-- Any walk whose edge multiset is contained in that of a `k`-colored walk is `k`-colored. -/
theorem IsColoredBy.of_edges_subset {C : G.EdgeLabeling K} {k : K} {u v u' v' : V}
    {p : G.Walk u v} {q : G.Walk u' v'} (hp : p.IsColoredBy C k)
    (hsub : q.edges ⊆ p.edges) : q.IsColoredBy C k := by
  rw [isColoredBy_iff_forall_edges] at hp ⊢
  exact fun _ _ h he ↦ hp h (hsub he)

/-- Loop-erasure shortcutting `Walk.toPath` preserves `IsColoredBy C k`. -/
theorem IsColoredBy.toPath [DecidableEq V] {C : G.EdgeLabeling K} {k : K} {u v : V}
    {p : G.Walk u v} (hp : p.IsColoredBy C k) : (p.toPath : G.Walk u v).IsColoredBy C k :=
  hp.of_edges_subset p.edges_toPath_subset_edges

/-- A walk `p : G.Walk u v` is monochromatic under `C` if there exists a single color `k : K`
labeling every edge of `p`. -/
@[expose] def IsMonochromatic (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) : Prop :=
  ∃ k : K, p.IsColoredBy C k

/-- Definitional expansion of `SimpleGraph.Walk.IsMonochromatic`. -/
theorem isMonochromatic_def (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) :
    p.IsMonochromatic C = ∃ k : K, p.IsColoredBy C k := rfl

@[simp, grind =]
theorem isMonochromatic_iff {C : G.EdgeLabeling K} {u v : V} {p : G.Walk u v} :
    p.IsMonochromatic C ↔ ∃ k : K, p.IsColoredBy C k := Iff.rfl

/-- Over a nonempty palette `K`, every trivial zero-edge walk is monochromatic. -/
theorem isMonochromatic_nil (C : G.EdgeLabeling K) [Nonempty K] (u : V) :
    (.nil : G.Walk u u).IsMonochromatic C :=
  let ⟨k⟩ := ‹Nonempty K›
  ⟨k, isColoredBy_nil C k u⟩

/-- Every single-edge walk `h.toWalk` is monochromatic. -/
theorem isMonochromatic_toWalk (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    h.toWalk.IsMonochromatic C :=
  ⟨C.get u v h, isColoredBy_toWalk h |>.mpr rfl⟩

/-- Copying walk endpoints preserves `IsMonochromatic C`. -/
theorem isMonochromatic_copy {C : G.EdgeLabeling K} {u v u' v' : V} {p : G.Walk u v}
    (hu : u = u') (hv : v = v') : (p.copy hu hv).IsMonochromatic C ↔ p.IsMonochromatic C := by
  subst hu hv; rfl

/-- Reversing a monochromatic walk preserves `IsMonochromatic C`. -/
theorem IsMonochromatic.reverse {C : G.EdgeLabeling K} {u v : V} {p : G.Walk u v}
    (hp : p.IsMonochromatic C) : p.reverse.IsMonochromatic C :=
  let ⟨k, hk⟩ := hp
  ⟨k, hk.reverse⟩

/-- Loop-erasure shortcutting `Walk.toPath` preserves `IsMonochromatic C`. -/
theorem IsMonochromatic.toPath [DecidableEq V] {C : G.EdgeLabeling K} {u v : V}
    {p : G.Walk u v} (hp : p.IsMonochromatic C) : (p.toPath : G.Walk u v).IsMonochromatic C :=
  let ⟨k, hk⟩ := hp
  ⟨k, hk.toPath⟩

end ColorListAndMonochromatic

section ColorSwitches

variable {V K : Type*} {G : SimpleGraph V}

private noncomputable def listSwitches {K : Type*} : List K → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    @ite ℕ (a = b) (Classical.propDecidable _) 0 1 + listSwitches (b :: l)

private lemma listSwitches_le_pred_length : ∀ l : List K, listSwitches l ≤ l.length - 1
  | [] => Nat.zero_le _
  | [_] => Nat.zero_le _
  | a :: b :: l => by
    have ih := listSwitches_le_pred_length (b :: l)
    simp only [listSwitches, List.length_cons] at ih ⊢
    split_ifs <;> omega

private lemma listSwitches_append_pair :
    ∀ (m : List K) (b a : K),
      listSwitches (m ++ [b, a]) =
        listSwitches (m ++ [b]) + @ite ℕ (a = b) (Classical.propDecidable _) 0 1
  | [], b, a => by
    by_cases hab : a = b
    · subst hab; simp [listSwitches]
    · have hba : b ≠ a := Ne.symm hab
      simp [listSwitches, hab, hba]
  | [x], b, a => by
    by_cases hab : a = b
    · subst hab; simp [listSwitches]
    · have hba : b ≠ a := Ne.symm hab
      simp [listSwitches, hab, hba]
  | x :: y :: t, b, a => by
    have ih := listSwitches_append_pair (y :: t) b a
    simp only [List.cons_append, listSwitches] at ih ⊢
    omega

private lemma listSwitches_reverse : ∀ l : List K, listSwitches l.reverse = listSwitches l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := listSwitches_reverse (b :: l)
    have hrev1 : (a :: b :: l).reverse = l.reverse ++ [b, a] := by simp
    have hrev2 : (b :: l).reverse = l.reverse ++ [b] := by simp
    rw [hrev1, listSwitches_append_pair, ← hrev2, ih, listSwitches, Nat.add_comm]

private lemma listSwitches_eq_zero_of_forall_eq {k : K} :
    ∀ {l : List K}, (∀ c ∈ l, c = k) → listSwitches l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, hl => by
    have ha : a = k := hl a (by simp)
    have hb : b = k := hl b (by simp)
    have htail : ∀ c ∈ b :: l, c = k := fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
    rw [listSwitches, listSwitches_eq_zero_of_forall_eq htail]
    simp [ha, hb]

private lemma listSwitches_eq_zero_iff [Nonempty K] :
    ∀ l : List K, listSwitches l = 0 ↔ ∃ k : K, ∀ c ∈ l, c = k
  | [] =>
    let ⟨k⟩ := ‹Nonempty K›
    ⟨fun _ ↦ ⟨k, by simp⟩, fun _ ↦ rfl⟩
  | [a] => ⟨fun _ ↦ ⟨a, by simp⟩, fun _ ↦ rfl⟩
  | a :: b :: l => by
    classical
    rw [listSwitches, Nat.add_eq_zero_iff, listSwitches_eq_zero_iff (b :: l)]
    refine ⟨fun ⟨hab, k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨?_, k, fun c hc ↦ hk c (by simp [hc])⟩⟩
    · have hab' : a = b := by by_contra hne; simp [hne] at hab
      exact ⟨k, fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hab'.trans (hk b (by simp))
        · exact hk c hc'⟩
    · have ha : a = k := hk a (by simp)
      have hb : b = k := hk b (by simp)
      simp [ha, hb]

private lemma listSwitches_append_le_one_of_const {k₁ k₂ : K} :
    ∀ {l₁ l₂ : List K},
      (∀ c ∈ l₁, c = k₁) → (∀ c ∈ l₂, c = k₂) → listSwitches (l₁ ++ l₂) ≤ 1
  | [], l₂, _, h₂ => by simp [listSwitches_eq_zero_of_forall_eq h₂]
  | [a], [], _, _ => by simp [listSwitches]
  | [a], b :: t, _, h₂ => by
    have hz : listSwitches (b :: t) = 0 := listSwitches_eq_zero_of_forall_eq h₂
    simp only [List.singleton_append, listSwitches, hz, Nat.add_zero]
    split_ifs <;> omega
  | a :: b :: t, l₂, h₁, h₂ => by
    have ha : a = k₁ := h₁ a (by simp)
    have hb : b = k₁ := h₁ b (by simp)
    have htail : ∀ c ∈ b :: t, c = k₁ := fun c hc ↦ h₁ c (List.mem_cons_of_mem a hc)
    simpa [listSwitches, ha, hb] using listSwitches_append_le_one_of_const htail h₂

private lemma listSwitches_map_of_injective {K' : Type*} {f : K → K'} (hf : Function.Injective f) :
    ∀ l : List K, listSwitches (l.map f) = listSwitches l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := listSwitches_map_of_injective hf (b :: l)
    simp only [List.map_cons] at ih ⊢
    rw [listSwitches, listSwitches, ih]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, hf.ne hab]

/-- Number of consecutive pairs of edges along `p : G.Walk u v` that carry distinct labels under
`C : G.EdgeLabeling K`. -/
@[expose] noncomputable def colorSwitches (C : G.EdgeLabeling K) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | _, _, .cons h₁ (.cons h₂ q) =>
    @ite ℕ (C.get _ _ h₁ = C.get _ _ h₂) (Classical.propDecidable _) 0 1 +
      colorSwitches C (.cons h₂ q)

@[simp, grind =]
theorem colorSwitches_nil (C : G.EdgeLabeling K) (u : V) :
    (.nil : G.Walk u u).colorSwitches C = 0 := rfl

@[simp, grind =]
theorem colorSwitches_singleton (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    (Walk.cons h .nil).colorSwitches C = 0 := rfl

/-- A single-edge walk `h.toWalk` has zero color switches. -/
theorem colorSwitches_toWalk (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    h.toWalk.colorSwitches C = 0 := rfl

/-- Recursive step for `SimpleGraph.Walk.colorSwitches` on a walk with at least two edges. -/
theorem colorSwitches_cons_cons (C : G.EdgeLabeling K) {u v w x : V} (h₁ : G.Adj u v)
    (h₂ : G.Adj v w) (q : G.Walk w x) :
    (Walk.cons h₁ (Walk.cons h₂ q)).colorSwitches C =
      @ite ℕ (C.get u v h₁ = C.get v w h₂) (Classical.propDecidable _) 0 1 +
        (Walk.cons h₂ q).colorSwitches C := rfl

private lemma colorSwitches_eq_listSwitches (C : G.EdgeLabeling K) :
    ∀ {u v : V} (p : G.Walk u v), p.colorSwitches C = listSwitches (p.colorList C)
  | _, _, .nil => rfl
  | _, _, .cons _ .nil => rfl
  | _, _, .cons h₁ (.cons h₂ q) => by
    rw [colorSwitches_cons_cons, colorList_cons, colorList_cons, listSwitches]
    congr 1
    exact colorSwitches_eq_listSwitches C (.cons h₂ q)

@[simp, grind =]
theorem colorSwitches_copy (C : G.EdgeLabeling K) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).colorSwitches C = p.colorSwitches C := by
  subst hu hv; rfl

/-- Reversing a walk preserves its total number of color switches. -/
@[simp, grind =]
theorem colorSwitches_reverse (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) :
    p.reverse.colorSwitches C = p.colorSwitches C := by
  rw [colorSwitches_eq_listSwitches, colorSwitches_eq_listSwitches, colorList_reverse,
    listSwitches_reverse]

/-- Every walk `p` has at most `p.length - 1` color switches. -/
theorem colorSwitches_le_pred_length (C : G.EdgeLabeling K) {u v : V} (p : G.Walk u v) :
    p.colorSwitches C ≤ p.length - 1 := by
  rw [colorSwitches_eq_listSwitches, ← length_colorList C p]
  exact listSwitches_le_pred_length (p.colorList C)

/-- Any `k`-colored walk has zero color switches. -/
theorem IsColoredBy.colorSwitches_eq_zero {C : G.EdgeLabeling K} {k : K} {u v : V}
    {p : G.Walk u v} (hp : p.IsColoredBy C k) : p.colorSwitches C = 0 := by
  rw [colorSwitches_eq_listSwitches]
  exact listSwitches_eq_zero_of_forall_eq hp

/-- Any monochromatic walk has zero color switches. -/
theorem IsMonochromatic.colorSwitches_eq_zero {C : G.EdgeLabeling K} {u v : V}
    {p : G.Walk u v} (hp : p.IsMonochromatic C) : p.colorSwitches C = 0 :=
  let ⟨_, hk⟩ := hp
  hk.colorSwitches_eq_zero

/-- Over a nonempty palette `K`, a walk has zero color switches if and only if it is
monochromatic. -/
theorem colorSwitches_eq_zero_iff [Nonempty K] {C : G.EdgeLabeling K} {u v : V}
    {p : G.Walk u v} :
    p.colorSwitches C = 0 ↔ p.IsMonochromatic C := by
  simpa only [colorSwitches_eq_listSwitches, isMonochromatic_iff, isColoredBy_iff] using
    listSwitches_eq_zero_iff (p.colorList C)

private lemma exists_monochromatic_append_of_switches_le_one [Nonempty K] (C : G.EdgeLabeling K) :
    ∀ {u v : V} (p : G.Walk u v), p.colorSwitches C ≤ 1 →
      ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        p = p₁.append p₂ ∧ p₁.IsMonochromatic C ∧ p₂.IsMonochromatic C
  | u, _, .nil, _ =>
    ⟨u, .nil, .nil, rfl, isMonochromatic_nil C u, isMonochromatic_nil C u⟩
  | _, v, .cons h .nil, _ =>
    ⟨v, .cons h .nil, .nil, rfl, ⟨C.get _ _ h, by simp⟩, isMonochromatic_nil C v⟩
  | u, v, .cons (v := x) h₁ (.cons (v := y) h₂ q), hsw => by
    classical
    rw [colorSwitches_cons_cons] at hsw
    split_ifs at hsw with hc
    · rw [Nat.zero_add] at hsw
      obtain ⟨w, p₁, p₂, hsplit, hp₁, hp₂⟩ :=
        exists_monochromatic_append_of_switches_le_one C (.cons h₂ q) hsw
      cases p₁ with
      | nil =>
        have hq_eq : Walk.cons h₂ q = p₂ := hsplit
        obtain ⟨k₂, hk₂⟩ := hp₂
        have hget₂ : C.get x y h₂ = k₂ := (isColoredBy_cons h₂ q |>.mp (hq_eq ▸ hk₂)).1
        refine ⟨u, .nil, .cons h₁ (.cons h₂ q), rfl, isMonochromatic_nil C u,
          ⟨k₂, isColoredBy_cons h₁ _ |>.mpr ⟨hc.trans hget₂, hq_eq ▸ hk₂⟩⟩⟩
      | cons h₂' r =>
        obtain ⟨k₁, hk₁⟩ := hp₁
        have hhead : C.get x y h₂ = C.get _ _ h₂' :=
          (List.cons.inj (by simpa using congrArg (colorList C) hsplit)).1
        have hget₁ : C.get _ _ h₂' = k₁ := (isColoredBy_cons h₂' r |>.mp hk₁).1
        refine ⟨w, .cons h₁ (.cons h₂' r), p₂, by simp [← hsplit],
          ⟨k₁, isColoredBy_cons h₁ _ |>.mpr ⟨hc.trans (hhead.trans hget₁), hk₁⟩⟩, hp₂⟩
    · have hz : (Walk.cons h₂ q).colorSwitches C = 0 := by omega
      exact ⟨x, .cons h₁ .nil, .cons h₂ q, rfl, ⟨C.get u x h₁, by simp⟩,
        colorSwitches_eq_zero_iff.mp hz⟩

/-- Over a nonempty palette `K`, a walk `p` has at most one color switch if and only if `p`
factors as the concatenation `p₁.append p₂` of two monochromatic walks. -/
theorem colorSwitches_le_one_iff [Nonempty K] {C : G.EdgeLabeling K} {u v : V}
    {p : G.Walk u v} :
    p.colorSwitches C ≤ 1 ↔
      ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        p = p₁.append p₂ ∧ p₁.IsMonochromatic C ∧ p₂.IsMonochromatic C := by
  refine ⟨exists_monochromatic_append_of_switches_le_one C p, ?_⟩
  rintro ⟨_, p₁, p₂, rfl, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  rw [colorSwitches_eq_listSwitches, colorList_append]
  exact listSwitches_append_le_one_of_const hk₁ hk₂

end ColorSwitches

end Walk

/-! ### 2. Monochromatic Subgraph Reachability and Antipodal Edge-Labelings -/

namespace EdgeLabeling

section ReachableLabelGraph

variable {V K : Type*} {G : SimpleGraph V}

private lemma walk_labelGraph_of_isColoredBy {C : G.EdgeLabeling K} {k : K} :
    ∀ {u v : V} (p : G.Walk u v), p.IsColoredBy C k → (C.labelGraph k).Reachable u v
  | _, _, .nil, _ => Reachable.rfl
  | _, _, .cons h q, hp => by
    obtain ⟨hget, hq⟩ := Walk.isColoredBy_cons h q |>.mp hp
    have hadj : (C.labelGraph k).Adj _ _ := (C.labelGraph_adj _ _).mpr ⟨h, hget⟩
    exact hadj.reachable.trans (walk_labelGraph_of_isColoredBy q hq)

private lemma isColoredBy_mapLe_labelGraph {C : G.EdgeLabeling K} {k : K} :
    ∀ {u v : V} (q : (C.labelGraph k).Walk u v),
      (q.mapLe C.labelGraph_le).IsColoredBy C k
  | _, _, .nil => Walk.isColoredBy_nil C k _
  | _, _, .cons hadj q => by
    obtain ⟨_, hget⟩ := (C.labelGraph_adj _ _).mp hadj
    exact Walk.isColoredBy_cons _ _ |>.mpr ⟨hget, isColoredBy_mapLe_labelGraph q⟩

/-- Two vertices are reachable in the monochromatic subgraph `C.labelGraph k` if and only if they
are connected in `G` by a `k`-colored walk. -/
theorem reachable_labelGraph_iff_exists_walk (C : G.EdgeLabeling K) (k : K) (u v : V) :
    (C.labelGraph k).Reachable u v ↔ ∃ p : G.Walk u v, p.IsColoredBy C k :=
  ⟨fun ⟨q⟩ ↦ ⟨q.mapLe C.labelGraph_le, isColoredBy_mapLe_labelGraph q⟩,
    fun ⟨p, hp⟩ ↦ walk_labelGraph_of_isColoredBy p hp⟩

/-- Two vertices are reachable in `C.labelGraph k` if and only if they are connected in `G` by a
simple path colored entirely by `k`. -/
theorem reachable_labelGraph_iff_exists_isPath (C : G.EdgeLabeling K) (k : K) (u v : V) :
    (C.labelGraph k).Reachable u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ p.IsColoredBy C k := by
  rw [reachable_labelGraph_iff_exists_walk]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  classical
  exact ⟨p.toPath, p.toPath.2, hp.toPath⟩

end ReachableLabelGraph

section AntipodalGeneral

variable {V K : Type*} {G : SimpleGraph V}

/-- An edge labeling `C : G.EdgeLabeling K` is antipodal with respect to a graph automorphism
`τ : G ≃g G` and a color map `negK : K → K` if applying `τ` transforms every edge label by
`negK`. -/
@[expose] def IsAntipodalWith (τ : G ≃g G) (negK : K → K) (C : G.EdgeLabeling K) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), C.get (τ u) (τ v) (τ.map_adj_iff.mpr h) = negK (C.get u v h)

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsAntipodalWith`. -/
theorem isAntipodalWith_def (τ : G ≃g G) (negK : K → K) (C : G.EdgeLabeling K) :
    C.IsAntipodalWith τ negK =
      ∀ ⦃u v : V⦄ (h : G.Adj u v), C.get (τ u) (τ v) (τ.map_adj_iff.mpr h) = negK (C.get u v h) :=
  rfl

@[simp, grind =]
theorem isAntipodalWith_iff {τ : G ≃g G} {negK : K → K} {C : G.EdgeLabeling K} :
    C.IsAntipodalWith τ negK ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), C.get (τ u) (τ v) (τ.map_adj_iff.mpr h) = negK (C.get u v h) :=
  Iff.rfl

/-- Under `C.IsAntipodalWith τ negK`, mapping a walk by `τ.toHom` maps its `colorList` by `negK`. -/
theorem IsAntipodalWith.colorList_map {τ : G ≃g G} {negK : K → K} {C : G.EdgeLabeling K}
    (hC : C.IsAntipodalWith τ negK) {u v : V} (p : G.Walk u v) :
    (p.map τ.toHom).colorList C = (p.colorList C).map negK := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    have hget : C.get (τ _) (τ _) (τ.toHom.map_adj h) = negK (C.get _ _ h) := hC h
    simp [Walk.map_cons, hget, ih]

/-- Under `C.IsAntipodalWith τ negK`, mapping a `k`-colored walk by `τ.toHom` yields a
`(negK k)`-colored walk. -/
theorem IsAntipodalWith.isColoredBy_map {τ : G ≃g G} {negK : K → K} {C : G.EdgeLabeling K}
    (hC : C.IsAntipodalWith τ negK) {k : K} {u v : V} {p : G.Walk u v}
    (hp : p.IsColoredBy C k) : (p.map τ.toHom).IsColoredBy C (negK k) := by
  rw [Walk.isColoredBy_iff, hC.colorList_map]
  simp only [List.mem_map]
  rintro _ ⟨c, hc, rfl⟩
  exact congrArg negK (Walk.isColoredBy_iff.mp hp c hc)

/-- Under `C.IsAntipodalWith τ Bool.not`, mapping a walk by `τ.toHom` negates its uniform color. -/
@[simp, grind =]
theorem IsAntipodalWith.isColoredBy_map_not_iff {τ : G ≃g G} {C : G.EdgeLabeling Bool}
    (hC : C.IsAntipodalWith τ Bool.not) {b : Bool} {u v : V} {p : G.Walk u v} :
    (p.map τ.toHom).IsColoredBy C (!b) ↔ p.IsColoredBy C b := by
  rw [Walk.isColoredBy_iff, Walk.isColoredBy_iff, hC.colorList_map, List.forall_mem_map]
  exact forall₂_congr fun c _ ↦ by cases c <;> cases b <;> decide

/-- Under `C.IsAntipodalWith τ negK`, mapping a monochromatic walk by `τ.toHom` preserves
monochromaticity. -/
theorem IsAntipodalWith.isMonochromatic_map {τ : G ≃g G} {negK : K → K} {C : G.EdgeLabeling K}
    (hC : C.IsAntipodalWith τ negK) {u v : V} {p : G.Walk u v}
    (hp : p.IsMonochromatic C) : (p.map τ.toHom).IsMonochromatic C :=
  let ⟨k, hk⟩ := hp
  ⟨negK k, hC.isColoredBy_map hk⟩

/-- Under `C.IsAntipodalWith τ negK` with injective `negK`, mapping a walk by `τ.toHom` preserves
`Walk.colorSwitches`. -/
theorem IsAntipodalWith.colorSwitches_map {τ : G ≃g G} {negK : K → K} {C : G.EdgeLabeling K}
    (hC : C.IsAntipodalWith τ negK) (hinj : Function.Injective negK) {u v : V}
    (p : G.Walk u v) : (p.map τ.toHom).colorSwitches C = p.colorSwitches C := by
  rw [Walk.colorSwitches_eq_listSwitches, Walk.colorSwitches_eq_listSwitches, hC.colorList_map,
    Walk.listSwitches_map_of_injective hinj]

/-- **One-switch antipodal walk splice**: if `C` is antipodal with respect to `τ` and `Bool.not`,
any walk `p : G.Walk v (τ v)` with at most one color switch yields a vertex `w` and a monochromatic
walk `q : G.Walk w (τ w)` of the exact same length `q.length = p.length`. -/
theorem IsAntipodalWith.exists_monochromatic_walk {τ : G ≃g G} {C : G.EdgeLabeling Bool}
    (hC : C.IsAntipodalWith τ Bool.not) {v : V} {p : G.Walk v (τ v)}
    (hp : p.colorSwitches C ≤ 1) :
    ∃ (w : V) (q : G.Walk w (τ w)), q.IsMonochromatic C ∧ q.length = p.length := by
  obtain ⟨w, p₁, p₂, rfl, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := Walk.colorSwitches_le_one_iff.mp hp
  by_cases hb : b₁ = b₂
  · subst hb
    exact ⟨v, p₁.append p₂, ⟨b₁, Walk.isColoredBy_append.mpr ⟨hb₁, hb₂⟩⟩, rfl⟩
  · have hb_not : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
    have hmap : (p₁.map τ.toHom).IsColoredBy C b₂ := hb_not ▸ hC.isColoredBy_map hb₁
    refine ⟨w, p₂.append (p₁.map τ.toHom), ⟨b₂, Walk.isColoredBy_append.mpr ⟨hb₂, hmap⟩⟩, ?_⟩
    simp [Nat.add_comm]

/-- **One-switch antipodal path splice**: if `C` is antipodal with respect to `τ` and `Bool.not`,
any walk `p : G.Walk v (τ v)` with at most one color switch yields a vertex `w` and a monochromatic
simple path `q : G.Walk w (τ w)`. -/
theorem IsAntipodalWith.exists_monochromatic_isPath {τ : G ≃g G} {C : G.EdgeLabeling Bool}
    (hC : C.IsAntipodalWith τ Bool.not) {v : V} {p : G.Walk v (τ v)}
    (hp : p.colorSwitches C ≤ 1) :
    ∃ (w : V) (q : G.Walk w (τ w)), q.IsPath ∧ q.IsMonochromatic C := by
  obtain ⟨w, q, hmono, -⟩ := hC.exists_monochromatic_walk hp
  classical
  exact ⟨w, q.toPath, q.toPath.2, hmono.toPath⟩

/-- **One-switch antipodal geodesic splice**: if `C` is antipodal with respect to `τ` and
`Bool.not` and `p : G.Walk v (τ v)` is a geodesic walk with at most one color switch such that
`G.dist v (τ v) ≤ G.dist w (τ w)` for every vertex `w`, then there exist `w` and a monochromatic
geodesic walk `q : G.Walk w (τ w)`. -/
theorem IsAntipodalWith.exists_monochromatic_isGeodesic {τ : G ≃g G} {C : G.EdgeLabeling Bool}
    (hC : C.IsAntipodalWith τ Bool.not) {v : V} {p : G.Walk v (τ v)}
    (hgeo : p.IsGeodesic) (hp : p.colorSwitches C ≤ 1)
    (hdist : ∀ w : V, G.dist v (τ v) ≤ G.dist w (τ w)) :
    ∃ (w : V) (q : G.Walk w (τ w)), q.IsGeodesic ∧ q.IsMonochromatic C := by
  obtain ⟨w, q, hmono, hlen⟩ := hC.exists_monochromatic_walk hp
  refine ⟨w, q, Walk.isGeodesic_iff.mpr (le_antisymm ?_ (G.dist_le q)), hmono⟩
  exact (hlen.trans hgeo).le.trans (hdist w)

end AntipodalGeneral

section AntipodalHypercube

/-- An edge 2-labeling `C : (hypercubeGraph n).EdgeLabeling Bool` of the `n`-dimensional hypercube
graph is antipodal if complementing endpoints via `hypercubeComplementIso n` negates every edge
color (`Bool.not`). -/
@[expose] def IsAntipodalHypercube {n : ℕ} (C : (hypercubeGraph n).EdgeLabeling Bool) : Prop :=
  C.IsAntipodalWith (hypercubeComplementIso n) Bool.not

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsAntipodalHypercube`. -/
theorem isAntipodalHypercube_def {n : ℕ} (C : (hypercubeGraph n).EdgeLabeling Bool) :
    C.IsAntipodalHypercube = C.IsAntipodalWith (hypercubeComplementIso n) Bool.not := rfl

@[simp, grind =]
theorem isAntipodalHypercube_iff {n : ℕ} {C : (hypercubeGraph n).EdgeLabeling Bool} :
    C.IsAntipodalHypercube ↔ C.IsAntipodalWith (hypercubeComplementIso n) Bool.not := Iff.rfl

/-- Under `C.IsAntipodalHypercube`, any walk from `v` to its complement with at most one color
switch yields an antipodal pair `(w, hypercubeComplementIso n w)` joined by a monochromatic simple
path. -/
theorem IsAntipodalHypercube.exists_monochromatic_isPath {n : ℕ}
    {C : (hypercubeGraph n).EdgeLabeling Bool} (hC : C.IsAntipodalHypercube) {v : Fin n → Bool}
    {p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)}
    (hp : p.colorSwitches C ≤ 1) :
    ∃ (w : Fin n → Bool) (q : (hypercubeGraph n).Walk w (hypercubeComplementIso n w)),
      q.IsPath ∧ q.IsMonochromatic C :=
  IsAntipodalWith.exists_monochromatic_isPath hC hp

/-- Under `C.IsAntipodalHypercube`, any geodesic walk from `v` to its complement with at most one
color switch yields an antipodal pair `(w, hypercubeComplementIso n w)` joined by a monochromatic
geodesic walk. -/
theorem IsAntipodalHypercube.exists_monochromatic_isGeodesic {n : ℕ}
    {C : (hypercubeGraph n).EdgeLabeling Bool} (hC : C.IsAntipodalHypercube) {v : Fin n → Bool}
    {p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)}
    (hgeo : p.IsGeodesic) (hp : p.colorSwitches C ≤ 1) :
    ∃ (w : Fin n → Bool) (q : (hypercubeGraph n).Walk w (hypercubeComplementIso n w)),
      q.IsGeodesic ∧ q.IsMonochromatic C :=
  IsAntipodalWith.exists_monochromatic_isGeodesic hC hgeo hp fun w ↦ by
    rw [dist_hypercubeGraph_complement, dist_hypercubeGraph_complement]

/-- No antipodal edge 2-labeling exists on the 1-dimensional hypercube `hypercubeGraph 1`, since
its unique edge is fixed by `hypercubeComplementIso 1`. -/
theorem IsAntipodalHypercube.ne_one {n : ℕ} {C : (hypercubeGraph n).EdgeLabeling Bool}
    (hC : C.IsAntipodalHypercube) : n ≠ 1 := by
  rintro rfl
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let x₁ : Fin 1 → Bool := hypercubeComplementIso 1 x₀
  have hadj : (hypercubeGraph 1).Adj x₀ x₁ :=
    ⟨0, by decide, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩
  have hx₁ : hypercubeComplementIso 1 x₁ = x₀ := funext fun i ↦ Bool.not_not (x₀ i)
  have hflip := hC hadj
  rw [get_eq, get_eq] at hflip
  have hedge : (⟨s(hypercubeComplementIso 1 x₀, hypercubeComplementIso 1 x₁),
      (hypercubeComplementIso 1).map_adj_iff.mpr hadj⟩ : (hypercubeGraph 1).edgeSet) =
      ⟨s(x₀, x₁), hadj⟩ := by
    apply Subtype.ext
    simpa only [hx₁] using Sym2.eq_swap
  rw [hedge] at hflip
  exact Bool.not_ne_self _ hflip.symm

private noncomputable def diffCoord {n : ℕ} {u v : Fin n → Bool}
    (h : (hypercubeGraph n).Adj u v) : Fin n :=
  (hypercubeGraph_adj_iff_existsUnique.mp h).choose

private lemma diffCoord_spec {n : ℕ} {u v : Fin n → Bool}
    (h : (hypercubeGraph n).Adj u v) :
    u (diffCoord h) ≠ v (diffCoord h) ∧ ∀ j : Fin n, u j ≠ v j → j = diffCoord h :=
  (hypercubeGraph_adj_iff_existsUnique.mp h).choose_spec

private lemma diffCoord_eq_of_ne {n : ℕ} {u v : Fin n → Bool}
    (h : (hypercubeGraph n).Adj u v) {j : Fin n} (hj : u j ≠ v j) :
    j = diffCoord h :=
  (diffCoord_spec h).2 j hj

private def nextCoord {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private noncomputable def shiftAntipodalLabeling {n : ℕ} (hn : 2 ≤ n) :
    (hypercubeGraph n).EdgeLabeling Bool :=
  EdgeLabeling.mk
    (fun u _ h ↦ u (nextCoord (by omega) (diffCoord h)))
    (fun u v h ↦ by
      have heq_i : diffCoord h.symm = diffCoord h :=
        diffCoord_eq_of_ne h (diffCoord_spec h.symm).1.symm
      rw [heq_i]
      set i := diffCoord h
      let j := nextCoord (by omega) i
      have hji : j ≠ i := by
        intro hji
        have hval := congrArg Fin.val hji
        dsimp [j, nextCoord] at hval
        have hi_lt : i.val < n := i.isLt
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have heq_n : i.val + 1 = n := by omega
          rw [heq_n, Nat.mod_self] at hval; omega
      exact by_contra fun hvu ↦ hji (diffCoord_eq_of_ne h (Ne.symm hvu)))

/-- For every dimension `n ≠ 1`, `hypercubeGraph n` admits an antipodal edge 2-labeling. -/
theorem exists_isAntipodalHypercube_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    ∃ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨EdgeLabeling.mk
      (fun _ _ h ↦ False.elim (let ⟨i, _⟩ := h; i.elim0))
      (fun _ _ h ↦ False.elim (let ⟨i, _⟩ := h; i.elim0)), ?_⟩
    rintro _ _ ⟨i, _⟩
    exact i.elim0
  · have hn2 : 2 ≤ n := by omega
    refine ⟨shiftAntipodalLabeling hn2, fun u v h ↦ ?_⟩
    simp only [shiftAntipodalLabeling, get_mk]
    let h' := (hypercubeComplementIso n).map_adj_iff.mpr h
    have hne' : u (diffCoord h') ≠ v (diffCoord h') := fun heq ↦
      (diffCoord_spec h').1
        (by rw [hypercubeComplementIso_apply, hypercubeComplementIso_apply, heq])
    have heq_i : diffCoord h' = diffCoord h := diffCoord_eq_of_ne h hne'
    rw [heq_i, hypercubeComplementIso_apply]

/-- The `n`-dimensional hypercube `hypercubeGraph n` admits an antipodal edge 2-labeling if and
only if `n ≠ 1`. -/
theorem exists_isAntipodalHypercube_iff {n : ℕ} :
    (∃ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube) ↔ n ≠ 1 :=
  ⟨fun ⟨_, hC⟩ ↦ hC.ne_one, exists_isAntipodalHypercube_of_ne_one⟩

end AntipodalHypercube

end EdgeLabeling

/-! ### 3. Norine, Feder–Subi, and Leader–Long Conjectures -/

section Conjectures

/-- **Norine's antipodal hypercube conjecture in dimension `n`** (Norine, 2008): for every
antipodal edge 2-labeling of `hypercubeGraph n`, some vertex `v` is connected to its antipode
`hypercubeComplementIso n v` by a monochromatic simple path. -/
@[expose] def NorineConjectureFor (n : ℕ) : Prop :=
  ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
    ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
      p.IsPath ∧ p.IsMonochromatic C

/-- Definitional expansion of `SimpleGraph.NorineConjectureFor`. -/
theorem norineConjectureFor_def (n : ℕ) :
    NorineConjectureFor n =
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsPath ∧ p.IsMonochromatic C := rfl

@[simp, grind =]
theorem norineConjectureFor_iff {n : ℕ} :
    NorineConjectureFor n ↔
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsPath ∧ p.IsMonochromatic C := Iff.rfl

/-- **Norine's antipodal hypercube conjecture** across all dimensions `n : ℕ` (Norine, 2008). -/
@[expose] def NorineConjecture : Prop := ∀ n : ℕ, NorineConjectureFor n

/-- Definitional expansion of `SimpleGraph.NorineConjecture`. -/
theorem norineConjecture_def : NorineConjecture = ∀ n : ℕ, NorineConjectureFor n := rfl

@[simp, grind =]
theorem norineConjecture_iff : NorineConjecture ↔ ∀ n : ℕ, NorineConjectureFor n := Iff.rfl

/-- **Geodesic strengthening of Norine's conjecture in dimension `n`** (Norine, 2008): for every
antipodal edge 2-labeling of `hypercubeGraph n`, some vertex `v` is connected to its antipode
`hypercubeComplementIso n v` by a monochromatic geodesic walk. -/
@[expose] def NorineGeodesicConjectureFor (n : ℕ) : Prop :=
  ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
    ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
      p.IsGeodesic ∧ p.IsMonochromatic C

/-- Definitional expansion of `SimpleGraph.NorineGeodesicConjectureFor`. -/
theorem norineGeodesicConjectureFor_def (n : ℕ) :
    NorineGeodesicConjectureFor n =
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsGeodesic ∧ p.IsMonochromatic C := rfl

@[simp, grind =]
theorem norineGeodesicConjectureFor_iff {n : ℕ} :
    NorineGeodesicConjectureFor n ↔
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool, C.IsAntipodalHypercube →
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsGeodesic ∧ p.IsMonochromatic C := Iff.rfl

/-- **Geodesic strengthening of Norine's conjecture** across all dimensions `n : ℕ`
(Norine, 2008). -/
@[expose] def NorineGeodesicConjecture : Prop := ∀ n : ℕ, NorineGeodesicConjectureFor n

/-- Definitional expansion of `SimpleGraph.NorineGeodesicConjecture`. -/
theorem norineGeodesicConjecture_def :
    NorineGeodesicConjecture = ∀ n : ℕ, NorineGeodesicConjectureFor n := rfl

@[simp, grind =]
theorem norineGeodesicConjecture_iff :
    NorineGeodesicConjecture ↔ ∀ n : ℕ, NorineGeodesicConjectureFor n := Iff.rfl

/-- **Feder–Subi one-switch conjecture in dimension `n`** (Feder and Subi, *Discrete Appl. Math.*
161 (2013), 1421–1426): for every (not necessarily antipodal) edge 2-labeling of `hypercubeGraph n`,
some vertex `v` is connected to `hypercubeComplementIso n v` by a simple path with at most one
color switch. -/
@[expose] def FederSubiOneSwitchConjectureFor (n : ℕ) : Prop :=
  ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
    ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
      p.IsPath ∧ p.colorSwitches C ≤ 1

/-- Definitional expansion of `SimpleGraph.FederSubiOneSwitchConjectureFor`. -/
theorem federSubiOneSwitchConjectureFor_def (n : ℕ) :
    FederSubiOneSwitchConjectureFor n =
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsPath ∧ p.colorSwitches C ≤ 1 := rfl

@[simp, grind =]
theorem federSubiOneSwitchConjectureFor_iff {n : ℕ} :
    FederSubiOneSwitchConjectureFor n ↔
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsPath ∧ p.colorSwitches C ≤ 1 := Iff.rfl

/-- **Feder–Subi one-switch conjecture** across all dimensions `n : ℕ` (Feder and Subi, 2013). -/
@[expose] def FederSubiOneSwitchConjecture : Prop := ∀ n : ℕ, FederSubiOneSwitchConjectureFor n

/-- Definitional expansion of `SimpleGraph.FederSubiOneSwitchConjecture`. -/
theorem federSubiOneSwitchConjecture_def :
    FederSubiOneSwitchConjecture = ∀ n : ℕ, FederSubiOneSwitchConjectureFor n := rfl

@[simp, grind =]
theorem federSubiOneSwitchConjecture_iff :
    FederSubiOneSwitchConjecture ↔ ∀ n : ℕ, FederSubiOneSwitchConjectureFor n := Iff.rfl

/-- **Leader–Long geodesic one-switch conjecture in dimension `n`** (Leader and Long, *Discrete
Math.* 326 (2014), 29–33): for every (not necessarily antipodal) edge 2-labeling of
`hypercubeGraph n`, some vertex `v` is connected to `hypercubeComplementIso n v` by a geodesic walk
with at most one color switch. -/
@[expose] def LeaderLongOneSwitchConjectureFor (n : ℕ) : Prop :=
  ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
    ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
      p.IsGeodesic ∧ p.colorSwitches C ≤ 1

/-- Definitional expansion of `SimpleGraph.LeaderLongOneSwitchConjectureFor`. -/
theorem leaderLongOneSwitchConjectureFor_def (n : ℕ) :
    LeaderLongOneSwitchConjectureFor n =
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsGeodesic ∧ p.colorSwitches C ≤ 1 := rfl

@[simp, grind =]
theorem leaderLongOneSwitchConjectureFor_iff {n : ℕ} :
    LeaderLongOneSwitchConjectureFor n ↔
      ∀ C : (hypercubeGraph n).EdgeLabeling Bool,
        ∃ (v : Fin n → Bool) (p : (hypercubeGraph n).Walk v (hypercubeComplementIso n v)),
          p.IsGeodesic ∧ p.colorSwitches C ≤ 1 := Iff.rfl

/-- **Leader–Long geodesic one-switch conjecture** across all dimensions `n : ℕ`
(Leader and Long, 2014). -/
@[expose] def LeaderLongOneSwitchConjecture : Prop := ∀ n : ℕ, LeaderLongOneSwitchConjectureFor n

/-- Definitional expansion of `SimpleGraph.LeaderLongOneSwitchConjecture`. -/
theorem leaderLongOneSwitchConjecture_def :
    LeaderLongOneSwitchConjecture = ∀ n : ℕ, LeaderLongOneSwitchConjectureFor n := rfl

@[simp, grind =]
theorem leaderLongOneSwitchConjecture_iff :
    LeaderLongOneSwitchConjecture ↔ ∀ n : ℕ, LeaderLongOneSwitchConjectureFor n := Iff.rfl

/-- In dimension `n`, the Leader–Long geodesic one-switch conjecture implies the Feder–Subi
one-switch conjecture. -/
theorem LeaderLongOneSwitchConjectureFor.federSubiOneSwitchConjectureFor {n : ℕ}
    (h : LeaderLongOneSwitchConjectureFor n) : FederSubiOneSwitchConjectureFor n := fun C ↦
  let ⟨v, p, hgeo, hsw⟩ := h C
  ⟨v, p, hgeo.isPath, hsw⟩

/-- In dimension `n`, the Leader–Long geodesic one-switch conjecture implies the geodesic
strengthening of Norine's conjecture via one-switch antipodal splicing. -/
theorem LeaderLongOneSwitchConjectureFor.norineGeodesicConjectureFor {n : ℕ}
    (h : LeaderLongOneSwitchConjectureFor n) : NorineGeodesicConjectureFor n := fun C hC ↦
  let ⟨_, _, hgeo, hsw⟩ := h C
  hC.exists_monochromatic_isGeodesic hgeo hsw

/-- In dimension `n`, the geodesic strengthening of Norine's conjecture implies Norine's
conjecture. -/
theorem NorineGeodesicConjectureFor.norineConjectureFor {n : ℕ}
    (h : NorineGeodesicConjectureFor n) : NorineConjectureFor n := fun C hC ↦
  let ⟨v, p, hgeo, hmono⟩ := h C hC
  ⟨v, p, hgeo.isPath, hmono⟩

/-- In dimension `n`, the Feder–Subi one-switch conjecture implies Norine's conjecture via
one-switch antipodal splicing and path shortcutting. -/
theorem FederSubiOneSwitchConjectureFor.norineConjectureFor {n : ℕ}
    (h : FederSubiOneSwitchConjectureFor n) : NorineConjectureFor n := fun C hC ↦
  let ⟨_, _, _, hsw⟩ := h C
  hC.exists_monochromatic_isPath hsw

/-- In dimension `n`, the Leader–Long geodesic one-switch conjecture implies Norine's conjecture. -/
theorem LeaderLongOneSwitchConjectureFor.norineConjectureFor {n : ℕ}
    (h : LeaderLongOneSwitchConjectureFor n) : NorineConjectureFor n :=
  h.norineGeodesicConjectureFor.norineConjectureFor

/-- Globally across all dimensions, `LeaderLongOneSwitchConjecture` implies
`FederSubiOneSwitchConjecture`. -/
theorem LeaderLongOneSwitchConjecture.federSubiOneSwitchConjecture
    (h : LeaderLongOneSwitchConjecture) : FederSubiOneSwitchConjecture := fun n ↦
  (h n).federSubiOneSwitchConjectureFor

/-- Globally across all dimensions, `LeaderLongOneSwitchConjecture` implies
`NorineGeodesicConjecture`. -/
theorem LeaderLongOneSwitchConjecture.norineGeodesicConjecture
    (h : LeaderLongOneSwitchConjecture) : NorineGeodesicConjecture := fun n ↦
  (h n).norineGeodesicConjectureFor

/-- Globally across all dimensions, `NorineGeodesicConjecture` implies `NorineConjecture`. -/
theorem NorineGeodesicConjecture.norineConjecture
    (h : NorineGeodesicConjecture) : NorineConjecture := fun n ↦
  (h n).norineConjectureFor

/-- Globally across all dimensions, `FederSubiOneSwitchConjecture` implies `NorineConjecture`. -/
theorem FederSubiOneSwitchConjecture.norineConjecture
    (h : FederSubiOneSwitchConjecture) : NorineConjecture := fun n ↦
  (h n).norineConjectureFor

/-- Globally across all dimensions, `LeaderLongOneSwitchConjecture` implies `NorineConjecture`. -/
theorem LeaderLongOneSwitchConjecture.norineConjecture
    (h : LeaderLongOneSwitchConjecture) : NorineConjecture := fun n ↦
  (h n).norineConjectureFor

/-- Unconditional verification of `LeaderLongOneSwitchConjectureFor n` for all `n ≤ 2`: any
geodesic between an antipodal pair in `hypercubeGraph n` has length `n ≤ 2` and therefore at most
`n - 1 ≤ 1` color switches. -/
theorem leaderLongOneSwitchConjectureFor_of_le_two {n : ℕ} (hn : n ≤ 2) :
    LeaderLongOneSwitchConjectureFor n := fun C ↦ by
  let v₀ : Fin n → Bool := fun _ ↦ false
  obtain ⟨p, hp⟩ := (connected_hypercubeGraph n).exists_isGeodesic v₀ (hypercubeComplementIso n v₀)
  have hlen : p.length = n := hp.trans (dist_hypercubeGraph_complement n v₀)
  have hsw : p.colorSwitches C ≤ 1 := by
    have hpred := p.colorSwitches_le_pred_length C
    omega
  exact ⟨v₀, p, hp, hsw⟩

/-- Unconditional verification of `FederSubiOneSwitchConjectureFor n` for all `n ≤ 2`. -/
theorem federSubiOneSwitchConjectureFor_of_le_two {n : ℕ} (hn : n ≤ 2) :
    FederSubiOneSwitchConjectureFor n :=
  (leaderLongOneSwitchConjectureFor_of_le_two hn).federSubiOneSwitchConjectureFor

/-- Unconditional verification of `NorineGeodesicConjectureFor n` for all `n ≤ 2`. -/
theorem norineGeodesicConjectureFor_of_le_two {n : ℕ} (hn : n ≤ 2) :
    NorineGeodesicConjectureFor n :=
  (leaderLongOneSwitchConjectureFor_of_le_two hn).norineGeodesicConjectureFor

/-- Unconditional verification of `NorineConjectureFor n` for all `n ≤ 2`. -/
theorem norineConjectureFor_of_le_two {n : ℕ} (hn : n ≤ 2) :
    NorineConjectureFor n :=
  (leaderLongOneSwitchConjectureFor_of_le_two hn).norineConjectureFor

private lemma coord_invariant_of_isColoredBy_coordLabeling
    (C : (hypercubeGraph 2).EdgeLabeling Bool)
    (hC : ∀ x y (h : (hypercubeGraph 2).Adj x y), C.get x y h = decide (x 0 ≠ y 0)) :
    ∀ {u v : Fin 2 → Bool} (p : (hypercubeGraph 2).Walk u v) {b : Bool},
      p.IsColoredBy C b → (if b then u 1 = v 1 else u 0 = v 0)
  | _, _, .nil, b, _ => by cases b <;> rfl
  | u, v, .cons (v := w) h q, b, hp => by
    obtain ⟨hget, hq⟩ := Walk.isColoredBy_cons h q |>.mp hp
    have ih := coord_invariant_of_isColoredBy_coordLabeling C hC q hq
    rw [hC u w h] at hget
    obtain ⟨i, hne, heq⟩ := h
    cases b
    · have h0 : u 0 = w 0 := of_not_not (of_decide_eq_false hget)
      exact h0.trans ih
    · have h0 : u 0 ≠ w 0 := of_decide_eq_true hget
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact (h0 (heq 0 (by decide))).elim
      subst hi0
      exact (heq 1 (by decide)).trans ih

/-- Sharpness of the antipodality hypothesis in `NorineConjectureFor 2`: coloring edges of
`hypercubeGraph 2` by their toggle coordinate yields a non-antipodal 2-labeling under which no
antipodal pair is connected by any monochromatic walk. -/
theorem exists_edgeLabeling_hypercubeGraph_two_not_monochromatic :
    ∃ C : (hypercubeGraph 2).EdgeLabeling Bool,
      ∀ (v : Fin 2 → Bool) (p : (hypercubeGraph 2).Walk v (hypercubeComplementIso 2 v)),
        ¬ p.IsMonochromatic C := by
  let C : (hypercubeGraph 2).EdgeLabeling Bool :=
    EdgeLabeling.mk (fun x y _ ↦ decide (x 0 ≠ y 0)) (fun x y _ ↦ by simp [ne_comm])
  refine ⟨C, fun v p ⟨b, hb⟩ ↦ ?_⟩
  have hinv := coord_invariant_of_isColoredBy_coordLabeling C (fun _ _ _ ↦ rfl) p hb
  cases b
  · exact Bool.not_ne_self (v 0) (by simpa using hinv.symm)
  · exact Bool.not_ne_self (v 1) (by simpa using hinv.symm)

end Conjectures

end SimpleGraph
