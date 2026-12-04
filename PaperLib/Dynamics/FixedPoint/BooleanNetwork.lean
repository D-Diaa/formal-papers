module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Boolean Networks, Interaction Graphs, and Fixed-Point Dynamics

This module develops foundational definitions and theorems for Boolean networks on finite vertex
sets, including essential dependency, interaction graphs, Robert's theorem for acyclic interaction
graphs, and chordless cycle contexts with their dynamical trichotomy.

## Main definitions

* `PaperLib.BooleanNetwork.DependsEssentially`: essential dependence of component `v` on `u`.
* `PaperLib.BooleanNetwork.interactionGraph`: the interaction digraph `G_f` of a Boolean network.
* `PaperLib.BooleanNetwork.NetworksOver`, `ZeroFixingNetworks`, `UniqueFixedPointZero`: sets of
  Boolean networks realizing a given interaction digraph `G`.
* `PaperLib.BooleanNetwork.IsUFPDynamic`: existence of a network over `G` with a unique fixed point.
* `PaperLib.BooleanNetwork.IsFixedBy`, `ConvergesTo`: partial configuration invariance and
  convergence.
* `PaperLib.BooleanNetwork.IsChordlessCycle`, `IsCycleDigraph`: chordless cycles and cycle digraphs.
* `PaperLib.BooleanNetwork.IsAcyclicContext`, `IsPositiveContext`, `IsNegativeContext`: contexts
  for a chordless cycle.

## Main results

* `PaperLib.BooleanNetwork.depends_only_on_inNeighbors`: local functions depend only on their
  in-neighbors in the interaction graph.
* `PaperLib.BooleanNetwork.exists_mem_zeroFixingNetworks` and
  `PaperLib.BooleanNetwork.exists_mem_uniqueFixedPointZero_of_isUFPDynamic`: normalization of
  fixed points to the all-zero configuration.
* `PaperLib.BooleanNetwork.robert_local` and `PaperLib.BooleanNetwork.robert_global`: local and
  global forms of Robert's theorem for acyclic interaction graphs.
* `PaperLib.BooleanNetwork.context_trichotomy`, `acyclicContext_fixed_and_converges`,
  `positiveContext_two_fixed`, `negativeContext_period`: dynamical classification of contexts of a
  chordless cycle.

## References

* F. Robert, *Iterations on finite sets*, Bull. Math. Biol. 42 (1980), 401–414.
* F. Robert, *Discrete Iterations: A Metric Study*, Springer Series in Computational Mathematics 6,
  Springer, 1986. doi:10.1007/978-3-642-69900-9
* J. Demongeot, M. Noual, S. Sené, *Combinatorics of Boolean automata circuits dynamics*,
  Discrete Appl. Math. 160 (2012), 398–415. doi:10.1016/j.dam.2011.11.005
-/

public section

namespace PaperLib.BooleanNetwork

open Function Relation

universe u v

/-! ### Configurations, essential dependency, and interaction graphs -/

/-- The all-zero Boolean configuration on `V`. -/
@[expose]
def zeroConfig (V : Type u) : V → Bool := fun _ ↦ false

/-- The single-vertex indicator configuration `e_v` on `V`. -/
@[expose]
def singleConfig {V : Type u} [DecidableEq V] (v : V) : V → Bool :=
  fun w ↦ decide (w = v)

/-- Coordinatewise XOR (addition modulo 2) of Boolean configurations. -/
@[expose]
def xorConfig {V : Type u} (x y : V → Bool) : V → Bool :=
  fun v ↦ xor (x v) (y v)

/-- Flip the coordinate `v` of a Boolean configuration `x`. -/
@[expose]
def flipAt {V : Type u} [DecidableEq V] (x : V → Bool) (v : V) : V → Bool :=
  Function.update x v (!x v)

@[simp]
theorem zeroConfig_apply {V : Type u} (w : V) : zeroConfig V w = false := by
  rfl

@[simp]
theorem singleConfig_apply {V : Type u} [DecidableEq V] (v w : V) :
    singleConfig v w = decide (w = v) := by
  rfl

@[simp]
theorem xorConfig_apply {V : Type u} (x y : V → Bool) (w : V) :
    xorConfig x y w = xor (x w) (y w) := by
  rfl

@[simp]
theorem xorConfig_self {V : Type u} (x : V → Bool) :
    xorConfig x x = zeroConfig V := by
  funext w; simp [xorConfig, zeroConfig]

@[simp]
theorem xorConfig_zero {V : Type u} (x : V → Bool) :
    xorConfig x (zeroConfig V) = x := by
  funext w; simp [xorConfig, zeroConfig]

@[simp]
theorem zero_xorConfig {V : Type u} (x : V → Bool) :
    xorConfig (zeroConfig V) x = x := by
  funext w; simp [xorConfig, zeroConfig]

theorem xorConfig_assoc {V : Type u} (x y z : V → Bool) :
    xorConfig (xorConfig x y) z = xorConfig x (xorConfig y z) := by
  funext w; simp [xorConfig]

theorem xorConfig_comm {V : Type u} (x y : V → Bool) :
    xorConfig x y = xorConfig y x := by
  funext w; simp [xorConfig, Bool.xor_comm]

@[simp]
theorem flipAt_self {V : Type u} [DecidableEq V] (x : V → Bool) (w : V) :
    flipAt x w w = !x w := by
  simp [flipAt]

@[simp]
theorem flipAt_ne {V : Type u} [DecidableEq V] (x : V → Bool) {w₁ w₂ : V} (h : w₂ ≠ w₁) :
    flipAt x w₁ w₂ = x w₂ := by
  simp [flipAt, h]

@[simp]
theorem flipAt_flipAt {V : Type u} [DecidableEq V] (x : V → Bool) (w : V) :
    flipAt (flipAt x w) w = x := by
  funext z
  by_cases h : z = w
  · subst h; simp
  · simp [h]

theorem flipAt_eq_xorConfig_singleConfig {V : Type u} [DecidableEq V] (x : V → Bool) (w : V) :
    flipAt x w = xorConfig x (singleConfig w) := by
  funext z
  by_cases h : z = w
  · subst h; simp [flipAt, xorConfig]
  · simp [flipAt, xorConfig, h]

/-- Parity predicate on a finite subset `B`: true when an odd number of coordinates in `B` are
`true`. -/
@[expose]
def IsOddOn {V : Type u} (x : V → Bool) (B : Finset V) : Prop :=
  Odd (B.filter fun w ↦ x w = true).card

/-- Boolean parity of `x` on `B`. -/
@[expose]
def parityBool {V : Type u} (B : Finset V) (x : V → Bool) : Bool :=
  decide ((B.filter fun w ↦ x w = true).card % 2 = 1)

theorem isOddOn_iff_parityBool {V : Type u} (x : V → Bool) (B : Finset V) :
    IsOddOn x B ↔ parityBool B x = true := by
  simp [IsOddOn, parityBool, Nat.odd_iff]

theorem isOddOn_iff_card_filter_odd {V : Type u} (x : V → Bool) (B : Finset V) :
    IsOddOn x B ↔ Odd (B.filter fun w ↦ x w = true).card := Iff.rfl

@[simp]
theorem parityBool_empty {V : Type u} (x : V → Bool) :
    parityBool (∅ : Finset V) x = false := by
  simp [parityBool]

@[simp]
theorem parityBool_singleton {V : Type u} (w : V) (x : V → Bool) :
    parityBool ({w} : Finset V) x = x w := by
  cases hx : x w <;> simp [parityBool, Finset.filter_singleton, hx]

theorem parityBool_insert {V : Type u} [DecidableEq V] {w : V} {B : Finset V} (hw : w ∉ B)
    (x : V → Bool) :
    parityBool (insert w B) x = xor (x w) (parityBool B x) := by
  simp only [parityBool, Finset.filter_insert]
  cases hx : x w
  · simp
  · have hnot : w ∉ B.filter (fun z ↦ x z = true) := fun h ↦ hw (Finset.mem_filter.1 h).1
    simp only [↓reduceIte]
    rw [Finset.card_insert_of_notMem hnot]
    cases hmod : (B.filter (fun z ↦ x z = true)).card % 2 with
    | zero => simp [Nat.add_mod, hmod]
    | succ k =>
      have hk : k = 0 := by
        have := Nat.mod_lt (B.filter (fun z ↦ x z = true)).card (by omega : 0 < 2)
        omega
      subst hk; simp [Nat.add_mod, hmod]

theorem parityBool_flipAt_mem {V : Type u} [DecidableEq V] {w : V} {B : Finset V} (hw : w ∈ B)
    (x : V → Bool) :
    parityBool B (flipAt x w) = !parityBool B x := by
  have hB : insert w (B.erase w) = B := Finset.insert_erase hw
  have hmem : w ∉ B.erase w := Finset.notMem_erase w B
  have heq : parityBool (B.erase w) (flipAt x w) = parityBool (B.erase w) x := by
    simp only [parityBool]
    have hfilt : (B.erase w).filter (fun z ↦ flipAt x w z = true) =
        (B.erase w).filter (fun z ↦ x z = true) :=
      Finset.filter_congr fun z hz ↦ by rw [flipAt_ne _ (Finset.ne_of_mem_erase hz)]
    rw [hfilt]
  rw [← hB, parityBool_insert hmem, parityBool_insert hmem, heq, flipAt_self]
  cases x w <;> cases parityBool (B.erase w) x <;> rfl

theorem parityBool_flipAt_notMem {V : Type u} [DecidableEq V] {w : V} {B : Finset V} (hw : w ∉ B)
    (x : V → Bool) :
    parityBool B (flipAt x w) = parityBool B x := by
  simp only [parityBool]
  have hfilt : B.filter (fun z ↦ flipAt x w z = true) = B.filter (fun z ↦ x z = true) :=
    Finset.filter_congr fun z hz ↦ by rw [flipAt_ne _ (fun (h : z = w) ↦ hw (h ▸ hz))]
  rw [hfilt]

/-- `n` is a power of two (`n = 2^k` for some `k : ℕ`). -/
@[expose]
def IsPowTwo (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

/-- Component `w` of a Boolean network `f` depends essentially on component `u` if there exist two
configurations differing only at `u` on which `f` takes different values at `w`. -/
@[expose]
def DependsEssentially {V : Type u} (f : (V → Bool) → (V → Bool)) (u w : V) : Prop :=
  ∃ x y : V → Bool, (∀ z, z ≠ u → x z = y z) ∧ f x w ≠ f y w

theorem dependsEssentially_iff_flipAt {V : Type u} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (u w : V) :
    DependsEssentially f u w ↔ ∃ x : V → Bool, f (flipAt x u) w ≠ f x w := by
  constructor
  · rintro ⟨x, y, hxy, hne⟩
    by_cases hxu : x u = y u
    · have : x = y := funext fun z ↦ if hz : z = u then hz ▸ hxu else hxy z hz
      exact (hne (this ▸ rfl)).elim
    · refine ⟨x, ?_⟩
      have hy : y = flipAt x u := by
        funext z
        by_cases hz : z = u
        · subst hz; simp [flipAt]; cases h1 : x z <;> cases h2 : y z <;> simp_all
        · rw [flipAt_ne _ hz, hxy z hz]
      exact hy ▸ hne.symm
  · rintro ⟨x, hne⟩
    exact ⟨flipAt x u, x, fun z hz ↦ flipAt_ne x hz, hne⟩

/-- The interaction graph `G_f` of a Boolean network `f`. -/
@[expose]
def interactionGraph {V : Type u} (f : (V → Bool) → (V → Bool)) : Digraph V where
  Adj := DependsEssentially f

@[simp]
theorem interactionGraph_adj {V : Type u} (f : (V → Bool) → (V → Bool)) (u w : V) :
    (interactionGraph f).Adj u w ↔ DependsEssentially f u w := Iff.rfl

/-- The set `F(G)` of Boolean networks whose interaction graph equals `G`. -/
@[expose]
def NetworksOver {V : Type u} (G : Digraph V) : Set ((V → Bool) → (V → Bool)) :=
  { f | interactionGraph f = G }

/-- The set `F_0(G)` of Boolean networks over `G` fixing `zeroConfig`. -/
@[expose]
def ZeroFixingNetworks {V : Type u} (G : Digraph V) : Set ((V → Bool) → (V → Bool)) :=
  { f | f ∈ NetworksOver G ∧ f (zeroConfig V) = zeroConfig V }

/-- The set `UFP_0(G)` of Boolean networks over `G` whose unique fixed point is `zeroConfig`. -/
@[expose]
def UniqueFixedPointZero {V : Type u} (G : Digraph V) : Set ((V → Bool) → (V → Bool)) :=
  { f | f ∈ NetworksOver G ∧ ∀ x : V → Bool, f x = x ↔ x = zeroConfig V }

/-- A digraph `G` is UFP-dynamic if there is a Boolean network over `G` with a unique fixed
point. -/
@[expose]
def IsUFPDynamic {V : Type u} (G : Digraph V) : Prop :=
  ∃ f ∈ NetworksOver G, ∃! x : V → Bool, f x = x

/-- The functional dynamics digraph `D_f` of a transformation `f : α → α`. -/
@[expose]
def dynamics {α : Type u} (f : α → α) : Digraph α where
  Adj x y := f x = y

/-- Two transformations are conjugate if they intertwine via a bijection of their domains. -/
@[expose] def Conjugate {α : Type u} {β : Type v} (f : α → α) (g : β → β) : Prop :=
  ∃ e : α ≃ β, ∀ x, e (f x) = g (e x)

theorem Conjugate.refl {α : Type u} (f : α → α) : Conjugate f f :=
  ⟨Equiv.refl α, fun _ ↦ rfl⟩

theorem Conjugate.symm {α : Type u} {β : Type v} {f : α → α} {g : β → β}
    (h : Conjugate f g) : Conjugate g f := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y ↦ e.injective ?_⟩
  simp [he]

theorem Conjugate.trans {α : Type u} {β : Type v} {γ : Type*} {f : α → α} {g : β → β}
    {h : γ → γ} (h1 : Conjugate f g) (h2 : Conjugate g h) : Conjugate f h := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  exact ⟨e1.trans e2, fun x ↦ by simp [he1, he2]⟩

/-- If `x` and `y` agree on all in-neighbors of `w` in `G_f`, then `f x w = f y w`. -/
theorem depends_only_on_inNeighbors {V : Type u} [Finite V]
    (f : (V → Bool) → (V → Bool)) (w : V) {x y : V → Bool}
    (h : ∀ u, (interactionGraph f).Adj u w → x u = y u) :
    f x w = f y w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let D : Finset V := Finset.univ.filter fun u ↦ x u ≠ y u
  suffices ∀ (S : Finset V) (x' y' : V → Bool),
      (∀ u, x' u ≠ y' u → u ∈ S) →
      (∀ u, (interactionGraph f).Adj u w → x' u = y' u) →
      f x' w = f y' w by
    exact this D x y (fun u hu ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x' y' hsub _
    have hxy : x' = y' := funext fun u ↦ by_contra fun hne ↦ by simpa using hsub u hne
    rw [hxy]
  | @insert a S ha ih =>
    intro x' y' hsub hagg
    let z : V → Bool := Function.update x' a (y' a)
    have hxz : f x' w = f z w := by
      by_cases hxa : x' a = y' a
      · have : z = x' := funext fun u ↦ by
          by_cases hu : u = a
          · subst hu; simp [z, hxa]
          · simp [z, hu]
        rw [this]
      · have hnot : ¬ (interactionGraph f).Adj a w := fun hadj ↦ hxa (hagg a hadj)
        by_contra hne
        exact hnot ⟨x', z, fun u hu ↦ by simp [z, hu], hne⟩
    have hzy : f z w = f y' w := by
      apply ih z y'
      · intro u hu
        by_cases hua : u = a
        · subst hua; simp [z] at hu
        · exact (Finset.mem_insert.1 (hsub u (by simpa [z, hua] using hu))).resolve_left hua
      · intro u hadj
        by_cases hua : u = a
        · subst hua; simp [z]
        · simpa [z, hua] using hagg u hadj
    exact hxz.trans hzy

theorem mem_networksOver_iff {V : Type u} (G : Digraph V) (f : (V → Bool) → (V → Bool)) :
    f ∈ NetworksOver G ↔ ∀ u w, DependsEssentially f u w ↔ G.Adj u w := by
  constructor
  · intro hf u w; rw [← hf]; rfl
  · intro h; change interactionGraph f = G; ext u w; exact h u w

/-- Every finite digraph admits a zero-fixing Boolean network. -/
theorem exists_mem_zeroFixingNetworks {V : Type u} [Finite V] (G : Digraph V) :
    (ZeroFixingNetworks G).Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : (V → Bool) → (V → Bool) := fun x w ↦
    parityBool (Finset.univ.filter fun u ↦ G.Adj u w) x
  refine ⟨f, (mem_networksOver_iff G f).2 fun u w ↦ ?_, ?_⟩
  · rw [dependsEssentially_iff_flipAt]
    constructor
    · rintro ⟨x, hne⟩
      by_contra hnot
      have hmem : u ∉ Finset.univ.filter fun z ↦ G.Adj z w := by simpa using hnot
      exact hne (parityBool_flipAt_notMem hmem x)
    · intro hadj
      refine ⟨zeroConfig V, ?_⟩
      have hmem : u ∈ Finset.univ.filter fun z ↦ G.Adj z w := by simpa using hadj
      dsimp only [f]
      rw [parityBool_flipAt_mem hmem]
      cases parityBool (Finset.univ.filter fun z ↦ G.Adj z w) (zeroConfig V) <;> simp
  · funext w; simp [f, parityBool, zeroConfig]

/-- Shifting a Boolean network by a constant configuration preserves its interaction graph. -/
theorem interactionGraph_shift {V : Type u} (h : (V → Bool) → (V → Bool)) (y : V → Bool) :
    interactionGraph (fun x ↦ xorConfig (h (xorConfig x y)) y) = interactionGraph h := by
  classical
  ext u w
  simp only [interactionGraph_adj, dependsEssentially_iff_flipAt]
  constructor
  · rintro ⟨x, hne⟩
    refine ⟨xorConfig x y, ?_⟩
    have hfl : flipAt (xorConfig x y) u = xorConfig (flipAt x u) y := by
      funext z; by_cases hz : z = u
      · subst hz; simp [flipAt, xorConfig]
      · simp [flipAt, xorConfig, hz]
    rw [hfl]
    intro heq
    exact hne (by simp [xorConfig, heq])
  · rintro ⟨x, hne⟩
    refine ⟨xorConfig x y, ?_⟩
    have hfl : xorConfig (flipAt (xorConfig x y) u) y = flipAt x u := by
      funext z; by_cases hz : z = u
      · subst hz; simp [flipAt, xorConfig]
      · simp [flipAt, xorConfig, hz]
    rw [hfl]
    intro heq
    apply hne
    have := congrArg (fun b ↦ xor b (y w)) heq
    have hxx : xorConfig (xorConfig x y) y = x := by
      rw [xorConfig_assoc, xorConfig_self, xorConfig_zero]
    rw [hxx] at this
    simpa [xorConfig] using this

/-- Every UFP-dynamic digraph admits a network with `zeroConfig` as its unique fixed point. -/
theorem isUFPDynamic_iff {V : Type u} (G : Digraph V) :
    IsUFPDynamic G ↔ ∃ f ∈ NetworksOver G, ∃! x : V → Bool, f x = x := Iff.rfl

theorem exists_mem_uniqueFixedPointZero_of_isUFPDynamic {V : Type u} {G : Digraph V}
    (hG : IsUFPDynamic G) : (UniqueFixedPointZero G).Nonempty := by
  obtain ⟨h, hh, y, hy, huniq⟩ := hG
  let f : (V → Bool) → (V → Bool) := fun x ↦ xorConfig (h (xorConfig x y)) y
  refine ⟨f, ?_, ?_⟩
  · change interactionGraph f = G
    rw [interactionGraph_shift, hh]
  · intro x
    constructor
    · intro hfx
      have hxy : h (xorConfig x y) = xorConfig x y := by
        have := congrArg (fun z ↦ xorConfig z y) hfx
        simpa [f, xorConfig_assoc] using this
      have heq : xorConfig x y = y := huniq _ hxy
      have := congrArg (fun z ↦ xorConfig z y) heq
      simpa [xorConfig_assoc] using this
    · rintro rfl; simp [f, hy]

theorem isUFPDynamic_iff_uniqueFixedPointZero_nonempty {V : Type u} (G : Digraph V) :
    IsUFPDynamic G ↔ (UniqueFixedPointZero G).Nonempty := by
  refine ⟨exists_mem_uniqueFixedPointZero_of_isUFPDynamic, fun ⟨f, hf, h0⟩ ↦ ?_⟩
  exact ⟨f, hf, zeroConfig V, (h0 _).2 rfl, fun x hx ↦ (h0 x).1 hx⟩

/-! ### Partial configurations, convergence, and Robert's theorem -/

/-- A configuration `x` extends a partial configuration `z` on `I`. -/
@[expose]
def ExtendsOn {V : Type u} (I : Set V) (x : V → Bool) (z : I → Bool) : Prop :=
  ∀ w : I, x w = z w

/-- A partial configuration `z` on `I` is fixed by `f` if `f(x)` extends `z` whenever `x` does. -/
@[expose]
def IsFixedBy {V : Type u} (f : (V → Bool) → (V → Bool)) {I : Set V} (z : I → Bool) : Prop :=
  ∀ x : V → Bool, ExtendsOn I x z → ExtendsOn I (f x) z

/-- A partial configuration `z` on `I` converges to `z'` on `J` under `f`. -/
@[expose]
def ConvergesTo {V : Type u} (f : (V → Bool) → (V → Bool)) {I J : Set V}
    (z : I → Bool) (z' : J → Bool) : Prop :=
  ∀ x : V → Bool, ExtendsOn I x z → ∃ k : ℕ, 1 ≤ k ∧ ExtendsOn J (f^[k] x) z'

/-- A digraph is acyclic if it contains no directed cycles of positive length (including loops). -/
@[expose]
def IsAcyclicDigraph {V : Type u} (G : Digraph V) : Prop :=
  ∀ w : V, ¬ TransGen G.Adj w w

/-- Every finite nonempty acyclic digraph has a sink. -/
theorem exists_sink_of_isAcyclicDigraph {V : Type u} [Finite V] [Nonempty V] {G : Digraph V}
    (hG : IsAcyclicDigraph G) : ∃ a : V, ∀ w : V, ¬ G.Adj a w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  choose nxt hnxt using hno
  let seq : ℕ → V := fun n ↦ nxt^[n] (Classical.arbitrary V)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hreach : ∀ k, 1 ≤ k → TransGen G.Adj (seq i) (seq (i + k)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        exact TransGen.single (by simpa [seq, Function.iterate_succ_apply'] using hnxt (seq i))
      · have hstep : G.Adj (seq (i + m)) (seq (i + (m + 1))) := by
          rw [show i + (m + 1) = (i + m) + 1 by omega]
          dsimp only [seq]
          rw [Function.iterate_succ_apply']
          exact hnxt (seq (i + m))
        exact TransGen.tail (ih (by omega)) hstep
  have hcyc : TransGen G.Adj (seq i) (seq i) := by
    have := hreach (j - i) (by omega)
    rwa [Nat.add_sub_cancel' (le_of_lt hlt), ← heq] at this
  exact hG (seq i) hcyc

/-- Every finite nonempty acyclic digraph has a source. -/
theorem exists_source_of_isAcyclicDigraph {V : Type u} [Finite V] [Nonempty V] {G : Digraph V}
    (hG : IsAcyclicDigraph G) : ∃ a : V, ∀ w : V, ¬ G.Adj w a := by
  let Grev : Digraph V := ⟨fun x y ↦ G.Adj y x⟩
  have hrev : IsAcyclicDigraph Grev := fun w hw ↦ hG w <| by
    suffices ∀ a b, TransGen Grev.Adj a b → TransGen G.Adj b a from this w w hw
    intro a b hab
    induction hab with
    | single h => exact TransGen.single h
    | tail _ h ih => exact TransGen.head h ih
  exact exists_sink_of_isAcyclicDigraph hrev

theorem isFixedBy_iterate {V : Type u} {f : (V → Bool) → (V → Bool)} {I : Set V} {z : I → Bool}
    (hz : IsFixedBy f z) (k : ℕ) {x : V → Bool} (hx : ExtendsOn I x z) :
    ExtendsOn I (f^[k] x) z := by
  induction k with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact hz _ ih

/-- **Local Robert's Theorem**: if `z` on `I` is fixed by `f ∈ F(G)`, `J` is disjoint from `I`,
`G[J]` is acyclic, and all in-neighbors of `J` lie in `I ∪ J`, then there is a unique `z'` on
`I ∪ J` extending `z` that is fixed by `f`, and `z` converges to `z'` within `|J| + 1` steps. -/
theorem robert_local {V : Type u} [Finite V] {G : Digraph V} {I J : Set V}
    (hdisj : Disjoint I J) {f : (V → Bool) → (V → Bool)} (hf : f ∈ NetworksOver G)
    {z : I → Bool} (hz : IsFixedBy f z)
    (hacyc : IsAcyclicDigraph (⟨fun u w : J ↦ G.Adj u w⟩ : Digraph J))
    (hin : ∀ u w, w ∈ J → G.Adj u w → u ∈ I ∪ J) :
    ∃ z' : ↥(I ∪ J) → Bool,
      (∀ w : I, z' ⟨w.1, Or.inl w.2⟩ = z w) ∧
      IsFixedBy f z' ∧
      (∀ z'' : ↥(I ∪ J) → Bool,
        (∀ w : I, z'' ⟨w.1, Or.inl w.2⟩ = z w) → IsFixedBy f z'' → z'' = z') ∧
      (∀ x : V → Bool, ExtendsOn I x z →
        ∀ t : ℕ, J.ncard + 1 ≤ t → ExtendsOn (I ∪ J) (f^[t] x) z') := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ (n : ℕ) (J' : Set V), J'.ncard = n → Disjoint I J' →
      IsAcyclicDigraph (⟨fun u w : J' ↦ G.Adj u w⟩ : Digraph J') →
      (∀ u w, w ∈ J' → G.Adj u w → u ∈ I ∪ J') →
      ∃ z' : ↥(I ∪ J') → Bool,
        (∀ w : I, z' ⟨w.1, Or.inl w.2⟩ = z w) ∧
        IsFixedBy f z' ∧
        (∀ z'' : ↥(I ∪ J') → Bool,
          (∀ w : I, z'' ⟨w.1, Or.inl w.2⟩ = z w) → IsFixedBy f z'' → z'' = z') ∧
        (∀ x : V → Bool, ExtendsOn I x z →
          ∀ t : ℕ, n + 1 ≤ t → ExtendsOn (I ∪ J') (f^[t] x) z') by
    exact this J.ncard J rfl hdisj hacyc hin
  intro n
  induction n with
  | zero =>
    intro J' hcard _ _ _
    have hJempty : J' = ∅ := (Set.ncard_eq_zero (Set.toFinite J')).1 hcard
    subst hJempty
    let z0 : ↥(I ∪ (∅ : Set V)) → Bool := fun w ↦ z ⟨w.1, by simpa using w.2⟩
    refine ⟨z0, fun _ ↦ rfl, ?_, ?_, ?_⟩
    · intro x hx w
      have hw : w.1 ∈ I := by simpa using w.2
      exact hz x (fun u ↦ hx ⟨u.1, Or.inl u.2⟩) ⟨w.1, hw⟩
    · intro z'' hext'' _
      funext w
      have hw : w.1 ∈ I := by simpa using w.2
      exact hext'' ⟨w.1, hw⟩
    · intro x hx t _ w
      have hw : w.1 ∈ I := by simpa using w.2
      exact isFixedBy_iterate hz t hx ⟨w.1, hw⟩
  | succ m ih =>
    intro J' hcard hdisj' hacyc' hin'
    have hJne : J'.Nonempty := (Set.ncard_pos (Set.toFinite J')).1 (by omega)
    have : Nonempty J' := hJne.to_subtype
    obtain ⟨⟨a, ha⟩, hasink⟩ := exists_sink_of_isAcyclicDigraph hacyc'
    let J'' : Set V := J' \ {a}
    have hcard'' : J''.ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem ha, hcard]; omega
    have hdisj'' : Disjoint I J'' := hdisj'.mono_right Set.sdiff_subset
    have hacyc'' : IsAcyclicDigraph (⟨fun u w : J'' ↦ G.Adj u w⟩ : Digraph J'') := by
      intro w hw
      have hlift : ∀ p q : J'', TransGen (fun u v : J'' ↦ G.Adj u v) p q →
          TransGen (fun u v : J' ↦ G.Adj u v) ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
        intro p q hpq
        induction hpq with
        | single h => exact TransGen.single h
        | tail _ h ih' => exact TransGen.tail ih' h
      exact hacyc' ⟨w.1, w.2.1⟩ (hlift w w hw)
    have hin'' : ∀ u w, w ∈ J'' → G.Adj u w → u ∈ I ∪ J'' := by
      intro u w hw hadj
      rcases hin' u w hw.1 hadj with huI | huJ
      · exact Or.inl huI
      · refine Or.inr ⟨huJ, fun hua ↦ ?_⟩
        subst hua; exact hasink ⟨w, hw.1⟩ hadj
    obtain ⟨z1, hext1, hfix1, huniq1, hconv1⟩ := ih J'' hcard'' hdisj'' hacyc'' hin''
    let K : Set V := I ∪ J''
    have haK : ∀ u, G.Adj u a → u ∈ K := by
      intro u hadj
      rcases hin' u a ha hadj with huI | huJ
      · exact Or.inl huI
      · refine Or.inr ⟨huJ, fun hua ↦ ?_⟩
        rw [hua] at hadj; exact hacyc' ⟨a, ha⟩ (TransGen.single hadj)
    have ha_notMem_K : a ∉ K := by
      rintro (haI | ⟨-, hne⟩)
      · exact hdisj'.le_bot ⟨haI, ha⟩
      · exact hne rfl
    let x0 : V → Bool := fun u ↦ if h : u ∈ K then z1 ⟨u, h⟩ else false
    have hx0 : ExtendsOn K x0 z1 := fun w ↦ by simp [x0, w.2]
    let z2 : ↥(I ∪ J') → Bool := fun w ↦
      if h : w.1 ∈ K then z1 ⟨w.1, h⟩ else f x0 a
    have hval_a : ∀ x : V → Bool, ExtendsOn K x z1 → f x a = f x0 a := by
      intro x hx
      apply depends_only_on_inNeighbors f a
      intro u hadj
      rw [hf] at hadj
      have huK := haK u hadj
      rw [hx ⟨u, huK⟩, hx0 ⟨u, huK⟩]
    have hsub : K ⊆ I ∪ J' := Set.union_subset_union_right I Set.sdiff_subset
    have hK_a : ∀ w ∈ I ∪ J', w ∈ K ∨ w = a := by
      intro w hw
      rcases hw with hwI | hwJ
      · exact Or.inl (Or.inl hwI)
      · by_cases hwa : w = a
        · exact Or.inr hwa
        · exact Or.inl (Or.inr ⟨hwJ, hwa⟩)
    refine ⟨z2, ?_, ?_, ?_, ?_⟩
    · intro w
      have hwK : w.1 ∈ K := Or.inl w.2
      simp only [z2, hwK, ↓reduceDIte]
      exact hext1 w
    · intro x hx w
      have hxK : ExtendsOn K x z1 := fun u ↦ by
        have := hx ⟨u.1, hsub u.2⟩
        simpa [z2, u.2] using this
      rcases hK_a w.1 w.2 with hwK | hwa
      · simpa [z2, hwK] using hfix1 x hxK ⟨w.1, hwK⟩
      · have hnot : w.1 ∉ K := hwa ▸ ha_notMem_K
        simp only [z2, hnot, ↓reduceDIte]
        rw [hwa]
        exact hval_a x hxK
    · intro z'' hext'' hfix''
      let z''K : K → Bool := fun w ↦ z'' ⟨w.1, hsub w.2⟩
      have hz''K_eq : z''K = z1 := by
        apply huniq1 z''K (fun w ↦ hext'' w)
        intro x hx w
        rcases w.2 with hwI | hwJ
        · have hxI : ExtendsOn I x z := fun u ↦ by
            have := hx ⟨u.1, Or.inl u.2⟩
            simpa [z''K, hext'' u] using this
          exact (hz x hxI ⟨w.1, hwI⟩).trans (hext'' ⟨w.1, hwI⟩).symm
        · let x1 : V → Bool := Function.update x a (z'' ⟨a, Or.inr ha⟩)
          have hx1 : ExtendsOn (I ∪ J') x1 z'' := fun u ↦ by
            rcases hK_a u.1 u.2 with huK | hua
            · have hne : u.1 ≠ a := fun h ↦ ha_notMem_K (h ▸ huK)
              simp only [x1, Function.update_of_ne hne]
              exact hx ⟨u.1, huK⟩
            · simp only [x1, hua, Function.update_self]
              congr 1; exact Subtype.ext hua.symm
          have hfx1 : f x1 w.1 = z''K w := hfix'' x1 hx1 ⟨w.1, hsub (Or.inr hwJ)⟩
          rw [← hfx1]
          apply depends_only_on_inNeighbors f w.1
          intro u hadj
          rw [hf] at hadj
          have hne : u ≠ a := fun h ↦ hasink ⟨w.1, hwJ.1⟩ (h ▸ hadj)
          simp [x1, hne]
      funext w
      rcases hK_a w.1 w.2 with hwK | hwa
      · have := congrFun hz''K_eq ⟨w.1, hwK⟩
        simpa [z2, z''K, hwK] using this
      · have hnot : w.1 ∉ K := hwa ▸ ha_notMem_K
        simp only [z2, hnot, ↓reduceDIte]
        let x1 : V → Bool := Function.update x0 a (z'' ⟨a, Or.inr ha⟩)
        have hx1 : ExtendsOn (I ∪ J') x1 z'' := fun u ↦ by
          rcases hK_a u.1 u.2 with huK | hua
          · have hne : u.1 ≠ a := fun h ↦ ha_notMem_K (h ▸ huK)
            have := congrFun hz''K_eq ⟨u.1, huK⟩
            simpa [x1, Function.update_of_ne hne, x0, huK, z''K] using this.symm
          · simp only [x1, hua, Function.update_self]
            congr 1; exact Subtype.ext hua.symm
        have hfx1 : f x1 w.1 = z'' w := hfix'' x1 hx1 w
        rw [← hfx1, hwa]
        apply depends_only_on_inNeighbors f a
        intro u hadj
        rw [hf] at hadj
        have hne : u ≠ a := fun h ↦ ha_notMem_K (h ▸ haK u hadj)
        simp [x1, hne]
    · intro x hx t ht w
      have hconv_prev : ExtendsOn K (f^[t - 1] x) z1 := hconv1 x hx (t - 1) (by omega)
      have hsucc : f^[t] x = f (f^[t - 1] x) := by
        rw [← Function.iterate_succ_apply' f (t - 1) x]; congr 1; omega
      rw [hsucc]
      rcases hK_a w.1 w.2 with hwK | hwa
      · simpa [z2, hwK] using hfix1 _ hconv_prev ⟨w.1, hwK⟩
      · have hnot : w.1 ∉ K := hwa ▸ ha_notMem_K
        simp only [z2, hnot, ↓reduceDIte]
        rw [hwa]
        exact hval_a _ hconv_prev

/-- **Global Robert's Theorem**: if `G` is acyclic, then every Boolean network `f ∈ F(G)` has a
unique fixed point, to which every configuration converges. -/
theorem robert_global {V : Type u} [Finite V] {G : Digraph V} (hacyc : IsAcyclicDigraph G)
    {f : (V → Bool) → (V → Bool)} (hf : f ∈ NetworksOver G) :
    ∃! x : V → Bool, f x = x := by
  have hdisj : Disjoint (∅ : Set V) Set.univ := Set.empty_disjoint _
  have hz : IsFixedBy f (fun w : (∅ : Set V) ↦ False.elim w.2) := fun _ _ w ↦ False.elim w.2
  have hacyc' : IsAcyclicDigraph (⟨fun u w : (Set.univ : Set V) ↦ G.Adj u w⟩ :
      Digraph (Set.univ : Set V)) := fun w hw ↦ hacyc w.1 <| by
    suffices ∀ a b : (Set.univ : Set V),
        TransGen (fun u w : (Set.univ : Set V) ↦ G.Adj u w) a b → TransGen G.Adj a.1 b.1 from
      this w w hw
    intro a b hab
    induction hab with
    | single h => exact TransGen.single h
    | tail _ h ih => exact TransGen.tail ih h
  obtain ⟨z', -, hfix', huniq', -⟩ := robert_local hdisj hf hz hacyc' (fun u _ _ _ ↦ Or.inr trivial)
  let x : V → Bool := fun w ↦ z' ⟨w, Or.inr trivial⟩
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · funext w
    exact hfix' x (fun u ↦ by simp [x]) ⟨w, Or.inr trivial⟩
  · let zy : ↥((∅ : Set V) ∪ Set.univ) → Bool := fun w ↦ y w.1
    have hzy : zy = z' := huniq' zy (fun w ↦ False.elim w.2) (fun u hu w ↦ by
      have huy : u = y := funext fun v ↦ hu ⟨v, Or.inr trivial⟩
      subst huy; exact congrFun hy w.1)
    funext w
    exact congrFun hzy ⟨w, Or.inr trivial⟩

/-! ### Chordless cycles and contexts -/

/-- A digraph `G` is strongly connected if every vertex reaches every other vertex. -/
@[expose]
def IsStronglyConnected {V : Type u} (G : Digraph V) : Prop :=
  ∀ a b : V, ReflTransGen G.Adj a b

/-- A directed chordless cycle of length `ℓ ≥ 1` in `G` given by its cyclic vertex ordering `a`. -/
@[expose]
def IsChordlessCycle {V : Type u} (G : Digraph V) (ℓ : ℕ) (a : Fin ℓ → V) : Prop :=
  0 < ℓ ∧ Function.Injective a ∧ ∀ i j : Fin ℓ, G.Adj (a i) (a j) ↔ j.val = (i.val + 1) % ℓ

/-- A digraph `G` is a cycle digraph if all vertices form a single chordless directed cycle. -/
@[expose]
def IsCycleDigraph {V : Type u} (G : Digraph V) : Prop :=
  ∃ (ℓ : ℕ) (a : Fin ℓ → V), 0 < ℓ ∧ Function.Bijective a ∧
    ∀ i j : Fin ℓ, G.Adj (a i) (a j) ↔ j.val = (i.val + 1) % ℓ

/-- Predecessor index `(i + ℓ - 1) % ℓ` on `Fin ℓ` (for `ℓ > 0`). -/
def finPred {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ hℓ⟩

@[simp]
theorem finPred_succ_mod {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) :
    ((finPred hℓ i).val + 1) % ℓ = i.val := by
  have hi := i.isLt
  simp only [finPred]
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
      Nat.sub_add_cancel (by omega : 1 ≤ ℓ), Nat.mod_self]
  · have : (i.val + ℓ - 1) % ℓ = i.val - 1 := by
      have h1 : i.val + ℓ - 1 = (i.val - 1) + ℓ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

/-- `I` is a valid context vertex set for the cycle `J` in `G` if `I ∩ J = ∅` and all external
in-neighbors of `J` lie in `I`. -/
@[expose]
def IsContextSet {V : Type u} (G : Digraph V) (I J : Set V) : Prop :=
  Disjoint I J ∧ ∀ u w, w ∈ J → u ∉ J → G.Adj u w → u ∈ I

/-- `z` on `I` is an acyclic context for chordless cycle `a` if some cycle vertex is fixed to a
constant under `f` on all extensions of `z`. -/
@[expose]
def IsAcyclicContext {V : Type u} (f : (V → Bool) → (V → Bool)) {ℓ : ℕ} (a : Fin ℓ → V)
    {I : Set V} (z : I → Bool) : Prop :=
  ∃ (i : Fin ℓ) (β : Bool), ∀ x : V → Bool, ExtendsOn I x z → f x (a i) = β

/-- `z` on `I` is a functionality context with signature `α` for chordless cycle `a`. -/
@[expose]
def IsFunctionalityContext {V : Type u} (f : (V → Bool) → (V → Bool)) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → V) {I : Set V} (z : I → Bool) (α : Fin ℓ → Bool) : Prop :=
  ∀ (i : Fin ℓ) (x : V → Bool), ExtendsOn I x z →
    f x (a i) = xor (x (a (finPred hℓ i))) (α i)

/-- `z` is a positive context for `a` if it is a functionality context with even signature. -/
@[expose]
def IsPositiveContext {V : Type u} (f : (V → Bool) → (V → Bool)) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → V) {I : Set V} (z : I → Bool) : Prop :=
  ∃ α : Fin ℓ → Bool, IsFunctionalityContext f hℓ a z α ∧
    parityBool Finset.univ α = false

/-- `z` is a negative context for `a` if it is a functionality context with odd signature. -/
@[expose]
def IsNegativeContext {V : Type u} (f : (V → Bool) → (V → Bool)) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → V) {I : Set V} (z : I → Bool) : Prop :=
  ∃ α : Fin ℓ → Bool, IsFunctionalityContext f hℓ a z α ∧
    parityBool Finset.univ α = true

/-- **Context trichotomy**: every context for a chordless cycle is either acyclic, positive, or
negative (and these three cases are mutually exclusive). -/
theorem context_trichotomy {V : Type u} [Finite V] {G : Digraph V} {f : (V → Bool) → (V → Bool)}
    (hf : f ∈ NetworksOver G) {ℓ : ℕ} {a : Fin ℓ → V} (hC : IsChordlessCycle G ℓ a)
    {I : Set V} (hctx : IsContextSet G I (Set.range a)) (z : I → Bool) :
    (IsAcyclicContext f a z ∨ IsPositiveContext f hC.1 a z ∨ IsNegativeContext f hC.1 a z) ∧
    ¬ (IsAcyclicContext f a z ∧ IsPositiveContext f hC.1 a z) ∧
    ¬ (IsAcyclicContext f a z ∧ IsNegativeContext f hC.1 a z) ∧
    ¬ (IsPositiveContext f hC.1 a z ∧ IsNegativeContext f hC.1 a z) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let xBase : Bool → Fin ℓ → V → Bool := fun b i w ↦
    if h : w ∈ I then z ⟨w, h⟩ else if w = a (finPred hC.1 i) then b else false
  have hxBase_ext (b : Bool) (i : Fin ℓ) : ExtendsOn I (xBase b i) z := fun w ↦ by
    simp [xBase, w.2]
  have hdep (i : Fin ℓ) (x : V → Bool) (hx : ExtendsOn I x z) :
      f x (a i) = f (xBase (x (a (finPred hC.1 i))) i) (a i) := by
    apply depends_only_on_inNeighbors f (a i)
    intro u hadj
    rw [hf] at hadj
    by_cases huJ : u ∈ Set.range a
    · obtain ⟨j, rfl⟩ := huJ
      have hji : i.val = (j.val + 1) % ℓ := (hC.2.2 j i).1 hadj
      have hj_eq : j = finPred hC.1 i := by
        apply Fin.ext
        have hjlt := j.isLt
        have hilt := i.isLt
        simp only [finPred]
        rw [hji]
        by_cases h1 : j.val + 1 = ℓ
        · rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < ℓ),
            show j.val + 1 + ℓ - 1 = j.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      subst hj_eq
      have hnotI : a (finPred hC.1 i) ∉ I := fun hI ↦ hctx.1.le_bot ⟨hI, ⟨_, rfl⟩⟩
      simp [xBase, hnotI]
    · have huI : u ∈ I := hctx.2 u (a i) ⟨i, rfl⟩ huJ hadj
      simp [xBase, huI, hx ⟨u, huI⟩]
  have hfunc_or : IsAcyclicContext f a z ∨ ∃ α, IsFunctionalityContext f hC.1 a z α := by
    by_cases h : ∃ i : Fin ℓ, f (xBase false i) (a i) = f (xBase true i) (a i)
    · left
      obtain ⟨i, hi⟩ := h
      refine ⟨i, f (xBase false i) (a i), fun x hx ↦ ?_⟩
      rw [hdep i x hx]
      cases x (a (finPred hC.1 i)) <;> [rfl; exact hi.symm]
    · right
      push Not at h
      refine ⟨fun i ↦ f (xBase false i) (a i), fun i x hx ↦ ?_⟩
      rw [hdep i x hx]
      have hne := h i
      clear hdep h
      cases h0 : f (xBase false i) (a i) <;> cases h1 : f (xBase true i) (a i) <;>
        cases hx0 : x (a (finPred hC.1 i)) <;> simp_all
  have hnot_ac_func : ∀ α, ¬ (IsAcyclicContext f a z ∧ IsFunctionalityContext f hC.1 a z α) := by
    rintro α ⟨⟨i, β, hβ⟩, hfun⟩
    have h0 := hβ (xBase false i) (hxBase_ext false i)
    have h1 := hβ (xBase true i) (hxBase_ext true i)
    rw [hfun i _ (hxBase_ext false i)] at h0
    rw [hfun i _ (hxBase_ext true i)] at h1
    have hnotI : a (finPred hC.1 i) ∉ I := fun hI ↦ hctx.1.le_bot ⟨hI, ⟨_, rfl⟩⟩
    simp only [xBase, hnotI, ↓reduceDIte, ↓reduceIte] at h0 h1
    cases α i <;> simp_all
  have hfunc_uniq : ∀ α₁ α₂, IsFunctionalityContext f hC.1 a z α₁ →
      IsFunctionalityContext f hC.1 a z α₂ → α₁ = α₂ := by
    intro α₁ α₂ h1 h2
    funext i
    have e1 := h1 i (xBase false i) (hxBase_ext false i)
    have e2 := h2 i (xBase false i) (hxBase_ext false i)
    have hnotI : a (finPred hC.1 i) ∉ I := fun hI ↦ hctx.1.le_bot ⟨hI, ⟨_, rfl⟩⟩
    simp only [xBase, hnotI, ↓reduceDIte, ↓reduceIte, Bool.false_xor] at e1 e2
    exact e1.symm.trans e2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hfunc_or with hac | ⟨α, hα⟩
    · exact Or.inl hac
    · cases hp : parityBool Finset.univ α
      · exact Or.inr (Or.inl ⟨α, hα, hp⟩)
      · exact Or.inr (Or.inr ⟨α, hα, hp⟩)
  · rintro ⟨hac, α, hα, -⟩; exact hnot_ac_func α ⟨hac, hα⟩
  · rintro ⟨hac, α, hα, -⟩; exact hnot_ac_func α ⟨hac, hα⟩
  · rintro ⟨⟨α₁, hα₁, hp₁⟩, ⟨α₂, hα₂, hp₂⟩⟩
    rw [hfunc_uniq α₁ α₂ hα₁ hα₂] at hp₁
    rw [hp₁] at hp₂
    cases hp₂

/-- An acyclic context on a chordless cycle fixed by `f` extends uniquely to a fixed partial
configuration on `I ∪ range a`, to which `z` converges. -/
theorem acyclicContext_fixed_and_converges {V : Type u} [Finite V] {G : Digraph V}
    {f : (V → Bool) → (V → Bool)} (hf : f ∈ NetworksOver G) {ℓ : ℕ} {a : Fin ℓ → V}
    (hC : IsChordlessCycle G ℓ a) {I : Set V} (hctx : IsContextSet G I (Set.range a))
    {z : I → Bool} (hz : IsFixedBy f z) (hac : IsAcyclicContext f a z) :
    ∃ z' : ↥(I ∪ Set.range a) → Bool,
      (∀ w : I, z' ⟨w.1, Or.inl w.2⟩ = z w) ∧
      IsFixedBy f z' ∧
      (∀ z'' : ↥(I ∪ Set.range a) → Bool,
        (∀ w : I, z'' ⟨w.1, Or.inl w.2⟩ = z w) → IsFixedBy f z'' → z'' = z') ∧
      ConvergesTo f z z' := by
  classical
  obtain ⟨i₀, β₀, hβ₀⟩ := hac
  let I' : Set V := I ∪ {a i₀}
  let J' : Set V := Set.range a \ {a i₀}
  let z1 : I' → Bool := fun w ↦ if h : w.1 ∈ I then z ⟨w.1, h⟩ else β₀
  have hz1 : IsFixedBy f z1 := by
    intro x hx w
    have hxI : ExtendsOn I x z := fun u ↦ by
      have := hx ⟨u.1, Or.inl u.2⟩
      simpa [z1, u.2] using this
    rcases w.2 with hwI | hw0
    · simpa [z1, hwI] using hz x hxI ⟨w.1, hwI⟩
    · have hwa : w.1 = a i₀ := hw0
      have hnot : w.1 ∉ I := hwa ▸ fun hI ↦ hctx.1.le_bot ⟨hI, ⟨i₀, rfl⟩⟩
      simp only [z1, hnot, ↓reduceDIte]
      rw [hwa]
      exact hβ₀ x hxI
  have hdisj' : Disjoint I' J' := by
    rw [Set.disjoint_left]
    rintro w (hwI | hw0) ⟨hwJ, hne⟩
    · exact hctx.1.le_bot ⟨hwI, hwJ⟩
    · exact hne hw0
  have hacyc' : IsAcyclicDigraph (⟨fun u w : J' ↦ G.Adj u w⟩ : Digraph J') := by
    intro w hw
    let rank (j : Fin ℓ) : ℕ :=
      if i₀.val < j.val then j.val - i₀.val - 1 else j.val + ℓ - i₀.val - 1
    have hrank_inc : ∀ {u v : J'}, G.Adj u.1 v.1 →
        ∀ iu iv : Fin ℓ, u.1 = a iu → v.1 = a iv → rank iu < rank iv := by
      intro u v hadj iu iv hiu hiv
      rw [hiu, hiv, hC.2.2] at hadj
      have hiu_ne : iu ≠ i₀ := fun h ↦ u.2.2 (hiu.trans (congrArg a h))
      have hiv_ne : iv ≠ i₀ := fun h ↦ v.2.2 (hiv.trans (congrArg a h))
      have hiu_ne' : iu.val ≠ i₀.val := fun h ↦ hiu_ne (Fin.ext h)
      have hiv_ne' : iv.val ≠ i₀.val := fun h ↦ hiv_ne (Fin.ext h)
      have hlt_iu := iu.isLt
      have hlt_iv := iv.isLt
      have hlt_i0 := i₀.isLt
      simp only [rank]
      by_cases hwrap : iu.val + 1 = ℓ
      · have hiv0 : iv.val = 0 := by rw [hadj, hwrap, Nat.mod_self]
        split_ifs <;> omega
      · have hiv_succ : iv.val = iu.val + 1 := by
          rw [hadj, Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
    have hrank_tr : ∀ {u v : J'}, TransGen (fun p q : J' ↦ G.Adj p q) u v →
        ∀ iu iv : Fin ℓ, u.1 = a iu → v.1 = a iv → rank iu < rank iv := by
      intro u v htr
      induction htr with
      | single h => exact hrank_inc h
      | @tail q r _ hqr ih =>
        intro ip ir hip hir
        obtain ⟨iq, hiq⟩ := q.2.1
        exact (ih ip iq hip hiq.symm).trans (hrank_inc hqr iq ir hiq.symm hir)
    obtain ⟨iw, hiw⟩ := w.2.1
    exact lt_irrefl _ (hrank_tr hw iw iw hiw.symm hiw.symm)
  have hin' : ∀ u w, w ∈ J' → G.Adj u w → u ∈ I' ∪ J' := by
    intro u w hw hadj
    by_cases huJ : u ∈ Set.range a
    · by_cases hua : u = a i₀
      · exact Or.inl (Or.inr hua)
      · exact Or.inr ⟨huJ, hua⟩
    · exact Or.inl (Or.inl (hctx.2 u w hw.1 huJ hadj))
  obtain ⟨z2, hext2, hfix2, huniq2, hconv2⟩ := robert_local hdisj' hf hz1 hacyc' hin'
  have hset : I' ∪ J' = I ∪ Set.range a := by
    ext w
    simp only [I', J', Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    tauto
  let e : ↥(I ∪ Set.range a) ≃ ↥(I' ∪ J') :=
    { toFun := fun w ↦ ⟨w.1, hset.symm ▸ w.2⟩
      invFun := fun w ↦ ⟨w.1, hset ▸ w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let z' : ↥(I ∪ Set.range a) → Bool := z2 ∘ e
  refine ⟨z', ?_, ?_, ?_, ?_⟩
  · intro w
    have := hext2 ⟨w.1, Or.inl w.2⟩
    simpa [z', e, z1, w.2] using this
  · intro x hx w
    have hx' : ExtendsOn (I' ∪ J') x z2 := fun u ↦ by
      have := hx ⟨u.1, hset ▸ u.2⟩
      simpa [z', e] using this
    exact hfix2 x hx' (e w)
  · intro z'' hext'' hfix''
    have h2 : z'' ∘ e.symm = z2 := by
      apply huniq2 (z'' ∘ e.symm)
      · intro w
        rcases w.2 with hwI | hw0
        · simpa [e, z1, hwI] using hext'' ⟨w.1, hwI⟩
        · have hwa : w.1 = a i₀ := hw0
          have hnot : w.1 ∉ I := hwa ▸ fun hI ↦ hctx.1.le_bot ⟨hI, ⟨i₀, rfl⟩⟩
          simp only [Function.comp_apply, z1, hnot, ↓reduceDIte]
          let x0 : V → Bool := fun u ↦
            if h : u ∈ I ∪ Set.range a then z'' ⟨u, h⟩ else false
          have hx0_I : ExtendsOn I x0 z := fun u ↦ by
            simp only [x0, show u.1 ∈ I ∪ Set.range a from Or.inl u.2, ↓reduceDIte]
            exact hext'' u
          have hfx0 := hfix'' x0 (fun u ↦ by simp only [x0, u.2, ↓reduceDIte])
            ⟨a i₀, Or.inr ⟨i₀, rfl⟩⟩
          have hweq : e.symm ⟨w.1, Or.inl w.2⟩ = ⟨a i₀, Or.inr ⟨i₀, rfl⟩⟩ := Subtype.ext hwa
          rw [hweq]
          exact hfx0.symm.trans (hβ₀ x0 hx0_I)
      · intro x hx w
        exact hfix'' x (fun u ↦ hx (e u)) (e.symm w)
    funext w
    have := congrFun h2 (e w)
    simpa [z'] using this
  · intro x hx
    refine ⟨J'.ncard + 2, by omega, fun w ↦ ?_⟩
    have hx1 : ExtendsOn I' (f x) z1 := fun u ↦ by
      rcases u.2 with huI | hu0
      · simpa [z1, huI] using hz x hx ⟨u.1, huI⟩
      · have hua : u.1 = a i₀ := hu0
        have hnot : u.1 ∉ I := hua ▸ fun hI ↦ hctx.1.le_bot ⟨hI, ⟨i₀, rfl⟩⟩
        simp only [z1, hnot, ↓reduceDIte]
        rw [hua]
        exact hβ₀ x hx
    have hconv := hconv2 (f x) hx1 (J'.ncard + 1) le_rfl (e w)
    rw [show J'.ncard + 2 = (J'.ncard + 1) + 1 by omega, Function.iterate_succ_apply]
    exact hconv

private theorem prefixParity_step {ℓ : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ → Bool) (i : Fin ℓ) :
    let p : Fin ℓ → Bool := fun k ↦
      parityBool (Finset.univ.filter fun j : Fin ℓ ↦ j.val ≤ k.val) α
    xor (p (finPred hℓ i)) (α i) =
      if i.val = 0 then xor (parityBool Finset.univ α) (p i) else p i := by
  classical
  intro p
  by_cases h0 : i.val = 0
  · have hpred : Finset.univ.filter (fun j : Fin ℓ ↦ j.val ≤ (finPred hℓ i).val) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, finPred, h0, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      have := j.isLt
      omega
    have hcur : Finset.univ.filter (fun j : Fin ℓ ↦ j.val ≤ i.val) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h0]
      exact ⟨fun hj ↦ Fin.ext (by omega), fun hj ↦ by rw [hj, h0]⟩
    simp only [h0, ↓reduceIte]
    dsimp only [p]
    rw [hpred, hcur, parityBool_singleton, Bool.xor_comm]
  · have hpred_val : (finPred hℓ i).val = i.val - 1 := by
      simp only [finPred]
      have hi := i.isLt
      rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hnot : i ∉ Finset.univ.filter (fun j : Fin ℓ ↦ j.val ≤ (finPred hℓ i).val) := by
      simp [hpred_val]; omega
    have hins : insert i (Finset.univ.filter (fun j : Fin ℓ ↦ j.val ≤ (finPred hℓ i).val)) =
        Finset.univ.filter (fun j : Fin ℓ ↦ j.val ≤ i.val) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val]
      constructor
      · rintro (rfl | hj)
        · exact le_rfl
        · omega
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr (by have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega)
    simp only [h0, ↓reduceIte, p]
    rw [← hins, parityBool_insert hnot, Bool.xor_comm]

/-- Iteration formula for a functionality context on a chordless cycle: after `ℓ` steps, every cycle
vertex is XORed with the total parity of the signature `α`. -/
theorem functionalityContext_iterate_length {V : Type u} {f : (V → Bool) → (V → Bool)}
    {ℓ : ℕ} (hℓ : 0 < ℓ) {a : Fin ℓ → V} {I : Set V} {z : I → Bool} {α : Fin ℓ → Bool}
    (hz : IsFixedBy f z) (hfun : IsFunctionalityContext f hℓ a z α)
    {x : V → Bool} (hx : ExtendsOn I x z) :
    ∀ i : Fin ℓ, f^[ℓ] x (a i) = xor (x (a i)) (parityBool Finset.univ α) := by
  classical
  let p : Fin ℓ → Bool := fun k ↦
    parityBool (Finset.univ.filter fun j : Fin ℓ ↦ j.val ≤ k.val) α
  let δ : Bool := parityBool Finset.univ α
  let g (y : Fin ℓ → Bool) (i : Fin ℓ) : Bool :=
    if i.val = 0 then xor (y (finPred hℓ i)) δ else y (finPred hℓ i)
  have hstep_conj (t : ℕ) (i : Fin ℓ) :
      xor (f^[t + 1] x (a i)) (p i) = g (fun k ↦ xor (f^[t] x (a k)) (p k)) i := by
    rw [Function.iterate_succ_apply']
    have hxt : ExtendsOn I (f^[t] x) z := isFixedBy_iterate hz t hx
    rw [hfun i (f^[t] x) hxt]
    have hps : xor (p (finPred hℓ i)) (α i) =
        if i.val = 0 then xor δ (p i) else p i := prefixParity_step hℓ α i
    dsimp only [g]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at hps ⊢
      have h1 : xor (xor (f^[t] x (a (finPred hℓ i))) (α i)) (p i) =
          xor (f^[t] x (a (finPred hℓ i))) (xor (α i) (p i)) := Bool.xor_assoc _ _ _
      rw [h1]
      have h2 : xor (α i) (p i) = xor (p (finPred hℓ i)) δ := by
        revert hps
        cases p (finPred hℓ i) <;> cases α i <;> cases δ <;> cases p i <;> decide
      rw [h2, ← Bool.xor_assoc]
    · simp only [h0, ↓reduceIte] at hps ⊢
      rw [Bool.xor_assoc, ← hps]
      cases f^[t] x (a (finPred hℓ i)) <;> cases α i <;> cases p (finPred hℓ i) <;> decide
  have hconj (t : ℕ) (i : Fin ℓ) :
      xor (f^[t] x (a i)) (p i) = g^[t] (fun k ↦ xor (x (a k)) (p k)) i := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [hstep_conj t i, Function.iterate_succ_apply']
      have hfun_eq : (fun k ↦ xor (f^[t] x (a k)) (p k)) = g^[t] (fun k ↦ xor (x (a k)) (p k)) :=
        funext ih
      rw [hfun_eq]
  have hgt (t : ℕ) (ht : t ≤ ℓ) (y : Fin ℓ → Bool) (i : Fin ℓ) :
      g^[t] y i =
        if h : t ≤ i.val then y ⟨i.val - t, by omega⟩
        else xor (y ⟨i.val + ℓ - t, by have := i.isLt; omega⟩) δ := by
    induction t generalizing i with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [g]
      by_cases h0 : i.val = 0
      · have hnot : ¬ (t + 1 ≤ 0) := by omega
        simp only [h0, ↓reduceIte, hnot, ↓reduceDIte]
        have hle : t ≤ (finPred hℓ i).val := by
          simp only [finPred, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
          omega
        rw [ih (by omega) (finPred hℓ i)]
        simp only [hle, ↓reduceDIte]
        congr 2
        apply Fin.ext
        simp only [finPred, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
        omega
      · simp only [h0, ↓reduceIte]
        have hpred_val : (finPred hℓ i).val = i.val - 1 := by
          simp only [finPred]
          have hi := i.isLt
          rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [ih (by omega) (finPred hℓ i)]
        by_cases hle : t + 1 ≤ i.val
        · have hle' : t ≤ (finPred hℓ i).val := by omega
          simp only [hle', hle, ↓reduceDIte]
          congr 1; apply Fin.ext; simp [hpred_val]; omega
        · have hle' : ¬ t ≤ (finPred hℓ i).val := by omega
          simp only [hle', hle, ↓reduceDIte]
          congr 2; apply Fin.ext; simp [hpred_val]; omega
  intro i
  have h1 := hconj ℓ i
  have hlt_i : ¬ (ℓ ≤ i.val) := by have := i.isLt; omega
  rw [hgt ℓ le_rfl _ i] at h1
  simp only [hlt_i, ↓reduceDIte] at h1
  have hi_eq : (⟨i.val + ℓ - ℓ, by have := i.isLt; omega⟩ : Fin ℓ) = i :=
    Fin.ext (by simp)
  rw [hi_eq] at h1
  revert h1
  dsimp only [δ]
  cases f^[ℓ] x (a i) <;> cases x (a i) <;> cases p i <;> cases parityBool Finset.univ α <;> decide

/-- A positive context on a chordless cycle fixed by `f` admits exactly two distinct fixed partial
configurations on `I ∪ range a` extending `z`. -/
theorem positiveContext_two_fixed {V : Type u} {G : Digraph V}
    {f : (V → Bool) → (V → Bool)} {ℓ : ℕ} {a : Fin ℓ → V}
    (hC : IsChordlessCycle G ℓ a) {I : Set V} (hctx : IsContextSet G I (Set.range a))
    {z : I → Bool} (hz : IsFixedBy f z) (hpos : IsPositiveContext f hC.1 a z) :
    ∃ z₀ z₁ : ↥(I ∪ Set.range a) → Bool,
      z₀ ≠ z₁ ∧
      (∀ w : I, z₀ ⟨w.1, Or.inl w.2⟩ = z w) ∧
      (∀ w : I, z₁ ⟨w.1, Or.inl w.2⟩ = z w) ∧
      IsFixedBy f z₀ ∧
      IsFixedBy f z₁ ∧
      ∀ z'' : ↥(I ∪ Set.range a) → Bool,
        (∀ w : I, z'' ⟨w.1, Or.inl w.2⟩ = z w) → IsFixedBy f z'' → z'' = z₀ ∨ z'' = z₁ := by
  classical
  obtain ⟨α, hfun, hpar⟩ := hpos
  let p : Fin ℓ → Bool := fun k ↦
    parityBool (Finset.univ.filter fun j : Fin ℓ ↦ j.val ≤ k.val) α
  have hp_step (i : Fin ℓ) : xor (p (finPred hC.1 i)) (α i) = p i := by
    have hps : xor (p (finPred hC.1 i)) (α i) =
        if i.val = 0 then xor (parityBool Finset.univ α) (p i) else p i :=
      prefixParity_step hC.1 α i
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, hpar, Bool.false_xor] at hps; exact hps
    · simp only [h0, ↓reduceIte] at hps; exact hps
  let mkZ (c : Bool) : ↥(I ∪ Set.range a) → Bool := fun w ↦
    if h : w.1 ∈ I then z ⟨w.1, h⟩
    else xor c (p (Classical.choose (w.2.resolve_left h)))
  have hmkZ_a (c : Bool) (i : Fin ℓ) : mkZ c ⟨a i, Or.inr ⟨i, rfl⟩⟩ = xor c (p i) := by
    have hnotI : a i ∉ I := fun hI ↦ hctx.1.le_bot ⟨hI, ⟨i, rfl⟩⟩
    simp only [mkZ, hnotI, ↓reduceDIte]
    have hch : Classical.choose (show a i ∈ Set.range a from ⟨i, rfl⟩) = i :=
      hC.2.1 (Classical.choose_spec (show a i ∈ Set.range a from ⟨i, rfl⟩))
    rw [hch]
  have hmkZ_fix (c : Bool) : IsFixedBy f (mkZ c) := by
    intro x hx w
    have hxI : ExtendsOn I x z := fun u ↦ by
      have := hx ⟨u.1, Or.inl u.2⟩
      simpa [mkZ, u.2] using this
    rcases w.2 with hwI | ⟨i, hi⟩
    · simpa [mkZ, hwI] using hz x hxI ⟨w.1, hwI⟩
    · have hweq : w = ⟨a i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
      rw [hweq, hmkZ_a, hfun i x hxI]
      have hprev := hx ⟨a (finPred hC.1 i), Or.inr ⟨finPred hC.1 i, rfl⟩⟩
      rw [hmkZ_a] at hprev
      rw [hprev, Bool.xor_assoc, hp_step i]
  refine ⟨mkZ false, mkZ true, ?_, ?_, ?_, hmkZ_fix false, hmkZ_fix true, ?_⟩
  · intro heq
    have := congrFun heq ⟨a ⟨0, hC.1⟩, Or.inr ⟨⟨0, hC.1⟩, rfl⟩⟩
    rw [hmkZ_a, hmkZ_a] at this
    cases p ⟨0, hC.1⟩ <;> simp at this
  · intro w; simp [mkZ, w.2]
  · intro w; simp [mkZ, w.2]
  · intro z'' hext'' hfix''
    let x0 : V → Bool := fun u ↦ if h : u ∈ I ∪ Set.range a then z'' ⟨u, h⟩ else false
    have hx0 : ExtendsOn (I ∪ Set.range a) x0 z'' := fun u ↦ by simp only [x0, u.2, ↓reduceDIte]
    have hx0I : ExtendsOn I x0 z := fun u ↦ by
      have := hx0 ⟨u.1, Or.inl u.2⟩
      simpa [hext'' u] using this
    have hz''_step (i : Fin ℓ) :
        z'' ⟨a i, Or.inr ⟨i, rfl⟩⟩ = xor (z'' ⟨a (finPred hC.1 i), Or.inr ⟨_, rfl⟩⟩) (α i) := by
      have h1 := hfix'' x0 hx0 ⟨a i, Or.inr ⟨i, rfl⟩⟩
      rw [hfun i x0 hx0I] at h1
      simpa [hx0 ⟨a (finPred hC.1 i), Or.inr ⟨_, rfl⟩⟩] using h1.symm
    let c : Bool := xor (z'' ⟨a ⟨0, hC.1⟩, Or.inr ⟨⟨0, hC.1⟩, rfl⟩⟩) (p ⟨0, hC.1⟩)
    have hmatch : ∀ k : ℕ, (hk : k < ℓ) →
        z'' ⟨a ⟨k, hk⟩, Or.inr ⟨⟨k, hk⟩, rfl⟩⟩ = xor c (p ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [c, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      | succ k ih =>
        intro hk
        have hpred : finPred hC.1 ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
          apply Fin.ext
          simp only [finPred]
          rw [show k + 1 + ℓ - 1 = k + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := hz''_step ⟨k + 1, hk⟩
        rw [hpred, ih (by omega)] at hstep
        rw [hstep, Bool.xor_assoc]
        have := hp_step ⟨k + 1, hk⟩
        rw [hpred] at this
        rw [this]
    have heq : z'' = mkZ c := by
      funext w
      rcases w.2 with hwI | ⟨i, hi⟩
      · simpa [mkZ, hwI] using hext'' ⟨w.1, hwI⟩
      · have hweq : w = ⟨a i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
        rw [hweq, hmkZ_a]
        exact hmatch i.val i.isLt
    rcases Bool.eq_false_or_eq_true c with hc | hc <;> simp [heq, hc]

private theorem minimal_period_divides_of_periodic_seq {seq : ℕ → Bool} {p ℓ : ℕ}
    (hp : 0 < p) (hℓ : 0 < ℓ) (hper_p : ∀ t, seq (t + p) = seq t)
    (hper_2l : ∀ t, seq (t + 2 * ℓ) = seq t) (hneq : seq ℓ ≠ seq 0) :
    ∃ q d : ℕ, 0 < q ∧ 0 < d ∧ p = q * d ∧ d ∣ 2 * ℓ ∧ ¬ (d ∣ ℓ) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ ∀ t, seq (t + m) = seq t := ⟨2 * ℓ, by omega, hper_2l⟩
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_per : ∀ t, seq (t + d) = seq t := (Nat.find_spec hex).2
  have hd_mul : ∀ k t, seq (t + d * k) = seq t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Nat.mul_succ, ← Nat.add_assoc, hd_per, ih]
  have hd_dvd : ∀ m, (∀ t, seq (t + m) = seq t) → d ∣ m := by
    intro m hm
    by_contra hnot
    have hrem_pos : 0 < m % d := Nat.pos_of_ne_zero (fun h ↦ hnot (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : m % d < d := Nat.mod_lt m hd_pos
    have hrem_per : ∀ t, seq (t + m % d) = seq t := by
      intro t
      have := hd_mul (m / d) (t + m % d)
      rw [Nat.add_assoc, Nat.add_comm (m % d), Nat.div_add_mod] at this
      rw [← this, hm]
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_per⟩
  have hdp : d ∣ p := hd_dvd p hper_p
  have hd2l : d ∣ 2 * ℓ := hd_dvd (2 * ℓ) hper_2l
  have hndiv : ¬ (d ∣ ℓ) := by
    rintro ⟨k, hk⟩
    have := hd_mul k 0
    rw [Nat.zero_add, ← hk] at this
    exact hneq this
  obtain ⟨q, hq⟩ := hdp
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this; simp at hq; omega
  exact ⟨q, d, hq_pos, hd_pos, by rw [hq, Nat.mul_comm], hd2l, hndiv⟩

/-- A negative context on a chordless cycle fixed by `f` admits no fixed partial configuration on
`I ∪ range a` extending `z`, and every configuration extending `z` converges to a periodic
configuration whose minimal period is `q * d` with `d ∣ 2 * ℓ` and `¬ (d ∣ ℓ)`. -/
theorem negativeContext_period {V : Type u} [Finite V] {G : Digraph V}
    {f : (V → Bool) → (V → Bool)} {ℓ : ℕ} {a : Fin ℓ → V}
    (hC : IsChordlessCycle G ℓ a) {I : Set V} (_hctx : IsContextSet G I (Set.range a))
    {z : I → Bool} (hz : IsFixedBy f z) (hneg : IsNegativeContext f hC.1 a z) :
    (¬ ∃ z' : ↥(I ∪ Set.range a) → Bool,
        (∀ w : I, z' ⟨w.1, Or.inl w.2⟩ = z w) ∧ IsFixedBy f z') ∧
    (∀ x : V → Bool, ExtendsOn I x z →
      ∃ (k : ℕ) (x' : V → Bool), x' = f^[k] x ∧ ExtendsOn I x' z ∧
        x' ∈ Function.periodicPts f ∧
        ∃ q d : ℕ, 0 < q ∧ 0 < d ∧ Function.minimalPeriod f x' = q * d ∧
          d ∣ 2 * ℓ ∧ ¬ (d ∣ ℓ)) := by
  classical
  obtain ⟨α, hfun, hpar⟩ := hneg
  constructor
  · rintro ⟨z', hext', hfix'⟩
    let x0 : V → Bool := fun u ↦ if h : u ∈ I ∪ Set.range a then z' ⟨u, h⟩ else false
    have hx0 : ExtendsOn (I ∪ Set.range a) x0 z' := fun u ↦ by simp only [x0, u.2, ↓reduceDIte]
    have hx0I : ExtendsOn I x0 z := fun u ↦ by
      have := hx0 ⟨u.1, Or.inl u.2⟩
      simpa [hext' u] using this
    have hfix_x0 : ∀ t, ExtendsOn (I ∪ Set.range a) (f^[t] x0) z' :=
      fun t ↦ isFixedBy_iterate hfix' t hx0
    have h1 := functionalityContext_iterate_length hC.1 hz hfun hx0I ⟨0, hC.1⟩
    rw [hpar] at h1
    have h2 : f^[ℓ] x0 (a ⟨0, hC.1⟩) = x0 (a ⟨0, hC.1⟩) := by
      have := hfix_x0 ℓ ⟨a ⟨0, hC.1⟩, Or.inr ⟨⟨0, hC.1⟩, rfl⟩⟩
      have := this.trans (hx0 ⟨a ⟨0, hC.1⟩, Or.inr ⟨⟨0, hC.1⟩, rfl⟩⟩).symm
      exact this
    rw [h2] at h1
    cases x0 (a ⟨0, hC.1⟩) <;> simp at h1
  · intro x hx
    obtain ⟨m₁, m₂, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t ↦ f^[t] x)
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this m₂ m₁ hne.symm hEq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    let x' := f^[m₁] x
    have hx'_ext : ExtendsOn I x' z := isFixedBy_iterate hz m₁ hx
    have hper_pt : Function.IsPeriodicPt f (m₂ - m₁) x' := by
      change f^[m₂ - m₁] (f^[m₁] x) = f^[m₁] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hEq.symm
    have hx'_mem : x' ∈ Function.periodicPts f := ⟨m₂ - m₁, by omega, hper_pt⟩
    let p := Function.minimalPeriod f x'
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hx'_mem
    have hp_pt : Function.IsPeriodicPt f p x' := Function.isPeriodicPt_minimalPeriod f x'
    let i0 : Fin ℓ := ⟨0, hC.1⟩
    let seq : ℕ → Bool := fun t ↦ f^[t] x' (a i0)
    have hper_p : ∀ t, seq (t + p) = seq t := by
      intro t
      change f^[t + p] x' (a i0) = f^[t] x' (a i0)
      rw [Function.iterate_add_apply, hp_pt]
    have hper_l : ∀ t, seq (t + ℓ) = !seq t := by
      intro t
      change f^[t + ℓ] x' (a i0) = !f^[t] x' (a i0)
      rw [Nat.add_comm, Function.iterate_add_apply]
      have hxt : ExtendsOn I (f^[t] x') z := isFixedBy_iterate hz t hx'_ext
      have := functionalityContext_iterate_length hC.1 hz hfun hxt i0
      simpa [hpar] using this
    have hper_2l : ∀ t, seq (t + 2 * ℓ) = seq t := by
      intro t
      rw [show t + 2 * ℓ = (t + ℓ) + ℓ by omega, hper_l, hper_l, Bool.not_not]
    have hneq : seq ℓ ≠ seq 0 := by
      have := hper_l 0
      rw [Nat.zero_add] at this
      rw [this]
      cases seq 0 <;> simp
    obtain ⟨q, d, hq, hd, hpqd, hd2l, hndiv⟩ :=
      minimal_period_divides_of_periodic_seq hp_pos hC.1 hper_p hper_2l hneq
    exact ⟨m₁, x', rfl, hx'_ext, hx'_mem, q, d, hq, hd, hpqd, hd2l, hndiv⟩

end PaperLib.BooleanNetwork
