module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Logic.Relation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time Connected-Component Minimum-Vertex Representatives

Constructs and verifies (strictly under standard Lean axioms) a deterministic polynomial-time
iterative label-propagation algorithm computing canonical connected-component representatives on
finite vertex sets $\{0, \dots, N - 1\}$ equipped with an arbitrary Boolean adjacency relation
`adj : ℕ → ℕ → Bool`:

- `Computability.minDistStep` and `Computability.minDistIter`: synchronous relaxation over unary
  bit-string token arrays and `List ℕ` tables, propagating minimum vertex labels across the
  symmetrized adjacency relation `adj u v || adj v u`.
- `Computability.SymmAdjBelow` and `Computability.compMinRep`: exact convergence after `N` rounds
  to the unique minimum index reachable under `Relation.ReflTransGen (SymmAdjBelow adj N)`,
  stabilization for all rounds `s ≥ N`, idempotence, and characterization of connected-component
  equivalence (`compMinRep adj N u = compMinRep adj N v ↔ Relation.ReflTransGen ... u v`).
- `Computability.computableInPolyTime_minDistStep` and
  `Computability.computableInPolyTime_compMinRep`: deterministic polynomial-time computability
  built purely from finite-alphabet `ArrayMachine` bounded unary iteration combinators whenever
  `N` and `adj` are polynomial-time computable.

## Main declarations

- **Iterative minimum-label propagation**: `Computability.minDistStep`,
  `Computability.minDistStep_eq_map_encodeUnaryNat`, `Computability.minDistIter`,
  `Computability.length_minDistIter`, `Computability.minDistIter_getD_le_self`,
  `Computability.minDistIter_succ_le_adj`, `Computability.minDistIter_le_of_steps`.
- **Canonical component quotient representative**: `Computability.SymmAdjBelow`,
  `Computability.compMinRep`, `Computability.compMinRep_le_self`, `Computability.compMinRep_lt`,
  `Computability.compMinRep_of_ge`, `Computability.reflTransGen_symmAdjBelow_compMinRep`,
  `Computability.compMinRep_le_of_reflTransGen`, `Computability.minDistIter_getD_eq_compMinRep`,
  `Computability.compMinRep_eq_of_adj`, `Computability.compMinRep_eq_iff_reflTransGen`,
  `Computability.compMinRep_idem`.
- **Polynomial-time computability**: `Computability.computableInPolyTime_minDistStep`,
  `Computability.computableInPolyTime_compMinRep`.
-/

public section

namespace Computability

/-! ### Section 1: Iterative Minimum-Index Propagation -/

/-- One synchronous minimum-label relaxation round over a unary token bit-string `state` for vertex
set `{0, ..., N - 1}`: each `u < N` updates its label to the minimum of its current token and the
tokens of all `v < N` satisfying `adj u v || adj v u`. -/
def minDistStep (adj : ℕ → ℕ → Bool) (N : ℕ) (state : List Bool) : List Bool :=
  (List.range N).flatMap fun u ↦
    let curU := nthUnaryToken state u
    let best := (List.range N).foldl
      (fun acc v ↦ if adj u v || adj v u then min acc (nthUnaryToken state v) else acc) curU
    encodeUnaryNat best

lemma minDistStep_def (adj : ℕ → ℕ → Bool) (N : ℕ) (state : List Bool) :
    minDistStep adj N state =
      (List.range N).flatMap fun u ↦
        let curU := nthUnaryToken state u
        let best := (List.range N).foldl
          (fun acc v ↦ if adj u v || adj v u then min acc (nthUnaryToken state v) else acc) curU
        encodeUnaryNat best := by rfl

/-- Applying `minDistStep adj N` to an encoded token table `vals.flatMap encodeUnaryNat` computes
the exact folded minimum-label update and re-encodes each entry via `encodeUnaryNat`. -/
theorem minDistStep_eq_map_encodeUnaryNat (adj : ℕ → ℕ → Bool) (N : ℕ) (vals : List ℕ) :
    minDistStep adj N (vals.flatMap encodeUnaryNat) =
      ((List.range N).map fun u ↦
        (List.range N).foldl
          (fun acc v ↦ if adj u v || adj v u then min acc (vals.getD v 0) else acc)
          (vals.getD u 0)).flatMap encodeUnaryNat := by
  rw [minDistStep_def, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  dsimp only
  rw [nthUnaryToken_flatMap_encodeUnaryNat]
  congr 1
  generalize List.range N = vs
  generalize vals.getD u 0 = init
  induction vs generalizing init with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [List.foldl_cons]
    rw [nthUnaryToken_flatMap_encodeUnaryNat]
    exact ih _

/-- Integer-table trajectory of `s` synchronous minimum-label relaxation rounds on `{0, ..., N - 1}`
starting from the identity labelling `List.range N`. -/
def minDistIter (adj : ℕ → ℕ → Bool) (N : ℕ) : ℕ → List ℕ
  | 0 => List.range N
  | s + 1 =>
    let prev := minDistIter adj N s
    (List.range N).map fun u ↦
      (List.range N).foldl
        (fun acc v ↦ if adj u v || adj v u then min acc (prev.getD v 0) else acc)
        (prev.getD u 0)

@[simp, grind =]
lemma minDistIter_zero (adj : ℕ → ℕ → Bool) (N : ℕ) :
    minDistIter adj N 0 = List.range N := by rfl

@[simp, grind =]
lemma minDistIter_succ (adj : ℕ → ℕ → Bool) (N s : ℕ) :
    minDistIter adj N (s + 1) =
      let prev := minDistIter adj N s
      (List.range N).map fun u ↦
        (List.range N).foldl
          (fun acc v ↦ if adj u v || adj v u then min acc (prev.getD v 0) else acc)
          (prev.getD u 0) := by rfl

/-- Every round `minDistIter adj N s` has exact length `N`. -/
@[simp, grind =]
theorem length_minDistIter (adj : ℕ → ℕ → Bool) (N s : ℕ) :
    (minDistIter adj N s).length = N := by
  induction s with
  | zero => simp
  | succ _ _ => simp

private lemma foldl_min_le_init (p : ℕ → Bool) (f : ℕ → ℕ) (vs : List ℕ) (init : ℕ) :
    vs.foldl (fun acc v ↦ if p v then min acc (f v) else acc) init ≤ init := by
  induction vs generalizing init with
  | nil => exact le_rfl
  | cons v vs ih =>
    dsimp only [List.foldl_cons]
    split_ifs
    · exact (ih _).trans (Nat.min_le_left _ _)
    · exact ih _

/-- At every round `s` and every vertex `u < N`, `(minDistIter adj N s).getD u 0 ≤ u`. -/
theorem minDistIter_getD_le_self (adj : ℕ → ℕ → Bool) (N s : ℕ) {u : ℕ} (hu : u < N) :
    (minDistIter adj N s).getD u 0 ≤ u := by
  induction s with
  | zero =>
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hu]
  | succ s ih =>
    simp only [minDistIter_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    exact (foldl_min_le_init (fun v ↦ adj u v || adj v u)
      (fun v ↦ (minDistIter adj N s).getD v 0) (List.range N)
      ((minDistIter adj N s).getD u 0)).trans ih

/-- Across any symmetrized edge between `u < N` and `v < N`, round `s + 1` at `u` is bounded above
by round `s` at `v`. -/
theorem minDistIter_succ_le_adj (adj : ℕ → ℕ → Bool) (N s : ℕ) {u v : ℕ}
    (hu : u < N) (hv : v < N) (hadj : adj u v = true ∨ adj v u = true) :
    (minDistIter adj N (s + 1)).getD u 0 ≤ (minDistIter adj N s).getD v 0 := by
  simp only [minDistIter_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  have hcond : (adj u v || adj v u) = true := by
    rcases hadj with h | h <;> simp [h]
  have hmem : v ∈ List.range N := List.mem_range.mpr hv
  have hfold_mem : ∀ (vs : List ℕ) (init : ℕ), v ∈ vs →
      vs.foldl (fun acc w ↦ if adj u w || adj w u then min acc ((minDistIter adj N s).getD w 0)
        else acc) init ≤ (minDistIter adj N s).getD v 0 := by
    intro vs init hvs
    induction vs generalizing init with
    | nil => simp at hvs
    | cons w ws ihw =>
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hvs with rfl | hws
      · simp only [hcond, ↓reduceIte]
        exact (foldl_min_le_init (fun z ↦ adj u z || adj z u)
          (fun z ↦ (minDistIter adj N s).getD z 0) ws _).trans (Nat.min_le_right _ _)
      · exact ihw _ hws
  exact hfold_mem (List.range N) _ hmem

private lemma minDistIter_mono_steps (adj : ℕ → ℕ → Bool) (N s : ℕ) {u : ℕ} (hu : u < N) :
    (minDistIter adj N (s + 1)).getD u 0 ≤ (minDistIter adj N s).getD u 0 := by
  simp only [minDistIter_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  exact foldl_min_le_init (fun z ↦ adj u z || adj z u)
    (fun z ↦ (minDistIter adj N s).getD z 0) (List.range N) _

/-- Labels in `minDistIter adj N` are antitone in the round count `s`. -/
theorem minDistIter_le_of_steps (adj : ℕ → ℕ → Bool) (N : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {u : ℕ} (hu : u < N) :
    (minDistIter adj N s₂).getD u 0 ≤ (minDistIter adj N s₁).getD u 0 := by
  induction hs with
  | refl => exact le_rfl
  | step _ ih => exact (minDistIter_mono_steps adj N _ hu).trans ih

/-! ### Section 2: Symmetric Bounded Reachability and Component Representatives -/

/-- Symmetrized adjacency relation restricted to vertices strictly below `N`. -/
def SymmAdjBelow (adj : ℕ → ℕ → Bool) (N u v : ℕ) : Prop :=
  u < N ∧ v < N ∧ (adj u v = true ∨ adj v u = true)

lemma symmAdjBelow_def (adj : ℕ → ℕ → Bool) (N u v : ℕ) :
    SymmAdjBelow adj N u v = (u < N ∧ v < N ∧ (adj u v = true ∨ adj v u = true)) := by rfl

@[simp, grind =]
lemma symmAdjBelow_iff {adj : ℕ → ℕ → Bool} {N u v : ℕ} :
    SymmAdjBelow adj N u v ↔ u < N ∧ v < N ∧ (adj u v = true ∨ adj v u = true) := Iff.rfl

/-- Symmetry of `SymmAdjBelow`. -/
theorem SymmAdjBelow.symm {adj : ℕ → ℕ → Bool} {N u v : ℕ} (h : SymmAdjBelow adj N u v) :
    SymmAdjBelow adj N v u :=
  let ⟨hu, hv, hadj⟩ := symmAdjBelow_iff.mp h
  symmAdjBelow_iff.mpr ⟨hv, hu, hadj.symm⟩

private theorem reflTransGen_symmAdjBelow_symm {adj : ℕ → ℕ → Bool} {N u v : ℕ}
    (h : Relation.ReflTransGen (SymmAdjBelow adj N) u v) :
    Relation.ReflTransGen (SymmAdjBelow adj N) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

private inductive AdjWalk (adj : ℕ → ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → Prop
  | refl {u : ℕ} (hu : u < N) : AdjWalk adj N 0 u u
  | step {len u v w : ℕ} (hu : u < N) (hv : v < N)
      (hadj : adj u v = true ∨ adj v u = true)
      (hrest : AdjWalk adj N len v w) : AdjWalk adj N (len + 1) u w

private lemma adjWalk_to_reflTransGen {adj : ℕ → ℕ → Bool} {N len u w : ℕ}
    (hw : AdjWalk adj N len u w) :
    Relation.ReflTransGen (SymmAdjBelow adj N) u w := by
  induction hw with
  | refl _ => exact Relation.ReflTransGen.refl
  | step hu hv hadj _ ih =>
    exact Relation.ReflTransGen.head (symmAdjBelow_iff.mpr ⟨hu, hv, hadj⟩) ih

private lemma adjWalk_append {adj : ℕ → ℕ → Bool} {N m₁ m₂ a b c : ℕ}
    (h₁ : AdjWalk adj N m₁ a b) (h₂ : AdjWalk adj N m₂ b c) :
    AdjWalk adj N (m₁ + m₂) a c := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hu hv hadj _ ih =>
    rw [Nat.succ_add]
    exact AdjWalk.step hu hv hadj (ih h₂)

private lemma exists_adjWalk_of_reflTransGen {adj : ℕ → ℕ → Bool} {N u w : ℕ}
    (hu : u < N) (h : Relation.ReflTransGen (SymmAdjBelow adj N) u w) :
    ∃ len : ℕ, AdjWalk adj N len u w := by
  induction h with
  | refl => exact ⟨0, AdjWalk.refl hu⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨len, hw⟩
    rcases symmAdjBelow_iff.mp hbc with ⟨hb, hc, hadj⟩
    exact ⟨len + 1, adjWalk_append hw (AdjWalk.step hb hc hadj (AdjWalk.refl hc))⟩

private lemma minDistIter_le_of_adjWalk {adj : ℕ → ℕ → Bool} {N len u w : ℕ}
    (hw : AdjWalk adj N len u w) :
    (minDistIter adj N len).getD u 0 ≤ w := by
  induction hw with
  | refl hu => exact minDistIter_getD_le_self adj N 0 hu
  | step hu hv hadj _ ih =>
    exact (minDistIter_succ_le_adj adj N _ hu hv hadj).trans ih

private lemma adjWalk_exists_minDistIter (adj : ℕ → ℕ → Bool) (N s : ℕ) {u : ℕ} (hu : u < N) :
    ∃ len ≤ s, AdjWalk adj N len u ((minDistIter adj N s).getD u 0) := by
  induction s generalizing u with
  | zero =>
    have heq : (minDistIter adj N 0).getD u 0 = u := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hu]
    rw [heq]
    exact ⟨0, le_rfl, AdjWalk.refl hu⟩
  | succ s ih =>
    simp only [minDistIter_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    have hfold : ∀ (vs : List ℕ) (init : ℕ),
        (∃ len ≤ s + 1, AdjWalk adj N len u init) →
        (∀ v ∈ vs, v < N) →
        ∃ len ≤ s + 1, AdjWalk adj N len u
          (vs.foldl (fun acc v ↦ if adj u v || adj v u then
            min acc ((minDistIter adj N s).getD v 0) else acc) init) := by
      intro vs init hinit hvs
      induction vs generalizing init with
      | nil => exact hinit
      | cons v vs ihv =>
        dsimp only [List.foldl_cons]
        have hvN : v < N := hvs v (List.mem_cons.mpr (Or.inl rfl))
        have hvs' : ∀ w ∈ vs, w < N := fun w hw ↦ hvs w (List.mem_cons.mpr (Or.inr hw))
        split_ifs with hcond
        · by_cases hle : init ≤ (minDistIter adj N s).getD v 0
          · rw [Nat.min_eq_left hle]
            exact ihv init hinit hvs'
          · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
            obtain ⟨len, hlen, hw⟩ := ih hvN
            have hadj : adj u v = true ∨ adj v u = true := by
              simpa [Bool.or_eq_true] using hcond
            exact ihv _ ⟨len + 1, Nat.succ_le_succ hlen, AdjWalk.step hu hvN hadj hw⟩ hvs'
        · exact ihv init hinit hvs'
    obtain ⟨len₀, hlen₀, hw₀⟩ := ih hu
    exact hfold (List.range N) _ ⟨len₀, Nat.le_succ_of_le hlen₀, hw₀⟩
      fun _ hv ↦ List.mem_range.mp hv

private lemma adjWalk_shorten {adj : ℕ → ℕ → Bool} {N len u w : ℕ}
    (hw : AdjWalk adj N len u w) :
    ∃ len' ≤ N, AdjWalk adj N len' u w := by
  induction hw with
  | refl hu => exact ⟨0, Nat.zero_le N, AdjWalk.refl hu⟩
  | @step len u v w hu hv hadj _ ih =>
    rcases ih with ⟨len', hlen', hw'⟩
    by_cases hlt : len' < N
    · exact ⟨len' + 1, hlt, AdjWalk.step hu hv hadj hw'⟩
    · have hlen_eq : len' = N := by omega
      subst len'
      have hex_seq : ∀ {lenW x z : ℕ}, AdjWalk adj N lenW x z →
          ∃ f : Fin (lenW + 1) → Fin N,
            (f ⟨0, Nat.zero_lt_succ lenW⟩).1 = x ∧
            (f ⟨lenW, Nat.lt_succ_self lenW⟩).1 = z ∧
            ∀ (a b : Fin (lenW + 1)), a ≤ b →
              ∃ k ≤ b.1 - a.1, AdjWalk adj N k (f a).1 (f b).1 := by
        intro lenW x z hw_walk
        induction hw_walk with
        | refl hx =>
          exact ⟨fun _ ↦ ⟨_, hx⟩, rfl, rfl, fun _ _ _ ↦ ⟨0, Nat.zero_le _, AdjWalk.refl hx⟩⟩
        | @step m x y z hx hy hadj_xy _ ih_yz =>
          rcases ih_yz with ⟨f', hf'0, hf'm, hf'walk⟩
          refine ⟨fun i ↦ if h0 : i.1 = 0 then ⟨x, hx⟩ else f' ⟨i.1 - 1, by omega⟩,
            by simp, by simp [hf'm], fun a b hab ↦ ?_⟩
          by_cases ha0 : a.1 = 0
          · by_cases hb0 : b.1 = 0
            · simp only [ha0, hb0, ↓reduceDIte]
              exact ⟨0, Nat.zero_le _, AdjWalk.refl hx⟩
            · simp only [ha0, ↓reduceDIte, hb0]
              have h0le : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≤ ⟨b.1 - 1, by omega⟩ :=
                Fin.zero_le _
              obtain ⟨k, hk, hwalk_yb⟩ := hf'walk ⟨0, Nat.zero_lt_succ m⟩ ⟨b.1 - 1, by omega⟩ h0le
              rw [hf'0] at hwalk_yb
              dsimp only at hk
              exact ⟨k + 1, by omega, AdjWalk.step hx hy hadj_xy hwalk_yb⟩
          · have hb0 : b.1 ≠ 0 := by omega
            simp only [ha0, hb0, ↓reduceDIte]
            obtain ⟨k, hk, hwalk_ab⟩ := hf'walk ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩
              (Fin.le_def.mpr (by dsimp only; omega))
            dsimp only at hk
            exact ⟨k, by omega, hwalk_ab⟩
      rcases hex_seq hw' with ⟨f, hf0, hfN, hfwalk⟩
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have hle := Fintype.card_le_of_injective f hinj
        simp at hle
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨p, q, hpq, hne⟩
      rcases lt_or_gt_of_ne hne with hpq_lt | hqp_lt
      · obtain ⟨k₁, hk₁, hw₁⟩ := hfwalk ⟨0, Nat.zero_lt_succ N⟩ p (Fin.zero_le p)
        obtain ⟨k₂, hk₂, hw₂⟩ := hfwalk q ⟨N, Nat.lt_succ_self N⟩ (Nat.lt_succ_iff.mp q.2)
        rw [hf0] at hw₁
        rw [← hpq, hfN] at hw₂
        have hvw := adjWalk_append hw₁ hw₂
        have hp_lt : p.1 < q.1 := hpq_lt
        have hq_le : q.1 ≤ N := Nat.lt_succ_iff.mp q.2
        exact ⟨k₁ + k₂ + 1, by omega, AdjWalk.step hu hv hadj hvw⟩
      · obtain ⟨k₁, hk₁, hw₁⟩ := hfwalk ⟨0, Nat.zero_lt_succ N⟩ q (Fin.zero_le q)
        obtain ⟨k₂, hk₂, hw₂⟩ := hfwalk p ⟨N, Nat.lt_succ_self N⟩ (Nat.lt_succ_iff.mp p.2)
        rw [hf0] at hw₁
        rw [hpq, hfN] at hw₂
        have hvw := adjWalk_append hw₁ hw₂
        have hq_lt : q.1 < p.1 := hqp_lt
        have hp_le : p.1 ≤ N := Nat.lt_succ_iff.mp p.2
        exact ⟨k₁ + k₂ + 1, by omega, AdjWalk.step hu hv hadj hvw⟩

/-- Connected-component minimum-vertex representative of `u` in `{0, ..., N - 1}` computed by `N`
rounds of `minDistIter adj N` (defaulting to `0` when `N ≤ u`). -/
def compMinRep (adj : ℕ → ℕ → Bool) (N u : ℕ) : ℕ :=
  (minDistIter adj N N).getD u 0

lemma compMinRep_def (adj : ℕ → ℕ → Bool) (N u : ℕ) :
    compMinRep adj N u = (minDistIter adj N N).getD u 0 := by rfl

/-- For `u < N`, `compMinRep adj N u ≤ u`. -/
theorem compMinRep_le_self (adj : ℕ → ℕ → Bool) (N : ℕ) {u : ℕ} (hu : u < N) :
    compMinRep adj N u ≤ u :=
  minDistIter_getD_le_self adj N N hu

/-- For `u < N`, `compMinRep adj N u < N`. -/
theorem compMinRep_lt (adj : ℕ → ℕ → Bool) (N : ℕ) {u : ℕ} (hu : u < N) :
    compMinRep adj N u < N :=
  Nat.lt_of_le_of_lt (compMinRep_le_self adj N hu) hu

/-- Out-of-bounds indices `N ≤ u` default to `0` under `compMinRep adj N`. -/
theorem compMinRep_of_ge (adj : ℕ → ℕ → Bool) (N : ℕ) {u : ℕ} (hu : N ≤ u) :
    compMinRep adj N u = 0 := by
  rw [compMinRep_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none ((length_minDistIter adj N N).trans_le hu)]
  rfl

/-- For every `u < N`, `compMinRep adj N u` is reachable from `u` via `SymmAdjBelow adj N`. -/
theorem reflTransGen_symmAdjBelow_compMinRep (adj : ℕ → ℕ → Bool) (N : ℕ) {u : ℕ} (hu : u < N) :
    Relation.ReflTransGen (SymmAdjBelow adj N) u (compMinRep adj N u) := by
  obtain ⟨_, _, hw⟩ := adjWalk_exists_minDistIter adj N N hu
  exact adjWalk_to_reflTransGen hw

/-- Minimality: for `u < N`, `compMinRep adj N u` is less than or equal to every vertex `w`
reachable from `u` under `Relation.ReflTransGen (SymmAdjBelow adj N)`. -/
theorem compMinRep_le_of_reflTransGen (adj : ℕ → ℕ → Bool) (N : ℕ) {u w : ℕ}
    (hu : u < N) (hw : Relation.ReflTransGen (SymmAdjBelow adj N) u w) :
    compMinRep adj N u ≤ w := by
  obtain ⟨len, hwalk⟩ := exists_adjWalk_of_reflTransGen hu hw
  obtain ⟨len', hlen', hwalk'⟩ := adjWalk_shorten hwalk
  rw [compMinRep_def]
  exact (minDistIter_le_of_steps adj N hlen' hu).trans (minDistIter_le_of_adjWalk hwalk')

/-- Exact convergence after `N` rounds: for every `s ≥ N` and `u < N`, round `s` equals
`compMinRep adj N u`. -/
theorem minDistIter_getD_eq_compMinRep (adj : ℕ → ℕ → Bool) (N : ℕ) {s u : ℕ}
    (hs : N ≤ s) (hu : u < N) :
    (minDistIter adj N s).getD u 0 = compMinRep adj N u := by
  apply Nat.le_antisymm
  · exact minDistIter_le_of_steps adj N hs hu
  · obtain ⟨_, _, hw⟩ := adjWalk_exists_minDistIter adj N s hu
    exact compMinRep_le_of_reflTransGen adj N hu (adjWalk_to_reflTransGen hw)

/-- Invariance across edges: if `u < N` and `v < N` satisfy `adj u v = true ∨ adj v u = true`, then
`compMinRep adj N u = compMinRep adj N v`. -/
theorem compMinRep_eq_of_adj (adj : ℕ → ℕ → Bool) (N : ℕ) {u v : ℕ}
    (hu : u < N) (hv : v < N) (hadj : adj u v = true ∨ adj v u = true) :
    compMinRep adj N u = compMinRep adj N v := by
  have huv : SymmAdjBelow adj N u v := symmAdjBelow_iff.mpr ⟨hu, hv, hadj⟩
  apply Nat.le_antisymm
  · exact compMinRep_le_of_reflTransGen adj N hu
      (Relation.ReflTransGen.head huv (reflTransGen_symmAdjBelow_compMinRep adj N hv))
  · exact compMinRep_le_of_reflTransGen adj N hv
      (Relation.ReflTransGen.head huv.symm (reflTransGen_symmAdjBelow_compMinRep adj N hu))

/-- Canonical quotient characterization: for `u < N` and `v < N`, `compMinRep adj N u` and
`compMinRep adj N v` agree if and only if `u` and `v` lie in the same connected component under
`SymmAdjBelow adj N`. -/
theorem compMinRep_eq_iff_reflTransGen (adj : ℕ → ℕ → Bool) (N : ℕ) {u v : ℕ}
    (hu : u < N) (hv : v < N) :
    compMinRep adj N u = compMinRep adj N v ↔
      Relation.ReflTransGen (SymmAdjBelow adj N) u v := by
  constructor
  · intro heq
    have hur := reflTransGen_symmAdjBelow_compMinRep adj N hu
    have hvr := reflTransGen_symmAdjBelow_compMinRep adj N hv
    rw [← heq] at hvr
    exact hur.trans (reflTransGen_symmAdjBelow_symm hvr)
  · intro huv
    apply Nat.le_antisymm
    · exact compMinRep_le_of_reflTransGen adj N hu
        (huv.trans (reflTransGen_symmAdjBelow_compMinRep adj N hv))
    · exact compMinRep_le_of_reflTransGen adj N hv
        ((reflTransGen_symmAdjBelow_symm huv).trans (reflTransGen_symmAdjBelow_compMinRep adj N hu))

/-- Idempotence of `compMinRep adj N` on `{0, ..., N - 1}`. -/
theorem compMinRep_idem (adj : ℕ → ℕ → Bool) (N : ℕ) {u : ℕ} (hu : u < N) :
    compMinRep adj N (compMinRep adj N u) = compMinRep adj N u :=
  ((compMinRep_eq_iff_reflTransGen adj N (compMinRep_lt adj N hu) hu).mpr
    (reflTransGen_symmAdjBelow_symm (reflTransGen_symmAdjBelow_compMinRep adj N hu)))

/-! ### Section 3: Deterministic Polynomial-Time Computability -/

private lemma nthUnaryToken_le_length (L : List Bool) (k : ℕ) : nthUnaryToken L k ≤ L.length := by
  rw [nthUnaryToken_def]
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-- Given polynomial-time vertex-count `N : α → ℕ` and Boolean adjacency `adj : α → ℕ → ℕ → Bool`,
the single-round bit-string relaxation `(p, state) ↦ minDistStep (adj p.1) (N p.1) state` is
computable in deterministic polynomial time. -/
theorem computableInPolyTime_minDistStep {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {N : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hadj : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) encodeBool
      (fun q ↦ adj q.1.1 q.1.2 q.2)) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ minDistStep (adj p.1.1) (N p.1.1) p.2) := by
  let αP := (α × ℕ) × List Bool
  let eaP := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hp1 := computableInPolyTime_fst (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hpX := hp1.comp (computableInPolyTime_fst ea unaryUnit)
  have hpSt := computableInPolyTime_snd (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hpN := hpX.comp hN
  let αU := αP × ℕ
  let eaU := encodeProdList eaP unaryUnit
  have hu_p := computableInPolyTime_fst eaP unaryUnit
  have hu_u := computableInPolyTime_snd eaP unaryUnit
  have hu_X := hu_p.comp hpX
  have hu_St := hu_p.comp hpSt
  have hu_N := hu_p.comp hpN
  have hu_init : ComputableInPolyTime eaU (id : List Bool → List Bool)
      (fun w ↦ encodeUnaryNat (nthUnaryToken w.1.2 w.2)) :=
    ((hu_St.prodMk hu_u).comp computableInPolyTime_nthUnaryToken).comp
      computableInPolyTime_encodeUnaryNat
  have hu_step : ComputableInPolyTime
      (encodeProdList (encodeProdList eaU unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun z ↦
        let w := z.1.1
        let v := z.1.2
        let acc := nthUnaryToken z.2 0
        let curV := nthUnaryToken w.1.2 v
        let next := if adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2 then min acc curV else acc
        encodeUnaryNat next) := by
    have hz1 := computableInPolyTime_fst (encodeProdList eaU unaryUnit) (id : List Bool → List Bool)
    have hz2 := computableInPolyTime_snd (encodeProdList eaU unaryUnit) (id : List Bool → List Bool)
    have zw := hz1.comp (computableInPolyTime_fst eaU unaryUnit)
    have zv := hz1.comp (computableInPolyTime_snd eaU unaryUnit)
    have zX := zw.comp hu_X
    have zu := zw.comp hu_u
    have zSt := zw.comp hu_St
    have hacc := (hz2.prodMk (computableInPolyTime_const _ unaryUnit 0)).comp
      computableInPolyTime_nthUnaryToken
    have hcurV := (zSt.prodMk zv).comp computableInPolyTime_nthUnaryToken
    have hadj1 := ((zX.prodMk zu).prodMk zv).comp hadj
    have hadj2 := ((zX.prodMk zv).prodMk zu).comp hadj
    have hor := ComputableInPolyTime.ite hadj1
      (computableInPolyTime_const _ encodeBool true) hadj2
    have hmin := ComputableInPolyTime.ite
      ((hacc.prodMk hcurV).comp computableInPolyTime_le_unary) hacc hcurV
    have hnext := ComputableInPolyTime.ite hor hmin hacc
    exact (hnext.comp computableInPolyTime_encodeUnaryNat).of_eq fun z ↦ by
      dsimp only [Function.comp_apply]
      congr 1
      by_cases h1 : adj z.1.1.1.1.1 z.1.1.2 z.1.2 = true <;>
        by_cases h2 : adj z.1.1.1.1.1 z.1.2 z.1.1.2 = true <;>
        by_cases hle : nthUnaryToken z.2 0 ≤ nthUnaryToken z.1.1.1.2 z.1.2 <;>
        simp_all [Nat.min_def]
  have hu_chunk : ComputableInPolyTime eaU (id : List Bool → List Bool)
      (fun w ↦
        let curU := nthUnaryToken w.1.2 w.2
        let best := (List.range (N w.1.1.1)).foldl
          (fun acc v ↦ if adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2 then
            min acc (nthUnaryToken w.1.2 v) else acc) curU
        encodeUnaryNat best) := by
    let uStep : (αU × ℕ) × List Bool → List Bool := fun z ↦
      let w' := z.1.1
      let v := z.1.2
      let acc := nthUnaryToken z.2 0
      let curV := nthUnaryToken w'.1.2 v
      let next := if adj w'.1.1.1 w'.2 v || adj w'.1.1.1 v w'.2 then min acc curV else acc
      encodeUnaryNat next
    let uInit : αU → List Bool := fun w' ↦ encodeUnaryNat (nthUnaryToken w'.1.2 w'.2)
    have hinv : ∀ (w : αU) (k : ℕ),
        iterUnary uStep uInit w k =
        encodeUnaryNat ((List.range k).foldl
          (fun acc v ↦ if adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2 then
            min acc (nthUnaryToken w.1.2 v) else acc)
          (nthUnaryToken w.1.2 w.2)) := by
      intro w k
      induction k with
      | zero => simp [uInit]
      | succ k ih =>
        rw [iterUnary_succ, ih]
        dsimp only [uStep]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have htok0 : nthUnaryToken (encodeUnaryNat ((List.range k).foldl
            (fun acc v ↦ if adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2 then
              min acc (nthUnaryToken w.1.2 v) else acc)
            (nthUnaryToken w.1.2 w.2))) 0 =
            (List.range k).foldl
              (fun acc v ↦ if adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2 then
                min acc (nthUnaryToken w.1.2 v) else acc)
              (nthUnaryToken w.1.2 w.2) := by
          simpa using nthUnaryToken_encodeUnaryNat_append _ [] 0
        rw [htok0]
    have hS_u : ∀ (w : αU) (j : ℕ), j ≤ N w.1.1.1 →
        (iterUnary uStep uInit w j).length ≤
          (Polynomial.X + Polynomial.C 1).eval (eaU w).length := by
      intro w j _
      rw [hinv w j, encodeUnaryNat_def, List.length_append]
      have h1 := foldl_min_le_init (fun v ↦ adj w.1.1.1 w.2 v || adj w.1.1.1 v w.2)
        (fun v ↦ nthUnaryToken w.1.2 v) (List.range j) (nthUnaryToken w.1.2 w.2)
      have h2 := nthUnaryToken_le_length w.1.2 w.2
      have h3 : w.1.2.length ≤ (eaU w).length := by
        simp only [eaU, eaP, encodeProdList_def, List.length_append, List.length_map, id_eq]
        omega
      simp only [List.length_replicate, List.length_singleton, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
    refine (ComputableInPolyTime.iterate_unary hu_N hu_init hu_step
      (Polynomial.X + Polynomial.C 1) hS_u).of_eq fun w ↦ hinv w _
  exact (ComputableInPolyTime.build_flatMap_bool hpN hu_chunk).of_eq fun _ ↦ rfl

/-- Given polynomial-time vertex-count `N : α → ℕ` and Boolean adjacency `adj : α → ℕ → ℕ → Bool`,
computing the connected-component minimum-vertex representative
`(x, u) ↦ compMinRep (adj x) (N x) u` is in deterministic polynomial time. -/
theorem computableInPolyTime_compMinRep {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {N : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hadj : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) encodeBool
      (fun q ↦ adj q.1.1 q.1.2 q.2)) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p ↦ compMinRep (adj p.1) (N p.1) p.2) := by
  obtain ⟨B, hB⟩ := hN.exists_output_length_poly
  have hp1 := computableInPolyTime_fst ea unaryUnit
  have hp2 := computableInPolyTime_snd ea unaryUnit
  let rStep : (α × ℕ) × List Bool → List Bool := fun p ↦ minDistStep (adj p.1.1) (N p.1.1) p.2
  let rInit : α → List Bool := fun x ↦ (List.range (N x)).flatMap encodeUnaryNat
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) rInit :=
    ComputableInPolyTime.build_flatMap_bool hN
      ((computableInPolyTime_snd ea unaryUnit).comp computableInPolyTime_encodeUnaryNat)
  have hstep_poly := computableInPolyTime_minDistStep hN hadj
  have hinv : ∀ (x : α) (s : ℕ),
      iterUnary rStep rInit x s = (minDistIter (adj x) (N x) s).flatMap encodeUnaryNat := by
    intro x s
    induction s with
    | zero => simp [rInit]
    | succ s ih =>
      rw [iterUnary_succ, ih]
      exact minDistStep_eq_map_encodeUnaryNat (adj x) (N x) (minDistIter (adj x) (N x) s)
  have hS_rep : ∀ (x : α) (j : ℕ), j ≤ N x →
      (iterUnary rStep rInit x j).length ≤ (B * B).eval (ea x).length := by
    intro x j _
    rw [hinv x j, Polynomial.eval_mul]
    have hNx : N x ≤ B.eval (ea x).length := by simpa using hB x
    have hgen : ∀ (k : ℕ) (ls : List ℕ), ls.length = k →
        (∀ u < k, ls.getD u 0 < N x) → (ls.flatMap encodeUnaryNat).length ≤ k * N x := by
      intro k
      induction k with
      | zero =>
        intro ls hlk _
        cases ls with
        | nil => simp
        | cons _ _ => simp at hlk
      | succ k ih =>
        intro ls hlk hlt
        cases ls with
        | nil => simp at hlk
        | cons a rest =>
          rw [List.flatMap_cons, List.length_append, encodeUnaryNat_def, List.length_append,
            List.length_replicate, List.length_singleton]
          have ha : a < N x := by simpa using hlt 0 (Nat.zero_lt_succ k)
          have hrest_lt : ∀ u < k, rest.getD u 0 < N x := fun u hu ↦ by
            simpa using hlt (u + 1) (Nat.succ_lt_succ hu)
          have hrest := ih rest (by simpa using hlk) hrest_lt
          rw [Nat.succ_mul]
          omega
    have hflat_le : ((minDistIter (adj x) (N x) j).flatMap encodeUnaryNat).length ≤ N x * N x :=
      hgen (N x) (minDistIter (adj x) (N x) j) (length_minDistIter (adj x) (N x) j) fun u hu ↦
        Nat.lt_of_le_of_lt (minDistIter_getD_le_self (adj x) (N x) j hu) hu
    exact hflat_le.trans (Nat.mul_le_mul hNx hNx)
  have hiter := ComputableInPolyTime.iterate_unary (step := rStep) (init := rInit)
    hN hinit hstep_poly (B * B) hS_rep
  exact (((hp1.comp hiter).prodMk hp2).comp computableInPolyTime_nthUnaryToken).of_eq fun p ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv, nthUnaryToken_flatMap_encodeUnaryNat, compMinRep_def]

end Computability
