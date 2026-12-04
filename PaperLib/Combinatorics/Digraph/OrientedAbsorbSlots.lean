module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander

import PaperLib.Combinatorics.Digraph.RobustOrientedConnect
import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slotted Oriented-Path Frame and Absorber Reconfiguration Engine

This module provides the foundational direction/spacing utilities and the slotted oriented-path
splicing and absorber-assembly engine in robust out-expanders (`Digraph V`):

1. **Direction predicates, switches, sinks, sources, monochromatic runs, and two-step neighbors**:
   `Digraph.orientedPathDirAdj`, `Digraph.Copy.ofOrientedPathFun`, `Digraph.switchPositions`,
   `Digraph.sinkPositions`, `Digraph.sourcePositions`, `Digraph.constRunStarts`,
   `Digraph.card_constRunStarts_true_add_false_ge`, `Digraph.exists_spaced_fin_of_finset`,
   `Digraph.card_twoStepCommon_ge`, and `Digraph.exists_disjoint_twoStepCommon_pairs`.
2. **Slotted oriented-path frame and splice engine**:
   `Digraph.IsSlotLayout`, `Digraph.slotInteriorFinset`, `Digraph.exists_connector_family`,
   `Digraph.exists_slotted_absorber`, and `Digraph.glue_fixedLen_dirPaths`, connecting arbitrary
   disjoint slot intervals `[a_m, b_m]` along `dirs : Fin L_I → Bool` via
   `Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander` and deducing full path
   injectivity from set conservation `univ.image f = S_abs ∪ U` and cardinality
   `#(S_abs ∪ U) = L_I + 1`.

## Main declarations

- `Digraph.orientedPathDirAdj`, `Digraph.Copy.ofOrientedPathFun`, `Digraph.switchPositions`,
  `Digraph.sinkPositions`, `Digraph.sourcePositions`, `Digraph.constRunStarts`,
  `Digraph.card_constRunStarts_true_add_false_ge`
- `Digraph.exists_spaced_fin_of_finset`, `Digraph.card_twoStepCommon_ge`,
  `Digraph.exists_disjoint_twoStepCommon_pairs`
- `Digraph.IsSlotLayout`, `Digraph.slotInteriorFinset`, `Digraph.exists_connector_family`,
  `Digraph.exists_slotted_absorber`, `Digraph.glue_fixedLen_dirPaths`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Oriented-Path Directions, Switches, Spacing, and Two-Step Neighbors -/

section DirectionAndSpacing

/-- Directed edge relation induced by a single step `b : Bool` of an oriented path: `D.Adj u v`
when `b = true`, and `D.Adj v u` when `b = false`. -/
def orientedPathDirAdj {V : Type*} (D : Digraph V) (b : Bool) (u v : V) : Prop :=
  if b then D.Adj u v else D.Adj v u

lemma orientedPathDirAdj_def {V : Type*} (D : Digraph V) (b : Bool) (u v : V) :
    D.orientedPathDirAdj b u v = if b then D.Adj u v else D.Adj v u := by rfl

@[simp, grind =] theorem orientedPathDirAdj_true {V : Type*} (D : Digraph V) (u v : V) :
    D.orientedPathDirAdj true u v ↔ D.Adj u v := by simp [orientedPathDirAdj_def]

@[simp, grind =] theorem orientedPathDirAdj_false {V : Type*} (D : Digraph V) (u v : V) :
    D.orientedPathDirAdj false u v ↔ D.Adj v u := by simp [orientedPathDirAdj_def]

@[simp] theorem orientedPathDirAdj_reverse {V : Type*} (D : Digraph V) (b : Bool) (u v : V) :
    D.reverse.orientedPathDirAdj b u v ↔ D.orientedPathDirAdj (!b) u v := by
  cases b <;> simp [orientedPathDirAdj_def]

/-- Construct a `Copy` of `orientedPath k dirs` in `D` from an injective map `f : Fin (k + 1) → V`
satisfying the step-wise adjacency condition. -/
def Copy.ofOrientedPathFun {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k,
      if dirs i then D.Adj (f i.castSucc) (f i.succ) else D.Adj (f i.succ) (f i.castSucc)) :
    (orientedPath k dirs).Copy D where
  toHom := ⟨f, fun {u v} huv ↦ by
    rw [orientedPath_adj] at huv
    rcases huv with ⟨hu, hv1, hd⟩ | ⟨hv, hu1, hd⟩
    · have hstep := hadj ⟨u.val, hu⟩; rw [hd] at hstep
      simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
        show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext hv1.symm] using hstep
    · have hstep := hadj ⟨v.val, hv⟩; rw [hd] at hstep
      simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
        show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext hu1.symm] using hstep⟩
  injective' := hinj

@[simp] theorem Copy.ofOrientedPathFun_apply {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool} (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k,
      if dirs i then D.Adj (f i.castSucc) (f i.succ) else D.Adj (f i.succ) (f i.castSucc))
    (i : Fin (k + 1)) : Copy.ofOrientedPathFun f hinj hadj i = f i := by rfl

/-- Indices `p : Fin (k - 1)` where `dirs` changes direction (`dirs p ≠ dirs (p + 1)`). -/
def switchPositions (k : ℕ) (dirs : Fin k → Bool) : Finset (Fin (k - 1)) :=
  univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ ≠ dirs ⟨p.val + 1, by omega⟩

lemma switchPositions_def (k : ℕ) (dirs : Fin k → Bool) :
    switchPositions k dirs =
      univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ ≠ dirs ⟨p.val + 1, by omega⟩ := by rfl

@[simp, grind =] theorem mem_switchPositions_iff {k : ℕ} {dirs : Fin k → Bool} {p : Fin (k - 1)} :
    p ∈ switchPositions k dirs ↔ dirs ⟨p.val, by omega⟩ ≠ dirs ⟨p.val + 1, by omega⟩ := by
  simp [switchPositions_def]

/-- Indices `p : Fin (k - 1)` where `p + 1` is a sink (`dirs p = true ∧ dirs (p + 1) = false`). -/
def sinkPositions (k : ℕ) (dirs : Fin k → Bool) : Finset (Fin (k - 1)) :=
  univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ = true ∧ dirs ⟨p.val + 1, by omega⟩ = false

lemma sinkPositions_def (k : ℕ) (dirs : Fin k → Bool) :
    sinkPositions k dirs =
      univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ = true ∧ dirs ⟨p.val + 1, by omega⟩ = false := by
  rfl

@[simp, grind =] theorem mem_sinkPositions_iff {k : ℕ} {dirs : Fin k → Bool} {p : Fin (k - 1)} :
    p ∈ sinkPositions k dirs ↔
      dirs ⟨p.val, by omega⟩ = true ∧ dirs ⟨p.val + 1, by omega⟩ = false := by
  simp [sinkPositions_def]

/-- Indices `p : Fin (k - 1)` where `p + 1` is a source (`dirs p = false ∧ dirs (p + 1) = true`). -/
def sourcePositions (k : ℕ) (dirs : Fin k → Bool) : Finset (Fin (k - 1)) :=
  univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ = false ∧ dirs ⟨p.val + 1, by omega⟩ = true

lemma sourcePositions_def (k : ℕ) (dirs : Fin k → Bool) :
    sourcePositions k dirs =
      univ.filter fun p ↦ dirs ⟨p.val, by omega⟩ = false ∧ dirs ⟨p.val + 1, by omega⟩ = true := by
  rfl

@[simp, grind =] theorem mem_sourcePositions_iff {k : ℕ} {dirs : Fin k → Bool} {p : Fin (k - 1)} :
    p ∈ sourcePositions k dirs ↔
      dirs ⟨p.val, by omega⟩ = false ∧ dirs ⟨p.val + 1, by omega⟩ = true := by
  simp [sourcePositions_def]

/-- Every switch position is disjointly either a sink position or a source position. -/
theorem card_switchPositions_eq_add (k : ℕ) (dirs : Fin k → Bool) :
    #(switchPositions k dirs) = #(sinkPositions k dirs) + #(sourcePositions k dirs) := by
  have hunion : switchPositions k dirs = sinkPositions k dirs ∪ sourcePositions k dirs := by
    ext p; simp only [mem_switchPositions_iff, mem_union, mem_sinkPositions_iff,
      mem_sourcePositions_iff]
    cases dirs ⟨p.val, by omega⟩ <;> cases dirs ⟨p.val + 1, by omega⟩ <;> simp
  have hdisj : Disjoint (sinkPositions k dirs) (sourcePositions k dirs) := by
    rw [disjoint_left]; intro p hp1 hp2
    rw [mem_sinkPositions_iff] at hp1; rw [mem_sourcePositions_iff] at hp2
    exact Bool.false_ne_true (hp2.1.symm.trans hp1.1)
  rw [hunion, card_union_of_disjoint hdisj]

theorem sourcePositions_eq_sinkPositions_not (k : ℕ) (dirs : Fin k → Bool) :
    sourcePositions k dirs = sinkPositions k (fun i ↦ !dirs i) := by
  ext p; simp [mem_sourcePositions_iff, mem_sinkPositions_iff]

/-- Starting indices `x ∈ [K_conn, L_I - W - K_conn]` such that the orientation pattern
`dirs : Fin L_I → Bool` takes the constant value `b` on the entire length-`W` window `[x, x + W)`.
-/
def constRunStarts (K_conn W L_I : ℕ) (dirs : Fin L_I → Bool) (b : Bool) : Finset ℕ :=
  (Finset.Ico K_conn (L_I + 1 - (W + K_conn))).filter fun x ↦
    ∀ r : Fin W, ∀ h : x + r.val < L_I, dirs ⟨x + r.val, h⟩ = b

lemma constRunStarts_def (K_conn W L_I : ℕ) (dirs : Fin L_I → Bool) (b : Bool) :
    constRunStarts K_conn W L_I dirs b =
      (Finset.Ico K_conn (L_I + 1 - (W + K_conn))).filter fun x ↦
        ∀ r : Fin W, ∀ h : x + r.val < L_I, dirs ⟨x + r.val, h⟩ = b := by rfl

@[simp, grind =] theorem mem_constRunStarts_iff {K_conn W L_I : ℕ} {dirs : Fin L_I → Bool}
    {b : Bool} {x : ℕ} :
    x ∈ constRunStarts K_conn W L_I dirs b ↔
      (K_conn ≤ x ∧ x < L_I + 1 - (W + K_conn)) ∧
        ∀ r : Fin W, ∀ h : x + r.val < L_I, dirs ⟨x + r.val, h⟩ = b := by
  simp [constRunStarts_def]

/-- Reversing all bits of `dirs` exchanges `false`-runs with `true`-runs. -/
theorem constRunStarts_not (K_conn W L_I : ℕ) (dirs : Fin L_I → Bool) (b : Bool) :
    constRunStarts K_conn W L_I (fun i ↦ !dirs i) b = constRunStarts K_conn W L_I dirs (!b) := by
  ext x; simp only [mem_constRunStarts_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r h ↦ ?_
  cases dirs ⟨x + r.val, h⟩ <;> cases b <;> decide

/-- Deleting at most `W` starting positions per direction switch leaves all remaining positions in
`[K_conn, L_I - W - K_conn]` monochromatic (`true` or `false`) on `[x, x + W)`. -/
theorem card_constRunStarts_true_add_false_ge (K_conn W L_I : ℕ) (hW : 1 ≤ W)
    (dirs : Fin L_I → Bool) :
    L_I ≤ #(constRunStarts K_conn W L_I dirs true) +
      #(constRunStarts K_conn W L_I dirs false) +
      #(switchPositions L_I dirs) * W + (W + 2 * K_conn) := by
  let Valid : Finset ℕ := Finset.Ico K_conn (L_I + 1 - (W + K_conn))
  let Good : Finset ℕ :=
    constRunStarts K_conn W L_I dirs true ∪ constRunStarts K_conn W L_I dirs false
  let Bad : Finset ℕ := (switchPositions L_I dirs).biUnion fun p ↦
    Finset.Ico (p.val + 2 - W) (p.val + 1)
  have hsub : Valid \ Good ⊆ Bad := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hxV, hxG⟩
    rcases mem_Ico.mp hxV with ⟨hxK, hxU⟩
    have hxW : x + W + K_conn ≤ L_I := by omega
    have hnot_const : ∃ r : ℕ, ∃ hr : r + 1 < W,
        dirs ⟨x + r, by omega⟩ ≠ dirs ⟨x + r + 1, by omega⟩ := by
      by_contra hno
      push Not at hno
      have hsame : ∀ (r : ℕ) (hr : r < W), dirs ⟨x + r, by omega⟩ = dirs ⟨x, by omega⟩ := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ih => intro hr; exact (hno r hr).symm.trans (ih (by omega))
      have hmem : x ∈ constRunStarts K_conn W L_I dirs (dirs ⟨x, by omega⟩) :=
        mem_constRunStarts_iff.mpr ⟨⟨hxK, hxU⟩, fun r h ↦ hsame r.val r.isLt⟩
      cases hb : dirs ⟨x, by omega⟩
      · rw [hb] at hmem; exact hxG (mem_union_right _ hmem)
      · rw [hb] at hmem; exact hxG (mem_union_left _ hmem)
    obtain ⟨r, hr, hne⟩ := hnot_const
    let p : Fin (L_I - 1) := ⟨x + r, by omega⟩
    have hp_sw : p ∈ switchPositions L_I dirs :=
      mem_switchPositions_iff.mpr (by simpa [p] using hne)
    exact mem_biUnion.mpr ⟨p, hp_sw, mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩⟩
  have hBad_le : #Bad ≤ #(switchPositions L_I dirs) * W := by
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ switchPositions L_I dirs, #(Finset.Ico (p.val + 2 - W) (p.val + 1))
        ≤ ∑ _p ∈ switchPositions L_I dirs, W :=
          sum_le_sum fun p _ ↦ by rw [Nat.card_Ico]; omega
      _ = #(switchPositions L_I dirs) * W := by rw [sum_const, smul_eq_mul]
  have hValid_le : #Valid ≤ #Good + #Bad := by
    have h1 := card_sdiff_add_card_inter Valid Good
    have h2 : #(Valid ∩ Good) ≤ #Good := card_le_card inter_subset_right
    have h3 : #(Valid \ Good) ≤ #Bad := card_le_card hsub
    omega
  have hGood_le : #Good ≤ #(constRunStarts K_conn W L_I dirs true) +
      #(constRunStarts K_conn W L_I dirs false) := card_union_le _ _
  have hValid_card : #Valid = L_I + 1 - (W + K_conn) - K_conn := Nat.card_Ico _ _
  omega

/-- Greedy extraction of `N` `step`-separated natural numbers from any finite set `S : Finset ℕ`
of size at least `N * step`. -/
theorem exists_spaced_fin_of_finset {step : ℕ} (hstep : 1 ≤ step) :
    ∀ (N : ℕ) (S : Finset ℕ), N * step ≤ #S →
      ∃ q : Fin N → ℕ, (∀ m : Fin N, q m ∈ S) ∧
        ∀ (m : ℕ) (hm : m + 1 < N), q ⟨m, by omega⟩ + step ≤ q ⟨m + 1, hm⟩
  | 0, _, _ => ⟨Fin.elim0, fun m ↦ m.elim0, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
  | N + 1, S, hcard => by
    obtain ⟨x₀, hx₀⟩ := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos N) hstep) hcard)
    let q₀ : ℕ := S.min' ⟨x₀, hx₀⟩
    have hq₀_mem : q₀ ∈ S := S.min'_mem ⟨x₀, hx₀⟩
    let S' : Finset ℕ := S.filter fun x ↦ q₀ + step ≤ x
    have hdiff_sub : S \ S' ⊆ Finset.Ico q₀ (q₀ + step) := fun x hx ↦ by
      rcases mem_sdiff.mp hx with ⟨hxS, hxS'⟩
      exact mem_Ico.mpr ⟨S.min'_le x hxS,
        Nat.lt_of_not_ge fun hge ↦ hxS' (mem_filter.mpr ⟨hxS, hge⟩)⟩
    have hdiff_card : #(S \ S') ≤ step := (card_le_card hdiff_sub).trans_eq (by simp)
    have hS'_card : N * step ≤ #S' := by
      have h1 := card_sdiff_add_card_inter S S'
      rw [inter_eq_right.mpr (filter_subset _ _)] at h1
      change #(S \ S') + #S' = #S at h1
      have h2 : (N + 1) * step = N * step + step := by ring
      omega
    obtain ⟨q', hq'_mem, hq'_gap⟩ := exists_spaced_fin_of_finset hstep N S' hS'_card
    refine ⟨Fin.cons q₀ q', fun m ↦ Fin.cases hq₀_mem (fun i ↦ (mem_filter.mp (hq'_mem i)).1) m,
      fun m hm ↦ ?_⟩
    cases m with
    | zero =>
      have hN : 0 < N := by omega
      change Fin.cons (α := fun _ ↦ ℕ) q₀ q' 0 + step ≤
        Fin.cons (α := fun _ ↦ ℕ) q₀ q' (⟨0, hN⟩ : Fin N).succ
      rw [Fin.cons_zero, Fin.cons_succ]; exact (mem_filter.mp (hq'_mem ⟨0, hN⟩)).2
    | succ m' =>
      have hm' : m' + 1 < N := by omega
      change Fin.cons (α := fun _ ↦ ℕ) q₀ q' (⟨m', by omega⟩ : Fin N).succ + step ≤
        Fin.cons (α := fun _ ↦ ℕ) q₀ q' (⟨m' + 1, hm'⟩ : Fin N).succ
      rw [Fin.cons_succ, Fin.cons_succ]; exact hq'_gap m' hm'

/-- **Two-step common-neighbor counting**: if `c : V` has at least `γ * |V|` `R₁`-out-neighbors and
every vertex `y : V` has at least `γ * |V|` `R₂`-out-neighbors, then at least
`(γ ^ 2 / 2) * |V| - 1` vertices `d ≠ c` share at least `(γ ^ 2 / 2) * |V|` intermediate witnesses
`y` (`R₁ c y ∧ R₂ y d`). -/
theorem card_twoStepCommon_ge {V : Type*} [Fintype V] [DecidableEq V]
    (R₁ R₂ : V → V → Prop) [DecidableRel R₁] [DecidableRel R₂]
    {γ : ℝ} (hγ0 : 0 ≤ γ) {c : V}
    (hc : γ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun y ↦ R₁ c y) : ℝ))
    (hR₂ : ∀ y : V, γ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun d ↦ R₂ y d) : ℝ)) :
    (γ ^ 2 / 2) * (Fintype.card V : ℝ) - 1 ≤
      (#((univ.erase c).filter fun d ↦
        (γ ^ 2 / 2) * (Fintype.card V : ℝ) ≤
          (#(univ.filter fun y ↦ R₁ c y ∧ R₂ y d) : ℝ)) : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  by_cases hn_zero : Fintype.card V = 0
  · simp [n, hn_zero]
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_zero)
  let Yc : Finset V := univ.filter fun y ↦ R₁ c y
  let cnt : V → ℕ := fun d ↦ #(univ.filter fun y ↦ R₁ c y ∧ R₂ y d)
  have hsum_eq : ∑ d : V, cnt d = ∑ y ∈ Yc, #(univ.filter fun d ↦ R₂ y d) := by
    have h1 : ∀ d : V, cnt d = #(Yc.filter fun y ↦ R₂ y d) := fun d ↦
      congrArg Finset.card (by ext y; simp [Yc])
    simp_rw [h1, card_filter]; rw [sum_comm]
  have hsum_lb : γ ^ 2 * n ^ 2 ≤ ∑ d : V, (cnt d : ℝ) := by
    rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
    calc γ ^ 2 * n ^ 2 = (γ * n) * (γ * n) := by ring
      _ ≤ (#Yc : ℝ) * (γ * n) := mul_le_mul_of_nonneg_right hc (mul_nonneg hγ0 hn0)
      _ = ∑ _y ∈ Yc, (γ * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Yc, (#(univ.filter fun d ↦ R₂ y d) : ℝ) := sum_le_sum fun y _ ↦ hR₂ y
  let GoodAll : Finset V := univ.filter fun d ↦ (γ ^ 2 / 2) * n ≤ (cnt d : ℝ)
  have hcnt_le : ∀ d : V, (cnt d : ℝ) ≤ n := fun d ↦
    Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)
  have hsum_ub : ∑ d : V, (cnt d : ℝ) ≤ (#GoodAll : ℝ) * n + (γ ^ 2 / 2) * n ^ 2 := by
    rw [← sum_sdiff (subset_univ GoodAll)]
    have h1 : ∑ d ∈ GoodAll, (cnt d : ℝ) ≤ (#GoodAll : ℝ) * n :=
      (sum_le_sum fun d _ ↦ hcnt_le d).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have h2 : ∑ d ∈ univ \ GoodAll, (cnt d : ℝ) ≤ (γ ^ 2 / 2) * n ^ 2 := by
      calc ∑ d ∈ univ \ GoodAll, (cnt d : ℝ)
          ≤ ∑ _d ∈ univ \ GoodAll, ((γ ^ 2 / 2) * n) := sum_le_sum fun d hd ↦ by
              linarith [show ¬ (γ ^ 2 / 2) * n ≤ (cnt d : ℝ) from
                fun h ↦ (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ _, h⟩)]
        _ = (#(univ \ GoodAll) : ℝ) * ((γ ^ 2 / 2) * n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * ((γ ^ 2 / 2) * n) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
        _ = (γ ^ 2 / 2) * n ^ 2 := by ring
    linarith
  have hGoodAll_lb : (γ ^ 2 / 2) * n ≤ (#GoodAll : ℝ) :=
    le_of_mul_le_mul_right (by nlinarith) hn_pos
  let Good : Finset V := (univ.erase c).filter fun d ↦ (γ ^ 2 / 2) * n ≤ (cnt d : ℝ)
  have hGood_eq : Good = GoodAll.erase c := by ext d; simp [Good, GoodAll, and_comm]
  have herase : (#GoodAll : ℝ) - 1 ≤ (#Good : ℝ) := by
    rw [hGood_eq]
    by_cases hcG : c ∈ GoodAll
    · have h1r : (#(GoodAll.erase c) : ℝ) + 1 = (#GoodAll : ℝ) := by
        exact_mod_cast card_erase_add_one hcG
      linarith
    · rw [erase_eq_of_notMem hcG]; linarith
  linarith

/-- Greedy extraction of `t` pairwise disjoint vertex pairs `(c_j, d_j)` avoiding a forbidden set
`B`, where each pair has at least `(γ ^ 2 / 2) * |V|` two-step common witnesses. -/
theorem exists_disjoint_twoStepCommon_pairs {V : Type*} [Fintype V]
    (R₁ R₂ : V → V → Prop) [DecidableRel R₁] [DecidableRel R₂] {γ : ℝ} (hγ0 : 0 < γ)
    (hR₁ : ∀ c : V, γ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun y ↦ R₁ c y) : ℝ))
    (hR₂ : ∀ y : V, γ * (Fintype.card V : ℝ) ≤ (#(univ.filter fun d ↦ R₂ y d) : ℝ))
    (B : Finset V) (t : ℕ)
    (hbt : (#B : ℝ) + 2 * (t : ℝ) + 1 < (γ ^ 2 / 2) * (Fintype.card V : ℝ)) :
    ∃ c d : Fin t → V, Function.Injective c ∧ Function.Injective d ∧
      (∀ i j : Fin t, c i ≠ d j) ∧ (∀ j : Fin t, c j ∉ B ∧ d j ∉ B) ∧
      ∀ j : Fin t, (γ ^ 2 / 2) * (Fintype.card V : ℝ) ≤
        (#(univ.filter fun y ↦ R₁ (c j) y ∧ R₂ y (d j)) : ℝ) := by
  classical
  induction t generalizing B with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    set n : ℝ := (Fintype.card V : ℝ)
    have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    have hn_pos : 0 < n := pos_of_mul_pos_right
      (show 0 < (γ ^ 2 / 2) * n by push_cast at hbt; linarith) (by positivity)
    have hγ1 : γ ≤ 1 := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn_pos)
      have h1 := (hR₁ v₀).trans (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ))
      nlinarith
    have hγ2_lt_n : (γ ^ 2 / 2) * n ≤ n := mul_le_of_le_one_left hn_pos.le (by nlinarith)
    have hB_lt_n : #B < Fintype.card V :=
      Nat.cast_lt.mp (show (#B : ℝ) < n by push_cast at hbt; linarith)
    obtain ⟨c₀, hc₀⟩ := card_pos.mp (show 0 < #(univ \ B) by
      rw [card_sdiff_of_subset (subset_univ B), card_univ]; omega)
    have hc₀B : c₀ ∉ B := (mem_sdiff.mp hc₀).2
    let GoodD : Finset V := (univ.erase c₀).filter fun d ↦
      (γ ^ 2 / 2) * n ≤ (#(univ.filter fun y ↦ R₁ c₀ y ∧ R₂ y d) : ℝ)
    have hGoodD_lb := card_twoStepCommon_ge R₁ R₂ hγ0.le (hR₁ c₀) hR₂
    have hB_lt_GoodD : #B < #GoodD :=
      Nat.cast_lt.mp (show (#B : ℝ) < (#GoodD : ℝ) by push_cast at hbt; linarith)
    obtain ⟨d₀, hd₀⟩ := card_pos.mp (show 0 < #(GoodD \ B) by
      have := card_sdiff_add_card_inter GoodD B
      have : #(GoodD ∩ B) ≤ #B := card_le_card inter_subset_right; omega)
    rcases mem_sdiff.mp hd₀ with ⟨hd₀G, hd₀B⟩
    rcases mem_filter.mp hd₀G with ⟨hd₀_ne, hd₀_cnt⟩
    have hc₀d₀ : c₀ ≠ d₀ := (mem_erase.mp hd₀_ne).1.symm
    let B' : Finset V := insert c₀ (insert d₀ B)
    have hB'_card : (#B' : ℝ) ≤ (#B : ℝ) + 2 := by
      have := card_insert_le c₀ (insert d₀ B); have := card_insert_le d₀ B
      exact_mod_cast (by dsimp [B']; omega : #B' ≤ #B + 2)
    obtain ⟨c', d', hc'_inj, hd'_inj, hcd'_ne, hB'_av, hcnt'⟩ :=
      ih B' (by push_cast at hbt; linarith)
    refine ⟨Fin.cons c₀ c', Fin.cons d₀ d', ?_, ?_, ?_, ?_,
      fun j ↦ Fin.cases hd₀_cnt (fun j' ↦ hcnt' j') j⟩
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact ((hB'_av j').1 (hij ▸ mem_insert_self c₀ _)).elim
      · simp only [Fin.cons_succ, Fin.cons_zero] at hij
        exact ((hB'_av i').1 (hij.symm ▸ mem_insert_self c₀ _)).elim
      · simp only [Fin.cons_succ] at hij; exact congrArg Fin.succ (hc'_inj hij)
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact ((hB'_av j').2 (hij ▸ mem_insert_of_mem (mem_insert_self d₀ B))).elim
      · simp only [Fin.cons_succ, Fin.cons_zero] at hij
        exact ((hB'_av i').2 (hij.symm ▸ mem_insert_of_mem (mem_insert_self d₀ B))).elim
      · simp only [Fin.cons_succ] at hij; exact congrArg Fin.succ (hd'_inj hij)
    · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa using hc₀d₀
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact fun h ↦ (hB'_av j').2 (h ▸ mem_insert_self c₀ _)
      · simp only [Fin.cons_succ, Fin.cons_zero]
        exact fun h ↦ (hB'_av i').1 (h ▸ mem_insert_of_mem (mem_insert_self d₀ B))
      · simp only [Fin.cons_succ]; exact hcd'_ne i' j'
    · exact fun j ↦ Fin.cases ⟨hc₀B, hd₀B⟩ (fun j' ↦
        ⟨fun h ↦ (hB'_av j').1 (mem_insert_of_mem (mem_insert_of_mem h)),
          fun h ↦ (hB'_av j').2 (mem_insert_of_mem (mem_insert_of_mem h))⟩) j

end DirectionAndSpacing

/-! ### Section 2: Slotted Oriented-Path Frame and Absorber Splice Engine -/

section SlottedAbsorber

/-- Well-spaced layout of `N` closed slot intervals `[a m, b m]` inside `[0, L_I]`, separated from
`0`, `L_I`, and one another by at least `K_conn` edges, with each slot having length at least `2`.
-/
structure IsSlotLayout (K_conn L_I N : ℕ) (a b : Fin N → ℕ) : Prop where
  one_le_K : 1 ≤ K_conn
  one_le_N : 1 ≤ N
  first_margin : K_conn ≤ a ⟨0, one_le_N⟩
  two_le_slot : ∀ m : Fin N, a m + 2 ≤ b m
  gap_margin : ∀ (m : ℕ) (hm : m + 1 < N), b ⟨m, by omega⟩ + K_conn ≤ a ⟨m + 1, hm⟩
  last_margin : b ⟨N - 1, Nat.sub_lt one_le_N Nat.one_pos⟩ + K_conn ≤ L_I

lemma IsSlotLayout.strictMono_ab {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) :
    ∀ {m₁ m₂ : Fin N}, m₁.val < m₂.val → b m₁ + K_conn ≤ a m₂ := by
  intro m₁ m₂ hlt
  obtain ⟨d, hd⟩ : ∃ d, m₂.val = m₁.val + 1 + d := ⟨m₂.val - m₁.val - 1, by omega⟩
  have haux : ∀ (d : ℕ) (hm : m₁.val + 1 + d < N), b m₁ + K_conn ≤ a ⟨m₁.val + 1 + d, hm⟩ := by
    intro d; induction d with
    | zero => intro hm; simpa using hL.gap_margin m₁.val hm
    | succ d ih =>
      intro hm
      have := ih (by omega); have := hL.two_le_slot ⟨m₁.val + 1 + d, by omega⟩
      have := hL.gap_margin (m₁.val + 1 + d) (by omega); have := hL.one_le_K
      rw [show (⟨m₁.val + 1 + (d + 1), hm⟩ : Fin N) = ⟨(m₁.val + 1 + d) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      omega
  rw [show m₂ = ⟨m₁.val + 1 + d, hd ▸ m₂.isLt⟩ from Fin.ext hd]; exact haux d _

lemma IsSlotLayout.b_lt_L_I {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) (m : Fin N) : b m < L_I := by
  have := hL.last_margin; have := hL.one_le_K
  by_cases hm : m.val = N - 1
  · rw [show m = ⟨N - 1, Nat.sub_lt hL.one_le_N Nat.one_pos⟩ from Fin.ext hm]; omega
  · have hlt : m.val < N - 1 := by have := m.isLt; omega
    have := hL.strictMono_ab (m₁ := m) (m₂ := ⟨N - 1, Nat.sub_lt hL.one_le_N Nat.one_pos⟩) hlt
    have := hL.two_le_slot ⟨N - 1, Nat.sub_lt hL.one_le_N Nat.one_pos⟩; omega

lemma IsSlotLayout.a_pos {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) (m : Fin N) : 0 < a m := by
  have := hL.first_margin; have := hL.one_le_K
  by_cases hm0 : m.val = 0
  · rw [show m = ⟨0, hL.one_le_N⟩ from Fin.ext hm0]; omega
  · have hlt : (⟨0, hL.one_le_N⟩ : Fin N).val < m.val := by dsimp; omega
    have := hL.strictMono_ab hlt; have := hL.two_le_slot ⟨0, hL.one_le_N⟩; omega

lemma IsSlotLayout.slot_closed_unique {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) {idx : ℕ} {m₁ m₂ : Fin N}
    (h₁ : a m₁ ≤ idx ∧ idx ≤ b m₁) (h₂ : a m₂ ≤ idx ∧ idx ≤ b m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
  · have := hL.strictMono_ab hlt; have := hL.one_le_K; omega
  · exact Fin.ext heq
  · have := hL.strictMono_ab hgt; have := hL.one_le_K; omega

/-- Strictly interior vertex set `{g r | 0 < r < len}` of a path `g : Fin (len + 1) → V`. -/
def slotInteriorFinset {V : Type*} [DecidableEq V] {len : ℕ} (g : Fin (len + 1) → V) :
    Finset V :=
  (univ.filter fun r : Fin (len + 1) ↦ 0 < r.val ∧ r.val < len).image g

lemma slotInteriorFinset_def {V : Type*} [DecidableEq V] {len : ℕ} (g : Fin (len + 1) → V) :
    slotInteriorFinset g =
      (univ.filter fun r : Fin (len + 1) ↦ 0 < r.val ∧ r.val < len).image g := by rfl

@[simp, grind =] theorem mem_slotInteriorFinset_iff {V : Type*} [DecidableEq V] {len : ℕ}
    {g : Fin (len + 1) → V} {v : V} :
    v ∈ slotInteriorFinset g ↔ ∃ r : Fin (len + 1), (0 < r.val ∧ r.val < len) ∧ g r = v := by
  simp [slotInteriorFinset_def]

theorem card_slotInteriorFinset_of_injective {V : Type*} [DecidableEq V] {len : ℕ}
    (hlen : 1 ≤ len) {g : Fin (len + 1) → V} (hg : Function.Injective g) :
    #(slotInteriorFinset g) = len - 1 := by
  rw [slotInteriorFinset_def, card_image_of_injective _ hg]
  have hbij : #(univ.filter fun r : Fin (len + 1) ↦ 0 < r.val ∧ r.val < len) =
      #(univ : Finset (Fin (len - 1))) :=
    card_bij (fun r hr ↦ ⟨r.val - 1, by have := (mem_filter.mp hr).2; omega⟩)
      (fun _ _ ↦ mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have := (mem_filter.mp hr₁).2; have := (mem_filter.mp hr₂).2
        have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
  rw [hbij, card_univ, Fintype.card_fin]

private def connStart {N : ℕ} (b : Fin N → ℕ) (s : Fin (N + 1)) : ℕ :=
  if hs : s.val = 0 then 0 else b ⟨s.val - 1, by omega⟩

private def connEnd {N : ℕ} (L_I : ℕ) (a : Fin N → ℕ) (s : Fin (N + 1)) : ℕ :=
  if hs : s.val < N then a ⟨s.val, hs⟩ else L_I

private lemma connStart_eq_of_ne_zero {N : ℕ} (b : Fin N → ℕ) {s : Fin (N + 1)} (hs : s.val ≠ 0) :
    connStart b s = b ⟨s.val - 1, by omega⟩ := by simp [connStart, hs]

private lemma connEnd_eq_of_lt {N : ℕ} (L_I : ℕ) (a : Fin N → ℕ)
    {s : Fin (N + 1)} (hs : s.val < N) : connEnd L_I a s = a ⟨s.val, hs⟩ := by simp [connEnd, hs]

private lemma connEnd_last {N : ℕ} (L_I : ℕ) (a : Fin N → ℕ) :
    connEnd L_I a (Fin.last N) = L_I := by simp [connEnd]

private lemma connStart_add_K_le_connEnd {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) (s : Fin (N + 1)) :
    connStart b s + K_conn ≤ connEnd L_I a s := by
  dsimp only [connStart, connEnd]; split_ifs with h0 hlt hlt'
  · rw [zero_add, show (⟨s.val, hlt⟩ : Fin N) = ⟨0, hL.one_le_N⟩ from Fin.ext h0]
    exact hL.first_margin
  · exfalso; have := hL.one_le_N; omega
  · rw [show (⟨s.val, hlt'⟩ : Fin N) = ⟨s.val - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hL.gap_margin (s.val - 1) (by omega)
  · rw [show (⟨s.val - 1, by omega⟩ : Fin N) =
        ⟨N - 1, Nat.sub_lt hL.one_le_N Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]
    exact hL.last_margin

private lemma connEnd_lt_connStart_of_lt {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) {s₁ s₂ : Fin (N + 1)} (hlt : s₁.val < s₂.val) :
    connEnd L_I a s₁ < connStart b s₂ := by
  have hs₁_lt : s₁.val < N := by have := s₂.isLt; omega
  rw [connEnd_eq_of_lt L_I a hs₁_lt, connStart_eq_of_ne_zero b (by omega)]
  rcases eq_or_lt_of_le (show s₁.val ≤ s₂.val - 1 by omega) with heq | hlt'
  · rw [show (⟨s₂.val - 1, by omega⟩ : Fin N) = ⟨s₁.val, hs₁_lt⟩ from Fin.ext heq.symm]
    have := hL.two_le_slot ⟨s₁.val, hs₁_lt⟩; omega
  · have := hL.strictMono_ab (m₁ := ⟨s₁.val, hs₁_lt⟩) (m₂ := ⟨s₂.val - 1, by omega⟩) hlt'
    have := hL.two_le_slot ⟨s₁.val, hs₁_lt⟩; have := hL.two_le_slot ⟨s₂.val - 1, by omega⟩; omega

private lemma connEnd_le_L_I {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) (s : Fin (N + 1)) : connEnd L_I a s ≤ L_I := by
  dsimp only [connEnd]; split_ifs with hlt
  · have := hL.b_lt_L_I ⟨s.val, hlt⟩; have := hL.two_le_slot ⟨s.val, hlt⟩; omega
  · exact le_rfl

private lemma sum_connLen_add_sum_slotLen_eq {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) :
    (∑ s : Fin (N + 1), (connEnd L_I a s - connStart b s)) +
      (∑ m : Fin N, (b m - a m)) = L_I := by
  have htele : ∀ (k : ℕ) (hk : k ≤ N),
      (∑ s ∈ univ.filter (fun s : Fin (N + 1) ↦ s.val ≤ k), (connEnd L_I a s - connStart b s)) +
      (∑ m ∈ univ.filter (fun m : Fin N ↦ m.val < k), (b m - a m)) =
      connEnd L_I a ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k; induction k with
    | zero =>
      intro _
      have hf1 : (univ.filter fun s : Fin (N + 1) ↦ s.val ≤ 0) = {0} := by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
        omega
      have hf2 : (univ.filter fun m : Fin N ↦ m.val < 0) = ∅ := by
        ext m; simp only [mem_filter, notMem_empty, Nat.not_lt_zero, and_false]
      rw [hf1, hf2, sum_singleton, sum_empty, show connStart b 0 = 0 by simp [connStart]]; rfl
    | succ k ih =>
      intro hk; have hk_lt : k < N := by omega
      have hf1 : (univ.filter fun s : Fin (N + 1) ↦ s.val ≤ k + 1) =
          insert ⟨k + 1, Nat.lt_succ_of_le hk⟩ (univ.filter fun s : Fin (N + 1) ↦ s.val ≤ k) := by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hf2 : (univ.filter fun m : Fin N ↦ m.val < k + 1) =
          insert ⟨k, hk_lt⟩ (univ.filter fun m : Fin N ↦ m.val < k) := by
        ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hf1, hf2, sum_insert (by simp), sum_insert (by simp)]
      have hih := ih (by omega)
      have hce : connEnd L_I a ⟨k, by omega⟩ = a ⟨k, hk_lt⟩ :=
        connEnd_eq_of_lt L_I a (s := ⟨k, by omega⟩) hk_lt
      have hcs : connStart b ⟨k + 1, Nat.lt_succ_of_le hk⟩ = b ⟨k, hk_lt⟩ := by
        simpa using connStart_eq_of_ne_zero b (s := ⟨k + 1, Nat.lt_succ_of_le hk⟩) (by dsimp; omega)
      have h2s := hL.two_le_slot ⟨k, hk_lt⟩
      have hstep := connStart_add_K_le_connEnd hL ⟨k + 1, Nat.lt_succ_of_le hk⟩
      omega
  have hall1 : (univ.filter fun s : Fin (N + 1) ↦ s.val ≤ N) = univ := by
    ext s; simp [Nat.lt_succ_iff.mp s.isLt]
  have hall2 : (univ.filter fun m : Fin N ↦ m.val < N) = univ := by ext m; simp
  have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  simpa [hall1, hall2, hlast, connEnd_last L_I a] using htele N le_rfl

private lemma sum_connLen_le_L_I {K_conn L_I N : ℕ} {a b : Fin N → ℕ}
    (hL : IsSlotLayout K_conn L_I N a b) :
    ∑ s : Fin (N + 1), (connEnd L_I a s - connStart b s) ≤ L_I :=
  (Nat.le_add_right _ _).trans_eq (sum_connLen_add_sum_slotLen_eq hL)

/-- Pure combinatorial splicing of `N` closed slot paths `S m` and `N + 1` connector paths `P s`
matching at the `2 * N` boundary junctions. -/
private lemma exists_spliced_orientedPath {V : Type*} [DecidableEq V] {D : Digraph V}
    {K_conn L_I N : ℕ} {a b : Fin N → ℕ} (hL : IsSlotLayout K_conn L_I N a b)
    (dirs : Fin L_I → Bool)
    (P : ∀ s : Fin (N + 1), Fin (connEnd L_I a s - connStart b s + 1) → V)
    (S : ∀ m : Fin N, Fin (b m - a m + 1) → V)
    (hmatch_left : ∀ m : Fin N, P ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ (Fin.last _) = S m 0)
    (hmatch_right : ∀ m : Fin N, S m (Fin.last _) = P ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ 0)
    (hP_adj : ∀ (s : Fin (N + 1)) (r : Fin (connEnd L_I a s - connStart b s)),
      have hlt : connStart b s + r.val < L_I := by
        have := connEnd_le_L_I hL s; have := connStart_add_K_le_connEnd hL s
        have := hL.one_le_K; omega
      if dirs ⟨connStart b s + r.val, hlt⟩ then D.Adj (P s r.castSucc) (P s r.succ)
      else D.Adj (P s r.succ) (P s r.castSucc))
    (hS_adj : ∀ (m : Fin N) (r : Fin (b m - a m)),
      have hlt : a m + r.val < L_I := by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega
      if dirs ⟨a m + r.val, hlt⟩ then D.Adj (S m r.castSucc) (S m r.succ)
      else D.Adj (S m r.succ) (S m r.castSucc)) :
    ∃ f : Fin (L_I + 1) → V,
      f 0 = P 0 0 ∧ f (Fin.last L_I) = P (Fin.last N) (Fin.last _) ∧
      univ.image f =
        ({P 0 0, P (Fin.last N) (Fin.last _)} ∪ (univ.image fun m : Fin N ↦ S m 0) ∪
          (univ.image fun m : Fin N ↦ S m (Fin.last _)) ∪
          (univ.biUnion fun s : Fin (N + 1) ↦ slotInteriorFinset (P s))) ∪
        (univ.biUnion fun m : Fin N ↦ slotInteriorFinset (S m)) ∧
      ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
        else D.Adj (f i.succ) (f i.castSucc) := by
  classical
  have h0N : (0 : Fin (N + 1)).val < N := hL.one_le_N
  have hopen_cover : ∀ x : ℕ, x ≤ L_I → x ≠ 0 → x ≠ L_I →
      (∀ m : Fin N, ¬ (a m ≤ x ∧ x ≤ b m)) →
      ∃ s : Fin (N + 1), connStart b s < x ∧ x < connEnd L_I a s := by
    intro x hx hne0 hneL hnslot
    by_cases h0 : x < a ⟨0, hL.one_le_N⟩
    · exact ⟨0, by simp [connStart]; omega, by rwa [connEnd_eq_of_lt L_I a h0N]⟩
    · have ha0_lt : a ⟨0, hL.one_le_N⟩ < x := by
        have := hnslot ⟨0, hL.one_le_N⟩; have := hL.two_le_slot ⟨0, hL.one_le_N⟩; omega
      let S_lt : Finset (Fin N) := univ.filter fun m ↦ a m < x
      have hSne : S_lt.Nonempty := ⟨⟨0, hL.one_le_N⟩, mem_filter.mpr ⟨mem_univ _, ha0_lt⟩⟩
      let m₀ : Fin N := S_lt.max' hSne
      have hm₀_lt : a m₀ < x := (mem_filter.mp (S_lt.max'_mem hSne)).2
      have hb_lt : b m₀ < x := by have := hnslot m₀; omega
      refine ⟨⟨m₀.val + 1, Nat.succ_lt_succ m₀.isLt⟩, by simpa [connStart] using hb_lt, ?_⟩
      dsimp only [connEnd]; split_ifs with hlt
      · by_contra hge
        have hmem : (⟨m₀.val + 1, hlt⟩ : Fin N) ∈ S_lt := mem_filter.mpr ⟨mem_univ _, by
          have := hnslot ⟨m₀.val + 1, hlt⟩; have := hL.two_le_slot ⟨m₀.val + 1, hlt⟩; omega⟩
        have hle := Fin.le_iff_val_le_val.mp (S_lt.le_max' _ hmem); dsimp at hle; omega
      · omega
  have hopen_unique : ∀ {x : ℕ} {s₁ s₂ : Fin (N + 1)},
      connStart b s₁ < x ∧ x < connEnd L_I a s₁ →
      connStart b s₂ < x ∧ x < connEnd L_I a s₂ → s₁ = s₂ := fun {x s₁ s₂} h₁ h₂ ↦ by
    rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
    · have := connEnd_lt_connStart_of_lt hL hlt; omega
    · exact Fin.ext heq
    · have := connEnd_lt_connStart_of_lt hL hgt; omega
  let f : Fin (L_I + 1) → V := fun idx ↦
    if h0 : idx.val = 0 then P 0 0
    else if hLI : idx.val = L_I then P (Fin.last N) (Fin.last _)
    else if hsl : ∃ m : Fin N, a m ≤ idx.val ∧ idx.val ≤ b m then
      S hsl.choose ⟨idx.val - a hsl.choose, by have := hsl.choose_spec; omega⟩
    else
      let hs := hopen_cover idx.val (Nat.le_of_lt_succ idx.isLt) h0 hLI (not_exists.mp hsl)
      P hs.choose ⟨idx.val - connStart b hs.choose, by have := hs.choose_spec; omega⟩
  have h0_lt_LI : 0 < L_I := by have := hL.b_lt_L_I ⟨0, hL.one_le_N⟩; omega
  have hf_last : f (Fin.last L_I) = P (Fin.last N) (Fin.last _) := by simp [f, ne_of_gt h0_lt_LI]
  have hf_slot : ∀ (m : Fin N) (r : Fin (b m - a m + 1)),
      f ⟨a m + r.val, by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega⟩ = S m r := by
    intro m r
    have hpos := hL.a_pos m; have hltL := hL.b_lt_L_I m; have hsl2 := hL.two_le_slot m
    have hr_lt := r.isLt
    have hne0 : a m + r.val ≠ 0 := by omega
    have hneL : a m + r.val ≠ L_I := by omega
    have hex : ∃ m' : Fin N, a m' ≤ a m + r.val ∧ a m + r.val ≤ b m' := ⟨m, by omega, by omega⟩
    simp only [f, hne0, hneL, hex, ↓reduceDIte]
    generalize_proofs hp1
    have hcast : ∀ (m' : Fin N) (hm' : m = m')
        (hlt : a m + r.val - a m' < b m' - a m' + 1),
        S m' ⟨a m + r.val - a m', hlt⟩ = S m r := by
      rintro _ rfl _; exact congrArg (S m) (Fin.ext (by dsimp; omega))
    exact hcast hex.choose (hL.slot_closed_unique ⟨by omega, by omega⟩ hex.choose_spec) hp1
  have hf_conn : ∀ (s : Fin (N + 1)) (r : Fin (connEnd L_I a s - connStart b s + 1)),
      f ⟨connStart b s + r.val, by
        have := connEnd_le_L_I hL s; have := connStart_add_K_le_connEnd hL s
        have := hL.one_le_K; omega⟩ = P s r := by
    intro s r
    have hstep_s := connStart_add_K_le_connEnd hL s
    have h1K := hL.one_le_K; have hce_le := connEnd_le_L_I hL s
    by_cases hr0 : r.val = 0
    · rw [show r = 0 from Fin.ext hr0]
      by_cases hs0 : s.val = 0
      · rw [show s = 0 from Fin.ext hs0]; simp [f, connStart]
      · let m : Fin N := ⟨s.val - 1, by omega⟩
        have hcs : connStart b s = b m := connStart_eq_of_ne_zero b hs0
        have hslm := hL.two_le_slot m
        have hidx : (⟨connStart b s + (0 : Fin (connEnd L_I a s - connStart b s + 1)).val,
              by simp only [Fin.val_zero, add_zero]; omega⟩ : Fin (L_I + 1)) =
            ⟨a m + (Fin.last (b m - a m)).val, by have := hL.b_lt_L_I m; omega⟩ := by
          ext; simp only [Fin.val_zero, add_zero, Fin.val_last, hcs]; omega
        have hs_eq : s = ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hidx, hf_slot m (Fin.last _), hmatch_right m, ← hs_eq]
    · by_cases hrlast : r.val = connEnd L_I a s - connStart b s
      · rw [show r = Fin.last _ from Fin.ext hrlast]
        by_cases hslt : s.val < N
        · let m : Fin N := ⟨s.val, hslt⟩
          have hce : connEnd L_I a s = a m := connEnd_eq_of_lt L_I a hslt
          have hslm := hL.two_le_slot m
          have hidx : (⟨connStart b s + (Fin.last (connEnd L_I a s - connStart b s)).val,
                by simp only [Fin.val_last]; omega⟩ : Fin (L_I + 1)) =
              ⟨a m + (0 : Fin (b m - a m + 1)).val, by have := hL.b_lt_L_I m; omega⟩ := by
            ext; simp only [Fin.val_last, Fin.val_zero, add_zero]; omega
          rw [hidx, hf_slot m 0, ← hmatch_left m]
        · have hs_eq : s = Fin.last N := Fin.ext (by have := s.isLt; simp; omega)
          subst hs_eq
          have hce : connEnd L_I a (Fin.last N) = L_I := connEnd_last L_I a
          have hidx : (⟨connStart b (Fin.last N) +
                (Fin.last (connEnd L_I a (Fin.last N) - connStart b (Fin.last N))).val,
                by simp only [Fin.val_last]; omega⟩ : Fin (L_I + 1)) =
              Fin.last L_I := by ext; simp only [Fin.val_last]; omega
          rw [hidx, hf_last]
      · set x := connStart b s + r.val; have hr_lt := r.isLt
        have hcs_lt : connStart b s < x := by dsimp [x]; omega
        have hx_lt : x < connEnd L_I a s := by dsimp [x]; omega
        have hx_ne0 : x ≠ 0 := by omega
        have hx_neL : x ≠ L_I := by omega
        have hnsl : ¬ ∃ m : Fin N, a m ≤ x ∧ x ≤ b m := by
          rintro ⟨m, hma, hmb⟩
          by_cases hms : m.val < s.val
          · have hcs_eq := connStart_eq_of_ne_zero b (show s.val ≠ 0 by omega)
            rcases eq_or_lt_of_le (show m.val ≤ s.val - 1 by omega) with heq | hlt'
            · rw [show (⟨s.val - 1, by omega⟩ : Fin N) = m from Fin.ext heq.symm] at hcs_eq; omega
            · have := hL.strictMono_ab (m₁ := m) (m₂ := ⟨s.val - 1, by omega⟩) hlt'
              have := hL.two_le_slot ⟨s.val - 1, by omega⟩; omega
          · have hslt : s.val < N := by have := m.isLt; omega
            have hce_eq := connEnd_eq_of_lt L_I a hslt
            rcases eq_or_lt_of_le (show s.val ≤ m.val by omega) with heq | hlt'
            · rw [show (⟨s.val, hslt⟩ : Fin N) = m from Fin.ext heq] at hce_eq; omega
            · have := hL.strictMono_ab (m₁ := ⟨s.val, hslt⟩) (m₂ := m) hlt'
              have := hL.two_le_slot ⟨s.val, hslt⟩; omega
        simp only [f, show connStart b s + r.val ≠ 0 from hx_ne0,
          show connStart b s + r.val ≠ L_I from hx_neL,
          show ¬ ∃ m : Fin N, a m ≤ connStart b s + r.val ∧ connStart b s + r.val ≤ b m from hnsl,
          ↓reduceDIte]
        generalize_proofs hp1 hp2
        have hcast : ∀ (s' : Fin (N + 1)) (hs' : s = s')
            (hlt : connStart b s + r.val - connStart b s' <
              connEnd L_I a s' - connStart b s' + 1),
            P s' ⟨connStart b s + r.val - connStart b s', hlt⟩ = P s r := by
          rintro _ rfl _; exact congrArg (P s) (Fin.ext (by dsimp; omega))
        exact hcast hp1.choose (hopen_unique ⟨hcs_lt, hx_lt⟩ hp1.choose_spec) hp2
  refine ⟨f, by simp [f], hf_last, ?_, ?_⟩
  · ext v
    simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
      mem_biUnion, mem_slotInteriorFinset_iff]
    constructor
    · rintro ⟨idx, rfl⟩
      by_cases h0 : idx.val = 0
      · rw [show idx = 0 from Fin.ext h0]; simp [f]
      · by_cases hLI : idx.val = L_I
        · rw [show idx = Fin.last L_I from Fin.ext hLI, hf_last]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
        · by_cases hsl : ∃ m : Fin N, a m ≤ idx.val ∧ idx.val ≤ b m
          · obtain ⟨m, hma, hmb⟩ := hsl
            let r : Fin (b m - a m + 1) := ⟨idx.val - a m, by omega⟩
            rw [show idx = ⟨a m + r.val, by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega⟩
              from Fin.ext (by dsimp [r]; omega), hf_slot m r]
            by_cases hr0 : r.val = 0
            · rw [show r = 0 from Fin.ext hr0]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m, rfl⟩)))
            · by_cases hrl : r.val = b m - a m
              · rw [show r = Fin.last _ from Fin.ext hrl]; exact Or.inl (Or.inl (Or.inr ⟨m, rfl⟩))
              · exact Or.inr ⟨m, r, ⟨by omega, by have := r.isLt; omega⟩, rfl⟩
          · obtain ⟨s, hcs, hce⟩ := hopen_cover idx.val (Nat.le_of_lt_succ idx.isLt) h0 hLI
              (not_exists.mp hsl)
            let r : Fin (connEnd L_I a s - connStart b s + 1) :=
              ⟨idx.val - connStart b s, by omega⟩
            rw [show idx = ⟨connStart b s + r.val, by
                  have := connEnd_le_L_I hL s; have := connStart_add_K_le_connEnd hL s
                  have := hL.one_le_K; omega⟩ from Fin.ext (by dsimp [r]; omega), hf_conn s r]
            exact Or.inl (Or.inr ⟨s, r, ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩, rfl⟩)
    · rintro (((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨s, r, _, rfl⟩) | ⟨m, r, _, rfl⟩)
      · exact ⟨0, by simp [f]⟩
      · exact ⟨Fin.last L_I, hf_last⟩
      · exact ⟨⟨a m + 0, by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega⟩, hf_slot m 0⟩
      · exact ⟨⟨a m + (Fin.last (b m - a m)).val,
          by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega⟩, hf_slot m (Fin.last _)⟩
      · exact ⟨⟨connStart b s + r.val, by
          have := connEnd_le_L_I hL s; have := connStart_add_K_le_connEnd hL s
          have := hL.one_le_K; omega⟩, hf_conn s r⟩
      · exact ⟨⟨a m + r.val, by have := hL.b_lt_L_I m; have := hL.two_le_slot m; omega⟩,
          hf_slot m r⟩
  · intro i
    by_cases hsl : ∃ m : Fin N, a m ≤ i.val ∧ i.val < b m
    · obtain ⟨m, hma, hmb⟩ := hsl; have hslm := hL.two_le_slot m
      let r : Fin (b m - a m) := ⟨i.val - a m, by omega⟩
      have hcs_eq : i.castSucc = ⟨a m + r.castSucc.val, by have := hL.b_lt_L_I m; omega⟩ :=
        Fin.ext (by simp [r]; omega)
      have hsc_eq : i.succ = ⟨a m + r.succ.val, by have := hL.b_lt_L_I m; omega⟩ :=
        Fin.ext (by simp [r]; omega)
      have hd_eq : dirs i = dirs ⟨a m + r.val, by have := hL.b_lt_L_I m; omega⟩ :=
        congrArg dirs (Fin.ext (by dsimp [r]; omega))
      rw [hcs_eq, hsc_eq, hf_slot m r.castSucc, hf_slot m r.succ, hd_eq]; exact hS_adj m r
    · push Not at hsl
      have hex_s : ∃ s : Fin (N + 1), connStart b s ≤ i.val ∧ i.val < connEnd L_I a s := by
        by_cases hi0 : i.val = 0
        · exact ⟨0, by simp [connStart, hi0],
            by rw [hi0, connEnd_eq_of_lt L_I a h0N]; exact hL.a_pos ⟨0, hL.one_le_N⟩⟩
        · by_cases hsl' : ∃ m : Fin N, a m ≤ i.val ∧ i.val ≤ b m
          · obtain ⟨m, hma, hmb⟩ := hsl'
            have hi_eq : i.val = b m := by have := hsl m hma; omega
            refine ⟨⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩, by simp [connStart, hi_eq], ?_⟩
            dsimp only [connEnd]; split_ifs with hlt
            · have hg := hL.gap_margin m.val hlt
              rw [show (⟨m.val, by omega⟩ : Fin N) = m from Fin.ext rfl] at hg
              have := hL.one_le_K; omega
            · exact i.isLt
          · obtain ⟨s, hcs, hce⟩ := hopen_cover i.val (Nat.le_of_lt i.isLt) hi0
              (ne_of_lt i.isLt) (not_exists.mp hsl')
            exact ⟨s, Nat.le_of_lt hcs, hce⟩
      obtain ⟨s, hcs, hce⟩ := hex_s
      have hstep_s := connStart_add_K_le_connEnd hL s; have h1K := hL.one_le_K
      let r : Fin (connEnd L_I a s - connStart b s) := ⟨i.val - connStart b s, by omega⟩
      have hcs_eq : i.castSucc =
          ⟨connStart b s + r.castSucc.val, by have := connEnd_le_L_I hL s; omega⟩ :=
        Fin.ext (by simp [r]; omega)
      have hsc_eq : i.succ =
          ⟨connStart b s + r.succ.val, by have := connEnd_le_L_I hL s; omega⟩ :=
        Fin.ext (by simp [r]; omega)
      have hd_eq : dirs i = dirs ⟨connStart b s + r.val, by have := connEnd_le_L_I hL s; omega⟩ :=
        congrArg dirs (Fin.ext (by dsimp [r]; omega))
      rw [hcs_eq, hsc_eq, hf_conn s r.castSucc, hf_conn s r.succ, hd_eq]; exact hP_adj s r

private lemma exists_orientedPath_between_avoiding_of_symm {V : Type*} [Fintype V]
    {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {F : Finset V} (hF : (#F : ℝ) ≤ (ν ^ 2 / 8) * (Fintype.card V : ℝ))
    (hFn : (#F : ℝ) + 3 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    {x y : V} (hxF : x ∉ F) (hyF : y ∉ F) (hxy : x ≠ y)
    {k : ℕ} (hk_low : Nat.ceil (2 / ν ^ 3) ≤ k)
    (hk_high : (k : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (dirs : Fin k → Bool) :
    ∃ f : Fin (k + 1) → V,
      Function.Injective f ∧ (∀ i : Fin (k + 1), f i ∉ F) ∧
      f 0 = x ∧ f (Fin.last k) = y ∧
      ∀ i : Fin k, if dirs i then D.Adj (f i.castSucc) (f i.succ)
        else D.Adj (f i.succ) (f i.castSucc) := by
  rcases hD with hDout | hDrev
  · exact exists_orientedPath_between_avoiding_of_isRobustOutExpander hDout hdeg hν0 hν4 hντ
      hτη hντη h4τ hF hFn hxF hyF hxy hk_low hk_high dirs
  · obtain ⟨f, hinj, hav, hf0, hfk, hadj⟩ :=
      exists_orientedPath_between_avoiding_of_isRobustOutExpander hDrev
        (by rwa [minSemidegree_reverse]) hν0 hν4 hντ hτη hντη h4τ hF hFn hxF hyF hxy
        hk_low hk_high (fun i ↦ !dirs i)
    refine ⟨f, hinj, hav, hf0, hfk, fun i ↦ ?_⟩
    have hi := hadj i; cases hd : dirs i <;> simpa [hd] using hi

/-- Simultaneous construction of `R` internally vertex-disjoint short oriented connector paths
`P s : Fin (len s + 1) → V` avoiding a reserved set `Reserved` in a robust `(ν, τ)`-out-expander
(or in-expander `D.reverse.IsRobustOutExpander ν τ`). -/
theorem exists_connector_family {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    (R : ℕ) (len : Fin R → ℕ) (d : ∀ s : Fin R, Fin (len s) → Bool)
    (u_end v_end : Fin R → V) (Reserved : Finset V)
    (huv_ne : ∀ s : Fin R, u_end s ≠ v_end s)
    (hlen_lo : ∀ s : Fin R, Nat.ceil (2 / ν ^ 3) ≤ len s)
    (hlen_hi : ∀ s : Fin R, (len s : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (hF_nu : (#Reserved : ℝ) + (∑ s : Fin R, (len s : ℝ)) ≤ (ν ^ 2 / 8) * (Fintype.card V : ℝ))
    (hF_tau : (#Reserved : ℝ) + (∑ s : Fin R, (len s : ℝ)) + 3 ≤
      (1 - 4 * τ) * (Fintype.card V : ℝ)) :
    ∃ P : ∀ s : Fin R, Fin (len s + 1) → V,
      (∀ s : Fin R, Function.Injective (P s) ∧
        P s 0 = u_end s ∧ P s (Fin.last (len s)) = v_end s ∧
        (∀ r : Fin (len s), if d s r then D.Adj (P s r.castSucc) (P s r.succ)
          else D.Adj (P s r.succ) (P s r.castSucc)) ∧
        ∀ v ∈ slotInteriorFinset (P s), v ∉ Reserved) ∧
      ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ →
        Disjoint (slotInteriorFinset (P s₁)) (slotInteriorFinset (P s₂)) := by
  induction R generalizing Reserved with
  | zero => exact ⟨fun s ↦ s.elim0, fun s ↦ s.elim0, fun s₁ ↦ s₁.elim0⟩
  | succ R ih =>
    let F₀ : Finset V := (Reserved.erase (u_end 0)).erase (v_end 0)
    have hF₀_le : (#F₀ : ℝ) ≤ (#Reserved : ℝ) :=
      Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans (card_le_card (erase_subset _ _)))
    have hsum_nn : 0 ≤ ∑ s : Fin (R + 1), (len s : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    obtain ⟨p₀, hp₀_inj, hp₀_av, hp₀_0, hp₀_last, hp₀_adj⟩ :=
      exists_orientedPath_between_avoiding_of_symm hD hdeg hν0 hν4 hντ hτη hντη h4τ
        (F := F₀) (by linarith) (by linarith)
        (fun h ↦ (mem_erase.mp (erase_subset _ _ h)).1 rfl)
        (fun h ↦ (mem_erase.mp h).1 rfl) (huv_ne 0) (hlen_lo 0) (hlen_hi 0) (d 0)
    have hp₀_int_av : ∀ v ∈ slotInteriorFinset p₀, v ∉ Reserved := fun v hv hvR ↦ by
      obtain ⟨r, ⟨hr0, hrlen⟩, rfl⟩ := mem_slotInteriorFinset_iff.mp hv
      have hne_u : p₀ r ≠ u_end 0 := fun h ↦ by
        have hv0 := congrArg Fin.val (hp₀_inj (h.trans hp₀_0.symm))
        simp only [Fin.val_zero] at hv0; omega
      have hne_v : p₀ r ≠ v_end 0 := fun h ↦ by
        have hv1 := congrArg Fin.val (hp₀_inj (h.trans hp₀_last.symm))
        simp only [Fin.val_last] at hv1; omega
      exact hp₀_av r (mem_erase.mpr ⟨hne_v, mem_erase.mpr ⟨hne_u, hvR⟩⟩)
    let Reserved' : Finset V := Reserved ∪ slotInteriorFinset p₀
    have hlen0_pos : 1 ≤ len 0 :=
      (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))).trans (hlen_lo 0)
    have hR'_card : (#Reserved' : ℝ) ≤ (#Reserved : ℝ) + (len 0 : ℝ) := by
      have h1 : #Reserved' ≤ #Reserved + (len 0 - 1) :=
        (card_union_le Reserved (slotInteriorFinset p₀)).trans_eq
          (by rw [card_slotInteriorFinset_of_injective hlen0_pos hp₀_inj])
      exact_mod_cast (by omega : #Reserved' ≤ #Reserved + len 0)
    have hsum_split : ∑ s : Fin (R + 1), (len s : ℝ) =
        (len 0 : ℝ) + ∑ s' : Fin R, (len s'.succ : ℝ) := Fin.sum_univ_succ _
    obtain ⟨P', hP'_ok, hP'_disj⟩ := ih (fun s' ↦ len s'.succ) (fun s' ↦ d s'.succ)
      (fun s' ↦ u_end s'.succ) (fun s' ↦ v_end s'.succ) Reserved'
      (fun s' ↦ huv_ne s'.succ) (fun s' ↦ hlen_lo s'.succ) (fun s' ↦ hlen_hi s'.succ)
      (by linarith) (by linarith)
    refine ⟨Fin.cases p₀ P', fun s ↦ Fin.cases ⟨hp₀_inj, hp₀_0, hp₀_last, hp₀_adj, hp₀_int_av⟩
      (fun s' ↦ ⟨(hP'_ok s').1, (hP'_ok s').2.1, (hP'_ok s').2.2.1, (hP'_ok s').2.2.2.1,
        fun v hv hvR ↦ (hP'_ok s').2.2.2.2 v hv (mem_union_left _ hvR)⟩) s, ?_⟩
    intro s₁ s₂
    refine Fin.cases ?_ (fun s₁' ↦ ?_) s₁ <;> refine Fin.cases ?_ (fun s₂' ↦ ?_) s₂ <;> intro hne
    · exact (hne rfl).elim
    · rw [disjoint_left]; exact fun v hv1 hv2 ↦ (hP'_ok s₂').2.2.2.2 v hv2 (mem_union_right _ hv1)
    · rw [disjoint_left]; exact fun v hv1 hv2 ↦ (hP'_ok s₁').2.2.2.2 v hv1 (mem_union_right _ hv2)
    · exact hP'_disj s₁' s₂' fun h ↦ hne (congrArg Fin.succ h)

private lemma slot_index_card_identity {K_conn L_I t M : ℕ} {a b : Fin (t + M) → ℕ}
    (hL : IsSlotLayout K_conn L_I (t + M) a b)
    (hgap_two : ∀ j : Fin t, b ⟨j.val, by omega⟩ = a ⟨j.val, by omega⟩ + 2) :
    2 + 2 * (t + M) + (∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s - 1)) +
      (∑ i : Fin M, (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ - 1)) + t = L_I + 1 := by
  have hpart := sum_connLen_add_sum_slotLen_eq hL
  have hc_sum : (∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s - 1)) + (t + M + 1) =
      ∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s) := by
    calc (∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s - 1)) + (t + M + 1)
        = (∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s - 1)) +
            ∑ _s : Fin (t + M + 1), 1 := by simp
      _ = ∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s - 1 + 1) := sum_add_distrib.symm
      _ = ∑ s : Fin (t + M + 1), (connEnd L_I a s - connStart b s) := sum_congr rfl fun s _ ↦ by
            have := connStart_add_K_le_connEnd hL s; have := hL.one_le_K; omega
  have hm_sum : (t + ∑ i : Fin M, (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ - 1)) +
      (t + M) = ∑ m : Fin (t + M), (b m - a m) := by
    have h1 : ∑ m : Fin (t + M), (b m - a m) =
        (∑ m : Fin (t + M), (b m - a m - 1)) + (t + M) := by
      calc ∑ m : Fin (t + M), (b m - a m)
          = ∑ m : Fin (t + M), (b m - a m - 1 + 1) :=
              sum_congr rfl fun m _ ↦ by have := hL.two_le_slot m; omega
        _ = (∑ m : Fin (t + M), (b m - a m - 1)) + ∑ _m : Fin (t + M), 1 := sum_add_distrib
        _ = (∑ m : Fin (t + M), (b m - a m - 1)) + (t + M) := by simp
    rw [h1]; congr 1; rw [Fin.sum_univ_add]
    have hg : ∑ j : Fin t, (b (Fin.castAdd M j) - a (Fin.castAdd M j) - 1) = t := by
      have hg1 : ∀ j : Fin t, b (Fin.castAdd M j) - a (Fin.castAdd M j) - 1 = 1 := fun j ↦ by
        rw [show Fin.castAdd M j = ⟨j.val, by omega⟩ from Fin.ext rfl, hgap_two j]; omega
      simp [hg1]
    have hi : ∑ i : Fin M, (b (Fin.natAdd t i) - a (Fin.natAdd t i) - 1) =
        ∑ i : Fin M, (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ - 1) :=
      sum_congr rfl fun i _ ↦ by rw [show Fin.natAdd t i = ⟨t + i.val, by omega⟩ from Fin.ext rfl]
    rw [hg, hi]
  omega

/-- **Master slotted oriented-path absorber assembly**: given a well-spaced layout of `t + M`
slots (`t` two-edge gap slots followed by `M` absorber slots) along `dirs : Fin L_I → Bool`,
endpoint vertices `leftV, rightV`, base absorber slot paths `baseSlot`, and a reconfiguration rule
producing gap centers `gapMid` and reconfigured absorber slot paths `absSlot` conserving the union
of interior vertices whenever `Disjoint U Reserved₀` and `#U = t`, there exists an absorbing set
`S_abs` of size `L_I + 1 - t` containing `v_start` and a distinct `v_end` that absorbs every `t`-set
`U` disjoint from `S_abs` into a spanning copy of `orientedPath L_I dirs` on `S_abs ∪ U`. -/
theorem exists_slotted_absorber {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {L_I t M : ℕ} (ht1 : 1 ≤ t)
    (hLI_hi : (L_I : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 16)
    (hLI_tau : 2 * (L_I : ℝ) + 5 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    (hn_nu : 32 / ν ^ 2 ≤ (Fintype.card V : ℝ))
    (dirs : Fin L_I → Bool) (v_start : V) {a b : Fin (t + M) → ℕ}
    (hLayout : IsSlotLayout (Nat.ceil (2 / ν ^ 3)) L_I (t + M) a b)
    (hgap_two : ∀ j : Fin t, b ⟨j.val, by omega⟩ = a ⟨j.val, by omega⟩ + 2)
    (leftV rightV : Fin (t + M) → V)
    (hlv_inj : Function.Injective leftV) (hrv_inj : Function.Injective rightV)
    (hlrv_ne : ∀ m₁ m₂ : Fin (t + M), leftV m₁ ≠ rightV m₂)
    (hstart_av : ∀ m : Fin (t + M), leftV m ≠ v_start ∧ rightV m ≠ v_start)
    (baseSlot : ∀ i : Fin M, Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ + 1) → V)
    (hbase_inj : ∀ i : Fin M, Function.Injective (baseSlot i))
    (hbase_av : ∀ i : Fin M, ∀ v ∈ slotInteriorFinset (baseSlot i),
      v ≠ v_start ∧ ∀ m : Fin (t + M), v ≠ leftV m ∧ v ≠ rightV m)
    (hbase_disj : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ →
      Disjoint (slotInteriorFinset (baseSlot i₁)) (slotInteriorFinset (baseSlot i₂)))
    (hreconf : ∀ U : Finset V,
      Disjoint U (insert v_start ((univ.image leftV ∪ univ.image rightV) ∪
        univ.biUnion fun i : Fin M ↦ slotInteriorFinset (baseSlot i))) →
      #U = t →
      ∃ (gapMid : Fin t → V)
        (absSlot : ∀ i : Fin M, Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ + 1) → V),
        (∀ j : Fin t,
          have hlt0 : a ⟨j.val, by omega⟩ < L_I := by
            have := hLayout.b_lt_L_I ⟨j.val, by omega⟩
            have := hLayout.two_le_slot ⟨j.val, by omega⟩; omega
          have hlt1 : a ⟨j.val, by omega⟩ + 1 < L_I := by
            have := hLayout.b_lt_L_I ⟨j.val, by omega⟩
            have := hLayout.two_le_slot ⟨j.val, by omega⟩; omega
          (if dirs ⟨a ⟨j.val, by omega⟩, hlt0⟩ then D.Adj (leftV ⟨j.val, by omega⟩) (gapMid j)
          else D.Adj (gapMid j) (leftV ⟨j.val, by omega⟩)) ∧
          (if dirs ⟨a ⟨j.val, by omega⟩ + 1, hlt1⟩ then D.Adj (gapMid j) (rightV ⟨j.val, by omega⟩)
          else D.Adj (rightV ⟨j.val, by omega⟩) (gapMid j))) ∧
        (∀ i : Fin M,
          absSlot i 0 = leftV ⟨t + i.val, by omega⟩ ∧
          absSlot i (Fin.last _) = rightV ⟨t + i.val, by omega⟩ ∧
          ∀ r : Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩),
            have hlt : a ⟨t + i.val, by omega⟩ + r.val < L_I := by
              have := hLayout.b_lt_L_I ⟨t + i.val, by omega⟩
              have := hLayout.two_le_slot ⟨t + i.val, by omega⟩; omega
            if dirs ⟨a ⟨t + i.val, by omega⟩ + r.val, hlt⟩ then
              D.Adj (absSlot i r.castSucc) (absSlot i r.succ)
            else D.Adj (absSlot i r.succ) (absSlot i r.castSucc)) ∧
        univ.image gapMid ∪ (univ.biUnion fun i : Fin M ↦ slotInteriorFinset (absSlot i)) =
          (univ.biUnion fun i : Fin M ↦ slotInteriorFinset (baseSlot i)) ∪ U) :
    ∃ (S_abs : Finset V) (v_end : V),
      #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
      ∀ U : Finset V, Disjoint U S_abs → #U = t →
        ∃ f : Fin (L_I + 1) → V,
          Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
          univ.image f = S_abs ∪ U ∧
          ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
            else D.Adj (f i.succ) (f i.castSucc) := by
  classical
  have hidx_id := slot_index_card_identity hLayout hgap_two
  let BaseInt : Finset V := univ.biUnion fun i : Fin M ↦ slotInteriorFinset (baseSlot i)
  let Reserved₀ : Finset V := insert v_start ((univ.image leftV ∪ univ.image rightV) ∪ BaseInt)
  have hBaseInt_card : #BaseInt =
      ∑ i : Fin M, (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ - 1) := by
    rw [card_biUnion (fun i₁ _ i₂ _ hne ↦ hbase_disj i₁ i₂ hne)]
    refine sum_congr rfl fun i _ ↦ ?_
    have := hLayout.two_le_slot ⟨t + i.val, by omega⟩
    exact card_slotInteriorFinset_of_injective (by omega) (hbase_inj i)
  have hRes₀_le : #Reserved₀ ≤ L_I := by
    have h1 : #Reserved₀ ≤ ((t + M) + (t + M) + #BaseInt) + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans_eq (by simp)) (card_image_le.trans_eq (by simp)))
    rw [hBaseInt_card] at h1; omega
  have hRes₀_lt_n : #Reserved₀ < Fintype.card V := by
    have hn_pos : 0 < (Fintype.card V : ℝ) :=
      pos_of_mul_pos_right (by linarith) (sub_pos.mpr h4τ).le
    have h4τ_nn : 0 ≤ 4 * τ := by linarith
    have hLI_nn : (0 : ℝ) ≤ (L_I : ℝ) := Nat.cast_nonneg _
    exact lt_of_le_of_lt hRes₀_le (Nat.cast_lt (α := ℝ).mp (by nlinarith))
  obtain ⟨v_end, hv_end_mem⟩ := card_pos.mp (show 0 < #(univ \ Reserved₀) by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
  have hv_end_not : v_end ∉ Reserved₀ := (mem_sdiff.mp hv_end_mem).2
  have hv_end_ne_start : v_end ≠ v_start := fun h ↦ hv_end_not (h ▸ mem_insert_self _ _)
  let Reserved : Finset V := insert v_end Reserved₀
  have hRes_le : (#Reserved : ℝ) ≤ (L_I : ℝ) + 1 := by
    exact_mod_cast (card_insert_le v_end Reserved₀).trans (Nat.add_le_add_right hRes₀_le 1)
  let cLen : Fin (t + M + 1) → ℕ := fun s ↦ connEnd L_I a s - connStart b s
  let cDirs : ∀ s : Fin (t + M + 1), Fin (cLen s) → Bool := fun s r ↦
    dirs ⟨connStart b s + r.val, by
      have := connEnd_le_L_I hLayout s; have := connStart_add_K_le_connEnd hLayout s
      have := hLayout.one_le_K; have := r.isLt; dsimp [cLen] at this; omega⟩
  let cU : Fin (t + M + 1) → V := fun s ↦
    if hs : s.val = 0 then v_start else rightV ⟨s.val - 1, by omega⟩
  let cV : Fin (t + M + 1) → V := fun s ↦
    if hs : s.val < t + M then leftV ⟨s.val, hs⟩ else v_end
  have hcUV_ne : ∀ s : Fin (t + M + 1), cU s ≠ cV s := by
    intro s; dsimp only [cU, cV]; split_ifs with h0 hlt hlt'
    · exact (hstart_av _).1.symm
    · exfalso; omega
    · exact (hlrv_ne _ _).symm
    · exact fun hEq ↦ hv_end_not (hEq ▸ mem_insert_of_mem
        (mem_union_left _ (mem_union_right _ (mem_image_of_mem rightV (mem_univ _)))))
  have hsum_cLen_r : ∑ s : Fin (t + M + 1), (cLen s : ℝ) ≤ (L_I : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast sum_connLen_le_L_I hLayout
  have hF_nu : (#Reserved : ℝ) + ∑ s : Fin (t + M + 1), (cLen s : ℝ) ≤
      (ν ^ 2 / 8) * (Fintype.card V : ℝ) := by
    have hν3_le : ν ^ 3 ≤ (1 / 4) * ν ^ 2 := by
      calc ν ^ 3 = ν * ν ^ 2 := by ring
        _ ≤ (1 / 4) * ν ^ 2 := mul_le_mul_of_nonneg_right hν4 (sq_nonneg ν)
    have := mul_le_mul_of_nonneg_right hν3_le (Nat.cast_nonneg (Fintype.card V))
    have := (div_le_iff₀ (by positivity : 0 < ν ^ 2)).mp hn_nu; linarith
  obtain ⟨P, hP_ok, hP_disj⟩ := exists_connector_family hD hdeg hν0 hν4 hντ hτη hντη h4τ
    (t + M + 1) cLen cDirs cU cV Reserved hcUV_ne
    (fun s ↦ by have := connStart_add_K_le_connEnd hLayout s; dsimp [cLen]; omega)
    (fun s ↦ by
      have : (cLen s : ℝ) ≤ (L_I : ℝ) :=
        Nat.cast_le.mpr ((Nat.sub_le _ _).trans (connEnd_le_L_I hLayout s))
      have : 0 ≤ ν ^ 3 * (Fintype.card V : ℝ) := by positivity
      linarith)
    hF_nu (by linarith)
  let ConnInt : Finset V := univ.biUnion fun s : Fin (t + M + 1) ↦ slotInteriorFinset (P s)
  let FrameSet : Finset V := ({v_start, v_end} ∪ univ.image leftV ∪ univ.image rightV) ∪ ConnInt
  let S_abs : Finset V := FrameSet ∪ BaseInt
  have hS_abs_card : #S_abs = L_I + 1 - t := by
    have hd1 : Disjoint ({v_start, v_end} : Finset V) (univ.image leftV) := by
      rw [disjoint_left]; intro v hv hl; obtain ⟨m, _, rfl⟩ := mem_image.mp hl
      rcases mem_insert.mp hv with h | h
      · exact (hstart_av m).1 h
      · exact hv_end_not ((mem_singleton.mp h) ▸ mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_image_of_mem leftV (mem_univ m)))))
    have hd2 : Disjoint ({v_start, v_end} ∪ univ.image leftV) (univ.image rightV) := by
      rw [disjoint_left]; intro v hv hr; obtain ⟨m₂, _, rfl⟩ := mem_image.mp hr
      rcases mem_union.mp hv with hv0 | hl
      · rcases mem_insert.mp hv0 with h | h
        · exact (hstart_av m₂).2 h
        · exact hv_end_not ((mem_singleton.mp h) ▸ mem_insert_of_mem
            (mem_union_left _ (mem_union_right _ (mem_image_of_mem rightV (mem_univ m₂)))))
      · obtain ⟨m₁, _, h⟩ := mem_image.mp hl; exact hlrv_ne m₁ m₂ h
    have hd3 : Disjoint ({v_start, v_end} ∪ univ.image leftV ∪ univ.image rightV) ConnInt := by
      rw [disjoint_left]; intro v hv hc; obtain ⟨s, _, hvs⟩ := mem_biUnion.mp hc
      apply (hP_ok s).2.2.2.2 v hvs
      rcases mem_union.mp hv with hv0l | hr
      · rcases mem_union.mp hv0l with hv0 | hl
        · rcases mem_insert.mp hv0 with rfl | h
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact (mem_singleton.mp h) ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hl)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hr)))
    have hd4 : Disjoint FrameSet BaseInt := by
      rw [disjoint_left]; intro v hvF hvB; obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hvB
      obtain ⟨hne_st, hne_lr⟩ := hbase_av i v hvi
      rcases mem_union.mp hvF with hvE | hvC
      · rcases mem_union.mp hvE with hv0l | hr
        · rcases mem_union.mp hv0l with hv0 | hl
          · rcases mem_insert.mp hv0 with rfl | h
            · exact hne_st rfl
            · exact hv_end_not ((mem_singleton.mp h) ▸ mem_insert_of_mem (mem_union_right _ hvB))
          · obtain ⟨m, _, rfl⟩ := mem_image.mp hl; exact (hne_lr m).1 rfl
        · obtain ⟨m, _, rfl⟩ := mem_image.mp hr; exact (hne_lr m).2 rfl
      · obtain ⟨s, _, hvs⟩ := mem_biUnion.mp hvC
        exact (hP_ok s).2.2.2.2 v hvs
          (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hvB)))
    have hConn_card : #ConnInt = ∑ s : Fin (t + M + 1), (cLen s - 1) := by
      rw [card_biUnion (fun s₁ _ s₂ _ hne ↦ hP_disj s₁ s₂ hne)]
      exact sum_congr rfl fun s _ ↦ card_slotInteriorFinset_of_injective
        (by have := connStart_add_K_le_connEnd hLayout s; have := hLayout.one_le_K
            dsimp [cLen]; omega) (hP_ok s).1
    rw [card_union_of_disjoint hd4, card_union_of_disjoint hd3, card_union_of_disjoint hd2,
      card_union_of_disjoint hd1, card_pair hv_end_ne_start.symm,
      card_image_of_injective _ hlv_inj, card_image_of_injective _ hrv_inj,
      card_univ, Fintype.card_fin, hConn_card, hBaseInt_card]
    dsimp [cLen]; omega
  have hRes₀_sub : Reserved₀ ⊆ S_abs := fun v hv ↦ by
    rcases mem_insert.mp hv with rfl | hv'
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp))))
    · rcases mem_union.mp hv' with hlr | hb
      · rcases mem_union.mp hlr with hl | hr
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hl)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hr))
      · exact mem_union_right _ hb
  refine ⟨S_abs, v_end, hS_abs_card,
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp)))),
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp)))),
    hv_end_ne_start, fun U hU_disj hU_card ↦ ?_⟩
  obtain ⟨gapMid, absSlot, hgap_adj, habs_ok, hconserve⟩ :=
    hreconf U (hU_disj.mono_right hRes₀_sub) hU_card
  let S : ∀ m : Fin (t + M), Fin (b m - a m + 1) → V := fun m r ↦
    if hm : m.val < t then
      if r.val = 0 then leftV m else if r.val = 1 then gapMid ⟨m.val, hm⟩ else rightV m
    else
      absSlot ⟨m.val - t, by omega⟩ ⟨r.val, by
        rw [show (⟨t + (m.val - t), by omega⟩ : Fin (t + M)) = m from Fin.ext (by dsimp; omega)]
        exact r.isLt⟩
  have hS_ends : ∀ m : Fin (t + M), S m 0 = leftV m ∧ S m (Fin.last (b m - a m)) = rightV m := by
    intro m; by_cases hm : m.val < t
    · have hlen2 : b m - a m = 2 := by
        have := hgap_two ⟨m.val, hm⟩
        rw [show (⟨m.val, by omega⟩ : Fin (t + M)) = m from Fin.ext rfl] at this; omega
      simp [S, hm, hlen2]
    · simp only [S, hm, ↓reduceDIte]
      have hm_eq : (⟨t + (m.val - t), by omega⟩ : Fin (t + M)) = m := Fin.ext (by dsimp; omega)
      obtain ⟨h0, hlast, _⟩ := habs_ok ⟨m.val - t, by omega⟩
      refine ⟨h0.trans (congrArg leftV hm_eq), ?_⟩
      rw [← congrArg rightV hm_eq, ← hlast]; congr 1; exact Fin.ext (by simp [hm_eq])
  have hP0_eq : P 0 0 = v_start := (hP_ok 0).2.1.trans (by simp [cU])
  have hPL_eq : P (Fin.last (t + M)) (Fin.last _) = v_end :=
    (hP_ok (Fin.last (t + M))).2.2.1.trans (by simp [cV])
  obtain ⟨f, hf0, hfL, hf_img, hf_adj⟩ := exists_spliced_orientedPath hLayout dirs P S
    (fun m ↦ ((hP_ok ⟨m.val, _⟩).2.2.1.trans (by simp [cV, m.isLt])).trans (hS_ends m).1.symm)
    (fun m ↦ (hS_ends m).2.trans (((hP_ok ⟨m.val + 1, _⟩).2.1.trans (by simp [cU])).symm))
    (fun s r ↦ (hP_ok s).2.2.2.1 r)
    (fun ⟨mv, hmv⟩ r ↦ by
      by_cases hm : mv < t
      · have hlen2 : b ⟨mv, hmv⟩ - a ⟨mv, hmv⟩ = 2 := by
          have hgt := hgap_two ⟨mv, hm⟩; dsimp only at hgt; omega
        have hr_cases : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
          rcases (show r.val = 0 ∨ r.val = 1 by have := r.isLt; omega) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases hgap_adj ⟨mv, hm⟩ with ⟨hadj0, hadj1⟩
        rcases hr_cases with rfl | rfl
        · simp only [S, hm, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, zero_add,
            one_ne_zero, ↓reduceIte]
          convert hadj0 using 3
        · simpa only [S, hm, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, one_ne_zero,
            ↓reduceIte, show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega] using hadj1
      · simp only [S, hm, ↓reduceDIte]
        let i : Fin M := ⟨mv - t, by omega⟩
        have hm_eq : (⟨t + i.val, by omega⟩ : Fin (t + M)) = ⟨mv, hmv⟩ :=
          Fin.ext (by dsimp [i]; omega)
        let r' : Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩) :=
          ⟨r.val, by rw [hm_eq]; exact r.isLt⟩
        have hadj := (habs_ok i).2.2 r'
        convert hadj using 3; all_goals exact Fin.ext (by simp [hm_eq, r']))
  have hS_int_eq : (univ.biUnion fun m : Fin (t + M) ↦ slotInteriorFinset (S m)) =
      univ.image gapMid ∪ (univ.biUnion fun i : Fin M ↦ slotInteriorFinset (absSlot i)) := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_image,
      mem_slotInteriorFinset_iff]
    constructor
    · rintro ⟨m, r, ⟨hr0, hrlen⟩, rfl⟩
      by_cases hm : m.val < t
      · have hlen2 : b m - a m = 2 := by
          have := hgap_two ⟨m.val, hm⟩
          rw [show (⟨m.val, by omega⟩ : Fin (t + M)) = m from Fin.ext rfl] at this; omega
        simp only [S, hm, ↓reduceDIte, show r.val = 1 by omega, one_ne_zero, ↓reduceIte]
        exact Or.inl ⟨⟨m.val, hm⟩, rfl⟩
      · simp only [S, hm, ↓reduceDIte]
        let i : Fin M := ⟨m.val - t, by omega⟩
        have hm_eq : (⟨t + i.val, by omega⟩ : Fin (t + M)) = m := Fin.ext (by dsimp [i]; omega)
        exact Or.inr ⟨i, ⟨r.val, by rw [hm_eq]; exact r.isLt⟩,
          ⟨hr0, by dsimp; rw [hm_eq]; exact hrlen⟩, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨i, r, ⟨hr0, hrlen⟩, rfl⟩)
      · let m : Fin (t + M) := ⟨j.val, by omega⟩
        have hlen2 : b m - a m = 2 := by have := hgap_two j; dsimp [m]; omega
        exact ⟨m, ⟨1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by simp [S, m, j.isLt]⟩
      · let m : Fin (t + M) := ⟨t + i.val, by omega⟩
        have hm : ¬ m.val < t := by dsimp [m]; omega
        refine ⟨m, ⟨r.val, r.isLt⟩, ⟨hr0, hrlen⟩, ?_⟩
        simp only [S, hm, ↓reduceDIte]
        have hcast : ∀ (i' : Fin M) (hEq : i' = i)
            (hlt : r.val < b ⟨t + i'.val, by omega⟩ - a ⟨t + i'.val, by omega⟩ + 1),
            absSlot i' ⟨r.val, hlt⟩ = absSlot i r := by rintro _ rfl _; rfl
        exact hcast _ (Fin.ext (by dsimp [m]; omega)) _
  have hf_img_eq : univ.image f = S_abs ∪ U := by
    rw [hf_img, hP0_eq, hPL_eq,
      show (univ.image fun m ↦ S m 0) = univ.image leftV by congr 1; funext m; exact (hS_ends m).1,
      show (univ.image fun m ↦ S m (Fin.last _)) = univ.image rightV by
        congr 1; funext m; exact (hS_ends m).2,
      hS_int_eq, hconserve, ← union_assoc]
  have hf_inj : Function.Injective f := by
    have hcard_img : #(univ.image f) = #(univ : Finset (Fin (L_I + 1))) := by
      rw [hf_img_eq, card_union_of_disjoint hU_disj.symm, hS_abs_card, hU_card,
        Nat.sub_add_cancel (by omega), card_univ, Fintype.card_fin]
    have hinjOn := Finset.injOn_of_card_image_eq hcard_img
    exact fun x y hxy ↦ hinjOn (mem_univ x) (mem_univ y) hxy
  exact ⟨f, hf_inj, hf0.trans hP0_eq, hfL.trans hPL_eq, hf_img_eq, hf_adj⟩

/-- Glue two vertex-disjoint directed paths `P₁` and `P₂` via a fixed-length connector
`P_mid : Fin (K_conn + 1) → V` from `P₁.getLast` to `P₂.head`, producing an injective
`Fin (L + 1) → V` path of exact length `P₁.length + K_conn + P₂.length - 2`. -/
theorem glue_fixedLen_dirPaths {V : Type*} [DecidableEq V] {D : Digraph V}
    {K_conn L : ℕ} (hK : 1 ≤ K_conn)
    {P₁ P₂ : List V} {u₁ v₁ u₂ v₂ : V}
    (h1_nod : P₁.Nodup) (h1_ch : P₁.IsChain D.Adj)
    (h1_hd : P₁.head? = some u₁) (h1_lt : P₁.getLast? = some v₁)
    (h2_nod : P₂.Nodup) (h2_ch : P₂.IsChain D.Adj)
    (h2_hd : P₂.head? = some u₂) (h2_lt : P₂.getLast? = some v₂)
    (h12_disj : Disjoint P₁.toFinset P₂.toFinset)
    (P_mid : Fin (K_conn + 1) → V) (hM_inj : Function.Injective P_mid)
    (hM_0 : P_mid 0 = v₁) (hM_last : P_mid (Fin.last K_conn) = u₂)
    (hM_adj : ∀ r : Fin K_conn, D.Adj (P_mid r.castSucc) (P_mid r.succ))
    (hM_av1 : Disjoint (slotInteriorFinset P_mid) P₁.toFinset)
    (hM_av2 : Disjoint (slotInteriorFinset P_mid) P₂.toFinset)
    (hlen : P₁.length + (K_conn - 1) + P₂.length = L + 1) :
    ∃ f : Fin (L + 1) → V,
      Function.Injective f ∧ f 0 = u₁ ∧ f (Fin.last L) = v₂ ∧
      (∀ r : Fin L, D.Adj (f r.castSucc) (f r.succ)) ∧
      slotInteriorFinset f =
        ((P₁.toFinset ∪ slotInteriorFinset P_mid ∪ P₂.toFinset).erase u₁).erase v₂ := by
  let M : List V := List.ofFn fun r : Fin (K_conn - 1) ↦ P_mid ⟨r.val + 1, by omega⟩
  have hM_len : M.length = K_conn - 1 := by simp [M]
  have hM_nod : M.Nodup :=
    nodup_ofFn_of_inj fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (hM_inj h); dsimp at this; omega)
  have hM_ch : M.IsChain D.Adj := isChain_ofFn _ fun i hi ↦ by
    convert hM_adj ⟨i + 1, by omega⟩ <;> simp
  have hM_set : M.toFinset = slotInteriorFinset P_mid := by
    ext v; simp only [List.mem_toFinset, M, List.mem_ofFn, mem_slotInteriorFinset_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.val + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hr⟩,
      fun ⟨r, ⟨hr0, hrK⟩, hr⟩ ↦ ⟨⟨r.val - 1, by omega⟩, by
        simpa [show r.val - 1 + 1 = r.val by omega] using hr⟩⟩
  have hP1_ne : P₁ ≠ [] := fun h ↦ by simp [h] at h1_hd
  have hP2_ne : P₂ ≠ [] := fun h ↦ by simp [h] at h2_hd
  let G : List V := P₁ ++ M ++ P₂
  have hG_len : G.length = L + 1 := by simp only [G, List.length_append, hM_len]; omega
  have hG_nod : G.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1_nod, hM_nod, fun a ha b hb hab ↦ ?_⟩, h2_nod, fun a ha b hb hab ↦ ?_⟩
    · exact disjoint_left.mp hM_av1 (hM_set ▸ List.mem_toFinset.mpr (hab ▸ hb))
        (List.mem_toFinset.mpr ha)
    · rcases List.mem_append.mp ha with ha1 | haM
      · exact disjoint_left.mp h12_disj (List.mem_toFinset.mpr ha1)
          (List.mem_toFinset.mpr (hab ▸ hb))
      · exact disjoint_left.mp hM_av2 (hM_set ▸ List.mem_toFinset.mpr haM)
          (List.mem_toFinset.mpr (hab ▸ hb))
  have hG_ch : G.IsChain D.Adj := by
    by_cases hK1 : K_conn = 1
    · have hM_nil : M = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [G, hM_nil, List.append_nil, List.isChain_append]
      refine ⟨h1_ch, h2_ch, fun a ha b hb ↦ ?_⟩
      rw [h1_lt, Option.mem_some_iff] at ha; rw [h2_hd, Option.mem_some_iff] at hb
      subst ha; subst hb
      have h0 : P_mid (⟨0, by omega⟩ : Fin K_conn).castSucc = v₁ := hM_0
      have h1 : P_mid (⟨0, by omega⟩ : Fin K_conn).succ = u₂ := by
        convert hM_last using 2; exact Fin.ext (by dsimp; omega)
      rw [← h0, ← h1]; exact hM_adj ⟨0, by omega⟩
    · have hM_pos : 0 < K_conn - 1 := by omega
      have hM_ne : M ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [hM_len] at this; omega
      have hM_hd : M.head? = some (P_mid ⟨1, by omega⟩) := by
        simpa [M] using
          head?_ofFn_eq hM_pos (fun r : Fin (K_conn - 1) ↦ P_mid ⟨r.val + 1, by omega⟩)
      have hM_lt : M.getLast? = some (P_mid ⟨K_conn - 1, by omega⟩) := by
        have h :=
          getLast?_ofFn_eq hM_pos (fun r : Fin (K_conn - 1) ↦ P_mid ⟨r.val + 1, by omega⟩)
        simpa [M, show K_conn - 1 - 1 + 1 = K_conn - 1 by omega] using h
      rw [List.isChain_append, List.isChain_append]
      refine ⟨⟨h1_ch, hM_ch, fun a ha b hb ↦ ?_⟩, h2_ch, fun a ha b hb ↦ ?_⟩
      · rw [h1_lt, Option.mem_some_iff] at ha; rw [hM_hd, Option.mem_some_iff] at hb
        subst ha; subst hb
        have h0 : P_mid (⟨0, by omega⟩ : Fin K_conn).castSucc = v₁ := hM_0
        rw [← h0]; exact hM_adj ⟨0, by omega⟩
      · rw [List.getLast?_append_of_ne_nil _ hM_ne, hM_lt, Option.mem_some_iff] at ha
        rw [h2_hd, Option.mem_some_iff] at hb
        subst ha; subst hb
        have h1 : P_mid (⟨K_conn - 1, by omega⟩ : Fin K_conn).succ = u₂ := by
          convert hM_last using 2; exact Fin.ext (by dsimp; omega)
        rw [← h1]; exact hM_adj ⟨K_conn - 1, by omega⟩
  have hG_hd : G.head? = some u₁ := by
    rw [show G = P₁ ++ (M ++ P₂) by simp [G, List.append_assoc],
      List.head?_append_of_ne_nil _ hP1_ne, h1_hd]
  have hG_lt : G.getLast? = some v₂ := by
    rw [show G = (P₁ ++ M) ++ P₂ by rfl, List.getLast?_append_of_ne_nil _ hP2_ne, h2_lt]
  let f : Fin (L + 1) → V := fun r ↦ G[r.val]'(by omega)
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hG_nod).mp hEq)
  have hf0 : f 0 = u₁ := by
    have hG_ne : G ≠ [] := fun h ↦ by simp [h] at hG_hd
    have h1 := List.head?_eq_some_head hG_ne
    rw [hG_hd, Option.some.injEq] at h1
    simpa [f, List.head_eq_getElem_zero] using h1.symm
  have hfL : f (Fin.last L) = v₂ := by
    have hG_ne : G ≠ [] := fun h ↦ by simp [h] at hG_hd
    have h1 := List.getLast?_eq_some_getLast hG_ne
    rw [hG_lt, Option.some.injEq, List.getLast_eq_getElem] at h1
    simpa [f, hG_len] using h1.symm
  have hf_adj : ∀ r : Fin L, D.Adj (f r.castSucc) (f r.succ) := fun r ↦
    List.isChain_iff_getElem.mp hG_ch r.val (by omega)
  have hf_int : slotInteriorFinset f =
      ((P₁.toFinset ∪ slotInteriorFinset P_mid ∪ P₂.toFinset).erase u₁).erase v₂ := by
    have hG_set : G.toFinset = P₁.toFinset ∪ slotInteriorFinset P_mid ∪ P₂.toFinset := by
      simp [G, List.toFinset_append, hM_set]
    ext v
    simp only [mem_slotInteriorFinset_iff, mem_erase, ← hG_set, List.mem_toFinset]
    constructor
    · rintro ⟨r, ⟨hr0, hrL⟩, rfl⟩
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, List.getElem_mem _⟩
      · have := congrArg Fin.val (hf_inj (h.trans hfL.symm))
        simp only [Fin.val_last] at this; omega
      · have := congrArg Fin.val (hf_inj (h.trans hf0.symm))
        simp only [Fin.val_zero] at this; omega
    · rintro ⟨hv2, hv1, hvG⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hvG
      refine ⟨⟨idx, by omega⟩, ⟨?_, ?_⟩, rfl⟩
      · by_contra h0; dsimp at h0
        have hidx0 : idx = 0 := by omega
        subst hidx0; exact hv1 hf0
      · by_contra hL; dsimp at hL
        have hidxL : idx = L := by omega
        subst hidxL; exact hv2 hfL
  exact ⟨f, hf_inj, hf0, hfL, hf_adj, hf_int⟩

end SlottedAbsorber

/-! ### Section 3: Non-Vacuity and Non-Tautology Witnesses -/

section SlotWitnesses

/-- Positive witness: the alternating orientation `0 → 1 ← 2 → 3` on `Fin 3 → Bool` has a sink at
index `0`. -/
theorem mem_sinkPositions_alt_fin3 :
    (0 : Fin 2) ∈ sinkPositions 3 (fun i : Fin 3 ↦ decide (i.val % 2 = 0)) := by
  decide

/-- Negative witness: a purely directed orientation `fun _ ↦ true` has zero sinks. -/
theorem sinkPositions_const_true_eq_empty (k : ℕ) :
    sinkPositions k (fun _ : Fin k ↦ true) = ∅ := by
  ext p; simp [mem_sinkPositions_iff]

end SlotWitnesses

end Digraph
