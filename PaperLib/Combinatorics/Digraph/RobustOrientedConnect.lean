module

public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short Oriented-Path Connection in Robust Out-Expanders

This module proves Taylor's short oriented-path connector lemma under standard Lean axioms without
the regularity
lemma, using DeBiasio's out-to-in robust expansion transfer
(`Digraph.IsRobustOutExpander.isRobustExpander_of_minSemidegree`):

1. **Directed robust neighborhood steps** (`Digraph.robustDirStep`):
   unified forward/backward robust neighborhood operator routing `true` to
   `Digraph.robustOutNeighborhood` and `false` to `Digraph.robustInNeighborhood`, with full
   membership, reversal, monotonicity, and two-sided expansion APIs.
2. **Regularity-free short oriented-path connector**
   (`Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander`,
   `Digraph.exists_orientedPath_between_of_isRobustOutExpander`,
   `Digraph.exists_shortConnect_hierarchy`):
   given a robust `(ν, τ)`-out-expander `D` on `V` with linear minimum semidegree
   `δ^0(D) ≥ η * |V|`, any prescribed orientation pattern `dirs : Fin k → Bool` of length
   `⌈2 / ν ^ 3⌉₊ ≤ k ≤ ν ^ 3 * |V| / 4`, any forbidden set `F` of size at most
   `(ν ^ 2 / 8) * |V|`, and any distinct `x, y ∉ F`, there exists an injective oriented path
   avoiding `F` from `x` to `y` matching `dirs`.
3. **Non-vacuity and non-tautology witnesses**:
   concrete `Fin 4` evaluation and non-tautology witnesses for `Digraph.robustDirStep` on
   `(⊤ : Digraph (Fin 4)).loopless` and `⊥`, plus an active witness satisfying all hypotheses of
   `Digraph.exists_orientedPath_between_of_isRobustOutExpander` on
   `(⊤ : Digraph (Fin (2 ^ 21))).loopless`.

## Main declarations

- `Digraph.robustDirStep`, `Digraph.robustDirStep_true`, `Digraph.robustDirStep_false`,
  `Digraph.robustDirStep_reverse`, `Digraph.mem_robustDirStep_iff`, `Digraph.robustDirStep_mono`
- `Digraph.IsRobustExpander.le_card_robustDirStep`,
  `Digraph.IsRobustExpander.le_card_robustDirStep_of_large`
- `Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander`,
  `Digraph.exists_orientedPath_between_of_isRobustOutExpander`,
  `Digraph.exists_shortConnect_hierarchy`
- `Digraph.robustDirStep_top_loopless_fin4_true`, `Digraph.robustDirStep_top_loopless_fin4_false`,
  `Digraph.robustDirStep_bot_fin4_true`, `Digraph.robustDirStep_bot_fin4_false`,
  `Digraph.exists_orientedPath_between_top_loopless_witness`
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### Section 1: Directed Robust Neighborhood Steps -/

section RobustDirStep

variable {V : Type*} [Fintype V]

/-- Directed robust `ν`-neighborhood step of a vertex subset `S`: for `b = true`, the robust
out-neighborhood `D.robustOutNeighborhood ν S`, and for `b = false`, the robust in-neighborhood
`D.robustInNeighborhood ν S`. -/
noncomputable def robustDirStep (D : Digraph V) (ν : ℝ) (b : Bool) (S : Finset V) : Finset V :=
  if b then D.robustOutNeighborhood ν S else D.robustInNeighborhood ν S

/-- Definitional unfolding of `Digraph.robustDirStep`. -/
lemma robustDirStep_def (D : Digraph V) (ν : ℝ) (b : Bool) (S : Finset V) :
    D.robustDirStep ν b S =
      if b then D.robustOutNeighborhood ν S else D.robustInNeighborhood ν S := rfl

@[simp, grind =] theorem robustDirStep_true (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.robustDirStep ν true S = D.robustOutNeighborhood ν S := rfl

@[simp, grind =] theorem robustDirStep_false (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.robustDirStep ν false S = D.robustInNeighborhood ν S := rfl

@[simp] theorem robustDirStep_reverse (D : Digraph V) (ν : ℝ) (b : Bool) (S : Finset V) :
    D.reverse.robustDirStep ν b S = D.robustDirStep ν (!b) S := by
  cases b <;> simp [robustDirStep_def]

/-- Membership characterization for `Digraph.robustDirStep`. -/
theorem mem_robustDirStep_iff {D : Digraph V} {ν : ℝ} {b : Bool} {S : Finset V} {v : V} :
    v ∈ D.robustDirStep ν b S ↔
      ν * (Fintype.card V : ℝ) ≤
        (((if b then D.inNeighborSet v else D.outNeighborSet v) ∩ (S : Set V)).ncard : ℝ) := by
  cases b <;> simp [mem_robustOutNeighborhood_iff, mem_robustInNeighborhood_iff]

/-- `Digraph.robustDirStep` is monotone in `D` and `S`, and antitone in `ν`. -/
theorem robustDirStep_mono {D₁ D₂ : Digraph V} {ν₁ ν₂ : ℝ} {b : Bool} {S₁ S₂ : Finset V}
    (hD : D₁ ≤ D₂) (hν : ν₂ ≤ ν₁) (hS : S₁ ⊆ S₂) :
    D₁.robustDirStep ν₁ b S₁ ⊆ D₂.robustDirStep ν₂ b S₂ := by
  cases b
  · exact robustInNeighborhood_mono hD hν hS
  · exact robustOutNeighborhood_mono hD hν hS

/-- Expansion of `Digraph.robustDirStep` in a two-sided robust `(μ, ν, τ)`-expander on sets of
size between `τ * |V|` and `(1 - τ) * |V|`. -/
theorem IsRobustExpander.le_card_robustDirStep {D : Digraph V} {μ ν τ : ℝ}
    (hD : D.IsRobustExpander μ ν τ) {S : Finset V}
    (hlow : τ * (Fintype.card V : ℝ) ≤ (#S : ℝ))
    (hhigh : (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)) (b : Bool) :
    (#S : ℝ) + μ * (Fintype.card V : ℝ) ≤ (#(D.robustDirStep ν b S) : ℝ) := by
  cases b
  · exact isRobustParamInExpander_iff.mp (isRobustExpander_iff.mp hD).2 S hlow hhigh
  · exact isRobustParamOutExpander_iff.mp (isRobustExpander_iff.mp hD).1 S hlow hhigh

/-- Large-set lower bound for `Digraph.robustDirStep` in a two-sided robust `(μ, ν, τ)`-expander.
-/
theorem IsRobustExpander.le_card_robustDirStep_of_large {D : Digraph V} {μ ν τ : ℝ}
    (hD : D.IsRobustExpander μ ν τ) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hn : 2 * τ * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ))
    {S : Finset V} (hS : (1 - τ) * (Fintype.card V : ℝ) ≤ (#S : ℝ)) (b : Bool) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (#(D.robustDirStep ν b S) : ℝ) := by
  cases b
  · exact (isRobustExpander_iff.mp hD).2.le_card_robustInNeighborhood_of_large hμ hτ hn hS
  · exact (isRobustExpander_iff.mp hD).1.le_card_robustOutNeighborhood_of_large hμ hτ hn hS

end RobustDirStep

/-! ### Section 2: Reachability Sets and Greedy Path Extraction -/

section Reachability

private def dirAdj {V : Type*} (D : Digraph V) (b : Bool) (u v : V) : Prop :=
  if b then D.Adj u v else D.Adj v u

private lemma dirAdj_not {V : Type*} (D : Digraph V) (b : Bool) (u v : V) :
    dirAdj D (!b) u v ↔ dirAdj D b v u := by
  cases b <;> rfl

private noncomputable def reachSet {V : Type*} [Fintype V] (D : Digraph V) (ν : ℝ)
    (d : ℕ → Bool) (S₀ : Finset V) : ℕ → Finset V
  | 0 => S₀
  | t + 1 => D.robustDirStep ν (d t) (reachSet D ν d S₀ t)

private lemma reachSet_card_ge_or {V : Type*} [Fintype V] {D : Digraph V} {μ ν τ : ℝ}
    (hD : D.IsRobustExpander μ ν τ) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hn : 2 * τ * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ))
    {d : ℕ → Bool} {S₀ : Finset V} (hS₀ : τ * (Fintype.card V : ℝ) ≤ (#S₀ : ℝ)) :
    ∀ t : ℕ, (1 - τ) * (Fintype.card V : ℝ) ≤ (#(reachSet D ν d S₀ t) : ℝ) ∨
      ((#(reachSet D ν d S₀ t) : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) ∧
        (#S₀ : ℝ) + (t : ℝ) * μ * (Fintype.card V : ℝ) ≤ (#(reachSet D ν d S₀ t) : ℝ))
  | 0 => by
    rcases le_or_gt ((1 - τ) * (Fintype.card V : ℝ)) (#S₀ : ℝ) with hge | hlt
    · exact Or.inl hge
    · exact Or.inr ⟨hlt.le, by simp [reachSet]⟩
  | t + 1 => by
    rcases reachSet_card_ge_or hD hμ hτ hn hS₀ t with hge | ⟨hle, hadd⟩
    · exact Or.inl (hD.le_card_robustDirStep_of_large hμ hτ hn hge (d t))
    · have hnn : 0 ≤ (t : ℝ) * μ * (Fintype.card V : ℝ) := by positivity
      have hlow : τ * (Fintype.card V : ℝ) ≤ (#(reachSet D ν d S₀ t) : ℝ) := by linarith
      have hstep := hD.le_card_robustDirStep hlow hle (d t)
      change (#(reachSet D ν d S₀ t) : ℝ) + μ * (Fintype.card V : ℝ) ≤
        (#(reachSet D ν d S₀ (t + 1)) : ℝ) at hstep
      rcases le_or_gt ((1 - τ) * (Fintype.card V : ℝ)) (#(reachSet D ν d S₀ (t + 1)) : ℝ) with
        hge' | hlt'
      · exact Or.inl hge'
      · refine Or.inr ⟨hlt'.le, ?_⟩
        push_cast
        linarith

private lemma reachSet_large_of_ceil_le {V : Type*} [Fintype V] {D : Digraph V} {μ ν τ : ℝ}
    (hD : D.IsRobustExpander μ ν τ) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hn : 2 * τ * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ))
    (hn_pos : 0 < (Fintype.card V : ℝ)) {d : ℕ → Bool} {S₀ : Finset V}
    (hS₀ : τ * (Fintype.card V : ℝ) < (#S₀ : ℝ)) {t : ℕ} (ht : Nat.ceil (1 / μ) ≤ t) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (#(reachSet D ν d S₀ t) : ℝ) := by
  have hS₀_le : τ * (Fintype.card V : ℝ) ≤ (#S₀ : ℝ) := hS₀.le
  rcases reachSet_card_ge_or hD hμ hτ hn hS₀_le t with hge | ⟨hle, hadd⟩
  · exact hge
  · exfalso
    have h1μ : 1 / μ ≤ (t : ℝ) := (Nat.le_ceil (1 / μ)).trans (Nat.cast_le.mpr ht)
    have htμ : 1 ≤ (t : ℝ) * μ := by
      have := mul_le_mul_of_nonneg_right h1μ hμ.le
      rwa [one_div_mul_cancel hμ.ne'] at this
    have hn_le : (Fintype.card V : ℝ) ≤ (t : ℝ) * μ * (Fintype.card V : ℝ) := by
      have := mul_le_mul_of_nonneg_right htμ hn_pos.le
      linarith
    have hτn : 0 ≤ τ * (Fintype.card V : ℝ) := mul_nonneg hτ hn_pos.le
    linarith

private lemma exists_path_in_reachSet {V : Type*} [Fintype V] {D : Digraph V} {ν : ℝ}
    {d : ℕ → Bool} {S₀ : Finset V} :
    ∀ (t : ℕ) (z : V) (W : Finset V),
      z ∈ reachSet D ν d S₀ t → z ∉ W →
      (#W : ℝ) + (t : ℝ) < ν * (Fintype.card V : ℝ) →
      ∃ g : Fin (t + 1) → V,
        g (Fin.last t) = z ∧
        g 0 ∈ S₀ ∧
        (∀ j : Fin (t + 1), g j ∉ W) ∧
        Function.Injective g ∧
        ∀ j : Fin t, dirAdj D (d j.val) (g j.castSucc) (g j.succ)
  | 0, z, W, hz, hzW, _ =>
    ⟨fun _ ↦ z, rfl, hz, fun _ ↦ hzW,
      fun a b _ ↦ (Fin.eq_zero a).trans (Fin.eq_zero b).symm, fun j ↦ Fin.elim0 j⟩
  | t + 1, z, W, hz, hzW, hWt => by
    classical
    have hz_mem : z ∈ D.robustDirStep ν (d t) (reachSet D ν d S₀ t) := hz
    let C : Finset V := (reachSet D ν d S₀ t).filter fun u ↦ dirAdj D (d t) u z
    have hC_set : (C : Set V) =
        (if d t then D.inNeighborSet z else D.outNeighborSet z) ∩
          (reachSet D ν d S₀ t : Set V) := by
      ext u
      cases hdt : d t <;> simp [C, dirAdj, hdt, and_comm]
    have hC_card : ν * (Fintype.card V : ℝ) ≤ (#C : ℝ) := by
      have hnc := mem_robustDirStep_iff.mp hz_mem
      rwa [← hC_set, Set.ncard_coe_finset] at hnc
    let W' : Finset V := insert z W
    have hW'_card : (#W' : ℝ) ≤ (#W : ℝ) + 1 := by
      exact_mod_cast (card_insert_le z W).trans (Nat.add_le_add_right le_rfl 1)
    have hW'_lt : (#W' : ℝ) + (t : ℝ) < ν * (Fintype.card V : ℝ) := by
      have : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      linarith
    have hW'_lt_C : #W' < #C := by
      have : (#W' : ℝ) < (#C : ℝ) := by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        linarith
      exact Nat.cast_lt.mp this
    have hsdiff_pos : 0 < #(C \ W') := by
      have h1 := card_sdiff_add_card_inter C W'
      have h2 : #(C ∩ W') ≤ #W' := card_le_card inter_subset_right
      omega
    obtain ⟨z', hz'⟩ := card_pos.mp hsdiff_pos
    rcases mem_sdiff.mp hz' with ⟨hz'C, hz'W'⟩
    rcases mem_filter.mp hz'C with ⟨hz'_reach, hz'_adj⟩
    obtain ⟨g', hg'_last, hg'_0, hg'_avoid, hg'_inj, hg'_adj⟩ :=
      exists_path_in_reachSet t z' W' hz'_reach hz'W' hW'_lt
    refine ⟨Fin.snoc g' z, by simp, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hg'_0
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hzW
      · rw [Fin.snoc_castSucc]
        exact fun hiW ↦ hg'_avoid i (mem_insert_of_mem hiW)
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro hEq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact False.elim (hg'_avoid j' (hEq ▸ mem_insert_self z W))
      · intro hEq
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hEq
        exact False.elim (hg'_avoid i' (hEq.symm ▸ mem_insert_self z W))
      · intro hEq
        simp only [Fin.snoc_castSucc] at hEq
        exact congrArg Fin.castSucc (hg'_inj hEq)
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hcast : (Fin.last t : Fin (t + 1)).castSucc = (Fin.last t).castSucc := rfl
        have hsucc : (Fin.last t : Fin (t + 1)).succ = Fin.last (t + 1) := rfl
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last, hg'_last]
        exact hz'_adj
      · have hcast : i.castSucc.castSucc = i.castSucc.castSucc := rfl
        have hsucc : i.castSucc.succ = i.succ.castSucc := rfl
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg'_adj i

private lemma glue_orientedPath {V : Type*} {D : Digraph V} {m s k : ℕ}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (hms : m + s = k) {x y z : V} (hxy : x ≠ y)
    {dirs : Fin k → Bool} {F : Finset V} (hxF : x ∉ F) (hyF : y ∉ F)
    {g₁ : Fin m → V} (hg₁_last : g₁ ⟨m - 1, by omega⟩ = z)
    (hg₁_0 : dirAdj D (dirs ⟨0, by omega⟩) x (g₁ ⟨0, by omega⟩))
    (hg₁_avoid : ∀ j, g₁ j ∉ F ∧ g₁ j ≠ x ∧ g₁ j ≠ y)
    (hg₁_inj : Function.Injective g₁)
    (hg₁_adj : ∀ j : Fin (m - 1),
      dirAdj D (dirs ⟨j.val + 1, by omega⟩) (g₁ ⟨j.val, by omega⟩) (g₁ ⟨j.val + 1, by omega⟩))
    {g₂ : Fin s → V} (hg₂_last : g₂ ⟨s - 1, by omega⟩ = z)
    (hg₂_0 : dirAdj D (dirs ⟨k - 1, by omega⟩) (g₂ ⟨0, by omega⟩) y)
    (hg₂_avoid : ∀ j, g₂ j ∉ F ∧ g₂ j ≠ x ∧ g₂ j ≠ y ∧
      ∀ i : Fin m, i.val < m - 1 → g₂ j ≠ g₁ i)
    (hg₂_inj : Function.Injective g₂)
    (hg₂_adj : ∀ j : Fin (s - 1),
      dirAdj D (dirs ⟨k - 2 - j.val, by omega⟩) (g₂ ⟨j.val + 1, by omega⟩) (g₂ ⟨j.val, by omega⟩)) :
    ∃ f : Fin (k + 1) → V,
      Function.Injective f ∧ (∀ i : Fin (k + 1), f i ∉ F) ∧
        f 0 = x ∧ f (Fin.last k) = y ∧
        ∀ i : Fin k, if dirs i then D.Adj (f i.castSucc) (f i.succ)
          else D.Adj (f i.succ) (f i.castSucc) := by
  let f : Fin (k + 1) → V := fun p ↦
    if h0 : p.val = 0 then x
    else if hm_le : p.val ≤ m then g₁ ⟨p.val - 1, by omega⟩
    else if hk_lt : p.val < k then g₂ ⟨k - 1 - p.val, by omega⟩
    else y
  have hf_lt_ne : ∀ p q : Fin (k + 1), p.val < q.val → f p ≠ f q := by
    intro p q hpq
    dsimp only [f]
    split_ifs with hp0 hpm hpk hq0 hqm hqk hqm' hqk' hqm'' hqk''
    · omega
    · exact fun h ↦ (hg₁_avoid _).2.1 h.symm
    · exact fun h ↦ (hg₂_avoid _).2.1 h.symm
    · exact hxy
    · omega
    · intro h
      have hinj := congrArg Fin.val (hg₁_inj h)
      dsimp only at hinj
      omega
    · by_cases hpm1 : p.val < m
      · exact fun h ↦ (hg₂_avoid _).2.2.2 ⟨p.val - 1, by omega⟩ (by dsimp only; omega) h.symm
      · intro h
        have h1 : (⟨p.val - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, hg₁_last, ← hg₂_last] at h
        have hinj := congrArg Fin.val (hg₂_inj h.symm)
        dsimp only at hinj
        omega
    · exact fun h ↦ (hg₁_avoid _).2.2 h
    · omega
    · omega
    · intro h
      have hinj := congrArg Fin.val (hg₂_inj h)
      dsimp only at hinj
      omega
    · exact fun h ↦ (hg₂_avoid _).2.2.1 h
    · omega
    · omega
    · omega
    · omega
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    rcases lt_trichotomy p.val q.val with hlt | heq | hgt
    · exact False.elim (hf_lt_ne p q hlt hpq)
    · exact Fin.ext heq
    · exact False.elim (hf_lt_ne q p hgt hpq.symm)
  · intro p
    dsimp only [f]
    split_ifs
    · exact hxF
    · exact (hg₁_avoid _).1
    · exact (hg₂_avoid _).1
    · exact hyF
  · simp [f]
  · dsimp only [f]
    split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_last] at *; omega)
  · intro i
    change dirAdj D (dirs i) (f i.castSucc) (f i.succ)
    have hics : i.castSucc.val = i.val := Fin.val_castSucc i
    have hisc : i.succ.val = i.val + 1 := Fin.val_succ i
    have hi_lt : i.val < k := i.isLt
    by_cases hi0 : i.val = 0
    · have h0 : f i.castSucc = x := by
        dsimp only [f]; split_ifs <;> first | rfl | (exfalso; omega)
      have h1 : f i.succ = g₁ ⟨0, by omega⟩ := by
        dsimp only [f]; split_ifs <;>
          first | exact congrArg g₁ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
      have hdirs : dirs i = dirs ⟨0, by omega⟩ := congrArg dirs (Fin.ext hi0)
      rw [h0, h1, hdirs]
      exact hg₁_0
    · by_cases him : i.val < m
      · have h0 : f i.castSucc = g₁ ⟨i.val - 1, by omega⟩ := by
          dsimp only [f]; split_ifs <;>
            first | exact congrArg g₁ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
        have h1 : f i.succ = g₁ ⟨i.val, by omega⟩ := by
          dsimp only [f]; split_ifs <;>
            first | exact congrArg g₁ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
        let j : Fin (m - 1) := ⟨i.val - 1, by omega⟩
        have hadj := hg₁_adj j
        have hdirs : dirs ⟨j.val + 1, by omega⟩ = dirs i :=
          congrArg dirs (Fin.ext (by dsimp only [j]; omega))
        have hjc : g₁ ⟨j.val, by omega⟩ = f i.castSucc := by rw [h0]
        have hjs : g₁ ⟨j.val + 1, by omega⟩ = f i.succ := by
          rw [h1]; exact congrArg g₁ (Fin.ext (by dsimp only [j]; omega))
        rwa [hdirs, hjc, hjs] at hadj
      · by_cases him_eq : i.val = m
        · have h0 : f i.castSucc = g₂ ⟨s - 1, by omega⟩ := by
            dsimp only [f]; split_ifs <;>
              first |
                (rw [show (⟨i.castSucc.val - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from
                  Fin.ext (by dsimp only; omega), hg₁_last, hg₂_last]) |
                (exfalso; omega)
          have h1 : f i.succ = g₂ ⟨s - 2, by omega⟩ := by
            dsimp only [f]; split_ifs <;>
              first | exact congrArg g₂ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
          let j : Fin (s - 1) := ⟨s - 2, by omega⟩
          have hadj := hg₂_adj j
          have hdirs : dirs ⟨k - 2 - j.val, by omega⟩ = dirs i :=
            congrArg dirs (Fin.ext (by dsimp only [j]; omega))
          have hjs : g₂ ⟨j.val + 1, by omega⟩ = f i.castSucc := by
            rw [h0]; exact congrArg g₂ (Fin.ext (by dsimp only [j]; omega))
          have hjc : g₂ ⟨j.val, by omega⟩ = f i.succ := by rw [h1]
          rwa [hdirs, hjs, hjc] at hadj
        · by_cases hik : i.val + 1 < k
          · have h0 : f i.castSucc = g₂ ⟨k - 1 - i.val, by omega⟩ := by
              dsimp only [f]; split_ifs <;>
                first | exact congrArg g₂ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
            have h1 : f i.succ = g₂ ⟨k - 2 - i.val, by omega⟩ := by
              dsimp only [f]; split_ifs <;>
                first | exact congrArg g₂ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
            let j : Fin (s - 1) := ⟨k - 2 - i.val, by omega⟩
            have hadj := hg₂_adj j
            have hdirs : dirs ⟨k - 2 - j.val, by omega⟩ = dirs i :=
              congrArg dirs (Fin.ext (by dsimp only [j]; omega))
            have hjs : g₂ ⟨j.val + 1, by omega⟩ = f i.castSucc := by
              rw [h0]; exact congrArg g₂ (Fin.ext (by dsimp only [j]; omega))
            have hjc : g₂ ⟨j.val, by omega⟩ = f i.succ := by rw [h1]
            rwa [hdirs, hjs, hjc] at hadj
          · have h0 : f i.castSucc = g₂ ⟨0, by omega⟩ := by
              dsimp only [f]; split_ifs <;>
                first | exact congrArg g₂ (Fin.ext (by dsimp only; omega)) | (exfalso; omega)
            have h1 : f i.succ = y := by
              dsimp only [f]; split_ifs <;> first | rfl | (exfalso; omega)
            have hdirs : dirs i = dirs ⟨k - 1, by omega⟩ :=
              congrArg dirs (Fin.ext (by dsimp only; omega))
            rw [h0, h1, hdirs]
            exact hg₂_0

end Reachability

/-! ### Section 3: Taylor's Short Oriented-Path Connector Lemma -/

section ShortConnect

/-- **Taylor's short oriented-path connector lemma (quantitative avoiding form)**: in a robust
`(ν, τ)`-out-expander `D` on `V` with minimum semidegree at least `η * |V|` satisfying
`0 < ν ≤ 1 / 4`, `ν ≤ τ`, `2 * τ < η`, `ν ^ 2 / 2 < τ * η`, `4 * τ < 1`, and
`(#F : ℝ) + 3 ≤ (1 - 4 * τ) * |V|`, for any forbidden set `F` of size at most `(ν ^ 2 / 8) * |V|`,
distinct `x, y ∉ F`, length `⌈2 / ν ^ 3⌉₊ ≤ k ≤ ν ^ 3 * |V| / 4`, and orientation pattern
`dirs : Fin k → Bool`, there exists an injective oriented path in `D` avoiding `F` from `x` to `y`
matching `dirs`. -/
theorem exists_orientedPath_between_avoiding_of_isRobustOutExpander
    {V : Type*} [Fintype V] {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ)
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
  classical
  have hν_half : ν < 1 / 2 := hν4.trans_lt (by norm_num)
  have hExp : D.IsRobustExpander (ν ^ 2 / 2) (ν ^ 2 / 2) (2 * τ) :=
    hD.isRobustExpander_of_minSemidegree hdeg hν0 hντ hτη hντη hν_half
  have h14τ : 0 < 1 - 4 * τ := sub_pos.mpr h4τ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hF0 : (0 : ℝ) ≤ (#F : ℝ) := Nat.cast_nonneg _
    have hmul : 0 < (1 - 4 * τ) * (Fintype.card V : ℝ) := by linarith
    exact pos_of_mul_pos_right hmul h14τ.le
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn_pos)
  let ν' : ℝ := ν ^ 2 / 2
  let τ' : ℝ := 2 * τ
  have hν'0 : 0 < ν' := by dsimp only [ν']; positivity
  have hτ'0 : 0 ≤ τ' := by dsimp only [τ']; linarith
  have hn_large : 2 * τ' * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    have hF0 : (0 : ℝ) ≤ (#F : ℝ) := Nat.cast_nonneg _
    dsimp only [τ']; linarith
  let s : ℕ := Nat.ceil (2 / ν ^ 2) + 1
  have hs_ge2 : 2 ≤ s := by
    have hpos : 0 < 2 / ν ^ 2 := by positivity
    have h1 : 1 ≤ Nat.ceil (2 / ν ^ 2) := Nat.ceil_pos.mpr hpos
    omega
  have h2s_lt_k : 2 * s < k := by
    have hceil_lt : (Nat.ceil (2 / ν ^ 2) : ℝ) < 2 / ν ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hs_lt : (s : ℝ) < 2 / ν ^ 2 + 2 := by push_cast [s]; linarith
    have h4v : 4 * ν + 4 * ν ^ 3 < 2 := by
      have hν3 : ν ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hν0.le hν4 3
      norm_num at hν3; linarith
    have h2s_ub : (2 * s : ℝ) < 4 / ν ^ 2 + 4 := by
      have h4_eq : 2 * (2 / ν ^ 2 + 2) = 4 / ν ^ 2 + 4 := by ring
      linarith
    have h2s_lt : (2 * s : ℝ) < 2 / ν ^ 3 := by
      have hid : (4 / ν ^ 2 + 4) - 2 / ν ^ 3 = (4 * ν + 4 * ν ^ 3 - 2) / ν ^ 3 := by
        field_simp
      have hneg : (4 * ν + 4 * ν ^ 3 - 2) / ν ^ 3 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    have hk_ge : 2 / ν ^ 3 ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / ν ^ 3)).trans (Nat.cast_le.mpr hk_low)
    have h2s_lt' : ((2 * s : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp h2s_lt'
  let m : ℕ := k - s
  have hm_ge_s : s ≤ m := by omega
  have hm_ge2 : 2 ≤ m := hs_ge2.trans hm_ge_s
  have hms : m + s = k := Nat.sub_add_cancel (by omega)
  have hk_pos : 0 < k := by omega
  let S₀_fwd : Finset V := univ.filter fun w ↦ dirAdj D (dirs ⟨0, hk_pos⟩) x w
  let S₀_bwd : Finset V :=
    univ.filter fun w ↦ dirAdj D (!(dirs ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩)) y w
  have hS₀_fwd_card : τ' * (Fintype.card V : ℝ) < (#S₀_fwd : ℝ) := by
    have hdeg_x := real_le_minSemidegree_iff.mp hdeg x
    have hle : η * (Fintype.card V : ℝ) ≤ (#S₀_fwd : ℝ) := by
      cases hb : dirs ⟨0, hk_pos⟩
      · have hnc : D.inDegree x = #S₀_fwd := by
          rw [inDegree_def, ← Set.ncard_coe_finset]
          congr 1; ext w; simp [S₀_fwd, dirAdj, hb]
        rw [← hnc]; exact hdeg_x.2
      · have hnc : D.outDegree x = #S₀_fwd := by
          rw [outDegree_def, ← Set.ncard_coe_finset]
          congr 1; ext w; simp [S₀_fwd, dirAdj, hb]
        rw [← hnc]; exact hdeg_x.1
    have hτ'η : τ' * (Fintype.card V : ℝ) < η * (Fintype.card V : ℝ) :=
      mul_lt_mul_of_pos_right hτη hn_pos
    exact hτ'η.trans_le hle
  have hS₀_bwd_card : τ' * (Fintype.card V : ℝ) < (#S₀_bwd : ℝ) := by
    have hdeg_y := real_le_minSemidegree_iff.mp hdeg y
    have hle : η * (Fintype.card V : ℝ) ≤ (#S₀_bwd : ℝ) := by
      cases hb : dirs ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩
      · have hnc : D.outDegree y = #S₀_bwd := by
          rw [outDegree_def, ← Set.ncard_coe_finset]
          congr 1; ext w; simp [S₀_bwd, dirAdj, hb]
        rw [← hnc]; exact hdeg_y.1
      · have hnc : D.inDegree y = #S₀_bwd := by
          rw [inDegree_def, ← Set.ncard_coe_finset]
          congr 1; ext w; simp [S₀_bwd, dirAdj, hb]
        rw [← hnc]; exact hdeg_y.2
    have hτ'η : τ' * (Fintype.card V : ℝ) < η * (Fintype.card V : ℝ) :=
      mul_lt_mul_of_pos_right hτη hn_pos
    exact hτ'η.trans_le hle
  let d_fwd : ℕ → Bool := fun i ↦ if h : i + 1 < k then dirs ⟨i + 1, h⟩ else true
  let d_bwd : ℕ → Bool := fun i ↦ if h : i + 2 ≤ k then !(dirs ⟨k - 2 - i, by omega⟩) else true
  have h1ν'_eq : 1 / ν' = 2 / ν ^ 2 := by dsimp only [ν']; field_simp
  have hm_large : (1 - τ') * (Fintype.card V : ℝ) ≤
      (#(reachSet D ν' d_fwd S₀_fwd (m - 1)) : ℝ) := by
    refine reachSet_large_of_ceil_le hExp hν'0 hτ'0 hn_large hn_pos hS₀_fwd_card ?_
    rw [h1ν'_eq]
    dsimp only [s] at hm_ge_s
    omega
  have hs_large : (1 - τ') * (Fintype.card V : ℝ) ≤
      (#(reachSet D ν' d_bwd S₀_bwd (s - 1)) : ℝ) := by
    refine reachSet_large_of_ceil_le hExp hν'0 hτ'0 hn_large hn_pos hS₀_bwd_card ?_
    rw [h1ν'_eq]
    dsimp only [s]
    omega
  let R : Finset V := reachSet D ν' d_fwd S₀_fwd (m - 1)
  let L : Finset V := reachSet D ν' d_bwd S₀_bwd (s - 1)
  let Fxy : Finset V := insert x (insert y F)
  have hRL_card : (1 - 4 * τ) * (Fintype.card V : ℝ) ≤ (#(R ∩ L) : ℝ) := by
    have huni : #(R ∩ L) + #(R ∪ L) = #R + #L := card_inter_add_card_union R L
    have hle_n : #(R ∪ L) ≤ Fintype.card V := (card_le_univ _).trans_eq card_univ
    have hcast : (#(R ∩ L) : ℝ) + (Fintype.card V : ℝ) ≥ (#R : ℝ) + (#L : ℝ) := by
      exact_mod_cast (show #R + #L ≤ #(R ∩ L) + Fintype.card V by omega)
    dsimp only [τ'] at hm_large hs_large
    linarith
  have hFxy_card : (#Fxy : ℝ) ≤ (#F : ℝ) + 2 := by
    have h1 : #Fxy ≤ #(insert y F) + 1 := card_insert_le x (insert y F)
    have h2 : #(insert y F) ≤ #F + 1 := card_insert_le y F
    exact_mod_cast (show #Fxy ≤ #F + 2 by omega)
  have hsdiff_pos : 0 < #((R ∩ L) \ Fxy) := by
    have hlt : (#Fxy : ℝ) < (#(R ∩ L) : ℝ) := by linarith
    have hlt_nat : #Fxy < #(R ∩ L) := Nat.cast_lt.mp hlt
    have h1 := card_sdiff_add_card_inter (R ∩ L) Fxy
    have h2 : #((R ∩ L) ∩ Fxy) ≤ #Fxy := card_le_card inter_subset_right
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hsdiff_pos
  rcases mem_sdiff.mp hz with ⟨hzRL, hzFxy⟩
  rcases mem_inter.mp hzRL with ⟨hzR, hzL⟩
  have hFk_lt : (#F : ℝ) + (k : ℝ) < ν' * (Fintype.card V : ℝ) := by
    have hkn : (k : ℝ) ≤ ν ^ 2 * (Fintype.card V : ℝ) / 16 := by
      have hmul : ν ^ 3 * (Fintype.card V : ℝ) / 4 ≤
          (1 / 4) * ν ^ 2 * (Fintype.card V : ℝ) / 4 := by
        have hν3 : ν ^ 3 ≤ (1 / 4) * ν ^ 2 := by
          calc ν ^ 3 = ν * ν ^ 2 := by ring
            _ ≤ (1 / 4) * ν ^ 2 := mul_le_mul_of_nonneg_right hν4 (sq_nonneg ν)
        have := mul_le_mul_of_nonneg_right hν3 hn_pos.le
        linarith
      linarith
    have hνn_pos : 0 < ν ^ 2 * (Fintype.card V : ℝ) := by positivity
    dsimp only [ν']
    linarith
  have hW₁_lt : (#Fxy : ℝ) + ((m - 1 : ℕ) : ℝ) < ν' * (Fintype.card V : ℝ) := by
    have hm1_le : ((m - 1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by
      exact_mod_cast (show (m - 1) + 2 ≤ k by omega)
    linarith
  obtain ⟨g₁, hg₁_last, hg₁_0, hg₁_avoid, hg₁_inj, hg₁_adj⟩ :=
    exists_path_in_reachSet (m - 1) z Fxy hzR hzFxy hW₁_lt
  let g₁' : Fin m → V := g₁ ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
  have hg₁'_inj : Function.Injective g₁' := hg₁_inj.comp (Fin.cast_injective _)
  let W₂ : Finset V := Fxy ∪ ((univ.erase (Fin.last (m - 1))).image g₁)
  have hz_not_W₂ : z ∉ W₂ := by
    simp only [W₂, mem_union, mem_image, mem_erase, mem_univ, and_true, not_or, not_exists,
      not_and]
    refine ⟨hzFxy, fun i hi hiz ↦ hi ?_⟩
    exact hg₁_inj (hiz.trans hg₁_last.symm)
  have hW₂_card : (#W₂ : ℝ) ≤ (#F : ℝ) + 2 + ((m - 1 : ℕ) : ℝ) := by
    have hcard_er : #(univ.erase (Fin.last (m - 1))) = m - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    have himg : #((univ.erase (Fin.last (m - 1))).image g₁) ≤ m - 1 :=
      card_image_le.trans_eq hcard_er
    have hunion : #W₂ ≤ #Fxy + #((univ.erase (Fin.last (m - 1))).image g₁) := card_union_le _ _
    have himg_r : (#((univ.erase (Fin.last (m - 1))).image g₁) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast himg
    have hunion_r : (#W₂ : ℝ) ≤ (#Fxy : ℝ) + (#((univ.erase (Fin.last (m - 1))).image g₁) : ℝ) := by
      exact_mod_cast hunion
    linarith
  have hW₂_lt : (#W₂ : ℝ) + ((s - 1 : ℕ) : ℝ) < ν' * (Fintype.card V : ℝ) := by
    have hsum : ((m - 1 : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) + 2 = (k : ℝ) := by
      exact_mod_cast (show (m - 1) + (s - 1) + 2 = k by omega)
    linarith
  obtain ⟨g₂, hg₂_last, hg₂_0, hg₂_avoid, hg₂_inj, hg₂_adj⟩ :=
    exists_path_in_reachSet (s - 1) z W₂ hzL hz_not_W₂ hW₂_lt
  let g₂' : Fin s → V := g₂ ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm
  have hg₂'_inj : Function.Injective g₂' := hg₂_inj.comp (Fin.cast_injective _)
  refine glue_orientedPath hm_ge2 hs_ge2 hms (z := z) hxy hxF hyF (g₁ := g₁') ?_ ?_ ?_ hg₁'_inj ?_
    (g₂ := g₂') ?_ ?_ ?_ hg₂'_inj ?_
  · rw [← hg₁_last]; exact congrArg g₁ (Fin.ext rfl)
  · have hmem : g₁ 0 ∈ S₀_fwd := hg₁_0
    simp only [S₀_fwd, mem_filter, mem_univ, true_and] at hmem
    simpa [g₁'] using hmem
  · intro j
    have hj := hg₁_avoid (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm)
    simp only [Fxy, mem_insert, not_or] at hj
    exact ⟨hj.2.2, hj.1, hj.2.1⟩
  · intro j
    have hadj := hg₁_adj j
    have hlt : j.val + 1 < k := by omega
    have hdf : d_fwd j.val = dirs ⟨j.val + 1, hlt⟩ := by simp [d_fwd, hlt]
    rw [hdf] at hadj
    dsimp only [g₁']
    convert hadj <;> exact congrArg g₁ (Fin.ext rfl)
  · rw [← hg₂_last]; exact congrArg g₂ (Fin.ext rfl)
  · have hmem : g₂ 0 ∈ S₀_bwd := hg₂_0
    simp only [S₀_bwd, mem_filter, mem_univ, true_and] at hmem
    rw [dirAdj_not] at hmem
    simpa [g₂'] using hmem
  · intro j
    have hj := hg₂_avoid (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm)
    simp only [W₂, mem_union, Fxy, mem_insert, mem_image, mem_erase, mem_univ, and_true,
      not_or, not_exists, not_and] at hj
    refine ⟨hj.1.2.2, hj.1.1, hj.1.2.1, fun i hi hEq ↦ ?_⟩
    have hi_ne : i.cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm ≠ Fin.last (m - 1) := by
      intro hlast
      have hval := congrArg Fin.val hlast
      simp only [Fin.val_cast, Fin.val_last] at hval
      omega
    exact hj.2 (i.cast _) hi_ne (by simpa [g₁', g₂'] using hEq.symm)
  · intro j
    have hadj := hg₂_adj j
    have hle : j.val + 2 ≤ k := by omega
    have hdb : d_bwd j.val = !(dirs ⟨k - 2 - j.val, by omega⟩) := by simp [d_bwd, hle]
    rw [hdb, dirAdj_not] at hadj
    dsimp only [g₂']
    convert hadj <;> exact congrArg g₂ (Fin.ext rfl)

/-- **Taylor's short oriented-path connector lemma (quantitative form)**: specialization of
`Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander` with `F = ∅`. -/
theorem exists_orientedPath_between_of_isRobustOutExpander
    {V : Type*} [Fintype V] {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    (hn : 3 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    {x y : V} (hxy : x ≠ y)
    {k : ℕ} (hk_low : Nat.ceil (2 / ν ^ 3) ≤ k)
    (hk_high : (k : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (dirs : Fin k → Bool) :
    ∃ f : Fin (k + 1) → V,
      Function.Injective f ∧ f 0 = x ∧ f (Fin.last k) = y ∧
        ∀ i : Fin k, if dirs i then D.Adj (f i.castSucc) (f i.succ)
          else D.Adj (f i.succ) (f i.castSucc) := by
  have h14τ : 0 < 1 - 4 * τ := sub_pos.mpr h4τ
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  obtain ⟨f, hinj, _, hf0, hfk, hadj⟩ :=
    exists_orientedPath_between_avoiding_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ
      (F := ∅) (by simp only [card_empty, CharP.cast_eq_zero]; positivity)
      (by simp only [card_empty, CharP.cast_eq_zero, zero_add]; exact hn)
      (notMem_empty x) (notMem_empty y) hxy hk_low hk_high dirs
  exact ⟨f, hinj, hf0, hfk, hadj⟩

/-- **Taylor's short oriented-path connector lemma (parameter-hierarchy form)**: for every `η > 0`
there exists `τ > 0` such that for every `0 < ν ≤ τ` there exists `N₀ ≥ 2` such that every robust
`(ν, τ)`-out-expander `D` on `|V| ≥ N₀` vertices with `δ^0(D) ≥ η * |V|`, any distinct `x, y : V`,
any length `⌈2 / ν ^ 3⌉₊ ≤ k ≤ ν ^ 3 * |V| / 4`, and any orientation pattern `dirs : Fin k → Bool`,
contains an injective oriented path from `x` to `y` matching `dirs`. -/
theorem exists_shortConnect_hierarchy.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            N₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {x y : V}, x ≠ y →
            ∀ {k : ℕ}, Nat.ceil (2 / ν ^ 3) ≤ k →
              (k : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4 →
              ∀ dirs : Fin k → Bool,
                ∃ f : Fin (k + 1) → V,
                  Function.Injective f ∧ f 0 = x ∧ f (Fin.last k) = y ∧
                  ∀ i : Fin k, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                    else D.Adj (f i.succ) (f i.castSucc) := by
  let τ : ℝ := min (η / 3) (1 / 8)
  have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτη : 2 * τ < η := by
    have : τ ≤ η / 3 := min_le_left _ _
    linarith
  have h4τ : 4 * τ < 1 := by
    have : τ ≤ 1 / 8 := min_le_right _ _
    linarith
  refine ⟨τ, hτ0, fun {ν} hν0 hντ ↦ ⟨6, by omega, fun {V} _ D hN₀ hD hdeg _ _ hxy _ hk_lo hk_hi
      dirs ↦ ?_⟩⟩
  have hτ_le8 : τ ≤ 1 / 8 := min_le_right _ _
  have hτ_le_η : τ ≤ η / 3 := min_le_left _ _
  have hν4 : ν ≤ 1 / 4 := hντ.trans (hτ_le8.trans (by norm_num))
  have hντη : ν ^ 2 / 2 < τ * η := by
    have hν2_le : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith) hντ
    have hτ2_le : τ ^ 2 ≤ τ * (η / 3) := by
      calc τ ^ 2 = τ * τ := sq τ
        _ ≤ τ * (η / 3) := mul_le_mul_of_nonneg_left hτ_le_η hτ0.le
    have hτη_pos : 0 < τ * η := mul_pos hτ0 hη
    linarith
  have hn : 3 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ) := by
    have h6 : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN₀
    nlinarith
  exact exists_orientedPath_between_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ hn
    hxy hk_lo hk_hi dirs

end ShortConnect

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 4`: the forward robust step of `{0, 1}` in
`(⊤ : Digraph (Fin 4)).loopless` at threshold `1 / 4` is `univ`. -/
theorem robustDirStep_top_loopless_fin4_true :
    (⊤ : Digraph (Fin 4)).loopless.robustDirStep (1 / 4) true {0, 1} = univ := by
  ext v
  simp only [robustDirStep_true, mem_robustOutNeighborhood_iff, Fintype.card_fin, mem_univ,
    iff_true]
  have h1 : ∀ u : Fin 4, (1 : ℕ) ≤
      ((⊤ : Digraph (Fin 4)).loopless.inNeighborSet u ∩ ({0, 1} : Finset (Fin 4))).ncard := by
    intro u
    have hfin : (((⊤ : Digraph (Fin 4)).loopless.inNeighborSet u ∩
        ({0, 1} : Finset (Fin 4))) : Set (Fin 4)) =
        ((({0, 1} : Finset (Fin 4)).erase u) : Set (Fin 4)) := by
      ext w; simp [and_comm]
    rw [hfin, Set.ncard_coe_finset]
    fin_cases u <;> decide
  have h1r : (1 : ℝ) ≤
      (((⊤ : Digraph (Fin 4)).loopless.inNeighborSet v ∩
        ({0, 1} : Finset (Fin 4))).ncard : ℝ) := by
    exact_mod_cast h1 v
  linarith

/-- Positive non-vacuity witness on `Fin 4`: the backward robust step of `{0, 1}` in
`(⊤ : Digraph (Fin 4)).loopless` at threshold `1 / 4` is `univ`. -/
theorem robustDirStep_top_loopless_fin4_false :
    (⊤ : Digraph (Fin 4)).loopless.robustDirStep (1 / 4) false {0, 1} = univ := by
  rw [show (false : Bool) = !true from rfl, ← robustDirStep_reverse, reverse_loopless, reverse_top]
  exact robustDirStep_top_loopless_fin4_true

/-- Negative non-tautology witness on `Fin 4`: the forward robust step of `{0, 1}` in the empty
digraph `⊥` at threshold `1 / 4` is `∅`. -/
theorem robustDirStep_bot_fin4_true :
    (⊥ : Digraph (Fin 4)).robustDirStep (1 / 4) true {0, 1} = ∅ := by
  ext v
  simp [mem_robustOutNeighborhood_iff]

/-- Negative non-tautology witness on `Fin 4`: the backward robust step of `{0, 1}` in the empty
digraph `⊥` at threshold `1 / 4` is `∅`. -/
theorem robustDirStep_bot_fin4_false :
    (⊥ : Digraph (Fin 4)).robustDirStep (1 / 4) false {0, 1} = ∅ := by
  ext v
  simp [mem_robustInNeighborhood_iff]

/-- Active non-vacuity witness for `Digraph.exists_orientedPath_between_of_isRobustOutExpander`:
`(⊤ : Digraph (Fin (2 ^ 21))).loopless` satisfies all quantitative hypotheses with `ν = 1 / 8`,
`τ = 1 / 6`, `η = 1 / 2`, and `k = 1024`, yielding an injective oriented path of length `1024`
between `0` and `1` for every direction pattern `dirs : Fin 1024 → Bool`. -/
theorem exists_orientedPath_between_top_loopless_witness (dirs : Fin 1024 → Bool) :
    ∃ f : Fin 1025 → Fin (2 ^ 21),
      Function.Injective f ∧ f 0 = 0 ∧ f (Fin.last 1024) = 1 ∧
        ∀ i : Fin 1024,
          if dirs i then (⊤ : Digraph (Fin (2 ^ 21))).loopless.Adj (f i.castSucc) (f i.succ)
          else (⊤ : Digraph (Fin (2 ^ 21))).loopless.Adj (f i.succ) (f i.castSucc) := by
  classical
  let D : Digraph (Fin (2 ^ 21)) := (⊤ : Digraph (Fin (2 ^ 21))).loopless
  have hD : D.IsRobustOutExpander (1 / 8) (1 / 6) :=
    isRobustOutExpander_top_loopless (by simp; norm_num)
  have hdeg : (1 / 2 : ℝ) * (Fintype.card (Fin (2 ^ 21)) : ℝ) ≤ (D.minSemidegree : ℝ) := by
    rw [real_le_minSemidegree_iff]
    intro v
    have hout : D.outDegree v = 2 ^ 21 - 1 := by
      rw [outDegree_eq_card_filter]
      have hfilt : (univ.filter fun w : Fin (2 ^ 21) ↦ D.Adj v w) = univ.erase v := by
        ext w; simp [D, ne_comm]
      rw [hfilt, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hin : D.inDegree v = 2 ^ 21 - 1 := by
      rw [inDegree_eq_card_filter]
      have hfilt : (univ.filter fun u : Fin (2 ^ 21) ↦ D.Adj u v) = univ.erase v := by
        ext u; simp [D]
      rw [hfilt, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    rw [hout, hin, Fintype.card_fin]
    norm_num
  have hk_lo : Nat.ceil (2 / (1 / 8 : ℝ) ^ 3) ≤ 1024 := by
    rw [Nat.ceil_le]; norm_num
  exact exists_orientedPath_between_of_isRobustOutExpander hD hdeg (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (x := (0 : Fin (2 ^ 21))) (y := (1 : Fin (2 ^ 21))) (by decide) hk_lo
    (by simp; norm_num) dirs

end Witnesses

end Digraph
