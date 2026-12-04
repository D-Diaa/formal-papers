module

public import PaperLib.Combinatorics.Digraph.DirectedRegularity
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle

import PaperLib.Combinatorics.Digraph.RobustOrientedConnect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Reservoir and Balanced Block Assembly in Digraph Cycles

This module provides the (under standard Lean axioms) directed-regularity reservoir and greedy
block-assembly
infrastructure for almost-spanning oriented path embedding in robust out-expanders (without the
Blow-Up Lemma):

1. **Cluster walk accounting (`Digraph.stepDelta`, `Digraph.walkAux`, `Digraph.usageVec`)**:
   tracks `ZMod k` cluster positions and usage counts along oriented path blocks.
2. **Reservoir and landing-strip extraction**:
   `Digraph.exists_reservoir_and_good_of_dirUniform_cycle` carves out disjoint landing reservoirs
   `W_res i ⊆ W i` along a regular cycle `W : ZMod k → Finset V` so almost all vertices in
   `W i \ W_res i` have high degree into `W_res (i ± 1)`.
3. **Connector-first, reservoir-buffered block assembly**: provides `exists_good_endpoints`,
   `exists_all_connectors`, `exists_all_blocks`, and `concat_blocks_and_connectors` to embed and
   glue connectors and blocks into `D.ContainsOrientedPathFromTo dirs u v`.
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### Section 1: Cluster Walk Accounting and Oriented-Path Gluing Helpers -/

section CombinatorialBlocks

/-- Cluster index step `±1` in `ZMod k` corresponding to an orientation bit. -/
def stepDelta {k : ℕ} (b : Bool) : ZMod k := if b then 1 else -1

/-- Cumulative cluster walk in `ZMod k` along an infinite orientation sequence. -/
def walkAux {k : ℕ} (d : ℕ → Bool) : ℕ → ZMod k
  | 0 => 0
  | t + 1 => walkAux d t + stepDelta (d t)

@[simp]
lemma walkAux_zero {k : ℕ} (d : ℕ → Bool) : walkAux (k := k) d 0 = 0 := rfl

@[simp]
lemma walkAux_succ {k : ℕ} (d : ℕ → Bool) (t : ℕ) :
    walkAux (k := k) d (t + 1) = walkAux d t + stepDelta (d t) := rfl

private lemma add_stepDelta_ne {k : ℕ} (hk : 3 ≤ k) (c : ZMod k) (b : Bool) :
    c + stepDelta b ≠ c := by
  intro h
  have hd : (stepDelta b : ZMod k) = 0 := by simpa using h
  have h10 : (1 : ZMod k) = 0 := by
    cases b <;> simp only [stepDelta, ↓reduceIte, Bool.false_eq_true] at hd
    exacts [neg_eq_zero.mp hd, hd]
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Number of indices `t : Fin (len + 1)` visiting cluster `j` from initial shift `r`. -/
def usageVec {k : ℕ} (walk : ℕ → ZMod k) (len : ℕ) (r j : ZMod k) : ℕ :=
  #(univ.filter fun t : Fin (len + 1) ↦ r + walk t.val = j)

lemma usageVec_eq_zero {k : ℕ} (walk : ℕ → ZMod k) (len : ℕ) (r j : ZMod k) :
    usageVec walk len r j = usageVec walk len 0 (j - r) := by
  dsimp only [usageVec]; congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, zero_add]
  exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩

lemma sum_usageVec {k : ℕ} [NeZero k] (walk : ℕ → ZMod k) (len : ℕ) (r : ZMod k) :
    ∑ j : ZMod k, usageVec walk len r j = len + 1 := by
  dsimp only [usageVec]
  simpa using (sum_card_fiberwise_eq_card_filter univ univ
    (fun t : Fin (len + 1) ↦ r + walk t.val)).trans (by simp)

/-- Sub-tuple of `k` orientation bits starting at index `a`. -/
def subDirs {L : ℕ} (dirs : Fin L → Bool) (a k : ℕ) (h : a + k ≤ L) : Fin k → Bool :=
  fun i ↦ dirs ⟨a + i.val, by omega⟩

@[simp]
lemma subDirs_apply {L : ℕ} (dirs : Fin L → Bool) (a k : ℕ) (h : a + k ≤ L) (i : Fin k) :
    subDirs dirs a k h i = dirs ⟨a + i.val, by omega⟩ := rfl

private def copyOfOrientedPath {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, if dirs i then D.Adj (f i.castSucc) (f i.succ)
      else D.Adj (f i.succ) (f i.castSucc)) :
    (orientedPath k dirs).Copy D where
  toHom :=
    ⟨f, fun {i j} hij ↦ by
      rw [orientedPath_adj] at hij
      rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
      · have h := hadj ⟨i.val, hi⟩; simp only [hd, ↓reduceIte] at h
        convert h <;> exact Fin.ext (by simp [h1])
      · have h := hadj ⟨j.val, hj⟩; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        convert h <;> exact Fin.ext (by simp [h1])⟩
  injective' := hinj

/-- Transport an oriented-path copy along an equality of lengths and orientation tuples. -/
def recastCopy {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    {d₁ : Fin k₁ → Bool} {d₂ : Fin k₂ → Bool}
    (hk : k₁ = k₂) (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hk))
    (f : (orientedPath k₁ d₁).Copy D) : (orientedPath k₂ d₂).Copy D := by
  subst hk; have : d₁ = d₂ := funext hd; subst this; exact f

@[simp]
lemma recastCopy_apply {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    {d₁ : Fin k₁ → Bool} {d₂ : Fin k₂ → Bool}
    (hk : k₁ = k₂) (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hk))
    (f : (orientedPath k₁ d₁).Copy D) (x : Fin (k₂ + 1)) :
    recastCopy hk hd f x = f (x.cast (by omega)) := by
  subst hk; have : d₁ = d₂ := funext hd; subst this; rfl

private def appendSubDirsCopy {V : Type*} {D : Digraph V} {L s₀ a b : ℕ} {dirs : Fin L → Bool}
    {h1 : s₀ + a ≤ L} {h2 : s₀ + a + b ≤ L} {h3 : s₀ + (a + b) ≤ L}
    (f₁ : (orientedPath a (subDirs dirs s₀ a h1)).Copy D)
    (f₂ : (orientedPath b (subDirs dirs (s₀ + a) b h2)).Copy D)
    (hjoin : f₁ (Fin.last a) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last a ∧ j = 0) :
    (orientedPath (a + b) (subDirs dirs s₀ (a + b) h3)).Copy D :=
  let app : Fin (a + b + 1) → V := fun t ↦ if ht : t.val ≤ a then
    f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ else f₂ ⟨t.val - a, by omega⟩
  have hle : ∀ {t : Fin (a + b + 1)} (ht : t.val ≤ a),
      app t = f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := fun {t} ht ↦ by dsimp [app]; simp [ht]
  have hge : ∀ {t : Fin (a + b + 1)} (ht : a ≤ t.val), app t = f₂ ⟨t.val - a, by omega⟩ :=
    fun {t} ht ↦ by
      dsimp [app]; split_ifs with h
      · have heqa : t.val = a := by omega
        rw [show (⟨t.val, Nat.lt_succ_of_le h⟩ : Fin (a + 1)) = Fin.last a from Fin.ext heqa,
          show (⟨t.val - a, by omega⟩ : Fin (b + 1)) = 0 from Fin.ext (by simp [heqa]), hjoin]
      · rfl
  copyOfOrientedPath app
    (fun t₁ t₂ heq ↦ by
      by_cases h1' : t₁.val ≤ a <;> by_cases h2' : t₂.val ≤ a
      · rw [hle h1', hle h2'] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (f₁.injective heq))
      · rw [hle h1', hge (by omega)] at heq
        have := congrArg Fin.val (hdisj _ _ heq).2; simp only [Fin.val_zero] at this; omega
      · rw [hge (by omega), hle h2'] at heq
        have := congrArg Fin.val (hdisj _ _ heq.symm).2; simp only [Fin.val_zero] at this; omega
      · rw [hge (by omega), hge (by omega)] at heq
        have := congrArg Fin.val (f₂.injective heq); simp only at this; exact Fin.ext (by omega))
    (fun i ↦ by
      by_cases hi : i.val < a
      · have hd : subDirs dirs s₀ (a + b) h3 i = subDirs dirs s₀ a h1 ⟨i.val, hi⟩ := rfl
        rw [hle (by simp; omega), hle (by simp; omega), hd]
        cases hd' : subDirs dirs s₀ a h1 ⟨i.val, hi⟩
        · simpa [hd'] using f₁.map_adj (u := ⟨i.val + 1, by omega⟩)
            (v := ⟨i.val, by omega⟩)
            ((orientedPath_adj _ _ _ _).mpr (Or.inr ⟨hi, rfl, hd'⟩))
        · simpa [hd'] using f₁.map_adj (u := ⟨i.val, by omega⟩)
            (v := ⟨i.val + 1, by omega⟩)
            ((orientedPath_adj _ _ _ _).mpr (Or.inl ⟨hi, rfl, hd'⟩))
      · have hiv : a ≤ i.val := by omega
        have h1' : app i.succ = f₂ ⟨i.val - a + 1, by omega⟩ := by
          rw [hge (by simp; omega)]; congr 1; exact Fin.ext (by simp; omega)
        have hd : subDirs dirs s₀ (a + b) h3 i =
            subDirs dirs (s₀ + a) b h2 ⟨i.val - a, by omega⟩ :=
          congrArg dirs (Fin.ext (by dsimp [subDirs]; omega))
        rw [hge (by simp; omega), h1', hd]
        cases hd' : subDirs dirs (s₀ + a) b h2 ⟨i.val - a, by omega⟩
        · simpa [hd'] using f₂.map_adj (u := ⟨i.val - a + 1, by omega⟩)
            (v := ⟨i.val - a, by omega⟩)
            ((orientedPath_adj _ _ _ _).mpr (Or.inr ⟨by dsimp; omega, rfl, hd'⟩))
        · simpa [hd'] using f₂.map_adj (u := ⟨i.val - a, by omega⟩)
            (v := ⟨i.val - a + 1, by omega⟩)
            ((orientedPath_adj _ _ _ _).mpr (Or.inl ⟨by dsimp; omega, rfl, hd'⟩)))

private lemma appendSubDirsCopy_apply_le {V : Type*} {D : Digraph V} {L s₀ a b : ℕ}
    {dirs : Fin L → Bool} {h1 : s₀ + a ≤ L} {h2 : s₀ + a + b ≤ L}
    {h3 : s₀ + (a + b) ≤ L} (f₁ : (orientedPath a (subDirs dirs s₀ a h1)).Copy D)
    (f₂ : (orientedPath b (subDirs dirs (s₀ + a) b h2)).Copy D)
    (hjoin : f₁ (Fin.last a) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last a ∧ j = 0)
    {t : Fin (a + b + 1)} (ht : t.val ≤ a) :
    appendSubDirsCopy f₁ f₂ hjoin hdisj (h3 := h3) t =
      f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := by
  change (if h : t.val ≤ a then f₁ ⟨t.val, Nat.lt_succ_of_le h⟩ else f₂ _) = _; simp [ht]

private lemma appendSubDirsCopy_apply_ge {V : Type*} {D : Digraph V} {L s₀ a b : ℕ}
    {dirs : Fin L → Bool} {h1 : s₀ + a ≤ L} {h2 : s₀ + a + b ≤ L}
    {h3 : s₀ + (a + b) ≤ L} (f₁ : (orientedPath a (subDirs dirs s₀ a h1)).Copy D)
    (f₂ : (orientedPath b (subDirs dirs (s₀ + a) b h2)).Copy D)
    (hjoin : f₁ (Fin.last a) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last a ∧ j = 0)
    {t : Fin (a + b + 1)} (ht : a ≤ t.val) :
    appendSubDirsCopy f₁ f₂ hjoin hdisj (h3 := h3) t = f₂ ⟨t.val - a, by omega⟩ := by
  change (if h : t.val ≤ a then f₁ _ else f₂ _) = _; split_ifs with h
  · have heqa : t.val = a := by omega
    rw [show (⟨t.val, Nat.lt_succ_of_le h⟩ : Fin (a + 1)) = Fin.last a from Fin.ext heqa,
      show (⟨t.val - a, by omega⟩ : Fin (b + 1)) = 0 from Fin.ext (by simp [heqa]), hjoin]
  · rfl

private lemma appendSubDirsCopy_mem_range {V : Type*} {D : Digraph V} {L s₀ a b : ℕ}
    {dirs : Fin L → Bool} {h1 : s₀ + a ≤ L} {h2 : s₀ + a + b ≤ L}
    {h3 : s₀ + (a + b) ≤ L} (f₁ : (orientedPath a (subDirs dirs s₀ a h1)).Copy D)
    (f₂ : (orientedPath b (subDirs dirs (s₀ + a) b h2)).Copy D)
    (hjoin : f₁ (Fin.last a) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last a ∧ j = 0) (t : Fin (a + b + 1)) :
    (∃ i : Fin (a + 1), appendSubDirsCopy f₁ f₂ hjoin hdisj (h3 := h3) t = f₁ i) ∨
      (∃ j : Fin (b + 1), j ≠ 0 ∧
        appendSubDirsCopy f₁ f₂ hjoin hdisj (h3 := h3) t = f₂ j) := by
  by_cases ht : t.val ≤ a
  · exact Or.inl ⟨⟨t.val, Nat.lt_succ_of_le ht⟩,
      appendSubDirsCopy_apply_le f₁ f₂ hjoin hdisj ht⟩
  · exact Or.inr ⟨⟨t.val - a, by omega⟩,
      fun h0 ↦ by have := congrArg Fin.val h0; simp only [Fin.val_zero] at this; omega,
      appendSubDirsCopy_apply_ge f₁ f₂ hjoin hdisj (by omega)⟩

end CombinatorialBlocks

/-! ### Section 2: Directed Regularity Reservoir and Greedy Block Embedding -/

section ReservoirAndGreedy

private lemma isDirUniform_reverse_iff {V : Type*} (D : Digraph V) (ε : ℝ) (A B : Finset V) :
    D.reverse.IsDirUniform ε B A ↔ D.IsDirUniform ε A B := by
  rw [isDirUniform_iff, isDirUniform_iff]
  refine ⟨fun h A' hA' B' hB' ha hb ↦ ?_, fun h B' hB' A' hA' hb ha ↦ ?_⟩
  · simpa [dirPairDensity_reverse] using h hB' hA' hb ha
  · simpa [dirPairDensity_reverse] using h hA' hB' ha hb

private def dirAdj {V : Type*} (D : Digraph V) (b : Bool) (u v : V) : Prop :=
  if b then D.Adj u v else D.Adj v u

private instance instDecidableDirAdj {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (b : Bool) (u v : V) : Decidable (dirAdj D b u v) :=
  match b with
  | true => inferInstanceAs (Decidable (D.Adj u v))
  | false => inferInstanceAs (Decidable (D.Adj v u))

private lemma card_filter_dirAdj_lt {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {A B S : Finset V} {b : Bool} (hε : 0 < ε)
    (hU : if b then D.IsDirUniform ε A B else D.IsDirUniform ε B A)
    (hd : if b then d ≤ D.dirPairDensity A B else d ≤ D.dirPairDensity B A)
    (hSB : S ⊆ B) (hS : (#B : ℝ) * ε ≤ (#S : ℝ)) (hSpos : 0 < #S) (hApos : 0 < #A) :
    (#(A.filter fun u ↦ (#(S.filter fun v ↦ dirAdj D b u v) : ℝ) <
      (d - ε) * (#S : ℝ)) : ℝ) < (#A : ℝ) * ε := by
  classical
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hU hd
    simpa [dirAdj] using D.card_filter_in_lt_of_isDirUniform hε hU hd hSB hS hSpos hApos
  · simp only [↓reduceIte] at hU hd
    have hU' : D.reverse.IsDirUniform ε B A := (isDirUniform_reverse_iff D ε A B).mpr hU
    have hd' : d ≤ D.reverse.dirPairDensity B A := by simpa [dirPairDensity_reverse] using hd
    simpa [dirAdj, reverse_adj] using
      D.reverse.card_filter_in_lt_of_isDirUniform hε hU' hd' hSB hS hSpos hApos

/-- **Reservoir and landing-strip extraction**: along a cyclic family of `(ε, d)`-dir-uniform
clusters `W : ZMod k → Finset V` of size `m`, extracts reservoirs `W_res i ⊆ W i` of size
`⌊(δ / 8) * m⌋₊` and good landing subsets `W_good i ⊆ W i \ W_res i` of size
`> (1 - δ / 8 - 2 * ε) * m` whose elements have `≥ (d - ε) * |W_res (i ± 1)|` out/in-neighbors
in `W_res (i ± 1)`. -/
theorem exists_reservoir_and_good_of_dirUniform_cycle {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {ε d δ : ℝ} {k m : ℕ}
    (hε : 0 < ε) (hm_pos : 0 < m) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hεr : (m : ℝ) * ε ≤ ((Nat.floor ((δ / 8) * (m : ℝ)) : ℕ) : ℝ))
    (hr_pos : 0 < Nat.floor ((δ / 8) * (m : ℝ)))
    (W : ZMod k → Finset V) (hWcard : ∀ i, #(W i) = m)
    (hWreg : ∀ i, D.IsDirUniform ε (W i) (W (i + 1)) ∧
      d ≤ D.dirPairDensity (W i) (W (i + 1))) :
    ∃ (W_res W_main W_good : ZMod k → Finset V),
      (∀ i, W_res i ⊆ W i) ∧ (∀ i, #(W_res i) = Nat.floor ((δ / 8) * (m : ℝ))) ∧
      (∀ i, W_main i = W i \ W_res i) ∧ (∀ i, W_good i ⊆ W_main i) ∧
      (∀ i, ((1 - δ / 8 - 2 * ε) * (m : ℝ)) < (#(W_good i) : ℝ)) ∧
      (∀ i z, z ∈ W_good i →
        (d - ε) * (#(W_res (i + 1)) : ℝ) ≤
          (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) ∧
        (d - ε) * (#(W_res (i - 1)) : ℝ) ≤
          (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ)) := by
  let r_sz : ℕ := Nat.floor ((δ / 8) * (m : ℝ))
  have hr_ub : (r_sz : ℝ) ≤ (δ / 8) * (m : ℝ) := Nat.floor_le (by positivity)
  have hres_ex : ∀ i : ZMod k, ∃ S ⊆ W i, #S = r_sz := fun i ↦ exists_subset_card_eq (by
    rw [hWcard i]
    exact Nat.cast_le.mp (hr_ub.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))
  choose W_res hWres_sub hWres_card using hres_ex
  let W_main : ZMod k → Finset V := fun i ↦ W i \ W_res i
  let W_good : ZMod k → Finset V := fun i ↦ (W_main i).filter fun z ↦
    (d - ε) * (#(W_res (i + 1)) : ℝ) ≤
      (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) ∧
    (d - ε) * (#(W_res (i - 1)) : ℝ) ≤ (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ)
  refine ⟨W_res, W_main, W_good, hWres_sub, hWres_card, fun _ ↦ rfl,
    fun _ ↦ filter_subset _ _, fun i ↦ ?_, fun i z hz ↦ (mem_filter.mp hz).2⟩
  have hbad1 : (#((W i).filter fun z ↦ (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) <
      (d - ε) * (#(W_res (i + 1)) : ℝ)) : ℝ) < (m : ℝ) * ε := by
    simpa [dirAdj, hWcard] using card_filter_dirAdj_lt D (b := true) hε (hWreg i).1 (hWreg i).2
      (hWres_sub (i + 1)) (by rw [hWcard, hWres_card]; exact hεr)
      (by rw [hWres_card]; exact hr_pos) (by rw [hWcard]; exact hm_pos)
  have hbad2 : (#((W i).filter fun z ↦ (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ) <
      (d - ε) * (#(W_res (i - 1)) : ℝ)) : ℝ) < (m : ℝ) * ε := by
    have hreg := hWreg (i - 1); rw [sub_add_cancel i 1] at hreg
    simpa [dirAdj, hWcard] using card_filter_dirAdj_lt D (b := false) hε hreg.1 hreg.2
      (hWres_sub (i - 1)) (by rw [hWcard, hWres_card]; exact hεr)
      (by rw [hWres_card]; exact hr_pos) (by rw [hWcard]; exact hm_pos)
  have hmain_sub : W_main i \ W_good i ⊆
      ((W i).filter fun z ↦ (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) <
        (d - ε) * (#(W_res (i + 1)) : ℝ)) ∪
      ((W i).filter fun z ↦ (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ) <
        (d - ε) * (#(W_res (i - 1)) : ℝ)) := by
    intro z hz; rcases mem_sdiff.mp hz with ⟨hz_main, hz_not_good⟩
    have hzW : z ∈ W i := (mem_sdiff.mp hz_main).1
    simp only [W_good, mem_filter, hz_main, true_and, not_and, not_le] at hz_not_good
    by_cases h1 : (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) <
        (d - ε) * (#(W_res (i + 1)) : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hzW, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hzW, hz_not_good (not_lt.mp h1)⟩)
  have hsdiff_lt : (#(W_main i \ W_good i) : ℝ) < 2 * ε * (m : ℝ) := by
    have hle := Nat.cast_le (α := ℝ).mpr ((card_le_card hmain_sub).trans (card_union_le _ _))
    push_cast at hle; linarith
  have hgood_eq : (#(W_main i \ W_good i) : ℝ) + (#(W_good i) : ℝ) = (#(W_main i) : ℝ) := by
    have h := card_sdiff_add_card_inter (W_main i) (W_good i)
    rw [inter_eq_right.mpr (filter_subset _ _)] at h; exact_mod_cast h
  have hmain_card : (1 - δ / 8) * (m : ℝ) ≤ (#(W_main i) : ℝ) := by
    have hm_sub : (#(W_main i) : ℝ) + (r_sz : ℝ) = (m : ℝ) := by
      have h := card_sdiff_add_card_inter (W i) (W_res i)
      rw [inter_eq_right.mpr (hWres_sub i), hWcard i, hWres_card i] at h; exact_mod_cast h
    linarith
  linarith

private lemma card_image_filter_le_cluster {V : Type*} [DecidableEq V] {k s len : ℕ}
    (W W_res W_main : ZMod k → Finset V) (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWres_sub : ∀ i, W_res i ⊆ W i) (hWmain_eq : ∀ i, W_main i = W i \ W_res i)
    (c : ℕ → ZMod k) (g : Fin s → V) (hs1 : 1 ≤ s) (hs_le : s ≤ len - 2)
    (hg_res : g ⟨0, hs1⟩ ∈ W_res (c 1))
    (hg_main : ∀ t : Fin s, 1 ≤ t.val → g t ∈ W_main (c (t.val + 1))) (j_idx : ℕ) :
    #((univ.image g).filter fun v ↦ v ∈ W_main (c j_idx)) ≤
      #((univ : Finset (Fin (len + 1))).filter fun t ↦ c t.val = c j_idx) := by
  have hsub : (univ.image g).filter (fun v ↦ v ∈ W_main (c j_idx)) ⊆
      ((univ : Finset (Fin (len + 1))).filter fun t ↦ c t.val = c j_idx).image
        (fun t ↦ if h : 1 ≤ t.val ∧ t.val ≤ s then
          g ⟨t.val - 1, by omega⟩ else g ⟨0, hs1⟩) := by
    intro v hv; rcases mem_filter.mp hv with ⟨hv_img, hvM⟩
    rcases mem_image.mp hv_img with ⟨t, _, rfl⟩
    have htis : t.val < s := t.isLt
    have ht1 : 1 ≤ t.val := by
      by_contra ht0
      rw [congrArg g (Fin.ext (by dsimp; omega) : t = ⟨0, hs1⟩), hWmain_eq] at hvM
      have hc_eq : c 1 = c j_idx := by
        by_contra hne
        exact disjoint_left.mp (hWdisj _ _ hne) (hWres_sub (c 1) hg_res) (mem_sdiff.mp hvM).1
      rw [← hc_eq] at hvM; exact (mem_sdiff.mp hvM).2 hg_res
    have hgtM : g t ∈ W (c (t.val + 1)) := by
      have := hg_main t ht1; rw [hWmain_eq] at this; exact (mem_sdiff.mp this).1
    have hvW : g t ∈ W (c j_idx) := by rw [hWmain_eq] at hvM; exact (mem_sdiff.mp hvM).1
    have hc_eq : c (t.val + 1) = c j_idx := by
      by_contra hne; exact disjoint_left.mp (hWdisj _ _ hne) hgtM hvW
    refine mem_image.mpr ⟨⟨t.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hc_eq⟩, ?_⟩
    simp only [Nat.add_sub_cancel, show 1 ≤ t.val + 1 ∧ t.val + 1 ≤ s by omega, and_self,
      ↓reduceDIte]
  exact (card_le_card hsub).trans card_image_le

private lemma main_avail_after_image {V : Type*} [DecidableEq V] {k s len : ℕ}
    {δ : ℝ} {m : ℕ}
    (W W_res W_main : ZMod k → Finset V) (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWres_sub : ∀ i, W_res i ⊆ W i) (hWmain_eq : ∀ i, W_main i = W i \ W_res i)
    (c : ℕ → ZMod k) (Used : Finset V)
    (hMain_avail : ∀ j : ZMod k, (δ / 4) * (m : ℝ) +
      (#((univ : Finset (Fin (len + 1))).filter fun t ↦ c t.val = j) : ℝ) ≤
        (#(W_main j \ Used) : ℝ))
    (g : Fin s → V) (hs1 : 1 ≤ s) (hs_le : s ≤ len - 2)
    (hg_res : g ⟨0, hs1⟩ ∈ W_res (c 1))
    (hg_main : ∀ t : Fin s, 1 ≤ t.val → g t ∈ W_main (c (t.val + 1))) (j_idx : ℕ) :
    (δ / 4) * (m : ℝ) ≤ (#(W_main (c j_idx) \ (Used ∪ univ.image g)) : ℝ) := by
  have hm := hMain_avail (c j_idx)
  have himg_le := card_image_filter_le_cluster W W_res W_main hWdisj hWres_sub hWmain_eq
    c g hs1 hs_le hg_res hg_main j_idx
  have hunion : W_main (c j_idx) \ Used ⊆
      (W_main (c j_idx) \ (Used ∪ univ.image g)) ∪
        ((univ.image g).filter fun v ↦ v ∈ W_main (c j_idx)) := fun v hv ↦ by
    rcases mem_sdiff.mp hv with ⟨hvM, hvU⟩
    by_cases hvg : v ∈ univ.image g
    · exact mem_union_right _ (mem_filter.mpr ⟨hvg, hvM⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hvM, fun h ↦ (mem_union.mp h).elim hvU hvg⟩)
  have hle_sum : (#(W_main (c j_idx) \ Used) : ℝ) ≤
      (#(W_main (c j_idx) \ (Used ∪ univ.image g)) : ℝ) +
        (#((univ : Finset (Fin (len + 1))).filter fun t ↦ c t.val = c j_idx) : ℝ) := by
    exact_mod_cast ((card_le_card hunion).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left himg_le _)
  linarith

private lemma choose_good_in_cands {V : Type*}
    (D : Digraph V) [DecidableRel D.Adj] {ε d : ℝ} {m : ℕ}
    (hε : 0 < ε) (hm_pos : 0 < m) {A B Cands NextSet : Finset V} {b : Bool}
    (hAcard : #A = m) (hU : if b then D.IsDirUniform ε A B else D.IsDirUniform ε B A)
    (hd : if b then d ≤ D.dirPairDensity A B else d ≤ D.dirPairDensity B A)
    (hCA : Cands ⊆ A) (hNB : NextSet ⊆ B) (hBcard : #B = m)
    (hC_lb : (m : ℝ) * ε < (#Cands : ℝ)) (hN_lb : (m : ℝ) * ε ≤ (#NextSet : ℝ)) :
    ∃ z ∈ Cands, (d - ε) * (#NextSet : ℝ) ≤
      (#(NextSet.filter fun w ↦ dirAdj D b z w) : ℝ) := by
  classical
  have hNpos : 0 < #NextSet :=
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hm_pos) hε) hN_lb)
  have hbad := card_filter_dirAdj_lt D (b := b) hε hU hd hNB (hBcard ▸ hN_lb) hNpos
    (hAcard ▸ hm_pos)
  rw [hAcard] at hbad
  let Bad := A.filter fun w ↦
    (#(NextSet.filter fun u ↦ dirAdj D b w u) : ℝ) < (d - ε) * (#NextSet : ℝ)
  have hdiff : 0 < #(Cands \ Bad) := by
    have h2 : #Bad < #Cands := Nat.cast_lt.mp (hbad.trans hC_lb)
    have := card_sdiff_add_card_inter Cands Bad
    have : #(Cands ∩ Bad) ≤ #Bad := card_le_card inter_subset_right
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hdiff
  rcases mem_sdiff.mp hz with ⟨hzC, hzB⟩
  exact ⟨z, hzC, by
    by_contra hlt; push Not at hlt; exact hzB (mem_filter.mpr ⟨hCA hzC, hlt⟩)⟩

private lemma exists_block_embedding {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {ε d δ : ℝ} {k m : ℕ}
    (hk3 : 3 ≤ k) (hε : 0 < ε) (hm_pos : 0 < m)
    (W W_res W_main W_good : ZMod k → Finset V) (hWcard : ∀ i, #(W i) = m)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWres_sub : ∀ i, W_res i ⊆ W i) (hWmain_eq : ∀ i, W_main i = W i \ W_res i)
    (hWreg : ∀ i, D.IsDirUniform ε (W i) (W (i + 1)) ∧
      d ≤ D.dirPairDensity (W i) (W (i + 1)))
    (hWgood_deg : ∀ i z, z ∈ W_good i →
      (d - ε) * (#(W_res (i + 1)) : ℝ) ≤
        (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) ∧
      (d - ε) * (#(W_res (i - 1)) : ℝ) ≤
        (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ))
    {len : ℕ} (hlen : 3 ≤ len) (dirs_b : Fin len → Bool) (r : ZMod k)
    (c : ℕ → ZMod k) (hc0 : c 0 = r)
    (hc_step : ∀ t (ht : t < len), c (t + 1) = c t + stepDelta (dirs_b ⟨t, ht⟩))
    (Used : Finset V)
    (hRes_used : ∀ j : ZMod k, (#(W_res j ∩ Used) : ℝ) ≤ (d / 4) * (#(W_res j) : ℝ))
    (hRes_d : ∀ j : ZMod k,
      (d / 2) * (#(W_res j) : ℝ) ≤ (d - ε) * (#(W_res j) : ℝ) - (d / 4) * (#(W_res j) : ℝ))
    (hRes_eps : ∀ j : ZMod k, (m : ℝ) * ε < (d / 2) * (#(W_res j) : ℝ))
    (hRes_two : 2 ≤ (d - ε) * ((d / 2) * (#(W_res (c (len - 1))) : ℝ)))
    (hMain_avail : ∀ j : ZMod k,
      (δ / 4) * (m : ℝ) + (#((univ : Finset (Fin (len + 1))).filter
        fun t ↦ c t.val = j) : ℝ) ≤ (#(W_main j \ Used) : ℝ))
    (hEps_main : (m : ℝ) * ε ≤ (δ / 4) * (m : ℝ))
    (hStep_main : (m : ℝ) * ε < (d - ε) * ((δ / 4) * (m : ℝ)))
    {x y : V} (hx_good : x ∈ W_good (c 0)) (hy_good : y ∈ W_good (c len))
    (hx_used : x ∈ Used) (hy_used : y ∈ Used) (hxy : x ≠ y) :
    ∃ f : (orientedPath len dirs_b).Copy D,
      f 0 = x ∧ f (Fin.last len) = y ∧
      (∀ t : Fin (len + 1), t ≠ 0 → t ≠ Fin.last len → f t ∉ Used) ∧
      (f ⟨1, by omega⟩ ∈ W_res (c 1)) ∧
      (f ⟨len - 1, by omega⟩ ∈ W_res (c (len - 1))) ∧
      (∀ t : Fin (len + 1), 2 ≤ t.val → t.val ≤ len - 2 → f t ∈ W_main (c t.val)) := by
  have hstep_ne : ∀ t (ht : t < len), c (t + 1) ≠ c t := fun t ht ↦ by
    rw [hc_step t ht]; exact add_stepDelta_ne hk3 _ _
  have hreg_dir : ∀ t (ht : t < len),
      (if dirs_b ⟨t, ht⟩ then D.IsDirUniform ε (W (c t)) (W (c (t + 1)))
        else D.IsDirUniform ε (W (c (t + 1))) (W (c t))) ∧
      (if dirs_b ⟨t, ht⟩ then d ≤ D.dirPairDensity (W (c t)) (W (c (t + 1)))
        else d ≤ D.dirPairDensity (W (c (t + 1))) (W (c t))) := fun t ht ↦ by
    cases hd : dirs_b ⟨t, ht⟩
    · have hci : c (t + 1) + 1 = c t := by rw [hc_step t ht, hd]; simp [stepDelta]
      have hr := hWreg (c (t + 1)); rw [hci] at hr; simpa [hd] using hr
    · have hci : c (t + 1) = c t + 1 := by rw [hc_step t ht, hd]; simp [stepDelta]
      rw [hci]; simpa [hd] using hWreg (c t)
  have hx_res_lb : (d / 2) * (#(W_res (c 1)) : ℝ) ≤
      (#((W_res (c 1) \ Used).filter fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w) : ℝ) := by
    have hdegx := hWgood_deg (c 0) x hx_good
    have hfull : (d - ε) * (#(W_res (c 1)) : ℝ) ≤
        (#((W_res (c 1)).filter fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w) : ℝ) := by
      cases hd : dirs_b ⟨0, by omega⟩
      · have hc1 : c 1 = c 0 - 1 := by rw [hc_step 0 (by omega), hd]; simp [stepDelta]; ring
        rw [hc1]; simpa [dirAdj, hd] using hdegx.2
      · have hc1 : c 1 = c 0 + 1 := by rw [hc_step 0 (by omega), hd]; simp [stepDelta]
        rw [hc1]; simpa [dirAdj, hd] using hdegx.1
    have hsub_u : ((W_res (c 1)).filter fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w) ⊆
        ((W_res (c 1) \ Used).filter fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w) ∪
          (W_res (c 1) ∩ Used) := fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨hwR, hwadj⟩; by_cases hwU : w ∈ Used
      · exact mem_union_right _ (mem_inter.mpr ⟨hwR, hwU⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwR, hwU⟩, hwadj⟩)
    have hle_u : (#((W_res (c 1)).filter
        fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w) : ℝ) ≤ _ :=
      Nat.cast_le.mpr ((card_le_card hsub_u).trans (card_union_le _ _))
    push_cast at hle_u; linarith [hRes_used (c 1), hRes_d (c 1)]
  let T₁ : Finset V :=
    (W_res (c (len - 1)) \ Used).filter fun w ↦ dirAdj D (dirs_b ⟨len - 1, by omega⟩) w y
  have hT₁_sub : T₁ ⊆ W_res (c (len - 1)) :=
    fun _ hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).1
  have hT₁_notUsed : ∀ w ∈ T₁, w ∉ Used :=
    fun _ hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).2
  have hT₁_adj_y : ∀ w ∈ T₁, dirAdj D (dirs_b ⟨len - 1, by omega⟩) w y :=
    fun _ hw ↦ (mem_filter.mp hw).2
  have hT₁_lb : (d / 2) * (#(W_res (c (len - 1))) : ℝ) ≤ (#T₁ : ℝ) := by
    have hdegy := hWgood_deg (c len) y hy_good
    have hfull : (d - ε) * (#(W_res (c (len - 1))) : ℝ) ≤
        (#((W_res (c (len - 1))).filter fun w ↦
          dirAdj D (dirs_b ⟨len - 1, by omega⟩) w y) : ℝ) := by
      have hsub : len - 1 + 1 = len := by omega
      cases hd : dirs_b ⟨len - 1, by omega⟩
      · have hc_eq : c (len - 1) = c len + 1 := by
          have := hc_step (len - 1) (by omega); rw [hsub, hd] at this
          simp only [stepDelta, Bool.false_eq_true, ↓reduceIte] at this; rw [this]; ring
        rw [hc_eq]; simpa [dirAdj, hd] using hdegy.1
      · have hc_eq : c (len - 1) = c len - 1 := by
          have := hc_step (len - 1) (by omega); rw [hsub, hd] at this
          simp only [stepDelta, ↓reduceIte] at this; rw [this]; ring
        rw [hc_eq]; simpa [dirAdj, hd] using hdegy.2
    have hsub_u : ((W_res (c (len - 1))).filter fun w ↦
          dirAdj D (dirs_b ⟨len - 1, by omega⟩) w y) ⊆
        T₁ ∪ (W_res (c (len - 1)) ∩ Used) := fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨hwR, hwadj⟩; by_cases hwU : w ∈ Used
      · exact mem_union_right _ (mem_inter.mpr ⟨hwR, hwU⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwR, hwU⟩, hwadj⟩)
    have hle_u : (#((W_res (c (len - 1))).filter fun w ↦
          dirAdj D (dirs_b ⟨len - 1, by omega⟩) w y) : ℝ) ≤ _ :=
      Nat.cast_le.mpr ((card_le_card hsub_u).trans (card_union_le _ _))
    push_cast at hle_u; linarith [hRes_used (c (len - 1)), hRes_d (c (len - 1))]
  have hT₁_size : (m : ℝ) * ε ≤ (#T₁ : ℝ) := (hRes_eps _).le.trans hT₁_lb
  have hd_eps_nn : 0 ≤ d - ε := by
    have hmε : 0 < (m : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hm_pos) hε
    have hpos_d4 : 0 ≤ (δ / 4) * (m : ℝ) := le_trans hmε.le hEps_main
    by_contra hneg; push Not at hneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hpos_d4, hStep_main]
  have hT₁_two : 2 ≤ (d - ε) * (#T₁ : ℝ) :=
    hRes_two.trans (mul_le_mul_of_nonneg_left hT₁_lb hd_eps_nn)
  have hprefix : ∀ (k_step : ℕ) (hk1 : 1 ≤ k_step) (hkle : k_step ≤ len - 2),
      ∃ g : Fin k_step → V,
        (∀ t : Fin k_step, g t ∉ Used) ∧ (g ⟨0, hk1⟩ ∈ W_res (c 1)) ∧
        (∀ t : Fin k_step, 1 ≤ t.val → g t ∈ W_main (c (t.val + 1))) ∧
        Function.Injective g ∧ dirAdj D (dirs_b ⟨0, by omega⟩) x (g ⟨0, hk1⟩) ∧
        (∀ i : Fin (k_step - 1), dirAdj D (dirs_b ⟨i.val + 1, by omega⟩)
          (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) ∧
        (let nextSet : Finset V :=
          if k_step < len - 2 then W_main (c (k_step + 1)) \ (Used ∪ univ.image g) else T₁
        (m : ℝ) * ε ≤ (#nextSet : ℝ) ∧
        (d - ε) * (#nextSet : ℝ) ≤
          (#(nextSet.filter fun w ↦
            dirAdj D (dirs_b ⟨k_step, by omega⟩) (g ⟨k_step - 1, by omega⟩) w) : ℝ)) := by
    intro k_step hk1 hkle
    induction k_step with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0
        let nextSet : Finset V := if 1 < len - 2 then W_main (c 2) \ Used else T₁
        have hnext_sub : nextSet ⊆ W (c 2) := by
          dsimp only [nextSet]; split_ifs
          · rw [hWmain_eq]; exact sdiff_subset.trans sdiff_subset
          · rw [show (2 : ℕ) = len - 1 by omega]; exact hT₁_sub.trans (hWres_sub _)
        have hnext_avail : (m : ℝ) * ε ≤ (#nextSet : ℝ) := by
          dsimp only [nextSet]; split_ifs
          · have := hMain_avail (c 2)
            have : (0 : ℝ) ≤ (#((univ : Finset (Fin (len + 1))).filter
                fun t ↦ c t.val = c 2) : ℝ) := Nat.cast_nonneg _
            linarith
          · exact hT₁_size
        let Cands := (W_res (c 1) \ Used).filter fun w ↦ dirAdj D (dirs_b ⟨0, by omega⟩) x w
        obtain ⟨z₁, hz₁C, hz₁_good⟩ := choose_good_in_cands D hε hm_pos (hWcard (c 1))
          (hreg_dir 1 (by omega)).1 (hreg_dir 1 (by omega)).2
          (fun _ hw ↦ hWres_sub _ (mem_sdiff.mp (mem_filter.mp hw).1).1)
          hnext_sub (hWcard (c 2)) ((hRes_eps (c 1)).trans_le hx_res_lb) hnext_avail
        rcases mem_filter.mp hz₁C with ⟨hz₁RU, hz₁_adj⟩
        rcases mem_sdiff.mp hz₁RU with ⟨hz₁R, hz₁U⟩
        have hz₁W : z₁ ∈ W (c 1) := hWres_sub (c 1) hz₁R
        refine ⟨fun _ ↦ z₁, fun _ ↦ hz₁U, hz₁R, fun t ht ↦ by omega,
          fun a b _ ↦ Fin.ext (by omega), hz₁_adj, fun i ↦ Fin.elim0 i, ?_⟩
        dsimp only
        have hns_eq : (if 1 < len - 2 then
            W_main (c 2) \ (Used ∪ univ.image (fun _ : Fin 1 ↦ z₁)) else T₁) = nextSet := by
          dsimp only [nextSet]; split_ifs with hlt
          · ext w; simp only [mem_sdiff, mem_union, mem_image, mem_univ, true_and, exists_const,
              not_or]
            refine ⟨fun ⟨hwM, hwU, _⟩ ↦ ⟨hwM, hwU⟩,
              fun ⟨hwM, hwU⟩ ↦ ⟨hwM, hwU, fun hwz ↦ ?_⟩⟩
            have hwW2 : w ∈ W (c 2) := by rw [hWmain_eq] at hwM; exact (mem_sdiff.mp hwM).1
            exact disjoint_left.mp (hWdisj (c 2) (c 1) (hstep_ne 1 (by omega)))
              hwW2 (hwz ▸ hz₁W)
          · rfl
        rw [hns_eq]; exact ⟨hnext_avail, hz₁_good⟩
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        obtain ⟨g, hg_U, hg_res, hg_main, hg_inj, hg_x, hg_adj, hg_next⟩ := ih hs1 (by omega)
        have hslt : s < len - 2 := by omega
        simp only [hslt, ↓reduceIte] at hg_next
        set PrevNext : Finset V := W_main (c (s + 1)) \ (Used ∪ univ.image g)
        set Cands := PrevNext.filter fun w ↦
          dirAdj D (dirs_b ⟨s, by omega⟩) (g ⟨s - 1, by omega⟩) w
        have hCands_lb : (m : ℝ) * ε < (#Cands : ℝ) :=
          lt_of_lt_of_le (lt_of_lt_of_le hStep_main (mul_le_mul_of_nonneg_left
            (main_avail_after_image W W_res W_main hWdisj hWres_sub hWmain_eq c Used
              hMain_avail g hs1 (by omega) hg_res hg_main (s + 1)) hd_eps_nn)) hg_next.2
        let NextSet : Finset V :=
          if s + 1 < len - 2 then W_main (c (s + 2)) \ (Used ∪ univ.image g) else T₁
        have hNext_sub : NextSet ⊆ W (c (s + 2)) := by
          dsimp only [NextSet]; split_ifs
          · rw [hWmain_eq]; exact sdiff_subset.trans sdiff_subset
          · rw [show s + 2 = len - 1 by omega]; exact hT₁_sub.trans (hWres_sub _)
        have hNext_avail : (m : ℝ) * ε ≤ (#NextSet : ℝ) := by
          dsimp only [NextSet]; split_ifs
          · exact hEps_main.trans (main_avail_after_image W W_res W_main hWdisj hWres_sub
              hWmain_eq c Used hMain_avail g hs1 (by omega) hg_res hg_main (s + 2))
          · exact hT₁_size
        obtain ⟨z_new, hzC, hz_good⟩ := choose_good_in_cands D hε hm_pos (hWcard (c (s + 1)))
          (hreg_dir (s + 1) (by omega)).1 (hreg_dir (s + 1) (by omega)).2
          (fun _ hw ↦ by
            have := (mem_sdiff.mp (mem_filter.mp hw).1).1; rw [hWmain_eq] at this
            exact (mem_sdiff.mp this).1)
          hNext_sub (hWcard (c (s + 2))) hCands_lb hNext_avail
        rcases mem_filter.mp hzC with ⟨hzP, hz_adj⟩
        rcases mem_sdiff.mp hzP with ⟨hzM, hzUG⟩
        rw [mem_union, not_or] at hzUG
        have hzW : z_new ∈ W (c (s + 1)) := by
          rw [hWmain_eq] at hzM; exact (mem_sdiff.mp hzM).1
        refine ⟨Fin.snoc g z_new,
          Fin.lastCases (by simp [hzUG.1]) (fun i ↦ by simp [hg_U i]), ?_,
          fun t ht1 ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
        · rw [show (⟨0, by omega⟩ : Fin (s + 1)) = (⟨0, hs1⟩ : Fin s).castSucc from
            Fin.ext rfl, Fin.snoc_castSucc]; exact hg_res
        · revert ht1; refine Fin.lastCases (fun _ ↦ by simpa using hzM) (fun i hi ↦ ?_) t
          rw [Fin.snoc_castSucc]; exact hg_main i hi
        · revert hij; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _; rfl
          · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact False.elim (hzUG.2 (heq ▸ mem_image_of_mem _ (mem_univ j')))
          · intro heq; simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact False.elim (hzUG.2 (heq.symm ▸ mem_image_of_mem _ (mem_univ i')))
          · intro heq; simp only [Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hg_inj heq)
        · rw [show (⟨0, by omega⟩ : Fin (s + 1)) = (⟨0, hs1⟩ : Fin s).castSucc from
            Fin.ext rfl, Fin.snoc_castSucc]; exact hg_x
        · by_cases hil : i.val = s - 1
          · rw [show (⟨i.val, by omega⟩ : Fin (s + 1)) =
                (⟨s - 1, by omega⟩ : Fin s).castSucc from Fin.ext (by simp [hil]),
              show (⟨i.val + 1, by omega⟩ : Fin (s + 1)) = Fin.last s from
                Fin.ext (by simp [hil]; omega), Fin.snoc_castSucc, Fin.snoc_last]
            rwa [show (⟨i.val + 1, by omega⟩ : Fin len) = ⟨s, by omega⟩ from
              Fin.ext (by simp [hil]; omega)]
          · rw [show (⟨i.val, by omega⟩ : Fin (s + 1)) =
                (⟨i.val, by omega⟩ : Fin s).castSucc from Fin.ext rfl,
              show (⟨i.val + 1, by omega⟩ : Fin (s + 1)) =
                (⟨i.val + 1, by omega⟩ : Fin s).castSucc from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hg_adj ⟨i.val, by omega⟩
        · dsimp only
          have hns_eq : (if s + 1 < len - 2 then
              W_main (c (s + 2)) \ (Used ∪ univ.image (Fin.snoc g z_new)) else T₁) =
              NextSet := by
            dsimp only [NextSet]; split_ifs with hlt2
            · ext w; simp only [mem_sdiff, mem_union, mem_image, mem_univ, true_and, not_or,
                not_exists]
              refine ⟨fun ⟨hwM, hwU, hwg⟩ ↦ ⟨hwM, hwU, fun t ht ↦ hwg t.castSucc
                (by simpa using ht)⟩, fun ⟨hwM, hwU, hwg⟩ ↦ ⟨hwM, hwU, fun t ↦ ?_⟩⟩
              refine Fin.lastCases ?_ (fun i ↦ ?_) t
              · rw [Fin.snoc_last]; intro hwz
                have hwW : w ∈ W (c (s + 2)) := by
                  rw [hWmain_eq] at hwM; exact (mem_sdiff.mp hwM).1
                exact disjoint_left.mp (hWdisj (c (s + 2)) (c (s + 1)) (hstep_ne (s + 1)
                  (by omega))) hwW (hwz ▸ hzW)
              · rw [Fin.snoc_castSucc]; exact hwg i
            · rfl
          rw [hns_eq, show (⟨s + 1 - 1, by omega⟩ : Fin (s + 1)) = Fin.last s from
            Fin.ext (by simp), Fin.snoc_last]
          exact ⟨hNext_avail, hz_good⟩
  obtain ⟨g, hg_U, hg_res, hg_main, hg_inj, hg_x, hg_adj, hg_next⟩ :=
    hprefix (len - 2) (by omega) le_rfl
  simp only [show ¬ len - 2 < len - 2 from lt_irrefl _, ↓reduceIte] at hg_next
  let T₁_filt := T₁.filter fun w ↦
    dirAdj D (dirs_b ⟨len - 2, by omega⟩) (g ⟨len - 2 - 1, by omega⟩) w
  have hT₁_er : 0 < #(T₁_filt.erase (g ⟨0, by omega⟩)) := by
    have : 2 ≤ #T₁_filt := Nat.cast_le.mp (hT₁_two.trans hg_next.2)
    by_cases hm : g ⟨0, by omega⟩ ∈ T₁_filt
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨z_last, hz_last⟩ := card_pos.mp hT₁_er
  rcases mem_erase.mp hz_last with ⟨hz_ne_0, hz_filt⟩
  rcases mem_filter.mp hz_filt with ⟨hz_T₁, hz_adj_last⟩
  have hz_last_ne_g : ∀ i : Fin (len - 2), z_last ≠ g i := fun i heq ↦ by
    by_cases hi0 : i.val = 0
    · exact hz_ne_0 (heq.trans (congrArg g (Fin.ext hi0)))
    · have hgM := hg_main i (by omega); rw [hWmain_eq] at hgM
      have hzR : z_last ∈ W_res (c (len - 1)) := hT₁_sub hz_T₁
      by_cases hc_eq : c (i.val + 1) = c (len - 1)
      · rw [hc_eq, ← heq] at hgM; exact (mem_sdiff.mp hgM).2 hzR
      · exact disjoint_left.mp (hWdisj _ _ hc_eq) (heq ▸ (mem_sdiff.mp hgM).1) (hWres_sub _ hzR)
  let f : Fin (len + 1) → V := fun t ↦
    if ht0 : t.val = 0 then x else if htl : t.val = len then y
    else if htl1 : t.val = len - 1 then z_last else g ⟨t.val - 1, by omega⟩
  have hf_0 : f 0 = x := rfl
  have hf_last : f (Fin.last len) = y := by dsimp [f]; simp [show len ≠ 0 by omega]
  have hf_last1 : f ⟨len - 1, by omega⟩ = z_last := by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hf_mid : ∀ {t : Fin (len + 1)} (ht0 : t.val ≠ 0) (htl : t.val ≠ len)
      (htl1 : t.val ≠ len - 1), f t = g ⟨t.val - 1, by omega⟩ := fun ht0 htl htl1 ↦ by
    dsimp [f]; simp [ht0, htl, htl1]
  have hf_notUsed : ∀ t : Fin (len + 1), t ≠ 0 → t ≠ Fin.last len → f t ∉ Used :=
    fun t ht0 htl ↦ by
      by_cases htl1 : t.val = len - 1
      · rw [show t = ⟨len - 1, by omega⟩ from Fin.ext htl1, hf_last1]
        exact hT₁_notUsed z_last hz_T₁
      · rw [hf_mid (fun h ↦ ht0 (Fin.ext h)) (fun h ↦ htl (Fin.ext (by simp [h]))) htl1]
        exact hg_U _
  have hf_0_only : ∀ t : Fin (len + 1), f t = x → t = 0 := fun t ht ↦ by
    by_contra hne; by_cases htl : t = Fin.last len
    · rw [htl, hf_last] at ht; exact hxy ht.symm
    · exact hf_notUsed t hne htl (ht.symm ▸ hx_used)
  have hf_last_only : ∀ t : Fin (len + 1), f t = y → t = Fin.last len := fun t ht ↦ by
    by_contra hne; by_cases ht0 : t = 0
    · rw [ht0, hf_0] at ht; exact hxy ht
    · exact hf_notUsed t ht0 hne (ht.symm ▸ hy_used)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_cases ha0 : a = 0; · exact ha0.trans (hf_0_only b (by rw [← hab, ha0, hf_0])).symm
    by_cases hb0 : b = 0; · exact (hf_0_only a (by rw [hab, hb0, hf_0])).trans hb0.symm
    by_cases hal : a = Fin.last len
    · exact hal.trans (hf_last_only b (by rw [← hab, hal, hf_last])).symm
    by_cases hbl : b = Fin.last len
    · exact (hf_last_only a (by rw [hab, hbl, hf_last])).trans hbl.symm
    have hvn :
        ∀ {z : Fin (len + 1)}, z ≠ 0 → z ≠ Fin.last len → z.val ≠ 0 ∧ z.val ≠ len :=
      fun h0 hl ↦ ⟨fun h ↦ h0 (Fin.ext h), fun h ↦ hl (Fin.ext (by simp [h]))⟩
    obtain ⟨ha0', hal'⟩ := hvn ha0 hal
    obtain ⟨hb0', hbl'⟩ := hvn hb0 hbl
    by_cases ha1 : a.val = len - 1 <;> by_cases hb1 : b.val = len - 1
    · exact Fin.ext (by omega)
    · rw [show a = ⟨len - 1, by omega⟩ from Fin.ext ha1, hf_last1, hf_mid hb0' hbl' hb1] at hab
      exact False.elim (hz_last_ne_g _ hab)
    · rw [hf_mid ha0' hal' ha1, show b = ⟨len - 1, by omega⟩ from Fin.ext hb1, hf_last1] at hab
      exact False.elim (hz_last_ne_g _ hab.symm)
    · rw [hf_mid ha0' hal' ha1, hf_mid hb0' hbl' hb1] at hab
      have := congrArg Fin.val (hg_inj hab); dsimp only at this; exact Fin.ext (by omega)
  have hf_adj : ∀ i : Fin len,
      if dirs_b i then D.Adj (f i.castSucc) (f i.succ)
      else D.Adj (f i.succ) (f i.castSucc) := fun i ↦ by
    change dirAdj D (dirs_b i) (f i.castSucc) (f i.succ)
    by_cases hi0 : i.val = 0
    · rw [show i.castSucc = 0 from Fin.ext hi0, hf_0,
        show i.succ = ⟨1, by omega⟩ from Fin.ext (by simp [hi0]),
        hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
        show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hg_x
    · by_cases hil : i.val = len - 1
      · rw [show i.castSucc = ⟨len - 1, by omega⟩ from Fin.ext hil, hf_last1,
          show i.succ = Fin.last len from Fin.ext (by simp [hil]; omega), hf_last,
          show i = ⟨len - 1, by omega⟩ from Fin.ext hil]; exact hT₁_adj_y z_last hz_T₁
      · by_cases hil2 : i.val = len - 2
        · rw [show i.castSucc = ⟨len - 2, by omega⟩ from Fin.ext hil2,
            show i.succ = ⟨len - 1, by omega⟩ from Fin.ext (by simp [hil2]; omega),
            hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hf_last1,
            congrArg dirs_b (show i = ⟨len - 2, by omega⟩ from Fin.ext hil2)]
          exact hz_adj_last
        · rw [hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
            hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have hadj := hg_adj ⟨i.val - 1, by omega⟩
          have hdir : dirs_b ⟨(⟨i.val - 1, by omega⟩ : Fin (len - 2 - 1)).val + 1,
              by omega⟩ = dirs_b i := congrArg dirs_b (Fin.ext (by dsimp; omega))
          rw [hdir] at hadj
          convert hadj using 2 <;> (first | rfl | exact Fin.ext (by dsimp; omega))
  refine ⟨copyOfOrientedPath f hf_inj hf_adj, hf_0, hf_last, hf_notUsed, ?_, ?_,
      fun t ht2 htl2 ↦ ?_⟩
  · change f ⟨1, by omega⟩ ∈ W_res (c 1)
    rw [hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; exact hg_res
  · change f ⟨len - 1, by omega⟩ ∈ W_res (c (len - 1))
    rw [hf_last1]; exact hT₁_sub hz_T₁
  · change f t ∈ W_main (c t.val)
    rw [hf_mid (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    have hgm := hg_main ⟨t.val - 1, by omega⟩ (by dsimp; omega)
    rwa [show (⟨t.val - 1, by omega⟩ : Fin (len - 2)).val + 1 = t.val by dsimp; omega] at hgm

end ReservoirAndGreedy

/-! ### Section 3: Connectors, Block Assembly, and Gluing Along Regular Hamilton Cycles -/

section Assembly

/-- **Endpoint selection in landing sets**: chooses `2 * s` distinct vertices in the good sets
`W_good (target i)` avoiding `{u, v}`. -/
theorem exists_good_endpoints {V : Type*} {k : ℕ}
    (W_good : ZMod k → Finset V) {u v : V} (huv : u ≠ v)
    (s : ℕ) (target : ℕ → ZMod k)
    (hgood_sz : ∀ j : ZMod k, 2 * s + 3 ≤ #(W_good j)) :
    ∃ p : Fin (2 * s + 2) → V,
      Function.Injective p ∧ p 0 = u ∧ p (Fin.last (2 * s + 1)) = v ∧
      ∀ i : Fin (2 * s), p ⟨i.val + 1, by omega⟩ ∈ W_good (target i.val) := by
  classical
  have hmid : ∀ t : ℕ, t ≤ 2 * s → ∃ q : Fin t → V,
      Function.Injective q ∧ (∀ i : Fin t, q i ≠ u ∧ q i ≠ v) ∧
      ∀ i : Fin t, q i ∈ W_good (target i.val) := by
    intro t ht; induction t with
    | zero => exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
    | succ t ih =>
      obtain ⟨q, hq_inj, hq_uv, hq_good⟩ := ih (by omega)
      let Used_t : Finset V := {u, v} ∪ univ.image q
      have hcard_Used : #Used_t ≤ 2 + t :=
        (card_union_le _ _).trans (Nat.add_le_add card_le_two ((card_image_le).trans (by simp)))
      have hdiff : 0 < #(W_good (target t) \ Used_t) := by
        have := hgood_sz (target t)
        have := card_sdiff_add_card_inter (W_good (target t)) Used_t
        have : #(W_good (target t) ∩ Used_t) ≤ #Used_t := card_le_card inter_subset_right
        omega
      obtain ⟨w, hw⟩ := card_pos.mp hdiff
      rcases mem_sdiff.mp hw with ⟨hw_good, hw_notUsed⟩
      simp only [Used_t, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and,
        not_or, not_exists] at hw_notUsed
      refine ⟨Fin.snoc q w, fun a b hab ↦ ?_,
        Fin.lastCases (by simp [hw_notUsed.1]) (fun i' ↦ by simpa using hq_uv i'),
        Fin.lastCases (by simpa using hw_good) (fun i' ↦ by simpa using hq_good i')⟩
      revert hab; refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
        refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · intro _; rfl
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact False.elim (hw_notUsed.2 b' h.symm)
      · intro h; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
        exact False.elim (hw_notUsed.2 a' h)
      · intro h; simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hq_inj h)
  obtain ⟨q, hq_inj, hq_uv, hq_good⟩ := hmid (2 * s) le_rfl
  let p : Fin (2 * s + 2) → V := fun i ↦
    if h0 : i.val = 0 then u else if hl : i.val = 2 * s + 1 then v else q ⟨i.val - 1, by omega⟩
  have hp0 : p 0 = u := rfl
  have hpl : p (Fin.last (2 * s + 1)) = v := by dsimp [p]; simp
  have hpm : ∀ {i : Fin (2 * s + 2)} (h0 : i.val ≠ 0) (hl : i.val ≠ 2 * s + 1),
      p i = q ⟨i.val - 1, by omega⟩ := fun h0 hl ↦ by dsimp [p]; simp [h0, hl]
  have hp0_only : ∀ a, p a = u → a = 0 := fun a ha ↦ by
    by_contra hne; by_cases hal : a = Fin.last (2 * s + 1)
    · rw [hal, hpl] at ha; exact huv ha.symm
    · rw [hpm (Fin.val_ne_of_ne hne) (by simpa using Fin.val_ne_of_ne hal)] at ha
      exact (hq_uv _).1 ha
  have hpl_only : ∀ a, p a = v → a = Fin.last (2 * s + 1) := fun a ha ↦ by
    by_contra hne; by_cases ha0 : a = 0
    · rw [ha0, hp0] at ha; exact huv ha
    · rw [hpm (Fin.val_ne_of_ne ha0) (by simpa using Fin.val_ne_of_ne hne)] at ha
      exact (hq_uv _).2 ha
  refine ⟨p, fun a b hab ↦ ?_, hp0, hpl, fun i ↦ by
      rw [hpm (by dsimp; omega) (by dsimp; omega)]; exact hq_good ⟨i.val, i.isLt⟩⟩
  by_cases ha0 : a = 0; · exact ha0.trans (hp0_only b (by rw [← hab, ha0, hp0])).symm
  by_cases hb0 : b = 0; · exact (hp0_only a (by rw [hab, hb0, hp0])).trans hb0.symm
  by_cases hal : a = Fin.last (2 * s + 1)
  · exact hal.trans (hpl_only b (by rw [← hab, hal, hpl])).symm
  by_cases hbl : b = Fin.last (2 * s + 1)
  · exact (hpl_only a (by rw [hab, hbl, hpl])).trans hbl.symm
  have ha0' : a.val ≠ 0 := Fin.val_ne_of_ne ha0
  have hb0' : b.val ≠ 0 := Fin.val_ne_of_ne hb0
  rw [hpm ha0' (by simpa using Fin.val_ne_of_ne hal),
    hpm hb0' (by simpa using Fin.val_ne_of_ne hbl)] at hab
  exact Fin.ext (by have := congrArg Fin.val (hq_inj hab); dsimp only at this; omega)

/-- **Pre-embedding of all `s + 1` connectors**: sequentially embeds pairwise vertex-disjoint
oriented paths of length `L_conn` connecting `p (2 * i)` to `p (2 * i + 1)`. -/
theorem exists_all_connectors {V : Type*} [Fintype V]
    {D : Digraph V} {ν τ η : ℝ} (hD : D.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {s L_conn : ℕ} (hk_low : Nat.ceil (2 / ν ^ 3) ≤ L_conn)
    (hk_high : (L_conn : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (hF_nu : ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) ≤ (ν ^ 2 / 8) * (Fintype.card V : ℝ))
    (hFn :
      ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) + 3 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    (p : Fin (2 * s + 2) → V) (hp_inj : Function.Injective p)
    (connDirs : Fin (s + 1) → Fin L_conn → Bool) :
    ∃ conns : ∀ i : Fin (s + 1), (orientedPath L_conn (connDirs i)).Copy D,
      (∀ i : Fin (s + 1), conns i 0 = p ⟨2 * i.val, by omega⟩ ∧
        conns i (Fin.last L_conn) = p ⟨2 * i.val + 1, by omega⟩) ∧
      (∀ i₁ i₂ : Fin (s + 1), i₁ ≠ i₂ → ∀ a b, conns i₁ a ≠ conns i₂ b) ∧
      (∀ (i : Fin (s + 1)) (a : Fin (L_conn + 1)) (j : Fin (2 * s + 2)),
        conns i a = p j →
          (j.val = 2 * i.val ∧ a = 0) ∨ (j.val = 2 * i.val + 1 ∧ a = Fin.last L_conn)) := by
  classical
  have hrec : ∀ t : ℕ, (ht : t ≤ s + 1) →
      ∃ conns : ∀ i : Fin t, (orientedPath L_conn (connDirs ⟨i.val, by omega⟩)).Copy D,
        (∀ i : Fin t, conns i 0 = p ⟨2 * i.val, by omega⟩ ∧
          conns i (Fin.last L_conn) = p ⟨2 * i.val + 1, by omega⟩) ∧
        (∀ i₁ i₂ : Fin t, i₁ ≠ i₂ → ∀ a b, conns i₁ a ≠ conns i₂ b) ∧
        (∀ (i : Fin t) (a : Fin (L_conn + 1)) (j : Fin (2 * s + 2)),
          conns i a = p j →
            (j.val = 2 * i.val ∧ a = 0) ∨ (j.val = 2 * i.val + 1 ∧ a = Fin.last L_conn)) := by
    intro t ht; induction t with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
    | succ t ih =>
      obtain ⟨conns, h_end, h_disj, h_ep⟩ := ih (by omega)
      let F_t : Finset V := (univ.biUnion fun i : Fin t ↦ univ.image (conns i)) ∪
        ((univ.filter fun j : Fin (2 * s + 2) ↦ j.val ≠ 2 * t ∧ j.val ≠ 2 * t + 1).image p)
      have hFt_card : (#F_t : ℝ) ≤ ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) := by
        have h2 : #(univ.biUnion fun i : Fin t ↦ univ.image (conns i)) ≤ t * (L_conn + 1) := by
          calc #(univ.biUnion fun i : Fin t ↦ univ.image (conns i))
              ≤ ∑ _i : Fin t, (L_conn + 1) :=
                card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le.trans (by simp))
            _ = t * (L_conn + 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        have h3 : #((univ.filter fun j : Fin (2 * s + 2) ↦
            j.val ≠ 2 * t ∧ j.val ≠ 2 * t + 1).image p) ≤ 2 * s + 2 :=
          card_image_le.trans ((card_filter_le _ _).trans_eq (by simp))
        have h1 := (card_union_le _ _).trans (Nat.add_le_add h2 h3)
        exact_mod_cast h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
      have hp_notF : ∀ d (hd : d ≤ 1), p ⟨2 * t + d, by omega⟩ ∉ F_t := fun d hd ↦ by
        simp only [F_t, mem_union, mem_biUnion, mem_image, mem_univ, true_and, mem_filter,
          not_or, not_exists, not_and]
        refine ⟨fun i a ha ↦ ?_, fun j hj heq ↦ by
          have := congrArg Fin.val (hp_inj heq); dsimp only at this; omega⟩
        rcases h_ep i a ⟨2 * t + d, by omega⟩ (ha.trans (congrArg p (Fin.ext rfl))) with
          ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; omega)
      have hp_ne : p ⟨2 * t, by omega⟩ ≠ p ⟨2 * t + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
      obtain ⟨f_raw, hf_inj, hf_avoid, hf_0, hf_last, hf_adj⟩ :=
        exists_orientedPath_between_avoiding_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη
          hντη h4τ (hFt_card.trans hF_nu) (by linarith) (hp_notF 0 (by omega))
          (hp_notF 1 le_rfl) hp_ne hk_low hk_high (connDirs ⟨t, by omega⟩)
      let f_new : (orientedPath L_conn (connDirs ⟨t, by omega⟩)).Copy D :=
        copyOfOrientedPath f_raw hf_inj hf_adj
      let conns' : ∀ i : Fin (t + 1),
          (orientedPath L_conn (connDirs ⟨i.val, by omega⟩)).Copy D := fun i ↦
        if hi : i.val < t then recastCopy rfl (fun _ ↦ rfl) (conns ⟨i.val, hi⟩)
        else recastCopy rfl (fun _ ↦ congrArg (connDirs · _) (Fin.ext (by dsimp; omega))) f_new
      have hconns'_lt : ∀ (i : Fin (t + 1)) (hi : i.val < t) a,
          conns' i a = conns ⟨i.val, hi⟩ a := fun i hi a ↦ by dsimp only [conns']; simp [hi]
      have hconns'_eq : ∀ (i : Fin (t + 1)) (hi : ¬ i.val < t) a,
          conns' i a = f_new a := fun i hi a ↦ by dsimp only [conns']; simp [hi]
      refine ⟨conns', fun i ↦ ?_, fun i₁ i₂ hne a b ↦ ?_, fun i a j heq ↦ ?_⟩
      · by_cases hi : i.val < t
        · rw [hconns'_lt i hi, hconns'_lt i hi]; exact h_end ⟨i.val, hi⟩
        · rw [hconns'_eq i hi, hconns'_eq i hi]
          exact ⟨hf_0.trans (congrArg p (Fin.ext (by dsimp; omega))),
            hf_last.trans (congrArg p (Fin.ext (by dsimp; omega)))⟩
      · by_cases h1 : i₁.val < t <;> by_cases h2 : i₂.val < t
        · rw [hconns'_lt i₁ h1, hconns'_lt i₂ h2]
          exact h_disj ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩
            (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))) a b
        · rw [hconns'_lt i₁ h1, hconns'_eq i₂ h2]; intro heq; apply hf_avoid b
          rw [show f_raw b = (conns ⟨i₁.val, h1⟩) a from heq.symm]
          exact mem_union_left _
            (mem_biUnion.mpr ⟨_, mem_univ _, mem_image_of_mem _ (mem_univ a)⟩)
        · rw [hconns'_eq i₁ h1, hconns'_lt i₂ h2]; intro heq; apply hf_avoid a
          rw [show f_raw a = (conns ⟨i₂.val, h2⟩) b from heq]
          exact mem_union_left _
            (mem_biUnion.mpr ⟨_, mem_univ _, mem_image_of_mem _ (mem_univ b)⟩)
        · exact absurd (Fin.ext (by omega : i₁.val = i₂.val)) hne
      · by_cases hi : i.val < t
        · rw [hconns'_lt i hi] at heq; exact h_ep ⟨i.val, hi⟩ a j heq
        · rw [hconns'_eq i hi] at heq
          have hj_cases : j.val = 2 * t ∨ j.val = 2 * t + 1 := by
            by_contra hj_neither; push Not at hj_neither; apply hf_avoid a
            rw [show f_raw a = p j from heq]
            exact mem_union_right _
              (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj_neither⟩, rfl⟩)
          rcases hj_cases with hj0 | hj1
          · left; refine ⟨by omega, hf_inj ?_⟩
            rw [hf_0]; exact heq.trans (congrArg p (Fin.ext (by simp [hj0])))
          · right; refine ⟨by omega, hf_inj ?_⟩
            rw [hf_last]; exact heq.trans (congrArg p (Fin.ext (by simp [hj1])))
  exact hrec (s + 1) le_rfl

private def castCopyAt {V : Type*} {D : Digraph V} {lenFn : ℕ → ℕ}
    {dirFn : ∀ n, Fin (lenFn n) → Bool} {m n : ℕ} (h : m = n)
    (f : (orientedPath (lenFn m) (dirFn m)).Copy D) :
    (orientedPath (lenFn n) (dirFn n)).Copy D := by subst h; exact f

private lemma castCopyAt_apply {V : Type*} {D : Digraph V} {lenFn : ℕ → ℕ}
    {dirFn : ∀ n, Fin (lenFn n) → Bool} {m n : ℕ} (h : m = n)
    (f : (orientedPath (lenFn m) (dirFn m)).Copy D) (x : Fin (lenFn n + 1)) :
    castCopyAt h f x = f (x.cast (congrArg (· + 1) (congrArg lenFn h.symm))) := by
  subst h; rfl

/-- **Sequential greedy embedding of all `s` blocks**: embeds all `s` interior blocks along the
`L²`-balanced shifted walks, disjoint from `UsedConn` and pairwise interior-disjoint. -/
theorem exists_all_blocks {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {ε d δ : ℝ} {k m s L_conn : ℕ}
    (hk3 : 3 ≤ k) (hε : 0 < ε) (hm_pos : 0 < m)
    (W W_res W_main W_good : ZMod k → Finset V) (hWcard : ∀ i, #(W i) = m)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWres_sub : ∀ i, W_res i ⊆ W i)
    (hWres_card : ∀ i, #(W_res i) = Nat.floor ((δ / 8) * (m : ℝ)))
    (hWmain_eq : ∀ i, W_main i = W i \ W_res i)
    (hWreg : ∀ i, D.IsDirUniform ε (W i) (W (i + 1)) ∧
      d ≤ D.dirPairDensity (W i) (W (i + 1)))
    (hWgood_deg : ∀ i z, z ∈ W_good i →
      (d - ε) * (#(W_res (i + 1)) : ℝ) ≤
        (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) ∧
      (d - ε) * (#(W_res (i - 1)) : ℝ) ≤
        (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ))
    (lens_nat : ℕ → ℕ) (blockDirs_nat : (q : ℕ) → Fin (lens_nat q) → Bool)
    (hlens : ∀ b : ℕ, b < s → 3 ≤ lens_nat b)
    (r : Fin s → ZMod k) (walk : Fin s → ℕ → ZMod k)
    (hwalk_0 : ∀ b : Fin s, walk b 0 = 0)
    (hwalk_step : ∀ (b : Fin s) (t' : ℕ) (ht' : t' < lens_nat b.val),
      walk b (t' + 1) = walk b t' + stepDelta (blockDirs_nat b.val ⟨t', ht'⟩))
    (hu_bound : ∀ j : ZMod k,
      ((∑ b : Fin s, usageVec (walk b) (lens_nat b.val) (r b) j : ℕ) : ℝ) ≤
        (1 - δ / 2) * (m : ℝ))
    (p : Fin (2 * s + 2) → V) (hp_inj : Function.Injective p)
    (hp_good : ∀ i : Fin (2 * s), p ⟨i.val + 1, by omega⟩ ∈ W_good (
      if h : i.val / 2 < s then
        if i.val % 2 = 0 then r ⟨i.val / 2, h⟩ + walk ⟨i.val / 2, h⟩ 0
        else r ⟨i.val / 2, h⟩ + walk ⟨i.val / 2, h⟩ (lens_nat (i.val / 2))
      else 0))
    (UsedConn : Finset V) (hUsedConn_card : #UsedConn ≤ (s + 1) * (L_conn + 1))
    (hp_in_UsedConn : ∀ j : Fin (2 * s + 2), p j ∈ UsedConn)
    (hr_ub : (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ) ≤ (δ / 8) * (m : ℝ))
    (hCres_bound : ((s + 1) * (L_conn + 1) + 2 * s : ℝ) ≤
      (d / 4) * (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ))
    (hRes_d : ∀ j : ZMod k,
      (d / 2) * (#(W_res j) : ℝ) ≤ (d - ε) * (#(W_res j) : ℝ) - (d / 4) * (#(W_res j) : ℝ))
    (hRes_eps : ∀ j : ZMod k, (m : ℝ) * ε < (d / 2) * (#(W_res j) : ℝ))
    (hRes_two : ∀ j : ZMod k, 2 ≤ (d - ε) * ((d / 2) * (#(W_res j) : ℝ)))
    (hEps_main : (m : ℝ) * ε ≤ (δ / 4) * (m : ℝ))
    (hStep_main : (m : ℝ) * ε < (d - ε) * ((δ / 4) * (m : ℝ)))
    (hd_one : d ≤ 1 / 2) :
    ∃ blks : ∀ q : Fin s, (orientedPath (lens_nat q.val) (blockDirs_nat q.val)).Copy D,
      (∀ q : Fin s, blks q 0 = p ⟨2 * q.val + 1, by omega⟩ ∧
        blks q (Fin.last (lens_nat q.val)) = p ⟨2 * q.val + 2, by omega⟩) ∧
      (∀ q : Fin s, ∀ a : Fin (lens_nat q.val + 1),
        a ≠ 0 → a ≠ Fin.last _ → blks q a ∉ UsedConn) ∧
      (∀ q₁ q₂ : Fin s, q₁ ≠ q₂ → ∀ a b, a ≠ 0 → a ≠ Fin.last _ →
        b ≠ 0 → b ≠ Fin.last _ → blks q₁ a ≠ blks q₂ b) := by
  let c_blk : Fin s → ℕ → ZMod k := fun b t ↦ r b + walk b t
  have hrec : ∀ t : ℕ, (ht : t ≤ s) →
      ∃ blks : ∀ q : Fin t, (orientedPath (lens_nat q.val) (blockDirs_nat q.val)).Copy D,
        (∀ q : Fin t, blks q 0 = p ⟨2 * q.val + 1, by omega⟩ ∧
          blks q (Fin.last (lens_nat q.val)) = p ⟨2 * q.val + 2, by omega⟩) ∧
        (∀ q : Fin t, ∀ a : Fin (lens_nat q.val + 1),
          a ≠ 0 → a ≠ Fin.last _ → blks q a ∉ UsedConn) ∧
        (∀ q₁ q₂ : Fin t, q₁ ≠ q₂ → ∀ a b, a ≠ 0 → a ≠ Fin.last _ →
          b ≠ 0 → b ≠ Fin.last _ → blks q₁ a ≠ blks q₂ b) ∧
        (∀ (q : Fin t) (hq : q.val < s),
          blks q ⟨1, by have := hlens q.val hq; omega⟩ ∈ W_res (c_blk ⟨q.val, hq⟩ 1) ∧
          blks q ⟨lens_nat q.val - 1, by have := hlens q.val hq; omega⟩ ∈
            W_res (c_blk ⟨q.val, hq⟩ (lens_nat q.val - 1))) ∧
        (∀ (q : Fin t) (hq : q.val < s) (a : Fin (lens_nat q.val + 1)),
          2 ≤ a.val → a.val ≤ lens_nat q.val - 2 →
            blks q a ∈ W_main (c_blk ⟨q.val, hq⟩ a.val)) := by
    intro t ht; induction t with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ t ih =>
      obtain ⟨blks, h_end, h_nconn, h_disj, h_res, h_main⟩ := ih (by omega)
      let b : Fin s := ⟨t, by omega⟩
      let Used_t : Finset V := UsedConn ∪ (univ.biUnion fun q : Fin t ↦ (univ.filter
        fun a : Fin (lens_nat q.val + 1) ↦ a ≠ 0 ∧ a ≠ Fin.last _).image (blks q))
      have hRes_used_t : ∀ j : ZMod k,
          (#(W_res j ∩ Used_t) : ℝ) ≤ (d / 4) * (#(W_res j) : ℝ) := by
        intro j
        have hsub : W_res j ∩ Used_t ⊆ UsedConn ∪ (univ.biUnion fun q : Fin t ↦
            ({blks q ⟨1, by have := hlens q.val (by omega); omega⟩,
              blks q ⟨lens_nat q.val - 1,
                by have := hlens q.val (by omega); omega⟩} : Finset V)) := by
          intro v hv; rcases mem_inter.mp hv with ⟨hvR, hvU⟩
          rcases mem_union.mp hvU with hvC | hvB
          · exact mem_union_left _ hvC
          · rcases mem_biUnion.mp hvB with ⟨q, _, hvq⟩
            rcases mem_image.mp hvq with ⟨a, ha_flt, rfl⟩
            rcases (mem_filter.mp ha_flt).2 with ⟨ha0, hal⟩
            have hq : q.val < s := lt_of_lt_of_le q.isLt (by omega)
            have hqlen := hlens q.val hq
            by_cases ha1 : a.val = 1
            · refine mem_union_right _ (mem_biUnion.mpr ⟨q, mem_univ _, ?_⟩)
              rw [show a = ⟨1, by omega⟩ from Fin.ext ha1]; exact mem_insert_self _ _
            · by_cases ha_last1 : a.val = lens_nat q.val - 1
              · refine mem_union_right _ (mem_biUnion.mpr ⟨q, mem_univ _, ?_⟩)
                rw [show a = ⟨lens_nat q.val - 1, by omega⟩ from Fin.ext ha_last1]
                exact mem_insert_of_mem (mem_singleton_self _)
              · exfalso
                have ha2 : 2 ≤ a.val := by have : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h); omega
                have hal2 : a.val ≤ lens_nat q.val - 2 := by
                  have : a.val ≠ lens_nat q.val := fun h ↦ hal (Fin.ext (by simp [h])); omega
                have hM := h_main q hq a ha2 hal2; rw [hWmain_eq] at hM
                by_cases hcj : c_blk ⟨q.val, hq⟩ a.val = j
                · rw [hcj] at hM; exact (mem_sdiff.mp hM).2 hvR
                · exact disjoint_left.mp (hWdisj _ j hcj) (mem_sdiff.mp hM).1 (hWres_sub j hvR)
        have hcard1 : #(W_res j ∩ Used_t) ≤ #UsedConn + 2 * t :=
          (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
            ((card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_le_two)).trans_eq
              (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])) _))
        have hcard_r : (#(W_res j ∩ Used_t) : ℝ) ≤
            ((s + 1) * (L_conn + 1) + 2 * s : ℝ) := by
          exact_mod_cast (by omega : #(W_res j ∩ Used_t) ≤ (s + 1) * (L_conn + 1) + 2 * s)
        rw [hWres_card j]; exact hcard_r.trans hCres_bound
      have hMain_avail_t : ∀ j : ZMod k, (δ / 4) * (m : ℝ) +
          (#((univ : Finset (Fin (lens_nat b.val + 1))).filter
            fun a ↦ c_blk b a.val = j) : ℝ) ≤ (#(W_main j \ Used_t) : ℝ) := by
        intro j
        have hsub_u : W_main j ∩ Used_t ⊆ UsedConn ∪ (univ.biUnion fun q : Fin t ↦
            ((univ : Finset (Fin (lens_nat q.val + 1))).filter
              fun a ↦ c_blk ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩ a.val = j).image
                (blks q)) := by
          intro v hv; rcases mem_inter.mp hv with ⟨hvM, hvU⟩
          rcases mem_union.mp hvU with hvC | hvB
          · exact mem_union_left _ hvC
          · rcases mem_biUnion.mp hvB with ⟨q, _, hvq⟩
            rcases mem_image.mp hvq with ⟨a, ha_flt, rfl⟩
            rcases (mem_filter.mp ha_flt).2 with ⟨ha0, hal⟩
            have hq : q.val < s := lt_of_lt_of_le q.isLt (by omega)
            have hqlen := hlens q.val hq
            rw [hWmain_eq] at hvM; rcases mem_sdiff.mp hvM with ⟨hvW, hvnotR⟩
            by_cases ha1 : a.val = 1
            · exfalso; have hr1 := (h_res q hq).1
              rw [show (⟨1, by omega⟩ : Fin (lens_nat q.val + 1)) = a from Fin.ext ha1.symm]
                at hr1
              by_cases hc1 : c_blk ⟨q.val, hq⟩ 1 = j
              · rw [hc1] at hr1; exact hvnotR hr1
              · exact disjoint_left.mp (hWdisj _ j hc1) (hWres_sub _ hr1) hvW
            · by_cases ha_last1 : a.val = lens_nat q.val - 1
              · exfalso; have hr2 := (h_res q hq).2
                rw [show (⟨lens_nat q.val - 1, by omega⟩ :
                    Fin (lens_nat q.val + 1)) = a from Fin.ext ha_last1.symm] at hr2
                by_cases hc2 : c_blk ⟨q.val, hq⟩ (lens_nat q.val - 1) = j
                · rw [hc2] at hr2; exact hvnotR hr2
                · exact disjoint_left.mp (hWdisj _ j hc2) (hWres_sub _ hr2) hvW
              · have ha2 : 2 ≤ a.val := by have : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h); omega
                have hal2 : a.val ≤ lens_nat q.val - 2 := by
                  have : a.val ≠ lens_nat q.val := fun h ↦ hal (Fin.ext (by simp [h])); omega
                have hM := h_main q hq a ha2 hal2; rw [hWmain_eq] at hM
                have hca : c_blk ⟨q.val, hq⟩ a.val = j := by
                  by_contra hne; exact disjoint_left.mp (hWdisj _ j hne) (mem_sdiff.mp hM).1 hvW
                exact mem_union_right _ (mem_biUnion.mpr ⟨q, mem_univ _, mem_image.mpr
                  ⟨a, mem_filter.mpr ⟨mem_univ _, hca⟩, rfl⟩⟩)
        have hbi_le : #(univ.biUnion fun q : Fin t ↦ ((univ : Finset (Fin (lens_nat q.val + 1)))
              |>.filter fun a ↦
                c_blk ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩ a.val = j).image (blks q)) ≤
            ∑ q : Fin t, usageVec (walk ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩)
              (lens_nat q.val) (r ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩) j :=
          card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
        have hsum_q : (∑ q : Fin t, usageVec (walk ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩)
              (lens_nat q.val) (r ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩) j) +
            #((univ : Finset (Fin (lens_nat b.val + 1))).filter fun a ↦ c_blk b a.val = j) ≤
            ∑ b' : Fin s, usageVec (walk b') (lens_nat b'.val) (r b') j := by
          let f_s : Fin s → ℕ := fun b' ↦ usageVec (walk b') (lens_nat b'.val) (r b') j
          have h1 : (∑ q : Fin t, f_s ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩) + f_s b =
              ∑ q : Fin (t + 1), f_s (Fin.castLE ht q) :=
            (Fin.sum_univ_castSucc (fun q : Fin (t + 1) ↦ f_s (Fin.castLE ht q))).symm
          have h2 : ∑ q : Fin (t + 1), f_s (Fin.castLE ht q) ≤ ∑ b' : Fin s, f_s b' := by
            rw [← sum_image (f := f_s) (fun x _ y _ h ↦ Fin.ext (by
              have := congrArg Fin.val h; simpa using this))]
            exact sum_le_sum_of_subset (subset_univ _)
          exact h1 ▸ h2
        have hMain_sz : (1 - δ / 8) * (m : ℝ) ≤ (#(W_main j) : ℝ) := by
          have hm_sub : (#(W_main j) : ℝ) + (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ) =
              (m : ℝ) := by
            rw [hWmain_eq j, ← hWres_card j]
            have h := card_sdiff_add_card_inter (W j) (W_res j)
            rw [inter_eq_right.mpr (hWres_sub j), hWcard j] at h; exact_mod_cast h
          linarith
        have hsd : (#(W_main j \ Used_t) : ℝ) + (#(W_main j ∩ Used_t) : ℝ) =
            (#(W_main j) : ℝ) := by exact_mod_cast card_sdiff_add_card_inter (W_main j) Used_t
        have hused_ub : #(W_main j ∩ Used_t) ≤ #UsedConn +
            ∑ q : Fin t, usageVec (walk ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩)
              (lens_nat q.val) (r ⟨q.val, lt_of_lt_of_le q.isLt (by omega)⟩) j :=
          (card_le_card hsub_u).trans ((card_union_le _ _).trans (Nat.add_le_add_left hbi_le _))
        have hconn_le_δ8 : (#UsedConn : ℝ) ≤ (δ / 8) * (m : ℝ) := by
          have h1 : (#UsedConn : ℝ) ≤ ((s + 1) * (L_conn + 1) + 2 * s : ℝ) := by
            exact_mod_cast hUsedConn_card.trans (Nat.le_add_right _ _)
          have h2 :
              (d / 4) * (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ) ≤ (δ / 8) * (m : ℝ) := by
            nlinarith [hd_one, hr_ub,
              Nat.cast_nonneg (α := ℝ) (Nat.floor ((δ / 8) * (m : ℝ)))]
          exact h1.trans (hCres_bound.trans h2)
        have hused_r : (#(W_main j ∩ Used_t) : ℝ) +
            (#((univ : Finset (Fin (lens_nat b.val + 1))).filter
              fun a ↦ c_blk b a.val = j) : ℝ) ≤ (#UsedConn : ℝ) +
              ((∑ b' : Fin s, usageVec (walk b') (lens_nat b'.val) (r b') j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : #(W_main j ∩ Used_t) +
            #((univ : Finset (Fin (lens_nat b.val + 1))).filter fun a ↦ c_blk b a.val = j) ≤
            #UsedConn + ∑ b' : Fin s, usageVec (walk b') (lens_nat b'.val) (r b') j)
        linarith [hu_bound j]
      have hx_good_b : p ⟨2 * t + 1, by omega⟩ ∈ W_good (c_blk b 0) := by
        simpa [b, c_blk, show (⟨2 * t, by omega⟩ : Fin (2 * s)).val / 2 = t by dsimp; omega,
          show t < s by omega, show (⟨2 * t, by omega⟩ : Fin (2 * s)).val % 2 = 0 by
            dsimp; omega] using hp_good ⟨2 * t, by omega⟩
      have hy_good_b : p ⟨2 * t + 2, by omega⟩ ∈ W_good (c_blk b (lens_nat b.val)) := by
        simpa [b, c_blk, show (⟨2 * t + 1, by omega⟩ : Fin (2 * s)).val / 2 = t by dsimp; omega,
          show t < s by omega, show (⟨2 * t + 1, by omega⟩ : Fin (2 * s)).val % 2 = 1 by
            dsimp; omega] using hp_good ⟨2 * t + 1, by omega⟩
      have hxy_b : p ⟨2 * t + 1, by omega⟩ ≠ p ⟨2 * t + 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
      obtain ⟨f_b, hf_0, hf_last, hf_nU, hf_r1, hf_r2, hf_m⟩ :=
        exists_block_embedding D hk3 hε hm_pos W W_res W_main W_good hWcard hWdisj hWres_sub
          hWmain_eq hWreg hWgood_deg (hlens t (by omega)) (blockDirs_nat b.val) (r b) (c_blk b)
          (by simp [c_blk, hwalk_0 b])
          (fun t' ht' ↦ by simp [c_blk, hwalk_step b t' ht', add_assoc]) Used_t
          hRes_used_t hRes_d hRes_eps (hRes_two _) hMain_avail_t hEps_main hStep_main
          hx_good_b hy_good_b
          (mem_union_left _ (hp_in_UsedConn ⟨2 * t + 1, by omega⟩))
          (mem_union_left _ (hp_in_UsedConn ⟨2 * t + 2, by omega⟩)) hxy_b
      let blks' : ∀ q : Fin (t + 1),
          (orientedPath (lens_nat q.val) (blockDirs_nat q.val)).Copy D := fun q ↦
        if hq : q.val < t then blks ⟨q.val, hq⟩
        else castCopyAt (show b.val = q.val by dsimp [b]; omega) f_b
      have hblks'_lt : ∀ (q : Fin (t + 1)) (hq : q.val < t), blks' q = blks ⟨q.val, hq⟩ :=
        fun q hq ↦ by dsimp [blks']; simp [hq]
      have hblks'_last : ∀ (q : Fin (t + 1)) (hq : ¬ q.val < t) (a : Fin (lens_nat q.val + 1)),
          blks' q a = f_b (a.cast (congrArg (· + 1)
            (congrArg lens_nat (show q.val = b.val by dsimp [b]; omega)))) :=
        fun q hq a ↦ by dsimp [blks']; simp [hq, castCopyAt_apply]
      have hcast_nz : ∀ {q : Fin (t + 1)} (hq : ¬ q.val < t) {a : Fin (lens_nat q.val + 1)}
          (ha0 : a ≠ 0) (hal : a ≠ Fin.last _),
          a.cast (congrArg (· + 1)
            (congrArg lens_nat (show q.val = b.val by dsimp [b]; omega))) ≠ 0 ∧
          a.cast (congrArg (· + 1)
            (congrArg lens_nat (show q.val = b.val by dsimp [b]; omega))) ≠
            Fin.last (lens_nat b.val) := fun {q} hq {a} ha0 hal ↦ by
        have hlen_eq : lens_nat q.val = lens_nat b.val :=
          congrArg lens_nat (by have := q.isLt; dsimp [b]; omega)
        refine ⟨fun h ↦ ha0 (Fin.ext (by simpa using congrArg Fin.val h)),
          fun h ↦ hal (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_last] at hv ⊢
            omega))⟩
      refine ⟨blks', fun q ↦ ?_, fun q a ha0 hal ↦ ?_,
          fun q₁ q₂ hne a₁ a₂ ha₁0 ha₁l ha₂0 ha₂l ↦ ?_, fun q hq ↦ ?_,
          fun q hq a ha2 hal2 ↦ ?_⟩
      · by_cases hq : q.val < t
        · rw [hblks'_lt q hq]; exact h_end ⟨q.val, hq⟩
        · have hqb : q.val = b.val := by have := q.isLt; dsimp [b]; omega
          rw [hblks'_last q hq, hblks'_last q hq]
          refine ⟨by rw [Fin.cast_zero, hf_0]; exact congrArg p (Fin.ext (by dsimp; omega)), ?_⟩
          rw [show (Fin.last (lens_nat q.val)).cast (congrArg (· + 1) (congrArg lens_nat hqb)) =
              Fin.last (lens_nat b.val) from Fin.ext (by simp), hf_last]
          exact congrArg p (Fin.ext (by dsimp; omega))
      · by_cases hq : q.val < t
        · rw [hblks'_lt q hq]; exact h_nconn ⟨q.val, hq⟩ a ha0 hal
        · rw [hblks'_last q hq]
          exact fun hC ↦ hf_nU _ (hcast_nz hq ha0 hal).1 (hcast_nz hq ha0 hal).2
            (mem_union_left _ hC)
      · by_cases h1 : q₁.val < t <;> by_cases h2 : q₂.val < t
        · rw [hblks'_lt q₁ h1, hblks'_lt q₂ h2]
          exact h_disj ⟨q₁.val, h1⟩ ⟨q₂.val, h2⟩
            (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
            a₁ a₂ ha₁0 ha₁l ha₂0 ha₂l
        · rw [hblks'_lt q₁ h1, hblks'_last q₂ h2]
          intro heq; apply hf_nU _ (hcast_nz h2 ha₂0 ha₂l).1 (hcast_nz h2 ha₂0 ha₂l).2
          rw [← heq]; exact mem_union_right _ (mem_biUnion.mpr ⟨⟨q₁.val, h1⟩, mem_univ _,
            mem_image.mpr ⟨a₁, mem_filter.mpr ⟨mem_univ _, ha₁0, ha₁l⟩, rfl⟩⟩)
        · rw [hblks'_last q₁ h1, hblks'_lt q₂ h2]
          intro heq; apply hf_nU _ (hcast_nz h1 ha₁0 ha₁l).1 (hcast_nz h1 ha₁0 ha₁l).2
          rw [heq]; exact mem_union_right _ (mem_biUnion.mpr ⟨⟨q₂.val, h2⟩, mem_univ _,
            mem_image.mpr ⟨a₂, mem_filter.mpr ⟨mem_univ _, ha₂0, ha₂l⟩, rfl⟩⟩)
        · exact absurd (Fin.ext (by omega : q₁.val = q₂.val)) hne
      · by_cases hqt' : q.val < t
        · rw [hblks'_lt q hqt']; exact h_res ⟨q.val, hqt'⟩ hq
        · have hqt : q.val = t := by have := q.isLt; omega
          have hlen_eq : lens_nat q.val = lens_nat t := congrArg lens_nat hqt
          rw [hblks'_last q hqt', hblks'_last q hqt', show (⟨q.val, hq⟩ : Fin s) = b from
            Fin.ext hqt, show c_blk b (lens_nat q.val - 1) = c_blk b (lens_nat t - 1) by
            rw [hlen_eq]]
          refine ⟨by convert hf_r1 using 2; exact Fin.ext rfl,
            by convert hf_r2 using 2; exact Fin.ext (by simp [hlen_eq])⟩
      · by_cases hqt' : q.val < t
        · rw [hblks'_lt q hqt']; exact h_main ⟨q.val, hqt'⟩ hq a ha2 hal2
        · have hqt : q.val = t := by have := q.isLt; omega
          have hlen_eq : lens_nat q.val = lens_nat t := congrArg lens_nat hqt
          rw [hblks'_last q hqt', show (⟨q.val, hq⟩ : Fin s) = b from Fin.ext hqt]
          exact hf_m _ (by dsimp; omega) (by dsimp; rw [← hlen_eq]; omega)
  obtain ⟨blks, h1, h2, h3, _, _⟩ := hrec s le_rfl
  exact ⟨blks, h1, h2, h3⟩

/-- **Concatenation of blocks and connectors**: inductively glues the `s + 1` connectors and
`s` blocks in alternating order into a single copy `D.ContainsOrientedPathFromTo dirs u v`. -/
theorem concat_blocks_and_connectors {V : Type*} {D : Digraph V} {L s L_conn : ℕ}
    {dirs : Fin L → Bool} {u v : V} (lens_nat : ℕ → ℕ)
    (off : ℕ → ℕ) (hoff0 : off 0 = L_conn)
    (hoff_step : ∀ b, off (b + 1) = off b + lens_nat b + L_conn)
    (hoff_s : off s = L) (hoff_le : ∀ t, t ≤ s → off t ≤ L)
    (hblk_le : ∀ b : Fin s, off b.val + lens_nat b.val ≤ L)
    (connStart : ℕ → ℕ)
    (hconn_start : ∀ b : Fin s, connStart (b.val + 1) = off b.val + lens_nat b.val)
    (hconn0 : connStart 0 = 0)
    (hconn_le : ∀ i : Fin (s + 1), connStart i.val + L_conn ≤ L)
    (p : Fin (2 * s + 2) → V) (hp_inj : Function.Injective p)
    (hp_0 : p 0 = u) (hp_last : p (Fin.last (2 * s + 1)) = v)
    (conns : ∀ i : Fin (s + 1),
      (orientedPath L_conn (subDirs dirs (connStart i.val) L_conn (hconn_le i))).Copy D)
    (hconns_end : ∀ i : Fin (s + 1), conns i 0 = p ⟨2 * i.val, by omega⟩ ∧
      conns i (Fin.last L_conn) = p ⟨2 * i.val + 1, by omega⟩)
    (hconns_disj :
      ∀ i₁ i₂ : Fin (s + 1), i₁ ≠ i₂ → ∀ a b, conns i₁ a ≠ conns i₂ b)
    (hconns_ep : ∀ (i : Fin (s + 1)) (a : Fin (L_conn + 1)) (j : Fin (2 * s + 2)),
      conns i a = p j →
        (j.val = 2 * i.val ∧ a = 0) ∨ (j.val = 2 * i.val + 1 ∧ a = Fin.last L_conn))
    (hp_in_conns : ∀ j : Fin (2 * s + 2), ∃ i : Fin (s + 1), ∃ c, p j = conns i c)
    (blks : ∀ q : Fin s,
      (orientedPath (lens_nat q.val)
        (subDirs dirs (off q.val) (lens_nat q.val) (hblk_le q))).Copy D)
    (hblks_end : ∀ q : Fin s, blks q 0 = p ⟨2 * q.val + 1, by omega⟩ ∧
      blks q (Fin.last (lens_nat q.val)) = p ⟨2 * q.val + 2, by omega⟩)
    (hblks_nconn : ∀ q : Fin s, ∀ a : Fin (lens_nat q.val + 1),
      a ≠ 0 → a ≠ Fin.last _ → ∀ (i : Fin (s + 1)) c, blks q a ≠ conns i c)
    (hblks_disj : ∀ q₁ q₂ : Fin s, q₁ ≠ q₂ → ∀ a b, a ≠ 0 → a ≠ Fin.last _ →
      b ≠ 0 → b ≠ Fin.last _ → blks q₁ a ≠ blks q₂ b) :
    D.ContainsOrientedPathFromTo dirs u v := by
  have hpref : ∀ t : ℕ, (ht : t ≤ s) →
      ∃ pref : (orientedPath (off t)
          (subDirs dirs 0 (off t) (by rw [zero_add]; exact hoff_le t ht))).Copy D,
        pref 0 = u ∧ pref (Fin.last (off t)) = p ⟨2 * t + 1, by omega⟩ ∧
        (∀ a : Fin (off t + 1),
          (∃ i : Fin (t + 1), ∃ c, pref a = conns ⟨i.val, by omega⟩ c) ∨
          (∃ q : Fin t, ∃ c, c ≠ 0 ∧ c ≠ Fin.last _ ∧
            pref a = blks ⟨q.val, by omega⟩ c)) ∧
        (∀ (a : Fin (off t + 1)) (j : Fin (2 * s + 2)), pref a = p j →
          j.val ≤ 2 * t + 1 ∧ (j.val = 2 * t + 1 → a = Fin.last (off t))) := by
    intro t ht; induction t with
    | zero =>
      refine ⟨recastCopy hoff0.symm (fun i ↦ by dsimp [subDirs]; congr 1; ext; simp [hconn0])
          (conns ⟨0, by omega⟩), ?_, ?_, fun a ↦ ?_, fun a j heq ↦ ?_⟩
      · rw [recastCopy_apply]; exact (hconns_end 0).1.trans hp_0
      · rw [recastCopy_apply, show (Fin.last (off 0)).cast (by omega) =
          (Fin.last L_conn : Fin (L_conn + 1)) from Fin.ext (by simp)]
        exact (hconns_end 0).2
      · rw [recastCopy_apply]; exact Or.inl ⟨0, _, rfl⟩
      · rw [recastCopy_apply] at heq
        rcases hconns_ep 0 _ j heq with ⟨hj, ha⟩ | ⟨hj, ha⟩
        · have := congrArg Fin.val ha; simp only [Fin.val_zero, Fin.val_cast] at *
          exact ⟨by omega, fun h ↦ by omega⟩
        · have ha_v : a.val = L_conn := by simpa using congrArg Fin.val ha
          simp only [Fin.val_zero, mul_zero, zero_add] at hj
          exact ⟨by omega, fun _ ↦ Fin.ext (by rw [ha_v, Fin.val_last, hoff0])⟩
    | succ t ih =>
      obtain ⟨pref, hpref_0, hpref_last, hpref_range, hpref_ep⟩ := ih (by omega)
      let b : Fin s := ⟨t, by omega⟩; let c_next : Fin (s + 1) := ⟨t + 1, by omega⟩
      have hoff_mid : off t + lens_nat t ≤ L := hblk_le b
      let blk_b : (orientedPath (lens_nat t)
          (subDirs dirs (0 + off t) (lens_nat t) (by rw [zero_add]; exact hoff_mid))).Copy D :=
        recastCopy rfl (fun i ↦ by dsimp [subDirs]; congr 1; ext; simp [b]) (blks b)
      have hblk_b_eq : ∀ j, blk_b j = blks b j := fun j ↦ recastCopy_apply rfl _ (blks b) j
      have hdisj1 : ∀ i j, pref i = blk_b j → i = Fin.last (off t) ∧ j = 0 := by
        intro i j heq; rw [hblk_b_eq] at heq
        by_cases hj0 : j = 0
        · rw [hj0, (hblks_end b).1] at heq
          exact ⟨(hpref_ep i ⟨2 * t + 1, by omega⟩ heq).2 rfl, hj0⟩
        · by_cases hjl : j = Fin.last (lens_nat t)
          · rw [hjl, (hblks_end b).2] at heq
            have hle := (hpref_ep i ⟨2 * t + 2, by omega⟩ heq).1; dsimp only at hle; omega
          · exfalso; rcases hpref_range i with ⟨k', c', hpc⟩ | ⟨q', c', hq0, hql, hpb⟩
            · exact hblks_nconn b j hj0 hjl ⟨k'.val, by omega⟩ c' (heq.symm.trans hpc)
            · exact hblks_disj b ⟨q'.val, by omega⟩
                (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)
                j c' hj0 hjl hq0 hql (heq.symm.trans hpb)
      let pref_mid := appendSubDirsCopy (s₀ := 0) (a := off t) (b := lens_nat t) pref blk_b
        (hpref_last.trans ((hblk_b_eq 0).trans (hblks_end b).1).symm)
        hdisj1 (h3 := by rw [zero_add]; exact hoff_mid)
      have hpref_mid_ep : ∀ a (j : Fin (2 * s + 2)), pref_mid a = p j →
          j.val ≤ 2 * t + 2 ∧ (j.val = 2 * t + 2 → a = Fin.last (off t + lens_nat t)) := by
        intro a j heq
        rcases appendSubDirsCopy_mem_range pref blk_b _ hdisj1 a with
          ⟨i, hi⟩ | ⟨c', hc'0, hc'⟩
        · rw [hi] at heq; have := (hpref_ep i j heq).1; exact ⟨by omega, fun h ↦ by omega⟩
        · rw [hc', hblk_b_eq] at heq
          by_cases hc'l : c' = Fin.last (lens_nat t)
          · rw [hc'l, (hblks_end b).2] at heq
            have hjv := congrArg Fin.val (hp_inj heq.symm); dsimp [b] at hjv
            refine ⟨by omega, fun _ ↦ Fin.ext ?_⟩
            by_cases ha_le : a.val ≤ off t
            · rw [appendSubDirsCopy_apply_le pref blk_b _ hdisj1 ha_le] at hc'
              exact False.elim (hc'0 (hdisj1 _ c' hc').2)
            · rw [appendSubDirsCopy_apply_ge pref blk_b _ hdisj1 (by omega)] at hc'
              have := congrArg Fin.val (blk_b.injective hc')
              have hc'v : c'.val = lens_nat t := by simpa using congrArg Fin.val hc'l
              dsimp only at this; rw [Fin.val_last]; omega
          · obtain ⟨i_p, c_p, hp_eq⟩ := hp_in_conns j
            exact False.elim (hblks_nconn b c' hc'0 hc'l i_p c_p (heq.trans hp_eq))
      have h_off_next : off t + lens_nat t + L_conn = off (t + 1) := (hoff_step t).symm
      have h_conn_end_eq : off t + lens_nat t + L_conn ≤ L := h_off_next ▸ hoff_le (t + 1) ht
      let conn_next : (orientedPath L_conn (subDirs dirs (0 + (off t + lens_nat t)) L_conn
          (by rw [zero_add]; exact h_conn_end_eq))).Copy D :=
        recastCopy rfl (fun i ↦ by
          dsimp [subDirs]; congr 1; ext; dsimp
          rw [show c_next.val = b.val + 1 from rfl, hconn_start b]; simp [b]) (conns c_next)
      have hconn_next_eq : ∀ j, conn_next j = conns c_next j :=
        fun j ↦ recastCopy_apply rfl _ (conns c_next) j
      have hpref_mid_last :
          pref_mid (Fin.last (off t + lens_nat t)) = p ⟨2 * t + 2, by omega⟩ := by
        rw [appendSubDirsCopy_apply_ge pref blk_b _ hdisj1 (by simp), hblk_b_eq,
          show (⟨(Fin.last (off t + lens_nat t)).val - off t, _⟩ :
            Fin (lens_nat t + 1)) = Fin.last (lens_nat t) from Fin.ext (by simp)]
        exact (hblks_end b).2
      have hdisj2 : ∀ i j, pref_mid i = conn_next j →
          i = Fin.last (off t + lens_nat t) ∧ j = 0 := by
        intro i j heq; rw [hconn_next_eq] at heq
        by_cases hj0 : j = 0
        · rw [hj0, (hconns_end c_next).1] at heq
          exact ⟨(hpref_mid_ep i ⟨2 * t + 2, by omega⟩ heq).2 rfl, hj0⟩
        · exfalso; rcases appendSubDirsCopy_mem_range pref blk_b _ hdisj1 i with
            ⟨i', hi'⟩ | ⟨c', hc'0, hc'⟩
          · rw [hi'] at heq
            rcases hpref_range i' with ⟨k', ck', hpc⟩ | ⟨q', cq', hq0, hql, hpb⟩
            · exact hconns_disj ⟨k'.val, by omega⟩ c_next
                (fun h ↦ by have := congrArg Fin.val h; dsimp [c_next] at this; omega)
                ck' j (hpc.symm.trans heq)
            · exact hblks_nconn ⟨q'.val, by omega⟩ cq' hq0 hql c_next j (hpb.symm.trans heq)
          · rw [hc', hblk_b_eq] at heq; by_cases hc'l : c' = Fin.last (lens_nat t)
            · rw [hc'l, (hblks_end b).2] at heq
              rcases hconns_ep c_next j ⟨2 * t + 2, by omega⟩ heq.symm with
                ⟨_, hj⟩ | ⟨hb, _⟩ <;> [exact hj0 hj; (dsimp only [c_next] at hb; omega)]
            · exact hblks_nconn b c' hc'0 hc'l c_next j heq
      let pref_next_raw := appendSubDirsCopy (s₀ := 0) (a := off t + lens_nat t) (b := L_conn)
        pref_mid conn_next (hpref_mid_last.trans ((hconn_next_eq 0).trans
          ((hconns_end c_next).1.trans (congrArg p (Fin.ext (by dsimp [c_next]; omega))))).symm)
        hdisj2 (h3 := by rw [zero_add]; exact h_conn_end_eq)
      let pref_next : (orientedPath (off (t + 1)) (subDirs dirs 0 (off (t + 1))
          (by rw [zero_add]; exact hoff_le (t + 1) ht))).Copy D :=
        recastCopy h_off_next (fun _ ↦ rfl) pref_next_raw
      have hpref_next_eq : ∀ a : Fin (off (t + 1) + 1),
          pref_next a = pref_next_raw (a.cast (by omega)) :=
        fun a ↦ recastCopy_apply h_off_next _ pref_next_raw a
      refine ⟨pref_next, ?_, ?_, fun a ↦ ?_, fun a j heq ↦ ?_⟩
      · rw [hpref_next_eq, appendSubDirsCopy_apply_le pref_mid conn_next _ hdisj2 (Nat.zero_le _),
          appendSubDirsCopy_apply_le pref blk_b _ hdisj1 (Nat.zero_le _)]; exact hpref_0
      · rw [hpref_next_eq, show (Fin.last (off (t + 1))).cast (by omega) =
          Fin.last (off t + lens_nat t + L_conn) from Fin.ext (by simp [h_off_next]),
          appendSubDirsCopy_apply_ge pref_mid conn_next _ hdisj2 (by simp), hconn_next_eq,
          show (⟨(Fin.last (off t + lens_nat t + L_conn)).val - (off t + lens_nat t), _⟩ :
            Fin (L_conn + 1)) = Fin.last L_conn from Fin.ext (by simp)]
        exact (hconns_end c_next).2.trans (congrArg p (Fin.ext rfl))
      · rw [hpref_next_eq]
        rcases appendSubDirsCopy_mem_range pref_mid conn_next _ hdisj2 _ with
          ⟨i, hi⟩ | ⟨j, _, hj⟩
        · rw [hi]; rcases appendSubDirsCopy_mem_range pref blk_b _ hdisj1 i with
            ⟨i', hi'⟩ | ⟨c', hc'0, hc'⟩
          · rw [hi']; rcases hpref_range i' with ⟨k', ck', hpc⟩ | ⟨q', cq', hq0, hql, hpb⟩
            · exact Or.inl ⟨⟨k'.val, by omega⟩, ck', hpc⟩
            · exact Or.inr ⟨⟨q'.val, by omega⟩, cq', hq0, hql, hpb⟩
          · rw [hc', hblk_b_eq]; by_cases hc'l : c' = Fin.last (lens_nat t)
            · rw [hc'l]; exact Or.inl ⟨⟨t + 1, by omega⟩, 0, (hblks_end b).2.trans
                ((hconns_end c_next).1.trans
                  (congrArg p (Fin.ext (by dsimp [b, c_next]; omega)))).symm⟩
            · exact Or.inr ⟨⟨t, by omega⟩, c', hc'0, hc'l, rfl⟩
        · rw [hj, hconn_next_eq]; exact Or.inl ⟨⟨t + 1, by omega⟩, j, rfl⟩
      · rw [hpref_next_eq] at heq
        rcases appendSubDirsCopy_mem_range pref_mid conn_next _ hdisj2 _ with
          ⟨i, hi⟩ | ⟨c', hc'0, hc'⟩
        · rw [hi] at heq
          have := (hpref_mid_ep i j heq).1; exact ⟨by omega, fun h ↦ by omega⟩
        · rw [hc', hconn_next_eq] at heq
          rcases hconns_ep c_next c' j heq with ⟨_, hc'0'⟩ | ⟨hj_eq, hc'l⟩
          · exact absurd hc'0' hc'0
          · dsimp only [c_next] at hj_eq; refine ⟨by omega, fun _ ↦ Fin.ext ?_⟩
            by_cases ha_le : (a.cast (by omega : off (t + 1) + 1 =
                off t + lens_nat t + L_conn + 1)).val ≤ off t + lens_nat t
            · rw [appendSubDirsCopy_apply_le pref_mid conn_next _ hdisj2 ha_le] at hc'
              exact False.elim (hc'0 (hdisj2 _ c' hc').2)
            · rw [appendSubDirsCopy_apply_ge pref_mid conn_next _ hdisj2 (by omega)] at hc'
              have := congrArg Fin.val (conn_next.injective hc')
              have hc'v : c'.val = L_conn := by simpa using congrArg Fin.val hc'l
              simp only [Fin.val_cast] at this; rw [Fin.val_last]; omega
  obtain ⟨pref_s, hpref_0, hpref_last, _, _⟩ := hpref s le_rfl
  refine ⟨recastCopy hoff_s (fun i ↦ by dsimp [subDirs]; congr 1; ext; simp) pref_s, ?_, ?_⟩
  · rw [recastCopy_apply]; exact hpref_0
  · rw [recastCopy_apply, show ((Fin.last L).cast (by omega) : Fin (off s + 1)) =
      Fin.last (off s) from Fin.ext (by simp [hoff_s])]
    exact hpref_last.trans hp_last

end Assembly

end Digraph

