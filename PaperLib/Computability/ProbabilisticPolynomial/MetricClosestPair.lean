module

public import PaperLib.Computability.ProbabilisticPolynomial.MobiusDisjunction
public import PaperLib.Computability.ProbabilisticPolynomial.RectPolyEval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Probabilistic Polynomial Reduction for Bichromatic Metric Closest Pair

This module formalizes Bichromatic Metric Closest Pair and Bichromatic Metric Furthest Pair on the
Boolean hypercube, establishes exact blue-complement duality between Hamming Closest Pair and
Hamming Furthest Pair, and proves the general fine-grained circuit reduction from fair-coin sparse
multilinear polynomial samplers for `(s, s)` metric block disjunction to high-probability
randomized De Morgan circuits for Bichromatic Metric Closest Pair.

## Main declarations

* `Computability.bichromaticClosestPairBool` / `Computability.bichromaticFurthestPairBool`:
  Boolean decision functions for Bichromatic $M$-Metric Closest Pair and Furthest Pair.
* `Computability.bichromaticHammingClosestPairBool` /
  `Computability.bichromaticHammingFurthestPairBool`: Hamming specializations and blue-complement
  duality `Computability.bichromaticHammingFurthestPairBool_eq_flipBlue`.
* `Computability.firstTrueDefaultOneHot` and `Computability.groupSearchPostCircuit`: $O(g^2)$-gate
  2D row-and-column witness selector and zero-false-positive brute-force group verifier.
* `Computability.hasRandCircuitSize_bichromaticClosestPair_of_sampler`: general reduction from a
  sparse polynomial sampler for `(s, s)` metric block disjunction to a high-probability randomized
  circuit for Bichromatic Metric Closest Pair.
-/

@[expose] public section

namespace Computability

/-! ### Bichromatic Closest Pair, Furthest Pair, and Blue-Complement Duality -/

/-- Boolean decision function for Bichromatic $M$-Metric Closest Pair on $n$ red and $n$ blue
points in $\{0, 1\}^d$: outputs `true` iff there exist $i, j \in \mathrm{Fin}\, n$ with
`dist (R i) (B j) ≤ k`. -/
def bichromaticClosestPairBool {d : ℕ} (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ)
    (k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  metricBlockDisjBool dist k n n
    (fun i r ↦ z (Sum.inl (i, r))) (fun j r ↦ z (Sum.inr (j, r)))

/-- `bichromaticClosestPairBool` evaluates to `true` iff a red-blue pair has distance at most
$k$. -/
lemma bichromaticClosestPairBool_eq_true_iff {d : ℕ}
    (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ) (k n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticClosestPairBool dist k n z = true ↔
      ∃ i : Fin n, ∃ j : Fin n,
        dist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ k := by
  simp [bichromaticClosestPairBool]

/-- Boolean decision function for Bichromatic $M$-Metric Furthest Pair on $n$ red and $n$ blue
points in $\{0, 1\}^d$: outputs `true` iff there exist $i, j \in \mathrm{Fin}\, n$ with
`k ≤ dist (R i) (B j)`. -/
def bichromaticFurthestPairBool {d : ℕ} (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ)
    (k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  decide (∃ i : Fin n, ∃ j : Fin n,
    k ≤ dist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))))

/-- `bichromaticFurthestPairBool` evaluates to `true` iff a red-blue pair has distance at least
$k$. -/
lemma bichromaticFurthestPairBool_eq_true_iff {d : ℕ}
    (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ) (k n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticFurthestPairBool dist k n z = true ↔
      ∃ i : Fin n, ∃ j : Fin n,
        k ≤ dist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) := by
  simp [bichromaticFurthestPairBool]

/-- Bichromatic Hamming Closest Pair on $n$ red and $n$ blue vectors in $\{0, 1\}^d$. -/
def bichromaticHammingClosestPairBool (d k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  bichromaticClosestPairBool hammingCubeDist k n z

/-- Definitional unfolding of `Computability.bichromaticHammingClosestPairBool`. -/
lemma bichromaticHammingClosestPairBool_def (d k n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticHammingClosestPairBool d k n z =
      bichromaticClosestPairBool hammingCubeDist k n z := rfl

/-- Bichromatic Hamming Furthest Pair on $n$ red and $n$ blue vectors in $\{0, 1\}^d$. -/
def bichromaticHammingFurthestPairBool (d k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  bichromaticFurthestPairBool hammingCubeDist k n z

/-- Definitional unfolding of `Computability.bichromaticHammingFurthestPairBool`. -/
lemma bichromaticHammingFurthestPairBool_def (d k n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticHammingFurthestPairBool d k n z =
      bichromaticFurthestPairBool hammingCubeDist k n z := rfl

/-- `bichromaticHammingClosestPairBool` coincides with `hammingBlockDisjBool d k n n`. -/
lemma bichromaticHammingClosestPairBool_eq_blockDisj (d k n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticHammingClosestPairBool d k n z = hammingBlockDisjBool d k n n z := by
  rw [Bool.eq_iff_iff, bichromaticHammingClosestPairBool, bichromaticClosestPairBool_eq_true_iff,
    hammingBlockDisjBool_eq_true_iff]

/-- Boolean complement `bᶜ` coincides with Boolean negation `!b`. -/
lemma bool_compl_eq_not (b : Bool) : bᶜ = !b := by
  cases b <;> rfl

/-- Complementing every bit of $v \in \{0, 1\}^d$ replaces $H(u, v)$ by $d - H(u, v)$. -/
lemma hammingCubeDist_compl_right {d : ℕ} (u v : Fin d → Bool) :
    hammingCubeDist u (fun r ↦ !v r) + hammingCubeDist u v = d := by
  rw [hammingCubeDist_eq_card_filter, hammingCubeDist_eq_card_filter]
  have hpart : (Finset.univ.filter fun r : Fin d ↦ u r ≠ (!v r)) =
      Finset.univ \ (Finset.univ.filter fun r : Fin d ↦ u r ≠ v r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases u r <;> cases v r <;> simp
  rw [hpart, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- De Morgan multi-circuit negating all $n d$ blue coordinates while leaving red coordinates
unchanged, using $n d$ negation gates. -/
def flipBlueCircuit (n d : ℕ) : BooleanCircuit.MultiCircuit (BlockVar n n d) (BlockVar n n d) :=
  let eqND : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let redId : BooleanCircuit.MultiCircuit (BlockVar n n d) (Fin n × Fin d) :=
    BooleanCircuit.MultiCircuit.relabel Sum.inl
  let blueFlip : BooleanCircuit.MultiCircuit (BlockVar n n d) (Fin n × Fin d) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * d) ↦
      (BooleanCircuit.Circuit.var (Sum.inr (eqND.symm idx))).compl).mapOutput eqND
  redId.pair blueFlip

/-- `flipBlueCircuit n d` uses $n d$ negation gates. -/
lemma size_flipBlueCircuit (n d : ℕ) : (flipBlueCircuit n d).size = n * d := by
  simp [flipBlueCircuit]

/-- Evaluating `flipBlueCircuit n d` leaves red bits unchanged and complements blue bits. -/
lemma eval_flipBlueCircuit (n d : ℕ) (z : BlockVar n n d → Bool) :
    (flipBlueCircuit n d).eval z =
      fun w ↦ match w with
        | Sum.inl ir => z (Sum.inl ir)
        | Sum.inr jr => !z (Sum.inr jr) := by
  ext w
  cases w with
  | inl ir => simp [flipBlueCircuit]
  | inr jr =>
    simp only [flipBlueCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
      BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_compl, BooleanCircuit.Circuit.eval_var,
      Equiv.symm_apply_apply, bool_compl_eq_not]

/-- For $k \le d$, Bichromatic Hamming Furthest Pair at threshold $k$ equals Bichromatic Hamming
Closest Pair at threshold $d - k$ after complementing the blue vectors. -/
lemma bichromaticHammingFurthestPairBool_eq_flipBlue {d k n : ℕ} (hkd : k ≤ d)
    (z : BlockVar n n d → Bool) :
    bichromaticHammingFurthestPairBool d k n z =
      bichromaticHammingClosestPairBool d (d - k) n ((flipBlueCircuit n d).eval z) := by
  rw [Bool.eq_iff_iff, bichromaticHammingFurthestPairBool, bichromaticFurthestPairBool_eq_true_iff,
    bichromaticHammingClosestPairBool, bichromaticClosestPairBool_eq_true_iff, eval_flipBlueCircuit]
  dsimp only
  refine ⟨fun ⟨i, j, hij⟩ ↦ ⟨i, j, ?_⟩, fun ⟨i, j, hij⟩ ↦ ⟨i, j, ?_⟩⟩
  · have hsum := hammingCubeDist_compl_right
      (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
    omega
  · have hsum := hammingCubeDist_compl_right
      (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
    omega

/-- Any randomized circuit solving Bichromatic Hamming Closest Pair at threshold $d - k$ yields a
randomized circuit solving Bichromatic Hamming Furthest Pair at threshold $k \le d$ with $+ n d$
gates and identical error probability. -/
lemma hasRandCircuitSize_furthest_of_closest {d k n G : ℕ} {ε : ℝ} (hkd : k ≤ d)
    (h : HasRandCircuitSize (bichromaticHammingClosestPairBool d (d - k) n) G ε) :
    HasRandCircuitSize (bichromaticHammingFurthestPairBool d k n) (G + n * d) ε := by
  have hcomp := h.comp_det_left (flipBlueCircuit n d)
  rw [size_flipBlueCircuit, Nat.add_comm] at hcomp
  have hfn : (fun x (_ : Unit) ↦
      bichromaticHammingClosestPairBool d (d - k) n ((flipBlueCircuit n d).eval x)) =
      (fun x (_ : Unit) ↦ bichromaticHammingFurthestPairBool d k n x) := by
    ext z _
    exact (bichromaticHammingFurthestPairBool_eq_flipBlue hkd z).symm
  rwa [hfn] at hcomp

/-! ### 2D Group-Matrix Witness Selector and Zero-False-Positive Verification -/

/-- Defaulted first-true index in `Fin g` ($g \ge 1$): returns the minimum index $a$ with
`v a = true` if one exists, and defaults to `g - 1` otherwise. -/
noncomputable def firstTrueDefaultIdx {g : ℕ} (hg : 1 ≤ g) (v : Fin g → Bool) : Fin g :=
  if h : ∃ a : Fin g, v a = true then
    (Finset.univ.filter fun a : Fin g ↦ v a = true).min'
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩
  else
    ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩

/-- When `v` has a `true` entry, `firstTrueDefaultIdx` equals the minimum `true` index. -/
lemma firstTrueDefaultIdx_eq_min'_of_exists {g : ℕ} (hg : 1 ≤ g) {v : Fin g → Bool}
    (h : ∃ a : Fin g, v a = true) :
    firstTrueDefaultIdx hg v =
      (Finset.univ.filter fun a : Fin g ↦ v a = true).min'
        ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩ := by
  simp only [firstTrueDefaultIdx, h, ↓reduceDIte]

/-- When `v` has no `true` entries, `firstTrueDefaultIdx` defaults to `g - 1`. -/
lemma firstTrueDefaultIdx_eq_last_of_not_exists {g : ℕ} (hg : 1 ≤ g) {v : Fin g → Bool}
    (h : ¬ ∃ a : Fin g, v a = true) :
    firstTrueDefaultIdx hg v = ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ := by
  simp only [firstTrueDefaultIdx, h, ↓reduceDIte]

/-- Whenever `∃ a, v a = true`, `v` evaluates to `true` at `firstTrueDefaultIdx hg v`. -/
lemma firstTrueDefaultIdx_true_of_exists {g : ℕ} (hg : 1 ≤ g) {v : Fin g → Bool}
    (h : ∃ a : Fin g, v a = true) :
    v (firstTrueDefaultIdx hg v) = true := by
  rw [firstTrueDefaultIdx_eq_min'_of_exists hg h]
  have hm := Finset.min'_mem (Finset.univ.filter fun a : Fin g ↦ v a = true)
    ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩
  exact (Finset.mem_filter.mp hm).2

/-- De Morgan multi-circuit computing the one-hot indicator of `firstTrueDefaultIdx hg v` in at
most $3 g^2$ gates. -/
noncomputable def firstTrueDefaultOneHot (g : ℕ) : BooleanCircuit.MultiCircuit (Fin g) (Fin g) :=
  BooleanCircuit.MultiCircuit.ofCircuitFamily fun a : Fin g ↦
    let noPrev := (BooleanCircuit.bigOrCircuit (Finset.univ.filter (· < a))).compl
    if a.val + 1 < g then
      (BooleanCircuit.Circuit.var a).inf noPrev
    else
      noPrev

/-- `firstTrueDefaultOneHot g` has gate size at most $3 g^2$. -/
lemma size_firstTrueDefaultOneHot_le (g : ℕ) :
    (firstTrueDefaultOneHot g).size ≤ 3 * g ^ 2 := by
  by_cases hg0 : g = 0
  · subst hg0; simp [firstTrueDefaultOneHot]
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    simp only [firstTrueDefaultOneHot, BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
    have heach : ∀ a : Fin g,
        (if a.val + 1 < g then
          (BooleanCircuit.Circuit.var a).inf
            (BooleanCircuit.bigOrCircuit (Finset.univ.filter (· < a))).compl
        else
          (BooleanCircuit.bigOrCircuit (Finset.univ.filter (· < a))).compl).size ≤ g + 2 := by
      intro a
      have hcard : (Finset.univ.filter (· < a)).card ≤ g :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)
      split_ifs
      · simp only [BooleanCircuit.Circuit.size_inf, BooleanCircuit.Circuit.size_var,
          BooleanCircuit.Circuit.size_compl, BooleanCircuit.size_bigOrCircuit, zero_add]
        omega
      · simp only [BooleanCircuit.Circuit.size_compl, BooleanCircuit.size_bigOrCircuit]
        omega
    calc (∑ a : Fin g, _) ≤ ∑ _a : Fin g, (g + 2) := Finset.sum_le_sum fun a _ ↦ heach a
      _ = g * (g + 2) := by simp
      _ ≤ 3 * g ^ 2 := by nlinarith

/-- `firstTrueDefaultOneHot g` outputs the exact one-hot indicator of `firstTrueDefaultIdx hg v`. -/
lemma eval_firstTrueDefaultOneHot {g : ℕ} (hg : 1 ≤ g) (v : Fin g → Bool) (a : Fin g) :
    (firstTrueDefaultOneHot g).eval v a = decide (a = firstTrueDefaultIdx hg v) := by
  simp only [firstTrueDefaultOneHot, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
  by_cases hex : ∃ b : Fin g, v b = true
  · let m := firstTrueDefaultIdx hg v
    have hm_eq : m = (Finset.univ.filter fun b : Fin g ↦ v b = true).min'
        ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩ :=
      firstTrueDefaultIdx_eq_min'_of_exists hg hex
    have hm_mem : m ∈ Finset.univ.filter (fun b : Fin g ↦ v b = true) := by
      rw [hm_eq]
      exact Finset.min'_mem (Finset.univ.filter fun b : Fin g ↦ v b = true) _
    have hvm : v m = true := (Finset.mem_filter.mp hm_mem).2
    have hmin : ∀ b : Fin g, v b = true → m ≤ b := by
      intro b hvb
      rw [hm_eq]
      exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hvb⟩)
    split_ifs with hlt
    · simp only [BooleanCircuit.Circuit.eval_inf, Bool.inf_eq_band,
        BooleanCircuit.Circuit.eval_var, BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        BooleanCircuit.eval_bigOrCircuit_eq_true_iff, decide_eq_true_eq]
      refine ⟨fun ⟨hva, hnot⟩ ↦ ?_, ?_⟩
      · have hnot_lt : ¬ m < a := fun hma ↦
          hnot ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hma⟩, hvm⟩
        exact le_antisymm (not_lt.mp hnot_lt) (hmin a hva)
      · rintro rfl
        exact ⟨hvm, fun ⟨b, hb_lt, hvb⟩ ↦
          lt_irrefl _ (lt_of_le_of_lt (hmin b hvb) (Finset.mem_filter.mp hb_lt).2)⟩
    · have halast : a.val = g - 1 := by have := a.isLt; omega
      have hma_le : m ≤ a := Fin.le_def.mpr (by have := m.isLt; omega)
      simp only [BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not]
      rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        BooleanCircuit.eval_bigOrCircuit_eq_true_iff, decide_eq_true_eq]
      refine ⟨fun hnot ↦ ?_, fun h ↦ ?_⟩
      · have hnot_lt : ¬ m < a := fun hma ↦
          hnot ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hma⟩, hvm⟩
        exact le_antisymm (not_lt.mp hnot_lt) hma_le
      · subst h
        exact fun ⟨b, hb_lt, hvb⟩ ↦
          lt_irrefl _ (lt_of_le_of_lt (hmin b hvb) (Finset.mem_filter.mp hb_lt).2)
  · have hidx : firstTrueDefaultIdx hg v = ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ :=
      firstTrueDefaultIdx_eq_last_of_not_exists hg hex
    push Not at hex
    have hv_false : ∀ b : Fin g, v b = false := fun b ↦ Bool.eq_false_iff.mpr (hex b)
    have hbig_false :
        (BooleanCircuit.bigOrCircuit (Finset.univ.filter (· < a))).eval v = false := by
      rw [Bool.eq_false_iff]
      intro ht
      rcases (BooleanCircuit.eval_bigOrCircuit_eq_true_iff _ v).mp ht with ⟨b, _, hvb⟩
      exact absurd hvb (by rw [hv_false b]; simp)
    rw [hidx]
    split_ifs with hlt
    · have hne : a ≠ ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ := fun heq ↦ by
        have hv : a.val = g - 1 := congrArg Fin.val heq
        omega
      simp [BooleanCircuit.Circuit.eval_inf, hv_false a, hne]
    · have heq : a = ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ :=
        Fin.ext (by change a.val = g - 1; have := a.isLt; omega)
      rw [BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not, hbig_false, heq]
      simp

/-- Multiplexes $g$ rows of width $K$ using a one-hot row selector `sel : Fin g → Bool` in at most
$5 g K$ gates. -/
def muxOneHotRowsCircuit (g K : ℕ) :
    BooleanCircuit.MultiCircuit (Fin g ⊕ (Fin g × Fin K)) (Fin K) :=
  let eqGK : Fin g × Fin K ≃ Fin (g * K) := finProdFinEquiv
  let andLayer : BooleanCircuit.MultiCircuit (Fin g ⊕ (Fin g × Fin K)) (Fin g × Fin K) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (g * K) ↦
      let ak := eqGK.symm idx
      (BooleanCircuit.Circuit.var (Sum.inl ak.1)).inf
        (BooleanCircuit.Circuit.var (Sum.inr ak))).mapOutput eqGK
  let xorLayer : BooleanCircuit.MultiCircuit (Fin g × Fin K) (Fin K) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun k : Fin K ↦
      (zmodTwoDotCircuit (fun _ : Fin g ↦ (1 : ZMod 2))).mapInput fun a : Fin g ↦ (a, k)
  andLayer.comp xorLayer

/-- `muxOneHotRowsCircuit g K` has gate size at most $5 g K$. -/
lemma size_muxOneHotRowsCircuit_le (g K : ℕ) :
    (muxOneHotRowsCircuit g K).size ≤ 5 * g * K := by
  simp only [muxOneHotRowsCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_inf, BooleanCircuit.Circuit.size_var,
    BooleanCircuit.Circuit.size_mapInput, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hd := size_zmodTwoDotCircuit_le (fun _ : Fin g ↦ (1 : ZMod 2))
  nlinarith

/-- Given a one-hot selector `sel` concentrated at `a₀`, `muxOneHotRowsCircuit g K` outputs row
`T (a₀, ·)`. -/
lemma eval_muxOneHotRowsCircuit {g K : ℕ} (a₀ : Fin g) (sel : Fin g → Bool)
    (hsel : ∀ a : Fin g, sel a = decide (a = a₀)) (T : Fin g × Fin K → Bool) (k : Fin K) :
    (muxOneHotRowsCircuit g K).eval (Sum.elim sel T) k = T (a₀, k) := by
  simp only [muxOneHotRowsCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_mapInput,
    eval_zmodTwoDotCircuit]
  rw [Finset.sum_eq_single a₀]
  · simp only [Function.comp_apply, BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_inf,
      Bool.inf_eq_band, BooleanCircuit.Circuit.eval_var, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_apply_apply, hsel a₀, decide_true, Bool.true_and, one_mul,
      zmod2ToBool_boolBit]
  · intro a _ hne
    simp only [Function.comp_apply, BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_inf,
      Bool.inf_eq_band, BooleanCircuit.Circuit.eval_var, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_apply_apply, hsel a, decide_eq_false hne, Bool.false_and, boolBit_false, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ a₀))

/-- Clamped group-element index `min (a * s + i) (n - 1)` inside `Fin n` ($n \ge 1$). -/
def groupPadFin {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (a i : ℕ) : Fin n :=
  ⟨min (a * s + i) (n - 1), lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩

/-- Value formula for `Computability.groupPadFin`. -/
@[simp] lemma val_groupPadFin {n : ℕ} (hn : 1 ≤ n) (s a i : ℕ) :
    (groupPadFin hn s a i).val = min (a * s + i) (n - 1) := rfl

/-- Zero-gate wire projection arranging $n$ red and $n$ blue $d$-bit vectors into $g$ red groups
and $g$ blue groups of $s$ vectors each by clamping out-of-range indices to `n - 1`. -/
def groupPadProj {n : ℕ} (hn : 1 ≤ n) (s g d : ℕ) :
    BooleanCircuit.MultiCircuit (BlockVar n n d)
      ((Fin g × (Fin s × Fin d)) ⊕ (Fin g × (Fin s × Fin d))) :=
  BooleanCircuit.MultiCircuit.relabel fun w ↦
    match w with
    | Sum.inl (a, (i, r)) => Sum.inl (groupPadFin hn s a.val i.val, r)
    | Sum.inr (b, (j, r)) => Sum.inr (groupPadFin hn s b.val j.val, r)

/-- 2D group-matrix post-processor: given a $g \times g$ group-indicator matrix $G$ and input
vectors $z \in \{0, 1\}^{2 n d}$, selects a reported active group pair $(a^*, b^*)$ using row and
column one-hot selectors and verifies all $s^2$ candidate pairs inside $(R_{a^*}, B_{b^*})$ via
`distCirc`. Never produces false positives on any $G$. -/
noncomputable def groupSearchPostCircuit {n : ℕ} (hn : 1 ≤ n) (s g d : ℕ)
    (distCirc : BooleanCircuit.Circuit (Fin d ⊕ Fin d)) :
    BooleanCircuit.Circuit ((Fin g × Fin g) ⊕ BlockVar n n d) :=
  let rowHas : BooleanCircuit.MultiCircuit ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun a : Fin g ↦
      (BooleanCircuit.bigOrCircuit Finset.univ).mapInput fun b : Fin g ↦ Sum.inl (a, b)
  let selRow := rowHas.comp (firstTrueDefaultOneHot g)
  let colVec := (selRow.pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).comp
    (muxOneHotRowsCircuit g g)
  let selCol := colVec.comp (firstTrueDefaultOneHot g)
  let eqSD : Fin s × Fin d ≃ Fin (s * d) := finProdFinEquiv
  let redTable : BooleanCircuit.MultiCircuit
      ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g × Fin (s * d)) :=
    BooleanCircuit.MultiCircuit.relabel fun p ↦
      Sum.inr (Sum.inl (groupPadFin hn s p.1.val (eqSD.symm p.2).1.val, (eqSD.symm p.2).2))
  let blueTable : BooleanCircuit.MultiCircuit
      ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g × Fin (s * d)) :=
    BooleanCircuit.MultiCircuit.relabel fun p ↦
      Sum.inr (Sum.inr (groupPadFin hn s p.1.val (eqSD.symm p.2).1.val, (eqSD.symm p.2).2))
  let redGrp := ((selRow.pair redTable).comp (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD
  let blueGrp := ((selCol.pair blueTable).comp (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD
  let eqSS : Fin s × Fin s ≃ Fin (s * s) := finProdFinEquiv
  let pairChecks : BooleanCircuit.MultiCircuit
      ((Fin s × Fin d) ⊕ (Fin s × Fin d)) (Fin (s * s)) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s * s) ↦
      let ij := eqSS.symm idx
      distCirc.mapInput fun w ↦
        match w with
        | Sum.inl r => Sum.inl (ij.1, r)
        | Sum.inr r => Sum.inr (ij.2, r)
  (((redGrp.pair blueGrp).comp pairChecks).comp
    (BooleanCircuit.MultiCircuit.ofCircuit (BooleanCircuit.bigOrCircuit Finset.univ))).toCircuit
      ()

/-- Gate-size bound for `groupSearchPostCircuit`: at most
$16 g^2 + 10 g s d + s^2 (S_{\mathrm{dist}} + 1)$ gates. -/
lemma size_groupSearchPostCircuit_le {n : ℕ} (hn : 1 ≤ n) (s g d : ℕ)
    (distCirc : BooleanCircuit.Circuit (Fin d ⊕ Fin d)) :
    (groupSearchPostCircuit hn s g d distCirc).size ≤
      16 * g ^ 2 + 10 * g * s * d + s ^ 2 * (distCirc.size + 1) := by
  simp only [groupSearchPostCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_relabel, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_mapInput, BooleanCircuit.size_bigOrCircuit, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, smul_eq_mul, add_zero]
  have h1 := size_firstTrueDefaultOneHot_le g
  have h2 := size_muxOneHotRowsCircuit_le g g
  have h3 := size_muxOneHotRowsCircuit_le g (s * d)
  nlinarith

private lemma eval_groupSearchPostCircuit_eq_true_iff {n : ℕ} (s : ℕ) {g d k : ℕ}
    (hn : 1 ≤ n) (hg : 1 ≤ g)
    (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ)
    (distCirc : BooleanCircuit.Circuit (Fin d ⊕ Fin d))
    (hdist : ∀ u v : Fin d → Bool, distCirc.eval (Sum.elim u v) = decide (dist u v ≤ k))
    (G : Fin g × Fin g → Bool) (z : BlockVar n n d → Bool) :
    let rowHasVec : Fin g → Bool := fun a ↦ decide (∃ b : Fin g, G (a, b) = true)
    let aStar : Fin g := firstTrueDefaultIdx hg rowHasVec
    let bStar : Fin g := firstTrueDefaultIdx hg (fun b ↦ G (aStar, b))
    (groupSearchPostCircuit hn s g d distCirc).eval (Sum.elim G z) = true ↔
      ∃ i : Fin s, ∃ j : Fin s,
        dist (fun r ↦ z (Sum.inl (groupPadFin hn s aStar.val i.val, r)))
          (fun r ↦ z (Sum.inr (groupPadFin hn s bStar.val j.val, r))) ≤ k := by
  intro rowHasVec aStar bStar
  let colHasVec : Fin g → Bool := fun b ↦ G (aStar, b)
  let rowHas : BooleanCircuit.MultiCircuit ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun a : Fin g ↦
      (BooleanCircuit.bigOrCircuit (Finset.univ : Finset (Fin g))).mapInput
        fun b : Fin g ↦ Sum.inl (a, b)
  let selRow := rowHas.comp (firstTrueDefaultOneHot g)
  let colVec := (selRow.pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).comp
    (muxOneHotRowsCircuit g g)
  let selCol := colVec.comp (firstTrueDefaultOneHot g)
  let eqSD : Fin s × Fin d ≃ Fin (s * d) := finProdFinEquiv
  let redTable : BooleanCircuit.MultiCircuit
      ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g × Fin (s * d)) :=
    BooleanCircuit.MultiCircuit.relabel fun p ↦
      Sum.inr (Sum.inl (groupPadFin hn s p.1.val (eqSD.symm p.2).1.val, (eqSD.symm p.2).2))
  let blueTable : BooleanCircuit.MultiCircuit
      ((Fin g × Fin g) ⊕ BlockVar n n d) (Fin g × Fin (s * d)) :=
    BooleanCircuit.MultiCircuit.relabel fun p ↦
      Sum.inr (Sum.inr (groupPadFin hn s p.1.val (eqSD.symm p.2).1.val, (eqSD.symm p.2).2))
  have hrow_eval : ∀ a : Fin g, rowHas.eval (Sum.elim G z) a = rowHasVec a := by
    intro a
    simp only [rowHas, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput, rowHasVec]
    rw [Bool.eq_iff_iff, BooleanCircuit.eval_bigOrCircuit_eq_true_iff, decide_eq_true_eq]
    simp
  have hselRow : ∀ a : Fin g, selRow.eval (Sum.elim G z) a = decide (a = aStar) := by
    intro a
    dsimp only [selRow]
    rw [BooleanCircuit.MultiCircuit.eval_comp, funext hrow_eval]
    exact eval_firstTrueDefaultOneHot hg rowHasVec a
  have hcol_eval : ∀ b : Fin g, colVec.eval (Sum.elim G z) b = colHasVec b := by
    intro b
    dsimp only [colVec]
    rw [BooleanCircuit.MultiCircuit.eval_comp]
    have hprod : ∀ x, (selRow.pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).eval
        (Sum.elim G z) x = Sum.elim (fun a ↦ decide (a = aStar)) G x := by
      rintro (a | ab)
      · rw [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl]
        exact hselRow a
      · simp
    rw [funext hprod]
    exact eval_muxOneHotRowsCircuit aStar _ (fun _ ↦ rfl) G b
  have hselCol : ∀ b : Fin g, selCol.eval (Sum.elim G z) b = decide (b = bStar) := by
    intro b
    dsimp only [selCol]
    rw [BooleanCircuit.MultiCircuit.eval_comp, funext hcol_eval]
    exact eval_firstTrueDefaultOneHot hg colHasVec b
  change (((((((selRow.pair redTable).comp (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD).pair
    (((selCol.pair blueTable).comp (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD)).comp
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s * s) ↦
      let ij := (finProdFinEquiv (m := s) (n := s)).symm idx
      distCirc.mapInput fun w ↦
        match w with | Sum.inl r => Sum.inl (ij.1, r) | Sum.inr r => Sum.inr (ij.2, r))).comp
    (BooleanCircuit.MultiCircuit.ofCircuit (BooleanCircuit.bigOrCircuit Finset.univ))).toCircuit
      ()).eval (Sum.elim G z) = true ↔ _
  simp only [BooleanCircuit.MultiCircuit.eval_toCircuit,
    BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit]
  rw [BooleanCircuit.eval_bigOrCircuit_eq_true_iff]
  have hwire_pair : ∀ (i j : Fin s),
      distCirc.eval (((((selRow.pair redTable).comp
          (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD).pair
        (((selCol.pair blueTable).comp
          (muxOneHotRowsCircuit g (s * d))).mapOutput eqSD)).eval (Sum.elim G z) ∘
        fun w : Fin d ⊕ Fin d ↦
          match w with | Sum.inl r => Sum.inl (i, r) | Sum.inr r => Sum.inr (j, r)) =
      decide (dist (fun r ↦ z (Sum.inl (groupPadFin hn s aStar.val i.val, r)))
        (fun r ↦ z (Sum.inr (groupPadFin hn s bStar.val j.val, r))) ≤ k) := by
    intro i j
    rw [← hdist]
    congr 1
    ext (r | r)
    · simp only [Function.comp_apply, Sum.elim_inl, BooleanCircuit.MultiCircuit.eval_pair,
        BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_comp]
      rw [eval_muxOneHotRowsCircuit aStar _ hselRow]
      simp [redTable]
    · simp only [Function.comp_apply, Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_pair,
        BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_comp]
      rw [eval_muxOneHotRowsCircuit bStar _ hselCol]
      simp [blueTable]
  constructor
  · rintro ⟨idx, _, hidx⟩
    let ij := (finProdFinEquiv (m := s) (n := s)).symm idx
    simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput] at hidx
    rw [hwire_pair ij.1 ij.2, decide_eq_true_eq] at hidx
    exact ⟨ij.1, ij.2, hidx⟩
  · rintro ⟨i, j, hij⟩
    refine ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
    simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput, finProdFinEquiv.symm_apply_apply]
    rw [hwire_pair i j, decide_eq_true_eq]
    exact hij

/-- Zero-false-positive soundness and exactness on valid group matrices `G` for
`groupSearchPostCircuit`. -/
lemma eval_groupSearchPostCircuit {n s g d k : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hg : 1 ≤ g)
    (hcover : n ≤ g * s)
    (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ)
    (distCirc : BooleanCircuit.Circuit (Fin d ⊕ Fin d))
    (hdist : ∀ u v : Fin d → Bool, distCirc.eval (Sum.elim u v) = decide (dist u v ≤ k))
    (G : Fin g × Fin g → Bool) (z : BlockVar n n d → Bool) :
    ((groupSearchPostCircuit hn s g d distCirc).eval (Sum.elim G z) = true →
      bichromaticClosestPairBool dist k n z = true) ∧
    ((∀ ab : Fin g × Fin g,
        G ab = metricBlockDisjBool dist k s s
          (fun i r ↦ z (Sum.inl (groupPadFin hn s ab.1.val i.val, r)))
          (fun j r ↦ z (Sum.inr (groupPadFin hn s ab.2.val j.val, r)))) →
      (groupSearchPostCircuit hn s g d distCirc).eval (Sum.elim G z) =
        bichromaticClosestPairBool dist k n z) := by
  have hpost_iff := eval_groupSearchPostCircuit_eq_true_iff s hn hg dist distCirc hdist G z
  let rowHasVec : Fin g → Bool := fun a ↦ decide (∃ b : Fin g, G (a, b) = true)
  let aStar : Fin g := firstTrueDefaultIdx hg rowHasVec
  let bStar : Fin g := firstTrueDefaultIdx hg (fun b ↦ G (aStar, b))
  have hsound : (groupSearchPostCircuit hn s g d distCirc).eval (Sum.elim G z) = true →
      bichromaticClosestPairBool dist k n z = true := by
    intro htrue
    rcases hpost_iff.mp htrue with ⟨i, j, hij⟩
    exact (bichromaticClosestPairBool_eq_true_iff dist k n z).mpr ⟨_, _, hij⟩
  refine ⟨hsound, fun hG ↦ ?_⟩
  rw [Bool.eq_iff_iff]
  refine ⟨hsound, fun hclose ↦ ?_⟩
  rcases (bichromaticClosestPairBool_eq_true_iff dist k n z).mp hclose with ⟨i₀, j₀, hij₀⟩
  have ha₀_lt : i₀.val / s < g :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le i₀.isLt (by rw [mul_comm]; exact hcover))
  have hb₀_lt : j₀.val / s < g :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le j₀.isLt (by rw [mul_comm]; exact hcover))
  let a₀ : Fin g := ⟨i₀.val / s, ha₀_lt⟩
  let b₀ : Fin g := ⟨j₀.val / s, hb₀_lt⟩
  let rᵢ : Fin s := ⟨i₀.val % s, Nat.mod_lt _ hs⟩
  let rⱼ : Fin s := ⟨j₀.val % s, Nat.mod_lt _ hs⟩
  have hpad_i : groupPadFin hn s a₀.val rᵢ.val = i₀ := by
    apply Fin.ext
    dsimp only [groupPadFin, a₀, rᵢ]
    have hdiv : i₀.val / s * s + i₀.val % s = i₀.val := by
      rw [mul_comm]; exact Nat.div_add_mod i₀.val s
    rw [hdiv, min_eq_left (by have := i₀.isLt; omega)]
  have hpad_j : groupPadFin hn s b₀.val rⱼ.val = j₀ := by
    apply Fin.ext
    dsimp only [groupPadFin, b₀, rⱼ]
    have hdiv : j₀.val / s * s + j₀.val % s = j₀.val := by
      rw [mul_comm]; exact Nat.div_add_mod j₀.val s
    rw [hdiv, min_eq_left (by have := j₀.isLt; omega)]
  have hGa0b0 : G (a₀, b₀) = true := by
    rw [hG (a₀, b₀), metricBlockDisjBool_eq_true_iff]
    exact ⟨rᵢ, rⱼ, by simpa [hpad_i, hpad_j] using hij₀⟩
  have haStar_has : rowHasVec aStar = true :=
    firstTrueDefaultIdx_true_of_exists hg ⟨a₀, decide_eq_true ⟨b₀, hGa0b0⟩⟩
  have hbStar_has : G (aStar, bStar) = true :=
    firstTrueDefaultIdx_true_of_exists hg (of_decide_eq_true haStar_has)
  rw [hG (aStar, bStar), metricBlockDisjBool_eq_true_iff] at hbStar_has
  exact hpost_iff.mpr hbStar_has

/-! ### General Metric Closest-Pair Reduction from Sparse Polynomial Samplers -/

private lemma nine_tenths_amp_bound {n g : ℕ} (hg_le : g ≤ n) :
    ((g * g : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (21 * (Nat.log 2 (n + 1) + 1) + 1) ≤
      1 / (n + 1 : ℝ) := by
  let L := Nat.log 2 (n + 1) + 1
  have h2L : n + 2 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hn1_le : (n + 1 : ℝ) ≤ (2 : ℝ) ^ L := by
    have : n + 1 ≤ 2 ^ L := by omega
    exact_mod_cast this
  have h97 : (9 / 10 : ℝ) ^ 7 ≤ 1 / 2 := by norm_num
  have hexp_le : (9 / 10 : ℝ) ^ (21 * L + 1) ≤ (9 / 10 : ℝ) ^ (7 * (3 * L)) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hpow_half : (9 / 10 : ℝ) ^ (7 * (3 * L)) ≤ (1 / (2 : ℝ) ^ L) ^ 3 := by
    calc (9 / 10 : ℝ) ^ (7 * (3 * L))
        = ((9 / 10 : ℝ) ^ 7) ^ (3 * L) := pow_mul _ 7 (3 * L)
      _ ≤ (1 / 2 : ℝ) ^ (3 * L) := pow_le_pow_left₀ (by positivity) h97 (3 * L)
      _ = ((1 / 2 : ℝ) ^ L) ^ 3 := by rw [mul_comm 3 L, pow_mul]
      _ = (1 / (2 : ℝ) ^ L) ^ 3 := by rw [one_div_pow]
  have hinv_le : 1 / (2 : ℝ) ^ L ≤ 1 / (n + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hn1_le
  have hg2_le : ((g * g : ℕ) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
    have hnat : g * g ≤ (n + 1) ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  calc ((g * g : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (21 * L + 1)
      ≤ (n + 1 : ℝ) ^ 2 * (1 / (n + 1 : ℝ)) ^ 3 := by
        refine mul_le_mul hg2_le ?_ (by positivity) (by positivity)
        exact hexp_le.trans (hpow_half.trans (pow_le_pow_left₀ (by positivity) hinv_le 3))
    _ = 1 / (n + 1 : ℝ) := by
        rw [one_div_pow]
        field_simp [hn1_pos.ne']

private lemma toReal_uniformCoin_mono {m : ℕ} {S T : Set (Fin m → Bool)} (hST : S ⊆ T) :
    ((uniformPMF (Fin m → Bool)).toOuterMeasure S).toReal ≤
      ((uniformPMF (Fin m → Bool)).toOuterMeasure T).toReal := by
  classical
  rw [toReal_toOuterMeasure_uniformCoin, toReal_toOuterMeasure_uniformCoin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hST (Finset.mem_filter.mp hr).2⟩

/-- General metric closest-pair reduction: suppose `(s, s)` metric block disjunction has a
fair-coin sparse multilinear polynomial sampler `samp` over a support family `𝒰` of size `M` with
$M^{10} \le g = \lceil n / s \rceil$ and pointwise error at most $1/3$, and `distCirc` decides
`dist u v ≤ k`. Then Bichromatic $M$-Metric Closest Pair on $n$ points has a high-probability
randomized De Morgan circuit of size
$O(\log n \cdot (S_{\mathrm{samp}} + g^2 \log^6 g + s d g M) + s^2 S_{\mathrm{dist}})$ with error
at most $1 / (n + 1)$. -/
theorem hasRandCircuitSize_bichromaticClosestPair_of_sampler {n s d k C M : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s)
    (dist : (Fin d → Bool) → (Fin d → Bool) → ℕ)
    (distCirc : BooleanCircuit.Circuit (Fin d ⊕ Fin d))
    (hdist : ∀ u v : Fin d → Bool, distCirc.eval (Sum.elim u v) = decide (dist u v ≤ k))
    (hm : M ^ 10 ≤ (n + s - 1) / s)
    (𝒰 : Fin M → Finset (Fin s × Fin d) × Finset (Fin s × Fin d))
    (samp : BooleanCircuit.MultiCircuit (Fin C) (Fin M))
    (hsamp_acc : ∀ z : BlockVar s s d → Bool,
      3 * (Finset.univ.filter fun c : Fin C → Bool ↦
        zmod2ToBool (∑ u : Fin M,
          boolBit (ZMod 2) (samp.eval c u) *
            (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z (Sum.inl a))) *
            (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z (Sum.inr b)))) ≠
          metricBlockDisjBool dist k s s
            (fun i r ↦ z (Sum.inl (i, r))) (fun j r ↦ z (Sum.inr (j, r)))).card ≤
        Fintype.card (Fin C → Bool)) :
    let g := (n + s - 1) / s
    let t := 21 * (Nat.log 2 (n + 1) + 1)
    let S_single := samp.size +
      200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d) + 1) * g * M
    HasRandCircuitSize (bichromaticClosestPairBool dist k n)
      ((2 * t + 1) * S_single + 2 * (g * g) * (2 * t + 2) ^ 2 +
        16 * g ^ 2 + 10 * g * s * d + s ^ 2 * (distCirc.size + 1))
      (1 / (n + 1 : ℝ)) := by
  intro g t S_single
  have hg_cover : n ≤ g * s := by
    change n ≤ ((n + s - 1) / s) * s
    rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs
    omega
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    rw [h0, zero_mul] at hg_cover
    omega
  have hg_le_n : g ≤ n := by
    dsimp only [g]
    refine Nat.div_le_of_le_mul ?_
    have h1 : n + s ≤ s * n + 1 := by nlinarith
    omega
  let trueMat : (BlockVar n n d → Bool) → (Fin g × Fin g → Bool) := fun z ab ↦
    metricBlockDisjBool dist k s s
      (fun i r ↦ z (Sum.inl (groupPadFin hn s ab.1.val i.val, r)))
      (fun j r ↦ z (Sum.inr (groupPadFin hn s ab.2.val j.val, r)))
  have hsingle : HasPointwiseRandMultiCircuitSize trueMat S_single (1 / 3) := by
    let singleCirc : BooleanCircuit.MultiCircuit (BlockVar n n d ⊕ Fin C) (Fin g × Fin g) :=
      ((samp.mapInput Sum.inr).pair ((groupPadProj hn s g d).mapInput Sum.inl)).comp
        (varPolyRectEvalCircuit g M 𝒰)
    refine ⟨by norm_num, C, singleCirc, ?_, fun z ab ↦ ?_⟩
    · simp only [singleCirc, BooleanCircuit.MultiCircuit.size_comp,
        BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapInput,
        groupPadProj, BooleanCircuit.MultiCircuit.size_relabel, add_zero]
      have hv := size_varPolyRectEvalCircuit_le g M 𝒰
      simp only [Fintype.card_prod, Fintype.card_fin] at hv
      dsimp only [S_single]
      linarith
    · classical
      rw [toReal_toOuterMeasure_uniformCoin]
      change ((Finset.univ.filter fun c : Fin C → Bool ↦
          singleCirc.eval (Sum.elim z c) ab ≠ trueMat z ab).card : ℝ) / (2 ^ C : ℝ) ≤ 1 / 3
      let z_ab : BlockVar s s d → Bool := fun w ↦
        match w with
        | Sum.inl (i, r) => z (Sum.inl (groupPadFin hn s ab.1.val i.val, r))
        | Sum.inr (j, r) => z (Sum.inr (groupPadFin hn s ab.2.val j.val, r))
      have heval_c : ∀ c : Fin C → Bool,
          singleCirc.eval (Sum.elim z c) ab =
            zmod2ToBool (∑ u : Fin M,
              boolBit (ZMod 2) (samp.eval c u) *
                (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z_ab (Sum.inl a))) *
                (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z_ab (Sum.inr b)))) := by
        intro c
        simp only [singleCirc, BooleanCircuit.MultiCircuit.eval_comp]
        have hin : ∀ w, ((samp.mapInput Sum.inr).pair
            ((groupPadProj hn s g d).mapInput Sum.inl)).eval (Sum.elim z c) w =
            Sum.elim (samp.eval c)
              (Sum.elim (fun p : Fin g × (Fin s × Fin d) ↦
                  z (Sum.inl (groupPadFin hn s p.1.val p.2.1.val, p.2.2)))
                (fun p : Fin g × (Fin s × Fin d) ↦
                  z (Sum.inr (groupPadFin hn s p.1.val p.2.1.val, p.2.2)))) w := by
          rintro (u | (p | p)) <;> simp [groupPadProj]
        rw [funext hin, eval_varPolyRectEvalCircuit g M hm]
      have hbad := hsamp_acc z_ab
      have hfilt_le : (Finset.univ.filter fun c : Fin C → Bool ↦
          singleCirc.eval (Sum.elim z c) ab ≠ trueMat z ab).card ≤
          (Finset.univ.filter fun c : Fin C → Bool ↦
            zmod2ToBool (∑ u : Fin M,
              boolBit (ZMod 2) (samp.eval c u) *
                (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z_ab (Sum.inl a))) *
                (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z_ab (Sum.inr b)))) ≠
              metricBlockDisjBool dist k s s
                (fun i r ↦ z_ab (Sum.inl (i, r))) (fun j r ↦ z_ab (Sum.inr (j, r)))).card := by
        refine le_of_eq (congrArg Finset.card ?_)
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_c c, trueMat, z_ab]
      have hcard_c : Fintype.card (Fin C → Bool) = 2 ^ C := by simp
      rw [hcard_c] at hbad
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ C : ℝ))]
      have hnat : 3 * (Finset.univ.filter fun c : Fin C → Bool ↦
          singleCirc.eval (Sum.elim z c) ab ≠ trueMat z ab).card ≤ 2 ^ C :=
        (Nat.mul_le_mul_left 3 hfilt_le).trans hbad
      have hreal : 3 * ((Finset.univ.filter fun c : Fin C → Bool ↦
          singleCirc.eval (Sum.elim z c) ab ≠ trueMat z ab).card : ℝ) ≤ (2 ^ C : ℝ) := by
        exact_mod_cast hnat
      linarith
  have hamp := hsingle.amplify_majority le_rfl t
  simp only [Fintype.card_prod, Fintype.card_fin] at hamp
  rcases hamp with ⟨_, m_amp, C_amp, hsize_amp, herr_amp⟩
  let postCirc := groupSearchPostCircuit hn s g d distCirc
  let finalCirc : BooleanCircuit.MultiCircuit (BlockVar n n d ⊕ Fin m_amp) Unit :=
    (C_amp.pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).comp
      (BooleanCircuit.MultiCircuit.ofCircuit postCirc)
  refine ⟨by positivity, m_amp, finalCirc, ?_, fun z ↦ ?_⟩
  · simp only [finalCirc, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_ofCircuit, BooleanCircuit.MultiCircuit.size_pair,
      BooleanCircuit.MultiCircuit.size_relabel, add_zero]
    dsimp only [postCirc]
    have hp := size_groupSearchPostCircuit_le hn s g d distCirc
    nlinarith
  · refine (toReal_uniformCoin_mono fun r hr ↦ ?_).trans
      ((herr_amp z).trans (nine_tenths_amp_bound hg_le_n))
    intro hmat_eq
    apply hr
    ext ⟨⟩
    simp only [finalCirc, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_ofCircuit]
    have hin : (C_amp.pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).eval (Sum.elim z r) =
        Sum.elim (trueMat z) z := by
      ext (ab | w)
      · rw [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl]
        exact congrFun hmat_eq ab
      · simp
    rw [hin]
    exact (eval_groupSearchPostCircuit hn hs hg_pos hg_cover dist distCirc hdist
      (trueMat z) z).2 (fun _ ↦ rfl)

end Computability
