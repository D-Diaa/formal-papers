module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Combinatorics.Additive.GkstMatchingCut

/-!
# Binary Entropy Inequality, Matching-Cut Bound, and `𝔽₂`-Span Dimension Bound

This module establishes:
1. The elementary binary entropy inequality
   `s + (1 / 2) * s * log₂ s + (1 / 2) * (N - s) * log₂ (N - s) ≤ (1 / 2) * N * log₂ N`
   for `0 ≤ s ≤ N / 2`.
2. The matching-cut bound: if `M_i` are matchings on a finite vertex set `V` and
   `φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}` on every edge `{u, v} ∈ M_i`, then
   `∑ i, |M_i| ≤ (1 / 2) * |V| * log₂ |V|`.
3. The `𝔽₂`-span dimension bound: if `A, B, C` are finite subsets of an `𝔽₂`-vector space and
   every `z ∈ C` has at least `m > 0` representations `a + b = z` with `(a, b) ∈ E ⊆ A × B`, then
   `finrank (ZMod 2) (span (ZMod 2) C) ≤ ((|A| + |B|) / (2 * m)) * log₂ (|A| + |B|)`.
-/

/-! ### Section 1: Binary Entropy Inequality -/

/-- Tangent-line lower bound `a - c ≤ a * log a - a * log c` for `0 ≤ a` and `0 < c`. -/
lemma mul_log_sub_mul_log_ge (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    a - c ≤ a * Real.log a - a * Real.log c := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hc ha_pos)
    rw [Real.log_div hc.ne' ha_pos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h ha_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul
    linarith

/-- Convexity of `x ↦ x * log x` on `[0, ∞)`. -/
lemma mul_log_convex_comb (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) ≤
      (1 - t) * (a * Real.log a) + t * (b * Real.log b) := by
  set c := (1 - t) * a + t * b with hc_def
  have h1t : 0 ≤ 1 - t := by linarith
  have hta : 0 ≤ (1 - t) * a := mul_nonneg h1t ha
  have htb : 0 ≤ t * b := mul_nonneg ht0 hb
  have hc0 : 0 ≤ c := add_nonneg hta htb
  rcases hc0.eq_or_lt with hc_eq | hc_pos
  · have h1 : (1 - t) * a = 0 := by linarith
    have h2 : t * b = 0 := by linarith
    rw [← hc_eq, zero_mul]
    have h3 : (1 - t) * (a * Real.log a) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have h4 : t * (b * Real.log b) = 0 := by rw [← mul_assoc, h2, zero_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge a c ha hc_pos) h1t
    have h2 := mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge b c hb hc_pos) ht0
    have hsum : (1 - t) * (a - c) + t * (b - c) = 0 := by rw [hc_def]; ring
    have hrhs : (1 - t) * (a * Real.log a - a * Real.log c) +
        t * (b * Real.log b - b * Real.log c) =
        (1 - t) * (a * Real.log a) + t * (b * Real.log b) - c * Real.log c := by
      rw [hc_def]; ring
    linarith

/-- Upper bound `(1 - p) * log (1 - p) ≤ - p * log 2` for `0 ≤ p ≤ 1 / 2`. -/
lemma one_sub_mul_log_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (1 - p) * Real.log (1 - p) ≤ -p * Real.log 2 := by
  have h := mul_log_convex_comb 1 (1 / 2) (2 * p) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have h1 : (1 - 2 * p) * 1 + 2 * p * (1 / 2) = 1 - p := by ring
  rw [h1, Real.log_one, one_div, Real.log_inv] at h
  exact h.trans_eq (by ring)

/-- Upper bound `p * log p ≤ - p * log 2` for `0 ≤ p ≤ 1 / 2`. -/
lemma mul_log_le_neg_mul_log_two (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    p * Real.log p ≤ -p * Real.log 2 := by
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp
  · have hlog : Real.log p ≤ -Real.log 2 := by
      calc Real.log p ≤ Real.log (1 / 2) := Real.log_le_log hp hp1
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
    have := mul_le_mul_of_nonneg_left hlog hp.le
    linarith

/-- Unit-interval form of the binary entropy inequality:
`2 * p + p * log₂ p + (1 - p) * log₂ (1 - p) ≤ 0` for `0 ≤ p ≤ 1 / 2`. -/
lemma binary_entropy_unit_ineq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    2 * p + p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) ≤ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := mul_log_le_neg_mul_log_two p hp0 hp1
  have h2 := one_sub_mul_log_le p hp0 hp1
  have hsum : 2 * p * Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) ≤ 0 := by
    linarith
  have hdiv :
      (2 * p * Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsum hlog2.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne', mul_div_assoc, mul_div_assoc] at hdiv
  simpa only [Real.logb] using hdiv

/-- Binary entropy inequality: for `0 ≤ s ≤ N / 2`,
`s + (1 / 2) * s * log₂ s + (1 / 2) * (N - s) * log₂ (N - s) ≤ (1 / 2) * N * log₂ N`. -/
theorem binary_entropy_ineq (s N : ℝ) (hs0 : 0 ≤ s) (hsN : s ≤ N / 2) :
    s + (1 / 2 : ℝ) * s * Real.logb 2 s + (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) ≤
      (1 / 2 : ℝ) * N * Real.logb 2 N := by
  by_cases hs : s = 0
  · simp [hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hN_pos : 0 < N := by linarith
    have hNs_pos : 0 < N - s := by linarith
    have hp0 : 0 ≤ s / N := div_nonneg hs0 hN_pos.le
    have hp1 : s / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN_pos]
      linarith
    have hunit := binary_entropy_unit_ineq (s / N) hp0 hp1
    have h1sub : 1 - s / N = (N - s) / N := by
      field_simp [hN_pos.ne']
    rw [h1sub, Real.logb_div hs_pos.ne' hN_pos.ne', Real.logb_div hNs_pos.ne' hN_pos.ne'] at hunit
    have hmul : (N / 2) * (2 * (s / N) + s / N * (Real.logb 2 s - Real.logb 2 N) +
        (N - s) / N * (Real.logb 2 (N - s) - Real.logb 2 N)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hunit
    have hident : (N / 2) * (2 * (s / N) + s / N * (Real.logb 2 s - Real.logb 2 N) +
        (N - s) / N * (Real.logb 2 (N - s) - Real.logb 2 N)) =
        s + (1 / 2 : ℝ) * s * Real.logb 2 s + (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) -
        (1 / 2 : ℝ) * N * Real.logb 2 N := by
      field_simp [hN_pos.ne']
      ring
    linarith

/-- Nonnegativity of `(1 / 2) * n * log₂ n` for every natural number `n`. -/
lemma nat_mul_logb_two_nonneg (n : ℕ) :
    0 ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < n + 2)
    have hlog : 0 < Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
      Real.logb_pos (by norm_num) h1
    positivity

/-! ### Section 2: Matchings and `𝔽₂`-Cut Bound -/

/-- A finite set of unordered pairs `M : Finset (Sym2 V)` is a matching on `V` if every edge is
non-diagonal (connects two distinct vertices) and distinct edges share no vertex. -/
def IsMatching {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- Any subset of a matching is a matching. -/
lemma IsMatching.subset {V : Type*} {M : Finset (Sym2 V)} (M' : Finset (Sym2 V))
    (hM : IsMatching M) (hsub : M' ⊆ M) : IsMatching M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

/-- The empty set of edges is a matching. -/
lemma isMatching_empty {V : Type*} : IsMatching (∅ : Finset (Sym2 V)) :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- If every edge of a matching `M` contains at least one vertex in `T`, then `|M| ≤ |T|`. -/
lemma card_le_card_of_isMatching_of_exists_mem {V : Type*} (M : Finset (Sym2 V))
    (T : Finset V) (hM : IsMatching M) (hT : ∀ e ∈ M, ∃ v ∈ e, v ∈ T) :
    M.card ≤ T.card := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  · obtain ⟨v₀, _, _⟩ := hT e₀ he₀
    let f : Sym2 V → V := fun e =>
      if h : e ∈ M then (hT e h).choose else v₀
    refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hf => ?_)
    · simp only [Finset.mem_coe] at he ⊢
      simpa only [f, dite_eq_left he] using (hT e he).choose_spec.2
    · simp only [Finset.mem_coe] at he₁ he₂
      simp only [f, dite_eq_left he₁, dite_eq_left he₂] at hf
      by_contra hne
      exact hM.2 e₁ he₁ e₂ he₂ hne _
        ⟨(hT e₁ he₁).choose_spec.1, by rw [hf]; exact (hT e₂ he₂).choose_spec.1⟩

/-- Every element of `ZMod 2` is either `0` or `1`. -/
lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- In `ZMod 2`, `x + y = 1` iff one of `x, y` is `0` and the other is `1`. -/
lemma zmod_two_add_eq_one_iff (x y : ZMod 2) :
    x + y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  revert x y; decide

/-- In `ZMod 2`, `x + y = 0` iff `x = y`. -/
lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

/-- A `ZMod 2`-valued function partitions a finite set `S` into its `0`- and `1`-fibers. -/
lemma cut_partition_card_add {V : Type*} (S : Finset V) (f : V → ZMod 2) :
    (S.filter (fun v => f v = 0)).card + (S.filter (fun v => f v = 1)).card = S.card := by
  have h : S.filter (fun v => f v = 1) = S.filter (fun v => ¬ f v = 0) := by
    refine Finset.filter_congr fun v _ => ?_
    rcases zmod_two_eq_zero_or_one (f v) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [h]
  exact Finset.card_filter_add_card_filter_not (fun v => f v = 0)

/-- An edge in `S` whose endpoints sum to `1` under `f : V → ZMod 2` meets both fibers of `f`. -/
lemma cut_edge_exists_mem_both {V : Type*} (S : Finset V) (f : V → ZMod 2) (e : Sym2 V)
    (heS : ∀ v ∈ e, v ∈ S) (hcut : ∀ u v, s(u, v) = e → f u + f v = 1) :
    (∃ v ∈ e, v ∈ S.filter (fun v => f v = 0)) ∧
      (∃ v ∈ e, v ∈ S.filter (fun v => f v = 1)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
    have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
    rcases (zmod_two_add_eq_one_iff (f u) (f v)).mp (hcut u v rfl) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨huS, hu⟩⟩,
        ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩⟩
    · exact ⟨⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩,
        ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨huS, hu⟩⟩⟩

/-- If every edge of `M` lies in `S` and its endpoints sum to `0` under `f : V → ZMod 2`, then
`M` splits disjointly into edges inside the `0`-fiber and edges inside the `1`-fiber. -/
lemma monochromatic_matching_card_split {V : Type*} [DecidableEq V] (S : Finset V)
    (M : Finset (Sym2 V)) (f : V → ZMod 2)
    (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S)
    (hmono : ∀ u v, s(u, v) ∈ M → f u + f v = 0) :
    M.card =
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0))).card +
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))).card := by
  have hdisj : Disjoint
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0)))
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))) := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    rw [Finset.mem_filter] at he0 he1
    refine Sym2.inductionOn e (fun u v h0 h1 => ?_) he0.2 he1.2
    have hu0 : u ∈ S.filter (fun w => f w = 0) :=
      h0 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
    have hu1 : u ∈ S.filter (fun w => f w = 1) :=
      h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
    rw [Finset.mem_filter] at hu0 hu1
    have h01 : (0 : ZMod 2) = 1 := hu0.2.symm.trans hu1.2
    exact zero_ne_one h01
  have hunion :
      M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0)) ∪
      M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1)) = M := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      refine Sym2.inductionOn e (fun u v huv => ?_) he
      have hfg : f u = f v := (zmod_two_add_eq_zero_iff (f u) (f v)).mp (hmono u v huv)
      rcases zmod_two_eq_zero_or_one (f u) with h0 | h1
      · left
        refine ⟨huv, fun w hw => ?_⟩
        rw [Sym2.mem_toFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨hMS _ huv w hw, ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact h0
        · exact hfg.symm.trans h0
      · right
        refine ⟨huv, fun w hw => ?_⟩
        rw [Sym2.mem_toFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨hMS _ huv w hw, ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact h1
        · exact hfg.symm.trans h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Matching-cut bound on a finite vertex subset `S ⊆ V`: if `M_i` are matchings supported on `S`
and `φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}` on every edge `{u, v} ∈ M_i`, then
`∑ i, |M_i| ≤ (1 / 2) * |S| * log₂ |S|`. -/
theorem gkst_matching_cut_finset {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset V) (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2)
    (hM : ∀ i, IsMatching (M i))
    (hMS : ∀ i, ∀ e ∈ M i, ∀ v ∈ e, v ∈ S)
    (hcut : ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then 1 else 0) :
    ∑ i : ι, ((M i).card : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S M with
  | ind n ih =>
    rw [← hn]
    by_cases hne : ∃ i₀, (M i₀).Nonempty
    · rcases hne with ⟨i₀, hM0⟩
      let S₀ := S.filter (fun v => φ i₀ v = 0)
      let S₁ := S.filter (fun v => φ i₀ v = 1)
      have hcard : S₀.card + S₁.card = S.card := cut_partition_card_add S (φ i₀)
      have hboth : ∀ e ∈ M i₀, (∃ v ∈ e, v ∈ S₀) ∧ (∃ v ∈ e, v ∈ S₁) := by
        intro e he
        refine cut_edge_exists_mem_both S (φ i₀) e (hMS i₀ e he) (fun u v huv => ?_)
        have := hcut i₀ i₀ u v (huv.symm ▸ he)
        simpa using this
      have hM0_le0 : (M i₀).card ≤ S₀.card :=
        card_le_card_of_isMatching_of_exists_mem (M i₀) S₀ (hM i₀) (fun e he => (hboth e he).1)
      have hM0_le1 : (M i₀).card ≤ S₁.card :=
        card_le_card_of_isMatching_of_exists_mem (M i₀) S₁ (hM i₀) (fun e he => (hboth e he).2)
      have hM0_pos : 0 < (M i₀).card := Finset.Nonempty.card_pos hM0
      have hS₀_lt : S₀.card < n := by omega
      have hS₁_lt : S₁.card < n := by omega
      let M₀ : ι → Finset (Sym2 V) :=
        fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ S₀)
      let M₁ : ι → Finset (Sym2 V) :=
        fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ S₁)
      have hih0 : ∑ i : ι, ((M₀ i).card : ℝ) ≤
          (1 / 2 : ℝ) * (S₀.card : ℝ) * Real.logb 2 (S₀.card : ℝ) := by
        refine ih S₀.card hS₀_lt S₀ M₀ ?_ ?_ ?_ rfl
        · intro i
          dsimp only [M₀]
          split_ifs
          · exact isMatching_empty
          · exact (hM i).subset _ (Finset.filter_subset _ _)
        · intro i e he v hv
          dsimp only [M₀] at he
          split_ifs at he
          · exact absurd he (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hv)
        · intro i j u v huv
          dsimp only [M₀] at huv
          split_ifs at huv
          · exact absurd huv (Finset.notMem_empty _)
          · exact hcut i j u v (Finset.mem_filter.mp huv).1
      have hih1 : ∑ i : ι, ((M₁ i).card : ℝ) ≤
          (1 / 2 : ℝ) * (S₁.card : ℝ) * Real.logb 2 (S₁.card : ℝ) := by
        refine ih S₁.card hS₁_lt S₁ M₁ ?_ ?_ ?_ rfl
        · intro i
          dsimp only [M₁]
          split_ifs
          · exact isMatching_empty
          · exact (hM i).subset _ (Finset.filter_subset _ _)
        · intro i e he v hv
          dsimp only [M₁] at he
          split_ifs at he
          · exact absurd he (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hv)
        · intro i j u v huv
          dsimp only [M₁] at huv
          split_ifs at huv
          · exact absurd huv (Finset.notMem_empty _)
          · exact hcut i j u v (Finset.mem_filter.mp huv).1
      have hsum : ∑ i : ι, ((M i).card : ℝ) =
          ((M i₀).card : ℝ) + ∑ i : ι, ((M₀ i).card : ℝ) + ∑ i : ι, ((M₁ i).card : ℝ) := by
        have hpt : ∀ i : ι, ((M i).card : ℝ) =
            (if i = i₀ then ((M i₀).card : ℝ) else 0) + ((M₀ i).card : ℝ) + ((M₁ i).card : ℝ) := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            simp [M₀, M₁]
          · simp only [ite_eq_right hi, zero_add, M₀, M₁]
            have hsplit := monochromatic_matching_card_split S (M i) (φ i₀) (hMS i)
              (fun u v huv => by
                have := hcut i i₀ u v huv
                simpa [hi] using this)
            exact_mod_cast hsplit
        calc
          ∑ i : ι, ((M i).card : ℝ)
              = ∑ i : ι, ((if i = i₀ then ((M i₀).card : ℝ) else 0) +
                  ((M₀ i).card : ℝ) + ((M₁ i).card : ℝ)) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
          _ = (∑ i : ι, (if i = i₀ then ((M i₀).card : ℝ) else 0)) +
                (∑ i : ι, ((M₀ i).card : ℝ)) + (∑ i : ι, ((M₁ i).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = ((M i₀).card : ℝ) + ∑ i : ι, ((M₀ i).card : ℝ) + ∑ i : ι, ((M₁ i).card : ℝ) := by
            simp
      have hcard_real : (S₀.card : ℝ) + (S₁.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hcard
      have hM0_le0_real : ((M i₀).card : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hM0_le0
      have hM0_le1_real : ((M i₀).card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hM0_le1
      rcases le_total S₀.card S₁.card with hle | hle
      · have hle_real : (S₀.card : ℝ) ≤ (S.card : ℝ) / 2 := by
          have : (S₀.card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hle
          linarith
        have hent := binary_entropy_ineq (S₀.card : ℝ) (S.card : ℝ) (Nat.cast_nonneg _) hle_real
        have hsub : (S.card : ℝ) - (S₀.card : ℝ) = (S₁.card : ℝ) := by linarith
        rw [hsub] at hent
        linarith
      · have hle_real : (S₁.card : ℝ) ≤ (S.card : ℝ) / 2 := by
          have : (S₁.card : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hle
          linarith
        have hent := binary_entropy_ineq (S₁.card : ℝ) (S.card : ℝ) (Nat.cast_nonneg _) hle_real
        have hsub : (S.card : ℝ) - (S₁.card : ℝ) = (S₀.card : ℝ) := by linarith
        rw [hsub] at hent
        linarith
    · push Not at hne
      have hzero : ∑ i : ι, ((M i).card : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [hne i]
      rw [hzero]
      exact nat_mul_logb_two_nonneg S.card

/-- Matching-cut bound on a finite vertex type `V`: if `M_i` are matchings on `V` and
`φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}` on every edge `{u, v} ∈ M_i`, then
`∑ i, |M_i| ≤ (1 / 2) * |V| * log₂ |V|`. -/
theorem gkst_matching_cut {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2)
    (hM : ∀ i, IsMatching (M i))
    (hcut : ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then 1 else 0) :
    ∑ i : ι, ((M i).card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by
  simpa only [Finset.card_univ] using
    gkst_matching_cut_finset (Finset.univ : Finset V) M φ hM
      (fun _ _ _ v _ => Finset.mem_univ v) hcut

/-! ### Section 3: `𝔽₂`-Span Dimension Bound Corollary -/

/-- Any finite linearly independent subset `B₀` of an `𝔽₂`-vector space admits dual linear
functionals `ψ : B₀ → (W →ₗ[ZMod 2] ZMod 2)` with `ψ j i = δ_{i, j}`. -/
lemma exists_dual_functionals_of_linearIndependent {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (B₀ : Finset W) (hli : LinearIndependent (ZMod 2) (Subtype.val : B₀ → W)) :
    ∃ ψ : B₀ → (W →ₗ[ZMod 2] ZMod 2),
      ∀ i j : B₀, ψ j i.1 = if i = j then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Submodule (ZMod 2) W := Submodule.span (ZMod 2) (Set.range (Subtype.val : B₀ → W))
  let b := Module.Basis.span hli
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  refine ⟨fun j => (b.coord j).comp π, fun i j => ?_⟩
  have hπi : π i.1 = b i := by
    simpa [b, Module.Basis.span_apply] using LinearMap.congr_fun hπ (b i)
  simp [hπi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Any finite subset `C` of an `𝔽₂`-vector space contains a linearly independent subset `B₀ ⊆ C`
whose cardinality equals `finrank (ZMod 2) (span (ZMod 2) C)`. -/
lemma exists_finset_basis_of_span {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (C : Finset W) :
    ∃ B₀ : Finset W, B₀ ⊆ C ∧
      LinearIndependent (ZMod 2) (Subtype.val : B₀ → W) ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (C : Set W)) = B₀.card := by
  classical
  obtain ⟨b, hbC, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (C : Set W)
  have hb_fin : b.Finite := C.finite_toSet.subset hbC
  let B₀ : Finset W := hb_fin.toFinset
  have hB₀_sub : B₀ ⊆ C := by
    intro x hx
    exact hbC (hb_fin.mem_toFinset.mp hx)
  have hB₀_li : LinearIndependent (ZMod 2) (Subtype.val : B₀ → W) := by
    let e : B₀ ≃ b := Equiv.subtypeEquivRight (fun x => hb_fin.mem_toFinset)
    exact hli.comp e e.injective
  have hrange : Set.range (Subtype.val : B₀ → W) = b := by
    ext x
    simp [B₀]
  refine ⟨B₀, hB₀_sub, hB₀_li, ?_⟩
  rw [← hspan, ← hrange, finrank_span_eq_card hB₀_li, Fintype.card_coe]

/-- The bipartite edge set in `W ⊕ W` formed by all pairs `(a, b) ∈ E` with `a + b = z`. -/
def repMatching {W : Type*} [Add W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) : Finset (Sym2 (W ⊕ W)) :=
  (E.filter (fun p => p.1 + p.2 = z)).image (fun p => s(Sum.inl p.1, Sum.inr p.2))

/-- For any `E : Finset (W × W)` and `z : W` in an additive group `W`, `repMatching E z` is a
matching on `W ⊕ W`. -/
lemma isMatching_repMatching {W : Type*} [AddCommGroup W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) : IsMatching (repMatching E z) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [repMatching, Finset.mem_image, Finset.mem_filter] at he
    rcases he with ⟨⟨a, b⟩, _, rfl⟩
    simp
  · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    simp only [repMatching, Finset.mem_image, Finset.mem_filter] at he₁ he₂
    rcases he₁ with ⟨⟨a₁, b₁⟩, ⟨_, h₁⟩, rfl⟩
    rcases he₂ with ⟨⟨a₂, b₂⟩, ⟨_, h₂⟩, rfl⟩
    simp only [Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
    · cases h
      have hb : b₁ = b₂ := add_left_cancel (h₁.trans h₂.symm)
      subst hb
      exact hne rfl
    · cases h
    · cases h
    · cases h
      have ha : a₁ = a₂ := add_right_cancel (h₁.trans h₂.symm)
      subst ha
      exact hne rfl

/-- If `E ⊆ A ×ˢ B`, then every edge of `repMatching E z` has both endpoints in `A.disjSum B`. -/
lemma repMatching_subset_disjSum {W : Type*} [Add W] [DecidableEq W]
    (A B : Finset W) (E : Finset (W × W)) (hE : E ⊆ A ×ˢ B) (z : W) :
    ∀ e ∈ repMatching E z, ∀ v ∈ e, v ∈ A.disjSum B := by
  intro e he v hv
  simp only [repMatching, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ⟨p, ⟨hpE, _⟩, rfl⟩
  have hpAB := Finset.mem_product.mp (hE hpE)
  simp only [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact Finset.inl_mem_disjSum.mpr hpAB.1
  · exact Finset.inr_mem_disjSum.mpr hpAB.2

/-- The cardinality of `repMatching E z` equals the number of representations `(a,
    b) ∈ E` of `z`. -/
lemma card_repMatching {W : Type*} [Add W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) :
    (repMatching E z).card = (E.filter (fun p => p.1 + p.2 = z)).card := by
  unfold repMatching
  apply Finset.card_image_of_injective
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
  exact Prod.ext h.1 h.2

/-- Evaluating `Sum.elim ψ ψ` on the endpoints of an edge in `repMatching E z` yields `ψ z`. -/
lemma repMatching_cut_eval {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) (ψ : W →ₗ[ZMod 2] ZMod 2)
    (u v : W ⊕ W) (huv : s(u, v) ∈ repMatching E z) :
    Sum.elim ψ ψ u + Sum.elim ψ ψ v = ψ z := by
  rcases Finset.mem_image.mp huv with ⟨⟨a, b⟩, hab, heq⟩
  rw [Finset.mem_filter] at hab
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [← hab.2, map_add]
  · simp [← hab.2, map_add, add_comm]

/-- `𝔽₂`-span dimension bound: if `A, B, C` are finite subsets of an `𝔽₂`-vector space `W`,
`E ⊆ A ×ˢ B`, and every `z ∈ C` has at least `m > 0` representations `a + b = z` in `E`, then
`finrank (ZMod 2) (span (ZMod 2) C) ≤ ((|A| + |B|) / (2 * m)) * log₂ (|A| + |B|)`. -/
theorem finrank_span_le_of_bipartite_representations {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (A B C : Finset W) (E : Finset (W × W)) (m : ℕ)
    (hm : 0 < m)
    (hE : E ⊆ A ×ˢ B)
    (hrep : ∀ z ∈ C, m ≤ (E.filter (fun p => p.1 + p.2 = z)).card) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (C : Set W)) : ℝ) ≤
      (((A.card : ℝ) + (B.card : ℝ)) / (2 * (m : ℝ))) *
        Real.logb 2 ((A.card : ℝ) + (B.card : ℝ)) := by
  obtain ⟨B₀, hB₀C, hli, hrank⟩ := exists_finset_basis_of_span C
  obtain ⟨ψ, hψ⟩ := exists_dual_functionals_of_linearIndependent B₀ hli
  have hbound :=
    gkst_matching_cut_finset (A.disjSum B)
      (fun i : B₀ => repMatching E i.1)
      (fun j : B₀ => Sum.elim (ψ j) (ψ j))
      (fun i => isMatching_repMatching E i.1)
      (fun i => repMatching_subset_disjSum A B E hE i.1)
      (fun i j u v huv => by
        rw [repMatching_cut_eval E i.1 (ψ j) u v huv, hψ i j])
  have hlower : (B₀.card : ℝ) * (m : ℝ) ≤ ∑ i : B₀, ((repMatching E i.1).card : ℝ) := by
    have hsum : (B₀.card : ℝ) * (m : ℝ) = ∑ _i : B₀, (m : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [card_repMatching]
    exact_mod_cast hrep i.1 (hB₀C i.2)
  have hcomb : (B₀.card : ℝ) * (m : ℝ) ≤
      (1 / 2 : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) *
        Real.logb 2 ((A.card : ℝ) + (B.card : ℝ)) := by
    have hcard : ((A.disjSum B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      rw [Finset.card_disjSum, Nat.cast_add]
    rw [hcard] at hbound
    exact hlower.trans hbound
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [hrank]
  have hrhs :
      (((A.card : ℝ) + (B.card : ℝ)) / (2 * (m : ℝ))) *
          Real.logb 2 ((A.card : ℝ) + (B.card : ℝ)) =
        ((1 / 2 : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) *
          Real.logb 2 ((A.card : ℝ) + (B.card : ℝ))) / (m : ℝ) := by
    ring
  rw [hrhs, le_div_iff₀ hm_pos]
  exact hcomb

end PaperLib.Combinatorics.Additive.GkstMatchingCut
