module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.FlowDuality

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic $K$-Phase Region Growing and Leighton–Rao Log-Log Flow-Cut Bound

This module proves the deterministic $K$-phase ball-growing dual bound used in the
Harrelson–Hildrum–Rao (`[HHR03]`) hierarchical oblivious-routing proof:

- `PaperLib.SimpleGraph.weightedDist_avg_le_of_log_cut_bound`: on a finite connected simple graph
  `H` with nonnegative vertex weights `q` (total `Q > 0`) satisfying the logarithmic cut bound
  `β * q(S) * log (2 Q / q(S)) ≤ |∂_H S|` for every cut `S` with `0 < q(S) ≤ Q / 2` and minimum
  positive weight bound `Q / 2^(2^K) < q(u)`, every nonnegative edge-length function `ℓ` satisfies
  `∑ u, ∑ v, (q u * q v / Q) * weightedDist H ℓ u v ≤ (96 * K / β) * ∑ e ∈ H.edgeFinset, ℓ e`.

The proof is completely elementary and deterministic, requiring neither probability nor calculus:
Case A (heavy ball of radius `dbar / 4`) uses level-set cut decomposition
(`sum_mul_le_of_cut_bound`), and Case B (all balls light) peels balls in `K` doubly-exponential
weight phases `T k = Q / 2^(2^k)` over shrinking radii `R k = ((K - k) / K) * (dbar / 4)`.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43.
- T. Leighton and S. Rao, *Multicommodity max-flow min-cut theorems and their use in designing
  approximation algorithms*, J. ACM **46** (1999), no. 6, 787–832.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

section ElementaryBounds

private lemma one_sub_div_le_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / y ≤ Real.log (y / x) := by
  have h1 : x / y ≤ Real.exp (x / y - 1) := by
    have := Real.add_one_le_exp (x / y - 1)
    linarith
  have h2 : Real.log (x / y) ≤ x / y - 1 := by
    calc Real.log (x / y) ≤ Real.log (Real.exp (x / y - 1)) :=
          Real.log_le_log (div_pos hx hy) h1
      _ = x / y - 1 := Real.log_exp _
  have h3 : Real.log (y / x) = -Real.log (x / y) := by
    rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']
    ring
  linarith

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma log_two_pow_thresh_le {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (2 * Q / (Q / (2 : ℝ) ^ (2 ^ k))) ≤
      2 * Real.log (2 * Q / (Q / (2 : ℝ) ^ (2 ^ (k - 1)))) := by
  have hpow : ∀ m : ℕ, 2 * Q / (Q / (2 : ℝ) ^ m) = (2 : ℝ) ^ (m + 1) := fun m ↦ by
    have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hQ.ne', h2]
    ring
  rw [hpow (2 ^ k), hpow (2 ^ (k - 1)), Real.log_pow, Real.log_pow]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnat : 2 ^ k + 1 ≤ 2 * (2 ^ (k - 1) + 1) := by
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hcast : ((2 ^ k + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ (k - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  nlinarith

end ElementaryBounds

section RestrictGraphDef

variable {U : Type*}

/-- Restriction of a simple graph `H` to a subset of active vertices `A : Finset U`, keeping the
ambient vertex type `U`. -/
@[expose] def restrictGraph (H : SimpleGraph U) (A : Finset U) : SimpleGraph U where
  Adj x y := x ∈ A ∧ y ∈ A ∧ H.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ H.loopless.irrefl x h.2.2⟩

/-- Adjacency characterization for `restrictGraph`. -/
@[simp] theorem restrictGraph_adj (H : SimpleGraph U) (A : Finset U) (x y : U) :
    (restrictGraph H A).Adj x y ↔ x ∈ A ∧ y ∈ A ∧ H.Adj x y := Iff.rfl

/-- Decidability of adjacency in `restrictGraph H A`. -/
instance restrictGraphDecidableRel [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) : DecidableRel (restrictGraph H A).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ∈ A ∧ y ∈ A ∧ H.Adj x y))

/-- Monotonicity of `restrictGraph` in the active vertex subset. -/
theorem restrictGraph_mono (H : SimpleGraph U) {A₁ A₂ : Finset U} (h : A₁ ⊆ A₂) :
    restrictGraph H A₁ ≤ restrictGraph H A₂ :=
  fun _ _ hadj ↦ ⟨h hadj.1, h hadj.2.1, hadj.2.2⟩

/-- Restricting to `Finset.univ` recovers the original graph. -/
theorem restrictGraph_univ [Fintype U] (H : SimpleGraph U) :
    restrictGraph H Finset.univ = H := by
  ext x y; simp [restrictGraph]

end RestrictGraphDef

section RestrictGraph

variable {U : Type*} [Fintype U] [DecidableEq U]

private lemma edgeFinset_restrictGraph_subset (H : SimpleGraph U) [DecidableRel H.Adj]
    {A₁ A₂ : Finset U} (h : A₁ ⊆ A₂) :
    (restrictGraph H A₁).edgeFinset ⊆ (restrictGraph H A₂).edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact mem_edgeFinset.mpr (restrictGraph_mono H h (mem_edgeFinset.mp he))

private noncomputable def activeEdgeLen (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) : ℝ :=
  ∑ e ∈ (restrictGraph H A).edgeFinset, ℓ e

private lemma activeEdgeLen_nonneg (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) :
    0 ≤ activeEdgeLen H A ℓ :=
  Finset.sum_nonneg fun e _ ↦ hℓ e

private lemma activeEdgeLen_sub_eq (H : SimpleGraph U) [DecidableRel H.Adj]
    (A B : Finset U) (ℓ : Sym2 U → ℝ) :
    activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ =
      ∑ e ∈ (restrictGraph H A).edgeFinset,
        if e ∉ (restrictGraph H (A \ B)).edgeFinset then ℓ e else 0 := by
  have hsub := edgeFinset_restrictGraph_subset H (Finset.sdiff_subset (s := A) (t := B))
  have h1 : activeEdgeLen H (A \ B) ℓ =
      ∑ e ∈ (restrictGraph H A).edgeFinset,
        if e ∈ (restrictGraph H (A \ B)).edgeFinset then ℓ e else 0 := by
    rw [activeEdgeLen, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [activeEdgeLen, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ (restrictGraph H (A \ B)).edgeFinset <;> simp [he]

/-- Closed `ℓ`-ball of radius `r` around `u` inside `restrictGraph H A`. -/
private noncomputable def activeBall (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) (u : U) (r : ℝ) : Finset U :=
  A.filter fun v ↦ bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ≤ (r : WithTop ℝ)

private lemma activeBall_subset (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) (u : U) (r : ℝ) :
    activeBall H A ℓ u r ⊆ A :=
  Finset.filter_subset _ _

private lemma mem_activeBall_self (H : SimpleGraph U) [DecidableRel H.Adj]
    {A : Finset U} {u : U} (hu : u ∈ A) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e)
    {r : ℝ} (hr : 0 ≤ r) :
    u ∈ activeBall H A ℓ u r := by
  rw [activeBall, Finset.mem_filter]
  refine ⟨hu, ?_⟩
  rw [bfDist_card_eq_coe_weightedDist ℓ (Reachable.refl u), weightedDist_self hℓ u,
    WithTop.coe_le_coe]
  exact hr

private lemma activeBall_mono_radius (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) (u : U) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    activeBall H A ℓ u r₁ ⊆ activeBall H A ℓ u r₂ := by
  intro v hv
  rw [activeBall, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.trans (WithTop.coe_le_coe.mpr hr)⟩

private lemma activeBall_mono_set (H : SimpleGraph U) [DecidableRel H.Adj]
    {A₁ A₂ : Finset U} (hA : A₁ ⊆ A₂) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e)
    (u : U) (r : ℝ) :
    activeBall H A₁ ℓ u r ⊆ activeBall H A₂ ℓ u r := by
  intro v hv
  rw [activeBall, Finset.mem_filter] at hv ⊢
  exact ⟨hA hv.1, (bfDist_card_anti (restrictGraph_mono H hA) hℓ u v).trans hv.2⟩

private noncomputable def edgeContrib (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) (u : U) (r : ℝ) : Sym2 U → ℝ :=
  Sym2.lift ⟨fun x y ↦
    let dx := bfDist (restrictGraph H A) ℓ (Fintype.card U) u x
    let dy := bfDist (restrictGraph H A) ℓ (Fintype.card U) u y
    if max dx dy ≤ (r : WithTop ℝ) then ℓ s(x, y)
    else if min dx dy ≤ (r : WithTop ℝ) then r - (min dx dy).untopD 0
    else 0,
    fun x y ↦ by simp only [max_comm, min_comm, Sym2.eq_swap]⟩

private noncomputable def ballVol (H : SimpleGraph U) [DecidableRel H.Adj]
    (A : Finset U) (ℓ : Sym2 U → ℝ) (u : U) (r : ℝ) : ℝ :=
  ∑ e ∈ (restrictGraph H A).edgeFinset, edgeContrib H A ℓ u r e

private lemma edgeContrib_bounds {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u : U) (r : ℝ)
    {e : Sym2 U} (he : e ∈ (restrictGraph H A).edgeFinset) :
    0 ≤ edgeContrib H A ℓ u r e ∧ edgeContrib H A ℓ u r e ≤ ℓ e := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (restrictGraph H A).Adj x y := mem_edgeFinset.mp he
    simp only [edgeContrib, Sym2.lift_mk]
    set dx := bfDist (restrictGraph H A) ℓ (Fintype.card U) u x
    set dy := bfDist (restrictGraph H A) ℓ (Fintype.card U) u y
    split_ifs with hmax hmin
    · exact ⟨hℓ _, le_rfl⟩
    · have hmin_ne : min dx dy ≠ ⊤ := fun htop ↦ by
        rw [htop] at hmin; exact WithTop.not_top_le_coe _ hmin
      have hreach_x : (restrictGraph H A).Reachable u x := by
        rcases min_choice dx dy with h | h
        · rw [h] at hmin_ne; exact (bfDist_card_ne_top_iff ℓ).mp hmin_ne
        · rw [h] at hmin_ne
          exact ((bfDist_card_ne_top_iff ℓ).mp hmin_ne).trans hxy.symm.reachable
      have hreach_y : (restrictGraph H A).Reachable u y := hreach_x.trans hxy.reachable
      have hdx : dx = (weightedDist (restrictGraph H A) ℓ u x : WithTop ℝ) :=
        bfDist_card_eq_coe_weightedDist ℓ hreach_x
      have hdy : dy = (weightedDist (restrictGraph H A) ℓ u y : WithTop ℝ) :=
        bfDist_card_eq_coe_weightedDist ℓ hreach_y
      set rx := weightedDist (restrictGraph H A) ℓ u x
      set ry := weightedDist (restrictGraph H A) ℓ u y
      have hmin_coe : min dx dy = ((min rx ry : ℝ) : WithTop ℝ) := by
        rw [hdx, hdy]; exact (WithTop.coe_min rx ry).symm
      have hmax_coe : max dx dy = ((max rx ry : ℝ) : WithTop ℝ) := by
        rw [hdx, hdy]; exact (WithTop.coe_max rx ry).symm
      rw [hmin_coe, WithTop.coe_le_coe] at hmin
      rw [hmax_coe, WithTop.coe_le_coe, not_le] at hmax
      rw [hmin_coe, WithTop.untopD_coe]
      have hlip := abs_weightedDist_sub_le hℓ hreach_x hxy
      have hdiff : max rx ry - min rx ry = |rx - ry| := by
        rcases le_total rx ry with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, hℓ _⟩

private lemma ballVol_le_activeEdgeLen {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u : U) (r : ℝ) :
    ballVol H A ℓ u r ≤ activeEdgeLen H A ℓ :=
  Finset.sum_le_sum fun _ he ↦ (edgeContrib_bounds A hℓ u r he).2

private lemma ballVol_nonneg {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u : U) (r : ℝ) :
    0 ≤ ballVol H A ℓ u r :=
  Finset.sum_nonneg fun _ he ↦ (edgeContrib_bounds A hℓ u r he).1

private lemma edgeContrib_step_no_vertex {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u : U) {a b : ℝ} (hab : a < b)
    (hno : ∀ v ∈ A,
      ¬((a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
        bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)))
    {e : Sym2 U} (he : e ∈ (restrictGraph H A).edgeFinset) :
    let B := activeBall H A ℓ u a
    let inc := if e ∈ (restrictGraph H A).edgeBoundaryFinset B then b - a else 0
    edgeContrib H A ℓ u a e + inc ≤ edgeContrib H A ℓ u b e ∧
    edgeContrib H A ℓ u a e + inc ≤
      if e ∉ (restrictGraph H (A \ B)).edgeFinset then ℓ e else 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (restrictGraph H A).Adj x y := mem_edgeFinset.mp he
    have hxA : x ∈ A := hxy.1
    have hyA : y ∈ A := hxy.2.1
    set B := activeBall H A ℓ u a
    set dx := bfDist (restrictGraph H A) ℓ (Fintype.card U) u x
    set dy := bfDist (restrictGraph H A) ℓ (Fintype.card U) u y
    have hbd_iff : s(x, y) ∈ (restrictGraph H A).edgeBoundaryFinset B ↔
        min dx dy ≤ (a : WithTop ℝ) ∧ (a : WithTop ℝ) < max dx dy := by
      rw [sym2_mem_edgeBoundaryFinset_iff]
      simp only [hxy, true_and, B, activeBall, Finset.mem_filter, hxA, hyA, true_and,
        min_le_iff, lt_max_iff, not_le]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, Or.inr h2⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact (not_lt.mpr h1 h2).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (not_lt.mpr h1 h2).elim
    have hdel_iff : s(x, y) ∉ (restrictGraph H (A \ B)).edgeFinset ↔
        min dx dy ≤ (a : WithTop ℝ) := by
      rw [mem_edgeFinset]
      change ¬(x ∈ A \ B ∧ y ∈ A \ B ∧ H.Adj x y) ↔ _
      simp only [Finset.mem_sdiff, hxA, hyA, hxy.2.2, true_and, and_true, B, activeBall,
        Finset.mem_filter, min_le_iff]
      tauto
    have h_a_def : edgeContrib H A ℓ u a s(x, y) =
        if max dx dy ≤ (a : WithTop ℝ) then ℓ s(x, y)
        else if min dx dy ≤ (a : WithTop ℝ) then a - (min dx dy).untopD 0
        else 0 := rfl
    have h_b_def : edgeContrib H A ℓ u b s(x, y) =
        if max dx dy ≤ (b : WithTop ℝ) then ℓ s(x, y)
        else if min dx dy ≤ (b : WithTop ℝ) then b - (min dx dy).untopD 0
        else 0 := rfl
    have hab_wt : (a : WithTop ℝ) ≤ (b : WithTop ℝ) := WithTop.coe_le_coe.mpr hab.le
    by_cases hmax_a : max dx dy ≤ (a : WithTop ℝ)
    · have hmax_b : max dx dy ≤ (b : WithTop ℝ) := hmax_a.trans hab_wt
      have hmin_a : min dx dy ≤ (a : WithTop ℝ) := (min_le_max).trans hmax_a
      have hnotbd : s(x, y) ∉ (restrictGraph H A).edgeBoundaryFinset B := by
        rw [hbd_iff]; intro h; exact (not_lt.mpr hmax_a) h.2
      have hdel : s(x, y) ∉ (restrictGraph H (A \ B)).edgeFinset := hdel_iff.mpr hmin_a
      dsimp only
      simp only [h_a_def, h_b_def, hmax_a, hmax_b, hnotbd, hdel, ↓reduceIte, not_false_eq_true,
        add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · by_cases hmin_a : min dx dy ≤ (a : WithTop ℝ)
      · have hmin_b : min dx dy ≤ (b : WithTop ℝ) := hmin_a.trans hab_wt
        have hbd : s(x, y) ∈ (restrictGraph H A).edgeBoundaryFinset B :=
          hbd_iff.mpr ⟨hmin_a, lt_of_not_ge hmax_a⟩
        have hdel : s(x, y) ∉ (restrictGraph H (A \ B)).edgeFinset := hdel_iff.mpr hmin_a
        have hmin_ne : min dx dy ≠ ⊤ := fun htop ↦ by
          rw [htop] at hmin_a; exact WithTop.not_top_le_coe _ hmin_a
        have hreach_x : (restrictGraph H A).Reachable u x := by
          rcases min_choice dx dy with h | h
          · rw [h] at hmin_ne; exact (bfDist_card_ne_top_iff ℓ).mp hmin_ne
          · rw [h] at hmin_ne
            exact ((bfDist_card_ne_top_iff ℓ).mp hmin_ne).trans hxy.symm.reachable
        have hreach_y : (restrictGraph H A).Reachable u y := hreach_x.trans hxy.reachable
        set rx := weightedDist (restrictGraph H A) ℓ u x
        set ry := weightedDist (restrictGraph H A) ℓ u y
        have hdx : dx = (rx : WithTop ℝ) := bfDist_card_eq_coe_weightedDist ℓ hreach_x
        have hdy : dy = (ry : WithTop ℝ) := bfDist_card_eq_coe_weightedDist ℓ hreach_y
        have hmin_coe : min dx dy = ((min rx ry : ℝ) : WithTop ℝ) := by
          rw [hdx, hdy]; exact (WithTop.coe_min rx ry).symm
        have hmax_coe : max dx dy = ((max rx ry : ℝ) : WithTop ℝ) := by
          rw [hdx, hdy]; exact (WithTop.coe_max rx ry).symm
        have hmax_ge_b : b ≤ max rx ry := by
          have hwt : (b : WithTop ℝ) ≤ max dx dy := by
            by_contra hlt
            push Not at hlt
            have hgt : (a : WithTop ℝ) < max dx dy := lt_of_not_ge hmax_a
            rcases max_choice dx dy with hm | hm
            · rw [hm] at hgt hlt; exact hno x hxA ⟨hgt, hlt⟩
            · rw [hm] at hgt hlt; exact hno y hyA ⟨hgt, hlt⟩
          rw [hmax_coe] at hwt
          exact WithTop.coe_le_coe.mp hwt
        have hlip := abs_weightedDist_sub_le hℓ hreach_x hxy
        have hdiff : max rx ry - min rx ry = |rx - ry| := by
          rcases le_total rx ry with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
        have hble : b - min rx ry ≤ ℓ s(x, y) := by linarith
        dsimp only
        rw [h_a_def, h_b_def]
        simp only [hmax_a, hmin_a, hmin_b, hbd, hdel, ↓reduceIte, not_false_eq_true]
        rw [hmin_coe, WithTop.untopD_coe]
        split_ifs
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      · have hnotbd : s(x, y) ∉ (restrictGraph H A).edgeBoundaryFinset B := by
          rw [hbd_iff]; intro h; exact hmin_a h.1
        have hnotdel : ¬(s(x, y) ∉ (restrictGraph H (A \ B)).edgeFinset) := by
          rw [hdel_iff]; exact hmin_a
        dsimp only
        simp only [h_a_def, hmax_a, hmin_a, hnotbd, hnotdel, ↓reduceIte, add_zero]
        exact ⟨(edgeContrib_bounds A hℓ u b he).1, le_rfl⟩

private lemma exists_good_ball_aux {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {L : ℝ} (hL : 0 < L)
    {q : U → ℝ} (hq : ∀ v, 0 ≤ q v) {Q : ℝ} (hQ : 0 < Q) (u : U) (γ : ℝ)
    (n : ℕ) :
    ∀ {a b : ℝ}, a < b →
      0 < ∑ v ∈ activeBall H A ℓ u a, q v →
      (A.filter fun v ↦
        (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
        bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)).card ≤ n →
      Real.log ((ballVol H A ℓ u b + (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L) /
        (ballVol H A ℓ u a + (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L)) ≤ γ * (b - a) →
      ∃ r : ℝ, a ≤ r ∧ r < b ∧
        (((restrictGraph H A).edgeBoundaryFinset (activeBall H A ℓ u r)).card : ℝ) ≤
          γ * ((activeEdgeLen H A ℓ - activeEdgeLen H (A \ activeBall H A ℓ u r) ℓ) +
            (∑ v ∈ activeBall H A ℓ u r, q v) / Q * L) := by
  let f : ℝ → ℝ := fun r ↦ ballVol H A ℓ u r + (∑ v ∈ activeBall H A ℓ u r, q v) / Q * L
  have hf_pos : ∀ r, 0 < ∑ v ∈ activeBall H A ℓ u r, q v → 0 < f r := fun r hpos ↦
    add_pos_of_nonneg_of_pos (ballVol_nonneg A hℓ u r) (mul_pos (div_pos hpos hQ) hL)
  induction n with
  | zero =>
    intro a b hab hqa hcard hlog
    have hemp : A.filter (fun v ↦
        (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
        bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hno : ∀ v ∈ A,
        ¬((a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
          bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)) := by
      intro v hv h
      have hmem : v ∈ A.filter (fun v ↦
          (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
          bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)) :=
        Finset.mem_filter.mpr ⟨hv, h⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    set B := activeBall H A ℓ u a
    have hbd_sub : (restrictGraph H A).edgeBoundaryFinset B ⊆ (restrictGraph H A).edgeFinset :=
      fun e he ↦ mem_edgeFinset.mpr (mem_edgeBoundaryFinset_iff.mp he).1
    have hsum_inc : ∑ e ∈ (restrictGraph H A).edgeFinset,
        (if e ∈ (restrictGraph H A).edgeBoundaryFinset B then b - a else 0) =
        (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hbd_sub, Finset.sum_const, nsmul_eq_mul]
    have hvol_step : ballVol H A ℓ u a +
        (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) ≤ ballVol H A ℓ u b := by
      rw [ballVol, ballVol, ← hsum_inc, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e he ↦ (edgeContrib_step_no_vertex A hℓ u hab hno he).1
    have hvol_del : ballVol H A ℓ u a +
        (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) ≤
        activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ := by
      rw [ballVol, ← hsum_inc, ← Finset.sum_add_distrib,
        activeEdgeLen_sub_eq H A (activeBall H A ℓ u a) ℓ]
      exact Finset.sum_le_sum fun e he ↦ (edgeContrib_step_no_vertex A hℓ u hab hno he).2
    have hq_mono : ∑ v ∈ B, q v ≤ ∑ v ∈ activeBall H A ℓ u b, q v :=
      Finset.sum_le_sum_of_subset_of_nonneg (activeBall_mono_radius H A ℓ u hab.le)
        fun v _ _ ↦ hq v
    set fL := f a + (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a)
    have hfa_pos : 0 < f a := hf_pos a hqa
    have hfL_pos : 0 < fL := by
      have : 0 ≤ (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hfL_le_fb : fL ≤ f b := by
      have hq_term : (∑ v ∈ B, q v) / Q * L ≤ (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_mono hQ.le) hL.le
      dsimp only [fL, f]
      linarith
    have hlog_step :
        (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) / fL ≤
          Real.log (f b / f a) := by
      have h1 : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) / fL =
          1 - f a / fL := by
        have : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) = fL - f a := by
          dsimp only [fL]; ring
        rw [this, sub_div, div_self hfL_pos.ne']
      rw [h1]
      calc 1 - f a / fL ≤ Real.log (fL / f a) := one_sub_div_le_log_div hfa_pos hfL_pos
        _ ≤ Real.log (f b / f a) :=
            Real.log_le_log (div_pos hfL_pos hfa_pos)
              (div_le_div_of_nonneg_right hfL_le_fb hfa_pos.le)
    have hmul : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) ≤
        γ * (b - a) * fL := by
      have hle : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) / fL ≤
          γ * (b - a) := hlog_step.trans hlog
      exact (div_le_iff₀ hfL_pos).mp hle
    have hγ_nonneg : 0 ≤ γ := by
      have hfb_ge : f a ≤ f b := le_trans (by
        have : 0 ≤ (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        dsimp only [fL]; linarith) hfL_le_fb
      have hlog_nn : 0 ≤ Real.log (f b / f a) :=
        Real.log_nonneg ((one_le_div hfa_pos).mpr hfb_ge)
      have h0 : 0 ≤ γ * (b - a) := hlog_nn.trans hlog
      exact nonneg_of_mul_nonneg_left h0 (by linarith)
    have hbd_le_fL : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) ≤ γ * fL := by
      have h1 : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) * (b - a) ≤
          (γ * fL) * (b - a) := by linarith
      exact le_of_mul_le_mul_right h1 (by linarith)
    have hfL_le_del : fL ≤
        (activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ) + (∑ v ∈ B, q v) / Q * L := by
      dsimp only [fL, f]; linarith
    exact ⟨a, le_rfl, hab, hbd_le_fL.trans (mul_le_mul_of_nonneg_left hfL_le_del hγ_nonneg)⟩
  | succ n ih =>
    intro a b hab hqa hcard hlog
    set S := A.filter fun v ↦
      (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
      bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S
        (fun v ↦ weightedDist (restrictGraph H A) ℓ u v) hS
      have hv₀A : v₀ ∈ A := (Finset.mem_filter.mp hv₀S).1
      have hv₀_gt : (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v₀ :=
        (Finset.mem_filter.mp hv₀S).2.1
      have hv₀_lt : bfDist (restrictGraph H A) ℓ (Fintype.card U) u v₀ < (b : WithTop ℝ) :=
        (Finset.mem_filter.mp hv₀S).2.2
      have hv₀_ne_top : bfDist (restrictGraph H A) ℓ (Fintype.card U) u v₀ ≠ ⊤ :=
        ne_top_of_lt hv₀_lt
      have hv₀_reach : (restrictGraph H A).Reachable u v₀ :=
        (bfDist_card_ne_top_iff ℓ).mp hv₀_ne_top
      set m := weightedDist (restrictGraph H A) ℓ u v₀
      have hv₀_eq : bfDist (restrictGraph H A) ℓ (Fintype.card U) u v₀ = (m : WithTop ℝ) :=
        bfDist_card_eq_coe_weightedDist ℓ hv₀_reach
      have ham : a < m := WithTop.coe_lt_coe.mp (hv₀_eq ▸ hv₀_gt)
      have hmb : m < b := WithTop.coe_lt_coe.mp (hv₀_eq ▸ hv₀_lt)
      have hqm : 0 < ∑ v ∈ activeBall H A ℓ u m, q v :=
        lt_of_lt_of_le hqa (Finset.sum_le_sum_of_subset_of_nonneg
          (activeBall_mono_radius H A ℓ u ham.le) fun v _ _ ↦ hq v)
      have hfa_pos : 0 < f a := hf_pos a hqa
      have hfm_pos : 0 < f m := hf_pos m hqm
      have hfb_pos : 0 < f b := hf_pos b (lt_of_lt_of_le hqm (Finset.sum_le_sum_of_subset_of_nonneg
        (activeBall_mono_radius H A ℓ u hmb.le) fun v _ _ ↦ hq v))
      have hlog_split : Real.log (f b / f a) = Real.log (f m / f a) + Real.log (f b / f m) := by
        rw [← Real.log_mul (div_pos hfm_pos hfa_pos).ne' (div_pos hfb_pos hfm_pos).ne']
        congr 1; field_simp [hfa_pos.ne', hfm_pos.ne']
      rcases le_or_gt (Real.log (f m / f a)) (γ * (m - a)) with hleft | hleft
      · have hS1_empty : (A.filter fun v ↦
            (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
            bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (m : WithTop ℝ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv ⟨hgt, hlt⟩
          have hv_lt_b : bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ) :=
            hlt.trans (WithTop.coe_lt_coe.mpr hmb)
          have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hgt, hv_lt_b⟩
          have hv_reach : (restrictGraph H A).Reachable u v :=
            (bfDist_card_ne_top_iff ℓ).mp (ne_top_of_lt hv_lt_b)
          rw [bfDist_card_eq_coe_weightedDist ℓ hv_reach, WithTop.coe_lt_coe] at hlt
          exact not_lt.mpr (hv₀min v hvS) hlt
        have hcard1 : (A.filter fun v ↦
            (a : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
            bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (m : WithTop ℝ)).card ≤ n := by
          rw [hS1_empty]; exact Nat.zero_le n
        obtain ⟨r, har, hrm, hr_bd⟩ := ih ham hqa hcard1 hleft
        exact ⟨r, har, hrm.trans hmb, hr_bd⟩
      · have hright : Real.log (f b / f m) ≤ γ * (b - m) := by linarith
        have hS2_sub : (A.filter fun v ↦
            (m : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
            bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hvA, hgt, hlt⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hvA, (WithTop.coe_lt_coe.mpr ham).trans hgt, hlt⟩
          · have hmem : v₀ ∈ A.filter fun v ↦
                (m : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
                bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ) :=
              heq ▸ hv₀S
            have hgt := (Finset.mem_filter.mp hmem).2.1
            rw [hv₀_eq] at hgt
            exact lt_irrefl _ hgt
        have hcard2 : (A.filter fun v ↦
            (m : WithTop ℝ) < bfDist (restrictGraph H A) ℓ (Fintype.card U) u v ∧
            bfDist (restrictGraph H A) ℓ (Fintype.card U) u v < (b : WithTop ℝ)).card ≤ n := by
          have := Finset.card_lt_card hS2_sub
          omega
        obtain ⟨r, hmr, hrb, hr_bd⟩ := ih hmb hqm hcard2 hright
        exact ⟨r, ham.le.trans hmr, hrb, hr_bd⟩
    · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hcard0 : S.card ≤ n := by rw [hemp]; exact Nat.zero_le n
      exact ih hab hqa hcard0 hlog

private lemma exists_good_ball {H : SimpleGraph U} [DecidableRel H.Adj]
    (A : Finset U) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {L : ℝ} (hL : 0 < L)
    (hAL : activeEdgeLen H A ℓ ≤ L)
    {q : U → ℝ} (hq : ∀ v, 0 ≤ q v) {Q : ℝ} (hQ : 0 < Q)
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {dbar : ℝ} (hdbar : 0 < dbar)
    {u : U} (hu : u ∈ A)
    (hlow : Q / (2 : ℝ) ^ (2 ^ k) ≤
      ∑ v ∈ activeBall H A ℓ u (((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v)
    (hhigh : ∑ v ∈ activeBall H A ℓ u (((K - (k - 1) : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
      Q / (2 : ℝ) ^ (2 ^ (k - 1))) :
    ∃ B : Finset U,
      B ⊆ A ∧ u ∈ B ∧
      Q / (2 : ℝ) ^ (2 ^ k) ≤ ∑ v ∈ B, q v ∧
      ∑ v ∈ B, q v < Q / (2 : ℝ) ^ (2 ^ (k - 1)) ∧
      (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) ≤
        (8 * (K : ℝ) / dbar) * Real.log (2 * Q / ∑ v ∈ B, q v) *
          ((activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ) + (∑ v ∈ B, q v) / Q * L) := by
  set a : ℝ := ((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)
  set b : ℝ := ((K - (k - 1) : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_nonneg : 0 ≤ a := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hK_pos.le) (by linarith)
  have hba : b - a = dbar / (4 * (K : ℝ)) := by
    have hnat : ((K - (k - 1) : ℕ) : ℝ) - ((K - k : ℕ) : ℝ) = 1 := by
      have : K - (k - 1) = (K - k) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]; ring
    dsimp only [a, b]
    have : ((K - (k - 1) : ℕ) : ℝ) / (K : ℝ) * (dbar / 4) -
        ((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4) =
        (((K - (k - 1) : ℕ) : ℝ) - ((K - k : ℕ) : ℝ)) / (K : ℝ) * (dbar / 4) := by ring
    rw [this, hnat]; ring
  have hab : a < b := by
    have : 0 < dbar / (4 * (K : ℝ)) := div_pos hdbar (by positivity)
    linarith
  set Tk := Q / (2 : ℝ) ^ (2 ^ k)
  set Tkm1 := Q / (2 : ℝ) ^ (2 ^ (k - 1))
  have hTk_pos : 0 < Tk := div_pos hQ (by positivity)
  have hqa_pos : 0 < ∑ v ∈ activeBall H A ℓ u a, q v := lt_of_lt_of_le hTk_pos hlow
  have hTkm1_le : Tkm1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k - 1)) := one_le_pow₀ (by norm_num)
    exact div_le_self hQ.le h1
  set γ : ℝ := (4 * (K : ℝ) / dbar) * Real.log (2 * Q / Tk)
  have hfa_ge : Tk / Q * L ≤
      ballVol H A ℓ u a + (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L := by
    have h1 : 0 ≤ ballVol H A ℓ u a := ballVol_nonneg A hℓ u a
    have h2 : Tk / Q * L ≤ (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlow hQ.le) hL.le
    linarith
  have hfb_le : ballVol H A ℓ u b + (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L ≤ 2 * L := by
    have h1 : ballVol H A ℓ u b ≤ L := (ballVol_le_activeEdgeLen A hℓ u b).trans hAL
    have h2 : (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L ≤ L := by
      have hq_le : ∑ v ∈ activeBall H A ℓ u b, q v ≤ Q := hhigh.le.trans hTkm1_le
      calc (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L
          ≤ Q / Q * L := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_le hQ.le) hL.le
        _ = L := by rw [div_self hQ.ne', one_mul]
    linarith
  have hfa_pos : 0 < ballVol H A ℓ u a + (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L :=
    lt_of_lt_of_le (mul_pos (div_pos hTk_pos hQ) hL) hfa_ge
  have hfb_pos : 0 < ballVol H A ℓ u b + (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L :=
    add_pos_of_nonneg_of_pos (ballVol_nonneg A hℓ u b)
      (mul_pos (div_pos (lt_of_lt_of_le hqa_pos (Finset.sum_le_sum_of_subset_of_nonneg
        (activeBall_mono_radius H A ℓ u hab.le) fun v _ _ ↦ hq v)) hQ) hL)
  have hratio : (ballVol H A ℓ u b + (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L) /
      (ballVol H A ℓ u a + (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L) ≤ 2 * Q / Tk := by
    calc _ ≤ (2 * L) / (Tk / Q * L) :=
          div_le_div₀ (by positivity) hfb_le (mul_pos (div_pos hTk_pos hQ) hL) hfa_ge
      _ = 2 * Q / Tk := by field_simp [hL.ne', hQ.ne', hTk_pos.ne']
  have hlog : Real.log ((ballVol H A ℓ u b + (∑ v ∈ activeBall H A ℓ u b, q v) / Q * L) /
      (ballVol H A ℓ u a + (∑ v ∈ activeBall H A ℓ u a, q v) / Q * L)) ≤ γ * (b - a) := by
    calc _ ≤ Real.log (2 * Q / Tk) := Real.log_le_log (div_pos hfb_pos hfa_pos) hratio
      _ = γ * (b - a) := by
          dsimp only [γ]; rw [hba]; field_simp [hdbar.ne', hK_pos.ne']
  obtain ⟨r, har, hrb, hbd⟩ := exists_good_ball_aux A hℓ hL hq hQ u γ A.card hab hqa_pos
    (Finset.card_filter_le _ _) hlog
  set B := activeBall H A ℓ u r
  have hB_sub : B ⊆ A := activeBall_subset H A ℓ u r
  have huB : u ∈ B := mem_activeBall_self H hu hℓ (ha_nonneg.trans har)
  have hqB_ge : Tk ≤ ∑ v ∈ B, q v := hlow.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (activeBall_mono_radius H A ℓ u har) fun v _ _ ↦ hq v)
  have hqB_lt : ∑ v ∈ B, q v < Tkm1 := lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
    (activeBall_mono_radius H A ℓ u hrb.le) fun v _ _ ↦ hq v) hhigh
  have hqB_pos : 0 < ∑ v ∈ B, q v := lt_of_lt_of_le hTk_pos hqB_ge
  have hlog_le : Real.log (2 * Q / Tk) ≤ 2 * Real.log (2 * Q / ∑ v ∈ B, q v) := by
    have h1 : Real.log (2 * Q / Tk) ≤ 2 * Real.log (2 * Q / Tkm1) :=
      log_two_pow_thresh_le hQ hk1
    have h2 : Real.log (2 * Q / Tkm1) ≤ Real.log (2 * Q / ∑ v ∈ B, q v) :=
      Real.log_le_log (div_pos (by positivity) (div_pos hQ (by positivity)))
        (div_le_div_of_nonneg_left (by positivity) hqB_pos hqB_lt.le)
    linarith
  have hγ_le : γ ≤ (8 * (K : ℝ) / dbar) * Real.log (2 * Q / ∑ v ∈ B, q v) := by
    have hfac : 0 < 4 * (K : ℝ) / dbar := div_pos (by positivity) hdbar
    dsimp only [γ]
    calc (4 * (K : ℝ) / dbar) * Real.log (2 * Q / Tk)
        ≤ (4 * (K : ℝ) / dbar) * (2 * Real.log (2 * Q / ∑ v ∈ B, q v)) :=
          mul_le_mul_of_nonneg_left hlog_le hfac.le
      _ = (8 * (K : ℝ) / dbar) * Real.log (2 * Q / ∑ v ∈ B, q v) := by ring
  have hnonneg_rhs : 0 ≤ (activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ) +
      (∑ v ∈ B, q v) / Q * L := by
    have h1 : 0 ≤ activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ := by
      rw [activeEdgeLen_sub_eq H A B ℓ]
      refine Finset.sum_nonneg fun e _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hℓ e
    have h2 : 0 ≤ (∑ v ∈ B, q v) / Q * L := mul_nonneg (div_nonneg hqB_pos.le hQ.le) hL.le
    linarith
  exact ⟨B, hB_sub, huB, hqB_ge, hqB_lt, hbd.trans (mul_le_mul_of_nonneg_right hγ_le hnonneg_rhs)⟩

end RestrictGraph

section PhasePeeling

variable {U : Type*} [Fintype U] [DecidableEq U]

private noncomputable def peelCost (H : SimpleGraph U) [DecidableRel H.Adj]
    (q : U → ℝ) (Q : ℝ) : Finset U → List (Finset U × ℕ) → ℝ
  | _, [] => 0
  | A, (B, _) :: rest =>
      (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) /
        Real.log (2 * Q / ∑ v ∈ B, q v) +
      peelCost H q Q (A \ B) rest

private lemma card_edgeBoundaryFinset_restrict_split (H : SimpleGraph U) [DecidableRel H.Adj]
    {A B B' : Finset U} (hB' : B' ⊆ A \ B) :
    ((restrictGraph H A).edgeBoundaryFinset B').card =
      ((restrictGraph H (A \ B)).edgeBoundaryFinset B').card +
      (((restrictGraph H A).edgeBoundaryFinset B).filter fun e ↦
        e ∈ (restrictGraph H A).edgeBoundaryFinset B').card := by
  have hdisj : Disjoint ((restrictGraph H (A \ B)).edgeBoundaryFinset B')
      (((restrictGraph H A).edgeBoundaryFinset B).filter fun e ↦
        e ∈ (restrictGraph H A).edgeBoundaryFinset B') := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      have h1 := sym2_mem_edgeBoundaryFinset_iff.mp he1
      have h2 := sym2_mem_edgeBoundaryFinset_iff.mp (Finset.mem_filter.mp he2).1
      rcases h2.2 with ⟨hxB, _⟩ | ⟨hyB, _⟩
      · exact (Finset.mem_sdiff.mp h1.1.1).2 hxB
      · exact (Finset.mem_sdiff.mp h1.1.2.1).2 hyB
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_union, Finset.mem_filter, sym2_mem_edgeBoundaryFinset_iff,
      restrictGraph_adj, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxA, hyA, hxy⟩, ⟨hxB', hyB'⟩ | ⟨hyB', hxB'⟩⟩
      · have hxnotB : x ∉ B := (Finset.mem_sdiff.mp (hB' hxB')).2
        by_cases hyB : y ∈ B
        · exact Or.inr ⟨⟨⟨hxA, hyA, hxy⟩, Or.inr ⟨hyB, hxnotB⟩⟩,
            ⟨⟨hxA, hyA, hxy⟩, Or.inl ⟨hxB', hyB'⟩⟩⟩
        · exact Or.inl ⟨⟨⟨hxA, hxnotB⟩, ⟨hyA, hyB⟩, hxy⟩, Or.inl ⟨hxB', hyB'⟩⟩
      · have hynotB : y ∉ B := (Finset.mem_sdiff.mp (hB' hyB')).2
        by_cases hxB : x ∈ B
        · exact Or.inr ⟨⟨⟨hxA, hyA, hxy⟩, Or.inl ⟨hxB, hynotB⟩⟩,
            ⟨⟨hxA, hyA, hxy⟩, Or.inr ⟨hyB', hxB'⟩⟩⟩
        · exact Or.inl ⟨⟨⟨hxA, hxB⟩, ⟨hyA, hynotB⟩, hxy⟩, Or.inr ⟨hyB', hxB'⟩⟩
    · rintro (⟨⟨⟨hxA, _⟩, ⟨hyA, _⟩, hxy⟩, hcross⟩ | ⟨_, h⟩)
      · exact ⟨⟨hxA, hyA, hxy⟩, hcross⟩
      · exact h

private lemma sum_card_cross_edges_le (H : SimpleGraph U) [DecidableRel H.Adj]
    {A B : Finset U} (Bs : List (Finset U × ℕ))
    (hsub : ∀ p ∈ Bs, p.1 ⊆ A \ B)
    (hdisj : Bs.Pairwise fun p₁ p₂ ↦ Disjoint p₁.1 p₂.1) :
    (Bs.map fun p ↦ (((restrictGraph H A).edgeBoundaryFinset B).filter fun e ↦
        e ∈ (restrictGraph H A).edgeBoundaryFinset p.1).card).sum ≤
      ((restrictGraph H A).edgeBoundaryFinset B).card := by
  have haux : ∀ (L : List (Finset U × ℕ)) (S : Finset (Sym2 U)),
      (∀ p ∈ L, p.1 ⊆ A \ B) →
      (L.Pairwise fun p₁ p₂ ↦ Disjoint p₁.1 p₂.1) →
      (∀ e ∈ S, e ∈ (restrictGraph H A).edgeBoundaryFinset B) →
      (L.map fun p ↦ (S.filter fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset p.1).card).sum ≤
        S.card := by
    intro L
    induction L with
    | nil => intros; simp
    | cons p rest ih =>
      intro S hLsub hLdisj hS
      rw [List.pairwise_cons] at hLdisj
      set S1 := S.filter fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset p.1
      set S2 := S.filter fun e ↦ e ∉ (restrictGraph H A).edgeBoundaryFinset p.1
      have hcard_split : S1.card + S2.card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hrest_eq : ∀ q ∈ rest,
          S.filter (fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset q.1) =
          S2.filter (fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset q.1) := by
        intro q hq
        ext e
        simp only [S2, Finset.mem_filter]
        constructor
        · intro ⟨heS, heq⟩
          refine ⟨⟨heS, fun hep ↦ ?_⟩, heq⟩
          induction e using Sym2.ind with
          | _ x y =>
            have heB := sym2_mem_edgeBoundaryFinset_iff.mp (hS _ heS)
            have hep' := sym2_mem_edgeBoundaryFinset_iff.mp hep
            have heq' := sym2_mem_edgeBoundaryFinset_iff.mp heq
            have hp_disj_q := hLdisj.1 q hq
            have hp_sub := hLsub p List.mem_cons_self
            have hq_sub := hLsub q (List.mem_cons_of_mem p hq)
            rcases heB.2 with ⟨hxB, _⟩ | ⟨hyB, _⟩
            · have hx_not_p : x ∉ p.1 := fun hx ↦ (Finset.mem_sdiff.mp (hp_sub hx)).2 hxB
              have hx_not_q : x ∉ q.1 := fun hx ↦ (Finset.mem_sdiff.mp (hq_sub hx)).2 hxB
              have hy_p : y ∈ p.1 := by rcases hep'.2 with ⟨hx, _⟩ | ⟨hy, _⟩ <;> tauto
              have hy_q : y ∈ q.1 := by rcases heq'.2 with ⟨hx, _⟩ | ⟨hy, _⟩ <;> tauto
              exact Finset.disjoint_left.mp hp_disj_q hy_p hy_q
            · have hy_not_p : y ∉ p.1 := fun hy ↦ (Finset.mem_sdiff.mp (hp_sub hy)).2 hyB
              have hy_not_q : y ∉ q.1 := fun hy ↦ (Finset.mem_sdiff.mp (hq_sub hy)).2 hyB
              have hx_p : x ∈ p.1 := by rcases hep'.2 with ⟨hx, _⟩ | ⟨hy, _⟩ <;> tauto
              have hx_q : x ∈ q.1 := by rcases heq'.2 with ⟨hx, _⟩ | ⟨hy, _⟩ <;> tauto
              exact Finset.disjoint_left.mp hp_disj_q hx_p hx_q
        · intro ⟨⟨heS, _⟩, heq⟩
          exact ⟨heS, heq⟩
      have hmap_eq : (rest.map fun q ↦
            (S.filter fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset q.1).card) =
          (rest.map fun q ↦
            (S2.filter fun e ↦ e ∈ (restrictGraph H A).edgeBoundaryFinset q.1).card) :=
        List.map_congr_left fun q hq ↦ congrArg Finset.card (hrest_eq q hq)
      simp only [List.map_cons, List.sum_cons, hmap_eq]
      have hih := ih S2 (fun q hq ↦ hLsub q (List.mem_cons_of_mem p hq)) hLdisj.2
        (fun e he ↦ hS e (Finset.mem_filter.mp he).1)
      change S1.card + _ ≤ S.card
      omega
  exact haux Bs ((restrictGraph H A).edgeBoundaryFinset B) hsub hdisj fun _ he ↦ he

private lemma sum_full_boundary_le_three_peelCost {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : U → ℝ} {Q : ℝ} (hQ : 0 < Q) :
    ∀ (Bs : List (Finset U × ℕ)) (A : Finset U),
      (∀ p ∈ Bs, p.1 ⊆ A ∧ 1 ≤ p.2 ∧
        Q / (2 : ℝ) ^ (2 ^ p.2) ≤ ∑ v ∈ p.1, q v ∧
        ∑ v ∈ p.1, q v < Q / (2 : ℝ) ^ (2 ^ (p.2 - 1))) →
      (Bs.Pairwise fun p₁ p₂ ↦ Disjoint p₁.1 p₂.1 ∧ p₁.2 ≤ p₂.2) →
      (Bs.map fun p ↦
        (((restrictGraph H A).edgeBoundaryFinset p.1).card : ℝ) /
          Real.log (2 * Q / ∑ v ∈ p.1, q v)).sum ≤
      3 * peelCost H q Q A Bs := by
  intro Bs
  induction Bs with
  | nil => intros; simp [peelCost]
  | cons p rest ih =>
    intro A hBs hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hpA, hpk1, hp_lo, hp_hi⟩ := hBs p List.mem_cons_self
    have hrest_sub : ∀ r ∈ rest, r.1 ⊆ A \ p.1 := fun r hr ↦
      Finset.subset_sdiff.mpr ⟨(hBs r (List.mem_cons_of_mem p hr)).1, (hpw.1 r hr).1.symm⟩
    have hrest_valid : ∀ r ∈ rest, r.1 ⊆ A \ p.1 ∧ 1 ≤ r.2 ∧
        Q / (2 : ℝ) ^ (2 ^ r.2) ≤ ∑ v ∈ r.1, q v ∧
        ∑ v ∈ r.1, q v < Q / (2 : ℝ) ^ (2 ^ (r.2 - 1)) := fun r hr ↦
      ⟨hrest_sub r hr, (hBs r (List.mem_cons_of_mem p hr)).2⟩
    have hih := ih (A \ p.1) hrest_valid hpw.2
    have hlog_p_pos : 0 < Real.log (2 * Q / ∑ v ∈ p.1, q v) := by
      have hp_pos : 0 < ∑ v ∈ p.1, q v := lt_of_lt_of_le (div_pos hQ (by positivity)) hp_lo
      have h1 : Q / (2 : ℝ) ^ (2 ^ (p.2 - 1)) ≤ Q / 2 :=
        div_le_div_of_nonneg_left hQ.le (by norm_num) (by
          have : 1 ≤ 2 ^ (p.2 - 1) := Nat.one_le_two_pow
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by ring
            _ ≤ (2 : ℝ) ^ (2 ^ (p.2 - 1)) :=
              pow_le_pow_right₀ (by norm_num) this)
      have h4 : (4 : ℝ) ≤ 2 * Q / ∑ v ∈ p.1, q v := by
        rw [le_div_iff₀ hp_pos]; linarith
      exact lt_trans (by norm_num) (one_lt_log_four.trans_le (Real.log_le_log (by norm_num) h4))
    have hinv_le : ∀ r ∈ rest,
        1 / Real.log (2 * Q / ∑ v ∈ r.1, q v) ≤ 2 / Real.log (2 * Q / ∑ v ∈ p.1, q v) := by
      intro r hr
      obtain ⟨_, hrk1, hr_lo, hr_hi⟩ := hBs r (List.mem_cons_of_mem p hr)
      have hkle : p.2 ≤ r.2 := (hpw.1 r hr).2
      have hp_pos : 0 < ∑ v ∈ p.1, q v := lt_of_lt_of_le (div_pos hQ (by positivity)) hp_lo
      have hr_pos : 0 < ∑ v ∈ r.1, q v := lt_of_lt_of_le (div_pos hQ (by positivity)) hr_lo
      have hT_mono : Q / (2 : ℝ) ^ (2 ^ (r.2 - 1)) ≤ Q / (2 : ℝ) ^ (2 ^ (p.2 - 1)) :=
        div_le_div_of_nonneg_left hQ.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hr_lt_Tpm1 : ∑ v ∈ r.1, q v < Q / (2 : ℝ) ^ (2 ^ (p.2 - 1)) :=
        lt_of_lt_of_le hr_hi hT_mono
      have hlog_cmp : Real.log (2 * Q / ∑ v ∈ p.1, q v) ≤
          2 * Real.log (2 * Q / ∑ v ∈ r.1, q v) := by
        calc Real.log (2 * Q / ∑ v ∈ p.1, q v)
            ≤ Real.log (2 * Q / (Q / (2 : ℝ) ^ (2 ^ p.2))) :=
              Real.log_le_log (div_pos (by positivity) hp_pos)
                (div_le_div_of_nonneg_left (by positivity) (div_pos hQ (by positivity)) hp_lo)
          _ ≤ 2 * Real.log (2 * Q / (Q / (2 : ℝ) ^ (2 ^ (p.2 - 1)))) :=
              log_two_pow_thresh_le hQ hpk1
          _ ≤ 2 * Real.log (2 * Q / ∑ v ∈ r.1, q v) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos (by positivity) (div_pos hQ (by positivity)))
                  (div_le_div_of_nonneg_left (by positivity) hr_pos hr_lt_Tpm1.le)) (by norm_num)
      have hlog_r_pos : 0 < Real.log (2 * Q / ∑ v ∈ r.1, q v) := by linarith
      rw [div_le_div_iff₀ hlog_r_pos hlog_p_pos]
      linarith
    have hsplit : (rest.map fun r ↦
        (((restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) /
          Real.log (2 * Q / ∑ v ∈ r.1, q v)).sum ≤
        (rest.map fun r ↦
          (((restrictGraph H (A \ p.1)).edgeBoundaryFinset r.1).card : ℝ) /
            Real.log (2 * Q / ∑ v ∈ r.1, q v)).sum +
        (2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) *
          ((rest.map fun r ↦ (((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
            e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card).sum : ℝ) := by
      have haux : ∀ L : List (Finset U × ℕ),
          (∀ r ∈ L, r.1 ⊆ A \ p.1 ∧
            1 / Real.log (2 * Q / ∑ v ∈ r.1, q v) ≤ 2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) →
          (L.map fun r ↦
            (((restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) /
              Real.log (2 * Q / ∑ v ∈ r.1, q v)).sum ≤
          (L.map fun r ↦
            (((restrictGraph H (A \ p.1)).edgeBoundaryFinset r.1).card : ℝ) /
              Real.log (2 * Q / ∑ v ∈ r.1, q v)).sum +
          (2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) *
            ((L.map fun r ↦ (((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
              e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card).sum : ℝ) := by
        intro L
        induction L with
        | nil => intros; simp
        | cons r L' ihL =>
          intro hL
          obtain ⟨hr_sub, hr_inv⟩ := hL r List.mem_cons_self
          have hL' := ihL fun s hs ↦ hL s (List.mem_cons_of_mem r hs)
          have hcard_eq := card_edgeBoundaryFinset_restrict_split H hr_sub
          have hcast : (((restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) =
              (((restrictGraph H (A \ p.1)).edgeBoundaryFinset r.1).card : ℝ) +
              ((((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
                e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) := by
            exact_mod_cast hcard_eq
          have hterm : ((((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
                e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) /
                Real.log (2 * Q / ∑ v ∈ r.1, q v) ≤
              (2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) *
                ((((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
                  e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card : ℝ) := by
            rw [div_eq_mul_one_div, mul_comm]
            exact mul_le_mul_of_nonneg_right hr_inv (Nat.cast_nonneg _)
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [hcast, add_div]
          linarith
      exact haux rest fun r hr ↦ ⟨hrest_sub r hr, hinv_le r hr⟩
    have hcross_le : ((rest.map fun r ↦ (((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
          e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card).sum : ℝ) ≤
        (((restrictGraph H A).edgeBoundaryFinset p.1).card : ℝ) := by
      exact_mod_cast sum_card_cross_edges_le H rest hrest_sub (hpw.2.imp fun h ↦ h.1)
    have hmul_le : (2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) *
          ((rest.map fun r ↦ (((restrictGraph H A).edgeBoundaryFinset p.1).filter fun e ↦
            e ∈ (restrictGraph H A).edgeBoundaryFinset r.1).card).sum : ℝ) ≤
        2 * ((((restrictGraph H A).edgeBoundaryFinset p.1).card : ℝ) /
          Real.log (2 * Q / ∑ v ∈ p.1, q v)) := by
      calc _ ≤ (2 / Real.log (2 * Q / ∑ v ∈ p.1, q v)) *
              (((restrictGraph H A).edgeBoundaryFinset p.1).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcross_le (div_nonneg (by norm_num) hlog_p_pos.le)
        _ = 2 * ((((restrictGraph H A).edgeBoundaryFinset p.1).card : ℝ) /
              Real.log (2 * Q / ∑ v ∈ p.1, q v)) := by ring
    simp only [List.map_cons, List.sum_cons, peelCost]
    linarith

private lemma run_single_phase {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {L : ℝ} (hL : 0 < L)
    {q : U → ℝ} (hq : ∀ v, 0 ≤ q v) {Q : ℝ} (hQ : 0 < Q)
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {dbar : ℝ} (hdbar : 0 < dbar) :
    ∀ (n : ℕ) (A : Finset U), A.card ≤ n →
      activeEdgeLen H A ℓ ≤ L →
      (∀ u ∈ A, ∑ v ∈ activeBall H A ℓ u (((K - (k - 1) : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
        Q / (2 : ℝ) ^ (2 ^ (k - 1))) →
      ∃ (Bs : List (Finset U × ℕ)) (A' : Finset U),
        A' = Bs.foldl (fun S p ↦ S \ p.1) A ∧
        A' ⊆ A ∧
        (∀ p ∈ Bs, p.1 ⊆ A ∧ p.2 = k ∧
          Q / (2 : ℝ) ^ (2 ^ k) ≤ ∑ v ∈ p.1, q v ∧
          ∑ v ∈ p.1, q v < Q / (2 : ℝ) ^ (2 ^ (k - 1))) ∧
        (Bs.Pairwise fun p₁ p₂ ↦ Disjoint p₁.1 p₂.1 ∧ p₁.2 ≤ p₂.2) ∧
        (∀ p ∈ Bs, Disjoint p.1 A') ∧
        ∑ v ∈ A, q v = (Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum + ∑ v ∈ A', q v ∧
        (∀ u ∈ A', ∑ v ∈ activeBall H A' ℓ u (((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
          Q / (2 : ℝ) ^ (2 ^ k)) ∧
        peelCost H q Q A Bs ≤
          (8 * (K : ℝ) / dbar) *
            ((activeEdgeLen H A ℓ - activeEdgeLen H A' ℓ) +
              ((Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) := by
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨[], A, rfl, Subset.rfl, by simp, List.Pairwise.nil, by simp, by simp, ?_, ?_⟩
    · intro u hu; rw [hA] at hu; exact absurd hu (Finset.notMem_empty u)
    · simp [peelCost]
  | succ n ih =>
    intro A hcard hAL hinv
    by_cases hex : ∃ u ∈ A,
        Q / (2 : ℝ) ^ (2 ^ k) ≤
          ∑ v ∈ activeBall H A ℓ u (((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v
    · obtain ⟨u, huA, hlow⟩ := hex
      obtain ⟨B, hBA, huB, hqB_lo, hqB_hi, hbd⟩ :=
        exists_good_ball A hℓ hL hAL hq hQ hk1 hkK hdbar huA hlow (hinv u huA)
      have hcard' : (A \ B).card ≤ n := by
        have hlt : (A \ B).card < A.card := Finset.card_lt_card
          (Finset.sdiff_ssubset hBA ⟨u, huB⟩)
        omega
      have hAL' : activeEdgeLen H (A \ B) ℓ ≤ L :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (edgeFinset_restrictGraph_subset H Finset.sdiff_subset) fun e _ _ ↦ hℓ e).trans hAL
      have hinv' : ∀ v ∈ A \ B,
          ∑ w ∈ activeBall H (A \ B) ℓ v (((K - (k - 1) : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q w <
            Q / (2 : ℝ) ^ (2 ^ (k - 1)) := fun v hv ↦
        lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
          (activeBall_mono_set H Finset.sdiff_subset hℓ v _) fun w _ _ ↦ hq w)
          (hinv v (Finset.mem_sdiff.mp hv).1)
      obtain ⟨Bs, A', hfold', hA'sub, hBs, hpw, hdisjA', hsumq, hinvA', hcost⟩ :=
        ih (A \ B) hcard' hAL' hinv'
      refine ⟨(B, k) :: Bs, A', hfold', hA'sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, hinvA',
        ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hBA, rfl, hqB_lo, hqB_hi⟩
        · obtain ⟨h1, h2⟩ := hBs p hp'
          exact ⟨h1.trans Finset.sdiff_subset, h2⟩
      · rw [List.pairwise_cons]
        refine ⟨fun p hp ↦ ⟨Finset.disjoint_of_subset_right (hBs p hp).1 disjoint_sdiff_self_right,
          le_of_eq (hBs p hp).2.1.symm⟩, hpw⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.disjoint_of_subset_right hA'sub disjoint_sdiff_self_right
        · exact hdisjA' p hp'
      · have hsplitA : ∑ v ∈ A, q v = ∑ v ∈ B, q v + ∑ v ∈ A \ B, q v := by
          rw [add_comm, Finset.sum_sdiff hBA]
        simp only [List.map_cons, List.sum_cons]
        linarith
      · have hlog_pos : 0 < Real.log (2 * Q / ∑ v ∈ B, q v) := by
          have hqB_pos : 0 < ∑ v ∈ B, q v := lt_of_lt_of_le (div_pos hQ (by positivity)) hqB_lo
          have h1 : Q / (2 : ℝ) ^ (2 ^ (k - 1)) ≤ Q / 2 :=
            div_le_div_of_nonneg_left hQ.le (by norm_num) (by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by ring
                _ ≤ (2 : ℝ) ^ (2 ^ (k - 1)) :=
                  pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow)
          have h4 : (4 : ℝ) ≤ 2 * Q / ∑ v ∈ B, q v := by
            rw [le_div_iff₀ hqB_pos]; linarith
          exact lt_trans (by norm_num) (one_lt_log_four.trans_le (Real.log_le_log (by norm_num) h4))
        have hstep_div : (((restrictGraph H A).edgeBoundaryFinset B).card : ℝ) /
            Real.log (2 * Q / ∑ v ∈ B, q v) ≤
            (8 * (K : ℝ) / dbar) *
              ((activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ) +
                (∑ v ∈ B, q v) / Q * L) := by
          rw [div_le_iff₀ hlog_pos]
          linarith
        simp only [peelCost, List.map_cons, List.sum_cons]
        have hadd_alg :
            (8 * (K : ℝ) / dbar) *
              ((activeEdgeLen H A ℓ - activeEdgeLen H (A \ B) ℓ) + (∑ v ∈ B, q v) / Q * L) +
            (8 * (K : ℝ) / dbar) *
              ((activeEdgeLen H (A \ B) ℓ - activeEdgeLen H A' ℓ) +
                ((Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) =
            (8 * (K : ℝ) / dbar) *
              ((activeEdgeLen H A ℓ - activeEdgeLen H A' ℓ) +
                ((∑ v ∈ B, q v + (Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum) / Q) * L) := by
          ring
        linarith
    · push Not at hex
      exact ⟨[], A, rfl, Subset.rfl, by simp, List.Pairwise.nil, by simp, by simp, hex,
        by simp [peelCost]⟩

private lemma peelCost_append (H : SimpleGraph U) [DecidableRel H.Adj]
    (q : U → ℝ) (Q : ℝ) :
    ∀ (Bs₁ Bs₂ : List (Finset U × ℕ)) (A : Finset U),
      peelCost H q Q A (Bs₁ ++ Bs₂) =
        peelCost H q Q A Bs₁ +
          peelCost H q Q (Bs₁.foldl (fun S p ↦ S \ p.1) A) Bs₂ := by
  intro Bs₁
  induction Bs₁ with
  | nil => intros; simp [peelCost]
  | cons p rest ih =>
    intro Bs₂ A
    simp only [List.cons_append, peelCost, List.foldl_cons, ih Bs₂ (A \ p.1), add_assoc]

private lemma run_all_phases {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {L : ℝ} (hL : 0 < L)
    {q : U → ℝ} (hq : ∀ v, 0 ≤ q v) {Q : ℝ} (hQ_eq : Q = ∑ v, q v) (hQ : 0 < Q)
    {K : ℕ} {dbar : ℝ} (hdbar : 0 < dbar)
    (hAL_univ : activeEdgeLen H Finset.univ ℓ ≤ L)
    (hsmall : ∀ u : U,
      ∑ v ∈ activeBall H Finset.univ ℓ u (((K - 0 : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
        Q / (2 : ℝ) ^ (2 ^ 0)) :
    ∀ k : ℕ, k ≤ K →
      ∃ (Bs : List (Finset U × ℕ)) (A : Finset U),
        A = Bs.foldl (fun S p ↦ S \ p.1) Finset.univ ∧
        (∀ p ∈ Bs, 1 ≤ p.2 ∧ p.2 ≤ k ∧
          Q / (2 : ℝ) ^ (2 ^ p.2) ≤ ∑ v ∈ p.1, q v ∧
          ∑ v ∈ p.1, q v < Q / (2 : ℝ) ^ (2 ^ (p.2 - 1))) ∧
        (Bs.Pairwise fun p₁ p₂ ↦ Disjoint p₁.1 p₂.1 ∧ p₁.2 ≤ p₂.2) ∧
        (∀ p ∈ Bs, Disjoint p.1 A) ∧
        Q = (Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum + ∑ v ∈ A, q v ∧
        (∀ u ∈ A, ∑ v ∈ activeBall H A ℓ u (((K - k : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
          Q / (2 : ℝ) ^ (2 ^ k)) ∧
        peelCost H q Q Finset.univ Bs ≤
          (8 * (K : ℝ) / dbar) *
            ((activeEdgeLen H Finset.univ ℓ - activeEdgeLen H A ℓ) +
              ((Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], Finset.univ, rfl, by simp, List.Pairwise.nil, by simp, by simp [hQ_eq], ?_, ?_⟩
    · intro u _; exact hsmall u
    · simp [peelCost]
  | succ k ih =>
    intro hkK
    obtain ⟨Bs₁, A₁, hfold₁, hBs₁, hpw₁, hdisj₁, hsum₁, hinv₁, hcost₁⟩ :=
      ih (Nat.le_of_succ_le hkK)
    have hAL₁ : activeEdgeLen H A₁ ℓ ≤ L :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (edgeFinset_restrictGraph_subset H (Finset.subset_univ A₁)) fun e _ _ ↦ hℓ e).trans hAL_univ
    obtain ⟨Bs₂, A₂, hfold₂, hA₂sub, hBs₂, hpw₂, hdisj₂, hsum₂, hinv₂, hcost₂⟩ :=
      run_single_phase hℓ hL hq hQ (Nat.succ_pos k) hkK hdbar A₁.card A₁ le_rfl hAL₁
        (by simpa using hinv₁)
    refine ⟨Bs₁ ++ Bs₂, A₂, ?_, ?_, ?_, ?_, ?_, hinv₂, ?_⟩
    · rw [List.foldl_append, ← hfold₁, hfold₂]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨h1, h2, h3, h4⟩ := hBs₁ p hp1
        exact ⟨h1, h2.trans (Nat.le_succ k), h3, h4⟩
      · obtain ⟨_, h2, h3, h4⟩ := hBs₂ p hp2
        rw [h2]; exact ⟨Nat.succ_pos k, le_rfl, h3, h4⟩
    · rw [List.pairwise_append]
      refine ⟨hpw₁, hpw₂, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
      exact ⟨Finset.disjoint_of_subset_right (hBs₂ p₂ hp₂).1 (hdisj₁ p₁ hp₁),
        (hBs₁ p₁ hp₁).2.1.trans ((Nat.le_succ k).trans_eq (hBs₂ p₂ hp₂).2.1.symm)⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact Finset.disjoint_of_subset_right hA₂sub (hdisj₁ p hp1)
      · exact hdisj₂ p hp2
    · rw [List.map_append, List.sum_append]
      linarith
    · rw [peelCost_append, ← hfold₁, List.map_append, List.sum_append]
      have hadd_alg :
          (8 * (K : ℝ) / dbar) *
            ((activeEdgeLen H Finset.univ ℓ - activeEdgeLen H A₁ ℓ) +
              ((Bs₁.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) +
          (8 * (K : ℝ) / dbar) *
            ((activeEdgeLen H A₁ ℓ - activeEdgeLen H A₂ ℓ) +
              ((Bs₂.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) =
          (8 * (K : ℝ) / dbar) *
            ((activeEdgeLen H Finset.univ ℓ - activeEdgeLen H A₂ ℓ) +
              (((Bs₁.map fun p ↦ ∑ v ∈ p.1, q v).sum +
                (Bs₂.map fun p ↦ ∑ v ∈ p.1, q v).sum) / Q) * L) := by
        ring
      linarith

private lemma exists_mem_lt_of_sum_lt {α : Type*} (f g : α → ℝ) :
    ∀ (L : List α), (L.map f).sum < (L.map g).sum → ∃ x ∈ L, f x < g x := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    intro h
    simp only [List.map_cons, List.sum_cons] at h
    rcases lt_or_ge (f a) (g a) with hlt | hge
    · exact ⟨a, List.mem_cons_self, hlt⟩
    · obtain ⟨x, hx, hfx⟩ := ih (by linarith)
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private lemma list_sum_map_mul {α : Type*} (c : ℝ) (f : α → ℝ) (L : List α) :
    (L.map fun x ↦ c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Deterministic $K$-phase Leighton–Rao log-log bound**: on a finite connected simple graph `H`
with nonnegative vertex weights `q` (total `Q > 0`), minimum positive weight `Q / 2^(2^K) < q(u)`
(`1 ≤ K`), and logarithmic cut expansion `β * q(S) * log (2 Q / q(S)) ≤ |∂_H S|` for every cut
`S` with `0 < q(S) ≤ Q / 2`, every nonnegative edge-length function `ℓ` satisfies
`∑ u, ∑ v, (q u * q v / Q) * weightedDist H ℓ u v ≤ (96 * K / β) * ∑ e ∈ H.edgeFinset, ℓ e`. -/
theorem weightedDist_avg_le_of_log_cut_bound {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) (q : U → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hQ : 0 < ∑ u, q u) {K : ℕ} (hK : 1 ≤ K)
    (hq_min : ∀ u, 0 < q u → (∑ v, q v) / (2 : ℝ) ^ (2 ^ K) < q u)
    {β : ℝ} (hβ : 0 < β)
    (hcut : ∀ S : Finset U, 0 < ∑ u ∈ S, q u → ∑ u ∈ S, q u ≤ (∑ v, q v) / 2 →
      β * (∑ u ∈ S, q u) * Real.log (2 * (∑ v, q v) / ∑ u ∈ S, q u) ≤
        ((H.edgeBoundaryFinset S).card : ℝ))
    (ℓ : Sym2 U → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) :
    ∑ u, ∑ v, (q u * q v / ∑ w, q w) * weightedDist H ℓ u v ≤
      (96 * (K : ℝ) / β) * ∑ e ∈ H.edgeFinset, ℓ e := by
  set Q := ∑ w, q w
  set L := ∑ e ∈ H.edgeFinset, ℓ e
  set lam := 96 * (K : ℝ) / β
  by_contra hlt
  push Not at hlt
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := div_pos (by positivity) hβ
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun e _ ↦ hℓ e
  have hL_pos : 0 < L := by
    by_contra hL0
    have hLeq : L = 0 := le_antisymm (not_lt.mp hL0) hL_nonneg
    have hℓ0 : ∀ e ∈ H.edgeFinset, ℓ e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hℓ e).mp hLeq
    have hd0 : ∀ u v : U, weightedDist H ℓ u v = 0 := fun u v ↦ by
      obtain ⟨p⟩ := hconn.preconnected u v
      have hlen0 : walkLength ℓ p = 0 := by
        rw [walkLength_def]
        refine List.sum_eq_zero fun r hr ↦ ?_
        rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
        exact hℓ0 e (mem_edgeFinset.mpr (p.edges_subset_edgeSet he))
      exact le_antisymm ((weightedDist_le_walkLength hℓ p).trans_eq hlen0)
        (weightedDist_nonneg hℓ u v)
    have hsum0 : ∑ u, ∑ v, (q u * q v / Q) * weightedDist H ℓ u v = 0 := by
      simp [hd0]
    rw [hsum0, hLeq, mul_zero] at hlt
    exact lt_irrefl _ hlt
  set dbar := (∑ u, ∑ v, q u * q v * weightedDist H ℓ u v) / Q ^ 2
  have hQdbar : Q * dbar = ∑ u, ∑ v, (q u * q v / Q) * weightedDist H ℓ u v := by
    have h1 : ∑ u, ∑ v, (q u * q v / Q) * weightedDist H ℓ u v =
        (∑ u, ∑ v, q u * q v * weightedDist H ℓ u v) * Q⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [h1]
    dsimp only [dbar]
    field_simp [hQ.ne']
  have hlamL_lt : lam * L < Q * dbar := hQdbar ▸ hlt
  have hdbar_pos : 0 < dbar := by
    have : 0 < Q * dbar := lt_trans (mul_pos hlam_pos hL_pos) hlamL_lt
    exact pos_of_mul_pos_right this hQ.le
  by_cases hheavy : ∃ u₀ : U,
      Q / 2 ≤ ∑ v ∈ (Finset.univ.filter fun v ↦ weightedDist H ℓ u₀ v ≤ dbar / 4), q v
  · obtain ⟨u₀, hu₀⟩ := hheavy
    have htri_sum : Q ^ 2 * dbar ≤ 2 * Q * ∑ v, q v * weightedDist H ℓ u₀ v := by
      have h1 : Q ^ 2 * dbar = ∑ u, ∑ v, q u * q v * weightedDist H ℓ u v := by
        dsimp only [dbar]; field_simp [hQ.ne']
      rw [h1]
      calc ∑ u, ∑ v, q u * q v * weightedDist H ℓ u v
          ≤ ∑ u, ∑ v, q u * q v * (weightedDist H ℓ u u₀ + weightedDist H ℓ u₀ v) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left
                (weightedDist_triangle hℓ (hconn.preconnected u u₀) (hconn.preconnected u₀ v))
                (mul_nonneg (hq u) (hq v))
        _ = (∑ u, ∑ v, q u * q v * weightedDist H ℓ u u₀) +
              (∑ u, ∑ v, q u * q v * weightedDist H ℓ u₀ v) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = 2 * Q * ∑ v, q v * weightedDist H ℓ u₀ v := by
            have hA : ∑ u, ∑ v, q u * q v * weightedDist H ℓ u u₀ =
                Q * ∑ u, q u * weightedDist H ℓ u₀ u := by
              have : ∀ u, ∑ v, q u * q v * weightedDist H ℓ u u₀ =
                  (q u * weightedDist H ℓ u₀ u) * Q := fun u ↦ by
                rw [weightedDist_symm hℓ (hconn.preconnected u₀ u)]
                dsimp only [Q]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ by ring
              rw [Finset.sum_congr rfl fun u _ ↦ this u, ← Finset.sum_mul, mul_comm]
            have hB : ∑ u, ∑ v, q u * q v * weightedDist H ℓ u₀ v =
                Q * ∑ v, q v * weightedDist H ℓ u₀ v := by
              have : ∀ u, ∑ v, q u * q v * weightedDist H ℓ u₀ v =
                  q u * ∑ v, q v * weightedDist H ℓ u₀ v := fun u ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ by ring
              rw [Finset.sum_congr rfl fun u _ ↦ this u, ← Finset.sum_mul]
            rw [hA, hB]; ring
    have havg_u₀ : Q * dbar / 2 ≤ ∑ v, q v * weightedDist H ℓ u₀ v := by
      have : Q * (Q * dbar) ≤ Q * (2 * ∑ v, q v * weightedDist H ℓ u₀ v) := by linarith
      linarith [le_of_mul_le_mul_left this hQ]
    let φ : U → ℝ := fun v ↦ max 0 (weightedDist H ℓ u₀ v - dbar / 4)
    have hφ_nonneg : ∀ v, 0 ≤ φ v := fun v ↦ le_max_left _ _
    have hφ_sum : Q * dbar / 4 ≤ ∑ v, q v * φ v := by
      have h1 : ∑ v, q v * (weightedDist H ℓ u₀ v - dbar / 4) ≤ ∑ v, q v * φ v :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hq v)
      have h2 : ∑ v, q v * (weightedDist H ℓ u₀ v - dbar / 4) =
          (∑ v, q v * weightedDist H ℓ u₀ v) - Q * (dbar / 4) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
    have hφ_lip : ∀ x y, H.Adj x y → |φ x - φ y| ≤ ℓ s(x, y) := fun x y hxy ↦ by
      have hlip := abs_weightedDist_sub_le hℓ (hconn.preconnected u₀ x) hxy
      have hmax : |max (0 : ℝ) (weightedDist H ℓ u₀ x - dbar / 4) -
          max (0 : ℝ) (weightedDist H ℓ u₀ y - dbar / 4)| ≤
          |weightedDist H ℓ u₀ x - weightedDist H ℓ u₀ y| := by
        set ax := weightedDist H ℓ u₀ x - dbar / 4
        set ay := weightedDist H ℓ u₀ y - dbar / 4
        have hsub : ax - ay = weightedDist H ℓ u₀ x - weightedDist H ℓ u₀ y := by ring
        rw [← hsub, abs_le]
        constructor
        · rcases le_total 0 ax with h1 | h1 <;> rcases le_total 0 ay with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2]; linarith [neg_abs_le (ax - ay)]
          · rw [max_eq_right h1, max_eq_left h2]; linarith [abs_nonneg (ax - ay)]
          · rw [max_eq_left h1, max_eq_right h2]; linarith [neg_abs_le (ax - ay)]
          · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (ax - ay)]
        · rcases le_total 0 ax with h1 | h1 <;> rcases le_total 0 ay with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2]; linarith [le_abs_self (ax - ay)]
          · rw [max_eq_right h1, max_eq_left h2]; linarith [le_abs_self (ax - ay)]
          · rw [max_eq_left h1, max_eq_right h2]; linarith [abs_nonneg (ax - ay)]
          · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (ax - ay)]
      exact hmax.trans hlip
    have hcut_φ : ∀ T : Finset U, T.Nonempty → (∀ v ∈ T, 0 < φ v) →
        ∑ v ∈ T, q v ≤ ∑ v ∈ T, (0 : ℝ) + (1 / β) * ((H.edgeBoundaryFinset T).card : ℝ) := by
      intro T _ hTpos
      simp only [Finset.sum_const_zero, zero_add]
      set B₀ := Finset.univ.filter fun v ↦ weightedDist H ℓ u₀ v ≤ dbar / 4
      have hdisj : Disjoint T B₀ := by
        rw [Finset.disjoint_left]
        intro v hvT hvB
        have hpos : 0 < max 0 (weightedDist H ℓ u₀ v - dbar / 4) := hTpos v hvT
        have hle : weightedDist H ℓ u₀ v ≤ dbar / 4 := (Finset.mem_filter.mp hvB).2
        rw [max_eq_left (by linarith)] at hpos
        exact lt_irrefl _ hpos
      have hqT_le : ∑ v ∈ T, q v ≤ Q / 2 := by
        have hsum_un : ∑ v ∈ T ∪ B₀, q v ≤ Q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hq v
        rw [Finset.sum_union hdisj] at hsum_un
        linarith
      by_cases hqT0 : ∑ v ∈ T, q v = 0
      · rw [hqT0]; exact mul_nonneg (div_nonneg zero_le_one hβ.le) (Nat.cast_nonneg _)
      · have hqT_pos : 0 < ∑ v ∈ T, q v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun v _ ↦ hq v) (Ne.symm hqT0)
        have h4 : (4 : ℝ) ≤ 2 * Q / ∑ v ∈ T, q v := by
          rw [le_div_iff₀ hqT_pos]; linarith
        have hlog1 : (1 : ℝ) ≤ Real.log (2 * Q / ∑ v ∈ T, q v) :=
          one_lt_log_four.le.trans (Real.log_le_log (by norm_num) h4)
        have hbd := hcut T hqT_pos hqT_le
        have h1 : β * ∑ v ∈ T, q v ≤ ((H.edgeBoundaryFinset T).card : ℝ) := by
          calc β * ∑ v ∈ T, q v
              = (β * ∑ v ∈ T, q v) * 1 := by ring
            _ ≤ (β * ∑ v ∈ T, q v) * Real.log (2 * Q / ∑ v ∈ T, q v) :=
                mul_le_mul_of_nonneg_left hlog1 (mul_nonneg hβ.le hqT_pos.le)
            _ ≤ ((H.edgeBoundaryFinset T).card : ℝ) := hbd
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
        linarith
    have hlevel := sum_mul_le_of_cut_bound q 0 φ (1 / β) hφ_nonneg hcut_φ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hlevel
    have hlip_sum : ∑ e ∈ H.edgeFinset, sym2AbsDiff φ e ≤ L := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ x y => exact hφ_lip x y (mem_edgeFinset.mp he)
    have hQdbar_le : Q * dbar / 4 ≤ (1 / β) * L :=
      hφ_sum.trans (hlevel.trans (mul_le_mul_of_nonneg_left hlip_sum (by positivity)))
    have h4_le : 4 / β ≤ lam := by
      dsimp only [lam]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have hcontra : Q * dbar ≤ lam * L := by
      have h4alg : 4 * ((1 / β) * L) = (4 / β) * L := by ring
      calc Q * dbar ≤ (4 / β) * L := by linarith
        _ ≤ lam * L := mul_le_mul_of_nonneg_right h4_le hL_pos.le
    linarith
  · push Not at hheavy
    have hsmall : ∀ u : U,
        ∑ v ∈ activeBall H Finset.univ ℓ u (((K - 0 : ℕ) : ℝ) / (K : ℝ) * (dbar / 4)), q v <
          Q / (2 : ℝ) ^ (2 ^ 0) := by
      intro u
      have hrad : ((K - 0 : ℕ) : ℝ) / (K : ℝ) * (dbar / 4) = dbar / 4 := by
        simp [div_self hK_pos.ne']
      rw [hrad]
      have hpow0 : Q / (2 : ℝ) ^ (2 ^ 0) = Q / 2 := by norm_num
      rw [hpow0]
      have hball_eq : activeBall H Finset.univ ℓ u (dbar / 4) =
          Finset.univ.filter fun v ↦ weightedDist H ℓ u v ≤ dbar / 4 := by
        ext v
        simp only [activeBall, Finset.mem_filter, Finset.mem_univ, true_and, restrictGraph_univ]
        rw [bfDist_card_eq_coe_weightedDist ℓ (hconn.preconnected u v), WithTop.coe_le_coe]
      rw [hball_eq]
      exact hheavy u
    have hAL_univ : activeEdgeLen H Finset.univ ℓ ≤ L := by
      refine le_of_eq ?_
      dsimp only [activeEdgeLen, L]
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ x y => simp [mem_edgeFinset, restrictGraph_adj]
    obtain ⟨Bs, A_end, _, hBs, hpw, _, hsumQ, hinv_end, hcost⟩ :=
      run_all_phases hℓ hL_pos hq rfl hQ hdbar_pos hAL_univ hsmall K le_rfl
    have hA_zero : ∑ v ∈ A_end, q v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      by_contra hne
      have hpos : 0 < q v := lt_of_le_of_ne (hq v) (Ne.symm hne)
      have hradK : ((K - K : ℕ) : ℝ) / (K : ℝ) * (dbar / 4) = 0 := by simp
      have hinv_v := hinv_end v hv
      rw [hradK] at hinv_v
      have hv_mem : v ∈ activeBall H A_end ℓ v 0 := mem_activeBall_self H hv hℓ le_rfl
      have hle_ball : q v ≤ ∑ w ∈ activeBall H A_end ℓ v 0, q w :=
        Finset.single_le_sum (fun w _ ↦ hq w) hv_mem
      linarith [hq_min v hpos]
    have hBs_sumQ : (Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum = Q := by linarith
    have hpeel_le : peelCost H q Q Finset.univ Bs ≤ (16 * (K : ℝ) / dbar) * L := by
      have h1 : activeEdgeLen H Finset.univ ℓ - activeEdgeLen H A_end ℓ ≤ L := by
        linarith [activeEdgeLen_nonneg H A_end hℓ]
      have h2 : ((Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L = L := by
        rw [hBs_sumQ, div_self hQ.ne', one_mul]
      calc peelCost H q Q Finset.univ Bs
          ≤ (8 * (K : ℝ) / dbar) * ((activeEdgeLen H Finset.univ ℓ - activeEdgeLen H A_end ℓ) +
              ((Bs.map fun p ↦ ∑ v ∈ p.1, q v).sum / Q) * L) := hcost
        _ ≤ (8 * (K : ℝ) / dbar) * (L + L) := by
            rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (16 * (K : ℝ) / dbar) * L := by ring
    have hfull_le := sum_full_boundary_le_three_peelCost (H := H) hQ Bs Finset.univ
      (fun p hp ↦ ⟨Finset.subset_univ _, (hBs p hp).1, (hBs p hp).2.2.1, (hBs p hp).2.2.2⟩) hpw
    have hsum_bd_lt :
        (Bs.map fun p ↦ ((H.edgeBoundaryFinset p.1).card : ℝ) /
          Real.log (2 * Q / ∑ v ∈ p.1, q v)).sum <
        (Bs.map fun p ↦ β * ∑ v ∈ p.1, q v).sum := by
      have hmap_eq : (Bs.map fun p ↦ ((H.edgeBoundaryFinset p.1).card : ℝ) /
            Real.log (2 * Q / ∑ v ∈ p.1, q v)) =
          (Bs.map fun p ↦ (((restrictGraph H Finset.univ).edgeBoundaryFinset p.1).card : ℝ) /
            Real.log (2 * Q / ∑ v ∈ p.1, q v)) := by
        refine List.map_congr_left fun p _ ↦ ?_
        congr 3
        ext e
        induction e using Sym2.ind with
        | _ x y => simp [restrictGraph_adj]
      have hmul_sum : (Bs.map fun p ↦ β * ∑ v ∈ p.1, q v).sum = β * Q := by
        rw [list_sum_map_mul, hBs_sumQ]
      rw [hmap_eq, hmul_sum]
      have h48 : (48 * (K : ℝ) / dbar) * L < β * Q := by
        have h1 : (48 * (K : ℝ) / dbar) * L = (β / 2) * (lam * L / dbar) := by
          dsimp only [lam]; field_simp [hβ.ne', hdbar_pos.ne']; ring
        have h2 : lam * L / dbar < Q := (div_lt_iff₀ hdbar_pos).mpr (by linarith)
        have h3 : (β / 2) * (lam * L / dbar) < (β / 2) * Q :=
          mul_lt_mul_of_pos_left h2 (by positivity)
        linarith [mul_pos hβ hQ]
      have h3alg : 3 * ((16 * (K : ℝ) / dbar) * L) = (48 * (K : ℝ) / dbar) * L := by ring
      linarith
    obtain ⟨p, hpBs, hp_lt⟩ := exists_mem_lt_of_sum_lt _ _ Bs hsum_bd_lt
    obtain ⟨hpk1, _, hp_lo, hp_hi⟩ := hBs p hpBs
    have hq_pos : 0 < ∑ v ∈ p.1, q v := lt_of_lt_of_le (div_pos hQ (by positivity)) hp_lo
    have hq_le : ∑ v ∈ p.1, q v ≤ Q / 2 := by
      have h1 : Q / (2 : ℝ) ^ (2 ^ (p.2 - 1)) ≤ Q / 2 :=
        div_le_div_of_nonneg_left hQ.le (by norm_num) (by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by ring
            _ ≤ (2 : ℝ) ^ (2 ^ (p.2 - 1)) :=
              pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow)
      linarith
    have hlog_pos : 0 < Real.log (2 * Q / ∑ v ∈ p.1, q v) := by
      have h4 : (4 : ℝ) ≤ 2 * Q / ∑ v ∈ p.1, q v := by
        rw [le_div_iff₀ hq_pos]; linarith
      exact lt_trans (by norm_num) (one_lt_log_four.trans_le (Real.log_le_log (by norm_num) h4))
    have hcontra := hcut p.1 hq_pos hq_le
    have hp_lt' : ((H.edgeBoundaryFinset p.1).card : ℝ) <
        β * (∑ v ∈ p.1, q v) * Real.log (2 * Q / ∑ v ∈ p.1, q v) := by
      exact (div_lt_iff₀ hlog_pos).mp hp_lt
    linarith

/-- **Primal multicommodity flow existence from logarithmic cut expansion**: combines
`weightedDist_avg_le_of_log_cut_bound` with `exists_multicommodity_flow_of_dist_le` to produce
pairwise unit flows `F u v` on `H` routing product demand `q u * q v / Q` with edge congestion at
most `96 * K / β`. -/
theorem exists_flow_of_log_cut_bound {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) (q : U → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hQ : 0 < ∑ u, q u) {K : ℕ} (hK : 1 ≤ K)
    (hq_min : ∀ u, 0 < q u → (∑ v, q v) / (2 : ℝ) ^ (2 ^ K) < q u)
    {β : ℝ} (hβ : 0 < β)
    (hcut : ∀ S : Finset U, 0 < ∑ u ∈ S, q u → ∑ u ∈ S, q u ≤ (∑ v, q v) / 2 →
      β * (∑ u ∈ S, q u) * Real.log (2 * (∑ v, q v) / ∑ u ∈ S, q u) ≤
        ((H.edgeBoundaryFinset S).card : ℝ)) :
    ∃ F : U → U → U → U → ℝ,
      (∀ u v, H.IsUnitFlow u v (F u v)) ∧
      (∀ x y, ∑ u, ∑ v, (q u * q v / ∑ w, q w) * |F u v x y| ≤ 96 * (K : ℝ) / β) :=
  exists_multicommodity_flow_of_dist_le hconn
    (fun u v ↦ q u * q v / ∑ w, q w)
    (fun u v ↦ div_nonneg (mul_nonneg (hq u) (hq v)) hQ.le)
    (by positivity)
    (fun ℓ hℓ ↦ weightedDist_avg_le_of_log_cut_bound hconn q hq hQ hK hq_min hβ hcut ℓ hℓ)

end PhasePeeling

end PaperLib.SimpleGraph

