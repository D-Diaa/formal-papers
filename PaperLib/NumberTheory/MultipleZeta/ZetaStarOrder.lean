module

public import PaperLib.NumberTheory.MultipleZeta.InfiniteZetaStar

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tail Series Formula, Finite-Endpoint Identity, and Convergence for Infinite MZSVs

This module builds on `PaperLib.NumberTheory.MultipleZeta.InfiniteZetaStar` to establish the
convergence and series expansion theory of infinite multiple zeta-star values under standard Lean
axioms (see `PaperLib.NumberTheory.MultipleZeta.ZetaStarBijection` for the constant-sequence
evaluations $A_s$, strict lexicographic order reversal, and bijection onto $(1, +\infty)$):
* summability and monotonicity of finite multiple zeta-star truncations and the finite-prefix
  tail decomposition $\zeta^\star(P, i, T) = \sum_{m=1}^\infty \Lambda_P(m) m^{-i} G(m, T)$;
* recurrence and convergence of the bounded tail sums $G(m, \{s\}^\ell) \to F_m(s)$ as
  $\ell \to \infty$;
* the infinite tail series identity
  $\eta(P, i, \{s\}^\infty) = \sum_{m=1}^\infty \Lambda_P(m) m^{-i} F_m(s)$ for all admissible
  tails ($s \ge 1$) and the finite-endpoint evaluation
  $\eta(P, i + 1, \{1\}^\infty) = \zeta^\star(P, i)$;
* general convergence $\zeta^\star(k_0, \dots, k_{r-1}) \to \eta(k)$ for every admissible
  infinite index sequence $k \in \mathcal{T}$.

## Main declarations

- `MultipleZeta.one_le_multipleZetaStar`, `MultipleZeta.multipleZetaStar_le_of_forall_le`,
  `MultipleZeta.multipleZetaStar_lt_append_singleton`,
  `MultipleZeta.monotone_multipleZetaStar_trunc`: positivity, monotonicity, and comparison for
  finite MZSVs
- `MultipleZeta.boundedTailSum`, `MultipleZeta.multipleZetaStar_append_singleton_append`:
  finite tail sums $G(m, T)$ and prefix--pivot--tail decomposition
- `MultipleZeta.summable_prefixTailSum_div_pow_mul_tailProdFactor`,
  `MultipleZeta.hasSum_infMultipleZetaStar_tail`,
  `MultipleZeta.infMultipleZetaStar_prepend_snoc_constSeq`,
  `MultipleZeta.infMultipleZetaStar_prepend_succ_const_one`,
  `MultipleZeta.tendsto_multipleZetaStar_of_isAdmissibleInfIndex`: tail series formula,
  finite-endpoint identity, and convergence for all $k \in \mathcal{T}$
-/

@[expose] public section

namespace MultipleZeta

open Filter
open scoped Topology

/-! ### Finite Multiple Zeta-Star Comparison and Tail Decomposition -/

section FiniteComparisonAndTail

/-- Summability of the defining series for `MultipleZeta.multipleZetaStar` on admissible tuples. -/
private lemma summable_multipleZetaStar_aux {P : List ℕ} (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) :
    Summable (fun n : {n : Fin P.length → ℕ // Antitone n} ↦
      ∏ i : Fin P.length, 1 / ((n.1 i + 1 : ℝ) ^ P[i])) := by
  let ι : {n : Fin P.length → ℕ // Antitone n} →
      {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 1 ≤ n i} :=
    fun n ↦ ⟨fun i ↦ n.1 i + 1, fun _ _ hij ↦ Nat.add_le_add_right (n.2 hij) 1,
      fun _ ↦ by simp⟩
  have hι_inj : Function.Injective ι := fun n₁ n₂ h ↦ Subtype.ext (funext fun i ↦ by
    have heq := congr_fun (congr_arg Subtype.val h) i
    dsimp only [ι] at heq
    omega)
  exact ((summable_prefixTailSum hP1 hP0 1).comp_injective hι_inj).congr fun n ↦ by
    dsimp only [Function.comp_apply, ι]
    push_cast
    rfl

/-- Every admissible finite tuple satisfies $1 \le \zeta^\star(P)$. -/
theorem one_le_multipleZetaStar {P : List ℕ} (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) :
    1 ≤ multipleZetaStar P := by
  rw [multipleZetaStar_def]
  have hsum := summable_multipleZetaStar_aux hP1 hP0
  let z₀ : {n : Fin P.length → ℕ // Antitone n} := ⟨fun _ ↦ 0, antitone_const⟩
  have hz₀ : (∏ i : Fin P.length, 1 / ((z₀.1 i + 1 : ℝ) ^ P[i])) = 1 := by
    simp [z₀]
  calc
    (1 : ℝ) = ∏ i : Fin P.length, 1 / ((z₀.1 i + 1 : ℝ) ^ P[i]) := hz₀.symm
    _ ≤ ∑' n : {n : Fin P.length → ℕ // Antitone n},
          ∏ i : Fin P.length, 1 / ((n.1 i + 1 : ℝ) ^ P[i]) :=
        hsum.le_tsum z₀ fun _ _ ↦ by positivity

/-- Pointwise exponent comparison: smaller exponents yield larger multiple zeta-star values. -/
theorem multipleZetaStar_le_of_forall_le {P Q : List ℕ} (hlen : P.length = Q.length)
    (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hQ0 : ∀ h : Q ≠ [], 2 ≤ Q[0]'(List.length_pos_of_ne_nil h))
    (hle : ∀ (i : ℕ) (hP : i < P.length) (hQ : i < Q.length), Q[i] ≤ P[i]) :
    multipleZetaStar P ≤ multipleZetaStar Q := by
  rw [multipleZetaStar_def, multipleZetaStar_def]
  let e : {n : Fin P.length → ℕ // Antitone n} ≃ {n : Fin Q.length → ℕ // Antitone n} :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (Fin.cast hlen.symm i), fun _ _ hab ↦ n.2 hab⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (Fin.cast hlen i), fun _ _ hab ↦ n.2 hab⟩
      left_inv := fun n ↦ Subtype.ext (funext fun _ ↦ congr_arg n.1 (Fin.ext rfl))
      right_inv := fun n ↦ Subtype.ext (funext fun _ ↦ congr_arg n.1 (Fin.ext rfl)) }
  rw [← e.tsum_eq]
  have hP1 : ∀ x ∈ P, 1 ≤ x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiQ : i < Q.length := hlen ▸ hi
    exact le_trans (hQ1 Q[i] (List.getElem_mem hiQ)) (hle i hi hiQ)
  have hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h) := fun h ↦ by
    have h0P : 0 < P.length := List.length_pos_of_ne_nil h
    have h0Q : 0 < Q.length := hlen ▸ h0P
    exact le_trans (hQ0 (List.ne_nil_of_length_pos h0Q)) (hle 0 h0P h0Q)
  refine (summable_multipleZetaStar_aux hP1 hP0).tsum_le_tsum (fun n ↦ ?_)
    ((summable_multipleZetaStar_aux hQ1 hQ0).comp_injective e.injective)
  have hprod := Fintype.prod_equiv (finCongr hlen)
    (fun i : Fin P.length ↦ 1 / ((n.1 i + 1 : ℝ) ^ P[i]))
    (fun i : Fin Q.length ↦
      1 / (((e n).1 i + 1 : ℝ) ^ P[(Fin.cast hlen.symm i).val]'(by omega)))
    (fun i ↦ by simp only [e, finCongr_apply]; rfl)
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hn_ge1 : (1 : ℝ) ≤ (e n).1 i + 1 := by
    have : (0 : ℝ) ≤ (e n).1 i := Nat.cast_nonneg _
    linarith
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hn_ge1 (hle i.val (by omega) i.isLt))

/-- Appending any positive exponent $j \ge 1$ to a nonempty admissible tuple strictly increases
its multiple zeta-star value. -/
theorem multipleZetaStar_lt_append_singleton {P : List ℕ} (hPne : P ≠ [])
    (hP0 : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne)) (hP1 : ∀ x ∈ P, 1 ≤ x)
    {j : ℕ} (hj : 1 ≤ j) :
    multipleZetaStar P < multipleZetaStar (P ++ [j]) := by
  rw [multipleZetaStar_def, multipleZetaStar_def]
  have h1' : ∀ x ∈ P ++ [j], 1 ≤ x := fun x hx ↦
    (List.mem_append.mp hx).elim (hP1 x) (fun h ↦ by rw [List.mem_singleton.mp h]; exact hj)
  have h0' : ∀ h : P ++ [j] ≠ [], 2 ≤ (P ++ [j])[0]'(List.length_pos_of_ne_nil h) := by
    intro _
    rw [List.getElem_append_left (List.length_pos_of_ne_nil hPne)]
    exact hP0
  have hsum_big := summable_multipleZetaStar_aux h1' h0'
  let ι : {n : Fin P.length → ℕ // Antitone n} →
      {q : Fin (P ++ [j]).length → ℕ // Antitone q} :=
    fun n ↦ ⟨fun k ↦ if h : k.val < P.length then n.1 ⟨k.val, h⟩ else 0,
      fun a b hab ↦ by
        have hle : a.val ≤ b.val := hab
        dsimp only
        by_cases ha : a.val < P.length
        · by_cases hb : b.val < P.length
          · simp only [ha, hb, ↓reduceDIte]
            exact n.2 hle
          · simp only [ha, hb, ↓reduceDIte]
            exact Nat.zero_le _
        · by_cases hb : b.val < P.length
          · omega
          · simp only [ha, hb, ↓reduceDIte]
            exact le_rfl⟩
  have hι_inj : Function.Injective ι := fun n₁ n₂ h ↦ Subtype.ext (funext fun i ↦ by
    have heq := congr_fun (congr_arg Subtype.val h) ⟨i.val, by simp⟩
    dsimp only [ι] at heq
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt] at heq
    exact heq)
  let f : {q : Fin (P ++ [j]).length → ℕ // Antitone q} → ℝ :=
    fun q ↦ ∏ i : Fin (P ++ [j]).length, 1 / ((q.1 i + 1 : ℝ) ^ (P ++ [j])[i])
  have hf_eq : ∀ n, f (ι n) = ∏ i : Fin P.length, 1 / ((n.1 i + 1 : ℝ) ^ P[i]) := by
    intro n
    dsimp only [f, ι]
    have hlen : (P ++ [j]).length = P.length + 1 := by simp
    let e : Fin (P.length + 1) ≃ Fin (P ++ [j]).length := finCongr hlen.symm
    have hprod := Fintype.prod_equiv e
      (fun i : Fin (P.length + 1) ↦
        1 / (((if h : (e i).val < P.length then n.1 ⟨(e i).val, h⟩ else 0 : ℕ) + 1 : ℝ) ^
          (P ++ [j])[e i]))
      (fun i : Fin (P ++ [j]).length ↦
        1 / (((if h : i.val < P.length then n.1 ⟨i.val, h⟩ else 0 : ℕ) + 1 : ℝ) ^
          (P ++ [j])[i]))
      (fun _ ↦ rfl)
    rw [← hprod, Fin.prod_univ_castSucc]
    have hnot : ¬ (e (Fin.last P.length)).val < P.length := by simp [e]
    rw [dite_eq_right hnot]
    simp only [CharP.cast_eq_zero, zero_add, one_pow, div_one, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (e i.castSucc).val < P.length := by simp [e, i.isLt]
    rw [dite_eq_left hi]
    have hval : (e i.castSucc).val = i.val := by simp [e]
    have hidx : (⟨(e i.castSucc).val, hi⟩ : Fin P.length) = i := Fin.ext hval
    have hget : (P ++ [j])[e i.castSucc] = P[i] := by
      rw [Fin.getElem_fin, List.getElem_append_left (by simp [e])]
      congr 1
    rw [hget, hidx]
    rfl
  simp_rw [← hf_eq]
  let q₀ : {q : Fin (P ++ [j]).length → ℕ // Antitone q} := ⟨fun _ ↦ 1, antitone_const⟩
  have hq₀_not_mem : ∀ n, ι n ≠ q₀ := fun n h ↦ by
    have heq := congr_fun (congr_arg Subtype.val h) ⟨P.length, by simp⟩
    dsimp only [ι, q₀] at heq
    rw [dite_eq_right (lt_irrefl _)] at heq
    omega
  have hq₀_pos : 0 < f q₀ := Finset.prod_pos fun i _ ↦ by dsimp [q₀]; positivity
  let f₁ : {q : Fin (P ++ [j]).length → ℕ // Antitone q} → ℝ :=
    fun q ↦ if q = q₀ then f q₀ else 0
  let f₂ : {q : Fin (P ++ [j]).length → ℕ // Antitone q} → ℝ :=
    fun q ↦ if q = q₀ then 0 else f q
  have hsum₁ : Summable f₁ := (hasSum_ite_eq q₀ (f q₀)).summable
  have hsum₂ : Summable f₂ := by
    refine hsum_big.of_nonneg_of_le (fun q ↦ by dsimp [f₂]; split_ifs <;> positivity)
      (fun q ↦ by dsimp [f₂]; split_ifs <;> [positivity; exact le_rfl])
  have hf_add : (fun q ↦ f₁ q + f₂ q) = f := funext fun q ↦ by
    dsimp [f₁, f₂]
    by_cases h : q = q₀ <;> simp [h]
  have htsum₁ : (∑' q, f₁ q) = f q₀ := (hasSum_ite_eq q₀ (f q₀)).tsum_eq
  have hle₂ : (∑' n, f (ι n)) ≤ ∑' q, f₂ q := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun s ↦ ?_
    have himg : (∑ n ∈ s, f (ι n)) = ∑ q ∈ s.image ι, f₂ q := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hι_inj h)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [f₂]
      have hne : ι n ≠ q₀ := hq₀_not_mem n
      simp only [hne, ↓reduceIte]
    rw [himg]
    exact hsum₂.sum_le_tsum _ fun q _ ↦ by dsimp [f₂]; split_ifs <;> positivity
  have hrhs : (∑' q, f q) = f q₀ + ∑' q, f₂ q := by
    have hsum_eq : (∑' q, f q) = ∑' q, (f₁ q + f₂ q) :=
      tsum_congr fun q ↦ (congr_fun hf_add q).symm
    rw [hsum_eq, hsum₁.tsum_add hsum₂, htsum₁]
  calc
    (∑' n, f (ι n)) ≤ ∑' q, f₂ q := hle₂
    _ < f q₀ + ∑' q, f₂ q := lt_add_of_pos_left _ hq₀_pos
    _ = ∑' q, f q := hrhs.symm

/-- Finite truncations $r \mapsto \zeta^\star(k_0, \dots, k_{r-1})$ of any sequence with
$k_0 \ge 2$ and $k_j \ge 1$ are monotone increasing. -/
theorem monotone_multipleZetaStar_trunc {k : ℕ → ℕ} (hk1 : ∀ j, 1 ≤ k j) (hk0 : 2 ≤ k 0) :
    Monotone (fun r : ℕ ↦ multipleZetaStar (List.ofFn fun i : Fin r ↦ k i)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  rw [List.ofFn_succ']
  cases r with
  | zero =>
    simp only [List.ofFn_zero, multipleZetaStar_nil]
    exact one_le_multipleZetaStar (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hk1 0)
      (fun _ ↦ by simpa using hk0)
  | succ r' =>
    rw [List.concat_eq_append]
    have hne : (List.ofFn fun i : Fin (r' + 1) ↦ k i) ≠ [] := by simp
    have h0 : 2 ≤ (List.ofFn fun i : Fin (r' + 1) ↦ k i)[0] := by simpa using hk0
    have h1 : ∀ x ∈ (List.ofFn fun i : Fin (r' + 1) ↦ k i), 1 ≤ x := fun x hx ↦ by
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact hk1 i
    exact (multipleZetaStar_lt_append_singleton hne h0 h1 (hk1 (r' + 1))).le

/-- Finite bounded tail sum
$G(m, T) = \sum_{m \ge u_1 \ge \cdots \ge u_\ell \ge 1} \prod_{a=1}^\ell u_a^{-T_a}$. -/
noncomputable def boundedTailSum (m : ℕ) (T : List ℕ) : ℝ :=
  ∑' u : {u : Fin T.length → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)},
    ∏ a : Fin T.length, 1 / ((u.1 a : ℝ) ^ T[a])

/-- Definitional equality for `MultipleZeta.boundedTailSum`. -/
theorem boundedTailSum_def (m : ℕ) (T : List ℕ) :
    boundedTailSum m T =
      ∑' u : {u : Fin T.length → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)},
        ∏ a : Fin T.length, 1 / ((u.1 a : ℝ) ^ T[a]) :=
  rfl

private def boundedTailNilEquiv (m : ℕ) :
    {u : Fin 0 → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- For the empty tail $T = \varnothing$, $G(m, \varnothing) = 1$. -/
@[simp, grind =]
theorem boundedTailSum_nil (m : ℕ) : boundedTailSum m [] = 1 := by
  rw [boundedTailSum_def]
  dsimp only [List.length_nil]
  rw [← (boundedTailNilEquiv m).symm.tsum_eq, tsum_fintype]
  simp

private def boundedTailOneEquiv (T : List ℕ) :
    {u : Fin T.length → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ 1)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 1, antitone_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  left_inv u := by
    rcases u with ⟨f, hf⟩
    dsimp only
    exact Subtype.ext (funext fun a ↦ (Nat.le_antisymm (hf.2.2 a) (hf.2.1 a)).symm)
  right_inv _ := rfl

/-- At $m = 1$, $G(1, T) = 1$ for every finite tail $T$. -/
@[simp, grind =]
theorem boundedTailSum_one (T : List ℕ) : boundedTailSum 1 T = 1 := by
  rw [boundedTailSum_def, ← (boundedTailOneEquiv T).symm.tsum_eq, tsum_fintype]
  simp [boundedTailOneEquiv]

private def piecewiseIdx (P T : List ℕ) (m : ℕ) (p : Fin P.length → ℕ)
    (u : Fin T.length → ℕ) (k : ℕ) : ℕ :=
  if h1 : k < P.length then p ⟨k, h1⟩ - 1
  else if k = P.length then m
  else if h3 : k - (P.length + 1) < T.length then u ⟨k - (P.length + 1), h3⟩ - 1
  else 0

private lemma piecewiseIdx_lt {P T : List ℕ} {m : ℕ} {p : Fin P.length → ℕ}
    {u : Fin T.length → ℕ} {k : ℕ} (hk : k < P.length) :
    piecewiseIdx P T m p u k = p ⟨k, hk⟩ - 1 := by
  simp [piecewiseIdx, hk]

private lemma piecewiseIdx_eq {P T : List ℕ} {m : ℕ} {p : Fin P.length → ℕ}
    {u : Fin T.length → ℕ} :
    piecewiseIdx P T m p u P.length = m := by
  simp [piecewiseIdx]

private lemma piecewiseIdx_gt {P T : List ℕ} {m : ℕ} {p : Fin P.length → ℕ}
    {u : Fin T.length → ℕ} (b : Fin T.length) :
    piecewiseIdx P T m p u (P.length + 1 + b.val) = u b - 1 := by
  have h1 : ¬ (P.length + 1 + b.val < P.length) := by omega
  have h2 : P.length + 1 + b.val ≠ P.length := by omega
  have h3 : P.length + 1 + b.val - (P.length + 1) < T.length := by
    rw [Nat.add_sub_cancel_left]
    exact b.isLt
  rw [piecewiseIdx, dite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
  have hb : (⟨P.length + 1 + b.val - (P.length + 1), h3⟩ : Fin T.length) = b :=
    Fin.ext (Nat.add_sub_cancel_left (P.length + 1) b.val)
  rw [hb]

private lemma antitone_piecewiseIdx {P T : List ℕ} {m : ℕ}
    {p : Fin P.length → ℕ} (hp : Antitone p) (hpm : ∀ a, max 1 (m + 1) ≤ p a)
    {u : Fin T.length → ℕ} (hu : Antitone u) (hum : ∀ b, u b ≤ m + 1) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ < P.length + 1 + T.length →
      piecewiseIdx P T m p u k₂ ≤ piecewiseIdx P T m p u k₁ := by
  intro k₁ k₂ hle hlt₂
  by_cases h1a : k₁ < P.length
  · rw [piecewiseIdx_lt h1a]
    by_cases h1b : k₂ < P.length
    · rw [piecewiseIdx_lt h1b]
      exact Nat.sub_le_sub_right (hp (Fin.mk_le_mk.mpr hle)) 1
    · have hm1 : m + 1 ≤ p ⟨k₁, h1a⟩ := le_trans (le_max_right 1 (m + 1)) (hpm ⟨k₁, h1a⟩)
      by_cases h2b : k₂ = P.length
      · rw [h2b, piecewiseIdx_eq]
        omega
      · have hk₂_lt : k₂ - (P.length + 1) < T.length := by omega
        let b : Fin T.length := ⟨k₂ - (P.length + 1), hk₂_lt⟩
        have hb : k₂ = P.length + 1 + b.val :=
          (Nat.add_sub_cancel' (by omega : P.length + 1 ≤ k₂)).symm
        rw [hb, piecewiseIdx_gt b]
        have hu1 := hum b
        omega
  · by_cases h2a : k₁ = P.length
    · rw [h2a, piecewiseIdx_eq]
      by_cases h2b : k₂ = P.length
      · rw [h2b, piecewiseIdx_eq]
      · have hk₂_lt : k₂ - (P.length + 1) < T.length := by omega
        let b : Fin T.length := ⟨k₂ - (P.length + 1), hk₂_lt⟩
        have hb : k₂ = P.length + 1 + b.val :=
          (Nat.add_sub_cancel' (by omega : P.length + 1 ≤ k₂)).symm
        rw [hb, piecewiseIdx_gt b]
        have hu1 := hum b
        omega
    · have hk₁_lt : k₁ - (P.length + 1) < T.length := by omega
      have hk₂_lt : k₂ - (P.length + 1) < T.length := by omega
      let b₁ : Fin T.length := ⟨k₁ - (P.length + 1), hk₁_lt⟩
      let b₂ : Fin T.length := ⟨k₂ - (P.length + 1), hk₂_lt⟩
      have hb₁ : k₁ = P.length + 1 + b₁.val :=
        (Nat.add_sub_cancel' (by omega : P.length + 1 ≤ k₁)).symm
      have hb₂ : k₂ = P.length + 1 + b₂.val :=
        (Nat.add_sub_cancel' (by omega : P.length + 1 ≤ k₂)).symm
      have hleb : b₁ ≤ b₂ := Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hle (P.length + 1))
      rw [hb₁, hb₂, piecewiseIdx_gt b₁, piecewiseIdx_gt b₂]
      exact Nat.sub_le_sub_right (hu hleb) 1

private lemma sigma_mid_ext {P T : List ℕ}
    {m₁ m₂ : ℕ}
    {pu₁ : {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m₁ + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m₁ + 1)}}
    {pu₂ : {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m₂ + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m₂ + 1)}}
    (hm : m₁ = m₂) (hp : ∀ a, pu₁.1.1 a = pu₂.1.1 a) (hu : ∀ b, pu₁.2.1 b = pu₂.2.1 b) :
    (⟨m₁, pu₁⟩ : Σ m : ℕ,
      {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)}) =
      ⟨m₂, pu₂⟩ := by
  subst hm
  congr 1
  exact Prod.ext (Subtype.ext (funext hp)) (Subtype.ext (funext hu))

private def prefixMidTailEquiv (P : List ℕ) (i : ℕ) (T : List ℕ) :
    {n : Fin (P ++ [i] ++ T).length → ℕ // Antitone n} ≃
      Σ m : ℕ,
        {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
        {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)} where
  toFun n :=
    ⟨n.1 ⟨P.length, by simp⟩,
      ⟨fun a ↦ n.1 ⟨a.val, by simp; omega⟩ + 1,
        fun _ _ hab ↦ Nat.add_le_add_right (n.2 hab) 1,
        fun a ↦ by
          rw [max_eq_right (by omega)]
          exact Nat.add_le_add_right (n.2 (Fin.mk_le_mk.mpr a.isLt.le)) 1⟩,
      ⟨fun b ↦ n.1 ⟨P.length + 1 + b.val, by simp; omega⟩ + 1,
        fun _ _ hab ↦ Nat.add_le_add_right (n.2 (Fin.mk_le_mk.mpr (by omega))) 1,
        fun _ ↦ Nat.le_add_left 1 _,
        fun b ↦ Nat.add_le_add_right (n.2 (Fin.mk_le_mk.mpr (by omega))) 1⟩⟩
  invFun := fun ⟨m, p, u⟩ ↦
    ⟨fun idx ↦ piecewiseIdx P T m p.1 u.1 idx.val,
      fun idx₁ idx₂ hidx ↦ by
        have hlt₂ := idx₂.isLt
        simp only [List.length_append, List.length_singleton] at hlt₂
        exact antitone_piecewiseIdx p.2.1 p.2.2 u.2.1 u.2.2.2 hidx hlt₂⟩
  left_inv n := Subtype.ext (funext fun idx ↦ by
    dsimp only
    by_cases h1 : idx.val < P.length
    · rw [piecewiseIdx_lt h1]
      exact Nat.add_sub_cancel _ 1
    · by_cases h2 : idx.val = P.length
      · rw [h2, piecewiseIdx_eq]
        exact congr_arg n.1 (Fin.ext h2.symm)
      · have hlt := idx.isLt
        simp only [List.length_append, List.length_singleton] at hlt
        let b : Fin T.length := ⟨idx.val - (P.length + 1), by omega⟩
        have hb : idx.val = P.length + 1 + b.val := by simp [b]; omega
        rw [hb, piecewiseIdx_gt b]
        have hfin : (⟨P.length + 1 + b.val, by simp; omega⟩ : Fin (P ++ [i] ++ T).length) = idx :=
          Fin.ext hb.symm
        rw [hfin, Nat.add_sub_cancel])
  right_inv := fun ⟨m, p, u⟩ ↦ by
    have hm : piecewiseIdx P T m p.1 u.1 P.length = m := piecewiseIdx_eq
    refine sigma_mid_ext hm (fun a ↦ ?_) (fun b ↦ ?_)
    · dsimp only
      rw [piecewiseIdx_lt a.isLt]
      exact Nat.sub_add_cancel (le_trans (le_max_left 1 _) (p.2.2 a))
    · dsimp only
      rw [piecewiseIdx_gt b]
      exact Nat.sub_add_cancel (u.2.2.1 b)

private lemma boundedTailSum_finite_type (m : ℕ) (T : List ℕ) :
    Finite {u : Fin T.length → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} := by
  let ι : {u : Fin T.length → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} →
      (Fin T.length → Fin (m + 1)) :=
    fun u a ↦ ⟨u.1 a, Nat.lt_succ_of_le (u.2.2.2 a)⟩
  have hι : Function.Injective ι := fun u₁ u₂ h ↦ Subtype.ext (funext fun a ↦
    Fin.mk.inj (congr_fun h a))
  exact Finite.of_injective ι hι

private lemma summable_prod_of_finite_right {α β : Type*} [Finite β]
    {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    Summable (fun z : α × β ↦ f z.1 * g z.2) := by
  let e : (Σ _ : β, α) ≃ α × β :=
    { toFun := fun ⟨y, x⟩ ↦ (x, y)
      invFun := fun ⟨x, y⟩ ↦ ⟨y, x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.summable_iff]
  exact (summable_sigma_of_nonneg (fun ⟨y, x⟩ ↦ mul_nonneg (hf0 x) (hg0 y))).mpr
    ⟨fun y ↦ hf.mul_right (g y), Summable.of_finite⟩

/-- Prefix--pivot--tail series decomposition for finite multiple zeta-star values:
$\zeta^\star(P, i, T) = \sum_{m=1}^\infty \Lambda_P(m) m^{-i} G(m, T)$. -/
theorem multipleZetaStar_append_singleton_append (P : List ℕ) (i : ℕ) (T : List ℕ)
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) :
    multipleZetaStar (P ++ [i] ++ T) =
      ∑' m : ℕ, prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) * boundedTailSum (m + 1) T := by
  rw [multipleZetaStar_def]
  let g : (Σ m : ℕ,
      {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)}) → ℝ :=
    fun ⟨m, p, u⟩ ↦
      (∏ a : Fin P.length, 1 / ((p.1 a : ℝ) ^ P[a])) * (1 / ((m + 1 : ℝ) ^ i)) *
        (∏ b : Fin T.length, 1 / ((u.1 b : ℝ) ^ T[b]))
  have hg_eq : ∀ z, (∏ idx : Fin (P ++ [i] ++ T).length,
      1 / ((((prefixMidTailEquiv P i T).symm z).1 idx + 1 : ℝ) ^
        (P ++ [i] ++ T)[idx])) = g z := by
    rintro ⟨m, p, u⟩
    have hlen : (P ++ [i] ++ T).length = (P.length + 1) + T.length := by
      simp only [List.length_append, List.length_singleton]
    let e : Fin ((P.length + 1) + T.length) ≃ Fin (P ++ [i] ++ T).length := finCongr hlen.symm
    have hprod := Fintype.prod_equiv e
      (fun idx : Fin ((P.length + 1) + T.length) ↦
        1 / ((piecewiseIdx P T m p.1 u.1 (e idx).val + 1 : ℝ) ^
          (P ++ [i] ++ T)[e idx]))
      (fun idx : Fin (P ++ [i] ++ T).length ↦
        1 / ((((prefixMidTailEquiv P i T).symm ⟨m, p, u⟩).1 idx + 1 : ℝ) ^
          (P ++ [i] ++ T)[idx]))
      (fun _ ↦ rfl)
    rw [← hprod, Fin.prod_univ_add, Fin.prod_univ_castSucc]
    dsimp only [g]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun a _ ↦ ?_
        have hval : (e (Fin.castAdd T.length a.castSucc)).val = a.val := by simp [e]
        have hget : (P ++ [i] ++ T)[e (Fin.castAdd T.length a.castSucc)] = P[a] := by
          rw [Fin.getElem_fin,
            List.getElem_append_left (by simp [e]),
            List.getElem_append_left (by simp [e])]
          congr 1
        rw [hget, hval, piecewiseIdx_lt a.isLt]
        have hp1 : 1 ≤ p.1 a := le_trans (le_max_left 1 _) (p.2.2 a)
        have hcast : ((p.1 a - 1 : ℕ) : ℝ) + 1 = (p.1 a : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hp1
        rw [hcast]
      · have hval : (e (Fin.castAdd T.length (Fin.last P.length))).val = P.length := by simp [e]
        have hget : (P ++ [i] ++ T)[e (Fin.castAdd T.length (Fin.last P.length))] = i := by
          rw [Fin.getElem_fin, List.getElem_append_left (by simp [e])]
          have hge : P.length ≤ (e (Fin.castAdd T.length (Fin.last P.length))).val := by simp [e]
          rw [List.getElem_append_right hge]
          simp [hval]
        rw [hget, hval, piecewiseIdx_eq]
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hval : (e (Fin.natAdd (P.length + 1) b)).val = P.length + 1 + b.val := by simp [e]
      have hget : (P ++ [i] ++ T)[e (Fin.natAdd (P.length + 1) b)] = T[b] := by
        rw [Fin.getElem_fin]
        have hge : (P ++ [i]).length ≤ (e (Fin.natAdd (P.length + 1) b)).val := by simp [e]
        rw [List.getElem_append_right hge]
        congr 1
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hget, hval, piecewiseIdx_gt b]
      have hu1 : 1 ≤ u.1 b := u.2.2.1 b
      have hcast : ((u.1 b - 1 : ℕ) : ℝ) + 1 = (u.1 b : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hu1
      rw [hcast]
  have htsum_eq1 : (∑' n : {n : Fin (P ++ [i] ++ T).length → ℕ // Antitone n},
      ∏ idx : Fin (P ++ [i] ++ T).length,
        1 / ((n.1 idx + 1 : ℝ) ^ (P ++ [i] ++ T)[idx])) = ∑' z, g z := by
    rw [← (prefixMidTailEquiv P i T).symm.tsum_eq]
    exact tsum_congr fun z ↦ hg_eq z
  rw [htsum_eq1]
  have hfib : ∀ m : ℕ, Summable (fun z :
      {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)} ↦
      g ⟨m, z⟩) := by
    intro m
    have hp := summable_prefixTailSum hP1 hP0 (m + 1)
    have := boundedTailSum_finite_type (m + 1) T
    have hpu := summable_prod_of_finite_right
      (g := fun u : {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)} ↦
        ∏ b : Fin T.length, 1 / ((u.1 b : ℝ) ^ T[b])) hp
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
    refine (hpu.mul_right (1 / ((m + 1 : ℝ) ^ i))).congr fun ⟨p, u⟩ ↦ ?_
    dsimp [g]
    ring
  have htsum_eq : (∑' z, g z) = ∑' m : ℕ, ∑' pu, g ⟨m, pu⟩ := by
    by_cases hsum : Summable g
    · exact hsum.tsum_sigma' hfib
    · have hnot : ¬ Summable (fun m ↦ ∑' pu, g ⟨m, pu⟩) := fun h₂ ↦
        hsum ((summable_sigma_of_nonneg (fun z ↦ by
          dsimp [g]
          have hm0 : (0 : ℝ) ≤ (z.fst : ℝ) + 1 := (Nat.cast_add_one_pos z.fst).le
          exact mul_nonneg (mul_nonneg
            (Finset.prod_nonneg fun _ _ ↦ one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
            (one_div_nonneg.mpr (pow_nonneg hm0 _)))
            (Finset.prod_nonneg fun _ _ ↦
              one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))).mpr
          ⟨hfib, h₂⟩)
      rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnot]
  rw [htsum_eq]
  refine tsum_congr fun m ↦ ?_
  have := boundedTailSum_finite_type (m + 1) T
  have hp := summable_prefixTailSum hP1 hP0 (m + 1)
  have hu : Summable (fun u :
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)} ↦
      ∏ b : Fin T.length, 1 / ((u.1 b : ℝ) ^ T[b])) := Summable.of_finite
  have hpu := summable_prod_of_finite_right
    (g := fun u : {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)} ↦
      ∏ b : Fin T.length, 1 / ((u.1 b : ℝ) ^ T[b])) hp
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  have hsplit : (∑' pu :
      {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
      {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)},
      g ⟨m, pu⟩) =
      (∑' pu :
        {p : Fin P.length → ℕ // Antitone p ∧ ∀ a, max 1 (m + 1) ≤ p a} ×
        {u : Fin T.length → ℕ // Antitone u ∧ (∀ b, 1 ≤ u b) ∧ (∀ b, u b ≤ m + 1)},
        (∏ a : Fin P.length, 1 / ((pu.1.1 a : ℝ) ^ P[a])) *
          (∏ b : Fin T.length, 1 / ((pu.2.1 b : ℝ) ^ T[b]))) *
        (1 / ((m + 1 : ℝ) ^ i)) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun ⟨p, u⟩ ↦ ?_
    dsimp [g]
    ring
  rw [hsplit, ← hp.tsum_mul_tsum hu hpu, prefixTailSum_def, boundedTailSum_def, div_eq_mul_one_div]
  ring

end FiniteComparisonAndTail

/-! ### Bounded Tail Sum Recurrence and Convergence to $F_m(s)$ -/

section TailSumConvergence

private lemma downward_closed_fin_iff_lt_card {ℓ : ℕ} (S : Finset (Fin ℓ))
    (hdown : ∀ {a b : Fin ℓ}, a ≤ b → b ∈ S → a ∈ S) (b : Fin ℓ) :
    b ∈ S ↔ b.val < S.card := by
  constructor
  · intro hb
    have hsub : Finset.Iic b ⊆ S := fun a ha ↦ hdown (Finset.mem_Iic.mp ha) hb
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hb
    have hsub : S ⊆ Finset.Iio b := fun a ha ↦ by
      rw [Finset.mem_Iio]
      by_contra! hba
      exact hb (hdown hba ha)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

private lemma boundedTailSum_replicate_eq (m ℓ s : ℕ) :
    boundedTailSum m (List.replicate ℓ s) =
      ∑' u : {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)},
        ∏ a : Fin ℓ, 1 / ((u.1 a : ℝ) ^ s) := by
  rw [boundedTailSum_def]
  let e : {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} ≃
      {u : Fin (List.replicate ℓ s).length → ℕ //
        Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} :=
    { toFun := fun u ↦ ⟨fun a ↦ u.1 (Fin.cast List.length_replicate a),
        fun _ _ h ↦ u.2.1 h, fun _ ↦ u.2.2.1 _, fun _ ↦ u.2.2.2 _⟩
      invFun := fun u ↦ ⟨fun a ↦ u.1 (Fin.cast List.length_replicate.symm a),
        fun _ _ h ↦ u.2.1 h, fun _ ↦ u.2.2.1 _, fun _ ↦ u.2.2.2 _⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  refine (Fintype.prod_equiv (finCongr List.length_replicate).symm _ _ fun a ↦ ?_).symm
  dsimp only [e]
  rw [Fin.getElem_fin, List.getElem_replicate]
  rfl

private lemma finite_antitone_fin_range (m ℓ : ℕ) :
    Finite {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} := by
  let ι : {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} →
      (Fin ℓ → Fin (m + 1)) :=
    fun u a ↦ ⟨u.1 a, Nat.lt_succ_of_le (u.2.2.2 a)⟩
  exact Finite.of_injective ι fun u₁ u₂ h ↦ Subtype.ext (funext fun a ↦
    Fin.mk.inj (congr_fun h a))

private lemma sigma_antitone_ext {k ℓ : ℕ}
    {t₁ t₂ : Fin (ℓ + 1)}
    {v₁ : {v : Fin (ℓ - t₁.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)}}
    {v₂ : {v : Fin (ℓ - t₂.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)}}
    (ht : t₁ = t₂)
    (hv : ∀ (c₁ : Fin (ℓ - t₁.val)) (c₂ : Fin (ℓ - t₂.val)), c₁.val = c₂.val → v₁.1 c₁ = v₂.1 c₂) :
    (⟨t₁, v₁⟩ : Σ t : Fin (ℓ + 1),
      {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)}) =
      ⟨t₂, v₂⟩ := by
  subst ht
  congr 1
  exact Subtype.ext (funext fun c ↦ hv c c rfl)

private def boundedTailSuccEquiv (k ℓ : ℕ) :
    {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ k + 1)} ≃
    Σ t : Fin (ℓ + 1),
      {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)} where
  toFun u :=
    let S : Finset (Fin ℓ) := Finset.univ.filter (fun a ↦ u.1 a = k + 1)
    have hS_down : ∀ {a b}, a ≤ b → b ∈ S → a ∈ S := fun {a b} hab hb ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have h1 := u.2.1 hab
      have h2 := u.2.2.2 a
      omega
    have hcard_le : S.card ≤ ℓ := by
      have hle := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hle
      exact hle
    have hcard : S.card < ℓ + 1 := Nat.lt_succ_of_le hcard_le
    ⟨⟨S.card, hcard⟩,
      ⟨fun c ↦ u.1 ⟨S.card + c.val, by
          have hc := c.isLt
          change c.val < ℓ - S.card at hc
          omega⟩,
        fun _ _ hc ↦ u.2.1 (Fin.mk_le_mk.mpr (by omega)),
        fun _ ↦ u.2.2.1 _,
        fun c ↦ by
          have hc := c.isLt
          change c.val < ℓ - S.card at hc
          let idx : Fin ℓ := ⟨S.card + c.val, by omega⟩
          have hnot : idx ∉ S := by
            rw [downward_closed_fin_iff_lt_card S hS_down idx]
            change ¬ (S.card + c.val < S.card)
            omega
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hle : u.1 idx ≤ k + 1 := u.2.2.2 idx
          change u.1 idx ≤ k
          omega⟩⟩
  invFun := fun ⟨t, v⟩ ↦
    ⟨fun a ↦ if h : a.val < t.val then k + 1 else v.1 ⟨a.val - t.val, by have ha := a.isLt; omega⟩,
      fun a b hab ↦ by
        have hle : a.val ≤ b.val := hab
        have ha' := a.isLt
        have hb' := b.isLt
        dsimp only
        by_cases ha : a.val < t.val <;> by_cases hb : b.val < t.val <;>
          simp only [ha, hb, ↓reduceDIte]
        · exact le_rfl
        · exact le_trans (v.2.2.2 _) (Nat.le_succ k)
        · omega
        · exact v.2.1 (Fin.mk_le_mk.mpr (by omega)),
      fun a ↦ by
        dsimp only
        split_ifs with ha
        · omega
        · exact v.2.2.1 _,
      fun a ↦ by
        dsimp only
        split_ifs with ha
        · exact le_rfl
        · exact le_trans (v.2.2.2 _) (Nat.le_succ k)⟩
  left_inv u := Subtype.ext (funext fun a ↦ by
    let S : Finset (Fin ℓ) := Finset.univ.filter (fun x ↦ u.1 x = k + 1)
    have hS_down : ∀ {x y}, x ≤ y → y ∈ S → x ∈ S := fun {x y} hxy hy ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have h1 := u.2.1 hxy
      have h2 := u.2.2.2 x
      omega
    dsimp only
    split_ifs with ha
    · have haS : a ∈ S := (downward_closed_fin_iff_lt_card S hS_down a).mpr ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
      exact haS.symm
    · have ha' : a.val < ℓ := a.isLt
      have hge : S.card ≤ a.val := by
        change ¬ (a.val < S.card) at ha
        exact Nat.not_lt.mp ha
      have hsub : S.card + (a.val - S.card) = a.val := Nat.add_sub_cancel' hge
      have hfin : (⟨S.card + (a.val - S.card), hsub.symm ▸ ha'⟩ : Fin ℓ) = a :=
        Fin.ext hsub
      rw [hfin])
  right_inv := fun ⟨t, v⟩ ↦ by
    let S : Finset (Fin ℓ) := Finset.univ.filter (fun a : Fin ℓ ↦
      (if h : a.val < t.val then k + 1
        else v.1 ⟨a.val - t.val, by have ha := a.isLt; omega⟩) = k + 1)
    have hS_eq : S = Finset.univ.filter (fun a : Fin ℓ ↦ a.val < t.val) := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with ha
      · simp [ha]
      · have hv := v.2.2.2 ⟨a.val - t.val, by have ha' := a.isLt; omega⟩
        omega
    have hcard_eq : S.card = t.val := by
      by_cases hlt : t.val < ℓ
      · have hfilt : Finset.univ.filter (fun a : Fin ℓ ↦ a.val < t.val) =
            Finset.Iio ⟨t.val, hlt⟩ := by
          ext a
          simp [Fin.lt_def]
        rw [hS_eq, hfilt, Fin.card_Iio]
      · have hteq : t.val = ℓ := by have := t.isLt; omega
        have hfilt : Finset.univ.filter (fun a : Fin ℓ ↦ a.val < t.val) = Finset.univ := by
          ext a
          simp [hteq]
        rw [hS_eq, hfilt, Finset.card_univ, Fintype.card_fin, hteq]
    have hcard_lt : S.card < ℓ + 1 := by
      have hle := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hle
      omega
    have ht_eq : (⟨S.card, hcard_lt⟩ : Fin (ℓ + 1)) = t := Fin.ext hcard_eq
    refine sigma_antitone_ext ht_eq fun c₁ c₂ hc ↦ ?_
    dsimp only
    have hnot : ¬ (S.card + c₁.val < t.val) := by
      change S.card + c₁.val < t.val → False
      omega
    rw [dite_eq_right hnot]
    exact congr_arg v.1 (Fin.ext (by
      change S.card + c₁.val - t.val = c₂.val
      omega))

private lemma boundedTailSum_replicate_succ (k ℓ s : ℕ) :
    boundedTailSum (k + 1) (List.replicate ℓ s) =
      ∑ t : Fin (ℓ + 1),
        (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ ^ t.val *
          boundedTailSum k (List.replicate (ℓ - t.val) s) := by
  simp_rw [boundedTailSum_replicate_eq]
  have := finite_antitone_fin_range (k + 1) ℓ
  rw [← (boundedTailSuccEquiv k ℓ).symm.tsum_eq]
  have : ∀ t : Fin (ℓ + 1),
      Finite {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)} :=
    fun t ↦ finite_antitone_fin_range k (ℓ - t.val)
  let f : (t : Fin (ℓ + 1)) →
      {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)} → ℝ :=
    fun t v ↦ ∏ a : Fin ℓ, 1 / ((((boundedTailSuccEquiv k ℓ).symm ⟨t, v⟩).1 a : ℝ) ^ s)
  have hsig : (∑' c : (t : Fin (ℓ + 1)) ×
      {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)},
      ∏ a : Fin ℓ, 1 / ((((boundedTailSuccEquiv k ℓ).symm c).1 a : ℝ) ^ s)) =
      ∑' c : (t : Fin (ℓ + 1)) ×
      {v : Fin (ℓ - t.val) → ℕ // Antitone v ∧ (∀ c, 1 ≤ v c) ∧ (∀ c, v c ≤ k)},
      f c.1 c.2 := tsum_congr fun ⟨t, v⟩ ↦ rfl
  rw [hsig, Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) Summable.of_finite,
    tsum_fintype]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  dsimp only [f]
  have hlen : ℓ = t.val + (ℓ - t.val) := by have := t.isLt; omega
  let e : Fin (t.val + (ℓ - t.val)) ≃ Fin ℓ := finCongr hlen.symm
  have hprod := Fintype.prod_equiv e
    (fun a : Fin (t.val + (ℓ - t.val)) ↦
      1 / ((((boundedTailSuccEquiv k ℓ).symm ⟨t, v⟩).1 (e a) : ℝ) ^ s))
    (fun a : Fin ℓ ↦ 1 / ((((boundedTailSuccEquiv k ℓ).symm ⟨t, v⟩).1 a : ℝ) ^ s))
    (fun _ ↦ rfl)
  rw [← hprod, Fin.prod_univ_add]
  dsimp only [boundedTailSuccEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · have h1 : (∏ a : Fin t.val, 1 /
        (((if h : (e (Fin.castAdd (ℓ - t.val) a)).val < t.val then k + 1
          else v.1 ⟨(e (Fin.castAdd (ℓ - t.val) a)).val - t.val, by
            have ha := (e (Fin.castAdd (ℓ - t.val) a)).isLt; omega⟩ : ℕ) : ℝ) ^ s)) =
        ∏ _a : Fin t.val, (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have ha : (e (Fin.castAdd (ℓ - t.val) a)).val < t.val := by simp [e]
      rw [dite_eq_left ha]
      simp only [one_div]
    rw [h1, Finset.prod_const, Finset.card_fin]
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hnot : ¬ ((e (Fin.natAdd t.val c)).val < t.val) := by simp [e]
    rw [dite_eq_right hnot]
    have hidx : (⟨(e (Fin.natAdd t.val c)).val - t.val, by
        have ha := (e (Fin.natAdd t.val c)).isLt; omega⟩ : Fin (ℓ - t.val)) = c :=
      Fin.ext (by simp [e])
    rw [hidx]

private lemma boundedTailSum_replicate_mono_len {m : ℕ} (hm : 1 ≤ m) (s : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    boundedTailSum m (List.replicate ℓ₁ s) ≤ boundedTailSum m (List.replicate ℓ₂ s) := by
  suffices hstep : ∀ ℓ, boundedTailSum m (List.replicate ℓ s) ≤
      boundedTailSum m (List.replicate (ℓ + 1) s) by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    clear hℓ
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (hstep (ℓ₁ + d))
  intro ℓ
  rw [boundedTailSum_replicate_eq, boundedTailSum_replicate_eq]
  have := finite_antitone_fin_range m ℓ
  have := finite_antitone_fin_range m (ℓ + 1)
  let ι : {u : Fin ℓ → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} →
      {u : Fin (ℓ + 1) → ℕ // Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} :=
    fun u ↦ ⟨fun a ↦ if h : a.val < ℓ then u.1 ⟨a.val, h⟩ else 1,
      fun a b hab ↦ by
        have hle : a.val ≤ b.val := hab
        dsimp only
        by_cases ha : a.val < ℓ <;> by_cases hb : b.val < ℓ <;>
          simp only [ha, hb, ↓reduceDIte]
        · exact u.2.1 hle
        · exact u.2.2.1 _
        · omega
        · exact le_rfl,
      fun a ↦ by
        dsimp only
        split_ifs with ha
        · exact u.2.2.1 _
        · exact le_rfl,
      fun a ↦ by
        dsimp only
        split_ifs with ha
        · exact u.2.2.2 _
        · exact hm⟩
  have hι_inj : Function.Injective ι := fun u₁ u₂ h ↦ Subtype.ext (funext fun a ↦ by
    have heq := congr_fun (congr_arg Subtype.val h) a.castSucc
    dsimp only [ι] at heq
    have ha : a.castSucc.val < ℓ := a.isLt
    rw [dite_eq_left ha, dite_eq_left ha] at heq
    exact heq)
  have hterm : ∀ u, (∏ a : Fin ℓ, 1 / ((u.1 a : ℝ) ^ s)) =
      ∏ a : Fin (ℓ + 1), 1 / (((ι u).1 a : ℝ) ^ s) := by
    intro u
    rw [Fin.prod_univ_castSucc]
    dsimp only [ι]
    have hnot : ¬ (Fin.last ℓ).val < ℓ := by simp
    rw [dite_eq_right hnot]
    simp only [Nat.cast_one, one_pow, div_one, mul_one]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have ha : a.castSucc.val < ℓ := a.isLt
    rw [dite_eq_left ha]
    rfl
  simp_rw [hterm]
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun S ↦ ?_
  have himg := Finset.sum_image (s := S)
    (f := fun y : {u : Fin (ℓ + 1) → ℕ //
      Antitone u ∧ (∀ a, 1 ≤ u a) ∧ (∀ a, u a ≤ m)} ↦
      ∏ a : Fin (ℓ + 1), 1 / ((y.1 a : ℝ) ^ s))
    (fun x _ y _ h ↦ hι_inj h)
  rw [← himg]
  exact Summable.of_finite.sum_le_tsum _ fun _ _ ↦ by positivity

private lemma boundedTailSum_replicate_le_tailProdFactor {m : ℕ} (hm : 1 ≤ m)
    {s : ℕ} (hs : 1 ≤ s) (ℓ : ℕ) :
    boundedTailSum m (List.replicate ℓ s) ≤ tailProdFactor m s := by
  induction m, hm using Nat.le_induction generalizing ℓ with
  | base => simp
  | succ k hk ih =>
    rw [boundedTailSum_replicate_succ, tailProdFactor_succ hk]
    set r : ℝ := (((k + 1 : ℕ) : ℝ) ^ s)⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
    have hsum_r : Summable (fun t : ℕ ↦ r ^ t) := summable_geometric_of_lt_one hr0 hr1
    calc
      ∑ t : Fin (ℓ + 1), r ^ t.val * boundedTailSum k (List.replicate (ℓ - t.val) s)
          ≤ ∑ t : Fin (ℓ + 1), r ^ t.val * tailProdFactor k s :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (ih (ℓ - t.val)) (by positivity)
      _ = (∑ t : Fin (ℓ + 1), r ^ t.val) * tailProdFactor k s := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' t : ℕ, r ^ t) * tailProdFactor k s := by
            refine mul_le_mul_of_nonneg_right ?_ (tailProdFactor_nonneg k s)
            rw [Fin.sum_univ_eq_sum_range]
            exact hsum_r.sum_le_tsum (Finset.range (ℓ + 1)) fun _ _ ↦ by positivity
      _ = tailProdFactor k s * (1 - r)⁻¹ := by
            rw [tsum_geometric_of_lt_one hr0 hr1, mul_comm]

private lemma tendsto_boundedTailSum_replicate {m : ℕ} (hm : 1 ≤ m) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun ℓ : ℕ ↦ boundedTailSum m (List.replicate ℓ s)) atTop (𝓝 (tailProdFactor m s)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [boundedTailSum_one, tailProdFactor_one]
    exact tendsto_const_nhds
  | succ k hk ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    set r : ℝ := (((k + 1 : ℕ) : ℝ) ^ s)⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
    have hhas : HasSum (fun t : ℕ ↦ r ^ t * tailProdFactor k s) (tailProdFactor (k + 1) s) := by
      rw [tailProdFactor_succ hk, mul_comm]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right (tailProdFactor k s)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hhas.tendsto_sum_nat (ε / 2) (by linarith)
    have hM' : tailProdFactor (k + 1) s - ε / 2 <
        (∑ t ∈ Finset.range (M + 1), r ^ t) * tailProdFactor k s := by
      have hdist := hM (M + 1) (Nat.le_succ M)
      rw [Real.dist_eq, abs_lt] at hdist
      have hsum_eq : (∑ t ∈ Finset.range (M + 1), r ^ t * tailProdFactor k s) =
          (∑ t ∈ Finset.range (M + 1), r ^ t) * tailProdFactor k s :=
        (Finset.sum_mul _ _ _).symm
      linarith
    set S_M : ℝ := ∑ t ∈ Finset.range (M + 1), r ^ t
    have hS_pos : 0 < S_M := by
      have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
      have hle : r ^ 0 ≤ S_M := Finset.single_le_sum (fun _ _ ↦ by positivity) h0
      have h1 : (1 : ℝ) ≤ S_M := by simpa using hle
      linarith
    have ih_shift : Tendsto (fun ℓ : ℕ ↦ boundedTailSum k (List.replicate (ℓ - M) s))
        atTop (𝓝 (tailProdFactor k s)) :=
      ih.comp (tendsto_sub_atTop_nat M)
    obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp ih_shift (ε / (2 * S_M)) (by positivity)
    refine ⟨max M L₀, fun ℓ hℓ ↦ ?_⟩
    have hMℓ : M ≤ ℓ := le_trans (le_max_left M L₀) hℓ
    have hLℓ : L₀ ≤ ℓ := le_trans (le_max_right M L₀) hℓ
    have hdist_k := hL₀ ℓ hLℓ
    rw [Real.dist_eq, abs_lt] at hdist_k
    have hlow_k : tailProdFactor k s - ε / (2 * S_M) <
        boundedTailSum k (List.replicate (ℓ - M) s) := by linarith
    have hmul_low : S_M * tailProdFactor k s - ε / 2 <
        S_M * boundedTailSum k (List.replicate (ℓ - M) s) := by
      have h1 := mul_lt_mul_of_pos_left hlow_k hS_pos
      have hcancel : S_M * (ε / (2 * S_M)) = ε / 2 := by
        field_simp [hS_pos.ne']
      linarith
    have hlower : S_M * boundedTailSum k (List.replicate (ℓ - M) s) ≤
        boundedTailSum (k + 1) (List.replicate ℓ s) := by
      rw [boundedTailSum_replicate_succ, Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ r ^ t * boundedTailSum k (List.replicate (ℓ - t) s))
          (ℓ + 1)]
      have hsub : Finset.range (M + 1) ⊆ Finset.range (ℓ + 1) :=
        Finset.range_mono (by omega)
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by
        rw [boundedTailSum_def]
        exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      exact mul_le_mul_of_nonneg_left
        (boundedTailSum_replicate_mono_len hk s (by omega)) (by positivity)
    have hupper : boundedTailSum (k + 1) (List.replicate ℓ s) ≤ tailProdFactor (k + 1) s :=
      boundedTailSum_replicate_le_tailProdFactor (by omega) hs ℓ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end TailSumConvergence

/-! ### Tail Series Formula, Finite-Endpoint Identity, and Convergence -/

section TailSeriesAndLimits

private lemma tailProdFactor_le_two {m : ℕ} (hm : 1 ≤ m) {s : ℕ} (hs : 2 ≤ s) :
    tailProdFactor m s ≤ 2 := by
  have h1 := tailProdFactor_le hm hs
  set c : ℕ := 2 ^ (s - 1) - 1
  have hc1 : 1 ≤ c := by
    dsimp [c]
    have : 2 ≤ 2 ^ (s - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc_real : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (c : ℝ) * m + 1 := by positivity
  refine h1.trans ((div_le_iff₀ hden).mpr ?_)
  push_cast
  nlinarith

/-- Summability of the tail series $\sum_{m=1}^\infty \Lambda_P(m) m^{-i} F_m(s)$ for every
admissible infinite index sequence $(P, i, \{s\}^\infty)$. -/
theorem summable_prefixTailSum_div_pow_mul_tailProdFactor {P : List ℕ} {i s : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hPi : P = [] → 2 ≤ i)
    (hnot : s = 1 → (P = [] → 3 ≤ i) ∧ (∀ r, P = spinePrefix r → 2 ≤ i)) :
    Summable (fun m : ℕ ↦
      prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) * tailProdFactor (m + 1) s) := by
  by_cases hs2 : 2 ≤ s
  · have hbase : Summable (fun m : ℕ ↦ prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i)) := by
      have hs' := summable_prefixTailSum_append_of_pos hP1 hP0 hi hPi (m := 1) le_rfl
      refine hs'.congr fun m ↦ ?_
      rw [Nat.add_comm 1 m]
      push_cast
      rfl
    refine (hbase.mul_right 2).of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    · exact mul_nonneg (div_nonneg (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity))
        (tailProdFactor_nonneg (m + 1) s)
    · exact mul_le_mul_of_nonneg_left (tailProdFactor_le_two (Nat.succ_pos m) hs2)
        (div_nonneg (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity))
  · have hs1 : s = 1 := by omega
    subst hs1
    rcases hnot rfl with ⟨hnil, hsp⟩
    by_cases hi2 : 2 ≤ i
    · have hPi' : P = [] → 2 ≤ i - 1 := fun h ↦ by have := hnil h; omega
      have hbase := summable_prefixTailSum_append_of_pos hP1 hP0 (by omega : 1 ≤ i - 1)
        hPi' (m := 1) le_rfl
      refine hbase.congr fun m ↦ ?_
      rw [tailProdFactor_eq_self_of_one (Nat.succ_pos m), Nat.add_comm 1 m]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpow : ((m + 1 : ℝ) ^ i) = ((m + 1 : ℝ) ^ (i - 1)) * (m + 1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hi]
      push_cast
      rw [hpow]
      field_simp [hm_pos.ne']
    · have hi1 : i = 1 := by omega
      subst hi1
      have hPne : P ≠ [] := fun h ↦ by have := hnil h; omega
      have hP0' : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne) := hP0 hPne
      have hsum2 := (hasSum_one_div_sub_mul 2 le_rfl).summable
      have hshift : Summable (fun m : ℕ ↦
          prefixTailSum P (m + 2) / ((m + 2 : ℝ) ^ 1) * tailProdFactor (m + 2) 1) := by
        refine hsum2.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
        · exact mul_nonneg (div_nonneg (prefixTailSum_pos hP1 hP0 _).le (by positivity))
            (tailProdFactor_nonneg _ 1)
        · rw [tailProdFactor_eq_self_of_one (by omega), pow_one]
          have hm_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
          push_cast
          rw [div_mul_cancel₀ _ hm_pos.ne']
          have hsp' : ∀ r, P ≠ spinePrefix r := fun r h ↦ by have := hsp r h; omega
          have hle := prefixTailSum_le_one_div_mul_sub hPne hP0' hP1 hsp' (m := m + 2) (by omega)
          have hden : (((2 + m - 1 : ℕ) : ℝ) * (2 + (m : ℝ))) =
              ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            push_cast
            ring
          rw [hden]
          exact hle
      exact (summable_nat_add_iff 1).mp (hshift.congr fun m ↦ by push_cast; ring)

/-- Tail series representation for eventually constant infinite multiple zeta-star values:
$\eta(P, i, \{s\}^\infty) = \sum_{m=1}^\infty \Lambda_P(m) m^{-i} F_m(s)$. -/
theorem hasSum_infMultipleZetaStar_tail {P : List ℕ} {i s : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hPi : P = [] → 2 ≤ i)
    (hnot : s = 1 → (P = [] → 3 ≤ i) ∧ (∀ r, P = spinePrefix r → 2 ≤ i)) :
    HasSum (fun m : ℕ ↦
        prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) * tailProdFactor (m + 1) s)
      (infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq s))) := by
  have hsum := summable_prefixTailSum_div_pow_mul_tailProdFactor hP1 hP0 hi hs hPi hnot
  set L : ℝ := ∑' m : ℕ, prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) * tailProdFactor (m + 1) s
  let k := prependSeq (P ++ [i]) (constSeq s)
  have hk_adm := isAdmissibleInfIndex_prependSeq_snoc_constSeq P i s hP1 hP0 hi hs hPi hnot
  have hsubseq : Tendsto (fun ℓ : ℕ ↦
      multipleZetaStar (List.ofFn fun idx : Fin (P.length + 1 + ℓ) ↦ k idx))
      atTop (𝓝 L) := by
    have hlist : ∀ ℓ : ℕ,
        (List.ofFn fun idx : Fin (P.length + 1 + ℓ) ↦ k idx) =
          P ++ [i] ++ List.replicate ℓ s := by
      intro ℓ
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
      rw [List.getElem_ofFn]
      by_cases hlt : idx < (P ++ [i]).length
      · dsimp only [k]
        rw [prependSeq_of_lt _ hlt]
        exact (List.getElem_append_left hlt).symm
      · have hge : (P ++ [i]).length ≤ idx := not_lt.mp hlt
        have h2' := h2
        simp only [List.length_append, List.length_singleton, List.length_replicate] at h2'
        dsimp only [k]
        rw [prependSeq_of_le _ hge, constSeq_apply, List.getElem_append_right hge]
        simp only [List.length_append, List.length_singleton, List.getElem_replicate]
    simp_rw [hlist, multipleZetaStar_append_singleton_append P i _ hP1 hP0]
    refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_)
      (Eventually.of_forall fun ℓ m ↦ ?_)
    · exact (tendsto_boundedTailSum_replicate (Nat.succ_pos m) hs).const_mul _
    · have hnonneg : 0 ≤ prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) *
          boundedTailSum (m + 1) (List.replicate ℓ s) := by
        refine mul_nonneg (div_nonneg (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity)) ?_
        rw [boundedTailSum_def]
        exact tsum_nonneg fun _ ↦ by positivity
      rw [Real.norm_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left
        (boundedTailSum_replicate_le_tailProdFactor (Nat.succ_pos m) hs ℓ)
        (div_nonneg (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity))
  have hmono := monotone_multipleZetaStar_trunc hk_adm.1 hk_adm.2.1
  have htend : Tendsto (fun r : ℕ ↦ multipleZetaStar (List.ofFn fun idx : Fin r ↦ k idx))
      atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsubseq ε hε
    refine ⟨P.length + 1 + N, fun r hr ↦ ?_⟩
    have hlow : L - ε < multipleZetaStar
        (List.ofFn fun idx : Fin (P.length + 1 + N) ↦ k idx) := by
      have := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hle1 : multipleZetaStar (List.ofFn fun idx : Fin (P.length + 1 + N) ↦ k idx) ≤
        multipleZetaStar (List.ofFn fun idx : Fin r ↦ k idx) := hmono hr
    have hle2 : multipleZetaStar (List.ofFn fun idx : Fin r ↦ k idx) ≤ L := by
      refine ge_of_tendsto hsubseq (eventually_atTop.mpr ⟨r, fun ℓ hℓ ↦ ?_⟩)
      exact hmono (by omega : r ≤ P.length + 1 + ℓ)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [infMultipleZetaStar_def, htend.limUnder_eq]
  exact hsum.hasSum

/-- Series formula for $\eta(P, i, \{s\}^\infty)$. -/
theorem infMultipleZetaStar_prepend_snoc_constSeq {P : List ℕ} {i s : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hPi : P = [] → 2 ≤ i)
    (hnot : s = 1 → (P = [] → 3 ≤ i) ∧ (∀ r, P = spinePrefix r → 2 ≤ i)) :
    infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq s)) =
      ∑' m : ℕ, prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ i) * tailProdFactor (m + 1) s :=
  (hasSum_infMultipleZetaStar_tail hP1 hP0 hi hs hPi hnot).tsum_eq.symm

/-- Finite-endpoint evaluation $\eta(P, i + 1, \{1\}^\infty) = \zeta^\star(P, i)$ for every
admissible finite index $(P, i)$. -/
theorem infMultipleZetaStar_prepend_succ_const_one {P : List ℕ} {i : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hi : 1 ≤ i) (hPi : P = [] → 2 ≤ i) :
    infMultipleZetaStar (prependSeq (P ++ [i + 1]) (constSeq 1)) =
      multipleZetaStar (P ++ [i]) := by
  have h1 := infMultipleZetaStar_prepend_snoc_constSeq (P := P) (i := i + 1) (s := 1)
    hP1 hP0 (by omega) le_rfl (fun h ↦ by have := hPi h; omega)
    (fun _ ↦ ⟨fun h ↦ by have := hPi h; omega, fun _ _ ↦ by omega⟩)
  rw [h1]
  have h2 := multipleZetaStar_append_singleton_append P i [] hP1 hP0
  simp only [List.append_nil, boundedTailSum_nil, mul_one] at h2
  rw [h2]
  refine tsum_congr fun m ↦ ?_
  rw [tailProdFactor_eq_self_of_one (Nat.succ_pos m), Nat.succ_eq_add_one]
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [pow_succ]
  push_cast
  field_simp [hm_pos.ne']

/-- Convergence theorem: for every admissible infinite index sequence $k \in \mathcal{T}$,
the finite multiple zeta-star truncations $\zeta^\star(k_0, \dots, k_{r-1})$ converge to
$\eta(k)$ as $r \to \infty$. -/
theorem tendsto_multipleZetaStar_of_isAdmissibleInfIndex {k : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex k) :
    Tendsto (fun r : ℕ ↦ multipleZetaStar (List.ofFn fun i : Fin r ↦ k i))
      atTop (𝓝 (infMultipleZetaStar k)) := by
  have hmono := monotone_multipleZetaStar_trunc hk.1 hk.2.1
  have hbdd : BddAbove (Set.range fun r : ℕ ↦
      multipleZetaStar (List.ofFn fun i : Fin r ↦ k i)) := by
    by_cases hk0 : 3 ≤ k 0
    · refine ⟨multipleZetaStar [2], ?_⟩
      rintro _ ⟨r, rfl⟩
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [List.ofFn_zero, multipleZetaStar_nil]
        exact one_le_multipleZetaStar (fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega)
          (fun _ ↦ le_rfl)
      · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, r = ℓ + 1 := ⟨r - 1, by omega⟩
        have htrunc_le : multipleZetaStar (List.ofFn fun i : Fin (ℓ + 1) ↦ k i) ≤
            multipleZetaStar ([3] ++ List.replicate ℓ 1) := by
          refine multipleZetaStar_le_of_forall_le (by simp)
            (fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have hx_eq := (List.mem_replicate.mp hx').2
                omega)
            (fun _ ↦ by simp) fun idx h1 h2 ↦ ?_
          rw [List.getElem_ofFn]
          rcases eq_or_ne idx 0 with rfl | hidx
          · simpa using hk0
          · obtain ⟨idx', rfl⟩ : ∃ idx', idx = idx' + 1 := ⟨idx - 1, by omega⟩
            have h1' : idx' + 1 < (3 :: List.replicate ℓ 1).length := h2
            have heq : ([3] ++ List.replicate ℓ 1)[idx' + 1]'h2 =
                (3 :: List.replicate ℓ 1)[idx' + 1]'h1' := rfl
            rw [heq, List.getElem_cons_succ, List.getElem_replicate]
            exact hk.1 (idx' + 1)
        have hrep_le : multipleZetaStar ([3] ++ List.replicate ℓ 1) ≤ multipleZetaStar [2] := by
          have h2 := multipleZetaStar_append_singleton_append [] 2 []
            (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h)
          have h3 := multipleZetaStar_append_singleton_append [] 3 (List.replicate ℓ 1)
            (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h)
          simp only [List.nil_append, List.append_nil, boundedTailSum_nil, mul_one,
            prefixTailSum_nil] at h2 h3
          rw [h2, h3]
          have hsum2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ 2)) := by
            have hs := summable_prefixTailSum_append_of_pos (P := []) (j := 2)
              (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ le_rfl)
              (m := 1) le_rfl
            simp only [prefixTailSum_nil] at hs
            refine hs.congr fun m ↦ ?_
            rw [Nat.add_comm 1 m]
            push_cast
            rfl
          have hterm_le : ∀ m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ 3) *
              boundedTailSum (m + 1) (List.replicate ℓ 1) ≤ (1 : ℝ) / ((m + 1 : ℝ) ^ 2) := by
            intro m
            have hb :=
              (boundedTailSum_replicate_le_tailProdFactor (Nat.succ_pos m) le_rfl ℓ).trans_eq
                (tailProdFactor_eq_self_of_one (Nat.succ_pos m))
            rw [Nat.succ_eq_add_one] at hb
            push_cast at hb
            have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
            calc
              (1 : ℝ) / ((m + 1 : ℝ) ^ 3) * boundedTailSum (m + 1) (List.replicate ℓ 1)
                  ≤ (1 : ℝ) / ((m + 1 : ℝ) ^ 3) * (m + 1 : ℝ) :=
                    mul_le_mul_of_nonneg_left hb (by positivity)
              _ = 1 / ((m + 1 : ℝ) ^ 2) := by field_simp [hm_pos.ne']
          have hsum3 : Summable (fun m : ℕ ↦
              (1 : ℝ) / ((m + 1 : ℝ) ^ 3) * boundedTailSum (m + 1) (List.replicate ℓ 1)) :=
            hsum2.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (by
              rw [boundedTailSum_def]; exact tsum_nonneg fun _ ↦ by positivity)) hterm_le
          exact hsum3.tsum_le_tsum hterm_le hsum2
        exact htrunc_le.trans hrep_le
    · have hk0_eq : k 0 = 2 := by have := hk.2.1; omega
      have hex : ∃ j ≥ 1, k j ≠ 1 := by
        by_contra! hall
        exact hk.2.2 ⟨hk0_eq, hall⟩
      let j₁ := Nat.find hex
      have hj₁_spec : j₁ ≥ 1 ∧ k j₁ ≠ 1 := Nat.find_spec hex
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, j₁ = r₀ + 1 := ⟨j₁ - 1, by omega⟩
      have hk_spine : ∀ t (ht : t < r₀ + 1), k t = (spinePrefix r₀)[t]'(by simp; omega) := by
        intro t ht
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hk0_eq
        · have ht_lt : t < j₁ := by rw [hr₀]; exact ht
          have hnot := Nat.find_min hex ht_lt
          push Not at hnot
          have hkt : k t = 1 := hnot (by omega)
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [hkt, spinePrefix_getElem_succ r₀ (by omega)]
      have hkj₁ : 2 ≤ k j₁ := by have := hk.1 j₁; omega
      refine ⟨multipleZetaStar (spinePrefix r₀ ++ [1]), ?_⟩
      rintro _ ⟨N, rfl⟩
      have hleN : multipleZetaStar (List.ofFn fun i : Fin N ↦ k i) ≤
          multipleZetaStar (List.ofFn fun i : Fin (max N (r₀ + 2)) ↦ k i) :=
        hmono (le_max_left N (r₀ + 2))
      obtain ⟨ℓ, hlen_eq⟩ : ∃ ℓ, max N (r₀ + 2) = r₀ + 2 + ℓ :=
        ⟨max N (r₀ + 2) - (r₀ + 2), by omega⟩
      rw [hlen_eq] at hleN
      have hP1 : ∀ x ∈ spinePrefix r₀, 1 ≤ x := fun _ hx ↦ mem_spinePrefix_one_le hx
      have hP0 : ∀ h : spinePrefix r₀ ≠ [],
          2 ≤ (spinePrefix r₀)[0]'(List.length_pos_of_ne_nil h) := fun _ ↦ by simp
      have htrunc_le : multipleZetaStar (List.ofFn fun i : Fin (r₀ + 2 + ℓ) ↦ k i) ≤
          multipleZetaStar (spinePrefix r₀ ++ [2] ++ List.replicate ℓ 1) := by
        refine multipleZetaStar_le_of_forall_le (by simp; omega)
          (fun x hx ↦ by
            simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
            rcases hx with (hx | rfl) | ⟨_, rfl⟩
            · exact hP1 x hx
            · omega
            · exact le_rfl)
          (fun _ ↦ by simp [List.append_assoc])
          fun idx h1 h2 ↦ ?_
        rw [List.getElem_ofFn]
        by_cases hlt1 : idx < r₀ + 1
        · have hlt_sp : idx < (spinePrefix r₀).length := by simpa using hlt1
          have h1' : idx < (spinePrefix r₀ ++ ([2] ++ List.replicate ℓ 1)).length := by
            simp; omega
          have heq_list : (spinePrefix r₀ ++ [2] ++ List.replicate ℓ 1)[idx]'h2 =
              (spinePrefix r₀ ++ ([2] ++ List.replicate ℓ 1))[idx]'h1' := by
            simp only [List.append_assoc]
          rw [heq_list, List.getElem_append_left hlt_sp]
          exact (hk_spine idx hlt1).ge
        · by_cases heq : idx = r₀ + 1
          · subst heq
            have hle_sp : (spinePrefix r₀).length ≤ r₀ + 1 := by simp
            have h1' : r₀ + 1 < (spinePrefix r₀ ++ ([2] ++ List.replicate ℓ 1)).length := by
              simp
            have heq_list : (spinePrefix r₀ ++ [2] ++ List.replicate ℓ 1)[r₀ + 1]'h2 =
                (spinePrefix r₀ ++ ([2] ++ List.replicate ℓ 1))[r₀ + 1]'h1' := by
              simp only [List.append_assoc]
            rw [heq_list, List.getElem_append_right hle_sp]
            simp only [spinePrefix_length, Nat.sub_self]
            simpa [hr₀] using hkj₁
          · have hge2 : r₀ + 2 ≤ idx := by omega
            have hle_p : (spinePrefix r₀ ++ [2]).length ≤ idx := by simp; omega
            rw [List.getElem_append_right hle_p]
            simp only [List.length_append, spinePrefix_length, List.length_singleton,
              List.getElem_replicate]
            exact hk.1 idx
      have hrep_le : multipleZetaStar (spinePrefix r₀ ++ [2] ++ List.replicate ℓ 1) ≤
          multipleZetaStar (spinePrefix r₀ ++ [1]) := by
        have h1 := multipleZetaStar_append_singleton_append (spinePrefix r₀) 1 [] hP1 hP0
        have h2 := multipleZetaStar_append_singleton_append (spinePrefix r₀) 2
          (List.replicate ℓ 1) hP1 hP0
        simp only [List.append_nil, boundedTailSum_nil, mul_one, pow_one] at h1 h2
        rw [h1, h2]
        have hsum1 : Summable (fun m : ℕ ↦
            prefixTailSum (spinePrefix r₀) (m + 1) / (m + 1 : ℝ)) := by
          have hs := summable_prefixTailSum_append_of_pos hP1 hP0 (j := 1) le_rfl
            (fun h ↦ absurd h (spinePrefix_ne_nil r₀)) (m := 1) le_rfl
          simp only [pow_one] at hs
          refine hs.congr fun m ↦ ?_
          rw [Nat.add_comm 1 m]
          push_cast
          rfl
        have hterm_le : ∀ m : ℕ,
            prefixTailSum (spinePrefix r₀) (m + 1) / ((m + 1 : ℝ) ^ 2) *
              boundedTailSum (m + 1) (List.replicate ℓ 1) ≤
            prefixTailSum (spinePrefix r₀) (m + 1) / (m + 1 : ℝ) := by
          intro m
          have hb := (boundedTailSum_replicate_le_tailProdFactor (Nat.succ_pos m) le_rfl ℓ).trans_eq
            (tailProdFactor_eq_self_of_one (Nat.succ_pos m))
          rw [Nat.succ_eq_add_one] at hb
          push_cast at hb
          have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
          calc
            prefixTailSum (spinePrefix r₀) (m + 1) / ((m + 1 : ℝ) ^ 2) *
                boundedTailSum (m + 1) (List.replicate ℓ 1)
                ≤ prefixTailSum (spinePrefix r₀) (m + 1) / ((m + 1 : ℝ) ^ 2) * (m + 1 : ℝ) :=
                  mul_le_mul_of_nonneg_left hb (div_nonneg
                    (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity))
            _ = prefixTailSum (spinePrefix r₀) (m + 1) / (m + 1 : ℝ) := by
                  field_simp [hm_pos.ne']
        have hsum2 : Summable (fun m : ℕ ↦
            prefixTailSum (spinePrefix r₀) (m + 1) / ((m + 1 : ℝ) ^ 2) *
              boundedTailSum (m + 1) (List.replicate ℓ 1)) :=
          hsum1.of_nonneg_of_le (fun m ↦ mul_nonneg
            (div_nonneg (prefixTailSum_pos hP1 hP0 (m + 1)).le (by positivity))
            (by rw [boundedTailSum_def]; exact tsum_nonneg fun _ ↦ by positivity)) hterm_le
        exact hsum2.tsum_le_tsum hterm_le hsum1
      exact hleN.trans (htrunc_le.trans hrep_le)
  have hlim := tendsto_atTop_ciSup hmono hbdd
  rw [infMultipleZetaStar_def, hlim.limUnder_eq]
  exact hlim

end TailSeriesAndLimits

end MultipleZeta
