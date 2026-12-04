module

public import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Generating Product Identities and Explicit Evaluations for Even-Block Multiple Zeta Values

This module generalizes the block-of-twos generating product theory of
`PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct` to arbitrary repeated positive weights
$\{p\}^k$ ($p \ge 2$) and arbitrary repeated even weights $\{2m\}^k$ ($m \ge 1$), and derives
explicit closed-form evaluations of the multiple zeta values $\zeta(\{2\}^k)$, $\zeta(\{4\}^k)$,
$\zeta(\{6\}^k)$, and $\zeta(\{8\}^k)$ for all $k \in \mathbb{N}$ under standard Lean axioms.

## Main declarations

- `MultipleZeta.eq_of_hasSum_mul_pow_mul`: coefficient uniqueness for real lacunary power series
  $\sum_{k=0}^\infty a_k q^{sk}$ ($s \ge 1$) on $(0, 1)$.
- `MultipleZeta.sum_neg_one_pow_mul_multipleHarmonic_replicate_pos`: finite generating polynomial
  $\sum_{k=0}^n (-1)^k H_n(\{p\}^k) z^{pk} = \prod_{j=0}^{n-1} (1 - z^p / (j+1)^p)$ for $p \ge 1$.
- `MultipleZeta.multipliable_one_sub_div_pow`,
  `MultipleZeta.hasSum_neg_one_pow_mul_multipleZeta_replicate_eq_tprod`: convergence of the
  infinite product $\prod_{n=0}^\infty (1 - z^p / (n+1)^p)$ and generating series identity for
  $\zeta(\{p\}^k)$ when $p \ge 2$ and $\|z\| < 1$.
- `MultipleZeta.tprod_one_sub_div_pow_two_mul`,
  `MultipleZeta.hasSum_neg_one_pow_mul_multipleZeta_replicate_two_mul_sin`: factorization of
  $\prod_{n=0}^\infty (1 - z^{2m} / (n+1)^{2m})$ into $m$ Euler sine quotients at
  $\zeta_j = e^{i\pi j / m}$ ($0 \le j < m$) and the resulting even-block generating series.
- `MultipleZeta.multipleZeta_replicate_two_eq`, `MultipleZeta.multipleZeta_replicate_four`,
  `MultipleZeta.multipleZeta_replicate_six`, `MultipleZeta.multipleZeta_replicate_eight`: explicit
  closed formulas for $\zeta(\{2\}^k)$, $\zeta(\{4\}^k)$, $\zeta(\{6\}^k)$, and $\zeta(\{8\}^k)$.
- `MultipleZeta.multipleZeta_replicate_four_one`, `MultipleZeta.multipleZeta_replicate_six_one`,
  `MultipleZeta.multipleZeta_replicate_eight_one`: depth-$1$ specializations
  $\zeta(4) = \pi^4 / 90$, $\zeta(6) = \pi^6 / 945$, and $\zeta(8) = \pi^8 / 9450$.
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section PowerSeriesAndProducts

/-- Uniqueness of coefficients for real lacunary power series $\sum_{k=0}^\infty a_k q^{s k}$
($s \ge 1$) converging to a common sum function $g(q)$ on $(0, 1)$. -/
theorem eq_of_hasSum_mul_pow_mul {s : ℕ} (hs : 1 ≤ s) {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun k : ℕ ↦ a k * q ^ (s * k)) (g q))
    (hb : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun k : ℕ ↦ b k * q ^ (s * k)) (g q))
    (k : ℕ) : a k = b k := by
  let c : ℕ → ℝ := fun m ↦ a m - b m
  have hc : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ c m * q ^ (s * m)) 0 :=
    fun hq0 hq1 ↦ by simpa [c, sub_mul] using (ha hq0 hq1).sub (hb hq0 hq1)
  have hhalf_sum : Summable (fun m : ℕ ↦ ‖c m * (1 / 2 : ℝ) ^ (s * m)‖) :=
    summable_norm_iff.mpr (hc (by norm_num) (by norm_num)).summable
  suffices hzero : ∀ m : ℕ, c m = 0 by exact sub_eq_zero.mp (hzero k)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have htail_zero : ∀ {q : ℝ}, 0 < q → q < 1 →
        (∑' j : ℕ, c (j + m) * q ^ (s * j)) = 0 := by
      intro q hq0 hq1
      have hsplit := Summable.sum_add_tsum_nat_add m (hc hq0 hq1).summable
      rw [(hc hq0 hq1).tsum_eq,
        Finset.sum_eq_zero (fun i hi ↦ by simp [ih i (Finset.mem_range.mp hi)]), zero_add] at hsplit
      have hfactor : (∑' j : ℕ, c (j + m) * q ^ (s * (j + m))) =
          q ^ (s * m) * ∑' j : ℕ, c (j + m) * q ^ (s * j) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hexp : s * (j + m) = s * m + s * j := by ring
        rw [hexp, pow_add]; ring
      rw [hfactor] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero (s * m) hq0.ne')
    let qSeq : ℕ → ℝ := fun N ↦ 1 / (2 * ((N : ℝ) + 1))
    have hq_pos : ∀ N : ℕ, 0 < qSeq N := fun N ↦ by dsimp only [qSeq]; positivity
    have hq_le : ∀ N : ℕ, qSeq N ≤ 1 / 2 := fun N ↦ by
      dsimp only [qSeq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hq_lt : ∀ N : ℕ, qSeq N < 1 := fun N ↦ (hq_le N).trans_lt (by norm_num)
    have hq_tendsto : Tendsto qSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hdom : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * m) *
        ‖c (j + m) * (1 / 2 : ℝ) ^ (s * (j + m))‖) :=
      ((summable_nat_add_iff m).mpr hhalf_sum).mul_left ((2 : ℝ) ^ (s * m))
    have htannery : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + m) * (qSeq N) ^ (s * j))
        atTop (𝓝 (∑' j : ℕ, c (j + m) * (0 : ℝ) ^ (s * j))) := by
      refine tendsto_tsum_of_dominated_convergence hdom
        (fun j ↦ (hq_tendsto.pow (s * j)).const_mul (c (j + m))) ?_
      filter_upwards with N j
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (hq_pos N) _),
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ _)]
      have hpow_le : (qSeq N) ^ (s * j) ≤ (1 / 2 : ℝ) ^ (s * j) :=
        pow_le_pow_left₀ (hq_pos N).le (hq_le N) (s * j)
      have hpow_eq : (2 : ℝ) ^ (s * m) * (|c (j + m)| * (1 / 2 : ℝ) ^ (s * (j + m))) =
          |c (j + m)| * (1 / 2 : ℝ) ^ (s * j) := by
        have hexp : s * (j + m) = s * m + s * j := by ring
        have hcancel : (2 : ℝ) ^ (s * m) * (1 / 2 : ℝ) ^ (s * m) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hexp, pow_add]
        calc
          (2 : ℝ) ^ (s * m) * (|c (j + m)| * ((1 / 2 : ℝ) ^ (s * m) * (1 / 2 : ℝ) ^ (s * j))) =
              ((2 : ℝ) ^ (s * m) * (1 / 2 : ℝ) ^ (s * m)) *
                (|c (j + m)| * (1 / 2 : ℝ) ^ (s * j)) := by ring
          _ = |c (j + m)| * (1 / 2 : ℝ) ^ (s * j) := by rw [hcancel, one_mul]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    have hconst : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + m) * (qSeq N) ^ (s * j)) atTop (𝓝 0) := by
      simp_rw [fun N ↦ htail_zero (hq_pos N) (hq_lt N)]
      exact tendsto_const_nhds
    have hlim_eq := tendsto_nhds_unique htannery hconst
    have htsum_zero : (∑' j : ℕ, c (j + m) * (0 : ℝ) ^ (s * j)) = c m := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        have hsj : s * j ≠ 0 := Nat.mul_ne_zero (by omega) hj
        simp [zero_pow hsj]
    linarith

private lemma multipleHarmonic_succ_replicate_pos {p : ℕ} (hp : 1 ≤ p) (n k : ℕ) :
    multipleHarmonic (n + 1) (List.replicate (k + 1) (SignedIndex.pos ⟨p, hp⟩)) =
      multipleHarmonic n (List.replicate (k + 1) (SignedIndex.pos ⟨p, hp⟩)) +
        (1 / ((n + 1 : ℕ) : ℝ) ^ p) *
          multipleHarmonic n (List.replicate k (SignedIndex.pos ⟨p, hp⟩)) := by
  set x : SignedIndex := SignedIndex.pos ⟨p, hp⟩
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  dsimp only [List.replicate_succ, List.length_cons]
  let e : ({j : Fin ((List.replicate k x).length + 1) → Fin n // StrictAnti j} ⊕
      {j : Fin (List.replicate k x).length → Fin n // StrictAnti j}) ≃
      {j : Fin ((List.replicate k x).length + 1) → Fin (n + 1) // StrictAnti j} :=
    { toFun := fun s ↦ match s with
        | Sum.inl j =>
          ⟨fun i ↦ Fin.castSucc (j.1 i),
            fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (j.2 hij)⟩
        | Sum.inr j =>
          ⟨Fin.cons (Fin.last n) (fun i ↦ Fin.castSucc (j.1 i)), by
            intro i₁ i₂
            refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact (lt_irrefl _ hij).elim
            · rw [Fin.cons_zero, Fin.cons_succ]
              exact Fin.castSucc_lt_last (j.1 i₂')
            · exact (not_lt_of_gt (Fin.succ_pos i₁') hij).elim
            · rw [Fin.cons_succ, Fin.cons_succ]
              exact Fin.castSucc_lt_castSucc_iff.mpr (j.2 (Fin.succ_lt_succ_iff.mp hij))⟩
      invFun := fun j ↦
        if h : (j.1 0 : ℕ) < n then
          Sum.inl ⟨fun i ↦ ⟨(j.1 i : ℕ), lt_of_le_of_lt (j.2.antitone (Fin.zero_le i)) h⟩,
            fun _ _ hij ↦ j.2 hij⟩
        else
          Sum.inr ⟨fun i ↦ ⟨(j.1 i.succ : ℕ),
              lt_of_lt_of_le (j.2 (Fin.succ_pos i)) (Nat.lt_succ_iff.mp (j.1 0).2)⟩,
            fun _ _ hij ↦ j.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
      left_inv := fun s ↦ by
        rcases s with j | j
        · have h : (j.1 0 : ℕ) < n := (j.1 0).2
          simp [h]
        · simp
      right_inv := fun j ↦ by
        by_cases h : (j.1 0 : ℕ) < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have h0 : j.1 0 = Fin.last n := by
            have hle : (j.1 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (j.1 0).2
            exact Fin.ext (by rw [Fin.val_last]; omega)
          refine Subtype.ext (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact h0.symm }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [e, show x.sgn = 1 from SignedIndex.pos_sgn _, show x.abs = p from SignedIndex.pos_abs _]

/-- Finite polynomial generating identity for strict multiple harmonic sums on blocks of positive
weight $p \ge 1$:
$\sum_{k=0}^n (-1)^k H_n(\{p\}^k)\,z^{pk}
  = \prod_{j=0}^{n-1} \left(1 - \frac{z^p}{(j + 1)^p}\right).$ -/
theorem sum_neg_one_pow_mul_multipleHarmonic_replicate_pos (p : ℕ) (hp : 1 ≤ p) (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ k * (multipleHarmonic n (List.replicate k (SignedIndex.pos ⟨p, hp⟩)) : ℂ)) *
        z ^ (p * k)) =
    ∏ j ∈ Finset.range n, (1 - z ^ p / ((j + 1 : ℕ) : ℂ) ^ p) := by
  set x : SignedIndex := SignedIndex.pos ⟨p, hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [List.replicate_zero, multipleHarmonic_nil, Complex.ofReal_one, pow_zero, mul_one,
      one_mul]
    have hsum_step :
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (k + 1) * (multipleHarmonic (n + 1) (List.replicate (k + 1) x) : ℂ)) *
            z ^ (p * (k + 1))) =
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (k + 1) * (multipleHarmonic n (List.replicate (k + 1) x) : ℂ)) *
            z ^ (p * (k + 1))) -
        (z ^ p / ((n + 1 : ℕ) : ℂ) ^ p) *
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ k * (multipleHarmonic n (List.replicate k x) : ℂ)) * z ^ (p * k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multipleHarmonic_succ_replicate_pos hp n k]
      push_cast
      have hexp : p * (k + 1) = p * k + p := by ring
      rw [hexp, pow_add, pow_succ (-1 : ℂ)]
      ring
    rw [hsum_step]
    have hvanish : multipleHarmonic n (List.replicate (n + 1) x) = 0 :=
      multipleHarmonic_of_lt_length (by simp)
    have htrim :
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (k + 1) * (multipleHarmonic n (List.replicate (k + 1) x) : ℂ)) *
            z ^ (p * (k + 1))) + 1 =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ k * (multipleHarmonic n (List.replicate k x) : ℂ)) * z ^ (p * k) := by
      rw [Finset.sum_range_succ, hvanish, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ' _ n]
      simp [add_comm]
    linear_combination htrim

/-- Convergence of the infinite product $\prod_{n=0}^\infty (1 - z^p / (n + 1)^p)$ for $p \ge 2$
and $z \in \mathbb{C}$. -/
theorem multipliable_one_sub_div_pow {p : ℕ} (hp : 2 ≤ p) (z : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 - z ^ p / ((n + 1 : ℕ) : ℂ) ^ p) := by
  refine multipliable_one_sub_of_summable ?_
  have hs : Summable (fun n : ℕ ↦ ‖z‖ ^ p * (1 / ((n + 1 : ℕ) : ℝ) ^ p)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < p))).mul_left
      (‖z‖ ^ p)).congr fun n ↦ by simp [one_div]
  refine hs.congr fun n ↦ ?_
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, one_div, div_eq_mul_inv]

private lemma multipleHarmonic_replicate_pos_bounds {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    0 ≤ multipleHarmonic n (List.replicate k (SignedIndex.pos ⟨p, by omega⟩)) ∧
      multipleHarmonic n (List.replicate k (SignedIndex.pos ⟨p, by omega⟩)) ≤
        multipleZetaStar (List.replicate k 2) := by
  set x : SignedIndex := SignedIndex.pos ⟨p, by omega⟩
  have hnonneg : 0 ≤ multipleHarmonic n (List.replicate k x) := by
    rw [multipleHarmonic_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      simp only [Fin.getElem_fin, List.getElem_replicate]
      rw [show x.sgn = 1 from SignedIndex.pos_sgn _]
      positivity
  have h1 : ∀ c ∈ List.replicate k 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have h2 : ∀ hne : List.replicate k 2 ≠ [], 2 ≤ (List.replicate k 2).head hne := by
    cases k with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simp
  refine ⟨hnonneg, le_trans ?_ (unsignedHarmonicStar_le_multipleZetaStar h1 h2 n)⟩
  rw [multipleHarmonic_def, unsignedHarmonicStar_def]
  have hlen : (List.replicate k x).length = (List.replicate k 2).length := by simp
  let emb : {j : Fin (List.replicate k x).length → Fin n // StrictAnti j} ↪
      {j : Fin (List.replicate k 2).length → Fin n // Antitone j} :=
    ⟨fun j ↦ ⟨fun i ↦ j.1 (i.cast hlen.symm), fun _ _ hij ↦ j.2.antitone hij⟩,
      fun j₁ j₂ h ↦ Subtype.ext (funext fun i ↦ by
        simpa using congrFun (Subtype.mk.inj h) (i.cast hlen))⟩
  have hle_map :
      (∑ j : {j : Fin (List.replicate k x).length → Fin n // StrictAnti j},
        ∏ i : Fin (List.replicate k x).length,
          (List.replicate k x)[i].sgn ^ ((j.1 i : ℕ) + 1) /
            (((j.1 i : ℕ) + 1 : ℝ) ^ (List.replicate k x)[i].abs)) ≤
      ∑ j ∈ Finset.univ.map emb,
        ∏ i : Fin (List.replicate k 2).length,
          1 / (((j.1 i : ℕ) + 1 : ℝ) ^ (List.replicate k 2)[i]) := by
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← (finCongr hlen).prod_comp]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · simp only [Fin.getElem_fin, List.getElem_replicate]
      rw [show x.sgn = 1 from SignedIndex.pos_sgn _]
      positivity
    · change (List.replicate k x)[i].sgn ^ ((j.1 i : ℕ) + 1) /
          (((j.1 i : ℕ) + 1 : ℝ) ^ (List.replicate k x)[i].abs) ≤
        1 / (((j.1 i : ℕ) + 1 : ℝ) ^ (List.replicate k 2)[(finCongr hlen) i])
      simp only [Fin.getElem_fin, List.getElem_replicate]
      rw [show x.sgn = 1 from SignedIndex.pos_sgn _, one_pow,
        show x.abs = p from SignedIndex.pos_abs _]
      have hbase : (1 : ℝ) ≤ ((j.1 i : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 (j.1 i : ℕ)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hp)
  exact hle_map.trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma tendsto_multipleHarmonic_replicate_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ multipleHarmonic n (List.replicate k (SignedIndex.pos ⟨p, by omega⟩)))
      atTop (𝓝 (multipleZeta (List.replicate k p))) := by
  set p' : ℕ+ := ⟨p, by omega⟩
  set x : SignedIndex := SignedIndex.pos p'
  have hhead : ∀ hne : List.replicate k x ≠ [], 2 ≤ ((List.replicate k x).head hne).abs := by
    cases k with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ =>
      intro _
      simp only [List.replicate_succ, List.head_cons]
      rw [show x.abs = p from SignedIndex.pos_abs p']
      exact hp
  have hmap_pos : List.replicate k x = (List.replicate k p').map SignedIndex.pos := by
    simp [x]
  have hmap_val : (List.replicate k p').map PNat.val = List.replicate k p := by
    rw [List.map_replicate]; rfl
  have hhead_pnat : ∀ hne : List.replicate k p' ≠ [],
      2 ≤ ((List.replicate k p').head hne : ℕ) := by
    cases k with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ =>
      intro _
      simp only [List.replicate_succ, List.head_cons]
      exact hp
  have heq_zeta : (∑' j, eulerSumTerm (List.replicate k x) j) =
      multipleZeta (List.replicate k p) := by
    rw [← eulerSum_eq_tsum hhead, hmap_pos, eulerSum_map_pos_eq_multipleZeta hhead_pnat, hmap_val]
  rw [← heq_zeta]
  exact tendsto_multipleHarmonic hhead

/-- Infinite product generating series for `MultipleZeta.multipleZeta` on blocks $\{p\}^k$ for
every $p \ge 2$ and $z \in \mathbb{C}$ with $\|z\| < 1$:
$\sum_{k=0}^\infty (-1)^k \zeta(\{p\}^k)\,z^{pk}
  = \prod_{n=0}^\infty \left(1 - \frac{z^p}{(n + 1)^p}\right).$ -/
theorem hasSum_neg_one_pow_mul_multipleZeta_replicate_eq_tprod {p : ℕ} (hp : 2 ≤ p)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun k : ℕ ↦ ((-1 : ℂ) ^ k * (multipleZeta (List.replicate k p) : ℂ)) * z ^ (p * k))
      (∏' n : ℕ, (1 - z ^ p / ((n + 1 : ℕ) : ℂ) ^ p)) := by
  set x : SignedIndex := SignedIndex.pos ⟨p, by omega⟩
  have hdom_sum : Summable (fun k : ℕ ↦ multipleZetaStar (List.replicate k 2) * ‖z‖ ^ (2 * k)) := by
    have hz' : ‖(‖z‖ : ℂ)‖ < 1 := by simpa using hz
    have hc := Complex.hasSum_re (hasSum_multipleZetaStar_replicate_two hz')
    refine hc.summable.congr fun k ↦ ?_
    have hcast : ((multipleZetaStar (List.replicate k 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * k)) =
        ((multipleZetaStar (List.replicate k 2) * ‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hpow_le : ∀ k : ℕ, ‖z‖ ^ (p * k) ≤ ‖z‖ ^ (2 * k) := fun k ↦
    pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.mul_le_mul_right k hp)
  have htannery : Tendsto
      (fun n : ℕ ↦ ∑' k : ℕ,
        ((-1 : ℂ) ^ k * (multipleHarmonic n (List.replicate k x) : ℂ)) * z ^ (p * k))
      atTop
      (𝓝 (∑' k : ℕ, ((-1 : ℂ) ^ k * (multipleZeta (List.replicate k p) : ℂ)) * z ^ (p * k))) := by
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k ↦ ?_) ?_
    · exact (((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_multipleHarmonic_replicate_pos hp k)).const_mul ((-1 : ℂ) ^ k)).mul_const
          (z ^ (p * k))
    · filter_upwards with n k
      have hb := multipleHarmonic_replicate_pos_bounds hp n k
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_of_nonneg hb.1, norm_pow]
      exact (mul_le_mul_of_nonneg_right hb.2 (pow_nonneg (norm_nonneg z) _)).trans
        (mul_le_mul_of_nonneg_left (hpow_le k) (le_trans hb.1 hb.2))
  have htsum_fin : ∀ n : ℕ,
      (∑' k : ℕ,
        ((-1 : ℂ) ^ k * (multipleHarmonic n (List.replicate k x) : ℂ)) * z ^ (p * k)) =
      ∏ j ∈ Finset.range n, (1 - z ^ p / ((j + 1 : ℕ) : ℂ) ^ p) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact sum_neg_one_pow_mul_multipleHarmonic_replicate_pos p (by omega) n z
    · intro k hk
      have hgt : n < k := Nat.lt_of_not_ge fun hle ↦ hk (Finset.mem_range.mpr (by omega))
      simp [multipleHarmonic_of_lt_length (by simpa using hgt : n < (List.replicate k x).length)]
  simp_rw [htsum_fin] at htannery
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - z ^ p / ((j + 1 : ℕ) : ℂ) ^ p))
      atTop (𝓝 (∏' n : ℕ, (1 - z ^ p / ((n + 1 : ℕ) : ℂ) ^ p))) :=
    (multipliable_one_sub_div_pow hp z).hasProd.tendsto_prod_nat
  have hval := tendsto_nhds_unique htannery hprod_lim
  have hsum_zeta : Summable
      (fun k : ℕ ↦ ((-1 : ℂ) ^ k * (multipleZeta (List.replicate k p) : ℂ)) * z ^ (p * k)) := by
    refine hdom_sum.of_norm_bounded fun k ↦ ?_
    have hnonneg : 0 ≤ multipleZeta (List.replicate k p) :=
      ge_of_tendsto' (tendsto_multipleHarmonic_replicate_pos hp k) fun n ↦
        (multipleHarmonic_replicate_pos_bounds hp n k).1
    have hle : multipleZeta (List.replicate k p) ≤ multipleZetaStar (List.replicate k 2) :=
      le_of_tendsto' (tendsto_multipleHarmonic_replicate_pos hp k) fun n ↦
        (multipleHarmonic_replicate_pos_bounds hp n k).2
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_of_nonneg hnonneg, norm_pow]
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) _)).trans
      (mul_le_mul_of_nonneg_left (hpow_le k) (le_trans hnonneg hle))
  exact hval ▸ hsum_zeta.hasSum

private lemma hasProd_one_sub_div_sq_sin {z : ℂ} (hz0 : z ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)
      (Complex.sin (Real.pi * z) / (Real.pi * z)) := by
  have hm := (multipliable_one_sub_div_sq le_rfl z).hasProd
  have htprod : (∏' n : ℕ, (1 - z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) =
      Complex.sin (Real.pi * z) / (Real.pi * z) := by
    refine (tprod_congr fun i ↦ ?_).trans (euler_sineTerm_tprod hz0)
    simp [sineTerm, sub_eq_add_neg, neg_div]
  rwa [htprod] at hm

private lemma prod_one_sub_exp_mul {m : ℕ} (hm : 1 ≤ m) (u : ℂ) :
    (∏ j ∈ Finset.range m,
      (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * u)) = 1 - u ^ m := by
  by_cases hu : u = 0
  · subst hu
    have hm0 : m ≠ 0 := by omega
    simp [zero_pow hm0]
  · have hprim := Complex.isPrimitiveRoot_exp m (by omega)
    have hpoly := congrArg (Polynomial.eval u⁻¹)
      (X_pow_sub_C_eq_prod hprim (by omega : 0 < m) (one_pow m))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, mul_one] at hpoly
    have hmul : u ^ m * ((u⁻¹) ^ m - 1) =
        u ^ m * ∏ j ∈ Finset.range m, (u⁻¹ - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) :=
      congrArg (u ^ m * ·) hpoly
    have hlhs : u ^ m * ((u⁻¹) ^ m - 1) = 1 - u ^ m := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
    have hrhs :
        u ^ m * ∏ j ∈ Finset.range m, (u⁻¹ - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) =
        ∏ j ∈ Finset.range m,
          (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * u) := by
      have hum : u ^ m = ∏ _j ∈ Finset.range m, u := by simp
      rw [hum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hu, mul_comm u]
    exact hrhs.symm.trans (hmul.symm.trans hlhs)

/-- Factorization of the even-exponent infinite product
$\prod_{n=0}^\infty (1 - z^{2m} / (n + 1)^{2m})$ ($m \ge 1$, $z \ne 0$) into $m$ Euler sine
quotients at the $2m$-th roots of unity $\zeta_j = e^{i\pi j / m}$ ($0 \le j < m$). -/
theorem tprod_one_sub_div_pow_two_mul {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz0 : z ≠ 0) :
    (∏' n : ℕ, (1 - z ^ (2 * m) / ((n + 1 : ℕ) : ℂ) ^ (2 * m))) =
      ∏ j ∈ Finset.range m,
        Complex.sin (Real.pi * Complex.exp (Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) * z) /
          (Real.pi * Complex.exp (Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) * z) := by
  let ζ : ℕ → ℂ := fun j ↦ Complex.exp (Real.pi * Complex.I * (j : ℂ) / (m : ℂ))
  have hprod :
      HasProd
        (fun n : ℕ ↦ ∏ j ∈ Finset.range m, (1 - (ζ j * z) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2))
        (∏ j ∈ Finset.range m,
          Complex.sin (Real.pi * ζ j * z) / (Real.pi * ζ j * z)) := by
    refine hasProd_prod fun j _ ↦ ?_
    have hjz : ζ j * z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hz0
    simpa only [mul_assoc] using hasProd_one_sub_div_sq_sin hjz
  have hfactor : ∀ n : ℕ,
      (∏ j ∈ Finset.range m, (1 - (ζ j * z) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) =
        1 - z ^ (2 * m) / ((n + 1 : ℕ) : ℂ) ^ (2 * m) := by
    intro n
    have hsq : ∀ j : ℕ, ζ j ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      (∏ j ∈ Finset.range m, (1 - (ζ j * z) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2))
          = ∏ j ∈ Finset.range m,
              (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j *
                (z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [mul_pow, hsq j, mul_div_assoc]
      _ = 1 - (z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) ^ m := prod_one_sub_exp_mul hm _
      _ = 1 - z ^ (2 * m) / ((n + 1 : ℕ) : ℂ) ^ (2 * m) := by
            rw [div_pow, ← pow_mul, ← pow_mul]
  have hprod' :
      HasProd
        (fun n : ℕ ↦ 1 - z ^ (2 * m) / ((n + 1 : ℕ) : ℂ) ^ (2 * m))
        (∏ j ∈ Finset.range m,
          Complex.sin (Real.pi * ζ j * z) / (Real.pi * ζ j * z)) := by
    simpa only [hfactor] using hprod
  exact hprod'.tprod_eq

/-- Complex generating series for `MultipleZeta.multipleZeta` on repeated even blocks
$\{2m\}^k$ ($m \ge 1$, $0 < \|z\| < 1$) as a product of $m$ Euler sine quotients. -/
theorem hasSum_neg_one_pow_mul_multipleZeta_replicate_two_mul_sin {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((-1 : ℂ) ^ k * (multipleZeta (List.replicate k (2 * m)) : ℂ)) * z ^ (2 * m * k))
      (∏ j ∈ Finset.range m,
        Complex.sin (Real.pi * Complex.exp (Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) * z) /
          (Real.pi * Complex.exp (Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) * z)) := by
  rw [← tprod_one_sub_div_pow_two_mul hm hz0]
  exact hasSum_neg_one_pow_mul_multipleZeta_replicate_eq_tprod (by omega : 2 ≤ 2 * m) hz1

end PowerSeriesAndProducts

section ExplicitBlockEvaluations

private lemma hasSum_of_support_subset_mul_add {d r : ℕ} (hd : 1 ≤ d)
    {f : ℕ → ℂ} {L : ℂ} (hf : HasSum f L) (hzero : ∀ n : ℕ, n % d ≠ r → f n = 0) :
    HasSum (fun k : ℕ ↦ f (d * k + r)) L := by
  let g : ℕ → ℕ := fun k ↦ d * k + r
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    dsimp only [g] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_right_cancel h)
  have hsupp : Function.support f ⊆ Set.range g := by
    intro n hn
    have hmod : n % d = r := by
      by_contra hne
      exact hn (hzero n hne)
    refine ⟨n / d, ?_⟩
    dsimp only [g]
    rw [← hmod, Nat.div_add_mod]
  let e : ℕ ≃ Set.range g := Equiv.ofInjective g hg_inj
  have hsub : HasSum (f ∘ (↑) : Set.range g → ℂ) L :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hf
  exact (e.hasSum_iff.mpr hsub).congr_fun fun k ↦ rfl

private lemma hasSum_real_of_complex_replicate {p : ℕ} (hp : 2 ≤ p) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {L : ℂ}
    (hprod : (∏' n : ℕ, (1 - (q : ℂ) ^ p / ((n + 1 : ℕ) : ℂ) ^ p)) = L) :
    HasSum
      (fun k : ℕ ↦ ((-1 : ℝ) ^ k * multipleZeta (List.replicate k p)) * q ^ (p * k))
      L.re := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hc := hasSum_neg_one_pow_mul_multipleZeta_replicate_eq_tprod hp hq_norm
  rw [hprod] at hc
  refine (Complex.hasSum_re hc).congr_fun fun k ↦ ?_
  have hcast :
      (((-1 : ℂ) ^ k * (multipleZeta (List.replicate k p) : ℂ)) * (q : ℂ) ^ (p * k)) =
        ((((-1 : ℝ) ^ k * multipleZeta (List.replicate k p)) * q ^ (p * k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Classical evaluation of the multiple zeta value on a block of twos $\{2\}^k$ for all
$k \in \mathbb{N}$: $\zeta(\{2\}^k) = \frac{\pi^{2k}}{(2k + 1)!}$. -/
theorem multipleZeta_replicate_two_eq (k : ℕ) :
    multipleZeta (List.replicate k 2) = Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ) :=
  multipleZeta_replicate_two k

/-- Explicit evaluation of the multiple zeta value on a block of fours $\{4\}^k$ for all
$k \in \mathbb{N}$:
$\zeta(\{4\}^k) = \frac{4 (2\pi)^{4k}}{(4k + 2)!}\left(\frac{1}{2}\right)^{2k + 1}.$ -/
theorem multipleZeta_replicate_four (k : ℕ) :
    multipleZeta (List.replicate k 4) =
      4 * (2 * Real.pi) ^ (4 * k) / ((4 * k + 2).factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
  have hseries : ∀ {q : ℝ}, 0 < q → q < 1 →
      let L : ℂ := Complex.sin (Real.pi * (q : ℂ)) * Complex.sin (Complex.I * (Real.pi * (q : ℂ))) /
        (Complex.I * (Real.pi * (q : ℂ)) ^ 2)
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 4)) * q ^ (4 * m)) L.re ∧
      HasSum (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (4 * (2 * Real.pi) ^ (4 * m) / ((4 * m + 2).factorial : ℝ) *
          (1 / 2 : ℝ) ^ (2 * m + 1))) * q ^ (4 * m)) L.re := by
    intro q hq0 hq1 L
    set w : ℂ := Real.pi * (q : ℂ)
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hq_ne
    have hprod_eq : (∏' n : ℕ, (1 - (q : ℂ) ^ 4 / ((n + 1 : ℕ) : ℂ) ^ 4)) = L := by
      have hp1 := hasProd_one_sub_div_sq_sin hq_ne
      have hp2 := hasProd_one_sub_div_sq_sin (mul_ne_zero Complex.I_ne_zero hq_ne)
      have hpm := hp1.mul hp2
      have hfun : (fun n : ℕ ↦ (1 - (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (Complex.I * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) =
          fun n : ℕ ↦ 1 - (q : ℂ) ^ 4 / ((n + 1 : ℕ) : ℂ) ^ 4 := by
        ext n
        rw [mul_pow, Complex.I_sq]
        ring
      rw [hfun] at hpm
      refine hpm.tprod_eq.trans ?_
      have hpiI : (Real.pi : ℂ) * (Complex.I * (q : ℂ)) = Complex.I * w := by
        dsimp only [w]; ring
      rw [hpiI]
      dsimp only [L, w]
      ring
    have htrig : Complex.sin w * Complex.sin (Complex.I * w) =
        (Complex.cos ((1 - Complex.I) * w) - Complex.cos ((1 + Complex.I) * w)) / 2 := by
      rw [Complex.cos_sub_cos]
      have h1 : ((1 - Complex.I) * w + (1 + Complex.I) * w) / 2 = w := by ring
      have h2 : ((1 - Complex.I) * w - (1 + Complex.I) * w) / 2 = -(Complex.I * w) := by ring
      rw [h1, h2, Complex.sin_neg]
      ring
    have hcos_diff : HasSum
        (fun n : ℕ ↦ (-1 : ℂ) ^ n *
          (((1 - Complex.I) * w) ^ (2 * n) - ((1 + Complex.I) * w) ^ (2 * n)) /
            ((2 * n).factorial : ℂ))
        (Complex.cos ((1 - Complex.I) * w) - Complex.cos ((1 + Complex.I) * w)) := by
      refine ((Complex.hasSum_cos ((1 - Complex.I) * w)).sub
        (Complex.hasSum_cos ((1 + Complex.I) * w))).congr_fun fun n ↦ ?_
      ring
    have hdiv_all : HasSum
        (fun n : ℕ ↦ (-1 : ℂ) ^ n *
          (((1 - Complex.I) * w) ^ (2 * n) - ((1 + Complex.I) * w) ^ (2 * n)) /
            ((2 * n).factorial : ℂ) / (2 * (Complex.I * w ^ 2))) L := by
      have hL : (Complex.cos ((1 - Complex.I) * w) - Complex.cos ((1 + Complex.I) * w)) /
          (2 * (Complex.I * w ^ 2)) = L := by
        dsimp only [L]; rw [htrig]; ring
      rw [← hL]
      exact hcos_diff.div_const (2 * (Complex.I * w ^ 2))
    have hzero : ∀ n : ℕ, n % 2 ≠ 1 →
        (-1 : ℂ) ^ n *
          (((1 - Complex.I) * w) ^ (2 * n) - ((1 + Complex.I) * w) ^ (2 * n)) /
            ((2 * n).factorial : ℂ) / (2 * (Complex.I * w ^ 2)) = 0 := by
      intro n hn
      have heven : n = 2 * (n / 2) := by omega
      have hdiff : ((1 - Complex.I) * w) ^ (2 * n) - ((1 + Complex.I) * w) ^ (2 * n) = 0 := by
        have h1 : (1 - Complex.I) ^ 4 = (-4 : ℂ) := by
          calc (1 - Complex.I) ^ 4 = ((1 - Complex.I) ^ 2) ^ 2 := by ring
            _ = (-2 * Complex.I) ^ 2 := by rw [sub_sq, Complex.I_sq]; ring
            _ = -4 := by rw [mul_pow, Complex.I_sq]; ring
        have h2 : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
          calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
            _ = (2 * Complex.I) ^ 2 := by rw [add_sq, Complex.I_sq]; ring
            _ = -4 := by rw [mul_pow, Complex.I_sq]; ring
        rw [mul_pow (1 - Complex.I) w, mul_pow (1 + Complex.I) w, heven,
          show 2 * (2 * (n / 2)) = 4 * (n / 2) by omega,
          pow_mul (1 - Complex.I) 4, pow_mul (1 + Complex.I) 4, h1, h2]
        ring
      rw [hdiff, mul_zero, zero_div, zero_div]
    have hsub := hasSum_of_support_subset_mul_add (d := 2) (r := 1) (by omega) hdiv_all hzero
    have hsub_eval : HasSum
        (fun m : ℕ ↦
          (((((-1 : ℝ) ^ m * (4 * (2 * Real.pi) ^ (4 * m) / ((4 * m + 2).factorial : ℝ) *
            (1 / 2 : ℝ) ^ (2 * m + 1))) * q ^ (4 * m) : ℝ)) : ℂ)) L := by
      refine hsub.congr_fun fun m ↦ ?_
      have hfac : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      have h1sq : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
        rw [sub_sq, Complex.I_sq]; ring
      have h2sq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
        rw [add_sq, Complex.I_sq]; ring
      have hpow_diff :
          ((1 - Complex.I) ^ (4 * m + 2) - (1 + Complex.I) ^ (4 * m + 2)) =
            -4 * Complex.I * (-1 : ℂ) ^ m * (4 : ℂ) ^ m := by
        rw [← hfac, pow_mul, pow_mul, h1sq, h2sq, pow_succ, pow_succ, pow_mul, pow_mul]
        have ha : (-2 * Complex.I) ^ 2 = (-4 : ℂ) := by rw [mul_pow, Complex.I_sq]; ring
        have hb : (2 * Complex.I) ^ 2 = (-4 : ℂ) := by rw [mul_pow, Complex.I_sq]; ring
        rw [ha, hb, show (-4 : ℂ) = (-1 : ℂ) * 4 by norm_num, mul_pow]
        ring
      have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      have hden_ne : (2 : ℂ) * (Complex.I * w ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hw_ne))
      have hfact_ne : (((4 * m + 2).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2pow_ne : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [hfac, mul_pow (1 - Complex.I) w, mul_pow (1 + Complex.I) w, ← sub_mul, hpow_diff, hneg]
      have hw_pow : w ^ (4 * m + 2) = w ^ 2 * ((Real.pi : ℂ) ^ (4 * m) * (q : ℂ) ^ (4 * m)) := by
        dsimp only [w]; rw [pow_add, mul_pow]; ring
      rw [hw_pow]
      push_cast
      have h4pow : (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) := by
        rw [pow_mul]; norm_num
      have h2_4m : (2 : ℂ) ^ (4 * m) = (2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ (2 * m) := by
        rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring]
      rw [mul_pow (2 : ℂ) (Real.pi : ℂ), one_div_pow, h4pow, h2_4m, pow_succ (2 : ℂ) (2 * m)]
      field_simp [hden_ne, hfact_ne, h2pow_ne, hw_ne, Complex.I_ne_zero]
    refine ⟨hasSum_real_of_complex_replicate (p := 4) (by omega) hq0 hq1 hprod_eq, ?_⟩
    refine (Complex.hasSum_re hsub_eval).congr_fun fun m ↦ ?_
    rw [Complex.ofReal_re]
  have heq := eq_of_hasSum_mul_pow_mul (s := 4) (by omega)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).1)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).2) k
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) heq

/-- Explicit evaluation of the multiple zeta value on a block of sixes $\{6\}^k$ for all
$k \in \mathbb{N}$:
$\zeta(\{6\}^k) = \frac{6 (2\pi)^{6k}}{(6k + 3)!}.$ -/
theorem multipleZeta_replicate_six (k : ℕ) :
    multipleZeta (List.replicate k 6) =
      6 * (2 * Real.pi) ^ (6 * k) / ((6 * k + 3).factorial : ℝ) := by
  set s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs3_sq : s3 ^ 2 = 3 := by
    dsimp only [s3]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set r₁ : ℂ := (1 + Complex.I * s3) / 2
  set r₂ : ℂ := (1 - Complex.I * s3) / 2
  have hr_sum : r₁ + r₂ = 1 := by dsimp only [r₁, r₂]; ring
  have hr_prod : r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]
    calc ((1 + Complex.I * s3) / 2) * ((1 - Complex.I * s3) / 2)
        = (1 - Complex.I ^ 2 * s3 ^ 2) / 4 := by ring
      _ = 1 := by rw [Complex.I_sq, hs3_sq]; norm_num
  have hr₁_ne : r₁ ≠ 0 := left_ne_zero_of_mul_eq_one hr_prod
  have hr₂_ne : r₂ ≠ 0 := right_ne_zero_of_mul_eq_one hr_prod
  have hseries : ∀ {q : ℝ}, 0 < q → q < 1 →
      let w : ℂ := Real.pi * (q : ℂ)
      let L : ℂ := Complex.sin w * Complex.sin (r₁ * w) * Complex.sin (r₂ * w) / w ^ 3
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 6)) * q ^ (6 * m)) L.re ∧
      HasSum (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3).factorial : ℝ))) *
          q ^ (6 * m)) L.re := by
    intro q hq0 hq1 w L
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hq_ne
    have hprod_eq : (∏' n : ℕ, (1 - (q : ℂ) ^ 6 / ((n + 1 : ℕ) : ℂ) ^ 6)) = L := by
      have hp0 := hasProd_one_sub_div_sq_sin hq_ne
      have hp1 := hasProd_one_sub_div_sq_sin (mul_ne_zero hr₁_ne hq_ne)
      have hp2 := hasProd_one_sub_div_sq_sin (mul_ne_zero hr₂_ne hq_ne)
      have hpm := (hp0.mul hp1).mul hp2
      have hfun : (fun n : ℕ ↦ (1 - (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (r₁ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (r₂ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) =
          fun n : ℕ ↦ 1 - (q : ℂ) ^ 6 / ((n + 1 : ℕ) : ℂ) ^ 6 := by
        ext n
        have hr_sq_sum : r₁ ^ 2 + r₂ ^ 2 = -1 := by
          calc r₁ ^ 2 + r₂ ^ 2 = (r₁ + r₂) ^ 2 - 2 * (r₁ * r₂) := by ring
            _ = -1 := by rw [hr_sum, hr_prod]; norm_num
        have hr_sq_prod : r₁ ^ 2 * r₂ ^ 2 = 1 := by rw [← mul_pow, hr_prod, one_pow]
        set u : ℂ := (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2
        have h1 : (r₁ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 = r₁ ^ 2 * u := by
          dsimp only [u]; rw [mul_pow]; ring
        have h2 : (r₂ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 = r₂ ^ 2 * u := by
          dsimp only [u]; rw [mul_pow]; ring
        have h3 : (q : ℂ) ^ 6 / ((n + 1 : ℕ) : ℂ) ^ 6 = u ^ 3 := by
          dsimp only [u]; rw [div_pow, ← pow_mul, ← pow_mul]
        rw [h1, h2, h3]
        calc (1 - u) * (1 - r₁ ^ 2 * u) * (1 - r₂ ^ 2 * u)
            = (1 - u) * (1 - (r₁ ^ 2 + r₂ ^ 2) * u + (r₁ ^ 2 * r₂ ^ 2) * u ^ 2) := by ring
          _ = 1 - u ^ 3 := by rw [hr_sq_sum, hr_sq_prod]; ring
      rw [hfun] at hpm
      refine hpm.tprod_eq.trans ?_
      have hw1 : (Real.pi : ℂ) * (r₁ * (q : ℂ)) = r₁ * w := by dsimp only [w]; ring
      have hw2 : (Real.pi : ℂ) * (r₂ * (q : ℂ)) = r₂ * w := by dsimp only [w]; ring
      rw [hw1, hw2]
      dsimp only [L]
      calc Complex.sin w / w * (Complex.sin (r₁ * w) / (r₁ * w)) *
              (Complex.sin (r₂ * w) / (r₂ * w))
          = Complex.sin w * Complex.sin (r₁ * w) * Complex.sin (r₂ * w) /
              ((r₁ * r₂) * w ^ 3) := by
                rw [div_mul_div_comm, div_mul_div_comm]; congr 1; ring
        _ = Complex.sin w * Complex.sin (r₁ * w) * Complex.sin (r₂ * w) / w ^ 3 := by
              rw [hr_prod, one_mul]
    have htrig : Complex.sin w * Complex.sin (r₁ * w) * Complex.sin (r₂ * w) =
        (Complex.sin (2 * r₁ * w) + Complex.sin (2 * r₂ * w) - Complex.sin (2 * w)) / 4 := by
      have hsin12 : Complex.sin (r₁ * w) * Complex.sin (r₂ * w) =
          (Complex.cos ((r₁ - r₂) * w) - Complex.cos w) / 2 := by
        rw [Complex.cos_sub_cos]
        have ha : ((r₁ - r₂) * w + w) / 2 = r₁ * w := by
          linear_combination w * hr_sum / 2
        have hb : ((r₁ - r₂) * w - w) / 2 = -(r₂ * w) := by
          linear_combination -w * hr_sum / 2
        rw [ha, hb, Complex.sin_neg]
        ring
      have hsin_cos : Complex.sin w * Complex.cos ((r₁ - r₂) * w) =
          (Complex.sin (2 * r₁ * w) + Complex.sin (2 * r₂ * w)) / 2 := by
        have hadd := Complex.sin_add w ((r₁ - r₂) * w)
        have hsub := Complex.sin_sub w ((r₁ - r₂) * w)
        have h1 : w + (r₁ - r₂) * w = 2 * r₁ * w := by linear_combination w * hr_sum
        have h2 : w - (r₁ - r₂) * w = 2 * r₂ * w := by linear_combination w * hr_sum
        rw [h1] at hadd
        rw [h2] at hsub
        linear_combination -(hadd + hsub) / 2
      have hsin_2w : Complex.sin w * Complex.cos w = Complex.sin (2 * w) / 2 := by
        rw [Complex.sin_two_mul]; ring
      calc Complex.sin w * Complex.sin (r₁ * w) * Complex.sin (r₂ * w)
          = Complex.sin w * (Complex.sin (r₁ * w) * Complex.sin (r₂ * w)) := by ring
        _ = (Complex.sin w * Complex.cos ((r₁ - r₂) * w) - Complex.sin w * Complex.cos w) / 2 := by
              rw [hsin12]; ring
        _ = (Complex.sin (2 * r₁ * w) + Complex.sin (2 * r₂ * w) - Complex.sin (2 * w)) / 4 := by
              rw [hsin_cos, hsin_2w]; ring
    set a : ℂ := 2 * r₁
    set b : ℂ := 2 * r₂
    have hab_sum : a + b = 2 := by dsimp only [a, b]; linear_combination 2 * hr_sum
    have hab_sq : a ^ 2 + b ^ 2 = -4 := by
      dsimp only [a, b]
      calc (2 * r₁) ^ 2 + (2 * r₂) ^ 2 = 4 * ((r₁ + r₂) ^ 2 - 2 * (r₁ * r₂)) := by ring
        _ = -4 := by rw [hr_sum, hr_prod]; norm_num
    have ha3 : a ^ 3 = -8 := by
      have ha_eq : a = 1 + Complex.I * s3 := by dsimp only [a, r₁]; ring
      rw [ha_eq]
      calc (1 + Complex.I * s3) ^ 3
          = 1 + 3 * Complex.I * s3 + 3 * Complex.I ^ 2 * s3 ^ 2 +
              Complex.I ^ 2 * Complex.I * s3 ^ 2 * s3 := by ring
        _ = -8 := by rw [Complex.I_sq, hs3_sq]; ring
    have hb3 : b ^ 3 = -8 := by
      have hb_eq : b = 1 - Complex.I * s3 := by dsimp only [b, r₂]; ring
      rw [hb_eq]
      calc (1 - Complex.I * s3) ^ 3
          = 1 - 3 * Complex.I * s3 + 3 * Complex.I ^ 2 * s3 ^ 2 -
              Complex.I ^ 2 * Complex.I * s3 ^ 2 * s3 := by ring
        _ = -8 := by rw [Complex.I_sq, hs3_sq]; ring
    have hsin_comb : HasSum
        (fun n : ℕ ↦ (-1 : ℂ) ^ n *
          (a ^ (2 * n + 1) + b ^ (2 * n + 1) - (2 : ℂ) ^ (2 * n + 1)) * w ^ (2 * n + 1) /
            ((2 * n + 1).factorial : ℂ) / (4 * w ^ 3)) L := by
      have hL : (Complex.sin (a * w) + Complex.sin (b * w) - Complex.sin (2 * w)) /
          (4 * w ^ 3) = L := by
        dsimp only [L, a, b]; rw [htrig]; ring
      rw [← hL]
      refine ((((Complex.hasSum_sin (a * w)).add (Complex.hasSum_sin (b * w))).sub
        (Complex.hasSum_sin (2 * w))).div_const (4 * w ^ 3)).congr_fun fun n ↦ ?_
      rw [mul_pow a w, mul_pow b w, mul_pow (2 : ℂ) w]
      ring
    have hzero : ∀ n : ℕ, n % 3 ≠ 1 →
        (-1 : ℂ) ^ n *
          (a ^ (2 * n + 1) + b ^ (2 * n + 1) - (2 : ℂ) ^ (2 * n + 1)) * w ^ (2 * n + 1) /
            ((2 * n + 1).factorial : ℂ) / (4 * w ^ 3) = 0 := by
      intro n hn
      have hcoeff : a ^ (2 * n + 1) + b ^ (2 * n + 1) - (2 : ℂ) ^ (2 * n + 1) = 0 := by
        have hmod : n % 3 = 0 ∨ n % 3 = 2 := by omega
        rcases hmod with h0 | h2
        · set m := n / 3
          have hn_eq : 2 * n + 1 = 3 * (2 * m) + 1 := by omega
          rw [hn_eq, pow_succ a, pow_succ b, pow_succ (2 : ℂ),
            pow_mul a 3, pow_mul b 3, pow_mul (2 : ℂ) 3, ha3, hb3]
          have h23 : (2 : ℂ) ^ 3 = 8 := by norm_num
          have hneg8 : (-8 : ℂ) ^ (2 * m) = (8 : ℂ) ^ (2 * m) := by
            rw [pow_mul, pow_mul]; norm_num
          rw [h23, hneg8]
          linear_combination (8 : ℂ) ^ (2 * m) * hab_sum
        · set m := n / 3
          have hn_eq : 2 * n + 1 = 3 * (2 * m + 1) + 2 := by omega
          rw [hn_eq, pow_add a, pow_add b, pow_add (2 : ℂ),
            pow_mul a 3, pow_mul b 3, pow_mul (2 : ℂ) 3, ha3, hb3]
          have h23 : (2 : ℂ) ^ 3 = 8 := by norm_num
          have hneg8 : (-8 : ℂ) ^ (2 * m + 1) = -((8 : ℂ) ^ (2 * m + 1)) := by
            rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
          rw [h23, hneg8]
          linear_combination -((8 : ℂ) ^ (2 * m + 1)) * hab_sq
      rw [hcoeff, mul_zero, zero_mul, zero_div, zero_div]
    have hsub := hasSum_of_support_subset_mul_add (d := 3) (r := 1) (by omega) hsin_comb hzero
    have hsub_eval : HasSum
        (fun m : ℕ ↦
          (((((-1 : ℝ) ^ m * (6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3).factorial : ℝ))) *
            q ^ (6 * m) : ℝ)) : ℂ)) L := by
      refine hsub.congr_fun fun m ↦ ?_
      have hexp : 2 * (3 * m + 1) + 1 = 6 * m + 3 := by ring
      have hexp3 : 6 * m + 3 = 3 * (2 * m + 1) := by ring
      have hneg : (-1 : ℂ) ^ (3 * m + 1) = -((-1 : ℂ) ^ m) := by
        rw [pow_succ, pow_mul]
        have h3 : (-1 : ℂ) ^ 3 = -1 := by norm_num
        rw [h3]; ring
      have hcoeff : a ^ (6 * m + 3) + b ^ (6 * m + 3) - (2 : ℂ) ^ (6 * m + 3) =
          -3 * (2 : ℂ) ^ (6 * m + 3) := by
        rw [hexp3, pow_mul a 3, pow_mul b 3, pow_mul (2 : ℂ) 3, ha3, hb3]
        have h23 : (2 : ℂ) ^ 3 = 8 := by norm_num
        have hneg8 : (-8 : ℂ) ^ (2 * m + 1) = -((8 : ℂ) ^ (2 * m + 1)) := by
          rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
        rw [h23, hneg8]
        ring
      rw [hexp, hneg, hcoeff]
      have hw_pow : w ^ (6 * m + 3) = w ^ 3 * ((Real.pi : ℂ) ^ (6 * m) * (q : ℂ) ^ (6 * m)) := by
        dsimp only [w]; rw [pow_add, mul_pow]; ring
      rw [hw_pow]
      have h4w_ne : (4 : ℂ) * w ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hw_ne)
      have hfact_ne : (((6 * m + 3).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [pow_add (2 : ℂ) (6 * m) 3, mul_pow (2 : ℂ) (Real.pi : ℂ)]
      field_simp [h4w_ne, hfact_ne, hw_ne]
      ring
    refine ⟨hasSum_real_of_complex_replicate (p := 6) (by omega) hq0 hq1 hprod_eq, ?_⟩
    refine (Complex.hasSum_re hsub_eval).congr_fun fun m ↦ ?_
    rw [Complex.ofReal_re]
  have heq := eq_of_hasSum_mul_pow_mul (s := 6) (by omega)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).1)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).2) k
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) heq

private lemma pair_quad_pow_eval {a b c : ℂ} (ha : a ^ 2 = c * (1 + Complex.I))
    (hb : b ^ 2 = c * (1 - Complex.I)) :
    (∀ n : ℕ, n % 4 ≠ 2 →
      a ^ (2 * n) + (Complex.I * a) ^ (2 * n) - b ^ (2 * n) - (Complex.I * b) ^ (2 * n) = 0) ∧
    (∀ m : ℕ,
      a ^ (2 * (4 * m + 2)) + (Complex.I * a) ^ (2 * (4 * m + 2)) -
        b ^ (2 * (4 * m + 2)) - (Complex.I * b) ^ (2 * (4 * m + 2)) =
      4 * (-1 : ℂ) ^ m * Complex.I * (2 * c ^ 2) ^ (2 * m + 1)) := by
  have ha4 : a ^ 4 = 2 * Complex.I * c ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = (c * (1 + Complex.I)) ^ 2 := by rw [ha]
      _ = c ^ 2 * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = 2 * Complex.I * c ^ 2 := by rw [Complex.I_sq]; ring
  have hb4 : b ^ 4 = -(2 * Complex.I * c ^ 2) := by
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = (c * (1 - Complex.I)) ^ 2 := by rw [hb]
      _ = c ^ 2 * (1 - 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = -(2 * Complex.I * c ^ 2) := by rw [Complex.I_sq]; ring
  have hfact : ∀ n : ℕ,
      a ^ (2 * n) + (Complex.I * a) ^ (2 * n) - b ^ (2 * n) - (Complex.I * b) ^ (2 * n) =
        (1 + (-1 : ℂ) ^ n) * (a ^ (2 * n) - b ^ (2 * n)) := by
    intro n
    have hI2n : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
      rw [pow_mul, Complex.I_sq]
    rw [mul_pow, mul_pow, hI2n]
    ring
  refine ⟨fun n hn ↦ ?_, fun m ↦ ?_⟩
  · rw [hfact n]
    have hmod : n % 2 = 1 ∨ n % 4 = 0 := by omega
    rcases hmod with hodd | h0
    · have hne : n = 2 * (n / 2) + 1 := by omega
      rw [hne, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    · set m := n / 4
      have h2n : 2 * n = 4 * (2 * m) := by omega
      rw [h2n, pow_mul a 4, pow_mul b 4, ha4, hb4, pow_mul _ 2, pow_mul _ 2, neg_sq]
      ring
  · rw [hfact (4 * m + 2)]
    have h1 : (1 + (-1 : ℂ) ^ (4 * m + 2)) = 2 := by
      have : 4 * m + 2 = 2 * (2 * m + 1) := by ring
      rw [this, pow_mul, neg_one_sq, one_pow]
      norm_num
    have h2 : 2 * (4 * m + 2) = 4 * (2 * m + 1) := by ring
    rw [h1, h2, pow_mul, pow_mul, ha4, hb4]
    have hneg_odd : (-(2 * Complex.I * c ^ 2)) ^ (2 * m + 1) =
        -((2 * Complex.I * c ^ 2) ^ (2 * m + 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    rw [hneg_odd]
    have hIpow : Complex.I ^ (2 * m + 1) = (-1 : ℂ) ^ m * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    calc 2 * ((2 * Complex.I * c ^ 2) ^ (2 * m + 1) - -((2 * Complex.I * c ^ 2) ^ (2 * m + 1)))
        = 4 * (Complex.I * (2 * c ^ 2)) ^ (2 * m + 1) := by ring
      _ = 4 * (-1 : ℂ) ^ m * Complex.I * (2 * c ^ 2) ^ (2 * m + 1) := by
          rw [mul_pow, hIpow]; ring

/-- Explicit evaluation of the multiple zeta value on a block of eights $\{8\}^k$ for all
$k \in \mathbb{N}$:
$\zeta(\{8\}^k) = \frac{\pi^{8k}}{(8k + 4)!}\,2^{8k + 3}
  \left(\left(1 + \frac{1}{\sqrt{2}}\right)^{4k + 2}
    + \left(1 - \frac{1}{\sqrt{2}}\right)^{4k + 2}\right).$ -/
theorem multipleZeta_replicate_eight (k : ℕ) :
    multipleZeta (List.replicate k 8) =
      Real.pi ^ (8 * k) / ((8 * k + 4).factorial : ℝ) * 2 ^ (8 * k + 3) *
        ((1 + 1 / Real.sqrt 2) ^ (4 * k + 2) + (1 - 1 / Real.sqrt 2) ^ (4 * k + 2)) := by
  set s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2_sq : s2 ^ 2 = 2 := by
    dsimp only [s2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs2_ne : s2 ≠ 0 := fun h0 ↦ by
    have : (2 : ℂ) = 0 := by rw [← hs2_sq, h0, zero_pow (by decide)]
    norm_num at this
  set r₂ : ℂ := (1 + Complex.I) / s2
  set r₃ : ℂ := (1 - Complex.I) / s2
  have hr₂_sq : r₂ ^ 2 = Complex.I := by
    dsimp only [r₂]
    rw [div_pow, add_sq, Complex.I_sq, hs2_sq]
    ring
  have hr₃_sq : r₃ ^ 2 = -Complex.I := by
    dsimp only [r₃]
    rw [div_pow, sub_sq, Complex.I_sq, hs2_sq]
    ring
  have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ by
    have : Complex.I = 0 := by rw [← hr₂_sq, h0, zero_pow (by decide)]
    exact Complex.I_ne_zero this
  have hr₃_ne : r₃ ≠ 0 := fun h0 ↦ by
    have : -Complex.I = 0 := by rw [← hr₃_sq, h0, zero_pow (by decide)]
    exact Complex.I_ne_zero (neg_eq_zero.mp this)
  have hr23 : r₂ * r₃ = 1 := by
    dsimp only [r₂, r₃]
    calc ((1 + Complex.I) / s2) * ((1 - Complex.I) / s2)
        = (1 - Complex.I ^ 2) / s2 ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, hs2_sq]; norm_num
  set α : ℂ := 1 + (s2 - 1) * Complex.I
  set β : ℂ := 1 - (s2 - 1) * Complex.I
  set γ : ℂ := (1 + s2) + Complex.I
  set δ : ℂ := (1 + s2) - Complex.I
  have hα_sq : α ^ 2 = (2 * (s2 - 1)) * (1 + Complex.I) := by
    dsimp only [α]
    calc (1 + (s2 - 1) * Complex.I) ^ 2
        = 1 + 2 * (s2 - 1) * Complex.I + (s2 ^ 2 - 2 * s2 + 1) * Complex.I ^ 2 := by ring
      _ = (2 * (s2 - 1)) * (1 + Complex.I) := by rw [hs2_sq, Complex.I_sq]; ring
  have hβ_sq : β ^ 2 = (2 * (s2 - 1)) * (1 - Complex.I) := by
    dsimp only [β]
    calc (1 - (s2 - 1) * Complex.I) ^ 2
        = 1 - 2 * (s2 - 1) * Complex.I + (s2 ^ 2 - 2 * s2 + 1) * Complex.I ^ 2 := by ring
      _ = (2 * (s2 - 1)) * (1 - Complex.I) := by rw [hs2_sq, Complex.I_sq]; ring
  have hγ_sq : γ ^ 2 = (2 * (1 + s2)) * (1 + Complex.I) := by
    dsimp only [γ]
    calc ((1 + s2) + Complex.I) ^ 2
        = (1 + 2 * s2 + s2 ^ 2) + 2 * (1 + s2) * Complex.I + Complex.I ^ 2 := by ring
      _ = (2 * (1 + s2)) * (1 + Complex.I) := by rw [hs2_sq, Complex.I_sq]; ring
  have hδ_sq : δ ^ 2 = (2 * (1 + s2)) * (1 - Complex.I) := by
    dsimp only [δ]
    calc ((1 + s2) - Complex.I) ^ 2
        = (1 + 2 * s2 + s2 ^ 2) - 2 * (1 + s2) * Complex.I + Complex.I ^ 2 := by ring
      _ = (2 * (1 + s2)) * (1 - Complex.I) := by rw [hs2_sq, Complex.I_sq]; ring
  have hV := pair_quad_pow_eval hα_sq hβ_sq
  have hU := pair_quad_pow_eval hγ_sq hδ_sq
  have hseries : ∀ {q : ℝ}, 0 < q → q < 1 →
      let w : ℂ := Real.pi * (q : ℂ)
      let L : ℂ := Complex.sin w * Complex.sin (Complex.I * w) *
        Complex.sin (r₂ * w) * Complex.sin (r₃ * w) / (Complex.I * w ^ 4)
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 8)) * q ^ (8 * m)) L.re ∧
      HasSum (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (Real.pi ^ (8 * m) / ((8 * m + 4).factorial : ℝ) * 2 ^ (8 * m + 3) *
          ((1 + 1 / Real.sqrt 2) ^ (4 * m + 2) + (1 - 1 / Real.sqrt 2) ^ (4 * m + 2)))) *
          q ^ (8 * m)) L.re := by
    intro q hq0 hq1 w L
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hq_ne
    have hprod_eq : (∏' n : ℕ, (1 - (q : ℂ) ^ 8 / ((n + 1 : ℕ) : ℂ) ^ 8)) = L := by
      have hp0 := hasProd_one_sub_div_sq_sin hq_ne
      have hp1 := hasProd_one_sub_div_sq_sin (mul_ne_zero Complex.I_ne_zero hq_ne)
      have hp2 := hasProd_one_sub_div_sq_sin (mul_ne_zero hr₂_ne hq_ne)
      have hp3 := hasProd_one_sub_div_sq_sin (mul_ne_zero hr₃_ne hq_ne)
      have hpm := ((hp0.mul hp1).mul hp2).mul hp3
      have hfun : (fun n : ℕ ↦ (1 - (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (Complex.I * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (r₂ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) *
            (1 - (r₃ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2)) =
          fun n : ℕ ↦ 1 - (q : ℂ) ^ 8 / ((n + 1 : ℕ) : ℂ) ^ 8 := by
        ext n
        set u : ℂ := (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2
        have h1 : (Complex.I * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 = -u := by
          dsimp only [u]; rw [mul_pow, Complex.I_sq]; ring
        have h2 : (r₂ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 = Complex.I * u := by
          dsimp only [u]; rw [mul_pow, hr₂_sq]; ring
        have h3 : (r₃ * (q : ℂ)) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 = -Complex.I * u := by
          dsimp only [u]; rw [mul_pow, hr₃_sq]; ring
        have h4 : (q : ℂ) ^ 8 / ((n + 1 : ℕ) : ℂ) ^ 8 = u ^ 4 := by
          dsimp only [u]; rw [div_pow, ← pow_mul, ← pow_mul]
        rw [h1, h2, h3, h4]
        calc (1 - u) * (1 - -u) * (1 - Complex.I * u) * (1 - -Complex.I * u)
            = (1 - u ^ 2) * (1 - Complex.I ^ 2 * u ^ 2) := by ring
          _ = 1 - u ^ 4 := by rw [Complex.I_sq]; ring
      rw [hfun] at hpm
      refine hpm.tprod_eq.trans ?_
      have hw1 : (Real.pi : ℂ) * (Complex.I * (q : ℂ)) = Complex.I * w := by dsimp only [w]; ring
      have hw2 : (Real.pi : ℂ) * (r₂ * (q : ℂ)) = r₂ * w := by dsimp only [w]; ring
      have hw3 : (Real.pi : ℂ) * (r₃ * (q : ℂ)) = r₃ * w := by dsimp only [w]; ring
      rw [hw1, hw2, hw3]
      dsimp only [L]
      calc Complex.sin w / w * (Complex.sin (Complex.I * w) / (Complex.I * w)) *
              (Complex.sin (r₂ * w) / (r₂ * w)) * (Complex.sin (r₃ * w) / (r₃ * w))
          = Complex.sin w * Complex.sin (Complex.I * w) * Complex.sin (r₂ * w) *
              Complex.sin (r₃ * w) / (Complex.I * (r₂ * r₃) * w ^ 4) := by
                rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]; congr 1; ring
        _ = Complex.sin w * Complex.sin (Complex.I * w) * Complex.sin (r₂ * w) *
              Complex.sin (r₃ * w) / (Complex.I * w ^ 4) := by rw [hr23, mul_one]
    have htrig :
        Complex.sin w * Complex.sin (Complex.I * w) *
          Complex.sin (r₂ * w) * Complex.sin (r₃ * w) =
        ((Complex.cos (α * w) + Complex.cos (Complex.I * α * w) -
            Complex.cos (β * w) - Complex.cos (Complex.I * β * w)) +
          (Complex.cos (γ * w) + Complex.cos (Complex.I * γ * w) -
            Complex.cos (δ * w) - Complex.cos (Complex.I * δ * w))) / 8 := by
      have hsin01 : Complex.sin w * Complex.sin (Complex.I * w) =
          (Complex.cos ((1 - Complex.I) * w) - Complex.cos ((1 + Complex.I) * w)) / 2 := by
        rw [Complex.cos_sub_cos]
        have ha : ((1 - Complex.I) * w + (1 + Complex.I) * w) / 2 = w := by ring
        have hb : ((1 - Complex.I) * w - (1 + Complex.I) * w) / 2 = -(Complex.I * w) := by ring
        rw [ha, hb, Complex.sin_neg]; ring
      have hsin23 : Complex.sin (r₂ * w) * Complex.sin (r₃ * w) =
          (Complex.cos (Complex.I * s2 * w) - Complex.cos (s2 * w)) / 2 := by
        rw [Complex.cos_sub_cos]
        have hsum23 : r₂ + r₃ = s2 := by
          dsimp only [r₂, r₃]
          rw [← add_div, show (1 + Complex.I) + (1 - Complex.I) = s2 * s2 by
              linear_combination -hs2_sq,
            mul_div_cancel_right₀ s2 hs2_ne]
        have hsub23 : r₂ - r₃ = Complex.I * s2 := by
          dsimp only [r₂, r₃]
          rw [← sub_div, show (1 + Complex.I) - (1 - Complex.I) = Complex.I * s2 * s2 by
              linear_combination -Complex.I * hs2_sq,
            mul_div_cancel_right₀ _ hs2_ne]
        have ha : (Complex.I * s2 * w + s2 * w) / 2 = r₂ * w := by
          calc (Complex.I * s2 * w + s2 * w) / 2 = ((r₂ - r₃) + (r₂ + r₃)) * w / 2 := by
                rw [hsum23, hsub23]; ring
            _ = r₂ * w := by ring
        have hb : (Complex.I * s2 * w - s2 * w) / 2 = -(r₃ * w) := by
          calc (Complex.I * s2 * w - s2 * w) / 2 = ((r₂ - r₃) - (r₂ + r₃)) * w / 2 := by
                rw [hsum23, hsub23]; ring
            _ = -(r₃ * w) := by ring
        rw [ha, hb, Complex.sin_neg]; ring
      have hcc : ∀ x y : ℂ,
          Complex.cos x * Complex.cos y = (Complex.cos (x + y) + Complex.cos (x - y)) / 2 := by
        intro x y
        have h1 := Complex.cos_add x y
        have h2 := Complex.cos_sub x y
        linear_combination -(h1 + h2) / 2
      have hc1 : Complex.cos ((1 - Complex.I) * w) * Complex.cos (Complex.I * s2 * w) =
          (Complex.cos (α * w) + Complex.cos (Complex.I * γ * w)) / 2 := by
        rw [hcc]
        have hplus : (1 - Complex.I) * w + Complex.I * s2 * w = α * w := by dsimp only [α]; ring
        have hminus : (1 - Complex.I) * w - Complex.I * s2 * w = -(Complex.I * γ * w) := by
          dsimp only [γ]; linear_combination w * Complex.I_sq
        rw [hplus, hminus, Complex.cos_neg]
      have hc2 : Complex.cos ((1 - Complex.I) * w) * Complex.cos (s2 * w) =
          (Complex.cos (δ * w) + Complex.cos (Complex.I * β * w)) / 2 := by
        rw [hcc]
        have hplus : (1 - Complex.I) * w + s2 * w = δ * w := by dsimp only [δ]; ring
        have hminus : (1 - Complex.I) * w - s2 * w = -(Complex.I * β * w) := by
          dsimp only [β]; linear_combination -w * (s2 - 1) * Complex.I_sq
        rw [hplus, hminus, Complex.cos_neg]
      have hc3 : Complex.cos ((1 + Complex.I) * w) * Complex.cos (Complex.I * s2 * w) =
          (Complex.cos (Complex.I * δ * w) + Complex.cos (β * w)) / 2 := by
        rw [hcc]
        have hplus : (1 + Complex.I) * w + Complex.I * s2 * w = Complex.I * δ * w := by
          dsimp only [δ]; linear_combination w * Complex.I_sq
        have hminus : (1 + Complex.I) * w - Complex.I * s2 * w = β * w := by dsimp only [β]; ring
        rw [hplus, hminus]
      have hc4 : Complex.cos ((1 + Complex.I) * w) * Complex.cos (s2 * w) =
          (Complex.cos (γ * w) + Complex.cos (Complex.I * α * w)) / 2 := by
        rw [hcc]
        have hplus : (1 + Complex.I) * w + s2 * w = γ * w := by dsimp only [γ]; ring
        have hminus : (1 + Complex.I) * w - s2 * w = Complex.I * α * w := by
          dsimp only [α]; linear_combination -w * (s2 - 1) * Complex.I_sq
        rw [hplus, hminus]
      calc Complex.sin w * Complex.sin (Complex.I * w) *
              Complex.sin (r₂ * w) * Complex.sin (r₃ * w)
          = (Complex.sin w * Complex.sin (Complex.I * w)) *
              (Complex.sin (r₂ * w) * Complex.sin (r₃ * w)) := by ring
        _ = (Complex.cos ((1 - Complex.I) * w) * Complex.cos (Complex.I * s2 * w) -
              Complex.cos ((1 - Complex.I) * w) * Complex.cos (s2 * w) -
              Complex.cos ((1 + Complex.I) * w) * Complex.cos (Complex.I * s2 * w) +
              Complex.cos ((1 + Complex.I) * w) * Complex.cos (s2 * w)) / 4 := by
            rw [hsin01, hsin23]; ring
        _ = ((Complex.cos (α * w) + Complex.cos (Complex.I * α * w) -
                Complex.cos (β * w) - Complex.cos (Complex.I * β * w)) +
              (Complex.cos (γ * w) + Complex.cos (Complex.I * γ * w) -
                Complex.cos (δ * w) - Complex.cos (Complex.I * δ * w))) / 8 := by
            rw [hc1, hc2, hc3, hc4]; ring
    let term : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ n *
        ((α ^ (2 * n) + (Complex.I * α) ^ (2 * n) - β ^ (2 * n) - (Complex.I * β) ^ (2 * n)) +
          (γ ^ (2 * n) + (Complex.I * γ) ^ (2 * n) - δ ^ (2 * n) - (Complex.I * δ) ^ (2 * n))) *
        w ^ (2 * n) / ((2 * n).factorial : ℂ) / (8 * (Complex.I * w ^ 4))
    have hcos_all : HasSum term L := by
      have hL : ((Complex.cos (α * w) + Complex.cos (Complex.I * α * w) -
            Complex.cos (β * w) - Complex.cos (Complex.I * β * w)) +
          (Complex.cos (γ * w) + Complex.cos (Complex.I * γ * w) -
            Complex.cos (δ * w) - Complex.cos (Complex.I * δ * w))) /
          (8 * (Complex.I * w ^ 4)) = L := by
        dsimp only [L]; rw [htrig]; ring
      rw [← hL]
      have h1 := (((Complex.hasSum_cos (α * w)).add (Complex.hasSum_cos (Complex.I * α * w))).sub
        (Complex.hasSum_cos (β * w))).sub (Complex.hasSum_cos (Complex.I * β * w))
      have h2 := (((Complex.hasSum_cos (γ * w)).add (Complex.hasSum_cos (Complex.I * γ * w))).sub
        (Complex.hasSum_cos (δ * w))).sub (Complex.hasSum_cos (Complex.I * δ * w))
      refine ((h1.add h2).div_const (8 * (Complex.I * w ^ 4))).congr_fun fun n ↦ ?_
      dsimp only [term]
      rw [mul_pow α, mul_pow (Complex.I * α), mul_pow β, mul_pow (Complex.I * β),
        mul_pow γ, mul_pow (Complex.I * γ), mul_pow δ, mul_pow (Complex.I * δ)]
      ring
    have hzero : ∀ n : ℕ, n % 4 ≠ 2 → term n = 0 := by
      intro n hn
      dsimp only [term]
      rw [hV.1 n hn, hU.1 n hn, add_zero, mul_zero, zero_mul, zero_div, zero_div]
    have hsub := hasSum_of_support_subset_mul_add (d := 4) (r := 2) (by omega) hcos_all hzero
    have hsub_eval : HasSum
        (fun m : ℕ ↦
          (((((-1 : ℝ) ^ m * (Real.pi ^ (8 * m) / ((8 * m + 4).factorial : ℝ) * 2 ^ (8 * m + 3) *
            ((1 + 1 / Real.sqrt 2) ^ (4 * m + 2) + (1 - 1 / Real.sqrt 2) ^ (4 * m + 2)))) *
            q ^ (8 * m) : ℝ)) : ℂ)) L := by
      refine hsub.congr_fun fun m ↦ ?_
      dsimp only [term]
      rw [hV.2 m, hU.2 m]
      have hexp : 2 * (4 * m + 2) = 8 * m + 4 := by ring
      have hneg : (-1 : ℂ) ^ (4 * m + 2) = 1 := by
        have : 4 * m + 2 = 2 * (2 * m + 1) := by ring
        rw [this, pow_mul, neg_one_sq, one_pow]
      have hcv : 2 * (2 * (s2 - 1)) ^ 2 = 16 * (1 - 1 / s2) ^ 2 := by
        have hrel : s2 - 1 = s2 * (1 - 1 / s2) := by field_simp [hs2_ne]
        rw [hrel, mul_pow, mul_pow, hs2_sq]
        ring
      have hcu : 2 * (2 * (1 + s2)) ^ 2 = 16 * (1 + 1 / s2) ^ 2 := by
        have hrel : 1 + s2 = s2 * (1 + 1 / s2) := by field_simp [hs2_ne]; ring
        rw [hrel, mul_pow, mul_pow, hs2_sq]
        ring
      rw [hexp, hneg, one_mul, hcv, hcu, mul_pow (16 : ℂ), mul_pow (16 : ℂ), ← pow_mul, ← pow_mul]
      have h2_pow : (16 : ℂ) ^ (2 * m + 1) = (2 : ℂ) ^ (8 * m + 4) := by
        have h16 : (16 : ℂ) = (2 : ℂ) ^ 4 := by norm_num
        rw [h16, ← pow_mul, show 4 * (2 * m + 1) = 8 * m + 4 by ring]
      have h4m2 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      rw [h2_pow, h4m2]
      have hw_pow : w ^ (8 * m + 4) = w ^ 4 * ((Real.pi : ℂ) ^ (8 * m) * (q : ℂ) ^ (8 * m)) := by
        dsimp only [w]; rw [pow_add, mul_pow]; ring
      rw [hw_pow]
      have h8w_ne : (8 : ℂ) * (Complex.I * w ^ 4) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 4 hw_ne))
      have hfact_ne : (((8 * m + 4).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      have h2split : (2 : ℂ) ^ (8 * m + 4) = 2 * (2 : ℂ) ^ (8 * m + 3) := by
        rw [pow_succ']
      rw [h2split]
      field_simp [h8w_ne, hfact_ne, hw_ne, Complex.I_ne_zero]
      ring
    refine ⟨hasSum_real_of_complex_replicate (p := 8) (by omega) hq0 hq1 hprod_eq, ?_⟩
    refine (Complex.hasSum_re hsub_eval).congr_fun fun m ↦ ?_
    rw [Complex.ofReal_re]
  have heq := eq_of_hasSum_mul_pow_mul (s := 8) (by omega)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).1)
    (fun hq0 hq1 ↦ (hseries hq0 hq1).2) k
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) heq

end ExplicitBlockEvaluations

section DepthOneSpecializations

/-- Depth-$1$ specialization of `MultipleZeta.multipleZeta_replicate_four`:
$\zeta(4) = \pi^4 / 90$. -/
theorem multipleZeta_replicate_four_one : multipleZeta [4] = Real.pi ^ 4 / 90 := by
  have h := multipleZeta_replicate_four 1
  simp only [List.replicate_succ, List.replicate_zero] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- Depth-$1$ specialization of `MultipleZeta.multipleZeta_replicate_six`:
$\zeta(6) = \pi^6 / 945$. -/
theorem multipleZeta_replicate_six_one : multipleZeta [6] = Real.pi ^ 6 / 945 := by
  have h := multipleZeta_replicate_six 1
  simp only [List.replicate_succ, List.replicate_zero] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- Depth-$1$ specialization of `MultipleZeta.multipleZeta_replicate_eight`:
$\zeta(8) = \pi^8 / 9450$. -/
theorem multipleZeta_replicate_eight_one : multipleZeta [8] = Real.pi ^ 8 / 9450 := by
  have h := multipleZeta_replicate_eight 1
  simp only [List.replicate_succ, List.replicate_zero] at h
  rw [h]
  set x : ℝ := 1 / Real.sqrt 2
  have hx2 : x ^ 2 = 1 / 2 := by
    dsimp only [x]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsum : (1 + x) ^ 6 + (1 - x) ^ 6 = 99 / 4 := by
    calc (1 + x) ^ 6 + (1 - x) ^ 6
        = 2 + 30 * x ^ 2 + 30 * (x ^ 2) ^ 2 + 2 * (x ^ 2) ^ 3 := by ring
      _ = 99 / 4 := by rw [hx2]; norm_num
  rw [hsum]
  norm_num [Nat.factorial]
  ring

end DepthOneSpecializations

end MultipleZeta
