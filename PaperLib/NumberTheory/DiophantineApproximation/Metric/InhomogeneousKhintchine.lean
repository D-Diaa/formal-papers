/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.RectangleUbiquity
public import PaperLib.MeasureTheory.Geometric.LinearFormsPacking
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.CoprimeIntervalOverlap

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Szüsz's Inhomogeneous Khintchine Theorem and the Inhomogeneous Duffin–Schaeffer Conjecture

This module proves Szüsz's one-dimensional inhomogeneous Khintchine theorem with coprimality
($\gcd(p, q) = 1$) together with its convergent Borel–Cantelli counterpart under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and states the canonical open-conjecture
predicate for the inhomogeneous Duffin–Schaeffer conjecture for systems of linear forms:

- **Dyadic shifted-ball density and local rectangle ubiquity**
  (`PaperLib.DiophantineApproximation.exists_ball_union_measure_ge_dyadic`,
  `PaperLib.DiophantineApproximation.dyadicInhomCoprimeCenters`,
  `PaperLib.DiophantineApproximation.isLocallyUbiquitousRect_dyadicInhomCoprimeCenters`): combining
  the coprime interval sieve and pairwise overlap multiplicity bounds from
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.CoprimeIntervalOverlap` with greedy ball
  packing shows that dyadic shifted coprime balls cover a uniform positive measure fraction of
  every bounded open interval.
- **Szüsz's full-measure theorem and convergent counterpart**
  (`PaperLib.DiophantineApproximation.volume_inhomCoprimeApproximableSet_inter_Icc_eq_one`,
  `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet`,
  `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet_of_antitone`,
  `PaperLib.DiophantineApproximation.volume_inhomCoprimeApproximableSet_eq_zero_of_summable`):
  for every shift $y \in \mathbb{R}$ and every nonnegative $b : \mathbb{N} \to \mathbb{R}$ antitone
  on $[1, \infty)$ with $\sum_{q \ge 1} q b(q) = \infty$, the set
  `inhomCoprimeApproximableSet y (fun q ↦ q * b q)` has Lebesgue measure $1$ in $[0, 1]$ and full
  measure on $\mathbb{R}$; conversely, whenever $\sum_{q} \theta(q)$ converges,
  `inhomCoprimeApproximableSet y θ` has Lebesgue measure $0$.
- **Harmonic specialization, point exclusions, and divergence sharpness**: full-measure harmonic
  approximation (`PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet_div_const`),
  explicit point exclusions showing that full-measure Szüsz sets are proper subsets of
  $\mathbb{R}$, and an antitone convergent witness showing sharpness of the divergence hypothesis.
- **Canonical open conjecture**
  (`PaperLib.DiophantineApproximation.InhomogeneousDuffinSchaefferLinearFormsConjecture`): the
  inhomogeneous Duffin–Schaeffer conjecture for systems of linear forms in $n \in \{1, 2\}$
  variables and $m \ge 1$ forms, together with `_def`, `_iff`, and one-dimensional conditional
  specialization bridges to `DiophantineApproximation.inhomCoprimeApproximableSet`.

## Main definitions

- `PaperLib.DiophantineApproximation.dyadicInhomCoprimeCenters`: dyadic family of one-dimensional
  shifted coprime resonant centres $(p + y) / q$ with $q \in (2^k, 2^{k+1}]$ and $\gcd(p, q) = 1$.
- `PaperLib.DiophantineApproximation.InhomogeneousDuffinSchaefferLinearFormsConjecture`: the open
  inhomogeneous Duffin–Schaeffer conjecture for systems of linear forms in $n \in \{1, 2\}$
  variables and $m \ge 1$ forms.

## Main results

- `PaperLib.DiophantineApproximation.exists_ball_union_measure_ge_dyadic`,
  `PaperLib.DiophantineApproximation.isLocallyUbiquitousRect_dyadicInhomCoprimeCenters`: uniform
  dyadic shifted-ball measure density and local rectangle ubiquity.
- `PaperLib.DiophantineApproximation.volume_inhomCoprimeApproximableSet_inter_Icc_eq_one`,
  `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet`,
  `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet_of_antitone`: Szüsz's
  inhomogeneous Khintchine theorem with coprimality on $[0, 1]$ and $\mathbb{R}$.
- In `PaperLib.DiophantineApproximation`:
  `volume_inhomCoprimeApproximableSet_inter_Icc_eq_zero_of_summable`,
  `volume_inhomCoprimeApproximableSet_eq_zero_of_summable`:
  convergent inhomogeneous coprime Borel–Cantelli theorem.
- In `PaperLib.DiophantineApproximation`:
  `ae_mem_inhomCoprimeApproximableSet_div_const`,
  `notMem_inhomCoprimeApproximableSet_half_div_four`,
  `notMem_inhomCoprimeApproximableSet_zero_div_two`,
  `exists_antitone_summable_volume_inhomCoprimeApproximableSet_eq_zero`:
  harmonic specialization, explicit point exclusions, and divergence sharpness.
- `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet_or_neg_of_conjecture`,
  `PaperLib.DiophantineApproximation.ae_mem_inhomCoprimeApproximableSet_zero_of_conjecture`:
  one-dimensional conditional specializations of
  `InhomogeneousDuffinSchaefferLinearFormsConjecture`.

## References

- P. Szüsz, "Über die metrische Theorie der diophantischen Approximation",
  *Acta Math. Acad. Sci. Hungar.* **9** (1958), 177–193, `doi:10.1007/bf02023871`.
- V. Beresnevich, D. Dickinson, and S. Velani, "Measure theoretic laws for lim sup sets",
  *Mem. Amer. Math. Soc.* **179** (2006), no. 846, `doi:10.1090/memo/0846`.
- D. Allen and F. A. Ramírez, "Inhomogeneous approximation for systems of linear forms with
  primitivity constraints", *Math. Z.* **308** (2024), Conjecture 1,
  `doi:10.1007/s00209-024-03639-w`.
- G. Harman, *Metric Number Theory*, London Mathematical Society Monographs, Oxford University
  Press, 1998, `doi:10.1093/oso/9780198500834.001.0001`.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer, 1980,
  `doi:10.1007/bfb0087376`.

## Tags

Diophantine approximation, inhomogeneous Khintchine theorem, Szüsz theorem,
inhomogeneous Duffin–Schaeffer conjecture, local ubiquity
-/

public section

open DiophantineApproximation Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology Nat

namespace PaperLib.DiophantineApproximation

/-! ### Dyadic Shifted-Ball Density and Local Rectangle Ubiquity -/

section DyadicUbiquity

/-- Dyadic family of one-dimensional shifted coprime resonant centres in $\mathbb{R}^1$: at scale
$k \in \mathbb{N}$, the points $c \in \mathbb{R}^1$ of the form $c_0 = (p + y) / q$ with
$q \in (2^k, 2^{k+1}]$ and $\gcd(p, q) = 1$. -/
@[expose] def dyadicInhomCoprimeCenters (y : ℝ) (k : ℕ) : Set (Fin 1 → ℝ) :=
  {z : Fin 1 → ℝ | ∃ q : ℕ, q ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) ∧
    ∃ p : ℤ, IsCoprime p (q : ℤ) ∧ z 0 = ((p : ℝ) + y) / (q : ℝ)}

/-- Definitional unfolding of
`PaperLib.DiophantineApproximation.dyadicInhomCoprimeCenters`. -/
theorem dyadicInhomCoprimeCenters_def (y : ℝ) (k : ℕ) :
    dyadicInhomCoprimeCenters y k =
      {z : Fin 1 → ℝ | ∃ q : ℕ, q ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) ∧
        ∃ p : ℤ, IsCoprime p (q : ℤ) ∧ z 0 = ((p : ℝ) + y) / (q : ℝ)} :=
  rfl

/-- Membership characterization for
`PaperLib.DiophantineApproximation.dyadicInhomCoprimeCenters`. -/
@[simp, grind =]
theorem mem_dyadicInhomCoprimeCenters {y : ℝ} {k : ℕ} {z : Fin 1 → ℝ} :
    z ∈ dyadicInhomCoprimeCenters y k ↔
      ∃ q : ℕ, q ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) ∧
        ∃ p : ℤ, IsCoprime p (q : ℤ) ∧ z 0 = ((p : ℝ) + y) / (q : ℝ) :=
  Iff.rfl

private lemma exists_pairwiseDisjoint_ball_packing (pairs : Finset (ℕ × ℤ)) (y r : ℝ)
    (hr : 0 < r) :
    ∃ F : Finset (ℕ × ℤ), F ⊆ pairs ∧
      (F : Set (ℕ × ℤ)).PairwiseDisjoint
        (fun qp ↦ Metric.ball (((qp.2 : ℝ) + y) / (qp.1 : ℝ)) r) ∧
      ∀ qp ∈ pairs, ∃ qp₀ ∈ F,
        |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)| < 2 * r := by
  classical
  let P_pack : Finset (ℕ × ℤ) → Prop := fun F ↦ F ⊆ pairs ∧
    (F : Set (ℕ × ℤ)).PairwiseDisjoint
      (fun qp ↦ Metric.ball (((qp.2 : ℝ) + y) / (qp.1 : ℝ)) r)
  let Cands : Finset (Finset (ℕ × ℤ)) := pairs.powerset.filter P_pack
  have hCne : Cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.empty_subset _, by simp⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Cands.exists_max_image Finset.card hCne
  obtain ⟨hF_sub, hF_disj⟩ := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hF_sub, hF_disj, fun qp hqp ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hqp_not : qp ∉ F := fun hmem ↦ by
    have := hno qp hmem
    rw [sub_self, abs_zero] at this
    linarith
  have hdisj_qp : ∀ qp₀ ∈ F, Disjoint
      (Metric.ball (((qp.2 : ℝ) + y) / (qp.1 : ℝ)) r)
      (Metric.ball (((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)) r) := by
    intro qp₀ hqp₀
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, Real.dist_eq] at hz₁ hz₂
    have htri : |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)| <
        2 * r := by
      have hid : ((qp.2 : ℝ) + y) / (qp.1 : ℝ) - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ) =
          (((qp.2 : ℝ) + y) / (qp.1 : ℝ) - z) + (z - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)) := by
        ring
      rw [hid]
      linarith [abs_add_le (((qp.2 : ℝ) + y) / (qp.1 : ℝ) - z)
        (z - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)),
        abs_sub_comm z (((qp.2 : ℝ) + y) / (qp.1 : ℝ))]
    linarith [hno qp₀ hqp₀]
  have hdisj' : ((insert qp F : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)).PairwiseDisjoint
      (fun x ↦ Metric.ball (((x.2 : ℝ) + y) / (x.1 : ℝ)) r) := by
    intro x hx z hz hne
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hz
    rcases hx with rfl | hxF <;> rcases hz with rfl | hzF
    · exact absurd rfl hne
    · exact hdisj_qp z hzF
    · exact (hdisj_qp x hxF).symm
    · exact hF_disj hxF hzF hne
  have hins_mem : insert qp F ∈ Cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hqp hF_sub),
      Finset.insert_subset hqp hF_sub, hdisj'⟩
  have hle := hF_max (insert qp F) hins_mem
  rw [Finset.card_insert_of_notMem hqp_not] at hle
  omega

/-- **Uniform dyadic shifted-ball measure density**: for every shift $y \in \mathbb{R}$ and every
nonempty bounded open interval $(\alpha, \beta)$ with $\alpha < \beta$, there exists $N_0 \in
\mathbb{N}$ such that for every $N \ge N_0$, the union of open balls
$B\bigl((p + y) / q,\, 1 / N^2\bigr)$ over $q \in (N/2, N]$ and coprime numerators $p \in
\mathbb{Z}$ covers at least $\frac{1}{12{,}000{,}000{,}000}(\beta - \alpha)$ of $(\alpha, \beta)$
in Lebesgue measure. -/
theorem exists_ball_union_measure_ge_dyadic {y α β : ℝ} (hαβ : α < β) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 / 12000000000 : ℝ) * (β - α) ≤
        volume.real (Set.Ioo α β ∩ ⋃ q ∈ Finset.Ioc (N / 2) N,
          ⋃ (p : ℤ) (_ : IsCoprime p (q : ℤ)),
            Metric.ball (((p : ℝ) + y) / (q : ℝ)) (1 / (N : ℝ) ^ 2)) := by
  classical
  -- Step 1: Choose `N₀` large enough for interval sieve, margin containment, and `√N` error.
  let margin : ℝ := (β - α) / 4
  have hmargin_pos : 0 < margin := by dsimp [margin]; linarith
  have h2margin_pos : 0 < 2 * margin := by linarith
  obtain ⟨Q₀, _, hcount⟩ := exists_coprime_interval_lower h2margin_pos
  let N_sq : ℕ := ⌈(80000 / (β - α)) ^ 2⌉₊ + 1
  let N₀ : ℕ := max (max (2 * Q₀ + 4) 20000) (max (⌈4 / margin⌉₊ + 1) N_sq)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN20 : 20000 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_margin : 1 / (N : ℝ) < margin := by
    have h1 : ⌈4 / margin⌉₊ < N :=
      lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    have h2 : 4 / margin < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr h1)
    rw [div_lt_iff₀ hNR]; rw [div_lt_iff₀ hmargin_pos] at h2; linarith
  have hN_sqrt : 2 * (N : ℝ) * Real.sqrt (N : ℝ) ≤ ((N : ℝ) ^ 2 / 40000) * (β - α) := by
    have h1 : ⌈(80000 / (β - α)) ^ 2⌉₊ < N :=
      lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    have h2 : (80000 / (β - α)) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr h1.le)
    have h3 : 80000 / (β - α) ≤ Real.sqrt (N : ℝ) := by
      have hsq := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have h4 : 80000 ≤ Real.sqrt (N : ℝ) * (β - α) := (div_le_iff₀ (by linarith)).mp h3
    have h5 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
    have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg hNR.le (Real.sqrt_nonneg (N : ℝ)))
    have h6 : (N : ℝ) * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (β - α)) =
        (N : ℝ) ^ 2 * (β - α) := by
      calc (N : ℝ) * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (β - α))
          = (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (β - α) := by ring
        _ = (N : ℝ) ^ 2 * (β - α) := by rw [h5]; ring
    linarith
  -- Step 2: Count dyadic coprime pairs `(q, p)` inside `(α + margin, β - margin]`.
  let Qset : Finset ℕ := Finset.Ioc (N / 2) N
  let P_of (q_idx : ℕ) : Finset ℤ :=
    (Finset.Ioc ⌊(q_idx : ℝ) * (α + margin) - y⌋ ⌊(q_idx : ℝ) * (β - margin) - y⌋).filter
      fun p : ℤ ↦ IsCoprime p (q_idx : ℤ)
  let AllPairs : Finset (ℕ × ℤ) := Qset.biUnion fun q_idx ↦ (P_of q_idx).image fun p ↦ (q_idx, p)
  have hAll_card_eq : AllPairs.card = ∑ q_idx ∈ Qset, (P_of q_idx).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun q_idx _ ↦
        Finset.card_image_of_injective (P_of q_idx) fun _ _ h ↦ (Prod.mk.inj h).2
    · intro q₁ _ q₂ _ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro qp h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hP_lb : ∀ q_idx ∈ Qset, (β - α) / 4 * (Nat.totient q_idx : ℝ) ≤ ((P_of q_idx).card : ℝ) := by
    intro q_idx hq
    have hqI := Finset.mem_Ioc.mp hq
    have hqQ₀ : Q₀ ≤ q_idx := by
      have : 2 * Q₀ + 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      omega
    have hqR : (0 : ℝ) < q_idx := Nat.cast_pos.mpr (by omega)
    let u_end : ℝ := α + margin - y / (q_idx : ℝ)
    let v_end : ℝ := β - margin - y / (q_idx : ℝ)
    have huv : 2 * margin ≤ v_end - u_end := by dsimp [u_end, v_end, margin]; linarith
    have hcnt := hcount q_idx hqQ₀ u_end v_end huv
    have hqu : (q_idx : ℝ) * u_end = (q_idx : ℝ) * (α + margin) - y := by
      dsimp [u_end]; field_simp [hqR.ne']
    have hqv : (q_idx : ℝ) * v_end = (q_idx : ℝ) * (β - margin) - y := by
      dsimp [v_end]; field_simp [hqR.ne']
    rw [hqu, hqv] at hcnt
    have hvu_eq : v_end - u_end = (β - α) / 2 := by dsimp [u_end, v_end, margin]; ring
    rw [hvu_eq] at hcnt
    linarith
  have hAll_lb : ((N : ℝ) ^ 2 / 400) * (β - α) ≤ (AllPairs.card : ℝ) := by
    have hsq_lb : (1 / 40 : ℝ) * (N : ℝ) ^ 2 ≤ ∑ q_idx ∈ Qset, (Nat.totient q_idx : ℝ) := by
      simpa [Qset, div_eq_mul_inv, mul_comm] using sum_totient_Ioc_ge hN20
    rw [hAll_card_eq, Nat.cast_sum]
    calc ((N : ℝ) ^ 2 / 400) * (β - α) ≤ (β - α) / 4 * ((1 / 40 : ℝ) * (N : ℝ) ^ 2) := by
          have : 0 ≤ (N : ℝ) ^ 2 * (β - α) := by nlinarith
          nlinarith
      _ ≤ (β - α) / 4 * ∑ q_idx ∈ Qset, (Nat.totient q_idx : ℝ) :=
          mul_le_mul_of_nonneg_left hsq_lb (by linarith)
      _ = ∑ q_idx ∈ Qset, (β - α) / 4 * (Nat.totient q_idx : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ q_idx ∈ Qset, ((P_of q_idx).card : ℝ) := Finset.sum_le_sum hP_lb
  -- Step 3: Filter out major-arc pairs close to small-denominator rationals `a / b`.
  let isBad : ℕ × ℤ → Prop := fun qp ↦
    ∃ b ∈ Finset.Icc 1 (N / 10000), ∃ a : ℤ, IsCoprime a (b : ℤ) ∧
      |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - (a : ℝ) / (b : ℝ)| < 1 / (4 * (b : ℝ) * (N : ℝ))
  let BadPairs : Finset (ℕ × ℤ) := AllPairs.filter isBad
  let GoodPairs : Finset (ℕ × ℤ) := AllPairs.filter fun qp ↦ ¬ isBad qp
  have hBad_ub : (BadPairs.card : ℝ) ≤ ((N : ℝ) ^ 2 / 10000) * (β - α) +
      2 * (N : ℝ) * Real.sqrt (N : ℝ) := by
    refine card_bad_inhom_pairs_le (y := y) hN20 hαβ hN_margin BadPairs fun qp hqp ↦ ?_
    obtain ⟨hqp_all, hbad⟩ := Finset.mem_filter.mp hqp
    obtain ⟨q_idx, hq_Q, hqp_im⟩ := Finset.mem_biUnion.mp hqp_all
    obtain ⟨p, hp_P, hp_eq⟩ := Finset.mem_image.mp hqp_im
    have h1 : qp.1 = q_idx := by rw [← hp_eq]
    have h2 : qp.2 = p := by rw [← hp_eq]
    have hpF := Finset.mem_filter.mp hp_P
    exact ⟨h1 ▸ hq_Q, h1 ▸ h2 ▸ hpF.1, h1 ▸ h2 ▸ hpF.2, hbad⟩
  have hGood_lb : ((N : ℝ) ^ 2 / 1000) * (β - α) ≤ (GoodPairs.card : ℝ) := by
    have hpart : BadPairs.card + GoodPairs.card = AllPairs.card :=
      Finset.card_filter_add_card_filter_not isBad
    have hpartR : (BadPairs.card : ℝ) + (GoodPairs.card : ℝ) = (AllPairs.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  -- Step 4: Greedily pack disjoint balls `F ⊆ GoodPairs` and bound neighbourhood multiplicity.
  obtain ⟨F, hF_sub, hF_disj, hF_cov⟩ :=
    exists_pairwiseDisjoint_ball_packing GoodPairs y (1 / (N : ℝ) ^ 2) (by positivity)
  let Near (qp₀ : ℕ × ℤ) : Finset (ℕ × ℤ) :=
    GoodPairs.filter fun qp ↦
      |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)| < 2 / (N : ℝ) ^ 2
  have hGood_sub_biUnion : GoodPairs ⊆ F.biUnion Near := fun qp hqp ↦ by
    obtain ⟨qp₀, hqp₀, hdist⟩ := hF_cov qp hqp
    refine Finset.mem_biUnion.mpr ⟨qp₀, hqp₀, Finset.mem_filter.mpr ⟨hqp, ?_⟩⟩
    simpa [one_div, div_eq_mul_inv] using hdist
  have hNear_le : ∀ qp₀ ∈ F, (Near qp₀).card ≤ 1100000 := fun qp₀ hqp₀ ↦ by
    have hqp₀_g : qp₀ ∈ GoodPairs := hF_sub hqp₀
    obtain ⟨hqp₀_all, hnotbad⟩ := Finset.mem_filter.mp hqp₀_g
    obtain ⟨q₀, hq₀_Q, hqp₀_im⟩ := Finset.mem_biUnion.mp hqp₀_all
    obtain ⟨_, _, hp₀_eq⟩ := Finset.mem_image.mp hqp₀_im
    have hq₀_I : qp₀.1 ∈ Finset.Ioc (N / 2) N := by
      rw [show qp₀.1 = q₀ by rw [← hp₀_eq]]; exact hq₀_Q
    have hgood₀ : ∀ b ∈ Finset.Icc 1 (N / 10000), ∀ a : ℤ, IsCoprime a (b : ℤ) →
        1 / (4 * (b : ℝ) * (N : ℝ)) ≤ |((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ) - (a : ℝ) / (b : ℝ)| := by
      intro b hb a hab; by_contra hlt
      exact hnotbad ⟨b, hb, a, hab, not_le.mp hlt⟩
    refine card_good_neighbors_le hN20 hq₀_I hgood₀ (Near qp₀) fun qp hqp ↦ ?_
    obtain ⟨hqp_g, hdist⟩ := Finset.mem_filter.mp hqp
    obtain ⟨q_idx, hq_Q, hqp_im⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hqp_g).1
    obtain ⟨_, _, hp_eq⟩ := Finset.mem_image.mp hqp_im
    exact ⟨by rw [show qp.1 = q_idx by rw [← hp_eq]]; exact hq_Q, hdist⟩
  have hF_card_lb : (GoodPairs.card : ℝ) ≤ 1100000 * (F.card : ℝ) := by
    have h1 := Finset.card_le_card hGood_sub_biUnion
    have h2 := Finset.card_biUnion_le (s := F) (t := Near)
    have h3 : ∑ qp₀ ∈ F, (Near qp₀).card ≤ ∑ _qp₀ ∈ F, 1100000 :=
      Finset.sum_le_sum hNear_le
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h3
    exact_mod_cast h1.trans (h2.trans h3)
  -- Step 5: Every packed ball lies inside `(α, β)` and total measure bounds the union below.
  have hball_sub : ∀ qp ∈ F,
      Metric.ball (((qp.2 : ℝ) + y) / (qp.1 : ℝ)) (1 / (N : ℝ) ^ 2) ⊆
        Set.Ioo α β ∩ ⋃ q_idx ∈ Qset, ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
          Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (N : ℝ) ^ 2) := by
    intro qp hqp z hz
    have hqp_all := (Finset.mem_filter.mp (hF_sub hqp)).1
    obtain ⟨q_idx, hq_Q, hqp_im⟩ := Finset.mem_biUnion.mp hqp_all
    obtain ⟨p, hp_P, hp_eq⟩ := Finset.mem_image.mp hqp_im
    have hq_eq : qp.1 = q_idx := by rw [← hp_eq]
    have hp_eq' : qp.2 = p := by rw [← hp_eq]
    have hqI := Finset.mem_Ioc.mp hq_Q
    have hqR : (0 : ℝ) < q_idx := Nat.cast_pos.mpr (by omega)
    have hpF := Finset.mem_filter.mp hp_P
    have hpI := Finset.mem_Ioc.mp hpF.1
    have hc_lo : α + margin < ((p : ℝ) + y) / (q_idx : ℝ) := by
      rw [lt_div_iff₀ hqR]
      have h1 : ((⌊(q_idx : ℝ) * (α + margin) - y⌋ : ℤ) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hpI.1
      linarith [Int.lt_floor_add_one ((q_idx : ℝ) * (α + margin) - y)]
    have hc_hi : ((p : ℝ) + y) / (q_idx : ℝ) ≤ β - margin := by
      rw [div_le_iff₀ hqR]
      have h1 : (p : ℝ) ≤ (⌊(q_idx : ℝ) * (β - margin) - y⌋ : ℝ) := Int.cast_le.mpr hpI.2
      linarith [Int.floor_le ((q_idx : ℝ) * (β - margin) - y)]
    have h1N2_lt : 1 / (N : ℝ) ^ 2 < margin := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNR (by nlinarith)
      linarith
    rw [hq_eq, hp_eq'] at hz
    have hz_d := abs_lt.mp (by simpa [Real.dist_eq, one_div] using Metric.mem_ball.mp hz)
    have hinv_lt : ((N : ℝ) ^ 2)⁻¹ < margin := by rwa [← one_div]
    exact ⟨⟨by linarith, by linarith⟩,
      mem_iUnion₂.mpr ⟨q_idx, hq_Q, mem_iUnion₂.mpr ⟨p, hpF.2, hz⟩⟩⟩
  have hvol_F : volume.real (⋃ qp ∈ F,
      Metric.ball (((qp.2 : ℝ) + y) / (qp.1 : ℝ)) (1 / (N : ℝ) ^ 2)) =
      (F.card : ℝ) * (2 / (N : ℝ) ^ 2) := by
    rw [measureReal_biUnion_finset hF_disj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      (fun _ _ ↦ by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)]
    rw [Finset.sum_congr rfl fun _ _ ↦ by
      rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)],
      Finset.sum_const, nsmul_eq_mul]
    ring
  have htarget_fin : volume (Set.Ioo α β ∩ ⋃ q_idx ∈ Qset,
      ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
        Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (N : ℝ) ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
  have hmono : (F.card : ℝ) * (2 / (N : ℝ) ^ 2) ≤
      volume.real (Set.Ioo α β ∩ ⋃ q_idx ∈ Qset, ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
        Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (N : ℝ) ^ 2)) :=
    hvol_F ▸ measureReal_mono (iUnion₂_subset hball_sub) htarget_fin
  have hnum : (1 / 12000000000 : ℝ) * (β - α) ≤ (F.card : ℝ) * (2 / (N : ℝ) ^ 2) := by
    have h2 : (((N : ℝ) ^ 2 / 1000) * (β - α)) / 1100000 ≤ (F.card : ℝ) := by
      linarith [hGood_lb.trans hF_card_lb]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
    have h4 : ((((N : ℝ) ^ 2 / 1000) * (β - α)) / 1100000) * (2 / (N : ℝ) ^ 2) =
        (1 / 550000000 : ℝ) * (β - α) := by field_simp [hNR.ne']; norm_num
    rw [h4] at h3
    linarith [show (0 : ℝ) ≤ β - α by linarith]
  exact hnum.trans hmono

/-- **Local rectangle ubiquity of dyadic shifted coprime centres**: for every shift
$y \in \mathbb{R}$, the dyadic family `dyadicInhomCoprimeCenters y` with scale radii
`ρ k _ := 1 / (2 ^ (k + 1)) ^ 2` satisfies `MeasureTheory.IsLocallyUbiquitousRect`. -/
theorem isLocallyUbiquitousRect_dyadicInhomCoprimeCenters (y : ℝ) :
    MeasureTheory.IsLocallyUbiquitousRect (dyadicInhomCoprimeCenters y)
      (fun k _ ↦ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := by
  rw [MeasureTheory.isLocallyUbiquitousRect_iff_volume_real]
  refine ⟨1 / 12000000000, by norm_num, fun x₀ _ rad hrad _ ↦ ?_⟩
  let lo_α : ℝ := x₀ 0 - rad
  let hi_β : ℝ := x₀ 0 + rad
  obtain ⟨N₀, hN₀⟩ := exists_ball_union_measure_ge_dyadic (y := y)
    (show lo_α < hi_β by dsimp [lo_α, hi_β]; linarith)
  filter_upwards [eventually_ge_atTop N₀] with k hk
  let scaleN : ℕ := 2 ^ (k + 1)
  have hN_ge : N₀ ≤ scaleN := hk.trans (by
    have := Nat.lt_two_pow_self (n := k + 1); dsimp [scaleN]; omega)
  have hN_half : scaleN / 2 = 2 ^ k := by dsimp [scaleN]; rw [pow_succ]; omega
  let funEquiv : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving funEquiv volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have he_app : ∀ z : Fin 1 → ℝ, funEquiv z = z 0 := fun _ ↦ rfl
  have hball_vol : volume.real (Metric.ball x₀ rad) = hi_β - lo_α := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hrad, Fintype.card_fin, pow_one,
      ENNReal.toReal_ofReal (by positivity)]
    dsimp [lo_α, hi_β]; ring
  have hpre_eq :
      funEquiv ⁻¹' (Set.Ioo lo_α hi_β ∩ ⋃ q_idx ∈ Finset.Ioc (scaleN / 2) scaleN,
        ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
          Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (scaleN : ℝ) ^ 2)) =
      Metric.ball x₀ rad ∩ ⋃ pt ∈ dyadicInhomCoprimeCenters y k,
        MeasureTheory.openAxisRect pt (fun _ ↦ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_iUnion, Metric.mem_ball,
      mem_dyadicInhomCoprimeCenters, MeasureTheory.mem_openAxisRect_iff, dist_pi_lt_iff hrad,
      Real.dist_eq, Fin.forall_fin_one, he_app]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, q_idx, hq, p, hcop, hdist⟩
      refine ⟨abs_lt.mpr ⟨by dsimp [lo_α] at hlo; linarith, by dsimp [hi_β] at hhi; linarith⟩,
        fun _ ↦ ((p : ℝ) + y) / (q_idx : ℝ), ?_, hdist⟩
      exact ⟨q_idx, hN_half ▸ hq, p, hcop, rfl⟩
    · rintro ⟨hzB, pt, ⟨q_idx, hq, p, hcop, hpt0⟩, hzpt⟩
      have habs := abs_lt.mp hzB
      refine ⟨⟨by dsimp [lo_α]; linarith, by dsimp [hi_β]; linarith⟩,
        q_idx, hN_half.symm ▸ hq, p, hcop, ?_⟩
      rwa [hpt0] at hzpt
  have hmeas_rhs : MeasurableSet (Set.Ioo lo_α hi_β ∩
      ⋃ q_idx ∈ Finset.Ioc (scaleN / 2) scaleN, ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
        Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (scaleN : ℝ) ^ 2)) :=
    isOpen_Ioo.measurableSet.inter (Finset.measurableSet_biUnion _ fun _ _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hvol_eq : volume.real (Metric.ball x₀ rad ∩ ⋃ pt ∈ dyadicInhomCoprimeCenters y k,
      MeasureTheory.openAxisRect pt (fun _ ↦ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2)) =
      volume.real (Set.Ioo lo_α hi_β ∩ ⋃ q_idx ∈ Finset.Ioc (scaleN / 2) scaleN,
        ⋃ (p : ℤ) (_ : IsCoprime p (q_idx : ℤ)),
          Metric.ball (((p : ℝ) + y) / (q_idx : ℝ)) (1 / (scaleN : ℝ) ^ 2)) := by
    rw [← hpre_eq, measureReal_def, hmp.measure_preimage hmeas_rhs.nullMeasurableSet,
      measureReal_def]
  rw [hball_vol, hvol_eq]
  exact hN₀ scaleN hN_ge

end DyadicUbiquity

/-! ### Szüsz's Theorem and Convergent Inhomogeneous Khintchine Theorem -/

section SzuszTheorem

private lemma not_summable_dyadic_of_antitone {b : ℕ → ℝ} (hb : ∀ q, 0 ≤ b q)
    (hanti : AntitoneOn b (Set.Ici 1)) (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) * b q)) :
    ¬ Summable (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * b (2 ^ (k + 1))) := by
  intro hsum
  have hsum_shift : Summable (fun k : ℕ ↦ (4 : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ 2 * b (2 ^ k))) := by
    have h2 : Summable (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ) ^ 2 * b (2 ^ k)) :=
      (summable_nat_add_iff 1).mp hsum
    exact h2.mul_left 4
  have hbd : ∀ N : ℕ, ∑ q ∈ Finset.range (2 ^ N), (q : ℝ) * b q ≤
      (1 : ℝ) * b 1 + ∑ k ∈ Finset.range N, (4 : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ 2 * b (2 ^ k)) := by
    intro N
    induction N with
    | zero => simp [hb 1]
    | succ n ih =>
      have hsplit : Finset.range (2 ^ (n + 1)) =
          Finset.range (2 ^ n) ∪ Finset.Ico (2 ^ n) (2 ^ (n + 1)) := by
        ext q_idx; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
        omega
      have hdisj : Disjoint (Finset.range (2 ^ n)) (Finset.Ico (2 ^ n) (2 ^ (n + 1))) := by
        rw [Finset.disjoint_left]; intro q_idx h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hblock : ∑ q_idx ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1)), (q_idx : ℝ) * b q_idx ≤
          (4 : ℝ) * (((2 ^ n : ℕ) : ℝ) ^ 2 * b (2 ^ n)) := by
        have hterm : ∀ q_idx ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1)),
            (q_idx : ℝ) * b q_idx ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * b (2 ^ n) := fun q_idx hq ↦ by
          have hqI := Finset.mem_Ico.mp hq
          have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          exact mul_le_mul (Nat.cast_le.mpr hqI.2.le)
            (hanti h1n (h1n.trans hqI.1) hqI.1) (hb q_idx) (Nat.cast_nonneg _)
        have hs := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hs
        have hcard : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by rw [pow_succ]; omega
        rw [hcard] at hs
        have h2eq : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
          push_cast [pow_succ]; ring
        rw [h2eq] at hs
        have hnn : 0 ≤ ((2 ^ n : ℕ) : ℝ) ^ 2 * b (2 ^ n) := mul_nonneg (sq_nonneg _) (hb _)
        linarith [show ((2 ^ n : ℕ) : ℝ) * (2 * ((2 ^ n : ℕ) : ℝ) * b (2 ^ n)) =
          2 * (((2 ^ n : ℕ) : ℝ) ^ 2 * b (2 ^ n)) by ring]
      linarith
  have hsum_all : Summable (fun q : ℕ ↦ (q : ℝ) * b q) := by
    refine summable_of_sum_range_le (fun q ↦ mul_nonneg (Nat.cast_nonneg q) (hb q)) (c :=
      (1 : ℝ) * b 1 + ∑' k : ℕ, (4 : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ 2 * b (2 ^ k))) fun M ↦ ?_
    have hsub : Finset.range M ⊆ Finset.range (2 ^ M) :=
      Finset.range_mono (Nat.lt_two_pow_self (n := M)).le
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
      mul_nonneg (Nat.cast_nonneg q) (hb q)
    have h2 := hbd M
    have h3 := hsum_shift.sum_le_tsum (Finset.range M) fun k _ ↦ by
      exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hb _))
    linarith
  exact hdiv hsum_all

private lemma volume_eq_zero_of_add_intCast_of_inter_Icc_eq_zero {S : Set ℝ}
    (hinv : ∀ (x : ℝ) (z : ℤ), x + (z : ℝ) ∈ S ↔ x ∈ S)
    (hIcc : volume (S ∩ Set.Icc (0 : ℝ) 1) = 0) :
    volume S = 0 := by
  have hcov : S ⊆ ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (S ∩ Set.Icc (0 : ℝ) 1) := by
    intro x hx
    refine mem_iUnion.mpr ⟨-⌊x⌋, ?_, ?_, ?_⟩
    · exact (hinv x (-⌊x⌋)).mpr hx
    · simp only [Int.cast_neg]; linarith [Int.floor_le x]
    · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]
  refine le_antisymm ?_ bot_le
  calc volume S
      ≤ volume (⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (S ∩ Set.Icc (0 : ℝ) 1)) :=
        measure_mono hcov
    _ ≤ ∑' z : ℤ, volume ((fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (S ∩ Set.Icc (0 : ℝ) 1)) :=
        measure_iUnion_le _
    _ = ∑' _z : ℤ, (0 : ℝ≥0∞) := tsum_congr fun _ ↦ by
        rw [MeasureTheory.measure_preimage_add_right, hIcc]
    _ = 0 := by simp

/-- **Szüsz's Theorem on `[0, 1]`**: for every shift $y \in \mathbb{R}$ and every nonnegative
function $b : \mathbb{N} \to \mathbb{R}$ antitone on $[1, \infty)$ with
$\sum_{q=1}^\infty q b(q) = \infty$, the inhomogeneous coprime approximable set
`inhomCoprimeApproximableSet y (fun q ↦ q * b q)` has Lebesgue measure $1$ inside $[0, 1]$. -/
theorem volume_inhomCoprimeApproximableSet_inter_Icc_eq_one (y : ℝ) {b : ℕ → ℝ}
    (hb : ∀ q, 0 ≤ b q) (hanti : AntitoneOn b (Set.Ici 1))
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) * b q)) :
    volume (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) ∩ Set.Icc (0 : ℝ) 1) = 1 := by
  -- Step 1: Establish strict positivity of `b q` for `q ≥ 1` from divergence.
  have hb_pos : ∀ q_idx, 1 ≤ q_idx → 0 < b q_idx := by
    intro q_idx hq
    by_contra hle
    have hb0 : b q_idx = 0 := le_antisymm (not_lt.mp hle) (hb q_idx)
    have hzero : ∀ n ≥ q_idx, (n : ℝ) * b n = 0 := fun n hn ↦ by
      have : b n ≤ 0 := hb0 ▸ hanti hq (hq.trans hn) hn
      rw [le_antisymm this (hb n), mul_zero]
    exact hdiv (summable_of_ne_finset_zero (s := Finset.range q_idx) fun n hn ↦
      hzero n (not_lt.mp (Finset.mem_range.not.mp hn)))
  -- Step 2: Verify local ubiquity, regularity, and divergence for `rad_ψ` and `rad_ρ`.
  let rad_ρ : ℕ → Fin 1 → ℝ := fun k _ ↦ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2
  let rad_ψ : ℕ → Fin 1 → ℝ := fun k _ ↦
    min (b (2 ^ (k + 1))) (1 / ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2)
  have hubiq : MeasureTheory.IsLocallyUbiquitousRect (dyadicInhomCoprimeCenters y) rad_ρ :=
    isLocallyUbiquitousRect_dyadicInhomCoprimeCenters y
  have hψ_pos : ∀ k i, 0 < rad_ψ k i := fun k _ ↦
    lt_min (hb_pos _ Nat.one_le_two_pow) (by positivity)
  have hψ_le : ∀ k i, rad_ψ k i ≤ rad_ρ k i := fun _ _ ↦ min_le_right _ _
  have hψ_anti : ∀ i : Fin 1, Antitone (fun k ↦ rad_ψ k i) := fun _ ↦
    antitone_nat_of_succ_le fun k ↦ by
      dsimp only [rad_ψ]
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      exact min_le_min (hanti Nat.one_le_two_pow Nat.one_le_two_pow hpow_le)
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hρ_zero : ∀ i : Fin 1, Tendsto (fun k ↦ rad_ρ k i) atTop (𝓝 0) := fun _ ↦ by
    dsimp only [rad_ρ]
    have hpow : Tendsto (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      have h1 : k ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le.trans' (Nat.le_succ k)
      have h2 : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h3 : (k : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      nlinarith
    exact (tendsto_inv_atTop_zero.comp hpow).congr fun k ↦ by simp [one_div]
  have hreg : (∃ c_reg, MeasureTheory.IsSeqCRegular c_reg rad_ρ) ∨
      (∃ c_reg, MeasureTheory.IsSeqCRegular c_reg rad_ψ) := by
    left; refine ⟨1 / 4, by norm_num, by norm_num, 0, fun k _ _ ↦ ?_⟩
    dsimp only [rad_ρ]
    have h2pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
    have hpow_eq : ((2 ^ (k + 1 + 1) : ℕ) : ℝ) = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow_eq]; field_simp [h2pos.ne']; linarith
  have hdiv_ratio : ¬ Summable (fun k : ℕ ↦ ∏ i : Fin 1, (rad_ψ k i / rad_ρ k i)) := by
    intro hsum
    have hsum' : Summable (fun k : ℕ ↦ min (((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * b (2 ^ (k + 1))) 1) := by
      refine hsum.congr fun k ↦ ?_
      rw [Fin.prod_univ_one]
      dsimp only [rad_ψ, rad_ρ]
      have h2pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
        positivity
      rw [div_div_eq_mul_div, div_one, min_mul_of_nonneg _ _ h2pos.le,
        one_div_mul_cancel h2pos.ne', mul_comm (b _)]
    have htend0 := hsum'.tendsto_atTop_zero
    have hev_lt : ∀ᶠ k : ℕ in atTop, ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * b (2 ^ (k + 1)) < 1 := by
      filter_upwards [htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      by_contra hge
      rw [min_eq_right (not_lt.mp hge)] at hk
      linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_lt
    have hsum_b : Summable (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 * b (2 ^ (k + 1))) := by
      refine (summable_nat_add_iff K₀).mp ?_
      refine ((summable_nat_add_iff K₀).mpr hsum').congr fun k ↦ ?_
      exact min_eq_left (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le
    exact not_summable_dyadic_of_antitone hb hanti hdiv hsum_b
  -- Step 3: Apply Kleinbock–Wang rectangle ubiquity and transfer full measure to `[0, 1]`.
  have hkw := MeasureTheory.volume_inter_rectLimsup_eq_one hubiq hψ_pos hψ_le hψ_anti hρ_zero
    hreg hdiv_ratio
  let funEquiv : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving funEquiv volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hsub_pre :
      Set.Icc (0 : Fin 1 → ℝ) 1 ∩
        MeasureTheory.rectLimsup (dyadicInhomCoprimeCenters y) rad_ψ ⊆
      funEquiv ⁻¹' (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) ∩
        Set.Icc (0 : ℝ) 1) := by
    intro z ⟨hzI, hzL⟩
    refine ⟨?_, ⟨hzI.1 0, hzI.2 0⟩⟩
    rw [mem_inhomCoprimeApproximableSet]
    rw [MeasureTheory.mem_rectLimsup_iff] at hzL
    let hitSet : Set ℕ :=
      {k : ℕ | ∃ pt ∈ dyadicInhomCoprimeCenters y k, z ∈ MeasureTheory.openAxisRect pt (rad_ψ k)}
    have hinf_k : hitSet.Infinite := Nat.frequently_atTop_iff_infinite.mp hzL
    have hmem_k : ∀ k ∈ hitSet,
        ∃ q_idx : ℕ, 2 ^ k < q_idx ∧ q_idx ≤ 2 ^ (k + 1) ∧ ∃ p : ℤ, IsCoprime p (q_idx : ℤ) ∧
          |(q_idx : ℝ) * z 0 - (p : ℝ) - y| < (q_idx : ℝ) * b q_idx := fun k hk ↦ by
      obtain ⟨pt, hpt_mem, hzpt⟩ := hk
      obtain ⟨q_idx, hqF, p, hcop, hpt0⟩ := mem_dyadicInhomCoprimeCenters.mp hpt_mem
      have hqI := Finset.mem_Ioc.mp hqF
      have hq1 : (1 : ℕ) ≤ q_idx := (Nat.one_le_two_pow (n := k)).trans hqI.1.le
      have hqR : (0 : ℝ) < q_idx := Nat.cast_pos.mpr hq1
      have hdist : |z 0 - ((p : ℝ) + y) / (q_idx : ℝ)| < b (2 ^ (k + 1)) := by
        have h1 := (MeasureTheory.mem_openAxisRect_iff.mp hzpt) 0
        rw [hpt0] at h1
        exact h1.trans_le (min_le_left _ _)
      have hbq : b (2 ^ (k + 1)) ≤ b q_idx := hanti hq1 Nat.one_le_two_pow hqI.2
      have hmul : |(q_idx : ℝ) * z 0 - (p : ℝ) - y| < (q_idx : ℝ) * b q_idx := by
        rw [show (q_idx : ℝ) * z 0 - (p : ℝ) - y =
          (q_idx : ℝ) * (z 0 - ((p : ℝ) + y) / (q_idx : ℝ)) by
          field_simp [hqR.ne']; ring, abs_mul, abs_of_pos hqR]
        exact (mul_lt_mul_of_pos_left hdist hqR).trans_le (mul_le_mul_of_nonneg_left hbq hqR.le)
      exact ⟨q_idx, hqI.1, hqI.2, p, hcop, hmul⟩
    classical
    let pairSeq : ℕ → ℤ × ℤ := fun k ↦
      if hk : k ∈ hitSet then
        ((hmem_k k hk).choose_spec.2.2.choose, ((hmem_k k hk).choose : ℤ))
      else (0, 0)
    have hg_inj : Set.InjOn pairSeq hitSet := by
      intro k₁ h₁ k₂ h₂ heq
      simp only [pairSeq, h₁, h₂, ↓reduceDIte, Prod.mk.injEq] at heq
      have hq_eq : (hmem_k k₁ h₁).choose = (hmem_k k₂ h₂).choose := by exact_mod_cast heq.2
      have h1_lo := (hmem_k k₁ h₁).choose_spec.1
      have h1_hi := (hmem_k k₁ h₁).choose_spec.2.1
      have h2_lo := (hmem_k k₂ h₂).choose_spec.1
      have h2_hi := (hmem_k k₂ h₂).choose_spec.2.1
      rw [hq_eq] at h1_lo h1_hi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
        omega
      · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
        omega
    refine (hinf_k.image hg_inj).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    have hg_val : pairSeq k =
        ((hmem_k k hk).choose_spec.2.2.choose, ((hmem_k k hk).choose : ℤ)) := by
      dsimp only [pairSeq]; rw [dite_eq_left hk]
    rw [hg_val]
    simp only [mem_ofPred_eq, Int.natAbs_natCast]
    have hq_lo := (hmem_k k hk).choose_spec.1
    have hq1 : (1 : ℕ) ≤ (hmem_k k hk).choose := (Nat.one_le_two_pow (n := k)).trans hq_lo.le
    obtain ⟨hcop, hlt⟩ := (hmem_k k hk).choose_spec.2.2.choose_spec
    exact ⟨by exact_mod_cast hq1, hcop, hlt⟩
  have hge1 : (1 : ℝ≥0∞) ≤
      volume (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) ∩ Set.Icc (0 : ℝ) 1) := by
    calc (1 : ℝ≥0∞)
        = volume (Set.Icc (0 : Fin 1 → ℝ) 1 ∩
            MeasureTheory.rectLimsup (dyadicInhomCoprimeCenters y) rad_ψ) := hkw.symm
      _ ≤ volume (funEquiv ⁻¹' (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) ∩
            Set.Icc (0 : ℝ) 1)) := measure_mono hsub_pre
      _ = volume (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) ∩
            Set.Icc (0 : ℝ) 1) := by
          rw [← Measure.map_apply_of_aemeasurable hmp.measurable.aemeasurable]
          · rw [hmp.map_eq]
          · exact (measurableSet_inhomCoprimeApproximableSet y _).inter measurableSet_Icc
  refine le_antisymm ?_ hge1
  exact (measure_mono inter_subset_right).trans_eq (by simp [Real.volume_Icc])

/-- **Szüsz's Theorem on `ℝ` (`AntitoneOn` form)**: for every shift $y \in \mathbb{R}$ and every
nonnegative function $b : \mathbb{N} \to \mathbb{R}$ antitone on $[1, \infty)$ with
$\sum_{q=1}^\infty q b(q) = \infty$, Lebesgue-almost every $x \in \mathbb{R}$ belongs to
`inhomCoprimeApproximableSet y (fun q ↦ q * b q)`. -/
theorem ae_mem_inhomCoprimeApproximableSet (y : ℝ) {b : ℕ → ℝ}
    (hb : ∀ q, 0 ≤ b q) (hanti : AntitoneOn b (Set.Ici 1))
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) * b q)) :
    ∀ᵐ x : ℝ, x ∈ inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) := by
  let approxSet : Set ℝ := inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q)
  have hS_meas : MeasurableSet approxSet := measurableSet_inhomCoprimeApproximableSet y _
  have hIcc_vol : volume (approxSet ∩ Set.Icc (0 : ℝ) 1) = 1 :=
    volume_inhomCoprimeApproximableSet_inter_Icc_eq_one y hb hanti hdiv
  have hcompl_Icc : volume (approxSetᶜ ∩ Set.Icc (0 : ℝ) 1) = 0 := by
    have hadd := measure_inter_add_sdiff (Set.Icc (0 : ℝ) 1) hS_meas (μ := volume)
    rw [inter_comm (Set.Icc (0 : ℝ) 1) approxSet, hIcc_vol, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one] at hadd
    have hdiff_zero : volume (Set.Icc (0 : ℝ) 1 \ approxSet) = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero]; exact hadd)
    rwa [show approxSetᶜ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 \ approxSet by
      ext x; simp [and_comm]]
  have hcompl_all : volume approxSetᶜ = 0 :=
    volume_eq_zero_of_add_intCast_of_inter_Icc_eq_zero
      (fun x z ↦ not_congr (add_intCast_mem_inhomCoprimeApproximableSet_iff z)) hcompl_Icc
  exact mem_ae_iff.mpr hcompl_all

/-- **Szüsz's Theorem on `ℝ` (globally `Antitone` form)**: convenience corollary of
`ae_mem_inhomCoprimeApproximableSet` when `b : ℕ → ℝ` is antitone on all of `ℕ`. -/
theorem ae_mem_inhomCoprimeApproximableSet_of_antitone (y : ℝ) {b : ℕ → ℝ}
    (hb : ∀ q, 0 ≤ b q) (hanti : Antitone b)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) * b q)) :
    ∀ᵐ x : ℝ, x ∈ inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q) :=
  ae_mem_inhomCoprimeApproximableSet y hb (hanti.antitoneOn _) hdiv

private lemma volume_inhomCoprimeApproximableSet_inter_Icc_le_tail (y : ℝ) {θ : ℕ → ℝ}
    (hsum_pos : Summable fun q ↦ max (θ q) 0) {Q_cut : ℕ} (hQ_pos : 1 ≤ Q_cut)
    (hQ_lt1 : ∀ q ≥ Q_cut, max (θ q) 0 < 1) :
    volume (inhomCoprimeApproximableSet y θ ∩ Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (∑' k : ℕ, 12 * max (θ (k + Q_cut)) 0) := by
  let pos_θ : ℕ → ℝ := fun q_idx ↦ max (θ q_idx) 0
  have hpos_nn : ∀ q_idx, 0 ≤ pos_θ q_idx := fun _ ↦ le_max_right _ _
  let P_box (m : ℕ) : Finset ℤ := Finset.Icc ⌊-y - 1⌋ ⌈(m : ℝ) - y + 1⌉
  have hsub : inhomCoprimeApproximableSet y θ ∩ Set.Icc (0 : ℝ) 1 ⊆
      ⋃ k : ℕ, ⋃ p ∈ P_box (k + Q_cut),
        Metric.ball (((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ))
          (pos_θ (k + Q_cut) / ((k + Q_cut : ℕ) : ℝ)) := by
    intro x ⟨hx, hx0, hx1⟩
    rw [mem_inhomCoprimeApproximableSet] at hx
    let B_max : ℝ := (Finset.range Q_cut).sup' ⟨0, Finset.mem_range.mpr hQ_pos⟩ pos_θ
    let F_fin : Finset (ℤ × ℤ) :=
      Finset.Icc ⌊-|y| - B_max - 1⌋ ⌈(Q_cut : ℝ) + |y| + B_max + 1⌉ ×ˢ
        Finset.Icc 1 (Q_cut - 1 : ℤ)
    obtain ⟨⟨p, q_int⟩, ⟨hq1, _, hlt⟩, hnot_fin⟩ := (hx.sdiff F_fin.finite_toSet).nonempty
    have hq_ge : Q_cut ≤ q_int.natAbs := by
      by_contra hlt_Q
      push Not at hlt_Q
      have hθ_le : θ q_int.natAbs ≤ B_max :=
        (le_max_left _ 0).trans (Finset.le_sup' pos_θ (Finset.mem_range.mpr hlt_Q))
      have hqx0 : 0 ≤ (q_int : ℝ) * x := mul_nonneg (by exact_mod_cast (by omega : 0 ≤ q_int)) hx0
      have hqxQ : (q_int : ℝ) * x ≤ (Q_cut : ℝ) := by
        have hqQ : (q_int : ℝ) ≤ (Q_cut : ℝ) := by exact_mod_cast (by omega : q_int ≤ Q_cut)
        calc (q_int : ℝ) * x ≤ (q_int : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hx1 (by exact_mod_cast (by omega : 0 ≤ q_int))
          _ ≤ (Q_cut : ℝ) := by linarith
      have habs_lt := abs_lt.mp (hlt.trans_le hθ_le)
      have habs_y := le_abs_self y
      have hneg_y := neg_le_abs y
      have hp_lo : ⌊-|y| - B_max - 1⌋ ≤ p := Int.floor_le_iff.mpr (by linarith)
      have hp_hi : p ≤ ⌈(Q_cut : ℝ) + |y| + B_max + 1⌉ := Int.le_ceil_iff.mpr (by linarith)
      exact hnot_fin (Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, Finset.mem_Icc.mpr ⟨hq1, by omega⟩⟩))
    let k : ℕ := q_int.natAbs - Q_cut
    have hk_eq : k + Q_cut = q_int.natAbs := Nat.sub_add_cancel hq_ge
    have hq_cast : (q_int : ℝ) = ((k + Q_cut : ℕ) : ℝ) := by
      have hqZ : q_int = (q_int.natAbs : ℤ) := by omega
      rw [hqZ, ← hk_eq]; exact Int.cast_natCast _
    have hm_pos : (0 : ℝ) < ((k + Q_cut : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_lt1 : pos_θ (k + Q_cut) < 1 := hQ_lt1 (k + Q_cut) (by omega)
    have hlt_pos : |((k + Q_cut : ℕ) : ℝ) * x - (p : ℝ) - y| < pos_θ (k + Q_cut) := by
      rw [← hq_cast, hk_eq]
      exact hlt.trans_le (le_max_left _ _)
    have habs_m := abs_lt.mp hlt_pos
    have hmx0 : 0 ≤ ((k + Q_cut : ℕ) : ℝ) * x := mul_nonneg hm_pos.le hx0
    have hmx1 : ((k + Q_cut : ℕ) : ℝ) * x ≤ ((k + Q_cut : ℕ) : ℝ) := by nlinarith
    have hp_mem : p ∈ P_box (k + Q_cut) := Finset.mem_Icc.mpr
      ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
    have hx_ball : x ∈ Metric.ball (((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ))
        (pos_θ (k + Q_cut) / ((k + Q_cut : ℕ) : ℝ)) := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hid : x - ((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ) =
          (((k + Q_cut : ℕ) : ℝ) * x - (p : ℝ) - y) / ((k + Q_cut : ℕ) : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [hid, abs_div, abs_of_pos hm_pos]
      exact div_lt_div_of_pos_right hlt_pos hm_pos
    exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨p, hp_mem, hx_ball⟩⟩
  have hlevel_le : ∀ k : ℕ,
      volume (⋃ p ∈ P_box (k + Q_cut),
        Metric.ball (((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ))
          (pos_θ (k + Q_cut) / ((k + Q_cut : ℕ) : ℝ))) ≤
        ENNReal.ofReal (12 * pos_θ (k + Q_cut)) := by
    intro k
    let m : ℕ := k + Q_cut
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hcard_le : ((P_box m).card : ℝ) ≤ 6 * (m : ℝ) := by
      change ((Finset.Icc ⌊-y - 1⌋ ⌈(m : ℝ) - y + 1⌉).card : ℝ) ≤ 6 * (m : ℝ)
      rw [Int.card_Icc]
      have hlo_lt : (⌊-y - 1⌋ : ℝ) ≤ -y - 1 := Int.floor_le _
      have hlo_gt : -y - 2 < (⌊-y - 1⌋ : ℝ) := by linarith [Int.sub_one_lt_floor (-y - 1)]
      have hhi_gt : (m : ℝ) - y + 1 ≤ (⌈(m : ℝ) - y + 1⌉ : ℝ) := Int.le_ceil _
      have hhi_lt : (⌈(m : ℝ) - y + 1⌉ : ℝ) < (m : ℝ) - y + 2 := by
        linarith [Int.ceil_lt_add_one ((m : ℝ) - y + 1)]
      have hle_z : ⌊-y - 1⌋ ≤ ⌈(m : ℝ) - y + 1⌉ + 1 := by
        exact_mod_cast (show (⌊-y - 1⌋ : ℝ) ≤ (⌈(m : ℝ) - y + 1⌉ : ℝ) + 1 by linarith)
      have hto : (((⌈(m : ℝ) - y + 1⌉ + 1 - ⌊-y - 1⌋).toNat : ℕ) : ℝ) =
          (⌈(m : ℝ) - y + 1⌉ : ℝ) + 1 - (⌊-y - 1⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle_z)
      rw [hto]; linarith
    calc volume (⋃ p ∈ P_box m, Metric.ball (((p : ℝ) + y) / (m : ℝ)) (pos_θ m / (m : ℝ)))
        ≤ ∑ _p ∈ P_box m, ENNReal.ofReal (2 * (pos_θ m / (m : ℝ))) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ by rw [Real.volume_ball])
      _ = ENNReal.ofReal (((P_box m).card : ℝ) * (2 * (pos_θ m / (m : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (6 * (m : ℝ) * (2 * (pos_θ m / (m : ℝ)))) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hcard_le
              (mul_nonneg zero_le_two (div_nonneg (hpos_nn m) hm_pos.le)))
      _ = ENNReal.ofReal (12 * pos_θ m) := by
          congr 1; field_simp [hm_pos.ne']; ring
  have hsum_tail : Summable (fun k : ℕ ↦ 12 * pos_θ (k + Q_cut)) :=
    (summable_nat_add_iff Q_cut).mpr (hsum_pos.mul_left 12)
  calc volume (inhomCoprimeApproximableSet y θ ∩ Set.Icc (0 : ℝ) 1)
      ≤ volume (⋃ k : ℕ, ⋃ p ∈ P_box (k + Q_cut),
          Metric.ball (((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ))
            (pos_θ (k + Q_cut) / ((k + Q_cut : ℕ) : ℝ))) := measure_mono hsub
    _ ≤ ∑' k : ℕ, volume (⋃ p ∈ P_box (k + Q_cut),
          Metric.ball (((p : ℝ) + y) / ((k + Q_cut : ℕ) : ℝ))
            (pos_θ (k + Q_cut) / ((k + Q_cut : ℕ) : ℝ))) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (12 * pos_θ (k + Q_cut)) := tsum_le_tsum hlevel_le
    _ = ENNReal.ofReal (∑' k : ℕ, 12 * pos_θ (k + Q_cut)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by norm_num) (hpos_nn _))
          hsum_tail).symm

/-- **Convergent Inhomogeneous Khintchine Theorem on `[0, 1]`**: if $\theta : \mathbb{N} \to
\mathbb{R}$ is summable, then `inhomCoprimeApproximableSet y θ ∩ [0, 1]` has Lebesgue measure $0$
for every real shift $y \in \mathbb{R}$. -/
theorem volume_inhomCoprimeApproximableSet_inter_Icc_eq_zero_of_summable (y : ℝ) {θ : ℕ → ℝ}
    (hsum : Summable θ) :
    volume (inhomCoprimeApproximableSet y θ ∩ Set.Icc (0 : ℝ) 1) = 0 := by
  let pos_θ : ℕ → ℝ := fun q_idx ↦ max (θ q_idx) 0
  have hpos_nn : ∀ q_idx, 0 ≤ pos_θ q_idx := fun _ ↦ le_max_right _ _
  have hsum_pos : Summable pos_θ :=
    Summable.of_nonneg_of_le hpos_nn (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) hsum.abs
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (hsum_pos.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  let Q_base : ℕ := max Q₀ 1
  have hvol_le : ∀ n : ℕ,
      volume (inhomCoprimeApproximableSet y θ ∩ Set.Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal (∑' k : ℕ, 12 * pos_θ (k + (n + Q_base))) := fun n ↦
    volume_inhomCoprimeApproximableSet_inter_Icc_le_tail y hsum_pos
      (le_trans (le_max_right Q₀ 1) (Nat.le_add_left Q_base n))
      fun q hq ↦ hQ₀ q (le_trans (le_max_left Q₀ 1) ((Nat.le_add_left Q_base n).trans hq))
  have hsum12 : Summable (fun q_idx : ℕ ↦ 12 * pos_θ q_idx) := hsum_pos.mul_left 12
  have htend_tail0 : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, 12 * pos_θ (k + m)) atTop (𝓝 0) := by
    have heq_sub : ∀ m : ℕ, ∑' k : ℕ, 12 * pos_θ (k + m) =
        (∑' i : ℕ, 12 * pos_θ i) - ∑ i ∈ Finset.range m, 12 * pos_θ i := fun m ↦
      eq_sub_of_add_eq' (hsum12.sum_add_tsum_nat_add m)
    simp_rw [heq_sub]
    have hsub_t := (tendsto_const_nhds (x := ∑' i : ℕ, 12 * pos_θ i)).sub
      hsum12.hasSum.tendsto_sum_nat
    simpa [sub_self] using hsub_t
  have htend_seq : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (∑' k : ℕ, 12 * pos_θ (k + (n + Q_base)))) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (htend_tail0.comp (tendsto_add_atTop_nat Q_base))
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun _ ↦ rfl
  exact le_antisymm (ge_of_tendsto' htend_seq hvol_le) bot_le

/-- **Convergent Inhomogeneous Khintchine Theorem on `ℝ`**: if $\theta : \mathbb{N} \to \mathbb{R}$
is summable, then `inhomCoprimeApproximableSet y θ` has Lebesgue measure $0$ on $\mathbb{R}$ for
every real shift $y \in \mathbb{R}$. -/
theorem volume_inhomCoprimeApproximableSet_eq_zero_of_summable (y : ℝ) {θ : ℕ → ℝ}
    (hsum : Summable θ) :
    volume (inhomCoprimeApproximableSet y θ) = 0 :=
  volume_eq_zero_of_add_intCast_of_inter_Icc_eq_zero
    (fun _ z ↦ add_intCast_mem_inhomCoprimeApproximableSet_iff z)
    (volume_inhomCoprimeApproximableSet_inter_Icc_eq_zero_of_summable y hsum)

end SzuszTheorem

/-! ### Harmonic Specialization, Point Exclusions, and Divergence Sharpness -/

section Witnesses

/-- **Harmonic inhomogeneous coprime approximation**: for every shift $y \in \mathbb{R}$ and every
constant $c > 0$, Lebesgue-almost every $x \in \mathbb{R}$ admits infinitely many coprime pairs
$(p, q)$ with $q \ge 1$ and $|q x - p - y| < c / q$. -/
theorem ae_mem_inhomCoprimeApproximableSet_div_const (y : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x : ℝ, x ∈ inhomCoprimeApproximableSet y (fun q ↦ c / (q : ℝ)) := by
  let b_seq : ℕ → ℝ := fun q_idx ↦ if q_idx = 0 then c else c / (q_idx : ℝ) ^ 2
  have hb : ∀ q_idx, 0 ≤ b_seq q_idx := fun q_idx ↦ by
    dsimp only [b_seq]; split_ifs <;> positivity
  have hanti : AntitoneOn b_seq (Set.Ici 1) := by
    intro q₁ hq₁ q₂ hq₂ hle
    have h1 : 1 ≤ q₁ := hq₁
    have h2 : 1 ≤ q₂ := hq₂
    dsimp only [b_seq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hq_leR : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr hle
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr)
  have hdiv : ¬ Summable (fun q_idx : ℕ ↦ (q_idx : ℝ) * b_seq q_idx) := by
    intro hsum
    have hsum_succ : Summable (fun n : ℕ ↦ c * (((n + 1 : ℕ) : ℝ))⁻¹) := by
      refine ((summable_nat_add_iff 1).mpr hsum).congr fun n ↦ ?_
      dsimp only [b_seq]
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      field_simp [hpos.ne']
    have hsum_inv_succ : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) := by
      simpa [inv_mul_cancel_left₀ hc.ne'] using hsum_succ.mul_left c⁻¹
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum_inv_succ)
  filter_upwards [ae_mem_inhomCoprimeApproximableSet y hb hanti hdiv] with x hx
  refine inhomCoprimeApproximableSet_mono (fun q_idx hq ↦ ?_) hx
  dsimp only [b_seq]
  rw [ite_eq_right (by omega)]
  have hqR : (0 : ℝ) < q_idx := Nat.cast_pos.mpr hq
  exact le_of_eq (by field_simp [hqR.ne'])

/-- Explicit non-membership witness at $y = 1 / 2$ and $\theta(q) = 1 / (4 q)$: although
`inhomCoprimeApproximableSet (1 / 2) (fun q ↦ 1 / (4 * q))` has full Lebesgue measure on
$\mathbb{R}$, $0$ does not belong to it because $|-p - 1 / 2| \ge 1 / 2 > 1 / (4 q)$ for all
$p \in \mathbb{Z}$ and $q \ge 1$. -/
theorem notMem_inhomCoprimeApproximableSet_half_div_four :
    (0 : ℝ) ∉ inhomCoprimeApproximableSet (1 / 2) (fun q ↦ 1 / (4 * (q : ℝ))) := by
  rw [mem_inhomCoprimeApproximableSet]
  intro hinf
  obtain ⟨⟨p, q_int⟩, hq1, _, hlt⟩ := hinf.nonempty
  have hq_ge1 : (1 : ℝ) ≤ (q_int.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ q_int.natAbs)
  have h14 : 1 / (4 * (q_int.natAbs : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2p : 1 ≤ |(2 * p + 1 : ℤ)| := by
    by_cases hp : 0 ≤ p
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have h2pR : (1 : ℝ) ≤ |2 * (p : ℝ) + 1| := by exact_mod_cast h2p
  have heq : |(q_int : ℝ) * 0 - (p : ℝ) - 1 / 2| = |2 * (p : ℝ) + 1| / 2 := by
    have h1 : (q_int : ℝ) * 0 - (p : ℝ) - 1 / 2 = -((2 * (p : ℝ) + 1) / 2) := by ring
    rw [h1, abs_neg, abs_div]
    simp only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith

/-- Explicit non-membership witness at $y = 0$ and $\theta(q) = 1 / (2 q)$: $0$ admits only the
single coprime pair $(0, 1)$, since $|p| < 1 / (2 q) \le 1 / 2$ forces $p = 0$ and
$\gcd(0, q) = 1$ forces $q = 1$. -/
theorem notMem_inhomCoprimeApproximableSet_zero_div_two :
    (0 : ℝ) ∉ inhomCoprimeApproximableSet 0 (fun q ↦ 1 / (2 * (q : ℝ))) := by
  rw [mem_inhomCoprimeApproximableSet]
  intro hinf
  refine hinf ((Set.finite_singleton ((0 : ℤ), (1 : ℤ))).subset ?_)
  rintro ⟨p, q_int⟩ ⟨hq1, hcop, hlt⟩
  have hq_ge1 : (1 : ℝ) ≤ (q_int.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ q_int.natAbs)
  have h12 : 1 / (2 * (q_int.natAbs : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp_abs : |(p : ℝ)| < 1 := by
    have heq : |(q_int : ℝ) * 0 - (p : ℝ) - 0| = |(p : ℝ)| := by simp
    linarith
  have hp0 : p = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hp_abs)
  subst hp0
  have hq_eq1 : q_int = 1 := by
    have hgcd := Int.isCoprime_iff_gcd_eq_one.mp hcop
    simp only [Int.gcd_zero_left] at hgcd
    omega
  exact Set.mem_singleton_iff.mpr (Prod.ext rfl hq_eq1)

/-- **Sharpness of divergence in Szüsz's Theorem**: for every real shift $y \in \mathbb{R}$, there
exists a strictly positive antitone sequence $b : \mathbb{N} \to \mathbb{R}$ ($b(0) = 1$,
$b(q) = q^{-3}$ for $q \ge 1$) such that $\sum_{q=0}^\infty q b(q) < \infty$ and
`volume (inhomCoprimeApproximableSet y (fun q ↦ q * b q)) = 0`. -/
theorem exists_antitone_summable_volume_inhomCoprimeApproximableSet_eq_zero (y : ℝ) :
    ∃ b : ℕ → ℝ, (∀ q, 0 < b q) ∧ Antitone b ∧
      Summable (fun q : ℕ ↦ (q : ℝ) * b q) ∧
      volume (inhomCoprimeApproximableSet y (fun q ↦ (q : ℝ) * b q)) = 0 := by
  let b_seq : ℕ → ℝ := fun q_idx ↦ if q_idx = 0 then 1 else 1 / (q_idx : ℝ) ^ 3
  have hb : ∀ q_idx, 0 < b_seq q_idx := fun q_idx ↦ by
    dsimp only [b_seq]
    split_ifs with h0
    · positivity
    · have : (0 : ℝ) < q_idx := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      positivity
  have hanti : Antitone b_seq := antitone_nat_of_succ_le fun q_idx ↦ by
    by_cases h0 : q_idx = 0
    · subst h0; dsimp only [b_seq]; norm_num
    · dsimp only [b_seq]
      rw [ite_eq_right h0, ite_eq_right (Nat.succ_ne_zero q_idx)]
      have hle : (q_idx : ℝ) ≤ ((q_idx + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ q_idx)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hsum : Summable (fun q_idx : ℕ ↦ (q_idx : ℝ) * b_seq q_idx) := by
    refine (Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)).congr fun q_idx ↦ ?_
    by_cases h0 : q_idx = 0
    · subst h0; simp [b_seq]
    · dsimp only [b_seq]
      rw [ite_eq_right h0]
      have hqR : (q_idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hqR]
  exact ⟨b_seq, hb, hanti, hsum, volume_inhomCoprimeApproximableSet_eq_zero_of_summable y hsum⟩

end Witnesses

/-! ### Canonical Open Conjecture: Inhomogeneous Duffin–Schaeffer for Linear Forms -/

section OpenConjecture

/-- **Inhomogeneous Duffin–Schaeffer Conjecture for Systems of Linear Forms**
(Demi Allen and Felipe A. Ramírez, *Mathematische Zeitschrift* 308 (2024), Conjecture 1): for
integers $m \ge 1$ and $1 \le n \le 2$, every shift $y \in \mathbb{R}^m$, and every nonnegative
approximation function $\psi : \mathbb{N} \to \mathbb{R}$ such that the coprime volume series
$$\sum_{q \in \mathbb{Z}^n \setminus \{0\}}
  \left(\frac{\varphi(\gcd(q_1, \dots, q_n))}{\gcd(q_1, \dots, q_n)} \,
  \psi(\|q\|_\infty)\right)^m$$
diverges, Lebesgue-almost every matrix $x \in \mathbb{R}^{n \times m}$ admits infinitely many
integer pairs $(p, q) \in \mathbb{Z}^m \times (\mathbb{Z}^n \setminus \{0\})$ satisfying
$\gcd(|p_i|, \gcd(q_1, \dots, q_n)) = 1$ and $|(q x)_i - p_i - y_i| < \psi(\|q\|_\infty)$ for all
$i \in \mathrm{Fin}\, m$.

Known solved special cases include the homogeneous one-dimensional case $m = n = 1, y = 0$
(Dimitris Koukoulopoulos and James Maynard, *Annals of Mathematics* 192 (2020), 251–307) and the
homogeneous simultaneous case $n = 1, m \ge 2, y = 0$ (Andrew D. Pollington and Robert C. Vaughan,
*Mathematika* 37 (1990), 190–200). -/
@[expose] def InhomogeneousDuffinSchaefferLinearFormsConjecture : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → n ≤ 2 → ∀ (y : Fin m → ℝ) (ψ : ℕ → ℝ),
    (∀ k, 0 ≤ ψ k) →
    ¬ Summable (fun q : Fin n → ℤ ↦
      if q = 0 then 0 else
        ((Nat.totient (Finset.univ.gcd fun i ↦ (q i).natAbs) : ℝ) *
          ψ (MeasureTheory.linFormSupNorm q) /
          ((Finset.univ.gcd fun i ↦ (q i).natAbs : ℕ) : ℝ)) ^ m) →
    ∀ᵐ x : Fin n × Fin m → ℝ,
      {pq : (Fin m → ℤ) × (Fin n → ℤ) |
        pq.2 ≠ 0 ∧
        (∀ i : Fin m, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
        ∀ i : Fin m,
          |MeasureTheory.linFormMul pq.2 x i - (pq.1 i : ℝ) - y i| <
            ψ (MeasureTheory.linFormSupNorm pq.2)}.Infinite

/-- Definitional unfolding of
`PaperLib.DiophantineApproximation.InhomogeneousDuffinSchaefferLinearFormsConjecture`. -/
theorem inhomogeneousDuffinSchaefferLinearFormsConjecture_def :
    InhomogeneousDuffinSchaefferLinearFormsConjecture =
      (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → n ≤ 2 → ∀ (y : Fin m → ℝ) (ψ : ℕ → ℝ),
        (∀ k, 0 ≤ ψ k) →
        ¬ Summable (fun q : Fin n → ℤ ↦
          if q = 0 then 0 else
            ((Nat.totient (Finset.univ.gcd fun i ↦ (q i).natAbs) : ℝ) *
              ψ (MeasureTheory.linFormSupNorm q) /
              ((Finset.univ.gcd fun i ↦ (q i).natAbs : ℕ) : ℝ)) ^ m) →
        ∀ᵐ x : Fin n × Fin m → ℝ,
          {pq : (Fin m → ℤ) × (Fin n → ℤ) |
            pq.2 ≠ 0 ∧
            (∀ i : Fin m, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
            ∀ i : Fin m,
              |MeasureTheory.linFormMul pq.2 x i - (pq.1 i : ℝ) - y i| <
                ψ (MeasureTheory.linFormSupNorm pq.2)}.Infinite) :=
  rfl

/-- Characterization of
`PaperLib.DiophantineApproximation.InhomogeneousDuffinSchaefferLinearFormsConjecture`. -/
theorem inhomogeneousDuffinSchaefferLinearFormsConjecture_iff :
    InhomogeneousDuffinSchaefferLinearFormsConjecture ↔
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → n ≤ 2 → ∀ (y : Fin m → ℝ) (ψ : ℕ → ℝ),
        (∀ k, 0 ≤ ψ k) →
        ¬ Summable (fun q : Fin n → ℤ ↦
          if q = 0 then 0 else
            ((Nat.totient (Finset.univ.gcd fun i ↦ (q i).natAbs) : ℝ) *
              ψ (MeasureTheory.linFormSupNorm q) /
              ((Finset.univ.gcd fun i ↦ (q i).natAbs : ℕ) : ℝ)) ^ m) →
        ∀ᵐ x : Fin n × Fin m → ℝ,
          {pq : (Fin m → ℤ) × (Fin n → ℤ) |
            pq.2 ≠ 0 ∧
            (∀ i : Fin m, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
            ∀ i : Fin m,
              |MeasureTheory.linFormMul pq.2 x i - (pq.1 i : ℝ) - y i| <
                ψ (MeasureTheory.linFormSupNorm pq.2)}.Infinite :=
  Iff.rfl

/-- **One-dimensional specialization of `InhomogeneousDuffinSchaefferLinearFormsConjecture`**:
assuming the conjecture, for every shift $y \in \mathbb{R}$ and every nonnegative
$\psi : \mathbb{N} \to \mathbb{R}$ with $\sum_{q=1}^\infty \varphi(q) \psi(q) / q = \infty$,
Lebesgue-almost every $x \in \mathbb{R}$ belongs to
`inhomCoprimeApproximableSet y ψ ∪ inhomCoprimeApproximableSet (-y) ψ` (splitting signed nonzero
denominators $q \in \mathbb{Z} \setminus \{0\}$ into $q \ge 1$ and $q \le -1$). -/
theorem ae_mem_inhomCoprimeApproximableSet_or_neg_of_conjecture
    (hconj : InhomogeneousDuffinSchaefferLinearFormsConjecture) (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ k, 0 ≤ ψ k)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    ∀ᵐ x : ℝ, x ∈ inhomCoprimeApproximableSet y ψ ∨ x ∈ inhomCoprimeApproximableSet (-y) ψ := by
  -- Step 1: Embed `ℕ` into `Fin 1 → ℤ` to verify divergence of the `(1, 1)` linear-form series.
  have hdiv_vec : ¬ Summable (fun q_vec : Fin 1 → ℤ ↦
      if q_vec = 0 then 0 else
        ((Nat.totient (Finset.univ.gcd fun i ↦ (q_vec i).natAbs) : ℝ) *
          ψ (MeasureTheory.linFormSupNorm q_vec) /
          ((Finset.univ.gcd fun i ↦ (q_vec i).natAbs : ℕ) : ℝ)) ^ 1) := by
    intro hsum
    let emb : ℕ → Fin 1 → ℤ := fun k _ ↦ (k : ℤ)
    have hemb_inj : Function.Injective emb := fun a b h ↦ by
      have h0 := congrFun h 0
      exact Int.ofNat.inj h0
    refine hdiv ((hsum.comp_injective hemb_inj).congr fun k ↦ ?_)
    dsimp only [Function.comp_def, emb]
    by_cases hk : k = 0
    · subst hk
      have hz : (fun _ : Fin 1 ↦ ((0 : ℕ) : ℤ)) = 0 := by ext; simp
      rw [hz]; simp
    · have hnz : (fun _ : Fin 1 ↦ (k : ℤ)) ≠ 0 := fun h ↦
        hk (Int.ofNat.inj (congrFun h 0))
      rw [ite_eq_right hnz, pow_one]
      have hgcd : (Finset.univ.gcd fun _ : Fin 1 ↦ ((k : ℤ)).natAbs) = k := by simp
      have hsup : MeasureTheory.linFormSupNorm (fun _ : Fin 1 ↦ (k : ℤ)) = k := by
        simp [MeasureTheory.linFormSupNorm_def]
      rw [hgcd, hsup]
  -- Step 2: Apply `hconj` with `m = n = 1` and push the full-measure set back to `ℝ`.
  have hae_mat := hconj 1 1 le_rfl le_rfl (by omega) (fun _ ↦ y) ψ hψ hdiv_vec
  let instU : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun ⟨i, j⟩ ↦ Prod.ext (Fin.eq_zero i) (Fin.eq_zero j)⟩
  let matEquiv : (Fin 1 × Fin 1 → ℝ) ≃ᵐ ℝ :=
    @MeasurableEquiv.funUnique (Fin 1 × Fin 1) ℝ instU _
  have hmp : MeasurePreserving matEquiv volume volume :=
    @MeasureTheory.volume_preserving_funUnique (Fin 1 × Fin 1) ℝ instU _
  have hae_real : ∀ᵐ x : ℝ,
      {pq : (Fin 1 → ℤ) × (Fin 1 → ℤ) |
        pq.2 ≠ 0 ∧
        (∀ i : Fin 1, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
        ∀ i : Fin 1,
          |MeasureTheory.linFormMul pq.2 (matEquiv.symm x) i - (pq.1 i : ℝ) - y| <
            ψ (MeasureTheory.linFormSupNorm pq.2)}.Infinite :=
    mem_ae_iff.mpr (hmp.symm.quasiMeasurePreserving.preimage_null (mem_ae_iff.mp hae_mat))
  -- Step 3: Split infinitely many solutions into `q ≥ 1` and `q ≤ -1` branches.
  filter_upwards [hae_real] with x hx
  let S_pos := {pq : (Fin 1 → ℤ) × (Fin 1 → ℤ) | 1 ≤ pq.2 0 ∧
    (∀ i : Fin 1, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
    ∀ i : Fin 1, |MeasureTheory.linFormMul pq.2 (matEquiv.symm x) i - (pq.1 i : ℝ) - y| <
      ψ (MeasureTheory.linFormSupNorm pq.2)}
  let S_neg := {pq : (Fin 1 → ℤ) × (Fin 1 → ℤ) | pq.2 0 ≤ -1 ∧
    (∀ i : Fin 1, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
    ∀ i : Fin 1, |MeasureTheory.linFormMul pq.2 (matEquiv.symm x) i - (pq.1 i : ℝ) - y| <
      ψ (MeasureTheory.linFormSupNorm pq.2)}
  have hsub_union : {pq : (Fin 1 → ℤ) × (Fin 1 → ℤ) |
      pq.2 ≠ 0 ∧
      (∀ i : Fin 1, Nat.gcd (pq.1 i).natAbs (Finset.univ.gcd fun j ↦ (pq.2 j).natAbs) = 1) ∧
      ∀ i : Fin 1, |MeasureTheory.linFormMul pq.2 (matEquiv.symm x) i - (pq.1 i : ℝ) - y| <
        ψ (MeasureTheory.linFormSupNorm pq.2)} ⊆ S_pos ∪ S_neg := by
    rintro pq ⟨hne, h1, h2⟩
    have h0_ne : pq.2 0 ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    rcases (by omega : 1 ≤ pq.2 0 ∨ pq.2 0 ≤ -1) with hpos | hneg
    · exact Or.inl ⟨hpos, h1, h2⟩
    · exact Or.inr ⟨hneg, h1, h2⟩
  have hsymm_val : matEquiv.symm x (0, 0) = x := rfl
  have hor : S_pos.Infinite ∨ S_neg.Infinite := by
    by_contra hnot; push Not at hnot
    exact (hx.mono hsub_union) (hnot.1.union hnot.2)
  rcases hor with hpos_inf | hneg_inf
  · left
    rw [mem_inhomCoprimeApproximableSet]
    let proj_pos : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) → ℤ × ℤ := fun pq ↦ (pq.1 0, pq.2 0)
    have hinj : Function.Injective proj_pos := fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h1)
        (funext fun i ↦ by rw [Fin.eq_zero i]; exact h2)
    refine (hpos_inf.image hinj.injOn).mono ?_
    rintro _ ⟨pq, ⟨hq1, hcop, hlt⟩, rfl⟩
    refine ⟨hq1, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      have hcop0 := hcop 0
      simpa [Int.gcd] using hcop0
    · have hlt0 := hlt 0
      have hmul0 : MeasureTheory.linFormMul pq.2 (matEquiv.symm x) 0 = (pq.2 0 : ℝ) * x := by
        simp [MeasureTheory.linFormMul_apply, hsymm_val]
      have hsup0 : MeasureTheory.linFormSupNorm pq.2 = (pq.2 0).natAbs := by
        simp [MeasureTheory.linFormSupNorm_def]
      rwa [hmul0, hsup0] at hlt0
  · right
    rw [mem_inhomCoprimeApproximableSet]
    let proj_neg : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) → ℤ × ℤ := fun pq ↦ (-pq.1 0, -pq.2 0)
    have hinj : Function.Injective proj_neg := fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact neg_inj.mp h1)
        (funext fun i ↦ by rw [Fin.eq_zero i]; exact neg_inj.mp h2)
    refine (hneg_inf.image hinj.injOn).mono ?_
    rintro _ ⟨pq, ⟨hq_neg, hcop, hlt⟩, rfl⟩
    dsimp only [proj_neg]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      have hcop0 := hcop 0
      simpa [Int.gcd] using hcop0
    · have hlt0 := hlt 0
      have hmul0 : MeasureTheory.linFormMul pq.2 (matEquiv.symm x) 0 = (pq.2 0 : ℝ) * x := by
        simp [MeasureTheory.linFormMul_apply, hsymm_val]
      have hsup0 : MeasureTheory.linFormSupNorm pq.2 = (-pq.2 0).natAbs := by
        simp [MeasureTheory.linFormSupNorm_def]
      rw [hmul0, hsup0] at hlt0
      have habs_eq : |((-pq.2 0 : ℤ) : ℝ) * x - ((-pq.1 0 : ℤ) : ℝ) - (-y)| =
          |(pq.2 0 : ℝ) * x - (pq.1 0 : ℝ) - y| := by
        have hid : ((-pq.2 0 : ℤ) : ℝ) * x - ((-pq.1 0 : ℤ) : ℝ) - (-y) =
            -((pq.2 0 : ℝ) * x - (pq.1 0 : ℝ) - y) := by push_cast; ring
        rw [hid, abs_neg]
      rwa [habs_eq]

/-- **Homogeneous one-dimensional specialization of
`InhomogeneousDuffinSchaefferLinearFormsConjecture`**: at shift $y = 0$, the conjecture yields full
Lebesgue measure of `inhomCoprimeApproximableSet 0 ψ` for every nonnegative
$\psi : \mathbb{N} \to \mathbb{R}$ with $\sum_{q=1}^\infty \varphi(q) \psi(q) / q = \infty$. -/
theorem ae_mem_inhomCoprimeApproximableSet_zero_of_conjecture
    (hconj : InhomogeneousDuffinSchaefferLinearFormsConjecture) {ψ : ℕ → ℝ}
    (hψ : ∀ k, 0 ≤ ψ k)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    ∀ᵐ x : ℝ, x ∈ inhomCoprimeApproximableSet 0 ψ := by
  filter_upwards [ae_mem_inhomCoprimeApproximableSet_or_neg_of_conjecture hconj 0 hψ hdiv] with x hx
  simpa using hx

end OpenConjecture

end PaperLib.DiophantineApproximation
