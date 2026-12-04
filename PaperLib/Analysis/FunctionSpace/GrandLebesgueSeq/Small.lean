module

public import PaperLib.Analysis.FunctionSpace.GrandLebesgueSeq.Grand
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Basic.Denumerable
import TauCeti.Analysis.MeanInequalities

/-!
# Small Lebesgue Sequence Spaces

This module defines Fiorenza's small Lebesgue sequence spaces $\ell^{q)', \theta}$ over index types
$\iota$ and Banach spaces $E$:
\[
  \lVert y \rVert_{\ell^{q)', \theta}}
  \coloneqq \inf_{\substack{\lVert y_k \rVert = \sum_{j \in \iota} a_{k, j} \\ a_{k, j} \ge 0}}
    \sum_{j \in \iota} \inf_{\varepsilon > 0}
      \varepsilon^{\frac{-\theta}{q(1 + \varepsilon)}}
      \left( \sum_{k \in \iota} a_{k, j}^{(q(1 + \varepsilon))'}
        \right)^{\frac{1}{(q(1 + \varepsilon))'}},
\]
where $r' = r / (r - 1)$ denotes the Hölder conjugate exponent of $r > 1$.

## Main definitions

* `PaperLib.MeasureTheory.conjExp`: conjugate exponent $(q(1 + \varepsilon))'$ for $1 \le q$ and
  $\varepsilon > 0$.
* `PaperLib.MeasureTheory.eSmallAtomNorm`, `PaperLib.MeasureTheory.eSmallSeqNormENNReal`,
  `PaperLib.MeasureTheory.eSmallSeqNorm`, `PaperLib.MeasureTheory.MemSmallSeq`: atomic building
  block, extended small sequence seminorm in $[0, \infty]$, and membership predicate.
* `PaperLib.MeasureTheory.fiorenzaTrunc`: Fiorenza's partial-sum truncation on $\mathbb{Z}$ for
  dominated nonnegative sequences $0 \le y_k \le x_k$.
* `PaperLib.MeasureTheory.SmallSeqSpace`: the Banach space $\ell^{q)', \theta}(\iota, E)$ for
  $1 \le q < \infty$, $\theta > 0$, and countably infinite $\iota$ (`NormedAddCommGroup`,
  `NormedSpace`, `CompleteSpace`).

## Main results

* `PaperLib.MeasureTheory.holderConjugate_conjExp`: Hölder conjugacy of $q(1 + \varepsilon)$ and
  `conjExp q ε`.
* `PaperLib.MeasureTheory.fiorenzaTrunc_nonneg`, `PaperLib.MeasureTheory.fiorenzaTrunc_le`,
  `PaperLib.MeasureTheory.hasSum_sub_fiorenzaTrunc`: unconditional exact telescoping decomposition
  for Fiorenza's truncation on $\mathbb{Z}$.
* `PaperLib.MeasureTheory.eSmallSeqNorm_mono`,
  `PaperLib.MeasureTheory.enorm_apply_le_eSmallSeqNorm`,
  `PaperLib.MeasureTheory.eSmallSeqNorm_tsum_le`, `PaperLib.MeasureTheory.eSmallSeqNorm_add_le`:
  lattice monotonicity, Lambert-$W$ coordinate domination, countable Riesz–Fischer subadditivity
  (via $\mathbb{N} \times \iota \simeq \iota$), and triangle inequality.
* `PaperLib.MeasureTheory.tsum_enorm_mul_le_eGrandSeqNorm_mul_eSmallSeqNorm`,
  `PaperLib.MeasureTheory.tsum_mul_le_norm_mul_norm`: Hölder's inequality between
  $\ell^{q), \theta}$ and $\ell^{q)', \theta}$.

## References

* A. Fiorenza, G. E. Karadzhov, *Grand and small Lebesgue spaces and their analogs*,
  Z. Anal. Anwend. 23 (2004), 657–681, DOI: `10.4171/zaa/1215`.
* C. Capone, A. Fiorenza, *On small Lebesgue spaces*,
  J. Funct. Spaces Appl. 3 (2005), 73–89, DOI: `10.1155/2005/192538`.
* G. Di Fratta, A. Fiorenza, *A direct approach to the duality of grand and small Lebesgue spaces*,
  Nonlinear Anal. 70 (2008), 2582–2592, DOI: `10.1016/j.na.2008.03.044`.
* H. Triebel, *Theory of Function Spaces*, Springer, 1983, ISBN: `9783034604154`.
* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  DOI: `10.1007/978-3-662-07731-3`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section Definitions

/-- Conjugate exponent $(q(1 + \varepsilon))' = \frac{q(1 + \varepsilon)}{q(1 + \varepsilon) - 1}$
for $q \ge 1$ and $\varepsilon > 0$. -/
@[expose] noncomputable def conjExp (q ε : ℝ) : ℝ :=
  (q * (1 + ε)) / (q * (1 + ε) - 1)

theorem conjExp_def (q ε : ℝ) :
    conjExp q ε = (q * (1 + ε)) / (q * (1 + ε) - 1) := rfl

/-- Hölder conjugacy between $q(1 + \varepsilon)$ and `conjExp q ε` for $1 \le q$ and
$\varepsilon > 0$. -/
theorem holderConjugate_conjExp {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    Real.HolderConjugate (q * (1 + ε)) (conjExp q ε) := by
  rw [Real.holderConjugate_iff]
  have hr : 1 < q * (1 + ε) := by nlinarith
  have hr1 : q * (1 + ε) - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  refine ⟨hr, ?_⟩
  rw [conjExp_def]
  field_simp [hr1]
  ring

theorem one_lt_conjExp {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    1 < conjExp q ε :=
  (holderConjugate_conjExp hq hε).symm.lt

theorem conjExp_pos {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    0 < conjExp q ε :=
  zero_lt_one.trans (one_lt_conjExp hq hε)

/-- Atomic building block $\inf_{\varepsilon > 0} \varepsilon^{\frac{-\theta}{q(1 + \varepsilon)}}
\left(\sum_{k \in \iota} b_k^{(q(1 + \varepsilon))'}\right)^{\frac{1}{(q(1 + \varepsilon))'}}$
in $[0, \infty]$ for a nonnegative family $b : \iota \to [0, \infty]$. -/
@[expose] noncomputable def eSmallAtomNorm (q θ : ℝ) {ι : Type*} (b : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ // 0 < ε},
    ENNReal.ofReal (ε.1 ^ (-θ / (q * (1 + ε.1)))) *
      (∑' k : ι, b k ^ conjExp q ε.1) ^ (1 / conjExp q ε.1)

/-- Extended small Lebesgue sequence seminorm $\lVert u \rVert_{\ell^{q)', \theta}}$ in
$[0, \infty]$ for a nonnegative family $u : \iota \to [0, \infty]$. -/
@[expose] noncomputable def eSmallSeqNormENNReal (q θ : ℝ) {ι : Type*} (u : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ a : {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = u k},
    ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ a.1 k j)

/-- Extended small Lebesgue sequence seminorm $\lVert y \rVert_{\ell^{q)', \theta}}$ in
$[0, \infty]$ for a family $y : \iota \to E$. -/
@[expose] noncomputable def eSmallSeqNorm (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E]
    (y : ι → E) : ℝ≥0∞ :=
  eSmallSeqNormENNReal q θ (fun k ↦ ‖y k‖ₑ)

/-- Membership predicate for the small Lebesgue sequence space $\ell^{q)', \theta}(\iota, E)$. -/
@[expose] def MemSmallSeq (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (y : ι → E) : Prop :=
  eSmallSeqNorm q θ y < ⊤

theorem eSmallAtomNorm_def (q θ : ℝ) {ι : Type*} (b : ι → ℝ≥0∞) :
    eSmallAtomNorm q θ b =
      ⨅ ε : {ε : ℝ // 0 < ε},
        ENNReal.ofReal (ε.1 ^ (-θ / (q * (1 + ε.1)))) *
          (∑' k : ι, b k ^ conjExp q ε.1) ^ (1 / conjExp q ε.1) := rfl

theorem eSmallSeqNormENNReal_def (q θ : ℝ) {ι : Type*} (u : ι → ℝ≥0∞) :
    eSmallSeqNormENNReal q θ u =
      ⨅ a : {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = u k},
        ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ a.1 k j) := rfl

theorem eSmallSeqNorm_def (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (y : ι → E) :
    eSmallSeqNorm q θ y = eSmallSeqNormENNReal q θ (fun k ↦ ‖y k‖ₑ) := rfl

theorem memSmallSeq_def (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (y : ι → E) :
    MemSmallSeq q θ y = (eSmallSeqNorm q θ y < ⊤) := rfl

@[simp]
theorem memSmallSeq_iff {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E] {y : ι → E} :
    MemSmallSeq q θ y ↔ eSmallSeqNorm q θ y < ⊤ := Iff.rfl

end Definitions

section FiorenzaTruncation

/-- Fiorenza's partial-sum truncation on $\mathbb{Z}$: given a decomposition $a_{k, j} \ge 0$ of
$x_k = \sum_{j \in \mathbb{Z}} a_{k, j}$ and $0 \le y_k \le x_k$,
\[
  z_{k, j} =
  \begin{cases}
    a_{k, j} - \max\!\left(y_k - \sum_{i = -\infty}^{j - 1} a_{k, i},\; 0\right),
      & \text{if } \sum_{i = -\infty}^j a_{k, i} > y_k, \\
    0, & \text{otherwise.}
  \end{cases}
\] -/
@[expose] noncomputable def fiorenzaTrunc (a : ℤ → ℤ → ℝ) (y : ℤ → ℝ) (k j : ℤ) : ℝ :=
  if y k < ∑' n : ℕ, a k (j - n) then
    a k j - max (y k - ∑' n : ℕ, a k ((j - 1) - n)) 0
  else 0

private lemma summable_sub_nat {a : ℤ → ℝ} {x : ℝ} (hasum : HasSum a x) (j : ℤ) :
    Summable (fun n : ℕ ↦ a (j - n)) :=
  hasum.summable.comp_injective fun m n h ↦ by omega

private lemma tsum_sub_nat_eq_add {a : ℤ → ℝ} {x : ℝ} (hasum : HasSum a x) (j : ℤ) :
    (∑' n : ℕ, a (j - n)) = a j + ∑' n : ℕ, a ((j - 1) - n) := by
  have h := (summable_sub_nat hasum j).tsum_eq_zero_add
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  rw [h]
  congr 1
  refine tsum_congr fun n ↦ ?_
  ring_nf

/-- Nonnegativity of Fiorenza's truncation: $0 \le z_{k, j}$. -/
theorem fiorenzaTrunc_nonneg {a : ℤ → ℤ → ℝ} {x y : ℤ → ℝ}
    (ha0 : ∀ k j, 0 ≤ a k j) (hasum : ∀ k, HasSum (a k) (x k)) (k j : ℤ) :
    0 ≤ fiorenzaTrunc a y k j := by
  rw [fiorenzaTrunc]
  split_ifs with hlt
  · have hP : (∑' n : ℕ, a k (j - n)) = a k j + ∑' n : ℕ, a k ((j - 1) - n) :=
      tsum_sub_nat_eq_add (hasum k) j
    have hprev : 0 ≤ ∑' n : ℕ, a k ((j - 1) - n) := tsum_nonneg fun n ↦ ha0 k _
    have hle : y k - ∑' n : ℕ, a k ((j - 1) - n) ≤ a k j := by linarith
    exact sub_nonneg.mpr (max_le hle (ha0 k j))
  · exact le_rfl

/-- Domination of Fiorenza's truncation: $z_{k, j} \le a_{k, j}$. -/
theorem fiorenzaTrunc_le {a : ℤ → ℤ → ℝ} (ha0 : ∀ k j, 0 ≤ a k j) (y : ℤ → ℝ) (k j : ℤ) :
    fiorenzaTrunc a y k j ≤ a k j := by
  rw [fiorenzaTrunc]
  split_ifs
  · exact sub_le_self _ (le_max_right _ _)
  · exact ha0 k j

private lemma sub_fiorenzaTrunc_eq {a : ℤ → ℝ} {x y : ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (hasum : HasSum a x) (j : ℤ) :
    a j - (if y < ∑' n : ℕ, a (j - n) then
        a j - max (y - ∑' n : ℕ, a ((j - 1) - n)) 0 else 0) =
      min (∑' n : ℕ, a (j - n)) y - min (∑' n : ℕ, a ((j - 1) - n)) y := by
  have hP := tsum_sub_nat_eq_add hasum j
  split_ifs with hlt
  · rw [sub_sub_cancel, min_eq_right hlt.le]
    rcases le_total (∑' n : ℕ, a ((j - 1) - n)) y with h1 | h2
    · rw [max_eq_left (sub_nonneg.mpr h1), min_eq_left h1]
    · rw [max_eq_right (sub_nonpos.mpr h2), min_eq_right h2, sub_self]
  · push Not at hlt
    have hprev : (∑' n : ℕ, a ((j - 1) - n)) ≤ ∑' n : ℕ, a (j - n) := by linarith [ha0 j]
    rw [sub_zero, min_eq_left hlt, min_eq_left (hprev.trans hlt), hP]
    ring

private lemma sum_Icc_sub_fiorenzaTrunc {a : ℤ → ℝ} {x y : ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (hasum : HasSum a x) (m : ℕ) :
    (∑ j ∈ Finset.Icc (-m : ℤ) m, (a j - (if y < ∑' n : ℕ, a (j - n) then
        a j - max (y - ∑' n : ℕ, a ((j - 1) - n)) 0 else 0))) =
      min (∑' n : ℕ, a ((m : ℤ) - n)) y - min (∑' n : ℕ, a ((-1 - m : ℤ) - n)) y := by
  let P : ℤ → ℝ := fun j ↦ ∑' n : ℕ, a (j - n)
  let F : ℕ → ℝ := fun idx ↦ min (P ((idx : ℤ) - m - 1)) y
  have hbij : (∑ j ∈ Finset.Icc (-m : ℤ) m, (min (P j) y - min (P (j - 1)) y)) =
      ∑ idx ∈ Finset.range (2 * m + 1), (F (idx + 1) - F idx) := by
    refine Finset.sum_bij'
      (fun j _ ↦ (j + m).toNat)
      (fun idx _ ↦ (idx : ℤ) - m)
      (fun j hj ↦ ?_)
      (fun idx hidx ↦ ?_)
      (fun j hj ↦ ?_)
      (fun idx _ ↦ ?_)
      (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hidx
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc] at hj
      omega
    · simp
    · rw [Finset.mem_Icc] at hj
      have h1 : (((j + m).toNat + 1 : ℕ) : ℤ) - m - 1 = j := by omega
      have h2 : (((j + m).toNat : ℕ) : ℤ) - m - 1 = j - 1 := by omega
      simp only [F, h1, h2]
  calc (∑ j ∈ Finset.Icc (-m : ℤ) m, (a j - (if y < ∑' n : ℕ, a (j - n) then
          a j - max (y - ∑' n : ℕ, a ((j - 1) - n)) 0 else 0)))
      = ∑ j ∈ Finset.Icc (-m : ℤ) m, (min (P j) y - min (P (j - 1)) y) := by
          refine Finset.sum_congr rfl fun j _ ↦ sub_fiorenzaTrunc_eq ha0 hasum j
    _ = ∑ idx ∈ Finset.range (2 * m + 1), (F (idx + 1) - F idx) := hbij
    _ = F (2 * m + 1) - F 0 := Finset.sum_range_sub F (2 * m + 1)
    _ = min (P m) y - min (P (-1 - m)) y := by
          simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
          ring_nf

private lemma tendsto_partial_pos {a : ℤ → ℝ} {x : ℝ} (hasum : HasSum a x) :
    Tendsto (fun m : ℕ ↦ ∑' n : ℕ, a ((m : ℤ) - n)) atTop (𝓝 x) := by
  have h1 : Summable (fun n : ℕ ↦ a n) :=
    hasum.summable.comp_injective Nat.cast_injective
  have h2 : Summable (fun n : ℕ ↦ a (-(n + 1 : ℤ))) :=
    hasum.summable.comp_injective fun m n h ↦ by omega
  have hx : (∑' n : ℕ, a n) + ∑' n : ℕ, a (-(n + 1 : ℤ)) = x := by
    rw [← tsum_of_nat_of_neg_add_one h1 h2, hasum.tsum_eq]
  have heq : ∀ m : ℕ, (∑' n : ℕ, a ((m : ℤ) - n)) =
      (∑ k ∈ Finset.range (m + 1), a k) + ∑' n : ℕ, a (-(n + 1 : ℤ)) := by
    intro m
    have hsplit := (summable_sub_nat hasum m).sum_add_tsum_nat_add (m + 1)
    rw [← hsplit]
    congr 1
    · refine Finset.sum_bij'
        (fun n _ ↦ m - n)
        (fun k _ ↦ m - k)
        (fun n hn ↦ ?_)
        (fun k hk ↦ ?_)
        (fun n hn ↦ ?_)
        (fun k hk ↦ ?_)
        (fun n hn ↦ ?_)
      · rw [Finset.mem_range] at hn ⊢; omega
      · rw [Finset.mem_range] at hk ⊢; omega
      · rw [Finset.mem_range] at hn; omega
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hn
        have hsub : ((m : ℤ) - (n : ℕ)) = ((m - n : ℕ) : ℤ) := by omega
        rw [hsub]
    · refine tsum_congr fun n ↦ ?_
      have hsub : ((m : ℤ) - ((n + (m + 1) : ℕ) : ℤ)) = -((n : ℤ) + 1) := by omega
      rw [hsub]
  simp_rw [heq]
  rw [← hx]
  exact (h1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add tendsto_const_nhds

private lemma tendsto_partial_neg {a : ℤ → ℝ} {x : ℝ} (hasum : HasSum a x) :
    Tendsto (fun m : ℕ ↦ ∑' n : ℕ, a ((-1 - m : ℤ) - n)) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n ↦ a (-(n + 1 : ℤ))
  have hg : Summable g := hasum.summable.comp_injective fun m n h ↦ by omega
  have heq : ∀ m : ℕ, (∑' n : ℕ, a ((-1 - m : ℤ) - n)) =
      (∑' n : ℕ, g n) - ∑ k ∈ Finset.range m, g k := by
    intro m
    have hsplit := hg.sum_add_tsum_nat_add m
    have htail : (∑' n : ℕ, a ((-1 - m : ℤ) - n)) = ∑' n : ℕ, g (n + m) := by
      refine tsum_congr fun n ↦ ?_
      simp only [g]
      congr 1
      omega
    linarith
  simp_rw [heq]
  rw [← sub_self (∑' n : ℕ, g n)]
  exact tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat

private lemma hasSum_int_of_nonneg_of_tendsto_Icc {f : ℤ → ℝ} {L : ℝ}
    (hf0 : ∀ j, 0 ≤ f j)
    (htend : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (-m : ℤ) m, f j) atTop (𝓝 L)) :
    HasSum f L := by
  have hle_L : ∀ s : Finset ℤ, ∑ j ∈ s, f j ≤ L := by
    intro s
    set m : ℕ := s.sup Int.natAbs
    have hsub : s ⊆ Finset.Icc (-m : ℤ) m := by
      intro j hj
      have hle : j.natAbs ≤ m := Finset.le_sup hj
      rw [Finset.mem_Icc]
      omega
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
    refine Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans ?_) (fun j _ _ ↦ hf0 j)
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hsum : Summable f := summable_of_sum_le hf0 hle_L
  have htsum_eq : ∑' j : ℤ, f j = L := by
    refine le_antisymm (hsum.tsum_le_of_sum_le hle_L) ?_
    exact le_of_tendsto htend (Eventually.of_forall fun m ↦ hsum.sum_le_tsum _ (fun j _ ↦ hf0 j))
  exact htsum_eq ▸ hsum.hasSum

/-- Exact decomposition identity for Fiorenza's truncation on $\mathbb{Z}$:
$y_k = \sum_{j \in \mathbb{Z}} (a_{k, j} - z_{k, j})$ for all $k \in \mathbb{Z}$. -/
theorem hasSum_sub_fiorenzaTrunc {a : ℤ → ℤ → ℝ} {x y : ℤ → ℝ}
    (ha0 : ∀ k j, 0 ≤ a k j) (hasum : ∀ k, HasSum (a k) (x k))
    (hy0 : ∀ k, 0 ≤ y k) (hyx : ∀ k, y k ≤ x k) (k : ℤ) :
    HasSum (fun j ↦ a k j - fiorenzaTrunc a y k j) (y k) := by
  have hnonneg : ∀ j : ℤ, 0 ≤ a k j - fiorenzaTrunc a y k j :=
    fun j ↦ sub_nonneg.mpr (fiorenzaTrunc_le ha0 y k j)
  refine hasSum_int_of_nonneg_of_tendsto_Icc hnonneg ?_
  have hIcc : (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (-m : ℤ) m, (a k j - fiorenzaTrunc a y k j)) =
      fun m : ℕ ↦
        min (∑' n : ℕ, a k ((m : ℤ) - n)) (y k) -
          min (∑' n : ℕ, a k ((-1 - m : ℤ) - n)) (y k) := by
    ext m
    exact sum_Icc_sub_fiorenzaTrunc (ha0 k) (hasum k) m
  rw [hIcc]
  have hpos : Tendsto (fun m : ℕ ↦ min (∑' n : ℕ, a k ((m : ℤ) - n)) (y k))
      atTop (𝓝 (min (x k) (y k))) :=
    (tendsto_partial_pos (hasum k)).min tendsto_const_nhds
  have hneg : Tendsto (fun m : ℕ ↦ min (∑' n : ℕ, a k ((-1 - m : ℤ) - n)) (y k))
      atTop (𝓝 (min 0 (y k))) :=
    (tendsto_partial_neg (hasum k)).min tendsto_const_nhds
  have hlim : min (x k) (y k) - min 0 (y k) = y k := by
    rw [min_eq_right (hyx k), min_eq_left (hy0 k), sub_zero]
  simpa only [hlim] using hpos.sub hneg

end FiorenzaTruncation

section BasicProperties

private lemma ennreal_const_mul_iInf {α : Type*} [Nonempty α] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : α → ℝ≥0∞) :
    c * (⨅ i, f i) = ⨅ i, c * f i := by
  refine le_antisymm (le_iInf fun i ↦ mul_le_mul_right (iInf_le f i) c) ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h1 : c⁻¹ * (⨅ i, c * f i) ≤ ⨅ i, f i := by
    refine le_iInf fun j ↦ ?_
    calc c⁻¹ * (⨅ i, c * f i)
        ≤ c⁻¹ * (c * f j) := mul_le_mul_right (iInf_le _ j) c⁻¹
      _ = (c⁻¹ * c) * f j := (mul_assoc _ _ _).symm
      _ = f j := by rw [ENNReal.inv_mul_cancel hc0 hc, one_mul]
  calc (⨅ i, c * f i)
      = (c * c⁻¹) * (⨅ i, c * f i) := by rw [ENNReal.mul_inv_cancel hc0 hc, one_mul]
    _ = c * (c⁻¹ * (⨅ i, c * f i)) := mul_assoc _ _ _
    _ ≤ c * (⨅ i, f i) := mul_le_mul_right h1 c

private lemma nonempty_decomp (ι : Type*) (u : ι → ℝ≥0∞) :
    Nonempty {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = u k} := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · exact ⟨⟨fun _ _ ↦ 0, fun k ↦ isEmptyElim k⟩⟩
  · refine ⟨⟨fun k j ↦ if j = j₀ then u k else 0, fun k ↦ ?_⟩⟩
    exact tsum_ite_eq j₀ (fun _ ↦ u k)

theorem eSmallAtomNorm_mono {q : ℝ} (hq : 1 ≤ q) (θ : ℝ) {ι : Type*}
    {b₁ b₂ : ι → ℝ≥0∞} (h : ∀ k, b₁ k ≤ b₂ k) :
    eSmallAtomNorm q θ b₁ ≤ eSmallAtomNorm q θ b₂ := by
  refine iInf_mono fun ε ↦ ?_
  have hr : 0 < conjExp q ε.1 := conjExp_pos hq ε.2
  gcongr
  exact h _

@[simp]
theorem eSmallAtomNorm_zero {q : ℝ} (hq : 1 ≤ q) (θ : ℝ) {ι : Type*} :
    eSmallAtomNorm q θ (0 : ι → ℝ≥0∞) = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf_le _ ⟨1, zero_lt_one⟩).trans_eq ?_
  have hr : 0 < conjExp q 1 := conjExp_pos hq zero_lt_one
  simp only [Pi.zero_apply]
  rw [ENNReal.zero_rpow_of_pos hr, tsum_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr), mul_zero]

theorem eSmallAtomNorm_const_mul {q : ℝ} (hq : 1 ≤ q) (θ : ℝ) {ι : Type*}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (b : ι → ℝ≥0∞) :
    eSmallAtomNorm q θ (fun k ↦ c * b k) = c * eSmallAtomNorm q θ b := by
  simp only [eSmallAtomNorm_def]
  rw [ennreal_const_mul_iInf c hc]
  refine iInf_congr fun ε ↦ ?_
  have hr : 0 < conjExp q ε.1 := conjExp_pos hq ε.2
  have hterm : (∑' k : ι, (c * b k) ^ conjExp q ε.1) ^ (1 / conjExp q ε.1) =
      c * (∑' k : ι, b k ^ conjExp q ε.1) ^ (1 / conjExp q ε.1) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  rw [hterm, mul_left_comm]

private lemma rpow_neg_div_ge_lambertW {q θ ε : ℝ} (hq : 0 < q) (hθ : 0 ≤ θ) (hε : 0 < ε) :
    (Real.exp 1 * Real.lambertWInvE) ^ (θ / q) ≤ ε ^ (-θ / (q * (1 + ε))) := by
  have h1 := Real.rpow_neg_one_div_one_add_ge hε
  have h2 := Real.rpow_le_rpow Real.exp_one_mul_lambertWInvE_pos.le h1 (div_nonneg hθ hq.le)
  rw [← Real.rpow_mul hε.le] at h2
  have ha : (-1 / (1 + ε)) * (θ / q) = -θ / (q * (1 + ε)) := by field_simp
  rwa [ha] at h2

/-- Coordinate domination for `eSmallAtomNorm` when `1 ≤ q` and `0 ≤ θ`. -/
theorem mul_apply_le_eSmallAtomNorm {q θ : ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ) {ι : Type*}
    (b : ι → ℝ≥0∞) (k : ι) :
    ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q)) * b k ≤
      eSmallAtomNorm q θ b := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine le_iInf fun ε ↦ ?_
  have hr : 0 < conjExp q ε.1 := conjExp_pos hq ε.2
  have hb : b k ≤ (∑' i : ι, b i ^ conjExp q ε.1) ^ (1 / conjExp q ε.1) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hr]
    exact _root_.le_tsum (f := fun i ↦ b i ^ conjExp q ε.1) k
  exact mul_le_mul
    (ENNReal.ofReal_le_ofReal (rpow_neg_div_ge_lambertW hq0 hθ ε.2)) hb zero_le zero_le

@[simp]
theorem eSmallSeqNormENNReal_zero {q : ℝ} (hq : 1 ≤ q) (θ : ℝ) {ι : Type*} :
    eSmallSeqNormENNReal q θ (0 : ι → ℝ≥0∞) = 0 := by
  refine le_antisymm ?_ zero_le
  have hzero : ∀ k : ι, (∑' _j : ι, (0 : ℝ≥0∞)) = (0 : ι → ℝ≥0∞) k := fun _ ↦ tsum_zero
  refine (iInf_le _ ⟨fun _ _ ↦ 0, hzero⟩).trans_eq ?_
  have hatom : (fun _j : ι ↦ eSmallAtomNorm q θ (fun _k : ι ↦ (0 : ℝ≥0∞))) = fun _ ↦ 0 :=
    funext fun _ ↦ eSmallAtomNorm_zero hq θ
  rw [hatom, tsum_zero]

/-- Lattice monotonicity for `eSmallSeqNormENNReal` when `1 ≤ q` and `u` is pointwise finite. -/
theorem eSmallSeqNormENNReal_mono {q : ℝ} (hq : 1 ≤ q) (θ : ℝ) {ι : Type*}
    {v u : ι → ℝ≥0∞} (hvu : ∀ k, v k ≤ u k) (hu_top : ∀ k, u k ≠ ⊤) :
    eSmallSeqNormENNReal q θ v ≤ eSmallSeqNormENNReal q θ u := by
  rw [eSmallSeqNormENNReal_def]
  refine le_iInf fun a ↦ ?_
  let b : ι → ι → ℝ≥0∞ := fun k j ↦ (v k / u k) * a.1 k j
  have hb_sum : ∀ k, (∑' j : ι, b k j) = v k := by
    intro k
    simp only [b]
    rw [ENNReal.tsum_mul_left, a.2 k]
    rcases eq_or_ne (u k) 0 with hk0 | hk0
    · have hvk0 : v k = 0 := le_antisymm (hvu k |>.trans_eq hk0) zero_le
      simp [hk0, hvk0]
    · exact ENNReal.div_mul_cancel hk0 (hu_top k)
  have hb_le : ∀ k j, b k j ≤ a.1 k j := by
    intro k j
    have hdiv : v k / u k ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hvu k)
    calc (v k / u k) * a.1 k j
        ≤ 1 * a.1 k j := mul_le_mul_left hdiv _
      _ = a.1 k j := one_mul _
  refine (iInf_le _ ⟨b, hb_sum⟩).trans ?_
  exact _root_.tsum_le_tsum fun j ↦ eSmallAtomNorm_mono hq θ fun k ↦ hb_le k j

/-- Coordinate domination for `eSmallSeqNormENNReal` when `1 ≤ q` and `0 ≤ θ`. -/
theorem mul_apply_le_eSmallSeqNormENNReal {q θ : ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ) {ι : Type*}
    (u : ι → ℝ≥0∞) (k : ι) :
    ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q)) * u k ≤
      eSmallSeqNormENNReal q θ u := by
  set c := ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q))
  rw [eSmallSeqNormENNReal_def]
  refine le_iInf fun a ↦ ?_
  calc c * u k = c * ∑' j : ι, a.1 k j := by rw [a.2 k]
    _ = ∑' j : ι, c * a.1 k j := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' j : ι, eSmallAtomNorm q θ (fun i ↦ a.1 i j) :=
        _root_.tsum_le_tsum fun j ↦ mul_apply_le_eSmallAtomNorm hq hθ (fun i ↦ a.1 i j) k

private lemma tsum_ofReal_div_two_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ (n + 1))) = ENNReal.ofReal δ := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (1 - 1 / 2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul := hgeom.mul_left (δ / 2)
  have hterm : (fun n : ℕ ↦ (δ / 2) * (1 / 2 : ℝ) ^ n) = fun n : ℕ ↦ δ / 2 ^ (n + 1) := by
    ext n
    rw [one_div, inv_pow, pow_succ]
    ring
  have hval : (δ / 2) * (1 - 1 / 2 : ℝ)⁻¹ = δ := by norm_num
  rw [hterm, hval] at hmul
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hmul.summable, hmul.tsum_eq]

/-- Countable Riesz–Fischer subadditivity for `eSmallSeqNormENNReal` on countably infinite
index types. -/
theorem eSmallSeqNormENNReal_tsum_le {q θ : ℝ}
    {ι : Type*} [Countable ι] [Infinite ι] (u : ℕ → ι → ℝ≥0∞) :
    eSmallSeqNormENNReal q θ (fun k ↦ ∑' n : ℕ, u n k) ≤
      ∑' n : ℕ, eSmallSeqNormENNReal q θ (u n) := by
  rcases eq_or_ne (∑' n : ℕ, eSmallSeqNormENNReal q θ (u n)) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  have hterm_lt : ∀ n : ℕ, eSmallSeqNormENNReal q θ (u n) < ⊤ :=
    fun n ↦ (_root_.le_tsum (f := fun m ↦ eSmallSeqNormENNReal q θ (u m)) n).trans_lt hfin.lt_top
  let e : ℕ × ι ≃ ι := Classical.arbitrary (ℕ × ι ≃ ι)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hex : ∀ n : ℕ, ∃ a : {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = u n k},
      (∑' j : ι, eSmallAtomNorm q θ (fun k ↦ a.1 k j)) <
        eSmallSeqNormENNReal q θ (u n) + ENNReal.ofReal ((δ : ℝ) / 2 ^ (n + 1)) := by
    intro n
    have hlt_n := hterm_lt n
    rw [eSmallSeqNormENNReal_def] at hlt_n ⊢
    exact iInf_lt_iff.mp (ENNReal.lt_add_right hlt_n.ne
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  choose a ha_lt using hex
  let A : ι → ι → ℝ≥0∞ := fun k m ↦ (a (e.symm m).1).1 k (e.symm m).2
  have hA_sum : ∀ k, (∑' m : ι, A k m) = ∑' n : ℕ, u n k := by
    intro k
    calc (∑' m : ι, (a (e.symm m).1).1 k (e.symm m).2)
        = ∑' p : ℕ × ι, (a p.1).1 k p.2 := e.symm.tsum_eq (fun p ↦ (a p.1).1 k p.2)
      _ = ∑' n : ℕ, ∑' j : ι, (a n).1 k j := tsum_prod (f := fun n j ↦ (a n).1 k j)
      _ = ∑' n : ℕ, u n k := tsum_congr fun n ↦ (a n).2 k
  refine (iInf_le _ ⟨A, hA_sum⟩).trans ?_
  have hA_val : (∑' m : ι, eSmallAtomNorm q θ (fun k ↦ A k m)) =
      ∑' n : ℕ, ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ (a n).1 k j) := by
    calc (∑' m : ι, eSmallAtomNorm q θ (fun k ↦ (a (e.symm m).1).1 k (e.symm m).2))
        = ∑' p : ℕ × ι, eSmallAtomNorm q θ (fun k ↦ (a p.1).1 k p.2) :=
            e.symm.tsum_eq (fun p ↦ eSmallAtomNorm q θ (fun k ↦ (a p.1).1 k p.2))
      _ = ∑' n : ℕ, ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ (a n).1 k j) :=
            tsum_prod (f := fun n j ↦ eSmallAtomNorm q θ fun k ↦ (a n).1 k j)
  rw [hA_val]
  calc (∑' n : ℕ, ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ (a n).1 k j))
      ≤ ∑' n : ℕ, (eSmallSeqNormENNReal q θ (u n) +
          ENNReal.ofReal ((δ : ℝ) / 2 ^ (n + 1))) :=
        _root_.tsum_le_tsum fun n ↦ (ha_lt n).le
    _ = (∑' n : ℕ, eSmallSeqNormENNReal q θ (u n)) +
          ∑' n : ℕ, ENNReal.ofReal ((δ : ℝ) / 2 ^ (n + 1)) :=
        tsum_add
    _ = (∑' n : ℕ, eSmallSeqNormENNReal q θ (u n)) + (δ : ℝ≥0∞) := by
        rw [tsum_ofReal_div_two_pow hδ_pos.le, ENNReal.ofReal_coe_nnreal]

end BasicProperties

section NormedGroupProperties

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

/-- Pointwise enorm monotonicity (lattice property) for `eSmallSeqNorm` when `1 ≤ q`. -/
theorem eSmallSeqNorm_mono (hq : 1 ≤ q) (θ : ℝ) {x y : ι → E}
    (h : ∀ k, ‖y k‖ₑ ≤ ‖x k‖ₑ) :
    eSmallSeqNorm q θ y ≤ eSmallSeqNorm q θ x :=
  eSmallSeqNormENNReal_mono hq θ h fun _ ↦ eNorm_lt_top.ne

@[simp]
theorem eSmallSeqNorm_zero (hq : 1 ≤ q) (θ : ℝ) :
    eSmallSeqNorm q θ (0 : ι → E) = 0 := by
  simp only [eSmallSeqNorm_def, Pi.zero_apply, eNorm_zero]
  exact eSmallSeqNormENNReal_zero hq θ

@[simp]
theorem eSmallSeqNorm_neg (q θ : ℝ) (y : ι → E) :
    eSmallSeqNorm q θ (-y) = eSmallSeqNorm q θ y := by
  simp only [eSmallSeqNorm_def, Pi.neg_apply, eNorm_neg]

private lemma eSmallSeqNorm_const_smul_le {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (hq : 1 ≤ q) (θ : ℝ) (c : 𝕜) (y : ι → E) :
    eSmallSeqNorm q θ (c • y) ≤ ‖c‖ₑ * eSmallSeqNorm q θ y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eSmallSeqNorm_zero hq θ]
  have hc_top : ‖c‖ₑ ≠ ⊤ := eNorm_lt_top.ne
  have : Nonempty {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = ‖y k‖ₑ} :=
    nonempty_decomp ι (fun k ↦ ‖y k‖ₑ)
  rw [eSmallSeqNorm_def, eSmallSeqNorm_def, eSmallSeqNormENNReal_def,
    eSmallSeqNormENNReal_def, ennreal_const_mul_iInf _ hc_top]
  refine le_iInf fun a : {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = ‖y k‖ₑ} ↦ ?_
  let b : ι → ι → ℝ≥0∞ := fun k j ↦ ‖c‖ₑ * a.1 k j
  have hb_sum : ∀ k, (∑' j : ι, b k j) = ‖(c • y) k‖ₑ := by
    intro k
    simp only [b]
    rw [ENNReal.tsum_mul_left, a.2 k, Pi.smul_apply, eNorm_smul]
  refine (iInf_le _ ⟨b, hb_sum⟩).trans ?_
  have hterm : (∑' j : ι, eSmallAtomNorm q θ (fun k ↦ b k j)) =
      ‖c‖ₑ * ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ a.1 k j) := by
    simp_rw [b, eSmallAtomNorm_const_mul hq θ hc_top, ENNReal.tsum_mul_left]
  exact hterm.le

@[simp]
theorem eSmallSeqNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (hq : 1 ≤ q) (θ : ℝ) (c : 𝕜) (y : ι → E) :
    eSmallSeqNorm q θ (c • y) = ‖c‖ₑ * eSmallSeqNorm q θ y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eSmallSeqNorm_zero hq θ]
  refine le_antisymm (eSmallSeqNorm_const_smul_le hq θ c y) ?_
  have h1 : eSmallSeqNorm q θ y ≤ ‖c‖ₑ⁻¹ * eSmallSeqNorm q θ (c • y) := by
    have hinv := eSmallSeqNorm_const_smul_le hq θ c⁻¹ (c • y)
    rwa [inv_smul_smul₀ hc, eNorm_inv] at hinv
  have h2 := mul_le_mul_right h1 ‖c‖ₑ
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_ne_zero.mpr hc) eNorm_lt_top.ne, one_mul] at h2

/-- Coordinate domination for `eSmallSeqNorm` when `1 ≤ q` and `0 ≤ θ`. -/
theorem enorm_apply_le_eSmallSeqNorm (hq : 1 ≤ q) (hθ : 0 ≤ θ) (y : ι → E) (k : ι) :
    ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q)) * ‖y k‖ₑ ≤
      eSmallSeqNorm q θ y :=
  mul_apply_le_eSmallSeqNormENNReal hq hθ (fun i ↦ ‖y i‖ₑ) k

/-- Definiteness of `eSmallSeqNorm` when `1 ≤ q` and `0 ≤ θ`. -/
@[simp]
theorem eSmallSeqNorm_eq_zero_iff (hq : 1 ≤ q) (hθ : 0 ≤ θ) {y : ι → E} :
    eSmallSeqNorm q θ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ eSmallSeqNorm_zero hq θ⟩
  have hk := enorm_apply_le_eSmallSeqNorm hq hθ y k
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hk
  rcases hk with hc | hyk
  · have hpos : 0 < ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Real.exp_one_mul_lambertWInvE_pos _)
    exact absurd hc hpos.ne'
  · exact eNorm_eq_zero.mp hyk

/-- Countable Riesz–Fischer subadditivity for `eSmallSeqNorm` on countably infinite index types
when `1 ≤ q` and `0 ≤ θ`. -/
theorem eSmallSeqNorm_tsum_le (hq : 1 ≤ q) (hθ : 0 ≤ θ) [Countable ι] [Infinite ι]
    (f : ℕ → ι → E) {g : ι → E} (hg : ∀ k, ‖g k‖ₑ ≤ ∑' n : ℕ, ‖f n k‖ₑ) :
    eSmallSeqNorm q θ g ≤ ∑' n : ℕ, eSmallSeqNorm q θ (f n) := by
  rcases eq_or_ne (∑' n : ℕ, eSmallSeqNorm q θ (f n)) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  set c := ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE) ^ (θ / q))
  have hc0 : c ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Real.exp_one_mul_lambertWInvE_pos _)).ne'
  have hsum_top : ∀ k : ι, (∑' n : ℕ, ‖f n k‖ₑ) ≠ ⊤ := by
    intro k hkt
    have hsum_eq : (∑' n : ℕ, c * ‖f n k‖ₑ) = c * ∑' n : ℕ, ‖f n k‖ₑ := ENNReal.tsum_mul_left
    have hle : c * (∑' n : ℕ, ‖f n k‖ₑ) ≤ ∑' n : ℕ, eSmallSeqNorm q θ (f n) := by
      rw [← hsum_eq]
      exact _root_.tsum_le_tsum fun n ↦ enorm_apply_le_eSmallSeqNorm hq hθ (f n) k
    rw [hkt, ENNReal.mul_top hc0] at hle
    exact hfin (top_unique hle)
  exact (eSmallSeqNormENNReal_mono hq θ hg hsum_top).trans
    (eSmallSeqNormENNReal_tsum_le (fun n k ↦ ‖f n k‖ₑ))

/-- Triangle inequality for `eSmallSeqNorm` on countably infinite index types when
`1 ≤ q` and `0 ≤ θ`. -/
theorem eSmallSeqNorm_add_le (hq : 1 ≤ q) (hθ : 0 ≤ θ) [Countable ι] [Infinite ι]
    (x y : ι → E) :
    eSmallSeqNorm q θ (x + y) ≤ eSmallSeqNorm q θ x + eSmallSeqNorm q θ y := by
  let f : ℕ → ι → E := fun n ↦ if n = 0 then x else if n = 1 then y else 0
  have hsum : (∑' n : ℕ, eSmallSeqNorm q θ (f n)) =
      eSmallSeqNorm q θ x + eSmallSeqNorm q θ y := by
    rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1]
    have htail : (∑' n : ℕ, if n = 1 then (0 : ℝ≥0∞) else if n = 0 then 0 else
        eSmallSeqNorm q θ (f n)) = 0 := by
      convert tsum_zero with n
      split_ifs with h1 h0
      · rfl
      · rfl
      · simp [f, h0, h1, eSmallSeqNorm_zero hq θ]
    simp [f, htail]
  have hg : ∀ k, ‖(x + y) k‖ₑ ≤ ∑' n : ℕ, ‖f n k‖ₑ := by
    intro k
    have hs : (∑' n : ℕ, ‖f n k‖ₑ) = ‖x k‖ₑ + ‖y k‖ₑ := by
      rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1]
      have htail : (∑' n : ℕ, if n = 1 then (0 : ℝ≥0∞) else if n = 0 then 0 else
          ‖f n k‖ₑ) = 0 := by
        convert tsum_zero with n
        split_ifs with h1 h0
        · rfl
        · rfl
        · simp [f, h0, h1]
      simp [f, htail]
    rw [hs, Pi.add_apply]
    exact eNorm_add_le (x k) (y k)
  exact (eSmallSeqNorm_tsum_le hq hθ f hg).trans_eq hsum

end NormedGroupProperties

section BanachSpace

/-- The small Lebesgue sequence space $\ell^{q)', \theta}(\iota, E)$ consisting of families
$y : \iota \to E$ with `eSmallSeqNorm q θ y < ⊤`. -/
structure SmallSeqSpace (q θ : ℝ) (ι : Type*) (E : Type*)
    [NormedAddCommGroup E] where
  /-- The underlying coordinate family. -/
  toFun : ι → E
  /-- Membership condition `eSmallSeqNorm q θ toFun < ⊤`. -/
  mem_smallSeq' : MemSmallSeq q θ toFun

namespace SmallSeqSpace

section Operations

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

instance : CoeFun (SmallSeqSpace q θ ι E) (fun _ ↦ ι → E) :=
  ⟨SmallSeqSpace.toFun⟩

@[ext]
theorem ext {x y : SmallSeqSpace q θ ι E} (h : ∀ i, x i = y i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

@[simp]
theorem toFun_mk (x : ι → E) (hx : MemSmallSeq q θ x) :
    (⟨x, hx⟩ : SmallSeqSpace q θ ι E).toFun = x := rfl

theorem mem_smallSeq (x : SmallSeqSpace q θ ι E) : MemSmallSeq q θ x :=
  x.mem_smallSeq'

noncomputable instance [Fact (1 ≤ q)] : Zero (SmallSeqSpace q θ ι E) where
  zero := ⟨0, by simp [MemSmallSeq, eSmallSeqNorm_zero Fact.out θ]⟩

@[simp]
theorem coeFn_zero [Fact (1 ≤ q)] : ⇑(0 : SmallSeqSpace q θ ι E) = (0 : ι → E) := rfl

instance : Neg (SmallSeqSpace q θ ι E) where
  neg x := ⟨-x, by simpa [MemSmallSeq, eSmallSeqNorm_neg] using x.mem_smallSeq⟩

@[simp]
theorem coeFn_neg (x : SmallSeqSpace q θ ι E) :
    ⇑(-x : SmallSeqSpace q θ ι E) = -⇑x := rfl

noncomputable instance [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    Add (SmallSeqSpace q θ ι E) where
  add x y := ⟨x + y,
    (eSmallSeqNorm_add_le Fact.out (Fact.out : 0 < θ).le x y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨x.mem_smallSeq, y.mem_smallSeq⟩)⟩

@[simp]
theorem coeFn_add [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι]
    (x y : SmallSeqSpace q θ ι E) :
    ⇑(x + y : SmallSeqSpace q θ ι E) = ⇑x + ⇑y := rfl

noncomputable instance [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    Sub (SmallSeqSpace q θ ι E) where
  sub x y := ⟨x - y, by
    rw [sub_eq_add_neg]
    exact (eSmallSeqNorm_add_le Fact.out (Fact.out : 0 < θ).le x (-y)).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨x.mem_smallSeq, by simpa [MemSmallSeq, eSmallSeqNorm_neg] using y.mem_smallSeq⟩)⟩

@[simp]
theorem coeFn_sub [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι]
    (x y : SmallSeqSpace q θ ι E) :
    ⇑(x - y : SmallSeqSpace q θ ι E) = ⇑x - ⇑y := rfl

noncomputable instance [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    AddCommGroup (SmallSeqSpace q θ ι E) where
  add_assoc x y z := by ext i; exact add_assoc (x i) (y i) (z i)
  zero_add x := by ext i; exact zero_add (x i)
  add_zero x := by ext i; exact add_zero (x i)
  nsmul := nsmulRec
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x i) (y i)
  zsmul := zsmulRec
  neg_add_cancel x := by ext i; exact neg_add_cancel (x i)
  add_comm x y := by ext i; exact add_comm (x i) (y i)

noncomputable instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] : SMul 𝕜 (SmallSeqSpace q θ ι E) where
  smul c x := ⟨c • x, by
    rw [MemSmallSeq, eSmallSeqNorm_const_smul Fact.out θ c x]
    exact ENNReal.mul_lt_top eNorm_lt_top x.mem_smallSeq⟩

@[simp]
theorem coeFn_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] (c : 𝕜) (x : SmallSeqSpace q θ ι E) :
    ⇑(c • x : SmallSeqSpace q θ ι E) = c • ⇑x := rfl

noncomputable instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    Module 𝕜 (SmallSeqSpace q θ ι E) where
  one_smul x := by ext i; exact one_smul 𝕜 (x i)
  mul_smul a b x := by ext i; exact mul_smul a b (x i)
  smul_zero a := by ext i; exact smul_zero a
  smul_add a x y := by ext i; exact smul_add a (x i) (y i)
  add_smul a b x := by ext i; exact add_smul a b (x i)
  zero_smul x := by ext i; exact zero_smul 𝕜 (x i)

end Operations

section NormedAndComplete

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

/-- Normed additive commutative group structure on `SmallSeqSpace q θ ι E`. -/
noncomputable instance instNormedAddCommGroup [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι]
    [Infinite ι] :
    NormedAddCommGroup (SmallSeqSpace q θ ι E) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ (eSmallSeqNorm q θ x).toReal
      map_zero' := by simp only [coeFn_zero, eSmallSeqNorm_zero Fact.out, ENNReal.toReal_zero]
      neg' := fun x ↦ by simp only [coeFn_neg, eSmallSeqNorm_neg]
      add_le' := fun x y ↦ by
        simp only [coeFn_add]
        rw [← ENNReal.toReal_add x.mem_smallSeq.ne y.mem_smallSeq.ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨x.mem_smallSeq, y.mem_smallSeq⟩).ne
          (eSmallSeqNorm_add_le Fact.out (Fact.out : 0 < θ).le x y)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : eSmallSeqNorm q θ x = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hx |>.resolve_right x.mem_smallSeq.ne
        rw [eSmallSeqNorm_eq_zero_iff Fact.out (Fact.out : 0 < θ).le] at h0
        ext i
        exact congrFun h0 i }

theorem norm_def [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι]
    (x : SmallSeqSpace q θ ι E) :
    ‖x‖ = (eSmallSeqNorm q θ x).toReal := rfl

theorem enorm_eq_eSmallSeqNorm [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι]
    (x : SmallSeqSpace q θ ι E) :
    ‖x‖ₑ = eSmallSeqNorm q θ x := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal x.mem_smallSeq.ne]

instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    IsBoundedSMul 𝕜 (SmallSeqSpace q θ ι E) :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    simp only [norm_def, coeFn_smul,
      eSmallSeqNorm_const_smul Fact.out θ a x, ENNReal.toReal_mul, toReal_eNorm, le_rfl]

noncomputable instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι] :
    NormedSpace 𝕜 (SmallSeqSpace q θ ι E) where
  norm_smul_le := norm_smul_le

private lemma exists_fast_cauchy_subseq {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ k := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < (1 / 2 : ℝ) ^ k :=
    fun k ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
  choose N hN using hN
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hstrict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    simp only [φ]
    omega
  have hge : ∀ k : ℕ, N k ≤ φ k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k _ => exact le_max_right _ _
  refine ⟨φ, hstrict, fun k ↦ ?_⟩
  exact hN k (φ (k + 1)) ((hge k).trans (hstrict.monotone (Nat.le_succ k))) (φ k) (hge k)

private lemma enorm_sub_le_tsum_diff {F : Type*} [NormedAddCommGroup F]
    {v : ℕ → F} {y : F} (hv : Tendsto v atTop (𝓝 y)) (M : ℕ) :
    ‖y - v M‖ₑ ≤ ∑' m : ℕ, ‖v (M + m + 1) - v (M + m)‖ₑ := by
  have hle : ∀ n : ℕ, ‖v (M + n) - v M‖ₑ ≤ ∑' m : ℕ, ‖v (M + m + 1) - v (M + m)‖ₑ := by
    intro n
    have htri : ‖v (M + n) - v M‖ₑ ≤ ∑ m ∈ Finset.range n, ‖v (M + m + 1) - v (M + m)‖ₑ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        calc ‖v (M + n + 1) - v M‖ₑ
            = ‖(v (M + n) - v M) + (v (M + n + 1) - v (M + n))‖ₑ := by
                congr 1; abel
          _ ≤ ‖v (M + n) - v M‖ₑ + ‖v (M + n + 1) - v (M + n)‖ₑ := eNorm_add_le _ _
          _ ≤ (∑ m ∈ Finset.range n, ‖v (M + m + 1) - v (M + m)‖ₑ) +
                ‖v (M + n + 1) - v (M + n)‖ₑ := add_le_add ih le_rfl
    exact htri.trans (_root_.sum_le_tsum (Finset.range n))
  have hshift : Tendsto (fun n : ℕ ↦ v (M + n)) atTop (𝓝 y) :=
    Filter.tendsto_atTop'.mpr fun U hU ↦
      let ⟨a, ha⟩ := Filter.tendsto_atTop'.mp hv U hU
      ⟨a, fun b hb ↦ ha (M + b) (by omega)⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖v (M + n) - v M‖ₑ) atTop (𝓝 ‖y - v M‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp (hshift.sub tendsto_const_nhds)
  exact le_of_tendsto htend (Eventually.of_forall hle)

/-- Completeness of `SmallSeqSpace q θ ι E` for `1 ≤ q`, `0 < θ`, and countably infinite `ι`. -/
instance instCompleteSpace [Fact (1 ≤ q)] [Fact (0 < θ)] [Countable ι] [Infinite ι]
    [CompleteSpace E] :
    CompleteSpace (SmallSeqSpace q θ ι E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hq : 1 ≤ q := Fact.out
  have hθ : 0 < θ := Fact.out
  set c : ℝ := (Real.exp 1 * Real.lambertWInvE) ^ (θ / q)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos Real.exp_one_mul_lambertWInvE_pos _
  have hcoord : ∀ k : ι, CauchySeq (fun n ↦ u n k) := by
    intro k
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (c * ε) (mul_pos hc_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle := enorm_apply_le_eSmallSeqNorm hq hθ.le (u m - u n) k
    rw [← enorm_eq_eSmallSeqNorm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hle
    have hdist : ‖u m - u n‖ < c * ε := by
      rw [← dist_eq_norm]
      exact hN m hm n hn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((le_inv_mul_iff₀ hc_pos).mpr hle)
      ((inv_mul_lt_iff₀ hc_pos).mpr hdist)
  choose x hx using fun k ↦ cauchySeq_tendsto_of_complete (hcoord k)
  obtain ⟨φ, hφ_mono, hφ_fast⟩ := exists_fast_cauchy_subseq hu
  have hsub_bound : ∀ M : ℕ,
      eSmallSeqNorm q θ (fun k ↦ x k - u (φ M) k) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M) := by
    intro M
    have hpt : ∀ k : ι, ‖x k - u (φ M) k‖ₑ ≤
        ∑' m : ℕ, ‖(u (φ (M + m + 1)) - u (φ (M + m))) k‖ₑ := by
      intro k
      exact enorm_sub_le_tsum_diff (hx k |>.comp hφ_mono.tendsto_atTop) M
    have htsum_norm := eSmallSeqNorm_tsum_le hq hθ.le
      (fun m ↦ u (φ (M + m + 1)) - u (φ (M + m))) hpt
    have hterm : ∀ m : ℕ, eSmallSeqNorm q θ (u (φ (M + m + 1)) - u (φ (M + m))) ≤
        ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ M) / 2 ^ (m + 1)) := by
      intro m
      rw [← enorm_eq_eSmallSeqNorm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : ‖u (φ (M + m + 1)) - u (φ (M + m))‖ < (1 / 2 : ℝ) ^ (M + m) := by
        rw [← dist_eq_norm]
        exact hφ_fast (M + m)
      have heq : (2 * (1 / 2 : ℝ) ^ M) / 2 ^ (m + 1) = (1 / 2 : ℝ) ^ (M + m) := by
        simp only [one_div, inv_pow, pow_add, pow_succ]
        field_simp
      rw [heq]
      exact hd.le
    refine htsum_norm.trans ((_root_.tsum_le_tsum hterm).trans_eq ?_)
    exact tsum_ofReal_div_two_pow (by positivity)
  have hx_mem : MemSmallSeq q θ x := by
    have hadd : eSmallSeqNorm q θ x ≤
        eSmallSeqNorm q θ (u (φ 0)) + eSmallSeqNorm q θ (fun k ↦ x k - u (φ 0) k) := by
      have hrew : x = ⇑(u (φ 0)) + fun k ↦ x k - u (φ 0) k := by ext k; simp
      conv_lhs => rw [hrew]
      exact eSmallSeqNorm_add_le hq hθ.le _ _
    exact (hadd.trans (add_le_add_right (hsub_bound 0) _)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(u (φ 0)).mem_smallSeq, ENNReal.ofReal_lt_top⟩)
  let xLim : SmallSeqSpace q θ ι E := ⟨x, hx_mem⟩
  refine ⟨xLim, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  have htend_pow : Tendsto (fun M : ℕ ↦ 2 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using h0.const_mul 2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_pow δ hδ
  refine ⟨N, fun M hM ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hcoe : (⇑((u ∘ φ) M - xLim) : ι → E) = -(fun k ↦ x k - u (φ M) k) := by
    ext k; simp [neg_sub, xLim]
  rw [hcoe, eSmallSeqNorm_neg]
  have hpow_lt : 2 * (1 / 2 : ℝ) ^ M < δ := by
    have := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact ENNReal.toReal_lt_of_lt_ofReal
    ((hsub_bound M).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hpow_lt))

end NormedAndComplete

end SmallSeqSpace

end BanachSpace

section HolderInequality

/-- Hölder's inequality between extended grand and small sequence norms in $[0, \infty]$:
$\sum_{k \in \iota} \lVert x_k \rVert_e \lVert y_k \rVert_e \le
\lVert x \rVert_{\ell^{q), \theta}} \lVert y \rVert_{\ell^{q)', \theta}}$. -/
theorem tsum_enorm_mul_le_eGrandSeqNorm_mul_eSmallSeqNorm {q θ : ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    {ι E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x : ι → E₁) (y : ι → E₂) :
    (∑' k : ι, ‖x k‖ₑ * ‖y k‖ₑ) ≤ eGrandSeqNorm q θ x * eSmallSeqNorm q θ y := by
  rcases eq_or_ne (eSmallSeqNorm q θ y) 0 with hy0 | hy0
  · have hy_zero : y = 0 := (eSmallSeqNorm_eq_zero_iff hq hθ).mp hy0
    simp [hy_zero]
  rcases eq_or_ne (eGrandSeqNorm q θ x) ⊤ with hx_top | hx_top
  · rw [hx_top, ENNReal.top_mul hy0]
    exact le_top
  have : Nonempty {a : ι → ι → ℝ≥0∞ // ∀ k, (∑' j : ι, a k j) = ‖y k‖ₑ} :=
    nonempty_decomp ι (fun k ↦ ‖y k‖ₑ)
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  rw [eSmallSeqNorm_def, eSmallSeqNormENNReal_def, ennreal_const_mul_iInf _ hx_top]
  refine le_iInf fun a ↦ ?_
  have hsum_mul : (∑' j : ι, eGrandSeqNorm q θ x * eSmallAtomNorm q θ (fun k ↦ a.1 k j)) =
      eGrandSeqNorm q θ x * ∑' j : ι, eSmallAtomNorm q θ (fun k ↦ a.1 k j) :=
    ENNReal.tsum_mul_left
  rw [← hsum_mul]
  have hterm : ∀ j : ι, (∑' k : ι, ‖x k‖ₑ * a.1 k j) ≤
      eGrandSeqNorm q θ x * eSmallAtomNorm q θ (fun k ↦ a.1 k j) := by
    intro j
    rw [eSmallAtomNorm_def, ennreal_const_mul_iInf _ hx_top]
    refine le_iInf fun ε ↦ ?_
    have hconj := holderConjugate_conjExp hq ε.2
    have hholder := ENNReal.inner_le_Lp_mul_Lq_tsum (fun k ↦ ‖x k‖ₑ) (fun k ↦ a.1 k j) hconj
    have hcancel : ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
        ENNReal.ofReal (ε.1 ^ (-θ / (q * (1 + ε.1)))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ε.2.le _), ← Real.rpow_add ε.2,
        neg_div, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc (∑' k : ι, ‖x k‖ₑ * a.1 k j)
        ≤ 1 * ((∑' k : ι, ‖x k‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1))) *
            (∑' k : ι, a.1 k j ^ conjExp q ε.1) ^ (1 / conjExp q ε.1)) := by
              rw [one_mul]; exact hholder
      _ = (ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
              (∑' k : ι, ‖x k‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1)))) *
            (ENNReal.ofReal (ε.1 ^ (-θ / (q * (1 + ε.1)))) *
              (∑' k : ι, a.1 k j ^ conjExp q ε.1) ^ (1 / conjExp q ε.1)) := by
              rw [← hcancel]
              ring
      _ ≤ eGrandSeqNorm q θ x *
            (ENNReal.ofReal (ε.1 ^ (-θ / (q * (1 + ε.1)))) *
              (∑' k : ι, a.1 k j ^ conjExp q ε.1) ^ (1 / conjExp q ε.1)) :=
              mul_le_mul_left (le_eGrandSeqNorm q θ ε.2 x) _
  calc (∑' k : ι, ‖x k‖ₑ * ‖y k‖ₑ)
      = ∑' k : ι, ‖x k‖ₑ * ∑' j : ι, a.1 k j := by
          refine tsum_congr fun k ↦ by rw [a.2 k]
    _ = ∑' k : ι, ∑' j : ι, ‖x k‖ₑ * a.1 k j := by
          refine tsum_congr fun k ↦ ENNReal.tsum_mul_left.symm
    _ = ∑' j : ι, ∑' k : ι, ‖x k‖ₑ * a.1 k j := _root_.tsum_comm
    _ ≤ ∑' j : ι, eGrandSeqNorm q θ x * eSmallAtomNorm q θ (fun k ↦ a.1 k j) :=
          _root_.tsum_le_tsum hterm

/-- Real-valued Hölder's inequality for `GrandSeqSpace` and `SmallSeqSpace`:
$\sum_{k \in \iota} \lVert x_k \rVert \lVert y_k \rVert \le \lVert x \rVert \lVert y \rVert$. -/
theorem tsum_mul_le_norm_mul_norm {q θ : ℝ} [Fact (1 ≤ q)] [Fact (0 < θ)]
    {ι : Type*} [Countable ι] [Infinite ι] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x : GrandSeqSpace q θ ι E₁) (y : SmallSeqSpace q θ ι E₂) :
    Summable (fun k : ι ↦ ‖x k‖ * ‖y k‖) ∧
      ∑' k : ι, ‖x k‖ * ‖y k‖ ≤ ‖x‖ * ‖y‖ := by
  have hle := tsum_enorm_mul_le_eGrandSeqNorm_mul_eSmallSeqNorm
    (Fact.out : 1 ≤ q) (Fact.out : 0 < θ).le (θ := θ) x y
  rw [← GrandSeqSpace.enorm_eq_eGrandSeqNorm x, ← SmallSeqSpace.enorm_eq_eSmallSeqNorm y] at hle
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] at hle
  have hsum : Summable (fun k : ι ↦ ‖x k‖ * ‖y k‖) := by
    refine summable_of_sum_le (c := ‖x‖ * ‖y‖)
      (fun k ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s ↦ ?_
    have hs_le : ENNReal.ofReal (∑ k ∈ s, ‖x k‖ * ‖y k‖) ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
      exact (_root_.sum_le_tsum s (f := fun k ↦ ENNReal.ofReal (‖x k‖ * ‖y k‖))).trans hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs_le
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsum,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hle
  exact hle

end HolderInequality

end PaperLib.MeasureTheory
