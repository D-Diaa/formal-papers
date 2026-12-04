module

public import PaperLib.NumberTheory.JensenPolynomial.ModularHankel
public import PaperLib.NumberTheory.JensenPolynomial.HermiteLimit
public import PaperLib.NumberTheory.JensenPolynomial.XiHermiteLimit

/-!
# Modular-Form Shift and Scale Sequences and Binomial Remainder Bounds

This module defines generalized real binomial coefficients `UpperHalfPlane.realBinom`,
proves uniform Taylor remainder bounds on $[-1/2, 1/2]$ for $(1 + t)^p$ and $\log(1 + y)$,
and constructs the canonical two-term and one-term modular shift and Gaussian scale sequences
`UpperHalfPlane.modularShiftA`, `UpperHalfPlane.modularDelta`,
`UpperHalfPlane.modularShiftALead`, and `UpperHalfPlane.modularDeltaLead`.

## Main declarations

* `Polynomial.isHyperbolic_jensenPoly_smul_iff`, `Polynomial.renormalizedJensenPoly_smul`.
* `UpperHalfPlane.realBinom`, `UpperHalfPlane.realBinom_succ`,
  `UpperHalfPlane.exists_abs_one_add_rpow_sub_sum_le`.
* `UpperHalfPlane.abs_log_one_add_sub_sum_le`.
* `UpperHalfPlane.modularShiftA`, `UpperHalfPlane.modularDelta`.
* `UpperHalfPlane.modularShiftALead`, `UpperHalfPlane.modularDeltaLead`.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularForm ModularGroup Polynomial Real UpperHalfPlane

/-! ### 1. Nonzero Scalar Invariance of Jensen and Renormalized Jensen Polynomials -/

namespace Polynomial

/-- Scaling a sequence `α` by a nonzero real constant `s` preserves `IsHyperbolic` of
`jensenPoly α d n`. -/
theorem isHyperbolic_jensenPoly_smul_iff {α : ℕ → ℝ} {s : ℝ} (hs : s ≠ 0) (d n : ℕ) :
    (jensenPoly (fun m ↦ s * α m) d n).IsHyperbolic ↔ (jensenPoly α d n).IsHyperbolic := by
  rw [jensenPoly_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hs⟩
  have hinv := h.smul (inv_ne_zero hs)
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at hinv

/-- `renormalizedJensenPoly` is invariant under multiplying the sequence `α` by any nonzero real
constant `s`. -/
theorem renormalizedJensenPoly_smul {α E δ : ℕ → ℝ} {s : ℝ} (hs : s ≠ 0) (d n : ℕ) :
    renormalizedJensenPoly (fun m ↦ s * α m) E δ d n = renormalizedJensenPoly α E δ d n := by
  rw [renormalizedJensenPoly_def, renormalizedJensenPoly_def, jensenPoly_smul, smul_eq_C_mul,
    mul_comp, C_comp, ← mul_assoc, ← C_mul]
  congr 2
  by_cases hα : α n = 0
  · simp [hα]
  · field_simp [hs, hα]

end Polynomial

/-! ### 2. Generalized Real Binomial Coefficients and Taylor Remainder Bounds on `[-1/2, 1/2]` -/

namespace UpperHalfPlane

/-- Generalized real binomial coefficient $\binom{p}{i} = \frac{p(p-1)\cdots(p-i+1)}{i!}$ for
$p \in \mathbb{R}$ and $i \in \mathbb{N}$. -/
noncomputable def realBinom (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => realBinom p i * (p - (i : ℝ)) / ((i : ℝ) + 1)

@[simp]
theorem realBinom_zero (p : ℝ) : realBinom p 0 = 1 := by
  rw [realBinom]

@[simp]
theorem realBinom_succ (p : ℝ) (i : ℕ) :
    realBinom p (i + 1) = realBinom p i * (p - (i : ℝ)) / ((i : ℝ) + 1) := by
  rw [realBinom]

theorem realBinom_one (p : ℝ) : realBinom p 1 = p := by
  rw [realBinom_succ, realBinom_zero]; ring

theorem realBinom_two (p : ℝ) : realBinom p 2 = p * (p - 1) / 2 := by
  rw [realBinom, realBinom_one]; ring

theorem realBinom_half_one : realBinom (1 / 2) 1 = 1 / 2 := by
  rw [realBinom_one]

theorem realBinom_half_two : realBinom (1 / 2) 2 = -(1 / 8) := by
  rw [realBinom_two]; norm_num

private noncomputable def fallingRealFact (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => fallingRealFact p i * (p - (i : ℝ))

private lemma fallingRealFact_eq_realBinom_mul_factorial (p : ℝ) (i : ℕ) :
    fallingRealFact p i = realBinom p i * (i.factorial : ℝ) := by
  induction i with
  | zero => simp [fallingRealFact]
  | succ i ih =>
    rw [fallingRealFact, ih, realBinom, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hne : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]

private lemma taylor_zero_rem_le (d : ℕ) :
    ∀ {f : ℝ → ℝ} {r M : ℝ}, 0 ≤ r → 0 ≤ M →
      (∀ j ≤ d, ∀ t ∈ Icc (-r) r, HasDerivAt (deriv^[j] f) ((deriv^[j + 1] f) t) t) →
      (∀ t ∈ Icc (-r) r, |(deriv^[d + 1] f) t| ≤ M) →
      ∀ y ∈ Icc (-r) r,
        |f y - ∑ j ∈ Finset.range (d + 1), ((deriv^[j] f) 0 / (j.factorial : ℝ)) * y ^ j| ≤
          M * |y| ^ (d + 1) := by
  induction d with
  | zero =>
    intro f r M hr _ hhd hbd y hy
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero_apply,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, pow_one]
    have hdiff : ∀ t ∈ Icc (-r) r, DifferentiableAt ℝ f t := fun t ht ↦
      (hhd 0 le_rfl t ht).differentiableAt
    have hd_bd : ∀ t ∈ Icc (-r) r, ‖deriv f t‖ ≤ M := fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hbd t ht
    have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd_bd (convex_Icc (-r) r) h0 hy
    simpa [Real.norm_eq_abs] using hmvt
  | succ d ih =>
    intro f r M hr hM hhd hbd y hy
    let r' : ℝ := |y|
    have hr'_nn : 0 ≤ r' := abs_nonneg y
    have hr'_le : r' ≤ r := abs_le.mpr hy
    have hsub : Icc (-r') r' ⊆ Icc (-r) r := fun t ht ↦
      ⟨(neg_le_neg hr'_le).trans ht.1, ht.2.trans hr'_le⟩
    have hhd_df : ∀ j ≤ d, ∀ t ∈ Icc (-r') r',
        HasDerivAt (deriv^[j] (deriv f)) ((deriv^[j + 1] (deriv f)) t) t := by
      intro j hj t ht
      simpa [Function.iterate_succ_apply] using hhd (j + 1) (Nat.succ_le_succ hj) t (hsub ht)
    have hbd_df : ∀ t ∈ Icc (-r') r', |(deriv^[d + 1] (deriv f)) t| ≤ M := fun t ht ↦ by
      simpa [Function.iterate_succ_apply] using hbd t (hsub ht)
    have ih_df := ih hr'_nn hM hhd_df hbd_df
    let E : ℝ → ℝ := fun t ↦
      f t - ∑ j ∈ Finset.range (d + 2), ((deriv^[j] f) 0 / (j.factorial : ℝ)) * t ^ j
    have hE0 : E 0 = 0 := by
      dsimp [E]
      rw [Finset.sum_range_succ']
      simp [zero_pow]
    have hE_hd : ∀ t ∈ Icc (-r') r',
        HasDerivAt E (deriv f t -
          ∑ j ∈ Finset.range (d + 1),
            ((deriv^[j] (deriv f)) 0 / (j.factorial : ℝ)) * t ^ j) t := by
      intro t ht
      have hft : HasDerivAt f (deriv f t) t := by simpa using hhd 0 (Nat.zero_le _) t (hsub ht)
      have hpoly : HasDerivAt
          (fun w ↦ ∑ j ∈ Finset.range (d + 2), ((deriv^[j] f) 0 / (j.factorial : ℝ)) * w ^ j)
          (∑ j ∈ Finset.range (d + 1),
            ((deriv^[j] (deriv f)) 0 / (j.factorial : ℝ)) * t ^ j) t := by
        have hs : HasDerivAt
            (∑ j ∈ Finset.range (d + 2), fun w : ℝ ↦
              ((deriv^[j] f) 0 / (j.factorial : ℝ)) * w ^ j)
            (∑ j ∈ Finset.range (d + 2),
              if j = 0 then 0
              else ((deriv^[j] f) 0 / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1))) t := by
          refine HasDerivAt.sum fun j _ ↦ ?_
          rcases j with _ | i
          · simp only [↓reduceIte, Function.iterate_zero_apply, Nat.factorial_zero,
              Nat.cast_one, div_one, pow_zero, mul_one]
            exact hasDerivAt_const t (f 0)
          · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact (hasDerivAt_pow (i + 1) t).const_mul
              ((deriv^[i + 1] f) 0 / ((i + 1).factorial : ℝ))
        have hsum := hs.congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by rw [Finset.sum_apply])
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Function.iterate_succ_apply,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          show (deriv^[i] (deriv f)) 0 * (((i : ℝ) + 1) * t ^ i) =
            ((i : ℝ) + 1) * ((deriv^[i] (deriv f)) 0 * t ^ i) by ring]
        exact mul_div_mul_left _ _ hi_ne
      exact hft.sub hpoly
    have hE_diff : ∀ t ∈ Icc (-r') r', DifferentiableAt ℝ E t := fun t ht ↦
      (hE_hd t ht).differentiableAt
    have hE_bd : ∀ t ∈ Icc (-r') r', ‖deriv E t‖ ≤ M * r' ^ (d + 1) := fun t ht ↦ by
      rw [(hE_hd t ht).deriv, Real.norm_eq_abs]
      have ht_abs : |t| ≤ r' := abs_le.mpr ht
      exact (ih_df t ht).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_abs (d + 1)) hM)
    have h0' : (0 : ℝ) ∈ Icc (-r') r' := ⟨neg_nonpos.mpr hr'_nn, hr'_nn⟩
    have hy' : y ∈ Icc (-r') r' := ⟨neg_abs_le y, le_abs_self y⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hE_diff hE_bd
      (convex_Icc (-r') r') h0' hy'
    rw [hE0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    dsimp only [E, r'] at hmvt
    exact hmvt.trans_eq (by rw [pow_succ]; ring)

private lemma iter_deriv_one_add_rpow (p : ℝ) :
    ∀ (j : ℕ) {t : ℝ}, -1 < t →
      (deriv^[j] (fun s : ℝ ↦ (1 + s) ^ p)) t =
        fallingRealFact p j * (1 + t) ^ (p - (j : ℝ)) ∧
      HasDerivAt (deriv^[j] (fun s : ℝ ↦ (1 + s) ^ p))
        (fallingRealFact p (j + 1) * (1 + t) ^ (p - ((j + 1 : ℕ) : ℝ))) t
  | 0, t, ht => by
    have h1t : 0 < 1 + t := by linarith
    have hhd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ p) (1 * p * (1 + t) ^ (p - 1)) t := by
      have h_in : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa [mul_comm] using h_in.rpow_const (Or.inl h1t.ne')
    refine ⟨by simp [fallingRealFact], ?_⟩
    simpa [fallingRealFact] using hhd
  | j + 1, t, ht => by
    have h1t : 0 < 1 + t := by linarith
    have heq_nbd : deriv^[j + 1] (fun s : ℝ ↦ (1 + s) ^ p) =ᶠ[𝓝 t]
        fun s : ℝ ↦ fallingRealFact p (j + 1) * (1 + s) ^ (p - ((j + 1 : ℕ) : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [Function.iterate_succ_apply', (iter_deriv_one_add_rpow p j hs).2.deriv]
    refine ⟨heq_nbd.self_of_nhds, ?_⟩
    have h_in : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h_rp := (h_in.rpow_const (p := p - ((j + 1 : ℕ) : ℝ)) (Or.inl h1t.ne')).const_mul
      (fallingRealFact p (j + 1))
    refine (h_rp.congr_of_eventuallyEq heq_nbd).congr_deriv ?_
    simp only [fallingRealFact, Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Binomial Taylor remainder bound for $(1 + t)^p$ on $[-1/2, 1/2]$:
$$\left|(1 + t)^p - 1 - \sum_{i=1}^d \binom{p}{i} t^i\right| \le C \, |t|^{d + 1}.$$ -/
theorem exists_abs_one_add_rpow_sub_sum_le (p : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 + t) ^ p - 1 - ∑ i ∈ Finset.Icc 1 d, realBinom p i * t ^ i| ≤ C * |t| ^ (d + 1) := by
  let q : ℝ := p - ((d + 1 : ℕ) : ℝ)
  let M : ℝ := |fallingRealFact p (d + 1)| * max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  have hM : 0 ≤ M := by positivity
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ (1 + s) ^ p
  have hhd : ∀ j ≤ d, ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (deriv^[j] f) ((deriv^[j + 1] f) s) s := by
    intro j _ s hs
    have hs1 : -1 < s := by linarith [hs.1]
    have h1 := (iter_deriv_one_add_rpow p j hs1).2
    have h2 := (iter_deriv_one_add_rpow p (j + 1) hs1).1
    rwa [← h2] at h1
  have hbd : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |(deriv^[d + 1] f) s| ≤ M := by
    intro s hs
    have hs1 : -1 < s := by linarith [hs.1]
    rw [(iter_deriv_one_add_rpow p (d + 1) hs1).1, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_or_gt 0 q with hq | hq
    · exact (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hq).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.1]) hq.le).trans
        (le_max_left _ _)
  have hrem := taylor_zero_rem_le d (by norm_num : (0 : ℝ) ≤ 1 / 2) hM hhd hbd t ht
  have hsum : (∑ j ∈ Finset.range (d + 1), ((deriv^[j] f) 0 / (j.factorial : ℝ)) * t ^ j) =
      1 + ∑ i ∈ Finset.Icc 1 d, realBinom p i * t ^ i := by
    have hset : Finset.range (d + 1) = {0} ∪ Finset.Icc 1 d := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_union (by simp), Finset.sum_singleton]
    simp only [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one, f, add_zero, Real.one_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(iter_deriv_one_add_rpow p i (by norm_num : (-1 : ℝ) < 0)).1, add_zero, Real.one_rpow,
      mul_one, fallingRealFact_eq_realBinom_mul_factorial,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  rw [hsum, ← sub_sub] at hrem
  exact hrem

/-- Logarithmic Taylor remainder bound on $[-1/2, 1/2]$:
$$\left|\log(1 + y) - \sum_{i=1}^L \frac{(-1)^{i-1}}{i} y^i\right| \le 2 \, |y|^{L + 1}.$$ -/
theorem abs_log_one_add_sub_sum_le (L : ℕ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - ∑ i ∈ Finset.Icc 1 L, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * y ^ i| ≤
      2 * |y| ^ (L + 1) := by
  let r : ℝ := |y|
  have hr0 : 0 ≤ r := abs_nonneg y
  have hr_half : r ≤ 1 / 2 := hy
  let g : ℝ → ℝ := fun s ↦
    Real.log (1 + s) - ∑ i ∈ Finset.Icc 1 L, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * s ^ i
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [add_zero, Real.log_one, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [zero_pow (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hi).1; omega)).ne', mul_zero]
  have hg_hd : ∀ s ∈ Icc (-r) r, HasDerivAt g ((-s) ^ L / (1 + s)) s := by
    intro s hs
    have hs_pos : 0 < 1 + s := by linarith [hs.1]
    have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log hs_pos.ne'
    have hpoly : HasDerivAt
        (fun w : ℝ ↦ ∑ i ∈ Finset.Icc 1 L, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * w ^ i)
        (∑ k ∈ Finset.range L, (-s) ^ k) s := by
      have hs_sum : HasDerivAt
          (∑ i ∈ Finset.Icc 1 L, fun w : ℝ ↦ ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * w ^ i)
          (∑ i ∈ Finset.Icc 1 L,
            ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * ((i : ℝ) * s ^ (i - 1))) s :=
        HasDerivAt.sum fun i _ ↦ (hasDerivAt_pow i s).const_mul _
      have hcon := hs_sum.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by rw [Finset.sum_apply])
      refine hcon.congr_deriv ?_
      have hbij : (∑ i ∈ Finset.Icc 1 L,
          ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * ((i : ℝ) * s ^ (i - 1))) =
          ∑ k ∈ Finset.range L, (-1 : ℝ) ^ k * s ^ k := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega
        · intro k hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
            by omega⟩
        · intro i hi
          have hi0 : (i : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
          field_simp [hi0]
      rw [hbij]
      exact Finset.sum_congr rfl fun k _ ↦ (neg_pow s k).symm
    refine (hlog.sub hpoly).congr_deriv ?_
    have hne : -s ≠ 1 := by linarith [hs.1]
    have hne' : -s - 1 ≠ 0 := by linarith [hs.1]
    rw [geom_sum_eq hne]
    field_simp [hs_pos.ne', hne']; ring
  have hdiff : ∀ s ∈ Icc (-r) r, DifferentiableAt ℝ g s := fun s hs ↦
    (hg_hd s hs).differentiableAt
  have hbd : ∀ s ∈ Icc (-r) r, ‖deriv g s‖ ≤ 2 * r ^ L := fun s hs ↦ by
    rw [(hg_hd s hs).deriv, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
    have hs_r : |s| ≤ r := abs_le.mpr hs
    have h1s : (1 : ℝ) / 2 ≤ 1 + s := by linarith [hs.1]
    calc
      |s| ^ L / (1 + s) ≤ r ^ L / (1 / 2) :=
        div_le_div₀ (pow_nonneg hr0 L) (pow_le_pow_left₀ (abs_nonneg s) hs_r L) (by norm_num) h1s
      _ = 2 * r ^ L := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc (-r) r)
    ⟨neg_nonpos.mpr hr0, hr0⟩ ⟨neg_abs_le y, le_abs_self y⟩
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa [g, r, pow_succ, mul_assoc] using hmvt

/-! ### 3. Canonical Modular Shift and Scale Sequences -/

theorem tendsto_sub_atTop (m : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - m) atTop atTop :=
  tendsto_atTop_add_const_right atTop (-m) tendsto_natCast_atTop_atTop

/-- Canonical two-term logarithmic shift sequence
$$A_{k, m}(n) := \frac{2\pi\sqrt{m}}{\sqrt{n - m}} + \frac{2k - 3}{4(n - m)}$$
attached to weight $k \in \mathbb{R}$ and polar order $m > 0$. -/
noncomputable def modularShiftA (k m : ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) +
    (2 * k - 3) / (4 * ((n : ℝ) - m))

/-- Definitional unfolding of `UpperHalfPlane.modularShiftA`. -/
theorem modularShiftA_def (k m : ℝ) (n : ℕ) :
    modularShiftA k m n =
      2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) +
        (2 * k - 3) / (4 * ((n : ℝ) - m)) := by
  rw [modularShiftA]

/-- Canonical two-term Gaussian scale sequence
$$\delta_{k, m}(n) := \sqrt{\frac{\pi\sqrt{m}}{2(n - m)^{3/2}} + \frac{2k - 3}{8(n - m)^2}}$$
attached to weight $k \in \mathbb{R}$ and polar order $m > 0$. -/
noncomputable def modularDelta (k m : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.pi * Real.sqrt m / (2 * ((n : ℝ) - m) ^ (3 / 2 : ℝ)) +
    (2 * k - 3) / (8 * ((n : ℝ) - m) ^ 2))

/-- Definitional unfolding of `UpperHalfPlane.modularDelta`. -/
theorem modularDelta_def (k m : ℝ) (n : ℕ) :
    modularDelta k m n =
      Real.sqrt (Real.pi * Real.sqrt m / (2 * ((n : ℝ) - m) ^ (3 / 2 : ℝ)) +
        (2 * k - 3) / (8 * ((n : ℝ) - m) ^ 2)) := by
  rw [modularDelta]

/-- Leading one-term logarithmic shift sequence $A_{1, m}(n) := 2\pi\sqrt{m / n}$. -/
noncomputable def modularShiftALead (m : ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi * Real.sqrt (m / (n : ℝ))

/-- Definitional unfolding of `UpperHalfPlane.modularShiftALead`. -/
theorem modularShiftALead_def (m : ℝ) (n : ℕ) :
    modularShiftALead m n = 2 * Real.pi * Real.sqrt (m / (n : ℝ)) := by
  rw [modularShiftALead]

/-- Leading one-term Gaussian scale sequence
$\delta_{1, m}(n) := \sqrt{\pi / 2} \, m^{1/4} \, n^{-3/4}$. -/
noncomputable def modularDeltaLead (m : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))

/-- Definitional unfolding of `UpperHalfPlane.modularDeltaLead`. -/
theorem modularDeltaLead_def (m : ℝ) (n : ℕ) :
    modularDeltaLead m n =
      Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  rw [modularDeltaLead]

theorem modularDeltaLead_pos {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    0 < modularDeltaLead m n := by
  rw [modularDeltaLead_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hm _))
    (Real.rpow_pos_of_pos hn_pos _)

theorem tendsto_modularDeltaLead_zero (m : ℝ) :
    Tendsto (modularDeltaLead m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have h2 := h1.const_mul (Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ))
  rw [mul_zero] at h2
  exact h2.congr fun n ↦ (modularDeltaLead_def m n).symm

/-- Asymptotic ratio `(modularDelta k m n) / (modularDeltaLead m n) → 1` for $m > 0$. -/
theorem tendsto_modularDelta_div_modularDeltaLead (k : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ modularDelta k m n / modularDeltaLead m n) atTop (𝓝 1) := by
  have hrat_u : Tendsto (fun n : ℕ ↦ ((n : ℝ) - m) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ m / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hterm1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) - m) / (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop (𝓝 1) := by
    have hc := (Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp
      hrat_u
    rw [Real.one_rpow] at hc
    exact hc.congr fun _ ↦ rfl
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((2 * k - 3) / (4 * Real.pi * Real.sqrt m)) *
        ((n : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - m) ^ 2)) atTop (𝓝 0) := by
    have h_u : Tendsto (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_sub_atTop m)
    have h_p : Tendsto (fun n : ℕ ↦ (((n : ℝ) - m) / (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
        ((n : ℝ) - m) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hterm1.mul h_u
    have h_c := h_p.const_mul ((2 * k - 3) / (4 * Real.pi * Real.sqrt m))
    rw [mul_zero] at h_c
    refine h_c.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil m + 1)] with n hn
    have hm_lt : m < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
    have hu : 0 < (n : ℝ) - m := sub_pos.mpr hm_lt
    have hn0 : 0 < (n : ℝ) := by linarith
    congr 1
    rw [Real.div_rpow hu.le hn0.le, div_eq_mul_inv, ← Real.rpow_neg hn0.le, neg_neg,
      mul_right_comm, ← Real.rpow_add hu, show -(3 / 2 : ℝ) + -(1 / 2 : ℝ) = -2 by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast,
      mul_comm, ← div_eq_mul_inv]
  have hsum1 := hterm1.add hterm2
  rw [add_zero] at hsum1
  have hsqrt1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((((n : ℝ) - m) / (n : ℝ)) ^ (-(3 / 2 : ℝ)) +
      ((2 * k - 3) / (4 * Real.pi * Real.sqrt m)) *
        ((n : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - m) ^ 2))) atTop (𝓝 1) := by
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hsum1
    rw [Real.sqrt_one] at hc
    exact hc.congr fun _ ↦ rfl
  refine hsqrt1.congr' ?_
  have hpos_inside : ∀ᶠ n : ℕ in atTop,
      0 < (((n : ℝ) - m) / (n : ℝ)) ^ (-(3 / 2 : ℝ)) +
        ((2 * k - 3) / (4 * Real.pi * Real.sqrt m)) *
          ((n : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - m) ^ 2) :=
    (tendsto_order.mp hsum1).1 (1 / 2) (by norm_num) |>.mono fun _ h ↦ by linarith
  filter_upwards [eventually_gt_atTop (Nat.ceil m + 1), hpos_inside] with n hn hpos_in
  have hm_lt : m < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
  have hu : 0 < (n : ℝ) - m := sub_pos.mpr hm_lt
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hlead_pos : 0 < modularDeltaLead m n := modularDeltaLead_pos hm hn1
  have hlead_sq : (modularDeltaLead m n) ^ 2 =
      (Real.pi * Real.sqrt m / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [modularDeltaLead_def, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm.le,
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      show -(3 / 4 : ℝ) * (2 : ℕ) = -(3 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hinside_eq :
      Real.pi * Real.sqrt m / (2 * ((n : ℝ) - m) ^ (3 / 2 : ℝ)) +
        (2 * k - 3) / (8 * ((n : ℝ) - m) ^ 2) =
      (modularDeltaLead m n) ^ 2 *
        ((((n : ℝ) - m) / (n : ℝ)) ^ (-(3 / 2 : ℝ)) +
          ((2 * k - 3) / (4 * Real.pi * Real.sqrt m)) *
            ((n : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - m) ^ 2)) := by
    rw [hlead_sq, Real.div_rpow hu.le hn0.le, Real.rpow_neg hu.le, Real.rpow_neg hn0.le]
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hu3 : ((n : ℝ) - m) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have hn3 : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have hu2 : ((n : ℝ) - m) ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
    field_simp [hsm, hpi, hu3, hn3, hu2]
    ring
  rw [modularDelta_def, hinside_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlead_pos.le,
    mul_div_cancel_left₀ _ hlead_pos.ne']

/-- `modularDelta k m n > 0` for all sufficiently large `n` when $m > 0$. -/
theorem eventually_modularDelta_pos (k : ℝ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, 0 < modularDelta k m n := by
  have hrat := (tendsto_order.mp (tendsto_modularDelta_div_modularDeltaLead k hm)).1
    (1 / 2) (by norm_num)
  filter_upwards [hrat, eventually_ge_atTop 1] with n hn hn1
  have hlead := modularDeltaLead_pos hm hn1
  have := (lt_div_iff₀ hlead).mp hn
  linarith

/-- `modularDelta k m n → 0` as `n → ∞` for $m > 0$. -/
theorem tendsto_modularDelta_zero (k : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (modularDelta k m) atTop (𝓝 0) := by
  have hm1 := (tendsto_modularDelta_div_modularDeltaLead k hm).mul (tendsto_modularDeltaLead_zero m)
  rw [one_mul] at hm1
  refine hm1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact div_mul_cancel₀ _ (modularDeltaLead_pos hm hn1).ne'

end UpperHalfPlane

end
