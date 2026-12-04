module

public import PaperLib.Computability.QuantumQuery.Adaptive

import Mathlib.Tactic.Positivity

/-!
# Quantum Query Lower Bounds for Discrete $L_p$ Summation

This module develops the Ambainis block-Hamming quantum adversary method in Heinrich's quantum
query model and applies it to establish optimal lower bounds for normalized arithmetic mean
summation `meanSum` on discrete $L_p$ unit balls `discreteLpBall p` ($1 \le p \le \infty$).

## Main declarations

- `QuantumQuery.minQueryError_ge_of_blockHamming`,
  `QuantumQuery.minQueryErrorStd_ge_of_blockHamming`: Ambainis block-Hamming quantum adversary
  lower bounds for general failure probability $\theta \in [0, 1/2)$ and the standard threshold
  $\theta = 1/4$.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_ge_inv`: universal $n^{-1}$ quantum
  summation lower bound on `discreteLpBall p` for all $1 \le p \le \infty$ and
  $1 \le n \le \frac{1}{32} |\iota|$.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two`: sharper $L_p$ quantum
  summation lower bound
  $\min(n^{-2(1 - 1/p)}, n^{-2/p} |\iota|^{2/p - 1})$ for $1 \le p < 2$ and
  $1 \le n \le \frac{1}{32} |\iota|$.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_eq_zero_of_card_le`: sharpness witness
  showing that `minQueryErrorStd n meanSum (discreteLpBall p) = 0` whenever $|\iota| \le n$, so
  a hypothesis of the form $n \le c |\iota|$ cannot be dropped from the lower bounds.

## Source correspondence

- `\label{prop:quantsum}` (lower bounds):
  - `\label{prop:quantsumi}` ($1 \le p < 2$):
    `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two`.
  - `\label{prop:quantsumii}`, `\label{prop:quantsumiii}` ($p = 2$, $2 < p \le \infty$, and
    generally $1 \le p \le \infty$):
    `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_ge_inv`.
  - Necessity of the restriction $n \le c |\iota|$ for the lower bounds:
    `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_eq_zero_of_card_le`.
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Elementary Cauchy–Schwarz, AM–GM, and inner-product inequalities -/

section AdversaryHelpers

private lemma sum_mul_le_sqrt_mul_sqrt {α : Type*} (s : Finset α) (a b : α → ℝ) :
    ∑ x ∈ s, a x * b x ≤ Real.sqrt (∑ x ∈ s, a x ^ 2) * Real.sqrt (∑ x ∈ s, b x ^ 2) := by
  have hcs : (∑ x ∈ s, a x * b x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h1 : 0 ≤ ∑ x ∈ s, a x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (a x)
  rw [← Real.sqrt_mul h1]
  exact Real.le_sqrt_of_sq_le hcs

private lemma two_mul_sqrt_mul_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    2 * Real.sqrt a * Real.sqrt b ≤ c * a + c⁻¹ * b := by
  have hsq : 0 ≤ (Real.sqrt c * Real.sqrt a - Real.sqrt c⁻¹ * Real.sqrt b) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt c * Real.sqrt a) ^ 2 = c * a := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hc), Real.sq_sqrt ha]
  have h2 : (Real.sqrt c⁻¹ * Real.sqrt b) ^ 2 = c⁻¹ * b := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hc)), Real.sq_sqrt hb]
  have h3 : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
    rw [← Real.sqrt_mul (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc), Real.sqrt_one]
  nlinarith [hsq, h1, h2, h3]

private lemma norm_inner_finalState_le_of_disjoint_prob {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f₁ f₂ : D → R) {C₁ C₂ : Set G}
    (hdisj : Disjoint C₁ C₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hp₁ : 1 - θ ≤ A.prob f₁ C₁) (hp₂ : 1 - θ ≤ A.prob f₂ C₂) :
    ‖@inner ℂ _ _ (A.finalState f₁) (A.finalState f₂)‖ ≤ 2 * Real.sqrt (θ * (1 - θ)) := by
  classical
  let u := A.finalState f₁
  let v := A.finalState f₂
  let s₁ : Finset (Fin (2 ^ A.query.m)) := Finset.univ.filter (fun k ↦ A.output k ∈ C₁)
  let p : ℝ := ∑ k ∈ s₁, ‖u.ofLp k‖ ^ 2
  let q : ℝ := ∑ k ∈ s₁, ‖v.ofLp k‖ ^ 2
  have hp_eq : p = A.prob f₁ C₁ := (A.prob_def f₁ C₁).symm
  have hq_eq : q = A.prob f₂ C₁ := (A.prob_def f₂ C₁).symm
  have hp_ge : 1 - θ ≤ p := hp_eq ▸ hp₁
  have hp_le : p ≤ 1 := hp_eq ▸ A.prob_le_one f₁ C₁
  have hq_nonneg : 0 ≤ q := hq_eq ▸ A.prob_nonneg f₂ C₁
  have hq_le : q ≤ θ := by
    have hadd := A.prob_disjoint_add f₂ hdisj
    have hle1 := A.prob_le_one f₂ (C₁ ∪ C₂)
    linarith [hq_eq, hp₂, hadd, hle1]
  have hp_compl : ∑ k ∈ s₁ᶜ, ‖u.ofLp k‖ ^ 2 = 1 - p := by
    have htot := Finset.sum_add_sum_compl s₁ (fun k ↦ ‖u.ofLp k‖ ^ 2)
    rw [A.sum_norm_sq_finalState f₁] at htot
    linarith
  have hq_compl : ∑ k ∈ s₁ᶜ, ‖v.ofLp k‖ ^ 2 = 1 - q := by
    have htot := Finset.sum_add_sum_compl s₁ (fun k ↦ ‖v.ofLp k‖ ^ 2)
    rw [A.sum_norm_sq_finalState f₂] at htot
    linarith
  have hinner_split :
      @inner ℂ _ _ u v =
        (∑ k ∈ s₁, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)) +
          ∑ k ∈ s₁ᶜ, @inner ℂ _ _ (u.ofLp k) (v.ofLp k) := by
    rw [PiLp.inner_apply, ← Finset.sum_add_sum_compl s₁]
  have hcs_sub : ∀ s : Finset (Fin (2 ^ A.query.m)),
      ‖∑ k ∈ s, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖ ≤
        Real.sqrt (∑ k ∈ s, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖v.ofLp k‖ ^ 2) := by
    intro s
    calc ‖∑ k ∈ s, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖
        ≤ ∑ k ∈ s, ‖@inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, ‖u.ofLp k‖ * ‖v.ofLp k‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm (u.ofLp k) (v.ofLp k)
      _ ≤ Real.sqrt (∑ k ∈ s, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖v.ofLp k‖ ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt s _ _
  have hnorm_le :
      ‖@inner ℂ _ _ u v‖ ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) := by
    rw [hinner_split]
    calc ‖(∑ k ∈ s₁, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)) +
            ∑ k ∈ s₁ᶜ, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖
        ≤ ‖∑ k ∈ s₁, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖ +
            ‖∑ k ∈ s₁ᶜ, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖ := norm_add_le _ _
      _ ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) := by
          have h1 := hcs_sub s₁
          have h2 := hcs_sub s₁ᶜ
          rw [hp_compl, hq_compl] at h2
          exact add_le_add h1 h2
  have hp_nonneg : 0 ≤ p := by linarith
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have h1q_nonneg : 0 ≤ 1 - q := by linarith
  have hθ1_nonneg : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  have hsq_bound :
      (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 ≤
        (2 * Real.sqrt (θ * (1 - θ))) ^ 2 := by
    have hpq1 : p * q + (1 - p) * (1 - q) ≤ 2 * θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ p - (1 - θ) by linarith) (show 0 ≤ 1 - 2 * q by linarith),
        mul_nonneg (show 0 ≤ θ - q by linarith) (show 0 ≤ 1 - 2 * θ by linarith)]
    have hp_prod : p * (1 - p) ≤ θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ p - (1 - θ) by linarith) (show 0 ≤ p - θ by linarith)]
    have hq_prod : q * (1 - q) ≤ θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ θ - q by linarith) (show 0 ≤ 1 - θ - q by linarith)]
    have hprod_le : (p * (1 - p)) * (q * (1 - q)) ≤ (θ * (1 - θ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hp_prod hq_prod (mul_nonneg hq_nonneg h1q_nonneg) hθ1_nonneg
    have hcross :
        Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q)) ≤ θ * (1 - θ) := by
      have hre :
          Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q)) =
            Real.sqrt ((p * (1 - p)) * (q * (1 - q))) := by
        rw [show Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q)) =
              (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt q * Real.sqrt (1 - q)) by ring,
          ← Real.sqrt_mul hp_nonneg, ← Real.sqrt_mul hq_nonneg,
          ← Real.sqrt_mul (mul_nonneg hp_nonneg h1p_nonneg)]
      rw [hre]
      exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hθ1_nonneg)
    have hL :
        (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 =
          p * q + (1 - p) * (1 - q) +
            2 * (Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q))) := by
      ring_nf
      rw [Real.sq_sqrt hp_nonneg, Real.sq_sqrt hq_nonneg,
        Real.sq_sqrt h1p_nonneg, Real.sq_sqrt h1q_nonneg]
      ring
    have hR : (2 * Real.sqrt (θ * (1 - θ))) ^ 2 = 4 * (θ * (1 - θ)) := by
      rw [mul_pow, Real.sq_sqrt hθ1_nonneg]
      ring
    rw [hL, hR]
    linarith
  have hsqrt_le :
      Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) ≤
        2 * Real.sqrt (θ * (1 - θ)) := by
    have hR_nonneg : 0 ≤ 2 * Real.sqrt (θ * (1 - θ)) := by positivity
    nlinarith [sq_nonneg (2 * Real.sqrt (θ * (1 - θ)) -
      (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q))), hsq_bound,
      show 0 ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) by positivity]
  exact hnorm_le.trans hsqrt_le

/-! ### Query-operator fiber invariance and one-step inner-product bound -/

private lemma queryPerm_symm_fst_eq {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    (k : Fin (2 ^ Q.m)) :
    (registerEquiv Q.hm ((Q.queryPerm f).symm k)).1 = (registerEquiv Q.hm k).1 := by
  obtain ⟨⟨i, x, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
  by_cases hi : i ∈ Q.Z
  · rw [Q.queryPerm_symm_apply_register_mem f hi x y, registerEquiv_symm_apply,
      registerEquiv_symm_apply]
  · rw [Q.queryPerm_symm_apply_register_notMem f hi x y, registerEquiv_symm_apply]

private lemma queryPerm_symm_eq_of_agree {D R : Type*} (Q : QuantumQuery D R)
    {f₁ f₂ : D → R} {B₀ : Set D} (hagree : ∀ d, d ∉ B₀ → f₂ d = f₁ d)
    {k : Fin (2 ^ Q.m)}
    (hk : ¬ ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z,
      Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ ∈ B₀) :
    (Q.queryPerm f₂).symm k = (Q.queryPerm f₁).symm k := by
  obtain ⟨⟨i, x, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
  rw [registerEquiv_symm_apply] at hk
  by_cases hi : i ∈ Q.Z
  · have hnot : Q.τ ⟨i, hi⟩ ∉ B₀ := fun hmem ↦ hk ⟨hi, hmem⟩
    rw [Q.queryPerm_symm_apply_register_mem f₂ hi x y,
      Q.queryPerm_symm_apply_register_mem f₁ hi x y, hagree _ hnot]
  · rw [Q.queryPerm_symm_apply_register_notMem f₂ hi x y,
      Q.queryPerm_symm_apply_register_notMem f₁ hi x y]

private noncomputable def queryBlockSupport {D R : Type*} (Q : QuantumQuery D R)
    (B₀ : Set D) : Finset (Fin (2 ^ Q.m)) := by
  classical
  exact Finset.univ.filter fun k ↦
    ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z, Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ ∈ B₀

private lemma mem_queryBlockSupport_iff {D R : Type*} (Q : QuantumQuery D R)
    (B₀ : Set D) (k : Fin (2 ^ Q.m)) :
    k ∈ queryBlockSupport Q B₀ ↔
      ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z, Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ ∈ B₀ := by
  classical
  simp [queryBlockSupport]

private lemma mem_queryBlockSupport_queryPerm_symm_iff {D R : Type*} (Q : QuantumQuery D R)
    (B₀ : Set D) (f : D → R) (k : Fin (2 ^ Q.m)) :
    (Q.queryPerm f).symm k ∈ queryBlockSupport Q B₀ ↔ k ∈ queryBlockSupport Q B₀ := by
  simp only [mem_queryBlockSupport_iff, queryPerm_symm_fst_eq]

private lemma sum_norm_sq_queryPerm_symm {D R : Type*} (Q : QuantumQuery D R)
    (B₀ : Set D) (f : D → R) (u : QubitHilbert Q.m) :
    ∑ k ∈ queryBlockSupport Q B₀, ‖u.ofLp ((Q.queryPerm f).symm k)‖ ^ 2 =
      ∑ k ∈ queryBlockSupport Q B₀, ‖u.ofLp k‖ ^ 2 := by
  refine Finset.sum_nbij (fun k ↦ (Q.queryPerm f).symm k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact (mem_queryBlockSupport_queryPerm_symm_iff Q B₀ f k).mpr hk
  · intro k₁ _ k₂ _ h
    exact (Q.queryPerm f).symm.injective h
  · intro k hk
    refine ⟨Q.queryPerm f k, ?_, Equiv.symm_apply_apply _ k⟩
    have h := (mem_queryBlockSupport_queryPerm_symm_iff Q B₀ f (Q.queryPerm f k)).mp
    rw [Equiv.symm_apply_apply] at h
    exact h hk

private lemma norm_inner_unitary_sub_le {D R : Type*} (Q : QuantumQuery D R)
    {f₁ f₂ : D → R} {B₀ : Set D} (hagree : ∀ d, d ∉ B₀ → f₂ d = f₁ d)
    (u v : QubitHilbert Q.m) :
    ‖@inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) - @inner ℂ _ _ u v‖ ≤
      2 * Real.sqrt (∑ k ∈ queryBlockSupport Q B₀, ‖u.ofLp k‖ ^ 2) *
        Real.sqrt (∑ k ∈ queryBlockSupport Q B₀, ‖v.ofLp k‖ ^ 2) := by
  let π₁ := Q.queryPerm f₁
  let π₂ := Q.queryPerm f₂
  let K := queryBlockSupport Q B₀
  have hQ_inner :
      @inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) =
        ∑ k : Fin (2 ^ Q.m), @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, π₁, π₂]
  have huv_inner :
      @inner ℂ _ _ u v =
        ∑ k : Fin (2 ^ Q.m), @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k)) := by
    rw [PiLp.inner_apply]
    exact (Equiv.sum_comp π₁.symm fun k ↦ @inner ℂ _ _ (u.ofLp k) (v.ofLp k)).symm
  have hdiff :
      @inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) - @inner ℂ _ _ u v =
        (∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k))) -
          ∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k)) := by
    rw [hQ_inner, huv_inner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.subset_univ K) fun k _ hk ↦ ?_
    have hnot : ¬ ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z,
        Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ ∈ B₀ :=
      mt (mem_queryBlockSupport_iff Q B₀ k).mpr hk
    have hpeq : π₂.symm k = π₁.symm k := queryPerm_symm_eq_of_agree Q hagree hnot
    rw [hpeq, sub_self]
  have hbound_pair : ∀ f : D → R,
      ‖∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp ((Q.queryPerm f).symm k))‖ ≤
        Real.sqrt (∑ k ∈ K, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ K, ‖v.ofLp k‖ ^ 2) := by
    intro f
    calc ‖∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp ((Q.queryPerm f).symm k))‖
        ≤ ∑ k ∈ K, ‖@inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp ((Q.queryPerm f).symm k))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ K, ‖u.ofLp (π₁.symm k)‖ * ‖v.ofLp ((Q.queryPerm f).symm k)‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ k ∈ K, ‖u.ofLp (π₁.symm k)‖ ^ 2) *
            Real.sqrt (∑ k ∈ K, ‖v.ofLp ((Q.queryPerm f).symm k)‖ ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt K _ _
      _ = Real.sqrt (∑ k ∈ K, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ K, ‖v.ofLp k‖ ^ 2) := by
          rw [sum_norm_sq_queryPerm_symm Q B₀ f₁ u, sum_norm_sq_queryPerm_symm Q B₀ f v]
  rw [hdiff]
  calc ‖(∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k))) -
          ∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k))‖
      ≤ ‖∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k))‖ +
          ‖∑ k ∈ K, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k))‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (∑ k ∈ K, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ K, ‖v.ofLp k‖ ^ 2) +
          Real.sqrt (∑ k ∈ K, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ K, ‖v.ofLp k‖ ^ 2) :=
        add_le_add (hbound_pair f₂) (hbound_pair f₁)
    _ = 2 * Real.sqrt (∑ k ∈ K, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ K, ‖v.ofLp k‖ ^ 2) := by ring

private lemma sum_queryBlockSupport_le_one {D R : Type*} {M : ℕ} (Q : QuantumQuery D R)
    (B : Fin M → Set D) (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    (u : QubitHilbert Q.m) (hu : ‖u‖ = 1) :
    ∑ j : Fin M, ∑ k ∈ queryBlockSupport Q (B j), ‖u.ofLp k‖ ^ 2 ≤ 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun j ↦ queryBlockSupport Q (B j)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_queryBlockSupport_iff] at hk₁ hk₂
    rcases hk₁ with ⟨hi₁, hmem₁⟩
    rcases hk₂ with ⟨hi₂, hmem₂⟩
    exact Set.disjoint_left.mp (hB hne) hmem₁ hmem₂
  rw [← Finset.sum_biUnion hdisj]
  have hle : ∑ k ∈ Finset.univ.biUnion (fun j ↦ queryBlockSupport Q (B j)), ‖u.ofLp k‖ ^ 2 ≤
      ∑ k : Fin (2 ^ Q.m), ‖u.ofLp k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hnorm : ∑ k : Fin (2 ^ Q.m), ‖u.ofLp k‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h
    exact h.symm
  exact hle.trans_eq hnorm

/-! ### Combinatorial re-indexing and adversary progress induction -/

private lemma sum_powersetCard_reindex {M w : ℕ} (g : Finset (Fin M) → Fin M → ℝ) :
    ∑ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∑ j ∈ Finset.univ \ S, g (insert j S) j =
    ∑ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)),
      ∑ j ∈ T, g T j := by
  classical
  rw [← Finset.sum_sigma (Finset.powersetCard w Finset.univ)
      (fun S ↦ Finset.univ \ S) (fun p ↦ g (insert p.2 p.1) p.2),
    ← Finset.sum_sigma (Finset.powersetCard (w + 1) Finset.univ)
      (fun T ↦ T) (fun p ↦ g p.1 p.2)]
  refine Finset.sum_nbij (fun p ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨S, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self j S⟩
  · rintro ⟨S₁, j₁⟩ hp₁ ⟨S₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_sdiff, Finset.mem_univ] at hp₁ hp₂
    have hj : j₁ = j₂ := congrArg Sigma.snd heq
    subst hj
    have hS : insert j₁ S₁ = insert j₁ S₂ := congrArg Sigma.fst heq
    have hS' : S₁ = S₂ := by
      have := congrArg (fun T ↦ T.erase j₁) hS
      rwa [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] at this
    subst hS'
    rfl
  · rintro ⟨T, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hp
    refine ⟨⟨T.erase j, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_sdiff, Finset.mem_univ, Finset.notMem_erase, not_false_eq_true,
        and_true]
      rw [Finset.card_erase_of_mem hp.2, hp.1]
      omega
    · simp [Finset.insert_erase hp.2]

private lemma choose_mul_sub_eq_choose_succ_mul {M w : ℕ} :
    (Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ) =
      (Nat.choose M (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) := by
  have h := sum_powersetCard_reindex (M := M) (w := w) (fun _ _ ↦ (1 : ℝ))
  have hL :
      ∑ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
        ∑ _j ∈ Finset.univ \ S, (1 : ℝ) =
      (Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ) := by
    have hcard : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
        ∑ _j ∈ Finset.univ \ S, (1 : ℝ) = ((M - w : ℕ) : ℝ) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp [Finset.card_sdiff, Finset.subset_univ, hS.2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR :
      ∑ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)),
        ∑ _j ∈ T, (1 : ℝ) =
      (Nat.choose M (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) := by
    have hcard : ∀ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)),
        ∑ _j ∈ T, (1 : ℝ) = ((w + 1 : ℕ) : ℝ) := by
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      simp [hT.2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma adversary_progress_le {D R : Type*} {M w : ℕ} (hw : w < M)
    (Q : QuantumQuery D R) (B : Fin M → Set D)
    (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    (fOf : Finset (Fin M) → (D → R))
    (hagree : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → ∀ d, d ∉ B j → fOf (insert j S) d = fOf S d)
    (v₀ : QubitHilbert Q.m) (hv₀ : ‖v₀‖ = 1) :
    ∀ (t : ℕ) (U : Fin (t + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)),
      ∑ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
        ∑ j ∈ Finset.univ \ S,
          ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux Q (fOf S) t U v₀)
            (evalOpAux Q (fOf (insert j S)) t U v₀)‖ ≤
        2 * (t : ℝ) * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
          Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ))
  | 0, U => by
    have hterm : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
        ∀ j ∈ Finset.univ \ S,
          ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux Q (fOf S) 0 U v₀)
            (evalOpAux Q (fOf (insert j S)) 0 U v₀)‖ = 0 := by
      intro S _ j _
      rw [evalOpAux_zero, evalOpAux_zero, LinearIsometryEquiv.inner_map_map,
        inner_self_eq_norm_sq_to_K, hv₀]
      simp
    rw [Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero (hterm S hS)]
    simp
  | t + 1, U => by
    let U' : Fin (t + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m) := fun r ↦ U r.castSucc
    let X : Finset (Finset (Fin M)) := Finset.powersetCard w (Finset.univ : Finset (Fin M))
    let Y : Finset (Finset (Fin M)) := Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M))
    let ψ : Finset (Fin M) → QubitHilbert Q.m := fun S ↦ evalOpAux Q (fOf S) t U' v₀
    let wt : Finset (Fin M) → Fin M → ℝ :=
      fun S j ↦ ∑ k ∈ queryBlockSupport Q (B j), ‖(ψ S).ofLp k‖ ^ 2
    have hψ_norm : ∀ S : Finset (Fin M), ‖ψ S‖ = 1 := fun S ↦ by
      rw [LinearIsometryEquiv.norm_map, hv₀]
    have hstep_inner : ∀ S ∈ X, ∀ j ∈ Finset.univ \ S,
        ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux Q (fOf S) (t + 1) U v₀)
          (evalOpAux Q (fOf (insert j S)) (t + 1) U v₀)‖ ≤
        ‖(1 : ℂ) - @inner ℂ _ _ (ψ S) (ψ (insert j S))‖ +
          2 * Real.sqrt (wt S j) * Real.sqrt (wt (insert j S) j) := by
      intro S hS j hj
      have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
      rw [evalOpAux_succ, evalOpAux_succ]
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map]
      have hdecomp :
          (1 : ℂ) - @inner ℂ _ _ (Q.unitary (fOf S) (ψ S))
            (Q.unitary (fOf (insert j S)) (ψ (insert j S))) =
          ((1 : ℂ) - @inner ℂ _ _ (ψ S) (ψ (insert j S))) -
            (@inner ℂ _ _ (Q.unitary (fOf S) (ψ S))
              (Q.unitary (fOf (insert j S)) (ψ (insert j S))) -
              @inner ℂ _ _ (ψ S) (ψ (insert j S))) := by ring
      rw [hdecomp]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        (norm_inner_unitary_sub_le Q (hagree S hS j hj_not) (ψ S) (ψ (insert j S))))
    have hsum_step :
        ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
            ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux Q (fOf S) (t + 1) U v₀)
              (evalOpAux Q (fOf (insert j S)) (t + 1) U v₀)‖ ≤
          (∑ S ∈ X, ∑ j ∈ Finset.univ \ S, ‖(1 : ℂ) - @inner ℂ _ _ (ψ S) (ψ (insert j S))‖) +
            ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
              2 * Real.sqrt (wt S j) * Real.sqrt (wt (insert j S) j) := by
      calc _ ≤ ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
              (‖(1 : ℂ) - @inner ℂ _ _ (ψ S) (ψ (insert j S))‖ +
                2 * Real.sqrt (wt S j) * Real.sqrt (wt (insert j S) j)) :=
            Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun j hj ↦ hstep_inner S hS j hj
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hMw_pos : (0 : ℝ) < ((M - w : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hw)
    have hw1_pos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
    let c : ℝ := Real.sqrt (((M - w : ℕ) : ℝ) / ((w + 1 : ℕ) : ℝ))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hMw_pos hw1_pos)
    have hamgm :
        ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, 2 * Real.sqrt (wt S j) * Real.sqrt (wt (insert j S) j) ≤
          c * (∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt S j) +
            c⁻¹ * (∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt (insert j S) j) := by
      calc _ ≤ ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, (c * wt S j + c⁻¹ * wt (insert j S) j) :=
            Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun j _ ↦
              two_mul_sqrt_mul_sqrt_le
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc_pos
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hX_wt : ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt S j ≤ (Nat.choose M w : ℝ) := by
      calc ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt S j
          ≤ ∑ S ∈ X, ∑ j : Fin M, wt S j :=
            Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑ _S ∈ X, (1 : ℝ) :=
            Finset.sum_le_sum fun S _ ↦ sum_queryBlockSupport_le_one Q B hB (ψ S) (hψ_norm S)
        _ = (Nat.choose M w : ℝ) := by
            simp [X, Finset.card_powersetCard]
    have hY_wt : ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt (insert j S) j ≤
        (Nat.choose M (w + 1) : ℝ) := by
      rw [sum_powersetCard_reindex wt]
      calc ∑ T ∈ Y, ∑ j ∈ T, wt T j
          ≤ ∑ T ∈ Y, ∑ j : Fin M, wt T j :=
            Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑ _T ∈ Y, (1 : ℝ) :=
            Finset.sum_le_sum fun T _ ↦ sum_queryBlockSupport_le_one Q B hB (ψ T) (hψ_norm T)
        _ = (Nat.choose M (w + 1) : ℝ) := by
            simp [Y, Finset.card_powersetCard]
    have hterm_eq :
        c * (Nat.choose M w : ℝ) + c⁻¹ * (Nat.choose M (w + 1) : ℝ) =
          2 * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
      have hrel := choose_mul_sub_eq_choose_succ_mul (M := M) (w := w)
      have hsq_prod :
          Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) =
            Real.sqrt ((w + 1 : ℕ) : ℝ) * Real.sqrt ((M - w : ℕ) : ℝ) :=
        Real.sqrt_mul (le_of_lt hw1_pos) _
      have hc_eq : c = Real.sqrt ((M - w : ℕ) : ℝ) / Real.sqrt ((w + 1 : ℕ) : ℝ) :=
        Real.sqrt_div (le_of_lt hMw_pos) _
      have h1 : c * (Nat.choose M w : ℝ) =
          ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
        rw [hc_eq, hsq_prod]
        have hsqMw : Real.sqrt ((M - w : ℕ) : ℝ) * Real.sqrt ((M - w : ℕ) : ℝ) =
            ((M - w : ℕ) : ℝ) := Real.mul_self_sqrt (le_of_lt hMw_pos)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hw1_pos), ne_of_gt (Real.sqrt_pos.mpr hMw_pos)]
        nlinarith [hsqMw]
      have h2 : c⁻¹ * (Nat.choose M (w + 1) : ℝ) =
          ((Nat.choose M (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
        rw [hc_eq, inv_div, hsq_prod]
        have hsqw1 : Real.sqrt ((w + 1 : ℕ) : ℝ) * Real.sqrt ((w + 1 : ℕ) : ℝ) =
            ((w + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (le_of_lt hw1_pos)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hw1_pos), ne_of_gt (Real.sqrt_pos.mpr hMw_pos)]
        nlinarith [hsqw1]
      rw [h1, h2, ← hrel]
      ring
    have hih := adversary_progress_le hw Q B hB fOf hagree v₀ hv₀ t U'
    have hinc :
        ∑ S ∈ X, ∑ j ∈ Finset.univ \ S, 2 * Real.sqrt (wt S j) * Real.sqrt (wt (insert j S) j) ≤
          2 * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
      calc _ ≤ c * (∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt S j) +
                c⁻¹ * (∑ S ∈ X, ∑ j ∈ Finset.univ \ S, wt (insert j S) j) := hamgm
        _ ≤ c * (Nat.choose M w : ℝ) + c⁻¹ * (Nat.choose M (w + 1) : ℝ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hX_wt (le_of_lt hc_pos))
              (mul_le_mul_of_nonneg_left hY_wt (inv_nonneg.mpr (le_of_lt hc_pos)))
        _ = _ := hterm_eq
    have hadd_eq :
        2 * (t : ℝ) * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) +
          2 * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) =
        2 * ((t + 1 : ℕ) : ℝ) * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
      push_cast; ring
    linarith [hsum_step, hih, hinc, hadd_eq]

end AdversaryHelpers

/-! ### Ambainis block-Hamming quantum adversary lower bounds -/

section BlockHamming

/-- Ambainis block-Hamming quantum adversary lower bound in Heinrich's quantum query model:
if `B : Fin M → Set D` is a pairwise disjoint family of blocks, `fOf S` and `fOf (insert j S)`
agree outside `B j` and have solution-operator values separated by at least `2 * ε` for all
`S` of cardinality `w < M` and `j ∉ S`, and
`2 * n < (1 - 2 * √(θ * (1 - θ))) * √((w + 1) * (M - w))` for `0 ≤ θ < 1 / 2`, then
`ENNReal.ofReal ε ≤ minQueryError n S_op F θ`. -/
theorem minQueryError_ge_of_blockHamming {D R G : Type*} [PseudoMetricSpace G]
    {M w n : ℕ} (hw : w < M) {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (B : Fin M → Set D) (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    (fOf : Finset (Fin M) → (D → R))
    (hagree : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → ∀ d, d ∉ B j → fOf (insert j S) d = fOf S d)
    (S_op : (D → R) → G) (F : Set (D → R))
    (hmemX : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)), fOf S ∈ F)
    (hmemY : ∀ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)), fOf T ∈ F)
    (hsep : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → 2 * ε ≤ dist (S_op (fOf S)) (S_op (fOf (insert j S))))
    (hquery : 2 * (n : ℝ) <
      (1 - 2 * Real.sqrt (θ * (1 - θ))) * Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ))) :
    ENNReal.ofReal ε ≤ minQueryError n S_op F θ := by
  rw [minQueryError_def]
  refine le_iInf₂ fun A hA ↦ ?_
  by_contra hlt
  push Not at hlt
  let X : Finset (Finset (Fin M)) := Finset.powersetCard w (Finset.univ : Finset (Fin M))
  have hfun_lt : ∀ f ∈ F, A.funError S_op f θ < ENNReal.ofReal ε := fun f hf ↦
    lt_of_le_of_lt
      (le_iSup₂ (f := fun g (_ : g ∈ F) ↦ A.funError S_op g θ) f hf)
      (by rwa [← QuantumAlgorithm.algError_def])
  have hpair_lb : ∀ S ∈ X, ∀ j ∈ Finset.univ \ S,
      1 - 2 * Real.sqrt (θ * (1 - θ)) ≤
        ‖(1 : ℂ) - @inner ℂ _ _ (A.finalState (fOf S)) (A.finalState (fOf (insert j S)))‖ := by
    intro S hS j hj
    have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hT : insert j S ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)) := by
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hj_not, hS.2]⟩
    rcases A.exists_prob_of_funError_lt S_op (fOf S) θ (hfun_lt _ (hmemX S hS)) with
      ⟨ε₁, _, hε₁, hp₁⟩
    rcases A.exists_prob_of_funError_lt S_op (fOf (insert j S)) θ (hfun_lt _ (hmemY _ hT)) with
      ⟨ε₂, _, hε₂, hp₂⟩
    have hdisj : Disjoint (Metric.closedBall (S_op (fOf S)) ε₁)
        (Metric.closedBall (S_op (fOf (insert j S))) ε₂) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [Metric.mem_closedBall] at hx₁ hx₂
      have htri : dist (S_op (fOf S)) (S_op (fOf (insert j S))) ≤
          dist x (S_op (fOf S)) + dist x (S_op (fOf (insert j S))) := by
        rw [dist_comm x (S_op (fOf S))]
        exact dist_triangle _ _ _
      linarith [hsep S hS j hj_not, htri, hx₁, hx₂, hε₁, hε₂]
    have hinner := norm_inner_finalState_le_of_disjoint_prob A (fOf S) (fOf (insert j S))
      hdisj hθ0 hθ hp₁ hp₂
    have hsub :
        ‖(1 : ℂ)‖ - ‖@inner ℂ _ _ (A.finalState (fOf S)) (A.finalState (fOf (insert j S)))‖ ≤
          ‖(1 : ℂ) - @inner ℂ _ _ (A.finalState (fOf S)) (A.finalState (fOf (insert j S)))‖ :=
      norm_sub_norm_le _ _
    simp only [norm_one] at hsub
    linarith
  have hlb_sum :
      ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) * (1 - 2 * Real.sqrt (θ * (1 - θ))) ≤
        ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
          ‖(1 : ℂ) - @inner ℂ _ _ (A.finalState (fOf S)) (A.finalState (fOf (insert j S)))‖ := by
    calc ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) * (1 - 2 * Real.sqrt (θ * (1 - θ)))
        = ∑ S ∈ X, ∑ _j ∈ Finset.univ \ S, (1 - 2 * Real.sqrt (θ * (1 - θ))) := by
          have hcard : ∀ S ∈ X,
              ∑ _j ∈ Finset.univ \ S, (1 - 2 * Real.sqrt (θ * (1 - θ))) =
                ((M - w : ℕ) : ℝ) * (1 - 2 * Real.sqrt (θ * (1 - θ))) := by
            intro S hS
            rw [Finset.mem_powersetCard] at hS
            simp [Finset.card_sdiff, Finset.subset_univ, hS.2]
            ring
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun j hj ↦ hpair_lb S hS j hj
  have hinit_norm : ‖EuclideanSpace.single A.initState (1 : ℂ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hub_sum := adversary_progress_le hw A.query B hB fOf hagree
    (EuclideanSpace.single A.initState (1 : ℂ)) hinit_norm A.numQueries A.unitaries
  have hfinal_eq :
      ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
        ‖(1 : ℂ) - @inner ℂ _ _ (A.finalState (fOf S)) (A.finalState (fOf (insert j S)))‖ =
      ∑ S ∈ X, ∑ j ∈ Finset.univ \ S,
        ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux A.query (fOf S) A.numQueries A.unitaries
            (EuclideanSpace.single A.initState 1))
          (evalOpAux A.query (fOf (insert j S)) A.numQueries A.unitaries
            (EuclideanSpace.single A.initState 1))‖ := by
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.finalState_def,
      QuantumAlgorithm.evalOp_def, QuantumAlgorithm.evalOp_def]
  rw [← hfinal_eq] at hub_sum
  have hR_pos : (0 : ℝ) < (Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hw)))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hw))
  have hden_pos : (0 : ℝ) < Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hw)))
  have hcomb :
      ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) * (1 - 2 * Real.sqrt (θ * (1 - θ))) ≤
        2 * (A.numQueries : ℝ) * ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) /
          Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) :=
    hlb_sum.trans hub_sum
  rw [le_div_iff₀ hden_pos] at hcomb
  have hcancel :
      (1 - 2 * Real.sqrt (θ * (1 - θ))) * Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) ≤
        2 * (A.numQueries : ℝ) := by
    have h' :
        ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) *
          ((1 - 2 * Real.sqrt (θ * (1 - θ))) *
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ))) ≤
        ((Nat.choose M w : ℝ) * ((M - w : ℕ) : ℝ)) * (2 * (A.numQueries : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left h' hR_pos
  have hAn : (A.numQueries : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hA
  linarith

/-- Standard-threshold ($\theta = 1 / 4$) Ambainis block-Hamming quantum adversary lower bound:
if `256 * n ^ 2 ≤ (w + 1) * (M - w)` with `w < M`, then
`ENNReal.ofReal ε ≤ minQueryErrorStd n S_op F`. -/
theorem minQueryErrorStd_ge_of_blockHamming {D R G : Type*} [PseudoMetricSpace G]
    {M w n : ℕ} (hw : w < M) {ε : ℝ}
    (B : Fin M → Set D) (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    (fOf : Finset (Fin M) → (D → R))
    (hagree : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → ∀ d, d ∉ B j → fOf (insert j S) d = fOf S d)
    (S_op : (D → R) → G) (F : Set (D → R))
    (hmemX : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)), fOf S ∈ F)
    (hmemY : ∀ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)), fOf T ∈ F)
    (hsep : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → 2 * ε ≤ dist (S_op (fOf S)) (S_op (fOf (insert j S))))
    (hquery : 256 * n ^ 2 ≤ (w + 1) * (M - w)) :
    ENNReal.ofReal ε ≤ minQueryErrorStd n S_op F := by
  rw [minQueryErrorStd_def]
  have hcoef : (1 / 8 : ℝ) < 1 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) := by
    have hlt : 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) < 7 / 8 := by
      have hsq : (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 2 < (7 / 8 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [sq_nonneg (7 / 8 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))),
        Real.sqrt_nonneg ((1 / 4 : ℝ) * (1 - 1 / 4))]
    linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hw)))
  have h16n : 16 * (n : ℝ) ≤ Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have hcast : ((256 * n ^ 2 : ℕ) : ℝ) ≤ (((w + 1) * (M - w) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hquery
    push_cast at hcast ⊢
    linarith
  have hq : 2 * (n : ℝ) <
      (1 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) *
        Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
    calc 2 * (n : ℝ) = (1 / 8 : ℝ) * (16 * (n : ℝ)) := by ring
      _ ≤ (1 / 8 : ℝ) * Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by linarith
      _ < (1 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) *
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_right hcoef hsqrt_pos
  exact minQueryError_ge_of_blockHamming hw (by norm_num) (by norm_num)
    B hB fOf hagree S_op F hmemX hmemY hsep hq

end BlockHamming

/-! ### Quantum summation lower bounds on discrete $L_p$ unit balls -/

section SummationLowerBounds

private lemma inv_le_rpow_neg_of_le_one {a t : ℝ} (ha : 1 ≤ a) (ht : t ≤ 1) :
    a⁻¹ ≤ a ^ (-t) := by
  have h1 : a ^ (-1 : ℝ) ≤ a ^ (-t) :=
    Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  rwa [Real.rpow_neg_one] at h1

private lemma minQueryErrorStd_meanSum_discreteLpBall_ge_of_blockParams
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M b w n : ℕ} (hw : w < M) (hMb : M * b ≤ Fintype.card ι)
    {v : ℝ} (hv : 0 ≤ v)
    (hball_top : p = ⊤ → v ≤ 1)
    (hball_fin : p ≠ ⊤ → (((w + 1) * b : ℕ) : ℝ) * v ^ p.toReal ≤ (Fintype.card ι : ℝ))
    (hquery : 256 * n ^ 2 ≤ (w + 1) * (M - w)) :
    ENNReal.ofReal ((b : ℝ) * v / (2 * (Fintype.card ι : ℝ))) ≤
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let blockIdx : Fin M → Fin b → ι := fun j r ↦
    e.symm ⟨b * j.val + r.val, by
      have h1 : b * j.val + r.val < b * (j.val + 1) := by
        rw [mul_add, mul_one]; exact Nat.add_lt_add_left r.isLt _
      have h2 : b * (j.val + 1) ≤ M * b := by
        rw [mul_comm b]; exact Nat.mul_le_mul_right b j.isLt
      exact lt_of_lt_of_le h1 (h2.trans hMb)⟩
  have hblockIdx_inj : ∀ {j₁ j₂ : Fin M} {r₁ r₂ : Fin b},
      blockIdx j₁ r₁ = blockIdx j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
    intro j₁ j₂ r₁ r₂ h
    have hval : b * j₁.val + r₁.val = b * j₂.val + r₂.val :=
      congrArg Fin.val (e.symm.injective h)
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by subst hb0; exact Fin.elim0 r₁
    have hj : j₁.val = j₂.val := by
      have hdiv := congrArg (· / b) hval
      rwa [Nat.mul_add_div hb_pos, Nat.mul_add_div hb_pos,
        Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at hdiv
    have hr : r₁.val = r₂.val := by
      have hmod := congrArg (· % b) hval
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
    exact ⟨Fin.ext hj, Fin.ext hr⟩
  let blockFinset : Fin M → Finset ι := fun j ↦ Finset.univ.image (blockIdx j)
  let B : Fin M → Set ι := fun j ↦ (blockFinset j : Set ι)
  have hblock_card : ∀ j : Fin M, (blockFinset j).card = b := fun j ↦ by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ (hblockIdx_inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hblock_disj : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ → Disjoint (blockFinset j₁) (blockFinset j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, h⟩
    exact hne (hblockIdx_inj h).1.symm
  have hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := fun j₁ j₂ hne ↦ by
    simpa [B] using Finset.disjoint_coe.mpr (hblock_disj hne)
  let fOf : Finset (Fin M) → (ι → ℝ) := fun S x ↦
    if x ∈ S.biUnion blockFinset then v else 0
  have hbiUnion_card : ∀ S : Finset (Fin M), (S.biUnion blockFinset).card = S.card * b := by
    intro S
    rw [Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hblock_disj hne]
    simp [hblock_card]
  have hagree : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S → ∀ d, d ∉ B j → fOf (insert j S) d = fOf S d := by
    intro S _ j _ d hd
    have hd' : d ∉ blockFinset j := hd
    simp [fOf, hd']
  have hmem_of_card_le : ∀ S : Finset (Fin M), S.card ≤ w + 1 → fOf S ∈ discreteLpBall p := by
    intro S hScard
    rw [mem_discreteLpBall]
    by_cases htop : p = ⊤
    · subst htop
      refine discreteLpNorm_le_of_forall_le (by simp) (fOf S) zero_le_one fun x ↦ ?_
      dsimp only [fOf]
      split_ifs
      · rw [abs_of_nonneg hv]; exact hball_top rfl
      · simp
    · rw [discreteLpNorm_of_ne_top htop]
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) htop
      have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hsum : ∑ x : ι, |fOf S x| ^ p.toReal = ((S.card * b : ℕ) : ℝ) * v ^ p.toReal := by
        have hterm : ∀ x : ι,
            |fOf S x| ^ p.toReal = if x ∈ S.biUnion blockFinset then v ^ p.toReal else 0 := by
          intro x
          dsimp only [fOf]
          split_ifs
          · rw [abs_of_nonneg hv]
          · simp [Real.zero_rpow (ne_of_gt hp_pos)]
        simp_rw [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hbiUnion_card]
      rw [hsum]
      have hbase_le : (Fintype.card ι : ℝ)⁻¹ * (((S.card * b : ℕ) : ℝ) * v ^ p.toReal) ≤ 1 := by
        rw [inv_mul_le_iff₀ hN_pos, mul_one]
        have hle_nat : ((S.card * b : ℕ) : ℝ) ≤ (((w + 1) * b : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_right b hScard)
        exact (mul_le_mul_of_nonneg_right hle_nat (Real.rpow_nonneg hv _)).trans (hball_fin htop)
      have hbase_nonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (((S.card * b : ℕ) : ℝ) * v ^ p.toReal) :=
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hv _))
      calc ((Fintype.card ι : ℝ)⁻¹ * (((S.card * b : ℕ) : ℝ) * v ^ p.toReal)) ^ (1 / p.toReal)
          ≤ (1 : ℝ) ^ (1 / p.toReal) := Real.rpow_le_rpow hbase_nonneg hbase_le (by positivity)
        _ = 1 := Real.one_rpow _
  have hmemX : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      fOf S ∈ discreteLpBall p := fun S hS ↦
    hmem_of_card_le S (by rw [(Finset.mem_powersetCard.mp hS).2]; exact Nat.le_succ w)
  have hmemY : ∀ T ∈ Finset.powersetCard (w + 1) (Finset.univ : Finset (Fin M)),
      fOf T ∈ discreteLpBall p := fun T hT ↦
    hmem_of_card_le T (le_of_eq (Finset.mem_powersetCard.mp hT).2)
  have hmean : ∀ S : Finset (Fin M),
      meanSum (fOf S) = (Fintype.card ι : ℝ)⁻¹ * (((S.card * b : ℕ) : ℝ) * v) := by
    intro S
    rw [meanSum_def]
    congr 1
    simp only [fOf]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hbiUnion_card]
  have hsep : ∀ S ∈ Finset.powersetCard w (Finset.univ : Finset (Fin M)),
      ∀ j : Fin M, j ∉ S →
        2 * ((b : ℝ) * v / (2 * (Fintype.card ι : ℝ))) ≤
          dist (meanSum (fOf S)) (meanSum (fOf (insert j S))) := by
    intro S _ j hj
    rw [Real.dist_eq, hmean S, hmean (insert j S), Finset.card_insert_of_notMem hj]
    have hdiff :
        (Fintype.card ι : ℝ)⁻¹ * (((S.card * b : ℕ) : ℝ) * v) -
          (Fintype.card ι : ℝ)⁻¹ * ((((S.card + 1) * b : ℕ) : ℝ) * v) =
        -((b : ℝ) * v / (Fintype.card ι : ℝ)) := by
      push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hN]
    exact le_rfl
  exact minQueryErrorStd_ge_of_blockHamming hw B hB fOf hagree
    (meanSum (ι := ι)) (discreteLpBall p) hmemX hmemY hsep hquery

/-- Universal $n^{-1}$ quantum summation lower bound on normalized discrete $L_p$ unit balls:
for every finite nonempty type `ι`, every $1 \le p \le \infty$, and every $n \ge 1$ with
$n \le \frac{1}{32} |\iota|$,
$\mathrm{minQueryErrorStd}\; n\; \mathrm{meanSum}\; (\mathrm{discreteLpBall}\; p) \ge
\frac{1}{128} n^{-1}$. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_ge_inv
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ (1 / 32 : ℝ) * (Fintype.card ι : ℝ)) :
    ENNReal.ofReal ((1 / 128 : ℝ) * (n : ℝ)⁻¹) ≤
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) := by
  have h32n : 32 * n ≤ Fintype.card ι := by
    have h : (32 * n : ℝ) ≤ (Fintype.card ι : ℝ) := by linarith
    exact_mod_cast h
  let M : ℕ := 32 * n
  let w : ℕ := 16 * n - 1
  let b : ℕ := Fintype.card ι / M
  have hw : w < M := by omega
  have hMb : M * b ≤ Fintype.card ι := Nat.mul_div_le (Fintype.card ι) M
  have hquery : 256 * n ^ 2 ≤ (w + 1) * (M - w) := by
    have hw1 : w + 1 = 16 * n := by omega
    have hMw : M - w = 16 * n + 1 := by omega
    rw [hw1, hMw]
    nlinarith
  have htop_lb :
      ENNReal.ofReal ((b : ℝ) * 1 / (2 * (Fintype.card ι : ℝ))) ≤
        minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall (ι := ι) ⊤) :=
    minQueryErrorStd_meanSum_discreteLpBall_ge_of_blockParams le_top hw hMb zero_le_one
      (fun _ ↦ le_rfl) (fun h ↦ (h rfl).elim) hquery
  have hM_pos : 0 < M := by omega
  have hb_ge1 : 1 ≤ b := Nat.div_pos h32n hM_pos
  have hN_lt : Fintype.card ι < M * (b + 1) := by
    have hmod : Fintype.card ι % M < M := Nat.mod_lt _ hM_pos
    have hdiv : M * b + Fintype.card ι % M = Fintype.card ι := Nat.div_add_mod (Fintype.card ι) M
    nlinarith
  have hN_le : Fintype.card ι ≤ 2 * (M * b) := by nlinarith
  have hconst :
      (1 / 128 : ℝ) * (n : ℝ)⁻¹ ≤ (b : ℝ) * 1 / (2 * (Fintype.card ι : ℝ)) := by
    have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hN_le_real : (Fintype.card ι : ℝ) ≤ 64 * (n : ℝ) * (b : ℝ) := by
      have h : (Fintype.card ι : ℝ) ≤ ((2 * (M * b) : ℕ) : ℝ) := Nat.cast_le.mpr hN_le
      push_cast [M] at h
      linarith
    rw [mul_one, le_div_iff₀ (by positivity)]
    have hmul : (1 / 128 : ℝ) * (n : ℝ)⁻¹ * (2 * (Fintype.card ι : ℝ)) ≤
        (1 / 128 : ℝ) * (n : ℝ)⁻¹ * (2 * (64 * (n : ℝ) * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : (1 / 128 : ℝ) * (n : ℝ)⁻¹ * (2 * (64 * (n : ℝ) * (b : ℝ))) = (b : ℝ) := by
      field_simp [ne_of_gt hn_pos]
      ring
    linarith
  have hmono :
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall (ι := ι) ⊤) ≤
        minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) :=
    minQueryError_mono_set n (meanSum (ι := ι))
      (discreteLpBall_anti (zero_lt_one.trans_le hp) le_top) (1 / 4)
  exact (ENNReal.ofReal_le_ofReal hconst).trans (htop_lb.trans hmono)

private lemma minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two_large
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {n : ℕ} (hn : 1 ≤ n) (hcase : 256 * n ^ 2 ≤ Fintype.card ι) :
    ENNReal.ofReal ((1 / 2048 : ℝ) *
        min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
          ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))) ≤
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) := by
  have htop : p ≠ ⊤ := ne_top_of_lt hp2
  have hq_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp1
  have hq_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := 256 * n ^ 2
  let b : ℕ := Fintype.card ι / M
  have hM_pos : 0 < M := by positivity
  have hMb : M * b ≤ Fintype.card ι := Nat.mul_div_le (Fintype.card ι) M
  have hb_ge1 : 1 ≤ b := Nat.div_pos hcase hM_pos
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_ge1
  let v : ℝ := ((Fintype.card ι : ℝ) / (b : ℝ)) ^ (1 / p.toReal)
  have hball_fin : (((0 + 1) * b : ℕ) : ℝ) * v ^ p.toReal ≤ (Fintype.card ι : ℝ) := by
    dsimp only [v]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one,
      zero_add, one_mul, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
  have hlb := minQueryErrorStd_meanSum_discreteLpBall_ge_of_blockParams (n := n) hp1 hM_pos hMb
    (Real.rpow_nonneg (by positivity) _) (fun h ↦ (htop h).elim) (fun _ ↦ hball_fin) (by simp [M])
  have hN_le : Fintype.card ι ≤ 2 * (M * b) := by
    have hmod : Fintype.card ι % M < M := Nat.mod_lt _ hM_pos
    have hdiv : M * b + Fintype.card ι % M = Fintype.card ι := Nat.div_add_mod (Fintype.card ι) M
    nlinarith
  have hratio : ((512 * (n : ℝ) ^ 2)⁻¹ : ℝ) ≤ (b : ℝ) / (Fintype.card ι : ℝ) := by
    have h : (Fintype.card ι : ℝ) ≤ ((2 * (M * b) : ℕ) : ℝ) := Nat.cast_le.mpr hN_le
    push_cast [M] at h
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hN_pos]
    linarith
  have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    linarith [(div_le_one hq_pos).mpr hq_ge1]
  have hsep_eq :
      (b : ℝ) * v / (2 * (Fintype.card ι : ℝ)) =
        (1 / 2 : ℝ) * ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (1 - 1 / p.toReal) := by
    have hv_eq : v = ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal)) := by
      dsimp only [v]
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hv_eq, show (b : ℝ) * ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal)) /
          (2 * (Fintype.card ι : ℝ)) =
        (1 / 2 : ℝ) * (((b : ℝ) / (Fintype.card ι : ℝ)) ^ (1 : ℝ) *
          ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal))) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add (by positivity), sub_eq_add_neg]
  have h512_lb : (1 / 1024 : ℝ) ≤ (512 : ℝ) ^ (-(1 - 1 / p.toReal)) := by
    have hinv_pos : 0 ≤ 1 / p.toReal := by positivity
    linarith [inv_le_rpow_neg_of_le_one (a := 512) (t := 1 - 1 / p.toReal)
      (by norm_num) (by linarith)]
  have hpow_lb :
      (1 / 1024 : ℝ) * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) ≤
        ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (1 - 1 / p.toReal) := by
    calc (1 / 1024 : ℝ) * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))
        ≤ (512 : ℝ) ^ (-(1 - 1 / p.toReal)) * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal)) :=
          mul_le_mul_of_nonneg_right h512_lb (Real.rpow_nonneg (le_of_lt hn_pos) _)
      _ = (512 * (n : ℝ) ^ 2) ^ (-(1 - 1 / p.toReal)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 2; ring
      _ = ((512 * (n : ℝ) ^ 2)⁻¹ : ℝ) ^ (1 - 1 / p.toReal) := by
          rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
      _ ≤ ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (1 - 1 / p.toReal) :=
          Real.rpow_le_rpow (by positivity) hratio hexp_nonneg
  have hconst :
      (1 / 2048 : ℝ) *
          min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1)) ≤
        (b : ℝ) * v / (2 * (Fintype.card ι : ℝ)) := by
    rw [hsep_eq]
    calc (1 / 2048 : ℝ) *
            min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
              ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))
        ≤ (1 / 2 : ℝ) * ((1 / 1024 : ℝ) * (n : ℝ) ^ (-2 * (1 - 1 / p.toReal))) := by
          linarith [min_le_left ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))]
      _ ≤ (1 / 2 : ℝ) * ((b : ℝ) / (Fintype.card ι : ℝ)) ^ (1 - 1 / p.toReal) :=
          mul_le_mul_of_nonneg_left hpow_lb (by norm_num)
  exact (ENNReal.ofReal_le_ofReal hconst).trans hlb

private lemma minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two_small
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {n : ℕ} (hn : 1 ≤ n) (h32n : 32 * n ≤ Fintype.card ι) (hcase : Fintype.card ι < 256 * n ^ 2) :
    ENNReal.ofReal ((1 / 2048 : ℝ) *
        min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
          ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))) ≤
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) := by
  have htop : p ≠ ⊤ := ne_top_of_lt hp2
  have hq_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp1
  have hq_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let N : ℕ := Fintype.card ι
  let w : ℕ := 512 * n ^ 2 / N
  have hN_nat_pos : 0 < N := Fintype.card_pos
  have h2w_le_N : 2 * w ≤ N := by
    have hmul : N * (2 * w) ≤ N * N := by
      calc N * (2 * w) = 2 * (N * w) := by ring
        _ ≤ 2 * (512 * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_div_le (512 * n ^ 2) N)
        _ ≤ N * N := by nlinarith [h32n]
    exact Nat.le_of_mul_le_mul_left hmul hN_nat_pos
  have hw : w < N := by omega
  have hquery : 256 * n ^ 2 ≤ (w + 1) * (N - w) := by
    have hmod : 512 * n ^ 2 % N < N := Nat.mod_lt _ hN_nat_pos
    have hdiv : N * w + 512 * n ^ 2 % N = 512 * n ^ 2 := Nat.div_add_mod (512 * n ^ 2) N
    have hlt_div : 512 * n ^ 2 < N * (w + 1) := by nlinarith
    have hN_le_2 : N ≤ 2 * (N - w) := by omega
    nlinarith
  have hw1_pos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  let v : ℝ := ((Fintype.card ι : ℝ) / ((w + 1 : ℕ) : ℝ)) ^ (1 / p.toReal)
  have hball_fin : (((w + 1) * 1 : ℕ) : ℝ) * v ^ p.toReal ≤ (Fintype.card ι : ℝ) := by
    dsimp only [v]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one,
      mul_one, mul_div_cancel₀ _ (ne_of_gt hw1_pos)]
  have hlb := minQueryErrorStd_meanSum_discreteLpBall_ge_of_blockParams hp1 hw
    (by simp [N] : N * 1 ≤ Fintype.card ι) (Real.rpow_nonneg (by positivity) _)
    (fun h ↦ (htop h).elim) (fun _ ↦ hball_fin) hquery
  have hw1_le : ((w + 1 : ℕ) : ℝ) ≤ 1024 * (n : ℝ) ^ 2 / (Fintype.card ι : ℝ) := by
    have h1 : N * w ≤ 512 * n ^ 2 := Nat.mul_div_le (512 * n ^ 2) N
    have hnat : (w + 1) * N ≤ 1024 * n ^ 2 := by nlinarith [hcase]
    have h : (((w + 1) * N : ℕ) : ℝ) ≤ ((1024 * n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [N] at h
    exact (le_div_iff₀ hN_pos).mpr (by push_cast; linarith)
  have hsep_eq :
      ((1 : ℕ) : ℝ) * v / (2 * (Fintype.card ι : ℝ)) =
        (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1) *
          ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) := by
    have hv_split : v = (Fintype.card ι : ℝ) ^ (1 / p.toReal) *
        ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) := by
      dsimp only [v]
      rw [Real.div_rpow (le_of_lt hN_pos) (le_of_lt hw1_pos),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hw1_pos)]
    rw [hv_split, Nat.cast_one, one_mul,
      show (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) /
          (2 * (Fintype.card ι : ℝ)) =
        (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) ^ (1 / p.toReal) *
          (Fintype.card ι : ℝ) ^ (-1 : ℝ)) * ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) by
        rw [Real.rpow_neg_one]; ring,
      ← Real.rpow_add hN_pos, sub_eq_add_neg]
  have h1024_lb : (1 / 1024 : ℝ) ≤ (1024 : ℝ) ^ (-(1 / p.toReal)) := by
    linarith [inv_le_rpow_neg_of_le_one (a := 1024) (t := 1 / p.toReal) (by norm_num)
      ((div_le_one hq_pos).mpr hq_ge1)]
  have hw1_rpow :
      (1024 * (n : ℝ) ^ 2 / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal)) ≤
        ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hw1_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw1_pos _)
      (Real.rpow_le_rpow (le_of_lt hw1_pos) hw1_le (by positivity))
  have hrhs_split :
      (1024 * (n : ℝ) ^ 2 / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal)) =
        (1024 : ℝ) ^ (-(1 / p.toReal)) * (n : ℝ) ^ (-2 / p.toReal) *
          (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
    rw [Real.div_rpow (by positivity) (le_of_lt hN_pos),
      Real.mul_rpow (by norm_num) (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hN_pos), neg_neg,
      show ((n : ℝ) ^ 2) ^ (-(1 / p.toReal)) = (n : ℝ) ^ (-2 / p.toReal) by
        rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring]
  have hconst :
      (1 / 2048 : ℝ) *
          min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1)) ≤
        ((1 : ℕ) : ℝ) * v / (2 * (Fintype.card ι : ℝ)) := by
    rw [hsep_eq]
    calc (1 / 2048 : ℝ) *
            min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
              ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))
        ≤ (1 / 2 : ℝ) * (1 / 1024 : ℝ) *
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1)) := by
          linarith [min_le_right ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))]
      _ ≤ (1 / 2 : ℝ) * (1024 : ℝ) ^ (-(1 / p.toReal)) *
            ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1) *
            (1024 * (n : ℝ) ^ 2 / (Fintype.card ι : ℝ)) ^ (-(1 / p.toReal)) := by
          have hN_exp :
              (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1) * (Fintype.card ι : ℝ) ^ (1 / p.toReal) =
                (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          rw [hrhs_split, ← hN_exp]; ring
      _ ≤ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1) *
            ((w + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) :=
          mul_le_mul_of_nonneg_left hw1_rpow (by positivity)
  exact (ENNReal.ofReal_le_ofReal hconst).trans hlb

/-- Quantum summation lower bound on normalized discrete $L_p$ unit balls for $1 \le p < 2$:
for every finite nonempty type `ι`, every $1 \le p < 2$, and every $n \ge 1$ with
$n \le \frac{1}{32} |\iota|$,
$\mathrm{minQueryErrorStd}\; n\; \mathrm{meanSum}\; (\mathrm{discreteLpBall}\; p) \ge
\frac{1}{2048} \min(n^{-2(1 - 1/p)}, n^{-2/p} |\iota|^{2/p - 1})$. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {n : ℕ} (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ (1 / 32 : ℝ) * (Fintype.card ι : ℝ)) :
    ENNReal.ofReal ((1 / 2048 : ℝ) *
        min ((n : ℝ) ^ (-2 * (1 - 1 / p.toReal)))
          ((n : ℝ) ^ (-2 / p.toReal) * (Fintype.card ι : ℝ) ^ (2 / p.toReal - 1))) ≤
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) := by
  have h32n : 32 * n ≤ Fintype.card ι := by
    have h : (32 * n : ℝ) ≤ (Fintype.card ι : ℝ) := by linarith
    exact_mod_cast h
  by_cases hcase : 256 * n ^ 2 ≤ Fintype.card ι
  · exact minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two_large hp1 hp2 hn hcase
  · exact minQueryErrorStd_meanSum_discreteLpBall_ge_of_lt_two_small hp1 hp2 hn h32n
      (lt_of_not_ge hcase)

/-! ### Hypothesis-sharpness witness -/

/-- Sharpness witness for the regime condition $n \le c |\iota|$ in the quantum summation lower
bounds: whenever $|\iota| \le n$, querying every coordinate deterministically gives
`minQueryErrorStd n meanSum (discreteLpBall p) = 0` for all $1 \le p \le \infty$. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_eq_zero_of_card_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (hn : Fintype.card ι ≤ n) :
    minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p) = 0 := by
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  have hzero : minQueryError k (meanSum (ι := ι)) (discreteLpBall p) 0 = 0 :=
    minQueryError_zero_of_finite_linear_eval k (fun _ ↦ (k : ℝ)⁻¹) e
      (meanSum (ι := ι)) (discreteLpBall p) ((k : ℝ) ^ (1 / p.toReal))
      (fun f _ ↦ by
        rw [meanSum_def, Finset.mul_sum]
        exact (Equiv.sum_comp e fun x ↦ (k : ℝ)⁻¹ * f x).symm)
      (fun f hf r ↦ abs_apply_le_of_mem_discreteLpBall hp hf (e r))
  apply le_antisymm _ bot_le
  calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall p)
      = minQueryError n (meanSum (ι := ι)) (discreteLpBall p) (1 / 4) :=
        minQueryErrorStd_def _ _ _
    _ ≤ minQueryError n (meanSum (ι := ι)) (discreteLpBall p) 0 :=
        minQueryError_antitone_theta n _ _ (by norm_num)
    _ ≤ minQueryError k (meanSum (ι := ι)) (discreteLpBall p) 0 :=
        minQueryError_antitone_queries hn _ _ 0
    _ = 0 := hzero

end SummationLowerBounds

end QuantumQuery

end
