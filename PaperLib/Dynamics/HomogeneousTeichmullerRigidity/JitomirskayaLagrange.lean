module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JitomirskayaCocycle
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Block Cosine Lagrange Interpolation Bounds for the Almost Mathieu Operator

Proves the uniform sub-exponential Lagrange basis bound on two-block sets of cosine nodes
for Diophantine frequencies $\alpha$ and Diophantine non-resonant phases $x$ (Jitomirskaya 1999,
*Ann. of Math.* 150, 1159–1175, Section 3).

## Main declarations

- `Dynamics.exists_twoBlock_lagrange_bound`: for any irrational Diophantine frequency $\alpha$,
  non-resonant phase $x$, and $\delta > 0$, for all large $m$ and all $y \in \mathbb{Z}$ with
  $m \le |y| \le m + 2$, there exist disjoint integer blocks $B_1, B_2$ around $0$ and $y$ with
  $|B_1 \cup B_2| = m + 1$ such that the cosine nodes
  $v(s) = \cos(2\pi(x + (s + \frac{m-1}{2})\alpha))$ are injective on $S = B_1 \cup B_2$ and every
  Lagrange basis polynomial satisfies $|L_{S,s}(\cos(2\pi\varphi))| \le e^{\delta m}$ uniformly in
  $\varphi \in \mathbb{R}$.
-/

public section

open Filter MeasureTheory Metric Set PaperLib.Dynamics

namespace Dynamics

/-! ### 1. Distance to the Nearest Integer and Truncated Log-Sine Kernel -/

private noncomputable def distInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

private lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _

private lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := abs_sub_round t

private lemma distInt_le_abs_sub (t : ℝ) (z : ℤ) : distInt t ≤ |t - (z : ℝ)| := round_le t z

private lemma distInt_neg (t : ℝ) : distInt (-t) = distInt t := by
  apply le_antisymm
  · refine (distInt_le_abs_sub (-t) (-(round t))).trans ?_
    rw [Int.cast_neg, show -t - -(round t : ℝ) = -(t - (round t : ℝ)) by ring, abs_neg]
    rfl
  · refine (distInt_le_abs_sub t (-(round (-t)))).trans ?_
    rw [Int.cast_neg, show t - -(round (-t) : ℝ) = -(-t - (round (-t) : ℝ)) by ring, abs_neg]
    rfl

private lemma distInt_sub_le (a b : ℝ) : distInt (a - b) ≤ distInt a + distInt b := by
  refine (distInt_le_abs_sub (a - b) (round a - round b)).trans ?_
  rw [Int.cast_sub, show a - b - ((round a : ℝ) - (round b : ℝ)) =
    (a - (round a : ℝ)) - (b - (round b : ℝ)) by ring]
  exact abs_sub _ _

private lemma two_mul_distInt_le_abs_sin_pi (t : ℝ) :
    2 * distInt t ≤ |Real.sin (Real.pi * t)| := by
  let u : ℝ := t - (round t : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hsin_eq : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * u)| := by
    have ht : Real.pi * t = Real.pi * u + (round t : ℝ) * Real.pi := by dsimp only [u]; ring
    rw [ht, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin_eq]
  change 2 * |u| ≤ |Real.sin (Real.pi * u)|
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hsin_nonneg ⊢
      exact abs_of_nonneg hsin_nonneg
    · rw [abs_of_nonpos hu] at hsin_nonneg ⊢
      have hneg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hsin_nonneg]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |u|) harg_le
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [hpi_pos.ne']
  linarith

private noncomputable def logSinCut (M t : ℝ) : ℝ :=
  Real.log (max |Real.sin (Real.pi * t)| (Real.exp (-M)))

private lemma continuous_logSinCut (M : ℝ) : Continuous (logSinCut M) := by
  unfold logSinCut
  refine Continuous.log ?_ fun t ↦ (lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _)).ne'
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.max continuous_const

private lemma periodic_logSinCut (M : ℝ) : Function.Periodic (logSinCut M) 1 := by
  intro t
  unfold logSinCut
  have hsin : |Real.sin (Real.pi * (t + 1))| = |Real.sin (Real.pi * t)| := by
    rw [mul_add, mul_one, Real.sin_add_pi, abs_neg]
  rw [hsin]

private lemma logSinCut_neg (M t : ℝ) : logSinCut M (-t) = logSinCut M t := by
  unfold logSinCut
  rw [mul_neg, Real.sin_neg, abs_neg]

private lemma logSinCut_nonpos {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : logSinCut M t ≤ 0 := by
  unfold logSinCut
  refine Real.log_nonpos (le_trans (Real.exp_pos (-M)).le (le_max_right _ _)) ?_
  exact max_le (Real.abs_sin_le_one _) (Real.exp_le_one_iff.mpr (by linarith))

private lemma neg_le_logSinCut (M t : ℝ) : -M ≤ logSinCut M t := by
  calc -M = Real.log (Real.exp (-M)) := (Real.log_exp (-M)).symm
    _ ≤ Real.log (max |Real.sin (Real.pi * t)| (Real.exp (-M))) :=
        Real.log_le_log (Real.exp_pos (-M)) (le_max_right _ _)

private lemma abs_sin_pi_le_exp_logSinCut (M t : ℝ) :
    |Real.sin (Real.pi * t)| ≤ Real.exp (logSinCut M t) := by
  unfold logSinCut
  rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _))]
  exact le_max_left _ _

private lemma log_abs_sin_pi_le_logSinCut (M t : ℝ) (hpos : 0 < |Real.sin (Real.pi * t)|) :
    Real.log |Real.sin (Real.pi * t)| ≤ logSinCut M t :=
  Real.log_le_log hpos (le_max_left _ _)

private lemma norm_cos_two_pi_sub (A B : ℝ) :
    ‖(Real.cos (2 * Real.pi * A) : ℂ) - (Real.cos (2 * Real.pi * B) : ℂ)‖ =
      2 * |Real.sin (Real.pi * (A + B))| * |Real.sin (Real.pi * (A - B))| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.cos_sub_cos]
  have h1 : (2 * Real.pi * A + 2 * Real.pi * B) / 2 = Real.pi * (A + B) := by ring
  have h2 : (2 * Real.pi * A - 2 * Real.pi * B) / 2 = Real.pi * (A - B) := by ring
  rw [h1, h2, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]

/-! ### 2. Separation Cardinality Bound and Dyadic Spike Sum -/

private lemma card_le_two_mul_div_of_separated {a : ℤ} {K : ℕ} {L : ℝ} {A : Finset ℤ}
    (hsub : A ⊆ Finset.Ico a (a + (K : ℤ))) (hL_pos : 0 < L) (hL_le : L ≤ (K : ℝ))
    (hsep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → L ≤ |(r₁ : ℝ) - (r₂ : ℝ)|) :
    (A.card : ℝ) ≤ 2 * (K : ℝ) / L := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · let e : Fin A.card ↪o ℤ := A.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin A.card, e i ∈ A := fun i ↦ A.orderEmbOfFin_mem rfl i
    have hstep : ∀ (i : ℕ) (hi : i < A.card),
        (i : ℝ) * L ≤ ((e ⟨i, hi⟩ : ℤ) : ℝ) - ((e ⟨0, hpos⟩ : ℤ) : ℝ) := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hi' : i < A.card := Nat.lt_of_succ_lt hi
        have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp [Fin.lt_def])
        have hne : e ⟨i + 1, hi⟩ ≠ e ⟨i, hi'⟩ := ne_of_gt hlt
        have hdiff_pos : (0 : ℝ) < ((e ⟨i + 1, hi⟩ : ℤ) : ℝ) - ((e ⟨i, hi'⟩ : ℤ) : ℝ) := by
          have : ((e ⟨i, hi'⟩ : ℤ) : ℝ) < ((e ⟨i + 1, hi⟩ : ℤ) : ℝ) := by exact_mod_cast hlt
          linarith
        have hgap : L ≤ ((e ⟨i + 1, hi⟩ : ℤ) : ℝ) - ((e ⟨i, hi'⟩ : ℤ) : ℝ) := by
          have hs := hsep _ (he_mem ⟨i + 1, hi⟩) _ (he_mem ⟨i, hi'⟩) hne
          rwa [abs_of_pos hdiff_pos] at hs
        have hprev := ih hi'
        push_cast
        linarith
    have hlast := hstep (A.card - 1) (Nat.sub_lt hpos zero_lt_one)
    have hmem_last := Finset.mem_Ico.mp (hsub (he_mem ⟨A.card - 1, Nat.sub_lt hpos zero_lt_one⟩))
    have hmem_zero := Finset.mem_Ico.mp (hsub (he_mem ⟨0, hpos⟩))
    have hspan : ((e ⟨A.card - 1, Nat.sub_lt hpos zero_lt_one⟩ : ℤ) : ℝ) -
        ((e ⟨0, hpos⟩ : ℤ) : ℝ) ≤ (K : ℝ) := by
      have h1 : ((e ⟨A.card - 1, Nat.sub_lt hpos zero_lt_one⟩ : ℤ) : ℝ) ≤ (a : ℝ) + (K : ℝ) := by
        exact_mod_cast hmem_last.2.le
      have h2 : (a : ℝ) ≤ ((e ⟨0, hpos⟩ : ℤ) : ℝ) := by exact_mod_cast hmem_zero.1
      linarith
    have hcard_cast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      have h1 : 1 ≤ A.card := hpos
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hcard_cast] at hlast
    rw [le_div_iff₀ hL_pos]
    linarith

private lemma sum_succ_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (H : ℕ) :
    ∑ h ∈ Finset.range (H + 1), ((h : ℝ) + 1) * q ^ h ≤ (1 - q) ^ (-2 : ℤ) := by
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq_sq : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1mq_pos
  have hid : (1 - q) ^ 2 * (∑ h ∈ Finset.range (H + 1), ((h : ℝ) + 1) * q ^ h) =
      1 - ((H : ℝ) + 2) * q ^ (H + 1) + ((H : ℝ) + 1) * q ^ (H + 2) := by
    induction H with
    | zero => simp; ring
    | succ H ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle1 : (1 - q) ^ 2 * (∑ h ∈ Finset.range (H + 1), ((h : ℝ) + 1) * q ^ h) ≤ 1 := by
    rw [hid]
    have hpow_nonneg : 0 ≤ q ^ (H + 1) := pow_nonneg hq0 _
    have hrem : ((H : ℝ) + 2) * q ^ (H + 1) - ((H : ℝ) + 1) * q ^ (H + 2) =
        q ^ (H + 1) * ((1 - q) * ((H : ℝ) + 1) + 1) := by ring
    have hrem_nonneg : 0 ≤ ((H : ℝ) + 2) * q ^ (H + 1) - ((H : ℝ) + 1) * q ^ (H + 2) := by
      rw [hrem]; positivity
    linarith
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_eq_one_div,
    le_div_iff₀ h1mq_sq]
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ x ∈ t i ∪ s.biUnion t, f x ≤
        ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private lemma dyadic_spike_sum_bound {α c τ M β σ : ℝ} {a : ℤ} {K : ℕ} {S' : Finset ℤ} {r₀ : ℤ}
    (hc : 0 < c) (hτ : 1 ≤ τ)
    (hdio : ∀ q : ℤ, q ≠ 0 → c * |(q : ℝ)| ^ (-τ) ≤ distInt ((q : ℝ) * α))
    (hK : 1 ≤ K) (hsub : S' ⊆ Finset.Ico a (a + (K : ℤ)))
    (hr₀ : r₀ ∈ S') (hσ : σ = α ∨ σ = -α)
    (hmin : ∀ r ∈ S', distInt (β + (r₀ : ℝ) * σ) ≤ distInt (β + (r : ℝ) * σ)) :
    ∑ r ∈ S'.erase r₀,
      (logSinCut M (β + (r : ℝ) * σ) - Real.log |Real.sin (Real.pi * (β + (r : ℝ) * σ))|) ≤
      2 * (K : ℝ) * c ^ (-(1 / τ)) * Real.log 2 *
        (1 - (2 : ℝ) ^ (-(1 / τ))) ^ (-2 : ℤ) * Real.exp (-M / τ) := by
  have hτ_pos : 0 < τ := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let d : ℤ → ℝ := fun r ↦ distInt (β + (r : ℝ) * σ)
  let term : ℤ → ℝ := fun r ↦
    logSinCut M (β + (r : ℝ) * σ) - Real.log |Real.sin (Real.pi * (β + (r : ℝ) * σ))|
  have hdist_diff : ∀ r₁ r₂ : ℤ, r₁ ≠ r₂ →
      c * |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) ≤ d r₁ + d r₂ := by
    intro r₁ r₂ hne
    have hq_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hq_cast : ((r₁ - r₂ : ℤ) : ℝ) = (r₁ : ℝ) - (r₂ : ℝ) := by push_cast; ring
    have h1 : c * |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) ≤ distInt (((r₁ - r₂ : ℤ) : ℝ) * α) := by
      rw [← hq_cast]; exact hdio (r₁ - r₂) hq_ne
    have h2 : distInt (((r₁ - r₂ : ℤ) : ℝ) * α) =
        distInt ((β + (r₁ : ℝ) * σ) - (β + (r₂ : ℝ) * σ)) := by
      rcases hσ with rfl | rfl
      · congr 1; push_cast; ring
      · rw [← distInt_neg]; congr 1; push_cast; ring
    rw [h2] at h1
    exact h1.trans (distInt_sub_le _ _)
  have hd_lower : ∀ r ∈ S'.erase r₀, (c / 2) * (K : ℝ) ^ (-τ) < d r := by
    intro r hr
    have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
    have hrS : r ∈ S' := Finset.mem_of_mem_erase hr
    have h1 := hdist_diff r r₀ hne
    have h2 : d r₀ ≤ d r := hmin r hrS
    have hr_ico := Finset.mem_Ico.mp (hsub hrS)
    have hr₀_ico := Finset.mem_Ico.mp (hsub hr₀)
    have habs_lt : |(r : ℝ) - (r₀ : ℝ)| < (K : ℝ) := by
      rw [abs_lt]
      have hlo : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ico.1
      have hhi : (r : ℝ) < (a : ℝ) + (K : ℝ) := by exact_mod_cast hr_ico.2
      have hlo0 : (a : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_ico.1
      have hhi0 : (r₀ : ℝ) < (a : ℝ) + (K : ℝ) := by exact_mod_cast hr₀_ico.2
      constructor <;> linarith
    have habs_pos : 0 < |(r : ℝ) - (r₀ : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hpow_lt : (K : ℝ) ^ (-τ) < |(r : ℝ) - (r₀ : ℝ)| ^ (-τ) := by
      rw [Real.rpow_neg hK_pos.le, Real.rpow_neg habs_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos habs_pos τ)
        (Real.rpow_lt_rpow habs_pos.le habs_lt hτ_pos)
    have hmul : c * (K : ℝ) ^ (-τ) < c * |(r : ℝ) - (r₀ : ℝ)| ^ (-τ) :=
      mul_lt_mul_of_pos_left hpow_lt hc
    linarith
  have hterm_nonneg : ∀ r ∈ S'.erase r₀, 0 ≤ term r := by
    intro r hr
    have hd_pos : 0 < d r := lt_trans (by positivity) (hd_lower r hr)
    have hsin_pos : 0 < |Real.sin (Real.pi * (β + (r : ℝ) * σ))| :=
      lt_of_lt_of_le (by linarith) (two_mul_distInt_le_abs_sin_pi _)
    have hle := log_abs_sin_pi_le_logSinCut M _ hsin_pos
    dsimp only [term]; linarith
  let u : ℝ := (1 / 2 : ℝ) * Real.exp (-M)
  have hu_pos : 0 < u := by positivity
  let B : Finset ℤ := (S'.erase r₀).filter fun r ↦ d r < u
  have hsum_eq_B : ∑ r ∈ S'.erase r₀, term r = ∑ r ∈ B, term r := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrB ↦ ?_
    have hge : u ≤ d r := by
      simp only [B, Finset.mem_filter, hr, true_and, not_lt] at hrB
      exact hrB
    have hsin_ge : Real.exp (-M) ≤ |Real.sin (Real.pi * (β + (r : ℝ) * σ))| := by
      have h2 := two_mul_distInt_le_abs_sin_pi (β + (r : ℝ) * σ)
      dsimp only [d, u] at hge ⊢; linarith
    dsimp only [term, logSinCut]
    rw [max_eq_left hsin_ge, sub_self]
  obtain ⟨H, hH⟩ := exists_nat_gt (u / ((c / 2) * (K : ℝ) ^ (-τ)))
  have hH_bound : (1 / 2 : ℝ) ^ (H + 1) * u < (c / 2) * (K : ℝ) ^ (-τ) := by
    have hden_pos : 0 < (c / 2) * (K : ℝ) ^ (-τ) := by positivity
    have h2pow : (H : ℝ) < (2 : ℝ) ^ (H + 1) := by
      have hnat : H + 1 < 2 ^ (H + 1) := Nat.lt_two_pow_self
      have hreal : ((H + 1 : ℕ) : ℝ) < ((2 ^ (H + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal; linarith
    have hgt : u / ((c / 2) * (K : ℝ) ^ (-τ)) < (2 : ℝ) ^ (H + 1) := lt_trans hH h2pow
    rw [div_lt_iff₀ hden_pos] at hgt
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (H + 1) := by positivity
    rw [one_div, inv_pow, inv_mul_eq_div, div_lt_iff₀ hpow_pos]
    linarith
  have hex_bin : ∀ (N : ℕ) (x : ℝ), (1 / 2 : ℝ) ^ (N + 1) * u ≤ x → x < u →
      ∃ h ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (h + 1) * u ≤ x ∧ x < (1 / 2 : ℝ) ^ h * u := by
    intro N; induction N with
    | zero => intro x hlo hhi; exact ⟨0, by simp, hlo, by simpa using hhi⟩
    | succ N ih =>
      intro x hlo hhi
      by_cases hmid : x < (1 / 2 : ℝ) ^ (N + 1) * u
      · exact ⟨N + 1, by simp, hlo, hmid⟩
      · obtain ⟨h, hh, h1, h2⟩ := ih x (not_lt.mp hmid) hhi
        exact ⟨h, Finset.mem_range.mpr (by have := Finset.mem_range.mp hh; omega), h1, h2⟩
  let A : ℕ → Finset ℤ := fun h ↦
    (S'.erase r₀).filter fun r ↦ (1 / 2 : ℝ) ^ (h + 1) * u ≤ d r ∧ d r < (1 / 2 : ℝ) ^ h * u
  have hB_sub : B ⊆ (Finset.range (H + 1)).biUnion A := by
    intro r hr
    simp only [B, Finset.mem_filter] at hr
    obtain ⟨h, hh, h1, h2⟩ := hex_bin H (d r) (le_of_lt (lt_trans hH_bound (hd_lower r hr.1))) hr.2
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hr.1, h1, h2⟩⟩
  have hterm_bin : ∀ (h : ℕ) (r : ℤ), r ∈ A h → term r ≤ ((h : ℝ) + 1) * Real.log 2 := by
    intro h r hr
    simp only [A, Finset.mem_filter] at hr
    have hd_pos : 0 < d r := lt_of_lt_of_le (by positivity) hr.2.1
    have hsin_ge : 2 * d r ≤ |Real.sin (Real.pi * (β + (r : ℝ) * σ))| :=
      two_mul_distInt_le_abs_sin_pi _
    have hsin_pos : 0 < |Real.sin (Real.pi * (β + (r : ℝ) * σ))| := by linarith
    by_cases hcut : Real.exp (-M) ≤ |Real.sin (Real.pi * (β + (r : ℝ) * σ))|
    · have h0 : term r = 0 := by dsimp only [term, logSinCut]; rw [max_eq_left hcut, sub_self]
      rw [h0]; exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    · have hmax : max |Real.sin (Real.pi * (β + (r : ℝ) * σ))| (Real.exp (-M)) = Real.exp (-M) :=
        max_eq_right (le_of_not_ge hcut)
      have hlog_eq : term r = Real.log (u / d r) + Real.log (2 * d r /
          |Real.sin (Real.pi * (β + (r : ℝ) * σ))|) := by
        dsimp only [term, logSinCut]
        rw [hmax, Real.log_exp, ← Real.log_mul (by positivity) (by positivity)]
        have hsimp : u / d r * (2 * d r / |Real.sin (Real.pi * (β + (r : ℝ) * σ))|) =
            Real.exp (-M) / |Real.sin (Real.pi * (β + (r : ℝ) * σ))| := by
          dsimp only [u]; field_simp [hd_pos.ne', hsin_pos.ne']
        rw [hsimp, Real.log_div (Real.exp_pos (-M)).ne' hsin_pos.ne', Real.log_exp]
      have hsecond_nonpos : Real.log (2 * d r / |Real.sin (Real.pi * (β + (r : ℝ) * σ))|) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hsin_pos).mpr hsin_ge)
      have hfirst : Real.log (u / d r) ≤ ((h : ℝ) + 1) * Real.log 2 := by
        have hratio : u / d r ≤ (2 : ℝ) ^ (h + 1) := by
          rw [div_le_iff₀ hd_pos]
          have hlo := hr.2.1
          have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (2 : ℝ) ^ (h + 1))
          have hcancel : (2 : ℝ) ^ (h + 1) * ((1 / 2 : ℝ) ^ (h + 1) * u) = u := by
            rw [← mul_assoc, ← mul_pow]; norm_num
          linarith
        calc Real.log (u / d r) ≤ Real.log ((2 : ℝ) ^ (h + 1)) :=
              Real.log_le_log (by positivity) hratio
          _ = ((h : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      linarith
  have hcard_bin : ∀ h : ℕ, ((A h).card : ℝ) ≤
      2 * (K : ℝ) * c ^ (-(1 / τ)) * ((2 : ℝ) ^ (-(1 / τ))) ^ h * Real.exp (-M / τ) := by
    intro h
    by_cases hempty : (A h).Nonempty
    · obtain ⟨r_wit, hr_wit⟩ := hempty
      simp only [A, Finset.mem_filter] at hr_wit
      let Lh : ℝ := (c * (2 : ℝ) ^ h * Real.exp M) ^ (1 / τ)
      have hLh_pos : 0 < Lh := by positivity
      have hLh_le : Lh ≤ (K : ℝ) := by
        have hlo := hd_lower r_wit hr_wit.1
        have hhi := hr_wit.2.2
        have hlt : (c / 2) * (K : ℝ) ^ (-τ) < (1 / 2 : ℝ) ^ h * ((1 / 2 : ℝ) * Real.exp (-M)) :=
          lt_trans hlo hhi
        have hpow_gt : c * (2 : ℝ) ^ h * Real.exp M < (K : ℝ) ^ τ := by
          have h1 : c * (K : ℝ) ^ (-τ) < (1 / 2 : ℝ) ^ h * Real.exp (-M) := by linarith
          have hmul := mul_lt_mul_of_pos_right h1
            (by positivity : 0 < (2 : ℝ) ^ h * Real.exp M * (K : ℝ) ^ τ)
          have hlhs : c * (K : ℝ) ^ (-τ) * ((2 : ℝ) ^ h * Real.exp M * (K : ℝ) ^ τ) =
              c * (2 : ℝ) ^ h * Real.exp M := by
            have hKinv : (K : ℝ) ^ (-τ) * (K : ℝ) ^ τ = 1 := by
              rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
            calc c * (K : ℝ) ^ (-τ) * ((2 : ℝ) ^ h * Real.exp M * (K : ℝ) ^ τ)
                = c * (2 : ℝ) ^ h * Real.exp M * ((K : ℝ) ^ (-τ) * (K : ℝ) ^ τ) := by ring
              _ = c * (2 : ℝ) ^ h * Real.exp M := by rw [hKinv, mul_one]
          have hrhs : (1 / 2 : ℝ) ^ h * Real.exp (-M) * ((2 : ℝ) ^ h * Real.exp M * (K : ℝ) ^ τ) =
              (K : ℝ) ^ τ := by
            have h2c : (1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h = 1 := by rw [← mul_pow]; norm_num
            have hexpc : Real.exp (-M) * Real.exp M = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc (1 / 2 : ℝ) ^ h * Real.exp (-M) * ((2 : ℝ) ^ h * Real.exp M * (K : ℝ) ^ τ)
                = ((1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h) * (Real.exp (-M) * Real.exp M) * (K : ℝ) ^ τ := by
                    ring
              _ = (K : ℝ) ^ τ := by rw [h2c, hexpc, one_mul, one_mul]
          linarith
        have hle_rpow := Real.rpow_le_rpow (by positivity) hpow_gt.le (by positivity : 0 ≤ 1 / τ)
        have hK_eq : ((K : ℝ) ^ τ) ^ (1 / τ) = (K : ℝ) := by
          rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hτ_pos.ne', Real.rpow_one]
        rwa [hK_eq] at hle_rpow
      have hsep : ∀ r₁ ∈ A h, ∀ r₂ ∈ A h, r₁ ≠ r₂ → Lh ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by
        intro r₁ hr₁ r₂ hr₂ hne
        simp only [A, Finset.mem_filter] at hr₁ hr₂
        have h1 := hdist_diff r₁ r₂ hne
        have hsum_lt : d r₁ + d r₂ < (1 / 2 : ℝ) ^ h * Real.exp (-M) := by
          have := hr₁.2.2; have := hr₂.2.2; dsimp only [u] at *; linarith
        have hlt : c * |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) < (1 / 2 : ℝ) ^ h * Real.exp (-M) :=
          lt_of_le_of_lt h1 hsum_lt
        have habs_pos : 0 < |(r₁ : ℝ) - (r₂ : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
        have hpow_gt : c * (2 : ℝ) ^ h * Real.exp M < |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ := by
          have hmul := mul_lt_mul_of_pos_right hlt
            (by positivity : 0 < (2 : ℝ) ^ h * Real.exp M * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ)
          have hlhs : c * |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) *
              ((2 : ℝ) ^ h * Real.exp M * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ) =
              c * (2 : ℝ) ^ h * Real.exp M := by
            have hinv : |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ = 1 := by
              rw [← Real.rpow_add habs_pos, neg_add_cancel, Real.rpow_zero]
            calc c * |(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) *
                  ((2 : ℝ) ^ h * Real.exp M * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ)
                = c * (2 : ℝ) ^ h * Real.exp M *
                    (|(r₁ : ℝ) - (r₂ : ℝ)| ^ (-τ) * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ) := by ring
              _ = c * (2 : ℝ) ^ h * Real.exp M := by rw [hinv, mul_one]
          have hrhs : (1 / 2 : ℝ) ^ h * Real.exp (-M) *
              ((2 : ℝ) ^ h * Real.exp M * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ) =
              |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ := by
            have h2c : (1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h = 1 := by rw [← mul_pow]; norm_num
            have hexpc : Real.exp (-M) * Real.exp M = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc (1 / 2 : ℝ) ^ h * Real.exp (-M) *
                  ((2 : ℝ) ^ h * Real.exp M * |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ)
                = ((1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h) * (Real.exp (-M) * Real.exp M) *
                    |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ := by ring
              _ = |(r₁ : ℝ) - (r₂ : ℝ)| ^ τ := by rw [h2c, hexpc, one_mul, one_mul]
          linarith
        have hle_rpow := Real.rpow_le_rpow (by positivity) hpow_gt.le (by positivity : 0 ≤ 1 / τ)
        have habs_eq : (|(r₁ : ℝ) - (r₂ : ℝ)| ^ τ) ^ (1 / τ) = |(r₁ : ℝ) - (r₂ : ℝ)| := by
          rw [← Real.rpow_mul habs_pos.le, mul_one_div_cancel hτ_pos.ne', Real.rpow_one]
        rwa [habs_eq] at hle_rpow
      have hA_sub : A h ⊆ Finset.Ico a (a + (K : ℤ)) :=
        (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hsub)
      have hcard := card_le_two_mul_div_of_separated hA_sub hLh_pos hLh_le hsep
      have hLh_eq : 2 * (K : ℝ) / Lh =
          2 * (K : ℝ) * c ^ (-(1 / τ)) * ((2 : ℝ) ^ (-(1 / τ))) ^ h * Real.exp (-M / τ) := by
        dsimp only [Lh]
        rw [Real.mul_rpow (by positivity) (Real.exp_pos M).le,
          Real.mul_rpow hc.le (by positivity)]
        rw [div_eq_mul_inv, mul_inv, mul_inv]
        rw [← Real.rpow_neg hc.le, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h)]
        have h2_eq : ((2 : ℝ) ^ h) ^ (-(1 / τ)) = ((2 : ℝ) ^ (-(1 / τ))) ^ h := by
          rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / τ))) h, ← Real.rpow_mul zero_le_two, mul_comm]
        have hexp_eq : ((Real.exp M) ^ (1 / τ))⁻¹ = Real.exp (-M / τ) := by
          rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
        rw [h2_eq, hexp_eq]; ring
      rwa [hLh_eq] at hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  let q : ℝ := (2 : ℝ) ^ (-(1 / τ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_lt_zero]; positivity)
  have hterm_nonneg_all : ∀ r : ℤ, 0 ≤ if r ∈ S'.erase r₀ then term r else 0 := fun r ↦ by
    by_cases hr : r ∈ S'.erase r₀
    · simp only [hr, ↓reduceIte]; exact hterm_nonneg r hr
    · simp only [hr, ↓reduceIte, le_rfl]
  calc ∑ r ∈ S'.erase r₀, term r
      = ∑ r ∈ B, term r := hsum_eq_B
    _ = ∑ r ∈ B, (if r ∈ S'.erase r₀ then term r else 0) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr' : r ∈ S'.erase r₀ := (Finset.mem_filter.mp hr).1
          simp only [hr', ↓reduceIte]
    _ ≤ ∑ r ∈ (Finset.range (H + 1)).biUnion A, (if r ∈ S'.erase r₀ then term r else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun r _ _ ↦ hterm_nonneg_all r
    _ ≤ ∑ h ∈ Finset.range (H + 1), ∑ r ∈ A h, (if r ∈ S'.erase r₀ then term r else 0) :=
        sum_biUnion_le_of_nonneg _ _ hterm_nonneg_all
    _ = ∑ h ∈ Finset.range (H + 1), ∑ r ∈ A h, term r :=
        Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r hr ↦ by
          have hr' : r ∈ S'.erase r₀ := (Finset.mem_filter.mp hr).1
          simp only [hr', ↓reduceIte]
    _ ≤ ∑ h ∈ Finset.range (H + 1), ((A h).card : ℝ) * (((h : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        calc ∑ r ∈ A h, term r
            ≤ ∑ _r ∈ A h, (((h : ℝ) + 1) * Real.log 2) :=
              Finset.sum_le_sum fun r hr ↦ hterm_bin h r hr
          _ = ((A h).card : ℝ) * (((h : ℝ) + 1) * Real.log 2) := by simp
    _ ≤ ∑ h ∈ Finset.range (H + 1),
          (2 * (K : ℝ) * c ^ (-(1 / τ)) * q ^ h * Real.exp (-M / τ)) *
            (((h : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hcard_bin h)
          (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    _ = (2 * (K : ℝ) * c ^ (-(1 / τ)) * Real.log 2 * Real.exp (-M / τ)) *
          ∑ h ∈ Finset.range (H + 1), ((h : ℝ) + 1) * q ^ h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ by ring
    _ ≤ (2 * (K : ℝ) * c ^ (-(1 / τ)) * Real.log 2 * Real.exp (-M / τ)) *
          (1 - q) ^ (-2 : ℤ) := by
        refine mul_le_mul_of_nonneg_left (sum_succ_mul_pow_le hq0 hq1 H) ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
    _ = 2 * (K : ℝ) * c ^ (-(1 / τ)) * Real.log 2 *
          (1 - (2 : ℝ) ^ (-(1 / τ))) ^ (-2 : ℤ) * Real.exp (-M / τ) := by
        dsimp only [q]; ring

/-! ### 3. Weyl Averaging, Worst-Point Bounds, and Two-Block Lagrange Estimate -/

private lemma sum_Ico_logSinCut_bounds {α M ε : ℝ} {N₀ : ℕ}
    (hweyl : ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
      |(∑ r ∈ Finset.range N, logSinCut M (t + (r : ℝ) * α)) / (N : ℝ) -
        ∫ s in (0 : ℝ)..1, logSinCut M s| < ε)
    {a : ℤ} {K : ℕ} (hK : N₀ ≤ K) (hK_pos : 1 ≤ K) (β σ : ℝ) (hσ : σ = α ∨ σ = -α) :
    (K : ℝ) * ((∫ s in (0 : ℝ)..1, logSinCut M s) - ε) ≤
        ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (β + (r : ℝ) * σ) ∧
      ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (β + (r : ℝ) * σ) ≤
        (K : ℝ) * ((∫ s in (0 : ℝ)..1, logSinCut M s) + ε) := by
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hsum_pos : ∀ t : ℝ,
      ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (t + (r : ℝ) * α) =
        ∑ k ∈ Finset.range K, logSinCut M ((t + (a : ℝ) * α) + (k : ℝ) * α) := fun t ↦ by
    symm
    refine Finset.sum_bij (fun k _ ↦ a + (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      refine ⟨(r - a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; congr 1; push_cast; ring
  have hcore : ∀ t : ℝ,
      (K : ℝ) * ((∫ s in (0 : ℝ)..1, logSinCut M s) - ε) ≤
          ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (t + (r : ℝ) * α) ∧
        ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (t + (r : ℝ) * α) ≤
          (K : ℝ) * ((∫ s in (0 : ℝ)..1, logSinCut M s) + ε) := fun t ↦ by
    rw [hsum_pos t]
    have hw := hweyl K hK (t + (a : ℝ) * α)
    rw [abs_lt] at hw
    have h1 := (lt_div_iff₀ hK_rpos).mp (by linarith [hw.1] :
      (∫ s in (0 : ℝ)..1, logSinCut M s) - ε <
        (∑ k ∈ Finset.range K, logSinCut M ((t + (a : ℝ) * α) + (k : ℝ) * α)) / (K : ℝ))
    have h2 := (div_lt_iff₀ hK_rpos).mp (by linarith [hw.2] :
      (∑ k ∈ Finset.range K, logSinCut M ((t + (a : ℝ) * α) + (k : ℝ) * α)) / (K : ℝ) <
        (∫ s in (0 : ℝ)..1, logSinCut M s) + ε)
    exact ⟨by linarith, by linarith⟩
  rcases hσ with rfl | rfl
  · exact hcore β
  · have heq : ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M (β + (r : ℝ) * (-α)) =
        ∑ r ∈ Finset.Ico a (a + (K : ℤ)), logSinCut M ((-β) + (r : ℝ) * α) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [← logSinCut_neg]; congr 1; ring
    rw [heq]
    exact hcore (-β)

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx.le).symm
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma worst_point_log_bound {M c τ B t : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 < B)
    (hsin_ge : 2 * c * B ^ (-τ) ≤ |Real.sin (Real.pi * t)|) :
    logSinCut M t - Real.log |Real.sin (Real.pi * t)| ≤ |Real.log (2 * c)| + τ * Real.log B := by
  have hlog_prod : Real.log (2 * c * B ^ (-τ)) = Real.log (2 * c) - τ * Real.log B := by
    rw [Real.log_mul (by positivity : (2 * c : ℝ) ≠ 0) (by positivity),
      Real.log_rpow hB]; ring
  have hlog_ge : Real.log (2 * c) - τ * Real.log B ≤ Real.log |Real.sin (Real.pi * t)| := by
    rw [← hlog_prod]
    exact Real.log_le_log (by positivity) hsin_ge
  have hnp := logSinCut_nonpos hM t
  have habs : -Real.log (2 * c) ≤ |Real.log (2 * c)| := neg_le_abs _
  linarith

private lemma spike_block_sum_bound {α x c₁ τ₁ c₂ τ₂ M : ℝ} {m : ℕ}
    (hc₁ : 0 < c₁) (hτ₁ : 1 ≤ τ₁) (hc₂ : 0 < c₂) (hτ₂ : 1 ≤ τ₂) (hM : 0 ≤ M) (hm100 : 100 ≤ m)
    (hdio : ∀ q : ℤ, q ≠ 0 → c₁ * |(q : ℝ)| ^ (-τ₁) ≤ distInt ((q : ℝ) * α))
    (hnr : ∀ k : ℤ, c₂ * (1 + |(k : ℝ)|) ^ (-τ₂) ≤ distInt (2 * x + (k : ℝ) * α))
    {a : ℤ} {K : ℕ} {S' : Finset ℤ} {s : ℤ}
    (hK : 1 ≤ K) (hS'_ico : S' ⊆ Finset.Ico a (a + (K : ℤ))) (hS'_ne : S'.Nonempty)
    (hs_not_mem : s ∉ S')
    (hs_abs : |(s : ℝ)| ≤ 2 * (m : ℝ) + 2)
    (hS'_abs : ∀ r ∈ S', |(r : ℝ)| ≤ 2 * (m : ℝ) + 2) :
    let θ : ℤ → ℝ := fun r ↦ x + ((r : ℝ) + ((m : ℝ) - 1) / 2) * α
    let Csp : ℝ := 2 * c₁ ^ (-(1 / τ₁)) * Real.log 2 * (1 - (2 : ℝ) ^ (-(1 / τ₁))) ^ (-2 : ℤ)
    (∑ r ∈ S', (logSinCut M (θ s + θ r) - Real.log |Real.sin (Real.pi * (θ s + θ r))|)) ≤
        |Real.log (2 * c₂)| + τ₂ * Real.log (1 + 7 * (m : ℝ)) +
          Csp * (K : ℝ) * Real.exp (-M / τ₁) ∧
    (∑ r ∈ S', (logSinCut M (θ s - θ r) - Real.log |Real.sin (Real.pi * (θ s - θ r))|)) ≤
        |Real.log (2 * c₁)| + τ₁ * Real.log (1 + 7 * (m : ℝ)) +
          Csp * (K : ℝ) * Real.exp (-M / τ₁) := by
  intro θ Csp
  have hτ₁_pos : 0 < τ₁ := by linarith
  have hτ₂_pos : 0 < τ₂ := by linarith
  have hm_r : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm100
  have hθ_add : ∀ r : ℤ, θ s + θ r = 2 * x + ((s + r + (m : ℤ) - 1 : ℤ) : ℝ) * α := fun r ↦ by
    dsimp only [θ]; push_cast; ring
  have hθ_sub : ∀ r : ℤ, θ s - θ r = ((s - r : ℤ) : ℝ) * α := fun r ↦ by
    dsimp only [θ]; push_cast; ring
  constructor
  · let β : ℝ := θ s + x + ((m : ℝ) - 1) / 2 * α
    have harg : ∀ r : ℤ, θ s + θ r = β + (r : ℝ) * α := fun r ↦ by dsimp only [β, θ]; ring
    obtain ⟨r₀, hr₀, hmin⟩ := S'.exists_min_image (fun r ↦ distInt (β + (r : ℝ) * α)) hS'_ne
    rw [← Finset.add_sum_erase _ _ hr₀]
    have hworst : logSinCut M (θ s + θ r₀) - Real.log |Real.sin (Real.pi * (θ s + θ r₀))| ≤
        |Real.log (2 * c₂)| + τ₂ * Real.log (1 + 7 * (m : ℝ)) := by
      let k : ℤ := s + r₀ + (m : ℤ) - 1
      have hr₀_abs := hS'_abs r₀ hr₀
      have hk_le : 1 + |(k : ℝ)| ≤ 1 + 7 * (m : ℝ) := by
        have hk_cast : (k : ℝ) = (s : ℝ) + (r₀ : ℝ) + (m : ℝ) - 1 := by
          dsimp only [k]; push_cast; ring
        rw [hk_cast]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h1 : |(s : ℝ) + (r₀ : ℝ) + (m : ℝ) - 1| ≤ |(s : ℝ) + (r₀ : ℝ) + (m : ℝ)| + 1 := by
          simpa using abs_sub ((s : ℝ) + (r₀ : ℝ) + (m : ℝ)) 1
        have h2 : |(s : ℝ) + (r₀ : ℝ) + (m : ℝ)| ≤ |(s : ℝ) + (r₀ : ℝ)| + (m : ℝ) := by
          simpa [abs_of_nonneg hm0] using abs_add_le ((s : ℝ) + (r₀ : ℝ)) (m : ℝ)
        have h3 := abs_add_le (s : ℝ) (r₀ : ℝ)
        linarith
      have hpow_le : (1 + 7 * (m : ℝ)) ^ (-τ₂) ≤ (1 + |(k : ℝ)|) ^ (-τ₂) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hk_le hτ₂_pos.le)
      have hsin_ge : 2 * c₂ * (1 + 7 * (m : ℝ)) ^ (-τ₂) ≤ |Real.sin (Real.pi * (θ s + θ r₀))| := by
        have h1 := two_mul_distInt_le_abs_sin_pi (θ s + θ r₀)
        have h2 : c₂ * (1 + |(k : ℝ)|) ^ (-τ₂) ≤ distInt (θ s + θ r₀) := by
          rw [hθ_add]; exact hnr k
        have h3 : 2 * c₂ * (1 + 7 * (m : ℝ)) ^ (-τ₂) ≤ 2 * (c₂ * (1 + |(k : ℝ)|) ^ (-τ₂)) := by
          nlinarith
        linarith
      exact worst_point_log_bound hM hc₂ (by positivity) hsin_ge
    have hrest := dyadic_spike_sum_bound (M := M) hc₁ hτ₁ hdio hK hS'_ico hr₀ (Or.inl rfl) hmin
    have hrew : ∑ r ∈ S'.erase r₀,
        (logSinCut M (θ s + θ r) - Real.log |Real.sin (Real.pi * (θ s + θ r))|) =
        ∑ r ∈ S'.erase r₀,
        (logSinCut M (β + (r : ℝ) * α) - Real.log |Real.sin (Real.pi * (β + (r : ℝ) * α))|) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [harg r]
    rw [hrew]
    have hCsp_eq : 2 * (K : ℝ) * c₁ ^ (-(1 / τ₁)) * Real.log 2 *
        (1 - (2 : ℝ) ^ (-(1 / τ₁))) ^ (-2 : ℤ) * Real.exp (-M / τ₁) =
        Csp * (K : ℝ) * Real.exp (-M / τ₁) := by dsimp only [Csp]; ring
    linarith
  · let β : ℝ := θ s - x - ((m : ℝ) - 1) / 2 * α
    have harg : ∀ r : ℤ, θ s - θ r = β + (r : ℝ) * (-α) := fun r ↦ by dsimp only [β, θ]; ring
    obtain ⟨r₀, hr₀, hmin⟩ := S'.exists_min_image (fun r ↦ distInt (β + (r : ℝ) * (-α))) hS'_ne
    rw [← Finset.add_sum_erase _ _ hr₀]
    have hworst : logSinCut M (θ s - θ r₀) - Real.log |Real.sin (Real.pi * (θ s - θ r₀))| ≤
        |Real.log (2 * c₁)| + τ₁ * Real.log (1 + 7 * (m : ℝ)) := by
      have hne : s ≠ r₀ := fun heq ↦ hs_not_mem (heq ▸ hr₀)
      have hq : s - r₀ ≠ 0 := sub_ne_zero.mpr hne
      have hr₀_abs := hS'_abs r₀ hr₀
      have hq_pos : 0 < |((s - r₀ : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
      have hq_le : |((s - r₀ : ℤ) : ℝ)| ≤ 1 + 7 * (m : ℝ) := by
        have h1 : |((s - r₀ : ℤ) : ℝ)| ≤ |(s : ℝ)| + |(r₀ : ℝ)| := by push_cast; exact abs_sub _ _
        linarith
      have hpow_le : (1 + 7 * (m : ℝ)) ^ (-τ₁) ≤ |((s - r₀ : ℤ) : ℝ)| ^ (-τ₁) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hq_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hq_pos.le hq_le hτ₁_pos.le)
      have hsin_ge : 2 * c₁ * (1 + 7 * (m : ℝ)) ^ (-τ₁) ≤ |Real.sin (Real.pi * (θ s - θ r₀))| := by
        have h1 := two_mul_distInt_le_abs_sin_pi (θ s - θ r₀)
        have h2 : c₁ * |((s - r₀ : ℤ) : ℝ)| ^ (-τ₁) ≤ distInt (θ s - θ r₀) := by
          rw [hθ_sub]; exact hdio (s - r₀) hq
        have h3 : 2 * c₁ * (1 + 7 * (m : ℝ)) ^ (-τ₁) ≤ 2 * (c₁ * |((s - r₀ : ℤ) : ℝ)| ^ (-τ₁)) := by
          nlinarith
        linarith
      exact worst_point_log_bound hM hc₁ (by positivity) hsin_ge
    have hrest := dyadic_spike_sum_bound (M := M) hc₁ hτ₁ hdio hK hS'_ico hr₀ (Or.inr rfl) hmin
    have hrew : ∑ r ∈ S'.erase r₀,
        (logSinCut M (θ s - θ r) - Real.log |Real.sin (Real.pi * (θ s - θ r))|) =
        ∑ r ∈ S'.erase r₀,
        (logSinCut M (β + (r : ℝ) * (-α)) -
          Real.log |Real.sin (Real.pi * (β + (r : ℝ) * (-α)))|) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [harg r]
    rw [hrew]
    have hCsp_eq : 2 * (K : ℝ) * c₁ ^ (-(1 / τ₁)) * Real.log 2 *
        (1 - (2 : ℝ) ^ (-(1 / τ₁))) ^ (-2 : ℤ) * Real.exp (-M / τ₁) =
        Csp * (K : ℝ) * Real.exp (-M / τ₁) := by dsimp only [Csp]; ring
    linarith

private lemma lagrange_tail_le_delta {δ Cconst Clog : ℝ} {N₁ N₂ m : ℕ}
    (hδ : 0 < δ) (hClog : 0 < Clog) (hm100 : 100 ≤ m)
    (hN₁ : (4 * Cconst + 2 * δ) / δ < (N₁ : ℝ)) (hmN₁ : N₁ ≤ m)
    (hN₂ : 64 * (4 * Clog) ^ 2 / δ ^ 2 < (N₂ : ℝ)) (hmN₂ : N₂ ≤ m) :
    (3 * δ / 8) * ((m : ℝ) + 1) + Cconst + Clog * Real.log (1 + 7 * (m : ℝ)) ≤ δ * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_r : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm100
  have hconst_part : Cconst + (3 * δ / 8) ≤ (δ / 4) * (m : ℝ) := by
    have hm1 : (4 * Cconst + 2 * δ) / δ < (m : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hmN₁)
    have hmul := (div_lt_iff₀ hδ).mp hm1
    linarith
  have hlog_part : Clog * Real.log (1 + 7 * (m : ℝ)) ≤ (3 * δ / 8) * (m : ℝ) := by
    have hsqrt_le : Real.sqrt (1 + 7 * (m : ℝ)) ≤ 4 * Real.sqrt (m : ℝ) := by
      calc Real.sqrt (1 + 7 * (m : ℝ)) ≤ Real.sqrt (16 * (m : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 16 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 4 * Real.sqrt (m : ℝ) := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog_bound : Real.log (1 + 7 * (m : ℝ)) ≤ 8 * Real.sqrt (m : ℝ) := by
      have := log_le_two_mul_sqrt (by positivity : 0 < 1 + 7 * (m : ℝ))
      linarith
    have hm2 : 64 * (4 * Clog) ^ 2 / δ ^ 2 < (m : ℝ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast hmN₂)
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm2
    have hsqrt_gt : 8 * (4 * Clog) / δ < Real.sqrt (m : ℝ) := by
      rw [div_lt_iff₀ hδ]
      have hsq : (8 * (4 * Clog)) ^ 2 < (Real.sqrt (m : ℝ) * δ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; linarith
      have hprod_nonneg : 0 ≤ Real.sqrt (m : ℝ) * δ := by positivity
      nlinarith
    have hdiv := (div_lt_iff₀ hδ).mp hsqrt_gt
    have hClog_sqrt : 8 * Clog * Real.sqrt (m : ℝ) ≤ (3 * δ / 8) * (m : ℝ) := by
      have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    nlinarith
  linarith

/-- **Two-block cosine Lagrange interpolation bound** (Jitomirskaya 1999, Section 3):
for irrational Diophantine $\alpha$, Diophantine non-resonant phase $x$, and $\delta > 0$,
for all sufficiently large $m$ and all $y \in \mathbb{Z}$ with $m \le |y| \le m + 2$, there exist
disjoint integer blocks $B_1$ (centered around $0$) and $B_2$ (centered around $y$) of combined
size $m + 1$ on which the cosine nodes $v(s) = \cos(2\pi(x + (s + \frac{m-1}{2})\alpha))$ are
injective and every Lagrange basis polynomial satisfies
$|L_{S,s}(\cos(2\pi\varphi))| \le e^{\delta m}$ for all $\varphi \in \mathbb{R}$. -/
theorem exists_twoBlock_lagrange_bound {α x : ℝ} (hα : Irrational α)
    (hdio : IsDiophantineFrequency α) (hnr : IsNonResonantPhase α x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ (m : ℕ), M₀ ≤ m → ∀ (y : ℤ), (m : ℤ) ≤ |y| → |y| ≤ (m : ℤ) + 2 →
      ∃ (B₁ B₂ : Finset ℤ), Disjoint B₁ B₂ ∧ (B₁ ∪ B₂).card = m + 1 ∧
        (∀ s ∈ B₁, s ≤ 0 ∧ 0 ≤ s + (m : ℤ) - 1 ∧
          0 - s ≤ ((3 * m / 4 : ℕ) : ℤ) ∧ s + (m : ℤ) - 1 ≤ ((3 * m / 4 : ℕ) : ℤ)) ∧
        (∀ s ∈ B₂, s ≤ y ∧ y ≤ s + (m : ℤ) - 1 ∧
          y - s ≤ ((3 * m / 4 : ℕ) : ℤ) ∧ s + (m : ℤ) - 1 - y ≤ ((3 * m / 4 : ℕ) : ℤ)) ∧
        let S := B₁ ∪ B₂
        let v : ℤ → ℂ := fun s ↦
          (Real.cos (2 * Real.pi * (x + ((s : ℝ) + ((m : ℝ) - 1) / 2) * α)) : ℂ)
        Set.InjOn v S ∧ ∀ s ∈ S, ∀ φ : ℝ,
          ‖(Lagrange.basis S v s).eval (Real.cos (2 * Real.pi * φ) : ℂ)‖ ≤
            Real.exp (δ * (m : ℝ)) := by
  obtain ⟨c₁, hc₁, τ₁, hτ₁, hdio_b⟩ := isDiophantineFrequency_iff.mp hdio
  obtain ⟨c₂, hc₂, τ₂, hτ₂, hnr_b⟩ := isNonResonantPhase_iff.mp hnr
  have hτ₁_pos : 0 < τ₁ := by linarith
  have hdio_dist : ∀ q : ℤ, q ≠ 0 → c₁ * |(q : ℝ)| ^ (-τ₁) ≤ distInt ((q : ℝ) * α) := fun q hq ↦
    hdio_b q hq (round ((q : ℝ) * α))
  have hnr_dist : ∀ k : ℤ, c₂ * (1 + |(k : ℝ)|) ^ (-τ₂) ≤ distInt (2 * x + (k : ℝ) * α) :=
    fun k ↦ hnr_b k (round (2 * x + (k : ℝ) * α))
  let Csp : ℝ :=
    2 * c₁ ^ (-(1 / τ₁)) * Real.log 2 * (1 - (2 : ℝ) ^ (-(1 / τ₁))) ^ (-2 : ℤ)
  have h1mq_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / τ₁)) := by
    have : (2 : ℝ) ^ (-(1 / τ₁)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_lt_zero]; positivity)
    linarith
  have hCsp_pos : 0 < Csp := by
    dsimp only [Csp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hinv : 0 < (1 - (2 : ℝ) ^ (-(1 / τ₁))) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; positivity
    positivity
  let M : ℝ := max 1 (τ₁ * Real.log (16 * Csp / δ))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsp_small : 2 * Csp * Real.exp (-M / τ₁) ≤ δ / 8 := by
    have h2 : Real.log (16 * Csp / δ) ≤ M / τ₁ :=
      (le_div_iff₀ hτ₁_pos).mpr (by linarith [le_max_right (1 : ℝ) (τ₁ * Real.log (16 * Csp / δ))])
    have h3 : -M / τ₁ ≤ -Real.log (16 * Csp / δ) := by rw [neg_div]; linarith
    calc 2 * Csp * Real.exp (-M / τ₁)
        ≤ 2 * Csp * Real.exp (-Real.log (16 * Csp / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)
      _ = 2 * Csp * (16 * Csp / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 8 := by field_simp [hCsp_pos.ne', hδ.ne']; ring
  obtain ⟨N₀, _, hweyl⟩ := weyl_uniform_equidistribution hα
    (continuous_logSinCut M) (periodic_logSinCut M) (by positivity : 0 < δ / 16)
  let Cconst : ℝ := 2 * M + 2 * |Real.log (2 * c₁)| + 2 * |Real.log (2 * c₂)|
  let Clog : ℝ := 2 * τ₁ + 2 * τ₂
  have hClog_pos : 0 < Clog := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * Cconst + 2 * δ) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (64 * (4 * Clog) ^ 2 / δ ^ 2)
  refine ⟨max 100 (max (2 * N₀ + 2) (max N₁ N₂)), le_max_left _ _, ?_⟩
  intro m hm y hy_lo hy_hi
  have hm100 : 100 ≤ m := le_trans (le_max_left _ _) hm
  have hmN₀ : 2 * N₀ + 2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmN₁ : N₁ ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hmN₂ : N₂ ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  let K₁ : ℕ := (m + 1) / 2
  let K₂ : ℕ := m + 1 - K₁
  let a₁ : ℤ := -(((3 * m) / 4 : ℕ) : ℤ)
  let a₂ : ℤ := y - (((3 * m) / 4 : ℕ) : ℤ)
  let B₁ : Finset ℤ := Finset.Ico a₁ (a₁ + (K₁ : ℤ))
  let B₂ : Finset ℤ := Finset.Ico a₂ (a₂ + (K₂ : ℤ))
  have hK1_ge : N₀ ≤ K₁ := by omega
  have hK2_ge : N₀ ≤ K₂ := by omega
  have hK1_pos : 1 ≤ K₁ := by omega
  have hK2_pos : 1 ≤ K₂ := by omega
  have hK_sum : K₁ + K₂ = m + 1 := by omega
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [B₁, B₂, Finset.mem_Ico] at hs₁ hs₂
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy_lo; omega
    · rw [abs_of_neg hy0] at hy_lo; omega
  have hcardB1 : B₁.card = K₁ := by simp [B₁, Int.card_Ico]
  have hcardB2 : B₂.card = K₂ := by simp [B₂, Int.card_Ico]
  have hcardS : (B₁ ∪ B₂).card = m + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hcardB1, hcardB2, hK_sum]
  have hB1_prop : ∀ s ∈ B₁, s ≤ 0 ∧ 0 ≤ s + (m : ℤ) - 1 ∧
      0 - s ≤ ((3 * m / 4 : ℕ) : ℤ) ∧ s + (m : ℤ) - 1 ≤ ((3 * m / 4 : ℕ) : ℤ) := by
    intro s hs; simp only [B₁, Finset.mem_Ico] at hs; omega
  have hB2_prop : ∀ s ∈ B₂, s ≤ y ∧ y ≤ s + (m : ℤ) - 1 ∧
      y - s ≤ ((3 * m / 4 : ℕ) : ℤ) ∧ s + (m : ℤ) - 1 - y ≤ ((3 * m / 4 : ℕ) : ℤ) := by
    intro s hs; simp only [B₂, Finset.mem_Ico] at hs; omega
  refine ⟨B₁, B₂, hdisj, hcardS, hB1_prop, hB2_prop, ?_⟩
  let S : Finset ℤ := B₁ ∪ B₂
  let θ : ℤ → ℝ := fun s ↦ x + ((s : ℝ) + ((m : ℝ) - 1) / 2) * α
  let v : ℤ → ℂ := fun s ↦ (Real.cos (2 * Real.pi * θ s) : ℂ)
  have hθ_sub : ∀ s r : ℤ, θ s - θ r = ((s - r : ℤ) : ℝ) * α := fun s r ↦ by
    dsimp only [θ]; push_cast; ring
  have hθ_add : ∀ s r : ℤ, θ s + θ r = 2 * x + ((s + r + (m : ℤ) - 1 : ℤ) : ℝ) * α :=
    fun s r ↦ by dsimp only [θ]; push_cast; ring
  have hS_abs_le : ∀ s ∈ S, |(s : ℝ)| ≤ 2 * (m : ℝ) + 2 := by
    intro s hs
    have hy_abs : |(y : ℝ)| ≤ (m : ℝ) + 2 := by exact_mod_cast hy_hi
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · have hp := hB1_prop s hs1
      have h1 : -(m : ℝ) ≤ (s : ℝ) := by
        have : -((m : ℤ)) ≤ s := by omega
        exact_mod_cast this
      have h2 : (s : ℝ) ≤ 0 := by exact_mod_cast hp.1
      rw [abs_le]; constructor <;> linarith
    · have hp := hB2_prop s hs2
      have hlo : (y : ℝ) - (m : ℝ) ≤ (s : ℝ) := by
        have : y - (m : ℤ) ≤ s := by omega
        exact_mod_cast this
      have hhi : (s : ℝ) ≤ (y : ℝ) := by exact_mod_cast hp.1
      rw [abs_le] at hy_abs ⊢
      constructor <;> linarith
  have hsin_sub_pos : ∀ s r : ℤ, s ≠ r → 0 < |Real.sin (Real.pi * (θ s - θ r))| := by
    intro s r hne
    have hq : s - r ≠ 0 := sub_ne_zero.mpr hne
    have h1 : c₁ * |((s - r : ℤ) : ℝ)| ^ (-τ₁) ≤ distInt (θ s - θ r) := by
      rw [hθ_sub]; exact hdio_dist (s - r) hq
    have h2 := two_mul_distInt_le_abs_sin_pi (θ s - θ r)
    have hpos : 0 < c₁ * |((s - r : ℤ) : ℝ)| ^ (-τ₁) := by
      have : 0 < |((s - r : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
      positivity
    linarith
  have hsin_add_pos : ∀ s r : ℤ, 0 < |Real.sin (Real.pi * (θ s + θ r))| := by
    intro s r
    have h1 : c₂ * (1 + |((s + r + (m : ℤ) - 1 : ℤ) : ℝ)|) ^ (-τ₂) ≤ distInt (θ s + θ r) := by
      rw [hθ_add]; exact hnr_dist (s + r + (m : ℤ) - 1)
    have h2 := two_mul_distInt_le_abs_sin_pi (θ s + θ r)
    have hpos : 0 < c₂ * (1 + |((s + r + (m : ℤ) - 1 : ℤ) : ℝ)|) ^ (-τ₂) := by positivity
    linarith
  have hv_inj : Set.InjOn v S := by
    intro s _ r _ hvr
    by_contra hne
    have hzero : ‖v s - v r‖ = 0 := by rw [hvr, sub_self, norm_zero]
    rw [show ‖v s - v r‖ = 2 * |Real.sin (Real.pi * (θ s + θ r))| *
        |Real.sin (Real.pi * (θ s - θ r))| from norm_cos_two_pi_sub (θ s) (θ r)] at hzero
    have hpos : 0 < 2 * |Real.sin (Real.pi * (θ s + θ r))| *
        |Real.sin (Real.pi * (θ s - θ r))| :=
      mul_pos (mul_pos zero_lt_two (hsin_add_pos s r)) (hsin_sub_pos s r hne)
    linarith
  refine ⟨hv_inj, fun s hs φ ↦ ?_⟩
  let z : ℂ := (Real.cos (2 * Real.pi * φ) : ℂ)
  have hbasis_eval : ‖(Lagrange.basis S v s).eval z‖ =
      ∏ r ∈ S.erase s, (‖z - v r‖ / ‖v s - v r‖) := by
    rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_inv, inv_mul_eq_div]
  rw [hbasis_eval]
  have hfac_le : ∀ r ∈ S.erase s, ‖z - v r‖ / ‖v s - v r‖ ≤
      Real.exp (logSinCut M (φ + θ r) + logSinCut M (φ - θ r) -
        Real.log |Real.sin (Real.pi * (θ s + θ r))| -
        Real.log |Real.sin (Real.pi * (θ s - θ r))|) := by
    intro r hr
    have hne : s ≠ r := (Finset.ne_of_mem_erase hr).symm
    have hsp := hsin_add_pos s r
    have hsm := hsin_sub_pos s r hne
    rw [show ‖z - v r‖ = 2 * |Real.sin (Real.pi * (φ + θ r))| *
        |Real.sin (Real.pi * (φ - θ r))| from norm_cos_two_pi_sub φ (θ r)]
    rw [show ‖v s - v r‖ = 2 * |Real.sin (Real.pi * (θ s + θ r))| *
        |Real.sin (Real.pi * (θ s - θ r))| from norm_cos_two_pi_sub (θ s) (θ r)]
    have hcancel : (2 * |Real.sin (Real.pi * (φ + θ r))| * |Real.sin (Real.pi * (φ - θ r))|) /
        (2 * |Real.sin (Real.pi * (θ s + θ r))| * |Real.sin (Real.pi * (θ s - θ r))|) =
        (|Real.sin (Real.pi * (φ + θ r))| * |Real.sin (Real.pi * (φ - θ r))|) /
        (|Real.sin (Real.pi * (θ s + θ r))| * |Real.sin (Real.pi * (θ s - θ r))|) := by
      field_simp [hsp.ne', hsm.ne']
    rw [hcancel]
    have hexp_rhs : Real.exp (logSinCut M (φ + θ r) + logSinCut M (φ - θ r) -
          Real.log |Real.sin (Real.pi * (θ s + θ r))| -
          Real.log |Real.sin (Real.pi * (θ s - θ r))|) =
        (Real.exp (logSinCut M (φ + θ r)) * Real.exp (logSinCut M (φ - θ r))) /
        (|Real.sin (Real.pi * (θ s + θ r))| * |Real.sin (Real.pi * (θ s - θ r))|) := by
      rw [sub_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hsp, Real.exp_log hsm]
    rw [hexp_rhs]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hsp hsm).le
    exact mul_le_mul (abs_sin_pi_le_exp_logSinCut M _) (abs_sin_pi_le_exp_logSinCut M _)
      (abs_nonneg _) (Real.exp_pos _).le
  have hprod_le : ∏ r ∈ S.erase s, (‖z - v r‖ / ‖v s - v r‖) ≤
      Real.exp (∑ r ∈ S.erase s,
        (logSinCut M (φ + θ r) + logSinCut M (φ - θ r) -
          Real.log |Real.sin (Real.pi * (θ s + θ r))| -
          Real.log |Real.sin (Real.pi * (θ s - θ r))|)) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun r _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hfac_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  let I : ℝ := ∫ t in (0 : ℝ)..1, logSinCut M t
  have hsum_split :
      ∑ r ∈ S.erase s,
        (logSinCut M (φ + θ r) + logSinCut M (φ - θ r) -
          Real.log |Real.sin (Real.pi * (θ s + θ r))| -
          Real.log |Real.sin (Real.pi * (θ s - θ r))|) =
      (∑ r ∈ S.erase s, logSinCut M (φ + θ r)) +
      (∑ r ∈ S.erase s, logSinCut M (φ - θ r)) -
      (∑ r ∈ S.erase s, logSinCut M (θ s + θ r)) -
      (∑ r ∈ S.erase s, logSinCut M (θ s - θ r)) +
      (∑ r ∈ S.erase s,
        (logSinCut M (θ s + θ r) - Real.log |Real.sin (Real.pi * (θ s + θ r))|)) +
      (∑ r ∈ S.erase s,
        (logSinCut M (θ s - θ r) - Real.log |Real.sin (Real.pi * (θ s - θ r))|)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hsum_split]
  have hWeyl_S : ∀ (β σ : ℝ), (σ = α ∨ σ = -α) →
      ((m : ℝ) + 1) * (I - δ / 16) ≤ ∑ r ∈ S, logSinCut M (β + (r : ℝ) * σ) ∧
      ∑ r ∈ S, logSinCut M (β + (r : ℝ) * σ) ≤ ((m : ℝ) + 1) * (I + δ / 16) := by
    intro β σ hσ
    have h1 := sum_Ico_logSinCut_bounds (a := a₁) hweyl hK1_ge hK1_pos β σ hσ
    have h2 := sum_Ico_logSinCut_bounds (a := a₂) hweyl hK2_ge hK2_pos β σ hσ
    have hU : ∑ r ∈ S, logSinCut M (β + (r : ℝ) * σ) =
        ∑ r ∈ B₁, logSinCut M (β + (r : ℝ) * σ) + ∑ r ∈ B₂, logSinCut M (β + (r : ℝ) * σ) :=
      Finset.sum_union hdisj
    have hKcast : (K₁ : ℝ) + (K₂ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hK_sum
    have hlo_eq : ((m : ℝ) + 1) * (I - δ / 16) =
        (K₁ : ℝ) * (I - δ / 16) + (K₂ : ℝ) * (I - δ / 16) := by rw [← hKcast]; ring
    have hhi_eq : ((m : ℝ) + 1) * (I + δ / 16) =
        (K₁ : ℝ) * (I + δ / 16) + (K₂ : ℝ) * (I + δ / 16) := by rw [← hKcast]; ring
    rw [hU]
    exact ⟨by linarith only [h1.1, h2.1, hlo_eq], by linarith only [h1.2, h2.2, hhi_eq]⟩
  have hnum_pos : ∑ r ∈ S.erase s, logSinCut M (φ + θ r) ≤ ((m : ℝ) + 1) * (I + δ / 16) + M := by
    have heq := (Finset.add_sum_erase S (fun r ↦ logSinCut M (φ + θ r)) hs).symm
    have hrew : ∑ r ∈ S, logSinCut M (φ + θ r) =
        ∑ r ∈ S, logSinCut M ((φ + x + ((m : ℝ) - 1) / 2 * α) + (r : ℝ) * α) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [θ]; congr 1; ring
    have hw := (hWeyl_S (φ + x + ((m : ℝ) - 1) / 2 * α) α (Or.inl rfl)).2
    have hcut := neg_le_logSinCut M (φ + θ s)
    linarith only [heq, hrew, hw, hcut]
  have hnum_neg : ∑ r ∈ S.erase s, logSinCut M (φ - θ r) ≤ ((m : ℝ) + 1) * (I + δ / 16) + M := by
    have heq := (Finset.add_sum_erase S (fun r ↦ logSinCut M (φ - θ r)) hs).symm
    have hrew : ∑ r ∈ S, logSinCut M (φ - θ r) =
        ∑ r ∈ S, logSinCut M ((φ - x - ((m : ℝ) - 1) / 2 * α) + (r : ℝ) * (-α)) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [θ]; congr 1; ring
    have hw := (hWeyl_S (φ - x - ((m : ℝ) - 1) / 2 * α) (-α) (Or.inr rfl)).2
    have hcut := neg_le_logSinCut M (φ - θ s)
    linarith only [heq, hrew, hw, hcut]
  have hden_pos : ((m : ℝ) + 1) * (I - δ / 16) ≤ ∑ r ∈ S.erase s, logSinCut M (θ s + θ r) := by
    have heq := (Finset.add_sum_erase S (fun r ↦ logSinCut M (θ s + θ r)) hs).symm
    have hrew : ∑ r ∈ S, logSinCut M (θ s + θ r) =
        ∑ r ∈ S, logSinCut M ((θ s + x + ((m : ℝ) - 1) / 2 * α) + (r : ℝ) * α) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [θ]; congr 1; ring
    have hw := (hWeyl_S (θ s + x + ((m : ℝ) - 1) / 2 * α) α (Or.inl rfl)).1
    have hnp := logSinCut_nonpos hM_pos.le (θ s + θ s)
    linarith only [heq, hrew, hw, hnp]
  have hden_neg : ((m : ℝ) + 1) * (I - δ / 16) ≤ ∑ r ∈ S.erase s, logSinCut M (θ s - θ r) := by
    have heq := (Finset.add_sum_erase S (fun r ↦ logSinCut M (θ s - θ r)) hs).symm
    have hrew : ∑ r ∈ S, logSinCut M (θ s - θ r) =
        ∑ r ∈ S, logSinCut M ((θ s - x - ((m : ℝ) - 1) / 2 * α) + (r : ℝ) * (-α)) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [θ]; congr 1; ring
    have hw := (hWeyl_S (θ s - x - ((m : ℝ) - 1) / 2 * α) (-α) (Or.inr rfl)).1
    have hnp := logSinCut_nonpos hM_pos.le (θ s - θ s)
    linarith only [heq, hrew, hw, hnp]
  have hdisj_er : Disjoint (B₁.erase s) (B₂.erase s) :=
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hSer_eq : S.erase s = B₁.erase s ∪ B₂.erase s := Finset.erase_union_distrib B₁ B₂ s
  have hB1er_ne : (B₁.erase s).Nonempty := Finset.card_pos.mp (by
    have hge : B₁.card - 1 ≤ (B₁.erase s).card := Finset.pred_card_le_card_erase
    omega)
  have hB2er_ne : (B₂.erase s).Nonempty := Finset.card_pos.mp (by
    have hge : B₂.card - 1 ≤ (B₂.erase s).card := Finset.pred_card_le_card_erase
    omega)
  have hsp1 := spike_block_sum_bound hc₁ hτ₁ hc₂ hτ₂ hM_pos.le hm100 hdio_dist hnr_dist
    hK1_pos (Finset.erase_subset _ _) hB1er_ne (Finset.notMem_erase s B₁) (hS_abs_le s hs)
    (fun r hr ↦ hS_abs_le r (Finset.mem_union_left B₂ (Finset.mem_of_mem_erase hr)))
  have hsp2 := spike_block_sum_bound hc₁ hτ₁ hc₂ hτ₂ hM_pos.le hm100 hdio_dist hnr_dist
    hK2_pos (Finset.erase_subset _ _) hB2er_ne (Finset.notMem_erase s B₂) (hS_abs_le s hs)
    (fun r hr ↦ hS_abs_le r (Finset.mem_union_right B₁ (Finset.mem_of_mem_erase hr)))
  have hKcast : (K₁ : ℝ) + (K₂ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hK_sum
  have hCsp_sum : Csp * ((m : ℝ) + 1) * Real.exp (-M / τ₁) =
      Csp * (K₁ : ℝ) * Real.exp (-M / τ₁) + Csp * (K₂ : ℝ) * Real.exp (-M / τ₁) := by
    rw [← hKcast]; ring
  have hsp_add : ∑ r ∈ S.erase s,
      (logSinCut M (θ s + θ r) - Real.log |Real.sin (Real.pi * (θ s + θ r))|) ≤
      2 * |Real.log (2 * c₂)| + 2 * τ₂ * Real.log (1 + 7 * (m : ℝ)) +
        Csp * ((m : ℝ) + 1) * Real.exp (-M / τ₁) := by
    rw [hSer_eq, Finset.sum_union hdisj_er]
    linarith only [hsp1.1, hsp2.1, hCsp_sum]
  have hsp_sub : ∑ r ∈ S.erase s,
      (logSinCut M (θ s - θ r) - Real.log |Real.sin (Real.pi * (θ s - θ r))|) ≤
      2 * |Real.log (2 * c₁)| + 2 * τ₁ * Real.log (1 + 7 * (m : ℝ)) +
        Csp * ((m : ℝ) + 1) * Real.exp (-M / τ₁) := by
    rw [hSer_eq, Finset.sum_union hdisj_er]
    linarith only [hsp1.2, hsp2.2, hCsp_sum]
  have htail := lagrange_tail_le_delta hδ hClog_pos hm100 hN₁ hmN₁ hN₂ hmN₂
  have hlin : (δ / 4 + 2 * Csp * Real.exp (-M / τ₁)) * ((m : ℝ) + 1) ≤
      (3 * δ / 8) * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith only [hsp_small]) (by positivity)
  have halg :
      (((m : ℝ) + 1) * (I + δ / 16) + M) + (((m : ℝ) + 1) * (I + δ / 16) + M) -
        ((m : ℝ) + 1) * (I - δ / 16) - ((m : ℝ) + 1) * (I - δ / 16) +
      (2 * |Real.log (2 * c₂)| + 2 * τ₂ * Real.log (1 + 7 * (m : ℝ)) +
        Csp * ((m : ℝ) + 1) * Real.exp (-M / τ₁)) +
      (2 * |Real.log (2 * c₁)| + 2 * τ₁ * Real.log (1 + 7 * (m : ℝ)) +
        Csp * ((m : ℝ) + 1) * Real.exp (-M / τ₁)) =
      (δ / 4 + 2 * Csp * Real.exp (-M / τ₁)) * ((m : ℝ) + 1) +
        Cconst + Clog * Real.log (1 + 7 * (m : ℝ)) := by
    dsimp only [Cconst, Clog]; ring
  linarith only [hnum_pos, hnum_neg, hden_pos, hden_neg, hsp_add, hsp_sub, halg, hlin, htail]

end Dynamics
