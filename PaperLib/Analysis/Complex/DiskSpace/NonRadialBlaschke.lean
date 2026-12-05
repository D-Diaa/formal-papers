/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.JensenFormula

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Non-Radial Blaschke-Type Zero-Sum Bounds on the Unit Disk

Hansmann--Katriel / Borichev--Golinskii--Kupin bound for analytic $f : \mathbb{D} \to \mathbb{C}$
($f(0) = 1$, $\log |f(z)| \le K |z| / |1 - z^2|$): for $\varepsilon \in (0, 1)$,
$\sum_{\zeta \in \mathbb{D} \setminus \{0\}} \mathrm{ord}_\zeta(f) (1 - |\zeta|)$
$\cdot |1 - \zeta^2|^\varepsilon / |\zeta|^\varepsilon \le C(\varepsilon) K$ ($f(\zeta) = 0$).
Main exports: `ne_zero_on_ball_of_log_norm_le_zero` ($K = 0$), `sum_blaschke_nonRadial_le`,
`summable_and_tsum_blaschke_nonRadial_le`, `tsum_blaschke_nonRadial_le`, and
`blaschke_nonRadial_witness_half` ($\zeta = 1/2$ witness).
-/

public section
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology
namespace Complex

/-! ### 1. Jensen Helper and the $K = 0$ Vanishing-Free Case -/
private lemma two_rpow_neg_lt_one {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (-x) < 1 := by
  rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
  exact Or.inr (Real.one_lt_rpow (by norm_num) hx)

private lemma two_rpow_le_two {x : ℝ} (hx : x ≤ 1) : (2 : ℝ) ^ x ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx).trans_eq (Real.rpow_one 2)

private lemma norm_one_sub_sq_bounds {z : ℂ} (hz : ‖z‖ < 1) :
    0 < ‖1 - z ^ 2‖ ∧ ‖1 - z ^ 2‖ ≤ 2 := by
  have h2 := norm_sub_norm_le (1 : ℂ) (z ^ 2); have h3 := norm_sub_le (1 : ℂ) (z ^ 2)
  rw [norm_one, norm_pow] at h2 h3; have := norm_nonneg z; exact ⟨by nlinarith, by nlinarith⟩

private lemma sq_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ^ 2 ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (by rw [norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])

private lemma closedBall_abs_subset_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := (abs_of_pos hr0).symm ▸ closedBall_subset_ball hr1

private lemma jensen_sub_sum_le {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (T : Finset ℂ)
    (hT : ∀ u ∈ T, u ∈ closedBall (0 : ℂ) ρ \ {0}) :
    ∑ u ∈ T, (analyticOrderNatAt g u : ℝ) * Real.log (ρ * ‖u‖⁻¹) ≤
      Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 ρ := by
  have hcl := closedBall_abs_subset_ball hρ0 hρ1; have hgan := hg.mono hcl
  let term : ℂ → ℝ := fun u ↦
    (MeromorphicOn.divisor g (closedBall 0 |ρ|) u : ℝ) * Real.log (ρ * ‖(0 : ℂ) - u‖⁻¹)
  have hterm_nn : ∀ u, 0 ≤ term u := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : ℂ) |ρ|
    · rcases eq_or_ne u 0 with rfl | hu0; · simp [term]
      exact mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgan u)
        (Real.log_nonneg (by rw [zero_sub, norm_neg, ← div_eq_mul_inv,
          one_le_div (norm_pos_iff.mpr hu0)]; simpa [abs_of_pos hρ0] using hu))
    · simp [term, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hsupp : Function.HasFiniteSupport term := ((MeromorphicOn.divisor g
    (closedBall 0 |ρ|)).finiteSupport (isCompact_closedBall 0 |ρ|)).subset
      fun u hu _ ↦ hu (by simp_all [term])
  rw [hgan.circleAverage_log_norm (by simp [hg0])]
  simp only [hg0, norm_one, Real.log_one, add_zero]; exact (Finset.sum_congr rfl fun u hu ↦ by
    have hc : u ∈ closedBall (0 : ℂ) |ρ| := (abs_of_pos hρ0).symm ▸ (hT u hu).1
    simp [term, hgan.meromorphicOn.divisor_eq_analyticOrderNatAt (hg u (hcl hc)) hc]).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := hsupp.toFinset))
        fun u _ _ ↦ hterm_nn u).trans_eq (finsum_eq_sum_of_support_subset _ fun u hu ↦
          Finset.mem_union_right T (hsupp.mem_toFinset.mpr hu)).symm)

/-- If `f` is analytic on `Metric.ball 0 1` with `f 0 = 1` and `Real.log ‖f z‖ ≤ 0` everywhere on
`Metric.ball 0 1`, then `f` has no zeros in `Metric.ball 0 1`. -/
theorem ne_zero_on_ball_of_log_norm_le_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, Real.log ‖f w‖ ≤ 0) : f z ≠ 0 := by
  intro hfz; rcases eq_or_ne z 0 with rfl | hz0; · simp [hf0] at hfz
  have hzn := norm_pos_iff.mpr hz0; have hz1 := mem_ball_zero_iff.mp hz
  let ρ : ℝ := (‖z‖ + 1) / 2; have hρ : ρ = (‖z‖ + 1) / 2 := rfl
  have hρ0 : 0 < ρ := by linarith [hρ]
  have hcl := closedBall_abs_subset_ball hρ0 (by linarith [hρ])
  have hsub := (jensen_sub_sum_le hf hf0 hρ0 (by linarith [hρ]) {z} fun u hu ↦
    ⟨mem_closedBall_zero_iff.mpr (by rw [Finset.mem_singleton.mp hu]; linarith [hρ]),
      (Finset.mem_singleton.mp hu).symm ▸ hz0⟩).trans (Real.circleAverage_mono_on_of_le_circle
    ((hf.mono hcl).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    fun x hx ↦ hbound x (hcl (sphere_subset_closedBall hx)))
  have hlog : 0 < Real.log (ρ * ‖z‖⁻¹) := (Real.log_pos_iff (by positivity)).mpr <| by
    rw [← div_eq_mul_inv, one_lt_div hzn]; linarith [hρ]
  have hord : 0 < (analyticOrderNatAt f z : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero
    fun h0' ↦ (hf z hz).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hfz) <| by
      simpa [h0'] using (Nat.cast_analyticOrderNatAt (hf.analyticOrderAt_ne_top_of_isPreconnected
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hz fun h ↦ by
          have := (analyticOrderAt_eq_top.mp h).self_of_nhds; simp [hf0] at this)).symm
  rw [Finset.sum_singleton] at hsub; nlinarith [mul_pos hord hlog]

/-! ### 2. Dyadic Shell Summation and Inner-Disk Bound ($0 < |\zeta| \le 1/2$) -/
private lemma sum_biUnion_le_of_nonneg {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (g : α → ℝ) (hg : ∀ a ∈ s.biUnion t, 0 ≤ g a) :
    ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, g a := Finset.sum_nonneg fun a ha ↦ hg a
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self i s, (Finset.mem_inter.mp ha).1⟩)
    linarith [Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g), ih fun a ha ↦
      hg a (Finset.biUnion_subset_biUnion_of_subset_left t (Finset.subset_insert i s) ha)]

private lemma sum_le_sum_dyadic (S : Finset ℂ) (w term : ℂ → ℝ)
    (hw : ∀ ζ ∈ S, 0 < w ζ ∧ w ζ ≤ 1 / 2) (hterm : ∀ ζ ∈ S, 0 ≤ term ζ) (F : ℕ → ℝ)
    (hF : ∀ k : ℕ, 1 ≤ k → ∑ ζ ∈ S.filter fun ζ ↦
      (2 : ℝ) ^ (-(k + 1 : ℤ)) < w ζ ∧ w ζ ≤ (2 : ℝ) ^ (-(k : ℤ)), term ζ ≤ F k)
    {B : ℝ} (hB_nn : 0 ≤ B) (hsum : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, F k ≤ B) :
    ∑ ζ ∈ S, term ζ ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hSne; · simpa
  obtain ⟨ζ₀, hζ₀, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image w) (hSne.image _))
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (hEq ▸ (hw ζ₀ hζ₀).1 : 0 < (S.image w).min' (hSne.image _)))).exists
  let A (k : ℕ) := S.filter fun ζ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)) < w ζ ∧ w ζ ≤ (2 : ℝ) ^ (-(k : ℤ))
  have hcover : S ⊆ (Finset.Icc 1 N).biUnion A := fun ζ hζ ↦ by
    classical
    have hNζ : (2 : ℝ) ^ (-(N + 1 : ℤ)) < w ζ := by
      rw [show -(N + 1 : ℤ) = -((N + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hN' : ((2 : ℝ) ^ (N + 1))⁻¹ < (S.image w).min' (hSne.image _) := by
        simpa [one_div, inv_pow] using hN
      exact hN'.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hζ))
    let hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) < w ζ := ⟨N, hNζ⟩; set k := Nat.find hex
    have hk_spec : (2 : ℝ) ^ (-(k + 1 : ℤ)) < w ζ := Nat.find_spec hex
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
      rw [hk0] at hk_spec; norm_num at hk_spec; linarith [(hw ζ hζ).2]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.find_min' hex hNζ⟩,
      Finset.mem_filter.mpr ⟨hζ, hk_spec, not_lt.mp fun hnot ↦ Nat.find_min hex
        (Nat.sub_lt hk1 zero_lt_one) (by rwa [show -((k - 1 : ℕ) + 1 : ℤ) = -(k : ℤ) by omega])⟩⟩
  have hbi_nn : ∀ ζ ∈ (Finset.Icc 1 N).biUnion A, 0 ≤ term ζ := fun ζ hζ ↦
    hterm ζ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hζ).choose_spec.2).1
  exact (Finset.sum_le_sum_of_subset_of_nonneg hcover fun ζ hζ _ ↦ hbi_nn ζ hζ).trans
    ((sum_biUnion_le_of_nonneg _ A term hbi_nn).trans
      ((Finset.sum_le_sum fun k hk ↦ hF k (Finset.mem_Icc.mp hk).1).trans (hsum N)))

private lemma sum_blaschke_inner_le {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 ≤ K)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖)
    (S : Finset ℂ) (hS : ∀ ζ ∈ S, ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ ‖ζ‖ ≤ 1 / 2) :
    ∑ ζ ∈ S, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε ≤
      (96 / (7 * Real.log (3 / 2)) * (1 - (2 : ℝ) ^ (-(1 - ε)))⁻¹) * K := by
  have hbase_lt := two_rpow_neg_lt_one (sub_pos.mpr hε1)
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (-(1 - ε)) := Real.rpow_nonneg (by norm_num) _
  let term (ζ : ℂ) : ℝ := (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε
  let F : ℕ → ℝ := fun k ↦ (96 / (7 * Real.log (3 / 2))) * K * ((2 : ℝ) ^ (-(1 - ε))) ^ k
  refine sum_le_sum_dyadic S (fun ζ ↦ ‖ζ‖) term (fun ζ hζ ↦ ⟨norm_pos_iff.mpr (hS ζ hζ).1.2,
    (hS ζ hζ).2⟩) (fun ζ hζ ↦ by
      have := sub_nonneg.mpr (mem_ball_zero_iff.mp (hS ζ hζ).1.1).le; dsimp [term]; positivity)
    F (fun k _ ↦ ?_) (by positivity) fun N ↦ ?_
  · let A := S.filter fun ζ ↦ (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
    let r : ℝ := 3 * (2 : ℝ) ^ (-(k + 1 : ℤ)); have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 3 / 4 := (mul_le_mul_of_nonneg_left ((zpow_le_zpow_right₀ (by norm_num)
      (by omega : -(k + 1 : ℤ) ≤ -2)).trans_eq (by norm_num : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4))
      (by norm_num)).trans_eq (by norm_num)
    have hcl := closedBall_abs_subset_ball hr_pos (by linarith)
    have hcircle : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r ≤ (16 / 7) * K * r :=
      Real.circleAverage_mono_on_of_le_circle ((hf.mono hcl).mono
        sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm fun z hz ↦ by
        have hz_sp : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
        have := norm_sub_norm_le (1 : ℂ) (z ^ 2); rw [norm_one, norm_pow, hz_sp] at this
        exact (hbound z (hcl (sphere_subset_closedBall hz))).trans <| by
          rw [hz_sp]; exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
            (by nlinarith : 7 / 16 ≤ ‖1 - z ^ 2‖)).trans_eq (by ring)
    have hpow2 : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [show -(k : ℤ) = 1 + -(k + 1 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hord_le : ∑ ζ ∈ A, (analyticOrderNatAt f ζ : ℝ) ≤
        (16 / (7 * Real.log (3 / 2))) * K * r := ((le_div_iff₀' (Real.log_pos (by norm_num))).mpr
      (show Real.log (3 / 2) * ∑ ζ ∈ A, (analyticOrderNatAt f ζ : ℝ) ≤ (16 / 7) * K * r by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun ζ hζ ↦ ?_).trans
          ((jensen_sub_sum_le hf hf0 hr_pos (by linarith) A fun ζ hζ ↦
            let hζf := Finset.mem_filter.mp hζ; ⟨mem_closedBall_zero_iff.mpr (hζf.2.2.trans
              (by rw [hpow2]; linarith [hr_pos])), (hS ζ hζf.1).1.2⟩).trans hcircle)
        have hζf := Finset.mem_filter.mp hζ
        exact mul_comm _ (Real.log _) ▸ mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
          ((div_eq_mul_inv r ‖ζ‖).symm ▸ (le_div_iff₀ (norm_pos_iff.mpr (hS ζ hζf.1).1.2)).mpr
            (by linarith [hpow2 ▸ hζf.2.2]))) (Nat.cast_nonneg _))).trans_eq (by ring)
    have h2eps : (2 : ℝ) ^ ε ≤ 2 := two_rpow_le_two hε1.le; have hpoint : ∑ ζ ∈ A, term ζ ≤
        4 * (2 : ℝ) ^ ((k : ℝ) * ε) * ∑ ζ ∈ A, (analyticOrderNatAt f ζ : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ζ hζ ↦ ?_
      have hζf := Finset.mem_filter.mp hζ
      have h1mζ : 0 ≤ 1 - ‖ζ‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp (hS ζ hζf.1).1.1).le
      have hinv_le : (‖ζ‖ ^ ε)⁻¹ ≤ 2 * (2 : ℝ) ^ ((k : ℝ) * ε) := (inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) hζf.2.1.le hε0.le)).trans <| by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
          push_cast; rw [show -(-((k : ℝ) + 1) * ε) = ε + k * ε by ring]
          rw [Real.rpow_add (by norm_num)]
          exact mul_le_mul_of_nonneg_right h2eps (Real.rpow_nonneg (by norm_num) _)
      dsimp [term]; rw [div_eq_mul_inv]
      refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _))
        (Nat.cast_nonneg _)) ((Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_sq_bounds
          (mem_ball_zero_iff.mp (hS ζ hζf.1).1.1)).2 hε0.le).trans h2eps) (by positivity)
        (by positivity)) hinv_le (by positivity) (by positivity)).trans_eq (by ring)
    refine (hpoint.trans (mul_le_mul_of_nonneg_left hord_le (by positivity))).trans_eq ?_
    have hr_eq : r = (3 / 2) * (2 : ℝ) ^ (-(k : ℝ)) := by
      dsimp [r]; rw [← Real.rpow_intCast]; push_cast; rw [show -((k : ℝ) + 1) = -1 + -(k : ℝ) by
        ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
    dsimp [F]; rw [hr_eq, show ((2 : ℝ) ^ (-(1 - ε))) ^ k =
      (2 : ℝ) ^ ((k : ℝ) * ε) * (2 : ℝ) ^ (-(k : ℝ)) by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring]; ring
  · have hsum := hasSum_geometric_of_lt_one hbase_nn hbase_lt
    exact (le_of_eq_of_le (by dsimp [F]; rw [Finset.mul_sum]) (mul_le_mul_of_nonneg_left
      ((hsum.summable.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ pow_nonneg hbase_nn _).trans_eq
        hsum.tsum_eq) (by positivity))).trans_eq (by ring)

/-! ### 3. Explicit Conformal Map onto Non-Radial Lens Regions -/
private lemma cayley_props {z : ℂ} (hz : 0 < z.re) :
    z + 1 ≠ 0 ∧ ‖(z - 1) / (z + 1)‖ < 1 ∧
      1 - ‖(z - 1) / (z + 1)‖ ^ 2 = 4 * z.re / ‖z + 1‖ ^ 2 := by
  have hz1 : z + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  refine ⟨hz1, by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; nlinarith, by
    rw [norm_div, div_pow, ← normSq_eq_norm_sq (z - 1), ← normSq_eq_norm_sq (z + 1),
      one_sub_div (normSq_pos.mpr hz1).ne', normSq_apply, normSq_apply]; simp; ring⟩

private lemma inv_cayley_re {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ≠ 0 ∧ ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  refine ⟨sub_ne_zero.mpr fun h ↦ by rw [← h] at hw; norm_num at hw, ?_⟩
  rw [Complex.div_re, normSq_eq_norm_sq (1 - w), ← add_div]
  simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub]
  have := normSq_apply w; rw [normSq_eq_norm_sq] at this; congr 1; nlinarith

private lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (h : a ^ 2 = b ^ 2) (ha : 0 < a.re)
    (hb : 0 < b.re) : a = b :=
  sub_eq_zero.mp <| (mul_eq_zero.mp (by linear_combination h :
    (a - b) * (a + b) = 0)).resolve_right fun h0 ↦ by
      have := congrArg Complex.re h0; rw [add_re, zero_re] at this; linarith

private def confV0 (R : ℝ) : ℂ :=
  (((R ^ 2 - 1 : ℝ) : ℂ) + (2 * R : ℝ) * I) / ((R ^ 2 + 1 : ℝ) : ℂ)

private def confU0 (R : ℝ) : ℂ := confV0 R ^ 2

private def confU (R : ℝ) (τ : ℂ) : ℂ :=
  ((confU0 R).re : ℂ) + I * ((confU0 R).im : ℂ) * ((1 + τ) / (1 - τ))

private def confV (R : ℝ) (τ : ℂ) : ℂ := Complex.exp (Complex.log (confU R τ) / 2)

private def confPhi (R : ℝ) (τ : ℂ) : ℂ := (R : ℂ) * I * ((1 - confV R τ) / (1 + confV R τ))

private def confG (R : ℝ) (τ : ℂ) : ℂ := (confPhi R τ - 1) / (confPhi R τ + 1)

private lemma confV0_re_im (R : ℝ) :
    (confV0 R).re = (R ^ 2 - 1) / (R ^ 2 + 1) ∧ (confV0 R).im = 2 * R / (R ^ 2 + 1) := by
  rw [confV0, div_ofReal_re, div_ofReal_im, add_re, add_im, ofReal_re, ofReal_im, mul_re,
    mul_im, ofReal_re, ofReal_im, I_re, I_im]; exact ⟨by ring, by ring⟩

private lemma confU0_props {R : ℝ} (hR : 4 ≤ R) :
    (confU0 R).re = ((R ^ 2 - 1) ^ 2 - 4 * R ^ 2) / (R ^ 2 + 1) ^ 2 ∧
    (confU0 R).im = 4 * R * (R ^ 2 - 1) / (R ^ 2 + 1) ^ 2 ∧ ‖confU0 R‖ = 1 ∧
    0 < (confU0 R).im ∧ 3 / R ≤ (confU0 R).im ∧ (confU0 R).im ≤ 4 / R := by
  obtain ⟨hvre, hvim⟩ := confV0_re_im R; have hden : R ^ 2 + 1 ≠ 0 := by positivity
  have him : (confU0 R).im = 4 * R * (R ^ 2 - 1) / (R ^ 2 + 1) ^ 2 := by
    dsimp [confU0]; rw [sq, mul_im, hvre, hvim]; field_simp; ring
  have hv1 : ‖confV0 R‖ ^ 2 = 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hvre, hvim]; field_simp; ring
  refine ⟨by dsimp [confU0]; rw [sq, mul_re, hvre, hvim]; field_simp; ring, him,
    by simp [confU0, hv1], by rw [him]; have : 0 < R ^ 2 - 1 := (by nlinarith); positivity,
    by rw [him, div_le_div_iff₀ (by positivity) (by positivity)]
       have : 11 ≤ R ^ 2 - 5 := (by nlinarith); nlinarith [sq_nonneg (R ^ 2 - 5)],
    by rw [him, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩

private lemma confPhi_mul_eq_one_add {R : ℝ} (hR : 4 ≤ R) :
    1 + confV0 R ≠ 0 ∧ (R : ℂ) * I * (1 - confV0 R) = 1 + confV0 R := by
  have hre : 0 < (1 + confV0 R).re := by
    rw [add_re, one_re, (confV0_re_im R).1]; have : 0 < R ^ 2 - 1 := (by nlinarith); positivity
  refine ⟨fun h ↦ by rw [h, zero_re] at hre; linarith, ?_⟩
  have hden : (R : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 + 1 ≠ 0)
  dsimp [confV0]; push_cast; field_simp; ring_nf; simp [I_sq]

private lemma confU_im_pos {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    0 < (confU R τ).im := by
  obtain ⟨h1m, hre⟩ := inv_cayley_re (mem_ball_zero_iff.mp hτ)
  rw [confU, add_im, ofReal_im, zero_add, mul_assoc, I_mul_im, re_ofReal_mul, hre]
  have : 0 < 1 - ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ, mem_ball_zero_iff.mp hτ]
  have := (confU0_props hR).2.2.2.1; have := sq_pos_of_pos (norm_pos_iff.mpr h1m); positivity

private lemma confV_sq {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    confV R τ ^ 2 = confU R τ := by
  have hu0 : confU R τ ≠ 0 := fun h ↦ by have := confU_im_pos hR hτ; simp [h] at this
  dsimp [confV]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hu0]

private lemma confV_re_im_pos {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    0 < (confV R τ).re ∧ 0 < (confV R τ).im := by
  have him := confU_im_pos hR hτ; have harg_pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have harg0 : 0 < (confU R τ).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    fun h ↦ by rw [eq_comm, Complex.arg_eq_zero_iff] at h; linarith [h.2]
  dsimp [confV]; rw [Complex.exp_re, Complex.exp_im, show (Complex.log (confU R τ) / 2).im =
    (confU R τ).arg / 2 by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_im, log_im]]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith⟩), mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith))⟩

private lemma one_add_confV_ne {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    1 + confV R τ ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [(confV_re_im_pos hR hτ).1]

private lemma confPhi_re_pos {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    0 < (confPhi R τ).re := by
  obtain ⟨_, him⟩ := confV_re_im_pos hR hτ
  have : 0 < ‖1 + confV R τ‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; nlinarith
  rw [show (confPhi R τ).re = 2 * R * (confV R τ).im / ‖1 + confV R τ‖ ^ 2 by
    dsimp [confPhi]; rw [mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      I_mul_re, Complex.div_im, ← normSq_eq_norm_sq]; simp; ring_nf]; positivity

private lemma confPhi_norm_lt {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    ‖confPhi R τ‖ < R := by
  have hR0 : 0 < R := (by linarith); dsimp [confPhi]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_I, mul_one]
  exact (mul_lt_mul_of_pos_left (by simpa [add_comm (confV R τ) 1, norm_sub_rev] using
    (cayley_props (confV_re_im_pos hR hτ).1).2.1) hR0).trans_eq (mul_one R)

private lemma confPhi_norm_le_bound {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    ‖confPhi R τ‖ ≤ 8 / R + 8 / ‖1 - τ‖ := by
  have hR0 : 0 < R := (by linarith); have hnorm_phi : ‖confPhi R τ‖ ≤ R * ‖1 - confU R τ‖ := by
    have hgt : 1 < ‖1 + confV R τ‖ :=
      (by simp [(confV_re_im_pos hR hτ).1] : 1 < (1 + confV R τ).re).trans_le (re_le_norm _)
    rw [show confPhi R τ = (R : ℂ) * I * (1 - confU R τ) / (1 + confV R τ) ^ 2 by
      dsimp [confPhi]; rw [← confV_sq hR hτ]; field_simp [one_add_confV_ne hR hτ]; ring,
      norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_I,
      mul_one]
    exact div_le_self (by positivity) (by rw [norm_pow]; nlinarith)
  have h1mτ : 0 < ‖1 - τ‖ := norm_pos_iff.mpr (inv_cayley_re (mem_ball_zero_iff.mp hτ)).1
  have hre_sub : ‖((1 - (confU0 R).re : ℝ) : ℂ)‖ ≤ 8 / R ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, show 1 - (confU0 R).re =
      8 * R ^ 2 / (R ^ 2 + 1) ^ 2 by rw [(confU0_props hR).1]; field_simp; ring,
      abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have him_le : ‖I * ((confU0 R).im : ℂ) * ((1 + τ) / (1 - τ))‖ ≤ (4 / R) * (2 / ‖1 - τ‖) := by
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (confU0_props hR).2.2.2.1.le, norm_div]
    exact mul_le_mul (confU0_props hR).2.2.2.2.2 (div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (by simp; linarith [mem_ball_zero_iff.mp hτ])) h1mτ.le)
      (by positivity) (by positivity)
  exact hnorm_phi.trans ((mul_le_mul_of_nonneg_left (le_of_eq_of_le (by
    congr 1; dsimp [confU]; push_cast; ring) ((norm_sub_le ((1 - (confU0 R).re : ℝ) : ℂ)
      _).trans (add_le_add hre_sub him_le))) hR0.le).trans_eq (by field_simp; ring))

private lemma confG_zero {R : ℝ} (hR : 4 ≤ R) : confG R 0 = 0 := by
  have hv0 : confV R 0 = confV0 R := eq_of_sq_eq_of_re_pos (by
    rw [confV_sq hR (mem_ball_self zero_lt_one), show confU R 0 = confU0 R by
      simp [confU, mul_comm I], confU0]) (confV_re_im_pos hR (mem_ball_self zero_lt_one)).1
    (by rw [(confV0_re_im R).1]; have : 0 < R ^ 2 - 1 := (by nlinarith); positivity)
  dsimp [confG]; rw [show confPhi R 0 = 1 by dsimp [confPhi]; rw [hv0, mul_div_assoc',
    div_eq_iff (confPhi_mul_eq_one_add hR).1, one_mul]; exact (confPhi_mul_eq_one_add hR).2,
    sub_self, zero_div]

private lemma confG_eq_zero_iff {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    confG R τ = 0 ↔ τ = 0 := by
  refine ⟨fun hG ↦ ?_, by rintro rfl; exact confG_zero hR⟩
  have hphi1 : confPhi R τ = 1 := sub_eq_zero.mp
    ((div_eq_zero_iff.mp hG).resolve_right (cayley_props (confPhi_re_pos hR hτ)).1)
  obtain ⟨h1pv0, hmul0⟩ := confPhi_mul_eq_one_add hR; have hv : confV R τ = confV0 R := by
    linear_combination -((div_eq_div_iff (one_add_confV_ne hR hτ) h1pv0).mp (mul_left_cancel₀
      (mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) I_ne_zero) <| hphi1.trans (by
        rw [mul_div_assoc', eq_comm, div_eq_iff h1pv0, one_mul]; exact hmul0))) / 2
  have hmob1 : (1 + τ) / (1 - τ) = 1 := mul_left_cancel₀
    (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (confU0_props hR).2.2.2.1.ne')) <| by
      have hUeq : confU R τ = ((confU0 R).re : ℂ) + I * ((confU0 R).im : ℂ) := by
        rw [← confV_sq hR hτ, hv, ← confU0, mul_comm I, re_add_im]
      dsimp [confU] at hUeq; linear_combination hUeq
  linear_combination (((div_eq_iff (inv_cayley_re (mem_ball_zero_iff.mp hτ)).1).mp hmob1).trans
    (one_mul _)) / 2

private lemma confPhi_hasDerivAt {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    ∃ φ' : ℂ, HasDerivAt (confPhi R) φ' τ ∧ φ' ≠ 0 := by
  have h1m := (inv_cayley_re (mem_ball_zero_iff.mp hτ)).1
  have hu : HasDerivAt (confU R) (I * ((confU0 R).im : ℂ) * (2 / (1 - τ) ^ 2)) τ :=
    (((((hasDerivAt_id τ).const_add 1).fun_div ((hasDerivAt_id τ).const_sub 1) h1m).congr_deriv
      (by simp; ring)).const_mul (I * ((confU0 R).im : ℂ))).const_add ((confU0 R).re : ℂ)
  have hu_ne : confU R τ ≠ 0 := fun h ↦ by have := confU_im_pos hR hτ; simp [h] at this
  have hv_ne : confV R τ ≠ 0 := Complex.exp_ne_zero _; have h1pv := one_add_confV_ne hR hτ
  let v' : ℂ := confV R τ * ((I * ((confU0 R).im : ℂ) * (2 / (1 - τ) ^ 2)) / confU R τ / 2)
  have hv : HasDerivAt (confV R) v' τ := ((((hasDerivAt_log (Or.inr
    (confU_im_pos hR hτ).ne')).comp τ hu).div_const 2).congr_deriv (by ring)).cexp
  exact ⟨(R : ℂ) * I * ((-2 * v') / (1 + confV R τ) ^ 2),
    (((hv.const_sub 1).fun_div (hv.const_add 1) h1pv).congr_deriv (by ring)).const_mul _, by
      simp [v', hv_ne, mul_eq_zero, div_eq_zero_iff, hu_ne, h1m, h1pv,
        (confU0_props hR).2.2.2.1.ne', show R ≠ 0 by linarith]⟩

private lemma confPhi_continuousOn {R : ℝ} (hR : 4 ≤ R) :
    ContinuousOn (confPhi R) (ball (0 : ℂ) 1) := fun _ hτ ↦
  (confPhi_hasDerivAt hR hτ).choose_spec.1.continuousAt.continuousWithinAt

private lemma confG_hasDerivAt {R : ℝ} (hR : 4 ≤ R) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) 1) :
    ∃ g' : ℂ, HasDerivAt (confG R) g' τ ∧ g' ≠ 0 := by
  obtain ⟨φ', hφ, hφ'_ne⟩ := confPhi_hasDerivAt hR hτ
  have h1pp := (cayley_props (confPhi_re_pos hR hτ)).1
  exact ⟨(2 * φ') / (confPhi R τ + 1) ^ 2, ((hφ.sub_const 1).fun_div (hφ.add_const 1)
    h1pp).congr_deriv (by ring),
    div_ne_zero (mul_ne_zero two_ne_zero hφ'_ne) (pow_ne_zero 2 h1pp)⟩

private lemma exists_conformal_psi {R : ℝ} (hR : 4 ≤ R) :
    ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) ∧ MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ψ 0 = 0 ∧ (∀ s ∈ ball (0 : ℂ) 1, ψ s ^ 2 = confG R (s ^ 2)) ∧
      (∀ s, ψ (-s) = -ψ s) ∧ (∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ψ s ≠ 0) := by
  obtain ⟨q, hq_diff, hq_sq⟩ := (((convex_ball (0 : ℂ) 1).isSimplyConnected
    ⟨0, mem_ball_self zero_lt_one⟩).hasHolomorphicSquareRoots
      isOpen_ball).exists_differentiableOn_sq_eq
    ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      fun τ hτ ↦ (confG_hasDerivAt hR hτ).choose_spec.1.differentiableAt.differentiableWithinAt)
    (by rintro ⟨τ, hτ, hEq⟩; rcases eq_or_ne τ 0 with rfl | hτ0
        · obtain ⟨g', hg', hg'_ne⟩ := confG_hasDerivAt hR hτ
          rw [dslope_same, hg'.deriv] at hEq; exact hg'_ne hEq
        · rw [dslope_of_ne _ hτ0, slope_def_field, confG_zero hR, sub_zero, sub_zero] at hEq
          exact hτ0 ((confG_eq_zero_iff hR hτ).mp ((div_eq_zero_iff.mp hEq).resolve_right hτ0)))
  let ψ : ℂ → ℂ := fun s ↦ s * q (s ^ 2); have hsq_map : MapsTo (fun s : ℂ ↦ s ^ 2)
    (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ ↦ sq_mem_ball
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul (hq_diff.comp (differentiableOn_id.pow 2) hsq_map)
  have hψ_sq : ∀ s ∈ ball (0 : ℂ) 1, ψ s ^ 2 = confG R (s ^ 2) := fun s hs ↦ by
    have hq' : q (s ^ 2) ^ 2 = dslope (confG R) 0 (s ^ 2) := hq_sq (hsq_map hs)
    dsimp [ψ]; rw [mul_pow, hq']
    simpa [smul_eq_mul] using sub_smul_dslope_of_zero (confG_zero hR) (s ^ 2)
  refine ⟨ψ, hψ_diff.analyticOnNhd isOpen_ball, fun s hs ↦ ?_, by simp [ψ], hψ_sq,
    fun s ↦ by simp [ψ], fun s hs ↦ ?_⟩
  · have h1 : ‖ψ s‖ ^ 2 = ‖confG R (s ^ 2)‖ := by rw [← norm_pow, hψ_sq s hs]
    have := (cayley_props (confPhi_re_pos hR (hsq_map hs))).2.1
    rw [mem_ball_zero_iff]; dsimp [confG] at h1; nlinarith [norm_nonneg (ψ s)]
  · have hnhds := isOpen_ball.mem_nhds hs.1
    obtain ⟨g', hg', hg'_ne⟩ := confG_hasDerivAt hR (hsq_map hs.1)
    have hrhs' : HasDerivAt (fun x : ℂ ↦ confG R (x ^ 2)) (g' * (↑2 * s ^ (2 - 1))) s :=
      HasDerivAt.comp (h := fun x : ℂ ↦ x ^ 2) s hg' (hasDerivAt_pow 2 s)
    have heq_deriv : 2 * ψ s * deriv ψ s = g' * (2 * s) := by
      have := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds hψ_sq)
      rw [((hψ_diff.differentiableAt hnhds).hasDerivAt.fun_pow 2).deriv, hrhs'.deriv] at this
      simpa using this
    intro h0; rw [h0, mul_zero] at heq_deriv
    exact (mul_ne_zero hg'_ne (mul_ne_zero two_ne_zero hs.2)) heq_deriv.symm

private lemma exists_preimage_confU {R : ℝ} (hR : 4 ≤ R) {u : ℂ} (hu_im : 0 < u.im) :
    ∃ τ ∈ ball (0 : ℂ) 1, confU R τ = u ∧
      1 - ‖τ‖ ^ 2 = 4 * (confU0 R).im * u.im / ‖u - conj (confU0 R)‖ ^ 2 := by
  have himU0 := (confU0_props hR).2.2.2.1
  have him_c : ((confU0 R).im : ℂ) ≠ 0 := ofReal_ne_zero.mpr himU0.ne'
  have him_ne : I * ((confU0 R).im : ℂ) ≠ 0 := mul_ne_zero I_ne_zero him_c
  set z : ℂ := (u - ((confU0 R).re : ℂ)) / (I * ((confU0 R).im : ℂ))
  have hz_re : z.re = u.im / (confU0 R).im := by
    dsimp [z]; rw [Complex.div_re]; simp [normSq_apply]; field_simp [himU0.ne']
  obtain ⟨hz1_ne, hτ_lt, h1m_z⟩ := cayley_props (by rw [hz_re]; positivity)
  set τ : ℂ := (z - 1) / (z + 1)
  have hnorm_z1 : ‖z + 1‖ ^ 2 = ‖u - conj (confU0 R)‖ ^ 2 / (confU0 R).im ^ 2 := by
    rw [show z + 1 = (u - conj (confU0 R)) / (I * ((confU0 R).im : ℂ)) by
      dsimp [z]; rw [show conj (confU0 R) = ((confU0 R).re : ℂ) - I * ((confU0 R).im : ℂ) from
        Complex.ext (by simp) (by simp)]; field_simp [him_ne, him_c]; ring, norm_div, div_pow,
      norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg himU0.le]
  refine ⟨τ, mem_ball_zero_iff.mpr hτ_lt, ?_, by
    rw [h1m_z, hz_re, hnorm_z1]; field_simp [himU0.ne']⟩
  dsimp [confU]; rw [show (1 + τ) / (1 - τ) = z by dsimp [τ]; field_simp [hz1_ne]; ring]
  dsimp [z]; rw [mul_div_cancel₀ _ him_ne]; ring

private lemma exists_preimage_confPhi {R : ℝ} (hR : 4 ≤ R) {φ : ℂ}
    (hφ_re : 0 < φ.re) (hφ_norm : ‖φ‖ ≤ R / 2) :
    ∃ τ ∈ ball (0 : ℂ) 1, ∃ u : ℂ, confPhi R τ = φ ∧ ‖u‖ ≤ 9 ∧
      (16 / 27 : ℝ) * φ.re / R ≤ u.im ∧ 0 < u.im ∧
      1 - ‖τ‖ ^ 2 = 4 * (confU0 R).im * u.im / ‖u - conj (confU0 R)‖ ^ 2 := by
  set den : ℂ := (R : ℂ) * I + φ; have hR0 : 0 < R := (by linarith)
  have hRI : ‖(R : ℂ) * I‖ = R := (by simp [abs_of_pos hR0]); have hden_lo : R / 2 ≤ ‖den‖ := by
    have := norm_sub_norm_le ((R : ℂ) * I) (-φ)
    rw [sub_neg_eq_add, norm_neg, hRI] at this; linarith
  have hden_pos : 0 < ‖den‖ := by linarith
  have hden_hi : ‖den‖ ≤ 3 * R / 2 := (norm_add_le _ _).trans (by rw [hRI]; linarith)
  set v : ℂ := ((R : ℂ) * I - φ) / den; have hv_re : v.re = (R ^ 2 - ‖φ‖ ^ 2) / ‖den‖ ^ 2 := by
    have := normSq_apply φ; rw [normSq_eq_norm_sq] at this; dsimp [v, den]
    rw [Complex.div_re, ← add_div, normSq_eq_norm_sq den]; simp; congr 1; nlinarith
  have hv_im : v.im = 2 * R * φ.re / ‖den‖ ^ 2 := by
    dsimp [v, den]; rw [Complex.div_im, ← normSq_eq_norm_sq]; simp; ring_nf
  have hv_norm : ‖v‖ ≤ 3 := ((norm_div _ _).trans_le (div_le_div₀ (by positivity)
    ((norm_sub_le _ _).trans (by rw [hRI]; linarith : ‖(R : ℂ) * I‖ + ‖φ‖ ≤ 3 * R / 2))
    (by positivity) hden_lo)).trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  set u : ℂ := v ^ 2; have hu_im : u.im = 4 * R * (R ^ 2 - ‖φ‖ ^ 2) * φ.re / ‖den‖ ^ 4 := by
    dsimp [u]; rw [sq, mul_im, hv_re, hv_im]; ring
  have hR2m_pos : 0 < R ^ 2 - ‖φ‖ ^ 2 := by nlinarith [norm_nonneg φ]
  have hu_im_pos : 0 < u.im := by rw [hu_im]; positivity
  have hu_im_ge : (16 / 27 : ℝ) * φ.re / R ≤ u.im := by
    have hR2m_nn : 0 ≤ R ^ 2 - ‖φ‖ ^ 2 := hR2m_pos.le
    have hR2m : (3 / 4 : ℝ) * R ^ 2 ≤ R ^ 2 - ‖φ‖ ^ 2 := by nlinarith [norm_nonneg φ]
    have hnum_nn : 0 ≤ 4 * R * (R ^ 2 - ‖φ‖ ^ 2) * φ.re := by positivity
    rw [hu_im]; exact (by field_simp; ring : (16 / 27 : ℝ) * φ.re / R =
      4 * R * ((3 / 4) * R ^ 2) * φ.re / (3 * R / 2) ^ 4).trans_le (div_le_div₀ hnum_nn
      (by gcongr) (pow_pos hden_pos 4) (pow_le_pow_left₀ (norm_nonneg _) hden_hi 4))
  obtain ⟨τ, hτ_ball, hUτ, h1mτ⟩ := exists_preimage_confU hR hu_im_pos
  have hVτ : confV R τ = v := eq_of_sq_eq_of_re_pos (by rw [confV_sq hR hτ_ball, hUτ])
    (confV_re_im_pos hR hτ_ball).1 (by rw [hv_re]; positivity)
  have hPhiτ : confPhi R τ = φ := by
    have hRI' : (R : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hR0.ne') I_ne_zero
    have hden' : (R : ℂ) * I + φ ≠ 0 := norm_pos_iff.mp hden_pos
    dsimp [confPhi]; rw [hVτ]; dsimp [v, den]; rw [one_sub_div hden', one_add_div hden',
      div_div_div_cancel_right₀ hden', show (R : ℂ) * I + φ - ((R : ℂ) * I - φ) = 2 * φ by ring,
      show (R : ℂ) * I + φ + ((R : ℂ) * I - φ) = 2 * ((R : ℂ) * I) by ring,
      mul_div_mul_left _ _ two_ne_zero, mul_div_cancel₀ _ hRI']
  exact ⟨τ, hτ_ball, u, hPhiτ, by dsimp [u]; rw [norm_pow]; nlinarith [norm_nonneg v],
    hu_im_ge, hu_im_pos, h1mτ⟩

private lemma exists_preimage_confG {R : ℝ} (hR : 4 ≤ R) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0)
    (hphi : ‖(1 + w) / (1 - w)‖ ≤ R / 2) (h1mw : ‖1 - w‖ ≤ 8 / R) : ∃ τ ∈ ball (0 : ℂ) 1 \ {0},
      confG R τ = w ∧ (1 / 900 : ℝ) * (1 - ‖w‖ ^ 2) ≤ 1 - ‖τ‖ ^ 2 := by
  obtain ⟨hne, hφ_re⟩ := inv_cayley_re (mem_ball_zero_iff.mp hw)
  set φ : ℂ := (1 + w) / (1 - w); have hR0 : 0 < R := by linarith
  have hφ_re_pos : 0 < φ.re := hφ_re ▸ div_pos
    (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  obtain ⟨τ, hτ_ball, u, hPhiτ, hu_norm, hu_im_ge, hu_im_pos, h1mτ_sq⟩ :=
    exists_preimage_confPhi hR hφ_re_pos hphi
  have hGτ : confG R τ = w := by dsimp [confG]; rw [hPhiτ]; dsimp [φ]; field_simp [hne]; ring
  have h1mw_le : 1 - ‖w‖ ^ 2 ≤ 64 * φ.re / R ^ 2 := by
    have hsq : ‖1 - w‖ ^ 2 ≤ (8 / R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1mw 2
    rw [show 1 - ‖w‖ ^ 2 = φ.re * ‖1 - w‖ ^ 2 from
      (div_eq_iff (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne').mp hφ_re.symm]
    exact (mul_le_mul_of_nonneg_left hsq hφ_re_pos.le).trans_eq (by ring)
  have hu0_pos := (confU0_props hR).2.2.2.1; have := (confU0_props hR).2.2.2.2.1
  have h1 : (16 / 225 : ℝ) * φ.re / R ^ 2 ≤ 4 * (confU0 R).im * u.im / 100 :=
    (by field_simp; ring : (16 / 225 : ℝ) * φ.re / R ^ 2 =
      4 * (3 / R) * ((16 / 27 : ℝ) * φ.re / R) / 100).trans_le (by gcongr)
  have hpos_den : 0 < ‖u - conj (confU0 R)‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.im (sub_eq_zero.mp h); rw [Complex.conj_im] at this; linarith
  have h100 : ‖u - conj (confU0 R)‖ ^ 2 ≤ 100 := (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le u _).trans (show ‖u‖ + ‖conj (confU0 R)‖ ≤ 10 by
      rw [Complex.norm_conj, (confU0_props hR).2.2.1]; linarith)) 2).trans_eq (by norm_num)
  exact ⟨τ, ⟨hτ_ball, fun h0 ↦ hw0 (by rw [← hGτ, h0, confG_zero hR])⟩, hGτ, h1mτ_sq ▸
    ((mul_le_mul_of_nonneg_left h1mw_le (by norm_num : (0 : ℝ) ≤ 1 / 900)).trans_eq
      (by ring)).trans (h1.trans (div_le_div_of_nonneg_left (by positivity) hpos_den h100))⟩

/-! ### 4. Circle Average Bound for the Conformal Auxiliary Function -/
private lemma log_gt_one_of_four_le {R : ℝ} (hR : 4 ≤ R) : 1 < Real.log R :=
  ((Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])).trans_le
    (Real.log_le_log (by norm_num) hR)

private lemma continuous_norm_confPhi_circle {R r : ℝ} (hR : 4 ≤ R) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ ‖confPhi R (circleMap 0 r θ)‖) := by
  have hb (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
  exact continuous_iff_continuousAt.mpr fun θ ↦ ((confPhi_continuousOn hR _ (hb θ)).continuousAt
    (isOpen_ball.mem_nhds (hb θ)) |>.comp (continuous_circleMap 0 r).continuousAt).norm

private lemma circleAverage_comp_sq (g : ℂ → ℝ)
    (hg : ∀ r, 0 ≤ r → r < 1 → Continuous (fun θ : ℝ ↦ g (circleMap 0 r θ)))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun s ↦ g (s ^ 2)) 0 ρ = Real.circleAverage g 0 (ρ ^ 2) := by
  have hint (a b : ℝ) : IntervalIntegrable (fun x ↦ g (circleMap 0 (ρ ^ 2) x)) volume a b :=
    (hg (ρ ^ 2) (sq_nonneg ρ) (by nlinarith)).intervalIntegrable a b
  have h4 : (2 * π : ℝ) + 2 * π = 4 * π := by ring
  have hper : ∫ x in 2 * π..4 * π, g (circleMap 0 (ρ ^ 2) x) =
      ∫ x in (0 : ℝ)..2 * π, g (circleMap 0 (ρ ^ 2) x) := by
    simpa [h4] using Function.Periodic.intervalIntegral_add_eq (f := fun x ↦
      g (circleMap 0 (ρ ^ 2) x)) (T := 2 * π) (fun _ ↦ by dsimp only; rw [periodic_circleMap])
      (2 * π) 0
  rw [Real.circleAverage_def, Real.circleAverage_def]
  simp_rw [circleMap_zero_pow, Nat.cast_ofNat]
  rw [intervalIntegral.integral_comp_mul_left (f := fun t ↦ g (circleMap 0 (ρ ^ 2) t))
    two_ne_zero, mul_zero, show (2 : ℝ) * (2 * π) = 4 * π by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * π)) (hint (2 * π) (4 * π)),
    hper]; simp only [smul_eq_mul]; ring

private lemma norm_one_sub_circleMap_ge {r θ : ℝ} (hr : 1 / 4 ≤ r) (hθ : θ ∈ Icc (-π) π) :
    |θ| / π ≤ ‖1 - circleMap 0 r θ‖ := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_add (θ / 2) (θ / 2); rw [add_halves] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq : ‖1 - circleMap 0 r θ‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [sub_re, one_re, circleMap_zero_re,
      sub_im, one_im, zero_sub, circleMap_zero_im]; nlinarith [hcos, Real.sin_sq_add_cos_sq θ]
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ ‖1 - circleMap 0 r θ‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
  refine le_trans ?_ (abs_le.mpr (abs_le_of_sq_le_sq' hsin_sq (norm_nonneg _)))
  rw [show |θ| / π = 2 / π * (|θ| / 2) by field_simp [Real.pi_ne_zero]]
  refine (Real.mul_le_sin (by positivity) (by linarith [abs_le.mpr hθ])).trans ?_
  rcases le_total 0 θ with h | h <;> [simpa [abs_of_nonneg h] using le_abs_self _;
    simpa [abs_of_nonpos h, neg_div] using neg_le_abs _]

private lemma circleAverage_norm_confPhi_le {R r : ℝ} (hR : 4 ≤ R) (hr0 : 1 / 4 ≤ r)
    (hr1 : r < 1) : Real.circleAverage (fun τ ↦ ‖confPhi R τ‖) 0 r ≤ 16 * Real.log R := by
  have hr_pos : 0 < r := by linarith
  have hball (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr1
  have hcont := continuous_norm_confPhi_circle hR hr_pos.le hr1
  by_cases hR16 : R ≤ 16
  · have hmono := Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable hr_pos.le
      ((confPhi_continuousOn hR).norm.mono fun z hz ↦ by
        rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; linarith)) fun z hz ↦
      (confPhi_norm_lt hR (mem_ball_zero_iff.mpr <| by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hz; linarith)).le
    nlinarith [log_gt_one_of_four_le hR]
  · push Not at hR16; set δ : ℝ := 8 * π / R; have hδ_pos : 0 < δ := by positivity
    have hδ_lt_pi : δ < π := by dsimp [δ]; rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    let M : ℝ → ℝ := fun θ ↦ ‖confPhi R (circleMap 0 r θ)‖
    have hint (a b : ℝ) : IntervalIntegrable M volume a b := hcont.intervalIntegrable a b
    have hmid : ∫ θ in (-δ)..δ, M θ ≤ 16 * π := (intervalIntegral.integral_mono_on (by linarith)
      (hint (-δ) δ) intervalIntegrable_const fun θ _ ↦ (confPhi_norm_lt hR (hball θ)).le).trans_eq
      <| by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [δ]; field_simp
        [show R ≠ 0 by linarith]; ring
    have hci2 : IntervalIntegrable (fun θ : ℝ ↦ 8 * π * θ⁻¹) volume δ π :=
      ContinuousOn.intervalIntegrable fun θ hθ ↦ (continuousAt_inv₀ (by
        rw [uIcc_of_le hδ_lt_pi.le] at hθ; linarith [hθ.1])).continuousWithinAt.const_mul _
    have hpos_int : ∫ θ in δ..π, (8 / R + 8 * π * θ⁻¹) ≤ π + 8 * π * Real.log R := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hci2,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hδ_pos Real.pi_pos]
      nlinarith [Real.pi_pos, mul_le_of_le_one_right (by linarith : 0 ≤ π - δ)
        ((div_le_one (by linarith)).mpr (by linarith : 8 ≤ R)), Real.log_le_log (by positivity)
        (by rw [show π / δ = R / 8 by dsimp [δ]; field_simp [Real.pi_ne_zero]]; linarith :
          π / δ ≤ R)]
    have hside : ∀ σ : ℝ, |σ| = 1 → ∫ θ in δ..π, M (σ * θ) ≤ π + 8 * π * Real.log R :=
      fun σ hσ ↦ (intervalIntegral.integral_mono_on hδ_lt_pi.le ((hcont.comp
        (continuous_const.mul continuous_id)).intervalIntegrable δ π)
        (intervalIntegrable_const.add hci2) fun θ hθ ↦ by
          have hθ_pos : 0 < θ := by linarith [hθ.1]
          have hη_abs : |σ * θ| = θ := by rw [abs_mul, hσ, one_mul, abs_of_pos hθ_pos]
          exact (confPhi_norm_le_bound hR (hball (σ * θ))).trans (add_le_add_right
            ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (hη_abs ▸
              norm_one_sub_circleMap_ge hr0 (abs_le.mp (hη_abs ▸ hθ.2)))).trans_eq
              (by field_simp)) _)).trans hpos_int
    have hright := hside 1 (by norm_num); simp only [one_mul] at hright
    have hleft : ∫ θ in (-π)..(-δ), M θ ≤ π + 8 * π * Real.log R := by
      rw [← intervalIntegral.integral_comp_neg (a := δ) (b := π) (f := M)]
      simpa using hside (-1) (by norm_num)
    have havg : Real.circleAverage (fun τ ↦ ‖confPhi R τ‖) 0 r ≤ 9 + 8 * Real.log R := by
      rw [Real.circleAverage_def, smul_eq_mul]
      have hshift : ∫ θ in (0 : ℝ)..2 * π, M θ = ∫ θ in (-π)..π, M θ := by
        simpa [show (-π : ℝ) + 2 * π = π by ring] using (Function.Periodic.intervalIntegral_add_eq
          (f := M) (T := 2 * π) (fun _ ↦ by dsimp [M]; rw [periodic_circleMap]) (-π) 0).symm
      refine (mul_le_mul_of_nonneg_left (by
        rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (hint (-π) δ) (hint δ π),
          ← intervalIntegral.integral_add_adjacent_intervals (hint (-π) (-δ)) (hint (-δ) δ)]
        linarith : ∫ θ in (0 : ℝ)..2 * π, M θ ≤ 18 * π + 16 * π * Real.log R)
        (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero]; ring)
    linarith [((Real.lt_log_iff_exp_lt (by linarith : 0 < R)).mpr (by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]) : 2 < Real.log R)]

/-! ### 5. Outer-Disk Bound, Main Zero-Sum Theorems, and Explicit Witness -/
private lemma log_ratio_ge_half_one_sub {x ρ : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hρ : (1 + x) / 2 ≤ ρ) : (1 - x) / 2 ≤ Real.log (ρ * x⁻¹) := by
  have h5 : (1 - x) / (1 + x) ≤ Real.log ((1 + x) / (2 * x)) := by
    rw [← inv_div (2 * x) (1 + x), Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * x / (1 + x)),
      (by field_simp [show 1 + x ≠ 0 by linarith]; ring :
        2 * x / (1 + x) - 1 = -((1 - x) / (1 + x)))]
  exact (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith : 1 + x ≤ 2)).trans
    (h5.trans <| by rw [← div_eq_mul_inv]; exact Real.log_le_log (by positivity) <|
      (div_div (1 + x) 2 x).symm ▸ div_le_div_of_nonneg_right hρ (by positivity))

private lemma outer_preimage {k : ℕ} {ψ : ℂ → ℂ} {ζ : ℂ} (hk1 : 1 ≤ k)
    (hζ_ball : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0)
    (hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖1 - ζ ^ 2‖ / 4)
    (hhi : ‖1 - ζ ^ 2‖ / 4 ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hψ_sq : ∀ s ∈ ball (0 : ℂ) 1, ψ s ^ 2 = confG ((2 : ℝ) ^ (k + 1)) (s ^ 2))
    (hψ_odd : ∀ s, ψ (-s) = -ψ s) :
    ∃ s ∈ ball (0 : ℂ) 1 \ {0}, ψ s = ζ ∧ 1 - ‖ζ‖ ≤ 3600 * (1 - ‖s‖) := by
  let R : ℝ := (2 : ℝ) ^ (k + 1); have hζ1 := mem_ball_zero_iff.mp hζ_ball
  have hR4 : 4 ≤ R :=
    (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hRinv : (2 : ℝ) ^ (-(k + 1 : ℤ)) = R⁻¹ := by
    dsimp [R]; rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h1mw : ‖1 - ζ ^ 2‖ ≤ 8 / R := by
    linarith [show 4 * (2 : ℝ) ^ (-(k : ℤ)) = 8 / R by
      rw [show -(k : ℤ) = 1 + -(k + 1 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one, hRinv]
      ring]
  have hphi_le : ‖(1 + ζ ^ 2) / (1 - ζ ^ 2)‖ ≤ R / 2 := by
    rw [norm_div]; exact (div_le_div₀ (by norm_num) ((norm_add_le (1 : ℂ) (ζ ^ 2)).trans
      (by simp; nlinarith [norm_nonneg ζ] : ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ ≤ 2)) (by positivity)
      (by linarith : 4 * (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ ‖1 - ζ ^ 2‖)).trans_eq
      (by rw [hRinv]; field_simp; ring)
  obtain ⟨τ, hτ_mem, hGτ, hdist⟩ :=
    exists_preimage_confG hR4 (sq_mem_ball hζ_ball) (pow_ne_zero 2 hζ0) hphi_le h1mw
  set s₀ : ℂ := Complex.exp (Complex.log τ / 2); have hs₀_sq : s₀ ^ 2 = τ := by
    dsimp [s₀]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hτ_mem.2]
  have hs₀_ball : s₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <| by
    have := mem_ball_zero_iff.mp hτ_mem.1
    nlinarith [norm_nonneg s₀, show ‖s₀‖ ^ 2 = ‖τ‖ by rw [← norm_pow, hs₀_sq]]
  obtain ⟨s, hs_ball, hs_sq, hψs⟩ : ∃ s ∈ ball (0 : ℂ) 1, s ^ 2 = τ ∧ ψ s = ζ :=
    ((mul_eq_zero.mp (by linear_combination (by rw [hψ_sq s₀ hs₀_ball, hs₀_sq, hGτ] :
        ψ s₀ ^ 2 = ζ ^ 2) : (ψ s₀ - ζ) * (ψ s₀ + ζ) = 0)).imp sub_eq_zero.mp
      eq_neg_of_add_eq_zero_left).elim (fun h ↦ ⟨s₀, hs₀_ball, hs₀_sq, h⟩) fun h ↦
        ⟨-s₀, by simpa [mem_ball_zero_iff] using hs₀_ball, by rw [neg_sq, hs₀_sq],
          by rw [hψ_odd, h, neg_neg]⟩
  have h1 : 1 - ‖ζ‖ ≤ 1 - ‖ζ ^ 2‖ ^ 2 := by
    have hpoly : 0 ≤ ‖ζ‖ * (1 + ‖ζ‖ + ‖ζ‖ ^ 2) := by positivity
    rw [norm_pow]; linarith [mul_nonneg (sub_nonneg.mpr hζ1.le) hpoly]
  have h2 : 1 - ‖τ‖ ^ 2 ≤ 4 * (1 - ‖s‖) := by
    have := mem_ball_zero_iff.mp hτ_mem.1; have := mem_ball_zero_iff.mp hs_ball
    nlinarith [norm_nonneg τ, norm_nonneg s, sq_nonneg (1 - ‖τ‖), sq_nonneg (1 - ‖s‖),
      show ‖s‖ ^ 2 = ‖τ‖ by rw [← norm_pow, hs_sq]]
  exact ⟨s, ⟨hs_ball, fun h0 ↦ hτ_mem.2 (by rw [← hs_sq, Set.mem_singleton_iff.mp h0]; norm_num)⟩,
    hψs, by linarith⟩

private lemma outer_circleAverage_le {R K ρ : ℝ} (hR4 : 4 ≤ R) (hK : 0 ≤ K) (hρ34 : 3 / 4 ≤ ρ)
    (hρ_lt1 : ρ < 1) {f ψ : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1))
    (hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hψ_sq : ∀ s ∈ ball (0 : ℂ) 1, ψ s ^ 2 = confG R (s ^ 2))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖) :
    Real.circleAverage (fun z ↦ Real.log ‖(f ∘ ψ) z‖) 0 ρ ≤ (17 / 2 : ℝ) * K * Real.log R := by
  have hρ_pos : 0 < ρ := (by linarith); have hcl := closedBall_abs_subset_ball hρ_pos hρ_lt1
  have hphi_cont : ContinuousOn (fun s : ℂ ↦ ‖confPhi R (s ^ 2)‖) (sphere (0 : ℂ) ρ) :=
    ((confPhi_continuousOn hR4).comp (continuousOn_pow 2) fun z hz ↦ sq_mem_ball
      (hcl (sphere_subset_closedBall (by simpa [abs_of_pos hρ_pos] using hz :
        z ∈ sphere (0 : ℂ) |ρ|)))).norm
  have hmono := Real.circleAverage_mono (((hf.comp hψ_an hψ_maps).mono hcl).mono
    sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    (ContinuousOn.circleIntegrable hρ_pos.le
      (continuousOn_const.mul (continuousOn_const.add hphi_cont))) fun z hz ↦ by
      have hz_b := hcl (sphere_subset_closedBall
        (by simpa [abs_of_pos hρ_pos] using hz : z ∈ sphere (0 : ℂ) |ρ|))
      have h1m_id : 1 - ψ z ^ 2 = 2 / (confPhi R (z ^ 2) + 1) := by
        rw [hψ_sq z hz_b]; dsimp [confG]
        field_simp [(cayley_props (confPhi_re_pos hR4 (sq_mem_ball hz_b))).1]; ring
      calc Real.log ‖(f ∘ ψ) z‖ ≤ K * ‖ψ z‖ / ‖1 - ψ z ^ 2‖ := hbound (ψ z) (hψ_maps hz_b)
        _ ≤ K * 1 / ‖1 - ψ z ^ 2‖ := by gcongr; exact (mem_ball_zero_iff.mp (hψ_maps hz_b)).le
        _ = (K / 2) * ‖1 + confPhi R (z ^ 2)‖ := by rw [mul_one, div_eq_mul_inv, h1m_id,
          norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, inv_div, add_comm]; ring
        _ ≤ (K / 2) * (1 + ‖confPhi R (z ^ 2)‖) := by gcongr; simpa using norm_add_le (1 : ℂ) _
  have hlin : Real.circleAverage (fun s ↦ (K / 2) * (1 + ‖confPhi R (s ^ 2)‖)) 0 ρ =
      (K / 2) * (1 + Real.circleAverage (fun s ↦ ‖confPhi R (s ^ 2)‖) 0 ρ) := by
    simp_rw [← smul_eq_mul]; rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_add
      (ContinuousOn.circleIntegrable hρ_pos.le continuousOn_const)
      (ContinuousOn.circleIntegrable hρ_pos.le hphi_cont), Real.circleAverage_const, smul_eq_mul]
  have hcomp := circleAverage_comp_sq (fun τ ↦ ‖confPhi R τ‖)
    (fun _ ↦ continuous_norm_confPhi_circle hR4) hρ_pos.le hρ_lt1
  change Real.circleAverage (fun z ↦ Real.log ‖(f ∘ ψ) z‖) 0 ρ ≤
    Real.circleAverage (fun s ↦ (K / 2) * (1 + ‖confPhi R (s ^ 2)‖)) 0 ρ at hmono
  rw [hlin, hcomp] at hmono
  have hphi_avg := circleAverage_norm_confPhi_le (r := ρ ^ 2) hR4 (by nlinarith) (by nlinarith)
  nlinarith [log_gt_one_of_four_le hR4, hmono.trans (by gcongr :
    (K / 2) * (1 + Real.circleAverage (fun τ ↦ ‖confPhi R τ‖) 0 (ρ ^ 2)) ≤
      (K / 2) * (1 + 16 * Real.log R))]

private lemma sum_blaschke_outer_le {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 ≤ K)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖)
    (S : Finset ℂ) (hS : ∀ ζ ∈ S, ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ 1 / 2 < ‖ζ‖) :
    ∑ ζ ∈ S, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε ≤
      (489600 * Real.log 2 / (1 - (2 : ℝ) ^ (-ε)) ^ 2) * K := by
  have hr_pos : 0 < (2 : ℝ) ^ (-ε) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt := two_rpow_neg_lt_one hε0
  let term (ζ : ℂ) : ℝ := (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε
  let F : ℕ → ℝ := fun k ↦ 489600 * Real.log 2 * K * ((k : ℝ) + 1) * ((2 : ℝ) ^ (-ε)) ^ k
  refine sum_le_sum_dyadic S (fun ζ ↦ ‖1 - ζ ^ 2‖ / 4) term (fun ζ hζ ↦
    let ⟨_, _⟩ := norm_one_sub_sq_bounds (mem_ball_zero_iff.mp (hS ζ hζ).1.1)
    ⟨by positivity, by linarith⟩) (fun ζ hζ ↦ by
      have := sub_nonneg.mpr (mem_ball_zero_iff.mp (hS ζ hζ).1.1).le; dsimp [term]; positivity)
    F (fun k hk1 ↦ ?_) (by positivity) fun N ↦ ?_
  · set E := S.filter fun ζ ↦
      (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖1 - ζ ^ 2‖ / 4 ∧ ‖1 - ζ ^ 2‖ / 4 ≤ (2 : ℝ) ^ (-(k : ℤ))
    rcases E.eq_empty_or_nonempty with hE | hEne
    · rw [hE, Finset.sum_empty]; dsimp [F]; positivity
    let R : ℝ := (2 : ℝ) ^ (k + 1); have hR4 : 4 ≤ R := (by norm_num : (4 : ℝ) = 2 ^ 2) ▸
      pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨ψ, hψ_an, hψ_maps, hψ0, hψ_sq, hψ_odd, hψ_deriv⟩ := exists_conformal_psi hR4
    have hpre (ζ) (hζ : ζ ∈ E) := let hζf := Finset.mem_filter.mp hζ; let hζS := hS ζ hζf.1
      outer_preimage hk1 hζS.1.1 hζS.1.2 hζf.2.1 hζf.2.2 hψ_sq hψ_odd
    let sFun : ℂ → ℂ := fun ζ ↦ if h : ζ ∈ E then (hpre ζ h).choose else 0
    have hsFun (ζ) (hζ : ζ ∈ E) := (by dsimp only [sFun]; split_ifs; exact (hpre ζ hζ).choose_spec
      : sFun ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ ψ (sFun ζ) = ζ ∧ 1 - ‖ζ‖ ≤ 3600 * (1 - ‖sFun ζ‖))
    let mImgs := E.image (fun ζ ↦ ‖sFun ζ‖)
    let ρ : ℝ := max (3 / 4) ((1 + mImgs.max' (hEne.image _)) / 2)
    have hρ_lt1 : ρ < 1 := max_lt (by norm_num) <| by
      obtain ⟨ζ₀, hζ₀, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem mImgs (hEne.image _))
      linarith [hEq, mem_ball_zero_iff.mp (hsFun ζ₀ hζ₀).1.1]
    have hρ_ge : ∀ ζ ∈ E, (1 + ‖sFun ζ‖) / 2 ≤ ρ := fun ζ hζ ↦ le_max_of_le_right
      (by linarith [Finset.le_max' mImgs _ (Finset.mem_image_of_mem _ hζ)])
    have hjensen := jensen_sub_sum_le (hf.comp hψ_an hψ_maps) (by simp [hψ0, hf0])
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hρ_lt1 (E.image sFun) fun u hu ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp hu
        have := hρ_ge ζ hζ; have := mem_ball_zero_iff.mp (hsFun ζ hζ).1.1
        exact ⟨mem_closedBall_zero_iff.mpr (by linarith), (hsFun ζ hζ).1.2⟩
    have hord : ∑ ζ ∈ E, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) ≤ 7200 * ∑ u ∈ E.image sFun,
        (analyticOrderNatAt (f ∘ ψ) u : ℝ) * Real.log (ρ * ‖u‖⁻¹) := by
      rw [Finset.sum_image fun x hx y hy h ↦ by rw [← (hsFun x hx).2.1, ← (hsFun y hy).2.1, h],
        Finset.mul_sum]; refine Finset.sum_le_sum fun ζ hζ ↦ ?_; have hmem := (hsFun ζ hζ).1
      have hc := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (hψ_an _ hmem.1) (hψ_deriv _ hmem)
      rw [(hsFun ζ hζ).2.1] at hc; simp only [analyticOrderNatAt, hc]
      have hdiff : 1 - ‖ζ‖ ≤ 7200 * Real.log (ρ * ‖sFun ζ‖⁻¹) := by
        linarith [(hsFun ζ hζ).2.2, log_ratio_ge_half_one_sub
          (norm_pos_iff.mpr hmem.2) (mem_ball_zero_iff.mp hmem.1) (hρ_ge ζ hζ)]
      exact (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)).trans_eq (by ring)
    have hpoint : ∑ ζ ∈ E, term ζ ≤
        8 * ((2 : ℝ) ^ (-ε)) ^ k * ∑ ζ ∈ E, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ζ hζ ↦ ?_
      have hζf := Finset.mem_filter.mp hζ; have hζS := hS ζ hζf.1
      have h1mζ : 0 ≤ 1 - ‖ζ‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hζS.1.1).le
      have hinv : (‖ζ‖ ^ ε)⁻¹ ≤ 2 := (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num)
        hζS.2.le hε0.le)).trans ((by rw [one_div, Real.inv_rpow (by norm_num), inv_inv] :
          ((1 / 2 : ℝ) ^ ε)⁻¹ = (2 : ℝ) ^ ε) ▸ two_rpow_le_two hε1.le)
      have hnum : ‖1 - ζ ^ 2‖ ^ ε ≤ 4 * ((2 : ℝ) ^ (-ε)) ^ k :=
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith [hζf.2.2] :
            ‖1 - ζ ^ 2‖ ≤ 4 * (2 : ℝ) ^ (-(k : ℤ))) hε0.le).trans <| by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul
            (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show (↑(-(k : ℤ)) : ℝ) * ε = -ε * (k : ℝ) by push_cast; ring]
          exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
            hε1.le).trans_eq (Real.rpow_one 4)) (Real.rpow_nonneg (by norm_num) _)
      dsimp [term]; rw [div_eq_mul_inv]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hnum
        (by positivity)) hinv (by positivity) (by positivity)).trans_eq (by ring)
    refine (hpoint.trans (mul_le_mul_of_nonneg_left ((hord.trans (mul_le_mul_of_nonneg_left
      (hjensen.trans (outer_circleAverage_le hR4 hK (le_max_left _ _) hρ_lt1 hf hψ_an hψ_maps
        hψ_sq hbound)) (by norm_num))) : ∑ ζ ∈ E, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) ≤
      7200 * (17 / 2 * K * Real.log R)) (by positivity))).trans_eq ?_
    rw [show Real.log R = ((k : ℝ) + 1) * Real.log 2 by
      dsimp [R]; rw [Real.log_pow]; push_cast; ring]; dsimp [F]; ring
  · have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hsum12 : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * ((2 : ℝ) ^ (-ε)) ^ k)
        (1 / (1 - (2 : ℝ) ^ (-ε)) ^ 2) := by
      simpa [add_mul, one_mul, show (2 : ℝ) ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) ^ 2 +
          (1 - (2 : ℝ) ^ (-ε))⁻¹ = 1 / (1 - (2 : ℝ) ^ (-ε)) ^ 2 by
          field_simp [(sub_pos.mpr hr_lt).ne']; ring] using
        (hasSum_coe_mul_geometric_of_norm_lt_one ((Real.norm_of_nonneg hr_pos.le).trans_lt
          hr_lt : ‖(2 : ℝ) ^ (-ε)‖ < 1)).add (hasSum_geometric_of_lt_one hr_pos.le hr_lt)
    exact (le_of_eq_of_le (by dsimp [F]; rw [Finset.mul_sum]; congr 1; ext; ring)
      (mul_le_mul_of_nonneg_left ((hsum12.summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
        hsum12.tsum_eq) (by positivity : 0 ≤ 489600 * Real.log 2 * K))).trans_eq (by ring)

/-- **Hansmann--Katriel / Borichev--Golinskii--Kupin Non-Radial Blaschke Bound**: for
`ε ∈ (0, 1)` and `K ≥ 0`, there is `C > 0` (depending only on `ε`) such that any analytic `f`
on `Metric.ball 0 1` with `f 0 = 1` and `Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖` satisfies
the weighted zero-sum bound over any finite `S ⊆ Metric.ball 0 1 \ {0}` of zeros of `f`. -/
theorem sum_blaschke_nonRadial_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {K : ℝ}, 0 ≤ K → ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) → f 0 = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖) →
      ∀ S : Finset ℂ, (∀ ζ ∈ S, ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ f ζ = 0) →
        ∑ ζ ∈ S, (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε ≤
          C * K := by
  refine ⟨96 / (7 * Real.log (3 / 2)) * (1 - (2 : ℝ) ^ (-(1 - ε)))⁻¹ +
      489600 * Real.log 2 / (1 - (2 : ℝ) ^ (-ε)) ^ 2,
    add_pos (mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
      (inv_pos.mpr (sub_pos.mpr (two_rpow_neg_lt_one (sub_pos.mpr hε1)))))
      (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
        (sq_pos_of_pos (sub_pos.mpr (two_rpow_neg_lt_one hε0)))),
    fun {K} hK {f} hf hf0 hbound S hS ↦ ?_⟩
  linarith [(Finset.sum_filter_add_sum_filter_not S (fun ζ ↦ ‖ζ‖ ≤ 1 / 2) fun ζ ↦
      (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε).symm,
    sum_blaschke_inner_le hε0 hε1 hK hf hf0 hbound (S.filter fun ζ ↦ ‖ζ‖ ≤ 1 / 2)
      (fun ζ hζ ↦ let h := Finset.mem_filter.mp hζ; ⟨(hS ζ h.1).1, h.2⟩),
    sum_blaschke_outer_le hε0 hε1 hK hf hf0 hbound (S.filter fun ζ ↦ ¬(‖ζ‖ ≤ 1 / 2))
      (fun ζ hζ ↦ let h := Finset.mem_filter.mp hζ; ⟨(hS ζ h.1).1, not_le.mp h.2⟩)]

/-- Summability and `tsum` form of `Complex.sum_blaschke_nonRadial_le` over the full zero set
`{ζ : ℂ // ζ ∈ Metric.ball 0 1 \ {0} ∧ f ζ = 0}`. -/
theorem summable_and_tsum_blaschke_nonRadial_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {K : ℝ}, 0 ≤ K → ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) → f 0 = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖) →
      Summable (fun ζ : {ζ : ℂ // ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ f ζ = 0} ↦
        (analyticOrderNatAt f ζ.1 : ℝ) * (1 - ‖ζ.1‖) * ‖1 - ζ.1 ^ 2‖ ^ ε / ‖ζ.1‖ ^ ε) ∧
      (∑' ζ : {ζ : ℂ // ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ f ζ = 0},
        (analyticOrderNatAt f ζ.1 : ℝ) * (1 - ‖ζ.1‖) * ‖1 - ζ.1 ^ 2‖ ^ ε / ‖ζ.1‖ ^ ε) ≤
          C * K := by
  obtain ⟨C, hC, hsum⟩ := sum_blaschke_nonRadial_le hε0 hε1
  refine ⟨C, hC, fun {K} hK {f} hf hf0 hbound ↦ ?_⟩
  let Z := {ζ : ℂ // ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ f ζ = 0}
  let w (ζ : ℂ) : ℝ := (analyticOrderNatAt f ζ : ℝ) * (1 - ‖ζ‖) * ‖1 - ζ ^ 2‖ ^ ε / ‖ζ‖ ^ ε
  have hg_nn : 0 ≤ fun ζ : Z ↦ w ζ.1 := fun ζ ↦ by
    have := sub_nonneg.mpr (mem_ball_zero_iff.mp ζ.2.1.1).le; dsimp [w]; positivity
  have hfin (u : Finset Z) : ∑ ζ ∈ u, w ζ.1 ≤ C * K := by classical
    rw [← Finset.sum_image (f := w) fun x _ y _ hxy ↦ Subtype.ext hxy]
    exact hsum hK hf hf0 hbound (u.image Subtype.val) fun ζ hζ ↦
      let ⟨z, _, hz⟩ := Finset.mem_image.mp hζ; hz ▸ z.2
  exact ⟨summable_of_sum_le hg_nn hfin, Real.tsum_le_of_sum_le hg_nn hfin⟩

/-- Infinite-series Blaschke-type zero-sum bound over zeros of `f` in `Metric.ball 0 1 \ {0}`. -/
theorem tsum_blaschke_nonRadial_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {K : ℝ}, 0 ≤ K → ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) → f 0 = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ K * ‖z‖ / ‖1 - z ^ 2‖) →
      (∑' ζ : {ζ : ℂ // ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ f ζ = 0},
        (analyticOrderNatAt f ζ.1 : ℝ) * (1 - ‖ζ.1‖) * ‖1 - ζ.1 ^ 2‖ ^ ε / ‖ζ.1‖ ^ ε) ≤ C * K :=
  let ⟨C, hC, h⟩ := summable_and_tsum_blaschke_nonRadial_le hε0 hε1
  ⟨C, hC, fun {_} hK {_} hf hf0 hbound ↦ (h hK hf hf0 hbound).2⟩

/-- Explicit witness `f z = (1 - 2 * z) / (1 - z / 2)`: analytic on `Metric.ball 0 1`,
`f 0 = 1`, simple zero at `1 / 2`, and `Real.log ‖f z‖ ≤ 6 * ‖z‖ / ‖1 - z ^ 2‖`. -/
theorem blaschke_nonRadial_witness_half : let f : ℂ → ℂ := fun z ↦ (1 - 2 * z) / (1 - z / 2)
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) ∧ f 0 = 1 ∧ (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} ∧
    f (1 / 2 : ℂ) = 0 ∧ analyticOrderNatAt f (1 / 2 : ℂ) = 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1, Real.log ‖f z‖ ≤ 6 * ‖z‖ / ‖1 - z ^ 2‖) := by
  intro f; have hden_pos : ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 < ‖1 - z / 2‖ := fun z hz ↦ by
    have := norm_sub_norm_le (1 : ℂ) (z / 2)
    rw [norm_one, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
    linarith [mem_ball_zero_iff.mp hz]
  have hden_ne (z) (hz : z ∈ ball (0 : ℂ) 1) := norm_pos_iff.mp (by linarith [hden_pos z hz])
  have hord : analyticOrderNatAt f (1 / 2 : ℂ) = 1 := by
    let g : ℂ → ℂ := fun z ↦ (-2 : ℂ) / (1 - z / 2)
    have hg_an : AnalyticAt ℂ g (1 / 2 : ℂ) := analyticAt_const.div
      (analyticAt_const.sub (analyticAt_id.div analyticAt_const two_ne_zero))
      (hden_ne _ (mem_ball_zero_iff.mpr (by norm_num)))
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - 1 / 2) (1 / 2) := analyticAt_id.sub analyticAt_const
    rw [analyticOrderNatAt, show f = (fun z : ℂ ↦ z - 1 / 2) * g by ext z; dsimp [f, g]; ring,
      analyticOrderAt_mul hsub hg_an, analyticOrderAt_id_sub_const_self,
      hg_an.analyticOrderAt_eq_zero.mpr (by norm_num [g]), add_zero]; simp
  refine ⟨((differentiableOn_const 1).sub ((differentiableOn_const 2).mul differentiableOn_id)
      |>.div ((differentiableOn_const 1).sub (differentiableOn_id.div_const 2))
      hden_ne).analyticOnNhd isOpen_ball, by simp [f],
    ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num⟩, by norm_num [f], hord, fun z hz ↦ ?_⟩
  have hden0 : 0 < ‖1 - z / 2‖ := by linarith [hden_pos z hz]
  obtain ⟨h1mz2_pos, _⟩ := norm_one_sub_sq_bounds (mem_ball_zero_iff.mp hz)
  by_cases hfz : f z = 0
  · rw [hfz, norm_zero, Real.log_zero]; positivity
  · have hle : ‖f z‖ ≤ 1 + 3 * ‖z‖ := by
      rw [show f z = ((1 - z / 2) - (3 / 2 : ℂ) * z) / (1 - z / 2) by dsimp [f]; ring,
        norm_div, div_le_iff₀ hden0]
      nlinarith [(norm_sub_le (1 - z / 2) ((3 / 2 : ℂ) * z)).trans_eq
        (by rw [norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]), hden_pos z hz, norm_nonneg z]
    linarith [Real.log_le_log (norm_pos_iff.mpr hfz) hle,
      Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 * ‖z‖), (le_div_iff₀ h1mz2_pos).mpr
        (by nlinarith [norm_nonneg z] : 3 * ‖z‖ * ‖1 - z ^ 2‖ ≤ 6 * ‖z‖)]

end Complex
