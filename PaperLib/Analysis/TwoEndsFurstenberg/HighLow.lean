module

public import PaperLib.Analysis.TwoEndsFurstenberg.WavePackets

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# High-Low Gaussian Fourier Proof of Fu–Ren Planar Point–Tube Incidence

This module combines the wave-packet incidence lower bound, low-frequency bound, and dyadic
annulus $L^2$ bounds from `PaperLib.Analysis.TwoEndsFurstenberg.WavePackets` with a dyadic
frequency decomposition and threshold optimization to prove the Fu–Ren (2024, Theorem 1.5)
planar point–tube incidence inequality for Katz–Tao $(\eta, d, K)$-sets in
`EuclideanSpace ℝ (Fin 2)` with $d \le 2$ (in particular $1 < d \le 2$).

## Main declarations

- `Metric.fuRen_planar_tube_incidence`: the Fu–Ren (2024, Theorem 1.5) planar point–tube incidence
  inequality on `Metric.closedBall 0 1` for $d \le 2$ and $\varepsilon > 0$.
-/

public section

open Set MeasureTheory Complex Real
open scoped BigOperators InnerProductSpace

namespace Metric

section HighLowProof

/-! ### Dyadic frequency split, Cauchy–Schwarz, and main Fu–Ren theorem -/

/-- Elementary Cauchy–Schwarz inequality on a set `A` for square-integrable functions `f` and `g`
with integrable product, proved via AM-GM. -/
private lemma setIntegral_mul_le_sqrt_mul_sqrt {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfg : IntegrableOn (fun ξ ↦ f ξ * g ξ) A)
    (hf2 : IntegrableOn (fun ξ ↦ f ξ ^ 2) A) (hg2 : IntegrableOn (fun ξ ↦ g ξ ^ 2) A) :
    ∫ ξ in A, f ξ * g ξ ≤ √(∫ ξ in A, f ξ ^ 2) * √(∫ ξ in A, g ξ ^ 2) := by
  set I_f := ∫ ξ in A, f ξ ^ 2
  set I_g := ∫ ξ in A, g ξ ^ 2
  have hIf0 : 0 ≤ I_f := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg _)
  have hIg0 : 0 ≤ I_g := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg _)
  have hamgm : ∀ t : ℝ, 0 < t → ∫ ξ in A, f ξ * g ξ ≤ (t / 2) * I_f + (1 / (2 * t)) * I_g := by
    intro t ht
    have hpt : ∀ ξ, f ξ * g ξ ≤ (t / 2) * f ξ ^ 2 + (1 / (2 * t)) * g ξ ^ 2 := fun ξ ↦ by
      have hsq : 0 ≤ (t * f ξ - g ξ) ^ 2 := sq_nonneg _
      have : 2 * t * (f ξ * g ξ) ≤ t ^ 2 * f ξ ^ 2 + g ξ ^ 2 := by nlinarith
      rw [show (t / 2) * f ξ ^ 2 + (1 / (2 * t)) * g ξ ^ 2 =
          (t ^ 2 * f ξ ^ 2 + g ξ ^ 2) / (2 * t) by field_simp [ht.ne']]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc ∫ ξ in A, f ξ * g ξ
        ≤ ∫ ξ in A, ((t / 2) * f ξ ^ 2 + (1 / (2 * t)) * g ξ ^ 2) :=
          integral_mono hfg ((hf2.const_mul _).add (hg2.const_mul _)) hpt
      _ = (t / 2) * I_f + (1 / (2 * t)) * I_g := by
          rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
            integral_const_mul]
  by_cases hIf_pos : 0 < I_f
  · by_cases hIg_pos : 0 < I_g
    · set t : ℝ := √I_g / √I_f
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hIg_pos) (Real.sqrt_pos.mpr hIf_pos)
      refine (hamgm t ht).trans_eq ?_
      have hsf : √I_f ^ 2 = I_f := Real.sq_sqrt hIf0
      have hsg : √I_g ^ 2 = I_g := Real.sq_sqrt hIg0
      have hsf_ne : √I_f ≠ 0 := (Real.sqrt_pos.mpr hIf_pos).ne'
      have hsg_ne : √I_g ≠ 0 := (Real.sqrt_pos.mpr hIg_pos).ne'
      dsimp only [t]
      field_simp [hsf_ne, hsg_ne]
      nlinarith
    · have hIg_eq : I_g = 0 := le_antisymm (not_lt.mp hIg_pos) hIg0
      rw [hIg_eq, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      have h1 := hamgm ((∫ ξ in A, f ξ * g ξ) / I_f) (div_pos hpos hIf_pos)
      rw [hIg_eq, mul_zero, add_zero] at h1
      have : (∫ ξ in A, f ξ * g ξ) / I_f / 2 * I_f = (∫ ξ in A, f ξ * g ξ) / 2 := by
        field_simp [hIf_pos.ne']
      linarith
  · have hIf_eq : I_f = 0 := le_antisymm (not_lt.mp hIf_pos) hIf0
    rw [hIf_eq, Real.sqrt_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    have h1 := hamgm (I_g / (∫ ξ in A, f ξ * g ξ) + 1) (by positivity)
    rw [hIf_eq, mul_zero, zero_add] at h1
    by_cases hIg_pos : 0 < I_g
    · have h2 : 1 / (2 * (I_g / (∫ ξ in A, f ξ * g ξ) + 1)) * I_g <
          1 / (2 * (I_g / (∫ ξ in A, f ξ * g ξ))) * I_g := by
        refine mul_lt_mul_of_pos_right
          (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hIg_pos
      have h3 : 1 / (2 * (I_g / (∫ ξ in A, f ξ * g ξ))) * I_g = (∫ ξ in A, f ξ * g ξ) / 2 := by
        field_simp [hIg_pos.ne', hpos.ne']
      linarith
    · have hIg_eq : I_g = 0 := le_antisymm (not_lt.mp hIg_pos) hIg0
      rw [hIg_eq, mul_zero] at h1
      linarith

/-- Decomposition of the integral of an integrable function over `ℝ²` into `{‖ξ‖ < R}` plus the
dyadic annuli `{2^k R ≤ ‖ξ‖ < 2^(k+1) R}`. -/
private lemma integral_eq_low_add_tsum_dyadic {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ =
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R}, f ξ) +
        ∑' k : ℕ, ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
            (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R}, f ξ := by
  let S_lo : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ‖ξ‖ < R}
  let S_hi : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | R ≤ ‖ξ‖}
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    {ξ | (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R}
  have hS_lo_meas : MeasurableSet S_lo :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hS_hi_meas : MeasurableSet S_hi :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hdisj_lh : Disjoint S_lo S_hi := Set.disjoint_left.mpr fun ξ h1 h2 ↦
    not_lt.mpr (Set.mem_ofPred_eq.mp h2) (Set.mem_ofPred_eq.mp h1)
  have hunion_lh : S_lo ∪ S_hi = Set.univ := by
    ext ξ; simp only [S_lo, S_hi, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge _ _
  have hsplit : ∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ =
      (∫ ξ in S_lo, f ξ) + (∫ ξ in S_hi, f ξ) := by
    rw [← MeasureTheory.setIntegral_univ, ← hunion_lh,
      setIntegral_union hdisj_lh hS_hi_meas hf.integrableOn hf.integrableOn]
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have : (2 : ℝ) ^ (i + 1) * R ≤ (2 : ℝ) ^ j * R := mul_le_mul_of_nonneg_right hle hR.le
      linarith [h1.2, h2.1]
    · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have : (2 : ℝ) ^ (j + 1) * R ≤ (2 : ℝ) ^ i * R := mul_le_mul_of_nonneg_right hle hR.le
      linarith [h2.2, h1.1]
  have hA_union : ⋃ k : ℕ, A k = S_hi := by
    ext ξ
    simp only [Set.mem_iUnion, A, S_hi, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hlo, _⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    · intro hRξ
      -- Pick `k` smallest such that `‖ξ‖ < 2^(k+1) * R`.
      have hex : ∃ n : ℕ, ‖ξ‖ < (2 : ℝ) ^ (n + 1) * R := by
        obtain ⟨n, hn⟩ := exists_nat_gt (‖ξ‖ / R)
        refine ⟨n, ?_⟩
        have hlt : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have := Nat.lt_two_pow_self (n := n)
          have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast this
          have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          linarith
        have hdiv : ‖ξ‖ / R < (2 : ℝ) ^ (n + 1) := hn.trans hlt
        exact (div_lt_iff₀ hR).mp hdiv
      classical
      let k := Nat.find hex
      have hk_hi : ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R := Nat.find_spec hex
      refine ⟨k, ?_, hk_hi⟩
      rcases h_eq : k with _ | m
      · simpa using hRξ
      · have hlt_find : m < Nat.find hex := by omega
        have hm : ¬ ‖ξ‖ < (2 : ℝ) ^ (m + 1) * R := Nat.find_min hex hlt_find
        exact not_lt.mp hm
  rw [hsplit, ← hA_union, integral_iUnion hA_meas hA_disj hf.integrableOn]

private lemma integral_annulus_norm_mul_le {d η K_P K_L ρ : ℝ}
    (hd2 : d ≤ 2) (hη0 : 0 < η) (hη1 : η < 1) (hρ1 : 1 ≤ ρ)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKT_P : Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hKT_L : Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ},
        ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤
      30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d) *
        ((if ρ ≤ η⁻¹ then ρ ^ ((3 - 2 * d) / 2) else 0) +
          η ^ (d - 1 / 2) * ρ * Real.exp (-π * η ^ 2 * ρ ^ 2)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have hKP0 : 0 ≤ K_P := by
    have h0 := hKT_P.ncard_inter_closedBall_le 0 le_rfl
    rw [div_self hη0.ne', Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  have hKL0 : 0 ≤ K_L := by
    have h0 := hKT_L.ncard_inter_closedBall_le 0 le_rfl
    rw [div_self hη0.ne', Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  set C0 : ℝ := 30000 * Real.exp (10 * π) * √(K_P * K_L) *
      √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d)
  have hC0_nn : 0 ≤ C0 := by positivity
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ}
  have hpt_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ptSum η P ξ‖ ^ 2) A :=
    ((continuous_ptSum η P).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * ρ)) |>.mono_set fun ξ hξ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le
  have htb_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖tubeSum η L ξ‖ ^ 2) A :=
    ((continuous_tubeSum η L).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * ρ)) |>.mono_set fun ξ hξ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le
  have hfg_int : IntegrableOn (fun ξ ↦ ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖) A :=
    (integrable_norm_ptSum_mul_tubeSum hη0 P L).integrableOn
  have hcs := setIntegral_mul_le_sqrt_mul_sqrt hfg_int hpt_int htb_int
  have hI1 := integral_annulus_ptSum_sq_le hd2 hη0 hρ_pos hKT_P
  have hI2 := integral_annulus_tubeSum_sq_le hd2 hη0 hη1 hρ1 hL hKT_L
  set s : ℝ := max η ρ⁻¹
  have hs_pos : 0 < s := hη0.trans_le (le_max_left _ _)
  have hprod_le : √(∫ ξ in A, ‖ptSum η P ξ‖ ^ 2) * √(∫ ξ in A, ‖tubeSum η L ξ‖ ^ 2) ≤
      30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
        η ^ 3 * ρ * s ^ (-(1 / 2 : ℝ)) * (s / η) ^ d * Real.exp (-π * η ^ 2 * ρ ^ 2) := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hI1) (Real.sqrt_le_sqrt hI2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    have hrad : (3 * Real.exp (4 * π) * K_P * η ^ 4 * ρ ^ 2 *
          Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * (s / η) ^ d * (P.card : ℝ)) *
        (300000000 * Real.exp (16 * π) * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * (L.card : ℝ)) =
        (30000 * Real.exp (10 * π) * η ^ 3 * ρ * s ^ (-(1 / 2 : ℝ)) * (s / η) ^ d *
          Real.exp (-π * η ^ 2 * ρ ^ 2)) ^ 2 * ((K_P * K_L) * ((P.card : ℝ) * (L.card : ℝ))) := by
      have he1 : Real.exp (4 * π) * Real.exp (16 * π) = (Real.exp (10 * π)) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-2 * π * η ^ 2 * ρ ^ 2) = (Real.exp (-π * η ^ 2 * ρ ^ 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hs1 : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
        norm_num [Real.rpow_neg_one]
      calc (3 * Real.exp (4 * π) * K_P * η ^ 4 * ρ ^ 2 *
            Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * (s / η) ^ d * (P.card : ℝ)) *
          (300000000 * Real.exp (16 * π) * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * (L.card : ℝ))
          = 900000000 * (Real.exp (4 * π) * Real.exp (16 * π)) * η ^ 6 * ρ ^ 2 * s⁻¹ *
              ((s / η) ^ d) ^ 2 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) *
              ((K_P * K_L) * ((P.card : ℝ) * (L.card : ℝ))) := by ring
        _ = 900000000 * (Real.exp (10 * π)) ^ 2 * η ^ 6 * ρ ^ 2 * (s ^ (-(1 / 2 : ℝ))) ^ 2 *
              ((s / η) ^ d) ^ 2 * (Real.exp (-π * η ^ 2 * ρ ^ 2)) ^ 2 *
              ((K_P * K_L) * ((P.card : ℝ) * (L.card : ℝ))) := by rw [he1, he2, hs1]
        _ = (30000 * Real.exp (10 * π) * η ^ 3 * ρ * s ^ (-(1 / 2 : ℝ)) * (s / η) ^ d *
              Real.exp (-π * η ^ 2 * ρ ^ 2)) ^ 2 *
              ((K_P * K_L) * ((P.card : ℝ) * (L.card : ℝ))) := by ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]
    ring
  refine hcs.trans (hprod_le.trans ?_)
  have hη_split : η ^ 3 * (s / η) ^ d = η ^ (3 - d) * s ^ d := by
    rw [Real.div_rpow hs_pos.le hη0.le, div_eq_mul_inv, ← Real.rpow_neg hη0.le]
    have h3 : η ^ 3 * η ^ (-d) = η ^ (3 - d) := by
      rw [← Real.rpow_natCast η 3, ← Real.rpow_add hη0]; push_cast; ring_nf
    calc η ^ 3 * (s ^ d * η ^ (-d)) = (η ^ 3 * η ^ (-d)) * s ^ d := by ring
      _ = η ^ (3 - d) * s ^ d := by rw [h3]
  have hfactor : 30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
        η ^ 3 * ρ * s ^ (-(1 / 2 : ℝ)) * (s / η) ^ d * Real.exp (-π * η ^ 2 * ρ ^ 2) =
      C0 * (ρ * s ^ (d - 1 / 2) * Real.exp (-π * η ^ 2 * ρ ^ 2)) := by
    have hs_pow : s ^ (-(1 / 2 : ℝ)) * s ^ d = s ^ (d - 1 / 2) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    dsimp only [C0]
    calc 30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
          η ^ 3 * ρ * s ^ (-(1 / 2 : ℝ)) * (s / η) ^ d * Real.exp (-π * η ^ 2 * ρ ^ 2)
        = 30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
            (η ^ 3 * (s / η) ^ d) * (ρ * s ^ (-(1 / 2 : ℝ)) * Real.exp (-π * η ^ 2 * ρ ^ 2)) := by
          ring
      _ = 30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
            η ^ (3 - d) * (ρ * (s ^ (-(1 / 2 : ℝ)) * s ^ d) * Real.exp (-π * η ^ 2 * ρ ^ 2)) := by
          rw [hη_split]; ring
      _ = 30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
            η ^ (3 - d) * (ρ * s ^ (d - 1 / 2) * Real.exp (-π * η ^ 2 * ρ ^ 2)) := by
          rw [hs_pow]
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ hC0_nn
  by_cases hρ_le : ρ ≤ η⁻¹
  · have hs_eq : s = ρ⁻¹ := max_eq_right ((le_inv_comm₀ hρ_pos hη0).mp hρ_le)
    have hpow_eq : ρ * s ^ (d - 1 / 2) = ρ ^ ((3 - 2 * d) / 2) := by
      rw [hs_eq, Real.inv_rpow hρ_pos.le, ← Real.rpow_neg hρ_pos.le]
      have h1 : ρ * ρ ^ (-(d - 1 / 2)) = ρ ^ (1 : ℝ) * ρ ^ (-(d - 1 / 2)) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hρ_pos]; congr 1; ring
    have hexp_le : Real.exp (-π * η ^ 2 * ρ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hnn : 0 ≤ π * η ^ 2 * ρ ^ 2 := by positivity
      have heq : -π * η ^ 2 * ρ ^ 2 = -(π * η ^ 2 * ρ ^ 2) := by ring
      linarith)
    rw [ite_eq_left hρ_le, hpow_eq]
    exact (mul_le_of_le_one_right (by positivity) hexp_le).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs_eq : s = η := max_eq_left ((inv_le_comm₀ hη0 hρ_pos).mp (le_of_not_ge hρ_le))
    rw [ite_eq_right (fun h ↦ (hρ_le h).elim), zero_add, hs_eq]
    exact le_of_eq (by ring)

/-- High-frequency dyadic annulus bound for any `R ≥ 1`:
`∑' k, ∫_{2^k R ≤ ‖ξ‖ < 2^(k+1) R} ‖ptSum‖ * ‖tubeSum‖` bounded uniformly in `R ≥ 1` by splitting
each annulus `ρ = 2^k R` according to `ρ ≤ η⁻¹` (giving `ρ^((3 - 2d)/2)`) vs `ρ > η⁻¹` (giving
`η^(d - 1/2) * ρ * exp(-π η^2 ρ^2)`). -/
private lemma tsum_dyadic_high_freq_le {d η K_P K_L R : ℝ}
    (hd2 : d ≤ 2) (hη0 : 0 < η) (hη1 : η < 1) (hR : 1 ≤ R)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKT_P : Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hKT_L : Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∑' k : ℕ, ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
          (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R},
        ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤
      30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
        η ^ (3 - d) *
        ((∑' k : ℕ, if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
          η ^ (d - 1 / 2) * ∑' k : ℕ, ((2 : ℝ) ^ k * R) *
            Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) := by
  classical
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  set C0 : ℝ := 30000 * Real.exp (10 * π) * √(K_P * K_L) *
      √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d)
  have hterm : ∀ k : ℕ,
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
          (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R},
        ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤
      C0 * ((if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
        η ^ (d - 1 / 2) * ((2 : ℝ) ^ k * R) *
          Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) := fun k ↦ by
    have hρ1 : 1 ≤ (2 : ℝ) ^ k * R := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith
    have h2ρ : (2 : ℝ) ^ (k + 1) * R = 2 * ((2 : ℝ) ^ k * R) := by rw [pow_succ]; ring
    rw [h2ρ]
    exact integral_annulus_norm_mul_le hd2 hη0 hη1 hρ1 hL hKT_P hKT_L
  have hsum1 : Summable (fun k : ℕ ↦
      if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (η⁻¹ / R)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    refine ite_eq_right fun hle ↦ (not_le.mpr ?_ hle).elim
    have hpow : (N : ℝ) < (2 : ℝ) ^ k := by
      have h3 : N < 2 ^ k := hk.trans_lt Nat.lt_two_pow_self
      exact_mod_cast h3
    exact (div_lt_iff₀ hR_pos).mp (hN.trans hpow)
  have hsum2 : Summable (fun k : ℕ ↦
      ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / (π * η ^ 2 * R)) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    set ρ : ℝ := (2 : ℝ) ^ k * R
    have hρ_pos : 0 < ρ := by positivity
    have hexp : π * η ^ 2 * ρ ^ 2 ≤ Real.exp (π * η ^ 2 * ρ ^ 2) := by
      linarith [Real.add_one_le_exp (π * η ^ 2 * ρ ^ 2)]
    rw [show -π * η ^ 2 * ρ ^ 2 = -(π * η ^ 2 * ρ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc ρ = (1 / (π * η ^ 2 * ρ)) * (π * η ^ 2 * ρ ^ 2) := by
          field_simp [Real.pi_ne_zero, hη0.ne', hρ_pos.ne']
      _ = (1 / (π * η ^ 2 * R) * (1 / 2 : ℝ) ^ k) * (π * η ^ 2 * ρ ^ 2) := by
          dsimp only [ρ]; rw [one_div_pow]; field_simp [Real.pi_ne_zero, hη0.ne', hR_pos.ne']
      _ ≤ (1 / (π * η ^ 2 * R) * (1 / 2 : ℝ) ^ k) * Real.exp (π * η ^ 2 * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum_rhs : Summable (fun k : ℕ ↦
      C0 * ((if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
        η ^ (d - 1 / 2) * ((2 : ℝ) ^ k * R) *
          Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2))) := by
    have h := (hsum1.add (hsum2.mul_left (η ^ (d - 1 / 2)))).mul_left C0
    convert h using 1; ext k; ring
  have hsum_lhs : Summable (fun k : ℕ ↦
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
          (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R},
        ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg_of_ae
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      hterm hsum_rhs
  calc ∑' k : ℕ, ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
          (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R},
        ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖
      ≤ ∑' k : ℕ, C0 *
          ((if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            η ^ (d - 1 / 2) * ((2 : ℝ) ^ k * R) *
              Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) :=
        Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs
    _ = C0 * ∑' k : ℕ,
          ((if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            η ^ (d - 1 / 2) * (((2 : ℝ) ^ k * R) *
              Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2))) := by
        rw [tsum_mul_left]; congr 1; exact tsum_congr fun k ↦ by ring
    _ = C0 * ((∑' k : ℕ,
            if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
          η ^ (d - 1 / 2) * ∑' k : ℕ, ((2 : ℝ) ^ k * R) *
            Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) := by
        rw [Summable.tsum_add hsum1 (hsum2.mul_left _), tsum_mul_left]

/-- Bound on the truncated dyadic sum in Regime 1 (`1 < d ≤ 3/2`, `R = 1`): every active index
`2^k ≤ η⁻¹` satisfies `(2^k)^((3 - 2d)/2) ≤ (η⁻¹)^((3 - 2d)/2)`, and the number of active indices
is at most `(1 / (ε * log 2) + 1) * η^(-ε)`. -/
private lemma tsum_dyadic_first_le_small {d ε η : ℝ}
    (hd : d ≤ 3 / 2) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∑' k : ℕ, (if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) ≤
      (1 + 2 / ε) * η ^ (d - 3 / 2 - ε) := by
  classical
  -- Every index with `2^k ≤ η⁻¹` satisfies `k < N` where `N = ⌊Real.log η⁻¹ / Real.log 2⌋₊ + 1`.
  have hη_inv_gt1 : 1 < η⁻¹ := one_lt_inv₀ hη0 |>.mpr hη1
  have hlog_η_pos : 0 < Real.log η⁻¹ := Real.log_pos hη_inv_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set N : ℕ := ⌊Real.log η⁻¹ / Real.log 2⌋₊ + 1
  have hsupp : ∀ k : ℕ, k ∉ Finset.range N →
      (if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    refine ite_eq_right fun hle ↦ (not_le.mpr ?_ hle).elim
    rw [mul_one]
    have hk_gt : Real.log η⁻¹ / Real.log 2 < (k : ℝ) := by
      have h1 : Real.log η⁻¹ / Real.log 2 < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact h1.trans_le h2
    have hlog_lt : Real.log η⁻¹ < Real.log ((2 : ℝ) ^ k) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2_pos).mp hk_gt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  rw [tsum_eq_sum hsupp]
  have hterm : ∀ k ∈ Finset.range N,
      (if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) ≤
        η ^ (d - 3 / 2) := fun k _ ↦ by
    split_ifs with hle
    · have h1 : ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) ≤ (η⁻¹) ^ ((3 - 2 * d) / 2) :=
        Real.rpow_le_rpow (by positivity) hle (by linarith)
      refine h1.trans_eq ?_
      rw [Real.inv_rpow hη0.le, ← Real.rpow_neg hη0.le]; congr 1; ring
    · positivity
  have hN_bound : (N : ℝ) ≤ (1 + 2 / ε) * η ^ (-ε) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      -- Since `exp (1/2) < 2` (as `exp 1 < 4` because `exp (-1/2) ≥ 1 - 1/2 = 1/2`).
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have h3 := (le_inv_comm₀ (by norm_num) hpos).mp h1
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
    have hε_log : Real.log η⁻¹ ≤ (1 / ε) * η ^ (-ε) := by
      have hexp : ε * Real.log η⁻¹ ≤ Real.exp (ε * Real.log η⁻¹) := by
        linarith [Real.add_one_le_exp (ε * Real.log η⁻¹)]
      have hpow : Real.exp (ε * Real.log η⁻¹) = η ^ (-ε) := by
        rw [Real.rpow_def_of_pos hη0, Real.log_inv]; congr 1; ring
      rw [hpow] at hexp
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hfloor : (⌊Real.log η⁻¹ / Real.log 2⌋₊ : ℝ) ≤ Real.log η⁻¹ / Real.log 2 :=
      Nat.floor_le (div_nonneg hlog_η_pos.le hlog2_pos.le)
    have hdiv : Real.log η⁻¹ / Real.log 2 ≤ 2 * Real.log η⁻¹ := by
      rw [div_le_iff₀ hlog2_pos]
      have hmul :=
        mul_le_mul_of_nonneg_left hlog2_ge (show (0 : ℝ) ≤ 2 * Real.log η⁻¹ by positivity)
      linarith
    have hη_ge1 : (1 : ℝ) ≤ η ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1.le (by linarith)
    dsimp only [N]; push_cast
    calc (⌊Real.log η⁻¹ / Real.log 2⌋₊ : ℝ) + 1
        ≤ 2 * Real.log η⁻¹ + 1 := by linarith
      _ ≤ 2 * ((1 / ε) * η ^ (-ε)) + η ^ (-ε) := by linarith
      _ = (1 + 2 / ε) * η ^ (-ε) := by ring
  calc ∑ k ∈ Finset.range N,
        (if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0)
      ≤ ∑ _k ∈ Finset.range N, η ^ (d - 3 / 2) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * η ^ (d - 3 / 2) := by simp
    _ ≤ ((1 + 2 / ε) * η ^ (-ε)) * η ^ (d - 3 / 2) :=
        mul_le_mul_of_nonneg_right hN_bound (by positivity)
    _ = (1 + 2 / ε) * (η ^ (d - 3 / 2) * η ^ (-ε)) := by ring
    _ = (1 + 2 / ε) * η ^ (d - 3 / 2 - ε) := by
        rw [← Real.rpow_add hη0, ← sub_eq_add_neg]

/-- Bound on the truncated dyadic sum in Regime 2 (`d > 3/2`): since `(3 - 2d)/2 < 0`, the full
geometric series converges with ratio `r = 2^((3 - 2d)/2) < 1`. -/
private lemma tsum_dyadic_first_le_large {d η R : ℝ} (hd : 3 / 2 < d) (hR : 0 < R) :
    ∑' k : ℕ, (if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) ≤
      (1 - (2 : ℝ) ^ ((3 - 2 * d) / 2))⁻¹ * R ^ ((3 - 2 * d) / 2) := by
  classical
  set r : ℝ := (2 : ℝ) ^ ((3 - 2 * d) / 2)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum_g : Summable (fun k : ℕ ↦ R ^ ((3 - 2 * d) / 2) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hpt : ∀ k : ℕ,
      (if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) ≤
        R ^ ((3 - 2 * d) / 2) * r ^ k := fun k ↦ by
    split_ifs
    · have hpow : ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) = R ^ ((3 - 2 * d) / 2) * r ^ k := by
        rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]; ring
      exact hpow.le
    · positivity
  have hsum_l := Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hpt hsum_g
  calc ∑' k : ℕ, (if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0)
      ≤ ∑' k : ℕ, R ^ ((3 - 2 * d) / 2) * r ^ k := Summable.tsum_le_tsum hpt hsum_l hsum_g
    _ = R ^ ((3 - 2 * d) / 2) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = (1 - r)⁻¹ * R ^ ((3 - 2 * d) / 2) := mul_comm _ _

/-- Bound on the second dyadic sum `∑_{k=0}^∞ (2^k R) exp(-π η^2 (2^k R)^2) ≤ 4 * η⁻¹`
uniformly for all `η > 0` and `R > 0`. -/
private lemma tsum_dyadic_second_le {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ∑' k : ℕ, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) ≤
      4 * η⁻¹ := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  classical
  let S_lo : Finset ℕ := (Finset.range N).filter fun k ↦ (2 : ℝ) ^ k * R ≤ η⁻¹
  let S_hi : Finset ℕ := (Finset.range N).filter fun k ↦ ¬ ((2 : ℝ) ^ k * R ≤ η⁻¹)
  have hsplit : ∑ k ∈ Finset.range N,
        ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) =
      (∑ k ∈ S_lo, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) +
      (∑ k ∈ S_hi, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlo : ∑ k ∈ S_lo, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) ≤
      2 * η⁻¹ := by
    by_cases hne : S_lo.Nonempty
    · set m : ℕ := S_lo.max' hne
      have hm_mem : m ∈ S_lo := Finset.max'_mem S_lo hne
      have hm_le : (2 : ℝ) ^ m * R ≤ η⁻¹ := (Finset.mem_filter.mp hm_mem).2
      have hsub : S_lo ⊆ Finset.range (m + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_lo k hk))
      calc ∑ k ∈ S_lo, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)
          ≤ ∑ k ∈ S_lo, (2 : ℝ) ^ k * R := Finset.sum_le_sum fun k _ ↦
              mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
                have hnn : 0 ≤ π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2 := by positivity
                have heq : -π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2 =
                    -(π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) := by ring
                linarith))
        _ ≤ ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * R :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k) * R := (Finset.sum_mul _ _ _).symm
        _ = (((2 : ℝ) ^ (m + 1) - 1) / (2 - 1)) * R := by rw [geom_sum_eq (by norm_num)]
        _ ≤ (2 * (2 : ℝ) ^ m) * R := by
            have : (((2 : ℝ) ^ (m + 1) - 1) / (2 - 1)) ≤ 2 * (2 : ℝ) ^ m := by
              rw [pow_succ]; linarith
            exact mul_le_mul_of_nonneg_right this hR.le
        _ = 2 * ((2 : ℝ) ^ m * R) := by ring
        _ ≤ 2 * η⁻¹ := mul_le_mul_of_nonneg_left hm_le zero_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hhi : ∑ k ∈ S_hi, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) ≤
      2 * η⁻¹ := by
    by_cases hne : S_hi.Nonempty
    · set m : ℕ := S_hi.min' hne
      have hm_mem : m ∈ S_hi := Finset.min'_mem S_hi hne
      have hm_gt : η⁻¹ < (2 : ℝ) ^ m * R := not_le.mp (Finset.mem_filter.mp hm_mem).2
      have hterm : ∀ k ∈ S_hi,
          ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) ≤
            η⁻¹ * (1 / 2 : ℝ) ^ (k - m) := fun k hk ↦ by
        have hmk : m ≤ k := Finset.min'_le S_hi k hk
        set ρ : ℝ := (2 : ℝ) ^ k * R
        have hρ_pos : 0 < ρ := by positivity
        have hexp : π * η ^ 2 * ρ ^ 2 ≤ Real.exp (π * η ^ 2 * ρ ^ 2) := by
          linarith [Real.add_one_le_exp (π * η ^ 2 * ρ ^ 2)]
        have h1 : ρ * Real.exp (-π * η ^ 2 * ρ ^ 2) ≤ 1 / (π * η ^ 2 * ρ) := by
          rw [show -π * η ^ 2 * ρ ^ 2 = -(π * η ^ 2 * ρ ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          calc ρ = (1 / (π * η ^ 2 * ρ)) * (π * η ^ 2 * ρ ^ 2) := by
                field_simp [Real.pi_ne_zero, hη.ne', hρ_pos.ne']
            _ ≤ (1 / (π * η ^ 2 * ρ)) * Real.exp (π * η ^ 2 * ρ ^ 2) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        have hρ_ge : (2 : ℝ) ^ (k - m) * η⁻¹ ≤ ρ := by
          have hk_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - m) * (2 : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hmk]
          dsimp only [ρ]
          rw [hk_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left hm_gt.le (by positivity)
        refine h1.trans ?_
        have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have hden : η * (2 : ℝ) ^ (k - m) ≤ π * η ^ 2 * ρ := by
          have : η ^ 2 * ((2 : ℝ) ^ (k - m) * η⁻¹) = η * (2 : ℝ) ^ (k - m) := by
            field_simp [hη.ne']
          calc η * (2 : ℝ) ^ (k - m)
              = 1 * (η ^ 2 * ((2 : ℝ) ^ (k - m) * η⁻¹)) := by rw [this, one_mul]
            _ ≤ π * (η ^ 2 * ρ) := mul_le_mul hpi1 (mul_le_mul_of_nonneg_left hρ_ge (by positivity))
                (by positivity) Real.pi_pos.le
            _ = π * η ^ 2 * ρ := by ring
        calc 1 / (π * η ^ 2 * ρ) ≤ 1 / (η * (2 : ℝ) ^ (k - m)) :=
              one_div_le_one_div_of_le (by positivity) hden
          _ = η⁻¹ * (1 / 2 : ℝ) ^ (k - m) := by rw [one_div_pow]; field_simp [hη.ne']
      have hshift_inj : ∀ a ∈ S_hi, ∀ b ∈ S_hi, a - m = b - m → a = b := by
        intro a ha b hb hab
        have hma : m ≤ a := Finset.min'_le S_hi a ha
        have hmb : m ≤ b := Finset.min'_le S_hi b hb
        omega
      let K_max : ℕ := (S_hi.image (fun k ↦ k - m)).sup id + 1
      have hsub : S_hi.image (fun k ↦ k - m) ⊆ Finset.range K_max := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      calc ∑ k ∈ S_hi, ((2 : ℝ) ^ k * R) * Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2)
          ≤ ∑ k ∈ S_hi, η⁻¹ * (1 / 2 : ℝ) ^ (k - m) := Finset.sum_le_sum hterm
        _ = η⁻¹ * ∑ k ∈ S_hi, (1 / 2 : ℝ) ^ (k - m) := (Finset.mul_sum _ _ _).symm
        _ = η⁻¹ * ∑ j ∈ S_hi.image (fun k ↦ k - m), (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_image hshift_inj]
        _ ≤ η⁻¹ * ∑ j ∈ Finset.range K_max, (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
        _ = η⁻¹ * (((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1)) := by rw [geom_sum_eq (by norm_num)]
        _ ≤ η⁻¹ * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ K_max := by positivity
            have : ((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1) =
                2 * (1 - (1 / 2 : ℝ) ^ K_max) := by ring
            linarith
        _ = 2 * η⁻¹ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  linarith

private lemma highLow_split_bound {d η K_P K_L R : ℝ}
    (hd2 : d ≤ 2) (hη0 : 0 < η) (hη1 : η < 1) (hR1 : 1 ≤ R)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : ∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hL : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKT_P : Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hKT_L : Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    4 / √34 * Real.exp (-3 * π / 4) * (slopeTubeIncidences η P L : ℝ) ≤
      Real.exp π * η * R * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (1 - d) *
          ((∑' k : ℕ, if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hstep1 := incidence_le_integral_norm_mul hη0 hη1 hP hL
  have hsplit :=
    integral_eq_low_add_tsum_dyadic hR_pos (integrable_norm_ptSum_mul_tubeSum hη0 P L)
  have hstep3 := integral_low_freq_le hη0 hR_pos P L
  have hdyad := tsum_dyadic_high_freq_le hd2 hη0 hη1 hR1 hL hKT_P hKT_L
  have hs2 := tsum_dyadic_second_le hη0 hR_pos
  have h2' : η ^ (d - 1 / 2) * (4 * η⁻¹) = 4 * η ^ (d - 3 / 2) := by
    rw [← Real.rpow_neg_one η]
    have : η ^ (d - 1 / 2) * η ^ (-1 : ℝ) = η ^ (d - 3 / 2) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    linarith
  have h2le : η ^ (d - 1 / 2) * ∑' k : ℕ, ((2 : ℝ) ^ k * R) *
        Real.exp (-π * η ^ 2 * ((2 : ℝ) ^ k * R) ^ 2) ≤ 4 * η ^ (d - 3 / 2) :=
    (mul_le_mul_of_nonneg_left hs2 (by positivity)).trans_eq h2'
  have hhi_le :
      ∑' k : ℕ, ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
            (2 : ℝ) ^ k * R ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) * R},
          ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) :=
    hdyad.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hη2_div : 4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 * (slopeTubeIncidences η P L : ℝ) ≤
      Real.exp π * η ^ 3 * R * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) := by
    linarith
  have hdiv : 4 / √34 * Real.exp (-3 * π / 4) * (slopeTubeIncidences η P L : ℝ) ≤
      (Real.exp π * η ^ 3 * R * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2))) / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine hdiv.trans_eq ?_
  have hη1d : η ^ (3 - d) / η ^ 2 = η ^ (1 - d) := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_sub hη0]; push_cast; ring_nf
  calc (Real.exp π * η ^ 3 * R * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (3 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2))) / η ^ 2
      = Real.exp π * η * R * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) *
          (η ^ (3 - d) / η ^ 2) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) := by field_simp [hη0.ne']
    _ = _ := by rw [hη1d]

private lemma fuRen_regime_small {d ε η K_P K_L : ℝ}
    (hd : d ≤ 3 / 2) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hPL_pos : 0 < (P.card : ℝ) * (L.card : ℝ))
    (hB_le : √((P.card : ℝ) * (L.card : ℝ)) ≤ √(K_P * K_L) * η ^ (-d))
    (hHL1 : 4 / √34 * Real.exp (-3 * π / 4) * (slopeTubeIncidences η P L : ℝ) ≤
      Real.exp π * η * 1 * ((P.card : ℝ) * (L.card : ℝ)) +
        30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (1 - d) *
          ((∑' k : ℕ, if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2))) :
    (slopeTubeIncidences η P L : ℝ) ≤
      ((Real.exp π + 30000 * Real.exp (10 * π) * ((1 + 2 / ε) + 4)) /
          (4 / √34 * Real.exp (-3 * π / 4)) + 1) *
        η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp d) := by
  set c_inc : ℝ := 4 / √34 * Real.exp (-3 * π / 4)
  set C_lo : ℝ := Real.exp π
  set C_base : ℝ := 30000 * Real.exp (10 * π)
  set C_reg : ℝ := 1 + 2 / ε
  set C_main : ℝ := (C_lo + C_base * (C_reg + 4)) / c_inc + 1
  set A : ℝ := K_P * K_L
  set B : ℝ := (P.card : ℝ) * (L.card : ℝ)
  set θ : ℝ := fuRenExp d
  have hc_inc_pos : 0 < c_inc := by positivity
  have hθ_eq : θ = 1 / 2 := fuRenExp_of_le_three_halves hd
  have hη_eps : 1 ≤ η ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1.le (by linarith)
  have hs1 := tsum_dyadic_first_le_small hd hε hη0 hη1
  have hη_exp : η ^ (1 - d) ≤ η ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le (by linarith)
  have hη_eps_half : η ^ (-1 / 2 : ℝ) ≤ η ^ (-1 / 2 - ε) := by
    rw [show (-1 / 2 - ε : ℝ) = -1 / 2 + -ε by ring, Real.rpow_add hη0]
    exact le_mul_of_one_le_right (by positivity) hη_eps
  have hlo_le : η * B ≤ η ^ (-1 / 2 - ε) * √A * √B := by
    have hη_prod : η * η ^ (-d) = η ^ (1 - d) := by
      have h1 : η * η ^ (-d) = η ^ (1 : ℝ) * η ^ (-d) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hη0, ← sub_eq_add_neg]
    calc η * B = η * √B * √B := by rw [mul_assoc, Real.mul_self_sqrt hPL_pos.le]
      _ ≤ η * (√A * η ^ (-d)) * √B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le hη0.le) (Real.sqrt_nonneg _)
      _ = (η * η ^ (-d)) * √A * √B := by ring
      _ = η ^ (1 - d) * √A * √B := by rw [hη_prod]
      _ ≤ η ^ (-1 / 2 - ε) * √A * √B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hη_exp.trans hη_eps_half) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
  have hhi_term : η ^ (1 - d) *
        ((∑' k : ℕ, if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) +
          4 * η ^ (d - 3 / 2)) ≤ (C_reg + 4) * η ^ (-1 / 2 - ε) := by
    have h1 : η ^ (1 - d) * η ^ (d - 3 / 2 - ε) = η ^ (-1 / 2 - ε) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    have h2 : η ^ (1 - d) * η ^ (d - 3 / 2) = η ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    calc η ^ (1 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2))
        ≤ η ^ (1 - d) * ((1 + 2 / ε) * η ^ (d - 3 / 2 - ε) + 4 * η ^ (d - 3 / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + 2 / ε) * (η ^ (1 - d) * η ^ (d - 3 / 2 - ε)) +
            4 * (η ^ (1 - d) * η ^ (d - 3 / 2)) := by ring
      _ = (1 + 2 / ε) * η ^ (-1 / 2 - ε) + 4 * η ^ (-1 / 2 : ℝ) := by rw [h1, h2]
      _ ≤ (1 + 2 / ε) * η ^ (-1 / 2 - ε) + 4 * η ^ (-1 / 2 - ε) := by linarith
      _ = (C_reg + 4) * η ^ (-1 / 2 - ε) := by dsimp only [C_reg]; ring
  have hcomb : c_inc * (slopeTubeIncidences η P L : ℝ) ≤
      (C_lo + C_base * (C_reg + 4)) * η ^ (-1 / 2 - ε) * √A * √B := by
    have h1 : C_lo * η * 1 * B ≤ C_lo * η ^ (-1 / 2 - ε) * √A * √B := by
      calc C_lo * η * 1 * B = C_lo * (η * B) := by ring
        _ ≤ C_lo * (η ^ (-1 / 2 - ε) * √A * √B) :=
            mul_le_mul_of_nonneg_left hlo_le (by positivity)
        _ = C_lo * η ^ (-1 / 2 - ε) * √A * √B := by ring
    have h2 : C_base * √A * √B * η ^ (1 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * 1 ≤ η⁻¹ then ((2 : ℝ) ^ k * 1) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) ≤
        C_base * (C_reg + 4) * η ^ (-1 / 2 - ε) * √A * √B := by
      calc C_base * √A * √B * η ^ (1 - d) * _
          = C_base * √A * √B * (η ^ (1 - d) * _) := by ring
        _ ≤ C_base * √A * √B * ((C_reg + 4) * η ^ (-1 / 2 - ε)) :=
            mul_le_mul_of_nonneg_left hhi_term (by positivity)
        _ = C_base * (C_reg + 4) * η ^ (-1 / 2 - ε) * √A * √B := by ring
    linarith
  have hdiv : (slopeTubeIncidences η P L : ℝ) ≤
      (C_lo + C_base * (C_reg + 4)) / c_inc * η ^ (-1 / 2 - ε) * √A * √B := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc_inc_pos]
    linarith
  have hC_le : (C_lo + C_base * (C_reg + 4)) / c_inc ≤ C_main := by dsimp only [C_main]; linarith
  calc (slopeTubeIncidences η P L : ℝ)
      ≤ (C_lo + C_base * (C_reg + 4)) / c_inc * η ^ (-1 / 2 - ε) * √A * √B := hdiv
    _ ≤ C_main * η ^ (-1 / 2 - ε) * √A * √B := by gcongr
    _ = C_main * η ^ (-θ - ε) * A ^ θ * B ^ (1 - θ) := by
        rw [hθ_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have : -(1 / 2 : ℝ) - ε = -1 / 2 - ε := by ring
        rw [this]; norm_num

private lemma fuRen_regime_large_balance {d η A B : ℝ}
    (hd : 3 / 2 < d) (hη0 : 0 < η) (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hB_le : √B ≤ √A * η ^ (-d)) (hsmall : η⁻¹ * A < B) :
    let R : ℝ := (η ^ (-d) * √A / √B) ^ (2 / (2 * d - 1))
    1 ≤ R ∧
    √A * √B * (η ^ (1 - d) * R ^ ((3 - 2 * d) / 2)) = η * R * B ∧
    η * R * B = η ^ (-(fuRenExp d)) * A ^ (fuRenExp d) * B ^ (1 - fuRenExp d) ∧
    √A * √B * η ^ (-1 / 2 : ℝ) ≤ η ^ (-(fuRenExp d)) * A ^ (fuRenExp d) * B ^ (1 - fuRenExp d) := by
  intro R
  set θ : ℝ := fuRenExp d
  have h2d1_pos : 0 < 2 * d - 1 := by linarith
  have h2d1_ne : (2 * d - 1 : ℝ) ≠ 0 := h2d1_pos.ne'
  have hθ_eq : θ = (2 * d - 1)⁻¹ := fuRenExp_of_three_halves_le hd.le
  have hθ_lt_half : θ < 1 / 2 := by rw [hθ_eq, inv_lt_iff_one_lt_mul₀ h2d1_pos]; linarith
  have hbase_ge1 : 1 ≤ η ^ (-d) * √A / √B := by
    rw [one_le_div (Real.sqrt_pos.mpr hB_pos), mul_comm]; exact hB_le
  have hbase_pos : 0 < η ^ (-d) * √A / √B := zero_lt_one.trans_le hbase_ge1
  have hR1 : 1 ≤ R := Real.one_le_rpow hbase_ge1 (div_nonneg zero_le_two h2d1_pos.le)
  have hbal : √A * √B * (η ^ (1 - d) * R ^ ((3 - 2 * d) / 2)) = η * R * B := by
    have hRpow : R ^ ((3 - 2 * d) / 2) = R * (η ^ (-d) * √A / √B)⁻¹ := by
      dsimp only [R]
      rw [← Real.rpow_mul hbase_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hbase_pos]
      congr 1; field_simp [h2d1_ne]; ring
    rw [hRpow]
    have hη_eq : η ^ (1 - d) * (η ^ (-d))⁻¹ = η := by
      rw [← Real.rpow_neg hη0.le, neg_neg, ← Real.rpow_add hη0, sub_add_cancel, Real.rpow_one]
    have hA_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have hB_ne : √B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    have hηd_ne : η ^ (-d) ≠ 0 := (Real.rpow_pos_of_pos hη0 _).ne'
    calc √A * √B * (η ^ (1 - d) * (R * (η ^ (-d) * √A / √B)⁻¹))
        = (η ^ (1 - d) * (η ^ (-d))⁻¹) * R * (√B * √B) * (√A / √A) := by
          field_simp [hA_ne, hB_ne, hηd_ne]
      _ = η * R * B := by rw [hη_eq, Real.mul_self_sqrt hB_pos.le, div_self hA_ne, mul_one]
  have hterm1_eq : η * R * B = η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by
    have hR_exp : R = η ^ (-2 * d / (2 * d - 1)) * A ^ (1 / (2 * d - 1)) *
        B ^ (-1 / (2 * d - 1)) := by
      have h1 : (η ^ (-d)) ^ (2 / (2 * d - 1)) = η ^ (-2 * d / (2 * d - 1)) := by
        rw [← Real.rpow_mul hη0.le]; congr 1; ring
      have h2 : (√A) ^ (2 / (2 * d - 1)) = A ^ (1 / (2 * d - 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA_pos.le]; congr 1; ring
      have h3 : ((√B) ^ (2 / (2 * d - 1)))⁻¹ = B ^ (-1 / (2 * d - 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le, ← Real.rpow_neg hB_pos.le]
        congr 1; ring
      dsimp only [R]
      rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hη0.le _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hη0.le _) (Real.sqrt_nonneg _),
        div_eq_mul_inv, h1, h2, h3]
    have hη_id : η * η ^ (-2 * d / (2 * d - 1)) = η ^ (-θ) := by
      have h1 : η * η ^ (-2 * d / (2 * d - 1)) = η ^ (1 : ℝ) * η ^ (-2 * d / (2 * d - 1)) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hη0]; congr 1; rw [hθ_eq]; field_simp [h2d1_ne]; ring
    have hA_id : A ^ (1 / (2 * d - 1)) = A ^ θ := by congr 1; rw [hθ_eq, one_div]
    have hB_id : B ^ (-1 / (2 * d - 1)) * B = B ^ (1 - θ) := by
      have h1 : B ^ (-1 / (2 * d - 1)) * B = B ^ (-1 / (2 * d - 1)) * B ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hB_pos]; congr 1; rw [hθ_eq]; field_simp [h2d1_ne]; ring
    rw [hR_exp]
    calc η * (η ^ (-2 * d / (2 * d - 1)) * A ^ (1 / (2 * d - 1)) *
            B ^ (-1 / (2 * d - 1))) * B
        = (η * η ^ (-2 * d / (2 * d - 1))) * A ^ (1 / (2 * d - 1)) *
            (B ^ (-1 / (2 * d - 1)) * B) := by ring
      _ = η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by rw [hη_id, hA_id, hB_id]
  have hterm2_le : √A * √B * η ^ (-1 / 2 : ℝ) ≤ η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by
    have hratio_le1 : A / (η * B) ≤ 1 := by
      rw [div_le_one (mul_pos hη0 hB_pos)]
      have h1 : A = η * (η⁻¹ * A) := by field_simp [hη0.ne']
      linarith [mul_lt_mul_of_pos_left hsmall hη0]
    have hpow_le1 : (A / (η * B)) ^ (1 / 2 - θ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hA_pos.le (mul_pos hη0 hB_pos).le) hratio_le1
        (sub_nonneg.mpr hθ_lt_half.le)
    have hfac : (A / (η * B)) ^ (1 / 2 - θ) =
        A ^ (1 / 2 - θ) * (η ^ (-(1 / 2 - θ)) * B ^ (-(1 / 2 - θ))) := by
      rw [Real.div_rpow hA_pos.le (mul_pos hη0 hB_pos).le, Real.mul_rpow hη0.le hB_pos.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg hη0.le, ← Real.rpow_neg hB_pos.le]
    have hη_id : η ^ (-1 / 2 : ℝ) = η ^ (-θ) * η ^ (-(1 / 2 - θ)) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    have hA_id : A ^ (1 / 2 : ℝ) = A ^ θ * A ^ (1 / 2 - θ) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hB_id : B ^ (1 / 2 : ℝ) = B ^ (1 - θ) * B ^ (-(1 / 2 - θ)) := by
      rw [← Real.rpow_add hB_pos]; congr 1; ring
    have hrew : √A * √B * η ^ (-1 / 2 : ℝ) =
        (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) * (A / (η * B)) ^ (1 / 2 - θ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hfac]
      calc A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * η ^ (-1 / 2 : ℝ)
          = (A ^ θ * A ^ (1 / 2 - θ)) * (B ^ (1 - θ) * B ^ (-(1 / 2 - θ))) *
              (η ^ (-θ) * η ^ (-(1 / 2 - θ))) := by rw [hA_id, hB_id, hη_id]
        _ = (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) *
              (A ^ (1 / 2 - θ) * (η ^ (-(1 / 2 - θ)) * B ^ (-(1 / 2 - θ)))) := by ring
    rw [hrew]
    exact mul_le_of_le_one_right (by positivity) hpow_le1
  exact ⟨hR1, hbal, hterm1_eq, hterm2_le⟩

private lemma fuRen_regime_large {d ε η K_P K_L : ℝ}
    (hd : 3 / 2 < d) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hKPL_pos : 0 < K_P * K_L) (hPL_pos : 0 < (P.card : ℝ) * (L.card : ℝ))
    (hB_le : √((P.card : ℝ) * (L.card : ℝ)) ≤ √(K_P * K_L) * η ^ (-d))
    (hHL_raw : ∀ R : ℝ, 1 ≤ R →
      4 / √34 * Real.exp (-3 * π / 4) * (slopeTubeIncidences η P L : ℝ) ≤
        Real.exp π * η * R * ((P.card : ℝ) * (L.card : ℝ)) +
          30000 * Real.exp (10 * π) * √(K_P * K_L) * √((P.card : ℝ) * (L.card : ℝ)) * η ^ (1 - d) *
            ((∑' k : ℕ, if (2 : ℝ) ^ k * R ≤ η⁻¹ then
                ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
              4 * η ^ (d - 3 / 2))) :
    (slopeTubeIncidences η P L : ℝ) ≤
      ((Real.exp π + 30000 * Real.exp (10 * π) * ((1 - (2 : ℝ) ^ ((3 - 2 * d) / 2))⁻¹ + 4)) /
          (4 / √34 * Real.exp (-3 * π / 4)) + 1) *
        η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp d) := by
  set c_inc : ℝ := 4 / √34 * Real.exp (-3 * π / 4)
  set C_lo : ℝ := Real.exp π
  set C_base : ℝ := 30000 * Real.exp (10 * π)
  set C_reg : ℝ := (1 - (2 : ℝ) ^ ((3 - 2 * d) / 2))⁻¹
  set C_main : ℝ := (C_lo + C_base * (C_reg + 4)) / c_inc + 1
  set A : ℝ := K_P * K_L
  set B : ℝ := (P.card : ℝ) * (L.card : ℝ)
  set θ : ℝ := fuRenExp d
  have hc_inc_pos : 0 < c_inc := by positivity
  have hC_reg_pos : 0 < C_reg := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hCmain_nn : 0 ≤ C_main := by positivity
  have hθ_pos : 0 < θ := fuRenExp_pos d
  have hη_pow : η ^ (-θ) ≤ η ^ (-θ - ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hη0]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1.le (by linarith))
  have htarget_nn : 0 ≤ η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by positivity
  suffices hsharp : (slopeTubeIncidences η P L : ℝ) ≤
      C_main * η ^ (-θ) * A ^ θ * B ^ (1 - θ) from
    hsharp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_pow hCmain_nn) (by positivity)) (by positivity))
  by_cases hsmall : B ≤ η⁻¹ * A
  · have htriv : (slopeTubeIncidences η P L : ℝ) ≤ B := by
      dsimp only [B]; exact_mod_cast slopeTubeIncidences_le_card_mul_card η P L
    have hB_le_rhs : B ≤ η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by
      have h1 : B ^ θ ≤ (η⁻¹ * A) ^ θ := Real.rpow_le_rpow hPL_pos.le hsmall hθ_pos.le
      rw [Real.mul_rpow (inv_nonneg.mpr hη0.le) hKPL_pos.le, Real.inv_rpow hη0.le,
        ← Real.rpow_neg hη0.le] at h1
      calc B = B ^ θ * B ^ (1 - θ) := by
            rw [← Real.rpow_add hPL_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ (η ^ (-θ) * A ^ θ) * B ^ (1 - θ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hPL_pos.le _)
        _ = η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by ring
    have hC1 : 1 ≤ C_main := by
      dsimp only [C_main]; linarith [show 0 ≤ (C_lo + C_base * (C_reg + 4)) / c_inc by positivity]
    calc (slopeTubeIncidences η P L : ℝ) ≤ B := htriv
      _ ≤ 1 * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by rw [one_mul]; exact hB_le_rhs
      _ ≤ C_main * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := mul_le_mul_of_nonneg_right hC1 htarget_nn
      _ = C_main * η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by ring
  · push Not at hsmall
    set R : ℝ := (η ^ (-d) * √A / √B) ^ (2 / (2 * d - 1))
    obtain ⟨hR1, hbal, hterm1_eq, hterm2_le⟩ :=
      fuRen_regime_large_balance hd hη0 hKPL_pos hPL_pos hB_le hsmall
    have hHL_R := hHL_raw R hR1
    have hs1 := tsum_dyadic_first_le_large (η := η) hd (zero_lt_one.trans_le hR1)
    have hhi_comb : C_base * √A * √B * η ^ (1 - d) *
          ((∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2)) ≤
        C_base * (C_reg + 4) * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by
      have hηhalf : η ^ (1 - d) * η ^ (d - 3 / 2) = η ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hη0]; congr 1; ring
      have hstep_sum :
          (∑' k : ℕ,
              if (2 : ℝ) ^ k * R ≤ η⁻¹ then ((2 : ℝ) ^ k * R) ^ ((3 - 2 * d) / 2) else 0) +
            4 * η ^ (d - 3 / 2) ≤
          C_reg * R ^ ((3 - 2 * d) / 2) + 4 * η ^ (d - 3 / 2) :=
        add_le_add_left hs1 (4 * η ^ (d - 3 / 2))
      calc C_base * √A * √B * η ^ (1 - d) * _
          ≤ C_base * √A * √B * η ^ (1 - d) *
              (C_reg * R ^ ((3 - 2 * d) / 2) + 4 * η ^ (d - 3 / 2)) :=
            mul_le_mul_of_nonneg_left hstep_sum (by positivity)
        _ = C_base * C_reg * (√A * √B * (η ^ (1 - d) * R ^ ((3 - 2 * d) / 2))) +
              C_base * 4 * (√A * √B * (η ^ (1 - d) * η ^ (d - 3 / 2))) := by ring
        _ = C_base * C_reg * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) +
              C_base * 4 * (√A * √B * η ^ (-1 / 2 : ℝ)) := by rw [hbal, hterm1_eq, hηhalf]
        _ ≤ C_base * C_reg * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) +
              C_base * 4 * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hterm2_le (by positivity)) _
        _ = C_base * (C_reg + 4) * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by ring
    have hcomb : c_inc * (slopeTubeIncidences η P L : ℝ) ≤
        (C_lo + C_base * (C_reg + 4)) * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by
      have h1 : C_lo * η * R * B = C_lo * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by
        rw [← hterm1_eq]; ring
      exact (hHL_R.trans (add_le_add (le_of_eq h1) hhi_comb)).trans_eq (by ring)
    have hdiv : (slopeTubeIncidences η P L : ℝ) ≤
        (C_lo + C_base * (C_reg + 4)) / c_inc * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_inc_pos, mul_comm]; exact hcomb
    have hC_le : (C_lo + C_base * (C_reg + 4)) / c_inc ≤ C_main := by dsimp only [C_main]; linarith
    calc (slopeTubeIncidences η P L : ℝ)
        ≤ (C_lo + C_base * (C_reg + 4)) / c_inc * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := hdiv
      _ ≤ C_main * (η ^ (-θ) * A ^ θ * B ^ (1 - θ)) := mul_le_mul_of_nonneg_right hC_le htarget_nn
      _ = C_main * η ^ (-θ) * A ^ θ * B ^ (1 - θ) := by ring

/-- **Fu–Ren planar point–tube incidence theorem** (Fu–Ren 2024, *Incidence estimates for
$\alpha$-dimensional tubes and $\beta$-dimensional balls in $\mathbb{R}^2$*, *J. Fractal Geom.*
11 (2024), 1–30, Theorem 1.5), proved unconditionally under standard Lean axioms via the high-low
Gaussian
Fourier $L^2$ method.

For every $d \le 2$ (in particular $1 < d \le 2$) and $\varepsilon > 0$, there exists a constant
$C > 0$ depending only on $(d, \varepsilon)$ such that for all scales $\eta \in (0, 1)$,
constants $K_P, K_L \ge 0$, and finite sets $P, L \subseteq \overline{B}(0, 1) \subset \mathbb{R}^2$
which are Katz–Tao $(\eta, d, K_P)$- and $(\eta, d, K_L)$-sets respectively,
$$I_\eta(P, L) \le
  C\,\eta^{-\theta(d) - \varepsilon}\,(K_P K_L)^{\theta(d)}\,(\# P \cdot \# L)^{1 - \theta(d)},$$
where $\theta(d) = (\max(2d - 1, 2))^{-1}$ is `Metric.fuRenExp d`. -/
theorem fuRen_planar_tube_incidence
    {d ε : ℝ} (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η K_P K_L : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L →
        (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
        Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2))) →
        (slopeTubeIncidences η P L : ℝ) ≤
          C * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
            ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp d) := by
  set c_inc : ℝ := 4 / √34 * Real.exp (-3 * π / 4)
  set C_lo : ℝ := Real.exp π
  set C_base : ℝ := 30000 * Real.exp (10 * π)
  set C_reg : ℝ := if d ≤ 3 / 2 then 1 + 2 / ε else (1 - (2 : ℝ) ^ ((3 - 2 * d) / 2))⁻¹
  have hC_reg_pos : 0 < C_reg := by
    dsimp only [C_reg]
    split_ifs with hd_case
    · positivity
    · exact inv_pos.mpr (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [not_le.mp hd_case])))
  refine ⟨(C_lo + C_base * (C_reg + 4)) / c_inc + 1, by positivity, ?_⟩
  intro η K_P K_L P L hη0 hη1 hKP hKL hP hL hKT_P hKT_L
  by_cases hPL0 : P.card = 0 ∨ L.card = 0
  · have hinc0 : slopeTubeIncidences η P L = 0 := by
      rcases hPL0 with hP0 | hL0
      · rw [Finset.card_eq_zero.mp hP0, slopeTubeIncidences_def]; simp
      · rw [Finset.card_eq_zero.mp hL0, slopeTubeIncidences_def]; simp
    have hKL_nn : 0 ≤ K_P * K_L := mul_nonneg hKP hKL
    rw [hinc0, Nat.cast_zero]; positivity
  push Not at hPL0
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hPL0.1)
  have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hPL0.2)
  have hPL_pos : (0 : ℝ) < (P.card : ℝ) * (L.card : ℝ) := mul_pos hP_pos hL_pos
  have hKT_pos : ∀ {Q : Finset (EuclideanSpace ℝ (Fin 2))} {K : ℝ}, Q.card ≠ 0 →
      Metric.IsKatzTaoSet η d K (Q : Set (EuclideanSpace ℝ (Fin 2))) → 0 < K := by
    intro Q K hQ hKT
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ)
    have h1 := hKT.ncard_inter_closedBall_le q le_rfl
    rw [div_self hη0.ne', Real.one_rpow, mul_one] at h1
    have hpos : 0 < ((Q : Set _) ∩ Metric.closedBall q η).ncard :=
      (Set.ncard_pos (Q.finite_toSet.inter_of_left _)).mpr
        ⟨q, hq, Metric.mem_closedBall_self hη0.le⟩
    have h1' : (1 : ℝ) ≤ (((Q : Set _) ∩ Metric.closedBall q η).ncard : ℝ) := by exact_mod_cast hpos
    linarith
  have hKPL_pos : 0 < K_P * K_L := mul_pos (hKT_pos hPL0.1 hKT_P) (hKT_pos hPL0.2 hKT_L)
  have hB_le : √((P.card : ℝ) * (L.card : ℝ)) ≤ √(K_P * K_L) * η ^ (-d) := by
    have hP_le : (P.card : ℝ) ≤ K_P * (1 / η) ^ d := by
      have hb := hKT_P.ncard_inter_closedBall_le 0 hη1.le
      rwa [inter_eq_left.mpr fun p hp ↦ hP p hp, Set.ncard_coe_finset] at hb
    have hL_le : (L.card : ℝ) ≤ K_L * (1 / η) ^ d := by
      have hb := hKT_L.ncard_inter_closedBall_le 0 hη1.le
      rwa [inter_eq_left.mpr fun ℓ hℓ ↦ hL ℓ hℓ, Set.ncard_coe_finset] at hb
    have hpow : (1 / η) ^ d * (1 / η) ^ d = η ^ (-2 * d) := by
      rw [one_div, Real.inv_rpow hη0.le, ← Real.rpow_neg hη0.le, ← Real.rpow_add hη0]
      congr 1; ring
    have hPL_le : (P.card : ℝ) * (L.card : ℝ) ≤ K_P * K_L * η ^ (-2 * d) := by
      calc (P.card : ℝ) * (L.card : ℝ)
          ≤ (K_P * (1 / η) ^ d) * (K_L * (1 / η) ^ d) :=
            mul_le_mul hP_le hL_le hL_pos.le (by positivity)
        _ = K_P * K_L * ((1 / η) ^ d * (1 / η) ^ d) := by ring
        _ = K_P * K_L * η ^ (-2 * d) := by rw [hpow]
    have hsq := Real.sqrt_le_sqrt hPL_le
    have hηrt : √(η ^ (-2 * d)) = η ^ (-d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hη0.le]; congr 1; ring
    rwa [Real.sqrt_mul hKPL_pos.le, hηrt] at hsq
  by_cases hd_case : d ≤ 3 / 2
  · have hCreg_eq : C_reg = 1 + 2 / ε := ite_eq_left hd_case
    rw [hCreg_eq]
    exact fuRen_regime_small hd_case hε hη0 hη1 hPL_pos hB_le
      (highLow_split_bound hd2 hη0 hη1 le_rfl hP hL hKT_P hKT_L)
  · have hCreg_eq : C_reg = (1 - (2 : ℝ) ^ ((3 - 2 * d) / 2))⁻¹ := ite_eq_right hd_case
    rw [hCreg_eq]
    exact fuRen_regime_large (not_le.mp hd_case) hε hη0 hη1 hKPL_pos hPL_pos hB_le
      (fun R hR1 ↦ highLow_split_bound hd2 hη0 hη1 hR1 hP hL hKT_P hKT_L)

end HighLowProof

end Metric
