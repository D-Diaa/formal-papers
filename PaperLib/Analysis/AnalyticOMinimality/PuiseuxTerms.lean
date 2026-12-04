module

public import PaperLib.Analysis.AnalyticOMinimality.StrongOMinimality
public import PaperLib.Analysis.AnalyticOMinimality.SubanalyticQE
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convergent Puiseux Germs and Polynomial Boundedness of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Using the global quantifier elimination and term-function Skolemization proved in
`SubanalyticQE.lean`, we show that every unary $\mathcal{L}_{\mathrm{an}}^{\mathbb{Q}}$-term
function composed with a convergent Puiseux germ at $0^+$ is again a convergent Puiseux germ.
From this we deduce:
1. First-order o-minimality (`Real.isOMinimal_anPower_bot`) and strong o-minimality
   (`Real.isStronglyOMinimal_anPower_bot`) of `realExpansion (anPowerFamily ⊥)` on `ℝ`.
2. Polynomial boundedness (`Real.isPolynomiallyBounded_anPower_bot`) of the induced geometric
   o-minimal structure on `ℝ`.
3. Exact exponent field `ℚ` (`Real.definableExponents_anPower_bot`).
-/

public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

/-! ### 1. Convergent Puiseux Germs at `0⁺` -/

private def IsPuiseuxGerm (f : ℝ → ℝ) : Prop :=
  ∃ (d : ℕ) (k : ℤ) (g : ℝ → ℝ),
    0 < d ∧ AnalyticAt ℝ g 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = t ^ ((k : ℝ) / (d : ℕ)) * g (t ^ ((1 : ℝ) / (d : ℕ)))

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa [Real.zero_rpow hp.ne'] using h1

private lemma analyticAt_comp_pow {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) {m : ℕ} (hm : 0 < m) :
    AnalyticAt ℝ (fun u : ℝ ↦ g (u ^ m)) 0 := by
  have hp : AnalyticAt ℝ (fun u : ℝ ↦ u ^ m) 0 := analyticAt_id.pow m
  have hg0 : AnalyticAt ℝ g ((fun u : ℝ ↦ u ^ m) 0) := by simpa [zero_pow hm.ne'] using hg
  exact AnalyticAt.comp (g := g) (f := fun u : ℝ ↦ u ^ m) hg0 hp

private lemma eventually_pos_nhdsGT_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t :=
  self_mem_nhdsWithin

private lemma isPuiseuxGerm_congr {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᶠ[𝓝[>] (0 : ℝ)] f₂) (hf₁ : IsPuiseuxGerm f₁) : IsPuiseuxGerm f₂ := by
  obtain ⟨d, k, g, hd, hg, heq⟩ := hf₁
  exact ⟨d, k, g, hd, hg, heq.mp (h.mono fun t ht1 ht2 ↦ ht1.symm.trans ht2)⟩

private lemma isPuiseuxGerm_const (c : ℝ) : IsPuiseuxGerm (fun _ ↦ c) := by
  refine ⟨1, 0, fun _ ↦ c, one_pos, analyticAt_const, eventually_pos_nhdsGT_zero.mono fun t _ ↦ ?_⟩
  simp

private lemma isPuiseuxGerm_zero : IsPuiseuxGerm (fun _ ↦ (0 : ℝ)) := isPuiseuxGerm_const 0

private lemma isPuiseuxGerm_add_id (a : ℝ) : IsPuiseuxGerm (fun t ↦ a + t) := by
  refine ⟨1, 0, fun u ↦ a + u, one_pos, analyticAt_const.add analyticAt_id,
    eventually_pos_nhdsGT_zero.mono fun t _ ↦ ?_⟩
  simp

private lemma isPuiseuxGerm_sub_id (a : ℝ) : IsPuiseuxGerm (fun t ↦ a - t) := by
  refine ⟨1, 0, fun u ↦ a - u, one_pos, analyticAt_const.sub analyticAt_id,
    eventually_pos_nhdsGT_zero.mono fun t _ ↦ ?_⟩
  simp

private lemma isPuiseuxGerm_inv : IsPuiseuxGerm (fun t ↦ t⁻¹) := by
  refine ⟨1, -1, fun _ ↦ 1, one_pos, analyticAt_const,
    eventually_pos_nhdsGT_zero.mono fun t ht ↦ ?_⟩
  simp [Real.rpow_neg_one]

private lemma isPuiseuxGerm_neg_inv : IsPuiseuxGerm (fun t ↦ -t⁻¹) := by
  refine ⟨1, -1, fun _ ↦ -1, one_pos, analyticAt_const,
    eventually_pos_nhdsGT_zero.mono fun t ht ↦ ?_⟩
  simp [Real.rpow_neg_one]

private lemma rpow_inv_mul_pow {t : ℝ} (ht : 0 < t) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (t ^ ((1 : ℝ) / ((d * m : ℕ) : ℝ))) ^ m = t ^ ((1 : ℝ) / (d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp

private lemma isPuiseuxGerm_reparam {f : ℝ → ℝ} {d m : ℕ} {k : ℤ} {g : ℝ → ℝ}
    (hd : 0 < d) (hm : 0 < m) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = t ^ ((k : ℝ) / (d : ℕ)) * g (t ^ ((1 : ℝ) / (d : ℕ)))) :
    AnalyticAt ℝ (fun u ↦ g (u ^ m)) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f t = t ^ ((((k * (m : ℤ) : ℤ) : ℝ)) / ((d * m : ℕ) : ℝ)) *
        g ((t ^ ((1 : ℝ) / ((d * m : ℕ) : ℝ))) ^ m) := by
  refine ⟨analyticAt_comp_pow hg hm,
    (heq.and eventually_pos_nhdsGT_zero).mono fun t ⟨hft, ht⟩ ↦ ?_⟩
  rw [hft, rpow_inv_mul_pow ht hd hm]
  congr 2
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp

private lemma isPuiseuxGerm_normal_form {f : ℝ → ℝ} (hf : IsPuiseuxGerm f) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0) ∨
    ∃ (d : ℕ) (k : ℤ) (h : ℝ → ℝ),
      0 < d ∧ AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = t ^ ((k : ℝ) / (d : ℕ)) * h (t ^ ((1 : ℝ) / (d : ℕ))) := by
  obtain ⟨d, k, g, hd, hg, heq⟩ := hf
  have htend : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_rpow_pos_nhdsGT_zero (by positivity)
  by_cases htop : analyticOrderAt g 0 = ⊤
  · left
    have hg0 : ∀ᶠ u in 𝓝 (0 : ℝ), g u = 0 := analyticOrderAt_eq_top.mp htop
    exact (heq.and (htend.eventually hg0)).mono fun t ⟨hft, hgt⟩ ↦ by rw [hft, hgt, mul_zero]
  · right
    obtain ⟨h, hh, hh0, hgh⟩ := hg.analyticOrderAt_ne_top.mp htop
    let m : ℕ := analyticOrderNatAt g 0
    refine ⟨d, k + (m : ℤ), h, hd, hh, hh0, ?_⟩
    have hgh' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        g (t ^ ((1 : ℝ) / (d : ℕ))) =
          (t ^ ((1 : ℝ) / (d : ℕ))) ^ m * h (t ^ ((1 : ℝ) / (d : ℕ))) :=
      (htend.eventually hgh).mono fun t ht ↦ by simpa [sub_zero, smul_eq_mul] using ht
    refine (heq.and (hgh'.and eventually_pos_nhdsGT_zero)).mono fun t ⟨hft, hgt, ht⟩ ↦ ?_
    rw [hft, hgt, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 2
    push_cast
    ring

private lemma isPuiseuxGerm_sign_trichotomy {f : ℝ → ℝ} (hf : IsPuiseuxGerm f) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0) ∨
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t) ∨
    (∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0) := by
  rcases isPuiseuxGerm_normal_form hf with h0 | ⟨d, k, h, hd, hh, hh0, heq⟩
  · exact Or.inl h0
  · have htend : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by positivity)
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · right; right
      have hneg' : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (t ^ ((1 : ℝ) / (d : ℕ))) < 0 :=
        htend.eventually (hh.continuousAt.eventually (Iio_mem_nhds hneg))
      exact (heq.and (hneg'.and eventually_pos_nhdsGT_zero)).mono fun t ⟨hft, hht, ht⟩ ↦ by
        rw [hft]; exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht _) hht
    · right; left
      have hpos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h (t ^ ((1 : ℝ) / (d : ℕ))) :=
        htend.eventually (hh.continuousAt.eventually (Ioi_mem_nhds hpos))
      exact (heq.and (hpos'.and eventually_pos_nhdsGT_zero)).mono fun t ⟨hft, hht, ht⟩ ↦ by
        rw [hft]; exact mul_pos (Real.rpow_pos_of_pos ht _) hht

private lemma isPuiseuxGerm_add {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsPuiseuxGerm f₁) (hf₂ : IsPuiseuxGerm f₂) :
    IsPuiseuxGerm (fun t ↦ f₁ t + f₂ t) := by
  obtain ⟨d₁, k₁, g₁, hd₁, hg₁, heq₁⟩ := hf₁
  obtain ⟨d₂, k₂, g₂, hd₂, hg₂, heq₂⟩ := hf₂
  obtain ⟨h₁_an, h₁_eq⟩ := isPuiseuxGerm_reparam hd₁ hd₂ hg₁ heq₁
  obtain ⟨h₂_an, h₂_eq⟩ := isPuiseuxGerm_reparam hd₂ hd₁ hg₂ heq₂
  have hd : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  let a₁ : ℤ := k₁ * (d₂ : ℤ)
  let a₂ : ℤ := k₂ * (d₁ : ℤ)
  let a : ℤ := min a₁ a₂
  let n₁ : ℕ := (a₁ - a).toNat
  let n₂ : ℕ := (a₂ - a).toNat
  have hn₁ : (a : ℝ) + (n₁ : ℝ) = (a₁ : ℝ) := by
    have h0 : 0 ≤ a₁ - a := sub_nonneg.mpr (min_le_left _ _)
    have hz : a + (n₁ : ℤ) = a₁ := by dsimp only [n₁]; omega
    exact_mod_cast hz
  have hn₂ : (a : ℝ) + (n₂ : ℝ) = (a₂ : ℝ) := by
    have h0 : 0 ≤ a₂ - a := sub_nonneg.mpr (min_le_right _ _)
    have hz : a + (n₂ : ℤ) = a₂ := by dsimp only [n₂]; omega
    exact_mod_cast hz
  let h : ℝ → ℝ := fun u ↦ u ^ n₁ * g₁ (u ^ d₂) + u ^ n₂ * g₂ (u ^ d₁)
  have hh : AnalyticAt ℝ h 0 :=
    ((analyticAt_id.pow n₁).mul h₁_an).add ((analyticAt_id.pow n₂).mul h₂_an)
  refine ⟨d₁ * d₂, a, h, hd, hh, ?_⟩
  refine (h₁_eq.and (h₂_eq.and eventually_pos_nhdsGT_zero)).mono fun t ⟨ht1, ht2, ht⟩ ↦ ?_
  have hcomm : d₂ * d₁ = d₁ * d₂ := Nat.mul_comm d₂ d₁
  rw [hcomm] at ht2
  dsimp only
  rw [ht1, ht2]
  dsimp only [h]
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  have hp1 : t ^ ((a : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) *
      (t ^ ((1 : ℝ) / ((d₁ * d₂ : ℕ) : ℝ))) ^ n₁ =
      t ^ ((a₁ : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; rw [← hn₁]; ring
  have hp2 : t ^ ((a : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) *
      (t ^ ((1 : ℝ) / ((d₁ * d₂ : ℕ) : ℝ))) ^ n₂ =
      t ^ ((a₂ : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; rw [← hn₂]; ring
  rw [hp1, hp2]

private lemma isPuiseuxGerm_mul {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsPuiseuxGerm f₁) (hf₂ : IsPuiseuxGerm f₂) :
    IsPuiseuxGerm (fun t ↦ f₁ t * f₂ t) := by
  obtain ⟨d₁, k₁, g₁, hd₁, hg₁, heq₁⟩ := hf₁
  obtain ⟨d₂, k₂, g₂, hd₂, hg₂, heq₂⟩ := hf₂
  obtain ⟨h₁_an, h₁_eq⟩ := isPuiseuxGerm_reparam hd₁ hd₂ hg₁ heq₁
  obtain ⟨h₂_an, h₂_eq⟩ := isPuiseuxGerm_reparam hd₂ hd₁ hg₂ heq₂
  refine ⟨d₁ * d₂, k₁ * (d₂ : ℤ) + k₂ * (d₁ : ℤ),
    fun u ↦ g₁ (u ^ d₂) * g₂ (u ^ d₁), Nat.mul_pos hd₁ hd₂, h₁_an.mul h₂_an, ?_⟩
  refine (h₁_eq.and (h₂_eq.and eventually_pos_nhdsGT_zero)).mono fun t ⟨ht1, ht2, ht⟩ ↦ ?_
  have hcomm : d₂ * d₁ = d₁ * d₂ := Nat.mul_comm d₂ d₁
  rw [hcomm] at ht2
  dsimp only
  rw [ht1, ht2]
  have hpow : t ^ ((((k₁ * (d₂ : ℤ) + k₂ * (d₁ : ℤ) : ℤ) : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ)) =
      t ^ ((((k₁ * (d₂ : ℤ) : ℤ) : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ)) *
      t ^ ((((k₂ * (d₁ : ℤ) : ℤ) : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ)) := by
    rw [← Real.rpow_add ht]; congr 1; push_cast; ring
  rw [hpow]; ring

private lemma isPuiseuxGerm_sub {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsPuiseuxGerm f₁) (hf₂ : IsPuiseuxGerm f₂) :
    IsPuiseuxGerm (fun t ↦ f₁ t - f₂ t) := by
  simpa [sub_eq_add_neg] using
    isPuiseuxGerm_add hf₁ (isPuiseuxGerm_mul (isPuiseuxGerm_const (-1)) hf₂)

private lemma isPuiseuxGerm_powerUnary_rat (q : ℚ) {f : ℝ → ℝ} (hf : IsPuiseuxGerm f) :
    IsPuiseuxGerm (fun t ↦ powerUnaryFun (q : ℝ) ![f t]) := by
  rcases isPuiseuxGerm_normal_form hf with h0 | ⟨d, k, h, hd, hh, hh0, heq⟩
  · refine isPuiseuxGerm_congr ?_ isPuiseuxGerm_zero
    exact h0.mono fun t ht ↦ by simp [powerUnaryFun_apply, ht]
  · have htend : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by positivity)
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 := by
        have hhneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (t ^ ((1 : ℝ) / (d : ℕ))) < 0 :=
          htend.eventually (hh.continuousAt.eventually (Iio_mem_nhds hneg))
        exact (heq.and (hhneg.and eventually_pos_nhdsGT_zero)).mono fun t ⟨hft, hht, ht⟩ ↦ by
          rw [hft]; exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht _) hht
      refine isPuiseuxGerm_congr ?_ isPuiseuxGerm_zero
      exact hlt.mono fun t ht ↦ by simp [powerUnaryFun_apply, not_lt.mpr ht.le]
    · let a : ℤ := q.num
      let b : ℕ := q.den
      have hb : 0 < b := q.pos
      have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_def q
      have h0b : (0 : ℝ) ^ b = 0 := zero_pow hb.ne'
      have hhb_an : AnalyticAt ℝ (fun u : ℝ ↦ h (u ^ b)) 0 := analyticAt_comp_pow hh hb
      have hhb_pos : 0 < (fun u : ℝ ↦ h (u ^ b)) 0 := by simpa [h0b] using hpos
      let φ : ℝ → ℝ := fun u ↦ Real.exp ((q : ℝ) * Real.log (h (u ^ b)))
      have hφ_an : AnalyticAt ℝ φ 0 :=
        (analyticAt_const.mul (hhb_an.log hhb_pos)).rexp'
      refine ⟨d * b, k * a, φ, Nat.mul_pos hd hb, hφ_an, ?_⟩
      have hhpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h (t ^ ((1 : ℝ) / (d : ℕ))) :=
        htend.eventually (hh.continuousAt.eventually (Ioi_mem_nhds hpos))
      refine (heq.and (hhpos.and eventually_pos_nhdsGT_zero)).mono fun t ⟨hft, hht, ht⟩ ↦ ?_
      have hft_pos : 0 < f t := by rw [hft]; exact mul_pos (Real.rpow_pos_of_pos ht _) hht
      dsimp only
      rw [powerUnaryFun_of_pos (q : ℝ) (x := ![f t]) (by simpa using hft_pos),
        Matrix.cons_val_zero, hft]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hht.le]
      rw [← Real.rpow_mul ht.le]
      have hexp1 : ((k : ℝ) / (d : ℕ)) * (q : ℝ) = ((k * a : ℤ) : ℝ) / ((d * b : ℕ) : ℝ) := by
        rw [hq_eq]; push_cast; ring
      have hexp2 : h (t ^ ((1 : ℝ) / (d : ℕ))) ^ (q : ℝ) =
          φ (t ^ ((1 : ℝ) / ((d * b : ℕ) : ℝ))) := by
        dsimp only [φ]
        rw [rpow_inv_mul_pow ht hd hb, Real.rpow_def_of_pos hht, mul_comm]
      rw [hexp1, hexp2]

private lemma isPuiseuxGerm_analytic_of_mem_Icc {f : ℝ → ℝ} (hf : IsPuiseuxGerm f)
    (hIcc : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (d : ℕ) (φ : ℝ → ℝ), 0 < d ∧ AnalyticAt ℝ φ 0 ∧ φ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = φ (t ^ ((1 : ℝ) / (d : ℕ))) := by
  rcases isPuiseuxGerm_normal_form hf with h0 | ⟨d, k, h, hd, hh, hh0, heq⟩
  · refine ⟨1, fun _ ↦ 0, one_pos, analyticAt_const, ⟨by norm_num, by norm_num⟩, h0⟩
  · have htend : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by positivity)
    have hk_nonneg : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk_neg : (k : ℝ) / (d : ℕ) < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) (Nat.cast_pos.mpr hd)
      have hpow_top : Tendsto (fun t : ℝ ↦ t ^ ((k : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_rpow_neg_nhdsGT_zero hk_neg
      have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 / |h 0| < t ^ ((k : ℝ) / (d : ℕ)) :=
        hpow_top.eventually (eventually_gt_atTop _)
      have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |h 0| / 2 < |h (t ^ ((1 : ℝ) / (d : ℕ)))| := by
        have hcont : ContinuousAt (fun u ↦ |h u|) 0 :=
          continuous_abs.continuousAt.comp hh.continuousAt
        have hpos : |h 0| / 2 < |h 0| := half_lt_self (abs_pos.mpr hh0)
        exact htend.eventually (hcont.eventually (Ioi_mem_nhds hpos))
      have hev := (heq.and (hIcc.and (hbig.and (hsmall.and eventually_pos_nhdsGT_zero))))
      obtain ⟨t, hft, htIcc, htbig, htsmall, ht⟩ := hev.exists
      have h1 : |f t| ≤ 1 := abs_le.mpr htIcc
      have h2 : |f t| = t ^ ((k : ℝ) / (d : ℕ)) * |h (t ^ ((1 : ℝ) / (d : ℕ)))| := by
        rw [hft, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      have h3 : 1 < |f t| := by
        rw [h2]
        have hpos1 : 0 < 2 / |h 0| := div_pos two_pos (abs_pos.mpr hh0)
        have hpos2 : 0 < |h 0| / 2 := half_pos (abs_pos.mpr hh0)
        have hprod := mul_lt_mul'' htbig htsmall hpos1.le hpos2.le
        have hcancel : (2 / |h 0|) * (|h 0| / 2) = 1 := by
          have hne : |h 0| ≠ 0 := (abs_pos.mpr hh0).ne'
          field_simp
        linarith
      linarith
    let m : ℕ := k.toNat
    have hm : (m : ℝ) = (k : ℝ) := by
      have : (m : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
      exact_mod_cast this
    let φ : ℝ → ℝ := fun u ↦ u ^ m * h u
    have hφ : AnalyticAt ℝ φ 0 := (analyticAt_id.pow m).mul hh
    have hfeq : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = φ (t ^ ((1 : ℝ) / (d : ℕ))) := by
      refine (heq.and eventually_pos_nhdsGT_zero).mono fun t ⟨hft, ht⟩ ↦ ?_
      rw [hft]; dsimp only [φ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 2; rw [hm]; ring
    have hφ0 : φ 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
        (hφ.continuousAt.tendsto.comp htend).congr' (hfeq.mono fun _ h ↦ h.symm)
      exact isClosed_Icc.mem_of_tendsto hlim hIcc
    exact ⟨d, φ, hd, hφ, hφ0, hfeq⟩

private lemma isPuiseuxGerm_restrictedAnalytic {k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : G ∈ restrictedAnalyticFamily k) {h : Fin k → ℝ → ℝ}
    (hh : ∀ i, IsPuiseuxGerm (h i)) :
    IsPuiseuxGerm (fun t ↦ G (fun i ↦ h i t)) := by
  obtain ⟨g, hg, rfl⟩ := hG
  have hcoord : ∀ i : Fin k,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), h i t ∈ Set.Icc (-1 : ℝ) 1) ∨
      (∀ᶠ t in 𝓝[>] (0 : ℝ), h i t ∉ Set.Icc (-1 : ℝ) 1) := by
    intro i
    have hlow := isPuiseuxGerm_sign_trichotomy (isPuiseuxGerm_add (hh i) (isPuiseuxGerm_const 1))
    have hhi := isPuiseuxGerm_sign_trichotomy (isPuiseuxGerm_sub (isPuiseuxGerm_const 1) (hh i))
    rcases hlow with h1 | h1 | h1
    · rcases hhi with h2 | h2 | h2
      · exact Or.inl ((h1.and h2).mono fun t ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩)
      · exact Or.inl ((h1.and h2).mono fun t ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩)
      · exact Or.inr (h2.mono fun t b hmem ↦ by linarith [hmem.2])
    · rcases hhi with h2 | h2 | h2
      · exact Or.inl ((h1.and h2).mono fun t ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩)
      · exact Or.inl ((h1.and h2).mono fun t ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩)
      · exact Or.inr (h2.mono fun t b hmem ↦ by linarith [hmem.2])
    · exact Or.inr (h1.mono fun t a hmem ↦ by linarith [hmem.1])
  by_cases hout : ∃ i : Fin k, ∀ᶠ t in 𝓝[>] (0 : ℝ), h i t ∉ Set.Icc (-1 : ℝ) 1
  · obtain ⟨i, hi⟩ := hout
    refine isPuiseuxGerm_congr ?_ isPuiseuxGerm_zero
    exact hi.mono fun t ht ↦ by
      symm
      exact Set.indicator_of_notMem (s := unitCube k) (fun hmem ↦ ht (hmem i trivial)) g
  · push Not at hout
    have hin : ∀ i : Fin k, ∀ᶠ t in 𝓝[>] (0 : ℝ), h i t ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ (hcoord i).resolve_right (hout i)
    choose d φ hd hφ_an hφ0 hφ_eq using
      fun i : Fin k ↦ isPuiseuxGerm_analytic_of_mem_Icc (hh i) (hin i)
    let D : ℕ := ∏ i : Fin k, d i
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hd i
    have hd_dvd : ∀ i : Fin k, d i ∣ D := fun i ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    let m : Fin k → ℕ := fun i ↦ D / d i
    have hdm : ∀ i : Fin k, d i * m i = D := fun i ↦ Nat.mul_div_cancel' (hd_dvd i)
    have hm_pos : ∀ i : Fin k, 0 < m i := fun i ↦ by
      by_contra h0
      have hm0 : m i = 0 := Nat.eq_zero_of_not_pos h0
      have hD0 := hdm i
      rw [hm0, mul_zero] at hD0
      omega
    let ψ : ℝ → Fin k → ℝ := fun u i ↦ φ i (u ^ m i)
    have hψ_an : AnalyticAt ℝ ψ 0 := AnalyticAt.pi fun i ↦ analyticAt_comp_pow (hφ_an i) (hm_pos i)
    have hψ0 : ψ 0 ∈ unitCube k := fun i _ ↦ by
      dsimp only [ψ]; rw [zero_pow (hm_pos i).ne']; exact hφ0 i
    have hgψ : AnalyticAt ℝ (g ∘ ψ) 0 := (hg (ψ 0) hψ0).comp hψ_an
    refine ⟨D, 0, g ∘ ψ, hD_pos, hgψ, ?_⟩
    have hin_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin k, h i t ∈ Set.Icc (-1 : ℝ) 1 :=
      eventually_all.mpr hin
    have heq_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin k, h i t = φ i (t ^ ((1 : ℝ) / (d i : ℕ))) :=
      eventually_all.mpr hφ_eq
    refine (hin_all.and (heq_all.and eventually_pos_nhdsGT_zero)).mono fun t ⟨htin, hteq, ht⟩ ↦ ?_
    have hcube : (fun i ↦ h i t) ∈ unitCube k := fun i _ ↦ htin i
    dsimp only
    rw [Set.indicator_of_mem hcube]
    simp only [Int.cast_zero, zero_div, Real.rpow_zero, one_mul, Function.comp_apply]
    congr 1
    ext i
    dsimp only [ψ]
    rw [hteq i]
    congr 1
    have := rpow_inv_mul_pow ht (hd i) (hm_pos i)
    rw [hdm i] at this
    exact this.symm

/-! ### 2. Closure Under `IsTermFun` and `IsQFDefinableIn` in `anPowerFamily ⊥` -/

private lemma isPuiseuxGerm_termFun {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun (anPowerFamily ⊥) f) {γ : Fin n → ℝ → ℝ}
    (hγ : ∀ i, IsPuiseuxGerm (γ i)) :
    IsPuiseuxGerm (fun t ↦ f (fun i ↦ γ i t)) := by
  induction hf with
  | proj i => exact hγ i
  | const r => exact isPuiseuxGerm_const r
  | add _ _ ih₁ ih₂ => exact isPuiseuxGerm_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact isPuiseuxGerm_mul ih₁ ih₂
  | @apply k g hg args _ ih =>
    rcases hg with hAn | hPow
    · exact isPuiseuxGerm_restrictedAnalytic hAn ih
    · rcases k with _ | _ | k
      · exact False.elim hPow
      · obtain ⟨r, hr, rfl⟩ := hPow
        obtain ⟨q, rfl⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hr
        have harg : (fun t ↦ powerUnaryFun (q : ℝ) (fun j ↦ args j (fun i ↦ γ i t))) =
            fun t ↦ powerUnaryFun (q : ℝ) ![args 0 (fun i ↦ γ i t)] := by
          ext t; congr 1; ext j; fin_cases j; rfl
        simpa [harg] using isPuiseuxGerm_powerUnary_rat q (ih 0)
      · exact False.elim hPow

private lemma eventually_mem_or_notMem_of_isQFDefinableIn {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn (anPowerFamily ⊥) S) {γ : Fin n → ℝ → ℝ}
    (hγ : ∀ i, IsPuiseuxGerm (γ i)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (fun i ↦ γ i t) ∈ S) ∨
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (fun i ↦ γ i t) ∉ S) := by
  induction hS with
  | @sublevel f g hf hg =>
    have hd : IsPuiseuxGerm (fun t ↦ g (fun i ↦ γ i t) - f (fun i ↦ γ i t)) :=
      isPuiseuxGerm_sub (isPuiseuxGerm_termFun hg hγ) (isPuiseuxGerm_termFun hf hγ)
    rcases isPuiseuxGerm_sign_trichotomy hd with h0 | hpos | hneg
    · exact Or.inl (h0.mono fun t ht ↦ by simp only [mem_basicSublevelSet_iff]; linarith)
    · exact Or.inl (hpos.mono fun t ht ↦ by simp only [mem_basicSublevelSet_iff]; linarith)
    · exact Or.inr (hneg.mono fun t ht hle ↦ by
        simp only [mem_basicSublevelSet_iff] at hle; linarith)
  | empty => exact Or.inr (Eventually.of_forall fun _ ↦ id)
  | univ => exact Or.inl (Eventually.of_forall fun _ ↦ trivial)
  | compl _ ih =>
    rcases ih with h1 | h2
    · exact Or.inr (h1.mono fun _ h hc ↦ hc h)
    · exact Or.inl h2
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with h1 | h1
    · exact Or.inl (h1.mono fun _ h ↦ Or.inl h)
    · rcases ih₂ with h2 | h2
      · exact Or.inl (h2.mono fun _ h ↦ Or.inr h)
      · exact Or.inr ((h1.and h2).mono fun _ ⟨hn1, hn2⟩ h ↦ h.elim hn1 hn2)
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with h1 | h1
    · rcases ih₂ with h2 | h2
      · exact Or.inl ((h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ ⟨ha, hb⟩)
      · exact Or.inr (h2.mono fun _ hn h ↦ hn h.2)
    · exact Or.inr (h1.mono fun _ hn h ↦ hn h.1)

/-! ### 3. O-Minimality and Strong O-Minimality of `anPowerFamily ⊥` -/

/-- Every set definable (with parameters) in `realExpansion (anPowerFamily ⊥)` is already
quantifier-free definable in `anPowerFamily ⊥`. -/
theorem isQFDefinableIn_of_definable_anPower_bot {A : Set ℝ} {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : A.Definable (realExpansion (anPowerFamily ⊥)) S) :
    IsQFDefinableIn (anPowerFamily ⊥) S := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp ((realExpansion_definable_iff_empty A).mp hS)
  have hqf := isQFDefinableIn_realize_anPower_bot (k := n) (n := 0) φ
  refine hqf.of_eq ?_
  ext z
  simp only [mem_ofPred_eq]
  change BoundedFormula.Realize φ (z ∘ Fin.castAdd 0) (z ∘ Fin.natAdd n) ↔
    BoundedFormula.Realize φ z Fin.elim0
  exact iff_of_eq
    (congrArg₂ (BoundedFormula.Realize φ) (funext fun i ↦ rfl) (Subsingleton.elim _ _))

private lemma notMem_frontier_of_eventually_Ioo {A : Set ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) (hconst : Set.Ioo a b ⊆ A ∨ Set.Ioo a b ⊆ Aᶜ) :
    x ∉ frontier A := by
  rcases hconst with hsub | hsub
  · intro hfr
    exact hfr.2 (mem_interior.mpr ⟨Set.Ioo a b, hsub, isOpen_Ioo, hx⟩)
  · intro hfr
    have hx_int : x ∈ interior Aᶜ := mem_interior.mpr ⟨Set.Ioo a b, hsub, isOpen_Ioo, hx⟩
    rw [interior_compl] at hx_int
    exact hx_int hfr.1

private lemma eventually_nhdsGT_zero_iff {P : ℝ → Prop} :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), P t) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t ht1 ht2 ↦
      h (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1]; exact ht2) ht1⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t hdist ht1 ↦
      h t ht1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1] at hdist; exact hdist)⟩⟩

private lemma finite_frontier_of_isQFDefinableIn_fin1 {A : Set ℝ}
    (hA : IsQFDefinableIn (anPowerFamily ⊥) {x : Fin 1 → ℝ | x 0 ∈ A}) :
    (frontier A).Finite := by
  have hgerm : ∀ γ : ℝ → ℝ, IsPuiseuxGerm γ →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ A) ∨ (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∉ A) := fun γ hγ ↦ by
    have h := eventually_mem_or_notMem_of_isQFDefinableIn hA (γ := fun _ ↦ γ) (fun _ ↦ hγ)
    simpa [mem_ofPred_eq] using h
  have hpos_ray : ∃ M₁ : ℝ, 0 < M₁ ∧ (Set.Ioi M₁ ⊆ A ∨ Set.Ioi M₁ ⊆ Aᶜ) := by
    rcases hgerm (fun t ↦ t⁻¹) isPuiseuxGerm_inv with h | h
    · obtain ⟨δ, hδ, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inl fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := lt_trans (inv_pos.mpr hδ) hx
      simpa using hsub x⁻¹ (inv_pos.mpr hx_pos) ((inv_lt_comm₀ hx_pos hδ).mpr hx)
    · obtain ⟨δ, hδ, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inr fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := lt_trans (inv_pos.mpr hδ) hx
      simpa using hsub x⁻¹ (inv_pos.mpr hx_pos) ((inv_lt_comm₀ hx_pos hδ).mpr hx)
  have hneg_ray : ∃ M₂ : ℝ, 0 < M₂ ∧ (Set.Iio (-M₂) ⊆ A ∨ Set.Iio (-M₂) ⊆ Aᶜ) := by
    rcases hgerm (fun t ↦ -t⁻¹) isPuiseuxGerm_neg_inv with h | h
    · obtain ⟨δ, hδ, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inl fun x hx ↦ ?_⟩
      have hx_neg : x < 0 := lt_trans hx (neg_lt_zero.mpr (inv_pos.mpr hδ))
      have hgt : δ⁻¹ < -x := by change x < -δ⁻¹ at hx; linarith
      simpa using hsub (-x)⁻¹ (inv_pos.mpr (neg_pos.mpr hx_neg))
        ((inv_lt_comm₀ (neg_pos.mpr hx_neg) hδ).mpr hgt)
    · obtain ⟨δ, hδ, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inr fun x hx ↦ ?_⟩
      have hx_neg : x < 0 := lt_trans hx (neg_lt_zero.mpr (inv_pos.mpr hδ))
      have hgt : δ⁻¹ < -x := by change x < -δ⁻¹ at hx; linarith
      simpa using hsub (-x)⁻¹ (inv_pos.mpr (neg_pos.mpr hx_neg))
        ((inv_lt_comm₀ (neg_pos.mpr hx_neg) hδ).mpr hgt)
  obtain ⟨M₁, hM₁, hray₁⟩ := hpos_ray
  obtain ⟨M₂, hM₂, hray₂⟩ := hneg_ray
  let M : ℝ := max M₁ M₂
  have hfr_sub : frontier A ⊆ Set.Icc (-M) M := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hlt' : x < -M₂ := lt_of_lt_of_le hlt (neg_le_neg (le_max_right M₁ M₂))
      rcases hray₂ with hsub | hsub
      · exact hx.2 (mem_interior.mpr ⟨Set.Iio (-M₂), hsub, isOpen_Iio, hlt'⟩)
      · have : x ∈ interior Aᶜ := mem_interior.mpr ⟨Set.Iio (-M₂), hsub, isOpen_Iio, hlt'⟩
        rw [interior_compl] at this; exact this hx.1
    · by_contra hlt; push Not at hlt
      have hlt' : M₁ < x := lt_of_le_of_lt (le_max_left M₁ M₂) hlt
      rcases hray₁ with hsub | hsub
      · exact hx.2 (mem_interior.mpr ⟨Set.Ioi M₁, hsub, isOpen_Ioi, hlt'⟩)
      · have : x ∈ interior Aᶜ := mem_interior.mpr ⟨Set.Ioi M₁, hsub, isOpen_Ioi, hlt'⟩
        rw [interior_compl] at this; exact this hx.1
  have hloc : ∀ a : ℝ, ∃ δ : ℝ, 0 < δ ∧ frontier A ∩ Set.Ioo (a - δ) (a + δ) ⊆ {a} := by
    intro a
    have hR : ∃ δ₁ : ℝ, 0 < δ₁ ∧ (Set.Ioo a (a + δ₁) ⊆ A ∨ Set.Ioo a (a + δ₁) ⊆ Aᶜ) := by
      rcases hgerm (fun t ↦ a + t) (isPuiseuxGerm_add_id a) with h | h
      · obtain ⟨δ₁, hδ₁, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
        refine ⟨δ₁, hδ₁, Or.inl fun x ⟨h1, h2⟩ ↦ ?_⟩
        simpa using hsub (x - a) (sub_pos.mpr h1) (by linarith)
      · obtain ⟨δ₁, hδ₁, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
        refine ⟨δ₁, hδ₁, Or.inr fun x ⟨h1, h2⟩ ↦ ?_⟩
        simpa using hsub (x - a) (sub_pos.mpr h1) (by linarith)
    have hL : ∃ δ₂ : ℝ, 0 < δ₂ ∧ (Set.Ioo (a - δ₂) a ⊆ A ∨ Set.Ioo (a - δ₂) a ⊆ Aᶜ) := by
      rcases hgerm (fun t ↦ a - t) (isPuiseuxGerm_sub_id a) with h | h
      · obtain ⟨δ₂, hδ₂, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
        refine ⟨δ₂, hδ₂, Or.inl fun x ⟨h1, h2⟩ ↦ ?_⟩
        simpa using hsub (a - x) (sub_pos.mpr h2) (by linarith)
      · obtain ⟨δ₂, hδ₂, hsub⟩ := eventually_nhdsGT_zero_iff.mp h
        refine ⟨δ₂, hδ₂, Or.inr fun x ⟨h1, h2⟩ ↦ ?_⟩
        simpa using hsub (a - x) (sub_pos.mpr h2) (by linarith)
    obtain ⟨δ₁, hδ₁, hR_sub⟩ := hR
    obtain ⟨δ₂, hδ₂, hL_sub⟩ := hL
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hxfr, hx1, hx2⟩ ↦ ?_⟩
    rcases lt_trichotomy x a with hlt | heq | hgt
    · exact False.elim (notMem_frontier_of_eventually_Ioo
        ⟨by linarith [min_le_right δ₁ δ₂], hlt⟩ hL_sub hxfr)
    · exact heq
    · exact False.elim (notMem_frontier_of_eventually_Ioo
        ⟨hgt, by linarith [min_le_left δ₁ δ₂]⟩ hR_sub hxfr)
  choose δ hδ_pos hδ_iso using hloc
  obtain ⟨t, _, ht_fin, ht_cov⟩ := (isCompact_Icc (a := -M) (b := M)).elim_finite_subcover_image
    (fun a _ ↦ isOpen_Ioo (a := a - δ a) (b := a + δ a))
    (fun a ha ↦ Set.mem_biUnion ha ⟨by linarith [hδ_pos a], by linarith [hδ_pos a]⟩)
  refine ht_fin.subset fun x hxfr ↦ ?_
  obtain ⟨a, ha_t, hxa⟩ := Set.mem_iUnion₂.mp (ht_cov (hfr_sub hxfr))
  have hxa_eq : x = a := Set.mem_singleton_iff.mp (hδ_iso a ⟨hxfr, hxa⟩)
  exact hxa_eq ▸ ha_t

/-- First-order o-minimality of `realExpansion (anPowerFamily ⊥)` on `ℝ`. -/
theorem isOMinimal_anPower_bot :
    (realExpansion (anPowerFamily ⊥)).IsOMinimal ℝ := by
  rw [FirstOrder.Language.isOMinimal_iff]
  intro S hS
  have hqf : IsQFDefinableIn (anPowerFamily ⊥) {x : Fin 1 → ℝ | x 0 ∈ S} :=
    isQFDefinableIn_of_definable_anPower_bot hS
  have hfin : (frontier S).Finite := finite_frontier_of_isQFDefinableIn_fin1 hqf
  have hle : (frontier S).encard ≤ (hfin.toFinset.card : ℕ) := by
    rw [hfin.encard_eq_coe_toFinset_card]
  exact (hasIntervalComplexityLe_of_frontier_encard_le hle).isFiniteUnionOfPointsAndIntervals

/-- Strong o-minimality of `realExpansion (anPowerFamily ⊥)` on `ℝ`: every model of
`realExpansionTheory (anPowerFamily ⊥)` is o-minimal. -/
theorem isStronglyOMinimal_anPower_bot :
    (realExpansion (anPowerFamily ⊥)).IsStronglyOMinimal ℝ :=
  isStronglyOMinimal_realExpansion_of_isOMinimal isOMinimal_anPower_bot

/-! ### 4. Polynomial Boundedness and Exact Exponent Field `ℚ` for `anPowerFamily ⊥` -/

private lemma isPuiseuxGerm_inv_of_isEventuallyDefinableFun_anPower_bot {f : ℝ → ℝ}
    (hf : (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsEventuallyDefinableFun f) :
    IsPuiseuxGerm (fun t ↦ f t⁻¹) := by
  obtain ⟨a, hgraph⟩ := hf
  have hG_def : (Set.univ : Set ℝ).Definable (realExpansion (anPowerFamily ⊥))
      {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} := by
    have hG := (toOMinimalStructureOfRealExpansion_isDefinable_iff isOMinimal_anPower_bot).mp hgraph
    convert hG using 1
    ext z
    simp [Fin.init]
  have hG_qf : IsQFDefinableIn (anPowerFamily ⊥) {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} :=
    isQFDefinableIn_of_definable_anPower_bot hG_def
  obtain ⟨M, w, hw_term, hw_spec⟩ :=
    exists_termFun_skolem_anPower_bot (n := 1) (k := 1) hG_qf
  have hpiece : ∀ m : Fin M,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), a < t⁻¹ ∧ w m 0 ![t⁻¹] = f t⁻¹) ∨
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ (a < t⁻¹ ∧ w m 0 ![t⁻¹] = f t⁻¹)) := by
    intro m
    let γ : Fin 2 → ℝ → ℝ := ![fun t ↦ t⁻¹, fun t ↦ w m 0 ![t⁻¹] ]
    have hγ : ∀ i : Fin 2, IsPuiseuxGerm (γ i) := fun i ↦ by
      fin_cases i
      · exact isPuiseuxGerm_inv
      · have h1 := isPuiseuxGerm_termFun (hw_term m 0) (γ := fun _ ↦ fun t ↦ t⁻¹)
          (fun _ ↦ isPuiseuxGerm_inv)
        simpa [γ, show ∀ t : ℝ, (fun _ : Fin 1 ↦ t⁻¹) = ![t⁻¹] from fun t ↦ by
          ext j; fin_cases j; rfl] using h1
    have h := eventually_mem_or_notMem_of_isQFDefinableIn hG_qf hγ
    simpa [γ, mem_ofPred_eq] using h
  have hex_m : ∃ m : Fin M, ∀ᶠ t in 𝓝[>] (0 : ℝ), a < t⁻¹ ∧ w m 0 ![t⁻¹] = f t⁻¹ := by
    by_contra hnone
    rw [not_exists] at hnone
    have hall_not : ∀ m : Fin M, ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ (a < t⁻¹ ∧ w m 0 ![t⁻¹] = f t⁻¹) :=
      fun m ↦ (hpiece m).resolve_left (hnone m)
    have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ), a < t⁻¹ :=
      tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop a)
    obtain ⟨t, hgt, hnot⟩ := (hbig.and (eventually_all.mpr hall_not)).exists
    have hmem : Fin.append (m := 1) (n := 1) ![t⁻¹] ![f t⁻¹] ∈
        {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} := ⟨hgt, rfl⟩
    obtain ⟨m, hm⟩ := hw_spec ![t⁻¹] ![f t⁻¹] hmem
    exact hnot m ⟨hm.1, hm.2⟩
  obtain ⟨m, hm⟩ := hex_m
  have hwm : IsPuiseuxGerm (fun t ↦ w m 0 ![t⁻¹]) := by
    have h1 := isPuiseuxGerm_termFun (hw_term m 0) (γ := fun _ ↦ fun t ↦ t⁻¹)
      (fun _ ↦ isPuiseuxGerm_inv)
    simpa [show ∀ t : ℝ, (fun _ : Fin 1 ↦ t⁻¹) = ![t⁻¹] from fun t ↦ by
      ext j; fin_cases j; rfl] using h1
  exact isPuiseuxGerm_congr (hm.mono fun _ h ↦ h.2) hwm

/-- Polynomial boundedness of the geometric o-minimal structure induced by
`realExpansion (anPowerFamily ⊥)` on `ℝ`. -/
theorem isPolynomiallyBounded_anPower_bot :
    (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsPolynomiallyBounded := by
  intro f hf
  obtain ⟨d, k, g, hd, hg, heq⟩ := isPuiseuxGerm_inv_of_isEventuallyDefinableFun_anPower_bot hf
  let N : ℕ := (-k).toNat + 1
  refine ⟨N, ?_⟩
  have htend_inv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero
  have htend_root : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_rpow_pos_nhdsGT_zero (by positivity)
  have hg_bdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), |g (t ^ ((1 : ℝ) / (d : ℕ)))| ≤ |g 0| + 1 := by
    have hcont : ContinuousAt (fun u ↦ |g u|) 0 := continuous_abs.continuousAt.comp hg.continuousAt
    exact (htend_root.eventually (hcont.eventually (Iio_mem_nhds (lt_add_one |g 0|)))).mono
      fun _ h ↦ h.le
  have hev_x : ∀ᶠ x : ℝ in atTop,
      f x⁻¹⁻¹ = x⁻¹ ^ ((k : ℝ) / (d : ℕ)) * g (x⁻¹ ^ ((1 : ℝ) / (d : ℕ))) ∧
      |g (x⁻¹ ^ ((1 : ℝ) / (d : ℕ)))| ≤ |g 0| + 1 :=
    htend_inv.eventually (heq.and hg_bdd)
  have hge : ∀ᶠ x : ℝ in atTop, max 1 (|g 0| + 1) ≤ x := eventually_ge_atTop _
  refine (hev_x.and hge).mono fun x ⟨⟨hfx, hgx⟩, hx⟩ ↦ ?_
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hgx_x : |g (x⁻¹ ^ ((1 : ℝ) / (d : ℕ)))| ≤ x := le_trans hgx (le_trans (le_max_right _ _) hx)
  rw [inv_inv] at hfx
  rw [hfx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx_pos) _)]
  rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
  have hexp_le : -((k : ℝ) / (d : ℕ)) ≤ ((-k).toNat : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℕ) := by exact_mod_cast hd
    have hneg_le : -(k : ℝ) ≤ ((-k).toNat : ℝ) := by
      have : -k ≤ ((-k).toNat : ℤ) := Int.self_le_toNat (-k)
      exact_mod_cast this
    by_cases hk : 0 ≤ -(k : ℝ)
    · calc -((k : ℝ) / (d : ℕ)) = (-(k : ℝ)) / (d : ℕ) := by ring
        _ ≤ (-(k : ℝ)) / 1 := div_le_div_of_nonneg_left hk zero_lt_one hd1
        _ = -(k : ℝ) := div_one _
        _ ≤ ((-k).toNat : ℝ) := hneg_le
    · push Not at hk
      have hle0 : -((k : ℝ) / (d : ℕ)) ≤ 0 := by
        rw [show -((k : ℝ) / (d : ℕ)) = (-(k : ℝ)) / (d : ℕ) by ring]
        exact div_nonpos_of_nonpos_of_nonneg hk.le (Nat.cast_nonneg d)
      exact hle0.trans (Nat.cast_nonneg _)
  have hrpow_le : x ^ (-((k : ℝ) / (d : ℕ))) ≤ x ^ ((-k).toNat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  calc x ^ (-((k : ℝ) / (d : ℕ))) * |g (x⁻¹ ^ ((1 : ℝ) / (d : ℕ)))|
      ≤ x ^ ((-k).toNat) * x :=
        mul_le_mul hrpow_le hgx_x (abs_nonneg _) (pow_nonneg hx_pos.le _)
    _ = x ^ N := by dsimp only [N]; rw [pow_succ]

/-- The exact exponent field of `realExpansion (anPowerFamily ⊥)` on `ℝ` is `ℚ`. -/
theorem definableExponents_anPower_bot :
    (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).definableExponents =
      Set.range (Rat.cast : ℚ → ℝ) := by
  ext r
  constructor
  · intro hr
    have hgerm : IsPuiseuxGerm (fun t ↦ (t⁻¹) ^ r) :=
      isPuiseuxGerm_inv_of_isEventuallyDefinableFun_anPower_bot
        (OMinimalStructure.mem_definableExponents_iff.mp hr)
    rcases isPuiseuxGerm_normal_form hgerm with h0 | ⟨d, k, h, hd, hh, hh0, heq⟩
    · obtain ⟨t, ht0, htpos⟩ := (h0.and eventually_pos_nhdsGT_zero).exists
      exact False.elim ((Real.rpow_pos_of_pos (inv_pos.mpr htpos) r).ne' ht0)
    · have htend_root : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (d : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_rpow_pos_nhdsGT_zero (by positivity)
      have hlim_h : Tendsto (fun t : ℝ ↦ h (t ^ ((1 : ℝ) / (d : ℕ)))) (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
        hh.continuousAt.tendsto.comp htend_root
      let α : ℝ := -r - (k : ℝ) / (d : ℕ)
      have heq_pow : (fun t : ℝ ↦ t ^ α) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t ↦ h (t ^ ((1 : ℝ) / (d : ℕ))) := by
        refine (heq.and eventually_pos_nhdsGT_zero).mono fun t ⟨hft, ht⟩ ↦ ?_
        have hpos : 0 < t ^ ((k : ℝ) / (d : ℕ)) := Real.rpow_pos_of_pos ht _
        have h1 : t ^ (-r) = t ^ ((k : ℝ) / (d : ℕ)) * h (t ^ ((1 : ℝ) / (d : ℕ))) := by
          simpa [Real.inv_rpow ht.le, Real.rpow_neg ht.le] using hft
        have h2 : t ^ (-r) = t ^ ((k : ℝ) / (d : ℕ)) * t ^ α := by
          rw [← Real.rpow_add ht]; congr 1; dsimp only [α]; ring
        exact mul_left_cancel₀ hpos.ne' (h2.symm.trans h1)
      have hlim_pow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
        hlim_h.congr' heq_pow.symm
      have hα0 : α = 0 := by
        rcases lt_trichotomy α 0 with hlt | heq0 | hgt
        · have htop : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) atTop :=
            tendsto_rpow_neg_nhdsGT_zero hlt
          have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ α < h 0 + 1 :=
            hlim_pow.eventually (Iio_mem_nhds (lt_add_one _))
          have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), h 0 + 1 < t ^ α :=
            htop.eventually (eventually_gt_atTop _)
          obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
          linarith
        · exact heq0
        · have h0' : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_rpow_pos_nhdsGT_zero hgt
          exact False.elim (hh0 (tendsto_nhds_unique hlim_pow h0'))
      refine ⟨((-k : ℤ) : ℚ) / (d : ℚ), ?_⟩
      push_cast
      dsimp only [α] at hα0
      rw [neg_div]
      linarith
  · rintro ⟨q, rfl⟩
    exact OMinimalStructure.ratCast_mem_definableExponents _ q

end Real

end
