module

public import PaperLib.Dynamics.NilfactorGowers.FullGaussMult

import Mathlib.Data.Nat.Totient

/-!
# Rough Coprime Polynomial Averages

This module defines `roughAvgMult d Q₀ m K` in `MeasureTheory.PrimeGaussSplit` and establishes:
1. Continuity (`continuous_roughAvgMult`) and uniform unit bound (`norm_roughAvgMult_le_one`).
2. The $\ell^p(\mathbb{Z}^d)$ contraction bound (`eLpNorm_discMult_roughAvgMult_le`).
3. Periodicity comparison (`norm_roughAvgMult_sub_period_le`).
4. Localized difference $\ell^p$ bound against a shifted $1$-periodized `smoothBump`
   (`exists_eLpNorm_discMult_roughAvgMult_sub_smoothBump_le`).
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling
open MeasureTheory.PolyArcBridge MeasureTheory.DiscDensity
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.PrimeGaussSplit

@[expose] public section

/-- Rough polynomial average over multiples of `m` coprime to `Q₀` up to `K * Q₀`. -/
noncomputable def roughAvgMult (d Q₀ m K : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  (((K * Q₀.totient : ℕ) : ℂ)⁻¹) *
    ∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * ξ j : ℝ))

@[simp]
theorem roughAvgMult_apply (d Q₀ m K : ℕ) (ξ : Fin d → ℝ) :
    roughAvgMult d Q₀ m K ξ =
      (((K * Q₀.totient : ℕ) : ℂ)⁻¹) *
        ∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * ξ j : ℝ)) := rfl

end

private lemma card_filter_coprime_mul (Q₀ K : ℕ) (hQ₀ : 1 ≤ Q₀) :
    ((Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)).card = K * Q₀.totient := by
  have hQ0 : 0 < Q₀ := by omega
  have hcard_tot :
      ((Finset.range Q₀).filter (fun r ↦ Nat.Coprime r Q₀)).card = Q₀.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext r; simp [Nat.coprime_comm]
  have hbij : ((Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)).card =
      (Finset.range K ×ˢ (Finset.range Q₀).filter (fun r ↦ Nat.Coprime r Q₀)).card := by
    refine Finset.card_bij (fun u _ ↦ (u / Q₀, u % Q₀)) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hr, hc⟩
      refine Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ0).mpr (Finset.mem_range.mp hr)),
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hQ0),
            coprime_of_modEq (Nat.mod_modEq u Q₀) hc⟩⟩
    · intro u₁ _ u₂ _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      rw [← Nat.div_add_mod u₁ Q₀, ← Nat.div_add_mod u₂ Q₀, h1, h2]
    · intro ⟨t, r⟩ hp
      rcases Finset.mem_product.mp hp with ⟨ht, hr⟩
      have ht' := Finset.mem_range.mp ht
      rcases Finset.mem_filter.mp hr with ⟨hr', hc⟩
      have hr'' := Finset.mem_range.mp hr'
      have hlt : t * Q₀ + r < K * Q₀ := by
        calc t * Q₀ + r < (t + 1) * Q₀ := by linarith
          _ ≤ K * Q₀ := Nat.mul_le_mul_right Q₀ ht'
      refine ⟨t * Q₀ + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
        coprime_of_modEq (show t * Q₀ + r ≡ r [MOD Q₀] by
          simp [Nat.ModEq, Nat.mul_add_mod_self_right]) hc⟩, ?_⟩
      exact Prod.ext (by rw [mul_comm t Q₀, Nat.mul_add_div hQ0, Nat.div_eq_of_lt hr'', add_zero])
        (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr''])
  rw [hbij, Finset.card_product, Finset.card_range, hcard_tot]

/-- `roughAvgMult` is continuous on $\mathbb{R}^d$. -/
public theorem continuous_roughAvgMult (d Q₀ m K : ℕ) :
    Continuous (roughAvgMult d Q₀ m K) := by
  have heq : roughAvgMult d Q₀ m K = fun ξ ↦ (((K * Q₀.totient : ℕ) : ℂ)⁻¹) *
      ∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * ξ j : ℝ)) :=
    funext (roughAvgMult_apply d Q₀ m K)
  rw [heq]; fun_prop

/-- Uniform norm bound `‖roughAvgMult d Q₀ m K ξ‖ ≤ 1`. -/
public theorem norm_roughAvgMult_le_one (d Q₀ m K : ℕ) (hQ₀ : 1 ≤ Q₀) (hK : 1 ≤ K)
    (ξ : Fin d → ℝ) : ‖roughAvgMult d Q₀ m K ξ‖ ≤ 1 := by
  rw [roughAvgMult_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : 0 < K * Q₀.totient := Nat.mul_pos (by omega) (Nat.totient_pos.mpr (by omega))
  have hsum : ‖∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * ξ j : ℝ))‖ ≤
      ((K * Q₀.totient : ℕ) : ℝ) := by
    calc _ ≤ ∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * ξ j : ℝ))‖ := norm_sum_le _ _
      _ = ((K * Q₀.totient : ℕ) : ℝ) := by
          simp_rw [norm_cexp_two_pi_I]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_coprime_mul Q₀ K hQ₀]
  calc (((K * Q₀.totient : ℕ) : ℝ)⁻¹) * _ ≤ (((K * Q₀.totient : ℕ) : ℝ)⁻¹) *
        ((K * Q₀.totient : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

private lemma roughAvgMult_eq_shift_sum (d Q₀ m K : ℕ) (ξ : Fin d → ℝ) :
    roughAvgMult d Q₀ m K ξ =
      ∑ u ∈ (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀),
        (((K * Q₀.totient : ℕ) : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((-(((m * u : ℕ) : ℤ) ^ (i.1 + 1)) : ℤ) : ℂ) * (ξ i : ℂ)) := by
  rw [roughAvgMult_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 2
  rw [Complex.ofReal_sum]
  simp only [Int.cast_neg, Int.cast_pow, Int.cast_natCast, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-- `discMult (roughAvgMult d Q₀ m K)` is an $\ell^p(\mathbb{Z}^d)$ contraction for
$1 \le p < \infty$. -/
public theorem eLpNorm_discMult_roughAvgMult_le {d Q₀ m K : ℕ} (hQ₀ : 1 ≤ Q₀)
    (hK : 1 ≤ K) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    eLpNorm (discMult (roughAvgMult d Q₀ m K) f) p Measure.count ≤
      eLpNorm f p Measure.count := by
  let S := (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  let w : ℕ → ℂ := fun _ ↦ (((K * Q₀.totient : ℕ) : ℂ)⁻¹)
  let v : ℕ → Fin d → ℤ := fun u i ↦ -(((m * u : ℕ) : ℤ) ^ (i.1 + 1))
  have hpos : 0 < K * Q₀.totient := Nat.mul_pos (by omega) (Nat.totient_pos.mpr (by omega))
  have hop : discMult (roughAvgMult d Q₀ m K) f = ∑ u ∈ S, fun n ↦ w u * f (n - v u) := by
    ext n
    rw [Finset.sum_apply, show roughAvgMult d Q₀ m K = fun ξ ↦ ∑ u ∈ S, w u *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v u i : ℂ) * (ξ i : ℂ)) from
      funext (roughAvgMult_eq_shift_sum d Q₀ m K)]
    exact discMult_shift_avg S w v hf n
  rw [hop]
  have hterm : ∀ u ∈ S, eLpNorm (fun n ↦ w u * f (n - v u)) p Measure.count =
      ‖w u‖ₑ * eLpNorm f p Measure.count := fun u _ ↦ by
    have hsmul : (fun n ↦ w u * f (n - v u)) = w u • fun n ↦ f (n - v u) := rfl
    rw [hsmul, eLpNorm_const_smul]
    congr 1
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    rw [eLpNorm_count_eq_tsum_rpow _ hp0 hpt, eLpNorm_count_eq_tsum_rpow _ hp0 hpt]
    congr 1; exact (Equiv.subRight (v u)).tsum_eq (fun n ↦ ‖f n‖ₑ ^ p.toReal)
  calc eLpNorm (∑ u ∈ S, fun n ↦ w u * f (n - v u)) p Measure.count
      ≤ ∑ u ∈ S, eLpNorm (fun n ↦ w u * f (n - v u)) p Measure.count := eLpNorm_sum_le hp
    _ = (∑ u ∈ S, ‖w u‖ₑ) * eLpNorm f p Measure.count := by
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    _ = eLpNorm f p Measure.count := by
        have hw_sum : ∑ u ∈ S, ‖w u‖ₑ = 1 := by
          have hSc : S.card = K * Q₀.totient := card_filter_coprime_mul Q₀ K hQ₀
          have hpos_ne : ((K * Q₀.totient : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
          simp only [w, Finset.sum_const, nsmul_eq_mul, hSc, ← ofReal_norm, norm_inv,
            Complex.norm_natCast]
          rw [← ENNReal.ofReal_natCast (K * Q₀.totient),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hpos_ne,
            ENNReal.ofReal_one]
        rw [hw_sum, one_mul]

/-- Comparison of `roughAvgMult` at length `K` and period `M` when `qDen θ ∣ m * M * Q₀`. -/
public theorem norm_roughAvgMult_sub_period_le {d Q₀ m M K : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hM : 1 ≤ M) (hK : 1 ≤ K) {θ : Fin d → ℚ}
    (hdvd : qDen θ ∣ m * M * Q₀) :
    ‖roughAvgMult d Q₀ m K (fun i ↦ (θ i : ℝ)) -
        roughAvgMult d Q₀ m M (fun i ↦ (θ i : ℝ))‖ ≤ 2 * (M : ℝ) / (K : ℝ) := by
  let F : ℕ → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I *
    ∑ j : Fin d, (((m * u : ℕ) : ℝ) ^ (j.1 + 1) * (θ j : ℝ) : ℝ))
  have hF_per : ∀ (t u : ℕ), F (t * (M * Q₀) + u) = F u := fun t u ↦
    cexp_poly_eq_of_modeq hdvd (by
      have heq : m * (t * (M * Q₀) + u) = m * u + (m * M * Q₀) * t := by ring
      rw [heq]; simp [Nat.ModEq, Nat.add_mul_mod_self_left])
  let qK := K / M
  let rem := K % M
  have hK_eq : qK * M + rem = K := by rw [mul_comm]; exact Nat.div_add_mod K M
  have hrem_lt : rem < M := Nat.mod_lt K (by omega)
  let SM := (Finset.range (M * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  let SK := (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  let Smain := (Finset.range (qK * M * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  let Srem := (Finset.Ico (qK * M * Q₀) (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  have hsplit : SK = Smain ∪ Srem := by
    ext u; simp only [SK, Smain, Srem, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    have hle : qK * M * Q₀ ≤ K * Q₀ := Nat.mul_le_mul_right Q₀ (by omega)
    constructor
    · rintro ⟨hu, hc⟩; rcases lt_or_ge u (qK * M * Q₀) with hlt | hge
      · exact Or.inl ⟨hlt, hc⟩
      · exact Or.inr ⟨⟨hge, hu⟩, hc⟩
    · rintro (⟨hlt, hc⟩ | ⟨⟨_, hu⟩, hc⟩)
      · exact ⟨lt_of_lt_of_le hlt hle, hc⟩
      · exact ⟨hu, hc⟩
  have hdisj : Disjoint Smain Srem := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have a := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
  have hmain_sum : ∑ u ∈ Smain, F u = (qK : ℂ) * ∑ u ∈ SM, F u := by
    have hMQ : 0 < M * Q₀ := Nat.mul_pos (by omega) (by omega)
    have hbij : ∑ u ∈ Smain, F u =
        ∑ p ∈ Finset.range qK ×ˢ SM, F (p.1 * (M * Q₀) + p.2) := by
      refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * (M * Q₀) + p.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨t, r⟩ hp
        rcases Finset.mem_product.mp hp with ⟨ht, hr⟩
        have ht' := Finset.mem_range.mp ht
        rcases Finset.mem_filter.mp hr with ⟨hr', hc⟩
        have hr'' := Finset.mem_range.mp hr'
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · calc t * (M * Q₀) + r < (t + 1) * (M * Q₀) := by linarith
            _ ≤ qK * (M * Q₀) := Nat.mul_le_mul_right _ ht'
            _ = qK * M * Q₀ := by ring
        · exact coprime_of_modEq (show t * (M * Q₀) + r ≡ r [MOD Q₀] by
            rw [← mul_assoc]; simp [Nat.ModEq, Nat.mul_add_mod_self_right]) hc
      · intro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ hEq
        have hr₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
        have hr₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
        have hmod : r₁ = r₂ := by
          have := congrArg (· % (M * Q₀)) hEq
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
            Nat.mod_eq_of_lt hr₂] using this
        subst hmod; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hMQ (by omega)) rfl
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu', hc⟩
        have hu'' := Finset.mem_range.mp hu'
        refine ⟨(u / (M * Q₀), u % (M * Q₀)), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr
              ((Nat.div_lt_iff_lt_mul hMQ).mpr (by rw [← mul_assoc]; exact hu'')),
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hMQ),
              coprime_of_modEq ((Nat.mod_modEq u (M * Q₀)).of_dvd (dvd_mul_left _ _)) hc⟩⟩,
          by rw [mul_comm, Nat.div_add_mod]⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    simp_rw [hF_per, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrem_card : Srem.card = rem * Q₀.totient := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hsplit, card_filter_coprime_mul Q₀ K hQ₀,
      card_filter_coprime_mul Q₀ (qK * M) hQ₀] at h1
    have hK' : K * Q₀.totient = qK * M * Q₀.totient + rem * Q₀.totient := by
      rw [← add_mul, hK_eq]
    omega
  have hrem_norm : ‖∑ u ∈ Srem, F u‖ ≤ ((rem * Q₀.totient : ℕ) : ℝ) := by
    calc ‖∑ u ∈ Srem, F u‖ ≤ ∑ u ∈ Srem, ‖F u‖ := norm_sum_le _ _
      _ = ((rem * Q₀.totient : ℕ) : ℝ) := by
          simp_rw [show ∀ u, ‖F u‖ = 1 from fun u ↦ norm_cexp_two_pi_I _]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hrem_card]
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ_pos : 0 < Q₀.totient := Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Q₀.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have hdiff : roughAvgMult d Q₀ m K (fun i ↦ (θ i : ℝ)) -
      roughAvgMult d Q₀ m M (fun i ↦ (θ i : ℝ)) =
      (-(rem : ℂ) / (K : ℂ)) * roughAvgMult d Q₀ m M (fun i ↦ (θ i : ℝ)) +
      (((K * Q₀.totient : ℕ) : ℂ)⁻¹) * ∑ u ∈ Srem, F u := by
    rw [roughAvgMult_apply, roughAvgMult_apply]
    change (((K * Q₀.totient : ℕ) : ℂ)⁻¹) * (∑ u ∈ SK, F u) -
        (((M * Q₀.totient : ℕ) : ℂ)⁻¹) * (∑ u ∈ SM, F u) =
      (-(rem : ℂ) / (K : ℂ)) * ((((M * Q₀.totient : ℕ) : ℂ)⁻¹) * (∑ u ∈ SM, F u)) +
        (((K * Q₀.totient : ℕ) : ℂ)⁻¹) * (∑ u ∈ Srem, F u)
    rw [hsplit, Finset.sum_union hdisj, hmain_sum, mul_add]
    have hKc : (K : ℂ) = (qK : ℂ) * (M : ℂ) + (rem : ℂ) := by exact_mod_cast hK_eq.symm
    push_cast; field_simp [hK_ne, hM_ne, hφ_ne]; rw [hKc]; ring
  rw [hdiff]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφpos : (0 : ℝ) < (Q₀.totient : ℝ) := Nat.cast_pos.mpr hφ_pos
  calc ‖(-(rem : ℂ) / (K : ℂ)) * roughAvgMult d Q₀ m M (fun i ↦ (θ i : ℝ)) +
          (((K * Q₀.totient : ℕ) : ℂ)⁻¹) * ∑ u ∈ Srem, F u‖
      ≤ ‖(-(rem : ℂ) / (K : ℂ)) * roughAvgMult d Q₀ m M (fun i ↦ (θ i : ℝ))‖ +
          ‖(((K * Q₀.totient : ℕ) : ℂ)⁻¹) * ∑ u ∈ Srem, F u‖ := norm_add_le _ _
    _ ≤ (rem : ℝ) / (K : ℝ) * 1 +
          (((K * Q₀.totient : ℕ) : ℝ)⁻¹) * ((rem * Q₀.totient : ℕ) : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [norm_mul, norm_div, norm_neg, Complex.norm_natCast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_roughAvgMult_le_one d Q₀ m M hQ₀ hM _)
            (by positivity)
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left hrem_norm (by positivity)
    _ = 2 * (rem : ℝ) / (K : ℝ) := by
        push_cast; field_simp [hKpos.ne', hφpos.ne']; ring
    _ ≤ 2 * (M : ℝ) / (K : ℝ) := by gcongr

/-- Localized difference $\ell^p$ bound for `roughAvgMult - c` multiplied by a shifted
$1$-periodized `smoothBump`. -/
public theorem exists_eLpNorm_discMult_roughAvgMult_sub_smoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      ∀ {Q₀ m K : ℕ}, 1 ≤ Q₀ → 1 ≤ K →
      ∀ (θ : Fin d → ℝ) (c : ℂ) (f : (Fin d → ℤ) → ℂ), f.support.Finite →
      eLpNorm (discMult (fun ξ ↦ (roughAvgMult d Q₀ m K ξ - c) *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)) f) p Measure.count ≤
        ENNReal.ofReal ((C : ℝ) * (‖roughAvgMult d Q₀ m K θ - c‖ +
          r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) *
          eLpNorm f p Measure.count := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_discMult_weighted_smoothBump_sub_le d
  refine ⟨C, fun {p} hp hpt {r} hr hr4 {Q₀ m K} hQ₀ hK θ c f hf ↦ ?_⟩
  let S := (Finset.range (K * Q₀)).filter (fun u ↦ Nat.Coprime u Q₀)
  let w : ℕ → ℂ := fun _ ↦ (((K * Q₀.totient : ℕ) : ℂ)⁻¹)
  let v : ℕ → Fin d → ℤ := fun u i ↦ -(((m * u : ℕ) : ℤ) ^ (i.1 + 1))
  have h1 := hC hp hpt hr hr4 θ c S w v f hf
  dsimp only at h1
  simp_rw [show ∀ ξ, ∑ a ∈ S, w a * Complex.exp (-2 * Real.pi * Complex.I *
      ∑ i : Fin d, (v a i : ℂ) * (ξ i : ℂ)) = roughAvgMult d Q₀ m K ξ from
    fun ξ ↦ (roughAvgMult_eq_shift_sum d Q₀ m K ξ).symm] at h1
  refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hpos : 0 < K * Q₀.totient := Nat.mul_pos (by omega) (Nat.totient_pos.mpr (by omega))
  have hsum_v : ∑ u ∈ S, ‖w u‖ * ∑ i : Fin d, |(v u i : ℝ)| ≤
      (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d := by
    have hterm : ∀ u ∈ S, ∑ i : Fin d, |(v u i : ℝ)| ≤
        (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d := fun u hu ↦ by
      have hu_lt : u < K * Q₀ := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      calc ∑ i : Fin d, |(v u i : ℝ)|
          ≤ ∑ _i : Fin d, ((m * K * Q₀ : ℕ) : ℝ) ^ d := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [v, Int.cast_neg, Int.cast_pow, Int.cast_natCast, abs_neg]
            rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp
            · have hge1 : (1 : ℝ) ≤ ((m * K * Q₀ : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ m * K * Q₀ by nlinarith)
              have hle : ((m * u : ℕ) : ℝ) ≤ ((m * K * Q₀ : ℕ) : ℝ) := by
                exact_mod_cast (show m * u ≤ m * K * Q₀ by
                  rw [mul_assoc]; exact Nat.mul_le_mul_left m hu_lt.le)
              calc ((m * u : ℕ) : ℝ) ^ (i.1 + 1)
                  ≤ ((m * K * Q₀ : ℕ) : ℝ) ^ (i.1 + 1) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
                _ ≤ ((m * K * Q₀ : ℕ) : ℝ) ^ d :=
                    pow_le_pow_right₀ hge1 (Nat.succ_le_of_lt i.2)
        _ = (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d := by simp
    calc ∑ u ∈ S, ‖w u‖ * ∑ i : Fin d, |(v u i : ℝ)|
        ≤ ∑ u ∈ S, (((K * Q₀.totient : ℕ) : ℝ)⁻¹) *
            ((d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          simp only [w, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hterm u hu) (by positivity)
      _ = (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_coprime_mul Q₀ K hQ₀, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
  have hCnn : 0 ≤ (C : ℝ) := NNReal.coe_nonneg C
  nlinarith [mul_nonneg hCnn hr.le]

end MeasureTheory.PrimeGaussSplit
