module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowWedgePairing

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Microscopic Weak-Pairing $L^2$ Helpers

Provides the analytical and $L^2$ building blocks for microscopic weak-pairing estimates with
exponentially decaying $C^2$ test functions:
- Discrete integration by parts (`sum_Icc_mul_discreteLaplacian`) and second-order difference
  bounds (`abs_second_diff_le_of_exp_bound`).
- Exponentially weighted $L^2$ summability and box-truncation convergence
  (`tsum_exp_neg_le_of_pos`, `l2_tsum_weighted_tail_zero`) together with $s^{-1/2}$-weighted
  time-integral $L^2$ domination (`l2_time_invSqrt_integral_le`, `l2_le_of_le_integral_QBox`).
- Exponentially fast $L^2$ decay of discrete Green's identity boundary terms
  (`weakPairingBdy`, `bdy_L2_tendsto_zero`) and $L^2$ bounds for the rescaled discrete-Laplacian
  and drift pairing integrals (`weakPairingIntLap`, `intLap_L2_le`, `weakPairingDrift`,
  `drift_L2_le`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section DiscreteIntegrationByParts

/-- Second-order difference bound for a $C^2$ function with exponentially decaying second
derivative: $|f(x_0 + h) + f(x_0 - h) - 2 f(x_0)| \le 2 C e^\beta h^2 e^{-\beta |x_0|}$. -/
lemma abs_second_diff_le_of_exp_bound {f f' f'' : ℝ → ℝ} {β C h : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hh_pos : 0 < h) (hh_le : h ≤ 1) (hf' : ∀ z, HasDerivAt f (f' z) z)
    (hf'' : ∀ z, HasDerivAt f' (f'' z) z) (hbd : ∀ z, |f'' z| ≤ C * Real.exp (-β * |z|))
    (x₀ : ℝ) :
    |f (x₀ + h) + f (x₀ - h) - 2 * f x₀| ≤
      2 * C * Real.exp β * h ^ 2 * Real.exp (-β * |x₀|) := by
  have hcont_f : ContinuousOn f (Icc x₀ (x₀ + h)) :=
    fun z _ ↦ (hf' z).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn f (Icc (x₀ - h) x₀) :=
    fun z _ ↦ (hf' z).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont_f
    (fun z _ ↦ hf' z)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont_f'
    (fun z _ ↦ hf' z)
  have hc_lt : c₂ < c₁ := hc₂_mem.2.trans hc₁_mem.1
  have hcont_df : ContinuousOn f' (Icc c₂ c₁) :=
    fun z _ ↦ (hf'' z).continuousAt.continuousWithinAt
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope f' f'' hc_lt hcont_df
    (fun z _ ↦ hf'' z)
  have hdiff1 : f (x₀ + h) - f x₀ = h * f' c₁ := by
    have hne : x₀ + h - x₀ ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp hc₁_eq
    linarith
  have hdiff2 : f x₀ - f (x₀ - h) = h * f' c₂ := by
    have hne : x₀ - (x₀ - h) ≠ 0 := by linarith
    have h2 := (eq_div_iff hne).mp hc₂_eq
    linarith
  have hdiff3 : f' c₁ - f' c₂ = (c₁ - c₂) * f'' c₃ := by
    have hne : c₁ - c₂ ≠ 0 := (sub_pos.mpr hc_lt).ne'
    have h3 := (eq_div_iff hne).mp hc₃_eq
    linarith
  have hsum_eq : f (x₀ + h) + f (x₀ - h) - 2 * f x₀ = h * ((c₁ - c₂) * f'' c₃) := by
    rw [show f (x₀ + h) + f (x₀ - h) - 2 * f x₀ =
        (f (x₀ + h) - f x₀) - (f x₀ - f (x₀ - h)) by ring, hdiff1, hdiff2, ← mul_sub, hdiff3]
  have hc_sub : c₁ - c₂ ≤ 2 * h := by linarith [hc₁_mem.2, hc₂_mem.1]
  have hxc₃ : |x₀ - c₃| ≤ h := by
    rw [abs_le]
    constructor <;> linarith [hc₃_mem.1, hc₃_mem.2, hc₁_mem.2, hc₂_mem.1]
  have hx_le : |x₀| ≤ |c₃| + 1 := by
    calc |x₀| = |(x₀ - c₃) + c₃| := by ring_nf
      _ ≤ |x₀ - c₃| + |c₃| := abs_add_le _ _
      _ ≤ h + |c₃| := add_le_add hxc₃ le_rfl
      _ ≤ 1 + |c₃| := add_le_add hh_le le_rfl
      _ = |c₃| + 1 := add_comm _ _
  have hexp_le : Real.exp (-β * |c₃|) ≤ Real.exp β * Real.exp (-β * |x₀|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hβ, hx_le]
  rw [hsum_eq, abs_mul, abs_mul, abs_of_pos hh_pos, abs_of_pos (sub_pos.mpr hc_lt)]
  calc h * ((c₁ - c₂) * |f'' c₃|)
      ≤ h * ((2 * h) * (C * Real.exp (-β * |c₃|))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hc_sub (hbd c₃) (abs_nonneg _)
          (by positivity)) hh_pos.le
    _ ≤ h * ((2 * h) * (C * (Real.exp β * Real.exp (-β * |x₀|)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le hC) (by positivity)) hh_pos.le
    _ = 2 * C * Real.exp β * h ^ 2 * Real.exp (-β * |x₀|) := by ring

/-- Discrete Green's identity (summation by parts for the discrete Laplacian) on
`Finset.Icc (-L : ℤ) L`. -/
lemma sum_Icc_mul_discreteLaplacian (L : ℕ) (f u : ℤ → ℝ) :
    ∑ x ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f x * DiscreteHeat.discreteLaplacian u x =
      (∑ x ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), DiscreteHeat.discreteLaplacian f x * u x) +
        (f (-(L : ℤ)) * u (-(L : ℤ) - 1) - f (-(L : ℤ) - 1) * u (-(L : ℤ)) +
          f (L : ℤ) * u ((L : ℤ) + 1) - f ((L : ℤ) + 1) * u (L : ℤ)) := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      DiscreteHeat.discreteLaplacian_def]
    ring
  | succ k ih =>
    have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hm1 : -((k + 1 : ℕ) : ℤ) ∉ insert ((k + 1 : ℕ) : ℤ)
        (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hm2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hsplit, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_insert hm1, Finset.sum_insert hm2, ih]
    simp only [Nat.cast_add, Nat.cast_one, DiscreteHeat.discreteLaplacian_def]
    have h1 : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
    have h2 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
    have h3 : -(k : ℤ) - 1 = -((k : ℤ) + 1) := by ring
    rw [h1, h2, h3]
    ring

end DiscreteIntegrationByParts

section WeakPairingL2

/-- Uniform bound on $N^{-1} \sum_{x \in \mathbb{Z}} e^{-\beta |x| / N}$ for $N \ge 1$. -/
lemma tsum_exp_neg_le_of_pos {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) ≤
      2 * ((N : ℝ)⁻¹ + β⁻¹) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let c : ℝ := β / (N : ℝ)
  have hc_pos : 0 < c := div_pos hβ hN_pos
  have hcongr : (fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ))) =
      fun x : ℤ ↦ Real.exp (-c * |(x : ℝ)|) := by
    ext x; congr 1; dsimp only [c]; ring
  rw [hcongr]
  have hsum_nn : ∑' n : ℕ, Real.exp (-c * (n : ℝ)) = (1 - Real.exp (-c))⁻¹ := by
    have hq : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-c)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))]
  have hsplit : ∑' x : ℤ, Real.exp (-c * |(x : ℝ)|) ≤
      2 * ∑' n : ℕ, Real.exp (-c * (n : ℝ)) := by
    have hnat_sum : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) := by
      have hq : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-c)) ^ n := by
        ext n; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hq]; exact summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    refine Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun s ↦ ?_
    let M : ℕ := s.sup Int.natAbs
    let s1 : Finset ℤ := (Finset.range (M + 1)).image Int.ofNat
    let s2 : Finset ℤ := (Finset.range (M + 1)).image fun k : ℕ ↦ -(k : ℤ)
    have hs_sub : s ⊆ s1 ∪ s2 := fun x hx ↦ by
      have hxle : x.natAbs ≤ M := Finset.le_sup hx
      have hx_mem : x.natAbs ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      rcases Int.natAbs_eq x with hpos | hneg
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.natAbs, hx_mem, ?_⟩)
        exact hpos.symm
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x.natAbs, hx_mem, ?_⟩)
        exact hneg.symm
    calc ∑ x ∈ s, Real.exp (-c * |(x : ℝ)|)
        ≤ ∑ x ∈ s1 ∪ s2, Real.exp (-c * |(x : ℝ)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ ∑ x ∈ s1, Real.exp (-c * |(x : ℝ)|) + ∑ x ∈ s2, Real.exp (-c * |(x : ℝ)|) := by
          have hui := Finset.sum_union_inter (s₁ := s1) (s₂ := s2)
            (f := fun x : ℤ ↦ Real.exp (-c * |(x : ℝ)|))
          have hnn : 0 ≤ ∑ x ∈ s1 ∩ s2, Real.exp (-c * |(x : ℝ)|) :=
            Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
          linarith
      _ = ∑ k ∈ Finset.range (M + 1), Real.exp (-c * (k : ℝ)) +
            ∑ k ∈ Finset.range (M + 1), Real.exp (-c * (k : ℝ)) := by
          have hinj1 : Function.Injective Int.ofNat := fun a b h ↦ Int.ofNat.inj h
          have hinj2 : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
            fun a b h ↦ Int.ofNat.inj (neg_inj.mp h)
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj1 h),
            Finset.sum_image (fun a _ b _ h ↦ hinj2 h)]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      _ ≤ 2 * ∑' n : ℕ, Real.exp (-c * (n : ℝ)) := by
          have h1 := hnat_sum.sum_le_tsum (Finset.range (M + 1)) fun k _ ↦ (Real.exp_pos _).le
          linarith
  have h1_exp : (1 - Real.exp (-c))⁻¹ ≤ 1 + c⁻¹ := by
    have hle : c / (1 + c) ≤ 1 - Real.exp (-c) := by
      have hexp := Real.add_one_le_exp c
      have hexp' : Real.exp (-c) ≤ (1 + c)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith)
      have hne : 1 + c ≠ 0 := by positivity
      calc c / (1 + c) = 1 - (1 + c)⁻¹ := by field_simp [hne]; ring
        _ ≤ 1 - Real.exp (-c) := sub_le_sub_left hexp' 1
    have hinv := inv_anti₀ (div_pos hc_pos (by positivity)) hle
    refine hinv.trans_eq ?_
    have hcne : c ≠ 0 := hc_pos.ne'
    field_simp [hcne]
    ring
  calc (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (-c * |(x : ℝ)|)
      ≤ (N : ℝ)⁻¹ * (2 * (1 - Real.exp (-c))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
        exact hsplit.trans_eq (by rw [hsum_nn])
    _ ≤ (N : ℝ)⁻¹ * (2 * (1 + c⁻¹)) := by
        gcongr
    _ = 2 * ((N : ℝ)⁻¹ + β⁻¹) := by
        dsimp only [c]
        have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
        have hβne : β ≠ 0 := hβ.ne'
        field_simp [hNne, hβne]

/-- $L^2$ summability and box-truncation convergence for exponentially weighted random fields. -/
lemma l2_tsum_weighted_tail_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {β κ₁ B_N C_φ : ℝ} (hβ : 0 < β) (_hκ₁ : 0 ≤ κ₁)
    (hκβ : 2 * κ₁ < β) (hBN : 0 ≤ B_N) (_hCφ : 0 ≤ C_φ)
    {f : ℤ → Ω → ℝ} (hf_m : ∀ x : ℤ, AEMeasurable (f x) μ)
    (hf_bd : ∀ x : ℤ, ∫ om, |f x om| ^ 2 ∂μ ≤
      B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hf_int : ∀ x : ℤ, Integrable (fun om ↦ |f x om| ^ 2) μ)
    {φ : ℝ → ℝ} (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|)) :
    let g : ℤ → Ω → ℝ := fun x om ↦ φ ((x : ℝ) / (N : ℝ)) * f x om
    (∀ᵐ om ∂μ, Summable (fun x : ℤ ↦ |g x om|)) ∧
    Integrable (fun om ↦ (∑' x : ℤ, |g x om|) ^ 2) μ ∧
    Integrable (fun om ↦ (∑' x : ℤ, g x om) ^ 2) μ ∧
    Tendsto (fun L : ℕ ↦ ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, g x om -
      ∑' x : ℤ, g x om) ^ 2 ∂μ) atTop (𝓝 0) := by
  intro g
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let δ : ℝ := (β - 2 * κ₁) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let w : ℤ → ℝ := fun x ↦ Real.exp (-δ * |(x : ℝ)| / (N : ℝ))
  have hw_pos : ∀ x, 0 < w x := fun x ↦ Real.exp_pos _
  have hw_summ : Summable w := by
    have heq : w = fun x : ℤ ↦ Real.exp (-(δ / (N : ℝ)) * |(x : ℝ)|) := by
      ext x; dsimp only [w]; congr 1; ring
    rw [heq]; exact summable_exp_neg_abs_int' (div_pos hδ_pos hN_pos)
  let S_w : ℝ := ∑' x : ℤ, w x
  have hSw_nn : 0 ≤ S_w := tsum_nonneg fun x ↦ (hw_pos x).le
  have hg_m : ∀ x : ℤ, AEMeasurable (g x) μ := fun x ↦ aemeasurable_const.mul (hf_m x)
  have hg_aem : ∀ x : ℤ, AEMeasurable (fun om ↦ |g x om|) μ := fun x ↦
    continuous_abs.measurable.comp_aemeasurable (hg_m x)
  have hg2_int : ∀ x : ℤ, Integrable (fun om ↦ (w x)⁻¹ * (g x om) ^ 2) μ := fun x ↦ by
    have heq : (fun om ↦ (w x)⁻¹ * (g x om) ^ 2) =
        fun om ↦ ((w x)⁻¹ * φ ((x : ℝ) / (N : ℝ)) ^ 2) * |f x om| ^ 2 := by
      ext om; dsimp only [g]; rw [sq_abs]; ring
    rw [heq]; exact (hf_int x).const_mul _
  have hg2_bd : ∀ x : ℤ, (w x)⁻¹ * (φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, |f x om| ^ 2 ∂μ) ≤
      C_φ ^ 2 * B_N * Real.exp (-δ * |(x : ℝ)| / (N : ℝ)) := fun x ↦ by
    have hφx : φ ((x : ℝ) / (N : ℝ)) ^ 2 ≤ C_φ ^ 2 * Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd ((x : ℝ) / (N : ℝ))) 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul, abs_div, abs_of_pos hN_pos] at h1
      refine h1.trans_eq ?_
      congr 2; push_cast; ring
    have hexp : Real.exp (δ * |(x : ℝ)| / (N : ℝ)) * Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) *
        Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (-δ * |(x : ℝ)| / (N : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ |(x : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) hN_pos.le
      have hcoef : δ - 2 * β + 2 * κ₁ ≤ -δ := by dsimp only [δ]; linarith
      calc δ * |(x : ℝ)| / (N : ℝ) + -2 * β * |(x : ℝ)| / (N : ℝ) + 2 * κ₁ * |(x : ℝ)| / (N : ℝ)
          = (δ - 2 * β + 2 * κ₁) * (|(x : ℝ)| / (N : ℝ)) := by ring
        _ ≤ (-δ) * (|(x : ℝ)| / (N : ℝ)) := mul_le_mul_of_nonneg_right hcoef hnn
        _ = -δ * |(x : ℝ)| / (N : ℝ) := by ring
    have hwinv : (w x)⁻¹ = Real.exp (δ * |(x : ℝ)| / (N : ℝ)) := by
      dsimp only [w]; rw [← Real.exp_neg]; congr 1; ring
    rw [hwinv]
    calc Real.exp (δ * |(x : ℝ)| / (N : ℝ)) *
          (φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, |f x om| ^ 2 ∂μ)
        ≤ Real.exp (δ * |(x : ℝ)| / (N : ℝ)) *
            (C_φ ^ 2 * Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) *
              (B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))) := by
          gcongr
          exact hf_bd x
      _ = C_φ ^ 2 * B_N * (Real.exp (δ * |(x : ℝ)| / (N : ℝ)) *
            Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) := by
          ring
      _ ≤ C_φ ^ 2 * B_N * Real.exp (-δ * |(x : ℝ)| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum_enn_le : ∑' x : ℤ, ∫⁻ om, ENNReal.ofReal ((w x)⁻¹ * (g x om) ^ 2) ∂μ ≤
      ENNReal.ofReal (C_φ ^ 2 * B_N * S_w) := by
    have hterm : ∀ x : ℤ, ∫⁻ om, ENNReal.ofReal ((w x)⁻¹ * (g x om) ^ 2) ∂μ ≤
        ENNReal.ofReal (C_φ ^ 2 * B_N * Real.exp (-δ * |(x : ℝ)| / (N : ℝ))) := fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg2_int x)
        (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (hw_pos x).le) (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_i : ∫ om, (w x)⁻¹ * (g x om) ^ 2 ∂μ =
          (w x)⁻¹ * (φ ((x : ℝ) / (N : ℝ)) ^ 2 * ∫ om, |f x om| ^ 2 ∂μ) := by
        have heq_f : (fun om ↦ (w x)⁻¹ * (g x om) ^ 2) =
            fun om ↦ ((w x)⁻¹ * φ ((x : ℝ) / (N : ℝ)) ^ 2) * |f x om| ^ 2 := by
          ext om; dsimp only [g]; rw [sq_abs]; ring
        rw [heq_f, integral_const_mul, mul_assoc]
      rw [heq_i]; exact hg2_bd x
    refine (tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by positivity)
      (hw_summ.mul_left (C_φ ^ 2 * B_N)), tsum_mul_left]
  have htsum_enn_int : ∫⁻ om, ∑' x : ℤ, ENNReal.ofReal ((w x)⁻¹ * (g x om) ^ 2) ∂μ ≤
      ENNReal.ofReal (C_φ ^ 2 * B_N * S_w) := by
    rw [lintegral_tsum (fun x ↦ (((hg_m x).pow_const 2).const_mul (w x)⁻¹).ennreal_ofReal)]
    exact hsum_enn_le
  have hfin_ae : ∀ᵐ om ∂μ, ∑' x : ℤ, ENNReal.ofReal ((w x)⁻¹ * (g x om) ^ 2) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun x ↦
      (((hg_m x).pow_const 2).const_mul (w x)⁻¹).ennreal_ofReal)
      (htsum_enn_int.trans_lt ENNReal.ofReal_lt_top).ne
  have hsumm_w : ∀ᵐ om ∂μ, Summable (fun x : ℤ ↦ (w x)⁻¹ * (g x om) ^ 2) :=
    hfin_ae.mono fun om hom ↦ by
      have hs := ENNReal.summable_toNNReal_of_tsum_ne_top hom.ne
      refine (NNReal.summable_coe.mpr hs).congr fun x ↦ ?_
      dsimp only [Function.comp_def]
      simpa [ENNReal.toReal] using ENNReal.toReal_ofReal
        (mul_nonneg (inv_nonneg.mpr (hw_pos x).le) (sq_nonneg _))
  have hsumm_abs : ∀ᵐ om ∂μ, Summable (fun x : ℤ ↦ |g x om|) :=
    hsumm_w.mono fun om hom ↦ by
      have hmaj : Summable (fun x : ℤ ↦ w x + (w x)⁻¹ * (g x om) ^ 2) := hw_summ.add hom
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) hmaj
      have hsq : 0 ≤ (w x - |g x om|) ^ 2 := sq_nonneg _
      have hwne : w x ≠ 0 := (hw_pos x).ne'
      have h2 : 2 * |g x om| ≤ w x + (w x)⁻¹ * (g x om) ^ 2 := by
        have hpos := mul_nonneg (inv_nonneg.mpr (hw_pos x).le) hsq
        have heq : (w x)⁻¹ * (w x - |g x om|) ^ 2 =
            w x - 2 * |g x om| + (w x)⁻¹ * (g x om) ^ 2 := by
          rw [← sq_abs (g x om)]; field_simp [hwne]; ring
        linarith
      linarith [abs_nonneg (g x om)]
  have hSw_pos : 0 < S_w :=
    lt_of_lt_of_le (hw_pos 0) (hw_summ.le_tsum 0 fun _ _ ↦ (hw_pos _).le)
  have hcs_ae : ∀ᵐ om ∂μ, (∑' x : ℤ, |g x om|) ^ 2 ≤
      S_w * ∑' x : ℤ, (w x)⁻¹ * (g x om) ^ 2 := by
    filter_upwards [hsumm_w, hsumm_abs] with om hom_w hom_abs
    let w' : ℤ → ℝ := fun x ↦ S_w⁻¹ * w x
    have hw'_summ : Summable w' := hw_summ.mul_left S_w⁻¹
    have hw'_sum : ∑' x : ℤ, w' x = 1 := by
      dsimp only [w']; rw [tsum_mul_left, inv_mul_cancel₀ hSw_pos.ne']
    have h1 := tsum_mul_abs_sq_le_tsum_mul_sq (a := w') (b := fun x ↦ (w' x)⁻¹ * |g x om|)
      (fun x ↦ (mul_pos (inv_pos.mpr hSw_pos) (hw_pos x)).le) hw'_summ hw'_sum.le
      (hom_abs.congr fun x ↦ by
        dsimp only [w']
        have hpos : 0 < S_w⁻¹ * w x := mul_pos (inv_pos.mpr hSw_pos) (hw_pos x)
        rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hpos).le (abs_nonneg _)),
          mul_inv_cancel_left₀ hpos.ne'])
      ((hom_w.mul_left S_w).congr fun x ↦ by
        dsimp only [w', g]
        have hne : w x ≠ 0 := (hw_pos x).ne'
        simp only [mul_pow, inv_pow, sq_abs]
        field_simp [hne, hSw_pos.ne'])
    have heq1 : (fun x : ℤ ↦ w' x * abs ((w' x)⁻¹ * |g x om|)) = fun x ↦ |g x om| := by
      ext x
      have hpos : 0 < w' x := mul_pos (inv_pos.mpr hSw_pos) (hw_pos x)
      rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hpos).le (abs_nonneg _)),
        mul_inv_cancel_left₀ hpos.ne']
    have heq2 : (fun x : ℤ ↦ w' x * ((w' x)⁻¹ * |g x om|) ^ 2) =
        fun x ↦ S_w * ((w x)⁻¹ * (g x om) ^ 2) := by
      ext x
      dsimp only [w']
      have hne : w x ≠ 0 := (hw_pos x).ne'
      rw [mul_pow, inv_pow, sq_abs]; field_simp [hne, hSw_pos.ne']
    rw [heq1, heq2, tsum_mul_left] at h1
    exact h1
  have hRHS_int : Integrable (fun om ↦ S_w * ∑' x : ℤ, (w x)⁻¹ * (g x om) ^ 2) μ := by
    refine ⟨(AEMeasurable.tsum (fun x ↦ (((hg_m x).pow_const 2).const_mul (w x)⁻¹))
      |>.const_mul S_w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have heq : (fun om ↦ ENNReal.ofReal (S_w * ∑' x : ℤ, (w x)⁻¹ * (g x om) ^ 2)) =ᵐ[μ]
          fun om ↦ ENNReal.ofReal S_w * ∑' x : ℤ, ENNReal.ofReal ((w x)⁻¹ * (g x om) ^ 2) := by
        filter_upwards [hsumm_w] with om hom
        rw [ENNReal.ofReal_mul hSw_nn, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hom]
      rw [lintegral_congr_ae heq, lintegral_const_mul'' _
        (AEMeasurable.tsum fun x ↦
          (((hg_m x).pow_const 2).const_mul (w x)⁻¹).ennreal_ofReal)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (htsum_enn_int.trans_lt ENNReal.ofReal_lt_top)
    · exact .of_forall fun om ↦ mul_nonneg hSw_nn (tsum_nonneg fun _ ↦ by positivity)
  have h_abs_sum_aem : AEMeasurable (fun om ↦ ∑' x : ℤ, |g x om|) μ :=
    AEMeasurable.tsum fun x ↦ hg_aem x
  have h_sum_aem : AEMeasurable (fun om ↦ ∑' x : ℤ, g x om) μ :=
    AEMeasurable.tsum fun x ↦ aemeasurable_const.mul (hf_m x)
  have h_abs_sq_int : Integrable (fun om ↦ (∑' x : ℤ, |g x om|) ^ 2) μ := by
    refine hRHS_int.mono' (h_abs_sum_aem.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hcs_ae] with om hom
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hom
  have h_sum_sq_int : Integrable (fun om ↦ (∑' x : ℤ, g x om) ^ 2) μ := by
    refine h_abs_sq_int.mono' (h_sum_aem.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsumm_abs] with om hom
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |∑' x : ℤ, g x om| ≤ ∑' x : ℤ, |g x om| :=
      norm_tsum_le_tsum_norm hom.of_abs.norm
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  refine ⟨hsumm_abs, h_abs_sq_int, h_sum_sq_int, ?_⟩
  have hdom_int : Integrable (fun om ↦ 4 * (∑' x : ℤ, |g x om|) ^ 2) μ := h_abs_sq_int.const_mul 4
  have htend_zero : Tendsto (fun L : ℕ ↦ ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, g x om -
      ∑' x : ℤ, g x om) ^ 2 ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun om ↦ 4 * (∑' x : ℤ, |g x om|) ^ 2)
      (fun L ↦ (((Finset.aemeasurable_fun_sum _ fun x _ ↦
        aemeasurable_const.mul (hf_m x)).sub h_sum_aem).pow_const 2).aestronglyMeasurable)
      hdom_int ?_ ?_
    · intro L
      filter_upwards [hsumm_abs] with om hom
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |∑ x ∈ DiscreteHeat.latticeBox L, g x om| ≤ ∑' x : ℤ, |g x om| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (hom.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
      have h2 : |∑' x : ℤ, g x om| ≤ ∑' x : ℤ, |g x om| :=
        norm_tsum_le_tsum_norm hom.of_abs.norm
      have h3 : |∑ x ∈ DiscreteHeat.latticeBox L, g x om - ∑' x : ℤ, g x om| ≤
          2 * ∑' x : ℤ, |g x om| := by
        calc |∑ x ∈ DiscreteHeat.latticeBox L, g x om - ∑' x : ℤ, g x om|
            ≤ |∑ x ∈ DiscreteHeat.latticeBox L, g x om| + |∑' x : ℤ, g x om| := abs_sub _ _
          _ ≤ 2 * ∑' x : ℤ, |g x om| := by linarith
      calc (∑ x ∈ DiscreteHeat.latticeBox L, g x om - ∑' x : ℤ, g x om) ^ 2
          = |∑ x ∈ DiscreteHeat.latticeBox L, g x om - ∑' x : ℤ, g x om| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * ∑' x : ℤ, |g x om|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = 4 * (∑' x : ℤ, |g x om|) ^ 2 := by ring
    · filter_upwards [hsumm_abs] with om hom
      have hsumm_g : Summable (fun x : ℤ ↦ g x om) := hom.of_abs
      have hbox : Tendsto (fun L : ℕ ↦ ∑ x ∈ DiscreteHeat.latticeBox L, g x om)
          atTop (𝓝 (∑' x : ℤ, g x om)) := by
        refine hsumm_g.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_)
        refine ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
        have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
        have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
        omega
      simpa [sub_self] using (hbox.sub_const (∑' x : ℤ, g x om)).pow 2
  simpa using htend_zero

/-- $L^2$ domination for time integrals of processes with $s^{-1/2}$-integrable second moments. -/
lemma l2_time_invSqrt_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [SFinite μ] {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    {F : ℝ → Ω → ℝ}
    (hF_jm : Measurable (fun p : Icc 0 a × Ω ↦ F p.1.1 p.2))
    (hF_cad : ∀ om, IsCadlag (fun s : Icc 0 a ↦ F s.1 om))
    (hF_int : ∀ s ∈ Ioc 0 a, Integrable (fun om ↦ F s om ^ 2) μ)
    (hF_bd : ∀ s ∈ Ioc 0 a, ∫ om, F s om ^ 2 ∂μ ≤ K / √s) :
    ∫⁻ om, ENNReal.ofReal ((∫ s in (0 : ℝ)..a, |F s om|) ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * K * a * √a) := by
  let clamp : ℝ × Ω → Icc 0 a × Ω := fun p ↦
    (⟨min a (max 0 p.1), le_min ha.le (le_max_left 0 p.1), min_le_left a _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun x : ℝ ↦ (⟨min a (max 0 x),
        le_min ha.le (le_max_left 0 x), min_le_left a _⟩ : Icc 0 a)) :=
      ((continuous_const (y := a)).min ((continuous_const (y := 0)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  have hG_m : Measurable (fun p : Ω × ℝ ↦
      if p.2 ∈ Ioc 0 a then ENNReal.ofReal (√p.2 * F p.2 p.1 ^ 2) else 0) := by
    have heq : (fun p : Ω × ℝ ↦
          if p.2 ∈ Ioc 0 a then ENNReal.ofReal (√p.2 * F p.2 p.1 ^ 2) else 0) =
        (univ ×ˢ Ioc 0 a).indicator
          (fun p : Ω × ℝ ↦ ENNReal.ofReal (√p.2 * F (clamp (p.2, p.1)).1.1
            (clamp (p.2, p.1)).2 ^ 2)) := by
      ext ⟨om, s⟩
      by_cases hs : s ∈ Ioc 0 a
      · simp [hs, Set.indicator_of_mem, clamp, max_eq_right hs.1.le, min_eq_right hs.2]
      · simp [hs, Set.indicator_of_notMem]
    rw [heq]
    have hF_clamp : Measurable (fun p : Ω × ℝ ↦ F (clamp (p.2, p.1)).1.1 (clamp (p.2, p.1)).2) :=
      hF_jm.comp (hclamp.comp measurable_swap)
    exact ((Real.continuous_sqrt.measurable.comp measurable_snd).mul
      (hF_clamp.pow_const 2)).ennreal_ofReal.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
  have hsqrt_int_eq :
      ∫⁻ s in Ioc 0 a, (ENNReal.ofReal (s ^ (-(1 / 4 : ℝ)))) ^ 2 = ENNReal.ofReal (2 * √a) := by
    have heq : ∀ s ∈ Ioc 0 a,
        (ENNReal.ofReal (s ^ (-(1 / 4 : ℝ)))) ^ 2 = ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) :=
      fun s hs ↦ by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs.1.le _),
          ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
        norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioc heq]
    have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ Real.rpow_nonneg hs.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnn,
      ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by norm_num))]
    have hpow : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hpow, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    congr 1; ring
  have hpt_om : ∀ om, ENNReal.ofReal ((∫ s in (0 : ℝ)..a, |F s om|) ^ 2) ≤
      ENNReal.ofReal (2 * √a) *
        ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2) := fun om ↦ by
    have hF_ii : IntervalIntegrable (fun s ↦ |F s om|) volume 0 a :=
      (DiscreteHeat.intervalIntegrable_of_isCadlag (hF_cad om)
        ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩).abs
    have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..a, |F s om| :=
      intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
    rw [ENNReal.ofReal_pow h_int_nn, intervalIntegral.integral_of_le ha.le,
      ofReal_integral_eq_lintegral_ofReal hF_ii.1 (.of_forall fun _ ↦ abs_nonneg _)]
    have hcongr_s : ∫⁻ s in Ioc 0 a, ENNReal.ofReal |F s om| =
        ∫⁻ s in Ioc 0 a, ENNReal.ofReal (s ^ (-(1 / 4 : ℝ))) *
          ENNReal.ofReal (s ^ (1 / 4 : ℝ) * |F s om|) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← mul_assoc,
        ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hcongr_s]
    have hm1 : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(1 / 4 : ℝ))))
        (volume.restrict (Ioc 0 a)) :=
      (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    have hm2 : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (1 / 4 : ℝ) * |F s om|))
        (volume.restrict (Ioc 0 a)) := by
      have hm_f : AEMeasurable (fun s ↦ |F s om|) (volume.restrict (Ioc 0 a)) :=
        hF_ii.1.aestronglyMeasurable.aemeasurable
      exact ((measurable_id.pow_const _).aemeasurable.mul hm_f).ennreal_ofReal
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 a))
      Real.HolderConjugate.two_two hm1 hm2
    have hsq := pow_le_pow_left' hcs 2
    have hpow1 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [mul_pow, hpow1, hpow1] at hsq
    simp only [ENNReal.rpow_two] at hsq
    refine hsq.trans_eq ?_
    rw [hsqrt_int_eq]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg hs.1.le _) (abs_nonneg _)),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le, sq_abs]
    have hhalf : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow]
  have hG_eq_om : ∀ om,
      ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2) =
      ∫⁻ s in Ioc 0 a, (if s ∈ Ioc 0 a then ENNReal.ofReal (√s * F s om ^ 2) else 0) :=
    fun om ↦ setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs]
  have hswap :
      (∫⁻ om, (∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2)) ∂μ) =
      ∫⁻ s in Ioc 0 a, ∫⁻ om, ENNReal.ofReal (√s * F s om ^ 2) ∂μ := by
    have h1 : (∫⁻ om, (∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2)) ∂μ) =
        ∫⁻ om, (∫⁻ s, (if s ∈ Ioc 0 a then ENNReal.ofReal (√s * F s om ^ 2) else 0)
          ∂(volume.restrict (Ioc 0 a))) ∂μ := by
      congr 1; ext om; exact hG_eq_om om
    rw [h1, lintegral_lintegral_swap hG_m.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp [hs]
  have hs_le : ∫⁻ s in Ioc 0 a, ∫⁻ om, ENNReal.ofReal (√s * F s om ^ 2) ∂μ ≤
      ENNReal.ofReal (K * a) := by
    have hpt_s : ∀ s ∈ Ioc 0 a,
        ∫⁻ om, ENNReal.ofReal (√s * F s om ^ 2) ∂μ ≤ ENNReal.ofReal K := fun s hs ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hF_int s hs).const_mul _)
        (.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc √s * ∫ om, F s om ^ 2 ∂μ
          ≤ √s * (K / √s) := mul_le_mul_of_nonneg_left (hF_bd s hs) (Real.sqrt_nonneg _)
        _ = K := mul_div_cancel₀ K (Real.sqrt_pos.mpr hs.1).ne'
    calc ∫⁻ s in Ioc 0 a, ∫⁻ om, ENNReal.ofReal (√s * F s om ^ 2) ∂μ
        ≤ ∫⁻ _s in Ioc 0 a, ENNReal.ofReal K := setLIntegral_mono' measurableSet_Ioc hpt_s
      _ = ENNReal.ofReal K * ENNReal.ofReal a := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (K * a) := (ENNReal.ofReal_mul hK).symm
  calc ∫⁻ om, ENNReal.ofReal ((∫ s in (0 : ℝ)..a, |F s om|) ^ 2) ∂μ
      ≤ ∫⁻ om, (ENNReal.ofReal (2 * √a) *
          ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2)) ∂μ := lintegral_mono hpt_om
    _ = ENNReal.ofReal (2 * √a) *
          ∫⁻ om, (∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2)) ∂μ := by
        refine lintegral_const_mul'' _ ?_
        have heq_om : (fun om ↦ ∫⁻ s in Ioc 0 a, ENNReal.ofReal (√s * F s om ^ 2)) =
            fun om ↦ ∫⁻ s, (if s ∈ Ioc 0 a then ENNReal.ofReal (√s * F s om ^ 2) else 0)
              ∂(volume.restrict (Ioc 0 a)) := funext hG_eq_om
        rw [heq_om]
        exact hG_m.aemeasurable.lintegral_prod_right'
    _ ≤ ENNReal.ofReal (2 * √a) * ENNReal.ofReal (K * a) := by
        rw [hswap]; exact mul_le_mul_of_nonneg_left hs_le zero_le
    _ = ENNReal.ofReal (2 * K * a * √a) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Restrict a càdlàg function on `Icc c d` to a subinterval `Icc a b`. -/
lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

/-- Constant scalar multiple of a càdlàg path is càdlàg. -/
lemma isCadlag_const_mul {a b : ℝ} (c : ℝ) {f : Icc a b → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Icc a b ↦ c * f t) :=
  hf.continuous_comp (continuous_const.mul continuous_id)

/-- Finite sum of càdlàg paths is càdlàg. -/
lemma isCadlag_finset_sum {a b : ℝ} {ι : Type*} (S : Finset ι)
    {f : ι → Icc a b → ℝ} (hf : ∀ i ∈ S, IsCadlag (f i)) :
    IsCadlag (fun t : Icc a b ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsCadlag.const : IsCadlag (fun _ : Icc a b ↦ (0 : ℝ)))
  | @insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext t
    exact Finset.sum_insert hi

/-- Positive time rescaling preserves the càdlàg property. -/
lemma isCadlag_comp_mul_pos {c a T : ℝ} (hc : 0 < c) (hca : c * a ≤ c * T)
    (f : ℝ → ℝ) (hf : IsCadlag (fun τ : Icc (0 : ℝ) (c * T) ↦ f τ.1)) :
    IsCadlag (fun s : Icc (0 : ℝ) a ↦ f (c * s.1)) := by
  let scale : Icc (0 : ℝ) a → Icc (0 : ℝ) (c * T) := fun s ↦
    ⟨c * s.1, mul_nonneg hc.le s.2.1, (mul_le_mul_of_nonneg_left s.2.2 hc.le).trans hca⟩
  have hscale_cont : Continuous scale := (continuous_const.mul continuous_subtype_val).subtype_mk _
  exact
    { isRightContinuous := fun s ↦
        (hf.isRightContinuous (scale s)).comp hscale_cont.continuousWithinAt
          fun _ h ↦ Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left
            (Subtype.coe_lt_coe.mpr h) hc)
      tendsto_nhdsLT := fun s ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (scale s)
        refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hscale_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ h ↦
              Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left
                (Subtype.coe_lt_coe.mpr h) hc)⟩)⟩ }

/-- Measurability of the time integral `∫ u in 0..τ, Z' u x om` from upgraded heat data. -/
lemma measurable_intervalIntegral_Z'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ (N : ℝ) ^ 2 * T) (x : ℤ) :
    Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ, Z' u x om) := by
  have hZ_jm := jointMeasurable_Z'_of_upgraded hU hτ0 le_rfl hτT x
  let clamp : ℝ × Ω → Icc (0 : ℝ) τ × Ω := fun p ↦
    (⟨min τ (max 0 p.1), le_min hτ0 (le_max_left 0 p.1), min_le_left τ _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun u : ℝ ↦ (⟨min τ (max 0 u),
        le_min hτ0 (le_max_left 0 u), min_le_left τ _⟩ : Icc (0 : ℝ) τ)) :=
      ((continuous_const (y := τ)).min ((continuous_const (y := 0)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  have hprod_m : Measurable (Function.uncurry fun om u ↦
      (Ioc (0 : ℝ) τ).indicator (fun z ↦ if z ∈ Icc (0 : ℝ) τ then Z' z x om else 0) u) := by
    have heq : (Function.uncurry fun om u ↦
        (Ioc (0 : ℝ) τ).indicator (fun z ↦ if z ∈ Icc (0 : ℝ) τ then Z' z x om else 0) u) =
        fun p : Ω × ℝ ↦ (Ioc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (Icc (0 : ℝ) τ ×ˢ univ).indicator
            (fun q : ℝ × Ω ↦ Z' (clamp q).1.1 x (clamp q).2) (p.2, p.1) := by
      ext ⟨om, u⟩
      simp only [Function.uncurry_apply_pair]
      by_cases hu1 : u ∈ Ioc (0 : ℝ) τ
      · have hu2 : u ∈ Icc (0 : ℝ) τ := Ioc_subset_Icc_self hu1
        simp only [Set.indicator_of_mem hu1, Set.indicator_of_mem (mk_mem_prod hu2 (mem_univ om)),
          hu2, ↓reduceIte, one_mul, clamp, max_eq_right hu2.1, min_eq_right hu2.2]
      · simp only [Set.indicator_of_notMem hu1, zero_mul]
    rw [heq]
    refine (((measurable_one.indicator measurableSet_Ioc).comp measurable_snd).mul ?_)
    exact ((hZ_jm.comp hclamp).indicator (measurableSet_Icc.prod MeasurableSet.univ)).comp
      measurable_swap
  have heq_f : (fun om ↦ ∫ u in (0 : ℝ)..τ, Z' u x om) = fun om ↦ ∫ u, Function.uncurry
      (fun om u ↦ (Ioc (0 : ℝ) τ).indicator
        (fun z ↦ if z ∈ Icc (0 : ℝ) τ then Z' z x om else 0) u) (om, u) := by
    ext om
    rw [intervalIntegral.integral_of_le hτ0, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    simp only [Function.uncurry_apply_pair]
    by_cases hu : u ∈ Ioc (0 : ℝ) τ
    · simp only [Set.indicator_of_mem hu, Ioc_subset_Icc_self hu, ↓reduceIte]
    · simp only [Set.indicator_of_notMem hu]
  rw [heq_f]
  exact (hprod_m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma bdy_term_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β κ₁ B_N C_φ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκβ : 2 * κ₁ < β)
    (hBN : 0 ≤ B_N) (_hCφ : 0 ≤ C_φ)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    {φ : ℝ → ℝ} (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|))
    (y z : ℤ) (hyz : |(z : ℝ) - (y : ℝ)| ≤ 1) :
    let g : Ω → ℝ := fun om ↦
      φ ((y : ℝ) / (N : ℝ)) * ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * a), Z' u z om
    Integrable (fun om ↦ g om ^ 2) μ ∧
    ∫ om, g om ^ 2 ∂μ ≤
      (C_φ ^ 2 * (N : ℝ) ^ 4 * a ^ 2 * B_N * Real.exp (2 * κ₁ / (N : ℝ))) *
        Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
  intro g
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  let τa : ℝ := (N : ℝ) ^ 2 * a
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  let f_s : ℝ → Ω → ℝ := fun s om ↦ Z' ((N : ℝ) ^ 2 * s) z om
  let scale : Icc (0 : ℝ) a × Ω → Icc (0 : ℝ) τa × Ω := fun p ↦
    (⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg hN2_pos.le p.1.2.1,
      mul_le_mul_of_nonneg_left p.1.2.2 hN2_pos.le⟩, p.2)
  have hscale_m : Measurable scale := by
    have h1 : Continuous (fun s : Icc (0 : ℝ) a ↦ (⟨(N : ℝ) ^ 2 * s.1,
        mul_nonneg hN2_pos.le s.2.1, mul_le_mul_of_nonneg_left s.2.2 hN2_pos.le⟩ :
        Icc (0 : ℝ) τa)) :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (h1.measurable.comp measurable_fst).prodMk measurable_snd
  have hf_jm : Measurable (fun p : Icc (0 : ℝ) a × Ω ↦ f_s p.1.1 p.2) :=
    (jointMeasurable_Z'_of_upgraded hU hτa_nn le_rfl hτa_TN z).comp hscale_m
  have hf_cad : ∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦ f_s s.1 om) := fun om ↦
    isCadlag_comp_mul_pos hN2_pos (mul_le_mul_of_nonneg_left haT hN2_pos.le)
      (fun u ↦ Z' u z om) (hU.Z'_cad om z)
  have hZ_abs_bd := measurable_and_integral_intervalIntegral_abs_pow_le ha.le (q := 2)
    (by norm_num) hf_jm hf_cad
    (fun s hs ↦ hZ_int s ⟨hs.1, hs.2.trans haT⟩ z)
    (B := B_N * Real.exp (2 * κ₁ * |(z : ℝ)| / (N : ℝ)))
    (by positivity)
    (fun s hs ↦ hZ_bd_N s ⟨hs.1, hs.2.trans haT⟩ z)
  have hg_m : Measurable g :=
    measurable_const.mul (measurable_intervalIntegral_Z'_of_upgraded hU hτa_nn hτa_TN z)
  have hg_le : ∀ om, g om ^ 2 ≤ (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4) *
      (∫ s in (0 : ℝ)..a, |f_s s om|) ^ 2 := fun om ↦ by
    have heq_u : ∫ u in (0 : ℝ)..τa, Z' u z om =
        (N : ℝ) ^ 2 * ∫ s in (0 : ℝ)..a, f_s s om := by
      have h1 := intervalIntegral.smul_integral_comp_mul_left (fun u ↦ Z' u z om)
        ((N : ℝ) ^ 2) (a := 0) (b := a)
      simp only [mul_zero, smul_eq_mul] at h1
      exact h1.symm
    have hnorm : |∫ s in (0 : ℝ)..a, f_s s om| ≤ ∫ s in (0 : ℝ)..a, |f_s s om| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ f_s s om) (μ := volume) ha.le
    have hsq1 : (∫ s in (0 : ℝ)..a, f_s s om) ^ 2 ≤ (∫ s in (0 : ℝ)..a, |f_s s om|) ^ 2 := by
      rw [← sq_abs (∫ s in (0 : ℝ)..a, f_s s om)]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    dsimp only [g]
    rw [heq_u, mul_pow, mul_pow]
    calc φ ((y : ℝ) / (N : ℝ)) ^ 2 * (((N : ℝ) ^ 2) ^ 2 * (∫ s in (0 : ℝ)..a, f_s s om) ^ 2)
        = (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4) * (∫ s in (0 : ℝ)..a, f_s s om) ^ 2 := by
          ring
      _ ≤ (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4) *
            (∫ s in (0 : ℝ)..a, |f_s s om|) ^ 2 := by gcongr
  have hg_int : Integrable (fun om ↦ g om ^ 2) μ := by
    refine (hZ_abs_bd.2.1.const_mul (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4)).mono'
      (hg_m.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_le om
  refine ⟨hg_int, ?_⟩
  refine (integral_mono hg_int
    (hZ_abs_bd.2.1.const_mul (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4)) hg_le).trans ?_
  rw [integral_const_mul]
  have h1 : ∫ om, (∫ s in (0 : ℝ)..a, |f_s s om|) ^ 2 ∂μ ≤
      a ^ 2 * (B_N * Real.exp (2 * κ₁ * |(z : ℝ)| / (N : ℝ))) := by
    simpa [sub_zero, sq] using hZ_abs_bd.2.2
  have hφy : φ ((y : ℝ) / (N : ℝ)) ^ 2 ≤
      C_φ ^ 2 * Real.exp (-2 * β * |(y : ℝ)| / (N : ℝ)) := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd ((y : ℝ) / (N : ℝ))) 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul, abs_div, abs_of_pos hN_pos] at hp
    refine hp.trans_eq ?_; congr 2; push_cast; ring
  have hz_le : |(z : ℝ)| ≤ |(y : ℝ)| + 1 := by
    calc |(z : ℝ)| = |((z : ℝ) - (y : ℝ)) + (y : ℝ)| := by ring_nf
      _ ≤ |(z : ℝ) - (y : ℝ)| + |(y : ℝ)| := abs_add_le _ _
      _ ≤ 1 + |(y : ℝ)| := add_le_add hyz le_rfl
      _ = |(y : ℝ)| + 1 := add_comm _ _
  have hexp_comb : Real.exp (-2 * β * |(y : ℝ)| / (N : ℝ)) *
      Real.exp (2 * κ₁ * |(z : ℝ)| / (N : ℝ)) ≤
      Real.exp (2 * κ₁ / (N : ℝ)) * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hy_nn : 0 ≤ |(y : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) hN_pos.le
    have hk_le : 2 * κ₁ * |(z : ℝ)| / (N : ℝ) ≤
        2 * κ₁ * (|(y : ℝ)| / (N : ℝ)) + 2 * κ₁ / (N : ℝ) := by
      calc 2 * κ₁ * |(z : ℝ)| / (N : ℝ)
          ≤ 2 * κ₁ * (|(y : ℝ)| + 1) / (N : ℝ) := by gcongr
        _ = 2 * κ₁ * (|(y : ℝ)| / (N : ℝ)) + 2 * κ₁ / (N : ℝ) := by ring
    have hcoef : -2 * β + 2 * κ₁ ≤ -β := by linarith
    have h2 : (-2 * β + 2 * κ₁) * (|(y : ℝ)| / (N : ℝ)) ≤ (-β) * (|(y : ℝ)| / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef hy_nn
    linarith [show -2 * β * |(y : ℝ)| / (N : ℝ) = (-2 * β) * (|(y : ℝ)| / (N : ℝ)) by ring,
      show -β * |(y : ℝ)| / (N : ℝ) = (-β) * (|(y : ℝ)| / (N : ℝ)) by ring]
  calc (φ ((y : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) ^ 4) *
        ∫ om, (∫ s in (0 : ℝ)..a, |f_s s om|) ^ 2 ∂μ
      ≤ (C_φ ^ 2 * Real.exp (-2 * β * |(y : ℝ)| / (N : ℝ)) * (N : ℝ) ^ 4) *
          (a ^ 2 * (B_N * Real.exp (2 * κ₁ * |(z : ℝ)| / (N : ℝ)))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hφy (by positivity)) h1
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = (C_φ ^ 2 * (N : ℝ) ^ 4 * a ^ 2 * B_N) *
          (Real.exp (-2 * β * |(y : ℝ)| / (N : ℝ)) *
            Real.exp (2 * κ₁ * |(z : ℝ)| / (N : ℝ))) := by ring
    _ ≤ (C_φ ^ 2 * (N : ℝ) ^ 4 * a ^ 2 * B_N) *
          (Real.exp (2 * κ₁ / (N : ℝ)) * Real.exp (-β * |(y : ℝ)| / (N : ℝ))) := by
        gcongr
    _ = (C_φ ^ 2 * (N : ℝ) ^ 4 * a ^ 2 * B_N * Real.exp (2 * κ₁ / (N : ℝ))) *
          Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by ring

/-- Single boundary term appearing in discrete integration by parts on `latticeBox L`. -/
noncomputable def weakPairingBdyTerm {Ω : Type*} (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (y z : ℤ) (om : Ω) : ℝ :=
  φ ((y : ℝ) / (N : ℝ)) * ∫ u in (0 : ℝ)..τa, Z' u z om

/-- Definitional formula for `weakPairingBdyTerm`. -/
@[simp] lemma weakPairingBdyTerm_def {Ω : Type*} (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (y z : ℤ) (om : Ω) :
    weakPairingBdyTerm N τa φ Z' y z om =
      φ ((y : ℝ) / (N : ℝ)) * ∫ u in (0 : ℝ)..τa, Z' u z om := rfl

/-- Sum of the four boundary terms from discrete integration by parts on `latticeBox L`. -/
noncomputable def weakPairingBdy {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * (α / 2) *
    (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om -
      weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om +
      weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om -
      weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om)

/-- Definitional formula for `weakPairingBdy`. -/
@[simp] lemma weakPairingBdy_def {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) :
    weakPairingBdy α N τa φ Z' L om =
      (N : ℝ)⁻¹ * (α / 2) *
        (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om -
          weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om +
          weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om -
          weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om) := rfl

/-- Exponentially fast $L^2$ decay of the boundary term `weakPairingBdy` as `L → ∞`. -/
lemma bdy_L2_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β κ₁ B_N C_φ : ℝ} (hβ : 0 < β) (hκ₁ : 0 ≤ κ₁) (hκβ : 2 * κ₁ < β)
    (hBN : 0 ≤ B_N) (hCφ : 0 ≤ C_φ)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    {φ : ℝ → ℝ} (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|)) :
    let τa := (N : ℝ) ^ 2 * a
    (∀ L : ℕ, Integrable (fun om ↦ weakPairingBdy α N τa φ Z' L om ^ 2) μ) ∧
      Tendsto (fun L : ℕ ↦ ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ) atTop (𝓝 0) := by
  intro τa
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτa_nn : 0 ≤ τa := mul_nonneg (sq_nonneg _) ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT (sq_nonneg _)
  let C_bdy1 : ℝ := C_φ ^ 2 * (N : ℝ) ^ 4 * a ^ 2 * B_N * Real.exp (2 * κ₁ / (N : ℝ))
  let C_bdy2 : ℝ := 4 * ((N : ℝ)⁻¹ * (α / 2)) ^ 2 * (4 * C_bdy1)
  have hbdy_le : ∀ L : ℕ, Integrable (fun om ↦ weakPairingBdy α N τa φ Z' L om ^ 2) μ ∧
      ∫ om, weakPairingBdy α N τa φ Z' L om ^ 2 ∂μ ≤
        C_bdy2 * Real.exp (-(β / (N : ℝ)) * (L : ℝ)) := fun L ↦ by
    have ht1 := bdy_term_L2_le ha haT hN hU hκ₁ hκβ hBN hCφ hZ_int hZ_bd_N hφ_bd
      (-(L : ℤ)) (-(L : ℤ) - 1) (by rw [abs_le]; constructor <;> { push_cast; linarith })
    have ht2 := bdy_term_L2_le ha haT hN hU hκ₁ hκβ hBN hCφ hZ_int hZ_bd_N hφ_bd
      (-(L : ℤ) - 1) (-(L : ℤ)) (by rw [abs_le]; constructor <;> { push_cast; linarith })
    have ht3 := bdy_term_L2_le ha haT hN hU hκ₁ hκβ hBN hCφ hZ_int hZ_bd_N hφ_bd
      (L : ℤ) ((L : ℤ) + 1) (by rw [abs_le]; constructor <;> { push_cast; linarith })
    have ht4 := bdy_term_L2_le ha haT hN hU hκ₁ hκβ hBN hCφ hZ_int hZ_bd_N hφ_bd
      ((L : ℤ) + 1) (L : ℤ) (by rw [abs_le]; constructor <;> { push_cast; linarith })
    have hti1 : Integrable
        (fun om ↦ weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om ^ 2) μ := ht1.1
    have hti2 : Integrable
        (fun om ↦ weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om ^ 2) μ := ht2.1
    have hti3 : Integrable
        (fun om ↦ weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om ^ 2) μ := ht3.1
    have hti4 : Integrable
        (fun om ↦ weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om ^ 2) μ := ht4.1
    have hbt : ∀ y z, Measurable (weakPairingBdyTerm N τa φ Z' y z) := fun y z ↦
      measurable_const.mul (measurable_intervalIntegral_Z'_of_upgraded hU hτa_nn hτa_TN z)
    have hBdy_m : Measurable (weakPairingBdy α N τa φ Z' L) :=
      ((((hbt _ _).sub (hbt _ _)).add (hbt _ _)).sub (hbt _ _)).const_mul _
    have hpt : ∀ om, weakPairingBdy α N τa φ Z' L om ^ 2 ≤ 4 * ((N : ℝ)⁻¹ * (α / 2)) ^ 2 *
        (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om ^ 2) := fun om ↦ by
      dsimp only [weakPairingBdy]
      rw [mul_pow]
      have h4 : ∀ p q r s : ℝ, (p - q + r - s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) :=
        fun p q r s ↦ by
          nlinarith [sq_nonneg (p + q), sq_nonneg (r + s), sq_nonneg ((p - q) - (r - s))]
      have hsq := h4
        (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om)
        (weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om)
        (weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om)
        (weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om)
      calc ((N : ℝ)⁻¹ * (α / 2)) ^ 2 * _ ^ 2
          ≤ ((N : ℝ)⁻¹ * (α / 2)) ^ 2 * (4 * _) := by gcongr
        _ = _ := by ring
    have h12 : Integrable (fun om ↦
        weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om ^ 2) μ := hti1.add hti2
    have h123 : Integrable (fun om ↦
        weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om ^ 2) μ := h12.add hti3
    have hdom : Integrable (fun om ↦ 4 * ((N : ℝ)⁻¹ * (α / 2)) ^ 2 *
        (weakPairingBdyTerm N τa φ Z' (-(L : ℤ)) (-(L : ℤ) - 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (-(L : ℤ) - 1) (-(L : ℤ)) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' (L : ℤ) ((L : ℤ) + 1) om ^ 2 +
          weakPairingBdyTerm N τa φ Z' ((L : ℤ) + 1) (L : ℤ) om ^ 2)) μ :=
      (h123.add hti4).const_mul _
    have hint : Integrable (fun om ↦ weakPairingBdy α N τa φ Z' L om ^ 2) μ := by
      refine hdom.mono' (hBdy_m.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt om
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    rw [integral_const_mul, integral_add h123 hti4, integral_add h12 hti3, integral_add hti1 hti2]
    have hL_le1 : (L : ℝ) ≤ |((-(L : ℤ) : ℤ) : ℝ)| := by simp
    have hL_le2 : (L : ℝ) ≤ |((-(L : ℤ) - 1 : ℤ) : ℝ)| := by
      push_cast; rw [abs_of_nonpos (by linarith)]; linarith
    have hL_le3 : (L : ℝ) ≤ |((L : ℤ) : ℝ)| := by simp
    have hL_le4 : (L : ℝ) ≤ |(((L : ℤ) + 1 : ℤ) : ℝ)| := by
      push_cast; rw [abs_of_nonneg (by positivity)]; linarith
    have hexp_le : ∀ z : ℤ, (L : ℝ) ≤ |(z : ℝ)| →
        Real.exp (-β * |(z : ℝ)| / (N : ℝ)) ≤ Real.exp (-(β / (N : ℝ)) * (L : ℝ)) :=
      fun z hz ↦ Real.exp_le_exp.mpr (by
        rw [show -(β / (N : ℝ)) * (L : ℝ) = -β * (L : ℝ) / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hβ.le)) hN_pos.le)
    calc 4 * ((N : ℝ)⁻¹ * (α / 2)) ^ 2 * _
        ≤ 4 * ((N : ℝ)⁻¹ * (α / 2)) ^ 2 *
            (C_bdy1 * Real.exp (-(β / (N : ℝ)) * (L : ℝ)) +
              C_bdy1 * Real.exp (-(β / (N : ℝ)) * (L : ℝ)) +
              C_bdy1 * Real.exp (-(β / (N : ℝ)) * (L : ℝ)) +
              C_bdy1 * Real.exp (-(β / (N : ℝ)) * (L : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
            (ht1.2.trans (mul_le_mul_of_nonneg_left (hexp_le _ hL_le1) (by positivity)))
            (ht2.2.trans (mul_le_mul_of_nonneg_left (hexp_le _ hL_le2) (by positivity))))
            (ht3.2.trans (mul_le_mul_of_nonneg_left (hexp_le _ hL_le3) (by positivity))))
            (ht4.2.trans (mul_le_mul_of_nonneg_left (hexp_le _ hL_le4) (by positivity))))
            (by positivity)
      _ = C_bdy2 * Real.exp (-(β / (N : ℝ)) * (L : ℝ)) := by dsimp only [C_bdy2]; ring
  refine ⟨fun L ↦ (hbdy_le L).1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun L ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun L ↦ (hbdy_le L).2)
  have h_exp_0 : Tendsto (fun L : ℕ ↦ Real.exp (-(β / (N : ℝ)) * (L : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (div_pos hβ hN_pos)))
  simpa only [mul_zero] using h_exp_0.const_mul C_bdy2

/-- Exponentially weighted finite-box $L^1$ norm of `Z'` at continuum time `s`. -/
noncomputable def weakPairingQBox {Ω : Type*} (N : ℕ) (β : ℝ) (Z' : ℝ → ℤ → Ω → ℝ)
    (L : ℕ) (s : ℝ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
    Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|

/-- Definitional formula for `weakPairingQBox`. -/
@[simp] lemma weakPairingQBox_def {Ω : Type*} (N : ℕ) (β : ℝ) (Z' : ℝ → ℤ → Ω → ℝ)
    (L : ℕ) (s : ℝ) (om : Ω) :
    weakPairingQBox N β Z' L s om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om| := rfl

/-- Measurability, càdlàg paths, and $s^{-1/2}$-weighted $L^2$ control for `weakPairingQBox`. -/
lemma weakPairingQBox_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β κ₁ B_N M_Q : ℝ} (hβ : 0 < β) (hκβ : 2 * κ₁ < β)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hZ_bd_unif : ∀ s ∈ Ioc (0 : ℝ) a, √s * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ≤ M_Q)
    (L : ℕ) :
    Measurable (fun p : Icc (0 : ℝ) a × Ω ↦ weakPairingQBox N β Z' L p.1.1 p.2) ∧
    (∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦ weakPairingQBox N β Z' L s.1 om)) ∧
    (∀ s ∈ Ioc (0 : ℝ) a, Integrable (fun om ↦ weakPairingQBox N β Z' L s om ^ 2) μ) ∧
    (∀ s ∈ Ioc (0 : ℝ) a,
      ∫ om, weakPairingQBox N β Z' L s om ^ 2 ∂μ ≤ (2 * (1 + β⁻¹) * M_Q) / √s) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  let τa : ℝ := (N : ℝ) ^ 2 * a
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let S_N_bd : ℝ := 2 * (1 + β⁻¹)
  have hSN_bd : (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) ≤ S_N_bd := by
    refine (tsum_exp_neg_le_of_pos hβ hN).trans ?_
    have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    dsimp only [S_N_bd]; linarith
  have h_inv_summ : Summable (fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ))) := by
    have heq : (fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ))) =
        fun x : ℤ ↦ Real.exp (-(β / (N : ℝ)) * |(x : ℝ)|) := by ext x; congr 1; ring
    rw [heq]; exact summable_exp_neg_abs_int' (div_pos hβ hN_pos)
  have hQ_jm : Measurable (fun p : Icc (0 : ℝ) a × Ω ↦ weakPairingQBox N β Z' L p.1.1 p.2) := by
    let scale : Icc (0 : ℝ) a × Ω → Icc (0 : ℝ) τa × Ω := fun p ↦
      (⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg hN2_pos.le p.1.2.1,
        mul_le_mul_of_nonneg_left p.1.2.2 hN2_pos.le⟩, p.2)
    have hscale_m : Measurable scale := by
      have h1 : Continuous (fun s : Icc (0 : ℝ) a ↦ (⟨(N : ℝ) ^ 2 * s.1,
          mul_nonneg hN2_pos.le s.2.1, mul_le_mul_of_nonneg_left s.2.2 hN2_pos.le⟩ :
          Icc (0 : ℝ) τa)) :=
        (continuous_const.mul continuous_subtype_val).subtype_mk _
      exact (h1.measurable.comp measurable_fst).prodMk measurable_snd
    refine (Finset.measurable_sum _ fun x _ ↦ ?_).const_mul _
    have hz := (jointMeasurable_Z'_of_upgraded hU hτa_nn le_rfl hτa_TN x).comp hscale_m
    exact measurable_const.mul (continuous_abs.measurable.comp hz)
  have hQ_cad : ∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦ weakPairingQBox N β Z' L s.1 om) :=
    fun om ↦ by
      refine isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦ ?_)
      have hc := isCadlag_comp_mul_pos hN2_pos (mul_le_mul_of_nonneg_left haT hN2_pos.le)
        (fun u ↦ Z' u x om) (hU.Z'_cad om x)
      exact isCadlag_const_mul _ (hc.continuous_comp continuous_abs)
  have hQ_int : ∀ s ∈ Ioc (0 : ℝ) a, Integrable (fun om ↦ weakPairingQBox N β Z' L s om ^ 2) μ :=
    fun s hs ↦ by
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans haT⟩
      have hZ_m : ∀ x : ℤ, Measurable (Z' ((N : ℝ) ^ 2 * s) x) := fun x ↦
        (hU.Z'_sm ((N : ℝ) ^ 2 * s) ⟨mul_nonneg hN2_pos.le hs.1.le,
          mul_le_mul_of_nonneg_left hsIcc.2 hN2_pos.le⟩ x).measurable.mono (𝒢.le _) le_rfl
      have hmeas : Measurable (fun om ↦ weakPairingQBox N β Z' L s om ^ 2) :=
        ((Finset.measurable_sum _ fun x _ ↦
          measurable_const.mul (continuous_abs.measurable.comp (hZ_m x))).const_mul _).pow_const 2
      have hpt : ∀ om, weakPairingQBox N β Z' L s om ^ 2 ≤
          ((N : ℝ)⁻¹) ^ 2 * (DiscreteHeat.latticeBox L).card *
          ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 :=
        fun om ↦ by
          dsimp only [weakPairingQBox]
          rw [mul_pow]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (DiscreteHeat.latticeBox L)
            (fun _ ↦ (1 : ℝ)) (fun x ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              |Z' ((N : ℝ) ^ 2 * s) x om|)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          have heq_s : ∑ x ∈ DiscreteHeat.latticeBox L,
              (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2 =
              ∑ x ∈ DiscreteHeat.latticeBox L,
                Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          rw [heq_s] at hcs
          calc ((N : ℝ)⁻¹) ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
                Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2
              ≤ ((N : ℝ)⁻¹) ^ 2 * ((DiscreteHeat.latticeBox L).card *
                  ∑ x ∈ DiscreteHeat.latticeBox L,
                    Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) *
                      |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) := by gcongr
            _ = ((N : ℝ)⁻¹) ^ 2 * (DiscreteHeat.latticeBox L).card *
                  ∑ x ∈ DiscreteHeat.latticeBox L,
                    Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) *
                      |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 := (mul_assoc _ _ _).symm
      have hdom : Integrable (fun om ↦ ((N : ℝ)⁻¹) ^ 2 * (DiscreteHeat.latticeBox L).card *
          ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-2 * β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ :=
        (integrable_finsetSum _ fun x _ ↦ (hZ_int s hsIcc x).const_mul _).const_mul _
      refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om
  refine ⟨hQ_jm, hQ_cad, hQ_int, fun s hs ↦ ?_⟩
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans haT⟩
  have hpt : ∀ om, weakPairingQBox N β Z' L s om ^ 2 ≤
      ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
        ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om ^ 2) :=
    fun om ↦ by
      dsimp only [weakPairingQBox]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (DiscreteHeat.latticeBox L)
        (fun x ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2))
        (fun x ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2) * |Z' ((N : ℝ) ^ 2 * s) x om|)
      have heq1 : ∑ x ∈ DiscreteHeat.latticeBox L,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2) *
            (Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2) * |Z' ((N : ℝ) ^ 2 * s) x om|) =
          ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have heq2 : ∑ x ∈ DiscreteHeat.latticeBox L,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2) ^ 2 =
          ∑ x ∈ DiscreteHeat.latticeBox L, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have heq3 : ∑ x ∈ DiscreteHeat.latticeBox L,
          (Real.exp (-β * |(x : ℝ)| / (N : ℝ) / 2) * |Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2 =
          ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_pow, ← Real.exp_nat_mul, sq_abs]; congr 2; push_cast; ring
      rw [heq1, heq2, heq3] at hcs
      calc ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2
          = ((N : ℝ)⁻¹) ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) ^ 2 := by
            rw [mul_pow]
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((∑ x ∈ DiscreteHeat.latticeBox L,
              Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
              (∑ x ∈ DiscreteHeat.latticeBox L,
                Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om ^ 2)) := by
            gcongr
        _ = _ := by ring
  have hsum_int : Integrable (fun om ↦
      ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
        ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om ^ 2)) μ :=
    ((integrable_finsetSum _ fun x _ ↦ by
      simpa only [sq_abs] using (hZ_int s hsIcc x).const_mul _).const_mul _).const_mul _
  refine (integral_mono (hQ_int s hs) hsum_int hpt).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun x _ ↦ by
      simpa only [sq_abs] using (hZ_int s hsIcc x).const_mul _]
  simp_rw [integral_const_mul]
  have hf1 : (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) ≤
      S_N_bd := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (h_inv_summ.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (by positivity)) hSN_bd
  have hZ_summ_s : Summable (fun x : ℤ ↦
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) := by
    have hmaj : Summable (fun x : ℤ ↦
        Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
          (B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))) := by
      have heq : (fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            (B_N * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))) =
          fun x : ℤ ↦ B_N * Real.exp (-((β - 2 * κ₁) / (N : ℝ)) * |(x : ℝ)|) := by
        ext x; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [heq]
      exact (summable_exp_neg_abs_int' (div_pos (by linarith) hN_pos)).mul_left _
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (by
        simpa only [sq_abs] using hZ_bd_N s hsIcc x) (Real.exp_pos _).le) hmaj
  have hf2 : (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
      M_Q / √s := by
    have h1 : (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
        (N : ℝ)⁻¹ * ∑' x : ℤ,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_left (hZ_summ_s.sum_le_tsum _ fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    exact h1.trans ((le_div_iff₀ (Real.sqrt_pos.mpr hs.1)).mpr (by
      rw [mul_comm]; exact hZ_bd_unif s hs))
  have hf2_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
  calc ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
        ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ)
      ≤ S_N_bd * (M_Q / √s) := mul_le_mul hf1 hf2 hf2_nn (by dsimp only [S_N_bd]; positivity)
    _ = (2 * (1 + β⁻¹) * M_Q) / √s := by dsimp only [S_N_bd]; ring

/-- Abstract $L^2$ domination by a time integral of `Q`. -/
lemma l2_le_of_le_integral_QBox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {T a β M_Q c : ℝ} (ha : 0 < a) (haT : a ≤ T) (hβ : 0 < β) (hMQ : 0 ≤ M_Q)
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℝ → Ω → ℝ}
    (hQ_jm : Measurable (fun p : Icc (0 : ℝ) a × Ω ↦ Q p.1.1 p.2))
    (hQ_cad : ∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦ Q s.1 om))
    (hQ_int : ∀ s ∈ Ioc (0 : ℝ) a, Integrable (fun om ↦ Q s om ^ 2) μ)
    (hQ_bd : ∀ s ∈ Ioc (0 : ℝ) a, ∫ om, Q s om ^ 2 ∂μ ≤ (2 * (1 + β⁻¹) * M_Q) / √s)
    {F : Ω → ℝ} (hF_m : Measurable F)
    (hF_le : ∀ om, |F om| ≤ ∫ s in (0 : ℝ)..a, |c * Q s om|) :
    Integrable (fun om ↦ F om ^ 2) μ ∧
    ∫ om, F om ^ 2 ∂μ ≤ 2 * c ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T * √a := by
  have hT_nn : 0 ≤ T := ha.le.trans haT
  have hS_nn : 0 ≤ 2 * (1 + β⁻¹) := by positivity
  have hF_bd := l2_time_invSqrt_integral_le (K := c ^ 2 * (2 * (1 + β⁻¹) * M_Q)) ha
    (by positivity) (measurable_const.mul hQ_jm) (fun om ↦ isCadlag_const_mul c (hQ_cad om))
    (fun s hs ↦ by
      have heq : (fun om ↦ (c * Q s om) ^ 2) = fun om ↦ c ^ 2 * Q s om ^ 2 := by ext om; ring
      rw [heq]; exact (hQ_int s hs).const_mul _)
    (fun s hs ↦ by
      have heq : (fun om ↦ (c * Q s om) ^ 2) = fun om ↦ c ^ 2 * Q s om ^ 2 := by ext om; ring
      rw [heq, integral_const_mul]
      calc c ^ 2 * ∫ om, Q s om ^ 2 ∂μ
          ≤ c ^ 2 * ((2 * (1 + β⁻¹) * M_Q) / √s) :=
            mul_le_mul_of_nonneg_left (hQ_bd s hs) (sq_nonneg _)
        _ = (c ^ 2 * (2 * (1 + β⁻¹) * M_Q)) / √s := by ring)
  have hpt : ∀ om, F om ^ 2 ≤ (∫ s in (0 : ℝ)..a, |c * Q s om|) ^ 2 := fun om ↦ by
    rw [← sq_abs (F om)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_le om) 2
  have hF_enn : ∫⁻ om, ENNReal.ofReal (F om ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * c ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T * √a) := by
    calc ∫⁻ om, ENNReal.ofReal (F om ^ 2) ∂μ
        ≤ ∫⁻ om, ENNReal.ofReal ((∫ s in (0 : ℝ)..a, |c * Q s om|) ^ 2) ∂μ :=
          lintegral_mono fun om ↦ ENNReal.ofReal_le_ofReal (hpt om)
      _ ≤ ENNReal.ofReal (2 * (c ^ 2 * (2 * (1 + β⁻¹) * M_Q)) * a * √a) := hF_bd
      _ ≤ ENNReal.ofReal (2 * c ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T * √a) :=
          ENNReal.ofReal_le_ofReal (by
            calc 2 * (c ^ 2 * (2 * (1 + β⁻¹) * M_Q)) * a * √a
                ≤ 2 * (c ^ 2 * (2 * (1 + β⁻¹) * M_Q)) * T * √a := by gcongr
              _ = _ := by ring)
  have hF_int : Integrable (fun om ↦ F om ^ 2) μ := by
    refine ⟨(hF_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hF_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by rwa [ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun _ ↦ sq_nonneg _)])

/-- Rescaled discrete-Laplacian pairing integral on `latticeBox L`. -/
noncomputable def weakPairingIntLap {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, ∫ u in (0 : ℝ)..τa,
    (α / 2) * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om

/-- Definitional formula for `weakPairingIntLap`. -/
@[simp] lemma weakPairingIntLap_def {Ω : Type*} (α : ℝ) (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) :
    weakPairingIntLap α N τa φ Z' L om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, ∫ u in (0 : ℝ)..τa,
        (α / 2) * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
          Z' u x om := rfl

/-- Rescaled drift pairing integral on `latticeBox L`. -/
noncomputable def weakPairingDrift {Ω : Type*} (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (D' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, ∫ u in (0 : ℝ)..τa,
    φ ((x : ℝ) / (N : ℝ)) * D' u x om

/-- Definitional formula for `weakPairingDrift`. -/
@[simp] lemma weakPairingDrift_def {Ω : Type*} (N : ℕ) (τa : ℝ) (φ : ℝ → ℝ)
    (D' : ℝ → ℤ → Ω → ℝ) (L : ℕ) (om : Ω) :
    weakPairingDrift N τa φ D' L om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, ∫ u in (0 : ℝ)..τa,
        φ ((x : ℝ) / (N : ℝ)) * D' u x om := rfl

/-- $L^2$ bound for the rescaled discrete-Laplacian pairing term `weakPairingIntLap`. -/
lemma intLap_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β M_Q C_φ : ℝ} (hβ : 0 < β) (hMQ : 0 ≤ M_Q) (hCφ : 0 ≤ C_φ)
    (hQ_jm : ∀ L : ℕ, Measurable (fun p : Icc (0 : ℝ) a × Ω ↦
      weakPairingQBox N β Z' L p.1.1 p.2))
    (hQ_cad : ∀ L : ℕ, ∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦
      weakPairingQBox N β Z' L s.1 om))
    (hQ_int : ∀ L : ℕ, ∀ s ∈ Ioc (0 : ℝ) a,
      Integrable (fun om ↦ weakPairingQBox N β Z' L s om ^ 2) μ)
    (hQ_bd : ∀ L : ℕ, ∀ s ∈ Ioc (0 : ℝ) a,
      ∫ om, weakPairingQBox N β Z' L s om ^ 2 ∂μ ≤ (2 * (1 + β⁻¹) * M_Q) / √s)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ z, HasDerivAt φ (φ' z) z) (hφ'' : ∀ z, HasDerivAt φ' (φ'' z) z)
    (hφ''_bd : ∀ z, |φ'' z| ≤ C_φ * Real.exp (-β * |z|)) (L : ℕ) :
    let τa := (N : ℝ) ^ 2 * a
    let c_lap := α * Real.exp β * C_φ
    Measurable (weakPairingIntLap α N τa φ Z' L) ∧
    Integrable (fun om ↦ weakPairingIntLap α N τa φ Z' L om ^ 2) μ ∧
    ∫ om, weakPairingIntLap α N τa φ Z' L om ^ 2 ∂μ ≤
      2 * c_lap ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T * √a := by
  intro τa c_lap
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  have h_m : Measurable (weakPairingIntLap α N τa φ Z' L) := by
    refine (Finset.measurable_sum _ fun x _ ↦ ?_).const_mul _
    have heq : (fun om ↦ ∫ u in (0 : ℝ)..τa, (α / 2) *
        DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om) =
        fun om ↦ ((α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            ∫ u in (0 : ℝ)..τa, Z' u x om := by
      ext om; rw [intervalIntegral.integral_const_mul]
    rw [heq]
    exact measurable_const.mul (measurable_intervalIntegral_Z'_of_upgraded hU hτa_nn hτa_TN x)
  have hZ_ii : ∀ om (x : ℤ), IntervalIntegrable (fun u ↦ Z' u x om) volume 0 τa := fun om x ↦
    DiscreteHeat.intervalIntegrable_of_isCadlag
      (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτa_TN) (fun u ↦ Z' u x om)
        (hU.Z'_cad om x)) ⟨le_rfl, hτa_nn⟩ ⟨hτa_nn, le_rfl⟩
  have h_le : ∀ om, |weakPairingIntLap α N τa φ Z' L om| ≤
      ∫ s in (0 : ℝ)..a, |c_lap * weakPairingQBox N β Z' L s om| := fun om ↦ by
    have heq_u : weakPairingIntLap α N τa φ Z' L om = ∫ s in (0 : ℝ)..a,
        (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
            Z' ((N : ℝ) ^ 2 * s) x om) := by
      dsimp only [weakPairingIntLap]
      rw [← intervalIntegral.integral_finsetSum (fun x _ ↦ (hZ_ii om x).const_mul _),
        ← intervalIntegral.integral_const_mul]
      have h1 := intervalIntegral.smul_integral_comp_mul_left
        (fun u ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om)
        ((N : ℝ) ^ 2) (a := 0) (b := a)
      simp only [mul_zero, smul_eq_mul] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
    have h_ii1 : IntervalIntegrable (fun s ↦ (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
            Z' ((N : ℝ) ^ 2 * s) x om)) volume 0 a := by
      have hsum_ii : IntervalIntegrable
          (∑ x ∈ DiscreteHeat.latticeBox L, fun s ↦ (α / 2) *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * s) x om) volume 0 a :=
        IntervalIntegrable.sum (DiscreteHeat.latticeBox L) fun x _ ↦
          (DiscreteHeat.intervalIntegrable_of_isCadlag
            (isCadlag_comp_mul_pos hN2_pos (mul_le_mul_of_nonneg_left haT hN2_pos.le)
              (fun u ↦ Z' u x om) (hU.Z'_cad om x))
            ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩).const_mul _
      simpa only [Finset.sum_apply] using (hsum_ii.const_mul (N : ℝ)⁻¹).const_mul ((N : ℝ) ^ 2)
    rw [heq_u]
    have h_norm : |∫ s in (0 : ℝ)..a, (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
            Z' ((N : ℝ) ^ 2 * s) x om)| ≤
        ∫ s in (0 : ℝ)..a, |(N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * s) x om)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * s) x om)) (μ := volume) ha.le
    refine h_norm.trans (intervalIntegral.integral_mono_on ha.le h_ii1.abs
      (DiscreteHeat.intervalIntegrable_of_isCadlag
        ((isCadlag_const_mul c_lap (hQ_cad L om)).continuous_comp continuous_abs)
        ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩) fun s _ ↦ ?_)
    have hlap_x : ∀ x : ℤ,
        |DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x| ≤
          2 * C_φ * Real.exp β * ((N : ℝ)⁻¹) ^ 2 *
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := fun x ↦ by
      have h1 := abs_second_diff_le_of_exp_bound hβ.le hCφ (inv_pos.mpr hN_pos)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hN)) hφ' hφ'' hφ''_bd ((x : ℝ) / (N : ℝ))
      rw [DiscreteHeat.discreteLaplacian_def]
      have ha1 : ((x + 1 : ℤ) : ℝ) / (N : ℝ) = (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by push_cast; ring
      have ha2 : ((x - 1 : ℤ) : ℝ) / (N : ℝ) = (x : ℝ) / (N : ℝ) - (N : ℝ)⁻¹ := by push_cast; ring
      rw [ha1, ha2]; refine h1.trans_eq ?_; rw [abs_div, abs_of_pos hN_pos]; ring_nf
    calc |(N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
            Z' ((N : ℝ) ^ 2 * s) x om)|
        = (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * |∑ x ∈ DiscreteHeat.latticeBox L, (α / 2) *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * s) x om| := by
          rw [abs_mul, abs_mul, abs_of_pos hN2_pos, abs_of_pos (inv_pos.mpr hN_pos), mul_assoc]
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            |(α / 2) * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * s) x om| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((α / 2) * (2 * C_φ * Real.exp β * ((N : ℝ)⁻¹) ^ 2 *
              Real.exp (-β * |(x : ℝ)| / (N : ℝ)))) * |Z' ((N : ℝ) ^ 2 * s) x om| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α / 2)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlap_x x) (by positivity)) (abs_nonneg _)
      _ = c_lap * weakPairingQBox N β Z' L s om := by
          dsimp only [c_lap, weakPairingQBox]
          have h_eq : ∀ x : ℤ,
              (α / 2) * (2 * C_φ * Real.exp β * ((N : ℝ)⁻¹) ^ 2 *
                Real.exp (-β * |(x : ℝ)| / (N : ℝ))) * |Z' ((N : ℝ) ^ 2 * s) x om| =
              (α * C_φ * Real.exp β * ((N : ℝ)⁻¹) ^ 2) *
                (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) :=
            fun x ↦ by ring
          simp_rw [h_eq]
          rw [← Finset.mul_sum]
          have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp [hNne]
      _ ≤ |c_lap * weakPairingQBox N β Z' L s om| := le_abs_self _
  have hb := l2_le_of_le_integral_QBox ha haT hβ hMQ (hQ_jm L) (hQ_cad L) (hQ_int L) (hQ_bd L)
    h_m h_le
  exact ⟨h_m, hb.1, hb.2⟩

/-- $L^2$ bound for the rescaled drift pairing term `weakPairingDrift`. -/
lemma drift_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {β M_Q C_φ : ℝ} (hβ : 0 < β) (hMQ : 0 ≤ M_Q) (_hCφ : 0 ≤ C_φ)
    (hQ_jm : ∀ L : ℕ, Measurable (fun p : Icc (0 : ℝ) a × Ω ↦
      weakPairingQBox N β Z' L p.1.1 p.2))
    (hQ_cad : ∀ L : ℕ, ∀ om, IsCadlag (fun s : Icc (0 : ℝ) a ↦
      weakPairingQBox N β Z' L s.1 om))
    (hQ_int : ∀ L : ℕ, ∀ s ∈ Ioc (0 : ℝ) a,
      Integrable (fun om ↦ weakPairingQBox N β Z' L s om ^ 2) μ)
    (hQ_bd : ∀ L : ℕ, ∀ s ∈ Ioc (0 : ℝ) a,
      ∫ om, weakPairingQBox N β Z' L s om ^ 2 ∂μ ≤ (2 * (1 + β⁻¹) * M_Q) / √s)
    {φ : ℝ → ℝ} (hφ_bd : ∀ z, |φ z| ≤ C_φ * Real.exp (-β * |z|)) (L : ℕ)
    (h_m : Measurable (weakPairingDrift N ((N : ℝ) ^ 2 * a) φ D' L)) :
    let τa := (N : ℝ) ^ 2 * a
    let c_dr := C_D * C_φ
    Integrable (fun om ↦ weakPairingDrift N τa φ D' L om ^ 2) μ ∧
    ∫ om, weakPairingDrift N τa φ D' L om ^ 2 ∂μ ≤
      2 * c_dr ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T * √a := by
  intro τa c_dr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hτa_nn : 0 ≤ τa := mul_nonneg hN2_pos.le ha.le
  have hτa_TN : τa ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left haT hN2_pos.le
  have hZ_ii : ∀ om (x : ℤ), IntervalIntegrable (fun u ↦ Z' u x om) volume 0 τa := fun om x ↦
    DiscreteHeat.intervalIntegrable_of_isCadlag
      (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτa_TN) (fun u ↦ Z' u x om)
        (hU.Z'_cad om x)) ⟨le_rfl, hτa_nn⟩ ⟨hτa_nn, le_rfl⟩
  have hD_ii : ∀ om (x : ℤ), IntervalIntegrable (fun u ↦ D' u x om) volume 0 τa := fun om x ↦ by
    have htot := hU.drift_int om x τa ⟨hτa_nn, hτa_TN⟩
    have h_lap : IntervalIntegrable
        (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) volume 0 τa := by
      simp only [DiscreteHeat.discreteLaplacian_def]
      exact (((hZ_ii om (x + 1)).add (hZ_ii om (x - 1))).sub
        ((hZ_ii om x).const_mul 2)).const_mul (α / 2)
    have heq : (fun u ↦ D' u x om) = fun u ↦
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
          (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x := by ext u; ring
    rw [heq]; exact htot.sub h_lap
  have h_le : ∀ om, |weakPairingDrift N τa φ D' L om| ≤
      ∫ s in (0 : ℝ)..a, |c_dr * weakPairingQBox N β Z' L s om| := fun om ↦ by
    have heq_u : weakPairingDrift N τa φ D' L om = ∫ s in (0 : ℝ)..a,
        (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om) := by
      dsimp only [weakPairingDrift]
      rw [← intervalIntegral.integral_finsetSum (fun x _ ↦ (hD_ii om x).const_mul _),
        ← intervalIntegral.integral_const_mul]
      have h1 := intervalIntegral.smul_integral_comp_mul_left
        (fun u ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' u x om)
        ((N : ℝ) ^ 2) (a := 0) (b := a)
      simp only [mul_zero, smul_eq_mul] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
    have h_ii1 : IntervalIntegrable (fun s ↦ (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om)) volume 0 a := by
      have hD_s : ∀ x : ℤ, IntervalIntegrable (fun s ↦ D' ((N : ℝ) ^ 2 * s) x om) volume 0 a :=
        fun x ↦ by
          have hcomp := (hD_ii om x).comp_mul_left (c := (N : ℝ) ^ 2) eNorm_ne_top eNorm_ne_top
          rwa [zero_div, show τa / (N : ℝ) ^ 2 = a by dsimp only [τa]; field_simp [hN2_pos.ne']]
            at hcomp
      have hsum_ii : IntervalIntegrable
          (∑ x ∈ DiscreteHeat.latticeBox L, fun s ↦ φ ((x : ℝ) / (N : ℝ)) *
            D' ((N : ℝ) ^ 2 * s) x om) volume 0 a :=
        IntervalIntegrable.sum (DiscreteHeat.latticeBox L) fun x _ ↦ (hD_s x).const_mul _
      simpa only [Finset.sum_apply] using (hsum_ii.const_mul (N : ℝ)⁻¹).const_mul ((N : ℝ) ^ 2)
    rw [heq_u]
    have h_norm : |∫ s in (0 : ℝ)..a, (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om)| ≤
        ∫ s in (0 : ℝ)..a, |(N : ℝ) ^ 2 * ((N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om)) (μ := volume) ha.le
    refine h_norm.trans (intervalIntegral.integral_mono_on ha.le h_ii1.abs
      (DiscreteHeat.intervalIntegrable_of_isCadlag
        ((isCadlag_const_mul c_dr (hQ_cad L om)).continuous_comp continuous_abs)
        ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩) fun s hs ↦ ?_)
    have hs_TN : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg hN2_pos.le hs.1, mul_le_mul_of_nonneg_left (hs.2.trans haT) hN2_pos.le⟩
    calc |(N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om)|
        = (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * |∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om| := by
          rw [abs_mul, abs_mul, abs_of_pos hN2_pos, abs_of_pos (inv_pos.mpr hN_pos), mul_assoc]
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            |φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * s) x om| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            (C_φ * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
              (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' ((N : ℝ) ^ 2 * s) x om|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
          rw [abs_mul]
          refine mul_le_mul ?_ (hU.D'_bd om x ((N : ℝ) ^ 2 * s) hs_TN)
            (abs_nonneg _) (by positivity)
          refine (hφ_bd ((x : ℝ) / (N : ℝ))).trans_eq ?_
          rw [abs_div, abs_of_pos hN_pos]; congr 2; ring
      _ = c_dr * weakPairingQBox N β Z' L s om := by
          dsimp only [c_dr, weakPairingQBox]
          have h_eq : ∀ x : ℤ, C_φ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' ((N : ℝ) ^ 2 * s) x om|) =
              (C_φ * C_D * ((N : ℝ) ^ 2)⁻¹) *
                (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * s) x om|) :=
            fun x ↦ by ring
          simp_rw [h_eq]
          rw [← Finset.mul_sum]
          have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp [hNne]
      _ ≤ |c_dr * weakPairingQBox N β Z' L s om| := le_abs_self _
  exact l2_le_of_le_integral_QBox ha haT hβ hMQ (hQ_jm L) (hQ_cad L) (hQ_int L) (hQ_bd L) h_m h_le

end WeakPairingL2

end ProbabilityTheory.MicroscopicLimit
