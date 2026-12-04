/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.DyadicGoodLambda

/-!
# Continuous Muckenhoupt–Wheeden $L^{s'}$ Equivalences and Witnesses

This module lifts the shifted-dyadic Muckenhoupt–Wheeden $L^{s'}$ and $L^{s'(p - 1)}$ bounds of
`DyadicGoodLambda` to the continuous truncated Riesz potential (`rieszPotentialTrunc`) for locally
finite `ν` and the truncated Hedberg–Wolff potential (`TauCeti.truncatedWolffPotential`) for
arbitrary `ν` on `EuclideanSpace ℝ (Fin N)` with uniform constants independent of `R > 0` and `ν`,
alongside reverse bounds, Bochner `.toReal` corollaries, and 3D active witnesses.

## Main declarations

* `TauCeti.PDE.measurable_truncatedWolffPotential`, `TauCeti.PDE.fracMaxTrunc_mono_radius`:
  measurability of `TauCeti.truncatedWolffPotential` (`1 < p`) and radius monotonicity.
* `TauCeti.PDE.rieszPotentialTrunc_lp_le_fracMax`,
  `TauCeti.PDE.truncatedWolffPotential_lq_le_fracMax`: uniform $L^{s'}$ and $L^{s'(p - 1)}$
  bounds by `fracMaxTrunc` (`p < N`, `1 < s'`).
* `TauCeti.PDE.fracMaxTrunc_le_rieszPotentialTrunc`,
  `TauCeti.PDE.fracMaxTrunc_lp_le_rieszPotentialTrunc`,
  `TauCeti.PDE.fracMaxTrunc_rpow_le_truncatedWolffPotential`,
  `TauCeti.PDE.fracMaxTrunc_lp_le_truncatedWolffPotential`: pointwise and $L^{s'}$ reverse bounds.
* `TauCeti.PDE.rieszPotentialTrunc_bochner_lp_le_fracMax`,
  `TauCeti.PDE.truncatedWolffPotential_bochner_lq_le_fracMax`: uniform Bochner `.toReal` bounds.
* `TauCeti.PDE.fracMaxTrunc_restrict_unitBall_euclideanThree_pos_lt_top`,
  `TauCeti.PDE.muckenhouptWheeden_witness_euclideanThree`: active non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Measurability and Radius Monotonicity -/

section ContinuousOperators

private lemma lowerSemicontinuous_measure_ball {N : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {t : ℝ} (ht : 0 < t) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin N) ↦ ν (Metric.ball x t) := fun x c hc ↦ by
  dsimp only at hc ⊢
  have hunion : Metric.ball x t = ⋃ n : ℕ, Metric.ball x (t * (1 - 1 / ((n : ℝ) + 2))) := by
    ext y; simp only [Metric.mem_ball, Set.mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hy⟩ ↦ hy.trans_le ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (t / (t - dist y x))
      have hdiv : 1 / ((n : ℝ) + 2) < (t - dist y x) / t := by
        rw [div_lt_div_iff₀ (by positivity) ht, one_mul, mul_comm]
        exact (div_lt_iff₀ (sub_pos.mpr hy)).mp (by linarith)
      exact ⟨n, by linarith [(mul_lt_mul_of_pos_left hdiv ht).trans_eq (mul_div_cancel₀ _ ht.ne')]⟩
    · have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
  have hmono : Monotone fun n : ℕ ↦ Metric.ball x (t * (1 - 1 / ((n : ℝ) + 2))) := fun m n hmn ↦
    Metric.ball_subset_ball <| by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      nlinarith
  rw [hunion, hmono.measure_iUnion] at hc; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hc
  have hs_lt : t * (1 - 1 / ((n : ℝ) + 2)) < t := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hs_lt)] with y hy
  refine hn.trans_le (measure_mono (Metric.ball_subset_ball' ?_))
  rw [dist_comm]; linarith [Metric.mem_ball.mp hy]

private lemma lowerSemicontinuous_mul_const {α : Type*} [TopologicalSpace α] (c : ℝ≥0∞)
    {f : α → ℝ≥0∞} (hf : LowerSemicontinuous f) : LowerSemicontinuous fun x ↦ f x * c :=
  fun x b hb ↦ by
  dsimp only at hb ⊢
  rcases eq_or_ne c 0 with rfl | hc0; · simp at hb
  rcases eq_or_ne c ∞ with rfl | hctop
  · have hfx : 0 < f x := by_contra fun h0 ↦ by
      rw [not_lt, nonpos_iff_eq_zero] at h0; simp [h0] at hb
    filter_upwards [hf x 0 hfx] with y hy
    simpa [ENNReal.mul_top hy.ne'] using hb.trans_le le_top
  · filter_upwards [hf x (b / c) ((ENNReal.div_lt_iff (.inl hc0) (.inl hctop)).mpr hb)] with y hy
    exact (ENNReal.div_lt_iff (.inl hc0) (.inl hctop)).mp hy

private lemma lowerSemicontinuous_rpow_const {α : Type*} [TopologicalSpace α] {f : α → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {θ : ℝ} (hθ : 0 < θ) :
    LowerSemicontinuous fun x ↦ f x ^ θ := fun x c hc ↦ by
  dsimp only at hc ⊢
  have hlt : c ^ θ⁻¹ < f x := by rwa [← ENNReal.rpow_lt_rpow_iff hθ, ENNReal.rpow_inv_rpow hθ.ne']
  filter_upwards [hf x (c ^ θ⁻¹) hlt] with y hy
  have hy' := (ENNReal.rpow_lt_rpow_iff hθ).mpr hy; rwa [ENNReal.rpow_inv_rpow hθ.ne'] at hy'

/-- Measurability of `TauCeti.truncatedWolffPotential ν α p s R` on `EuclideanSpace ℝ (Fin N)`
for any `1 < p` and arbitrary measure `ν`. -/
theorem measurable_truncatedWolffPotential {N : ℕ} {α p s R : ℝ} (hp : 1 < p)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    Measurable (TauCeti.truncatedWolffPotential ν α p s R) := by
  have hlsc : LowerSemicontinuous (TauCeti.truncatedWolffPotential ν α p s R) := by
    rw [lowerSemicontinuous_iff_le_liminf]; intro x
    have hK_lsc : ∀ r ∈ Set.Ioc (0 : ℝ) R, TauCeti.wolffIntegrand ν α p s x r ≤
        liminf (fun z ↦ TauCeti.wolffIntegrand ν α p s z r) (𝓝 x) := fun r hr ↦
      (by
        simp only [TauCeti.wolffIntegrand_def, div_eq_mul_inv]
        exact lowerSemicontinuous_mul_const _ (lowerSemicontinuous_rpow_const
          (lowerSemicontinuous_mul_const _ (lowerSemicontinuous_measure_ball ν hr.1))
          (div_pos one_pos (sub_pos.mpr hp))) :
        LowerSemicontinuous fun z ↦ TauCeti.wolffIntegrand ν α p s z r).le_liminf x
    calc TauCeti.truncatedWolffPotential ν α p s R x
        = ∫⁻ r in Set.Ioc (0 : ℝ) R, TauCeti.wolffIntegrand ν α p s x r :=
          TauCeti.truncatedWolffPotential_def ν α p s R x
      _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) R,
            liminf (fun z ↦ TauCeti.wolffIntegrand ν α p s z r) (𝓝 x) :=
          setLIntegral_mono' measurableSet_Ioc hK_lsc
      _ ≤ liminf (fun z ↦ ∫⁻ r in Set.Ioc (0 : ℝ) R,
            TauCeti.wolffIntegrand ν α p s z r) (𝓝 x) := by
          refine lintegral_liminf_le fun z ↦ ?_
          change Measurable fun r ↦ TauCeti.wolffIntegrand ν α p s z r
          have hball : Measurable fun r : ℝ ↦ ν (Metric.ball z r) :=
            Monotone.measurable fun _ _ hr ↦ measure_mono (Metric.ball_subset_ball hr)
          simp only [TauCeti.wolffIntegrand_def]
          exact ((hball.mul (by fun_prop)).pow_const _).div (by fun_prop)
      _ = liminf (TauCeti.truncatedWolffPotential ν α p s R) (𝓝 x) := by
          simp_rw [← TauCeti.truncatedWolffPotential_def]
  exact hlsc.measurable

/-- Monotonicity of `fracMaxTrunc p R ν x` in the truncation radius `R`. -/
theorem fracMaxTrunc_mono_radius {N : ℕ} {p R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R₁ ν x ≤ fracMaxTrunc p R₂ ν x := by
  simp only [fracMaxTrunc_def]
  exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t ⟨ht.1, ht.2.trans hR⟩ le_rfl

end ContinuousOperators

/-! ### 2. Continuous Muckenhoupt–Wheeden $L^{s'}$ and $L^{s'(p - 1)}$ Bounds -/

section ContinuousBounds

private lemma rpow_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ s, f i) ^ q ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, f i ^ q := by
  have h1 : ∀ i ∈ s, f i ≤ (∑ j ∈ s, f j ^ q) ^ (1 / q) := fun i hi ↦ by
    calc f i = (f i ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow
            (Finset.single_le_sum (f := fun j ↦ f j ^ q) (fun _ _ ↦ zero_le) hi) (by positivity)
  calc (∑ i ∈ s, f i) ^ q
      ≤ (∑ _i ∈ s, (∑ j ∈ s, f j ^ q) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum h1) hq.le
    _ = ((s.card : ℝ≥0∞) * (∑ j ∈ s, f j ^ q) ^ (1 / q)) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.card : ℝ≥0∞) ^ q * ∑ j ∈ s, f j ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

private lemma sum_lintegral_dyadicFracMax_rpow_le {N : ℕ} [NeZero N] {p s' R : ℝ}
    (hs0 : 0 < s') (ν : Measure (EuclideanSpace ℝ (Fin N)))
    {g : (Fin N → Fin 3) → EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {q C_dyad : ℝ} (hC_pos : 0 ≤ C_dyad)
    (hdyad : ∀ e : Fin N → Fin 3, ∫⁻ x, g e x ^ q ∂volume ≤
      ENNReal.ofReal C_dyad * ∫⁻ x, dyadicFracMax e p (R / Real.sqrt N) ν x ^ s' ∂volume) :
    ∑ e : Fin N → Fin 3, ∫⁻ x, g e x ^ q ∂volume ≤
      ENNReal.ofReal (C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s' * (3 : ℕ) ^ N) *
        ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := by
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hR_mul : Real.sqrt N * (R / Real.sqrt N) ≤ R := by rw [mul_div_cancel₀ _ hNpos.ne']
  have he_bound : ∀ e : Fin N → Fin 3, ∫⁻ x, g e x ^ q ∂volume ≤
      ENNReal.ofReal (C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s') *
        ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := fun e ↦ by
    have hmax : ∫⁻ x, dyadicFracMax e p (R / Real.sqrt N) ν x ^ s' ∂volume ≤
        ENNReal.ofReal (((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s') *
          ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume :=
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
        (dyadicFracMax_le_fracMaxTrunc e hR_mul ν x) hs0.le).trans_eq <| by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
            ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hNpos.le _) hs0.le]
          exact lintegral_const_mul _ ((measurable_fracMaxTrunc p R ν).pow_const _)
    exact (hdyad e).trans ((mul_le_mul_right hmax _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos]))
  calc ∑ e : Fin N → Fin 3, ∫⁻ x, g e x ^ q ∂volume
      ≤ ∑ _e : Fin N → Fin 3, ENNReal.ofReal (C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s') *
          ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := Finset.sum_le_sum fun e _ ↦ he_bound e
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc]
        rw [mul_comm ((3 ^ N : ℕ) : ℝ≥0∞) _, ← ENNReal.ofReal_natCast (3 ^ N),
          ← ENNReal.ofReal_mul
            (mul_nonneg hC_pos (Real.rpow_nonneg (Real.rpow_nonneg hNpos.le _) _))]
        norm_num

private lemma lintegral_add_sum_rpow_le {N : ℕ} {A B q C_sum : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : 0 < q) (hC_sum : 0 ≤ C_sum)
    {u h : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {g : (Fin N → Fin 3) → EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : ∀ e, Measurable (g e)) (hh : Measurable h)
    (hpt : ∀ x, u x ≤ ENNReal.ofReal A * ∑ e, g e x + ENNReal.ofReal B * h x)
    (hsum : ∑ e, ∫⁻ x, g e x ^ q ∂volume ≤ ENNReal.ofReal C_sum * ∫⁻ x, h x ^ q ∂volume) :
    ∫⁻ x, u x ^ q ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (A ^ q * (((3 : ℕ) ^ N : ℝ) ^ q * C_sum) + B ^ q)) *
        ∫⁻ x, h x ^ q ∂volume := by
  let c₁ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ q * ENNReal.ofReal A ^ q * ((3 ^ N : ℕ) : ℝ≥0∞) ^ q
  let c₂ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ q * ENNReal.ofReal B ^ q
  have hpt_q : ∀ x, u x ^ q ≤ c₁ * (∑ e, g e x ^ q) + c₂ * h x ^ q := fun x ↦ by
    have hadd := rpow_finsetSum_le ({0, 1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then ENNReal.ofReal A * ∑ e, g e x else ENNReal.ofReal B * h x) hq
    simp only [Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.sum_singleton, Finset.card_insert_of_notMem
        (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.card_singleton, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hadd
    have hs := rpow_finsetSum_le (Finset.univ : Finset (Fin N → Fin 3)) (fun e ↦ g e x) hq
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hs
    refine (ENNReal.rpow_le_rpow (hpt x) hq.le).trans (hadd.trans ?_)
    calc ((2 : ℕ) : ℝ≥0∞) ^ q *
            ((ENNReal.ofReal A * ∑ e, g e x) ^ q + (ENNReal.ofReal B * h x) ^ q)
        ≤ (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal A ^ q * (((3 ^ N : ℕ) : ℝ≥0∞) ^ q * ∑ e, g e x ^ q) +
            ENNReal.ofReal B ^ q * h x ^ q) := by
          rw [Nat.cast_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ENNReal.mul_rpow_of_nonneg _ _ hq.le]; gcongr
      _ = c₁ * (∑ e, g e x ^ q) + c₂ * h x ^ q := by dsimp only [c₁, c₂]; ring
  calc ∫⁻ x, u x ^ q ∂volume
      ≤ ∫⁻ x, c₁ * (∑ e, g e x ^ q) + c₂ * h x ^ q ∂volume := lintegral_mono hpt_q
    _ = c₁ * ∑ e, ∫⁻ x, g e x ^ q ∂volume + c₂ * ∫⁻ x, h x ^ q ∂volume := by
        rw [lintegral_add_left (by fun_prop),
          lintegral_const_mul c₁ (Finset.measurable_sum _ fun e _ ↦ (hg e).pow_const q),
          lintegral_const_mul c₂ (hh.pow_const q),
          lintegral_finsetSum _ fun e _ ↦ (hg e).pow_const q]
    _ ≤ c₁ * (ENNReal.ofReal C_sum * ∫⁻ x, h x ^ q ∂volume) + c₂ * ∫⁻ x, h x ^ q ∂volume := by
        gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ q * (A ^ q * (((3 : ℕ) ^ N : ℝ) ^ q * C_sum) + B ^ q)) *
          ∫⁻ x, h x ^ q ∂volume := by
        have h2e : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal ((2 : ℝ) ^ q) := by
          rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two]; norm_num
        have h3e : ((3 ^ N : ℕ) : ℝ≥0∞) ^ q = ENNReal.ofReal (((3 : ℕ) ^ N : ℝ) ^ q) := by
          rw [← ENNReal.ofReal_natCast (3 ^ N),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hq.le, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [c₁, c₂]
        rw [h2e, ENNReal.ofReal_rpow_of_nonneg hA hq.le, ENNReal.ofReal_rpow_of_nonneg hB hq.le,
          h3e, ← mul_assoc (ENNReal.ofReal (2 ^ q) * _ * _), ← add_mul]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma fracMaxTrunc_mono_measure {N : ℕ} {p R : ℝ}
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin N))} (hν : ν₁ ≤ ν₂) (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R ν₁ x ≤ fracMaxTrunc p R ν₂ x := by
  simp only [fracMaxTrunc_def]
  exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht (mul_le_mul_right (hν _) _)

private lemma lintegral_monotone_closedBall_le {N : ℕ} {p s' R C : ℝ} (hs0 : 0 < s')
    (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsLocallyFiniteMeasure ν]
    (u : Measure (EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (hmeas : ∀ μ : Measure (EuclideanSpace ℝ (Fin N)), Measurable (u μ))
    (hmono : ∀ {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin N))}, μ₁ ≤ μ₂ → ∀ x, u μ₁ x ≤ u μ₂ x)
    (htend : ∀ x, Tendsto (fun n : ℕ ↦ u (ν.restrict (Metric.closedBall 0 (n : ℝ))) x) atTop
      (𝓝 (u ν x)))
    (hfin : ∀ n : ℕ, ν.restrict (Metric.closedBall 0 (n : ℝ)) Set.univ < ∞ →
      ∫⁻ x, u (ν.restrict (Metric.closedBall 0 (n : ℝ))) x ∂volume ≤
        ENNReal.ofReal C *
          ∫⁻ x, fracMaxTrunc p R (ν.restrict (Metric.closedBall 0 (n : ℝ))) x ^ s' ∂volume) :
    ∫⁻ x, u ν x ∂volume ≤ ENNReal.ofReal C * ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := by
  let νn : ℕ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun n ↦ ν.restrict (Metric.closedBall 0 (n : ℝ))
  have hνn_mono : Monotone νn := fun m n hmn ↦
    Measure.restrict_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) le_rfl
  have hνn_fin : ∀ n, νn n Set.univ < ∞ := fun n ↦ by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (n : ℝ)).measure_lt_top
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
    (fun n ↦ (hmeas (νn n)).aemeasurable)
    (ae_of_all _ fun x _ _ hmn ↦ hmono (hνn_mono hmn) x) (ae_of_all _ htend)
  refine le_of_tendsto' ht fun n ↦ (hfin n (hνn_fin n)).trans ?_
  gcongr with x
  exact fracMaxTrunc_mono_measure Measure.restrict_le_self x

private lemma uniform_dyadic_const {N : ℕ} {p s' q : ℝ}
    {g : (Fin N → Fin 3) → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hgrid : ∀ e : Fin N → Fin 3, ∃ C : ℝ, 0 < C ∧ ∀ {R_cut : ℝ}, 0 < R_cut →
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure ν],
        ∫⁻ x, g e p R_cut ν x ^ q ∂volume ≤
          ENNReal.ofReal C * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume) :
    ∃ C_dyad > 0, ∀ e : Fin N → Fin 3, ∀ {R_cut : ℝ}, 0 < R_cut →
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure ν],
        ∫⁻ x, g e p R_cut ν x ^ q ∂volume ≤
          ENNReal.ofReal C_dyad * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume := by
  classical
  let C_e : (Fin N → Fin 3) → ℝ := fun e ↦ (hgrid e).choose
  have hC_e := fun e ↦ (hgrid e).choose_spec
  refine ⟨∑ e : Fin N → Fin 3, C_e e,
    Finset.sum_pos (fun e _ ↦ (hC_e e).1) Finset.univ_nonempty, fun e R_cut hR ν _ ↦ ?_⟩
  refine ((hC_e e).2 hR ν).trans ?_
  gcongr
  exact Finset.single_le_sum (fun e' _ ↦ (hC_e e').1.le) (Finset.mem_univ e)

/-- Continuous Muckenhoupt–Wheeden $L^{s'}$ inequality: for `N ≥ 1`, `0 < p < N`, and `1 < s'`,
there exists `C > 0` depending only on `N, p, s'` such that for every `0 < R` and every locally
finite measure `ν` on `EuclideanSpace ℝ (Fin N)`, the $L^{s'}$ norm of `rieszPotentialTrunc p R ν`
is bounded by `C` times that of `fracMaxTrunc p R ν`. -/
theorem rieszPotentialTrunc_lp_le_fracMax {N : ℕ} [NeZero N] {p s' : ℝ} (hp : 0 < p)
    (hpN : p < (N : ℝ)) (hs' : 1 < s') :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N)))
      [IsLocallyFiniteMeasure ν],
      ∫⁻ x, rieszPotentialTrunc p R ν x ^ s' ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := by
  obtain ⟨C_dyad, hC_dyad_pos, hdyad_unif⟩ := uniform_dyadic_const
    (g := fun e p R_cut ν x ↦ dyadicRieszPotential e p R_cut ν x) (q := s') (s' := s')
    fun e ↦ dyadicRieszPotential_lp_le_dyadicFracMax e hp hs'
  let C_cont : ℝ := (2 : ℝ) ^ s' * ((8 ^ ((N : ℝ) - p)) ^ s' * (((3 : ℕ) ^ N : ℝ) ^ s' *
    (C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s' * (3 : ℕ) ^ N)) +
    (1 + (8 * Real.sqrt N) ^ ((N : ℝ) - p)) ^ s')
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  refine ⟨C_cont, by positivity, fun {R} hR ν _ ↦ ?_⟩
  refine lintegral_monotone_closedBall_le hs0 ν (fun μ x ↦ rieszPotentialTrunc p R μ x ^ s')
    (fun μ ↦ (measurable_rieszPotentialTrunc p R μ).pow_const s')
    (fun hμ x ↦ ENNReal.rpow_le_rpow (by
      rw [rieszPotentialTrunc_def, rieszPotentialTrunc_def]
      exact lintegral_mono' (Measure.restrict_mono_measure hμ _) le_rfl) hs0.le)
    (fun x ↦ ((ENNReal.continuous_rpow_const (y := s')).tendsto _).comp <| by
      simp only [rieszPotentialTrunc_def]
      simp_rw [Measure.restrict_comm measurableSet_ball,
        ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n ↦ (((continuous_const.sub continuous_id).eNorm.measurable).pow_const _).indicator
          measurableSet_closedBall |>.aemeasurable)
        (ae_of_all _ fun y _ _ hmn ↦ indicator_le_indicator_of_subset
          (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (fun _ ↦ zero_le) y)
        (ae_of_all _ fun y ↦ ?_)
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖y‖
      exact tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ indicator_of_mem
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hn₀.trans (Nat.cast_le.mpr hn)) _)
    (fun n hn ↦ ?_)
  set νn := ν.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) n)
  have : IsFiniteMeasure νn := ⟨hn⟩
  exact lintegral_add_sum_rpow_le (Real.rpow_nonneg (by norm_num) _) (by positivity) hs0
    (mul_nonneg (mul_nonneg hC_dyad_pos.le (by positivity)) (by positivity))
    (fun e ↦ measurable_dyadicRieszPotential e p (R / Real.sqrt N) νn)
    (measurable_fracMaxTrunc p R νn)
    (rieszPotentialTrunc_le_sum_dyadicRieszPotential_add_fracMaxTrunc hpN hR νn)
    (sum_lintegral_dyadicFracMax_rpow_le (N := N) (p := p) (s' := s') hs0 νn
      hC_dyad_pos.le fun e ↦ hdyad_unif e (div_pos hR hNpos) νn)

/-- Continuous Muckenhoupt–Wheeden $L^{s' (p - 1)}$ inequality for the $R$-truncated Hedberg–Wolff
potential: for `N ≥ 1`, `1 < p < N`, and `1 < s'`, there exists `C > 0` depending only on
`N, p, s'` such that for every `0 < R` and every measure `ν` on `EuclideanSpace ℝ (Fin N)`, the
$L^{s' (p - 1)}$ norm of `TauCeti.truncatedWolffPotential ν 1 p N R` is bounded by `C` times the
$L^{s'}$ norm of `fracMaxTrunc p R ν`. -/
theorem truncatedWolffPotential_lq_le_fracMax {N : ℕ} [NeZero N] {p s' : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hs' : 1 < s') :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
      ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x ^ (s' * (p - 1)) ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume := by
  classical
  let hgrid := fun e : Fin N → Fin 3 ↦ dyadicWolffGridPotential_lq_le_dyadicFracMax e hp hs'
  let C_e : (Fin N → Fin 3) → ℝ := fun e ↦ (hgrid e).choose
  have hC_e := fun e ↦ (hgrid e).choose_spec
  let C_dyad : ℝ := ∑ e : Fin N → Fin 3, C_e e
  have hC_dyad_pos : 0 < C_dyad :=
    Finset.sum_pos (fun e _ ↦ (hC_e e).1) Finset.univ_nonempty
  have hdyad_unif : ∀ e : Fin N → Fin 3, ∀ {R_cut : ℝ}, 0 < R_cut →
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
        ∫⁻ x, dyadicWolffGridPotential e p R_cut ν x ^ (s' * (p - 1)) ∂volume ≤
          ENNReal.ofReal C_dyad * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume :=
    fun e _ hR_cut ν ↦ ((hC_e e).2 hR_cut ν).trans <|
      mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (fun e' _ ↦ (hC_e e').1.le) (Finset.mem_univ e))) le_rfl
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hq0 : 0 < s' * (p - 1) := mul_pos hs0 hp1
  have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ N by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
  have hNpos : (0 : ℝ) < Real.sqrt N := by linarith
  have hlog8 : 0 < Real.log (8 * Real.sqrt N) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let q : ℝ := s' * (p - 1)
  let C_cont : ℝ := (2 : ℝ) ^ q *
    ((Real.log 2 * (8 ^ ((N : ℝ) - p)) ^ (1 / (p - 1))) ^ q * (((3 : ℕ) ^ N : ℝ) ^ q *
      (C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s' * (3 : ℕ) ^ N)) +
      (Real.log (8 * Real.sqrt N)) ^ q)
  refine ⟨C_cont, by positivity, fun {R} hR ν ↦ ?_⟩
  have hsum := sum_lintegral_dyadicFracMax_rpow_le (N := N) (p := p) (s' := s') hs0 ν
    hC_dyad_pos.le fun e ↦ hdyad_unif e (div_pos hR hNpos) ν
  have hpow_eq : (fun x ↦ (fracMaxTrunc p R ν x ^ (1 / (p - 1))) ^ (s' * (p - 1))) =
      fun x ↦ fracMaxTrunc p R ν x ^ s' := by
    ext x; rw [← ENNReal.rpow_mul, one_div, inv_mul_eq_div, mul_comm s' (p - 1),
      mul_div_cancel_left₀ s' hp1.ne']
  have hfin_n := lintegral_add_sum_rpow_le
    (mul_nonneg (Real.log_nonneg one_le_two) (Real.rpow_nonneg (by positivity) _))
    (Real.log_nonneg (by linarith)) hq0
    (mul_nonneg (mul_nonneg hC_dyad_pos.le (by positivity)) (by positivity))
    (fun e ↦ measurable_dyadicWolffGridPotential e p (R / Real.sqrt N) ν)
    ((measurable_fracMaxTrunc p R ν).pow_const _)
    (truncatedWolffPotential_le_sum_dyadicWolffGridPotential_add_fracMaxTrunc hp hpN hR ν)
    (C_sum := C_dyad * ((Real.sqrt N) ^ ((N : ℝ) - p)) ^ s' * (3 : ℕ) ^ N)
    (by rwa [hpow_eq])
  rwa [hpow_eq] at hfin_n

end ContinuousBounds

/-! ### 3. Reverse Bounds and Bochner `.toReal` Corollaries -/

section ReverseAndBochner

/-- Pointwise reverse inequality: `fracMaxTrunc p R ν x ≤ rieszPotentialTrunc p R ν x` whenever
`p ≤ N`. -/
theorem fracMaxTrunc_le_rieszPotentialTrunc {N : ℕ} {p R : ℝ} (hpN : p ≤ (N : ℝ))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R ν x ≤ rieszPotentialTrunc p R ν x := by
  by_cases hR : R ≤ 0; · simp [hR]
  rw [fracMaxTrunc_def]; refine iSup₂_le fun t ht ↦ ?_
  have hpt : ∀ y ∈ Metric.ball x t,
      ENNReal.ofReal (t ^ (p - (N : ℝ))) ≤ ‖x - y‖ₑ ^ (p - (N : ℝ)) := fun y hy ↦ by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
    · rw [dist_eq_zero.mp h0.symm, sub_self, eNorm_zero]
      rcases hpN.eq_or_lt with rfl | hlt
      · simp
      · rw [ENNReal.zero_rpow_of_neg (sub_neg.mpr hlt)]; exact le_top
    · rw [← eDist_eq_eNorm_sub, edist_dist, ENNReal.ofReal_rpow_of_pos hpos]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos
        (by rw [dist_comm]; exact (Metric.mem_ball.mp hy).le) (sub_nonpos.mpr hpN))
  calc ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)
      = ∫⁻ _y in Metric.ball x t, ENNReal.ofReal (t ^ (p - (N : ℝ))) ∂ν :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Metric.ball x t, ‖x - y‖ₑ ^ (p - (N : ℝ)) ∂ν :=
        setLIntegral_mono' measurableSet_ball hpt
    _ ≤ rieszPotentialTrunc p R ν x := by
        rw [rieszPotentialTrunc_def]; exact lintegral_mono_set (Metric.ball_subset_ball ht.2)

/-- $L^{s'}$ reverse inequality: `∫⁻ fracMaxTrunc p R ν ^ s' ≤ ∫⁻ rieszPotentialTrunc p R ν ^ s'`
whenever `p ≤ N` and `0 ≤ s'`. -/
theorem fracMaxTrunc_lp_le_rieszPotentialTrunc {N : ℕ} {p s' R : ℝ} (hpN : p ≤ (N : ℝ))
    (hs' : 0 ≤ s') (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume ≤ ∫⁻ x, rieszPotentialTrunc p R ν x ^ s' ∂volume :=
  lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (fracMaxTrunc_le_rieszPotentialTrunc hpN ν x) hs'

/-- Pointwise reverse inequality: `(fracMaxTrunc p (R / 2) ν x) ^ (1 / (p - 1))` is bounded by a
constant times `TauCeti.truncatedWolffPotential ν 1 p N R x` whenever `1 < p` and `p ≤ N`. -/
theorem fracMaxTrunc_rpow_le_truncatedWolffPotential {N : ℕ} {p R : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p (R / 2) ν x ^ (1 / (p - 1)) ≤
      ENNReal.ofReal ((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) *
        TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hR : R ≤ 0
  · simp [show R / 2 ≤ 0 by linarith, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp1)]
  rw [one_div, ENNReal.rpow_inv_le_iff hp1, fracMaxTrunc_def]; refine iSup₂_le fun t ht ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp1, ← one_div]; have ht0 : 0 < t := ht.1
  have hpt : ∀ r ∈ Set.Ioc t (2 * t),
      (ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * (ENNReal.ofReal r)⁻¹ ≤
        TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r := fun r hr ↦ by
    rw [TauCeti.wolffIntegrand_def, div_eq_mul_inv, one_mul]; refine mul_le_mul_left ?_ _
    have h2pow : ((2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) =
        ((2 : ℝ) ^ (p - (N : ℝ))) ^ (1 / (p - 1)) := by
      rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [h2pow, ← ENNReal.ofReal_rpow_of_pos (x := (2 : ℝ) ^ (p - (N : ℝ))) (by positivity), one_div,
      ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp1.le)]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hp1.le)
    rw [mul_comm (ENNReal.ofReal (t ^ (p - (N : ℝ)))), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    refine mul_le_mul' (measure_mono (Metric.ball_subset_ball hr.1.le))
      (ENNReal.ofReal_le_ofReal ?_)
    calc t ^ (p - (N : ℝ)) * (2 : ℝ) ^ (p - (N : ℝ)) = (2 * t) ^ (p - (N : ℝ)) := by
          rw [mul_comm (t ^ _), ← Real.mul_rpow zero_le_two ht0.le]
      _ ≤ r ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (ht0.trans hr.1) hr.2 (sub_nonpos.mpr hpN)
      _ = r ^ (1 * p - (N : ℝ)) := by simp
  have hlog : ∫⁻ r in Set.Ioc t (2 * t), (ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (Real.log 2) := by
    have hle : t ≤ 2 * t := by linarith
    have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc t (2 * t)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp <|
        intervalIntegral.intervalIntegrable_inv
          (fun r hr ↦ (ht0.trans_le ((uIcc_of_le hle ▸ hr).1)).ne') continuousOn_id
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc t (2 * t))] fun r : ℝ ↦ r⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
        inv_nonneg.2 (ht0.trans hr.1).le
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (fun r hr ↦ (ENNReal.ofReal_inv_of_pos (ht0.trans hr.1)).symm),
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hle,
      integral_inv_of_pos ht0 (by positivity), mul_div_cancel_right₀ _ ht0.ne']
  have hmul_le : (ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1)) *
      ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) ≤
      TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x := by
    calc (ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1)) *
          ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))
        = ((ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))) *
            ∫⁻ r in Set.Ioc t (2 * t), (ENNReal.ofReal r)⁻¹ := by
          rw [hlog, ENNReal.ofReal_mul (Real.log_nonneg one_le_two),
            mul_comm (ENNReal.ofReal (Real.log 2)), mul_assoc]
      _ = ∫⁻ r in Set.Ioc t (2 * t), ((ENNReal.ofReal (t ^ (p - (N : ℝ))) *
            ν (Metric.ball x t)) ^ (1 / (p - 1)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))) * (ENNReal.ofReal r)⁻¹ :=
          (lintegral_const_mul _ (by fun_prop)).symm
      _ ≤ ∫⁻ r in Set.Ioc t (2 * t), TauCeti.wolffIntegrand ν 1 p (N : ℝ) x r :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x := by
          rw [TauCeti.truncatedWolffPotential_def]
          exact lintegral_mono_set (Set.Ioc_subset_Ioc ht0.le (by linarith [ht.2]))
  have hinv_eq : ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
      ENNReal.ofReal ((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) = 1 := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.log_nonneg one_le_two) (by positivity)),
      show Real.log 2 * (2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)) *
        ((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) =
        (Real.log 2 * (Real.log 2)⁻¹) *
          ((2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)) * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) by ring,
      mul_inv_cancel₀ (Real.log_pos one_lt_two).ne', ← Real.rpow_add two_pos,
      show (p - (N : ℝ)) / (p - 1) + ((N : ℝ) - p) / (p - 1) = 0 by ring,
      Real.rpow_zero, mul_one, ENNReal.ofReal_one]
  calc (ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1))
      = ((ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)) ^ (1 / (p - 1)) *
          ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))) *
          ENNReal.ofReal ((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) := by
        rw [mul_assoc, hinv_eq, mul_one]
    _ ≤ TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x *
          ENNReal.ofReal ((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) :=
        mul_le_mul_left hmul_le _
    _ = _ := mul_comm _ _

/-- $L^{s'}$ reverse inequality: `∫⁻ fracMaxTrunc p (R / 2) ν ^ s'` is bounded by a constant
times `∫⁻ TauCeti.truncatedWolffPotential ν 1 p N R ^ (s' * (p - 1))` whenever `1 < p`, `p ≤ N`,
and `0 ≤ s'`. -/
theorem fracMaxTrunc_lp_le_truncatedWolffPotential {N : ℕ} {p s' R : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hs' : 0 ≤ s') (ν : Measure (EuclideanSpace ℝ (Fin N))) :
    ∫⁻ x, fracMaxTrunc p (R / 2) ν x ^ s' ∂volume ≤
      ENNReal.ofReal
          (((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) ^ (s' * (p - 1))) *
        ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x ^ (s' * (p - 1)) ∂volume := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 ≤ s' * (p - 1) := mul_nonneg hs' hp1.le
  have hpt : ∀ x, fracMaxTrunc p (R / 2) ν x ^ s' ≤
      ENNReal.ofReal (((Real.log 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) ^ (s' * (p - 1))) *
        TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x ^ (s' * (p - 1)) := fun x ↦ by
    have h1 := ENNReal.rpow_le_rpow
      (fracMaxTrunc_rpow_le_truncatedWolffPotential (R := R) hp hpN ν x) hq0
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_eq_div,
      show s' * (p - 1) / (p - 1) = s' by field_simp [hp1.ne'],
      ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (Real.log_nonneg one_le_two)) (by positivity)) hq0] at h1
  exact (lintegral_mono hpt).trans_eq
    (lintegral_const_mul _ ((measurable_truncatedWolffPotential hp ν).pow_const _))

private lemma bochner_rpow_of_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ≥0∞} (hu : Measurable u) {q : ℝ} (hq : 0 < q) (hlt : ∫⁻ x, u x ^ q ∂μ < ∞) :
    Integrable (fun x ↦ (u x).toReal ^ q) μ ∧ (∀ᵐ x ∂μ, u x < ∞) ∧
      ∫ x, (u x).toReal ^ q ∂μ = (∫⁻ x, u x ^ q ∂μ).toReal := by
  have hae_u : ∀ᵐ x ∂μ, u x < ∞ := by
    filter_upwards [ae_lt_top (hu.pow_const q) hlt.ne] with x hx
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hq] at hx; exact hx.false
  have hofReal : (fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)) =ᵐ[μ] fun x ↦ u x ^ q := by
    filter_upwards [hae_u] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le, ENNReal.ofReal_toReal hx.ne]
  have hlint_eq := lintegral_congr_ae hofReal
  have hm : AEStronglyMeasurable (fun x ↦ (u x).toReal ^ q) μ :=
    (hu.ennreal_toReal.pow_const q).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun x ↦ (u x).toReal ^ q :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm hnn).mp (hlint_eq ▸ hlt.ne), hae_u,
    by rw [← hlint_eq, integral_eq_lintegral_of_nonneg_ae hnn hm]⟩

private lemma bochner_rpow_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) {qu qv C : ℝ} (hqu : 0 < qu)
    (hqv : 0 < qv) (hC : 0 < C) (hrhs : ∫⁻ x, v x ^ qv ∂μ < ∞)
    (hle : ∫⁻ x, u x ^ qu ∂μ ≤ ENNReal.ofReal C * ∫⁻ x, v x ^ qv ∂μ) :
    Integrable (fun x ↦ (u x).toReal ^ qu) μ ∧ Integrable (fun x ↦ (v x).toReal ^ qv) μ ∧
      (∀ᵐ x ∂μ, u x < ∞ ∧ v x < ∞) ∧
      ∫ x, (u x).toReal ^ qu ∂μ ≤ C * ∫ x, (v x).toReal ^ qv ∂μ := by
  obtain ⟨hint_l, hae_l, hboch_l⟩ := bochner_rpow_of_lintegral_lt_top hu hqu
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs))
  obtain ⟨hint_r, hae_r, hboch_r⟩ := bochner_rpow_of_lintegral_lt_top hv hqv hrhs
  refine ⟨hint_l, hint_r, hae_l.and hae_r, ?_⟩
  rw [hboch_l, hboch_r]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrhs.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at htoReal

/-- Bochner `.toReal` $L^{s'}$ inequality for `rieszPotentialTrunc`: for `N ≥ 1`, `0 < p < N`, and
`1 < s'`, there exists `C > 0` depending only on `N, p, s'` such that whenever `0 < R`, `ν` is
locally finite, and `fracMaxTrunc p R ν` lies in $L^{s'}(dx)$, both
`(rieszPotentialTrunc p R ν).toReal ^ s'` and `(fracMaxTrunc p R ν).toReal ^ s'` are Lebesgue
integrable, both potentials are a.e. finite, and the Bochner $L^{s'}$ inequality holds with
constant `C`. -/
theorem rieszPotentialTrunc_bochner_lp_le_fracMax {N : ℕ} [NeZero N] {p s' : ℝ} (hp : 0 < p)
    (hpN : p < (N : ℝ)) (hs' : 1 < s') :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N)))
      [IsLocallyFiniteMeasure ν],
      ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume < ∞ →
      Integrable (fun x ↦ (rieszPotentialTrunc p R ν x).toReal ^ s') volume ∧
      Integrable (fun x ↦ (fracMaxTrunc p R ν x).toReal ^ s') volume ∧
      (∀ᵐ x ∂volume, rieszPotentialTrunc p R ν x < ∞ ∧ fracMaxTrunc p R ν x < ∞) ∧
      ∫ x, (rieszPotentialTrunc p R ν x).toReal ^ s' ∂volume ≤
        C * ∫ x, (fracMaxTrunc p R ν x).toReal ^ s' ∂volume :=
  let ⟨C, hC0, hle⟩ := rieszPotentialTrunc_lp_le_fracMax hp hpN hs'
  ⟨C, hC0, fun {R} hR ν _ hrhs ↦ bochner_rpow_le_of_lintegral_le
    (measurable_rieszPotentialTrunc p R ν) (measurable_fracMaxTrunc p R ν)
    (zero_lt_one.trans hs') (zero_lt_one.trans hs') hC0 hrhs (hle hR ν)⟩

/-- Bochner `.toReal` $L^{s' (p - 1)}$ inequality for `TauCeti.truncatedWolffPotential`: for
`N ≥ 1`, `1 < p < N`, and `1 < s'`, there exists `C > 0` depending only on `N, p, s'` such that
whenever `0 < R`, `ν` is a measure on `EuclideanSpace ℝ (Fin N)`, and `fracMaxTrunc p R ν` lies
in $L^{s'}(dx)$, both `(truncatedWolffPotential ...).toReal ^ (s' * (p - 1))` and
`(fracMaxTrunc p R ν).toReal ^ s'` are Lebesgue integrable, both potentials are a.e. finite, and
the Bochner inequality holds with constant `C`. -/
theorem truncatedWolffPotential_bochner_lq_le_fracMax {N : ℕ} [NeZero N] {p s' : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hs' : 1 < s') :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
      ∫⁻ x, fracMaxTrunc p R ν x ^ s' ∂volume < ∞ →
      Integrable (fun x ↦ (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x).toReal ^
        (s' * (p - 1))) volume ∧
      Integrable (fun x ↦ (fracMaxTrunc p R ν x).toReal ^ s') volume ∧
      (∀ᵐ x ∂volume, TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x < ∞ ∧
        fracMaxTrunc p R ν x < ∞) ∧
      ∫ x, (TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) R x).toReal ^ (s' * (p - 1)) ∂volume ≤
        C * ∫ x, (fracMaxTrunc p R ν x).toReal ^ s' ∂volume :=
  let ⟨C, hC0, hle⟩ := truncatedWolffPotential_lq_le_fracMax hp hpN hs'
  ⟨C, hC0, fun {R} hR ν hrhs ↦ bochner_rpow_le_of_lintegral_le
    (measurable_truncatedWolffPotential hp ν) (measurable_fracMaxTrunc p R ν)
    (mul_pos (zero_lt_one.trans hs') (sub_pos.mpr hp)) (zero_lt_one.trans hs') hC0 hrhs (hle hR ν)⟩

end ReverseAndBochner

/-! ### 4. Active Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: for `ν = volume|_{B(0, 1)}` at `p = 2`,
`s' = 2`, and any `R ∈ (0, 1]`, the $L^2$ integral of `fracMaxTrunc 2 R ν` is strictly positive
and finite. -/
theorem fracMaxTrunc_restrict_unitBall_euclideanThree_pos_lt_top {R : ℝ} (hR0 : 0 < R)
    (hR1 : R ≤ 1) :
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    0 < ∫⁻ x, fracMaxTrunc 2 R ν x ^ (2 : ℝ) ∂volume ∧
      ∫⁻ x, fracMaxTrunc 2 R ν x ^ (2 : ℝ) ∂volume < ∞ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ν : Measure E3 := volume.restrict (Metric.ball (0 : E3) 1)
  have hω1_top : (volume : Measure E3) (Metric.ball 0 1) < ∞ := measure_ball_lt_top
  have hpos : 0 < ∫⁻ x, fracMaxTrunc 2 R ν x ^ (2 : ℝ) ∂volume := by
    let r₀ : ℝ := R / 2
    let c₀ : ℝ≥0∞ := ENNReal.ofReal (r₀ ^ ((2 : ℝ) - 3)) * (volume : Measure E3) (Metric.ball 0 r₀)
    have hc₀_pos : 0 < c₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (measure_ball_pos volume 0 (by positivity)).ne'
    have hc₀_top : c₀ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hpt : ∀ x ∈ Metric.ball (0 : E3) (1 / 2), c₀ ≤ fracMaxTrunc 2 R ν x := fun x hx ↦ by
      have hsub : Metric.ball x r₀ ⊆ Metric.ball (0 : E3) 1 := fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢; rw [Metric.mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ < r₀ + 1 / 2 := add_lt_add hy hx
          _ ≤ 1 := by simp only [r₀]; linarith
      rw [fracMaxTrunc_def]
      refine le_iSup₂_of_le r₀ ⟨by positivity, half_le_self hR0.le⟩ ?_
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub,
        Measure.addHaar_ball_center volume x r₀]; simp [c₀]
    calc 0 < c₀ ^ (2 : ℝ) * (volume : Measure E3) (Metric.ball 0 (1 / 2)) :=
          ENNReal.mul_pos (ENNReal.rpow_pos hc₀_pos hc₀_top).ne'
            (measure_ball_pos volume 0 (by norm_num)).ne'
      _ = ∫⁻ _x in Metric.ball (0 : E3) (1 / 2), c₀ ^ (2 : ℝ) ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Metric.ball (0 : E3) (1 / 2), fracMaxTrunc 2 R ν x ^ (2 : ℝ) ∂volume :=
          setLIntegral_mono' measurableSet_ball
            fun x hx ↦ ENNReal.rpow_le_rpow (hpt x hx) zero_le_two
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hfin : ∫⁻ x, fracMaxTrunc 2 R ν x ^ (2 : ℝ) ∂volume < ∞ := by
    have hvan : ∀ x ∉ Metric.ball (0 : E3) 2, fracMaxTrunc 2 R ν x = 0 := fun x hx ↦ by
      rw [fracMaxTrunc_def]; refine le_antisymm (iSup₂_le fun t ht ↦ ?_) zero_le
      have hdisj : Disjoint (Metric.ball x t) (Metric.ball (0 : E3) 1) :=
        Set.disjoint_left.mpr fun y hyx hy0 ↦ hx <| by
          rw [Metric.mem_ball] at hyx hy0 ⊢
          calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle _ _ _
            _ < t + 1 := add_lt_add (by rwa [dist_comm]) hy0
            _ ≤ 2 := by linarith [ht.2]
      rw [Measure.restrict_apply measurableSet_ball, hdisj.inter_eq, measure_empty, mul_zero]
    have hpt_le : ∀ x, fracMaxTrunc 2 R ν x ≤ (volume : Measure E3) (Metric.ball 0 1) := fun x ↦ by
      rw [fracMaxTrunc_def]; refine iSup₂_le fun t ht ↦ ?_
      have hball_t : (volume : Measure E3) (Metric.ball x t) =
          ENNReal.ofReal (t ^ 3) * (volume : Measure E3) (Metric.ball 0 1) := by
        rw [Measure.addHaar_ball volume x ht.1.le, finrank_euclideanSpace_fin]
      calc ENNReal.ofReal (t ^ ((2 : ℝ) - 3)) * ν (Metric.ball x t)
          ≤ ENNReal.ofReal (t ^ ((2 : ℝ) - 3)) * (volume : Measure E3) (Metric.ball x t) :=
            mul_le_mul_right (Measure.restrict_apply_le _ _) _
        _ = ENNReal.ofReal (t ^ (2 : ℝ)) * (volume : Measure E3) (Metric.ball 0 1) := by
            rw [hball_t, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
              ← Real.rpow_natCast t 3, ← Real.rpow_add ht.1]; congr 3; ring
        _ ≤ 1 * (volume : Measure E3) (Metric.ball 0 1) := by
            gcongr; rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one ht.1.le (ht.2.trans hR1) zero_le_two)
        _ = _ := one_mul _
    rw [← lintegral_add_compl _ measurableSet_ball, setLIntegral_congr_fun measurableSet_ball.compl
        (fun x hx ↦ by rw [hvan x hx, ENNReal.zero_rpow_of_pos zero_lt_two]),
      lintegral_zero, add_zero]
    exact ((setLIntegral_mono' measurableSet_ball fun x _ ↦
        ENNReal.rpow_le_rpow (hpt_le x) zero_le_two).trans_eq (setLIntegral_const _ _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hω1_top.ne).lt_top
        measure_ball_lt_top)
  exact ⟨hpos, hfin⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` at `p = 2`, `s' = 2`, `R = 1` for
`ν = volume|_{B(0, 1)}`: all three $L^2$ extended integrals and Bochner `.toReal` integrals of
`fracMaxTrunc 2 1 ν`, `rieszPotentialTrunc 2 1 ν`, and `TauCeti.truncatedWolffPotential ν 1 2 3 1`
are strictly positive and finite. -/
theorem muckenhouptWheeden_witness_euclideanThree :
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    0 < ∫⁻ x, fracMaxTrunc 2 1 ν x ^ (2 : ℝ) ∂volume ∧
      ∫⁻ x, fracMaxTrunc 2 1 ν x ^ (2 : ℝ) ∂volume < ∞ ∧
    0 < ∫⁻ x, rieszPotentialTrunc 2 1 ν x ^ (2 : ℝ) ∂volume ∧
      ∫⁻ x, rieszPotentialTrunc 2 1 ν x ^ (2 : ℝ) ∂volume < ∞ ∧
    0 < ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 2 3 1 x ^ (2 * (2 - 1 : ℝ)) ∂volume ∧
      ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 2 3 1 x ^ (2 * (2 - 1 : ℝ)) ∂volume < ∞ ∧
    0 < ∫ x, (fracMaxTrunc 2 1 ν x).toReal ^ (2 : ℝ) ∂volume ∧
    0 < ∫ x, (rieszPotentialTrunc 2 1 ν x).toReal ^ (2 : ℝ) ∂volume ∧
    0 < ∫ x,
      (TauCeti.truncatedWolffPotential ν 1 2 3 1 x).toReal ^ (2 * (2 - 1 : ℝ)) ∂volume := by
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨hf_pos, hf_fin⟩ := fracMaxTrunc_restrict_unitBall_euclideanThree_pos_lt_top one_pos le_rfl
  obtain ⟨hf2_pos, _⟩ := fracMaxTrunc_restrict_unitBall_euclideanThree_pos_lt_top
    (R := 1 / 2) (by norm_num) (by norm_num)
  have hr_pos : 0 < ∫⁻ x, rieszPotentialTrunc 2 1 ν x ^ (2 : ℝ) ∂volume :=
    hf_pos.trans_le (fracMaxTrunc_lp_le_rieszPotentialTrunc (by norm_num) zero_le_two ν)
  obtain ⟨_, _, hCr⟩ := rieszPotentialTrunc_lp_le_fracMax (N := 3) (p := 2) (s' := 2)
    (by norm_num) (by norm_num) one_lt_two
  have hr_fin : ∫⁻ x, rieszPotentialTrunc 2 1 ν x ^ (2 : ℝ) ∂volume < ∞ :=
    (hCr one_pos ν).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)
  have hw_le := fracMaxTrunc_lp_le_truncatedWolffPotential (N := 3) (p := 2) (s' := 2) (R := 1)
    one_lt_two (by norm_num) zero_le_two ν
  have hw_pos :
      0 < ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 2 3 1 x ^ (2 * (2 - 1 : ℝ)) ∂volume := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    simp only [Nat.cast_ofNat] at hw_le; rw [h0, mul_zero] at hw_le
    exact (hf2_pos.trans_le hw_le).false
  obtain ⟨_, _, hCw⟩ := truncatedWolffPotential_lq_le_fracMax (N := 3) (p := 2) (s' := 2)
    one_lt_two (by norm_num) one_lt_two
  have hw_fin :
      ∫⁻ x, TauCeti.truncatedWolffPotential ν 1 2 3 1 x ^ (2 * (2 - 1 : ℝ)) ∂volume < ∞ := by
    simpa only [Nat.cast_ofNat] using
      (hCw one_pos ν).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)
  have hbf := (bochner_rpow_of_lintegral_lt_top
    (measurable_fracMaxTrunc 2 1 ν) zero_lt_two hf_fin).2.2
  have hbr := (bochner_rpow_of_lintegral_lt_top
    (measurable_rieszPotentialTrunc 2 1 ν) zero_lt_two hr_fin).2.2
  have hbw := (bochner_rpow_of_lintegral_lt_top
    (measurable_truncatedWolffPotential (N := 3) one_lt_two ν) (by norm_num) hw_fin).2.2
  exact ⟨hf_pos, hf_fin, hr_pos, hr_fin, hw_pos, hw_fin,
    hbf ▸ ENNReal.toReal_pos hf_pos.ne' hf_fin.ne,
    hbr ▸ ENNReal.toReal_pos hr_pos.ne' hr_fin.ne,
    hbw ▸ ENNReal.toReal_pos hw_pos.ne' hw_fin.ne⟩

end Witnesses

end TauCeti.PDE
