/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue
public import PaperLib.Topology.MetricSpace.ThompsonCone
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Tactic.Positivity

/-!
# Positive Concave Interference Mappings and Geometric Convergence

Foundational geometric convergence theory for positive concave mappings on finite-dimensional
nonnegative orthants `OrthantMonotone.nonnegOrthant ι`, building on
`Optimization.IsPositiveConcave`
(`PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue`),
`Optimization.IsStandardInterference`
(`PaperLib.Optimization.MonotoneOperator.StandardInterference`), and `Metric.thompsonDist`
(`PaperLib.Topology.MetricSpace.ThompsonCone`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Optimization.thompsonRatio`: the symmetric projective Thompson ratio
  $\mu(x, y) = \max_i \max(x_i / y_i, y_i / x_i)$ for vectors $x, y : \iota \to \mathbb{R}$.

## Main results

* `Optimization.thompsonRatio_def` and `Optimization.thompsonRatio_eq_exp_thompsonDist`: on the
  open positive orthant `Metric.PosOrthant ι`,
  `thompsonRatio x y = Real.exp (Metric.thompsonDist x y)`.
* `Optimization.IsPositiveConcave.thompsonRatio_apply_le`: for a positive concave mapping `D`
  admitting a fixed point `qStar`, the projective ratio `thompsonRatio (D q) qStar - 1` contracts
  by `1 - δ` with `δ = Finset.univ.inf' _ (fun i ↦ D 0 i / qStar i) ∈ (0, 1]`.
* `Optimization.IsPositiveConcave.exists_geom_rate_iterate_tendsto`: explicit geometric rate
  `r ∈ [0, 1)` and constant `C ≥ 0` bounding `‖D^[t] q₀ - qStar‖ ≤ C * r ^ t` for all `t : ℕ`
  and strictly positive `q₀`, yielding norm convergence `D^[t] q₀ → qStar`.
* `Optimization.exists_positiveConcave_witness_fin2` and
  `Optimization.exists_not_geom_rate_of_zero_noise_fin2`: two-dimensional affine witness attaining
  geometric rate `1 / 2` and sharpness example showing convergence fails without positivity.

## References

* T. Piotrowski and R. L. G. Cavalcante, *The fixed point iteration of positive concave mappings
  converges geometrically if a fixed point exists*, IEEE Transactions on Signal Processing **70**
  (2022), 4697–4710.
* U. Krause and R. D. Nussbaum, *A limit set trichotomy for self-mappings of normal cones in Banach
  spaces*, Nonlinear Analysis (1993), `doi:10.1016/0362-546x(93)90074-3`.
* E. Zeidler, *Nonlinear Functional Analysis and Its Applications, II/A: Linear Monotone Operators*,
  Springer-Verlag, New York, 1989.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.

## Tags

positive concave mapping, standard interference function, Thompson metric, projective ratio,
geometric convergence
-/

public section

open Filter

namespace Optimization

private lemma convex_nonnegOrthant (ι : Type*) :
    Convex ℝ (OrthantMonotone.nonnegOrthant ι) :=
  OrthantMonotone.nonnegOrthant_eq_univ_pi ι ▸ convex_pi fun _ _ ↦ convex_Ici 0

section ThompsonRatio

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Symmetric projective Thompson ratio `max_i max(x i / y i, y i / x i)` for vectors in
`ι → ℝ`. -/
@[expose]
noncomputable def thompsonRatio (x y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (x i / y i) (y i / x i))

/-- Definitional equation for `Optimization.thompsonRatio`. -/
theorem thompsonRatio_def (x y : ι → ℝ) :
    thompsonRatio x y =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (x i / y i) (y i / x i)) :=
  rfl

/-- On `Metric.PosOrthant ι`, `Optimization.thompsonRatio x y` equals
`Real.exp (Metric.thompsonDist x y)`. -/
theorem thompsonRatio_eq_exp_thompsonDist
    {x y : ι → ℝ} (hx : x ∈ Metric.PosOrthant ι) (hy : y ∈ Metric.PosOrthant ι) :
    thompsonRatio x y = Real.exp (Metric.thompsonDist x y) := by
  rw [thompsonRatio_def, Metric.thompsonDist_eq_sup'_abs_log hx hy,
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty Real.exp
      (fun _ _ ↦ Real.exp_strictMono.monotone.map_max)]
  congr 1
  ext i
  have hx_pos : 0 < x i := Metric.mem_posOrthant_iff.1 hx i
  have hy_pos : 0 < y i := Metric.mem_posOrthant_iff.1 hy i
  rcases le_total (y i) (x i) with hyx | hxy
  · have hge1 : 1 ≤ x i / y i := (one_le_div hy_pos).2 hyx
    have hle1 : y i / x i ≤ 1 := (div_le_one hx_pos).2 hyx
    rw [Function.comp_apply, abs_of_nonneg (Real.log_nonneg hge1),
      Real.exp_log (div_pos hx_pos hy_pos), max_eq_left (hle1.trans hge1)]
  · have hle1 : x i / y i ≤ 1 := (div_le_one hy_pos).2 hxy
    have hge1 : 1 ≤ y i / x i := (one_le_div hx_pos).2 hxy
    rw [Function.comp_apply, abs_of_nonpos (Real.log_nonpos (div_pos hx_pos hy_pos).le hle1),
      ← Real.log_inv, inv_div, Real.exp_log (div_pos hy_pos hx_pos),
      max_eq_right (hle1.trans hge1)]

private lemma one_le_thompsonRatio {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    1 ≤ thompsonRatio x y := by
  have hx' : x ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hx
  have hy' : y ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hy
  rw [thompsonRatio_eq_exp_thompsonDist hx' hy']
  exact Real.one_le_exp (Metric.thompsonDist_nonneg hx' hy')

private lemma thompsonRatio_bracket {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (thompsonRatio x y)⁻¹ • y ≤ x ∧ x ≤ thompsonRatio x y • y := by
  have hx' : x ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hx
  have hy' : y ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hy
  have hbound := (Metric.thompsonDist_le_iff_exp_mul hx' hy'
    (Metric.thompsonDist_nonneg hx' hy')).1 le_rfl
  rw [thompsonRatio_eq_exp_thompsonDist hx' hy', ← Real.exp_neg]
  exact ⟨fun i ↦ (hbound i).1, fun i ↦ (hbound i).2⟩

private lemma thompsonRatio_le_of_bracket {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {s : ℝ} (hs : 1 ≤ s) (hlo : s⁻¹ • y ≤ x) (hhi : x ≤ s • y) :
    thompsonRatio x y ≤ s := by
  have hx' : x ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hx
  have hy' : y ∈ Metric.PosOrthant ι := Metric.mem_posOrthant_iff.2 hy
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  rw [thompsonRatio_eq_exp_thompsonDist hx' hy', ← Real.exp_log hs_pos, Real.exp_le_exp,
    Metric.thompsonDist_le_iff_exp_mul hx' hy' (Real.log_nonneg hs)]
  intro i
  rw [Real.exp_neg, Real.exp_log hs_pos]
  exact ⟨hlo i, hhi i⟩

/-- Projective Thompson ratio contraction at a fixed point `qStar` of a positive concave mapping
`D`. -/
theorem IsPositiveConcave.thompsonRatio_apply_le
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsPositiveConcave D)
    {qStar : ι → ℝ} (hqStar_nn : qStar ∈ OrthantMonotone.nonnegOrthant ι)
    (hfix : D qStar = qStar) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ q : ι → ℝ, (∀ i, 0 < q i) →
        thompsonRatio (D q) qStar - 1 ≤ (1 - δ) * (thompsonRatio q qStar - 1) := by
  -- Step 1: Establish positivity of `qStar` and bounds `0 < δ ≤ 1` for `δ = inf_i D 0 i / qStar i`.
  have hStd := hD.isStandardInterference
  have hqStar_pos : ∀ i, 0 < qStar i := fun i ↦ by
    rw [← congr_fun hfix i]
    exact hD.pos qStar hqStar_nn i
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ D 0 i / qStar i)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦
    div_pos (hD.pos 0 (OrthantMonotone.zero_mem_nonnegOrthant ι) i) (hqStar_pos i)
  have hδ_le_one : δ ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hD0_le : D 0 i₀ ≤ qStar i₀ := by
      calc D 0 i₀ ≤ D qStar i₀ := hStd.mono qStar 0 (fun _ ↦ le_rfl) hqStar_nn i₀
        _ = qStar i₀ := congr_fun hfix i₀
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans ((div_le_one (hqStar_pos i₀)).2 hD0_le)
  have hδ_le : ∀ i, δ * qStar i ≤ D 0 i := fun i ↦
    (le_div_iff₀ (hqStar_pos i)).1 (Finset.inf'_le _ (Finset.mem_univ i))
  refine ⟨δ, hδ_pos, hδ_le_one, fun q hq ↦ ?_⟩
  -- Step 2: Set up the Thompson ratio bracket `r⁻¹ • qStar ≤ q ≤ r • qStar` and contraction bounds.
  set r := thompsonRatio q qStar
  have hr_ge : 1 ≤ r := one_le_thompsonRatio hq hqStar_pos
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hinv_nn_scalar : 0 ≤ r⁻¹ := inv_nonneg.2 hr_pos.le
  have h1_sub_inv_nn : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr_ge)
  obtain ⟨hlo, hhi⟩ := thompsonRatio_bracket hq hqStar_pos
  set α := 1 + δ * (r - 1)
  have hα_pos : 0 < α := by nlinarith
  have hα_le_r : α ≤ r := by nlinarith
  set s₁ := r / α
  have hs₁_ge : 1 ≤ s₁ := (one_le_div hα_pos).2 hα_le_r
  set s₂ := 1 + (1 - δ) * (r - 1)
  set s := max s₁ s₂
  have hs_ge : 1 ≤ s := hs₁_ge.trans (le_max_left _ _)
  have hq_nn : q ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ (hq i).le
  have h0_nn : (0 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
    OrthantMonotone.zero_mem_nonnegOrthant ι
  have hDq_pos : ∀ i, 0 < D q i := fun i ↦ hD.pos q hq_nn i
  -- Step 3: Derive the lower and upper projective brackets for `D q` around `qStar`.
  have hlo' : s⁻¹ • qStar ≤ D q := fun i ↦ by
    have hinv_nn : r⁻¹ • qStar ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦
      mul_nonneg hinv_nn_scalar (hqStar_nn j)
    have hmono := hStd.mono q (r⁻¹ • qStar) hinv_nn hlo i
    have hconc := (hD.concaveOn i).2 hqStar_nn h0_nn
      hinv_nn_scalar h1_sub_inv_nn (add_sub_cancel r⁻¹ 1)
    simp only [smul_zero, add_zero, smul_eq_mul, congr_fun hfix i] at hconc
    have hlower : (r⁻¹ + (1 - r⁻¹) * δ) * qStar i ≤ D q i := by
      have := hδ_le i
      nlinarith
    have hs₁_inv : s₁⁻¹ = r⁻¹ + (1 - r⁻¹) * δ := by
      simp only [s₁, α, inv_div]
      field_simp [hr_pos.ne']
    have hs_inv_le : s⁻¹ ≤ s₁⁻¹ := inv_anti₀ (zero_lt_one.trans_le hs₁_ge) (le_max_left _ _)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc s⁻¹ * qStar i ≤ s₁⁻¹ * qStar i := mul_le_mul_of_nonneg_right hs_inv_le (hqStar_nn i)
      _ ≤ D q i := by rw [hs₁_inv]; exact hlower
  have hhi' : D q ≤ s • qStar := fun i ↦ by
    have hmul_nn : r • qStar ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦
      mul_nonneg hr_pos.le (hqStar_nn j)
    have hmono := hStd.mono (r • qStar) q hq_nn hhi i
    have hcomb : r⁻¹ • (r • qStar) + (1 - r⁻¹) • (0 : ι → ℝ) = qStar := by
      rw [smul_zero, add_zero, inv_smul_smul₀ hr_pos.ne']
    have hconc := (hD.concaveOn i).2 hmul_nn h0_nn
      hinv_nn_scalar h1_sub_inv_nn (add_sub_cancel r⁻¹ 1)
    rw [hcomb] at hconc
    simp only [smul_eq_mul, congr_fun hfix i] at hconc
    have hupper : D (r • qStar) i ≤ s₂ * qStar i := by
      have hconc_scaled : r⁻¹ * D (r • qStar) i + (1 - r⁻¹) * (δ * qStar i) ≤ qStar i := by
        nlinarith [hδ_le i]
      calc D (r • qStar) i = r * (r⁻¹ * D (r • qStar) i) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        _ ≤ r * (qStar i - (1 - r⁻¹) * (δ * qStar i)) :=
            mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
        _ = s₂ * qStar i := by
            simp only [s₂]
            field_simp [hr_pos.ne']
            ring
    simp only [Pi.smul_apply, smul_eq_mul]
    calc D q i ≤ D (r • qStar) i := hmono
      _ ≤ s₂ * qStar i := hupper
      _ ≤ s * qStar i := mul_le_mul_of_nonneg_right (le_max_right _ _) (hqStar_nn i)
  -- Step 4: Conclude `thompsonRatio (D q) qStar - 1 ≤ (1 - δ) * (r - 1)`.
  have htr_le : thompsonRatio (D q) qStar ≤ s :=
    thompsonRatio_le_of_bracket hDq_pos hqStar_pos hs_ge hlo' hhi'
  have hs₁_sub : s₁ - 1 ≤ (1 - δ) * (r - 1) := by
    simp only [s₁]
    rw [div_sub_one hα_pos.ne', div_le_iff₀ hα_pos]
    dsimp only [α]
    have hprod : 0 ≤ δ * (1 - δ) * (r - 1) ^ 2 :=
      mul_nonneg (mul_nonneg hδ_pos.le (sub_nonneg.2 hδ_le_one)) (sq_nonneg (r - 1))
    nlinarith
  have hs₂_sub : s₂ - 1 ≤ (1 - δ) * (r - 1) := by simp [s₂]
  have hs_sub : s - 1 ≤ (1 - δ) * (r - 1) :=
    sub_le_iff_le_add.2 (max_le (sub_le_iff_le_add.1 hs₁_sub) (sub_le_iff_le_add.1 hs₂_sub))
  linarith

/-- Geometric norm convergence of fixed-point iterations for a positive concave mapping
admitting a fixed point `qStar`. -/
theorem IsPositiveConcave.exists_geom_rate_iterate_tendsto
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsPositiveConcave D)
    {qStar : ι → ℝ} (hqStar_nn : qStar ∈ OrthantMonotone.nonnegOrthant ι)
    (hfix : D qStar = qStar) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ q₀ : ι → ℝ, (∀ i, 0 < q₀ i) →
        (∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℕ), ‖Nat.iterate D t q₀ - qStar‖ ≤ C * r ^ t)) ∧
        Tendsto (fun t ↦ Nat.iterate D t q₀) atTop (nhds qStar) := by
  obtain ⟨δ, hδ_pos, hδ_le_one, hcontract⟩ := hD.thompsonRatio_apply_le hqStar_nn hfix
  have hqStar_pos : ∀ i, 0 < qStar i := fun i ↦ by
    rw [← congr_fun hfix i]
    exact hD.pos qStar hqStar_nn i
  refine ⟨1 - δ, sub_nonneg.2 hδ_le_one, sub_lt_self 1 hδ_pos, fun q₀ hq₀ ↦ ?_⟩
  -- Step 1: Track positivity of iterates and iterate the projective ratio contraction.
  have hiter_pos : ∀ t : ℕ, ∀ i, 0 < Nat.iterate D t q₀ i := by
    intro t
    induction t with
    | zero => exact hq₀
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact hD.pos _ (fun j ↦ (ih j).le) i
  have hiter_tr : ∀ t : ℕ,
      thompsonRatio (Nat.iterate D t q₀) qStar - 1 ≤
        (1 - δ) ^ t * (thompsonRatio q₀ qStar - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc thompsonRatio (D (Nat.iterate D t q₀)) qStar - 1
          ≤ (1 - δ) * (thompsonRatio (Nat.iterate D t q₀) qStar - 1) := hcontract _ (hiter_pos t)
        _ ≤ (1 - δ) * ((1 - δ) ^ t * (thompsonRatio q₀ qStar - 1)) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hδ_le_one)
        _ = (1 - δ) * (1 - δ) ^ t * (thompsonRatio q₀ qStar - 1) := by ring
  -- Step 2: Convert the projective ratio bound into the sup-norm geometric decay bound.
  have hq₀_ge : 0 ≤ thompsonRatio q₀ qStar - 1 :=
    sub_nonneg.2 (one_le_thompsonRatio hq₀ hqStar_pos)
  set C := ‖qStar‖ * (thompsonRatio q₀ qStar - 1)
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) hq₀_ge
  have hbound : ∀ t : ℕ, ‖Nat.iterate D t q₀ - qStar‖ ≤ C * (1 - δ) ^ t := by
    intro t
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (pow_nonneg (sub_nonneg.2 hδ_le_one) t))]
    intro i
    set s := thompsonRatio (Nat.iterate D t q₀) qStar
    have hs_ge : 1 ≤ s := one_le_thompsonRatio (hiter_pos t) hqStar_pos
    have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
    obtain ⟨hlo, hhi⟩ := thompsonRatio_bracket (hiter_pos t) hqStar_pos
    have hhi_sub : Nat.iterate D t q₀ i - qStar i ≤ (s - 1) * qStar i := by
      have hi := hhi i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      linarith
    have hlo_sub : -(s - 1) * qStar i ≤ Nat.iterate D t q₀ i - qStar i := by
      have hlo_i : s⁻¹ * qStar i ≤ Nat.iterate D t q₀ i := by
        simpa [Pi.smul_apply, smul_eq_mul] using hlo i
      have hgap : (1 - s⁻¹) * qStar i ≤ (s - 1) * qStar i := by
        apply mul_le_mul_of_nonneg_right _ (hqStar_pos i).le
        have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge
        nlinarith [mul_inv_cancel₀ hs_pos.ne']
      linarith
    have habs : |Nat.iterate D t q₀ i - qStar i| ≤ (s - 1) * qStar i :=
      abs_le.2 ⟨by linarith, hhi_sub⟩
    have hqStar_le : qStar i ≤ ‖qStar‖ := by
      have := norm_le_pi_norm qStar i
      rwa [Real.norm_of_nonneg (hqStar_pos i).le] at this
    calc ‖(Nat.iterate D t q₀ - qStar) i‖ = |Nat.iterate D t q₀ i - qStar i| := Real.norm_eq_abs _
      _ ≤ (s - 1) * qStar i := habs
      _ ≤ ((1 - δ) ^ t * (thompsonRatio q₀ qStar - 1)) * ‖qStar‖ :=
          mul_le_mul (hiter_tr t) hqStar_le (hqStar_pos i).le
            (mul_nonneg (pow_nonneg (sub_nonneg.2 hδ_le_one) t) hq₀_ge)
      _ = C * (1 - δ) ^ t := by simp only [C]; ring
  -- Step 3: Deduce norm convergence by the squeeze theorem.
  refine ⟨⟨C, hC_nn, hbound⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hδ_le_one)
    (sub_lt_self 1 hδ_pos)).const_mul C

end ThompsonRatio

section Witnesses

/-- Concrete `Fin 2` witness: an affine interference map with positive noise is a positive concave
mapping with geometric convergence rate `1/2` to `(2, 2)`. -/
theorem exists_positiveConcave_witness_fin2 :
    ∃ (D : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (qStar : Fin 2 → ℝ),
      IsPositiveConcave D ∧
      (∀ i, 0 < qStar i) ∧
      D qStar = qStar ∧
      ∀ q₀ : Fin 2 → ℝ, (∀ i, 0 < q₀ i) →
        ∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℕ), ‖Nat.iterate D t q₀ - qStar‖ ≤ C * (1 / 2 : ℝ) ^ t) := by
  let A : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 2, 0]]
  let σ : Fin 2 → ℝ := ![1, 1]
  refine ⟨affineInterference A σ, ![2, 2], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q hq i ↦ ?_,
      fun i ↦ ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, affineInterference_apply, Fin.sum_univ_two, A, σ,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hq 1]
      · simp only [Fin.mk_one, Fin.isValue, affineInterference_apply, Fin.sum_univ_two, A, σ,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hq 0]
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, affineInterference_apply, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, σ, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith
      · simp only [Fin.mk_one, Fin.isValue, affineInterference_apply, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, σ, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;>
      norm_num [affineInterference_apply, Fin.sum_univ_two, A, σ]
  · intro q₀ _
    refine ⟨‖q₀ - ![2, 2]‖, norm_nonneg _, fun t ↦ ?_⟩
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      set v := Nat.iterate (affineInterference A σ) t q₀ - ![2, 2]
      have hstep :
          ‖affineInterference A σ (Nat.iterate (affineInterference A σ) t q₀) - ![2, 2]‖ ≤
            (1 / 2 : ℝ) * ‖v‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
        have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
        simp only [v, Pi.sub_apply, Real.norm_eq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        fin_cases i
        · norm_num [affineInterference_apply, Fin.sum_univ_two, A, σ]
          rw [show 1 / 2 * Nat.iterate (affineInterference A σ) t q₀ 1 + 1 - 2 =
              1 / 2 * (Nat.iterate (affineInterference A σ) t q₀ 1 - 2) by ring,
            abs_mul, abs_of_pos (by norm_num)]
          linarith
        · norm_num [affineInterference_apply, Fin.sum_univ_two, A, σ]
          rw [show 1 / 2 * Nat.iterate (affineInterference A σ) t q₀ 0 + 1 - 2 =
              1 / 2 * (Nat.iterate (affineInterference A σ) t q₀ 0 - 2) by ring,
            abs_mul, abs_of_pos (by norm_num)]
          linarith
      dsimp only [v] at hstep
      linarith

/-- Sharpness witness: dropping strict positivity (`D 0 > 0`) allows the concave identity map on
`Fin 2 → ℝ`, which has non-unique fixed points and non-convergent constant trajectories. -/
theorem exists_not_geom_rate_of_zero_noise_fin2 :
    ∃ (D : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (qStar q₀ : Fin 2 → ℝ),
      (∀ i, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant (Fin 2)) (fun q ↦ D q i)) ∧
      (∀ i, 0 < qStar i) ∧
      (∀ i, 0 < q₀ i) ∧
      D qStar = qStar ∧
      q₀ ≠ qStar ∧
      ∀ t : ℕ, Nat.iterate D t q₀ = q₀ := by
  refine ⟨id, ![1, 1], ![2, 2],
    fun i ↦ ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    rfl, fun h ↦ by have := congr_fun h 0; norm_num at this, fun t ↦ by simp⟩

end Witnesses

end Optimization
