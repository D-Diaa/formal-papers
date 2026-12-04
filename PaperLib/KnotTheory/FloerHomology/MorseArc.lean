/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Lemma
import PaperLib.KnotTheory.FloerHomology.MorseOrbit
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Smooth Connecting Arc Between a Cancelling Minimum and Saddle

Starting from the cancelling pair `(m₁, q)` produced by `MorseShear.exists_cancelling_saddle` and
the aligned charts and flow primitives from `MorseOrbit`, this file builds a smooth global vector
field `V` whose integral curve `α(t) = globalFlow V t m₁` traverses `m₁`, the ascending orbit to
`q`, and the descending orbit toward the deeper minimum `m₂` injectively on `[a₀, b₀]`, coinciding
with coordinate axes near `m₁` and `q` and having strictly signed energy derivative on every
regular subinterval.
-/

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_smul_single (i₀ : Fin (finrank ℝ E2)) (x : ℝ) :
    ‖x • Pi.single i₀ (1 : ℝ)‖ = |x| := by
  rw [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]

private lemma sum_sq_smul_single (i₀ : Fin (finrank ℝ E2)) (x : ℝ) :
    ∑ i, ((x • Pi.single i₀ (1 : ℝ)) i) ^ 2 = x ^ 2 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma norm_le_of_sum_sq_le {z : Fin (finrank ℝ E2) → ℝ} {r : ℝ} (hr : 0 < r)
    (hz : ∑ i, (z i) ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr.le]
  intro i
  have hi : (z i) ^ 2 ≤ ∑ j, (z j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (z i), abs_nonneg (z i)]

private lemma chart_axis_continuousOn {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p) (i₀ : Fin (finrank ℝ E2)) {s : Set ℝ}
    (htgt : ∀ x ∈ s, φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target) :
    ContinuousOn (fun x => φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))) s :=
  φ.toChart.continuousOn_symm.comp
    (φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.smul continuous_const)).continuousOn htgt

private abbrev chartAxis {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p) (i₀ : Fin (finrank ℝ E2)) (x : ℝ) : S :=
  φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))

private lemma chart_axis_mem_target_m {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p) (i₀ : Fin (finrank ℝ E2)) {r : ℝ} (hr : 0 < r)
    (hT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target) :
    ∀ x ∈ Icc (-(r / 4)) (3 * r / 4),
      φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target := fun x hx =>
  hT _ (by rw [norm_smul_single, abs_lt]; constructor <;> linarith only [hx.1, hx.2, hr])

private lemma chart_axis_mem_target_q {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p) (i₀ : Fin (finrank ℝ E2)) {r : ℝ} (hr : 0 < r)
    (hT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target) :
    ∀ u ∈ Icc (-(3 * r / 4)) (3 * r / 4),
      φ.coord.symm (u • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target := fun u hu =>
  hT _ (by rw [norm_smul_single, abs_lt]; constructor <;> linarith only [hu.1, hu.2, hr])

private lemma chart_field_zero_off_ball {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p) {r : ℝ} (hr : 0 < r)
    {W : (x : S) → TangentSpace (𝓡 2) x}
    (hW0 : ∀ x, (x ∉ φ.toChart.source ∨ 9 * r ^ 2 / 16 ≤ ∑ i, (φ.coord (φ.toChart x) i) ^ 2) →
      W x = 0)
    {x : S} (hx : x ∉ φ.toChart.symm '' (φ.coord.symm '' closedBall 0 r)) : W x = 0 := by
  refine hW0 x ?_
  by_cases hsrc : x ∈ φ.toChart.source
  · right
    by_contra hlt
    have hq : ∑ i, (φ.coord (φ.toChart x) i) ^ 2 ≤ r ^ 2 := by nlinarith [not_le.1 hlt, sq_nonneg r]
    refine hx ⟨φ.toChart x, ⟨φ.coord (φ.toChart x), ?_, LinearEquiv.symm_apply_apply _ _⟩,
      φ.toChart.left_inv hsrc⟩
    exact mem_closedBall_zero_iff.2 (norm_le_of_sum_sq_le hr hq)
  · exact Or.inl hsrc

private lemma min_chart_ball_subset_stableSet {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {f₁ : S → ℝ}
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f₁ X)
    {m₁ : S} (φ₁ : MorseChart E2 f₁ m₁) (hφ₁_w : ∀ i, φ₁.weight i = 1)
    (hφ₁ : ∀ y ∈ φ₁.toChart.source,
      φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart y (X y)) =
        fun i => -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i))
    {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hr₁_T : ∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target) :
    φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) ⊆ hX.flow.stableSet m₁ := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hstay : ∀ τ : ℝ, 0 ≤ τ → φ₁.coord.symm (φ₁.linearFlow τ z) ∈ φ₁.toChart.target := by
    intro τ hτ
    refine hr₁_T _ (pi_norm_lt_iff (by positivity) |>.2 fun i => ?_)
    rw [φ₁.linearFlow_of_weight_eq_one (hφ₁_w i), Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (-τ))]
    have hexp : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hzi : |z i| ≤ r₁ := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans
      (mem_closedBall_zero_iff.1 hz)
    nlinarith [abs_nonneg (z i)]
  have hflow_eq : ∀ τ : ℝ, 0 ≤ τ →
      hX.flow τ (φ₁.toChart.symm (φ₁.coord.symm z)) =
        φ₁.toChart.symm (φ₁.coord.symm (φ₁.linearFlow τ z)) := fun τ hτ =>
    hX.flow_toChart_symm_of_forall_mem_uIcc φ₁ hφ₁ fun u hu => hstay u ((uIcc_of_le hτ ▸ hu).1)
  rw [Flow.mem_stableSet]
  have htend0 : Tendsto (fun τ : ℝ => φ₁.linearFlow τ z) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => by
      simp only [φ₁.linearFlow_of_weight_eq_one (hφ₁_w i), Pi.zero_apply]
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (z i))
  have h0 : φ₁.coord.symm 0 ∈ φ₁.toChart.target := by
    rw [map_zero, ← φ₁.apply_self]; exact φ₁.toChart.map_source φ₁.mem_source
  have hc := (φ₁.toChart.continuousOn_symm.continuousAt
    (φ₁.toChart.open_target.mem_nhds h0)).comp
    φ₁.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt
  have h0_eq : φ₁.toChart.symm (φ₁.coord.symm 0) = m₁ := by
    rw [map_zero, ← φ₁.apply_self, φ₁.toChart.left_inv φ₁.mem_source]
  have hc' : Tendsto (φ₁.toChart.symm ∘ φ₁.coord.symm) (𝓝 0) (𝓝 m₁) := by
    simpa [h0_eq] using hc.tendsto
  exact (hc'.comp htend0).congr'
    (Filter.eventually_atTop.2 ⟨0, fun τ hτ => (hflow_eq τ hτ).symm⟩)

private theorem exists_connecting_bumps
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f₁ : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f₁ X)
    {q m₁ m₂ y₁ y₂ : S}
    (φ₁ : MorseChart E2 f₁ m₁) (i₁₀ : Fin (finrank ℝ E2)) {r₁ R_hit T₁_in : ℝ}
    (φq : MorseChart E2 f₁ q) (i_u i_s : Fin (finrank ℝ E2))
    {r_q Tq₁ Tq₁' Tq₂ t_R u₁_base u₂_base : ℝ}
    (_hf₁ : IsMorse (𝓡 2) f₁) (hm_ne : m₁ ≠ m₂)
    (hy₁ : y₁ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₁)
    (hy₂ : y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₂)
    (hφ₁_w : ∀ i, φ₁.weight i = 1) (hr₁_pos : 0 < r₁) (hr₁_lt_hit : r₁ < R_hit)
    (hr₁_T : ∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hy₁_at_x : ∀ x : ℝ, 0 < x → x ≤ R_hit →
      hX.flow (T₁_in + Real.log (R_hit / x)) y₁ =
        φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ))))
    (hiq_ne : i_u ≠ i_s) (hiq_all : ∀ i, i = i_u ∨ i = i_s)
    (hwu : φq.weight i_u = -1) (hws : φq.weight i_s = 1)
    (hr_q_pos : 0 < r_q) (hr_q_T : ∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target)
    (hTq₁'_le : Tq₁' ≤ Tq₁)
    (hTq₁ : ∀ t ≤ Tq₁,
      hX.flow t y₁ ∈ φq.toChart.source ∧
      φq.coord (φq.toChart (hX.flow t y₁)) i_s = 0 ∧
      φq.coord (φq.toChart (hX.flow t y₁)) i_u < 0 ∧
      ∀ s ≤ Tq₁, φq.coord (φq.toChart (hX.flow s y₁)) i_u =
        Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₁)) i_u)
    (hTq₂ : ∀ t ≤ Tq₂,
      hX.flow t y₂ ∈ φq.toChart.source ∧
      φq.coord (φq.toChart (hX.flow t y₂)) i_s = 0 ∧
      0 < φq.coord (φq.toChart (hX.flow t y₂)) i_u ∧
      ∀ s ≤ Tq₂, φq.coord (φq.toChart (hX.flow s y₂)) i_u =
        Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₂)) i_u)
    (hr_q_lt₁ : r_q < u₁_base) (hr_q_lt₂ : r_q < u₂_base)
    (hKq_disj : Disjoint (φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q))
      ((φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁)) ∪
        ((fun t => hX.flow t y₁) '' Icc Tq₁' (T₁_in + Real.log (R_hit / (r₁ / 2)))) ∪
        ((fun t => hX.flow t y₂) '' Icc Tq₂ t_R)))
    (hK₁_stable : φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) ⊆ hX.flow.stableSet m₁)
    (hy₁_at_q : ∀ c : ℝ, 0 < c → c < u₁_base →
      hX.flow (Tq₁' + Real.log (c / u₁_base)) y₁ =
        φq.toChart.symm (φq.coord.symm ((-c) • Pi.single i_u (1 : ℝ))))
    (hy₂_at_q : ∀ c : ℝ, 0 < c → c < u₂_base →
      hX.flow (Tq₂ + Real.log (c / u₂_base)) y₂ =
        φq.toChart.symm (φq.coord.symm (c • Pi.single i_u (1 : ℝ)))) :
    ∃ (ψ_neg ψ_pos : S → ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ψ_neg ∧ (∀ x, ψ_neg x ∈ Icc 0 1) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ψ_pos ∧ (∀ x, ψ_pos x ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (Tq₁' + Real.log (r_q / 2 / u₁_base)) (T₁_in + Real.log (R_hit / (r₁ / 2))),
        ψ_neg (hX.flow t y₁) = 1 ∧ ψ_pos (hX.flow t y₁) = 0) ∧
      (∀ t ∈ Icc (Tq₂ + Real.log (r_q / 2 / u₂_base)) t_R,
        ψ_pos (hX.flow t y₂) = 1 ∧ ψ_neg (hX.flow t y₂) = 0) ∧
      (∀ x ∈ Icc (-(r₁ / 4)) (r₁ / 4),
        ψ_neg (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))) = 0) ∧
      (∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
        ψ_pos (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))) = 0) ∧
      (∀ u ∈ Icc (-(r_q / 4)) (r_q / 4),
        ψ_neg (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))) = 0 ∧
        ψ_pos (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))) = 0) ∧
      (∀ u ∈ Icc 0 (3 * r_q / 4),
        ψ_neg (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))) = 0) ∧
      (∀ u ∈ Icc (-(3 * r_q / 4)) 0,
        ψ_pos (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))) = 0) := by
  classical
  set t₁_half := T₁_in + Real.log (R_hit / (r₁ / 2))
  set tq₁_half := Tq₁' + Real.log (r_q / 2 / u₁_base)
  set tq₂_half := Tq₂ + Real.log (r_q / 2 / u₂_base)
  let K₁ : Set S := φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁)
  have hK₁_comp : IsCompact K₁ :=
    ((isCompact_closedBall 0 r₁).image
      φ₁.coord.symm.toLinearMap.continuous_of_finiteDimensional).image_of_continuousOn
      (φ₁.toChart.continuousOn_symm.mono fun _ ⟨z, hz, h⟩ =>
        h ▸ hr₁_T z ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith only [hr₁_pos])))
  let K₁_in : Set S := φ₁.toChart.symm '' (φ₁.coord.symm '' {z | ∑ i, (z i) ^ 2 ≤ r₁ ^ 2 / 9})
  let Kq_in : Set S := φq.toChart.symm '' (φq.coord.symm '' {z | ∑ i, (z i) ^ 2 ≤ r_q ^ 2 / 9})
  have hK₁_in_closed : IsClosed K₁_in :=
    isClosed_chart_quad_sublevel φ₁ hr₁_pos (by nlinarith only [sq_nonneg r₁]) hr₁_T
  have hKq_in_closed : IsClosed Kq_in :=
    isClosed_chart_quad_sublevel φq hr_q_pos (by nlinarith only [sq_nonneg r_q]) hr_q_T
  let A_neg : Set S := (fun t => hX.flow t y₁) '' Icc tq₁_half t₁_half
  let A_pos : Set S := (fun t => hX.flow t y₂) '' Icc tq₂_half t_R
  have hA_neg_comp : IsCompact A_neg :=
    isCompact_Icc.image (hX.flow.continuous continuous_id continuous_const)
  have hA_pos_comp : IsCompact A_pos :=
    isCompact_Icc.image (hX.flow.continuous continuous_id continuous_const)
  let p₁_ax : ℝ → S := chartAxis φ₁ i₁₀
  let pq_ax : ℝ → S := chartAxis φq i_u
  have hp₁_tgt := chart_axis_mem_target_m φ₁ i₁₀ hr₁_pos hr₁_T
  have hpq_tgt := chart_axis_mem_target_q φq i_u hr_q_pos hr_q_T
  let q_pos_axis : Set S := pq_ax '' Icc 0 (3 * r_q / 4)
  let q_neg_axis : Set S := pq_ax '' Icc (-(3 * r_q / 4)) 0
  have hq_pos_closed : IsClosed q_pos_axis :=
    (isCompact_Icc.image_of_continuousOn
      (chart_axis_continuousOn φq i_u fun u hu =>
        hpq_tgt u ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩)).isClosed
  have hq_neg_closed : IsClosed q_neg_axis :=
    (isCompact_Icc.image_of_continuousOn
      (chart_axis_continuousOn φq i_u fun u hu =>
        hpq_tgt u ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩)).isClosed
  have hf_neg_ge : ∀ x ∈ A_neg, f₁ m₁ + r₁ ^ 2 / 8 ≤ f₁ x := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hX.antitone_flow y₁ ht.2
    have h2 : f₁ (hX.flow t₁_half y₁) = f₁ m₁ + r₁ ^ 2 / 8 := by
      rw [hy₁_at_x (r₁ / 2) (by positivity) (by linarith only [hr₁_pos, hr₁_lt_hit]),
        chart_axis_eval_eq φ₁ i₁₀
          (hp₁_tgt (r₁ / 2) ⟨by linarith only [hr₁_pos], by linarith only [hr₁_pos]⟩),
        hφ₁_w i₁₀]
      ring
    linarith only [h1, h2]
  have hf_neg_le : ∀ x ∈ A_neg, f₁ x ≤ f₁ q - r_q ^ 2 / 8 := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hX.antitone_flow y₁ ht.1
    have h2 : f₁ (hX.flow tq₁_half y₁) = f₁ q - r_q ^ 2 / 8 := by
      rw [hy₁_at_q (r_q / 2) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₁]),
        chart_axis_eval_eq φq i_u
          (hpq_tgt (-(r_q / 2)) ⟨by linarith only [hr_q_pos], by linarith only [hr_q_pos]⟩), hwu]
      ring
    linarith only [h1, h2]
  have hf_pos_le : ∀ x ∈ A_pos, f₁ x ≤ f₁ q - r_q ^ 2 / 8 := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hX.antitone_flow y₂ ht.1
    have h2 : f₁ (hX.flow tq₂_half y₂) = f₁ q - r_q ^ 2 / 8 := by
      rw [hy₂_at_q (r_q / 2) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₂]),
        chart_axis_eval_eq φq i_u
          (hpq_tgt (r_q / 2) ⟨by linarith only [hr_q_pos], by linarith only [hr_q_pos]⟩), hwu]
      ring
    linarith only [h1, h2]
  have hfq_in_ge : ∀ x ∈ Kq_in, f₁ q - r_q ^ 2 / 18 ≤ f₁ x := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : ∑ i, (z i) ^ 2 ≤ r_q ^ 2 / 9 := hz
    have hzb : ‖z‖ < 2 * r_q :=
      (norm_le_of_sum_sq_le hr_q_pos (by nlinarith only [hz', sq_nonneg r_q])).trans_lt
        (by linarith only [hr_q_pos])
    rw [φq.eq_quadratic _ (φq.toChart.map_target (hr_q_T z hzb)),
      φq.toChart.right_inv (hr_q_T z hzb), LinearEquiv.apply_symm_apply]
    have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i_u, i_s} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hiq_all i
    rw [huniv, Finset.sum_pair hiq_ne, hwu, hws]
    have hi : (z i_u) ^ 2 ≤ ∑ j, (z j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i_u)
    nlinarith only [hi, hz', sq_nonneg (z i_s)]
  have hA_neg_sub : A_neg ⊆ (K₁_in ∪ Kq_in ∪ A_pos ∪ q_pos_axis)ᶜ := by
    intro x hx
    rintro (((h1 | h2) | h3) | h4)
    · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h1
      have hz' : ∑ i, (z i) ^ 2 ≤ r₁ ^ 2 / 9 := hz
      have hzb : ‖z‖ < 2 * r₁ :=
        (norm_le_of_sum_sq_le hr₁_pos (by nlinarith only [hz', sq_nonneg r₁])).trans_lt
          (by linarith only [hr₁_pos])
      have hfq : f₁ (φ₁.toChart.symm (φ₁.coord.symm z)) =
          f₁ m₁ + (2 : ℝ)⁻¹ * ∑ i, (z i) ^ 2 := by
        rw [φ₁.eq_quadratic _ (φ₁.toChart.map_target (hr₁_T z hzb)),
          φ₁.toChart.right_inv (hr₁_T z hzb), LinearEquiv.apply_symm_apply]
        congr 2; exact Finset.sum_congr rfl fun i _ => by rw [hφ₁_w i, one_mul]
      nlinarith only [hf_neg_ge _ hx, hfq, hz', sq_pos_of_pos hr₁_pos]
    · nlinarith only [hfq_in_ge _ h2, hf_neg_le _ hx, sq_pos_of_pos hr_q_pos]
    · obtain ⟨t₁, _, rfl⟩ := hx; obtain ⟨t₂, _, hteq⟩ := h3
      dsimp only at hteq
      exact hm_ne (tendsto_nhds_unique
        (Flow.mem_stableSet.1 (Flow.isInvariant_stableSet hX.flow m₁ t₁ hy₁.2))
        (Flow.mem_stableSet.1
          (by rw [← hteq]; exact Flow.isInvariant_stableSet hX.flow m₂ t₂ hy₂.2)))
    · obtain ⟨t₁, ht₁, rfl⟩ := hx; obtain ⟨u, hu, hu_eq⟩ := h4
      dsimp only at hu_eq
      have hmem_Kq : hX.flow t₁ y₁ ∈ φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q) := by
        rw [← hu_eq]
        refine ⟨_, ⟨u • Pi.single i_u (1 : ℝ), ?_, rfl⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul_single, abs_of_nonneg hu.1]
        linarith only [hu.2, hr_q_pos]
      have ht₁_lt : t₁ < Tq₁' := by
        by_contra hge
        exact hKq_disj.le_bot ⟨hmem_Kq, Or.inl (Or.inr ⟨t₁, ⟨not_lt.1 hge, ht₁.2⟩, rfl⟩)⟩
      have hneg_u := (hTq₁ t₁ (ht₁_lt.le.trans hTq₁'_le)).2.2.1
      rw [← hu_eq] at hneg_u
      dsimp only [pq_ax] at hneg_u
      rw [φq.toChart.right_inv (hpq_tgt u ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩),
        LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hneg_u
      linarith only [hu.1, hneg_u]
  have hW_neg_open : IsOpen (K₁_in ∪ Kq_in ∪ A_pos ∪ q_pos_axis)ᶜ :=
    (((hK₁_in_closed.union hKq_in_closed).union hA_pos_comp.isClosed).union
      hq_pos_closed).isOpen_compl
  obtain ⟨ψ_neg, hψ_neg_cd, hψ_neg_one, _, hψ_neg_supp, hψ_neg_Icc⟩ :=
    hA_neg_comp.exists_contMDiff_one_nhds_tsupport_subset (𝓡 2) hW_neg_open hA_neg_sub
  have hA_pos_sub : A_pos ⊆ (K₁ ∪ Kq_in ∪ tsupport ψ_neg ∪ q_neg_axis)ᶜ := by
    intro x hx
    rintro (((h1 | h2) | h3) | h4)
    · obtain ⟨t₂, _, rfl⟩ := hx
      exact hm_ne (tendsto_nhds_unique (Flow.mem_stableSet.1 (hK₁_stable h1))
        (Flow.mem_stableSet.1 (Flow.isInvariant_stableSet hX.flow m₂ t₂ hy₂.2)))
    · nlinarith only [hfq_in_ge _ h2, hf_pos_le _ hx, sq_pos_of_pos hr_q_pos]
    · exact (hψ_neg_supp h3) (Or.inl (Or.inr hx))
    · obtain ⟨t₂, ht₂, rfl⟩ := hx; obtain ⟨u, hu, hu_eq⟩ := h4
      dsimp only at hu_eq
      have hmem_Kq : hX.flow t₂ y₂ ∈ φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q) := by
        rw [← hu_eq]
        refine ⟨_, ⟨u • Pi.single i_u (1 : ℝ), ?_, rfl⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul_single, abs_of_nonpos hu.2]
        linarith only [hu.1, hr_q_pos]
      have ht₂_lt : t₂ < Tq₂ := by
        by_contra hge
        exact hKq_disj.le_bot ⟨hmem_Kq, Or.inr ⟨t₂, ⟨not_lt.1 hge, ht₂.2⟩, rfl⟩⟩
      have hpos_u := (hTq₂ t₂ ht₂_lt.le).2.2.1
      rw [← hu_eq] at hpos_u
      dsimp only [pq_ax] at hpos_u
      rw [φq.toChart.right_inv (hpq_tgt u ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩),
        LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hpos_u
      linarith only [hu.2, hpos_u]
  have hW_pos_open : IsOpen (K₁ ∪ Kq_in ∪ tsupport ψ_neg ∪ q_neg_axis)ᶜ :=
    (((hK₁_comp.isClosed.union hKq_in_closed).union (isClosed_tsupport _)).union
      hq_neg_closed).isOpen_compl
  obtain ⟨ψ_pos, hψ_pos_cd, hψ_pos_one, _, hψ_pos_supp, hψ_pos_Icc⟩ :=
    hA_pos_comp.exists_contMDiff_one_nhds_tsupport_subset (𝓡 2) hW_pos_open hA_pos_sub
  refine ⟨ψ_neg, ψ_pos, hψ_neg_cd, hψ_neg_Icc, hψ_pos_cd, hψ_pos_Icc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hmem : hX.flow t y₁ ∈ A_neg := ⟨t, ht, rfl⟩
    have h1 : ψ_neg (hX.flow t y₁) = 1 :=
      (eventually_nhdsSet_iff_forall.1 hψ_neg_one _ hmem).self_of_nhds
    refine ⟨h1, image_eq_zero_of_notMem_tsupport fun h =>
      (hψ_pos_supp h) (Or.inl (Or.inr (subset_tsupport ψ_neg (by
        rw [mem_support, h1]; exact one_ne_zero))))⟩
  · intro t ht
    have hmem : hX.flow t y₂ ∈ A_pos := ⟨t, ht, rfl⟩
    refine ⟨(eventually_nhdsSet_iff_forall.1 hψ_pos_one _ hmem).self_of_nhds,
      image_eq_zero_of_notMem_tsupport fun h => (hψ_neg_supp h) (Or.inl (Or.inr hmem))⟩
  · intro x hx
    have hmem : p₁_ax x ∈ K₁_in :=
      ⟨_, ⟨x • Pi.single i₁₀ (1 : ℝ), by
        change ∑ i, ((x • Pi.single i₁₀ (1 : ℝ)) i) ^ 2 ≤ r₁ ^ 2 / 9
        rw [sum_sq_smul_single]; nlinarith only [hx.1, hx.2, hr₁_pos], rfl⟩, rfl⟩
    exact image_eq_zero_of_notMem_tsupport fun h => (hψ_neg_supp h) (Or.inl (Or.inl (Or.inl hmem)))
  · intro x hx
    have hmem : p₁_ax x ∈ K₁ :=
      ⟨_, ⟨x • Pi.single i₁₀ (1 : ℝ), by
        rw [mem_closedBall_zero_iff, norm_smul_single, abs_le]
        constructor <;> linarith only [hx.1, hx.2, hr₁_pos], rfl⟩, rfl⟩
    exact image_eq_zero_of_notMem_tsupport fun h => (hψ_pos_supp h) (Or.inl (Or.inl (Or.inl hmem)))
  · intro u hu
    have hmem : pq_ax u ∈ Kq_in :=
      ⟨_, ⟨u • Pi.single i_u (1 : ℝ), by
        change ∑ i, ((u • Pi.single i_u (1 : ℝ)) i) ^ 2 ≤ r_q ^ 2 / 9
        rw [sum_sq_smul_single]; nlinarith only [hu.1, hu.2, hr_q_pos], rfl⟩, rfl⟩
    exact ⟨image_eq_zero_of_notMem_tsupport fun h =>
        (hψ_neg_supp h) (Or.inl (Or.inl (Or.inr hmem))),
      image_eq_zero_of_notMem_tsupport fun h =>
        (hψ_pos_supp h) (Or.inl (Or.inl (Or.inr hmem)))⟩
  · intro u hu
    exact image_eq_zero_of_notMem_tsupport fun h => (hψ_neg_supp h) (Or.inr ⟨u, hu, rfl⟩)
  · intro u hu
    exact image_eq_zero_of_notMem_tsupport fun h => (hψ_pos_supp h) (Or.inr ⟨u, hu, rfl⟩)

private theorem exists_connecting_field
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (X : (x : S) → TangentSpace (𝓡 2) x) (hX : IsAdaptedPseudoGradient f₁ X)
      (q m₁ m₂ y₁ y₂ : S)
      (φ₁ : MorseChart E2 f₁ m₁) (i₁₀ i₁₁ : Fin (finrank ℝ E2)) (r₁ R_hit T₁_in : ℝ)
      (φq : MorseChart E2 f₁ q) (i_u i_s : Fin (finrank ℝ E2)) (r_q Tq₁' Tq₂ t_R : ℝ)
      (u₁_base u₂_base : ℝ)
      (V : (x : S) → TangentSpace (𝓡 2) x)
      (_ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
      (v₁ v_q : ℝ → ℝ),
      IsMorse (𝓡 2) f₁ ∧ (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      manifoldMorseIndex (𝓡 2) f₁ m₂ = 0 ∧ m₁ ≠ m₂ ∧ m₁ ≠ q ∧
      y₁ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₁ ∧
      y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₂ ∧
      i₁₀ ≠ i₁₁ ∧ (∀ i, i = i₁₀ ∨ i = i₁₁) ∧ (∀ i, φ₁.weight i = 1) ∧
      0 < r₁ ∧ r₁ < R_hit ∧ (∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target) ∧
      (∀ x : ℝ, 0 < x → x ≤ R_hit →
        hX.flow (T₁_in + Real.log (R_hit / x)) y₁ =
          φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))) ∧
      i_u ≠ i_s ∧ (∀ i, i = i_u ∨ i = i_s) ∧ φq.weight i_u = -1 ∧ φq.weight i_s = 1 ∧
      0 < r_q ∧ (∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target) ∧
      r_q < u₁_base ∧ r_q < u₂_base ∧
      Tq₁' < T₁_in + Real.log (R_hit / (3 * r₁ / 4)) ∧ Tq₂ < t_R ∧ f₁ (hX.flow t_R y₂) < f₁ m₁ ∧
      (∀ c : ℝ, 0 < c → c < u₁_base →
        hX.flow (Tq₁' + Real.log (c / u₁_base)) y₁ =
          φq.toChart.symm (φq.coord.symm ((-c) • Pi.single i_u (1 : ℝ)))) ∧
      (∀ c : ℝ, 0 < c → c < u₂_base →
        hX.flow (Tq₂ + Real.log (c / u₂_base)) y₂ =
          φq.toChart.symm (φq.coord.symm (c • Pi.single i_u (1 : ℝ)))) ∧
      φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) ⊆ hX.flow.stableSet m₁ ∧
      ContinuousOn v₁ (Icc (-(r₁ / 4)) (3 * r₁ / 4)) ∧
      (∀ x ∈ Icc (-(r₁ / 4)) (r₁ / 4), v₁ x = 1) ∧
      (∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4), 0 < v₁ x) ∧
      (∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
        φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart
            (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ))))
            (V (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))))) =
          v₁ x • Pi.single i₁₀ (1 : ℝ)) ∧
      ContinuousOn v_q (Icc (-(3 * r_q / 4)) (3 * r_q / 4)) ∧
      (∀ u ∈ Icc (-(r_q / 4)) (r_q / 4), v_q u = 1) ∧
      (∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4), 0 < v_q u) ∧
      (∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4),
        φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart
            (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ))))
            (V (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))))) =
          v_q u • Pi.single i_u (1 : ℝ)) ∧
      (∀ τ ∈ Ioo (-(T₁_in + Real.log (R_hit / (3 * r₁ / 4))))
          (-(Tq₁' + Real.log (3 * r_q / 4 / u₁_base))),
        V (hX.flow (-τ) y₁) = -(X (hX.flow (-τ) y₁))) ∧
      (∀ τ ∈ Ioc (Tq₂ + Real.log (3 * r_q / 4 / u₂_base)) t_R,
        V (hX.flow τ y₂) = X (hX.flow τ y₂)) := by
  classical
  obtain ⟨f₁, X, hX, q, m₁, m₂, y₁, y₂, φ₁, i₁₀, i₁₁, r₁, R_hit, T₁_in, φq, i_u, i_s, r_q,
    Tq₁, Tq₁', Tq₂, t_R, hf₁, hcnt, hq_crit, hq1, hm₁_crit, hm₁_0, _, hm₂_0, hm_ne, hmq,
    hy₁, hy₂, hi₁_ne, hi₁_all, hφ₁_w, hφ₁, hr₁_pos, hr₁_lt_hit, hr₁_T, hy₁_at_x, hiq_ne, hiq_all,
    hwu, hws, hφq, hr_q_pos, hr_q_T, hTq₁'_le, hTq₁'_lt, ht_R_gt, hf_tR, hTq₁, hTq₂, hr_q_lt₁,
    hr_q_lt₂, hKq_disj⟩ := exists_aligned_arc_charts hf h2
  have hR_hit_pos : 0 < R_hit := by linarith only [hr₁_pos, hr₁_lt_hit]
  set t₁_half := T₁_in + Real.log (R_hit / (r₁ / 2))
  set t₁_34 := T₁_in + Real.log (R_hit / (3 * r₁ / 4))
  have ht₁_34_lt_half : t₁_34 < t₁_half := by
    have hlt : R_hit / (3 * r₁ / 4) < R_hit / (r₁ / 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hr₁_pos, hR_hit_pos]
    have hlog := Real.log_lt_log (by positivity) hlt
    dsimp only [t₁_34, t₁_half]; linarith only [hlog]
  set u₁_base := -(φq.coord (φq.toChart (hX.flow Tq₁' y₁)) i_u)
  set u₂_base := φq.coord (φq.toChart (hX.flow Tq₂ y₂)) i_u
  have hu₁_base_pos : 0 < u₁_base := by linarith only [hr_q_pos, hr_q_lt₁]
  have hu₂_base_pos : 0 < u₂_base := by linarith only [hr_q_pos, hr_q_lt₂]
  set tq₁_half := Tq₁' + Real.log (r_q / 2 / u₁_base)
  set tq₁_34 := Tq₁' + Real.log (3 * r_q / 4 / u₁_base)
  set tq₂_half := Tq₂ + Real.log (r_q / 2 / u₂_base)
  set tq₂_34 := Tq₂ + Real.log (3 * r_q / 4 / u₂_base)
  have htq₁_half_lt_34 : tq₁_half < tq₁_34 := by
    have hlt : r_q / 2 / u₁_base < 3 * r_q / 4 / u₁_base := by
      rw [div_lt_div_iff_of_pos_right hu₁_base_pos]; linarith only [hr_q_pos]
    have hlog := Real.log_lt_log (by positivity) hlt
    dsimp only [tq₁_half, tq₁_34]; linarith only [hlog]
  have htq₁_34_lt : tq₁_34 < Tq₁' := by
    have hneg : Real.log (3 * r_q / 4 / u₁_base) < 0 :=
      Real.log_neg (by positivity)
        ((div_lt_one hu₁_base_pos).2 (by linarith only [hr_q_pos, hr_q_lt₁]))
    dsimp only [tq₁_34]; linarith only [hneg]
  have htq₂_half_lt_34 : tq₂_half < tq₂_34 := by
    have hlt : r_q / 2 / u₂_base < 3 * r_q / 4 / u₂_base := by
      rw [div_lt_div_iff_of_pos_right hu₂_base_pos]; linarith only [hr_q_pos]
    have hlog := Real.log_lt_log (by positivity) hlt
    dsimp only [tq₂_half, tq₂_34]; linarith only [hlog]
  have htq₂_34_lt : tq₂_34 < Tq₂ := by
    have hneg : Real.log (3 * r_q / 4 / u₂_base) < 0 :=
      Real.log_neg (by positivity)
        ((div_lt_one hu₂_base_pos).2 (by linarith only [hr_q_pos, hr_q_lt₂]))
    dsimp only [tq₂_34]; linarith only [hneg]
  have hy₁_at_q : ∀ c : ℝ, 0 < c → c < u₁_base →
      hX.flow (Tq₁' + Real.log (c / u₁_base)) y₁ =
        φq.toChart.symm (φq.coord.symm ((-c) • Pi.single i_u (1 : ℝ))) := fun c hc hcu => by
    set s := Tq₁' + Real.log (c / u₁_base)
    have hs_le : s ≤ Tq₁ := by
      have hneg : Real.log (c / u₁_base) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one hu₁_base_pos).2 hcu)
      dsimp only [s]; linarith only [hneg, hTq₁'_le]
    have hcoord : φq.coord (φq.toChart (hX.flow s y₁)) = (-c) • Pi.single i_u (1 : ℝ) := by
      ext i
      rcases hiq_all i with hi | hi
      · rw [hi, (hTq₁ Tq₁' hTq₁'_le).2.2.2 s hs_le, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
        simp only [s, add_sub_cancel_left, Real.exp_log (div_pos hc hu₁_base_pos)]
        have hneg_u : φq.coord (φq.toChart (hX.flow Tq₁' y₁)) i_u = -u₁_base := by
          dsimp only [u₁_base]; ring
        rw [hneg_u, mul_neg, div_mul_cancel₀ c hu₁_base_pos.ne']
      · rw [hi, (hTq₁ s hs_le).2.1, Pi.smul_apply, Pi.single_eq_of_ne hiq_ne.symm, smul_eq_mul,
          mul_zero]
    rw [← hcoord, LinearEquiv.symm_apply_apply, φq.toChart.left_inv (hTq₁ s hs_le).1]
  have hy₂_at_q : ∀ c : ℝ, 0 < c → c < u₂_base →
      hX.flow (Tq₂ + Real.log (c / u₂_base)) y₂ =
        φq.toChart.symm (φq.coord.symm (c • Pi.single i_u (1 : ℝ))) := fun c hc hcu => by
    set s := Tq₂ + Real.log (c / u₂_base)
    have hs_le : s ≤ Tq₂ := by
      have hneg : Real.log (c / u₂_base) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one hu₂_base_pos).2 hcu)
      dsimp only [s]; linarith only [hneg]
    have hcoord : φq.coord (φq.toChart (hX.flow s y₂)) = c • Pi.single i_u (1 : ℝ) := by
      ext i
      rcases hiq_all i with hi | hi
      · rw [hi, (hTq₂ Tq₂ le_rfl).2.2.2 s hs_le, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
        simp only [s, add_sub_cancel_left, Real.exp_log (div_pos hc hu₂_base_pos)]
        exact div_mul_cancel₀ c hu₂_base_pos.ne'
      · rw [hi, (hTq₂ s hs_le).2.1, Pi.smul_apply, Pi.single_eq_of_ne hiq_ne.symm, smul_eq_mul,
          mul_zero]
    rw [← hcoord, LinearEquiv.symm_apply_apply, φq.toChart.left_inv (hTq₂ s hs_le).1]
  have hK₁_stable : φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) ⊆ hX.flow.stableSet m₁ :=
    min_chart_ball_subset_stableSet hX φ₁ hφ₁_w hφ₁ hr₁_pos hr₁_T
  obtain ⟨ψ_neg, ψ_pos, hψ_neg_cd, hψ_neg_Icc, hψ_pos_cd, hψ_pos_Icc, hψ_Aneg, hψ_Apos,
    hψn_K₁, hψp_K₁, hψ_Kq, hψn_qpos, hψp_qneg⟩ :=
    exists_connecting_bumps hX φ₁ i₁₀ φq i_u i_s hf₁ hm_ne hy₁ hy₂ hφ₁_w hr₁_pos hr₁_lt_hit hr₁_T
      hy₁_at_x hiq_ne hiq_all hwu hws hr_q_pos hr_q_T hTq₁'_le hTq₁ hTq₂ hr_q_lt₁ hr_q_lt₂
      hKq_disj hK₁_stable hy₁_at_q hy₂_at_q
  obtain ⟨V₁, ρ₁, hρ₁_cd, hρ₁_Icc, hρ₁_one, _, hV₁_cd, hV₁_coord, hV₁_zero⟩ :=
    exists_chart_axis_field φ₁ i₁₀ hr₁_pos hr₁_T
  obtain ⟨V_q, ρ_q, hρq_cd, hρq_Icc, hρq_one, _, hVq_cd, hVq_coord, hVq_zero⟩ :=
    exists_chart_axis_field φq i_u hr_q_pos hr_q_T
  let V : (x : S) → TangentSpace (𝓡 2) x := fun x =>
    V₁ x + (ψ_neg x) • (-X x) + V_q x + (ψ_pos x) • X x
  have hV_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)) :=
    ((hV₁_cd.add_section (hψ_neg_cd.smul_section hX.contMDiff.neg_section)).add_section
      hVq_cd).add_section (hψ_pos_cd.smul_section hX.contMDiff)
  let p₁_ax : ℝ → S := chartAxis φ₁ i₁₀
  let pq_ax : ℝ → S := chartAxis φq i_u
  have hp₁_tgt := chart_axis_mem_target_m φ₁ i₁₀ hr₁_pos hr₁_T
  have hpq_tgt := chart_axis_mem_target_q φq i_u hr_q_pos hr_q_T
  let v₁ : ℝ → ℝ := fun x => ρ₁ (x ^ 2) + x * ψ_neg (p₁_ax x)
  have hv₁_cont : ContinuousOn v₁ (Icc (-(r₁ / 4)) (3 * r₁ / 4)) :=
    ((hρ₁_cd.continuous.comp (continuous_pow 2)).continuousOn).add
      (continuousOn_id.mul (hψ_neg_cd.continuous.comp_continuousOn
        (chart_axis_continuousOn φ₁ i₁₀ hp₁_tgt)))
  have hv₁_one : ∀ x ∈ Icc (-(r₁ / 4)) (r₁ / 4), v₁ x = 1 := fun x hx => by
    dsimp only [v₁]
    rw [hρ₁_one (x ^ 2) (by nlinarith only [hx.1, hx.2, hr₁_pos]), hψn_K₁ x hx]; ring
  have hv₁_pos : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4), 0 < v₁ x := fun x hx => by
    by_cases h1 : x ≤ r₁ / 4
    · rw [hv₁_one x ⟨hx.1, h1⟩]; exact zero_lt_one
    · push Not at h1
      by_cases h2 : x ≤ r₁ / 2
      · have hr1 := hρ₁_one (x ^ 2) (by nlinarith only [h1, h2, hr₁_pos])
        have hnn : 0 ≤ x * ψ_neg (p₁_ax x) :=
          mul_nonneg (by linarith only [h1, hr₁_pos]) (hψ_neg_Icc _).1
        dsimp only [v₁]; linarith only [hr1, hnn]
      · push Not at h2
        have hx_pos : 0 < x := by linarith only [h2, hr₁_pos]
        have ht_mem : T₁_in + Real.log (R_hit / x) ∈ Icc tq₁_half t₁_half := by
          constructor
          · have h1' : R_hit / (3 * r₁ / 4) ≤ R_hit / x :=
              div_le_div_of_nonneg_left hR_hit_pos.le hx_pos hx.2
            have hlog := Real.log_le_log (div_pos hR_hit_pos (by linarith only [hr₁_pos])) h1'
            dsimp only [t₁_34] at hTq₁'_lt
            linarith only [hlog, htq₁_half_lt_34, htq₁_34_lt, hTq₁'_lt]
          · have h2' : R_hit / x ≤ R_hit / (r₁ / 2) :=
              div_le_div_of_nonneg_left hR_hit_pos.le (by linarith only [hr₁_pos]) h2.le
            have hlog := Real.log_le_log (div_pos hR_hit_pos hx_pos) h2'
            dsimp only [t₁_half]; linarith only [hlog]
        have hψ1 : ψ_neg (p₁_ax x) = 1 := by
          dsimp only [p₁_ax, chartAxis]
          rw [← hy₁_at_x x hx_pos (by linarith only [hx.2, hr₁_pos, hr₁_lt_hit])]
          exact (hψ_Aneg _ ht_mem).1
        have hrb := (hρ₁_Icc (x ^ 2)).1
        dsimp only [v₁]; rw [hψ1, mul_one]; linarith only [hrb, hx_pos]
  have hV_axis₁ : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
      φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (p₁_ax x) (V (p₁_ax x))) =
        v₁ x • Pi.single i₁₀ (1 : ℝ) := fun x hx => by
    have hsrc : p₁_ax x ∈ φ₁.toChart.source := φ₁.toChart.map_target (hp₁_tgt x hx)
    have hK₁m : p₁_ax x ∈ φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) :=
      ⟨_, ⟨x • Pi.single i₁₀ (1 : ℝ), by
        rw [mem_closedBall_zero_iff, norm_smul_single, abs_le]
        constructor <;> linarith only [hx.1, hx.2, hr₁_pos], rfl⟩, rfl⟩
    have hVq0 : V_q (p₁_ax x) = 0 := chart_field_zero_off_ball φq hr_q_pos hVq_zero fun h =>
      hKq_disj.le_bot ⟨h, Or.inl (Or.inl hK₁m)⟩
    have hV_eq : V (p₁_ax x) = V₁ (p₁_ax x) + (ψ_neg (p₁_ax x)) • (-X (p₁_ax x)) := by
      dsimp only [V]; rw [hVq0, hψp_K₁ x hx, zero_smul, add_zero, add_zero]
    let dV₁ : E2 := mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (p₁_ax x) (V₁ (p₁_ax x))
    let dX : E2 := mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (p₁_ax x) (X (p₁_ax x))
    have hmf_eq : (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (p₁_ax x) (V (p₁_ax x)) : E2) =
        dV₁ + ψ_neg (p₁_ax x) • (-dX) := by
      rw [hV_eq, map_add, ContinuousLinearMap.map_smul, map_neg]; rfl
    rw [hmf_eq, map_add, map_smul, map_neg]
    dsimp only [dV₁, dX]
    rw [hV₁_coord _ hsrc, hφ₁ _ hsrc, φ₁.toChart.right_inv (hp₁_tgt x hx),
      LinearEquiv.apply_symm_apply, sum_sq_smul_single]
    ext i
    rcases hi₁_all i with hi | hi
    · rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.single_eq_same,
        hφ₁_w i₁₀, one_mul, v₁]; ring
    · rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Pi.single_eq_of_ne hi₁_ne.symm, hφ₁_w i₁₁, one_mul]; ring
  have hV_eq_negX : ∀ τ ∈ Ioo (-t₁_34) (-tq₁_34),
      V (hX.flow (-τ) y₁) = -(X (hX.flow (-τ) y₁)) := by
    intro τ hτ
    set s := -τ with hs_def
    have hs_mem : s ∈ Ioo tq₁_34 t₁_34 :=
      ⟨by linarith only [hs_def, hτ.2], by linarith only [hs_def, hτ.1]⟩
    have hs_A : s ∈ Icc tq₁_half t₁_half :=
      ⟨by linarith only [htq₁_half_lt_34, hs_mem.1], by linarith only [ht₁_34_lt_half, hs_mem.2]⟩
    have hV₁0 : V₁ (hX.flow s y₁) = 0 := by
      refine hV₁_zero _ ?_
      by_cases hsrc : hX.flow s y₁ ∈ φ₁.toChart.source
      · right
        have hstrict := hX.strictAnti_comp (hX.isMIntegralCurve_flow y₁)
          (reg_of_mem_unstable_inter_stable hX hq1 hy₁ hm₁_0)
        have hgt : f₁ (hX.flow t₁_34 y₁) < f₁ (hX.flow s y₁) := hstrict hs_mem.2
        have hval34 : f₁ (hX.flow t₁_34 y₁) = f₁ m₁ + 9 * r₁ ^ 2 / 32 := by
          rw [hy₁_at_x (3 * r₁ / 4) (by positivity) (by linarith only [hr₁_pos, hr₁_lt_hit]),
            chart_axis_eval_eq φ₁ i₁₀ (hp₁_tgt (3 * r₁ / 4)
              ⟨by linarith only [hr₁_pos], le_rfl⟩), hφ₁_w i₁₀]
          ring
        have hfq : f₁ (hX.flow s y₁) =
            f₁ m₁ + (2 : ℝ)⁻¹ * ∑ i, (φ₁.coord (φ₁.toChart (hX.flow s y₁)) i) ^ 2 := by
          rw [φ₁.eq_quadratic _ hsrc]
          congr 2; exact Finset.sum_congr rfl fun i _ => by rw [hφ₁_w i, one_mul]
        linarith only [hgt, hval34, hfq]
      · exact Or.inl hsrc
    have hVq0 : V_q (hX.flow s y₁) = 0 := by
      by_cases hleT : Tq₁' ≤ s
      · exact chart_field_zero_off_ball φq hr_q_pos hVq_zero fun h =>
          hKq_disj.le_bot ⟨h, Or.inl (Or.inr ⟨s, ⟨hleT, hs_A.2⟩, rfl⟩)⟩
      · push Not at hleT
        refine hVq_zero _ (Or.inr ?_)
        have hs_le : s ≤ Tq₁ := hleT.le.trans hTq₁'_le
        have hu_eq : φq.coord (φq.toChart (hX.flow s y₁)) i_u =
            Real.exp (s - tq₁_34) * (-(3 * r_q / 4)) := by
          have h1 := (hTq₁ tq₁_34 (htq₁_34_lt.le.trans hTq₁'_le)).2.2.2 s hs_le
          rw [hy₁_at_q (3 * r_q / 4) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₁]),
            φq.toChart.right_inv (hpq_tgt (-(3 * r_q / 4)) ⟨le_rfl, by linarith only [hr_q_pos]⟩),
            LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one] at h1
          exact h1
        have hgt1 : 1 < Real.exp (s - tq₁_34) :=
          Real.one_lt_exp_iff.2 (by linarith only [hs_mem.1])
        have hi : (φq.coord (φq.toChart (hX.flow s y₁)) i_u) ^ 2 ≤
            ∑ j, (φq.coord (φq.toChart (hX.flow s y₁)) j) ^ 2 :=
          Finset.single_le_sum (f := fun j => (φq.coord (φq.toChart (hX.flow s y₁)) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i_u)
        rw [hu_eq, mul_pow] at hi
        have hexp : 1 < Real.exp (s - tq₁_34) ^ 2 := by nlinarith only [hgt1]
        nlinarith only [hi, hexp, sq_pos_of_pos hr_q_pos]
    dsimp only [V]
    rw [hV₁0, hVq0, (hψ_Aneg s hs_A).1, (hψ_Aneg s hs_A).2, zero_add, one_smul, add_zero,
      zero_smul, add_zero]
  let v_q : ℝ → ℝ := fun u => ρ_q (u ^ 2) + (-u) * ψ_neg (pq_ax u) + u * ψ_pos (pq_ax u)
  have hvq_cont : ContinuousOn v_q (Icc (-(3 * r_q / 4)) (3 * r_q / 4)) := by
    have hpq_c := chart_axis_continuousOn φq i_u hpq_tgt
    exact (((hρq_cd.continuous.comp (continuous_pow 2)).continuousOn).add
      (continuousOn_id.neg.mul (hψ_neg_cd.continuous.comp_continuousOn hpq_c))).add
      (continuousOn_id.mul (hψ_pos_cd.continuous.comp_continuousOn hpq_c))
  have hvq_one : ∀ u ∈ Icc (-(r_q / 4)) (r_q / 4), v_q u = 1 := fun u hu => by
    dsimp only [v_q]
    rw [hρq_one (u ^ 2) (by nlinarith only [hu.1, hu.2, hr_q_pos]),
      (hψ_Kq u hu).1, (hψ_Kq u hu).2]; ring
  have hvq_pos : ∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4), 0 < v_q u := fun u hu => by
    have hψn_nn : 0 ≤ (-u) * ψ_neg (pq_ax u) := by
      rcases le_or_gt 0 u with hu_nn | hu_neg
      · rw [hψn_qpos u ⟨hu_nn, hu.2⟩, mul_zero]
      · exact mul_nonneg (by linarith only [hu_neg]) (hψ_neg_Icc _).1
    have hψp_nn : 0 ≤ u * ψ_pos (pq_ax u) := by
      rcases le_or_gt u 0 with hu_np | hu_pos
      · rw [hψp_qneg u ⟨hu.1, hu_np⟩, mul_zero]
      · exact mul_nonneg hu_pos.le (hψ_pos_Icc _).1
    have hrb_nn := (hρq_Icc (u ^ 2)).1
    by_cases hmid : |u| ≤ r_q / 2
    · have hr1 := hρq_one (u ^ 2)
        (by have := sq_abs u; nlinarith only [this, hmid, abs_nonneg u, hr_q_pos])
      dsimp only [v_q]; linarith only [hr1, hψn_nn, hψp_nn]
    · push Not at hmid
      rcases lt_or_ge u 0 with hu_neg | hu_nn
      · have hu_le : u ≤ -(r_q / 2) := by
          rw [abs_of_neg hu_neg] at hmid; linarith only [hmid]
        have ht_mem : Tq₁' + Real.log ((-u) / u₁_base) ∈ Icc tq₁_half t₁_half := by
          constructor
          · have hle : r_q / 2 / u₁_base ≤ (-u) / u₁_base :=
              div_le_div_of_nonneg_right (by linarith only [hu_le]) hu₁_base_pos.le
            have hlog := Real.log_le_log (by positivity) hle
            dsimp only [tq₁_half]; linarith only [hlog]
          · have hle : (-u) / u₁_base ≤ 3 * r_q / 4 / u₁_base :=
              div_le_div_of_nonneg_right (by linarith only [hu.1]) hu₁_base_pos.le
            have hlog := Real.log_le_log (div_pos (by linarith only [hu_neg]) hu₁_base_pos) hle
            have h34 : Tq₁' + Real.log ((-u) / u₁_base) ≤ tq₁_34 := by
              dsimp only [tq₁_34]; linarith only [hlog]
            have hT : Tq₁' < t₁_34 := hTq₁'_lt
            linarith only [h34, htq₁_34_lt, hT, ht₁_34_lt_half]
        have h1 : ψ_neg (pq_ax u) = 1 := by
          have hpt := hy₁_at_q (-u) (by linarith only [hu_neg])
            (by linarith only [hu.1, hr_q_pos, hr_q_lt₁])
          rw [neg_neg] at hpt
          dsimp only [pq_ax, chartAxis]; rw [← hpt]; exact (hψ_Aneg _ ht_mem).1
        dsimp only [v_q]; rw [h1, mul_one]; linarith only [hrb_nn, hu_neg, hψp_nn]
      · have hu_ge : r_q / 2 ≤ u := by
          rw [abs_of_nonneg hu_nn] at hmid; linarith only [hmid]
        have ht_mem : Tq₂ + Real.log (u / u₂_base) ∈ Icc tq₂_half t_R := by
          constructor
          · have hle : r_q / 2 / u₂_base ≤ u / u₂_base :=
              div_le_div_of_nonneg_right hu_ge hu₂_base_pos.le
            have hlog := Real.log_le_log (by positivity) hle
            dsimp only [tq₂_half]; linarith only [hlog]
          · have hle : u / u₂_base ≤ 3 * r_q / 4 / u₂_base :=
              div_le_div_of_nonneg_right hu.2 hu₂_base_pos.le
            have hlog := Real.log_le_log
              (div_pos (by linarith only [hu_ge, hr_q_pos]) hu₂_base_pos) hle
            have h34 : Tq₂ + Real.log (u / u₂_base) ≤ tq₂_34 := by
              dsimp only [tq₂_34]; linarith only [hlog]
            linarith only [h34, htq₂_34_lt, ht_R_gt]
        have h1 : ψ_pos (pq_ax u) = 1 := by
          dsimp only [pq_ax, chartAxis]
          rw [← hy₂_at_q u (by linarith only [hu_ge, hr_q_pos])
            (by linarith only [hu.2, hr_q_pos, hr_q_lt₂])]
          exact (hψ_Apos _ ht_mem).1
        dsimp only [v_q]; rw [h1, mul_one]; linarith only [hrb_nn, hu_ge, hr_q_pos, hψn_nn]
  have hV_axis_q : ∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4),
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart (pq_ax u) (V (pq_ax u))) =
        v_q u • Pi.single i_u (1 : ℝ) := fun u hu => by
    have hsrc : pq_ax u ∈ φq.toChart.source := φq.toChart.map_target (hpq_tgt u hu)
    have hKqm : pq_ax u ∈ φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q) :=
      ⟨_, ⟨u • Pi.single i_u (1 : ℝ), by
        rw [mem_closedBall_zero_iff, norm_smul_single, abs_le]
        constructor <;> linarith only [hu.1, hu.2, hr_q_pos], rfl⟩, rfl⟩
    have hV₁0 : V₁ (pq_ax u) = 0 := chart_field_zero_off_ball φ₁ hr₁_pos hV₁_zero fun h =>
      hKq_disj.le_bot ⟨hKqm, Or.inl (Or.inl h)⟩
    have hV_eq : V (pq_ax u) =
        (ψ_neg (pq_ax u)) • (-X (pq_ax u)) + V_q (pq_ax u) + (ψ_pos (pq_ax u)) • X (pq_ax u) := by
      dsimp only [V]; rw [hV₁0, zero_add]
    let dVq : E2 := mfderiv (𝓡 2) (𝓡 2) φq.toChart (pq_ax u) (V_q (pq_ax u))
    let dX : E2 := mfderiv (𝓡 2) (𝓡 2) φq.toChart (pq_ax u) (X (pq_ax u))
    have hmf_eq : (mfderiv (𝓡 2) (𝓡 2) φq.toChart (pq_ax u) (V (pq_ax u)) : E2) =
        ψ_neg (pq_ax u) • (-dX) + dVq + ψ_pos (pq_ax u) • dX := by
      rw [hV_eq, map_add, map_add, ContinuousLinearMap.map_smul, map_neg,
        ContinuousLinearMap.map_smul]; rfl
    rw [hmf_eq, map_add, map_add, map_smul, map_neg, map_smul]
    dsimp only [dVq, dX]
    rw [hVq_coord _ hsrc, hφq _ hsrc, φq.toChart.right_inv (hpq_tgt u hu),
      LinearEquiv.apply_symm_apply, sum_sq_smul_single]
    ext i
    rcases hiq_all i with hi | hi
    · rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.single_eq_same,
        hwu, v_q]; ring
    · rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Pi.single_eq_of_ne hiq_ne.symm, hws]; ring
  have hV_eq_posX : ∀ τ ∈ Ioc tq₂_34 t_R, V (hX.flow τ y₂) = X (hX.flow τ y₂) := by
    intro τ hτ
    have hτ_A : τ ∈ Icc tq₂_half t_R := ⟨by linarith only [htq₂_half_lt_34, hτ.1], hτ.2⟩
    have hV₁0 : V₁ (hX.flow τ y₂) = 0 := chart_field_zero_off_ball φ₁ hr₁_pos hV₁_zero fun h =>
      hm_ne (tendsto_nhds_unique (Flow.mem_stableSet.1 (hK₁_stable h))
        (Flow.mem_stableSet.1 (Flow.isInvariant_stableSet hX.flow m₂ τ hy₂.2)))
    have hVq0 : V_q (hX.flow τ y₂) = 0 := by
      by_cases hgeT : Tq₂ ≤ τ
      · exact chart_field_zero_off_ball φq hr_q_pos hVq_zero fun h =>
          hKq_disj.le_bot ⟨h, Or.inr ⟨τ, ⟨hgeT, hτ.2⟩, rfl⟩⟩
      · push Not at hgeT
        refine hVq_zero _ (Or.inr ?_)
        have hu_eq : φq.coord (φq.toChart (hX.flow τ y₂)) i_u =
            Real.exp (τ - tq₂_34) * (3 * r_q / 4) := by
          have h1 := (hTq₂ tq₂_34 htq₂_34_lt.le).2.2.2 τ hgeT.le
          rw [hy₂_at_q (3 * r_q / 4) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₂]),
            φq.toChart.right_inv (hpq_tgt (3 * r_q / 4) ⟨by linarith only [hr_q_pos], le_rfl⟩),
            LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one] at h1
          exact h1
        have hgt1 : 1 < Real.exp (τ - tq₂_34) :=
          Real.one_lt_exp_iff.2 (by linarith only [hτ.1])
        have hi : (φq.coord (φq.toChart (hX.flow τ y₂)) i_u) ^ 2 ≤
            ∑ j, (φq.coord (φq.toChart (hX.flow τ y₂)) j) ^ 2 :=
          Finset.single_le_sum (f := fun j => (φq.coord (φq.toChart (hX.flow τ y₂)) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i_u)
        rw [hu_eq, mul_pow] at hi
        have hexp : 1 < Real.exp (τ - tq₂_34) ^ 2 := by nlinarith only [hgt1]
        nlinarith only [hi, hexp, sq_pos_of_pos hr_q_pos]
    dsimp only [V]
    rw [hV₁0, hVq0, (hψ_Apos τ hτ_A).2, (hψ_Apos τ hτ_A).1, zero_smul, zero_add, add_zero,
      zero_add, one_smul]
  exact ⟨f₁, X, hX, q, m₁, m₂, y₁, y₂, φ₁, i₁₀, i₁₁, r₁, R_hit, T₁_in, φq, i_u, i_s, r_q,
    Tq₁', Tq₂, t_R, u₁_base, u₂_base, V, hV_cd, v₁, v_q,
    hf₁, hcnt, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_0, hm_ne, hmq, hy₁, hy₂,
    hi₁_ne, hi₁_all, hφ₁_w, hr₁_pos, hr₁_lt_hit, hr₁_T, hy₁_at_x,
    hiq_ne, hiq_all, hwu, hws, hr_q_pos, hr_q_T, hr_q_lt₁, hr_q_lt₂,
    hTq₁'_lt, ht_R_gt, hf_tR, hy₁_at_q, hy₂_at_q, hK₁_stable,
    hv₁_cont, hv₁_one, hv₁_pos, hV_axis₁, hvq_cont, hvq_one, hvq_pos, hV_axis_q,
    hV_eq_negX, hV_eq_posX⟩

private theorem exists_connecting_arc_segments
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f₁ : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f₁ X)
    {q m₁ y₁ y₂ : S}
    (φ₁ : MorseChart E2 f₁ m₁) (i₁₀ : Fin (finrank ℝ E2)) {r₁ R_hit T₁_in : ℝ}
    (φq : MorseChart E2 f₁ q) (i_u : Fin (finrank ℝ E2))
    {r_q Tq₁' Tq₂ t_R u₁_base u₂_base : ℝ}
    {V : (x : S) → TangentSpace (𝓡 2) x}
    (hV₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
    {v₁ v_q : ℝ → ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt_hit : r₁ < R_hit)
    (hr₁_T : ∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target)
    (hy₁_at_x : ∀ x : ℝ, 0 < x → x ≤ R_hit →
      hX.flow (T₁_in + Real.log (R_hit / x)) y₁ =
        φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ))))
    (hr_q_pos : 0 < r_q) (hr_q_T : ∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target)
    (hr_q_lt₁ : r_q < u₁_base) (hr_q_lt₂ : r_q < u₂_base)
    (hTq₁'_lt : Tq₁' < T₁_in + Real.log (R_hit / (3 * r₁ / 4))) (ht_R_gt : Tq₂ < t_R)
    (hy₁_at_q : ∀ c : ℝ, 0 < c → c < u₁_base →
      hX.flow (Tq₁' + Real.log (c / u₁_base)) y₁ =
        φq.toChart.symm (φq.coord.symm ((-c) • Pi.single i_u (1 : ℝ))))
    (hy₂_at_q : ∀ c : ℝ, 0 < c → c < u₂_base →
      hX.flow (Tq₂ + Real.log (c / u₂_base)) y₂ =
        φq.toChart.symm (φq.coord.symm (c • Pi.single i_u (1 : ℝ))))
    (hv₁_cont : ContinuousOn v₁ (Icc (-(r₁ / 4)) (3 * r₁ / 4)))
    (hv₁_one : ∀ x ∈ Icc (-(r₁ / 4)) (r₁ / 4), v₁ x = 1)
    (hv₁_pos : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4), 0 < v₁ x)
    (hV_axis₁ : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
      φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart
          (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ))))
          (V (φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))))) =
        v₁ x • Pi.single i₁₀ (1 : ℝ))
    (hvq_cont : ContinuousOn v_q (Icc (-(3 * r_q / 4)) (3 * r_q / 4)))
    (hvq_one : ∀ u ∈ Icc (-(r_q / 4)) (r_q / 4), v_q u = 1)
    (hvq_pos : ∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4), 0 < v_q u)
    (hV_axis_q : ∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4),
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart
          (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ))))
          (V (φq.toChart.symm (φq.coord.symm (u • Pi.single i_u (1 : ℝ)))))) =
        v_q u • Pi.single i_u (1 : ℝ))
    (hV_eq_negX : ∀ τ ∈ Ioo (-(T₁_in + Real.log (R_hit / (3 * r₁ / 4))))
        (-(Tq₁' + Real.log (3 * r_q / 4 / u₁_base))),
      V (hX.flow (-τ) y₁) = -(X (hX.flow (-τ) y₁)))
    (hV_eq_posX : ∀ τ ∈ Ioc (Tq₂ + Real.log (3 * r_q / 4 / u₂_base)) t_R,
      V (hX.flow τ y₂) = X (hX.flow τ y₂)) :
    ∃ (L₁_tr : ℝ) (ξ₁ : ℝ → ℝ) (L_qL : ℝ) (ξ_qL : ℝ → ℝ) (t_q : ℝ)
      (L_qR : ℝ) (ξ_qR : ℝ → ℝ) (b₀ : ℝ),
      let α : ℝ → S := fun t =>
        globalFlow V hV₁ (isCompleteVectorField_of_compactSpace hV₁) t m₁
      let t₁_34 : ℝ := T₁_in + Real.log (R_hit / (3 * r₁ / 4))
      let tq₁_34 : ℝ := Tq₁' + Real.log (3 * r_q / 4 / u₁_base)
      let tq₂_34 : ℝ := Tq₂ + Real.log (3 * r_q / 4 / u₂_base)
      0 < L₁_tr ∧ 0 < t₁_34 - tq₁_34 ∧ 0 < L_qL ∧ 0 < L_qR ∧ 0 < t_R - tq₂_34 ∧
      t_q = r₁ / 4 + L₁_tr + (t₁_34 - tq₁_34) + L_qL + r_q / 4 ∧
      b₀ = t_q + r_q / 4 + L_qR + (t_R - tq₂_34) ∧
      (∀ s ∈ Icc 0 L₁_tr, ξ₁ s ∈ Icc (r₁ / 4) (3 * r₁ / 4)) ∧
      (∀ s ∈ Icc 0 L_qL, ξ_qL s ∈ Icc (-(3 * r_q / 4)) (-(r_q / 4))) ∧
      (∀ s ∈ Icc 0 L_qR, ξ_qR s ∈ Icc (r_q / 4) (3 * r_q / 4)) ∧
      (∀ t ∈ Icc (-(r₁ / 4)) (r₁ / 4),
        α t = φ₁.toChart.symm (φ₁.coord.symm (t • Pi.single i₁₀ (1 : ℝ)))) ∧
      (∀ s ∈ Icc 0 L₁_tr,
        α (r₁ / 4 + s) = φ₁.toChart.symm (φ₁.coord.symm (ξ₁ s • Pi.single i₁₀ (1 : ℝ)))) ∧
      (∀ s ∈ Icc 0 (t₁_34 - tq₁_34), α (r₁ / 4 + L₁_tr + s) = hX.flow (t₁_34 - s) y₁) ∧
      (∀ s ∈ Icc 0 L_qL,
        α (r₁ / 4 + L₁_tr + (t₁_34 - tq₁_34) + s) =
          φq.toChart.symm (φq.coord.symm (ξ_qL s • Pi.single i_u (1 : ℝ)))) ∧
      (∀ t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4),
        α t = φq.toChart.symm (φq.coord.symm ((t - t_q) • Pi.single i_u (1 : ℝ)))) ∧
      (∀ s ∈ Icc 0 L_qR,
        α (t_q + r_q / 4 + s) =
          φq.toChart.symm (φq.coord.symm (ξ_qR s • Pi.single i_u (1 : ℝ)))) ∧
      (∀ s ∈ Icc 0 (t_R - tq₂_34),
        α (t_q + r_q / 4 + L_qR + s) = hX.flow (tq₂_34 + s) y₂) := by
  classical
  have hu₁_base_pos : 0 < u₁_base := by linarith only [hr_q_pos, hr_q_lt₁]
  have hu₂_base_pos : 0 < u₂_base := by linarith only [hr_q_pos, hr_q_lt₂]
  set t₁_34 := T₁_in + Real.log (R_hit / (3 * r₁ / 4))
  set tq₁_34 := Tq₁' + Real.log (3 * r_q / 4 / u₁_base)
  set tq₂_34 := Tq₂ + Real.log (3 * r_q / 4 / u₂_base)
  have htq₁_34_lt : tq₁_34 < Tq₁' := by
    have : Real.log (3 * r_q / 4 / u₁_base) < 0 :=
      Real.log_neg (by positivity)
        ((div_lt_one hu₁_base_pos).2 (by linarith only [hr_q_pos, hr_q_lt₁]))
    dsimp only [tq₁_34]; linarith only [this]
  have htq₂_34_lt : tq₂_34 < Tq₂ := by
    have : Real.log (3 * r_q / 4 / u₂_base) < 0 :=
      Real.log_neg (by positivity)
        ((div_lt_one hu₂_base_pos).2 (by linarith only [hr_q_pos, hr_q_lt₂]))
    dsimp only [tq₂_34]; linarith only [this]
  set cV := isCompleteVectorField_of_compactSpace hV₁
  set α : ℝ → S := fun t => globalFlow V hV₁ cV t m₁
  let p₁_ax : ℝ → S := chartAxis φ₁ i₁₀
  let pq_ax : ℝ → S := chartAxis φq i_u
  have hp₁_tgt := chart_axis_mem_target_m φ₁ i₁₀ hr₁_pos hr₁_T
  have hpq_tgt := chart_axis_mem_target_q φq i_u hr_q_pos hr_q_T
  -- Segment 1: `t ∈ [-r₁ / 4, r₁ / 4]`.
  have hα_seg1 : ∀ t ∈ Icc (-(r₁ / 4)) (r₁ / 4), α t = p₁_ax t :=
    globalFlow_axis_unit_speed φ₁ (by positivity : 0 < r₁ / 4)
      (fun x hx => hp₁_tgt x ⟨hx.1, by linarith only [hx.2, hr₁_pos]⟩) hV₁ fun x hx => by
        rw [hV_axis₁ x ⟨hx.1.le, by linarith only [hx.2, hr₁_pos]⟩,
          hv₁_one x (Ioo_subset_Icc_self hx), one_smul]
  -- Segment 2: `x ∈ [r₁ / 4, 3 r₁ / 4]`.
  obtain ⟨L₁_tr, ξ₁, hL₁_pos, _, _, _, hξ₁_end, hξ₁_mem, hξ₁_flow⟩ :=
    globalFlow_axis_reparam φ₁ (by linarith only [hr₁_pos] : r₁ / 4 < 3 * r₁ / 4)
      (hv₁_cont.mono fun x hx => ⟨by linarith only [hx.1, hr₁_pos], hx.2⟩)
      (fun x hx => hv₁_pos x ⟨by linarith only [hx.1, hr₁_pos], hx.2⟩)
      (fun x hx => hp₁_tgt x ⟨by linarith only [hx.1, hr₁_pos], hx.2⟩)
      hV₁ (fun x hx => hV_axis₁ x ⟨by linarith only [hx.1, hr₁_pos], hx.2⟩)
  set t₁_end := r₁ / 4 + L₁_tr with ht₁_end_def
  have hα_seg2 : ∀ s ∈ Icc 0 L₁_tr, α (r₁ / 4 + s) = p₁_ax (ξ₁ s) := fun s hs => by
    have hst : globalFlow V hV₁ cV (r₁ / 4) m₁ = p₁_ax (r₁ / 4) :=
      hα_seg1 (r₁ / 4) ⟨by linarith only [hr₁_pos], le_rfl⟩
    dsimp only [α]
    rw [add_comm, (globalFlow V hV₁ cV).map_add, hst]
    exact hξ₁_flow s hs
  -- Segment 3: `-X` along `γ₁` from `t₁_34` back to `tq₁_34`.
  set L_neg := t₁_34 - tq₁_34 with hL_neg_def
  have hL_neg_pos : 0 < L_neg := by
    have hT : Tq₁' < t₁_34 := hTq₁'_lt
    linarith only [hL_neg_def, htq₁_34_lt, hT]
  set t_neg_end := t₁_end + L_neg with ht_neg_end_def
  have hα_seg3 : ∀ s ∈ Icc 0 L_neg, α (t₁_end + s) = hX.flow (t₁_34 - s) y₁ := fun s hs => by
    have hX1 : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 2) S)) :=
      hX.contMDiff.of_le (by simp)
    have hflow_X : ∀ t, (globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun t y₁ =
        hX.flow t y₁ := fun t => by
      show globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1) t y₁ = hX.flow t y₁
      rw [hX.flow_apply, globalFlow_apply]
    have hseg := globalFlow_eq_neg_of_eqOn_Ioo hX1 hV₁ (t₀ := -t₁_34) (t₁ := -tq₁_34)
      (by linarith only [hL_neg_def, hL_neg_pos]) y₁
      (fun τ hτ => by rw [hflow_X (-τ)]; exact hV_eq_negX τ hτ)
      (s - t₁_34) ⟨by linarith only [hs.1], by linarith only [hL_neg_def, hs.2]⟩
    change globalFlow V hV₁ cV (s - t₁_34 - -t₁_34)
        ((globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun (- -t₁_34) y₁) =
      (globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun (-(s - t₁_34)) y₁ at hseg
    rw [hflow_X, hflow_X, neg_neg, sub_neg_eq_add, show s - t₁_34 + t₁_34 = s by ring,
      show -(s - t₁_34) = t₁_34 - s by ring] at hseg
    have hstart : α t₁_end = hX.flow t₁_34 y₁ := by
      rw [ht₁_end_def, hα_seg2 L₁_tr ⟨hL₁_pos.le, le_rfl⟩, hξ₁_end,
        hy₁_at_x (3 * r₁ / 4) (by positivity) (by linarith only [hr₁_pos, hr₁_lt_hit])]
    dsimp only [α]
    rw [add_comm, (globalFlow V hV₁ cV).map_add]
    change globalFlow V hV₁ cV s (α t₁_end) = _
    rw [hstart]; exact hseg
  -- Segment 4: `u ∈ [-3 r_q / 4, -r_q / 4]`.
  obtain ⟨L_qL, ξ_qL, hLqL_pos, _, _, _, hξqL_end, hξqL_mem, hξqL_flow⟩ :=
    globalFlow_axis_reparam φq (by linarith only [hr_q_pos] : -(3 * r_q / 4) < -(r_q / 4))
      (hvq_cont.mono fun u hu => ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩)
      (fun u hu => hvq_pos u ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩)
      (fun u hu => hpq_tgt u ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩)
      hV₁ (fun u hu => hV_axis_q u ⟨hu.1, by linarith only [hu.2, hr_q_pos]⟩)
  set t_qL_end := t_neg_end + L_qL with ht_qL_end_def
  have hα_seg4 : ∀ s ∈ Icc 0 L_qL, α (t_neg_end + s) = pq_ax (ξ_qL s) := fun s hs => by
    have hstart : α t_neg_end = pq_ax (-(3 * r_q / 4)) := by
      rw [ht_neg_end_def, hα_seg3 L_neg ⟨hL_neg_pos.le, le_rfl⟩,
        show t₁_34 - L_neg = tq₁_34 by rw [hL_neg_def]; ring]
      exact hy₁_at_q (3 * r_q / 4) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₁])
    dsimp only [α]
    rw [add_comm, (globalFlow V hV₁ cV).map_add]
    change globalFlow V hV₁ cV s (α t_neg_end) = _
    rw [hstart]; exact hξqL_flow s hs
  -- Segment 5: `t ∈ [t_q - r_q / 4, t_q + r_q / 4]`.
  set t_q := t_qL_end + r_q / 4 with ht_q_def
  have hα_seg5 : ∀ t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4), α t = pq_ax (t - t_q) := by
    have hIcc : ∀ u ∈ Icc (-(r_q / 4)) (r_q / 4), globalFlow V hV₁ cV u q = pq_ax u :=
      globalFlow_axis_unit_speed φq (by positivity : 0 < r_q / 4)
        (fun u hu => hpq_tgt u ⟨by linarith only [hu.1, hr_q_pos],
          by linarith only [hu.2, hr_q_pos]⟩) hV₁ fun u hu => by
          rw [hV_axis_q u ⟨by linarith only [hu.1, hr_q_pos], by linarith only [hu.2, hr_q_pos]⟩,
            hvq_one u (Ioo_subset_Icc_self hu), one_smul]
    have hq_from_left : globalFlow V hV₁ cV (-(r_q / 4)) q = α t_qL_end := by
      rw [hIcc (-(r_q / 4)) ⟨le_rfl, by linarith only [hr_q_pos]⟩, ht_qL_end_def,
        hα_seg4 L_qL ⟨hLqL_pos.le, le_rfl⟩, hξqL_end]
    have hα_tq : α t_q = q := by
      dsimp only [α]
      rw [ht_q_def, add_comm, (globalFlow V hV₁ cV).map_add]
      change globalFlow V hV₁ cV (r_q / 4) (α t_qL_end) = q
      rw [← hq_from_left, ← (globalFlow V hV₁ cV).map_add, add_neg_cancel,
        (globalFlow V hV₁ cV).map_zero_apply]
    intro t ht
    dsimp only [α]
    conv_lhs => rw [show t = (t - t_q) + t_q by ring]
    rw [(globalFlow V hV₁ cV).map_add]
    change globalFlow V hV₁ cV (t - t_q) (α t_q) = _
    rw [hα_tq]
    exact hIcc (t - t_q) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  -- Segment 6: `u ∈ [r_q / 4, 3 r_q / 4]`.
  obtain ⟨L_qR, ξ_qR, hLqR_pos, _, _, _, hξqR_end, hξqR_mem, hξqR_flow⟩ :=
    globalFlow_axis_reparam φq (by linarith only [hr_q_pos] : r_q / 4 < 3 * r_q / 4)
      (hvq_cont.mono fun u hu => ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩)
      (fun u hu => hvq_pos u ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩)
      (fun u hu => hpq_tgt u ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩)
      hV₁ (fun u hu => hV_axis_q u ⟨by linarith only [hu.1, hr_q_pos], hu.2⟩)
  set t_qR_end := t_q + r_q / 4 + L_qR with ht_qR_end_def
  have hα_seg6 : ∀ s ∈ Icc 0 L_qR, α (t_q + r_q / 4 + s) = pq_ax (ξ_qR s) := fun s hs => by
    have hstart : α (t_q + r_q / 4) = pq_ax (r_q / 4) := by
      simpa using hα_seg5 (t_q + r_q / 4) ⟨by linarith only [hr_q_pos], le_rfl⟩
    dsimp only [α]
    rw [add_comm, (globalFlow V hV₁ cV).map_add]
    change globalFlow V hV₁ cV s (α (t_q + r_q / 4)) = _
    rw [hstart]; exact hξqR_flow s hs
  -- Segment 7: `+X` along `γ₂` from `tq₂_34` to `t_R`.
  set L_pos := t_R - tq₂_34 with hL_pos_def
  have hL_pos_pos : 0 < L_pos := by linarith only [hL_pos_def, htq₂_34_lt, ht_R_gt]
  set b₀ := t_qR_end + L_pos with hb₀_def
  have hα_seg7 : ∀ s ∈ Icc 0 L_pos, α (t_qR_end + s) = hX.flow (tq₂_34 + s) y₂ := fun s hs => by
    have hX1 : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 2) S)) :=
      hX.contMDiff.of_le (by simp)
    have hflow_X : ∀ t, (globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun t y₂ =
        hX.flow t y₂ := fun t => by
      show globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1) t y₂ = hX.flow t y₂
      rw [hX.flow_apply, globalFlow_apply]
    have hseg := globalFlow_eq_of_eqOn_Ioo hX1 hV₁ (t₀ := tq₂_34) (t₁ := t_R)
      (by linarith only [hL_pos_def, hL_pos_pos]) y₂
      (fun τ hτ => by rw [hflow_X τ]; exact hV_eq_posX τ ⟨hτ.1, hτ.2.le⟩)
      (tq₂_34 + s) ⟨by linarith only [hs.1], by linarith only [hL_pos_def, hs.2]⟩
    change globalFlow V hV₁ cV (tq₂_34 + s - tq₂_34)
        ((globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun tq₂_34 y₂) =
      (globalFlow X hX1 (isCompleteVectorField_of_compactSpace hX1)).toFun (tq₂_34 + s) y₂ at hseg
    rw [hflow_X, hflow_X, add_sub_cancel_left] at hseg
    have hstart : α t_qR_end = hX.flow tq₂_34 y₂ := by
      rw [ht_qR_end_def, hα_seg6 L_qR ⟨hLqR_pos.le, le_rfl⟩, hξqR_end]
      exact (hy₂_at_q (3 * r_q / 4) (by positivity) (by linarith only [hr_q_pos, hr_q_lt₂])).symm
    dsimp only [α]
    rw [add_comm, (globalFlow V hV₁ cV).map_add]
    change globalFlow V hV₁ cV s (α t_qR_end) = _
    rw [hstart]; exact hseg
  exact ⟨L₁_tr, ξ₁, L_qL, ξ_qL, t_q, L_qR, ξ_qR, b₀,
    hL₁_pos, hL_neg_pos, hLqL_pos, hLqR_pos, hL_pos_pos, rfl, rfl,
    hξ₁_mem, hξqL_mem, hξqR_mem, hα_seg1, hα_seg2, hα_seg3, hα_seg4, hα_seg5, hα_seg6, hα_seg7⟩

/-- Given a Morse function `f` on a compact connected smooth 2-manifold `S` with at least two
index-`0` critical points, there exist a Morse function `f₁` with identical critical counts,
a minimum `m₁` and saddle `q`, aligned Morse charts `φ₁` at `m₁` and `φq` at `q`, and a smooth
vector field `V` whose integral curve `α(t) = globalFlow V t m₁` runs injectively on `[a₀, b₀]`
from `a₀ = -r₁ / 4 < 0` through `m₁` (`t = 0`) and `q` (`t = t_q`) to `b₀` (`f₁ (α b₀) < f₁ m₁`),
coinciding with the coordinate axes near `m₁` and `q` and having strictly signed derivative of
`f₁ ∘ α` on every regular subinterval. -/
public theorem exists_connecting_arc
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (m₁ q : S)
      (φ₁ : MorseChart (EuclideanSpace ℝ (Fin 2)) f₁ m₁)
      (i₁₀ i₁₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (r₁ : ℝ)
      (φq : MorseChart (EuclideanSpace ℝ (Fin 2)) f₁ q)
      (i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (r_q : ℝ)
      (V : (x : S) → TangentSpace (𝓡 2) x)
      (hV : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
      (a₀ t_q b₀ : ℝ),
      IsMorse (𝓡 2) f₁ ∧
      (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧ m₁ ≠ q ∧
      i₁₀ ≠ i₁₁ ∧ (∀ i, i = i₁₀ ∨ i = i₁₁) ∧ (∀ i, φ₁.weight i = 1) ∧
      0 < r₁ ∧ (∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target) ∧
      i_u ≠ i_s ∧ (∀ i, i = i_u ∨ i = i_s) ∧ φq.weight i_u = -1 ∧ φq.weight i_s = 1 ∧
      0 < r_q ∧ (∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target) ∧
      a₀ = -(r₁ / 4) ∧ r₁ / 4 < t_q - r_q / 4 ∧ t_q + r_q / 4 < b₀ ∧
      (let α : ℝ → S := fun t =>
        globalFlow V (hV.of_le (by simp))
          (isCompleteVectorField_of_compactSpace (hV.of_le (by simp))) t m₁
      InjOn α (Icc a₀ b₀) ∧
      (∀ t ∈ Icc (-(r₁ / 4)) (r₁ / 4),
        α t = φ₁.toChart.symm (φ₁.coord.symm (t • Pi.single i₁₀ (1 : ℝ)))) ∧
      (∀ t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4),
        α t = φq.toChart.symm (φq.coord.symm ((t - t_q) • Pi.single i_u (1 : ℝ)))) ∧
      f₁ (α b₀) < f₁ m₁ ∧ f₁ m₁ < f₁ (α a₀) ∧
      (∀ t ∈ Icc a₀ b₀,
        (t < 0 → deriv (f₁ ∘ α) t < 0) ∧
        (0 < t → t < t_q → 0 < deriv (f₁ ∘ α) t) ∧
        (t_q < t → deriv (f₁ ∘ α) t < 0)) ∧
      (∀ t ∈ Icc a₀ b₀, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α t) = 0 ↔ t = 0 ∨ t = t_q) ∧
      φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁ (V m₁)) = Pi.single i₁₀ 1 ∧
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart q (V q)) = Pi.single i_u 1) := by
  classical
  obtain ⟨f₁, X, hX, q, m₁, m₂, y₁, y₂, φ₁, i₁₀, i₁₁, r₁, R_hit, T₁_in, φq, i_u, i_s, r_q,
    Tq₁', Tq₂, t_R, u₁_base, u₂_base, V, hV_cd, v₁, v_q,
    hf₁, hcnt, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_0, hm_ne, hmq, hy₁, hy₂,
    hi₁_ne, hi₁_all, hφ₁_w, hr₁_pos, hr₁_lt_hit, hr₁_T, hy₁_at_x,
    hiq_ne, hiq_all, hwu, hws, hr_q_pos, hr_q_T, hr_q_lt₁, hr_q_lt₂,
    hTq₁'_lt, ht_R_gt, hf_tR, hy₁_at_q, hy₂_at_q, hK₁_stable,
    hv₁_cont, hv₁_one, hv₁_pos, hV_axis₁, hvq_cont, hvq_one, hvq_pos, hV_axis_q,
    hV_eq_negX, hV_eq_posX⟩ := exists_connecting_field hf h2
  have hreg_orbit : ∀ {y m : S}, y ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m →
      manifoldMorseIndex (𝓡 2) f₁ m = 0 →
      ∀ t : ℝ, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (hX.flow.toFun t y) ≠ 0 :=
    fun hy hm0 => reg_of_mem_unstable_inter_stable hX hq1 hy hm0
  set hV₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)) :=
    hV_cd.of_le (by simp)
  set cV := isCompleteVectorField_of_compactSpace hV₁
  set α : ℝ → S := fun t => globalFlow V hV₁ cV t m₁
  set t₁_34 := T₁_in + Real.log (R_hit / (3 * r₁ / 4))
  set tq₁_34 := Tq₁' + Real.log (3 * r_q / 4 / u₁_base)
  set tq₂_34 := Tq₂ + Real.log (3 * r_q / 4 / u₂_base)
  obtain ⟨L₁_tr, ξ₁, L_qL, ξ_qL, t_q, L_qR, ξ_qR, b₀, hL₁_pos, hL_neg_pos, hLqL_pos, hLqR_pos,
    hL_pos_pos, ht_q_eq, hb₀_eq, hξ₁_mem, hξqL_mem, hξqR_mem, hα_seg1, hα_seg2, hα_seg3, hα_seg4,
    hα_seg5, hα_seg6, hα_seg7⟩ :=
    exists_connecting_arc_segments hX φ₁ i₁₀ φq i_u hV₁ hr₁_pos hr₁_lt_hit hr₁_T hy₁_at_x
      hr_q_pos hr_q_T hr_q_lt₁ hr_q_lt₂ hTq₁'_lt ht_R_gt hy₁_at_q hy₂_at_q
      hv₁_cont hv₁_one hv₁_pos hV_axis₁ hvq_cont hvq_one hvq_pos hV_axis_q hV_eq_negX hV_eq_posX
  set t₁_end := r₁ / 4 + L₁_tr with ht₁_end_def
  set L_neg := t₁_34 - tq₁_34 with hL_neg_def
  set t_neg_end := t₁_end + L_neg with ht_neg_end_def
  set t_qL_end := t_neg_end + L_qL with ht_qL_end_def
  have ht_q_def : t_q = t_qL_end + r_q / 4 := ht_q_eq
  set t_qR_end := t_q + r_q / 4 + L_qR with ht_qR_end_def
  set L_pos := t_R - tq₂_34 with hL_pos_def
  have hb₀_def : b₀ = t_qR_end + L_pos := hb₀_eq
  let p₁_ax : ℝ → S := chartAxis φ₁ i₁₀
  let pq_ax : ℝ → S := chartAxis φq i_u
  have hα1 : ∀ t ∈ Icc (-(r₁ / 4)) (r₁ / 4), α t = p₁_ax t := hα_seg1
  have hα5 : ∀ t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4), α t = pq_ax (t - t_q) := hα_seg5
  have hα7 : ∀ s ∈ Icc 0 L_pos, α (t_qR_end + s) = hX.flow (tq₂_34 + s) y₂ := hα_seg7
  have hp₁_tgt := chart_axis_mem_target_m φ₁ i₁₀ hr₁_pos hr₁_T
  have hpq_tgt := chart_axis_mem_target_q φq i_u hr_q_pos hr_q_T
  have hp₁_mem_K₁ : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
      p₁_ax x ∈ φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) := fun x hx =>
    ⟨_, ⟨x • Pi.single i₁₀ (1 : ℝ), by
      rw [mem_closedBall_zero_iff, norm_smul_single, abs_le]
      constructor <;> linarith only [hx.1, hx.2, hr₁_pos], rfl⟩, rfl⟩
  -- Step 5: Energy derivative signs, critical points, and injectivity on `[a₀, b₀]`.
  let a₀ : ℝ := -(r₁ / 4)
  have ha₀_def : a₀ = -(r₁ / 4) := rfl
  have hdf₁ : MDifferentiable (𝓡 2) 𝓘(ℝ) f₁ := hf₁.contMDiff.mdifferentiable (by simp)
  have hderiv_fα : ∀ t : ℝ, deriv (f₁ ∘ α) t = mvfderiv (𝓡 2) f₁ (α t) (V (α t)) := fun t =>
    (Manifold.hasDerivAt_comp_curve (hdf₁ (α t)) (isMIntegralCurve_globalFlow hV₁ cV m₁ t)).deriv
  have hmvf_p₁ : ∀ x ∈ Icc (-(r₁ / 4)) (3 * r₁ / 4),
      mvfderiv (𝓡 2) f₁ (p₁_ax x) (V (p₁_ax x)) = x * v₁ x := fun x hx => by
    rw [mvfderiv_chart_axis_eq φ₁ i₁₀ (hp₁_tgt x hx) (hV_axis₁ x hx), hφ₁_w i₁₀, one_mul]
  have hmvf_pq : ∀ u ∈ Icc (-(3 * r_q / 4)) (3 * r_q / 4),
      mvfderiv (𝓡 2) f₁ (pq_ax u) (V (pq_ax u)) = (-u) * v_q u := fun u hu => by
    rw [mvfderiv_chart_axis_eq φq i_u (hpq_tgt u hu) (hV_axis_q u hu), hwu]; ring
  have hderiv_signs : ∀ t ∈ Icc a₀ b₀,
      (t < 0 → deriv (f₁ ∘ α) t < 0) ∧
      (0 < t → t < t_q → 0 < deriv (f₁ ∘ α) t) ∧
      (t_q < t → deriv (f₁ ∘ α) t < 0) := by
    intro t ht
    rw [hderiv_fα t]
    refine ⟨fun hneg => ?_, fun hpos hlt => ?_, fun hgt => ?_⟩
    · have ht1 : t ∈ Icc (-(r₁ / 4)) (r₁ / 4) := ⟨ht.1, by linarith only [hneg, hr₁_pos]⟩
      rw [hα1 t ht1, hmvf_p₁ t ⟨ht1.1, by linarith only [ht1.2, hr₁_pos]⟩,
        hv₁_one t ht1, mul_one]; exact hneg
    · by_cases h1 : t ≤ r₁ / 4
      · have ht1 : t ∈ Icc (-(r₁ / 4)) (r₁ / 4) := ⟨ht.1, h1⟩
        rw [hα1 t ht1, hmvf_p₁ t ⟨ht1.1, by linarith only [ht1.2, hr₁_pos]⟩,
          hv₁_one t ht1, mul_one]; exact hpos
      · push Not at h1
        by_cases h2 : t ≤ t₁_end
        · have hs : t - r₁ / 4 ∈ Icc 0 L₁_tr :=
            ⟨by linarith only [h1], by linarith only [ht₁_end_def, h2]⟩
          have hαeq : α t = p₁_ax (ξ₁ (t - r₁ / 4)) := by
            simpa only [add_sub_cancel] using hα_seg2 (t - r₁ / 4) hs
          have hξm := hξ₁_mem (t - r₁ / 4) hs
          rw [hαeq, hmvf_p₁ _ ⟨by linarith only [hξm.1, hr₁_pos], hξm.2⟩]
          exact mul_pos (by linarith only [hξm.1, hr₁_pos])
            (hv₁_pos _ ⟨by linarith only [hξm.1, hr₁_pos], hξm.2⟩)
        · push Not at h2
          by_cases h3 : t < t_neg_end
          · have hs : t - t₁_end ∈ Ioo 0 L_neg :=
              ⟨by linarith only [h2], by linarith only [ht_neg_end_def, h3]⟩
            have hαeq : α t = hX.flow (t₁_34 - (t - t₁_end)) y₁ := by
              simpa only [add_sub_cancel] using hα_seg3 (t - t₁_end) (Ioo_subset_Icc_self hs)
            have hVeq : V (α t) = -(X (α t)) := by
              rw [hαeq]
              have hne := hV_eq_negX (-(t₁_34 - (t - t₁_end)))
                ⟨by linarith only [hs.1], by linarith only [hL_neg_def, hs.2]⟩
              rw [neg_neg] at hne; exact hne
            rw [hVeq, map_neg, hαeq]
            linarith only [hX.mvfderiv_apply_lt_zero _
              (hreg_orbit hy₁ hm₁_0 (t₁_34 - (t - t₁_end)))]
          · push Not at h3
            by_cases h4 : t ≤ t_qL_end
            · have hs : t - t_neg_end ∈ Icc 0 L_qL :=
                ⟨by linarith only [h3], by linarith only [ht_qL_end_def, h4]⟩
              have hαeq : α t = pq_ax (ξ_qL (t - t_neg_end)) := by
                simpa only [add_sub_cancel] using hα_seg4 (t - t_neg_end) hs
              have hξm := hξqL_mem (t - t_neg_end) hs
              rw [hαeq, hmvf_pq _ ⟨hξm.1, by linarith only [hξm.2, hr_q_pos]⟩]
              exact mul_pos (by linarith only [hξm.2, hr_q_pos])
                (hvq_pos _ ⟨hξm.1, by linarith only [hξm.2, hr_q_pos]⟩)
            · push Not at h4
              have ht5 : t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4) :=
                ⟨by linarith only [ht_q_def, h4], by linarith only [hlt, hr_q_pos]⟩
              rw [hα5 t ht5,
                hmvf_pq (t - t_q) ⟨by linarith only [ht5.1, hr_q_pos],
                  by linarith only [hlt, hr_q_pos]⟩,
                hvq_one (t - t_q) ⟨by linarith only [ht5.1], by linarith only [hlt, hr_q_pos]⟩,
                mul_one]
              linarith only [hlt]
    · by_cases h5 : t ≤ t_q + r_q / 4
      · have ht5 : t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4) :=
          ⟨by linarith only [hgt, hr_q_pos], h5⟩
        rw [hα5 t ht5,
          hmvf_pq (t - t_q) ⟨by linarith only [hgt, hr_q_pos],
            by linarith only [h5, hr_q_pos]⟩,
          hvq_one (t - t_q) ⟨by linarith only [hgt, hr_q_pos], by linarith only [h5]⟩, mul_one]
        linarith only [hgt]
      · push Not at h5
        by_cases h6 : t ≤ t_qR_end
        · have hs : t - (t_q + r_q / 4) ∈ Icc 0 L_qR :=
            ⟨by linarith only [h5], by linarith only [ht_qR_end_def, h6]⟩
          have hαeq : α t = pq_ax (ξ_qR (t - (t_q + r_q / 4))) := by
            simpa only [add_sub_cancel] using hα_seg6 (t - (t_q + r_q / 4)) hs
          have hξm := hξqR_mem (t - (t_q + r_q / 4)) hs
          rw [hαeq, hmvf_pq _ ⟨by linarith only [hξm.1, hr_q_pos], hξm.2⟩]
          exact mul_neg_of_neg_of_pos (by linarith only [hξm.1, hr_q_pos])
            (hvq_pos _ ⟨by linarith only [hξm.1, hr_q_pos], hξm.2⟩)
        · push Not at h6
          have hs : t - t_qR_end ∈ Ioc 0 L_pos :=
            ⟨by linarith only [h6], by linarith only [hb₀_def, ht.2]⟩
          have hαeq : α t = hX.flow (tq₂_34 + (t - t_qR_end)) y₂ := by
            simpa only [add_sub_cancel] using hα_seg7 (t - t_qR_end) (Ioc_subset_Icc_self hs)
          have hVeq : V (α t) = X (α t) := by
            rw [hαeq]
            exact hV_eq_posX _ ⟨by linarith only [hs.1], by linarith only [hL_pos_def, hs.2]⟩
          rw [hVeq, hαeq]
          exact hX.mvfderiv_apply_lt_zero _ (hreg_orbit hy₂ hm₂_0 _)
  have hα_tq_eq : α t_q = q := by
    rw [hα5 t_q ⟨by linarith only [hr_q_pos], by linarith only [hr_q_pos]⟩, sub_self]
    dsimp only [pq_ax, chartAxis]
    rw [zero_smul, map_zero, ← φq.apply_self, φq.toChart.left_inv φq.mem_source]
  have hcrit_iff : ∀ t ∈ Icc a₀ b₀, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α t) = 0 ↔ t = 0 ∨ t = t_q := by
    intro t ht
    constructor
    · intro h0
      by_contra hne; push Not at hne
      have hmvf0 : deriv (f₁ ∘ α) t = 0 := by
        rw [hderiv_fα t]; simp [mvfderiv, h0]
      rcases lt_or_gt_of_ne hne.1 with hlt0 | hgt0
      · exact (hderiv_signs t ht).1 hlt0 |>.ne hmvf0
      · rcases lt_or_gt_of_ne hne.2 with hltq | hgtq
        · exact (hderiv_signs t ht).2.1 hgt0 hltq |>.ne' hmvf0
        · exact (hderiv_signs t ht).2.2 hgtq |>.ne hmvf0
    · rintro (rfl | rfl)
      · rw [show α 0 = m₁ from (globalFlow V hV₁ cV).map_zero_apply m₁]; exact hm₁_crit
      · rw [hα_tq_eq]; exact hq_crit
  have hr₁4_lt_tq_sub : r₁ / 4 < t_q - r_q / 4 := by
    linarith only [ht₁_end_def, ht_neg_end_def, ht_qL_end_def, ht_q_def, hL₁_pos, hL_neg_pos,
      hLqL_pos]
  have htq_add_lt_b₀ : t_q + r_q / 4 < b₀ := by
    linarith only [ht_qR_end_def, hb₀_def, hLqR_pos, hL_pos_pos]
  have hfα_cont : Continuous (f₁ ∘ α) :=
    hf₁.contMDiff.continuous.comp ((globalFlow V hV₁ cV).continuous continuous_id continuous_const)
  have hfα_strictMono : StrictMonoOn (f₁ ∘ α) (Icc 0 t_q) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hfα_cont.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact (hderiv_signs t ⟨by linarith only [ha₀_def, ht.1, hr₁_pos],
        by linarith only [ht.2, htq_add_lt_b₀, hr_q_pos]⟩).2.1 ht.1 ht.2
  have hfα_strictAnti : StrictAntiOn (f₁ ∘ α) (Icc t_q b₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hfα_cont.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact (hderiv_signs t ⟨by linarith only [ha₀_def, ht.1, hr₁4_lt_tq_sub, hr₁_pos, hr_q_pos],
        ht.2.le⟩).2.2 ht.1
  have hmem_m₁ : ∀ t ∈ Ico a₀ t_q, α t ∈ hX.flow.stableSet m₁ := by
    intro t ht
    by_cases h1 : t ≤ r₁ / 4
    · rw [hα1 t ⟨ht.1, h1⟩]
      exact hK₁_stable (hp₁_mem_K₁ t ⟨ht.1, by linarith only [h1, hr₁_pos]⟩)
    · push Not at h1
      by_cases h2 : t ≤ t₁_end
      · have hs : t - r₁ / 4 ∈ Icc 0 L₁_tr :=
          ⟨by linarith only [h1], by linarith only [ht₁_end_def, h2]⟩
        have hαeq : α t = p₁_ax (ξ₁ (t - r₁ / 4)) := by
          simpa only [add_sub_cancel] using hα_seg2 (t - r₁ / 4) hs
        have hξm := hξ₁_mem (t - r₁ / 4) hs
        rw [hαeq]; exact hK₁_stable (hp₁_mem_K₁ _ ⟨by linarith only [hξm.1, hr₁_pos], hξm.2⟩)
      · push Not at h2
        by_cases h3 : t ≤ t_neg_end
        · have hs : t - t₁_end ∈ Icc 0 L_neg :=
            ⟨by linarith only [h2], by linarith only [ht_neg_end_def, h3]⟩
          have hαeq : α t = hX.flow (t₁_34 - (t - t₁_end)) y₁ := by
            simpa only [add_sub_cancel] using hα_seg3 (t - t₁_end) hs
          rw [hαeq]; exact Flow.isInvariant_stableSet hX.flow m₁ _ hy₁.2
        · push Not at h3
          have hex : ∃ u : ℝ, -(3 * r_q / 4) ≤ u ∧ u < 0 ∧ α t = pq_ax u := by
            by_cases h4 : t ≤ t_qL_end
            · have hs : t - t_neg_end ∈ Icc 0 L_qL :=
                ⟨by linarith only [h3], by linarith only [ht_qL_end_def, h4]⟩
              refine ⟨ξ_qL (t - t_neg_end), (hξqL_mem _ hs).1,
                by linarith only [(hξqL_mem _ hs).2, hr_q_pos], ?_⟩
              simpa only [add_sub_cancel] using hα_seg4 (t - t_neg_end) hs
            · push Not at h4
              refine ⟨t - t_q, by linarith only [ht_q_def, h4, hr_q_pos], by linarith only [ht.2],
                hα5 t ⟨by linarith only [ht_q_def, h4], by linarith only [ht.2, hr_q_pos]⟩⟩
          obtain ⟨u, hu1, hu2, hαeq⟩ := hex
          rw [hαeq]; dsimp only [pq_ax, chartAxis]
          have hpt := hy₁_at_q (-u) (by linarith only [hu2])
            (by linarith only [hu1, hr_q_pos, hr_q_lt₁])
          rw [neg_neg] at hpt; rw [← hpt]
          exact Flow.isInvariant_stableSet hX.flow m₁ _ hy₁.2
  have hmem_m₂ : ∀ t ∈ Ioc t_q b₀, α t ∈ hX.flow.stableSet m₂ := by
    intro t ht
    by_cases h7 : t_qR_end ≤ t
    · have hs : t - t_qR_end ∈ Icc 0 L_pos :=
        ⟨by linarith only [h7], by linarith only [hb₀_def, ht.2]⟩
      have hαeq : α t = hX.flow (tq₂_34 + (t - t_qR_end)) y₂ := by
        simpa only [add_sub_cancel] using hα_seg7 (t - t_qR_end) hs
      rw [hαeq]; exact Flow.isInvariant_stableSet hX.flow m₂ _ hy₂.2
    · push Not at h7
      have hex : ∃ u : ℝ, 0 < u ∧ u ≤ 3 * r_q / 4 ∧ α t = pq_ax u := by
        by_cases h5 : t ≤ t_q + r_q / 4
        · refine ⟨t - t_q, by linarith only [ht.1], by linarith only [h5, hr_q_pos],
            hα5 t ⟨by linarith only [ht.1, hr_q_pos], h5⟩⟩
        · push Not at h5
          have hs : t - (t_q + r_q / 4) ∈ Icc 0 L_qR :=
            ⟨by linarith only [h5], by linarith only [ht_qR_end_def, h7]⟩
          refine ⟨ξ_qR (t - (t_q + r_q / 4)), by linarith only [(hξqR_mem _ hs).1, hr_q_pos],
            (hξqR_mem _ hs).2, by
              simpa only [add_sub_cancel] using hα_seg6 (t - (t_q + r_q / 4)) hs⟩
      obtain ⟨u, hu1, hu2, hαeq⟩ := hex
      rw [hαeq]; dsimp only [pq_ax, chartAxis]
      rw [← hy₂_at_q u hu1 (by linarith only [hu2, hr_q_pos, hr_q_lt₂])]
      exact Flow.isInvariant_stableSet hX.flow m₂ _ hy₂.2
  have hα_inj : InjOn α (Icc a₀ b₀) := by
    intro s hs t ht heq
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
    rcases hst.eq_or_lt with rfl | hlt
    · rfl
    · exfalso
      by_cases ht_gt : t_q < t
      · by_cases hs_gt : t_q < s
        · have := hfα_strictAnti ⟨hs_gt.le, hs.2⟩ ⟨ht_gt.le, ht.2⟩ hlt
          dsimp only [comp_apply] at this; rw [heq] at this; exact lt_irrefl _ this
        · push Not at hs_gt
          rcases hs_gt.eq_or_lt with rfl | hs_lt
          · have hq_m₂ : q ∈ hX.flow.stableSet m₂ := by
              rw [← hα_tq_eq, heq]; exact hmem_m₂ t ⟨ht_gt, ht.2⟩
            have hfix := hX.flow_apply_of_mfderiv_eq_zero hq_crit
            have hqm₂ : q = m₂ := tendsto_nhds_unique
              (tendsto_const_nhds.congr fun τ => (hfix τ).symm)
              (Flow.mem_stableSet.1 hq_m₂)
            rw [hqm₂] at hq1; omega
          · exact hm_ne (tendsto_nhds_unique
              (Flow.mem_stableSet.1 (hmem_m₁ s ⟨hs.1, hs_lt⟩))
              (Flow.mem_stableSet.1 (heq ▸ hmem_m₂ t ⟨ht_gt, ht.2⟩)))
      · push Not at ht_gt
        by_cases hs_nn : 0 ≤ s
        · have := hfα_strictMono ⟨hs_nn, by linarith only [hlt, ht_gt]⟩
            ⟨by linarith only [hs_nn, hlt], ht_gt⟩ hlt
          dsimp only [comp_apply] at this; rw [heq] at this; exact lt_irrefl _ this
        · push Not at hs_nn
          by_cases ht_le : t ≤ r₁ / 4
          · have hs1 : s ∈ Icc (-(r₁ / 4)) (r₁ / 4) := ⟨hs.1, by linarith only [hs_nn, hr₁_pos]⟩
            have ht1 : t ∈ Icc (-(r₁ / 4)) (r₁ / 4) :=
              ⟨by linarith only [ha₀_def, hs.1, hlt], ht_le⟩
            rw [hα1 s hs1, hα1 t ht1] at heq
            dsimp only [p₁_ax, chartAxis] at heq
            have hax := φ₁.coord.symm.injective (φ₁.toChart.symm.injOn
              (hp₁_tgt s ⟨hs1.1, by linarith only [hs1.2, hr₁_pos]⟩)
              (hp₁_tgt t ⟨ht1.1, by linarith only [ht1.2, hr₁_pos]⟩) heq)
            have := congrFun hax i₁₀
            simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
            linarith only [this, hlt]
          · push Not at ht_le
            have hf_s_le : f₁ (α s) ≤ f₁ m₁ + r₁ ^ 2 / 32 := by
              have hs1 : s ∈ Icc (-(r₁ / 4)) (r₁ / 4) := ⟨hs.1, by linarith only [hs_nn, hr₁_pos]⟩
              rw [hα1 s hs1]; dsimp only [p₁_ax, chartAxis]
              rw [chart_axis_eval_eq φ₁ i₁₀ (hp₁_tgt s ⟨hs1.1, by linarith only [hs1.2, hr₁_pos]⟩),
                hφ₁_w i₁₀]
              nlinarith only [hs1.1, hs_nn, hr₁_pos]
            have hf_r4 : f₁ (α (r₁ / 4)) = f₁ m₁ + r₁ ^ 2 / 32 := by
              rw [hα1 (r₁ / 4) ⟨by linarith only [hr₁_pos], le_rfl⟩]; dsimp only [p₁_ax, chartAxis]
              rw [chart_axis_eval_eq φ₁ i₁₀ (hp₁_tgt (r₁ / 4)
                  ⟨by linarith only [hr₁_pos], by linarith only [hr₁_pos]⟩),
                hφ₁_w i₁₀]
              ring
            have hf_t_gt : f₁ (α (r₁ / 4)) < f₁ (α t) :=
              hfα_strictMono ⟨by linarith only [hr₁_pos],
                by linarith only [hr₁4_lt_tq_sub, hr_q_pos]⟩
                ⟨by linarith only [hr₁_pos, ht_le], ht_gt⟩ ht_le
            rw [← heq] at hf_t_gt; linarith only [hf_s_le, hf_r4, hf_t_gt]
  have hfb : f₁ (α b₀) < f₁ m₁ := by
    rw [hb₀_def, hα7 L_pos ⟨hL_pos_pos.le, le_rfl⟩,
      show tq₂_34 + L_pos = t_R by rw [hL_pos_def]; ring]
    exact hf_tR
  have hfa : f₁ m₁ < f₁ (α a₀) := by
    rw [hα1 a₀ ⟨le_rfl, by linarith only [ha₀_def, hr₁_pos]⟩]; dsimp only [p₁_ax, chartAxis]
    rw [chart_axis_eval_eq φ₁ i₁₀ (hp₁_tgt a₀ ⟨le_rfl, by linarith only [ha₀_def, hr₁_pos]⟩),
      hφ₁_w i₁₀]
    dsimp only [a₀]; nlinarith only [sq_pos_of_pos hr₁_pos]
  have hVm₁ : φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁ (V m₁)) = Pi.single i₁₀ 1 := by
    have hm₁_eq : p₁_ax 0 = m₁ := by
      dsimp only [p₁_ax, chartAxis]
      rw [zero_smul, map_zero, ← φ₁.apply_self, φ₁.toChart.left_inv φ₁.mem_source]
    have h : φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (p₁_ax 0) (V (p₁_ax 0))) =
        v₁ 0 • Pi.single i₁₀ 1 :=
      hV_axis₁ 0 ⟨by linarith only [hr₁_pos], by linarith only [hr₁_pos]⟩
    rw [hm₁_eq, hv₁_one 0 ⟨by linarith only [hr₁_pos], by linarith only [hr₁_pos]⟩, one_smul] at h
    exact h
  have hVq_at : φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart q (V q)) = Pi.single i_u 1 := by
    have hq_eq : pq_ax 0 = q := by
      dsimp only [pq_ax, chartAxis]
      rw [zero_smul, map_zero, ← φq.apply_self, φq.toChart.left_inv φq.mem_source]
    have h : φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart (pq_ax 0) (V (pq_ax 0))) =
        v_q 0 • Pi.single i_u 1 :=
      hV_axis_q 0 ⟨by linarith only [hr_q_pos], by linarith only [hr_q_pos]⟩
    rw [hq_eq, hvq_one 0 ⟨by linarith only [hr_q_pos], by linarith only [hr_q_pos]⟩, one_smul] at h
    exact h
  exact ⟨f₁, m₁, q, φ₁, i₁₀, i₁₁, r₁, φq, i_u, i_s, r_q, V, hV_cd, a₀, t_q, b₀,
    hf₁, hcnt, hm₁_crit, hm₁_0, hq_crit, hq1, hmq, hi₁_ne, hi₁_all, hφ₁_w, hr₁_pos, hr₁_T,
    hiq_ne, hiq_all, hwu, hws, hr_q_pos, hr_q_T, rfl, hr₁4_lt_tq_sub, htq_add_lt_b₀,
    hα_inj, hα_seg1, hα_seg5, hfb, hfa, hderiv_signs, hcrit_iff, hVm₁, hVq_at⟩

end TauCeti
