/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.GoodLambda
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.QuasiSubadditivity
import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison

/-!
# Phuc–Verbitsky Implication (4) → (1): Iterated Wolff Condition to Power-Source Solution

Pure-proof under standard Lean axioms (zero `sorry`, zero `axiom`, zero `megatheorem`) of the
Phuc–Verbitsky (2008)
Lane–Emden implication `(4) → (1)`: if $N \ge 1$, $1 < p \le N$, $q > p - 1$,
$\Omega \subseteq \mathbb{R}^N$ is bounded and open, $\mu(\Omega) < \infty$, and $\mu$ satisfies
the iterated Hedberg–Wolff condition `SatisfiesIteratedWolffCond p q Ω μ`, then there exist
$\varepsilon > 0$ and a nonnegative renormalized $p$-Laplace solution $u$ of
$-\Delta_p u = u_{\mathbb{R}}^q\,dx|_\Omega + \varepsilon\,\mu|_\Omega$ in $\Omega$ with
$u_{\mathbb{R}}^q \in L^1(\Omega)$.

## Main declarations

* `TauCeti.PDE.hasPowerSourceRenormalizedSol_of_iteratedWolffCond`: implication `(4) → (1)` of the
  Phuc–Verbitsky four-way Lane–Emden equivalence via (under standard Lean axioms) almost-everywhere
  barrier nonlinear
  monotone iteration (`exists_ae_barrier_nonlinear_sol`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Iterated Wolff Integrability and Barrier Helpers -/

section Helpers

private lemma ennreal_ofReal_scaled_toReal_rpow_le {A q : ℝ} (hA : 0 < A) (hq : 0 < q)
    (w : ℝ≥0∞) : ENNReal.ofReal ((A * w.toReal) ^ q) ≤ ENNReal.ofReal (A ^ q) * w ^ q := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA.le ENNReal.toReal_nonneg) hq.le,
    ENNReal.ofReal_mul hA.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_nonneg hA.le hq.le]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq.le) zero_le

private lemma integrableOn_scaled_wolff_rpow {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {W : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {A q : ℝ} (hA : 0 < A) (hq : 0 < q)
    (hW_m : Measurable W) (hW_int : ∫⁻ y in Ω, W y ^ q ∂volume < ⊤) :
    IntegrableOn (fun x ↦ (A * (W x).toReal) ^ q) Ω volume := by
  have hG_m : Measurable (fun x ↦ (A * (W x).toReal) ^ q) :=
    (measurable_const.mul hW_m.ennreal_toReal).pow_const q
  refine ⟨hG_m.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ x in Ω, ‖(A * (W x).toReal) ^ q‖ₑ ∂volume ≤
      ENNReal.ofReal (A ^ q) * ∫⁻ x in Ω, W x ^ q ∂volume := by
    rw [← lintegral_const_mul _ (hW_m.pow_const q)]
    refine lintegral_mono fun x ↦ ?_
    have hnn : 0 ≤ (A * (W x).toReal) ^ q :=
      Real.rpow_nonneg (mul_nonneg hA.le ENNReal.toReal_nonneg) q
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    exact ennreal_ofReal_scaled_toReal_rpow_le hA hq (W x)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_int)

private lemma iteratedWolff_barrier_step {N : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq : 0 < q)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩm : MeasurableSet Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {K₁ C_iter A ε : ℝ} (hK₁ : 0 < K₁)
    (hC_iter : 0 ≤ C_iter) (hA : 0 < A) (hε : 0 < ε)
    (h_iter_const : K₁ * max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1))) * C_iter * A ^ (q / (p - 1)) ≤
      A / 2)
    (h_eps_const : K₁ * max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1))) * ε ^ (1 / (p - 1)) = A / 2)
    (hW_iter : ∀ᵐ x ∂(volume.restrict Ω),
      TauCeti.truncatedWolffPotential
        ((volume.withDensity fun y ↦
          TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
            (2 * Metric.diam Ω) y ^ q).restrict Ω)
        1 p (N : ℝ) (2 * Metric.diam Ω) x ≤
        ENNReal.ofReal C_iter *
          TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x) :
    let W := TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω)
    ∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential
        (((volume.withDensity fun y ↦ ENNReal.ofReal ((A * (W y).toReal) ^ q)).restrict Ω +
          ENNReal.ofReal ε • μ.restrict Ω).restrict Ω)
        1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ ENNReal.ofReal A * W x := by
  intro W
  have hW_m : Measurable W := measurable_truncatedWolffPotential hp1 (μ.restrict Ω)
  set c_p : ℝ := max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))
  have hc_p : 0 ≤ c_p := le_trans zero_le_one (le_max_left _ _)
  set ν_G : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun y ↦ ENNReal.ofReal ((A * (W y).toReal) ^ q)).restrict Ω
  set ν_W : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun y ↦ W y ^ q).restrict Ω
  set μ_ε : Measure (EuclideanSpace ℝ (Fin N)) := ENNReal.ofReal ε • μ.restrict Ω
  have hν_le : ν_G ≤ ENNReal.ofReal (A ^ q) • ν_W := by
    refine Measure.le_iff.mpr fun S hSm ↦ ?_
    simp only [ν_G, ν_W, smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
      withDensity_apply _ (hSm.inter hΩm)]
    rw [← lintegral_const_mul _ (hW_m.pow_const q)]
    exact setLIntegral_mono' (hSm.inter hΩm) fun y _ ↦
      ennreal_ofReal_scaled_toReal_rpow_le hA hq (W y)
  have hdom : (ν_G + μ_ε).restrict Ω ≤ ENNReal.ofReal (A ^ q) • ν_W + μ_ε :=
    Measure.restrict_le_self.trans (add_le_add hν_le le_rfl)
  filter_upwards [hW_iter] with x hx_iter
  have hW_mono := TauCeti.truncatedWolffPotential_mono hdom 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x
  have hW_add := truncatedWolffPotential_add_le_of_one_lt
    (ENNReal.ofReal (A ^ q) • ν_W) μ_ε 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x
  have hsmul₁ := TauCeti.truncatedWolffPotential_smul_ennreal
    (ENNReal.ofReal (A ^ q)) ν_W 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x
  have hsmul₂ := TauCeti.truncatedWolffPotential_smul_ennreal
    (ENNReal.ofReal ε) (μ.restrict Ω) 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x
  have hpowA : ENNReal.ofReal (A ^ q) ^ (1 / (p - 1)) = ENNReal.ofReal (A ^ (q / (p - 1))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hA q),
      ← Real.rpow_mul hA.le, mul_one_div]
  have hpowε : ENNReal.ofReal ε ^ (1 / (p - 1)) = ENNReal.ofReal (ε ^ (1 / (p - 1))) :=
    ENNReal.ofReal_rpow_of_pos hε
  have hstep1 : TauCeti.truncatedWolffPotential ((ν_G + μ_ε).restrict Ω) 1 p (N : ℝ)
      (2 * Metric.diam Ω) x ≤
      ENNReal.ofReal c_p *
        (ENNReal.ofReal (C_iter * A ^ (q / (p - 1))) * W x +
          ENNReal.ofReal (ε ^ (1 / (p - 1))) * W x) := by
    refine (hW_mono.trans hW_add).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [hsmul₁, hsmul₂, hpowA, hpowε]
    refine add_le_add ?_ le_rfl
    calc ENNReal.ofReal (A ^ (q / (p - 1))) *
          TauCeti.truncatedWolffPotential ν_W 1 p (N : ℝ) (2 * Metric.diam Ω) x
        ≤ ENNReal.ofReal (A ^ (q / (p - 1))) * (ENNReal.ofReal C_iter * W x) :=
          mul_le_mul_of_nonneg_left hx_iter zero_le
      _ = ENNReal.ofReal (C_iter * A ^ (q / (p - 1))) * W x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _), mul_comm (A ^ _)]
  have hreal_bd : K₁ * (c_p * (C_iter * A ^ (q / (p - 1)) + ε ^ (1 / (p - 1)))) ≤ A := by
    have h1 : K₁ * (c_p * (C_iter * A ^ (q / (p - 1)) + ε ^ (1 / (p - 1)))) =
        K₁ * c_p * C_iter * A ^ (q / (p - 1)) + K₁ * c_p * ε ^ (1 / (p - 1)) := by ring
    linarith
  calc ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential ((ν_G + μ_ε).restrict Ω) 1 p (N : ℝ)
        (2 * Metric.diam Ω) x
      ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal c_p *
          (ENNReal.ofReal (C_iter * A ^ (q / (p - 1))) * W x +
            ENNReal.ofReal (ε ^ (1 / (p - 1))) * W x)) :=
        mul_le_mul_of_nonneg_left hstep1 zero_le
    _ = ENNReal.ofReal (K₁ * (c_p * (C_iter * A ^ (q / (p - 1)) + ε ^ (1 / (p - 1))))) * W x := by
        rw [← add_mul,
          ← ENNReal.ofReal_add (mul_nonneg hC_iter (Real.rpow_nonneg hA.le _))
            (Real.rpow_nonneg hε.le _),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK₁.le,
          ← ENNReal.ofReal_mul (mul_nonneg hK₁.le hc_p), mul_assoc K₁]
    _ ≤ ENNReal.ofReal A * W x :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal_bd) zero_le

end Helpers

/-! ### 2. Phuc–Verbitsky Implication (4) → (1) -/

section IteratedToSol

/-- **Phuc–Verbitsky (2008) Lane–Emden implication `(4) → (1)`**: for $N \ge 1$, $1 < p \le N$,
$q > p - 1$, bounded open $\Omega \subseteq \mathbb{R}^N$, and finite Borel measure $\mu$ on
$\Omega$, the iterated Hedberg–Wolff condition `SatisfiesIteratedWolffCond p q Ω μ` implies
power-source renormalized $p$-Laplace solvability `HasPowerSourceRenormalizedSol p q Ω μ`. -/
theorem hasPowerSourceRenormalizedSol_of_iteratedWolffCond {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hiter : SatisfiesIteratedWolffCond p q Ω μ) :
    HasPowerSourceRenormalizedSol p q Ω μ := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < q := by linarith
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  rcases satisfiesIteratedWolffCond_iff.mp hiter with ⟨hW_int, C_iter, hC_iter_nn, hW_iter⟩
  let W : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω)
  have hW_m : Measurable W := measurable_truncatedWolffPotential hp1 (μ.restrict Ω)
  have hW_fin : ∀ᵐ x ∂(volume.restrict Ω), W x < ⊤ := by
    filter_upwards [ae_lt_top (hW_m.pow_const q) hW_int.ne] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hq_pos] at hx
    exact lt_irrefl ⊤ hx
  let K₁ : ℝ := kilpelainenMalyWolffConstPure (N := N) hp1 hpN
  have hK₁_pos : 0 < K₁ := kilpelainenMalyWolffConstPure_pos hp1 hpN
  let c_p : ℝ := max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))
  have hc_p_pos : 0 < c_p := zero_lt_one.trans_le (le_max_left _ _)
  let θ : ℝ := (q - (p - 1)) / (p - 1)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hq) hp1_pos
  let M : ℝ := K₁ * c_p * (C_iter + 1)
  have hM_pos : 0 < M := by positivity
  let A : ℝ := (2 * M) ^ (-(1 / θ))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  let ε : ℝ := (A / (2 * K₁ * c_p)) ^ (p - 1)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hMA : M * A ^ θ = 1 / 2 := by
    have hAθ : A ^ θ = (2 * M)⁻¹ := by
      dsimp only [A]
      rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hθ_pos.ne',
        Real.rpow_neg_one]
    rw [hAθ]; field_simp [hM_pos.ne']
  have h_iter_const : K₁ * c_p * C_iter * A ^ (q / (p - 1)) ≤ A / 2 := by
    have hq_split : q / (p - 1) = 1 + θ := by
      dsimp only [θ]; field_simp [hp1_pos.ne']; ring
    rw [hq_split, Real.rpow_add hA_pos, Real.rpow_one]
    have hC_le : K₁ * c_p * C_iter * A ^ θ ≤ M * A ^ θ := by
      have h1 : K₁ * c_p * C_iter ≤ M := by
        dsimp only [M]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hA_pos.le _)
    calc K₁ * c_p * C_iter * (A * A ^ θ)
        = (K₁ * c_p * C_iter * A ^ θ) * A := by ring
      _ ≤ (M * A ^ θ) * A := mul_le_mul_of_nonneg_right hC_le hA_pos.le
      _ = A / 2 := by rw [hMA]; ring
  have h_eps_const : K₁ * c_p * ε ^ (1 / (p - 1)) = A / 2 := by
    have hεp : ε ^ (1 / (p - 1)) = A / (2 * K₁ * c_p) := by
      dsimp only [ε]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    rw [hεp]; field_simp [hK₁_pos.ne', hc_p_pos.ne']
  let Φ : ℝ → ℝ := fun t ↦ (max t 0) ^ q
  have hΦ_cont : Continuous Φ :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hq_pos.le
  have hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) q
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a _ b _ hab ↦
    Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hq_pos.le
  let B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal A * W x
  have hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤ :=
    hW_fin.mono fun x hx ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (A * (W x).toReal) ^ q
  have hG_int : IntegrableOn G Ω volume := integrableOn_scaled_wolff_rpow hA_pos hq_pos hW_m hW_int
  have hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x :=
    Eventually.of_forall fun x ↦ by
      dsimp only [Φ, B, G]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA_pos.le,
        max_eq_left (mul_nonneg hA_pos.le ENNReal.toReal_nonneg)]
  let μ_ε : Measure (EuclideanSpace ℝ (Fin N)) := ENNReal.ofReal ε • μ.restrict Ω
  have hμ_ε : μ_ε Ω < ⊤ := by
    dsimp only [μ_ε]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hΩm, inter_self]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
  have hB_step : ∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential
        (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ_ε).restrict Ω)
        1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x :=
    iteratedWolff_barrier_step hp1 hq_pos hΩm hK₁_pos hC_iter_nn hA_pos hε_pos
      h_iter_const h_eps_const hW_iter
  obtain ⟨u, hu_sol, hu_nn, _, hu_le_B⟩ := exists_ae_barrier_nonlinear_sol hp1 hpN hΩ hΩb hμ_ε
    hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le hB_step
  have hu_fin : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x ∧ u x < ⊤ := by
    filter_upwards [hu_le_B, hB_fin, ae_restrict_mem hΩm] with x hxB hBx hxΩ
    exact ⟨hu_nn x hxΩ, hxB.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)⟩
  have hΦ_eq_on : ∀ x ∈ Ω, Φ (u x).toReal = (u x).toReal ^ q := fun x hx ↦ by
    dsimp only [Φ]
    rw [max_eq_left (EReal.toReal_nonneg (hu_nn x hx))]
  have hu_sol' : IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict Ω + μ_ε) u := by
    refine (isRenormalizedPLaplaceSol_congr_restrict ?_).mp hu_sol
    rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_restrict hΩm,
      Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm,
      restrict_withDensity hΩm]
    congr 1
    exact withDensity_congr_ae ((ae_restrict_iff' hΩm).mpr
      (Eventually.of_forall fun x hx ↦ congrArg ENNReal.ofReal (hΦ_eq_on x hx)))
  have huq_int : IntegrableOn (fun x ↦ (u x).toReal ^ q) Ω volume := by
    have hu_m : Measurable u := by
      rcases isRenormalizedPLaplaceSol_iff.mp hu_sol with ⟨_, _, _, _, _, hm, _⟩
      exact hm
    refine hG_int.mono' ((hu_m.ereal_toReal.pow_const q).aestronglyMeasurable) ?_
    filter_upwards [hu_le_B, hB_fin, hΦB_le, ae_restrict_mem hΩm] with x hxB hBx hΦBx hxΩ
    have hnn : 0 ≤ (u x).toReal ^ q := Real.rpow_nonneg (EReal.toReal_nonneg (hu_nn x hxΩ)) q
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← hΦ_eq_on x hxΩ]
    rw [← EReal.toReal_coe_ennreal] at hΦBx
    exact (hΦ_mono (EReal.toReal_nonneg (hu_nn x hxΩ))
      (EReal.toReal_nonneg (EReal.coe_ennreal_nonneg (x := B x)))
      (toReal_le_toReal_of_nonneg (hu_nn x hxΩ) hxB
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx))).trans hΦBx
  exact hasPowerSourceRenormalizedSol_iff.mpr ⟨ε, u, hε_pos, huq_int, hu_fin, hu_sol'⟩

end IteratedToSol

end TauCeti.PDE
