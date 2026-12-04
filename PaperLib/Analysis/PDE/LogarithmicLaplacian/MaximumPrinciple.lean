module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Logarithmic Laplacian: Bounded-Domain and Unit-Ball Strong Maximum Principles

This module develops strong maximum principles for the principal-value logarithmic Laplacian
`(-Δ)^L` (`PaperLib.PDE.logLaplacianPV`) and the full logarithmic Laplacian
`L_Δ = (-Δ)^L + ρ_n` (`PaperLib.PDE.logLaplacian`) on bounded open domains and unit balls in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), together with the sharpness counterexample in dimension
`n = 1` where `ρ_1 = -2 γ < 0`.

## Main declarations

- `PaperLib.PDE.logLaplacianPV_lt_of_isMinOn`: strict upper bound for `(-Δ)^L u(z)` at an interior
  minimum `z ∈ Ω` when `u > 0` on `Ωᶜ` and `Ω \ B_1(z)` has finite measure.
- `PaperLib.PDE.logLaplacianPV_lt_zero_of_isMinOn_nonpos`: `(-Δ)^L u(z) < 0` at a nonpositive
  interior minimum under the kernel comparison `∫_{B_1(z) \ Ω} - ∫_{Ω \ B_1(z)} ≥ 0`.
- `PaperLib.PDE.logLaplacian_lt_zero_of_isMinOn_nonpos`: `L_Δ u(z) < 0` at a nonpositive interior
  minimum under the Chen–Weth geometric condition
  `C_n (∫_{B_1(z) \ Ω} - ∫_{Ω \ B_1(z)}) + ρ_n ≥ 0`.
- `PaperLib.PDE.ball_kernel_diff_nonneg`: the unit-ball geometric kernel inequality
  `∫_{B_1(z) \ B_1(x₀)} ‖z - y‖^{-n} dy ≥ ∫_{B_1(x₀) \ B_1(z)} ‖z - y‖^{-n} dy` for
  `z ∈ B_1(x₀)`.
- `PaperLib.PDE.pos_of_logLaplacianPV_nonneg_ball`: strong maximum principle for `(-Δ)^L` on unit
  balls for all `n ≥ 1`.
- `PaperLib.PDE.pos_of_logLaplacian_nonneg_of_bounded`: Chen–Weth strong maximum principle for
  `L_Δ` on bounded open sets satisfying the pointwise geometric condition.
- `PaperLib.PDE.pos_of_logLaplacian_nonneg_ball`: strong maximum principle for `L_Δ` on unit balls
  for all `n ≥ 2`.
- `PaperLib.PDE.exists_counterexample_unitBall_logLaplacian_one`: sharpness counterexample in
  dimension `n = 1` with `u ∈ L_0(ℝ) ∩ C^{1,1}_{loc}(B_1(x₀)) ∩ C(ℝ)`, `u > 0` outside
  `B_1(x₀)`, `L_Δ u > 0` on `B_1(x₀)`, and `u(x₀) < 0`.

## References

- H. Chen and T. Weth, *The Dirichlet problem for the logarithmic Laplacian*, Comm. Partial
  Differential Equations (2019), doi:10.1080/03605302.2019.1611851.
- S. Jarohs, A. Saldaña, and T. Weth, *A new look at the fractional Poisson problem via the
  logarithmic Laplacian*, J. Funct. Anal. (2020), doi:10.1016/j.jfa.2020.108732.
- A. A. Laptev and T. Weth, *Spectral properties of the logarithmic Laplacian*, Anal. Math. Phys.
  (2021), doi:10.1007/s13324-021-00527-y.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, doi:10.1007/978-3-642-61798-0.
- M. E. Taylor, *Partial Differential Equations I*, Springer, 2010,
  doi:10.1007/978-1-4419-7055-8.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-! ### Bounded-domain and unit-ball strong maximum principles -/

section MaximumPrinciple

variable {n : ℕ}

private lemma nontrivial_euclideanSpace_of_one_le (hn : 1 ≤ n) : Nontrivial ℝ^[n] :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have hz := congrArg (fun v : ℝ^[n] ↦ v ⟨0, hn⟩) h
    simp at hz⟩⟩

private lemma volume_compl_pos_of_lt_top (hn : 1 ≤ n) {s : Set ℝ^[n]} (hs : MeasurableSet s)
    (hfin : volume s < ⊤) : 0 < volume sᶜ := by
  have hnt : Nontrivial ℝ^[n] := nontrivial_euclideanSpace_of_one_le hn
  have huniv : volume (univ : Set ℝ^[n]) = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  rw [measure_compl hs hfin.ne, huniv, ENNReal.top_sub hfin.ne]
  exact ENNReal.zero_lt_top

private lemma logLaplacianPV_annulus_le {n : ℕ} {u : ℝ^[n] → ℝ} {Ω : Set ℝ^[n]}
    (hΩ : IsOpen Ω) (huL : InLogTailSpace u) {z : ℝ^[n]} {r : ℝ} (hr0 : 0 < r)
    (hsub : ball z r ⊆ Ω) (hmin : IsMinOn u Ω z) (hpos : ∀ y ∈ Ωᶜ, 0 < u y) :
    ∫ y in ball z 1 \ ball z r, (u z - u y) / ‖z - y‖ ^ n ≤
      u z * ∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n := by
  let A : Set ℝ^[n] := (ball z 1 ∩ Ω) \ ball z r
  let B : Set ℝ^[n] := ball z 1 \ Ω
  have hmA : MeasurableSet A :=
    (isOpen_ball.measurableSet.inter hΩ.measurableSet).diff isOpen_ball.measurableSet
  have hmB : MeasurableSet B := isOpen_ball.measurableSet.diff hΩ.measurableSet
  have hAB_eq : ball z 1 \ ball z r = A ∪ B := by
    ext y; simp only [A, B, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hyA hyB ↦ hyB.2 hyA.1.2
  have hB_sub_ann : B ⊆ ball z 1 \ ball z r := fun y hy ↦ ⟨hy.1, fun h ↦ hy.2 (hsub h)⟩
  have hint_ann : IntegrableOn (fun y : ℝ^[n] ↦ (u z - u y) / ‖z - y‖ ^ n)
      (ball z 1 \ ball z r) volume := by
    have h1 := integrableOn_const_div_norm_pow_ball_diff (x := z) (R := 1) (u z) hr0
    have h2 := (integrableOn_div_norm_pow_compl_ball huL z hr0).mono_set
      (show ball z 1 \ ball z r ⊆ (ball z r)ᶜ from Set.sdiff_subset_compl _ _)
    refine (h1.sub h2).congr_fun (fun y _ ↦ ?_)
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
    exact (sub_div (u z) (u y) (‖z - y‖ ^ n)).symm
  have hint_B_inv : IntegrableOn (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n) B volume :=
    (integrableOn_const_div_norm_pow_ball_diff (x := z) (R := 1) 1 hr0).mono_set hB_sub_ann
  have hint_B_u : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖z - y‖ ^ n) B volume :=
    (integrableOn_div_norm_pow_compl_ball huL z hr0).mono_set
      (hB_sub_ann.trans (Set.sdiff_subset_compl _ _))
  have hIA : ∫ y in A, (u z - u y) / ‖z - y‖ ^ n ≤ 0 := by
    refine setIntegral_nonpos hmA fun y hy ↦ ?_
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin hy.1.2))
      (pow_nonneg (norm_nonneg _) n)
  have hIB : ∫ y in B, (u z - u y) / ‖z - y‖ ^ n ≤ u z * ∫ y in B, 1 / ‖z - y‖ ^ n := by
    have hsplit : (fun y : ℝ^[n] ↦ (u z - u y) / ‖z - y‖ ^ n) =
        fun y ↦ u z * (1 / ‖z - y‖ ^ n) - u y / ‖z - y‖ ^ n := by ext y; ring
    have heq : ∫ y in B, (u z - u y) / ‖z - y‖ ^ n =
        u z * (∫ y in B, 1 / ‖z - y‖ ^ n) - (∫ y in B, u y / ‖z - y‖ ^ n) := by
      rw [hsplit, integral_sub (hint_B_inv.const_mul (u z)) hint_B_u, integral_const_mul]
    have hBu_nonneg : 0 ≤ ∫ y in B, u y / ‖z - y‖ ^ n :=
      setIntegral_nonneg hmB fun y hy ↦ div_nonneg (hpos y hy.2).le (pow_nonneg (norm_nonneg _) n)
    linarith
  rw [hAB_eq, setIntegral_union hAB_disj hmB
    (hint_ann.mono_set (by rw [hAB_eq]; exact subset_union_left))
    (hint_ann.mono_set (by rw [hAB_eq]; exact subset_union_right))]
  linarith

private lemma exterior_div_norm_pow_gt {n : ℕ} (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {Ω : Set ℝ^[n]}
    (hΩ : IsOpen Ω) (huL : InLogTailSpace u) {z : ℝ^[n]} (hfin : volume (Ω \ ball z 1) < ⊤)
    (hmin : IsMinOn u Ω z) (hpos : ∀ y ∈ Ωᶜ, 0 < u y) :
    u z * ∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n < ∫ y in (ball z 1)ᶜ, u y / ‖z - y‖ ^ n := by
  let E : Set ℝ^[n] := Ω \ ball z 1
  let D : Set ℝ^[n] := (ball z 1 ∪ Ω)ᶜ
  have hmE : MeasurableSet E := hΩ.measurableSet.diff isOpen_ball.measurableSet
  have hmD : MeasurableSet D := (isOpen_ball.union hΩ).measurableSet.compl
  have hED_eq : (ball z 1)ᶜ = E ∪ D := by
    ext y; simp only [E, D, mem_compl_iff, mem_union, Set.mem_sdiff]; tauto
  have hED_disj : Disjoint E D := Set.disjoint_left.mpr fun _ hyE hyD ↦ hyD (Or.inr hyE.1)
  have hint_compl : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖z - y‖ ^ n) (ball z 1)ᶜ volume :=
    integrableOn_div_norm_pow_compl_ball huL z one_pos
  have hint_E : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖z - y‖ ^ n) E volume :=
    hint_compl.mono_set (by rw [hED_eq]; exact subset_union_left)
  have hint_D : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖z - y‖ ^ n) D volume :=
    hint_compl.mono_set (by rw [hED_eq]; exact subset_union_right)
  have hint_E_inv : IntegrableOn (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n) E volume := by
    have hdom : IntegrableOn (fun _ : ℝ^[n] ↦ (1 : ℝ)) E volume := integrableOn_const hfin.ne
    have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n) (volume.restrict E) :=
      (((continuous_const.sub continuous_id).norm.pow n).measurable.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun y ↦ (one_div _).symm)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hmE] with y hy
    have hzy : 1 ≤ ‖z - y‖ := by
      have h := hy.2; rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (pow_nonneg (norm_nonneg _) n))]
    exact div_le_one_of_le₀ (one_le_pow₀ hzy) (by positivity)
  have hIE : u z * ∫ y in E, 1 / ‖z - y‖ ^ n ≤ ∫ y in E, u y / ‖z - y‖ ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_E_inv.const_mul (u z)) hint_E hmE fun y hy ↦ ?_
    have hinv_nonneg : 0 ≤ 1 / ‖z - y‖ ^ n :=
      one_div_nonneg.mpr (pow_nonneg (norm_nonneg _) n)
    calc u z * (1 / ‖z - y‖ ^ n) ≤ u y * (1 / ‖z - y‖ ^ n) :=
          mul_le_mul_of_nonneg_right (hmin hy.1) hinv_nonneg
      _ = u y / ‖z - y‖ ^ n := mul_one_div _ _
  have hID : 0 < ∫ y in D, u y / ‖z - y‖ ^ n := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_D).mpr ?_
    · filter_upwards [ae_restrict_mem hmD] with y hy
      exact div_nonneg (hpos y (fun h ↦ hy (Or.inr h))).le (pow_nonneg (norm_nonneg _) n)
    · have hS_meas : MeasurableSet (ball z 1 ∪ Ω) := (isOpen_ball.union hΩ).measurableSet
      have hS_sub : ball z 1 ∪ Ω ⊆ ball z 1 ∪ E := by
        intro y hy; rcases hy with h | h
        · exact Or.inl h
        · by_cases hb : y ∈ ball z 1
          · exact Or.inl hb
          · exact Or.inr ⟨h, hb⟩
      have hS_fin : volume (ball z 1 ∪ Ω) < ⊤ :=
        ((measure_mono hS_sub).trans (measure_union_le _ _)).trans_lt
          (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hfin⟩)
      have hD_pos : 0 < volume D := volume_compl_pos_of_lt_top hn hS_meas hS_fin
      have hD_sub : D ⊆ Function.support (fun y : ℝ^[n] ↦ u y / ‖z - y‖ ^ n) ∩ D := by
        intro y hy
        refine ⟨?_, hy⟩
        have hzy : 1 ≤ ‖z - y‖ := by
          have h : y ∉ ball z 1 := fun h ↦ hy (Or.inl h)
          rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h
        exact (div_pos (hpos y (fun h ↦ hy (Or.inr h))) (pow_pos (by linarith) n)).ne'
      exact hD_pos.trans_le (measure_mono hD_sub)
  rw [hED_eq, setIntegral_union hED_disj hmD hint_E hint_D]
  linarith

/-- At an interior minimum `z ∈ Ω` of `u ∈ L_0(ℝ^n) ∩ C^{1,1}_{loc}(Ω)` with `u > 0` on `Ωᶜ` and
`volume (Ω \ B_1(z)) < ∞`, the principal-value logarithmic Laplacian satisfies the strict estimate
`(-Δ)^L u(z) < C_n * u(z) * (∫_{B_1(z) \ Ω} ‖z - y‖^{-n} dy - ∫_{Ω \ B_1(z)} ‖z - y‖^{-n} dy)`.
-/
theorem logLaplacianPV_lt_of_isMinOn (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {Ω : Set ℝ^[n]}
    (hΩ : IsOpen Ω) (huL : InLogTailSpace u) (huC : IsC11LocOn u Ω)
    {z : ℝ^[n]} (hz : z ∈ Ω) (hfin : volume (Ω \ ball z 1) < ⊤)
    (hmin : IsMinOn u Ω z) (hpos : ∀ y ∈ Ωᶜ, 0 < u y) :
    logLaplacianPV u z <
      logLaplacianConst n * u z *
        ((∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
          (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) := by
  obtain ⟨r, hr0, hr1, hsub, K, hlip⟩ := exists_ball_lipschitzOn_fderiv hΩ huC hz
  rw [logLaplacianPV_eq_decomp hn huL hr0 hr1 ((isC11LocOn_iff.mp huC).1.mono hsub) hlip]
  have hI1 : ∫ h in ball (0 : ℝ^[n]) r, (2 * u z - u (z + h) - u (z - h)) / ‖h‖ ^ n ≤ 0 := by
    refine setIntegral_nonpos isOpen_ball.measurableSet fun h hh ↦ ?_
    have hhnorm : ‖h‖ < r := by simpa [mem_ball, dist_eq_norm] using hh
    have h1 : u z ≤ u (z + h) := hmin (hsub (by simpa [mem_ball, dist_eq_norm] using hhnorm))
    have h2 : u z ≤ u (z - h) :=
      hmin (hsub (by simpa [mem_ball, dist_eq_norm, norm_neg] using hhnorm))
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (norm_nonneg h) n)
  have hI2 := logLaplacianPV_annulus_le hΩ huL hr0 hsub hmin hpos
  have hI3 := exterior_div_norm_pow_gt hn hΩ huL hfin hmin hpos
  have hinner :
      (1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) r, (2 * u z - u (z + h) - u (z - h)) / ‖h‖ ^ n) +
        (∫ y in ball z 1 \ ball z r, (u z - u y) / ‖z - y‖ ^ n) -
        (∫ y in (ball z 1)ᶜ, u y / ‖z - y‖ ^ n) <
      u z * ((∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
        (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) := by
    linarith
  have hmul := mul_lt_mul_of_pos_left hinner (logLaplacianConst_pos hn)
  linarith [hmul]

/-- At a nonpositive interior minimum `z ∈ Ω` where `Ω \ B_1(z)` has finite measure, `u > 0` on
`Ωᶜ`, and `∫_{B_1(z) \ Ω} ‖z - y‖^{-n} dy ≥ ∫_{Ω \ B_1(z)} ‖z - y‖^{-n} dy`, we have
`(-Δ)^L u(z) < 0`. -/
theorem logLaplacianPV_lt_zero_of_isMinOn_nonpos (hn : 1 ≤ n) {u : ℝ^[n] → ℝ}
    {Ω : Set ℝ^[n]} (hΩ : IsOpen Ω) (huL : InLogTailSpace u) (huC : IsC11LocOn u Ω)
    {z : ℝ^[n]} (hz : z ∈ Ω) (hfin : volume (Ω \ ball z 1) < ⊤)
    (hmin : IsMinOn u Ω z) (huz : u z ≤ 0) (hpos : ∀ y ∈ Ωᶜ, 0 < u y)
    (hgeom : 0 ≤ (∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
      (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) :
    logLaplacianPV u z < 0 := by
  have hlt := logLaplacianPV_lt_of_isMinOn hn hΩ huL huC hz hfin hmin hpos
  have hle : logLaplacianConst n * u z *
      ((∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
        (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (logLaplacianConst_pos hn).le huz) hgeom
  exact hlt.trans_le hle

/-- At a nonpositive interior minimum `z ∈ Ω` where `Ω \ B_1(z)` has finite measure, `u > 0` on
`Ωᶜ`, and `C_n (∫_{B_1(z) \ Ω} ‖z - y‖^{-n} dy - ∫_{Ω \ B_1(z)} ‖z - y‖^{-n} dy) + ρ_n ≥ 0`, we
have `L_Δ u(z) < 0`. -/
theorem logLaplacian_lt_zero_of_isMinOn_nonpos (hn : 1 ≤ n) {u : ℝ^[n] → ℝ}
    {Ω : Set ℝ^[n]} (hΩ : IsOpen Ω) (huL : InLogTailSpace u) (huC : IsC11LocOn u Ω)
    {z : ℝ^[n]} (hz : z ∈ Ω) (hfin : volume (Ω \ ball z 1) < ⊤)
    (hmin : IsMinOn u Ω z) (huz : u z ≤ 0) (hpos : ∀ y ∈ Ωᶜ, 0 < u y)
    (hgeom : 0 ≤ logLaplacianConst n *
        ((∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
          (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) +
      logLaplacianShift n) :
    logLaplacian u z < 0 := by
  rw [logLaplacian_def]
  have hlt := logLaplacianPV_lt_of_isMinOn hn hΩ huL huC hz hfin hmin hpos
  have hle : u z * (logLaplacianConst n *
        ((∫ y in ball z 1 \ Ω, 1 / ‖z - y‖ ^ n) -
          (∫ y in Ω \ ball z 1, 1 / ‖z - y‖ ^ n)) +
      logLaplacianShift n) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg huz hgeom
  linarith

/-- On any unit ball `B_1(x₀)`, every interior point `z ∈ B_1(x₀)` satisfies
`∫_{B_1(z) \ B_1(x₀)} ‖z - y‖^{-n} dy ≥ ∫_{B_1(x₀) \ B_1(z)} ‖z - y‖^{-n} dy`. -/
theorem ball_kernel_diff_nonneg {x₀ z : ℝ^[n]} (hz : z ∈ ball x₀ 1) :
    0 ≤ (∫ y in ball z 1 \ ball x₀ 1, 1 / ‖z - y‖ ^ n) -
      (∫ y in ball x₀ 1 \ ball z 1, 1 / ‖z - y‖ ^ n) := by
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have hm1 : MeasurableSet (ball z 1 \ ball x₀ 1) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hm2 : MeasurableSet (ball x₀ 1 \ ball z 1) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hfin1 : volume (ball z 1 \ ball x₀ 1) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hfin2 : volume (ball x₀ 1 \ ball z 1) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hint_one1 : IntegrableOn (fun _ : ℝ^[n] ↦ (1 : ℝ)) (ball z 1 \ ball x₀ 1) volume :=
    integrableOn_const hfin1.ne
  have hint_one2 : IntegrableOn (fun _ : ℝ^[n] ↦ (1 : ℝ)) (ball x₀ 1 \ ball z 1) volume :=
    integrableOn_const hfin2.ne
  have hsub1 : ball z 1 \ ball x₀ 1 ⊆ ball z 1 \ ball z r :=
    fun y hy ↦ ⟨hy.1, fun h ↦ hy.2 (hr_sub h)⟩
  have hint_k1 : IntegrableOn (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n) (ball z 1 \ ball x₀ 1) volume :=
    (integrableOn_const_div_norm_pow_ball_diff (x := z) (R := 1) 1 hr0).mono_set hsub1
  have hint_k2 : IntegrableOn (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n) (ball x₀ 1 \ ball z 1) volume := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ 1 / ‖z - y‖ ^ n)
        (volume.restrict (ball x₀ 1 \ ball z 1)) := by
      have hinv : Measurable (fun y : ℝ^[n] ↦ (‖z - y‖ ^ n)⁻¹) :=
        ((continuous_const.sub continuous_id).norm.pow n).measurable.inv
      exact hinv.aestronglyMeasurable.congr (Eventually.of_forall fun y ↦ (one_div _).symm)
    refine hint_one2.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hm2] with y hy
    have hzy : 1 ≤ ‖z - y‖ := by
      have h := hy.2
      rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (pow_nonneg (norm_nonneg _) n))]
    exact div_le_one_of_le₀ (one_le_pow₀ hzy) (by positivity)
  have hlow : ∫ _ in ball z 1 \ ball x₀ 1, (1 : ℝ) ≤
      ∫ y in ball z 1 \ ball x₀ 1, 1 / ‖z - y‖ ^ n := by
    refine setIntegral_mono_on hint_one1 hint_k1 hm1 fun y hy ↦ ?_
    have hzy_lt : ‖z - y‖ < 1 := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy.1
    have hne : y ≠ z := fun h ↦ hy.2 (h ▸ hz)
    have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hpow_pos : 0 < ‖z - y‖ ^ n := pow_pos hzy_pos n
    have hpow_le : ‖z - y‖ ^ n ≤ 1 := pow_le_one₀ hzy_pos.le hzy_lt.le
    exact (one_le_div hpow_pos).mpr hpow_le
  have hhigh : ∫ y in ball x₀ 1 \ ball z 1, 1 / ‖z - y‖ ^ n ≤
      ∫ _ in ball x₀ 1 \ ball z 1, (1 : ℝ) := by
    refine setIntegral_mono_on hint_k2 hint_one2 hm2 fun y hy ↦ ?_
    have hzy : 1 ≤ ‖z - y‖ := by
      have h := hy.2
      rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h
    exact div_le_one_of_le₀ (one_le_pow₀ hzy) (by positivity)
  have hsymm : ∫ _ in ball z 1 \ ball x₀ 1, (1 : ℝ) =
      ∫ _ in ball x₀ 1 \ ball z 1, (1 : ℝ) := by
    have hpres := volume.measurePreserving_sub_left (z + x₀)
    have hpre : (fun y : ℝ^[n] ↦ (z + x₀) - y) ⁻¹' (ball x₀ 1 \ ball z 1) =
        ball z 1 \ ball x₀ 1 := by
      ext y
      simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm]
      have h1 : (z + x₀ - y) - x₀ = z - y := by abel
      have h2 : (z + x₀ - y) - z = x₀ - y := by abel
      rw [h1, h2, norm_sub_rev z y, norm_sub_rev x₀ y]
    have h := hpres.setIntegral_preimage_emb (measurableEmbedding_subLeft (z + x₀))
      (fun _ : ℝ^[n] ↦ (1 : ℝ)) (ball x₀ 1 \ ball z 1)
    rwa [hpre] at h
  linarith

private lemma exists_isMinOn_interior_of_nonpos {u : ℝ^[n] → ℝ} {Ω : Set ℝ^[n]}
    (hΩb : Bornology.IsBounded Ω) (huCont : ContinuousOn u (closure Ω))
    (hpos : ∀ y ∈ Ωᶜ, 0 < u y) {x : ℝ^[n]} (hx : x ∈ Ω) (hux : u x ≤ 0) :
    ∃ z ∈ Ω, IsMinOn u Ω z ∧ u z ≤ 0 := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  have hcl_sub : closure Ω ⊆ closedBall 0 R := closure_minimal hR isClosed_closedBall
  have hcomp : IsCompact (closure Ω) :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure hcl_sub
  have hne : (closure Ω).Nonempty := ⟨x, subset_closure hx⟩
  obtain ⟨z, hz_cl, hz_min⟩ := hcomp.exists_isMinOn hne huCont
  have huz : u z ≤ 0 := (hz_min (subset_closure hx)).trans hux
  have hz : z ∈ Ω := by
    by_contra hz_not
    exact absurd (hpos z hz_not) (not_lt.mpr huz)
  exact ⟨z, hz, fun y hy ↦ hz_min (subset_closure hy), huz⟩

/-- Strong maximum principle for the principal-value logarithmic Laplacian `(-Δ)^L` on a unit ball
`B_1(x₀)` in any dimension `n ≥ 1`. -/
theorem pos_of_logLaplacianPV_nonneg_ball (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {x₀ : ℝ^[n]}
    (huL : InLogTailSpace u) (huC : IsC11LocOn u (ball x₀ 1))
    (huCont : ContinuousOn u (closedBall x₀ 1))
    (hpos : ∀ y ∈ (ball x₀ 1)ᶜ, 0 < u y)
    (hge : ∀ x ∈ ball x₀ 1, 0 ≤ logLaplacianPV u x) :
    ∀ x ∈ ball x₀ 1, 0 < u x := by
  intro x hx
  by_contra hnot
  have hux : u x ≤ 0 := not_lt.mp hnot
  have huCont_cl : ContinuousOn u (closure (ball x₀ 1)) := by
    rwa [closure_ball x₀ one_ne_zero]
  obtain ⟨z, hz, hmin, huz⟩ :=
    exists_isMinOn_interior_of_nonpos isBounded_ball huCont_cl hpos hx hux
  have hfin : volume (ball x₀ 1 \ ball z 1) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hlt := logLaplacianPV_lt_zero_of_isMinOn_nonpos hn isOpen_ball huL huC hz hfin
    hmin huz hpos (ball_kernel_diff_nonneg hz)
  exact absurd (hge z hz) (not_le.mpr hlt)

/-- Chen–Weth strong maximum principle for the full logarithmic Laplacian `L_Δ` on bounded open
domains `Ω` satisfying
`C_n (∫_{B_1(x) \ Ω} ‖x - y‖^{-n} dy - ∫_{Ω \ B_1(x)} ‖x - y‖^{-n} dy) + ρ_n ≥ 0`
for all `x ∈ Ω`. -/
theorem pos_of_logLaplacian_nonneg_of_bounded (hn : 1 ≤ n) {u : ℝ^[n] → ℝ}
    {Ω : Set ℝ^[n]} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (huL : InLogTailSpace u) (huC : IsC11LocOn u Ω)
    (huCont : ContinuousOn u (closure Ω))
    (hpos : ∀ y ∈ Ωᶜ, 0 < u y)
    (hge : ∀ x ∈ Ω, 0 ≤ logLaplacian u x)
    (hgeom : ∀ x ∈ Ω, 0 ≤ logLaplacianConst n *
        ((∫ y in ball x 1 \ Ω, 1 / ‖x - y‖ ^ n) -
          (∫ y in Ω \ ball x 1, 1 / ‖x - y‖ ^ n)) +
      logLaplacianShift n) :
    ∀ x ∈ Ω, 0 < u x := by
  intro x hx
  by_contra hnot
  have hux : u x ≤ 0 := not_lt.mp hnot
  obtain ⟨z, hz, hmin, huz⟩ :=
    exists_isMinOn_interior_of_nonpos hΩb huCont hpos hx hux
  have hfin : volume (Ω \ ball z 1) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt hΩb.measure_lt_top
  have hlt := logLaplacian_lt_zero_of_isMinOn_nonpos hn hΩ huL huC hz hfin
    hmin huz hpos (hgeom z hz)
  exact absurd (hge z hz) (not_le.mpr hlt)

/-- Strong maximum principle for the full logarithmic Laplacian `L_Δ` on a unit ball `B_1(x₀)` in
every dimension `n ≥ 2`. -/
theorem pos_of_logLaplacian_nonneg_ball (hn : 2 ≤ n) {u : ℝ^[n] → ℝ} {x₀ : ℝ^[n]}
    (huL : InLogTailSpace u) (huC : IsC11LocOn u (ball x₀ 1))
    (huCont : ContinuousOn u (closedBall x₀ 1))
    (hpos : ∀ y ∈ (ball x₀ 1)ᶜ, 0 < u y)
    (hge : ∀ x ∈ ball x₀ 1, 0 ≤ logLaplacian u x) :
    ∀ x ∈ ball x₀ 1, 0 < u x := by
  have hn1 : 1 ≤ n := by omega
  have huCont_cl : ContinuousOn u (closure (ball x₀ 1)) := by
    rwa [closure_ball x₀ one_ne_zero]
  refine pos_of_logLaplacian_nonneg_of_bounded hn1 isOpen_ball isBounded_ball huL huC
    huCont_cl hpos hge fun x hx ↦ ?_
  have h1 := mul_nonneg (logLaplacianConst_pos hn1).le (ball_kernel_diff_nonneg hx)
  have h2 := (logLaplacianShift_pos hn).le
  linarith

end MaximumPrinciple

/-! ### Sharpness counterexample on the unit interval (`n = 1`) -/

section CounterexampleOneD

private def lineToEucl : ℝ ≃ₗᵢ[ℝ] ℝ^[1] where
  toFun t := WithLp.toLp 2 (fun _ ↦ t)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' t := by
    dsimp only
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma lineToEucl_symm_apply (y : ℝ^[1]) : lineToEucl.symm y = y 0 := rfl

private lemma norm_euclOne_eq_abs (y : ℝ^[1]) : ‖y‖ = |y 0| := by
  have h : lineToEucl (y 0) = y := lineToEucl.apply_symm_apply y
  conv_lhs => rw [← h]
  rw [lineToEucl.norm_map, Real.norm_eq_abs]

private lemma norm_sub_euclOne_eq_abs (x y : ℝ^[1]) : ‖x - y‖ = |x 0 - y 0| := by
  rw [norm_euclOne_eq_abs]
  rfl

private def bumpOne (y : ℝ^[1]) : ℝ := max 0 (1 - ‖y‖ ^ 2)

private def decayOne (y : ℝ^[1]) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

private lemma continuous_bumpOne : Continuous bumpOne :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))

private lemma continuous_decayOne : Continuous decayOne :=
  Continuous.inv₀ (continuous_const.add (continuous_norm.pow 2)) fun _ ↦ by positivity

private lemma isC11LocOn_congr {n : ℕ} {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (h : Set.EqOn u v U) (hv : IsC11LocOn v U) : IsC11LocOn u U := by
  rw [isC11LocOn_iff] at hv ⊢
  refine ⟨hv.1.congr h, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hv.2 hx
  have hnhds : U ∩ t ∈ 𝓝[U] x := Filter.inter_mem self_mem_nhdsWithin ht
  refine ⟨K, U ∩ t, hnhds, fun y hy z hz ↦ ?_⟩
  have hy_eq : u =ᶠ[𝓝 y] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hy.1) h
  have hz_eq : u =ᶠ[𝓝 z] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hz.1) h
  rw [hy_eq.fderiv_eq, hz_eq.fderiv_eq]
  exact hlip hy.2 hz.2

private lemma inLogTailSpace_bumpOne : InLogTailSpace bumpOne := by
  rw [inLogTailSpace_iff]
  have hpres := lineToEucl.measurePreserving
  rw [← hpres.integrable_comp_emb lineToEucl.toHomeomorph.measurableEmbedding]
  have hdom : Integrable (fun s : ℝ ↦ 2 * (1 + s ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul 2
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ bumpOne (lineToEucl s) / (1 + ‖lineToEucl s‖ ^ 1)) volume := by
    have hc : Continuous (fun s : ℝ ↦ bumpOne (lineToEucl s) / (1 + ‖lineToEucl s‖ ^ 1)) := by
      refine Continuous.div (continuous_bumpOne.comp lineToEucl.continuous) ?_
        (fun _ ↦ by positivity)
      exact continuous_const.add (lineToEucl.continuous.norm.pow 1)
    exact hc.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
  have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
  dsimp only [Function.comp_def, bumpOne]
  rw [pow_one, hn, Real.norm_eq_abs, abs_div, abs_of_nonneg (le_max_left _ _),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + |s|), sq_abs]
  rcases le_total 1 (s ^ 2) with hs | hs
  · rw [max_eq_left (sub_nonpos.mpr hs), zero_div]
    positivity
  · rw [max_eq_right (sub_nonneg.mpr hs)]
    have hinv : (1 - s ^ 2) / (1 + |s|) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg s, abs_nonneg s]) (by positivity)
    have h5 : (1 : ℝ) ≤ 2 * (1 + s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (by linarith)
    exact hinv.trans h5

private lemma inLogTailSpace_decayOne : InLogTailSpace decayOne := by
  rw [inLogTailSpace_iff]
  have hpres := lineToEucl.measurePreserving
  rw [← hpres.integrable_comp_emb lineToEucl.toHomeomorph.measurableEmbedding]
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ decayOne (lineToEucl s) / (1 + ‖lineToEucl s‖ ^ 1)) volume := by
    have hc : Continuous (fun s : ℝ ↦ decayOne (lineToEucl s) / (1 + ‖lineToEucl s‖ ^ 1)) := by
      refine Continuous.div (continuous_decayOne.comp lineToEucl.continuous) ?_
        (fun _ ↦ by positivity)
      exact continuous_const.add (lineToEucl.continuous.norm.pow 1)
    exact hc.aestronglyMeasurable
  refine integrable_inv_one_add_sq.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
  have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
  dsimp only [Function.comp_def, decayOne]
  rw [pow_one, hn, sq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + s ^ 2)),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + |s|)]
  exact div_le_self (inv_nonneg.mpr (by positivity)) (by linarith [abs_nonneg s])

private lemma isC11LocOn_bumpOne_ball : IsC11LocOn bumpOne (ball (0 : ℝ^[1]) 1) := by
  let q : ℝ^[1] → ℝ := fun y ↦ 1 - (lineToEucl.symm y) ^ 2
  have hq_deriv : ∀ y : ℝ^[1],
      HasFDerivAt q ((-2 * lineToEucl.symm y) • lineToEucl.symm.toContinuousLinearMap) y := by
    intro y
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * (lineToEucl.symm y))
        (lineToEucl.symm y) := by
      exact (((hasDerivAt_pow 2 (lineToEucl.symm y)).neg).const_add 1).congr_deriv (by ring)
    have hc := h1.comp_hasFDerivAt y lineToEucl.symm.toContinuousLinearMap.hasFDerivAt
    have heq : ((fun s : ℝ ↦ 1 - s ^ 2) ∘ lineToEucl.symm) = q := rfl
    rw [heq] at hc
    simpa [smul_eq_mul] using hc
  have hq_diff : Differentiable ℝ q := fun y ↦ (hq_deriv y).differentiableAt
  have hq_lip : LipschitzWith 2 (fderiv ℝ q) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro y z
    rw [(hq_deriv y).fderiv, (hq_deriv z).fderiv, ← sub_smul, norm_smul]
    have hnorm_lin : ‖lineToEucl.symm.toContinuousLinearMap‖ ≤ 1 :=
      lineToEucl.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    have hdiff : ‖-2 * lineToEucl.symm y - -2 * lineToEucl.symm z‖ = 2 * ‖y - z‖ := by
      have hs : -2 * lineToEucl.symm y - -2 * lineToEucl.symm z = -2 * (y 0 - z 0) := by
        simp [lineToEucl_symm_apply]; ring
      rw [hs, Real.norm_eq_abs, abs_mul, show |-2| = (2 : ℝ) by norm_num, norm_sub_euclOne_eq_abs]
    calc
      ‖-2 * lineToEucl.symm y - -2 * lineToEucl.symm z‖ *
          ‖lineToEucl.symm.toContinuousLinearMap‖
        = (2 * ‖y - z‖) * ‖lineToEucl.symm.toContinuousLinearMap‖ := by rw [hdiff]
      _ ≤ (2 * ‖y - z‖) * 1 := mul_le_mul_of_nonneg_left hnorm_lin (by positivity)
      _ = 2 * ‖y - z‖ := mul_one _
  have hq_c11 : IsC11LocOn q (ball (0 : ℝ^[1]) 1) := by
    rw [isC11LocOn_iff]
    exact ⟨hq_diff.differentiableOn, hq_lip.locallyLipschitz.locallyLipschitzOn⟩
  refine isC11LocOn_congr isOpen_ball (fun y hy ↦ ?_) hq_c11
  have hy_lt : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
  have hy_sq : (y 0) ^ 2 < 1 := by
    have : ‖y‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hy_lt (norm_nonneg _) (by norm_num)
    simpa [norm_euclOne_eq_abs] using this
  dsimp only [bumpOne, q]
  rw [norm_euclOne_eq_abs, sq_abs]
  exact max_eq_right (by linarith)

private lemma decayOne_lipschitzWith_fderiv :
    Differentiable ℝ decayOne ∧ LipschitzWith 2 (fderiv ℝ decayOne) := by
  let φ : ℝ → ℝ := fun s ↦ (1 + s ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun s ↦ -2 * s / (1 + s ^ 2) ^ 2
  let φ'' : ℝ → ℝ := fun s ↦ (6 * s ^ 2 - 2) / (1 + s ^ 2) ^ 3
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
    refine (hden.inv (by positivity)).congr_deriv ?_
    dsimp only [φ']; ring
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have hnum : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2)
    have hden : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ 2) (4 * s * (1 + s ^ 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s := by
        simpa using ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp only [φ'']
    have hpos : 0 < 1 + s ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  have hφ''_bound : ∀ s : ℝ, ‖φ'' s‖ ≤ (2 : ℝ) := by
    intro s
    dsimp only [φ'']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + s ^ 2) ^ 3),
      div_le_iff₀ (by positivity)]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have h4 : 0 ≤ (s ^ 2) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ (s ^ 2) ^ 3 := by positivity
    have hcube : (1 + s ^ 2) ^ 3 = 1 + 3 * s ^ 2 + 3 * (s ^ 2) ^ 2 + (s ^ 2) ^ 3 := by ring
    rw [hcube, abs_le]
    constructor <;> linarith
  have hφ'_lip : LipschitzWith 2 φ' :=
    lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hφ'_deriv s).differentiableAt) fun s ↦ by
      rw [(hφ'_deriv s).deriv]
      exact mod_cast hφ''_bound s
  have hdec_deriv : ∀ y : ℝ^[1],
      HasFDerivAt decayOne
        ((φ' (lineToEucl.symm y)) • lineToEucl.symm.toContinuousLinearMap) y := by
    intro y
    have hc := (hφ_deriv (lineToEucl.symm y)).comp_hasFDerivAt y
      lineToEucl.symm.toContinuousLinearMap.hasFDerivAt
    have heq : (φ ∘ lineToEucl.symm) = decayOne := by
      ext z
      simp [decayOne, φ, norm_euclOne_eq_abs, lineToEucl_symm_apply]
    rw [heq] at hc
    simpa [smul_eq_mul] using hc
  refine ⟨fun y ↦ (hdec_deriv y).differentiableAt, ?_⟩
  rw [lipschitzWith_iff_norm_sub_le]
  intro y z
  rw [(hdec_deriv y).fderiv, (hdec_deriv z).fderiv, ← sub_smul, norm_smul]
  have hnorm_lin : ‖lineToEucl.symm.toContinuousLinearMap‖ ≤ 1 :=
    lineToEucl.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hlip : ‖φ' (lineToEucl.symm y) - φ' (lineToEucl.symm z)‖ ≤
      2 * ‖lineToEucl.symm y - lineToEucl.symm z‖ := by
    simpa using hφ'_lip.norm_sub_le (lineToEucl.symm y) (lineToEucl.symm z)
  have hdiff : ‖lineToEucl.symm y - lineToEucl.symm z‖ = ‖y - z‖ := by
    rw [Real.norm_eq_abs, lineToEucl_symm_apply, lineToEucl_symm_apply, norm_sub_euclOne_eq_abs]
  calc ‖φ' (lineToEucl.symm y) - φ' (lineToEucl.symm z)‖ *
        ‖lineToEucl.symm.toContinuousLinearMap‖
    ≤ (2 * ‖lineToEucl.symm y - lineToEucl.symm z‖) * 1 :=
      mul_le_mul hlip hnorm_lin (norm_nonneg _) (by positivity)
    _ = 2 * ‖y - z‖ := by rw [hdiff, mul_one]

private lemma isC11LocOn_decayOne : IsC11LocOn decayOne (ball (0 : ℝ^[1]) 1) := by
  rw [isC11LocOn_iff]
  exact ⟨decayOne_lipschitzWith_fderiv.1.differentiableOn,
    decayOne_lipschitzWith_fderiv.2.locallyLipschitz.locallyLipschitzOn⟩

private lemma intervalIntegral_inv_sub_left {t a b : ℝ} (hb : b < t) (ha : a ≤ b) :
    ∫ s in a..b, 1 / (t - s) = Real.log (t - a) - Real.log (t - b) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) t,
    integral_one_div_of_pos (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith)]

private lemma intervalIntegral_inv_sub_right {t a b : ℝ} (ha : t < a) (hab : a ≤ b) :
    ∫ s in a..b, 1 / (s - t) = Real.log (b - t) - Real.log (a - t) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ 1 / u) t,
    integral_one_div_of_pos (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith)]

private lemma intervalIntegral_const_add_id (t a b : ℝ) :
    ∫ s in a..b, (t + s) = (b - a) * t + (b ^ 2 - a ^ 2) / 2 := by
  have hadd := intervalIntegral.integral_add (a := a) (b := b)
    (f := fun _ : ℝ ↦ t) (g := fun s : ℝ ↦ s)
    (continuous_const.intervalIntegrable (μ := volume) a b)
    (continuous_id.intervalIntegrable (μ := volume) a b)
  rw [hadd, intervalIntegral.integral_const, smul_eq_mul, integral_id]

private lemma intervalIntegral_one_sub_sq_div_sub_left {t ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 + t) :
    ∫ s in (-1)..(t - ε), (1 - s ^ 2) / (t - s) =
      (1 - t ^ 2) * (Real.log (1 + t) - Real.log ε) +
        ((t - ε + 1) * t + ((t - ε) ^ 2 - 1) / 2) := by
  have hle : -1 ≤ t - ε := by linarith
  have hcongr : ∫ s in (-1)..(t - ε), (1 - s ^ 2) / (t - s) =
      ∫ s in (-1)..(t - ε), ((1 - t ^ 2) * (1 / (t - s)) + (t + s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle] at hs
    have hpos : 0 < t - s := by linarith [hs.2]
    field_simp [hpos.ne']; ring
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ (1 - t ^ 2) * (1 / (t - s))) volume (-1) (t - ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact continuousOn_const.mul (continuousOn_const.div
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by linarith [hs.2])
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ t + s) volume (-1) (t - ε) :=
    (continuous_const.add continuous_id).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add
    (f := fun s : ℝ ↦ (1 - t ^ 2) * (1 / (t - s))) (g := fun s : ℝ ↦ t + s) hint1 hint2
  rw [hcongr, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sub_left (by linarith) hle, intervalIntegral_const_add_id]
  have h1 : t - (-1 : ℝ) = 1 + t := by ring
  have h2 : t - (t - ε) = ε := by ring
  rw [h1, h2]
  ring

private lemma intervalIntegral_one_sub_sq_div_sub_right {t ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 - t) :
    ∫ s in (t + ε)..1, (1 - s ^ 2) / (s - t) =
      (1 - t ^ 2) * (Real.log (1 - t) - Real.log ε) -
        ((1 - (t + ε)) * t + (1 - (t + ε) ^ 2) / 2) := by
  have hle : t + ε ≤ 1 := by linarith
  have hcongr : ∫ s in (t + ε)..1, (1 - s ^ 2) / (s - t) =
      ∫ s in (t + ε)..1, ((1 - t ^ 2) * (1 / (s - t)) - (t + s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle] at hs
    have hpos : 0 < s - t := by linarith [hs.1]
    field_simp [hpos.ne']; ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (1 - t ^ 2) * (1 / (s - t))) volume (t + ε) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact continuousOn_const.mul (continuousOn_const.div
      (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by linarith [hs.1])
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ t + s) volume (t + ε) 1 :=
    (continuous_const.add continuous_id).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_sub
    (f := fun s : ℝ ↦ (1 - t ^ 2) * (1 / (s - t))) (g := fun s : ℝ ↦ t + s) hint1 hint2
  rw [hcongr, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sub_right (by linarith) hle, intervalIntegral_const_add_id]
  have h1 : (t + ε) - t = ε := by ring
  rw [h1]
  ring

private lemma setIntegral_real_compl_ball_eq {f : ℝ → ℝ} {t ε a b : ℝ}
    (hε : 0 < ε) (ha : a ≤ t - ε) (hb : t + ε ≤ b)
    (hsupp_left : ∀ s ≤ a, f s = 0) (hsupp_right : ∀ s ≥ b, f s = 0)
    (hint : IntegrableOn (fun s : ℝ ↦ f s / |t - s|) (ball t ε)ᶜ volume) :
    ∫ s in (ball t ε)ᶜ, f s / |t - s| =
      (∫ s in a..(t - ε), f s / (t - s)) +
        (∫ s in (t + ε)..b, f s / (s - t)) := by
  have hsplit : (ball t ε)ᶜ = Iic (t - ε) ∪ Ici (t + ε) := by
    ext s
    simp only [mem_compl_iff, mem_ball, Real.dist_eq, abs_sub_comm, not_lt, mem_union, mem_Iic,
      mem_Ici, le_abs']
    constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl (by linarith)]
  have hdisj : Disjoint (Iic (t - ε)) (Ici (t + ε)) := by
    rw [Set.disjoint_left]
    intro s h1 h2
    linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  have hint_l : IntegrableOn (fun s : ℝ ↦ f s / |t - s|) (Iic (t - ε)) volume :=
    hint.mono_set (by rw [hsplit]; exact subset_union_left)
  have hint_r : IntegrableOn (fun s : ℝ ↦ f s / |t - s|) (Ici (t + ε)) volume :=
    hint.mono_set (by rw [hsplit]; exact subset_union_right)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici hint_l hint_r]
  have hleft : ∫ s in Iic (t - ε), f s / |t - s| = ∫ s in a..(t - ε), f s / (t - s) := by
    have hs_eq : Iic (t - ε) = Iic a ∪ Ioc a (t - ε) := by
      ext s
      simp only [mem_union, mem_Iic, mem_Ioc]
      constructor
      · intro h
        by_cases h1 : s ≤ a
        · exact Or.inl h1
        · exact Or.inr ⟨not_le.mp h1, h⟩
      · rintro (h | h) <;> linarith
    have hs_disj : Disjoint (Iic a) (Ioc a (t - ε)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (mem_Iic.mp h1) (mem_Ioc.mp h2).1
    rw [hs_eq, setIntegral_union hs_disj measurableSet_Ioc
      (hint_l.mono_set (by rw [hs_eq]; exact subset_union_left))
      (hint_l.mono_set (by rw [hs_eq]; exact subset_union_right))]
    have hzero : ∫ s in Iic a, f s / |t - s| = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hsupp_left s (mem_Iic.mp hs)]
    rw [hzero, zero_add, intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [abs_of_pos (by linarith [(mem_Ioc.mp hs).2])]
  have hright : ∫ s in Ici (t + ε), f s / |t - s| = ∫ s in (t + ε)..b, f s / (s - t) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    have hs_eq : Ioi (t + ε) = Ioc (t + ε) b ∪ Ioi b := by
      ext s
      simp only [mem_union, mem_Ioi, mem_Ioc]
      constructor
      · intro h
        by_cases h1 : s ≤ b
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (not_le.mp h1)
      · rintro (h | h) <;> linarith
    have hs_disj : Disjoint (Ioc (t + ε) b) (Ioi b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (mem_Ioc.mp h1).2 (mem_Ioi.mp h2)
    have hint_r' : IntegrableOn (fun s : ℝ ↦ f s / |t - s|) (Ioi (t + ε)) volume :=
      hint_r.mono_set Ioi_subset_Ici_self
    rw [hs_eq, setIntegral_union hs_disj measurableSet_Ioi
      (hint_r'.mono_set (by rw [hs_eq]; exact subset_union_left))
      (hint_r'.mono_set (by rw [hs_eq]; exact subset_union_right))]
    have hzero : ∫ s in Ioi b, f s / |t - s| = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        simp [hsupp_right s (mem_Ioi.mp hs).le]
    rw [hzero, add_zero, intervalIntegral.integral_of_le hb]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [abs_sub_comm, abs_of_pos (by linarith [(mem_Ioc.mp hs).1])]
  rw [hleft, hright]

private lemma integral_ball_indicator_compl_eq {t ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hint : IntegrableOn
      (fun s : ℝ ↦ (ball t 1).indicator (fun _ ↦ 1 - t ^ 2) s / |t - s|) (ball t ε)ᶜ volume) :
    ∫ s in (ball t ε)ᶜ, (ball t 1).indicator (fun _ ↦ 1 - t ^ 2) s / |t - s| =
      -2 * (1 - t ^ 2) * Real.log ε := by
  let f₁ : ℝ → ℝ := (ball t 1).indicator (fun _ ↦ 1 - t ^ 2)
  have h1 := setIntegral_real_compl_ball_eq hε (a := t - 1) (b := t + 1) (by linarith)
    (by linarith)
    (fun s hs ↦ by
      have : s ∉ ball t 1 := by
        rw [mem_ball, Real.dist_eq, not_lt, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      simp [indicator_of_notMem this])
    (fun s hs ↦ by
      have : s ∉ ball t 1 := by
        rw [mem_ball, Real.dist_eq, not_lt, abs_of_nonneg (by linarith)]
        linarith
      simp [indicator_of_notMem this])
    hint
  have hl : ∫ s in (t - 1)..(t - ε), f₁ s / (t - s) = -(1 - t ^ 2) * Real.log ε := by
    have h_id : ∫ s in (t - 1)..(t - ε), (1 - t ^ 2) / (t - s) = -(1 - t ^ 2) * Real.log ε := by
      have hf : (fun s : ℝ ↦ (1 - t ^ 2) / (t - s)) = fun s ↦ (1 - t ^ 2) * (1 / (t - s)) := by
        ext s; ring
      rw [hf, intervalIntegral.integral_const_mul, intervalIntegral_inv_sub_left (by linarith)
        (by linarith)]
      have h1' : t - (t - 1) = 1 := by ring
      have h2' : t - (t - ε) = ε := by ring
      rw [h1', h2', Real.log_one, zero_sub]; ring
    rw [← h_id, intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t - ε),
      intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t - ε)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hmem : s ∈ ball t 1 := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    simp [f₁, indicator_of_mem hmem]
  have hr : ∫ s in (t + ε)..(t + 1), f₁ s / (s - t) = -(1 - t ^ 2) * Real.log ε := by
    have h_id : ∫ s in (t + ε)..(t + 1), (1 - t ^ 2) / (s - t) = -(1 - t ^ 2) * Real.log ε := by
      have hf : (fun s : ℝ ↦ (1 - t ^ 2) / (s - t)) = fun s ↦ (1 - t ^ 2) * (1 / (s - t)) := by
        ext s; ring
      rw [hf, intervalIntegral.integral_const_mul, intervalIntegral_inv_sub_right (by linarith)
        (by linarith)]
      have h1' : (t + 1) - t = 1 := by ring
      have h2' : (t + ε) - t = ε := by ring
      rw [h1', h2', Real.log_one, zero_sub]; ring
    rw [← h_id, intervalIntegral.integral_of_le (by linarith : t + ε ≤ t + 1),
      intervalIntegral.integral_of_le (by linarith : t + ε ≤ t + 1)]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hmem : s ∈ ball t 1 := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    simp [f₁, indicator_of_mem hmem]
  rw [h1, hl, hr]; ring

private lemma integral_bumpOne_compl_eq {t ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 - t) (hε2 : ε < 1 + t)
    (hint : IntegrableOn (fun s : ℝ ↦ bumpOne (lineToEucl s) / |t - s|) (ball t ε)ᶜ volume) :
    ∫ s in (ball t ε)ᶜ, bumpOne (lineToEucl s) / |t - s| =
      ((1 - t ^ 2) * (Real.log (1 + t) - Real.log ε) +
        ((t - ε + 1) * t + ((t - ε) ^ 2 - 1) / 2)) +
      ((1 - t ^ 2) * (Real.log (1 - t) - Real.log ε) -
        ((1 - (t + ε)) * t + (1 - (t + ε) ^ 2) / 2)) := by
  let f₂ : ℝ → ℝ := fun s ↦ bumpOne (lineToEucl s)
  have h2 := setIntegral_real_compl_ball_eq hε (a := -1) (b := 1) (by linarith) (by linarith)
    (fun s hs ↦ by
      dsimp only [f₂, bumpOne]
      have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
      rw [hn, sq_abs]; exact max_eq_left (by nlinarith))
    (fun s hs ↦ by
      dsimp only [f₂, bumpOne]
      have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
      rw [hn, sq_abs]; exact max_eq_left (by nlinarith))
    hint
  have hl : ∫ s in (-1)..(t - ε), f₂ s / (t - s) =
      (1 - t ^ 2) * (Real.log (1 + t) - Real.log ε) +
        ((t - ε + 1) * t + ((t - ε) ^ 2 - 1) / 2) := by
    rw [← intervalIntegral_one_sub_sq_div_sub_left hε hε2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith : -1 ≤ t - ε)] at hs
    have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
    dsimp only [f₂, bumpOne]
    rw [hn, sq_abs, max_eq_right (sub_nonneg.mpr hsq)]
  have hr : ∫ s in (t + ε)..1, f₂ s / (s - t) =
      (1 - t ^ 2) * (Real.log (1 - t) - Real.log ε) -
        ((1 - (t + ε)) * t + (1 - (t + ε) ^ 2) / 2) := by
    rw [← intervalIntegral_one_sub_sq_div_sub_right hε hε1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith : t + ε ≤ 1)] at hs
    have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
    dsimp only [f₂, bumpOne]
    rw [hn, sq_abs, max_eq_right (sub_nonneg.mpr hsq)]
  rw [h2, hl, hr]

private lemma logLaplacianPVTrunc_bumpOne_eq {x : ℝ^[1]} (hx : x ∈ ball (0 : ℝ^[1]) 1)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < min (1 - x 0) (1 + x 0)) :
    logLaplacianPVTrunc ε bumpOne x =
      -(1 - (x 0) ^ 2) * Real.log (1 - (x 0) ^ 2) + 1 - 3 * (x 0) ^ 2 - ε ^ 2 := by
  let t : ℝ := x 0
  have hx_norm : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have ht_abs : |t| < 1 := by rwa [← norm_euclOne_eq_abs]
  have ht_bounds : -1 < t ∧ t < 1 := abs_lt.mp ht_abs
  have hε1 : ε < 1 - t := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε2 : ε < 1 + t := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hε_one : ε < 1 := by linarith
  have hbx : bumpOne x = 1 - t ^ 2 := by
    have hsq : t ^ 2 < 1 := by
      have : |t| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht_abs (abs_nonneg _) (by norm_num)
      simpa [sq_abs] using this
    dsimp only [bumpOne, t]
    rw [norm_euclOne_eq_abs, sq_abs]
    exact max_eq_right (by linarith)
  rw [logLaplacianPVTrunc_def, logLaplacianConst_one, one_mul]
  have h0_eq : ∀ s : ℝ, (lineToEucl s) 0 = s := fun _ ↦ rfl
  have hpre : lineToEucl ⁻¹' (ball x ε)ᶜ = (ball t ε)ᶜ := by
    ext s
    simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm]
    rw [norm_sub_euclOne_eq_abs, h0_eq, Real.norm_eq_abs, abs_sub_comm]
  let f₁ : ℝ → ℝ := (ball t 1).indicator (fun _ ↦ 1 - t ^ 2)
  let f₂ : ℝ → ℝ := fun s ↦ bumpOne (lineToEucl s)
  have heq_integrand : ∀ s : ℝ,
      ((ball x 1).indicator (fun _ ↦ bumpOne x) (lineToEucl s) - bumpOne (lineToEucl s)) /
        ‖x - lineToEucl s‖ ^ 1 = (f₁ s - f₂ s) / |t - s| := by
    intro s
    have hball : lineToEucl s ∈ ball x 1 ↔ s ∈ ball t 1 := by
      simp only [mem_ball, dist_eq_norm]
      rw [norm_sub_euclOne_eq_abs, h0_eq, Real.norm_eq_abs, abs_sub_comm]
    have hdist : ‖x - lineToEucl s‖ ^ 1 = |t - s| := by
      rw [pow_one, norm_sub_euclOne_eq_abs, h0_eq]
    rw [hdist, hbx]
    by_cases hs : s ∈ ball t 1
    · simp [f₁, f₂, indicator_of_mem hs, indicator_of_mem (hball.mpr hs)]
    · simp [f₁, f₂, indicator_of_notMem hs, indicator_of_notMem (mt hball.mp hs)]
  have hpres := lineToEucl.measurePreserving
  have hemb := lineToEucl.toHomeomorph.measurableEmbedding
  have hpull :
      ∫ y in (ball x ε)ᶜ,
        ((ball x 1).indicator (fun _ ↦ bumpOne x) y - bumpOne y) / ‖x - y‖ ^ 1 =
      ∫ s in (ball t ε)ᶜ, (f₁ s - f₂ s) / |t - s| := by
    have h := hpres.setIntegral_preimage_emb hemb
      (fun y : ℝ^[1] ↦ ((ball x 1).indicator (fun _ ↦ bumpOne x) y - bumpOne y) / ‖x - y‖ ^ 1)
      (ball x ε)ᶜ
    rw [hpre] at h
    rw [← h]
    exact setIntegral_congr_fun isOpen_ball.measurableSet.compl fun s _ ↦ heq_integrand s
  rw [hpull]
  have hint_diff : IntegrableOn (fun s : ℝ ↦ (f₁ s - f₂ s) / |t - s|) (ball t ε)ᶜ volume := by
    have h := (hpres.integrableOn_comp_preimage hemb).mpr
      (integrableOn_logLaplacianPVTrunc_integrand inLogTailSpace_bumpOne x hε)
    rw [hpre] at h
    exact h.congr_fun (fun s _ ↦ heq_integrand s) isOpen_ball.measurableSet.compl
  have hint_2 : IntegrableOn (fun s : ℝ ↦ f₂ s / |t - s|) (ball t ε)ᶜ volume := by
    have h := (hpres.integrableOn_comp_preimage hemb).mpr
      (integrableOn_div_norm_pow_compl_ball inLogTailSpace_bumpOne x hε)
    rw [hpre] at h
    refine h.congr_fun (fun s _ ↦ ?_) isOpen_ball.measurableSet.compl
    dsimp only [Function.comp_def, f₂]
    rw [pow_one, norm_sub_euclOne_eq_abs, h0_eq]
  have hint_1 : IntegrableOn (fun s : ℝ ↦ f₁ s / |t - s|) (ball t ε)ᶜ volume := by
    refine (hint_diff.add hint_2).congr_fun (fun s _ ↦ ?_) isOpen_ball.measurableSet.compl
    dsimp only [Pi.add_apply]; ring
  have hsplit_int : ∫ s in (ball t ε)ᶜ, (f₁ s - f₂ s) / |t - s| =
      (∫ s in (ball t ε)ᶜ, f₁ s / |t - s|) - (∫ s in (ball t ε)ᶜ, f₂ s / |t - s|) := by
    rw [← integral_sub hint_1 hint_2]
    exact setIntegral_congr_fun isOpen_ball.measurableSet.compl fun s _ ↦ sub_div _ _ _
  have hlog : Real.log (1 + t) + Real.log (1 - t) = Real.log (1 - t ^ 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1; ring
  rw [hsplit_int, integral_ball_indicator_compl_eq hε hε_one hint_1,
    integral_bumpOne_compl_eq hε hε1 hε2 hint_2]
  have hring :
      -2 * (1 - t ^ 2) * Real.log ε -
        (((1 - t ^ 2) * (Real.log (1 + t) - Real.log ε) +
          ((t - ε + 1) * t + ((t - ε) ^ 2 - 1) / 2)) +
        ((1 - t ^ 2) * (Real.log (1 - t) - Real.log ε) -
          ((1 - (t + ε)) * t + (1 - (t + ε) ^ 2) / 2))) =
      -(1 - t ^ 2) * (Real.log (1 + t) + Real.log (1 - t)) + 1 - 3 * t ^ 2 - ε ^ 2 := by
    ring
  rw [hring, hlog]

private lemma logLaplacian_neg_bumpOne_ge {x : ℝ^[1]} (hx : x ∈ ball (0 : ℝ^[1]) 1) :
    2 * Real.eulerMascheroniConstant - 1 ≤ logLaplacian (fun y ↦ -bumpOne y) x := by
  let t : ℝ := x 0
  have hx_norm : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have ht_abs : |t| < 1 := by rwa [← norm_euclOne_eq_abs]
  have ht_bounds : -1 < t ∧ t < 1 := abs_lt.mp ht_abs
  have hm_pos : 0 < min (1 - t) (1 + t) := lt_min (by linarith) (by linarith)
  have htend : Tendsto (fun ε ↦ logLaplacianPVTrunc ε bumpOne x) (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 - t ^ 2) * Real.log (1 - t ^ 2) + 1 - 3 * t ^ 2)) := by
    have hpoly : Tendsto (fun ε : ℝ ↦ -(1 - t ^ 2) * Real.log (1 - t ^ 2) + 1 - 3 * t ^ 2 - ε ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(1 - t ^ 2) * Real.log (1 - t ^ 2) + 1 - 3 * t ^ 2)) := by
      have hc : Continuous (fun ε : ℝ ↦
          -(1 - t ^ 2) * Real.log (1 - t ^ 2) + 1 - 3 * t ^ 2 - ε ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hpoly.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm_pos] with ε hε
    exact (logLaplacianPVTrunc_bumpOne_eq hx hε.1 hε.2).symm
  have hpv : logLaplacianPV bumpOne x = -(1 - t ^ 2) * Real.log (1 - t ^ 2) + 1 - 3 * t ^ 2 := by
    rw [logLaplacianPV_def]
    exact htend.limUnder_eq
  have hneg_lap : logLaplacian (fun y ↦ -bumpOne y) x = -logLaplacian bumpOne x := by
    have heq : (fun y : ℝ^[1] ↦ -bumpOne y) = fun y ↦ (-1 : ℝ) * bumpOne y := by
      ext y; ring
    rw [heq, logLaplacian_const_mul le_rfl isOpen_ball inLogTailSpace_bumpOne
      isC11LocOn_bumpOne_ball (-1) hx]
    ring
  have hbx : bumpOne x = 1 - t ^ 2 := by
    have hsq : t ^ 2 < 1 := by
      have : |t| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht_abs (abs_nonneg _) (by norm_num)
      simpa [sq_abs] using this
    dsimp only [bumpOne, t]
    rw [norm_euclOne_eq_abs, sq_abs]
    exact max_eq_right (by linarith)
  have hval : logLaplacian (fun y ↦ -bumpOne y) x =
      (1 - t ^ 2) * Real.log (1 - t ^ 2) + 3 * t ^ 2 - 1 +
        2 * Real.eulerMascheroniConstant * (1 - t ^ 2) := by
    rw [hneg_lap, logLaplacian_def, hpv, hbx, logLaplacianShift_one]
    ring
  have hu_pos : 0 < 1 - t ^ 2 := by
    have : |t| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht_abs (abs_nonneg _) (by norm_num)
    rw [sq_abs] at this
    linarith
  have hlog_ge : -(t ^ 2) ≤ (1 - t ^ 2) * Real.log (1 - t ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hu_pos.ne'] at h2
    linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hdiff_ge : 0 ≤ (2 - 2 * Real.eulerMascheroniConstant) * t ^ 2 :=
    mul_nonneg (by linarith) ht2
  rw [hval]
  linarith

private lemma abs_logLaplacian_decayOne_lt_six {x : ℝ^[1]} :
    |logLaplacian decayOne x| < 6 := by
  have hpv := logLaplacianPV_eq_decomp (n := 1) le_rfl inLogTailSpace_decayOne (x := x)
    (r := 1) (K := 2) one_pos le_rfl decayOne_lipschitzWith_fderiv.1.differentiableOn
    decayOne_lipschitzWith_fderiv.2.lipschitzOnWith
  rw [logLaplacianConst_one, one_mul, sdiff_self, Measure.restrict_empty, integral_zero_measure,
    add_zero] at hpv
  have h_in_bound :
      |∫ h in ball (0 : ℝ^[1]) 1,
        (2 * decayOne x - decayOne (x + h) - decayOne (x - h)) / ‖h‖ ^ 1| ≤ 2 := by
    have hint_norm : IntegrableOn (fun h : ℝ^[1] ↦ 2 * ‖h‖) (ball (0 : ℝ^[1]) 1) volume := by
      have h1 : IntegrableOn (fun h : ℝ^[1] ↦ ‖h‖) (ball (0 : ℝ^[1]) 1) volume := by
        simpa only [Real.rpow_one] using
          TauCeti.integrableOn_norm_rpow_ball (E := ℝ^[1]) (mu := volume) (s := 1) (R := 1)
            (by simp)
      exact h1.const_mul 2
    have hmono := norm_integral_le_integral_norm
      (μ := volume.restrict (ball (0 : ℝ^[1]) 1))
      (fun h : ℝ^[1] ↦ (2 * decayOne x - decayOne (x + h) - decayOne (x - h)) / ‖h‖ ^ 1)
    have hle : ∫ h in ball (0 : ℝ^[1]) 1,
        ‖(2 * decayOne x - decayOne (x + h) - decayOne (x - h)) / ‖h‖ ^ 1‖ ≤
        ∫ h in ball (0 : ℝ^[1]) 1, 2 * ‖h‖ := by
      refine setIntegral_mono_on ?_ hint_norm isOpen_ball.measurableSet fun h hh ↦ ?_
      · have hint := integrableOn_second_diff_div_norm_pow
          (u := decayOne) (x := x) (r := 1) (K := 2)
          decayOne_lipschitzWith_fderiv.1.differentiableOn
          decayOne_lipschitzWith_fderiv.2.lipschitzOnWith
        exact hint.norm
      · by_cases h0 : h = 0
        · subst h0; simp
        · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
          have hsec := abs_second_diff_le_of_lipschitzOn_fderiv (x := x)
            decayOne_lipschitzWith_fderiv.1.differentiableOn
            decayOne_lipschitzWith_fderiv.2.lipschitzOnWith hh
          rw [pow_one, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          calc |2 * decayOne x - decayOne (x + h) - decayOne (x - h)|
            ≤ ((2 : ℝ≥0) : ℝ) * ‖h‖ ^ 2 := hsec
            _ = (2 * ‖h‖) * ‖h‖ := by norm_num; ring
    have heval : ∫ h in ball (0 : ℝ^[1]) 1, 2 * ‖h‖ = 2 := by
      have hrad := TauCeti.integral_norm_rpow_ball (E := ℝ^[1]) (mu := volume)
        (s := 1) (by simp) zero_le_one
      have hfin : Module.finrank ℝ ℝ^[1] = 1 := finrank_euclideanSpace_fin
      have hvol : volume.real (ball (0 : ℝ^[1]) 1) = 2 := by
        have h := logLaplacianConst_mul_dim_volume_ball_one (n := 1) le_rfl
        rwa [logLaplacianConst_one, one_mul, Nat.cast_one, one_mul] at h
      rw [hfin, Nat.cast_one, hvol] at hrad
      simp only [Real.rpow_one] at hrad
      rw [integral_const_mul, hrad]
      norm_num
    rw [← Real.norm_eq_abs]
    exact hmono.trans (hle.trans_eq heval)
  have hdec_int : Integrable decayOne (volume : Measure ℝ^[1]) := by
    have hpres := lineToEucl.measurePreserving
    rw [← hpres.integrable_comp_emb lineToEucl.toHomeomorph.measurableEmbedding]
    refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun s ↦ ?_)
    have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
    dsimp only [Function.comp_def, decayOne]
    rw [hn, sq_abs]
  have h_out_nonneg : 0 ≤ ∫ y in (ball x 1)ᶜ, decayOne y / ‖x - y‖ ^ 1 := by
    refine setIntegral_nonneg isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    exact div_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (norm_nonneg _) 1)
  have h_out_bound : ∫ y in (ball x 1)ᶜ, decayOne y / ‖x - y‖ ^ 1 ≤ Real.pi := by
    have hint_k : IntegrableOn (fun y : ℝ^[1] ↦ decayOne y / ‖x - y‖ ^ 1) (ball x 1)ᶜ volume :=
      integrableOn_div_norm_pow_compl_ball inLogTailSpace_decayOne x one_pos
    have hle1 : ∫ y in (ball x 1)ᶜ, decayOne y / ‖x - y‖ ^ 1 ≤ ∫ y in (ball x 1)ᶜ, decayOne y := by
      refine setIntegral_mono_on hint_k hdec_int.integrableOn isOpen_ball.measurableSet.compl
        fun y hy ↦ ?_
      have hxy : 1 ≤ ‖x - y‖ := by
        rwa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      rw [pow_one]
      exact div_le_self (inv_nonneg.mpr (by positivity)) hxy
    have hle2 : ∫ y in (ball x 1)ᶜ, decayOne y ≤ ∫ y : ℝ^[1], decayOne y :=
      setIntegral_le_integral hdec_int (Eventually.of_forall fun y ↦ inv_nonneg.mpr (by positivity))
    have heval : ∫ y : ℝ^[1], decayOne y = Real.pi := by
      rw [← setIntegral_univ]
      have h := lineToEucl.measurePreserving.setIntegral_preimage_emb
        lineToEucl.toHomeomorph.measurableEmbedding decayOne univ
      rw [preimage_univ] at h
      rw [← h, setIntegral_univ, ← integral_univ_inv_one_add_sq]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      have hn : ‖lineToEucl s‖ = |s| := by simp [Real.norm_eq_abs]
      dsimp only [decayOne]
      rw [hn, sq_abs]
    exact hle1.trans (hle2.trans_eq heval)
  have hshift_bound : |logLaplacianShift 1 * decayOne x| ≤ 4 / 3 := by
    rw [logLaplacianShift_one, abs_mul]
    have h1 : |-2 * Real.eulerMascheroniConstant| ≤ 4 / 3 := by
      have hγ0 : 0 < Real.eulerMascheroniConstant :=
        lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
      have hγ1 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h2 : |decayOne x| ≤ 1 := by
      dsimp only [decayOne]
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
    calc |-2 * Real.eulerMascheroniConstant| * |decayOne x|
      ≤ (4 / 3) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 4 / 3 := mul_one _
  have hpv_bound : |logLaplacianPV decayOne x| ≤ 1 + Real.pi := by
    rw [hpv]
    have htri := abs_sub ((1 / 2 : ℝ) *
      ∫ h in ball (0 : ℝ^[1]) 1,
        (2 * decayOne x - decayOne (x + h) - decayOne (x - h)) / ‖h‖ ^ 1)
      (∫ y in (ball x 1)ᶜ, decayOne y / ‖x - y‖ ^ 1)
    have h1 : |(1 / 2 : ℝ) *
        ∫ h in ball (0 : ℝ^[1]) 1,
          (2 * decayOne x - decayOne (x + h) - decayOne (x - h)) / ‖h‖ ^ 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have h2 : |∫ y in (ball x 1)ᶜ, decayOne y / ‖x - y‖ ^ 1| ≤ Real.pi := by
      rwa [abs_of_nonneg h_out_nonneg]
    linarith
  rw [logLaplacian_def]
  have htri := abs_add_le (logLaplacianPV decayOne x) (logLaplacianShift 1 * decayOne x)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

/-- Sharpness counterexample for the unit-ball strong maximum principle in dimension `n = 1`:
since `ρ_1 = -2 γ < 0`, on every unit interval `B_1(x₀)` there exists a function
`u ∈ L_0(ℝ) ∩ C^{1,1}_{loc}(B_1(x₀)) ∩ C(ℝ)` satisfying `u > 0` on `ℝ \ B_1(x₀)` and
`L_Δ u > 0` throughout `B_1(x₀)`, yet `u(x₀) < 0`. -/
theorem exists_counterexample_unitBall_logLaplacian_one (x₀ : ℝ^[1]) :
    ∃ u : ℝ^[1] → ℝ,
      InLogTailSpace u ∧
      IsC11LocOn u (ball x₀ 1) ∧
      Continuous u ∧
      (∀ y ∈ (ball x₀ 1)ᶜ, 0 < u y) ∧
      (∀ x ∈ ball x₀ 1, 0 < logLaplacian u x) ∧
      u x₀ < 0 := by
  let ε : ℝ := (2 * Real.eulerMascheroniConstant - 1) / 20
  have hγ_low : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hγ_high : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_one : ε < 1 := by dsimp [ε]; linarith
  let u₀ : ℝ^[1] → ℝ := fun y ↦ -bumpOne y + ε * decayOne y
  let T : ℝ^[1] ≃ᵃⁱ[ℝ] ℝ^[1] := AffineIsometryEquiv.vaddConst ℝ (-x₀)
  let u : ℝ^[1] → ℝ := u₀ ∘ T
  have hT_apply : ∀ y : ℝ^[1], T y = y - x₀ := fun y ↦ by
    simp [T, sub_eq_add_neg]
  have hT_pre : T ⁻¹' ball (0 : ℝ^[1]) 1 = ball x₀ 1 := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero, hT_apply]
  have hu₀_L : InLogTailSpace u₀ :=
    (inLogTailSpace_bumpOne.neg).add (inLogTailSpace_decayOne.const_mul ε)
  have hu₀_C : IsC11LocOn u₀ (ball (0 : ℝ^[1]) 1) :=
    (isC11LocOn_bumpOne_ball.neg isOpen_ball).add isOpen_ball
      (isC11LocOn_decayOne.const_mul isOpen_ball ε)
  have hu₀_cont : Continuous u₀ :=
    continuous_bumpOne.neg.add (continuous_const.mul continuous_decayOne)
  refine ⟨u, hu₀_L.comp_affineIsometry T, ?_, hu₀_cont.comp T.continuous, ?_, ?_, ?_⟩
  · have h := hu₀_C.comp_affineIsometry isOpen_ball T
    rwa [hT_pre] at h
  · intro y hy
    have hTy_not : T y ∉ ball (0 : ℝ^[1]) 1 := by
      rwa [← mem_preimage, hT_pre]
    have hnorm : 1 ≤ ‖T y‖ := by
      simpa [mem_ball, dist_zero_right, not_lt] using hTy_not
    have hbump : bumpOne (T y) = 0 := by
      dsimp only [bumpOne]
      have hsq : 1 ≤ ‖T y‖ ^ 2 := one_le_pow₀ hnorm
      exact max_eq_left (by linarith)
    have hdec : 0 < decayOne (T y) := inv_pos.mpr (by positivity)
    dsimp only [u, Function.comp_def, u₀]
    rw [hbump, neg_zero, zero_add]
    exact mul_pos hε_pos hdec
  · intro x hx
    have hTx : T x ∈ ball (0 : ℝ^[1]) 1 := by
      rwa [← mem_preimage, hT_pre]
    rw [logLaplacian_comp_affineIsometry u₀ T x]
    have hadd := logLaplacian_add (n := 1) le_rfl isOpen_ball inLogTailSpace_bumpOne.neg
      (inLogTailSpace_decayOne.const_mul ε) (isC11LocOn_bumpOne_ball.neg isOpen_ball)
      (isC11LocOn_decayOne.const_mul isOpen_ball ε) hTx
    have hmul := logLaplacian_const_mul (n := 1) le_rfl isOpen_ball inLogTailSpace_decayOne
      isC11LocOn_decayOne ε hTx
    have hu₀_eq : u₀ = fun y ↦ (fun z ↦ -bumpOne z) y + (fun z ↦ ε * decayOne z) y := rfl
    rw [hu₀_eq, hadd, hmul]
    have h1 : 2 * Real.eulerMascheroniConstant - 1 ≤ logLaplacian (fun z ↦ -bumpOne z) (T x) :=
      logLaplacian_neg_bumpOne_ge hTx
    have h2 : |logLaplacian decayOne (T x)| < 6 := abs_logLaplacian_decayOne_lt_six
    have h3 : -6 < logLaplacian decayOne (T x) := (abs_lt.mp h2).1
    have h4 : -6 * ε < ε * logLaplacian decayOne (T x) := by nlinarith
    have h5 : 0 < 2 * Real.eulerMascheroniConstant - 1 - 6 * ε := by
      dsimp [ε]
      linarith
    linarith
  · have hTx₀ : T x₀ = 0 := by rw [hT_apply, sub_self]
    dsimp only [u, Function.comp_def, u₀]
    rw [hTx₀]
    simp only [bumpOne, decayOne, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, zero_le_one, max_eq_right, add_zero, inv_one, mul_one]
    linarith

end CounterexampleOneD

end PaperLib.PDE
