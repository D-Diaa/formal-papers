/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryReflection

/-!
# Odd Dirichlet Reflection Regularity

Odd reflection across a flat Dirichlet hyperplane `{x k = c}` with an `L²`-strip Dirichlet trace
hypothesis, upgrading interior `C^{1,α}` (`0 < α < 1`) divergence-form regularity to flat
Dirichlet boundaries on both half-balls `{x ∈ ball x₀ R | c < x k}` (zero trace) and
`{x ∈ ball x₀ R | x k < c}` (arbitrary constant trace `v₀`).

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_odd_c1_holder_of_halfBall_dirichlet`:
  boundary `C^{1,α}` regularity via odd reflection across `{x k = c}` on
  `{x ∈ ball x₀ R | c < x k}` with `L²`-strip zero trace.
* `PaperLib.Analysis.NonlinearParabolicRegularity.hasWeakFDerivOn_comp_coordReflect_sub_const`:
  pullback of `HasWeakFDerivOn` under coordinate reflection `coordReflect k c` and constant shift
  `-v₀`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_odd_c1_holder_of_halfBall_dirichlet_right`:
  boundary `C^{1,α}` regularity across `{x k = c}` on `{x ∈ ball x₀ R | x k < c}` with `L²`-strip
  constant Dirichlet trace `v₀`.
-/

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace PaperLib.Analysis.NonlinearParabolicRegularity

/-! ### Odd reflection across a flat Dirichlet hyperplane -/

section OddReflection

variable {m : ℕ}

/-- `α`-Hölder continuity of `x ↦ matrixBilinearForm (A x)` is preserved with the exact same
constant under even reflection across `{x k = c}` for any `α : ℝ≥0`. -/
private theorem holderOnWith_matrixBilinearForm_evenReflect_of_alpha
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} {Ka α : ℝ≥0} {k : Fin (m + 1)}
    (hx₀ : x₀ k = c)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : HolderOnWith Ka α (fun x => matrixBilinearForm (A x)) (ball x₀ R)) :
    HolderOnWith Ka α
      (fun x => matrixBilinearForm (if c ≤ x k then A x else A (coordReflect k c x)))
      (ball x₀ R) := by
  intro x hx y hy
  by_cases hxk : c ≤ x k <;> by_cases hyk : c ≤ y k
  · simp only [ite_eq_left hxk, ite_eq_left hyk]
    exact hA x hx y hy
  · simp only [ite_eq_left hxk, ite_eq_right hyk]
    have hy' : coordReflect k c y ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ y).2 hy
    refine (hA x hx (coordReflect k c y) hy').trans ?_
    gcongr
    exact coordReflect_edist_le_of_opp_side k hxk (le_of_not_ge hyk)
  · simp only [ite_eq_right hxk, ite_eq_left hyk]
    have hx' : coordReflect k c x ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ x).2 hx
    refine (hA (coordReflect k c x) hx' y hy).trans ?_
    gcongr
    rw [edist_comm, edist_comm x y]
    exact coordReflect_edist_le_of_opp_side k hyk (le_of_not_ge hxk)
  · simp only [ite_eq_right hxk, ite_eq_right hyk]
    have hx' : coordReflect k c x ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ x).2 hx
    have hy' : coordReflect k c y ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ y).2 hy
    simpa only [coordReflect_edist] using hA (coordReflect k c x) hx' (coordReflect k c y) hy'

/-- Under the `L²`-strip zero-trace condition, the normal cutoff boundary integral vanishes via
Young's inequality and the thin-slab volume bound. -/
private theorem tendsto_boundary_cutoff_zero_of_zero_trace
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in {x ∈ ball x₀ R | c < x k} ∩ {x | x k < c + δ}, w x ^ 2)
      (𝓝[>] 0) (𝓝 0))
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ =>
      ∫ x in {x ∈ ball x₀ R | c < x k},
        w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single k 1) * ψ x))
      (𝓝[>] 0) (𝓝 0) := by
  let Bp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c < x k}
  have hBp_open : IsOpen Bp :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  obtain ⟨Cst, hCst_nn, hCst⟩ := exists_deriv_smoothTransition_bound
  obtain ⟨Mψ0, hMψ0⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  let B : ℝ := Cst * max Mψ0 0
  have hB_nn : 0 ≤ B := by positivity
  let Cvol : ℝ := 2 * (2 * R) ^ m
  have hCvol_pos : 0 < Cvol := by positivity
  have htr2 : Tendsto (fun ε : ℝ =>
      (2 * ε)⁻¹ * ∫ x in Bp ∩ {x | x k < c + 2 * ε}, w x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => by
          simp only [Set.mem_Ioi] at hε ⊢; linarith)
    exact htr.comp hmul
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := δ / (2 * (B ^ 2 * Cvol + 1))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hsmall_tr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 * ε)⁻¹ * ∫ x in Bp ∩ {x | x k < c + 2 * ε}, w x ^ 2 < η * δ / 2 := by
    have h1 := (Metric.tendsto_nhds.1 htr2 (η * δ / 2) (by positivity))
    filter_upwards [h1] with ε hε
    rw [Real.dist_eq, sub_zero] at hε
    exact (le_abs_self _).trans_lt hε
  filter_upwards [self_mem_nhdsWithin, hsmall_tr] with ε hε_mem hε_tr
  have hε : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero]
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := Bp ∩ {x | x k < c + 2 * ε}
  have hS_open : IsOpen S :=
    hBp_open.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)
  have hS_sub : S ⊆ Bp := inter_subset_left
  have hint_eq : ∫ x in Bp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x
        (EuclideanSpace.single k 1) * ψ x) =
      ∫ x in S, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x
        (EuclideanSpace.single k 1) * ψ x) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hBp_open.measurableSet.nullMeasurableSet
      hS_sub ?_
    refine ae_of_all _ fun x hx => ?_
    have hge : c + 2 * ε ≤ x k := by
      by_contra hlt; push Not at hlt; exact hx.2 ⟨hx.1, hlt⟩
    rw [halfSpaceCutoff_fderiv_single, ite_eq_left rfl]
    by_cases hgt : c + 2 * ε < x k
    · have h0 := halfSpaceCutoff_fderiv_eq_zero_of_ge hε hgt
      have h0' := congrArg (fun L : _ →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) h0
      rw [halfSpaceCutoff_fderiv_single, ite_eq_left rfl, zero_apply] at h0'
      rw [h0', zero_mul, mul_zero]
    · have heq : x k = c + 2 * ε := le_antisymm (not_lt.1 hgt) hge
      have h1 : (x k - c - ε) / ε = 1 := by rw [heq]; field_simp [hε.ne']; ring
      have hd0 : deriv Real.smoothTransition 1 = 0 := by
        have hcont : Continuous (deriv Real.smoothTransition) :=
          Real.smoothTransition.contDiff.continuous_deriv le_rfl
        have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
              Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
        exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
      rw [h1, hd0, zero_mul, zero_mul, mul_zero]
  rw [hint_eq]
  have hS_vol : volume.real S ≤ Cvol * ε := by
    have hS_eq : S = {x ∈ ball x₀ R | c < x k ∧ x k < c + 2 * ε} := by
      ext x; simp [S, Bp, and_assoc]
    rw [hS_eq]
    calc volume.real {x ∈ ball x₀ R | c < x k ∧ x k < c + 2 * ε}
        ≤ (2 * ε) * (2 * R) ^ m := volume_real_strip_le hR k c (by positivity)
      _ = Cvol * ε := by simp only [Cvol]; ring
  have hw2_int : IntegrableOn (fun x => w x ^ 2) S volume :=
    IntegrableOn.mono_set (MemLp.integrable_sq hw_lp) hS_sub
  have hvol_S : volume S < ⊤ :=
    (measure_mono (hS_sub.trans (show Bp ⊆ ball x₀ R from fun _ h => h.1))).trans_lt
      measure_ball_lt_top
  have hf_int : IntegrableOn (fun x =>
      |w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single k 1) * ψ x)|) S volume := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hvol_S⟩
    have hw_lp_S : MemLp w 2 (volume.restrict S) :=
      hw_lp.mono_measure (Measure.restrict_mono hS_sub le_rfl)
    refine ((hw_lp_S.integrable one_le_two).norm.const_mul (B * ε⁻¹)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (hw_lp_S.aestronglyMeasurable.mul
          ((((halfSpaceCutoff_contDiff k c ε).continuous_fderiv (by simp)).clm_apply
            continuous_const).mul hψ_cont).aestronglyMeasurable)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, halfSpaceCutoff_fderiv_single, ite_eq_left rfl,
      abs_mul, abs_inv, abs_of_pos hε, Real.norm_eq_abs]
    have hψ_le : |ψ x| ≤ max Mψ0 0 := by
      rw [← Real.norm_eq_abs]
      exact (hMψ0 x).trans (le_max_left _ _)
    calc |w x| * (|deriv Real.smoothTransition ((x k - c - ε) / ε)| * ε⁻¹ * |ψ x|)
        ≤ |w x| * (Cst * ε⁻¹ * max Mψ0 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right (hCst _) (inv_nonneg.2 hε.le))
              hψ_le (abs_nonneg _) (mul_nonneg hCst_nn (inv_nonneg.2 hε.le)))
            (abs_nonneg _)
      _ = B * ε⁻¹ * |w x| := by simp only [B]; ring
  have hdom_int : IntegrableOn (fun x =>
      (2 * η * ε)⁻¹ * w x ^ 2 + (η / 2) * B ^ 2 * ε⁻¹) S volume :=
    (hw2_int.const_mul _).add (integrableOn_const hvol_S.ne)
  have hpt : ∀ x ∈ S,
      |w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single k 1) * ψ x)| ≤
        (2 * η * ε)⁻¹ * w x ^ 2 + (η / 2) * B ^ 2 * ε⁻¹ := fun x _ => by
    rw [abs_mul, abs_mul, halfSpaceCutoff_fderiv_single, ite_eq_left rfl, abs_mul, abs_inv,
      abs_of_pos hε]
    have hψ_le : |ψ x| ≤ max Mψ0 0 := by
      rw [← Real.norm_eq_abs]
      exact (hMψ0 x).trans (le_max_left _ _)
    have h1 : |w x| * (|deriv Real.smoothTransition ((x k - c - ε) / ε)| * ε⁻¹ * |ψ x|) ≤
        |w x| * B * ε⁻¹ := by
      have hsub : |deriv Real.smoothTransition ((x k - c - ε) / ε)| * ε⁻¹ * |ψ x| ≤
          B * ε⁻¹ := by
        calc |deriv Real.smoothTransition ((x k - c - ε) / ε)| * ε⁻¹ * |ψ x|
            ≤ Cst * ε⁻¹ * max Mψ0 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hCst _) (inv_nonneg.2 hε.le))
                hψ_le (abs_nonneg _) (mul_nonneg hCst_nn (inv_nonneg.2 hε.le))
          _ = B * ε⁻¹ := by simp only [B]; ring
      calc |w x| * (|deriv Real.smoothTransition ((x k - c - ε) / ε)| * ε⁻¹ * |ψ x|)
          ≤ |w x| * (B * ε⁻¹) := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
        _ = |w x| * B * ε⁻¹ := by ring
    refine h1.trans ?_
    have hyoung : 2 * η * (|w x| * B) ≤ w x ^ 2 + η ^ 2 * B ^ 2 := by
      nlinarith [sq_nonneg (|w x| - η * B), sq_abs (w x)]
    have hden : 0 < 2 * η * ε := by positivity
    rw [show |w x| * B * ε⁻¹ = (2 * η * (|w x| * B)) / (2 * η * ε) by
        field_simp [hη_pos.ne', hε.ne'],
      show (2 * η * ε)⁻¹ * w x ^ 2 + η / 2 * B ^ 2 * ε⁻¹ =
        (w x ^ 2 + η ^ 2 * B ^ 2) / (2 * η * ε) by
        field_simp [hη_pos.ne', hε.ne']]
    exact div_le_div_of_nonneg_right hyoung hden.le
  calc |∫ x in S, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x
          (EuclideanSpace.single k 1) * ψ x)|
      ≤ ∫ x in S, |w x * (fderiv ℝ (halfSpaceCutoff k c ε) x
          (EuclideanSpace.single k 1) * ψ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x in S, ((2 * η * ε)⁻¹ * w x ^ 2 + (η / 2) * B ^ 2 * ε⁻¹) :=
        setIntegral_mono_on hf_int hdom_int hS_open.measurableSet hpt
    _ = (2 * η * ε)⁻¹ * (∫ x in S, w x ^ 2) + (η / 2) * B ^ 2 * ε⁻¹ * volume.real S := by
        rw [integral_add (hw2_int.const_mul _) (integrableOn_const hvol_S.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real S)]
    _ = η⁻¹ * ((2 * ε)⁻¹ * ∫ x in S, w x ^ 2) + (η / 2) * B ^ 2 * ε⁻¹ * volume.real S := by
        congr 1; field_simp [hη_pos.ne', hε.ne']
    _ ≤ η⁻¹ * ((2 * ε)⁻¹ * ∫ x in S, w x ^ 2) + (η / 2) * B ^ 2 * Cvol := by
        refine add_le_add le_rfl ?_
        calc η / 2 * B ^ 2 * ε⁻¹ * volume.real S
            ≤ η / 2 * B ^ 2 * ε⁻¹ * (Cvol * ε) :=
              mul_le_mul_of_nonneg_left hS_vol (by positivity)
          _ = η / 2 * B ^ 2 * Cvol := by field_simp [hε.ne']
    _ < η⁻¹ * (η * δ / 2) + δ / 2 := by
        have hterm1 : η⁻¹ * ((2 * ε)⁻¹ * ∫ x in S, w x ^ 2) < η⁻¹ * (η * δ / 2) :=
          mul_lt_mul_of_pos_left hε_tr (inv_pos.2 hη_pos)
        have hterm2 : η / 2 * B ^ 2 * Cvol < δ / 2 := by
          have hpos : 0 < B ^ 2 * Cvol + 1 := by positivity
          have h1 : B ^ 2 * Cvol < B ^ 2 * Cvol + 1 := by linarith
          calc η / 2 * B ^ 2 * Cvol
              = (δ / 2) * (B ^ 2 * Cvol / (2 * (B ^ 2 * Cvol + 1))) := by
                simp only [η]; ring
            _ ≤ (δ / 2) * (B ^ 2 * Cvol / (B ^ 2 * Cvol + 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) hpos (by linarith)) (by positivity)
            _ < (δ / 2) * 1 :=
                mul_lt_mul_of_pos_left ((div_lt_one hpos).2 h1) (by positivity)
            _ = δ / 2 := mul_one _
        linarith
    _ = δ := by field_simp [hη_pos.ne']; ring

/-- Odd reflection boundary `C^{1,α}` regularity (`0 < α < 1`) across a flat Dirichlet hyperplane
`{x k = c}` for the half-ball `{x ∈ ball x₀ R | c < x k}` with `x₀ k = c`. Suppose `(w, G)` is an
`L²` weak solution pair of `-div(A ∇w) = h` on `{x ∈ ball x₀ R | c < x k}`, where `A` is uniformly
elliptic, `α`-Hölder continuous, and block-diagonal in coordinate `k` on `ball x₀ R`, `h` is a.e.
strongly measurable with `|h| ≤ M` a.e., and `w` satisfies the `L²`-strip zero-trace condition
`δ⁻¹ ∫_{c < x k < c + δ} w² → 0` as `δ → 0⁺`. Then `w` extends to a `C¹` function `g` on
`ball x₀ (R / 4)` with `α`-Hölder continuous gradient agreeing a.e. with `w` (and `gradient g` with
`G`) on `{x ∈ ball x₀ (R / 4) | c < x k}`, odd under `coordReflect k c`, and vanishing on
`{x ∈ ball x₀ (R / 4) | x k = c}`. -/
public theorem exists_odd_c1_holder_of_halfBall_dirichlet
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c M lam Lam : ℝ} {Ka α : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (k : Fin (m + 1)) (hx₀ : x₀ k = c)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_hol : HolderOnWith Ka α (fun x => matrixBilinearForm (A x)) (ball x₀ R))
    (hA_bd : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k → A x k j = 0 ∧ A x j k = 0)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ ball x₀ R | c < x k}, |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ ball x₀ R | c < x k}, isOpen_ball.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)⟩
      w (fun x => innerSL ℝ (G x)))
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x ∈ ball x₀ R | c < x k} →
      ∫ x in {x ∈ ball x₀ R | c < x k}, matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ ball x₀ R | c < x k}, h x * φ x)
    (htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in {x ∈ ball x₀ R | c < x k} ∩ {x | x k < c + δ}, w x ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c < x k})] g ∧
      G =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c < x k})] gradient g ∧
      HolderOnWith K α (gradient g) (ball x₀ (R / 4)) ∧
      (∀ x ∈ ball x₀ (R / 4), g (coordReflect k c x) = -g x) ∧
      (∀ x ∈ ball x₀ (R / 4), x k = c → g x = 0) := by
  let Bp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c < x k}
  have hBp_open : IsOpen Bp :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  let A_ext : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x => if c ≤ x k then A x else A (coordReflect k c x)
  let w_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then w x else -w (coordReflect k c x)
  let G_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => if c ≤ x k then G x else -coordReflectLin k (G (coordReflect k c x))
  let h_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then h x else -h (coordReflect k c x)
  have hA_ext_ell := uniformlyEllipticOn_evenReflect hx₀ hA_ell
  have hA_ext_hol := holderOnWith_matrixBilinearForm_evenReflect_of_alpha hx₀ hA_hol
  have hA_ext_meas : AEStronglyMeasurable (fun x => matrixBilinearForm (A_ext x))
      (volume.restrict (ball x₀ R)) :=
    (hA_ext_hol.continuousOn hα0).aestronglyMeasurable measurableSet_ball
  have hA_meas_p : AEStronglyMeasurable (fun x => matrixBilinearForm (A x))
      (volume.restrict Bp) :=
    ((hA_hol.continuousOn hα0).mono
      (show Bp ⊆ ball x₀ R from fun _ h => h.1)).aestronglyMeasurable hBp_open.measurableSet
  have hw_ext_lp : MemLp w_ext 2 (volume.restrict (ball x₀ R)) := by
    simpa [w_ext] using memLp_piecewise_reflect hR k isOpen_ball Subset.rfl
      (coordReflect_mem_ball_iff hx₀) (-ContinuousLinearMap.id ℝ ℝ) hw_lp
  have hG_ext_lp : MemLp G_ext 2 (volume.restrict (ball x₀ R)) := by
    simpa [G_ext] using memLp_piecewise_reflect hR k isOpen_ball Subset.rfl
      (coordReflect_mem_ball_iff hx₀) (-(coordReflectLin k).toContinuousLinearMap) hG_lp
  obtain ⟨hh_ext_meas0, hh_ext_bdd0⟩ :=
    ae_meas_and_bdd_piecewise_reflect hR k (by norm_num : |(-1 : ℝ)| = 1) isOpen_ball Subset.rfl
      (coordReflect_mem_ball_iff hx₀) hh_meas hh_bdd
  have hh_ext_meas : AEStronglyMeasurable h_ext (volume.restrict (ball x₀ R)) := by
    simpa [h_ext] using hh_ext_meas0
  have hh_ext_bdd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |h_ext x| ≤ M := by
    simpa [h_ext] using hh_ext_bdd0
  have hvol_B : volume (ball x₀ R) < ⊤ := measure_ball_lt_top
  have hvol_Bp : volume Bp < ⊤ :=
    (measure_mono (show Bp ⊆ ball x₀ R from fun _ h => h.1)).trans_lt hvol_B
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using hvol_B⟩
  have : IsFiniteMeasure (volume.restrict Bp) := ⟨by simpa using hvol_Bp⟩
  -- Step 1: `HasWeakFDerivOn` for `(w_ext, G_ext)` on `ball x₀ R`.
  have hweak_ext : HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ w_ext
      (fun x => innerSL ℝ (G_ext x)) := by
    refine PaperLib.hasWeakFDerivOn_of_coord_weak_deriv isOpen_ball
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hw_ext_lp.locallyIntegrable one_le_two))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hG_ext_lp.locallyIntegrable one_le_two))
      ?_
    intro φ hφ hφc hts i
    let s : ℝ := if i = k then -1 else 1
    have hs_sq : s * s = 1 := by by_cases hik : i = k <;> simp [s, hik]
    let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => φ x - s * φ (coordReflect k c x)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      hφ.sub (contDiff_const.mul (hφ.comp (coordReflect_contDiff k c)))
    have hφc_ref : HasCompactSupport (fun x => φ (coordReflect k c x)) := by
      simpa only [Function.comp_def, coordReflectHomeo_apply] using
        hφc.comp_homeomorph (coordReflectHomeo k c)
    have hψ_cs : HasCompactSupport ψ := hφc.sub hφc_ref.mul_left
    have hψ_ts : tsupport ψ ⊆ ball x₀ R := by
      refine (tsupport_sub (f := φ) (g := fun x => s * φ (coordReflect k c x))).trans
        (union_subset hts (tsupport_mul_subset_right.trans fun x hx => ?_))
      have hmem : coordReflect k c x ∈ tsupport φ :=
        closure_minimal (s := Function.support (fun y => φ (coordReflect k c y)))
          (t := coordReflect k c ⁻¹' tsupport φ)
          (fun y hy => subset_tsupport φ hy)
          ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hx
      exact (coordReflect_mem_ball_iff hx₀ x).1 (hts hmem)
    have hψ_fderiv : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        fderiv ℝ φ x (EuclideanSpace.single i 1) -
          fderiv ℝ φ (coordReflect k c x) (EuclideanSpace.single i 1) := fun x => by
      have hd1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have hd2 := ((hφ.comp (coordReflect_contDiff k c)).differentiable (by simp) x).hasFDerivAt
      have hsub : fderiv ℝ ψ x =
          fderiv ℝ φ x - s • fderiv ℝ (fun y => φ (coordReflect k c y)) x :=
        (hd1.sub (hd2.const_mul s)).fderiv
      rw [hsub, sub_apply, smul_apply, smul_eq_mul,
        fderiv_comp_coordReflect_single k i c (hφ.differentiable (by simp) _),
        ← mul_assoc, show s * (if i = k then (-1 : ℝ) else 1) = 1 from hs_sq, one_mul]
    have hL_split : ∫ x in ball x₀ R, w_ext x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in Bp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      have hfd_cont : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hfd_cs : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
        (hφc.fderiv (𝕜 := ℝ)).comp_left
          (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)
      obtain ⟨Mfd, hMfd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
      have hint : IntegrableOn (fun x => w_ext x * fderiv ℝ φ x (EuclideanSpace.single i 1))
          (ball x₀ R) := by
        refine ((hw_ext_lp.integrable one_le_two).norm.const_mul (max Mfd 0)).mono'
          (hw_ext_lp.aestronglyMeasurable.mul hfd_cont.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, mul_comm (max Mfd 0)]
        exact mul_le_mul_of_nonneg_left ((hMfd x).trans (le_max_left _ _)) (norm_nonneg _)
      rw [setIntegral_open_eq_half_add_reflect hR k isOpen_ball Subset.rfl
        (coordReflect_mem_ball_iff hx₀) hint]
      refine setIntegral_congr_fun hBp_open.measurableSet fun x hx => ?_
      have hrx : ¬ c ≤ coordReflect k c x k := by
        rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
      simp only [w_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, hψ_fderiv x]
      ring
    have hR_split : ∫ x in ball x₀ R, G_ext x i * φ x = ∫ x in Bp, G x i * ψ x := by
      obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hGi_lp : MemLp (fun x => G_ext x i) 2 (volume.restrict (ball x₀ R)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG_ext_lp
      have hint : IntegrableOn (fun x => G_ext x i * φ x) (ball x₀ R) := by
        refine ((hGi_lp.integrable one_le_two).norm.const_mul (max Mφ 0)).mono'
          (hGi_lp.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, mul_comm (max Mφ 0)]
        exact mul_le_mul_of_nonneg_left ((hMφ x).trans (le_max_left _ _)) (norm_nonneg _)
      rw [setIntegral_open_eq_half_add_reflect hR k isOpen_ball Subset.rfl
        (coordReflect_mem_ball_iff hx₀) hint]
      refine setIntegral_congr_fun hBp_open.measurableSet fun x hx => ?_
      have hrx : ¬ c ≤ coordReflect k c x k := by
        rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
      simp only [G_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, PiLp.neg_apply,
        coordReflectLin_apply_coord, ψ, s]
      by_cases hik : i = k <;> simp [hik] <;> ring
    rw [hL_split, hR_split]
    have hε_eq : ∀ ε : ℝ, 0 < ε →
        (∫ x in Bp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
        (∫ x in Bp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) =
        -∫ x in Bp, G x i * (halfSpaceCutoff k c ε x * ψ x) := by
      intro ε hε
      let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => halfSpaceCutoff k c ε x * ψ x
      have hid := coord_weak_deriv_of_hasWeakFDerivOn hBp_open hweak
        ((halfSpaceCutoff_contDiff k c ε).mul hψ_cd) hψ_cs.mul_left
        (tsupport_halfSpaceCutoff_mul_subset hε hψ_ts) i
      have hprod : ∀ x, fderiv ℝ η x (EuclideanSpace.single i 1) =
          halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
          fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x := fun x => by
        have hd1 := ((halfSpaceCutoff_contDiff k c ε).differentiable (by simp) x).hasFDerivAt
        have hd2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt
        have hm : fderiv ℝ η x = halfSpaceCutoff k c ε x • fderiv ℝ ψ x +
            ψ x • fderiv ℝ (halfSpaceCutoff k c ε) x := (hd1.mul hd2).fderiv
        rw [hm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      have hcont1 : Continuous fun x =>
          halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
        (halfSpaceCutoff_contDiff k c ε).continuous.mul
          ((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs1 : HasCompactSupport fun x =>
          halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
        ((hψ_cs.fderiv (𝕜 := ℝ)).comp_left
          (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)).mul_left
      obtain ⟨M1, hM1⟩ := hcont1.bounded_above_of_compact_support hcs1
      have hint1 : IntegrableOn (fun x =>
          w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) Bp := by
        refine ((hw_lp.integrable one_le_two).norm.const_mul (max M1 0)).mono'
          (hw_lp.aestronglyMeasurable.mul hcont1.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, mul_comm (max M1 0)]
        exact mul_le_mul_of_nonneg_left ((hM1 x).trans (le_max_left _ _)) (norm_nonneg _)
      have hcont2 : Continuous fun x =>
          fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x :=
        (((halfSpaceCutoff_contDiff k c ε).continuous_fderiv (by simp)).clm_apply
          continuous_const).mul hψ_cd.continuous
      obtain ⟨M2, hM2⟩ := hcont2.bounded_above_of_compact_support hψ_cs.mul_left
      have hint2 : IntegrableOn (fun x =>
          w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) Bp := by
        refine ((hw_lp.integrable one_le_two).norm.const_mul (max M2 0)).mono'
          (hw_lp.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, mul_comm (max M2 0)]
        exact mul_le_mul_of_nonneg_left ((hM2 x).trans (le_max_left _ _)) (norm_nonneg _)
      rw [← integral_add hint1 hint2]
      have hlhs : ∫ x in Bp, (w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x
            (EuclideanSpace.single i 1)) +
          w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) =
          ∫ x in Bp, w x * fderiv ℝ η x (EuclideanSpace.single i 1) :=
        setIntegral_congr_fun hBp_open.measurableSet fun x _ => by rw [hprod x]; ring
      rw [hlhs, hid]
    have hlim1 : Tendsto (fun ε : ℝ =>
        ∫ x in Bp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1)))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
      have hfd_cont : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
        (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hfd_cs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
        (hψ_cs.fderiv (𝕜 := ℝ)).comp_left
          (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)
      obtain ⟨Mfd, hMfd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => max Mfd 0 * ‖w x‖) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun ε =>
          hw_lp.aestronglyMeasurable.mul
            ((halfSpaceCutoff_contDiff k c ε).continuous.mul hfd_cont).aestronglyMeasurable
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ =>
          Eventually.of_forall fun x => ?_
        rw [norm_mul, norm_mul, mul_comm (max Mfd 0)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖halfSpaceCutoff k c ε x‖ * ‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖
            ≤ 1 * max Mfd 0 := mul_le_mul
                (by rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
                    exact halfSpaceCutoff_le_one k c ε x)
                ((hMfd x).trans (le_max_left _ _))
                (norm_nonneg _) zero_le_one
          _ = max Mfd 0 := one_mul _
      · exact (hw_lp.integrable one_le_two).norm.const_mul (max Mfd 0)
      · filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
        rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
    have hlimR : Tendsto (fun ε : ℝ =>
        -∫ x in Bp, G x i * (halfSpaceCutoff k c ε x * ψ x))
        (𝓝[>] 0) (𝓝 (-∫ x in Bp, G x i * ψ x)) := by
      refine Tendsto.neg ?_
      obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
      have hGi_lp : MemLp (fun x => G x i) 2 (volume.restrict Bp) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG_lp
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => max Mψ 0 * ‖G x i‖) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun ε =>
          hGi_lp.aestronglyMeasurable.mul
            ((halfSpaceCutoff_contDiff k c ε).continuous.mul hψ_cd.continuous).aestronglyMeasurable
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ =>
          Eventually.of_forall fun x => ?_
        rw [norm_mul, norm_mul, mul_comm (max Mψ 0)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖halfSpaceCutoff k c ε x‖ * ‖ψ x‖
            ≤ 1 * max Mψ 0 := mul_le_mul
                (by rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
                    exact halfSpaceCutoff_le_one k c ε x)
                ((hMψ x).trans (le_max_left _ _))
                (norm_nonneg _) zero_le_one
          _ = max Mψ 0 := one_mul _
      · exact (hGi_lp.integrable one_le_two).norm.const_mul (max Mψ 0)
      · filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
        rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
    have hlim2 : Tendsto (fun ε : ℝ =>
        ∫ x in Bp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x))
        (𝓝[>] 0) (𝓝 0) := by
      by_cases hik : i = k
      · subst hik
        exact tendsto_boundary_cutoff_zero_of_zero_trace hR i hw_lp htr hψ_cd.continuous hψ_cs
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        symm
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
        rw [halfSpaceCutoff_fderiv_single, ite_eq_right hik, zero_mul, mul_zero]
    have hsum1 : Tendsto (fun ε : ℝ =>
        (∫ x in Bp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
        (∫ x in Bp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
      have hadd := hlim1.add hlim2
      rw [add_zero] at hadd
      exact hadd
    have hsum2 : Tendsto (fun ε : ℝ =>
        (∫ x in Bp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
        (∫ x in Bp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)))
        (𝓝[>] 0) (𝓝 (-∫ x in Bp, G x i * ψ x)) :=
      hlimR.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hε_eq ε hε).symm)
    exact tendsto_nhds_unique hsum1 hsum2
  -- Step 2: Reflected weak PDE on `ball x₀ R` by testing with `halfSpaceCutoff k c ε * (φ - φ∘ρ)`.
  have hpde_ext : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball x₀ R →
      ∫ x in ball x₀ R, matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x) =
        ∫ x in ball x₀ R, h_ext x * φ x := by
    intro φ hφ hφc hts
    let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => φ x - φ (coordReflect k c x)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.sub (hφ.comp (coordReflect_contDiff k c))
    have hφc_ref : HasCompactSupport (fun x => φ (coordReflect k c x)) := by
      simpa only [Function.comp_def, coordReflectHomeo_apply] using
        hφc.comp_homeomorph (coordReflectHomeo k c)
    have hψ_cs : HasCompactSupport ψ := hφc.sub hφc_ref
    have hψ_ts : tsupport ψ ⊆ ball x₀ R := by
      refine (tsupport_sub (f := φ) (g := fun x => φ (coordReflect k c x))).trans
        (union_subset hts fun x hx => ?_)
      have hmem : coordReflect k c x ∈ tsupport φ :=
        closure_minimal (s := Function.support (fun y => φ (coordReflect k c y)))
          (t := coordReflect k c ⁻¹' tsupport φ)
          (fun y hy => subset_tsupport φ hy)
          ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hx
      exact (coordReflect_mem_ball_iff hx₀ x).1 (hts hmem)
    have hgrad_ψ : ∀ x, gradient ψ x =
        gradient φ x - coordReflectLin k (gradient φ (coordReflect k c x)) := fun x => by
      have hd1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have hd2 := ((hφ.comp (coordReflect_contDiff k c)).differentiable (by simp) x).hasFDerivAt
      have hsub : fderiv ℝ ψ x =
          fderiv ℝ φ x - fderiv ℝ (fun y => φ (coordReflect k c y)) x := (hd1.sub hd2).fderiv
      refine ext_inner_right ℝ fun v => ?_
      rw [gradient, InnerProductSpace.toDual_symm_apply, hsub, sub_apply,
        inner_sub_left, ← gradient_comp_coordReflect k c (hφ.differentiable (by simp) _),
        gradient, gradient, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply]
    have hint_L : IntegrableOn (fun x => matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x))
        (ball x₀ R) := by
      have hgrad_cont : Continuous (gradient φ) := contDiff_gradient_of_smooth hφ
      have hgrad_cs : HasCompactSupport (gradient φ) :=
        (hφc.fderiv (𝕜 := ℝ)).comp_left
          (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm)
      obtain ⟨Mg, hMg⟩ := hgrad_cont.norm.bounded_above_of_compact_support
        (hgrad_cs.comp_left norm_zero)
      refine ((hG_ext_lp.integrable one_le_two).norm.const_mul (|Lam| * max Mg 0)).mono'
        (aestronglyMeasurable_matrixBilinearForm_apply hA_ext_meas hgrad_cont.aestronglyMeasurable
          hG_ext_lp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs]
      have h1 := hA_ext_ell.upper_bound hx (gradient φ x) (G_ext x)
      rw [← matrixBilinearForm_apply] at h1
      have h2 : ‖gradient φ x‖ ≤ max Mg 0 := by
        have h := hMg x
        rw [norm_norm] at h
        exact h.trans (le_max_left _ _)
      calc |matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x)|
          ≤ Lam * ‖gradient φ x‖ * ‖G_ext x‖ := h1
        _ ≤ |Lam| * max Mg 0 * ‖G_ext x‖ := by gcongr; exact le_abs_self _
    have hint_R : IntegrableOn (fun x => h_ext x * φ x) (ball x₀ R) := by
      obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      refine (integrable_const (M * max Mφ 0)).mono'
        (hh_ext_meas.mul hφ.continuous.aestronglyMeasurable) ?_
      filter_upwards [hh_ext_bdd] with x hxh
      rw [Real.norm_eq_abs, abs_mul]
      have hφx : |φ x| ≤ max Mφ 0 := by
        rw [← Real.norm_eq_abs]
        exact (hMφ x).trans (le_max_left _ _)
      exact mul_le_mul hxh hφx (abs_nonneg _) hM
    rw [setIntegral_open_eq_half_add_reflect hR k isOpen_ball Subset.rfl
        (coordReflect_mem_ball_iff hx₀) hint_L,
      setIntegral_open_eq_half_add_reflect hR k isOpen_ball Subset.rfl
        (coordReflect_mem_ball_iff hx₀) hint_R]
    have hL_eq : ∫ x in Bp, (matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x) +
        matrixBilinearForm (A_ext (coordReflect k c x)) (gradient φ (coordReflect k c x))
          (G_ext (coordReflect k c x))) =
        ∫ x in Bp, matrixBilinearForm (A x) (gradient ψ x) (G x) := by
      refine setIntegral_congr_fun hBp_open.measurableSet fun x hx => ?_
      have hrx : ¬ c ≤ coordReflect k c x k := by
        rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
      simp only [A_ext, G_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, map_neg]
      have hconj : matrixBilinearForm (A x) (gradient φ (coordReflect k c x))
          (coordReflectLin k (G x)) =
          matrixBilinearForm (A x) (coordReflectLin k (gradient φ (coordReflect k c x))) (G x) := by
        conv_lhs => rw [← coordReflectLin_invol k (gradient φ (coordReflect k c x))]
        exact matrixBilinearForm_coordReflectLin (hA_bd x hx.1) _ _
      rw [hconj, hgrad_ψ x, map_sub, sub_apply]
      ring
    have hR_eq : ∫ x in Bp, (h_ext x * φ x + h_ext (coordReflect k c x) *
        φ (coordReflect k c x)) = ∫ x in Bp, h x * ψ x := by
      refine setIntegral_congr_fun hBp_open.measurableSet fun x hx => ?_
      have hrx : ¬ c ≤ coordReflect k c x k := by
        rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
      simp only [h_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, ψ]
      ring
    rw [hL_eq, hR_eq]
    have hε_pde : ∀ ε : ℝ, 0 < ε →
        (∫ x in Bp, halfSpaceCutoff k c ε x * matrixBilinearForm (A x) (gradient ψ x) (G x)) +
        (∫ x in Bp, ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)) =
        ∫ x in Bp, h x * (halfSpaceCutoff k c ε x * ψ x) := by
      intro ε hε
      let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => halfSpaceCutoff k c ε x * ψ x
      have hid := hweak_pde η ((halfSpaceCutoff_contDiff k c ε).mul hψ_cd) hψ_cs.mul_left
        (tsupport_halfSpaceCutoff_mul_subset hε hψ_ts)
      have hgrad_η : ∀ x, gradient η x =
          halfSpaceCutoff k c ε x • gradient ψ x + ψ x • gradient (halfSpaceCutoff k c ε) x := by
        intro x
        have hd1 := ((halfSpaceCutoff_contDiff k c ε).differentiable (by simp) x).hasFDerivAt
        have hd2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt
        have hm : fderiv ℝ η x = halfSpaceCutoff k c ε x • fderiv ℝ ψ x +
            ψ x • fderiv ℝ (halfSpaceCutoff k c ε) x := (hd1.mul hd2).fderiv
        refine ext_inner_right ℝ fun v => ?_
        rw [gradient, InnerProductSpace.toDual_symm_apply, hm,
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          gradient, gradient, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply]
      have hgrad_ψ_cont : Continuous (gradient ψ) := contDiff_gradient_of_smooth hψ_cd
      have hgrad_ψ_cs : HasCompactSupport (gradient ψ) :=
        (hψ_cs.fderiv (𝕜 := ℝ)).comp_left
          (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm)
      obtain ⟨Mgψ, hMgψ⟩ := hgrad_ψ_cont.norm.bounded_above_of_compact_support
        (hgrad_ψ_cs.comp_left norm_zero)
      have hint1 : IntegrableOn (fun x =>
          halfSpaceCutoff k c ε x * matrixBilinearForm (A x) (gradient ψ x) (G x)) Bp := by
        refine ((hG_lp.integrable one_le_two).norm.const_mul (|Lam| * max Mgψ 0)).mono'
          ((halfSpaceCutoff_contDiff k c ε).continuous.aestronglyMeasurable.mul
            (aestronglyMeasurable_matrixBilinearForm_apply hA_meas_p
              hgrad_ψ_cont.aestronglyMeasurable hG_lp.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
        have h1 := hA_ell.upper_bound hx.1 (gradient ψ x) (G x)
        rw [← matrixBilinearForm_apply] at h1
        have h2 : ‖gradient ψ x‖ ≤ max Mgψ 0 := by
          have h := hMgψ x; rw [norm_norm] at h; exact h.trans (le_max_left _ _)
        calc halfSpaceCutoff k c ε x * |matrixBilinearForm (A x) (gradient ψ x) (G x)|
            ≤ 1 * (Lam * ‖gradient ψ x‖ * ‖G x‖) :=
              mul_le_mul (halfSpaceCutoff_le_one k c ε x) h1 (abs_nonneg _) zero_le_one
          _ ≤ |Lam| * max Mgψ 0 * ‖G x‖ := by
              rw [one_mul]; gcongr; exact le_abs_self _
      have hgrad_χ_cont : Continuous (gradient (halfSpaceCutoff k c ε)) :=
        contDiff_gradient_of_smooth (halfSpaceCutoff_contDiff k c ε)
      obtain ⟨Mχψ, hMχψ⟩ := Continuous.bounded_above_of_compact_support
        (hψ_cd.continuous.abs.mul hgrad_χ_cont.norm)
        ((hψ_cs.comp_left abs_zero).mul_right)
      have hint2 : IntegrableOn (fun x =>
          ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)) Bp := by
        refine ((hG_lp.integrable one_le_two).norm.const_mul (|Lam| * max Mχψ 0)).mono'
          (hψ_cd.continuous.aestronglyMeasurable.mul
            (aestronglyMeasurable_matrixBilinearForm_apply hA_meas_p
              hgrad_χ_cont.aestronglyMeasurable hG_lp.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hA_ell.upper_bound hx.1 (gradient (halfSpaceCutoff k c ε) x) (G x)
        rw [← matrixBilinearForm_apply] at h1
        have h2 : |ψ x| * ‖gradient (halfSpaceCutoff k c ε) x‖ ≤ max Mχψ 0 := by
          have h := hMχψ x
          rw [Real.norm_eq_abs, Pi.mul_apply,
            abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at h
          exact h.trans (le_max_left _ _)
        calc |ψ x| * |matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)|
            ≤ |ψ x| * (Lam * ‖gradient (halfSpaceCutoff k c ε) x‖ * ‖G x‖) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = Lam * (|ψ x| * ‖gradient (halfSpaceCutoff k c ε) x‖) * ‖G x‖ := by ring
          _ ≤ |Lam| * max Mχψ 0 * ‖G x‖ := by
              gcongr; exact le_abs_self _
      rw [← integral_add hint1 hint2]
      have hlhs : ∫ x in Bp, (halfSpaceCutoff k c ε x *
            matrixBilinearForm (A x) (gradient ψ x) (G x) +
          ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)) =
          ∫ x in Bp, matrixBilinearForm (A x) (gradient η x) (G x) := by
        refine setIntegral_congr_fun hBp_open.measurableSet fun x _ => ?_
        rw [hgrad_η x, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul]
      rw [hlhs, hid]
    have hlimL1 : Tendsto (fun ε : ℝ =>
        ∫ x in Bp, halfSpaceCutoff k c ε x * matrixBilinearForm (A x) (gradient ψ x) (G x))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, matrixBilinearForm (A x) (gradient ψ x) (G x))) := by
      have hgrad_ψ_cont : Continuous (gradient ψ) := contDiff_gradient_of_smooth hψ_cd
      have hgrad_ψ_cs : HasCompactSupport (gradient ψ) :=
        (hψ_cs.fderiv (𝕜 := ℝ)).comp_left
          (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm)
      obtain ⟨Mgψ, hMgψ⟩ := hgrad_ψ_cont.norm.bounded_above_of_compact_support
        (hgrad_ψ_cs.comp_left norm_zero)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => |Lam| * max Mgψ 0 * ‖G x‖) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun ε =>
          (halfSpaceCutoff_contDiff k c ε).continuous.aestronglyMeasurable.mul
            (aestronglyMeasurable_matrixBilinearForm_apply hA_meas_p
              hgrad_ψ_cont.aestronglyMeasurable hG_lp.aestronglyMeasurable)
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ => ?_
        filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
        have h1 := hA_ell.upper_bound hx.1 (gradient ψ x) (G x)
        rw [← matrixBilinearForm_apply] at h1
        have h2 : ‖gradient ψ x‖ ≤ max Mgψ 0 := by
          have h := hMgψ x; rw [norm_norm] at h; exact h.trans (le_max_left _ _)
        calc halfSpaceCutoff k c ε x * |matrixBilinearForm (A x) (gradient ψ x) (G x)|
            ≤ 1 * (Lam * ‖gradient ψ x‖ * ‖G x‖) :=
              mul_le_mul (halfSpaceCutoff_le_one k c ε x) h1 (abs_nonneg _) zero_le_one
          _ ≤ |Lam| * max Mgψ 0 * ‖G x‖ := by rw [one_mul]; gcongr; exact le_abs_self _
      · exact (hG_lp.integrable one_le_two).norm.const_mul (|Lam| * max Mgψ 0)
      · filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
        rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
    have hlimR : Tendsto (fun ε : ℝ =>
        ∫ x in Bp, h x * (halfSpaceCutoff k c ε x * ψ x))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, h x * ψ x)) := by
      obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * max Mψ 0) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun ε =>
          hh_meas.mul
            ((halfSpaceCutoff_contDiff k c ε).continuous.mul hψ_cd.continuous).aestronglyMeasurable
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ => ?_
        filter_upwards [hh_bdd] with x hxh
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
        have hψ_le : |ψ x| ≤ max Mψ 0 := by
          rw [← Real.norm_eq_abs]; exact (hMψ x).trans (le_max_left _ _)
        calc |h x| * (halfSpaceCutoff k c ε x * |ψ x|)
            ≤ M * (1 * max Mψ 0) := mul_le_mul hxh
                (mul_le_mul (halfSpaceCutoff_le_one k c ε x) hψ_le
                  (abs_nonneg _) zero_le_one)
                (mul_nonneg (halfSpaceCutoff_nonneg k c ε x) (abs_nonneg _)) hM
          _ = M * max Mψ 0 := by ring
      · exact integrableOn_const hvol_Bp.ne
      · filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
        rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
    have hlimL2 : Tendsto (fun ε : ℝ =>
        ∫ x in Bp, ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x))
        (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨Cst, hCst_nn, hCst⟩ := exists_deriv_smoothTransition_bound
      obtain ⟨Lφ0, hLφ0⟩ := (hφ.continuous_fderiv (by simp)).norm.bounded_above_of_compact_support
        ((hφc.fderiv (𝕜 := ℝ)).comp_left norm_zero)
      let Lφ : ℝ := max Lφ0 0
      have hLφ_nn : 0 ≤ Lφ := le_max_right _ _
      have hφ_lip : LipschitzWith Lφ.toNNReal φ :=
        lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable (by simp)) fun z => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLφ_nn]
          have h := hLφ0 z; rw [norm_norm] at h; exact h.trans (le_max_left _ _)
      have hψ_bdd : ∀ x ∈ Bp, |ψ x| ≤ 2 * Lφ * (x k - c) := fun x hx => by
        rw [show ψ x = φ x - φ (coordReflect k c x) from rfl, ← Real.dist_eq]
        have h1 := hφ_lip.dist_le_mul x (coordReflect k c x)
        rw [Real.coe_toNNReal _ hLφ_nn] at h1
        have hdist : dist x (coordReflect k c x) = 2 * (x k - c) := by
          rw [dist_eq_norm]
          have hvec : x - coordReflect k c x =
              (2 * (x k - c)) • EuclideanSpace.single k (1 : ℝ) := by
            ext j
            rw [PiLp.sub_apply, coordReflect_apply_coord, PiLp.smul_apply, smul_eq_mul,
              PiLp.ofLp_single]
            by_cases hjk : j = k
            · subst hjk; simp; ring
            · simp [hjk]
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2]),
            PiLp.norm_single, norm_one, mul_one]
        rw [hdist] at h1
        linarith
      have hlimL2_0 : Tendsto (fun ε : ℝ =>
          ∫ x in Bp, ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x))
          (𝓝[>] 0) (𝓝 (∫ _x in Bp, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => |Lam| * (4 * Cst * Lφ) * ‖G x‖) ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun ε =>
            hψ_cd.continuous.aestronglyMeasurable.mul
              (aestronglyMeasurable_matrixBilinearForm_apply hA_meas_p
                (contDiff_gradient_of_smooth (halfSpaceCutoff_contDiff k c ε)).aestronglyMeasurable
                hG_lp.aestronglyMeasurable)
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_mem => ?_
          have hε : 0 < ε := hε_mem
          filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
          by_cases hgt : c + 2 * ε < x k
          · have hgrad0 : gradient (halfSpaceCutoff k c ε) x = 0 := by
              rw [gradient, halfSpaceCutoff_fderiv_eq_zero_of_ge hε hgt]; simp
            rw [hgrad0, map_zero, zero_apply, mul_zero, norm_zero]
            positivity
          · push Not at hgt
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := hA_ell.upper_bound hx.1 (gradient (halfSpaceCutoff k c ε) x) (G x)
            rw [← matrixBilinearForm_apply] at h1
            have hgn : ‖gradient (halfSpaceCutoff k c ε) x‖ ≤ Cst * ε⁻¹ := by
              rw [halfSpaceCutoff_gradient, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
                abs_of_pos hε, PiLp.norm_single, norm_one, mul_one]
              exact mul_le_mul_of_nonneg_right (hCst _) (inv_nonneg.2 hε.le)
            have hψ_le : |ψ x| ≤ 4 * Lφ * ε := by
              calc |ψ x| ≤ 2 * Lφ * (x k - c) := hψ_bdd x hx
                _ ≤ 2 * Lφ * (2 * ε) := by nlinarith
                _ = 4 * Lφ * ε := by ring
            have hprod : |ψ x| * ‖gradient (halfSpaceCutoff k c ε) x‖ ≤ 4 * Cst * Lφ := by
              calc |ψ x| * ‖gradient (halfSpaceCutoff k c ε) x‖
                  ≤ (4 * Lφ * ε) * (Cst * ε⁻¹) :=
                    mul_le_mul hψ_le hgn (norm_nonneg _) (by positivity)
                _ = 4 * Cst * Lφ := by field_simp [hε.ne']
            calc |ψ x| * |matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)|
                ≤ |ψ x| * (Lam * ‖gradient (halfSpaceCutoff k c ε) x‖ * ‖G x‖) :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = Lam * (|ψ x| * ‖gradient (halfSpaceCutoff k c ε) x‖) * ‖G x‖ := by ring
              _ ≤ |Lam| * (4 * Cst * Lφ) * ‖G x‖ := by
                  gcongr; exact le_abs_self _
        · exact (hG_lp.integrable one_le_two).norm.const_mul (|Lam| * (4 * Cst * Lφ))
        · filter_upwards [ae_restrict_mem hBp_open.measurableSet] with x hx
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
          have hgrad0 : gradient (halfSpaceCutoff k c ε) x = 0 := by
            rw [gradient, halfSpaceCutoff_fderiv_eq_zero_of_ge hε.1 (by linarith [hε.2])]; simp
          rw [hgrad0, map_zero, zero_apply, mul_zero]
      simpa only [integral_zero] using hlimL2_0
    have hsum1 : Tendsto (fun ε : ℝ =>
        (∫ x in Bp, halfSpaceCutoff k c ε x * matrixBilinearForm (A x) (gradient ψ x) (G x)) +
        (∫ x in Bp, ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, matrixBilinearForm (A x) (gradient ψ x) (G x))) := by
      have hadd := hlimL1.add hlimL2
      rw [add_zero] at hadd
      exact hadd
    have hsum2 : Tendsto (fun ε : ℝ =>
        (∫ x in Bp, halfSpaceCutoff k c ε x * matrixBilinearForm (A x) (gradient ψ x) (G x)) +
        (∫ x in Bp, ψ x * matrixBilinearForm (A x) (gradient (halfSpaceCutoff k c ε) x) (G x)))
        (𝓝[>] 0) (𝓝 (∫ x in Bp, h x * ψ x)) :=
      hlimR.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hε_pde ε hε).symm)
    exact tendsto_nhds_unique hsum1 hsum2
  -- Step 3: Invoke interior `C^{1,α}` regularity on `ball x₀ R` and deduce oddness.
  obtain ⟨g, K, hg_c1, hwg, hGg, hK⟩ :=
    PaperLib.exists_contDiffOn_one_and_holder_gradient_of_raw isOpen_ball hR hM hα0 hα1 Subset.rfl
      hA_ext_ell hA_ext_hol hh_ext_meas hh_ext_bdd hw_ext_lp hG_ext_lp hweak_ext hpde_ext
  have hBp4_open : IsOpen {x ∈ ball x₀ (R / 4) | c < x k} :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hBp4_sub : {x ∈ ball x₀ (R / 4) | c < x k} ⊆ ball x₀ (R / 4) := fun _ h => h.1
  have hwg_p : w =ᵐ[volume.restrict {x ∈ ball x₀ (R / 4) | c < x k}] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBp4_sub hwg,
      ae_restrict_mem hBp4_open.measurableSet] with x h1 hx
    simpa only [w_ext, ite_eq_left hx.2.le] using h1
  have hGg_p : G =ᵐ[volume.restrict {x ∈ ball x₀ (R / 4) | c < x k}] gradient g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBp4_sub hGg,
      ae_restrict_mem hBp4_open.measurableSet] with x h1 hx
    simpa only [G_ext, ite_eq_left hx.2.le] using h1
  have hg_odd : ∀ x ∈ ball x₀ (R / 4), g (coordReflect k c x) = -g x := by
    have hpre : coordReflect k c ⁻¹' ball x₀ (R / 4) = ball x₀ (R / 4) := by
      ext x; exact coordReflect_mem_ball_iff hx₀ x
    have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) (ball x₀ (R / 4))
    rw [hpre] at hmp
    have hcomp_ae : (fun x => w_ext (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))]
        fun x => g (coordReflect k c x) := hmp.quasiMeasurePreserving.ae_eq_comp hwg
    have hw_anti : (fun x => w_ext (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))]
        fun x => -w_ext x := by
      have h0 : volume {x ∈ ball x₀ (R / 4) | x k = c} = 0 :=
        volume_ball_inter_coord_eq_zero (by linarith) k c
      have hae_ne : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x k ≠ c := by
        rw [ae_restrict_iff' measurableSet_ball, ae_iff]
        exact measure_mono_null (fun x hx => by
          simp only [mem_ofPred_eq, not_imp, not_not] at hx; exact hx) h0
      filter_upwards [hae_ne] with x hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrx : c ≤ coordReflect k c x k := by
          rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
        simp only [w_ext, ite_eq_left hrx, ite_eq_right (not_le.2 hlt), neg_neg]
      · have hrx : ¬ c ≤ coordReflect k c x k := by
          rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
        simp only [w_ext, ite_eq_right hrx, ite_eq_left hgt.le, coordReflect_invol]
    have hg_ae : (fun x => g (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))]
        fun x => -g x := (hcomp_ae.symm.trans hw_anti).trans (hwg.fun_comp Neg.neg)
    have hcont_comp : ContinuousOn (fun x => g (coordReflect k c x)) (ball x₀ (R / 4)) :=
      hg_c1.continuousOn.comp (coordReflect_continuous k c).continuousOn
        fun x hx => (coordReflect_mem_ball_iff hx₀ x).2 hx
    exact eqOn_of_ae_eq_of_continuousOn_open isOpen_ball hcont_comp hg_c1.continuousOn.neg hg_ae
  have hg_dir : ∀ x ∈ ball x₀ (R / 4), x k = c → g x = 0 := by
    intro x hx hxk
    have h1 := hg_odd x hx
    rw [coordReflect_self_of_eq k hxk] at h1
    linarith
  exact ⟨g, K, hg_c1, hwg_p, hGg_p, hK, hg_odd, hg_dir⟩

/-- Pullback of a weak Fréchet derivative under coordinate reflection `coordReflect k c` and
constant shift `-v₀`. If `w` has weak Fréchet derivative `x ↦ innerSL ℝ (G x)` on an open set
`U ⊆ ℝ^{m+1}`, then `x ↦ w (coordReflect k c x) - v₀` has weak Fréchet derivative
`x ↦ innerSL ℝ (coordReflectLin k (G (coordReflect k c x)))` on the reflected open set
`coordReflect k c ⁻¹' U`. -/
public theorem hasWeakFDerivOn_comp_coordReflect_sub_const
    (k : Fin (m + 1)) (c v₀ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hweak : HasWeakFDerivOn volume ⟨U, hU⟩ w (fun x => innerSL ℝ (G x))) :
    HasWeakFDerivOn volume
      ⟨coordReflect k c ⁻¹' U, hU.preimage (coordReflect_continuous k c)⟩
      (fun x => w (coordReflect k c x) - v₀)
      (fun x => innerSL ℝ (coordReflectLin k (G (coordReflect k c x)))) := by
  let Up : Set (EuclideanSpace ℝ (Fin (m + 1))) := coordReflect k c ⁻¹' U
  have hUp_open : IsOpen Up := hU.preimage (coordReflect_continuous k c)
  have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
    (coordReflect_measurableEmbedding k c) U
  have hw_loc : LocallyIntegrableOn (fun x => w (coordReflect k c x) - v₀) Up volume := by
    refine LocallyIntegrableOn.sub ?_ (locallyIntegrableOn_const v₀)
    intro x hx
    obtain ⟨s, hs_nhds, hs_int⟩ :=
      hweak.locallyIntegrableOn (coordReflect k c x) hx
    change s ∈ 𝓝[U] (coordReflect k c x) at hs_nhds
    rw [hU.nhdsWithin_eq hx] at hs_nhds
    refine ⟨coordReflect k c ⁻¹' s,
      nhdsWithin_le_nhds ((coordReflect_continuous k c).continuousAt.preimage_mem_nhds hs_nhds),
      ?_⟩
    have hmp_s := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) s
    exact (hmp_s.integrable_comp_emb (coordReflect_measurableEmbedding k c)).2 hs_int
  have hG_loc : LocallyIntegrableOn (fun x => coordReflectLin k (G (coordReflect k c x)))
      Up volume := by
    refine (coordReflectLin k).toContinuousLinearMap.locallyIntegrableOn_comp ?_
    intro x hx
    obtain ⟨s, hs_nhds, hs_int⟩ :=
      hweak.locallyIntegrableOn_deriv (coordReflect k c x) hx
    change s ∈ 𝓝[U] (coordReflect k c x) at hs_nhds
    rw [hU.nhdsWithin_eq hx] at hs_nhds
    have hG_locS : IntegrableOn G s volume := by
      have heq : G = fun y => (InnerProductSpace.toDual ℝ _).symm (innerSL ℝ (G y)) :=
        funext fun y => by
          apply ext_inner_right ℝ; intro v
          rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.integrable_comp hs_int
    refine ⟨coordReflect k c ⁻¹' s,
      nhdsWithin_le_nhds ((coordReflect_continuous k c).continuousAt.preimage_mem_nhds hs_nhds),
      ?_⟩
    have hmp_s := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) s
    exact (hmp_s.integrable_comp_emb (coordReflect_measurableEmbedding k c)).2 hG_locS
  refine PaperLib.hasWeakFDerivOn_of_coord_weak_deriv hUp_open hw_loc hG_loc ?_
  intro φ hφ hφc hts i
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => φ (coordReflect k c y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (coordReflect_contDiff k c)
  have hψ_cs : HasCompactSupport ψ := by
    simpa only [ψ, Function.comp_def, coordReflectHomeo_apply] using
      hφc.comp_homeomorph (coordReflectHomeo k c)
  have hψ_ts : tsupport ψ ⊆ U := by
    intro y hy
    have hmem : coordReflect k c y ∈ tsupport φ :=
      closure_minimal (s := Function.support (fun z => φ (coordReflect k c z)))
        (t := coordReflect k c ⁻¹' tsupport φ) (fun z hz => subset_tsupport φ hz)
        ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hy
    simpa [Up, coordReflect_invol] using hts hmem
  have hweak_c : HasWeakFDerivOn volume ⟨U, hU⟩ (fun _ => v₀) (fun _ => 0) :=
    (hasWeakFDerivOn_of_differentiableOn (Ω := ⟨U, hU⟩)
      (fun x _ => ⟨ball x 1, nhdsWithin_le_nhds (ball_mem_nhds x one_pos), by
        rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) => v₀) = fun _ => 0 from
          funext fun _ => fderiv_const_apply _]
        exact integrableOn_zero (ε' := EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)⟩)
      fun _ _ => differentiableAt_const v₀).congr_ae_deriv
        (Eventually.of_forall fun _ => by simp)
  have h0_const : ∫ y in U, v₀ * fderiv ℝ ψ y (EuclideanSpace.single i 1) = 0 := by
    have := coord_weak_deriv_of_hasWeakFDerivOn hU (G := fun _ => 0)
      (by simpa using hweak_c) hψ_cd hψ_cs hψ_ts i
    simpa using this
  have hw_id := coord_weak_deriv_of_hasWeakFDerivOn hU hweak hψ_cd hψ_cs hψ_ts i
  let s : ℝ := if i = k then -1 else 1
  have hs_sq : s * s = 1 := by by_cases hik : i = k <;> simp [s, hik]
  have hL : ∫ x in Up, (w (coordReflect k c x) - v₀) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      s * ∫ y in U, (w y - v₀) * fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
    rw [← integral_const_mul, ← (coordReflect_measurePreserving k c).setIntegral_preimage_emb
      (coordReflect_measurableEmbedding k c)
      (fun y => s * ((w y - v₀) * fderiv ℝ ψ y (EuclideanSpace.single i 1))) U]
    refine setIntegral_congr_fun hUp_open.measurableSet fun x _ => ?_
    rw [fderiv_comp_coordReflect_single k i c (hφ.differentiable (by simp) _), coordReflect_invol]
    change _ = s * ((w (coordReflect k c x) - v₀) * (s * _))
    calc (w (coordReflect k c x) - v₀) * fderiv ℝ φ x (EuclideanSpace.single i 1)
        = (s * s) * ((w (coordReflect k c x) - v₀) * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
          rw [hs_sq, one_mul]
      _ = s * ((w (coordReflect k c x) - v₀) * (s * fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
          ring
  have hR : ∫ x in Up, coordReflectLin k (G (coordReflect k c x)) i * φ x =
      s * ∫ y in U, G y i * ψ y := by
    rw [← integral_const_mul, ← (coordReflect_measurePreserving k c).setIntegral_preimage_emb
      (coordReflect_measurableEmbedding k c) (fun y => s * (G y i * ψ y)) U]
    refine setIntegral_congr_fun hUp_open.measurableSet fun x _ => ?_
    rw [coordReflectLin_apply_coord]
    simp only [ψ, coordReflect_invol, s]
    by_cases hik : i = k <;> simp [hik]
  have hsub_int : ∫ y in U, (w y - v₀) * fderiv ℝ ψ y (EuclideanSpace.single i 1) =
      (∫ y in U, w y * fderiv ℝ ψ y (EuclideanSpace.single i 1)) -
      (∫ y in U, v₀ * fderiv ℝ ψ y (EuclideanSpace.single i 1)) := by
    have hfd_cont : Continuous fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cs : HasCompactSupport fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1) :=
      (hψ_cs.fderiv (𝕜 := ℝ)).comp_left
        (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)
    have hint1 : IntegrableOn (fun y => w y * fderiv ℝ ψ y (EuclideanSpace.single i 1)) U := by
      obtain ⟨Mfd, hMfd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
      have hts_int := hweak.locallyIntegrableOn.integrableOn_compact_subset hψ_ts hψ_cs
      have h1 : IntegrableOn (fun y => w y * fderiv ℝ ψ y (EuclideanSpace.single i 1))
          (tsupport ψ) := by
        refine (hts_int.norm.const_mul (max Mfd 0)).mono'
          ((hweak.locallyIntegrableOn.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hψ_ts le_rfl)).mul hfd_cont.aestronglyMeasurable) ?_
        filter_upwards with y
        rw [norm_mul, mul_comm (max Mfd 0)]
        exact mul_le_mul_of_nonneg_left ((hMfd y).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : IntegrableOn (fun y => w y * fderiv ℝ ψ y (EuclideanSpace.single i 1))
          (U \ tsupport ψ) := by
        refine (integrableOn_zero (s := U \ tsupport ψ) (μ := volume)).congr_fun
          (fun y hy => by
            have hev : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy.2
            rw [hev.fderiv_eq]; simp)
          (hU.measurableSet.diff (isClosed_tsupport ψ).measurableSet)
      exact (h1.union h2).mono_set fun y hy => by by_cases h : y ∈ tsupport ψ <;> simp [h, hy]
    have hint2 : IntegrableOn (fun y => v₀ * fderiv ℝ ψ y (EuclideanSpace.single i 1)) U :=
      (hfd_cont.integrable_of_hasCompactSupport hfd_cs).const_mul v₀ |>.integrableOn
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hL, hsub_int, h0_const, sub_zero, hw_id, hR]
  ring

/-- Boundary `C^{1,α}` regularity (`0 < α < 1`) across a flat Dirichlet hyperplane `{x k = c}`
for the complementary half-ball `{x ∈ ball x₀ R | x k < c}` with `x₀ k = c` and constant Dirichlet
trace `v₀`. Suppose `(w, G)` is an `L²` weak solution pair of `-div(A ∇w) = h` on
`{x ∈ ball x₀ R | x k < c}`, where `A` is uniformly elliptic, `α`-Hölder continuous, and
block-diagonal in coordinate `k` on `ball x₀ R`, `h` is a.e. strongly measurable with `|h| ≤ M`
a.e., and `w` satisfies the `L²`-strip trace condition `δ⁻¹ ∫_{c - δ < x k < c} (w - v₀)² → 0` as
`δ → 0⁺`. Then `w` extends to a `C¹` function `g` on `ball x₀ (R / 4)` with `α`-Hölder continuous
gradient agreeing a.e. with `w` (and `gradient g` with `G`) on `{x ∈ ball x₀ (R / 4) | x k < c}`
and satisfying `g x = v₀` on `{x ∈ ball x₀ (R / 4) | x k = c}`. -/
public theorem exists_odd_c1_holder_of_halfBall_dirichlet_right
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c M lam Lam : ℝ} {Ka α : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 < α) (hα1 : α < 1)
    (k : Fin (m + 1)) (hx₀ : x₀ k = c) (v₀ : ℝ)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_hol : HolderOnWith Ka α (fun x => matrixBilinearForm (A x)) (ball x₀ R))
    (hA_bd : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k → A x k j = 0 ∧ A x j k = 0)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ ball x₀ R | x k < c}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ ball x₀ R | x k < c}, |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | x k < c}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ ball x₀ R | x k < c}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ ball x₀ R | x k < c}, isOpen_ball.inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)⟩
      w (fun x => innerSL ℝ (G x)))
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x ∈ ball x₀ R | x k < c} →
      ∫ x in {x ∈ ball x₀ R | x k < c}, matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ ball x₀ R | x k < c}, h x * φ x)
    (htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in {x ∈ ball x₀ R | x k < c} ∩ {x | c - δ < x k}, (w x - v₀) ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | x k < c})] g ∧
      G =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | x k < c})] gradient g ∧
      HolderOnWith K α (gradient g) (ball x₀ (R / 4)) ∧
      (∀ x ∈ ball x₀ (R / 4), x k = c → g x = v₀) := by
  let Bp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c < x k}
  let Bm : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | x k < c}
  have hBp_open : IsOpen Bp :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hBm_open : IsOpen Bm :=
    isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)
  have hpre : coordReflect k c ⁻¹' Bm = Bp := by
    ext x
    simp only [mem_preimage, Bm, Bp, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀,
      coordReflect_apply_coord, ite_true]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
    (coordReflect_measurableEmbedding k c) Bm
  rw [hpre] at hmp
  let A' := fun x => A (coordReflect k c x)
  let w' := fun x => w (coordReflect k c x) - v₀
  let G' := fun x => coordReflectLin k (G (coordReflect k c x))
  let h' := fun x => h (coordReflect k c x)
  have hA'_ell : UniformlyEllipticOn (ball x₀ R) A' lam Lam := by
    obtain ⟨hlo, hle, _⟩ := uniformlyEllipticOn_iff.1 hA_ell
    exact uniformlyEllipticOn_iff.2 ⟨hlo, hle, fun x hx =>
      let hx' := (coordReflect_mem_ball_iff hx₀ x).2 hx
      ⟨hA_ell.lower_bound hx', hA_ell.upper_bound hx'⟩⟩
  have hA'_hol : HolderOnWith Ka α (fun x => matrixBilinearForm (A' x)) (ball x₀ R) :=
    fun x hx y hy => by
      simpa only [coordReflect_edist] using
        hA_hol _ ((coordReflect_mem_ball_iff hx₀ x).2 hx) _ ((coordReflect_mem_ball_iff hx₀ y).2 hy)
  have hA'_bd : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k → A' x k j = 0 ∧ A' x j k = 0 :=
    fun x hx => hA_bd _ ((coordReflect_mem_ball_iff hx₀ x).2 hx)
  have hvol_Bp : volume Bp < ⊤ :=
    (measure_mono (show Bp ⊆ ball x₀ R from fun _ h => h.1)).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict Bp) := ⟨by simpa using hvol_Bp⟩
  have hw'_lp : MemLp w' 2 (volume.restrict Bp) :=
    (hw_lp.comp_measurePreserving hmp).sub (memLp_const v₀)
  have hG'_lp : MemLp G' 2 (volume.restrict Bp) :=
    (coordReflectLin k).toContinuousLinearMap.comp_memLp' (hG_lp.comp_measurePreserving hmp)
  have hweak' : HasWeakFDerivOn volume ⟨Bp, hBp_open⟩ w' (fun x => innerSL ℝ (G' x)) := by
    have h0 := hasWeakFDerivOn_comp_coordReflect_sub_const k c v₀ hBm_open hweak
    have heq_open : (⟨coordReflect k c ⁻¹' Bm,
        hBm_open.preimage (coordReflect_continuous k c)⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) = ⟨Bp, hBp_open⟩ := TopologicalSpace.Opens.ext hpre
    rwa [heq_open] at h0
  have hpde' : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Bp →
      ∫ x in Bp, matrixBilinearForm (A' x) (gradient φ x) (G' x) = ∫ x in Bp, h' x * φ x := by
    intro φ hφ hφc hts
    let ψ := fun y => φ (coordReflect k c y)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (coordReflect_contDiff k c)
    have hψ_cs : HasCompactSupport ψ := by
      simpa only [ψ, Function.comp_def, coordReflectHomeo_apply] using
        hφc.comp_homeomorph (coordReflectHomeo k c)
    have hψ_ts : tsupport ψ ⊆ Bm := by
      intro y hy
      have hmem := hts (closure_minimal
        (s := Function.support (fun z => φ (coordReflect k c z)))
        (t := coordReflect k c ⁻¹' tsupport φ) (fun z hz => subset_tsupport φ hz)
        ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hy)
      rw [← hpre] at hmem
      simpa [coordReflect_invol] using hmem
    have hL : ∫ x in Bp, matrixBilinearForm (A' x) (gradient φ x) (G' x) =
        ∫ y in Bm, matrixBilinearForm (A y) (gradient ψ y) (G y) := by
      rw [← (coordReflect_measurePreserving k c).setIntegral_preimage_emb
        (coordReflect_measurableEmbedding k c)
        (fun y => matrixBilinearForm (A y) (gradient ψ y) (G y)) Bm, hpre]
      refine setIntegral_congr_fun hBp_open.measurableSet fun x hx => ?_
      change matrixBilinearForm (A (coordReflect k c x)) (gradient φ x)
          (coordReflectLin k (G (coordReflect k c x))) =
        matrixBilinearForm (A (coordReflect k c x))
          (gradient (fun y => φ (coordReflect k c y)) (coordReflect k c x))
          (G (coordReflect k c x))
      rw [gradient_comp_coordReflect k c (hφ.differentiable (by simp) _), coordReflect_invol]
      conv_lhs => rw [← coordReflectLin_invol k (gradient φ x)]
      exact matrixBilinearForm_coordReflectLin
        (hA_bd _ ((coordReflect_mem_ball_iff hx₀ x).2 hx.1)) _ _
    have hR : ∫ x in Bp, h' x * φ x = ∫ y in Bm, h y * ψ y := by
      rw [← (coordReflect_measurePreserving k c).setIntegral_preimage_emb
        (coordReflect_measurableEmbedding k c) (fun y => h y * ψ y) Bm, hpre]
      refine setIntegral_congr_fun hBp_open.measurableSet fun x _ => by
        simp [h', ψ, coordReflect_invol]
    rw [hL, hR]
    exact hweak_pde ψ hψ_cd hψ_cs hψ_ts
  have htr' : Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in Bp ∩ {x | x k < c + δ}, w' x ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine htr.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ => ?_)
    congr 1
    have hpre_δ : coordReflect k c ⁻¹' (Bm ∩ {x | c - δ < x k}) = Bp ∩ {x | x k < c + δ} := by
      ext x
      simp only [mem_preimage, mem_inter_iff, Bm, Bp, mem_ofPred_eq,
        coordReflect_mem_ball_iff hx₀, coordReflect_apply_coord, ite_true]
      constructor <;> intro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by linarith⟩, by linarith⟩
    rw [← hpre_δ]
    exact ((coordReflect_measurePreserving k c).setIntegral_preimage_emb
      (coordReflect_measurableEmbedding k c) (fun y => (w y - v₀) ^ 2)
      (Bm ∩ {x | c - δ < x k})).symm
  obtain ⟨g', K, hg'_c1, hwg', hGg', hK', _, hg'_dir⟩ :=
    exists_odd_c1_holder_of_halfBall_dirichlet hR hM hα0 hα1 k hx₀ hA'_ell hA'_hol hA'_bd
      (hh_meas.comp_measurePreserving hmp) (hmp.quasiMeasurePreserving.ae hh_bdd)
      hw'_lp hG'_lp hweak' hpde' htr'
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => g' (coordReflect k c x) + v₀
  have hg_c1 : ContDiffOn ℝ 1 g (ball x₀ (R / 4)) :=
    (hg'_c1.comp ((coordReflect_contDiff k c).of_le (by simp)).contDiffOn
      fun x hx => (coordReflect_mem_ball_iff hx₀ x).2 hx).add contDiffOn_const
  have hgrad_g : ∀ x ∈ ball x₀ (R / 4),
      gradient g x = coordReflectLin k (gradient g' (coordReflect k c x)) := fun x hx => by
    have hdiff' : DifferentiableAt ℝ g' (coordReflect k c x) :=
      (hg'_c1.contDiffAt (isOpen_ball.mem_nhds
        ((coordReflect_mem_ball_iff hx₀ x).2 hx))).differentiableAt one_ne_zero
    have hadd : gradient g x = gradient (fun y => g' (coordReflect k c y)) x := by
      have hd := (hdiff'.comp x (coordReflect_hasFDerivAt k c x).differentiableAt).hasFDerivAt
      rw [gradient, gradient]
      congr 1
      exact (hd.add_const v₀).fderiv
    rw [hadd, gradient_comp_coordReflect k c hdiff']
  have hpre4 : coordReflect k c ⁻¹' {x ∈ ball x₀ (R / 4) | c < x k} =
      {x ∈ ball x₀ (R / 4) | x k < c} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀,
      coordReflect_apply_coord, ite_true]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hmp4 := (coordReflect_measurePreserving k c).restrict_preimage_emb
    (coordReflect_measurableEmbedding k c) {x ∈ ball x₀ (R / 4) | c < x k}
  rw [hpre4] at hmp4
  have hBm4_open : IsOpen {x ∈ ball x₀ (R / 4) | x k < c} :=
    isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)
  refine ⟨g, K, hg_c1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmp4.quasiMeasurePreserving.ae_eq_comp hwg'] with x hx
    simp only [w', Function.comp_apply, coordReflect_invol] at hx
    simp only [g]; linarith
  · filter_upwards [hmp4.quasiMeasurePreserving.ae_eq_comp hGg',
      ae_restrict_mem hBm4_open.measurableSet] with x hx hxm
    simp only [G', Function.comp_apply, coordReflect_invol] at hx
    rw [hgrad_g x hxm.1, ← hx, coordReflectLin_invol]
  · intro x hx y hy
    rw [hgrad_g x hx, hgrad_g y hy, (coordReflectLin k).isometry.edist_eq,
      ← coordReflect_edist k c x y]
    exact hK' _ ((coordReflect_mem_ball_iff hx₀ x).2 hx) _ ((coordReflect_mem_ball_iff hx₀ y).2 hy)
  · intro x hx hxk
    simp only [g, coordReflect_self_of_eq k hxk, hg'_dir x hx hxk, zero_add]

end OddReflection

end PaperLib.Analysis.NonlinearParabolicRegularity
