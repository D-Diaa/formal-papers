module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BesselInterp
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Smooth Bounded Multipliers and Local Diffeomorphisms on $H^s(\mathbb{R}^d)$

Uses complex interpolation, duality, and the order-shift identity from `BesselInterp` to prove:

1. **Smooth bounded multipliers (`smulBoundedCLM`)**: boundedness of $u \mapsto g \cdot u$ on
   $H^s(\mathbb{R}^d, \mathbb{C})$ for every $s \in \mathbb{R}$ when all derivatives of $g$ are
   bounded, with translation-invariant operator norm (`norm_smulBoundedCLM_translate`) and
   agreement with `BesselPotentialSpace.smulLeftCLM` for Schwartz functions.
2. **Local diffeomorphism pullback (`compLocalDiffeoCLM`)**: boundedness of
   $u \mapsto \chi \cdot (u \circ \Phi)$ on $H^s(\mathbb{R}^d, \mathbb{C})$ for every
   $s \in \mathbb{R}$ and every local smooth diffeomorphism $\Phi : U \to V$ with
   $\mathrm{tsupport}\,\chi \subseteq U$.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution Filter Function Set
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace ContDiff Topology LineDeriv Real

namespace Microlocal

section SmoothBoundedMultipliers

variable {d : ℕ}

/-- A smooth function with all derivatives bounded has temperate growth. -/
lemma hasTemperateGrowth_of_bounded_derivs {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    g.HasTemperateGrowth := by
  refine ⟨hg, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd n
  refine ⟨0, max C 0, fun x ↦ ?_⟩
  simp only [pow_zero, mul_one]
  exact (hC x).trans (le_max_left C 0)

private lemma bounded_derivs_fderiv_apply {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C)
    (v : TauCeti.CoordinateSpace d) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ g x v) ∧
      ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ g y v) x‖ ≤ C := by
  refine ⟨(hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd (m + 1)
  refine ⟨max C 0 * ‖v‖, fun x ↦ ?_⟩
  have hle : ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ g y v) x‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) g x‖ * ‖v‖ := by
    have heq : (fun y ↦ fderiv ℝ g y v) =
        (ContinuousLinearMap.apply ℝ ℂ v) ∘ (fderiv ℝ g) := rfl
    rw [heq]
    have h1 := (ContinuousLinearMap.apply ℝ ℂ v).norm_iteratedFDeriv_comp_left
      (n := m) (x := x) ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x))
      (by exact_mod_cast le_top)
    have h2 : ‖ContinuousLinearMap.apply ℝ ℂ v‖ ≤ ‖v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦
        (L.le_opNorm v).trans_eq (mul_comm _ _)
    rw [norm_iteratedFDeriv_fderiv] at h1
    calc ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ g) x‖
        ≤ ‖ContinuousLinearMap.apply ℝ ℂ v‖ * ‖iteratedFDeriv ℝ (m + 1) g x‖ := h1
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) g x‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (m + 1) g x‖ * ‖v‖ := mul_comm _ _
  exact hle.trans (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg v))

private lemma schwartz_integrable_norm_sq (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (u.memLp 2 volume).aestronglyMeasurable).mp (u.memLp 2 volume)

private lemma exists_norm_smul_toBessel_nat_le (k : ℕ) :
    ∀ {g : TauCeti.CoordinateSpace d → ℂ}, ContDiff ℝ ∞ g →
      (∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ g u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  induction k with
  | zero =>
    intro g hg hbd
    have htg := hasTemperateGrowth_of_bounded_derivs hg hbd
    obtain ⟨C, hC⟩ := hbd 0
    refine ⟨max C 0, le_max_right _ _, fun u ↦ ?_⟩
    have h0 : ∀ x, ‖g x‖ ≤ max C 0 := fun x ↦ by
      have := hC x
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 ≤
        (max C 0 * ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖) ^ 2 := by
      have hlhs : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 =
          ∫ x, ‖(SchwartzMap.smulLeftCLM ℂ g u) x‖ ^ 2 := by
        rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
          norm_L2_sq_eq_integral]
        exact integral_congr_ae
          ((SchwartzMap.coeFn_toLp _ 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
      have hrhs : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖ ^ 2 =
          ∫ x, ‖u x‖ ^ 2 := by
        rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
          norm_L2_sq_eq_integral]
        exact integral_congr_ae
          ((SchwartzMap.coeFn_toLp _ 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hlhs, mul_pow, hrhs, ← integral_const_mul]
      refine integral_mono (schwartz_integrable_norm_sq (SchwartzMap.smulLeftCLM ℂ g u))
        ((schwartz_integrable_norm_sq u).const_mul _) fun x ↦ ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h0 x) 2) (sq_nonneg _)
    have hcast : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℕ) : ℝ) 2 w‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 w‖ :=
      fun w ↦ congrArg (fun s : ℝ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 w‖) Nat.cast_zero
    rw [hcast, hcast]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  | succ k ih =>
    intro g hg hbd
    have htg := hasTemperateGrowth_of_bounded_derivs hg hbd
    obtain ⟨C0, hC0, hle0⟩ := ih hg hbd
    have hdj : ∀ j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ))) u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := fun j ↦ by
      obtain ⟨hsmj, hbdj⟩ := bounded_derivs_fderiv_apply hg hbd (EuclideanSpace.single j (1 : ℝ))
      exact ih hsmj hbdj
    choose Cj hCj0 hlej using hdj
    refine ⟨Real.sqrt (C0 ^ 2 + 2 * (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, Cj j ^ 2)),
      Real.sqrt_nonneg _, fun u ↦ ?_⟩
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 ≤
        (C0 ^ 2 + 2 * (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, Cj j ^ 2)) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2 u‖ ^ 2 := by
      rw [Nat.cast_succ, norm_toBessel_add_one_sq (k : ℝ)]
      have hterm : ∀ j : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ g u))‖ ^ 2 ≤
            2 * (Cj j ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
              C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2) := fun j ↦ by
        let ej : TauCeti.CoordinateSpace d := EuclideanSpace.single j (1 : ℝ)
        have hdj_tg := hasTemperateGrowth_of_bounded_derivs
          (bounded_derivs_fderiv_apply hg hbd ej).1 (bounded_derivs_fderiv_apply hg hbd ej).2
        have hleib : ∂_{ej} (SchwartzMap.smulLeftCLM ℂ g u) =
            SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ g x ej) u +
              SchwartzMap.smulLeftCLM ℂ g (∂_{ej} u) := by
          ext x
          rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hdj_tg,
            SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.lineDerivOp_apply_eq_fderiv,
            SchwartzMap.lineDerivOp_apply_eq_fderiv]
          have hfn : (SchwartzMap.smulLeftCLM ℂ g u : TauCeti.CoordinateSpace d → ℂ) =
              g * (u : TauCeti.CoordinateSpace d → ℂ) := by
            ext y; rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, Pi.mul_apply]
          rw [hfn, fderiv_mul (hg.differentiable (by simp) x) (u.differentiableAt)]
          simp [smul_eq_mul, add_comm, mul_comm]
        rw [hleib, map_add]
        have htri := norm_add_le
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ g x ej) u))
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ g (∂_{ej} u)))
        have h1 := hlej j u
        have h2 := hle0 (∂_{ej} u)
        nlinarith [sq_nonneg (Cj j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ -
          C0 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (∂_{ej} u)‖),
          norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ g x ej) u) +
            SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (SchwartzMap.smulLeftCLM ℂ g (∂_{ej} u)))]
      have hsum_le : ∑ j : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ g u))‖ ^ 2 ≤
          2 * ((∑ j : Fin d, Cj j ^ 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
            C0 ^ 2 * ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2) := by
        calc _ ≤ ∑ j : Fin d,
              2 * (Cj j ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
              C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = _ := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hbase : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 ≤
          C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
        have := hle0 u
        nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ g u)),
          norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u)]
      have hu_norm := norm_toBessel_add_one_sq (k : ℝ) u
      have hu_k_le : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
        rw [hu_norm]
        have : 0 ≤ ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 := by
          positivity
        linarith
      have hu_d_le : ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
        rw [hu_norm]
        linarith [sq_nonneg ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖]
      have hpos_sum : 0 ≤ ∑ j : Fin d, Cj j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 +
            ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ g u))‖ ^ 2
          ≤ C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
            ((2 * π) ^ 2)⁻¹ * (2 * ((∑ j : Fin d, Cj j ^ 2) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
              C0 ^ 2 * ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2)) := by
            gcongr
        _ = C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
            2 * (((2 * π) ^ 2)⁻¹ * (∑ j : Fin d, Cj j ^ 2)) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
            2 * C0 ^ 2 * (((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2) := by ring
        _ ≤ C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 +
            2 * (((2 * π) ^ 2)⁻¹ * (∑ j : Fin d, Cj j ^ 2)) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 +
            2 * C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
            gcongr
        _ = (C0 ^ 2 + 2 * (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, Cj j ^ 2)) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by ring
    have hnonneg : 0 ≤ C0 ^ 2 + 2 * (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, Cj j ^ 2) := by
      positivity
    have hsq' : ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ g u)‖ ^ 2 ≤
        (Real.sqrt (C0 ^ 2 + 2 * (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, Cj j ^ 2)) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2 u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]
      exact hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

private lemma exists_norm_smul_toBessel_int_le (k : ℤ)
    {g : TauCeti.CoordinateSpace d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ g u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  have htg := hasTemperateGrowth_of_bounded_derivs hg hbd
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hcast]
    exact exists_norm_smul_toBessel_nat_le n hg hbd
  · obtain ⟨C, hC0, hle⟩ := exists_norm_smul_toBessel_nat_le n hg hbd
    let M : H^{(n : ℝ)}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ]
        H^{(n : ℝ)}(TauCeti.CoordinateSpace d, ℂ) :=
      LinearMap.extendOfNorm
        ((SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2).toLinearMap.comp
          (SchwartzMap.smulLeftCLM ℂ g).toLinearMap)
        (SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2).toLinearMap
    have hM_norm : ‖M‖ ≤ C := LinearMap.opNorm_extendOfNorm_le
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (n : ℝ) ENNReal.ofNat_ne_top)
      hC0 hle
    have hM_eq : ∀ φ : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        M (SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2 φ) =
          SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ g φ) :=
      fun φ ↦ LinearMap.extendOfNorm_eq
        (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (n : ℝ) ENNReal.ofNat_ne_top)
        ⟨C, hle⟩ φ
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have hcast : ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) := by simp
    rw [hcast]
    have hdual : scalarDualEquiv (n : ℝ)
        (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 (SchwartzMap.smulLeftCLM ℂ g u)) =
        (scalarDualEquiv (n : ℝ)
          (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)).comp M := by
      refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hM_eq, scalarDualEquiv_toBesselPotentialSpaceCLM,
        scalarDualEquiv_toBesselPotentialSpaceCLM]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
      ring
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 (SchwartzMap.smulLeftCLM ℂ g u)‖
        = ‖scalarDualEquiv (n : ℝ) (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ g u))‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ = ‖(scalarDualEquiv (n : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)).comp M‖ := by rw [hdual]
      _ ≤ ‖scalarDualEquiv (n : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)‖ * ‖M‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u‖ * C := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_left hM_norm (norm_nonneg _)
      _ = C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u‖ := mul_comm _ _

/-- Boundedness of multiplication by a smooth function with bounded derivatives on
$H^s(\mathbb{R}^d, \mathbb{C})$ for every $s \in \mathbb{R}$. -/
lemma exists_norm_smul_toBessel_le (s : ℝ) {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM ℂ g u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
  exists_norm_schwartzLM_toBessel_le (SchwartzMap.smulLeftCLM ℂ g).toLinearMap
    (fun k ↦ exists_norm_smul_toBessel_int_le k hg hbd) s

/-- Multiplication by a smooth function with all derivatives bounded as a continuous linear
operator on $H^s(\mathbb{R}^d, \mathbb{C})$ for any $s \in \mathbb{R}$. -/
def smulBoundedCLM (s : ℝ) (g : TauCeti.CoordinateSpace d → ℂ) :
    H^{s}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
  LinearMap.extendOfNorm
    ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ g).toLinearMap)
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

lemma smulBoundedCLM_toBessel (s : ℝ) {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    smulBoundedCLM s g (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM ℂ g u) :=
  let ⟨C, _, hle⟩ := exists_norm_smul_toBessel_le s hg hbd
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) ⟨C, hle⟩ u

lemma smulBoundedCLM_translate_eq (s : ℝ) (a : TauCeti.CoordinateSpace d)
    {g : TauCeti.CoordinateSpace d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    smulBoundedCLM s (fun x ↦ g (x - a)) =
      (translateSobolev s a).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((smulBoundedCLM s g).comp
          (translateSobolev s a).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hg' : ContDiff ℝ ∞ (fun x ↦ g (x - a)) := hg.comp (contDiff_id.sub contDiff_const)
  have hbd' : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ g (y - a)) x‖ ≤ C := fun m ↦ by
    obtain ⟨C, hC⟩ := hbd m
    refine ⟨C, fun x ↦ ?_⟩
    have heq : (fun y ↦ g (y - a)) = fun y ↦ g (y + (-a)) := by ext y; rw [sub_eq_add_neg]
    rw [heq, iteratedFDeriv_comp_add_right]
    exact hC (x + (-a))
  have htg := hasTemperateGrowth_of_bounded_derivs hg hbd
  have htg' := hasTemperateGrowth_of_bounded_derivs hg' hbd'
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  change smulBoundedCLM s (fun x ↦ g (x - a)) (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
    translateSobolev s a
      (smulBoundedCLM s g ((translateSobolev s a).symm
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)))
  rw [smulBoundedCLM_toBessel s hg' hbd', translateSobolev_symm_toBessel,
    smulBoundedCLM_toBessel s hg hbd, translateSobolev_toBessel]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.smulLeftCLM_apply_apply htg']

lemma norm_smulBoundedCLM_translate (s : ℝ) (a : TauCeti.CoordinateSpace d)
    {g : TauCeti.CoordinateSpace d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    ‖smulBoundedCLM s (fun x ↦ g (x - a))‖ = ‖smulBoundedCLM s g‖ := by
  rw [smulBoundedCLM_translate_eq s a hg hbd]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖translateSobolev s a (smulBoundedCLM s g ((translateSobolev s a).symm x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ((smulBoundedCLM s g).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := ((translateSobolev s a).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((smulBoundedCLM s g).comp
        (translateSobolev s a).symm.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm
      (translateSobolev s a x)
    change ‖translateSobolev s a (smulBoundedCLM s g
        ((translateSobolev s a).symm (translateSobolev s a x)))‖ ≤ _ at h1
    simpa only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map] using h1

lemma smulBoundedCLM_eq_smulLeftCLM (s : ℝ) (φ : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    smulBoundedCLM s (φ : TauCeti.CoordinateSpace d → ℂ) =
      BesselPotentialSpace.smulLeftCLM s φ := by
  have hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (φ : TauCeti.CoordinateSpace d → ℂ) x‖ ≤ C :=
    fun m ↦ by
      obtain ⟨C, hC⟩ := φ.decay' 0 m
      refine ⟨C, fun x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ m φ.toFun x‖ ≤ C
      simpa using hC x
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  have hsm : ContDiff ℝ ∞ (φ : TauCeti.CoordinateSpace d → ℂ) := φ.smooth'
  rw [smulBoundedCLM_toBessel s hsm hbd]
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]

end SmoothBoundedMultipliers

section LocalDiffeomorphism

variable {d : ℕ}

/-- Compactly supported smooth pullback $u \mapsto \chi \cdot (u \circ \Phi)$ as a Schwartz map. -/
def pullbackSchwartz {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
  let f : TauCeti.CoordinateSpace d → ℂ := Set.indicator U (fun x ↦ χ x * u (Φ x))
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hχ fun x hx ↦ ?_
    by_contra hnot
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    by_cases hxU : x ∈ U
    · simp [f, Set.indicator_of_mem hxU, hχ0]
    · exact Set.indicator_of_notMem hxU _
  have hsm : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hev : f =ᶠ[𝓝 x] fun y ↦ χ y * u (Φ y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact Set.indicator_of_mem hy _
      exact (χ.smooth'.contDiffAt.mul
        (u.smooth'.contDiffAt.comp x
          (hΦ.contDiffAt (hU.mem_nhds hx)))).congr_of_eventuallyEq hev
    · have hnot : x ∉ tsupport (χ : TauCeti.CoordinateSpace d → ℂ) := fun hmem ↦ hx (hχU hmem)
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U
        · simp [f, Set.indicator_of_mem hyU, hχ0]
        · exact Set.indicator_of_notMem hyU _
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hcs.toSchwartzMap hsm

lemma pullbackSchwartz_apply {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    pullbackSchwartz hU hΦ χ hχ hχU u x = Set.indicator U (fun y ↦ χ y * u (Φ y)) x := by
  unfold pullbackSchwartz
  exact HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- Linear-map wrapper for `pullbackSchwartz`. -/
def pullbackSchwartzLM {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U) :
    𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) where
  toFun := pullbackSchwartz hU hΦ χ hχ hχU
  map_add' u v := by
    ext x
    simp only [pullbackSchwartz_apply, add_apply]
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]; ring
    · simp [Set.indicator_of_notMem hx]
  map_smul' c u := by
    ext x
    simp only [pullbackSchwartz_apply, smul_apply, RingHom.id_apply, smul_eq_mul]
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]; ring
    · simp [Set.indicator_of_notMem hx]

@[simp]
lemma pullbackSchwartzLM_apply {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    pullbackSchwartzLM hU hΦ χ hχ hχU u = pullbackSchwartz hU hΦ χ hχ hχU u := by rfl

private lemma contDiff_clm_det :
    ContDiff ℝ ∞ (fun L : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d ↦ L.det) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hdet : (fun L : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d ↦ L.det) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) (σ i) := by
    ext L
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun i _ ↦ ?_)
  let ev : (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (σ i)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))
  exact ev.contDiff

private lemma contDiffAt_abs_of_ne_zero {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ abs r := by
  rcases hr.lt_or_gt with hlt | hgt
  · exact contDiffAt_id.neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ abs_of_neg hx)
  · exact contDiffAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ abs_of_pos hx)

private lemma exists_norm_pullback_nat_le (k : ℕ) :
    ∀ {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U), IsOpen V →
      ∀ {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
      (hΦ : ContDiffOn ℝ ∞ Φ U), ContDiffOn ℝ ∞ Ψ V →
      MapsTo Φ U V → MapsTo Ψ V U → LeftInvOn Ψ Φ U → LeftInvOn Φ Ψ V →
      ∀ (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
      (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
      (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  induction k with
  | zero =>
    intro U V hU hV Φ Ψ hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU
    have hdet_cont : ContinuousOn (fun x ↦ |(fderiv ℝ Φ x).det|) U := by
      refine continuous_abs.comp_continuousOn ?_
      exact contDiff_clm_det.continuous.comp_continuousOn
        ((hΦ.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn)
    have hdet_pos : ∀ x ∈ U, 0 < |(fderiv ℝ Φ x).det| := fun x hx ↦ by
      rw [abs_pos]
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
        ((hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
      have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ x)) (Φ x) :=
        ((hΨ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hΦ_maps hx))).hasFDerivAt
      have hcomp : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x)) x := h2.comp x h1
      have hid : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hΨΦ hy)
      have heq := hcomp.unique hid
      have hmul : (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
        have := congrArg ContinuousLinearMap.det heq
        simpa [ContinuousLinearMap.det] using this
      exact right_ne_zero_of_mul_eq_one hmul
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport (χ : TauCeti.CoordinateSpace d → ℂ),
        ‖χ x‖ ^ 2 / |(fderiv ℝ Φ x).det| ≤ M := by
      rcases (tsupport (χ : TauCeti.CoordinateSpace d → ℂ)).eq_empty_or_nonempty with hce | hcne
      · exact ⟨0, le_rfl, fun x hx ↦ (hce ▸ hx).elim⟩
      · have hcont : ContinuousOn (fun x ↦ ‖χ x‖ ^ 2 / |(fderiv ℝ Φ x).det|)
            (tsupport (χ : TauCeti.CoordinateSpace d → ℂ)) :=
          ((χ.continuous.norm.pow 2).continuousOn).div (hdet_cont.mono hχU)
            fun x hx ↦ (hdet_pos x (hχU hx)).ne'
        obtain ⟨x₀, _, hmax⟩ := hχ.exists_isMaxOn hcne hcont
        exact ⟨max (‖χ x₀‖ ^ 2 / |(fderiv ℝ Φ x₀).det|) 0, le_max_right _ _,
          fun x hx ↦ (hmax hx).trans (le_max_left _ _)⟩
    refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun u ↦ ?_⟩
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2
          (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖ ^ 2 := by
      have hlhs : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2
            (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 =
          ∫ x in U, ‖χ x‖ ^ 2 * ‖u (Φ x)‖ ^ 2 := by
        rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
          norm_L2_sq_eq_integral]
        have hstep1 : ∫ x, ‖((pullbackSchwartz hU hΦ χ hχ hχU u).toLp 2 volume) x‖ ^ 2 =
            ∫ x, ‖(pullbackSchwartz hU hΦ χ hχ hχU u) x‖ ^ 2 :=
          integral_congr_ae ((SchwartzMap.coeFn_toLp (pullbackSchwartz hU hΦ χ hχ hχU u) 2
            volume).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hstep1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx ↦ by
            simp [pullbackSchwartz_apply, Set.indicator_of_notMem hx])]
        refine setIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
        simp [pullbackSchwartz_apply, Set.indicator_of_mem hx, mul_pow]
      have hrhs : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖ ^ 2 =
          ∫ y, ‖u y‖ ^ 2 := by
        rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
          norm_L2_sq_eq_integral]
        exact integral_congr_ae
          ((SchwartzMap.coeFn_toLp u 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
      have himg : Φ '' U = V := by
        ext y
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hΦ_maps hx, fun hy ↦ ⟨Ψ y, hΨ_maps hy, hΦΨ hy⟩⟩
      have hcov : ∫ x in U, |(fderiv ℝ Φ x).det| * ‖u (Φ x)‖ ^ 2 = ∫ y in V, ‖u y‖ ^ 2 := by
        rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
          (fun x hx ↦ ((hΦ.differentiableOn (by simp)).differentiableAt
            (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
          (hΨΦ.injOn) (fun y ↦ ‖u y‖ ^ 2)]
        rfl
      have hint_V : IntegrableOn (fun y ↦ ‖u y‖ ^ 2) V volume :=
        (schwartz_integrable_norm_sq u).integrableOn
      have hint_U : IntegrableOn (fun x ↦ |(fderiv ℝ Φ x).det| * ‖u (Φ x)‖ ^ 2) U volume := by
        rw [← himg] at hint_V
        exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU.measurableSet
          (fun x hx ↦ ((hΦ.differentiableOn (by simp)).differentiableAt
            (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
          (hΨΦ.injOn) (fun y ↦ ‖u y‖ ^ 2)).mp hint_V
      have hint_lhs : IntegrableOn (fun x ↦ ‖χ x‖ ^ 2 * ‖u (Φ x)‖ ^ 2) U volume := by
        have := (schwartz_integrable_norm_sq
          (pullbackSchwartz hU hΦ χ hχ hχU u)).integrableOn (s := U)
        refine this.congr_fun (fun x hx ↦ ?_) hU.measurableSet
        simp [pullbackSchwartz_apply, Set.indicator_of_mem hx, mul_pow]
      rw [hlhs, hrhs]
      calc ∫ x in U, ‖χ x‖ ^ 2 * ‖u (Φ x)‖ ^ 2
          ≤ ∫ x in U, M * (|(fderiv ℝ Φ x).det| * ‖u (Φ x)‖ ^ 2) := by
            refine setIntegral_mono_on hint_lhs (hint_U.const_mul M) hU.measurableSet fun x hx ↦ ?_
            by_cases hxt : x ∈ tsupport (χ : TauCeti.CoordinateSpace d → ℂ)
            · have hpos := hdet_pos x hx
              have hle := (div_le_iff₀ hpos).mp (hM x hxt)
              calc ‖χ x‖ ^ 2 * ‖u (Φ x)‖ ^ 2
                  ≤ (M * |(fderiv ℝ Φ x).det|) * ‖u (Φ x)‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                _ = M * (|(fderiv ℝ Φ x).det| * ‖u (Φ x)‖ ^ 2) := by ring
            · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxt
              simp only [hχ0, norm_zero, zero_pow two_ne_zero, zero_mul]
              positivity
        _ = M * ∫ y in V, ‖u y‖ ^ 2 := by rw [integral_const_mul, hcov]
        _ ≤ M * ∫ y, ‖u y‖ ^ 2 := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (schwartz_integrable_norm_sq u)
              (.of_forall fun _ ↦ sq_nonneg _)) hM0
    have hsq' : ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2
          (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 ≤
        (Real.sqrt M * ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM0]; exact hsq
    have hcast : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℕ) : ℝ) 2 w‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 w‖ :=
      fun w ↦ congrArg (fun s : ℝ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 w‖) Nat.cast_zero
    rw [hcast, hcast]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  | succ k ih =>
    intro U V hU hV Φ Ψ hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU
    obtain ⟨C0, hC0, hle0⟩ := ih hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU
    have hdχ_cs : ∀ j : Fin d,
        HasCompactSupport ((∂_{EuclideanSpace.single j (1 : ℝ)} χ :
          𝓢(TauCeti.CoordinateSpace d, ℂ)) : TauCeti.CoordinateSpace d → ℂ) :=
      fun j ↦ HasCompactSupport.of_support_subset_isCompact hχ
        ((subset_tsupport _).trans (SchwartzMap.tsupport_lineDerivOp_subset _ χ))
    have hdχ_U : ∀ j : Fin d,
        tsupport ((∂_{EuclideanSpace.single j (1 : ℝ)} χ :
          𝓢(TauCeti.CoordinateSpace d, ℂ)) : TauCeti.CoordinateSpace d → ℂ) ⊆ U :=
      fun j ↦ (SchwartzMap.tsupport_lineDerivOp_subset _ χ).trans hχU
    let χ_jl : Fin d → Fin d → 𝓢(TauCeti.CoordinateSpace d, ℂ) := fun j l ↦
      let f : TauCeti.CoordinateSpace d → ℂ := Set.indicator U fun x ↦
        χ x * ((fderiv ℝ Φ x (EuclideanSpace.single j (1 : ℝ)) l : ℝ) : ℂ)
      have hcs : HasCompactSupport f := by
        refine HasCompactSupport.of_support_subset_isCompact hχ fun x hx ↦ ?_
        by_contra hnot
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hx
        by_cases hxU : x ∈ U
        · simp [f, Set.indicator_of_mem hxU, hχ0]
        · exact Set.indicator_of_notMem hxU _
      have hsm : ContDiff ℝ ∞ f := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ U
        · have hev : f =ᶠ[𝓝 x] fun y ↦
              χ y * ((fderiv ℝ Φ y (EuclideanSpace.single j (1 : ℝ)) l : ℝ) : ℂ) := by
            filter_upwards [hU.mem_nhds hx] with y hy
            exact Set.indicator_of_mem hy _
          have hdΦ : ContDiffAt ℝ ∞
              (fun y ↦ fderiv ℝ Φ y (EuclideanSpace.single j (1 : ℝ)) l) x := by
            let ev : (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) →L[ℝ] ℝ :=
              (EuclideanSpace.proj l).comp
                (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ)))
            exact ev.contDiff.contDiffAt.comp x
              ((hΦ.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx))
          exact (χ.smooth'.contDiffAt.mul
            (Complex.ofRealCLM.contDiff.contDiffAt.comp x hdΦ)).congr_of_eventuallyEq hev
        · have hnot : x ∉ tsupport (χ : TauCeti.CoordinateSpace d → ℂ) := fun h ↦ hx (hχU h)
          have hev : f =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
            by_cases hyU : y ∈ U
            · simp [f, Set.indicator_of_mem hyU, hχ0]
            · exact Set.indicator_of_notMem hyU _
          exact contDiffAt_const.congr_of_eventuallyEq hev
      hcs.toSchwartzMap hsm
    have hχ_jl_coe : ∀ j l : Fin d, (χ_jl j l : TauCeti.CoordinateSpace d → ℂ) =
        Set.indicator U fun x ↦
          χ x * ((fderiv ℝ Φ x (EuclideanSpace.single j (1 : ℝ)) l : ℝ) : ℂ) :=
      fun j l ↦ funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hχ_jl_cs : ∀ j l : Fin d,
        HasCompactSupport (χ_jl j l : TauCeti.CoordinateSpace d → ℂ) := fun j l ↦ by
      rw [hχ_jl_coe j l]
      refine HasCompactSupport.of_support_subset_isCompact hχ fun x hx ↦ ?_
      by_contra hnot
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hx
      by_cases hxU : x ∈ U
      · simp [Set.indicator_of_mem hxU, hχ0]
      · exact Set.indicator_of_notMem hxU _
    have hχ_jl_U : ∀ j l : Fin d,
        tsupport (χ_jl j l : TauCeti.CoordinateSpace d → ℂ) ⊆ U := fun j l ↦ by
      rw [hχ_jl_coe j l]
      refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hχU
      by_contra hnot
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hx
      by_cases hxU : x ∈ U
      · simp [Set.indicator_of_mem hxU, hχ0]
      · exact Set.indicator_of_notMem hxU _
    have hbd_dχ : ∀ j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (pullbackSchwartz hU hΦ (∂_{EuclideanSpace.single j (1 : ℝ)} χ)
            (hdχ_cs j) (hdχ_U j) u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ :=
      fun j ↦ ih hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ _ (hdχ_cs j) (hdχ_U j)
    choose A hA0 hleA using hbd_dχ
    have hbd_jl : ∀ j l : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (pullbackSchwartz hU hΦ (χ_jl j l) (hχ_jl_cs j l) (hχ_jl_U j l) u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ :=
      fun j l ↦ ih hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ _ (hχ_jl_cs j l) (hχ_jl_U j l)
    choose B hB0 hleB using hbd_jl
    have hchain : ∀ (j : Fin d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)),
        ∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz hU hΦ χ hχ hχU u) =
          pullbackSchwartz hU hΦ (∂_{EuclideanSpace.single j (1 : ℝ)} χ) (hdχ_cs j) (hdχ_U j) u +
            ∑ l : Fin d, pullbackSchwartz hU hΦ (χ_jl j l) (hχ_jl_cs j l) (hχ_jl_U j l)
              (∂_{EuclideanSpace.single l (1 : ℝ)} u) := by
      intro j u
      ext x
      rw [add_apply, sum_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      by_cases hx : x ∈ U
      · have hev : (pullbackSchwartz hU hΦ χ hχ hχU u : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x]
            (χ : TauCeti.CoordinateSpace d → ℂ) * (fun y ↦ u (Φ y)) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          rw [pullbackSchwartz_apply, Set.indicator_of_mem hy, Pi.mul_apply]
        rw [hev.fderiv_eq]
        have hΦd : DifferentiableAt ℝ Φ x :=
          (hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
        have hcomp : HasFDerivAt (fun y ↦ u (Φ y)) ((fderiv ℝ u (Φ x)).comp (fderiv ℝ Φ x)) x :=
          u.differentiableAt.hasFDerivAt.comp x hΦd.hasFDerivAt
        have hprod := (χ.differentiableAt.hasFDerivAt.mul hcomp).fderiv
        rw [hprod]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul, pullbackSchwartz_apply, Set.indicator_of_mem hx,
          SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [add_comm]
        congr 1
        · rw [mul_comm]
        · have hexp : fderiv ℝ Φ x (EuclideanSpace.single j (1 : ℝ)) =
              ∑ l : Fin d, (fderiv ℝ Φ x (EuclideanSpace.single j (1 : ℝ)) l) •
                EuclideanSpace.single l (1 : ℝ) := by
            ext m
            simp [Pi.single_apply]
          rw [hexp, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, Complex.real_smul, congrFun (hχ_jl_coe j l) x, Set.indicator_of_mem hx,
            mul_assoc]
      · have hnot : x ∉ tsupport (χ : TauCeti.CoordinateSpace d → ℂ) := fun h ↦ hx (hχU h)
        have hev : (pullbackSchwartz hU hΦ χ hχ hχU u : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x]
            fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [pullbackSchwartz_apply]
          by_cases hyU : y ∈ U
          · simp [Set.indicator_of_mem hyU, hχ0]
          · exact Set.indicator_of_notMem hyU _
        rw [hev.fderiv_eq, fderiv_const_apply]
        simp [pullbackSchwartz_apply, Set.indicator_of_notMem hx]
    refine ⟨Real.sqrt (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
        ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2)),
      Real.sqrt_nonneg _, fun u ↦ ?_⟩
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2
          (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 ≤
        (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
          ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2)) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2 u‖ ^ 2 := by
      have hu_norm := norm_toBessel_add_one_sq (k : ℝ) u
      have hu_k_le : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
        rw [hu_norm]
        have : 0 ≤ ((2 * π) ^ 2)⁻¹ * ∑ l : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ ^ 2 := by positivity
        linarith
      have hu_l_le : ∀ l : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ ^ 2 ≤
            (2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 :=
        fun l ↦ by
          have := norm_toBessel_coordDeriv_le ((k : ℝ) + 1) l u
          rw [add_sub_cancel_right] at this
          have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ ^ 2 ≤
              (2 * π * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
          rwa [mul_pow] at h1
      have hterm : ∀ j : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz hU hΦ χ hχ hχU u))‖ ^ 2 ≤
            ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := fun j ↦ by
        rw [hchain j u, map_add, map_sum]
        have htri : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (pullbackSchwartz hU hΦ (∂_{EuclideanSpace.single j (1 : ℝ)} χ)
                (hdχ_cs j) (hdχ_U j) u) +
            ∑ l : Fin d, SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (pullbackSchwartz hU hΦ (χ_jl j l) (hχ_jl_cs j l) (hχ_jl_U j l)
                (∂_{EuclideanSpace.single l (1 : ℝ)} u))‖ ≤
            A j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ +
              ∑ l : Fin d, B j l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ := by
          refine (norm_add_le _ _).trans (add_le_add (hleA j u) ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hleB j l _)
        let f : Option (Fin d) → ℝ
          | none => A j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖
          | some l => B j l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖
        have hsum_eq : ∑ o : Option (Fin d), f o =
            A j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ +
              ∑ l : Fin d, B j l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ := by
          simp [Fintype.sum_option, f]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin d))))
          (f := f)
        have hcard : ((Finset.univ : Finset (Option (Fin d))).card : ℝ) = (d : ℝ) + 1 := by
          simp [Fintype.card_option]
        rw [hsum_eq, hcard] at hcs
        have hsq_sum : ∑ o : Option (Fin d), (f o) ^ 2 ≤
            (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
          simp only [Fintype.sum_option, f, mul_pow]
          have h1 : A j ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 ≤
              A j ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hu_k_le (sq_nonneg _)
          have h2 : ∑ l : Fin d, B j l ^ 2 *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖ ^ 2 ≤
              (2 * π) ^ 2 * (∑ l : Fin d, B j l ^ 2) *
                ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
            calc _ ≤ ∑ l : Fin d, B j l ^ 2 *
                  ((2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2) :=
                  Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hu_l_le l) (sq_nonneg _)
              _ = _ := by rw [← Finset.sum_mul]; ring
          linarith
        calc _ ≤ (A j * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ +
              ∑ l : Fin d, B j l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{EuclideanSpace.single l (1 : ℝ)} u)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ ((d : ℝ) + 1) * ∑ o : Option (Fin d), (f o) ^ 2 := hcs
          _ ≤ ((d : ℝ) + 1) * ((A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2) *
                ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_sum (by positivity)
          _ = _ := by ring
      rw [Nat.cast_succ, norm_toBessel_add_one_sq (k : ℝ)]
      have hbase : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 ≤
          C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle0 u) 2
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hu_k_le (sq_nonneg _))
      have hsum_le : ∑ j : Fin d,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} (pullbackSchwartz hU hΦ χ hχ hχU u))‖ ^ 2 ≤
          (∑ j : Fin d, ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2)) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ hterm j
      calc _ ≤ C0 ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2 +
            ((2 * π) ^ 2)⁻¹ * ((∑ j : Fin d, ((d : ℝ) + 1) *
              (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2)) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖ ^ 2) := by
            gcongr
        _ = _ := by ring
    have hnonneg : 0 ≤ C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
        ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2) := by
      have : ∀ j : Fin d, 0 ≤ ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2) :=
        fun j ↦ mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ this j))
    have hsq' : ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2
          (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ^ 2 ≤
        (Real.sqrt (C0 ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
          ((d : ℝ) + 1) * (A j ^ 2 + (2 * π) ^ 2 * ∑ l : Fin d, B j l ^ 2)) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 1 : ℕ) : ℝ) 2 u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]; exact hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

private lemma exists_norm_pullback_int_le (k : ℤ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hcast]
    exact exists_norm_pullback_nat_le n hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU
  · have hdetΨ_ne : ∀ y ∈ V, (fderiv ℝ Ψ y).det ≠ 0 := fun y hy ↦ by
      have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
        ((hΨ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hy)).hasFDerivAt
      have h2 : HasFDerivAt Φ (fderiv ℝ Φ (Ψ y)) (Ψ y) :=
        ((hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΨ_maps hy))).hasFDerivAt
      have hcomp : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y)) y := h2.comp y h1
      have hid : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ hΦΨ hz)
      have heq := hcomp.unique hid
      have hmul : (fderiv ℝ Φ (Ψ y)).det * (fderiv ℝ Ψ y).det = 1 := by
        have := congrArg ContinuousLinearMap.det heq
        simpa [ContinuousLinearMap.det] using this
      exact right_ne_zero_of_mul_eq_one hmul
    have himg_comp : IsCompact (Φ '' tsupport (χ : TauCeti.CoordinateSpace d → ℂ)) :=
      hχ.image_of_continuousOn (hΦ.continuousOn.mono hχU)
    have himg_sub : Φ '' tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ V := by
      rintro y ⟨x, hx, rfl⟩; exact hΦ_maps (hχU hx)
    let f_adj : TauCeti.CoordinateSpace d → ℂ := Set.indicator V fun y ↦
      ((|(fderiv ℝ Ψ y).det| : ℝ) : ℂ) * χ (Ψ y)
    have hf_adj_supp :
        Function.support f_adj ⊆ Φ '' tsupport (χ : TauCeti.CoordinateSpace d → ℂ) := by
      intro y hy
      by_cases hyV : y ∈ V
      · simp only [Function.mem_support, f_adj, Set.indicator_of_mem hyV] at hy
        have hχne : χ (Ψ y) ≠ 0 := right_ne_zero_of_mul hy
        exact ⟨Ψ y, subset_tsupport _ hχne, hΦΨ hyV⟩
      · simp only [Function.mem_support, f_adj, Set.indicator_of_notMem hyV, ne_eq,
          not_true_eq_false] at hy
    have hf_adj_cs : HasCompactSupport f_adj :=
      HasCompactSupport.of_support_subset_isCompact himg_comp hf_adj_supp
    have hf_adj_sm : ContDiff ℝ ∞ f_adj := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ V
      · have hev : f_adj =ᶠ[𝓝 y] fun z ↦ ((|(fderiv ℝ Ψ z).det| : ℝ) : ℂ) * χ (Ψ z) := by
          filter_upwards [hV.mem_nhds hy] with z hz
          exact Set.indicator_of_mem hz _
        have hdet_sm : ContDiffAt ℝ ∞ (abs ∘ fun z ↦ (fderiv ℝ Ψ z).det) y :=
          (contDiffAt_abs_of_ne_zero (hdetΨ_ne y hy)).comp y
            (contDiff_clm_det.contDiffAt.comp y
              ((hΨ.fderiv_of_isOpen hV (m := ∞) (by simp)).contDiffAt (hV.mem_nhds hy)))
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hdet_sm).mul
          (χ.smooth'.contDiffAt.comp y
            (hΨ.contDiffAt (hV.mem_nhds hy)))).congr_of_eventuallyEq hev
      · have hnot : y ∉ Φ '' tsupport (χ : TauCeti.CoordinateSpace d → ℂ) :=
          fun h ↦ hy (himg_sub h)
        have hev : f_adj =ᶠ[𝓝 y] 0 := by
          filter_upwards [himg_comp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
          by_contra hne
          exact hz (hf_adj_supp hne)
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let χ_adj : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hf_adj_cs.toSchwartzMap hf_adj_sm
    have hχ_adj_cs : HasCompactSupport (χ_adj : TauCeti.CoordinateSpace d → ℂ) := by
      have : (χ_adj : TauCeti.CoordinateSpace d → ℂ) = f_adj :=
        funext (HasCompactSupport.toSchwartzMap_toFun _ _)
      rw [this]; exact hf_adj_cs
    have hχ_adj_V : tsupport (χ_adj : TauCeti.CoordinateSpace d → ℂ) ⊆ V := by
      have : (χ_adj : TauCeti.CoordinateSpace d → ℂ) = f_adj :=
        funext (HasCompactSupport.toSchwartzMap_toFun _ _)
      rw [this]
      exact (closure_minimal hf_adj_supp himg_comp.isClosed).trans himg_sub
    obtain ⟨C, hC0, hle⟩ :=
      exists_norm_pullback_nat_le n hV hU hΨ hΦ hΨ_maps hΦ_maps hΦΨ hΨΦ χ_adj hχ_adj_cs hχ_adj_V
    let M : H^{(n : ℝ)}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ]
        H^{(n : ℝ)}(TauCeti.CoordinateSpace d, ℂ) :=
      LinearMap.extendOfNorm
        ((SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2).toLinearMap.comp
          (pullbackSchwartzLM hV hΨ χ_adj hχ_adj_cs hχ_adj_V))
        (SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2).toLinearMap
    have hM_norm : ‖M‖ ≤ C := LinearMap.opNorm_extendOfNorm_le
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (n : ℝ) ENNReal.ofNat_ne_top)
      hC0 hle
    have hM_eq : ∀ φ : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        M (SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2 φ) =
          SchwartzMap.toBesselPotentialSpaceCLM (n : ℝ) 2
            (pullbackSchwartz hV hΨ χ_adj hχ_adj_cs hχ_adj_V φ) :=
      fun φ ↦ LinearMap.extendOfNorm_eq
        (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (n : ℝ) ENNReal.ofNat_ne_top)
        ⟨C, hle⟩ φ
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have hcast : ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) := by simp
    rw [hcast]
    have hdual : scalarDualEquiv (n : ℝ)
        (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 (pullbackSchwartz hU hΦ χ hχ hχU u)) =
        (scalarDualEquiv (n : ℝ)
          (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)).comp M := by
      refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hM_eq, scalarDualEquiv_toBesselPotentialSpaceCLM,
        scalarDualEquiv_toBesselPotentialSpaceCLM]
      have himg : Ψ '' V = U := by
        ext x
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hΨ_maps hy, fun hx ↦ ⟨Φ x, hΦ_maps hx, hΨΦ hx⟩⟩
      have hlhs : ∫ x, φ x * (pullbackSchwartz hU hΦ χ hχ hχU u) x =
          ∫ x in U, φ x * (χ x * u (Φ x)) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx ↦ by
          simp [pullbackSchwartz_apply, Set.indicator_of_notMem hx])]
        refine setIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
        rw [pullbackSchwartz_apply, Set.indicator_of_mem hx]
      have hrhs : ∫ y, (pullbackSchwartz hV hΨ χ_adj hχ_adj_cs hχ_adj_V φ) y * u y =
          ∫ y in V, (χ_adj y * φ (Ψ y)) * u y := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun y hy ↦ by
          simp [pullbackSchwartz_apply, Set.indicator_of_notMem hy])]
        refine setIntegral_congr_fun hV.measurableSet fun y hy ↦ ?_
        rw [pullbackSchwartz_apply, Set.indicator_of_mem hy]
      rw [hlhs, hrhs, ← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet
        (fun y hy ↦ ((hΨ.differentiableOn (by simp)).differentiableAt
          (hV.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt)
        (hΦΨ.injOn)]
      refine setIntegral_congr_fun hV.measurableSet fun y hy ↦ ?_
      rw [hΦΨ hy, Complex.real_smul]
      change ((|(fderiv ℝ Ψ y).det| : ℝ) : ℂ) * (φ (Ψ y) * (χ (Ψ y) * u y)) =
        (Set.indicator V (fun z ↦ ((|(fderiv ℝ Ψ z).det| : ℝ) : ℂ) * χ (Ψ z)) y * φ (Ψ y)) * u y
      rw [Set.indicator_of_mem hy]
      ring
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2
            (pullbackSchwartz hU hΦ χ hχ hχU u)‖
        = ‖scalarDualEquiv (n : ℝ) (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2
            (pullbackSchwartz hU hΦ χ hχ hχU u))‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ = ‖(scalarDualEquiv (n : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)).comp M‖ := by rw [hdual]
      _ ≤ ‖scalarDualEquiv (n : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u)‖ * ‖M‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u‖ * C := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_left hM_norm (norm_nonneg _)
      _ = C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(n : ℝ)) 2 u‖ := mul_comm _ _

/-- Boundedness of the compactly supported local diffeomorphism pullback
$u \mapsto \chi \cdot (u \circ \Phi)$ on $H^s(\mathbb{R}^d, \mathbb{C})$ for every
real order $s \in \mathbb{R}$. -/
lemma exists_norm_pullback_le (s : ℝ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (pullbackSchwartz hU hΦ χ hχ hχU u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
  exists_norm_schwartzLM_toBessel_le (pullbackSchwartzLM hU hΦ χ hχ hχU)
    (fun k ↦ exists_norm_pullback_int_le k hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU) s

/-- Continuous linear extension of the compactly supported local diffeomorphism pullback
$u \mapsto \chi \cdot (u \circ \Phi)$ to $H^s(\mathbb{R}^d, \mathbb{C})$ for any $s \in \mathbb{R}$.
-/
def compLocalDiffeoCLM (s : ℝ)
    {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U) :
    H^{s}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
  LinearMap.extendOfNorm
    ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap.comp
      (pullbackSchwartzLM hU hΦ χ hχ hχU))
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

lemma compLocalDiffeoCLM_toBessel (s : ℝ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχU : tsupport (χ : TauCeti.CoordinateSpace d → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    compLocalDiffeoCLM s hU hΦ χ hχ hχU (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (pullbackSchwartz hU hΦ χ hχ hχU u) :=
  let ⟨C, _, hle⟩ := exists_norm_pullback_le s hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ χ hχ hχU
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) ⟨C, hle⟩ u

end LocalDiffeomorphism

end Microlocal
