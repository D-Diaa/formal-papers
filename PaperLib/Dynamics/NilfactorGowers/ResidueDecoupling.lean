module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Standard Band-Limited Schwartz Kernel and Residue-Class Decoupling

This module constructs:
1. A standard band-limited 1D Schwartz bump `stdBump1D` equal to `1` on `[-1/4, 1/4]` and
   supported in `(-1/2, 1/2)`, together with its inverse Fourier kernel `stdKernel1D`, the
   tensor-product kernel `stdKernel`, $L^1$ and uniform $\mathbb{Z}^d$-lattice sum bounds, and
   the reproducing identity `contFourierInv_reproduce`.
2. **Residue-class decoupling** (`discMult_periodize_residue`): for $Q \ge 1$ and a bounded
   measurable symbol $m$ supported in $[-1/(4Q), 1/(4Q)]^d$, the $Q^{-1}$-periodized discrete
   multiplier acts independently on each residue class modulo $Q$ as the dilated multiplier
   $\zeta \mapsto m(\zeta / Q)$.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap

namespace MeasureTheory.IonescuWainger

/-! ### Section 1: Standard Band-Limited Schwartz Bump and Reproducing Kernel -/

section StandardKernel

private noncomputable def rawBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def stdBump1DSchwartz : 𝓢(ℝ, ℂ) :=
  (rawBump1D.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp rawBump1D.contDiff)

/-- Smooth compactly supported 1D bump equal to `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`.
-/
public noncomputable def stdBump1D (t : ℝ) : ℂ := stdBump1DSchwartz t

public theorem stdBump1D_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : stdBump1D t = 1 := by
  change ((rawBump1D t : ℝ) : ℂ) = 1
  have hmem : t ∈ Metric.closedBall (0 : ℝ) rawBump1D.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, rawBump1D] using ht
  rw [rawBump1D.one_of_mem_closedBall hmem, Complex.ofReal_one]

public theorem stdBump1D_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : stdBump1D t = 0 := by
  change ((rawBump1D t : ℝ) : ℂ) = 0
  have hnot : t ∉ Function.support rawBump1D := by
    rw [rawBump1D.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬(|t| < 1 / 2)
    linarith
  rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]

public theorem norm_stdBump1D_le_one (t : ℝ) : ‖stdBump1D t‖ ≤ 1 := by
  change ‖((rawBump1D t : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg rawBump1D.nonneg]
  exact rawBump1D.le_one

@[simp]
public theorem stdBump1D_zero : stdBump1D 0 = 1 :=
  stdBump1D_eq_one (by norm_num)

public theorem continuous_stdBump1D : Continuous stdBump1D :=
  stdBump1DSchwartz.continuous

private noncomputable def stdKernel1DSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ stdBump1DSchwartz

/-- Inverse Fourier transform of `stdBump1D`, a 1D Schwartz kernel. -/
public noncomputable def stdKernel1D (x : ℝ) : ℂ := stdKernel1DSchwartz x

/-- Tensor-product $d$-dimensional band-limited Schwartz kernel. -/
public noncomputable def stdKernel (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, stdKernel1D (x i)

public theorem stdKernel_apply (d : ℕ) (x : Fin d → ℝ) :
    stdKernel d x = ∏ i : Fin d, stdKernel1D (x i) := by rfl

public theorem continuous_stdKernel1D : Continuous stdKernel1D :=
  stdKernel1DSchwartz.continuous

public theorem continuous_stdKernel (d : ℕ) : Continuous (stdKernel d) := by
  unfold stdKernel
  have := continuous_stdKernel1D
  fun_prop

public theorem integrable_stdKernel1D : Integrable stdKernel1D volume :=
  stdKernel1DSchwartz.integrable

public theorem integrable_stdKernel (d : ℕ) : Integrable (stdKernel d) volume := by
  unfold stdKernel
  rw [volume_pi]
  exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ stdKernel1D t)
    (fun _ ↦ integrable_stdKernel1D)

private lemma fourier_stdKernel1D (ξ : ℝ) :
    ∫ x : ℝ, stdKernel1D x * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      stdBump1D ξ := by
  have hinv_s : (𝓕 stdKernel1DSchwartz : 𝓢(ℝ, ℂ)) = stdBump1DSchwartz :=
    FourierTransform.fourier_fourierInv_eq stdBump1DSchwartz
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ξ) hinv_s
  change (𝓕 (stdKernel1DSchwartz : ℝ → ℂ)) ξ = stdBump1D ξ at hinv
  rw [Real.fourier_eq] at hinv
  convert hinv using 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [stdKernel1D, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

@[simp]
public theorem contFourier_stdKernel {d : ℕ} (ξ : Fin d → ℝ) :
    contFourier (stdKernel d) ξ = ∏ i : Fin d, stdBump1D (ξ i) := by
  change ∫ x : Fin d → ℝ, (∏ i : Fin d, stdKernel1D (x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∏ i : Fin d, stdBump1D (ξ i)
  have hprod : (fun x : Fin d → ℝ ↦ (∏ i : Fin d, stdKernel1D (x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ ∏ i : Fin d,
        stdKernel1D (x i) * Complex.exp (-2 * Real.pi * Complex.I * (x i : ℂ) * (ξ i : ℂ)) := by
    ext x
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2; ring
  rw [hprod]
  have hvol := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : ℝ) ↦
      stdKernel1D t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ i : ℂ)))
  rw [hvol]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_stdKernel1D (ξ i)

public theorem contFourier_stdKernel_eq_one {d : ℕ} {ξ : Fin d → ℝ}
    (hξ : ξ ∈ symmCube d (1 / 4)) :
    contFourier (stdKernel d) ξ = 1 := by
  rw [contFourier_stdKernel]
  refine Finset.prod_eq_one fun i _ ↦ stdBump1D_eq_one ?_
  have hi := hξ i (Set.mem_univ i)
  exact abs_le.mpr hi

private lemma exists_stdKernel1D_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, (1 + |y|) ^ 2 * ‖stdKernel1D y‖ ≤ K := by
  refine ⟨max (SchwartzMap.seminorm ℝ 2 0 stdKernel1DSchwartz +
      2 * SchwartzMap.seminorm ℝ 1 0 stdKernel1DSchwartz +
      SchwartzMap.seminorm ℝ 0 0 stdKernel1DSchwartz) 0, le_max_right _ _, fun y ↦ ?_⟩
  have h0 := SchwartzMap.le_seminorm ℝ 0 0 stdKernel1DSchwartz y
  have h1 := SchwartzMap.le_seminorm ℝ 1 0 stdKernel1DSchwartz y
  have h2 := SchwartzMap.le_seminorm ℝ 2 0 stdKernel1DSchwartz y
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, pow_one, Real.norm_eq_abs] at h0 h1 h2
  have hexp : (1 + |y|) ^ 2 * ‖stdKernel1D y‖ =
      |y| ^ 2 * ‖stdKernel1D y‖ + 2 * (|y| * ‖stdKernel1D y‖) + ‖stdKernel1D y‖ := by ring
  rw [hexp]
  refine (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by norm_num))) h0).trans
    (le_max_left _ _)

private lemma summable_inv_one_add_abs_sq :
    Summable fun m : ℤ ↦ (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2 := by
  have hsumm_nat : Summable fun k : ℕ ↦ (1 : ℝ) / (1 + (k : ℝ)) ^ 2 := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1).mpr h).congr fun k ↦ by push_cast; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hsumm_nat.congr fun k ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
    hsumm_nat.congr fun k ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]⟩

public theorem exists_stdKernel1D_tsum_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D (u - (n : ℝ))‖ₑ ≤ ENNReal.ofReal C) ∧
      (∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D ((n : ℝ) - u)‖ₑ ≤ ENNReal.ofReal C) := by
  obtain ⟨K, hK0, hK⟩ := exists_stdKernel1D_decay
  have hsumm_int := summable_inv_one_add_abs_sq
  let C : ℝ := 4 * K * ∑' m : ℤ, (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) hK0) (tsum_nonneg fun _ ↦ by positivity)
  have haux : ∀ (s : ℝ) (u : ℝ), |s| = 1 →
      ∑' n : ℤ, ‖stdKernel1D (s * (u - (n : ℝ)))‖ₑ ≤ ENNReal.ofReal C := fun s u hs ↦ by
    let q : ℤ := ⌊u⌋
    let v : ℝ := u - (q : ℝ)
    have hv0 : 0 ≤ v := Int.fract_nonneg u
    have hv1 : v < 1 := Int.fract_lt_one u
    have hv_abs : |v| ≤ 1 := by rw [abs_of_nonneg hv0]; linarith
    have hshift : (∑' n : ℤ, ‖stdKernel1D (s * (u - (n : ℝ)))‖ₑ) =
        ∑' m : ℤ, ‖stdKernel1D (s * (v - (m : ℝ)))‖ₑ := by
      rw [← (Equiv.addRight q).tsum_eq]
      refine tsum_congr fun m ↦ ?_
      have harg : u - ((m + q : ℤ) : ℝ) = v - (m : ℝ) := by push_cast [v]; ring
      change ‖stdKernel1D (s * (u - ((m + q : ℤ) : ℝ)))‖ₑ = _
      rw [harg]
    rw [hshift]
    have hle : ∀ m : ℤ,
        ‖stdKernel1D (s * (v - (m : ℝ)))‖ ≤ 4 * K * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := fun m ↦ by
      have habs : |s * (v - (m : ℝ))| = |v - (m : ℝ)| := by rw [abs_mul, hs, one_mul]
      have hpeetre : 1 + |(m : ℝ)| ≤ 2 * (1 + |s * (v - (m : ℝ))|) := by
        rw [habs]
        have htri : |(m : ℝ)| ≤ |v - (m : ℝ)| + |v| := by
          have := abs_sub_le (m : ℝ) v 0
          rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
        linarith [abs_nonneg (v - (m : ℝ))]
      have hpos : 0 < (1 + |(m : ℝ)|) ^ 2 := by positivity
      rw [mul_one_div, le_div_iff₀ hpos]
      have hsq : (1 + |(m : ℝ)|) ^ 2 ≤ 4 * (1 + |s * (v - (m : ℝ))|) ^ 2 := by
        nlinarith [abs_nonneg (m : ℝ), abs_nonneg (s * (v - (m : ℝ)))]
      calc ‖stdKernel1D (s * (v - (m : ℝ)))‖ * (1 + |(m : ℝ)|) ^ 2
          ≤ ‖stdKernel1D (s * (v - (m : ℝ)))‖ * (4 * (1 + |s * (v - (m : ℝ))|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = 4 * ((1 + |s * (v - (m : ℝ))|) ^ 2 * ‖stdKernel1D (s * (v - (m : ℝ)))‖) := by ring
        _ ≤ 4 * K := mul_le_mul_of_nonneg_left (hK _) (by norm_num)
    have hsumm : Summable fun m : ℤ ↦ ‖stdKernel1D (s * (v - (m : ℝ)))‖ :=
      (hsumm_int.mul_left (4 * K)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    have hEq : ∑' m : ℤ, ‖stdKernel1D (s * (v - (m : ℝ)))‖ₑ =
        ENNReal.ofReal (∑' m : ℤ, ‖stdKernel1D (s * (v - (m : ℝ)))‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
      exact tsum_congr fun m ↦ (ofReal_norm _).symm
    rw [hEq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑' m : ℤ, ‖stdKernel1D (s * (v - (m : ℝ)))‖
        ≤ ∑' m : ℤ, 4 * K * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) :=
          hsumm.tsum_le_tsum hle (hsumm_int.mul_left (4 * K))
      _ = C := tsum_mul_left
  refine ⟨C, hC0, fun u ↦ ?_, fun u ↦ ?_⟩
  · simpa using haux 1 u (by norm_num)
  · have h := haux (-1) u (by norm_num)
    simpa [neg_sub] using h

/-- $L^1(\mathbb{R})$ norm of the 1D band-limited Schwartz kernel `stdKernel1D`. -/
public noncomputable def stdKernel1DL1 : ℝ := ∫ x : ℝ, ‖stdKernel1D x‖

public theorem stdKernel1DL1_nonneg : 0 ≤ stdKernel1DL1 :=
  integral_nonneg fun _ ↦ norm_nonneg _

private lemma enorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact Finset.prod_congr rfl fun i _ ↦ ofReal_norm (f i)

public theorem lintegral_enorm_stdKernel {d : ℕ} (b : Fin d → ℝ) :
    ∫⁻ u : Fin d → ℝ, ‖stdKernel d (b - u)‖ₑ = ENNReal.ofReal (stdKernel1DL1 ^ d) := by
  have htrans : ∫⁻ u : Fin d → ℝ, ‖stdKernel d (b - u)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖stdKernel d y‖ₑ :=
    MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel d y‖ₑ) b
  rw [htrans, ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (integrable_stdKernel d)]
  have hnorm : (fun y : Fin d → ℝ ↦ ‖stdKernel d y‖) =
      fun y ↦ ∏ i : Fin d, ‖stdKernel1D (y i)‖ := by
    ext y; simp [stdKernel, norm_prod]
  rw [hnorm, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin d) (t : ℝ) ↦ ‖stdKernel1D t‖)]
  simp [stdKernel1DL1]

public theorem lintegral_enorm_stdKernel_sub_right {d : ℕ} (a : Fin d → ℝ) :
    ∫⁻ x : Fin d → ℝ, ‖stdKernel d (fun i ↦ x i - a i)‖ₑ = ENNReal.ofReal (stdKernel1DL1 ^ d) := by
  have htrans : ∫⁻ x : Fin d → ℝ, ‖stdKernel d (fun i ↦ x i - a i)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖stdKernel d y‖ₑ :=
    MeasureTheory.lintegral_sub_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel d y‖ₑ) a
  rw [htrans]
  have h0 := lintegral_enorm_stdKernel (d := d) 0
  have hneg : ∫⁻ u : Fin d → ℝ, ‖stdKernel d (0 - u)‖ₑ = ∫⁻ y : Fin d → ℝ, ‖stdKernel d y‖ₑ :=
    MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel d y‖ₑ) 0
  rw [← hneg, h0]

private lemma tsum_prod_fin {d : ℕ} (g : Fin d → ℤ → ℝ≥0∞) :
    (∑' n : Fin d → ℤ, ∏ i : Fin d, g i (n i)) = ∏ i : Fin d, ∑' k : ℤ, g i k := by
  induction d with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ d ih =>
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
    rw [← e.tsum_eq, tsum_prod']
    have hsplit : ∀ (k : ℤ) (m : Fin d → ℤ),
        ∏ i : Fin (d + 1), g i (e (k, m) i) = g 0 k * ∏ i : Fin d, g i.succ (m i) := fun k m ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hsplit, ENNReal.tsum_mul_left, ih (fun i ↦ g i.succ), ENNReal.tsum_mul_right,
      Fin.prod_univ_succ]

public theorem tsum_enorm_stdKernel_le {d : ℕ} {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D (u - (n : ℝ))‖ₑ ≤ ENNReal.ofReal C₂) (u : Fin d → ℝ) :
    ∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ u i - (n i : ℝ))‖ₑ ≤ ENNReal.ofReal (C₂ ^ d) := by
  have hprod : (fun n : Fin d → ℤ ↦ ‖stdKernel d (fun i ↦ u i - (n i : ℝ))‖ₑ) =
      fun n ↦ ∏ i : Fin d, ‖stdKernel1D (u i - (n i : ℝ))‖ₑ := by
    ext n; exact enorm_finset_prod Finset.univ fun i ↦ stdKernel1D (u i - (n i : ℝ))
  rw [hprod, tsum_prod_fin (fun i k ↦ ‖stdKernel1D (u i - (k : ℝ))‖ₑ), ENNReal.ofReal_pow hC₂0]
  calc ∏ i : Fin d, ∑' k : ℤ, ‖stdKernel1D (u i - (k : ℝ))‖ₑ
      ≤ ∏ _ : Fin d, ENNReal.ofReal C₂ :=
        Finset.prod_le_prod fun i _ ↦ hC₂ (u i)
    _ = ENNReal.ofReal C₂ ^ d := by simp

public theorem tsum_enorm_stdKernel_sub_le {d : ℕ} {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D ((n : ℝ) - u)‖ₑ ≤ ENNReal.ofReal C₂) (u : Fin d → ℝ) :
    ∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ (n i : ℝ) - u i)‖ₑ ≤ ENNReal.ofReal (C₂ ^ d) := by
  have hprod : (fun n : Fin d → ℤ ↦ ‖stdKernel d (fun i ↦ (n i : ℝ) - u i)‖ₑ) =
      fun n ↦ ∏ i : Fin d, ‖stdKernel1D ((n i : ℝ) - u i)‖ₑ := by
    ext n; exact enorm_finset_prod Finset.univ fun i ↦ stdKernel1D ((n i : ℝ) - u i)
  rw [hprod, tsum_prod_fin (fun i k ↦ ‖stdKernel1D ((k : ℝ) - u i)‖ₑ), ENNReal.ofReal_pow hC₂0]
  calc ∏ i : Fin d, ∑' k : ℤ, ‖stdKernel1D ((k : ℝ) - u i)‖ₑ
      ≤ ∏ _ : Fin d, ENNReal.ofReal C₂ :=
        Finset.prod_le_prod fun i _ ↦ hC₂ (u i)
    _ = ENNReal.ofReal C₂ ^ d := by simp

private lemma norm_exp_phase_local {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]
    have hmul : (c : ℂ) * Complex.I * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
        ((c * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Reproducing identity for functions whose Fourier support lies in `[-1/4, 1/4]^d`. -/
public theorem contFourierInv_reproduce {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh : Integrable h volume) (hsupp : ∀ ξ, ξ ∉ symmCube d (1 / 4) → h ξ = 0)
    (x : Fin d → ℝ) :
    contFourierInv h x = ∫ y : Fin d → ℝ, contFourierInv h (x - y) * stdKernel d y := by
  have hprod_int : Integrable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
      h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) *
        stdKernel d y) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
        h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) *
          stdKernel d y) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ h p.2)
          (volume.prod volume) := hh.aestronglyMeasurable.comp_snd
      have h2 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((x - p.1) i : ℂ) * (p.2 i : ℂ)) := by
        fun_prop
      have h3 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ stdKernel d p.1)
          (volume.prod volume) := (integrable_stdKernel d).aestronglyMeasurable.comp_fst
      exact (h1.mul h2.aestronglyMeasurable).mul h3
    have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ‖stdKernel d p.1‖ * ‖h p.2‖)
        (volume.prod volume) := (integrable_stdKernel d).norm.mul_prod hh.norm
    refine hdom.mono' hmeas (ae_of_all _ fun ⟨y, ξ⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_local (2 * Real.pi) (x - y) ξ
    rw [norm_mul, norm_mul, hn, mul_one, mul_comm]
  have hfub := MeasureTheory.integral_integral_swap hprod_int
  have hL : (∫ y : Fin d → ℝ, contFourierInv h (x - y) * stdKernel d y) =
      ∫ y : Fin d → ℝ, ∫ ξ : Fin d → ℝ,
        h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) *
          stdKernel d y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change (∫ ξ : Fin d → ℝ, h ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))) *
        stdKernel d y = _
    rw [← integral_mul_const]
  rw [hL, hfub]
  change ∫ ξ : Fin d → ℝ, h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = _
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hinner : (fun y : Fin d → ℝ ↦
      h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) *
        stdKernel d y) =
      fun y ↦ (h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) *
        (stdKernel d y * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) := by
    ext y
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hexp]; ring
  dsimp only
  rw [hinner, integral_const_mul]
  change _ = (h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) *
      contFourier (stdKernel d) ξ
  by_cases hmem : ξ ∈ symmCube d (1 / 4)
  · rw [contFourier_stdKernel_eq_one hmem, mul_one]
  · rw [hsupp ξ hmem]; simp

end StandardKernel

/-! ### Section 2: Residue-Class Decoupling for $Q^{-1}$-Periodized Multipliers -/

section ResidueDecoupling

private lemma setIntegral_periodic_shift {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hper : ∀ (ξ : Fin d → ℝ) (k : Fin d → ℤ), g (fun i ↦ ξ i + (k i : ℝ)) = g ξ)
    (a : Fin d → ℝ) :
    ∫ ξ in unitCube d, g ξ =
      ∫ ξ in Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (a i) (a i + 1)), g ξ := by
  let S₀ : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i)
    ((0 : Fin d → ℝ) i + 1)}
  let Sa : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}
  let G : UnitAddTorus (Fin d) → ℂ := fun z ↦ g (fun i ↦ Quotient.out (z i))
  have hG_coe : ∀ x : Fin d → ℝ, G (fun i ↦ (x i : UnitAddCircle)) = g x := fun x ↦ by
    have hcoord : ∀ i : Fin d, ∃ ki : ℤ, Quotient.out (x i : UnitAddCircle) = x i + (ki : ℝ) :=
      fun i ↦ by
        have hi : ((Quotient.out (x i : UnitAddCircle) : ℝ) : UnitAddCircle) =
            (x i : UnitAddCircle) := Quotient.out_eq (x i : UnitAddCircle)
        rw [QuotientAddGroup.eq_iff_sub_mem] at hi
        obtain ⟨ki, hki⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
        refine ⟨ki, ?_⟩
        simp only [zsmul_eq_mul, mul_one] at hki
        linarith
    choose k hk using hcoord
    change g (fun i ↦ Quotient.out (x i : UnitAddCircle)) = g x
    rw [show (fun i ↦ Quotient.out (x i : UnitAddCircle)) = fun i ↦ x i + (k i : ℝ) from
      funext hk, hper x k]
  have h0 := UnitAddTorus.integral_preimage G (0 : Fin d → ℝ)
  have ha := UnitAddTorus.integral_preimage G a
  simp only [hG_coe] at h0 ha
  have hS0_eq : ∫ ξ in S₀, g ξ = ∫ ξ in Sa, g ξ := h0.symm.trans ha
  have hae0 : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] S₀ := by
    have h1 : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
      change (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) =ᵐ[volume]
        Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1)
      rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
    have hS0 : S₀ = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
      ext x; simp [S₀, Set.mem_pi]
    have h2 : S₀ =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
      rw [hS0, volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
    exact h1.trans h2.symm
  have haea : (Set.pi Set.univ fun i : Fin d ↦ Set.Ico (a i) (a i + 1)) =ᵐ[volume] Sa := by
    have h1 : (Set.pi Set.univ fun i : Fin d ↦ Set.Ico (a i) (a i + 1)) =ᵐ[volume]
        Set.Icc a (fun i ↦ a i + 1) := by
      rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
    have hSa : Sa = Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (a i + 1) := by
      ext x; simp [Sa, Set.mem_pi]
    have h2 : Sa =ᵐ[volume] Set.Icc a (fun i ↦ a i + 1) := by
      rw [hSa, volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
    exact h1.trans h2.symm
  rw [Measure.restrict_congr_set hae0, Measure.restrict_congr_set haea]
  exact hS0_eq

private lemma periodize_periodic_int {d Q : ℕ} (hQ : 0 < Q) (m : (Fin d → ℝ) → ℂ)
    (ξ : Fin d → ℝ) (k : Fin d → ℤ) :
    periodize Q m (fun i ↦ ξ i + (k i : ℝ)) = periodize Q m ξ := by
  change (∑' ℓ : Fin d → ℤ, m (fun i ↦ (ξ i + (k i : ℝ)) - (ℓ i : ℝ) / (Q : ℝ))) =
    ∑' ℓ : Fin d → ℤ, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ))
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight (fun i ↦ (Q : ℤ) * k i)
  rw [← e.tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  congr 1
  ext i
  change ξ i + (k i : ℝ) - ((ℓ i + (Q : ℤ) * k i : ℤ) : ℝ) / (Q : ℝ) =
    ξ i - (ℓ i : ℝ) / (Q : ℝ)
  push_cast
  field_simp [hQ0]
  ring

private lemma periodize_eq_of_small {d Q : ℕ} (hQ : 0 < Q) {m : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ ξ, (∃ i : Fin d, 1 / (2 * (Q : ℝ)) ≤ |ξ i|) → m ξ = 0)
    (j : Fin d → Fin Q) {η : Fin d → ℝ}
    (hη : ∀ i : Fin d, η i ∈ Set.Ico (-(1 / (2 * (Q : ℝ)))) (1 / (2 * (Q : ℝ)))) :
    periodize Q m (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) = m η := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
  let jz : Fin d → ℤ := fun i ↦ ((j i : ℕ) : ℤ)
  change (∑' ℓ : Fin d → ℤ, m (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i - (ℓ i : ℝ) / (Q : ℝ))) = m η
  rw [tsum_eq_single jz]
  · congr 1; ext i; simp [jz]
  · intro ℓ hℓ
    apply hsupp
    have hex : ∃ i : Fin d, ℓ i ≠ jz i := by
      by_contra hall; push Not at hall; exact hℓ (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hηi := hη i
    simp only [Set.mem_Ico] at hηi
    have hrew : (j i : ℝ) / (Q : ℝ) + η i - (ℓ i : ℝ) / (Q : ℝ) =
        ((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) + η i := by
      simp only [jz]; push_cast; ring
    rw [hrew]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hge1 : (1 : ℝ) ≤ ((jz i - ℓ i : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ jz i - ℓ i)
      have hdiv : 1 / (Q : ℝ) ≤ ((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right hge1 hQpos.le
      have hval : 1 / (2 * (Q : ℝ)) ≤ ((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) + η i := by
        have hhalf : 1 / (Q : ℝ) - 1 / (2 * (Q : ℝ)) = 1 / (2 * (Q : ℝ)) := by
          field_simp [hQ0]; ring
        linarith [hηi.1]
      exact hval.trans (le_abs_self _)
    · have hle : ((jz i - ℓ i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : jz i - ℓ i ≤ -1)
      have hdiv : ((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) ≤ -(1 / (Q : ℝ)) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hle hQpos.le
      have hval : ((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) + η i ≤ -(1 / (2 * (Q : ℝ))) := by
        have hhalf : -(1 / (Q : ℝ)) + 1 / (2 * (Q : ℝ)) = -(1 / (2 * (Q : ℝ))) := by
          field_simp [hQ0]; ring
        linarith [hηi.2]
      exact (by linarith : 1 / (2 * (Q : ℝ)) ≤ -(((jz i - ℓ i : ℤ) : ℝ) / (Q : ℝ) + η i)).trans
        (neg_le_abs _)

private lemma finQ_char_sum {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    ∑ q : Fin Q, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((q : ℕ) : ℂ) / (Q : ℂ)) =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ))
  have hrew : ∀ q : Fin Q,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((q : ℕ) : ℂ) / (Q : ℂ)) = ω ^ (q : ℕ) :=
    fun q ↦ by
      rw [← Complex.exp_nat_mul]
      congr 1; ring
  simp_rw [hrew]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) Q]
  by_cases hdvd : (Q : ℤ) ∣ m
  · obtain ⟨t, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((Q : ℤ) * t : ℤ) : ℂ) / (Q : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hQ0]
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * (((Q : ℤ) * t : ℤ) : ℂ) / (Q : ℂ))
        from rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · simp only [hdvd, ↓reduceIte]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hrat : (m : ℂ) / (Q : ℂ) = (t : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc (m : ℂ) / (Q : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
      have hmul : (m : ℂ) = (Q : ℂ) * (t : ℂ) := by
        calc (m : ℂ) = (m : ℂ) / (Q : ℂ) * (Q : ℂ) := by field_simp [hQ0]
          _ = (t : ℂ) * (Q : ℂ) := by rw [hrat]
          _ = (Q : ℂ) * (t : ℂ) := mul_comm _ _
      have hm_int : m = (Q : ℤ) * t := by exact_mod_cast hmul
      exact hdvd ⟨t, hm_int⟩
    rw [geom_sum_eq hωne]
    have hωQ : ω ^ Q = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (Q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQ0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hωQ]

private lemma finQ_prod_char_sum {d Q : ℕ} (hQ : 0 < Q) (m : Fin d → ℤ) :
    ∑ j : Fin d → Fin Q,
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (m i : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) =
      if ∀ i : Fin d, (Q : ℤ) ∣ m i then (Q : ℂ) ^ d else 0 := by
  have hprod : ∀ j : Fin d → Fin Q,
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (m i : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) =
      ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) :=
    fun j ↦ by
      rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin d) (q : Fin Q) ↦
    Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * ((q : ℕ) : ℂ) / (Q : ℂ)))]
  simp_rw [finQ_char_sum hQ]
  by_cases hall : ∀ i : Fin d, (Q : ℤ) ∣ m i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **Residue-class decoupling** for $Q^{-1}$-periodized discrete multipliers supported in the open
cube $(-1/(2Q), 1/(2Q))^d$. -/
public theorem discMult_periodize_residue_open {d Q : ℕ} (hQ : 0 < Q)
    {m : (Fin d → ℝ) → ℂ} (hm : AEStronglyMeasurable m volume)
    (hmb : ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C)
    (hsupp : ∀ ξ, (∃ i : Fin d, 1 / (2 * (Q : ℝ)) ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (r : Fin d → Fin Q) (b : Fin d → ℤ) :
    discMult (periodize Q m) f (fun i ↦ (Q : ℤ) * b i + (r i : ℤ)) =
      ∫ ζ : Fin d → ℝ, m (fun i ↦ ζ i / (Q : ℝ)) *
        discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))) ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
  let n : Fin d → ℤ := fun i ↦ (Q : ℤ) * b i + (r i : ℤ)
  let c : ℝ := -(1 / (2 * (Q : ℝ)))
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico c (c + 1)
  let CQ : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico c (-c)
  let B : (Fin d → Fin Q) → Set (Fin d → ℝ) := fun j ↦
    Set.pi Set.univ fun i : Fin d ↦ Set.Ico ((j i : ℝ) / (Q : ℝ) + c) ((j i : ℝ) / (Q : ℝ) - c)
  have hper : ∀ (ξ : Fin d → ℝ) (k : Fin d → ℤ),
      periodize Q m (fun i ↦ ξ i + (k i : ℝ)) * discFourier f (fun i ↦ ξ i + (k i : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * ((ξ i + (k i : ℝ) : ℝ) : ℂ)) =
      periodize Q m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := fun ξ k ↦ by
    rw [periodize_periodic_int hQ m ξ k, discFourier_periodic f ξ k]
    congr 1
    have harg : 2 * Real.pi * Complex.I *
        ∑ i : Fin d, (n i : ℂ) * ((ξ i + (k i : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ) +
        ((∑ i : Fin d, n i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : discMult (periodize Q m) f n = ∫ ξ in U, periodize Q m ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) :=
    setIntegral_periodic_shift hper (fun _ ↦ c)
  have hUnion : U = ⋃ j ∈ (Finset.univ : Finset (Fin d → Fin Q)), B j := by
    ext ξ
    simp only [U, B, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iUnion, Finset.mem_univ,
      Set.mem_Ico]
    constructor
    · intro hξ
      have hcoord : ∀ i : Fin d, ∃ q : Fin Q,
          (q : ℝ) / (Q : ℝ) + c ≤ ξ i ∧ ξ i < (q : ℝ) / (Q : ℝ) - c := fun i ↦ by
        let t : ℝ := (ξ i - c) * (Q : ℝ)
        have ht0 : 0 ≤ t := mul_nonneg (by linarith [(hξ i).1]) hQpos.le
        have htQ : t < (Q : ℝ) := by
          have : ξ i - c < 1 := by linarith [(hξ i).2]
          calc t = (ξ i - c) * (Q : ℝ) := rfl
            _ < 1 * (Q : ℝ) := mul_lt_mul_of_pos_right this hQpos
            _ = (Q : ℝ) := one_mul _
        let qn : ℕ := ⌊t⌋₊
        have hqn_lt : qn < Q := by
          have hle : (qn : ℝ) ≤ t := Nat.floor_le ht0
          exact_mod_cast hle.trans_lt htQ
        refine ⟨⟨qn, hqn_lt⟩, ?_, ?_⟩
        · have hle : (qn : ℝ) ≤ (ξ i - c) * (Q : ℝ) := Nat.floor_le ht0
          have hdiv : (qn : ℝ) / (Q : ℝ) ≤ ξ i - c := (div_le_iff₀ hQpos).mpr hle
          linarith
        · have hlt : (ξ i - c) * (Q : ℝ) < (qn : ℝ) + 1 := Nat.lt_floor_add_one t
          have hdiv : ξ i - c < ((qn : ℝ) + 1) / (Q : ℝ) := (lt_div_iff₀ hQpos).mpr hlt
          have h2c : (1 : ℝ) / (Q : ℝ) = -2 * c := by simp only [c]; ring
          linarith [show ((qn : ℝ) + 1) / (Q : ℝ) = (qn : ℝ) / (Q : ℝ) - 2 * c by
            rw [add_div, h2c]; ring]
      choose j hj using hcoord
      exact ⟨j, trivial, hj⟩
    · rintro ⟨j, _, hj⟩ i
      have hj0 : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
      have hjQ : (j i : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (j i).isLt
      have h1 : c ≤ (j i : ℝ) / (Q : ℝ) + c := by
        have : 0 ≤ (j i : ℝ) / (Q : ℝ) := div_nonneg hj0 hQpos.le
        linarith
      have h2 : (j i : ℝ) / (Q : ℝ) - c ≤ c + 1 := by
        have hdiv : ((j i : ℝ) + 1) / (Q : ℝ) ≤ 1 := (div_le_one hQpos).mpr hjQ
        have h2c : (1 : ℝ) / (Q : ℝ) = -2 * c := by simp only [c]; ring
        linarith [show ((j i : ℝ) + 1) / (Q : ℝ) = (j i : ℝ) / (Q : ℝ) - 2 * c by
          rw [add_div, h2c]; ring]
      exact ⟨h1.trans (hj i).1, (hj i).2.trans_le h2⟩
  have hDisj :
      ((Finset.univ : Finset (Fin d → Fin Q)) : Set (Fin d → Fin Q)).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne
    ext i
    have hi1 := h1 i (Set.mem_univ i)
    have hi2 := h2 i (Set.mem_univ i)
    simp only [Set.mem_Ico] at hi1 hi2
    have h2c : -2 * c = 1 / (Q : ℝ) := by simp only [c]; ring
    have hlt1 : (j₁ i : ℝ) < (j₂ i : ℝ) + 1 := by
      have : (j₁ i : ℝ) / (Q : ℝ) < (j₂ i : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by linarith
      rw [← add_div, div_lt_div_iff_of_pos_right hQpos] at this
      exact this
    have hlt2 : (j₂ i : ℝ) < (j₁ i : ℝ) + 1 := by
      have : (j₂ i : ℝ) / (Q : ℝ) < (j₁ i : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by linarith
      rw [← add_div, div_lt_div_iff_of_pos_right hQpos] at this
      exact this
    have hnat1 : (j₁ i : ℕ) < (j₂ i : ℕ) + 1 := by exact_mod_cast hlt1
    have hnat2 : (j₂ i : ℕ) < (j₁ i : ℕ) + 1 := by exact_mod_cast hlt2
    omega
  have hmeas_B : ∀ j : Fin d → Fin Q, MeasurableSet (B j) := fun j ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hmeas_CQ : MeasurableSet CQ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  obtain ⟨Cm, hCm⟩ := hmb
  have hcontF : Continuous (discFourier f) := continuous_discFourier_of_finite_support hf
  have hMf_ex : ∃ Mf : ℝ, ∀ ξ, ‖discFourier f ξ‖ ≤ Mf := by
    refine ⟨∑ k ∈ hf.toFinset, ‖f k‖, fun ξ ↦ ?_⟩
    rw [discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hn : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
        using norm_exp_phase_local (-2 * Real.pi) (fun i ↦ (k i : ℝ)) ξ
    rw [norm_mul, hn, mul_one]
  obtain ⟨Mf, hMf⟩ := hMf_ex
  have hfin_CQ : volume CQ < ⊤ := by
    have hsub : CQ ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc c (-c) :=
      Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
    exact (measure_mono hsub).trans_lt (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hint_CQ : ∀ j : Fin d → Fin Q, IntegrableOn (fun η : Fin d → ℝ ↦
      m η * discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) CQ volume := fun j ↦ by
    have hmeas_j : AEStronglyMeasurable (fun η : Fin d → ℝ ↦
        m η * discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)))
        (volume.restrict CQ) := by
      have h1 : Continuous fun η : Fin d → ℝ ↦
          discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) :=
        hcontF.comp (continuous_pi fun i ↦ continuous_const.add (continuous_apply i))
      have h2 : Continuous fun η : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) := by fun_prop
      exact (hm.restrict.mul h1.aestronglyMeasurable).mul h2.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := max Cm 0 * max Mf 0) hfin_CQ.ne) hmeas_j
      (ae_of_all _ fun η ↦ ?_)
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast] using
        norm_exp_phase_local (2 * Real.pi) (fun i ↦ (n i : ℝ))
          (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i)
    rw [norm_mul, norm_mul, hn, mul_one]
    exact mul_le_mul ((hCm η).trans (le_max_left _ _)) ((hMf _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hB_eq_trans : ∀ j : Fin d → Fin Q,
      B j = (fun η : Fin d → ℝ ↦ (fun i ↦ (j i : ℝ) / (Q : ℝ)) + η) '' CQ := fun j ↦ by
    ext ξ
    simp only [B, CQ, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    constructor
    · intro hξ
      refine ⟨fun i ↦ ξ i - (j i : ℝ) / (Q : ℝ), fun i ↦ ?_, by ext i; simp⟩
      constructor <;> linarith [(hξ i).1, (hξ i).2]
    · rintro ⟨η, hη, rfl⟩ i
      simp only [Pi.add_apply]
      constructor <;> linarith [(hη i).1, (hη i).2]
  have hB_int_eq : ∀ j : Fin d → Fin Q,
      (∫ ξ in B j, periodize Q m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) =
      ∫ η in CQ, m η * discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) := fun j ↦ by
    rw [hB_eq_trans j, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hmeas_CQ
      (f := fun η : Fin d → ℝ ↦ (fun i ↦ (j i : ℝ) / (Q : ℝ)) + η)
      (f' := fun _ ↦ ContinuousLinearMap.id ℝ (Fin d → ℝ))
      (fun x _ ↦ ((hasFDerivAt_id x).const_add _).hasFDerivWithinAt)
      (add_right_injective _).injOn]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one,
      one_smul]
    refine setIntegral_congr_fun hmeas_CQ fun η hη ↦ ?_
    have hper_eq := periodize_eq_of_small hQ hsupp j (fun i ↦ by
      have hi := hη i (Set.mem_univ i); simpa [c] using hi)
    change periodize Q m (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
        discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) = _
    rw [hper_eq]
  have hint_B : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin Q)),
      IntegrableOn (fun ξ : Fin d → ℝ ↦ periodize Q m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (B j) volume := fun j _ ↦ by
    have hEq_on : Set.EqOn
        (fun ξ : Fin d → ℝ ↦ periodize Q m ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (fun ξ : Fin d → ℝ ↦ m (ξ - fun i ↦ (j i : ℝ) / (Q : ℝ)) * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (B j) := fun ξ hξ ↦ by
      have hη : ∀ i, (ξ i - (j i : ℝ) / (Q : ℝ)) ∈
          Set.Ico (-(1 / (2 * (Q : ℝ)))) (1 / (2 * (Q : ℝ))) := fun i ↦ by
        have hi := hξ i (Set.mem_univ i); simp only [Set.mem_Ico, c] at hi ⊢
        constructor <;> linarith
      have hpeq := periodize_eq_of_small hQ hsupp j hη
      have hadd : (fun i ↦ (j i : ℝ) / (Q : ℝ) + (ξ i - (j i : ℝ) / (Q : ℝ))) = ξ := by
        ext i; ring
      rw [hadd] at hpeq
      dsimp only
      rw [hpeq]
      rfl
    rw [integrableOn_congr_fun hEq_on (hmeas_B j)]
    have hfin_B : volume (B j) < ⊤ := by
      have hsub : B j ⊆ Set.pi Set.univ fun i : Fin d ↦
          Set.Icc ((j i : ℝ) / (Q : ℝ) + c) ((j i : ℝ) / (Q : ℝ) - c) :=
        Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
      exact (measure_mono hsub).trans_lt (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hmeas_j : AEStronglyMeasurable (fun ξ : Fin d → ℝ ↦
        m (ξ - fun i ↦ (j i : ℝ) / (Q : ℝ)) * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (volume.restrict (B j)) := by
      have h1 : AEStronglyMeasurable (fun ξ : Fin d → ℝ ↦ m (ξ - fun i ↦ (j i : ℝ) / (Q : ℝ)))
          volume := hm.comp_measurePreserving (measurePreserving_sub_right volume _)
      have h2 : Continuous fun ξ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by fun_prop
      exact (h1.restrict.mul hcontF.aestronglyMeasurable).mul h2.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := max Cm 0 * max Mf 0) hfin_B.ne) hmeas_j
      (ae_of_all _ fun ξ ↦ ?_)
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast] using
        norm_exp_phase_local (2 * Real.pi) (fun i ↦ (n i : ℝ)) ξ
    rw [norm_mul, norm_mul, hn, mul_one]
    exact mul_le_mul ((hCm _).trans (le_max_left _ _)) ((hMf ξ).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  rw [hshift, hUnion, MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ ↦ hmeas_B j)
    hDisj hint_B]
  simp_rw [hB_int_eq]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_CQ j]
  have hsum_j : ∀ η : Fin d → ℝ,
      (∑ j : Fin d → Fin Q, m η * discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) =
      (Q : ℂ) ^ d * (m η *
        discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ)))
          (fun i ↦ (Q : ℝ) * η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (b i : ℂ) * (((Q : ℝ) * η i : ℝ) : ℂ))) := fun η ↦ by
    let S := hf.toFinset
    have hEqF : ∀ ξ, discFourier f ξ = ∑ k ∈ S,
        f k * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) :=
      fun ξ ↦ discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx) ξ
    have hdist : ∀ j : Fin d → Fin Q,
        m η * discFourier f (fun i ↦ (j i : ℝ) / (Q : ℝ) + η i) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) =
        ∑ k ∈ S, m η * (f k * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) := fun j ↦ by
      rw [hEqF, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hdist]
    rw [Finset.sum_comm]
    have hterm_k : ∀ k ∈ S,
        (∑ j : Fin d → Fin Q,
          m η * (f k * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) =
        (if ∀ i : Fin d, (Q : ℤ) ∣ (n i - k i) then (Q : ℂ) ^ d else 0) *
          (m η * f k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ))) := fun k _ ↦ by
      have hfac : ∀ j : Fin d → Fin Q,
          m η * (f k * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) *
          (m η * f k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ))) := fun j ↦ by
        have hexp : Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have h1 : (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) +
              (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) =
              2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ) := by
            have hneg : -2 * Real.pi * Complex.I *
                ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ) =
                -(2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) := by ring
            rw [hneg, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast; ring
          have h2 : (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * ((j i : ℕ) : ℂ) / (Q : ℂ)) +
              (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ)) =
              2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast; ring
          rw [h1, h2]
        have hstep : m η * (f k * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) =
            m η * f k * (Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (k i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (((j i : ℝ) / (Q : ℝ) + η i : ℝ) : ℂ))) := by
          simp only [mul_assoc]
        rw [hstep, hexp]
        ac_rfl
      simp_rw [hfac, ← Finset.sum_mul, finQ_prod_char_sum hQ]
    rw [Finset.sum_congr rfl hterm_k]
    let fr : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))
    let Sfilt : Finset (Fin d → ℤ) := S.filter (fun k ↦ ∀ i : Fin d, (Q : ℤ) ∣ (n i - k i))
    let Sr : Finset (Fin d → ℤ) := Sfilt.image (fun k i ↦ (k i - (r i : ℤ)) / (Q : ℤ))
    have hQne : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
    have hSr_supp : Function.support fr ⊆ (Sr : Set (Fin d → ℤ)) := by
      intro a ha
      have hmemS : (fun i ↦ (Q : ℤ) * a i + (r i : ℤ)) ∈ S := hf.mem_toFinset.mpr ha
      have hmemF : (fun i ↦ (Q : ℤ) * a i + (r i : ℤ)) ∈ Sfilt := by
        rw [Finset.mem_filter]
        refine ⟨hmemS, fun i ↦ ⟨b i - a i, ?_⟩⟩
        simp only [n]; ring
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun i ↦ (Q : ℤ) * a i + (r i : ℤ), hmemF, ?_⟩
      ext i
      simp [Int.mul_ediv_cancel_left _ hQne]
    rw [discFourier_eq_sum hSr_supp, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    have hfilt : (∑ k ∈ S, (if ∀ i : Fin d, (Q : ℤ) ∣ (n i - k i) then (Q : ℂ) ^ d else 0) *
        (m η * f k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ)))) =
        ∑ k ∈ Sfilt,
          (Q : ℂ) ^ d * (m η * f k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun k i ↦ (k i - (r i : ℤ)) / (Q : ℤ))
      (fun a i ↦ (Q : ℤ) * a i + (r i : ℤ))
      (fun k hk ↦ Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      (fun a ha ↦ ?_) (fun k hk ↦ ?_) (fun a _ ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hkf := (Finset.mem_filter.mp hk).2
      have heq : (fun i ↦ (Q : ℤ) * ((k i - (r i : ℤ)) / (Q : ℤ)) + (r i : ℤ)) = k := by
        ext i
        obtain ⟨t, ht⟩ := hkf i
        have hkr : k i - (r i : ℤ) = (Q : ℤ) * (b i - t) := by
          have : (Q : ℤ) * b i + (r i : ℤ) - k i = (Q : ℤ) * t := ht
          linarith
        rw [hkr, Int.mul_ediv_cancel_left _ hQne]
        linarith
      rwa [heq]
    · have hkf := (Finset.mem_filter.mp hk).2
      ext i
      dsimp only
      obtain ⟨t, ht⟩ := hkf i
      have hkr : k i - (r i : ℤ) = (Q : ℤ) * (b i - t) := by
        have : (Q : ℤ) * b i + (r i : ℤ) - k i = (Q : ℤ) * t := ht
        linarith
      rw [hkr, Int.mul_ediv_cancel_left _ hQne]
      linarith
    · ext i
      simp [Int.mul_ediv_cancel_left _ hQne]
    · have hkf := (Finset.mem_filter.mp hk).2
      have hkr : ∀ i : Fin d,
          (Q : ℤ) * ((k i - (r i : ℤ)) / (Q : ℤ)) + (r i : ℤ) = k i := fun i ↦ by
        obtain ⟨t, ht⟩ := hkf i
        have h1 : k i - (r i : ℤ) = (Q : ℤ) * (b i - t) := by
          have : (Q : ℤ) * b i + (r i : ℤ) - k i = (Q : ℤ) * t := ht
          linarith
        rw [h1, Int.mul_ediv_cancel_left _ hQne]
        linarith
      have hfr_eq : fr (fun i ↦ (k i - (r i : ℤ)) / (Q : ℤ)) = f k := by
        change f (fun i ↦ (Q : ℤ) * ((k i - (r i : ℤ)) / (Q : ℤ)) + (r i : ℤ)) = f k
        exact congrArg f (funext hkr)
      rw [hfr_eq]
      have hexp : Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((k i - (r i : ℤ)) / (Q : ℤ) : ℤ) : ℂ) *
              (((Q : ℝ) * η i : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (b i : ℂ) * (((Q : ℝ) * η i : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum_eq : (∑ i : Fin d, ((n i - k i : ℤ) : ℂ) * (η i : ℂ)) =
            (∑ i : Fin d, (b i : ℂ) * (((Q : ℝ) * η i : ℝ) : ℂ)) -
            (∑ i : Fin d, (((k i - (r i : ℤ)) / (Q : ℤ) : ℤ) : ℂ) *
              (((Q : ℝ) * η i : ℝ) : ℂ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : n i - k i = (Q : ℤ) * (b i - (k i - (r i : ℤ)) / (Q : ℤ)) := by
            have := hkr i
            simp only [n]
            linarith
          rw [hsub]
          push_cast
          ring
        rw [hsum_eq]
        ring
      rw [hexp]
      ring
  simp_rw [hsum_j]
  rw [integral_const_mul]
  let fr : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))
  let C1 : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
  have hC1_eq : C1 = (fun η : Fin d → ℝ ↦ (Q : ℝ) • η) '' CQ := by
    ext ζ
    simp only [C1, CQ, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    constructor
    · intro hζ
      refine ⟨fun i ↦ ζ i / (Q : ℝ), fun i ↦ ?_,
        by ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hQ0]⟩
      simp only [c, neg_neg]
      constructor
      · rw [le_div_iff₀ hQpos]
        linarith [(hζ i).1, show -(1 / (2 * (Q : ℝ))) * (Q : ℝ) = -(1 / 2) by field_simp [hQ0]]
      · rw [div_lt_iff₀ hQpos]
        linarith [(hζ i).2, show 1 / (2 * (Q : ℝ)) * (Q : ℝ) = 1 / 2 by field_simp [hQ0]]
    · rintro ⟨η, hη, rfl⟩ i
      simp only [Pi.smul_apply, smul_eq_mul]
      simp only [c, neg_neg] at hη
      constructor
      · have h1 := mul_le_mul_of_nonneg_left (hη i).1 hQpos.le
        have h2 : (Q : ℝ) * -(1 / (2 * (Q : ℝ))) = -(1 / 2) := by field_simp [hQ0]
        linarith
      · have h1 := mul_lt_mul_of_pos_left (hη i).2 hQpos
        have h2 : (Q : ℝ) * (1 / (2 * (Q : ℝ))) = 1 / 2 := by field_simp [hQ0]
        linarith
  have hscale : (Q : ℂ) ^ d * ∫ η in CQ, m η * discFourier fr (fun i ↦ (Q : ℝ) * η i) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (b i : ℂ) * (((Q : ℝ) * η i : ℝ) : ℂ)) =
      ∫ ζ in C1, m (fun i ↦ ζ i / (Q : ℝ)) * discFourier fr ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) := by
    let g : (Fin d → ℝ) → ℂ := fun ζ ↦ m (fun i ↦ ζ i / (Q : ℝ)) * discFourier fr ζ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hmeas_CQ
      (f := fun η : Fin d → ℝ ↦ (Q : ℝ) • η)
      (f' := fun _ ↦ (Q : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))
      (fun x _ ↦ ((hasFDerivAt_id x).const_smul (Q : ℝ)).hasFDerivWithinAt)
      (smul_right_injective (Fin d → ℝ) hQ0).injOn g
    rw [hC1_eq, hchg]
    have hdet : |((Q : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)).det| = (Q : ℝ) ^ d := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
        Module.finrank_fin_fun, abs_pow, abs_of_pos hQpos]
    simp_rw [hdet, Complex.real_smul, integral_const_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    congr 1
    refine setIntegral_congr_fun hmeas_CQ fun η _ ↦ ?_
    simp only [g, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hQ0]
    rfl
  rw [hscale]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_
  have hm0 : m (fun i ↦ ζ i / (Q : ℝ)) = 0 := by
    apply hsupp
    have hex : ∃ i : Fin d, ¬(-(1 / 2 : ℝ) ≤ ζ i ∧ ζ i < 1 / 2) := by
      by_contra hall; push Not at hall; exact hζ fun i _ ↦ hall i
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have habs : 1 / 2 ≤ |ζ i| := by
      rcases le_or_gt (ζ i) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; by_contra h; apply hi; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hgt]; by_contra h; apply hi; exact ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hQpos, show 1 / (2 * (Q : ℝ)) = (1 / 2) / (Q : ℝ) by ring]
    exact div_le_div_of_nonneg_right habs hQpos.le
  simp [hm0]

/-- **Residue-class decoupling** for $Q^{-1}$-periodized discrete multipliers:
on each residue class $n \equiv r \pmod{Q}$, the $Q^{-1}$-periodized multiplier acts independently
as the dilated multiplier $\zeta \mapsto m(\zeta / Q)$ on the slice $a \mapsto f(Qa + r)$. -/
public theorem discMult_periodize_residue {d Q : ℕ} (hQ : 0 < Q)
    {m : (Fin d → ℝ) → ℂ} (hm : AEStronglyMeasurable m volume)
    (hmb : ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C)
    (hsupp : ∀ ξ, ξ ∉ symmCube d (1 / (4 * (Q : ℝ))) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (r : Fin d → Fin Q) (b : Fin d → ℤ) :
    discMult (periodize Q m) f (fun i ↦ (Q : ℤ) * b i + (r i : ℤ)) =
      ∫ ζ : Fin d → ℝ, m (fun i ↦ ζ i / (Q : ℝ)) *
        discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))) ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) :=
  discMult_periodize_residue_open hQ hm hmb (fun ξ ⟨i, hi⟩ ↦ hsupp ξ fun hmem ↦ by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hle : |ξ i| ≤ 1 / (4 * (Q : ℝ)) := abs_le.mpr (hmem i (Set.mem_univ i))
    have hlt : 1 / (4 * (Q : ℝ)) < 1 / (2 * (Q : ℝ)) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    linarith) hf r b

end ResidueDecoupling

end MeasureTheory.IonescuWainger
