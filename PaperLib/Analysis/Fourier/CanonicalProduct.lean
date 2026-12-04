module

public import PaperLib.Analysis.Fourier.DuffinSchaeffer
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import PaperLib.Analysis.Fourier.KadecQuarter
import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Bounded-Interval Exponential $L^2$ Families and Centered Canonical Infinite Products

This module provides the foundational definitions and complex-analytic estimates for the
1D Beurling–Seip nonharmonic Riesz-sequence theorem under standard Lean axioms:
1. `Fourier.expIccLp a b x` in `L²([a, b], ℂ)`, inner product and norm identities,
   and affine rescaling equivalence (`Fourier.isRieszSequence_expIccLp_iff_expIccPiLp`).
2. Centered paired canonical infinite products `Fourier.canonicalPairFactor` and
   `Fourier.canonicalProduct`, entireness (`Fourier.differentiable_canonicalProduct`), root
   locations (`Fourier.canonicalProduct_eq_zero_of_ne_zero`), and uniform
   polynomial-times-exponential strip growth (`Fourier.exists_canonicalProduct_poly_exp_bound`)
   via Euler's sine product.

## Main declarations

* `Fourier.memLp_expIcc`, `Fourier.expIccLp`, `Fourier.expIccLp_def`, `Fourier.coeFn_expIccLp`,
  `Fourier.inner_expIccLp_eq_integral`, `Fourier.norm_expIccLp_sq`,
  `Fourier.expIccLp_neg_pi_pi_eq_expIccPiLp`, `Fourier.norm_sum_expIccLp_sq`,
  `Fourier.isRieszSequence_expIccLp_iff_expIccPiLp`
* `Fourier.canonicalPairFactor`, `Fourier.canonicalPairFactor_def`, `Fourier.canonicalProduct`,
  `Fourier.canonicalProduct_def`, `Fourier.canonicalPairFactor_zero`,
  `Fourier.canonicalProduct_zero`, `Fourier.differentiable_canonicalProduct`,
  `Fourier.canonicalProduct_eq_zero_of_ne_zero`,
  `Fourier.exists_canonicalProduct_poly_exp_bound`
-/

public noncomputable section

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate lp

namespace Fourier
/-! ### 1. Bounded-interval complex exponentials in `L²([a, b], ℂ)` and affine rescaling -/

section BoundedIntervalExp

private lemma isFiniteMeasure_icc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
  ⟨by simp⟩

/-- Square-integrability of `t ↦ exp (i x t)` on `[a, b]`. -/
theorem memLp_expIcc (a b x : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Icc a b)) := by
  have := isFiniteMeasure_icc a b
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero]

/-- The complex exponential `t ↦ exp (i x t)` viewed as an element of
`Lp ℂ 2 (volume.restrict (Set.Icc a b))`. -/
def expIccLp (a b x : ℝ) : Lp ℂ 2 (volume.restrict (Set.Icc a b)) :=
  (memLp_expIcc a b x).toLp _

/-- Definitional equation for `Fourier.expIccLp`. -/
theorem expIccLp_def (a b x : ℝ) :
    expIccLp a b x =
      (memLp_expIcc a b x).toLp
        (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `Fourier.expIccLp` on `[a, b]`. -/
theorem coeFn_expIccLp (a b x : ℝ) :
    (expIccLp a b x : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc a b)]
      fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) :=
  (memLp_expIcc a b x).coeFn_toLp

/-- Inner product identity `⟪expIccLp a b x, u⟫_ℂ = ∫ t in [a, b], exp (-i x t) * u t`. -/
theorem inner_expIccLp_eq_integral (a b x : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Set.Icc a b))) :
    ⟪expIccLp a b x, u⟫_ℂ =
      ∫ t in Set.Icc a b, Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) * u t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccLp a b x] with t ht
  rw [ht, RCLike.inner_apply, ← Complex.exp_conj]
  simp [mul_comm]

/-- Squared `L²([a, b])` norm `‖expIccLp a b x‖ ^ 2 = b - a` for `a ≤ b`. -/
@[simp, grind =]
theorem norm_expIccLp_sq {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    ‖expIccLp a b x‖ ^ 2 = b - a := by
  have hre : ‖expIccLp a b x‖ ^ 2 = RCLike.re ⟪expIccLp a b x, expIccLp a b x⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (expIccLp a b x)).symm
  rw [hre, inner_expIccLp_eq_integral]
  have hint :
      (∫ t in Set.Icc a b,
        Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) * (expIccLp a b x) t) =
      ∫ _ in Set.Icc a b, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expIccLp a b x] with t ht
    rw [ht, ← Complex.exp_add,
      show -Complex.I * (x : ℂ) * (t : ℂ) + Complex.I * (x : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one, Real.volume_real_Icc_of_le hab]
  simp

/-- On `[-π, π]`, `Fourier.expIccLp (-Real.pi) Real.pi` agrees with `Fourier.expIccPiLp`. -/
@[simp]
theorem expIccLp_neg_pi_pi_eq_expIccPiLp (x : ℝ) :
    expIccLp (-Real.pi) Real.pi x = expIccPiLp x := by
  apply Lp.ext
  exact (coeFn_expIccLp (-Real.pi) Real.pi x).trans (coeFn_expIccPiLp x).symm

private lemma coeFn_finset_sum_lp {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → Lp ℂ 2 μ) :
    ((∑ j ∈ s, f j : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun t ↦ ∑ j ∈ s, (f j : ℝ → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with t hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert has]

/-- Squared `L²([a, b])` norm of a finite exponential sum `∑ j ∈ s, c j • expIccLp a b (x j)`. -/
theorem norm_sum_expIccLp_sq {ι : Type*} (a b : ℝ) (x : ι → ℝ)
    (s : Finset ι) (c : ι → ℂ) :
    ‖∑ j ∈ s, c j • expIccLp a b (x j)‖ ^ 2 =
      ∫ t in Set.Icc a b,
        ‖∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ))‖ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc a b)
  let v : Lp ℂ 2 μ := ∑ j ∈ s, c j • expIccLp a b (x j)
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) v).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner v v)]
  have hall : ∀ j ∈ s, ((c j • expIccLp a b (x j) : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ]
      fun t : ℝ ↦ c j * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ)) := fun j _ ↦ by
    filter_upwards [Lp.coeFn_smul (c j) (expIccLp a b (x j)), coeFn_expIccLp a b (x j)]
      with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hae_v : (v : ℝ → ℂ) =ᵐ[μ]
      fun t : ℝ ↦ ∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ)) := by
    filter_upwards [coeFn_finset_sum_lp s (fun j ↦ c j • expIccLp a b (x j)),
      (Finset.eventually_all s).mpr hall] with t hsum hj
    rw [hsum]
    exact Finset.sum_congr rfl fun j hjs ↦ hj j hjs
  refine integral_congr_ae ?_
  filter_upwards [hae_v] with t ht
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht]

private lemma integral_icc_affine_rescale {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} :
    (∫ t in Set.Icc a b, g t) =
      ((b - a) / (2 * Real.pi)) *
        ∫ s in Set.Icc (-Real.pi) Real.pi,
          g ((a + b) / 2 + ((b - a) / (2 * Real.pi)) * s) := by
  set κ : ℝ := (b - a) / (2 * Real.pi)
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hκ_pos : 0 < κ := div_pos hba Real.two_pi_pos
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hpi_le]
  have hcomp :
      (∫ s in -Real.pi..Real.pi, g (κ * s + (a + b) / 2)) =
        κ⁻¹ • ∫ t in κ * (-Real.pi) + (a + b) / 2..κ * Real.pi + (a + b) / 2, g t :=
    intervalIntegral.integral_comp_mul_add (a := -Real.pi) (b := Real.pi) g hκ_pos.ne' ((a + b) / 2)
  have hleft : κ * (-Real.pi) + (a + b) / 2 = a := by
    dsimp only [κ]; field_simp [h2pi]; ring
  have hright : κ * Real.pi + (a + b) / 2 = b := by
    dsimp only [κ]; field_simp [h2pi]; ring
  rw [hleft, hright, smul_eq_mul] at hcomp
  have hcomm : (∫ s in -Real.pi..Real.pi, g ((a + b) / 2 + κ * s)) =
      ∫ s in -Real.pi..Real.pi, g (κ * s + (a + b) / 2) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
  rw [hcomm, hcomp, ← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul]

/-- Affine rescaling equivalence for complex exponential Riesz sequences: for `a < b`, the family
`j ↦ expIccLp a b (x j)` is an `(A, B)`-Riesz sequence in `L²([a, b], ℂ)` if and only if
`j ↦ expIccPiLp (((b - a) / (2 * π)) * x j)` is a `((2 * π / (b - a)) * A, (2 * π / (b - a)) * B)`-
Riesz sequence in `L²([-π, π], ℂ)`. -/
theorem isRieszSequence_expIccLp_iff_expIccPiLp {ι : Type*} {a b : ℝ} (hab : a < b)
    (x : ι → ℝ) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expIccLp a b (x j)) A B ↔
      InnerProductSpace.IsRieszSequence ℂ
        (fun j ↦ expIccPiLp (((b - a) / (2 * Real.pi)) * x j))
        ((2 * Real.pi / (b - a)) * A) ((2 * Real.pi / (b - a)) * B) := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  have hscale_pos : 0 < 2 * Real.pi / (b - a) := div_pos Real.two_pi_pos hba
  set κ : ℝ := (b - a) / (2 * Real.pi)
  have hκ_pos : 0 < κ := div_pos hba Real.two_pi_pos
  let u : ι → ℂ := fun j ↦ Complex.exp (Complex.I * (x j : ℂ) * (((a + b) / 2 : ℝ) : ℂ))
  have hu_norm : ∀ j : ι, ‖u j‖ = 1 := fun j ↦ by
    dsimp only [u]
    rw [Complex.norm_exp, show (Complex.I * (x j : ℂ) * (((a + b) / 2 : ℝ) : ℂ)).re = 0 by simp,
      Real.exp_zero]
  have hu_ne : ∀ j : ι, u j ≠ 0 := fun j h0 ↦ by
    have := hu_norm j; rw [h0, norm_zero] at this; norm_num at this
  have hrel : ∀ (s : Finset ι) (c : ι → ℂ),
      ‖∑ j ∈ s, c j • expIccLp a b (x j)‖ ^ 2 =
        κ * ‖∑ j ∈ s, (c j * u j) • expIccPiLp (κ * x j)‖ ^ 2 := fun s c ↦ by
    simp_rw [← expIccLp_neg_pi_pi_eq_expIccPiLp]
    rw [norm_sum_expIccLp_sq a b x s c,
      norm_sum_expIccLp_sq (-Real.pi) Real.pi (fun j ↦ κ * x j) s (fun j ↦ c j * u j),
      integral_icc_affine_rescale hab]
    congr 1
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u]
    rw [mul_assoc (c j), ← Complex.exp_add]
    congr 2
    change Complex.I * (x j : ℂ) * (((a + b) / 2 + κ * r : ℝ) : ℂ) =
      Complex.I * (x j : ℂ) * (((a + b) / 2 : ℝ) : ℂ) +
        Complex.I * ((κ * x j : ℝ) : ℂ) * (r : ℂ)
    push_cast
    ring
  simp only [InnerProductSpace.isRieszSequence_iff_finset,
    mul_pos_iff_of_pos_left hscale_pos, mul_le_mul_iff_right₀ hscale_pos]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s d ↦ ?_, fun h s c ↦ ?_⟩
  · let c : ι → ℂ := fun j ↦ d j * (u j)⁻¹
    have hcu : ∀ j : ι, c j * u j = d j := fun j ↦ by
      dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ (hu_ne j), mul_one]
    have hcsq : ∑ j ∈ s, ‖c j‖ ^ 2 = ∑ j ∈ s, ‖d j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [norm_mul, norm_inv, hu_norm j]; simp
    obtain ⟨h1, h2⟩ := h s c
    rw [hrel s c, hcsq] at h1 h2
    simp_rw [hcu] at h1 h2
    have hκ_inv : (2 * Real.pi / (b - a)) * κ = 1 := by
      dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left h1 hscale_pos.le
      rwa [← mul_assoc, ← mul_assoc, hκ_inv, one_mul] at hm
    · have hm := mul_le_mul_of_nonneg_left h2 hscale_pos.le
      rwa [← mul_assoc, ← mul_assoc, hκ_inv, one_mul] at hm
  · obtain ⟨h1, h2⟩ := h s (fun j ↦ c j * u j)
    have hcsq : ∑ j ∈ s, ‖c j * u j‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, hu_norm j, mul_one]
    rw [hcsq] at h1 h2
    rw [hrel s c]
    have hκ_mul : κ * (2 * Real.pi / (b - a)) = 1 := by
      dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      rwa [← mul_assoc, ← mul_assoc, hκ_mul, one_mul] at hm
    · have hm := mul_le_mul_of_nonneg_left h2 hκ_pos.le
      rwa [← mul_assoc, ← mul_assoc, hκ_mul, one_mul] at hm

end BoundedIntervalExp

/-! ### 2. Centered canonical infinite product and Euler sine comparison -/

section CanonicalProduct

/-- Paired factor `(1 - w / d (k + 1)) * (1 - w / d (-(k + 1)))` of the centered canonical infinite
product associated with a real offset sequence `d : ℤ → ℝ`. -/
def canonicalPairFactor (d : ℤ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  (1 - w / (d ((k : ℤ) + 1) : ℂ)) * (1 - w / (d (-((k : ℤ) + 1)) : ℂ))

/-- Definitional equation for `Fourier.canonicalPairFactor`. -/
theorem canonicalPairFactor_def (d : ℤ → ℝ) (k : ℕ) (w : ℂ) :
    canonicalPairFactor d k w =
      (1 - w / (d ((k : ℤ) + 1) : ℂ)) * (1 - w / (d (-((k : ℤ) + 1)) : ℂ)) := by
  unfold canonicalPairFactor; rfl

/-- Centered canonical infinite product `∏' k : ℕ, canonicalPairFactor d k w`. -/
def canonicalProduct (d : ℤ → ℝ) (w : ℂ) : ℂ :=
  ∏' k : ℕ, canonicalPairFactor d k w

/-- Definitional equation for `Fourier.canonicalProduct`. -/
theorem canonicalProduct_def (d : ℤ → ℝ) (w : ℂ) :
    canonicalProduct d w = ∏' k : ℕ, canonicalPairFactor d k w := by
  unfold canonicalProduct; rfl

/-- Evaluation of `canonicalPairFactor` at `0`. -/
@[simp]
theorem canonicalPairFactor_zero (d : ℤ → ℝ) (k : ℕ) :
    canonicalPairFactor d k 0 = 1 := by
  simp [canonicalPairFactor]

/-- Evaluation of `canonicalProduct d` at `0`. -/
@[simp]
theorem canonicalProduct_zero (d : ℤ → ℝ) :
    canonicalProduct d 0 = 1 := by
  simp [canonicalProduct, canonicalPairFactor_zero]

private lemma canonicalPairFactor_sub_one_eq {d : ℤ → ℝ} {k : ℕ}
    (h1 : d ((k : ℤ) + 1) ≠ 0) (h2 : d (-((k : ℤ) + 1)) ≠ 0) (w : ℂ) :
    canonicalPairFactor d k w - 1 =
      (w ^ 2 - ((d ((k : ℤ) + 1) + d (-((k : ℤ) + 1)) : ℝ) : ℂ) * w) /
        ((d ((k : ℤ) + 1) * d (-((k : ℤ) + 1)) : ℝ) : ℂ) := by
  have hc1 : (d ((k : ℤ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have hc2 : (d (-((k : ℤ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  dsimp only [canonicalPairFactor]
  push_cast
  field_simp [hc1, hc2]
  ring

private lemma hasProdUniformlyOn_canonicalPairFactor_compact {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {d : ℤ → ℝ} (hdev : ∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀)
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun k w ↦ canonicalPairFactor d k w) (canonicalProduct d) K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw ↦ by
    have hw0 : dist w 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hw)
    rw [dist_zero_right] at hw0
    exact hw0.trans (le_max_left R₀ 0)
  let N₀ : ℕ := Nat.ceil (2 * L₀) + 2
  let M : ℝ := 4 * (R ^ 2 + 2 * L₀ * R)
  have hu : Summable (fun k : ℕ ↦ M * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
    have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact ((by simpa using (summable_nat_add_iff 1).mpr hs :
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)))).mul_left M
  let f : ℕ → ℂ → ℂ := fun k w ↦ canonicalPairFactor d k w - 1
  have hbound : ∀ᶠ k in atTop, ∀ w ∈ K, ‖f k w‖ ≤ M * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀] with k hk w hw
    set m : ℝ := (k : ℝ) + 1
    have hm_pos : 0 < m := by positivity
    have h2L_le : 2 * L₀ ≤ m := by
      have hceil : 2 * L₀ ≤ (Nat.ceil (2 * L₀) : ℝ) := Nat.le_ceil _
      have hk' : (Nat.ceil (2 * L₀) + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [m]; linarith
    have hL_le : L₀ ≤ m / 2 := by linarith
    let jp : ℤ := (k : ℤ) + 1
    let jn : ℤ := -((k : ℤ) + 1)
    have hjp_ne : jp ≠ 0 := by omega
    have hjn_ne : jn ≠ 0 := by omega
    have hjp_cast : (jp : ℝ) = m := by dsimp only [jp, m]; push_cast; ring
    have hjn_cast : (jn : ℝ) = -m := by dsimp only [jn, m]; push_cast; ring
    have hdp_ge : m / 2 ≤ d jp := by
      have h1 := (abs_le.mp (hdev jp hjp_ne)).1
      rw [hjp_cast] at h1; linarith
    have hdn_le : d jn ≤ -(m / 2) := by
      have h1 := (abs_le.mp (hdev jn hjn_ne)).2
      rw [hjn_cast] at h1; linarith
    have hdp_ne : d jp ≠ 0 := by linarith
    have hdn_ne : d jn ≠ 0 := by linarith
    have hsum_le : |d jp + d jn| ≤ 2 * L₀ := by
      have heq : d jp + d jn = (d jp - (jp : ℝ)) + (d jn - (jn : ℝ)) := by
        rw [hjp_cast, hjn_cast]; ring
      rw [heq]
      linarith [abs_add_le (d jp - (jp : ℝ)) (d jn - (jn : ℝ)), hdev jp hjp_ne, hdev jn hjn_ne]
    have hprod_ge : m ^ 2 / 4 ≤ |d jp * d jn| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < d jp), abs_of_neg (by linarith : d jn < 0)]
      nlinarith
    have hnum_le : ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖ ≤ R ^ 2 + 2 * L₀ * R := by
      have hwR := hKR w hw
      calc ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖
          ≤ ‖w ^ 2‖ + ‖((d jp + d jn : ℝ) : ℂ) * w‖ := norm_sub_le _ _
        _ = ‖w‖ ^ 2 + |d jp + d jn| * ‖w‖ := by
            rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R ^ 2 + (2 * L₀) * R :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg w) hwR 2)
              (mul_le_mul hsum_le hwR (norm_nonneg w) (by positivity))
    dsimp only [f]
    rw [canonicalPairFactor_sub_one_eq hdp_ne hdn_ne w, norm_div, Complex.norm_real,
      Real.norm_eq_abs]
    calc ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖ / |d jp * d jn|
        ≤ (R ^ 2 + 2 * L₀ * R) / (m ^ 2 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hprod_ge
      _ = M * (m ^ 2)⁻¹ := by dsimp only [M]; field_simp [hm_pos.ne']
      _ = M * m ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hm_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcts : ∀ k : ℕ, ContinuousOn (f k) K := fun k ↦ by
    dsimp only [f, canonicalPairFactor]
    fun_prop
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun k w ↦ 1 + f k w) = fun k w ↦ canonicalPairFactor d k w := by
    ext k w; simp [f]
  have h2 : (fun w ↦ ∏' k : ℕ, (1 + f k w)) = canonicalProduct d := by
    ext w; simp [f, canonicalProduct]
  rwa [h1, h2] at hprod

private lemma hasProd_canonicalProduct {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {d : ℤ → ℝ} (hdev : ∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀) (w : ℂ) :
    HasProd (fun k : ℕ ↦ canonicalPairFactor d k w) (canonicalProduct d w) :=
  (hasProdUniformlyOn_canonicalPairFactor_compact hL₀ hdev isCompact_singleton).hasProd
    (Set.mem_singleton w)

/-- Entireness of the centered canonical infinite product `canonicalProduct d`. -/
theorem differentiable_canonicalProduct {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {d : ℤ → ℝ} (hdev : ∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀) :
    Differentiable ℂ (canonicalProduct d) := by
  rw [← differentiableOn_univ]
  have hloc : HasProdLocallyUniformlyOn (fun k w ↦ canonicalPairFactor d k w)
      (canonicalProduct d) Set.univ :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
      hasProdUniformlyOn_canonicalPairFactor_compact hL₀ hdev hK
  refine hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (Eventually.of_forall fun N ↦ ?_) isOpen_univ
  refine (Differentiable.fun_finsetProd fun k _ ↦ ?_).differentiableOn
  change Differentiable ℂ (fun w ↦
    (1 - w / (d ((k : ℤ) + 1) : ℂ)) * (1 - w / (d (-((k : ℤ) + 1)) : ℂ)))
  fun_prop

/-- Zeros of `canonicalProduct d` at nonzero offset points `d j`. -/
theorem canonicalProduct_eq_zero_of_ne_zero {d : ℤ → ℝ}
    {j : ℤ} (hj : j ≠ 0) (hdj : d j ≠ 0) :
    canonicalProduct d (d j : ℂ) = 0 := by
  have hc_ne : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdj
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, j = (k : ℤ) + 1 ∨ j = -((k : ℤ) + 1) := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact ⟨Int.toNat (-j - 1), Or.inr (by omega)⟩
    · exact ⟨Int.toNat (j - 1), Or.inl (by omega)⟩
  · refine (hasProd_zero_of_exists_eq_zero ⟨k, ?_⟩).tprod_eq
    dsimp only [canonicalPairFactor]
    rw [← hk, div_self hc_ne, sub_self, zero_mul]
  · refine (hasProd_zero_of_exists_eq_zero ⟨k, ?_⟩).tprod_eq
    dsimp only [canonicalPairFactor]
    rw [← hk, div_self hc_ne, sub_self, mul_zero]

private lemma euler_sinc_tendsto (w : ℂ) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))
      atTop (𝓝 (PaperLib.Complex.sinc ((Real.pi : ℂ) * w))) := by
  by_cases hw : w = 0
  · subst hw
    simp [PaperLib.Complex.sinc_zero]
  · have hpiw : (Real.pi : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hw
    have heuler := (Complex.tendsto_euler_sin_prod w).div_const ((Real.pi : ℂ) * w)
    rw [← PaperLib.Complex.sinc_of_ne_zero hpiw] at heuler
    refine heuler.congr fun N ↦ ?_
    exact mul_div_cancel_left₀ _ hpiw

private lemma euler_sinc_omitting_int_tendsto {j₀ : ℤ} (hj₀ : j₀ ≠ 0) {w : ℂ} (hw : w ≠ 0)
    (hwj : w ≠ (j₀ : ℂ)) :
    Tendsto
      (fun N : ℕ ↦
        (∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)) /
          (1 - w / (j₀ : ℂ)))
      atTop (𝓝 ((-1 : ℂ) ^ (j₀ + 1) * ((j₀ : ℂ) / w) *
        PaperLib.Complex.sinc ((Real.pi : ℂ) * (w - (j₀ : ℂ))))) := by
  have h1_ne : (1 : ℂ) - w / (j₀ : ℂ) ≠ 0 := by
    have hj_ne : (j₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
    intro h0
    have hweq : w / (j₀ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    exact hwj ((div_eq_one_iff_eq hj_ne).mp hweq)
  have hlim := (euler_sinc_tendsto w).div_const ((1 : ℂ) - w / (j₀ : ℂ))
  suffices hid : PaperLib.Complex.sinc ((Real.pi : ℂ) * w) / (1 - w / (j₀ : ℂ)) =
      (-1 : ℂ) ^ (j₀ + 1) * ((j₀ : ℂ) / w) *
        PaperLib.Complex.sinc ((Real.pi : ℂ) * (w - (j₀ : ℂ))) by
    rwa [hid] at hlim
  have hj_ne : (j₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiw : (Real.pi : ℂ) * w ≠ 0 := mul_ne_zero hpi_ne hw
  have hpiwj : (Real.pi : ℂ) * (w - (j₀ : ℂ)) ≠ 0 := mul_ne_zero hpi_ne (sub_ne_zero.mpr hwj)
  rw [PaperLib.Complex.sinc_of_ne_zero hpiw, PaperLib.Complex.sinc_of_ne_zero hpiwj]
  have hsin : Complex.sin ((Real.pi : ℂ) * w) =
      (-1 : ℂ) ^ j₀ * Complex.sin ((Real.pi : ℂ) * (w - (j₀ : ℂ))) := by
    have hsplit : (Real.pi : ℂ) * w =
        (Real.pi : ℂ) * (w - (j₀ : ℂ)) + (j₀ : ℂ) * (Real.pi : ℂ) := by ring
    have hcos_int : Complex.cos ((j₀ : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ j₀ := by
      have harg : (j₀ : ℂ) * (Real.pi : ℂ) = (((j₀ : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
      simp
    rw [hsplit, Complex.sin_add, Complex.sin_int_mul_pi, hcos_int]
    ring
  rw [hsin, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  have hsub_ne : (j₀ : ℂ) - w ≠ 0 := sub_ne_zero.mpr hwj.symm
  field_simp [hpi_ne, hw, hj_ne, hsub_ne, h1_ne]
  ring

private lemma sum_inv_abs_sub_le (j₀ : ℤ) (M : ℕ)
    (S : Finset ℤ) (hS : ∀ j ∈ S, j ≠ j₀ ∧ |j - j₀| ≤ (M : ℤ)) :
    ∑ j ∈ S, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ ≤ 2 * (1 + Real.log ((M : ℝ) + 1)) := by
  let Sp : Finset ℤ := S.filter (fun j ↦ j₀ < j)
  let Sn : Finset ℤ := S.filter (fun j ↦ j < j₀)
  have hunion : S = Sp ∪ Sn := by
    ext j
    simp only [Sp, Sn, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_or_gt_of_ne (hS j hj).1 with hlt | hgt
    · exact Or.inr ⟨hj, hlt⟩
    · exact Or.inl ⟨hj, hgt⟩
  have hdisj : Disjoint Sp Sn :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  have hp_le : ∑ j ∈ Sp, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ ≤ 1 + Real.log ((M : ℝ) + 1) := by
    let φ : ℤ → ℕ := fun j ↦ Int.toNat (j - j₀)
    have hφ_inj : Set.InjOn φ Sp := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      dsimp only [φ] at heq
      omega
    have hφ_mem : Sp.image φ ⊆ Finset.Icc 1 M := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hjS, hgt⟩ := Finset.mem_filter.mp hj
      have hle := (hS j hjS).2
      rw [Finset.mem_Icc]
      dsimp only [φ]
      rw [abs_of_pos (by omega : 0 < j - j₀)] at hle
      omega
    have hsum_eq : ∑ j ∈ Sp, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ = ∑ k ∈ Sp.image φ, (k : ℝ)⁻¹ := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hgt := (Finset.mem_filter.mp hj).2
      have hcast : ((φ j : ℕ) : ℝ) = (j : ℝ) - (j₀ : ℝ) := by
        dsimp only [φ]
        have h1 : (Int.toNat (j - j₀) : ℤ) = j - j₀ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast, abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
    rw [hsum_eq]
    calc ∑ k ∈ Sp.image φ, (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ ↦ by positivity
      _ = (harmonic M : ℝ) := by
          simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
      _ ≤ 1 + Real.log ((M : ℝ) + 1) := by
          by_cases hM0 : M = 0
          · subst hM0; simp
          · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
            linarith [Real.log_le_log hM_pos (by linarith : (M : ℝ) ≤ (M : ℝ) + 1)]
  have hn_le : ∑ j ∈ Sn, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ ≤ 1 + Real.log ((M : ℝ) + 1) := by
    let φ : ℤ → ℕ := fun j ↦ Int.toNat (j₀ - j)
    have hφ_inj : Set.InjOn φ Sn := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      dsimp only [φ] at heq
      omega
    have hφ_mem : Sn.image φ ⊆ Finset.Icc 1 M := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp hj
      have hle := (hS j hjS).2
      rw [Finset.mem_Icc]
      dsimp only [φ]
      rw [abs_of_neg (by omega : j - j₀ < 0)] at hle
      omega
    have hsum_eq : ∑ j ∈ Sn, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ = ∑ k ∈ Sn.image φ, (k : ℝ)⁻¹ := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt := (Finset.mem_filter.mp hj).2
      have hcast : ((φ j : ℕ) : ℝ) = (j₀ : ℝ) - (j : ℝ) := by
        dsimp only [φ]
        have h1 : (Int.toNat (j₀ - j) : ℤ) = j₀ - j := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast, abs_sub_comm (j : ℝ) (j₀ : ℝ), abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))]
    rw [hsum_eq]
    calc ∑ k ∈ Sn.image φ, (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ ↦ by positivity
      _ = (harmonic M : ℝ) := by
          simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
      _ ≤ 1 + Real.log ((M : ℝ) + 1) := by
          by_cases hM0 : M = 0
          · subst hM0; simp
          · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
            linarith [Real.log_le_log hM_pos (by linarith : (M : ℝ) ≤ (M : ℝ) + 1)]
  rw [hunion, Finset.sum_union hdisj]
  linarith

private lemma sum_inv_sq_gt_le {R : ℝ} (hR : 1 ≤ R) (S : Finset ℤ)
    (hS : ∀ j ∈ S, 2 * R < |(j : ℝ)|) :
    ∑ j ∈ S, (|(j : ℝ)| ^ 2)⁻¹ ≤ 4 / R := by
  let k : ℕ := Nat.floor (2 * R)
  have hk_pos : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_gt : (k : ℝ) + 1 > 2 * R := Nat.lt_floor_add_one (2 * R)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ∈ S, |(j : ℝ)| < (N : ℝ) := by
    let B : ℝ := if h : S.Nonempty then S.sup' h (fun j ↦ |(j : ℝ)|) else 0
    refine ⟨Nat.ceil B + 1, fun j hj ↦ ?_⟩
    have hle : |(j : ℝ)| ≤ B := by
      dsimp only [B]
      split_ifs with hne
      · exact Finset.le_sup' (fun i : ℤ ↦ |(i : ℝ)|) hj
      · exact absurd ⟨j, hj⟩ hne
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    push_cast; linarith
  let Sp : Finset ℤ := S.filter (fun j ↦ 0 < j)
  let Sn : Finset ℤ := S.filter (fun j ↦ j < 0)
  have hunion : S = Sp ∪ Sn := by
    ext j
    simp only [Sp, Sn, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hne : j ≠ 0 := by
      intro h0; subst h0; have := hS 0 hj; simp at this; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hj, hlt⟩
    · exact Or.inl ⟨hj, hgt⟩
  have hdisj : Disjoint Sp Sn :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  have hp_le : ∑ j ∈ Sp, (|(j : ℝ)| ^ 2)⁻¹ ≤ 2 / R := by
    let φ : ℤ → ℕ := Int.toNat
    have hφ_inj : Set.InjOn φ Sp := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      dsimp only [φ] at heq; omega
    have hφ_mem : Sp.image φ ⊆ Finset.Ioo k N := fun m hm ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hjS, hgt⟩ := Finset.mem_filter.mp hj
      have hcast : ((φ j : ℕ) : ℝ) = |(j : ℝ)| := by
        dsimp only [φ]
        rw [abs_of_pos (by exact_mod_cast hgt)]
        exact_mod_cast Int.toNat_of_nonneg hgt.le
      have h1 : (k : ℝ) < ((φ j : ℕ) : ℝ) :=
        (Nat.floor_le (by positivity)).trans_lt (by rw [hcast]; exact hS j hjS)
      have h2 : ((φ j : ℕ) : ℝ) < (N : ℝ) := by rw [hcast]; exact hN j hjS
      exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hsum_eq : ∑ j ∈ Sp, (|(j : ℝ)| ^ 2)⁻¹ = ∑ m ∈ Sp.image φ, ((m : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hgt := (Finset.mem_filter.mp hj).2
      have hcast : ((φ j : ℕ) : ℝ) = |(j : ℝ)| := by
        dsimp only [φ]
        rw [abs_of_pos (by exact_mod_cast hgt)]
        exact_mod_cast Int.toNat_of_nonneg hgt.le
      rw [hcast]
    rw [hsum_eq]
    calc ∑ m ∈ Sp.image φ, ((m : ℝ) ^ 2)⁻¹
        ≤ ∑ m ∈ Finset.Ioo k N, ((m : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((k : ℝ) + 1) := sum_Ioo_inv_sq_le k N
      _ ≤ 2 / R := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hn_le : ∑ j ∈ Sn, (|(j : ℝ)| ^ 2)⁻¹ ≤ 2 / R := by
    let φ : ℤ → ℕ := fun j ↦ Int.toNat (-j)
    have hφ_inj : Set.InjOn φ Sn := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      dsimp only [φ] at heq; omega
    have hφ_mem : Sn.image φ ⊆ Finset.Ioo k N := fun m hm ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp hj
      have hcast : ((φ j : ℕ) : ℝ) = |(j : ℝ)| := by
        dsimp only [φ]
        rw [abs_of_neg (by exact_mod_cast hlt), ← Int.cast_neg]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h1 : (k : ℝ) < ((φ j : ℕ) : ℝ) :=
        (Nat.floor_le (by positivity)).trans_lt (by rw [hcast]; exact hS j hjS)
      have h2 : ((φ j : ℕ) : ℝ) < (N : ℝ) := by rw [hcast]; exact hN j hjS
      exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hsum_eq : ∑ j ∈ Sn, (|(j : ℝ)| ^ 2)⁻¹ = ∑ m ∈ Sn.image φ, ((m : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt := (Finset.mem_filter.mp hj).2
      have hcast : ((φ j : ℕ) : ℝ) = |(j : ℝ)| := by
        dsimp only [φ]
        rw [abs_of_neg (by exact_mod_cast hlt), ← Int.cast_neg]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hcast]
    rw [hsum_eq]
    calc ∑ m ∈ Sn.image φ, ((m : ℝ) ^ 2)⁻¹
        ≤ ∑ m ∈ Finset.Ioo k N, ((m : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((k : ℝ) + 1) := sum_Ioo_inv_sq_le k N
      _ ≤ 2 / R := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [hunion, Finset.sum_union hdisj, show (4 : ℝ) / R = 2 / R + 2 / R by ring]
  exact add_le_add hp_le hn_le

private lemma finset_prod_pair_eq_symmetric {N : ℕ} (f : ℤ → ℂ) :
    ∏ k ∈ Finset.range N, (f ((k : ℤ) + 1) * f (-((k : ℤ) + 1))) =
      ∏ j ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, f j := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    let S₁ : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
    have hmem_p : ((n : ℤ) + 1) ∉ S₁ := by
      simp only [S₁, Finset.mem_erase, Finset.mem_Icc]; omega
    have hmem_n : (-((n : ℤ) + 1)) ∉ insert ((n : ℤ) + 1) S₁ := by
      simp only [S₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
    have hEq : (Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).erase 0 =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) S₁) := by
      ext j
      simp only [S₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    rw [hEq, Finset.prod_insert hmem_n, Finset.prod_insert hmem_p]
    ring

private lemma canonicalProduct_exterior_ratio_bound {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (K₀ : ℕ)
    (hK₀_ge2 : 2 ≤ K₀) {d : ℤ → ℝ} (hdev : ∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀)
    (hd_ne : ∀ j : ℤ, j ≠ 0 → d j ≠ 0)
    (hd_half : ∀ j : ℤ, (K₀ : ℝ) < |(j : ℝ)| → |(j : ℝ)| / 2 ≤ |d j|)
    {w : ℂ} (hw_gt : 2 * (K₀ : ℝ) + 2 < ‖w‖) (j₀ : ℤ) (hj₀_re : |w.re - (j₀ : ℝ)| ≤ 1 / 2)
    (R_S : Finset ℤ) (hRS : ∀ j ∈ R_S, (K₀ : ℤ) < |j| ∧ j ≠ j₀) :
    ‖∏ j ∈ R_S, ((1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)))‖ ≤
      Real.exp (56 * L₀) * 6 ^ Nat.ceil (24 * L₀) * (1 + ‖w‖) ^ Nat.ceil (24 * L₀) := by
  have hw_ge6 : 6 ≤ ‖w‖ := by
    have : (2 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_ge2
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hj_sub_w_ge : ∀ j : ℤ, j ≠ j₀ →
      (1 / 2 : ℝ) * |(j : ℝ) - (j₀ : ℝ)| ≤ ‖(j : ℂ) - w‖ := fun j hj ↦ by
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    have hre : |(j : ℝ) - w.re| ≥ |(j : ℝ) - (j₀ : ℝ)| - |w.re - (j₀ : ℝ)| := by
      have heq : (j : ℝ) - (j₀ : ℝ) = ((j : ℝ) - w.re) + (w.re - (j₀ : ℝ)) := by ring
      have htri := abs_add_le ((j : ℝ) - w.re) (w.re - (j₀ : ℝ))
      rw [← heq] at htri
      linarith
    calc (1 / 2 : ℝ) * |(j : ℝ) - (j₀ : ℝ)|
        ≤ |(j : ℝ) - (j₀ : ℝ)| - 1 / 2 := by linarith
      _ ≤ |(j : ℝ) - (j₀ : ℝ)| - |w.re - (j₀ : ℝ)| := by linarith
      _ ≤ |(j : ℝ) - w.re| := hre
      _ = |((j : ℂ) - w).re| := by simp
      _ ≤ ‖(j : ℂ) - w‖ := Complex.abs_re_le_norm _
  have hratio_factor : ∀ j ∈ R_S,
      ‖(1 - w / (d j : ℂ)) / (1 - w / (j : ℂ))‖ ≤
        Real.exp (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) := fun j hj ↦ by
    obtain ⟨hjK, hj_ne_j₀⟩ := hRS j hj
    have hj_ne0 : j ≠ 0 := by
      intro h0; subst h0; simp at hjK; omega
    have hj_c : (j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj_ne0
    have hdj_c : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_ne j hj_ne0)
    have hsub_ne : (j : ℂ) - w ≠ 0 := by
      have hge := hj_sub_w_ge j hj_ne_j₀
      have h1 : (1 : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj_ne_j₀)
      exact norm_ne_zero_iff.mp (by linarith)
    have hid : (1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)) =
        1 + (((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w)) := by
      push_cast; field_simp [hdj_c, hj_c, hsub_ne]; ring
    have hj_gt_real : (K₀ : ℝ) < |(j : ℝ)| := by exact_mod_cast hjK
    have hdj_ge : |(j : ℝ)| / 2 ≤ |d j| := hd_half j hj_gt_real
    have hjw_pos : 0 < ‖(j : ℂ) - w‖ := norm_pos_iff.mpr hsub_ne
    have hj_abs_pos : 0 < |(j : ℝ)| := by positivity
    have hterm_le : ‖(((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w))‖ ≤
        2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc |d j - (j : ℝ)| * ‖w‖ / (|d j| * ‖(j : ℂ) - w‖)
          ≤ (L₀ * ‖w‖) / ((|(j : ℝ)| / 2) * ‖(j : ℂ) - w‖) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (hdev j hj_ne0) (norm_nonneg w))
              (by positivity)
              (mul_le_mul_of_nonneg_right hdj_ge hjw_pos.le)
        _ = 2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) := by
            field_simp [hj_abs_pos.ne', hjw_pos.ne']
    rw [hid]
    have htri : ‖(1 : ℂ) + (((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w))‖ ≤
        1 + ‖(((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w))‖ := by
      rw [← norm_one (α := ℂ)]
      exact norm_add_le 1 _
    calc ‖(1 : ℂ) + (((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w))‖
        ≤ 1 + ‖(((d j - (j : ℝ) : ℝ) : ℂ) * w) / ((d j : ℂ) * ((j : ℂ) - w))‖ := htri
      _ ≤ 1 + 2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) := by linarith
      _ ≤ Real.exp (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) := by
          linarith [Real.add_one_le_exp (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))]
  let S₁ : Finset ℤ := R_S.filter (fun j ↦ |(j : ℝ)| ≤ ‖w‖ / 2)
  let S₂ : Finset ℤ := R_S.filter (fun j ↦ ‖w‖ / 2 < |(j : ℝ)| ∧ |(j : ℝ)| ≤ 2 * ‖w‖)
  let S₃ : Finset ℤ := R_S.filter (fun j ↦ 2 * ‖w‖ < |(j : ℝ)|)
  have hdisj123 : Disjoint S₁ (S₂ ∪ S₃) :=
    Finset.disjoint_left.mpr fun j h1 h23 ↦ by
      have hle1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h23 with h2 | h3
      · linarith [(Finset.mem_filter.mp h2).2.1]
      · linarith [(Finset.mem_filter.mp h3).2]
  have hdisj23 : Disjoint S₂ S₃ :=
    Finset.disjoint_left.mpr fun j h2 h3 ↦ by
      linarith [(Finset.mem_filter.mp h2).2.2, (Finset.mem_filter.mp h3).2]
  have hcov : R_S = S₁ ∪ (S₂ ∪ S₃) := by
    ext j
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ ?_, fun h ↦ ?_⟩
    · by_cases h1 : |(j : ℝ)| ≤ ‖w‖ / 2
      · exact Or.inl ⟨hj, h1⟩
      · push Not at h1
        by_cases h2 : |(j : ℝ)| ≤ 2 * ‖w‖
        · exact Or.inr (Or.inl ⟨hj, h1, h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr ⟨hj, h2⟩)
    · rcases h with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> exact hj
  have hle_split : ∑ j ∈ R_S, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) =
      (∑ j ∈ S₁, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))) +
      (∑ j ∈ S₂, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))) +
      (∑ j ∈ S₃, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))) := by
    rw [hcov, Finset.sum_union hdisj123, Finset.sum_union hdisj23]
    ring
  let M₁ : ℕ := Nat.ceil ‖w‖
  have hS₁_le : ∑ j ∈ S₁, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) ≤
      4 * (1 + Real.log ((M₁ : ℝ) + 1)) := by
    have hterm1 : ∀ j ∈ S₁, ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) ≤ 2 * (|(j : ℝ) - (0 : ℝ)|)⁻¹ :=
      fun j hj ↦ by
        obtain ⟨hjR, hj_le⟩ := Finset.mem_filter.mp hj
        have hj_gt := (hRS j hjR).1
        have hj_ne0 : j ≠ 0 := by intro h0; subst h0; simp at hj_gt; omega
        have hj_pos : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj_ne0)
        have hjw : ‖w‖ / 2 ≤ ‖(j : ℂ) - w‖ := by
          have htri := norm_sub_norm_le w (j : ℂ)
          have hj_norm : ‖(j : ℂ)‖ = |(j : ℝ)| := by simp
          rw [hj_norm, norm_sub_rev] at htri
          linarith
        rw [sub_zero]
        calc ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)
            ≤ ‖w‖ / (|(j : ℝ)| * (‖w‖ / 2)) :=
              div_le_div_of_nonneg_left hw_pos.le (by positivity)
                (mul_le_mul_of_nonneg_left hjw hj_pos.le)
          _ = 2 * |(j : ℝ)|⁻¹ := by field_simp [hj_pos.ne', hw_pos.ne']
    calc ∑ j ∈ S₁, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))
        ≤ ∑ j ∈ S₁, 2 * (|(j : ℝ) - (0 : ℝ)|)⁻¹ := Finset.sum_le_sum hterm1
      _ = 2 * ∑ j ∈ S₁, (|(j : ℝ) - ((0 : ℤ) : ℝ)|)⁻¹ := by
          rw [Int.cast_zero, ← Finset.mul_sum]
      _ ≤ 2 * (2 * (1 + Real.log ((M₁ : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_abs_sub_le 0 M₁ S₁ fun j hj ↦ ?_)
            (by norm_num)
          obtain ⟨hjR, hj_le⟩ := Finset.mem_filter.mp hj
          have hj_gt := (hRS j hjR).1
          have hj_ne0 : j ≠ 0 := by intro h0; subst h0; simp at hj_gt; omega
          have hceil : |(j : ℝ)| ≤ (M₁ : ℝ) := by linarith [Nat.le_ceil ‖w‖]
          refine ⟨hj_ne0, ?_⟩; rw [sub_zero]; exact_mod_cast hceil
      _ = 4 * (1 + Real.log ((M₁ : ℝ) + 1)) := by ring
  let M₂ : ℕ := Nat.ceil (3 * ‖w‖ + 1)
  have hS₂_le : ∑ j ∈ S₂, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) ≤
      8 * (1 + Real.log ((M₂ : ℝ) + 1)) := by
    have hterm2 : ∀ j ∈ S₂,
        ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) ≤ 4 * (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ := fun j hj ↦ by
      obtain ⟨hjR, hj_gt, _⟩ := Finset.mem_filter.mp hj
      have hj_nej₀ : j ≠ j₀ := (hRS j hjR).2
      have hj_sub_pos : 0 < |(j : ℝ) - (j₀ : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (Int.cast_injective.ne hj_nej₀))
      have hjw := hj_sub_w_ge j hj_nej₀
      calc ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)
          ≤ ‖w‖ / ((‖w‖ / 2) * ((1 / 2) * |(j : ℝ) - (j₀ : ℝ)|)) :=
            div_le_div_of_nonneg_left hw_pos.le (by positivity)
              (mul_le_mul hj_gt.le hjw (by positivity) (by positivity))
        _ = 4 * (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ := by
            field_simp [hj_sub_pos.ne', hw_pos.ne']; ring
    calc ∑ j ∈ S₂, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))
        ≤ ∑ j ∈ S₂, 4 * (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ := Finset.sum_le_sum hterm2
      _ = 4 * ∑ j ∈ S₂, (|(j : ℝ) - (j₀ : ℝ)|)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 4 * (2 * (1 + Real.log ((M₂ : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_abs_sub_le j₀ M₂ S₂ fun j hj ↦ ?_)
            (by norm_num)
          obtain ⟨hjR, _, hj_le⟩ := Finset.mem_filter.mp hj
          refine ⟨(hRS j hjR).2, ?_⟩
          have hj₀_abs : |(j₀ : ℝ)| ≤ ‖w‖ + 1 / 2 := by
            calc |(j₀ : ℝ)| = |w.re - (w.re - (j₀ : ℝ))| := by ring_nf
              _ ≤ |w.re| + |w.re - (j₀ : ℝ)| := abs_sub _ _
              _ ≤ ‖w‖ + 1 / 2 := add_le_add (Complex.abs_re_le_norm w) hj₀_re
          have hdiff_le : |(j : ℝ) - (j₀ : ℝ)| ≤ (M₂ : ℝ) := by
            have h1 : |(j : ℝ) - (j₀ : ℝ)| ≤ |(j : ℝ)| + |(j₀ : ℝ)| := abs_sub _ _
            have h2 : 3 * ‖w‖ + 1 ≤ (M₂ : ℝ) := Nat.le_ceil _
            linarith
          exact_mod_cast hdiff_le
      _ = 8 * (1 + Real.log ((M₂ : ℝ) + 1)) := by ring
  have hS₃_le : ∑ j ∈ S₃, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) ≤ 8 := by
    have hterm3 : ∀ j ∈ S₃,
        ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖) ≤ 2 * ‖w‖ * (|(j : ℝ)| ^ 2)⁻¹ := fun j hj ↦ by
      obtain ⟨_, hj_gt⟩ := Finset.mem_filter.mp hj
      have hj_pos : 0 < |(j : ℝ)| := by linarith
      have hjw : |(j : ℝ)| / 2 ≤ ‖(j : ℂ) - w‖ := by
        have htri := norm_sub_norm_le (j : ℂ) w
        have hj_norm : ‖(j : ℂ)‖ = |(j : ℝ)| := by simp
        rw [hj_norm] at htri
        linarith
      calc ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)
          ≤ ‖w‖ / (|(j : ℝ)| * (|(j : ℝ)| / 2)) :=
            div_le_div_of_nonneg_left hw_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left hjw hj_pos.le)
        _ = 2 * ‖w‖ * (|(j : ℝ)| ^ 2)⁻¹ := by field_simp [hj_pos.ne']
    calc ∑ j ∈ S₃, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))
        ≤ ∑ j ∈ S₃, 2 * ‖w‖ * (|(j : ℝ)| ^ 2)⁻¹ := Finset.sum_le_sum hterm3
      _ = 2 * ‖w‖ * ∑ j ∈ S₃, (|(j : ℝ)| ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 2 * ‖w‖ * (4 / ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (sum_inv_sq_gt_le (by linarith) S₃ fun j hj ↦ (Finset.mem_filter.mp hj).2)
            (by positivity)
      _ = 8 := by field_simp [hw_pos.ne']; ring
  have hM₁_bd : (M₁ : ℝ) + 1 ≤ 6 * (1 + ‖w‖) := by
    have hc : (M₁ : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one hw_pos.le; linarith
  have hM₂_bd : (M₂ : ℝ) + 1 ≤ 6 * (1 + ‖w‖) := by
    have hc : (M₂ : ℝ) < (3 * ‖w‖ + 1) + 1 := Nat.ceil_lt_add_one (by positivity); linarith
  have hlog1 : Real.log ((M₁ : ℝ) + 1) ≤ Real.log (6 * (1 + ‖w‖)) :=
    Real.log_le_log (by positivity) hM₁_bd
  have hlog2 : Real.log ((M₂ : ℝ) + 1) ≤ Real.log (6 * (1 + ‖w‖)) :=
    Real.log_le_log (by positivity) hM₂_bd
  have hsum_inner : ∑ j ∈ R_S, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) ≤
      28 + 12 * Real.log (6 * (1 + ‖w‖)) := by linarith
  have hsum_exp : ∑ j ∈ R_S, (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) ≤
      56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖)) := by
    calc ∑ j ∈ R_S, (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))
        = 2 * L₀ * ∑ j ∈ R_S, (‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * L₀ * (28 + 12 * Real.log (6 * (1 + ‖w‖))) :=
          mul_le_mul_of_nonneg_left hsum_inner (by positivity)
      _ = 56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖)) := by ring
  let E_exp : ℕ := Nat.ceil (24 * L₀)
  have hexp_log_bd :
      Real.exp (56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖))) ≤
        Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp := by
    have h6w : 1 ≤ 6 * (1 + ‖w‖) := by linarith
    have hlog_nn : 0 ≤ Real.log (6 * (1 + ‖w‖)) := Real.log_nonneg h6w
    have hceil : 24 * L₀ ≤ (E_exp : ℝ) := Nat.le_ceil _
    have hlin : 56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖)) ≤
        56 * L₀ + (E_exp : ℝ) * Real.log (6 * (1 + ‖w‖)) := by
      nlinarith
    calc Real.exp (56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖)))
        ≤ Real.exp (56 * L₀ + (E_exp : ℝ) * Real.log (6 * (1 + ‖w‖))) :=
          Real.exp_le_exp.mpr hlin
      _ = Real.exp (56 * L₀) * Real.exp (Real.log ((6 * (1 + ‖w‖)) ^ E_exp)) := by
          rw [Real.exp_add, Real.log_pow]
      _ = Real.exp (56 * L₀) * (6 * (1 + ‖w‖)) ^ E_exp := by
          rw [Real.exp_log (by positivity)]
      _ = Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp := by
          rw [mul_pow]; ring
  rw [norm_prod]
  calc ∏ j ∈ R_S, ‖(1 - w / (d j : ℂ)) / (1 - w / (j : ℂ))‖
      ≤ ∏ j ∈ R_S, Real.exp (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hratio_factor
    _ = Real.exp (∑ j ∈ R_S, (2 * L₀ * ‖w‖ / (|(j : ℝ)| * ‖(j : ℂ) - w‖))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (56 * L₀ + 24 * L₀ * Real.log (6 * (1 + ‖w‖))) :=
        Real.exp_le_exp.mpr hsum_exp
    _ ≤ Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp := hexp_log_bd

private lemma canonicalProduct_exterior_away_bound {α₀ L₀ : ℝ} (hα₀ : 0 < α₀) (hL₀ : 0 ≤ L₀)
    (K₀ : ℕ) (hK₀_ge2 : 2 ≤ K₀) {d : ℤ → ℝ}
    (hsep : ∀ j : ℤ, j ≠ 0 → α₀ ≤ |d j|)
    (hdev : ∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀)
    (hd_ne : ∀ j : ℤ, j ≠ 0 → d j ≠ 0)
    (hd_half : ∀ j : ℤ, (K₀ : ℝ) < |(j : ℝ)| → |(j : ℝ)| / 2 ≤ |d j|)
    {w : ℂ} (hw_gt : 2 * (K₀ : ℝ) + 2 < ‖w‖)
    (hw_neq : w ≠ (Int.floor (w.re + 1 / 2) : ℂ)) :
    ‖canonicalProduct d w‖ ≤
      (2 * (1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ Nat.ceil (24 * L₀)) *
        (1 + ‖w‖) ^ (2 * K₀ + 1 + Nat.ceil (24 * L₀)) * Real.exp (Real.pi * |w.im|) := by
  let E_exp : ℕ := Nat.ceil (24 * L₀)
  let M : ℕ := 2 * K₀ + 1 + E_exp
  have hw_ge6 : 6 ≤ ‖w‖ := by
    have : (2 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_ge2
    linarith
  have hw_ne0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set j₀ : ℤ := Int.floor (w.re + 1 / 2)
  have hj₀_re : |w.re - (j₀ : ℝ)| ≤ 1 / 2 := by
    have h1 : (j₀ : ℝ) ≤ w.re + 1 / 2 := Int.floor_le (w.re + 1 / 2)
    have h2 : w.re + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (w.re + 1 / 2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hj_ne_w_of_ne_j₀ : ∀ j : ℤ, j ≠ j₀ → w ≠ (j : ℂ) := fun j hj hweq ↦ by
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    have hre_sub : |(j : ℝ) - (j₀ : ℝ)| ≤ |(j : ℝ) - w.re| + |w.re - (j₀ : ℝ)| := by
      have heq : (j : ℝ) - (j₀ : ℝ) = ((j : ℝ) - w.re) + (w.re - (j₀ : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    have hj_re : (j : ℝ) = w.re := by simpa using (congrArg Complex.re hweq).symm
    have hle1 : |(j : ℝ) - w.re| = 0 := by rw [hj_re, sub_self, abs_zero]
    linarith
  have hA_den_ge1 : ∀ j : ℤ, j ≠ 0 → |j| ≤ (K₀ : ℤ) → 1 ≤ ‖(1 : ℂ) - w / (j : ℂ)‖ :=
    fun j hj hjk ↦ by
      have hj_abs : |(j : ℝ)| ≤ K₀ := by exact_mod_cast hjk
      have hj_pos : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
      have hquot : 2 ≤ ‖w / (j : ℂ)‖ := by
        rw [norm_div, Complex.norm_intCast, le_div_iff₀ hj_pos]
        linarith
      have htri : ‖w / (j : ℂ)‖ - 1 ≤ ‖(1 : ℂ) - w / (j : ℂ)‖ := by
        have := norm_sub_norm_le (w / (j : ℂ)) (1 : ℂ)
        rwa [norm_one, norm_sub_rev] at this
      linarith
  have hA_num_le : ∀ j : ℤ, j ≠ 0 → ‖(1 : ℂ) - w / (d j : ℂ)‖ ≤ (1 + α₀⁻¹) * (1 + ‖w‖) :=
    fun j hj ↦ by
      have hdj_inv : |d j|⁻¹ ≤ α₀⁻¹ := inv_anti₀ hα₀ (hsep j hj)
      have h1 : ‖(1 : ℂ) - w / (d j : ℂ)‖ ≤ 1 + ‖w‖ * |d j|⁻¹ := by
        have htri := norm_sub_le (1 : ℂ) (w / (d j : ℂ))
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv] at htri
        exact htri
      have h2 : ‖w‖ * |d j|⁻¹ ≤ ‖w‖ * α₀⁻¹ := mul_le_mul_of_nonneg_left hdj_inv (norm_nonneg w)
      have h3 : 1 + ‖w‖ * α₀⁻¹ ≤ (1 + α₀⁻¹) * (1 + ‖w‖) := by
        nlinarith [norm_nonneg w, inv_pos.mpr hα₀]
      linarith
  have heuler_pair : ∀ k : ℕ, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2) =
      (1 - w / (((k : ℤ) + 1 : ℤ) : ℂ)) * (1 - w / ((-((k : ℤ) + 1) : ℤ) : ℂ)) := fun k ↦ by
    have hk0 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    push_cast; field_simp [hk0]; ring
  have hpow_M : (1 + ‖w‖) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ E_exp = (1 + ‖w‖) ^ M :=
    (pow_add (1 + ‖w‖) (2 * K₀ + 1) E_exp).symm
  by_cases hj₀_small : |j₀| ≤ (K₀ : ℤ)
  · -- Subcase a: |j₀| ≤ K₀
    have hpartial : ∀ N : ℕ, K₀ < N →
        ‖∏ k ∈ Finset.range N, canonicalPairFactor d k w‖ ≤
          ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
            (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
            ‖∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)‖ := fun N hN ↦ by
      let I_N : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
      let A_set : Finset ℤ := (Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).erase 0
      let R_N : Finset ℤ := I_N \ A_set
      have hA_sub : A_set ⊆ I_N := fun j hj ↦ by
        simp only [A_set, I_N, Finset.mem_erase, Finset.mem_Icc] at hj ⊢
        omega
      have hRN_props : ∀ j ∈ R_N, (K₀ : ℤ) < |j| ∧ j ≠ j₀ := fun j hj ↦ by
        simp only [R_N, I_N, A_set, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc] at hj
        have hgt : (K₀ : ℤ) < |j| := by
          by_contra hle; push Not at hle
          obtain ⟨h_ne0, h_le_N⟩ := hj.1
          exact hj.2 ⟨h_ne0, abs_le.mp hle⟩
        refine ⟨hgt, fun heq ↦ ?_⟩
        subst heq
        linarith [show (j₀ : ℤ) ≤ K₀ by linarith [abs_le.mp hj₀_small],
          show -(K₀ : ℤ) ≤ j₀ by linarith [abs_le.mp hj₀_small], hgt]
      have hnum_eq : ∏ k ∈ Finset.range N, canonicalPairFactor d k w =
          (∏ j ∈ A_set, (1 - w / (d j : ℂ))) * ∏ j ∈ R_N, (1 - w / (d j : ℂ)) := by
        dsimp only [canonicalPairFactor]
        rw [finset_prod_pair_eq_symmetric (fun j ↦ 1 - w / (d j : ℂ)),
          ← Finset.prod_sdiff hA_sub, mul_comm]
      have hden_eq : ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2) =
          (∏ j ∈ A_set, (1 - w / (j : ℂ))) * ∏ j ∈ R_N, (1 - w / (j : ℂ)) := by
        simp_rw [heuler_pair]
        rw [finset_prod_pair_eq_symmetric (fun j ↦ 1 - w / (j : ℂ)),
          ← Finset.prod_sdiff hA_sub, mul_comm]
      have hRN_den_ne : ∀ j ∈ R_N, (1 : ℂ) - w / (j : ℂ) ≠ 0 := fun j hj h0 ↦ by
        have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset hj)).1
        have hweq : w / (j : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        exact hj_ne_w_of_ne_j₀ j (hRN_props j hj).2
          ((div_eq_one_iff_eq (Int.cast_ne_zero.mpr hj_ne0)).mp hweq)
      have hRN_prod : ∏ j ∈ R_N, (1 - w / (d j : ℂ)) =
          (∏ j ∈ R_N, ((1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)))) *
            ∏ j ∈ R_N, (1 - w / (j : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j hj ↦ (div_mul_cancel₀ _ (hRN_den_ne j hj)).symm
      have hcard_A : A_set.card = 2 * K₀ := by
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ) := by
          rw [Finset.mem_Icc]; omega
        rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]; omega
      have hA_num_prod : ‖∏ j ∈ A_set, (1 - w / (d j : ℂ))‖ ≤
          (1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1) := by
        rw [norm_prod]
        calc ∏ j ∈ A_set, ‖(1 : ℂ) - w / (d j : ℂ)‖
            ≤ ∏ _ ∈ A_set, ((1 + α₀⁻¹) * (1 + ‖w‖)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
                hA_num_le j (Finset.mem_erase.mp hj).1
          _ = ((1 + α₀⁻¹) * (1 + ‖w‖)) ^ (2 * K₀) := by rw [Finset.prod_const, hcard_A]
          _ ≤ ((1 + α₀⁻¹) * (1 + ‖w‖)) ^ (2 * K₀ + 1) :=
              pow_le_pow_right₀ (by nlinarith [norm_nonneg w, inv_pos.mpr hα₀]) (Nat.le_succ _)
          _ = (1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1) := mul_pow _ _ _
      have hA_den_prod : 1 ≤ ‖∏ j ∈ A_set, (1 - w / (j : ℂ))‖ := by
        rw [norm_prod]
        calc (1 : ℝ) = ∏ _ ∈ A_set, (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ A_set, ‖(1 : ℂ) - w / (j : ℂ)‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦ by
                have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
                exact hA_den_ge1 j (Finset.mem_erase.mp hj).1 (abs_le.mpr hmem)
      have hRN_ratio_prod := canonicalProduct_exterior_ratio_bound hL₀ K₀ hK₀_ge2 hdev hd_ne
        hd_half hw_gt j₀ hj₀_re R_N hRN_props
      rw [hnum_eq, hRN_prod, hden_eq, norm_mul, norm_mul, norm_mul]
      have hden_le : ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖ ≤
          ‖∏ j ∈ A_set, (1 - w / (j : ℂ))‖ * ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hA_den_prod
      calc ‖∏ j ∈ A_set, (1 - w / (d j : ℂ))‖ *
            (‖∏ j ∈ R_N, ((1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)))‖ *
              ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖)
          ≤ ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
              ((Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
                (‖∏ j ∈ A_set, (1 - w / (j : ℂ))‖ * ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖)) :=
            mul_le_mul hA_num_prod (mul_le_mul hRN_ratio_prod hden_le (norm_nonneg _)
              (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have htendL := (hasProd_canonicalProduct hL₀ hdev w).tendsto_prod_nat.norm
    have htendR := ((euler_sinc_tendsto w).norm).const_mul
      (((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
        (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp))
    have hlim := le_of_tendsto_of_tendsto htendL htendR
      (eventually_gt_atTop K₀ |>.mono hpartial)
    have hsinc_bd :
        ‖PaperLib.Complex.sinc ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      have him : |((Real.pi : ℂ) * w).im| = Real.pi * |w.im| := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos Real.pi_pos]
      simpa [him] using Complex.norm_sinc_le_exp_im ((Real.pi : ℂ) * w)
    calc ‖canonicalProduct d w‖
        ≤ ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
            (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
            Real.exp (Real.pi * |w.im|) :=
          hlim.trans (mul_le_mul_of_nonneg_left hsinc_bd (by positivity))
      _ ≤ (2 * (1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ E_exp) *
            (1 + ‖w‖) ^ M * Real.exp (Real.pi * |w.im|) := by
          rw [← hpow_M]
          have h12 : (1 : ℝ) ≤ 2 := by norm_num
          calc ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
                (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
                Real.exp (Real.pi * |w.im|)
              = 1 * ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ E_exp *
                  ((1 + ‖w‖) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ E_exp) * Real.exp (Real.pi * |w.im|)) :=
                by ring
            _ ≤ 2 * ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ E_exp *
                  ((1 + ‖w‖) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ E_exp) * Real.exp (Real.pi * |w.im|)) :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = _ := by ring
  · -- Subcase b: |j₀| > K₀
    have hj₀_gt : (K₀ : ℤ) < |j₀| := lt_of_not_ge hj₀_small
    have hj₀_ne0 : j₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hj₀_gt; omega
    let N₁ : ℕ := max K₀ (Int.natAbs j₀) + 1
    have h1_ne_j₀ : (1 : ℂ) - w / (j₀ : ℂ) ≠ 0 := by
      intro h0
      have hweq : w / (j₀ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      exact hw_neq ((div_eq_one_iff_eq (Int.cast_ne_zero.mpr hj₀_ne0)).mp hweq)
    have hpartial : ∀ N : ℕ, N₁ ≤ N →
        ‖∏ k ∈ Finset.range N, canonicalPairFactor d k w‖ ≤
          ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
            (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
            ‖(∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)) /
              (1 - w / (j₀ : ℂ))‖ := fun N hN ↦ by
      let I_N : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
      let K_set : Finset ℤ := (Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).erase 0
      let A_set : Finset ℤ := insert j₀ K_set
      let R_N : Finset ℤ := I_N \ A_set
      have hj₀_not_K : j₀ ∉ K_set := by
        intro hmem
        have hle := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hmem))
        exact absurd hle (not_le.mpr hj₀_gt)
      have hA_sub : A_set ⊆ I_N := fun j hj ↦ by
        simp only [A_set, K_set, I_N, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc] at hj ⊢
        have hN_gt : (Int.natAbs j₀ : ℤ) < (N : ℤ) := by
          have : Int.natAbs j₀ < N := lt_of_lt_of_le (by dsimp only [N₁]; omega) hN
          exact_mod_cast this
        have hN_K₀ : (K₀ : ℤ) < (N : ℤ) := by
          have : K₀ < N := lt_of_lt_of_le (by dsimp only [N₁]; omega) hN
          exact_mod_cast this
        rcases hj with rfl | ⟨hne0, h1, h2⟩
        · have hj₀_le_N : |j₀| ≤ (N : ℤ) := by
            have habs : |j₀| = (Int.natAbs j₀ : ℤ) := Int.abs_eq_natAbs j₀
            omega
          exact ⟨hj₀_ne0, abs_le.mp hj₀_le_N⟩
        · exact ⟨hne0, by omega, by omega⟩
      have hRN_props : ∀ j ∈ R_N, (K₀ : ℤ) < |j| ∧ j ≠ j₀ := fun j hj ↦ by
        simp only [R_N, I_N, A_set, K_set, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_Icc] at hj
        have hgt : (K₀ : ℤ) < |j| := by
          by_contra hle; push Not at hle
          obtain ⟨h_ne0, h_le_N⟩ := hj.1
          exact hj.2 (Or.inr ⟨h_ne0, abs_le.mp hle⟩)
        exact ⟨hgt, fun heq ↦ hj.2 (Or.inl heq)⟩
      have hnum_eq : ∏ k ∈ Finset.range N, canonicalPairFactor d k w =
          (∏ j ∈ A_set, (1 - w / (d j : ℂ))) * ∏ j ∈ R_N, (1 - w / (d j : ℂ)) := by
        dsimp only [canonicalPairFactor]
        rw [finset_prod_pair_eq_symmetric (fun j ↦ 1 - w / (d j : ℂ)),
          ← Finset.prod_sdiff hA_sub, mul_comm]
      have hden_eq : (∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2)) /
            (1 - w / (j₀ : ℂ)) =
          (∏ j ∈ K_set, (1 - w / (j : ℂ))) * ∏ j ∈ R_N, (1 - w / (j : ℂ)) := by
        simp_rw [heuler_pair]
        rw [finset_prod_pair_eq_symmetric (fun j ↦ 1 - w / (j : ℂ)),
          ← Finset.prod_sdiff hA_sub, mul_comm]
        dsimp only [A_set]
        rw [Finset.prod_insert hj₀_not_K, mul_assoc, mul_div_cancel_left₀ _ h1_ne_j₀]
      have hRN_den_ne : ∀ j ∈ R_N, (1 : ℂ) - w / (j : ℂ) ≠ 0 := fun j hj h0 ↦ by
        have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset hj)).1
        have hweq : w / (j : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        exact hj_ne_w_of_ne_j₀ j (hRN_props j hj).2
          ((div_eq_one_iff_eq (Int.cast_ne_zero.mpr hj_ne0)).mp hweq)
      have hRN_prod : ∏ j ∈ R_N, (1 - w / (d j : ℂ)) =
          (∏ j ∈ R_N, ((1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)))) *
            ∏ j ∈ R_N, (1 - w / (j : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j hj ↦ (div_mul_cancel₀ _ (hRN_den_ne j hj)).symm
      have hcard_A : A_set.card = 2 * K₀ + 1 := by
        dsimp only [A_set, K_set]
        rw [Finset.card_insert_of_notMem hj₀_not_K]
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ) := by
          rw [Finset.mem_Icc]; omega
        rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]; omega
      have hA_num_prod : ‖∏ j ∈ A_set, (1 - w / (d j : ℂ))‖ ≤
          (1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1) := by
        rw [norm_prod]
        calc ∏ j ∈ A_set, ‖(1 : ℂ) - w / (d j : ℂ)‖
            ≤ ∏ _ ∈ A_set, ((1 + α₀⁻¹) * (1 + ‖w‖)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
                hA_num_le j (Finset.mem_erase.mp (hA_sub hj)).1
          _ = ((1 + α₀⁻¹) * (1 + ‖w‖)) ^ (2 * K₀ + 1) := by rw [Finset.prod_const, hcard_A]
          _ = (1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1) := mul_pow _ _ _
      have hA_den_prod : 1 ≤ ‖∏ j ∈ K_set, (1 - w / (j : ℂ))‖ := by
        rw [norm_prod]
        calc (1 : ℝ) = ∏ _ ∈ K_set, (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ K_set, ‖(1 : ℂ) - w / (j : ℂ)‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦ by
                have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
                exact hA_den_ge1 j (Finset.mem_erase.mp hj).1 (abs_le.mpr hmem)
      have hRN_ratio_prod := canonicalProduct_exterior_ratio_bound hL₀ K₀ hK₀_ge2 hdev hd_ne
        hd_half hw_gt j₀ hj₀_re R_N hRN_props
      rw [hnum_eq, hRN_prod, hden_eq, norm_mul, norm_mul, norm_mul]
      have hden_le : ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖ ≤
          ‖∏ j ∈ K_set, (1 - w / (j : ℂ))‖ * ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hA_den_prod
      calc ‖∏ j ∈ A_set, (1 - w / (d j : ℂ))‖ *
            (‖∏ j ∈ R_N, ((1 - w / (d j : ℂ)) / (1 - w / (j : ℂ)))‖ *
              ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖)
          ≤ ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
              ((Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
                (‖∏ j ∈ K_set, (1 - w / (j : ℂ))‖ * ‖∏ j ∈ R_N, (1 - w / (j : ℂ))‖)) :=
            mul_le_mul hA_num_prod (mul_le_mul hRN_ratio_prod hden_le (norm_nonneg _)
              (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have htendL := (hasProd_canonicalProduct hL₀ hdev w).tendsto_prod_nat.norm
    have htendR := ((euler_sinc_omitting_int_tendsto hj₀_ne0 hw_ne0 hw_neq).norm).const_mul
      (((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
        (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp))
    have hlim := le_of_tendsto_of_tendsto htendL htendR
      (eventually_ge_atTop N₁ |>.mono hpartial)
    have hsinc_omit_bd :
        ‖(-1 : ℂ) ^ (j₀ + 1) * ((j₀ : ℂ) / w) *
            PaperLib.Complex.sinc ((Real.pi : ℂ) * (w - (j₀ : ℂ)))‖ ≤
          2 * Real.exp (Real.pi * |w.im|) := by
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_div,
        Complex.norm_intCast]
      have hj₀_div : |(j₀ : ℝ)| / ‖w‖ ≤ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < ‖w‖)]
        have hj₀_abs : |(j₀ : ℝ)| ≤ ‖w‖ + 1 / 2 := by
          calc |(j₀ : ℝ)| = |w.re - (w.re - (j₀ : ℝ))| := by ring_nf
            _ ≤ |w.re| + |w.re - (j₀ : ℝ)| := abs_sub _ _
            _ ≤ ‖w‖ + 1 / 2 := add_le_add (Complex.abs_re_le_norm w) hj₀_re
        linarith
      have hsinc_bd :
          ‖PaperLib.Complex.sinc ((Real.pi : ℂ) * (w - (j₀ : ℂ)))‖ ≤
            Real.exp (Real.pi * |w.im|) := by
        have him : |((Real.pi : ℂ) * (w - (j₀ : ℂ))).im| = Real.pi * |w.im| := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.sub_im, Complex.intCast_im, sub_zero, abs_mul, abs_of_pos Real.pi_pos]
        simpa [him] using Complex.norm_sinc_le_exp_im ((Real.pi : ℂ) * (w - (j₀ : ℂ)))
      exact mul_le_mul hj₀_div hsinc_bd (norm_nonneg _) (by positivity)
    calc ‖canonicalProduct d w‖
        ≤ ((1 + α₀⁻¹) ^ (2 * K₀ + 1) * (1 + ‖w‖) ^ (2 * K₀ + 1)) *
            (Real.exp (56 * L₀) * 6 ^ E_exp * (1 + ‖w‖) ^ E_exp) *
            (2 * Real.exp (Real.pi * |w.im|)) :=
          hlim.trans (mul_le_mul_of_nonneg_left hsinc_omit_bd (by positivity))
      _ = (2 * (1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ E_exp) *
            (1 + ‖w‖) ^ M * Real.exp (Real.pi * |w.im|) := by
          rw [← hpow_M]; ring

/-- **Uniform polynomial-times-exponential bound for centered canonical products**: given `α₀ > 0`
and `L₀ ≥ 0`, there exist `C₀ > 0` and `M : ℕ` depending only on `(α₀, L₀)` such that for every
offset sequence `d : ℤ → ℝ` with `α₀ ≤ |d j|` and `|d j - j| ≤ L₀` for all `j ≠ 0`,
`‖canonicalProduct d w‖ ≤ C₀ * (1 + ‖w‖) ^ M * Real.exp (Real.pi * |w.im|)` for all `w : ℂ`. -/
theorem exists_canonicalProduct_poly_exp_bound {α₀ L₀ : ℝ} (hα₀ : 0 < α₀) (hL₀ : 0 ≤ L₀) :
    ∃ (C₀ : ℝ) (M : ℕ), 0 < C₀ ∧
      ∀ d : ℤ → ℝ,
        (∀ j : ℤ, j ≠ 0 → α₀ ≤ |d j|) →
        (∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ L₀) →
        ∀ w : ℂ,
          ‖canonicalProduct d w‖ ≤
            C₀ * (1 + ‖w‖) ^ M * Real.exp (Real.pi * |w.im|) := by
  let K₀ : ℕ := Nat.ceil (2 * L₀) + 2
  have hK₀_ge2 : 2 ≤ K₀ := Nat.le_add_left 2 _
  let R₀ : ℝ := 2 * (K₀ : ℝ) + 2
  let B_tail : ℝ := 4 * (R₀ ^ 2 + 2 * L₀ * R₀) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ)
  let C_small : ℝ := (1 + R₀ / α₀) ^ (2 * K₀) * Real.exp B_tail
  have hC_small_pos : 0 < C_small := by
    dsimp only [C_small]
    have h1 : 0 < 1 + R₀ / α₀ := by positivity
    positivity
  let E_exp : ℕ := Nat.ceil (24 * L₀)
  let C_large : ℝ := 2 * (1 + α₀⁻¹) ^ (2 * K₀ + 1) * Real.exp (56 * L₀) * 6 ^ E_exp
  let C₀ : ℝ := max C_small C_large
  let M : ℕ := 2 * K₀ + 1 + E_exp
  refine ⟨C₀, M, lt_max_of_lt_left hC_small_pos, fun d hsep hdev w ↦ ?_⟩
  have hd_ne : ∀ j : ℤ, j ≠ 0 → d j ≠ 0 := fun j hj h0 ↦ by
    have := hsep j hj; rw [h0, abs_zero] at this; linarith
  have hd_half : ∀ j : ℤ, (K₀ : ℝ) < |(j : ℝ)| → |(j : ℝ)| / 2 ≤ |d j| := fun j hj ↦ by
    have hj_ne : j ≠ 0 := by intro h0; subst h0; simp at hj; linarith
    have h2L : 2 * L₀ ≤ |(j : ℝ)| := by
      have hc : 2 * L₀ ≤ (Nat.ceil (2 * L₀) : ℝ) := Nat.le_ceil _
      have hk : (Nat.ceil (2 * L₀) : ℝ) + 2 = K₀ := by dsimp only [K₀]; push_cast; ring
      linarith
    have htri : |(j : ℝ)| - |d j| ≤ |d j - (j : ℝ)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (j : ℝ) (d j)
    linarith [hdev j hj_ne]
  by_cases hw_small : ‖w‖ ≤ R₀
  · have hsum_rpow : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
      have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      simpa using (summable_nat_add_iff 1).mpr hs
    have hpartial : ∀ N : ℕ, K₀ ≤ N →
        ‖∏ k ∈ Finset.range N, canonicalPairFactor d k w‖ ≤ C_small := fun N hN ↦ by
      rw [← Finset.prod_range_mul_prod_Ico _ hN, norm_mul, norm_prod, norm_prod]
      have hhead : ∏ k ∈ Finset.range K₀, ‖canonicalPairFactor d k w‖ ≤
          (1 + R₀ / α₀) ^ (2 * K₀) := by
        have hfac : ∀ k ∈ Finset.range K₀,
            ‖canonicalPairFactor d k w‖ ≤ (1 + R₀ / α₀) ^ 2 := fun k _ ↦ by
          dsimp only [canonicalPairFactor]
          rw [norm_mul, sq]
          have hb : ∀ j : ℤ, j ≠ 0 → ‖1 - w / (d j : ℂ)‖ ≤ 1 + R₀ / α₀ := fun j hj ↦ by
            have h1 : ‖1 - w / (d j : ℂ)‖ ≤ 1 + ‖w‖ / |d j| := by
              have htri := norm_sub_le (1 : ℂ) (w / (d j : ℂ))
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs] at htri
              exact htri
            have h2 : ‖w‖ / |d j| ≤ R₀ / α₀ := div_le_div₀ (by positivity) hw_small hα₀ (hsep j hj)
            linarith
          exact mul_le_mul (hb _ (by omega)) (hb _ (by omega)) (norm_nonneg _) (by positivity)
        calc ∏ k ∈ Finset.range K₀, ‖canonicalPairFactor d k w‖
            ≤ ∏ _ ∈ Finset.range K₀, (1 + R₀ / α₀) ^ 2 :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
          _ = (1 + R₀ / α₀) ^ (2 * K₀) := by
              rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
      have htail : ∏ k ∈ Finset.Ico K₀ N, ‖canonicalPairFactor d k w‖ ≤ Real.exp B_tail := by
        have hfac : ∀ k ∈ Finset.Ico K₀ N,
            ‖canonicalPairFactor d k w‖ ≤
              Real.exp (4 * (R₀ ^ 2 + 2 * L₀ * R₀) * ((k : ℝ) + 1) ^ (-2 : ℝ)) := fun k hk ↦ by
          have hkK : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
          set m : ℝ := (k : ℝ) + 1
          have hm_pos : 0 < m := by positivity
          let jp : ℤ := (k : ℤ) + 1
          let jn : ℤ := -((k : ℤ) + 1)
          have hjp_ne : jp ≠ 0 := by omega
          have hjn_ne : jn ≠ 0 := by omega
          have hjp_gt : (K₀ : ℝ) < |(jp : ℝ)| := by
            have : (K₀ : ℝ) ≤ k := by exact_mod_cast hkK
            have hcast : (jp : ℝ) = (k : ℝ) + 1 := by dsimp only [jp]; push_cast; ring
            rw [hcast, abs_of_pos (by positivity)]; linarith
          have hjn_gt : (K₀ : ℝ) < |(jn : ℝ)| := by
            have : (K₀ : ℝ) ≤ k := by exact_mod_cast hkK
            have hcast : (jn : ℝ) = -((k : ℝ) + 1) := by dsimp only [jn]; push_cast; ring
            rw [hcast, abs_neg, abs_of_pos (by positivity)]; linarith
          have hsum_le : |d jp + d jn| ≤ 2 * L₀ := by
            have heq : d jp + d jn = (d jp - (jp : ℝ)) + (d jn - (jn : ℝ)) := by
              dsimp only [jp, jn]; push_cast; ring
            rw [heq]
            linarith [abs_add_le (d jp - (jp : ℝ)) (d jn - (jn : ℝ)),
              hdev jp hjp_ne, hdev jn hjn_ne]
          have hprod_ge : m ^ 2 / 4 ≤ |d jp * d jn| := by
            have hp1 := hd_half jp hjp_gt
            have hn1 := hd_half jn hjn_gt
            have hjp_abs : |(jp : ℝ)| = m := by
              dsimp only [jp, m]; push_cast; exact abs_of_pos (by positivity)
            have hjn_abs : |(jn : ℝ)| = m := by
              dsimp only [jn, m]; push_cast; rw [abs_neg]; exact abs_of_pos (by positivity)
            rw [hjp_abs] at hp1; rw [hjn_abs] at hn1
            rw [abs_mul]; nlinarith
          have hsub : ‖canonicalPairFactor d k w - 1‖ ≤
              4 * (R₀ ^ 2 + 2 * L₀ * R₀) * m ^ (-2 : ℝ) := by
            rw [canonicalPairFactor_sub_one_eq (hd_ne jp hjp_ne) (hd_ne jn hjn_ne) w,
              norm_div, Complex.norm_real, Real.norm_eq_abs]
            have hnum : ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖ ≤ R₀ ^ 2 + 2 * L₀ * R₀ := by
              calc ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖
                  ≤ ‖w ^ 2‖ + ‖((d jp + d jn : ℝ) : ℂ) * w‖ := norm_sub_le _ _
                _ = ‖w‖ ^ 2 + |d jp + d jn| * ‖w‖ := by
                    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                _ ≤ R₀ ^ 2 + (2 * L₀) * R₀ :=
                    add_le_add (pow_le_pow_left₀ (norm_nonneg w) hw_small 2)
                      (mul_le_mul hsum_le hw_small (norm_nonneg w) (by positivity))
            calc ‖w ^ 2 - ((d jp + d jn : ℝ) : ℂ) * w‖ / |d jp * d jn|
                ≤ (R₀ ^ 2 + 2 * L₀ * R₀) / (m ^ 2 / 4) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hprod_ge
              _ = 4 * (R₀ ^ 2 + 2 * L₀ * R₀) * (m ^ 2)⁻¹ := by field_simp [hm_pos.ne']
              _ = 4 * (R₀ ^ 2 + 2 * L₀ * R₀) * m ^ (-2 : ℝ) := by
                  rw [Real.rpow_neg hm_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                    Real.rpow_natCast]
          have htri1 : ‖canonicalPairFactor d k w‖ ≤ 1 + ‖canonicalPairFactor d k w - 1‖ := by
            have htri := norm_add_le (1 : ℂ) (canonicalPairFactor d k w - 1)
            rw [norm_one, add_sub_cancel] at htri
            exact htri
          calc ‖canonicalPairFactor d k w‖
              ≤ 1 + ‖canonicalPairFactor d k w - 1‖ := htri1
            _ ≤ 1 + 4 * (R₀ ^ 2 + 2 * L₀ * R₀) * m ^ (-2 : ℝ) := by linarith
            _ ≤ Real.exp (4 * (R₀ ^ 2 + 2 * L₀ * R₀) * m ^ (-2 : ℝ)) := by
                linarith [Real.add_one_le_exp (4 * (R₀ ^ 2 + 2 * L₀ * R₀) * m ^ (-2 : ℝ))]
        calc ∏ k ∈ Finset.Ico K₀ N, ‖canonicalPairFactor d k w‖
            ≤ ∏ k ∈ Finset.Ico K₀ N,
                Real.exp (4 * (R₀ ^ 2 + 2 * L₀ * R₀) * ((k : ℝ) + 1) ^ (-2 : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
          _ = Real.exp (4 * (R₀ ^ 2 + 2 * L₀ * R₀) *
                ∑ k ∈ Finset.Ico K₀ N, ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
              rw [← Real.exp_sum, ← Finset.mul_sum]
          _ ≤ Real.exp B_tail := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
              exact hsum_rpow.sum_le_tsum (Finset.Ico K₀ N) fun _ _ ↦ by positivity
      exact mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have htend := (hasProd_canonicalProduct hL₀ hdev w).tendsto_prod_nat.norm
    have hlim_le : ‖canonicalProduct d w‖ ≤ C_small :=
      le_of_tendsto htend (eventually_ge_atTop K₀ |>.mono hpartial)
    have h1w : 1 ≤ (1 + ‖w‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg w])
    have hexp1 : 1 ≤ Real.exp (Real.pi * |w.im|) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    calc ‖canonicalProduct d w‖
        ≤ C_small := hlim_le
      _ ≤ C₀ := le_max_left _ _
      _ = C₀ * 1 * 1 := by ring
      _ ≤ C₀ * (1 + ‖w‖) ^ M * Real.exp (Real.pi * |w.im|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1w (lt_max_of_lt_left hC_small_pos).le)
            hexp1 zero_le_one (by positivity)
  · have hw_gt : R₀ < ‖w‖ := lt_of_not_ge hw_small
    by_cases hw_eq : w = (Int.floor (w.re + 1 / 2) : ℂ)
    · let wm : ℕ → ℂ := fun m ↦ w + Complex.I * (((m : ℝ) + 1)⁻¹ : ℝ)
      have hwm_tend : Tendsto wm atTop (𝓝 w) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hc : Tendsto (fun m : ℕ ↦ Complex.I * (((m : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).const_mul Complex.I
        have hadd := hc.const_add w
        simpa only [add_zero] using hadd
      have hwm_bd : ∀ m : ℕ,
          ‖canonicalProduct d (wm m)‖ ≤
            C₀ * (1 + ‖wm m‖) ^ M * Real.exp (Real.pi * |(wm m).im|) := fun m ↦ by
        have hre_eq : (wm m).re = w.re := by simp [wm]
        have hnorm_ge : ‖w‖ ≤ ‖wm m‖ := by
          calc ‖w‖ = |w.re| := by rw [hw_eq]; simp
            _ = |(wm m).re| := by rw [hre_eq]
            _ ≤ ‖wm m‖ := Complex.abs_re_le_norm _
        have hne_m : wm m ≠ (Int.floor ((wm m).re + 1 / 2) : ℂ) := by
          intro heq
          have him := congrArg Complex.im heq
          simp only [wm, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
            mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.intCast_im] at him
          rw [hw_eq, Complex.intCast_im, zero_add] at him
          exact (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)).ne' him
        have hbd := canonicalProduct_exterior_away_bound hα₀ hL₀ K₀ hK₀_ge2 hsep hdev hd_ne
          hd_half (hw_gt.trans_le hnorm_ge) hne_m
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)
      have hcontL : Continuous (fun z : ℂ ↦ ‖canonicalProduct d z‖) :=
        (differentiable_canonicalProduct hL₀ hdev).continuous.norm
      have hcontR : Continuous
          (fun z : ℂ ↦ C₀ * (1 + ‖z‖) ^ M * Real.exp (Real.pi * |z.im|)) := by fun_prop
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hwm_tend)
        (hcontR.continuousAt.tendsto.comp hwm_tend) (Eventually.of_forall hwm_bd)
    · have hbd := canonicalProduct_exterior_away_bound hα₀ hL₀ K₀ hK₀_ge2 hsep hdev hd_ne
        hd_half hw_gt hw_eq
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)

end CanonicalProduct

end Fourier
