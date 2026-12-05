module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted First-Moment Space, Carlson Inequality, and 1D Dollard–Galilean Factorization

This module develops the one-dimensional weighted first-moment Banach space `H^{0, 1}(ℝ, F)`
(`SchrodingerGroup.WeightedL2`), its sharp Carlson `L¹` and Fourier `L^∞` embeddings, its
distributional derivative and `H¹(ℝ)` (`MemSobolev 1 2`) regularity under the unitary Fourier
transform, and the Dollard–Galilean factorization of the free 1D Schrödinger group
`U(t) = exp(i (t / 2) ∂_x²)`. All proofs rely exclusively on standard Lean axioms.

## Main declarations

* `SchrodingerGroup.WeightedL2`: Banach space of classes `u ∈ L²(ℝ, F)` whose spatial first moment
  `x ↦ x • u(x)` lies in `L²(ℝ, F)`, equipped with the norm `‖u‖ = ‖u.toLp‖ + ‖u.momentLp‖`.
* `SchrodingerGroup.WeightedL2.integrable_toLp`,
  `SchrodingerGroup.WeightedL2.sq_integral_norm_toLp_le`,
  `SchrodingerGroup.WeightedL2.integral_norm_toLp_le`,
  `SchrodingerGroup.WeightedL2.eLpNorm_one_toLp_le`: Carlson's inequality and `L¹` embedding.
* `SchrodingerGroup.unitaryFourierₗᵢ`, `SchrodingerGroup.fourierContinuousRep`,
  `SchrodingerGroup.norm_fourierContinuousRep_le`,
  `SchrodingerGroup.eLpNorm_top_unitaryFourierₗᵢ_le`,
  `SchrodingerGroup.lineDerivOp_one_unitaryFourierₗᵢ_toLp`,
  `SchrodingerGroup.memSobolev_one_unitaryFourierₗᵢ_toLp`: unitary 1D Fourier transform, continuous
  representative, sharp Agmon–Carlson `L^∞` bound, and `H¹(ℝ)` regularity.
* `SchrodingerGroup.freePropagator`, `SchrodingerGroup.galileanJ`, `SchrodingerGroup.chirpPhase`,
  `SchrodingerGroup.schrodingerPrefactor`, `SchrodingerGroup.chirpMulLp`,
  `SchrodingerGroup.chirpMulWeighted`, `SchrodingerGroup.schrodingerDilationL2`,
  `SchrodingerGroup.chirpDilationFun`, `SchrodingerGroup.eLpNorm_chirpDilationFun`,
  `SchrodingerGroup.freePropagator_eq_dollard`, `SchrodingerGroup.unitaryFourierₗᵢ_chirpMulLp`,
  `SchrodingerGroup.freePropagator_eq_chirp_dilation_freePropagator_inv`,
  `SchrodingerGroup.norm_freePropagator_neg_inv_sub_le`,
  `SchrodingerGroup.eLpNorm_top_freePropagator_neg_inv_sub_le`,
  `SchrodingerGroup.eLpNorm_top_freePropagator_toLp_le`: Dollard–Galilean factorization and
  dispersive asymptotic bounds.
* `SchrodingerGroup.gaussianWeightedL2`, `SchrodingerGroup.gaussianWeightedL2_ne_zero`,
  `SchrodingerGroup.memLp_inv_sqrt_one_add_sq`,
  `SchrodingerGroup.not_memLp_mul_inv_sqrt_one_add_sq`: positive and negative witnesses.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10, AMS, 2003, §2.2.
* T. Ozawa, *Comm. Math. Phys.* 139 (1991), 479–493.
* N. Hayashi and P. I. Naumkin, *Amer. J. Math.* 120 (1998), 369–389.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution LineDeriv
open scoped ENNReal NNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace SchrodingerGroup

/-! ### Part 1: Weighted First-Moment Space `WeightedL2 F` (`H^{0, 1}(ℝ, F)`) -/

/-- The weighted first-moment Banach space `H^{0, 1}(ℝ, F)` of classes `u ∈ L²(ℝ, F)` whose
spatial first moment `x ↦ x • u(x)` also belongs to `L²(ℝ, F)`. -/
structure WeightedL2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying `L²(ℝ, F)` class. -/
  toLp : Lp F 2 (volume : Measure ℝ)
  /-- The `L²(ℝ, F)` class representing the spatial first moment `x ↦ x • u(x)`. -/
  momentLp : Lp F 2 (volume : Measure ℝ)
  /-- Almost-everywhere compatibility between `momentLp` and `x ↦ x • toLp x`. -/
  ae_moment_eq : (momentLp : ℝ → F) =ᵐ[volume] fun x : ℝ ↦ x • (toLp : ℝ → F) x

namespace WeightedL2

section RealSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two elements of `WeightedL2 F` are equal iff their `toLp` projections agree. -/
@[ext]
theorem ext {u v : WeightedL2 F} (h : u.toLp = v.toLp) : u = v := by
  have hm : u.momentLp = v.momentLp := Lp.ext (u.ae_moment_eq.trans (h ▸ v.ae_moment_eq.symm))
  cases u; cases v; congr

theorem toLp_injective : Function.Injective (WeightedL2.toLp (F := F)) := fun _ _ ↦ ext

instance instZero : Zero (WeightedL2 F) where
  zero := ⟨0, 0, by
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply, smul_zero]⟩

instance instAdd : Add (WeightedL2 F) where
  add u v := ⟨u.toLp + v.toLp, u.momentLp + v.momentLp, by
    filter_upwards [Lp.coeFn_add u.toLp v.toLp, Lp.coeFn_add u.momentLp v.momentLp,
      u.ae_moment_eq, v.ae_moment_eq] with x hto hmom hu hv
    rw [hmom, Pi.add_apply, hu, hv, hto, Pi.add_apply, smul_add]⟩

instance instNeg : Neg (WeightedL2 F) where
  neg u := ⟨-u.toLp, -u.momentLp, by
    filter_upwards [Lp.coeFn_neg u.toLp, Lp.coeFn_neg u.momentLp, u.ae_moment_eq] with x hto hmom hu
    rw [hmom, Pi.neg_apply, hu, hto, Pi.neg_apply, smul_neg]⟩

instance instSub : Sub (WeightedL2 F) where
  sub u v := ⟨u.toLp - v.toLp, u.momentLp - v.momentLp, by
    filter_upwards [Lp.coeFn_sub u.toLp v.toLp, Lp.coeFn_sub u.momentLp v.momentLp,
      u.ae_moment_eq, v.ae_moment_eq] with x hto hmom hu hv
    rw [hmom, Pi.sub_apply, hu, hv, hto, Pi.sub_apply, smul_sub]⟩

instance instSMulReal : SMul ℝ (WeightedL2 F) where
  smul c u := ⟨c • u.toLp, c • u.momentLp, by
    filter_upwards [Lp.coeFn_smul c u.toLp, Lp.coeFn_smul c u.momentLp, u.ae_moment_eq] with
      x hto hmom hu
    rw [hmom, Pi.smul_apply, hu, hto, Pi.smul_apply, smul_comm c x]⟩

@[simp, grind =] theorem toLp_zero : (0 : WeightedL2 F).toLp = 0 := by rfl

@[simp, grind =] theorem momentLp_zero : (0 : WeightedL2 F).momentLp = 0 := by rfl

@[simp, grind =] theorem toLp_add (u v : WeightedL2 F) : (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp, grind =] theorem momentLp_add (u v : WeightedL2 F) :
    (u + v).momentLp = u.momentLp + v.momentLp := by rfl

@[simp, grind =] theorem toLp_neg (u : WeightedL2 F) : (-u).toLp = -u.toLp := by rfl

@[simp, grind =] theorem momentLp_neg (u : WeightedL2 F) : (-u).momentLp = -u.momentLp := by rfl

@[simp, grind =] theorem toLp_sub (u v : WeightedL2 F) : (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp, grind =] theorem momentLp_sub (u v : WeightedL2 F) :
    (u - v).momentLp = u.momentLp - v.momentLp := by rfl

@[simp, grind =] theorem toLp_smul_real (c : ℝ) (u : WeightedL2 F) :
    (c • u).toLp = c • u.toLp := by rfl

@[simp, grind =] theorem momentLp_smul_real (c : ℝ) (u : WeightedL2 F) :
    (c • u).momentLp = c • u.momentLp := by rfl

instance instAddCommGroup : AddCommGroup (WeightedL2 F) where
  add_assoc u v w := ext (add_assoc u.toLp v.toLp w.toLp)
  zero_add u := ext (zero_add u.toLp)
  add_zero u := ext (add_zero u.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.toLp v.toLp)
  neg_add_cancel u := ext (neg_add_cancel u.toLp)
  add_comm u v := ext (add_comm u.toLp v.toLp)

instance instModuleReal : Module ℝ (WeightedL2 F) where
  one_smul u := ext (one_smul ℝ u.toLp)
  mul_smul a b u := ext (mul_smul a b u.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.toLp v.toLp)
  add_smul a b u := ext (add_smul a b u.toLp)
  zero_smul u := ext (zero_smul ℝ u.toLp)

instance instNorm : Norm (WeightedL2 F) where
  norm u := ‖u.toLp‖ + ‖u.momentLp‖

/-- The norm on `WeightedL2 F` is `‖u.toLp‖ + ‖u.momentLp‖`. -/
@[simp, grind =] theorem norm_eq (u : WeightedL2 F) : ‖u‖ = ‖u.toLp‖ + ‖u.momentLp‖ := by rfl

theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedL2 F) where
  norm_nonneg u := add_nonneg (norm_nonneg u.toLp) (norm_nonneg u.momentLp)
  norm_eq_zero_iff u := by
    refine ⟨fun h ↦ ext ?_, fun h ↦ by subst h; simp⟩
    rw [norm_eq] at h
    exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg u.momentLp]) (norm_nonneg _))
  norm_smul c u := by simp only [norm_eq, toLp_smul_real, momentLp_smul_real, norm_smul, mul_add]
  norm_triangle u v := by
    simp only [norm_eq, toLp_add, momentLp_add]
    linarith [norm_add_le u.toLp v.toLp, norm_add_le u.momentLp v.momentLp]

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedL2 F) :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpaceReal : NormedSpace ℝ (WeightedL2 F) :=
  NormedSpace.ofCore normedSpaceCore

theorem dist_eq (u v : WeightedL2 F) :
    dist u v = ‖u.toLp - v.toLp‖ + ‖u.momentLp - v.momentLp‖ := by
  rw [dist_eq_norm, norm_eq, toLp_sub, momentLp_sub]

theorem norm_toLp_le (u : WeightedL2 F) : ‖u.toLp‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem norm_momentLp_le (u : WeightedL2 F) : ‖u.momentLp‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- Completeness of `WeightedL2 F` when `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (WeightedL2 F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu₁ : CauchySeq (fun n ↦ (u n).toLp) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := hu ε hε
    ⟨N, fun m hm n hn ↦ lt_of_le_of_lt
      (by rw [dist_eq_norm, dist_eq]; exact le_add_of_nonneg_right (norm_nonneg _)) (hN m hm n hn)⟩
  have hu₂ : CauchySeq (fun n ↦ (u n).momentLp) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := hu ε hε
    ⟨N, fun m hm n hn ↦ lt_of_le_of_lt
      (by rw [dist_eq_norm, dist_eq]; exact le_add_of_nonneg_left (norm_nonneg _)) (hN m hm n hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu₁
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu₂
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hae : (g : ℝ → F) =ᵐ[volume] fun x : ℝ ↦ x • (f : ℝ → F) x := by
    filter_upwards [hae₁, hae₂,
      ae_all_iff.mpr fun k ↦ (u (ns₁ (ns₂ k))).ae_moment_eq] with x hx₁ hx₂ hxk
    exact tendsto_nhds_unique hx₂
      ((((continuous_const_smul x).tendsto (f x)).comp
        (hx₁.comp hns₂.tendsto_atTop)).congr fun k ↦ (hxk k).symm)
  refine ⟨⟨f, g, hae⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h₁ := hN₁ n (le_of_max_le_left hn); have h₂ := hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm] at h₁ h₂; rw [dist_eq]; linarith

/-- Construct an element of `WeightedL2 F` from `f ∈ L²` with `(x ↦ x • f x) ∈ L²`. -/
def ofMemLp {f : ℝ → F} (hf : MemLp f 2 volume)
    (hxf : MemLp (fun x : ℝ ↦ x • f x) 2 volume) : WeightedL2 F :=
  ⟨hf.toLp f, hxf.toLp (fun x : ℝ ↦ x • f x), by
    filter_upwards [hf.coeFn_toLp, hxf.coeFn_toLp] with x hx hmx; rw [hmx, hx]⟩

@[simp, grind =] theorem toLp_ofMemLp {f : ℝ → F} (hf : MemLp f 2 volume)
    (hxf : MemLp (fun x : ℝ ↦ x • f x) 2 volume) : (ofMemLp hf hxf).toLp = hf.toLp f := by rfl

@[simp, grind =] theorem momentLp_ofMemLp {f : ℝ → F} (hf : MemLp f 2 volume)
    (hxf : MemLp (fun x : ℝ ↦ x • f x) 2 volume) :
    (ofMemLp hf hxf).momentLp = hxf.toLp (fun x : ℝ ↦ x • f x) := by rfl

/-- Construct an element of `WeightedL2 F` from a Schwartz function `φ : 𝓢(ℝ, F)`. -/
def ofSchwartz (φ : 𝓢(ℝ, F)) : WeightedL2 F :=
  have htemp : Function.HasTemperateGrowth (fun x : ℝ ↦ x) := by fun_prop
  let ψ : 𝓢(ℝ, F) := SchwartzMap.smulLeftCLM F (fun x : ℝ ↦ x) φ
  have hψ_eq : (ψ : ℝ → F) = fun x : ℝ ↦ x • φ x :=
    funext fun x ↦ SchwartzMap.smulLeftCLM_apply_apply htemp φ x
  ofMemLp (φ.memLp 2 (μ := volume)) (hψ_eq ▸ ψ.memLp 2 (μ := volume))

@[simp, grind =] theorem toLp_ofSchwartz (φ : 𝓢(ℝ, F)) : (ofSchwartz φ).toLp = φ.toLp 2 volume :=
  Lp.ext (((φ.memLp 2 (μ := volume)).coeFn_toLp).trans (φ.coeFn_toLp 2 volume).symm)

theorem coeFn_toLp_ofSchwartz (φ : 𝓢(ℝ, F)) :
    ((ofSchwartz φ).toLp : ℝ → F) =ᵐ[volume] φ :=
  toLp_ofSchwartz φ ▸ φ.coeFn_toLp 2 volume

/-- If `u.momentLp = 0`, then `u.toLp = 0`. -/
theorem toLp_eq_zero_of_momentLp_eq_zero {u : WeightedL2 F} (hm : u.momentLp = 0) :
    u.toLp = 0 := by
  apply Lp.ext
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
  filter_upwards [hne, u.ae_moment_eq, Lp.coeFn_zero F 2 (volume : Measure ℝ)] with x hx hu hz
  rw [hm] at hu
  have h0 : x • (u.toLp : ℝ → F) x = 0 := by simpa [hz] using hu.symm
  simpa [smul_smul, inv_mul_cancel₀ hx, hz] using congrArg (x⁻¹ • ·) h0

/-! #### Carlson's inequality and the `L¹(ℝ, F)` embedding -/

private theorem integral_inv_one_add_mul_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, (1 + (lam * x) ^ 2)⁻¹ = Real.pi / lam := by
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) lam
  simp only [smul_eq_mul] at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr hlam), integral_univ_inv_one_add_sq, inv_mul_eq_div]

private theorem memLp_two_weight_neg {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ (1 + (lam * x) ^ 2) ^ (-(1 / 2 : ℝ))) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + (lam * x) ^ 2) ^ (-(1 / 2 : ℝ))) :=
    Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    ((integrable_inv_one_add_sq.comp_mul_left' hlam.ne').congr ?_)
  filter_upwards with x
  have hpos : 0 < 1 + (lam * x) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), sq ((1 + (lam * x) ^ 2) ^ _),
    ← Real.rpow_add hpos]
  have hexp : -(1 / 2 : ℝ) + -(1 / 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

private theorem ae_sq_weight_pos_mul (u : WeightedL2 F) (lam : ℝ) :
    (fun x : ℝ ↦ ‖(1 + (lam * x) ^ 2) ^ (1 / 2 : ℝ) * ‖(u.toLp : ℝ → F) x‖‖ ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ ‖(u.toLp : ℝ → F) x‖ ^ 2 + lam ^ 2 * ‖(u.momentLp : ℝ → F) x‖ ^ 2 := by
  filter_upwards [u.ae_moment_eq] with x hx
  have hpos : 0 < 1 + (lam * x) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), mul_pow, sq ((1 + (lam * x) ^ 2) ^ _),
    ← Real.rpow_add hpos]
  have hexp : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one, hx, norm_smul, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]; ring

private theorem memLp_two_weight_pos_mul (u : WeightedL2 F) (lam : ℝ) :
    MemLp (fun x : ℝ ↦ (1 + (lam * x) ^ 2) ^ (1 / 2 : ℝ) * ‖(u.toLp : ℝ → F) x‖) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Lp.aestronglyMeasurable u.toLp).norm)).mpr ?_
  exact (((Lp.memLp u.toLp).integrable_norm_pow (by norm_num)).add
    (((Lp.memLp u.momentLp).integrable_norm_pow (by norm_num)).const_mul (lam ^ 2))).congr
      (ae_sq_weight_pos_mul u lam).symm

/-- Every element of `WeightedL2 F` is integrable on `ℝ` (`H^{0, 1}(ℝ, F) ↪ L¹(ℝ, F)`). -/
theorem integrable_toLp (u : WeightedL2 F) : Integrable (u.toLp : ℝ → F) volume := by
  rw [← integrable_norm_iff (Lp.aestronglyMeasurable u.toLp)]
  refine ((memLp_two_weight_neg one_pos).integrable_mul (memLp_two_weight_pos_mul u 1)).congr ?_
  filter_upwards with x
  have hpos : 0 < 1 + ((1 : ℝ) * x) ^ 2 := by positivity
  simp only [Pi.mul_apply, ← mul_assoc, ← Real.rpow_add hpos]; norm_num

/-- **Carlson's inequality**: `(∫ ‖u(x)‖ dx)² ≤ 2π ‖u‖_{L²} ‖x u‖_{L²}`. -/
theorem sq_integral_norm_toLp_le (u : WeightedL2 F) :
    (∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖) ^ 2 ≤ 2 * Real.pi * ‖u.toLp‖ * ‖u.momentLp‖ := by
  by_cases h0 : u.toLp = 0 ∨ u.momentLp = 0
  · have hto : u.toLp = 0 := h0.elim id toLp_eq_zero_of_momentLp_eq_zero
    have hae : (fun x : ℝ ↦ ‖(u.toLp : ℝ → F) x‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      rw [hto]; filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℝ)] with x hx
      rw [hx, Pi.zero_apply, norm_zero]
    rw [integral_congr_ae hae, integral_const, smul_zero, hto]; simp
  push Not at h0
  obtain ⟨hto, hmom⟩ := h0
  have hA : 0 < ‖u.toLp‖ := norm_pos_iff.mpr hto
  have hB : 0 < ‖u.momentLp‖ := norm_pos_iff.mpr hmom
  set lam : ℝ := ‖u.toLp‖ / ‖u.momentLp‖
  have hlam : 0 < lam := div_pos hA hB
  set a : ℝ → ℝ := fun x ↦ (1 + (lam * x) ^ 2) ^ (-(1 / 2 : ℝ))
  set b : ℝ → ℝ := fun x ↦ (1 + (lam * x) ^ 2) ^ (1 / 2 : ℝ) * ‖(u.toLp : ℝ → F) x‖
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have ha : MemLp a (ENNReal.ofReal 2) volume := h2.symm ▸ memLp_two_weight_neg hlam
  have hb : MemLp b (ENNReal.ofReal 2) volume := h2.symm ▸ memLp_two_weight_pos_mul u lam
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha hb
  have hint_eq : ∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖ = ∫ x : ℝ, ‖a x‖ * ‖b x‖ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [a, b]
      have hpos : 0 < 1 + (lam * x) ^ 2 := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        Real.norm_of_nonneg (by positivity), ← mul_assoc, ← Real.rpow_add hpos]; norm_num)
  have ha_sq : (∫ x : ℝ, ‖a x‖ ^ (2 : ℝ)) = Real.pi / lam := by
    rw [← integral_inv_one_add_mul_sq hlam]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [a]
    have hpos : 0 < 1 + (lam * x) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
    have hexp : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hb_sq : (∫ x : ℝ, ‖b x‖ ^ (2 : ℝ)) = ‖u.toLp‖ ^ 2 + lam ^ 2 * ‖u.momentLp‖ ^ 2 := by
    have hcongr : (fun x : ℝ ↦ ‖b x‖ ^ (2 : ℝ)) =ᵐ[volume]
        fun x : ℝ ↦ ‖(u.toLp : ℝ → F) x‖ ^ 2 + lam ^ 2 * ‖(u.momentLp : ℝ → F) x‖ ^ 2 :=
      (ae_sq_weight_pos_mul u lam).mono fun x hx ↦ by dsimp only [b]; rwa [Real.rpow_two]
    rw [integral_congr_ae hcongr, integral_add
      ((Lp.memLp u.toLp).integrable_norm_pow (by norm_num))
      (((Lp.memLp u.momentLp).integrable_norm_pow (by norm_num)).const_mul _),
      integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
  calc (∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖) ^ 2
      ≤ ((∫ x : ℝ, ‖a x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ x : ℝ, ‖b x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 := by
        rw [hint_eq]; exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
    _ = (∫ x : ℝ, ‖a x‖ ^ (2 : ℝ)) * (∫ x : ℝ, ‖b x‖ ^ (2 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]; norm_num
    _ = 2 * Real.pi * ‖u.toLp‖ * ‖u.momentLp‖ := by
        rw [ha_sq, hb_sq]; simp only [lam]; field_simp [hA.ne', hB.ne']; ring

/-- Additive `L¹` embedding bound `∫ ‖u(x)‖ dx ≤ √(π / 2) ‖u‖` for `u : WeightedL2 F`. -/
theorem integral_norm_toLp_le (u : WeightedL2 F) :
    ∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖ ≤ Real.sqrt (Real.pi / 2) * ‖u‖ := by
  have hsq : (∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖) ^ 2 ≤ (Real.sqrt (Real.pi / 2) * ‖u‖) ^ 2 :=
    calc (∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖) ^ 2
        ≤ 2 * Real.pi * ‖u.toLp‖ * ‖u.momentLp‖ := sq_integral_norm_toLp_le u
      _ ≤ (Real.pi / 2) * (‖u.toLp‖ + ‖u.momentLp‖) ^ 2 := by
          nlinarith [sq_nonneg (‖u.toLp‖ - ‖u.momentLp‖), Real.pi_pos]
      _ = (Real.sqrt (Real.pi / 2) * ‖u‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), norm_eq]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Extended-real `L¹` seminorm bound `eLpNorm u.toLp 1 volume ≤ ofReal (√(π / 2) * ‖u‖)`. -/
theorem eLpNorm_one_toLp_le (u : WeightedL2 F) :
    eLpNorm (u.toLp : ℝ → F) 1 volume ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2) * ‖u‖) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u.toLp),
    ← ofReal_integral_norm_eq_lintegral_eNorm u.integrable_toLp]
  exact ENNReal.ofReal_le_ofReal (integral_norm_toLp_le u)

end RealSpace

section ComplexSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

instance instSMulComplex : SMul ℂ (WeightedL2 F) where
  smul c u := ⟨c • u.toLp, c • u.momentLp, by
    filter_upwards [Lp.coeFn_smul c u.toLp, Lp.coeFn_smul c u.momentLp, u.ae_moment_eq] with
      x hto hmom hu
    rw [hmom, Pi.smul_apply, hu, hto, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm, smul_smul]⟩

@[simp, grind =] theorem toLp_smul (c : ℂ) (u : WeightedL2 F) :
    (c • u).toLp = c • u.toLp := by rfl

@[simp, grind =] theorem momentLp_smul (c : ℂ) (u : WeightedL2 F) :
    (c • u).momentLp = c • u.momentLp := by rfl

instance instModuleComplex : Module ℂ (WeightedL2 F) where
  one_smul u := ext (one_smul ℂ u.toLp)
  mul_smul a b u := ext (mul_smul a b u.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.toLp v.toLp)
  add_smul a b u := ext (add_smul a b u.toLp)
  zero_smul u := ext (zero_smul ℂ u.toLp)

theorem normedSpaceCoreComplex : NormedSpace.Core ℂ (WeightedL2 F) where
  norm_nonneg u := norm_nonneg u
  norm_eq_zero_iff u := norm_eq_zero
  norm_smul c u := by simp only [norm_eq, toLp_smul, momentLp_smul, norm_smul, mul_add]
  norm_triangle u v := norm_add_le u v

instance instNormedSpaceComplex : NormedSpace ℂ (WeightedL2 F) :=
  NormedSpace.ofCore normedSpaceCoreComplex

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedL2 F) where
  smul_assoc r c u := ext (smul_assoc r c u.toLp)

variable (F) in
/-- Continuous `ℂ`-linear projection `u ↦ u.toLp : WeightedL2 F →L[ℂ] Lp F 2 volume`. -/
def toLpCLM : WeightedL2 F →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous ⟨⟨WeightedL2.toLp, toLp_add⟩, toLp_smul⟩ 1
    (fun u ↦ by change ‖u.toLp‖ ≤ 1 * ‖u‖; rw [one_mul]; exact norm_toLp_le u)

@[simp, grind =] theorem toLpCLM_apply (u : WeightedL2 F) : toLpCLM F u = u.toLp :=
  LinearMap.mkContinuous_apply _ _ _ u

variable (F) in
/-- Continuous `ℂ`-linear projection `u ↦ u.momentLp : WeightedL2 F →L[ℂ] Lp F 2 volume`. -/
def momentLpCLM : WeightedL2 F →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous ⟨⟨WeightedL2.momentLp, momentLp_add⟩, momentLp_smul⟩ 1
    (fun u ↦ by change ‖u.momentLp‖ ≤ 1 * ‖u‖; rw [one_mul]; exact norm_momentLp_le u)

@[simp, grind =] theorem momentLpCLM_apply (u : WeightedL2 F) : momentLpCLM F u = u.momentLp :=
  LinearMap.mkContinuous_apply _ _ _ u

end ComplexSpace

end WeightedL2

/-! ### Part 2: Unitary 1D Fourier Transform and Continuous `C₀(ℝ, F)` Representative -/

section UnitaryFourier

private theorem ae_comp_mul_left {P : ℝ → Prop} {c : ℝ} (hc : c ≠ 0)
    (hP : ∀ᵐ y : ℝ ∂volume, P y) : ∀ᵐ x : ℝ ∂volume, P (c * x) :=
  (QuasiMeasurePreserving.mk (measurable_const_mul c).aemeasurable
    (Measure.AbsolutelyContinuous.mk fun s _ hs ↦
      by rw [Real.map_volume_mul_left hc, smul_apply, hs, smul_zero])).ae hP

private theorem eLpNorm_comp_mul_left_real {G : Type*} [NormedAddCommGroup G]
    (p : ℝ≥0∞) {c : ℝ} (hc : c ≠ 0) (g : ℝ → G) :
    eLpNorm (fun x : ℝ ↦ g (c * x)) p volume =
      ENNReal.ofReal (|c| ^ (-(p⁻¹).toReal)) * eLpNorm g p volume := by
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ c * x) :=
    (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  change eLpNorm (g ∘ fun x : ℝ ↦ c * x) p volume = _
  rw [← hemb.eLpNorm_map_measure, Real.map_volume_mul_left hc,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hc))).ne',
    smul_eq_mul, one_div, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (inv_ne_zero hc)), abs_inv,
    Real.inv_rpow (abs_nonneg c), ← Real.rpow_neg (abs_nonneg c)]

private theorem memLp_two_smul_comp_mul_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ} (ha : a ≠ 0) (α : ℂ) (f : Lp G 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ α • (f : ℝ → G) (a * x)) 2 volume := by
  change eLpNorm (α • fun x : ℝ ↦ (f : ℝ → G) (a * x)) 2 volume < ∞
  rw [eLpNorm_const_smul, eLpNorm_comp_mul_left_real 2 ha]
  exact ENNReal.mul_lt_top eNorm_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

private def scaledDilationL2ₗᵢ (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ} (ha : a ≠ 0) {α : ℂ} (hα : ‖α‖ = |a| ^ (1 / 2 : ℝ)) :
    Lp G 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp G 2 (volume : Measure ℝ) := by
  have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < |a| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr ha) _
    rw [← hα, h0, norm_zero] at this; exact lt_irrefl _ this
  exact
    { toFun := fun f ↦ (memLp_two_smul_comp_mul_left ha α f).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        have hadd_fg := (Lp.coeFn_add f g).mono fun y hy ↦ hy.trans (Pi.add_apply _ _ y)
        filter_upwards [(memLp_two_smul_comp_mul_left ha α (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_smul_comp_mul_left ha α f).toLp _)
            ((memLp_two_smul_comp_mul_left ha α g).toLp _),
          (memLp_two_smul_comp_mul_left ha α f).coeFn_toLp,
          (memLp_two_smul_comp_mul_left ha α g).coeFn_toLp,
          ae_comp_mul_left ha hadd_fg] with x hfg hadd hf hg hcomp
        rw [hfg, hadd, Pi.add_apply, hf, hg, hcomp, smul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        have hsmul_cf := (Lp.coeFn_smul c f).mono fun y hy ↦ hy.trans (Pi.smul_apply _ _ y)
        filter_upwards [(memLp_two_smul_comp_mul_left ha α (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_smul_comp_mul_left ha α f).toLp _),
          (memLp_two_smul_comp_mul_left ha α f).coeFn_toLp,
          ae_comp_mul_left ha hsmul_cf] with x hcf hsmul hf hcomp
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf, hcomp, smul_comm α c]
      invFun := fun g ↦ (memLp_two_smul_comp_mul_left ha_inv α⁻¹ g).toLp _
      left_inv := fun f ↦ Lp.ext <| by
        filter_upwards [(memLp_two_smul_comp_mul_left ha_inv α⁻¹
            ((memLp_two_smul_comp_mul_left ha α f).toLp _)).coeFn_toLp,
          ae_comp_mul_left ha_inv (memLp_two_smul_comp_mul_left ha α f).coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, mul_inv_cancel_left₀ ha]
      right_inv := fun g ↦ Lp.ext <| by
        filter_upwards [(memLp_two_smul_comp_mul_left ha α
            ((memLp_two_smul_comp_mul_left ha_inv α⁻¹ g).toLp _)).coeFn_toLp,
          ae_comp_mul_left ha (memLp_two_smul_comp_mul_left ha_inv α⁻¹ g).coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂, smul_smul, mul_inv_cancel₀ hα_ne, one_smul, inv_mul_cancel_left₀ ha]
      norm_map' := fun f ↦ by
        change ‖(memLp_two_smul_comp_mul_left ha α f).toLp _‖ = ‖f‖
        rw [Lp.norm_toLp, Lp.norm_def]
        change (eLpNorm (α • fun x : ℝ ↦ (f : ℝ → G) (a * x)) 2 volume).toReal = _
        rw [eLpNorm_const_smul, eLpNorm_comp_mul_left_real 2 ha, ← mul_assoc]
        have h1 : (‖α‖ₑ : ℝ≥0∞) * ENNReal.ofReal (|a| ^ (-(2⁻¹ : ℝ≥0∞).toReal)) = 1 := by
          rw [← ofReal_norm, hα, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (abs_pos.mpr ha)]; norm_num
        rw [h1, one_mul] }

private theorem coeFn_scaledDilationL2ₗᵢ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ} (ha : a ≠ 0) {α : ℂ} (hα : ‖α‖ = |a| ^ (1 / 2 : ℝ))
    (f : Lp G 2 (volume : Measure ℝ)) :
    (scaledDilationL2ₗᵢ G ha hα f : ℝ → G) =ᵐ[volume] fun x : ℝ ↦ α • (f : ℝ → G) (a * x) :=
  (memLp_two_smul_comp_mul_left ha α f).coeFn_toLp

private theorem coeFn_scaledDilationL2ₗᵢ_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ} (ha : a ≠ 0) {α : ℂ} (hα : ‖α‖ = |a| ^ (1 / 2 : ℝ))
    (g : Lp G 2 (volume : Measure ℝ)) :
    ((scaledDilationL2ₗᵢ G ha hα).symm g : ℝ → G) =ᵐ[volume]
      fun x : ℝ ↦ α⁻¹ • (g : ℝ → G) (a⁻¹ * x) :=
  (memLp_two_smul_comp_mul_left (inv_ne_zero ha) α⁻¹ g).coeFn_toLp

section VectorFourier1D

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Continuous representative `(2π)^{-1/2} ∫ e^{-i x ξ} u(x) dx` for `u : WeightedL2 F`. -/
def fourierContinuousRep (u : WeightedL2 F) (ξ : ℝ) : F :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • (u.toLp : ℝ → F) x

theorem fourierContinuousRep_def (u : WeightedL2 F) :
    fourierContinuousRep u = fun ξ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ •
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • (u.toLp : ℝ → F) x := by rfl

@[simp, grind =] theorem fourierContinuousRep_apply (u : WeightedL2 F) (ξ : ℝ) :
    fourierContinuousRep u ξ = (Real.sqrt (2 * Real.pi))⁻¹ •
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • (u.toLp : ℝ → F) x := by rfl

private theorem real_fourier_div_two_pi (g : ℝ → F) (ξ : ℝ) :
    𝓕 g (ξ / (2 * Real.pi)) =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • g x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 2
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner : (-2 * Real.pi * ⟪x, ξ / (2 * Real.pi)⟫ : ℝ) = -(x * ξ) := by
    simp only [RCLike.inner_apply, conj_trivial]; field_simp [h2π]
  rw [hinner]; push_cast; ring

/-- The Fourier integral representative `fourierContinuousRep u` is everywhere continuous on `ℝ`. -/
theorem continuous_fourierContinuousRep (u : WeightedL2 F) :
    Continuous (fourierContinuousRep u) := by
  have heq : fourierContinuousRep u =
      fun ξ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (u.toLp : ℝ → F) (ξ / (2 * Real.pi)) := by
    ext ξ; rw [fourierContinuousRep_apply, real_fourier_div_two_pi]
  rw [heq]
  exact ((u.integrable_toLp.continuous_fourier).comp (continuous_id.div_const _)).const_smul _

/-- **Sharp 1D Agmon–Carlson `L^∞` bound**:
`‖(𝓕_u u)(ξ)‖ ≤ ‖u‖_{L²}^{1/2} ‖x u‖_{L²}^{1/2}` with sharp constant `1`. -/
theorem norm_fourierContinuousRep_le (u : WeightedL2 F) (ξ : ℝ) :
    ‖fourierContinuousRep u ξ‖ ≤ Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖ := by
  have h2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint_le : ∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖ ≤
      Real.sqrt (2 * Real.pi) * (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖) := by
    have hsq := u.sq_integral_norm_toLp_le
    have hrhs : 2 * Real.pi * ‖u.toLp‖ * ‖u.momentLp‖ =
        (Real.sqrt (2 * Real.pi) * (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _),
        Real.sq_sqrt (norm_nonneg _)]; ring
    exact le_of_sq_le_sq (hrhs ▸ hsq) (by positivity)
  calc ‖fourierContinuousRep u ξ‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x : ℝ, ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • (u.toLp : ℝ → F) x‖ := by
        rw [fourierContinuousRep_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr; exact norm_integral_le_integral_norm _
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖(u.toLp : ℝ → F) x‖ := by
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hexp : (-Complex.I * (x : ℂ) * (ξ : ℂ)) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_smul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (2 * Real.pi) * (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖)) := by gcongr
    _ = Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ h2π_pos.ne', one_mul]

variable [CompleteSpace F]

private theorem norm_fourierRescaleFactor :
    ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ = |(2 * Real.pi)⁻¹| ^ (1 / 2 : ℝ) := by
  have h2π : 0 < 2 * Real.pi := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_pos (inv_pos.mpr h2π),
    Real.inv_rpow h2π.le, ← Real.sqrt_eq_rpow]

variable (F) in
/-- The unitary 1D Fourier transform `(𝓕_u f)(ξ) = (2π)^{-1/2} (𝓕 f)(ξ / (2π))` on `L²(ℝ, F)`. -/
def unitaryFourierₗᵢ : Lp F 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ F).trans
    (scaledDilationL2ₗᵢ F (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))
      norm_fourierRescaleFactor)

/-- Almost-everywhere rescaling formula relating `unitaryFourierₗᵢ` to Mathlib's `𝓕` on `L²`. -/
theorem coeFn_unitaryFourierₗᵢ (f : Lp F 2 (volume : Measure ℝ)) :
    (unitaryFourierₗᵢ F f : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ •
        ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) (ξ / (2 * Real.pi)) := by
  filter_upwards [coeFn_scaledDilationL2ₗᵢ (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))
    norm_fourierRescaleFactor (𝓕 f : Lp F 2 (volume : Measure ℝ))] with ξ hξ
  rw [unitaryFourierₗᵢ, LinearIsometryEquiv.trans_apply]
  change (scaledDilationL2ₗᵢ F _ _ (𝓕 f) : ℝ → F) ξ = _
  rw [hξ, inv_mul_eq_div]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt (2 * Real.pi))⁻¹ _).symm

/-- On `L¹(ℝ, F) ∩ L²(ℝ, F)`, `unitaryFourierₗᵢ F f` agrees a.e. with
`(2π)^{-1/2} ∫ e^{-i x ξ} f(x) dx`. -/
theorem coeFn_unitaryFourierₗᵢ_of_integrable (f : Lp F 2 (volume : Measure ℝ))
    (hf : Integrable (f : ℝ → F) volume) :
    (unitaryFourierₗᵢ F f : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ •
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) • (f : ℝ → F) x := by
  have htoLp : (Lp.memLp f).toLp (f : ℝ → F) = f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hfour : ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) =ᵐ[volume] 𝓕 (f : ℝ → F) := by
    conv_lhs => rw [← htoLp]
    exact hf.coeFn_fourier_toLp (Lp.memLp f)
  filter_upwards [coeFn_unitaryFourierₗᵢ f,
    ae_comp_mul_left (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0)) hfour] with ξ h₁ h₂
  rw [h₁, div_eq_inv_mul, h₂, ← div_eq_inv_mul, real_fourier_div_two_pi]

/-- Almost-everywhere agreement of `unitaryFourierₗᵢ F u.toLp` and `fourierContinuousRep u`. -/
theorem coeFn_unitaryFourierₗᵢ_toLp (u : WeightedL2 F) :
    (unitaryFourierₗᵢ F u.toLp : ℝ → F) =ᵐ[volume] fourierContinuousRep u :=
  coeFn_unitaryFourierₗᵢ_of_integrable u.toLp u.integrable_toLp

/-- Sharp `L^∞` seminorm bound on `unitaryFourierₗᵢ F u.toLp` for `u : WeightedL2 F`. -/
theorem eLpNorm_top_unitaryFourierₗᵢ_le (u : WeightedL2 F) :
    eLpNorm (unitaryFourierₗᵢ F u.toLp) ∞ volume ≤
      ENNReal.ofReal (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖) := by
  rw [eLpNorm_congr_ae (coeFn_unitaryFourierₗᵢ_toLp u),
    eLpNorm_exponent_top (continuous_fourierContinuousRep u).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound
    (Filter.Eventually.of_forall fun ξ ↦ norm_fourierContinuousRep_le u ξ)

/-! #### Distributional derivative and `H¹(ℝ, F)` (`MemSobolev 1 2`) regularity -/

private def mulTwoPiCLE : ℝ ≃L[ℝ] ℝ :=
  { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi) (by positivity)
    continuous_toFun := continuous_const_smul _
    continuous_invFun := continuous_const_smul _ }

private theorem mulTwoPiCLE_apply (x : ℝ) : mulTwoPiCLE x = 2 * Real.pi * x := rfl

private theorem toTemperedDistribution_unitaryFourierₗᵢ_apply
    (f : Lp F 2 (volume : Measure ℝ)) (ψ : 𝓢(ℝ, ℂ)) :
    ((unitaryFourierₗᵢ F f : Lp F 2 (volume : Measure ℝ)) : 𝓢'(ℝ, F)) ψ =
      Real.sqrt (2 * Real.pi) •
        ∫ x : ℝ, (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE ψ)) x •
          (f : ℝ → F) x := by
  rw [Lp.toTemperedDistribution_apply]
  have hcongr : (fun ξ : ℝ ↦ ψ ξ • (unitaryFourierₗᵢ F f : ℝ → F) ξ) =ᵐ[volume]
      fun ξ : ℝ ↦ ψ ξ • ((Real.sqrt (2 * Real.pi))⁻¹ •
        ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) ((2 * Real.pi)⁻¹ * ξ)) := by
    filter_upwards [coeFn_unitaryFourierₗᵢ f] with ξ hξ; rw [hξ, div_eq_inv_mul]
  rw [integral_congr_ae hcongr]
  have h2π : 0 < 2 * Real.pi := by positivity
  have hcomp := Measure.integral_comp_mul_left
    (fun η : ℝ ↦ ψ (2 * Real.pi * η) •
      ((Real.sqrt (2 * Real.pi))⁻¹ • ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) η))
    (2 * Real.pi)⁻¹
  simp only [inv_inv, abs_of_pos h2π] at hcomp
  have hcomp' : ∫ ξ : ℝ, ψ ξ • ((Real.sqrt (2 * Real.pi))⁻¹ •
        ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) ((2 * Real.pi)⁻¹ * ξ)) =
      (2 * Real.pi) • ∫ η : ℝ,
        ψ (2 * Real.pi * η) • ((Real.sqrt (2 * Real.pi))⁻¹ •
          ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) η) := by
    convert hcomp using 2; ext ξ; congr 1; rw [← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul]
  rw [hcomp', ← integral_smul]
  have hsqrt : ∫ η : ℝ, (2 * Real.pi) •
      (ψ (2 * Real.pi * η) • ((Real.sqrt (2 * Real.pi))⁻¹ •
        ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) η)) =
      Real.sqrt (2 * Real.pi) • ∫ η : ℝ,
        ψ (2 * Real.pi * η) • ((𝓕 f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) η := by
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [smul_comm (2 * Real.pi) (ψ (2 * Real.pi * η)), smul_smul,
      smul_comm (Real.sqrt (2 * Real.pi)) (ψ (2 * Real.pi * η))]
    have hs : (Real.sqrt (2 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr h2π).ne'
    have hcoeff : (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * Real.pi) := by
      field_simp [hs]; exact (Real.sq_sqrt h2π.le).symm
    rw [hcoeff]
  rw [hsqrt]; congr 1
  let ψ₂ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE ψ
  have hψ₂ : ∀ η : ℝ, ψ₂ η = ψ (2 * Real.pi * η) := fun _ ↦ rfl
  simp_rw [← hψ₂]
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]

/-- Distributional derivative of the unitary Fourier transform on `WeightedL2 F`:
`∂₁ (𝓕_u u) = -i 𝓕_u (x u)` in `𝓢'(ℝ, F)`. -/
theorem lineDerivOp_one_unitaryFourierₗᵢ_toLp (u : WeightedL2 F) :
    ∂_{(1 : ℝ)} ((unitaryFourierₗᵢ F u.toLp : Lp F 2 (volume : Measure ℝ)) : 𝓢'(ℝ, F)) =
      (((-Complex.I) • unitaryFourierₗᵢ F u.momentLp : Lp F 2 (volume : Measure ℝ)) :
        𝓢'(ℝ, F)) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_smul,
    smul_apply, toTemperedDistribution_unitaryFourierₗᵢ_apply,
    toTemperedDistribution_unitaryFourierₗᵢ_apply]
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2πℂ : (2 : ℂ) * Real.pi ≠ 0 := by norm_cast
  let φ₂ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE φ
  have hchain : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE (-∂_{(1 : ℝ)} φ) =
      (-((2 * Real.pi)⁻¹ : ℝ) : ℂ) • ∂_{(1 : ℝ)} φ₂ := by
    ext η
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, mulTwoPiCLE_apply,
      neg_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    have hd : (∂_{(1 : ℝ)} φ₂) η = (2 * Real.pi : ℂ) * (∂_{(1 : ℝ)} φ) (2 * Real.pi * η) := by
      have hdiff := (φ.smooth 1).differentiable one_ne_zero
      have hf₁ := (hdiff (2 * Real.pi * η)).hasFDerivAt
      have hf₂ := hf₁.comp η ((hasFDerivAt_id η).const_mul (2 * Real.pi))
      have hφ₂_coe : (φ₂ : ℝ → ℂ) = (φ : ℝ → ℂ) ∘ fun y : ℝ ↦ 2 * Real.pi * y := rfl
      rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply, hφ₂_coe,
        hf₂.differentiableAt.lineDeriv_eq_fderiv, hf₁.differentiableAt.lineDeriv_eq_fderiv,
        hf₂.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; rfl
    rw [hd]; push_cast; field_simp [h2πℂ]
  rw [hchain, fourier_smul, smul_comm (-Complex.I) (Real.sqrt (2 * Real.pi))]
  congr 1; rw [← integral_smul]
  refine integral_congr_ae (u.ae_moment_eq.mono fun x hx ↦ ?_)
  dsimp only [φ₂]
  rw [smul_apply, SchwartzMap.fourier_lineDerivOp_apply, hx]
  have hinner : (⟪x, (1 : ℝ)⟫ : ℝ) = x := by simp [RCLike.inner_apply]
  rw [hinner]
  simp only [smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), ← smul_assoc]
  congr 1; push_cast; field_simp [h2πℂ]; rw [mul_comm (x : ℂ)]; rfl

/-- The unitary Fourier transform maps `WeightedL2 F` into `H¹(ℝ, F)` (`MemSobolev 1 2`). -/
theorem memSobolev_one_unitaryFourierₗᵢ_toLp (u : WeightedL2 F) :
    MemSobolev 1 2 ((unitaryFourierₗᵢ F u.toLp : Lp F 2 (volume : Measure ℝ)) : 𝓢'(ℝ, F)) := by
  have h1 : (1 : ℝ) = 0 + 1 := (zero_add 1).symm
  rw [h1, memSobolev_add_one_iff (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
  refine ⟨memSobolev_zero_iff.mpr ⟨unitaryFourierₗᵢ F u.toLp, rfl⟩, fun m ↦ ?_⟩
  have hm : ∂_{m} ((unitaryFourierₗᵢ F u.toLp : Lp F 2 (volume : Measure ℝ)) : 𝓢'(ℝ, F)) =
      (m : ℂ) • ∂_{(1 : ℝ)}
        ((unitaryFourierₗᵢ F u.toLp : Lp F 2 (volume : Measure ℝ)) : 𝓢'(ℝ, F)) := by
    conv_lhs =>
      rw [show m = m • (1 : ℝ) from (mul_one m).symm, lineDerivOp_left_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hm, lineDerivOp_one_unitaryFourierₗᵢ_toLp]
  exact (memSobolev_zero_iff.mpr ⟨(-Complex.I) • unitaryFourierₗᵢ F u.momentLp, rfl⟩).smul (m : ℂ)

end VectorFourier1D

end UnitaryFourier

/-! ### Part 3: Free 1D Schrödinger Group, Galilean Operator, and Dollard Factorization -/

section FreePropagatorAndGalilean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The free 1D Schrödinger propagator `U(t) = exp(i (t / 2) ∂_x²)` on `L²(ℝ, F)`. -/
def freePropagator (t : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  TauCeti.schrodingerPropagator (E := ℝ) F (t / 2)

theorem freePropagator_def (t : ℝ) :
    freePropagator F t = TauCeti.schrodingerPropagator (E := ℝ) F (t / 2) := by rfl

@[simp, grind =] theorem freePropagator_zero :
    freePropagator F 0 = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
  simp [freePropagator_def]

theorem freePropagator_add (s t : ℝ) :
    freePropagator F (s + t) = freePropagator F s ∘L freePropagator F t := by
  rw [freePropagator_def, freePropagator_def, freePropagator_def, add_div,
    TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_add]

theorem freePropagator_add_apply (s t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    freePropagator F (s + t) f = freePropagator F s (freePropagator F t f) := by
  rw [freePropagator_add, ContinuousLinearMap.comp_apply]

@[simp] theorem freePropagator_neg_apply_self (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    freePropagator F (-t) (freePropagator F t f) = f := by
  rw [← freePropagator_add_apply, neg_add_cancel, freePropagator_zero,
    ContinuousLinearMap.id_apply]

@[simp] theorem freePropagator_apply_neg_self (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    freePropagator F t (freePropagator F (-t) f) = f := by
  simpa using freePropagator_neg_apply_self (-t) f

@[simp] theorem norm_freePropagator_apply (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    ‖freePropagator F t f‖ = ‖f‖ := by
  rw [freePropagator_def, TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]

theorem continuous_freePropagator_apply (f : Lp F 2 (volume : Measure ℝ)) :
    Continuous fun t : ℝ ↦ freePropagator F t f := by
  simp only [freePropagator_def, TauCeti.schrodingerPropagator_def]
  exact (TauCeti.continuous_phasePropagator_apply TauCeti.laplacianSymbol f).comp
    (continuous_id.div_const 2)

variable (F) in
/-- Galilean evolution `J(t) (U(t) v) = U(t) (x v)` of `v : WeightedL2 F`. -/
def galileanJ (t : ℝ) (v : WeightedL2 F) : Lp F 2 (volume : Measure ℝ) :=
  freePropagator F t v.momentLp

theorem galileanJ_def (t : ℝ) (v : WeightedL2 F) :
    galileanJ F t v = freePropagator F t v.momentLp := by rfl

@[simp, grind =] theorem norm_galileanJ (t : ℝ) (v : WeightedL2 F) :
    ‖galileanJ F t v‖ = ‖v.momentLp‖ := by rw [galileanJ_def, norm_freePropagator_apply]

@[simp, grind =] theorem galileanJ_zero (v : WeightedL2 F) : galileanJ F 0 v = v.momentLp := by
  simp [galileanJ_def]

/-- Conservation of `‖U(t) v‖_{L²} + ‖J(t) U(t) v‖_{L²} = ‖v‖_{WeightedL2}`. -/
theorem norm_freePropagator_add_norm_galileanJ (t : ℝ) (v : WeightedL2 F) :
    ‖freePropagator F t v.toLp‖ + ‖galileanJ F t v‖ = ‖v‖ := by
  rw [norm_freePropagator_apply, norm_galileanJ, WeightedL2.norm_eq]

end FreePropagatorAndGalilean

section ChirpAndDollard

/-- Quadratic chirp phase `exp(i x² / (2 t))`. -/
def chirpPhase (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((x ^ 2 / (2 * t) : ℝ) : ℂ))

theorem chirpPhase_def (t x : ℝ) :
    chirpPhase t x = Complex.exp (Complex.I * ((x ^ 2 / (2 * t) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem norm_chirpPhase (t x : ℝ) : ‖chirpPhase t x‖ = 1 := by
  rw [chirpPhase_def, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem chirpPhase_neg_right (t x : ℝ) : chirpPhase t (-x) = chirpPhase t x := by
  simp [chirpPhase_def]

theorem chirpPhase_neg_mul_self (t x : ℝ) : chirpPhase (-t) x * chirpPhase t x = 1 := by
  rw [chirpPhase_def, chirpPhase_def, ← Complex.exp_add]
  have hreal : (x ^ 2 / (2 * -t) : ℝ) + x ^ 2 / (2 * t) = 0 := by
    rw [mul_neg, div_neg, neg_add_cancel]
  rw [← mul_add, ← Complex.ofReal_add, hreal, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem continuous_chirpPhase (t : ℝ) : Continuous (chirpPhase t) := by
  rw [funext (chirpPhase_def t)]; fun_prop

/-- Sharp pointwise bound `‖exp(i x² / (2t)) - 1‖ ≤ |t|^{-1/2} |x|` for `t ≠ 0`. -/
theorem norm_chirpPhase_sub_one_le {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ‖chirpPhase t x - 1‖ ≤ |t| ^ (-(1 / 2 : ℝ)) * |x| := by
  set θ : ℝ := x ^ 2 / (2 * t)
  have hsq_exp : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero, ← sq]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ |θ| / 2 :=
    calc Real.sin (θ / 2) ^ 2 = |Real.sin (θ / 2)| * |Real.sin (θ / 2)| := by rw [← sq_abs, sq]
      _ ≤ 1 * |θ / 2| := mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
          (abs_nonneg _) zero_le_one
      _ = |θ| / 2 := by rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hsq : ‖chirpPhase t x - 1‖ ^ 2 ≤ (|t| ^ (-(1 / 2 : ℝ)) * |x|) ^ 2 := by
    rw [chirpPhase_def, mul_comm Complex.I, hsq_exp]
    calc 4 * Real.sin (θ / 2) ^ 2 ≤ 2 * |θ| := by linarith
      _ = |t|⁻¹ * x ^ 2 := by
          simp only [θ, abs_div, abs_pow, sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          field_simp [ht_pos.ne']
      _ = (|t| ^ (-(1 / 2 : ℝ)) * |x|) ^ 2 := by
          rw [mul_pow, sq_abs, sq (|t| ^ _), ← Real.rpow_add ht_pos]
          have hexp : -(1 / 2 : ℝ) + -(1 / 2) = -1 := by norm_num
          rw [hexp, Real.rpow_neg_one]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Principal dispersive prefactor `(i t)^{-1/2}`. -/
def schrodingerPrefactor (t : ℝ) : ℂ := (Complex.I * (t : ℂ)) ^ (-(1 / 2 : ℂ))

theorem schrodingerPrefactor_def (t : ℝ) :
    schrodingerPrefactor t = (Complex.I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by rfl

/-- Modulus identity `‖(i t)^{-1/2}‖ = |t|^{-1/2}` (`t ≠ 0`). -/
theorem norm_schrodingerPrefactor {t : ℝ} (_ht : t ≠ 0) :
    ‖schrodingerPrefactor t‖ = |t| ^ (-(1 / 2 : ℝ)) := by
  have hexp : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [schrodingerPrefactor_def, hexp, Complex.norm_cpow_real, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

private theorem norm_schrodingerPrefactor_eq_inv_rpow {t : ℝ} (ht : t ≠ 0) :
    ‖schrodingerPrefactor t‖ = |t⁻¹| ^ (1 / 2 : ℝ) := by
  rw [norm_schrodingerPrefactor ht, abs_inv, Real.inv_rpow (abs_nonneg t),
    Real.rpow_neg (abs_nonneg t)]

private theorem memLp_chirpMul (p : ℝ≥0∞) (t : ℝ) (f : Lp ℂ p (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ chirpPhase t x * (f : ℝ → ℂ) x) p volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ chirpPhase t x * (f : ℝ → ℂ) x) volume :=
    (continuous_chirpPhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  change eLpNorm (fun x : ℝ ↦ chirpPhase t x * (f : ℝ → ℂ) x) p volume < ∞
  rw [eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable f)
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_chirpPhase, one_mul])]
  exact Lp.eLpNorm_lt_top f

/-- Unitary multiplication `f ↦ (x ↦ exp(i x² / (2t)) * f(x))` on `Lp ℂ p volume`. -/
def chirpMulLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    Lp ℂ p (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℝ) where
  toFun f := (memLp_chirpMul p t f).toLp _
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_chirpMul p t (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_chirpMul p t f).toLp _) ((memLp_chirpMul p t g).toLp _),
      (memLp_chirpMul p t f).coeFn_toLp, (memLp_chirpMul p t g).coeFn_toLp,
      Lp.coeFn_add f g] with x hfg hadd hf hg hfg_coe
    rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_coe, Pi.add_apply, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_chirpMul p t (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_chirpMul p t f).toLp _),
      (memLp_chirpMul p t f).coeFn_toLp, Lp.coeFn_smul c f] with x hcf hsmul hf hf_coe
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, Pi.smul_apply, hf, hf_coe, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ chirpPhase t x * (f : ℝ → ℂ) x) volume :=
      (continuous_chirpPhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    change ‖(memLp_chirpMul p t f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable f)
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_chirpPhase, one_mul])

theorem coeFn_chirpMulLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    (chirpMulLp p t f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ chirpPhase t x * (f : ℝ → ℂ) x :=
  (memLp_chirpMul p t f).coeFn_toLp

@[simp] theorem chirpMulLp_neg_apply_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    chirpMulLp p (-t) (chirpMulLp p t f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_chirpMulLp p (-t) (chirpMulLp p t f), coeFn_chirpMulLp p t f] with x h₁ h₂
  rw [h₁, h₂, ← mul_assoc, chirpPhase_neg_mul_self, one_mul]

/-- Unitary quadratic-chirp multiplication on `WeightedL2 ℂ`, with inverse
`chirpMulWeighted (-t)`. -/
def chirpMulWeighted (t : ℝ) : WeightedL2 ℂ ≃ₗᵢ[ℂ] WeightedL2 ℂ where
  toFun u := ⟨chirpMulLp 2 t u.toLp, chirpMulLp 2 t u.momentLp, by
    filter_upwards [coeFn_chirpMulLp 2 t u.momentLp, coeFn_chirpMulLp 2 t u.toLp,
      u.ae_moment_eq] with x hmom hto hu
    rw [hmom, hto, hu, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_eq_mul]; ring⟩
  map_add' u v := WeightedL2.ext <| by
    change chirpMulLp 2 t (u + v).toLp = chirpMulLp 2 t u.toLp + chirpMulLp 2 t v.toLp
    rw [WeightedL2.toLp_add, map_add]
  map_smul' c u := WeightedL2.ext <| by
    change chirpMulLp 2 t (c • u).toLp = c • chirpMulLp 2 t u.toLp
    rw [WeightedL2.toLp_smul, map_smul]
  invFun u := ⟨chirpMulLp 2 (-t) u.toLp, chirpMulLp 2 (-t) u.momentLp, by
    filter_upwards [coeFn_chirpMulLp 2 (-t) u.momentLp, coeFn_chirpMulLp 2 (-t) u.toLp,
      u.ae_moment_eq] with x hmom hto hu
    rw [hmom, hto, hu, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_eq_mul]; ring⟩
  left_inv u := WeightedL2.ext (chirpMulLp_neg_apply_self 2 t u.toLp)
  right_inv u := WeightedL2.ext (by simpa using chirpMulLp_neg_apply_self 2 (-t) u.toLp)
  norm_map' u := by
    change ‖chirpMulLp 2 t u.toLp‖ + ‖chirpMulLp 2 t u.momentLp‖ = ‖u.toLp‖ + ‖u.momentLp‖
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

@[simp, grind =] theorem toLp_chirpMulWeighted (t : ℝ) (u : WeightedL2 ℂ) :
    (chirpMulWeighted t u).toLp = chirpMulLp 2 t u.toLp := by rfl

@[simp, grind =] theorem momentLp_chirpMulWeighted (t : ℝ) (u : WeightedL2 ℂ) :
    (chirpMulWeighted t u).momentLp = chirpMulLp 2 t u.momentLp := by rfl

@[simp, grind =] theorem symm_chirpMulWeighted (t : ℝ) :
    (chirpMulWeighted t).symm = chirpMulWeighted (-t) := by
  ext u : 1; apply WeightedL2.ext; rfl

/-- Unitary parabolic dilation `(D(t) f)(x) = (i t)^{-1/2} f(x / t)` on `L²(ℝ, ℂ)` (`t ≠ 0`). -/
def schrodingerDilationL2 {t : ℝ} (ht : t ≠ 0) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  scaledDilationL2ₗᵢ ℂ (inv_ne_zero ht) (norm_schrodingerPrefactor_eq_inv_rpow ht)

theorem coeFn_schrodingerDilationL2 {t : ℝ} (ht : t ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (schrodingerDilationL2 ht f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ schrodingerPrefactor t * (f : ℝ → ℂ) (x / t) := by
  filter_upwards [coeFn_scaledDilationL2ₗᵢ (inv_ne_zero ht)
    (norm_schrodingerPrefactor_eq_inv_rpow ht) f] with x hx
  change (scaledDilationL2ₗᵢ ℂ _ _ f : ℝ → ℂ) x = _
  rw [hx, smul_eq_mul, inv_mul_eq_div]

theorem coeFn_schrodingerDilationL2_symm {t : ℝ} (ht : t ≠ 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ((schrodingerDilationL2 ht).symm g : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (schrodingerPrefactor t)⁻¹ * (g : ℝ → ℂ) (t * ξ) := by
  filter_upwards [coeFn_scaledDilationL2ₗᵢ_symm (inv_ne_zero ht)
    (norm_schrodingerPrefactor_eq_inv_rpow ht) g] with ξ hξ
  change ((scaledDilationL2ₗᵢ ℂ _ _).symm g : ℝ → ℂ) ξ = _
  rw [hξ, smul_eq_mul, inv_inv]

/-- Pointwise chirp-dilation `(M(t) D(t) g)(x) = exp(i x² / (2t)) (i t)^{-1/2} g(x / t)`. -/
def chirpDilationFun (t : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  chirpPhase t x * schrodingerPrefactor t * g (x / t)

theorem chirpDilationFun_def (t : ℝ) (g : ℝ → ℂ) :
    chirpDilationFun t g = fun x : ℝ ↦ chirpPhase t x * schrodingerPrefactor t * g (x / t) := by
  rfl

@[simp, grind =] theorem chirpDilationFun_apply (t : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    chirpDilationFun t g x = chirpPhase t x * schrodingerPrefactor t * g (x / t) := by rfl

/-- Exact `Lᵖ` scaling law of `chirpDilationFun t g` for all `p ≥ 1` and `t ≠ 0`. -/
theorem eLpNorm_chirpDilationFun {p : ℝ≥0∞} (_hp : 1 ≤ p) {t : ℝ} (ht : t ≠ 0) (g : ℝ → ℂ) :
    eLpNorm (chirpDilationFun t g) p volume =
      ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ) + (p⁻¹).toReal)) * eLpNorm g p volume := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hpref_ne : schrodingerPrefactor t ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < |t| ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
    rw [← norm_schrodingerPrefactor ht, h0, norm_zero] at this; exact lt_irrefl _ this
  have hqm : QuasiMeasurePreserving (fun x : ℝ ↦ t⁻¹ * x) volume volume :=
    ⟨(measurable_const_mul _).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [Real.map_volume_mul_left (inv_ne_zero ht), smul_apply, hs, smul_zero]⟩
  by_cases hg : AEStronglyMeasurable g volume
  · have hgdil : AEStronglyMeasurable (fun x : ℝ ↦ g (t⁻¹ * x)) volume :=
      hg.comp_quasiMeasurePreserving hqm
    have hcd : AEStronglyMeasurable (chirpDilationFun t g) volume := by
      have heq : chirpDilationFun t g =
          fun x : ℝ ↦ (chirpPhase t x * schrodingerPrefactor t) * g (t⁻¹ * x) :=
        funext fun x ↦ by simp [chirpDilationFun_apply, inv_mul_eq_div]
      exact heq ▸ ((continuous_chirpPhase t).mul continuous_const).aestronglyMeasurable.mul hgdil
    rw [eLpNorm_congr_norm_ae hcd (hgdil.const_smul (|t| ^ (-(1 / 2 : ℝ)) : ℝ))
      (Filter.Eventually.of_forall fun x ↦ by
        rw [chirpDilationFun_apply, Pi.smul_apply, norm_mul, norm_mul, norm_chirpPhase, one_mul,
          norm_schrodingerPrefactor ht, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_eq_div]),
      eLpNorm_const_smul, eLpNorm_comp_mul_left_real p (inv_ne_zero ht), ← mul_assoc]
    congr 1
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), abs_inv,
      Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht_pos]
  · have hcd : ¬ AEStronglyMeasurable (chirpDilationFun t g) volume := fun h ↦ hg <| by
      have hc_inv : Continuous (fun x : ℝ ↦ chirpPhase (-t) x * (schrodingerPrefactor t)⁻¹) :=
        (continuous_chirpPhase (-t)).mul continuous_const
      have hmul : AEStronglyMeasurable (fun x : ℝ ↦ g (t⁻¹ * x)) volume :=
        (hc_inv.aestronglyMeasurable.mul h).congr
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply]; rw [chirpDilationFun_apply, inv_mul_eq_div]
            have h1 : chirpPhase (-t) x * (schrodingerPrefactor t)⁻¹ *
                (chirpPhase t x * schrodingerPrefactor t * g (x / t)) =
                (chirpPhase (-t) x * chirpPhase t x) *
                  ((schrodingerPrefactor t)⁻¹ * schrodingerPrefactor t) * g (x / t) := by ring
            rw [h1, chirpPhase_neg_mul_self, inv_mul_cancel₀ hpref_ne, one_mul, one_mul])
      have hqm' : QuasiMeasurePreserving (fun y : ℝ ↦ t * y) volume volume :=
        ⟨(measurable_const_mul _).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
          rw [Real.map_volume_mul_left ht, smul_apply, hs, smul_zero]⟩
      have h' := hmul.comp_quasiMeasurePreserving hqm'
      rwa [show ((fun x : ℝ ↦ g (t⁻¹ * x)) ∘ fun y : ℝ ↦ t * y) = g from
        funext fun y ↦ by simp [inv_mul_cancel_left₀ ht]] at h'
    rw [eLpNorm_of_not_aestronglyMeasurable hcd, eLpNorm_of_not_aestronglyMeasurable hg,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht_pos _)).ne']

/-! #### Dollard Factorization, Chirp–Fourier Intertwining, and Asymptotic Bounds -/

private theorem schrodingerKernel_half_eq {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    TauCeti.schrodingerKernel (t / 2) (x - y) =
      chirpPhase t x * schrodingerPrefactor t * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (-Complex.I * (y : ℂ) * ((x / t : ℝ) : ℂ)) * chirpPhase t y := by
  rw [TauCeti.schrodingerKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℂ) / 2 = (1 / 2 : ℂ) := by simp
  have hbase : (4 * (Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * (t : ℂ)) := by push_cast; ring
  have h2π_pos : 0 < 2 * Real.pi := by positivity
  have hit_ne : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have h2π_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2π_pos.ne'
  have hpref : (((4 * (Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ) * Complex.I) ^
      ((Module.finrank ℝ ℝ : ℂ) / 2))⁻¹) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * schrodingerPrefactor t := by
    rw [hfin, hbase, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero (mul_ne_zero h2π_ne hit_ne),
      Complex.log_ofReal_mul h2π_pos hit_ne, add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero hit_ne, ← schrodingerPrefactor_def]
    congr 1
    have hexp : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos h2π_pos,
      Real.rpow_neg h2π_pos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hphase : Complex.exp (((‖x - y‖ ^ 2 / (4 * (t / 2)) : ℝ) : ℂ) * Complex.I) =
      chirpPhase t x * Complex.exp (-Complex.I * (y : ℂ) * ((x / t : ℝ) : ℂ)) * chirpPhase t y := by
    rw [chirpPhase_def, chirpPhase_def, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [Real.norm_eq_abs, sq_abs]
    have hreal : (x - y) ^ 2 / (4 * (t / 2)) =
        x ^ 2 / (2 * t) - y * (x / t) + y ^ 2 / (2 * t) := by field_simp [ht]; ring
    rw [hreal]; push_cast; ring
  rw [hpref, hphase]; ring

/-- **1D Dollard Factorization** (`t ≠ 0`): `U(t) f = M(t) D(t) 𝓕_u (M(t) f)` on `L²(ℝ, ℂ)`. -/
theorem freePropagator_eq_dollard {t : ℝ} (ht : t ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freePropagator ℂ t f =
      chirpMulLp 2 t (schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ (chirpMulLp 2 t f))) := by
  have hcont_rhs : Continuous (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦
      chirpMulLp 2 t (schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ (chirpMulLp 2 t h)))) :=
    (chirpMulLp 2 t).continuous.comp <| (schrodingerDilationL2 ht).continuous.comp <|
      (unitaryFourierₗᵢ ℂ).continuous.comp (chirpMulLp 2 t).continuous
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer (freePropagator ℂ t).continuous hcont_rhs ?_) f
  ext φ : 1
  dsimp only [Function.comp_apply]
  set g : Lp ℂ 2 (volume : Measure ℝ) := SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume φ
  have hg_int : Integrable (g : ℝ → ℂ) volume :=
    (φ.integrable (μ := volume)).congr (φ.coeFn_toLp 2 volume).symm
  have hMg_int : Integrable (chirpMulLp 2 t g : ℝ → ℂ) volume :=
    (hg_int.bdd_mul (c := 1) (continuous_chirpPhase t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (norm_chirpPhase t x).le)).congr
        (coeFn_chirpMulLp 2 t g).symm
  apply Lp.ext
  filter_upwards [TauCeti.schrodingerPropagator_ae_eq_integral (E := ℝ) (F := ℂ)
      (div_ne_zero ht two_ne_zero) g hg_int,
    coeFn_chirpMulLp 2 t (schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ (chirpMulLp 2 t g))),
    coeFn_schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ (chirpMulLp 2 t g)),
    ae_comp_mul_left (inv_ne_zero ht)
      (coeFn_unitaryFourierₗᵢ_of_integrable (chirpMulLp 2 t g) hMg_int)] with
      x hx_ker hx_M hx_D hx_F
  rw [freePropagator_def, hx_ker, hx_M, hx_D, div_eq_inv_mul x t, hx_F, ← div_eq_inv_mul x t]
  simp only [Complex.real_smul, smul_eq_mul]; push_cast
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ((coeFn_chirpMulLp 2 t g).mono fun y hy ↦ ?_)
  dsimp only; rw [hy, schrodingerKernel_half_eq ht x y]; push_cast; ring

private def parityLpₗᵢ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  scaledDilationL2ₗᵢ ℂ (neg_ne_zero.mpr one_ne_zero) (α := 1) (by simp)

private theorem coeFn_parityLpₗᵢ (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (parityLpₗᵢ f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (f : ℝ → ℂ) (-x) := by
  filter_upwards [coeFn_scaledDilationL2ₗᵢ (neg_ne_zero.mpr one_ne_zero) (α := 1) (by simp) f] with
    x hx
  change (scaledDilationL2ₗᵢ ℂ _ _ f : ℝ → ℂ) x = _; simpa using hx

private theorem unitaryFourierₗᵢ_unitaryFourierₗᵢ (f : Lp ℂ 2 (volume : Measure ℝ)) :
    unitaryFourierₗᵢ ℂ (unitaryFourierₗᵢ ℂ f) = parityLpₗᵢ f := by
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer
      ((unitaryFourierₗᵢ ℂ).continuous.comp (unitaryFourierₗᵢ ℂ).continuous)
      parityLpₗᵢ.continuous ?_) f
  ext φ : 1
  dsimp only [Function.comp_apply]
  set g : Lp ℂ 2 (volume : Measure ℝ) := SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume φ
  have hg_eq : g = φ.toLp 2 volume := rfl
  have h2π : 0 < 2 * Real.pi := by positivity
  let ψ : 𝓢(ℝ, ℂ) := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulTwoPiCLE.symm (𝓕 φ)
  have hψ_apply : ∀ ξ : ℝ, ψ ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) (ξ / (2 * Real.pi)) := fun ξ ↦ by
    simp only [ψ, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, smul_eq_mul]
    congr 2
    exact mulTwoPiCLE.injective (by
      rw [mulTwoPiCLE.apply_symm_apply, mulTwoPiCLE_apply, mul_div_cancel₀ _ h2π.ne'])
  have h1_eq_ψ : unitaryFourierₗᵢ ℂ g = ψ.toLp 2 volume := by
    rw [unitaryFourierₗᵢ, LinearIsometryEquiv.trans_apply]
    have hfg : (Lp.fourierTransformₗᵢ ℝ ℂ) g = (𝓕 φ : 𝓢(ℝ, ℂ)).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq φ
    rw [hfg]; apply Lp.ext
    filter_upwards [coeFn_scaledDilationL2ₗᵢ (inv_ne_zero h2π.ne') norm_fourierRescaleFactor
        ((𝓕 φ : 𝓢(ℝ, ℂ)).toLp 2 volume),
      ae_comp_mul_left (inv_ne_zero h2π.ne') ((𝓕 φ).coeFn_toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with ξ hξ₁ hξ₂ hξ₃
    change (scaledDilationL2ₗᵢ ℂ _ _ _ : ℝ → ℂ) ξ = _
    rw [hξ₁, hξ₂, hξ₃, hψ_apply, smul_eq_mul, inv_mul_eq_div]; push_cast; rfl
  apply Lp.ext
  filter_upwards [coeFn_unitaryFourierₗᵢ_of_integrable (ψ.toLp 2 volume)
      ((ψ.integrable (μ := volume)).congr (ψ.coeFn_toLp 2 volume).symm),
    coeFn_parityLpₗᵢ g,
    ae_comp_mul_left (neg_ne_zero.mpr one_ne_zero) (φ.coeFn_toLp 2 volume)] with x hx₁ hx₂ hx₃
  rw [h1_eq_ψ, hx₁, hx₂, hg_eq]
  have hneg : (-1 : ℝ) * x = -x := by ring
  rw [← hneg, hx₃, hneg]
  have hint_congr :
      ∫ y : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) • (ψ.toLp 2 volume : ℝ → ℂ) y =
        ∫ y : ℝ, ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) *
            (𝓕 φ : 𝓢(ℝ, ℂ)) (y / (2 * Real.pi))) :=
    integral_congr_ae ((ψ.coeFn_toLp 2 volume).mono fun y hy ↦ by
      dsimp only; rw [hy, hψ_apply, smul_eq_mul]; ring)
  rw [Complex.real_smul, hint_congr, integral_const_mul, Complex.ofReal_inv, ← mul_assoc]
  have hsub := Measure.integral_comp_mul_left
    (fun η : ℝ ↦ Complex.exp (-Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) * (x : ℂ)) *
      (𝓕 φ : 𝓢(ℝ, ℂ)) η) (2 * Real.pi)⁻¹
  simp only [inv_inv, abs_of_pos h2π, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at hsub
  have hsub' : ∫ y : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) *
        (𝓕 φ : 𝓢(ℝ, ℂ)) (y / (2 * Real.pi)) =
      ((2 * Real.pi : ℝ) : ℂ) * (𝓕⁻ (𝓕 φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) (-x) := by
    have hstep : ∫ y : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) *
          (𝓕 φ : 𝓢(ℝ, ℂ)) (y / (2 * Real.pi)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ η : ℝ,
          Complex.exp (-Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) * (x : ℂ)) *
            (𝓕 φ : 𝓢(ℝ, ℂ)) η := by
      convert hsub using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [mul_inv_cancel_left₀ h2π.ne' y, div_eq_inv_mul]
    rw [hstep, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [smul_eq_mul]; congr 2
    have hinner : (2 * Real.pi * ⟪η, -x⟫ : ℝ) = -(2 * Real.pi * η * x) := by
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hinner]; push_cast; ring
  rw [hsub', fourierInv_fourier_eq, ← mul_assoc]
  have hcoeff : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    norm_cast
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2π).ne'
    field_simp [hs]
    exact (Real.sq_sqrt h2π.le).symm
  rw [hcoeff, one_mul]

private theorem unitaryFourierₗᵢ_freePropagator_neg_inv {t : ℝ} (ht : t ≠ 0)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    unitaryFourierₗᵢ ℂ (freePropagator ℂ (-1 / t) h) = chirpMulLp 2 t (unitaryFourierₗᵢ ℂ h) := by
  apply Lp.ext
  set s : ℝ := (-1 / t) / 2
  have hfour := ae_comp_mul_left (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))
    (TauCeti.coeFn_fourier_phasePropagator TauCeti.laplacianSymbol s h)
  filter_upwards [coeFn_unitaryFourierₗᵢ (freePropagator ℂ (-1 / t) h),
    coeFn_chirpMulLp 2 t (unitaryFourierₗᵢ ℂ h),
    coeFn_unitaryFourierₗᵢ h, hfour] with ξ h₁ h₂ h₃ h₄
  have hfp : freePropagator ℂ (-1 / t) h =
      TauCeti.phasePropagator ℂ TauCeti.laplacianSymbol s h := by
    rw [freePropagator_def, TauCeti.schrodingerPropagator_def]
  rw [h₁, hfp, h₂, h₃, show ξ / (2 * Real.pi) = (2 * Real.pi)⁻¹ * ξ from div_eq_inv_mul _ _, h₄]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, TauCeti.phaseSymbol_apply,
    TauCeti.laplacianSymbol_apply, chirpPhase_def]
  have hexp : Complex.exp
      (((s * -(4 * Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ * ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((ξ ^ 2 / (2 * t) : ℝ) : ℂ)) := by
    congr 1
    have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [Real.norm_eq_abs, sq_abs]
    have hreal : s * -(4 * Real.pi ^ 2 * ((2 * Real.pi)⁻¹ * ξ) ^ 2) = ξ ^ 2 / (2 * t) := by
      simp only [s]; field_simp [ht, h2π]; ring
    rw [hreal, mul_comm]
  rw [hexp]; ring

/-- **Chirp–Fourier Intertwining Identity** (`t ≠ 0`):
`𝓕_u (M(t) f) = U(-1 / t) (𝓕_u f)` on `L²(ℝ, ℂ)`. -/
theorem unitaryFourierₗᵢ_chirpMulLp {t : ℝ} (ht : t ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    unitaryFourierₗᵢ ℂ (chirpMulLp 2 t f) = freePropagator ℂ (-1 / t) (unitaryFourierₗᵢ ℂ f) := by
  apply (unitaryFourierₗᵢ ℂ).injective
  rw [unitaryFourierₗᵢ_unitaryFourierₗᵢ, unitaryFourierₗᵢ_freePropagator_neg_inv ht,
    unitaryFourierₗᵢ_unitaryFourierₗᵢ]
  apply Lp.ext
  filter_upwards [coeFn_parityLpₗᵢ (chirpMulLp 2 t f),
    ae_comp_mul_left (neg_ne_zero.mpr one_ne_zero) (coeFn_chirpMulLp 2 t f),
    coeFn_chirpMulLp 2 t (parityLpₗᵢ f), coeFn_parityLpₗᵢ f] with x h₁ h₂ h₃ h₄
  have hneg : (-1 : ℝ) * x = -x := by ring
  rw [h₁, ← hneg, h₂, hneg, h₃, h₄, chirpPhase_neg_right]

/-- **Asymptotic Dollard Factorization** (`t ≠ 0`):
`U(t) f = M(t) D(t) U(-1 / t) (𝓕_u f)` on `L²(ℝ, ℂ)`. -/
theorem freePropagator_eq_chirp_dilation_freePropagator_inv {t : ℝ} (ht : t ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freePropagator ℂ t f = chirpMulLp 2 t
      (schrodingerDilationL2 ht (freePropagator ℂ (-1 / t) (unitaryFourierₗᵢ ℂ f))) := by
  rw [freePropagator_eq_dollard ht f, unitaryFourierₗᵢ_chirpMulLp ht f]

/-- Quantitative `L²` near-identity bound for `U(-1 / t) - 1` on `𝓕_u u` (`u : WeightedL2 ℂ`). -/
theorem norm_freePropagator_neg_inv_sub_le {t : ℝ} (ht : t ≠ 0) (u : WeightedL2 ℂ) :
    ‖freePropagator ℂ (-1 / t) (unitaryFourierₗᵢ ℂ u.toLp) - unitaryFourierₗᵢ ℂ u.toLp‖ ≤
      |t| ^ (-(1 / 2 : ℝ)) * ‖u.momentLp‖ := by
  rw [← unitaryFourierₗᵢ_chirpMulLp ht u.toLp, ← map_sub, LinearIsometryEquiv.norm_map]
  have hbound : ∀ᵐ x : ℝ ∂volume,
      ‖(chirpMulLp 2 t u.toLp - u.toLp : Lp ℂ 2 (volume : Measure ℝ)) x‖ ≤
        |t| ^ (-(1 / 2 : ℝ)) * ‖u.momentLp x‖ + 0 * ‖u.momentLp x‖ := by
    filter_upwards [Lp.coeFn_sub (chirpMulLp 2 t u.toLp) u.toLp, coeFn_chirpMulLp 2 t u.toLp,
      u.ae_moment_eq] with x hsub hM hmom
    rw [hsub, Pi.sub_apply, hM, ← sub_one_mul, norm_mul, zero_mul, add_zero, hmom, norm_smul,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_chirpPhase_sub_one_le ht x) (norm_nonneg _)
  simpa using MeasureTheory.Lp.norm_le_add_of_ae_norm_le (by positivity) le_rfl hbound

/-- Quantitative `L^∞` near-identity bound for `U(-1 / t) - 1` on `𝓕_u u` (`u : WeightedL2 ℂ`). -/
theorem eLpNorm_top_freePropagator_neg_inv_sub_le {t : ℝ} (ht : t ≠ 0) (u : WeightedL2 ℂ) :
    eLpNorm (freePropagator ℂ (-1 / t) (unitaryFourierₗᵢ ℂ u.toLp) - unitaryFourierₗᵢ ℂ u.toLp)
        ∞ volume ≤
      ENNReal.ofReal (Real.sqrt 2 * |t| ^ (-(1 / 4 : ℝ)) * ‖u.momentLp‖) := by
  set v : WeightedL2 ℂ := chirpMulWeighted t u - u
  have hv_to : v.toLp = chirpMulLp 2 t u.toLp - u.toLp := by simp [v]
  have hv_mo : v.momentLp = chirpMulLp 2 t u.momentLp - u.momentLp := by simp [v]
  have hv_eq : freePropagator ℂ (-1 / t) (unitaryFourierₗᵢ ℂ u.toLp) - unitaryFourierₗᵢ ℂ u.toLp =
      unitaryFourierₗᵢ ℂ v.toLp := by rw [hv_to, map_sub, unitaryFourierₗᵢ_chirpMulLp ht]
  rw [hv_eq]
  refine (eLpNorm_top_unitaryFourierₗᵢ_le v).trans (ENNReal.ofReal_le_ofReal ?_)
  have hv_toLp : ‖v.toLp‖ ≤ |t| ^ (-(1 / 2 : ℝ)) * ‖u.momentLp‖ := by
    have hnorm := norm_freePropagator_neg_inv_sub_le ht u
    rw [← unitaryFourierₗᵢ_chirpMulLp ht u.toLp, ← map_sub, LinearIsometryEquiv.norm_map] at hnorm
    rwa [hv_to]
  have hv_mom : ‖v.momentLp‖ ≤ 2 * ‖u.momentLp‖ := by
    rw [hv_mo]
    calc ‖chirpMulLp 2 t u.momentLp - u.momentLp‖
        ≤ ‖chirpMulLp 2 t u.momentLp‖ + ‖u.momentLp‖ := norm_sub_le _ _
      _ = 2 * ‖u.momentLp‖ := by rw [LinearIsometry.norm_map]; ring
  calc Real.sqrt ‖v.toLp‖ * Real.sqrt ‖v.momentLp‖
      ≤ Real.sqrt (|t| ^ (-(1 / 2 : ℝ)) * ‖u.momentLp‖) * Real.sqrt (2 * ‖u.momentLp‖) :=
        mul_le_mul (Real.sqrt_le_sqrt hv_toLp) (Real.sqrt_le_sqrt hv_mom)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * |t| ^ (-(1 / 4 : ℝ)) * ‖u.momentLp‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
          Real.sqrt_eq_rpow (|t| ^ _), ← Real.rpow_mul (abs_nonneg t)]
        have hexp : -(1 / 2 : ℝ) * (1 / 2 : ℝ) = -(1 / 4 : ℝ) := by norm_num
        rw [hexp]
        have hmul : (Real.sqrt ‖u.momentLp‖) * (Real.sqrt ‖u.momentLp‖) = ‖u.momentLp‖ :=
          Real.mul_self_sqrt (norm_nonneg _)
        linear_combination (Real.sqrt 2 * |t| ^ (-(1 / 4 : ℝ))) * hmul

/-- **Sharp Dispersive `L^∞` Estimate on `WeightedL2 ℂ`** (`t ≠ 0`):
`‖U(t) u‖_{L^∞} ≤ |t|^{-1/2} ‖u‖_{L²}^{1/2} ‖x u‖_{L²}^{1/2}`. -/
theorem eLpNorm_top_freePropagator_toLp_le {t : ℝ} (ht : t ≠ 0) (u : WeightedL2 ℂ) :
    eLpNorm (freePropagator ℂ t u.toLp) ∞ volume ≤
      ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖)) := by
  rw [freePropagator_eq_dollard ht u.toLp]
  set v : WeightedL2 ℂ := chirpMulWeighted t u
  have hv_to : v.toLp = chirpMulLp 2 t u.toLp := by simp [v]
  have hae : (chirpMulLp 2 t
      (schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ (chirpMulLp 2 t u.toLp))) : ℝ → ℂ) =ᵐ[volume]
      chirpDilationFun t (unitaryFourierₗᵢ ℂ v.toLp : ℝ → ℂ) := by
    rw [← hv_to]
    filter_upwards [coeFn_chirpMulLp 2 t (schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ v.toLp)),
      coeFn_schrodingerDilationL2 ht (unitaryFourierₗᵢ ℂ v.toLp)] with x hx₁ hx₂
    rw [hx₁, hx₂, chirpDilationFun_apply, mul_assoc]
  rw [eLpNorm_congr_ae hae, eLpNorm_chirpDilationFun le_top ht]
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
  calc ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) * eLpNorm (unitaryFourierₗᵢ ℂ v.toLp) ∞ volume
      ≤ ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (Real.sqrt ‖v.toLp‖ * Real.sqrt ‖v.momentLp‖) := by
        gcongr; exact eLpNorm_top_unitaryFourierₗᵢ_le v
    _ = ENNReal.ofReal
          (|t| ^ (-(1 / 2 : ℝ)) * (Real.sqrt ‖u.toLp‖ * Real.sqrt ‖u.momentLp‖)) := by
        have hto : ‖v.toLp‖ = ‖u.toLp‖ := by simp [v]
        have hmom : ‖v.momentLp‖ = ‖u.momentLp‖ := by simp [v]
        rw [hto, hmom, ← ENNReal.ofReal_mul (by positivity)]

end ChirpAndDollard

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nonzero Gaussian witness `x ↦ exp(-x²)` in `WeightedL2 ℂ`. -/
def gaussianWeightedL2 : WeightedL2 ℂ :=
  WeightedL2.ofSchwartz (SchwartzMap.gaussian (V := ℝ) (b := 1) (by norm_num))

/-- Almost-everywhere pointwise formula for `gaussianWeightedL2`: `x ↦ exp(-x²)`. -/
theorem coeFn_toLp_gaussianWeightedL2 :
    (gaussianWeightedL2.toLp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2) := by
  filter_upwards [WeightedL2.coeFn_toLp_ofSchwartz
    (SchwartzMap.gaussian (V := ℝ) (b := 1) (by norm_num))] with x hx
  rw [gaussianWeightedL2, hx, SchwartzMap.gaussian_apply, Real.norm_eq_abs]
  congr 1
  have hsq : (((|x| : ℝ) : ℂ) ^ 2) = (x : ℂ) ^ 2 := by norm_cast; exact sq_abs x
  rw [hsq, neg_one_mul]

/-- Positive non-vacuity witness: `gaussianWeightedL2` is a nonzero inhabitant of `WeightedL2 ℂ`. -/
theorem gaussianWeightedL2_ne_zero : gaussianWeightedL2 ≠ 0 := by
  intro h0
  have hae : (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) =ᵐ[volume] (0 : ℝ → ℂ) :=
    coeFn_toLp_gaussianWeightedL2.symm.trans
      (by rw [h0, WeightedL2.toLp_zero]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
  have h1 := congrFun ((Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_zero).mp hae) 0
  simp at h1

/-- The algebraic tail `(1 + x²)^{-1/2}` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_inv_sqrt_one_add_sq :
    MemLp (fun x : ℝ ↦ (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (integrable_inv_one_add_sq.congr ?_)
  filter_upwards with x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    sq ((1 + x ^ 2) ^ _), ← Real.rpow_add hpos]
  have hexp : -(1 / 2 : ℝ) + -(1 / 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

/-- Negative sharpness witness: `x ↦ x (1 + x²)^{-1/2}` does NOT belong to `L²(ℝ, ℂ)`. -/
theorem not_memLp_mul_inv_sqrt_one_add_sq :
    ¬ MemLp (fun x : ℝ ↦ (x : ℂ) * (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) 2 volume := by
  intro hmem
  have hint : IntegrableOn
      (fun x : ℝ ↦ ‖(x : ℂ) * (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2)
      (Set.Ici (1 : ℝ)) volume :=
    (hmem.integrable_norm_pow (by norm_num)).integrableOn
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ici (1 : ℝ)) volume := by
    refine Integrable.mono' hint measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, sq_abs,
      sq ((1 + x ^ 2) ^ _), ← Real.rpow_add hpos]
    have hexp : -(1 / 2 : ℝ) + -(1 / 2) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hpos]; nlinarith
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · norm_num at h0
  · simp [Real.volume_Ici] at hfin

end Witnesses

end SchrodingerGroup
