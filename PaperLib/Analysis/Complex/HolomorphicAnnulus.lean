module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Complex.Laurent.Basic

/-!
# Bounded Holomorphic Functions on Concentric Annuli and Disks

This module develops Banach-space structures and analytic operations on bounded holomorphic
functions defined on open disks $D_r = \{z \in \mathbb{C} : |z| < r\}$ and concentric open annuli
$A_r = \{z \in \mathbb{C} : r^{-1} < |z| < r\}$, built directly on
`TauCeti.boundedHolomorphicFunctions`.

## Main declarations

* `Complex.HolomorphicAnnulus.openDisk`, `Complex.HolomorphicAnnulus.openAnnulus`:
  open disk and symmetric open annulus in $\mathbb{C}$ as `TopologicalSpace.Opens ℂ`, together
  with symmetry, inclusion, and connectedness lemmas (`isConnected_openDisk`,
  `isConnected_openAnnulus`).
* `Complex.HolomorphicAnnulus.BoundedHolomorphicDisk`,
  `Complex.HolomorphicAnnulus.BoundedHolomorphicAnnulus`:
  Banach spaces of bounded holomorphic $E$-valued functions on $D_r$ and $A_r$.
* `Complex.HolomorphicAnnulus.diskToAnnulus`,
  `Complex.HolomorphicAnnulus.injective_diskToAnnulus`:
  contractive restriction operator from $D_r$ to $A_r$ and its injectivity for $1 < r$.
* `Complex.HolomorphicAnnulus.starInvolution`,
  `Complex.HolomorphicAnnulus.starInvolution_involutive`,
  `Complex.HolomorphicAnnulus.starInvolution_eq_self_iff_real_on_unitCircle`:
  Schwarz reflection involution $f \mapsto (z \mapsto \overline{f(\bar{z}^{-1})})$ as an
  $\mathbb{R}$-linear isometry on bounded holomorphic functions on $A_r$, characterizing
  fixed points as functions taking real values on the unit circle.
* `Complex.HolomorphicAnnulus.rotInvariantAnnulus`, `Complex.HolomorphicAnnulus.rotInvariantDisk`,
  `Complex.HolomorphicAnnulus.realSymAnnulus`, `Complex.HolomorphicAnnulus.realSymDisk`,
  `Complex.HolomorphicAnnulus.realRotInvariantAnnulus`,
  `Complex.HolomorphicAnnulus.realRotInvariantDisk`:
  closed rotation-invariant and real-symmetric Banach subspaces with named `CompleteSpace`
  instances and reality along the real axis.
* `Complex.HolomorphicAnnulus.laurentCoeff`, `Complex.HolomorphicAnnulus.norm_laurentCoeff_le`,
  `Complex.HolomorphicAnnulus.laurentCoeff_const`, `Complex.HolomorphicAnnulus.laurentCoeffCLM`:
  Laurent coefficients on the unit circle via `circleIntegral`, linearity, Cauchy bound, and
  evaluation on constants.
* `Complex.HolomorphicAnnulus.quadQuot`, `Complex.HolomorphicAnnulus.tendsto_quadQuot_zero`,
  `Complex.HolomorphicAnnulus.tendsto_quadQuot_zero_of_contDiffAt`:
  quadratic difference quotient $t \mapsto t^{-2} f(t)$ (extended by $\frac{1}{2} f''(0)$ at
  $t = 0$) and its continuity at the origin for functions vanishing to second order.
* `Complex.HolomorphicAnnulus.powSixDisk`,
  `Complex.HolomorphicAnnulus.powSixDisk_mem_realRotInvariantDisk`:
  explicit non-vacuity witness $z \mapsto z^6$ invariant under sixfold rotation and conjugation.
-/

public section

namespace Complex.HolomorphicAnnulus

open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction Topology
open TauCeti.BoundedHolomorphicFunctions

noncomputable section

/-! ### Open disks and concentric annuli -/

/-- The open disk of radius `r` centered at `0` in `ℂ`, as an element of `Opens ℂ`. -/
def openDisk (r : ℝ) : Opens ℂ :=
  ⟨Metric.ball 0 r, isOpen_ball⟩

theorem openDisk_def (r : ℝ) : (openDisk r : Set ℂ) = Metric.ball 0 r := by rfl

@[simp]
theorem mem_openDisk {r : ℝ} {z : ℂ} : z ∈ openDisk r ↔ ‖z‖ < r := by
  change z ∈ Metric.ball (0 : ℂ) r ↔ ‖z‖ < r
  simp [Metric.mem_ball, dist_zero_right]

/-- The symmetric open annulus `{z : ℂ | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}` as an element of `Opens ℂ`. -/
def openAnnulus (r : ℝ) : Opens ℂ :=
  ⟨{z : ℂ | r⁻¹ < ‖z‖ ∧ ‖z‖ < r},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

theorem openAnnulus_def (r : ℝ) :
    (openAnnulus r : Set ℂ) = {z : ℂ | r⁻¹ < ‖z‖ ∧ ‖z‖ < r} := by rfl

@[simp]
theorem mem_openAnnulus {r : ℝ} {z : ℂ} : z ∈ openAnnulus r ↔ r⁻¹ < ‖z‖ ∧ ‖z‖ < r :=
  Iff.rfl

theorem zero_mem_openDisk {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ openDisk r := by
  simpa using hr

theorem one_mem_openAnnulus {r : ℝ} (hr : 1 < r) : (1 : ℂ) ∈ openAnnulus r := by
  rw [mem_openAnnulus, norm_one]
  exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩

theorem unitCircle_subset_openAnnulus {r : ℝ} (hr : 1 < r) :
    Metric.sphere (0 : ℂ) 1 ⊆ (openAnnulus r : Set ℂ) := by
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [SetLike.mem_coe, mem_openAnnulus, hz]
  exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩

theorem openAnnulus_le_openDisk {r : ℝ} : openAnnulus r ≤ openDisk r := by
  intro z hz
  rw [mem_openDisk]
  exact (mem_openAnnulus.mp hz).2

theorem ne_zero_of_mem_openAnnulus {r : ℝ} {z : ℂ} (hz : z ∈ openAnnulus r) : z ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_openAnnulus.mp hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) h2
  have hpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr) h1
  exact norm_pos_iff.mp hpos

theorem inv_mem_openAnnulus {r : ℝ} {z : ℂ} (hz : z ∈ openAnnulus r) :
    z⁻¹ ∈ openAnnulus r := by
  obtain ⟨h1, h2⟩ := mem_openAnnulus.mp hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) h2
  have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr) h1
  rw [mem_openAnnulus, norm_inv]
  refine ⟨(inv_lt_inv₀ hr hzpos).mpr h2, ?_⟩
  simpa only [inv_inv] using (inv_lt_inv₀ hzpos (inv_pos.mpr hr)).mpr h1

theorem star_mem_openDisk {r : ℝ} {z : ℂ} (hz : z ∈ openDisk r) : star z ∈ openDisk r := by
  rw [mem_openDisk, norm_star]
  exact mem_openDisk.mp hz

theorem star_mem_openAnnulus {r : ℝ} {z : ℂ} (hz : z ∈ openAnnulus r) :
    star z ∈ openAnnulus r := by
  rw [mem_openAnnulus, norm_star]
  exact mem_openAnnulus.mp hz

theorem mul_mem_openDisk {r : ℝ} {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ openDisk r) :
    ξ * z ∈ openDisk r := by
  rw [mem_openDisk, norm_mul, hξ, one_mul]
  exact mem_openDisk.mp hz

theorem mul_mem_openAnnulus {r : ℝ} {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ openAnnulus r) :
    ξ * z ∈ openAnnulus r := by
  rw [mem_openAnnulus, norm_mul, hξ, one_mul]
  exact mem_openAnnulus.mp hz

theorem isConnected_openDisk {r : ℝ} (hr : 0 < r) : IsConnected (openDisk r : Set ℂ) := by
  rw [openDisk_def]
  exact ⟨⟨0, Metric.mem_ball_self hr⟩, (convex_ball (0 : ℂ) r).isPreconnected⟩

private lemma openAnnulus_eq_exp_image {r : ℝ} (hr : 1 < r) :
    (openAnnulus r : Set ℂ) =
      Complex.exp '' {w : ℂ | Real.log r⁻¹ < w.re ∧ w.re < Real.log r} := by
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  ext z
  simp only [SetLike.mem_coe, mem_openAnnulus, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hrpos) h1
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    rw [Complex.log_re]
    exact ⟨Real.log_lt_log (inv_pos.mpr hrpos) h1, Real.log_lt_log hzpos h2⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    rw [Complex.norm_exp]
    have h1' : r⁻¹ < Real.exp w.re := by
      have h := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (inv_pos.mpr hrpos)] at h
    have h2' : Real.exp w.re < r := by
      have h := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hrpos] at h
    exact ⟨h1', h2'⟩

theorem isConnected_openAnnulus {r : ℝ} (hr : 1 < r) : IsConnected (openAnnulus r : Set ℂ) := by
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  have hstrip_conv : Convex ℝ {w : ℂ | Real.log r⁻¹ < w.re ∧ w.re < Real.log r} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [Complex.add_re, Complex.real_smul]
    rw [hre]
    constructor
    · calc
        Real.log r⁻¹ = a * Real.log r⁻¹ + b * Real.log r⁻¹ := by rw [← add_mul, hab, one_mul]
        _ < a * x.re + b * y.re := by
          rcases ha.eq_or_lt with rfl | ha'
          · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hy.1
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha')
              (mul_le_mul_of_nonneg_left hy.1.le hb)
    · calc
        a * x.re + b * y.re < a * Real.log r + b * Real.log r := by
          rcases ha.eq_or_lt with rfl | ha'
          · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hy.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
              (mul_le_mul_of_nonneg_left hy.2.le hb)
        _ = Real.log r := by rw [← add_mul, hab, one_mul]
  have hstrip_ne : ({w : ℂ | Real.log r⁻¹ < w.re ∧ w.re < Real.log r}).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [mem_ofPred_eq, Complex.zero_re]
    exact ⟨Real.log_neg (inv_pos.mpr hrpos) (inv_lt_one_of_one_lt₀ hr), Real.log_pos hr⟩
  rw [openAnnulus_eq_exp_image hr]
  exact ⟨hstrip_ne.image _,
    hstrip_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn⟩

theorem isPreconnected_openAnnulus {r : ℝ} (hr : 1 < r) :
    IsPreconnected (openAnnulus r : Set ℂ) :=
  (isConnected_openAnnulus hr).isPreconnected

/-! ### Bounded holomorphic function spaces and disk-to-annulus restriction -/

/-- Bounded holomorphic `E`-valued functions on `openDisk r`. -/
abbrev BoundedHolomorphicDisk (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :=
  TauCeti.boundedHolomorphicFunctions E (openDisk r)

/-- Bounded holomorphic `E`-valued functions on `openAnnulus r`. -/
abbrev BoundedHolomorphicAnnulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :=
  TauCeti.boundedHolomorphicFunctions E (openAnnulus r)

/-- Continuous linear restriction from `BoundedHolomorphicDisk E r` to
`BoundedHolomorphicAnnulus E r`. -/
def diskToAnnulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :
    BoundedHolomorphicDisk E r →L[ℂ] BoundedHolomorphicAnnulus E r :=
  restrict openAnnulus_le_openDisk

theorem diskToAnnulus_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :
    diskToAnnulus E r = restrict openAnnulus_le_openDisk := by rfl

@[simp]
theorem diskToAnnulus_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ}
    (f : BoundedHolomorphicDisk E r) (z : openAnnulus r) :
    ((diskToAnnulus E r f : openAnnulus r →ᵇ E) z) =
      (f : openDisk r →ᵇ E) ⟨z.1, openAnnulus_le_openDisk z.2⟩ :=
  restrict_apply openAnnulus_le_openDisk f z

theorem extend_diskToAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ}
    (f : BoundedHolomorphicDisk E r) {z : ℂ} (hz : z ∈ openAnnulus r) :
    extend (diskToAnnulus E r f) z = extend f z := by
  have h1 := extend_apply (diskToAnnulus E r f) ⟨z, hz⟩
  have h2 := extend_apply f ⟨z, openAnnulus_le_openDisk hz⟩
  rw [h1, diskToAnnulus_apply, ← h2]

theorem norm_diskToAnnulus_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) :
    ‖diskToAnnulus E r‖ ≤ 1 :=
  norm_restrict_le openAnnulus_le_openDisk

theorem norm_diskToAnnulus_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ}
    (f : BoundedHolomorphicDisk E r) :
    ‖diskToAnnulus E r f‖ ≤ ‖f‖ :=
  norm_restrict_apply_le openAnnulus_le_openDisk f

theorem injective_diskToAnnulus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r : ℝ} (hr : 1 < r) :
    Function.Injective (diskToAnnulus E r) := by
  refine restrict_injective (E := E) openAnnulus_le_openDisk ?_
  intro x hx
  refine ⟨1, ?_, one_mem_openAnnulus hr⟩
  have hconn : IsPreconnected (openDisk r : Set ℂ) :=
    (isConnected_openDisk (lt_trans zero_lt_one hr)).isPreconnected
  have hsub : (openDisk r : Set ℂ) ⊆ connectedComponentIn (openDisk r : Set ℂ) x :=
    hconn.subset_connectedComponentIn hx Subset.rfl
  exact hsub (openAnnulus_le_openDisk (one_mem_openAnnulus hr))

/-! ### Schwarz reflection involution on the open annulus -/

private lemma extend_zero_apply {U : Opens ℂ} (z : ℂ) :
    extend (0 : TauCeti.boundedHolomorphicFunctions ℂ U) z = 0 := by
  by_cases hz : z ∈ U
  · rw [extend_apply (0 : TauCeti.boundedHolomorphicFunctions ℂ U) ⟨z, hz⟩]
    rfl
  · exact extend_apply_of_notMem _ hz

private lemma extend_add_apply {U : Opens ℂ} (f g : TauCeti.boundedHolomorphicFunctions ℂ U)
    (z : ℂ) : extend (f + g) z = extend f z + extend g z := by
  by_cases hz : z ∈ U
  · rw [extend_apply (f + g) ⟨z, hz⟩, extend_apply f ⟨z, hz⟩, extend_apply g ⟨z, hz⟩]
    rfl
  · rw [extend_apply_of_notMem (f + g) hz, extend_apply_of_notMem f hz,
      extend_apply_of_notMem g hz, add_zero]

private lemma extend_smul_apply {U : Opens ℂ} (c : ℂ)
    (f : TauCeti.boundedHolomorphicFunctions ℂ U) (z : ℂ) :
    extend (c • f) z = c * extend f z := by
  by_cases hz : z ∈ U
  · rw [extend_apply (c • f) ⟨z, hz⟩, extend_apply f ⟨z, hz⟩]
    rfl
  · rw [extend_apply_of_notMem (c • f) hz, extend_apply_of_notMem f hz, mul_zero]

private lemma extend_real_smul_apply {U : Opens ℂ} (c : ℝ)
    (f : TauCeti.boundedHolomorphicFunctions ℂ U) (z : ℂ) :
    extend (c • f) z = (c : ℂ) * extend f z := by
  by_cases hz : z ∈ U
  · rw [extend_apply (c • f) ⟨z, hz⟩, extend_apply f ⟨z, hz⟩]
    change (c : ℝ) • ((f : U →ᵇ ℂ) ⟨z, hz⟩) = (c : ℂ) * ((f : U →ᵇ ℂ) ⟨z, hz⟩)
    rw [Complex.real_smul]
  · rw [extend_apply_of_notMem (c • f) hz, extend_apply_of_notMem f hz, mul_zero]

private lemma differentiableOn_starInvolution {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r) :
    DifferentiableOn ℂ (fun z : ℂ ↦ star (extend f (star z)⁻¹)) (openAnnulus r : Set ℂ) := by
  intro z hz
  have hz0 : z ≠ 0 := ne_zero_of_mem_openAnnulus hz
  have hmem : (star z)⁻¹ ∈ (openAnnulus r : Set ℂ) := inv_mem_openAnnulus (star_mem_openAnnulus hz)
  have hdiff_f : DifferentiableAt ℂ (extend f) (star z)⁻¹ :=
    (differentiableOn_extend f).differentiableAt ((openAnnulus r).isOpen.mem_nhds hmem)
  have hcc : DifferentiableAt ℂ (starRingEnd ℂ ∘ extend f ∘ starRingEnd ℂ) z⁻¹ := by
    rw [differentiableAt_conj_conj_iff]
    convert hdiff_f using 1
    rw [map_inv₀, Complex.star_def]
  have hcomp : DifferentiableAt ℂ ((starRingEnd ℂ ∘ extend f ∘ starRingEnd ℂ) ∘ Inv.inv) z :=
    hcc.comp z (differentiableAt_inv hz0)
  have heq : ((starRingEnd ℂ ∘ extend f ∘ starRingEnd ℂ) ∘ Inv.inv) =
      fun w : ℂ ↦ star (extend f (star w)⁻¹) := by
    ext w
    simp [Function.comp_apply, map_inv₀]
  rw [heq] at hcomp
  exact hcomp.differentiableWithinAt

private def starInvolutionFun (r : ℝ) (f : BoundedHolomorphicAnnulus ℂ r) :
    BoundedHolomorphicAnnulus ℂ r :=
  of (openAnnulus r) (fun z ↦ star (extend f (star z)⁻¹))
    (differentiableOn_starInvolution f) ‖f‖ fun z _ ↦ by
      rw [norm_star]
      exact norm_extend_apply_le f (star z)⁻¹

private lemma extend_starInvolutionFun {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r)
    {z : ℂ} (hz : z ∈ openAnnulus r) :
    extend (starInvolutionFun r f) z = star (extend f (star z)⁻¹) := by
  have h := extend_apply (starInvolutionFun r f) ⟨z, hz⟩
  rw [h]
  exact of_apply (fun w ↦ star (extend f (star w)⁻¹)) (differentiableOn_starInvolution f)
    ‖f‖ _ ⟨z, hz⟩

private lemma starInvolutionFun_involutive (r : ℝ) :
    Function.Involutive (starInvolutionFun r) := by
  intro f
  apply Subtype.ext
  ext z
  have hz : z.1 ∈ openAnnulus r := z.2
  have hw : (star z.1)⁻¹ ∈ openAnnulus r := inv_mem_openAnnulus (star_mem_openAnnulus hz)
  have h1 := extend_apply (starInvolutionFun r (starInvolutionFun r f)) z
  rw [← h1, extend_starInvolutionFun (starInvolutionFun r f) hz,
    extend_starInvolutionFun f hw]
  simp [extend_apply f z]

private lemma norm_starInvolutionFun_le {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r) :
    ‖starInvolutionFun r f‖ ≤ ‖f‖ := by
  change ‖(starInvolutionFun r f : openAnnulus r →ᵇ ℂ)‖ ≤ ‖f‖
  refine BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun z ↦ ?_
  rw [← extend_apply (starInvolutionFun r f) z, extend_starInvolutionFun f z.2, norm_star]
  exact norm_extend_apply_le f (star z.1)⁻¹

/-- The Schwarz reflection involution `f ↦ (z ↦ star (f (star z)⁻¹))` on
`BoundedHolomorphicAnnulus ℂ r`, as an `ℝ`-linear isometry. -/
def starInvolution (r : ℝ) :
    BoundedHolomorphicAnnulus ℂ r →ₗᵢ[ℝ] BoundedHolomorphicAnnulus ℂ r where
  toFun := starInvolutionFun r
  map_add' f g := by
    apply Subtype.ext
    ext z
    rw [← extend_apply (starInvolutionFun r (f + g)) z,
      extend_starInvolutionFun (f + g) z.2, extend_add_apply, star_add]
    change star (extend f (star z.1)⁻¹) + star (extend g (star z.1)⁻¹) =
      (starInvolutionFun r f : openAnnulus r →ᵇ ℂ) z +
      (starInvolutionFun r g : openAnnulus r →ᵇ ℂ) z
    rw [← extend_apply (starInvolutionFun r f) z, ← extend_apply (starInvolutionFun r g) z,
      extend_starInvolutionFun f z.2, extend_starInvolutionFun g z.2]
  map_smul' c f := by
    apply Subtype.ext
    ext z
    rw [← extend_apply (starInvolutionFun r (c • f)) z,
      extend_starInvolutionFun (c • f) z.2, extend_real_smul_apply]
    change star ((c : ℂ) * extend f (star z.1)⁻¹) =
      c • (starInvolutionFun r f : openAnnulus r →ᵇ ℂ) z
    rw [← extend_apply (starInvolutionFun r f) z, extend_starInvolutionFun f z.2,
      star_mul', Complex.star_def, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  norm_map' f := by
    apply le_antisymm (norm_starInvolutionFun_le f)
    simpa [starInvolutionFun_involutive r f] using
      norm_starInvolutionFun_le (starInvolutionFun r f)

@[simp]
theorem starInvolution_apply {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r) (z : openAnnulus r) :
    ((starInvolution r f : openAnnulus r →ᵇ ℂ) z) = star (extend f (star z.1)⁻¹) :=
  of_apply _ (differentiableOn_starInvolution f) ‖f‖ _ z

theorem extend_starInvolution {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r)
    {z : ℂ} (hz : z ∈ openAnnulus r) :
    extend (starInvolution r f) z = star (extend f (star z)⁻¹) :=
  extend_starInvolutionFun f hz

theorem starInvolution_involutive (r : ℝ) : Function.Involutive (starInvolution r) :=
  starInvolutionFun_involutive r

@[simp]
theorem starInvolution_starInvolution {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r) :
    starInvolution r (starInvolution r f) = f :=
  starInvolution_involutive r f

private lemma inv_star_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (star z)⁻¹ = z := by
  have hmul : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]
    simp
  exact inv_eq_of_mul_eq_one_right hmul

theorem starInvolution_eq_self_iff_real_on_unitCircle {r : ℝ} (hr : 1 < r)
    (f : BoundedHolomorphicAnnulus ℂ r) :
    starInvolution r f = f ↔ ∀ z : ℂ, ‖z‖ = 1 → (extend f z).im = 0 := by
  constructor
  · intro h z hz
    have hmem : z ∈ openAnnulus r := unitCircle_subset_openAnnulus hr (by simpa [dist_zero_right])
    have heq : extend (starInvolution r f) z = extend f z := by rw [h]
    rw [extend_starInvolution f hmem, inv_star_eq_self_of_norm_eq_one hz, Complex.star_def] at heq
    exact Complex.conj_eq_iff_im.mp heq
  · intro h
    have hA1 : AnalyticOnNhd ℂ (extend (starInvolution r f)) (openAnnulus r : Set ℂ) :=
      (differentiableOn_extend (starInvolution r f)).analyticOnNhd (openAnnulus r).isOpen
    have hA2 : AnalyticOnNhd ℂ (extend f) (openAnnulus r : Set ℂ) :=
      (differentiableOn_extend f).analyticOnNhd (openAnnulus r).isOpen
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), extend (starInvolution r f) z = extend f z := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVo, h1V, hVU⟩ := hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo 1 h1V
      set δ : ℝ := min (ε / 2) Real.pi
      have hδpos : 0 < δ := lt_min (half_pos hε) Real.pi_pos
      set z : ℂ := Complex.exp (δ * Complex.I)
      have hz_norm : ‖z‖ = 1 := by simp [z]
      have hz_ne : z ≠ 1 := by
        intro heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨n, hn⟩ := heq
        have him : δ = (n : ℝ) * (2 * Real.pi) := by
          have h := congr_arg Complex.im hn
          simpa [Complex.mul_im, Complex.mul_re] using h
        have hδle : δ ≤ Real.pi := min_le_right _ _
        have hn0 : n = 0 := by
          by_contra hn'
          have h1le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
          have habs : |δ| = |(n : ℝ)| * (2 * Real.pi) := by
            rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          rw [abs_of_pos hδpos] at habs
          nlinarith [Real.pi_pos]
        subst hn0
        simp at him
        linarith
      have hz_dist : dist z 1 < ε := by
        rw [dist_eq_norm]
        have hderiv_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
            (Complex.exp (t * Complex.I) * Complex.I) t := fun t ↦ by
          have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
          exact (Complex.hasDerivAt_exp (t * Complex.I)).comp t h0
        have h1 : ‖Complex.exp (δ * Complex.I) - 1‖ ≤ δ := by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (f := fun t : ℝ ↦ Complex.exp (t * Complex.I))
            (s := Set.Icc 0 δ) (C := 1)
            (fun t _ ↦ (hderiv_exp t).differentiableAt)
            (fun t _ ↦ by
              rw [(hderiv_exp t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I,
                Complex.norm_I, mul_one])
            (convex_Icc 0 δ) (left_mem_Icc.mpr hδpos.le) (right_mem_Icc.mpr hδpos.le)
          simpa [Real.norm_eq_abs, abs_of_pos hδpos] using hmv
        have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        exact lt_of_le_of_lt h1 hδlt
      refine ⟨z, hVU ⟨hball hz_dist, hz_ne⟩, ?_⟩
      have hmem : z ∈ openAnnulus r :=
        unitCircle_subset_openAnnulus hr (by simpa [dist_zero_right] using hz_norm)
      rw [extend_starInvolution f hmem, inv_star_eq_self_of_norm_eq_one hz_norm, Complex.star_def,
        Complex.conj_eq_iff_im.mpr (h z hz_norm)]
    have heqOn : EqOn (extend (starInvolution r f)) (extend f) (openAnnulus r : Set ℂ) :=
      hA1.eqOn_of_preconnected_of_frequently_eq hA2 (isPreconnected_openAnnulus hr)
        (one_mem_openAnnulus hr) hfreq
    apply Subtype.ext
    ext z
    rw [← extend_apply (starInvolution r f) z, ← extend_apply f z]
    exact heqOn z.2

/-! ### Closed rotation-invariant and real-symmetric subspaces -/

/-- The closed `ℂ`-submodule of `BoundedHolomorphicAnnulus ℂ r` consisting of functions invariant
under multiplication of the argument by `ξ`. -/
def rotInvariantAnnulus (r : ℝ) (ξ : ℂ) : Submodule ℂ (BoundedHolomorphicAnnulus ℂ r) where
  carrier := {f | ∀ z ∈ openAnnulus r, extend f (ξ * z) = extend f z}
  add_mem' hf hg z hz := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [extend_add_apply, extend_add_apply, hf z hz, hg z hz]
  zero_mem' z _ := by
    simp only [extend_zero_apply]
  smul_mem' c f hf z hz := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [extend_smul_apply, extend_smul_apply, hf z hz]

@[simp]
theorem mem_rotInvariantAnnulus_iff {r : ℝ} {ξ : ℂ} {f : BoundedHolomorphicAnnulus ℂ r} :
    f ∈ rotInvariantAnnulus r ξ ↔ ∀ z ∈ openAnnulus r, extend f (ξ * z) = extend f z :=
  Iff.rfl

/-- The closed `ℂ`-submodule of `BoundedHolomorphicDisk ℂ r` consisting of functions invariant
under multiplication of the argument by `ξ`. -/
def rotInvariantDisk (r : ℝ) (ξ : ℂ) : Submodule ℂ (BoundedHolomorphicDisk ℂ r) where
  carrier := {f | ∀ z ∈ openDisk r, extend f (ξ * z) = extend f z}
  add_mem' hf hg z hz := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [extend_add_apply, extend_add_apply, hf z hz, hg z hz]
  zero_mem' z _ := by
    simp only [extend_zero_apply]
  smul_mem' c f hf z hz := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [extend_smul_apply, extend_smul_apply, hf z hz]

@[simp]
theorem mem_rotInvariantDisk_iff {r : ℝ} {ξ : ℂ} {f : BoundedHolomorphicDisk ℂ r} :
    f ∈ rotInvariantDisk r ξ ↔ ∀ z ∈ openDisk r, extend f (ξ * z) = extend f z :=
  Iff.rfl

private lemma continuous_extend_eval {U : Opens ℂ} (w : ℂ) :
    Continuous (fun f : TauCeti.boundedHolomorphicFunctions ℂ U ↦ extend f w) := by
  by_cases hw : w ∈ U
  · have heq : (fun f : TauCeti.boundedHolomorphicFunctions ℂ U ↦ extend f w) =
        fun f : TauCeti.boundedHolomorphicFunctions ℂ U ↦ (f : U →ᵇ ℂ) ⟨w, hw⟩ := by
      ext f
      exact extend_apply f ⟨w, hw⟩
    rw [heq]
    exact (BoundedContinuousFunction.evalCLM ℂ (⟨w, hw⟩ : U)).continuous.comp
      continuous_subtype_val
  · have heq : (fun f : TauCeti.boundedHolomorphicFunctions ℂ U ↦ extend f w) = fun _ ↦ 0 := by
      ext f
      exact extend_apply_of_notMem f hw
    rw [heq]
    exact continuous_const

theorem isClosed_rotInvariantAnnulus (r : ℝ) (ξ : ℂ) :
    IsClosed (rotInvariantAnnulus r ξ : Set (BoundedHolomorphicAnnulus ℂ r)) := by
  have hset : (rotInvariantAnnulus r ξ : Set (BoundedHolomorphicAnnulus ℂ r)) =
      ⋂ z : openAnnulus r, {f | extend f (ξ * z.1) = extend f z.1} := by
    ext f
    simp only [SetLike.mem_coe, mem_rotInvariantAnnulus_iff, Set.mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun z ↦
    isClosed_eq (continuous_extend_eval (ξ * z.1)) (continuous_extend_eval z.1)

theorem isClosed_rotInvariantDisk (r : ℝ) (ξ : ℂ) :
    IsClosed (rotInvariantDisk r ξ : Set (BoundedHolomorphicDisk ℂ r)) := by
  have hset : (rotInvariantDisk r ξ : Set (BoundedHolomorphicDisk ℂ r)) =
      ⋂ z : openDisk r, {f | extend f (ξ * z.1) = extend f z.1} := by
    ext f
    simp only [SetLike.mem_coe, mem_rotInvariantDisk_iff, Set.mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun z ↦
    isClosed_eq (continuous_extend_eval (ξ * z.1)) (continuous_extend_eval z.1)

instance instCompleteSpaceRotInvariantAnnulus (r : ℝ) (ξ : ℂ) :
    CompleteSpace (rotInvariantAnnulus r ξ) :=
  (isClosed_rotInvariantAnnulus r ξ).completeSpace_coe

instance instCompleteSpaceRotInvariantDisk (r : ℝ) (ξ : ℂ) :
    CompleteSpace (rotInvariantDisk r ξ) :=
  (isClosed_rotInvariantDisk r ξ).completeSpace_coe

/-- The closed `ℝ`-submodule of `BoundedHolomorphicAnnulus ℂ r` consisting of real-symmetric
functions (`star (f (star z)) = f z`). -/
def realSymAnnulus (r : ℝ) : Submodule ℝ (BoundedHolomorphicAnnulus ℂ r) where
  carrier := {f | ∀ z ∈ openAnnulus r, star (extend f (star z)) = extend f z}
  add_mem' hf hg z hz := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [extend_add_apply, extend_add_apply, star_add, hf z hz, hg z hz]
  zero_mem' z _ := by
    simp only [extend_zero_apply, star_zero]
  smul_mem' c f hf z hz := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [extend_real_smul_apply, extend_real_smul_apply, star_mul',
      show star (c : ℂ) = (c : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
      hf z hz, mul_comm]

@[simp]
theorem mem_realSymAnnulus_iff {r : ℝ} {f : BoundedHolomorphicAnnulus ℂ r} :
    f ∈ realSymAnnulus r ↔ ∀ z ∈ openAnnulus r, star (extend f (star z)) = extend f z :=
  Iff.rfl

/-- The closed `ℝ`-submodule of `BoundedHolomorphicDisk ℂ r` consisting of real-symmetric
functions (`star (f (star z)) = f z`). -/
def realSymDisk (r : ℝ) : Submodule ℝ (BoundedHolomorphicDisk ℂ r) where
  carrier := {f | ∀ z ∈ openDisk r, star (extend f (star z)) = extend f z}
  add_mem' hf hg z hz := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [extend_add_apply, extend_add_apply, star_add, hf z hz, hg z hz]
  zero_mem' z _ := by
    simp only [extend_zero_apply, star_zero]
  smul_mem' c f hf z hz := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [extend_real_smul_apply, extend_real_smul_apply, star_mul',
      show star (c : ℂ) = (c : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
      hf z hz, mul_comm]

@[simp]
theorem mem_realSymDisk_iff {r : ℝ} {f : BoundedHolomorphicDisk ℂ r} :
    f ∈ realSymDisk r ↔ ∀ z ∈ openDisk r, star (extend f (star z)) = extend f z :=
  Iff.rfl

theorem isClosed_realSymAnnulus (r : ℝ) :
    IsClosed (realSymAnnulus r : Set (BoundedHolomorphicAnnulus ℂ r)) := by
  have hset : (realSymAnnulus r : Set (BoundedHolomorphicAnnulus ℂ r)) =
      ⋂ z : openAnnulus r, {f | star (extend f (star z.1)) = extend f z.1} := by
    ext f
    simp only [SetLike.mem_coe, mem_realSymAnnulus_iff, Set.mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun z ↦
    isClosed_eq (continuous_star.comp (continuous_extend_eval (star z.1)))
      (continuous_extend_eval z.1)

theorem isClosed_realSymDisk (r : ℝ) :
    IsClosed (realSymDisk r : Set (BoundedHolomorphicDisk ℂ r)) := by
  have hset : (realSymDisk r : Set (BoundedHolomorphicDisk ℂ r)) =
      ⋂ z : openDisk r, {f | star (extend f (star z.1)) = extend f z.1} := by
    ext f
    simp only [SetLike.mem_coe, mem_realSymDisk_iff, Set.mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun z ↦
    isClosed_eq (continuous_star.comp (continuous_extend_eval (star z.1)))
      (continuous_extend_eval z.1)

instance instCompleteSpaceRealSymAnnulus (r : ℝ) : CompleteSpace (realSymAnnulus r) :=
  (isClosed_realSymAnnulus r).completeSpace_coe

instance instCompleteSpaceRealSymDisk (r : ℝ) : CompleteSpace (realSymDisk r) :=
  (isClosed_realSymDisk r).completeSpace_coe

/-- The closed `ℝ`-submodule of `BoundedHolomorphicAnnulus ℂ r` consisting of functions that are
both `ξ`-rotation-invariant and real-symmetric. -/
def realRotInvariantAnnulus (r : ℝ) (ξ : ℂ) :
    Submodule ℝ (BoundedHolomorphicAnnulus ℂ r) :=
  (rotInvariantAnnulus r ξ).restrictScalars ℝ ⊓ realSymAnnulus r

theorem realRotInvariantAnnulus_def (r : ℝ) (ξ : ℂ) :
    realRotInvariantAnnulus r ξ =
      (rotInvariantAnnulus r ξ).restrictScalars ℝ ⊓ realSymAnnulus r := by rfl

@[simp]
theorem mem_realRotInvariantAnnulus_iff {r : ℝ} {ξ : ℂ} {f : BoundedHolomorphicAnnulus ℂ r} :
    f ∈ realRotInvariantAnnulus r ξ ↔
      (∀ z ∈ openAnnulus r, extend f (ξ * z) = extend f z) ∧
      (∀ z ∈ openAnnulus r, star (extend f (star z)) = extend f z) :=
  Iff.rfl

/-- The closed `ℝ`-submodule of `BoundedHolomorphicDisk ℂ r` consisting of functions that are
both `ξ`-rotation-invariant and real-symmetric. -/
def realRotInvariantDisk (r : ℝ) (ξ : ℂ) :
    Submodule ℝ (BoundedHolomorphicDisk ℂ r) :=
  (rotInvariantDisk r ξ).restrictScalars ℝ ⊓ realSymDisk r

theorem realRotInvariantDisk_def (r : ℝ) (ξ : ℂ) :
    realRotInvariantDisk r ξ =
      (rotInvariantDisk r ξ).restrictScalars ℝ ⊓ realSymDisk r := by rfl

@[simp]
theorem mem_realRotInvariantDisk_iff {r : ℝ} {ξ : ℂ} {f : BoundedHolomorphicDisk ℂ r} :
    f ∈ realRotInvariantDisk r ξ ↔
      (∀ z ∈ openDisk r, extend f (ξ * z) = extend f z) ∧
      (∀ z ∈ openDisk r, star (extend f (star z)) = extend f z) :=
  Iff.rfl

theorem isClosed_realRotInvariantAnnulus (r : ℝ) (ξ : ℂ) :
    IsClosed (realRotInvariantAnnulus r ξ : Set (BoundedHolomorphicAnnulus ℂ r)) :=
  (isClosed_rotInvariantAnnulus r ξ).inter (isClosed_realSymAnnulus r)

theorem isClosed_realRotInvariantDisk (r : ℝ) (ξ : ℂ) :
    IsClosed (realRotInvariantDisk r ξ : Set (BoundedHolomorphicDisk ℂ r)) :=
  (isClosed_rotInvariantDisk r ξ).inter (isClosed_realSymDisk r)

instance instCompleteSpaceRealRotInvariantAnnulus (r : ℝ) (ξ : ℂ) :
    CompleteSpace (realRotInvariantAnnulus r ξ) :=
  (isClosed_realRotInvariantAnnulus r ξ).completeSpace_coe

instance instCompleteSpaceRealRotInvariantDisk (r : ℝ) (ξ : ℂ) :
    CompleteSpace (realRotInvariantDisk r ξ) :=
  (isClosed_realRotInvariantDisk r ξ).completeSpace_coe

theorem diskToAnnulus_mem_realRotInvariantAnnulus {r : ℝ} {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {f : BoundedHolomorphicDisk ℂ r} (hf : f ∈ realRotInvariantDisk r ξ) :
    diskToAnnulus ℂ r f ∈ realRotInvariantAnnulus r ξ := by
  obtain ⟨hrot, hsym⟩ := mem_realRotInvariantDisk_iff.mp hf
  rw [mem_realRotInvariantAnnulus_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [extend_diskToAnnulus f (mul_mem_openAnnulus hξ hz), extend_diskToAnnulus f hz]
    exact hrot z (openAnnulus_le_openDisk hz)
  · rw [extend_diskToAnnulus f (star_mem_openAnnulus hz), extend_diskToAnnulus f hz]
    exact hsym z (openAnnulus_le_openDisk hz)

theorem im_eq_zero_of_mem_realRotInvariantAnnulus {r : ℝ} {ξ : ℂ}
    {f : BoundedHolomorphicAnnulus ℂ r} (hf : f ∈ realRotInvariantAnnulus r ξ)
    {x : ℝ} (hx1 : r⁻¹ < |x|) (hx2 : |x| < r) :
    (extend f (x : ℂ)).im = 0 := by
  have hmem : (x : ℂ) ∈ openAnnulus r := by
    rw [mem_openAnnulus, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨hx1, hx2⟩
  have hsym := (mem_realRotInvariantAnnulus_iff.mp hf).2 (x : ℂ) hmem
  rw [Complex.star_def, Complex.conj_ofReal] at hsym
  exact Complex.conj_eq_iff_im.mp hsym

theorem im_eq_zero_of_mem_realRotInvariantDisk {r : ℝ} {ξ : ℂ}
    {f : BoundedHolomorphicDisk ℂ r} (hf : f ∈ realRotInvariantDisk r ξ)
    {x : ℝ} (hx : |x| < r) :
    (extend f (x : ℂ)).im = 0 := by
  have hmem : (x : ℂ) ∈ openDisk r := by
    rw [mem_openDisk, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hsym := (mem_realRotInvariantDisk_iff.mp hf).2 (x : ℂ) hmem
  rw [Complex.star_def, Complex.conj_ofReal] at hsym
  exact Complex.conj_eq_iff_im.mp hsym

/-! ### Laurent coefficients on the unit circle -/

/-- The constant function `z ↦ c` as an element of `BoundedHolomorphicAnnulus ℂ r`. -/
def constAnnulus (r : ℝ) (c : ℂ) : BoundedHolomorphicAnnulus ℂ r :=
  of (openAnnulus r) (fun _ ↦ c) (differentiableOn_const c) ‖c‖ (fun _ _ ↦ le_rfl)

@[simp]
theorem constAnnulus_apply (r : ℝ) (c : ℂ) (z : openAnnulus r) :
    ((constAnnulus r c : openAnnulus r →ᵇ ℂ) z) = c :=
  of_apply _ (differentiableOn_const c) ‖c‖ _ z

theorem extend_constAnnulus {r : ℝ} (c : ℂ) {z : ℂ} (hz : z ∈ openAnnulus r) :
    extend (constAnnulus r c) z = c := by
  rw [extend_apply (constAnnulus r c) ⟨z, hz⟩, constAnnulus_apply]

/-- The `k`-th Laurent coefficient of `f : BoundedHolomorphicAnnulus ℂ r` computed by the Cauchy
integral along the unit circle. -/
def laurentCoeff (r : ℝ) (k : ℤ) (f : BoundedHolomorphicAnnulus ℂ r) : ℂ :=
  (∮ z in C(0, 1), extend f z * z ^ (-k - 1)) / (2 * Real.pi * Complex.I)

theorem laurentCoeff_def (r : ℝ) (k : ℤ) (f : BoundedHolomorphicAnnulus ℂ r) :
    laurentCoeff r k f =
      (∮ z in C(0, 1), extend f z * z ^ (-k - 1)) / (2 * Real.pi * Complex.I) := by rfl

private lemma laurentCoeff_eq_circleLaurentCoeff (r : ℝ) (k : ℤ)
    (f : BoundedHolomorphicAnnulus ℂ r) :
    laurentCoeff r k f = TauCeti.circleLaurentCoeff (extend f) 0 1 k := by
  rw [laurentCoeff_def, TauCeti.circleLaurentCoeff_def]
  simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
  ring

private lemma circleIntegrable_extend {r : ℝ} (f : BoundedHolomorphicAnnulus ℂ r) :
    CircleIntegrable (extend f) 0 1 := by
  by_cases hr : 1 < r
  · exact ((differentiableOn_extend f).continuousOn.mono
      (unitCircle_subset_openAnnulus hr)).circleIntegrable zero_le_one
  · have hempty : (openAnnulus r : Set ℂ) = ∅ := by
      ext z
      simp only [SetLike.mem_coe, mem_openAnnulus, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro h1
      have hpos : 0 ≤ ‖z‖ := norm_nonneg z
      by_cases hr0 : 0 < r
      · have hle : r ≤ r⁻¹ := by
          rw [le_inv_comm₀ hr0 hr0]
          have hr1 : r ≤ 1 := le_of_not_gt hr
          have hsq : r * r ≤ 1 := by nlinarith
          have hinv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
          linarith
        linarith
      · linarith
    have heq : extend f = fun _ ↦ (0 : ℂ) := by
      ext z
      apply extend_apply_of_notMem f
      change z ∉ (openAnnulus r : Set ℂ)
      rw [hempty]
      exact notMem_empty z
    rw [heq]
    exact continuousOn_const.circleIntegrable zero_le_one

@[simp]
theorem laurentCoeff_zero (r : ℝ) (k : ℤ) : laurentCoeff r k 0 = 0 := by
  rw [laurentCoeff_eq_circleLaurentCoeff]
  have heq : extend (0 : BoundedHolomorphicAnnulus ℂ r) = fun _ ↦ (0 : ℂ) := by
    ext z
    exact extend_zero_apply z
  rw [heq]
  exact TauCeti.circleLaurentCoeff_zero 0 1 k

theorem laurentCoeff_add {r : ℝ} (k : ℤ) (f g : BoundedHolomorphicAnnulus ℂ r) :
    laurentCoeff r k (f + g) = laurentCoeff r k f + laurentCoeff r k g := by
  rw [laurentCoeff_eq_circleLaurentCoeff, laurentCoeff_eq_circleLaurentCoeff,
    laurentCoeff_eq_circleLaurentCoeff]
  have heq : extend (f + g) = fun z ↦ extend f z + extend g z := by
    ext z
    exact extend_add_apply f g z
  rw [heq]
  exact TauCeti.circleLaurentCoeff_add (circleIntegrable_extend f) (circleIntegrable_extend g) k

theorem laurentCoeff_smul {r : ℝ} (k : ℤ) (c : ℂ) (f : BoundedHolomorphicAnnulus ℂ r) :
    laurentCoeff r k (c • f) = c * laurentCoeff r k f := by
  rw [laurentCoeff_eq_circleLaurentCoeff, laurentCoeff_eq_circleLaurentCoeff]
  have heq : extend (c • f) = fun z ↦ c • extend f z := by
    ext z
    simpa [smul_eq_mul] using extend_smul_apply c f z
  rw [heq]
  simpa [smul_eq_mul] using TauCeti.circleLaurentCoeff_smul c (extend f) 0 1 k

theorem norm_laurentCoeff_le {r : ℝ} (k : ℤ) (f : BoundedHolomorphicAnnulus ℂ r) :
    ‖laurentCoeff r k f‖ ≤ ‖f‖ := by
  rw [laurentCoeff_eq_circleLaurentCoeff]
  have h := TauCeti.norm_circleLaurentCoeff_le (f := extend f) (c := 0) (R := 1) (M := ‖f‖)
    zero_le_one (fun z _ ↦ norm_extend_apply_le f z) k
  simpa using h

theorem laurentCoeff_const {r : ℝ} (hr : 1 < r) (k : ℤ) (c : ℂ) :
    laurentCoeff r k (constAnnulus r c) = if k = 0 then c else 0 := by
  rw [laurentCoeff_eq_circleLaurentCoeff]
  have hcongr : TauCeti.circleLaurentCoeff (extend (constAnnulus r c)) 0 1 k =
      TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z - 0) ^ (0 : ℤ) • c) 0 1 k := by
    refine TauCeti.circleLaurentCoeff_congr zero_le_one (fun z hz ↦ ?_) k
    simp [extend_constAnnulus c (unitCircle_subset_openAnnulus hr hz)]
  rw [hcongr]
  exact TauCeti.circleLaurentCoeff_sub_zpow_smul c 0 zero_lt_one 0 k

@[simp]
theorem laurentCoeff_const_zero {r : ℝ} (hr : 1 < r) (c : ℂ) :
    laurentCoeff r 0 (constAnnulus r c) = c := by
  simp [laurentCoeff_const hr]

theorem laurentCoeff_const_of_ne_zero {r : ℝ} (hr : 1 < r) {k : ℤ} (hk : k ≠ 0) (c : ℂ) :
    laurentCoeff r k (constAnnulus r c) = 0 := by
  simp [laurentCoeff_const hr, hk]

/-- The `k`-th Laurent coefficient functional as a continuous `ℂ`-linear map of norm at most `1`. -/
def laurentCoeffCLM (r : ℝ) (k : ℤ) : BoundedHolomorphicAnnulus ℂ r →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := laurentCoeff r k
      map_add' := laurentCoeff_add k
      map_smul' := fun c f ↦ by simpa [smul_eq_mul] using laurentCoeff_smul k c f }
    1 (fun f ↦ by simpa using norm_laurentCoeff_le k f)

@[simp]
theorem laurentCoeffCLM_apply (r : ℝ) (k : ℤ) (f : BoundedHolomorphicAnnulus ℂ r) :
    laurentCoeffCLM r k f = laurentCoeff r k f := by rfl

theorem norm_laurentCoeffCLM_le (r : ℝ) (k : ℤ) : ‖laurentCoeffCLM r k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Quadratic difference quotient at the origin -/

/-- The quadratic difference quotient of a function `f : ℝ → E` at `0`, extended continuously by
`(2 : ℝ)⁻¹ • deriv (deriv f) 0` at `t = 0`. -/
def quadQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : E :=
  if t = 0 then (2 : ℝ)⁻¹ • deriv (deriv f) 0 else (t ^ 2)⁻¹ • f t

theorem quadQuot_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    quadQuot f = fun t ↦ if t = 0 then (2 : ℝ)⁻¹ • deriv (deriv f) 0 else (t ^ 2)⁻¹ • f t := by
  rfl

@[simp]
theorem quadQuot_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    quadQuot f 0 = (2 : ℝ)⁻¹ • deriv (deriv f) 0 := by
  simp [quadQuot_def]

@[simp]
theorem quadQuot_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht : t ≠ 0) :
    quadQuot f t = (t ^ 2)⁻¹ • f t := by
  simp [quadQuot_def, ht]

theorem tendsto_quadQuot_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0) :
    Tendsto (quadQuot f) (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ • deriv (deriv f) 0)) := by
  set v : E := deriv (deriv f) 0
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hdiff
  have hlo := (hasDerivAt_iff_isLittleO.mp hd2).bound (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hlo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simpa [quadQuot_zero, v] using hε
  · rw [quadQuot_of_ne_zero f ht0, dist_eq_norm]
    have ht_lt : |t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using ht
    set g : ℝ → E := fun s ↦ f s - ((2 : ℝ)⁻¹ * s ^ 2) • v
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg_diff : ∀ s ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ g s := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
      have hs1 : dist s 0 < δ₁ := by
        simpa [Real.dist_eq] using lt_of_le_of_lt hs_abs (lt_of_lt_of_le ht_lt (min_le_left _ _))
      have hf_s : DifferentiableAt ℝ f s := hball₁ hs1
      have hpoly : DifferentiableAt ℝ (fun u : ℝ ↦ ((2 : ℝ)⁻¹ * u ^ 2) • v) s :=
        ((differentiableAt_id.pow 2).const_mul (2 : ℝ)⁻¹).smul_const v
      exact hf_s.sub hpoly
    have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖deriv g s‖ ≤ (ε / 2) * |t| := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
      have hs1 : dist s 0 < δ₁ := by
        simpa [Real.dist_eq] using lt_of_le_of_lt hs_abs (lt_of_lt_of_le ht_lt (min_le_left _ _))
      have hs2 : dist s 0 < δ₂ := by
        simpa [Real.dist_eq] using lt_of_le_of_lt hs_abs (lt_of_lt_of_le ht_lt (min_le_right _ _))
      have hpoly_d : HasDerivAt (fun u : ℝ ↦ ((2 : ℝ)⁻¹ * u ^ 2) • v) (s • v) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ)⁻¹ * u ^ 2) s s := by
          have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
            simpa [pow_one] using hasDerivAt_pow 2 s
          convert hsq.const_mul (2 : ℝ)⁻¹ using 1
          ring
        exact h1.smul_const v
      have hgd : deriv g s = deriv f s - s • v := by
        exact ((hball₁ hs1).hasDerivAt.sub hpoly_d).deriv
      rw [hgd]
      have hb := hball₂ hs2
      simp only [hdf0, sub_zero, Real.norm_eq_abs] at hb
      exact le_trans hb (mul_le_mul_of_nonneg_left hs_abs (half_pos hε).le)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := g) (s := Set.uIcc 0 t) (C := (ε / 2) * |t|)
      hg_diff hg_deriv (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have heq_sub : (t ^ 2)⁻¹ • f t - (2 : ℝ)⁻¹ • v = (t ^ 2)⁻¹ • g t := by
      simp only [g, smul_sub, smul_smul]
      congr 2
      field_simp [ht0]
    rw [heq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht2)]
    calc
      (t ^ 2)⁻¹ * ‖g t‖ ≤ (t ^ 2)⁻¹ * ((ε / 2) * |t| * |t|) :=
        mul_le_mul_of_nonneg_left hmv (inv_pos.mpr ht2).le
      _ = ε / 2 := by
        have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
        rw [mul_assoc, hsq]
        field_simp [ht0]
      _ < ε := half_lt_self hε

theorem continuousAt_quadQuot_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0) :
    ContinuousAt (quadQuot f) 0 := by
  rw [ContinuousAt, quadQuot_zero]
  exact tendsto_quadQuot_zero hf0 hdf0 hdiff hd2

theorem tendsto_quadQuot_zero_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (quadQuot f) (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ • deriv (deriv f) 0)) :=
  tendsto_quadQuot_zero hf0 hdf0 (hf.eventually_differentiableAt (by decide))
    hf.differentiableAt_deriv_two.hasDerivAt

theorem continuousAt_quadQuot_zero_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hf : ContDiffAt ℝ 2 f 0) :
    ContinuousAt (quadQuot f) 0 := by
  rw [ContinuousAt, quadQuot_zero]
  exact tendsto_quadQuot_zero_of_contDiffAt hf0 hdf0 hf

/-! ### Non-vacuity witness -/

/-- The bounded holomorphic function `z ↦ z ^ 6` on `openDisk r`. -/
def powSixDisk (r : ℝ) : BoundedHolomorphicDisk ℂ r :=
  of (openDisk r) (fun z : ℂ ↦ z ^ 6) (differentiable_pow 6).differentiableOn (r ^ 6)
    fun z hz ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) (mem_openDisk.mp hz).le 6

@[simp]
theorem powSixDisk_apply {r : ℝ} (z : openDisk r) :
    ((powSixDisk r : openDisk r →ᵇ ℂ) z) = z.1 ^ 6 :=
  of_apply _ (differentiable_pow 6).differentiableOn (r ^ 6) _ z

theorem powSixDisk_mem_realRotInvariantDisk (r : ℝ) :
    powSixDisk r ∈ realRotInvariantDisk r (Complex.exp (Real.pi * Complex.I / 3)) := by
  set ξ : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  have hξ_norm : ‖ξ‖ = 1 := by
    have hre : (Real.pi * Complex.I / 3 : ℂ).re = 0 := by simp
    simp [ξ, Complex.norm_exp, hre]
  have hξ6 : ξ ^ 6 = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (6 : ℕ) * (Real.pi * Complex.I / 3 : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [mem_realRotInvariantDisk_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hmul : ξ * z ∈ openDisk r := mul_mem_openDisk hξ_norm hz
    rw [extend_apply (powSixDisk r) ⟨ξ * z, hmul⟩, extend_apply (powSixDisk r) ⟨z, hz⟩,
      powSixDisk_apply, powSixDisk_apply, mul_pow, hξ6, one_mul]
  · have hst : star z ∈ openDisk r := star_mem_openDisk hz
    rw [extend_apply (powSixDisk r) ⟨star z, hst⟩, extend_apply (powSixDisk r) ⟨z, hz⟩,
      powSixDisk_apply, powSixDisk_apply, star_pow, star_star]

theorem powSixDisk_ne_zero {r : ℝ} (hr : 0 < r) : powSixDisk r ≠ 0 := by
  intro h
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ openDisk r := by
    rw [mem_openDisk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hev := congr_arg (fun f : BoundedHolomorphicDisk ℂ r ↦ (f : openDisk r →ᵇ ℂ) ⟨_, hmem⟩) h
  rw [powSixDisk_apply] at hev
  change ((r / 2 : ℝ) : ℂ) ^ 6 = 0 at hev
  have h0 : ((r / 2 : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero hev
  have hr0 : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
  linarith

end

end Complex.HolomorphicAnnulus
