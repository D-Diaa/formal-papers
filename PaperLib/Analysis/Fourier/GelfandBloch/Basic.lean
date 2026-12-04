/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFourier.Basic
public import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Pointwise Zak and Periodic Gelfand–Bloch Transforms

Let `E` be a finite-dimensional real inner product space, `L : Submodule ℤ E` a full lattice
with dual lattice `L^∨ = ZLattice.dual L`, and `H` a complex normed space. This file develops
the pointwise Zak (quasiperiodic Floquet–Bloch) transform and periodic Gelfand–Bloch transform:

* `MeasureTheory.zakTransform`: `(𝒵_L f)(k, x) = ∑' γ : L, 𝐞(-⟪k, γ⟫) • f (x + γ)`.
* `MeasureTheory.gelfandBlochTransform`:
  `(𝒢_L f)(k, x) = ∑' γ : L, 𝐞(-⟪k, x + γ⟫) • f (x + γ)`.
* Gauge relations (`gelfandBlochTransform_eq_fourierChar_smul_zakTransform`,
  `zakTransform_eq_fourierChar_smul_gelfandBlochTransform`), linearity, periodicity and
  quasiperiodicity laws, and lattice translation / periodic multiplication intertwining.
* Joint continuity, absolute summability (`MeasureTheory.summable_norm_zakTransform_schwartz`,
  `MeasureTheory.summable_zakTransform_schwartz`,
  `MeasureTheory.summable_norm_gelfandBlochTransform_schwartz`,
  `MeasureTheory.summable_gelfandBlochTransform_schwartz`), Poisson summation representations
  (`gelfandBlochTransform_schwartz_eq_tsum_fourier`, `zakTransform_schwartz_eq_tsum_fourier`),
  Fourier coefficient formula (`fourierCoeffFD_gelfandBlochTransform_schwartz`), and pointwise
  Brillouin-zone inversion (`integral_fundamentalDomainMeasure_zakTransform_schwartz`,
  `integral_fundamentalDomainMeasure_gelfandBlochTransform_schwartz`) on Schwartz space `𝓢(E, H)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise FourierTransform
  SchwartzMap

namespace MeasureTheory

open PaperLib.MeasureTheory (fundamentalDomainMeasure
  isProbabilityMeasure_fundamentalDomainMeasure fourierCoeffFD fourierCoeffFD_def
  fourierCoeffFD_eq_inner_latticeFourierBasis latticeFourierBasis coeFn_latticeFourierBasis
  latticeChar_def)

section PointwiseDefs

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The pointwise quasiperiodic Zak (Floquet–Bloch) transform of `f : E → H` with respect to
a lattice `L : Submodule ℤ E`, defined at quasimomentum `k : E` and spatial point `x : E` by
`∑' γ : L, 𝐞(-⟪k, γ⟫) • f (x + γ)`. -/
@[expose] def zakTransform (L : Submodule ℤ E) (f : E → H) (k x : E) : H :=
  ∑' γ : L, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))

/-- Definitional unfolding of `zakTransform`. -/
theorem zakTransform_def (L : Submodule ℤ E) (f : E → H) (k x : E) :
    zakTransform L f k x =
      ∑' γ : L, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  rfl

/-- Evaluation formula for `zakTransform`. -/
theorem zakTransform_apply (L : Submodule ℤ E) (f : E → H) (k x : E) :
    zakTransform L f k x =
      ∑' γ : L, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  rfl

/-- The pointwise periodic Gelfand–Bloch transform of `f : E → H` with respect to a lattice
`L : Submodule ℤ E`, defined by `∑' γ : L, 𝐞(-⟪k, x + γ⟫) • f (x + γ)`. -/
@[expose] def gelfandBlochTransform (L : Submodule ℤ E) (f : E → H) (k x : E) : H :=
  ∑' γ : L, (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))

/-- Definitional unfolding of `gelfandBlochTransform`. -/
theorem gelfandBlochTransform_def (L : Submodule ℤ E) (f : E → H) (k x : E) :
    gelfandBlochTransform L f k x =
      ∑' γ : L, (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  rfl

/-- Evaluation formula for `gelfandBlochTransform`. -/
theorem gelfandBlochTransform_apply (L : Submodule ℤ E) (f : E → H) (k x : E) :
    gelfandBlochTransform L f k x =
      ∑' γ : L, (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  rfl

/-- The periodic Gelfand–Bloch transform equals the Zak transform modulated by `𝐞(-⟪k, x⟫)`. -/
theorem gelfandBlochTransform_eq_fourierChar_smul_zakTransform (L : Submodule ℤ E) (f : E → H)
    (k x : E) :
    gelfandBlochTransform L f k x =
      (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ) • zakTransform L f k x := by
  rw [gelfandBlochTransform_def, zakTransform_def]
  let c : ℂ := (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ)
  have hterm (γ : L) :
      (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) =
        c • ((Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))) := by
    rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right, neg_add]
  simp_rw [hterm]
  exact tsum_const_smul'' c

/-- Conversely, the Zak transform equals the periodic Gelfand–Bloch transform modulated by
`𝐞(⟪k, x⟫)`. -/
theorem zakTransform_eq_fourierChar_smul_gelfandBlochTransform (L : Submodule ℤ E) (f : E → H)
    (k x : E) :
    zakTransform L f k x =
      (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) • gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_smul]

@[simp]
theorem zakTransform_zero (L : Submodule ℤ E) (k x : E) :
    zakTransform L (0 : E → H) k x = 0 := by
  simp [zakTransform]

@[simp]
theorem gelfandBlochTransform_zero (L : Submodule ℤ E) (k x : E) :
    gelfandBlochTransform L (0 : E → H) k x = 0 := by
  simp [gelfandBlochTransform]

@[simp]
theorem zakTransform_smul (L : Submodule ℤ E) (c : ℂ) (f : E → H) (k x : E) :
    zakTransform L (c • f) k x = c • zakTransform L f k x := by
  simp only [zakTransform_def, Pi.smul_apply]
  have hterm (γ : L) :
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • (c • f (x + (γ : E))) =
        c • ((Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))) :=
    smul_comm _ c _
  simp_rw [hterm]
  exact tsum_const_smul'' c

@[simp]
theorem gelfandBlochTransform_smul (L : Submodule ℤ E) (c : ℂ) (f : E → H) (k x : E) :
    gelfandBlochTransform L (c • f) k x = c • gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_smul,
    gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_comm]

theorem zakTransform_add (L : Submodule ℤ E) {f g : E → H} {k x : E}
    (hf : Summable fun γ : L ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)))
    (hg : Summable fun γ : L ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • g (x + (γ : E))) :
    zakTransform L (f + g) k x = zakTransform L f k x + zakTransform L g k x := by
  simp only [zakTransform_def, Pi.add_apply, smul_add]
  exact hf.tsum_add hg

theorem gelfandBlochTransform_add (L : Submodule ℤ E) {f g : E → H} {k x : E}
    (hf : Summable fun γ : L ↦ (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)))
    (hg : Summable fun γ : L ↦ (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • g (x + (γ : E))) :
    gelfandBlochTransform L (f + g) k x =
      gelfandBlochTransform L f k x + gelfandBlochTransform L g k x := by
  have hf' : Summable fun γ : L ↦
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) := by
    have hmul : (fun γ : L ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))) =
        fun γ : L ↦ (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) •
          ((Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))) := funext fun γ ↦ by
      rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right]
      congr 3; ring
    rw [hmul]; exact hf.const_smul _
  have hg' : Summable fun γ : L ↦
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • g (x + (γ : E)) := by
    have hmul : (fun γ : L ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • g (x + (γ : E))) =
        fun γ : L ↦ (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) •
          ((Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • g (x + (γ : E))) := funext fun γ ↦ by
      rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right]
      congr 3; ring
    rw [hmul]; exact hg.const_smul _
  simp only [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_add L hf' hg',
    smul_add]

/-- The Zak transform is strictly `L^∨`-periodic in the quasimomentum `k`. -/
@[simp]
theorem zakTransform_add_dualLattice (L : Submodule ℤ E) (f : E → H) (k : E)
    (κ : ZLattice.dual L) (x : E) :
    zakTransform L f (k + (κ : E)) x = zakTransform L f k x := by
  simp only [zakTransform_def]
  refine tsum_congr fun γ ↦ ?_
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp κ.2 γ γ.2
  congr 2
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, hm]
  have h1 : Real.fourierChar (-(m : ℝ)) = 1 := by
    apply Circle.coe_inj.mp
    rw [Real.fourierChar_apply, Circle.coe_one]
    have hexp : (↑(2 * Real.pi * (-(m : ℝ))) * Complex.I : ℂ) =
        (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

/-- Shifting `x` by `ℓ ∈ L` multiplies the Zak transform by `𝐞(⟪k, ℓ⟫)`. -/
@[simp]
theorem zakTransform_add_lattice (L : Submodule ℤ E) (f : E → H) (k : E) (ℓ : L) (x : E) :
    zakTransform L f k (x + (ℓ : E)) =
      (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) • zakTransform L f k x := by
  simp only [zakTransform_def]
  have hshift := (Equiv.addRight ℓ).tsum_eq (fun γ : L ↦
    (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)))
  rw [← hshift]
  have hterm (γ : L) :
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (ℓ : E) + (γ : E)) =
        (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
          ((Real.fourierChar (-⟪k, ((γ + ℓ : L) : E)⟫_ℝ) : ℂ) • f (x + ((γ + ℓ : L) : E))) := by
    rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, Submodule.coe_add, inner_add_right]
    have hadd : x + (ℓ : E) + (γ : E) = x + ((γ : E) + (ℓ : E)) := by abel
    have harg : ⟪k, (ℓ : E)⟫_ℝ + -(⟪k, (γ : E)⟫_ℝ + ⟪k, (ℓ : E)⟫_ℝ) = -⟪k, (γ : E)⟫_ℝ := by ring
    rw [hadd, harg]
  simp_rw [hterm]
  exact tsum_const_smul'' _

/-- The periodic Gelfand–Bloch transform is strictly `L`-periodic in the spatial variable `x`. -/
@[simp]
theorem gelfandBlochTransform_add_lattice (L : Submodule ℤ E) (f : E → H) (k : E) (ℓ : L)
    (x : E) :
    gelfandBlochTransform L f k (x + (ℓ : E)) = gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_add_lattice,
    gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, inner_add_right]
  congr 3; ring

/-- Shifting `k` by `κ ∈ L^∨` multiplies the periodic Gelfand–Bloch transform by `𝐞(-⟪κ, x⟫)`. -/
@[simp]
theorem gelfandBlochTransform_add_dualLattice (L : Submodule ℤ E) (f : E → H) (k : E)
    (κ : ZLattice.dual L) (x : E) :
    gelfandBlochTransform L f (k + (κ : E)) x =
      (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) • gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_add_dualLattice,
    gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, inner_add_left]
  congr 3; ring

/-- Shifting `f` by a lattice vector `ℓ ∈ L` multiplies both `zakTransform` and
`gelfandBlochTransform` by `𝐞(⟪k, ℓ⟫)`. -/
@[simp]
theorem zakTransform_translate_lattice (L : Submodule ℤ E) (f : E → H) (k : E) (ℓ : L)
    (x : E) :
    zakTransform L (fun y ↦ f (y + (ℓ : E))) k x =
      (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) • zakTransform L f k x := by
  have h : zakTransform L f k (x + (ℓ : E)) =
      zakTransform L (fun y ↦ f (y + (ℓ : E))) k x := by
    simp only [zakTransform_def, add_assoc]
    exact tsum_congr fun γ ↦ by rw [add_comm (ℓ : E) (γ : E), ← add_assoc]
  rw [← h, zakTransform_add_lattice]

@[simp]
theorem gelfandBlochTransform_translate_lattice (L : Submodule ℤ E) (f : E → H) (k : E) (ℓ : L)
    (x : E) :
    gelfandBlochTransform L (fun y ↦ f (y + (ℓ : E))) k x =
      (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) • gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_translate_lattice,
    gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_comm]

/-- Multiplying `f` by an `L`-periodic scalar function `V` factors out of `zakTransform`. -/
theorem zakTransform_smul_periodic (L : Submodule ℤ E) {V : E → ℂ}
    (hV : ∀ (γ : L) (x : E), V (x + (γ : E)) = V x) (f : E → H) (k x : E) :
    zakTransform L (fun y ↦ V y • f y) k x = V x • zakTransform L f k x := by
  simp only [zakTransform_def]
  have hterm (γ : L) :
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • (V (x + (γ : E)) • f (x + (γ : E))) =
        V x • ((Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))) := by
    rw [hV γ x, smul_comm]
  simp_rw [hterm]
  exact tsum_const_smul'' (V x)

/-- Multiplying `f` by an `L`-periodic scalar function `V` factors out of
`gelfandBlochTransform`. -/
theorem gelfandBlochTransform_smul_periodic (L : Submodule ℤ E) {V : E → ℂ}
    (hV : ∀ (γ : L) (x : E), V (x + (γ : E)) = V x) (f : E → H) (k x : E) :
    gelfandBlochTransform L (fun y ↦ V y • f y) k x = V x • gelfandBlochTransform L f k x := by
  rw [gelfandBlochTransform_eq_fourierChar_smul_zakTransform, zakTransform_smul_periodic L hV,
    gelfandBlochTransform_eq_fourierChar_smul_zakTransform, smul_comm]

end PointwiseDefs

section SchwartzPointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem summable_norm_zakTransform_schwartz (L : Submodule ℤ E) [DiscreteTopology L]
    (f : 𝓢(E, H)) (k x : E) :
    Summable fun γ : L ↦
      ‖(Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))‖ := by
  simpa [norm_smul, Circle.norm_coe] using ZLattice.summable_norm_poisson_left L f x

theorem summable_zakTransform_schwartz [CompleteSpace H] (L : Submodule ℤ E)
    [DiscreteTopology L] (f : 𝓢(E, H)) (k x : E) :
    Summable fun γ : L ↦
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  (summable_norm_zakTransform_schwartz L f k x).of_norm

theorem summable_norm_gelfandBlochTransform_schwartz (L : Submodule ℤ E) [DiscreteTopology L]
    (f : 𝓢(E, H)) (k x : E) :
    Summable fun γ : L ↦
      ‖(Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))‖ := by
  simpa [norm_smul, Circle.norm_coe] using ZLattice.summable_norm_poisson_left L f x

theorem summable_gelfandBlochTransform_schwartz [CompleteSpace H] (L : Submodule ℤ E)
    [DiscreteTopology L] (f : 𝓢(E, H)) (k x : E) :
    Summable fun γ : L ↦
      (Real.fourierChar (-⟪k, x + (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) :=
  (summable_norm_gelfandBlochTransform_schwartz L f k x).of_norm

/-- The Zak transform of a Schwartz function is jointly continuous in `(k, x) ∈ E × E`. -/
theorem continuous_zakTransform_schwartz [CompleteSpace H] (L : Submodule ℤ E)
    [DiscreteTopology L] (f : 𝓢(E, H)) :
    Continuous fun p : E × E ↦ zakTransform L (f : E → H) p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨k₀, x₀⟩ ↦ ?_
  obtain ⟨u, hu, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le L f (‖x₀‖ + 1)
  let s : Set (E × E) := Set.univ ×ˢ Metric.ball x₀ 1
  have hs_open : IsOpen s := isOpen_univ.prod Metric.isOpen_ball
  have hmem : (k₀, x₀) ∈ s := ⟨trivial, Metric.mem_ball_self one_pos⟩
  have hcont_on : ContinuousOn (fun p : E × E ↦ zakTransform L (f : E → H) p.1 p.2) s := by
    refine continuousOn_tsum (fun γ ↦ ?_) hu fun γ p hp ↦ ?_
    · refine Continuous.continuousOn ?_
      have h1 : Continuous fun p : E × E ↦ (Real.fourierChar (-⟪p.1, (γ : E)⟫_ℝ) : ℂ) := by
        fun_prop
      have h2 : Continuous fun p : E × E ↦ f (p.2 + (γ : E)) :=
        f.continuous.comp (continuous_snd.add continuous_const)
      exact h1.smul h2
    · rw [norm_smul, Circle.norm_coe, one_mul]
      refine hle γ p.2 (mem_closedBall_zero_iff.mpr ?_)
      have htri := norm_le_norm_add_norm_sub' p.2 x₀
      have hball : ‖p.2 - x₀‖ < 1 := by simpa [dist_eq_norm] using hp.2
      linarith
  exact hcont_on.continuousAt (hs_open.mem_nhds hmem)

/-- The periodic Gelfand–Bloch transform of a Schwartz function is jointly continuous in
`(k, x) ∈ E × E`. -/
theorem continuous_gelfandBlochTransform_schwartz [CompleteSpace H] (L : Submodule ℤ E)
    [DiscreteTopology L] (f : 𝓢(E, H)) :
    Continuous fun p : E × E ↦ gelfandBlochTransform L (f : E → H) p.1 p.2 := by
  have heq : (fun p : E × E ↦ gelfandBlochTransform L (f : E → H) p.1 p.2) =
      fun p : E × E ↦ (Real.fourierChar (-⟪p.1, p.2⟫_ℝ) : ℂ) •
        zakTransform L (f : E → H) p.1 p.2 :=
    funext fun p ↦ gelfandBlochTransform_eq_fourierChar_smul_zakTransform L (f : E → H) p.1 p.2
  rw [heq]
  have h1 : Continuous fun p : E × E ↦ (Real.fourierChar (-⟪p.1, p.2⟫_ℝ) : ℂ) := by fun_prop
  exact h1.smul (continuous_zakTransform_schwartz L f)

section Poisson

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fourierChar_neg_inner_hasTemperateGrowth (k : E) :
    (fun y : E ↦ (Real.fourierChar (-⟪k, y⟫_ℝ) : ℂ)).HasTemperateGrowth := by
  have heq : (fun y : E ↦ (Real.fourierChar (-⟪k, y⟫_ℝ) : ℂ)) =
      fun y : E ↦ Complex.exp (⟪y, (-(2 * Real.pi)) • k⟫_ℝ * Complex.I) := funext fun y ↦ by
    rw [Real.fourierChar_apply, real_inner_smul_right, real_inner_comm y k]
    congr 1; push_cast; ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (by fun_prop : (fun y : E ↦ ⟪y, (-(2 * Real.pi)) • k⟫_ℝ).HasTemperateGrowth)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def modulateSchwartz (k : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y : E ↦ (Real.fourierChar (-⟪k, y⟫_ℝ) : ℂ)) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma modulateSchwartz_apply (k : E) (f : 𝓢(E, ℂ)) (y : E) :
    modulateSchwartz k f y = (Real.fourierChar (-⟪k, y⟫_ℝ) : ℂ) * f y := by
  simp [modulateSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (fourierChar_neg_inner_hasTemperateGrowth k)]

private lemma fourier_modulateSchwartz (k : E) (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (modulateSchwartz k f : E → ℂ) ξ = 𝓕 (f : E → ℂ) (k + ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [modulateSchwartz_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right, real_inner_comm y k]
  congr 3; ring

/-- **Poisson summation representation of the periodic Gelfand–Bloch transform** on `𝓢(E, ℂ)`:
`(𝒢_L f)(k, x) = (covol(L))⁻¹ * ∑' κ : L^∨, 𝓕 f (k + κ) * 𝐞(⟪κ, x⟫)`. -/
theorem gelfandBlochTransform_schwartz_eq_tsum_fourier (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (f : 𝓢(E, ℂ)) (k x : E) :
    gelfandBlochTransform L (f : E → ℂ) k x = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' κ : ZLattice.dual L, 𝓕 (f : E → ℂ) (k + (κ : E)) *
        (Real.fourierChar ⟪(κ : E), x⟫_ℝ : ℂ) := by
  have h1 : gelfandBlochTransform L (f : E → ℂ) k x =
      ∑' γ : L, (modulateSchwartz k f : E → ℂ) (x + (γ : E)) := by
    simp only [gelfandBlochTransform_def]
    exact tsum_congr fun γ ↦ by rw [modulateSchwartz_apply, smul_eq_mul]
  rw [h1, SchwartzMap.tsum_eq_tsum_dual_fourier (modulateSchwartz k f) L x]
  congr 1
  refine tsum_congr fun κ ↦ ?_
  rw [fourier_modulateSchwartz, Real.fourierChar_apply, real_inner_comm x (κ : E)]
  congr 2; push_cast; ring

/-- **Poisson summation representation of the Zak transform** on `𝓢(E, ℂ)`:
`(𝒵_L f)(k, x) = (covol(L))⁻¹ * ∑' κ : L^∨, 𝓕 f (k + κ) * 𝐞(⟪k + κ, x⟫)`. -/
theorem zakTransform_schwartz_eq_tsum_fourier (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (f : 𝓢(E, ℂ)) (k x : E) :
    zakTransform L (f : E → ℂ) k x = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' κ : ZLattice.dual L, 𝓕 (f : E → ℂ) (k + (κ : E)) *
        (Real.fourierChar ⟪k + (κ : E), x⟫_ℝ : ℂ) := by
  rw [zakTransform_eq_fourierChar_smul_gelfandBlochTransform,
    gelfandBlochTransform_schwartz_eq_tsum_fourier, smul_eq_mul, mul_left_comm]
  congr 1
  rw [← smul_eq_mul, ← tsum_const_smul'' (Real.fourierChar ⟪k, x⟫_ℝ : ℂ)]
  refine tsum_congr fun κ ↦ ?_
  rw [smul_eq_mul, mul_left_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]

theorem integral_fundamentalDomainMeasure_latticeChar_eq_zero (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    ∫ x, (Real.fourierChar (-⟪((0 : ZLattice.dual L) : E), x⟫_ℝ) : ℂ)
        ∂(fundamentalDomainMeasure Ω) = 1 := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  simp

theorem integral_fundamentalDomainMeasure_latticeChar_ne_zero (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    {κ : ZLattice.dual L} (hκ : κ ≠ 0) :
    ∫ x, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) ∂(fundamentalDomainMeasure Ω) = 0 := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  let u₁ : Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
    (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1)
  have hu₁ : (u₁ : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω] fun _ ↦ 1 :=
    (memLp_const (1 : ℂ)).coeFn_toLp
  have hinner : ∫ x, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) ∂(fundamentalDomainMeasure Ω) =
      fourierCoeffFD L Ω u₁ κ := by
    rw [fourierCoeffFD_def]
    refine integral_congr_ae ?_
    filter_upwards [hu₁] with x hx
    rw [hx, mul_one]
  rw [hinner, fourierCoeffFD_eq_inner_latticeFourierBasis L hΩ u₁ κ]
  have h0 : u₁ = latticeFourierBasis L hΩ 0 := by
    apply Lp.ext
    filter_upwards [hu₁, coeFn_latticeFourierBasis L hΩ 0] with x hx1 hx2
    rw [hx1, hx2, latticeChar_def]
    simp
  rw [h0]
  exact (latticeFourierBasis L hΩ).orthonormal.2 hκ

/-- **Fourier coefficients of the periodic Gelfand–Bloch transform** on `𝓢(E, ℂ)`:
`fourierCoeffFD L Ω (gelfandBlochTransform L f k) κ = (covol(L))⁻¹ * 𝓕 f (k + κ)`. -/
theorem fourierCoeffFD_gelfandBlochTransform_schwartz (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (f : 𝓢(E, ℂ))
    (k : E) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (gelfandBlochTransform L (f : E → ℂ) k) κ =
      (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (f : E → ℂ) (k + (κ : E)) := by
  classical
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  rw [fourierCoeffFD_def]
  let coeff : ZLattice.dual L → ℂ :=
    fun μ ↦ (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (f : E → ℂ) (k + (μ : E))
  have hintegrand :
      (fun x ↦ (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) *
          gelfandBlochTransform L (f : E → ℂ) k x) =
        fun x ↦ ∑' μ : ZLattice.dual L,
          coeff μ * (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ) := by
    ext x
    rw [gelfandBlochTransform_schwartz_eq_tsum_fourier]
    have hc : (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * ((ZLattice.covolume L : ℂ)⁻¹ *
        ∑' μ : ZLattice.dual L, 𝓕 (f : E → ℂ) (k + (μ : E)) *
          (Real.fourierChar ⟪(μ : E), x⟫_ℝ : ℂ)) =
        ((Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * (ZLattice.covolume L : ℂ)⁻¹) *
          ∑' μ : ZLattice.dual L, 𝓕 (f : E → ℂ) (k + (μ : E)) *
            (Real.fourierChar ⟪(μ : E), x⟫_ℝ : ℂ) := by ring
    rw [hc, ← smul_eq_mul, ← tsum_const_smul'' _]
    refine tsum_congr fun μ ↦ ?_
    rw [smul_eq_mul]
    have hmul : (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) *
        (Real.fourierChar ⟪(μ : E), x⟫_ℝ : ℂ) =
        (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, Submodule.coe_sub, inner_sub_left]
      congr 3; ring
    calc
      ((Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * (ZLattice.covolume L : ℂ)⁻¹) *
          (𝓕 (f : E → ℂ) (k + (μ : E)) * (Real.fourierChar ⟪(μ : E), x⟫_ℝ : ℂ))
        = coeff μ * ((Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) *
            (Real.fourierChar ⟪(μ : E), x⟫_ℝ : ℂ)) := by dsimp [coeff]; ring
      _ = _ := by rw [hmul]
  rw [hintegrand]
  have hint (μ : ZLattice.dual L) :
      Integrable (fun x ↦ coeff μ *
        (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ))
        (fundamentalDomainMeasure Ω) := by
    have hcont : Continuous fun x : E ↦
        coeff μ * (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ) := by
      fun_prop
    exact (memLp_top_of_bound hcont.aestronglyMeasurable ‖coeff μ‖
      (.of_forall fun x ↦ by simp [Circle.norm_coe])).integrable le_top
  have hsumm : Summable fun μ : ZLattice.dual L ↦
      ∫ x, ‖coeff μ * (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ)‖
        ∂(fundamentalDomainMeasure Ω) := by
    refine ((ZLattice.summable_norm_poisson_right L (modulateSchwartz k f) 0).mul_left
      ‖(ZLattice.covolume L : ℂ)⁻¹‖).congr fun μ ↦ ?_
    have hpt : (fun x : E ↦
        ‖coeff μ * (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ)‖) =
        fun _ ↦ ‖(ZLattice.covolume L : ℂ)⁻¹‖ * ‖𝓕 (f : E → ℂ) (k + (μ : E))‖ := funext fun _ ↦ by
      simp [coeff, Circle.norm_coe]
    rw [hpt, integral_const, probReal_univ, one_smul, fourier_modulateSchwartz, inner_zero_left,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hswap := (integral_tsum_of_summable_integral_norm hint hsumm).symm
  rw [hswap]
  have hterm (μ : ZLattice.dual L) :
      (∫ x, coeff μ * (Real.fourierChar (-⟪((κ - μ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ)
          ∂(fundamentalDomainMeasure Ω)) =
        if μ = κ then coeff κ else 0 := by
    rw [integral_const_mul]
    by_cases hμ : μ = κ
    · have hsub : κ - μ = 0 := sub_eq_zero.mpr hμ.symm
      rw [hsub, integral_fundamentalDomainMeasure_latticeChar_eq_zero L hΩ, ite_eq_left_iff.mpr
        fun hne ↦ absurd hμ hne, hμ, mul_one]
    · have hsub : κ - μ ≠ 0 := fun h ↦ hμ (sub_eq_zero.mp h).symm
      rw [integral_fundamentalDomainMeasure_latticeChar_ne_zero L hΩ hsub,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hμ, mul_zero]
  simp_rw [hterm]
  exact tsum_ite_eq κ _

/-- **Pointwise Brillouin-zone inversion for the Zak transform** on `𝓢(E, H)`:
integrating `(𝒵_L f)(k, x)` over a dual fundamental domain `ΩDual` against its normalized
probability measure recovers `f x` everywhere on `E`. -/
theorem integral_fundamentalDomainMeasure_zakTransform_schwartz [CompleteSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : 𝓢(E, H)) (x : E) :
    ∫ k, zakTransform L (f : E → H) k x ∂(fundamentalDomainMeasure ΩDual) = f x := by
  classical
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  simp only [zakTransform_def]
  have hint (γ : L) :
      Integrable (fun k ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)))
        (fundamentalDomainMeasure ΩDual) := by
    have hcont : Continuous fun k : E ↦
        (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) := by fun_prop
    exact (memLp_top_of_bound hcont.aestronglyMeasurable ‖f (x + (γ : E))‖
      (.of_forall fun k ↦ by simp [norm_smul, Circle.norm_coe])).integrable le_top
  have hsumm : Summable fun γ : L ↦
      ∫ k, ‖(Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))‖
        ∂(fundamentalDomainMeasure ΩDual) := by
    simpa [norm_smul, Circle.norm_coe] using ZLattice.summable_norm_poisson_left L f x
  have hswap := (integral_tsum_of_summable_integral_norm hint hsumm).symm
  rw [hswap]
  have hterm (γ : L) :
      (∫ k, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E))
          ∂(fundamentalDomainMeasure ΩDual)) =
        if γ = 0 then f x else 0 := by
    rw [integral_smul_const]
    let γ' : ZLattice.dual (ZLattice.dual L) := ⟨(γ : E), ZLattice.le_dual_dual L γ.2⟩
    have hint_char :
        (∫ k, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) ∂(fundamentalDomainMeasure ΩDual)) =
          ∫ k, (Real.fourierChar (-⟪(γ' : E), k⟫_ℝ) : ℂ) ∂(fundamentalDomainMeasure ΩDual) := by
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      dsimp only
      rw [real_inner_comm k (γ' : E)]
    rw [hint_char]
    by_cases hγ : γ = 0
    · have hγ' : γ' = 0 := Subtype.ext (by simp [γ', hγ])
      rw [hγ', integral_fundamentalDomainMeasure_latticeChar_eq_zero (ZLattice.dual L) hΩDual,
        ite_eq_left_iff.mpr fun hne ↦ absurd hγ hne, hγ, Submodule.coe_zero, add_zero, one_smul]
    · have hγ' : γ' ≠ 0 := fun h ↦
        hγ (Subtype.ext (congrArg (fun z : ZLattice.dual (ZLattice.dual L) ↦ (z : E)) h))
      rw [integral_fundamentalDomainMeasure_latticeChar_ne_zero (ZLattice.dual L) hΩDual hγ',
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hγ, zero_smul]
  simp_rw [hterm]
  exact tsum_ite_eq 0 _

/-- **Pointwise Brillouin-zone inversion for the periodic Gelfand–Bloch transform** on `𝓢(E, H)`:
`∫ k, 𝐞(⟪k, x⟫) • (𝒢_L f)(k, x) ∂μ_{ΩDual} = f x`. -/
theorem integral_fundamentalDomainMeasure_gelfandBlochTransform_schwartz [CompleteSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : 𝓢(E, H)) (x : E) :
    ∫ k, (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) • gelfandBlochTransform L (f : E → H) k x
        ∂(fundamentalDomainMeasure ΩDual) = f x := by
  have heq : (fun k ↦ (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) • gelfandBlochTransform L (f : E → H) k x) =
      fun k ↦ zakTransform L (f : E → H) k x := funext fun k ↦
    (zakTransform_eq_fourierChar_smul_gelfandBlochTransform L (f : E → H) k x).symm
  rw [heq]
  exact integral_fundamentalDomainMeasure_zakTransform_schwartz L hΩDual f x

end Poisson

end SchwartzPointwise

end MeasureTheory
