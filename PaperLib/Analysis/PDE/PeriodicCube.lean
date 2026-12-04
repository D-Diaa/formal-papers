/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coordinate Periodicity, Periodicity Cubes, and Periodic Gauss–Green Calculus

Domain-agnostic Euclidean periodicity and parametric integral infrastructure on
`EuclideanSpace ℝ (Fin d)` built on `PaperLib.Analysis.PDE.Biharmonic`:

1. **Coordinate periodicity & periodicity cube**: `PDE.IsCoordPeriodic` and `PDE.periodicCube`,
   closed under algebraic and differential operators (`fderiv`, `partialDeriv`, `spatialGrad`,
   `spatialDiv`), periodic box reduction `exists_mem_periodicCube_eq`, exact volume
   `volume_real_periodicCube`, attainment of global suprema on compact cubes, weighted integral
   estimates, and exact equality `IsCoordPeriodic.eLpNorm_top_periodicCube_eq_iSup_abs` between
   `MeasureTheory.eLpNorm f ⊤` and `⨆ x, |f x|`.
2. **Periodic divergence theorem & parametric integrals**: Gauss–Green vanishing
   `integral_spatialDiv_periodicCube_eq_zero`, continuity `continuousOn_integral_periodicCube`,
   time differentiation under the integral sign `hasDerivAt_integral_periodicCube`, and integral
   constancy `integral_periodicCube_eq_const_of_deriv_eq_zero`.
3. **Witnesses**: concrete $2\pi$-periodic positive divergence witness and non-periodic sharpness
   counterexample (`not_integral_spatialDiv_nonperiodic_witness`).

## Main declarations

* `PDE.IsCoordPeriodic`, `PDE.periodicCube`, `PDE.volume_periodicCube`,
  `PDE.volume_real_periodicCube`, `PDE.volume_real_periodicCube_pos`,
  `PDE.IsCoordPeriodic.exists_mem_periodicCube_eq`.
* `PDE.IsCoordPeriodic.bddAbove_range`, `PDE.IsCoordPeriodic.bddAbove_range_abs`,
  `PDE.IsCoordPeriodic.abs_le_iSup_abs`,
  `PDE.IsCoordPeriodic.eLpNorm_top_periodicCube_eq_iSup_abs`,
  `PDE.continuousOn_integrableOn_periodicCube`, `PDE.setIntegral_periodicCube_pos_of_pos`,
  `PDE.setIntegral_abs_mul_le_iSup_abs_mul`,
  `PDE.abs_setIntegral_mul_le_iSup_abs_mul_integral_abs`.
* `PDE.integral_spatialDiv_periodicCube_eq_zero`,
  `PDE.integral_spatialDiv_periodicCube_eq_zero_of_contDiff`,
  `PDE.continuousOn_integral_periodicCube`, `PDE.hasDerivAt_integral_periodicCube`,
  `PDE.deriv_integral_periodicCube`, `PDE.integral_periodicCube_eq_const_of_deriv_eq_zero`.
* `PDE.sinFirstField`, `PDE.isCoordPeriodic_sinFirst`,
  `PDE.integral_spatialDiv_periodicCube_witness`,
  `PDE.not_integral_spatialDiv_nonperiodic_witness`.
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

private theorem contDiffAt_coord_space {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ n u x) (i : Fin d) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu

private theorem differentiableAt_coord_space {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

private theorem iSup_abs_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_bdd : BddAbove (Set.range fun x ↦ |f x|)) : 0 ≤ ⨆ x, |f x| :=
  (abs_nonneg (f 0)).trans (le_ciSup hf_bdd 0)

/-! ### Section 1: Coordinate Periodicity and Periodicity Cubes -/

section PeriodicCube

variable {d : ℕ} {F G H : Type*}

/-- A map $f : \mathbb{R}^d \to F$ is coordinate-$L$-periodic if it is periodic with period
$L$ along every coordinate basis vector `EuclideanSpace.single i L`. -/
def IsCoordPeriodic (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ i : Fin d, Function.Periodic f (EuclideanSpace.single i L)

theorem isCoordPeriodic_def (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    IsCoordPeriodic L f ↔ ∀ i : Fin d, Function.Periodic f (EuclideanSpace.single i L) :=
  Iff.rfl

@[simp, grind =]
theorem isCoordPeriodic_iff (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    IsCoordPeriodic L f ↔ ∀ i : Fin d, Function.Periodic f (EuclideanSpace.single i L) :=
  Iff.rfl

/-- Translation invariance along one positive coordinate period. -/
theorem IsCoordPeriodic.add_single {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    f (x + EuclideanSpace.single i L) = f x :=
  hf i x

/-- Translation invariance along an integer multiple of one coordinate period. -/
theorem IsCoordPeriodic.add_zsmul_single {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (i : Fin d) (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    f (x + k • EuclideanSpace.single i L) = f x :=
  (hf i).zsmul k x

/-- Translation invariance along a coordinate integer lattice shift. -/
theorem IsCoordPeriodic.add_sum_zsmul_single {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    f (x + ∑ i : Fin d, k i • EuclideanSpace.single i L) = f x := by
  have hS : ∀ s : Finset (Fin d),
      f (x + ∑ i ∈ s, k i • EuclideanSpace.single i L) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, hf.add_zsmul_single, ih]
  exact hS Finset.univ

/-- The closed $L$-periodicity cube $\{x \in \mathbb{R}^d \mid \forall i,\, 0 \le x_i \le L\}$. -/
def periodicCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  euclideanBox 0 (WithLp.toLp 2 fun _ ↦ L)

theorem periodicCube_def (d : ℕ) (L : ℝ) :
    periodicCube d L = euclideanBox 0 (WithLp.toLp 2 fun _ ↦ L) := rfl

@[simp, grind =]
theorem mem_periodicCube_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicCube d L ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ L := by
  rw [periodicCube_def, mem_euclideanBox_iff]
  rfl

/-- The periodicity cube `periodicCube d L` is closed in $\mathbb{R}^d$. -/
theorem isClosed_periodicCube (d : ℕ) (L : ℝ) : IsClosed (periodicCube d L) := by
  rw [periodicCube_def]; exact isClosed_euclideanBox _ _

/-- The periodicity cube `periodicCube d L` is compact in $\mathbb{R}^d$. -/
theorem isCompact_periodicCube (d : ℕ) (L : ℝ) : IsCompact (periodicCube d L) := by
  rw [periodicCube_def]; exact isCompact_euclideanBox _ _

/-- The periodicity cube `periodicCube d L` is Lebesgue-measurable. -/
theorem measurableSet_periodicCube (d : ℕ) (L : ℝ) : MeasurableSet (periodicCube d L) :=
  (isClosed_periodicCube d L).measurableSet

/-- The origin belongs to `periodicCube d L` whenever `0 ≤ L`. -/
theorem zero_mem_periodicCube {L : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ periodicCube d L := by
  rw [mem_periodicCube_iff]; intro _; exact ⟨le_rfl, hL⟩

/-- `periodicCube d L` is nonempty whenever `0 ≤ L`. -/
theorem nonempty_periodicCube {L : ℝ} (hL : 0 ≤ L) : (periodicCube d L).Nonempty :=
  ⟨0, zero_mem_periodicCube hL⟩

/-- Explicit coordinate characterization of `interior (periodicCube d L)`. -/
theorem interior_periodicCube (d : ℕ) (L : ℝ) :
    interior (periodicCube d L) = {x | ∀ i : Fin d, 0 < x i ∧ x i < L} := by
  rw [periodicCube_def, interior_euclideanBox]; rfl

/-- When `0 < L`, `periodicCube d L` equals the closure of its interior. -/
theorem closure_interior_periodicCube {L : ℝ} (hL : 0 < L) :
    closure (interior (periodicCube d L)) = periodicCube d L := by
  rw [periodicCube_def]
  exact closure_interior_euclideanBox (a := 0) (b := WithLp.toLp 2 fun _ ↦ L) fun _ ↦ hL

/-- Exact Lebesgue measure of `periodicCube d L`. -/
theorem volume_periodicCube (d : ℕ) (L : ℝ) :
    volume (periodicCube d L) = (ENNReal.ofReal L) ^ d := by
  rw [periodicCube_def]
  have hpre : euclideanBox (0 : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 fun _ ↦ L) =
      WithLp.ofLp ⁻¹' Set.Icc (0 : Fin d → ℝ) (fun _ ↦ L) := by
    ext x
    simp only [mem_euclideanBox_iff, PiLp.zero_apply, mem_preimage, Set.mem_Icc, Pi.le_def,
      forall_and]
    rfl
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- Exact real Lebesgue volume `L ^ d` of `periodicCube d L` for `0 ≤ L`. -/
theorem volume_real_periodicCube {L : ℝ} (hL : 0 ≤ L) :
    volume.real (periodicCube d L) = L ^ d := by
  rw [measureReal_def, volume_periodicCube d L, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- Strict positivity of `volume.real (periodicCube d L)` when `0 < L`. -/
theorem volume_real_periodicCube_pos {L : ℝ} (hL : 0 < L) :
    0 < volume.real (periodicCube d L) := by
  rw [periodicCube_def]
  exact volume_real_euclideanBox_pos (a := 0) (b := WithLp.toLp 2 fun _ ↦ L) fun _ ↦ hL

/-- Every point of $\mathbb{R}^d$ has an $L$-periodic representative inside `periodicCube d L`. -/
theorem IsCoordPeriodic.exists_mem_periodicCube_eq {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsCoordPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ periodicCube d L, f y = f x := by
  let k : Fin d → ℤ := fun i ↦ ⌊x i / L⌋
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ x i - (k i : ℝ) * L
  refine ⟨y, ?_, ?_⟩
  · rw [mem_periodicCube_iff]
    intro i
    have hfl : (k i : ℝ) ≤ x i / L := Int.floor_le (x i / L)
    have hlt : x i / L < (k i : ℝ) + 1 := Int.lt_floor_add_one (x i / L)
    have h1 : (k i : ℝ) * L ≤ x i := (le_div_iff₀ hL).mp hfl
    have h2 : x i < ((k i : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hlt
    exact ⟨sub_nonneg.mpr h1, by linarith⟩
  · have hx : x = y + ∑ i : Fin d, k i • EuclideanSpace.single i L := by
      ext j
      simp only [y, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        zsmul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    conv_rhs => rw [hx]
    exact (hf.add_sum_zsmul_single k y).symm

/-- Constant maps are coordinate-periodic for every period `L`. -/
theorem isCoordPeriodic_const (L : ℝ) (c : F) :
    IsCoordPeriodic L (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ _ ↦ rfl

/-- Postcomposition preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.comp {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (g : F → G) : IsCoordPeriodic L (fun x ↦ g (f x)) :=
  fun i x ↦ congrArg g (hf i x)

/-- Binary pointwise composition preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.comp₂ {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    {g : EuclideanSpace ℝ (Fin d) → G} (hf : IsCoordPeriodic L f) (hg : IsCoordPeriodic L g)
    (op : F → G → H) : IsCoordPeriodic L (fun x ↦ op (f x) (g x)) := fun i x ↦ by
  dsimp only; rw [hf i x, hg i x]

/-- Pointwise addition preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.add [Add F] {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (hg : IsCoordPeriodic L g) :
    IsCoordPeriodic L (fun x ↦ f x + g x) :=
  hf.comp₂ hg (· + ·)

/-- Pointwise subtraction preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.sub [Sub F] {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (hg : IsCoordPeriodic L g) :
    IsCoordPeriodic L (fun x ↦ f x - g x) :=
  hf.comp₂ hg (· - ·)

/-- Pointwise negation preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.neg [Neg F] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) : IsCoordPeriodic L (fun x ↦ -f x) :=
  hf.comp (-·)

/-- Pointwise scalar multiplication preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.smul [SMul ℝ F] {L : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hφ : IsCoordPeriodic L φ) (hu : IsCoordPeriodic L u) :
    IsCoordPeriodic L (fun x ↦ φ x • u x) :=
  hφ.comp₂ hu (· • ·)

/-- Scaling by a constant preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.const_smul [SMul ℝ F] {L : ℝ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsCoordPeriodic L u) : IsCoordPeriodic L (fun x ↦ c • u x) :=
  hu.comp (c • ·)

/-- Pointwise multiplication preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.mul [Mul F] {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (hg : IsCoordPeriodic L g) :
    IsCoordPeriodic L (fun x ↦ f x * g x) :=
  hf.comp₂ hg (· * ·)

/-- Pointwise inversion preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.inv [Inv F] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) : IsCoordPeriodic L (fun x ↦ (f x)⁻¹) :=
  hf.comp (·⁻¹)

/-- Pointwise division preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.div [Div F] {L : ℝ} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsCoordPeriodic L f) (hg : IsCoordPeriodic L g) :
    IsCoordPeriodic L (fun x ↦ f x / g x) :=
  hf.comp₂ hg (· / ·)

/-- Pointwise real inner product preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.inner [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → F} (hu : IsCoordPeriodic L u)
    (hv : IsCoordPeriodic L v) : IsCoordPeriodic L (fun x ↦ ⟪u x, v x⟫_ℝ) :=
  hu.comp₂ hv (fun a b ↦ ⟪a, b⟫_ℝ)

/-- Pointwise norm preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.norm [NormedAddCommGroup F] {L : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsCoordPeriodic L u) :
    IsCoordPeriodic L (fun x ↦ ‖u x‖) :=
  hu.comp (fun v ↦ ‖v‖)

/-- Fréchet derivative preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.fderiv [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsCoordPeriodic L f) :
    IsCoordPeriodic L (fderiv ℝ f) := fun i x ↦ by
  have htr : (fun y ↦ f (y + EuclideanSpace.single i L)) = f := funext (hf i)
  calc
    _root_.fderiv ℝ f (x + EuclideanSpace.single i L)
        = _root_.fderiv ℝ (fun y ↦ f (y + EuclideanSpace.single i L)) x :=
      (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (EuclideanSpace.single i L)).symm
    _ = _root_.fderiv ℝ f x := by rw [htr]

/-- Coordinate partial derivative `partialDeriv j` preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.partialDeriv [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsCoordPeriodic L f) (j : Fin d) :
    IsCoordPeriodic L (partialDeriv j f) := fun i x ↦ by
  rw [partialDeriv_apply, partialDeriv_apply, hf.fderiv i x]

/-- Spatial gradient `spatialGrad` preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.spatialGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCoordPeriodic L f) : IsCoordPeriodic L (spatialGrad f) := fun i x ↦ by
  ext j; simp only [spatialGrad_apply, hf.partialDeriv j i x]

/-- Spatial divergence `spatialDiv` preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.spatialDiv {L : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : IsCoordPeriodic L u) :
    IsCoordPeriodic L (spatialDiv u) := fun i x ↦ by
  rw [spatialDiv_apply, spatialDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (hu.comp (fun v ↦ v j)).partialDeriv j i x

section SupremumNorm

/-- Any continuous coordinate-$L$-periodic scalar function with `0 < L` attains its global
maximum on `periodicCube d L`, so its range is bounded above. -/
theorem IsCoordPeriodic.bddAbove_range {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsCoordPeriodic L f) :
    BddAbove (Set.range f) := by
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_periodicCube d L).exists_isMaxOn (nonempty_periodicCube hL.le) hf_cont.continuousOn
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := hf_per.exists_mem_periodicCube_eq hL x
  rw [← hy_eq]
  exact hx₀ hy_mem

/-- Boundedness above of `|f ·|` for continuous coordinate-$L$-periodic real functions. -/
theorem IsCoordPeriodic.bddAbove_range_abs {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsCoordPeriodic L f) :
    BddAbove (Set.range fun x ↦ |f x|) :=
  hf_per.norm.bddAbove_range hL hf_cont.norm

/-- Pointwise bound `|f x| ≤ ⨆ y, |f y|` for continuous coordinate-$L$-periodic real functions
(`0 < L`). -/
theorem IsCoordPeriodic.abs_le_iSup_abs {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsCoordPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    |f x| ≤ ⨆ y, |f y| :=
  le_ciSup (hf_per.bddAbove_range_abs hL hf_cont) x

/-- The essential supremum norm `(eLpNorm f ⊤ (volume.restrict (periodicCube d L))).toReal`
of a continuous $L$-periodic scalar function coincides with the spatial maximum norm
`⨆ x, |f x|`. -/
theorem IsCoordPeriodic.eLpNorm_top_periodicCube_eq_iSup_abs {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsCoordPeriodic L f) :
    (eLpNorm f ⊤ (volume.restrict (periodicCube d L))).toReal = ⨆ x, |f x| := by
  have hbdd := hf_per.bddAbove_range_abs hL hf_cont
  have h0 : 0 ≤ ⨆ x, |f x| := iSup_abs_nonneg hbdd
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    (isCompact_periodicCube d L).exists_isMaxOn (nonempty_periodicCube hL.le)
      hf_cont.abs.continuousOn
  have hmax_eq : ⨆ x, |f x| = |f x₀| := by
    refine le_antisymm (ciSup_le fun x ↦ ?_) (le_ciSup hbdd x₀)
    obtain ⟨y, hy_mem, hy_eq⟩ := hf_per.exists_mem_periodicCube_eq hL x
    rw [← hy_eq]
    exact hx₀_max hy_mem
  have htop_le :
      eLpNorm f ⊤ (volume.restrict (periodicCube d L)) ≤ ENNReal.ofReal (⨆ x, |f x|) := by
    rw [eLpNorm_exponent_top hf_cont.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hf_per.abs_le_iSup_abs hL hf_cont x)
  have hlt_top : eLpNorm f ⊤ (volume.restrict (periodicCube d L)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop_le
  have hle_toReal : (eLpNorm f ⊤ (volume.restrict (periodicCube d L))).toReal ≤ ⨆ x, |f x| :=
    ENNReal.toReal_le_of_le_ofReal h0 htop_le
  have htoReal_ge : ⨆ x, |f x| ≤ (eLpNorm f ⊤ (volume.restrict (periodicCube d L))).toReal := by
    by_contra hlt
    push Not at hlt
    set b := (eLpNorm f ⊤ (volume.restrict (periodicCube d L))).toReal
    have hb_ge : 0 ≤ b := ENNReal.toReal_nonneg
    have hlt_max : b < |f x₀| := hmax_eq ▸ hlt
    let U : Set (EuclideanSpace ℝ (Fin d)) := {x | b < |f x|}
    have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont.abs
    have hx₀_U : x₀ ∈ U := hlt_max
    have hx₀_cl : x₀ ∈ closure (interior (periodicCube d L)) := by
      rw [closure_interior_periodicCube hL]; exact hx₀_mem
    obtain ⟨y, hy_U, hy_int⟩ := mem_closure_iff.mp hx₀_cl U hU_open hx₀_U
    have hV_open : IsOpen (U ∩ interior (periodicCube d L)) := hU_open.inter isOpen_interior
    have hV_pos : 0 < volume (U ∩ interior (periodicCube d L)) :=
      hV_open.measure_pos volume ⟨y, hy_U, hy_int⟩
    have hV_res : 0 < volume.restrict (periodicCube d L) (U ∩ interior (periodicCube d L)) := by
      rw [Measure.restrict_apply hV_open.measurableSet]
      have hsub : U ∩ interior (periodicCube d L) ∩ periodicCube d L =
          U ∩ interior (periodicCube d L) :=
        inter_eq_left.mpr (inter_subset_right.trans interior_subset)
      rwa [hsub]
    have hss : eLpNormEssSup f (volume.restrict (periodicCube d L)) = ENNReal.ofReal b := by
      rw [← eLpNorm_exponent_top hf_cont.aestronglyMeasurable]
      exact (ENNReal.ofReal_toReal hlt_top).symm
    have hzero : volume.restrict (periodicCube d L)
        {x | eLpNormEssSup f (volume.restrict (periodicCube d L)) < ‖f x‖ₑ} = 0 :=
      meas_eLpNormEssSup_lt
    have hsub : U ∩ interior (periodicCube d L) ⊆
        {x | eLpNormEssSup f (volume.restrict (periodicCube d L)) < ‖f x‖ₑ} := by
      intro z hz
      have hfz_pos : 0 < |f z| := lt_of_le_of_lt hb_ge hz.1
      change eLpNormEssSup f (volume.restrict (periodicCube d L)) < ‖f z‖ₑ
      rw [hss, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hfz_pos]
      exact hz.1
    exact hV_res.ne' (measure_mono_null hsub hzero)
  exact le_antisymm hle_toReal htoReal_ge

/-- Integrability of any continuous function on `periodicCube d L`. -/
theorem continuousOn_integrableOn_periodicCube {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → F} [NormedAddCommGroup F]
    (hf : ContinuousOn f (periodicCube d L)) :
    IntegrableOn f (periodicCube d L) volume :=
  hf.integrableOn_compact (isCompact_periodicCube d L)

/-- Strict positivity of the integral of a continuous strictly positive function on
`periodicCube d L` (`0 < L`). -/
theorem setIntegral_periodicCube_pos_of_pos {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f (periodicCube d L))
    (hf_pos : ∀ x ∈ periodicCube d L, 0 < f x) :
    0 < ∫ x in periodicCube d L, f x := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_periodicCube d L).exists_isMinOn (nonempty_periodicCube hL.le) hf_cont
  have hm_pos : 0 < f x₀ := hf_pos x₀ hx₀_mem
  have hvol_pos : 0 < volume.real (periodicCube d L) := volume_real_periodicCube_pos hL
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ f x₀)
      (periodicCube d L) volume :=
    integrableOn_const (isCompact_periodicCube d L).measure_lt_top.ne
  have hf_int : IntegrableOn f (periodicCube d L) volume :=
    continuousOn_integrableOn_periodicCube hf_cont
  have hle : ∫ _ in periodicCube d L, f x₀ ≤ ∫ x in periodicCube d L, f x :=
    setIntegral_mono_on hconst_int hf_int (measurableSet_periodicCube d L) fun x hx ↦ hx₀_min hx
  have hval : (∫ _ in periodicCube d L, f x₀) = f x₀ * volume.real (periodicCube d L) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos hm_pos hvol_pos]

/-- Integral weighted bound `|∫_V g * φ| ≤ (⨆ y, |g y|) * ∫_V φ` for continuous $L$-periodic
`g` and nonnegative integrable `φ` on `periodicCube d L`. -/
theorem setIntegral_abs_mul_le_iSup_abs_mul {L : ℝ} (hL : 0 < L)
    {g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_per : IsCoordPeriodic L g)
    (hφ_nonneg : ∀ x ∈ periodicCube d L, 0 ≤ φ x)
    (hφ_int : IntegrableOn φ (periodicCube d L) volume) :
    |∫ x in periodicCube d L, g x * φ x| ≤ (⨆ y, |g y|) * ∫ x in periodicCube d L, φ x := by
  set M := ⨆ y, |g y|
  have hbound : ∀ x, ‖g x‖ ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs] using hg_per.abs_le_iSup_abs hL hg_cont x
  have hgφ_int : IntegrableOn (fun x ↦ g x * φ x) (periodicCube d L) volume :=
    hφ_int.bdd_mul hg_cont.aestronglyMeasurable (ae_of_all _ hbound)
  have hle : |∫ x in periodicCube d L, g x * φ x| ≤ ∫ x in periodicCube d L, M * φ x := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on hgφ_int.norm (hφ_int.const_mul M)
      (measurableSet_periodicCube d L) fun x hx ↦ ?_
    rw [abs_mul, abs_of_nonneg (hφ_nonneg x hx)]
    exact mul_le_mul_of_nonneg_right (hg_per.abs_le_iSup_abs hL hg_cont x) (hφ_nonneg x hx)
  simpa only [integral_const_mul] using hle

/-- General weighted integral bound `|∫_V g * f| ≤ (⨆ y, |g y|) * ∫_V |f|` for continuous
$L$-periodic `g` and continuous `f` on `periodicCube d L`. -/
theorem abs_setIntegral_mul_le_iSup_abs_mul_integral_abs {L : ℝ} (hL : 0 < L)
    {g f : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_per : IsCoordPeriodic L g)
    (hf_cont : Continuous f) :
    |∫ x in periodicCube d L, g x * f x| ≤ (⨆ y, |g y|) * ∫ x in periodicCube d L, |f x| := by
  set M := ⨆ y, |g y|
  have hgf_int : IntegrableOn (fun x ↦ g x * f x) (periodicCube d L) volume :=
    continuousOn_integrableOn_periodicCube (hg_cont.mul hf_cont).continuousOn
  have hf_abs_int : IntegrableOn (fun x ↦ |f x|) (periodicCube d L) volume :=
    continuousOn_integrableOn_periodicCube hf_cont.abs.continuousOn
  have hle : |∫ x in periodicCube d L, g x * f x| ≤ ∫ x in periodicCube d L, M * |f x| := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on hgf_int.norm (hf_abs_int.const_mul M)
      (measurableSet_periodicCube d L) fun x _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_per.abs_le_iSup_abs hL hg_cont x) (abs_nonneg (f x))
  simpa only [integral_const_mul] using hle

end SupremumNorm

end PeriodicCube

/-! ### Section 2: Periodic Divergence Theorem and Parametric Integration -/

section PeriodicDivergenceAndIntegral

variable {d : ℕ}

/-- **Periodic Gauss–Green theorem on `periodicCube d L`**: if `0 ≤ L`, `u` is continuous on
`periodicCube d L`, differentiable on its interior, `spatialDiv u` is integrable on
`periodicCube d L`, and `u` is coordinate-$L$-periodic, then
`∫ x in periodicCube d L, spatialDiv u x = 0`. -/
theorem integral_spatialDiv_periodicCube_eq_zero {L : ℝ} (hL : 0 ≤ L)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_cont : ContinuousOn u (periodicCube d L))
    (hu_diff : DifferentiableOn ℝ u (interior (periodicCube d L)))
    (hdiv_int : IntegrableOn (spatialDiv u) (periodicCube d L) volume)
    (hu_per : IsCoordPeriodic L u) :
    ∫ x in periodicCube d L, spatialDiv u x = 0 := by
  cases d with
  | zero => simp [spatialDiv_apply]
  | succ n =>
    let a : EuclideanSpace ℝ (Fin (n + 1)) := 0
    let b : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun _ ↦ L
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have hab : ∀ i : Fin (n + 1), eL a i ≤ eL b i := fun _ ↦ hL
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = periodicCube (n + 1) L := by
      ext x
      simp only [mem_preimage, Set.mem_Icc, Pi.le_def, mem_periodicCube_iff, eL, a, b]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    have hbox_eq' : Set.Icc (eL a) (eL b) = eL.symm ⁻¹' periodicCube (n + 1) L := by
      rw [← hbox_eq, eL.symm_preimage_preimage]
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ u (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ u z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hvol_eq : ∫ x in periodicCube (n + 1) L, spatialDiv u x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (measurableSet_periodicCube (n + 1) L) fun x _ ↦ ?_
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hvol_eq]
    have hdiv_eq : ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) =
        ∑ i : Fin (n + 1),
          ((∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL b i) y)) -
            ∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL a i) y)) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
        countable_empty ?_ ?_ ?_
      · exact fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu_cont).comp
            eL.symm.continuousOn hbox_eq'.subset
      · intro y hy i
        have hy_int : eL.symm y ∈ interior (periodicCube (n + 1) L) := by
          rw [interior_periodicCube]
          intro j
          simpa [eL, a, b] using hy.1 j (mem_univ j)
        have hdu : DifferentiableAt ℝ u (eL.symm y) :=
          (hu_diff (eL.symm y) hy_int).differentiableAt (isOpen_interior.mem_nhds hy_int)
        have hdi : DifferentiableAt ℝ (fun z ↦ u z i) (eL.symm y) :=
          differentiableAt_coord_space hdu i
        exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) (measurableSet_periodicCube (n + 1) L)
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface : ∀ y : Fin n → ℝ,
        f i (i.insertNth (eL b i) y) = f i (i.insertNth (eL a i) y) := fun y ↦ by
      have hshift : eL.symm (i.insertNth (eL b i) y) =
          eL.symm (i.insertNth (eL a i) y) + EuclideanSpace.single i L := by
        ext j
        by_cases hji : j = i
        · subst hji
          have h1 : (eL.symm (j.insertNth (eL b j) y)) j = L :=
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j (eL b j) y
          have h2 : (eL.symm (j.insertNth (eL a j) y)) j = 0 :=
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j (eL a j) y
          simp [PiLp.add_apply, h1, h2]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          have h1 : (eL.symm (i.insertNth (eL b i) y)) (i.succAbove k) = y k :=
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (eL b i) y k
          have h2 : (eL.symm (i.insertNth (eL a i) y)) (i.succAbove k) = y k :=
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (eL a i) y k
          simp [PiLp.add_apply, h1, h2, hji]
      dsimp only [f]
      rw [hshift, hu_per.add_single i]
    simp_rw [hface]
    exact sub_self _

/-- Global `ContDiff` specialization of the periodic Gauss–Green theorem on `periodicCube d L`. -/
theorem integral_spatialDiv_periodicCube_eq_zero_of_contDiff {L : ℝ} (hL : 0 ≤ L)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 u) (hu_per : IsCoordPeriodic L u) :
    ∫ x in periodicCube d L, spatialDiv u x = 0 := by
  have hsum : spatialDiv u = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x :=
    funext fun x ↦ spatialDiv_apply u x
  have hterm : ∀ i : Fin d, Continuous (fun x ↦ partialDeriv i (fun y ↦ u y i) x) :=
    fun i ↦
      (ContDiff.partialDeriv
        (contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_coord_space hu.contDiffAt i)
        (m := 0) (by norm_num) i).continuous
  have hsum_cont : ∀ s : Finset (Fin d),
      Continuous fun x ↦ ∑ i ∈ s, partialDeriv i (fun y ↦ u y i) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using Continuous.fun_add (hterm a) ih
  have hdiv_cont : Continuous (spatialDiv u) := hsum ▸ hsum_cont Finset.univ
  exact integral_spatialDiv_periodicCube_eq_zero hL hu.continuous.continuousOn
    (hu.differentiable one_ne_zero).differentiableOn
    (continuousOn_integrableOn_periodicCube hdiv_cont.continuousOn) hu_per

section ParametricIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuity in time of a parametric spatial integral over `periodicCube d L`. -/
theorem continuousOn_integral_periodicCube {L : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ I)) :
    ContinuousOn (fun t ↦ ∫ x in periodicCube d L, f x t) I := by
  intro t₀ ht₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  have hK_sub : periodicCube d L ×ˢ Metric.closedBall t₀ (r / 2) ⊆ Set.univ ×ˢ I := by
    intro ⟨x, t⟩ ⟨_, ht⟩
    refine ⟨trivial, hr_sub ?_⟩
    exact Metric.closedBall_subset_ball (half_lt_self hr_pos) ht
  have hK : IsCompact (periodicCube d L ×ˢ Metric.closedBall t₀ (r / 2)) :=
    (isCompact_periodicCube d L).prod (isCompact_closedBall t₀ (r / 2))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hK_sub)
  have hbound_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ C)
      (volume.restrict (periodicCube d L)) :=
    integrableOn_const (isCompact_periodicCube d L).measure_lt_top.ne
  have hcont_at : ContinuousAt (fun t ↦ ∫ x in periodicCube d L, f x t) t₀ := by
    refine MeasureTheory.continuousAt_of_dominated
      (F := fun t x ↦ f x t) (μ := volume.restrict (periodicCube d L))
      (bound := fun _ ↦ C) ?_ ?_ hbound_int ?_
    · refine eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos hr_pos)) fun t ht ↦ ?_
      have htI : t ∈ I := hr_sub ((Metric.ball_subset_ball (half_lt_self hr_pos).le) ht)
      have hslice : Continuous (fun x ↦ f x t) := by
        rw [continuous_iff_continuousAt]
        intro x
        exact ((hf.continuousAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, htI⟩)).comp
          (continuousAt_id.prodMk continuousAt_const))
      exact hslice.aestronglyMeasurable
    · refine eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos hr_pos)) fun t ht ↦ ?_
      rw [ae_restrict_iff' (measurableSet_periodicCube d L)]
      exact ae_of_all _ fun x hx ↦ hC (x, t) ⟨hx, Metric.ball_subset_closedBall ht⟩
    · refine ae_of_all _ fun x ↦ ?_
      have hct : ContinuousAt (Function.uncurry f) (x, t₀) :=
        hf.continuousAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩)
      exact hct.comp (continuousAt_const.prodMk continuousAt_id)
  exact hcont_at.continuousWithinAt

/-- Differentiation under the integral sign on `periodicCube d L` for a jointly `C¹` function
on `Set.univ ×ˢ I` (`IsOpen I`). -/
theorem hasDerivAt_integral_periodicCube {L : ℝ} {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ I)) :
    HasDerivAt (fun t ↦ ∫ x in periodicCube d L, f x t)
      (∫ x in periodicCube d L, deriv (fun s ↦ f x s) t₀) t₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  have hK_sub : periodicCube d L ×ˢ Metric.closedBall t₀ (r / 2) ⊆ Set.univ ×ˢ I := by
    intro ⟨x, t⟩ ⟨_, ht⟩
    refine ⟨trivial, hr_sub ?_⟩
    exact Metric.closedBall_subset_ball (half_lt_self hr_pos) ht
  have hK : IsCompact (periodicCube d L ×ˢ Metric.closedBall t₀ (r / 2)) :=
    (isCompact_periodicCube d L).prod (isCompact_closedBall t₀ (r / 2))
  let F' : EuclideanSpace ℝ (Fin d) × ℝ → F :=
    fun w ↦ fderiv ℝ (Function.uncurry f) w (0, (1 : ℝ))
  have hF'_cont : ContinuousOn F' (Set.univ ×ˢ I) :=
    (hf.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hI) le_rfl).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have hbound_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ C)
      (volume.restrict (periodicCube d L)) :=
    integrableOn_const (isCompact_periodicCube d L).measure_lt_top.ne
  have hslice_cont : ∀ t ∈ I, Continuous (fun x ↦ f x t) := fun t ht ↦ by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hf.continuousOn.continuousAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)).comp
      (continuousAt_id.prodMk continuousAt_const)
  have hF'_slice : Continuous (fun x ↦ F' (x, t₀)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hF'_cont.continuousAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩)).comp
      (continuousAt_id.prodMk continuousAt_const)
  have hdiff_pt : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t ∈ Metric.ball t₀ (r / 2),
      HasDerivAt (fun s ↦ f x s) (F' (x, t)) t := by
    intro x t ht
    have htI : t ∈ I := hr_sub ((Metric.ball_subset_ball (half_lt_self hr_pos).le) ht)
    have hmem : (x, t) ∈ Set.univ ×ˢ I := ⟨trivial, htI⟩
    have hfa := (hf.contDiffAt ((isOpen_univ.prod hI).mem_nhds hmem)).differentiableAt one_ne_zero
    exact hfa.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (periodicCube d L))
    (F := fun t x ↦ f x t) (F' := fun t x ↦ F' (x, t)) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t₀ (half_pos hr_pos)) ?_ ?_ ?_ ?_ hbound_int ?_
  · have hcongr : ∫ x in periodicCube d L, F' (x, t₀) =
        ∫ x in periodicCube d L, deriv (fun s ↦ f x s) t₀ := by
      refine setIntegral_congr_fun (measurableSet_periodicCube d L) fun x _ ↦ ?_
      exact (hdiff_pt x t₀ (Metric.mem_ball_self (half_pos hr_pos))).deriv.symm
    exact hcongr ▸ hmain.2
  · refine eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos hr_pos)) fun t ht ↦ ?_
    have htI : t ∈ I := hr_sub ((Metric.ball_subset_ball (half_lt_self hr_pos).le) ht)
    exact (hslice_cont t htI).aestronglyMeasurable
  · exact (continuousOn_integrableOn_periodicCube (hslice_cont t₀ ht₀).continuousOn)
  · exact hF'_slice.aestronglyMeasurable
  · rw [ae_restrict_iff' (measurableSet_periodicCube d L)]
    exact ae_of_all _ fun x hx t ht ↦ hC (x, t) ⟨hx, Metric.ball_subset_closedBall ht⟩
  · exact ae_of_all _ fun x t ht ↦ hdiff_pt x t ht

/-- Derivative under the integral sign on `periodicCube d L` in `deriv` form for a jointly `C¹`
function on `Set.univ ×ˢ I` (`IsOpen I`). -/
theorem deriv_integral_periodicCube {L : ℝ} {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ I)) :
    deriv (fun t ↦ ∫ x in periodicCube d L, f x t) t₀ =
      ∫ x in periodicCube d L, deriv (fun s ↦ f x s) t₀ :=
  (hasDerivAt_integral_periodicCube hI ht₀ hf).deriv

/-- If `I` is an open convex subset of `ℝ` (e.g. an open interval) and the spatial integral
`∫_V f(x, t) dx` has zero time derivative on `I`, then the integral is constant on `I`. -/
theorem integral_periodicCube_eq_const_of_deriv_eq_zero {L : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ I))
    (hderiv : ∀ t ∈ I, ∫ x in periodicCube d L, deriv (fun s ↦ f x s) t = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∫ x in periodicCube d L, f x t₁ = ∫ x in periodicCube d L, f x t₂ :=
  hI_conv.is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ ((hasDerivAt_integral_periodicCube hI_open ht hf (L := L)).differentiableAt
      ).differentiableWithinAt)
    (fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ ∫ x in periodicCube d L, f x s) 0 t := by
        simpa only [hderiv t ht] using hasDerivAt_integral_periodicCube hI_open ht hf (L := L)
      rw [fderivWithin_eq_fderiv (hI_open.uniqueDiffWithinAt ht) hd.differentiableAt,
        hd.hasFDerivAt.fderiv]
      simp)
    ht₁ ht₂

end ParametricIntegral

end PeriodicDivergenceAndIntegral

/-! ### Section 3: Concrete Periodic Divergence Witnesses -/

section Witnesses

/-- Smooth $2\pi$-periodic scalar field $x \mapsto \sin(x_0)$ on $\mathbb{R}^3$. -/
def sinFirstField (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sin (x 0)

theorem sinFirstField_def (x : EuclideanSpace ℝ (Fin 3)) :
    sinFirstField x = Real.sin (x 0) := rfl

@[simp, grind =]
theorem sinFirstField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    sinFirstField x = Real.sin (x 0) := rfl

/-- The scalar field `sinFirstField` is coordinate-$(2\pi)$-periodic on $\mathbb{R}^3$. -/
theorem isCoordPeriodic_sinFirst : IsCoordPeriodic (2 * Real.pi) sinFirstField := by
  intro i x
  by_cases hi : i = 0
  · subst hi
    simp only [sinFirstField, PiLp.add_apply, PiLp.single_apply, ite_true]
    exact Real.sin_add_two_pi (x 0)
  · simp [sinFirstField, hi]

/-- The periodic divergence theorem witness: `(x ↦ (sin (x 0), 0, 0))` integrates its divergence
to `0` over `periodicCube 3 (2 * π)`. -/
theorem integral_spatialDiv_periodicCube_witness :
    ∫ x in periodicCube 3 (2 * Real.pi),
      spatialDiv (fun y : EuclideanSpace ℝ (Fin 3) ↦ sinFirstField y •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x = 0 := by
  have hcd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ sinFirstField y •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
      contDiff_const
  have hper : IsCoordPeriodic (2 * Real.pi)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ sinFirstField y •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    isCoordPeriodic_sinFirst.smul (isCoordPeriodic_const _ _)
  exact integral_spatialDiv_periodicCube_eq_zero_of_contDiff (by positivity) hcd hper

/-- Sharpness counterexample: dropping `IsCoordPeriodic` breaks the cube divergence vanishing
theorem, as shown by the radial identity field `id` on `periodicCube 3 1` whose divergence is `3`.
-/
theorem not_integral_spatialDiv_nonperiodic_witness :
    ∫ x in periodicCube 3 (1 : ℝ),
      spatialDiv (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x ≠ 0 := by
  have hid : ∀ x : EuclideanSpace ℝ (Fin 3),
      spatialDiv (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x = 3 := fun x ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_three]
    have hpd : ∀ i : Fin 3,
        partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x = 1 := fun i ↦ by
      change partialDeriv i (fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i y) x = 1
      rw [partialDeriv_clm]
      simp
    rw [hpd 0, hpd 1, hpd 2]; norm_num
  have hint : ∫ x in periodicCube 3 (1 : ℝ),
      spatialDiv (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x = (3 : ℝ) := by
    simp_rw [hid, setIntegral_const, smul_eq_mul, volume_real_periodicCube zero_le_one]
    norm_num
  rw [hint]
  norm_num

end Witnesses

end PDE
