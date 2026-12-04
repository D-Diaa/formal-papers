module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Euclidean Calculus on the Unit Cube

This module develops reusable Euclidean calculus on the unit cube
$\Omega_d = (0, 1)^d \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$, building
on `PaperLib.Analysis.PDE` spatial differential operators (`partialDeriv`, `spatialGrad`,
`spatialDiv`, `gradMatrix`, `symmGrad`, `divMatrix`, `euclideanBox`),
`TauCeti.PDE.directionalConvection`, and `Matrix.frobInner`.

## Main declarations

All declarations below belong to `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin`:

- `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.openUnitCube`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.openUnitCubeOpens`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.closedUnitCube`:
  open and closed unit cubes in `EuclideanSpace ℝ (Fin d)`, bridged to
  `PaperLib.Analysis.PDE.euclideanBox`,
  with openness, compactness, closure, volume, and frontier-null integral equivalence lemmas.
- `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.IsUnitCubePeriodic`:
  unit-cube periodicity predicate along coordinate basis vectors with full closure API under
  algebraic operations, composition, and `PaperLib.Analysis.PDE` differential operators.
- `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.exists_lipschitzWith_of_contDiff_periodic`:
  every $C^1$ unit-cube-periodic function is globally Lipschitz.
- `integral_partialDeriv_unitCube_eq_zero_of_lipschitz`,
  `integral_partialDeriv_unitCube_eq_zero_of_eq_zero_frontier`,
  `integral_spatialDiv_unitCube_eq_zero_of_lipschitz`,
  `integral_spatialDiv_unitCube_eq_zero_of_eq_zero_frontier`:
  Rademacher–Fubini divergence and partial-derivative vanishing theorems on the unit cube for
  Lipschitz periodic or boundary-vanishing fields.
- `integral_spatialDiv_mul_eq_neg_integral_inner_grad`,
  `integral_spatialDiv_mul_eq_neg_integral_inner_grad_of_eq_zero_frontier`,
  `integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq`,
  `integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq_of_eq_zero_frontier`,
  `integral_inner_divMatrix_eq_neg_integral_frobInner`,
  `integral_inner_divMatrix_eq_neg_integral_frobInner_symmGrad`:
  Lipschitz integration-by-parts identities for scalar, quadratic, and matrix-divergence pairings.
- `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.convectiveForm`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.convectiveForm_skew`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.convectiveForm_self`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.outerProd`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.integral_inner_divMatrix_outer_eq`:
  skew-symmetric convective trilinear form and momentum outer-product divergence identity.
- `eq_zero_on_openUnitCube_of_integral_sq_eq_zero`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.abs_integral_mul_sq_le_essSup`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.viscousStress`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.isSymm_viscousStress`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.frobInner_viscousStress_self`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.sq_trace_le_mul_frobInner`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.frobInner_viscousStress_self_nonneg`,
  `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.sum_vecGrad_quadForm_nonneg`:
  continuous $L^2$-to-pointwise vanishing, $L^\infty$–$L^2$ pairing bound, Stokes viscous stress
  coercivity, and positive-semidefinite vector-gradient quadratic forms.
- `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.periodicTrigWitness_spec`,
  `integral_partialDeriv_coordZero_unitCube_eq_one`:
  non-vacuity periodic trigonometric witness and non-periodic sharpness witness on `Fin 2`.

## References

- Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, New York, 2010, `doi:10.1007/978-0-387-70914-7`.
- David Gilbarg and Neil S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 2001, `doi:10.1007/978-3-642-61798-0`.
- Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Texts in Applied Mathematics **15**, Springer, New York, 2007,
  `doi:10.1007/978-0-387-75934-0`.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Unit-Cube Geometry and Measure Properties -/

section UnitCubeGeometry

variable {d : ℕ}

/-- The open unit cube $\Omega_d = (0, 1)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem openUnitCube_def (d : ℕ) :
    openUnitCube d = {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[grind =]
theorem mem_openUnitCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitCube d ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- The closed unit cube $\overline{\Omega}_d = [0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[grind =]
theorem mem_closedUnitCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedUnitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `closedUnitCube d` equals `PaperLib.Analysis.PDE.euclideanBox 0 (WithLp.toLp 2 fun _ ↦ 1)`. -/
theorem closedUnitCube_eq_euclideanBox (d : ℕ) :
    closedUnitCube d =
      PaperLib.Analysis.PDE.euclideanBox (0 : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) := by
  ext x
  simp only [mem_closedUnitCube_iff, PaperLib.Analysis.PDE.mem_euclideanBox_iff, mem_Icc,
    PiLp.zero_apply]

/-- `openUnitCube d` is the interior of `closedUnitCube d`. -/
theorem openUnitCube_eq_interior_closedUnitCube (d : ℕ) :
    openUnitCube d = interior (closedUnitCube d) := by
  rw [closedUnitCube_eq_euclideanBox, PaperLib.Analysis.PDE.interior_euclideanBox]
  ext x
  simp only [mem_openUnitCube_iff, mem_Ioo, Set.mem_ofPred_eq, PiLp.zero_apply]

/-- `openUnitCube d` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  rw [openUnitCube_eq_interior_closedUnitCube]
  exact isOpen_interior

/-- The open unit cube bundled as an element of `TopologicalSpace.Opens`. -/
@[expose]
def openUnitCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨openUnitCube d, isOpen_openUnitCube d⟩

theorem openUnitCubeOpens_def (d : ℕ) :
    openUnitCubeOpens d = ⟨openUnitCube d, isOpen_openUnitCube d⟩ := rfl

@[simp, grind =]
theorem coe_openUnitCubeOpens (d : ℕ) :
    (openUnitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) = openUnitCube d := rfl

/-- `closedUnitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_closedUnitCube (d : ℕ) : IsClosed (closedUnitCube d) := by
  rw [closedUnitCube_eq_euclideanBox]
  exact PaperLib.Analysis.PDE.isClosed_euclideanBox _ _

/-- `closedUnitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  rw [closedUnitCube_eq_euclideanBox]
  exact PaperLib.Analysis.PDE.isCompact_euclideanBox _ _

/-- The closure of `openUnitCube d` is `closedUnitCube d`. -/
theorem closure_openUnitCube (d : ℕ) : closure (openUnitCube d) = closedUnitCube d := by
  rw [openUnitCube_eq_interior_closedUnitCube, closedUnitCube_eq_euclideanBox]
  exact PaperLib.Analysis.PDE.closure_interior_euclideanBox fun _ ↦ by
    simp only [PiLp.zero_apply, zero_lt_one]

/-- `openUnitCube d` is a subset of `closedUnitCube d`. -/
theorem openUnitCube_subset_closedUnitCube (d : ℕ) : openUnitCube d ⊆ closedUnitCube d :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

private lemma openUnitCube_eq_preimage_pi_Ioo (d : ℕ) :
    openUnitCube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
  ext x
  simp only [mem_openUnitCube_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]

private lemma closedUnitCube_eq_preimage_pi_Icc (d : ℕ) :
    closedUnitCube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_closedUnitCube_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]

/-- The Lebesgue measure of `openUnitCube d` is `1`. -/
theorem volume_openUnitCube (d : ℕ) : volume (openUnitCube d) = 1 := by
  rw [openUnitCube_eq_preimage_pi_Ioo,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo]
  simp

/-- The Lebesgue measure of `closedUnitCube d` is `1`. -/
theorem volume_closedUnitCube (d : ℕ) : volume (closedUnitCube d) = 1 := by
  rw [closedUnitCube_eq_preimage_pi_Icc,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp

/-- The frontier of `closedUnitCube d` has Lebesgue measure zero. -/
theorem volume_frontier_closedUnitCube (d : ℕ) : volume (frontier (closedUnitCube d)) = 0 := by
  have hfr : frontier (closedUnitCube d) = closedUnitCube d \ openUnitCube d := by
    rw [frontier, (isClosed_closedUnitCube d).closure_eq, openUnitCube_eq_interior_closedUnitCube]
  rw [hfr, measure_sdiff (openUnitCube_subset_closedUnitCube d)
    (isOpen_openUnitCube d).measurableSet.nullMeasurableSet (by simp [volume_openUnitCube]),
    volume_closedUnitCube, volume_openUnitCube, tsub_self]

/-- The open and closed unit cubes agree up to a Lebesgue-null set. -/
theorem openUnitCube_ae_eq_closedUnitCube (d : ℕ) :
    (openUnitCube d : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedUnitCube d := by
  rw [MeasureTheory.ae_eq_set, Set.sdiff_eq_empty.mpr (openUnitCube_subset_closedUnitCube d),
    measure_empty, measure_sdiff (openUnitCube_subset_closedUnitCube d)
      (isOpen_openUnitCube d).measurableSet.nullMeasurableSet (by simp [volume_openUnitCube]),
    volume_closedUnitCube, volume_openUnitCube, tsub_self]
  exact ⟨rfl, rfl⟩

/-- Set integrals over `openUnitCube d` and `closedUnitCube d` coincide unconditionally. -/
theorem setIntegral_openUnitCube_eq_closedUnitCube {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x in openUnitCube d, f x = ∫ x in closedUnitCube d, f x :=
  setIntegral_congr_set (openUnitCube_ae_eq_closedUnitCube d)

/-- If `x ∈ closedUnitCube d` satisfies `x k = 0`, then both `x` and
`x + EuclideanSpace.single k 1` lie on `frontier (closedUnitCube d)`. -/
private lemma mem_frontier_closedUnitCube_pair {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedUnitCube d) {k : Fin d} (hxk : x k = 0) :
    x ∈ frontier (closedUnitCube d) ∧
      x + EuclideanSpace.single k 1 ∈ frontier (closedUnitCube d) := by
  have hx_fr : x ∈ frontier (closedUnitCube d) := by
    refine ⟨subset_closure hx, ?_⟩
    rw [← openUnitCube_eq_interior_closedUnitCube, mem_openUnitCube_iff]
    intro hopen; linarith [(hopen k).1]
  have hx1_mem : x + EuclideanSpace.single k 1 ∈ closedUnitCube d := by
    intro j
    rw [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp [hxk]
    · simp only [hjk, ↓reduceIte, add_zero]; exact hx j
  have hx1_fr : x + EuclideanSpace.single k 1 ∈ frontier (closedUnitCube d) := by
    refine ⟨subset_closure hx1_mem, ?_⟩
    rw [← openUnitCube_eq_interior_closedUnitCube, mem_openUnitCube_iff]
    intro hopen
    have hlt := (hopen k).2
    simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, ite_true, hxk,
      zero_add] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hx_fr, hx1_fr⟩

end UnitCubeGeometry

/-! ### Unit-Cube Periodicity -/

section UnitCubePeriodicity

variable {d : ℕ}

/-- A function `f : EuclideanSpace ℝ (Fin d) → F` is unit-cube periodic if translating by every
standard basis vector `EuclideanSpace.single k 1` leaves `f` invariant. -/
def IsUnitCubePeriodic {F : Type*} (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), f (x + EuclideanSpace.single k 1) = f x

theorem isUnitCubePeriodic_def {F : Type*} (f : EuclideanSpace ℝ (Fin d) → F) :
    IsUnitCubePeriodic f =
      (∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), f (x + EuclideanSpace.single k 1) = f x) := by
  rfl

@[grind =]
theorem isUnitCubePeriodic_iff {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F} :
    IsUnitCubePeriodic f ↔
      ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), f (x + EuclideanSpace.single k 1) = f x :=
  Iff.rfl

theorem IsUnitCubePeriodic.periodic {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (k : Fin d) :
    Function.Periodic f (EuclideanSpace.single k 1) :=
  hf k

/-- Every constant function is unit-cube periodic. -/
theorem isUnitCubePeriodic_const {F : Type*} (c : F) :
    IsUnitCubePeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ _ ↦ rfl

/-- Unit-cube periodicity is preserved under pointwise addition. -/
theorem IsUnitCubePeriodic.add {F : Type*} [Add F] {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (hg : IsUnitCubePeriodic g) :
    IsUnitCubePeriodic (fun x ↦ f x + g x) := fun k x ↦ by dsimp only; rw [hf k x, hg k x]

/-- Unit-cube periodicity is preserved under pointwise subtraction. -/
theorem IsUnitCubePeriodic.sub {F : Type*} [Sub F] {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (hg : IsUnitCubePeriodic g) :
    IsUnitCubePeriodic (fun x ↦ f x - g x) := fun k x ↦ by dsimp only; rw [hf k x, hg k x]

/-- Unit-cube periodicity is preserved under pointwise negation. -/
theorem IsUnitCubePeriodic.neg {F : Type*} [Neg F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) :
    IsUnitCubePeriodic (fun x ↦ -f x) := fun k x ↦ by dsimp only; rw [hf k x]

/-- Unit-cube periodicity is preserved under pointwise scalar multiplication. -/
theorem IsUnitCubePeriodic.smul {R F : Type*} [SMul R F]
    {a : EuclideanSpace ℝ (Fin d) → R} {f : EuclideanSpace ℝ (Fin d) → F}
    (ha : IsUnitCubePeriodic a) (hf : IsUnitCubePeriodic f) :
    IsUnitCubePeriodic (fun x ↦ a x • f x) := fun k x ↦ by dsimp only; rw [ha k x, hf k x]

/-- Unit-cube periodicity is preserved under pointwise multiplication. -/
theorem IsUnitCubePeriodic.mul {F : Type*} [Mul F] {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (hg : IsUnitCubePeriodic g) :
    IsUnitCubePeriodic (fun x ↦ f x * g x) := fun k x ↦ by dsimp only; rw [hf k x, hg k x]

/-- Unit-cube periodicity is preserved under pointwise division. -/
theorem IsUnitCubePeriodic.div {F : Type*} [Div F] {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (hg : IsUnitCubePeriodic g) :
    IsUnitCubePeriodic (fun x ↦ f x / g x) := fun k x ↦ by dsimp only; rw [hf k x, hg k x]

/-- Unit-cube periodicity is preserved under post-composition. -/
theorem IsUnitCubePeriodic.comp {F G : Type*} {f : EuclideanSpace ℝ (Fin d) → F}
    (g : F → G) (hf : IsUnitCubePeriodic f) :
    IsUnitCubePeriodic (fun x ↦ g (f x)) := fun k x ↦ by dsimp only; rw [hf k x]

/-- Unit-cube periodicity is invariant under integer lattice translations. -/
theorem IsUnitCubePeriodic.add_zsmul {F : Type*} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsUnitCubePeriodic f) (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    f (x + ∑ k : Fin d, (n k : ℝ) • EuclideanSpace.single k 1) = f x := by
  have hstep : ∀ s : Finset (Fin d),
      f (x + ∑ k ∈ s, (n k : ℝ) • EuclideanSpace.single k 1) = f x := by
    intro s
    classical
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ← add_assoc, add_comm x, add_assoc]
      have hper : ∀ y : EuclideanSpace ℝ (Fin d),
          f (y + (n a : ℝ) • EuclideanSpace.single a 1) = f y := fun y ↦ by
        have hz : f (y + n a • EuclideanSpace.single a (1 : ℝ)) = f y :=
          (hf.periodic a).zsmul (n a) y
        simpa only [← Int.cast_smul_eq_zsmul ℝ (n a) (EuclideanSpace.single a (1 : ℝ))] using hz
      rw [add_comm ((n a : ℝ) • EuclideanSpace.single a 1), hper, ih]
  exact hstep Finset.univ

private lemma exists_mem_closedUnitCube_add_int (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ closedUnitCube d, ∃ n : Fin d → ℤ,
      x = y + ∑ k : Fin d, (n k : ℝ) • EuclideanSpace.single k 1 := by
  let n : Fin d → ℤ := fun k ↦ ⌊x k⌋
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ Int.fract (x k)
  refine ⟨y, fun k ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, n, ?_⟩
  ext i
  rw [PiLp.add_apply]
  have hsum : (∑ k : Fin d, (n k : ℝ) • EuclideanSpace.single k (1 : ℝ)) i = (n i : ℝ) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  change x i = Int.fract (x i) + (⌊x i⌋ : ℝ)
  linarith [Int.floor_add_fract (x i)]

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.partialDeriv`. -/
theorem IsUnitCubePeriodic.partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsUnitCubePeriodic f) (j : Fin d) :
    IsUnitCubePeriodic (PaperLib.Analysis.PDE.partialDeriv j f) := fun k x ↦ by
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    (hf.periodic k).fderiv x]

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.spatialGrad`. -/
theorem IsUnitCubePeriodic.spatialGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsUnitCubePeriodic f) : IsUnitCubePeriodic (PaperLib.Analysis.PDE.spatialGrad f) :=
      fun k x ↦ by
  ext j
  rw [PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.spatialGrad_apply]
  exact hf.partialDeriv j k x

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.spatialDiv`. -/
theorem IsUnitCubePeriodic.spatialDiv
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : IsUnitCubePeriodic u) :
    IsUnitCubePeriodic (PaperLib.Analysis.PDE.spatialDiv u) := fun k x ↦ by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, PaperLib.Analysis.PDE.spatialDiv_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    (hu.comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)).partialDeriv i k x

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.gradMatrix`. -/
theorem IsUnitCubePeriodic.gradMatrix
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : IsUnitCubePeriodic u) :
    IsUnitCubePeriodic (PaperLib.Analysis.PDE.gradMatrix u) := fun k x ↦ by
  ext i j
  rw [PaperLib.Analysis.PDE.gradMatrix_apply, PaperLib.Analysis.PDE.gradMatrix_apply]
  exact (hu.comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)).partialDeriv j k x

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.symmGrad`. -/
theorem IsUnitCubePeriodic.symmGrad
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : IsUnitCubePeriodic u) :
    IsUnitCubePeriodic (PaperLib.Analysis.PDE.symmGrad u) := fun k x ↦ by
  ext i j
  rw [PaperLib.Analysis.PDE.symmGrad_apply, PaperLib.Analysis.PDE.symmGrad_apply,
    (hu.comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)).partialDeriv j k x,
    (hu.comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)).partialDeriv i k x]

/-- Unit-cube periodicity is preserved by `PaperLib.Analysis.PDE.divMatrix`. -/
theorem IsUnitCubePeriodic.divMatrix
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hσ : IsUnitCubePeriodic σ) :
    IsUnitCubePeriodic (PaperLib.Analysis.PDE.divMatrix σ) := fun k x ↦ by
  ext i
  rw [PaperLib.Analysis.PDE.divMatrix_apply, PaperLib.Analysis.PDE.divMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (hσ.comp (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j)).partialDeriv j k x

/-- Every globally $C^1$ unit-cube-periodic function is globally Lipschitz. -/
theorem exists_lipschitzWith_of_contDiff_periodic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ 1 f) (hper : IsUnitCubePeriodic f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨C, hC⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦ ?_⟩
  obtain ⟨y, hy, n, rfl⟩ := exists_mem_closedUnitCube_add_int x
  have hper_fderiv : IsUnitCubePeriodic (fderiv ℝ f) := fun k z ↦ (hper.periodic k).fderiv z
  rw [hper_fderiv.add_zsmul n y]
  exact (hC y hy).trans (Real.le_coe_toNNReal C)

end UnitCubePeriodicity

/-! ### Unit-Cube Lipschitz Divergence and Integration-by-Parts Theorems -/

section UnitCubeIntegrationByParts

variable {d : ℕ}

private lemma lipschitzWith_coord {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : LipschitzWith L u) (i : Fin d) : LipschitzWith L (fun x ↦ u x i) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    calc dist (u a i) (u b i) = ‖(u a - u b) i‖ := by
          rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖u a - u b‖ := PiLp.norm_apply_le (u a - u b) i
      _ = dist (u a) (u b) := (dist_eq_norm _ _).symm
      _ ≤ (L : ℝ) * dist a b := hu.dist_le_mul a b

private lemma integrableOn_partialDeriv_of_lipschitz {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (k : Fin d) :
    IntegrableOn (PaperLib.Analysis.PDE.partialDeriv k f) (openUnitCube d) volume := by
  have hae_diff : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := hf.ae_differentiableAt
  have hmem : MemLp (fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single k 1)) ⊤ volume :=
    hf.memLp_lineDeriv (EuclideanSpace.single k 1)
  have hae_eq : PaperLib.Analysis.PDE.partialDeriv k f =ᵐ[volume.restrict (openUnitCube d)]
      fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single k 1) := by
    filter_upwards [ae_restrict_of_ae hae_diff] with x hx
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, hx.lineDeriv_eq_fderiv]
  have : Fact (volume (openUnitCube d) < ⊤) := ⟨by simp [volume_openUnitCube]⟩
  exact ((hmem.restrict (openUnitCube d)).integrable le_top).congr hae_eq.symm

private lemma integrableOn_partialDeriv_mul_of_lipschitz {L₁ L₂ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g)
    (k : Fin d) :
    IntegrableOn (fun x ↦ PaperLib.Analysis.PDE.partialDeriv k f x * g x)
      (openUnitCube d) volume := by
  obtain ⟨Mg, hMg⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hdf := integrableOn_partialDeriv_of_lipschitz hf k
  refine Integrable.mono' (hdf.norm.const_mul Mg)
    (hdf.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube d).measurableSet] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hMg x (openUnitCube_subset_closedUnitCube d hx)) (norm_nonneg _)

private lemma integral_partialDeriv_unitCube_eq_zero_of_face_eq {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (k : Fin d)
    (hface : ∀ x ∈ closedUnitCube d, x k = 0 → f (x + EuclideanSpace.single k 1) = f x) :
    IntegrableOn (PaperLib.Analysis.PDE.partialDeriv k f) (openUnitCube d) volume ∧
      ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv k f x = 0 := by
  refine ⟨integrableOn_partialDeriv_of_lipschitz hf k, ?_⟩
  cases d with
  | zero => exact k.elim0
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let eS : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    have heL_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have heS_vol : MeasurePreserving eS volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    have he_vol : MeasurePreserving (eS ∘ eL) volume volume := heS_vol.comp heL_vol
    have he_emb : MeasurableEmbedding (eS ∘ eL) :=
      eS.measurableEmbedding.comp eL.toHomeomorph.measurableEmbedding
    let Qn : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1
    let P : Set (ℝ × (Fin n → ℝ)) := Set.Ioo (0 : ℝ) 1 ×ˢ Qn
    have hpre : (eS ∘ eL) ⁻¹' P = openUnitCube (n + 1) := by
      ext x
      simp only [mem_preimage, Function.comp_apply, P, Qn, mem_prod, Set.mem_pi, mem_univ,
        forall_true_left, mem_openUnitCube_iff, eS, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨hk, hrest⟩ i
        by_cases hik : i = k
        · subst hik; exact hk
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact hrest j
      · intro hx; exact ⟨hx k, fun j ↦ hx (k.succAbove j)⟩
    let Φ : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦ eL.symm (eS.symm p)
    have hΦ_comp : ∀ x, Φ (eS (eL x)) = x := fun x ↦ by simp [Φ]
    have hset_eq : ∫ x in openUnitCube (n + 1), PaperLib.Analysis.PDE.partialDeriv k f x =
        ∫ p in P, PaperLib.Analysis.PDE.partialDeriv k f (Φ p) := by
      rw [← hpre, ← he_vol.setIntegral_preimage_emb he_emb]
      refine setIntegral_congr_fun (by rw [hpre]; exact (isOpen_openUnitCube _).measurableSet)
        fun x _ ↦ ?_
      change PaperLib.Analysis.PDE.partialDeriv k f x =
        PaperLib.Analysis.PDE.partialDeriv k f (Φ (eS (eL x)))
      rw [hΦ_comp]
    rw [hset_eq]
    have hP_int : IntegrableOn (fun p ↦ PaperLib.Analysis.PDE.partialDeriv k f (Φ p)) P volume := by
      rw [← he_vol.integrableOn_comp_preimage he_emb, hpre]
      exact (integrableOn_partialDeriv_of_lipschitz hf k).congr_fun
        (fun x _ ↦ by change _ =
          PaperLib.Analysis.PDE.partialDeriv k f (Φ (eS (eL x))); rw [hΦ_comp])
        (isOpen_openUnitCube _).measurableSet
    have hQn_meas : MeasurableSet Qn := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hprod_eq : (volume : Measure (ℝ × (Fin n → ℝ))).restrict P =
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict Qn) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod_eq, integral_prod_symm _ (by rwa [← hprod_eq])]
    have hae_diff_P : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict Qn)),
        DifferentiableAt ℝ f (Φ p) := by
      rw [← hprod_eq]
      have hvol_symm : MeasurePreserving Φ volume volume :=
        (PiLp.volume_preserving_toLp (Fin (n + 1))).comp heS_vol.symm
      exact ae_restrict_of_ae (hvol_symm.quasiMeasurePreserving.ae hf.ae_differentiableAt)
    have hae_swap : ∀ᵐ q ∂((volume.restrict Qn).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))),
        DifferentiableAt ℝ f (Φ q.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_diff_P
    have hae_slice : ∀ᵐ y ∂(volume.restrict Qn),
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), DifferentiableAt ℝ f (Φ (t, y)) :=
      Measure.ae_ae_of_ae_prod hae_swap
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem hQn_meas, hae_slice] with y hy ht_diff
    have hΦ_line : ∀ t : ℝ, Φ (t, y) = Φ (0, y) + t • EuclideanSpace.single k 1 := fun t ↦ by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
      change k.insertNth (α := fun _ ↦ ℝ) t y i =
        k.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (if i = k then 1 else 0)
      by_cases hik : i = k
      · subst hik; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [Fin.insertNth_apply_succAbove, hik]
    have hslice_lip : LipschitzWith L (fun t : ℝ ↦ f (Φ (t, y))) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      have hdist : dist (Φ (t₁, y)) (Φ (t₂, y)) = dist t₁ t₂ := by
        rw [dist_eq_norm, hΦ_line t₁, hΦ_line t₂, add_sub_add_left_eq_sub, ← sub_smul,
          norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
          Real.dist_eq]
      rw [← hdist]
      exact hf.dist_le_mul _ _
    have hslice_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ f (Φ (t, y))) 0 1 :=
      hslice_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        PaperLib.Analysis.PDE.partialDeriv k f (Φ (t, y)) = deriv (fun s : ℝ ↦ f (Φ (s, y))) t := by
      filter_upwards [ht_diff] with t ht
      have hline : HasDerivAt (fun s : ℝ ↦ Φ (s, y)) (EuclideanSpace.single k (1 : ℝ)) t := by
        have h0 : (fun s : ℝ ↦ Φ (s, y)) =
            fun s : ℝ ↦ Φ (0, y) + s • EuclideanSpace.single k (1 : ℝ) := funext hΦ_line
        rw [h0]
        have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single k (1 : ℝ))
            ((1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) t :=
          (hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))
        simpa only [one_smul] using
          HasDerivAt.const_add (Φ (0, y)) h1
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, ← Function.comp_def f (fun s : ℝ ↦ Φ (s, y)),
        (ht.hasFDerivAt.comp_hasDerivAt t hline).deriv]
    rw [integral_congr_ae hderiv_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), hslice_ac.integral_deriv_eq_sub]
    have h0_mem : Φ (0, y) ∈ closedUnitCube (n + 1) := by
      intro i
      change k.insertNth (α := fun _ ↦ ℝ) 0 y i ∈ Set.Icc (0 : ℝ) 1
      by_cases hik : i = k
      · subst hik; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        rw [Fin.insertNth_apply_succAbove]
        have hj := hy j (mem_univ j)
        exact ⟨hj.1.le, hj.2.le⟩
    have h0_k : Φ (0, y) k = 0 := by
      change k.insertNth (α := fun _ ↦ ℝ) 0 y k = 0
      exact @Fin.insertNth_apply_same _ (fun _ ↦ ℝ) k 0 y
    rw [hΦ_line 1, one_smul, hface (Φ (0, y)) h0_mem h0_k, sub_self]
    rfl

/-- **Unit-cube Lipschitz partial-derivative vanishing (periodic case).**
If `f : EuclideanSpace ℝ (Fin d) → ℝ` is globally Lipschitz and `IsUnitCubePeriodic f`, then
`PaperLib.Analysis.PDE.partialDeriv k f` is integrable on `openUnitCube d` and integrates to `0`. -/
theorem integral_partialDeriv_unitCube_eq_zero_of_lipschitz {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (hper : IsUnitCubePeriodic f)
    (k : Fin d) :
    IntegrableOn (PaperLib.Analysis.PDE.partialDeriv k f) (openUnitCube d) volume ∧
      ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv k f x = 0 :=
  integral_partialDeriv_unitCube_eq_zero_of_face_eq hf k fun x _ _ ↦ hper k x

/-- **Unit-cube Lipschitz partial-derivative vanishing (boundary-vanishing case).**
If `f : EuclideanSpace ℝ (Fin d) → ℝ` is globally Lipschitz and vanishes on
`frontier (closedUnitCube d)`, then `PaperLib.Analysis.PDE.partialDeriv k f` is integrable on
`openUnitCube d` and integrates to `0`. -/
theorem integral_partialDeriv_unitCube_eq_zero_of_eq_zero_frontier {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f)
    (hbdy : ∀ x ∈ frontier (closedUnitCube d), f x = 0) (k : Fin d) :
    IntegrableOn (PaperLib.Analysis.PDE.partialDeriv k f) (openUnitCube d) volume ∧
      ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv k f x = 0 :=
  integral_partialDeriv_unitCube_eq_zero_of_face_eq hf k fun x hx hxk ↦ by
    obtain ⟨hx_fr, hx1_fr⟩ := mem_frontier_closedUnitCube_pair hx hxk
    rw [hbdy _ hx1_fr, hbdy _ hx_fr]

/-- **Unit-cube Lipschitz divergence theorem (periodic case).**
If `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is globally Lipschitz and
`IsUnitCubePeriodic u`, then `∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x = 0`. -/
theorem integral_spatialDiv_unitCube_eq_zero_of_lipschitz {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : LipschitzWith L u) (hper : IsUnitCubePeriodic u) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x = 0 := by
  have hcomp : ∀ i : Fin d,
      IntegrableOn (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i)) (openUnitCube d) volume ∧
        ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i) x = 0 := fun i ↦
    integral_partialDeriv_unitCube_eq_zero_of_lipschitz (lipschitzWith_coord hu i)
      (hper.comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)) i
  simp_rw [PaperLib.Analysis.PDE.spatialDiv_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hcomp i).1]
  exact Finset.sum_eq_zero fun i _ ↦ (hcomp i).2

/-- **Unit-cube Lipschitz divergence theorem (boundary-vanishing case).**
If `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is globally Lipschitz and vanishes on
`frontier (closedUnitCube d)`, then `∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x =
  0`. -/
theorem integral_spatialDiv_unitCube_eq_zero_of_eq_zero_frontier {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : LipschitzWith L u) (hbdy : ∀ x ∈ frontier (closedUnitCube d), u x = 0) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x = 0 := by
  have hcomp : ∀ i : Fin d,
      IntegrableOn (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i)) (openUnitCube d) volume ∧
        ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i) x = 0 := fun i ↦
    integral_partialDeriv_unitCube_eq_zero_of_eq_zero_frontier (lipschitzWith_coord hu i)
      (fun x hx ↦ by simp [hbdy x hx]) i
  simp_rw [PaperLib.Analysis.PDE.spatialDiv_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hcomp i).1]
  exact Finset.sum_eq_zero fun i _ ↦ (hcomp i).2

private lemma exists_lipschitzWith_mul_on_unitCube {L₁ L₂ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ f x * g x) (closedUnitCube d) := by
  obtain ⟨Mf, hMf⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨L₁ * Mg.toNNReal + Mf.toNNReal * L₂,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [hsplit]
  have h1 : |(f x - f y) * g x| ≤ (L₁ : ℝ) * (Mg.toNNReal : ℝ) * dist x y := by
    rw [abs_mul, ← Real.dist_eq]
    have hMg_x : |g x| ≤ (Mg.toNNReal : ℝ) := by
      have hnorm : |g x| ≤ Mg := by simpa only [Real.norm_eq_abs] using hMg x hx
      exact hnorm.trans (Real.le_coe_toNNReal Mg)
    calc dist (f x) (f y) * |g x|
        ≤ ((L₁ : ℝ) * dist x y) * (Mg.toNNReal : ℝ) :=
          mul_le_mul (hf.dist_le_mul x y) hMg_x (abs_nonneg _) (by positivity)
      _ = (L₁ : ℝ) * (Mg.toNNReal : ℝ) * dist x y := by ring
  have h2 : |f y * (g x - g y)| ≤ (Mf.toNNReal : ℝ) * (L₂ : ℝ) * dist x y := by
    rw [abs_mul, ← Real.dist_eq]
    have hMf_y : |f y| ≤ (Mf.toNNReal : ℝ) := by
      have hnorm : |f y| ≤ Mf := by simpa only [Real.norm_eq_abs] using hMf y hy
      exact hnorm.trans (Real.le_coe_toNNReal Mf)
    calc |f y| * dist (g x) (g y)
        ≤ (Mf.toNNReal : ℝ) * ((L₂ : ℝ) * dist x y) :=
          mul_le_mul hMf_y (hg.dist_le_mul x y) dist_nonneg (by positivity)
      _ = (Mf.toNNReal : ℝ) * (L₂ : ℝ) * dist x y := by ring
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ ≤ (L₁ : ℝ) * (Mg.toNNReal : ℝ) * dist x y + (Mf.toNNReal : ℝ) * (L₂ : ℝ) * dist x y :=
        add_le_add h1 h2
    _ = ((L₁ * Mg.toNNReal + Mf.toNNReal * L₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma integral_partialDeriv_mul_eq_neg_of_face_eq {L₁ L₂ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g)
    (k : Fin d)
    (hface : ∀ x ∈ closedUnitCube d, x k = 0 →
      f (x + EuclideanSpace.single k 1) * g (x + EuclideanSpace.single k 1) = f x * g x) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv k f x * g x =
      -∫ x in openUnitCube d, f x * PaperLib.Analysis.PDE.partialDeriv k g x := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_mul_on_unitCube hf hg
  obtain ⟨h, hh_lip, hh_eq⟩ := hL.extend_real
  have hface_h : ∀ x ∈ closedUnitCube d, x k = 0 →
      h (x + EuclideanSpace.single k 1) = h x := fun x hx hxk ↦ by
    have hx1 : x + EuclideanSpace.single k 1 ∈ closedUnitCube d := by
      intro i
      rw [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
      by_cases hik : i = k
      · subst hik; simp [hxk]
      · simp only [hik, ↓reduceIte, add_zero]; exact hx i
    rw [← hh_eq hx1, ← hh_eq hx]
    exact hface x hx hxk
  have hzero := (integral_partialDeriv_unitCube_eq_zero_of_face_eq hh_lip k hface_h).2
  have hderiv_ae : PaperLib.Analysis.PDE.partialDeriv k h =ᵐ[volume.restrict (openUnitCube d)]
      fun x ↦ PaperLib.Analysis.PDE.partialDeriv k f x * g x +
        f x * PaperLib.Analysis.PDE.partialDeriv k g x := by
    filter_upwards [ae_restrict_mem (isOpen_openUnitCube d).measurableSet,
      ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_of_ae hg.ae_differentiableAt] with x hx hfx hgx
    have hnhds : h =ᶠ[𝓝 x] fun y ↦ f y * g y :=
      Filter.eventually_of_mem ((isOpen_openUnitCube d).mem_nhds hx) fun y hy ↦
        (hh_eq (openUnitCube_subset_closedUnitCube d hy)).symm
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds k hnhds,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul k hfx hgx]
  have hint_fg := integrableOn_partialDeriv_mul_of_lipschitz hf hg k
  have hint_gf : IntegrableOn (fun x ↦ f x * PaperLib.Analysis.PDE.partialDeriv k g x)
      (openUnitCube d) volume := by
    simpa only [IntegrableOn, mul_comm] using integrableOn_partialDeriv_mul_of_lipschitz hg hf k
  rw [integral_congr_ae hderiv_ae, integral_add hint_fg hint_gf] at hzero
  linarith

private lemma integral_spatialDiv_mul_eq_neg_of_face_eq {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hq : LipschitzWith L₂ q)
    (hface : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ closedUnitCube d → x i = 0 →
      u (x + EuclideanSpace.single i 1) i * q (x + EuclideanSpace.single i 1) = u x i * q x) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * q x =
      -∫ x in openUnitCube d, ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ := by
  have hlhs_eq : (fun x ↦ PaperLib.Analysis.PDE.spatialDiv u x * q x) =
      fun x ↦ ∑ i : Fin d, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i) x * q x := by
    funext x; rw [PaperLib.Analysis.PDE.spatialDiv_apply, Finset.sum_mul]
  have hrhs_eq : (fun x ↦ ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d, u x i * PaperLib.Analysis.PDE.partialDeriv i q x := by
    funext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PaperLib.Analysis.PDE.spatialGrad_apply, real_inner_eq_re_inner,
      RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]
    rfl
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrableOn_partialDeriv_mul_of_lipschitz (lipschitzWith_coord hu i) hq i,
    integral_finsetSum Finset.univ fun i _ ↦ by
      simpa only [IntegrableOn, mul_comm] using
        integrableOn_partialDeriv_mul_of_lipschitz hq (lipschitzWith_coord hu i) i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_partialDeriv_mul_eq_neg_of_face_eq (lipschitzWith_coord hu i) hq i (hface i)

/-- **Unit-cube divergence–gradient integration by parts (periodic case).**
For globally Lipschitz unit-cube-periodic `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
and `q : EuclideanSpace ℝ (Fin d) → ℝ`,
`∫ x in openUnitCube d, spatialDiv u x * q x = - ∫ x in openUnitCube d, ⟪u x, spatialGrad q x⟫`. -/
theorem integral_spatialDiv_mul_eq_neg_integral_inner_grad {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hq : LipschitzWith L₂ q)
    (hu_per : IsUnitCubePeriodic u) (hq_per : IsUnitCubePeriodic q) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * q x =
      -∫ x in openUnitCube d, ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ :=
  integral_spatialDiv_mul_eq_neg_of_face_eq hu hq fun i x _ _ ↦ by rw [hu_per i x, hq_per i x]

/-- **Unit-cube divergence–gradient integration by parts (Dirichlet boundary-vanishing case).**
For globally Lipschitz `u` vanishing on `frontier (closedUnitCube d)` and globally Lipschitz `q`,
`∫ x in openUnitCube d, spatialDiv u x * q x = - ∫ x in openUnitCube d, ⟪u x, spatialGrad q x⟫`. -/
theorem integral_spatialDiv_mul_eq_neg_integral_inner_grad_of_eq_zero_frontier {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hq : LipschitzWith L₂ q)
    (hbdy : ∀ x ∈ frontier (closedUnitCube d), u x = 0) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * q x =
      -∫ x in openUnitCube d, ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ :=
  integral_spatialDiv_mul_eq_neg_of_face_eq hu hq fun i x hx hxi ↦ by
    obtain ⟨hx_fr, hx1_fr⟩ := mem_frontier_closedUnitCube_pair hx hxi
    simp [hbdy _ hx1_fr, hbdy _ hx_fr]

private lemma integral_mul_inner_grad_eq_neg_half_of_face_eq {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hz : LipschitzWith L₂ z)
    (hface : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ closedUnitCube d → x i = 0 →
      u (x + EuclideanSpace.single i 1) i * (z (x + EuclideanSpace.single i 1)) ^ 2 =
        u x i * (z x) ^ 2) :
    ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2 := by
  obtain ⟨Lz2, hLz2⟩ := exists_lipschitzWith_mul_on_unitCube hz hz
  obtain ⟨q, hq_lip, hq_eq⟩ := hLz2.extend_real
  have hq_sq : ∀ x ∈ closedUnitCube d, q x = (z x) ^ 2 := fun x hx ↦ by
    rw [← hq_eq hx, sq]
  have hface_q : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ closedUnitCube d → x i = 0 →
      u (x + EuclideanSpace.single i 1) i * q (x + EuclideanSpace.single i 1) = u x i * q x := by
    intro i x hx hxi
    have hx1 : x + EuclideanSpace.single i 1 ∈ closedUnitCube d := by
      intro j
      rw [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp only [hji, ↓reduceIte, add_zero]; exact hx j
    rw [hq_sq _ hx1, hq_sq _ hx]
    exact hface i x hx hxi
  have hibp := integral_spatialDiv_mul_eq_neg_of_face_eq hu hq_lip hface_q
  have hlhs_congr : ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * q x =
      ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2 :=
    setIntegral_congr_fun (isOpen_openUnitCube d).measurableSet fun x hx ↦ by
      rw [hq_sq x (openUnitCube_subset_closedUnitCube d hx)]
  have hrhs_congr : ∫ x in openUnitCube d, ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ =
      2 * ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_openUnitCube d).measurableSet,
      ae_restrict_of_ae hz.ae_differentiableAt] with x hx hzx
    have hnhds : q =ᶠ[𝓝 x] fun y ↦ z y * z y :=
      Filter.eventually_of_mem ((isOpen_openUnitCube d).mem_nhds hx) fun y hy ↦ by
        rw [hq_sq y (openUnitCube_subset_closedUnitCube d hy), sq]
    have hgrad_q : PaperLib.Analysis.PDE.spatialGrad q x =
      (2 * z x) • PaperLib.Analysis.PDE.spatialGrad z x := by
      ext i
      rw [PaperLib.Analysis.PDE.spatialGrad_apply, PiLp.smul_apply,
        PaperLib.Analysis.PDE.spatialGrad_apply,
        smul_eq_mul, PaperLib.Analysis.PDE.partialDeriv_congr_nhds i hnhds,
        PaperLib.Analysis.PDE.partialDeriv_fun_mul i hzx hzx]
      ring
    rw [hgrad_q, real_inner_smul_right]
    ring
  rw [hlhs_congr, hrhs_congr] at hibp
  linarith

/-- **Quadratic advection identity on the unit cube (periodic case).**
For globally Lipschitz unit-cube-periodic `u` and `z`,
`∫ x in openUnitCube d, z x * ⟪u x, spatialGrad z x⟫ = -(1 / 2) * ∫ div u * z^2`. -/
theorem integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hz : LipschitzWith L₂ z)
    (hu_per : IsUnitCubePeriodic u) (hz_per : IsUnitCubePeriodic z) :
    ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2 :=
  integral_mul_inner_grad_eq_neg_half_of_face_eq hu hz fun i x _ _ ↦ by
    rw [hu_per i x, hz_per i x]

/-- **Quadratic advection identity on the unit cube (Dirichlet boundary-vanishing case).**
For globally Lipschitz `u` vanishing on `frontier (closedUnitCube d)` and globally Lipschitz `z`,
`∫ x in openUnitCube d, z x * ⟪u x, spatialGrad z x⟫ = -(1 / 2) * ∫ div u * z^2`. -/
theorem integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq_of_eq_zero_frontier
    {L₁ L₂ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzWith L₁ u) (hz : LipschitzWith L₂ z)
    (hbdy : ∀ x ∈ frontier (closedUnitCube d), u x = 0) :
    ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2 :=
  integral_mul_inner_grad_eq_neg_half_of_face_eq hu hz fun i x hx hxi ↦ by
    obtain ⟨hx_fr, hx1_fr⟩ := mem_frontier_closedUnitCube_pair hx hxi
    simp [hbdy _ hx1_fr, hbdy _ hx_fr]

/-- **Matrix-divergence integration by parts on the unit cube (periodic case).**
For a matrix field `σ` with entrywise globally Lipschitz periodic entries and a globally Lipschitz
periodic vector field `v`,
`∫ x in openUnitCube d, ⟪divMatrix σ x, v x⟫ = - ∫ frobInner (σ x) (gradMatrix v x)`. -/
theorem integral_inner_divMatrix_eq_neg_integral_frobInner {L₁ L₂ : ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i j, LipschitzWith L₁ (fun x ↦ σ x i j))
    (hv : LipschitzWith L₂ v)
    (hσ_per : IsUnitCubePeriodic σ) (hv_per : IsUnitCubePeriodic v) :
    ∫ x in openUnitCube d, ⟪PaperLib.Analysis.PDE.divMatrix σ x, v x⟫_ℝ =
      -∫ x in openUnitCube d, Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x) := by
  have hlhs_eq : (fun x ↦ ⟪PaperLib.Analysis.PDE.divMatrix σ x, v x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ σ y i j) x * v x i := by
    funext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v x i * PaperLib.Analysis.PDE.divMatrix σ x i = _
    rw [PaperLib.Analysis.PDE.divMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrhs_eq : (fun x ↦ Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        σ x i j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ v y i) x := by
    funext x
    rw [Matrix.frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PaperLib.Analysis.PDE.gradMatrix_apply]
  have hint_lhs : ∀ i j : Fin d,
      IntegrableOn (fun x ↦ PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ σ y i j) x * v x i)
        (openUnitCube d) volume := fun i j ↦
    integrableOn_partialDeriv_mul_of_lipschitz (hσ i j) (lipschitzWith_coord hv i) j
  have hint_rhs : ∀ i j : Fin d,
      IntegrableOn (fun x ↦ σ x i j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ v y i) x)
        (openUnitCube d) volume := fun i j ↦ by
    simpa only [IntegrableOn, mul_comm] using
      integrableOn_partialDeriv_mul_of_lipschitz (lipschitzWith_coord hv i) (hσ i j) j
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_lhs i j,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_rhs i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_lhs i j,
    integral_finsetSum Finset.univ fun j _ ↦ hint_rhs i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_partialDeriv_mul_eq_neg_of_face_eq (hσ i j) (lipschitzWith_coord hv i) j
      fun x _ _ ↦ by rw [hσ_per j x, hv_per j x]

/-- **Symmetric matrix-divergence integration by parts on the unit cube (periodic case).**
When `σ x` is symmetric for every `x`, pairing `divMatrix σ` with `v` reduces to pairing `σ` with
the symmetric gradient `symmGrad v`. -/
theorem integral_inner_divMatrix_eq_neg_integral_frobInner_symmGrad {L₁ L₂ : ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i j, LipschitzWith L₁ (fun x ↦ σ x i j))
    (hv : LipschitzWith L₂ v)
    (hσ_per : IsUnitCubePeriodic σ) (hv_per : IsUnitCubePeriodic v)
    (hsymm : ∀ x, (σ x).IsSymm) :
    ∫ x in openUnitCube d, ⟪PaperLib.Analysis.PDE.divMatrix σ x, v x⟫_ℝ =
      -∫ x in openUnitCube d, Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.symmGrad v x) := by
  rw [integral_inner_divMatrix_eq_neg_integral_frobInner hσ hv hσ_per hv_per]
  congr 1
  refine setIntegral_congr_fun (isOpen_openUnitCube d).measurableSet fun x _ ↦ ?_
  have htr : Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x)ᵀ =
      Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x) := by
    calc Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x)ᵀ
        = Matrix.frobInner (σ x)ᵀ (PaperLib.Analysis.PDE.gradMatrix v x)ᵀ := by rw [(hsymm x).eq]
      _ = Matrix.frobInner (σ x) (PaperLib.Analysis.PDE.gradMatrix v x) :=
        Matrix.frobInner_transpose _ _
  rw [PaperLib.Analysis.PDE.symmGrad_def, Matrix.infinitesimalStrain_def,
    Matrix.frobInner_smul_right,
    Matrix.frobInner_add_right, htr]
  ring

end UnitCubeIntegrationByParts

/-! ### Skew-Symmetric Convective Trilinear Form and Momentum Identity -/

section ConvectiveForm

variable {d : ℕ}

/-- Skew-symmetric convective trilinear form on the unit cube:
$c(w; u, v) = \frac{1}{2} \int_{\Omega_d} \langle (w \cdot \nabla) u, v \rangle
- \frac{1}{2} \int_{\Omega_d} \langle (w \cdot \nabla) v, u \rangle$. -/
def convectiveForm (d : ℕ) (w u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 / 2 : ℝ) * ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ) -
    ((1 / 2 : ℝ) * ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ)

theorem convectiveForm_def (d : ℕ)
    (w u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    convectiveForm d w u v =
      ((1 / 2 : ℝ) * ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ) -
        ((1 / 2 : ℝ) * ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w v x,
          u x⟫_ℝ) := by
  rfl

/-- Skew-symmetry of `convectiveForm` in its last two arguments. -/
theorem convectiveForm_skew (w u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    convectiveForm d w u v = -convectiveForm d w v u := by
  rw [convectiveForm_def, convectiveForm_def]; ring

/-- Diagonal vanishing of `convectiveForm`: $c(w; u, u) = 0$. -/
@[simp, grind =]
theorem convectiveForm_self (w u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    convectiveForm d w u u = 0 := by
  rw [convectiveForm_def, sub_self]

/-- Outer product matrix `(outerProd a b) i j = a i * b j` of two Euclidean vectors. -/
def outerProd (a b : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ a i * b j

theorem outerProd_def (a b : EuclideanSpace ℝ (Fin d)) :
    outerProd a b = Matrix.of fun i j ↦ a i * b j := by rfl

@[grind =]
theorem outerProd_apply (a b : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd a b i j = a i * b j := by rfl

private lemma inner_directionalConvection_eq_sum
    {w u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d,
        w x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y i) x * v x i := by
  have hdecomp : w x = ∑ j : Fin d, w x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change (w x).ofLp k = ((∑ j : Fin d, w x j • EuclideanSpace.single j (1 : ℝ)).ofLp) k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hconv : TauCeti.PDE.directionalConvection w u x =
      ∑ j : Fin d, w x j • PaperLib.Analysis.PDE.partialDeriv j u x := by
    rw [TauCeti.PDE.directionalConvection_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [hconv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v x i * (∑ j : Fin d, w x j • PaperLib.Analysis.PDE.partialDeriv j u x) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, ← PaperLib.Analysis.PDE.partialDeriv_proj j i hu]
  ring

/-- **Momentum outer-product divergence identity on the unit cube.**
For $C^1$ unit-cube-periodic density `ϱ` and velocity/test fields `u, v`,
$\int_{\Omega_d} \langle \mathrm{div}(\varrho\, u \otimes u), v \rangle =
\frac{1}{2} \int_{\Omega_d} \mathrm{div}(\varrho u) \langle u, v \rangle
+ c(\varrho u; u, v)$. -/
theorem integral_inner_divMatrix_outer_eq
    {ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hϱ : ContDiff ℝ 1 ϱ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hϱ_per : IsUnitCubePeriodic ϱ) (hu_per : IsUnitCubePeriodic u)
    (hv_per : IsUnitCubePeriodic v) :
    ∫ x in openUnitCube d,
        ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
      ((1 / 2 : ℝ) *
          ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ϱ y • u y) x * ⟪u x,
            v x⟫_ℝ) +
        convectiveForm d (fun y ↦ ϱ y • u y) u v := by
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ϱ y • u y
  have hw_cd : ContDiff ℝ 1 w := hϱ.smul hu
  have hw_per : IsUnitCubePeriodic w := hϱ_per.smul hu_per
  obtain ⟨Lw, hLw⟩ := exists_lipschitzWith_of_contDiff_periodic hw_cd hw_per
  have hq_cd : ContDiff ℝ 1 (fun y ↦ ⟪u y, v y⟫_ℝ) := hu.inner (𝕜 := ℝ) hv
  have hq_per : IsUnitCubePeriodic (fun y ↦ ⟪u y, v y⟫_ℝ) := fun k x ↦ by
    dsimp only; rw [hu_per k x, hv_per k x]
  obtain ⟨Lq, hLq⟩ := exists_lipschitzWith_of_contDiff_periodic hq_cd hq_per
  have hpt_div : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
        PaperLib.Analysis.PDE.spatialDiv w x * ⟪u x, v x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ := by
    intro x
    have hwx : DifferentiableAt ℝ w x := hw_cd.differentiable one_ne_zero x
    have hux : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
    rw [inner_directionalConvection_eq_sum hux, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PaperLib.Analysis.PDE.divMatrix_apply, PaperLib.Analysis.PDE.spatialDiv_apply,
      real_inner_eq_re_inner, RCLike.inner_apply (𝕜 := ℝ), conj_trivial,
      real_inner_eq_re_inner, RCLike.inner_apply (𝕜 := ℝ), conj_trivial]
    change v x i * ∑ j : Fin d,
          PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ (ϱ y • outerProd (u y) (u y)) i j) x =
        (∑ j : Fin d, PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ w y j) x) * (v x i * u x i) +
          ∑ j : Fin d, w x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y i) x * v x i
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : (fun y ↦ (ϱ y • outerProd (u y) (u y)) i j) = fun y ↦ w y j * u y i := by
      funext y
      simp only [Matrix.smul_apply, outerProd_apply, smul_eq_mul, w, PiLp.smul_apply]
      ring
    have hwj : DifferentiableAt ℝ (fun y ↦ w y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hwx
    have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hux
    rw [hprod, PaperLib.Analysis.PDE.partialDeriv_fun_mul j hwj hui]
    ring
  have hpt_grad : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪w x, PaperLib.Analysis.PDE.spatialGrad (fun y ↦ ⟪u y, v y⟫_ℝ) x⟫_ℝ =
        ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ := by
    intro x
    have hux : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
    have hvx : DifferentiableAt ℝ v x := hv.differentiable one_ne_zero x
    have hinner : HasFDerivAt (fun y ↦ ⟪u y, v y⟫_ℝ)
        ((fderivInnerCLM ℝ (u x, v x)).comp ((fderiv ℝ u x).prod (fderiv ℝ v x))) x :=
      hux.hasFDerivAt.inner ℝ hvx.hasFDerivAt
    rw [PaperLib.Analysis.PDE.spatialGrad_eq_gradient, real_inner_comm, inner_gradient_left,
      hinner.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
      real_inner_comm (u x), add_comm]
  have hcont_divw : Continuous (PaperLib.Analysis.PDE.spatialDiv w) := by
    change Continuous (fun x ↦ ∑ i : Fin d, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y i) x)
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw_cd) (m := 0) (by norm_num) i).continuous
  have hint_divq : IntegrableOn (fun x ↦ PaperLib.Analysis.PDE.spatialDiv w x * ⟪u x, v x⟫_ℝ)
      (openUnitCube d) volume :=
    ((hcont_divw.mul (hu.continuous.inner hv.continuous)).continuousOn.integrableOn_compact
      (isCompact_closedUnitCube d)).mono_set (openUnitCube_subset_closedUnitCube d)
  have hint_conv_uv : IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ)
      (openUnitCube d) volume := by
    have hc : Continuous (fun x ↦ ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ) :=
      ((hu.continuous_fderiv one_ne_zero).clm_apply hw_cd.continuous).inner hv.continuous
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)).mono_set
      (openUnitCube_subset_closedUnitCube d)
  have hint_conv_vu : IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ)
      (openUnitCube d) volume := by
    have hc : Continuous (fun x ↦ ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ) :=
      ((hv.continuous_fderiv one_ne_zero).clm_apply hw_cd.continuous).inner hu.continuous
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)).mono_set
      (openUnitCube_subset_closedUnitCube d)
  have hibp := integral_spatialDiv_mul_eq_neg_integral_inner_grad hLw hLq hw_per hq_per
  have h1 : ∫ x in openUnitCube d,
        ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
      (∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv w x * ⟪u x, v x⟫_ℝ) +
        ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ := by
    rw [setIntegral_congr_fun (isOpen_openUnitCube d).measurableSet (fun x _ ↦ hpt_div x),
      integral_add hint_divq hint_conv_uv]
  have h2 : ∫ x in openUnitCube d, ⟪w x, PaperLib.Analysis.PDE.spatialGrad (fun y ↦ ⟪u y,
    v y⟫_ℝ) x⟫_ℝ =
      (∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ) +
        ∫ x in openUnitCube d, ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ := by
    rw [setIntegral_congr_fun (isOpen_openUnitCube d).measurableSet (fun x _ ↦ hpt_grad x),
      integral_add hint_conv_uv hint_conv_vu]
  rw [h2] at hibp
  rw [convectiveForm_def, h1]
  linarith

end ConvectiveForm

/-! ### $L^2$-to-Pointwise Vanishing, $L^\infty$–$L^2$ Pairing, Viscous Stress, and Onsager Forms -/

section L2AndQuadraticForms

variable {d : ℕ}

/-- **Continuous $L^2$-to-pointwise vanishing on `openUnitCube d`.**
If `z` is continuous on `openUnitCube d`, `x ↦ (z x) ^ 2` is integrable on `openUnitCube d`, and
`∫ x in openUnitCube d, (z x) ^ 2 = 0`, then `z x = 0` for every `x ∈ openUnitCube d`. -/
theorem eq_zero_on_openUnitCube_of_integral_sq_eq_zero
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_cont : ContinuousOn z (openUnitCube d))
    (hz_int : IntegrableOn (fun x ↦ (z x) ^ 2) (openUnitCube d) volume)
    (hzero : ∫ x in openUnitCube d, (z x) ^ 2 = 0) :
    ∀ x ∈ openUnitCube d, z x = 0 := by
  have hae : ∀ᵐ y ∂(volume.restrict (openUnitCube d)), (z y) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hz_int).mp hzero
  intro x hx
  by_contra hne
  have hpos : 0 < (z x) ^ 2 := sq_pos_of_ne_zero hne
  have hsq_cont : ContinuousOn (fun y ↦ (z y) ^ 2) (openUnitCube d) := hz_cont.pow 2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((hsq_cont.continuousAt ((isOpen_openUnitCube d).mem_nhds hx)).preimage_mem_nhds
      (Ioi_mem_nhds hpos))
    ((isOpen_openUnitCube d).mem_nhds hx)
  have hsub : ball x r ⊆ {y | (z y) ^ 2 ≠ 0} ∩ openUnitCube d :=
    fun y hy ↦ ⟨(hball hy).1.ne', (hball hy).2⟩
  have hnull : volume.restrict (openUnitCube d) {y | (z y) ^ 2 ≠ 0} = 0 := ae_iff.mp hae
  have hnull' : volume ({y | (z y) ^ 2 ≠ 0} ∩ openUnitCube d) = 0 := by
    have hle : volume ({y | (z y) ^ 2 ≠ 0} ∩ openUnitCube d) ≤
        volume.restrict (openUnitCube d) {y | (z y) ^ 2 ≠ 0} := by
      rw [Measure.restrict_apply' (isOpen_openUnitCube d).measurableSet]
    exact le_antisymm (hle.trans hnull.le) bot_le
  exact (measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')

/-- **$L^\infty$–$L^2$ pairing bound on `openUnitCube d`.**
For an essentially bounded a.e.-strongly-measurable scalar field `g` and square-integrable `z` on
`openUnitCube d`, `|∫ x in openUnitCube d, g x * (z x) ^ 2|` is bounded by
`(eLpNorm g ⊤ (volume.restrict (openUnitCube d))).toReal * ∫ x in openUnitCube d, (z x) ^ 2`. -/
theorem abs_integral_mul_sq_le_essSup
    {g z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_bdd : eLpNorm g ⊤ (volume.restrict (openUnitCube d)) ≠ ⊤)
    (hz_int : IntegrableOn (fun x ↦ (z x) ^ 2) (openUnitCube d) volume)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (openUnitCube d))) :
    |∫ x in openUnitCube d, g x * (z x) ^ 2| ≤
      (eLpNorm g ⊤ (volume.restrict (openUnitCube d))).toReal *
        ∫ x in openUnitCube d, (z x) ^ 2 := by
  let μ := volume.restrict (openUnitCube d)
  let M : ℝ := (eLpNorm g ⊤ μ).toReal
  have hae : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := g) (μ := μ)
    rw [← eLpNorm_exponent_top hg_meas] at h1
    filter_upwards [h1] with x hx
    simpa [M] using ENNReal.toReal_mono hg_bdd hx
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hz_int.const_mul M) ?_
  filter_upwards [hae] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (z x))]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hx) (sq_nonneg (z x))

/-- Linear isotropic Newtonian viscous stress tensor
$\tau_{\eta,\lambda}(D) = \eta D + (\lambda\,\mathrm{tr}\,D)\, I$. -/
def viscousStress (η lam : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  η • D + (lam * D.trace) • 1

theorem viscousStress_def (η lam : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    viscousStress η lam D = η • D + (lam * D.trace) • 1 := by rfl

@[grind =]
theorem viscousStress_apply (η lam : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    viscousStress η lam D i j =
      η * D i j + (lam * D.trace) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rfl

/-- Symmetry of `viscousStress η lam D` whenever `D` is symmetric. -/
theorem isSymm_viscousStress (η lam : ℝ) {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) :
    (viscousStress η lam D).IsSymm := by
  rw [Matrix.IsSymm, viscousStress_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, hD.eq]

/-- Frobenius self-pairing of `viscousStress`:
`Matrix.frobInner (viscousStress η lam D) D = η * Matrix.frobInner D D + lam * D.trace ^ 2`. -/
theorem frobInner_viscousStress_self (η lam : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (viscousStress η lam D) D =
      η * Matrix.frobInner D D + lam * D.trace ^ 2 := by
  have hone : Matrix.frobInner (1 : Matrix (Fin d) (Fin d) ℝ) D = D.trace := by
    rw [Matrix.frobInner_def, Matrix.one_mul, Matrix.trace_transpose]
  rw [viscousStress_def, Matrix.frobInner_add_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left, hone]
  ring

/-- Cauchy–Schwarz trace bound: `D.trace ^ 2 ≤ (d : ℝ) * Matrix.frobInner D D`. -/
theorem sq_trace_le_mul_frobInner (D : Matrix (Fin d) (Fin d) ℝ) :
    D.trace ^ 2 ≤ (d : ℝ) * Matrix.frobInner D D := by
  have hcs : (∑ i : Fin d, (1 : ℝ) * D i i) ^ 2 ≤
      (∑ _i : Fin d, (1 : ℝ) ^ 2) * ∑ i : Fin d, D i i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) (fun i ↦ D i i)
  have hdiag_le : ∑ i : Fin d, D i i ^ 2 ≤ Matrix.frobInner D D := by
    rw [Matrix.frobInner_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsingle := Finset.single_le_sum (f := fun j : Fin d ↦ D i j * D i j)
      (fun j _ ↦ mul_self_nonneg (D i j)) (Finset.mem_univ i)
    simpa only [sq] using hsingle
  have htr : D.trace = ∑ i : Fin d, (1 : ℝ) * D i i := by simp [Matrix.trace, Matrix.diag_apply]
  have hcard : ∑ _i : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
  rw [htr]
  calc (∑ i : Fin d, (1 : ℝ) * D i i) ^ 2
      ≤ (d : ℝ) * ∑ i : Fin d, D i i ^ 2 := by rwa [hcard] at hcs
    _ ≤ (d : ℝ) * Matrix.frobInner D D :=
        mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg d)

/-- **Stokes viscous dissipation nonnegativity.**
Under `0 ≤ η` and `0 ≤ (d : ℝ) * lam + η`, the viscous dissipation
`Matrix.frobInner (viscousStress η lam D) D` is nonnegative for every matrix `D`. -/
theorem frobInner_viscousStress_self_nonneg {η lam : ℝ}
    (hη : 0 ≤ η) (hlam : 0 ≤ (d : ℝ) * lam + η) (D : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (viscousStress η lam D) D := by
  rw [frobInner_viscousStress_self]
  have hfrob_nn : 0 ≤ Matrix.frobInner D D := Matrix.frobInner_self_nonneg D
  rcases le_or_gt 0 lam with hlam_nn | hlam_neg
  · exact add_nonneg (mul_nonneg hη hfrob_nn) (mul_nonneg hlam_nn (sq_nonneg _))
  · have hmul : lam * ((d : ℝ) * Matrix.frobInner D D) ≤ lam * D.trace ^ 2 :=
      mul_le_mul_of_nonpos_left (sq_trace_le_mul_frobInner D) hlam_neg.le
    nlinarith [mul_nonneg hlam hfrob_nn]

/-- **Positive-semidefinite Onsager vector-gradient quadratic form.**
If `L : Matrix m m ℝ` is positive semidefinite and `g : m → EuclideanSpace ℝ (Fin d)` is a family
of spatial gradient vectors, then `0 ≤ ∑ i, ∑ j, L i j * ⟪g i, g j⟫_ℝ`. -/
theorem sum_vecGrad_quadForm_nonneg {m : Type*} [Fintype m]
    {L : Matrix m m ℝ} (hL : L.PosSemidef) (g : m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ i : m, ∑ j : m, L i j * ⟪g i, g j⟫_ℝ := by
  have hrewrite : ∑ i : m, ∑ j : m, L i j * ⟪g i, g j⟫_ℝ =
      ∑ k : Fin d, (fun i ↦ g i k) ⬝ᵥ (L.mulVec fun i ↦ g i k) := by
    have hinner : ∀ i j : m, L i j * ⟪g i, g j⟫_ℝ =
        ∑ k : Fin d, g i k * (L i j * g j k) := fun i j ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change L i j * (g j k * g i k) = g i k * (L i j * g j k)
      ring
    have hswap : ∀ i : m,
        (∑ j : m, ∑ k : Fin d, g i k * (L i j * g j k)) =
          ∑ k : Fin d, ∑ j : m, g i k * (L i j * g j k) := fun _ ↦ Finset.sum_comm
    simp_rw [hinner, hswap]
    rw [Finset.sum_comm (f := fun i k ↦ ∑ j : m, g i k * (L i j * g j k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hrewrite]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (fun i ↦ g i k)

end L2AndQuadraticForms

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Smooth unit-cube-periodic trigonometric witness
$f(x_0, x_1) = \sin(2\pi x_0)\cos(2\pi x_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def periodicTrigWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)

theorem periodicTrigWitness_def (x : EuclideanSpace ℝ (Fin 2)) :
    periodicTrigWitness x = Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) := by
  rfl

/-- **Non-vacuity witness on `Fin 2`.**
`periodicTrigWitness` is unit-cube periodic, globally Lipschitz, has nonzero spatial gradient at
`0` (specifically `partialDeriv 0 periodicTrigWitness 0 = 2 * π ≠ 0`), and satisfies
`∫ x in openUnitCube 2, PaperLib.Analysis.PDE.partialDeriv 0 periodicTrigWitness x = 0`. -/
theorem periodicTrigWitness_spec :
    IsUnitCubePeriodic periodicTrigWitness ∧
      (∃ L : ℝ≥0, LipschitzWith L periodicTrigWitness) ∧
      PaperLib.Analysis.PDE.spatialGrad periodicTrigWitness 0 ≠ 0 ∧
      ∫ x in openUnitCube 2, PaperLib.Analysis.PDE.partialDeriv 0 periodicTrigWitness x = 0 := by
  have hper : IsUnitCubePeriodic periodicTrigWitness := by
    intro k x
    rw [periodicTrigWitness_def, periodicTrigWitness_def]
    fin_cases k
    · have hk0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      have h0 : (x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (0 : Fin 2) = x 0 + 1 := by
        simp [EuclideanSpace.single]
      have h1 : (x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 : Fin 2) = x 1 := by
        simp [EuclideanSpace.single]
      rw [hk0, h0, h1, mul_add, mul_one, Real.sin_add_two_pi]
    · have hk1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      have h0 : (x + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (0 : Fin 2) = x 0 := by
        simp [EuclideanSpace.single]
      have h1 : (x + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 : Fin 2) = x 1 + 1 := by
        simp [EuclideanSpace.single]
      rw [hk1, h0, h1, mul_add, mul_one, Real.cos_add_two_pi]
  have hcd : ContDiff ℝ 1 periodicTrigWitness := by
    have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 0) :=
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1) :=
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (Real.contDiff_sin.comp h0).mul (Real.contDiff_cos.comp h1)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiff_periodic hcd hper
  have hgrad_ne : PaperLib.Analysis.PDE.spatialGrad periodicTrigWitness 0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [PaperLib.Analysis.PDE.spatialGrad_apply, PiLp.zero_apply] at hval
    have hlin0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 0)
        ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (2 * Real.pi)
    have hlin1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1)
        ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (2 * Real.pi)
    have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * Real.pi * x 0))
        ((Real.cos (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 2)) 0) * (2 * Real.pi)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
      have hcomp :=
        (Real.hasDerivAt_sin (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 2)) 0)).comp_hasFDerivAt
          0 hlin0
      simpa only [Function.comp_def, smul_smul] using hcomp
    have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * x 1))
        ((-Real.sin (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 2)) 1) * (2 * Real.pi)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have hcomp :=
        (Real.hasDerivAt_cos (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp_hasFDerivAt
          0 hlin1
      simpa only [Function.comp_def, smul_smul] using hcomp
    have hp0 : PaperLib.Analysis.PDE.partialDeriv 0 periodicTrigWitness 0 = 2 * Real.pi := by
      have hmul := hsin.fun_mul hcos
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, show periodicTrigWitness =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) from rfl, hmul.fderiv]
      simp [EuclideanSpace.single]
    rw [hp0] at hval
    exact (mul_pos two_pos Real.pi_pos).ne' hval
  exact ⟨hper, ⟨L, hL⟩, hgrad_ne,
    (integral_partialDeriv_unitCube_eq_zero_of_lipschitz hL hper 0).2⟩

/-- **Sharpness witness on `Fin 2`.**
The non-periodic coordinate function `x ↦ x 0` is `1`-Lipschitz yet satisfies
`∫ x in openUnitCube 2, PaperLib.Analysis.PDE.partialDeriv 0 (fun x ↦ x 0) x = 1 ≠ 0`, showing that
periodicity (or boundary vanishing) cannot be dropped from
`integral_partialDeriv_unitCube_eq_zero_of_lipschitz`. -/
theorem integral_partialDeriv_coordZero_unitCube_eq_one :
    (∫ x in openUnitCube 2,
        PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x) =
          1 ∧
      (∫ x in openUnitCube 2,
        PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x) ≠
          0 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
        1 :=
    fun x ↦ by
      have hproj : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := rfl
      rw [hproj, PaperLib.Analysis.PDE.partialDeriv_clm]
      simp [EuclideanSpace.single]
  have hval : (∫ x in openUnitCube 2,
      PaperLib.Analysis.PDE.partialDeriv (0 : Fin 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x) =
        1 := by
    simp_rw [hpt]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_openUnitCube,
      ENNReal.toReal_one]
  exact ⟨hval, by rw [hval]; exact one_ne_zero⟩

end Witnesses

end PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin
