module

public import PaperLib.GroupTheory.BoundedCohomology.Brooks
public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Metrizable.Urysohn

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Compactness.Compact

/-!
# Dynamical Hulls of Quasimorphisms, Antisymmetric Discretization, and Invariant Measures

Normalized real-valued maps on groups equipped with the pointwise product topology and cocycle
shift action, the canonical continuous normalized evaluation cocycle, antisymmetric integer and
`3ℤ`-valued quasimorphism approximations, cohomological triviality and its failure for Brooks
counting quasimorphisms on non-abelian free groups, compact metrizable dynamical hulls
`Group.QuasimorphismHull`, non-existence of invariant Borel probability measures on hulls of
cohomologically non-trivial quasimorphisms, and equivariant joint-hull splitting homeomorphisms.

## Main declarations

- `Group.NormalizedMap`, `Group.evalCocycle`, `Group.evalCocycle_mul`, `Group.evalCocycle_one`,
  `Group.continuous_evalCocycle`: normalized real-valued functions on a group with pointwise
  topology, `ℝ`-module structure, left group action `(g • φ) h = φ (h * g) - φ g`, and the
  canonical continuous normalized cocycle.
- `Group.IsAntisymmetricMap`, `Group.antisymmetricIntQuasimorphism`,
  `Group.antisymmetricThreeIntQuasimorphism`: antisymmetric `ℤ`-valued and `3ℤ`-valued
  discretizations of quasimorphisms with uniform supremum bounds.
- `Group.IsCohomologicallyTrivial`,
  `Group.IsQuasimorphism.isCohomologicallyTrivial_iff_forall_homogenizeQuasimorphism_mul`,
  `FreeGroup.not_isCohomologicallyTrivial_brooksPair`,
  `FreeGroup.not_isCohomologicallyTrivial_brooksQuasimorphism`: cohomological triviality (bounded
  distance to an additive homomorphism) and non-triviality of Brooks counting quasimorphisms.
- `Group.quasimorphismHull`, `Group.QuasimorphismHull`, `Group.compactSpace_quasimorphismHull`,
  `Group.abs_sub_le_of_mem_quasimorphismHull`,
  `Group.isQuasimorphismWith_two_mul_of_mem_quasimorphismHull`,
  `Group.not_exists_smulInvariant_probabilityMeasure_quasimorphismHull`: compact metrizable
  orbit-closure hulls of quasimorphisms and non-existence of invariant Borel probability measures
  when the base quasimorphism is cohomologically non-trivial.
- `Group.jointQuasimorphismHull`, `Group.JointQuasimorphismHull`,
  `Group.jointQuasimorphismHullHomeomorph`, `Group.jointQuasimorphismHullHomeomorphFiveInt`,
  `Group.jointQuasimorphismHullHomeomorphThreeIntZeroOne`,
  `Group.jointQuasimorphismHullHomeomorphThreeIntOfOscLeOne`,
  `Group.jointQuasimorphismHullHomeomorphThreeIntCoboundary`,
  `Group.exists_not_injective_add_jointQuasimorphismHull_three_int`: `G`-equivariant joint-hull
  homeomorphism under discrete-separation bounds and sharpness witness for `3ℤ` with `{-1, 0, 1}`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise

namespace Group

section NormalizedMapSpace

/-- A real-valued function `φ : G → ℝ` normalized at the identity (`φ 1 = 0`). -/
structure NormalizedMap (G : Type*) [One G] where
  /-- The underlying real-valued function on `G`. -/
  toFun : G → ℝ
  /-- Normalization condition `toFun 1 = 0`. -/
  map_one' : toFun 1 = 0

namespace NormalizedMap

variable {G : Type*} [One G]

instance instFunLike : FunLike (NormalizedMap G) G ℝ where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

/-- Pointwise extensionality for `NormalizedMap G`. -/
@[ext]
theorem ext {φ₁ φ₂ : NormalizedMap G} (h : ∀ g : G, φ₁ g = φ₂ g) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Unfolding `NormalizedMap.mk` coerced to a function. -/
@[simp, grind =]
theorem coe_mk (f : G → ℝ) (hf : f 1 = 0) :
    ((⟨f, hf⟩ : NormalizedMap G) : G → ℝ) = f := rfl

/-- Normalization at the identity `1 : G`. -/
@[simp, grind =]
theorem map_one (φ : NormalizedMap G) : φ 1 = 0 := φ.map_one'

instance instZero : Zero (NormalizedMap G) where
  zero := ⟨0, rfl⟩

/-- Pointwise addition of normalized maps. -/
instance instAdd : Add (NormalizedMap G) where
  add φ₁ φ₂ := ⟨φ₁ + φ₂, by simp⟩

/-- Pointwise negation of a normalized map. -/
instance instNeg : Neg (NormalizedMap G) where
  neg φ := ⟨-φ, by simp⟩

/-- Pointwise subtraction of normalized maps. -/
instance instSub : Sub (NormalizedMap G) where
  sub φ₁ φ₂ := ⟨φ₁ - φ₂, by simp⟩

/-- Real scalar multiplication on `NormalizedMap G`. -/
instance instSMulReal : SMul ℝ (NormalizedMap G) where
  smul c φ := ⟨c • (φ : G → ℝ), by simp⟩

@[simp, grind =]
theorem coe_zero : ((0 : NormalizedMap G) : G → ℝ) = 0 := rfl

@[simp, grind =]
theorem zero_apply (g : G) : (0 : NormalizedMap G) g = 0 := rfl

@[simp, grind =]
theorem coe_add (φ₁ φ₂ : NormalizedMap G) :
    ((φ₁ + φ₂ : NormalizedMap G) : G → ℝ) = φ₁ + φ₂ := rfl

@[simp, grind =]
theorem add_apply (φ₁ φ₂ : NormalizedMap G) (g : G) : (φ₁ + φ₂) g = φ₁ g + φ₂ g := rfl

@[simp, grind =]
theorem coe_neg (φ : NormalizedMap G) : ((-φ : NormalizedMap G) : G → ℝ) = -φ := rfl

@[simp, grind =]
theorem neg_apply (φ : NormalizedMap G) (g : G) : (-φ) g = -φ g := rfl

@[simp, grind =]
theorem coe_sub (φ₁ φ₂ : NormalizedMap G) :
    ((φ₁ - φ₂ : NormalizedMap G) : G → ℝ) = φ₁ - φ₂ := rfl

@[simp, grind =]
theorem sub_apply (φ₁ φ₂ : NormalizedMap G) (g : G) : (φ₁ - φ₂) g = φ₁ g - φ₂ g := rfl

@[simp, grind =]
theorem coe_smul (c : ℝ) (φ : NormalizedMap G) :
    ((c • φ : NormalizedMap G) : G → ℝ) = c • (φ : G → ℝ) := rfl

@[simp, grind =]
theorem real_smul_apply (c : ℝ) (φ : NormalizedMap G) (g : G) : (c • φ) g = c * φ g := rfl

instance instAddCommGroup : AddCommGroup (NormalizedMap G) where
  add_assoc φ₁ φ₂ φ₃ := by ext g; simp [add_assoc]
  zero_add φ := by ext g; simp
  add_zero φ := by ext g; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel φ := by ext g; simp
  add_comm φ₁ φ₂ := by ext g; simp [add_comm]
  sub_eq_add_neg φ₁ φ₂ := by ext g; simp [sub_eq_add_neg]

instance instModuleReal : Module ℝ (NormalizedMap G) where
  one_smul φ := by ext g; simp
  mul_smul a b φ := by ext g; simp [mul_assoc]
  smul_zero a := by ext g; simp
  smul_add a φ₁ φ₂ := by ext g; simp [mul_add]
  add_smul a b φ := by ext g; simp [add_mul]
  zero_smul φ := by ext g; simp

instance instInhabited : Inhabited (NormalizedMap G) := ⟨0⟩

instance instNontrivial [Nontrivial G] : Nontrivial (NormalizedMap G) := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  refine ⟨⟨0, ⟨fun g ↦ if g = 1 then 0 else 1, by simp⟩, fun h ↦ ?_⟩⟩
  have hval := DFunLike.congr_fun h g₀
  simp [hg₀] at hval

/-- Pointwise convergence topology on `NormalizedMap G` induced by `DFunLike.coe : _ → G → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (NormalizedMap G) :=
  TopologicalSpace.induced (DFunLike.coe : NormalizedMap G → G → ℝ) inferInstance

/-- Explicit induced-topology equality on `NormalizedMap G`. -/
theorem topologicalSpace_eq_induced :
    (inferInstance : TopologicalSpace (NormalizedMap G)) =
      TopologicalSpace.induced (DFunLike.coe : NormalizedMap G → G → ℝ) inferInstance := rfl

/-- `DFunLike.coe : NormalizedMap G → G → ℝ` is topology-inducing. -/
theorem isInducing_coe : IsInducing (DFunLike.coe : NormalizedMap G → G → ℝ) := ⟨rfl⟩

/-- `DFunLike.coe : NormalizedMap G → G → ℝ` is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding (DFunLike.coe : NormalizedMap G → G → ℝ) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- The image of `NormalizedMap G` in `G → ℝ` is closed (`{f | f 1 = 0}`). -/
theorem isClosed_range_coe : IsClosed (Set.range (DFunLike.coe : NormalizedMap G → G → ℝ)) := by
  have hrange : Set.range (DFunLike.coe : NormalizedMap G → G → ℝ) =
      (fun f : G → ℝ ↦ f 1) ⁻¹' {0} := by
    ext f
    simp only [mem_range, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.map_one, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_singleton.preimage (continuous_apply 1)

/-- `DFunLike.coe : NormalizedMap G → G → ℝ` is a closed embedding into `G → ℝ`. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding (DFunLike.coe : NormalizedMap G → G → ℝ) :=
  ⟨isEmbedding_coe, isClosed_range_coe⟩

/-- Pointwise coercion `NormalizedMap G → (G → ℝ)` is continuous. -/
theorem continuous_coe : Continuous (DFunLike.coe : NormalizedMap G → G → ℝ) :=
  isInducing_coe.continuous

/-- Coordinate evaluation `φ ↦ φ g` is continuous on `NormalizedMap G`. -/
theorem continuous_eval (g : G) : Continuous (fun φ : NormalizedMap G ↦ φ g) :=
  (continuous_apply g).comp continuous_coe

instance instContinuousAdd : ContinuousAdd (NormalizedMap G) where
  continuous_add := by
    rw [isInducing_coe.continuous_iff, continuous_pi_iff]
    intro g
    exact ((continuous_eval g).comp continuous_fst).add ((continuous_eval g).comp continuous_snd)

instance instT2Space : T2Space (NormalizedMap G) :=
  isEmbedding_coe.t2Space

instance instRegularSpace : RegularSpace (NormalizedMap G) :=
  isInducing_coe.regularSpace

instance instSecondCountableTopology [Countable G] : SecondCountableTopology (NormalizedMap G) :=
  isInducing_coe.secondCountableTopology

instance instMetrizableSpace [Countable G] : TopologicalSpace.MetrizableSpace (NormalizedMap G) :=
  inferInstance

end NormalizedMap

end NormalizedMapSpace

section CocycleAction

variable {G : Type*}

/-- Left cocycle-shift action of `[Group G]` on `NormalizedMap G`: `(g • φ) h = φ (h * g) - φ g`. -/
instance NormalizedMap.instSMulGroup [Group G] : SMul G (NormalizedMap G) where
  smul g φ := ⟨fun h ↦ φ (h * g) - φ g, by simp⟩

/-- Pointwise evaluation of `(g • φ) h = φ (h * g) - φ g`. -/
@[simp, grind =]
theorem NormalizedMap.smul_apply [Group G] (g : G) (φ : NormalizedMap G) (h : G) :
    (g • φ) h = φ (h * g) - φ g := rfl

/-- Left `MulAction G (NormalizedMap G)` via `(g • φ) h = φ (h * g) - φ g`. -/
instance NormalizedMap.instMulActionGroup [Group G] : MulAction G (NormalizedMap G) where
  one_smul φ := by ext h; simp
  mul_smul g₁ g₂ φ := by ext h; simp [mul_assoc]

/-- Distribution of `g • ·` over subtraction in `NormalizedMap G`. -/
@[simp, grind =]
theorem NormalizedMap.smul_sub [Group G] (g : G) (φ₁ φ₂ : NormalizedMap G) :
    g • (φ₁ - φ₂) = g • φ₁ - g • φ₂ := by
  ext h; simp; ring

/-- Distribution of `g • ·` over addition in `NormalizedMap G`. -/
@[simp, grind =]
theorem NormalizedMap.smul_add [Group G] (g : G) (φ₁ φ₂ : NormalizedMap G) :
    g • (φ₁ + φ₂) = g • φ₁ + g • φ₂ := by
  ext h; simp; ring

/-- Compatibility of `g • ·` with zero in `NormalizedMap G`. -/
@[simp, grind =]
theorem NormalizedMap.smul_zero [Group G] (g : G) : (g • (0 : NormalizedMap G)) = 0 := by
  ext h; simp

/-- Compatibility of `g • ·` with negation in `NormalizedMap G`. -/
@[simp, grind =]
theorem NormalizedMap.smul_neg [Group G] (g : G) (φ : NormalizedMap G) :
    g • (-φ) = -(g • φ) := by
  ext h; simp; ring

/-- For any fixed `g : G` (without any topology on `G`), `φ ↦ g • φ` is continuous. -/
theorem NormalizedMap.continuous_smul_left [Group G] (g : G) :
    Continuous (fun φ : NormalizedMap G ↦ g • φ) := by
  rw [NormalizedMap.isInducing_coe.continuous_iff, continuous_pi_iff]
  intro h
  exact (NormalizedMap.continuous_eval (h * g)).sub (NormalizedMap.continuous_eval g)

instance NormalizedMap.instContinuousSMul [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (NormalizedMap G) where
  continuous_smul := continuous_prod_of_discrete_left.mpr NormalizedMap.continuous_smul_left

/-- The canonical evaluation cocycle `evalCocycle g φ = φ g` on `G × NormalizedMap G`. -/
def evalCocycle [One G] (g : G) (φ : NormalizedMap G) : ℝ := φ g

/-- Definitional unfolding of `Group.evalCocycle`. -/
theorem evalCocycle_def [One G] (g : G) (φ : NormalizedMap G) : evalCocycle g φ = φ g := rfl

/-- Evaluation of `Group.evalCocycle`. -/
@[simp, grind =]
theorem evalCocycle_apply [One G] (g : G) (φ : NormalizedMap G) : evalCocycle g φ = φ g := rfl

/-- Normalization of `Group.evalCocycle` at `1 : G`. -/
@[grind =]
theorem evalCocycle_one [One G] (φ : NormalizedMap G) : evalCocycle (1 : G) φ = 0 :=
  φ.map_one

/-- Additive cocycle identity `c(g₁ * g₂, φ) = c(g₁, g₂ • φ) + c(g₂, φ)`. -/
theorem evalCocycle_mul [Group G] (g₁ g₂ : G) (φ : NormalizedMap G) :
    evalCocycle (g₁ * g₂) φ = evalCocycle g₁ (g₂ • φ) + evalCocycle g₂ φ := by
  simp [evalCocycle]

/-- Continuity of `evalCocycle g : NormalizedMap G → ℝ` for every `g : G`. -/
theorem continuous_evalCocycle [One G] (g : G) :
    Continuous (evalCocycle g : NormalizedMap G → ℝ) :=
  NormalizedMap.continuous_eval g

/-- Joint continuity of `(g, φ) ↦ evalCocycle g φ` when `G` is discrete. -/
theorem continuous_evalCocycle_uncurry [One G] [TopologicalSpace G] [DiscreteTopology G] :
    Continuous (fun p : G × NormalizedMap G ↦ evalCocycle p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr continuous_evalCocycle

end CocycleAction

section AntisymmetricDiscretization

/-- A real-valued map `φ : G → ℝ` is antisymmetric if `φ g⁻¹ = -φ g` for all `g : G`. -/
def IsAntisymmetricMap {G : Type*} [Inv G] (φ : G → ℝ) : Prop :=
  ∀ g : G, φ g⁻¹ = -φ g

/-- Definitional unfolding of `Group.IsAntisymmetricMap`. -/
theorem isAntisymmetricMap_def {G : Type*} [Inv G] (φ : G → ℝ) :
    IsAntisymmetricMap φ = ∀ g : G, φ g⁻¹ = -φ g := rfl

/-- Characterization of `Group.IsAntisymmetricMap`. -/
@[simp, grind =]
theorem isAntisymmetricMap_iff {G : Type*} [Inv G] {φ : G → ℝ} :
    IsAntisymmetricMap φ ↔ ∀ g : G, φ g⁻¹ = -φ g := Iff.rfl

/-- Antisymmetric maps satisfy `φ g⁻¹ = -φ g`. -/
theorem IsAntisymmetricMap.map_inv {G : Type*} [Inv G] {φ : G → ℝ}
    (hφ : IsAntisymmetricMap φ) (g : G) : φ g⁻¹ = -φ g := hφ g

/-- Every antisymmetric map on an `InvOneClass` group/monoid satisfies `φ 1 = 0`. -/
theorem IsAntisymmetricMap.map_one {G : Type*} [InvOneClass G] {φ : G → ℝ}
    (hφ : IsAntisymmetricMap φ) : φ 1 = 0 := by
  have h1 := hφ 1
  rw [inv_one] at h1
  linarith

private lemma isQuasimorphismWith_of_abs_sub_le {G : Type*} [Group G] {D C : ℝ} {f φ : G → ℝ}
    (hf : IsQuasimorphismWith D f) (hC : ∀ g : G, |φ g - f g| ≤ C) :
    IsQuasimorphismWith (D + 3 * C) φ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  refine ⟨by linarith [hf.1], fun g h ↦ ?_⟩
  have hsplit : φ (g * h) - φ g - φ h =
      (f (g * h) - f g - f h) + (φ (g * h) - f (g * h)) - (φ g - f g) - (φ h - f h) := by ring
  rw [hsplit]
  linarith [hf.2 g h, hC (g * h), hC g, hC h,
    abs_sub ((f (g * h) - f g - f h) + (φ (g * h) - f (g * h)) - (φ g - f g)) (φ h - f h),
    abs_sub ((f (g * h) - f g - f h) + (φ (g * h) - f (g * h))) (φ g - f g),
    abs_add_le (f (g * h) - f g - f h) (φ (g * h) - f (g * h))]

/-- Antisymmetric integer-valued discretization `g ↦ ⌊φ₀(g)/2⌋ - ⌊φ₀(g⁻¹)/2⌋` of `φ₀ : G → ℝ`. -/
noncomputable def antisymmetricIntQuasimorphism {G : Type*} [Inv G] (φ₀ : G → ℝ) (g : G) : ℝ :=
  ((Int.floor (φ₀ g / 2) - Int.floor (φ₀ g⁻¹ / 2) : ℤ) : ℝ)

/-- Definitional unfolding of `Group.antisymmetricIntQuasimorphism`. -/
theorem antisymmetricIntQuasimorphism_def {G : Type*} [Inv G] (φ₀ : G → ℝ) (g : G) :
    antisymmetricIntQuasimorphism φ₀ g =
      ((Int.floor (φ₀ g / 2) - Int.floor (φ₀ g⁻¹ / 2) : ℤ) : ℝ) := rfl

/-- `antisymmetricIntQuasimorphism φ₀` takes integer values. -/
theorem antisymmetricIntQuasimorphism_mem_range_intCast {G : Type*} [Inv G] (φ₀ : G → ℝ) (g : G) :
    ∃ k : ℤ, antisymmetricIntQuasimorphism φ₀ g = (k : ℝ) :=
  ⟨Int.floor (φ₀ g / 2) - Int.floor (φ₀ g⁻¹ / 2), rfl⟩

/-- `antisymmetricIntQuasimorphism φ₀` is antisymmetric on any involutive-inverse type. -/
theorem isAntisymmetricMap_antisymmetricIntQuasimorphism {G : Type*} [InvolutiveInv G]
    (φ₀ : G → ℝ) : IsAntisymmetricMap (antisymmetricIntQuasimorphism φ₀) := by
  intro g
  simp only [antisymmetricIntQuasimorphism, inv_inv, Int.cast_sub]
  ring

/-- Inversion identity for `antisymmetricIntQuasimorphism`. -/
@[simp, grind =]
theorem antisymmetricIntQuasimorphism_inv {G : Type*} [InvolutiveInv G] (φ₀ : G → ℝ) (g : G) :
    antisymmetricIntQuasimorphism φ₀ g⁻¹ = -antisymmetricIntQuasimorphism φ₀ g :=
  isAntisymmetricMap_antisymmetricIntQuasimorphism φ₀ g

/-- Normalization at `1` for `antisymmetricIntQuasimorphism`. -/
@[simp, grind =]
theorem antisymmetricIntQuasimorphism_one {G : Type*} [InvOneClass G] (φ₀ : G → ℝ) :
    antisymmetricIntQuasimorphism φ₀ 1 = 0 := by
  simp [antisymmetricIntQuasimorphism]

/-- Sharp uniform distance bound `|antisymmetricIntQuasimorphism φ₀ g - φ₀ g| ≤ 1 + D`. -/
theorem abs_antisymmetricIntQuasimorphism_sub_le_one_add {G : Type*} [Group G] {D : ℝ}
    {φ₀ : G → ℝ} (hφ₀ : IsQuasimorphismWith D φ₀) (g : G) :
    |antisymmetricIntQuasimorphism φ₀ g - φ₀ g| ≤ 1 + D := by
  rw [antisymmetricIntQuasimorphism_def, Int.cast_sub]
  have h1_le : (Int.floor (φ₀ g / 2) : ℝ) ≤ φ₀ g / 2 := Int.floor_le (φ₀ g / 2)
  have h1_gt : φ₀ g / 2 - 1 < (Int.floor (φ₀ g / 2) : ℝ) := Int.sub_one_lt_floor (φ₀ g / 2)
  have h2_le : (Int.floor (φ₀ g⁻¹ / 2) : ℝ) ≤ φ₀ g⁻¹ / 2 := Int.floor_le (φ₀ g⁻¹ / 2)
  have h2_gt : φ₀ g⁻¹ / 2 - 1 < (Int.floor (φ₀ g⁻¹ / 2) : ℝ) := Int.sub_one_lt_floor (φ₀ g⁻¹ / 2)
  have hinv := hφ₀.abs_map_inv_add_le g
  rw [abs_le] at hinv
  rw [abs_le]
  constructor <;> linarith

/-- Uniform distance bound `|antisymmetricIntQuasimorphism φ₀ g - φ₀ g| ≤ 2 + D`. -/
theorem abs_antisymmetricIntQuasimorphism_sub_le {G : Type*} [Group G] {D : ℝ} {φ₀ : G → ℝ}
    (hφ₀ : IsQuasimorphismWith D φ₀) (g : G) :
    |antisymmetricIntQuasimorphism φ₀ g - φ₀ g| ≤ 2 + D :=
  (abs_antisymmetricIntQuasimorphism_sub_le_one_add hφ₀ g).trans (by linarith)

/-- `antisymmetricIntQuasimorphism φ₀` is a `(4 * D + 6)`-quasimorphism whenever `φ₀` is a
`D`-quasimorphism. -/
theorem isQuasimorphismWith_antisymmetricIntQuasimorphism {G : Type*} [Group G] {D : ℝ}
    {φ₀ : G → ℝ} (hφ₀ : IsQuasimorphismWith D φ₀) :
    IsQuasimorphismWith (4 * D + 6) (antisymmetricIntQuasimorphism φ₀) := by
  have h := isQuasimorphismWith_of_abs_sub_le hφ₀ (abs_antisymmetricIntQuasimorphism_sub_le hφ₀)
  rwa [show D + 3 * (2 + D) = 4 * D + 6 by ring] at h

/-- `antisymmetricIntQuasimorphism φ₀` is a quasimorphism whenever `φ₀` is a quasimorphism. -/
theorem isQuasimorphism_antisymmetricIntQuasimorphism {G : Type*} [Group G] {φ₀ : G → ℝ}
    (hφ₀ : IsQuasimorphism φ₀) : IsQuasimorphism (antisymmetricIntQuasimorphism φ₀) :=
  let ⟨_, hD⟩ := hφ₀
  (isQuasimorphismWith_antisymmetricIntQuasimorphism hD).isQuasimorphism

/-- Bundled normalized map for `antisymmetricIntQuasimorphism φ₀`. -/
noncomputable def NormalizedMap.antisymmetricInt {G : Type*} [InvOneClass G] (φ₀ : G → ℝ) :
    NormalizedMap G :=
  ⟨antisymmetricIntQuasimorphism φ₀, antisymmetricIntQuasimorphism_one φ₀⟩

@[simp, grind =]
theorem NormalizedMap.antisymmetricInt_apply {G : Type*} [InvOneClass G] (φ₀ : G → ℝ) (g : G) :
    NormalizedMap.antisymmetricInt φ₀ g = antisymmetricIntQuasimorphism φ₀ g := rfl

/-- Antisymmetric `3ℤ`-valued discretization `g ↦ 3 * (⌊φ₀(g)/6⌋ - ⌊φ₀(g⁻¹)/6⌋)` of `φ₀`. -/
noncomputable def antisymmetricThreeIntQuasimorphism {G : Type*} [Inv G] (φ₀ : G → ℝ) (g : G) :
    ℝ :=
  3 * ((Int.floor (φ₀ g / 6) - Int.floor (φ₀ g⁻¹ / 6) : ℤ) : ℝ)

/-- Definitional unfolding of `Group.antisymmetricThreeIntQuasimorphism`. -/
theorem antisymmetricThreeIntQuasimorphism_def {G : Type*} [Inv G] (φ₀ : G → ℝ) (g : G) :
    antisymmetricThreeIntQuasimorphism φ₀ g =
      3 * ((Int.floor (φ₀ g / 6) - Int.floor (φ₀ g⁻¹ / 6) : ℤ) : ℝ) := rfl

/-- `antisymmetricThreeIntQuasimorphism φ₀` takes values in `3 * ℤ`. -/
theorem exists_eq_three_mul_int_antisymmetricThreeIntQuasimorphism {G : Type*} [Inv G]
    (φ₀ : G → ℝ) (g : G) :
    ∃ k : ℤ, antisymmetricThreeIntQuasimorphism φ₀ g = 3 * (k : ℝ) :=
  ⟨Int.floor (φ₀ g / 6) - Int.floor (φ₀ g⁻¹ / 6), rfl⟩

/-- `antisymmetricThreeIntQuasimorphism φ₀` is antisymmetric on any involutive-inverse type. -/
theorem isAntisymmetricMap_antisymmetricThreeIntQuasimorphism {G : Type*} [InvolutiveInv G]
    (φ₀ : G → ℝ) : IsAntisymmetricMap (antisymmetricThreeIntQuasimorphism φ₀) := by
  intro g
  simp only [antisymmetricThreeIntQuasimorphism, inv_inv, Int.cast_sub]
  ring

/-- Inversion identity for `antisymmetricThreeIntQuasimorphism`. -/
@[simp, grind =]
theorem antisymmetricThreeIntQuasimorphism_inv {G : Type*} [InvolutiveInv G]
    (φ₀ : G → ℝ) (g : G) :
    antisymmetricThreeIntQuasimorphism φ₀ g⁻¹ = -antisymmetricThreeIntQuasimorphism φ₀ g :=
  isAntisymmetricMap_antisymmetricThreeIntQuasimorphism φ₀ g

/-- Normalization at `1` for `antisymmetricThreeIntQuasimorphism`. -/
@[simp, grind =]
theorem antisymmetricThreeIntQuasimorphism_one {G : Type*} [InvOneClass G] (φ₀ : G → ℝ) :
    antisymmetricThreeIntQuasimorphism φ₀ 1 = 0 := by
  simp [antisymmetricThreeIntQuasimorphism]

/-- Sharp uniform distance bound `|antisymmetricThreeIntQuasimorphism φ₀ g - φ₀ g| ≤ 3 + D`. -/
theorem abs_antisymmetricThreeIntQuasimorphism_sub_le_three_add {G : Type*} [Group G] {D : ℝ}
    {φ₀ : G → ℝ} (hφ₀ : IsQuasimorphismWith D φ₀) (g : G) :
    |antisymmetricThreeIntQuasimorphism φ₀ g - φ₀ g| ≤ 3 + D := by
  rw [antisymmetricThreeIntQuasimorphism_def, Int.cast_sub]
  have h1_le : (Int.floor (φ₀ g / 6) : ℝ) ≤ φ₀ g / 6 := Int.floor_le (φ₀ g / 6)
  have h1_gt : φ₀ g / 6 - 1 < (Int.floor (φ₀ g / 6) : ℝ) := Int.sub_one_lt_floor (φ₀ g / 6)
  have h2_le : (Int.floor (φ₀ g⁻¹ / 6) : ℝ) ≤ φ₀ g⁻¹ / 6 := Int.floor_le (φ₀ g⁻¹ / 6)
  have h2_gt : φ₀ g⁻¹ / 6 - 1 < (Int.floor (φ₀ g⁻¹ / 6) : ℝ) := Int.sub_one_lt_floor (φ₀ g⁻¹ / 6)
  have hinv := hφ₀.abs_map_inv_add_le g
  rw [abs_le] at hinv
  rw [abs_le]
  constructor <;> linarith

/-- Uniform distance bound `|antisymmetricThreeIntQuasimorphism φ₀ g - φ₀ g| ≤ 6 + D`. -/
theorem abs_antisymmetricThreeIntQuasimorphism_sub_le {G : Type*} [Group G] {D : ℝ} {φ₀ : G → ℝ}
    (hφ₀ : IsQuasimorphismWith D φ₀) (g : G) :
    |antisymmetricThreeIntQuasimorphism φ₀ g - φ₀ g| ≤ 6 + D :=
  (abs_antisymmetricThreeIntQuasimorphism_sub_le_three_add hφ₀ g).trans (by linarith)

/-- `antisymmetricThreeIntQuasimorphism φ₀` is a quasimorphism whenever `φ₀` is. -/
theorem isQuasimorphism_antisymmetricThreeIntQuasimorphism {G : Type*} [Group G] {φ₀ : G → ℝ}
    (hφ₀ : IsQuasimorphism φ₀) : IsQuasimorphism (antisymmetricThreeIntQuasimorphism φ₀) :=
  let ⟨_, hD⟩ := hφ₀
  (isQuasimorphismWith_of_abs_sub_le hD
    (abs_antisymmetricThreeIntQuasimorphism_sub_le hD)).isQuasimorphism

/-- Bundled normalized map for `antisymmetricThreeIntQuasimorphism φ₀`. -/
noncomputable def NormalizedMap.antisymmetricThreeInt {G : Type*} [InvOneClass G] (φ₀ : G → ℝ) :
    NormalizedMap G :=
  ⟨antisymmetricThreeIntQuasimorphism φ₀, antisymmetricThreeIntQuasimorphism_one φ₀⟩

@[simp, grind =]
theorem NormalizedMap.antisymmetricThreeInt_apply {G : Type*} [InvOneClass G]
    (φ₀ : G → ℝ) (g : G) :
    NormalizedMap.antisymmetricThreeInt φ₀ g = antisymmetricThreeIntQuasimorphism φ₀ g := rfl

end AntisymmetricDiscretization

section CohomologicalTriviality

variable {G : Type*} [Group G]

/-- A function `φ : G → ℝ` is cohomologically trivial if it lies at bounded supremum distance from
an additive group homomorphism `Additive G →+ ℝ`. -/
def IsCohomologicallyTrivial (φ : G → ℝ) : Prop :=
  ∃ (ψ : Additive G →+ ℝ) (C : ℝ), ∀ g : G, |φ g - ψ (Additive.ofMul g)| ≤ C

/-- Definitional unfolding of `Group.IsCohomologicallyTrivial`. -/
theorem isCohomologicallyTrivial_def (φ : G → ℝ) :
    IsCohomologicallyTrivial φ =
      ∃ (ψ : Additive G →+ ℝ) (C : ℝ), ∀ g : G, |φ g - ψ (Additive.ofMul g)| ≤ C := rfl

/-- Characterization of `Group.IsCohomologicallyTrivial`. -/
@[simp, grind =]
theorem isCohomologicallyTrivial_iff {φ : G → ℝ} :
    IsCohomologicallyTrivial φ ↔
      ∃ (ψ : Additive G →+ ℝ) (C : ℝ), ∀ g : G, |φ g - ψ (Additive.ofMul g)| ≤ C := Iff.rfl

/-- Every additive group homomorphism `Additive G →+ ℝ` is cohomologically trivial. -/
theorem isCohomologicallyTrivial_of_addMonoidHom (ψ : Additive G →+ ℝ) :
    IsCohomologicallyTrivial (fun g : G ↦ ψ (Additive.ofMul g)) :=
  ⟨ψ, 0, fun g ↦ by simp⟩

/-- Cohomological triviality is preserved under bounded supremum perturbations. -/
theorem IsCohomologicallyTrivial.of_abs_sub_le {φ₁ φ₂ : G → ℝ} {B : ℝ}
    (hB : ∀ g : G, |φ₁ g - φ₂ g| ≤ B) (h₁ : IsCohomologicallyTrivial φ₁) :
    IsCohomologicallyTrivial φ₂ := by
  obtain ⟨ψ, C, hC⟩ := h₁
  refine ⟨ψ, B + C, fun g ↦ ?_⟩
  have heq : φ₂ g - ψ (Additive.ofMul g) =
      (φ₁ g - ψ (Additive.ofMul g)) - (φ₁ g - φ₂ g) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [hC g, hB g])

/-- Two functions at bounded supremum distance are simultaneously cohomologically trivial or
non-trivial. -/
theorem isCohomologicallyTrivial_congr_of_abs_sub_le {φ₁ φ₂ : G → ℝ} {B : ℝ}
    (hB : ∀ g : G, |φ₁ g - φ₂ g| ≤ B) :
    IsCohomologicallyTrivial φ₁ ↔ IsCohomologicallyTrivial φ₂ :=
  ⟨IsCohomologicallyTrivial.of_abs_sub_le hB,
    IsCohomologicallyTrivial.of_abs_sub_le fun g ↦ by rw [abs_sub_comm]; exact hB g⟩

/-- Every cohomologically trivial function is a quasimorphism. -/
theorem IsCohomologicallyTrivial.isQuasimorphism {φ : G → ℝ} (hφ : IsCohomologicallyTrivial φ) :
    IsQuasimorphism φ := by
  obtain ⟨ψ, C, hC⟩ := hφ
  have hhom :=
    (isHomogeneousQuasimorphism_of_addMonoidHom ψ).1.1.isQuasimorphismWith_quasimorphismDefect
  exact (isQuasimorphismWith_of_abs_sub_le hhom hC).isQuasimorphism

/-- A quasimorphism `φ : G → ℝ` is cohomologically trivial if and only if its homogenization
`homogenizeQuasimorphism φ` is an additive group homomorphism `(G, ·) → (ℝ, +)`. -/
theorem IsQuasimorphism.isCohomologicallyTrivial_iff_forall_homogenizeQuasimorphism_mul
    {φ : G → ℝ} (hφ : IsQuasimorphism φ) :
    IsCohomologicallyTrivial φ ↔
      ∀ x y : G, homogenizeQuasimorphism φ (x * y) =
        homogenizeQuasimorphism φ x + homogenizeQuasimorphism φ y := by
  refine ⟨?_, fun hmul ↦ ⟨addMonoidHomOfMapMul (homogenizeQuasimorphism φ) hmul,
    quasimorphismDefect φ, fun g ↦ by
      rw [addMonoidHomOfMapMul_apply, abs_sub_comm]
      exact hφ.abs_homogenizeQuasimorphism_sub_le g⟩⟩
  rintro ⟨ψ, C, hC⟩
  have hψ_hqm : IsHomogeneousQuasimorphism (fun g : G ↦ ψ (Additive.ofMul g)) :=
    (isHomogeneousQuasimorphism_of_addMonoidHom ψ).1
  have heq : (fun g : G ↦ ψ (Additive.ofMul g)) = homogenizeQuasimorphism φ :=
    (hφ.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism hψ_hqm).mp
      ⟨C, fun g ↦ by rw [abs_sub_comm]; exact hC g⟩
  intro x y
  have hx := congrFun heq (x * y)
  have hy := congrFun heq x
  have hz := congrFun heq y
  rw [← hx, ← hy, ← hz, ofMul_mul, map_add]

end CohomologicalTriviality

section HullDefinition

variable {G : Type*} [Group G]

/-- The dynamical hull `quasimorphismHull φ₀ = closure (MulAction.orbit G φ₀)` in
`NormalizedMap G`. -/
def quasimorphismHull (φ₀ : NormalizedMap G) : Set (NormalizedMap G) :=
  closure (MulAction.orbit G φ₀)

/-- Definitional unfolding of `Group.quasimorphismHull`. -/
theorem quasimorphismHull_def (φ₀ : NormalizedMap G) :
    quasimorphismHull φ₀ = closure (MulAction.orbit G φ₀) := rfl

/-- Membership characterization in `Group.quasimorphismHull`. -/
@[grind =]
theorem mem_quasimorphismHull_iff (φ₀ φ : NormalizedMap G) :
    φ ∈ quasimorphismHull φ₀ ↔ φ ∈ closure (MulAction.orbit G φ₀) := Iff.rfl

/-- `quasimorphismHull φ₀` is closed in `NormalizedMap G`. -/
theorem isClosed_quasimorphismHull (φ₀ : NormalizedMap G) :
    IsClosed (quasimorphismHull φ₀) := isClosed_closure

/-- Every normalized map `φ₀` belongs to its own dynamical hull `quasimorphismHull φ₀`. -/
@[simp, grind .]
theorem self_mem_quasimorphismHull (φ₀ : NormalizedMap G) : φ₀ ∈ quasimorphismHull φ₀ :=
  subset_closure (MulAction.mem_orbit_self φ₀)

/-- The dynamical hull `quasimorphismHull φ₀` is invariant under the left `G`-action. -/
theorem smul_mem_quasimorphismHull (φ₀ : NormalizedMap G) (g : G) {φ : NormalizedMap G}
    (hφ : φ ∈ quasimorphismHull φ₀) : g • φ ∈ quasimorphismHull φ₀ := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (NormalizedMap.continuous_smul_left g) ⟨φ, hφ, rfl⟩)
  rintro _ ⟨ψ, ⟨x, rfl⟩, rfl⟩
  dsimp only
  rw [← mul_smul]
  exact MulAction.mem_orbit _ _

/-- The dynamical hull of `φ₀ : NormalizedMap G` as a compact metrizable `G`-space. -/
abbrev QuasimorphismHull (φ₀ : NormalizedMap G) : Type _ := quasimorphismHull φ₀

instance instInhabitedQuasimorphismHull (φ₀ : NormalizedMap G) : Inhabited (QuasimorphismHull φ₀) :=
  ⟨⟨φ₀, self_mem_quasimorphismHull φ₀⟩⟩

instance instSMulQuasimorphismHull (φ₀ : NormalizedMap G) : SMul G (QuasimorphismHull φ₀) where
  smul g x := ⟨g • x.1, smul_mem_quasimorphismHull φ₀ g x.2⟩

@[simp, grind =]
theorem coe_smul_quasimorphismHull (φ₀ : NormalizedMap G) (g : G) (x : QuasimorphismHull φ₀) :
    ((g • x : QuasimorphismHull φ₀) : NormalizedMap G) = g • (x : NormalizedMap G) := rfl

instance instMulActionQuasimorphismHull (φ₀ : NormalizedMap G) :
    MulAction G (QuasimorphismHull φ₀) where
  one_smul x := Subtype.ext (by simp)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

instance instContinuousSMulQuasimorphismHull [TopologicalSpace G] [DiscreteTopology G]
    (φ₀ : NormalizedMap G) : ContinuousSMul G (QuasimorphismHull φ₀) where
  continuous_smul := by
    have h : (Subtype.val ∘ fun p : G × QuasimorphismHull φ₀ ↦ p.1 • p.2) =
        (fun p : G × NormalizedMap G ↦ p.1 • p.2) ∘ Prod.map id Subtype.val := rfl
    rw [IsInducing.subtypeVal.continuous_iff, h]
    exact continuous_smul.comp (continuous_id.prodMap continuous_subtype_val)

instance instMeasurableConstSMulQuasimorphismHull (φ₀ : NormalizedMap G)
    [MeasurableSpace (QuasimorphismHull φ₀)] [BorelSpace (QuasimorphismHull φ₀)] :
    MeasurableConstSMul G (QuasimorphismHull φ₀) where
  measurable_const_smul g :=
    ((NormalizedMap.continuous_smul_left g).subtype_map
      (fun _ hx ↦ smul_mem_quasimorphismHull φ₀ g hx)).measurable

/-- Uniform supremum bound on the hull: if `IsQuasimorphismWith D φ₀`, then every
`φ ∈ quasimorphismHull φ₀` satisfies `|φ g - φ₀ g| ≤ D` for all `g : G`. -/
theorem abs_sub_le_of_mem_quasimorphismHull {D : ℝ} {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphismWith D (φ₀ : G → ℝ)) {φ : NormalizedMap G}
    (hφ : φ ∈ quasimorphismHull φ₀) (g : G) :
    |φ g - φ₀ g| ≤ D := by
  let S : Set (NormalizedMap G) := (fun ψ : NormalizedMap G ↦ ψ g) ⁻¹' Metric.closedBall (φ₀ g) D
  have hS_closed : IsClosed S :=
    Metric.isClosed_closedBall.preimage (NormalizedMap.continuous_eval g)
  have horb : MulAction.orbit G φ₀ ⊆ S := by
    rintro _ ⟨x, rfl⟩
    simp only [S, mem_preimage, Metric.mem_closedBall, Real.dist_eq, NormalizedMap.smul_apply]
    rw [sub_right_comm]
    exact hφ₀.2 g x
  have hmem : φ ∈ S := hS_closed.closure_subset_iff.mpr horb hφ
  simpa [S, Metric.mem_closedBall, Real.dist_eq] using hmem

/-- Uniform defect bound on the hull: if `IsQuasimorphismWith D φ₀`, then every
`φ ∈ quasimorphismHull φ₀` is a `(2 * D)`-quasimorphism. -/
theorem isQuasimorphismWith_two_mul_of_mem_quasimorphismHull {D : ℝ} {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphismWith D (φ₀ : G → ℝ)) {φ : NormalizedMap G}
    (hφ : φ ∈ quasimorphismHull φ₀) :
    IsQuasimorphismWith (2 * D) (φ : G → ℝ) := by
  refine ⟨by linarith [hφ₀.1], fun g h ↦ ?_⟩
  let S : Set (NormalizedMap G) :=
    (fun ψ : NormalizedMap G ↦ ψ (g * h) - ψ g - ψ h) ⁻¹' Metric.closedBall 0 (2 * D)
  have hcont : Continuous (fun ψ : NormalizedMap G ↦ ψ (g * h) - ψ g - ψ h) :=
    ((NormalizedMap.continuous_eval (g * h)).sub (NormalizedMap.continuous_eval g)).sub
      (NormalizedMap.continuous_eval h)
  have hS_closed : IsClosed S := Metric.isClosed_closedBall.preimage hcont
  have horb : MulAction.orbit G φ₀ ⊆ S := by
    rintro _ ⟨x, rfl⟩
    simp only [S, mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      NormalizedMap.smul_apply]
    have heq : (φ₀ (g * h * x) - φ₀ x) - (φ₀ (g * x) - φ₀ x) - (φ₀ (h * x) - φ₀ x) =
        (φ₀ (g * (h * x)) - φ₀ g - φ₀ (h * x)) - (φ₀ (g * x) - φ₀ g - φ₀ x) := by
      rw [mul_assoc]; ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hφ₀.2 g (h * x), hφ₀.2 g x])
  have hmem : φ ∈ S := hS_closed.closure_subset_iff.mpr horb hφ
  simpa [S, Metric.mem_closedBall, Real.dist_eq] using hmem

/-- Every element of `quasimorphismHull φ₀` is a quasimorphism whenever `φ₀` is. -/
theorem isQuasimorphism_of_mem_quasimorphismHull {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphism (φ₀ : G → ℝ)) {φ : NormalizedMap G}
    (hφ : φ ∈ quasimorphismHull φ₀) :
    IsQuasimorphism (φ : G → ℝ) :=
  let ⟨_, hD⟩ := hφ₀
  (isQuasimorphismWith_two_mul_of_mem_quasimorphismHull hD hφ).isQuasimorphism

/-- Compactness of `quasimorphismHull φ₀` via Tychonoff's product of closed balls. -/
theorem isCompact_quasimorphismHull {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphism (φ₀ : G → ℝ)) :
    IsCompact (quasimorphismHull φ₀) := by
  obtain ⟨D, hD⟩ := hφ₀
  let B : Set (G → ℝ) := Set.univ.pi fun g : G ↦ Metric.closedBall (φ₀ g) D
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun g ↦ isCompact_closedBall (φ₀ g) D
  have himg_closed : IsClosed ((DFunLike.coe : NormalizedMap G → G → ℝ) '' quasimorphismHull φ₀) :=
    NormalizedMap.isClosedEmbedding_coe.isClosedMap _ (isClosed_quasimorphismHull φ₀)
  have himg_sub : ((DFunLike.coe : NormalizedMap G → G → ℝ) '' quasimorphismHull φ₀) ⊆ B := by
    rintro _ ⟨φ, hφ, rfl⟩ g _
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_sub_le_of_mem_quasimorphismHull hD hφ g
  exact NormalizedMap.isInducing_coe.isCompact_iff.mpr
    (hB_compact.of_isClosed_subset himg_closed himg_sub)

/-- `CompactSpace (QuasimorphismHull φ₀)` whenever `φ₀` is a quasimorphism. -/
theorem compactSpace_quasimorphismHull {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphism (φ₀ : G → ℝ)) :
    CompactSpace (QuasimorphismHull φ₀) :=
  isCompact_iff_compactSpace.mp (isCompact_quasimorphismHull hφ₀)

instance instCompactSpaceQuasimorphismHull {φ₀ : NormalizedMap G}
    [Fact (IsQuasimorphism (φ₀ : G → ℝ))] :
    CompactSpace (QuasimorphismHull φ₀) :=
  compactSpace_quasimorphismHull Fact.out

/-- Second countability of `QuasimorphismHull φ₀` when `G` is countable. -/
theorem secondCountableTopology_quasimorphismHull [Countable G] (φ₀ : NormalizedMap G) :
    SecondCountableTopology (QuasimorphismHull φ₀) :=
  inferInstance

/-- Metrizability of `QuasimorphismHull φ₀` when `G` is countable. -/
theorem metrizableSpace_quasimorphismHull [Countable G] (φ₀ : NormalizedMap G) :
    TopologicalSpace.MetrizableSpace (QuasimorphismHull φ₀) :=
  inferInstance

/-- No Borel probability measure on `QuasimorphismHull φ₀` can be `G`-invariant when `φ₀` is a
cohomologically non-trivial quasimorphism. -/
theorem not_smulInvariant_probabilityMeasure_quasimorphismHull {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphism (φ₀ : G → ℝ))
    (hnt : ¬ IsCohomologicallyTrivial (φ₀ : G → ℝ))
    [MeasurableSpace (QuasimorphismHull φ₀)]
    [BorelSpace (QuasimorphismHull φ₀)]
    (μ : Measure (QuasimorphismHull φ₀))
    [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G (QuasimorphismHull φ₀) μ] :
    False := by
  obtain ⟨D, hD⟩ := hφ₀
  let ψ : G → ℝ := fun g ↦ ∫ x : QuasimorphismHull φ₀, x.1 g ∂μ
  have hint : ∀ g : G, Integrable (fun x : QuasimorphismHull φ₀ ↦ x.1 g) μ := fun g ↦ by
    have hcont : Continuous (fun x : QuasimorphismHull φ₀ ↦ x.1 g) :=
      (NormalizedMap.continuous_eval g).comp continuous_subtype_val
    refine Integrable.of_bound hcont.aestronglyMeasurable (|φ₀ g| + D)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsub := abs_sub_le_of_mem_quasimorphismHull hD x.2 g
    have heq : x.1 g = (x.1 g - φ₀ g) + φ₀ g := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  have hmul : ∀ g₁ g₂ : G, ψ (g₁ * g₂) = ψ g₁ + ψ g₂ := fun g₁ g₂ ↦ by
    have hint_smul : Integrable (fun x : QuasimorphismHull φ₀ ↦ (g₂ • x).1 g₁) μ := by
      have hcont : Continuous (fun x : QuasimorphismHull φ₀ ↦ (g₂ • x).1 g₁) :=
        (NormalizedMap.continuous_eval g₁).comp
          ((NormalizedMap.continuous_smul_left g₂).comp continuous_subtype_val)
      refine Integrable.of_bound hcont.aestronglyMeasurable ((|φ₀ (g₁ * g₂)| + D) + (|φ₀ g₂| + D))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, coe_smul_quasimorphismHull, NormalizedMap.smul_apply]
      have h1 := abs_sub_le_of_mem_quasimorphismHull hD x.2 (g₁ * g₂)
      have h2 := abs_sub_le_of_mem_quasimorphismHull hD x.2 g₂
      have heq : x.1 (g₁ * g₂) - x.1 g₂ =
          (x.1 (g₁ * g₂) - φ₀ (g₁ * g₂)) + φ₀ (g₁ * g₂) - ((x.1 g₂ - φ₀ g₂) + φ₀ g₂) := by ring
      rw [heq]
      exact (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith)))
    have hintegrand :
        (fun x : QuasimorphismHull φ₀ ↦ x.1 (g₁ * g₂)) =
          (fun x : QuasimorphismHull φ₀ ↦ (g₂ • x).1 g₁ + x.1 g₂) := by
      ext x
      exact evalCocycle_mul g₁ g₂ x.1
    change ∫ x : QuasimorphismHull φ₀, x.1 (g₁ * g₂) ∂μ =
      (∫ x : QuasimorphismHull φ₀, x.1 g₁ ∂μ) + (∫ x : QuasimorphismHull φ₀, x.1 g₂ ∂μ)
    rw [hintegrand, integral_add hint_smul (hint g₂),
      integral_smul_eq_self (fun x : QuasimorphismHull φ₀ ↦ x.1 g₁)]
  let Φ : Additive G →+ ℝ := addMonoidHomOfMapMul ψ hmul
  have hbound : ∀ g : G, |φ₀ g - Φ (Additive.ofMul g)| ≤ D := fun g ↦ by
    rw [addMonoidHomOfMapMul_apply]
    have hconst : ∫ _ : QuasimorphismHull φ₀, φ₀ g ∂μ = φ₀ g := by
      simp [integral_const]
    have hsub_int :
        ∫ x : QuasimorphismHull φ₀, (φ₀ g - x.1 g) ∂μ =
          (∫ _ : QuasimorphismHull φ₀, φ₀ g ∂μ) - (∫ x : QuasimorphismHull φ₀, x.1 g ∂μ) :=
      integral_sub (integrable_const (φ₀ g)) (hint g)
    have hdiff : φ₀ g - ψ g = ∫ x : QuasimorphismHull φ₀, (φ₀ g - x.1 g) ∂μ := by
      rw [hsub_int, hconst]
    rw [hdiff, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x : QuasimorphismHull φ₀, ‖φ₀ g - x.1 g‖ ∂μ ≤
        ∫ _ : QuasimorphismHull φ₀, D ∂μ := by
      refine integral_mono ((integrable_const (φ₀ g)).sub (hint g)).norm (integrable_const D)
        fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_sub_le_of_mem_quasimorphismHull hD x.2 g
    have hconstD : ∫ _ : QuasimorphismHull φ₀, D ∂μ = D := by
      simp [integral_const]
    exact hmono.trans_eq hconstD
  exact hnt ⟨Φ, D, hbound⟩

/-- Non-existence of a `G`-invariant Borel probability measure on `QuasimorphismHull φ₀` when `φ₀`
is a cohomologically non-trivial quasimorphism. -/
theorem not_exists_smulInvariant_probabilityMeasure_quasimorphismHull {φ₀ : NormalizedMap G}
    (hφ₀ : IsQuasimorphism (φ₀ : G → ℝ))
    (hnt : ¬ IsCohomologicallyTrivial (φ₀ : G → ℝ))
    [MeasurableSpace (QuasimorphismHull φ₀)]
    [BorelSpace (QuasimorphismHull φ₀)] :
    ¬ ∃ μ : Measure (QuasimorphismHull φ₀),
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (QuasimorphismHull φ₀) μ :=
  fun ⟨μ, _, _⟩ ↦ not_smulInvariant_probabilityMeasure_quasimorphismHull hφ₀ hnt μ

end HullDefinition

section JointHullHomeomorphism

variable {G : Type*} [Group G]

/-- The joint dynamical hull `closure (MulAction.orbit G (φ₁, φ₂))` in
`NormalizedMap G × NormalizedMap G`. -/
def jointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) : Set (NormalizedMap G × NormalizedMap G) :=
  closure (MulAction.orbit G (φ₁, φ₂))

/-- Definitional unfolding of `Group.jointQuasimorphismHull`. -/
theorem jointQuasimorphismHull_def (φ₁ φ₂ : NormalizedMap G) :
    jointQuasimorphismHull φ₁ φ₂ = closure (MulAction.orbit G (φ₁, φ₂)) := rfl

/-- Membership characterization in `Group.jointQuasimorphismHull`. -/
@[grind =]
theorem mem_jointQuasimorphismHull_iff (φ₁ φ₂ : NormalizedMap G)
    (p : NormalizedMap G × NormalizedMap G) :
    p ∈ jointQuasimorphismHull φ₁ φ₂ ↔ p ∈ closure (MulAction.orbit G (φ₁, φ₂)) := Iff.rfl

/-- `(φ₁, φ₂)` belongs to `jointQuasimorphismHull φ₁ φ₂`. -/
@[simp, grind .]
theorem self_mem_jointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) :
    (φ₁, φ₂) ∈ jointQuasimorphismHull φ₁ φ₂ :=
  subset_closure (MulAction.mem_orbit_self (φ₁, φ₂))

private theorem continuous_smul_prod_left (g : G) :
    Continuous (fun p : NormalizedMap G × NormalizedMap G ↦ g • p) :=
  ((NormalizedMap.continuous_smul_left g).comp continuous_fst).prodMk
    ((NormalizedMap.continuous_smul_left g).comp continuous_snd)

/-- `jointQuasimorphismHull φ₁ φ₂` is invariant under the diagonal `G`-action. -/
theorem smul_mem_jointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) (g : G)
    {p : NormalizedMap G × NormalizedMap G} (hp : p ∈ jointQuasimorphismHull φ₁ φ₂) :
    g • p ∈ jointQuasimorphismHull φ₁ φ₂ := by
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_smul_prod_left g)
    ⟨p, hp, rfl⟩)
  rintro _ ⟨q, ⟨x, rfl⟩, rfl⟩
  dsimp only
  rw [← mul_smul]
  exact MulAction.mem_orbit _ _

/-- The joint dynamical hull of `(φ₁, φ₂)` as a subtype of `NormalizedMap G × NormalizedMap G`. -/
abbrev JointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) : Type _ :=
  jointQuasimorphismHull φ₁ φ₂

instance instInhabitedJointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) :
    Inhabited (JointQuasimorphismHull φ₁ φ₂) :=
  ⟨⟨(φ₁, φ₂), self_mem_jointQuasimorphismHull φ₁ φ₂⟩⟩

instance instSMulJointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) :
    SMul G (JointQuasimorphismHull φ₁ φ₂) where
  smul g x := ⟨g • x.1, smul_mem_jointQuasimorphismHull φ₁ φ₂ g x.2⟩

@[simp, grind =]
theorem coe_smul_jointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) (g : G)
    (x : JointQuasimorphismHull φ₁ φ₂) :
    ((g • x : JointQuasimorphismHull φ₁ φ₂) : NormalizedMap G × NormalizedMap G) =
      g • (x : NormalizedMap G × NormalizedMap G) := rfl

instance instMulActionJointQuasimorphismHull (φ₁ φ₂ : NormalizedMap G) :
    MulAction G (JointQuasimorphismHull φ₁ φ₂) where
  one_smul x := Subtype.ext (by simp)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

instance instContinuousSMulJointQuasimorphismHull [TopologicalSpace G] [DiscreteTopology G]
    (φ₁ φ₂ : NormalizedMap G) : ContinuousSMul G (JointQuasimorphismHull φ₁ φ₂) where
  continuous_smul := by
    have h : (Subtype.val ∘ fun p : G × JointQuasimorphismHull φ₁ φ₂ ↦ p.1 • p.2) =
        (fun p : G × NormalizedMap G × NormalizedMap G ↦ p.1 • p.2) ∘
          Prod.map id Subtype.val := rfl
    rw [IsInducing.subtypeVal.continuous_iff, h]
    exact continuous_smul.comp (continuous_id.prodMap continuous_subtype_val)

/-- Compactness of `JointQuasimorphismHull φ₁ φ₂` when `φ₁` and `φ₂` are quasimorphisms. -/
theorem compactSpace_jointQuasimorphismHull {φ₁ φ₂ : NormalizedMap G}
    (hφ₁ : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂ : IsQuasimorphism (φ₂ : G → ℝ)) :
    CompactSpace (JointQuasimorphismHull φ₁ φ₂) := by
  let P : Set (NormalizedMap G × NormalizedMap G) := quasimorphismHull φ₁ ×ˢ quasimorphismHull φ₂
  have hP_compact : IsCompact P :=
    (isCompact_quasimorphismHull hφ₁).prod (isCompact_quasimorphismHull hφ₂)
  have horb_sub : MulAction.orbit G (φ₁, φ₂) ⊆ P := by
    rintro _ ⟨g, rfl⟩
    exact ⟨subset_closure (MulAction.mem_orbit φ₁ g), subset_closure (MulAction.mem_orbit φ₂ g)⟩
  have hsub : jointQuasimorphismHull φ₁ φ₂ ⊆ P :=
    ((isClosed_quasimorphismHull φ₁).prod (isClosed_quasimorphismHull φ₂)).closure_subset_iff.mpr
      horb_sub
  exact isCompact_iff_compactSpace.mp (hP_compact.of_isClosed_subset isClosed_closure hsub)

/-- Sum closure: if `(ψ₁, ψ₂)` lies in `jointQuasimorphismHull φ₁ φ₂`, then `ψ₁ + ψ₂` lies in
`quasimorphismHull (φ₁ + φ₂)`. -/
theorem add_mem_quasimorphismHull_of_mem_joint {φ₁ φ₂ : NormalizedMap G}
    {p : NormalizedMap G × NormalizedMap G} (hp : p ∈ jointQuasimorphismHull φ₁ φ₂) :
    p.1 + p.2 ∈ quasimorphismHull (φ₁ + φ₂) := by
  have hcont : Continuous (fun q : NormalizedMap G × NormalizedMap G ↦ q.1 + q.2) :=
    continuous_fst.add continuous_snd
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨p, hp, rfl⟩)
  rintro _ ⟨q, ⟨g, rfl⟩, rfl⟩
  dsimp only
  rw [Prod.smul_mk, ← NormalizedMap.smul_add]
  exact MulAction.mem_orbit _ _

private theorem mem_range_int_mul_of_mem_joint {φ₁ φ₂ : NormalizedMap G} {M : ℝ} (hM : M ≠ 0)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    {p : NormalizedMap G × NormalizedMap G} (hp : p ∈ jointQuasimorphismHull φ₁ φ₂) (h : G) :
    ∃ k : ℤ, p.1 h = M * (k : ℝ) := by
  let S : Set (NormalizedMap G × NormalizedMap G) :=
    (fun q : NormalizedMap G × NormalizedMap G ↦ q.1 h) ⁻¹' Set.range (fun k : ℤ ↦ M * (k : ℝ))
  have hclosed_range : IsClosed (Set.range (fun k : ℤ ↦ M * (k : ℝ))) := by
    have hemb : IsClosedEmbedding (fun k : ℤ ↦ M * (k : ℝ)) := by
      have hmul : IsClosedEmbedding (fun x : ℝ ↦ M * x) :=
        (Homeomorph.mulLeft₀ M hM).isClosedEmbedding
      exact hmul.comp Int.isClosedEmbedding_coe_real
    exact hemb.isClosed_range
  have hS_closed : IsClosed S :=
    hclosed_range.preimage ((NormalizedMap.continuous_eval h).comp continuous_fst)
  have horb : MulAction.orbit G (φ₁, φ₂) ⊆ S := by
    rintro _ ⟨g, rfl⟩
    simp only [S, mem_preimage, Prod.smul_fst, NormalizedMap.smul_apply, mem_range]
    obtain ⟨k₁, hk₁⟩ := hφ₁ (h * g)
    obtain ⟨k₂, hk₂⟩ := hφ₁ g
    exact ⟨k₁ - k₂, by rw [hk₁, hk₂, Int.cast_sub]; ring⟩
  obtain ⟨k, hk⟩ := (hS_closed.closure_subset_iff.mpr horb) hp
  exact ⟨k, hk.symm⟩

private theorem abs_snd_le_of_mem_joint {φ₁ φ₂ : NormalizedMap G} {B : ℝ}
    (hB : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B)
    {p : NormalizedMap G × NormalizedMap G} (hp : p ∈ jointQuasimorphismHull φ₁ φ₂) (h : G) :
    |p.2 h| ≤ B := by
  let S : Set (NormalizedMap G × NormalizedMap G) :=
    (fun q : NormalizedMap G × NormalizedMap G ↦ q.2 h) ⁻¹' Metric.closedBall 0 B
  have hS_closed : IsClosed S :=
    Metric.isClosed_closedBall.preimage ((NormalizedMap.continuous_eval h).comp continuous_snd)
  have horb : MulAction.orbit G (φ₁, φ₂) ⊆ S := by
    rintro _ ⟨g, rfl⟩
    simp only [S, mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      Prod.smul_snd, NormalizedMap.smul_apply]
    exact hB g h
  simpa [S, Metric.mem_closedBall, Real.dist_eq] using hS_closed.closure_subset_iff.mpr horb hp

private theorem fst_eq_of_add_eq_mem_joint {φ₁ φ₂ : NormalizedMap G} {M B : ℝ} (hM : 0 < M)
    (hBM : 2 * B < M) (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B)
    {x y : JointQuasimorphismHull φ₁ φ₂}
    (hxy : x.1.1 + x.1.2 = y.1.1 + y.1.2) (h : G) : x.1.1 h = y.1.1 h := by
  have hsum : x.1.1 h + x.1.2 h = y.1.1 h + y.1.2 h := DFunLike.congr_fun hxy h
  obtain ⟨k₁, hk₁⟩ := mem_range_int_mul_of_mem_joint hM.ne' hφ₁ x.2 h
  obtain ⟨k₂, hk₂⟩ := mem_range_int_mul_of_mem_joint hM.ne' hφ₁ y.2 h
  have hb1 := abs_snd_le_of_mem_joint hφ₂ x.2 h
  have hb2 := abs_snd_le_of_mem_joint hφ₂ y.2 h
  have hdiff : M * ((k₁ - k₂ : ℤ) : ℝ) = y.1.2 h - x.1.2 h := by
    rw [Int.cast_sub, mul_sub, ← hk₁, ← hk₂]; linarith
  have habs : M * |((k₁ - k₂ : ℤ) : ℝ)| < M := by
    have h1 : M * |((k₁ - k₂ : ℤ) : ℝ)| = |M * ((k₁ - k₂ : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos hM]
    rw [h1, hdiff]
    exact (abs_sub _ _).trans_lt (by linarith)
  by_contra hk_ne
  have hk1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h12 ↦ hk_ne (by rw [hk₁, hk₂, h12]))
  nlinarith

/-- Bijectivity of `(ψ₁, ψ₂) ↦ ψ₁ + ψ₂` from `JointQuasimorphismHull φ₁ φ₂` to
`QuasimorphismHull (φ₁ + φ₂)` under discrete-separation bounds. -/
theorem bijective_jointQuasimorphismHullAdd {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ))
    {M B : ℝ} (hM : 0 < M) (hBM : 2 * B < M)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B) :
    Bijective (fun x : JointQuasimorphismHull φ₁ φ₂ ↦
      (⟨x.1.1 + x.1.2, add_mem_quasimorphismHull_of_mem_joint x.2⟩ :
        QuasimorphismHull (φ₁ + φ₂))) := by
  have hc := compactSpace_jointQuasimorphismHull hφ₁_qm hφ₂_qm
  refine ⟨fun x y hxy ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · have hadd : x.1.1 + x.1.2 = y.1.1 + y.1.2 := congrArg Subtype.val hxy
    ext h
    · exact fst_eq_of_add_eq_mem_joint hM hBM hφ₁ hφ₂ hadd h
    · have hfst := fst_eq_of_add_eq_mem_joint hM hBM hφ₁ hφ₂ hadd h
      have hsum : x.1.1 h + x.1.2 h = y.1.1 h + y.1.2 h := DFunLike.congr_fun hadd h
      linarith
  · let g : JointQuasimorphismHull φ₁ φ₂ → NormalizedMap G := fun x ↦ x.1.1 + x.1.2
    have hg_cont : Continuous g :=
      (continuous_fst.comp continuous_subtype_val).add (continuous_snd.comp continuous_subtype_val)
    have himg_closed : IsClosed (Set.range g) := (isCompact_range hg_cont).isClosed
    have horb_sub : MulAction.orbit G (φ₁ + φ₂) ⊆ Set.range g := by
      rintro _ ⟨γ, rfl⟩
      refine ⟨γ • ⟨(φ₁, φ₂), self_mem_jointQuasimorphismHull φ₁ φ₂⟩, ?_⟩
      simp [g, NormalizedMap.smul_add]
    obtain ⟨x, hx⟩ := himg_closed.closure_subset_iff.mpr horb_sub hψ
    exact ⟨x, Subtype.ext hx⟩

/-- **Joint hull equivariant homeomorphism (discrete-separation criterion)**: if `φ₁, φ₂` are
quasimorphisms such that `φ₁` takes values in `M * ℤ` (`M > 0`) and `|φ₂ (h * g) - φ₂ g| ≤ B` with
`2 * B < M`, then `(ψ₁, ψ₂) ↦ ψ₁ + ψ₂` restricts to a `G`-equivariant homeomorphism from
`JointQuasimorphismHull φ₁ φ₂` onto `QuasimorphismHull (φ₁ + φ₂)`. -/
noncomputable def jointQuasimorphismHullHomeomorph {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ))
    {M B : ℝ} (hM : 0 < M) (hBM : 2 * B < M)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B) :
    JointQuasimorphismHull φ₁ φ₂ ≃ₜ QuasimorphismHull (φ₁ + φ₂) :=
  @Continuous.homeoOfEquivCompactToT2
    (JointQuasimorphismHull φ₁ φ₂) (QuasimorphismHull (φ₁ + φ₂)) _ _
    (compactSpace_jointQuasimorphismHull hφ₁_qm hφ₂_qm) inferInstance
    (Equiv.ofBijective _ (bijective_jointQuasimorphismHullAdd hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂))
    (IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_fst.comp continuous_subtype_val).add
        (continuous_snd.comp continuous_subtype_val)))

/-- Pointwise evaluation of `jointQuasimorphismHullHomeomorph`. -/
@[simp, grind =]
theorem jointQuasimorphismHullHomeomorph_apply {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ))
    {M B : ℝ} (hM : 0 < M) (hBM : 2 * B < M)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B)
    (x : JointQuasimorphismHull φ₁ φ₂) :
    (jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂ x : NormalizedMap G) =
      x.1.1 + x.1.2 := rfl

/-- `G`-equivariance of `jointQuasimorphismHullHomeomorph`. -/
@[simp, grind =]
theorem jointQuasimorphismHullHomeomorph_smul {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ))
    {M B : ℝ} (hM : 0 < M) (hBM : 2 * B < M)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B)
    (g : G) (x : JointQuasimorphismHull φ₁ φ₂) :
    jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂ (g • x) =
      g • jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂ x := by
  ext h
  simp [NormalizedMap.smul_add]

/-- `G`-equivariance of `(jointQuasimorphismHullHomeomorph ...).symm`. -/
@[simp, grind =]
theorem jointQuasimorphismHullHomeomorph_symm_smul {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ)) (hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ))
    {M B : ℝ} (hM : 0 < M) (hBM : 2 * B < M)
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = M * (k : ℝ))
    (hφ₂ : ∀ g h : G, |φ₂ (h * g) - φ₂ g| ≤ B)
    (g : G) (y : QuasimorphismHull (φ₁ + φ₂)) :
    (jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂).symm (g • y) =
      g • (jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂).symm y := by
  let e := jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm hM hBM hφ₁ hφ₂
  apply e.injective
  rw [e.apply_symm_apply, jointQuasimorphismHullHomeomorph_smul, e.apply_symm_apply]

/-- Joint hull homeomorphism when `φ₁` takes values in `5 * ℤ` and `φ₂` takes values in
`{-1, 0, 1}`. -/
noncomputable def jointQuasimorphismHullHomeomorphFiveInt {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ))
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = 5 * (k : ℝ))
    (hφ₂ : ∀ g : G, φ₂ g ∈ ({-1, 0, 1} : Set ℝ)) :
    JointQuasimorphismHull φ₁ φ₂ ≃ₜ QuasimorphismHull (φ₁ + φ₂) :=
  have hφ₂_bound : ∀ g : G, |φ₂ g| ≤ 1 := fun g ↦ by
    rcases hφ₂ g with h | h | h <;> rw [h] <;> norm_num
  have hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ) :=
    (isQuasimorphismWith_of_bounded zero_le_one hφ₂_bound).isQuasimorphism
  jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm (M := 5) (B := 2) (by norm_num) (by norm_num) hφ₁
    fun g h ↦ (abs_sub _ _).trans (by linarith [hφ₂_bound (h * g), hφ₂_bound g])

/-- Joint hull homeomorphism when `φ₁` takes values in `3 * ℤ` and `φ₂` takes values in `{0, 1}`. -/
noncomputable def jointQuasimorphismHullHomeomorphThreeIntZeroOne {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ))
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = 3 * (k : ℝ))
    (hφ₂ : ∀ g : G, φ₂ g ∈ ({0, 1} : Set ℝ)) :
    JointQuasimorphismHull φ₁ φ₂ ≃ₜ QuasimorphismHull (φ₁ + φ₂) :=
  have hφ₂_bound : ∀ g : G, |φ₂ g| ≤ 1 := fun g ↦ by
    rcases hφ₂ g with h | h <;> rw [h] <;> norm_num
  have hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ) :=
    (isQuasimorphismWith_of_bounded zero_le_one hφ₂_bound).isQuasimorphism
  jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm (M := 3) (B := 1) (by norm_num) (by norm_num) hφ₁
    fun g h ↦ by
      rcases hφ₂ (h * g) with h1 | h1 <;> rcases hφ₂ g with h2 | h2 <;>
        rw [h1, h2] <;> norm_num

/-- Joint hull homeomorphism when `φ₁` takes values in `3 * ℤ`, `φ₂` takes values in `{-1, 0, 1}`,
and `φ₂` has oscillation `|φ₂ x - φ₂ y| ≤ 1` for all `x, y : G`. -/
noncomputable def jointQuasimorphismHullHomeomorphThreeIntOfOscLeOne {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ))
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = 3 * (k : ℝ))
    (hφ₂ : ∀ g : G, φ₂ g ∈ ({-1, 0, 1} : Set ℝ))
    (hosc : ∀ x y : G, |φ₂ x - φ₂ y| ≤ 1) :
    JointQuasimorphismHull φ₁ φ₂ ≃ₜ QuasimorphismHull (φ₁ + φ₂) :=
  have hφ₂_bound : ∀ g : G, |φ₂ g| ≤ 1 := fun g ↦ by
    rcases hφ₂ g with h | h | h <;> rw [h] <;> norm_num
  have hφ₂_qm : IsQuasimorphism (φ₂ : G → ℝ) :=
    (isQuasimorphismWith_of_bounded zero_le_one hφ₂_bound).isQuasimorphism
  jointQuasimorphismHullHomeomorph hφ₁_qm hφ₂_qm (M := 3) (B := 1) (by norm_num) (by norm_num) hφ₁
    fun g h ↦ hosc (h * g) g

/-- Joint hull homeomorphism when `φ₁` takes values in `3 * ℤ` and `φ₂(g) = f(g) - f(1)` is the
coboundary of a `{0, 1}`-valued map `f : G → ℝ` (so `φ₂` takes values in `{-1, 0, 1}` with
shift-oscillation `≤ 1`). -/
noncomputable def jointQuasimorphismHullHomeomorphThreeIntCoboundary {φ₁ φ₂ : NormalizedMap G}
    (hφ₁_qm : IsQuasimorphism (φ₁ : G → ℝ))
    (hφ₁ : ∀ g : G, ∃ k : ℤ, φ₁ g = 3 * (k : ℝ))
    {f : G → ℝ} (hf : ∀ g : G, f g ∈ ({0, 1} : Set ℝ))
    (hφ₂ : ∀ g : G, φ₂ g = f g - f 1) :
    JointQuasimorphismHull φ₁ φ₂ ≃ₜ QuasimorphismHull (φ₁ + φ₂) :=
  jointQuasimorphismHullHomeomorphThreeIntOfOscLeOne hφ₁_qm hφ₁
    (fun g ↦ by
      rw [hφ₂ g]
      rcases hf g with hg | hg <;> rcases hf 1 with h1 | h1 <;>
        rw [hg, h1] <;> norm_num)
    (fun x y ↦ by
      rw [hφ₂ x, hφ₂ y, sub_sub_sub_cancel_right]
      rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
        rw [hx, hy] <;> norm_num)

end JointHullHomeomorphism

section Witnesses

private def witnessBlockA (k : ℕ) : ℤ := 10 * ((k : ℤ) + 1) ^ 2

private def witnessBlockB (k : ℕ) : ℤ := 10 * ((k : ℤ) + 1) ^ 2 + 5 * ((k : ℤ) + 1)

private noncomputable def witnessPhi1Fun (n : ℤ) : ℝ := by
  classical
  exact if ∃ k : ℕ, (n ≠ witnessBlockA k ∧ |n - witnessBlockA k| ≤ (k : ℤ) + 1) ∨
      |n - witnessBlockB k| ≤ (k : ℤ) + 1 then 3 else 0

private noncomputable def witnessPhi2Fun (n : ℤ) : ℝ := by
  classical
  exact if ∃ k : ℕ, n = witnessBlockA k then 1
    else if ∃ k : ℕ, n = witnessBlockB k then -1
    else if ∃ k : ℕ, n ≠ witnessBlockB k ∧ |n - witnessBlockB k| ≤ (k : ℤ) + 1 then 1
    else 0

private lemma witness_disjoint_A_B (n : ℤ) (k m : ℕ)
    (h1 : |n - witnessBlockA k| ≤ (k : ℤ) + 1)
    (h2 : |n - witnessBlockB m| ≤ (m : ℤ) + 1) : False := by
  dsimp only [witnessBlockA, witnessBlockB] at h1 h2
  rw [abs_le] at h1 h2
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · have hkm' : (k : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hkm
    nlinarith
  · omega
  · have hmk' : (m : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hmk
    nlinarith

private lemma witness_disjoint_A_A (n : ℤ) {k m : ℕ} (hkm : k ≠ m)
    (h1 : |n - witnessBlockA k| ≤ (k : ℤ) + 1)
    (h2 : |n - witnessBlockA m| ≤ (m : ℤ) + 1) : False := by
  wlog hlt : k < m generalizing k m
  · exact this hkm.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)
  dsimp only [witnessBlockA] at h1 h2
  rw [abs_le] at h1 h2
  have hkm' : (k : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hlt
  nlinarith

private lemma witness_disjoint_B_B (n : ℤ) {k m : ℕ} (hkm : k ≠ m)
    (h1 : |n - witnessBlockB k| ≤ (k : ℤ) + 1)
    (h2 : |n - witnessBlockB m| ≤ (m : ℤ) + 1) : False := by
  wlog hlt : k < m generalizing k m
  · exact this hkm.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)
  dsimp only [witnessBlockB] at h1 h2
  rw [abs_le] at h1 h2
  have hkm' : (k : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hlt
  nlinarith

private lemma witnessPhi1Fun_eq_three {n : ℤ}
    (h : ∃ k : ℕ, (n ≠ witnessBlockA k ∧ |n - witnessBlockA k| ≤ (k : ℤ) + 1) ∨
      |n - witnessBlockB k| ≤ (k : ℤ) + 1) : witnessPhi1Fun n = 3 := by
  classical
  dsimp only [witnessPhi1Fun]; split_ifs; rfl

private lemma witnessPhi1Fun_eq_zero {n : ℤ}
    (h : ¬ ∃ k : ℕ, (n ≠ witnessBlockA k ∧ |n - witnessBlockA k| ≤ (k : ℤ) + 1) ∨
      |n - witnessBlockB k| ≤ (k : ℤ) + 1) : witnessPhi1Fun n = 0 := by
  classical
  dsimp only [witnessPhi1Fun]; split_ifs; rfl

private lemma witnessPhi2Fun_eq_one_A {n : ℤ} (h : ∃ k : ℕ, n = witnessBlockA k) :
    witnessPhi2Fun n = 1 := by
  classical
  dsimp only [witnessPhi2Fun]; split_ifs; rfl

private lemma witnessPhi2Fun_eq_neg_one_B {n : ℤ} (hA : ¬ ∃ k : ℕ, n = witnessBlockA k)
    (hB : ∃ k : ℕ, n = witnessBlockB k) : witnessPhi2Fun n = -1 := by
  classical
  dsimp only [witnessPhi2Fun]; split_ifs; rfl

private lemma witnessPhi2Fun_eq_one_B_off {n : ℤ} (hA : ¬ ∃ k : ℕ, n = witnessBlockA k)
    (hB : ¬ ∃ k : ℕ, n = witnessBlockB k)
    (hB' : ∃ k : ℕ, n ≠ witnessBlockB k ∧ |n - witnessBlockB k| ≤ (k : ℤ) + 1) :
    witnessPhi2Fun n = 1 := by
  classical
  dsimp only [witnessPhi2Fun]; split_ifs; rfl

private lemma witnessPhi2Fun_eq_zero {n : ℤ} (hA : ¬ ∃ k : ℕ, n = witnessBlockA k)
    (hB : ¬ ∃ k : ℕ, n = witnessBlockB k)
    (hB' : ¬ ∃ k : ℕ, n ≠ witnessBlockB k ∧ |n - witnessBlockB k| ≤ (k : ℤ) + 1) :
    witnessPhi2Fun n = 0 := by
  classical
  dsimp only [witnessPhi2Fun]; split_ifs; rfl

private lemma mem_closure_range_of_eventually_eq {G : Type*} [One G]
    (p : ℕ → NormalizedMap G × NormalizedMap G) (ψ : NormalizedMap G × NormalizedMap G)
    (h1 : ∀ g : G, ∃ N : ℕ, ∀ k ≥ N, (p k).1 g = ψ.1 g)
    (h2 : ∀ g : G, ∃ N : ℕ, ∀ k ≥ N, (p k).2 g = ψ.2 g) :
    ψ ∈ closure (Set.range p) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_prod_eq, mem_prod_iff] at hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hU
  rw [NormalizedMap.isInducing_coe.nhds_eq_comap, Filter.mem_comap] at hU₁ hU₂
  obtain ⟨V₁, hV₁, hV₁sub⟩ := hU₁
  obtain ⟨V₂, hV₂, hV₂sub⟩ := hU₂
  rw [nhds_pi, Filter.mem_pi] at hV₁ hV₂
  obtain ⟨I₁, hI₁, t₁, ht₁, hI₁sub⟩ := hV₁
  obtain ⟨I₂, hI₂, t₂, ht₂, hI₂sub⟩ := hV₂
  choose N₁ hN₁ using h1
  choose N₂ hN₂ using h2
  let K : ℕ := (hI₁.toFinset.sup N₁) ⊔ (hI₂.toFinset.sup N₂)
  refine ⟨p K, hUsub (mk_mem_prod
    (hV₁sub (hI₁sub fun g hg ↦ ?_)) (hV₂sub (hI₂sub fun g hg ↦ ?_))), ⟨K, rfl⟩⟩
  · rw [hN₁ g K (le_trans (Finset.le_sup (hI₁.mem_toFinset.mpr hg)) le_sup_left)]
    exact mem_of_mem_nhds (ht₁ g)
  · rw [hN₂ g K (le_trans (Finset.le_sup (hI₂.mem_toFinset.mpr hg)) le_sup_right)]
    exact mem_of_mem_nhds (ht₂ g)

/-- Sharpness witness for `3 * ℤ` and `{-1, 0, 1}`: on `Multiplicative ℤ`, there exist bounded
normalized quasimorphisms `φ₁` (taking values in `3 * ℤ`) and `φ₂` (taking values in `{-1, 0, 1}`)
such that the sum map `(ψ₁, ψ₂) ↦ ψ₁ + ψ₂` is not injective on `JointQuasimorphismHull φ₁ φ₂`. -/
theorem exists_not_injective_add_jointQuasimorphismHull_three_int :
    ∃ (φ₁ φ₂ : NormalizedMap (Multiplicative ℤ)),
      IsQuasimorphism (φ₁ : Multiplicative ℤ → ℝ) ∧
      IsQuasimorphism (φ₂ : Multiplicative ℤ → ℝ) ∧
      (∀ g : Multiplicative ℤ, ∃ k : ℤ, φ₁ g = 3 * (k : ℝ)) ∧
      (∀ g : Multiplicative ℤ, φ₂ g ∈ ({-1, 0, 1} : Set ℝ)) ∧
      ∃ x y : JointQuasimorphismHull φ₁ φ₂, x ≠ y ∧ x.1.1 + x.1.2 = y.1.1 + y.1.2 := by
  classical
  have h0_1 : witnessPhi1Fun 0 = 0 := by
    refine witnessPhi1Fun_eq_zero ?_
    rintro ⟨k, ⟨_, hk⟩ | hk⟩ <;> dsimp only [witnessBlockA, witnessBlockB] at hk <;>
      rw [abs_le] at hk <;> have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k <;> nlinarith
  have h0_2 : witnessPhi2Fun 0 = 0 := by
    refine witnessPhi2Fun_eq_zero ?_ ?_ ?_
    · rintro ⟨k, hk⟩; dsimp only [witnessBlockA] at hk
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k; nlinarith
    · rintro ⟨k, hk⟩; dsimp only [witnessBlockB] at hk
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k; nlinarith
    · rintro ⟨k, _, hk⟩; dsimp only [witnessBlockB] at hk; rw [abs_le] at hk
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k; nlinarith
  let φ₁ : NormalizedMap (Multiplicative ℤ) :=
    ⟨fun g ↦ witnessPhi1Fun (Multiplicative.toAdd g), h0_1⟩
  let φ₂ : NormalizedMap (Multiplicative ℤ) :=
    ⟨fun g ↦ witnessPhi2Fun (Multiplicative.toAdd g), h0_2⟩
  have hφ₁_qm : IsQuasimorphism (φ₁ : Multiplicative ℤ → ℝ) :=
    (isQuasimorphismWith_of_bounded (C := 3) (by norm_num) fun g ↦ by
      change |witnessPhi1Fun (Multiplicative.toAdd g)| ≤ 3
      dsimp only [witnessPhi1Fun]; split_ifs <;> norm_num).isQuasimorphism
  have hφ₂_qm : IsQuasimorphism (φ₂ : Multiplicative ℤ → ℝ) :=
    (isQuasimorphismWith_of_bounded (C := 1) zero_le_one fun g ↦ by
      change |witnessPhi2Fun (Multiplicative.toAdd g)| ≤ 1
      dsimp only [witnessPhi2Fun]; split_ifs <;> norm_num).isQuasimorphism
  have hφ₁_val : ∀ g : Multiplicative ℤ, ∃ k : ℤ, φ₁ g = 3 * (k : ℝ) := fun g ↦ by
    change ∃ k : ℤ, witnessPhi1Fun (Multiplicative.toAdd g) = 3 * (k : ℝ)
    dsimp only [witnessPhi1Fun]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hφ₂_val : ∀ g : Multiplicative ℤ, φ₂ g ∈ ({-1, 0, 1} : Set ℝ) := fun g ↦ by
    change witnessPhi2Fun (Multiplicative.toAdd g) ∈ ({-1, 0, 1} : Set ℝ)
    dsimp only [witnessPhi2Fun]; split_ifs <;> simp
  let ψ₁ : NormalizedMap (Multiplicative ℤ) :=
    ⟨fun g ↦ if g = 1 then 0 else 3, by simp⟩
  let ψ₂ : NormalizedMap (Multiplicative ℤ) :=
    ⟨fun g ↦ if g = 1 then 0 else -1, by simp⟩
  let ψ'₁ : NormalizedMap (Multiplicative ℤ) := 0
  let ψ'₂ : NormalizedMap (Multiplicative ℤ) :=
    ⟨fun g ↦ if g = 1 then 0 else 2, by simp⟩
  let seqA : ℕ → NormalizedMap (Multiplicative ℤ) × NormalizedMap (Multiplicative ℤ) :=
    fun k ↦ Multiplicative.ofAdd (witnessBlockA k) • (φ₁, φ₂)
  have hA1 : ∀ g : Multiplicative ℤ, ∃ N : ℕ, ∀ k ≥ N, (seqA k).1 g = ψ₁ g := fun g ↦ by
    refine ⟨(Multiplicative.toAdd g).natAbs, fun k hk ↦ ?_⟩
    have hk_le : -(k : ℤ) ≤ Multiplicative.toAdd g ∧ Multiplicative.toAdd g ≤ k := by omega
    simp only [seqA, Prod.smul_fst, NormalizedMap.smul_apply, φ₁, NormalizedMap.coe_mk,
      toAdd_mul, toAdd_ofAdd, ψ₁]
    have hAk_1 : witnessPhi1Fun (witnessBlockA k) = 0 := by
      refine witnessPhi1Fun_eq_zero ?_
      rintro ⟨m, ⟨hne, hm⟩ | hm⟩
      · exact witness_disjoint_A_A (witnessBlockA k) (fun h ↦ hne (congrArg witnessBlockA h))
          (by rw [sub_self, abs_zero]; omega) hm
      · exact witness_disjoint_A_B (witnessBlockA k) k m (by rw [sub_self, abs_zero]; omega) hm
    by_cases hg1 : g = 1
    · subst hg1; simp [hAk_1]
    · have hg0 : Multiplicative.toAdd g ≠ 0 := fun h ↦ hg1 (Multiplicative.toAdd.injective h)
      have hsum_1 : witnessPhi1Fun (Multiplicative.toAdd g + witnessBlockA k) = 3 :=
        witnessPhi1Fun_eq_three
          ⟨k, Or.inl ⟨by omega, by rw [add_sub_cancel_right, abs_le]; omega⟩⟩
      rw [hsum_1, hAk_1, sub_zero]; split_ifs; rfl
  have hA2 : ∀ g : Multiplicative ℤ, ∃ N : ℕ, ∀ k ≥ N, (seqA k).2 g = ψ₂ g := fun g ↦ by
    refine ⟨(Multiplicative.toAdd g).natAbs, fun k hk ↦ ?_⟩
    have hk_le : -(k : ℤ) ≤ Multiplicative.toAdd g ∧ Multiplicative.toAdd g ≤ k := by omega
    simp only [seqA, Prod.smul_snd, NormalizedMap.smul_apply, φ₂, NormalizedMap.coe_mk,
      toAdd_mul, toAdd_ofAdd, ψ₂]
    have hAk_2 : witnessPhi2Fun (witnessBlockA k) = 1 :=
      witnessPhi2Fun_eq_one_A ⟨k, rfl⟩
    by_cases hg1 : g = 1
    · subst hg1; simp [hAk_2]
    · have hg0 : Multiplicative.toAdd g ≠ 0 := fun h ↦ hg1 (Multiplicative.toAdd.injective h)
      have hsum_2 : witnessPhi2Fun (Multiplicative.toAdd g + witnessBlockA k) = 0 := by
        refine witnessPhi2Fun_eq_zero ?_ ?_ ?_
        · rintro ⟨m, hm⟩
          have hkm : k = m := by
            by_contra hne
            exact witness_disjoint_A_A (Multiplicative.toAdd g + witnessBlockA k) hne
              (by rw [add_sub_cancel_right, abs_le]; omega)
              (by rw [hm, sub_self, abs_zero]; omega)
          subst hkm; omega
        · rintro ⟨m, hm⟩
          exact witness_disjoint_A_B (Multiplicative.toAdd g + witnessBlockA k) k m
            (by rw [add_sub_cancel_right, abs_le]; omega)
            (by rw [hm, sub_self, abs_zero]; omega)
        · rintro ⟨m, _, hm⟩
          exact witness_disjoint_A_B (Multiplicative.toAdd g + witnessBlockA k) k m
            (by rw [add_sub_cancel_right, abs_le]; omega) hm
      rw [hsum_2, hAk_2, zero_sub]; split_ifs; rfl
  have hψ_mem : (ψ₁, ψ₂) ∈ jointQuasimorphismHull φ₁ φ₂ :=
    closure_mono (s := Set.range seqA) (fun _ ⟨k, hk⟩ ↦ hk ▸ MulAction.mem_orbit _ _)
      (mem_closure_range_of_eventually_eq seqA (ψ₁, ψ₂) hA1 hA2)
  let seqB : ℕ → NormalizedMap (Multiplicative ℤ) × NormalizedMap (Multiplicative ℤ) :=
    fun k ↦ Multiplicative.ofAdd (witnessBlockB k) • (φ₁, φ₂)
  have hB1 : ∀ g : Multiplicative ℤ, ∃ N : ℕ, ∀ k ≥ N, (seqB k).1 g = ψ'₁ g := fun g ↦ by
    refine ⟨(Multiplicative.toAdd g).natAbs, fun k hk ↦ ?_⟩
    have hk_le : -(k : ℤ) ≤ Multiplicative.toAdd g ∧ Multiplicative.toAdd g ≤ k := by omega
    simp only [seqB, Prod.smul_fst, NormalizedMap.smul_apply, φ₁, NormalizedMap.coe_mk,
      toAdd_mul, toAdd_ofAdd, ψ'₁, NormalizedMap.coe_zero, Pi.zero_apply]
    have hBk_1 : witnessPhi1Fun (witnessBlockB k) = 3 :=
      witnessPhi1Fun_eq_three ⟨k, Or.inr (by rw [sub_self, abs_zero]; omega)⟩
    have hsum_1 : witnessPhi1Fun (Multiplicative.toAdd g + witnessBlockB k) = 3 :=
      witnessPhi1Fun_eq_three ⟨k, Or.inr (by rw [add_sub_cancel_right, abs_le]; omega)⟩
    rw [hsum_1, hBk_1, sub_self]
  have hB2 : ∀ g : Multiplicative ℤ, ∃ N : ℕ, ∀ k ≥ N, (seqB k).2 g = ψ'₂ g := fun g ↦ by
    refine ⟨(Multiplicative.toAdd g).natAbs, fun k hk ↦ ?_⟩
    have hk_le : -(k : ℤ) ≤ Multiplicative.toAdd g ∧ Multiplicative.toAdd g ≤ k := by omega
    simp only [seqB, Prod.smul_snd, NormalizedMap.smul_apply, φ₂, NormalizedMap.coe_mk,
      toAdd_mul, toAdd_ofAdd, ψ'₂]
    have hBk_2 : witnessPhi2Fun (witnessBlockB k) = -1 := by
      refine witnessPhi2Fun_eq_neg_one_B ?_ ⟨k, rfl⟩
      rintro ⟨m, hm⟩
      exact witness_disjoint_A_B (witnessBlockB k) m k
        (by rw [hm, sub_self, abs_zero]; omega) (by rw [sub_self, abs_zero]; omega)
    by_cases hg1 : g = 1
    · subst hg1; simp [hBk_2]
    · have hg0 : Multiplicative.toAdd g ≠ 0 := fun h ↦ hg1 (Multiplicative.toAdd.injective h)
      have hsum_2 : witnessPhi2Fun (Multiplicative.toAdd g + witnessBlockB k) = 1 := by
        refine witnessPhi2Fun_eq_one_B_off ?_ ?_
          ⟨k, by omega, by rw [add_sub_cancel_right, abs_le]; omega⟩
        · rintro ⟨m, hm⟩
          exact witness_disjoint_A_B (Multiplicative.toAdd g + witnessBlockB k) m k
            (by rw [hm, sub_self, abs_zero]; omega)
            (by rw [add_sub_cancel_right, abs_le]; omega)
        · rintro ⟨m, hm⟩
          have hkm : k = m := by
            by_contra hne
            exact witness_disjoint_B_B (Multiplicative.toAdd g + witnessBlockB k) hne
              (by rw [add_sub_cancel_right, abs_le]; omega)
              (by rw [hm, sub_self, abs_zero]; omega)
          subst hkm; omega
      rw [hsum_2, hBk_2, sub_neg_eq_add]; split_ifs; norm_num
  have hψ'_mem : (ψ'₁, ψ'₂) ∈ jointQuasimorphismHull φ₁ φ₂ :=
    closure_mono (s := Set.range seqB) (fun _ ⟨k, hk⟩ ↦ hk ▸ MulAction.mem_orbit _ _)
      (mem_closure_range_of_eventually_eq seqB (ψ'₁, ψ'₂) hB1 hB2)
  refine ⟨φ₁, φ₂, hφ₁_qm, hφ₂_qm, hφ₁_val, hφ₂_val,
    ⟨(ψ₁, ψ₂), hψ_mem⟩, ⟨(ψ'₁, ψ'₂), hψ'_mem⟩, fun h ↦ ?_, ?_⟩
  · have hval := DFunLike.congr_fun (congrArg (Prod.fst ∘ Subtype.val) h) (Multiplicative.ofAdd 1)
    have h1ne : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by
      intro heq; have := congrArg Multiplicative.toAdd heq; simp at this
    simp [ψ₁, ψ'₁, h1ne] at hval
  · ext g
    by_cases hg : g = 1
    · subst hg; simp
    · simp only [NormalizedMap.add_apply, ψ₁, ψ₂, ψ'₁, ψ'₂, NormalizedMap.coe_mk,
        NormalizedMap.zero_apply]
      split_ifs; ring

end Witnesses

end Group

namespace FreeGroup

open Group

/-- On a non-abelian free group `FreeGroup α` (`a ≠ b`), the two-letter Brooks counting
quasimorphism `FreeGroup.brooksPair a b` is not cohomologically trivial. -/
theorem not_isCohomologicallyTrivial_brooksPair {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ Group.IsCohomologicallyTrivial (brooksPair a b) := by
  intro htriv
  have hiff :=
    (isQuasimorphism_brooksPair a b).isCohomologicallyTrivial_iff_forall_homogenizeQuasimorphism_mul
  exact not_forall_map_mul_homogenize_brooksPair hab (hiff.mp htriv)

/-- On a non-abelian free group `FreeGroup α` (`a ≠ b`), `FreeGroup.brooksQuasimorphism [(a, true),
(b, true)]` is not cohomologically trivial. -/
theorem not_isCohomologicallyTrivial_brooksQuasimorphism {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ Group.IsCohomologicallyTrivial (brooksQuasimorphism [(a, true), (b, true)]) := by
  simpa only [brooksPair_def] using not_isCohomologicallyTrivial_brooksPair hab

/-- Non-vacuity witness on `FreeGroup (Fin 2)`: the normalized `3ℤ`-discretized Brooks
quasimorphism is cohomologically non-trivial, so its compact metrizable dynamical hull admits no
invariant Borel probability measure. -/
theorem exists_nontrivial_quasimorphismHull_no_invariant_measure :
    ∃ φ₀ : Group.NormalizedMap (FreeGroup (Fin 2)),
      Group.IsQuasimorphism (φ₀ : FreeGroup (Fin 2) → ℝ) ∧
      ¬ Group.IsCohomologicallyTrivial (φ₀ : FreeGroup (Fin 2) → ℝ) ∧
      CompactSpace (Group.QuasimorphismHull φ₀) ∧
      SecondCountableTopology (Group.QuasimorphismHull φ₀) ∧
      TopologicalSpace.MetrizableSpace (Group.QuasimorphismHull φ₀) ∧
      ∀ [MeasurableSpace (Group.QuasimorphismHull φ₀)]
        [BorelSpace (Group.QuasimorphismHull φ₀)],
        ¬ ∃ μ : MeasureTheory.Measure (Group.QuasimorphismHull φ₀),
          MeasureTheory.IsProbabilityMeasure μ ∧
            MeasureTheory.SMulInvariantMeasure
              (FreeGroup (Fin 2)) (Group.QuasimorphismHull φ₀) μ := by
  have hab : (0 : Fin 2) ≠ 1 := by decide
  let φ₀ := Group.NormalizedMap.antisymmetricThreeInt (brooksPair (0 : Fin 2) 1)
  have hqm : Group.IsQuasimorphism (φ₀ : FreeGroup (Fin 2) → ℝ) :=
    Group.isQuasimorphism_antisymmetricThreeIntQuasimorphism (isQuasimorphism_brooksPair 0 1)
  have hnt : ¬ Group.IsCohomologicallyTrivial (φ₀ : FreeGroup (Fin 2) → ℝ) := fun h ↦
    not_isCohomologicallyTrivial_brooksPair hab
      ((Group.isCohomologicallyTrivial_congr_of_abs_sub_le
        (Group.abs_antisymmetricThreeIntQuasimorphism_sub_le
          (isQuasimorphism_brooksPair 0 1).isQuasimorphismWith_quasimorphismDefect)).mp h)
  refine ⟨φ₀, hqm, hnt, Group.compactSpace_quasimorphismHull hqm, inferInstance, inferInstance, ?_⟩
  intro _ _
  exact Group.not_exists_smulInvariant_probabilityMeasure_quasimorphismHull hqm hnt

end FreeGroup
