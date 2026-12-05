module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.DiffOp
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_2.ModulatedGroup
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Schwartz Spaces on Modulated Commutative Topological Groups

Locally convex Schwartz function spaces on a commutative topological group `G` equipped with a
modulation `M : ModulatedGroup G`:

* The rapid-decay predicate `IsSchwartz M f` on `SmoothFun G`, closed under vector space
  operations, invariant differential operators `invariantDiffOpAlgebra G`, and multiplication by
  unitary quasi-characters, bundled into the complex vector space `SchwartzFun M`.
* The canonical seminorm family `schwartzSeminorm M k D` indexed by
  `ℕ × invariantDiffOpAlgebra G`, inducing a Hausdorff locally convex topology
  (`WithSeminorms (schwartzSeminormFamily M)`, `IsTopologicalAddGroup`, `ContinuousSMul ℂ`,
  `LocallyConvexSpace ℝ`, `T2Space`), characterization of von Neumann bounded sets
  `isVonNBounded_schwartzFun_iff`, and continuous linear action `SchwartzFun.diffOp M D`.
* Haar integrability `SchwartzFun.integrable` and quantitative `L¹` domination
  `SchwartzFun.integral_norm_le` via quadratic logarithmic decay.
* Pullback of smooth and rapidly decaying functions on `ℝ` along `M.logNorm`
  (`isSmooth_comp_logNorm`, `smoothFunOfLogNorm`, `dirDeriv_smoothFunOfLogNorm`,
  `exists_poly_diffOp_smoothFunOfLogNorm`, `isSchwartz_smoothFunOfLogNorm`,
  `schwartzFunOfLogNorm`), together with the explicit nonvanishing Gaussian witness
  `gaussianSchwartz M`.

## Main declarations

* `SchwartzBruhat.IsSchwartz`, `SchwartzBruhat.isSchwartz_def`, `SchwartzBruhat.isSchwartz_zero`,
  `SchwartzBruhat.isSchwartz_add`, `SchwartzBruhat.isSchwartz_neg`,
  `SchwartzBruhat.isSchwartz_sub`, `SchwartzBruhat.isSchwartz_smul`,
  `SchwartzBruhat.isSchwartz_diffOp`, `SchwartzBruhat.isSchwartz_mul_unitaryQuasiChar`,
  `SchwartzBruhat.SchwartzFun`.
* `SchwartzBruhat.schwartzSeminorm`, `SchwartzBruhat.schwartzSeminorm_def`,
  `SchwartzBruhat.schwartzSeminorm_nonneg`, `SchwartzBruhat.le_schwartzSeminorm`,
  `SchwartzBruhat.schwartzSeminorm_le_iff`, `SchwartzBruhat.norm_apply_le_schwartzSeminorm`,
  `SchwartzBruhat.schwartzSeminormFamily`, `SchwartzBruhat.schwartzFun_withSeminorms`,
  `SchwartzBruhat.isVonNBounded_schwartzFun_iff`, `SchwartzBruhat.SchwartzFun.diffOp`,
  `SchwartzBruhat.schwartzSeminorm_diffOp`.
* `SchwartzBruhat.SchwartzFun.integrable`, `SchwartzBruhat.SchwartzFun.integral_norm_le`.
* `SchwartzBruhat.isSmooth_comp_logNorm`, `SchwartzBruhat.smoothFunOfLogNorm`,
  `SchwartzBruhat.dirDeriv_smoothFunOfLogNorm`,
  `SchwartzBruhat.exists_poly_diffOp_smoothFunOfLogNorm`,
  `SchwartzBruhat.isSchwartz_smoothFunOfLogNorm`, `SchwartzBruhat.schwartzFunOfLogNorm`,
  `SchwartzBruhat.gaussianSchwartz`, `SchwartzBruhat.gaussianSchwartz_apply`,
  `SchwartzBruhat.gaussianSchwartz_one`.

## Source correspondence

* Reusable harmonic analysis infrastructure for rapid-decay Schwartz spaces on modulated
  commutative topological groups, their locally convex seminorm topology, Haar integrability,
  logarithmic pullbacks, and Gaussian test functions.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace SchwartzBruhat

open PaperLib.LocallyConvex

/-! ### Rapid-decay Schwartz predicate and function space -/

section SchwartzPredicate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Rapid decay of a smooth function `f : SmoothFun G` with respect to a modulation `M`:
for every power `k : ℕ` and every invariant differential operator `D`, the weighted derivative
`(1 + |M.logNorm g|) ^ k * ‖D.1 f g‖` is uniformly bounded on `G`. -/
def IsSchwartz (M : ModulatedGroup G) (f : SmoothFun G) : Prop :=
  ∀ (k : ℕ) (D : invariantDiffOpAlgebra G),
    ∃ C : ℝ, ∀ g : G, (1 + |M.logNorm g|) ^ k * ‖D.1 f g‖ ≤ C

/-- Definitional expansion of `IsSchwartz`. -/
theorem isSchwartz_def (M : ModulatedGroup G) (f : SmoothFun G) :
    IsSchwartz M f ↔
      ∀ (k : ℕ) (D : invariantDiffOpAlgebra G),
        ∃ C : ℝ, ∀ g : G, (1 + |M.logNorm g|) ^ k * ‖D.1 f g‖ ≤ C :=
  Iff.rfl

/-- The zero smooth function is rapidly decaying. -/
theorem isSchwartz_zero (M : ModulatedGroup G) : IsSchwartz M (0 : SmoothFun G) :=
  fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩

/-- The sum of two rapidly decaying smooth functions is rapidly decaying. -/
theorem isSchwartz_add {M : ModulatedGroup G} {f₁ f₂ : SmoothFun G}
    (hf₁ : IsSchwartz M f₁) (hf₂ : IsSchwartz M f₂) : IsSchwartz M (f₁ + f₂) := by
  intro k D
  obtain ⟨C₁, hC₁⟩ := hf₁ k D
  obtain ⟨C₂, hC₂⟩ := hf₂ k D
  refine ⟨C₁ + C₂, fun g ↦ ?_⟩
  have hw : 0 ≤ (1 + |M.logNorm g|) ^ k := by positivity
  calc
    (1 + |M.logNorm g|) ^ k * ‖D.1 (f₁ + f₂) g‖
      = (1 + |M.logNorm g|) ^ k * ‖D.1 f₁ g + D.1 f₂ g‖ := by rw [map_add, SmoothFun.add_apply]
    _ ≤ (1 + |M.logNorm g|) ^ k * (‖D.1 f₁ g‖ + ‖D.1 f₂ g‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = (1 + |M.logNorm g|) ^ k * ‖D.1 f₁ g‖ + (1 + |M.logNorm g|) ^ k * ‖D.1 f₂ g‖ :=
        mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ g) (hC₂ g)

/-- The negation of a rapidly decaying smooth function is rapidly decaying. -/
theorem isSchwartz_neg {M : ModulatedGroup G} {f : SmoothFun G} (hf : IsSchwartz M f) :
    IsSchwartz M (-f) := by
  intro k D
  obtain ⟨C, hC⟩ := hf k D
  refine ⟨C, fun g ↦ ?_⟩
  simpa [map_neg, SmoothFun.neg_apply] using hC g

/-- The difference of two rapidly decaying smooth functions is rapidly decaying. -/
theorem isSchwartz_sub {M : ModulatedGroup G} {f₁ f₂ : SmoothFun G}
    (hf₁ : IsSchwartz M f₁) (hf₂ : IsSchwartz M f₂) : IsSchwartz M (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact isSchwartz_add hf₁ (isSchwartz_neg hf₂)

/-- A complex scalar multiple of a rapidly decaying smooth function is rapidly decaying. -/
theorem isSchwartz_smul {M : ModulatedGroup G} (z : ℂ) {f : SmoothFun G} (hf : IsSchwartz M f) :
    IsSchwartz M (z • f) := by
  intro k D
  obtain ⟨C, hC⟩ := hf k D
  refine ⟨‖z‖ * C, fun g ↦ ?_⟩
  calc
    (1 + |M.logNorm g|) ^ k * ‖D.1 (z • f) g‖
      = ‖z‖ * ((1 + |M.logNorm g|) ^ k * ‖D.1 f g‖) := by
        rw [map_smul, SmoothFun.smul_apply, norm_mul]
        ring
    _ ≤ ‖z‖ * C := mul_le_mul_of_nonneg_left (hC g) (norm_nonneg z)

/-- Every invariant differential operator preserves `IsSchwartz M`. -/
theorem isSchwartz_diffOp {M : ModulatedGroup G} (D : invariantDiffOpAlgebra G)
    {f : SmoothFun G} (hf : IsSchwartz M f) : IsSchwartz M (D.1 f) :=
  fun k D' ↦ hf k (D' * D)

private lemma exists_diffOp_mul_quasiChar (D : invariantDiffOpAlgebra G) (c : QuasiChar G) :
    ∃ D' : invariantDiffOpAlgebra G, ∀ f : SmoothFun G,
      D.1 (f * c.toSmoothFun) = D'.1 f * c.toSmoothFun := by
  rcases D with ⟨D, hD⟩
  dsimp only
  induction hD using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨dirDerivOp b + algebraMap ℂ (invariantDiffOpAlgebra G) (charSlope b c), fun f ↦ ?_⟩
    rw [SmoothFun.dirDeriv_mul, QuasiChar.dirDeriv_toSmoothFun]
    ext g
    change SmoothFun.dirDeriv b f g * c.eval g + f g * (charSlope b c * c.eval g) =
      (SmoothFun.dirDeriv b f g + charSlope b c * f g) * c.eval g
    ring
  | algebraMap r =>
    refine ⟨algebraMap ℂ (invariantDiffOpAlgebra G) r, fun f ↦ ?_⟩
    ext g
    simp
  | add x y _ _ hx hy =>
    obtain ⟨D₁, h₁⟩ := hx
    obtain ⟨D₂, h₂⟩ := hy
    refine ⟨D₁ + D₂, fun f ↦ ?_⟩
    simp [h₁ f, h₂ f, add_mul]
  | mul x y _ _ hx hy =>
    obtain ⟨D₁, h₁⟩ := hx
    obtain ⟨D₂, h₂⟩ := hy
    refine ⟨D₁ * D₂, fun f ↦ ?_⟩
    change x (y (f * c.toSmoothFun)) = D₁.1 (D₂.1 f) * c.toSmoothFun
    rw [h₂ f, h₁ (D₂.1 f)]

/-- Multiplying a rapidly decaying smooth function by a unitary quasi-character preserves
`IsSchwartz M`. -/
theorem isSchwartz_mul_unitaryQuasiChar {M : ModulatedGroup G} {f : SmoothFun G}
    (hf : IsSchwartz M f) (c : QuasiChar G) (hc : ∀ g : G, ‖c.eval g‖ = 1) :
    IsSchwartz M (f * c.toSmoothFun) := by
  intro k D
  obtain ⟨D', hD'⟩ := exists_diffOp_mul_quasiChar D c
  obtain ⟨C, hC⟩ := hf k D'
  refine ⟨C, fun g ↦ ?_⟩
  rw [hD' f, SmoothFun.mul_apply, norm_mul, QuasiChar.toSmoothFun_apply, hc g, mul_one]
  exact hC g

end SchwartzPredicate

/-- The space of rapidly decaying smooth complex-valued functions on a commutative topological
group `G` equipped with a modulation `M`. -/
@[ext]
structure SchwartzFun {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : ModulatedGroup G) where
  /-- The underlying smooth function on `G`. -/
  toSmoothFun : SmoothFun G
  /-- Proof that `toSmoothFun` satisfies rapid decay along `M.logNorm`. -/
  isSchwartz' : IsSchwartz M toSmoothFun

namespace SchwartzFun

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : ModulatedGroup G}

/-- Coercion from `SchwartzFun M` to `G → ℂ` via the underlying smooth function. -/
instance instFunLike : FunLike (SchwartzFun M) G ℂ where
  coe ϕ := ϕ.toSmoothFun
  coe_injective _ _ h := SchwartzFun.ext (DFunLike.coe_injective h)

/-- Every Schwartz function on `G` is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (SchwartzFun M) G ℂ where
  map_continuous ϕ := ϕ.toSmoothFun.continuous

/-- Every Schwartz function on `G` is continuous. -/
@[fun_prop]
theorem continuous (ϕ : SchwartzFun M) : Continuous ϕ :=
  ϕ.toSmoothFun.continuous

/-- The zero Schwartz function. -/
instance instZero : Zero (SchwartzFun M) := ⟨⟨0, isSchwartz_zero M⟩⟩

/-- `SchwartzFun M` is inhabited by `0`. -/
instance instInhabited : Inhabited (SchwartzFun M) := ⟨0⟩

/-- Pointwise addition on `SchwartzFun M`. -/
instance instAdd : Add (SchwartzFun M) :=
  ⟨fun ϕ₁ ϕ₂ ↦ ⟨ϕ₁.toSmoothFun + ϕ₂.toSmoothFun, isSchwartz_add ϕ₁.isSchwartz' ϕ₂.isSchwartz'⟩⟩

/-- Pointwise negation on `SchwartzFun M`. -/
instance instNeg : Neg (SchwartzFun M) :=
  ⟨fun ϕ ↦ ⟨-ϕ.toSmoothFun, isSchwartz_neg ϕ.isSchwartz'⟩⟩

/-- Pointwise subtraction on `SchwartzFun M`. -/
instance instSub : Sub (SchwartzFun M) :=
  ⟨fun ϕ₁ ϕ₂ ↦ ⟨ϕ₁.toSmoothFun - ϕ₂.toSmoothFun, isSchwartz_sub ϕ₁.isSchwartz' ϕ₂.isSchwartz'⟩⟩

/-- Complex scalar multiplication on `SchwartzFun M`. -/
instance instSMulComplex : SMul ℂ (SchwartzFun M) :=
  ⟨fun z ϕ ↦ ⟨z • ϕ.toSmoothFun, isSchwartz_smul z ϕ.isSchwartz'⟩⟩

/-- Real scalar multiplication on `SchwartzFun M`, induced via `ℝ → ℂ`. -/
instance instSMulReal : SMul ℝ (SchwartzFun M) :=
  ⟨fun r ϕ ↦ (r : ℂ) • ϕ⟩

@[simp] theorem zero_apply (g : G) : (0 : SchwartzFun M) g = 0 := rfl

@[simp] theorem add_apply (ϕ₁ ϕ₂ : SchwartzFun M) (g : G) : (ϕ₁ + ϕ₂) g = ϕ₁ g + ϕ₂ g := rfl

@[simp] theorem neg_apply (ϕ : SchwartzFun M) (g : G) : (-ϕ) g = -ϕ g := rfl

@[simp] theorem sub_apply (ϕ₁ ϕ₂ : SchwartzFun M) (g : G) : (ϕ₁ - ϕ₂) g = ϕ₁ g - ϕ₂ g := rfl

@[simp] theorem smul_apply (z : ℂ) (ϕ : SchwartzFun M) (g : G) : (z • ϕ) g = z * ϕ g := rfl

@[simp] theorem real_smul_apply (r : ℝ) (ϕ : SchwartzFun M) (g : G) :
    (r • ϕ) g = (r : ℂ) * ϕ g := rfl

@[simp] theorem toSmoothFun_apply (ϕ : SchwartzFun M) (g : G) : ϕ.toSmoothFun g = ϕ g := rfl

@[simp] theorem toSmoothFun_zero : (0 : SchwartzFun M).toSmoothFun = 0 := rfl

@[simp] theorem toSmoothFun_add (ϕ₁ ϕ₂ : SchwartzFun M) :
    (ϕ₁ + ϕ₂).toSmoothFun = ϕ₁.toSmoothFun + ϕ₂.toSmoothFun := rfl

@[simp] theorem toSmoothFun_neg (ϕ : SchwartzFun M) : (-ϕ).toSmoothFun = -ϕ.toSmoothFun := rfl

@[simp] theorem toSmoothFun_sub (ϕ₁ ϕ₂ : SchwartzFun M) :
    (ϕ₁ - ϕ₂).toSmoothFun = ϕ₁.toSmoothFun - ϕ₂.toSmoothFun := rfl

@[simp] theorem toSmoothFun_smul (z : ℂ) (ϕ : SchwartzFun M) :
    (z • ϕ).toSmoothFun = z • ϕ.toSmoothFun := rfl

@[simp] theorem toSmoothFun_real_smul (r : ℝ) (ϕ : SchwartzFun M) :
    (r • ϕ).toSmoothFun = (r : ℂ) • ϕ.toSmoothFun := rfl

/-- Additive commutative group structure on `SchwartzFun M`. -/
instance instAddCommGroup : AddCommGroup (SchwartzFun M) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `SchwartzFun M`. -/
instance instModuleComplex : Module ℂ (SchwartzFun M) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ mul_zero _
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ add_mul _ _ _
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ zero_mul _

/-- Real vector space structure on `SchwartzFun M`. -/
instance instModuleReal : Module ℝ (SchwartzFun M) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ by simp
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ by simp

/-- Compatibility of the real and complex scalar actions on `SchwartzFun M`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SchwartzFun M) where
  smul_assoc r z ϕ := DFunLike.ext _ _ fun _ ↦ by simp [Complex.real_smul, mul_assoc]

end SchwartzFun

/-! ### Canonical seminorm family and locally convex topology -/

section SeminormsAndTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma bddAbove_schwartz_range (M : ModulatedGroup G) (k : ℕ)
    (D : invariantDiffOpAlgebra G) (ϕ : SchwartzFun M) :
    BddAbove (Set.range fun g : G ↦ (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖) := by
  obtain ⟨C, hC⟩ := ϕ.isSchwartz' k D
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

/-- The canonical Schwartz seminorm `p_{k, D}(ϕ) = sup_{g ∈ G} (1 + |M.logNorm g|)^k ‖(D ϕ)(g)‖`
on `SchwartzFun M`. -/
noncomputable def schwartzSeminorm (M : ModulatedGroup G) (k : ℕ)
    (D : invariantDiffOpAlgebra G) : Seminorm ℂ (SchwartzFun M) :=
  Seminorm.ofSMulLE
    (fun ϕ : SchwartzFun M ↦
      sSup (Set.range fun g : G ↦ (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖))
    (by
      have hrange :
          (Set.range fun g : G ↦
            (1 + |M.logNorm g|) ^ k * ‖D.1 (0 : SchwartzFun M).toSmoothFun g‖) = {0} := by
        ext x
        simp
      rw [hrange, csSup_singleton])
    (fun ϕ₁ ϕ₂ ↦ by
      refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun g ↦ ?_)
      have hw : 0 ≤ (1 + |M.logNorm g|) ^ k := by positivity
      calc
        (1 + |M.logNorm g|) ^ k * ‖D.1 (ϕ₁ + ϕ₂).toSmoothFun g‖
          = (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ₁.toSmoothFun g + D.1 ϕ₂.toSmoothFun g‖ := by
            rw [SchwartzFun.toSmoothFun_add, map_add, SmoothFun.add_apply]
        _ ≤ (1 + |M.logNorm g|) ^ k * (‖D.1 ϕ₁.toSmoothFun g‖ + ‖D.1 ϕ₂.toSmoothFun g‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ = (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ₁.toSmoothFun g‖ +
              (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ₂.toSmoothFun g‖ := mul_add _ _ _
        _ ≤ sSup (Set.range fun h : G ↦ (1 + |M.logNorm h|) ^ k * ‖D.1 ϕ₁.toSmoothFun h‖) +
              sSup (Set.range fun h : G ↦ (1 + |M.logNorm h|) ^ k * ‖D.1 ϕ₂.toSmoothFun h‖) :=
            add_le_add (le_csSup (bddAbove_schwartz_range M k D ϕ₁) ⟨g, rfl⟩)
              (le_csSup (bddAbove_schwartz_range M k D ϕ₂) ⟨g, rfl⟩))
    (fun z ϕ ↦ by
      refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun g ↦ ?_)
      calc
        (1 + |M.logNorm g|) ^ k * ‖D.1 (z • ϕ).toSmoothFun g‖
          = ‖z‖ * ((1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖) := by
            rw [SchwartzFun.toSmoothFun_smul, map_smul, SmoothFun.smul_apply, norm_mul]
            ring
        _ ≤ ‖z‖ * sSup (Set.range fun h : G ↦ (1 + |M.logNorm h|) ^ k * ‖D.1 ϕ.toSmoothFun h‖) :=
            mul_le_mul_of_nonneg_left
              (le_csSup (bddAbove_schwartz_range M k D ϕ) ⟨g, rfl⟩) (norm_nonneg z))

/-- Definitional expansion of `schwartzSeminorm`. -/
theorem schwartzSeminorm_def (M : ModulatedGroup G) (k : ℕ) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) :
    schwartzSeminorm M k D ϕ =
      sSup (Set.range fun g : G ↦ (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖) :=
  rfl

/-- Every Schwartz seminorm is nonnegative. -/
theorem schwartzSeminorm_nonneg (M : ModulatedGroup G) (k : ℕ) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) : 0 ≤ schwartzSeminorm M k D ϕ :=
  apply_nonneg (schwartzSeminorm M k D) ϕ

/-- Pointwise weighted derivative bound by `schwartzSeminorm`. -/
theorem le_schwartzSeminorm (M : ModulatedGroup G) (k : ℕ) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) (g : G) :
    (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖ ≤ schwartzSeminorm M k D ϕ :=
  le_csSup (bddAbove_schwartz_range M k D ϕ) ⟨g, rfl⟩

/-- Characterization of upper bounds on `schwartzSeminorm`. -/
theorem schwartzSeminorm_le_iff (M : ModulatedGroup G) (k : ℕ) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) {C : ℝ} :
    schwartzSeminorm M k D ϕ ≤ C ↔
      ∀ g : G, (1 + |M.logNorm g|) ^ k * ‖D.1 ϕ.toSmoothFun g‖ ≤ C :=
  ⟨fun h g ↦ (le_schwartzSeminorm M k D ϕ g).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)⟩

/-- Pointwise evaluation is dominated by the `(0, 1)` Schwartz seminorm. -/
theorem norm_apply_le_schwartzSeminorm (M : ModulatedGroup G) (ϕ : SchwartzFun M) (g : G) :
    ‖ϕ g‖ ≤ schwartzSeminorm M 0 1 ϕ := by
  simpa using le_schwartzSeminorm M 0 1 ϕ g

/-- The indexing family of all Schwartz seminorms on `SchwartzFun M`. -/
noncomputable def schwartzSeminormFamily (M : ModulatedGroup G) :
    SeminormFamily ℂ (SchwartzFun M) (ℕ × invariantDiffOpAlgebra G) :=
  fun p ↦ schwartzSeminorm M p.1 p.2

@[simp]
theorem schwartzSeminormFamily_apply (M : ModulatedGroup G) (k : ℕ)
    (D : invariantDiffOpAlgebra G) :
    schwartzSeminormFamily M (k, D) = schwartzSeminorm M k D :=
  rfl

/-- Locally convex topology on `SchwartzFun M` induced by `schwartzSeminormFamily M`. -/
noncomputable instance SchwartzFun.instTopologicalSpace (M : ModulatedGroup G) :
    TopologicalSpace (SchwartzFun M) :=
  (schwartzSeminormFamily M).moduleFilterBasis.topology'

/-- The topology on `SchwartzFun M` is induced by `schwartzSeminormFamily M`. -/
theorem schwartzFun_withSeminorms (M : ModulatedGroup G) :
    WithSeminorms (schwartzSeminormFamily M) :=
  ⟨rfl⟩

/-- `SchwartzFun M` is a topological additive group. -/
instance SchwartzFun.instIsTopologicalAddGroup (M : ModulatedGroup G) :
    IsTopologicalAddGroup (SchwartzFun M) :=
  (schwartzFun_withSeminorms M).isTopologicalAddGroup

/-- Complex scalar multiplication on `SchwartzFun M` is continuous. -/
instance SchwartzFun.instContinuousSMul (M : ModulatedGroup G) :
    ContinuousSMul ℂ (SchwartzFun M) :=
  (schwartzFun_withSeminorms M).continuousSMul

/-- `SchwartzFun M` is a locally convex topological vector space over `ℝ`. -/
instance SchwartzFun.instLocallyConvexSpace (M : ModulatedGroup G) :
    LocallyConvexSpace ℝ (SchwartzFun M) :=
  (schwartzFun_withSeminorms M).toLocallyConvexSpace

/-- `SchwartzFun M` is Hausdorff (`T2Space`). -/
instance SchwartzFun.instT2Space (M : ModulatedGroup G) : T2Space (SchwartzFun M) :=
  have : T1Space (SchwartzFun M) :=
    (schwartzFun_withSeminorms M).T1_of_separating fun ϕ hϕ ↦ by
      refine ⟨(0, 1), fun h0 ↦ hϕ ?_⟩
      ext g
      have hle := norm_apply_le_schwartzSeminorm M ϕ g
      rw [show schwartzSeminorm M 0 1 ϕ = 0 from h0] at hle
      exact norm_le_zero_iff.mp hle
  inferInstance

/-- A subset of `SchwartzFun M` is von Neumann bounded over `ℂ` iff every Schwartz seminorm is
bounded on it. -/
theorem isVonNBounded_schwartzFun_iff (M : ModulatedGroup G) {B : Set (SchwartzFun M)} :
    Bornology.IsVonNBounded ℂ B ↔
      ∀ (k : ℕ) (D : invariantDiffOpAlgebra G), ∃ C : ℝ, ∀ ϕ ∈ B, schwartzSeminorm M k D ϕ ≤ C := by
  rw [(schwartzFun_withSeminorms M).isVonNBounded_iff_seminorm_bddAbove]
  simp only [Prod.forall, bddAbove_def, Set.forall_mem_image, schwartzSeminormFamily_apply]

/-- Continuous linear action of an invariant differential operator `D` on `SchwartzFun M`. -/
def SchwartzFun.diffOp (M : ModulatedGroup G) (D : invariantDiffOpAlgebra G) :
    SchwartzFun M →L[ℂ] SchwartzFun M :=
  let f : SchwartzFun M →ₗ[ℂ] SchwartzFun M :=
    { toFun := fun ϕ ↦ ⟨D.1 ϕ.toSmoothFun, isSchwartz_diffOp D ϕ.isSchwartz'⟩
      map_add' := fun ϕ₁ ϕ₂ ↦ SchwartzFun.ext (map_add D.1 ϕ₁.toSmoothFun ϕ₂.toSmoothFun)
      map_smul' := fun z ϕ ↦ SchwartzFun.ext (map_smul D.1 z ϕ.toSmoothFun) }
  { toLinearMap := f
    cont := by
      refine WithSeminorms.continuous_of_isBounded (schwartzFun_withSeminorms M)
        (schwartzFun_withSeminorms M) f fun p ↦ ?_
      refine ⟨{(p.1, p.2 * D)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton,
        schwartzSeminormFamily_apply]
      exact le_rfl }

@[simp]
theorem SchwartzFun.diffOp_toSmoothFun (M : ModulatedGroup G) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) :
    (SchwartzFun.diffOp M D ϕ).toSmoothFun = D.1 ϕ.toSmoothFun :=
  rfl

@[simp]
theorem SchwartzFun.diffOp_apply (M : ModulatedGroup G) (D : invariantDiffOpAlgebra G)
    (ϕ : SchwartzFun M) (g : G) :
    SchwartzFun.diffOp M D ϕ g = D.1 ϕ.toSmoothFun g :=
  rfl

@[simp]
theorem schwartzSeminorm_diffOp (M : ModulatedGroup G) (k : ℕ)
    (D' D : invariantDiffOpAlgebra G) (ϕ : SchwartzFun M) :
    schwartzSeminorm M k D' (SchwartzFun.diffOp M D ϕ) = schwartzSeminorm M k (D' * D) ϕ :=
  rfl

end SeminormsAndTopology

/-! ### Haar integrability and `L¹` domination -/

section HaarIntegrability

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Every Schwartz function on `G` is integrable with respect to any Haar measure `μ`. -/
theorem SchwartzFun.integrable (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (ϕ : SchwartzFun M) : Integrable (fun g ↦ ϕ g) μ :=
  (M.integrable_of_one_add_abs_logNorm_sq_mul_le μ ϕ.continuous.aestronglyMeasurable
    (schwartzSeminorm_nonneg M 2 1 ϕ) (fun g ↦ le_schwartzSeminorm M 2 1 ϕ g)).1

/-- Quantitative `L¹` domination of a Schwartz function by its `(2, 1)` Schwartz seminorm. -/
theorem SchwartzFun.integral_norm_le (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (ϕ : SchwartzFun M) :
    ∫ g, ‖ϕ g‖ ∂μ ≤ schwartzSeminorm M 2 1 ϕ * ∫ g, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ :=
  (M.integrable_of_one_add_abs_logNorm_sq_mul_le μ ϕ.continuous.aestronglyMeasurable
    (schwartzSeminorm_nonneg M 2 1 ϕ) (fun g ↦ le_schwartzSeminorm M 2 1 ϕ g)).2

end HaarIntegrability

/-! ### Smooth pullbacks along `M.logNorm` and Gaussian witness -/

section LogNormPullback

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact hf.differentiable_iteratedDeriv (m + n)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + n)))

section SmoothPullback

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private lemma logNorm_oneParam (M : ModulatedGroup G) (b : OneParamSubgroup G) (t : ℝ) :
    M.logNorm (b t) = M.logNorm (b 1) * t := by
  have h := eq_exp_log_one_mul_of_continuous_hom_real_pos
    (M.continuous_normReal.comp b.continuous)
    (fun x y ↦ by simp)
    (fun x ↦ M.normReal_pos (b x)) t
  dsimp only [Function.comp_apply] at h
  rw [ModulatedGroup.logNorm_eq_log, h, Real.log_exp]
  rfl

private lemma logNorm_finset_prod (M : ModulatedGroup G) {ι : Type*} (s : Finset ι)
    (a : ι → G) : M.logNorm (∏ i ∈ s, a i) = ∑ i ∈ s, M.logNorm (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, Finset.sum_insert hi, ih]

private lemma rawDirDeriv_comp_logNorm (M : ModulatedGroup G) (b : OneParamSubgroup G)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (g : G) :
    rawDirDeriv b (fun x ↦ f (M.logNorm x)) g = (M.logNorm (b 1) : ℂ) * deriv f (M.logNorm g) := by
  have hline : HasDerivAt (fun t : ℝ ↦ M.logNorm g + M.logNorm (b 1) * t) (M.logNorm (b 1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (M.logNorm (b 1))).const_add (M.logNorm g)
  have hf' : HasDerivAt f (deriv f (M.logNorm g)) (M.logNorm g + M.logNorm (b 1) * 0) := by
    simpa using (hf.differentiable (by simp) (M.logNorm g)).hasDerivAt
  have hcomp := hf'.scomp 0 hline
  have heq : (f ∘ fun t : ℝ ↦ M.logNorm g + M.logNorm (b 1) * t) =
      fun t : ℝ ↦ f (M.logNorm (g * b t)) :=
    funext fun t ↦ by rw [Function.comp_apply, M.logNorm_mul, logNorm_oneParam M b t]
  rw [heq] at hcomp
  change deriv (fun t : ℝ ↦ f (M.logNorm (g * b t))) 0 =
    (M.logNorm (b 1) : ℂ) * deriv f (M.logNorm g)
  simpa [Complex.real_smul] using hcomp.deriv

private lemma iteratedDirDeriv_comp_logNorm (M : ModulatedGroup G)
    (bs : List (OneParamSubgroup G)) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    iteratedDirDeriv bs (fun g ↦ f (M.logNorm g)) =
      fun g ↦ (bs.map fun b ↦ (M.logNorm (b 1) : ℂ)).prod *
        iteratedDeriv bs.length f (M.logNorm g) := by
  induction bs with
  | nil =>
    funext g
    simp
  | cons b bs ih =>
    funext g
    rw [iteratedDirDeriv_cons, ih]
    let c : ℂ := (bs.map fun b' ↦ (M.logNorm (b' 1) : ℂ)).prod
    let h : ℝ → ℂ := fun u ↦ c * iteratedDeriv bs.length f u
    have hh : ContDiff ℝ ∞ h := contDiff_const.mul (contDiff_iteratedDeriv_infty hf bs.length)
    change rawDirDeriv b (fun x ↦ h (M.logNorm x)) g = _
    rw [rawDirDeriv_comp_logNorm M b hh g]
    have hderiv : deriv h (M.logNorm g) = c * iteratedDeriv (bs.length + 1) f (M.logNorm g) := by
      rw [iteratedDeriv_succ]
      exact deriv_const_mul c
        ((contDiff_iteratedDeriv_infty hf bs.length).differentiable (by simp) (M.logNorm g))
    rw [hderiv]
    simp [c, mul_assoc]

/-- Pulling back any smooth function `f : ℝ → ℂ` along `M.logNorm` yields a smooth function
on `G`. -/
theorem isSmooth_comp_logNorm (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    IsSmooth (fun g : G ↦ f (M.logNorm g)) := by
  refine ⟨fun bs ↦ ?_, fun k b g ↦ ?_⟩
  · rw [iteratedDirDeriv_comp_logNorm M bs hf]
    exact continuous_const.mul ((hf.continuous_iteratedDeriv bs.length (by simp)).comp
      M.continuous_logNorm)
  · have hlin : ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ M.logNorm (g * ∏ i, b i (t i))) := by
      have heq : (fun t : Fin k → ℝ ↦ M.logNorm (g * ∏ i, b i (t i))) =
          fun t : Fin k → ℝ ↦ M.logNorm g + ∑ i : Fin k, M.logNorm (b i 1) * t i := by
        funext t
        rw [M.logNorm_mul, logNorm_finset_prod]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ logNorm_oneParam M (b i) (t i)
      rw [heq]
      exact contDiff_const.add <| ContDiff.sum fun i _ ↦
        contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff
    exact hf.comp hlin

end SmoothPullback

section PullbackDiffOpAndGaussian

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pullback of a smooth function `f : ℝ → ℂ` along `M.logNorm` as an element of `SmoothFun G`. -/
noncomputable def smoothFunOfLogNorm (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    SmoothFun G :=
  ⟨fun g ↦ f (M.logNorm g), isSmooth_comp_logNorm M hf⟩

@[simp]
theorem smoothFunOfLogNorm_apply (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (g : G) : smoothFunOfLogNorm M hf g = f (M.logNorm g) :=
  rfl

/-- Directional derivative of a logarithmic pullback `smoothFunOfLogNorm M hf` along a
one-parameter subgroup `b`. -/
theorem dirDeriv_smoothFunOfLogNorm (M : ModulatedGroup G) (b : OneParamSubgroup G)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (g : G) :
    SmoothFun.dirDeriv b (smoothFunOfLogNorm M hf) g =
      (M.logNorm (b 1) : ℂ) * deriv f (M.logNorm g) :=
  rawDirDeriv_comp_logNorm M b hf g

private noncomputable def polyEvalDeriv (p : Polynomial ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  p.sum fun n c ↦ c * iteratedDeriv n f u

private lemma contDiff_polyEvalDeriv (p : Polynomial ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (polyEvalDeriv p f) := by
  have heq : polyEvalDeriv p f = fun u : ℝ ↦ ∑ n ∈ p.support, p.coeff n * iteratedDeriv n f u :=
    rfl
  rw [heq]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_iteratedDeriv_infty hf n)

private lemma polyEvalDeriv_C (r : ℂ) (f : ℝ → ℂ) (u : ℝ) :
    polyEvalDeriv (Polynomial.C r) f u = r * f u := by
  simp [polyEvalDeriv]

private lemma polyEvalDeriv_monomial (n : ℕ) (a : ℂ) (f : ℝ → ℂ) (u : ℝ) :
    polyEvalDeriv (Polynomial.monomial n a) f u = a * iteratedDeriv n f u := by
  simp [polyEvalDeriv]

private lemma polyEvalDeriv_add (p q : Polynomial ℂ) (f : ℝ → ℂ) (u : ℝ) :
    polyEvalDeriv (p + q) f u = polyEvalDeriv p f u + polyEvalDeriv q f u := by
  exact Polynomial.sum_add_index p q (fun n c ↦ c * iteratedDeriv n f u)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma iteratedDeriv_polyEvalDeriv (m : ℕ) (q : Polynomial ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    iteratedDeriv m (polyEvalDeriv q f) u = q.sum fun n b ↦ b * iteratedDeriv (m + n) f u := by
  induction m generalizing u with
  | zero =>
    simp [polyEvalDeriv]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (polyEvalDeriv q f) =
        fun t : ℝ ↦ ∑ n ∈ q.support, q.coeff n * iteratedDeriv (m + n) f t :=
      funext fun t ↦ ih t
    rw [hfun, deriv_fun_sum]
    · simp only [Polynomial.sum_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [deriv_const_mul _ ((contDiff_iteratedDeriv_infty hf (m + n)).differentiable (by simp) u),
        ← iteratedDeriv_succ, Nat.add_right_comm]
    · intro n _
      exact ((contDiff_iteratedDeriv_infty hf (m + n)).differentiable (by simp) u).const_mul _

private lemma polyEvalDeriv_mul (p q : Polynomial ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    polyEvalDeriv (p * q) f u = polyEvalDeriv p (polyEvalDeriv q f) u := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, polyEvalDeriv_add, polyEvalDeriv_add, ih₁, ih₂]
  | monomial n a =>
    rw [polyEvalDeriv_monomial, iteratedDeriv_polyEvalDeriv n q hf u]
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, polyEvalDeriv_add, ih₁, ih₂,
        Polynomial.sum_add_index q₁ q₂ (fun m b ↦ b * iteratedDeriv (n + m) f u)
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, polyEvalDeriv_monomial,
        Polynomial.sum_monomial_index b _ (zero_mul _), mul_assoc]

/-- Every invariant differential operator acts on logarithmic pullbacks `smoothFunOfLogNorm M hf`
as a constant-coefficient differential polynomial in `d/du` evaluated at `M.logNorm g`. -/
theorem exists_poly_diffOp_smoothFunOfLogNorm (M : ModulatedGroup G)
    (D : invariantDiffOpAlgebra G) :
    ∃ p : Polynomial ℂ, ∀ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (g : G),
      D.1 (smoothFunOfLogNorm M hf) g = p.sum fun n c ↦ c * iteratedDeriv n f (M.logNorm g) := by
  rcases D with ⟨D, hD⟩
  dsimp only
  induction hD using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨Polynomial.monomial 1 (M.logNorm (b 1) : ℂ), fun {f} hf g ↦ ?_⟩
    rw [dirDeriv_smoothFunOfLogNorm]
    change _ = polyEvalDeriv (Polynomial.monomial 1 (M.logNorm (b 1) : ℂ)) f (M.logNorm g)
    rw [polyEvalDeriv_monomial, iteratedDeriv_one]
  | algebraMap r =>
    refine ⟨Polynomial.C r, fun {f} hf g ↦ ?_⟩
    change r * f (M.logNorm g) = polyEvalDeriv (Polynomial.C r) f (M.logNorm g)
    rw [polyEvalDeriv_C]
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p + q, fun {f} hf g ↦ ?_⟩
    change x (smoothFunOfLogNorm M hf) g + y (smoothFunOfLogNorm M hf) g =
      polyEvalDeriv (p + q) f (M.logNorm g)
    rw [polyEvalDeriv_add, hp hf g, hq hf g]
    rfl
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p * q, fun {f} hf g ↦ ?_⟩
    have hy_eq : y (smoothFunOfLogNorm M hf) =
        smoothFunOfLogNorm M (contDiff_polyEvalDeriv q hf) :=
      DFunLike.ext _ _ fun h ↦ hq hf h
    change x (y (smoothFunOfLogNorm M hf)) g = polyEvalDeriv (p * q) f (M.logNorm g)
    rw [hy_eq, hp (contDiff_polyEvalDeriv q hf) g, polyEvalDeriv_mul p q hf]
    rfl

/-- Pulling back a smooth rapidly decaying function on `ℝ` along `M.logNorm` yields a rapidly
decaying smooth function on `G`. -/
theorem isSchwartz_smoothFunOfLogNorm (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n f u‖ ≤ C) :
    IsSchwartz M (smoothFunOfLogNorm M hf) := by
  intro k D
  obtain ⟨p, hp⟩ := exists_poly_diffOp_smoothFunOfLogNorm M D
  choose C hC using hdecay k
  refine ⟨∑ n ∈ p.support, ‖p.coeff n‖ * C n, fun g ↦ ?_⟩
  have hw : 0 ≤ (1 + |M.logNorm g|) ^ k := by positivity
  rw [hp hf g, Polynomial.sum_def]
  calc
    (1 + |M.logNorm g|) ^ k * ‖∑ n ∈ p.support, p.coeff n * iteratedDeriv n f (M.logNorm g)‖
      ≤ (1 + |M.logNorm g|) ^ k *
          ∑ n ∈ p.support, ‖p.coeff n * iteratedDeriv n f (M.logNorm g)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ = ∑ n ∈ p.support,
          ‖p.coeff n‖ * ((1 + |M.logNorm g|) ^ k * ‖iteratedDeriv n f (M.logNorm g)‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul]
        ring
    _ ≤ ∑ n ∈ p.support, ‖p.coeff n‖ * C n :=
        Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (hC n (M.logNorm g)) (norm_nonneg _)

/-- Pullback of a smooth rapidly decaying function on `ℝ` along `M.logNorm` as an element of
`SchwartzFun M`. -/
noncomputable def schwartzFunOfLogNorm (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n f u‖ ≤ C) :
    SchwartzFun M :=
  ⟨smoothFunOfLogNorm M hf, isSchwartz_smoothFunOfLogNorm M hf hdecay⟩

@[simp]
theorem schwartzFunOfLogNorm_apply (M : ModulatedGroup G) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n f u‖ ≤ C) (g : G) :
    schwartzFunOfLogNorm M hf hdecay g = f (M.logNorm g) :=
  rfl

private noncomputable def gaussReal (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ) ^ 2)

private lemma contDiff_gaussReal : ContDiff ℝ ∞ gaussReal :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.pow 2).neg

private lemma norm_gaussReal (u : ℝ) : ‖gaussReal u‖ = Real.exp (-u ^ 2) := by
  have hre : (-(u : ℂ) ^ 2).re = -u ^ 2 := by simp [sq]
  rw [gaussReal, Complex.norm_exp, hre]

private lemma hasDerivAt_gaussReal (u : ℝ) :
    HasDerivAt gaussReal ((-2 * (u : ℂ)) * gaussReal u) u := by
  have hC : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z ^ 2))
      ((-2 * (u : ℂ)) * Complex.exp (-(u : ℂ) ^ 2)) (u : ℂ) := by
    have hsq : HasDerivAt (fun z : ℂ ↦ -z ^ 2) (-2 * (u : ℂ)) (u : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -z ^ 2) (-(↑(2 : ℕ) * (u : ℂ) ^ (2 - 1) * 1)) (u : ℂ) :=
        ((hasDerivAt_id (u : ℂ)).pow 2).neg
      convert h1 using 1
      norm_num
    simpa [mul_comm] using hsq.cexp
  exact hC.comp_ofReal

private lemma exists_poly_iteratedDeriv_gaussReal (n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ u : ℝ, iteratedDeriv n gaussReal u = P.eval (u : ℂ) * gaussReal u := by
  induction n with
  | zero =>
    exact ⟨1, fun u ↦ by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative - Polynomial.C 2 * Polynomial.X * P, fun u ↦ ?_⟩
    have hP_deriv : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (u : ℂ)) u := by
      simpa using (P.hasDerivAt (u : ℂ)).comp_ofReal
    have hprod := hP_deriv.mul (hasDerivAt_gaussReal u)
    rw [iteratedDeriv_succ, show iteratedDeriv n gaussReal =
        (fun t : ℝ ↦ P.eval (t : ℂ)) * gaussReal from funext hP, hprod.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma one_add_abs_pow_mul_norm_gaussReal_le (m : ℕ) (u : ℝ) :
    (1 + |u|) ^ m * ‖gaussReal u‖ ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  rw [norm_gaussReal]
  set r : ℝ := ((m + 1 : ℕ) : ℝ)
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    exact_mod_cast Nat.succ_pos m
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have habs : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hlin : 1 + |u| ≤ (1 + r) * (1 + u ^ 2 / r) := by
    have h1 : (1 + r) * (1 + u ^ 2 / r) = 1 + r + u ^ 2 / r + u ^ 2 := by
      field_simp [hr_pos.ne']
      ring
    rw [h1]
    have hdiv : 0 ≤ u ^ 2 / r := by positivity
    linarith
  have hpow1 : (1 + |u|) ^ m ≤ (1 + |u|) ^ (m + 1) :=
    pow_le_pow_right₀ (by linarith [abs_nonneg u]) (Nat.le_succ m)
  have hpow2 : (1 + |u|) ^ (m + 1) ≤ (1 + r) ^ (m + 1) * (1 + u ^ 2 / r) ^ (m + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin (m + 1)
  have hexp : (1 + u ^ 2 / r) ^ (m + 1) ≤ Real.exp (u ^ 2) := by
    calc
      (1 + u ^ 2 / r) ^ (m + 1)
        ≤ (Real.exp (u ^ 2 / r)) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u ^ 2 / r)]) (m + 1)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (u ^ 2 / r)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (u ^ 2) := by
          congr 1
          dsimp [r]
          field_simp [hr_pos.ne']
  have hbound : (1 + |u|) ^ m ≤ (1 + r) ^ (m + 1) * Real.exp (u ^ 2) :=
    hpow1.trans <| hpow2.trans <| mul_le_mul_of_nonneg_left hexp (by positivity)
  calc
    (1 + |u|) ^ m * Real.exp (-u ^ 2)
      ≤ ((1 + r) ^ (m + 1) * Real.exp (u ^ 2)) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = (1 + r) ^ (m + 1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma norm_eval_ofReal_le (P : Polynomial ℂ) (u : ℝ) :
    ‖P.eval (u : ℂ)‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * (1 + |u|) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    ‖∑ i ∈ P.support, P.coeff i * (u : ℂ) ^ i‖
      ≤ ∑ i ∈ P.support, ‖P.coeff i * (u : ℂ) ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * (1 + |u|) ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hle1 : |u| ^ i ≤ (1 + |u|) ^ i :=
          pow_le_pow_left₀ (abs_nonneg u) (by linarith) i
        have hle2 : (1 + |u|) ^ i ≤ (1 + |u|) ^ P.natDegree :=
          pow_le_pow_right₀ (by linarith [abs_nonneg u])
            (Polynomial.le_natDegree_of_mem_supp i hi)
        exact hle1.trans hle2
    _ = (∑ i ∈ P.support, ‖P.coeff i‖) * (1 + |u|) ^ P.natDegree := (Finset.sum_mul _ _ _).symm

private lemma gaussReal_rapidDecay :
    ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n gaussReal u‖ ≤ C := by
  intro k n
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_gaussReal n
  let A : ℝ := ∑ i ∈ P.support, ‖P.coeff i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨A * (1 + ((k + P.natDegree + 1 : ℕ) : ℝ)) ^ (k + P.natDegree + 1), fun u ↦ ?_⟩
  rw [hP u, norm_mul]
  calc
    (1 + |u|) ^ k * (‖P.eval (u : ℂ)‖ * ‖gaussReal u‖)
      ≤ (1 + |u|) ^ k * ((A * (1 + |u|) ^ P.natDegree) * ‖gaussReal u‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (norm_eval_ofReal_le P u) (norm_nonneg _)
    _ = A * ((1 + |u|) ^ (k + P.natDegree) * ‖gaussReal u‖) := by
        rw [pow_add]
        ring
    _ ≤ A * (1 + ((k + P.natDegree + 1 : ℕ) : ℝ)) ^ (k + P.natDegree + 1) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_norm_gaussReal_le (k + P.natDegree) u) hA

/-- Explicit nonvanishing Gaussian Schwartz function `g ↦ exp (-(M.logNorm g) ^ 2)` on `G`. -/
noncomputable def gaussianSchwartz (M : ModulatedGroup G) : SchwartzFun M :=
  schwartzFunOfLogNorm M
    (f := fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2))
    (by exact contDiff_gaussReal)
    (by exact gaussReal_rapidDecay)

@[simp]
theorem gaussianSchwartz_apply (M : ModulatedGroup G) (g : G) :
    gaussianSchwartz M g = Complex.exp (-(M.logNorm g : ℂ) ^ 2) :=
  rfl

/-- The Gaussian Schwartz function evaluates to `1` at the identity element `1 : G`. -/
theorem gaussianSchwartz_one (M : ModulatedGroup G) : gaussianSchwartz M 1 = 1 := by
  simp

end PullbackDiffOpAndGaussian

end LogNormPullback

end SchwartzBruhat
