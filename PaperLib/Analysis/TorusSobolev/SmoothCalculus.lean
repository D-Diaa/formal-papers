module

public import PaperLib.Analysis.TorusSobolev.SobolevAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Periodic Calculus, Differential Operators, and Trigonometric Modes on Scaled Tori

This module develops the Banach spaces `UnitAddTorus.ContDiffTorus d L r E`
($C^r(\mathbb{T}^d_L; E)$) of $C^r$ periodic functions on the $d$-dimensional scaled torus,
order-lowering and real-to-complex embeddings, coordinate partial derivatives `coordDeriv`, the
smooth periodic Laplacian `laplacian`, Banach-algebra multiplication `mul`, the squared Euclidean
gradient `gradNormSq`, the smooth complex exponential `exp` with quantitative $C^r$ Faà di Bruno
bounds and continuity, smooth Fourier and real trigonometric modes (`fourierMode`, `cosMode`,
`sinMode`) with eigenfunction and product-to-sum identities, and concrete witnesses on
$\mathbb{T}^1_{2\pi}$ under standard Lean axioms.

## Main declarations

* `UnitAddTorus.torusLift`, `UnitAddTorus.periodic_torusLift`, `UnitAddTorus.ContDiffTorus`,
  `UnitAddTorus.ContDiffTorus.instNormedAddCommGroup`,
  `UnitAddTorus.ContDiffTorus.instCompleteSpace`, `UnitAddTorus.ContDiffTorus.toLower`,
  `UnitAddTorus.ContDiffTorus.const`, `UnitAddTorus.ContDiffTorus.ofReal`:
  period-`L` lift, Banach space $C^r(\mathbb{T}^d_L; E)$, order-lowering, constants, and
  real-to-complex embedding.
* `UnitAddTorus.ContDiffTorus.coordDeriv`, `UnitAddTorus.ContDiffTorus.laplacian`,
  `UnitAddTorus.ContDiffTorus.mul`, `UnitAddTorus.ContDiffTorus.norm_mul_le`,
  `UnitAddTorus.ContDiffTorus.coordDeriv_mul`, `UnitAddTorus.ContDiffTorus.gradNormSq`,
  `UnitAddTorus.ContDiffTorus.continuous_gradNormSq`, `UnitAddTorus.ContDiffTorus.exp`,
  `UnitAddTorus.ContDiffTorus.coordDeriv_exp`, `UnitAddTorus.ContDiffTorus.norm_exp_le`,
  `UnitAddTorus.ContDiffTorus.continuous_exp`:
  smooth coordinate derivatives, periodic Laplacian, pointwise product, Leibniz rule, squared
  Euclidean gradient, and complex exponential calculus.
* `UnitAddTorus.ContDiffTorus.fourierMode`, `UnitAddTorus.ContDiffTorus.cosMode`,
  `UnitAddTorus.ContDiffTorus.sinMode`, `UnitAddTorus.ContDiffTorus.coordDeriv_fourierMode`,
  `UnitAddTorus.ContDiffTorus.laplacian_fourierMode`,
  `UnitAddTorus.ContDiffTorus.coordDeriv_cosMode`, `UnitAddTorus.ContDiffTorus.coordDeriv_sinMode`,
  `UnitAddTorus.ContDiffTorus.mul_cosMode_cosMode`,
  `UnitAddTorus.ContDiffTorus.mul_sinMode_sinMode`,
  `UnitAddTorus.ContDiffTorus.mul_sinMode_cosMode`,
  `UnitAddTorus.ContDiffTorus.witness_smoothCalculus_two_pi_dim1`:
  smooth trigonometric modes, eigenfunction and product-to-sum laws, and $\mathbb{T}^1_{2\pi}$
  witnesses.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Periodic Lift and Banach Space `ContDiffTorus d L r E` -/

section TorusLift

/-- Rescaled periodic lift of a function `f : UnitAddTorus (Fin d) → X` to `Fin d → ℝ` with
period `L : ℝ`, mapping `x` to `f (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle))`. -/
def torusLift {d : ℕ} {X : Type*} (L : ℝ) (f : UnitAddTorus (Fin d) → X) (x : Fin d → ℝ) : X :=
  f (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `torusLift`. -/
theorem torusLift_def {d : ℕ} {X : Type*} (L : ℝ) (f : UnitAddTorus (Fin d) → X) :
    torusLift L f = fun x : Fin d → ℝ ↦ f (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle)) := by rfl

/-- Pointwise evaluation of `torusLift`. -/
@[simp, grind =] theorem torusLift_apply {d : ℕ} {X : Type*} (L : ℝ)
    (f : UnitAddTorus (Fin d) → X) (x : Fin d → ℝ) :
    torusLift L f x = f (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle)) := by rfl

/-- At `L = 1`, `torusLift 1 f x = f (fun i ↦ (x i : UnitAddCircle))`. -/
theorem torusLift_one_apply {d : ℕ} {X : Type*} (f : UnitAddTorus (Fin d) → X)
    (x : Fin d → ℝ) : torusLift 1 f x = f (fun i ↦ (x i : UnitAddCircle)) := by
  simp [torusLift_apply]

/-- Scaling relation `torusLift L f x = torusLift 1 f (L⁻¹ • x)`. -/
theorem torusLift_eq_torusLift_one_smul {d : ℕ} {X : Type*} (L : ℝ)
    (f : UnitAddTorus (Fin d) → X) (x : Fin d → ℝ) :
    torusLift L f x = torusLift 1 f (L⁻¹ • x) := by simp [torusLift_apply]

/-- Converse scaling relation `torusLift 1 f x = torusLift L f (L • x)` for `L ≠ 0`. -/
theorem torusLift_one_eq_torusLift_smul {d : ℕ} {X : Type*} {L : ℝ} (hL : L ≠ 0)
    (f : UnitAddTorus (Fin d) → X) (x : Fin d → ℝ) :
    torusLift 1 f x = torusLift L f (L • x) := by simp [torusLift_apply, inv_mul_cancel_left₀ hL]

/-- Periodicity of `torusLift L f` under shifts in `L • ℤ^d` when `L ≠ 0`. -/
theorem periodic_torusLift {d : ℕ} {X : Type*} {L : ℝ} (hL : L ≠ 0)
    (f : UnitAddTorus (Fin d) → X) (m : Fin d → ℤ) :
    Function.Periodic (torusLift L f) (fun i ↦ L * (m i : ℝ)) := fun x ↦ by
  have h1 := TauCeti.UnitAddTorus.periodic_comp_coe f m (L⁻¹ • x)
  have hshift : (fun i : Fin d ↦ ((L⁻¹ * (x i + L * (m i : ℝ)) : ℝ) : UnitAddCircle)) =
      fun i ↦ ((((L⁻¹ • x) + fun j ↦ (m j : ℝ)) i : ℝ) : UnitAddCircle) := by
    ext i; congr 1; simp [Pi.add_apply, mul_add, inv_mul_cancel_left₀ hL]
  rw [torusLift_apply, torusLift_apply]; exact (congrArg f hshift).trans h1

@[simp] private theorem torusLift_zero {d : ℕ} {E : Type*} [Zero E] (L : ℝ) :
    torusLift L (0 : UnitAddTorus (Fin d) → E) = 0 := by ext; simp

private theorem torusLift_add {d : ℕ} {E : Type*} [Add E] (L : ℝ) (f g : UnitAddTorus (Fin d) → E) :
    torusLift L (f + g) = torusLift L f + torusLift L g := by ext; simp

private theorem torusLift_neg {d : ℕ} {E : Type*} [Neg E] (L : ℝ) (f : UnitAddTorus (Fin d) → E) :
    torusLift L (-f) = -torusLift L f := by ext; simp

private theorem torusLift_sub {d : ℕ} {E : Type*} [Sub E] (L : ℝ) (f g : UnitAddTorus (Fin d) → E) :
    torusLift L (f - g) = torusLift L f - torusLift L g := by ext; simp

private theorem torusLift_smul {d : ℕ} {𝕜 E : Type*} [SMul 𝕜 E] (L : ℝ) (c : 𝕜)
    (f : UnitAddTorus (Fin d) → E) : torusLift L (c • f) = c • torusLift L f := by ext; simp

end TorusLift

/-- **Banach space of $C^r$ periodic functions** $C^r(\mathbb{T}^d_L; E)$ on `UnitAddTorus (Fin d)`
whose period-`L` lift `torusLift L toFun : (Fin d → ℝ) → E` is `r` times continuously
differentiable over `ℝ`. -/
structure ContDiffTorus (d : ℕ) (L : ℝ) (r : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function on `UnitAddTorus (Fin d)`. -/
  toFun : UnitAddTorus (Fin d) → E
  /-- Continuous differentiability of order `r` of the period-`L` lift. -/
  contDiff_lift : ContDiff ℝ r (torusLift L toFun)

namespace ContDiffTorus

section BasicInstances

variable {d : ℕ} {L : ℝ} {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` instance coercing `ContDiffTorus d L r E` to `UnitAddTorus (Fin d) → E`. -/
instance instFunLike : FunLike (ContDiffTorus d L r E) (UnitAddTorus (Fin d)) E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : ContDiffTorus d L r E) : f.toFun = ⇑f := by rfl

/-- Evaluation of `ContDiffTorus.mk`. -/
theorem coe_mk (f : UnitAddTorus (Fin d) → E) (hf : ContDiff ℝ r (torusLift L f)) :
    ⇑(mk f hf) = f := by rfl

/-- Pointwise evaluation of `ContDiffTorus.mk`. -/
@[simp] theorem mk_apply (f : UnitAddTorus (Fin d) → E) (hf : ContDiff ℝ r (torusLift L f))
    (z : UnitAddTorus (Fin d)) : (mk f hf) z = f z := by rfl

/-- Pointwise extensionality for `ContDiffTorus`. -/
@[ext] theorem ext {f g : ContDiffTorus d L r E} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Extensionality for `ContDiffTorus` via pointwise evaluation. -/
theorem ext_iff' {f g : ContDiffTorus d L r E} : f = g ↔ ∀ z, f z = g z := DFunLike.ext_iff

private theorem ext_torusLift (hL : L ≠ 0) {f g : ContDiffTorus d L r E}
    (h : ∀ x : Fin d → ℝ, torusLift L f x = torusLift L g x) : f = g := by
  ext z; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have h1 := (torusLift_one_apply f x).symm.trans (torusLift_one_eq_torusLift_smul hL f x)
  have h2 := (torusLift_one_apply g x).symm.trans (torusLift_one_eq_torusLift_smul hL g x)
  exact h1.trans ((h (L • x)).trans h2.symm)

/-- The period-`L` lift `torusLift L f` is `C^r` over `ℝ`. -/
theorem contDiff_torusLift (f : ContDiffTorus d L r E) : ContDiff ℝ r (torusLift L f) :=
  f.contDiff_lift

/-- When `L ≠ 0`, the unit-period lift `torusLift 1 f` is also `C^r` over `ℝ`. -/
theorem contDiff_torusLift_one (f : ContDiffTorus d L r E) (hL : L ≠ 0) :
    ContDiff ℝ r (torusLift 1 f) := by
  rw [funext (torusLift_one_eq_torusLift_smul hL f)]
  exact f.contDiff_torusLift.comp (contDiff_id.const_smul L)

/-- Every element of `ContDiffTorus d L r E` (`0 < L`) is continuous on `UnitAddTorus (Fin d)`. -/
theorem continuous [hL : Fact (0 < L)] (f : ContDiffTorus d L r E) : Continuous f := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  simpa only [Function.comp_def, ← torusLift_one_apply] using
    (f.contDiff_torusLift_one hL.out.ne').continuous

/-- Zero element of `ContDiffTorus d L r E`. -/
instance instZero : Zero (ContDiffTorus d L r E) :=
  ⟨⟨0, by rw [torusLift_zero]; exact contDiff_const⟩⟩

/-- Addition on `ContDiffTorus d L r E`. -/
instance instAdd : Add (ContDiffTorus d L r E) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by rw [torusLift_add]; exact f.contDiff_torusLift.add g.contDiff_torusLift⟩⟩

/-- Negation on `ContDiffTorus d L r E`. -/
instance instNeg : Neg (ContDiffTorus d L r E) :=
  ⟨fun f ↦ ⟨-⇑f, by rw [torusLift_neg]; exact f.contDiff_torusLift.neg⟩⟩

/-- Subtraction on `ContDiffTorus d L r E`. -/
instance instSub : Sub (ContDiffTorus d L r E) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by rw [torusLift_sub]; exact f.contDiff_torusLift.sub g.contDiff_torusLift⟩⟩

/-- Real scalar multiplication on `ContDiffTorus d L r E`. -/
instance instSMulReal : SMul ℝ (ContDiffTorus d L r E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by rw [torusLift_smul]; exact f.contDiff_torusLift.const_smul c⟩⟩

/-- Natural-number scalar multiplication on `ContDiffTorus d L r E`. -/
instance instSMulNat : SMul ℕ (ContDiffTorus d L r E) := ⟨fun n f ↦ (n : ℝ) • f⟩

/-- Integer scalar multiplication on `ContDiffTorus d L r E`. -/
instance instSMulInt : SMul ℤ (ContDiffTorus d L r E) := ⟨fun n f ↦ (n : ℝ) • f⟩

theorem coe_zero : ⇑(0 : ContDiffTorus d L r E) = 0 := by rfl

theorem coe_add (f g : ContDiffTorus d L r E) : ⇑(f + g) = ⇑f + ⇑g := by rfl

theorem coe_neg (f : ContDiffTorus d L r E) : ⇑(-f) = -⇑f := by rfl

theorem coe_sub (f g : ContDiffTorus d L r E) : ⇑(f - g) = ⇑f - ⇑g := by rfl

theorem coe_smul (c : ℝ) (f : ContDiffTorus d L r E) : ⇑(c • f) = c • ⇑f := by rfl

@[simp] theorem zero_apply (z : UnitAddTorus (Fin d)) : (0 : ContDiffTorus d L r E) z = 0 := by rfl

@[simp] theorem add_apply (f g : ContDiffTorus d L r E) (z : UnitAddTorus (Fin d)) :
    (f + g) z = f z + g z := by rfl

@[simp] theorem neg_apply (f : ContDiffTorus d L r E) (z : UnitAddTorus (Fin d)) :
    (-f) z = -f z := by rfl

@[simp] theorem sub_apply (f g : ContDiffTorus d L r E) (z : UnitAddTorus (Fin d)) :
    (f - g) z = f z - g z := by rfl

@[simp] theorem smul_apply (c : ℝ) (f : ContDiffTorus d L r E) (z : UnitAddTorus (Fin d)) :
    (c • f) z = c • f z := by rfl

/-- Additive commutative group structure on `ContDiffTorus d L r E`. -/
instance instAddCommGroup : AddCommGroup (ContDiffTorus d L r E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ (coe_smul (n : ℝ) f).trans (Nat.cast_smul_eq_nsmul ℝ n ⇑f))
    (fun f n ↦ (coe_smul (n : ℝ) f).trans (Int.cast_smul_eq_zsmul ℝ n ⇑f))

/-- Real module structure on `ContDiffTorus d L r E`. -/
instance instModuleReal : Module ℝ (ContDiffTorus d L r E) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_smul

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ContDiffTorus d L r E) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (AddMonoidHom.mk' DFunLike.coe coe_add) f s

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ContDiffTorus d L r E)
    (z : UnitAddTorus (Fin d)) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  rw [coe_sum, Finset.sum_apply]

/-- Complex scalar multiplication on `ContDiffTorus d L r E` when `[NormedSpace ℂ E]`. -/
instance instSMulComplex [NormedSpace ℂ E] : SMul ℂ (ContDiffTorus d L r E) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by
    have hclm : ContDiff ℝ r (fun v : E ↦ c • v) :=
      (ContinuousLinearMap.lsmul ℝ ℂ c : E →L[ℝ] E).contDiff
    have heq : torusLift L (c • ⇑f) = (fun v : E ↦ c • v) ∘ torusLift L f := by ext; simp
    rw [heq]; exact hclm.comp f.contDiff_torusLift⟩⟩

theorem coe_smul_complex [NormedSpace ℂ E] (c : ℂ) (f : ContDiffTorus d L r E) :
    ⇑(c • f) = c • ⇑f := by rfl

@[simp] theorem smul_complex_apply [NormedSpace ℂ E] (c : ℂ) (f : ContDiffTorus d L r E)
    (z : UnitAddTorus (Fin d)) : (c • f) z = c • f z := by rfl

/-- Complex module structure on `ContDiffTorus d L r E` when `[NormedSpace ℂ E]`. -/
instance instModuleComplex [NormedSpace ℂ E] : Module ℂ (ContDiffTorus d L r E) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_smul_complex

instance instIsScalarTowerRealComplex [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    IsScalarTower ℝ ℂ (ContDiffTorus d L r E) :=
  ⟨fun a c f ↦ DFunLike.ext _ _ fun z ↦ smul_assoc a c (f z)⟩

end BasicInstances

section NormDef

variable {d : ℕ} {L : ℝ} {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $C^r$ norm on `ContDiffTorus d L r E`:
`‖f‖ = ∑ j ∈ Finset.range (r + 1), sSup (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖)`.
-/
instance instNorm : Norm (ContDiffTorus d L r E) where
  norm f := ∑ j ∈ Finset.range (r + 1),
    sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖)

/-- Explicit formula for the norm on `ContDiffTorus d L r E`. -/
theorem norm_def (f : ContDiffTorus d L r E) :
    ‖f‖ = ∑ j ∈ Finset.range (r + 1),
      sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖) := by rfl

end NormDef

section NormAndCompleteness

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem bddAbove_range_norm_iteratedFDeriv (f : ContDiffTorus d L r E)
    {j : ℕ} (hj : j ≤ r) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖) := by
  have hc1 : Continuous (iteratedFDeriv ℝ j fun x : Fin d → ℝ ↦
      f fun i ↦ (x i : UnitAddCircle)) := by
    simpa only [← torusLift_one_apply] using
      (f.contDiff_torusLift_one hL.out.ne').continuous_iteratedFDeriv (mod_cast hj)
  obtain ⟨g, hg, hgx⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hc1
    fun m ↦ Function.Periodic.iteratedFDeriv (TauCeti.UnitAddTorus.periodic_comp_coe (⇑f) m) j
  let gC : C(UnitAddTorus (Fin d), (Fin d → ℝ) [×j]→L[ℝ] E) := ⟨g, hg⟩
  refine ⟨‖L⁻¹‖ ^ j * ‖gC‖, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  rw [funext (torusLift_eq_torusLift_one_smul L f), TauCeti.norm_iteratedFDeriv_comp_const_smul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [funext (torusLift_one_apply f), ← hgx (L⁻¹ • x)]; exact gC.norm_coe_le_norm _

private theorem sSup_norm_iteratedFDeriv_nonneg (f : ContDiffTorus d L r E) (j : ℕ) :
    0 ≤ sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖) := by
  by_cases hj : j ≤ r
  · exact (norm_nonneg _).trans (le_csSup (bddAbove_range_norm_iteratedFDeriv f hj) ⟨0, rfl⟩)
  · exact Real.sSup_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ norm_nonneg _

private theorem norm_iteratedFDeriv_le_sSup (f : ContDiffTorus d L r E) {j : ℕ} (hj : j ≤ r)
    (x : Fin d → ℝ) : ‖iteratedFDeriv ℝ j (torusLift L f) x‖ ≤
      sSup (Set.range fun y : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) y‖) :=
  le_csSup (bddAbove_range_norm_iteratedFDeriv f hj) ⟨x, rfl⟩

omit hL in
private theorem sSup_iteratedFDeriv_le_of_forall {f : ContDiffTorus d L r E} {j : ℕ} {M : ℝ}
    (hM : ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ j (torusLift L f) x‖ ≤ M) :
    sSup (Set.range fun y : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) y‖) ≤ M :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hM x)

/-- `NormedAddCommGroup` structure on `ContDiffTorus d L r E` for `[Fact (0 < L)]`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffTorus d L r E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        change ‖(0 : ContDiffTorus d L r E)‖ = 0; rw [norm_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [coe_zero, torusLift_zero]
        have hrng : (Set.range fun x : Fin d → ℝ ↦
            ‖iteratedFDeriv ℝ j (0 : (Fin d → ℝ) → E) x‖) = {0} := by ext y; simp
        rw [hrng, csSup_singleton]
      neg' := fun f ↦ by
        change ‖-f‖ = ‖f‖; rw [norm_def, norm_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coe_neg, torusLift_neg]; simp only [iteratedFDeriv_neg_apply, norm_neg]
      add_le' := fun f g ↦ by
        change ‖f + g‖ ≤ ‖f‖ + ‖g‖; rw [norm_def, norm_def, norm_def, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        refine sSup_iteratedFDeriv_le_of_forall fun x ↦ ?_
        rw [coe_add, torusLift_add, iteratedFDeriv_add_apply
          ((f.contDiff_torusLift.of_le (mod_cast hj')).contDiffAt)
          ((g.contDiff_torusLift.of_le (mod_cast hj')).contDiffAt)]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_iteratedFDeriv_le_sSup f hj' x) (norm_iteratedFDeriv_le_sSup g hj' x))
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        change ‖f‖ = 0 at hf; apply DFunLike.ext; intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        have h0_le : sSup (Set.range fun y : Fin d → ℝ ↦
            ‖iteratedFDeriv ℝ 0 (torusLift L f) y‖) ≤ ‖f‖ := by
          rw [norm_def]
          exact Finset.single_le_sum (fun j _ ↦ sSup_norm_iteratedFDeriv_nonneg f j)
            (Finset.mem_range.2 (Nat.succ_pos r))
        have hx : ‖torusLift L f (L • x)‖ ≤ 0 := by
          simpa only [norm_iteratedFDeriv_zero, hf] using
            (norm_iteratedFDeriv_le_sSup f (Nat.zero_le r) (L • x)).trans h0_le
        have hzx : f (fun i ↦ (x i : UnitAddCircle)) = torusLift L f (L • x) :=
          (torusLift_one_apply f x).symm.trans (torusLift_one_eq_torusLift_smul hL.out.ne' f x)
        rw [hzx, zero_apply]; exact norm_le_zero_iff.1 hx }

/-- `NormedSpace ℝ` structure on `ContDiffTorus d L r E`. -/
instance instNormedSpaceReal : NormedSpace ℝ (ContDiffTorus d L r E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine sSup_iteratedFDeriv_le_of_forall fun x ↦ ?_
    rw [coe_smul, torusLift_smul, iteratedFDeriv_const_smul_apply
      ((f.contDiff_torusLift.of_le (mod_cast hj')).contDiffAt), norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sSup f hj' x) (norm_nonneg c)

/-- `NormedSpace ℂ` structure on `ContDiffTorus d L r E` when `[NormedSpace ℂ E]`. -/
instance instNormedSpaceComplex [NormedSpace ℂ E] : NormedSpace ℂ (ContDiffTorus d L r E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine sSup_iteratedFDeriv_le_of_forall fun x ↦ ?_
    let S : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ c
    have hsmul : torusLift L ⇑(c • f) = S ∘ torusLift L f := by ext; simp [S]
    rw [hsmul]
    refine (S.norm_iteratedFDeriv_comp_left f.contDiff_torusLift.contDiffAt
      (mod_cast hj')).trans ?_
    exact mul_le_mul (ContinuousLinearMap.opNorm_lsmul_apply_le c)
      (norm_iteratedFDeriv_le_sSup f hj' x) (norm_nonneg _) (norm_nonneg c)

/-- Each iterated derivative of `torusLift L f` of order `j ≤ r` is bounded by `‖f‖`. -/
theorem norm_iteratedFDeriv_torusLift_le (f : ContDiffTorus d L r E) {j : ℕ} (hj : j ≤ r)
    (x : Fin d → ℝ) : ‖iteratedFDeriv ℝ j (torusLift L f) x‖ ≤ ‖f‖ := by
  refine (norm_iteratedFDeriv_le_sSup f hj x).trans ?_; rw [norm_def]
  exact Finset.single_le_sum (fun i _ ↦ sSup_norm_iteratedFDeriv_nonneg f i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- Pointwise evaluation bound `‖f z‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : ContDiffTorus d L r E) (z : UnitAddTorus (Fin d)) : ‖f z‖ ≤ ‖f‖ := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hzx : f (fun i ↦ (x i : UnitAddCircle)) = torusLift L f (L • x) :=
    (torusLift_one_apply f x).symm.trans (torusLift_one_eq_torusLift_smul hL.out.ne' f x)
  rw [hzx, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := torusLift L f)]
  exact norm_iteratedFDeriv_torusLift_le f (Nat.zero_le r) (L • x)

omit hL in
/-- Criterion bounding `‖f‖` by `(r + 1) * M` from uniform bounds on all iterated derivatives up to
order `r`. -/
theorem norm_le_of_forall_le (f : ContDiffTorus d L r E) {M : ℝ}
    (hM : ∀ j ≤ r, ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ j (torusLift L f) x‖ ≤ M) :
    ‖f‖ ≤ (r + 1 : ℝ) * M := by
  rw [norm_def]
  calc
    ∑ j ∈ Finset.range (r + 1),
        sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖)
        ≤ ∑ _j ∈ Finset.range (r + 1), M := Finset.sum_le_sum fun j hj ↦
            sSup_iteratedFDeriv_le_of_forall (hM j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = (r + 1 : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Shortcut instance for bounded continuous multilinear jet fields in the completeness proof. -/
local instance instNormedAddCommGroupBCFJet (j : ℕ) :
    NormedAddCommGroup ((Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×j]→L[ℝ] E)) := inferInstance

/-- Shortcut real normed space instance for bounded continuous multilinear jet fields. -/
local instance instNormedSpaceBCFJet (j : ℕ) :
    NormedSpace ℝ ((Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×j]→L[ℝ] E)) := inferInstance

/-- Shortcut completeness instance for bounded continuous multilinear jet fields. -/
local instance instCompleteSpaceBCFJet [CompleteSpace E] (j : ℕ) :
    CompleteSpace ((Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×j]→L[ℝ] E)) := inferInstance

private def toBCFJet (f : ContDiffTorus d L r E) (j : Fin (r + 1)) :
    (Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×(j : ℕ)]→L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ j (torusLift L f))
    (f.contDiff_torusLift.continuous_iteratedFDeriv (mod_cast Fin.is_le j))
    ‖f‖ (norm_iteratedFDeriv_torusLift_le f (Fin.is_le j))

private theorem toBCFJet_apply (f : ContDiffTorus d L r E) (j : Fin (r + 1)) (x : Fin d → ℝ) :
    toBCFJet f j x = iteratedFDeriv ℝ j (torusLift L f) x := rfl

private theorem norm_toBCFJet_eq (f : ContDiffTorus d L r E) (j : Fin (r + 1)) :
    ‖toBCFJet f j‖ =
      sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L f) x‖) := by
  apply le_antisymm
  · refine (BoundedContinuousFunction.norm_le (sSup_norm_iteratedFDeriv_nonneg f j)).2 fun x ↦
      norm_iteratedFDeriv_le_sSup f (Fin.is_le j) x
  · exact sSup_iteratedFDeriv_le_of_forall fun x ↦ (toBCFJet f j).norm_coe_le_norm x

private def toJetPiLp (f : ContDiffTorus d L r E) :
    PiLp 1 (fun j : Fin (r + 1) ↦ (Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×(j : ℕ)]→L[ℝ] E)) :=
  WithLp.toLp 1 (toBCFJet f)

private theorem isometry_toJetPiLp :
    Isometry (toJetPiLp (d := d) (L := L) (r := r) (E := E)) := by
  have hadd : ∀ f g : ContDiffTorus d L r E, toJetPiLp (f + g) = toJetPiLp f + toJetPiLp g := by
    intro f g; apply WithLp.ofLp_injective 1; funext j; ext1 x
    simp only [toJetPiLp, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply,
      _root_.add_apply, toBCFJet_apply, coe_add, torusLift_add]
    exact iteratedFDeriv_add_apply ((f.contDiff_torusLift.of_le (mod_cast Fin.is_le j)).contDiffAt)
      ((g.contDiff_torusLift.of_le (mod_cast Fin.is_le j)).contDiffAt)
  have hzero : toJetPiLp (0 : ContDiffTorus d L r E) = 0 := by
    apply WithLp.ofLp_injective 1; funext j; ext1 x
    simp only [toJetPiLp, WithLp.ofLp_zero, WithLp.ofLp_toLp, Pi.zero_apply,
      FunLike.coe_zero, toBCFJet_apply, coe_zero, torusLift_zero]; simp
  let hom : ContDiffTorus d L r E →+
      PiLp 1 (fun j : Fin (r + 1) ↦ (Fin d → ℝ) →ᵇ ((Fin d → ℝ) [×(j : ℕ)]→L[ℝ] E)) :=
    { toFun := toJetPiLp, map_zero' := hzero, map_add' := hadd }
  exact AddMonoidHomClass.isometry_of_norm hom fun f ↦ by
    change ‖toJetPiLp f‖ = ‖f‖; rw [PiLp.norm_eq_of_L1, norm_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ norm_toBCFJet_eq f j

/-- `ContDiffTorus d L r E` is a Banach space whenever `E` is complete and `0 < L`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ContDiffTorus d L r E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso := isometry_toJetPiLp (d := d) (L := L) (r := r) (E := E)
  obtain ⟨J, hJlim⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  have hproj (j : Fin (r + 1)) : Tendsto (fun n ↦ toBCFJet (u n) j) atTop (𝓝 (J.ofLp j)) :=
    ((continuous_apply j).tendsto J.ofLp).comp ((PiLp.continuous_ofLp 1 _).tendsto J |>.comp hJlim)
  let curryL (j : ℕ) :
      ((Fin d → ℝ) [×j + 1]→L[ℝ] E) →L[ℝ] (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) [×j]→L[ℝ] E) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Fin d → ℝ)
      E).toContinuousLinearEquiv
  have hderiv (j : Fin r) (x : Fin d → ℝ) :
      HasFDerivAt (fun y : Fin d → ℝ ↦ J.ofLp j.castSucc y) (curryL j (J.ofLp j.succ x)) x := by
    apply hasFDerivAt_of_tendstoUniformly (f := fun n y ↦ toBCFJet (u n) j.castSucc y)
      (f' := fun n y ↦ curryL j (toBCFJet (u n) j.succ y))
      (g := fun y ↦ J.ofLp j.castSucc y) (g' := fun y ↦ curryL j (J.ofLp j.succ y)) (l := atTop)
    · exact (curryL j).uniformContinuous.comp_tendstoUniformly
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hproj j.succ))
    · intro n y
      have hd := ((u n).contDiff_torusLift.differentiable_iteratedFDeriv (m := j)
        (mod_cast j.2) y).hasFDerivAt
      rwa [fderiv_iteratedFDeriv, Function.comp_apply] at hd
    · exact fun y ↦
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hproj j.castSucc)).tendsto_at y
  let G : (Fin d → ℝ) → E := fun x ↦ (J.ofLp ⟨0, Nat.succ_pos r⟩ x).curry0
  let p : (Fin d → ℝ) → FormalMultilinearSeries ℝ (Fin d → ℝ) E :=
    fun x m ↦ if hm : m < r + 1 then J.ofLp ⟨m, hm⟩ x else 0
  have hp_lt (x : Fin d → ℝ) {m : ℕ} (hm : m < r + 1) : p x m = J.ofLp ⟨m, hm⟩ x := by
    dsimp only [p]; split_ifs; rfl
  have hp : HasFTaylorSeriesUpTo r G p :=
    { zero_eq := fun x ↦ by rw [hp_lt x (Nat.succ_pos r)]
      fderiv := fun m hm x ↦ by
        have hmr : m < r := by exact_mod_cast hm
        have hfun : (fun y ↦ p y m) = fun y ↦ J.ofLp (⟨m, hmr⟩ : Fin r).castSucc y :=
          funext fun y ↦ hp_lt y (Nat.lt_succ_of_lt hmr)
        have hval : (p x (m + 1)).curryLeft = curryL m (J.ofLp (⟨m, hmr⟩ : Fin r).succ x) := by
          rw [hp_lt x (Nat.succ_lt_succ hmr)]; ext v w; simp [curryL]
        rw [hfun, hval]; exact hderiv ⟨m, hmr⟩ x
      cont := fun m hm ↦ by
        have hmr : m < r + 1 := Nat.lt_succ_of_le (by exact_mod_cast hm)
        rw [show (fun y ↦ p y m) = fun y ↦ J.ofLp ⟨m, hmr⟩ y from funext fun y ↦ hp_lt y hmr]
        exact (J.ofLp ⟨m, hmr⟩).continuous }
  have hG_cd : ContDiff ℝ r G := hp.contDiff
  have hG_jet (j : Fin (r + 1)) (x : Fin d → ℝ) : iteratedFDeriv ℝ j G x = J.ofLp j x := by
    rw [← hp.eq_iteratedFDeriv (mod_cast Fin.is_le j) x, hp_lt x j.2]
  have hGn_lim (x : Fin d → ℝ) : Tendsto (fun n ↦ torusLift L (u n) x) atTop (𝓝 (G x)) := by
    have h0 := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (hproj ⟨0, Nat.succ_pos r⟩)).tendsto_at x
    refine (((continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) E).continuous.tendsto _).comp h0).congr
      fun n ↦ iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := torusLift L (u n)) (x := x) ![]
  have hper1 : ∀ m : Fin d → ℤ, Function.Periodic (fun x ↦ G (L • x)) (fun i ↦ (m i : ℝ)) := by
    intro m x; dsimp only
    have hshift : L • (x + fun i ↦ (m i : ℝ)) = L • x + fun i ↦ L * (m i : ℝ) := by
      ext i; simp [Pi.add_apply, mul_add]
    rw [hshift]; refine tendsto_nhds_unique (hGn_lim _) ?_
    simpa only [periodic_torusLift hL.out.ne' (u _) m (L • x)] using hGn_lim (L • x)
  obtain ⟨g, _, hgx⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (G := fun x ↦ G (L • x))
    (hG_cd.continuous.comp (continuous_id.const_smul L)) hper1
  have hlift_g : torusLift L g = G := by
    funext x
    have hx : g (fun i ↦ (((L⁻¹ • x) i : ℝ) : UnitAddCircle)) = G (L • (L⁻¹ • x)) := hgx (L⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hL.out.ne', one_smul] at hx
    exact (torusLift_apply L g x).trans hx
  let gT : ContDiffTorus d L r E := ⟨g, hlift_g.symm ▸ hG_cd⟩
  have hJet_eq : toJetPiLp gT = J := by
    apply WithLp.ofLp_injective 1; funext j; ext1 x
    simp only [toJetPiLp, WithLp.ofLp_toLp, toBCFJet_apply, gT, coe_mk, hlift_g, hG_jet]
  refine ⟨gT, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hJlim ε hε
  exact ⟨N, fun n hn ↦ by rw [← hiso.dist_eq, hJet_eq]; exact hN n hn⟩

end NormAndCompleteness

section GeneralL

variable {d : ℕ} {L : ℝ}

/-- The period-`L` lift of a constant function is `C^r` over `ℝ`. -/
theorem contDiff_torusLift_const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : ContDiff ℝ r (torusLift L fun _ : UnitAddTorus (Fin d) ↦ c) := by
  rw [torusLift_def]; exact contDiff_const

/-- Constant function `c : E` as an element of `ContDiffTorus d L r E`. -/
def const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ContDiffTorus d L r E := ⟨fun _ ↦ c, contDiff_torusLift_const c⟩

/-- Definitional unfolding of `ContDiffTorus.const`. -/
theorem const_def {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    const (d := d) (L := L) (r := r) c = ⟨fun _ ↦ c, contDiff_torusLift_const c⟩ := by rfl

theorem coe_const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ⇑(const (d := d) (L := L) (r := r) c) = Function.const (UnitAddTorus (Fin d)) c := by rfl

@[simp, grind =] theorem const_apply {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (z : UnitAddTorus (Fin d)) : const (d := d) (L := L) (r := r) c z = c := by rfl

@[simp] theorem const_zero {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    const (d := d) (L := L) (r := r) (0 : E) = 0 := by rfl

theorem const_add {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    const (d := d) (L := L) (r := r) (a + b) =
      const (d := d) (L := L) (r := r) a + const (d := d) (L := L) (r := r) b := by rfl

theorem const_smul {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (c : E) :
    const (d := d) (L := L) (r := r) (a • c) = a • const (d := d) (L := L) (r := r) c := by rfl

/-- Norm of a constant function `const c` in `ContDiffTorus d L r E` equals `‖c‖`. -/
@[simp] theorem norm_const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ‖const (d := d) (L := L) (r := r) c‖ = ‖c‖ := by
  rw [norm_def, Finset.sum_range_succ']
  have hl : torusLift L ⇑(const (d := d) (L := L) (r := r) c) = fun _ ↦ c := rfl
  rw [hl]
  have h0 : sSup (Set.range fun x : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ 0 (fun _ : Fin d → ℝ ↦ c) x‖) = ‖c‖ := by
    have hrng : (Set.range fun x : Fin d → ℝ ↦
        ‖iteratedFDeriv ℝ 0 (fun _ : Fin d → ℝ ↦ c) x‖) = {‖c‖} := by
      ext y; simp [norm_iteratedFDeriv_zero]
    rw [hrng, csSup_singleton]
  have hsucc : ∑ k ∈ Finset.range r, sSup (Set.range fun x : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ (k + 1) (fun _ : Fin d → ℝ ↦ c) x‖) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hrng : (Set.range fun x : Fin d → ℝ ↦
        ‖iteratedFDeriv ℝ (k + 1) (fun _ : Fin d → ℝ ↦ c) x‖) = {0} := by
      ext y; simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    rw [hrng, csSup_singleton]
  rw [h0, hsucc, zero_add]

private theorem contDiff_torusLift_ofReal {r : ℕ} (f : ContDiffTorus d L r ℝ) :
    ContDiff ℝ r (torusLift L fun z ↦ (f z : ℂ)) := by
  have heq : (torusLift L fun z ↦ (f z : ℂ)) = Complex.ofRealCLM ∘ torusLift L f := rfl
  rw [heq]; exact Complex.ofRealCLM.contDiff.comp f.contDiff_torusLift

/-- The period-`L` lift of a pointwise product in `ContDiffTorus d L r A` is `C^r`. -/
theorem contDiff_torusLift_mul {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) : ContDiff ℝ r (torusLift L fun z ↦ f z * g z) := by
  have heq : (torusLift L fun z ↦ f z * g z) = fun x ↦ torusLift L f x * torusLift L g x := rfl
  rw [heq]; exact f.contDiff_torusLift.mul g.contDiff_torusLift

/-- Pointwise multiplication on `ContDiffTorus d L r A` for any normed `ℝ`-algebra `A`. -/
def mul {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) : ContDiffTorus d L r A :=
  ⟨fun z ↦ f z * g z, contDiff_torusLift_mul f g⟩

/-- Definitional unfolding of `ContDiffTorus.mul`. -/
theorem mul_def {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) :
    mul f g = ⟨fun z ↦ f z * g z, contDiff_torusLift_mul f g⟩ := by rfl

theorem coe_mul {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) : ⇑(mul f g) = fun z ↦ f z * g z := by rfl

@[simp, grind =] theorem mul_apply {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) (z : UnitAddTorus (Fin d)) : mul f g z = f z * g z := by rfl

/-- The period-`L` lift of `fun z ↦ Complex.exp (φ z)` is `C^r` over `ℝ`. -/
theorem contDiff_torusLift_exp {r : ℕ} (φ : ContDiffTorus d L r ℂ) :
    ContDiff ℝ r (torusLift L fun z ↦ Complex.exp (φ z)) := by
  have heq : (torusLift L fun z ↦ Complex.exp (φ z)) = Complex.exp ∘ torusLift L φ := rfl
  rw [heq]; exact Complex.contDiff_exp.comp φ.contDiff_torusLift

/-- Pointwise complex exponential `exp φ : ContDiffTorus d L r ℂ`. -/
def exp {r : ℕ} (φ : ContDiffTorus d L r ℂ) : ContDiffTorus d L r ℂ :=
  ⟨fun z ↦ Complex.exp (φ z), contDiff_torusLift_exp φ⟩

/-- Definitional unfolding of `ContDiffTorus.exp`. -/
theorem exp_def {r : ℕ} (φ : ContDiffTorus d L r ℂ) :
    exp φ = ⟨fun z ↦ Complex.exp (φ z), contDiff_torusLift_exp φ⟩ := by rfl

theorem coe_exp {r : ℕ} (φ : ContDiffTorus d L r ℂ) :
    ⇑(exp φ) = fun z ↦ Complex.exp (φ z) := by rfl

@[simp, grind =] theorem exp_apply {r : ℕ} (φ : ContDiffTorus d L r ℂ) (z : UnitAddTorus (Fin d)) :
    exp φ z = Complex.exp (φ z) := by rfl

@[simp] theorem exp_zero {r : ℕ} : exp (0 : ContDiffTorus d L r ℂ) = const 1 := by ext z; simp

/-- Pointwise exponential converts sums into products in `ContDiffTorus d L r ℂ`. -/
theorem exp_add {r : ℕ} (φ ψ : ContDiffTorus d L r ℂ) :
    exp (φ + ψ) = mul (exp φ) (exp ψ) := by ext z; simp [Complex.exp_add]

end GeneralL

section OperatorsAndAlgebra

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Continuous `ℝ`-linear inclusion `ContDiffTorus d L r₂ E →L[ℝ] ContDiffTorus d L r₁ E` for
`r₁ ≤ r₂`. -/
def toLower {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffTorus d L r₂ E →L[ℝ] ContDiffTorus d L r₁ E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, f.contDiff_torusLift.of_le (mod_cast h)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
        fun j _ _ ↦ sSup_norm_iteratedFDeriv_nonneg f j

theorem coe_toLower {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ContDiffTorus d L r₂ E) : ⇑(toLower h f) = ⇑f := by rfl

@[simp, grind =] theorem toLower_apply {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContDiffTorus d L r₂ E)
    (z : UnitAddTorus (Fin d)) : toLower h f z = f z := by rfl

/-- `toLower` is contractive: `‖toLower h f‖ ≤ ‖f‖`. -/
theorem norm_toLower_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ContDiffTorus d L r₂ E) : ‖toLower h f‖ ≤ ‖f‖ := by
  calc
    ‖toLower h f‖ ≤ ‖toLower (d := d) (L := L) (E := E) h‖ * ‖f‖ := (toLower h).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul ‖f‖

@[simp] theorem toLower_refl {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ContDiffTorus d L r E) : toLower le_rfl f = f := by rfl

@[simp] theorem toLower_toLower {r₁ r₂ r₃ : ℕ} (h₁ : r₁ ≤ r₂) (h₂ : r₂ ≤ r₃)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContDiffTorus d L r₃ E) :
    toLower h₁ (toLower h₂ f) = toLower (h₁.trans h₂) f := by rfl

@[simp] theorem toLower_smul_complex {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (c : ℂ) (f : ContDiffTorus d L r₂ E) :
    toLower h (c • f) = c • toLower h f := by rfl

@[simp] theorem toLower_const {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) :
    toLower h (const (d := d) (L := L) (r := r₂) c) = const (d := d) (L := L) (r := r₁) c := by rfl

/-- Isometric `ℝ`-linear embedding `ContDiffTorus d L r ℝ →L[ℝ] ContDiffTorus d L r ℂ` induced by
`Complex.ofRealCLM`. -/
def ofReal {r : ℕ} : ContDiffTorus d L r ℝ →L[ℝ] ContDiffTorus d L r ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun z ↦ (f z : ℂ), contDiff_torusLift_ofReal f⟩
      map_add' := fun f g ↦ by ext z; simp
      map_smul' := fun a f ↦ by ext z; simp }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine sSup_iteratedFDeriv_le_of_forall fun x ↦ ?_
      let g : ContDiffTorus d L r ℂ := ⟨fun z ↦ (f z : ℂ), contDiff_torusLift_ofReal f⟩
      change ‖iteratedFDeriv ℝ j (torusLift L g) x‖ ≤ _
      have heq : torusLift L ⇑g = Complex.ofRealLI ∘ torusLift L f := rfl
      rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        f.contDiff_torusLift.contDiffAt (mod_cast hj')]
      exact norm_iteratedFDeriv_le_sSup f hj' x

@[simp, grind =] theorem ofReal_apply {r : ℕ} (f : ContDiffTorus d L r ℝ)
    (z : UnitAddTorus (Fin d)) : ofReal f z = (f z : ℂ) := by rfl

theorem coe_ofReal {r : ℕ} (f : ContDiffTorus d L r ℝ) :
    ⇑(ofReal f) = fun z ↦ (f z : ℂ) := by rfl

@[simp] theorem toLower_ofReal {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (f : ContDiffTorus d L r₂ ℝ) :
    toLower h (ofReal f) = ofReal (toLower h f) := by rfl

@[simp] theorem ofReal_const {r : ℕ} (c : ℝ) :
    ofReal (const (d := d) (L := L) (r := r) c) =
      const (d := d) (L := L) (r := r) (c : ℂ) := by rfl

private def coordDerivFun {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : ContDiffTorus d L (r + 1) E) (z : UnitAddTorus (Fin d)) : E :=
  fderiv ℝ (torusLift L f) (fun j ↦ L * (z j).out) (Pi.single i 1)

private theorem torusLift_coordDerivFun {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin d) (f : ContDiffTorus d L (r + 1) E) (x : Fin d → ℝ) :
    torusLift L (coordDerivFun i f) x = fderiv ℝ (torusLift L f) x (Pi.single i 1) := by
  dsimp only [torusLift, coordDerivFun]
  have hquot : (fun j : Fin d ↦ (((L⁻¹ * (L * ((L⁻¹ * x j : ℝ) : UnitAddCircle).out) : ℝ) :
        UnitAddCircle))) = fun j ↦ ((L⁻¹ * x j : ℝ) : UnitAddCircle) := by
    ext j; rw [inv_mul_cancel_left₀ hL.out.ne', QuotientAddGroup.out_eq']
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hquot.symm
  have hx_eq : (fun j : Fin d ↦ L * ((L⁻¹ * x j : ℝ) : UnitAddCircle).out) =
      x + fun j ↦ L * (m j : ℝ) := by
    ext j; have hjL := congrArg (L * ·) (congrFun hm j); dsimp only [Pi.add_apply] at hjL ⊢
    rwa [mul_inv_cancel_left₀ hL.out.ne', mul_add, mul_inv_cancel_left₀ hL.out.ne'] at hjL
  rw [hx_eq, Function.Periodic.fderiv (periodic_torusLift hL.out.ne' f m) x]

private theorem contDiff_torusLift_coordDerivFun {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin d) (f : ContDiffTorus d L (r + 1) E) :
    ContDiff ℝ r (torusLift L (coordDerivFun i f)) := by
  rw [funext (torusLift_coordDerivFun i f)]
  exact (f.contDiff_torusLift.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- Coordinate partial derivative `∂_i : ContDiffTorus d L (r + 1) E →L[ℝ] ContDiffTorus d L r E`,
differentiating `torusLift L f` in the direction `Pi.single i 1`. -/
def coordDeriv {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin d) :
    ContDiffTorus d L (r + 1) E →L[ℝ] ContDiffTorus d L r E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨coordDerivFun i f, contDiff_torusLift_coordDerivFun i f⟩
      map_add' := fun f g ↦ ext_torusLift hL.out.ne' fun x ↦ by
        rw [coe_mk, coe_add, torusLift_add, Pi.add_apply, coe_mk, coe_mk, torusLift_coordDerivFun,
          torusLift_coordDerivFun, torusLift_coordDerivFun, coe_add, torusLift_add, fderiv_add
            ((f.contDiff_torusLift.differentiable (by norm_num)) x)
            ((g.contDiff_torusLift.differentiable (by norm_num)) x), _root_.add_apply]
      map_smul' := fun c f ↦ ext_torusLift hL.out.ne' fun x ↦ by
        rw [RingHom.id_apply, coe_mk, coe_smul, torusLift_smul, Pi.smul_apply, coe_mk,
          torusLift_coordDerivFun, torusLift_coordDerivFun, coe_smul, torusLift_smul,
          fderiv_const_smul ((f.contDiff_torusLift.differentiable (by norm_num)) x),
          _root_.smul_apply] }
    1 fun f ↦ by
      rw [one_mul, norm_def]
      let g : ContDiffTorus d L r E := ⟨coordDerivFun i f, contDiff_torusLift_coordDerivFun i f⟩
      change ∑ j ∈ Finset.range (r + 1), _ ≤ ‖f‖
      have hterm (j : ℕ) (hj : j ≤ r) :
          sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L g) x‖) ≤
            sSup (Set.range fun x : Fin d → ℝ ↦
              ‖iteratedFDeriv ℝ (j + 1) (torusLift L f) x‖) := by
        refine sSup_iteratedFDeriv_le_of_forall fun x ↦ ?_
        have hl : torusLift L (⇑g) = fun y ↦ fderiv ℝ (torusLift L f) y (Pi.single i 1) :=
          funext (torusLift_coordDerivFun i f)
        rw [hl]
        have hbd := f.contDiff_torusLift.norm_iteratedFDeriv_fderiv_apply_le (i := j)
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast Nat.succ_le_succ hj)
          (Pi.single i (1 : ℝ)) x
        have hsingle : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
        exact hbd.trans ((mul_le_of_le_one_right (norm_nonneg _) hsingle).trans
          (norm_iteratedFDeriv_le_sSup f (Nat.succ_le_succ hj) x))
      calc
        ∑ j ∈ Finset.range (r + 1),
            sSup (Set.range fun x : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j (torusLift L g) x‖)
            ≤ ∑ j ∈ Finset.range (r + 1), sSup (Set.range fun x : Fin d → ℝ ↦
                ‖iteratedFDeriv ℝ (j + 1) (torusLift L f) x‖) :=
              Finset.sum_le_sum fun j hj ↦ hterm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        _ ≤ ‖f‖ := by
              rw [norm_def, Finset.sum_range_succ' _ (r + 1)]
              exact le_add_of_nonneg_right (sSup_norm_iteratedFDeriv_nonneg f 0)

/-- Evaluation of `torusLift L (coordDeriv i f)` equals the `i`-th partial derivative of
`torusLift L f`. -/
theorem torusLift_coordDeriv {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : ContDiffTorus d L (r + 1) E) (x : Fin d → ℝ) :
    torusLift L (coordDeriv i f) x = fderiv ℝ (torusLift L f) x (Pi.single i 1) :=
  torusLift_coordDerivFun i f x

/-- Contraction bound `‖coordDeriv i f‖ ≤ ‖f‖`. -/
theorem norm_coordDeriv_le {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : ContDiffTorus d L (r + 1) E) : ‖coordDeriv i f‖ ≤ ‖f‖ := by
  unfold coordDeriv
  calc
    _ ≤ ‖LinearMap.mkContinuous _ 1 _‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul ‖f‖

/-- Directional derivative characterization of `coordDeriv i f` directly on `UnitAddTorus (Fin d)`.
-/
theorem hasDerivAt_coordDeriv {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : ContDiffTorus d L (r + 1) E) (z : UnitAddTorus (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ f (z + fun j ↦ ((t * (if j = i then L⁻¹ else 0) : ℝ) : UnitAddCircle)))
      (coordDeriv i f z) 0 := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hcurve : (fun t : ℝ ↦ f ((fun j ↦ (x j : UnitAddCircle)) +
        fun j ↦ ((t * (if j = i then L⁻¹ else 0) : ℝ) : UnitAddCircle))) =
      fun t : ℝ ↦ torusLift L f (L • x + t • Pi.single i 1) := by
    ext t; dsimp only [torusLift]; congr 1; ext j
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_add, inv_mul_cancel_left₀ hL.out.ne', AddCircle.coe_add]
    congr 2; by_cases hj : j = i
    · subst hj; simp [mul_comm]
    · simp [hj]
  have hd : HasFDerivAt (torusLift L f) (fderiv ℝ (torusLift L f) (L • x)) (L • x) :=
    ((f.contDiff_torusLift.differentiable (by norm_num)) (L • x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ L • x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
      (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (L • x)
  have hbase : L • x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ) = L • x := by simp
  have hcomp := (hbase ▸ hd).comp_hasDerivAt 0 hline
  have hval : coordDeriv i f (fun j ↦ (x j : UnitAddCircle)) =
      fderiv ℝ (torusLift L f) (L • x) (Pi.single i 1) := by
    rw [← torusLift_one_apply (coordDeriv i f) x,
      torusLift_one_eq_torusLift_smul hL.out.ne', torusLift_coordDeriv]
  simpa only [Function.comp_def, hbase, ← hcurve, ← hval] using hcomp

/-- `coordDeriv i` is complex-linear when `[NormedSpace ℂ E]`. -/
@[simp] theorem coordDeriv_smul_complex {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (i : Fin d) (c : ℂ) (f : ContDiffTorus d L (r + 1) E) :
    coordDeriv i (c • f) = c • coordDeriv i f :=
  ext_torusLift hL.out.ne' fun x ↦ by
    let S : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ c
    have hd := ((f.contDiff_torusLift.differentiable (by norm_num)) x).hasFDerivAt
    have hsmul : torusLift L ⇑(c • f) = S ∘ torusLift L f := by ext; simp [S]
    rw [torusLift_coordDeriv, hsmul, coe_smul_complex, torusLift_smul, Pi.smul_apply,
      torusLift_coordDeriv, (S.hasFDerivAt.comp x hd).fderiv]; rfl

/-- `toLower` commutes with `coordDeriv`. -/
@[simp] theorem toLower_coordDeriv {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin d) (f : ContDiffTorus d L (r₂ + 1) E) :
    toLower h (coordDeriv i f) = coordDeriv i (toLower (Nat.succ_le_succ h) f) := by rfl

/-- `coordDeriv` vanishes on constants. -/
@[simp] theorem coordDeriv_const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (c : E) : coordDeriv i (const (d := d) (L := L) (r := r + 1) c) = 0 :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hl : torusLift L ⇑(const (d := d) (L := L) (r := r + 1) c) = fun _ ↦ c := rfl
    rw [torusLift_coordDeriv, coe_zero, torusLift_zero, Pi.zero_apply, hl,
      fderiv_const_apply, _root_.zero_apply]

/-- `ofReal` commutes with `coordDeriv`. -/
@[simp] theorem ofReal_coordDeriv {r : ℕ} (i : Fin d) (f : ContDiffTorus d L (r + 1) ℝ) :
    ofReal (coordDeriv i f) = coordDeriv i (ofReal f) :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hd := ((f.contDiff_torusLift.differentiable (by norm_num)) x).hasFDerivAt
    have hlhs : torusLift L ⇑(ofReal (coordDeriv i f)) x =
        Complex.ofReal (torusLift L ⇑(coordDeriv i f) x) := rfl
    have hl : torusLift L ⇑(ofReal f) = Complex.ofRealCLM ∘ torusLift L f := rfl
    rw [hlhs, torusLift_coordDeriv, torusLift_coordDeriv, hl,
      (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv]; rfl

/-- Smooth periodic Laplacian `Δ : ContDiffTorus d L (r + 2) E →L[ℝ] ContDiffTorus d L r E`,
defined as `∑ i : Fin d, (coordDeriv i).comp (coordDeriv i)`. -/
def laplacian {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffTorus d L (r + 2) E →L[ℝ] ContDiffTorus d L r E :=
  ∑ i : Fin d, (coordDeriv i).comp (coordDeriv i)

/-- Definitional unfolding of `ContDiffTorus.laplacian`. -/
theorem laplacian_def {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    laplacian (d := d) (L := L) (r := r) (E := E) =
      ∑ i : Fin d, (coordDeriv i).comp (coordDeriv i) := by rfl

/-- Sum-of-second-partials formula for `laplacian f`. -/
theorem laplacian_apply_eq_sum {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ContDiffTorus d L (r + 2) E) :
    laplacian f = ∑ i : Fin d, coordDeriv i (coordDeriv i f) := by simp [laplacian_def]

@[simp] theorem laplacian_smul_complex {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (c : ℂ) (f : ContDiffTorus d L (r + 2) E) :
    laplacian (c • f) = c • laplacian f := by simp [laplacian_apply_eq_sum, Finset.smul_sum]

@[simp] theorem ofReal_laplacian {r : ℕ} (f : ContDiffTorus d L (r + 2) ℝ) :
    ofReal (laplacian f) = laplacian (ofReal f) := by simp [laplacian_apply_eq_sum, map_sum]

@[simp] theorem laplacian_const {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : laplacian (const (d := d) (L := L) (r := r + 2) c) = 0 := by
  simp [laplacian_apply_eq_sum]

/-- Banach-algebra-type norm estimate `‖mul f g‖ ≤ (r + 1) * 2 ^ r * ‖f‖ * ‖g‖`. -/
theorem norm_mul_le {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (f g : ContDiffTorus d L r A) : ‖mul f g‖ ≤ (r + 1 : ℝ) * 2 ^ r * ‖f‖ * ‖g‖ := by
  refine (norm_le_of_forall_le (mul f g) (M := 2 ^ r * ‖f‖ * ‖g‖) fun j hj x ↦ ?_).trans_eq
    (by ring)
  have hl : torusLift L ⇑(mul f g) = fun y ↦ torusLift L f y * torusLift L g y := rfl
  rw [hl]
  refine (norm_iteratedFDeriv_mul_le f.contDiff_torusLift g.contDiff_torusLift x
    (mod_cast hj)).trans ?_
  calc
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (torusLift L f) x‖ * ‖iteratedFDeriv ℝ (j - i) (torusLift L g) x‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖f‖ * ‖g‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_torusLift_le f (hi'.trans hj) x) (Nat.cast_nonneg _))
            (norm_iteratedFDeriv_torusLift_le g ((Nat.sub_le j i).trans hj) x)
            (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * ‖f‖ * ‖g‖ := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = 2 ^ j * ‖f‖ * ‖g‖ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ r * ‖f‖ * ‖g‖ := by gcongr; norm_num

/-- Continuity of `ContDiffTorus.mul` as a map on the product space. -/
theorem continuous_mul {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] :
    Continuous (fun p : ContDiffTorus d L r A × ContDiffTorus d L r A ↦ mul p.1 p.2) := by
  have hbilin : IsBoundedBilinearMap ℝ
      (fun p : ContDiffTorus d L r A × ContDiffTorus d L r A ↦ mul p.1 p.2) :=
    { add_left := fun f₁ f₂ g ↦ by ext z; simp [_root_.add_mul]
      smul_left := fun c f g ↦ by ext z; simp
      add_right := fun f g₁ g₂ ↦ by ext z; simp [_root_.mul_add]
      smul_right := fun c f g ↦ by ext z; simp
      bound := ⟨(r + 1 : ℝ) * 2 ^ r, by positivity, fun f g ↦ norm_mul_le f g⟩ }
  exact hbilin.continuous

@[simp] theorem toLower_mul {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] (f g : ContDiffTorus d L r₂ A) :
    toLower h (mul f g) = mul (toLower h f) (toLower h g) := by rfl

@[simp] theorem ofReal_mul {r : ℕ} (f g : ContDiffTorus d L r ℝ) :
    ofReal (mul f g) = mul (ofReal f) (ofReal g) := by ext z; simp

/-- Product rule for `coordDeriv` on `ContDiffTorus d L (r + 1) A`. -/
theorem coordDeriv_mul {r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (i : Fin d) (f g : ContDiffTorus d L (r + 1) A) :
    coordDeriv i (mul f g) =
      mul (coordDeriv i f) (toLower (Nat.le_succ r) g) +
        mul (toLower (Nat.le_succ r) f) (coordDeriv i g) :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hrhs : torusLift L (mul (coordDeriv i f) (toLower (Nat.le_succ r) g) +
        mul (toLower (Nat.le_succ r) f) (coordDeriv i g)) x =
      torusLift L (coordDeriv i f) x * torusLift L g x +
        torusLift L f x * torusLift L (coordDeriv i g) x := rfl
    have hl : torusLift L ⇑(mul f g) = torusLift L f * torusLift L g := rfl
    rw [hrhs, torusLift_coordDeriv, torusLift_coordDeriv, torusLift_coordDeriv, hl, fderiv_mul
      ((f.contDiff_torusLift.differentiable (by norm_num)) x)
      ((g.contDiff_torusLift.differentiable (by norm_num)) x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- Squared Euclidean gradient `|∇φ|² = ∑ i : Fin d, (∂_i φ)²` in `ContDiffTorus d L r ℝ`. -/
def gradNormSq {r : ℕ} (φ : ContDiffTorus d L (r + 1) ℝ) : ContDiffTorus d L r ℝ :=
  ∑ i : Fin d, mul (coordDeriv i φ) (coordDeriv i φ)

/-- Definitional unfolding of `ContDiffTorus.gradNormSq`. -/
theorem gradNormSq_def {r : ℕ} (φ : ContDiffTorus d L (r + 1) ℝ) :
    gradNormSq φ = ∑ i : Fin d, mul (coordDeriv i φ) (coordDeriv i φ) := by rfl

@[simp, grind =] theorem gradNormSq_apply {r : ℕ} (φ : ContDiffTorus d L (r + 1) ℝ)
    (z : UnitAddTorus (Fin d)) : gradNormSq φ z = ∑ i : Fin d, coordDeriv i φ z ^ 2 := by
  simp [gradNormSq_def, sq]

@[simp] theorem gradNormSq_add_const {r : ℕ} (φ : ContDiffTorus d L (r + 1) ℝ) (c : ℝ) :
    gradNormSq (φ + const c) = gradNormSq φ := by ext z; simp [gradNormSq_apply]

/-- Continuity of `gradNormSq : ContDiffTorus d L (r + 1) ℝ → ContDiffTorus d L r ℝ`. -/
theorem continuous_gradNormSq {r : ℕ} : Continuous (gradNormSq (d := d) (L := L) (r := r)) := by
  have hsum : ∀ s : Finset (Fin d), Continuous (fun φ : ContDiffTorus d L (r + 1) ℝ ↦
        ∑ i ∈ s, mul (coordDeriv i φ) (coordDeriv i φ)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
        simp_rw [Finset.sum_cons]
        exact (continuous_mul.comp
          ((coordDeriv a).continuous.prodMk (coordDeriv a).continuous)).add ih
  exact hsum Finset.univ

@[simp] theorem toLower_gradNormSq {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (φ : ContDiffTorus d L (r₂ + 1) ℝ) :
    toLower h (gradNormSq φ) = gradNormSq (toLower (Nat.succ_le_succ h) φ) := by
  simp [gradNormSq_def, map_sum]

@[simp] theorem toLower_exp {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (φ : ContDiffTorus d L r₂ ℂ) :
    toLower h (exp φ) = exp (toLower h φ) := by rfl

/-- Chain rule for `coordDeriv i (exp φ)`. -/
theorem coordDeriv_exp {r : ℕ} (i : Fin d) (φ : ContDiffTorus d L (r + 1) ℂ) :
    coordDeriv i (exp φ) = mul (coordDeriv i φ) (toLower (Nat.le_succ r) (exp φ)) :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hrhs : torusLift L (mul (coordDeriv i φ) (toLower (Nat.le_succ r) (exp φ))) x =
        torusLift L (coordDeriv i φ) x * Complex.exp (torusLift L φ x) := rfl
    have hd := ((φ.contDiff_torusLift.differentiable (by norm_num)) x).hasFDerivAt
    have hcexp := (Complex.hasDerivAt_exp (torusLift L φ x)).hasFDerivAt.restrictScalars ℝ
    have hexp_d : HasFDerivAt (torusLift L (exp φ)) _ x := hcexp.comp x hd
    rw [hrhs, torusLift_coordDeriv, torusLift_coordDeriv, hexp_d.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply]

private theorem norm_iteratedFDeriv_cexp_torusLift_le {r : ℕ} (φ : ContDiffTorus d L r ℂ)
    {j : ℕ} (hj : j ≤ r) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ j (Complex.exp ∘ torusLift L φ) x‖ ≤
      (j.factorial : ℝ) * Real.exp ‖φ‖ * (max ‖φ‖ 1) ^ j := by
  refine norm_iteratedFDeriv_comp_le (Complex.contDiff_exp (𝕜 := ℝ) (n := r))
    φ.contDiff_torusLift (mod_cast hj) x (fun i _ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)
  · rw [TauCeti.norm_iteratedFDeriv_real_cexp, Complex.norm_exp]
    exact Real.exp_le_exp.2 <| (Complex.re_le_norm _).trans <|
      (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := torusLift L φ) (x := x)).symm.trans_le <|
        norm_iteratedFDeriv_torusLift_le φ (Nat.zero_le r) x
  · exact (norm_iteratedFDeriv_torusLift_le φ (hi₂.trans hj) x).trans <|
      (le_max_left ‖φ‖ 1).trans (le_self_pow₀ (le_max_right ‖φ‖ 1) (Nat.one_le_iff_ne_zero.1 hi₁))

/-- Quantitative Faà di Bruno $C^r$ norm bound for `ContDiffTorus.exp`. -/
theorem norm_exp_le {r : ℕ} (φ : ContDiffTorus d L r ℂ) :
    ‖exp φ‖ ≤ (r + 1 : ℝ) * (r.factorial : ℝ) * Real.exp ‖φ‖ * (max ‖φ‖ 1) ^ r := by
  refine (norm_le_of_forall_le (exp φ)
    (M := (r.factorial : ℝ) * Real.exp ‖φ‖ * (max ‖φ‖ 1) ^ r) fun j hj x ↦ ?_).trans_eq (by ring)
  have hl : torusLift L ⇑(exp φ) = Complex.exp ∘ torusLift L φ := rfl
  rw [hl]
  have hfac : (j.factorial : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_le.2 (Nat.factorial_le hj)
  have hpow : (max ‖φ‖ 1) ^ j ≤ (max ‖φ‖ 1) ^ r := pow_le_pow_right₀ (le_max_right _ _) hj
  exact (norm_iteratedFDeriv_cexp_torusLift_le φ hj x).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) hpow
      (by positivity) (by positivity))

private theorem norm_exp_sub_one_le {r : ℕ} (w : ContDiffTorus d L r ℂ) (hw : ‖w‖ ≤ 1) :
    ‖exp w - const 1‖ ≤ (r + 1 : ℝ) * 2 ^ r * (r.factorial : ℝ) * Real.exp 1 * ‖w‖ := by
  let oneT : ContDiffTorus d L r ℂ := const 1
  refine (norm_le_of_forall_le (exp w - oneT)
    (M := 2 ^ r * (r.factorial : ℝ) * Real.exp 1 * ‖w‖) fun j hj x ↦ ?_).trans_eq (by ring)
  cases j with
  | zero =>
      rw [norm_iteratedFDeriv_zero, coe_sub, torusLift_sub, Pi.sub_apply, torusLift_apply,
        exp_apply, torusLift_apply, const_apply]
      have hwx : ‖w (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle))‖ ≤ ‖w‖ := norm_apply_le w _
      have hmv := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := Complex.exp) (C := Real.exp 1) (x := 0) (fun _ _ ↦ Complex.differentiableAt_exp)
        (fun z hz ↦ by
          rw [Complex.deriv_exp, Complex.norm_exp]
          exact Real.exp_le_exp.2 ((Complex.re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)))
        (mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 (hwx.trans hw))
      rw [Complex.exp_zero, sub_zero] at hmv
      have h0 : ‖Complex.exp (w (fun i ↦ ((L⁻¹ * x i : ℝ) : UnitAddCircle))) - 1‖ ≤
          Real.exp 1 * ‖w‖ := hmv.trans (mul_le_mul_of_nonneg_left hwx (Real.exp_pos 1).le)
      have hone : (1 : ℝ) ≤ 2 ^ r * (r.factorial : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero r (by decide)) (Nat.factorial_ne_zero r))
      calc
        _ ≤ 1 * (Real.exp 1 * ‖w‖) := by rw [one_mul]; exact h0
        _ ≤ (2 ^ r * (r.factorial : ℝ)) * (Real.exp 1 * ‖w‖) :=
            mul_le_mul_of_nonneg_right hone (by positivity)
        _ = 2 ^ r * (r.factorial : ℝ) * Real.exp 1 * ‖w‖ := by ring
  | succ k =>
      have hl : torusLift L ⇑(exp w - oneT) =
          (Complex.exp ∘ torusLift L w) + fun _ ↦ (-1 : ℂ) := by
        ext y; rw [torusLift_apply, sub_apply, exp_apply, const_apply]; exact sub_eq_add_neg _ _
      have hcd_e : ContDiff ℝ (k + 1 : ℕ) (Complex.exp ∘ torusLift L w) :=
        (exp w).contDiff_torusLift.of_le (mod_cast hj)
      have hcd_w : ContDiff ℝ (k + 1 : ℕ) (torusLift L w) :=
        w.contDiff_torusLift.of_le (mod_cast hj)
      rw [hl, iteratedFDeriv_add_apply hcd_e.contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, add_zero,
        ← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (Complex.exp ∘ torusLift L w) =
          fun y ↦ (Complex.exp ∘ torusLift L w) y • fderiv ℝ (torusLift L w) y := by
        ext y v
        have hd := (hcd_w.differentiable (by norm_num) y).hasFDerivAt
        have hce := (Complex.hasDerivAt_exp (torusLift L w y)).hasFDerivAt.restrictScalars ℝ
        rw [(hce.comp y hd).fderiv]; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      rw [hfd]
      refine (norm_iteratedFDeriv_smul_le (hcd_e.of_le (mod_cast Nat.le_succ k))
        (hcd_w.fderiv_right (by norm_cast)) x le_rfl).trans ?_
      calc
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (Complex.exp ∘ torusLift L w) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ (torusLift L w)) x‖
            ≤ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * ((r.factorial : ℝ) * Real.exp 1) * ‖w‖ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hir : i ≤ r :=
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans (Nat.le_of_succ_le hj)
              have he_i : ‖iteratedFDeriv ℝ i (Complex.exp ∘ torusLift L w) x‖ ≤
                  (r.factorial : ℝ) * Real.exp 1 := by
                refine (norm_iteratedFDeriv_cexp_torusLift_le w hir x).trans ?_
                rw [max_eq_right hw, one_pow, mul_one]
                exact mul_le_mul (Nat.cast_le.2 (Nat.factorial_le hir))
                  (Real.exp_le_exp.2 hw) (Real.exp_pos _).le (Nat.cast_nonneg _)
              have hw_i : ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ (torusLift L w)) x‖ ≤ ‖w‖ := by
                rw [norm_iteratedFDeriv_fderiv]
                exact norm_iteratedFDeriv_torusLift_le w (by omega) x
              exact mul_le_mul (mul_le_mul_of_nonneg_left he_i (Nat.cast_nonneg _))
                hw_i (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
              ((r.factorial : ℝ) * Real.exp 1) * ‖w‖ := by simp_rw [mul_assoc, ← Finset.sum_mul]
        _ = 2 ^ k * (r.factorial : ℝ) * Real.exp 1 * ‖w‖ := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ 2 ^ r * (r.factorial : ℝ) * Real.exp 1 * ‖w‖ := by
              have hkr : k ≤ r := Nat.le_of_succ_le hj
              gcongr; norm_num

/-- Continuity of `exp : ContDiffTorus d L r ℂ → ContDiffTorus d L r ℂ`. -/
theorem continuous_exp {r : ℕ} : Continuous (exp (d := d) (L := L) (r := r)) := by
  rw [continuous_iff_continuousAt]; intro φ; rw [Metric.continuousAt_iff]; intro ε hε
  let K : ℝ := (r + 1 : ℝ) * 2 ^ r * (‖exp φ‖ + 1) *
    ((r + 1 : ℝ) * 2 ^ r * (r.factorial : ℝ) * Real.exp 1)
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun {ψ} hψ ↦ ?_⟩
  rw [dist_eq_norm] at hψ ⊢
  have hw1 : ‖ψ - φ‖ ≤ 1 := (hψ.trans_le (min_le_left _ _)).le
  have hwε : ‖ψ - φ‖ < ε / K := hψ.trans_le (min_le_right _ _)
  have hdiff : exp ψ - exp φ = mul (exp φ) (exp (ψ - φ) - const 1) := by
    have hψ_eq : ψ = φ + (ψ - φ) := (add_sub_cancel φ ψ).symm
    conv_lhs => rw [hψ_eq, exp_add]
    ext z; simp [_root_.mul_sub]
  rw [hdiff]
  calc
    ‖mul (exp φ) (exp (ψ - φ) - const 1)‖
        ≤ (r + 1 : ℝ) * 2 ^ r * ‖exp φ‖ * ‖exp (ψ - φ) - const 1‖ := norm_mul_le _ _
    _ ≤ (r + 1 : ℝ) * 2 ^ r * (‖exp φ‖ + 1) *
          ((r + 1 : ℝ) * 2 ^ r * (r.factorial : ℝ) * Real.exp 1 * ‖ψ - φ‖) := by
        refine mul_le_mul ?_ (norm_exp_sub_one_le (ψ - φ) hw1) (norm_nonneg _) (by positivity)
        gcongr; linarith
    _ = K * ‖ψ - φ‖ := by dsimp only [K]; ring
    _ < ε := (lt_div_iff₀' hK).1 hwε

end OperatorsAndAlgebra

/-! ### 2. Smooth Fourier and Real Trigonometric Modes -/

section TrigonometricModes

variable {d : ℕ} {L : ℝ}

/-- The period-`L` lift of `mFourier k` is `C^r` over `ℝ`. -/
theorem contDiff_torusLift_mFourier {r : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ r (torusLift L (mFourier k)) := by
  have heq : torusLift L (⇑(mFourier k)) =
      (fun y : Fin d → ℝ ↦ mFourier k (fun i ↦ (y i : UnitAddCircle))) ∘
        fun x : Fin d → ℝ ↦ L⁻¹ • x := rfl
  rw [heq]
  exact ((TauCeti.UnitAddTorus.contDiff_mFourier_coe k).of_le
    (mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).comp (contDiff_id.const_smul L⁻¹)

/-- Smooth complex Fourier mode `z ↦ mFourier k z` in `ContDiffTorus d L r ℂ`. -/
def fourierMode {r : ℕ} (k : Fin d → ℤ) : ContDiffTorus d L r ℂ :=
  ⟨fun z ↦ mFourier k z, contDiff_torusLift_mFourier k⟩

/-- Definitional unfolding of `ContDiffTorus.fourierMode`. -/
theorem fourierMode_def {r : ℕ} (k : Fin d → ℤ) :
    fourierMode (d := d) (L := L) (r := r) k =
      ⟨fun z ↦ mFourier k z, contDiff_torusLift_mFourier k⟩ := by rfl

@[simp, grind =] theorem fourierMode_apply {r : ℕ} (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    fourierMode (d := d) (L := L) (r := r) k z = mFourier k z := by rfl

/-- Explicit exponential formula for `torusLift L (fourierMode k)`. -/
theorem torusLift_fourierMode {r : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusLift L (fourierMode (d := d) (L := L) (r := r) k) x =
      Complex.exp (Complex.I * ((2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * x i : ℝ)) := by
  have hphase : ((2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * x i : ℝ) =
      2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (L⁻¹ * x i) := by
    rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    exact congrArg (2 * Real.pi * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [torusLift_apply, fourierMode_apply, TauCeti.UnitAddTorus.mFourier_coe_apply, hphase]
  congr 1; push_cast; ring

@[simp] theorem fourierMode_zero {r : ℕ} :
    fourierMode (d := d) (L := L) (r := r) 0 = const 1 := by ext z; simp [mFourier_zero]

/-- Addition of wavevectors corresponds to pointwise multiplication of `fourierMode`. -/
theorem fourierMode_add {r : ℕ} (k m : Fin d → ℤ) :
    fourierMode (d := d) (L := L) (r := r) (k + m) = mul (fourierMode k) (fourierMode m) := by
  ext z; simp [mFourier_add]

@[simp] theorem toLower_fourierMode [Fact (0 < L)] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : Fin d → ℤ) :
    toLower h (fourierMode (d := d) (L := L) (r := r₂) k) =
      fourierMode (d := d) (L := L) (r := r₁) k := by rfl

/-- The period-`L` lift of `fun z ↦ (mFourier k z).re` is `C^r` over `ℝ`. -/
theorem contDiff_torusLift_cosMode {r : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ r (torusLift L fun z : UnitAddTorus (Fin d) ↦ (mFourier k z).re) :=
  Complex.reCLM.contDiff.comp (contDiff_torusLift_mFourier k)

/-- Smooth real cosine mode `z ↦ (mFourier k z).re` in `ContDiffTorus d L r ℝ`. -/
def cosMode {r : ℕ} (k : Fin d → ℤ) : ContDiffTorus d L r ℝ :=
  ⟨fun z ↦ (mFourier k z).re, contDiff_torusLift_cosMode k⟩

/-- Definitional unfolding of `ContDiffTorus.cosMode`. -/
theorem cosMode_def {r : ℕ} (k : Fin d → ℤ) :
    cosMode (d := d) (L := L) (r := r) k =
      ⟨fun z ↦ (mFourier k z).re, contDiff_torusLift_cosMode k⟩ := by rfl

@[simp, grind =] theorem cosMode_apply {r : ℕ} (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    cosMode (d := d) (L := L) (r := r) k z = (mFourier k z).re := by rfl

/-- Explicit cosine formula for `torusLift L (cosMode k)`. -/
theorem torusLift_cosMode {r : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusLift L (cosMode (d := d) (L := L) (r := r) k) x =
      Real.cos ((2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * x i) := by
  have h := congrArg Complex.re (torusLift_fourierMode (L := L) (r := r) k x)
  simpa only [torusLift_apply, fourierMode_apply, cosMode_apply, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re] using h

@[simp] theorem cosMode_zero {r : ℕ} :
    cosMode (d := d) (L := L) (r := r) 0 = const 1 := by ext z; simp [mFourier_zero]

@[simp] theorem cosMode_neg {r : ℕ} (k : Fin d → ℤ) :
    cosMode (d := d) (L := L) (r := r) (-k) = cosMode k := by ext z; simp [mFourier_neg]

@[simp] theorem toLower_cosMode [Fact (0 < L)] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : Fin d → ℤ) :
    toLower h (cosMode (d := d) (L := L) (r := r₂) k) =
      cosMode (d := d) (L := L) (r := r₁) k := by rfl

/-- The period-`L` lift of `fun z ↦ (mFourier k z).im` is `C^r` over `ℝ`. -/
theorem contDiff_torusLift_sinMode {r : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ r (torusLift L fun z : UnitAddTorus (Fin d) ↦ (mFourier k z).im) :=
  Complex.imCLM.contDiff.comp (contDiff_torusLift_mFourier k)

/-- Smooth real sine mode `z ↦ (mFourier k z).im` in `ContDiffTorus d L r ℝ`. -/
def sinMode {r : ℕ} (k : Fin d → ℤ) : ContDiffTorus d L r ℝ :=
  ⟨fun z ↦ (mFourier k z).im, contDiff_torusLift_sinMode k⟩

/-- Definitional unfolding of `ContDiffTorus.sinMode`. -/
theorem sinMode_def {r : ℕ} (k : Fin d → ℤ) :
    sinMode (d := d) (L := L) (r := r) k =
      ⟨fun z ↦ (mFourier k z).im, contDiff_torusLift_sinMode k⟩ := by rfl

@[simp, grind =] theorem sinMode_apply {r : ℕ} (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    sinMode (d := d) (L := L) (r := r) k z = (mFourier k z).im := by rfl

/-- Explicit sine formula for `torusLift L (sinMode k)`. -/
theorem torusLift_sinMode {r : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    torusLift L (sinMode (d := d) (L := L) (r := r) k) x =
      Real.sin ((2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * x i) := by
  have h := congrArg Complex.im (torusLift_fourierMode (L := L) (r := r) k x)
  simpa only [torusLift_apply, fourierMode_apply, sinMode_apply, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_im] using h

@[simp] theorem sinMode_zero {r : ℕ} :
    sinMode (d := d) (L := L) (r := r) 0 = 0 := by ext z; simp [mFourier_zero]

@[simp] theorem sinMode_neg {r : ℕ} (k : Fin d → ℤ) :
    sinMode (d := d) (L := L) (r := r) (-k) = -sinMode k := by ext z; simp [mFourier_neg]

@[simp] theorem toLower_sinMode [Fact (0 < L)] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : Fin d → ℤ) :
    toLower h (sinMode (d := d) (L := L) (r := r₂) k) =
      sinMode (d := d) (L := L) (r := r₁) k := by rfl

/-- Euler decomposition `fourierMode k = ofReal (cosMode k) + I • ofReal (sinMode k)`. -/
theorem fourierMode_eq_cosMode_add_sinMode [Fact (0 < L)] {r : ℕ} (k : Fin d → ℤ) :
    fourierMode (d := d) (L := L) (r := r) k =
      ofReal (cosMode k) + Complex.I • ofReal (sinMode k) := by
  ext z
  simp only [fourierMode_apply, add_apply, ofReal_apply, cosMode_apply, smul_complex_apply,
    sinMode_apply, smul_eq_mul, mul_comm Complex.I]
  exact (Complex.re_add_im (mFourier k z)).symm

private def phaseCLM (L : ℝ) (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (2 * Real.pi / L) • ∑ j : Fin d, (k j : ℝ) • ContinuousLinearMap.proj j

private theorem phaseCLM_apply (L : ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    phaseCLM L k x = (2 * Real.pi / L) * ∑ j : Fin d, (k j : ℝ) * x j := by simp [phaseCLM]

private theorem phaseCLM_single (L : ℝ) (k : Fin d → ℤ) (i : Fin d) :
    phaseCLM L k (Pi.single i 1) = 2 * Real.pi * (k i : ℝ) / L := by
  rw [phaseCLM_apply, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]; ring
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coordinate partial derivative of `cosMode k`. -/
theorem coordDeriv_cosMode [hL : Fact (0 < L)] {r : ℕ} (i : Fin d) (k : Fin d → ℤ) :
    coordDeriv i (cosMode (d := d) (L := L) (r := r + 1) k) =
      (-(2 * Real.pi * (k i : ℝ) / L)) • sinMode k :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hl : torusLift L ⇑(cosMode (d := d) (L := L) (r := r + 1) k) =
        fun y ↦ Real.cos (phaseCLM L k y) := by ext y; rw [torusLift_cosMode, phaseCLM_apply]
    rw [torusLift_coordDeriv, coe_smul, torusLift_smul, Pi.smul_apply, torusLift_sinMode, hl,
      fderiv_cos (phaseCLM L k).differentiableAt, (phaseCLM L k).fderiv,
      _root_.smul_apply, phaseCLM_single, phaseCLM_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Coordinate partial derivative of `sinMode k`. -/
theorem coordDeriv_sinMode [hL : Fact (0 < L)] {r : ℕ} (i : Fin d) (k : Fin d → ℤ) :
    coordDeriv i (sinMode (d := d) (L := L) (r := r + 1) k) =
      (2 * Real.pi * (k i : ℝ) / L) • cosMode k :=
  ext_torusLift hL.out.ne' fun x ↦ by
    have hl : torusLift L ⇑(sinMode (d := d) (L := L) (r := r + 1) k) =
        fun y ↦ Real.sin (phaseCLM L k y) := by ext y; rw [torusLift_sinMode, phaseCLM_apply]
    rw [torusLift_coordDeriv, coe_smul, torusLift_smul, Pi.smul_apply, torusLift_cosMode, hl,
      fderiv_sin (phaseCLM L k).differentiableAt, (phaseCLM L k).fderiv,
      _root_.smul_apply, phaseCLM_single, phaseCLM_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Coordinate partial derivative of `fourierMode k`. -/
theorem coordDeriv_fourierMode [Fact (0 < L)] {r : ℕ} (i : Fin d) (k : Fin d → ℤ) :
    coordDeriv i (fourierMode (d := d) (L := L) (r := r + 1) k) =
      (Complex.I * (2 * Real.pi * (k i : ℝ) / L : ℝ)) • fourierMode k := by
  rw [fourierMode_eq_cosMode_add_sinMode (r := r + 1), map_add, coordDeriv_smul_complex,
    ← ofReal_coordDeriv, ← ofReal_coordDeriv, coordDeriv_cosMode, coordDeriv_sinMode,
    fourierMode_eq_cosMode_add_sinMode (r := r)]
  ext z
  simp only [add_apply, smul_complex_apply, ofReal_apply, smul_apply, sinMode_apply, cosMode_apply,
    smul_eq_mul]
  push_cast; simp only [div_eq_mul_inv]
  linear_combination (-(2 * ↑Real.pi * ↑(k i) * (↑L)⁻¹ * ↑(mFourier k z).im)) * Complex.I_sq

/-- Smooth periodic Laplacian eigenfunction identity for `fourierMode k`. -/
theorem laplacian_fourierMode [Fact (0 < L)] {r : ℕ} (k : Fin d → ℤ) :
    laplacian (fourierMode (d := d) (L := L) (r := r + 2) k) =
      (-(periodicFreqSq L k : ℂ)) • fourierMode k := by
  rw [laplacian_apply_eq_sum]
  have hterm (i : Fin d) :
      coordDeriv i (coordDeriv i (fourierMode (d := d) (L := L) (r := r + 2) k)) =
        (-(((2 * Real.pi * (k i : ℝ) / L) ^ 2 : ℝ) : ℂ)) • fourierMode k := by
    rw [coordDeriv_fourierMode, coordDeriv_smul_complex, coordDeriv_fourierMode, smul_smul]
    congr 1; push_cast; simp only [div_eq_mul_inv]
    linear_combination ((2 * ↑Real.pi * ↑(k i) * (↑L)⁻¹) ^ 2) * Complex.I_sq
  simp_rw [hterm, ← Finset.sum_smul, periodicFreqSq_def]
  congr 1; push_cast; simp

/-- Smooth periodic Laplacian eigenfunction identity for `cosMode k`. -/
theorem laplacian_cosMode [Fact (0 < L)] {r : ℕ} (k : Fin d → ℤ) :
    laplacian (cosMode (d := d) (L := L) (r := r + 2) k) = (-periodicFreqSq L k) • cosMode k := by
  rw [laplacian_apply_eq_sum]
  have hterm (i : Fin d) :
      coordDeriv i (coordDeriv i (cosMode (d := d) (L := L) (r := r + 2) k)) =
        (-(2 * Real.pi * (k i : ℝ) / L) ^ 2) • cosMode k := by
    rw [coordDeriv_cosMode, map_smul, coordDeriv_sinMode, smul_smul]; congr 1; ring
  simp_rw [hterm, ← Finset.sum_smul, periodicFreqSq_def, Finset.sum_neg_distrib]

/-- Smooth periodic Laplacian eigenfunction identity for `sinMode k`. -/
theorem laplacian_sinMode [Fact (0 < L)] {r : ℕ} (k : Fin d → ℤ) :
    laplacian (sinMode (d := d) (L := L) (r := r + 2) k) = (-periodicFreqSq L k) • sinMode k := by
  rw [laplacian_apply_eq_sum]
  have hterm (i : Fin d) :
      coordDeriv i (coordDeriv i (sinMode (d := d) (L := L) (r := r + 2) k)) =
        (-(2 * Real.pi * (k i : ℝ) / L) ^ 2) • sinMode k := by
    rw [coordDeriv_sinMode, map_smul, coordDeriv_cosMode, smul_smul]; congr 1; ring
  simp_rw [hterm, ← Finset.sum_smul, periodicFreqSq_def, Finset.sum_neg_distrib]

/-- Product-to-sum identity for `mul (cosMode k) (cosMode m)`. -/
theorem mul_cosMode_cosMode {r : ℕ} (k m : Fin d → ℤ) :
    mul (cosMode (d := d) (L := L) (r := r) k) (cosMode m) =
      (1 / 2 : ℝ) • (cosMode (k - m) + cosMode (k + m)) := by
  ext z
  simp only [mul_apply, smul_apply, add_apply, cosMode_apply, sub_eq_add_neg, mFourier_add,
    mFourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im, smul_eq_mul]; ring

/-- Product-to-sum identity for `mul (sinMode k) (sinMode m)`. -/
theorem mul_sinMode_sinMode {r : ℕ} (k m : Fin d → ℤ) :
    mul (sinMode (d := d) (L := L) (r := r) k) (sinMode m) =
      (1 / 2 : ℝ) • (cosMode (k - m) - cosMode (k + m)) := by
  ext z
  rw [mul_apply, smul_apply, sub_apply, cosMode_apply, cosMode_apply, sinMode_apply, sinMode_apply]
  simp only [sub_eq_add_neg, mFourier_add, mFourier_neg, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, smul_eq_mul]; ring

/-- Product-to-sum identity for `mul (sinMode k) (cosMode m)`. -/
theorem mul_sinMode_cosMode {r : ℕ} (k m : Fin d → ℤ) :
    mul (sinMode (d := d) (L := L) (r := r) k) (cosMode m) =
      (1 / 2 : ℝ) • (sinMode (k + m) + sinMode (k - m)) := by
  ext z
  simp only [mul_apply, smul_apply, add_apply, sinMode_apply, cosMode_apply, sub_eq_add_neg,
    mFourier_add, mFourier_neg, Complex.mul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul]; ring

end TrigonometricModes

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete evaluation on `d = 1`, `L = 2 * π` demonstrating nontrivial coordinate derivatives,
Laplacian eigenmode action, Pythagorean gradient identity
`gradNormSq (sinMode ![1]) + gradNormSq (cosMode ![1]) = const 1`, and complex exponential chain
rule at the origin. -/
theorem witness_smoothCalculus_two_pi_dim1 (r : ℕ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let c₁ : ContDiffTorus 1 (2 * Real.pi) (r + 1) ℝ := cosMode ![1]
    let s₁ : ContDiffTorus 1 (2 * Real.pi) (r + 1) ℝ := sinMode ![1]
    let e₁ : ContDiffTorus 1 (2 * Real.pi) (r + 2) ℂ := fourierMode ![1]
    coordDeriv 0 c₁ = -sinMode ![1] ∧
      coordDeriv 0 s₁ = cosMode ![1] ∧
      laplacian e₁ = -fourierMode ![1] ∧
      gradNormSq s₁ + gradNormSq c₁ = const 1 ∧
      exp (Complex.I • ofReal s₁) 0 = 1 ∧
      coordDeriv 0 (exp (Complex.I • ofReal s₁)) 0 = Complex.I := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c₁ : ContDiffTorus 1 (2 * Real.pi) (r + 1) ℝ := cosMode ![1]
  let s₁ : ContDiffTorus 1 (2 * Real.pi) (r + 1) ℝ := sinMode ![1]
  let e₁ : ContDiffTorus 1 (2 * Real.pi) (r + 2) ℂ := fourierMode ![1]
  have hω : 2 * Real.pi * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 * Real.pi) = 1 := by
    simp [Real.pi_ne_zero]
  have hfreq : periodicFreqSq (2 * Real.pi) (![1] : Fin 1 → ℤ) = 1 := by
    rw [periodicFreqSq_def, Fin.sum_univ_one, hω, one_pow]
  have hc₁ : coordDeriv 0 c₁ = -sinMode ![1] := by rw [coordDeriv_cosMode, hω, neg_one_smul]
  have hs₁ : coordDeriv 0 s₁ = cosMode ![1] := by rw [coordDeriv_sinMode, hω, one_smul]
  have he₁ : laplacian e₁ = -fourierMode ![1] := by
    rw [laplacian_fourierMode, hfreq, Complex.ofReal_one, neg_one_smul]
  have hm0 : mFourier (![1] : Fin 1 → ℤ) (0 : UnitAddTorus (Fin 1)) = 1 := by
    change mFourier (![1] : Fin 1 → ℤ) (fun i ↦ ((0 : Fin 1 → ℝ) i : UnitAddCircle)) = 1
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]; simp
  refine ⟨hc₁, hs₁, he₁, ?_, ?_, ?_⟩
  · ext z
    rw [add_apply, gradNormSq_apply, gradNormSq_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hs₁, hc₁, neg_apply, neg_sq, cosMode_apply, sinMode_apply, const_apply]
    have hnorm := congrArg (· ^ 2) (norm_mFourier_apply (![1] : Fin 1 → ℤ) z)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hnorm
    linarith
  · simp [hm0]
  · rw [coordDeriv_exp, coordDeriv_smul_complex, ← ofReal_coordDeriv, hs₁]; simp [hm0]

end Witnesses

end ContDiffTorus

end UnitAddTorus
