module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.QuasiCharSpectrum
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.SchwartzSpace

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Strip-Weighted Schwartz Spaces on Modulated Commutative Topological Groups

Strip-weighted Schwartz function spaces on a commutative topological group `G` equipped with a
modulation `M : ModulatedGroup G` and a real exponent set `I : Set ℝ`:

* Modulus-power twisting `SmoothFun.mulNormPow M a : SmoothFun G ≃ₗ[ℂ] SmoothFun G`, product rule
  `SmoothFun.dirDeriv_mulNormPow`, and the shift automorphism
  `ModulatedGroup.shiftDiffOp M a : invariantDiffOpAlgebra G ≃ₐ[ℂ] invariantDiffOpAlgebra G`.
* The predicate `IsStripSchwartz M I f`, its closure under linear operations, directional
  derivatives, invariant differential operators, and subset restriction, plus the closed bounded
  interval endpoint characterization `isStripSchwartz_Icc_iff`.
* The locally convex space `StripSchwartzFun M I`, seminorm family `stripSeminorm` /
  `stripSeminormFamily` (`WithSeminorms`, `IsTopologicalAddGroup`, `ContinuousSMul ℂ`,
  `LocallyConvexSpace ℝ`, `T2Space` for nonempty `I`), von Neumann boundedness
  `isVonNBounded_stripSchwartzFun_iff`, continuous linear maps `twistCLM`, `diffOp`, `restrict`,
  and the closed-interval topological embedding `StripSchwartzFun.endpointsCLM`.
* Logarithmic pullbacks `isStripSchwartz_smoothFunOfLogNorm` / `stripSchwartzFunOfLogNorm` and the
  universal nonvanishing Gaussian witness `gaussianStripFun M I`.

## Main declarations

* `SchwartzBruhat.SmoothFun.mulNormPow`, `SchwartzBruhat.SmoothFun.mulNormPow_apply`,
  `SchwartzBruhat.SmoothFun.mulNormPow_apply_eq_rpow`,
  `SchwartzBruhat.SmoothFun.dirDeriv_mulNormPow`,
  `PaperLib.LocallyConvex.ModulatedGroup.shiftDiffOp`,
  `PaperLib.LocallyConvex.ModulatedGroup.shiftDiffOp_apply_mulNormPow`,
  `PaperLib.LocallyConvex.ModulatedGroup.shiftDiffOp_dirDerivOp`.
* `SchwartzBruhat.IsStripSchwartz`, `SchwartzBruhat.isStripSchwartz_def`,
  `SchwartzBruhat.isStripSchwartz_zero`, `SchwartzBruhat.isStripSchwartz_add`,
  `SchwartzBruhat.isStripSchwartz_neg`, `SchwartzBruhat.isStripSchwartz_sub`,
  `SchwartzBruhat.isStripSchwartz_smul`, `SchwartzBruhat.IsStripSchwartz.mono`,
  `SchwartzBruhat.isStripSchwartz_dirDeriv`, `SchwartzBruhat.isStripSchwartz_diffOp`,
  `SchwartzBruhat.isStripSchwartz_Icc_iff`.
* `SchwartzBruhat.StripSchwartzFun`, `SchwartzBruhat.StripSchwartzFun.twist`,
  `SchwartzBruhat.stripSeminorm`, `SchwartzBruhat.stripSeminormFamily`,
  `SchwartzBruhat.stripSchwartzFun_withSeminorms`,
  `SchwartzBruhat.StripSchwartzFun.t2Space_of_nonempty`,
  `SchwartzBruhat.isVonNBounded_stripSchwartzFun_iff`,
  `SchwartzBruhat.StripSchwartzFun.twistCLM`, `SchwartzBruhat.StripSchwartzFun.diffOp`,
  `SchwartzBruhat.StripSchwartzFun.restrict`, `SchwartzBruhat.StripSchwartzFun.endpointsCLM`,
  `SchwartzBruhat.StripSchwartzFun.endpointsCLM_injective`,
  `SchwartzBruhat.StripSchwartzFun.isEmbedding_endpointsCLM`.
* `SchwartzBruhat.isStripSchwartz_smoothFunOfLogNorm`, `SchwartzBruhat.stripSchwartzFunOfLogNorm`,
  `SchwartzBruhat.gaussianStripFun`, `SchwartzBruhat.gaussianStripFun_apply`,
  `SchwartzBruhat.gaussianStripFun_one`.

## Source correspondence

* Reusable harmonic analysis infrastructure for exponentially weighted Schwartz spaces over real
  exponent strips, modulus-power shift automorphisms, closed-interval endpoint embeddings, and
  Gaussian strip test functions.
-/

@[expose] public section

open Set
open scoped ContDiff NNReal Topology

namespace SchwartzBruhat

open PaperLib.LocallyConvex

/-! ### Modulus-power twist and differential operator shift automorphism -/

section ModulusTwist

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Linear automorphism of `SmoothFun G` multiplying a smooth function by the real modulus power
`g ↦ |g|^a = exp (a * M.logNorm g)`. -/
noncomputable def SmoothFun.mulNormPow (M : ModulatedGroup G) (a : ℝ) :
    SmoothFun G ≃ₗ[ℂ] SmoothFun G where
  toFun f := (M.normPowQuasiChar a).toSmoothFun * f
  invFun f := (M.normPowQuasiChar (-a)).toSmoothFun * f
  map_add' _ _ := mul_add _ _ _
  map_smul' z f := DFunLike.ext _ _ fun g ↦ by simp
  left_inv f := DFunLike.ext _ _ fun g ↦ by
    simp only [SmoothFun.mul_apply, QuasiChar.toSmoothFun_apply,
      ModulatedGroup.eval_normPowQuasiChar, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  right_inv f := DFunLike.ext _ _ fun g ↦ by
    simp only [SmoothFun.mul_apply, QuasiChar.toSmoothFun_apply,
      ModulatedGroup.eval_normPowQuasiChar, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

@[simp]
theorem SmoothFun.mulNormPow_apply (M : ModulatedGroup G) (a : ℝ) (f : SmoothFun G) (g : G) :
    SmoothFun.mulNormPow M a f g = (Real.exp (a * M.logNorm g) : ℂ) * f g := by
  change (M.normPowQuasiChar a).eval g * f g = _; rw [M.eval_normPowQuasiChar]

/-- Pointwise evaluation of `SmoothFun.mulNormPow` written with real powers `M.normReal g ^ a`. -/
theorem SmoothFun.mulNormPow_apply_eq_rpow (M : ModulatedGroup G) (a : ℝ) (f : SmoothFun G)
    (g : G) : SmoothFun.mulNormPow M a f g = ((M.normReal g ^ a : ℝ) : ℂ) * f g := by
  change (M.normPowQuasiChar a).eval g * f g = _; rw [M.eval_normPowQuasiChar_eq_rpow]

@[simp]
theorem SmoothFun.mulNormPow_symm_eq (M : ModulatedGroup G) (a : ℝ) :
    (SmoothFun.mulNormPow M a).symm = SmoothFun.mulNormPow M (-a) :=
  LinearEquiv.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change (M.normPowQuasiChar (-a)).eval g * f g = SmoothFun.mulNormPow M (-a) f g
    rw [SmoothFun.mulNormPow_apply, M.eval_normPowQuasiChar]

@[simp]
theorem SmoothFun.mulNormPow_zero (M : ModulatedGroup G) (f : SmoothFun G) :
    SmoothFun.mulNormPow M 0 f = f :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp]
theorem SmoothFun.mulNormPow_mulNormPow (M : ModulatedGroup G) (a b : ℝ) (f : SmoothFun G) :
    SmoothFun.mulNormPow M a (SmoothFun.mulNormPow M b f) = SmoothFun.mulNormPow M (a + b) f :=
  DFunLike.ext _ _ fun _ ↦ by
    simp only [SmoothFun.mulNormPow_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_mul]

/-- Explicit product rule for a directional derivative applied to a modulus-weighted smooth
function. -/
theorem SmoothFun.dirDeriv_mulNormPow (M : ModulatedGroup G) (a : ℝ) (b : OneParamSubgroup G)
    (f : SmoothFun G) :
    SmoothFun.dirDeriv b (SmoothFun.mulNormPow M a f) =
      ((a * M.oneParamSlope b : ℝ) : ℂ) • SmoothFun.mulNormPow M a f +
        SmoothFun.mulNormPow M a (SmoothFun.dirDeriv b f) := by
  change SmoothFun.dirDeriv b ((M.normPowQuasiChar a).toSmoothFun * f) = _
  rw [SmoothFun.dirDeriv_mul, QuasiChar.dirDeriv_toSmoothFun, M.charSlope_normPowQuasiChar]
  refine DFunLike.ext _ _ fun g ↦ ?_
  simp only [SmoothFun.add_apply, SmoothFun.mul_apply, SmoothFun.smul_apply,
    SmoothFun.mulNormPow_apply, QuasiChar.toSmoothFun_apply, ModulatedGroup.eval_normPowQuasiChar,
    Complex.ofReal_mul]
  ring

end ModulusTwist

end SchwartzBruhat

namespace PaperLib.LocallyConvex.ModulatedGroup

open SchwartzBruhat

section ShiftDiffOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma conj_mulNormPow_dirDeriv (M : ModulatedGroup G) (a : ℝ) (b : OneParamSubgroup G) :
    (SmoothFun.mulNormPow M a).toLinearMap.comp
        ((SmoothFun.dirDeriv b).comp (SmoothFun.mulNormPow M (-a)).toLinearMap) =
      SmoothFun.dirDeriv b -
        algebraMap ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) ((a * M.oneParamSlope b : ℝ) : ℂ) := by
  refine LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ ?_
  have hmul := congrArg (SmoothFun.mulNormPow M a) (SmoothFun.dirDeriv_mulNormPow M (-a) b f)
  simp only [map_add, map_smul, SmoothFun.mulNormPow_mulNormPow, add_neg_cancel,
    SmoothFun.mulNormPow_zero] at hmul
  have hval := DFunLike.congr_fun hmul g
  simp only [SmoothFun.add_apply, SmoothFun.smul_apply, neg_mul, Complex.ofReal_neg] at hval
  change SmoothFun.mulNormPow M a (SmoothFun.dirDeriv b (SmoothFun.mulNormPow M (-a) f)) g =
    SmoothFun.dirDeriv b f g - ((a * M.oneParamSlope b : ℝ) : ℂ) * f g
  rw [hval]; ring

private lemma conj_mulNormPow_mem_invariantDiffOpAlgebra (M : ModulatedGroup G) (a : ℝ)
    (D : invariantDiffOpAlgebra G) :
    (SmoothFun.mulNormPow M a).toLinearMap.comp
        (D.1.comp (SmoothFun.mulNormPow M (-a)).toLinearMap) ∈ invariantDiffOpAlgebra G := by
  rcases D with ⟨D, hD⟩; dsimp only
  induction hD using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx; rw [conj_mulNormPow_dirDeriv M a b]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨b, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  | algebraMap r =>
    have heq : (SmoothFun.mulNormPow M a).toLinearMap.comp
        ((algebraMap ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) r).comp
          (SmoothFun.mulNormPow M (-a)).toLinearMap) =
        algebraMap ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) r :=
      LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.algebraMap_end_apply,
          map_smul, SmoothFun.mulNormPow_mulNormPow, add_neg_cancel, SmoothFun.mulNormPow_zero]
    rw [heq]; exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    have heq : (SmoothFun.mulNormPow M a).toLinearMap.comp
        ((x + y).comp (SmoothFun.mulNormPow M (-a)).toLinearMap) =
        (SmoothFun.mulNormPow M a).toLinearMap.comp
            (x.comp (SmoothFun.mulNormPow M (-a)).toLinearMap) +
          (SmoothFun.mulNormPow M a).toLinearMap.comp
            (y.comp (SmoothFun.mulNormPow M (-a)).toLinearMap) :=
      LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by simp
    rw [heq]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have heq : (SmoothFun.mulNormPow M a).toLinearMap.comp
        ((x * y).comp (SmoothFun.mulNormPow M (-a)).toLinearMap) =
        (SmoothFun.mulNormPow M a).toLinearMap.comp
            (x.comp (SmoothFun.mulNormPow M (-a)).toLinearMap) *
          (SmoothFun.mulNormPow M a).toLinearMap.comp
            (y.comp (SmoothFun.mulNormPow M (-a)).toLinearMap) :=
      LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
        change SmoothFun.mulNormPow M a (x (y (SmoothFun.mulNormPow M (-a) f))) g =
          SmoothFun.mulNormPow M a (x (SmoothFun.mulNormPow M (-a)
            (SmoothFun.mulNormPow M a (y (SmoothFun.mulNormPow M (-a) f))))) g
        rw [SmoothFun.mulNormPow_mulNormPow, neg_add_cancel, SmoothFun.mulNormPow_zero]
    rw [heq]; exact Subalgebra.mul_mem _ hx hy

/-- Shift algebra automorphism of `invariantDiffOpAlgebra G` obtained by conjugating invariant
differential operators by `SmoothFun.mulNormPow M a`. -/
noncomputable def shiftDiffOp (M : ModulatedGroup G) (a : ℝ) :
    invariantDiffOpAlgebra G ≃ₐ[ℂ] invariantDiffOpAlgebra G where
  toFun D :=
    ⟨(SmoothFun.mulNormPow M a).toLinearMap.comp
        (D.1.comp (SmoothFun.mulNormPow M (-a)).toLinearMap),
      by exact conj_mulNormPow_mem_invariantDiffOpAlgebra M a D⟩
  invFun D :=
    ⟨(SmoothFun.mulNormPow M (-a)).toLinearMap.comp
        (D.1.comp (SmoothFun.mulNormPow M a).toLinearMap),
      by have h := conj_mulNormPow_mem_invariantDiffOpAlgebra M (-a) D; rwa [neg_neg] at h⟩
  left_inv D := Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M (-a) (SmoothFun.mulNormPow M a
      (D.1 (SmoothFun.mulNormPow M (-a) (SmoothFun.mulNormPow M a f)))) g = D.1 f g; simp
  right_inv D := Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M a (SmoothFun.mulNormPow M (-a)
      (D.1 (SmoothFun.mulNormPow M a (SmoothFun.mulNormPow M (-a) f)))) g = D.1 f g; simp
  map_mul' D₁ D₂ := Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M a (D₁.1 (D₂.1 (SmoothFun.mulNormPow M (-a) f))) g =
      SmoothFun.mulNormPow M a (D₁.1 (SmoothFun.mulNormPow M (-a)
        (SmoothFun.mulNormPow M a (D₂.1 (SmoothFun.mulNormPow M (-a) f))))) g
    rw [SmoothFun.mulNormPow_mulNormPow, neg_add_cancel, SmoothFun.mulNormPow_zero]
  map_add' D₁ D₂ := Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M a
        (D₁.1 (SmoothFun.mulNormPow M (-a) f) + D₂.1 (SmoothFun.mulNormPow M (-a) f)) g =
      SmoothFun.mulNormPow M a (D₁.1 (SmoothFun.mulNormPow M (-a) f)) g +
        SmoothFun.mulNormPow M a (D₂.1 (SmoothFun.mulNormPow M (-a) f)) g
    rw [map_add, SmoothFun.add_apply]
  commutes' z := Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M a (z • SmoothFun.mulNormPow M (-a) f) g = (z • f) g
    rw [map_smul, SmoothFun.mulNormPow_mulNormPow, add_neg_cancel, SmoothFun.mulNormPow_zero]

@[simp] theorem shiftDiffOp_apply_mulNormPow (M : ModulatedGroup G) (a : ℝ)
    (D : invariantDiffOpAlgebra G) (f : SmoothFun G) :
    (M.shiftDiffOp a D).1 (SmoothFun.mulNormPow M a f) = SmoothFun.mulNormPow M a (D.1 f) := by
  change SmoothFun.mulNormPow M a (D.1 (SmoothFun.mulNormPow M (-a) (SmoothFun.mulNormPow M a f))) =
    SmoothFun.mulNormPow M a (D.1 f)
  rw [SmoothFun.mulNormPow_mulNormPow, neg_add_cancel, SmoothFun.mulNormPow_zero]

@[simp] theorem shiftDiffOp_dirDerivOp (M : ModulatedGroup G) (a : ℝ)
    (b : OneParamSubgroup G) :
    M.shiftDiffOp a (dirDerivOp b) =
      dirDerivOp b - algebraMap ℂ (invariantDiffOpAlgebra G) ((a * M.oneParamSlope b : ℝ) : ℂ) :=
  Subtype.ext (conj_mulNormPow_dirDeriv M a b)

@[simp] theorem shiftDiffOp_symm_eq (M : ModulatedGroup G) (a : ℝ) :
    (M.shiftDiffOp a).symm = M.shiftDiffOp (-a) :=
  AlgEquiv.ext fun D ↦ Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M (-a) (D.1 (SmoothFun.mulNormPow M a f)) g =
      SmoothFun.mulNormPow M (-a) (D.1 (SmoothFun.mulNormPow M (- -a) f)) g
    rw [neg_neg]

@[simp] theorem shiftDiffOp_zero (M : ModulatedGroup G)
    (D : invariantDiffOpAlgebra G) : M.shiftDiffOp 0 D = D :=
  Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M 0 (D.1 (SmoothFun.mulNormPow M (-0) f)) g = D.1 f g; simp

/-- Additive group law for the shift automorphism `ModulatedGroup.shiftDiffOp`. -/
theorem shiftDiffOp_add (M : ModulatedGroup G) (a b : ℝ)
    (D : invariantDiffOpAlgebra G) :
    M.shiftDiffOp (a + b) D = M.shiftDiffOp a (M.shiftDiffOp b D) :=
  Subtype.ext <| LinearMap.ext fun f ↦ DFunLike.ext _ _ fun g ↦ by
    change SmoothFun.mulNormPow M (a + b) (D.1 (SmoothFun.mulNormPow M (-(a + b)) f)) g =
      SmoothFun.mulNormPow M a (SmoothFun.mulNormPow M b
        (D.1 (SmoothFun.mulNormPow M (-b) (SmoothFun.mulNormPow M (-a) f)))) g
    rw [SmoothFun.mulNormPow_mulNormPow, SmoothFun.mulNormPow_mulNormPow, neg_add,
      add_comm (-b) (-a)]

end ShiftDiffOp

end PaperLib.LocallyConvex.ModulatedGroup

namespace SchwartzBruhat

open PaperLib.LocallyConvex

/-! ### Strip-weighted Schwartz predicate and endpoint characterization -/

section StripPredicate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Rapid decay of a smooth function `f : SmoothFun G` after twisting by every real modulus power
`|·|^a` with `a ∈ I`. -/
def IsStripSchwartz (M : ModulatedGroup G) (I : Set ℝ) (f : SmoothFun G) : Prop :=
  ∀ a ∈ I, IsSchwartz M (SmoothFun.mulNormPow M a f)

/-- Definitional expansion of `IsStripSchwartz`. -/
theorem isStripSchwartz_def (M : ModulatedGroup G) (I : Set ℝ) (f : SmoothFun G) :
    IsStripSchwartz M I f ↔ ∀ a ∈ I, IsSchwartz M (SmoothFun.mulNormPow M a f) := Iff.rfl

/-- The zero smooth function belongs to every strip-weighted Schwartz space. -/
theorem isStripSchwartz_zero (M : ModulatedGroup G) (I : Set ℝ) :
    IsStripSchwartz M I (0 : SmoothFun G) := fun _ _ ↦ by rw [map_zero]; exact isSchwartz_zero M

/-- Sum of two strip-weighted Schwartz functions. -/
theorem isStripSchwartz_add {M : ModulatedGroup G} {I : Set ℝ} {f₁ f₂ : SmoothFun G}
    (hf₁ : IsStripSchwartz M I f₁) (hf₂ : IsStripSchwartz M I f₂) :
    IsStripSchwartz M I (f₁ + f₂) := fun a ha ↦ by
  rw [map_add]; exact isSchwartz_add (hf₁ a ha) (hf₂ a ha)

/-- Negation of a strip-weighted Schwartz function. -/
theorem isStripSchwartz_neg {M : ModulatedGroup G} {I : Set ℝ} {f : SmoothFun G}
    (hf : IsStripSchwartz M I f) : IsStripSchwartz M I (-f) := fun a ha ↦ by
  rw [map_neg]; exact isSchwartz_neg (hf a ha)

/-- Difference of two strip-weighted Schwartz functions. -/
theorem isStripSchwartz_sub {M : ModulatedGroup G} {I : Set ℝ} {f₁ f₂ : SmoothFun G}
    (hf₁ : IsStripSchwartz M I f₁) (hf₂ : IsStripSchwartz M I f₂) :
    IsStripSchwartz M I (f₁ - f₂) := fun a ha ↦ by
  rw [map_sub]; exact isSchwartz_sub (hf₁ a ha) (hf₂ a ha)

/-- Complex scalar multiple of a strip-weighted Schwartz function. -/
theorem isStripSchwartz_smul {M : ModulatedGroup G} {I : Set ℝ} (z : ℂ) {f : SmoothFun G}
    (hf : IsStripSchwartz M I f) : IsStripSchwartz M I (z • f) := fun a ha ↦ by
  rw [map_smul]; exact isSchwartz_smul z (hf a ha)

/-- Shrinking the exponent set `I` preserves `IsStripSchwartz`. -/
theorem IsStripSchwartz.mono {M : ModulatedGroup G} {I J : Set ℝ} (hJI : J ⊆ I)
    {f : SmoothFun G} (hf : IsStripSchwartz M I f) : IsStripSchwartz M J f :=
  fun a ha ↦ hf a (hJI ha)

/-- Directional derivatives preserve `IsStripSchwartz M I` via the modulus-power product rule. -/
theorem isStripSchwartz_dirDeriv (M : ModulatedGroup G) (I : Set ℝ) (b : OneParamSubgroup G)
    {f : SmoothFun G} (hf : IsStripSchwartz M I f) :
    IsStripSchwartz M I (SmoothFun.dirDeriv b f) := fun a ha ↦ by
  rw [eq_sub_of_add_eq' (SmoothFun.dirDeriv_mulNormPow M a b f).symm]
  exact isSchwartz_sub (isSchwartz_diffOp (dirDerivOp b) (hf a ha)) (isSchwartz_smul _ (hf a ha))

/-- Every invariant differential operator preserves `IsStripSchwartz M I`. -/
theorem isStripSchwartz_diffOp (M : ModulatedGroup G) (I : Set ℝ) (D : invariantDiffOpAlgebra G)
    {f : SmoothFun G} (hf : IsStripSchwartz M I f) : IsStripSchwartz M I (D.1 f) := fun a ha ↦ by
  rw [← M.shiftDiffOp_apply_mulNormPow a D f]
  exact isSchwartz_diffOp (M.shiftDiffOp a D) (hf a ha)

private lemma exp_mul_le_exp_add_exp_of_mem_Icc {a b σ u : ℝ} (hσ : σ ∈ Set.Icc a b) :
    Real.exp (σ * u) ≤ Real.exp (a * u) + Real.exp (b * u) := by
  rcases le_total 0 u with hu | hu
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hu), Real.exp_pos (a * u)]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 hu), Real.exp_pos (b * u)]

private lemma weighted_diffOp_mulNormPow_le_endpoints (M : ModulatedGroup G) {a b σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) (k : ℕ) (D : invariantDiffOpAlgebra G) (f : SmoothFun G) (g : G) :
    (1 + |M.logNorm g|) ^ k * ‖D.1 (SmoothFun.mulNormPow M σ f) g‖ ≤
      (1 + |M.logNorm g|) ^ k *
        ‖(M.shiftDiffOp a (M.shiftDiffOp (-σ) D)).1 (SmoothFun.mulNormPow M a f) g‖ +
      (1 + |M.logNorm g|) ^ k *
        ‖(M.shiftDiffOp b (M.shiftDiffOp (-σ) D)).1 (SmoothFun.mulNormPow M b f) g‖ := by
  let D₀ : invariantDiffOpAlgebra G := M.shiftDiffOp (-σ) D
  have hσ_eq : D.1 (SmoothFun.mulNormPow M σ f) = SmoothFun.mulNormPow M σ (D₀.1 f) := by
    have hD : D = M.shiftDiffOp σ D₀ := by simp [D₀, ← M.shiftDiffOp_add]
    conv_lhs => rw [hD]
    exact M.shiftDiffOp_apply_mulNormPow σ D₀ f
  have hnorm : ‖D.1 (SmoothFun.mulNormPow M σ f) g‖ ≤
      ‖(M.shiftDiffOp a D₀).1 (SmoothFun.mulNormPow M a f) g‖ +
        ‖(M.shiftDiffOp b D₀).1 (SmoothFun.mulNormPow M b f) g‖ := by
    rw [hσ_eq, M.shiftDiffOp_apply_mulNormPow a D₀ f, M.shiftDiffOp_apply_mulNormPow b D₀ f,
      SmoothFun.mulNormPow_apply, SmoothFun.mulNormPow_apply, SmoothFun.mulNormPow_apply,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← add_mul]
    exact mul_le_mul_of_nonneg_right (exp_mul_le_exp_add_exp_of_mem_Icc hσ) (norm_nonneg _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- On a closed bounded interval `[a, b]`, strip-weighted rapid decay holds on all of `[a, b]` if
and only if it holds at the two endpoints `a` and `b`. -/
theorem isStripSchwartz_Icc_iff (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b) {f : SmoothFun G} :
    IsStripSchwartz M (Set.Icc a b) f ↔
      IsSchwartz M (SmoothFun.mulNormPow M a f) ∧ IsSchwartz M (SmoothFun.mulNormPow M b f) := by
  refine ⟨fun hf ↦ ⟨hf a (Set.left_mem_Icc.mpr hab), hf b (Set.right_mem_Icc.mpr hab)⟩, ?_⟩
  rintro ⟨ha, hb⟩ σ hσ k D
  obtain ⟨Ca, hCa⟩ := ha k (M.shiftDiffOp a (M.shiftDiffOp (-σ) D))
  obtain ⟨Cb, hCb⟩ := hb k (M.shiftDiffOp b (M.shiftDiffOp (-σ) D))
  exact ⟨Ca + Cb, fun g ↦
    (weighted_diffOp_mulNormPow_le_endpoints M hσ k D f g).trans (add_le_add (hCa g) (hCb g))⟩

end StripPredicate

/-! ### Strip-weighted Schwartz space, seminorms, topology, and closed-interval embedding -/

/-- The space of smooth complex-valued functions on `G` whose modulus-power twists `|·|^a f` are
Schwartz for all `a ∈ I`. -/
@[ext]
structure StripSchwartzFun {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : ModulatedGroup G) (I : Set ℝ) where
  /-- The underlying smooth function on `G`. -/
  toSmoothFun : SmoothFun G
  /-- Proof that `toSmoothFun` satisfies strip-weighted rapid decay on `I`. -/
  isStripSchwartz' : IsStripSchwartz M I toSmoothFun

namespace StripSchwartzFun

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : ModulatedGroup G} {I : Set ℝ}

/-- Coercion from `StripSchwartzFun M I` to `G → ℂ` via the underlying smooth function. -/
instance instFunLike : FunLike (StripSchwartzFun M I) G ℂ where
  coe ϕ := ϕ.toSmoothFun
  coe_injective _ _ h := StripSchwartzFun.ext (DFunLike.coe_injective h)

/-- Every strip-weighted Schwartz function on `G` is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (StripSchwartzFun M I) G ℂ where
  map_continuous ϕ := ϕ.toSmoothFun.continuous

/-- Every strip-weighted Schwartz function on `G` is continuous. -/
@[fun_prop] theorem continuous (ϕ : StripSchwartzFun M I) : Continuous ϕ := ϕ.toSmoothFun.continuous

/-- The zero strip-weighted Schwartz function. -/
instance instZero : Zero (StripSchwartzFun M I) := ⟨⟨0, isStripSchwartz_zero M I⟩⟩

/-- `StripSchwartzFun M I` is inhabited by `0`. -/
instance instInhabited : Inhabited (StripSchwartzFun M I) := ⟨0⟩

/-- Pointwise addition on `StripSchwartzFun M I`. -/
instance instAdd : Add (StripSchwartzFun M I) :=
  ⟨fun ϕ₁ ϕ₂ ↦
    ⟨ϕ₁.toSmoothFun + ϕ₂.toSmoothFun, isStripSchwartz_add ϕ₁.isStripSchwartz' ϕ₂.isStripSchwartz'⟩⟩

/-- Pointwise negation on `StripSchwartzFun M I`. -/
instance instNeg : Neg (StripSchwartzFun M I) :=
  ⟨fun ϕ ↦ ⟨-ϕ.toSmoothFun, isStripSchwartz_neg ϕ.isStripSchwartz'⟩⟩

/-- Pointwise subtraction on `StripSchwartzFun M I`. -/
instance instSub : Sub (StripSchwartzFun M I) :=
  ⟨fun ϕ₁ ϕ₂ ↦
    ⟨ϕ₁.toSmoothFun - ϕ₂.toSmoothFun, isStripSchwartz_sub ϕ₁.isStripSchwartz' ϕ₂.isStripSchwartz'⟩⟩

/-- Complex scalar multiplication on `StripSchwartzFun M I`. -/
instance instSMulComplex : SMul ℂ (StripSchwartzFun M I) :=
  ⟨fun z ϕ ↦ ⟨z • ϕ.toSmoothFun, isStripSchwartz_smul z ϕ.isStripSchwartz'⟩⟩

/-- Real scalar multiplication on `StripSchwartzFun M I`, induced via `ℝ → ℂ`. -/
instance instSMulReal : SMul ℝ (StripSchwartzFun M I) := ⟨fun r ϕ ↦ (r : ℂ) • ϕ⟩

@[simp] theorem zero_apply (g : G) : (0 : StripSchwartzFun M I) g = 0 := rfl

@[simp] theorem add_apply (ϕ₁ ϕ₂ : StripSchwartzFun M I) (g : G) : (ϕ₁ + ϕ₂) g = ϕ₁ g + ϕ₂ g := rfl

@[simp] theorem neg_apply (ϕ : StripSchwartzFun M I) (g : G) : (-ϕ) g = -ϕ g := rfl

@[simp] theorem sub_apply (ϕ₁ ϕ₂ : StripSchwartzFun M I) (g : G) : (ϕ₁ - ϕ₂) g = ϕ₁ g - ϕ₂ g := rfl

@[simp] theorem smul_apply (z : ℂ) (ϕ : StripSchwartzFun M I) (g : G) : (z • ϕ) g = z * ϕ g := rfl

@[simp] theorem real_smul_apply (r : ℝ) (ϕ : StripSchwartzFun M I) (g : G) :
    (r • ϕ) g = (r : ℂ) * ϕ g := rfl

@[simp] theorem toSmoothFun_apply (ϕ : StripSchwartzFun M I) (g : G) : ϕ.toSmoothFun g = ϕ g := rfl

@[simp] theorem toSmoothFun_zero : (0 : StripSchwartzFun M I).toSmoothFun = 0 := rfl

@[simp] theorem toSmoothFun_add (ϕ₁ ϕ₂ : StripSchwartzFun M I) :
    (ϕ₁ + ϕ₂).toSmoothFun = ϕ₁.toSmoothFun + ϕ₂.toSmoothFun := rfl

@[simp] theorem toSmoothFun_neg (ϕ : StripSchwartzFun M I) :
    (-ϕ).toSmoothFun = -ϕ.toSmoothFun := rfl

@[simp] theorem toSmoothFun_sub (ϕ₁ ϕ₂ : StripSchwartzFun M I) :
    (ϕ₁ - ϕ₂).toSmoothFun = ϕ₁.toSmoothFun - ϕ₂.toSmoothFun := rfl

@[simp] theorem toSmoothFun_smul (z : ℂ) (ϕ : StripSchwartzFun M I) :
    (z • ϕ).toSmoothFun = z • ϕ.toSmoothFun := rfl

@[simp] theorem toSmoothFun_real_smul (r : ℝ) (ϕ : StripSchwartzFun M I) :
    (r • ϕ).toSmoothFun = (r : ℂ) • ϕ.toSmoothFun := rfl

/-- Additive commutative group structure on `StripSchwartzFun M I`. -/
instance instAddCommGroup : AddCommGroup (StripSchwartzFun M I) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Complex vector space structure on `StripSchwartzFun M I`. -/
instance instModuleComplex : Module ℂ (StripSchwartzFun M I) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ mul_zero _
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ add_mul _ _ _
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ zero_mul _

/-- Real vector space structure on `StripSchwartzFun M I`. -/
instance instModuleReal : Module ℝ (StripSchwartzFun M I) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ by simp
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ by simp

/-- Compatibility of the real and complex scalar actions on `StripSchwartzFun M I`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (StripSchwartzFun M I) where
  smul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [Complex.real_smul, mul_assoc]

/-- The complex-linear modulus-power twist `ϕ ↦ |·|^a ϕ` from `StripSchwartzFun M I` to
`SchwartzFun M` for `a ∈ I`. -/
noncomputable def twist (M : ModulatedGroup G) (I : Set ℝ) {a : ℝ} (ha : a ∈ I) :
    StripSchwartzFun M I →ₗ[ℂ] SchwartzFun M where
  toFun ϕ := ⟨SmoothFun.mulNormPow M a ϕ.toSmoothFun, ϕ.isStripSchwartz' a ha⟩
  map_add' _ _ := SchwartzFun.ext (map_add (SmoothFun.mulNormPow M a) _ _)
  map_smul' z _ := SchwartzFun.ext (map_smul (SmoothFun.mulNormPow M a) z _)

@[simp] theorem twist_toSmoothFun (M : ModulatedGroup G) (I : Set ℝ) {a : ℝ} (ha : a ∈ I)
    (ϕ : StripSchwartzFun M I) :
    (twist M I ha ϕ).toSmoothFun = SmoothFun.mulNormPow M a ϕ.toSmoothFun := rfl

@[simp] theorem twist_apply (M : ModulatedGroup G) (I : Set ℝ) {a : ℝ} (ha : a ∈ I)
    (ϕ : StripSchwartzFun M I) (g : G) :
    twist M I ha ϕ g = (Real.exp (a * M.logNorm g) : ℂ) * ϕ g :=
  SmoothFun.mulNormPow_apply M a ϕ.toSmoothFun g

end StripSchwartzFun

section StripSeminormsAndTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical strip Schwartz seminorm obtained by pulling back `schwartzSeminorm M k D` along
the modulus-power twist `StripSchwartzFun.twist M I a.2`. -/
noncomputable def stripSeminorm (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D : invariantDiffOpAlgebra G) : Seminorm ℂ (StripSchwartzFun M I) :=
  (schwartzSeminorm M k D).comp (StripSchwartzFun.twist M I a.2)

@[simp] theorem stripSeminorm_apply (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    stripSeminorm M I a k D ϕ = schwartzSeminorm M k D (StripSchwartzFun.twist M I a.2 ϕ) := rfl

/-- Every strip Schwartz seminorm is nonnegative. -/
theorem stripSeminorm_nonneg (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    0 ≤ stripSeminorm M I a k D ϕ :=
  apply_nonneg (stripSeminorm M I a k D) ϕ

/-- Pointwise weighted derivative bound by `stripSeminorm`. -/
theorem le_stripSeminorm (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) (g : G) :
    (1 + |M.logNorm g|) ^ k * ‖D.1 (SmoothFun.mulNormPow M a.1 ϕ.toSmoothFun) g‖ ≤
      stripSeminorm M I a k D ϕ :=
  le_schwartzSeminorm M k D (StripSchwartzFun.twist M I a.2 ϕ) g

/-- The indexing family of all strip Schwartz seminorms on `StripSchwartzFun M I`. -/
noncomputable def stripSeminormFamily (M : ModulatedGroup G) (I : Set ℝ) :
    SeminormFamily ℂ (StripSchwartzFun M I) (I × ℕ × invariantDiffOpAlgebra G) :=
  fun p ↦ stripSeminorm M I p.1 p.2.1 p.2.2

@[simp] theorem stripSeminormFamily_apply (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D : invariantDiffOpAlgebra G) :
    stripSeminormFamily M I (a, k, D) = stripSeminorm M I a k D := rfl

/-- Locally convex topology on `StripSchwartzFun M I` induced by `stripSeminormFamily M I`. -/
noncomputable instance StripSchwartzFun.instTopologicalSpace (M : ModulatedGroup G) (I : Set ℝ) :
    TopologicalSpace (StripSchwartzFun M I) :=
  (stripSeminormFamily M I).moduleFilterBasis.topology'

/-- The topology on `StripSchwartzFun M I` is induced by `stripSeminormFamily M I`. -/
theorem stripSchwartzFun_withSeminorms (M : ModulatedGroup G) (I : Set ℝ) :
    WithSeminorms (stripSeminormFamily M I) := ⟨rfl⟩

/-- `StripSchwartzFun M I` is a topological additive group. -/
instance StripSchwartzFun.instIsTopologicalAddGroup (M : ModulatedGroup G) (I : Set ℝ) :
    IsTopologicalAddGroup (StripSchwartzFun M I) :=
  (stripSchwartzFun_withSeminorms M I).isTopologicalAddGroup

/-- Complex scalar multiplication on `StripSchwartzFun M I` is continuous. -/
instance StripSchwartzFun.instContinuousSMul (M : ModulatedGroup G) (I : Set ℝ) :
    ContinuousSMul ℂ (StripSchwartzFun M I) :=
  (stripSchwartzFun_withSeminorms M I).continuousSMul

/-- `StripSchwartzFun M I` is a locally convex topological vector space over `ℝ`. -/
instance StripSchwartzFun.instLocallyConvexSpace (M : ModulatedGroup G) (I : Set ℝ) :
    LocallyConvexSpace ℝ (StripSchwartzFun M I) :=
  (stripSchwartzFun_withSeminorms M I).toLocallyConvexSpace

/-- Whenever the exponent set `I` is nonempty, `StripSchwartzFun M I` is Hausdorff (`T2Space`). -/
theorem StripSchwartzFun.t2Space_of_nonempty (M : ModulatedGroup G) {I : Set ℝ} (hI : I.Nonempty) :
    T2Space (StripSchwartzFun M I) := by
  obtain ⟨a, ha⟩ := hI
  have : T1Space (StripSchwartzFun M I) :=
    (stripSchwartzFun_withSeminorms M I).T1_of_separating fun ϕ hϕ ↦ by
      refine ⟨(⟨a, ha⟩, 0, 1), fun h0 ↦ hϕ (DFunLike.ext _ _ fun g ↦ ?_)⟩
      have hle := norm_apply_le_schwartzSeminorm M (StripSchwartzFun.twist M I ha ϕ) g
      rw [show schwartzSeminorm M 0 1 (StripSchwartzFun.twist M I ha ϕ) = 0 from h0,
        StripSchwartzFun.twist_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at hle
      exact norm_le_zero_iff.mp (by nlinarith [Real.exp_pos (a * M.logNorm g), norm_nonneg (ϕ g)])
  exact inferInstance

/-- Hausdorff instance on `StripSchwartzFun M I` when `Nonempty I` is available. -/
instance StripSchwartzFun.instT2Space (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I] :
    T2Space (StripSchwartzFun M I) :=
  StripSchwartzFun.t2Space_of_nonempty M (Set.nonempty_coe_sort.mp ‹Nonempty I›)

/-- A subset of `StripSchwartzFun M I` is von Neumann bounded over `ℂ` iff every strip Schwartz
seminorm is bounded on it. -/
theorem isVonNBounded_stripSchwartzFun_iff (M : ModulatedGroup G) (I : Set ℝ)
    {B : Set (StripSchwartzFun M I)} :
    Bornology.IsVonNBounded ℂ B ↔
      ∀ (a : ℝ) (ha : a ∈ I) (k : ℕ) (D : invariantDiffOpAlgebra G),
        ∃ C : ℝ, ∀ ϕ ∈ B, stripSeminorm M I ⟨a, ha⟩ k D ϕ ≤ C := by
  rw [(stripSchwartzFun_withSeminorms M I).isVonNBounded_iff_seminorm_bddAbove]
  simp only [Prod.forall, Subtype.forall, bddAbove_def, Set.forall_mem_image,
    stripSeminormFamily_apply]

/-- Continuous linear modulus-power twist `StripSchwartzFun M I →L[ℂ] SchwartzFun M` for `a ∈ I`.
-/
noncomputable def StripSchwartzFun.twistCLM (M : ModulatedGroup G) (I : Set ℝ) {a : ℝ}
    (ha : a ∈ I) : StripSchwartzFun M I →L[ℂ] SchwartzFun M where
  toLinearMap := StripSchwartzFun.twist M I ha
  cont := by
    refine WithSeminorms.continuous_of_isBounded (stripSchwartzFun_withSeminorms M I)
      (schwartzFun_withSeminorms M) (StripSchwartzFun.twist M I ha) fun p ↦
      ⟨{(⟨a, ha⟩, p.1, p.2)}, 1, fun ϕ ↦ ?_⟩
    simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, stripSeminormFamily_apply,
      stripSeminorm_apply]
    exact le_rfl

@[simp]
theorem StripSchwartzFun.twistCLM_apply (M : ModulatedGroup G) (I : Set ℝ) {a : ℝ} (ha : a ∈ I)
    (ϕ : StripSchwartzFun M I) :
    StripSchwartzFun.twistCLM M I ha ϕ = StripSchwartzFun.twist M I ha ϕ := rfl

/-- Continuous linear action of an invariant differential operator `D` on `StripSchwartzFun M I`.
-/
noncomputable def StripSchwartzFun.diffOp (M : ModulatedGroup G) (I : Set ℝ)
    (D : invariantDiffOpAlgebra G) : StripSchwartzFun M I →L[ℂ] StripSchwartzFun M I :=
  let f : StripSchwartzFun M I →ₗ[ℂ] StripSchwartzFun M I :=
    { toFun := fun ϕ ↦ ⟨D.1 ϕ.toSmoothFun, isStripSchwartz_diffOp M I D ϕ.isStripSchwartz'⟩
      map_add' := fun ϕ₁ ϕ₂ ↦ StripSchwartzFun.ext (map_add D.1 ϕ₁.toSmoothFun ϕ₂.toSmoothFun)
      map_smul' := fun z ϕ ↦ StripSchwartzFun.ext (map_smul D.1 z ϕ.toSmoothFun) }
  { toLinearMap := f
    cont := by
      refine WithSeminorms.continuous_of_isBounded (stripSchwartzFun_withSeminorms M I)
        (stripSchwartzFun_withSeminorms M I) f fun ⟨a, k, D'⟩ ↦
        ⟨{(a, k, D' * M.shiftDiffOp a.1 D)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, stripSeminormFamily_apply,
        stripSeminorm_apply]
      have heq : StripSchwartzFun.twist M I a.2 (f ϕ) =
          SchwartzFun.diffOp M (M.shiftDiffOp a.1 D) (StripSchwartzFun.twist M I a.2 ϕ) :=
        SchwartzFun.ext (M.shiftDiffOp_apply_mulNormPow a.1 D ϕ.toSmoothFun).symm
      rw [heq, schwartzSeminorm_diffOp] }

@[simp]
theorem StripSchwartzFun.diffOp_toSmoothFun (M : ModulatedGroup G) (I : Set ℝ)
    (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    (StripSchwartzFun.diffOp M I D ϕ).toSmoothFun = D.1 ϕ.toSmoothFun := rfl

@[simp]
theorem StripSchwartzFun.diffOp_apply (M : ModulatedGroup G) (I : Set ℝ)
    (D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) (g : G) :
    StripSchwartzFun.diffOp M I D ϕ g = D.1 ϕ.toSmoothFun g := rfl

/-- Action of `StripSchwartzFun.diffOp` on strip seminorms via `shiftDiffOp`. -/
theorem stripSeminorm_diffOp (M : ModulatedGroup G) (I : Set ℝ) (a : I) (k : ℕ)
    (D' D : invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M I) :
    stripSeminorm M I a k D' (StripSchwartzFun.diffOp M I D ϕ) =
      stripSeminorm M I a k (D' * M.shiftDiffOp a.1 D) ϕ := by
  have heq : StripSchwartzFun.twist M I a.2 (StripSchwartzFun.diffOp M I D ϕ) =
      SchwartzFun.diffOp M (M.shiftDiffOp a.1 D) (StripSchwartzFun.twist M I a.2 ϕ) :=
    SchwartzFun.ext (M.shiftDiffOp_apply_mulNormPow a.1 D ϕ.toSmoothFun).symm
  rw [stripSeminorm_apply, heq, schwartzSeminorm_diffOp, stripSeminorm_apply]

/-- Continuous linear restriction map `StripSchwartzFun M I →L[ℂ] StripSchwartzFun M J` for
`J ⊆ I`. -/
noncomputable def StripSchwartzFun.restrict (M : ModulatedGroup G) {I J : Set ℝ} (hJI : J ⊆ I) :
    StripSchwartzFun M I →L[ℂ] StripSchwartzFun M J :=
  let f : StripSchwartzFun M I →ₗ[ℂ] StripSchwartzFun M J :=
    { toFun := fun ϕ ↦ ⟨ϕ.toSmoothFun, ϕ.isStripSchwartz'.mono hJI⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := f
    cont := by
      refine WithSeminorms.continuous_of_isBounded (stripSchwartzFun_withSeminorms M I)
        (stripSchwartzFun_withSeminorms M J) f fun p ↦
        ⟨{(⟨p.1.1, hJI p.1.2⟩, p.2.1, p.2.2)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, stripSeminormFamily_apply,
        stripSeminorm_apply]
      exact le_rfl }

@[simp]
theorem StripSchwartzFun.restrict_toSmoothFun (M : ModulatedGroup G) {I J : Set ℝ} (hJI : J ⊆ I)
    (ϕ : StripSchwartzFun M I) :
    (StripSchwartzFun.restrict M hJI ϕ).toSmoothFun = ϕ.toSmoothFun := rfl

@[simp]
theorem StripSchwartzFun.restrict_apply (M : ModulatedGroup G) {I J : Set ℝ} (hJI : J ⊆ I)
    (ϕ : StripSchwartzFun M I) (g : G) :
    StripSchwartzFun.restrict M hJI ϕ g = ϕ g := rfl

/-- Endpoint map `StripSchwartzFun M [a, b] →L[ℂ] SchwartzFun M × SchwartzFun M` given by twisting
at `a` and `b`. -/
noncomputable def StripSchwartzFun.endpointsCLM (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b) :
    StripSchwartzFun M (Set.Icc a b) →L[ℂ] SchwartzFun M × SchwartzFun M :=
  (StripSchwartzFun.twistCLM M (Set.Icc a b) (Set.left_mem_Icc.mpr hab)).prod
    (StripSchwartzFun.twistCLM M (Set.Icc a b) (Set.right_mem_Icc.mpr hab))

/-- The endpoint map `StripSchwartzFun.endpointsCLM` is injective. -/
theorem StripSchwartzFun.endpointsCLM_injective (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b) :
    Function.Injective (StripSchwartzFun.endpointsCLM M hab) := fun _ _ h ↦
  StripSchwartzFun.ext <| (SmoothFun.mulNormPow M a).injective <|
    congrArg SchwartzFun.toSmoothFun (congrArg Prod.fst h)

private lemma stripSeminorm_Icc_le_endpoints (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b)
    (p : Set.Icc a b × ℕ × invariantDiffOpAlgebra G) (ϕ : StripSchwartzFun M (Set.Icc a b)) :
    stripSeminormFamily M (Set.Icc a b) p ϕ ≤
      schwartzSeminorm M p.2.1 (M.shiftDiffOp a (M.shiftDiffOp (-p.1.1) p.2.2))
          (StripSchwartzFun.endpointsCLM M hab ϕ).1 +
        schwartzSeminorm M p.2.1 (M.shiftDiffOp b (M.shiftDiffOp (-p.1.1) p.2.2))
          (StripSchwartzFun.endpointsCLM M hab ϕ).2 := by
  rw [stripSeminormFamily_apply, stripSeminorm_apply, schwartzSeminorm_le_iff]
  intro g
  exact (weighted_diffOp_mulNormPow_le_endpoints M p.1.2 p.2.1 p.2.2 ϕ.toSmoothFun g).trans <|
    add_le_add
      (le_schwartzSeminorm M p.2.1 _ (StripSchwartzFun.twist M _ (Set.left_mem_Icc.mpr hab) ϕ) g)
      (le_schwartzSeminorm M p.2.1 _ (StripSchwartzFun.twist M _ (Set.right_mem_Icc.mpr hab) ϕ) g)

/-- The endpoint map `StripSchwartzFun.endpointsCLM` is a topological embedding of
`StripSchwartzFun M [a, b]` into `SchwartzFun M × SchwartzFun M`. -/
theorem StripSchwartzFun.isEmbedding_endpointsCLM (M : ModulatedGroup G) {a b : ℝ} (hab : a ≤ b) :
    Topology.IsEmbedding (StripSchwartzFun.endpointsCLM M hab) := by
  refine ⟨?_, StripSchwartzFun.endpointsCLM_injective M hab⟩
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm ?_ ?_
  · rw [← Filter.map_le_iff_le_comap]
    have hcont : Filter.Tendsto (StripSchwartzFun.endpointsCLM M hab) (𝓝 0)
        (𝓝 (StripSchwartzFun.endpointsCLM M hab 0)) :=
      (StripSchwartzFun.endpointsCLM M hab).continuous.continuousAt
    rwa [map_zero] at hcont
  · intro U hU
    rw [(stripSchwartzFun_withSeminorms M (Set.Icc a b)).mem_nhds_iff] at hU
    obtain ⟨s, r, hr, hsU⟩ := hU
    classical
    let sa : Finset (ℕ × invariantDiffOpAlgebra G) :=
      s.image fun p ↦ (p.2.1, M.shiftDiffOp a (M.shiftDiffOp (-p.1.1) p.2.2))
    let sb : Finset (ℕ × invariantDiffOpAlgebra G) :=
      s.image fun p ↦ (p.2.1, M.shiftDiffOp b (M.shiftDiffOp (-p.1.1) p.2.2))
    let Va : Set (SchwartzFun M) := (sa.sup (schwartzSeminormFamily M)).ball 0 (r / 2)
    let Vb : Set (SchwartzFun M) := (sb.sup (schwartzSeminormFamily M)).ball 0 (r / 2)
    have hVa : Va ∈ 𝓝 (0 : SchwartzFun M) :=
      (schwartzFun_withSeminorms M).mem_nhds_iff 0 Va |>.mpr ⟨sa, r / 2, half_pos hr, subset_rfl⟩
    have hVb : Vb ∈ 𝓝 (0 : SchwartzFun M) :=
      (schwartzFun_withSeminorms M).mem_nhds_iff 0 Vb |>.mpr ⟨sb, r / 2, half_pos hr, subset_rfl⟩
    have hVab : Va ×ˢ Vb ∈ 𝓝 ((0 : SchwartzFun M), (0 : SchwartzFun M)) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod hVa hVb
    refine Filter.mem_comap.mpr ⟨Va ×ˢ Vb, hVab, fun ϕ hϕ ↦ hsU ?_⟩
    rw [Seminorm.mem_ball_zero, Seminorm.finset_sup_apply]
    have hlt_all : ∀ p ∈ s, stripSeminormFamily M (Set.Icc a b) p ϕ < r := fun p hp ↦ by
      have hpa : (p.2.1, M.shiftDiffOp a (M.shiftDiffOp (-p.1.1) p.2.2)) ∈ sa :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hpb : (p.2.1, M.shiftDiffOp b (M.shiftDiffOp (-p.1.1) p.2.2)) ∈ sb :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hmem_a : (sa.sup (schwartzSeminormFamily M))
          (StripSchwartzFun.endpointsCLM M hab ϕ).1 < r / 2 :=
        (Seminorm.mem_ball_zero (p := sa.sup (schwartzSeminormFamily M))).mp hϕ.1
      have hmem_b : (sb.sup (schwartzSeminormFamily M))
          (StripSchwartzFun.endpointsCLM M hab ϕ).2 < r / 2 :=
        (Seminorm.mem_ball_zero (p := sb.sup (schwartzSeminormFamily M))).mp hϕ.2
      have hlt_a : schwartzSeminorm M p.2.1 (M.shiftDiffOp a (M.shiftDiffOp (-p.1.1) p.2.2))
          (StripSchwartzFun.endpointsCLM M hab ϕ).1 < r / 2 :=
        lt_of_le_of_lt (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily M) hpa) _)
          hmem_a
      have hlt_b : schwartzSeminorm M p.2.1 (M.shiftDiffOp b (M.shiftDiffOp (-p.1.1) p.2.2))
          (StripSchwartzFun.endpointsCLM M hab ϕ).2 < r / 2 :=
        lt_of_le_of_lt (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily M) hpb) _)
          hmem_b
      linarith [stripSeminorm_Icc_le_endpoints M hab p ϕ]
    have hlt_nn : (s.sup fun p ↦ (⟨stripSeminormFamily M (Set.Icc a b) p ϕ,
        apply_nonneg _ _⟩ : ℝ≥0)) < ⟨r, hr.le⟩ :=
      (Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨r, hr.le⟩ from hr)).mpr fun p hp ↦ hlt_all p hp
    exact NNReal.coe_lt_coe.mpr hlt_nn

end StripSeminormsAndTopology

/-! ### Logarithmic pullbacks and universal Gaussian strip witness -/

section LogNormPullbackAndGaussian

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pulling back a smooth function `f : ℝ → ℂ` along `M.logNorm` yields a strip-weighted Schwartz
function on `I` whenever every exponential twist `x ↦ exp (a * x) * f x` (`a ∈ I`) is rapidly
decaying with all derivatives on `ℝ`. -/
theorem isStripSchwartz_smoothFunOfLogNorm (M : ModulatedGroup G) (I : Set ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ a ∈ I, ∀ k n : ℕ,
      ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n
        (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f x) u‖ ≤ C) :
    IsStripSchwartz M I (smoothFunOfLogNorm M hf) := by
  intro a ha
  have hexp : ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.exp (a * x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hprod : ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f x) := hexp.mul hf
  have heq : SmoothFun.mulNormPow M a (smoothFunOfLogNorm M hf) = smoothFunOfLogNorm M hprod :=
    DFunLike.ext _ _ fun _ ↦ by simp
  rw [heq]
  exact isSchwartz_smoothFunOfLogNorm M hprod (hdecay a ha)

/-- Pullback of a smooth function on `ℝ` with strip-rapidly decaying exponential twists along
`M.logNorm` as an element of `StripSchwartzFun M I`. -/
noncomputable def stripSchwartzFunOfLogNorm (M : ModulatedGroup G) (I : Set ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ a ∈ I, ∀ k n : ℕ,
      ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n
        (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f x) u‖ ≤ C) :
    StripSchwartzFun M I :=
  ⟨smoothFunOfLogNorm M hf, isStripSchwartz_smoothFunOfLogNorm M I hf hdecay⟩

@[simp]
theorem stripSchwartzFunOfLogNorm_apply (M : ModulatedGroup G) (I : Set ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hdecay : ∀ a ∈ I, ∀ k n : ℕ,
      ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ k * ‖iteratedDeriv n
        (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f x) u‖ ≤ C)
    (g : G) :
    stripSchwartzFunOfLogNorm M I hf hdecay g = f (M.logNorm g) := rfl

private noncomputable def gaussStripReal (u : ℝ) : ℂ := Complex.exp (-(u : ℂ) ^ 2)

private lemma contDiff_gaussStripReal : ContDiff ℝ ∞ gaussStripReal :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.pow 2).neg

private lemma exp_mul_gaussStripReal_eq (a x : ℝ) :
    (Real.exp (a * x) : ℂ) * gaussStripReal x =
      Complex.exp ((a : ℂ) * (x : ℂ) - (x : ℂ) ^ 2) := by
  rw [gaussStripReal, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add, sub_eq_add_neg]

private lemma hasDerivAt_exp_mul_gaussStripReal (a u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * gaussStripReal x)
      (((a : ℂ) - 2 * (u : ℂ)) * ((Real.exp (a * u) : ℂ) * gaussStripReal u)) u := by
  rw [funext (exp_mul_gaussStripReal_eq a), exp_mul_gaussStripReal_eq a u]
  have h1 : HasDerivAt (fun z : ℂ ↦ (a : ℂ) * z) (a : ℂ) (u : ℂ) := by
    simpa using (hasDerivAt_id (u : ℂ)).const_mul (a : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (u : ℂ)) (u : ℂ) := by
    simpa using hasDerivAt_pow 2 (u : ℂ)
  exact (by simpa [mul_comm] using (h1.sub h2).cexp :
    HasDerivAt (fun z : ℂ ↦ Complex.exp ((a : ℂ) * z - z ^ 2)) _ (u : ℂ)).comp_ofReal

private lemma exists_poly_iteratedDeriv_exp_mul_gaussStripReal (a : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ u : ℝ,
      iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * gaussStripReal x) u =
        P.eval (u : ℂ) * ((Real.exp (a * u) : ℂ) * gaussStripReal u) := by
  induction n with
  | zero => exact ⟨1, fun _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative + (Polynomial.C (a : ℂ) - Polynomial.C 2 * Polynomial.X) * P, fun u ↦ ?_⟩
    have hP_deriv : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (u : ℂ)) u := by
      simpa using (P.hasDerivAt (u : ℂ)).comp_ofReal
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * gaussStripReal x) =
        (fun t : ℝ ↦ P.eval (t : ℂ)) * (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * gaussStripReal x)
        from funext hP,
      (hP_deriv.mul (hasDerivAt_exp_mul_gaussStripReal a u)).deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

private lemma one_add_abs_pow_mul_exp_neg_sq_le (m : ℕ) (v : ℝ) :
    (1 + |v|) ^ m * Real.exp (-v ^ 2) ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  set r : ℝ := ((m + 1 : ℕ) : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hlin : 1 + |v| ≤ (1 + r) * (1 + v ^ 2 / r) := by
    have habs : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
    have h1 : (1 + r) * (1 + v ^ 2 / r) = 1 + r + v ^ 2 / r + v ^ 2 := by
      field_simp [hr_pos.ne']; ring
    rw [h1]; linarith [show 1 ≤ r by dsimp [r]; exact_mod_cast Nat.succ_pos m,
      show 0 ≤ v ^ 2 / r by positivity]
  have hexp : (1 + v ^ 2 / r) ^ (m + 1) ≤ Real.exp (v ^ 2) := by
    calc (1 + v ^ 2 / r) ^ (m + 1) ≤ (Real.exp (v ^ 2 / r)) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (v ^ 2 / r)]) _
      _ = Real.exp (r * (v ^ 2 / r)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (v ^ 2) := by congr 1; field_simp [hr_pos.ne']
  have hpow2 : (1 + |v|) ^ (m + 1) ≤ (1 + r) ^ (m + 1) * (1 + v ^ 2 / r) ^ (m + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin (m + 1)
  have hbound : (1 + |v|) ^ m ≤ (1 + r) ^ (m + 1) * Real.exp (v ^ 2) :=
    (pow_le_pow_right₀ (by linarith [abs_nonneg v]) (Nat.le_succ m)).trans <|
      hpow2.trans <| mul_le_mul_of_nonneg_left hexp (by positivity)
  calc (1 + |v|) ^ m * Real.exp (-v ^ 2)
      ≤ ((1 + r) ^ (m + 1) * Real.exp (v ^ 2)) * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = (1 + r) ^ (m + 1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma norm_eval_ofReal_le (P : Polynomial ℂ) (u : ℝ) :
    ‖P.eval (u : ℂ)‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * (1 + |u|) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg u) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg u])
        (Polynomial.le_natDegree_of_mem_supp i hi))) (norm_nonneg _)

private lemma exp_mul_gaussStripReal_rapidDecay (a : ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      (1 + |u|) ^ k * ‖iteratedDeriv n
        (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * gaussStripReal x) u‖ ≤ C := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_exp_mul_gaussStripReal a n
  let m : ℕ := k + P.natDegree; let A : ℝ := ∑ i ∈ P.support, ‖P.coeff i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨A * Real.exp (a ^ 2 / 4) * (1 + |a / 2|) ^ m * (1 + ((m + 1 : ℕ) : ℝ)) ^ (m + 1),
    fun u ↦ ?_⟩
  rw [hP u, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show ‖gaussStripReal u‖ = Real.exp (-u ^ 2) by
      rw [gaussStripReal, Complex.norm_exp, show (-(u : ℂ) ^ 2).re = -u ^ 2 by simp [sq]],
    ← Real.exp_add, show a * u + -u ^ 2 = a ^ 2 / 4 + -(u - a / 2) ^ 2 by ring, Real.exp_add]
  have hshift : 1 + |u| ≤ (1 + |a / 2|) * (1 + |u - a / 2|) := by
    have htri : |u| ≤ |u - a / 2| + |a / 2| := by
      simpa [sub_add_cancel] using abs_add_le (u - a / 2) (a / 2)
    nlinarith [abs_nonneg (a / 2), abs_nonneg (u - a / 2)]
  have hpow_shift : (1 + |u|) ^ m ≤ (1 + |a / 2|) ^ m * (1 + |u - a / 2|) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hshift m
  calc
    (1 + |u|) ^ k * (‖P.eval (u : ℂ)‖ * (Real.exp (a ^ 2 / 4) * Real.exp (-(u - a / 2) ^ 2)))
      ≤ (1 + |u|) ^ k *
          ((A * (1 + |u|) ^ P.natDegree) * (Real.exp (a ^ 2 / 4) * Real.exp (-(u - a / 2) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_eval_ofReal_le P u) (by positivity)) (by positivity)
    _ = A * Real.exp (a ^ 2 / 4) * ((1 + |u|) ^ m * Real.exp (-(u - a / 2) ^ 2)) := by
        dsimp [m]; rw [pow_add]; ring
    _ ≤ A * Real.exp (a ^ 2 / 4) *
          (((1 + |a / 2|) ^ m * (1 + |u - a / 2|) ^ m) * Real.exp (-(u - a / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_shift (Real.exp_pos _).le)
          (by positivity)
    _ = A * Real.exp (a ^ 2 / 4) * (1 + |a / 2|) ^ m *
          ((1 + |u - a / 2|) ^ m * Real.exp (-(u - a / 2) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_neg_sq_le m (u - a / 2))
          (by positivity)

/-- Explicit universal nonvanishing Gaussian strip-weighted Schwartz function
`g ↦ exp (-(M.logNorm g) ^ 2)` in `StripSchwartzFun M I` for every exponent set `I : Set ℝ`. -/
noncomputable def gaussianStripFun (M : ModulatedGroup G) (I : Set ℝ) : StripSchwartzFun M I :=
  stripSchwartzFunOfLogNorm M I
    (f := fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2))
    (by exact contDiff_gaussStripReal)
    (by exact fun a _ k n ↦ exp_mul_gaussStripReal_rapidDecay a k n)

@[simp]
theorem gaussianStripFun_apply (M : ModulatedGroup G) (I : Set ℝ) (g : G) :
    gaussianStripFun M I g = Complex.exp (-(M.logNorm g : ℂ) ^ 2) := rfl

/-- The universal Gaussian strip-weighted Schwartz function evaluates to `1` at `1 : G`. -/
theorem gaussianStripFun_one (M : ModulatedGroup G) (I : Set ℝ) :
    gaussianStripFun M I 1 = 1 := by simp

end LogNormPullbackAndGaussian

end SchwartzBruhat
