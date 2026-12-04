module

public import PaperLib.AlgebraicGeometry.Birational.Contraction
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus

/-!
# Canonical Divisors, Real Cartier Divisors, Pullbacks, and Positivity Cones

Under standard Lean axioms, scheme-theoretic API for canonical divisors, $\mathbb{Q}$- and
$\mathbb{R}$-Cartier
divisors, dominant $\mathbb{R}$-Cartier pullbacks, $\mathbb{Q}$- and $\mathbb{R}$-linear
equivalence, positivity cones ($\mathbb{R}$-ample, $\mathbb{R}$-semiample, $\mathbb{R}$-nef, big,
$\mathbb{R}$-big, $\mathbb{R}$-pseudo-effective), and $\mathbb{Q}$-factoriality on normal
Noetherian integral schemes.

## Main declarations
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsCanonicalDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsCompatibleCanonicalDivisor`
- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.toSchemeRatWeilDivisor`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor.toSchemeRealWeilDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQCartier`,
  `TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQLinearEquiv`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRCartier`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRLinearEquiv`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.pullbackRCartier`
- `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRSemiample`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRNef`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsBigWeilDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRBig`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRPseudoEffective`
- `TauCeti.AlgebraicGeometry.Scheme.IsQFactorial`
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct Polynomial
namespace TauCeti.AlgebraicGeometry
universe u
noncomputable section

/-! ### Part 1: Canonical Divisors on Normal Varieties -/
namespace SchemeWeilDivisor

section CanonicalDivisor
open Scheme.Modules (restrictFunctor restrictFunctorIsoPullback restrictFunctorId
  restrictFunctorCongr restrictFunctorComp)
variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A Weil divisor $K$ on $X / k$ is a **canonical divisor** if
$\mathcal{O}_X(K)|_{X_{\mathrm{sm}}} \cong \omega_{X_{\mathrm{sm}}/k}$. -/
def IsCanonicalDivisor (K : SchemeWeilDivisor X) : Prop :=
  let U := (X ↘ Spec (.of k)).smoothLocus
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  Nonempty ((sheaf K).restrict U.ι ≅ (AlgebraicGeometry.canonicalSheaf k U.toScheme).obj)

/-- Definitional unfolding of `IsCanonicalDivisor`. -/
theorem isCanonicalDivisor_def (K : SchemeWeilDivisor X) : K.IsCanonicalDivisor k =
    let U := (X ↘ Spec (.of k)).smoothLocus
    let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
    have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
    Nonempty ((sheaf K).restrict U.ι ≅
      (AlgebraicGeometry.canonicalSheaf k U.toScheme).obj) := rfl

/-- Characterization of `IsCanonicalDivisor` via restriction of `sheaf K` to the smooth locus. -/
@[grind =] theorem isCanonicalDivisor_iff {K : SchemeWeilDivisor X} :
    K.IsCanonicalDivisor k ↔
      let U := (X ↘ Spec (.of k)).smoothLocus
      let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
      have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
      Nonempty ((sheaf K).restrict U.ι ≅
        (AlgebraicGeometry.canonicalSheaf k U.toScheme).obj) := Iff.rfl

/-- On a smooth variety $X / k$, $K$ is canonical iff $\mathcal{O}_X(K) \cong \omega_{X/k}$. -/
theorem isCanonicalDivisor_iff_of_smooth [Smooth (X ↘ Spec (.of k))] (K : SchemeWeilDivisor X) :
    K.IsCanonicalDivisor k ↔
      Nonempty (sheaf K ≅ (AlgebraicGeometry.canonicalSheaf k X).obj) := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  have : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  have : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective U.ι).mpr ⟨inferInstance,
    ⟨fun x ↦ ⟨⟨x, by change x ∈ (X ↘ Spec (.of k)).smoothLocus
                     rw [Scheme.Hom.smoothLocus_eq_top]; trivial⟩, rfl⟩⟩⟩
  let ωX := AlgebraicGeometry.canonicalSheaf k X
  let eω : ωX.obj.restrict U.ι ≅ (AlgebraicGeometry.canonicalSheaf k U.toScheme).obj :=
    (restrictFunctorIsoPullback U.ι).app _ ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj U.ι ωX).symm ≪≫
      (SheafOfModules.isInvertible U.toScheme).ι.mapIso
        (AlgebraicGeometry.pullbackCanonicalSheafIso k U.ι)
  rw [isCanonicalDivisor_iff]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨(restrictFunctor U.ι).mapIso e ≪≫ eω⟩⟩
  have : IsOpenImmersion (inv U.ι) := inferInstance
  let c (M : X.Modules) : M ≅ (M.restrict U.ι).restrict (inv U.ι) :=
    (restrictFunctorId.app M).symm ≪≫
      (restrictFunctorCongr (IsIso.inv_hom_id U.ι).symm).app M ≪≫
      (restrictFunctorComp (inv U.ι) U.ι).app M
  exact ⟨c _ ≪≫ (restrictFunctor (inv U.ι)).mapIso (e ≪≫ eω.symm) ≪≫ (c _).symm⟩
end CanonicalDivisor

section CanonicalDivisorNoetherian
variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {K K' : SchemeWeilDivisor X}

/-- Any Weil divisor linearly equivalent to a canonical divisor is also canonical. -/
theorem IsCanonicalDivisor.of_linearlyEquivalent (hK : K.IsCanonicalDivisor k)
    (hlin : (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent K K') :
    K'.IsCanonicalDivisor k := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  obtain ⟨e⟩ := hK; obtain ⟨e'⟩ := nonempty_iso_sheaf_of_linearlyEquivalent hlin
  exact ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e'.symm ≪≫ e⟩

/-- Linearly equivalent Weil divisors are canonical simultaneously. -/
theorem isCanonicalDivisor_iff_of_linearlyEquivalent
    (hlin : (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent K K') :
    K.IsCanonicalDivisor k ↔ K'.IsCanonicalDivisor k :=
  ⟨fun h ↦ h.of_linearlyEquivalent k hlin, fun h ↦ h.of_linearlyEquivalent k hlin.symm⟩

/-- Adding a principal Weil divisor preserves the property of being a canonical divisor. -/
theorem isCanonicalDivisor_add_principalDivisor_iff (K : SchemeWeilDivisor X)
    (g : Additive X.functionFieldˣ) :
    (K + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g).IsCanonicalDivisor k ↔
      K.IsCanonicalDivisor k :=
  isCanonicalDivisor_iff_of_linearlyEquivalent k
    (WeilDivisor.OrderSystem.linearlyEquivalent_add_principalDivisor _ K g)
end CanonicalDivisorNoetherian

section CompatibleCanonical
variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
  [IsLocallyNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- Canonical divisors $K_X, K_Y$ are **compatible** along a $k$-morphism $f : Y \to X$ if they
agree on all codimension-one points outside the exceptional locus of $f$. -/
def IsCompatibleCanonicalDivisor (f : Y ⟶ X)
    (K_X : SchemeWeilDivisor X) (K_Y : SchemeWeilDivisor Y) : Prop :=
  K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧
    ∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus →
      ∃ x : CodimensionOnePoint X, f (y : Y) = (x : X) ∧ K_Y y = K_X x

/-- Characterization of `IsCompatibleCanonicalDivisor` by agreement outside `f.exceptionalLocus`. -/
@[grind =] theorem isCompatibleCanonicalDivisor_iff (f : Y ⟶ X)
    {K_X : SchemeWeilDivisor X} {K_Y : SchemeWeilDivisor Y} :
    IsCompatibleCanonicalDivisor k f K_X K_Y ↔ K_X.IsCanonicalDivisor k ∧
      K_Y.IsCanonicalDivisor k ∧ ∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus →
        ∃ x : CodimensionOnePoint X, f (y : Y) = (x : X) ∧ K_Y y = K_X x := Iff.rfl

/-- Every canonical divisor is compatible with itself along the identity morphism. -/
theorem IsCompatibleCanonicalDivisor.refl {K_X : SchemeWeilDivisor X}
    (hK : K_X.IsCanonicalDivisor k) : IsCompatibleCanonicalDivisor k (𝟙 X) K_X K_X :=
  ⟨hK, hK, fun y _ ↦ ⟨y, rfl, rfl⟩⟩
end CompatibleCanonical
end SchemeWeilDivisor

/-! ### Part 2: $\mathbb{Q}$-Cartier, $\mathbb{R}$-Cartier, $\mathbb{Q}$-Factorial, and Pullbacks -/
namespace Scheme
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- $\mathbb{Q}$-linear cycle map from $\mathbb{Q}$-Cartier divisors to $\mathbb{Q}$-Weil
divisors. -/
def RatCartierDivisor.toSchemeRatWeilDivisor :
    RatCartierDivisor X →ₗ[ℚ] SchemeRatWeilDivisor X :=
  let _ := Classical.decEq (CodimensionOnePoint X)
  (TensorProduct.finsuppScalarRight ℤ ℚ ℚ _).toLinearMap.comp
    RatCartierDivisor.toWeilDivisorLinearMap

/-- Evaluation of the $\mathbb{Q}$-Cartier cycle map on a pure tensor `q ⊗ₜ[ℤ] D`. -/
@[simp, grind =] theorem RatCartierDivisor.toSchemeRatWeilDivisor_tmul (q : ℚ)
    (D : CartierDivisor X) : RatCartierDivisor.toSchemeRatWeilDivisor (q ⊗ₜ[ℤ] D) =
      q • WeilDivisor.toRatWeilDivisor D.toWeilDivisor := by
  let _ := Classical.decEq (CodimensionOnePoint X)
  ext x; simp [toSchemeRatWeilDivisor, WeilDivisor.toRatWeilDivisor_apply, mul_comm]

/-- On a normal Noetherian integral scheme, the $\mathbb{Q}$-Cartier cycle map is injective. -/
theorem RatCartierDivisor.toSchemeRatWeilDivisor_injective [IsNormalScheme X] :
    Function.Injective (RatCartierDivisor.toSchemeRatWeilDivisor (X := X)) :=
  let _ := Classical.decEq (CodimensionOnePoint X)
  (TensorProduct.finsuppScalarRight ℤ ℚ ℚ _).injective.comp
    (toWeilDivisorLinearMap_injective_of_injective CartierDivisor.toWeilDivisorHom_injective)

/-- $\mathbb{R}$-linear cycle map from $\mathbb{R}$-Cartier divisors to $\mathbb{R}$-Weil
divisors. -/
def RealCartierDivisor.toSchemeRealWeilDivisor :
    RealCartierDivisor X →ₗ[ℝ] SchemeRealWeilDivisor X :=
  let _ := Classical.decEq (CodimensionOnePoint X)
  (TensorProduct.finsuppScalarRight ℤ ℝ ℝ _).toLinearMap.comp
    RealCartierDivisor.toWeilDivisorLinearMap

/-- Evaluation of the $\mathbb{R}$-Cartier cycle map on a pure tensor `r ⊗ₜ[ℤ] D`. -/
@[simp, grind =] theorem RealCartierDivisor.toSchemeRealWeilDivisor_tmul (r : ℝ)
    (D : CartierDivisor X) : RealCartierDivisor.toSchemeRealWeilDivisor (r ⊗ₜ[ℤ] D) =
      r • WeilDivisor.toRealWeilDivisor D.toWeilDivisor := by
  let _ := Classical.decEq (CodimensionOnePoint X)
  ext x; simp [toSchemeRealWeilDivisor, WeilDivisor.toRealWeilDivisor_apply, mul_comm]

/-- Compatibility of the $\mathbb{Q}$- and $\mathbb{R}$-Cartier cycle maps under scalar extension
$\mathbb{Q} \to \mathbb{R}$. -/
theorem RealCartierDivisor.toSchemeRealWeilDivisor_toRealCartierDivisor (D : RatCartierDivisor X) :
    RealCartierDivisor.toSchemeRealWeilDivisor (RatCartierDivisor.toRealCartierDivisor D) =
      RatWeilDivisor.toRealWeilDivisor (RatCartierDivisor.toSchemeRatWeilDivisor D) := by
  induction D using TensorProduct.inductionOn with
  | tmul q C =>
    ext x; simp [RatCartierDivisor.toRealCartierDivisor_tmul, WeilDivisor.toRealWeilDivisor_apply,
      WeilDivisor.toRatWeilDivisor_apply, RatWeilDivisor.toRealWeilDivisor_apply, Rat.smul_def]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- On a normal Noetherian integral scheme, the $\mathbb{R}$-Cartier cycle map is injective. -/
theorem RealCartierDivisor.toSchemeRealWeilDivisor_injective [IsNormalScheme X] :
    Function.Injective (RealCartierDivisor.toSchemeRealWeilDivisor (X := X)) :=
  let _ := Classical.decEq (CodimensionOnePoint X)
  (TensorProduct.finsuppScalarRight ℤ ℝ ℝ _).injective.comp
    (toWeilDivisorLinearMap_injective_of_injective CartierDivisor.toWeilDivisorHom_injective)
end Scheme

namespace SchemeRatWeilDivisor
open TauCeti.AlgebraicGeometry.Scheme (RatCartierDivisor)
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  {D D₁ D₂ D₃ E₁ E₂ : SchemeRatWeilDivisor X}

/-- $\mathbb{Q}$-Cartier property for $\mathbb{Q}$-Weil divisors. -/
def IsQCartier (D : SchemeRatWeilDivisor X) : Prop :=
  D ∈ LinearMap.range (RatCartierDivisor.toSchemeRatWeilDivisor (X := X))

/-- Definitional unfolding of `IsQCartier`. -/
theorem isQCartier_def (D : SchemeRatWeilDivisor X) :
    IsQCartier D = (D ∈ LinearMap.range (RatCartierDivisor.toSchemeRatWeilDivisor (X := X))) := rfl

/-- Characterization of `IsQCartier` as lying in the image of the $\mathbb{Q}$-Cartier cycle map. -/
@[grind =] theorem isQCartier_iff :
    IsQCartier D ↔ ∃ C : RatCartierDivisor X, RatCartierDivisor.toSchemeRatWeilDivisor C = D :=
  Iff.rfl

/-- The zero $\mathbb{Q}$-Weil divisor is $\mathbb{Q}$-Cartier. -/
theorem isQCartier_zero : IsQCartier (0 : SchemeRatWeilDivisor X) := Submodule.zero_mem _

/-- The sum of two $\mathbb{Q}$-Cartier divisors is $\mathbb{Q}$-Cartier. -/
theorem IsQCartier.add (h₁ : IsQCartier D₁) (h₂ : IsQCartier D₂) :
    IsQCartier (D₁ + D₂) := Submodule.add_mem _ h₁ h₂

/-- The negation of a $\mathbb{Q}$-Cartier divisor is $\mathbb{Q}$-Cartier. -/
theorem IsQCartier.neg (h : IsQCartier D) : IsQCartier (-D) := Submodule.neg_mem _ h

/-- A rational scalar multiple of a $\mathbb{Q}$-Cartier divisor is $\mathbb{Q}$-Cartier. -/
theorem IsQCartier.smul (h : IsQCartier D) (q : ℚ) :
    IsQCartier (q • D) := Submodule.smul_mem _ q h

/-- Every integral Cartier divisor defines a $\mathbb{Q}$-Cartier $\mathbb{Q}$-Weil divisor. -/
theorem isQCartier_toRatWeilDivisor_toWeilDivisor (C : Scheme.CartierDivisor X) :
    IsQCartier (WeilDivisor.toRatWeilDivisor C.toWeilDivisor) := ⟨(1 : ℚ) ⊗ₜ[ℤ] C, by simp⟩

/-- The $\mathbb{Q}$-subspace of $\mathrm{Div}_{\mathbb{Q}}(X)$ spanned by principal divisors. -/
def principalSpan : Submodule ℚ (SchemeRatWeilDivisor X) :=
  Submodule.span ℚ (Set.range fun g : Additive X.functionFieldˣ ↦
    WeilDivisor.toRatWeilDivisor ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g))

/-- $\mathbb{Q}$-linear equivalence $D_1 \sim_{\mathbb{Q}} D_2$ of $\mathbb{Q}$-Weil divisors. -/
def IsQLinearEquiv (D₁ D₂ : SchemeRatWeilDivisor X) : Prop := D₁ - D₂ ∈ principalSpan (X := X)

/-- Characterization of $\mathbb{Q}$-linear equivalence via membership in `principalSpan`. -/
@[simp, grind =] theorem isQLinearEquiv_iff :
    IsQLinearEquiv D₁ D₂ ↔ D₁ - D₂ ∈ principalSpan (X := X) := Iff.rfl

/-- Reflexivity of $\mathbb{Q}$-linear equivalence. -/
theorem IsQLinearEquiv.refl (D : SchemeRatWeilDivisor X) : IsQLinearEquiv D D :=
  show D - D ∈ _ from (sub_self D).symm ▸ Submodule.zero_mem _

/-- Symmetry of $\mathbb{Q}$-linear equivalence. -/
theorem IsQLinearEquiv.symm (h : IsQLinearEquiv D₁ D₂) : IsQLinearEquiv D₂ D₁ :=
  show D₂ - D₁ ∈ _ from neg_sub D₁ D₂ ▸ Submodule.neg_mem _ h

/-- Transitivity of $\mathbb{Q}$-linear equivalence. -/
theorem IsQLinearEquiv.trans (h₁₂ : IsQLinearEquiv D₁ D₂)
    (h₂₃ : IsQLinearEquiv D₂ D₃) : IsQLinearEquiv D₁ D₃ :=
  show D₁ - D₃ ∈ _ from (sub_add_sub_cancel D₁ D₂ D₃) ▸ Submodule.add_mem _ h₁₂ h₂₃

/-- $\mathbb{Q}$-linear equivalence is compatible with addition. -/
theorem IsQLinearEquiv.add (h₁ : IsQLinearEquiv D₁ D₂) (h₂ : IsQLinearEquiv E₁ E₂) :
    IsQLinearEquiv (D₁ + E₁) (D₂ + E₂) :=
  show _ ∈ _ from (add_sub_add_comm D₁ E₁ D₂ E₂).symm ▸ Submodule.add_mem _ h₁ h₂

/-- $\mathbb{Q}$-linear equivalence is compatible with rational scalar multiplication. -/
theorem IsQLinearEquiv.smul (h : IsQLinearEquiv D₁ D₂) (q : ℚ) :
    IsQLinearEquiv (q • D₁) (q • D₂) :=
  show _ ∈ _ from smul_sub q D₁ D₂ ▸ Submodule.smul_mem _ q h
end SchemeRatWeilDivisor

namespace SchemeRealWeilDivisor
open TauCeti.AlgebraicGeometry.Scheme (RealCartierDivisor)
section RCartier
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  {D D₁ D₂ D₃ E₁ E₂ : SchemeRealWeilDivisor X}

/-- $\mathbb{R}$-Cartier property for $\mathbb{R}$-Weil divisors. -/
def IsRCartier (D : SchemeRealWeilDivisor X) : Prop :=
  D ∈ LinearMap.range (RealCartierDivisor.toSchemeRealWeilDivisor (X := X))

/-- Definitional unfolding of `IsRCartier`. -/
theorem isRCartier_def (D : SchemeRealWeilDivisor X) :
    IsRCartier D = (D ∈ LinearMap.range (RealCartierDivisor.toSchemeRealWeilDivisor (X := X))) :=
  rfl

/-- Characterization of `IsRCartier` as lying in the image of the $\mathbb{R}$-Cartier cycle map. -/
@[grind =] theorem isRCartier_iff :
    IsRCartier D ↔ ∃ C : RealCartierDivisor X, RealCartierDivisor.toSchemeRealWeilDivisor C = D :=
  Iff.rfl

/-- The zero $\mathbb{R}$-Weil divisor is $\mathbb{R}$-Cartier. -/
theorem isRCartier_zero : IsRCartier (0 : SchemeRealWeilDivisor X) := Submodule.zero_mem _

/-- The sum of two $\mathbb{R}$-Cartier divisors is $\mathbb{R}$-Cartier. -/
theorem IsRCartier.add (h₁ : IsRCartier D₁) (h₂ : IsRCartier D₂) :
    IsRCartier (D₁ + D₂) := Submodule.add_mem _ h₁ h₂

/-- The negation of an $\mathbb{R}$-Cartier divisor is $\mathbb{R}$-Cartier. -/
theorem IsRCartier.neg (h : IsRCartier D) : IsRCartier (-D) := Submodule.neg_mem _ h

/-- A real scalar multiple of an $\mathbb{R}$-Cartier divisor is $\mathbb{R}$-Cartier. -/
theorem IsRCartier.smul (h : IsRCartier D) (r : ℝ) :
    IsRCartier (r • D) := Submodule.smul_mem _ r h

/-- Every integral Cartier divisor defines an $\mathbb{R}$-Cartier $\mathbb{R}$-Weil divisor. -/
theorem isRCartier_toRealWeilDivisor_toWeilDivisor (C : Scheme.CartierDivisor X) :
    IsRCartier (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) := ⟨(1 : ℝ) ⊗ₜ[ℤ] C, by simp⟩

/-- Every $\mathbb{Q}$-Cartier divisor becomes $\mathbb{R}$-Cartier after scalar extension
$\mathbb{Q} \to \mathbb{R}$. -/
theorem _root_.TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQCartier.toReal_isRCartier
    {D : SchemeRatWeilDivisor X} (hD : SchemeRatWeilDivisor.IsQCartier D) :
    IsRCartier (RatWeilDivisor.toRealWeilDivisor D) :=
  let ⟨C, hC⟩ := hD
  ⟨Scheme.RatCartierDivisor.toRealCartierDivisor C,
    hC ▸ RealCartierDivisor.toSchemeRealWeilDivisor_toRealCartierDivisor C⟩

/-- The $\mathbb{R}$-subspace of $\mathrm{Div}_{\mathbb{R}}(X)$ spanned by principal divisors. -/
def principalSpan : Submodule ℝ (SchemeRealWeilDivisor X) :=
  Submodule.span ℝ (Set.range fun g : Additive X.functionFieldˣ ↦
    WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g))

/-- $\mathbb{R}$-linear equivalence $D_1 \sim_{\mathbb{R}} D_2$ of $\mathbb{R}$-Weil divisors. -/
def IsRLinearEquiv (D₁ D₂ : SchemeRealWeilDivisor X) : Prop := D₁ - D₂ ∈ principalSpan (X := X)

/-- Characterization of $\mathbb{R}$-linear equivalence via membership in `principalSpan`. -/
@[simp, grind =] theorem isRLinearEquiv_iff :
    IsRLinearEquiv D₁ D₂ ↔ D₁ - D₂ ∈ principalSpan (X := X) := Iff.rfl

/-- Reflexivity of $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.refl (D : SchemeRealWeilDivisor X) : IsRLinearEquiv D D :=
  show D - D ∈ _ from (sub_self D).symm ▸ Submodule.zero_mem _

/-- Symmetry of $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.symm (h : IsRLinearEquiv D₁ D₂) : IsRLinearEquiv D₂ D₁ :=
  show D₂ - D₁ ∈ _ from neg_sub D₁ D₂ ▸ Submodule.neg_mem _ h

/-- Transitivity of $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.trans (h₁₂ : IsRLinearEquiv D₁ D₂)
    (h₂₃ : IsRLinearEquiv D₂ D₃) : IsRLinearEquiv D₁ D₃ :=
  show D₁ - D₃ ∈ _ from (sub_add_sub_cancel D₁ D₂ D₃) ▸ Submodule.add_mem _ h₁₂ h₂₃

/-- $\mathbb{R}$-linear equivalence is compatible with addition. -/
theorem IsRLinearEquiv.add (h₁ : IsRLinearEquiv D₁ D₂) (h₂ : IsRLinearEquiv E₁ E₂) :
    IsRLinearEquiv (D₁ + E₁) (D₂ + E₂) :=
  show _ ∈ _ from (add_sub_add_comm D₁ E₁ D₂ E₂).symm ▸ Submodule.add_mem _ h₁ h₂

/-- $\mathbb{R}$-linear equivalence is compatible with real scalar multiplication. -/
theorem IsRLinearEquiv.smul (h : IsRLinearEquiv D₁ D₂) (r : ℝ) :
    IsRLinearEquiv (r • D₁) (r • D₂) :=
  show _ ∈ _ from smul_sub r D₁ D₂ ▸ Submodule.smul_mem _ r h

/-- Every divisor in the $\mathbb{R}$-span of principal divisors is $\mathbb{R}$-Cartier. -/
theorem isRCartier_of_mem_principalSpan (hD : D ∈ principalSpan (X := X)) : IsRCartier D := by
  refine Submodule.span_induction (p := fun z _ ↦ IsRCartier z)
    ?_ isRCartier_zero (fun _ _ _ _ hx hy ↦ hx.add hy) (fun r _ _ hx ↦ hx.smul r) hD
  rintro _ ⟨g, rfl⟩
  change IsRCartier (WeilDivisor.toRealWeilDivisor
    ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g))
  rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g]
  exact isRCartier_toRealWeilDivisor_toWeilDivisor _

/-- $\mathbb{R}$-linearly equivalent $\mathbb{R}$-Weil divisors are $\mathbb{R}$-Cartier
simultaneously. -/
theorem IsRLinearEquiv.isRCartier_iff (h : IsRLinearEquiv D₁ D₂) :
    IsRCartier D₁ ↔ IsRCartier D₂ :=
  ⟨fun h₁ ↦ sub_sub_cancel D₁ D₂ ▸ Submodule.sub_mem _ h₁ (isRCartier_of_mem_principalSpan h),
   fun h₂ ↦ sub_add_cancel D₁ D₂ ▸ (isRCartier_of_mem_principalSpan h).add h₂⟩
end RCartier

section PullbackRCartier
variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
  {D D₁ D₂ : SchemeRealWeilDivisor X}

/-- Dominant pullback of an $\mathbb{R}$-Cartier divisor along $f : Y \to X$. -/
def pullbackRCartier (f : Y ⟶ X) [IsDominant f] (D : SchemeRealWeilDivisor X)
    (hD : IsRCartier D) : SchemeRealWeilDivisor Y :=
  RealCartierDivisor.toSchemeRealWeilDivisor (RealCartierDivisor.pullback f hD.choose)

/-- Definitional unfolding of `pullbackRCartier`. -/
theorem pullbackRCartier_def (f : Y ⟶ X) [IsDominant f] (D : SchemeRealWeilDivisor X)
    (hD : IsRCartier D) : pullbackRCartier f D hD =
      RealCartierDivisor.toSchemeRealWeilDivisor (RealCartierDivisor.pullback f hD.choose) := rfl

/-- The dominant pullback of an $\mathbb{R}$-Cartier divisor is $\mathbb{R}$-Cartier. -/
theorem isRCartier_pullbackRCartier (f : Y ⟶ X) [IsDominant f] (D : SchemeRealWeilDivisor X)
    (hD : IsRCartier D) : IsRCartier (pullbackRCartier f D hD) := ⟨_, rfl⟩

/-- On a normal scheme, `pullbackRCartier` is independent of the choice of representing
$\mathbb{R}$-Cartier divisor. -/
theorem pullbackRCartier_eq_of_eq [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (hD : IsRCartier D) {C : RealCartierDivisor X}
    (hC : RealCartierDivisor.toSchemeRealWeilDivisor C = D) :
    pullbackRCartier f D hD =
      RealCartierDivisor.toSchemeRealWeilDivisor (RealCartierDivisor.pullback f C) := by
  rw [pullbackRCartier_def,
    RealCartierDivisor.toSchemeRealWeilDivisor_injective (hD.choose_spec.trans hC.symm)]

/-- Pulling back an $\mathbb{R}$-Cartier divisor along the identity morphism is the identity. -/
theorem pullbackRCartier_id (D : SchemeRealWeilDivisor X) (hD : IsRCartier D) :
    pullbackRCartier (𝟙 X) D hD = D := by
  rw [pullbackRCartier_def, RealCartierDivisor.pullback_id, LinearMap.id_apply, hD.choose_spec]

/-- Functoriality of dominant $\mathbb{R}$-Cartier pullback along compositions. -/
theorem pullbackRCartier_comp [IsNormalScheme Y] [IsIntegral Z] [IsNoetherian Z]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] (D : SchemeRealWeilDivisor X)
    (hD : IsRCartier D) : pullbackRCartier (g ≫ f) D hD =
      pullbackRCartier g (pullbackRCartier f D hD) (isRCartier_pullbackRCartier f D hD) := by
  rw [pullbackRCartier_eq_of_eq g (isRCartier_pullbackRCartier f D hD) (C :=
    RealCartierDivisor.pullback f hD.choose) rfl, pullbackRCartier_def,
    RealCartierDivisor.pullback_comp, LinearMap.comp_apply]

/-- Pulling back the zero $\mathbb{R}$-Cartier divisor yields `0`. -/
theorem pullbackRCartier_zero [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f] :
    pullbackRCartier f 0 isRCartier_zero = 0 := by
  rw [pullbackRCartier_eq_of_eq f isRCartier_zero (C := 0) (map_zero _), map_zero, map_zero]

/-- Dominant $\mathbb{R}$-Cartier pullback is additive on normal schemes. -/
theorem pullbackRCartier_add [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (h₁ : IsRCartier D₁) (h₂ : IsRCartier D₂) :
    pullbackRCartier f (D₁ + D₂) (h₁.add h₂) =
      pullbackRCartier f D₁ h₁ + pullbackRCartier f D₂ h₂ := by
  rw [pullbackRCartier_eq_of_eq f (h₁.add h₂) (C := h₁.choose + h₂.choose)
    (by rw [map_add, h₁.choose_spec, h₂.choose_spec]), map_add, map_add]; rfl

/-- Dominant $\mathbb{R}$-Cartier pullback preserves real scalar multiplication on normal
schemes. -/
theorem pullbackRCartier_smul [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f] (r : ℝ)
    (hD : IsRCartier D) :
    pullbackRCartier f (r • D) (hD.smul r) = r • pullbackRCartier f D hD := by
  rw [pullbackRCartier_eq_of_eq f (hD.smul r) (C := r • hD.choose)
    (by rw [map_smul, hD.choose_spec]), map_smul, map_smul]; rfl
end PullbackRCartier

/-! ### Part 3: Ample, Semiample, Nef, Big, and Pseudo-Effective $\mathbb{R}$-Divisors -/
section Positivity
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] {D D₁ D₂ : SchemeRealWeilDivisor X}

/-- An $\mathbb{R}$-Weil divisor is **$\mathbb{R}$-ample** if it is $\mathbb{R}$-linearly
equivalent to a nonempty positive real linear combination of ample Cartier divisors. -/
def IsRAmple (D : SchemeRealWeilDivisor X) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (c : Fin n → ℝ) (A : Fin n → Scheme.CartierDivisor X),
    (∀ i, 0 < c i) ∧ (∀ i, (A i).toLineBundleClass.IsAmple) ∧
      IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (A i).toWeilDivisor)

/-- Definitional unfolding of `IsRAmple`. -/
theorem isRAmple_def (D : SchemeRealWeilDivisor X) : IsRAmple D =
    ∃ (n : ℕ) (_ : 0 < n) (c : Fin n → ℝ) (A : Fin n → Scheme.CartierDivisor X),
      (∀ i, 0 < c i) ∧ (∀ i, (A i).toLineBundleClass.IsAmple) ∧
        IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (A i).toWeilDivisor) := rfl

/-- Characterization of `IsRAmple` via a nonempty positive combination of ample Cartier divisors. -/
@[grind =] theorem isRAmple_iff : IsRAmple D ↔
    ∃ (n : ℕ) (_ : 0 < n) (c : Fin n → ℝ) (A : Fin n → Scheme.CartierDivisor X),
      (∀ i, 0 < c i) ∧ (∀ i, (A i).toLineBundleClass.IsAmple) ∧
        IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (A i).toWeilDivisor) := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor is **$\mathbb{R}$-semiample** if it is $\mathbb{R}$-linearly
equivalent to a nonnegative real linear combination of semiample Cartier divisors. -/
def IsRSemiample (D : SchemeRealWeilDivisor X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (S : Fin n → Scheme.CartierDivisor X),
    (∀ i, 0 ≤ c i) ∧ (∀ i, (S i).toLineBundleClass.IsSemiample) ∧
      IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor)

/-- Definitional unfolding of `IsRSemiample`. -/
theorem isRSemiample_def (D : SchemeRealWeilDivisor X) : IsRSemiample D =
    ∃ (n : ℕ) (c : Fin n → ℝ) (S : Fin n → Scheme.CartierDivisor X),
      (∀ i, 0 ≤ c i) ∧ (∀ i, (S i).toLineBundleClass.IsSemiample) ∧
        IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor) := rfl

/-- Characterization of `IsRSemiample` via a nonnegative combination of semiample Cartier
divisors. -/
@[grind =] theorem isRSemiample_iff : IsRSemiample D ↔
    ∃ (n : ℕ) (c : Fin n → ℝ) (S : Fin n → Scheme.CartierDivisor X),
      (∀ i, 0 ≤ c i) ∧ (∀ i, (S i).toLineBundleClass.IsSemiample) ∧
        IsRLinearEquiv D (∑ i, c i • WeilDivisor.toRealWeilDivisor (S i).toWeilDivisor) := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor is **$\mathbb{R}$-nef** if it is $\mathbb{R}$-Cartier and
$D + A$ is $\mathbb{R}$-ample for every $\mathbb{R}$-ample divisor $A$. -/
def IsRNef (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRAmple (D + A)

/-- Definitional unfolding of `IsRNef`. -/
theorem isRNef_def (D : SchemeRealWeilDivisor X) : IsRNef D =
    (IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRAmple (D + A)) := rfl

/-- Characterization of `IsRNef` via $\mathbb{R}$-Cartierness and ampleness of all translates
$D + A$ by $\mathbb{R}$-ample divisors $A$. -/
@[grind =] theorem isRNef_iff : IsRNef D ↔
    IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRAmple (D + A) := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor is **big** if it is $\mathbb{R}$-linearly equivalent to the sum
of an $\mathbb{R}$-ample divisor and an effective $\mathbb{R}$-Weil divisor. -/
def IsBigWeilDivisor (D : SchemeRealWeilDivisor X) : Prop :=
  ∃ A E : SchemeRealWeilDivisor X, IsRAmple A ∧ 0 ≤ E ∧ IsRLinearEquiv D (A + E)

/-- Definitional unfolding of `IsBigWeilDivisor`. -/
theorem isBigWeilDivisor_def (D : SchemeRealWeilDivisor X) : IsBigWeilDivisor D =
    ∃ A E : SchemeRealWeilDivisor X, IsRAmple A ∧ 0 ≤ E ∧ IsRLinearEquiv D (A + E) := rfl

/-- Characterization of `IsBigWeilDivisor` as $\mathbb{R}$-ample plus effective up to
$\mathbb{R}$-linear equivalence. -/
@[grind =] theorem isBigWeilDivisor_iff : IsBigWeilDivisor D ↔
    ∃ A E : SchemeRealWeilDivisor X, IsRAmple A ∧ 0 ≤ E ∧ IsRLinearEquiv D (A + E) := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor is **$\mathbb{R}$-big** if it is $\mathbb{R}$-Cartier and big. -/
def IsRBig (D : SchemeRealWeilDivisor X) : Prop := IsRCartier D ∧ IsBigWeilDivisor D

/-- Definitional unfolding of `IsRBig`. -/
theorem isRBig_def (D : SchemeRealWeilDivisor X) :
    IsRBig D = (IsRCartier D ∧ IsBigWeilDivisor D) := rfl

/-- Characterization of `IsRBig` as $\mathbb{R}$-Cartier and big. -/
@[grind =] theorem isRBig_iff : IsRBig D ↔ IsRCartier D ∧ IsBigWeilDivisor D := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor is **$\mathbb{R}$-pseudo-effective** if it is $\mathbb{R}$-Cartier
and $D + A$ is $\mathbb{R}$-big for every $\mathbb{R}$-ample divisor $A$. -/
def IsRPseudoEffective (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRBig (D + A)

/-- Definitional unfolding of `IsRPseudoEffective`. -/
theorem isRPseudoEffective_def (D : SchemeRealWeilDivisor X) : IsRPseudoEffective D =
    (IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRBig (D + A)) := rfl

/-- Characterization of `IsRPseudoEffective` via $\mathbb{R}$-Cartierness and $\mathbb{R}$-bigness
of all translates $D + A$ by $\mathbb{R}$-ample divisors $A$. -/
@[grind =] theorem isRPseudoEffective_iff : IsRPseudoEffective D ↔
    IsRCartier D ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → IsRBig (D + A) := Iff.rfl

/-- Every ample Cartier divisor defines an $\mathbb{R}$-ample $\mathbb{R}$-Weil divisor. -/
theorem isRAmple_of_isAmple {A : Scheme.CartierDivisor X} (hA : A.toLineBundleClass.IsAmple) :
    IsRAmple (WeilDivisor.toRealWeilDivisor A.toWeilDivisor) :=
  ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ A, fun _ ↦ zero_lt_one, fun _ ↦ hA, by simp⟩

/-- Every $\mathbb{R}$-ample divisor is $\mathbb{R}$-Cartier. -/
theorem IsRAmple.isRCartier (hD : IsRAmple D) : IsRCartier D :=
  let ⟨_, _, c, A, _, _, hl⟩ := hD
  hl.isRCartier_iff.mpr <| Submodule.sum_mem _ fun i _ ↦
    (isRCartier_toRealWeilDivisor_toWeilDivisor (A i)).smul (c i)

/-- Every $\mathbb{R}$-semiample divisor is $\mathbb{R}$-Cartier. -/
theorem IsRSemiample.isRCartier (hD : IsRSemiample D) : IsRCartier D :=
  let ⟨_, c, S, _, _, hl⟩ := hD
  hl.isRCartier_iff.mpr <| Submodule.sum_mem _ fun i _ ↦
    (isRCartier_toRealWeilDivisor_toWeilDivisor (S i)).smul (c i)

/-- $\mathbb{R}$-ampleness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isRAmple_iff (h : IsRLinearEquiv D₁ D₂) :
    IsRAmple D₁ ↔ IsRAmple D₂ :=
  ⟨fun ⟨n, hn, c, A, hc, hA, hl⟩ ↦ ⟨n, hn, c, A, hc, hA, h.symm.trans hl⟩,
   fun ⟨n, hn, c, A, hc, hA, hl⟩ ↦ ⟨n, hn, c, A, hc, hA, h.trans hl⟩⟩

/-- $\mathbb{R}$-semiampleness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isRSemiample_iff (h : IsRLinearEquiv D₁ D₂) :
    IsRSemiample D₁ ↔ IsRSemiample D₂ :=
  ⟨fun ⟨n, c, S, hc, hS, hl⟩ ↦ ⟨n, c, S, hc, hS, h.symm.trans hl⟩,
   fun ⟨n, c, S, hc, hS, hl⟩ ↦ ⟨n, c, S, hc, hS, h.trans hl⟩⟩

/-- Bigness of $\mathbb{R}$-Weil divisors is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isBigWeilDivisor_iff (h : IsRLinearEquiv D₁ D₂) :
    IsBigWeilDivisor D₁ ↔ IsBigWeilDivisor D₂ :=
  ⟨fun ⟨A, E, hA, hE, hl⟩ ↦ ⟨A, E, hA, hE, h.symm.trans hl⟩,
   fun ⟨A, E, hA, hE, hl⟩ ↦ ⟨A, E, hA, hE, h.trans hl⟩⟩

/-- $\mathbb{R}$-bigness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isRBig_iff (h : IsRLinearEquiv D₁ D₂) : IsRBig D₁ ↔ IsRBig D₂ :=
  and_congr h.isRCartier_iff h.isBigWeilDivisor_iff

/-- $\mathbb{R}$-nefness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isRNef_iff (h : IsRLinearEquiv D₁ D₂) : IsRNef D₁ ↔ IsRNef D₂ :=
  and_congr h.isRCartier_iff <| forall_congr' fun A ↦ imp_congr_right fun _ ↦
    (h.add (.refl A)).isRAmple_iff

/-- $\mathbb{R}$-pseudo-effectiveness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isRPseudoEffective_iff (h : IsRLinearEquiv D₁ D₂) :
    IsRPseudoEffective D₁ ↔ IsRPseudoEffective D₂ :=
  and_congr h.isRCartier_iff <| forall_congr' fun A ↦ imp_congr_right fun _ ↦
    (h.add (.refl A)).isRBig_iff

private lemma addCases_forall {α : Type*} (P : α → Prop) {m n : ℕ} {f : Fin m → α}
    {g : Fin n → α} (hf : ∀ i, P (f i)) (hg : ∀ j, P (g j)) :
    ∀ i, P (Fin.addCases f g i) :=
  fun i ↦ i.addCases (fun j ↦ by rw [Fin.addCases_left]; exact hf j)
    (fun j ↦ by rw [Fin.addCases_right]; exact hg j)

/-- The sum of two $\mathbb{R}$-ample divisors is $\mathbb{R}$-ample. -/
theorem IsRAmple.add (h₁ : IsRAmple D₁) (h₂ : IsRAmple D₂) : IsRAmple (D₁ + D₂) := by
  obtain ⟨n₁, hn₁, c₁, A₁, hc₁, hA₁, hl₁⟩ := h₁
  obtain ⟨n₂, _, c₂, A₂, hc₂, hA₂, hl₂⟩ := h₂
  refine ⟨n₁ + n₂, Nat.add_pos_left hn₁ n₂, Fin.addCases c₁ c₂, Fin.addCases A₁ A₂,
    addCases_forall (0 < ·) hc₁ hc₂,
    addCases_forall (fun C : Scheme.CartierDivisor X ↦ C.toLineBundleClass.IsAmple) hA₁ hA₂, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]; exact hl₁.add hl₂

/-- A positive real scalar multiple of an $\mathbb{R}$-ample divisor is $\mathbb{R}$-ample. -/
theorem IsRAmple.smul (hD : IsRAmple D) {r : ℝ} (hr : 0 < r) : IsRAmple (r • D) := by
  obtain ⟨n, hn, c, A, hc, hA, hl⟩ := hD
  refine ⟨n, hn, fun i ↦ r * c i, A, fun i ↦ mul_pos hr (hc i), hA, ?_⟩
  simpa [Finset.smul_sum, mul_smul] using hl.smul r

private lemma cone_add_closure {P : SchemeRealWeilDivisor X → Prop}
    (hadd : ∀ {E₁ E₂}, P E₁ → P E₂ → P (E₁ + E₂))
    (h₁ : ∀ A, IsRAmple A → P (D₁ + A)) (h₂ : ∀ A, IsRAmple A → P (D₂ + A))
    {A : SchemeRealWeilDivisor X} (hA : IsRAmple A) : P (D₁ + D₂ + A) := by
  have h2 : (0 : ℝ) < 2⁻¹ := by positivity
  have hs := hadd (h₁ _ (hA.smul h2)) (h₂ _ (hA.smul h2))
  rwa [show D₁ + (2 : ℝ)⁻¹ • A + (D₂ + (2 : ℝ)⁻¹ • A) = D₁ + D₂ + A by
    rw [add_add_add_comm, ← add_smul]; norm_num] at hs

private lemma cone_smul_closure {P : SchemeRealWeilDivisor X → Prop}
    (hsmul : ∀ {E}, P E → ∀ {r : ℝ}, 0 < r → P (r • E))
    (hD : ∀ A, IsRAmple A → P (D + A)) {r : ℝ} (hpos : 0 < r)
    {A : SchemeRealWeilDivisor X} (hA : IsRAmple A) : P (r • D + A) := by
  have hs := hsmul (hD (r⁻¹ • A) (hA.smul (inv_pos.mpr hpos))) hpos
  rwa [smul_add, smul_inv_smul₀ hpos.ne'] at hs

/-- The sum of two $\mathbb{R}$-semiample divisors is $\mathbb{R}$-semiample. -/
theorem IsRSemiample.add (h₁ : IsRSemiample D₁) (h₂ : IsRSemiample D₂) :
    IsRSemiample (D₁ + D₂) := by
  obtain ⟨n₁, c₁, S₁, hc₁, hS₁, hl₁⟩ := h₁; obtain ⟨n₂, c₂, S₂, hc₂, hS₂, hl₂⟩ := h₂
  refine ⟨n₁ + n₂, Fin.addCases c₁ c₂, Fin.addCases S₁ S₂, addCases_forall (0 ≤ ·) hc₁ hc₂,
    addCases_forall (fun C : Scheme.CartierDivisor X ↦ C.toLineBundleClass.IsSemiample)
      hS₁ hS₂, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]; exact hl₁.add hl₂

/-- A nonnegative real scalar multiple of an $\mathbb{R}$-semiample divisor is
$\mathbb{R}$-semiample. -/
theorem IsRSemiample.smul (hD : IsRSemiample D) {r : ℝ} (hr : 0 ≤ r) : IsRSemiample (r • D) := by
  obtain ⟨n, c, S, hc, hS, hl⟩ := hD
  refine ⟨n, fun i ↦ r * c i, S, fun i ↦ mul_nonneg hr (hc i), hS, ?_⟩
  simpa [Finset.smul_sum, mul_smul] using hl.smul r

/-- The zero $\mathbb{R}$-Weil divisor is $\mathbb{R}$-semiample. -/
theorem isRSemiample_zero : IsRSemiample (0 : SchemeRealWeilDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The zero $\mathbb{R}$-Weil divisor is $\mathbb{R}$-nef. -/
theorem isRNef_zero : IsRNef (0 : SchemeRealWeilDivisor X) :=
  ⟨isRCartier_zero, fun _ hA ↦ by simpa using hA⟩

/-- The sum of two $\mathbb{R}$-nef divisors is $\mathbb{R}$-nef. -/
theorem IsRNef.add (h₁ : IsRNef D₁) (h₂ : IsRNef D₂) : IsRNef (D₁ + D₂) :=
  ⟨h₁.1.add h₂.1, fun _ hA ↦ cone_add_closure IsRAmple.add h₁.2 h₂.2 hA⟩

/-- A nonnegative real scalar multiple of an $\mathbb{R}$-nef divisor is $\mathbb{R}$-nef. -/
theorem IsRNef.smul (hD : IsRNef D) {r : ℝ} (hr : 0 ≤ r) : IsRNef (r • D) :=
  hr.eq_or_lt.elim (fun h ↦ h ▸ by rw [zero_smul]; exact isRNef_zero)
    fun hpos ↦ ⟨hD.1.smul r, fun _ hA ↦ cone_smul_closure IsRAmple.smul hD.2 hpos hA⟩

/-- The sum of two big $\mathbb{R}$-Weil divisors is big. -/
theorem IsBigWeilDivisor.add (h₁ : IsBigWeilDivisor D₁) (h₂ : IsBigWeilDivisor D₂) :
    IsBigWeilDivisor (D₁ + D₂) :=
  let ⟨A₁, E₁, hA₁, hE₁, hl₁⟩ := h₁; let ⟨A₂, E₂, hA₂, hE₂, hl₂⟩ := h₂
  ⟨A₁ + A₂, E₁ + E₂, hA₁.add hA₂, add_nonneg hE₁ hE₂,
    by rw [add_add_add_comm]; exact hl₁.add hl₂⟩

/-- A positive real scalar multiple of a big $\mathbb{R}$-Weil divisor is big. -/
theorem IsBigWeilDivisor.smul (hD : IsBigWeilDivisor D) {r : ℝ} (hr : 0 < r) :
    IsBigWeilDivisor (r • D) :=
  let ⟨A, E, hA, hE, hl⟩ := hD
  ⟨r • A, r • E, hA.smul hr, smul_nonneg hr.le hE, by rw [← smul_add]; exact hl.smul r⟩

/-- The sum of two $\mathbb{R}$-big divisors is $\mathbb{R}$-big. -/
theorem IsRBig.add (h₁ : IsRBig D₁) (h₂ : IsRBig D₂) : IsRBig (D₁ + D₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- A positive real scalar multiple of an $\mathbb{R}$-big divisor is $\mathbb{R}$-big. -/
theorem IsRBig.smul (hD : IsRBig D) {r : ℝ} (hr : 0 < r) : IsRBig (r • D) :=
  ⟨hD.1.smul r, hD.2.smul hr⟩

/-- The sum of two $\mathbb{R}$-pseudo-effective divisors is $\mathbb{R}$-pseudo-effective. -/
theorem IsRPseudoEffective.add (h₁ : IsRPseudoEffective D₁) (h₂ : IsRPseudoEffective D₂) :
    IsRPseudoEffective (D₁ + D₂) :=
  ⟨h₁.1.add h₂.1, fun _ hA ↦ cone_add_closure IsRBig.add h₁.2 h₂.2 hA⟩

/-- Every effective $\mathbb{R}$-Cartier divisor is $\mathbb{R}$-pseudo-effective. -/
theorem IsRCartier.isRPseudoEffective_of_nonneg (hRC : IsRCartier D) (hD : 0 ≤ D) :
    IsRPseudoEffective D :=
  ⟨hRC, fun A hA ↦ ⟨hRC.add hA.isRCartier, A, D, hA, hD, by rw [add_comm]; exact .refl _⟩⟩

/-- A nonnegative real scalar multiple of an $\mathbb{R}$-pseudo-effective divisor is
$\mathbb{R}$-pseudo-effective. -/
theorem IsRPseudoEffective.smul (hD : IsRPseudoEffective D) {r : ℝ} (hr : 0 ≤ r) :
    IsRPseudoEffective (r • D) :=
  hr.eq_or_lt.elim
    (fun h ↦ h ▸ by rw [zero_smul]; exact isRCartier_zero.isRPseudoEffective_of_nonneg le_rfl)
    fun hpos ↦ ⟨hD.1.smul r, fun _ hA ↦ cone_smul_closure IsRBig.smul hD.2 hpos hA⟩

/-- Every $\mathbb{R}$-ample divisor is $\mathbb{R}$-semiample. -/
theorem IsRAmple.isRSemiample (hD : IsRAmple D) : IsRSemiample D :=
  let ⟨n, _, c, A, hc, hA, hl⟩ := hD
  ⟨n, c, A, fun i ↦ (hc i).le, fun i ↦ (hA i).isSemiample, hl⟩

/-- Every $\mathbb{R}$-ample divisor is $\mathbb{R}$-nef. -/
theorem IsRAmple.isRNef (hD : IsRAmple D) : IsRNef D := ⟨hD.isRCartier, fun _ hA ↦ hD.add hA⟩

/-- Every $\mathbb{R}$-ample divisor is $\mathbb{R}$-big. -/
theorem IsRAmple.isRBig (hD : IsRAmple D) : IsRBig D :=
  ⟨hD.isRCartier, D, 0, hD, le_rfl, by simp⟩

/-- Every $\mathbb{R}$-big divisor is a big $\mathbb{R}$-Weil divisor. -/
theorem IsRBig.isBigWeilDivisor (hD : IsRBig D) : IsBigWeilDivisor D := hD.2

/-- Every $\mathbb{R}$-nef divisor is $\mathbb{R}$-pseudo-effective. -/
theorem IsRNef.isRPseudoEffective (hD : IsRNef D) : IsRPseudoEffective D :=
  ⟨hD.1, fun _ hA ↦ (hD.2 _ hA).isRBig⟩

/-- Every $\mathbb{R}$-big divisor is $\mathbb{R}$-pseudo-effective. -/
theorem IsRBig.isRPseudoEffective (hD : IsRBig D) : IsRPseudoEffective D :=
  ⟨hD.1, fun _ hA ↦ hD.add hA.isRBig⟩
end Positivity
end SchemeRealWeilDivisor

namespace Scheme
open SchemeRatWeilDivisor (IsQCartier isQCartier_toRatWeilDivisor_toWeilDivisor)
open SchemeRealWeilDivisor (IsRCartier isRCartier_zero)
variable (X : Scheme.{u}) [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]

/-- A normal Noetherian integral scheme is **$\mathbb{Q}$-factorial** if every Weil divisor is
$\mathbb{Q}$-Cartier. -/
def IsQFactorial : Prop := ∀ D : SchemeWeilDivisor X, IsQCartier (WeilDivisor.toRatWeilDivisor D)

omit [IsNormalScheme X] in
/-- Definitional unfolding of `Scheme.IsQFactorial`. -/
theorem isQFactorial_def :
    IsQFactorial X = ∀ D : SchemeWeilDivisor X, IsQCartier (WeilDivisor.toRatWeilDivisor D) := rfl

omit [IsNormalScheme X] in
/-- Characterization of `Scheme.IsQFactorial` via every Weil divisor being $\mathbb{Q}$-Cartier. -/
@[grind =] theorem isQFactorial_iff :
    IsQFactorial X ↔ ∀ D : SchemeWeilDivisor X, IsQCartier (WeilDivisor.toRatWeilDivisor D) :=
  Iff.rfl

variable {X}

omit [IsNormalScheme X] in
/-- On a $\mathbb{Q}$-factorial scheme, every $\mathbb{R}$-Weil divisor is $\mathbb{R}$-Cartier. -/
theorem IsQFactorial.isRCartier (hX : IsQFactorial X) (D : SchemeRealWeilDivisor X) :
    IsRCartier D := by
  induction D using Finsupp.induction_linear with
  | zero => exact isRCartier_zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | single x r =>
    have h1 := (hX (Finsupp.single x (1 : ℤ))).toReal_isRCartier
    rw [WeilDivisor.toRatWeilDivisor_single, RatWeilDivisor.toRealWeilDivisor_single,
      Int.cast_one, Rat.cast_one] at h1
    simpa [Finsupp.smul_single] using h1.smul r

/-- Every locally factorial normal Noetherian integral scheme is $\mathbb{Q}$-factorial. -/
theorem IsQFactorial.of_locallyFactorial
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] : IsQFactorial X := fun D ↦ by
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial D
  rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP]
  exact isQCartier_toRatWeilDivisor_toWeilDivisor _
end Scheme

end
end TauCeti.AlgebraicGeometry
