module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.BCHM.ProjectiveLine
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-!
# Open Restriction, Relative Positivity, and Scheme-Theoretic Mori Fiber Spaces

Under standard Lean axioms, scheme-theoretic infrastructure for relative divisor positivity over
an arbitrary base
morphism $\pi : X \to S$ and for Mori fiber spaces in the Minimal Model Program:
- Open restriction of Cartier and $\mathbb{R}$-Weil divisors (`Scheme.CartierDivisor.restrict`,
  `SchemeRealWeilDivisor.restrict`), compatibility with `pullbackRCartier`, and positivity on `⊤`.
- Canonical affine-base-local relative positivity (`IsRelAmple`, `IsRelBasePointFree`,
  `IsRelSemiample`, `IsRelRAmple`, `IsRelRSemiample`, `IsRelRBig`, `IsRelRNef`,
  `IsRelRPseudoEffective`, `IsRelRNumericallyTrivial`), exact equivalence over $\mathrm{Spec}\,k$,
  and cone hierarchy / convex-cone closure laws.
- Canonical scheme-theoretic Mori fiber space predicate `SchemeWeilDivisor.IsMoriFiberSpace` with
  witnesses under standard Lean axioms on $\mathbb{P}^1_k \to \mathrm{Spec}\,k$ and
  $\mathrm{id}_{\mathrm{Spec}\,k}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.restrict`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.restrict`: open restrictions of Cartier and
  $\mathbb{R}$-Weil divisors.
- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsRelAmple`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsRelBasePointFree`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsRelSemiample`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRSemiample`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRBig`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRNef`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRPseudoEffective`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRelRNumericallyTrivial`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsMoriFiberSpace`,
  `TauCeti.AlgebraicGeometry.isMoriFiberSpace_projectiveLine`,
  `TauCeti.AlgebraicGeometry.not_isMoriFiberSpace_id_spec`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u
noncomputable section

/-! ### Part 1: Open Restriction of Cartier and Real Weil Divisors -/

section OpenImmersionHelpers

private lemma isDominant_openImmersion {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (j : Y ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)

private def openCodimOneMap {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    CodimensionOnePoint Y → CodimensionOnePoint X :=
  fun y ↦ ⟨j y.1, (coheight_eq_of_isOpenImmersion j).trans y.2⟩

private lemma openCodimOneMap_injective {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    Function.Injective (openCodimOneMap j) := fun _ _ h ↦
  Subtype.ext (j.isOpenEmbedding.injective (congrArg (Subtype.val : CodimensionOnePoint X → X) h))

private def comapOpenImmersion {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (D : SchemeRealWeilDivisor X) : SchemeRealWeilDivisor Y :=
  Finsupp.comapDomain (openCodimOneMap j) D (openCodimOneMap_injective j).injOn

private lemma comapOpenImmersion_congr {Y X : Scheme.{u}} {j₁ j₂ : Y ⟶ X} [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (h : j₁ = j₂) (D : SchemeRealWeilDivisor X) :
    comapOpenImmersion j₁ D = comapOpenImmersion j₂ D := by subst h; rfl

private lemma comapOpenImmersion_zero {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    comapOpenImmersion j (0 : SchemeRealWeilDivisor X) = 0 := by ext y; rfl

private lemma comapOpenImmersion_add {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (D₁ D₂ : SchemeRealWeilDivisor X) :
    comapOpenImmersion j (D₁ + D₂) = comapOpenImmersion j D₁ + comapOpenImmersion j D₂ := by
  ext y; rfl

private lemma comapOpenImmersion_smul {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (r : ℝ) (D : SchemeRealWeilDivisor X) :
    comapOpenImmersion j (r • D) = r • comapOpenImmersion j D := by ext y; rfl

private lemma comapOpenImmersion_comp {Z Y X : Scheme.{u}} (j₁ : Z ⟶ Y) (j₂ : Y ⟶ X)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] (D : SchemeRealWeilDivisor X) :
    comapOpenImmersion (j₁ ≫ j₂) D = comapOpenImmersion j₁ (comapOpenImmersion j₂ D) := by
  ext z; rfl

private lemma comapOpenImmersion_sum {ι : Type*} {Y X : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (s : Finset ι) (f : ι → SchemeRealWeilDivisor X) :
    comapOpenImmersion j (∑ i ∈ s, f i) = ∑ i ∈ s, comapOpenImmersion j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comapOpenImmersion_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, comapOpenImmersion_add, ih]

private lemma comapOpenImmersion_iso_add_cancel {Y X : Scheme.{u}} (e : Y ≅ X)
    (D : SchemeRealWeilDivisor X) (A : SchemeRealWeilDivisor Y) :
    comapOpenImmersion e.hom (D + comapOpenImmersion e.inv A) = comapOpenImmersion e.hom D + A := by
  rw [comapOpenImmersion_add, ← comapOpenImmersion_comp, comapOpenImmersion_congr e.hom_inv_id]
  ext y; rfl

private lemma cartierPullback_congr {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    {f₁ f₂ : Y ⟶ X} [IsDominant f₁] [IsDominant f₂] (h : f₁ = f₂) (C : Scheme.CartierDivisor X) :
    Scheme.CartierDivisor.pullback f₁ C = Scheme.CartierDivisor.pullback f₂ C := by subst h; rfl

section IntegralNoetherianOpenImmersion
variable {Y X : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsIntegral X] [IsNoetherian X]

private lemma toWeilDivisor_pullback_openImmersion (j : Y ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (C : Scheme.CartierDivisor X) (y : CodimensionOnePoint Y) :
    (Scheme.CartierDivisor.pullback j C).toWeilDivisor y =
      C.toWeilDivisor (openCodimOneMap j y) := by
  obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (j y.1)
  obtain ⟨U, hyU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
  obtain ⟨W, hyW, hW⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback j)
  have : Nonempty U := ⟨⟨j y.1, hyU⟩⟩; have : Nonempty W := ⟨⟨y.1, hyW⟩⟩
  change WeilDivisor.coeff _ y = WeilDivisor.coeff _ (openCodimOneMap j y)
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyW _ hW,
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ (openCodimOneMap j y) hyU _ hU]
  exact Scheme.ord_functionFieldMap j (g : X.functionField) y.1

private lemma comapOpenImmersion_toRealWeilDivisor_cartier (j : Y ⟶ X) [IsOpenImmersion j]
    [IsDominant j] (C : Scheme.CartierDivisor X) :
    comapOpenImmersion j (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) =
      WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback j C).toWeilDivisor := by
  ext y; change (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) (openCodimOneMap j y) = _
  rw [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.toRealWeilDivisor_apply,
    toWeilDivisor_pullback_openImmersion j C y]

private lemma comapOpenImmersion_principalSpan (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D ∈ SchemeRealWeilDivisor.principalSpan (X := X)) :
    comapOpenImmersion j D ∈ SchemeRealWeilDivisor.principalSpan (X := Y) := by
  have : IsDominant j := isDominant_openImmersion j
  refine Submodule.span_induction
    (p := fun z _ ↦ comapOpenImmersion j z ∈ SchemeRealWeilDivisor.principalSpan (X := Y))
    ?_ (by rw [comapOpenImmersion_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [comapOpenImmersion_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [comapOpenImmersion_smul]; exact Submodule.smul_mem _ r hx) hD
  rintro _ ⟨g, rfl⟩
  have hpr : comapOpenImmersion j
      (WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g)) =
      WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
        (Additive.ofMul (Units.map j.functionFieldMap.hom.toMonoidHom (Additive.toMul g)))) := by
    ext y; change (WeilDivisor.toRealWeilDivisor _) (openCodimOneMap j y) = _
    simp only [WeilDivisor.toRealWeilDivisor_apply, Int.cast_inj]
    change WeilDivisor.coeff _ _ = WeilDivisor.coeff _ _
    simp only [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, toMul_ofMul, Units.coe_map]
    exact (Scheme.ord_functionFieldMap j
      ((Additive.toMul g : X.functionFieldˣ) : X.functionField) y.1).symm
  rw [hpr]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma comapOpenImmersion_isRLinearEquiv (j : Y ⟶ X) [IsOpenImmersion j]
    {D₁ D₂ : SchemeRealWeilDivisor X} (h : D₁.IsRLinearEquiv D₂) :
    (comapOpenImmersion j D₁).IsRLinearEquiv (comapOpenImmersion j D₂) := by
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff,
    show comapOpenImmersion j D₁ - comapOpenImmersion j D₂ =
      comapOpenImmersion j (D₁ - D₂) by ext y; rfl]
  exact comapOpenImmersion_principalSpan j h

private lemma comapOpenImmersion_toSchemeRealWeilDivisor (j : Y ⟶ X) [IsOpenImmersion j]
    [IsDominant j] (C : Scheme.RealCartierDivisor X) :
    comapOpenImmersion j (Scheme.RealCartierDivisor.toSchemeRealWeilDivisor C) =
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor
        (Scheme.RealCartierDivisor.pullback j C) := by
  induction C using TensorProduct.inductionOn with
  | tmul r A =>
    rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, comapOpenImmersion_smul,
      comapOpenImmersion_toRealWeilDivisor_cartier j A, Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul]
  | add _ _ h₁ h₂ => rw [map_add, comapOpenImmersion_add, h₁, h₂, map_add, map_add]

private lemma comapOpenImmersion_isRCartier (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRCartier) : (comapOpenImmersion j D).IsRCartier := by
  have : IsDominant j := isDominant_openImmersion j
  obtain ⟨C, rfl⟩ := hD
  exact ⟨Scheme.RealCartierDivisor.pullback j C,
    (comapOpenImmersion_toSchemeRealWeilDivisor j C).symm⟩

private lemma comapOpenImmersion_isRAmple (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRAmple) : (comapOpenImmersion j D).IsRAmple := by
  have : IsDominant j := isDominant_openImmersion j
  obtain ⟨n, hn, c, A, hc, hA, hlin⟩ := hD
  refine ⟨n, hn, c, fun i ↦ Scheme.CartierDivisor.pullback j (A i), hc, fun i ↦ by
    dsimp only; rw [← Scheme.CartierDivisor.toLineBundleClass_pullback]
    exact (hA i).pullback_of_isOpenImmersion j, ?_⟩
  have hlin' := comapOpenImmersion_isRLinearEquiv j hlin
  rw [comapOpenImmersion_sum] at hlin'
  convert hlin' using 2 with i
  rw [comapOpenImmersion_smul, comapOpenImmersion_toRealWeilDivisor_cartier j (A i)]

private lemma comapOpenImmersion_isRSemiample (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRSemiample) :
    (comapOpenImmersion j D).IsRSemiample := by
  have : IsDominant j := isDominant_openImmersion j
  obtain ⟨n, c, S, hc, hS, hlin⟩ := hD
  refine ⟨n, c, fun i ↦ Scheme.CartierDivisor.pullback j (S i), hc, fun i ↦ by
    dsimp only; rw [← Scheme.CartierDivisor.toLineBundleClass_pullback]; exact (hS i).pullback j,
    ?_⟩
  have hlin' := comapOpenImmersion_isRLinearEquiv j hlin
  rw [comapOpenImmersion_sum] at hlin'
  convert hlin' using 2 with i
  rw [comapOpenImmersion_smul, comapOpenImmersion_toRealWeilDivisor_cartier j (S i)]

private lemma comapOpenImmersion_isRBig (j : Y ⟶ X) [IsOpenImmersion j]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRBig) : (comapOpenImmersion j D).IsRBig := by
  obtain ⟨hRC, A, E, hA, hE, hlin⟩ := hD
  refine ⟨comapOpenImmersion_isRCartier j hRC, comapOpenImmersion j A, comapOpenImmersion j E,
    comapOpenImmersion_isRAmple j hA, fun y ↦ hE (openCodimOneMap j y), ?_⟩
  rw [← comapOpenImmersion_add]; exact comapOpenImmersion_isRLinearEquiv j hlin

private lemma comapOpenImmersion_isRNef_of_iso (e : Y ≅ X) {D : SchemeRealWeilDivisor X}
    (hD : D.IsRNef) : (comapOpenImmersion e.hom D).IsRNef :=
  ⟨comapOpenImmersion_isRCartier e.hom hD.1, fun A hA ↦ comapOpenImmersion_iso_add_cancel e D A ▸
    comapOpenImmersion_isRAmple e.hom (hD.2 _ (comapOpenImmersion_isRAmple e.inv hA))⟩

private lemma comapOpenImmersion_isRPseudoEffective_of_iso (e : Y ≅ X)
    {D : SchemeRealWeilDivisor X} (hD : D.IsRPseudoEffective) :
    (comapOpenImmersion e.hom D).IsRPseudoEffective :=
  ⟨comapOpenImmersion_isRCartier e.hom hD.1, fun A hA ↦ comapOpenImmersion_iso_add_cancel e D A ▸
    comapOpenImmersion_isRBig e.hom (hD.2 _ (comapOpenImmersion_isRAmple e.inv hA))⟩

end IntegralNoetherianOpenImmersion
end OpenImmersionHelpers

namespace Scheme.CartierDivisor

section OpenRestriction
variable {X : Scheme.{u}} [IsIntegral X]

/-- Restriction of a Cartier divisor $C$ on an integral scheme $X$ to a nonempty open subscheme
$V \subseteq X$, defined as dominant pullback along $V \hookrightarrow X$. -/
def restrict (V : X.Opens) [Nonempty V] (C : CartierDivisor X) : CartierDivisor V.toScheme :=
  CartierDivisor.pullback V.ι C

/-- Definitional unfolding of `Scheme.CartierDivisor.restrict`. -/
theorem restrict_def (V : X.Opens) [Nonempty V] (C : CartierDivisor X) :
    C.restrict V = CartierDivisor.pullback V.ι C := rfl

/-- Restricting the zero Cartier divisor yields zero. -/
@[simp, grind =] theorem restrict_zero (V : X.Opens) [Nonempty V] :
    (0 : CartierDivisor X).restrict V = 0 := map_zero _

/-- Open restriction of Cartier divisors is additive. -/
@[simp, grind =] theorem restrict_add (V : X.Opens) [Nonempty V] (C₁ C₂ : CartierDivisor X) :
    (C₁ + C₂).restrict V = C₁.restrict V + C₂.restrict V := map_add _ C₁ C₂

/-- Open restriction of Cartier divisors commutes with negation. -/
@[simp, grind =] theorem restrict_neg (V : X.Opens) [Nonempty V] (C : CartierDivisor X) :
    (-C).restrict V = -C.restrict V := map_neg _ C

/-- Open restriction of Cartier divisors commutes with subtraction. -/
@[simp, grind =] theorem restrict_sub (V : X.Opens) [Nonempty V] (C₁ C₂ : CartierDivisor X) :
    (C₁ - C₂).restrict V = C₁.restrict V - C₂.restrict V := map_sub _ C₁ C₂

/-- Open restriction of Cartier divisors commutes with natural-number scalar multiplication. -/
@[simp, grind =] theorem restrict_nsmul (V : X.Opens) [Nonempty V] (n : ℕ) (C : CartierDivisor X) :
    (n • C).restrict V = n • C.restrict V := map_nsmul _ n C

/-- Open restriction of Cartier divisors commutes with integer scalar multiplication. -/
@[simp, grind =] theorem restrict_zsmul (V : X.Opens) [Nonempty V] (n : ℤ) (C : CartierDivisor X) :
    (n • C).restrict V = n • C.restrict V := map_zsmul _ n C

/-- The line-bundle class of a restricted Cartier divisor equals the pullback of its class. -/
@[simp, grind =] theorem toLineBundleClass_restrict (V : X.Opens) [Nonempty V]
    (C : CartierDivisor X) :
    (C.restrict V).toLineBundleClass = LineBundleClass.pullback V.ι C.toLineBundleClass :=
  (toLineBundleClass_pullback V.ι C).symm

/-- Restricting a Cartier divisor to a smaller nonempty open subscheme factors through
`X.homOfLE`. -/
theorem pullback_homOfLE_restrict {V₁ V₂ : X.Opens} [Nonempty V₁] [Nonempty V₂] (h : V₁ ≤ V₂)
    [IsDominant (X.homOfLE h)] (C : CartierDivisor X) :
    CartierDivisor.pullback (X.homOfLE h) (C.restrict V₂) = C.restrict V₁ := by
  change ((CartierDivisor.pullback (X.homOfLE h)).comp (CartierDivisor.pullback V₂.ι)) C = _
  rw [← pullback_comp]; exact cartierPullback_congr (X.homOfLE_ι h) C

/-- Passing from Cartier to Weil divisors commutes with open restriction. -/
theorem toWeilDivisor_restrict [IsNoetherian X] (V : X.Opens) [Nonempty V] (C : CartierDivisor X) :
    (C.restrict V).toWeilDivisor = SchemeWeilDivisor.restrictOpen V C.toWeilDivisor := by
  ext y; rw [SchemeWeilDivisor.coeff_restrictOpen]
  exact toWeilDivisor_pullback_openImmersion V.ι C y

end OpenRestriction
end Scheme.CartierDivisor

namespace SchemeRealWeilDivisor

section OpenRestriction
variable {X : Scheme.{u}}

/-- Restriction of an $\mathbb{R}$-Weil divisor $D$ on $X$ to an open subscheme $V \subseteq X$,
computed via `Finsupp.comapDomain` along $V^{(1)} \hookrightarrow X^{(1)}$. -/
def restrict (V : X.Opens) (D : SchemeRealWeilDivisor X) : SchemeRealWeilDivisor V.toScheme :=
  Finsupp.comapDomain (SchemeWeilDivisor.openCodimensionOneInclusion V) D
    (SchemeWeilDivisor.openCodimensionOneInclusion_injective V).injOn

/-- Definitional unfolding of `SchemeRealWeilDivisor.restrict`. -/
theorem restrict_def (V : X.Opens) (D : SchemeRealWeilDivisor X) :
    D.restrict V = Finsupp.comapDomain (SchemeWeilDivisor.openCodimensionOneInclusion V) D
      (SchemeWeilDivisor.openCodimensionOneInclusion_injective V).injOn := rfl

/-- Evaluating a restricted $\mathbb{R}$-Weil divisor at a codimension-one point of $V$ agrees with
evaluating $D$ at its image in $X$. -/
@[simp, grind =] theorem restrict_apply (V : X.Opens) (D : SchemeRealWeilDivisor X)
    (y : CodimensionOnePoint V) :
    D.restrict V y = D ⟨V.ι y.1, (coheight_eq_of_isOpenImmersion V.ι).trans y.2⟩ := rfl

/-- Restricting the zero $\mathbb{R}$-Weil divisor yields zero. -/
@[simp, grind =] theorem restrict_zero (V : X.Opens) :
    (0 : SchemeRealWeilDivisor X).restrict V = 0 := by ext y; rfl

/-- Open restriction of $\mathbb{R}$-Weil divisors is additive. -/
@[simp, grind =] theorem restrict_add (V : X.Opens) (D₁ D₂ : SchemeRealWeilDivisor X) :
    (D₁ + D₂).restrict V = D₁.restrict V + D₂.restrict V := by ext y; rfl

/-- Open restriction of $\mathbb{R}$-Weil divisors commutes with negation. -/
@[simp, grind =] theorem restrict_neg (V : X.Opens) (D : SchemeRealWeilDivisor X) :
    (-D).restrict V = -D.restrict V := by ext y; rfl

/-- Open restriction of $\mathbb{R}$-Weil divisors commutes with subtraction. -/
@[simp, grind =] theorem restrict_sub (V : X.Opens) (D₁ D₂ : SchemeRealWeilDivisor X) :
    (D₁ - D₂).restrict V = D₁.restrict V - D₂.restrict V := by ext y; rfl

/-- Open restriction of $\mathbb{R}$-Weil divisors commutes with real scalar multiplication. -/
@[simp, grind =] theorem restrict_smul (V : X.Opens) (r : ℝ) (D : SchemeRealWeilDivisor X) :
    (r • D).restrict V = r • D.restrict V := by ext y; rfl

/-- Open restriction preserves effectivity of $\mathbb{R}$-Weil divisors. -/
theorem restrict_nonneg (V : X.Opens) {D : SchemeRealWeilDivisor X} (hD : 0 ≤ D) :
    0 ≤ D.restrict V := fun y ↦ hD (SchemeWeilDivisor.openCodimensionOneInclusion V y)

/-- Open restriction of $\mathbb{R}$-Weil divisors commutes with `WeilDivisor.toRealWeilDivisor`
and `SchemeWeilDivisor.restrictOpen`. -/
theorem restrict_toRealWeilDivisor (V : X.Opens) (W : SchemeWeilDivisor X) :
    restrict V (WeilDivisor.toRealWeilDivisor W) =
      WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.restrictOpen V W) := by
  ext y; rw [restrict_apply, WeilDivisor.toRealWeilDivisor_apply,
    WeilDivisor.toRealWeilDivisor_apply]
  exact congrArg (Int.cast : ℤ → ℝ) (SchemeWeilDivisor.coeff_restrictOpen V W y).symm

private lemma restrict_eq_comap_homOfLE {V₁ V₂ : X.Opens} (h : V₁ ≤ V₂)
    (D : SchemeRealWeilDivisor X) :
    D.restrict V₁ = comapOpenImmersion (X.homOfLE h) (D.restrict V₂) := by
  change comapOpenImmersion V₁.ι D = comapOpenImmersion (X.homOfLE h) (comapOpenImmersion V₂.ι D)
  rw [← comapOpenImmersion_comp, comapOpenImmersion_congr (X.homOfLE_ι h)]

private lemma comap_topIso_inv_restrict_top (D : SchemeRealWeilDivisor X) :
    comapOpenImmersion X.topIso.inv (D.restrict ⊤) = D := by
  change comapOpenImmersion X.topIso.inv (comapOpenImmersion X.topIso.hom D) = D
  rw [← comapOpenImmersion_comp, comapOpenImmersion_congr X.topIso.inv_hom_id]; ext y; rfl

section IntegralNoetherian
variable [IsIntegral X] [IsNoetherian X]

/-- Restricting an $\mathbb{R}$-Cartier divisor to a nonempty open is $\mathbb{R}$-Cartier. -/
theorem restrict_isRCartier (V : X.Opens) [Nonempty V] {D : SchemeRealWeilDivisor X}
    (hD : D.IsRCartier) : (D.restrict V).IsRCartier := comapOpenImmersion_isRCartier V.ι hD

/-- For an $\mathbb{R}$-Cartier divisor $D$, open restriction agrees with `pullbackRCartier`. -/
theorem restrict_eq_pullbackRCartier (V : X.Opens) [Nonempty V] {D : SchemeRealWeilDivisor X}
    (hD : D.IsRCartier) : D.restrict V = pullbackRCartier V.ι D hD := by
  rw [pullbackRCartier_def, ← comapOpenImmersion_toSchemeRealWeilDivisor V.ι hD.choose,
    hD.choose_spec]; rfl

/-- Open restriction preserves $\mathbb{R}$-linear equivalence of $\mathbb{R}$-Weil divisors. -/
theorem IsRLinearEquiv.restrict (V : X.Opens) [Nonempty V] {D₁ D₂ : SchemeRealWeilDivisor X}
    (h : D₁.IsRLinearEquiv D₂) : (D₁.restrict V).IsRLinearEquiv (D₂.restrict V) :=
  comapOpenImmersion_isRLinearEquiv V.ι h

/-- $\mathbb{R}$-ampleness is preserved under restriction to smaller nonempty open subschemes. -/
theorem IsRAmple.restrict_of_le {V₁ V₂ : X.Opens} [Nonempty V₁] [Nonempty V₂] (h : V₁ ≤ V₂)
    {D : SchemeRealWeilDivisor X} (hD : (D.restrict V₂).IsRAmple) : (D.restrict V₁).IsRAmple :=
  restrict_eq_comap_homOfLE h D ▸ comapOpenImmersion_isRAmple (X.homOfLE h) hD

/-- $\mathbb{R}$-semiampleness is preserved under restriction to smaller nonempty open subschemes.
-/
theorem IsRSemiample.restrict_of_le {V₁ V₂ : X.Opens} [Nonempty V₁] [Nonempty V₂] (h : V₁ ≤ V₂)
    {D : SchemeRealWeilDivisor X} (hD : (D.restrict V₂).IsRSemiample) :
    (D.restrict V₁).IsRSemiample :=
  restrict_eq_comap_homOfLE h D ▸ comapOpenImmersion_isRSemiample (X.homOfLE h) hD

/-- $\mathbb{R}$-bigness is preserved under restriction to smaller nonempty open subschemes. -/
theorem IsRBig.restrict_of_le {V₁ V₂ : X.Opens} [Nonempty V₁] [Nonempty V₂] (h : V₁ ≤ V₂)
    {D : SchemeRealWeilDivisor X} (hD : (D.restrict V₂).IsRBig) : (D.restrict V₁).IsRBig :=
  restrict_eq_comap_homOfLE h D ▸ comapOpenImmersion_isRBig (X.homOfLE h) hD

private lemma restrict_top_iff_of_iso
    (P : ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y], SchemeRealWeilDivisor Y → Prop)
    (hiso : ∀ {Y Z : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
      {E : SchemeRealWeilDivisor Z} (e : Y ≅ Z), P E → P (comapOpenImmersion e.hom E))
    (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    P (D.restrict ⊤) ↔ P D := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
  exact ⟨fun h ↦ comap_topIso_inv_restrict_top D ▸ hiso X.topIso.symm h, fun h ↦ hiso X.topIso h⟩

/-- Restricting to `⊤` preserves and reflects $\mathbb{R}$-ampleness. -/
theorem restrict_top_isRAmple_iff (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    (D.restrict ⊤).IsRAmple ↔ D.IsRAmple :=
  restrict_top_iff_of_iso (@IsRAmple) (fun e h ↦ comapOpenImmersion_isRAmple e.hom h) D

/-- Restricting to `⊤` preserves and reflects $\mathbb{R}$-semiampleness. -/
theorem restrict_top_isRSemiample_iff (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    (D.restrict ⊤).IsRSemiample ↔ D.IsRSemiample :=
  restrict_top_iff_of_iso (@IsRSemiample) (fun e h ↦ comapOpenImmersion_isRSemiample e.hom h) D

/-- Restricting to `⊤` preserves and reflects $\mathbb{R}$-bigness. -/
theorem restrict_top_isRBig_iff (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    (D.restrict ⊤).IsRBig ↔ D.IsRBig :=
  restrict_top_iff_of_iso (@IsRBig) (fun e h ↦ comapOpenImmersion_isRBig e.hom h) D

/-- Restricting to `⊤` preserves and reflects $\mathbb{R}$-nefness. -/
theorem restrict_top_isRNef_iff (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    (D.restrict ⊤).IsRNef ↔ D.IsRNef :=
  restrict_top_iff_of_iso (@IsRNef) (fun e h ↦ comapOpenImmersion_isRNef_of_iso e h) D

/-- Restricting to `⊤` preserves and reflects $\mathbb{R}$-pseudo-effectivity. -/
theorem restrict_top_isRPseudoEffective_iff (D : SchemeRealWeilDivisor X) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    (D.restrict ⊤).IsRPseudoEffective ↔ D.IsRPseudoEffective :=
  restrict_top_iff_of_iso (@IsRPseudoEffective)
    (fun e h ↦ comapOpenImmersion_isRPseudoEffective_of_iso e h) D

end IntegralNoetherian
end OpenRestriction
end SchemeRealWeilDivisor

/-! ### Part 2: Canonical Affine-Base-Local Relative Positivity -/

section AffineBaseHelpers

private lemma exists_isAffineOpen_le_inf {S : Scheme.{u}} {U₁ U₂ : S.Opens} {s : S}
    (h₁ : s ∈ U₁) (h₂ : s ∈ U₂) :
    ∃ W : S.Opens, s ∈ W ∧ IsAffineOpen W ∧ W ≤ U₁ ∧ W ≤ U₂ := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hsW, hWle⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (⟨h₁, h₂⟩ : s ∈ U₁ ⊓ U₂) (U₁ ⊓ U₂).isOpen
  exact ⟨W, hsW, hW, hWle.trans inf_le_left, hWle.trans inf_le_right⟩

private lemma exists_mem_isAffineOpen {S : Scheme.{u}} (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U := by
  obtain ⟨W, hsW, hW, -, -⟩ :=
    exists_isAffineOpen_le_inf (U₁ := ⊤) (U₂ := ⊤) (Opens.mem_top s) (Opens.mem_top s)
  exact ⟨W, hsW, hW⟩

private lemma spec_field_opens_eq_top {k : Type u} [Field k] {U : (Spec (.of k)).Opens}
    {s : Spec (.of k)} (hs : s ∈ U) : U = ⊤ :=
  top_unique fun x _ ↦ Subsingleton.elim s x ▸ hs

end AffineBaseHelpers

namespace Scheme.CartierDivisor

section RelativePositivity
variable {X S : Scheme.{u}} [IsIntegral X]

/-- Relative ampleness ($\pi$-ampleness) of a Cartier divisor over $\pi : X \to S$. -/
def IsRelAmple (π : X ⟶ S) (C : CartierDivisor X) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ [Nonempty (π ⁻¹ᵁ U)], ((CartierDivisor.pullback (π ⁻¹ᵁ U).ι C).toLineBundleClass).IsAmple

/-- Definitional unfolding of `Scheme.CartierDivisor.IsRelAmple`. -/
theorem isRelAmple_def (π : X ⟶ S) (C : CartierDivisor X) :
    C.IsRelAmple π = (∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)],
        ((CartierDivisor.pullback (π ⁻¹ᵁ U).ι C).toLineBundleClass).IsAmple) := rfl

/-- Characterization of relative ampleness of a Cartier divisor over $\pi : X \to S$. -/
@[grind =] theorem isRelAmple_iff {π : X ⟶ S} {C : CartierDivisor X} :
    C.IsRelAmple π ↔ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)],
        ((CartierDivisor.pullback (π ⁻¹ᵁ U).ι C).toLineBundleClass).IsAmple := Iff.rfl

/-- Relative base-point-freeness of a Cartier divisor over $\pi : X \to S$: surjectivity of the
adjunction counit $\pi^* \pi_* \mathcal{O}_X(C) \to \mathcal{O}_X(C)$. -/
def IsRelBasePointFree (π : X ⟶ S) (C : CartierDivisor X) : Prop :=
  Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app C.toInvertibleSheaf.obj)

/-- Definitional unfolding of `Scheme.CartierDivisor.IsRelBasePointFree`. -/
theorem isRelBasePointFree_def (π : X ⟶ S) (C : CartierDivisor X) :
    C.IsRelBasePointFree π =
      Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app
        C.toInvertibleSheaf.obj) := rfl

/-- Characterization of relative base-point-freeness via surjectivity of the adjunction counit. -/
@[grind =] theorem isRelBasePointFree_iff {π : X ⟶ S} {C : CartierDivisor X} :
    C.IsRelBasePointFree π ↔
      Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app
        C.toInvertibleSheaf.obj) := Iff.rfl

/-- Relative base-point-freeness is equivalent to surjectivity of
$\pi^*(R^0 \pi_* \mathcal{O}_X(C)) \to \mathcal{O}_X(C)$. -/
theorem isRelBasePointFree_iff_epi_higherDirectImage_zero {π : X ⟶ S} {C : CartierDivisor X} :
    C.IsRelBasePointFree π ↔
      Epi ((Scheme.Modules.pullback π).map ((π.higherDirectImageZeroIso).hom.app
        C.toInvertibleSheaf.obj) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app C.toInvertibleSheaf.obj) := by
  rw [isRelBasePointFree_iff]
  refine ⟨fun _ ↦ epi_comp _ _, fun _ ↦ ?_⟩
  have h : Epi ((Scheme.Modules.pullback π).map ((π.higherDirectImageZeroIso).inv.app
      C.toInvertibleSheaf.obj) ≫ ((Scheme.Modules.pullback π).map
      ((π.higherDirectImageZeroIso).hom.app C.toInvertibleSheaf.obj) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app C.toInvertibleSheaf.obj)) :=
    epi_comp _ _
  rwa [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- Relative semiampleness of a Cartier divisor over $\pi : X \to S$. -/
def IsRelSemiample (π : X ⟶ S) (C : CartierDivisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsRelBasePointFree π (m • C)

/-- Definitional unfolding of `Scheme.CartierDivisor.IsRelSemiample`. -/
theorem isRelSemiample_def (π : X ⟶ S) (C : CartierDivisor X) :
    C.IsRelSemiample π = (∃ m : ℕ, 0 < m ∧ IsRelBasePointFree π (m • C)) := rfl

/-- Characterization of relative semiampleness of a Cartier divisor over $\pi : X \to S$. -/
@[grind =] theorem isRelSemiample_iff {π : X ⟶ S} {C : CartierDivisor X} :
    C.IsRelSemiample π ↔ ∃ m : ℕ, 0 < m ∧ IsRelBasePointFree π (m • C) := Iff.rfl

/-- Every Cartier divisor is relatively base-point-free over an open immersion. -/
theorem IsRelBasePointFree.of_isOpenImmersion (π : X ⟶ S) [IsOpenImmersion π]
    (C : CartierDivisor X) : C.IsRelBasePointFree π :=
  (Scheme.Modules.pullbackPushforwardAdjunction π).counit_epi_of_R_faithful C.toInvertibleSheaf.obj

/-- Every Cartier divisor is relatively base-point-free over an isomorphism. -/
theorem IsRelBasePointFree.of_isIso (π : X ⟶ S) [IsIso π] (C : CartierDivisor X) :
    C.IsRelBasePointFree π := IsRelBasePointFree.of_isOpenImmersion π C

/-- Every relatively base-point-free Cartier divisor is relatively semiample. -/
theorem IsRelBasePointFree.isRelSemiample {π : X ⟶ S} {C : CartierDivisor X}
    (hC : C.IsRelBasePointFree π) : C.IsRelSemiample π := ⟨1, Nat.one_pos, by rwa [one_nsmul]⟩

/-- Every Cartier divisor is relatively semiample over an isomorphism. -/
theorem IsRelSemiample.of_isIso (π : X ⟶ S) [IsIso π] (C : CartierDivisor X) :
    C.IsRelSemiample π := (IsRelBasePointFree.of_isIso π C).isRelSemiample

/-- Over $\mathrm{Spec}\,k$, relative ampleness of a Cartier divisor coincides with ampleness. -/
theorem isRelAmple_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsNoetherian X]
    (C : CartierDivisor X) : C.IsRelAmple (X ↘ Spec (.of k)) ↔ C.toLineBundleClass.IsAmple := by
  let π := X ↘ Spec (.of k)
  refine ⟨fun h ↦ ?_, fun h s ↦ ⟨⊤, Opens.mem_top s, isAffineOpen_top _, by
    intro _; rw [← toLineBundleClass_pullback]; exact h.pullback_of_isOpenImmersion (π ⁻¹ᵁ ⊤).ι⟩⟩
  obtain ⟨U, hsU, -, hamp⟩ := h (⊥ : PrimeSpectrum k)
  have hU : U = ⊤ := spec_field_opens_eq_top hsU; subst hU
  have hpre : π ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) = ⊤ := Scheme.Hom.preimage_top π
  have : Nonempty (π ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)) :=
    ⟨⟨genericPoint X, hpre.symm ▸ Opens.mem_top _⟩⟩
  have h1 : (LineBundleClass.pullback (π ⁻¹ᵁ ⊤).ι C.toLineBundleClass).IsAmple := by
    rw [toLineBundleClass_pullback]; exact hamp
  have hinv : LineBundleClass.pullback (X.topIso.inv ≫ X.homOfLE hpre.ge)
      (LineBundleClass.pullback (π ⁻¹ᵁ ⊤).ι C.toLineBundleClass) = C.toLineBundleClass := by
    rw [LineBundleClass.pullback_comp, Category.assoc, X.homOfLE_ι]
    change LineBundleClass.pullback (X.topIso.inv ≫ X.topIso.hom) _ = _
    rw [X.topIso.inv_hom_id, LineBundleClass.pullback_id]
  rw [← hinv]; exact h1.pullback_of_isOpenImmersion (X.topIso.inv ≫ X.homOfLE hpre.ge)

/-- Relatively ample Cartier divisors on an integral Noetherian scheme are closed under addition. -/
theorem IsRelAmple.add [IsNoetherian X] {π : X ⟶ S} {C₁ C₂ : CartierDivisor X}
    (h₁ : C₁.IsRelAmple π) (h₂ : C₂.IsRelAmple π) : (C₁ + C₂).IsRelAmple π := fun s ↦ by
  obtain ⟨U₁, hs₁, -, hamp₁⟩ := h₁ s; obtain ⟨U₂, hs₂, -, hamp₂⟩ := h₂ s
  obtain ⟨W, hsW, hWaff, hWU₁, hWU₂⟩ := exists_isAffineOpen_le_inf hs₁ hs₂
  refine ⟨W, hsW, hWaff, ?_⟩; intro hne
  have hpull : ∀ (U : S.Opens) (C : CartierDivisor X), W ≤ U →
      (∀ [Nonempty (π ⁻¹ᵁ U)], ((CartierDivisor.pullback (π ⁻¹ᵁ U).ι C).toLineBundleClass).IsAmple)
      → ((CartierDivisor.pullback (π ⁻¹ᵁ W).ι C).toLineBundleClass).IsAmple :=
    fun U C hWU hamp ↦ by
      have hle : π ⁻¹ᵁ W ≤ π ⁻¹ᵁ U := π.preimage_mono hWU
      have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨(Classical.choice hne).1, hle (Classical.choice hne).2⟩⟩
      have : IsDominant (X.homOfLE hle) := isDominant_openImmersion (X.homOfLE hle)
      change ((C.restrict (π ⁻¹ᵁ W)).toLineBundleClass).IsAmple
      rw [← pullback_homOfLE_restrict hle, ← toLineBundleClass_pullback]
      exact hamp.pullback_of_isOpenImmersion (X.homOfLE hle)
  rw [map_add, toLineBundleClass_add]; exact (hpull U₁ C₁ hWU₁ hamp₁).mul (hpull U₂ C₂ hWU₂ hamp₂)

/-- Positive integer multiples of a relatively ample Cartier divisor are relatively ample. -/
theorem IsRelAmple.nsmul {π : X ⟶ S} {C : CartierDivisor X} (hC : C.IsRelAmple π) {m : ℕ}
    (hm : 0 < m) : (m • C).IsRelAmple π := fun s ↦ by
  obtain ⟨U, hsU, hUaff, hamp⟩ := hC s
  refine ⟨U, hsU, hUaff, ?_⟩; intro _
  have hpow : (CartierDivisor.pullback (π ⁻¹ᵁ U).ι (m • C)).toLineBundleClass =
      (CartierDivisor.pullback (π ⁻¹ᵁ U).ι C).toLineBundleClass ^ m := by
    rw [map_nsmul]
    simpa [toLineBundleClassHom_apply] using congrArg Additive.toMul
      (map_nsmul (toLineBundleClassHom (X := (π ⁻¹ᵁ U).toScheme)) m
        (CartierDivisor.pullback (π ⁻¹ᵁ U).ι C))
  rw [hpow]; exact hamp.pow hm

end RelativePositivity
end Scheme.CartierDivisor

namespace SchemeRealWeilDivisor

section RelativeCones
variable {X S : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- Relative $\mathbb{R}$-ampleness of an $\mathbb{R}$-Weil divisor over $\pi : X \to S$. -/
def IsRelRAmple (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRAmple

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRAmple`. -/
theorem isRelRAmple_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRAmple π D = (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRAmple) := rfl

/-- Characterization of relative $\mathbb{R}$-ampleness over $\pi : X \to S$. -/
@[grind =] theorem isRelRAmple_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRAmple π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRAmple := Iff.rfl

/-- Every relatively $\mathbb{R}$-ample divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRAmple.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X} (h : IsRelRAmple π D) :
    IsRCartier D := h.1

/-- Relative $\mathbb{R}$-semiampleness of an $\mathbb{R}$-Weil divisor over $\pi : X \to S$. -/
def IsRelRSemiample (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRSemiample

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRSemiample`. -/
theorem isRelRSemiample_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRSemiample π D = (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRSemiample) := rfl

/-- Characterization of relative $\mathbb{R}$-semiampleness over $\pi : X \to S$. -/
@[grind =] theorem isRelRSemiample_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRSemiample π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRSemiample := Iff.rfl

/-- Every relatively $\mathbb{R}$-semiample divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRSemiample.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X}
    (h : IsRelRSemiample π D) : IsRCartier D := h.1

/-- Relative $\mathbb{R}$-bigness of an $\mathbb{R}$-Weil divisor over $\pi : X \to S$. -/
def IsRelRBig (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRBig

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRBig`. -/
theorem isRelRBig_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRBig π D = (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRBig) := rfl

/-- Characterization of relative $\mathbb{R}$-bigness over $\pi : X \to S$. -/
@[grind =] theorem isRelRBig_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRBig π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], (D.restrict (π ⁻¹ᵁ U)).IsRBig := Iff.rfl

/-- Every relatively $\mathbb{R}$-big divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRBig.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X} (h : IsRelRBig π D) :
    IsRCartier D := h.1

/-- Relative $\mathbb{R}$-nefness of an $\mathbb{R}$-Weil divisor over $\pi : X \to S$:
hereditarily $\mathbb{R}$-nef on affine opens inside an affine neighborhood of each $s \in S$. -/
def IsRelRNef (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ W : S.Opens, W ≤ U → IsAffineOpen W → ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRNef

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRNef`. -/
theorem isRelRNef_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRNef π D = (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRNef) := rfl

/-- Characterization of relative $\mathbb{R}$-nefness over $\pi : X \to S$. -/
@[grind =] theorem isRelRNef_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRNef π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRNef := Iff.rfl

/-- Every relatively $\mathbb{R}$-nef divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRNef.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X} (h : IsRelRNef π D) :
    IsRCartier D := h.1

/-- Relative $\mathbb{R}$-pseudo-effectivity of an $\mathbb{R}$-Weil divisor over $\pi : X \to S$:
hereditarily $\mathbb{R}$-pseudo-effective on affine opens inside a neighborhood of each $s$. -/
def IsRelRPseudoEffective (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
      ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRPseudoEffective

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRPseudoEffective`. -/
theorem isRelRPseudoEffective_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRPseudoEffective π D = (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRPseudoEffective) := rfl

/-- Characterization of relative $\mathbb{R}$-pseudo-effectivity over $\pi : X \to S$. -/
@[grind =] theorem isRelRPseudoEffective_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRPseudoEffective π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRPseudoEffective := Iff.rfl

/-- Every relatively $\mathbb{R}$-pseudo-effective divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRPseudoEffective.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X}
    (h : IsRelRPseudoEffective π D) : IsRCartier D := h.1

/-- Relative $\mathbb{R}$-numerical triviality ($D \equiv_\pi 0$): $D$ and $-D$ are $\pi$-nef. -/
def IsRelRNumericallyTrivial (π : X ⟶ S) (D : SchemeRealWeilDivisor X) : Prop :=
  IsRelRNef π D ∧ IsRelRNef π (-D)

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRelRNumericallyTrivial`. -/
theorem isRelRNumericallyTrivial_def (π : X ⟶ S) (D : SchemeRealWeilDivisor X) :
    IsRelRNumericallyTrivial π D = (IsRelRNef π D ∧ IsRelRNef π (-D)) := rfl

/-- Characterization of relative $\mathbb{R}$-numerical triviality over $\pi : X \to S$. -/
@[grind =] theorem isRelRNumericallyTrivial_iff {π : X ⟶ S} {D : SchemeRealWeilDivisor X} :
    IsRelRNumericallyTrivial π D ↔ IsRelRNef π D ∧ IsRelRNef π (-D) := Iff.rfl

/-- Every relatively $\mathbb{R}$-numerically trivial divisor is $\mathbb{R}$-Cartier. -/
theorem IsRelRNumericallyTrivial.isRCartier {π : X ⟶ S} {D : SchemeRealWeilDivisor X}
    (h : IsRelRNumericallyTrivial π D) : IsRCartier D := h.1.isRCartier

/-! #### Hereditary Affine-Local Characterization & Equivalence over `Spec (.of k)` -/

variable {π : X ⟶ S} {D D₁ D₂ : SchemeRealWeilDivisor X}

private lemma affineLocal_iff_forall_le
    {P : ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y], SchemeRealWeilDivisor Y → Prop}
    (hres : ∀ {V₁ V₂ : X.Opens} [Nonempty V₁] [Nonempty V₂], V₁ ≤ V₂ →
      P (D.restrict V₂) → P (D.restrict V₁)) :
    (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ [Nonempty (π ⁻¹ᵁ U)], P (D.restrict (π ⁻¹ᵁ U))) ↔
    (IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W → ∀ [Nonempty (π ⁻¹ᵁ W)], P (D.restrict (π ⁻¹ᵁ W))) :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦ exists_congr fun U ↦
    and_congr_right fun _ ↦ and_congr_right fun hUaff ↦
      ⟨fun h W hWU _ hne ↦ by
        have hle : π ⁻¹ᵁ W ≤ π ⁻¹ᵁ U := π.preimage_mono hWU
        have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨(Classical.choice hne).1, hle (Classical.choice hne).2⟩⟩
        exact hres hle h, fun h ↦ h U le_rfl hUaff⟩

/-- Hereditary affine-local characterization of relative $\mathbb{R}$-ampleness. -/
theorem isRelRAmple_iff_forall_le :
    IsRelRAmple π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRAmple :=
  affineLocal_iff_forall_le fun h hD ↦ hD.restrict_of_le h

/-- Hereditary affine-local characterization of relative $\mathbb{R}$-semiampleness. -/
theorem isRelRSemiample_iff_forall_le :
    IsRelRSemiample π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRSemiample :=
  affineLocal_iff_forall_le fun h hD ↦ hD.restrict_of_le h

/-- Hereditary affine-local characterization of relative $\mathbb{R}$-bigness. -/
theorem isRelRBig_iff_forall_le :
    IsRelRBig π D ↔ IsRCartier D ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], (D.restrict (π ⁻¹ᵁ W)).IsRBig :=
  affineLocal_iff_forall_le fun h hD ↦ hD.restrict_of_le h

private lemma over_spec_hereditary_iff {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X)
    (P : ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y], SchemeRealWeilDivisor Y → Prop)
    (hRC : ∀ {E : SchemeRealWeilDivisor X}, P E → IsRCartier E)
    (hTop : ∀ (E : SchemeRealWeilDivisor X),
      (have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩;
        P (E.restrict ⊤)) ↔ P E) :
    (IsRCartier D ∧ ∀ s : Spec (.of k), ∃ U : (Spec (.of k)).Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : (Spec (.of k)).Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty ((X ↘ Spec (.of k)) ⁻¹ᵁ W)], P (D.restrict ((X ↘ Spec (.of k)) ⁻¹ᵁ W))) ↔
      P D := by
  have hpre_iff : ∀ {U : (Spec (.of k)).Opens} {s : Spec (.of k)}, s ∈ U →
      ((∀ [Nonempty ((X ↘ Spec (.of k)) ⁻¹ᵁ U)], P (D.restrict ((X ↘ Spec (.of k)) ⁻¹ᵁ U))) ↔
        P D) := fun {U s} hs ↦ by
    have hU : U = ⊤ := spec_field_opens_eq_top hs; subst hU
    have hpre : (X ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) = ⊤ := Scheme.Hom.preimage_top _
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩
    rw [hpre]; exact ⟨fun h ↦ (hTop D).mp h, fun h _ ↦ (hTop D).mpr h⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hRC h, fun s ↦ ⟨⊤, Opens.mem_top s, isAffineOpen_top _,
    fun W _ _ ↦ by intro hne; have ⟨⟨_, hxW⟩⟩ := hne; exact (hpre_iff hxW).mpr h⟩⟩⟩
  obtain ⟨U, hsU, hUaff, hW⟩ := h.2 (⊥ : PrimeSpectrum k)
  exact (hpre_iff hsU).mp (hW U le_rfl hUaff)

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-ampleness coincides with $\mathbb{R}$-ampleness.
-/
theorem isRelRAmple_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) : IsRelRAmple (X ↘ Spec (.of k)) D ↔ IsRAmple D :=
  isRelRAmple_iff_forall_le.trans <|
    over_spec_hereditary_iff D (@IsRAmple) IsRAmple.isRCartier restrict_top_isRAmple_iff

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-semiampleness coincides with
$\mathbb{R}$-semiampleness. -/
theorem isRelRSemiample_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) : IsRelRSemiample (X ↘ Spec (.of k)) D ↔ IsRSemiample D :=
  isRelRSemiample_iff_forall_le.trans <|
    over_spec_hereditary_iff D (@IsRSemiample) IsRSemiample.isRCartier restrict_top_isRSemiample_iff

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-bigness coincides with $\mathbb{R}$-bigness. -/
theorem isRelRBig_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) : IsRelRBig (X ↘ Spec (.of k)) D ↔ IsRBig D :=
  isRelRBig_iff_forall_le.trans <|
    over_spec_hereditary_iff D (@IsRBig) (fun h ↦ h.1) restrict_top_isRBig_iff

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-nefness coincides with $\mathbb{R}$-nefness. -/
theorem isRelRNef_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) : IsRelRNef (X ↘ Spec (.of k)) D ↔ IsRNef D :=
  over_spec_hereditary_iff D (@IsRNef) (fun h ↦ h.1) restrict_top_isRNef_iff

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-pseudo-effectivity coincides with
$\mathbb{R}$-pseudo-effectivity. -/
theorem isRelRPseudoEffective_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) :
    IsRelRPseudoEffective (X ↘ Spec (.of k)) D ↔ IsRPseudoEffective D :=
  over_spec_hereditary_iff D (@IsRPseudoEffective) (fun h ↦ h.1) restrict_top_isRPseudoEffective_iff

/-- Over $\mathrm{Spec}\,k$, relative $\mathbb{R}$-numerical triviality means both $D$ and $-D$ are
$\mathbb{R}$-nef. -/
theorem isRelRNumericallyTrivial_over_spec_iff (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (D : SchemeRealWeilDivisor X) :
    IsRelRNumericallyTrivial (X ↘ Spec (.of k)) D ↔ IsRNef D ∧ IsRNef (-D) :=
  and_congr (isRelRNef_over_spec_iff k D) (isRelRNef_over_spec_iff k (-D))

/-! #### Cone Hierarchy and Convex Closure -/

/-- Every relatively ample Cartier divisor induces a relatively $\mathbb{R}$-ample divisor. -/
theorem IsRelRAmple.of_cartier {C : Scheme.CartierDivisor X} (hC : C.IsRelAmple π) :
    IsRelRAmple π (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) := by
  refine ⟨isRCartier_toRealWeilDivisor_toWeilDivisor C, fun s ↦ ?_⟩
  obtain ⟨U, hsU, hUaff, hamp⟩ := hC s
  refine ⟨U, hsU, hUaff, ?_⟩; intro _
  change (comapOpenImmersion (π ⁻¹ᵁ U).ι _).IsRAmple
  rw [comapOpenImmersion_toRealWeilDivisor_cartier]; exact isRAmple_of_isAmple hamp

/-- Every relatively $\mathbb{R}$-ample divisor is relatively $\mathbb{R}$-semiample. -/
theorem IsRelRAmple.isRelRSemiample (h : IsRelRAmple π D) : IsRelRSemiample π D :=
  ⟨h.1, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hU⟩ := h.2 s; exact ⟨U, hsU, hUaff, by intro _; exact hU.isRSemiample⟩⟩

/-- Every relatively $\mathbb{R}$-ample divisor is relatively $\mathbb{R}$-nef. -/
theorem IsRelRAmple.isRelRNef (h : IsRelRAmple π D) : IsRelRNef π D := by
  obtain ⟨hRC, hall⟩ := isRelRAmple_iff_forall_le.mp h
  exact ⟨hRC, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hW⟩ := hall s
    exact ⟨U, hsU, hUaff, fun W hWU hWaff ↦ by intro _; exact (hW W hWU hWaff).isRNef⟩⟩

/-- Every relatively $\mathbb{R}$-ample divisor is relatively $\mathbb{R}$-big. -/
theorem IsRelRAmple.isRelRBig (h : IsRelRAmple π D) : IsRelRBig π D :=
  ⟨h.1, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hU⟩ := h.2 s; exact ⟨U, hsU, hUaff, by intro _; exact hU.isRBig⟩⟩

/-- Every relatively $\mathbb{R}$-nef divisor is relatively $\mathbb{R}$-pseudo-effective. -/
theorem IsRelRNef.isRelRPseudoEffective (h : IsRelRNef π D) : IsRelRPseudoEffective π D :=
  ⟨h.1, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hW⟩ := h.2 s
    exact ⟨U, hsU, hUaff, fun W hWU hWaff ↦ by intro _; exact (hW W hWU hWaff).isRPseudoEffective⟩⟩

/-- Every relatively $\mathbb{R}$-big divisor is relatively $\mathbb{R}$-pseudo-effective. -/
theorem IsRelRBig.isRelRPseudoEffective (h : IsRelRBig π D) : IsRelRPseudoEffective π D := by
  obtain ⟨hRC, hall⟩ := isRelRBig_iff_forall_le.mp h
  exact ⟨hRC, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hW⟩ := hall s
    exact ⟨U, hsU, hUaff, fun W hWU hWaff ↦ by intro _; exact (hW W hWU hWaff).isRPseudoEffective⟩⟩

/-- Positive real scalar multiples of a relatively $\mathbb{R}$-ample divisor are relatively
$\mathbb{R}$-ample. -/
theorem IsRelRAmple.smul (h : IsRelRAmple π D) {r : ℝ} (hr : 0 < r) : IsRelRAmple π (r • D) :=
  ⟨h.1.smul r, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hU⟩ := h.2 s
    exact ⟨U, hsU, hUaff, by intro _; rw [restrict_smul]; exact hU.smul hr⟩⟩

/-- Nonnegative real scalar multiples of a relatively $\mathbb{R}$-semiample divisor are relatively
$\mathbb{R}$-semiample. -/
theorem IsRelRSemiample.smul (h : IsRelRSemiample π D) {r : ℝ} (hr : 0 ≤ r) :
    IsRelRSemiample π (r • D) :=
  ⟨h.1.smul r, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hU⟩ := h.2 s
    exact ⟨U, hsU, hUaff, by intro _; rw [restrict_smul]; exact hU.smul hr⟩⟩

/-- Positive real scalar multiples of a relatively $\mathbb{R}$-big divisor are relatively
$\mathbb{R}$-big. -/
theorem IsRelRBig.smul (h : IsRelRBig π D) {r : ℝ} (hr : 0 < r) : IsRelRBig π (r • D) :=
  ⟨h.1.smul r, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hU⟩ := h.2 s
    exact ⟨U, hsU, hUaff, by intro _; rw [restrict_smul]; exact hU.smul hr⟩⟩

/-- Nonnegative real scalar multiples of a relatively $\mathbb{R}$-nef divisor are relatively
$\mathbb{R}$-nef. -/
theorem IsRelRNef.smul (h : IsRelRNef π D) {r : ℝ} (hr : 0 ≤ r) : IsRelRNef π (r • D) :=
  ⟨h.1.smul r, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hW⟩ := h.2 s
    exact ⟨U, hsU, hUaff, fun W hWU hWaff ↦ by
      intro _; rw [restrict_smul]; exact (hW W hWU hWaff).smul hr⟩⟩

/-- Nonnegative real scalar multiples of a relatively $\mathbb{R}$-pseudo-effective divisor are
relatively $\mathbb{R}$-pseudo-effective. -/
theorem IsRelRPseudoEffective.smul (h : IsRelRPseudoEffective π D) {r : ℝ} (hr : 0 ≤ r) :
    IsRelRPseudoEffective π (r • D) :=
  ⟨h.1.smul r, fun s ↦ by
    obtain ⟨U, hsU, hUaff, hW⟩ := h.2 s
    exact ⟨U, hsU, hUaff, fun W hWU hWaff ↦ by
      intro _; rw [restrict_smul]; exact (hW W hWU hWaff).smul hr⟩⟩

/-- The zero $\mathbb{R}$-Weil divisor is relatively $\mathbb{R}$-semiample. -/
theorem isRelRSemiample_zero : IsRelRSemiample π (0 : SchemeRealWeilDivisor X) :=
  ⟨isRCartier_zero, fun s ↦ by
    obtain ⟨U, hsU, hUaff⟩ := exists_mem_isAffineOpen s
    exact ⟨U, hsU, hUaff, by intro _; rw [restrict_zero]; exact isRSemiample_zero⟩⟩

/-- The zero $\mathbb{R}$-Weil divisor is relatively $\mathbb{R}$-nef. -/
theorem isRelRNef_zero : IsRelRNef π (0 : SchemeRealWeilDivisor X) :=
  ⟨isRCartier_zero, fun s ↦ by
    obtain ⟨U, hsU, hUaff⟩ := exists_mem_isAffineOpen s
    exact ⟨U, hsU, hUaff, fun _ _ _ ↦ by intro _; rw [restrict_zero]; exact isRNef_zero⟩⟩

/-- The zero $\mathbb{R}$-Weil divisor is relatively $\mathbb{R}$-pseudo-effective. -/
theorem isRelRPseudoEffective_zero : IsRelRPseudoEffective π (0 : SchemeRealWeilDivisor X) :=
  isRelRNef_zero.isRelRPseudoEffective

private lemma hereditary_add
    (P₁ P₂ P : ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y], SchemeRealWeilDivisor Y → Prop)
    (hadd : ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] {E₁ E₂ : SchemeRealWeilDivisor Y},
      P₁ E₁ → P₂ E₂ → P (E₁ + E₂))
    (h₁ : IsRCartier D₁ ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W → ∀ [Nonempty (π ⁻¹ᵁ W)], P₁ (D₁.restrict (π ⁻¹ᵁ W)))
    (h₂ : IsRCartier D₂ ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W → ∀ [Nonempty (π ⁻¹ᵁ W)], P₂ (D₂.restrict (π ⁻¹ᵁ W))) :
    IsRCartier (D₁ + D₂) ∧ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
      ∀ W : S.Opens, W ≤ U → IsAffineOpen W →
        ∀ [Nonempty (π ⁻¹ᵁ W)], P ((D₁ + D₂).restrict (π ⁻¹ᵁ W)) :=
  ⟨h₁.1.add h₂.1, fun s ↦ by
    obtain ⟨U₁, hs₁, -, hW₁⟩ := h₁.2 s; obtain ⟨U₂, hs₂, -, hW₂⟩ := h₂.2 s
    obtain ⟨U₀, hs₀, hU₀aff, hU₀₁, hU₀₂⟩ := exists_isAffineOpen_le_inf hs₁ hs₂
    exact ⟨U₀, hs₀, hU₀aff, fun W hWU₀ hWaff ↦ by
      intro _; rw [restrict_add]
      exact hadd (hW₁ W (hWU₀.trans hU₀₁) hWaff) (hW₂ W (hWU₀.trans hU₀₂) hWaff)⟩⟩

/-- Relatively $\mathbb{R}$-ample divisors are closed under addition. -/
theorem IsRelRAmple.add (h₁ : IsRelRAmple π D₁) (h₂ : IsRelRAmple π D₂) :
    IsRelRAmple π (D₁ + D₂) :=
  isRelRAmple_iff_forall_le.mpr <| hereditary_add (@IsRAmple) (@IsRAmple) (@IsRAmple)
    (fun a b ↦ a.add b) (isRelRAmple_iff_forall_le.mp h₁) (isRelRAmple_iff_forall_le.mp h₂)

/-- Relatively $\mathbb{R}$-semiample divisors are closed under addition. -/
theorem IsRelRSemiample.add (h₁ : IsRelRSemiample π D₁) (h₂ : IsRelRSemiample π D₂) :
    IsRelRSemiample π (D₁ + D₂) :=
  isRelRSemiample_iff_forall_le.mpr <| hereditary_add (@IsRSemiample) (@IsRSemiample)
    (@IsRSemiample) (fun a b ↦ a.add b) (isRelRSemiample_iff_forall_le.mp h₁)
    (isRelRSemiample_iff_forall_le.mp h₂)

/-- Relatively $\mathbb{R}$-big divisors are closed under addition. -/
theorem IsRelRBig.add (h₁ : IsRelRBig π D₁) (h₂ : IsRelRBig π D₂) : IsRelRBig π (D₁ + D₂) :=
  isRelRBig_iff_forall_le.mpr <| hereditary_add (@IsRBig) (@IsRBig) (@IsRBig) (fun a b ↦ a.add b)
    (isRelRBig_iff_forall_le.mp h₁) (isRelRBig_iff_forall_le.mp h₂)

/-- Relatively $\mathbb{R}$-nef divisors are closed under addition. -/
theorem IsRelRNef.add (h₁ : IsRelRNef π D₁) (h₂ : IsRelRNef π D₂) : IsRelRNef π (D₁ + D₂) :=
  hereditary_add (@IsRNef) (@IsRNef) (@IsRNef) (fun a b ↦ a.add b) h₁ h₂

/-- Relatively $\mathbb{R}$-pseudo-effective divisors are closed under addition. -/
theorem IsRelRPseudoEffective.add (h₁ : IsRelRPseudoEffective π D₁)
    (h₂ : IsRelRPseudoEffective π D₂) : IsRelRPseudoEffective π (D₁ + D₂) :=
  hereditary_add (@IsRPseudoEffective) (@IsRPseudoEffective) (@IsRPseudoEffective)
    (fun a b ↦ a.add b) h₁ h₂

/-- The sum of a relatively $\mathbb{R}$-nef divisor and a relatively $\mathbb{R}$-ample divisor is
relatively $\mathbb{R}$-ample. -/
theorem IsRelRNef.add_isRelRAmple (hD : IsRelRNef π D₁) (hA : IsRelRAmple π D₂) :
    IsRelRAmple π (D₁ + D₂) :=
  isRelRAmple_iff_forall_le.mpr <| hereditary_add (@IsRNef) (@IsRAmple) (@IsRAmple)
    (fun a b ↦ a.2 _ b) hD (isRelRAmple_iff_forall_le.mp hA)

/-- The zero $\mathbb{R}$-Weil divisor is relatively $\mathbb{R}$-numerically trivial. -/
theorem IsRelRNumericallyTrivial.zero :
    IsRelRNumericallyTrivial π (0 : SchemeRealWeilDivisor X) :=
  ⟨isRelRNef_zero, by simpa using isRelRNef_zero (π := π)⟩

/-- Negation preserves relative $\mathbb{R}$-numerical triviality. -/
theorem IsRelRNumericallyTrivial.neg (h : IsRelRNumericallyTrivial π D) :
    IsRelRNumericallyTrivial π (-D) := ⟨h.2, by simpa using h.1⟩

/-- Relatively $\mathbb{R}$-numerically trivial divisors are closed under addition. -/
theorem IsRelRNumericallyTrivial.add (h₁ : IsRelRNumericallyTrivial π D₁)
    (h₂ : IsRelRNumericallyTrivial π D₂) : IsRelRNumericallyTrivial π (D₁ + D₂) :=
  ⟨h₁.1.add h₂.1, by rw [neg_add]; exact h₁.2.add h₂.2⟩

/-- Relatively $\mathbb{R}$-numerically trivial divisors are closed under subtraction. -/
theorem IsRelRNumericallyTrivial.sub (h₁ : IsRelRNumericallyTrivial π D₁)
    (h₂ : IsRelRNumericallyTrivial π D₂) : IsRelRNumericallyTrivial π (D₁ - D₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Real scalar multiplication preserves relative $\mathbb{R}$-numerical triviality. -/
theorem IsRelRNumericallyTrivial.smul (h : IsRelRNumericallyTrivial π D) (r : ℝ) :
    IsRelRNumericallyTrivial π (r • D) := by
  rcases le_total 0 r with hr | hr
  · exact ⟨h.1.smul hr, by rw [← smul_neg]; exact h.2.smul hr⟩
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
    exact ⟨by rw [show r • D = (-r) • (-D) by simp]; exact h.2.smul hnr,
      by rw [show -(r • D) = (-r) • D by simp]; exact h.1.smul hnr⟩

end RelativeCones
end SchemeRealWeilDivisor

/-! ### Part 3: Canonical Scheme-Theoretic Mori Fiber Space Predicate and Witnesses -/

namespace SchemeWeilDivisor

section MoriFiberSpace
variable (k : Type u) [Field k] {Y T : Scheme.{u}}
  [Scheme.Over Y (Spec (.of k))] [Scheme.Over T (Spec (.of k))]
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- A projective $k$-morphism $q : Y \to T$ from a normal Noetherian integral $k$-scheme $Y$ is a
**Mori fiber space** for $(Y, \Delta_Y)$ with canonical divisor $K_Y$ if $q$ is a projective fiber
contraction over $k$, $Y$ is $\mathbb{Q}$-factorial, $K_Y$ is canonical, $\Delta_Y \ge 0$,
$-(K_Y + \Delta_Y)$ is $q$-ample, and every $\mathbb{R}$-Cartier divisor is $q$-numerically
proportional to $K_Y + \Delta_Y$. -/
def IsMoriFiberSpace (K_Y : SchemeWeilDivisor Y) (Δ_Y : SchemeRealWeilDivisor Y) (q : Y ⟶ T) :
    Prop :=
  q.IsOver (Spec (.of k)) ∧ AlgebraicGeometry.IsProjective q ∧
    AlgebraicGeometry.IsFiberContraction q ∧ Scheme.IsQFactorial Y ∧ K_Y.IsCanonicalDivisor k ∧
    0 ≤ Δ_Y ∧ SchemeRealWeilDivisor.IsRelRAmple q (-(WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) ∧
    ∀ D : SchemeRealWeilDivisor Y, SchemeRealWeilDivisor.IsRCartier D →
      ∃ c : ℝ, SchemeRealWeilDivisor.IsRelRNumericallyTrivial q
        (D - c • (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y))

/-- Definitional unfolding of `SchemeWeilDivisor.IsMoriFiberSpace`. -/
theorem isMoriFiberSpace_def (K_Y : SchemeWeilDivisor Y) (Δ_Y : SchemeRealWeilDivisor Y)
    (q : Y ⟶ T) : IsMoriFiberSpace k K_Y Δ_Y q =
      (q.IsOver (Spec (.of k)) ∧ AlgebraicGeometry.IsProjective q ∧
        AlgebraicGeometry.IsFiberContraction q ∧ Scheme.IsQFactorial Y ∧ K_Y.IsCanonicalDivisor k ∧
        0 ≤ Δ_Y ∧ SchemeRealWeilDivisor.IsRelRAmple q (-(WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) ∧
        ∀ D : SchemeRealWeilDivisor Y, SchemeRealWeilDivisor.IsRCartier D →
          ∃ c : ℝ, SchemeRealWeilDivisor.IsRelRNumericallyTrivial q
            (D - c • (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y))) := rfl

/-- Characterization of a scheme-theoretic Mori fiber space. -/
@[grind =] theorem isMoriFiberSpace_iff {K_Y : SchemeWeilDivisor Y}
    {Δ_Y : SchemeRealWeilDivisor Y} {q : Y ⟶ T} : IsMoriFiberSpace k K_Y Δ_Y q ↔
      q.IsOver (Spec (.of k)) ∧ AlgebraicGeometry.IsProjective q ∧
        AlgebraicGeometry.IsFiberContraction q ∧ Scheme.IsQFactorial Y ∧ K_Y.IsCanonicalDivisor k ∧
        0 ≤ Δ_Y ∧ SchemeRealWeilDivisor.IsRelRAmple q (-(WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) ∧
        ∀ D : SchemeRealWeilDivisor Y, SchemeRealWeilDivisor.IsRCartier D →
          ∃ c : ℝ, SchemeRealWeilDivisor.IsRelRNumericallyTrivial q
            (D - c • (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) := Iff.rfl

variable {k} {K_Y : SchemeWeilDivisor Y} {Δ_Y : SchemeRealWeilDivisor Y} {q : Y ⟶ T}

/-- The structure morphism of a Mori fiber space is a $k$-morphism. -/
theorem IsMoriFiberSpace.isOver (h : IsMoriFiberSpace k K_Y Δ_Y q) : q.IsOver (Spec (.of k)) := h.1

/-- The structure morphism of a Mori fiber space is projective. -/
theorem IsMoriFiberSpace.isProjective (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    AlgebraicGeometry.IsProjective q := h.2.1

/-- The structure morphism of a Mori fiber space is a fiber contraction. -/
theorem IsMoriFiberSpace.isFiberContraction (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    AlgebraicGeometry.IsFiberContraction q := h.2.2.1

/-- The total space of a Mori fiber space is $\mathbb{Q}$-factorial. -/
theorem IsMoriFiberSpace.isQFactorial (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    Scheme.IsQFactorial Y := h.2.2.2.1

/-- The divisor $K_Y$ of a Mori fiber space is a canonical divisor over $k$. -/
theorem IsMoriFiberSpace.isCanonicalDivisor (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    K_Y.IsCanonicalDivisor k := h.2.2.2.2.1

/-- The boundary $\Delta_Y$ of a Mori fiber space is effective. -/
theorem IsMoriFiberSpace.boundary_nonneg (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    0 ≤ Δ_Y := h.2.2.2.2.2.1

/-- The log anticanonical divisor $-(K_Y + \Delta_Y)$ of a Mori fiber space is $q$-ample. -/
theorem IsMoriFiberSpace.isRelRAmple_anticanonical (h : IsMoriFiberSpace k K_Y Δ_Y q) :
    SchemeRealWeilDivisor.IsRelRAmple q (-(WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) :=
  h.2.2.2.2.2.2.1

/-- Relative Picard rank one: every $\mathbb{R}$-Cartier divisor on a Mori fiber space is
$q$-numerically proportional to $K_Y + \Delta_Y$. -/
theorem IsMoriFiberSpace.relativePicardRankOne (h : IsMoriFiberSpace k K_Y Δ_Y q)
    {D : SchemeRealWeilDivisor Y} (hD : SchemeRealWeilDivisor.IsRCartier D) :
    ∃ c : ℝ, SchemeRealWeilDivisor.IsRelRNumericallyTrivial q
      (D - c • (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) := h.2.2.2.2.2.2.2 D hD

end MoriFiberSpace
end SchemeWeilDivisor

/-! ### Witnesses (under standard Lean axioms) -/

section Witnesses

private lemma spec_over_self_eq_id (k : Type u) [Field k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
  simp [Algebra.algebraMap_self]

/-- Over any commutative ring $R$, $\mathbb{P}^1_R \to \mathrm{Spec}\,R$ is projective. -/
theorem isProjective_projectiveLine (R : Type u) [CommRing R] :
    AlgebraicGeometry.IsProjective (projectiveLine R ↘ Spec (.of R)) :=
  ⟨⟨⟨tilde (R := .of R) (ModuleCat.of R (Fin 2 → R)), inferInstance⟩,
    ModuleCat.isFiniteType_tilde (R := .of R) (M := ModuleCat.of R (Fin 2 → R)),
    (Scheme.projectiveBundleSpecModuleIso R (Fin 2 → R)).inv, inferInstance,
    Scheme.projectiveBundleSpecModuleIso_inv_toBase R (Fin 2 → R)⟩⟩

private instance instUniqueFactorizationMonoidStalkP1 (k : Type u) [Field k]
    (x : projectiveLine k) : UniqueFactorizationMonoid ((projectiveLine k).presheaf.stalk x) := by
  have hx : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
      Set.range (projectiveLine.polynomialChartι k 1) := by
    rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
  have hpir : ∀ (i : Fin 2) (y : Spec (.of (Polynomial k))),
      projectiveLine.polynomialChartι k i y = x →
      IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := fun i y hy ↦ by
    subst hy; have : y.asIdeal.IsPrime := y.isPrime
    let e₁ := (Spec.stalkIso (.of (Polynomial k)) y).commRingCatIsoToRingEquiv
    have : IsPrincipalIdealRing ((Spec (.of (Polynomial k))).presheaf.stalk y) :=
      IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
    let e₂ := (asIso ((projectiveLine.polynomialChartι k i).stalkMap y)).commRingCatIsoToRingEquiv
    exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
  have : IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) :=
    hx.elim (fun ⟨y, hy⟩ ↦ hpir 0 y hy) (fun ⟨y, hy⟩ ↦ hpir 1 y hy)
  infer_instance

private lemma projectiveLine_lineBundleClass_eq_of_eulerDegree (k : Type u) [Field k]
    {L₁ L₂ : LineBundleClass (projectiveLine k)} (h : L₁.eulerDegree k = L₂.eulerDegree k) :
    L₁ = L₂ := by
  apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
  have := isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine k) k
  have : Fact (∀ y : projectiveLine k, Order.coheight y ≤ 1) :=
    ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, h]

private lemma relativeDegree_projectiveLineCanonicalDivisor (k : Type u) [Field k] :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
      (projectiveLineCanonicalDivisor k) = -2 := by
  have hres : (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
    have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
      (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
    have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 :=
      by rw [projectiveLineCodimOneEquivPlace_infinity]; exact Place.degree_infty k
    have h3 := projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k); omega
  rw [projectiveLineCanonicalDivisor_def, map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint, hres]
  norm_num

private lemma mem_principalSpan_of_relativeDegree_eq_zero (k : Type u) [Field k]
    {W : SchemeWeilDivisor (projectiveLine k)}
    (hdeg : SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) W = 0) :
    WeilDivisor.toRealWeilDivisor W ∈
      SchemeRealWeilDivisor.principalSpan (X := projectiveLine k) := by
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial W
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = W := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  obtain ⟨g, hg⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp <|
    projectiveLine_lineBundleClass_eq_of_eulerDegree k <| by
      rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
        (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
        Scheme.CartierDivisor.relativeDegree_apply, hC, hdeg, LineBundleClass.eulerDegree_one]
  rw [show W = (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
      (Additive.ofMul g) by
    rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g),
      toMul_ofMul, hg, hC]]
  exact Submodule.subset_span ⟨Additive.ofMul g, rfl⟩

private lemma exists_rLinearEquiv_zero_projectiveLine (k : Type u) [Field k]
    (D : SchemeRealWeilDivisor (projectiveLine k)) :
    ∃ c : ℝ, (D - c • WeilDivisor.toRealWeilDivisor
      (projectiveLineCanonicalDivisor k)).IsRLinearEquiv 0 := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [show D₁ + D₂ - (c₁ + c₂) • WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)
      = (D₁ - c₁ • WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)) +
        (D₂ - c₂ • WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)) by
      rw [add_smul]; abel]
    simpa using hc₁.add hc₂
  | single x r =>
    let d : ℤ := SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
      (WeilDivisor.ofPoint x)
    let W : SchemeWeilDivisor (projectiveLine k) :=
      (2 : ℤ) • WeilDivisor.ofPoint x + d • projectiveLineCanonicalDivisor k
    have hdegW : SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) W = 0 := by
      dsimp only [W, d]
      rw [map_add, map_zsmul, map_zsmul, relativeDegree_projectiveLineCanonicalDivisor k]; ring
    refine ⟨-(r * (d : ℝ)) / 2, ?_⟩
    rw [SchemeRealWeilDivisor.isRLinearEquiv_iff, sub_zero]
    have h1 : WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) = Finsupp.single x (1 : ℝ) := by
      rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
        WeilDivisor.toRatWeilDivisor_ofPoint]
      exact (RatWeilDivisor.toRealWeilDivisor_single x 1).trans (by simp)
    rw [← show (r / 2) • WeilDivisor.toRealWeilDivisor W = Finsupp.single x r -
        (-(r * (d : ℝ)) / 2) • WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) by
      dsimp only [W]
      rw [map_add, map_zsmul, map_zsmul, h1, smul_add, ← Int.cast_smul_eq_zsmul ℝ,
        ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        show r / 2 * (2 : ℤ) = r by push_cast; ring,
        show r / 2 * (d : ℝ) = -(-(r * (d : ℝ)) / 2) by ring, neg_smul, ← sub_eq_add_neg]]
    exact Submodule.smul_mem _ (r / 2) (mem_principalSpan_of_relativeDegree_eq_zero k hdegW)

/-- **standard Lean axioms Witness 1**: over any field $k$, $\mathbb{P}^1_k \to
\mathrm{Spec}\,k$ is a Mori
fiber space for $(K_{\mathbb{P}^1_k}, 0)$. -/
theorem isMoriFiberSpace_projectiveLine (k : Type u) [Field k] :
    SchemeWeilDivisor.IsMoriFiberSpace k (projectiveLineCanonicalDivisor k) 0
      (projectiveLine k ↘ Spec (.of k)) := by
  have hamp_anti : SchemeRealWeilDivisor.IsRAmple
      (-(WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + 0)) := by
    rw [add_zero]
    have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
      (-projectiveLineCanonicalDivisor k)
    let C := hP.cartierDivisorOfIsNormalScheme
    have hC : C.toWeilDivisor = -projectiveLineCanonicalDivisor k :=
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
    have hcls : C.toLineBundleClass = LineBundleClass.mk
        (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 2,
          inferInstance⟩ : InvertibleSheaf (projectiveLine k)) :=
      projectiveLine_lineBundleClass_eq_of_eulerDegree k <| by
        rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
          (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
          Scheme.CartierDivisor.relativeDegree_apply, hC, map_neg,
          relativeDegree_projectiveLineCanonicalDivisor k, LineBundleClass.eulerDegree_mk,
          projectiveLine.eulerDegree_twistingSheaf]; norm_num
    rw [show -(WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)) =
      WeilDivisor.toRealWeilDivisor C.toWeilDivisor by rw [hC, map_neg]]
    exact SchemeRealWeilDivisor.isRAmple_of_isAmple
      (hcls ▸ projectiveLine.isAmple_twistingSheaf_of_pos k (by norm_num))
  refine ⟨⟨by rw [spec_over_self_eq_id, Category.comp_id]⟩, isProjective_projectiveLine k,
    inferInstance, isQFactorial_projectiveLine k,
    isCanonicalDivisor_projectiveLineCanonicalDivisor k, le_rfl,
    (SchemeRealWeilDivisor.isRelRAmple_over_spec_iff k _).mpr hamp_anti, fun D _ ↦ ?_⟩
  rw [add_zero]; obtain ⟨c, hc⟩ := exists_rLinearEquiv_zero_projectiveLine k D
  have hneg : (-(D - c • WeilDivisor.toRealWeilDivisor
      (projectiveLineCanonicalDivisor k))).IsRLinearEquiv 0 := by simpa using hc.smul (-1 : ℝ)
  exact ⟨c, (SchemeRealWeilDivisor.isRelRNumericallyTrivial_over_spec_iff k _).mpr
    ⟨hc.isRNef_iff.mpr SchemeRealWeilDivisor.isRNef_zero,
      hneg.isRNef_iff.mpr SchemeRealWeilDivisor.isRNef_zero⟩⟩

/-- **standard Lean axioms Witness 2 (Negative Mori Fiber Space)**: over any field $k$,
$\mathrm{id}_{\mathrm{Spec}\,k}$ is not a Mori fiber space for any $(K, \Delta)$. -/
theorem not_isMoriFiberSpace_id_spec (k : Type u) [Field k]
    (K : SchemeWeilDivisor (Spec (.of k))) (Δ : SchemeRealWeilDivisor (Spec (.of k))) :
    ¬ SchemeWeilDivisor.IsMoriFiberSpace k K Δ (𝟙 (Spec (.of k))) :=
  fun h ↦ h.isFiberContraction.not_isBirational inferInstance

/-- **standard Lean axioms Witness 3 (Relative Base-Point-Freeness on $\mathrm{Spec}\,k$)**:
every Cartier
divisor on $\mathrm{Spec}\,k$ is relatively base-point-free over $\mathrm{Spec}\,k$. -/
theorem isRelBasePointFree_spec_self (k : Type u) [Field k]
    (C : Scheme.CartierDivisor (Spec (.of k))) :
    C.IsRelBasePointFree (Spec (.of k) ↘ Spec (.of k)) := by
  rw [spec_over_self_eq_id]
  exact Scheme.CartierDivisor.IsRelBasePointFree.of_isIso (𝟙 (Spec (.of k))) C

end Witnesses

end

end TauCeti.AlgebraicGeometry
