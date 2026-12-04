module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback

import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Finite.FlatDegree

/-!
# Finite Norm Pushforward and the Finite Flat Push-Pull Formula for Weil Divisors

Along finite surjective morphisms over a field and finite flat morphisms between normal Noetherian
integral schemes, residue-weighted Weil divisor pushforward interacts compatibly with function-field
norms, Chow pushforward, and ramified pullback:

1. **Finite norm pushforward and Chow compatibility**: for a finite surjective morphism
   $f : X \to Y$ over $\mathrm{Spec}(\kappa)$ between Noetherian integral schemes locally of finite
   type over a field $\kappa$, $f$ preserves specialization coheight (mapping $X^{(1)}$ into
   $Y^{(1)}$) with positive residue degrees $[\kappa(x) : \kappa(f(x))] > 0$, commutes with
   extension to algebraic cycles, and satisfies Fulton's norm identity
   $f_*(\mathrm{div}_X(r)) = \mathrm{div}_Y(\mathrm{N}_{K(X)/K(Y)}(r))$ for every
   $r \in K(X)^\times$. Consequently $f_*$ descends functorially to
   $\mathrm{Cl}(X) \to \mathrm{Cl}(Y)$ compatibly with $\mathrm{Cl} \cong \mathrm{CH}_{\dim - 1}$
   and `ChowGroup.finitePushforward`.
2. **Finite flat push-pull formula**: any finite flat morphism $f : X \to Y$ between integral
   schemes is automatically dominant and surjective of constant positive flat rank
   $\deg(f) = [K(X) : f^* K(Y)] > 0$. When $X$ is Noetherian, summing $e_x(f)\,[\kappa(x) :
   \kappa(y)]$ over $f_{(1)}^{-1}(y)$ recovers $\deg(f)$ for every $y \in Y^{(1)}$, yielding
   $f_*(f^* D) = \deg(f) \cdot D$ on $\mathrm{Div}(Y)$, $f_*(f^* c) = \deg(f) \cdot c$ on
   $\mathrm{Cl}(Y)$, $\deg(f)$-torsion of $\ker(f^*)$, and split injectivity of
   $\mathbb{Q} \otimes_{\mathbb{Z}} f^* : \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cl}(Y) \to
   \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cl}(X)$.
3. **Concrete ramified `[Nontrivial]` witness**: the squaring morphism
   $\pi_{\mathrm{sq}} : \mathrm{Spec}\,\mathbb{Q}[X] \to \mathrm{Spec}\,\mathbb{Q}[X]$
   ($X \mapsto X^2$) over $\mathrm{Spec}\,\mathbb{Q}$ is finite, flat, and surjective of degree $2$
   with ramification index $e_{(X)}(\pi_{\mathrm{sq}}) = 2 > 1$, satisfying
   $\pi_{\mathrm{sq}}^*([(X)]) = 2\,[(X)]$ and
   $(\pi_{\mathrm{sq}})_*(\pi_{\mathrm{sq}}^*([(X)])) = 2\,[(X)]$.

## Main declarations

- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.coheight_map_eq_one`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.residueDegree_pos_of_isFinite`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toAlgebraicCycle_pushforward`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.pushforward_principalDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finiteClassGroupPushforward`,
  `SchemeWeilDivisor.classGroupEquivChowGroup_finiteClassGroupPushforward`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.functionFieldDegree`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finrank_eq_functionFieldDegree_and_pos`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.instSurjectiveOfIsFiniteOfFlat`,
  `SchemeWeilDivisor.sum_ramificationIdxAt_mul_residueDegree_eq_functionFieldDegree`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.pushforward_ramifiedPullback`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finiteClassGroupPushforward_flatClassGroupPullback`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.nsmul_eq_zero_of_mem_ker_flatClassGroupPullback`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.rationalClassGroupPushforwardRetraction`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.splitInjective_lTensor_flatClassGroupPullback`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.specPolySq`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.originCodimOneSpecPoly`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ramificationIdxAt_specPolySq_origin`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ramifiedPullback_specPolySq_origin`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.exists_nontrivial_ramified_push_pull_witness_rat`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits Opposite Order Topology TopologicalSpace
open scoped Polynomial TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

namespace SchemeWeilDivisor

/-! ### Part 1: Finite Norm Pushforward and Chow Compatibility over a Field -/

section FinitePushforwardCoheight

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}}
  [IsIntegral X] [IsIntegral Y] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

include κ in
/-- Along a finite surjective morphism $f : X \to Y$ between integral schemes with $Y$ locally of
finite type over $\mathrm{Spec}(\kappa)$, $f$ preserves specialization coheight at every point. -/
theorem coheight_apply_eq_of_isFinite_surjective (f : X ⟶ Y)
    [IsFinite f] [Surjective f] (x : X) :
    coheight (f x) = coheight x := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  exact f.coheight_apply_eq κ (Y ↘ Spec (.of κ)) x

include κ in
/-- **Codimension-one preservation.** Along a finite surjective morphism $f : X \to Y$ between
integral schemes with $Y$ locally of finite type over $\mathrm{Spec}(\kappa)$, every
codimension-one point $x \in X^{(1)}$ maps to a codimension-one point $f(x) \in Y^{(1)}$. -/
theorem coheight_map_eq_one (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (x : X) (hx : coheight x = 1) : coheight (f x) = 1 :=
  (coheight_apply_eq_of_isFinite_surjective κ f x).trans hx

end FinitePushforwardCoheight

/-- Along any finite morphism $f : W \to V$, every point $x \in W$ has positive residue degree
$[\kappa(x) : \kappa(f(x))] > 0$. -/
theorem residueDegree_pos_of_isFinite {W V : Scheme.{u}} (f : W ⟶ V) [IsFinite f] (x : W) :
    0 < f.residueDegree x :=
  (f.residueDegree_pos_iff x).mpr (f.finite_residueField x)

section FinitePushforwardOverField

variable (κ : Type u) [Field κ] {X Y Z : Scheme.{u}}
  [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  [AlgebraicGeometry.IsNoetherian Z]
  [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))] [Scheme.Over Z (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Z ↘ Spec (.of κ))]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- **Compatibility of Weil pushforward with algebraic-cycle pushforward.** Along a finite
surjective morphism $f : X \to Y$ over $\mathrm{Spec}(\kappa)$ between integral schemes locally of
finite type over $\mathrm{Spec}(\kappa)$, extending $f_*(D)$ to an algebraic cycle agrees with
height-weighted cycle pushforward `AlgebraicCycle.map f Order.height Order.height`. -/
theorem toAlgebraicCycle_pushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f]
    [Surjective f] (D : SchemeWeilDivisor X) :
    toAlgebraicCycle (pushforward f (coheight_map_eq_one κ f) D) =
      AlgebraicCycle.map f Order.height Order.height (toAlgebraicCycle D) := by
  classical
  ext y
  rw [AlgebraicCycle.map_height_apply κ f]
  have hfin : (f ⁻¹' {y}).Finite := f.finite_preimage_singleton y
  by_cases hy : coheight y = 1
  · let y₁ : CodimensionOnePoint Y := ⟨y, hy⟩
    change toAlgebraicCycle (pushforward f (coheight_map_eq_one κ f) D) y₁.1 = _
    rw [toAlgebraicCycle_apply]
    change WeilDivisor.coeff (pushforward f (coheight_map_eq_one κ f) D) y₁ = _
    rw [coeff_pushforward, finsum_mem_eq_finite_toFinset_sum _ hfin]
    symm
    refine Finset.sum_bij_ne_zero (fun x hx _ ↦ ⟨x, ?_⟩) (fun x hx hne ↦ ?_)
      (fun _ _ _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx hne ↦ ?_) (fun x hx _ ↦ ?_)
    · have hfx : f x = y := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin.mem_toFinset.mp hx))
      rw [← coheight_apply_eq_of_isFinite_surjective κ f x, hfx]
      exact hy
    · have hfx : f x = y := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin.mem_toFinset.mp hx))
      have hx1 : coheight x = 1 := by
        rw [← coheight_apply_eq_of_isFinite_surjective κ f x, hfx]; exact hy
      have hDx : D ⟨x, hx1⟩ ≠ 0 := fun h0 ↦ hne <| by
        change toAlgebraicCycle D (⟨x, hx1⟩ : CodimensionOnePoint X).1 * _ = 0
        rw [toAlgebraicCycle_apply, h0, zero_mul]
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hDx, hfx⟩
    · obtain ⟨_, hfx⟩ := Finset.mem_filter.mp hx
      refine ⟨x.1, hfin.mem_toFinset.mpr hfx, ?_, Subtype.ext rfl⟩
      rw [toAlgebraicCycle_apply]
      intro hmul
      exact hne (by rw [mul_comm]; exact hmul)
    · have hfx : f x = y := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin.mem_toFinset.mp hx))
      have hx1 : coheight x = 1 := by
        rw [← coheight_apply_eq_of_isFinite_surjective κ f x, hfx]; exact hy
      change toAlgebraicCycle D (⟨x, hx1⟩ : CodimensionOnePoint X).1 * (f.residueDegree x : ℤ) = _
      rw [toAlgebraicCycle_apply, mul_comm]
      rfl
  · rw [toAlgebraicCycle_apply_of_coheight_ne_one _ y hy]
    symm
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hfx : f x = y := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
    have hx_ne : coheight x ≠ 1 := by
      rw [← coheight_apply_eq_of_isFinite_surjective κ f x, hfx]; exact hy
    rw [toAlgebraicCycle_apply_of_coheight_ne_one D x hx_ne, zero_mul]

/-- **Fulton's norm identity for Weil divisors.** Along a finite surjective morphism $f : X \to Y$
over $\mathrm{Spec}(\kappa)$ between Noetherian integral schemes locally of finite type over
$\mathrm{Spec}(\kappa)$, for every $r \in K(X)^\times$,
$f_*(\mathrm{div}_X(r)) = \mathrm{div}_Y(\mathrm{N}_{K(X)/K(Y)}(r))$. -/
theorem pushforward_principalDivisor (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f]
    [Surjective f] (r : X.functionFieldˣ) :
    pushforward f (coheight_map_eq_one κ f)
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul r)) =
      (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
        (Additive.ofMul (f.functionFieldNorm r)) := by
  apply toAlgebraicCycle_injective
  rw [toAlgebraicCycle_pushforward κ f, AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    AlgebraicCycle.toAlgebraicCycle_principalDivisor]
  exact f.map_height_div_eq_div_functionFieldNorm κ r

/-- Additive-unit variant of `pushforward_principalDivisor`. -/
theorem pushforward_principalDivisor_additive (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f]
    [Surjective f] (g : Additive X.functionFieldˣ) :
    pushforward f (coheight_map_eq_one κ f)
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) =
      (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
        (Additive.ofMul (f.functionFieldNorm (Additive.toMul g))) :=
  pushforward_principalDivisor κ f (Additive.toMul g)

/-- **Finite norm pushforward on Weil divisor class groups** $f_* : \mathrm{Cl}(X) \to
\mathrm{Cl}(Y)$ along a finite surjective morphism over $\mathrm{Spec}(\kappa)$. -/
def finiteClassGroupPushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f]
    [Surjective f] :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme X)
    ((WeilDivisor.OrderSystem.ofScheme Y).divisorClass.comp
      (pushforward f (coheight_map_eq_one κ f)))
    fun g ↦ by
      rw [AddMonoidHom.comp_apply, pushforward_principalDivisor_additive κ f g,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Definitional unfolding of `SchemeWeilDivisor.finiteClassGroupPushforward`. -/
theorem finiteClassGroupPushforward_def (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f]
    [Surjective f] :
    finiteClassGroupPushforward κ f =
      WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme X)
        ((WeilDivisor.OrderSystem.ofScheme Y).divisorClass.comp
          (pushforward f (coheight_map_eq_one κ f)))
        (fun g ↦ by
          rw [AddMonoidHom.comp_apply, pushforward_principalDivisor_additive κ f g,
            WeilDivisor.OrderSystem.divisorClass_principalDivisor]) := rfl

/-- Evaluation of `finiteClassGroupPushforward` on the divisor class of a Weil divisor `D`. -/
@[simp, grind =]
theorem finiteClassGroupPushforward_divisorClass (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))]
    [IsFinite f] [Surjective f] (D : SchemeWeilDivisor X) :
    finiteClassGroupPushforward κ f ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme Y).divisorClass
        (pushforward f (coheight_map_eq_one κ f) D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

/-- Identity functoriality of `finiteClassGroupPushforward`. -/
@[simp, grind =]
theorem finiteClassGroupPushforward_id :
    finiteClassGroupPushforward κ (𝟙 X) =
      AddMonoidHom.id (WeilDivisor.OrderSystem.ofScheme X).ClassGroup := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  simp

/-- Composition functoriality $(g \circ f)_* = g_* \circ f_*$ of `finiteClassGroupPushforward`. -/
@[simp, grind =]
theorem finiteClassGroupPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of κ))] [Scheme.Hom.IsOver g (Spec (.of κ))]
    [IsFinite f] [IsFinite g] [Surjective f] [Surjective g] :
    finiteClassGroupPushforward κ (f ≫ g) =
      (finiteClassGroupPushforward κ g).comp (finiteClassGroupPushforward κ f) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [finiteClassGroupPushforward_divisorClass, AddMonoidHom.comp_apply,
    finiteClassGroupPushforward_divisorClass, finiteClassGroupPushforward_divisorClass,
    pushforward_comp f g (coheight_map_eq_one κ f) (coheight_map_eq_one κ g),
    AddMonoidHom.comp_apply]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- Along a finite surjective morphism $f : X \to Y$ over $\mathrm{Spec}(\kappa)$, $X$ and $Y$ have
the same Krull dimension. -/
theorem topologicalKrullDim_eq_of_isFinite_surjective (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have h1 := coheight_add_height_eq_topologicalKrullDim κ (genericPoint X)
  have h2 := coheight_add_height_eq_topologicalKrullDim κ (f (genericPoint X))
  have hdeg : f.residueDegree (genericPoint X) ≠ 0 :=
    (residueDegree_pos_of_isFinite f (genericPoint X)).ne'
  rw [coheight_apply_eq_of_isFinite_surjective κ f,
    height_apply_eq_height_of_residueDegree_ne_zero κ f hdeg] at h2
  exact h1.symm.trans h2

/-- **Compatibility of `finiteClassGroupPushforward` with `Chow.classGroupEquivChowGroup` and
`Chow.ChowGroup.finitePushforward`.** Under $\mathrm{Cl} \cong \mathrm{CH}_{n-1}$, finite Weil
divisor pushforward commutes with finite Chow pushforward. -/
theorem classGroupEquivChowGroup_finiteClassGroupPushforward (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Surjective f]
    {n : ℕ} (hnY : topologicalKrullDim Y = n)
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    Chow.classGroupEquivChowGroup κ hnY (finiteClassGroupPushforward κ f c) =
      Chow.ChowGroup.finitePushforward κ f
        (Chow.classGroupEquivChowGroup κ
          ((topologicalKrullDim_eq_of_isFinite_surjective κ f).trans hnY) c) := by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [finiteClassGroupPushforward_divisorClass,
    Chow.classGroupEquivChowGroup_divisorClass,
    Chow.classGroupEquivChowGroup_divisorClass,
    Chow.ChowGroup.finitePushforward_cycleClass]
  congr 1
  apply Subtype.ext
  rw [Chow.coe_weilDivisorEquivCyclesOfDimension_apply,
    Chow.coe_cyclesMap (k := κ) f,
    Chow.coe_weilDivisorEquivCyclesOfDimension_apply,
    toAlgebraicCycle_pushforward κ f]

end FinitePushforwardOverField

/-! ### Part 2: Finite Flat Push-Pull Formula at Natural Generality -/

section FiniteFlatPushPull

/-- At every point $x \in W$ of a locally quasi-finite morphism $f : W \to V$ (in particular any
finite morphism), $x$ is specialization-maximal in its fiber $f^{-1}(f(x))$ and therefore
`f.fiberMultiplicity x = f.ramificationIdxAt x`. -/
theorem fiberMultiplicity_eq_ramificationIdxAt_of_locallyQuasiFinite
    {W V : Scheme.{u}} (f : W ⟶ V) [LocallyQuasiFinite f] (x : W) :
    f.fiberMultiplicity x = f.ramificationIdxAt x := by
  refine f.fiberMultiplicity_eq_ramificationIdxAt_of_maximal ⟨rfl, fun z hfz hxz ↦ ?_⟩
  let _ : DiscreteTopology (f ⁻¹' {f x}) :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton (f x))
  have hmem : (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ ({⟨z, hfz⟩} : Set (f ⁻¹' {f x})) :=
    (isClosed_discrete _).closure_subset_iff.mpr (Set.Subset.refl _)
      (specializes_iff_mem_closure.mp
        (Topology.IsEmbedding.subtypeVal.specializes_iff.mp (Scheme.le_iff_specializes.mp hxz)))
  exact le_of_eq (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)).symm

section IntegralFiniteFlat

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The generic-fiber function-field extension degree $\deg(f) := [K(X) : f^* K(Y)] \in \mathbb{N}$
of a dominant morphism $f : X \to Y$ of integral schemes. -/
def functionFieldDegree (f : X ⟶ Y) [IsDominant f] : ℕ :=
  Module.finrank f.functionFieldMap.hom.fieldRange X.functionField

/-- Definitional unfolding of `SchemeWeilDivisor.functionFieldDegree`. -/
theorem functionFieldDegree_def (f : X ⟶ Y) [IsDominant f] :
    functionFieldDegree f =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := rfl

/-- The generic-fiber degree of the identity morphism $\mathrm{id}_X$ equals $1$. -/
@[simp, grind =]
theorem functionFieldDegree_id : functionFieldDegree (𝟙 X) = 1 := by
  rw [functionFieldDegree_def]
  have htop : (Scheme.Hom.functionFieldMap (𝟙 X)).hom.fieldRange = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
    exact ⟨x, by simp⟩
  let e : X.functionField ≃ₗ[(Scheme.Hom.functionFieldMap (𝟙 X)).hom.fieldRange]
      (Scheme.Hom.functionFieldMap (𝟙 X)).hom.fieldRange :=
    { toFun := fun x ↦ ⟨x, htop.symm ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_self _)

/-- Along any finite flat morphism $f : X \to Y$ between integral schemes, the flat rank at every
target point $y \in Y$ equals `functionFieldDegree f` and is strictly positive. -/
theorem finrank_eq_functionFieldDegree_and_pos (f : X ⟶ Y) [IsFinite f] [Flat f] :
    (∀ y : Y, f.finrank y = functionFieldDegree f) ∧ 0 < functionFieldDegree f := by
  have hconst : ∀ y : Y, f.finrank y = functionFieldDegree f := fun y ↦
    f.finrank_eq_finrank_fieldRange_functionFieldMap y
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have h1 : 1 ≤ f.finrank (f x₀) := f.one_le_finrank_map x₀
  rw [hconst (f x₀)] at h1
  exact ⟨hconst, Nat.pos_of_ne_zero (by omega)⟩

/-- Every finite flat morphism $f : X \to Y$ between integral schemes is automatically surjective:
its constant flat rank $\deg(f) \ge 1$ forces every schematic fiber $f^{-1}(y)$ to be nonempty. -/
instance instSurjectiveOfIsFiniteOfFlat (f : X ⟶ Y) [IsFinite f] [Flat f] : Surjective f := ⟨by
  intro y
  obtain ⟨hconst, hpos⟩ := finrank_eq_functionFieldDegree_and_pos f
  by_contra hno
  push Not at hno
  have hsum := f.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank y
  have hemp : f ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hno x hx
  rw [hemp, finsum_mem_empty, hconst y] at hsum
  exact hpos.ne hsum⟩

end IntegralFiniteFlat

/-- Along any finite dominant morphism $f : X \to Y$ from an integral scheme to a normal scheme
(in particular any finite flat morphism between normal integral schemes), $f$ sends codimension-one
points to codimension-one points. -/
theorem coheight_map_eq_one_of_isFinite_normal {X Y : Scheme.{u}} [IsIntegral X] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (x : X) (hx : coheight x = 1) :
    coheight (f x) = 1 :=
  f.coheight_apply_eq_one_of_coheight_eq_one x hx

section NoetherianSourceFiniteFlat

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]

/-- **Fiberwise degree identity in codimension one.** For any finite flat morphism $f : X \to Y$
between integral schemes with $X$ Noetherian and every codimension-one point $y \in Y^{(1)}$,
$\sum_{x \in f_{(1)}^{-1}(y)} e_x(f)\,[\kappa(x) : \kappa(y)] = [K(X) : f^* K(Y)]$. -/
theorem sum_ramificationIdxAt_mul_residueDegree_eq_functionFieldDegree
    (f : X ⟶ Y) [IsFinite f] [Flat f] (y : CodimensionOnePoint Y) :
    ∑ x ∈ (finite_codimOneFiber f y).toFinset,
      f.ramificationIdxAt x.1 * f.residueDegree x.1 = functionFieldDegree f := by
  have hfin_pre : (f ⁻¹' {y.1}).Finite := f.finite_preimage_singleton y.1
  have hsum := f.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank y.1
  rw [(finrank_eq_functionFieldDegree_and_pos f).1 y.1,
    finsum_mem_eq_finite_toFinset_sum _ hfin_pre] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · exact hfin_pre.mem_toFinset.mpr ((finite_codimOneFiber f y).mem_toFinset.mp hx)
  · have hfx : f x = y.1 := hfin_pre.mem_toFinset.mp hx
    have hx1 : coheight x = 1 := f.coheight_eq_one_of_coheight_apply_eq_one x (hfx ▸ y.2)
    exact ⟨⟨x, hx1⟩, (finite_codimOneFiber f y).mem_toFinset.mpr hfx, rfl⟩
  · rw [fiberMultiplicity_eq_ramificationIdxAt_of_locallyQuasiFinite f x.1]

/-- **Finite flat push-pull formula on Weil divisors:** for any finite flat morphism $f : X \to Y$
between integral schemes with $X$ Noetherian preserving codimension-one points (automatic when $Y$
is normal or locally of finite type over a field), $f_*(f^* D) = [K(X) : f^* K(Y)] \cdot D$ for
every $D \in \mathrm{Div}(Y)$. -/
theorem pushforward_ramifiedPullback (f : X ⟶ Y) [IsFinite f] [Flat f]
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (D : SchemeWeilDivisor Y) :
    pushforward f hf (ramifiedPullback f D) = functionFieldDegree f • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
  | single y n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul,
        ramifiedPullback_ofPoint, map_sum]
      have hterm : ∀ x ∈ (finite_codimOneFiber f y).toFinset,
          pushforward f hf ((f.ramificationIdxAt x.1 : ℤ) • WeilDivisor.ofPoint x) =
            ((f.ramificationIdxAt x.1 * f.residueDegree x.1 : ℕ) : ℤ) •
              WeilDivisor.ofPoint y := by
        intro x hx
        have hxy : ⟨f x.1, hf x.1 x.2⟩ = y :=
          Subtype.ext ((finite_codimOneFiber f y).mem_toFinset.mp hx)
        rw [map_zsmul, pushforward_ofPoint, hxy, smul_smul, Nat.cast_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Nat.cast_sum,
        sum_ramificationIdxAt_mul_residueDegree_eq_functionFieldDegree f y,
        Nat.cast_smul_eq_nsmul, smul_comm]

end NoetherianSourceFiniteFlat

end FiniteFlatPushPull

section ClassGroupPushPullRetraction

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}}
  [IsIntegral X] [IsIntegral Y]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- Explicit $\mathbb{Q}$-linear left inverse
$\deg(f)^{-1} (f_* \otimes \mathrm{id}_{\mathbb{Q}})$ to
$\mathrm{id}_{\mathbb{Q}} \otimes f^* : \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cl}(Y) \to
\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cl}(X)$. -/
def rationalClassGroupPushforwardRetraction
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f] :
    (ℚ ⊗[ℤ] (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) →ₗ[ℚ]
      (ℚ ⊗[ℤ] (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup) :=
  ((functionFieldDegree f : ℚ)⁻¹) •
    LinearMap.baseChange ℚ (finiteClassGroupPushforward κ f).toIntLinearMap

/-- Definitional unfolding of `rationalClassGroupPushforwardRetraction`. -/
theorem rationalClassGroupPushforwardRetraction_def
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f] :
    rationalClassGroupPushforwardRetraction κ f =
      ((functionFieldDegree f : ℚ)⁻¹) •
        LinearMap.baseChange ℚ (finiteClassGroupPushforward κ f).toIntLinearMap := rfl

/-- Evaluation of `rationalClassGroupPushforwardRetraction` on a pure tensor $q \otimes c$. -/
@[simp, grind =]
theorem rationalClassGroupPushforwardRetraction_tmul
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f]
    (q : ℚ) (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    rationalClassGroupPushforwardRetraction κ f (q ⊗ₜ[ℤ] c) =
      ((functionFieldDegree f : ℚ)⁻¹ * q) ⊗ₜ[ℤ] finiteClassGroupPushforward κ f c := by
  rw [rationalClassGroupPushforwardRetraction_def, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, TensorProduct.smul_tmul',
    smul_eq_mul]

end ClassGroupPushPullRetraction

section ClassGroupPushPullOverField

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}}
  [IsIntegral X] [IsIntegral Y]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  [IsNormalScheme X] [IsNormalScheme Y]
  [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- **Class-group push-pull formula:** for a finite flat morphism $f : X \to Y$ over
$\mathrm{Spec}(\kappa)$ between Noetherian normal integral schemes locally of finite type over
$\mathrm{Spec}(\kappa)$, $f_*(f^* c) = [K(X) : f^* K(Y)] \cdot c$ for every
$c \in \mathrm{Cl}(Y)$. -/
theorem finiteClassGroupPushforward_flatClassGroupPullback
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f]
    (c : (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup) :
    finiteClassGroupPushforward κ f (flatClassGroupPullback f c) =
      functionFieldDegree f • c := by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme Y).divisorClass_surjective c
  rw [flatClassGroupPullback_divisorClass, finiteClassGroupPushforward_divisorClass,
    pushforward_ramifiedPullback f (coheight_map_eq_one κ f) D, map_nsmul]

/-- **Kernel torsion bound:** every class $c \in \ker(f^* : \mathrm{Cl}(Y) \to \mathrm{Cl}(X))$ is
annihilated by $\deg(f) = [K(X) : f^* K(Y)] > 0$. -/
theorem nsmul_eq_zero_of_mem_ker_flatClassGroupPullback
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f]
    {c : (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup}
    (hc : c ∈ (flatClassGroupPullback f).ker) :
    functionFieldDegree f • c = 0 := by
  rw [← finiteClassGroupPushforward_flatClassGroupPullback κ f c,
    AddMonoidHom.mem_ker.mp hc, map_zero]

/-- **Split injectivity of $\mathbb{Q} \otimes_{\mathbb{Z}} f^*$ on Weil divisor class groups.**
Along a finite flat morphism $f : X \to Y$ over $\mathrm{Spec}(\kappa)$ between Noetherian normal
integral schemes locally of finite type over $\mathrm{Spec}(\kappa)$,
`rationalClassGroupPushforwardRetraction κ f` is a $\mathbb{Q}$-linear left inverse to
`LinearMap.baseChange ℚ (flatClassGroupPullback f).toIntLinearMap`. -/
theorem rationalClassGroupPushforwardRetraction_comp_baseChange
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f] :
    (rationalClassGroupPushforwardRetraction κ f).comp
        (LinearMap.baseChange ℚ (flatClassGroupPullback f).toIntLinearMap) =
      LinearMap.id := by
  have hdeg_ne : (functionFieldDegree f : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_eq_functionFieldDegree_and_pos f).2.ne'
  ext c
  simp only [rationalClassGroupPushforwardRetraction_def, LinearMap.comp_apply,
    LinearMap.coe_smul, Pi.smul_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, finiteClassGroupPushforward_flatClassGroupPullback,
    LinearMap.id_coe, id_eq]
  have hsmul : (1 : ℚ) ⊗ₜ[ℤ] (functionFieldDegree f • c) =
      (functionFieldDegree f : ℚ) ⊗ₜ[ℤ] c := by
    calc (1 : ℚ) ⊗ₜ[ℤ] (functionFieldDegree f • c)
        = (TensorProduct.mk ℤ ℚ _ 1) (functionFieldDegree f • c) := rfl
      _ = functionFieldDegree f • ((1 : ℚ) ⊗ₜ[ℤ] c) := map_nsmul _ _ _
      _ = (functionFieldDegree f : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] c) :=
          (Nat.cast_smul_eq_nsmul ℚ _ _).symm
      _ = (functionFieldDegree f : ℚ) ⊗ₜ[ℤ] c := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel₀ hdeg_ne]

/-- Split injectivity stated directly in terms of `LinearMap.lTensor ℚ`: there exists an explicit
$\mathbb{Q}$-linear map $l$ with $l \circ (\mathrm{id}_{\mathbb{Q}} \otimes f^*) = \mathrm{id}$,
and `LinearMap.lTensor ℚ (flatClassGroupPullback f).toIntLinearMap` is injective. -/
theorem splitInjective_lTensor_flatClassGroupPullback
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))] [IsFinite f] [Flat f] :
    (∃ l : (ℚ ⊗[ℤ] (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) →ₗ[ℚ]
        (ℚ ⊗[ℤ] (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup),
      (l.restrictScalars ℤ).comp
          (LinearMap.lTensor ℚ (flatClassGroupPullback f).toIntLinearMap) = LinearMap.id ∧
        l.comp (LinearMap.baseChange ℚ (flatClassGroupPullback f).toIntLinearMap) =
          LinearMap.id) ∧
      Function.Injective (LinearMap.lTensor ℚ (flatClassGroupPullback f).toIntLinearMap) := by
  have hcomp := rationalClassGroupPushforwardRetraction_comp_baseChange κ f
  have hl : ((rationalClassGroupPushforwardRetraction κ f).restrictScalars ℤ).comp
      (LinearMap.lTensor ℚ (flatClassGroupPullback f).toIntLinearMap) = LinearMap.id :=
    LinearMap.ext fun z ↦ DFunLike.congr_fun hcomp z
  refine ⟨⟨rationalClassGroupPushforwardRetraction κ f, hl, hcomp⟩, ?_⟩
  exact Function.LeftInverse.injective (g := rationalClassGroupPushforwardRetraction κ f)
    fun z ↦ DFunLike.congr_fun hcomp z

end ClassGroupPushPullOverField

/-! ### Part 3: Concrete Ramified `[Nontrivial]` Witness on $\mathrm{Spec}\,\mathbb{Q}[X]$ -/

section RamifiedPolySqWitness

/-- The monic quadratic relation $T^2 - X \in k[X][T]$ presenting the squaring endomorphism
$X \mapsto X^2$ of $k[X]$. -/
def polySqRel (k : Type u) [Field k] : k[X][X] :=
  Polynomial.X ^ 2 - Polynomial.C Polynomial.X

/-- Definitional unfolding of `SchemeWeilDivisor.polySqRel`. -/
theorem polySqRel_def (k : Type u) [Field k] :
    polySqRel k = Polynomial.X ^ 2 - Polynomial.C Polynomial.X := rfl

private lemma monic_polySqRel (k : Type u) [Field k] : (polySqRel k).Monic :=
  Polynomial.monic_X_pow_sub_C Polynomial.X (by decide : 2 ≠ 0)

private lemma natDegree_polySqRel (k : Type u) [Field k] : (polySqRel k).natDegree = 2 := by
  rw [polySqRel_def, Polynomial.natDegree_X_pow_sub_C]

private lemma eval2_expand_polySqRel (k : Type u) [Field k] :
    Polynomial.eval₂ (Polynomial.expand k 2).toRingHom Polynomial.X (polySqRel k) = 0 := by
  simp [polySqRel_def]

private def adjoinPolySqRingEquiv (k : Type u) [Field k] : AdjoinRoot (polySqRel k) ≃+* k[X] := by
  let f : AdjoinRoot (polySqRel k) →+* k[X] :=
    AdjoinRoot.lift (Polynomial.expand k 2).toRingHom Polynomial.X (eval2_expand_polySqRel k)
  let g : k[X] →+* AdjoinRoot (polySqRel k) :=
    (Polynomial.aeval (AdjoinRoot.root (polySqRel k))).toRingHom
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro c
      change f (g (Polynomial.C c)) = Polynomial.C c
      rw [show g (Polynomial.C c) = algebraMap k (AdjoinRoot (polySqRel k)) c from
        Polynomial.aeval_C _ c,
        IsScalarTower.algebraMap_apply k k[X] (AdjoinRoot (polySqRel k)) c,
        AdjoinRoot.algebraMap_eq]
      change AdjoinRoot.lift (Polynomial.expand k 2).toRingHom Polynomial.X _
        (AdjoinRoot.of (polySqRel k) (Polynomial.C c)) = Polynomial.C c
      rw [AdjoinRoot.lift_of]
      exact Polynomial.expand_C 2 c
    · simp [f, g]
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro c
        change g (f (AdjoinRoot.of (polySqRel k) (Polynomial.C c))) =
          AdjoinRoot.of (polySqRel k) (Polynomial.C c)
        rw [show f (AdjoinRoot.of (polySqRel k) (Polynomial.C c)) = Polynomial.C c from
          (AdjoinRoot.lift_of _).trans (Polynomial.expand_C 2 c)]
        exact (Polynomial.aeval_C _ c).trans
          (IsScalarTower.algebraMap_apply k k[X] (AdjoinRoot (polySqRel k)) c)
      · simp only [RingHom.comp_apply, RingHom.id_apply, f, g, AdjoinRoot.lift_of,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.expand_X, map_pow,
          Polynomial.aeval_X]
        have h0 : AdjoinRoot.mk (polySqRel k) (polySqRel k) = 0 := AdjoinRoot.mk_self
        rwa [polySqRel_def, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    · simp [f, g]

private lemma adjoinPolySqRingEquiv_of (k : Type u) [Field k] (P : k[X]) :
    adjoinPolySqRingEquiv k (AdjoinRoot.of (polySqRel k) P) = Polynomial.expand k 2 P :=
  AdjoinRoot.lift_of (eval2_expand_polySqRel k)

/-- The ramified squaring morphism $\pi_{\mathrm{sq}} : \mathrm{Spec}\,k[X] \to
\mathrm{Spec}\,k[X]$ over $\mathrm{Spec}\,k$ induced by $X \mapsto X^2$. -/
def specPolySq (k : Type u) [Field k] : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom)

/-- Definitional unfolding of `SchemeWeilDivisor.specPolySq`. -/
theorem specPolySq_def (k : Type u) [Field k] :
    specPolySq k = Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom) := rfl

private lemma specPolySq_fin_flat_rank (k : Type u) [Field k] :
    IsFinite (specPolySq k) ∧ Flat (specPolySq k) ∧
      ∀ y : Spec (.of k[X]), (specPolySq k).finrank y = 2 := by
  let pb := AdjoinRoot.powerBasis' (monic_polySqRel k)
  have hdim : pb.dim = 2 := (AdjoinRoot.powerBasis'_dim _).trans (natDegree_polySqRel k)
  have : Module.Free k[X] (AdjoinRoot (polySqRel k)) := Module.Free.of_basis pb.basis
  have : Module.Finite k[X] (AdjoinRoot (polySqRel k)) := Module.Finite.of_basis pb.basis
  let π₀ : Spec (.of (AdjoinRoot (polySqRel k))) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (AdjoinRoot (polySqRel k))))
  have : IsFinite π₀ :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat π₀ :=
    (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let eComm : CommRingCat.of (AdjoinRoot (polySqRel k)) ≅ CommRingCat.of k[X] :=
    (adjoinPolySqRingEquiv k).toCommRingCatIso
  let eScheme : Spec (.of k[X]) ≅ Spec (.of (AdjoinRoot (polySqRel k))) :=
    Scheme.Spec.mapIso eComm.op
  have hfac : specPolySq k = eScheme.hom ≫ π₀ := by
    rw [specPolySq_def]
    dsimp [eScheme, π₀, eComm]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro P
    exact (adjoinPolySqRingEquiv_of k P).symm
  have hfin : IsFinite (specPolySq k) := by rw [hfac]; infer_instance
  have hflat : Flat (specPolySq k) := by rw [hfac]; infer_instance
  have hrk₀ : ∀ y : Spec (.of k[X]), π₀.finrank y = 2 := fun y ↦ by
    let p : PrimeSpectrum k[X] := y
    refine (Scheme.Hom.finrank_SpecMap_algebraMap k[X] (AdjoinRoot (polySqRel k)) p).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
      Module.finrank_eq_card_basis pb.basis, Fintype.card_fin, hdim]
    rfl
  refine ⟨hfin, hflat, fun y ↦ ?_⟩
  rw [hfac, Scheme.Hom.finrank_comp_left_of_isIso eScheme.hom π₀, hrk₀ y]

/-- `specPolySq k` is a finite morphism of schemes. -/
instance instIsFiniteSpecPolySq (k : Type u) [Field k] : IsFinite (specPolySq k) :=
  (specPolySq_fin_flat_rank k).1

/-- `specPolySq k` is a flat morphism of schemes. -/
instance instFlatSpecPolySq (k : Type u) [Field k] : Flat (specPolySq k) :=
  (specPolySq_fin_flat_rank k).2.1

/-- `specPolySq k` is a morphism over `Spec (.of k)` with respect to `specOverSpec`. -/
instance instIsOverSpecPolySq (k : Type u) [Field k] :
    (specPolySq k).IsOver (Spec (.of k)) where
  comp_over := by
    rw [specPolySq_def]
    change Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro c
    exact Polynomial.expand_C 2 c

/-- `Spec (.of k[X])` is locally of finite type over `Spec (.of k)`. -/
scoped instance instLocallyOfFiniteTypeSpecPoly (k : Type u) [Field k] :
    LocallyOfFiniteType (Spec (.of k[X]) ↘ Spec (.of k)) := by
  rw [specOverSpec_over]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- `Spec (.of k[X])` is a Noetherian scheme. -/
scoped instance instIsNoetherianSpecPoly (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (.of k[X])) := by
  have : IsLocallyNoetherian (Spec (.of k[X])) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec (.of k[X]) ↘ Spec (.of k))
  exact ⟨⟩

/-- The generic-fiber degree `functionFieldDegree (specPolySq k)` equals $2$. -/
@[simp, grind =]
theorem functionFieldDegree_specPolySq (k : Type u) [Field k] :
    functionFieldDegree (specPolySq k) = 2 := by
  have h := (finrank_eq_functionFieldDegree_and_pos (specPolySq k)).1
    (genericPoint (Spec (.of k[X])))
  exact h.symm.trans ((specPolySq_fin_flat_rank k).2.2 _)

/-- The underlying point $(X) \in \mathrm{Spec}\,k[X]$. -/
def originPointSpecPoly (k : Type u) [Field k] : Spec (.of k[X]) :=
  (⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := k))).mpr Polynomial.prime_X⟩ :
    PrimeSpectrum k[X])

/-- Definitional unfolding of `originPointSpecPoly`. -/
theorem originPointSpecPoly_def (k : Type u) [Field k] :
    originPointSpecPoly k =
      (⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := k))).mpr Polynomial.prime_X⟩ :
        PrimeSpectrum k[X]) := rfl

/-- The point $(X) \in \mathrm{Spec}\,k[X]$ has codimension one. -/
theorem coheight_originPointSpecPoly (k : Type u) [Field k] :
    coheight (originPointSpecPoly k) = 1 := by
  rw [← idealHeight_eq_coheight (.of k[X]) (originPointSpecPoly k)]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := k)))
    Polynomial.not_isUnit_X

/-- The origin point $(X) \in \mathrm{Spec}\,k[X]^{(1)}$ bundled as a `CodimensionOnePoint`. -/
def originCodimOneSpecPoly (k : Type u) [Field k] : CodimensionOnePoint (Spec (.of k[X])) :=
  ⟨originPointSpecPoly k, coheight_originPointSpecPoly k⟩

/-- Definitional unfolding of `originCodimOneSpecPoly`. -/
theorem originCodimOneSpecPoly_def (k : Type u) [Field k] :
    (originCodimOneSpecPoly k).1 = originPointSpecPoly k := rfl

private lemma preimage_specPolySq_origin (k : Type u) [Field k] :
    (specPolySq k) ⁻¹' {originPointSpecPoly k} = {originPointSpecPoly k} := by
  ext q
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hcomap : (Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom) q).asIdeal =
        Ideal.span {Polynomial.X} := by
      rw [specPolySq_def, originPointSpecPoly_def] at hq
      exact congrArg PrimeSpectrum.asIdeal hq
    have hX2 : Polynomial.X ^ 2 ∈ (q : PrimeSpectrum k[X]).asIdeal := by
      have hmem : Polynomial.X ∈
          (Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom) q).asIdeal := by
        rw [hcomap]; exact Ideal.mem_span_singleton_self _
      change Polynomial.expand k 2 Polynomial.X ∈ (q : PrimeSpectrum k[X]).asIdeal at hmem
      rwa [Polynomial.expand_X] at hmem
    have hX : Polynomial.X ∈ (q : PrimeSpectrum k[X]).asIdeal :=
      (q : PrimeSpectrum k[X]).isPrime.mem_of_pow_mem 2 hX2
    have hle : Ideal.span {Polynomial.X} ≤ (q : PrimeSpectrum k[X]).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr hX
    have hmax : (Ideal.span {Polynomial.X} : Ideal k[X]).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    exact PrimeSpectrum.ext (hmax.eq_of_le (q : PrimeSpectrum k[X]).isPrime.ne_top hle).symm
  · rintro rfl
    rw [specPolySq_def, originPointSpecPoly_def]
    apply PrimeSpectrum.ext
    ext P
    change Polynomial.expand k 2 P ∈ Ideal.span {Polynomial.X} ↔
      P ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.X_dvd_iff,
      Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_left (dvd_zero 2), Nat.zero_div]

/-- The codimension-one fiber of `specPolySq k` over $(X)$ is the singleton $\{(X)\}$. -/
@[simp, grind =]
theorem codimOneFiber_specPolySq_origin (k : Type u) [Field k] :
    codimOneFiber (specPolySq k) (originCodimOneSpecPoly k) = {originCodimOneSpecPoly k} := by
  ext x
  rw [mem_codimOneFiber_iff, Set.mem_singleton_iff, Subtype.ext_iff, originCodimOneSpecPoly_def]
  change x.1 ∈ (specPolySq k) ⁻¹' {originPointSpecPoly k} ↔ x.1 = originPointSpecPoly k
  rw [preimage_specPolySq_origin, Set.mem_singleton_iff]

/-- The residue degree of `specPolySq k` at $(X)$ equals $1$. -/
@[simp, grind =]
theorem residueDegree_specPolySq_origin (k : Type u) [Field k] :
    (specPolySq k).residueDegree (originCodimOneSpecPoly k).1 = 1 := by
  let s : Spec (.of k) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : k[X] →+* k))
  have hs_pt : s default = originPointSpecPoly k := by
    rw [originPointSpecPoly_def]
    apply PrimeSpectrum.ext
    ext P
    have hbot : (default : PrimeSpectrum k).asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal (Subsingleton.elim (default : PrimeSpectrum k) ⊥)
    change P ∈ ((default : PrimeSpectrum k).asIdeal).comap Polynomial.constantCoeff ↔
      P ∈ Ideal.span {Polynomial.X}
    rw [hbot, Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.constantCoeff_apply]
  have hs_comp : s ≫ specPolySq k = s := by
    rw [specPolySq_def]
    dsimp [s]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro P
    change Polynomial.constantCoeff (Polynomial.expand k 2 P) = Polynomial.constantCoeff P
    rw [Polynomial.constantCoeff_apply, Polynomial.constantCoeff_apply,
      Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_left (dvd_zero 2), Nat.zero_div]
  have hdeg := Scheme.Hom.residueDegree_comp s (specPolySq k) default
  rw [hs_comp, hs_pt, ← originCodimOneSpecPoly_def] at hdeg
  have hsurj : Function.Surjective (Polynomial.constantCoeff : k[X] →+* k) := fun c ↦
    ⟨Polynomial.C c, Polynomial.coeff_C_zero⟩
  have : SurjectiveOnStalks s :=
    (SurjectiveOnStalks.Spec_iff).mpr (RingHom.surjectiveOnStalks_of_surjective hsurj)
  rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks s default, mul_one] at hdeg
  exact hdeg.symm

/-- **Ramification index $2 > 1$ at the origin.** Along the squaring map
$\pi_{\mathrm{sq}} : \mathrm{Spec}\,k[X] \to \mathrm{Spec}\,k[X]$, the local stalk ramification
index at $(X)$ equals $2$. -/
@[simp, grind =]
theorem ramificationIdxAt_specPolySq_origin (k : Type u) [Field k] :
    (specPolySq k).ramificationIdxAt (originCodimOneSpecPoly k).1 = 2 := by
  have hsum := sum_ramificationIdxAt_mul_residueDegree_eq_functionFieldDegree
    (specPolySq k) (originCodimOneSpecPoly k)
  have hfinset : (finite_codimOneFiber (specPolySq k) (originCodimOneSpecPoly k)).toFinset =
      {originCodimOneSpecPoly k} := by
    ext x
    simp [codimOneFiber_specPolySq_origin]
  rw [hfinset, Finset.sum_singleton, residueDegree_specPolySq_origin, mul_one,
    functionFieldDegree_specPolySq] at hsum
  exact hsum

/-- **Ramified pullback doubles $[(X)]$.** Along $\pi_{\mathrm{sq}}$,
$\pi_{\mathrm{sq}}^*([(X)]) = 2 \cdot [(X)]$. -/
@[grind =]
theorem ramifiedPullback_specPolySq_origin (k : Type u) [Field k] :
    ramifiedPullback (specPolySq k) (WeilDivisor.ofPoint (originCodimOneSpecPoly k)) =
      (2 : ℤ) • WeilDivisor.ofPoint (originCodimOneSpecPoly k) := by
  rw [ramifiedPullback_ofPoint]
  have hfinset : (finite_codimOneFiber (specPolySq k) (originCodimOneSpecPoly k)).toFinset =
      {originCodimOneSpecPoly k} := by
    ext x
    simp [codimOneFiber_specPolySq_origin]
  rw [hfinset, Finset.sum_singleton, ramificationIdxAt_specPolySq_origin, Nat.cast_ofNat]

/-- **Concrete `[Nontrivial]` witness over $\mathbb{Q}$:** $\mathrm{Spec}\,\mathbb{Q}[X]$ and its
Weil divisor group are nontrivial, $\pi_{\mathrm{sq}} : \mathrm{Spec}\,\mathbb{Q}[X] \to
\mathrm{Spec}\,\mathbb{Q}[X]$ is finite, flat, and surjective over $\mathrm{Spec}\,\mathbb{Q}$ with
ramification index $e_{(X)}(\pi_{\mathrm{sq}}) = 2 > 1$ (whereas $e_{(X)}(\mathrm{id}) = 1$),
$\pi_{\mathrm{sq}}^*([(X)]) = 2 \cdot [(X)]$, and
$(\pi_{\mathrm{sq}})_*(\pi_{\mathrm{sq}}^*([(X)])) = 2 \cdot [(X)]$. -/
theorem exists_nontrivial_ramified_push_pull_witness_rat :
    Nontrivial (Spec (.of ℚ[X])) ∧
      Nontrivial (SchemeWeilDivisor (Spec (.of ℚ[X]))) ∧
      1 < (specPolySq ℚ).ramificationIdxAt (originCodimOneSpecPoly ℚ).1 ∧
      (specPolySq ℚ).ramificationIdxAt (originCodimOneSpecPoly ℚ).1 = 2 ∧
      ramifiedPullback (specPolySq ℚ) (WeilDivisor.ofPoint (originCodimOneSpecPoly ℚ)) =
        (2 : ℤ) • WeilDivisor.ofPoint (originCodimOneSpecPoly ℚ) ∧
      pushforward (specPolySq ℚ) (coheight_map_eq_one ℚ (specPolySq ℚ))
          (ramifiedPullback (specPolySq ℚ) (WeilDivisor.ofPoint (originCodimOneSpecPoly ℚ))) =
        2 • WeilDivisor.ofPoint (originCodimOneSpecPoly ℚ) := by
  obtain ⟨hnt, -, -⟩ := exists_nontrivial_fiberMultiplicity_pos_and_eq_zero ℚ
  have hdiv_nt : Nontrivial (SchemeWeilDivisor (Spec (.of ℚ[X]))) :=
    ⟨⟨0, WeilDivisor.ofPoint (originCodimOneSpecPoly ℚ), fun h ↦ by
      have hc := congrArg (fun D ↦ WeilDivisor.coeff D (originCodimOneSpecPoly ℚ)) h
      rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_ofPoint_self] at hc
      exact zero_ne_one hc⟩⟩
  refine ⟨hnt, hdiv_nt, ?_, ramificationIdxAt_specPolySq_origin ℚ,
    ramifiedPullback_specPolySq_origin ℚ, ?_⟩
  · rw [ramificationIdxAt_specPolySq_origin ℚ]; decide
  · rw [pushforward_ramifiedPullback (specPolySq ℚ) (coheight_map_eq_one ℚ (specPolySq ℚ)),
      functionFieldDegree_specPolySq ℚ]

end RamifiedPolySqWitness

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry
