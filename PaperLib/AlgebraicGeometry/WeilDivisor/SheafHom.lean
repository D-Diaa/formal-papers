module

public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct

import PaperLib.AlgebraicGeometry.WeilDivisor.QuadricCone

/-!
# Homomorphism Classification and Unconditional Sheaf Linear Equivalence on Normal Schemes

On a normal Noetherian integral scheme $X$ of arbitrary Krull dimension, a Weil divisor
$D \in \mathrm{Div}(X)$ need not be locally principal and its associated $\mathcal{O}_X$-module
$\mathcal{O}_X(D) \subseteq \mathcal{K}_X$ need not be invertible. Nevertheless, because the
support of $D$ is a finite set of codimension-one points whose closures miss the generic point of
$X$, its complement $U_0 = X \setminus \bigcup_{y \in \mathrm{supp}(D)} \overline{\{y\}}$ is a
dense open subset over which $1 \in K(X)$ defines a generating section of $\mathcal{O}_X(D)$.
Evaluating on $1 \in \Gamma(U_0, \mathcal{O}_X(D))$ determines every $\mathcal{O}_X$-linear map
$\mathcal{O}_X(D) \to \mathcal{K}_X$ by a unique rational multiplier $g \in K(X)$, identifies
$\mathrm{Hom}_{\mathcal{O}_X}(\mathcal{O}_X(D), \mathcal{O}_X(E))$ $\Gamma(X, \top)$-linearly with
$\Gamma(X, \mathcal{O}_X(E - D))$, and proves that $\mathcal{O}_X(D) \cong \mathcal{O}_X(E)$ in
`X.Modules` if and only if $D$ and $E$ are linearly equivalent (with zero local-principality
assumption).

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.Modules.instLinearGlobalSections`,
  `TauCeti.AlgebraicGeometry.Scheme.Modules.hom_smul_def`: canonical $\Gamma(X, \top)$-linear
  category structure on `X.Modules` via `Scheme.Modules.globalSectionsSmul` and its scalar action.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.complementSupportOpen`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.complementSupportUnitSection`: the dense open
  complement of the support closures of $D$ and its canonical rational unit section $1$.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.rationalFunctionsMultiplier`,
  `existsUnique_rationalFunctionsMul_eq_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.rationalFunctionsHomLinearEquiv`: unique rational
  multiplier classification $\mathrm{Hom}_{\mathcal{O}_X}(\mathcal{O}_X(D), \mathcal{K}_X)
  \simeq_{\Gamma(X, \top)} K(X)$.
- `forall_rationalFunctionsMul_mem_sections_le_iff_mem_sections`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.forall_rationalFunctionsMul_mem_sections_iff`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheafHomLinearEquivSections`: order-bound criterion
  and canonical $\Gamma(X, \top)$-linear isomorphism
  $\Gamma(X, \mathcal{O}_X(E - D)) \simeq_{\Gamma(X, \top)}
  \mathrm{Hom}_{\mathcal{O}_X}(\mathcal{O}_X(D), \mathcal{O}_X(E))$ compatible with units and
  section multiplication.
- `linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme`,
  `nonempty_iso_sheaf_iff_linearlyEquivalent_of_isNormalScheme`:
  unconditional equivalence $\mathcal{O}_X(D) \cong \mathcal{O}_X(E) \iff D \sim E$ on arbitrary
  normal Noetherian integral schemes.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.exists_nontrivial_nonCartier_sheaf_iso_and_not_iso`:
  concrete `[Nontrivial]` non-vacuity witness on the rational affine quadric cone carrying a
  non-Cartier ruling divisor $D$ with $\mathcal{O}_X(0) \not\cong \mathcal{O}_X(D)$,
  $\mathcal{O}_X(0) \cong \mathcal{O}_X(2D)$, and nontrivial
  $\mathrm{End}_{\mathcal{O}_X}(\mathcal{O}_X(D))$.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

/-- Every morphism module `M ⟶ N` in `X.Modules` carries a canonical `Γ(X, ⊤)`-module structure
via `Scheme.Modules.globalSectionsSmul` on the target, upgrading `X.Modules` to a `Γ(X, ⊤)`-linear
category. -/
instance instLinearGlobalSections (X : Scheme.{u}) : Linear Γ(X, ⊤) X.Modules where
  homModule M N :=
    { smul r f := f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N r
      one_smul f := by
        change f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N 1 = f
        rw [_root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
      mul_smul r s f := by
        change f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N (r * s) =
          (f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N s) ≫
            _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N r
        rw [_root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_mul, Category.assoc]
      smul_zero _ := Limits.zero_comp
      smul_add _ _ _ := Preadditive.add_comp _ _ _ _ _ _
      add_smul r s f := by
        change f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N (r + s) =
          f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N r +
            f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N s
        rw [_root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_add, Preadditive.comp_add]
      zero_smul f := by
        change f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N 0 = 0
        rw [_root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_zero, Limits.comp_zero] }
  smul_comp M N P r f g := by
    change (f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N r) ≫ g =
      (f ≫ g) ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul P r
    rw [Category.assoc, _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality,
      Category.assoc]
  comp_smul _ _ _ _ _ _ := (Category.assoc _ _ _).symm

/-- Definitional unfolding of the `Γ(X, ⊤)`-scalar action on `X.Modules` morphisms. -/
lemma hom_smul_def {X : Scheme.{u}} {M N : X.Modules} (r : Γ(X, ⊤)) (f : M ⟶ N) :
    r • f = f ≫ _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul N r := rfl

end Scheme.Modules

namespace SchemeWeilDivisor

section ComplementSupportBase

variable {X : Scheme.{u}}

private lemma eq_bot_of_not_nonempty_opens {U : X.Opens} (h : ¬ Nonempty U) : U = ⊥ :=
  (Opens.not_nonempty_iff_eq_bot U).mp fun hne ↦ h (Set.nonempty_coe_sort.mpr hne)

/-- The open complement $X \setminus \bigcup_{y \in \mathrm{supp}(D)} \overline{\{y\}}$ of the
support closures of a Weil divisor $D$, where every codimension-one point has coefficient $0$. -/
def complementSupportOpen (D : SchemeWeilDivisor X) : X.Opens :=
  ⟨(⋃ y ∈ D.support, closure ({(y : X)} : Set X))ᶜ,
    isOpen_compl_iff.mpr (D.support.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)⟩

/-- Definitional unfolding of `complementSupportOpen`. -/
theorem complementSupportOpen_def (D : SchemeWeilDivisor X) :
    (complementSupportOpen D : Set X) = (⋃ y ∈ D.support, closure ({(y : X)} : Set X))ᶜ := rfl

/-- Membership characterization for `complementSupportOpen D`: a point $x \in X$ lies outside the
support closures of $D$ iff $x \notin \overline{\{y\}}$ for every $y \in \mathrm{supp}(D)$. -/
@[grind =]
lemma mem_complementSupportOpen_iff (D : SchemeWeilDivisor X) (x : X) :
    x ∈ complementSupportOpen D ↔ ∀ y ∈ D.support, x ∉ closure ({(y : X)} : Set X) := by
  change x ∈ (complementSupportOpen D : Set X) ↔ _
  rw [complementSupportOpen_def, Set.mem_compl_iff, Set.mem_iUnion₂]
  push Not
  rfl

/-- Every codimension-one point lying in `complementSupportOpen D` has coefficient $0$ in $D$. -/
theorem coeff_eq_zero_of_mem_complementSupportOpen (D : SchemeWeilDivisor X)
    {y : CodimensionOnePoint X} (hy : (y : X) ∈ complementSupportOpen D) :
    WeilDivisor.coeff D y = 0 := by
  by_contra h0
  exact (mem_complementSupportOpen_iff D (y : X)).mp hy y
    (WeilDivisor.mem_support_iff.mpr h0) (subset_closure rfl)

end ComplementSupportBase

section ComplementSupportIntegral

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic point of an integral scheme lies in `complementSupportOpen D`. -/
theorem genericPoint_mem_complementSupportOpen (D : SchemeWeilDivisor X) :
    genericPoint X ∈ complementSupportOpen D := by
  rw [mem_complementSupportOpen_iff]
  intro y _ hmem
  have hsp : (y : X) ⤳ genericPoint X := specializes_iff_mem_closure.mpr hmem
  have heq : (y : X) = genericPoint X :=
    (hsp.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  have h0 : coheight (genericPoint X) = 0 :=
    coheight_eq_zero.mpr fun z _ ↦ (genericPoint_spec X).specializes (Set.mem_univ z)
  have h1 := y.2
  rw [heq, h0] at h1
  exact zero_ne_one h1

/-- `complementSupportOpen D` is nonempty on every integral scheme. -/
instance instNonemptyComplementSupportOpen (D : SchemeWeilDivisor X) :
    Nonempty (complementSupportOpen D) :=
  ⟨⟨genericPoint X, genericPoint_mem_complementSupportOpen D⟩⟩

end ComplementSupportIntegral

section HomClassification

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Over `complementSupportOpen D`, the unit rational function $1 \in K(X)$ belongs to
`sections D (complementSupportOpen D)`. -/
theorem unit_mem_sections_complementSupportOpen (D : SchemeWeilDivisor X) :
    (Scheme.rationalFunctionsEquiv (complementSupportOpen D)).symm 1 ∈
      sections D (complementSupportOpen D) :=
  rationalFunctionsEquiv_symm_mem_sections fun y hy ↦ by
    rw [coeff_eq_zero_of_mem_complementSupportOpen D hy, neg_zero, Scheme.ord_one, Pi.zero_apply]

/-- The canonical rational unit section $1 \in \Gamma(U_0, \mathcal{O}_X(D))$ over
`U₀ = complementSupportOpen D`. -/
def complementSupportUnitSection (D : SchemeWeilDivisor X) :
    Γ(sheaf D, complementSupportOpen D) :=
  sectionMk ((Scheme.rationalFunctionsEquiv (complementSupportOpen D)).symm 1)
    (unit_mem_sections_complementSupportOpen D)

/-- Definitional unfolding of `complementSupportUnitSection`. -/
theorem complementSupportUnitSection_def (D : SchemeWeilDivisor X) :
    complementSupportUnitSection D =
      sectionMk ((Scheme.rationalFunctionsEquiv (complementSupportOpen D)).symm 1)
        (unit_mem_sections_complementSupportOpen D) := rfl

/-- Under `sheafι D`, `complementSupportUnitSection D` maps to the unit rational function section
over `complementSupportOpen D`. -/
@[simp, grind =]
lemma sheafι_app_complementSupportUnitSection (D : SchemeWeilDivisor X) :
    _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι D) (complementSupportOpen D)
      (complementSupportUnitSection D) =
      (Scheme.rationalFunctionsEquiv (complementSupportOpen D)).symm 1 := by
  rw [complementSupportUnitSection_def, sheafι_app_sectionMk]

/-- Under `Scheme.rationalFunctionsEquiv`, the image of `complementSupportUnitSection D` in
$\mathcal{K}_X$ evaluates to $1 \in K(X)$. -/
@[grind =]
lemma rationalFunctionsEquiv_sheafι_complementSupportUnitSection (D : SchemeWeilDivisor X) :
    Scheme.rationalFunctionsEquiv (complementSupportOpen D)
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι D) (complementSupportOpen D)
        (complementSupportUnitSection D)) = 1 := by
  rw [sheafι_app_complementSupportUnitSection, LinearEquiv.apply_symm_apply]

/-- For an $\mathcal{O}_X$-module homomorphism $\psi : \mathcal{O}_X(D) \to \mathcal{K}_X$, the
rational multiplier read off by evaluating $\psi$ on the unit section over
`complementSupportOpen D`. -/
def rationalFunctionsMultiplier {D : SchemeWeilDivisor X}
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) : X.functionField :=
  Scheme.rationalFunctionsEquiv (complementSupportOpen D)
    (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app ψ (complementSupportOpen D)
      (complementSupportUnitSection D))

/-- Definitional unfolding of `rationalFunctionsMultiplier`. -/
theorem rationalFunctionsMultiplier_def {D : SchemeWeilDivisor X}
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) :
    rationalFunctionsMultiplier ψ =
      Scheme.rationalFunctionsEquiv (complementSupportOpen D)
        (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app ψ (complementSupportOpen D)
          (complementSupportUnitSection D)) := rfl

private lemma rationalFunctionsEquiv_app_eq_multiplier_mul {D : SchemeWeilDivisor X}
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) (U : X.Opens) [Nonempty U]
    (s : Γ(sheaf D, U)) :
    Scheme.rationalFunctionsEquiv U (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app ψ U s) =
      rationalFunctionsMultiplier ψ *
        Scheme.rationalFunctionsEquiv U
          (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι D) U s) := by
  have hnat {M N : X.Modules} (χ : M ⟶ N) {V W : X.Opens} (i : W ⟶ V) (x : Γ(M, V)) :
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app χ W (M.presheaf.map i.op x) =
        N.presheaf.map i.op (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app χ V x) :=
    χ.mapPresheaf.naturality_apply i.op x
  let U₀ := complementSupportOpen D
  set t := Scheme.rationalFunctionsEquiv U
    (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι D) U s) with htdef
  have hgen : genericPoint X ∈ (U ⊓ U₀ : X.Opens) :=
    ⟨Scheme.genericPoint_mem U, genericPoint_mem_complementSupportOpen D⟩
  obtain ⟨W, hWV, hgenW, a, ha⟩ := X.presheaf.exists_le_germ_eq t hgen
  have : Nonempty W := ⟨⟨_, hgenW⟩⟩
  have hWU : W ≤ U := hWV.trans inf_le_left
  have hWU₀ : W ≤ U₀ := hWV.trans inf_le_right
  have hgerm : X.germToFunctionField W a = t := ha
  have hres : (sheaf D).presheaf.map (homOfLE hWU).op s =
      a • (sheaf D).presheaf.map (homOfLE hWU₀).op (complementSupportUnitSection D) := by
    refine sheafι_app_injective D W ((Scheme.rationalFunctionsEquiv W).injective ?_)
    rw [hnat (sheafι D) (homOfLE hWU) s, Scheme.rationalFunctionsEquiv_map,
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app_smul, map_smul,
      hnat (sheafι D) (homOfLE hWU₀) (complementSupportUnitSection D),
      Scheme.rationalFunctionsEquiv_map,
      rationalFunctionsEquiv_sheafι_complementSupportUnitSection,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra, hgerm, ← htdef, mul_one]
  rw [← Scheme.rationalFunctionsEquiv_map (homOfLE hWU)
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app ψ U s),
    ← hnat ψ (homOfLE hWU) s, hres,
    _root_.AlgebraicGeometry.Scheme.Modules.Hom.app_smul, map_smul,
    hnat ψ (homOfLE hWU₀) (complementSupportUnitSection D),
    Scheme.rationalFunctionsEquiv_map, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    hgerm, rationalFunctionsMultiplier_def, mul_comm]

/-- Every $\mathcal{O}_X$-module homomorphism $\psi : \mathcal{O}_X(D) \to \mathcal{K}_X$ equals
$\iota_D$ followed by multiplication by `rationalFunctionsMultiplier ψ`. -/
theorem eq_sheafι_comp_rationalFunctionsMul {D : SchemeWeilDivisor X}
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) :
    ψ = sheafι D ≫ Scheme.rationalFunctionsMul X (rationalFunctionsMultiplier ψ) := by
  refine _root_.AlgebraicGeometry.Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  rw [_root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  by_cases hU : Nonempty U
  · refine (Scheme.rationalFunctionsEquiv U).injective ?_
    rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
    exact rationalFunctionsEquiv_app_eq_multiplier_mul ψ U s
  · have := Scheme.subsingleton_rationalFunctions U (eq_bot_of_not_nonempty_opens hU)
    exact Subsingleton.elim _ _

/-- Extracting the rational multiplier from $\iota_D \gg m_g$ recovers $g$. -/
@[simp, grind =]
lemma rationalFunctionsMultiplier_sheafι_comp_mul (D : SchemeWeilDivisor X)
    (g : X.functionField) :
    rationalFunctionsMultiplier (sheafι D ≫ Scheme.rationalFunctionsMul X g) = g := by
  rw [rationalFunctionsMultiplier_def, _root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
    rationalFunctionsEquiv_sheafι_complementSupportUnitSection, mul_one]

/-- Injective cancellation for rational multipliers on $\mathcal{O}_X(D)$: if multiplication by
$g$ and by $g'$ agree after $\iota_D$, then $g = g'$. -/
theorem rationalFunctionsMul_eq_iff_of_sheafι_comp (D : SchemeWeilDivisor X)
    {g g' : X.functionField} :
    sheafι D ≫ Scheme.rationalFunctionsMul X g = sheafι D ≫ Scheme.rationalFunctionsMul X g' ↔
      g = g' :=
  ⟨fun h ↦ by
      simpa only [rationalFunctionsMultiplier_sheafι_comp_mul] using
        congrArg rationalFunctionsMultiplier h,
    fun h ↦ by rw [h]⟩

/-- **Classification of $\mathcal{O}_X$-linear maps $\mathcal{O}_X(D) \to \mathcal{K}_X$ on normal
schemes.** On any locally Noetherian normal integral scheme $X$ (without local-principality
hypotheses), every $\mathcal{O}_X$-module homomorphism $\psi : \mathcal{O}_X(D) \to \mathcal{K}_X$
is uniquely of the form $\iota_D \gg m_g$ for a unique rational function $g \in K(X)$. -/
theorem existsUnique_rationalFunctionsMul_eq_of_isNormalScheme (D : SchemeWeilDivisor X)
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) :
    ∃! g : X.functionField, ψ = sheafι D ≫ Scheme.rationalFunctionsMul X g :=
  ⟨rationalFunctionsMultiplier ψ, eq_sheafι_comp_rationalFunctionsMul ψ,
    fun g hg ↦ by
      rw [hg, rationalFunctionsMultiplier_sheafι_comp_mul]⟩

/-- Canonical `Γ(X, ⊤)`-linear equivalence
$\mathrm{Hom}_{\mathcal{O}_X}(\mathcal{O}_X(D), \mathcal{K}_X) \simeq_{\Gamma(X, \top)} K(X)$ on a
locally Noetherian normal integral scheme. -/
def rationalFunctionsHomLinearEquiv (D : SchemeWeilDivisor X) :
    (sheaf D ⟶ Scheme.rationalFunctions X) ≃ₗ[Γ(X, ⊤)] X.functionField where
  toFun := rationalFunctionsMultiplier
  invFun g := sheafι D ≫ Scheme.rationalFunctionsMul X g
  left_inv ψ := (eq_sheafι_comp_rationalFunctionsMul ψ).symm
  right_inv := rationalFunctionsMultiplier_sheafι_comp_mul D
  map_add' ψ₁ ψ₂ := by
    rw [rationalFunctionsMultiplier_def, rationalFunctionsMultiplier_def,
      rationalFunctionsMultiplier_def]
    exact map_add _ _ _
  map_smul' r ψ := by
    rw [RingHom.id_apply, rationalFunctionsMultiplier_def, rationalFunctionsMultiplier_def,
      Scheme.Modules.hom_smul_def, _root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply,
      _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_app]
    change Scheme.rationalFunctionsEquiv (complementSupportOpen D)
        (X.presheaf.map (complementSupportOpen D).leTop.op r •
          _root_.AlgebraicGeometry.Scheme.Modules.Hom.app ψ (complementSupportOpen D)
            (complementSupportUnitSection D)) = _
    have hres := X.presheaf.germ_res_apply (complementSupportOpen D).leTop (genericPoint X)
      (genericPoint_mem_complementSupportOpen D) r
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra]
    exact congrArg (· * _) hres

/-- Definitional unfolding of `rationalFunctionsHomLinearEquiv`. -/
theorem rationalFunctionsHomLinearEquiv_def (D : SchemeWeilDivisor X)
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) :
    rationalFunctionsHomLinearEquiv D ψ = rationalFunctionsMultiplier ψ := rfl

/-- Forward evaluation of `rationalFunctionsHomLinearEquiv D` extracts the rational multiplier. -/
@[simp, grind =]
lemma rationalFunctionsHomLinearEquiv_apply (D : SchemeWeilDivisor X)
    (ψ : sheaf D ⟶ Scheme.rationalFunctions X) :
    rationalFunctionsHomLinearEquiv D ψ = rationalFunctionsMultiplier ψ := rfl

/-- Inverse evaluation of `rationalFunctionsHomLinearEquiv D` sends $g \in K(X)$ to
$\iota_D \gg m_g$. -/
@[simp, grind =]
lemma rationalFunctionsHomLinearEquiv_symm_apply (D : SchemeWeilDivisor X)
    (g : X.functionField) :
    (rationalFunctionsHomLinearEquiv D).symm g = sheafι D ≫ Scheme.rationalFunctionsMul X g := rfl

end HomClassification

section SheafHomAndLinearEquivalence

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

private lemma exists_mem_sections_ord_eq_neg_coeff (D : SchemeWeilDivisor X)
    (y : CodimensionOnePoint X) :
    ∃ (V : X.Opens) (_ : Nonempty V), (y : X) ∈ V ∧
      ∃ f : X.functionField, f ≠ 0 ∧ X.ord f y = -WeilDivisor.coeff D y ∧
        (Scheme.rationalFunctionsEquiv V).symm f ∈ sections D V := by
  obtain ⟨u, hu⟩ := exists_orderAt_eq y (-WeilDivisor.coeff D y)
  let f : X.functionField := ((Additive.toMul u : X.functionFieldˣ) : X.functionField)
  have hf0 : f ≠ 0 := Units.ne_zero (Additive.toMul u)
  have hfy : X.ord f y = -WeilDivisor.coeff D y := (orderAt_apply y u).symm.trans hu
  let Bad : Set (CodimensionOnePoint X) :=
    {z : CodimensionOnePoint X | z ≠ y ∧ X.ord f z < -WeilDivisor.coeff D z}
  have hBadFin : Bad.Finite := by
    refine ((finite_support_orderAt u).union D.support.finite_toSet).subset fun z hz ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, Finset.mem_coe,
      WeilDivisor.mem_support_iff, not_or, not_not] at hnot
    have hord0 : X.ord f z = 0 := (orderAt_apply z u).symm.trans hnot.1
    have hD0 : WeilDivisor.coeff D z = 0 := hnot.2
    exact hz.2.not_ge (by rw [hord0, hD0, neg_zero])
  let V : X.Opens :=
    ⟨(⋃ z ∈ Bad, closure ({(z : X)} : Set X))ᶜ,
      isOpen_compl_iff.mpr (hBadFin.isClosed_biUnion fun _ _ ↦ isClosed_closure)⟩
  have hyV : (y : X) ∈ V := by
    change (y : X) ∈ (⋃ z ∈ Bad, closure ({(z : X)} : Set X))ᶜ
    rw [Set.mem_compl_iff, Set.mem_iUnion₂]
    rintro ⟨z, hz, hyz⟩
    exact hz.1 (CodimensionOnePoint.eq_of_specializes (specializes_iff_mem_closure.mpr hyz))
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  refine ⟨V, inferInstance, hyV, f, hf0, hfy,
    rationalFunctionsEquiv_symm_mem_sections fun z hz ↦ ?_⟩
  by_cases hzy : z = y
  · rw [hzy, hfy]
  · by_contra hlt
    have hzBad : z ∈ Bad := ⟨hzy, not_le.mp hlt⟩
    have hzMem : (z : X) ∉ ⋃ w ∈ Bad, closure ({(w : X)} : Set X) := hz
    exact hzMem (Set.mem_biUnion hzBad (subset_closure rfl))

/-- On a normal Noetherian integral scheme, a rational function $g \in K(X)$ maps
$\Gamma(U, \mathcal{O}_X(D))$ into $\Gamma(U, \mathcal{O}_X(E))$ over every open subset
$U \subseteq V$ if and only if $g = 0$ or $\mathrm{ord}_y(g) \ge D(y) - E(y)$ at every
codimension-one point $y \in V$. -/
theorem forall_rationalFunctionsMul_mem_sections_le_iff
    {D E : SchemeWeilDivisor X} (V : X.Opens) (g : X.functionField) :
    (∀ ⦃U : X.Opens⦄, U ≤ V → ∀ ⦃t : Γ(Scheme.rationalFunctions X, U)⦄,
      t ∈ sections D U →
        _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X g) U t ∈
          sections E U) ↔
      (∀ (y : CodimensionOnePoint X) (_ : (y : X) ∈ V),
        g = 0 ∨ WeilDivisor.coeff D y - WeilDivisor.coeff E y ≤ X.ord g y) := by
  refine ⟨fun h y hyV ↦ ?_, fun hg U hUV t ht ↦ ?_⟩
  · by_cases hg0 : g = 0
    · exact Or.inl hg0
    · right
      obtain ⟨W, _, hyW, f, hf0, hfy, hfsec⟩ := exists_mem_sections_ord_eq_neg_coeff D y
      let U : X.Opens := V ⊓ W
      have hyU : (y : X) ∈ U := ⟨hyV, hyW⟩
      have : Nonempty U := ⟨⟨y, hyU⟩⟩
      have hfU : (Scheme.rationalFunctionsEquiv U).symm f ∈ sections D U := by
        convert sections_map (homOfLE (inf_le_right : U ≤ W)) hfsec using 1
        apply (Scheme.rationalFunctionsEquiv U).injective
        rw [Scheme.rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      have hmul := h inf_le_left hfU
      have hgf0 : g * f ≠ 0 := mul_ne_zero hg0 hf0
      have hbound := (mem_sections.mp hmul y hyU).resolve_left (by
        rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app, LinearEquiv.apply_symm_apply]
        exact hgf0)
      rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app, LinearEquiv.apply_symm_apply,
        Scheme.ord_mul hg0 hf0, hfy] at hbound
      omega
  · refine mem_sections.mpr fun y hyU ↦ ?_
    have : Nonempty U := ⟨⟨y, hyU⟩⟩
    rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
    by_cases hg0 : g = 0
    · exact Or.inl (by rw [hg0, zero_mul])
    · by_cases ht0 : Scheme.rationalFunctionsEquiv U t = 0
      · exact Or.inl (by rw [ht0, mul_zero])
      · right
        have hgy := (hg y (hUV hyU)).resolve_left hg0
        have hty := (mem_sections.mp ht y hyU).resolve_left ht0
        rw [Scheme.ord_mul hg0 ht0]
        omega

/-- Over a nonempty open $V \subseteq X$, $g \in K(X)$ carries sections of $\mathcal{O}_X(D)$ into
sections of $\mathcal{O}_X(E)$ over all $U \subseteq V$ iff
$g \in \Gamma(V, \mathcal{O}_X(E - D))$. -/
theorem forall_rationalFunctionsMul_mem_sections_le_iff_mem_sections
    {D E : SchemeWeilDivisor X} (V : X.Opens) [Nonempty V] (g : X.functionField) :
    (∀ ⦃U : X.Opens⦄, U ≤ V → ∀ ⦃t : Γ(Scheme.rationalFunctions X, U)⦄,
      t ∈ sections D U →
        _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X g) U t ∈
          sections E U) ↔
      (Scheme.rationalFunctionsEquiv V).symm g ∈ sections (E - D) V := by
  rw [forall_rationalFunctionsMul_mem_sections_le_iff, mem_sections]
  refine forall₂_congr fun y _ ↦ ?_
  rw [LinearEquiv.apply_symm_apply, WeilDivisor.coeff_sub, neg_sub]

/-- Global section criterion for multipliers: $g \in K(X)$ maps $\Gamma(U, \mathcal{O}_X(D))$ into
$\Gamma(U, \mathcal{O}_X(E))$ for every open $U \subseteq X$ if and only if
$g \in \Gamma(X, \mathcal{O}_X(E - D))$. -/
theorem forall_rationalFunctionsMul_mem_sections_iff
    {D E : SchemeWeilDivisor X} (g : X.functionField) :
    (∀ (U : X.Opens) ⦃t : Γ(Scheme.rationalFunctions X, U)⦄,
      t ∈ sections D U →
        _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X g) U t ∈
          sections E U) ↔
      (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm g ∈ sections (E - D) ⊤ := by
  rw [← forall_rationalFunctionsMul_mem_sections_le_iff_mem_sections (V := ⊤)]
  exact ⟨fun h U _ t ht ↦ h U ht, fun h U t ht ↦ h le_top ht⟩

/-- Equivalent order-bound criterion for global rational multipliers between divisorial sheaves. -/
theorem forall_rationalFunctionsMul_mem_sections_iff_ord
    {D E : SchemeWeilDivisor X} (g : X.functionField) :
    (∀ (U : X.Opens) ⦃t : Γ(Scheme.rationalFunctions X, U)⦄,
      t ∈ sections D U →
        _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X g) U t ∈
          sections E U) ↔
      (g = 0 ∨ ∀ y : CodimensionOnePoint X,
        WeilDivisor.coeff D y - WeilDivisor.coeff E y ≤ X.ord g y) := by
  rw [forall_rationalFunctionsMul_mem_sections_iff, mem_sections_iff,
    LinearEquiv.apply_symm_apply]
  refine or_congr_right ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · simpa only [WeilDivisor.coeff_sub, neg_sub] using h y trivial
  · simpa only [WeilDivisor.coeff_sub, neg_sub] using h y

private theorem sheafHomOfGlobalSection_mem {D E : SchemeWeilDivisor X}
    (s : Γ(sheaf (E - D), ⊤)) (U : X.Opens) (t : Γ(sheaf D, U)) :
    _root_.AlgebraicGeometry.Scheme.Modules.Hom.app
        (sheafι D ≫ Scheme.rationalFunctionsMul X
          (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
            (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)))
        U t ∈ sections E U := by
  rw [_root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hs : (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm
      (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
        (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)) ∈
      sections (E - D) ⊤ := by
    rw [LinearEquiv.symm_apply_apply]
    exact sheafι_app_mem (E - D) ⊤ s
  exact (forall_rationalFunctionsMul_mem_sections_iff _).mpr hs U (sheafι_app_mem D U t)

/-- Morphism $\mathcal{O}_X(D) \to \mathcal{O}_X(E)$ induced by multiplying by a global section
$s \in \Gamma(X, \mathcal{O}_X(E - D))$. -/
@[no_expose]
def sheafHomOfGlobalSection (D E : SchemeWeilDivisor X) (s : Γ(sheaf (E - D), ⊤)) :
    sheaf D ⟶ sheaf E :=
  sheafLift E
    (sheafι D ≫ Scheme.rationalFunctionsMul X
      (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
        (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)))
    (sheafHomOfGlobalSection_mem s)

/-- Post-composing `sheafHomOfGlobalSection D E s` with `sheafι E` equals multiplication on
$\mathcal{K}_X$ by the rational function underlying $s$. -/
@[reassoc (attr := simp), grind =]
lemma sheafHomOfGlobalSection_ι (D E : SchemeWeilDivisor X) (s : Γ(sheaf (E - D), ⊤)) :
    sheafHomOfGlobalSection D E s ≫ sheafι E =
      sheafι D ≫ Scheme.rationalFunctionsMul X
        (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
          (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)) :=
  sheafLift_ι _ _ _

private theorem multiplier_mem_sections_sub {D E : SchemeWeilDivisor X}
    (φ : sheaf D ⟶ sheaf E) :
    (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm
      (rationalFunctionsMultiplier (φ ≫ sheafι E)) ∈ sections (E - D) ⊤ := by
  refine (forall_rationalFunctionsMul_mem_sections_iff _).mp fun U t ht ↦ ?_
  obtain ⟨s, rfl⟩ := (range_sheafι_app D U).ge ht
  have hcomp := eq_sheafι_comp_rationalFunctionsMul (φ ≫ sheafι E)
  have happ := ConcreteCategory.congr_hom
    (congrArg (fun η ↦ _root_.AlgebraicGeometry.Scheme.Modules.Hom.app η U) hcomp) s
  simp only [_root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at happ
  rw [← happ]
  exact sheafι_app_mem E U (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app φ U s)

/-- Global section of $\mathcal{O}_X(E - D)$ extracted from an $\mathcal{O}_X$-module morphism
$\varphi : \mathcal{O}_X(D) \to \mathcal{O}_X(E)$. -/
@[no_expose]
def globalSectionOfSheafHom {D E : SchemeWeilDivisor X} (φ : sheaf D ⟶ sheaf E) :
    Γ(sheaf (E - D), ⊤) :=
  sectionMk
    ((Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm
      (rationalFunctionsMultiplier (φ ≫ sheafι E)))
    (multiplier_mem_sections_sub φ)

/-- The rational function underlying `globalSectionOfSheafHom φ` is the rational multiplier of
$\varphi \gg \iota_E$. -/
@[simp, grind =]
lemma rationalFunctionsEquiv_sheafι_globalSectionOfSheafHom {D E : SchemeWeilDivisor X}
    (φ : sheaf D ⟶ sheaf E) :
    Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤
        (globalSectionOfSheafHom φ)) =
      rationalFunctionsMultiplier (φ ≫ sheafι E) := by
  rw [globalSectionOfSheafHom, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]

/-- **Canonical `Γ(X, ⊤)`-linear isomorphism
$\Theta_{D, E} : \Gamma(X, \mathcal{O}_X(E - D)) \xrightarrow{\sim}
\mathrm{Hom}_{\mathcal{O}_X}(\mathcal{O}_X(D), \mathcal{O}_X(E))$** on a normal Noetherian integral
scheme of arbitrary Krull dimension (with no local-principality assumption). -/
def sheafHomLinearEquivSections (D E : SchemeWeilDivisor X) :
    Γ(sheaf (E - D), ⊤) ≃ₗ[Γ(X, ⊤)] (sheaf D ⟶ sheaf E) where
  toFun := sheafHomOfGlobalSection D E
  invFun := globalSectionOfSheafHom
  left_inv s := by
    apply sheafι_app_injective (E - D) ⊤
    apply (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).injective
    rw [rationalFunctionsEquiv_sheafι_globalSectionOfSheafHom, sheafHomOfGlobalSection_ι,
      rationalFunctionsMultiplier_sheafι_comp_mul]
  right_inv φ := by
    rw [← cancel_mono (sheafι E), sheafHomOfGlobalSection_ι,
      rationalFunctionsEquiv_sheafι_globalSectionOfSheafHom,
      ← eq_sheafι_comp_rationalFunctionsMul]
  map_add' s₁ s₂ := by
    rw [← cancel_mono (sheafι E), Preadditive.add_comp, sheafHomOfGlobalSection_ι,
      sheafHomOfGlobalSection_ι, sheafHomOfGlobalSection_ι, map_add, map_add]
    exact map_add (rationalFunctionsHomLinearEquiv D).symm _ _
  map_smul' r s := by
    rw [RingHom.id_apply, ← cancel_mono (sheafι E), Scheme.Modules.hom_smul_def,
      Category.assoc, _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality,
      sheafHomOfGlobalSection_ι, sheafHomOfGlobalSection_ι_assoc,
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app_smul, map_smul,
      ← rationalFunctionsHomLinearEquiv_symm_apply,
      LinearEquiv.map_smul (rationalFunctionsHomLinearEquiv D).symm,
      rationalFunctionsHomLinearEquiv_symm_apply, Scheme.Modules.hom_smul_def,
      Category.assoc]

/-- Definitional unfolding of `sheafHomLinearEquivSections`. -/
theorem sheafHomLinearEquivSections_def (D E : SchemeWeilDivisor X)
    (s : Γ(sheaf (E - D), ⊤)) :
    sheafHomLinearEquivSections D E s = sheafHomOfGlobalSection D E s := rfl

/-- Post-composing `sheafHomLinearEquivSections D E s` with `sheafι E` equals multiplication on
$\mathcal{K}_X$ by the rational function underlying $s$. -/
@[reassoc (attr := simp), grind =]
lemma sheafHomLinearEquivSections_apply_ι (D E : SchemeWeilDivisor X)
    (s : Γ(sheaf (E - D), ⊤)) :
    sheafHomLinearEquivSections D E s ≫ sheafι E =
      sheafι D ≫ Scheme.rationalFunctionsMul X
        (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
          (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)) :=
  sheafHomOfGlobalSection_ι D E s

/-- Inverse evaluation of `sheafHomLinearEquivSections D E` agrees with
`globalSectionOfSheafHom`. -/
@[simp, grind =]
lemma sheafHomLinearEquivSections_symm_apply (D E : SchemeWeilDivisor X)
    (φ : sheaf D ⟶ sheaf E) :
    (sheafHomLinearEquivSections D E).symm φ = globalSectionOfSheafHom φ := rfl

/-- The rational function underlying `(sheafHomLinearEquivSections D E).symm φ` is the rational
multiplier of $\varphi \gg \iota_E$. -/
@[grind =]
lemma rationalFunctionsEquiv_sheafι_sheafHomLinearEquivSections_symm
    (D E : SchemeWeilDivisor X) (φ : sheaf D ⟶ sheaf E) :
    Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤
        ((sheafHomLinearEquivSections D E).symm φ)) =
      rationalFunctionsMultiplier (φ ≫ sheafι E) :=
  rationalFunctionsEquiv_sheafι_globalSectionOfSheafHom φ

/-- Under `sheafHomLinearEquivSections D D`, the unit section $1 \in \Gamma(X, \mathcal{O}_X(0))$
(transported to $D - D = 0$) maps to the identity morphism $\mathrm{id}_{\mathcal{O}_X(D)}$. -/
@[simp, grind =]
theorem sheafHomLinearEquivSections_unit (D : SchemeWeilDivisor X) :
    sheafHomLinearEquivSections D D
      (sectionMk ((Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm 1)
        (rationalFunctionsEquiv_symm_mem_sections fun y _ ↦ by
          rw [sub_self, WeilDivisor.coeff_zero, neg_zero, Scheme.ord_one, Pi.zero_apply])) =
      𝟙 (sheaf D) := by
  rw [← cancel_mono (sheafι D), Category.id_comp, sheafHomLinearEquivSections_apply_ι,
    sheafι_app_sectionMk, LinearEquiv.apply_symm_apply, Scheme.rationalFunctionsMul_one,
    Category.comp_id]

/-- Section multiplication $\Gamma(X, \mathcal{O}_X(E - D)) \times \Gamma(X, \mathcal{O}_X(F - E))
\to \Gamma(X, \mathcal{O}_X(F - D))$ corresponds under `sheafHomLinearEquivSections` to composition
of $\mathcal{O}_X$-module morphisms. -/
theorem sheafHomLinearEquivSections_sectionsMul (D E F : SchemeWeilDivisor X)
    (s : Γ(sheaf (E - D), ⊤)) (t : Γ(sheaf (F - E), ⊤)) :
    sheafHomLinearEquivSections D F
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app
        (eqToHom (congrArg sheaf (by abel : (F - E) + (E - D) = F - D))) ⊤
        (sectionsMul (F - E) (E - D) ⊤ t s)) =
      sheafHomLinearEquivSections D E s ≫ sheafHomLinearEquivSections E F t := by
  have heq : (F - E) + (E - D) = F - D := by abel
  have hι : _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (F - D)) ⊤
      (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (eqToHom (congrArg sheaf heq)) ⊤
        (sectionsMul (F - E) (E - D) ⊤ t s)) =
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι ((F - E) + (E - D))) ⊤
        (sectionsMul (F - E) (E - D) ⊤ t s) := by
    simpa only [_root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom
        (congrArg (fun η ↦ _root_.AlgebraicGeometry.Scheme.Modules.Hom.app η ⊤)
          (eqToHom_sheafι heq))
        (sectionsMul (F - E) (E - D) ⊤ t s)
  rw [← cancel_mono (sheafι F), Category.assoc, sheafHomLinearEquivSections_apply_ι,
    sheafHomLinearEquivSections_apply_ι, sheafHomLinearEquivSections_apply_ι_assoc,
    hι, sheafι_app_sectionsMul, Scheme.rationalFunctionsEquiv_mulBilin,
    Scheme.rationalFunctionsMul_mul]

/-- **Unconditional linear-equivalence classification of divisorial sheaves on normal schemes.**
On a normal Noetherian integral scheme $X$ of arbitrary Krull dimension, if $\mathcal{O}_X(D) \cong
\mathcal{O}_X(E)$ in `X.Modules`, then $D$ and $E$ are linearly equivalent (requiring no
`IsLocallyPrincipal` assumption on $D$ or $E$). -/
theorem linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme {D E : SchemeWeilDivisor X}
    (h : Nonempty (sheaf D ≅ sheaf E)) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E := by
  obtain ⟨φ⟩ := h
  let s := (sheafHomLinearEquivSections D E).symm φ.hom
  let s' := (sheafHomLinearEquivSections E D).symm φ.inv
  let g := Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
    (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (E - D)) ⊤ s)
  let g' := Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
    (_root_.AlgebraicGeometry.Scheme.Modules.Hom.app (sheafι (D - E)) ⊤ s')
  have hhom : φ.hom ≫ sheafι E = sheafι D ≫ Scheme.rationalFunctionsMul X g := by
    simpa only [s, g, LinearEquiv.apply_symm_apply] using
      sheafHomLinearEquivSections_apply_ι D E s
  have hinv : φ.inv ≫ sheafι D = sheafι E ≫ Scheme.rationalFunctionsMul X g' := by
    simpa only [s', g', LinearEquiv.apply_symm_apply] using
      sheafHomLinearEquivSections_apply_ι E D s'
  have hg'g : g' * g = 1 := by
    refine (rationalFunctionsMul_eq_iff_of_sheafι_comp D).mp ?_
    rw [Scheme.rationalFunctionsMul_mul, ← Category.assoc, ← hhom, Category.assoc, ← hinv,
      Iso.hom_inv_id_assoc, Scheme.rationalFunctionsMul_one, Category.comp_id]
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_one hg'g
  have hg'0 : g' ≠ 0 := left_ne_zero_of_mul_eq_one hg'g
  let gu : X.functionFieldˣ := Units.mk0 g hg0
  have hgu_inv : ((gu⁻¹ : X.functionFieldˣ) : X.functionField) = g' :=
    Units.inv_eq_of_mul_eq_one_left hg'g
  have hs_mem : (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm g ∈ sections (E - D) ⊤ := by
    dsimp only [g]
    rw [LinearEquiv.symm_apply_apply]
    exact sheafι_app_mem (E - D) ⊤ s
  have hs'_mem : (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm g' ∈ sections (D - E) ⊤ := by
    dsimp only [g']
    rw [LinearEquiv.symm_apply_apply]
    exact sheafι_app_mem (D - E) ⊤ s'
  refine (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor _).mpr
    ⟨Additive.ofMul gu, ?_⟩
  ext y
  have h1 := ((mem_sections_iff.mp hs_mem).resolve_left
    (by rwa [LinearEquiv.apply_symm_apply])) y trivial
  have h2 := ((mem_sections_iff.mp hs'_mem).resolve_left
    (by rwa [LinearEquiv.apply_symm_apply])) y trivial
  rw [LinearEquiv.apply_symm_apply, WeilDivisor.coeff_sub] at h1 h2
  have hinv_ord : X.ord g' y = -X.ord g y := by
    rw [← hgu_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_mk0]
  rw [WeilDivisor.coeff_sub, WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply, toMul_ofMul, Units.val_mk0]
  omega

/-- **Unconditional divisorial sheaf linear-equivalence theorem on normal schemes.** On a normal
Noetherian integral scheme $X$ of arbitrary Krull dimension, $\mathcal{O}_X(D) \cong
\mathcal{O}_X(E)$ as $\mathcal{O}_X$-modules if and only if $D$ and $E$ are linearly equivalent. -/
theorem nonempty_iso_sheaf_iff_linearlyEquivalent_of_isNormalScheme
    {D E : SchemeWeilDivisor X} :
    Nonempty (sheaf D ≅ sheaf E) ↔
      (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E :=
  ⟨linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme,
    nonempty_iso_sheaf_of_linearlyEquivalent⟩

end SheafHomAndLinearEquivalence

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on the rational affine quadric cone: there exists
a nontrivial normal Noetherian integral scheme $X$ and a non-Cartier Weil divisor $D$ on $X$ such
that $\mathcal{O}_X(0) \not\cong \mathcal{O}_X(D)$, $\mathcal{O}_X(0) \cong \mathcal{O}_X(2D)$,
and $\mathrm{End}_{\mathcal{O}_X}(\mathcal{O}_X(D))$ is nontrivial. -/
theorem exists_nontrivial_nonCartier_sheaf_iso_and_not_iso :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (_ : AlgebraicGeometry.IsNoetherian X)
      (_ : IsNormalScheme X) (D : SchemeWeilDivisor X),
      Nontrivial X ∧ ¬ D.IsLocallyPrincipal ∧
        ¬ Nonempty (sheaf (0 : SchemeWeilDivisor X) ≅ sheaf D) ∧
        Nonempty (sheaf (0 : SchemeWeilDivisor X) ≅ sheaf ((2 : ℤ) • D)) ∧
        Nontrivial (sheaf D ⟶ sheaf D) := by
  let X : Scheme.{0} := quadricConeScheme ℚ
  let D : SchemeWeilDivisor X := WeilDivisor.ofPoint (rulingCodimOnePoint ℚ)
  have hX : Nontrivial X :=
    ⟨genericPoint X, (rulingCodimOnePoint ℚ : X), fun h ↦ by
      have h0 := coeff_eq_zero_of_mem_complementSupportOpen D
        (h ▸ genericPoint_mem_complementSupportOpen D)
      simp [D] at h0⟩
  have hnotIso : ¬ Nonempty (sheaf (0 : SchemeWeilDivisor X) ≅ sheaf D) := fun h ↦ by
    have hlin := linearlyEquivalent_of_nonempty_iso_sheaf_of_isNormalScheme h
    have hcls := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_iff.mpr hlin
    rw [map_zero] at hcls
    exact divisorClass_rulingCodimOnePoint_ne_zero ℚ hcls.symm
  have hiso2 : Nonempty (sheaf (0 : SchemeWeilDivisor X) ≅ sheaf ((2 : ℤ) • D)) := by
    refine nonempty_iso_sheaf_of_linearlyEquivalent
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_iff.mp ?_)
    rw [map_zero, map_zsmul]
    exact ((Nat.cast_smul_eq_nsmul ℤ 2 _).trans
      (two_nsmul_divisorClass_rulingCodimOnePoint ℚ)).symm
  have hhom : Nontrivial (sheaf D ⟶ sheaf D) := by
    refine ⟨𝟙 (sheaf D), 0, fun h ↦ one_ne_zero (α := X.functionField) ?_⟩
    have h1 : rationalFunctionsMultiplier (𝟙 (sheaf D) ≫ sheafι D) = 1 := by
      rw [Category.id_comp, ← Category.comp_id (sheafι D), ← Scheme.rationalFunctionsMul_one,
        rationalFunctionsMultiplier_sheafι_comp_mul]
    have h0 : rationalFunctionsMultiplier ((0 : sheaf D ⟶ sheaf D) ≫ sheafι D) = 0 := by
      rw [Limits.zero_comp, ← rationalFunctionsHomLinearEquiv_apply D, map_zero]
    rw [← h1, h, h0]
  exact ⟨X, inferInstance, inferInstance, inferInstance, D, hX,
    not_isLocallyPrincipal_rulingDivisor ℚ, hnotIso, hiso2, hhom⟩

end Witnesses

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry
