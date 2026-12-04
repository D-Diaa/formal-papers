module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.Surface.ResolutionGraph
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.MonodromicHodge

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Geometry.Hodge.Mixed.Prod
import TauCeti.Geometry.Hodge.Mixed.Zero
import all PaperLib.AlgebraicGeometry.SurfaceSingularity.MonodromicHodge

/-!
# Good Resolutions of Normal Complex Surface Singularities

Canonical Layer 3 scheme-theoretic interface for a good resolution $\phi : \widetilde{X} \to X$ of a
normal complex surface singularity $(X, o)$ over $\mathrm{Spec}\,\mathbb{C}$, built directly on
`Scheme`, `SchemeWeilDivisor`, `CodimensionOnePoint`, `Scheme.Modules.Cohomology`, and
`ResolutionGraph`.

## Main declarations

* `AlgebraicGeometry.GoodSurfaceResolution`: structure packaging an affine normal Noetherian
  integral complex surface `base`, a smooth Noetherian integral complex resolution `resolution`,
  a proper birational modification `morphism : resolution ⟶ base` over $\mathrm{Spec}\,\mathbb{C}$
  that is an isomorphism outside a closed point `singularity` of codimension $\ge 2$, the
  exceptional prime divisors `exceptionalPoint : ι ↪ CodimensionOnePoint resolution`, the
  connected weighted dual resolution graph `graph : ResolutionGraph ι`, and a canonical Weil
  divisor `canonicalDivisor`.
* `AlgebraicGeometry.GoodSurfaceResolution.exceptionalWeilDivisor`,
  `AlgebraicGeometry.GoodSurfaceResolution.cycleSheaf`,
  `AlgebraicGeometry.GoodSurfaceResolution.twistedCanonicalSheaf`,
  `AlgebraicGeometry.GoodSurfaceResolution.restrictedSheaf`,
  `AlgebraicGeometry.GoodSurfaceResolution.restrictionShortComplex`,
  `AlgebraicGeometry.GoodSurfaceResolution.IsTrivialOnCycle`: exceptional Weil divisors $E(l)$,
  divisor sheaves $\mathcal{O}_{\widetilde{X}}(l)$ and
  $\mathcal{O}_{\widetilde{X}}(K_{\widetilde{X}} + l)$, restricted sheaves $\mathcal{O}_D(L)$ with
  exact restriction complexes, and triviality on effective cycles.
* `AlgebraicGeometry.GoodSurfaceResolution.excIdeal`,
  `AlgebraicGeometry.GoodSurfaceResolution.mem_excIdeal_iff`,
  `AlgebraicGeometry.GoodSurfaceResolution.excIdeal_eq_sup_zero`,
  `AlgebraicGeometry.GoodSurfaceResolution.excIdeal_antitone`,
  `AlgebraicGeometry.GoodSurfaceResolution.excIdeal_zero`,
  `AlgebraicGeometry.GoodSurfaceResolution.excIdeal_sup_eq_inf`,
  `AlgebraicGeometry.GoodSurfaceResolution.existsUnique_mem_excIdeal_of_mem_sections`,
  `AlgebraicGeometry.GoodSurfaceResolution.excIdealLinearEquivCohomologyZero`: divisorial ideals
  $H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(-l)) \subset \Gamma(X, \mathcal{O}_X)$, their
  lattice and positivity identities (including
  $\phi_* \mathcal{O}_{\widetilde{X}}(-l) = \phi_* \mathcal{O}_{\widetilde{X}}(-l_+)$ via
  algebraic Hartogs), and canonical identification with
  $H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(-l))$.
* `AlgebraicGeometry.GoodSurfaceResolution.cohomDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.divisorCohomDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.cycleCohomDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.twistedCanonicalCohomDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.restrictedCohomDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.geometricGenus`,
  `AlgebraicGeometry.GoodSurfaceResolution.idealCodim`,
  `AlgebraicGeometry.GoodSurfaceResolution.idealQuotDim`,
  `AlgebraicGeometry.GoodSurfaceResolution.hilbertFun`: cohomology dimensions, geometric genus
  $p_g(X, o)$, ideal codimensions, and the divisorial Hilbert function.
* `AlgebraicGeometry.GoodSurfaceResolution.pullbackDivisor`,
  `AlgebraicGeometry.GoodSurfaceResolution.exceptionalPart`,
  `AlgebraicGeometry.GoodSurfaceResolution.strictTransform`: total transform
  $\phi^* \mathrm{div}(f)$, exceptional part $\mathrm{div}_{\phi, E}(f)$, and strict transform of
  nonzero regular functions.
-/

@[expose] public section

open CategoryTheory Limits Order TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

noncomputable section

/-- Restriction sheaf `\mathcal{O}_D(L)` of a Weil divisor `L` to an effective Weil divisor
`D ≥ 0` on a normal Noetherian integral scheme `Y`, realized as the cokernel of
`\mathcal{O}_Y(L - D) ↪ \mathcal{O}_Y(L)`. -/
def restrictedDivisorSheaf {Y : Scheme.{0}} [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (D L : SchemeWeilDivisor Y) (hD : 0 ≤ D) : Y.Modules :=
  cokernel (SchemeWeilDivisor.sheafHomOfLE (sub_le_self L hD))

/-- Cohomology dimension `h^k(D, \mathcal{O}_D(L))` for an effective Weil divisor `D ≥ 0` and
Weil divisor `L` on a normal Noetherian integral scheme `Y` over `Spec (.of ℂ)`. -/
def restrictedDivisorCohomDim {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (D L : SchemeWeilDivisor Y) (hD : 0 ≤ D) (k : ℕ) : ℕ :=
  Module.finrank ℂ (Scheme.Modules.Cohomology (restrictedDivisorSheaf D L hD) k)

/-- A **good resolution** $\phi : \widetilde{X} \to X$ of a normal complex surface singularity
$(X, o)$ over $\mathrm{Spec}\,\mathbb{C}$, with exceptional irreducible curves indexed by a finite
type `ι` and connected weighted dual resolution graph `graph` geometrically tied to the
cohomology, genera, intersection pairing, and canonical adjunction of the exceptional curves. -/
structure GoodSurfaceResolution (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Affine normal integral Noetherian base surface `X` over `ℂ`. -/
  base : Scheme.{0}
  [baseOver : base.Over (Spec (.of ℂ))]
  [baseIsAffine : IsAffine base]
  [baseIsIntegral : IsIntegral base]
  [baseIsNormal : IsNormalScheme base]
  [baseIsNoetherian : IsNoetherian base]
  [baseLocallyOfFiniteType : LocallyOfFiniteType (base ↘ Spec (.of ℂ))]
  /-- `base` has Krull dimension `2` (a complex surface). -/
  ringKrullDim_base : ringKrullDim Γ(base, ⊤) = 2
  /-- Smooth integral Noetherian resolution surface `\widetilde{X}` over `ℂ`. -/
  resolution : Scheme.{0}
  [resolutionOver : resolution.Over (Spec (.of ℂ))]
  [resolutionIsIntegral : IsIntegral resolution]
  [resolutionIsNormal : IsNormalScheme resolution]
  [resolutionIsNoetherian : IsNoetherian resolution]
  [resolutionLocallyOfFiniteType : LocallyOfFiniteType (resolution ↘ Spec (.of ℂ))]
  [resolutionSmooth : Smooth (resolution ↘ Spec (.of ℂ))]
  /-- Proper birational resolution morphism `\phi : \widetilde{X} \to X` over `ℂ`. -/
  morphism : resolution ⟶ base
  [morphismIsOver : morphism.IsOver (Spec (.of ℂ))]
  [morphismIsModification : IsModification morphism]
  /-- Closed singular point `o \in X`. -/
  singularity : base
  /-- Closedness of `{singularity}` in `base`. -/
  singularity_isClosed : IsClosed ({singularity} : Set base)
  /-- `singularity` has codimension at least `2` in `base`. -/
  two_le_coheight_singularity : (2 : ℕ∞) ≤ Order.coheight singularity
  /-- `morphism` is an isomorphism outside `{singularity}`. -/
  isIso_away_from_singularity :
    IsIso (morphism ∣_ ⟨({singularity} : Set base)ᶜ, singularity_isClosed.isOpen_compl⟩)
  /-- Generic points of the irreducible exceptional curves `E_i \subset \widetilde{X}`. -/
  exceptionalPoint : ι ↪ CodimensionOnePoint resolution
  /-- Codimension-one points of `resolution` mapping to `singularity` are the
  `exceptionalPoint i`. -/
  mem_range_exceptionalPoint_iff : ∀ y : CodimensionOnePoint resolution,
    morphism y.1 = singularity ↔ y ∈ Set.range exceptionalPoint
  /-- Connected weighted dual resolution graph of the exceptional divisor. -/
  graph : ResolutionGraph ι
  /-- Connectedness of the dual resolution graph. -/
  graph_isConnected : graph.IsConnected
  /-- Canonical Weil divisor `K_{\widetilde{X}}` on `resolution`. -/
  canonicalDivisor : SchemeWeilDivisor resolution
  /-- `canonicalDivisor` represents the canonical sheaf `\omega_{\widetilde{X}/\mathbb{C}}`. -/
  isCanonicalDivisor : canonicalDivisor.IsCanonicalDivisor ℂ
  /-- Each irreducible exceptional curve `E_i` satisfies `h^0(E_i, \mathcal{O}_{E_i}) = 1`. -/
  curve_h0_eq_one : ∀ i : ι,
    restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint i)) 0
      (WeilDivisor.ofPoint_nonneg _) 0 = 1
  /-- Each vertex genus `graph.genus i` equals the arithmetic genus
  `h^1(E_i, \mathcal{O}_{E_i})`. -/
  graph_genus_eq : ∀ i : ι,
    graph.genus i = restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint i)) 0
      (WeilDivisor.ofPoint_nonneg _) 1
  /-- Each intersection entry `graph.interMatrix i j` equals the curve intersection number
  `\chi(\mathcal{O}_{E_j}(E_i)) - (1 - g(E_j))`. -/
  graph_interMatrix_eq : ∀ i j : ι,
    (restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint j))
      (WeilDivisor.ofPoint (exceptionalPoint i)) (WeilDivisor.ofPoint_nonneg _) 0 : ℤ) -
    (restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint j))
      (WeilDivisor.ofPoint (exceptionalPoint i)) (WeilDivisor.ofPoint_nonneg _) 1 : ℤ) =
    graph.interMatrix i j + 1 - (graph.genus j : ℤ)
  /-- Canonical adjunction on each curve `E_j`:
  `\chi(\mathcal{O}_{E_j}(K_{\widetilde{X}})) = g(E_j) - 1 - E_j^2`. -/
  canonical_adjunction_eq : ∀ j : ι,
    (restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint j))
      canonicalDivisor (WeilDivisor.ofPoint_nonneg _) 0 : ℤ) -
    (restrictedDivisorCohomDim (WeilDivisor.ofPoint (exceptionalPoint j))
      canonicalDivisor (WeilDivisor.ofPoint_nonneg _) 1 : ℤ) =
    (graph.genus j : ℤ) - 1 - graph.interMatrix j j

attribute [instance]
  GoodSurfaceResolution.baseOver
  GoodSurfaceResolution.baseIsAffine
  GoodSurfaceResolution.baseIsIntegral
  GoodSurfaceResolution.baseIsNormal
  GoodSurfaceResolution.baseIsNoetherian
  GoodSurfaceResolution.baseLocallyOfFiniteType
  GoodSurfaceResolution.resolutionOver
  GoodSurfaceResolution.resolutionIsIntegral
  GoodSurfaceResolution.resolutionIsNormal
  GoodSurfaceResolution.resolutionIsNoetherian
  GoodSurfaceResolution.resolutionLocallyOfFiniteType
  GoodSurfaceResolution.resolutionSmooth
  GoodSurfaceResolution.morphismIsOver
  GoodSurfaceResolution.morphismIsModification
  GoodSurfaceResolution.isIso_away_from_singularity

namespace GoodSurfaceResolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : GoodSurfaceResolution ι)

section BaseAlgebraAndZariski

/-- Canonical `ℂ`-algebra structure on global functions `Γ(R.base, ⊤)`. -/
@[instance_reducible]
def baseAlgebra : Algebra ℂ Γ(R.base, ⊤) :=
  (Scheme.Modules.baseRingToGlobalSections ℂ R.base).toAlgebra

/-- Canonical `ℂ`-algebra structure on global functions `Γ(R.resolution, ⊤)`. -/
@[instance_reducible]
def resolutionAlgebra : Algebra ℂ Γ(R.resolution, ⊤) :=
  (Scheme.Modules.baseRingToGlobalSections ℂ R.resolution).toAlgebra

/-- Pullback of global functions `Γ(R.base, ⊤) ≃ₐ[ℂ] Γ(R.resolution, ⊤)` is a `ℂ`-algebra
isomorphism by Zariski's Main Theorem. -/
def appTopAlgEquiv :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(R.resolution, ⊤) := R.resolutionAlgebra
    Γ(R.base, ⊤) ≃ₐ[ℂ] Γ(R.resolution, ⊤) :=
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let : Algebra ℂ Γ(R.resolution, ⊤) := R.resolutionAlgebra
  have hIso : IsIso R.morphism.appTop := IsModification.isIso_appTop R.morphism
  let e := (asIso R.morphism.appTop).commRingCatIsoToRingEquiv
  { e with
    commutes' := fun c ↦ by
      change R.morphism.appTop (Scheme.Modules.baseRingToGlobalSections ℂ R.base c) =
        Scheme.Modules.baseRingToGlobalSections ℂ R.resolution c
      have h := Scheme.Modules.app_baseRingToStructurePresheaf ℂ R.morphism ⊤ c
      change R.morphism.appTop ((R.base.baseRingToStructurePresheaf ℂ).app (op ⊤) c) =
        (R.resolution.baseRingToStructurePresheaf ℂ).app (op ⊤) c at h
      rw [Scheme.baseRingToStructurePresheaf_app_top,
        Scheme.baseRingToStructurePresheaf_app_top] at h
      simpa using h }

@[simp]
theorem appTopAlgEquiv_apply (f : Γ(R.base, ⊤)) :
    R.appTopAlgEquiv f = R.morphism.appTop f := rfl

/-- The punctured complement `X \ {o}` as an open subscheme of `R.base`. -/
def puncturedOpen : R.base.Opens :=
  ⟨({R.singularity} : Set R.base)ᶜ, R.singularity_isClosed.isOpen_compl⟩

/-- The closed singular point `R.singularity` does not lie in `R.puncturedOpen`. -/
theorem singularity_notMem_puncturedOpen : R.singularity ∉ R.puncturedOpen := by
  simp [puncturedOpen]

/-- Every codimension-one point of `R.base` lies in `R.puncturedOpen`. -/
theorem codimensionOnePoint_mem_puncturedOpen (x : CodimensionOnePoint R.base) :
    (x : R.base) ∈ R.puncturedOpen := by
  intro hx
  have hcoht : Order.coheight (x : R.base) = 1 := x.2
  have h2 : (2 : ℕ∞) ≤ 1 := hx ▸ R.two_le_coheight_singularity |>.trans hcoht.le
  norm_num at h2

/-- The generic point of `R.base` lies in `R.puncturedOpen`. -/
theorem genericPoint_mem_puncturedOpen : genericPoint R.base ∈ R.puncturedOpen := by
  intro hx
  have h0 : Order.coheight (genericPoint R.base) = 0 :=
    Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
  have h2 : (2 : ℕ∞) ≤ 0 := hx ▸ R.two_le_coheight_singularity |>.trans h0.le
  norm_num at h2

/-- Nonemptiness of the punctured complement `R.puncturedOpen`. -/
instance : Nonempty R.puncturedOpen := ⟨⟨genericPoint R.base, R.genericPoint_mem_puncturedOpen⟩⟩

/-- Each exceptional generic point `R.exceptionalPoint i` maps to `R.singularity`. -/
theorem exceptionalPoint_mapsTo (i : ι) : R.morphism (R.exceptionalPoint i).1 = R.singularity :=
  (R.mem_range_exceptionalPoint_iff (R.exceptionalPoint i)).mpr ⟨i, rfl⟩

/-- A codimension-one point of `R.resolution` lies over `R.puncturedOpen` iff it is not an
exceptional generic point. -/
theorem mem_preimage_puncturedOpen_iff_notMem_range {y : CodimensionOnePoint R.resolution} :
    (y : R.resolution) ∈ R.morphism ⁻¹ᵁ R.puncturedOpen ↔ y ∉ Set.range R.exceptionalPoint := by
  rw [TopologicalSpace.Opens.mem_map, puncturedOpen]
  change R.morphism y.1 ≠ R.singularity ↔ y ∉ Set.range R.exceptionalPoint
  exact not_congr (R.mem_range_exceptionalPoint_iff y)

/-- Pullback of regular functions over `R.puncturedOpen` is an isomorphism. -/
theorem isIso_app_puncturedOpen : IsIso (R.morphism.app R.puncturedOpen) := by
  have himg : R.puncturedOpen.ι ''ᵁ ⊤ = R.puncturedOpen := R.puncturedOpen.ι_image_top
  have hcomp : R.morphism.app (R.puncturedOpen.ι ''ᵁ ⊤) ≫
      R.resolution.presheaf.map
        (eqToHom (image_morphismRestrict_preimage R.morphism R.puncturedOpen ⊤)).op =
      (R.morphism ∣_ R.puncturedOpen).appTop :=
    (morphismRestrict_appTop R.morphism R.puncturedOpen).symm
  have : IsIso (R.morphism ∣_ R.puncturedOpen) := R.isIso_away_from_singularity
  have hIsoTop : IsIso (R.morphism ∣_ R.puncturedOpen).appTop :=
    Scheme.Γ.map_isIso (R.morphism ∣_ R.puncturedOpen).op
  rw [← hcomp] at hIsoTop
  have hIsoImg : IsIso (R.morphism.app (R.puncturedOpen.ι ''ᵁ ⊤)) :=
    IsIso.of_isIso_comp_right (R.morphism.app (R.puncturedOpen.ι ''ᵁ ⊤))
      (R.resolution.presheaf.map
        (eqToHom (image_morphismRestrict_preimage R.morphism R.puncturedOpen ⊤)).op)
  rw [himg] at hIsoImg
  exact hIsoImg

/-- Canonical `RingHom` from global regular functions `Γ(R.base, ⊤)` to the function field of
`R.resolution`. -/
def toFuncField : Γ(R.base, ⊤) →+* R.resolution.functionField :=
  (R.resolution.germToFunctionField ⊤).hom.comp R.morphism.appTop.hom

/-- Injectivity of `R.toFuncField`. -/
theorem toFuncField_injective : Function.Injective R.toFuncField := by
  have hIso : IsIso R.morphism.appTop := IsModification.isIso_appTop R.morphism
  exact (R.resolution.germToFunctionField_injective ⊤).comp
    ((ConcreteCategory.isIso_iff_bijective R.morphism.appTop).mp hIso).1

@[simp]
theorem toFuncField_eq_zero_iff {f : Γ(R.base, ⊤)} : R.toFuncField f = 0 ↔ f = 0 :=
  map_eq_zero_iff R.toFuncField R.toFuncField_injective

/-- Nonzero global functions on `R.base` remain nonzero in `R.resolution.functionField`. -/
theorem toFuncField_ne_zero {f : Γ(R.base, ⊤)} (hf : f ≠ 0) : R.toFuncField f ≠ 0 :=
  mt R.toFuncField_eq_zero_iff.mp hf

end BaseAlgebraAndZariski

section ExceptionalWeilDivisorAndSheaves

/-- The exceptional Weil divisor `E(l) = ∑ i, l i • [E_i]` on `R.resolution` associated to an
exceptional cycle `l : ExceptionalCycle ι`. -/
def exceptionalWeilDivisor (l : ExceptionalCycle ι) : SchemeWeilDivisor R.resolution :=
  ∑ i : ι, l i • WeilDivisor.ofPoint (R.exceptionalPoint i)

@[simp]
theorem exceptionalWeilDivisor_zero : R.exceptionalWeilDivisor 0 = 0 := by
  simp [exceptionalWeilDivisor]

@[simp]
theorem exceptionalWeilDivisor_add (l₁ l₂ : ExceptionalCycle ι) :
    R.exceptionalWeilDivisor (l₁ + l₂) =
      R.exceptionalWeilDivisor l₁ + R.exceptionalWeilDivisor l₂ := by
  simp [exceptionalWeilDivisor, add_smul, Finset.sum_add_distrib]

@[simp]
theorem exceptionalWeilDivisor_neg (l : ExceptionalCycle ι) :
    R.exceptionalWeilDivisor (-l) = -R.exceptionalWeilDivisor l := by
  simp [exceptionalWeilDivisor, Finset.sum_neg_distrib]

@[simp]
theorem exceptionalWeilDivisor_sub (l₁ l₂ : ExceptionalCycle ι) :
    R.exceptionalWeilDivisor (l₁ - l₂) =
      R.exceptionalWeilDivisor l₁ - R.exceptionalWeilDivisor l₂ := by
  rw [sub_eq_add_neg, exceptionalWeilDivisor_add, exceptionalWeilDivisor_neg, ← sub_eq_add_neg]

theorem exceptionalWeilDivisor_zsmul (n : ℤ) (l : ExceptionalCycle ι) :
    R.exceptionalWeilDivisor (n • l) = n • R.exceptionalWeilDivisor l := by
  simp [exceptionalWeilDivisor, Finset.smul_sum, smul_smul]

@[simp]
theorem exceptionalWeilDivisor_basisCycle (i : ι) :
    R.exceptionalWeilDivisor (basisCycle i) = WeilDivisor.ofPoint (R.exceptionalPoint i) := by
  simp [exceptionalWeilDivisor, basisCycle_apply]

@[simp]
theorem coeff_exceptionalWeilDivisor_exceptionalPoint (l : ExceptionalCycle ι) (i : ι) :
    WeilDivisor.coeff (R.exceptionalWeilDivisor l) (R.exceptionalPoint i) = l i := by
  rw [exceptionalWeilDivisor, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · change WeilDivisor.coeff (l i • WeilDivisor.ofPoint (R.exceptionalPoint i)) _ = l i
    simp
  · intro j _ hji
    have hne : R.exceptionalPoint i ≠ R.exceptionalPoint j :=
      fun h ↦ hji (R.exceptionalPoint.injective h).symm
    change WeilDivisor.coeff (l j • WeilDivisor.ofPoint (R.exceptionalPoint j)) _ = 0
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coefficients of `R.exceptionalWeilDivisor l` vanish outside the exceptional locus. -/
theorem coeff_exceptionalWeilDivisor_of_notMem_range (l : ExceptionalCycle ι)
    {x : CodimensionOnePoint R.resolution} (hx : x ∉ Set.range R.exceptionalPoint) :
    WeilDivisor.coeff (R.exceptionalWeilDivisor l) x = 0 := by
  rw [exceptionalWeilDivisor, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : x ≠ R.exceptionalPoint i := fun h ↦ hx ⟨i, h.symm⟩
  change WeilDivisor.coeff (l i • WeilDivisor.ofPoint (R.exceptionalPoint i)) x = 0
  simp [hne]

@[simp]
theorem exceptionalWeilDivisor_le_iff {l₁ l₂ : ExceptionalCycle ι} :
    R.exceptionalWeilDivisor l₁ ≤ R.exceptionalWeilDivisor l₂ ↔ l₁ ≤ l₂ := by
  rw [Finsupp.le_def]
  refine ⟨fun h i ↦ ?_, fun h x ↦ ?_⟩
  · have hi := h (R.exceptionalPoint i)
    change WeilDivisor.coeff (R.exceptionalWeilDivisor l₁) (R.exceptionalPoint i) ≤
      WeilDivisor.coeff (R.exceptionalWeilDivisor l₂) (R.exceptionalPoint i) at hi
    simpa using hi
  · by_cases hx : x ∈ Set.range R.exceptionalPoint
    · obtain ⟨i, rfl⟩ := hx
      change WeilDivisor.coeff (R.exceptionalWeilDivisor l₁) (R.exceptionalPoint i) ≤
        WeilDivisor.coeff (R.exceptionalWeilDivisor l₂) (R.exceptionalPoint i)
      simpa using h i
    · change WeilDivisor.coeff (R.exceptionalWeilDivisor l₁) x ≤
        WeilDivisor.coeff (R.exceptionalWeilDivisor l₂) x
      rw [R.coeff_exceptionalWeilDivisor_of_notMem_range l₁ hx,
        R.coeff_exceptionalWeilDivisor_of_notMem_range l₂ hx]

/-- Monotonicity of `R.exceptionalWeilDivisor`. -/
theorem exceptionalWeilDivisor_mono {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂) :
    R.exceptionalWeilDivisor l₁ ≤ R.exceptionalWeilDivisor l₂ :=
  R.exceptionalWeilDivisor_le_iff.mpr h

@[simp]
theorem exceptionalWeilDivisor_nonneg_iff {l : ExceptionalCycle ι} :
    0 ≤ R.exceptionalWeilDivisor l ↔ 0 ≤ l := by
  simpa using R.exceptionalWeilDivisor_le_iff (l₁ := 0) (l₂ := l)

/-- Injectivity of `R.exceptionalWeilDivisor`. -/
theorem exceptionalWeilDivisor_injective : Function.Injective R.exceptionalWeilDivisor :=
  fun _ _ h ↦ le_antisymm (R.exceptionalWeilDivisor_le_iff.mp h.le)
    (R.exceptionalWeilDivisor_le_iff.mp h.ge)

/-- Subtracting an effective exceptional Weil divisor `E(D)` lowers `L`. -/
theorem sub_exceptionalWeilDivisor_le (L : SchemeWeilDivisor R.resolution)
    {D : ExceptionalCycle ι} (hD : 0 ≤ D) : L - R.exceptionalWeilDivisor D ≤ L :=
  sub_le_self L (R.exceptionalWeilDivisor_nonneg_iff.mpr hD)

/-- The invertible sheaf `\mathcal{O}_{\widetilde{X}}(l)` on `R.resolution` for an exceptional
cycle `l : ExceptionalCycle ι`. -/
def cycleSheaf (l : ExceptionalCycle ι) : R.resolution.Modules :=
  SchemeWeilDivisor.sheaf (R.exceptionalWeilDivisor l)

/-- The twisted canonical sheaf `\mathcal{O}_{\widetilde{X}}(K_{\widetilde{X}} + l)` on
`R.resolution`. -/
def twistedCanonicalSheaf (l : ExceptionalCycle ι) : R.resolution.Modules :=
  SchemeWeilDivisor.sheaf (R.canonicalDivisor + R.exceptionalWeilDivisor l)

/-- The inclusion `𝒪_{\widetilde{X}}(l₁) ⟶ 𝒪_{\widetilde{X}}(l₂)` for `l₁ ≤ l₂`. -/
def cycleSheafHomOfLE {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂) :
    R.cycleSheaf l₁ ⟶ R.cycleSheaf l₂ :=
  SchemeWeilDivisor.sheafHomOfLE (R.exceptionalWeilDivisor_mono h)

/-- The inclusion `𝒪_{\widetilde{X}}(K_{\widetilde{X}} + l₁) ⟶`
`𝒪_{\widetilde{X}}(K_{\widetilde{X}} + l₂)` for `l₁ ≤ l₂`. -/
def twistedCanonicalSheafHomOfLE {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂) :
    R.twistedCanonicalSheaf l₁ ⟶ R.twistedCanonicalSheaf l₂ :=
  SchemeWeilDivisor.sheafHomOfLE (add_le_add_right (R.exceptionalWeilDivisor_mono h) _)

/-- The restricted sheaf `\mathcal{O}_D(L)` on an effective exceptional cycle `D ≥ 0`, realized
canonically as the cokernel of
`\mathcal{O}_{\widetilde{X}}(L - D) \hookrightarrow \mathcal{O}_{\widetilde{X}}(L)`. -/
def restrictedSheaf (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) : R.resolution.Modules :=
  cokernel (SchemeWeilDivisor.sheafHomOfLE (R.sub_exceptionalWeilDivisor_le L hD))

/-- The canonical short complex
`0 ⟶ 𝒪_{\widetilde{X}}(L - D) ⟶ 𝒪_{\widetilde{X}}(L) ⟶ 𝒪_D(L) ⟶ 0`. -/
def restrictionShortComplex (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) : ShortComplex R.resolution.Modules :=
  ShortComplex.mk
    (SchemeWeilDivisor.sheafHomOfLE (R.sub_exceptionalWeilDivisor_le L hD))
    (cokernel.π _)
    (cokernel.condition _)

/-- Exactness of the canonical restriction short complex for `D ≥ 0`. -/
theorem restrictionShortComplex_shortExact (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) :
    (R.restrictionShortComplex D hD L).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _)
    (inferInstance : Mono (SchemeWeilDivisor.sheafHomOfLE
      (R.sub_exceptionalWeilDivisor_le L hD)))
    (Cofork.IsColimit.epi (colimit.isColimit _))

/-- A divisor sheaf `\mathcal{O}_{\widetilde{X}}(L)` is **trivial on `D`** if
`\mathcal{O}_D(L) \cong \mathcal{O}_D` as `\mathcal{O}_{\widetilde{X}}`-modules. -/
def IsTrivialOnCycle (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) : Prop :=
  Nonempty (R.restrictedSheaf D hD L ≅ R.restrictedSheaf D hD 0)

@[grind =]
theorem isTrivialOnCycle_iff (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) :
    R.IsTrivialOnCycle D hD L ↔ Nonempty (R.restrictedSheaf D hD L ≅ R.restrictedSheaf D hD 0) :=
  Iff.rfl

end ExceptionalWeilDivisorAndSheaves

section ExceptionalIdealsAndCohomology

private lemma toRationalFunctions_app_add (a b : Γ(R.resolution, ⊤)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ (a + b) =
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ a +
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ b := by
  apply (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤).injective
  simp

private lemma toRationalFunctions_app_smul (c : ℂ) (a : Γ(R.resolution, ⊤)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (Scheme.Modules.baseRingToGlobalSections ℂ R.resolution c * a) =
      Scheme.Modules.baseRingToGlobalSections ℂ R.resolution c •
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ a := by
  apply (Scheme.rationalFunctionsEquiv (X := R.resolution) ⊤).injective
  simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

/-- The **exceptional ideal**
`\phi_* \mathcal{O}_{\widetilde{X}}(-l) \subset \Gamma(X, \mathcal{O}_X)` consisting of global
regular functions whose pullback lies in `\mathcal{O}_{\widetilde{X}}(-l)`. -/
def excIdeal (l : ExceptionalCycle ι) : Ideal Γ(R.base, ⊤) where
  carrier := {f |
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ (R.morphism.appTop f) ∈
      SchemeWeilDivisor.sections (-R.exceptionalWeilDivisor l) ⊤}
  zero_mem' := by simp
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq, map_add, toRationalFunctions_app_add]
    exact Submodule.add_mem _ hf hg
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
    have h := Scheme.Modules.Hom.app_smul (Scheme.toRationalFunctions R.resolution)
      (R.morphism.appTop r) (R.morphism.appTop f)
    change Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (R.morphism.appTop r * R.morphism.appTop f) =
      R.morphism.appTop r • Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (R.morphism.appTop f) at h
    rw [h]
    exact Submodule.smul_mem _ (R.morphism.appTop r) hf

@[simp]
theorem mem_excIdeal {l : ExceptionalCycle ι} {f : Γ(R.base, ⊤)} :
    f ∈ R.excIdeal l ↔
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ (R.morphism.appTop f) ∈
        SchemeWeilDivisor.sections (-R.exceptionalWeilDivisor l) ⊤ := Iff.rfl

/-- Membership in `R.excIdeal l` in terms of vanishing orders along the exceptional components
`R.exceptionalPoint i`. -/
theorem mem_excIdeal_iff {l : ExceptionalCycle ι} {f : Γ(R.base, ⊤)} :
    f ∈ R.excIdeal l ↔
      f = 0 ∨ ∀ i : ι, l i ≤ R.resolution.ord (R.toFuncField f) (R.exceptionalPoint i) := by
  rw [mem_excIdeal, SchemeWeilDivisor.mem_sections_iff]
  simp only [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
  have heq : (R.resolution.germToFunctionField ⊤ (R.morphism.appTop f) = 0) ↔ f = 0 :=
    R.toFuncField_eq_zero_iff
  rw [heq]
  refine or_congr Iff.rfl ⟨fun h i ↦ ?_, fun h x _ ↦ ?_⟩
  · have hi := h (R.exceptionalPoint i) trivial
    rw [WeilDivisor.coeff_neg, neg_neg, R.coeff_exceptionalWeilDivisor_exceptionalPoint] at hi
    exact hi
  · rw [WeilDivisor.coeff_neg, neg_neg]
    by_cases hx : x ∈ Set.range R.exceptionalPoint
    · obtain ⟨i, rfl⟩ := hx
      rw [R.coeff_exceptionalWeilDivisor_exceptionalPoint]
      exact h i
    · rw [R.coeff_exceptionalWeilDivisor_of_notMem_range l hx]
      exact Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial

/-- **Positive-part reduction** for exceptional ideals: `R.excIdeal l = R.excIdeal (l ⊔ 0)`. -/
theorem excIdeal_eq_sup_zero (l : ExceptionalCycle ι) : R.excIdeal l = R.excIdeal (l ⊔ 0) := by
  ext f
  rw [mem_excIdeal_iff, mem_excIdeal_iff]
  refine or_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hnn : 0 ≤ R.resolution.ord (R.toFuncField f) (R.exceptionalPoint i) :=
    Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial
  simp only [Pi.sup_apply, Pi.zero_apply, sup_le_iff]
  exact ⟨fun h ↦ ⟨h, hnn⟩, fun h ↦ h.1⟩

/-- Antitonicity of `R.excIdeal`: larger cycles yield smaller ideals. -/
theorem excIdeal_antitone {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂) :
    R.excIdeal l₂ ≤ R.excIdeal l₁ := by
  intro f hf
  rw [mem_excIdeal_iff] at hf ⊢
  exact hf.imp id fun h2 i ↦ (h i).trans (h2 i)

@[simp]
theorem excIdeal_zero : R.excIdeal 0 = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_excIdeal_iff]
  exact Or.inr fun i ↦ Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial

/-- Any nonpositive cycle yields the unit ideal `⊤`. -/
theorem excIdeal_eq_top_of_nonpos {l : ExceptionalCycle ι} (hl : l ≤ 0) : R.excIdeal l = ⊤ := by
  rw [excIdeal_eq_sup_zero, sup_eq_right.mpr hl, excIdeal_zero]

@[simp]
theorem excIdeal_sup_eq_inf (l₁ l₂ : ExceptionalCycle ι) :
    R.excIdeal (l₁ ⊔ l₂) = R.excIdeal l₁ ⊓ R.excIdeal l₂ := by
  ext f
  simp only [Submodule.mem_inf, mem_excIdeal_iff]
  constructor
  · rintro (rfl | h)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr fun i ↦ (le_sup_left (a := l₁ i) (b := l₂ i)).trans (h i),
        Or.inr fun i ↦ (le_sup_right (a := l₁ i) (b := l₂ i)).trans (h i)⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr fun i ↦ sup_le (h1 i) (h2 i)

/-- **Algebraic Hartogs extension for global sections of `𝒪_{\widetilde{X}}(-l)`**: every global
section of `𝒪_{\widetilde{X}}(-l)` on `R.resolution` is regular on `R.resolution` and comes from
a unique element of `R.excIdeal l`. -/
theorem existsUnique_mem_excIdeal_of_mem_sections (l : ExceptionalCycle ι)
    {s : Γ(Scheme.rationalFunctions R.resolution, ⊤)}
    (hs : s ∈ SchemeWeilDivisor.sections (-R.exceptionalWeilDivisor l) ⊤) :
    ∃! f : Γ(R.base, ⊤), f ∈ R.excIdeal l ∧
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (R.morphism.appTop f) = s := by
  have hinj : Function.Injective fun f : Γ(R.base, ⊤) ↦
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤ (R.morphism.appTop f) := by
    have hIso : IsIso R.morphism.appTop := IsModification.isIso_appTop R.morphism
    exact (Scheme.toRationalFunctions_app_injective ⊤).comp
      ((ConcreteCategory.isIso_iff_bijective R.morphism.appTop).mp hIso).1
  suffices hEx : ∃ f : Γ(R.base, ⊤),
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
        (R.morphism.appTop f) = s by
    obtain ⟨f, hf⟩ := hEx
    refine ⟨f, ⟨R.mem_excIdeal.mpr (hf.symm ▸ hs), hf⟩, fun g hg ↦ hinj (hg.2.trans hf.symm)⟩
  let U := R.puncturedOpen
  let V := R.morphism ⁻¹ᵁ U
  have hVne : Nonempty V :=
    ⟨⟨genericPoint R.resolution, by
      rw [TopologicalSpace.Opens.mem_map]
      change R.morphism (genericPoint R.resolution) ∈ U
      rw [R.morphism.genericPoint_eq_of_isDominant]
      exact R.genericPoint_mem_puncturedOpen⟩⟩
  let sV : Γ(Scheme.rationalFunctions R.resolution, V) :=
    (Scheme.rationalFunctions R.resolution).presheaf.map (homOfLE le_top).op s
  have hsV : sV ∈ SchemeWeilDivisor.sections (0 : SchemeWeilDivisor R.resolution) V := by
    rw [← SchemeWeilDivisor.sections_congr (fun z hz ↦ by
      rw [WeilDivisor.coeff_neg,
        R.coeff_exceptionalWeilDivisor_of_notMem_range l
          (R.mem_preimage_puncturedOpen_iff_notMem_range.mp hz),
        neg_zero, WeilDivisor.coeff_zero])]
    exact SchemeWeilDivisor.sections_map (homOfLE le_top) hs
  obtain ⟨aV, haV⟩ := (SchemeWeilDivisor.mem_sections_zero_iff_of_isNormalScheme sV).mp hsV
  have hAppIso : IsIso (R.morphism.app U) := R.isIso_app_puncturedOpen
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective (R.morphism.app U)).mp hAppIso).2 aV
  let fK : R.base.functionField := R.base.germToFunctionField U a
  have hord : ∀ x : CodimensionOnePoint R.base, (x : R.base) ∈ (⊤ : R.base.Opens) →
      0 ≤ R.base.ord fK x := fun x _ ↦
    Scheme.ord_germToFunctionField_nonneg a (R.codimensionOnePoint_mem_puncturedOpen x)
  obtain ⟨f, hf⟩ :=
    Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs hord
  refine ⟨f,
    (Scheme.rationalFunctions_map_bijective (X := R.resolution) (homOfLE (le_top : V ≤ ⊤))).1 ?_⟩
  have hres : R.base.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f = a := by
    apply R.base.germToFunctionField_injective U
    change R.base.presheaf.germ U (genericPoint R.base) _
        (R.base.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f) = fK
    rw [R.base.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) _ _ f]
    exact hf
  have hnat := ConcreteCategory.congr_hom (R.morphism.naturality (homOfLE (le_top : U ≤ ⊤)).op) f
  change R.morphism.app U (R.base.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f) =
    R.resolution.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (R.morphism.appTop f) at hnat
  rw [hres, ha] at hnat
  rw [← Scheme.toRationalFunctions_app_map, ← hnat, haV]

/-- Canonical `ℂ`-linear equivalence between `R.excIdeal l` and global sections
`Γ(R.cycleSheaf (-l), ⊤)`. -/
def excIdealLinearEquivSections (l : ExceptionalCycle ι) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    (R.excIdeal l).restrictScalars ℂ ≃ₗ[ℂ] Γ(R.cycleSheaf (-l), ⊤) :=
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let iso : SchemeWeilDivisor.sheaf (-R.exceptionalWeilDivisor l) ≅ R.cycleSheaf (-l) :=
    eqToIso (congrArg SchemeWeilDivisor.sheaf (R.exceptionalWeilDivisor_neg l).symm)
  let eSec : Γ(SchemeWeilDivisor.sheaf (-R.exceptionalWeilDivisor l), ⊤) ≃ₗ[Γ(R.resolution, ⊤)]
      Γ(R.cycleSheaf (-l), ⊤) :=
    Scheme.Modules.sectionsLinearEquiv iso ⊤
  let toFun : (R.excIdeal l).restrictScalars ℂ →ₗ[ℂ] Γ(R.cycleSheaf (-l), ⊤) :=
    { toFun := fun f ↦ eSec <| SchemeWeilDivisor.sectionMk
        (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤
          (R.morphism.appTop f.1)) (R.mem_excIdeal.mp f.2)
      map_add' := fun f g ↦ by
        rw [← map_add]
        congr 1
        apply SchemeWeilDivisor.sheafι_app_injective (-R.exceptionalWeilDivisor l) ⊤
        simp only [SchemeWeilDivisor.sheafι_app_sectionMk, Submodule.coe_add, map_add]
        exact toRationalFunctions_app_add R (R.morphism.appTop f.1) (R.morphism.appTop g.1)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [Scheme.Modules.base_smul_globalSections, ← eSec.map_smul]
        congr 1
        apply SchemeWeilDivisor.sheafι_app_injective (-R.exceptionalWeilDivisor l) ⊤
        rw [SchemeWeilDivisor.sheafι_app_sectionMk,
          Scheme.Modules.Hom.app_smul (SchemeWeilDivisor.sheafι _) _ _,
          SchemeWeilDivisor.sheafι_app_sectionMk]
        have hcomp : R.morphism.appTop (c • f.1) =
            Scheme.Modules.baseRingToGlobalSections ℂ R.resolution c * R.morphism.appTop f.1 := by
          change R.morphism.appTop (Scheme.Modules.baseRingToGlobalSections ℂ R.base c * f.1) = _
          rw [map_mul]
          congr 1
          have h := Scheme.Modules.app_baseRingToStructurePresheaf ℂ R.morphism ⊤ c
          change R.morphism.appTop ((R.base.baseRingToStructurePresheaf ℂ).app (op ⊤) c) =
            (R.resolution.baseRingToStructurePresheaf ℂ).app (op ⊤) c at h
          rw [Scheme.baseRingToStructurePresheaf_app_top,
            Scheme.baseRingToStructurePresheaf_app_top] at h
          simpa using h
        rw [Submodule.coe_smul, hcomp]
        exact toRationalFunctions_app_smul R c (R.morphism.appTop f.1) }
  LinearEquiv.ofBijective toFun
    ⟨fun f g h ↦ by
      have hsec := eSec.injective h
      have h' := congrArg (Scheme.Modules.Hom.app
        (SchemeWeilDivisor.sheafι (-R.exceptionalWeilDivisor l)) ⊤) hsec
      simp only [SchemeWeilDivisor.sheafι_app_sectionMk] at h'
      have hIso : IsIso R.morphism.appTop := IsModification.isIso_appTop R.morphism
      have hinj := (Scheme.toRationalFunctions_app_injective (X := R.resolution) ⊤).comp
        ((ConcreteCategory.isIso_iff_bijective R.morphism.appTop).mp hIso).1
      exact Subtype.ext (hinj h'),
     fun s ↦ by
      let s' := eSec.symm s
      have hs := SchemeWeilDivisor.sheafι_app_mem (-R.exceptionalWeilDivisor l) ⊤ s'
      obtain ⟨f, ⟨hfmem, hfeq⟩, -⟩ := R.existsUnique_mem_excIdeal_of_mem_sections l hs
      refine ⟨⟨f, hfmem⟩, ?_⟩
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← eSec.apply_symm_apply s]
      congr 1
      apply SchemeWeilDivisor.sheafι_app_injective (-R.exceptionalWeilDivisor l) ⊤
      simpa [s'] using hfeq⟩

/-- Canonical `ℂ`-linear equivalence
`R.excIdeal l ≃ₗ[ℂ] H⁰(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(-l))`. -/
def excIdealLinearEquivCohomologyZero (l : ExceptionalCycle ι) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    (R.excIdeal l).restrictScalars ℂ ≃ₗ[ℂ] Scheme.Modules.Cohomology (R.cycleSheaf (-l)) 0 :=
  (R.excIdealLinearEquivSections l).trans
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ R.resolution (R.cycleSheaf (-l))).symm

/-- Dimension `h^k(\widetilde{X}, M) = \dim_{\mathbb{C}} H^k(\widetilde{X}, M)` of cohomology of
a sheaf of modules `M` on `R.resolution`. -/
def cohomDim (M : R.resolution.Modules) (k : ℕ) : ℕ :=
  Module.finrank ℂ (Scheme.Modules.Cohomology M k)

/-- Dimension `h^k(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(D))` for a Weil divisor `D` on
`R.resolution`. -/
def divisorCohomDim (D : SchemeWeilDivisor R.resolution) (k : ℕ) : ℕ :=
  R.cohomDim (SchemeWeilDivisor.sheaf D) k

/-- Dimension `h^k(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(l))` for an exceptional cycle `l`. -/
def cycleCohomDim (l : ExceptionalCycle ι) (k : ℕ) : ℕ :=
  R.cohomDim (R.cycleSheaf l) k

/-- Dimension `h^k(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(K_{\widetilde{X}} + l))`. -/
def twistedCanonicalCohomDim (l : ExceptionalCycle ι) (k : ℕ) : ℕ :=
  R.cohomDim (R.twistedCanonicalSheaf l) k

/-- Dimension `h^k(D, \mathcal{O}_D(L))` of cohomology on an effective exceptional cycle `D ≥ 0`. -/
def restrictedCohomDim (D : ExceptionalCycle ι) (hD : 0 ≤ D)
    (L : SchemeWeilDivisor R.resolution) (k : ℕ) : ℕ :=
  R.cohomDim (R.restrictedSheaf D hD L) k

/-- The **geometric genus** `p_g(X, o) = h^1(\widetilde{X}, \mathcal{O}_{\widetilde{X}})`. -/
def geometricGenus : ℕ :=
  R.cycleCohomDim 0 1

/-- Cohomology dimension of the structure sheaf agrees with `R.cycleCohomDim 0 k`. -/
theorem cohomDim_unit_eq_cycleCohomDim_zero (k : ℕ) :
    R.cohomDim (SheafOfModules.unit R.resolution.ringCatSheaf : R.resolution.Modules) k =
      R.cycleCohomDim 0 k := by
  let unitMod : R.resolution.Modules := SheafOfModules.unit R.resolution.ringCatSheaf
  let iso : unitMod ≅ R.cycleSheaf 0 :=
    SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.trans
      (eqToIso (by rw [cycleSheaf, R.exceptionalWeilDivisor_zero]))
  let e : Scheme.Modules.Cohomology unitMod k ≃ₗ[ℂ]
      Scheme.Modules.Cohomology (R.cycleSheaf 0) k :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ iso k
  exact e.finrank_eq

/-- Positive-part invariance for `h^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(-l))`. -/
theorem cycleCohomDim_neg_eq_sup_zero (l : ExceptionalCycle ι) :
    R.cycleCohomDim (-l) 0 = R.cycleCohomDim (-(l ⊔ 0)) 0 := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  have e1 := R.excIdealLinearEquivCohomologyZero l
  have e2 := R.excIdealLinearEquivCohomologyZero (l ⊔ 0)
  have eEq : (R.excIdeal l).restrictScalars ℂ ≃ₗ[ℂ] (R.excIdeal (l ⊔ 0)).restrictScalars ℂ :=
    LinearEquiv.ofEq _ _ (congrArg (Submodule.restrictScalars ℂ) (R.excIdeal_eq_sup_zero l))
  exact (e1.symm.trans (eEq.trans e2)).finrank_eq

/-- Codimension `\dim_{\mathbb{C}}(\Gamma(X, \mathcal{O}_X) / I)` of an ideal `I` in
`Γ(R.base, ⊤)`. -/
def idealCodim (I : Ideal Γ(R.base, ⊤)) : ℕ :=
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  Module.finrank ℂ (Γ(R.base, ⊤) ⧸ I)

/-- Relative quotient dimension `\dim_{\mathbb{C}}(J / I)` for ideals `I, J` in `Γ(R.base, ⊤)`
(meaning `\dim_{\mathbb{C}}(J / (I ∩ J))` in general, and `\dim_{\mathbb{C}}(J / I)` when
`I ≤ J`). -/
def idealQuotDim (I J : Ideal Γ(R.base, ⊤)) : ℕ :=
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  Module.finrank ℂ (J.map (Ideal.Quotient.mk I))

@[simp]
theorem idealCodim_top : R.idealCodim ⊤ = 0 := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  dsimp only [idealCodim]
  exact Module.finrank_zero_of_subsingleton

@[simp]
theorem idealQuotDim_top (I : Ideal Γ(R.base, ⊤)) : R.idealQuotDim I ⊤ = R.idealCodim I := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  dsimp only [idealQuotDim, idealCodim]
  rw [Ideal.map_top]
  exact finrank_top (ℂ) (Γ(R.base, ⊤) ⧸ I)

/-- Additivity of ideal codimension for nested ideals `I ≤ J` of finite codimension. -/
theorem idealCodim_eq_add_idealQuotDim {I J : Ideal Γ(R.base, ⊤)} (hIJ : I ≤ J)
    (hfin : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
      FiniteDimensional ℂ (Γ(R.base, ⊤) ⧸ I)) :
    R.idealCodim I = R.idealCodim J + R.idealQuotDim I J := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  have hfin' : FiniteDimensional ℂ (Γ(R.base, ⊤) ⧸ I) := hfin
  let K : Submodule ℂ (Γ(R.base, ⊤) ⧸ I) := (J.map (Ideal.Quotient.mk I)).restrictScalars ℂ
  have hadd := Submodule.finrank_quotient_add_finrank K
  have hquot : Module.finrank ℂ ((Γ(R.base, ⊤) ⧸ I) ⧸ K) = R.idealCodim J := by
    let e := (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ hIJ).toLinearEquiv
    exact e.finrank_eq
  rw [hquot] at hadd
  exact hadd.symm

/-- The **divisorial Hilbert function**
`\mathfrak{h}(l) = \dim_{\mathbb{C}}(\Gamma(X, \mathcal{O}_X) / I_l)`. -/
def hilbertFun (l : ExceptionalCycle ι) : ℕ :=
  R.idealCodim (R.excIdeal l)

@[simp]
theorem hilbertFun_zero : R.hilbertFun 0 = 0 := by
  simp [hilbertFun]

/-- The divisorial Hilbert function vanishes on nonpositive cycles. -/
theorem hilbertFun_eq_zero_of_nonpos {l : ExceptionalCycle ι} (hl : l ≤ 0) :
    R.hilbertFun l = 0 := by
  simp [hilbertFun, R.excIdeal_eq_top_of_nonpos hl]

/-- Positive-part invariance of the divisorial Hilbert function. -/
theorem hilbertFun_eq_sup_zero (l : ExceptionalCycle ι) :
    R.hilbertFun l = R.hilbertFun (l ⊔ 0) := by
  rw [hilbertFun, hilbertFun, R.excIdeal_eq_sup_zero l]

/-- Monotonicity of the divisorial Hilbert function for `l₁ ≤ l₂`. -/
theorem hilbertFun_mono {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂)
    (hfin : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
      FiniteDimensional ℂ (Γ(R.base, ⊤) ⧸ R.excIdeal l₂)) :
    R.hilbertFun l₁ ≤ R.hilbertFun l₂ := by
  rw [hilbertFun, hilbertFun, R.idealCodim_eq_add_idealQuotDim (R.excIdeal_antitone h) hfin]
  exact Nat.le_add_right _ _

end ExceptionalIdealsAndCohomology

section PullbackDivisorsAndStrictTransform

/-- Total transform Weil divisor `\phi^* \mathrm{div}(f)` on `R.resolution` of a nonzero global
regular function `f ∈ Γ(R.base, ⊤)`. -/
def pullbackDivisor (f : Γ(R.base, ⊤)) (hf : f ≠ 0) : SchemeWeilDivisor R.resolution :=
  (WeilDivisor.OrderSystem.ofScheme R.resolution).principalDivisor
    (Additive.ofMul (Units.mk0 (R.toFuncField f) (R.toFuncField_ne_zero hf)))

@[simp]
theorem coeff_pullbackDivisor (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (x : CodimensionOnePoint R.resolution) :
    WeilDivisor.coeff (R.pullbackDivisor f hf) x = R.resolution.ord (R.toFuncField f) x := by
  simp [pullbackDivisor]

/-- Effectivity of the total transform `\phi^* \mathrm{div}(f)` of a regular function `f`. -/
theorem pullbackDivisor_nonneg (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    0 ≤ R.pullbackDivisor f hf := by
  rw [WeilDivisor.nonneg_iff]
  intro x
  rw [coeff_pullbackDivisor]
  exact Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial

/-- Exceptional part `\mathrm{div}_{\phi, E}(f) = \sum_i \mathrm{ord}_{E_i}(\phi^* f) E_i` of the
total transform of a nonzero regular function `f ∈ Γ(R.base, ⊤)`. -/
def exceptionalPart (f : Γ(R.base, ⊤)) (_ : f ≠ 0) : ExceptionalCycle ι :=
  fun i ↦ R.resolution.ord (R.toFuncField f) (R.exceptionalPoint i)

@[simp]
theorem exceptionalPart_apply (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (i : ι) :
    R.exceptionalPart f hf i = R.resolution.ord (R.toFuncField f) (R.exceptionalPoint i) := rfl

/-- Effectivity of the exceptional part `\mathrm{div}_{\phi, E}(f)` of a regular function `f`. -/
theorem exceptionalPart_nonneg (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    0 ≤ R.exceptionalPart f hf :=
  fun _ ↦ Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial

/-- Strict transform Weil divisor `\phi^* \mathrm{div}(f) - \mathrm{div}_{\phi, E}(f)` on
`R.resolution` of a nonzero global regular function `f ∈ Γ(R.base, ⊤)`. -/
def strictTransform (f : Γ(R.base, ⊤)) (hf : f ≠ 0) : SchemeWeilDivisor R.resolution :=
  R.pullbackDivisor f hf - R.exceptionalWeilDivisor (R.exceptionalPart f hf)

@[simp]
theorem coeff_strictTransform_exceptionalPoint (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (i : ι) :
    WeilDivisor.coeff (R.strictTransform f hf) (R.exceptionalPoint i) = 0 := by
  simp [strictTransform]

/-- Away from the exceptional locus, the strict transform has the same coefficients as
`\phi^* \mathrm{div}(f)`. -/
theorem coeff_strictTransform_of_notMem_range (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    {x : CodimensionOnePoint R.resolution} (hx : x ∉ Set.range R.exceptionalPoint) :
    WeilDivisor.coeff (R.strictTransform f hf) x = R.resolution.ord (R.toFuncField f) x := by
  simp [strictTransform, R.coeff_exceptionalWeilDivisor_of_notMem_range _ hx]

/-- Effectivity of the strict transform of a nonzero global regular function `f`. -/
theorem strictTransform_nonneg (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    0 ≤ R.strictTransform f hf := by
  rw [WeilDivisor.nonneg_iff]
  intro x
  by_cases hx : x ∈ Set.range R.exceptionalPoint
  · obtain ⟨i, rfl⟩ := hx
    rw [coeff_strictTransform_exceptionalPoint]
  · rw [coeff_strictTransform_of_notMem_range _ _ _ hx]
    exact Scheme.ord_germToFunctionField_nonneg (R.morphism.appTop f) trivial

/-- Decomposition
`\phi^* \mathrm{div}(f) = \mathrm{div}_{\phi, E}(f) + \widetilde{\mathrm{div}}(f)`. -/
theorem pullbackDivisor_eq_add (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    R.pullbackDivisor f hf =
      R.exceptionalWeilDivisor (R.exceptionalPart f hf) + R.strictTransform f hf := by
  simp [strictTransform]

/-- Membership of a nonzero function `f` in `R.excIdeal l` as `l ≤ \mathrm{div}_{\phi, E}(f)`. -/
theorem mem_excIdeal_iff_le_exceptionalPart {l : ExceptionalCycle ι} {f : Γ(R.base, ⊤)}
    (hf : f ≠ 0) : f ∈ R.excIdeal l ↔ l ≤ R.exceptionalPart f hf := by
  rw [mem_excIdeal_iff]
  exact ⟨fun h i ↦ h.resolve_left hf i, fun h ↦ Or.inr h⟩

@[simp]
theorem exceptionalPart_one : R.exceptionalPart 1 one_ne_zero = 0 := by
  ext i
  simp [exceptionalPart]

/-- Additivity of `\mathrm{div}_{\phi, E}` under multiplication of nonzero global functions. -/
theorem exceptionalPart_mul {f g : Γ(R.base, ⊤)} (hf : f ≠ 0) (hg : g ≠ 0) :
    R.exceptionalPart (f * g) (mul_ne_zero hf hg) =
      R.exceptionalPart f hf + R.exceptionalPart g hg := by
  ext i
  simp only [exceptionalPart_apply, map_mul, Pi.add_apply]
  exact R.resolution.ord_mul (R.toFuncField_ne_zero hf) (R.toFuncField_ne_zero hg)

@[simp]
theorem pullbackDivisor_one : R.pullbackDivisor 1 one_ne_zero = 0 := by
  ext x
  simp

/-- Additivity of `\phi^* \mathrm{div}` under multiplication of nonzero global functions. -/
theorem pullbackDivisor_mul {f g : Γ(R.base, ⊤)} (hf : f ≠ 0) (hg : g ≠ 0) :
    R.pullbackDivisor (f * g) (mul_ne_zero hf hg) =
      R.pullbackDivisor f hf + R.pullbackDivisor g hg := by
  ext x
  simp only [WeilDivisor.coeff_add, coeff_pullbackDivisor, map_mul]
  exact R.resolution.ord_mul (R.toFuncField_ne_zero hf) (R.toFuncField_ne_zero hg)

end PullbackDivisorsAndStrictTransform

end GoodSurfaceResolution

end

/-! ### Constructive Tate and Cyclotomic Monodromic Hodge Spectrum Realizations -/

namespace MonodromicSpectrumRealization

open CategoryTheory
open scoped TensorProduct

private lemma spec_ext {P Q : AddMonoidAlgebra ℤ ℚ} (h : ∀ α, P.coeff α = Q.coeff α) : P = Q :=
  AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext h)

private noncomputable def eigenspaceConj {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (e : W₁ ≃ₗ[ℂ] W₂) (T₁ : Module.End ℂ W₁) (T₂ : Module.End ℂ W₂)
    (hcomm : ∀ x, e (T₁ x) = T₂ (e x)) (μ : ℂ) :
    Module.End.eigenspace T₁ μ ≃ₗ[ℂ] Module.End.eigenspace T₂ μ where
  toFun x := ⟨e x.1, by
    rw [Module.End.mem_eigenspace_iff, ← hcomm, Module.End.mem_eigenspace_iff.mp x.2, map_smul]⟩
  invFun y := ⟨e.symm y.1, by
    rw [Module.End.mem_eigenspace_iff]; apply e.injective
    rw [hcomm, e.apply_symm_apply, map_smul, e.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (e.map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)

private noncomputable def mZero : TauCeti.Hodge.MonodromicMHSCat.{0} where
  obj := TauCeti.Hodge.MixedHodgeStructureCat.zero
  monodromy := 𝟙 _
  order := 1
  order_pos := Nat.one_pos
  monodromy_pow_eq_one := by
    rw [pow_one, TauCeti.Hodge.MixedHodgeStructureCat.id_toRatLinearMap]; rfl

private lemma mZero_hodgeSpectrum : mZero.toMonodromicMHS.hodgeSpectrum = 0 :=
  spec_ext fun α ↦ by
    rw [TauCeti.Hodge.MonodromicMHS.hodgeSpectrum_coeff, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Nat.cast_eq_zero, TauCeti.Hodge.MonodromicMHS.spectralMult]
    have : Subsingleton mZero.obj.ratCarrier :=
      TauCeti.Hodge.MixedHodgeStructureCat.subsingleton_zero_ratCarrier
    have : Subsingleton mZero.obj.complexCarrier :=
      (TauCeti.Hodge.rationalToComplexLinearEquiv mZero.obj.isBaseChangeRat
        mZero.obj.isBaseChangeComplex).symm.injective.subsingleton
    exact Module.finrank_zero_of_subsingleton

private noncomputable def mProd (M N : TauCeti.Hodge.MonodromicMHSCat.{0}) :
    TauCeti.Hodge.MonodromicMHSCat.{0} where
  obj := .of
    (IsBaseChange.prodMap M.obj.toRat N.obj.toRat M.obj.isBaseChangeRat N.obj.isBaseChangeRat)
    (IsBaseChange.prodMap M.obj.toComplex N.obj.toComplex
      M.obj.isBaseChangeComplex N.obj.isBaseChangeComplex) (M.obj.hs.prod N.obj.hs)
  monodromy := (M.obj.hs.inl N.obj.hs).comp (M.monodromy.comp (M.obj.hs.fst N.obj.hs)) +
    (M.obj.hs.inr N.obj.hs).comp (N.monodromy.comp (M.obj.hs.snd N.obj.hs))
  order := M.order * N.order
  order_pos := Nat.mul_pos M.order_pos N.order_pos
  monodromy_pow_eq_one := by
    have hmap : (((M.obj.hs.inl N.obj.hs).comp (M.monodromy.comp (M.obj.hs.fst N.obj.hs)) +
        (M.obj.hs.inr N.obj.hs).comp
          (N.monodromy.comp (M.obj.hs.snd N.obj.hs))).toRatLinearMap : Module.End ℚ _) =
        LinearMap.prodMap M.monodromy.toRatLinearMap N.monodromy.toRatLinearMap := by
      ext x <;> simp [TauCeti.Hodge.MixedHodgeStructure.Hom.add_toRatLinearMap,
        TauCeti.Hodge.MixedHodgeStructure.Hom.comp_toRatLinearMap]
    have hpow : ∀ (f : Module.End ℚ M.obj.ratCarrier) (g : Module.End ℚ N.obj.ratCarrier) (n : ℕ),
        (LinearMap.prodMap f g : Module.End ℚ _) ^ n = LinearMap.prodMap (f ^ n) (g ^ n) := by
      intro f g n; induction n with
      | zero => ext x <;> simp
      | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext x <;> simp
    rw [hmap, hpow, pow_mul, M.monodromy_pow_eq_one, one_pow, mul_comm M.order N.order, pow_mul,
      N.monodromy_pow_eq_one, one_pow]; ext x <;> simp

private lemma mProd_hodgeSpectrum (M N : TauCeti.Hodge.MonodromicMHSCat.{0})
    (_ : Module.Finite ℂ M.obj.complexCarrier) (_ : Module.Finite ℂ N.obj.complexCarrier) :
    (mProd M N).toMonodromicMHS.hodgeSpectrum =
      M.toMonodromicMHS.hodgeSpectrum + N.toMonodromicMHS.hodgeSpectrum :=
  spec_ext fun α ↦ by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      TauCeti.Hodge.MonodromicMHS.hodgeSpectrum_coeff, ← Nat.cast_add, Nat.cast_inj,
      TauCeti.Hodge.MonodromicMHS.spectralMult]
    set p := ⌊α⌋; set μ := TauCeti.Hodge.spectralEigenvalue α
    set QM := M.obj.hs.F p ⧸ (M.obj.hs.F (p + 1)).submoduleOf (M.obj.hs.F p)
    set QN := N.obj.hs.F p ⧸ (N.obj.hs.F (p + 1)).submoduleOf (N.obj.hs.F p)
    set MP := (mProd M N).toMonodromicMHS
    set QP := MP.mhs.F p ⧸ (MP.mhs.F (p + 1)).submoduleOf (MP.mhs.F p)
    have hmem : ∀ (q : ℤ) (x : M.obj.complexCarrier × N.obj.complexCarrier),
        x ∈ MP.mhs.F q ↔ x.1 ∈ M.obj.hs.F q ∧ x.2 ∈ N.obj.hs.F q := fun q x ↦ by
      change x ∈ (M.obj.hs.prod N.obj.hs).F q ↔ _; rw [M.obj.hs.prod_F]; rfl
    let toQ : MP.mhs.F p →ₗ[ℂ] QM × QN :=
      { toFun := fun x ↦ (Submodule.Quotient.mk ⟨x.1.1, ((hmem p x.1).mp x.2).1⟩,
          Submodule.Quotient.mk ⟨x.1.2, ((hmem p x.1).mp x.2).2⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let qEquiv : QP ≃ₗ[ℂ] QM × QN := LinearEquiv.ofBijective
      (Submodule.liftQ _ toQ fun x hx ↦ Prod.ext
        ((Submodule.Quotient.mk_eq_zero _).mpr ((hmem (p + 1) x.1).mp hx).1)
        ((Submodule.Quotient.mk_eq_zero _).mpr ((hmem (p + 1) x.1).mp hx).2))
      ⟨fun z₁ z₂ ↦ Submodule.Quotient.induction_on _ z₁ fun x₁ ↦
        Submodule.Quotient.induction_on _ z₂ fun x₂ hz ↦ by
          have h1 : (Submodule.Quotient.mk ⟨x₁.1.1, ((hmem p x₁.1).mp x₁.2).1⟩ : QM) =
              Submodule.Quotient.mk ⟨x₂.1.1, ((hmem p x₂.1).mp x₂.2).1⟩ := congrArg Prod.fst hz
          have h2 : (Submodule.Quotient.mk ⟨x₁.1.2, ((hmem p x₁.1).mp x₁.2).2⟩ : QN) =
              Submodule.Quotient.mk ⟨x₂.1.2, ((hmem p x₂.1).mp x₂.2).2⟩ := congrArg Prod.snd hz
          have h1' : x₁.1.1 - x₂.1.1 ∈ M.obj.hs.F (p + 1) := by
            have := (Submodule.Quotient.eq ((M.obj.hs.F (p + 1)).submoduleOf (M.obj.hs.F p))).mp h1
            exact this
          have h2' : x₁.1.2 - x₂.1.2 ∈ N.obj.hs.F (p + 1) := by
            have := (Submodule.Quotient.eq ((N.obj.hs.F (p + 1)).submoduleOf (N.obj.hs.F p))).mp h2
            exact this
          exact (Submodule.Quotient.eq _).mpr ((hmem (p + 1) (x₁.1 - x₂.1)).mpr ⟨h1', h2'⟩),
        fun ⟨y₁, y₂⟩ ↦ Submodule.Quotient.induction_on _ y₁ fun a ↦
          Submodule.Quotient.induction_on _ y₂ fun b ↦
            ⟨Submodule.Quotient.mk ⟨(a.1, b.1), (hmem p _).mpr ⟨a.2, b.2⟩⟩, rfl⟩⟩
    let TM := (M.toMonodromicMHS.hodgeGradedAut p).toLinearMap
    let TN := (N.toMonodromicMHS.hodgeGradedAut p).toLinearMap
    have hT : ∀ x : M.obj.complexCarrier × N.obj.complexCarrier, MP.monodromy.toLinearMap x =
        (M.monodromy.toLinearMap x.1, N.monodromy.toLinearMap x.2) := fun x ↦ by
      let h1 := (M.obj.hs.inl N.obj.hs).comp (M.monodromy.comp (M.obj.hs.fst N.obj.hs))
      let h2 := (M.obj.hs.inr N.obj.hs).comp (N.monodromy.comp (M.obj.hs.snd N.obj.hs))
      change (h1 + h2).toLinearMap x = _
      have hadd : (h1 + h2).toLinearMap = h1.toLinearMap + h2.toLinearMap := by
        simp only [TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
          TauCeti.Hodge.MixedHodgeStructure.Hom.add_toRatLinearMap,
          TauCeti.Hodge.rationalMapToComplex_add]
      have hc1 : h1.toLinearMap = (M.obj.hs.inl N.obj.hs).toLinearMap ∘ₗ
          M.monodromy.toLinearMap ∘ₗ (M.obj.hs.fst N.obj.hs).toLinearMap := by
        simp only [h1, TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
          TauCeti.Hodge.MixedHodgeStructure.Hom.comp_toRatLinearMap]
        exact (TauCeti.Hodge.rationalMapToComplex_comp _ _ M.obj.isBaseChangeRat
          M.obj.isBaseChangeComplex _ _ _ _).trans (congrArg _
          (TauCeti.Hodge.rationalMapToComplex_comp _ _ M.obj.isBaseChangeRat
            M.obj.isBaseChangeComplex _ _ _ _))
      have hc2 : h2.toLinearMap = (M.obj.hs.inr N.obj.hs).toLinearMap ∘ₗ
          N.monodromy.toLinearMap ∘ₗ (M.obj.hs.snd N.obj.hs).toLinearMap := by
        simp only [h2, TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def,
          TauCeti.Hodge.MixedHodgeStructure.Hom.comp_toRatLinearMap]
        exact (TauCeti.Hodge.rationalMapToComplex_comp _ _ N.obj.isBaseChangeRat
          N.obj.isBaseChangeComplex _ _ _ _).trans (congrArg _
          (TauCeti.Hodge.rationalMapToComplex_comp _ _ N.obj.isBaseChangeRat
            N.obj.isBaseChangeComplex _ _ _ _))
      rw [hadd, hc1, hc2, TauCeti.Hodge.MixedHodgeStructure.inl_toLinearMap,
        TauCeti.Hodge.MixedHodgeStructure.inr_toLinearMap,
        TauCeti.Hodge.MixedHodgeStructure.fst_toLinearMap,
        TauCeti.Hodge.MixedHodgeStructure.snd_toLinearMap]; ext <;> simp
    have hcomm : ∀ z : QP, qEquiv ((MP.hodgeGradedAut p).toLinearMap z) =
        (LinearMap.prodMap TM TN) (qEquiv z) := fun z ↦
      Submodule.Quotient.induction_on _ z fun x ↦ Prod.ext
        (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.fst (hT x.1))))
        (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.snd (hT x.1))))
    let eProd : Module.End.eigenspace (LinearMap.prodMap TM TN) μ ≃ₗ[ℂ]
        Module.End.eigenspace TM μ × Module.End.eigenspace TN μ :=
      { toFun := fun v ↦ (⟨v.1.1, Module.End.mem_eigenspace_iff.mpr
            (congrArg Prod.fst (Module.End.mem_eigenspace_iff.mp v.2))⟩,
          ⟨v.1.2, Module.End.mem_eigenspace_iff.mpr
            (congrArg Prod.snd (Module.End.mem_eigenspace_iff.mp v.2))⟩)
        invFun := fun w ↦ ⟨(w.1.1, w.2.1), Module.End.mem_eigenspace_iff.mpr (Prod.ext
          (Module.End.mem_eigenspace_iff.mp w.1.2) (Module.End.mem_eigenspace_iff.mp w.2.2))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [((eigenspaceConj qEquiv _ _ hcomm μ).trans eProd).finrank_eq]; exact Module.finrank_prod

private def primSet (d : ℕ) : Finset ℕ := (Finset.range d).filter (·.Coprime d)

private lemma primSet_pos_and_lt {d k : ℕ} (hd : 3 ≤ d) (hk : k ∈ primSet d) :
    0 < k ∧ k < d ∧ k.Coprime d ∧ 2 * k ≠ d := by
  obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hlt
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, hlt, hcop, fun h2 ↦ ?_⟩
  · subst h0; simp at hcop; omega
  · have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩; omega

private lemma sub_mem_primSet {d k : ℕ} (hd : 3 ≤ d) (hk : k ∈ primSet d) :
    d - k ∈ primSet d := by
  obtain ⟨_, hlt, hcop, _⟩ := primSet_pos_and_lt hd hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    (Nat.coprime_self_sub_left hlt.le).mpr hcop⟩

private abbrev CycQ (d : ℕ) : Type := AdjoinRoot (Polynomial.cyclotomic d ℚ)

private lemma cycQ_isBaseChangeRat (d : ℕ) :
    IsBaseChange ℚ (LinearMap.id : CycQ d →ₗ[ℤ] CycQ d) :=
  IsBaseChange.of_equiv
    ((TauCeti.isBaseChange_ratTensorMap ℚ (CycQ d)).equiv.trans (TensorProduct.lid ℚ (CycQ d)))
    fun u ↦ by simp [IsBaseChange.equiv_tmul, TauCeti.ratTensorMap_apply]

private noncomputable def cycEig (d k : ℕ) : ℂ := TauCeti.Hodge.spectralEigenvalue ((k : ℚ) / d)

private lemma cycEig_injOn {d : ℕ} (hd : 0 < d) : Set.InjOn (cycEig d) (primSet d) := by
  intro k₁ hk₁ k₂ hk₂ heq; have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hmem : ∀ {k}, k ∈ primSet d → (k : ℚ) / d ∈ Set.Ico ((0 : ℤ) : ℚ) ((0 : ℤ) + 1) :=
    fun hk ↦ ⟨div_nonneg (Nat.cast_nonneg _) hdQ.le, by
      simpa using (div_lt_one hdQ).mpr
        (Nat.cast_lt.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))⟩
  exact Nat.cast_injective (R := ℚ) ((div_left_inj₀ hdQ.ne').mp
    (TauCeti.Hodge.spectralEigenvalue_injOn_Ico 0 (hmem hk₁) (hmem hk₂) heq))

private lemma cycEig_isRoot {d : ℕ} (hd : 3 ≤ d) (k : primSet d) :
    Polynomial.eval₂ (↑(Algebra.ofId ℚ ℂ)) (cycEig d k.1) (Polynomial.cyclotomic d ℚ) = 0 := by
  obtain ⟨_, _, hcop, _⟩ := primSet_pos_and_lt hd k.2
  have hprim : IsPrimitiveRoot (cycEig d k.1) d := by
    have h1 := (Complex.isPrimitiveRoot_exp d (by omega)).pow_of_coprime k.1 hcop
    rwa [← Complex.exp_nat_mul, show (k.1 : ℂ) * (2 * Real.pi * Complex.I / d) =
      2 * Real.pi * Complex.I * (((k.1 : ℚ) / d : ℚ) : ℂ) by push_cast; ring] at h1
  simpa [← Polynomial.eval_map, Polynomial.map_cyclotomic] using
    hprim.isRoot_cyclotomic (by omega : 0 < d)

private noncomputable def cycEvAlg {d : ℕ} (hd : 3 ≤ d) (k : primSet d) : CycQ d →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) (cycEig d k.1) (cycEig_isRoot hd k)

private noncomputable def cycEquiv {d : ℕ} (hd : 3 ≤ d) :
    (ℂ ⊗[ℚ] CycQ d) ≃ₗ[ℂ] (primSet d → ℂ) := by
  have hd_pos : 0 < d := by omega
  let pb := AdjoinRoot.powerBasis (Polynomial.cyclotomic.monic d ℚ).ne_zero
  let B : Module.Basis (Fin pb.dim) ℂ (ℂ ⊗[ℚ] CycQ d) := pb.basis.baseChange ℂ
  have hdim : pb.dim = d.totient :=
    (AdjoinRoot.powerBasis_dim _).trans (Polynomial.natDegree_cyclotomic d ℚ)
  have hcard : Fintype.card (primSet d) = d.totient := by
    rw [Fintype.card_coe, primSet, Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Nat.coprime_comm)
  let ev : (ℂ ⊗[ℚ] CycQ d) →ₗ[ℂ] (primSet d → ℂ) :=
    LinearMap.pi fun k ↦ LinearMap.liftBaseChange ℂ (cycEvAlg hd k).toLinearMap
  have hinj : Function.Injective ev := injective_iff_map_eq_zero _ |>.mpr fun x hx ↦ by
    let P : Polynomial ℂ := ∑ j : Fin pb.dim, Polynomial.monomial j.1 (B.repr x j)
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.natDegree < d.totient := by
        rw [← hdim]; refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]; exact ⟨hdim ▸ Nat.totient_pos.mpr hd_pos,
          fun j _ ↦ (Polynomial.natDegree_monomial_le _).trans_lt j.2⟩
      let rts : Finset ℂ := Finset.univ.image fun k : primSet d ↦ cycEig d k.1
      have hsub : rts ⊆ P.roots.toFinset := fun z hz ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have hxk : (LinearMap.liftBaseChange ℂ (cycEvAlg hd k).toLinearMap) x = 0 := congrFun hx k
        rw [← B.sum_repr x, map_sum] at hxk
        have hpe : P.eval (cycEig d k.1) = ∑ j : Fin pb.dim, B.repr x j * cycEig d k.1 ^ j.1 := by
          rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.eval_monomial]
        have hxe : (∑ j : Fin pb.dim, (LinearMap.liftBaseChange ℂ (cycEvAlg hd k).toLinearMap)
            (B.repr x j • B j)) = ∑ j : Fin pb.dim, B.repr x j * cycEig d k.1 ^ j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hrt : cycEvAlg hd k (AdjoinRoot.root _) = cycEig d k.1 :=
              AdjoinRoot.liftAlgHom_root _ _ _ _
            rw [map_smul, Module.Basis.baseChange_apply, pb.basis_eq_pow,
              LinearMap.liftBaseChange_tmul, AlgHom.toLinearMap_apply, map_pow,
              AdjoinRoot.powerBasis_gen, hrt, smul_eq_mul, smul_eq_mul, one_mul]
        rw [hpe, ← hxe, hxk]
      have hrc : rts.card = d.totient := by
        have hi : Set.InjOn (fun k : primSet d ↦ cycEig d k.1)
            ((Finset.univ : Finset (primSet d)) : Set (primSet d)) :=
          fun a _ b _ h ↦ Subtype.ext (cycEig_injOn hd_pos a.2 b.2 h)
        rw [Finset.card_image_of_injOn hi, Finset.card_univ, hcard]
      have := (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)); omega
    rw [← B.sum_repr x]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc : B.repr x j = 0 := by
      simpa [P, Finsupp.single_apply, Fin.val_inj] using
        congrArg (fun Q : Polynomial ℂ ↦ Q.coeff j.1) hP0
    rw [hc, zero_smul]
  haveI : FiniteDimensional ℂ (ℂ ⊗[ℚ] CycQ d) := Module.Finite.of_basis B
  have hfr : Module.finrank ℂ (ℂ ⊗[ℚ] CycQ d) = Module.finrank ℂ (primSet d → ℂ) := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin, hdim, Module.finrank_pi, hcard]
  exact LinearEquiv.ofBijective ev
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

private noncomputable def cycTℚ (d : ℕ) : Module.End ℚ (CycQ d) :=
  Algebra.lmul ℚ (CycQ d) (AdjoinRoot.root (Polynomial.cyclotomic d ℚ))

private lemma cycTℚ_pow_eq_one (d : ℕ) : cycTℚ d ^ d = 1 := by
  obtain ⟨q, hq⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one d ℚ
  have hev := congrArg (AdjoinRoot.mk (Polynomial.cyclotomic d ℚ)) hq
  rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, map_mul, AdjoinRoot.mk_self, zero_mul] at hev
  have hpow : ∀ n (x : CycQ d), (cycTℚ d ^ n) x = AdjoinRoot.root _ ^ n * x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl
  ext x; rw [hpow d x, sub_eq_zero.mp hev, one_mul]; rfl

private lemma cycEquiv_apply {d : ℕ} (hd : 3 ≤ d) (x : ℂ ⊗[ℚ] CycQ d) (k : primSet d) :
    cycEquiv hd x k = LinearMap.liftBaseChange ℂ (cycEvAlg hd k).toLinearMap x := rfl

private lemma cycEquiv_Tℂ {d : ℕ} (hd : 3 ≤ d) (x : ℂ ⊗[ℚ] CycQ d) (k : primSet d) :
    cycEquiv hd (TauCeti.Hodge.rationalMapToComplex (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycTℚ d) x) k =
      cycEig d k.1 * cycEquiv hd x k := by
  have heq : TauCeti.Hodge.rationalMapToComplex (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycTℚ d) = (cycTℚ d).baseChange ℂ := by
    apply (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)).algHom_ext; intro u
    have h := TauCeti.Hodge.rationalMapToComplex_rationalToComplexMap (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycQ_isBaseChangeRat d)
      (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycTℚ d) u
    have hi : ∀ v : CycQ d, TauCeti.Hodge.rationalToComplexMap (cycQ_isBaseChangeRat d)
        (TauCeti.ratTensorMap ℂ (CycQ d)) v = 1 ⊗ₜ[ℚ] v := fun v ↦ by
      simpa [TauCeti.ratTensorMap_apply] using TauCeti.Hodge.rationalToComplexMap_apply_ι
        (cycQ_isBaseChangeRat d) (TauCeti.ratTensorMap ℂ (CycQ d)) v
    rw [hi, hi] at h; simpa [TauCeti.ratTensorMap_apply] using h
  rw [heq]; refine TensorProduct.inductionOn x (fun z u ↦ ?_) (fun a b ha hb ↦ ?_)
  · have hrt : cycEvAlg hd k (AdjoinRoot.root _) = cycEig d k.1 :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    change LinearMap.liftBaseChange ℂ (cycEvAlg hd k).toLinearMap
      (z ⊗ₜ[ℚ] (AdjoinRoot.root _ * u)) = _
    rw [cycEquiv_apply, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, hrt, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, Pi.add_apply, mul_add]

private lemma cycEquiv_conj {d : ℕ} (hd : 3 ≤ d) (x : ℂ ⊗[ℚ] CycQ d) (k : primSet d) :
    cycEquiv hd (TauCeti.Hodge.latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) x) k =
      starRingEnd ℂ (cycEquiv hd x ⟨d - k.1, sub_mem_primSet hd k.2⟩) := by
  have hstar : starRingEnd ℂ (cycEig d (d - k.1)) = cycEig d k.1 := by
    have hlt := (primSet_pos_and_lt hd k.2).2.1
    rw [cycEig, cycEig, TauCeti.Hodge.spectralEigenvalue_conj,
      show -(((d - k.1 : ℕ) : ℚ) / d) = (k.1 : ℚ) / d + (-1 : ℤ) by
        rw [Nat.cast_sub hlt.le]; field_simp; ring, TauCeti.Hodge.spectralEigenvalue_add_int]
  refine TensorProduct.inductionOn x (fun z u ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [TauCeti.Hodge.latticeConj_ratTensorMap_tmul, cycEquiv_apply, cycEquiv_apply,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_eq_mul, smul_eq_mul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul]; congr 1
    refine AdjoinRoot.induction_on _ u fun p ↦ ?_
    rw [cycEvAlg, cycEvAlg, AdjoinRoot.liftAlgHom_mk, AdjoinRoot.liftAlgHom_mk,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_pow, hstar, RingHom.coe_coe, Algebra.ofId_apply,
        RingHom.map_rat_algebraMap]
  · rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, Pi.add_apply, map_add]

private noncomputable def cycFilt {d : ℕ} (hd : 3 ≤ d) (deg : ℕ → ℤ) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] CycQ d) where
  carrier := {x | ∀ k : primSet d, deg k.1 < p → cycEquiv hd x k = 0}
  zero_mem' _ _ := by simp
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' _ _ ha k hk := by simp [ha k hk]

private noncomputable def cycPure {d : ℕ} (hd : 3 ≤ d) (w : ℤ) (deg : ℕ → ℤ)
    (hdeg : ∀ k ∈ primSet d, deg k + deg (d - k) = w) :
    TauCeti.Hodge.HodgeStructure (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) w where
  F := cycFilt hd deg
  F_antitone _ _ hp _ hx k hk := hx k (lt_of_lt_of_le hk hp)
  F_top := have hne : (primSet d).Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left d⟩⟩
    ⟨(primSet d).inf' hne deg, eq_top_iff.mpr fun _ _ k hk ↦
      absurd hk (not_lt.mpr (Finset.inf'_le deg k.2))⟩
  opposed p := by
    let hℂ := TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)
    have hmc : ∀ x, x ∈ (cycFilt hd deg (w + 1 - p)).map
        (TauCeti.Hodge.latticeConjugation hℂ).toEquiv.toLinearMap ↔
        ∀ k : primSet d, p ≤ deg k.1 → cycEquiv hd x k = 0 := fun x ↦
      ⟨fun ⟨y, hy, he⟩ k hpk ↦ by
        subst he; rw [LinearEquiv.coe_toLinearMap, TauCeti.Hodge.latticeConjugation_toEquiv_apply,
          cycEquiv_conj hd y k, hy ⟨d - k.1, sub_mem_primSet hd k.2⟩ (by linarith [hdeg k.1 k.2]),
          map_zero],
       fun hx ↦ ⟨TauCeti.Hodge.latticeConj hℂ x, fun k hk ↦ by
          rw [cycEquiv_conj hd x k, hx ⟨d - k.1, sub_mem_primSet hd k.2⟩
            (by linarith [hdeg k.1 k.2]), map_zero],
        by rw [LinearEquiv.coe_toLinearMap, TauCeti.Hodge.latticeConjugation_toEquiv_apply,
          TauCeti.Hodge.latticeConj_apply_apply]⟩⟩
    refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ (cycEquiv hd).injective <| funext fun k ↦ by
        simp only [map_zero, Pi.zero_apply]
        exact if h : deg k.1 < p then hx₁ k h else (hmc x).mp hx₂ k (not_lt.mp h),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    let y₁ := (cycEquiv hd).symm fun k ↦ if deg k.1 < p then 0 else cycEquiv hd x k
    let y₂ := (cycEquiv hd).symm fun k ↦ if deg k.1 < p then cycEquiv hd x k else 0
    have hs : y₁ + y₂ = x := (cycEquiv hd).injective <| funext fun k ↦ by
      simp only [map_add, Pi.add_apply, y₁, y₂, LinearEquiv.apply_symm_apply]; split_ifs <;> simp
    exact hs ▸ Submodule.add_mem_sup (fun k hk ↦ by simp [y₁, hk])
      ((hmc y₂).mpr fun k hk ↦ by simp [y₂, not_lt.mpr hk])

private noncomputable def cycMonodromic {d : ℕ} (hd : 3 ≤ d) (w : ℤ) (deg : ℕ → ℤ)
    (hdeg : ∀ k ∈ primSet d, deg k + deg (d - k) = w) : TauCeti.Hodge.MonodromicMHSCat.{0} :=
  .of
    { mhs := TauCeti.Hodge.MixedHodgeStructure.ofPure (cycQ_isBaseChangeRat d)
        (TauCeti.isBaseChange_ratTensorMap ℂ (CycQ d)) (cycPure hd w deg hdeg)
      monodromy :=
        { toRatLinearMap := cycTℚ d
          map_mem_WQ := fun q x hx ↦ by
            by_cases hqw : w ≤ q
            · rw [TauCeti.Hodge.MixedHodgeStructure.ofPure_WQ,
                TauCeti.Hodge.concentratedWeightFiltration_of_le hqw]; trivial
            · rw [TauCeti.Hodge.MixedHodgeStructure.ofPure_WQ,
                TauCeti.Hodge.concentratedWeightFiltration_of_lt (not_le.mp hqw)] at hx ⊢
              rw [(Submodule.mem_bot ℚ).mp hx, map_zero]; exact Submodule.zero_mem _
          map_mem_F := fun p x hx ↦ by
            rw [TauCeti.Hodge.MixedHodgeStructure.ofPure_F] at hx ⊢
            intro k hk; have hx' : cycEquiv hd x k = 0 := hx k hk
            rw [cycEquiv_Tℂ hd x k, hx', mul_zero] }
      order := d, order_pos := by omega, monodromy_pow_eq_one := cycTℚ_pow_eq_one d }

private lemma cycMonodromic_hodgeSpectrum {d : ℕ} (hd : 3 ≤ d) (w : ℤ) (deg : ℕ → ℤ)
    (hdeg : ∀ k ∈ primSet d, deg k + deg (d - k) = w) :
    (cycMonodromic hd w deg hdeg).toMonodromicMHS.hodgeSpectrum =
      ∑ k ∈ primSet d, AddMonoidAlgebra.single ((deg k : ℚ) + (k : ℚ) / d) 1 := by
  have hd_pos : 0 < d := by omega
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
  refine spec_ext fun α ↦ ?_
  rw [TauCeti.Hodge.MonodromicMHS.hodgeSpectrum_coeff, TauCeti.Hodge.MonodromicMHS.spectralMult,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  set p := ⌊α⌋; set μ := TauCeti.Hodge.spectralEigenvalue α
  let M := (cycMonodromic hd w deg hdeg).toMonodromicMHS
  let Idx := {k : primSet d // deg k.1 = p}
  let toP : M.mhs.F p →ₗ[ℂ] (Idx → ℂ) :=
    { toFun := fun x i ↦ cycEquiv hd (x.1 : ℂ ⊗[ℚ] CycQ d) i.1
      map_add' := fun x y ↦ funext fun i ↦ (cycEquiv hd).map_add (x.1 : ℂ ⊗[ℚ] CycQ d) y.1 ▸ rfl
      map_smul' := fun c x ↦ funext fun i ↦ (cycEquiv hd).map_smul c (x.1 : ℂ ⊗[ℚ] CycQ d) ▸ rfl }
  have hF : ∀ q, M.mhs.F q = cycFilt hd deg q :=
    congrFun (TauCeti.Hodge.MixedHodgeStructure.ofPure_F _ _ _)
  let qEquiv : (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) ≃ₗ[ℂ] (Idx → ℂ) :=
    LinearEquiv.ofBijective
      (Submodule.liftQ _ toP fun x hx ↦ funext fun i ↦
        (hF (p + 1) ▸ hx : (x.1 : ℂ ⊗[ℚ] CycQ d) ∈ cycFilt hd deg (p + 1)) i.1 (by omega))
      ⟨fun z₁ z₂ ↦ Submodule.Quotient.induction_on _ z₁ fun x₁ ↦
        Submodule.Quotient.induction_on _ z₂ fun x₂ hz ↦ by
          rw [Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap,
            Submodule.coe_subtype, hF (p + 1)]; intro k hk
          have hs : cycEquiv hd ((x₁ - x₂).1 : ℂ ⊗[ℚ] CycQ d) k =
              cycEquiv hd (x₁.1 : ℂ ⊗[ℚ] CycQ d) k - cycEquiv hd (x₂.1 : ℂ ⊗[ℚ] CycQ d) k :=
            congrFun ((cycEquiv hd).map_sub (x₁.1 : ℂ ⊗[ℚ] CycQ d) x₂.1) k
          refine hs.trans ?_
          rcases lt_or_eq_of_le (Int.le_of_lt_add_one hk) with hlt | heq
          · rw [(hF p ▸ x₁.2 : (x₁.1 : ℂ ⊗[ℚ] CycQ d) ∈ cycFilt hd deg p) k hlt,
              (hF p ▸ x₂.2 : (x₂.1 : ℂ ⊗[ℚ] CycQ d) ∈ cycFilt hd deg p) k hlt, sub_self]
          · exact sub_eq_zero.mpr (congrFun hz ⟨k, heq⟩),
       fun g ↦
        let v := (cycEquiv hd).symm fun k ↦ if h : deg k.1 = p then g ⟨k, h⟩ else 0
        ⟨Submodule.Quotient.mk ⟨v, (hF p).symm ▸ fun k hk ↦ by simp [v, hk.ne]⟩,
          funext fun i ↦ show cycEquiv hd v i.1 = g i by simp [v, i.2]⟩⟩
  let D : Module.End ℂ (Idx → ℂ) :=
    { toFun := fun g i ↦ cycEig d i.1.1 * g i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
  have hcomm : ∀ z, qEquiv ((M.hodgeGradedAut p).toLinearMap z) = D (qEquiv z) := fun z ↦
    Submodule.Quotient.induction_on _ z fun x ↦ funext fun i ↦ by
      change cycEquiv hd (M.monodromy.toLinearMap x.1) i.1 = cycEig d i.1.1 * cycEquiv hd x.1 i.1
      rw [TauCeti.Hodge.MixedHodgeStructure.Hom.toLinearMap_def]; exact cycEquiv_Tℂ hd x.1 i.1
  rw [(eigenspaceConj qEquiv _ D hcomm μ).finrank_eq]
  have hterm : ∀ k ∈ primSet d,
      (AddMonoidAlgebra.single ((deg k : ℚ) + (k : ℚ) / d) (1 : ℤ)).coeff α =
        if deg k = p ∧ cycEig d k = μ then 1 else 0 := fun k hk ↦ by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hlt : (k : ℚ) / d < 1 := (div_lt_one hdQ).mpr
      (Nat.cast_lt.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    have hnn : 0 ≤ (k : ℚ) / d := div_nonneg (Nat.cast_nonneg k) hdQ.le
    refine ite_congr (propext ⟨fun heq ↦ ?_, fun ⟨hde, hμe⟩ ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · subst heq; exact ⟨(Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm, by
        simp [μ, cycEig, add_comm (deg k : ℚ), TauCeti.Hodge.spectralEigenvalue_add_int]⟩
    · rw [hde]; exact TauCeti.Hodge.spectralEigenvalue_injOn_Ico p ⟨by linarith, by linarith⟩
        ⟨Int.floor_le α, Int.lt_floor_add_one α⟩
        (by simpa [cycEig, add_comm (p : ℚ), TauCeti.Hodge.spectralEigenvalue_add_int] using hμe)
  rw [Finset.sum_congr rfl hterm]
  by_cases hex : ∃ i : Idx, cycEig d i.1.1 = μ
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ i : Idx, cycEig d i.1.1 = μ → i = i₀ := fun i hi ↦
      Subtype.ext (Subtype.ext (cycEig_injOn hd_pos i.1.2 i₀.1.2 (hi.trans hi₀.symm)))
    let e1 : Module.End.eigenspace D μ ≃ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 i₀
        invFun := fun c ↦ ⟨fun i ↦ if i = i₀ then c else 0, Module.End.mem_eigenspace_iff.mpr <|
          funext fun i ↦ by by_cases h : i = i₀ <;> simp [D, h, hi₀]⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
          by_cases h : i = i₀
          · subst h; simp
          · simp only [h, ↓reduceIte]
            have hfi := congrFun (Module.End.mem_eigenspace_iff.mp f.2) i
            exact ((mul_eq_zero.mp (show (cycEig d i.1.1 - μ) * f.1 i = 0 by
              rw [sub_mul]; exact sub_eq_zero.mpr hfi)).resolve_left
              (sub_ne_zero.mpr fun he ↦ h (huniq i he))).symm
        right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e1.finrank_eq, Module.finrank_self, Nat.cast_one, Finset.sum_eq_single i₀.1.1 (fun k hk h ↦
      ite_eq_right fun ⟨hdk, hμk⟩ ↦ h (congrArg (·.1.1) (huniq ⟨⟨k, hk⟩, hdk⟩ hμk)))
      (fun h ↦ absurd i₀.1.2 h)]; simp [i₀.2, hi₀]
  · push Not at hex
    have : Subsingleton (Module.End.eigenspace D μ) := ⟨fun f g ↦ Subtype.ext <| funext fun i ↦ by
      have h0 : ∀ v : ℂ, cycEig d i.1.1 * v = μ * v → v = 0 := fun v hv ↦
        (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero]; exact hv)).resolve_left
          (sub_ne_zero.mpr (hex i))
      rw [h0 _ (congrFun (Module.End.mem_eigenspace_iff.mp f.2) i),
        h0 _ (congrFun (Module.End.mem_eigenspace_iff.mp g.2) i)]⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun ⟨hdk, hμk⟩ ↦ hex ⟨⟨k, hk⟩, hdk⟩ hμk).symm

/-- Constructive finite-dimensional zero, direct-sum, and pure cyclotomic building blocks in
`MonodromicMHSCat.{0}` with their Steenbrink Hodge spectrum formulas. -/
theorem exists_monodromic_building_blocks :
    (∃ Z : TauCeti.Hodge.MonodromicMHSCat.{0},
      Module.Finite ℂ Z.obj.complexCarrier ∧ Z.toMonodromicMHS.hodgeSpectrum = 0) ∧
    (∀ M N : TauCeti.Hodge.MonodromicMHSCat.{0},
      Module.Finite ℂ M.obj.complexCarrier → Module.Finite ℂ N.obj.complexCarrier →
      ∃ P : TauCeti.Hodge.MonodromicMHSCat.{0}, Module.Finite ℂ P.obj.complexCarrier ∧
        P.toMonodromicMHS.hodgeSpectrum =
          M.toMonodromicMHS.hodgeSpectrum + N.toMonodromicMHS.hodgeSpectrum) ∧
    (∀ (d : ℕ), 3 ≤ d → ∀ (w : ℤ) (deg : ℕ → ℤ),
      (∀ k ∈ (Finset.range d).filter (·.Coprime d), deg k + deg (d - k) = w) →
      ∃ M : TauCeti.Hodge.MonodromicMHSCat.{0}, Module.Finite ℂ M.obj.complexCarrier ∧
        M.toMonodromicMHS.hodgeSpectrum = ∑ k ∈ (Finset.range d).filter (·.Coprime d),
          AddMonoidAlgebra.single ((deg k : ℚ) + (k : ℚ) / d) 1) :=
  ⟨⟨mZero, by
      have : Subsingleton mZero.obj.ratCarrier :=
        TauCeti.Hodge.MixedHodgeStructureCat.subsingleton_zero_ratCarrier
      have : Subsingleton mZero.obj.complexCarrier :=
        (TauCeti.Hodge.rationalToComplexLinearEquiv mZero.obj.isBaseChangeRat
          mZero.obj.isBaseChangeComplex).symm.injective.subsingleton
      exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] mZero.obj.complexCarrier)
        fun x ↦ ⟨0, Subsingleton.elim _ x⟩, mZero_hodgeSpectrum⟩,
   fun M N hM hN ↦ ⟨mProd M N, inferInstanceAs
      (Module.Finite ℂ (M.obj.complexCarrier × N.obj.complexCarrier)),
      mProd_hodgeSpectrum M N hM hN⟩,
   fun d hd w deg hdeg ↦ ⟨cycMonodromic hd w deg hdeg,
      Module.Finite.of_surjective (cycEquiv hd).symm.toLinearMap (cycEquiv hd).symm.surjective,
      cycMonodromic_hodgeSpectrum hd w deg hdeg⟩⟩

end MonodromicSpectrumRealization

end AlgebraicGeometry
