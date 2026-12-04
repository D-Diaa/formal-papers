module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.PerverseICDecomposition
public import PaperLib.RepresentationTheory.NilpotentOrbit.BruhatConormal
public import PaperLib.RepresentationTheory.NilpotentOrbit.GrothendieckSpringer
public import PaperLib.RepresentationTheory.ReductiveGroup.BorelParabolicBruhat
public import PaperLib.RepresentationTheory.NilpotentOrbit.NilpotentCone
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Springer and Grothendieck–Springer Resolutions, Steinberg Variety, and Perverse Springer Actions

Building on `PaperLib.RepresentationTheory.ReductiveGroup.BorelParabolicBruhat`,
`PaperLib.AlgebraicGeometry.EtaleSixFunctors.PerverseICDecomposition`,
`PaperLib.RepresentationTheory.NilpotentOrbit.GrothendieckSpringer`,
`PaperLib.RepresentationTheory.NilpotentOrbit.BruhatConormal`, and
`PaperLib.RepresentationTheory.NilpotentOrbit.NilpotentCone`, this module develops the algebraic
and categorical foundations of Springer theory and the Kazhdan–Lusztig–Ginzburg Steinberg variety
under standard Lean axioms:

1. **Springer and Grothendieck–Springer incidence resolutions and Springer fibers**:
   the Springer nilpotent resolution `LieAlgebra.springerResolution` (`\widetilde{\mathcal{N}}`),
   its canonical closed embedding `LieAlgebra.springerToGrothendieckSpringer` into the simultaneous
   resolution `\widetilde{\mathfrak{g}}`, the nilpotent locus `LieAlgebra.nilpotentVarietyLocus`
   inside `PaperLib.NilpotentOrbit.nilpotentConePoints`, Springer fibers `LieAlgebra.springerFiber`
   (`\mathcal{B}_e`) and Grothendieck–Springer fibers `LieAlgebra.grothendieckSpringerFiber`,
   moment-fiber equivalences, and adjoint `G`-equivariance `LieAlgebra.springerFiberSmulEquiv`.
2. **Kazhdan–Lusztig–Ginzburg Steinberg variety (`LieAlgebra.steinbergVariety`)**:
   the fiber-product locus
   `Z = \widetilde{\mathcal{N}} \times_{\mathcal{N}} \widetilde{\mathcal{N}}`,
   factor-swap involution `LieAlgebra.steinbergSwapEquiv`, diagonal embedding
   `LieAlgebra.steinbergDiag` with fixed-point characterization, pullback equivalence
   `LieAlgebra.steinbergVarietyEquivPullback`, and Lie-fiber Cartesian square
   `LieAlgebra.steinbergLieFiberEquivProdSpringerFiber` (`Z_e \simeq \mathcal{B}_e \times
   \mathcal{B}_e`).
3. **Cotangent bundle identification `T^*(G/B) \simeq \widetilde{\mathcal{N}}`, Bruhat strata `Z_w`,
   and `\mathfrak{gl}_2` fiber dichotomy (`RepresentationTheory.Geometric`)**:
   well-defined coset Lie subbundles `flagSubalgebraAt`, cotangent bundle `flagCotangentBundle`
   mapping onto `coadjointNilpotentCone`, Killing/trace duality isomorphism
   `cotangentEquivSpringerResolution`, relative-position Bruhat partition `steinbergBruhatStratum`
   with conormal/orthogonal fiber identification, and an explicit `\mathfrak{gl}_2(k)` witness
   contrasting `\mathcal{B}_0` and `\mathcal{B}_{E_{01}}`.
4. **Perverse-sheaf Springer Weyl-group representations
   (`CategoryTheory.Triangulated.Recollement`)**:
   additivity, faithfulness, and fullness of `Recollement.icComplex`, endomorphism ring and
   automorphism group isomorphisms `intermediateExtensionEndRingEquiv`, `icComplexEndRingEquiv`,
   `intermediateExtensionAutMulEquiv`, and `icComplexAutMulEquiv`, Lusztig's perverse Springer
   Weyl-group extension `perverseSpringerWeylAction` with open-restriction uniqueness
   `eq_perverseSpringerWeylAction_of_jStar_comm`, and functorial stalk/hypercohomology Weyl actions
   `springerStalkWeylAction` and `springerStalkEndRingHom`.

## Main declarations

* `LieAlgebra.springerResolution`, `LieAlgebra.springerMomentMap`, `LieAlgebra.springerFlagProj`,
  `LieAlgebra.springerToGrothendieckSpringer`, `LieAlgebra.nilpotentVarietyLocus`,
  `LieAlgebra.springerFiber`, `LieAlgebra.grothendieckSpringerFiber`,
  `LieAlgebra.springerFiberEquivMomentFiber`, `LieAlgebra.springerFiberSmulEquiv`
* `LieAlgebra.steinbergVariety`, `LieAlgebra.steinbergSwapEquiv`, `LieAlgebra.steinbergDiag`,
  `LieAlgebra.steinbergVarietyEquivPullback`, `LieAlgebra.steinbergLieFiberEquivProdSpringerFiber`
* `RepresentationTheory.Geometric.flagSubalgebraAt`,
  `RepresentationTheory.Geometric.flagCotangentBundle`,
  `RepresentationTheory.Geometric.cotangentEquivSpringerResolution`,
  `RepresentationTheory.Geometric.steinbergBruhatStratum`,
  `RepresentationTheory.Geometric.gl2_springerFiber_zero_and_regular_dichotomy`
* `CategoryTheory.Triangulated.Recollement.intermediateExtensionEndRingEquiv`,
  `CategoryTheory.Triangulated.Recollement.icComplexEndRingEquiv`,
  `CategoryTheory.Triangulated.Recollement.intermediateExtensionAutMulEquiv`,
  `CategoryTheory.Triangulated.Recollement.icComplexAutMulEquiv`,
  `CategoryTheory.Triangulated.Recollement.perverseSpringerWeylAction`,
  `CategoryTheory.Triangulated.Recollement.eq_perverseSpringerWeylAction_of_jStar_comm`,
  `CategoryTheory.Triangulated.Recollement.springerStalkWeylAction`,
  `CategoryTheory.Triangulated.Recollement.springerStalkEndRingHom`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Springer and Grothendieck–Springer Resolutions and Springer Fibers -/

namespace LieAlgebra

open PaperLib.LieAlgebra

section SpringerAndGrothendieck

variable {FlagB LieG SB : Type*} [SetLike SB LieG]

/-- The **Springer nilpotent incidence resolution**
`\widetilde{\mathcal{N}} = \{(x_B, e) \in \mathcal{F}_B \times \mathfrak{g} \mid
e \in \mathfrak{n}(x_B)\}` attached to a Borel-nilradical assignment
`\mathfrak{n} : \mathcal{F}_B \to \mathcal{S}_B`. -/
def springerResolution (nilBAt : FlagB → SB) : Set (FlagB × LieG) :=
  parabolicGrothendieckSpringer nilBAt

theorem springerResolution_def (nilBAt : FlagB → SB) :
    springerResolution nilBAt = parabolicGrothendieckSpringer nilBAt := rfl

@[simp, grind =]
theorem mem_springerResolution_iff {nilBAt : FlagB → SB} {p : FlagB × LieG} :
    p ∈ springerResolution nilBAt ↔ p.2 ∈ nilBAt p.1 := Iff.rfl

/-- The **Springer moment projection** `\mu : \widetilde{\mathcal{N}} \to \mathfrak{g}` sending
`(x_B, e) \mapsto e`. -/
def springerMomentMap {nilBAt : FlagB → SB} (p : springerResolution nilBAt) : LieG :=
  parabolicGrothendieckSpringerLieProj p

theorem springerMomentMap_def (nilBAt : FlagB → SB) :
    springerMomentMap (nilBAt := nilBAt) = parabolicGrothendieckSpringerLieProj := rfl

@[simp, grind =]
theorem springerMomentMap_apply {nilBAt : FlagB → SB} (p : springerResolution nilBAt) :
    springerMomentMap p = p.1.2 := rfl

/-- The canonical flag projection `\pi_{\mathcal{N}} : \widetilde{\mathcal{N}} \to \mathcal{F}_B`
sending `(x_B, e) \mapsto x_B`. -/
def springerFlagProj {nilBAt : FlagB → SB} (p : springerResolution nilBAt) : FlagB :=
  parabolicGrothendieckSpringerFlagProj p

theorem springerFlagProj_def (nilBAt : FlagB → SB) :
    springerFlagProj (nilBAt := nilBAt) = parabolicGrothendieckSpringerFlagProj := rfl

@[simp, grind =]
theorem springerFlagProj_apply {nilBAt : FlagB → SB} (p : springerResolution nilBAt) :
    springerFlagProj p = p.1.1 := rfl

/-- Every point `p \in \widetilde{\mathcal{N}}` has `\mu(p) \in \mathfrak{n}(\pi(p))`. -/
theorem springerMomentMap_mem_nilradical {nilBAt : FlagB → SB} (p : springerResolution nilBAt) :
    springerMomentMap p ∈ nilBAt (springerFlagProj p) := p.2

/-- Canonical closed-inclusion map
`\widetilde{\mathcal{N}} \hookrightarrow \widetilde{\mathfrak{g}}` from the Springer resolution
into the Grothendieck–Springer simultaneous resolution whenever every nilradical
`\mathfrak{n}(x_B)` lies in `\mathfrak{b}(x_B)`. -/
def springerToGrothendieckSpringer {SB' : Type*} [SetLike SB' LieG]
    {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB)
    (p : springerResolution nilBAt) : parabolicGrothendieckSpringer borelAt :=
  ⟨p.1, hle p.1.1 p.2⟩

theorem springerToGrothendieckSpringer_def {SB' : Type*} [SetLike SB' LieG]
    {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB)
    (p : springerResolution nilBAt) :
    (springerToGrothendieckSpringer hle p : FlagB × LieG) = p.1 := rfl

/-- Injectivity of `springerToGrothendieckSpringer`. -/
theorem springerToGrothendieckSpringer_injective {SB' : Type*} [SetLike SB' LieG]
    {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB) :
    Function.Injective (springerToGrothendieckSpringer hle) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun q : parabolicGrothendieckSpringer borelAt ↦ q.1) h)

/-- `springerToGrothendieckSpringer` intertwines `springerMomentMap` and the Grothendieck–Springer
Lie projection. -/
@[grind =]
theorem parabolicGrothendieckSpringerLieProj_springerToGrothendieckSpringer
    {SB' : Type*} [SetLike SB' LieG] {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB)
    (p : springerResolution nilBAt) :
    parabolicGrothendieckSpringerLieProj (springerToGrothendieckSpringer hle p) =
      springerMomentMap p := rfl

/-- `springerToGrothendieckSpringer` intertwines the Borel flag projections. -/
@[grind =]
theorem parabolicGrothendieckSpringerFlagProj_springerToGrothendieckSpringer
    {SB' : Type*} [SetLike SB' LieG] {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB)
    (p : springerResolution nilBAt) :
    parabolicGrothendieckSpringerFlagProj (springerToGrothendieckSpringer hle p) =
      springerFlagProj p := rfl

/-- The **nilpotent variety locus**
`\mathcal{N} = \bigcup_{x_B \in \mathcal{F}_B} \mathfrak{n}(x_B)` swept out by the Borel
nilradicals in `\mathfrak{g}`. -/
def nilpotentVarietyLocus (nilBAt : FlagB → SB) : Set LieG :=
  ⋃ xB : FlagB, (nilBAt xB : Set LieG)

theorem nilpotentVarietyLocus_def (nilBAt : FlagB → SB) :
    nilpotentVarietyLocus nilBAt = ⋃ xB : FlagB, (nilBAt xB : Set LieG) := rfl

@[simp, grind =]
theorem mem_nilpotentVarietyLocus_iff {nilBAt : FlagB → SB} {e : LieG} :
    e ∈ nilpotentVarietyLocus nilBAt ↔ ∃ xB : FlagB, e ∈ nilBAt xB :=
  Set.mem_iUnion

/-- The image of the Springer moment map `\mu : \widetilde{\mathcal{N}} \to \mathfrak{g}` equals the
nilpotent variety locus `\mathcal{N}`. -/
theorem range_springerMomentMap_eq_nilpotentVarietyLocus (nilBAt : FlagB → SB) :
    Set.range (springerMomentMap (nilBAt := nilBAt)) = nilpotentVarietyLocus nilBAt := by
  ext e
  simp only [Set.mem_range, springerMomentMap_apply, Subtype.exists, Prod.exists,
    mem_springerResolution_iff, mem_nilpotentVarietyLocus_iff]
  exact ⟨fun ⟨xB, e', he', hEq⟩ ↦ ⟨xB, hEq ▸ he'⟩, fun ⟨xB, he⟩ ↦ ⟨xB, e, he, rfl⟩⟩

/-- Over a characteristic-zero field whose affine algebraic group Lie algebra has nondegenerate
Killing form, `nilpotentVarietyLocus` is contained in
`PaperLib.NilpotentOrbit.nilpotentConePoints`. -/
theorem nilpotentVarietyLocus_subset_nilpotentConePoints {k : Type u} [Field k] [CharZero k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    [LieAlgebra.IsKilling k (Module.Dual k (TauCeti.Bialgebra.CotangentSpace k H))]
    {FlagB : Type*}
    (nilBAt : FlagB → LieSubalgebra k (Module.Dual k (TauCeti.Bialgebra.CotangentSpace k H)))
    (hnil : ∀ xB x, x ∈ nilBAt xB → IsNilpotent (LieAlgebra.ad k _ x)) :
    nilpotentVarietyLocus nilBAt ⊆ PaperLib.NilpotentOrbit.nilpotentConePoints k H := by
  intro e he
  obtain ⟨xB₀, he₀⟩ := mem_nilpotentVarietyLocus_iff.mp he
  exact PaperLib.NilpotentOrbit.parabolicGrothendieckSpringerLieProj_mem_nilpotentConePoints
    H nilBAt hnil ⟨(xB₀, e), he₀⟩

/-- The **Springer fiber** `\mathcal{B}_e = \{x_B \in \mathcal{F}_B \mid e \in \mathfrak{n}(x_B)\}`
over `e \in \mathfrak{g}`. -/
def springerFiber (nilBAt : FlagB → SB) (e : LieG) : Set FlagB :=
  {xB : FlagB | e ∈ nilBAt xB}

theorem springerFiber_def (nilBAt : FlagB → SB) (e : LieG) :
    springerFiber nilBAt e = {xB : FlagB | e ∈ nilBAt xB} := rfl

@[simp, grind =]
theorem mem_springerFiber_iff {nilBAt : FlagB → SB} {e : LieG} {xB : FlagB} :
    xB ∈ springerFiber nilBAt e ↔ e ∈ nilBAt xB := Iff.rfl

/-- The **Grothendieck–Springer fiber**
`\mathcal{B}_x^{\mathfrak{g}} = \{x_B \in \mathcal{F}_B \mid x \in \mathfrak{b}(x_B)\}` over an
arbitrary element `x \in \mathfrak{g}`. -/
def grothendieckSpringerFiber {SB' : Type*} [SetLike SB' LieG]
    (borelAt : FlagB → SB') (x : LieG) : Set FlagB :=
  {xB : FlagB | x ∈ borelAt xB}

theorem grothendieckSpringerFiber_def {SB' : Type*} [SetLike SB' LieG]
    (borelAt : FlagB → SB') (x : LieG) :
    grothendieckSpringerFiber borelAt x = {xB : FlagB | x ∈ borelAt xB} := rfl

@[simp, grind =]
theorem mem_grothendieckSpringerFiber_iff {SB' : Type*} [SetLike SB' LieG]
    {borelAt : FlagB → SB'} {x : LieG} {xB : FlagB} :
    xB ∈ grothendieckSpringerFiber borelAt x ↔ x ∈ borelAt xB := Iff.rfl

/-- Inclusion `\mathcal{B}_e \subseteq \mathcal{B}_e^{\mathfrak{g}}` whenever `\mathfrak{n}(x_B)
\subseteq \mathfrak{b}(x_B)` for all `x_B`. -/
theorem springerFiber_subset_grothendieckSpringerFiber {SB' : Type*} [SetLike SB' LieG]
    {nilBAt : FlagB → SB} {borelAt : FlagB → SB'}
    (hle : ∀ xB : FlagB, (nilBAt xB : Set LieG) ⊆ borelAt xB) (e : LieG) :
    springerFiber nilBAt e ⊆ grothendieckSpringerFiber borelAt e :=
  fun xB hxB ↦ hle xB hxB

/-- Over `e = 0`, the Springer fiber `\mathcal{B}_0` is the full flag space `\mathcal{F}_B`. -/
@[simp]
theorem springerFiber_zero_eq_univ [Zero LieG] [ZeroMemClass SB LieG] (nilBAt : FlagB → SB) :
    springerFiber nilBAt (0 : LieG) = Set.univ :=
  Set.eq_univ_of_forall fun xB ↦ zero_mem (nilBAt xB)

/-- The Springer fiber `\mathcal{B}_e` is nonempty if and only if `e` lies in `\mathcal{N}`. -/
theorem nonempty_springerFiber_iff_mem_nilpotentVarietyLocus (nilBAt : FlagB → SB) (e : LieG) :
    (springerFiber nilBAt e).Nonempty ↔ e ∈ nilpotentVarietyLocus nilBAt := by
  simp only [Set.Nonempty, mem_springerFiber_iff, mem_nilpotentVarietyLocus_iff]

/-- Canonical bijection identifying the Springer fiber `\mathcal{B}_e` with the set-theoretic fiber
`\mu^{-1}(e)` of `springerMomentMap`. -/
def springerFiberEquivMomentFiber (nilBAt : FlagB → SB) (e : LieG) :
    springerFiber nilBAt e ≃
      {p : springerResolution nilBAt // springerMomentMap p = e} where
  toFun xB := ⟨⟨(xB.1, e), xB.2⟩, rfl⟩
  invFun p := ⟨p.1.1.1, Eq.ndrec (motive := fun z ↦ z ∈ nilBAt p.1.1.1) p.1.2 p.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl p.2.symm))

@[grind =]
theorem springerFiberEquivMomentFiber_coe (nilBAt : FlagB → SB) (e : LieG)
    (xB : springerFiber nilBAt e) :
    ((springerFiberEquivMomentFiber nilBAt e xB).1 : FlagB × LieG) = (xB.1, e) := rfl

@[grind =]
theorem springerFiberEquivMomentFiber_symm_coe (nilBAt : FlagB → SB) (e : LieG)
    (p : {p : springerResolution nilBAt // springerMomentMap p = e}) :
    ((springerFiberEquivMomentFiber nilBAt e).symm p : FlagB) = springerFlagProj p.1 := rfl

/-- Adjoint `G`-equivariance of Springer fibers: if `g \cdot e \in \mathfrak{n}(g \cdot x_B) \iff
e \in \mathfrak{n}(x_B)`, then `g \cdot x_B \in \mathcal{B}_{g \cdot e} \iff x_B \in \mathcal{B}_e`.
-/
theorem smul_mem_springerFiber_iff {G : Type*} [Group G] [MulAction G FlagB] [MulAction G LieG]
    {nilBAt : FlagB → SB}
    (hequiv : ∀ (g : G) (xB : FlagB) (e : LieG), g • e ∈ nilBAt (g • xB) ↔ e ∈ nilBAt xB)
    (g : G) (e : LieG) (xB : FlagB) :
    g • xB ∈ springerFiber nilBAt (g • e) ↔ xB ∈ springerFiber nilBAt e :=
  hequiv g xB e

/-- Group translation bijection `\mathcal{B}_e \xrightarrow{\sim} \mathcal{B}_{g \cdot e}` induced
by an adjoint-compatible `G`-action. -/
def springerFiberSmulEquiv {G : Type*} [Group G] [MulAction G FlagB] [MulAction G LieG]
    {nilBAt : FlagB → SB}
    (hequiv : ∀ (g : G) (xB : FlagB) (e : LieG), g • e ∈ nilBAt (g • xB) ↔ e ∈ nilBAt xB)
    (g : G) (e : LieG) :
    springerFiber nilBAt e ≃ springerFiber nilBAt (g • e) where
  toFun xB := ⟨g • xB.1, (hequiv g xB.1 e).mpr xB.2⟩
  invFun yB := ⟨g⁻¹ • yB.1, (hequiv g (g⁻¹ • yB.1) e).mp (by
    have hy : g • e ∈ nilBAt yB.1 := yB.2
    rwa [← smul_inv_smul g yB.1] at hy)⟩
  left_inv xB := Subtype.ext (inv_smul_smul g xB.1)
  right_inv yB := Subtype.ext (smul_inv_smul g yB.1)

@[simp, grind =]
theorem springerFiberSmulEquiv_coe {G : Type*} [Group G] [MulAction G FlagB] [MulAction G LieG]
    {nilBAt : FlagB → SB}
    (hequiv : ∀ (g : G) (xB : FlagB) (e : LieG), g • e ∈ nilBAt (g • xB) ↔ e ∈ nilBAt xB)
    (g : G) (e : LieG) (xB : springerFiber nilBAt e) :
    (springerFiberSmulEquiv hequiv g e xB).1 = g • xB.1 := rfl

end SpringerAndGrothendieck

/-! ### 2. Kazhdan–Lusztig–Ginzburg Steinberg Variety -/

section SteinbergVariety

variable {FlagB LieG SB : Type*} [SetLike SB LieG]

/-- The **Kazhdan–Lusztig–Ginzburg Steinberg variety**
`Z = \{(x_1, x_2, e) \in \mathcal{F}_B \times \mathcal{F}_B \times \mathfrak{g} \mid
e \in \mathfrak{n}(x_1) \cap \mathfrak{n}(x_2)\}` specializing `parabolicSteinbergLocus`. -/
def steinbergVariety (nilBAt : FlagB → SB) : Set (FlagB × FlagB × LieG) :=
  parabolicSteinbergLocus nilBAt nilBAt

theorem steinbergVariety_def (nilBAt : FlagB → SB) :
    steinbergVariety nilBAt = parabolicSteinbergLocus nilBAt nilBAt := rfl

@[simp, grind =]
theorem mem_steinbergVariety_iff {nilBAt : FlagB → SB} {q : FlagB × FlagB × LieG} :
    q ∈ steinbergVariety nilBAt ↔ q.2.2 ∈ nilBAt q.1 ∧ q.2.2 ∈ nilBAt q.2.1 := Iff.rfl

/-- First Borel flag projection `p_1 : Z \to \mathcal{F}_B`. -/
def steinbergFstFlagProj {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) : FlagB := q.1.1

@[simp, grind =]
theorem steinbergFstFlagProj_apply {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) :
    steinbergFstFlagProj q = q.1.1 := rfl

/-- Second Borel flag projection `p_2 : Z \to \mathcal{F}_B`. -/
def steinbergSndFlagProj {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) : FlagB := q.1.2.1

@[simp, grind =]
theorem steinbergSndFlagProj_apply {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) :
    steinbergSndFlagProj q = q.1.2.1 := rfl

/-- Common nilpotent Lie-algebra projection `\mu_Z : Z \to \mathfrak{g}`. -/
def steinbergLieProj {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) : LieG := q.1.2.2

@[simp, grind =]
theorem steinbergLieProj_apply {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) :
    steinbergLieProj q = q.1.2.2 := rfl

/-- Every point of `steinbergVariety` maps into `nilpotentVarietyLocus`. -/
theorem steinbergLieProj_mem_nilpotentVarietyLocus {nilBAt : FlagB → SB}
    (q : steinbergVariety nilBAt) :
    steinbergLieProj q ∈ nilpotentVarietyLocus nilBAt :=
  mem_nilpotentVarietyLocus_iff.mpr ⟨q.1.1, q.2.1⟩

/-- Canonical opposition/factor-swap involution `(x_1, x_2, e) \mapsto (x_2, x_1, e)` on the
Steinberg variety `Z`. -/
def steinbergSwapEquiv (nilBAt : FlagB → SB) :
    steinbergVariety nilBAt ≃ steinbergVariety nilBAt where
  toFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2), ⟨q.2.2, q.2.1⟩⟩
  invFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2), ⟨q.2.2, q.2.1⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
theorem steinbergSwapEquiv_coe (nilBAt : FlagB → SB) (q : steinbergVariety nilBAt) :
    (steinbergSwapEquiv nilBAt q : FlagB × FlagB × LieG) = (q.1.2.1, q.1.1, q.1.2.2) := rfl

/-- Involutivity of `steinbergSwapEquiv`. -/
theorem steinbergSwapEquiv_involutive (nilBAt : FlagB → SB) :
    Function.Involutive (steinbergSwapEquiv nilBAt) :=
  fun _ ↦ Subtype.ext rfl

/-- Diagonal embedding `\Delta : \widetilde{\mathcal{N}} \hookrightarrow Z` sending
`(x_B, e) \mapsto (x_B, x_B, e)` (realizing the identity convolution unit in
`H^{\mathrm{BM}}_*(Z)`). -/
def steinbergDiag (nilBAt : FlagB → SB) (p : springerResolution nilBAt) :
    steinbergVariety nilBAt :=
  ⟨(p.1.1, p.1.1, p.1.2), ⟨p.2, p.2⟩⟩

@[simp, grind =]
theorem steinbergDiag_coe (nilBAt : FlagB → SB) (p : springerResolution nilBAt) :
    (steinbergDiag nilBAt p : FlagB × FlagB × LieG) = (p.1.1, p.1.1, p.1.2) := rfl

/-- Injectivity of `steinbergDiag`. -/
theorem steinbergDiag_injective (nilBAt : FlagB → SB) :
    Function.Injective (steinbergDiag nilBAt) :=
  fun _ _ h ↦ Subtype.ext <| Prod.ext
    (congrArg (fun q : steinbergVariety nilBAt ↦ q.1.1) h)
    (congrArg (fun q : steinbergVariety nilBAt ↦ q.1.2.2) h)

/-- A point `q \in Z` lies in the diagonal image `\Delta(\widetilde{\mathcal{N}})` if and only if
it is fixed by `steinbergSwapEquiv` (equivalently `p_1(q) = p_2(q)`). -/
theorem mem_range_steinbergDiag_iff {nilBAt : FlagB → SB} (q : steinbergVariety nilBAt) :
    q ∈ Set.range (steinbergDiag nilBAt) ↔ steinbergSwapEquiv nilBAt q = q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩; rfl
  · have h12 : q.1.2.1 = q.1.1 := congrArg (fun r : steinbergVariety nilBAt ↦ r.1.1) h
    exact ⟨⟨(q.1.1, q.1.2.2), q.2.1⟩, Subtype.ext (Prod.ext rfl (Prod.ext h12.symm rfl))⟩

/-- Canonical fiber-product equivalence
`Z \simeq \widetilde{\mathcal{N}} \times_{\mathfrak{g}} \widetilde{\mathcal{N}}`. -/
def steinbergVarietyEquivPullback (nilBAt : FlagB → SB) :
    steinbergVariety nilBAt ≃
      {pair : springerResolution nilBAt × springerResolution nilBAt //
        springerMomentMap pair.1 = springerMomentMap pair.2} :=
  parabolicFiberProductEquivPullback nilBAt nilBAt

/-- Canonical bijection identifying the fiber `\mu_Z^{-1}(e)` of the Steinberg variety over
`e \in \mathfrak{g}` with the Cartesian square `\mathcal{B}_e \times \mathcal{B}_e`. -/
def steinbergLieFiberEquivProdSpringerFiber (nilBAt : FlagB → SB) (e : LieG) :
    {q : steinbergVariety nilBAt // steinbergLieProj q = e} ≃
      springerFiber nilBAt e × springerFiber nilBAt e where
  toFun q :=
    (⟨q.1.1.1, by simpa [steinbergLieProj_apply, ← q.2] using q.1.2.1⟩,
     ⟨q.1.1.2.1, by simpa [steinbergLieProj_apply, ← q.2] using q.1.2.2⟩)
  invFun p := ⟨⟨(p.1.1, p.2.1, e), ⟨p.1.2, p.2.2⟩⟩, rfl⟩
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.symm)))
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

@[grind =]
theorem steinbergLieFiberEquivProdSpringerFiber_fst_coe (nilBAt : FlagB → SB) (e : LieG)
    (q : {q : steinbergVariety nilBAt // steinbergLieProj q = e}) :
    ((steinbergLieFiberEquivProdSpringerFiber nilBAt e q).1 : FlagB) = steinbergFstFlagProj q.1 :=
  rfl

@[grind =]
theorem steinbergLieFiberEquivProdSpringerFiber_snd_coe (nilBAt : FlagB → SB) (e : LieG)
    (q : {q : steinbergVariety nilBAt // steinbergLieProj q = e}) :
    ((steinbergLieFiberEquivProdSpringerFiber nilBAt e q).2 : FlagB) = steinbergSndFlagProj q.1 :=
  rfl

end SteinbergVariety

end LieAlgebra

/-! ### 3. Cotangent Bundle `T^*(G/B) ≃ 𝒩̃`, Steinberg Bruhat Strata, and `𝔤𝔩₂` Dichotomy -/

namespace RepresentationTheory.Geometric

open PaperLib.RepresentationTheory.NilpotentOrbit

section CotangentAndBruhatStrata

variable {k G 𝔤 : Type*} [CommRing k] [Group G] [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- Well-defined `k`-submodule fiber `g \cdot \mathfrak{m} \subseteq \mathfrak{g}` at a flag coset
`c = gB \in G / B` associated to a `B`-stable Lie subalgebra `\mathfrak{m} \le \mathfrak{g}`. -/
def flagSubalgebraAt (B_grp : Subgroup G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (m : LieSubalgebra k 𝔤) (hm : ∀ h ∈ B_grp, ∀ x ∈ m, Ad h x ∈ m)
    (c : G ⧸ B_grp) : Submodule k 𝔤 :=
  Quotient.liftOn' c (fun g ↦ Submodule.map (Ad g).toLinearMap m.toSubmodule) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ B_grp := QuotientGroup.leftRel_apply.mp hrel
    have hinv : g₂⁻¹ * g₁ ∈ B_grp := by
      simpa only [mul_inv_rev, inv_inv] using inv_mem hmem
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Ad (g₂⁻¹ * g₁) x, hm _ hinv x hx, ?_⟩
      simp [map_mul]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Ad (g₁⁻¹ * g₂) x, hm _ hmem x hx, ?_⟩
      simp [map_mul]

@[simp, grind =]
theorem flagSubalgebraAt_mk (B_grp : Subgroup G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (m : LieSubalgebra k 𝔤) (hm : ∀ h ∈ B_grp, ∀ x ∈ m, Ad h x ∈ m) (g : G) :
    flagSubalgebraAt B_grp Ad m hm (g : G ⧸ B_grp) =
      Submodule.map (Ad g).toLinearMap m.toSubmodule := rfl

@[simp, grind =]
theorem flagSubalgebraAt_smul (B_grp : Subgroup G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (m : LieSubalgebra k 𝔤) (hm : ∀ h ∈ B_grp, ∀ x ∈ m, Ad h x ∈ m)
    (g : G) (c : G ⧸ B_grp) :
    flagSubalgebraAt B_grp Ad m hm (g • c) =
      Submodule.map (Ad g).toLinearMap (flagSubalgebraAt B_grp Ad m hm c) := by
  refine Quotient.inductionOn' c fun x ↦ ?_
  change flagSubalgebraAt B_grp Ad m hm ((g * x : G) : G ⧸ B_grp) = _
  rw [flagSubalgebraAt_mk, flagSubalgebraAt_mk]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Ad x z, ⟨z, hz, rfl⟩, by simp [map_mul]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [map_mul]⟩

/-- The **cotangent bundle of the flag quotient**
`T^*(G/B) = \{(c, \omega) \in (G/B) \times \mathfrak{g}^* \mid
\omega \in (\mathrm{Ad}(c)\mathfrak{b})^\perp\}`. -/
def flagCotangentBundle (B_grp : Subgroup G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b) :
    Set ((G ⧸ B_grp) × Module.Dual k 𝔤) :=
  {p | p.2 ∈ (flagSubalgebraAt B_grp Ad b hb p.1).dualAnnihilator}

@[simp, grind =]
theorem mem_flagCotangentBundle_iff {B_grp : Subgroup G} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} {hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b}
    {p : (G ⧸ B_grp) × Module.Dual k 𝔤} :
    p ∈ flagCotangentBundle B_grp Ad b hb ↔
      p.2 ∈ (flagSubalgebraAt B_grp Ad b hb p.1).dualAnnihilator := Iff.rfl

/-- Coadjoint moment projection `\mu^* : T^*(G/B) \to \mathfrak{g}^*` sending `(c, \omega) \mapsto
\omega`. -/
def flagCotangentMomentMap {B_grp : Subgroup G} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} {hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b}
    (p : flagCotangentBundle B_grp Ad b hb) : Module.Dual k 𝔤 := p.1.2

@[simp, grind =]
theorem flagCotangentMomentMap_apply {B_grp : Subgroup G} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} {hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b}
    (p : flagCotangentBundle B_grp Ad b hb) :
    flagCotangentMomentMap p = p.1.2 := rfl

section FieldCotangentDuality

variable {F : Type*} [Field F] {𝔤F : Type*} [LieRing 𝔤F] [LieAlgebra F 𝔤F]

/-- The image of the coadjoint moment map `\mu^* : T^*(G/B) \to \mathfrak{g}^*` equals the
coadjoint nilpotent cone `coadjointNilpotentCone Ad b`. -/
theorem range_flagCotangentMomentMap_eq_coadjointNilpotentCone (B_grp : Subgroup G)
    (Ad : G →* (𝔤F ≃ₗ[F] 𝔤F)) (b : LieSubalgebra F 𝔤F)
    (hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b) :
    Set.range (flagCotangentMomentMap (B_grp := B_grp) (Ad := Ad) (b := b) (hb := hb)) =
      coadjointNilpotentCone Ad b := by
  ext ω
  simp only [Set.mem_range, flagCotangentMomentMap_apply, Subtype.exists, Prod.exists,
    mem_flagCotangentBundle_iff, coadjointNilpotentCone_def, Set.mem_iUnion, SetLike.mem_coe]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨(g : G ⧸ B_grp), ω, hg, rfl⟩⟩
  rintro ⟨c, _, hω, rfl⟩
  refine Quotient.inductionOn' c (fun g hg ↦ ⟨g, hg⟩) hω

/-- **Cotangent–Springer isomorphism (`T^*(G/B) \simeq \widetilde{\mathcal{N}}`)**: under a
nondegenerate reflexive `Ad`-invariant bilinear form `form` identifying `\mathfrak{b}^\perp` with
the nilradical `\mathfrak{n}`, `form.toDual` induces a canonical bijection from the Springer
resolution onto `T^*(G/B)`. -/
noncomputable def cotangentEquivSpringerResolution [FiniteDimensional F 𝔤F]
    (B_grp : Subgroup G) (Ad : G →* (𝔤F ≃ₗ[F] 𝔤F))
    (b n : LieSubalgebra F 𝔤F)
    (hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b)
    (hn : ∀ h ∈ B_grp, ∀ x ∈ n, Ad h x ∈ n)
    {form : LinearMap.BilinForm F 𝔤F} (hNondegen : form.Nondegenerate) (hRefl : form.IsRefl)
    (hInv : ∀ g x y, form (Ad g x) (Ad g y) = form x y)
    (horth : form.orthogonal b.toSubmodule = n.toSubmodule) :
    LieAlgebra.springerResolution (flagSubalgebraAt B_grp Ad n hn) ≃
      flagCotangentBundle B_grp Ad b hb where
  toFun p := ⟨(p.1.1, form.toDual hNondegen p.1.2), by
    rcases p with ⟨⟨c, e⟩, hp⟩
    refine Quotient.inductionOn' c (fun g hp ↦ ?_) hp
    change e ∈ flagSubalgebraAt B_grp Ad n hn (g : G ⧸ B_grp) at hp
    change form.toDual hNondegen e ∈
      (flagSubalgebraAt B_grp Ad b hb (g : G ⧸ B_grp)).dualAnnihilator
    rw [flagSubalgebraAt_mk] at hp ⊢
    rw [← horth, ← orthogonal_map_eq_map_orthogonal hInv g b.toSubmodule] at hp
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    exact hRefl y e (hp y hy)⟩
  invFun q := ⟨(q.1.1, (form.toDual hNondegen).symm q.1.2), by
    rcases q with ⟨⟨c, ω⟩, hq⟩
    refine Quotient.inductionOn' c (fun g hq ↦ ?_) hq
    change ω ∈ (flagSubalgebraAt B_grp Ad b hb (g : G ⧸ B_grp)).dualAnnihilator at hq
    change (form.toDual hNondegen).symm ω ∈ flagSubalgebraAt B_grp Ad n hn (g : G ⧸ B_grp)
    rw [flagSubalgebraAt_mk] at hq ⊢
    rw [Submodule.mem_dualAnnihilator] at hq
    rw [← horth, ← orthogonal_map_eq_map_orthogonal hInv g b.toSubmodule]
    intro y hy
    apply hRefl
    have heval := hq y hy
    simpa [LinearMap.BilinForm.toDual_def] using
      (congrArg (fun φ : Module.Dual F 𝔤F ↦ φ y)
        ((form.toDual hNondegen).apply_symm_apply ω)).trans heval⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((form.toDual hNondegen).symm_apply_apply p.1.2))
  right_inv q := Subtype.ext (Prod.ext rfl ((form.toDual hNondegen).apply_symm_apply q.1.2))

/-- `cotangentEquivSpringerResolution` intertwines the Springer moment map `\mu` and the coadjoint
moment map `\mu^*` via `form.toDual`. -/
@[grind =]
theorem cotangentEquivSpringerResolution_moment [FiniteDimensional F 𝔤F]
    (B_grp : Subgroup G) (Ad : G →* (𝔤F ≃ₗ[F] 𝔤F))
    (b n : LieSubalgebra F 𝔤F)
    (hb : ∀ h ∈ B_grp, ∀ x ∈ b, Ad h x ∈ b)
    (hn : ∀ h ∈ B_grp, ∀ x ∈ n, Ad h x ∈ n)
    {form : LinearMap.BilinForm F 𝔤F} (hNondegen : form.Nondegenerate) (hRefl : form.IsRefl)
    (hInv : ∀ g x y, form (Ad g x) (Ad g y) = form x y)
    (horth : form.orthogonal b.toSubmodule = n.toSubmodule)
    (p : LieAlgebra.springerResolution (flagSubalgebraAt B_grp Ad n hn)) :
    flagCotangentMomentMap
        (cotangentEquivSpringerResolution B_grp Ad b n hb hn hNondegen hRefl hInv horth p) =
      form.toDual hNondegen (LieAlgebra.springerMomentMap p) := rfl

end FieldCotangentDuality

/-- The **Steinberg Bruhat relative-position stratum** `Z_w \subseteq Z` over a Tits system `T`,
consisting of triples `(c_1, c_2, e) \in Z` of Weyl distance `d_W(c_1, c_2) = w`. -/
def steinbergBruhatStratum (T : TauCeti.TitsSystem G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (n : LieSubalgebra k 𝔤) (hn : ∀ h ∈ T.subgroupB, ∀ x ∈ n, Ad h x ∈ n)
    (w : T.WeylGroup) :
    Set (LieAlgebra.steinbergVariety (flagSubalgebraAt T.subgroupB Ad n hn)) :=
  {q | PaperLib.TitsSystem.weylDist T q.1.1 q.1.2.1 = w}

@[simp, grind =]
theorem mem_steinbergBruhatStratum_iff {T : TauCeti.TitsSystem G} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {n : LieSubalgebra k 𝔤} {hn : ∀ h ∈ T.subgroupB, ∀ x ∈ n, Ad h x ∈ n}
    {w : T.WeylGroup}
    {q : LieAlgebra.steinbergVariety (flagSubalgebraAt T.subgroupB Ad n hn)} :
    q ∈ steinbergBruhatStratum T Ad n hn w ↔
      PaperLib.TitsSystem.weylDist T q.1.1 q.1.2.1 = w := Iff.rfl

/-- Distinct Weyl elements index disjoint Steinberg Bruhat strata `Z_u \cap Z_v = \emptyset`. -/
theorem pairwise_disjoint_steinbergBruhatStratum (T : TauCeti.TitsSystem G)
    (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (n : LieSubalgebra k 𝔤)
    (hn : ∀ h ∈ T.subgroupB, ∀ x ∈ n, Ad h x ∈ n) :
    Pairwise (Function.onFun Disjoint (steinbergBruhatStratum T Ad n hn)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The Steinberg variety `Z` is partitioned by its Bruhat relative-position strata `Z_w`. -/
theorem iUnion_steinbergBruhatStratum_eq_univ (T : TauCeti.TitsSystem G)
    (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (n : LieSubalgebra k 𝔤)
    (hn : ∀ h ∈ T.subgroupB, ∀ x ∈ n, Ad h x ∈ n) :
    (⋃ w : T.WeylGroup, steinbergBruhatStratum T Ad n hn w) = Set.univ :=
  Set.eq_univ_of_forall fun q ↦
    Set.mem_iUnion.mpr ⟨PaperLib.TitsSystem.weylDist T q.1.1 q.1.2.1, rfl⟩

/-- At flag pair `(B, gB)`, the fiber of the Steinberg variety equals the intersection of
nilradicals `\mathfrak{n} \cap \mathrm{Ad}(g)\mathfrak{n}`. -/
theorem mem_steinbergVariety_mk_iff_inf (B_grp : Subgroup G) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (n : LieSubalgebra k 𝔤) (hn : ∀ h ∈ B_grp, ∀ x ∈ n, Ad h x ∈ n) (g : G) (e : 𝔤) :
    (((1 : G) : G ⧸ B_grp), (g : G ⧸ B_grp), e) ∈
        LieAlgebra.steinbergVariety (flagSubalgebraAt B_grp Ad n hn) ↔
      e ∈ n.toSubmodule ⊓ Submodule.map (Ad g).toLinearMap n.toSubmodule := by
  change (e ∈ flagSubalgebraAt B_grp Ad n hn ((1 : G) : G ⧸ B_grp) ∧
    e ∈ flagSubalgebraAt B_grp Ad n hn (g : G ⧸ B_grp)) ↔ _
  rw [flagSubalgebraAt_mk, flagSubalgebraAt_mk, map_one]
  simp [Submodule.mem_inf]

end CotangentAndBruhatStrata

/-- **Concrete `\mathfrak{gl}_2(k)` Springer fiber dichotomy**: over any nontrivial commutative ring
`k`, for standard and opposite nilradicals `\mathfrak{n}^+` (strictly upper-triangular) and
`\mathfrak{n}^-` (strictly lower-triangular) in `\mathfrak{gl}_2(k)`:
1. The regular nilpotent matrix `E_{01} = \mathrm{single}\;0\;1\;1` is nonzero and nilpotent;
2. Over `0`, both standard and opposite flags belong to the Springer fiber `\mathcal{B}_0`;
3. Over `E_{01}`, the standard flag belongs to `\mathcal{B}_{E_{01}}` whereas the opposite flag does
   not, witnessing fiber shrinkage from `0` to the regular nilpotent orbit. -/
theorem gl2_springerFiber_zero_and_regular_dichotomy (k : Type u) [CommRing k] [Nontrivial k] :
    let swapGL : Matrix.GeneralLinearGroup (Fin 2) k :=
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let nilAt : Bool → Submodule k (Matrix (Fin 2) (Fin 2) k) := fun flag ↦
      if flag then strictUpperTriangularSubmodule 2 k
      else Submodule.map (glAdjointAction 2 k swapGL).toLinearMap
        (strictUpperTriangularSubmodule 2 k)
    let eReg : Matrix (Fin 2) (Fin 2) k := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)
    eReg ≠ 0 ∧ eReg ∈ nilpotentMatrixCone 2 k ∧
      true ∈ LieAlgebra.springerFiber nilAt 0 ∧ false ∈ LieAlgebra.springerFiber nilAt 0 ∧
      true ∈ LieAlgebra.springerFiber nilAt eReg ∧
      false ∉ LieAlgebra.springerFiber nilAt eReg := by
  intro swapGL nilAt eReg
  have he_ne : eReg ≠ 0 := fun h ↦
    (one_ne_zero : (1 : k) ≠ 0) (by
      simpa [eReg] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M (0 : Fin 2) (1 : Fin 2)) h)
  have he_up : eReg ∈ strictUpperTriangularSubmodule 2 k := by
    rw [mem_strictUpperTriangularSubmodule]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eReg]
  have he_nil : eReg ∈ nilpotentMatrixCone 2 k :=
    isNilpotent_of_mem_strictUpperTriangular he_up
  refine ⟨he_ne, he_nil, zero_mem (nilAt true), zero_mem (nilAt false), he_up, ?_⟩
  rintro ⟨A, hA, hEq⟩
  change A ∈ strictUpperTriangularSubmodule 2 k at hA
  rw [mem_strictUpperTriangularSubmodule] at hA
  change (glAdjointAction 2 k swapGL) A = eReg at hEq
  rw [glAdjointAction_apply] at hEq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M (0 : Fin 2) (1 : Fin 2)) hEq
  have hinv_coe : ((swapGL⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![0, 1; 1, 0] := rfl
  have hcoe : (swapGL : Matrix (Fin 2) (Fin 2) k) = !![0, 1; 1, 0] := rfl
  rw [hcoe, hinv_coe] at h01
  have hcalc : (!![(0 : k), 1; 1, 0] * A * !![(0 : k), 1; 1, 0]) (0 : Fin 2) (1 : Fin 2) =
      A (1 : Fin 2) (0 : Fin 2) := by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hcalc] at h01
  have he01 : eReg (0 : Fin 2) (1 : Fin 2) = 1 := by simp [eReg]
  rw [he01] at h01
  exact (one_ne_zero : (1 : k) ≠ 0) (h01.symm.trans (hA (1 : Fin 2) (0 : Fin 2) (by decide)))

end RepresentationTheory.Geometric

/-! ### 4. Perverse-Sheaf Springer Weyl-Group Representations -/

namespace CategoryTheory.Triangulated.Recollement

open CategoryTheory Category Limits Pretriangulated Triangulated
open PaperLib.CategoryTheory.Triangulated.Recollement

section PerverseSpringerWeyl

variable {D_Z : Type u₁} {D_X : Type u} {D_U : Type u₂}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
  [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U) (t_Z : TStructure D_Z) (t_U : TStructure D_U)

/-- Additivity of the BBDG intermediate extension functor `j_{!*}` on morphisms. -/
theorem intermediateExtension_map_add {F₁ F₂ : t_U.heart.FullSubcategory} (f g : F₁ ⟶ F₂) :
    (R.intermediateExtension t_Z t_U).map (f + g) =
      (R.intermediateExtension t_Z t_U).map f + (R.intermediateExtension t_Z t_U).map g := by
  rw [← cancel_mono ((R.intermediateExtensionι t_Z t_U).app F₂),
    (R.intermediateExtensionι t_Z t_U).naturality, Preadditive.add_comp,
    (R.intermediateExtensionι t_Z t_U).naturality, (R.intermediateExtensionι t_Z t_U).naturality,
    Functor.map_add, Preadditive.comp_add]

/-- Faithfulness of the derived intersection cohomology functor `icComplex R t_Z t_U`. -/
instance instFaithfulICComplex [IsTriangulated D_U] :
    (icComplex R t_Z t_U).Faithful := by
  rw [icComplex_def R]
  infer_instance

/-- Fullness of the derived intersection cohomology functor `icComplex R t_Z t_U`. -/
noncomputable instance instFullICComplex [IsTriangulated D_Z] [IsTriangulated D_U] :
    (icComplex R t_Z t_U).Full := by
  rw [icComplex_def R]
  infer_instance

/-- Additivity of `icComplex R t_Z t_U` on morphisms. -/
theorem icComplex_map_add {F₁ F₂ : t_U.heart.FullSubcategory} (f g : F₁ ⟶ F₂) :
    (icComplex R t_Z t_U).map (f + g) =
      (icComplex R t_Z t_U).map f + (icComplex R t_Z t_U).map g := by
  change ((R.intermediateExtension t_Z t_U).map (f + g)).hom =
    ((R.intermediateExtension t_Z t_U).map f + (R.intermediateExtension t_Z t_U).map g).hom
  rw [R.intermediateExtension_map_add t_Z t_U f g]

/-- Canonical endomorphism ring isomorphism `End(F) ≃+* End(j_{!*} F)` induced by full faithfulness
and additivity of `R.intermediateExtension`. -/
noncomputable def intermediateExtensionEndRingEquiv [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) :
    End F ≃+* End ((R.intermediateExtension t_Z t_U).obj F) where
  toFun f := .of ((R.intermediateExtension t_Z t_U).map f.asHom)
  invFun g := .of ((R.intermediateExtension t_Z t_U).preimage g.asHom)
  left_inv f := End.ext ((R.intermediateExtension t_Z t_U).preimage_map f.asHom)
  right_inv g := End.ext ((R.intermediateExtension t_Z t_U).map_preimage g.asHom)
  map_mul' f g := End.ext ((R.intermediateExtension t_Z t_U).map_comp g.asHom f.asHom)
  map_add' f g := End.ext (R.intermediateExtension_map_add t_Z t_U f.asHom g.asHom)

@[simp, grind =]
theorem intermediateExtensionEndRingEquiv_asHom [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) (f : End F) :
    (R.intermediateExtensionEndRingEquiv t_Z t_U F f).asHom =
      (R.intermediateExtension t_Z t_U).map f.asHom := rfl

/-- Canonical endomorphism ring isomorphism `End(F) ≃+* End(IC(F))` in the triangulated category
`D_X`, realizing Lusztig's group-algebra isomorphism
`k[W] ≃ End(IC(\pi_* k_{\widetilde{\mathfrak{g}}_{\mathrm{rs}}}))` whenever `End(F) ≃ k[W]`. -/
noncomputable def icComplexEndRingEquiv [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) :
    End F ≃+* End ((icComplex R t_Z t_U).obj F) where
  toFun f := .of ((icComplex R t_Z t_U).map f.asHom)
  invFun g := .of ((icComplex R t_Z t_U).preimage g.asHom)
  left_inv f := End.ext ((icComplex R t_Z t_U).preimage_map f.asHom)
  right_inv g := End.ext ((icComplex R t_Z t_U).map_preimage g.asHom)
  map_mul' f g := End.ext ((icComplex R t_Z t_U).map_comp g.asHom f.asHom)
  map_add' f g := End.ext (R.icComplex_map_add t_Z t_U f.asHom g.asHom)

@[simp, grind =]
theorem icComplexEndRingEquiv_asHom [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) (f : End F) :
    (R.icComplexEndRingEquiv t_Z t_U F f).asHom = (icComplex R t_Z t_U).map f.asHom := rfl

/-- Automorphism group isomorphism `Aut(F) ≃* Aut(j_{!*} F)`. -/
noncomputable def intermediateExtensionAutMulEquiv [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) :
    Aut F ≃* Aut ((R.intermediateExtension t_Z t_U).obj F) :=
  let hff := Functor.FullyFaithful.ofFullyFaithful (R.intermediateExtension t_Z t_U)
  hff.autMulEquivOfFullyFaithful F

/-- Automorphism group isomorphism `Aut(F) ≃* Aut(IC(F))` in `D_X`. -/
noncomputable def icComplexAutMulEquiv [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) :
    Aut F ≃* Aut ((icComplex R t_Z t_U).obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful (icComplex R t_Z t_U)).autMulEquivOfFullyFaithful F

@[simp, grind =]
theorem icComplexAutMulEquiv_hom [IsTriangulated D_Z] [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) (α : Aut F) :
    (R.icComplexAutMulEquiv t_Z t_U F α).asIso.hom = (icComplex R t_Z t_U).map α.asIso.hom := rfl

/-- **Lusztig's Perverse Springer Weyl-Group Extension**: given a group `W` acting by deck
automorphisms `\rho : W \to^* \mathrm{Aut}(F)` on an open-stratum heart object
`F \in D_U^\heartsuit` (such as
`\pi_* \underline{k}_{\widetilde{\mathfrak{g}}_{\mathrm{rs}}}[d]`), functorial intermediate
extension canonically equips `IC(F)` with a `W`-action `W \to^* \mathrm{Aut}(IC(F))`. -/
noncomputable def perverseSpringerWeylAction [IsTriangulated D_Z] [IsTriangulated D_U]
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F) :
    W →* Aut ((icComplex R t_Z t_U).obj F) :=
  (R.icComplexAutMulEquiv t_Z t_U F).toMonoidHom.comp ρ

@[simp, grind =]
theorem perverseSpringerWeylAction_hom [IsTriangulated D_Z] [IsTriangulated D_U]
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F) (w : W) :
    (R.perverseSpringerWeylAction t_Z t_U ρ w).asIso.hom =
      (icComplex R t_Z t_U).map (ρ w).asIso.hom := rfl

/-- Open restriction `j^*` intertwines `perverseSpringerWeylAction` with the deck action `\rho` on
`F` via `jStarICComplexIso`. -/
theorem jStar_perverseSpringerWeylAction [IsTriangulated D_Z] [IsTriangulated D_U]
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F) (w : W) :
    R.jStar.map (R.perverseSpringerWeylAction t_Z t_U ρ w).asIso.hom ≫
        (jStarICComplexIso R t_Z t_U).hom.app F =
      (jStarICComplexIso R t_Z t_U).hom.app F ≫ t_U.heart.ι.map (ρ w).asIso.hom :=
  (jStarICComplexIso R t_Z t_U).hom.naturality (ρ w).asIso.hom

/-- **Uniqueness of the Perverse Springer `W`-Action**: any `W`-action `\rho'` on `IC(F)` whose
open restriction `j^*` intertwines `\rho` via `jStarICComplexIso` coincides with
`perverseSpringerWeylAction`. -/
theorem eq_perverseSpringerWeylAction_of_jStar_comm [IsTriangulated D_Z] [IsTriangulated D_U]
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F)
    (ρ' : W →* Aut ((icComplex R t_Z t_U).obj F))
    (hcomm : ∀ w : W,
      R.jStar.map (ρ' w).asIso.hom ≫ (jStarICComplexIso R t_Z t_U).hom.app F =
        (jStarICComplexIso R t_Z t_U).hom.app F ≫ t_U.heart.ι.map (ρ w).asIso.hom) :
    ρ' = R.perverseSpringerWeylAction t_Z t_U ρ := by
  ext w : 1
  apply Aut.ext
  apply Iso.ext
  obtain ⟨g, hg⟩ := (icComplex R t_Z t_U).map_surjective (ρ' w).asIso.hom
  rw [← hg, R.perverseSpringerWeylAction_hom]
  congr 1
  apply t_U.heart.ι.map_injective
  rw [← cancel_epi ((jStarICComplexIso R t_Z t_U).hom.app F), ← hcomm w, ← hg]
  exact ((jStarICComplexIso R t_Z t_U).hom.naturality g).symm

/-- **Functorial Springer Stalk/Hypercohomology `W`-Representation**: applying any functor
`H : D_X \⥤ A` (such as closed-fiber restriction followed by degree-`m` cohomology
`H^m(\mathcal{B}_e, -)` via proper base change) to `perverseSpringerWeylAction` yields the induced
Weyl-group representation `W \to^* \mathrm{Aut}(H(IC(F)))`. -/
noncomputable def springerStalkWeylAction [IsTriangulated D_Z] [IsTriangulated D_U]
    {A : Type*} [Category* A] (H : D_X ⥤ A)
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F) :
    W →* Aut (H.obj ((icComplex R t_Z t_U).obj F)) :=
  (H.mapAut ((icComplex R t_Z t_U).obj F)).comp (R.perverseSpringerWeylAction t_Z t_U ρ)

@[simp, grind =]
theorem springerStalkWeylAction_hom [IsTriangulated D_Z] [IsTriangulated D_U]
    {A : Type*} [Category* A] (H : D_X ⥤ A)
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory} (ρ : W →* Aut F) (w : W) :
    (R.springerStalkWeylAction t_Z t_U H ρ w).asIso.hom =
      H.map ((icComplex R t_Z t_U).map (ρ w).asIso.hom) := rfl

/-- Ring homomorphism `End(F) →+* End(H(IC(F)))` induced by any additive stalk/cohomology functor
`H : D_X \⥤ A`. -/
noncomputable def springerStalkEndRingHom
    {A : Type*} [Category* A] [Preadditive A] (H : D_X ⥤ A) [H.Additive]
    (F : t_U.heart.FullSubcategory) :
    End F →+* End (H.obj ((icComplex R t_Z t_U).obj F)) where
  toFun f := .of (H.map ((icComplex R t_Z t_U).map f.asHom))
  map_one' := End.ext (by simp)
  map_mul' f g := End.ext (by simp [(icComplex R t_Z t_U).map_comp])
  map_zero' := End.ext (by
    have h0 : (icComplex R t_Z t_U).map (0 : F ⟶ F) = 0 :=
      left_eq_add.mp (by simpa only [add_zero] using R.icComplex_map_add t_Z t_U (0 : F ⟶ F) 0)
    simp [h0])
  map_add' f g := End.ext (by simp [R.icComplex_map_add, Functor.map_add])

@[simp, grind =]
theorem springerStalkEndRingHom_asHom
    {A : Type*} [Category* A] [Preadditive A] (H : D_X ⥤ A) [H.Additive]
    (F : t_U.heart.FullSubcategory) (f : End F) :
    (R.springerStalkEndRingHom t_Z t_U H F f).asHom =
      H.map ((icComplex R t_Z t_U).map f.asHom) := rfl

end PerverseSpringerWeyl

end CategoryTheory.Triangulated.Recollement
