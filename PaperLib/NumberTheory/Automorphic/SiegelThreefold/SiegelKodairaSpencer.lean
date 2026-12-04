/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.AbelianTangent
public import PaperLib.AlgebraicGeometry.Deformation.InfinitesimalLifting
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Dual

/-!
# First-Order Deformations, Tangent Cohomology, and Kodaira--Spencer Theory for Abelian Varieties

Develops the scheme-theoretic first-order deformation theory and Kodaira--Spencer classification
for abelian varieties $A / k$ of arbitrary genus $g$ (and in particular abelian surfaces $g = 2$)
over square-zero Artin extensions $k \oplus I$ (specializing to dual numbers $k[\varepsilon]$ and
$k \oplus M^*$), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Square-Zero Infinitesimal Thickenings and Pointed First-Order Deformations**:
   constructs the square-zero base scheme `siegelSqZeroSpec k I`, proves that
   `siegelSqZeroClosedImm k I : Spec k ⟶ Spec(k ⊕ I)` is an `IsFirstOrderThickening`, defines
   scheme-theoretic pointed flat first-order deformations `SiegelFirstOrderDeform A I`, their
   isomorphisms `SiegelFirstOrderDeform.Iso`, the trivial product deformation
   `SiegelFirstOrderDeform.trivial`, covariant base change along any $k$-linear map
   $\varphi : I \to_k J$, and directional pullbacks along $l \in M$ (`Dual.eval k M l`).
2. **Affine Automorphism--Derivation Equivalence and Smooth Local Triviality**:
   establishes the exact group/module equivalence `siegelSqZeroAutEquivDer` between
   $(k \oplus I)$-algebra automorphisms of $R \oplus (R \otimes_k I)$ reducing to $\mathrm{id}_R$
   and $\mathrm{Der}_k(R, R \otimes_k I)$, and proves unconditionally via formal smoothness and
   flatness (`siegelSmoothAffine_exists_trivialization`) that every flat square-zero deformation
   of a formally smooth $k$-algebra is trivial.
3. **Translation-Invariant Tangent Sheaf and Cohomology Identification**:
   defines `siegelTangentSheaf A := 𝓗om(Ω_{A/k}, 𝒪_A)`, proves quasi-coherence, derives the
   tangent-bundle trivialization $\mathcal{T}_{A/k} \cong \mathcal{O}_A^{\oplus g}$ from any
   translation-invariant cotangent framing $\Omega^1_{A/k} \cong \mathcal{O}_A^{\oplus g}$, and
   constructs the $k$-linear cohomology identifications
   $\check{H}^1(\mathcal{U}, \mathcal{T}_{A/k}) \simeq_k H^1(A, \mathcal{T}_{A/k}) \simeq_k
   \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee, H^1(A, \mathcal{O}_A))$ of dimension $g^2$ ($= 4$ for
   $g = 2$).
4. **Pointed Zero-Section Translation and Kodaira--Spencer Evaluation Maps**:
   introduces finite affine open covers `SiegelAffineCover A`, constructs the pullback group-scheme
   translation `siegelZeroSectionTranslateIso` upgrading any unpointed trivialization of
   $A_\varepsilon$ to a pointed deformation isomorphism preserving the zero section, defines the
   $k$-linear derivation evaluation maps `siegelDerEval` and `siegelDerDirEval`, and transports
   Čech Kodaira--Spencer maps into $\mathrm{Hom}_k(I^*, \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee,
   H^1(A, \mathcal{O}_A)))$ and $\mathrm{Hom}_k(M, \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee,
   H^1(A, \mathcal{O}_A)))$ (`siegelKodairaSpencerDualMap`, `siegelKodairaSpencerDirMap`).

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, Ch. I, ISBN 978-3-662-02632-8,
  doi:10.1007/978-3-662-02632-8, MR1083353, Zbl 0744.14031.
* F. Oort, *Finite group schemes, local moduli for abelian varieties, and lifting problems*,
  Compositio Math. **23** (1971), no. 3, 265--296, MR0301026, Zbl 0223.14024.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren Math. Wiss. **334**,
  Springer-Verlag, Berlin, 2006, §§1.2, 2.4, ISBN 978-3-540-30608-5,
  doi:10.1007/978-3-540-30615-3, MR2247603, Zbl 1102.14001.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Stud. Math. **5**, Oxford Univ. Press,
  London, 1970, MR0282985, Zbl 0223.14022.

## Tags

abelian variety, first-order deformation, Kodaira-Spencer class, tangent sheaf, Cech cohomology
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Square-Zero Infinitesimal Thickenings and First-Order Deformations -/

section SquareZeroDeforms

section BaseThickening

variable (k I : Type u) [Field k] [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I]
  [IsCentralScalar k I]

/-- The affine square-zero thickening base scheme $\mathrm{Spec}(k \oplus I)$ associated to a
$k$-vector space $I$. -/
abbrev siegelSqZeroSpec : Scheme.{u} :=
  Spec (CommRingCat.of (TrivSqZeroExt k I))

/-- The closed immersion $\mathrm{Spec}(k) \hookrightarrow \mathrm{Spec}(k \oplus I)$ induced by
the augmentation projection $k \oplus I \twoheadrightarrow k$. -/
@[expose] def siegelSqZeroClosedImm : Spec (CommRingCat.of k) ⟶ siegelSqZeroSpec k I :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k I).toRingHom)

/-- The structural projection $\mathrm{Spec}(k \oplus I) \to \mathrm{Spec}(k)$ induced by the
canonical $k$-algebra inclusion $k \hookrightarrow k \oplus I$. -/
@[expose] def siegelSqZeroStruct : siegelSqZeroSpec k I ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k I)))

/-- The closed immersion $\mathrm{Spec}(k) \hookrightarrow \mathrm{Spec}(k \oplus I)$ is a
first-order thickening (`IsFirstOrderThickening`). -/
instance siegelSqZeroClosedImm_isFirstOrderThickening :
    IsFirstOrderThickening (siegelSqZeroClosedImm k I) := by
  rw [siegelSqZeroClosedImm,
    IsFirstOrderThickening.SpecMap_iff _ TrivSqZeroExt.fst_surjective]
  ext x
  simp only [Ideal.mem_bot, CommRingCat.hom_ofHom]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha0 : a.fst = 0 := by simpa [RingHom.mem_ker] using ha
      have hb0 : b.fst = 0 := by simpa [RingHom.mem_ker] using hb
      ext
      · simp [ha0]
      · simp [ha0, hb0]
    · intro a b ha hb
      rw [ha, hb, add_zero]
  · intro hx
    rw [hx]
    exact Submodule.zero_mem _

/-- The closed immersion $\mathrm{Spec}(k) \hookrightarrow \mathrm{Spec}(k \oplus I)$ is a section
of the structural projection $\mathrm{Spec}(k \oplus I) \to \mathrm{Spec}(k)$. -/
@[simp, reassoc]
theorem siegelSqZeroClosedImm_comp_struct :
    siegelSqZeroClosedImm k I ≫ siegelSqZeroStruct k I = 𝟙 (Spec (CommRingCat.of k)) := by
  rw [siegelSqZeroClosedImm, siegelSqZeroStruct, ← Spec.map_comp, ← Spec.map_id]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
  simp

end BaseThickening

/-- Functorial base-change morphism $\mathrm{Spec}(k \oplus J) \to \mathrm{Spec}(k \oplus I)$
induced by a $k$-linear map $\varphi : I \to_k J$. -/
@[expose] def siegelSqZeroBaseChange {k I J : Type u} [Field k] [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J]
    [IsCentralScalar k J] (φ : I →ₗ[k] J) :
    siegelSqZeroSpec k J ⟶ siegelSqZeroSpec k I :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map φ).toRingHom)

/-- Directional base-change morphism $\mathrm{Spec}(k[\varepsilon]) \to \mathrm{Spec}(k \oplus M^*)$
associated to a tangent direction $l \in M$ via evaluation `Module.Dual.eval k M l`. -/
@[expose] def siegelSqZeroDirEval {k : Type u} [Field k] (M : Type u) [AddCommGroup M] [Module k M]
    (l : M) :
    siegelSqZeroSpec k k ⟶ siegelSqZeroSpec k (Module.Dual k M) :=
  siegelSqZeroBaseChange (Module.Dual.eval k M l)

/-- Base change along $\varphi : I \to_k J$ commutes with the special-fiber closed immersions. -/
@[simp, reassoc]
theorem siegelSqZeroClosedImm_comp_baseChange {k I J : Type u} [Field k] [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
    [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J) :
    siegelSqZeroClosedImm k J ≫ siegelSqZeroBaseChange φ = siegelSqZeroClosedImm k I := by
  rw [siegelSqZeroClosedImm, siegelSqZeroBaseChange, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  simp

/-- Base change along $\varphi : I \to_k J$ commutes with the structural projections to
$\mathrm{Spec}(k)$. -/
@[simp, reassoc]
theorem siegelSqZeroBaseChange_comp_struct {k I J : Type u} [Field k] [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
    [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J) :
    siegelSqZeroBaseChange φ ≫ siegelSqZeroStruct k I = siegelSqZeroStruct k J := by
  rw [siegelSqZeroBaseChange, siegelSqZeroStruct, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
  simp

variable {k : Type u} [Field k]

/-- A pointed flat scheme-theoretic first-order deformation of an abelian variety `A` over `k`
along the square-zero base `Spec(k ⊕ I)`. -/
structure SiegelFirstOrderDeform (A : AbelianVariety k) (I : Type u) [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Type (u + 1) where
  /-- Total space scheme $A_I$ of the deformation. -/
  scheme : Scheme.{u}
  /-- Flat structural projection $A_I \to \mathrm{Spec}(k \oplus I)$. -/
  proj : scheme ⟶ siegelSqZeroSpec k I
  /-- Special-fiber closed immersion $A \hookrightarrow A_I$. -/
  closedImm : A.toScheme ⟶ scheme
  /-- Flatness of the structural projection. -/
  flat_proj : Flat proj := by infer_instance
  /-- Closed-immersion property of `closedImm`. -/
  isClosedImmersion_closedImm : IsClosedImmersion closedImm := by infer_instance
  /-- Cartesian square identifying $A$ with
  $A_I \times_{\mathrm{Spec}(k \oplus I)} \mathrm{Spec}(k)$. -/
  isPullback : IsPullback closedImm A.toOver.hom proj (siegelSqZeroClosedImm k I)
  /-- Lifted identity section $0_I : \mathrm{Spec}(k \oplus I) \to A_I$. -/
  zeroSect : siegelSqZeroSpec k I ⟶ scheme
  /-- `zeroSect` is a section of `proj`. -/
  zeroSect_comp_proj : zeroSect ≫ proj = 𝟙 (siegelSqZeroSpec k I)
  /-- `zeroSect` restricts to `A.zeroSection` on the special fiber. -/
  closedImm_zeroSection : siegelSqZeroClosedImm k I ≫ zeroSect = A.zeroSection ≫ closedImm

namespace SiegelFirstOrderDeform

variable {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  {A : AbelianVariety k}

attribute [instance] flat_proj isClosedImmersion_closedImm

/-- Commutativity of the special-fiber square of a first-order deformation. -/
@[reassoc]
theorem w (D : SiegelFirstOrderDeform A I) :
    D.closedImm ≫ D.proj = A.toOver.hom ≫ siegelSqZeroClosedImm k I :=
  D.isPullback.w

/-- The special-fiber closed immersion of any `SiegelFirstOrderDeform` is a first-order
thickening. -/
instance instIsFirstOrderThickeningClosedImm (D : SiegelFirstOrderDeform A I) :
    IsFirstOrderThickening D.closedImm :=
  MorphismProperty.of_isPullback D.isPullback.flip inferInstance

/-- An isomorphism of pointed first-order deformations of `(A, 0)` over `Spec(k ⊕ I)`. -/
@[ext]
structure Iso (D₁ D₂ : SiegelFirstOrderDeform A I) where
  /-- Underlying scheme isomorphism $D_1 \cong D_2$. -/
  iso : D₁.scheme ≅ D₂.scheme
  /-- Compatibility with projections to $\mathrm{Spec}(k \oplus I)$. -/
  proj_comp : iso.hom ≫ D₂.proj = D₁.proj
  /-- Compatibility with the special-fiber closed immersions from $A$. -/
  closedImm_comp : D₁.closedImm ≫ iso.hom = D₂.closedImm
  /-- Compatibility with the lifted zero sections. -/
  zeroSect_comp : D₁.zeroSect ≫ iso.hom = D₂.zeroSect

namespace Iso

/-- Identity isomorphism of a pointed first-order deformation. -/
@[expose] def refl (D : SiegelFirstOrderDeform A I) : Iso D D where
  iso := CategoryTheory.Iso.refl D.scheme
  proj_comp := Category.id_comp D.proj
  closedImm_comp := Category.comp_id D.closedImm
  zeroSect_comp := Category.comp_id D.zeroSect

/-- Inverse of an isomorphism of pointed first-order deformations. -/
@[expose] def symm {D₁ D₂ : SiegelFirstOrderDeform A I} (e : Iso D₁ D₂) : Iso D₂ D₁ where
  iso := e.iso.symm
  proj_comp := by
    rw [CategoryTheory.Iso.symm_hom, ← e.proj_comp, ← Category.assoc, e.iso.inv_hom_id,
      Category.id_comp]
  closedImm_comp := by
    rw [CategoryTheory.Iso.symm_hom, ← e.closedImm_comp, Category.assoc, e.iso.hom_inv_id,
      Category.comp_id]
  zeroSect_comp := by
    rw [CategoryTheory.Iso.symm_hom, ← e.zeroSect_comp, Category.assoc, e.iso.hom_inv_id,
      Category.comp_id]

/-- Composition of isomorphisms of pointed first-order deformations. -/
@[expose] def trans {D₁ D₂ D₃ : SiegelFirstOrderDeform A I} (e₁ : Iso D₁ D₂) (e₂ : Iso D₂ D₃) :
    Iso D₁ D₃ where
  iso := e₁.iso ≪≫ e₂.iso
  proj_comp := by
    rw [CategoryTheory.Iso.trans_hom, Category.assoc, e₂.proj_comp, e₁.proj_comp]
  closedImm_comp := by
    rw [CategoryTheory.Iso.trans_hom, ← Category.assoc, e₁.closedImm_comp, e₂.closedImm_comp]
  zeroSect_comp := by
    rw [CategoryTheory.Iso.trans_hom, ← Category.assoc, e₁.zeroSect_comp, e₂.zeroSect_comp]

end Iso

variable (A I) in
/-- The trivial product deformation $A \times_{\mathrm{Spec}\,k} \mathrm{Spec}(k \oplus I)$ with
constant lifted zero section. -/
@[expose] def trivial : SiegelFirstOrderDeform A I :=
  have hw : (𝟙 A.toScheme) ≫ A.toOver.hom =
      (A.toOver.hom ≫ siegelSqZeroClosedImm k I) ≫ siegelSqZeroStruct k I := by
    rw [Category.id_comp, Category.assoc, siegelSqZeroClosedImm_comp_struct, Category.comp_id]
  have hpb : IsPullback
      (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ siegelSqZeroClosedImm k I) hw)
      A.toOver.hom
      (pullback.snd A.toOver.hom (siegelSqZeroStruct k I))
      (siegelSqZeroClosedImm k I) := by
    have hright : ∀ s : PullbackCone (pullback.snd A.toOver.hom (siegelSqZeroStruct k I))
        (siegelSqZeroClosedImm k I),
        (s.fst ≫ pullback.fst A.toOver.hom (siegelSqZeroStruct k I)) ≫ A.toOver.hom = s.snd :=
      fun s ↦ by
        rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
          siegelSqZeroClosedImm_comp_struct, Category.comp_id]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (pullback.lift_snd (𝟙 A.toScheme) (A.toOver.hom ≫ siegelSqZeroClosedImm k I) hw)
      (fun s ↦ s.fst ≫ pullback.fst A.toOver.hom (siegelSqZeroStruct k I))
      (fun s ↦ by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hright s, ← s.condition])
      hright
      (fun s m hm₁ _ ↦ by
        rw [← Category.comp_id m,
          ← pullback.lift_fst (𝟙 A.toScheme) (A.toOver.hom ≫ siegelSqZeroClosedImm k I) hw,
          ← Category.assoc, hm₁]))
  { scheme := pullback A.toOver.hom (siegelSqZeroStruct k I)
    proj := pullback.snd A.toOver.hom (siegelSqZeroStruct k I)
    closedImm := pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ siegelSqZeroClosedImm k I) hw
    flat_proj := by
      have : Flat A.toOver.hom := inferInstance
      infer_instance
    isClosedImmersion_closedImm := MorphismProperty.of_isPullback hpb.flip inferInstance
    isPullback := hpb
    zeroSect := pullback.lift (siegelSqZeroStruct k I ≫ A.zeroSection) (𝟙 (siegelSqZeroSpec k I))
      (by rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp])
    zeroSect_comp_proj := pullback.lift_snd _ _ _
    closedImm_zeroSection := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id,
          ← Category.assoc, siegelSqZeroClosedImm_comp_struct, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
          ← Category.assoc, A.zeroSection_comp_toOver_hom, Category.id_comp] }

/-- Covariant base change of a pointed first-order deformation along a $k$-linear map
$\varphi : I \to_k J$. -/
@[expose]
def baseChange {J : Type u} [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]
    (D : SiegelFirstOrderDeform A I) (φ : I →ₗ[k] J) :
    SiegelFirstOrderDeform A J :=
  have hw : D.closedImm ≫ D.proj =
      (A.toOver.hom ≫ siegelSqZeroClosedImm k J) ≫ siegelSqZeroBaseChange φ := by
    rw [Category.assoc, siegelSqZeroClosedImm_comp_baseChange, D.w]
  have hpb : IsPullback
      (pullback.lift D.closedImm (A.toOver.hom ≫ siegelSqZeroClosedImm k J) hw)
      A.toOver.hom
      (pullback.snd D.proj (siegelSqZeroBaseChange φ))
      (siegelSqZeroClosedImm k J) := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback D.proj (siegelSqZeroBaseChange φ))
    · simpa [siegelSqZeroClosedImm_comp_baseChange] using D.isPullback
    · simp
  { scheme := pullback D.proj (siegelSqZeroBaseChange φ)
    proj := pullback.snd D.proj (siegelSqZeroBaseChange φ)
    closedImm := pullback.lift D.closedImm (A.toOver.hom ≫ siegelSqZeroClosedImm k J) hw
    flat_proj := inferInstance
    isClosedImmersion_closedImm := MorphismProperty.of_isPullback hpb.flip inferInstance
    isPullback := hpb
    zeroSect := pullback.lift (siegelSqZeroBaseChange φ ≫ D.zeroSect) (𝟙 (siegelSqZeroSpec k J))
      (by rw [Category.assoc, D.zeroSect_comp_proj, Category.comp_id, Category.id_comp])
    zeroSect_comp_proj := pullback.lift_snd _ _ _
    closedImm_zeroSection := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc, siegelSqZeroClosedImm_comp_baseChange, D.closedImm_zeroSection]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
          ← Category.assoc, A.zeroSection_comp_toOver_hom, Category.id_comp] }

/-- Base change preserves isomorphisms of pointed first-order deformations. -/
@[expose] def Iso.baseChange {J : Type u} [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J]
    [IsCentralScalar k J] {D₁ D₂ : SiegelFirstOrderDeform A I} (e : Iso D₁ D₂) (φ : I →ₗ[k] J) :
    Iso (D₁.baseChange φ) (D₂.baseChange φ) where
  iso :=
    { hom := pullback.map D₁.proj (siegelSqZeroBaseChange φ) D₂.proj (siegelSqZeroBaseChange φ)
        e.iso.hom (𝟙 _) (𝟙 _) (by simp [e.proj_comp]) (by simp)
      inv := pullback.map D₂.proj (siegelSqZeroBaseChange φ) D₁.proj (siegelSqZeroBaseChange φ)
        e.iso.inv (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ← e.proj_comp, ← Category.assoc, e.iso.inv_hom_id,
          Category.id_comp])
        (by simp)
      hom_inv_id := by
        dsimp only [SiegelFirstOrderDeform.baseChange]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, e.iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
          simp
      inv_hom_id := by
        dsimp only [SiegelFirstOrderDeform.baseChange]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, e.iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
          simp }
  proj_comp := by
    dsimp only [SiegelFirstOrderDeform.baseChange]
    rw [pullback.lift_snd, Category.comp_id]
  closedImm_comp := by
    dsimp only [SiegelFirstOrderDeform.baseChange]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, e.closedImm_comp,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd, pullback.lift_snd]
  zeroSect_comp := by
    dsimp only [SiegelFirstOrderDeform.baseChange]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        e.zeroSect_comp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd, pullback.lift_snd]

/-- Directional pullback of a deformation over $k \oplus M^*$ along $l \in M$ to a dual-number
deformation over $k[\varepsilon] = k \oplus k$. -/
@[expose] def dirPullback {M : Type u} [AddCommGroup M] [Module k M]
    (D : SiegelFirstOrderDeform A (Module.Dual k M)) (l : M) :
    SiegelFirstOrderDeform A k :=
  D.baseChange (Module.Dual.eval k M l)

end SiegelFirstOrderDeform

end SquareZeroDeforms

/-! ### 2. Affine Square-Zero Automorphisms, Derivations, and Smooth Local Triviality -/

section AffineLocalTriviality

variable (k R I : Type u) [Field k] [CommRing R] [Algebra k R] [AddCommGroup I] [Module k I]
  [Module kᵐᵒᵖ I] [IsCentralScalar k I]

/-- The trivial first-order thickening $R \oplus (R \otimes_k I)$ of a $k$-algebra $R$ over
$k \oplus I$. -/
abbrev siegelSqZeroRing : Type u :=
  TrivSqZeroExt R (R ⊗[k] I)

/-- Canonical ring homomorphism $k \oplus I \to R \oplus (R \otimes_k I)$ sending
$(c, m) \mapsto (\mathrm{algebraMap}\,k\,R\,c, 1 \otimes m)$. -/
@[expose] def siegelSqZeroRingStructHom : TrivSqZeroExt k I →+* siegelSqZeroRing k R I where
  toFun x := TrivSqZeroExt.inl (algebraMap k R x.fst) +
    TrivSqZeroExt.inr ((1 : R) ⊗ₜ[k] x.snd)
  map_one' := by
    ext
    · simp
    · simp
  map_zero' := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp [map_add]
    · simp [TensorProduct.tmul_add]
  map_mul' x y := by
    ext
    · simp [map_mul]
    · simp [TrivSqZeroExt.snd_mul, Algebra.smul_def, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_comm]

/-- Canonical $(k \oplus I)$-algebra structure on `siegelSqZeroRing k R I`. -/
instance instAlgebraSiegelSqZeroRing : Algebra (TrivSqZeroExt k I) (siegelSqZeroRing k R I) :=
  (siegelSqZeroRingStructHom k R I).toAlgebra

/-- Scalar-tower compatibility $k \to k \oplus I \to R \oplus (R \otimes_k I)$. -/
instance instIsScalarTowerSiegelSqZeroRing :
    IsScalarTower k (TrivSqZeroExt k I) (siegelSqZeroRing k R I) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change TrivSqZeroExt.inl (algebraMap k R c) =
      TrivSqZeroExt.inl (algebraMap k R c) + TrivSqZeroExt.inr ((1 : R) ⊗ₜ[k] (0 : I))
    simp

/-- Evaluating `algebraMap (TrivSqZeroExt k I) (siegelSqZeroRing k R I)`. -/
@[simp]
theorem siegelSqZeroRing_algebraMap_apply (x : TrivSqZeroExt k I) :
    algebraMap (TrivSqZeroExt k I) (siegelSqZeroRing k R I) x =
      TrivSqZeroExt.inl (algebraMap k R x.fst) + TrivSqZeroExt.inr ((1 : R) ⊗ₜ[k] x.snd) :=
  rfl

/-- Canonical $(k \oplus I)$-algebra augmentation $R \oplus (R \otimes_k I) \twoheadrightarrow R$
(viewing $R$ as a $(k \oplus I)$-algebra via $k \oplus I \twoheadrightarrow k \to R$). -/
@[expose] def siegelSqZeroRingProj :
    let _ : Algebra (TrivSqZeroExt k I) R :=
      ((algebraMap k R).comp (TrivSqZeroExt.fstHom k k I).toRingHom).toAlgebra
    siegelSqZeroRing k R I →ₐ[TrivSqZeroExt k I] R :=
  let _ : Algebra (TrivSqZeroExt k I) R :=
    ((algebraMap k R).comp (TrivSqZeroExt.fstHom k k I).toRingHom).toAlgebra
  { toRingHom := (TrivSqZeroExt.fstHom R R (R ⊗[k] I)).toRingHom
    commutes' := fun x ↦ by
      change (TrivSqZeroExt.inl (algebraMap k R x.fst) +
        TrivSqZeroExt.inr ((1 : R) ⊗ₜ[k] x.snd)).fst = algebraMap k R x.fst
      simp }

variable {k R I}

/-- The $(k \oplus I)$-algebra automorphism of $R \oplus (R \otimes_k I)$ attached to a
$k$-derivation $D \in \mathrm{Der}_k(R, R \otimes_k I)$, sending $(r, v) \mapsto (r, v + D r)$. -/
@[expose] def siegelDerToSqZeroAut (D : Derivation k R (R ⊗[k] I)) :
    siegelSqZeroRing k R I ≃ₐ[TrivSqZeroExt k I] siegelSqZeroRing k R I where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + D x.fst)
  invFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd - D x.fst)
  left_inv x := by
    ext
    · simp
    · simp
  right_inv x := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, map_add]
      abel
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_add, add_zero,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, D.leibniz, op_smul_eq_smul, smul_add]
      abel
  commutes' c := by
    ext
    · simp
    · have h0 : D (algebraMap k R c.fst) = 0 := D.map_algebraMap c.fst
      simp [h0]

/-- Formula for applying `siegelDerToSqZeroAut D`. -/
@[simp]
theorem siegelDerToSqZeroAut_apply (D : Derivation k R (R ⊗[k] I))
    (x : siegelSqZeroRing k R I) :
    siegelDerToSqZeroAut D x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + D x.fst) :=
  rfl

/-- The zero derivation induces the identity automorphism. -/
@[simp]
theorem siegelDerToSqZeroAut_zero :
    siegelDerToSqZeroAut (0 : Derivation k R (R ⊗[k] I)) = AlgEquiv.refl := by
  ext x
  · simp
  · simp

/-- Composition of square-zero automorphisms corresponds to addition of derivations. -/
@[simp]
theorem siegelDerToSqZeroAut_trans (D₁ D₂ : Derivation k R (R ⊗[k] I)) :
    (siegelDerToSqZeroAut D₁).trans (siegelDerToSqZeroAut D₂) =
      siegelDerToSqZeroAut (D₁ + D₂) := by
  ext x
  · simp
  · simp [add_assoc]

/-- Inversion of square-zero automorphisms corresponds to negation of derivations. -/
@[simp]
theorem siegelDerToSqZeroAut_symm (D : Derivation k R (R ⊗[k] I)) :
    (siegelDerToSqZeroAut D).symm = siegelDerToSqZeroAut (-D) := by
  ext x
  · simp [siegelDerToSqZeroAut]
  · simp [siegelDerToSqZeroAut, sub_eq_add_neg]

/-- Exact bijection between $(k \oplus I)$-algebra automorphisms of $R \oplus (R \otimes_k I)$
reducing to $\mathrm{id}_R$ modulo $I$ and $k$-derivations $\mathrm{Der}_k(R, R \otimes_k I)$. -/
@[expose] def siegelSqZeroAutEquivDer :
    { α : siegelSqZeroRing k R I ≃ₐ[TrivSqZeroExt k I] siegelSqZeroRing k R I //
      ∀ x, (α x).fst = x.fst } ≃ Derivation k R (R ⊗[k] I) where
  toFun α :=
    { toFun := fun r ↦ (α.1 (TrivSqZeroExt.inl r)).snd
      map_add' := fun r s ↦ by
        rw [TrivSqZeroExt.inl_add, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c r ↦ by
        have hsmul : TrivSqZeroExt.inl (c • r) =
            (TrivSqZeroExt.inl c : TrivSqZeroExt k I) •
              (TrivSqZeroExt.inl r : siegelSqZeroRing k R I) := by
          ext
          · simp [Algebra.smul_def]
          · simp [Algebra.smul_def]
        rw [hsmul, map_smul]
        change ((algebraMap (TrivSqZeroExt k I) (siegelSqZeroRing k R I) (TrivSqZeroExt.inl c)) *
          α.1 (TrivSqZeroExt.inl r)).snd = c • (α.1 (TrivSqZeroExt.inl r)).snd
        simp [TrivSqZeroExt.snd_mul]
      map_one_eq_zero' := by
        change (α.1 (TrivSqZeroExt.inl (1 : R))).snd = 0
        have h1 : (TrivSqZeroExt.inl (1 : R) : siegelSqZeroRing k R I) = 1 := rfl
        rw [h1, map_one]
        rfl
      leibniz' := fun r s ↦ by
        change (α.1 (TrivSqZeroExt.inl (r * s))).snd =
          r • (α.1 (TrivSqZeroExt.inl s)).snd + s • (α.1 (TrivSqZeroExt.inl r)).snd
        rw [TrivSqZeroExt.inl_mul, map_mul, TrivSqZeroExt.snd_mul, α.2, α.2, op_smul_eq_smul]
        rfl }
  invFun D := ⟨siegelDerToSqZeroAut D, fun x ↦ by simp⟩
  left_inv α := by
    apply Subtype.ext
    ext x
    · simp [siegelDerToSqZeroAut, α.2]
    · have hdecomp : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
        (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
      have hinr : ∀ v : R ⊗[k] I, α.1 (TrivSqZeroExt.inr v) = TrivSqZeroExt.inr v := by
        intro v
        refine TensorProduct.inductionOn v ?_ ?_
        · intro r m
          have hrm : (TrivSqZeroExt.inr (r ⊗ₜ[k] m) : siegelSqZeroRing k R I) =
              TrivSqZeroExt.inl r * algebraMap (TrivSqZeroExt k I) (siegelSqZeroRing k R I)
                (TrivSqZeroExt.inr m) := by
            ext
            · simp
            · simp [TrivSqZeroExt.snd_mul, TensorProduct.smul_tmul']
          rw [hrm, map_mul, AlgEquiv.commutes]
          ext
          · simp
          · simp [TrivSqZeroExt.snd_mul, α.2, TensorProduct.smul_tmul']
        · intro v₁ v₂ hv₁ hv₂
          rw [TrivSqZeroExt.inr_add, map_add, hv₁, hv₂]
      conv_rhs => rw [hdecomp]
      rw [map_add, hinr x.snd]
      simp [siegelDerToSqZeroAut, add_comm]
  right_inv D := by
    ext r
    change (siegelDerToSqZeroAut D (TrivSqZeroExt.inl r)).snd = D r
    simp [siegelDerToSqZeroAut]

/-- Functorial base-change map on trivial square-zero thickenings induced by a $k$-linear map
$\varphi : I \to_k J$. -/
@[expose] def siegelSqZeroRingBaseChange {J : Type u} [AddCommGroup J] [Module k J]
    (φ : I →ₗ[k] J) :
    siegelSqZeroRing k R I →ₐ[R] siegelSqZeroRing k R J :=
  TrivSqZeroExt.map (LinearMap.baseChange R φ)

/-- **Smooth Affine Local Triviality Theorem**: if $R$ is a formally smooth $k$-algebra and $S$ is
a flat $(k \oplus I)$-algebra equipped with a surjective $(k \oplus I)$-algebra map
$q : S \twoheadrightarrow R$ whose kernel equals $I \cdot S$, then $S$ is isomorphic as a
$(k \oplus I)$-algebra to the trivial thickening $R \oplus (R \otimes_k I)$ compatibly with $q$. -/
theorem siegelSmoothAffine_exists_trivialization [Algebra.FormallySmooth k R]
    {S : Type u} [CommRing S] [Algebra (TrivSqZeroExt k I) S] [Module.Flat (TrivSqZeroExt k I) S]
    (q : S →+* R) (hq_surj : Function.Surjective q)
    (hq_alg : ∀ x : TrivSqZeroExt k I, q (algebraMap (TrivSqZeroExt k I) S x) =
      algebraMap k R x.fst)
    (hq_ker : RingHom.ker q = Ideal.map (algebraMap (TrivSqZeroExt k I) S)
      (TrivSqZeroExt.kerIdeal k I)) :
    ∃ e : siegelSqZeroRing k R I ≃ₐ[TrivSqZeroExt k I] S,
      ∀ x : siegelSqZeroRing k R I, q (e x) = x.fst := by
  let : Algebra k S :=
    ((algebraMap (TrivSqZeroExt k I) S).comp (algebraMap k (TrivSqZeroExt k I))).toAlgebra
  have : IsScalarTower k (TrivSqZeroExt k I) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let qₐ : S →ₐ[k] R := ⟨q, fun c ↦ by
    simpa [RingHom.algebraMap_toAlgebra, TrivSqZeroExt.algebraMap_eq_inl] using
      hq_alg (TrivSqZeroExt.inl c)⟩
  have hker_sq : RingHom.ker qₐ.toRingHom ^ 2 = ⊥ := by
    change RingHom.ker q ^ 2 = ⊥
    rw [hq_ker, ← Ideal.map_pow, TrivSqZeroExt.kerIdeal_sq, Ideal.map_bot]
  let σ : R →ₐ[k] S := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k R) qₐ hq_surj
    ⟨2, hker_sq⟩
  have hqσ : ∀ r : R, q (σ r) = r := fun r ↦
    AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id k R) qₐ hq_surj
      ⟨2, hker_sq⟩) r
  let ιI : I →ₗ[k] S :=
    { toFun := fun m ↦ algebraMap (TrivSqZeroExt k I) S (TrivSqZeroExt.inr m)
      map_add' := fun m₁ m₂ ↦ by rw [TrivSqZeroExt.inr_add, map_add]
      map_smul' := fun c m ↦ by
        have hsm : TrivSqZeroExt.inr (c • m) =
            algebraMap k (TrivSqZeroExt k I) c * TrivSqZeroExt.inr m := by
          ext
          · simp
          · simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl]
        rw [hsm, map_mul]
        rfl }
  let β : R ⊗[k] I →ₗ[k] S := TensorProduct.lift
    { toFun := fun r ↦ (LinearMap.mulLeft k (σ r)).comp ιI
      map_add' := fun r₁ r₂ ↦ by ext m; simp [map_add, add_mul]
      map_smul' := fun c r ↦ by ext m; simp [Algebra.smul_def] }
  have hβ_tmul (r : R) (m : I) :
      β (r ⊗ₜ[k] m) = σ r * algebraMap (TrivSqZeroExt k I) S (TrivSqZeroExt.inr m) := rfl
  have hβ_mem_ker (v : R ⊗[k] I) : q (β v) = 0 := by
    refine TensorProduct.inductionOn v (fun r m ↦ ?_) (fun v₁ v₂ h₁ h₂ ↦ by
      rw [map_add, map_add, h₁, h₂, add_zero])
    rw [hβ_tmul, map_mul, hq_alg, TrivSqZeroExt.fst_inr, map_zero, mul_zero]
  have hβ_mul_zero (v w : R ⊗[k] I) : β v * β w = 0 := by
    have hv : β v ∈ RingHom.ker q := hβ_mem_ker v
    have hw : β w ∈ RingHom.ker q := hβ_mem_ker w
    have hmul : β v * β w ∈ RingHom.ker q ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hv hw
    rw [show RingHom.ker q ^ 2 = ⊥ from hker_sq] at hmul
    exact hmul
  have hβ_smul (r : R) (v : R ⊗[k] I) : β (r • v) = σ r * β v := by
    refine TensorProduct.inductionOn v (fun r' m ↦ ?_) (fun v₁ v₂ h₁ h₂ ↦ by
      rw [smul_add, map_add, map_add, h₁, h₂, mul_add])
    rw [TensorProduct.smul_tmul', smul_eq_mul, hβ_tmul, hβ_tmul, map_mul, mul_assoc]
  let f : siegelSqZeroRing k R I →ₐ[TrivSqZeroExt k I] S :=
    { toFun := fun x ↦ σ x.fst + β x.snd
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
        abel
      map_mul' := fun x y ↦ by
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, map_mul, map_add,
          op_smul_eq_smul, hβ_smul]
        linear_combination -hβ_mul_zero x.snd y.snd
      commutes' := fun c ↦ by
        simp only [siegelSqZeroRing_algebraMap_apply, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        rw [hβ_tmul, map_one, one_mul, σ.commutes]
        conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq c]
        rw [map_add]
        rfl }
  have hqf : ∀ x : siegelSqZeroRing k R I, q (f x) = x.fst := fun x ↦ by
    change q (σ x.fst + β x.snd) = x.fst
    rw [map_add, hqσ, hβ_mem_ker, add_zero]
  have hβ_surj : ∀ s : S, q s = 0 → ∃ v : R ⊗[k] I, β v = s := by
    intro s hs
    have hs' : s ∈ Ideal.map (algebraMap (TrivSqZeroExt k I) S)
        (TrivSqZeroExt.kerIdeal k I) := hq_ker ▸ hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs'
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨(1 : R) ⊗ₜ[k] a.snd, ?_⟩
      rw [hβ_tmul, map_one, one_mul]
      exact congrArg _ ((TrivSqZeroExt.mem_kerIdeal_iff_inr k I a).mp ha).symm
    · exact ⟨0, map_zero β⟩
    · rintro x y _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, map_add β v w⟩
    · rintro t x _ ⟨v, rfl⟩
      have hdiff : t - σ (q t) ∈ RingHom.ker q := by
        change q (t - σ (q t)) = 0; rw [map_sub, hqσ, sub_self]
      have hkill : (t - σ (q t)) * β v = 0 := by
        have hmem : (t - σ (q t)) * β v ∈ RingHom.ker q ^ 2 := by
          rw [pow_two]; exact Ideal.mul_mem_mul hdiff (hβ_mem_ker v)
        rw [show RingHom.ker q ^ 2 = ⊥ from hker_sq] at hmem; exact hmem
      refine ⟨q t • v, ?_⟩
      rw [hβ_smul]; linear_combination -hkill
  have hβ_inj : Function.Injective β := by
    let K := TrivSqZeroExt.kerIdeal k I
    have hmul_inj : Function.Injective
        ((TensorProduct.lid (TrivSqZeroExt k I) S).toLinearMap ∘ₗ
          LinearMap.rTensor S K.subtype) :=
      (TensorProduct.lid (TrivSqZeroExt k I) S).injective.comp
        (Module.Flat.rTensor_preserves_injective_linearMap K.subtype Subtype.val_injective)
    let g : R ⊗[k] I →ₗ[k] K ⊗[TrivSqZeroExt k I] S := TensorProduct.lift
      { toFun := fun r ↦
          { toFun := fun m ↦
              ⟨TrivSqZeroExt.inr m, (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ ⊗ₜ σ r
            map_add' := fun m₁ m₂ ↦ by
              have hadd :
                  (⟨TrivSqZeroExt.inr (m₁ + m₂),
                    (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ : K) =
                  ⟨TrivSqZeroExt.inr m₁, (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ +
                  ⟨TrivSqZeroExt.inr m₂, (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ :=
                Subtype.ext (TrivSqZeroExt.inr_add k m₁ m₂)
              rw [hadd, TensorProduct.add_tmul]
            map_smul' := fun c m ↦ by
              have hsm :
                  (⟨TrivSqZeroExt.inr (c • m),
                    (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ : K) =
                  (algebraMap k (TrivSqZeroExt k I) c) •
                    ⟨TrivSqZeroExt.inr m, (TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).mpr rfl⟩ :=
                Subtype.ext (by ext <;> simp [TrivSqZeroExt.snd_mul,
                  TrivSqZeroExt.algebraMap_eq_inl])
              rw [hsm, TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul]; rfl }
        map_add' := fun r₁ r₂ ↦ by ext m; simp [map_add, TensorProduct.tmul_add]
        map_smul' := fun c r ↦ by
          ext m
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            RingHom.id_apply]
          rw [← IsScalarTower.algebraMap_smul (TrivSqZeroExt k I) c (σ r),
            TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
    let _ : Module (TrivSqZeroExt k I) (R ⊗[k] I) :=
      Module.compHom (R ⊗[k] I) (TrivSqZeroExt.fstHom k k I).toRingHom
    have _ : IsScalarTower k (TrivSqZeroExt k I) (R ⊗[k] I) :=
      IsScalarTower.of_algebraMap_smul fun c v ↦ by
        change (TrivSqZeroExt.fstHom k k I (algebraMap k (TrivSqZeroExt k I) c)) • v = c • v; simp
    let h_left : K ⊗[TrivSqZeroExt k I] S →ₗ[k] R ⊗[k] I :=
      LinearMap.restrictScalars k <|
        (TensorProduct.lift
          { toFun := fun a : K ↦
              { toFun := fun s : S ↦ q s ⊗ₜ[k] a.1.snd
                map_add' := fun s₁ s₂ ↦ by rw [map_add, TensorProduct.add_tmul]
                map_smul' := fun c s ↦ by
                  rw [Algebra.smul_def, map_mul, hq_alg]
                  change (algebraMap k R c.fst * q s) ⊗ₜ[k] a.1.snd = c.fst • (q s ⊗ₜ[k] a.1.snd)
                  rw [← Algebra.smul_def, TensorProduct.smul_tmul'] }
            map_add' := fun a₁ a₂ ↦ by ext s; simp [TensorProduct.tmul_add]
            map_smul' := fun c a ↦ by
              ext s
              have ha0 : a.1.fst = 0 := by
                rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr k I a.1).mp a.2]; rfl
              change q s ⊗ₜ[k] (c * a.1).snd = c.fst • (q s ⊗ₜ[k] a.1.snd)
              rw [TrivSqZeroExt.snd_mul, ha0, op_smul_eq_smul, zero_smul, add_zero,
                TensorProduct.tmul_smul] })
    have hhg : ∀ v : R ⊗[k] I, h_left (g v) = v := fun v ↦
      TensorProduct.inductionOn v (fun r m ↦ by simp [g, h_left, hqσ])
        (fun v₁ v₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    have hcomp_β : ∀ v : R ⊗[k] I,
        ((TensorProduct.lid (TrivSqZeroExt k I) S).toLinearMap ∘ₗ
          LinearMap.rTensor S K.subtype) (g v) = β v := fun v ↦
      TensorProduct.inductionOn v (fun r m ↦ by simp [g, hβ_tmul, Algebra.smul_def, mul_comm])
        (fun v₁ v₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])
    intro v₁ v₂ hv
    exact (Function.LeftInverse.injective hhg) (hmul_inj (by rw [hcomp_β v₁, hcomp_β v₂, hv]))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hfst : x.fst = y.fst := by rw [← hqf x, ← hqf y, hxy]
      have hsnd : β x.snd = β y.snd := by
        have h1 : σ x.fst + β x.snd = σ y.fst + β y.snd := hxy
        rw [hfst] at h1; exact add_left_cancel h1
      exact TrivSqZeroExt.ext hfst (hβ_inj hsnd)
    · intro s
      obtain ⟨v, hv⟩ := hβ_surj (s - σ (q s)) (by rw [map_sub, hqσ, sub_self])
      refine ⟨TrivSqZeroExt.inl (q s) + TrivSqZeroExt.inr v, ?_⟩
      simp only [f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [hv, add_sub_cancel]
  exact ⟨AlgEquiv.ofBijective f hf_bij, hqf⟩

end AffineLocalTriviality

/-! ### 3. Translation-Invariant Tangent Sheaf and Cohomology Identification -/

section TangentSheafCohomology

variable {k : Type u} [Field k]

/-- The tangent sheaf $\mathcal{T}_{A/k} = \mathcal{H}om_{\mathcal{O}_A}(\Omega^1_{A/k},
\mathcal{O}_A)$ of an abelian variety $A$ over $k$. -/
@[expose]
def siegelTangentSheaf (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))] :
    A.toScheme.Modules :=
  (ihom (A.toScheme.relativeDifferentials k)).obj (𝟙_ A.toScheme.Modules)

/-- The tangent sheaf $\mathcal{T}_{A/k}$ of an abelian variety over $k$ is quasi-coherent. -/
instance instIsQuasicoherentSiegelTangentSheaf (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))] :
    (siegelTangentSheaf A).IsQuasicoherent := by
  have : (A.toScheme.relativeDifferentials k).IsFinitePresentation :=
    TauCeti.AlgebraicGeometry.isFinitePresentation_relativeDifferentials k A.toScheme
  have : (𝟙_ A.toScheme.Modules).IsQuasicoherent := inferInstance
  exact TauCeti.AlgebraicGeometry.isQuasicoherent_ihom_of_isFinitePresentation
    (A.toScheme.relativeDifferentials k) (𝟙_ A.toScheme.Modules)

/-- Helper identifying finite tuples `Fin g → W` with `k`-linear maps `Module.Dual k V →ₗ[k] W`
via the dual basis of `e : Module.Basis (Fin g) k V`. -/
@[expose] def siegelDualBasisHomEquiv {g : ℕ} {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : Module.Basis (Fin g) k V) :
    (Fin g → W) ≃ₗ[k] (Module.Dual k V →ₗ[k] W) :=
  e.dualBasis.constr k

/-- Every scheme's category of `𝒪_X`-modules has finite biproducts of copies of `𝒪_X`. -/
theorem siegelHasBiproduct_unit (A : AbelianVariety k) (g : ℕ) :
    HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules) := by
  have : HasFiniteBiproducts A.toScheme.Modules := .of_hasFiniteProducts
  infer_instance

/-- Given a global translation-invariant cotangent framing
$\omega : \Omega^1_{A/k} \cong \mathcal{O}_A^{\oplus g}$ of an abelian variety $A / k$, the
tangent sheaf $\mathcal{T}_{A/k} = \mathcal{H}om(\Omega^1_{A/k}, \mathcal{O}_A)$ is canonically
isomorphic to the free sheaf $\mathcal{O}_A^{\oplus g}$. -/
@[expose] def siegelTangentTrivIso {g : ℕ} (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)) :
    siegelTangentSheaf A ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules) := by
  let F : Fin g → A.toScheme.Modules := fun _ ↦ 𝟙_ A.toScheme.Modules
  let e₁ : siegelTangentSheaf A ≅ (ihom (⨁ F)).obj (𝟙_ A.toScheme.Modules) :=
    { hom := (pre ω.inv).app (𝟙_ A.toScheme.Modules)
      inv := (pre ω.hom).app (𝟙_ A.toScheme.Modules)
      hom_inv_id := by
        change (pre ω.inv ≫ pre ω.hom).app (𝟙_ A.toScheme.Modules) = _
        rw [← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
        rfl
      inv_hom_id := by
        change (pre ω.hom ≫ pre ω.inv).app (𝟙_ A.toScheme.Modules) = _
        rw [← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app] }
  let uIso := MonoidalClosed.unitIsoSelf (X := (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
  let e₂ : (ihom (⨁ F)).obj (𝟙_ A.toScheme.Modules) ≅ ⨁ F :=
    { hom := biproduct.lift fun i ↦ (pre (biproduct.ι F i)).app (𝟙_ A.toScheme.Modules) ≫ uIso.hom
      inv := ∑ i : Fin g, biproduct.π F i ≫ uIso.inv ≫ (pre (biproduct.π F i)).app _
      hom_inv_id := by
        let _ : MonoidalPreadditive A.toScheme.Modules :=
          TauCeti.SheafOfModules.monoidalPreadditive A.toScheme.sheaf
        rw [Preadditive.comp_sum]
        have hterm (i : Fin g) :
            biproduct.lift
              (fun j ↦ (pre (biproduct.ι F j)).app (𝟙_ A.toScheme.Modules) ≫ uIso.hom) ≫
            biproduct.π F i ≫ uIso.inv ≫ (pre (biproduct.π F i)).app (𝟙_ A.toScheme.Modules) =
            (pre (biproduct.π F i ≫ biproduct.ι F i)).app (𝟙_ A.toScheme.Modules) := by
          rw [← Category.assoc, biproduct.lift_π, Category.assoc, Iso.hom_inv_id_assoc,
            ← NatTrans.comp_app, ← pre_map]
        have hsum :
            (∑ i : Fin g,
              (pre (biproduct.π F i ≫ biproduct.ι F i)).app (𝟙_ A.toScheme.Modules)) =
            𝟙 ((ihom (⨁ F)).obj (𝟙_ A.toScheme.Modules)) := by
          apply MonoidalClosed.uncurry_injective
          simp only [MonoidalClosed.uncurry_eq, whiskerLeft_sum, Preadditive.sum_comp,
            id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp]
          rw [← Preadditive.sum_comp, ← sum_whiskerRight, biproduct.total,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
        exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans hsum
      inv_hom_id := by
        apply biproduct.hom_ext
        intro j
        rw [Category.id_comp, Category.assoc, biproduct.lift_π, Preadditive.sum_comp,
          Finset.sum_eq_single j]
        · simp only [Category.assoc]
          rw [← Category.assoc ((pre (biproduct.π F j)).app _), ← NatTrans.comp_app, ← pre_map,
            biproduct.ι_π_self, pre_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id,
            Category.comp_id]
        · intro i _ hij
          simp only [Category.assoc]
          rw [← Category.assoc ((pre (biproduct.π F i)).app _), ← NatTrans.comp_app, ← pre_map,
            biproduct.ι_π_ne F (Ne.symm hij)]
          have hpre0 : (pre (0 : F j ⟶ F i)).app (𝟙_ A.toScheme.Modules) = 0 := by
            let _ : MonoidalPreadditive A.toScheme.Modules :=
              TauCeti.SheafOfModules.monoidalPreadditive A.toScheme.sheaf
            apply MonoidalClosed.uncurry_injective
            simp [MonoidalClosed.uncurry_eq]
          rw [hpre0, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim }
  exact e₁ ≪≫ e₂

/-- Exact $k$-linear cohomology identification
$H^1(A, \mathcal{T}_{A/k}) \simeq_k \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee, H^1(A, \mathcal{O}_A))$
induced by a translation-invariant cotangent framing $\omega$ and a basis of $\mathrm{Lie}(A)$. -/
@[expose] def siegelTangentCohomologyEquiv {g : ℕ} (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace) :
    Scheme.Modules.Cohomology (siegelTangentSheaf A) 1 ≃ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) :=
  let isoH1 : Scheme.Modules.Cohomology (siegelTangentSheaf A) 1 ≃ₗ[k]
      Scheme.Modules.Cohomology
        (⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)) 1 :=
    LinearEquiv.ofLinearMap
      (Scheme.Modules.cohomologyMapBaseLinear k A.toScheme (siegelTangentTrivIso A ω).hom 1)
      (Scheme.Modules.cohomologyMapBaseLinear k A.toScheme (siegelTangentTrivIso A ω).inv 1)
      (by rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.inv_hom_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])
      (by rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.hom_inv_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])
  let eBiprod := Scheme.Modules.cohomologyBiproductLinearEquiv k
    (fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)) 1
  isoH1.trans (eBiprod.trans (siegelDualBasisHomEquiv e))

/-- Dimension identity $\dim_k H^1(A, \mathcal{T}_{A/k}) = g \cdot \dim_k H^1(A, \mathcal{O}_A)$
for any abelian variety $A / k$ of dimension $g$ with translation-invariant cotangent framing. -/
theorem siegelTangentCohomology_finrank {g : ℕ} (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)) :
    Module.finrank k (Scheme.Modules.Cohomology (siegelTangentSheaf A) 1) =
      g * Module.finrank k (Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) := by
  let isoH1 : Scheme.Modules.Cohomology (siegelTangentSheaf A) 1 ≃ₗ[k]
      Scheme.Modules.Cohomology
        (⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)) 1 :=
    LinearEquiv.ofLinearMap
      (Scheme.Modules.cohomologyMapBaseLinear k A.toScheme (siegelTangentTrivIso A ω).hom 1)
      (Scheme.Modules.cohomologyMapBaseLinear k A.toScheme (siegelTangentTrivIso A ω).inv 1)
      (by rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.inv_hom_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])
      (by rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, Iso.hom_inv_id,
        Scheme.Modules.cohomologyMapBaseLinear_id])
  rw [isoH1.finrank_eq, Scheme.Modules.finrank_cohomology_biproduct_const, Fintype.card_fin]

/-- When $\dim_k H^1(A, \mathcal{O}_A) = g$, the unpolarized deformation cohomology
$H^1(A, \mathcal{T}_{A/k})$ has dimension $g^2$ (and hence dimension $4$ for an abelian surface
$g = 2$). -/
theorem siegelTangentCohomology_finrank_sq {g : ℕ} (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (hH1 : Module.finrank k (Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) = g) :
    Module.finrank k (Scheme.Modules.Cohomology (siegelTangentSheaf A) 1) = g * g := by
  rw [siegelTangentCohomology_finrank A ω, hH1]

/-- Every abelian variety over a field $k$ is separated over $\mathrm{Spec}\,\mathbb{Z}$ and hence
has affine diagonal. -/
theorem siegelAbelian_hasAffineDiagonal (A : AbelianVariety k) :
    IsAffineHom (pullback.diagonal (terminal.from A.toScheme)) := by
  have hcomp : A.toOver.hom ≫ terminal.from (Spec (CommRingCat.of k)) =
      terminal.from A.toScheme := Subsingleton.elim _ _
  have hsep : IsSeparated (terminal.from A.toScheme) := by
    rw [← hcomp]
    infer_instance
  infer_instance

/-- For any finite affine open cover $\mathcal{U}$ of an abelian variety $A / k$, Čech cohomology
computes $H^1(A, \mathcal{T}_{A/k}) \simeq_k \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee,
H^1(A, \mathcal{O}_A))$ $k$-linearly. -/
@[expose]
def siegelCechTangentCohomologyEquiv {g : ℕ} {ι : Type u} [Finite ι] (A : AbelianVariety k)
    [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (U : ι → A.toScheme.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace) :
    ((cechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor k).obj (siegelTangentSheaf A))).homology 1 ≃ₗ[k]
        (Module.Dual k A.TangentSpace →ₗ[k]
          Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) :=
  let _ : IsAffineHom (pullback.diagonal (terminal.from A.toScheme)) :=
    siegelAbelian_hasAffineDiagonal A
  (Scheme.Modules.homologyCechComplexLinearEquiv (S := k) U
    (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ hU i) hcov (siegelTangentSheaf A) 1).trans
    (siegelTangentCohomologyEquiv A ω e)

end TangentSheafCohomology

/-! ### 4. Pointed Zero-Section Translation and Kodaira--Spencer Evaluation Maps -/

section KodairaSpencerClassification

variable {k : Type u} [Field k]

/-- A finite affine open cover of an abelian variety $A / k$. -/
structure SiegelAffineCover (A : AbelianVariety k) where
  /-- Index type of the cover. -/
  ι : Type u
  /-- Finiteness of the index type. -/
  [fintype : Fintype ι]
  /-- Family of open subschemes of $A$. -/
  U : ι → A.toScheme.Opens
  /-- Each member of the cover is affine. -/
  isAffine : ∀ i, IsAffineOpen (U i)
  /-- The open subschemes cover $A$. -/
  covers : ⨆ i, U i = ⊤

attribute [instance] SiegelAffineCover.fintype

/-- The base-changed group scheme $A \times_k \mathrm{Spec}(k \oplus I)$ in
`Over (siegelSqZeroSpec k I)`, carrying the pullback group-object structure. -/
abbrev siegelTrivOver (A : AbelianVariety k) (I : Type u) [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Over (siegelSqZeroSpec k I) :=
  ((Over.pullback (siegelSqZeroStruct k I)).mapGrp.obj (Grp.mk A.toOver)).X

/-- Open subscheme $W \times_k \mathrm{Spec}(k \oplus I) \subset A \times_k \mathrm{Spec}(k \oplus
I)$ lying above an open $W \subset A$. -/
abbrev siegelTrivOpen (A : AbelianVariety k) (I : Type u) [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] (W : A.toScheme.Opens) :
    (SiegelFirstOrderDeform.trivial I A).scheme.Opens :=
  pullback.fst A.toOver.hom (siegelSqZeroStruct k I) ⁻¹ᵁ W

open scoped CategoryTheory.MonObj in
/-- **Pointed translation lemma on $A \times_k \mathrm{Spec}(k \oplus I)$**: any unpointed
isomorphism $f : D.\mathrm{scheme} \cong A \times_k \mathrm{Spec}(k \oplus I)$ over
$\mathrm{Spec}(k \oplus I)$ reducing to $\mathrm{id}_A$ on the closed fiber can be translated by
the inverse of the image of $D.\mathrm{zeroSect}$ in the group scheme
$A \times_k \mathrm{Spec}(k \oplus I)$ to obtain a **pointed** deformation isomorphism
`D.Iso (SiegelFirstOrderDeform.trivial I A)`. -/
@[expose] def siegelZeroSectionTranslateIso {A : AbelianVariety k} {I : Type u} [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] (D : SiegelFirstOrderDeform A I)
    (f : D.scheme ≅ (SiegelFirstOrderDeform.trivial I A).scheme)
    (hf_proj : f.hom ≫ (SiegelFirstOrderDeform.trivial I A).proj = D.proj)
    (hf_closed : D.closedImm ≫ f.hom = (SiegelFirstOrderDeform.trivial I A).closedImm) :
    D.Iso (SiegelFirstOrderDeform.trivial I A) := by
  let g := siegelSqZeroStruct k I
  let GGrp : Grp (Over (Spec (CommRingCat.of k))) := Grp.mk A.toOver
  let G : Over (siegelSqZeroSpec k I) := ((Over.pullback g).mapGrp.obj GGrp).X
  let s : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ G :=
    Over.homMk (D.zeroSect ≫ f.hom) (by
      change (D.zeroSect ≫ f.hom) ≫ (SiegelFirstOrderDeform.trivial I A).proj = 𝟙 _
      rw [Category.assoc, hf_proj, D.zeroSect_comp_proj])
  let tHom : G ⟶ G := (𝟙 G : G ⟶ G) * (CartesianMonoidalCategory.toUnit G ≫ s⁻¹)
  let tInv : G ⟶ G := (𝟙 G : G ⟶ G) * (CartesianMonoidalCategory.toUnit G ≫ s)
  have ht_hi : tHom ≫ tInv = 𝟙 G := by
    rw [MonObj.comp_mul, Category.comp_id, mul_assoc]
    have hu : tHom ≫ CartesianMonoidalCategory.toUnit G = CartesianMonoidalCategory.toUnit G :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [← Category.assoc tHom (CartesianMonoidalCategory.toUnit G), hu, ← MonObj.comp_mul,
      inv_mul_cancel, MonObj.comp_one, mul_one]
  have ht_ih : tInv ≫ tHom = 𝟙 G := by
    rw [MonObj.comp_mul, Category.comp_id, mul_assoc]
    have hu : tInv ≫ CartesianMonoidalCategory.toUnit G = CartesianMonoidalCategory.toUnit G :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [← Category.assoc tInv (CartesianMonoidalCategory.toUnit G), hu, ← MonObj.comp_mul,
      mul_inv_cancel, MonObj.comp_one, mul_one]
  let tIso : (SiegelFirstOrderDeform.trivial I A).scheme ≅
      (SiegelFirstOrderDeform.trivial I A).scheme :=
    ⟨tHom.left, tInv.left, congrArg Over.Hom.left ht_hi, congrArg Over.Hom.left ht_ih⟩
  have hηG : (1 : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ G).left =
      (SiegelFirstOrderDeform.trivial I A).zeroSect := by
    apply pullback.hom_ext
    · have h1 := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst g GGrp
        (𝟙_ (Over (siegelSqZeroSpec k I)))
      have h2 : (SiegelFirstOrderDeform.trivial I A).zeroSect ≫ pullback.fst GGrp.X.hom g =
          g ≫ A.zeroSection := pullback.lift_fst _ _ _
      exact h1.trans ((Category.id_comp _).trans h2.symm)
    · have h2 : (SiegelFirstOrderDeform.trivial I A).zeroSect ≫ pullback.snd GGrp.X.hom g =
          𝟙 (siegelSqZeroSpec k I) := pullback.lift_snd _ _ _
      exact ((1 : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ G).w).trans h2.symm
  have hs_zero : s ≫ tHom = 1 := by
    rw [MonObj.comp_mul, Category.comp_id]
    have hu : s ≫ CartesianMonoidalCategory.toUnit G = 𝟙 _ :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [← Category.assoc, hu, Category.id_comp, mul_inv_cancel]
  have ht_closed :
      (SiegelFirstOrderDeform.trivial I A).closedImm ≫ tIso.hom =
        (SiegelFirstOrderDeform.trivial I A).closedImm := by
    let T₀ : Over (siegelSqZeroSpec k I) := Over.mk (A.toOver.hom ≫ siegelSqZeroClosedImm k I)
    let i₀ : T₀ ⟶ G := Over.homMk (SiegelFirstOrderDeform.trivial I A).closedImm
      (pullback.lift_snd _ _ _)
    let e := TauCeti.GroupScheme.baseChangePointMulEquiv g GGrp T₀
    have hcomp : i₀ ≫ tHom = i₀ := by
      apply e.injective
      change e (i₀ ≫ ((𝟙 G : G ⟶ G) * (CartesianMonoidalCategory.toUnit G ≫ s⁻¹))) = e i₀
      rw [MonObj.comp_mul, Category.comp_id, map_mul]
      have hsec : e (i₀ ≫ CartesianMonoidalCategory.toUnit G ≫ s⁻¹) = 1 := by
        let q : T₀ ⟶ 𝟙_ (Over (siegelSqZeroSpec k I)) :=
          Over.homMk (A.toOver.hom ≫ siegelSqZeroClosedImm k I) (Category.comp_id _)
        have hq : i₀ ≫ CartesianMonoidalCategory.toUnit G = q :=
          CartesianMonoidalCategory.toUnit_unique _ _
        rw [← Category.assoc, hq, TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_left,
          map_inv, GrpObj.comp_inv]
        have hqs : (Over.map g).map q ≫
            TauCeti.GroupScheme.baseChangePointMulEquiv g GGrp
              (𝟙_ (Over (siegelSqZeroSpec k I))) s = 1 := by
          apply Over.OverMorphism.ext
          rw [Over.comp_left, TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left]
          let p₁ : (SiegelFirstOrderDeform.trivial I A).scheme ⟶ A.toScheme :=
            pullback.fst A.toOver.hom g
          have hcfst : (SiegelFirstOrderDeform.trivial I A).closedImm ≫ p₁ = 𝟙 A.toScheme :=
            pullback.lift_fst _ _ _
          have h1 : (1 : (Over.map g).obj T₀ ⟶ GGrp.X).left = A.toOver.hom ≫ A.zeroSection := by
            rw [Hom.one_def, Over.comp_left]
            change (T₀.hom ≫ g) ≫ A.zeroSection = _
            rw [show T₀.hom ≫ g = A.toOver.hom by
              change (A.toOver.hom ≫ siegelSqZeroClosedImm k I) ≫ g = A.toOver.hom
              rw [Category.assoc, siegelSqZeroClosedImm_comp_struct, Category.comp_id]]
          rw [h1]
          calc
            (A.toOver.hom ≫ siegelSqZeroClosedImm k I) ≫ (D.zeroSect ≫ f.hom) ≫ p₁
                = A.toOver.hom ≫ ((siegelSqZeroClosedImm k I ≫ D.zeroSect) ≫ f.hom) ≫ p₁ := by
                  simp only [Category.assoc]
            _ = A.toOver.hom ≫ ((A.zeroSection ≫ D.closedImm) ≫ f.hom) ≫ p₁ := by
                  rw [D.closedImm_zeroSection]
            _ = A.toOver.hom ≫ A.zeroSection ≫ (D.closedImm ≫ f.hom) ≫ p₁ := by
                  simp only [Category.assoc]
            _ = A.toOver.hom ≫ A.zeroSection ≫
                  (SiegelFirstOrderDeform.trivial I A).closedImm ≫ p₁ := by
                  rw [hf_closed]
            _ = A.toOver.hom ≫ A.zeroSection := by rw [hcfst, Category.comp_id]
        rw [hqs, inv_one]
      rw [hsec, mul_one]
    exact congrArg Over.Hom.left hcomp
  exact
    { iso := f ≪≫ tIso
      proj_comp := by
        have hw : tIso.hom ≫ (SiegelFirstOrderDeform.trivial I A).proj =
            (SiegelFirstOrderDeform.trivial I A).proj := tHom.w
        rw [Iso.trans_hom, Category.assoc, hw, hf_proj]
      closedImm_comp := by simp only [Iso.trans_hom, ← Category.assoc, hf_closed, ht_closed]
      zeroSect_comp := by
        simp only [Iso.trans_hom, ← Category.assoc]
        exact (congrArg Over.Hom.left hs_zero).trans hηG }

end KodairaSpencerClassification

section DerivationEval

/-- Evaluating a square-zero derivation $D \in \mathrm{Der}_k(R, R \otimes_k I)$ against a dual
functional $\alpha \in I^*$ yields a $k$-linear map
$\mathrm{Der}_k(R, R \otimes_k I) \to_k \mathrm{Hom}_k(I^*, \mathrm{Der}_k(R, R))$. -/
@[expose] def siegelDerEval (k R I : Type u) [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup I] [Module k I] :
    Derivation k R (R ⊗[k] I) →ₗ[k] (Module.Dual k I →ₗ[k] Derivation k R R) where
  toFun D :=
    { toFun := fun α ↦
        ((TensorProduct.AlgebraTensorModule.rid k R R).toLinearMap.comp
          (LinearMap.baseChange R α)).compDer D
      map_add' := fun α₁ α₂ ↦ by
        ext r
        change (TensorProduct.AlgebraTensorModule.rid k R R)
            (LinearMap.baseChange R (α₁ + α₂) (D r)) =
          (TensorProduct.AlgebraTensorModule.rid k R R) (LinearMap.baseChange R α₁ (D r)) +
          (TensorProduct.AlgebraTensorModule.rid k R R) (LinearMap.baseChange R α₂ (D r))
        refine TensorProduct.inductionOn (D r) (fun a m ↦ by simp) (fun x y hx hy ↦ by
          simp only [map_add] at hx hy ⊢; rw [hx, hy]; abel)
      map_smul' := fun c α ↦ by
        ext r
        change (TensorProduct.AlgebraTensorModule.rid k R R)
            (LinearMap.baseChange R (c • α) (D r)) =
          c • (TensorProduct.AlgebraTensorModule.rid k R R) (LinearMap.baseChange R α (D r))
        refine TensorProduct.inductionOn (D r)
          (fun a m ↦ by simp [Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc])
          (fun x y hx hy ↦ by simp only [map_add, smul_add] at hx hy ⊢; rw [hx, hy]) }
  map_add' D₁ D₂ := by ext α r; simp
  map_smul' c D := by
    ext α r
    change (TensorProduct.AlgebraTensorModule.rid k R R)
        (LinearMap.baseChange R α (c • D r)) =
      c • (TensorProduct.AlgebraTensorModule.rid k R R) (LinearMap.baseChange R α (D r))
    refine TensorProduct.inductionOn (D r)
      (fun a m ↦ by
        simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc])
      (fun x y hx hy ↦ by simp only [smul_add, map_add] at hx hy ⊢; rw [hx, hy])

/-- Directional evaluation of a square-zero derivation over $k \oplus M^*$ along $l \in M$ via
`Module.Dual.eval k M`, giving a $k$-linear map
$\mathrm{Der}_k(R, R \otimes_k M^*) \to_k \mathrm{Hom}_k(M, \mathrm{Der}_k(R, R))$. -/
@[expose] def siegelDerDirEval (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] :
    Derivation k R (R ⊗[k] Module.Dual k M) →ₗ[k] (M →ₗ[k] Derivation k R R) where
  toFun D := (siegelDerEval k R (Module.Dual k M) D).comp (Module.Dual.eval k M)
  map_add' D₁ D₂ := by ext l r; simp [siegelDerEval]
  map_smul' c D := by ext l r; simp [siegelDerEval]

end DerivationEval

section KodairaSpencerMaps

variable {k : Type u} [Field k]

/-- Transport of a $k$-linear Kodaira--Spencer map $I^* \to_k \check{H}^1(\mathcal{U},
\mathcal{T}_{A/k})$ into $\mathrm{Hom}_k(I^*, \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee,
H^1(A, \mathcal{O}_A)))$ via `siegelCechTangentCohomologyEquiv`. -/
@[expose] def siegelKodairaSpencerDualMap {g : ℕ} {I : Type u} [AddCommGroup I] [Module k I]
    (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (𝒰 : SiegelAffineCover A)
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace)
    (ks : Module.Dual k I →ₗ[k]
      ((cechComplexFunctor 𝒰.U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj (siegelTangentSheaf A))).homology 1) :
    Module.Dual k I →ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) :=
  (siegelCechTangentCohomologyEquiv A 𝒰.U 𝒰.isAffine 𝒰.covers ω e).toLinearMap.comp ks

/-- `siegelKodairaSpencerDualMap` is injective if and only if the underlying Čech
Kodaira--Spencer map `ks` is injective. -/
theorem siegelKodairaSpencerDualMap_injective_iff {g : ℕ} {I : Type u} [AddCommGroup I]
    [Module k I] (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (𝒰 : SiegelAffineCover A)
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace)
    (ks : Module.Dual k I →ₗ[k]
      ((cechComplexFunctor 𝒰.U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj (siegelTangentSheaf A))).homology 1) :
    Function.Injective (siegelKodairaSpencerDualMap A 𝒰 ω e ks) ↔ Function.Injective ks := by
  let E := siegelCechTangentCohomologyEquiv A 𝒰.U 𝒰.isAffine 𝒰.covers ω e
  exact ⟨fun h x y hxy ↦ h (congrArg E hxy), fun h x y hxy ↦ h (E.injective hxy)⟩

/-- Directional Kodaira--Spencer map $M \to_k \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee,
H^1(A, \mathcal{O}_A))$ obtained by precomposing `siegelKodairaSpencerDualMap` with
`Module.Dual.eval k M`. -/
@[expose] def siegelKodairaSpencerDirMap {g : ℕ} {M : Type u} [AddCommGroup M] [Module k M]
    (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (𝒰 : SiegelAffineCover A)
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace)
    (ks : Module.Dual k (Module.Dual k M) →ₗ[k]
      ((cechComplexFunctor 𝒰.U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj (siegelTangentSheaf A))).homology 1) :
    M →ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) :=
  (siegelKodairaSpencerDualMap A 𝒰 ω e ks).comp (Module.Dual.eval k M)

/-- `siegelKodairaSpencerDirMap` is injective if and only if the composite directional Čech
Kodaira--Spencer map `ks ∘ Dual.eval k M` is injective. -/
theorem siegelKodairaSpencerDirMap_injective_iff {g : ℕ} {M : Type u} [AddCommGroup M]
    [Module k M] (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    [LocallyOfFinitePresentation (A.toScheme ↘ Spec (CommRingCat.of k))]
    [HasBiproduct fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules)]
    (𝒰 : SiegelAffineCover A)
    (ω : A.toScheme.relativeDifferentials k ≅
      ⨁ fun _ : Fin g ↦ (𝟙_ A.toScheme.Modules : A.toScheme.Modules))
    (e : Module.Basis (Fin g) k A.TangentSpace)
    (ks : Module.Dual k (Module.Dual k M) →ₗ[k]
      ((cechComplexFunctor 𝒰.U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor k).obj (siegelTangentSheaf A))).homology 1) :
    Function.Injective (siegelKodairaSpencerDirMap A 𝒰 ω e ks) ↔
      Function.Injective (ks.comp (Module.Dual.eval k M)) := by
  let E := siegelCechTangentCohomologyEquiv A 𝒰.U 𝒰.isAffine 𝒰.covers ω e
  exact ⟨fun h x y hxy ↦ h (congrArg E hxy), fun h x y hxy ↦ h (E.injective hxy)⟩

end KodairaSpencerMaps

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
