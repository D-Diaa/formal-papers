module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ExactBaseChange
public import PaperLib.AlgebraicGeometry.FiniteEtale.WildCurve
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import PaperLib.GroupTheory.Profinite.QuotientSurjectivity
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Grothendieck Étale Fundamental Group, Cohomological Brauer Group, and Unramified Cohomology

This module develops the Grothendieck étale fundamental group $\pi_1^{\text{ét}}(X, \bar{x})$,
the tame-versus-wild dichotomy for finite étale covers, Grothendieck's homotopy exact sequence,
functorial small étale cohomology for $\mathbb{G}_m$ and $\mu_n$, the cohomological Brauer group
$\mathrm{Br}'(X) = H^2_{\text{ét}}(X, \mathbb{G}_m)_{\mathrm{tors}}$ with the Kummer--Picard--Brauer
exact sequence, and Bloch--Ogus unramified étale cohomology under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.Scheme.EtaleFundamentalGroup`, `AlgebraicGeometry.Scheme.Hom.etalePiOneMap`,
  `AlgebraicGeometry.Scheme.etalePiOnePathEquiv`,
  `AlgebraicGeometry.Scheme.etalePiOneSpecFieldEquiv`: profinite $\pi_1^{\text{ét}}$ and Galois
  comparison.
* `AlgebraicGeometry.FiniteEtale.IsWildFiniteEtaleCover`,
  `AlgebraicGeometry.FiniteEtale.tame_or_wild_of_isFinite_of_etale`: tame/wild dichotomy and
  Artin--Schreier wild covers.
* `AlgebraicGeometry.Scheme.IsHomotopyExactPiOne`,
  `AlgebraicGeometry.Scheme.isHomotopyExactPiOne_iff_galois`,
  `AlgebraicGeometry.Scheme.homotopyExactBaseQuotientEquiv`: homotopy exactness and quotient.
* `AlgebraicGeometry.Scheme.Hom.etaleGmCohomologyPullback`,
  `AlgebraicGeometry.Scheme.Hom.smallEtaleMuCohomologyMap`: functorial $\mathbb{G}_m$ and $\mu_n$
  cohomology.
* `AlgebraicGeometry.Scheme.CohomologicalBrauerGroup`,
  `AlgebraicGeometry.Scheme.kummerBrauerDelta`,
  `AlgebraicGeometry.Scheme.muTwoCohomologyEquivBrauerNTorsion`: $\mathrm{Br}'(X)$ and
  Kummer--Picard--Brauer exactness.
* `AlgebraicGeometry.IsValuationSubringOver`, `AlgebraicGeometry.unramifiedGmCohomology`,
  `AlgebraicGeometry.unramifiedBrauerGroup`: Bloch--Ogus unramified cohomology and purity.
-/
public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
universe u

private theorem hasSheafify_smallEtale (S : Scheme.{u}) :
    HasSheafify S.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
attribute [local instance 10000] hasSheafify_smallEtale
private theorem hasExt_smallEtale (S : Scheme.{u}) :
    HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance
attribute [local instance 10000] hasExt_smallEtale
local instance (priority := 10000) instLocalFinalSmallEtaleBaseChange {X Y : Scheme.{u}}
    (f : X ⟶ Y) : f.smallEtaleBaseChange.Final := final_of_representablyFlat f.smallEtaleBaseChange

local instance (priority := 10000) instLocalIsRightAdjointSmallEtale {X Y : Scheme.{u}}
    (f : X ⟶ Y) : (f.smallEtalePushforward AddCommGrpCat.{u}).IsRightAdjoint :=
  f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}

local instance (priority := 10000) instLocalIsRightAdjointSheaf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
  instLocalIsRightAdjointSmallEtale f

local instance (priority := 10000) instLocalAdditiveSmallEtalePullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) : (f.smallEtalePullback AddCommGrpCat.{u}).Additive :=
  f.instAdditiveSmallEtalePullback

local instance (priority := 10000) instLocalPreservesLimitsSmallEtalePullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) : PreservesFiniteLimits (f.smallEtalePullback AddCommGrpCat.{u}) :=
  f.instPreservesFiniteLimitsSmallEtalePullback AddCommGrpCat.{u}

local instance (priority := 10000) instLocalPreservesLimitsSheafPullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) := instLocalPreservesLimitsSmallEtalePullback f

local instance (priority := 10000) instLocalPreservesColimitsSmallEtalePullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) : PreservesFiniteColimits (f.smallEtalePullback AddCommGrpCat.{u}) :=
  f.instPreservesFiniteColimitsSmallEtalePullback

/-! ### 1. Grothendieck Étale Fundamental Group, Tame/Wild Covers, and Homotopy Exactness -/

namespace AlgebraicGeometry.FiniteEtale

/-- A morphism of schemes $f : Y \to X$ is a **wild finite étale cover** if $f$ is finite and étale
yet fails to be tamely ramified along every regular boundary test curve over $X$. -/
@[expose] def IsWildFiniteEtaleCover {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsFinite f ∧ Etale f ∧ ¬ IsTameFiniteEtaleCover f

/-- Definitional expansion of `IsWildFiniteEtaleCover`. -/
theorem isWildFiniteEtaleCover_def {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsWildFiniteEtaleCover f = (IsFinite f ∧ Etale f ∧ ¬ IsTameFiniteEtaleCover f) := rfl

@[simp, grind =]
lemma isWildFiniteEtaleCover_iff {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsWildFiniteEtaleCover f ↔ IsFinite f ∧ Etale f ∧ ¬ IsTameFiniteEtaleCover f := Iff.rfl

/-- Mutual exclusivity of tame and wild finite étale covers. -/
theorem not_isTame_and_isWildFiniteEtaleCover {Y X : Scheme.{u}} (f : Y ⟶ X) :
    ¬ (IsTameFiniteEtaleCover f ∧ IsWildFiniteEtaleCover f) :=
  fun ⟨ht, _, _, hnt⟩ ↦ hnt ht

/-- **Exhaustive tame-versus-wild dichotomy** for finite étale morphisms of schemes: every finite
étale morphism $f : Y \to X$ is either a tame finite étale cover or a wild finite étale cover. -/
theorem tame_or_wild_of_isFinite_of_etale {Y X : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f] :
    IsTameFiniteEtaleCover f ∨ IsWildFiniteEtaleCover f := by
  by_cases h : IsTameFiniteEtaleCover f
  · exact Or.inl h
  · exact Or.inr ⟨inferInstance, inferInstance, h⟩

/-- Isomorphisms of schemes are never wild finite étale covers. -/
theorem not_isWildFiniteEtaleCover_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] :
    ¬ IsWildFiniteEtaleCover f :=
  fun ⟨_, _, hnt⟩ ↦ hnt (isTameFiniteEtaleCover_of_isIso f)

/-- Precomposing with a scheme isomorphism preserves `IsWildFiniteEtaleCover`. -/
theorem isWildFiniteEtaleCover_comp_iso_iff {Y' Y X : Scheme.{u}} (e : Y' ≅ Y) (f : Y ⟶ X) :
    IsWildFiniteEtaleCover (e.hom ≫ f) ↔ IsWildFiniteEtaleCover f := by
  rw [isWildFiniteEtaleCover_iff, isWildFiniteEtaleCover_iff,
    isTameFiniteEtaleCover_comp_iso_iff e f]
  refine ⟨fun ⟨_, _, hnt⟩ ↦ ?_, fun ⟨_, _, hnt⟩ ↦ ⟨inferInstance, inferInstance, hnt⟩⟩
  have hfeq : f = e.inv ≫ (e.hom ≫ f) := by simp
  have : IsFinite f := by rw [hfeq]; infer_instance
  have : Etale f := by rw [hfeq]; infer_instance
  exact ⟨inferInstance, inferInstance, hnt⟩

/-- **Wildness of the Artin--Schreier affine-line cover in characteristic $p > 0$.** Over any field
$k$ of prime characteristic $p$, the Artin--Schreier cover $y^p - y = t$ over $\mathbb{A}^1_k$ is a
surjective wild finite étale cover. -/
theorem isWildFiniteEtaleCover_artinSchreierAffineLineCover (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IsWildFiniteEtaleCover (artinSchreierAffineLineCover k p) ∧
      Surjective (artinSchreierAffineLineCover k p) := by
  obtain ⟨hfin, het, hsurj⟩ := isFinite_etale_surjective_artinSchreierAffineLineCover k p
  exact ⟨⟨hfin, het, not_isTameFiniteEtaleCover_artinSchreierAffineLineCover k p⟩, hsurj⟩

end AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.Scheme

section EtalePiOne

variable {X Y Z : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω]
  [Field Ω'] [IsSepClosed Ω']

/-- **Grothendieck's étale fundamental group** $\pi_1^{\text{ét}}(X, \bar{x})$ of a scheme $X$ at a
geometric point $\bar{x} : \mathrm{Spec}(\Omega) \to X$ ($\Omega$ separably closed), realized as the
profinite automorphism group `Aut (TauCeti.FiniteEtaleScheme.fiber x̄)` of Grothendieck's fiber
functor on `FiniteEtaleScheme X`. -/
abbrev EtaleFundamentalGroup (X : Scheme.{u}) (x : Spec (.of Ω) ⟶ X) :=
  Aut (TauCeti.FiniteEtaleScheme.fiber x)

/-- Covariant continuous group homomorphism
$f_* : \pi_1^{\text{ét}}(X, \bar{x}) \to \pi_1^{\text{ét}}(Y, \bar{y})$ induced by a morphism of
schemes $f : X \to Y$ compatible with geometric basepoints ($h : \bar{x} \gg f = \bar{y}$). -/
@[expose] def Hom.etalePiOneMap (f : X ⟶ Y) {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y}
    (h : x ≫ f = y) : X.EtaleFundamentalGroup x →ₜ* Y.EtaleFundamentalGroup y :=
  TauCeti.FiniteEtaleScheme.mapAutFiber f h

/-- Definitional expansion of `Hom.etalePiOneMap`. -/
theorem Hom.etalePiOneMap_def (f : X ⟶ Y) {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y}
    (h : x ≫ f = y) : f.etalePiOneMap h = TauCeti.FiniteEtaleScheme.mapAutFiber f h := rfl

@[simp, grind =] lemma Hom.etalePiOneMap_id {x : Spec (.of Ω) ⟶ X} (h : x ≫ 𝟙 X = x) :
    Hom.etalePiOneMap (𝟙 X) h = ContinuousMonoidHom.id (X.EtaleFundamentalGroup x) :=
  TauCeti.FiniteEtaleScheme.mapAutFiber_id h

/-- Covariant composition law $(f \gg g)_* = g_* \circ f_*$ on étale fundamental groups. -/
theorem Hom.etalePiOneMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : Spec (.of Ω) ⟶ X}
    {y : Spec (.of Ω) ⟶ Y} {z : Spec (.of Ω) ⟶ Z} (hx : x ≫ f = y) (hy : y ≫ g = z)
    (hxz : x ≫ f ≫ g = z) :
    (f ≫ g).etalePiOneMap hxz = (g.etalePiOneMap hy).comp (f.etalePiOneMap hx) :=
  TauCeti.FiniteEtaleScheme.mapAutFiber_comp f g hx hy hxz

/-- Topological group isomorphism $\pi_1^{\text{ét}}(X, \bar{x}) \simeq
\pi_1^{\text{ét}}(X, \bar{x}')$ induced by an étale path $\gamma$. -/
@[expose] def etalePiOnePathEquiv {x : Spec (.of Ω) ⟶ X} {x' : Spec (.of Ω') ⟶ X}
    (γ : TauCeti.FiniteEtaleScheme.fiber x ≅ TauCeti.FiniteEtaleScheme.fiber x') :
    X.EtaleFundamentalGroup x ≃ₜ* X.EtaleFundamentalGroup x' where
  toMulEquiv := γ.conjAut
  continuous_toFun := γ.continuous_conjAut
  continuous_invFun := γ.symm.continuous_conjAut

@[simp, grind =] lemma etalePiOnePathEquiv_apply {x : Spec (.of Ω) ⟶ X} {x' : Spec (.of Ω') ⟶ X}
    (γ : TauCeti.FiniteEtaleScheme.fiber x ≅ TauCeti.FiniteEtaleScheme.fiber x')
    (σ : X.EtaleFundamentalGroup x) : etalePiOnePathEquiv γ σ = γ.conjAut σ := rfl

/-- Compatibility of `Hom.etalePiOneMap` with change of geometric basepoint along an étale path. -/
theorem Hom.etalePiOneMap_etalePiOnePathEquiv (f : X ⟶ Y) {x : Spec (.of Ω) ⟶ X}
    {x' : Spec (.of Ω') ⟶ X} {y : Spec (.of Ω) ⟶ Y} {y' : Spec (.of Ω') ⟶ Y}
    (hx : x ≫ f = y) (hx' : x' ≫ f = y')
    (γ : TauCeti.FiniteEtaleScheme.fiber x ≅ TauCeti.FiniteEtaleScheme.fiber x')
    (σ : X.EtaleFundamentalGroup x) :
    f.etalePiOneMap hx' (etalePiOnePathEquiv γ σ) =
      etalePiOnePathEquiv (TauCeti.FiniteEtaleScheme.mapFiberIso f hx hx' γ)
        (f.etalePiOneMap hx σ) :=
  TauCeti.FiniteEtaleScheme.mapAutFiber_conjAut f hx hx' γ σ

/-- **Grothendieck's homotopy exactness property** for $(F, \bar{u}) \xrightarrow{g} (X, \bar{x})
\xrightarrow{f} (S, \bar{s})$: $\mathrm{im}(g_*) = \ker(f_*)$ and $f_*$ is surjective. -/
@[expose] def IsHomotopyExactPiOne {F X S : Scheme.{u}} (g : F ⟶ X) (f : X ⟶ S)
    {u : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = s) : Prop :=
  (g.etalePiOneMap hu).toMonoidHom.range = (f.etalePiOneMap hx).toMonoidHom.ker ∧
    Function.Surjective (f.etalePiOneMap hx)

/-- Definitional expansion of `IsHomotopyExactPiOne`. -/
theorem isHomotopyExactPiOne_def {F X S : Scheme.{u}} (g : F ⟶ X) (f : X ⟶ S)
    {u : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = s) : IsHomotopyExactPiOne g f hu hx =
      ((g.etalePiOneMap hu).toMonoidHom.range = (f.etalePiOneMap hx).toMonoidHom.ker ∧
        Function.Surjective (f.etalePiOneMap hx)) := rfl

@[simp, grind =]
lemma isHomotopyExactPiOne_iff {F X S : Scheme.{u}} (g : F ⟶ X) (f : X ⟶ S)
    {u : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = s) : IsHomotopyExactPiOne g f hu hx ↔
      (g.etalePiOneMap hu).toMonoidHom.range = (f.etalePiOneMap hx).toMonoidHom.ker ∧
        Function.Surjective (f.etalePiOneMap hx) := Iff.rfl

/-- **Galois-categorical criterion for Grothendieck homotopy exactness** between connected schemes
$F \xrightarrow{g} X \xrightarrow{f} S$. -/
theorem isHomotopyExactPiOne_iff_galois {F X S : Scheme.{u}}
    [ConnectedSpace F] [ConnectedSpace X] [ConnectedSpace S] (g : F ⟶ X) (f : X ⟶ S)
    {u : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = s) :
    IsHomotopyExactPiOne g f hu hx ↔
      ((∀ W : TauCeti.FiniteEtaleScheme S,
          PreGaloisCategory.IsSplitTrivial
            ((TauCeti.FiniteEtaleScheme.pullback (g ≫ f)).obj W)) ∧
        ∀ Y : TauCeti.FiniteEtaleScheme X, PreGaloisCategory.IsConnected Y →
          Nonempty (⊤_ (TauCeti.FiniteEtaleScheme F) ⟶
            (TauCeti.FiniteEtaleScheme.pullback g).obj Y) →
          ∃ Z : TauCeti.FiniteEtaleScheme S, PreGaloisCategory.IsConnected Z ∧
            Nonempty ((TauCeti.FiniteEtaleScheme.pullback f).obj Z ⟶ Y)) ∧
      ∀ Z : TauCeti.FiniteEtaleScheme S, ConnectedSpace Z.obj.left →
        ConnectedSpace (((TauCeti.FiniteEtaleScheme.pullback f).obj Z).obj.left) :=
  and_congr (TauCeti.FiniteEtaleScheme.range_mapAutFiber_eq_ker_mapAutFiber_iff g f hu hx)
    (TauCeti.FiniteEtaleScheme.surjective_mapAutFiber_iff_preservesConnectedSpace f hx)

/-- **Topological quotient isomorphism of a homotopy exact sequence**:
$\pi_1^{\text{ét}}(X, \bar{x}) / \ker(f_*) \simeq \pi_1^{\text{ét}}(S, \bar{s})$. -/
def homotopyExactBaseQuotientEquiv {F X S : Scheme.{u}} {g : F ⟶ X} {f : X ⟶ S}
    {u : Spec (.of Ω) ⟶ F} {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    {hu : u ≫ g = x} {hx : x ≫ f = s} (hex : IsHomotopyExactPiOne g f hu hx) :
    X.EtaleFundamentalGroup x ⧸ (f.etalePiOneMap hx).toMonoidHom.ker ≃ₜ*
      S.EtaleFundamentalGroup s :=
  PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv (f.etalePiOneMap hx) hex.2

/-- **Section splitting of $\pi_1^{\text{ét}}$**: if $f : X \to S$ admits a section
$\sigma : S \to X$ ($\sigma \gg f = \mathrm{id}_S$) compatible with geometric basepoints
($h\sigma : \bar{s} \gg \sigma = \bar{x}$), then $\sigma_*$ is a continuous right inverse to $f_*$,
so $f_*$ is surjective and $\sigma_*$ is injective. -/
theorem surjective_etalePiOneMap_of_section {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X)
    (hσf : σ ≫ f = 𝟙 S) {x : Spec (.of Ω) ⟶ X} {s : Spec (.of Ω) ⟶ S}
    (hσ : s ≫ σ = x) (hx : x ≫ f = s) :
    (f.etalePiOneMap hx).comp (σ.etalePiOneMap hσ) =
      ContinuousMonoidHom.id (S.EtaleFundamentalGroup s) ∧
      Function.Surjective (f.etalePiOneMap hx) ∧
      Function.Injective (σ.etalePiOneMap hσ) := by
  have hid : s ≫ 𝟙 S = s := Category.comp_id s
  have hsf : s ≫ σ ≫ f = s := by rw [hσf, Category.comp_id]
  have hcomp : (f.etalePiOneMap hx).comp (σ.etalePiOneMap hσ) =
      ContinuousMonoidHom.id (S.EtaleFundamentalGroup s) := by
    rw [← Hom.etalePiOneMap_comp σ f hσ hx hsf]
    have heq : Hom.etalePiOneMap (σ ≫ f) hsf = Hom.etalePiOneMap (𝟙 S) hid := by
      have h : ∀ (g : S ⟶ S) (_ : g = 𝟙 S) (hg : s ≫ g = s),
          Hom.etalePiOneMap g hg = Hom.etalePiOneMap (𝟙 S) hid := by rintro _ rfl _; rfl
      exact h (σ ≫ f) hσf hsf
    rw [heq, Hom.etalePiOneMap_id]
  have hlinv : Function.LeftInverse (f.etalePiOneMap hx) (σ.etalePiOneMap hσ) := fun γ ↦
    congr($hcomp γ)
  exact ⟨hcomp, hlinv.surjective, hlinv.injective⟩

/-- **Unconditional base case of homotopy exactness**: for any scheme $X$ over a separably closed
base $S = \mathrm{Spec}(\Omega)$ with $g = \mathrm{id}_X$, the sequence
$X \xrightarrow{\mathrm{id}_X} X \xrightarrow{f} \mathrm{Spec}(\Omega)$ satisfies
`IsHomotopyExactPiOne`. -/
theorem isHomotopyExactPiOne_id_left {X : Scheme.{u}}
    (f : X ⟶ Spec (.of Ω)) {x : Spec (.of Ω) ⟶ X}
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Ω Ω))) :
    IsHomotopyExactPiOne (𝟙 X) f (Category.comp_id x) hx := by
  rw [isHomotopyExactPiOne_iff, Hom.etalePiOneMap_id]
  refine ⟨?_, fun τ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  ext γ; rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨γ, rfl⟩⟩

end EtalePiOne

/-- **Galois comparison for $\mathrm{Spec}(K)$.** For a field $K$ embedded into a Galois separably
closed extension $\Omega / K$, the Galois group $\mathrm{Gal}(\Omega / K)$ is canonically isomorphic
as a topological group to $\pi_1^{\text{ét}}(\mathrm{Spec}(K), \bar{x})$. -/
def etalePiOneSpecFieldEquiv (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] [IsGalois K Ω] :
    Gal(Ω/K) ≃ₜ*
      (Spec (.of K)).EtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  TauCeti.FiniteEtaleScheme.galContinuousMulEquivAutFiber K Ω

/-- **Sharpness counterexample**: along the non-geometrically-connected quadratic cover
$f : \mathrm{Spec}(\mathbb{C}) \to \mathrm{Spec}(\mathbb{R})$, `IsHomotopyExactPiOne` fails for
every fiber morphism $g : F \to \mathrm{Spec}(\mathbb{C})$ because $f_*$ is not surjective. -/
theorem not_isHomotopyExactPiOne_realToComplex {F : Scheme.{0}} {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (g : F ⟶ Spec (.of ℂ)) {u : Spec (.of Ω) ⟶ F}
    {x : Spec (.of Ω) ⟶ Spec (.of ℂ)} {s : Spec (.of Ω) ⟶ Spec (.of ℝ)} (hu : u ≫ g = x)
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) = s) :
    ¬ IsHomotopyExactPiOne g (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) hu hx :=
  fun hex ↦ TauCeti.FiniteEtaleScheme.not_surjective_mapAutFiber_realToComplex hx hex.2

/-! ### 2. Functorial $\mu_n$ Étale Cohomology, Kummer--Brauer & $\mathrm{Br}'(X)$ -/

section GmMuFunctoriality

private lemma ext_map_pullback_eq_of_natTrans {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasExt.{u} A] [HasExt.{u} B]
    {pb₁ pb₂ : A ⥤ B} [pb₁.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [pb₂.Additive] [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    (τ : pb₁ ⟶ pb₂) {I : A} {I' : B} {c₁ : I' ⟶ pb₁.obj I} {c₂ : I' ⟶ pb₂.obj I}
    (hc : c₁ ≫ τ.app I = c₂) {G : A} {F : B} {φ₁ : pb₁.obj G ⟶ F} {φ₂ : pb₂.obj G ⟶ F}
    (hφ : τ.app G ≫ φ₂ = φ₁) (n : ℕ) (x : Ext I G n) :
    ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp (Ext.mk₀ φ₁) (add_zero n) =
      ((Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
  rw [← hφ, ← hc]
  calc ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
        (Ext.mk₀ (τ.app G ≫ φ₂)) (add_zero n)
      = ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
          ((Ext.mk₀ (τ.app G)).comp (Ext.mk₀ φ₂) (add_zero 0)) (add_zero n) := by
          rw [Ext.mk₀_comp_mk₀]
    _ = (((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp
          (Ext.mk₀ (τ.app G)) (add_zero n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n)]
    _ = ((Ext.mk₀ c₁).comp ((x.mapExactFunctor pb₁).comp (Ext.mk₀ (τ.app G)) (add_zero n))
          (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n)]
    _ = ((Ext.mk₀ c₁).comp ((Ext.mk₀ (τ.app _)).comp (x.mapExactFunctor pb₂) (zero_add n))
          (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.mapExactFunctor_comp_mk₀_natTransApp]
    _ = (((Ext.mk₀ c₁).comp (Ext.mk₀ (τ.app _)) (zero_add 0)).comp
          (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
          rw [Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n)]
    _ = ((Ext.mk₀ (c₁ ≫ τ.app _)).comp (x.mapExactFunctor pb₂) (zero_add n)).comp
          (Ext.mk₀ φ₂) (add_zero n) := by rw [Ext.mk₀_comp_mk₀]

private lemma ext_map_pullback_id_eq {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {pb : A ⥤ A} [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (τ : pb ⟶ 𝟭 A) {I G : A} {c : I ⟶ pb.obj I} (hc : c ≫ τ.app I = 𝟙 I)
    {φ : pb.obj G ⟶ G} (hφ : τ.app G ≫ 𝟙 G = φ) (n : ℕ) (x : Ext I G n) :
    ((Ext.mk₀ c).comp (x.mapExactFunctor pb) (zero_add n)).comp (Ext.mk₀ φ) (add_zero n) = x := by
  rw [ext_map_pullback_eq_of_natTrans τ hc hφ n x, Ext.id_mapExactFunctor, Ext.mk₀_id_comp]
  exact Ext.comp_mk₀_id x

private lemma ext_map_pullback_comp_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasExt.{u} A] [HasExt.{u} B] [HasExt.{u} C]
    {pb₁₂ : C ⥤ A} {pb₂ : C ⥤ B} {pb₁ : B ⥤ A} [pb₁₂.Additive] [pb₂.Additive] [pb₁.Additive]
    [PreservesFiniteLimits pb₁₂] [PreservesFiniteColimits pb₁₂] [PreservesFiniteLimits pb₂]
    [PreservesFiniteColimits pb₂] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    (τ : pb₁₂ ⟶ pb₂ ⋙ pb₁) {I_C G : C} {I_B H : B} {I_A K : A}
    {c₁₂ : I_A ⟶ pb₁₂.obj I_C} {c₁ : I_A ⟶ pb₁.obj I_B} {c₂ : I_B ⟶ pb₂.obj I_C}
    (hc : c₁₂ ≫ τ.app I_C = c₁ ≫ pb₁.map c₂)
    {φ₁₂ : pb₁₂.obj G ⟶ K} {φ₂ : pb₂.obj G ⟶ H} {φ₁ : pb₁.obj H ⟶ K}
    (hφ : τ.app G ≫ (pb₁.map φ₂ ≫ φ₁) = φ₁₂) (n : ℕ) (x : Ext I_C G n) :
    ((Ext.mk₀ c₁₂).comp (x.mapExactFunctor pb₁₂) (zero_add n)).comp (Ext.mk₀ φ₁₂) (add_zero n) =
      ((Ext.mk₀ c₁).comp ((((Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp
        (Ext.mk₀ φ₂) (add_zero n)).mapExactFunctor pb₁) (zero_add n)).comp
        (Ext.mk₀ φ₁) (add_zero n) := by
  rw [ext_map_pullback_eq_of_natTrans τ hc hφ n x, Ext.comp_mapExactFunctor]; symm
  rw [Ext.mapExactFunctor_comp pb₁, Ext.mapExactFunctor_comp pb₁,
    Ext.mapExactFunctor_mk₀ pb₁, Ext.mapExactFunctor_mk₀ pb₁,
    ← Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n), Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

private lemma ext_postcomp_eq_of_eq {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I G F : A} (φ : G ⟶ F) {n : ℕ} {x y : Ext I G n} (h : x = y) :
    x.comp (Ext.mk₀ φ) (add_zero n) = y.comp (Ext.mk₀ φ) (add_zero n) :=
  congrArg (fun z : Ext I G n ↦ z.comp (Ext.mk₀ φ) (add_zero n)) h

private lemma ext_pullback_hom_id_eq {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {pb : A ⥤ A} [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (τ : pb ⟶ 𝟭 A) {I G : A} {c : I ⟶ pb.obj I} (hc : c ≫ τ.app I = 𝟙 I)
    {φ : pb.obj G ⟶ G} (hφ : τ.app G ≫ 𝟙 G = φ) (n : ℕ) (F : Ext I G n →+ Ext I G n)
    (hF : ∀ x, F x = ((Ext.mk₀ c).comp (x.mapExactFunctor pb) (zero_add n)).comp
      (Ext.mk₀ φ) (add_zero n)) : F = AddMonoidHom.id (Ext I G n) := by
  ext x; rw [AddMonoidHom.id_apply, hF x]; exact ext_map_pullback_id_eq τ hc hφ n x

private lemma ext_pullback_hom_comp_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasExt.{u} A] [HasExt.{u} B] [HasExt.{u} C]
    {pb₁₂ : C ⥤ A} {pb₂ : C ⥤ B} {pb₁ : B ⥤ A} [pb₁₂.Additive] [pb₂.Additive] [pb₁.Additive]
    [PreservesFiniteLimits pb₁₂] [PreservesFiniteColimits pb₁₂] [PreservesFiniteLimits pb₂]
    [PreservesFiniteColimits pb₂] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    (τ : pb₁₂ ⟶ pb₂ ⋙ pb₁) {I_C G : C} {I_B H : B} {I_A K : A}
    {c₁₂ : I_A ⟶ pb₁₂.obj I_C} {c₁ : I_A ⟶ pb₁.obj I_B} {c₂ : I_B ⟶ pb₂.obj I_C}
    (hc : c₁₂ ≫ τ.app I_C = c₁ ≫ pb₁.map c₂)
    {φ₁₂ : pb₁₂.obj G ⟶ K} {φ₂ : pb₂.obj G ⟶ H} {φ₁ : pb₁.obj H ⟶ K}
    (hφ : τ.app G ≫ (pb₁.map φ₂ ≫ φ₁) = φ₁₂) (n : ℕ)
    (F₁₂ : Ext I_C G n →+ Ext I_A K n) (F₁ : Ext I_B H n →+ Ext I_A K n)
    (F₂ : Ext I_C G n →+ Ext I_B H n)
    (h₁₂ : ∀ z, F₁₂ z = ((Ext.mk₀ c₁₂).comp (z.mapExactFunctor pb₁₂) (zero_add n)).comp
      (Ext.mk₀ φ₁₂) (add_zero n))
    (h₁ : ∀ y, F₁ y = ((Ext.mk₀ c₁).comp (y.mapExactFunctor pb₁) (zero_add n)).comp
      (Ext.mk₀ φ₁) (add_zero n))
    (h₂ : ∀ z, F₂ z = ((Ext.mk₀ c₂).comp (z.mapExactFunctor pb₂) (zero_add n)).comp
      (Ext.mk₀ φ₂) (add_zero n)) : F₁₂ = F₁.comp F₂ := by
  ext z; rw [AddMonoidHom.comp_apply, h₁₂ z, h₁ (F₂ z), h₂ z]
  exact ext_map_pullback_comp_eq τ hc hφ n z

private lemma conjugateIsoEquiv_symm_hom_comp {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : R₂ ≅ R₁)
    (A : C) (B : D) (h : L₂.obj A ⟶ B) :
    adj₁.homEquiv A B (((conjugateIsoEquiv adj₂ adj₁).symm e).hom.app A ≫ h) =
      adj₂.homEquiv A B h ≫ e.hom.app B := by
  have hunit := unit_conjugateEquiv adj₂ adj₁ ((conjugateEquiv adj₂ adj₁).symm e.hom) A
  rw [(conjugateEquiv adj₂ adj₁).apply_symm_apply] at hunit
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  change (adj₁.unit.app A ≫ R₁.map (((conjugateEquiv adj₂ adj₁).symm e.hom).app A)) ≫ R₁.map h = _
  rw [← hunit, Category.assoc, ← e.hom.naturality, Category.assoc]

private lemma conjugateIsoEquiv_symm_hom_id {C : Type*} [Category* C] {L R : C ⥤ C}
    (adj : L ⊣ R) (e : 𝟭 C ≅ R) (A : C) :
    adj.homEquiv A A (((conjugateIsoEquiv Adjunction.id adj).symm e).hom.app A) = e.hom.app A := by
  have h := conjugateIsoEquiv_symm_hom_comp adj Adjunction.id e A A (𝟙 ((𝟭 C).obj A))
  have hid : Adjunction.id.homEquiv A A (𝟙 ((𝟭 C).obj A)) = 𝟙 A := by
    rw [Adjunction.homEquiv_unit]; simp
  rwa [Category.comp_id, hid, Category.id_comp] at h

private lemma comp_chain_reduce {C : Type*} [Category* C] {x₁ x₂ x₃ x₄ x₅ x₇ x₉ y₆ : C}
    (a : x₁ ⟶ x₂) (b : x₂ ⟶ x₃) (c : x₃ ⟶ x₄) (d : x₄ ⟶ x₅) (e : x₅ ⟶ x₄) (f : x₄ ⟶ x₇)
    (g : x₇ ⟶ y₆) (h : y₆ ⟶ x₉) (f' : x₃ ⟶ y₆) (c' : y₆ ⟶ x₇) (a' : x₂ ⟶ x₉)
    (h1 : d ≫ e = 𝟙 x₄) (h2 : c ≫ f = f' ≫ c') (h3 : c' ≫ g = 𝟙 y₆) (h4 : b ≫ f' ≫ h = a') :
    (a ≫ b ≫ c ≫ d) ≫ (e ≫ f) ≫ (g ≫ h) = a ≫ a' := by
  calc (a ≫ b ≫ c ≫ d) ≫ (e ≫ f) ≫ (g ≫ h)
      = a ≫ b ≫ c ≫ (d ≫ e) ≫ f ≫ g ≫ h := by simp only [Category.assoc]
    _ = a ≫ b ≫ (c ≫ f) ≫ g ≫ h := by rw [h1, Category.id_comp, Category.assoc]
    _ = a ≫ b ≫ f' ≫ (c' ≫ g) ≫ h := by rw [h2]; simp only [Category.assoc]
    _ = a ≫ a' := by rw [h3, Category.id_comp, h4]

namespace Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

private def localSiteAdj : f.smallEtalePullback AddCommGrpCat.{u} ⊣
    f.smallEtalePushforward AddCommGrpCat.{u} :=
  f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology

private def localConstantComparison :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (f.smallEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) :=
  (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))).inv

private def localStructurePushforwardHom :
    Y.smallEtaleStructureSheaf ⟶
      (f.smallEtalePushforward CommRingCat.{u}).obj X.smallEtaleStructureSheaf where
  hom :=
    { app U := ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
        pullback.fst ((Etale.forget Y).obj U.unop).hom f).appTop
      naturality {U V} φ := by
        let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
        let eV := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)
        have hnat : ((Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left ≫ eU.hom =
            eV.hom ≫ ((CategoryTheory.Over.pullback f).map ((Etale.forget Y).map φ.unop)).left :=
          congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality φ.unop)
        have hcomm : ((CategoryTheory.Over.pullback f).map ((Etale.forget Y).map φ.unop)).left ≫
            pullback.fst ((Etale.forget Y).obj U.unop).hom f =
            pullback.fst ((Etale.forget Y).obj V.unop).hom f ≫
              ((Etale.forget Y).map φ.unop).left := by
          dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_fst _ _ _
        have hcomp : ((Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left ≫
            (eU.hom ≫ pullback.fst ((Etale.forget Y).obj U.unop).hom f) =
            (eV.hom ≫ pullback.fst ((Etale.forget Y).obj V.unop).hom f) ≫
            ((Etale.forget Y).map φ.unop).left := by
          rw [← Category.assoc, hnat, Category.assoc, hcomm, ← Category.assoc]
        exact (Scheme.Hom.comp_appTop _ _).symm.trans
          ((congrArg Scheme.Hom.appTop hcomp.symm).trans (Scheme.Hom.comp_appTop _ _)) }

private def localGmPushforwardHom :
    Y.smallEtaleGm ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (Units.map ((localStructurePushforwardHom f).hom.app U).hom.toMonoidHom).toAdditive
      naturality {_ _} φ := by
        ext a; apply Additive.toMul.injective; apply Units.ext
        exact congr($((localStructurePushforwardHom f).hom.naturality φ) a.toMul.val) }

private lemma localGmPushforwardHom_app_apply (U : Y.Etale) (a : Additive Γ(U.left, ⊤)ˣ) :
    (localGmPushforwardHom f).hom.app (op U) a = Additive.ofMul
      (Units.map ((localStructurePushforwardHom f).hom.app (op U)).hom.toMonoidHom a.toMul) := rfl

private def localGmPullbackHom :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm ⟶ X.smallEtaleGm :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv Y.smallEtaleGm X.smallEtaleGm).symm
    (localGmPushforwardHom f)

/-- Contravariant pullback homomorphism $f^* : H^i_{\text{ét}}(Y, \mathbb{G}_m) \to
H^i_{\text{ét}}(X, \mathbb{G}_m)$ on small étale $\mathbb{G}_m$-cohomology. -/
def etaleGmCohomologyPullback (n : ℕ) : Y.smallEtaleGm.H n →+ X.smallEtaleGm.H n :=
  (Sheaf.H.map (localGmPullbackHom f) n).comp
    (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u}) (localConstantComparison f)
      Y.smallEtaleGm n)

private lemma etaleGmCohomologyPullback_eq (n : ℕ) (y : Y.smallEtaleGm.H n) :
    f.etaleGmCohomologyPullback n y =
      ((Ext.mk₀ (localConstantComparison f)).comp
        (y.mapExactFunctor (f.smallEtalePullback AddCommGrpCat.{u})) (zero_add n)).comp
        (Ext.mk₀ (localGmPullbackHom f)) (add_zero n) :=
  ext_postcomp_eq_of_eq (localGmPullbackHom f)
    (Sheaf.H.pullback_apply (f.smallEtalePullback AddCommGrpCat.{u}) (localConstantComparison f) y)

private def sheafPushforwardNatIsoOfBaseIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] {K : GrothendieckTopology D} {F G : C ⥤ D}
    (hF : F.IsContinuous J K) (hG : G.IsContinuous J K) (e : F ≅ G) :
    let _ := hF; let _ := hG
    G.sheafPushforwardContinuous AddCommGrpCat.{u} J K ≅
      F.sheafPushforwardContinuous AddCommGrpCat.{u} J K :=
  let _ := hF; let _ := hG
  NatIso.ofComponents
    (fun S ↦
      { hom := ⟨Functor.whiskerRight (NatIso.op e).hom S.obj⟩
        inv := ⟨Functor.whiskerRight (NatIso.op e).inv S.obj⟩
        hom_inv_id := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          change S.obj.map (e.hom.app U.unop).op ≫ S.obj.map (e.inv.app U.unop).op = 𝟙 _
          rw [← S.obj.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, S.obj.map_id]
        inv_hom_id := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          change S.obj.map (e.inv.app U.unop).op ≫ S.obj.map (e.hom.app U.unop).op = 𝟙 _
          rw [← S.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, S.obj.map_id] })
    fun η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (η.hom.naturality (e.hom.app U.unop).op).symm

private def localBaseChangeId (X : Scheme.{u}) : smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  ((Etale.forgetFullyFaithful X).whiskeringRight X.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
      Functor.rightUnitor (Etale.forget X) ≪≫ (Functor.leftUnitor (Etale.forget X)).symm)

private lemma localBaseChangeId_hom_app_left (X : Scheme.{u}) (U : X.Etale) :
    ((localBaseChangeId X).hom.app U).left =
      (Comma.leftIso ((smallEtaleBaseChangeCompForgetIso (𝟙 X)).app U)).hom ≫
        pullback.fst ((Etale.forget X).obj U).hom (𝟙 X) := by
  have h1 := ((Etale.forgetFullyFaithful X).whiskeringRight X.Etale).map_preimage
    (((smallEtaleBaseChangeCompForgetIso (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
      Functor.rightUnitor (Etale.forget X) ≪≫ (Functor.leftUnitor (Etale.forget X)).symm).hom)
  have h2 : ((localBaseChangeId X).hom.app U).left = _ := congrArg (fun α ↦ (α.app U).left) h1
  refine h2.trans ?_
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Iso.symm_hom, Functor.leftUnitor_inv_app,
    CategoryTheory.Over.comp_left, CategoryTheory.Over.id_left]
  have hpb := congrArg CommaMorphism.left <|
    conjugateEquiv_counit (CategoryTheory.Over.mapPullbackAdj (𝟙 X))
      (Adjunction.id (C := CategoryTheory.Over X)) (CategoryTheory.Over.mapId X).inv
      ((Etale.forget X).obj U)
  simp only [Functor.id_map, Adjunction.id_counit, NatTrans.id_app, CategoryTheory.Over.comp_left,
    CategoryTheory.Over.mapPullbackAdj_counit_app, CategoryTheory.Over.id_left] at hpb
  have hpb' : (CategoryTheory.Over.pullbackId.hom.app ((Etale.forget X).obj U)).left =
      pullback.fst ((Etale.forget X).obj U).hom (𝟙 X) :=
    (Category.comp_id _).symm.trans (hpb.trans (Category.id_comp _))
  rw [hpb']; simp only [Category.comp_id]; rfl

/-- Identity functoriality of `etaleGmCohomologyPullback` in every degree `n : ℕ`. -/
@[simp, grind =]
theorem etaleGmCohomologyPullback_id (X : Scheme.{u}) (n : ℕ) :
    etaleGmCohomologyPullback (𝟙 X) n = AddMonoidHom.id (X.smallEtaleGm.H n) := by
  let adj₁ := localSiteAdj (𝟙 X)
  let pfIso := sheafPushforwardNatIsoOfBaseIso
    (J := X.smallEtaleTopology) (K := X.smallEtaleTopology)
    inferInstance inferInstance (localBaseChangeId X)
  let τIso := (conjugateIsoEquiv Adjunction.id adj₁).symm pfIso
  have hconst : localConstantComparison (𝟙 X) ≫
      τIso.hom.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) =
      𝟙 _ := by
    let cX := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    let Z₀ := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj cX
    let isoZ : (smallEtalePullback (𝟙 X) AddCommGrpCat.{u}).obj Z₀ ≅ Z₀ :=
      (smallEtaleBaseChange (𝟙 X)).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        X.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
    have hisoZ : isoZ.hom = (smallEtaleBaseChange (𝟙 X)).sheafPullbackConstantSheafHom
        AddCommGrpCat.{u} X.smallEtaleTopology X.smallEtaleTopology
        (AddCommGrpCat.of (ULift.{u} ℤ)) := Functor.sheafPullbackConstantSheafIso_hom _ _ _ _ _
    change isoZ.inv ≫ τIso.hom.app Z₀ = 𝟙 Z₀
    rw [Iso.inv_comp_eq, Category.comp_id]; symm; rw [hisoZ]
    apply (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
      cX Z₀).injective
    have hL := (smallEtaleBaseChange (𝟙 X)).homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} X.smallEtaleTopology X.smallEtaleTopology
      (AddCommGrpCat.of (ULift.{u} ℤ)) (𝟙 Z₀)
    rw [Category.comp_id] at hL; refine hL.trans ?_
    rw [Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply]
    rw [conjugateIsoEquiv_symm_hom_id adj₁ pfIso Z₀]
    apply NatTrans.ext; funext U; rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
    change (toSheafify X.smallEtaleTopology cX).app (op ((smallEtaleBaseChange (𝟙 X)).obj U.unop)) ≫
        𝟙 _ = (toSheafify X.smallEtaleTopology cX).app U ≫
          Z₀.obj.map ((localBaseChangeId X).hom.app U.unop).op
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      ((toSheafify X.smallEtaleTopology cX).naturality ((localBaseChangeId X).hom.app U.unop).op))
  have hgm : τIso.hom.app X.smallEtaleGm ≫ 𝟙 X.smallEtaleGm = localGmPullbackHom (𝟙 X) := by
    refine (Category.comp_id (f := τIso.hom.app X.smallEtaleGm)).trans ?_
    apply (adj₁.homEquiv X.smallEtaleGm X.smallEtaleGm).injective
    have hRhs : adj₁.homEquiv X.smallEtaleGm X.smallEtaleGm (localGmPullbackHom (𝟙 X)) =
        localGmPushforwardHom (𝟙 X) := by
      rw [localGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
    rw [hRhs, conjugateIsoEquiv_symm_hom_id adj₁ pfIso X.smallEtaleGm]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext a
    apply Additive.toMul.injective; apply Units.ext
    exact congrArg (fun k ↦ k.appTop a.toMul.val) (localBaseChangeId_hom_app_left X U.unop)
  exact ext_pullback_hom_id_eq τIso.hom hconst hgm n
    (etaleGmCohomologyPullback (𝟙 X) n) (etaleGmCohomologyPullback_eq (𝟙 X) n)

private def localBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChange (f ≫ g) ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange :=
  ((Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).preimageIso
    ((smallEtaleBaseChangeCompForgetIso (f ≫ g)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget Z) (CategoryTheory.Over.pullbackComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtaleBaseChangeCompForgetIso g).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (smallEtaleBaseChangeCompForgetIso f).symm ≪≫
      (Functor.associator _ _ _).symm)

private lemma localBaseChangeComp_hom_app_left_comp_fst (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
    ((localBaseChangeComp f g).hom.app U).left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app
          (g.smallEtaleBaseChange.obj U))).hom ≫
        pullback.fst ((Etale.forget Y).obj (g.smallEtaleBaseChange.obj U)).hom f) ≫
      ((Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Z).obj U).hom g) =
      (Comma.leftIso ((f ≫ g).smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Etale.forget Z).obj U).hom (f ≫ g) := by
  have h1 := ((Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).map_preimage
    (((f ≫ g).smallEtaleBaseChangeCompForgetIso ≪≫
      Functor.isoWhiskerLeft (Etale.forget Z) (CategoryTheory.Over.pullbackComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight g.smallEtaleBaseChangeCompForgetIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ f.smallEtaleBaseChangeCompForgetIso.symm ≪≫
      (Functor.associator _ _ _).symm).hom)
  have h2 : ((localBaseChangeComp f g).hom.app U).left = _ := congrArg (fun α ↦ (α.app U).left) h1
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, CategoryTheory.Over.comp_left, Category.comp_id, Category.id_comp,
    Iso.symm_hom] at h2
  have hinvf := congrArg CommaMorphism.left
    (f.smallEtaleBaseChangeCompForgetIso.inv_hom_id_app (g.smallEtaleBaseChange.obj U))
  have hinvg := congrArg CommaMorphism.left (g.smallEtaleBaseChangeCompForgetIso.inv_hom_id_app U)
  have hnatg : ((CategoryTheory.Over.pullback f).map
      (g.smallEtaleBaseChangeCompForgetIso.inv.app U)).left ≫
      pullback.fst ((Etale.forget Y).obj (g.smallEtaleBaseChange.obj U)).hom f =
      pullback.fst ((CategoryTheory.Over.pullback g).obj ((Etale.forget Z).obj U)).hom f ≫
        (g.smallEtaleBaseChangeCompForgetIso.inv.app U).left := pullback.lift_fst _ _ _
  have hpb := congrArg CommaMorphism.left <|
    conjugateEquiv_counit (CategoryTheory.Over.mapPullbackAdj (f ≫ g))
      ((CategoryTheory.Over.mapPullbackAdj f).comp (CategoryTheory.Over.mapPullbackAdj g))
      (CategoryTheory.Over.mapComp f g).inv ((Etale.forget Z).obj U)
  simp only [Functor.comp_map, Adjunction.comp_counit_app, CategoryTheory.Over.comp_left,
    CategoryTheory.Over.mapPullbackAdj_counit_app, CategoryTheory.Over.map_map_left,
    CategoryTheory.Over.homMk_left] at hpb
  exact (congrArg (· ≫ _) h2).trans (comp_chain_reduce _ _ _ _ _ _ _ _ _ _ _ hinvf hnatg hinvg hpb)

private def localPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.smallEtalePushforward AddCommGrpCat.{u} ⋙ g.smallEtalePushforward AddCommGrpCat.{u} ≅
      (f ≫ g).smallEtalePushforward AddCommGrpCat.{u} :=
  sheafPushforwardNatIsoOfBaseIso inferInstance
    (Functor.isContinuous_comp g.smallEtaleBaseChange f.smallEtaleBaseChange
      Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology)
    (localBaseChangeComp f g)

private lemma localPushforwardCompIso_hom_app_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Z.Etaleᵒᵖ) :
    (((localPushforwardCompIso f g).hom.app B).hom).app U =
      B.obj.map ((localBaseChangeComp f g).hom.app U.unop).op := rfl

private def localPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtalePullback AddCommGrpCat.{u} ≅
      g.smallEtalePullback AddCommGrpCat.{u} ⋙ f.smallEtalePullback AddCommGrpCat.{u} :=
  (conjugateIsoEquiv ((localSiteAdj g).comp (localSiteAdj f)) (localSiteAdj (f ≫ g))).symm
    (localPushforwardCompIso f g)

private lemma localPullbackCompIso_hom_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : (f.smallEtalePullback AddCommGrpCat.{u}).obj
      ((g.smallEtalePullback AddCommGrpCat.{u}).obj A) ⟶ B) :
    (localSiteAdj (f ≫ g)).homEquiv A B ((localPullbackCompIso f g).hom.app A ≫ h) =
      (localSiteAdj g).homEquiv A _ ((localSiteAdj f).homEquiv _ B h) ≫
        (localPushforwardCompIso f g).hom.app B := by
  dsimp only [localPullbackCompIso]
  rw [conjugateIsoEquiv_symm_hom_comp (localSiteAdj (f ≫ g))
    ((localSiteAdj g).comp (localSiteAdj f)) (localPushforwardCompIso f g),
    Adjunction.comp_homEquiv, Equiv.trans_apply]

attribute [irreducible] localBaseChangeId localBaseChangeComp localPushforwardCompIso
  localPullbackCompIso

private lemma etaleGmCohomologyPullback_comp_const (f : X ⟶ Y) (g : Y ⟶ Z) :
    localConstantComparison (f ≫ g) ≫
      (localPullbackCompIso f g).hom.app
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) =
      localConstantComparison f ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map (localConstantComparison g) := by
  let adj₁ := localSiteAdj (f ≫ g); let adjf := localSiteAdj f; let adjg := localSiteAdj g
  let cZ := (Functor.const Z.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let cY := (Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let cX := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let ZZ := (presheafToSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj cZ
  let ZY := (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj cY
  let ZX := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj cX
  let efg : ((f ≫ g).smallEtalePullback AddCommGrpCat.{u}).obj ZZ ≅ ZX :=
    (f ≫ g).smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Z.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
  let ef : (f.smallEtalePullback AddCommGrpCat.{u}).obj ZY ≅ ZX :=
    f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
  let eg : (g.smallEtalePullback AddCommGrpCat.{u}).obj ZZ ≅ ZY :=
    g.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Z.smallEtaleTopology Y.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
  have hhom : efg.hom = (localPullbackCompIso f g).hom.app ZZ ≫
      (f.smallEtalePullback AddCommGrpCat.{u}).map eg.hom ≫ ef.hom := by
    let fHom : (f.smallEtalePullback AddCommGrpCat.{u}).obj ZY ⟶ ZX :=
      f.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
    let gHom : (g.smallEtalePullback AddCommGrpCat.{u}).obj ZZ ⟶ ZY :=
      g.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
        Z.smallEtaleTopology Y.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
    have hefg : efg.hom = (f ≫ g).smallEtaleBaseChange.sheafPullbackConstantSheafHom
        AddCommGrpCat.{u} Z.smallEtaleTopology X.smallEtaleTopology
        (AddCommGrpCat.of (ULift.{u} ℤ)) := Functor.sheafPullbackConstantSheafIso_hom _ _ _ _ _
    have hef : ef.hom = fHom := Functor.sheafPullbackConstantSheafIso_hom _ _ _ _ _
    have heg : eg.hom = gHom := Functor.sheafPullbackConstantSheafIso_hom _ _ _ _ _
    rw [hefg, hef, heg]
    apply (((sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
      cZ ZX).injective
    have hL := (f ≫ g).smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Z.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
      (𝟙 ZX)
    rw [Category.comp_id] at hL; refine hL.trans ?_
    let hfHom := f.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift.{u} ℤ))
      (𝟙 ZX)
    rw [Category.comp_id, Adjunction.comp_homEquiv] at hfHom
    dsimp only [Equiv.trans_apply] at hfHom
    rw [Adjunction.homEquiv_id] at hfHom
    have hmid : adjf.homEquiv ((g.smallEtalePullback AddCommGrpCat.{u}).obj ZZ) ZX
        ((f.smallEtalePullback AddCommGrpCat.{u}).map gHom ≫ fHom) =
        gHom ≫ adjf.homEquiv ZY ZX fHom := adjf.homEquiv_naturality_left gHom fHom
    have hRg := g.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp
      AddCommGrpCat.{u} Z.smallEtaleTopology Y.smallEtaleTopology
      (AddCommGrpCat.of (ULift.{u} ℤ)) (adjf.homEquiv ZY ZX fHom)
    rw [Adjunction.comp_homEquiv] at hRg; dsimp only [Equiv.trans_apply] at hRg
    have hRhs :
        (((sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).comp adj₁).homEquiv
          cZ ZX) ((localPullbackCompIso f g).hom.app ZZ ≫
            (f.smallEtalePullback AddCommGrpCat.{u}).map gHom ≫ fHom) =
        (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u}).homEquiv cZ _
          (adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom) ≫
            (localPushforwardCompIso f g).hom.app ZX) := by
      rw [Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply]
      rw [localPullbackCompIso_hom_comp f g ZZ ZX, hmid]
    refine Eq.trans ?_ hRhs.symm
    rw [Adjunction.homEquiv_apply]
    apply NatTrans.ext; funext U
    have hRgU : (toSheafify Z.smallEtaleTopology cZ).app U ≫
        ((adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom)).hom.app U) =
        (toSheafify Y.smallEtaleTopology cY).app (op (g.smallEtaleBaseChange.obj U.unop)) ≫
          ((adjf.homEquiv ZY ZX fHom).hom.app (op (g.smallEtaleBaseChange.obj U.unop))) := by
      have h := congrArg (fun α ↦ α.app U) hRg; rw [Adjunction.homEquiv_apply] at h; exact h
    have hRfU : (toSheafify Y.smallEtaleTopology cY).app (op (g.smallEtaleBaseChange.obj U.unop)) ≫
        ((adjf.homEquiv ZY ZX fHom).hom.app (op (g.smallEtaleBaseChange.obj U.unop))) =
        (toSheafify X.smallEtaleTopology cX).app
          (op (f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj U.unop))) := by
      have h := congrArg (fun α ↦ α.app (op (g.smallEtaleBaseChange.obj U.unop))) hfHom
      rw [Adjunction.homEquiv_apply] at h; exact h
    change (toSheafify X.smallEtaleTopology cX).app
        (op ((f ≫ g).smallEtaleBaseChange.obj U.unop)) =
      ((toSheafify Z.smallEtaleTopology cZ).app U ≫
        ((adjg.homEquiv ZZ _ (gHom ≫ adjf.homEquiv ZY ZX fHom)).hom.app U)) ≫
        (((localPushforwardCompIso f g).hom.app ZX).hom).app U
    rw [localPushforwardCompIso_hom_app_app, hRgU, hRfU]
    exact (Category.id_comp _).symm.trans ((toSheafify X.smallEtaleTopology cX).naturality
      ((localBaseChangeComp f g).hom.app U.unop).op)
  change efg.inv ≫ (localPullbackCompIso f g).hom.app ZZ =
    ef.inv ≫ (f.smallEtalePullback AddCommGrpCat.{u}).map eg.inv
  rw [Iso.inv_comp_eq, hhom]
  simp only [Category.assoc]
  rw [ef.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, eg.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

private lemma etaleGmCohomologyPullback_comp_gm (f : X ⟶ Y) (g : Y ⟶ Z) :
    (localPullbackCompIso f g).hom.app Z.smallEtaleGm ≫
      ((f.smallEtalePullback AddCommGrpCat.{u}).map (localGmPullbackHom g) ≫
        localGmPullbackHom f) = localGmPullbackHom (f ≫ g) := by
  let adj₁ := localSiteAdj (f ≫ g); let adjf := localSiteAdj f; let adjg := localSiteAdj g
  apply (adj₁.homEquiv Z.smallEtaleGm X.smallEtaleGm).injective
  have hRhs : adj₁.homEquiv Z.smallEtaleGm X.smallEtaleGm (localGmPullbackHom (f ≫ g)) =
      localGmPushforwardHom (f ≫ g) := by
    rw [localGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  have hgf : adjg.homEquiv Z.smallEtaleGm Y.smallEtaleGm (localGmPullbackHom g) =
      localGmPushforwardHom g := by
    rw [localGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  have hff : adjf.homEquiv Y.smallEtaleGm X.smallEtaleGm (localGmPullbackHom f) =
      localGmPushforwardHom f := by
    rw [localGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  rw [hRhs, localPullbackCompIso_hom_comp f g Z.smallEtaleGm X.smallEtaleGm,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, hff, hgf]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    smallEtalePushforward_map_hom_app, localPushforwardCompIso_hom_app_app]
  ext a
  change X.smallEtaleGm.obj.map ((localBaseChangeComp f g).hom.app U.unop).op
      ((localGmPushforwardHom f).hom.app (op (g.smallEtaleBaseChange.obj U.unop))
        ((localGmPushforwardHom g).hom.app U a)) =
    (localGmPushforwardHom (f ≫ g)).hom.app U a
  apply Additive.toMul.injective; apply Units.ext
  have hmap := congrArg Scheme.Hom.appTop (localBaseChangeComp_hom_app_left_comp_fst f g U.unop)
  simp only [Scheme.Hom.comp_appTop] at hmap
  exact congrArg (fun k ↦ k a.toMul.val) hmap

/-- Contravariant composition functoriality of `etaleGmCohomologyPullback` in every degree `n`. -/
@[simp, grind =]
theorem etaleGmCohomologyPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).etaleGmCohomologyPullback n =
      (f.etaleGmCohomologyPullback n).comp (g.etaleGmCohomologyPullback n) := by
  exact ext_pullback_hom_comp_eq (localPullbackCompIso f g).hom
    (etaleGmCohomologyPullback_comp_const f g) (etaleGmCohomologyPullback_comp_gm f g) n
    ((f ≫ g).etaleGmCohomologyPullback n) (f.etaleGmCohomologyPullback n)
    (g.etaleGmCohomologyPullback n) (etaleGmCohomologyPullback_eq (f ≫ g) n)
    (etaleGmCohomologyPullback_eq f n) (etaleGmCohomologyPullback_eq g n)

/-- Covariant morphism $\mu_{n, Y_{\text{ét}}} \to f_{*,\text{ét}} \mu_{n, X_{\text{ét}}}$. -/
def smallEtaleMuPushforwardHom (n : ℕ) :
    Y.smallEtaleMu n ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleMu n) where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (restrictRootsOfUnity ((localStructurePushforwardHom f).hom.app U).hom n).toAdditive
      naturality {U _} φ := by
        ext u; let u' : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := u
        let hnat := (localStructurePushforwardHom f).hom.naturality φ
        exact congrArg Additive.ofMul
          (Subtype.ext (Units.ext congr($hnat (u'.toMul : Γ(U.unop.left, ⊤)ˣ).val))) }

/-- Adjoint pullback morphism $f^{*}_{\text{ét}} \mu_{n, Y} \to \mu_{n, X}$. -/
def smallEtaleMuPullbackHom (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (Y.smallEtaleMu n) ⟶ X.smallEtaleMu n :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv (Y.smallEtaleMu n) (X.smallEtaleMu n)).symm
    (f.smallEtaleMuPushforwardHom n)

/-- Contravariant pullback $f^* : H^i_{\text{ét}}(Y, \mu_n) \to H^i_{\text{ét}}(X, \mu_n)$. -/
def smallEtaleMuCohomologyMap (n i : ℕ) : (Y.smallEtaleMu n).H i →+ (X.smallEtaleMu n).H i :=
  (Sheaf.H.map (f.smallEtaleMuPullbackHom n) i).comp
    (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u}) (localConstantComparison f)
      (Y.smallEtaleMu n) i)

private lemma smallEtaleMuToGm_comp_pushforwardHom (n : ℕ) :
    Y.smallEtaleMuToGm n ≫ localGmPushforwardHom f =
      f.smallEtaleMuPushforwardHom n ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (X.smallEtaleMuToGm n) := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext u
  let u' : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := u
  exact (congrArg ((localGmPushforwardHom f).hom.app (op U.unop))
    (Y.smallEtaleMuToGm_app_apply n U.unop u')).trans
    ((localGmPushforwardHom_app_apply f U.unop _).trans
      (X.smallEtaleMuToGm_app_apply n (f.smallEtaleBaseChange.obj U.unop)
        (Additive.ofMul (restrictRootsOfUnity
          ((localStructurePushforwardHom f).hom.app U).hom n u'.toMul))).symm)

private lemma map_smallEtaleMuToGm_comp_pullbackHom (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (Y.smallEtaleMuToGm n) ≫ localGmPullbackHom f =
      f.smallEtaleMuPullbackHom n ≫ X.smallEtaleMuToGm n := by
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  dsimp only [localGmPullbackHom, smallEtaleMuPullbackHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact smallEtaleMuToGm_comp_pushforwardHom f n

private lemma smallEtalePowHom_comp_pushforwardHom (n : ℕ) :
    Y.smallEtalePowHom n ≫ localGmPushforwardHom f =
      localGmPushforwardHom f ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (X.smallEtalePowHom n) := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext u
  let u' : Additive Γ(U.unop.left, ⊤)ˣ := u
  let φ := ((localStructurePushforwardHom f).hom.app (op U.unop)).hom.toMonoidHom
  exact (congrArg ((localGmPushforwardHom f).hom.app (op U.unop))
    (Y.smallEtalePowHom_app_apply n U.unop u')).trans
    ((localGmPushforwardHom_app_apply f U.unop _).trans
      ((congrArg Additive.ofMul (map_pow (Units.map φ) u'.toMul n)).trans
        ((X.smallEtalePowHom_app_apply n (f.smallEtaleBaseChange.obj U.unop)
          (Additive.ofMul (Units.map φ u'.toMul))).symm.trans
          (congrArg ((X.smallEtalePowHom n).hom.app (op (f.smallEtaleBaseChange.obj U.unop)))
            (localGmPushforwardHom_app_apply f U.unop u')).symm)))

private lemma map_smallEtalePowHom_comp_pullbackHom (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (Y.smallEtalePowHom n) ≫ localGmPullbackHom f =
      localGmPullbackHom f ≫ X.smallEtalePowHom n := by
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  dsimp only [localGmPullbackHom]
  rw [Equiv.apply_symm_apply]
  exact smallEtalePowHom_comp_pushforwardHom f n

private lemma sheaf_equiv₀_map_terminal {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] (G : Sheaf J AddCommGrpCat.{u})
    {T₁ T₂ : C} (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂) (m : T₁ ⟶ T₂) (x : G.H 0) :
    G.obj.map m.op (Sheaf.H.equiv₀ G hT₂ x) = Sheaf.H.equiv₀ G hT₁ x := by
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [Sheaf.H.equiv₀, Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  have hM : (constantSheafAdj J AddCommGrpCat.{u} hT₂).homAddEquiv _ _ g ≫ G.obj.map m.op =
      (constantSheafAdj J AddCommGrpCat.{u} hT₁).homAddEquiv _ _ g := by
    unfold constantSheaf at g ⊢
    simp only [Adjunction.homAddEquiv, constantSheafAdj, AddEquiv.coe_mk,
      Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit,
      Functor.comp_obj, Functor.const_obj_obj,
      ObjectProperty.ι_obj, evaluation_obj_obj, constantPresheafAdj_unit_app, Category.id_comp]
    have hnat := ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≫ g.hom).naturality m.op
    exact hnat.symm.trans (Category.id_comp _)
  exact congr($hM (ULift.up (1 : ℤ)))

/-- Under `smallEtaleGmH0AddEquiv`, degree-$0$ $\mathbb{G}_m$-cohomology pullback coincides with
`Units.map f.appTop.hom.toMonoidHom` on global units. -/
theorem smallEtaleGmH0AddEquiv_etaleGmCohomologyPullback_zero (y : Y.smallEtaleGm.H 0) :
    X.smallEtaleGmH0AddEquiv (f.etaleGmCohomologyPullback 0 y) =
      Additive.ofMul (Units.map f.appTop.hom.toMonoidHom (Y.smallEtaleGmH0AddEquiv y).toMul) := by
  let TY : Y.Etale := Etale.mk (𝟙 Y); let TX : X.Etale := Etale.mk (𝟙 X)
  have hTY : IsTerminal TY := Etale.mkIdTerminal Y
  have hTX : IsTerminal TX := Etale.mkIdTerminal X
  have hfTY : IsTerminal (f.smallEtaleBaseChange.obj TY) := hTY.isTerminalObj f.smallEtaleBaseChange
  let m : TX ⟶ f.smallEtaleBaseChange.obj TY := hfTY.from TX
  let py := Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
    (localConstantComparison f) Y.smallEtaleGm 0 y
  have h0 : X.smallEtaleGmH0AddEquiv (f.etaleGmCohomologyPullback 0 y) =
      (localGmPullbackHom f).hom.app (op TX)
        (Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hTX py) :=
    (Sheaf.H.equiv₀_naturality hTX (localGmPullbackHom f) py).symm
  let adj₀ := f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology
  have hpul : Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hfTY py =
      ((adj₀.unit.app Y.smallEtaleGm).hom.app (op TY)) (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y) :=
    Sheaf.H.equiv₀_pullback_sheafPullback (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology)
      f.smallEtaleBaseChange hTY hfTY Y.smallEtaleGm y
  have hterm := sheaf_equiv₀_map_terminal
    ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hTX hfTY m py
  have heval : (localGmPullbackHom f).hom.app (op TX)
      (((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm).obj.map m.op
        (Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hfTY py)) =
      X.smallEtaleGm.obj.map m.op
        ((localGmPullbackHom f).hom.app (op (f.smallEtaleBaseChange.obj TY))
          (Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hfTY py)) :=
    congr($((localGmPullbackHom f).hom.naturality m.op)
      (Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm) hfTY py))
  have hRhs : adj₀.unit.app Y.smallEtaleGm ≫ (f.smallEtalePushforward AddCommGrpCat.{u}).map
      (localGmPullbackHom f) = localGmPushforwardHom f := by
    change adj₀.homEquiv Y.smallEtaleGm X.smallEtaleGm (localGmPullbackHom f) = _
    rw [localGmPullbackHom, smallEtaleAdjunction_def]; exact Equiv.apply_symm_apply _ _
  have h1 := congrArg (fun η : Y.smallEtaleGm ⟶
    (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm ↦ η.hom.app (op TY)) hRhs
  have happ : (localGmPullbackHom f).hom.app (op (f.smallEtaleBaseChange.obj TY))
      ((adj₀.unit.app Y.smallEtaleGm).hom.app (op TY)
        (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y)) =
      (localGmPushforwardHom f).hom.app (op TY) (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y) :=
    congr($h1 (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y))
  have hstep1 : X.smallEtaleGmH0AddEquiv (f.etaleGmCohomologyPullback 0 y) =
      X.smallEtaleGm.obj.map m.op
        ((localGmPushforwardHom f).hom.app (op TY) (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y)) :=
    h0.trans ((congrArg ((localGmPullbackHom f).hom.app (op TX)) hterm.symm).trans
      (heval.trans ((congrArg (fun z ↦ X.smallEtaleGm.obj.map m.op
        ((localGmPullbackHom f).hom.app (op (f.smallEtaleBaseChange.obj TY)) z)) hpul).trans
        (congrArg (X.smallEtaleGm.obj.map m.op) happ))))
  let eTY := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app TY)
  let k : (f.smallEtaleBaseChange.obj TY).left ⟶ TY.left :=
    eTY.hom ≫ pullback.fst ((Etale.forget Y).obj TY).hom f
  have hsnd_TY : ((Etale.forget X).obj (f.smallEtaleBaseChange.obj TY)).hom =
      eTY.hom ≫ pullback.snd ((Etale.forget Y).obj TY).hom f :=
    (CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app TY)).symm
  have hm_w : ((Etale.forget X).map m).left ≫
      ((Etale.forget X).obj (f.smallEtaleBaseChange.obj TY)).hom = ((Etale.forget X).obj TX).hom :=
    CategoryTheory.Over.w ((Etale.forget X).map m)
  have hcomp0 : (((Etale.forget X).map m).left ≫
      (eTY.hom ≫ pullback.fst ((Etale.forget Y).obj TY).hom f)) ≫
        ((Etale.forget Y).obj TY).hom = ((Etale.forget X).obj TX).hom ≫ f := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eTY.hom, ← hsnd_TY,
      ← Category.assoc, hm_w]
  have hcomp_f : m.left ≫ k = f :=
    (Category.comp_id (m.left ≫ k)).symm.trans (hcomp0.trans (Category.id_comp f))
  refine hstep1.trans ((X.smallEtaleGm_map_apply m _).trans
    ((congrArg (fun z ↦ Additive.ofMul (Units.map m.left.appTop.hom.toMonoidHom z.toMul))
      (localGmPushforwardHom_app_apply f TY _)).trans ?_))
  rw [Y.smallEtaleGmH0AddEquiv_def]
  exact congrArg Additive.ofMul (Units.ext
    (congr($((Scheme.Hom.comp_appTop m.left k).symm.trans (congrArg Scheme.Hom.appTop hcomp_f))
      (Sheaf.H.equiv₀ Y.smallEtaleGm hTY y).toMul.val)))

end Hom

/-- In the additive category `Sheaf S.smallEtaleTopology AddCommGrpCat.{u}`, the $n$-th power
endomorphism `S.smallEtalePowHom n` on $\mathbb{G}_m$ equals scalar multiplication `n • 𝟙 _`. -/
theorem smallEtalePowHom_eq_nsmul_id (S : Scheme.{u}) (n : ℕ) :
    S.smallEtalePowHom n = n • 𝟙 S.smallEtaleGm := by
  induction n with
  | zero =>
    rw [zero_smul]; apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext u
    let u' : Additive Γ(U.unop.left, ⊤)ˣ := u
    exact (S.smallEtalePowHom_app_apply 0 U.unop u').trans (by rw [pow_zero, ofMul_one]; rfl)
  | succ m ih =>
    rw [succ_nsmul, ← ih]; apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext u
    let u' : Additive Γ(U.unop.left, ⊤)ˣ := u
    have h1 := S.smallEtalePowHom_app_apply (m + 1) U.unop u'
    have h2 := S.smallEtalePowHom_app_apply m U.unop u'
    change (S.smallEtalePowHom (m + 1)).hom.app (op U.unop) u' =
      (S.smallEtalePowHom m).hom.app (op U.unop) u' + u
    rw [h1, h2]
    exact show Additive.ofMul (u'.toMul ^ (m + 1)) = Additive.ofMul (u'.toMul ^ m) + u' by
      rw [pow_succ, ofMul_mul, ofMul_toMul]

/-- On every degree $i \ge 0$ of small étale cohomology $H^i_{\text{ét}}(S, \mathbb{G}_m)$, the map
induced by `S.smallEtalePowHom n` is multiplication by $n$ (`x ↦ n • x`). -/
private lemma ext_postcomp_nsmul_id {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I G : A} {φ : G ⟶ G} {n : ℕ} (hφ : φ = n • 𝟙 G) (i : ℕ) (x : Ext I G i) :
    (Ext.mk₀ φ).postcomp I (add_zero i) x = n • x := by
  subst hφ; induction n with
  | zero => rw [zero_smul, zero_smul, Ext.mk₀_zero]; exact Ext.comp_zero x G 0 i (add_zero i)
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, Ext.mk₀_add]
    change x.comp (Ext.mk₀ (m • 𝟙 G) + Ext.mk₀ (𝟙 G)) (add_zero i) = _
    rw [Ext.comp_add, Ext.comp_mk₀_id]; exact congrArg (· + x) ih

private lemma ext_nsmul_postcomp_eq_zero {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I M G : A} {ι : M ⟶ G} {p : G ⟶ G} {n : ℕ} (hcomp : ι ≫ p = 0) (hp : p = n • 𝟙 G)
    (z : Ext I M 2) : n • (Ext.mk₀ ι).postcomp I (add_zero 2) z = 0 := by
  rw [← ext_postcomp_nsmul_id hp 2]
  change (z.comp (Ext.mk₀ ι) (add_zero 2)).comp (Ext.mk₀ p) (add_zero 2) = 0
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hcomp, Ext.mk₀_zero, Ext.comp_zero]

@[simp, grind =]
theorem map_smallEtalePowHom_apply (S : Scheme.{u}) (n i : ℕ) (x : S.smallEtaleGm.H i) :
    Sheaf.H.map (S.smallEtalePowHom n) i x = n • x :=
  ext_postcomp_nsmul_id (smallEtalePowHom_eq_nsmul_id S n) i x

section AbstractBrauerAlgebra

private def abNTorsion (G : Type*) [AddCommGroup G] (n : ℕ) : AddSubgroup G where
  carrier := {c : G | n • c = 0}
  zero_mem' := smul_zero n
  add_mem' {a b} (ha : n • a = 0) (hb : n • b = 0) := by
    change n • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} (ha : n • a = 0) := by change n • (-a) = 0; rw [smul_neg, ha, neg_zero]

private def abTorsion (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {c : G | ∃ n : ℕ, 0 < n ∧ n • c = 0}
  zero_mem' := ⟨1, Nat.zero_lt_one, one_smul ℕ 0⟩
  add_mem' {a b} := fun ⟨m, hm, hma⟩ ⟨n, hn, hnb⟩ ↦ ⟨m * n, Nat.mul_pos hm hn, by
    change (m * n) • (a + b) = 0
    have ha : (m * n) • a = 0 := by rw [mul_comm m n, mul_smul, hma, smul_zero]
    have hb : (m * n) • b = 0 := by rw [mul_smul, hnb, smul_zero]
    rw [smul_add, ha, hb, add_zero]⟩
  neg_mem' {a} := fun ⟨m, hm, hma⟩ ↦ ⟨m, hm, by change m • (-a) = 0; rw [smul_neg, hma, neg_zero]⟩

private lemma biUnion_abNTorsion_pos (G : Type*) [AddCommGroup G] :
    (⋃ (n : ℕ) (_ : 0 < n), (abNTorsion G n : Set G)) = (abTorsion G : Set G) :=
  Set.ext fun _ ↦ ⟨fun h ↦ by
    rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨hn_pos, hc⟩
    exact ⟨n, hn_pos, hc⟩,
    fun ⟨n, hn_pos, hc⟩ ↦ Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn_pos, hc⟩⟩⟩

private def abTorsionSubgroupMap {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (B₁ : AddSubgroup G₁) (B₂ : AddSubgroup G₂) (h₁ : B₁ = abTorsion G₁) (h₂ : B₂ = abTorsion G₂)
    (φ : G₁ →+ G₂) : B₁ →+ B₂ where
  toFun c := ⟨φ c.1, by
    rcases (h₁ ▸ c.2 : c.1 ∈ abTorsion G₁) with ⟨n, hn, hnc⟩
    exact h₂.symm ▸ (⟨n, hn, by rw [← map_nsmul, hnc, map_zero]⟩ : φ c.1 ∈ abTorsion G₂)⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' _ _ := Subtype.ext (map_add φ _ _)

private lemma mem_abNTorsion_iff {G : Type*} [AddCommGroup G] {B : AddSubgroup G} {n : ℕ}
    (hB : B = abNTorsion G n) (c : G) : (n • c = 0) ↔ c ∈ B := hB ▸ Iff.rfl

private lemma mem_abTorsion_of_nsmul_eq_zero {G : Type*} [AddCommGroup G] {B : AddSubgroup G}
    (hB : B = abTorsion G) {n : ℕ} (hn : 0 < n) {c : G} (hc : n • c = 0) : c ∈ B :=
  hB.symm ▸ ⟨n, hn, hc⟩

private lemma eq_iff_of_eq {α : Type*} {a b c : α} (h : a = b) : (a = c ↔ b = c) := h ▸ Iff.rfl

private lemma ext_δ_eq_zero_iff {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I : A} {S : ShortComplex A} (hS : S.ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (p : Ext I S.X₃ n₀) :
    hS.extClass.postcomp I h p = 0 ↔
      ∃ q : Ext I S.X₂ n₀, (Ext.mk₀ S.g).postcomp I (add_zero n₀) q = p :=
  ⟨fun hp ↦ Ext.covariant_sequence_exact₃ I hS p h hp,
   fun ⟨q, hq⟩ ↦ by
     rw [← hq]; change (q.comp (Ext.mk₀ S.g) (add_zero n₀)).comp hS.extClass h = 0
     rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]⟩

private lemma ext_map_g_eq_zero_iff {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I : A} {S : ShortComplex A} (hS : S.ShortExact) (i : ℕ) (c : Ext I S.X₂ i) :
    (Ext.mk₀ S.g).postcomp I (add_zero i) c = 0 ↔
      ∃ z : Ext I S.X₁ i, (Ext.mk₀ S.f).postcomp I (add_zero i) z = c :=
  ⟨fun hc ↦ Ext.covariant_sequence_exact₂ I hS c hc,
   fun ⟨z, hz⟩ ↦ by
     rw [← hz]; change (z.comp (Ext.mk₀ S.f) (add_zero i)).comp (Ext.mk₀ S.g) (add_zero i) = 0
     rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]⟩

private def abEquivSubgroup {P M G : Type*} [AddCommGroup P] [AddCommGroup M] [AddCommGroup G]
    (B : AddSubgroup G) (δ : P →+ M) (ι : M →+ G) (n : ℕ)
    (hker : ∀ p : P, p ∈ δ.ker ↔ ∃ q : P, n • q = p) (him : ∀ c : G, (∃ z : M, ι z = c) ↔ c ∈ B)
    (hex : ∀ z : M, ι z = 0 → ∃ p : P, δ p = z) (hdiv : ∀ p : P, ∃ q : P, n • q = p) : M ≃+ B :=
  AddEquiv.ofBijective
    ({ toFun := fun z ↦ ⟨ι z, (him (ι z)).mp ⟨z, rfl⟩⟩
       map_zero' := Subtype.ext (map_zero ι)
       map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) } : M →+ B)
    ⟨fun z₁ z₂ hz ↦ by
      have hsub : ι (z₁ - z₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hz
      obtain ⟨p, hp⟩ := hex (z₁ - z₂) hsub
      exact sub_eq_zero.mp (hp.symm.trans (AddMonoidHom.mem_ker.mp ((hker p).mpr (hdiv p)))),
     fun ⟨c, hc⟩ ↦ let ⟨z, hz⟩ := (him c).mpr hc; ⟨z, Subtype.ext hz⟩⟩

end AbstractBrauerAlgebra

/-- The **$n$-torsion subgroup of $H^2_{\text{ét}}(X, \mathbb{G}_m)$**, i.e. $\mathrm{Br}'(X)[n] =
\{c \in H^2_{\text{ét}}(X, \mathbb{G}_m) \mid n \cdot c = 0\}$. -/
def cohomologicalBrauerNTorsion (X : Scheme.{u}) (n : ℕ) : AddSubgroup (X.smallEtaleGm.H 2) :=
  abNTorsion (X.smallEtaleGm.H 2) n

/-- **Grothendieck's cohomological Brauer group** $\mathrm{Br}'(X) =
H^2_{\text{ét}}(X, \mathbb{G}_m)_{\mathrm{tors}}$ of a scheme $X$. -/
def CohomologicalBrauerGroup (X : Scheme.{u}) : AddSubgroup (X.smallEtaleGm.H 2) :=
  abTorsion (X.smallEtaleGm.H 2)

/-- Exhaustion of $\mathrm{Br}'(X)$ as the union of its positive $n$-torsion subgroups. -/
theorem biUnion_cohomologicalBrauerNTorsion_pos (X : Scheme.{u}) :
    (⋃ (n : ℕ) (_ : 0 < n), (X.cohomologicalBrauerNTorsion n : Set (X.smallEtaleGm.H 2))) =
      (X.CohomologicalBrauerGroup : Set (X.smallEtaleGm.H 2)) :=
  biUnion_abNTorsion_pos (X.smallEtaleGm.H 2)

/-- Contravariant pullback homomorphism $f^* : \mathrm{Br}'(Y) \to \mathrm{Br}'(X)$. -/
def Hom.cohomologicalBrauerPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.CohomologicalBrauerGroup →+ X.CohomologicalBrauerGroup :=
  abTorsionSubgroupMap Y.CohomologicalBrauerGroup X.CohomologicalBrauerGroup rfl rfl
    (f.etaleGmCohomologyPullback 2)

/-- Identity functoriality of `Hom.cohomologicalBrauerPullback`. -/
@[simp, grind =] theorem Hom.cohomologicalBrauerPullback_id (X : Scheme.{u}) :
    Hom.cohomologicalBrauerPullback (𝟙 X) = AddMonoidHom.id X.CohomologicalBrauerGroup :=
  AddMonoidHom.ext fun c ↦ Subtype.ext
    (DFunLike.congr_fun (Hom.etaleGmCohomologyPullback_id X 2) c.1)

/-- Contravariant composition law $(f \gg g)^* = f^* \circ g^*$ on `CohomologicalBrauerGroup`. -/
@[simp, grind =] theorem Hom.cohomologicalBrauerPullback_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).cohomologicalBrauerPullback =
      f.cohomologicalBrauerPullback.comp g.cohomologicalBrauerPullback :=
  AddMonoidHom.ext fun c ↦ Subtype.ext
    (DFunLike.congr_fun (Hom.etaleGmCohomologyPullback_comp f g 2) c.1)

/-- The **degree-$1$ Kummer--Picard--Brauer connecting homomorphism** $\delta^1_n$. -/
def kummerBrauerDelta (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    X.smallEtaleGm.H 1 →+ (X.smallEtaleMu n).H 2 :=
  Sheaf.H.δ (shortExact_smallEtaleKummerShortComplex X n hn) 1 2 rfl

/-- **Exactness at $H^1_{\text{ét}}(X, \mathbb{G}_m)$ of the Kummer--Picard--Brauer sequence**. -/
theorem mem_ker_kummerBrauerDelta_iff (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (p : X.smallEtaleGm.H 1) :
    p ∈ (X.kummerBrauerDelta n hn).ker ↔ ∃ q : X.smallEtaleGm.H 1, n • q = p :=
  (AddMonoidHom.mem_ker).trans <|
    (ext_δ_eq_zero_iff (shortExact_smallEtaleKummerShortComplex X n hn) rfl p).trans <|
      exists_congr fun q ↦ eq_iff_of_eq (map_smallEtalePowHom_apply X n 1 q)

/-- **Exactness at $H^2_{\text{ét}}(X, \mathbb{G}_m)$ of the Kummer--Picard--Brauer sequence**. -/
theorem mem_range_smallEtaleMuToGm_H2_iff (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (c : X.smallEtaleGm.H 2) :
    (∃ z : (X.smallEtaleMu n).H 2, Sheaf.H.map (X.smallEtaleMuToGm n) 2 z = c) ↔
      c ∈ X.cohomologicalBrauerNTorsion n :=
  (ext_map_g_eq_zero_iff (shortExact_smallEtaleKummerShortComplex X n hn) 2 c).symm.trans
    ((eq_iff_of_eq (map_smallEtalePowHom_apply X n 2 c)).trans (mem_abNTorsion_iff rfl c))

private lemma kummerBrauer_exact_H2 (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (z : (X.smallEtaleMu n).H 2) (hz : Sheaf.H.map (X.smallEtaleMuToGm n) 2 z = 0) :
    ∃ p : X.smallEtaleGm.H 1, X.kummerBrauerDelta n hn p = z :=
  Sheaf.H.longSequence_exact₁ (shortExact_smallEtaleKummerShortComplex X n hn) z hz rfl

/-- **Isomorphism $H^2_{\text{ét}}(X, \mu_n) \simeq \mathrm{Br}'(X)[n]$** under $n$-divisibility. -/
def muTwoCohomologyEquivBrauerNTorsion (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (hdiv : ∀ p : X.smallEtaleGm.H 1, ∃ q : X.smallEtaleGm.H 1, n • q = p) :
    (X.smallEtaleMu n).H 2 ≃+ X.cohomologicalBrauerNTorsion n :=
  abEquivSubgroup (X.cohomologicalBrauerNTorsion n) (X.kummerBrauerDelta n hn)
    (Sheaf.H.map (X.smallEtaleMuToGm n) 2) n (mem_ker_kummerBrauerDelta_iff X n hn)
    (mem_range_smallEtaleMuToGm_H2_iff X n hn) (kummerBrauer_exact_H2 X n hn) hdiv

private def localKummerPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (Y.smallEtaleKummerShortComplex n).map (f.smallEtalePullback AddCommGrpCat.{u}) ⟶
      X.smallEtaleKummerShortComplex n :=
  ⟨f.smallEtaleMuPullbackHom n, Hom.localGmPullbackHom f, Hom.localGmPullbackHom f,
    (Hom.map_smallEtaleMuToGm_comp_pullbackHom f n).symm,
    (Hom.map_smallEtalePowHom_comp_pullbackHom f n).symm⟩

/-- Naturality of the degree-$1$ Kummer--Picard--Brauer connecting homomorphism $\delta^1_n$. -/
theorem Hom.smallEtaleMuCohomologyMap_kummerBrauerDelta {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (p : Y.smallEtaleGm.H 1) :
    f.smallEtaleMuCohomologyMap n 2 (Y.kummerBrauerDelta n hnY p) =
      X.kummerBrauerDelta n hnX (f.etaleGmCohomologyPullback 1 p) := by
  dsimp only [Hom.smallEtaleMuCohomologyMap, Hom.etaleGmCohomologyPullback, kummerBrauerDelta,
    AddMonoidHom.comp_apply]
  exact Sheaf.H.map_pullback_δ (f.smallEtalePullback AddCommGrpCat.{u})
    (Hom.localConstantComparison f) (shortExact_smallEtaleKummerShortComplex Y n hnY)
    (shortExact_smallEtaleKummerShortComplex X n hnX) (localKummerPullbackHom f n) 1 2 rfl p

end GmMuFunctoriality
end AlgebraicGeometry.Scheme

/-! ### 3. Bloch--Ogus Unramified Étale Cohomology and Unramified Brauer Groups -/

namespace AlgebraicGeometry

/-- Every degree-$2$ $\mu_n$-cohomology class ($n > 0$) maps via $\iota_{n,*}$ into
$\mathrm{Br}'(X)$. -/
theorem map_smallEtaleMuToGm_mem_cohomologicalBrauerGroup (X : Scheme.{u}) {n : ℕ} (hn : 0 < n)
    (z : (X.smallEtaleMu n).H 2) :
    Sheaf.H.map (X.smallEtaleMuToGm n) 2 z ∈ X.CohomologicalBrauerGroup :=
  Scheme.mem_abTorsion_of_nsmul_eq_zero rfl hn
    (Scheme.ext_nsmul_postcomp_eq_zero (X.smallEtaleMuToGm_comp_powHom n)
      (X.smallEtalePowHom_eq_nsmul_id n) z)

private lemma addEquiv_ofMul_mem_range_iff {A B U V : Type*} [AddZeroClass A] [AddZeroClass B]
    [Monoid U] [Monoid V] (eA : A ≃+ Additive U) (eB : B ≃+ Additive V) (φ : A →+ B) (ψ : U →* V)
    (h : ∀ a, eB (φ a) = Additive.ofMul (ψ (eA a).toMul)) (c : B) :
    (∃ y : A, φ y = c) ↔ ∃ u : U, ψ u = (eB c).toMul :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨(eA y).toMul, by rw [← hy, h y, toMul_ofMul]⟩, fun ⟨u, hu⟩ ↦
    ⟨eA.symm (.ofMul u), eB.injective <| by
      rw [h, AddEquiv.apply_symm_apply, toMul_ofMul, hu, ofMul_toMul]⟩⟩

@[instance_reducible] private def brauerAddGroup (X : Scheme.{u}) :
    AddGroup X.CohomologicalBrauerGroup := inferInstance

attribute [irreducible] Scheme.Hom.etaleGmCohomologyPullback
  Scheme.Hom.smallEtaleMuCohomologyMap Scheme.CohomologicalBrauerGroup
  Scheme.Hom.cohomologicalBrauerPullback

private lemma brauerPullback_exists_of_factor {W V X : Scheme.{u}} (g : W ⟶ V) (η : W ⟶ X)
    (h : ∃ v : V ⟶ X, g ≫ v = η) (c : X.CohomologicalBrauerGroup) :
    ∃ b : V.CohomologicalBrauerGroup, g.cohomologicalBrauerPullback b =
      η.cohomologicalBrauerPullback c :=
  let ⟨v, hv⟩ := h
  ⟨v.cohomologicalBrauerPullback c,
    hv ▸ (DFunLike.congr_fun (Scheme.Hom.cohomologicalBrauerPullback_comp g v) c).symm⟩

private def abIndexedRangeSubgroup {G : Type*} [AddGroup G] {ι : Type*}
    (P : ι → Prop) {B : ι → Type*} [∀ i, AddGroup (B i)] (φ : ∀ i, B i →+ G) :
    AddSubgroup G where
  carrier := {c : G | ∀ i : ι, P i → ∃ y : B i, φ i y = c}
  zero_mem' _ _ := ⟨0, map_zero _⟩
  add_mem' ha hb i hi := let ⟨y₁, hy₁⟩ := ha i hi; let ⟨y₂, hy₂⟩ := hb i hi
    ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]⟩
  neg_mem' ha i hi := let ⟨y, hy⟩ := ha i hi; ⟨-y, by rw [map_neg, hy]⟩

private lemma abIndexedRangeSubgroup_eq_top_of_empty {G : Type*} [AddGroup G] {ι : Type*}
    {P : ι → Prop} (hP : ∀ i, ¬ P i) {B : ι → Type*} [∀ i, AddGroup (B i)]
    (φ : ∀ i, B i →+ G) : abIndexedRangeSubgroup P φ = ⊤ :=
  eq_top_iff.mpr fun _ _ i hi ↦ (hP i hi).elim

/-- A subring $V \subseteq K$ of a field $K$ over a commutative base ring $k$ is a **$k$-discrete
valuation subring with fraction field $K$** when $V$ contains the image of $k \to K$, $V$ is a
discrete valuation ring, and $K$ is the fraction field of $V$. -/
@[expose] def IsValuationSubringOver (k : Type u) [CommRing k] {K : Type u} [Field K]
    [Algebra k K] (V : Subring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ V) ∧ IsDiscreteValuationRing V ∧ IsFractionRing V K

/-- Definitional expansion of `IsValuationSubringOver`. -/
theorem isValuationSubringOver_def (k : Type u) [CommRing k] {K : Type u} [Field K] [Algebra k K]
    (V : Subring K) : IsValuationSubringOver k V =
      ((∀ a : k, algebraMap k K a ∈ V) ∧ IsDiscreteValuationRing V ∧ IsFractionRing V K) := rfl

@[simp, grind =]
lemma isValuationSubringOver_iff (k : Type u) [CommRing k] {K : Type u} [Field K] [Algebra k K]
    (V : Subring K) : IsValuationSubringOver k V ↔
      (∀ a : k, algebraMap k K a ∈ V) ∧ IsDiscreteValuationRing V ∧ IsFractionRing V K := Iff.rfl

/-- Generic-point morphism $\mathrm{Spec}(K) \to \mathrm{Spec}(V)$ for a subring $V \le K$. -/
def specSubringInclusion {K : Type u} [Field K] (V : Subring K) :
    Spec (.of K) ⟶ Spec (.of V) := Spec.map (CommRingCat.ofHom V.subtype)

/-- **Bloch--Ogus unramified $\mathbb{G}_m$-cohomology** $H^i_{\mathrm{nr}}(K / k, \mathbb{G}_m)
\le H^i_{\text{ét}}(\mathrm{Spec}(K), \mathbb{G}_m)$ over $k$-discrete valuation subrings of $K$. -/
def unramifiedGmCohomology (k K : Type u) [CommRing k] [Field K] [Algebra k K] (i : ℕ) :
    AddSubgroup ((Spec (.of K)).smallEtaleGm.H i) :=
  abIndexedRangeSubgroup (IsValuationSubringOver k)
    fun V : Subring K ↦ (specSubringInclusion V).etaleGmCohomologyPullback i

/-- **Unramified cohomological Brauer group** $\mathrm{Br}_{\mathrm{nr}}(K / k) \le
\mathrm{Br}'(\mathrm{Spec}(K))$ over $k$-discrete valuation subrings of $K$. -/
def unramifiedBrauerGroup (k K : Type u) [CommRing k] [Field K] [Algebra k K] :
    AddSubgroup ((Spec (.of K)).CohomologicalBrauerGroup) :=
  @abIndexedRangeSubgroup _ (brauerAddGroup (Spec (.of K))) _ (IsValuationSubringOver k) _
    (fun V : Subring K ↦ brauerAddGroup (Spec (.of V)))
    fun V : Subring K ↦ (specSubringInclusion V).cohomologicalBrauerPullback

/-- **Valuative Purity Inclusion for $\mathrm{Br}_{\mathrm{nr}}(K / k)$**: along a morphism
$\eta : \mathrm{Spec}(K) \to X$ extending across all $k$-discrete valuation subrings of $K$, every
$c \in \mathrm{Br}'(X)$ pulls back into $\mathrm{Br}_{\mathrm{nr}}(K / k)$. -/
theorem mem_unramifiedBrauerGroup_of_valuative {k K : Type u} [CommRing k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (η : Spec (.of K) ⟶ X)
    (hval : ∀ V : Subring K, IsValuationSubringOver k V →
      ∃ v : Spec (.of V) ⟶ X, specSubringInclusion V ≫ v = η)
    (c : X.CohomologicalBrauerGroup) :
    η.cohomologicalBrauerPullback c ∈ unramifiedBrauerGroup k K :=
  fun V hV ↦ brauerPullback_exists_of_factor (specSubringInclusion V) η (hval V hV) c

private lemma range_subtype_units_iff {K : Type u} [Field K] (V : Subring K) (u : Kˣ) :
    (∃ v : Vˣ, Units.map V.subtype.toMonoidHom v = u) ↔
      (u : K) ∈ V ∧ ((u⁻¹ : Kˣ) : K) ∈ V :=
  ⟨fun ⟨v, hv⟩ ↦ by rw [← hv]; exact ⟨v.val.prop, v⁻¹.val.prop⟩,
   fun ⟨hu, hinv⟩ ↦ ⟨⟨⟨u.val, hu⟩, ⟨(u⁻¹ : Kˣ).val, hinv⟩,
     Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩⟩

private lemma units_map_specMap_mem_range_iff {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) (w : Γ(Spec (.of K), ⊤)ˣ) :
    (∃ u : Γ(Spec (.of R), ⊤)ˣ,
      Units.map (Spec.map (CommRingCat.ofHom φ)).appTop.hom.toMonoidHom u = w) ↔
      ∃ v : Rˣ, Units.map φ.toMonoidHom v =
        Units.map (Scheme.ΓSpecIso (.of K)).hom.hom.toMonoidHom w := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map (Scheme.ΓSpecIso (.of R)).hom.hom.toMonoidHom u, ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom v, ?_⟩⟩
  · subst hu; apply Units.ext
    exact (congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) u.val)).symm
  · apply Units.ext
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) v.val = w.val
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (.of K)).inv (Units.map φ.toMonoidHom v).val = w.val
    rw [hv]; exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of K)) w.val

/-- **Degree-$0$ valuation-unit characterization of $H^0_{\mathrm{nr}}(K / k, \mathbb{G}_m)$**. -/
theorem mem_unramifiedGmCohomology_zero_iff {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    (c : (Spec (.of K)).smallEtaleGm.H 0) :
    c ∈ unramifiedGmCohomology k K 0 ↔
      ∀ V : Subring K, IsValuationSubringOver k V →
        let u : Kˣ := Units.map (Scheme.ΓSpecIso (.of K)).hom.hom.toMonoidHom
          ((Spec (.of K)).smallEtaleGmH0AddEquiv c).toMul
        (u : K) ∈ V ∧ ((u⁻¹ : Kˣ) : K) ∈ V :=
  forall₂_congr fun V _ ↦
    (addEquiv_ofMul_mem_range_iff (Spec (.of V)).smallEtaleGmH0AddEquiv
      (Spec (.of K)).smallEtaleGmH0AddEquiv ((specSubringInclusion V).etaleGmCohomologyPullback 0)
      (Units.map (specSubringInclusion V).appTop.hom.toMonoidHom)
      (specSubringInclusion V).smallEtaleGmH0AddEquiv_etaleGmCohomologyPullback_zero c).trans
      ((units_map_specMap_mem_range_iff V.subtype _).trans (range_subtype_units_iff V _))

/-- Over a field $k$, no subring $V \subseteq k$ can be a $k$-discrete valuation subring. -/
theorem not_isValuationSubringOver_self (k : Type u) [Field k] (V : Subring k) :
    ¬ IsValuationSubringOver k V := by
  rintro ⟨hk, hdvr, _⟩; have htop : V = ⊤ := top_unique fun x _ ↦ hk x; subst htop
  exact @IsDiscreteValuationRing.not_isField _ _ _ hdvr
    (Subring.topEquiv.isField (Field.toIsField k))

/-- **Base-field unramified triviality for $\mathbb{G}_m$**. -/
theorem unramifiedGmCohomology_self_eq_top (k : Type u) [Field k] (i : ℕ) :
    unramifiedGmCohomology k k i = ⊤ :=
  abIndexedRangeSubgroup_eq_top_of_empty (not_isValuationSubringOver_self k)
    fun V : Subring k ↦ (specSubringInclusion V).etaleGmCohomologyPullback i

/-- **Base-field unramified triviality for $\mathrm{Br}_{\mathrm{nr}}$**. -/
theorem unramifiedBrauerGroup_self_eq_top (k : Type u) [Field k] :
    unramifiedBrauerGroup k k = ⊤ :=
  @abIndexedRangeSubgroup_eq_top_of_empty _ (brauerAddGroup (Spec (.of k))) _ _
    (not_isValuationSubringOver_self k) _ (fun V ↦ brauerAddGroup (Spec (.of V))) _

private lemma unramifiedGmCohomology_zero_ne_top_of_ramified {k K : Type u} [CommRing k]
    [Field K] [Algebra k K] {V : Subring K} (hV : IsValuationSubringOver k V) (u : Kˣ)
    (hnot : ((u⁻¹ : Kˣ) : K) ∉ V) : unramifiedGmCohomology k K 0 ≠ ⊤ := fun htop ↦ by
  let c : (Spec (.of K)).smallEtaleGm.H 0 := (Spec (.of K)).smallEtaleGmH0AddEquiv.symm
    (Additive.ofMul (Units.map (Scheme.ΓSpecIso (.of K)).inv.hom.toMonoidHom u))
  have hmem := (mem_unramifiedGmCohomology_zero_iff c).mp (htop ▸ AddSubgroup.mem_top c) V hV
  have hu_eq : Units.map (Scheme.ΓSpecIso (.of K)).hom.hom.toMonoidHom
      ((Spec (.of K)).smallEtaleGmH0AddEquiv c).toMul = u := by
    rw [AddEquiv.apply_symm_apply, toMul_ofMul]; apply Units.ext
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (Scheme.ΓSpecIso (.of K)).hom) u.val = u.val
    rw [(Scheme.ΓSpecIso (.of K)).inv_hom_id]; rfl
  rw [hu_eq] at hmem; exact hnot hmem.2

private lemma exists_valuationSubringOver_int_rat_two_ramified :
    ∃ V : Subring ℚ, IsValuationSubringOver ℤ V ∧ ((2 : ℚ)⁻¹ : ℚ) ∉ V := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have hmem : (2 : ℤ) ∈ P := Ideal.mem_span_singleton_self 2
    rw [hbot] at hmem; exact absurd (Ideal.mem_bot.mp hmem) (by decide)
  let fLoc : Localization.AtPrime P →+* ℚ :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap ℤ ℚ) fun ⟨y, hy⟩ ↦
      IsUnit.mk0 (y : ℚ) (Int.cast_ne_zero.mpr fun h0 ↦ hy (h0 ▸ P.zero_mem))
  have hf_inj : Function.Injective fLoc := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro x hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl x
    have h1 := congrArg fLoc hs.symm
    rw [IsLocalization.lift_eq, map_mul, RingHom.mem_ker.mp hx, zero_mul] at h1
    have ha0 : a = 0 := Int.cast_eq_zero.mp h1
    have hunit : IsUnit (algebraMap ℤ (Localization.AtPrime P) s.val) :=
      IsLocalization.map_units (Localization.AtPrime P) s
    exact Ideal.mem_bot.mpr (hunit.mul_left_eq_zero.mp (hs.trans (by simp [ha0])))
  let V : Subring ℚ := fLoc.range
  let eV : Localization.AtPrime P ≃+* V :=
    RingEquiv.ofBijective fLoc.rangeRestrict
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fLoc.rangeRestrict_surjective⟩
  have hdvr_loc : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hP_ne _
  have hdvr_V : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eV
  have hfrac_V : IsFractionRing V ℚ :=
    { map_units := fun ⟨y, hy⟩ ↦
        IsUnit.mk0 (y : ℚ) fun h ↦ nonZeroDivisors.ne_zero hy (Subtype.ext h)
      surj := fun q ↦ ⟨(⟨(q.num : ℚ), ⟨algebraMap ℤ _ q.num, IsLocalization.lift_eq _ q.num⟩⟩,
        ⟨⟨(q.den : ℤ), ⟨algebraMap ℤ _ (q.den : ℤ), IsLocalization.lift_eq _ (q.den : ℤ)⟩⟩,
          mem_nonZeroDivisors_of_ne_zero fun h ↦
            Nat.cast_ne_zero.mpr q.den_ne_zero (congrArg Subtype.val h)⟩), Rat.mul_den_eq_num q⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa only [Submonoid.coe_one, one_mul] using Subtype.ext h⟩ }
  refine ⟨V, ⟨fun a ↦ ⟨algebraMap ℤ _ a, IsLocalization.lift_eq _ a⟩, hdvr_V, hfrac_V⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl x
  have hf12 := congrArg fLoc hs
  rw [map_mul, hx, IsLocalization.lift_eq, IsLocalization.lift_eq] at hf12
  have hs_even : (2 : ℤ) ∣ s.val := by
    have h20 : (2 : ℚ) ≠ 0 := by decide
    have hq : (s.val : ℚ) = 2 * (a : ℚ) := by
      change (2 : ℚ)⁻¹ * (s.val : ℚ) = (a : ℚ) at hf12
      calc (s.val : ℚ) = 2 * ((2 : ℚ)⁻¹ * (s.val : ℚ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h20, one_mul]
        _ = 2 * (a : ℚ) := by rw [hf12]
    exact ⟨a, by exact_mod_cast hq⟩
  exact s.prop (Ideal.mem_span_singleton.mpr hs_even)

/-- **Valuation-ring sharpness over $\mathbb{Q} / \mathbb{Z}$**: the $2$-adic valuation subring
$V_{(2)} = \{q \in \mathbb{Q} \mid \mathrm{Odd}(q.\mathrm{den})\}$ is a $\mathbb{Z}$-discrete
valuation subring with fraction field $\mathbb{Q}$ at which the unit $2 \in \mathbb{Q}^\times$
ramifies, proving `unramifiedGmCohomology ℤ ℚ 0 ≠ ⊤`. -/
theorem unramifiedGmCohomology_int_rat_ne_top : unramifiedGmCohomology ℤ ℚ 0 ≠ ⊤ := by
  obtain ⟨V, hV, hnot⟩ := exists_valuationSubringOver_int_rat_two_ramified
  exact unramifiedGmCohomology_zero_ne_top_of_ramified hV (Units.mk0 2 (by decide)) hnot

end AlgebraicGeometry

end
