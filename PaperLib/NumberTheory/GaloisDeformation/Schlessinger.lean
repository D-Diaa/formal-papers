module

public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

/-!
# Schlessinger Conditions and Dual-Number Morphisms in the Artinian Category

This module develops the categorical dual-number calculus and Schlessinger's fiber-product axioms
(*Functors of Artin Rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222) on the Artinian local
coefficient category `TauCeti.Deformation.ArtinLocalAlg`:

1. **Canonical dual-number morphisms (`TauCeti.Deformation.ArtinLocalAlg`)**: elementwise
   augmentation, maximal-ideal membership (`mem_maximalIdeal_dualNumbers_iff`,
   `mem_maximalIdeal_pullback_iff`), and morphism evaluation lemmas, the scalar inclusion
   `fromResidueDualNumbers` ($\iota_0 : k \to k[\varepsilon]$), scalar endomorphisms
   `scaleDualNumbers` ($\sigma_c : k[\varepsilon] \to k[\varepsilon]$), the general surjective
   pullback lift `pullbackLift`, the dual-number fiber product `dualNumbersPullback`
   ($k[\varepsilon] \times_k k[\varepsilon]$) with explicit $\Lambda$-algebra isomorphism
   `dualNumbersPullbackAlgEquiv` onto `TrivSqZeroExt k (k × k)`, universal lift
   `dualNumbersPullbackLift`, addition morphism `addDualNumbers`, and all categorical vector-space
   identities (right and left unit, inverse, commutativity, left and right scalar distributivity,
   and associativity on the triple fiber product `dualNumbersTriplePullback`).
2. **Schlessinger's conditions and tangent space (`TauCeti.Deformation`)**: the set-theoretic fiber
   product `FiberProductSet`, the canonical comparison map `pullbackComparison` ($\Phi_{F, f, g}$),
   its naturality under natural transformations, the `Prop`-valued mixin classes
   `IsPredeformationFunctor` ($(H_0)$), `SatisfiesH1` ($(H_1)$), `SatisfiesH2` ($(H_2)$),
   `SatisfiesH4` ($(H_4)$), `HasSurjectivePullbackLifting`, and `PreservesSurjectivePullbacks`,
   together with hierarchy implications, non-vacuity witnesses (`maximalIdealFunctor`,
   `Functor.const _ (ULift Bool)`, and `zeroProductIdealFunctor`), and the tangent space wrapper
   `TangentSpace` with scalar multiplication (`TangentSpace.instSMul`) and negation
   (`TangentSpace.instNeg`).

## Main declarations

- `TauCeti.Deformation.ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff`,
  `TauCeti.Deformation.ArtinLocalAlg.mem_maximalIdeal_pullback_iff`,
  `TauCeti.Deformation.ArtinLocalAlg.fromResidueDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.scaleDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.pullbackLift`,
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersPullback`,
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersPullbackLift`,
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersPullbackAlgEquiv`,
  `TauCeti.Deformation.ArtinLocalAlg.addDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersTriplePullback`
- `TauCeti.Deformation.FiberProductSet`, `TauCeti.Deformation.pullbackComparison`,
  `TauCeti.Deformation.IsPredeformationFunctor`, `TauCeti.Deformation.residuePoint`,
  `TauCeti.Deformation.SatisfiesH1`, `TauCeti.Deformation.SatisfiesH2`,
  `TauCeti.Deformation.SatisfiesH4`, `TauCeti.Deformation.HasSurjectivePullbackLifting`,
  `TauCeti.Deformation.PreservesSurjectivePullbacks`, `TauCeti.Deformation.maximalIdealFunctor`,
  `TauCeti.Deformation.not_hasSurjectivePullbackLifting_zeroProductIdealFunctor`,
  `TauCeti.Deformation.not_preservesSurjectivePullbacks_zeroProductIdealFunctor`,
  `TauCeti.Deformation.TangentSpace`, `TauCeti.Deformation.TangentSpace.instSMul`,
  `TauCeti.Deformation.TangentSpace.instNeg`
-/

public section

open CategoryTheory Limits IsLocalRing DualNumber TrivSqZeroExt

namespace TauCeti.Deformation.ArtinLocalAlg

/-! ### Canonical dual-number morphisms and categorical vector-space laws -/

section DualNumberMorphisms

universe u v

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Elementwise action of the identity morphism `𝟙 A` in `ArtinLocalAlg Λ k`. -/
@[simp, grind =] theorem id_hom_left_hom_apply {A : ArtinLocalAlg Λ k} (a : A.obj.left) :
    (𝟙 A : A ⟶ A).hom.left.hom a = a := rfl

/-- Elementwise augmentation of `dualNumbers Λ k` as scalar projection `fst`. -/
theorem dualNumbers_augmentation_apply (x : (dualNumbers Λ k).obj.left) :
    (dualNumbers Λ k).augmentation x = (x : k[ε]).fst :=
  DFunLike.congr_fun (augmentation_dualNumbers (Λ := Λ) (k := k)) x

/-- An element of `dualNumbers Λ k` lies in the maximal ideal iff its scalar part vanishes. -/
@[grind =] theorem mem_maximalIdeal_dualNumbers_iff {x : (dualNumbers Λ k).obj.left} :
    x ∈ maximalIdeal (dualNumbers Λ k).obj.left ↔ (x : k[ε]).fst = 0 := by
  rw [← augmentation_eq_zero_iff, dualNumbers_augmentation_apply]

/-- Elementwise evaluation of `toResidue A` via `A.augmentation`. -/
theorem toResidue_hom_left_hom_apply {A : ArtinLocalAlg Λ k} (a : A.obj.left) :
    (toResidue A).hom.left.hom a = A.augmentation a :=
  DFunLike.congr_fun (toResidue_hom_left_hom A) a

/-- Elementwise evaluation of `toResidue (dualNumbers Λ k)` as `fst`. -/
theorem toResidue_dualNumbers_apply (x : (dualNumbers Λ k).obj.left) :
    (toResidue (dualNumbers Λ k)).hom.left.hom x = (x : k[ε]).fst :=
  (toResidue_hom_left_hom_apply x).trans (dualNumbers_augmentation_apply x)

private theorem fst_inl_add_inr (a b : k) : ((inl a + inr b : k[ε]).fst) = a :=
  add_zero a

private theorem snd_inl_add_inr (a b : k) : ((inl a + inr b : k[ε]).snd) = b :=
  zero_add b

variable (Λ k) in
/-- The scalar inclusion $\iota_0 : k \longrightarrow k[\varepsilon]$ ($a \mapsto a + 0\varepsilon$)
as a morphism `residue Λ k ⟶ dualNumbers Λ k` in `ArtinLocalAlg Λ k`. -/
def fromResidueDualNumbers : residue Λ k ⟶ dualNumbers Λ k :=
  homMk' (A := residue Λ k) (B := dualNumbers Λ k) (inlAlgHom Λ k k)
    (AlgHom.ext fun a ↦
      (dualNumbers_augmentation_apply _).trans
        (DFunLike.congr_fun (augmentation_residue (Λ := Λ) (k := k)) a).symm)

/-- Elementwise evaluation of `fromResidueDualNumbers Λ k` as `TrivSqZeroExt.inl`. -/
@[simp, grind =] theorem fromResidueDualNumbers_hom_left_hom_apply (a : (residue Λ k).obj.left) :
    (fromResidueDualNumbers Λ k).hom.left.hom a = (inl a : k[ε]) :=
  DFunLike.congr_fun
    (homMk'_hom_left_hom (A := residue Λ k) (B := dualNumbers Λ k) (inlAlgHom Λ k k) _) a

/-- The scalar inclusion `fromResidueDualNumbers` is a section of `toResidue (dualNumbers Λ k)`. -/
@[reassoc (attr := simp)] theorem fromResidueDualNumbers_comp_toResidue :
    fromResidueDualNumbers Λ k ≫ toResidue (dualNumbers Λ k) = 𝟙 (residue Λ k) :=
  (eq_toResidue _).trans (eq_toResidue _).symm

variable (Λ) in
/-- Scalar multiplication on the infinitesimal coordinate $\sigma_c : k[\varepsilon] \longrightarrow
k[\varepsilon]$ ($a + b\varepsilon \mapsto a + (cb)\varepsilon$) as a morphism in
`ArtinLocalAlg Λ k`. -/
def scaleDualNumbers (c : k) : dualNumbers Λ k ⟶ dualNumbers Λ k :=
  homMk' (A := dualNumbers Λ k) (B := dualNumbers Λ k)
    ((TrivSqZeroExt.map (LinearMap.lsmul k k c)).restrictScalars Λ)
    (AlgHom.ext fun x ↦
      (dualNumbers_augmentation_apply _).trans
        ((fst_map (LinearMap.lsmul k k c) (x : k[ε])).trans
          (dualNumbers_augmentation_apply x).symm))

variable (Λ) in
/-- Characterization of the underlying $\Lambda$-algebra map of `scaleDualNumbers`. -/
theorem scaleDualNumbers_def (c : k) :
    ((scaleDualNumbers Λ c).hom.left.hom : k[ε] →ₐ[Λ] k[ε]) =
      (TrivSqZeroExt.map (LinearMap.lsmul k k c)).restrictScalars Λ :=
  homMk'_hom_left_hom (A := dualNumbers Λ k) (B := dualNumbers Λ k) _ _

variable (Λ) in
/-- Elementwise evaluation of `scaleDualNumbers Λ c` via `TrivSqZeroExt.map`. -/
@[simp, grind =]
theorem scaleDualNumbers_hom_left_hom_apply (c : k) (x : (dualNumbers Λ k).obj.left) :
    ((scaleDualNumbers Λ c).hom.left.hom x : k[ε]) =
      TrivSqZeroExt.map (LinearMap.lsmul k k c) (x : k[ε]) :=
  DFunLike.congr_fun (scaleDualNumbers_def Λ c) x

/-- Expansion of `scaleDualNumbers` into `inl` and `inr` components. -/
theorem scaleDualNumbers_apply_inl_add_inr (c : k) (x : (dualNumbers Λ k).obj.left) :
    (scaleDualNumbers Λ c).hom.left.hom x =
      (inl (x : k[ε]).fst + inr (c * (x : k[ε]).snd) : k[ε]) := by
  refine (scaleDualNumbers_hom_left_hom_apply Λ c x).trans ?_
  apply TrivSqZeroExt.ext
  · exact (fst_map (LinearMap.lsmul k k c) (x : k[ε])).trans (by simp)
  · exact (snd_map (LinearMap.lsmul k k c) (x : k[ε])).trans (by simp)

/-- Scaling dual numbers by $1 \in k$ is the identity morphism. -/
@[simp] theorem scaleDualNumbers_one :
    scaleDualNumbers Λ (1 : k) = 𝟙 (dualNumbers Λ k) := by
  ext x
  rw [scaleDualNumbers_apply_inl_add_inr, id_hom_left_hom_apply, one_mul]
  exact inl_fst_add_inr_snd_eq (x : k[ε])

/-- Multiplicativity of `scaleDualNumbers`: $\sigma_{c_1 c_2} = \sigma_{c_1} \circ \sigma_{c_2}$
(written `scaleDualNumbers Λ c₂ ≫ scaleDualNumbers Λ c₁` in categorical composition order). -/
theorem scaleDualNumbers_mul (c₁ c₂ : k) :
    scaleDualNumbers Λ (c₁ * c₂) =
      scaleDualNumbers Λ c₂ ≫ scaleDualNumbers Λ c₁ := by
  ext x
  rw [scaleDualNumbers_apply_inl_add_inr, comp_hom_left_hom_apply,
    scaleDualNumbers_apply_inl_add_inr, scaleDualNumbers_apply_inl_add_inr]
  apply TrivSqZeroExt.ext <;> simp [mul_assoc]

/-- Scaling dual numbers by $0 \in k$ factors through `residue Λ k`. -/
theorem scaleDualNumbers_zero :
    scaleDualNumbers Λ (0 : k) =
      toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k := by
  ext x
  rw [scaleDualNumbers_apply_inl_add_inr, comp_hom_left_hom_apply,
    fromResidueDualNumbers_hom_left_hom_apply, toResidue_dualNumbers_apply, zero_mul, inr_zero,
    add_zero]

/-- Scaling the scalar inclusion `fromResidueDualNumbers` by any $c \in k$ leaves it unchanged. -/
@[reassoc (attr := simp)] theorem fromResidueDualNumbers_comp_scaleDualNumbers (c : k) :
    fromResidueDualNumbers Λ k ≫ scaleDualNumbers Λ c = fromResidueDualNumbers Λ k := by
  ext a
  let b : k := a
  rw [comp_hom_left_hom_apply, scaleDualNumbers_apply_inl_add_inr,
    fromResidueDualNumbers_hom_left_hom_apply]
  change (inl (inl b : k[ε]).fst + inr (c * (inl b : k[ε]).snd) : k[ε]) = (inl b : k[ε])
  rw [fst_inl, snd_inl, mul_zero, inr_zero, add_zero]

/-- Explicit pullback lift $\langle u, v \rangle : W \longrightarrow A' \times_A A''$ in
`ArtinLocalAlg Λ k` when $g : A'' \twoheadrightarrow A$ is surjective. -/
@[expose] def pullbackLift {W A' A'' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} {g : A'' ⟶ A}
    (hg : Function.Surjective g.hom.left.hom) (u : W ⟶ A') (v : W ⟶ A'')
    (huv : u ≫ f = v ≫ g) : W ⟶ pullback f g hg :=
  let ψ : W.obj.left →ₐ[Λ] (pullback f g hg).obj.left :=
    (u.hom.left.hom.prod v.hom.left.hom).codRestrict
      (AlgHom.pullback f.hom.left.hom g.hom.left.hom) fun t ↦
      (comp_hom_left_hom_apply u f t).symm.trans
        ((congrArg (fun (φ : W ⟶ A) ↦ φ.hom.left.hom t) huv).trans
          (comp_hom_left_hom_apply v g t))
  homMk' (A := W) (B := pullback f g hg) ψ
    (AlgHom.ext fun t ↦
      (DFunLike.congr_fun (augmentation_pullback f g hg) (ψ t)).trans
        ((pullbackAugmentation_apply f g (ψ t)).trans (augmentation_hom_apply u t)))

/-- Characterization of `pullbackLift` on underlying coordinates. -/
@[simp, grind =] theorem pullbackLift_hom_left_hom_coe {W A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    (u : W ⟶ A') (v : W ⟶ A'') (huv : u ≫ f = v ≫ g) (t : W.obj.left) :
    ((pullbackLift hg u v huv).hom.left.hom t).1 =
      (u.hom.left.hom t, v.hom.left.hom t) :=
  congrArg Subtype.val
    (DFunLike.congr_fun (homMk'_hom_left_hom (A := W) (B := pullback f g hg) _ _) t)

/-- First projection of `pullbackLift`. -/
@[reassoc (attr := simp)] theorem pullbackLift_fst {W A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    (u : W ⟶ A') (v : W ⟶ A'') (huv : u ≫ f = v ≫ g) :
    pullbackLift hg u v huv ≫ pullbackFst f g hg = u := by
  ext t
  rw [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply]
  exact congrArg Prod.fst (pullbackLift_hom_left_hom_coe hg u v huv t)

/-- Second projection of `pullbackLift`. -/
@[reassoc (attr := simp)] theorem pullbackLift_snd {W A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    (u : W ⟶ A') (v : W ⟶ A'') (huv : u ≫ f = v ≫ g) :
    pullbackLift hg u v huv ≫ pullbackSnd f g hg = v := by
  ext t
  rw [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]
  exact congrArg Prod.snd (pullbackLift_hom_left_hom_coe hg u v huv t)

/-- Morphisms into `pullback f g hg` are uniquely determined by their compositions with
`pullbackFst` and `pullbackSnd`. -/
theorem hom_pullback_ext {W A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    {φ₁ φ₂ : W ⟶ pullback f g hg}
    (hfst : φ₁ ≫ pullbackFst f g hg = φ₂ ≫ pullbackFst f g hg)
    (hsnd : φ₁ ≫ pullbackSnd f g hg = φ₂ ≫ pullbackSnd f g hg) :
    φ₁ = φ₂ :=
  (isPullback f g hg).hom_ext hfst hsnd

/-- Elementwise equality of `f` on the first coordinate and `g` on the second coordinate for any
element of `(pullback f g hg).obj.left`. -/
theorem pullback_map_fst_eq_map_snd {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (x : (pullback f g hg).obj.left) :
    f.hom.left.hom x.1.1 = g.hom.left.hom x.1.2 :=
  x.2

/-- Elementwise augmentation of `pullback f g hg` via the first coordinate. -/
theorem augmentation_pullback_apply {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (x : (pullback f g hg).obj.left) :
    (pullback f g hg).augmentation x = A'.augmentation x.1.1 :=
  (DFunLike.congr_fun (augmentation_pullback f g hg) x).trans (pullbackAugmentation_apply f g x)

/-- An element of a pullback `pullback f g hg` lies in the maximal ideal iff its first component
does. -/
@[grind =] theorem mem_maximalIdeal_pullback_iff {A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    {x : (pullback f g hg).obj.left} :
    x ∈ maximalIdeal (pullback f g hg).obj.left ↔ x.1.1 ∈ maximalIdeal A'.obj.left := by
  rw [← augmentation_eq_zero_iff, ← augmentation_eq_zero_iff, augmentation_pullback_apply]

variable (Λ k) in
/-- The fiber product $D_2 := k[\varepsilon] \times_k k[\varepsilon]$ of the dual-number
augmentation with itself in `ArtinLocalAlg Λ k`. -/
abbrev dualNumbersPullback : ArtinLocalAlg Λ k :=
  pullback (toResidue (dualNumbers Λ k)) (toResidue (dualNumbers Λ k)) (toResidue_surjective _)

variable (Λ k) in
/-- First projection $\mathrm{pr}_1 : k[\varepsilon] \times_k k[\varepsilon] \longrightarrow
k[\varepsilon]$. -/
@[expose] def dualNumbersPullbackFst : dualNumbersPullback Λ k ⟶ dualNumbers Λ k :=
  pullbackFst (toResidue (dualNumbers Λ k)) (toResidue (dualNumbers Λ k)) (toResidue_surjective _)

variable (Λ k) in
/-- Second projection $\mathrm{pr}_2 : k[\varepsilon] \times_k k[\varepsilon] \longrightarrow
k[\varepsilon]$. -/
@[expose] def dualNumbersPullbackSnd : dualNumbersPullback Λ k ⟶ dualNumbers Λ k :=
  pullbackSnd (toResidue (dualNumbers Λ k)) (toResidue (dualNumbers Λ k)) (toResidue_surjective _)

/-- Elementwise evaluation of `dualNumbersPullbackFst Λ k` as the first coordinate. -/
@[simp, grind =]
theorem dualNumbersPullbackFst_hom_left_hom_apply (x : (dualNumbersPullback Λ k).obj.left) :
    (dualNumbersPullbackFst Λ k).hom.left.hom x = x.1.1 :=
  pullbackFst_hom_left_hom_apply _ _ _ x

/-- Elementwise evaluation of `dualNumbersPullbackSnd Λ k` as the second coordinate. -/
@[simp, grind =]
theorem dualNumbersPullbackSnd_hom_left_hom_apply (x : (dualNumbersPullback Λ k).obj.left) :
    (dualNumbersPullbackSnd Λ k).hom.left.hom x = x.1.2 :=
  pullbackSnd_hom_left_hom_apply _ _ _ x

/-- Both components of any element in `dualNumbersPullback Λ k` have the same scalar part in $k$. -/
theorem dualNumbersPullback_fst_eq (x : (dualNumbersPullback Λ k).obj.left) :
    (x.1.1 : k[ε]).fst = (x.1.2 : k[ε]).fst := by
  have h := pullback_map_fst_eq_map_snd (toResidue (dualNumbers Λ k))
    (toResidue (dualNumbers Λ k)) (toResidue_surjective _) x
  exact (toResidue_dualNumbers_apply x.1.1).symm.trans (h.trans (toResidue_dualNumbers_apply x.1.2))

/-- Universal lift $\langle u, v \rangle : X \longrightarrow k[\varepsilon] \times_k k[\varepsilon]$
of any two morphisms $u, v : X \longrightarrow k[\varepsilon]$ in `ArtinLocalAlg Λ k`. -/
@[expose] def dualNumbersPullbackLift {X : ArtinLocalAlg Λ k}
    (u v : X ⟶ dualNumbers Λ k) : X ⟶ dualNumbersPullback Λ k :=
  pullbackLift (toResidue_surjective _) u v ((eq_toResidue _).trans (eq_toResidue _).symm)

/-- Underlying coordinate pair of `dualNumbersPullbackLift u v` evaluated at `t`. -/
@[simp, grind =] theorem dualNumbersPullbackLift_hom_left_hom_coe {X : ArtinLocalAlg Λ k}
    (u v : X ⟶ dualNumbers Λ k) (t : X.obj.left) :
    ((dualNumbersPullbackLift u v).hom.left.hom t).1 =
      (u.hom.left.hom t, v.hom.left.hom t) :=
  pullbackLift_hom_left_hom_coe _ u v _ t

/-- First projection of `dualNumbersPullbackLift`. -/
@[reassoc (attr := simp)]
theorem dualNumbersPullbackLift_fst {X : ArtinLocalAlg Λ k} (u v : X ⟶ dualNumbers Λ k) :
    dualNumbersPullbackLift u v ≫ dualNumbersPullbackFst Λ k = u :=
  pullbackLift_fst _ u v _

/-- Second projection of `dualNumbersPullbackLift`. -/
@[reassoc (attr := simp)]
theorem dualNumbersPullbackLift_snd {X : ArtinLocalAlg Λ k} (u v : X ⟶ dualNumbers Λ k) :
    dualNumbersPullbackLift u v ≫ dualNumbersPullbackSnd Λ k = v :=
  pullbackLift_snd _ u v _

/-- Morphisms into `dualNumbersPullback Λ k` are uniquely determined by their compositions with
`dualNumbersPullbackFst` and `dualNumbersPullbackSnd`. -/
theorem hom_dualNumbersPullback_ext {X : ArtinLocalAlg Λ k}
    {f g : X ⟶ dualNumbersPullback Λ k}
    (hfst : f ≫ dualNumbersPullbackFst Λ k = g ≫ dualNumbersPullbackFst Λ k)
    (hsnd : f ≫ dualNumbersPullbackSnd Λ k = g ≫ dualNumbersPullbackSnd Λ k) :
    f = g :=
  hom_pullback_ext (toResidue_surjective _) hfst hsnd

variable (Λ k) in
/-- Explicit $\Lambda$-algebra isomorphism $(k[\varepsilon] \times_k k[\varepsilon]) \simeq_\Lambda
k \oplus (k \times k)$ sending $(a + b_1\varepsilon, a + b_2\varepsilon)$ to $(a, (b_1, b_2))$. -/
@[expose] def dualNumbersPullbackAlgEquiv :
    (dualNumbersPullback Λ k).obj.left ≃ₐ[Λ] TrivSqZeroExt k (k × k) where
  toFun x := ((x.1.1 : k[ε]).fst, ((x.1.1 : k[ε]).snd, (x.1.2 : k[ε]).snd))
  invFun y := ⟨((inl y.fst + inr y.snd.1 : k[ε]), (inl y.fst + inr y.snd.2 : k[ε])), by
    have h1 := toResidue_dualNumbers_apply (Λ := Λ) (k := k) (inl y.fst + inr y.snd.1 : k[ε])
    have h2 := toResidue_dualNumbers_apply (Λ := Λ) (k := k) (inl y.fst + inr y.snd.2 : k[ε])
    exact h1.trans ((fst_inl_add_inr y.fst y.snd.1).trans
      ((fst_inl_add_inr y.fst y.snd.2).symm.trans h2.symm))⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact inl_fst_add_inr_snd_eq (x.1.1 : k[ε])
    · refine (congrArg (fun a : k ↦ (inl a + inr (x.1.2 : k[ε]).snd : k[ε]))
        (dualNumbersPullback_fst_eq x)).trans ?_
      exact inl_fst_add_inr_snd_eq (x.1.2 : k[ε])
  right_inv y := TrivSqZeroExt.ext (by simp) (by ext <;> simp)
  map_mul' x y := by
    have hx := (dualNumbersPullback_fst_eq x).symm
    have hy := (dualNumbersPullback_fst_eq y).symm
    let u₁ : k[ε] := x.1.1
    let u₂ : k[ε] := x.1.2
    let v₁ : k[ε] := y.1.1
    let v₂ : k[ε] := y.1.2
    have hmul1 : ((x * y).1.1 : k[ε]) = u₁ * v₁ := rfl
    have hmul2 : ((x * y).1.2 : k[ε]) = u₂ * v₂ := rfl
    apply TrivSqZeroExt.ext
    · change ((x * y).1.1 : k[ε]).fst = u₁.fst * v₁.fst
      rw [hmul1]
      rfl
    · ext
      · change ((x * y).1.1 : k[ε]).snd = u₁.fst * v₁.snd + u₁.snd * v₁.fst
        rw [hmul1, DualNumber.snd_mul]
      · change ((x * y).1.2 : k[ε]).snd = u₁.fst * v₂.snd + u₂.snd * v₁.fst
        rw [hmul2, DualNumber.snd_mul, hx, hy]
  map_add' _ _ := TrivSqZeroExt.ext rfl (Prod.ext rfl rfl)
  commutes' _ := TrivSqZeroExt.ext rfl (Prod.ext rfl rfl)

/-- Characterization of `dualNumbersPullbackAlgEquiv` on elements. -/
@[simp, grind =]
theorem dualNumbersPullbackAlgEquiv_apply (x : (dualNumbersPullback Λ k).obj.left) :
    dualNumbersPullbackAlgEquiv Λ k x =
      ((x.1.1 : k[ε]).fst, ((x.1.1 : k[ε]).snd, (x.1.2 : k[ε]).snd)) := rfl

/-- Underlying pair of dual numbers for `(dualNumbersPullbackAlgEquiv Λ k).symm y`. -/
@[simp, grind =] theorem dualNumbersPullbackAlgEquiv_symm_apply_coe (y : TrivSqZeroExt k (k × k)) :
    ((dualNumbersPullbackAlgEquiv Λ k).symm y).1 =
      ((inl y.fst + inr y.snd.1 : k[ε]), (inl y.fst + inr y.snd.2 : k[ε])) := rfl

variable (Λ k) in
/-- Addition morphism $\alpha : k[\varepsilon] \times_k k[\varepsilon] \longrightarrow
k[\varepsilon]$ sending $(a + b_1\varepsilon, a + b_2\varepsilon)$ to $a + (b_1 + b_2)\varepsilon$
in `ArtinLocalAlg Λ k`. -/
def addDualNumbers : dualNumbersPullback Λ k ⟶ dualNumbers Λ k :=
  homMk' (A := dualNumbersPullback Λ k) (B := dualNumbers Λ k)
    (((TrivSqZeroExt.map (LinearMap.fst k k k + LinearMap.snd k k k)).restrictScalars Λ).comp
      (dualNumbersPullbackAlgEquiv Λ k).toAlgHom)
    (AlgHom.ext fun x ↦ by
      let φ : (dualNumbersPullback Λ k).obj.left →ₐ[Λ] (dualNumbers Λ k).obj.left :=
        ((TrivSqZeroExt.map (LinearMap.fst k k k + LinearMap.snd k k k)).restrictScalars Λ).comp
          (dualNumbersPullbackAlgEquiv Λ k).toAlgHom
      have h1 := dualNumbers_augmentation_apply (φ x)
      have h2 := fst_map (LinearMap.fst k k k + LinearMap.snd k k k)
        ((dualNumbersPullbackAlgEquiv Λ k) x)
      have h3 : (dualNumbersPullback Λ k).augmentation x = (x.1.1 : k[ε]).fst :=
        (augmentation_pullback_apply (toResidue (dualNumbers Λ k)) (toResidue (dualNumbers Λ k))
          (toResidue_surjective _) x).trans (dualNumbers_augmentation_apply x.1.1)
      exact h1.trans (h2.trans h3.symm))

variable (Λ k) in
/-- Elementwise evaluation of `addDualNumbers Λ k` into `inl` and `inr` components. -/
@[simp, grind =]
theorem addDualNumbers_hom_left_hom_apply (x : (dualNumbersPullback Λ k).obj.left) :
    (addDualNumbers Λ k).hom.left.hom x =
      (inl (x.1.1 : k[ε]).fst + inr ((x.1.1 : k[ε]).snd + (x.1.2 : k[ε]).snd) : k[ε]) := by
  refine (DFunLike.congr_fun
    (homMk'_hom_left_hom (A := dualNumbersPullback Λ k) (B := dualNumbers Λ k) _ _) x).trans ?_
  apply TrivSqZeroExt.ext
  · exact (fst_map (LinearMap.fst k k k + LinearMap.snd k k k)
      ((dualNumbersPullbackAlgEquiv Λ k) x)).trans (by simp)
  · exact (snd_map (LinearMap.fst k k k + LinearMap.snd k k k)
      ((dualNumbersPullbackAlgEquiv Λ k) x)).trans (by simp)

variable (Λ k) in
/-- Elementwise expansion of `addDualNumbers` in terms of the two coordinates and the scalar
retraction `toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k`. -/
theorem addDualNumbers_def (x : (dualNumbersPullback Λ k).obj.left) :
    (addDualNumbers Λ k).hom.left.hom x =
      x.1.1 + x.1.2 -
        (toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k).hom.left.hom x.1.1 := by
  rw [addDualNumbers_hom_left_hom_apply, comp_hom_left_hom_apply,
    fromResidueDualNumbers_hom_left_hom_apply, toResidue_dualNumbers_apply]
  let u₁ : k[ε] := x.1.1
  let u₂ : k[ε] := x.1.2
  have hx : u₁.fst = u₂.fst := dualNumbersPullback_fst_eq x
  change (inl u₁.fst + inr (u₁.snd + u₂.snd) : k[ε]) = u₁ + u₂ - (inl u₁.fst : k[ε])
  exact TrivSqZeroExt.ext (by simp [hx]) (by simp)

/-- Evaluation of `addDualNumbers` after `dualNumbersPullbackLift`. -/
theorem dualNumbersPullbackLift_add_apply {X : ArtinLocalAlg Λ k}
    (u v : X ⟶ dualNumbers Λ k) (t : X.obj.left) :
    (dualNumbersPullbackLift u v ≫ addDualNumbers Λ k).hom.left.hom t =
      (inl (u.hom.left.hom t : k[ε]).fst +
        inr ((u.hom.left.hom t : k[ε]).snd + (v.hom.left.hom t : k[ε]).snd) : k[ε]) := by
  rw [comp_hom_left_hom_apply, addDualNumbers_hom_left_hom_apply]
  have hcoe := dualNumbersPullbackLift_hom_left_hom_coe u v t
  have h1 : (((dualNumbersPullbackLift u v).hom.left.hom t).1.1 : k[ε]) = u.hom.left.hom t :=
    congrArg Prod.fst hcoe
  have h2 : (((dualNumbersPullbackLift u v).hom.left.hom t).1.2 : k[ε]) = v.hom.left.hom t :=
    congrArg Prod.snd hcoe
  rw [h1, h2]

/-- Right identity law for `addDualNumbers`:
$\alpha \circ \langle \mathrm{id}_D, \iota_0 \circ \pi_D \rangle = \mathrm{id}_D$. -/
@[simp] theorem dualNumbersPullbackLift_id_zero_comp_add :
    dualNumbersPullbackLift (𝟙 (dualNumbers Λ k))
      (toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k) ≫ addDualNumbers Λ k =
      𝟙 (dualNumbers Λ k) := by
  ext x
  rw [dualNumbersPullbackLift_add_apply, id_hom_left_hom_apply, comp_hom_left_hom_apply,
    fromResidueDualNumbers_hom_left_hom_apply, toResidue_dualNumbers_apply, snd_inl, add_zero]
  exact inl_fst_add_inr_snd_eq (x : k[ε])

/-- Left identity law for `addDualNumbers`:
$\alpha \circ \langle \iota_0 \circ \pi_D, \mathrm{id}_D \rangle = \mathrm{id}_D$. -/
@[simp] theorem dualNumbersPullbackLift_zero_id_comp_add :
    dualNumbersPullbackLift (toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k)
      (𝟙 (dualNumbers Λ k)) ≫ addDualNumbers Λ k = 𝟙 (dualNumbers Λ k) := by
  ext x
  rw [dualNumbersPullbackLift_add_apply, id_hom_left_hom_apply, comp_hom_left_hom_apply,
    fromResidueDualNumbers_hom_left_hom_apply, toResidue_dualNumbers_apply, fst_inl, snd_inl,
    zero_add]
  exact inl_fst_add_inr_snd_eq (x : k[ε])

/-- Right inverse law for `addDualNumbers`:
$\alpha \circ \langle \mathrm{id}_D, \sigma_{-1} \rangle = \iota_0 \circ \pi_D$. -/
@[simp] theorem dualNumbersPullbackLift_id_neg_comp_add :
    dualNumbersPullbackLift (𝟙 (dualNumbers Λ k)) (scaleDualNumbers Λ (-1 : k)) ≫
      addDualNumbers Λ k =
      toResidue (dualNumbers Λ k) ≫ fromResidueDualNumbers Λ k := by
  ext x
  rw [dualNumbersPullbackLift_add_apply, id_hom_left_hom_apply, scaleDualNumbers_apply_inl_add_inr,
    snd_inl_add_inr, comp_hom_left_hom_apply, fromResidueDualNumbers_hom_left_hom_apply,
    toResidue_dualNumbers_apply, neg_one_mul, add_neg_cancel, inr_zero, add_zero]

/-- Commutativity of `addDualNumbers`:
$\alpha \circ \langle \mathrm{pr}_2, \mathrm{pr}_1 \rangle = \alpha$. -/
@[simp] theorem dualNumbersPullbackLift_swap_comp_add :
    dualNumbersPullbackLift (dualNumbersPullbackSnd Λ k) (dualNumbersPullbackFst Λ k) ≫
      addDualNumbers Λ k = addDualNumbers Λ k := by
  ext x
  rw [dualNumbersPullbackLift_add_apply, addDualNumbers_hom_left_hom_apply,
    dualNumbersPullbackSnd_hom_left_hom_apply, dualNumbersPullbackFst_hom_left_hom_apply,
    ← dualNumbersPullback_fst_eq x, add_comm ((x.1.2 : k[ε]).snd)]

/-- Left distributivity of `scaleDualNumbers` over `addDualNumbers`:
$\sigma_c \circ \alpha = \alpha \circ \langle \sigma_c \circ \mathrm{pr}_1, \sigma_c \circ
\mathrm{pr}_2 \rangle$. -/
theorem addDualNumbers_comp_scaleDualNumbers (c : k) :
    addDualNumbers Λ k ≫ scaleDualNumbers Λ c =
      dualNumbersPullbackLift
        (dualNumbersPullbackFst Λ k ≫ scaleDualNumbers Λ c)
        (dualNumbersPullbackSnd Λ k ≫ scaleDualNumbers Λ c) ≫ addDualNumbers Λ k := by
  ext x
  rw [comp_hom_left_hom_apply, scaleDualNumbers_apply_inl_add_inr,
    addDualNumbers_hom_left_hom_apply, dualNumbersPullbackLift_add_apply,
    comp_hom_left_hom_apply, comp_hom_left_hom_apply, scaleDualNumbers_apply_inl_add_inr,
    scaleDualNumbers_apply_inl_add_inr, dualNumbersPullbackFst_hom_left_hom_apply,
    dualNumbersPullbackSnd_hom_left_hom_apply, fst_inl_add_inr, snd_inl_add_inr,
    fst_inl_add_inr, snd_inl_add_inr, snd_inl_add_inr, mul_add]

/-- Right distributivity of `scaleDualNumbers` over scalar addition:
$\alpha \circ \langle \sigma_{c_1}, \sigma_{c_2} \rangle = \sigma_{c_1 + c_2}$. -/
theorem dualNumbersPullbackLift_scale_comp_add (c₁ c₂ : k) :
    dualNumbersPullbackLift (scaleDualNumbers Λ c₁) (scaleDualNumbers Λ c₂) ≫
      addDualNumbers Λ k = scaleDualNumbers Λ (c₁ + c₂) := by
  ext x
  rw [dualNumbersPullbackLift_add_apply, scaleDualNumbers_apply_inl_add_inr,
    scaleDualNumbers_apply_inl_add_inr, scaleDualNumbers_apply_inl_add_inr,
    fst_inl_add_inr, snd_inl_add_inr, snd_inl_add_inr, add_mul]

variable (Λ k) in
/-- The triple fiber product $D_3 := (k[\varepsilon] \times_k k[\varepsilon]) \times_k
k[\varepsilon]$ in `ArtinLocalAlg Λ k`. -/
@[expose] def dualNumbersTriplePullback : ArtinLocalAlg Λ k :=
  pullback (toResidue (dualNumbersPullback Λ k)) (toResidue (dualNumbers Λ k))
    (toResidue_surjective _)

variable (Λ k) in
/-- Projection $\mathrm{pr}_{12} : D_3 \longrightarrow D_2$ onto the first two factors. -/
@[expose] def dualNumbersTriplePullbackFst :
    dualNumbersTriplePullback Λ k ⟶ dualNumbersPullback Λ k :=
  pullbackFst (toResidue (dualNumbersPullback Λ k)) (toResidue (dualNumbers Λ k))
    (toResidue_surjective _)

variable (Λ k) in
/-- Projection $\mathrm{pr}_3 : D_3 \longrightarrow D$ onto the third factor. -/
@[expose] def dualNumbersTriplePullbackSnd :
    dualNumbersTriplePullback Λ k ⟶ dualNumbers Λ k :=
  pullbackSnd (toResidue (dualNumbersPullback Λ k)) (toResidue (dualNumbers Λ k))
    (toResidue_surjective _)

/-- Elementwise evaluation of `dualNumbersTriplePullbackFst Λ k` as the first coordinate. -/
@[simp, grind =] theorem dualNumbersTriplePullbackFst_hom_left_hom_apply
    (z : (dualNumbersTriplePullback Λ k).obj.left) :
    (dualNumbersTriplePullbackFst Λ k).hom.left.hom z = z.1.1 :=
  pullbackFst_hom_left_hom_apply _ _ _ z

/-- Elementwise evaluation of `dualNumbersTriplePullbackSnd Λ k` as the second coordinate. -/
@[simp, grind =] theorem dualNumbersTriplePullbackSnd_hom_left_hom_apply
    (z : (dualNumbersTriplePullback Λ k).obj.left) :
    (dualNumbersTriplePullbackSnd Λ k).hom.left.hom z = z.1.2 :=
  pullbackSnd_hom_left_hom_apply _ _ _ z

/-- Associativity of `addDualNumbers` on `dualNumbersTriplePullback`:
$\alpha \circ \langle \alpha \circ \mathrm{pr}_{12}, p_3 \rangle = \alpha \circ \langle p_1, \alpha
\circ \langle p_2, p_3 \rangle \rangle$. -/
theorem addDualNumbers_assoc :
    dualNumbersPullbackLift
      (dualNumbersTriplePullbackFst Λ k ≫ addDualNumbers Λ k)
      (dualNumbersTriplePullbackSnd Λ k) ≫ addDualNumbers Λ k =
    dualNumbersPullbackLift
      (dualNumbersTriplePullbackFst Λ k ≫ dualNumbersPullbackFst Λ k)
      (dualNumbersPullbackLift
        (dualNumbersTriplePullbackFst Λ k ≫ dualNumbersPullbackSnd Λ k)
        (dualNumbersTriplePullbackSnd Λ k) ≫ addDualNumbers Λ k) ≫ addDualNumbers Λ k := by
  ext z
  rw [dualNumbersPullbackLift_add_apply, dualNumbersPullbackLift_add_apply,
    comp_hom_left_hom_apply, addDualNumbers_hom_left_hom_apply,
    dualNumbersTriplePullbackFst_hom_left_hom_apply,
    dualNumbersTriplePullbackSnd_hom_left_hom_apply,
    comp_hom_left_hom_apply, dualNumbersPullbackFst_hom_left_hom_apply,
    dualNumbersTriplePullbackFst_hom_left_hom_apply,
    dualNumbersPullbackLift_add_apply, comp_hom_left_hom_apply,
    dualNumbersPullbackSnd_hom_left_hom_apply,
    dualNumbersTriplePullbackFst_hom_left_hom_apply,
    dualNumbersTriplePullbackSnd_hom_left_hom_apply,
    fst_inl_add_inr, snd_inl_add_inr, snd_inl_add_inr, add_assoc]

end DualNumberMorphisms

end TauCeti.Deformation.ArtinLocalAlg

namespace TauCeti.Deformation

/-! ### Schlessinger's conditions on covariant functors -/

section SchlessingerConditions

universe u v w

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Set-theoretic fiber product $F(A') \times_{F(A)} F(A'')$ of $F(f)$ and $F(g)$ for a covariant
functor $F : \mathcal{C}_\Lambda \longrightarrow \mathsf{Set}$. -/
@[expose] def FiberProductSet (F : ArtinLocalAlg Λ k ⥤ Type w) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) : Type w :=
  { p : F.obj A' × F.obj A'' // F.map f p.1 = F.map g p.2 }

/-- Two elements of `FiberProductSet F f g` are equal if both coordinates agree. -/
@[ext] theorem FiberProductSet.ext {F : ArtinLocalAlg Λ k ⥤ Type w} {A' A'' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} {g : A'' ⟶ A} {p q : FiberProductSet F f g}
    (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

/-- Schlessinger's canonical fiber-product comparison map
$\Phi_{F, f, g} : F(A' \times_A A'') \longrightarrow F(A') \times_{F(A)} F(A'')$. -/
@[expose] def pullbackComparison (F : ArtinLocalAlg Λ k ⥤ Type w) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (w : F.obj (ArtinLocalAlg.pullback f g hg)) : FiberProductSet F f g :=
  ⟨(F.map (ArtinLocalAlg.pullbackFst f g hg) w, F.map (ArtinLocalAlg.pullbackSnd f g hg) w), by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ArtinLocalAlg.pullback_condition]⟩

/-- First coordinate of `pullbackComparison F f g hg w`. -/
@[simp, grind =]
theorem pullbackComparison_fst (F : ArtinLocalAlg Λ k ⥤ Type w) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (w : F.obj (ArtinLocalAlg.pullback f g hg)) :
    (pullbackComparison F f g hg w).1.1 = F.map (ArtinLocalAlg.pullbackFst f g hg) w := rfl

/-- Second coordinate of `pullbackComparison F f g hg w`. -/
@[simp, grind =]
theorem pullbackComparison_snd (F : ArtinLocalAlg Λ k ⥤ Type w) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (w : F.obj (ArtinLocalAlg.pullback f g hg)) :
    (pullbackComparison F f g hg w).1.2 = F.map (ArtinLocalAlg.pullbackSnd f g hg) w := rfl

/-- Naturality of `pullbackComparison` under a natural transformation $\eta : F \Rightarrow G$. -/
theorem pullbackComparison_naturality {F G : ArtinLocalAlg Λ k ⥤ Type w} (η : F ⟶ G)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) (w : F.obj (ArtinLocalAlg.pullback f g hg)) :
    (pullbackComparison G f g hg (η.app _ w)).1 =
      (η.app A' (pullbackComparison F f g hg w).1.1,
       η.app A'' (pullbackComparison F f g hg w).1.2) := by
  ext <;> simp [NatTrans.naturality_apply]

/-- Schlessinger's Condition $(H_0)$: $F(k)$ has a unique element (`Nonempty`, `Subsingleton`). -/
class IsPredeformationFunctor (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- $F(k)$ is nonempty. -/
  nonempty_residue : Nonempty (F.obj (ArtinLocalAlg.residue Λ k))
  /-- Any two elements of $F(k)$ are equal. -/
  subsingleton_residue : Subsingleton (F.obj (ArtinLocalAlg.residue Λ k))

/-- Explicit characterization of `IsPredeformationFunctor F`. -/
@[simp, grind =] theorem isPredeformationFunctor_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    IsPredeformationFunctor F ↔
      Nonempty (F.obj (ArtinLocalAlg.residue Λ k)) ∧
        Subsingleton (F.obj (ArtinLocalAlg.residue Λ k)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Automatic `Subsingleton` instance on $F(k)$ for a predeformation functor. -/
instance instSubsingletonResidueObj (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] : Subsingleton (F.obj (ArtinLocalAlg.residue Λ k)) :=
  IsPredeformationFunctor.subsingleton_residue

/-- The unique element $*_F \in F(k)$ of a predeformation functor. -/
noncomputable def residuePoint (F : ArtinLocalAlg Λ k ⥤ Type w) [IsPredeformationFunctor F] :
    F.obj (ArtinLocalAlg.residue Λ k) :=
  (IsPredeformationFunctor.nonempty_residue (F := F)).some

/-- Every element of $F(k)$ equals `residuePoint F` when `[IsPredeformationFunctor F]`. -/
theorem eq_residuePoint {F : ArtinLocalAlg Λ k ⥤ Type w} [IsPredeformationFunctor F]
    (x : F.obj (ArtinLocalAlg.residue Λ k)) : x = residuePoint F :=
  Subsingleton.elim x (residuePoint F)

/-- Schlessinger's Condition $(H_1)$: $\Phi_{F, f, g}$ is surjective whenever $g$ is a small
extension in `ArtinLocalAlg Λ k`. -/
class SatisfiesH1 (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Surjectivity of `pullbackComparison` along small extensions. -/
  surjective_pullbackComparison :
    ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : ArtinLocalAlg.IsSmallExtension g),
      Function.Surjective (pullbackComparison F f g hg.surjective)

/-- Explicit characterization of `SatisfiesH1 F`. -/
@[simp, grind =] theorem satisfiesH1_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    SatisfiesH1 F ↔
      ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
        (hg : ArtinLocalAlg.IsSmallExtension g),
        Function.Surjective (pullbackComparison F f g hg.surjective) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Schlessinger's Condition $(H_2)$: $\Phi_{F, \pi_{A'}, \pi_{k[\varepsilon]}}$ is bijective for
every $A' \in \mathcal{C}_\Lambda$. -/
class SatisfiesH2 (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Bijectivity of `pullbackComparison` for $A' \times_k k[\varepsilon]$. -/
  bijective_dualNumbers :
    ∀ (A' : ArtinLocalAlg Λ k),
      Function.Bijective
        (pullbackComparison F (ArtinLocalAlg.toResidue A')
          (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
          (ArtinLocalAlg.toResidue_surjective _))

/-- Explicit characterization of `SatisfiesH2 F`. -/
@[simp, grind =] theorem satisfiesH2_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    SatisfiesH2 F ↔
      ∀ (A' : ArtinLocalAlg Λ k),
        Function.Bijective
          (pullbackComparison F (ArtinLocalAlg.toResidue A')
            (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
            (ArtinLocalAlg.toResidue_surjective _)) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Schlessinger's Condition $(H_4)$: $\Phi_{F, f, f}$ is bijective for every small extension
$f : A' \twoheadrightarrow A$ in `ArtinLocalAlg Λ k`. -/
class SatisfiesH4 (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Bijectivity of `pullbackComparison` on self-fiber products of small extensions. -/
  bijective_self_smallExtension :
    ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : ArtinLocalAlg.IsSmallExtension f),
      Function.Bijective (pullbackComparison F f f hf.surjective)

/-- Explicit characterization of `SatisfiesH4 F`. -/
@[simp, grind =] theorem satisfiesH4_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    SatisfiesH4 F ↔
      ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : ArtinLocalAlg.IsSmallExtension f),
        Function.Bijective (pullbackComparison F f f hf.surjective) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Surjective pullback lifting property: $\Phi_{F, f, g}$ is surjective for every morphism $f$ and
every surjective morphism $g$ in `ArtinLocalAlg Λ k`. -/
class HasSurjectivePullbackLifting (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Surjectivity of `pullbackComparison` along all surjective morphisms. -/
  surjective_pullbackComparison :
    ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : Function.Surjective g.hom.left.hom),
      Function.Surjective (pullbackComparison F f g hg)

/-- Explicit characterization of `HasSurjectivePullbackLifting F`. -/
@[simp, grind =] theorem hasSurjectivePullbackLifting_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    HasSurjectivePullbackLifting F ↔
      ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
        (hg : Function.Surjective g.hom.left.hom),
        Function.Surjective (pullbackComparison F f g hg) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every functor with `HasSurjectivePullbackLifting` satisfies $(H_1)$. -/
instance instSatisfiesH1OfHasSurjectivePullbackLifting (F : ArtinLocalAlg Λ k ⥤ Type w)
    [HasSurjectivePullbackLifting F] : SatisfiesH1 F where
  surjective_pullbackComparison f g hg :=
    HasSurjectivePullbackLifting.surjective_pullbackComparison f g hg.surjective

/-- Strong surjective pullback property: $\Phi_{F, f, g}$ is bijective for every morphism $f$ and
every surjective morphism $g$ in `ArtinLocalAlg Λ k`. -/
class PreservesSurjectivePullbacks (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop where
  /-- Bijectivity of `pullbackComparison` along all surjective morphisms. -/
  bijective_pullbackComparison :
    ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : Function.Surjective g.hom.left.hom),
      Function.Bijective (pullbackComparison F f g hg)

/-- Explicit characterization of `PreservesSurjectivePullbacks F`. -/
@[simp, grind =] theorem preservesSurjectivePullbacks_iff (F : ArtinLocalAlg Λ k ⥤ Type w) :
    PreservesSurjectivePullbacks F ↔
      ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
        (hg : Function.Surjective g.hom.left.hom),
        Function.Bijective (pullbackComparison F f g hg) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- `PreservesSurjectivePullbacks` implies `HasSurjectivePullbackLifting`. -/
instance instHasSurjectivePullbackLiftingOfPreserves (F : ArtinLocalAlg Λ k ⥤ Type w)
    [PreservesSurjectivePullbacks F] : HasSurjectivePullbackLifting F where
  surjective_pullbackComparison f g hg :=
    (PreservesSurjectivePullbacks.bijective_pullbackComparison f g hg).2

/-- `PreservesSurjectivePullbacks` implies $(H_2)$. -/
instance instSatisfiesH2OfPreserves (F : ArtinLocalAlg Λ k ⥤ Type w)
    [PreservesSurjectivePullbacks F] : SatisfiesH2 F where
  bijective_dualNumbers A' :=
    PreservesSurjectivePullbacks.bijective_pullbackComparison
      (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _)

/-- `PreservesSurjectivePullbacks` implies $(H_4)$. -/
instance instSatisfiesH4OfPreserves (F : ArtinLocalAlg Λ k ⥤ Type w)
    [PreservesSurjectivePullbacks F] : SatisfiesH4 F where
  bijective_self_smallExtension f hf :=
    PreservesSurjectivePullbacks.bijective_pullbackComparison f f hf.surjective

/-! ### Non-vacuity and separation witnesses for Schlessinger's conditions -/

/-- The covariant functor $A \mapsto \mathfrak{m}_A$ sending an Artinian local augmented
$\Lambda$-algebra to its maximal ideal and a morphism $f : A \to B$ to the restriction of $f$. -/
@[expose] def maximalIdealFunctor : ArtinLocalAlg Λ k ⥤ Type v where
  obj A := IsLocalRing.maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun x ↦ ⟨f.hom.left.hom x.1, by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, ArtinLocalAlg.augmentation_hom_apply]
    exact ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2⟩

/-- Underlying element of `maximalIdealFunctor.map f x`. -/
@[simp, grind =] theorem maximalIdealFunctor_map_coe {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (x : IsLocalRing.maximalIdeal A.obj.left) :
    ((maximalIdealFunctor.map f x : IsLocalRing.maximalIdeal B.obj.left).1) =
      f.hom.left.hom x.1 := rfl

/-- Positive witness: `maximalIdealFunctor` satisfies $(H_0)$ since $\mathfrak{m}_k = 0$. -/
instance instIsPredeformationFunctorMaximalIdealFunctor :
    IsPredeformationFunctor (maximalIdealFunctor (Λ := Λ) (k := k)) where
  nonempty_residue := ⟨(0 : IsLocalRing.maximalIdeal (ArtinLocalAlg.residue Λ k).obj.left)⟩
  subsingleton_residue := ⟨fun (x y : IsLocalRing.maximalIdeal _) ↦ Subtype.ext <|
    ((DFunLike.congr_fun (ArtinLocalAlg.augmentation_residue (Λ := Λ) (k := k)) x.1).symm.trans
      (ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2)).trans
      ((DFunLike.congr_fun (ArtinLocalAlg.augmentation_residue (Λ := Λ) (k := k)) y.1).symm.trans
        (ArtinLocalAlg.augmentation_eq_zero_iff.mpr y.2)).symm⟩

/-- Positive witness: `maximalIdealFunctor` satisfies `PreservesSurjectivePullbacks` (and hence
$(H_1)$, $(H_2)$, and $(H_4)$), with nontrivial value $\mathfrak{m}_{k[\varepsilon]} = k\varepsilon$
at `dualNumbers Λ k`. -/
instance instPreservesSurjectivePullbacksMaximalIdealFunctor :
    PreservesSurjectivePullbacks (maximalIdealFunctor (Λ := Λ) (k := k)) where
  bijective_pullbackComparison {A' A'' _} f g hg := by
    refine ⟨fun (w₁ w₂ : IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left) h ↦ ?_,
      fun ⟨⟨(u' : IsLocalRing.maximalIdeal _), (u'' : IsLocalRing.maximalIdeal _)⟩, huv⟩ ↦ ?_⟩
    · have h1 := congrArg (fun p : FiberProductSet maximalIdealFunctor f g ↦
        ((p.1.1 : IsLocalRing.maximalIdeal A'.obj.left).1 : A'.obj.left)) h
      have h2 := congrArg (fun p : FiberProductSet maximalIdealFunctor f g ↦
        ((p.1.2 : IsLocalRing.maximalIdeal A''.obj.left).1 : A''.obj.left)) h
      change (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom w₁.1 =
        (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom w₂.1 at h1
      change (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom w₁.1 =
        (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom w₂.1 at h2
      rw [ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply] at h1
      rw [ArtinLocalAlg.pullbackSnd_hom_left_hom_apply,
        ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at h2
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    · have hfg : f.hom.left.hom u'.1 = g.hom.left.hom u''.1 := congrArg Subtype.val huv
      let z : (ArtinLocalAlg.pullback f g hg).obj.left := ⟨(u'.1, u''.1), hfg⟩
      have hmem : z ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left :=
        (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hg).mpr u'.2
      refine ⟨(⟨z, hmem⟩ : IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left), ?_⟩
      ext
      · exact Subtype.ext (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg z)
      · exact Subtype.ext (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg z)

/-- Negative witness: `Functor.const _ (ULift Bool)` fails Condition $(H_0)$. -/
theorem not_isPredeformationFunctor_const_bool :
    ¬ IsPredeformationFunctor ((Functor.const (ArtinLocalAlg Λ k)).obj (ULift.{w} Bool)) :=
  fun h ↦ Bool.noConfusion (congrArg ULift.down (@Subsingleton.elim _ h.2 ⟨true⟩ ⟨false⟩))

/-- Predeformation witness functor $A \mapsto \{(x, y) \in \mathfrak{m}_A \times \mathfrak{m}_A
\mid x = 0 \lor y = 0\}$, which satisfies Condition $(H_0)$ yet fails $(H_1)$, $(H_2)$, and
$(H_4)$ on $k[\varepsilon] \times_k k[\varepsilon]$. -/
@[expose] def zeroProductIdealFunctor : ArtinLocalAlg Λ k ⥤ Type v where
  obj A := { p : IsLocalRing.maximalIdeal A.obj.left × IsLocalRing.maximalIdeal A.obj.left //
    p.1.1 = 0 ∨ p.2.1 = 0 }
  map f := TypeCat.ofHom fun p ↦
    ⟨(maximalIdealFunctor.map f p.1.1, maximalIdealFunctor.map f p.1.2),
      p.2.imp (fun h ↦ by rw [maximalIdealFunctor_map_coe, h, map_zero])
        (fun h ↦ by rw [maximalIdealFunctor_map_coe, h, map_zero])⟩

/-- `zeroProductIdealFunctor` satisfies Condition $(H_0)$ since $\mathfrak{m}_k = 0$. -/
instance instIsPredeformationFunctorZeroProductIdealFunctor :
    IsPredeformationFunctor (zeroProductIdealFunctor (Λ := Λ) (k := k)) where
  nonempty_residue := ⟨⟨(0, 0), Or.inl rfl⟩⟩
  subsingleton_residue := ⟨fun p q ↦ Subtype.ext (Prod.ext
    (@Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 p.1.1 q.1.1)
    (@Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 p.1.2 q.1.2))⟩

private theorem not_surjective_pullbackComparison_zeroProductIdealFunctor :
    ¬ Function.Surjective
      (pullbackComparison (zeroProductIdealFunctor (Λ := Λ) (k := k))
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        (ArtinLocalAlg.toResidue_surjective _)) := by
  intro hsurj
  let D := ArtinLocalAlg.dualNumbers Λ k
  let epsD : D.obj.left := (ε : k[ε])
  have hεmem : epsD ∈ IsLocalRing.maximalIdeal D.obj.left :=
    ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k (1 : k))
  let e : IsLocalRing.maximalIdeal D.obj.left := ⟨epsD, hεmem⟩
  let u' : (zeroProductIdealFunctor (Λ := Λ) (k := k)).obj D := ⟨(e, 0), Or.inr rfl⟩
  let u'' : (zeroProductIdealFunctor (Λ := Λ) (k := k)).obj D := ⟨(0, e), Or.inl rfl⟩
  have huv : (zeroProductIdealFunctor (Λ := Λ) (k := k)).map (ArtinLocalAlg.toResidue D) u' =
      (zeroProductIdealFunctor (Λ := Λ) (k := k)).map (ArtinLocalAlg.toResidue D) u'' :=
    Subsingleton.elim _ _
  obtain ⟨⟨⟨w₁, w₂⟩, hw_or⟩, hw⟩ := hsurj ⟨(u', u''), huv⟩
  rcases hw_or with hw1 | hw2
  · have h1 := congrArg (fun (q : FiberProductSet (zeroProductIdealFunctor (Λ := Λ) (k := k))
        (ArtinLocalAlg.toResidue D) (ArtinLocalAlg.toResidue D)) ↦
      ((q.1.1 : { p : IsLocalRing.maximalIdeal D.obj.left × IsLocalRing.maximalIdeal D.obj.left //
        p.1.1 = 0 ∨ p.2.1 = 0 }).1.1.1 : k[ε])) hw
    change ((ArtinLocalAlg.pullbackFst _ _ _).hom.left.hom w₁.1 : k[ε]) = (ε : k[ε]) at h1
    rw [ArtinLocalAlg.pullbackFst_hom_left_hom_apply] at h1
    have hw1' : (w₁.1.1.1 : k[ε]) = 0 := congrArg Prod.fst (congrArg Subtype.val hw1)
    exact DualNumber.eps_ne_zero (h1.symm.trans hw1')
  · have h2 := congrArg (fun (q : FiberProductSet (zeroProductIdealFunctor (Λ := Λ) (k := k))
        (ArtinLocalAlg.toResidue D) (ArtinLocalAlg.toResidue D)) ↦
      ((q.1.2 : { p : IsLocalRing.maximalIdeal D.obj.left × IsLocalRing.maximalIdeal D.obj.left //
        p.1.1 = 0 ∨ p.2.1 = 0 }).1.2.1 : k[ε])) hw
    change ((ArtinLocalAlg.pullbackSnd _ _ _).hom.left.hom w₂.1 : k[ε]) = (ε : k[ε]) at h2
    rw [ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at h2
    have hw2' : (w₂.1.1.2 : k[ε]) = 0 := congrArg Prod.snd (congrArg Subtype.val hw2)
    exact DualNumber.eps_ne_zero (h2.symm.trans hw2')

/-- Negative witness: `zeroProductIdealFunctor` satisfies $(H_0)$ yet fails Condition $(H_1)$. -/
theorem not_satisfiesH1_zeroProductIdealFunctor :
    ¬ SatisfiesH1 (zeroProductIdealFunctor (Λ := Λ) (k := k)) := fun h ↦
  not_surjective_pullbackComparison_zeroProductIdealFunctor
    (h.surjective_pullbackComparison
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      ArtinLocalAlg.isSmallExtension_toResidue_dualNumbers)

/-- Negative witness: `zeroProductIdealFunctor` satisfies $(H_0)$ yet fails Condition $(H_2)$. -/
theorem not_satisfiesH2_zeroProductIdealFunctor :
    ¬ SatisfiesH2 (zeroProductIdealFunctor (Λ := Λ) (k := k)) := fun h ↦
  not_surjective_pullbackComparison_zeroProductIdealFunctor
    (h.bijective_dualNumbers (ArtinLocalAlg.dualNumbers Λ k)).2

/-- Negative witness: `zeroProductIdealFunctor` satisfies $(H_0)$ yet fails Condition $(H_4)$. -/
theorem not_satisfiesH4_zeroProductIdealFunctor :
    ¬ SatisfiesH4 (zeroProductIdealFunctor (Λ := Λ) (k := k)) := fun h ↦
  not_surjective_pullbackComparison_zeroProductIdealFunctor
    (h.bijective_self_smallExtension
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      ArtinLocalAlg.isSmallExtension_toResidue_dualNumbers).2

/-- Negative witness: `zeroProductIdealFunctor` satisfies $(H_0)$ yet fails
`HasSurjectivePullbackLifting`. -/
theorem not_hasSurjectivePullbackLifting_zeroProductIdealFunctor :
    ¬ HasSurjectivePullbackLifting (zeroProductIdealFunctor (Λ := Λ) (k := k)) := fun h ↦
  not_surjective_pullbackComparison_zeroProductIdealFunctor
    (h.surjective_pullbackComparison
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _))

/-- Negative witness: `zeroProductIdealFunctor` satisfies $(H_0)$ yet fails
`PreservesSurjectivePullbacks`. -/
theorem not_preservesSurjectivePullbacks_zeroProductIdealFunctor :
    ¬ PreservesSurjectivePullbacks (zeroProductIdealFunctor (Λ := Λ) (k := k)) := fun h ↦
  not_surjective_pullbackComparison_zeroProductIdealFunctor
    (h.bijective_pullbackComparison
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _)).2

end SchlessingerConditions

section TangentSpaceWrapper

universe u v w

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Schlessinger's tangent space $t_F = F(k[\varepsilon])$ of a functor
$F : \mathcal{C}_\Lambda \to \mathsf{Set}$, wrapped as a dedicated structure to carry its
intrinsic $k$-vector space instances. -/
@[ext]
structure TangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w) : Type w where
  /-- The underlying first-order deformation in `F.obj (ArtinLocalAlg.dualNumbers Λ k)`. -/
  val : F.obj (ArtinLocalAlg.dualNumbers Λ k)

namespace TangentSpace

/-- Scalar multiplication by $k$ on `TangentSpace F` via `ArtinLocalAlg.scaleDualNumbers`. -/
instance instSMul (F : ArtinLocalAlg Λ k ⥤ Type w) :
    SMul k (TangentSpace F) where
  smul c x := ⟨F.map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val⟩

/-- Underlying dual-number value of scalar multiplication `c • x` on `TangentSpace F`. -/
@[simp, grind =]
theorem smul_val {F : ArtinLocalAlg Λ k ⥤ Type w} (c : k) (x : TangentSpace F) :
    (c • x).val = F.map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val := rfl

/-- Negation on `TangentSpace F` given by scaling by $-1 \in k$. -/
instance instNeg (F : ArtinLocalAlg Λ k ⥤ Type w) :
    Neg (TangentSpace F) where
  neg x := (-1 : k) • x

end TangentSpace

end TangentSpaceWrapper

end TauCeti.Deformation
