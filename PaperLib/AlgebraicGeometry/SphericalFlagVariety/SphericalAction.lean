module

public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.OrbitQuotient
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic

import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Borel-Spherical Scheme Actions, Action Restriction, and Torus Action Examples

This module develops infrastructure for restricting internal group-scheme actions along
group-scheme homomorphisms, defines open subgroup orbits (`HasOpenSubgroupOrbit`) and
Borel-spherical actions (`IsBorelSpherical`) of finite-type affine group schemes on schemes over a
field, and establishes the basic orbit structure for canonical actions of the multiplicative group
scheme `𝔾_{m, k}` on `𝔾_{m, k}` and the affine line `𝔸¹_k`.

1. **Restricting Internal Group-Scheme Actions**:
   For a morphism `f : B ⟶ G` of group objects in `Over S` and `[ModObj G.X X]`, `restrictModObj f`
   restricts the action to `B.X`. Its orbit morphisms factor through `f.hom.hom`, its geometric
   orbits lie in those of `G.X` (with equality when `f.hom.hom.left` is surjective), finite
   `B`-orbit quotients descend to `G`, and a finite section-orbit quotient forces finitely many
   geometric orbits. For any trivial action on a scheme with infinitely many global sections, the
   orbit quotient on global sections is infinite (`infinite_orbitQuotient_trivialAction`).
2. **Open Subgroup Orbits and Borel-Spherical Actions**:
   For a finite-type commutative Hopf algebra `H` over a field `k`, a Hopf ideal
   `I : HopfIdeal k H`, and a `Spec H`-scheme `X` over `Spec k`:
   - `HasOpenSubgroupOrbit H I X` asserts that there exists a `k`-rational point `x : Spec k ⟶ X`
     whose geometric `Spec (H ⧸ I)`-orbit is Zariski-open in `X`. Over an arbitrary (possibly
     non-algebraically-closed) field `k`, this explicitly requires the open orbit to contain a
     `k`-rational point.
   - `IsBorelSpherical H I X` enforces both `HopfIdeal.IsBorelOverAlgClosed k H I` (in particular,
     `IsAlgClosed k` and Borel maximality of `Spec (H ⧸ I)` in `Spec H`) and
     `HasOpenSubgroupOrbit H I X`.
   For `I = ⊥`, `hasOpenSubgroupOrbit_bot_iff` and `isBorelSpherical_bot_iff` identify the
   open-orbit condition with the existence of an open `Spec H`-orbit at a `k`-rational point.
3. **Canonical `𝔾_{m, k}` Actions on `𝔾_{m, k}` and `𝔸¹_k`**:
   For `𝔾_{m, k}` (`multiplicativeHopfAlg k`), we prove reductivity over any field and Borel
   maximality of `⊥` over algebraically closed fields, together with:
   - The regular left-translation action of `𝔾_{m, k}` on itself (`1` orbit, open orbit
     `𝔾_{m, k}`, Borel-spherical when `k` is algebraically closed).
   - The scaling action of `𝔾_{m, k}` on `𝔸¹_k = Spec k[X]` (`2` orbits `{0}` and `kˣ`, open
     orbit `D(X)`, Borel-spherical when `k` is algebraically closed).
   - The trivial action of `𝔾_{m, k}` on `𝔸¹_k` (no open orbit, hence neither
     `HasOpenSubgroupOrbit` nor `IsBorelSpherical`, and infinitely many `k`-rational orbits over
     any infinite field `k`).

## Main declarations

All public declarations live in `PaperLib.AlgebraicGeometry.SphericalFlagVariety`:

* Action restriction and trivial actions: `restrictModObj`, `restrictModObj_smul`,
  `restrictModObj_hom_smul`, `orbitMap_restrictModObj`, `orbit_restrictModObj_subset_orbit`,
  `orbit_restrictModObj_eq_orbit_of_surjective`, `finite_orbitQuotient_of_finite_restrictModObj`,
  `finite_range_orbit_of_finite_orbitQuotient`, `infinite_orbitQuotient_trivialAction`.
* Open subgroup orbits and Borel-spherical actions: `HasOpenSubgroupOrbit`,
  `hasOpenSubgroupOrbit_iff`, `hasOpenSubgroupOrbit_bot_iff`, `IsBorelSpherical`,
  `isBorelSpherical_iff`, `IsBorelSpherical.isBorel`, `IsBorelSpherical.hasOpenSubgroupOrbit`,
  `isBorelSpherical_bot_iff`.
* Multiplicative group scheme `𝔾_{m, k}`: `multiplicativeHopfAlg`,
  `reductiveCommHopfAlgProperty_multiplicativeHopfAlg`,
  `isBorelOverAlgClosed_bot_multiplicativeHopfAlg`,
  `hasOpenSubgroupOrbit_multiplicativeGroupSchemeOver_regular`,
  `isBorelSpherical_multiplicativeGroupSchemeOver_regular`,
  `subsingleton_orbitQuotient_multiplicativeGroupSchemeOver_regular`,
  `finite_orbitQuotient_multiplicativeGroupSchemeOver_regular`,
  `card_orbitQuotient_multiplicativeGroupSchemeOver_regular`,
  `orbitQuotientMultiplicativeGroupSchemeOverRegularEquivPUnit`.
* Affine line `𝔸¹_k` scaling and trivial actions: `affineLineOver`,
  `affineLineScalingCoaction`, `affineLineScalingCoaction_X`, `affineLineScalingModObj`,
  `hasOpenSubgroupOrbit_affineLineOver_scaling`, `isBorelSpherical_affineLineOver_scaling`,
  `orbitQuotientAffineLineOverScalingEquivBool`, `finite_orbitQuotient_affineLineOver_scaling`,
  `card_orbitQuotient_affineLineOver_scaling`, `not_hasOpenSubgroupOrbit_affineLineOver_trivial`,
  `not_isBorelSpherical_affineLineOver_trivial`, `infinite_orbitQuotient_affineLineOver_trivial`.

## References

* M. Brion, "Quelques propriétés des espaces homogènes sphériques", *Manuscripta Math.* **55**
  (1986), 191–198, DOI `10.1007/BF01168684`.
* F. Knop, "On the set of orbits for a Borel subgroup", *Comment. Math. Helv.* **70** (1995),
  285–309, DOI `10.1007/BF02566009`.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017,
  DOI `10.1017/9781316711736`.
* D. A. Timashev, *Homogeneous Spaces and Equivariant Embeddings*, Springer, 2011,
  DOI `10.1007/978-3-642-18399-7`.
* È. B. Vinberg, "Complexity of action of reductive groups", *Funct. Anal. Appl.* **20** (1986),
  1–11, DOI `10.1007/BF01077308`.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979,
  DOI `10.1007/978-1-4612-6217-6`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  AlgebraicGeometry Opposite PaperLib.SchemeAction TauCeti TauCeti.SchemeAction
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.SphericalFlagVariety

noncomputable section

universe u

/-! ### 1. Restricting Internal Group-Scheme Actions Along Group Morphisms -/

section RestrictModObj

variable {S : Scheme.{u}} {B G : Grp (Over S)} (f : B ⟶ G) {X : Over S} [ModObj G.X X]

/-- Restrict an internal group-scheme action of `G` on `X` along a group-scheme homomorphism
`f : B ⟶ G`. Kept as a `def` rather than a global `instance` to avoid diamonds. -/
@[expose, instance_reducible]
public def restrictModObj : ModObj B.X X where
  smul := (f.hom.hom ▷ X) ≫ γ[G.X, X]
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, ModObj.one_smul_self]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    calc
      (μ[B.X] ▷ X) ≫ (f.hom.hom ▷ X) ≫ γ[G.X, X]
        = ((μ[B.X] ≫ f.hom.hom) ▷ X) ≫ γ[G.X, X] := by rw [comp_whiskerRight_assoc]
      _ = (((f.hom.hom ▷ B.X) ≫ (G.X ◁ f.hom.hom)) ▷ X) ≫ (μ[G.X] ▷ X) ≫ γ[G.X, X] := by
          rw [IsMonHom.mul_hom, tensorHom_def, comp_whiskerRight_assoc]
      _ = ((f.hom.hom ▷ B.X) ▷ X) ≫ ((G.X ◁ f.hom.hom) ▷ X) ≫ (α_ G.X G.X X).hom ≫
            (G.X ◁ γ[G.X, X]) ≫ γ[G.X, X] := by
          rw [comp_whiskerRight_assoc, ModObj.mul_smul_self]
      _ = (α_ B.X B.X X).hom ≫ (f.hom.hom ▷ (B.X ⊗ X)) ≫
            (G.X ◁ ((f.hom.hom ▷ X) ≫ γ[G.X, X])) ≫ γ[G.X, X] := by
          rw [MonoidalCategory.associator_naturality_middle_assoc,
            MonoidalCategory.associator_naturality_left_assoc,
            MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (α_ B.X B.X X).hom ≫ (B.X ◁ ((f.hom.hom ▷ X) ≫ γ[G.X, X])) ≫
            (f.hom.hom ▷ X) ≫ γ[G.X, X] := by
          rw [← whisker_exchange_assoc]

/-- The restricted action morphism is `(f.hom.hom ▷ X) ≫ γ[G.X, X]`. -/
@[simp]
public theorem restrictModObj_smul :
    (restrictModObj f).smul = (f.hom.hom ▷ X) ≫ γ[G.X, X] := rfl

/-- On `T`-valued points, the restricted action of `b : T ⟶ B.X` agrees with the ambient action of
`b ≫ f.hom.hom : T ⟶ G.X`. -/
@[simp]
public theorem restrictModObj_hom_smul {T : Over S} (b : T ⟶ B.X) (x : T ⟶ X) :
    @HSMul.hSMul (T ⟶ B.X) (T ⟶ X) (T ⟶ X)
        (@instHSMul _ _ (@Hom.mulAction _ _ _ B.X _ X (restrictModObj f) T).toSMul) b x =
      (b ≫ f.hom.hom) • x := by
  let _ : ModObj B.X X := restrictModObj f
  change b • x = (b ≫ f.hom.hom) • x
  rw [Hom.smul_def, Hom.smul_def, restrictModObj_smul, lift_whiskerRight_assoc]

/-- The orbit morphism for the restricted action factors through `f.hom.hom : B.X ⟶ G.X`. -/
@[simp]
public theorem orbitMap_restrictModObj (x : 𝟙_ (Over S) ⟶ X) :
    @orbitMap (Over S) _ _ B.X _ X (restrictModObj f) x = f.hom.hom ≫ orbitMap G.X x := by
  let _ : ModObj B.X X := restrictModObj f
  change orbitMap B.X x = f.hom.hom ≫ orbitMap G.X x
  rw [← Category.id_comp (orbitMap B.X x), comp_orbitMap,
    show 𝟙 B.X • (toUnit B.X ≫ x) = (𝟙 B.X ≫ f.hom.hom) • (toUnit B.X ≫ x) from
      restrictModObj_hom_smul f (𝟙 B.X) (toUnit B.X ≫ x),
    Category.id_comp, comp_orbitMap]

/-- Every geometric orbit under the restricted action is contained in the ambient `G`-orbit. -/
public theorem orbit_restrictModObj_subset_orbit (x : 𝟙_ (Over S) ⟶ X) :
    @orbit S B.X X _ (restrictModObj f) x ⊆ orbit G.X x := by
  let _ : ModObj B.X X := restrictModObj f
  change orbit B.X x ⊆ orbit G.X x
  intro p hp
  rw [mem_orbit] at hp ⊢
  rcases hp with ⟨b, rfl⟩
  refine ⟨f.hom.hom.left b, ?_⟩
  simpa only [Over.comp_left, Scheme.Hom.comp_apply] using
    (congrArg (fun m : B.X ⟶ X ↦ m.left b) (orbitMap_restrictModObj f x)).symm

/-- If the underlying scheme morphism `f.hom.hom.left` is surjective, the restricted geometric orbit
coincides with the ambient `G`-orbit. -/
public theorem orbit_restrictModObj_eq_orbit_of_surjective
    (hf : Function.Surjective f.hom.hom.left) (x : 𝟙_ (Over S) ⟶ X) :
    @orbit S B.X X _ (restrictModObj f) x = orbit G.X x := by
  let _ : ModObj B.X X := restrictModObj f
  change orbit B.X x = orbit G.X x
  have h := congrArg (fun m : B.X ⟶ X ↦ m.left) (orbitMap_restrictModObj f x)
  simpa only [orbit_def, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, hf.range_eq, Set.image_univ] using
      congrArg (fun m : B.X.left ⟶ X.left ↦ Set.range m) h

/-- If the restricted action of `B` on global sections of `X` has finitely many orbits, then so does
the ambient action of `G`. -/
public theorem finite_orbitQuotient_of_finite_restrictModObj
    (hfin : Finite (@MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ B.X) (𝟙_ (Over S) ⟶ X) _
      (@Hom.mulAction _ _ _ B.X _ X (restrictModObj f) (𝟙_ (Over S))))) :
    Finite (MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ G.X) (𝟙_ (Over S) ⟶ X)) := by
  let _ : ModObj B.X X := restrictModObj f
  let q : MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ B.X) (𝟙_ (Over S) ⟶ X) →
      MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ G.X) (𝟙_ (Over S) ⟶ X) :=
    Quotient.lift (fun x ↦ Quotient.mk'' x) fun _ y ⟨b, h⟩ ↦
      h ▸ Quotient.sound' ⟨b ≫ f.hom.hom, (restrictModObj_hom_smul f b y).symm⟩
  refine Finite.of_surjective q fun c ↦ ?_
  induction c using Quotient.inductionOn' with
  | h x => exact ⟨Quotient.mk'' x, rfl⟩

end RestrictModObj

/-- If a group scheme `G` has finitely many orbits on the global sections of `X`, then the set of
geometric orbits `{orbit G x | x : 𝟙_ (Over S) ⟶ X}` is finite. -/
public theorem finite_range_orbit_of_finite_orbitQuotient
    {S : Scheme.{u}} (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]
    (hfin : Finite (MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ G) (𝟙_ (Over S) ⟶ X))) :
    Set.Finite (Set.range (orbit G (X := X))) := by
  let q : MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ G) (𝟙_ (Over S) ⟶ X) → Set X.left :=
    Quotient.lift (fun x ↦ orbit G x) fun _ y ⟨g, h⟩ ↦ h ▸ orbit_smul G g y
  have hrange : Set.range (orbit G (X := X)) = Set.range q := by
    ext s; constructor
    · rintro ⟨x, rfl⟩; exact ⟨Quotient.mk'' x, rfl⟩
    · rintro ⟨c, rfl⟩
      induction c using Quotient.inductionOn' with
      | h x => exact ⟨x, rfl⟩
  rw [hrange]
  exact Set.finite_range q

section TrivialActionGeneral

attribute [local instance] ModObj.trivialAction

/-- Under the trivial action of any group object `G` in `Over S` on an object `X` with infinitely
many global sections `𝟙_ (Over S) ⟶ X`, the orbit quotient on global sections is infinite. -/
public theorem infinite_orbitQuotient_trivialAction {S : Scheme.{u}} (G X : Over S)
    [GrpObj G] [Infinite (𝟙_ (Over S) ⟶ X)] :
    Infinite (MulAction.orbitRel.Quotient (𝟙_ (Over S) ⟶ G) (𝟙_ (Over S) ⟶ X)) := by
  refine Infinite.of_injective (fun x : 𝟙_ (Over S) ⟶ X ↦ Quotient.mk'' x) fun x y hxy ↦ ?_
  rcases Quotient.exact' hxy with ⟨g, hg⟩
  have htriv : g • y = y := by
    rw [Hom.smul_def]
    change lift g y ≫ snd G X = y
    simp
  exact hg.symm.trans htriv

end TrivialActionGeneral

/-! ### 2. Open Subgroup Orbits and Borel-Spherical Schemes -/

section BorelSpherical

variable {k : Type u} [Field k]

/-- A scheme `X` over `Spec k` equipped with an action of the affine group scheme `Spec H`
**has an open subgroup orbit** with respect to a Hopf ideal `I : HopfIdeal k H` if there exists a
`k`-rational point `x : Spec k ⟶ X` whose geometric orbit under the closed subgroup scheme
`Spec (H ⧸ I)` is Zariski-open in `X`. Over an arbitrary (possibly non-algebraically-closed) field
`k`, this explicitly requires the open orbit to contain a `k`-rational point. -/
public def HasOpenSubgroupOrbit (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (X : Over (Spec (.of k))) [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] : Prop :=
  ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
    IsOpen (@orbit (Spec (.of k)) (CommHopfAlgCat.quotientSpec H.obj I).X X _
      (restrictModObj (CommHopfAlgCat.quotientSpecι H.obj I)) x)

/-- Characterization of `HasOpenSubgroupOrbit` as the existence of a `k`-rational point whose
restricted `Spec (H ⧸ I)`-orbit is open in `X`. -/
@[grind =]
public theorem hasOpenSubgroupOrbit_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (I : HopfIdeal k H) (X : Over (Spec (.of k)))
    [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] :
    HasOpenSubgroupOrbit H I X ↔
      ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
        IsOpen (@orbit (Spec (.of k)) (CommHopfAlgCat.quotientSpec H.obj I).X X _
          (restrictModObj (CommHopfAlgCat.quotientSpecι H.obj I)) x) := Iff.rfl

/-- For the zero Hopf ideal `⊥` (representing the full group scheme `Spec H`),
`HasOpenSubgroupOrbit H ⊥ X` holds if and only if `Spec H` has an open geometric orbit at some
`k`-rational point of `X`. -/
public theorem hasOpenSubgroupOrbit_bot_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (X : Over (Spec (.of k))) [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] :
    HasOpenSubgroupOrbit H ⊥ X ↔
      ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
        IsOpen (orbit ((hopfSpec (.of k)).obj (op H.obj)).X x) := by
  have : IsIso (CommHopfAlgCat.mkQuotient H.obj (⊥ : HopfIdeal k H.obj)) := by
    rw [← CommHopfAlgCat.quotientBotIso_inv H.obj]; infer_instance
  have : IsIso (CommHopfAlgCat.quotientSpecι H.obj (⊥ : HopfIdeal k H.obj)) := by
    rw [CommHopfAlgCat.quotientSpecι_def]; infer_instance
  have hsurj : Function.Surjective
      (CommHopfAlgCat.quotientSpecι H.obj (⊥ : HopfIdeal k H.obj)).hom.hom.left :=
    (Scheme.homeoOfIso (asIso
      (CommHopfAlgCat.quotientSpecι H.obj (⊥ : HopfIdeal k H.obj)).hom.hom.left)).surjective
  rw [hasOpenSubgroupOrbit_iff]
  exact exists_congr fun x ↦ by rw [orbit_restrictModObj_eq_orbit_of_surjective _ hsurj x]

/-- Over an algebraically closed field `k`, a scheme `X` over `Spec k` equipped with an action of
the affine group scheme `Spec H` is **Borel-spherical** with respect to a Hopf ideal
`I : HopfIdeal k H` if `I` defines a Borel subgroup scheme `Spec (H ⧸ I)` of `Spec H`
(`HopfIdeal.IsBorelOverAlgClosed k H I`, which enforces `IsAlgClosed k`) and `Spec (H ⧸ I)` has an
open geometric orbit at a `k`-rational point of `X`. -/
public def IsBorelSpherical (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (X : Over (Spec (.of k))) [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] : Prop :=
  HopfIdeal.IsBorelOverAlgClosed k H I ∧ HasOpenSubgroupOrbit H I X

/-- Characterization of `IsBorelSpherical` as Borel maximality of `I` over an algebraically closed
base field together with an open `Spec (H ⧸ I)`-orbit at a `k`-rational point of `X`. -/
@[grind =]
public theorem isBorelSpherical_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (X : Over (Spec (.of k))) [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] :
    IsBorelSpherical H I X ↔
      HopfIdeal.IsBorelOverAlgClosed k H I ∧ HasOpenSubgroupOrbit H I X := Iff.rfl

/-- A Borel-spherical action with respect to `I` certifies that `I` defines a Borel subgroup over an
algebraically closed base field. -/
public theorem IsBorelSpherical.isBorel {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H} {X : Over (Spec (.of k))}
    [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] (h : IsBorelSpherical H I X) :
    HopfIdeal.IsBorelOverAlgClosed k H I := h.1

/-- A Borel-spherical action with respect to `I` has an open `Spec (H ⧸ I)`-orbit at a `k`-rational
point. -/
public theorem IsBorelSpherical.hasOpenSubgroupOrbit {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H} {X : Over (Spec (.of k))}
    [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] (h : IsBorelSpherical H I X) :
    HasOpenSubgroupOrbit H I X := h.2

/-- For the zero Hopf ideal `⊥`, `IsBorelSpherical H ⊥ X` holds if and only if `⊥` defines a Borel
subgroup of `Spec H` over an algebraically closed base field `k` and `Spec H` has an open geometric
orbit at some `k`-rational point of `X`. -/
public theorem isBorelSpherical_bot_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (X : Over (Spec (.of k))) [ModObj ((hopfSpec (.of k)).obj (op H.obj)).X X] :
    IsBorelSpherical H ⊥ X ↔
      HopfIdeal.IsBorelOverAlgClosed k H ⊥ ∧
        ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
          IsOpen (orbit ((hopfSpec (.of k)).obj (op H.obj)).X x) := by
  rw [isBorelSpherical_iff, hasOpenSubgroupOrbit_bot_iff]

end BorelSpherical

/-! ### 3. The Multiplicative Group Scheme `𝔾_{m, k}` and Canonical Actions -/

section MultiplicativeHopfAlg

/-- The finite-type coordinate Hopf algebra `k[ℤ]` of the multiplicative group scheme `𝔾_{m, k}`. -/
@[expose]
public def multiplicativeHopfAlg (k : Type u) [Field k] : FiniteTypeCommHopfAlgCat.{u, u} k :=
  let _ : Group.FG (Multiplicative ℤ) :=
    AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ ℤ))
  FiniteTypeCommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))

private theorem splitTorusCommHopfAlgProperty_multiplicativeHopfAlg (k : Type u) [Field k] :
    splitTorusCommHopfAlgProperty k (multiplicativeHopfAlg k) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  let eAdd : (ULift.{u} (Fin 1) →₀ ℤ) ≃+ ℤ :=
    { toFun := fun f ↦ f (ULift.up 0)
      invFun := fun n ↦ Finsupp.single (ULift.up 0) n
      left_inv := fun f ↦ Finsupp.ext fun ⟨i⟩ ↦ by fin_cases i; simp
      right_inv := fun n ↦ by simp
      map_add' := fun f g ↦ by simp }
  let eMul : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) ≃* Multiplicative ℤ :=
    AddEquiv.toMultiplicative eAdd
  let eBialg :
      (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin 1)))).obj ≅
        (multiplicativeHopfAlg k).obj :=
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv k k eMul)
  exact ⟨1, ⟨ObjectProperty.isoMk _ eBialg⟩⟩

/-- Over any field `k`, `multiplicativeHopfAlg k` is reductive. -/
public theorem reductiveCommHopfAlgProperty_multiplicativeHopfAlg (k : Type u) [Field k] :
    reductiveCommHopfAlgProperty k (multiplicativeHopfAlg k) :=
  (splitTorusCommHopfAlgProperty_multiplicativeHopfAlg k).reductive

/-- Over any algebraically closed field `k`, the zero Hopf ideal `⊥` defines a Borel subgroup of
`𝔾_{m, k}` (namely `𝔾_{m, k}` itself). -/
public theorem isBorelOverAlgClosed_bot_multiplicativeHopfAlg (k : Type u) [Field k]
    [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k (multiplicativeHopfAlg k) ⊥ := by
  rw [HopfIdeal.isBorelOverAlgClosed_iff]
  refine ⟨inferInstance, ?_, fun _ _ _ ↦ bot_le⟩
  exact HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate
    ((torusCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBotIso (multiplicativeHopfAlg k)).symm
      ((splitTorusCommHopfAlgProperty_multiplicativeHopfAlg k).torus k _))

private theorem isDomain_monoidAlgebra_multiplicative_int (k : Type u) [Field k] :
    IsDomain (MonoidAlgebra k (Multiplicative ℤ)) :=
  Function.Injective.isDomain
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ).symm.toRingHom
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ).symm.injective

/-- The underlying scheme of `multiplicativeGroupSchemeOver k` is irreducible. -/
public instance instIrreducibleSpaceMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    IrreducibleSpace (multiplicativeGroupSchemeOver k).left := by
  change IrreducibleSpace (PrimeSpectrum (MonoidAlgebra k (Multiplicative ℤ)))
  have := isDomain_monoidAlgebra_multiplicative_int k
  infer_instance

/-- The structural morphism of `multiplicativeGroupSchemeOver k` over `Spec k` is separated. -/
public instance instIsSeparatedMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    IsSeparated (multiplicativeGroupSchemeOver k).hom := by
  change IsSeparated
    (Spec.map (CommRingCat.ofHom (algebraMap k (MonoidAlgebra k (Multiplicative ℤ)))))
  infer_instance

end MultiplicativeHopfAlg

/-! #### Affine Coaction Bridge -/

section CoactionBridge

variable {k : Type u} [Field k]

@[instance_reducible]
private def opModObjOfCoaction {H : _root_.CommHopfAlgCat.{u} k} {A : Type u}
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A)
    (hcounit : (Algebra.TensorProduct.lid k A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)).comp ρ) =
        AlgHom.id k A)
    (hcoassoc : (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp ρ) =
        (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ) :
    ModObj (op (CommAlgCat.of k H)) (op (CommAlgCat.of k A)) where
  smul := (CommAlgCat.ofHom ρ).op
  one_smul := by
    simp only [selfLeftAction_actionUnitIso]
    rw [← cancel_epi (λ_ (op (CommAlgCat.of k A))).inv, Iso.inv_hom_id]
    exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext hcounit)
  mul_smul := by
    simp only [selfLeftAction_actionAssocIso]
    rw [← cancel_epi (α_ (op (CommAlgCat.of k H)) (op (CommAlgCat.of k H))
      (op (CommAlgCat.of k A))).inv, Iso.inv_hom_id_assoc]
    exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext hcoassoc)

@[instance_reducible]
private def specModObjOfCoaction {H : _root_.CommHopfAlgCat.{u} k} {A : Type u}
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A)
    (hcounit : (Algebra.TensorProduct.lid k A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)).comp ρ) =
        AlgHom.id k A)
    (hcoassoc : (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp ρ) =
        (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ) :
    ModObj ((hopfSpec (.of k)).obj (op H)).X ((Spec (.of A)).asOver (Spec (.of k))) :=
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  let _ := opModObjOfCoaction ρ hcounit hcoassoc
  (algSpec (.of k)).modObjObj (op (CommAlgCat.of k H)) (op (CommAlgCat.of k A))

private def specPointOfAlgHom {A : Type u} [CommRing A] [Algebra k A] (x : A →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map (CommAlgCat.ofHom x).op

private def hopfPointOfAlgHom {H : _root_.CommHopfAlgCat.{u} k} (g : H →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op H)).X :=
  specPointOfAlgHom g

private def specPointEquivAlgHom (A : Type u) [CommRing A] [Algebra k A] :
    (A →ₐ[k] k) ≃ (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of A)).asOver (Spec (.of k))) where
  toFun := specPointOfAlgHom
  invFun p :=
    let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
    let p' : 𝟙_ (Over (Spec (.of k))) ⟶ (algSpec (.of k)).obj (op (CommAlgCat.of k A)) := p
    ((algSpec.fullyFaithful (R := .of k)).preimage
      (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ p')).unop.hom
  left_inv x := by
    let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
    have hηε : Functor.OplaxMonoidal.η (algSpec (.of k)) ≫
        Functor.LaxMonoidal.ε (algSpec (.of k)) = 𝟙 _ := by ext1; simp
    change ((algSpec.fullyFaithful (R := .of k)).preimage
      (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫
        (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
          (algSpec (.of k)).map (CommAlgCat.ofHom x).op))).unop.hom = x
    rw [← Category.assoc, hηε, Category.id_comp, Functor.FullyFaithful.preimage_map]; rfl
  right_inv p := by
    let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
    have hεη : Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
        Functor.OplaxMonoidal.η (algSpec (.of k)) = 𝟙 _ := by ext1; simp
    let p' : 𝟙_ (Over (Spec (.of k))) ⟶ (algSpec (.of k)).obj (op (CommAlgCat.of k A)) := p
    change Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map
      ((algSpec.fullyFaithful (R := .of k)).preimage
        (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ p')) = p'
    rw [Functor.FullyFaithful.map_preimage, ← Category.assoc, hεη, Category.id_comp]

private theorem hopfPointOfAlgHom_smul {H : _root_.CommHopfAlgCat.{u} k} {A : Type u}
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A)
    (hcounit : (Algebra.TensorProduct.lid k A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)).comp ρ) =
        AlgHom.id k A)
    (hcoassoc : (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp ρ) =
        (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ)
    (g : H →ₐ[k] k) (x : A →ₐ[k] k) :
    (let _ : ModObj ((hopfSpec (.of k)).obj (op H)).X ((Spec (.of A)).asOver (Spec (.of k))) :=
      specModObjOfCoaction ρ hcounit hcoassoc;
    hopfPointOfAlgHom g • specPointOfAlgHom x) =
      specPointOfAlgHom
        ((Algebra.TensorProduct.lmul' k).comp ((Algebra.TensorProduct.map g x).comp ρ)) := by
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  let _ := opModObjOfCoaction ρ hcounit hcoassoc
  let _ : ModObj ((hopfSpec (.of k)).obj (op H)).X ((Spec (.of A)).asOver (Spec (.of k))) :=
    specModObjOfCoaction ρ hcounit hcoassoc
  dsimp only
  let g' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶ op (CommAlgCat.of k H) := (CommAlgCat.ofHom g).op
  let x' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶ op (CommAlgCat.of k A) := (CommAlgCat.ofHom x).op
  have hsmul_op : g' • x' =
      (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lmul' k).comp ((Algebra.TensorProduct.map g x).comp ρ))).op := by
    apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext; apply AlgHom.ext; intro a
    simp only [Hom.smul_def, unop_comp, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply]
    have hlift : (lift g' x').unop.hom =
        (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g x) := by
      apply Algebra.TensorProduct.ext'; intro h b
      change (lift g' x').unop.hom (h ⊗ₜ[k] b) = g h * x b
      have h1 : (lift g' x').unop.hom (h ⊗ₜ[k] 1) = g h := by simp [g', x']
      have h2 : (lift g' x').unop.hom (1 ⊗ₜ[k] b) = x b := by simp [g', x']
      have htmul : h ⊗ₜ[k] b = (h ⊗ₜ[k] (1 : A)) * ((1 : H) ⊗ₜ[k] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
      rw [htmul, map_mul, h1, h2]
    exact DFunLike.congr_fun hlift (ρ a)
  rw [Hom.smul_def]
  let _ : MonObj ((algSpec (.of k)).obj (op (CommAlgCat.of k H))) :=
    (algSpec (.of k)).monObjObj (op (CommAlgCat.of k H))
  let _ : ModObj ((algSpec (.of k)).obj (op (CommAlgCat.of k H)))
      ((algSpec (.of k)).obj (op (CommAlgCat.of k A))) :=
    (algSpec (.of k)).modObjObj (op (CommAlgCat.of k H)) (op (CommAlgCat.of k A))
  have hlift : lift (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map g')
      (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map x') ≫
      γ[(algSpec (.of k)).obj (op (CommAlgCat.of k H)),
        (algSpec (.of k)).obj (op (CommAlgCat.of k A))] =
      Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map (g' • x') := by
    rw [Functor.modObjObj_smul, ← comp_lift, Category.assoc, Functor.Monoidal.lift_μ_assoc,
      ← (algSpec (.of k)).map_comp, ← Hom.smul_def]
  exact hlift.trans (by rw [hsmul_op]; rfl)

private theorem orbit_specPointOfAlgHom {H : _root_.CommHopfAlgCat.{u} k} {A : Type u}
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A)
    (hcounit : (Algebra.TensorProduct.lid k A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)).comp ρ) =
        AlgHom.id k A)
    (hcoassoc : (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)).comp ρ) =
        (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ)
    (x : A →ₐ[k] k) :
    (let _ : ModObj ((hopfSpec (.of k)).obj (op H)).X ((Spec (.of A)).asOver (Spec (.of k))) :=
      specModObjOfCoaction ρ hcounit hcoassoc;
    orbit ((hopfSpec (.of k)).obj (op H)).X (specPointOfAlgHom x)) =
      Set.range (PrimeSpectrum.comap
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k H) x).comp ρ)).toRingHom) := by
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  let _ := opModObjOfCoaction ρ hcounit hcoassoc
  let _ : ModObj ((hopfSpec (.of k)).obj (op H)).X ((Spec (.of A)).asOver (Spec (.of k))) :=
    specModObjOfCoaction ρ hcounit hcoassoc
  dsimp only
  let x' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶ op (CommAlgCat.of k A) := (CommAlgCat.ofHom x).op
  have horb := ((algSpec (.of k)).map_orbitMap
    (op (CommAlgCat.of k H)) (op (CommAlgCat.of k A)) x').symm
  have hop : (orbitMap (op (CommAlgCat.of k H)) x').unop.hom =
      (Algebra.TensorProduct.rid k k H).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k H) x).comp ρ) := by
    apply AlgHom.ext; intro a
    have hm : orbitMap (op (CommAlgCat.of k H)) x' =
        lift (𝟙 (op (CommAlgCat.of k H)))
          (toUnit (op (CommAlgCat.of k H)) ≫ x') ≫ (CommAlgCat.ofHom ρ).op := by
      rw [← Category.id_comp (orbitMap (op (CommAlgCat.of k H)) x'), comp_orbitMap, Hom.smul_def]
      rfl
    rw [hm]; simp only [unop_comp, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply]
    have hlift : (lift (𝟙 (op (CommAlgCat.of k H)))
        (toUnit (op (CommAlgCat.of k H)) ≫ x')).unop.hom =
        (Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) x) := by
      apply Algebra.TensorProduct.ext'; intro h b
      have h1 : (lift (𝟙 (op (CommAlgCat.of k H)))
          (toUnit (op (CommAlgCat.of k H)) ≫ x')).unop.hom (h ⊗ₜ[k] 1) = h := by simp
      have h2 : (lift (𝟙 (op (CommAlgCat.of k H)))
          (toUnit (op (CommAlgCat.of k H)) ≫ x')).unop.hom (1 ⊗ₜ[k] b) =
            algebraMap k H (x b) := by simp [x']
      have htmul : h ⊗ₜ[k] b = (h ⊗ₜ[k] (1 : A)) * ((1 : H) ⊗ₜ[k] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
      rw [htmul, map_mul, h1, h2]; simp [Algebra.smul_def, mul_comm]
    exact DFunLike.congr_fun hlift (ρ a)
  have horb_range :
      Set.range (orbitMap ((hopfSpec (.of k)).obj (op H)).X (specPointOfAlgHom x)).left =
        Set.range ((algSpec (.of k)).map (orbitMap (op (CommAlgCat.of k H)) x')).left :=
    congrArg (fun m ↦ Set.range m.left) horb
  rw [orbit_def, horb_range, algSpec_map_left]
  have hring : ((commAlgCatEquivUnder (.of k)).functor.map
      (orbitMap (op (CommAlgCat.of k H)) x').unop).right =
      CommRingCat.ofHom
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k H) x).comp ρ)).toRingHom := by
    ext a; exact DFunLike.congr_fun hop a
  rw [hring]; rfl

end CoactionBridge

/-! #### Regular Action of `𝔾_{m, k}` on `𝔾_{m, k}` -/

section RegularAction

variable {k : Type u} [Field k]

/-- `hopfSpec (multiplicativeHopfAlg k)` is irreducible. -/
public instance instIrreducibleSpaceHopfSpecMultiplicativeHopfAlg :
    IrreducibleSpace ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X.left :=
  instIrreducibleSpaceMultiplicativeGroupSchemeOver k

/-- `hopfSpec (multiplicativeHopfAlg k)` is quasi-compact. -/
public instance instCompactSpaceHopfSpecMultiplicativeHopfAlg :
    CompactSpace ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X.left :=
  instCompactSpaceMultiplicativeGroupSchemeOver k

/-- `hopfSpec (multiplicativeHopfAlg k)` is locally of finite type over `Spec k`. -/
public instance instLocallyOfFiniteTypeHopfSpecMultiplicativeHopfAlg :
    LocallyOfFiniteType ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X.hom :=
  instLocallyOfFiniteTypeMultiplicativeGroupSchemeOver k

/-- `hopfSpec (multiplicativeHopfAlg k)` is separated over `Spec k`. -/
public instance instIsSeparatedHopfSpecMultiplicativeHopfAlg :
    IsSeparated ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X.hom :=
  instIsSeparatedMultiplicativeGroupSchemeOver k

attribute [local instance] ModObj.regular

/-- Under left translation of `𝔾_{m, k}` on itself over any field `k`, the full group scheme
`𝔾_{m, k}` has an open orbit (namely `𝔾_{m, k}` itself, witnessed at the identity section). -/
public theorem hasOpenSubgroupOrbit_multiplicativeGroupSchemeOver_regular :
    HasOpenSubgroupOrbit (multiplicativeHopfAlg k) ⊥
      ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X := by
  let G := ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X
  rw [hasOpenSubgroupOrbit_bot_iff]
  refine ⟨η[G], ?_⟩
  have h1 : orbitMap G η[G] = 𝟙 G := by
    rw [← Category.id_comp (orbitMap G η[G]), comp_orbitMap]
    change (𝟙 G) * (toUnit G ≫ η[G]) = 𝟙 G
    rw [MonObj.one_eq_one, MonObj.comp_one, _root_.mul_one]
  have hrange : orbit G η[G] = Set.univ := by
    rw [orbit_def, h1, Over.id_left]; exact Set.range_id
  rw [hrange]
  exact isOpen_univ

/-- Over an algebraically closed field `k`, `𝔾_{m, k}` acting on itself by left translation is
Borel-spherical with respect to `⊥`. -/
public theorem isBorelSpherical_multiplicativeGroupSchemeOver_regular [IsAlgClosed k] :
    IsBorelSpherical (multiplicativeHopfAlg k) ⊥
      ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X :=
  ⟨isBorelOverAlgClosed_bot_multiplicativeHopfAlg k,
    hasOpenSubgroupOrbit_multiplicativeGroupSchemeOver_regular⟩

/-- Under left translation of `𝔾_{m, k}` on itself over any field `k`, the action on `k`-rational
points is transitive, so the orbit quotient is a `Subsingleton`. -/
public theorem subsingleton_orbitQuotient_multiplicativeGroupSchemeOver_regular :
    Subsingleton (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶
        ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn' with
  | h x =>
    induction b using Quotient.inductionOn' with
    | h y =>
      refine Quotient.sound' ⟨x * y⁻¹, ?_⟩
      change (x * y⁻¹) * y = x; simp

/-- Under left translation of `𝔾_{m, k}` on itself over any field `k`, the orbit quotient on
`k`-rational points is finite. -/
public theorem finite_orbitQuotient_multiplicativeGroupSchemeOver_regular :
    Finite (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶
        ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)) := by
  have := subsingleton_orbitQuotient_multiplicativeGroupSchemeOver_regular (k := k)
  exact Finite.of_subsingleton

/-- Under left translation of `𝔾_{m, k}` on itself over any field `k`, the orbit quotient on
`k`-rational points has cardinality `1`. -/
public theorem card_orbitQuotient_multiplicativeGroupSchemeOver_regular :
    Nat.card (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶
        ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)) = 1 := by
  let G := ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X
  have : Subsingleton (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ G) (𝟙_ (Over (Spec (.of k))) ⟶ G)) :=
    subsingleton_orbitQuotient_multiplicativeGroupSchemeOver_regular
  have : Unique (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ G) (𝟙_ (Over (Spec (.of k))) ⟶ G)) :=
    uniqueOfSubsingleton (Quotient.mk'' η[G])
  exact Nat.card_unique

end RegularAction

section RegularActionEquiv

attribute [local instance] ModObj.regular

/-- Explicit equivalence identifying the `k`-rational orbit quotient of `𝔾_{m, k}` acting on itself
by left translation with `PUnit.{u + 1}`. -/
public def orbitQuotientMultiplicativeGroupSchemeOverRegularEquivPUnit (k : Type u) [Field k] :
    MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶
        ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X) ≃ PUnit.{u + 1} := by
  let G := ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X
  have : Subsingleton (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ G) (𝟙_ (Over (Spec (.of k))) ⟶ G)) :=
    subsingleton_orbitQuotient_multiplicativeGroupSchemeOver_regular
  have : Unique (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ G) (𝟙_ (Over (Spec (.of k))) ⟶ G)) :=
    uniqueOfSubsingleton (Quotient.mk'' η[G])
  exact Equiv.equivPUnit _

end RegularActionEquiv

/-! #### Scaling Action of `𝔾_{m, k}` on the Affine Line `𝔸¹_k` -/

section AffineLine

/-- The affine line `𝔸¹_k = Spec k[X]` over `Spec k`. -/
public abbrev affineLineOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of (Polynomial k))).asOver (Spec (.of k))

/-- `𝔸¹_k` is irreducible. -/
public instance instIrreducibleSpaceAffineLineOver (k : Type u) [Field k] :
    IrreducibleSpace (affineLineOver k).left :=
  inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Polynomial k)))

/-- `𝔸¹_k` is quasi-compact. -/
public instance instCompactSpaceAffineLineOver (k : Type u) [Field k] :
    CompactSpace (affineLineOver k).left :=
  inferInstanceAs (CompactSpace (Spec (.of (Polynomial k))))

/-- `𝔸¹_k` is locally of finite type over `Spec k`. -/
public instance instLocallyOfFiniteTypeAffineLineOver (k : Type u) [Field k] :
    LocallyOfFiniteType (affineLineOver k).hom := by
  change LocallyOfFiniteType (Spec (.of (Polynomial k)) ↘ Spec (.of k))
  infer_instance

/-- `𝔸¹_k` is separated over `Spec k`. -/
public instance instIsSeparatedAffineLineOver (k : Type u) [Field k] :
    IsSeparated (affineLineOver k).hom := by
  change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  infer_instance

/-- The scaling coaction `k[X] →ₐ[k] k[ℤ] ⊗[k] k[X]` sending `X ↦ T ⊗ₜ X`. -/
public def affineLineScalingCoaction (k : Type u) [Field k] :
    Polynomial k →ₐ[k] MonoidAlgebra k (Multiplicative ℤ) ⊗[k] Polynomial k :=
  Polynomial.aeval
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k] Polynomial.X)

/-- The scaling coaction sends `X` to `T ⊗ₜ X`. -/
@[simp]
public theorem affineLineScalingCoaction_X (k : Type u) [Field k] :
    affineLineScalingCoaction k Polynomial.X =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k] Polynomial.X := by
  simp [affineLineScalingCoaction]

private theorem affineLineScalingCoaction_counit (k : Type u) [Field k] :
    (Algebra.TensorProduct.lid k (Polynomial k)).toAlgHom.comp
      ((Algebra.TensorProduct.map
          (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℤ)))
          (AlgHom.id k (Polynomial k))).comp (affineLineScalingCoaction k)) =
      AlgHom.id k (Polynomial k) := by
  apply Polynomial.algHom_ext; simp [affineLineScalingCoaction_X]

private theorem affineLineScalingCoaction_coassoc (k : Type u) [Field k] :
    (Algebra.TensorProduct.assoc k k k (MonoidAlgebra k (Multiplicative ℤ))
        (MonoidAlgebra k (Multiplicative ℤ)) (Polynomial k)).toAlgHom.comp
      ((Algebra.TensorProduct.map
          (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℤ)))
          (AlgHom.id k (Polynomial k))).comp (affineLineScalingCoaction k)) =
      (Algebra.TensorProduct.map (AlgHom.id k (MonoidAlgebra k (Multiplicative ℤ)))
          (affineLineScalingCoaction k)).comp (affineLineScalingCoaction k) := by
  apply Polynomial.algHom_ext
  have hcomul : Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℤ))
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) :=
    (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k)
      (Multiplicative.ofAdd (1 : ℤ))).comul_eq_tmul_self
  simp [affineLineScalingCoaction_X, hcomul]

/-- Internal scaling action of `𝔾_{m, k}` on `𝔸¹_k` induced by `affineLineScalingCoaction k`.
Kept as a `def` rather than a global `instance` to avoid conflicts with `ModObj.trivialAction`. -/
@[instance_reducible]
public def affineLineScalingModObj (k : Type u) [Field k] :
    ModObj ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X (affineLineOver k) :=
  specModObjOfCoaction (H := (multiplicativeHopfAlg k).obj) (affineLineScalingCoaction k)
    (affineLineScalingCoaction_counit k) (affineLineScalingCoaction_coassoc k)

section ScalingAction

attribute [local instance] affineLineScalingModObj

/-- Under the scaling action of `𝔾_{m, k}` on `𝔸¹_k` over any field `k`, the point `1 ∈ 𝔸¹(k)` has
the principal open orbit `D(X)`. -/
public theorem hasOpenSubgroupOrbit_affineLineOver_scaling (k : Type u) [Field k] :
    HasOpenSubgroupOrbit (multiplicativeHopfAlg k) ⊥ (affineLineOver k) := by
  rw [hasOpenSubgroupOrbit_bot_iff]
  refine ⟨specPointOfAlgHom (Polynomial.aeval (1 : k)), ?_⟩
  rw [orbit_specPointOfAlgHom (H := (multiplicativeHopfAlg k).obj)
    (affineLineScalingCoaction k) (affineLineScalingCoaction_counit k)
    (affineLineScalingCoaction_coassoc k) (Polynomial.aeval (1 : k))]
  let φ : Polynomial k →ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
    (Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℤ))).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k _) (Polynomial.aeval (1 : k))).comp
        (affineLineScalingCoaction k))
  let e : LaurentPolynomial k ≃ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
    AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ
  have hφ : φ.toRingHom =
      e.toRingHom.comp (algebraMap (Polynomial k) (LaurentPolynomial k)) := by
    apply Polynomial.ringHom_ext
    · intro c
      change φ (Polynomial.C c) = e (Polynomial.toLaurent (Polynomial.C c))
      rw [Polynomial.toLaurent_C, ← Polynomial.algebraMap_eq, AlgHom.commutes,
        LaurentPolynomial.C_eq_algebraMap, AlgEquiv.commutes]
    · change φ Polynomial.X = e (Polynomial.toLaurent Polynomial.X)
      rw [Polynomial.toLaurent_X]
      change (Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℤ)))
        ((Algebra.TensorProduct.map (AlgHom.id k _) (Polynomial.aeval (1 : k)))
          (affineLineScalingCoaction k Polynomial.X)) = e (LaurentPolynomial.T 1)
      rw [affineLineScalingCoaction_X]
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Polynomial.aeval_X,
        Algebra.TensorProduct.rid_tmul, _root_.one_smul]
      exact (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single (R := k) (A := k) (M := ℤ)
        (1 : ℤ) (1 : k)).symm
  have hsurj : Function.Surjective (PrimeSpectrum.comap e.toRingHom) := fun 𝔭 ↦
    ⟨PrimeSpectrum.comap e.symm.toRingHom 𝔭, by ext x; simp⟩
  change IsOpen (Set.range (PrimeSpectrum.comap φ.toRingHom))
  rw [hφ, PrimeSpectrum.comap_comp, Set.range_comp, hsurj.range_eq, Set.image_univ,
    PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k) (Polynomial.X : Polynomial k)]
  exact (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)).isOpen

/-- Over an algebraically closed field `k`, the scaling action of `𝔾_{m, k}` on `𝔸¹_k` is
Borel-spherical with respect to `⊥`. -/
public theorem isBorelSpherical_affineLineOver_scaling (k : Type u) [Field k] [IsAlgClosed k] :
    IsBorelSpherical (multiplicativeHopfAlg k) ⊥ (affineLineOver k) :=
  ⟨isBorelOverAlgClosed_bot_multiplicativeHopfAlg k,
    hasOpenSubgroupOrbit_affineLineOver_scaling k⟩

private theorem lmul_map_affineLineScalingCoaction_zero (k : Type u) [Field k]
    (gHom : MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] k) :
    (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map gHom (Polynomial.aeval (0 : k))).comp
        (affineLineScalingCoaction k)) = Polynomial.aeval (0 : k) := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, AlgHom.comp_apply, affineLineScalingCoaction_X]
  simp

private theorem affineLineScaling_smul_zero (k : Type u) [Field k]
    (g : 𝟙_ (Over (Spec (.of k))) ⟶
      ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X) :
    g • specPointOfAlgHom (Polynomial.aeval (0 : k)) =
      specPointOfAlgHom (Polynomial.aeval (0 : k)) := by
  obtain ⟨gHom, hgEq⟩ := (specPointEquivAlgHom (MonoidAlgebra k (Multiplicative ℤ))).surjective g
  have hsmul : g • specPointOfAlgHom (Polynomial.aeval (0 : k)) =
      hopfPointOfAlgHom (H := (multiplicativeHopfAlg k).obj) gHom •
        specPointOfAlgHom (Polynomial.aeval (0 : k)) := by
    rw [← hgEq]; rfl
  exact hsmul.trans ((hopfPointOfAlgHom_smul (H := (multiplicativeHopfAlg k).obj)
    (affineLineScalingCoaction k) (affineLineScalingCoaction_counit k)
    (affineLineScalingCoaction_coassoc k) gHom (Polynomial.aeval (0 : k))).trans
    (congrArg specPointOfAlgHom (lmul_map_affineLineScalingCoaction_zero k gHom)))

/-- Over any field `k`, explicit equivalence identifying the `k`-rational orbit quotient of the
scaling action of `𝔾_{m, k}` on `𝔸¹_k` with `Bool` (`[0] ↦ false`, `[1] ↦ true`). -/
public def orbitQuotientAffineLineOverScalingEquivBool (k : Type u) [Field k] :
    MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k) ≃ Bool := by
  let f : Bool → MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k) :=
    fun b ↦ if b then Quotient.mk'' (specPointOfAlgHom (Polynomial.aeval (1 : k)))
      else Quotient.mk'' (specPointOfAlgHom (Polynomial.aeval (0 : k)))
  have hne : f true ≠ f false := by
    intro h
    rcases Quotient.exact' h with ⟨g, hg⟩
    have heq : specPointOfAlgHom (Polynomial.aeval (1 : k)) =
        specPointOfAlgHom (Polynomial.aeval (0 : k)) :=
      hg.symm.trans (affineLineScaling_smul_zero k g)
    have halg : Polynomial.aeval (1 : k) = Polynomial.aeval (0 : k) :=
      (specPointEquivAlgHom (Polynomial k)).injective heq
    have h10 : (1 : k) = 0 := by simpa using DFunLike.congr_fun halg Polynomial.X
    exact one_ne_zero h10
  have hinj : Function.Injective f := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hb.symm hne
    · exact absurd hb hne
    · rfl
  have hsurj : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn' with
    | h p =>
      obtain ⟨φ, rfl⟩ := (specPointEquivAlgHom (Polynomial k)).surjective p
      set a : k := φ Polynomial.X
      have hφ : φ = Polynomial.aeval a := Polynomial.algHom_ext (by simp [a])
      by_cases ha : a = 0
      · exact ⟨false, by
          change Quotient.mk'' (specPointOfAlgHom (Polynomial.aeval (0 : k))) =
            Quotient.mk'' (specPointOfAlgHom φ)
          rw [hφ, ha]⟩
      · refine ⟨true, ?_⟩
        dsimp only [f, ite_true]
        let u : kˣ := (Units.mk0 a ha)⁻¹
        let gHom : MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] k :=
          MonoidAlgebra.lift k k (Multiplicative ℤ)
            { toFun := fun m ↦ ((u ^ m.toAdd : kˣ) : k)
              map_one' := by simp
              map_mul' := fun m n ↦ by simp [zpow_add] }
        refine Quotient.sound' ⟨hopfPointOfAlgHom (H := (multiplicativeHopfAlg k).obj) gHom, ?_⟩
        refine (hopfPointOfAlgHom_smul (H := (multiplicativeHopfAlg k).obj)
          (affineLineScalingCoaction k) (affineLineScalingCoaction_counit k)
          (affineLineScalingCoaction_coassoc k) gHom φ).trans ?_
        congr 1; apply Polynomial.algHom_ext
        change (Algebra.TensorProduct.lmul' k)
          ((Algebra.TensorProduct.map gHom φ) (affineLineScalingCoaction k Polynomial.X)) =
          Polynomial.aeval (1 : k) Polynomial.X
        rw [affineLineScalingCoaction_X]
        simp [hφ, gHom, u, inv_mul_cancel₀ ha]
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Over any field `k`, the scaling action of `𝔾_{m, k}` on `𝔸¹_k` has finitely many `k`-rational
orbits. -/
public theorem finite_orbitQuotient_affineLineOver_scaling (k : Type u) [Field k] :
    Finite (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k)) :=
  Finite.of_equiv Bool (orbitQuotientAffineLineOverScalingEquivBool k).symm

/-- Over any field `k`, the orbit quotient of the scaling action of `𝔾_{m, k}` on `𝔸¹_k` has
cardinality `2` (the orbits `{0}` and `kˣ`). -/
public theorem card_orbitQuotient_affineLineOver_scaling (k : Type u) [Field k] :
    Nat.card (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k)) = 2 := by
  rw [Nat.card_congr (orbitQuotientAffineLineOverScalingEquivBool k)]
  exact Nat.card_eq_fintype_card.trans (by decide)

end ScalingAction

/-! #### Trivial Action of `𝔾_{m, k}` on `𝔸¹_k` -/

section TrivialAction

variable {k : Type u} [Field k]

attribute [local instance] ModObj.trivialAction

/-- Under the trivial action of `𝔾_{m, k}` on `𝔸¹_k` over any field `k`, no `k`-rational point has
an open orbit, because every orbit is a closed singleton whereas `𝔸¹_k` is irreducible and
nontrivial. -/
public theorem not_hasOpenSubgroupOrbit_affineLineOver_trivial :
    ¬ HasOpenSubgroupOrbit (multiplicativeHopfAlg k) ⊥ (affineLineOver k) := by
  let G := ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X
  rw [hasOpenSubgroupOrbit_bot_iff]
  rintro ⟨x, hopen⟩
  have hsing : orbit G x = {x.left (IsLocalRing.closedPoint k)} :=
    orbit_trivialAction_eq_singleton G x (IsLocalRing.closedPoint k)
  have : IsClosedImmersion x.left :=
    have : Subsingleton (Spec (.of k)) := inferInstance
    TauCeti.isClosedImmersion_section x
  have huniv : orbit G x = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_orbit_trivialAction G x, hopen⟩).resolve_left
      (hsing ▸ (Set.singleton_nonempty _).ne_empty)
  have hsub : Subsingleton (PrimeSpectrum (Polynomial k)) := ⟨fun p q ↦ by
    have hp : p ∈ ({x.left (IsLocalRing.closedPoint k)} : Set (affineLineOver k).left) := by
      rw [← hsing, huniv]; trivial
    have hq : q ∈ ({x.left (IsLocalRing.closedPoint k)} : Set (affineLineOver k).left) := by
      rw [← hsing, huniv]; trivial
    exact (Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm⟩
  have heq : (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial k)) =
      ⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :=
    Subsingleton.elim _ _
  have hI : (⊥ : Ideal (Polynomial k)) = Ideal.span {Polynomial.X} :=
    congrArg PrimeSpectrum.asIdeal heq
  have hX : Polynomial.X ∈ (⊥ : Ideal (Polynomial k)) := by rw [hI]; exact Ideal.subset_span rfl
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

/-- The trivial action of `𝔾_{m, k}` on `𝔸¹_k` is not Borel-spherical with respect to `⊥`. -/
public theorem not_isBorelSpherical_affineLineOver_trivial :
    ¬ IsBorelSpherical (multiplicativeHopfAlg k) ⊥ (affineLineOver k) :=
  fun h ↦ not_hasOpenSubgroupOrbit_affineLineOver_trivial h.hasOpenSubgroupOrbit

/-- Over any infinite field `k`, the trivial action of `𝔾_{m, k}` on `𝔸¹_k` has infinitely many
orbits on `k`-rational points. -/
public theorem infinite_orbitQuotient_affineLineOver_trivial [Infinite k] :
    Infinite (MulAction.orbitRel.Quotient
      (𝟙_ (Over (Spec (.of k))) ⟶ ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X)
      (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k)) := by
  have : Infinite (𝟙_ (Over (Spec (.of k))) ⟶ affineLineOver k) :=
    Infinite.of_injective (fun a : k ↦ specPointOfAlgHom (Polynomial.aeval a)) fun a b hab ↦ by
      have halg := (specPointEquivAlgHom (Polynomial k)).injective hab
      simpa using DFunLike.congr_fun halg Polynomial.X
  exact infinite_orbitQuotient_trivialAction
    ((hopfSpec (.of k)).obj (op (multiplicativeHopfAlg k).obj)).X (affineLineOver k)

end TrivialAction

end AffineLine

end

end PaperLib.AlgebraicGeometry.SphericalFlagVariety
