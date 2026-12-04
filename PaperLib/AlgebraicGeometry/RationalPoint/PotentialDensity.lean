module

public import PaperLib.AlgebraicGeometry.Endomorphism.Polarized
public import PaperLib.AlgebraicGeometry.Positivity.AmpleModulo

import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Potential Density of Rational Points and Orbit-Closure Conjectures

This module develops scheme-theoretic **potential density** of rational points
(`Scheme.IsPotentiallyDense`), its invariance under dominant morphisms, dominant rational/partial
maps, and Chevalley--Weil finite-extension covers, together with forward orbits of scheme
endomorphisms, invariant-fibration obstructions, Picard obstructions for strictly polarized
endomorphisms, canonical (under standard Lean axioms) open conjecture predicates
(`OrbitClosureConjectureFor`,
`ZhangConjectureFor`), and `[Nontrivial]` positive and negative witnesses. All declarations in
this module use only standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.rationalPointImage`, `AlgebraicGeometry.rationalPointImage_self`,
  `AlgebraicGeometry.rationalPointImage_subset_of_algHom`,
  `AlgebraicGeometry.image_rationalPointImage_subset`:
  topological image of `L`-rational points of a `K`-scheme, scalar-extension monotonicity,
  and covariant pushforward along `K`-morphisms.
* `AlgebraicGeometry.Scheme.IsPotentiallyDense`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_of_dense_rationalPointSet`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_of_dominant`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_of_dominant_opens`,
  `AlgebraicGeometry.Scheme.not_isPotentiallyDense_of_dominant_of_not`,
  `AlgebraicGeometry.Scheme.not_isPotentiallyDense_of_dominant_opens_of_not`,
  `AlgebraicGeometry.Scheme.not_isPotentiallyDense_of_forall_not_dense`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_of_chevalleyWeil`:
  potential density, dominance invariance for morphisms and partial maps defined on dense opens,
  contrapositive obstructions, and Chevalley--Weil finite-extension ascent.
* `AlgebraicGeometry.Scheme.Hom.pointOrbit`,
  `AlgebraicGeometry.Scheme.Hom.RationalPoint.orbitImage`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_of_dense_rationalPoint_orbit`,
  `AlgebraicGeometry.Scheme.Hom.dense_pointOrbit_of_dense_iterate`,
  `AlgebraicGeometry.Scheme.Hom.dense_pointOrbit_of_dense_pow_end`,
  `AlgebraicGeometry.Scheme.Hom.not_dense_pointOrbit_of_invariant_morphism`,
  `AlgebraicGeometry.Scheme.Hom.pullback_eq_of_invariant_morphism`,
  `AlgebraicGeometry.Scheme.Hom.IsStrictlyPolarized.pullback_pow_ne_self_of_isBig`,
  `AlgebraicGeometry.Scheme.Hom.IsStrictlyPolarized.not_exists_invariant_pullback_pow_of_isBig`:
  endomorphism orbits, iterate density, invariant-fibration obstructions, and Picard obstructions
  for strictly polarized endomorphisms.
* `AlgebraicGeometry.HasNoInvariantRationalFibration`,
  `AlgebraicGeometry.OrbitClosureConjectureFor`,
  `AlgebraicGeometry.RelativeOrbitClosureConjectureFor`,
  `AlgebraicGeometry.ZhangConjectureFor`,
  `AlgebraicGeometry.ZhangConjectureFor.isPotentiallyDense`,
  `AlgebraicGeometry.OrbitClosureConjectureFor.zhangConjectureFor`,
  `AlgebraicGeometry.OrbitClosureConjectureFor.relativeOrbitClosureConjectureFor`,
  `AlgebraicGeometry.Scheme.Hom.not_dense_pointOrbit_id_of_nontrivial`:
  canonical (under standard Lean axioms) open conjecture predicates (per
  `PaperLib/CONJECTURES.md`) and identity
  sharpness obstruction.
* `AlgebraicGeometry.isPotentiallyDense_projectiveLine`,
  `AlgebraicGeometry.not_dense_rationalPointSet_spec_adjoinRoot_sq_add_one`,
  `AlgebraicGeometry.isPotentiallyDense_spec_adjoinRoot_sq_add_one`,
  `AlgebraicGeometry.not_isPotentiallyDense_spec_ratFunc`:
  domain-authentic `[Nontrivial]` witnesses separating Zariski density, potential density, and
  failure of potential density.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Images of $L$-rational points and potential density -/

section PotentialDensity

/-- The subset of underlying points of a $K$-scheme $X$ realized as the images of $L$-rational
points of $X / K$ for a field extension $L / K$. -/
noncomputable def rationalPointImage (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] : Set X :=
  Set.range fun p : (X ↘ Spec (.of K)).RationalPoint L ↦ p.hom (IsLocalRing.closedPoint L)

theorem rationalPointImage_def (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    rationalPointImage K L X =
      Set.range fun p : (X ↘ Spec (.of K)).RationalPoint L ↦ p.hom (IsLocalRing.closedPoint L) := by
  rw [rationalPointImage]

@[simp, grind =]
theorem mem_rationalPointImage_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {x : X} :
    x ∈ rationalPointImage K L X ↔
      ∃ p : (X ↘ Spec (.of K)).RationalPoint L, p.hom (IsLocalRing.closedPoint L) = x :=
  Iff.rfl

@[simp, grind =]
theorem rationalPointImage_self (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    rationalPointImage K K X = PaperLib.AlgebraicGeometry.rationalPointSet K X := by
  rw [rationalPointImage_def, PaperLib.AlgebraicGeometry.rationalPointSet_def]

/-- Monotonicity of `rationalPointImage` along any $K$-algebra homomorphism of fields
`φ : L →ₐ[K] L'`. -/
theorem rationalPointImage_subset_of_algHom {K L L' : Type u} [Field K] [Field L] [Algebra K L]
    [Field L'] [Algebra K L'] {X : Scheme.{u}} [X.Over (Spec (.of K))] (φ : L →ₐ[K] L') :
    rationalPointImage K L X ⊆ rationalPointImage K L' X := by
  rintro x ⟨p, rfl⟩
  refine ⟨p.extendScalars φ, ?_⟩
  have h0 : (p.extendScalars φ).hom (IsLocalRing.closedPoint L') =
      ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ p.hom) : Spec (.of L') ⟶ X)
        (IsLocalRing.closedPoint L') :=
    congrArg (fun m : Spec (.of L') ⟶ X ↦ m (IsLocalRing.closedPoint L'))
      (Scheme.Hom.RationalPoint.extendScalars_hom φ p)
  have h1 : ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ p.hom) : Spec (.of L') ⟶ X)
      (IsLocalRing.closedPoint L') =
      p.hom ((Spec.map (CommRingCat.ofHom φ.toRingHom)) (IsLocalRing.closedPoint L')) :=
    Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom φ.toRingHom)) p.hom _
  exact h0.trans (h1.trans (congrArg p.hom (Subsingleton.elim _ _)))

/-- Covariant pushforward of `rationalPointImage` along any $K$-morphism `f : Y ⟶ X`. -/
theorem image_rationalPointImage_subset {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K)) :
    f '' rationalPointImage K L Y ⊆ rationalPointImage K L X := by
  rintro x ⟨y, ⟨p, rfl⟩, rfl⟩
  refine ⟨Scheme.Hom.RationalPoint.map hf p, ?_⟩
  have h0 : (Scheme.Hom.RationalPoint.map hf p).hom (IsLocalRing.closedPoint L) =
      (p.hom ≫ f) (IsLocalRing.closedPoint L) :=
    congrArg (fun m : Spec (.of L) ⟶ X ↦ m (IsLocalRing.closedPoint L))
      (Scheme.Hom.RationalPoint.map_hom hf p)
  exact h0.trans (Scheme.Hom.comp_apply p.hom f _)

/-- A $K$-scheme $X$ is **potentially dense** over $K$ if there exists a finite field extension
$L / K$ whose $L$-rational points have Zariski-dense image in $X$. -/
def Scheme.IsPotentiallyDense (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
    Module.Finite K L ∧ Dense (rationalPointImage K L X)

theorem Scheme.isPotentiallyDense_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.IsPotentiallyDense K =
      (∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧ Dense (rationalPointImage K L X)) := by
  rw [Scheme.IsPotentiallyDense]

@[grind =]
theorem Scheme.isPotentiallyDense_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.IsPotentiallyDense K ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧ Dense (rationalPointImage K L X) :=
  Iff.rfl

/-- Any finite extension `L / K` with Zariski-dense `rationalPointImage K L X` witnesses potential
density of `X` over `K`. -/
theorem Scheme.isPotentiallyDense_of_dense_rationalPointImage {K L : Type u} [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hd : Dense (rationalPointImage K L X)) :
    X.IsPotentiallyDense K :=
  ⟨L, inferInstance, inferInstance, inferInstance, hd⟩

/-- If the $K$-rational points of `X` are already Zariski dense in `X`, then `X` is potentially
dense over `K`. -/
theorem Scheme.isPotentiallyDense_of_dense_rationalPointSet {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hd : Dense (PaperLib.AlgebraicGeometry.rationalPointSet K X)) :
    X.IsPotentiallyDense K :=
  isPotentiallyDense_of_dense_rationalPointImage (L := K)
    ((rationalPointImage_self K X).symm ▸ hd)

/-- Bridge to `NotZariskiDenseRationalPoints`: if `¬ NotZariskiDenseRationalPoints K X`, then
`X` is potentially dense over `K`. -/
theorem Scheme.isPotentiallyDense_of_not_notZariskiDenseRationalPoints {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (h : ¬ PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints K X) :
    X.IsPotentiallyDense K := by
  apply isPotentiallyDense_of_dense_rationalPointSet
  rw [dense_iff_closure_eq]
  by_contra hne
  exact h
    ((PaperLib.AlgebraicGeometry.notZariskiDenseRationalPoints_iff_closure_ne_univ K X).mpr hne)

/-- If for every finite extension `L / K` the image of $L$-rational points fails to be dense in `X`,
then `X` is not potentially dense over `K`. -/
theorem Scheme.not_isPotentiallyDense_of_forall_not_dense {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
      ¬ Dense (rationalPointImage K L X)) :
    ¬ X.IsPotentiallyDense K := by
  rintro ⟨L, _, _, _, hd⟩
  exact h L hd

/-! ### 2. Dominance invariance, partial maps, and Chevalley--Weil ascent -/

/-- Pushforward of Zariski density of `rationalPointImage` along a dominant $K$-morphism. -/
theorem dense_rationalPointImage_of_dominant {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (hdom : Dense (Set.range f)) (hd : Dense (rationalPointImage K L Y)) :
    Dense (rationalPointImage K L X) :=
  (DenseRange.dense_image hdom f.continuous hd).mono (image_rationalPointImage_subset f hf)

/-- Potential density is preserved under dominant $K$-morphisms. -/
theorem Scheme.isPotentiallyDense_of_dominant {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (hdom : Dense (Set.range f)) (hY : Y.IsPotentiallyDense K) :
    X.IsPotentiallyDense K := by
  rcases hY with ⟨L, _, _, _, hd⟩
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    dense_rationalPointImage_of_dominant f hf hdom hd⟩

/-- Potential density is invariant under $K$-scheme isomorphisms. -/
theorem Scheme.isPotentiallyDense_iff_of_iso {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (e : Y ≅ X) (he : e.hom ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K)) :
    Y.IsPotentiallyDense K ↔ X.IsPotentiallyDense K :=
  ⟨Scheme.isPotentiallyDense_of_dominant e.hom he
      (by
        have hsurj : Function.Surjective e.hom := e.hom.homeomorph.surjective
        rw [Set.range_eq_univ.mpr hsurj]; exact dense_univ),
    Scheme.isPotentiallyDense_of_dominant e.inv ((Iso.inv_comp_eq e).mpr he.symm)
      (by
        have hsurj : Function.Surjective e.inv := e.inv.homeomorph.surjective
        rw [Set.range_eq_univ.mpr hsurj]; exact dense_univ)⟩

/-- Pushforward of Zariski density of `rationalPointImage` along a dominant $K$-rational map
(a $K$-morphism defined on an open subscheme `U` of `Y`). -/
theorem dense_rationalPointImage_of_dominant_opens {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (U : Y.Opens) (f : (U : Scheme) ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (Y ↘ Spec (.of K)))
    (hdom : Dense (Set.range f)) (hd : Dense (rationalPointImage K L Y)) :
    Dense (rationalPointImage K L X) := by
  have hpre : Dense (U.ι ⁻¹' rationalPointImage K L Y) :=
    hd.preimage U.ι.isOpenEmbedding.isOpenMap
  have hsub : f '' (U.ι ⁻¹' rationalPointImage K L Y) ⊆ rationalPointImage K L X := by
    rintro x ⟨u, ⟨p, hp⟩, rfl⟩
    have hmem : p.hom (IsLocalRing.closedPoint L) ∈ Set.range U.ι := ⟨u, hp.symm⟩
    obtain ⟨q, hq⟩ := (Scheme.Hom.exists_lift_of_isPreimmersion U.ι p.hom).mpr hmem
    have hqu : q (IsLocalRing.closedPoint L) = u := by
      apply U.ι.isOpenEmbedding.injective
      have hcomp : (q ≫ U.ι) (IsLocalRing.closedPoint L) = U.ι (q (IsLocalRing.closedPoint L)) :=
        Scheme.Hom.comp_apply q U.ι _
      exact hcomp.symm.trans ((congrArg (fun m : Spec (.of L) ⟶ Y ↦
        m (IsLocalRing.closedPoint L)) hq).trans hp)
    refine ⟨Scheme.Hom.RationalPoint.mk (q ≫ f) ?_, ?_⟩
    · rw [Category.assoc, hf, ← Category.assoc, hq, p.comp_eq]
    · exact (Scheme.Hom.comp_apply q f _).trans (congrArg f hqu)
  exact (DenseRange.dense_image hdom f.continuous hpre).mono hsub

/-- Potential density is preserved under dominant $K$-rational (partial) maps defined on an open
subscheme `U` of `Y` (the hypothesis `Dense (U : Set Y)` is even unnecessary for density in `U`,
since `U.ι` is open). -/
theorem Scheme.isPotentiallyDense_of_dominant_opens {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (U : Y.Opens) (f : (U : Scheme) ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (Y ↘ Spec (.of K)))
    (hdom : Dense (Set.range f)) (hY : Y.IsPotentiallyDense K) :
    X.IsPotentiallyDense K := by
  rcases hY with ⟨L, _, _, _, hd⟩
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    dense_rationalPointImage_of_dominant_opens U f hf hdom hd⟩

/-- Contrapositive obstruction for dominant $K$-morphisms: if `X` is not potentially dense over
`K`, then neither is any $K$-scheme `Y` mapping dominantly to `X`. -/
theorem Scheme.not_isPotentiallyDense_of_dominant_of_not {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (hdom : Dense (Set.range f)) (hX : ¬ X.IsPotentiallyDense K) :
    ¬ Y.IsPotentiallyDense K :=
  fun hY ↦ hX (Scheme.isPotentiallyDense_of_dominant f hf hdom hY)

/-- Contrapositive obstruction for dominant $K$-rational (partial) maps: if `X` is not potentially
dense over `K`, then neither is any $K$-scheme `Y` admitting a dominant $K$-morphism from an open
subscheme `U` of `Y` into `X`. -/
theorem Scheme.not_isPotentiallyDense_of_dominant_opens_of_not {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (U : Y.Opens) (f : (U : Scheme) ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (Y ↘ Spec (.of K)))
    (hdom : Dense (Set.range f)) (hX : ¬ X.IsPotentiallyDense K) :
    ¬ Y.IsPotentiallyDense K :=
  fun hY ↦ hX (Scheme.isPotentiallyDense_of_dominant_opens U f hf hdom hY)

/-- **Chevalley--Weil finite-extension ascent of potential density**: if `π : X ⟶ Y` is an open
morphism of $K$-schemes such that for every finite extension `L / K` there exists a finite
extension `M / K` lifting all `L`-rational point fibers of `π` into `rationalPointImage K M X`,
then potential density of `Y` ascends to `X`. -/
theorem Scheme.isPotentiallyDense_of_chevalleyWeil {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (π : X ⟶ Y) (hopen : IsOpenMap π)
    (hcw : ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
      ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : Module.Finite K M),
        π ⁻¹' rationalPointImage K L Y ⊆ rationalPointImage K M X)
    (hY : Y.IsPotentiallyDense K) :
    X.IsPotentiallyDense K := by
  rcases hY with ⟨L, _, _, _, hd⟩
  obtain ⟨M, _, _, _, hsub⟩ := hcw L
  exact ⟨M, inferInstance, inferInstance, inferInstance, (hd.preimage hopen).mono hsub⟩

end PotentialDensity

/-! ### 3. Scheme endomorphism orbits, invariant fibrations, and Picard obstructions -/

section EndomorphismOrbits

namespace Scheme.Hom

/-- The forward orbit `{f^[n] x | n : ℕ}` of a point `x : X` under a scheme endomorphism
`f : X ⟶ X`. -/
def pointOrbit {X : Scheme.{u}} (f : X ⟶ X) (x : X) : Set X :=
  Set.range fun n : ℕ ↦ (f : X → X)^[n] x

theorem pointOrbit_def {X : Scheme.{u}} (f : X ⟶ X) (x : X) :
    pointOrbit f x = Set.range fun n : ℕ ↦ (f : X → X)^[n] x := by
  rw [pointOrbit]

@[simp, grind =]
theorem mem_pointOrbit_iff {X : Scheme.{u}} {f : X ⟶ X} {x y : X} :
    y ∈ pointOrbit f x ↔ ∃ n : ℕ, (f : X → X)^[n] x = y :=
  Iff.rfl

/-- A point belongs to its own forward orbit. -/
theorem self_mem_pointOrbit {X : Scheme.{u}} (f : X ⟶ X) (x : X) :
    x ∈ pointOrbit f x :=
  ⟨0, rfl⟩

/-- The topological image of the forward orbit of an $L$-rational point `p` under a $K$-endomorphism
`f : X ⟶ X` (`hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K)`). -/
noncomputable def RationalPoint.orbitImage {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L) : Set X :=
  Set.range fun n : ℕ ↦
    (((RationalPoint.map hf (L := L))^[n]) p).hom (IsLocalRing.closedPoint L)

theorem RationalPoint.orbitImage_def {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L) :
    RationalPoint.orbitImage f hf p =
      Set.range fun n : ℕ ↦
        (((RationalPoint.map hf (L := L))^[n]) p).hom (IsLocalRing.closedPoint L) := by
  rw [RationalPoint.orbitImage]

private lemma iterate_rationalPointMap_closedPoint {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L) (n : ℕ) :
    (((RationalPoint.map hf (L := L))^[n]) p).hom (IsLocalRing.closedPoint L) =
      (f : X → X)^[n] (p.hom (IsLocalRing.closedPoint L)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', RationalPoint.map_hom]
    exact (Scheme.Hom.comp_apply (((RationalPoint.map hf (L := L))^[m]) p).hom f _).trans
      (congrArg f ih)

@[simp, grind =]
theorem RationalPoint.orbitImage_eq_pointOrbit {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L) :
    RationalPoint.orbitImage f hf p = pointOrbit f (p.hom (IsLocalRing.closedPoint L)) := by
  ext x
  simp only [orbitImage_def, pointOrbit_def, Set.mem_range,
    iterate_rationalPointMap_closedPoint]

/-- Every point in the forward orbit of an $L$-rational point lies in `rationalPointImage K L X`. -/
theorem RationalPoint.orbitImage_subset_rationalPointImage {K L : Type u} [Field K] [Field L]
    [Algebra K L] {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L) :
    RationalPoint.orbitImage f hf p ⊆ rationalPointImage K L X := by
  rintro x ⟨n, rfl⟩
  exact ⟨((RationalPoint.map hf (L := L))^[n]) p, rfl⟩

/-- If an $L$-rational point over a finite extension `L / K` has a Zariski-dense forward orbit
under a $K$-endomorphism `f : X ⟶ X`, then `X` is potentially dense over `K`. -/
theorem _root_.AlgebraicGeometry.Scheme.isPotentiallyDense_of_dense_rationalPoint_orbit
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {f : X ⟶ X}
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (p : (X ↘ Spec (.of K)).RationalPoint L)
    (hd : Dense (pointOrbit f (p.hom (IsLocalRing.closedPoint L)))) :
    X.IsPotentiallyDense K := by
  refine Scheme.isPotentiallyDense_of_dense_rationalPointImage (L := L) ?_
  rw [← RationalPoint.orbitImage_eq_pointOrbit f hf p] at hd
  exact hd.mono (RationalPoint.orbitImage_subset_rationalPointImage f hf p)

private lemma pow_end_asHom_apply {X : Scheme.{u}} (f : X ⟶ X) (k : ℕ) (x : X) :
    ((End.of f ^ k).asHom : X ⟶ X) x = (f : X → X)^[k] x := by
  induction k with
  | zero =>
    rw [pow_zero, End.one_asHom, Function.iterate_zero_apply]
    rfl
  | succ m ih =>
    rw [pow_succ', End.mul_asHom, Function.iterate_succ_apply']
    change ((((End.of f ^ m).asHom : X ⟶ X) ≫ f) x) = f ((f : X → X)^[m] x)
    rw [Scheme.Hom.comp_apply, ih]

/-- If the forward orbit of `x` under a morphism `g` satisfying `g y = f^[k] y` is dense,
then the forward orbit of `x` under `f` is dense. -/
theorem dense_pointOrbit_of_dense_iterate {X : Scheme.{u}} {f g : X ⟶ X} {k : ℕ} {x : X}
    (hg : ∀ y : X, g y = (f : X → X)^[k] y) (hd : Dense (pointOrbit g x)) :
    Dense (pointOrbit f x) := by
  have hsub : pointOrbit g x ⊆ pointOrbit f x := by
    rintro _ ⟨n, rfl⟩
    refine ⟨k * n, ?_⟩
    change (f : X → X)^[k * n] x = (g : X → X)^[n] x
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', hg, ← ih, ← Function.iterate_add_apply,
        Nat.mul_succ, add_comm]
  exact hd.mono hsub

/-- If the forward orbit of `x` under `((End.of f) ^ k).asHom` is dense, then the forward orbit of
`x` under `f` is dense. -/
theorem dense_pointOrbit_of_dense_pow_end {X : Scheme.{u}} {f : X ⟶ X} {k : ℕ} {x : X}
    (hd : Dense (pointOrbit ((End.of f ^ k).asHom) x)) :
    Dense (pointOrbit f x) :=
  dense_pointOrbit_of_dense_iterate (pow_end_asHom_apply f k) hd

/-- **Invariant fibration obstruction to dense orbits**: if `g : X ⟶ T` is an `f`-invariant
morphism (`f ≫ g = g`), `{g x}` is closed in `T`, and `g` is non-constant (`∃ y, g y ≠ g x`),
then `pointOrbit f x` is not Zariski dense in `X`. -/
theorem not_dense_pointOrbit_of_invariant_morphism {X T : Scheme.{u}} {f : X ⟶ X}
    (g : X ⟶ T) (hinv : f ≫ g = g) {x : X} (hcl : IsClosed ({g x} : Set T))
    (hne : ∃ y : X, g y ≠ g x) :
    ¬ Dense (pointOrbit f x) := by
  intro hd
  have hsub : pointOrbit f x ⊆ g ⁻¹' ({g x} : Set T) := by
    rintro _ ⟨n, rfl⟩
    change g ((f : X → X)^[n] x) = g x
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← Scheme.Hom.comp_apply, hinv, ih]
  have hclosed : IsClosed (g ⁻¹' ({g x} : Set T)) := hcl.preimage g.continuous
  have huniv : g ⁻¹' ({g x} : Set T) = Set.univ :=
    Set.eq_univ_of_univ_subset (hd.closure_eq ▸ closure_minimal hsub hclosed)
  obtain ⟨y, hy⟩ := hne
  have hy_mem : y ∈ g ⁻¹' ({g x} : Set T) := huniv.symm ▸ Set.mem_univ y
  exact hy (Set.mem_singleton_iff.mp hy_mem)

/-- Identity sharpness obstruction: on any nontrivial scheme `X`, no point `x` with closed singleton
`{x}` has a dense forward orbit under `𝟙 X`. -/
theorem not_dense_pointOrbit_id_of_nontrivial {X : Scheme.{u}} [Nontrivial X] {x : X}
    (hcl : IsClosed ({x} : Set X)) :
    ¬ Dense (pointOrbit (𝟙 X) x) := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact not_dense_pointOrbit_of_invariant_morphism (𝟙 X) (Category.id_comp (𝟙 X)) hcl ⟨y, hy⟩

/-- Any line-bundle class pulled back along an `f`-invariant morphism `g : X ⟶ T` (`f ≫ g = g`) is
fixed by `LineBundleClass.pullback f`. -/
theorem pullback_eq_of_invariant_morphism {X T : Scheme.{u}} {f : X ⟶ X} (g : X ⟶ T)
    (hinv : f ≫ g = g) (b : LineBundleClass T) :
    LineBundleClass.pullback f (LineBundleClass.pullback g b) = LineBundleClass.pullback g b := by
  rw [LineBundleClass.pullback_comp, hinv]

/-- **Picard obstruction for strictly polarized endomorphisms**: if `f` is strictly `q`-polarized
(`2 ≤ q`) with respect to `a`, `a.IsBig k d` (`1 ≤ d`), and `1 ≤ m`, then `f^*(a ^ m) ≠ a ^ m`. -/
theorem IsStrictlyPolarized.pullback_pow_ne_self_of_isBig {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {f : X ⟶ X} {a : LineBundleClass X} {q d m : ℕ}
    (hd : 1 ≤ d) (hf : f.IsStrictlyPolarized a q)
    (hbig : PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d a) (hm : 1 ≤ m) :
    LineBundleClass.pullback f (a ^ m) ≠ a ^ m := by
  intro heq
  rw [← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
    hf.pullback_eq, ← pow_mul] at heq
  have hfin : IsOfFinOrder a := by
    rw [isOfFinOrder_iff_pow_eq_one]
    have hlt : m < q * m := by nlinarith [hf.two_le]
    refine ⟨q * m - m, Nat.sub_pos_of_lt hlt, ?_⟩
    apply mul_right_cancel (b := a ^ m)
    rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
  exact LineBundleClass.IsBig.not_isOfFinOrder hd hbig hfin

/-- Consequently, under the hypotheses of `pullback_pow_ne_self_of_isBig`, no positive power
`a ^ m` (`1 ≤ m`) of the polarization class can be pulled back from an `f`-invariant morphism
`g : X ⟶ T`. -/
theorem IsStrictlyPolarized.not_exists_invariant_pullback_pow_of_isBig {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {f : X ⟶ X} {a : LineBundleClass X} {q d m : ℕ}
    (hd : 1 ≤ d) (hf : f.IsStrictlyPolarized a q)
    (hbig : PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d a) (hm : 1 ≤ m) :
    ¬ ∃ (T : Scheme.{u}) (g : X ⟶ T) (b : LineBundleClass T),
      f ≫ g = g ∧ LineBundleClass.pullback g b = a ^ m := by
  rintro ⟨T, g, b, hinv, hgb⟩
  apply hf.pullback_pow_ne_self_of_isBig hd hbig hm
  rw [← hgb, pullback_eq_of_invariant_morphism g hinv b]

end Scheme.Hom

end EndomorphismOrbits

/-! ### 4. Canonical open orbit-closure conjectures (`Prop`, per `PaperLib/CONJECTURES.md`) -/

section OpenConjectures

/-- Predicate asserting that no positive iterate `((End.of f) ^ k).asHom` (`1 ≤ k`) of a
$K$-endomorphism `f : X ⟶ X` preserves a nontrivial $K$-rational fibration: for every $k \ge 1$,
every $K$-scheme $T$, every dense open subscheme $U \subseteq X$, and every $K$-morphism
$g : U \to T$ invariant under `((End.of f) ^ k).asHom` on every open $V \subseteq U \cap
(f^k)^{-1}(U)$ (i.e. `(X.homOfLE hVf ≫ (((End.of f ^ k).asHom) ∣_ U)) ≫ g = X.homOfLE hVU ≫ g`),
the underlying map of $g$ is constant on $U$. -/
def HasNoInvariantRationalFibration (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (T : Scheme.{u}) [T.Over (Spec (.of K))] (U : X.Opens), Dense (U : Set X) →
      ∀ (g : (U : Scheme) ⟶ T), g ≫ (T ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
        (∀ (V : X.Opens) (hVU : V ≤ U) (hVf : V ≤ (((End.of f ^ k).asHom) ⁻¹ᵁ U)),
          (X.homOfLE hVf ≫ (((End.of f ^ k).asHom) ∣_ U)) ≫ g = X.homOfLE hVU ≫ g) →
        ∀ u₁ u₂ : (U : Scheme), g u₁ = g u₂

theorem hasNoInvariantRationalFibration_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) :
    HasNoInvariantRationalFibration K X f =
      (∀ (k : ℕ), 1 ≤ k →
        ∀ (T : Scheme.{u}) [T.Over (Spec (.of K))] (U : X.Opens), Dense (U : Set X) →
          ∀ (g : (U : Scheme) ⟶ T), g ≫ (T ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
            (∀ (V : X.Opens) (hVU : V ≤ U) (hVf : V ≤ (((End.of f ^ k).asHom) ⁻¹ᵁ U)),
              (X.homOfLE hVf ≫ (((End.of f ^ k).asHom) ∣_ U)) ≫ g = X.homOfLE hVU ≫ g) →
            ∀ u₁ u₂ : (U : Scheme), g u₁ = g u₂) := by
  rw [HasNoInvariantRationalFibration]

@[grind =]
theorem hasNoInvariantRationalFibration_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) :
    HasNoInvariantRationalFibration K X f ↔
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (T : Scheme.{u}) [T.Over (Spec (.of K))] (U : X.Opens), Dense (U : Set X) →
          ∀ (g : (U : Scheme) ⟶ T), g ≫ (T ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
            (∀ (V : X.Opens) (hVU : V ≤ U) (hVf : V ≤ (((End.of f ^ k).asHom) ⁻¹ᵁ U)),
              (X.homOfLE hVf ≫ (((End.of f ^ k).asHom) ∣_ U)) ≫ g = X.homOfLE hVU ≫ g) →
            ∀ u₁ u₂ : (U : Scheme), g u₁ = g u₂ :=
  Iff.rfl

/-- Object-wise **Medvedev--Scanlon / Amerik--Campana Orbit-Closure Conjecture** ((Lean with
standard axioms) `Prop`,
per `PaperLib/CONJECTURES.md`): for a $K$-scheme $X$ and a $K$-endomorphism $f : X \to X$, if
no positive iterate of $f$ preserves a nontrivial $K$-rational fibration, then there exist a finite
extension $L / K$ and an $L$-rational point $p \in X(L)$ whose forward $f$-orbit is Zariski dense
in $X$. -/
def OrbitClosureConjectureFor (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) : Prop :=
  f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
    HasNoInvariantRationalFibration K X f →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧
          ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
            Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))

theorem orbitClosureConjectureFor_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) :
    OrbitClosureConjectureFor K X f =
      (f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
        HasNoInvariantRationalFibration K X f →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
                Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))) := by
  rw [OrbitClosureConjectureFor]

@[grind =]
theorem orbitClosureConjectureFor_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : X ⟶ X) :
    OrbitClosureConjectureFor K X f ↔
      (f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
        HasNoInvariantRationalFibration K X f →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
                Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))) :=
  Iff.rfl

/-- Object-wise **Zhang Dynamical Potential-Density / Dense-Orbit Conjecture** ((Lean with standard
axioms) `Prop`,
per `PaperLib/CONJECTURES.md`): for a $K$-scheme $X$ and a strictly $q$-polarized
$K$-endomorphism $f : X \to X$ with respect to an ample class $a \in \mathrm{Pic}(X)$, there exist
a finite extension $L / K$ and an $L$-rational point $p \in X(L)$ whose forward $f$-orbit is
Zariski dense in $X$. -/
def ZhangConjectureFor (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) : Prop :=
  f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
    f.IsStrictlyPolarized a q →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧
          ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
            Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))

theorem zhangConjectureFor_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) :
    ZhangConjectureFor K X f a q =
      (f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
        f.IsStrictlyPolarized a q →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
                Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))) := by
  rw [ZhangConjectureFor]

@[grind =]
theorem zhangConjectureFor_iff (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (f : X ⟶ X) (a : LineBundleClass X) (q : ℕ) :
    ZhangConjectureFor K X f a q ↔
      (f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) →
        f.IsStrictlyPolarized a q →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
                Dense (Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)))) :=
  Iff.rfl

/-- Conditional implication: if `ZhangConjectureFor K X f a q` holds for a strictly polarized
$K$-endomorphism $f : X \to X$, then $X$ is potentially dense over $K$. -/
theorem ZhangConjectureFor.isPotentiallyDense {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hz : ZhangConjectureFor K X f a q)
    (hf : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K))
    (hpol : f.IsStrictlyPolarized a q) :
    X.IsPotentiallyDense K := by
  obtain ⟨L, _, _, _, p, hd⟩ := hz hf hpol
  exact Scheme.isPotentiallyDense_of_dense_rationalPoint_orbit hf p hd

/-- Conditional implication: `OrbitClosureConjectureFor K X f` implies
`ZhangConjectureFor K X f a q` whenever `f` preserves no nontrivial $K$-rational fibration. -/
theorem OrbitClosureConjectureFor.zhangConjectureFor {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : X ⟶ X} {a : LineBundleClass X} {q : ℕ}
    (hoc : OrbitClosureConjectureFor K X f)
    (hfib : HasNoInvariantRationalFibration K X f) :
    ZhangConjectureFor K X f a q :=
  fun hf _ ↦ hoc hf hfib

/-- General object-wise **Amerik--Campana Orbit-Closure Conjecture** with relative dimension $d$
((under standard Lean axioms) `Prop`, per `PaperLib/CONJECTURES.md`): for a $K$-scheme $X$, a
$K$-rational
self-map represented by a $K$-morphism $f : U \to X$ on a dense open $U \subseteq X$, and a target
relative dimension $d \in \mathbb{N}$ (the relative dimension of the Amerik--Campana invariant
fibration $g : X \dasharrow T$), there exist a finite extension $L / K$ and an $L$-rational point
$p \in X(L)$ whose well-defined forward $f$-orbit in $U$ has Zariski closure of topological Krull
dimension at least $d$. -/
def RelativeOrbitClosureConjectureFor (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (U : X.Opens) (f : (U : Scheme) ⟶ X) (d : ℕ) : Prop :=
  Dense (U : Set X) →
    f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧
          ∃ (p : (X ↘ Spec (.of K)).RationalPoint L) (orbit : ℕ → (U : Scheme)),
            U.ι (orbit 0) = p.hom (IsLocalRing.closedPoint L) ∧
            (∀ n : ℕ, U.ι (orbit (n + 1)) = f (orbit n)) ∧
            (d : WithBot ℕ∞) ≤
              topologicalKrullDim (closure (Set.range fun n ↦ U.ι (orbit n)))

/-- Explicit unfolding equation for `RelativeOrbitClosureConjectureFor`. -/
theorem relativeOrbitClosureConjectureFor_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (U : X.Opens) (f : (U : Scheme) ⟶ X) (d : ℕ) :
    RelativeOrbitClosureConjectureFor K X U f d =
      (Dense (U : Set X) →
        f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ (p : (X ↘ Spec (.of K)).RationalPoint L) (orbit : ℕ → (U : Scheme)),
                U.ι (orbit 0) = p.hom (IsLocalRing.closedPoint L) ∧
                (∀ n : ℕ, U.ι (orbit (n + 1)) = f (orbit n)) ∧
                (d : WithBot ℕ∞) ≤
                  topologicalKrullDim (closure (Set.range fun n ↦ U.ι (orbit n)))) := by
  rw [RelativeOrbitClosureConjectureFor]

@[grind =]
theorem relativeOrbitClosureConjectureFor_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (U : X.Opens) (f : (U : Scheme) ⟶ X) (d : ℕ) :
    RelativeOrbitClosureConjectureFor K X U f d ↔
      (Dense (U : Set X) →
        f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K)) →
          ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
            Module.Finite K L ∧
              ∃ (p : (X ↘ Spec (.of K)).RationalPoint L) (orbit : ℕ → (U : Scheme)),
                U.ι (orbit 0) = p.hom (IsLocalRing.closedPoint L) ∧
                (∀ n : ℕ, U.ι (orbit (n + 1)) = f (orbit n)) ∧
                (d : WithBot ℕ∞) ≤
                  topologicalKrullDim (closure (Set.range fun n ↦ U.ι (orbit n)))) :=
  Iff.rfl

/-- Conditional implication: for a regular $K$-endomorphism $f : X \to X$ with no nontrivial
$K$-rational invariant fibration, `OrbitClosureConjectureFor K X f` implies
`RelativeOrbitClosureConjectureFor K X ⊤ ((⊤ : X.Opens).ι ≫ f) d` for every
$d \le \mathrm{dim}(X)$. -/
theorem OrbitClosureConjectureFor.relativeOrbitClosureConjectureFor {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {f : X ⟶ X} {d : ℕ}
    (hoc : OrbitClosureConjectureFor K X f)
    (hfib : HasNoInvariantRationalFibration K X f)
    (hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    RelativeOrbitClosureConjectureFor K X ⊤ ((⊤ : X.Opens).ι ≫ f) d := by
  intro _ hf
  have hfX : f ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K) := by
    calc f ≫ (X ↘ Spec (.of K))
        = (Scheme.topIso X).inv ≫ ((⊤ : X.Opens).ι ≫ f) ≫ (X ↘ Spec (.of K)) := by
          simp [← Category.assoc, Scheme.toIso_inv_ι]
      _ = (Scheme.topIso X).inv ≫ (⊤ : X.Opens).ι ≫ (X ↘ Spec (.of K)) := by rw [hf]
      _ = X ↘ Spec (.of K) := by rw [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]
  obtain ⟨L, _, _, hfin, p, hd⟩ := hoc hfX hfib
  have hcancel : ∀ y : X, (⊤ : X.Opens).ι ((Scheme.topIso X).inv y) = y := fun y ↦ by
    change ((Scheme.topIso X).inv ≫ (⊤ : X.Opens).ι) y = y
    simp [Scheme.toIso_inv_ι]
  refine ⟨L, inferInstance, inferInstance, hfin, p,
    fun n ↦ (Scheme.topIso X).inv ((f : X → X)^[n] (p.hom (IsLocalRing.closedPoint L))),
    hcancel _, ?_, ?_⟩
  · intro n
    rw [hcancel, Function.iterate_succ_apply', Scheme.Hom.comp_apply, hcancel]
  · have hrange : (Set.range fun n : ℕ ↦
        (⊤ : X.Opens).ι ((Scheme.topIso X).inv
          ((f : X → X)^[n] (p.hom (IsLocalRing.closedPoint L))))) =
        Scheme.Hom.pointOrbit f (p.hom (IsLocalRing.closedPoint L)) := by
      ext y; simp only [Set.mem_range, Scheme.Hom.mem_pointOrbit_iff, hcancel]
    rw [hrange, hd.closure_eq]
    have heq : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
    exact hdim.trans_eq heq.symm

end OpenConjectures

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

private lemma exists_algHom_of_dense_rationalPointImage_spec {K L A : Type u} [Field K] [Field L]
    [Algebra K L] [CommRing A] [Nontrivial A] [Algebra K A]
    (hd : Dense (rationalPointImage K L (Spec (.of A)))) :
    Nonempty (A →ₐ[K] L) := by
  have hne : Nonempty (Spec (.of A)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨_, hy⟩ := hd.nonempty
  obtain ⟨p, -⟩ := mem_rationalPointImage_iff.mp hy
  have hhom : (Spec (.of A) ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    rw [specOverSpec_over]
  exact ⟨Scheme.Hom.rationalPointSpecEquivAlgHom
    (Scheme.Hom.RationalPoint.mk p.hom (hhom ▸ p.comp_eq))⟩

/-- Positive `[Nontrivial]` witness: over every infinite field $K$, the projective line
$\mathbb{P}^1_K$ is potentially dense over $K$ (indeed its $K$-rational points are already
Zariski dense). -/
theorem isPotentiallyDense_projectiveLine (K : Type u) [Field K] [Infinite K] :
    (projectiveLine K).IsPotentiallyDense K :=
  Scheme.isPotentiallyDense_of_not_notZariskiDenseRationalPoints
    (PaperLib.AlgebraicGeometry.not_notZariskiDenseRationalPoints_projectiveLine K)

/-- Over $\mathbb{Q}$, the affine scheme $\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$ has empty
$\mathbb{Q}$-rational point set, so `rationalPointSet ℚ` is **not** Zariski dense. -/
theorem not_dense_rationalPointSet_spec_adjoinRoot_sq_add_one :
    ¬ Dense (PaperLib.AlgebraicGeometry.rationalPointSet ℚ
      (Spec (.of (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ))))) := by
  intro hd
  rw [← rationalPointImage_self] at hd
  obtain ⟨φ⟩ := exists_algHom_of_dense_rationalPointImage_spec hd
  have h0 : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ^ 2 + 1 = 0 := by
    have ha := (AdjoinRoot.aeval_eq (Polynomial.X ^ 2 + 1 : Polynomial ℚ)).trans AdjoinRoot.mk_self
    simpa [map_add, map_pow, Polynomial.aeval_X, map_one] using ha
  have hroot : (φ (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ))) ^ 2 + 1 = 0 := by
    simpa [map_add, map_pow, map_one, map_zero] using congrArg φ h0
  linarith [sq_nonneg (φ (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)))]

/-- Strict separation between Zariski density and potential density: over $\mathbb{Q}$, the
nonempty affine scheme $\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$ has no $\mathbb{Q}$-rational
points, yet **is** potentially dense over $\mathbb{Q}$ (witnessed by the degree-$2$ extension
$L = \mathbb{Q}[X]/(X^2 + 1)$). -/
theorem isPotentiallyDense_spec_adjoinRoot_sq_add_one :
    (Spec (.of (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)))).IsPotentiallyDense ℚ := by
  let L := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
  have hne0 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
  have : Module.Finite ℚ L := Module.Finite.of_basis (AdjoinRoot.powerBasis hne0).basis
  refine Scheme.isPotentiallyDense_of_dense_rationalPointImage (L := L) ?_
  refine dense_univ.mono fun _ _ ↦ ?_
  exact ⟨Scheme.Hom.RationalPoint.mk (𝟙 (Spec (.of L))) (by
    rw [Category.id_comp]; change (Spec (.of L) ↘ Spec (.of ℚ)) = _; rw [specOverSpec_over]),
    Subsingleton.elim _ _⟩

/-- Negative witness for potential density: over any field $K$, the nonempty $K$-scheme
$\mathrm{Spec}(K(X))$ (the generic point of $\mathbb{A}^1_K$) is **not** potentially dense over
$K$, because $K(X)$ contains the transcendental element $X$ and hence admits no $K$-algebra
homomorphism into any finite algebraic field extension $L / K$. -/
theorem not_isPotentiallyDense_spec_ratFunc (K : Type u) [Field K] :
    ¬ (Spec (.of (RatFunc K))).IsPotentiallyDense K := by
  apply Scheme.not_isPotentiallyDense_of_forall_not_dense
  intro L _ _ _ hd
  obtain ⟨φ⟩ := exists_algHom_of_dense_rationalPointImage_spec hd
  obtain ⟨f, hf_ne, hfeval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (φ RatFunc.X)
  have hfX : Polynomial.aeval (RatFunc.X : RatFunc K) f = 0 := by
    apply φ.injective
    change φ (Polynomial.aeval (RatFunc.X : RatFunc K) f) = φ 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply φ RatFunc.X f, hfeval]
  exact RatFunc.transcendental_X ⟨f, hf_ne, hfX⟩

end Witnesses

end AlgebraicGeometry
