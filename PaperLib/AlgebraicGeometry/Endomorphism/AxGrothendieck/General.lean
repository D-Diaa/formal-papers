module

public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Rigidity
public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Witnesses
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.AlgClosed
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# General-Base Ax–Grothendieck Theorem, Automorphism Upgrades, and Sharpness Counterexamples

This module establishes the scheme-theoretic Ax–Grothendieck theorem over an arbitrary base scheme
under universal injectivity (by base-changing to geometric points and applying
`ax_grothendieck_of_isAlgClosed`), derives flat, étale, and open-immersion automorphism upgrades,
and provides sharpness counterexamples showing the necessity of quasi-compactness, finite type,
and algebraic closure / universal injectivity.

## Main declarations

- `AlgebraicGeometry.surjective_of_universallyInjective_endomorphism`,
  `AlgebraicGeometry.surjective_endomorphism_of_universallyInjective`,
  `AlgebraicGeometry.surjective_of_mono_endomorphism`
- `AlgebraicGeometry.isIso_of_flat_of_mono_endomorphism`,
  `AlgebraicGeometry.isIso_of_etale_of_mono_endomorphism`,
  `AlgebraicGeometry.isIso_of_isOpenImmersion_endomorphism`,
  `AlgebraicGeometry.isIso_of_etale_of_injective_rationalPointMap`,
  `AlgebraicGeometry.isIso_of_etale_of_injOn_closedPoints`
- `AlgebraicGeometry.etale_mono_and_not_surjective_countableSpecShift`,
  `AlgebraicGeometry.isClosedImmersion_and_not_surjective_mvPolynomialShiftLeftHom`,
  `AlgebraicGeometry.ratAffineLineHom`, `AlgebraicGeometry.ratAffineLineCube`,
  `AlgebraicGeometry.injective_rationalPointMap_ratAffineLineCube`,
  `AlgebraicGeometry.not_surjective_rationalPointMap_ratAffineLineCube`,
  `AlgebraicGeometry.not_injective_ratAffineLineCube`
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology
open scoped Polynomial

universe u

namespace AlgebraicGeometry

/-! ### 1. Arbitrary Base Schemes under Universal Injectivity -/

section ArbitraryBase
/-- **Scheme-theoretic Ax–Grothendieck theorem over an arbitrary base scheme**: let $S$ be an
arbitrary scheme, let $\pi : X \to S$ be a quasi-compact morphism locally of finite type, and let
$f : X \to X$ be a universally injective $S$-endomorphism ($f \gg \pi = \pi$). Then $f$ is
surjective on all scheme points of $X$. -/
theorem surjective_of_universallyInjective_endomorphism
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [UniversallyInjective f] :
    Function.Surjective f := by
  intro y
  let s : S := π y; let K : Type u := AlgebraicClosure (S.residueField s)
  let g : Spec (.of K) ⟶ S := S.fromSpecAlgebraicClosure s
  let XK : Scheme.{u} := pullback π g
  let p₁ : XK ⟶ X := pullback.fst π g; let πK : XK ⟶ Spec (.of K) := pullback.snd π g
  have : CompactSpace XK := QuasiCompact.compactSpace_of_compactSpace πK
  let fK : XK ⟶ XK :=
    pullback.lift (p₁ ≫ f) πK (by rw [Category.assoc, hf, pullback.condition])
  have hfK_π : fK ≫ πK = πK := pullback.lift_snd _ _ _
  have hfK_p₁ : fK ≫ p₁ = p₁ ≫ f := pullback.lift_fst _ _ _
  have hp_sq : IsPullback fK p₁ p₁ f := IsPullback.of_isLimit <|
    PullbackCone.IsLimit.mk hfK_p₁
      (fun c ↦ pullback.lift c.snd (c.fst ≫ πK) (by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, c.condition,
          Category.assoc, hf]))
      (fun c ↦ pullback.hom_ext
        (by rw [Category.assoc, hfK_p₁, ← Category.assoc, pullback.lift_fst, c.condition])
        (by rw [Category.assoc, hfK_π, pullback.lift_snd]))
      (fun _ ↦ pullback.lift_fst _ _ _)
      (fun _ _ hm₁ hm₂ ↦ pullback.hom_ext
        (by rw [pullback.lift_fst]; exact hm₂)
        (by rw [pullback.lift_snd, ← hm₁, Category.assoc, hfK_π]))
  have : UniversallyInjective fK :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hp_sq.flip inferInstance
  have hsurj_K : Function.Surjective fK :=
    (ax_grothendieck_of_isAlgClosed πK hfK_π fun _ _ _ _ h ↦ fK.injective h).2.1
  obtain ⟨ptK⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hgpt : g ptK = s := by
    have hmem : g ptK ∈ Set.range g := ⟨ptK, rfl⟩
    rwa [S.range_fromSpecAlgebraicClosure s, Set.mem_singleton_iff] at hmem
  obtain ⟨z, hz_p₁, -⟩ := Scheme.Pullback.exists_preimage_pullback y ptK hgpt.symm
  obtain ⟨w, rfl⟩ := hsurj_K z
  exact ⟨p₁ w, by rw [← Scheme.Hom.comp_apply, ← hfK_p₁, Scheme.Hom.comp_apply, hz_p₁]⟩

/-- Bundled `AlgebraicGeometry.Surjective` form of
`surjective_of_universallyInjective_endomorphism`: a universally injective $S$-endomorphism of a
quasi-compact scheme locally of finite type over $S$ satisfies `Surjective f`. -/
theorem surjective_endomorphism_of_universallyInjective
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [UniversallyInjective f] :
    Surjective f :=
  ⟨surjective_of_universallyInjective_endomorphism π f hf⟩

/-- Any categorical monomorphism $f : X \to X$ over $S$ ($f \gg \pi = \pi$) of a quasi-compact
scheme locally of finite type over $S$ is surjective on all scheme points of $X$. -/
theorem surjective_of_mono_endomorphism
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [Mono f] :
    Function.Surjective f :=
  surjective_of_universallyInjective_endomorphism π f hf
end ArbitraryBase

/-! ### 2. Automorphism Upgrades -/

section AutomorphismUpgrades
/-- **Flat monomorphic endomorphism upgrade**: let $S$ be an arbitrary scheme, let $\pi : X \to S$
be a quasi-compact morphism locally of finite type, and let $f : X \to X$ be a categorical
monomorphism over $S$ ($f \gg \pi = \pi$) that is flat and locally of finite presentation. Then
$f : X \to X$ is an isomorphism of schemes. -/
theorem isIso_of_flat_of_mono_endomorphism
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [Mono f] [Flat f] [LocallyOfFinitePresentation f] :
    IsIso f := by
  have : IsOpenImmersion f := IsOpenImmersion.of_flat_of_mono f
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top f
    (TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr (surjective_of_mono_endomorphism π f hf)))

/-- **Étale monomorphic endomorphism upgrade**: let $S$ be an arbitrary scheme, let $\pi : X \to S$
be a quasi-compact morphism locally of finite type, and let $f : X \to X$ be an étale categorical
monomorphism over $S$ ($f \gg \pi = \pi$). Then $f : X \to X$ is an isomorphism of schemes. -/
theorem isIso_of_etale_of_mono_endomorphism
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [Mono f] [Etale f] :
    IsIso f := by
  have ⟨_, _, _⟩ := (Etale.iff_flat_and_formallyUnramified (f := f)).mp ‹Etale f›
  exact isIso_of_flat_of_mono_endomorphism π f hf

/-- **Open-immersion endomorphism upgrade**: let $S$ be an arbitrary scheme, let $\pi : X \to S$ be
a quasi-compact morphism locally of finite type, and let $f : X \to X$ be an open immersion over
$S$ ($f \gg \pi = \pi$). Then $f : X \to X$ is an isomorphism of schemes. -/
theorem isIso_of_isOpenImmersion_endomorphism
    {S X : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π) [IsOpenImmersion f] :
    IsIso f :=
  isIso_of_etale_of_mono_endomorphism π f hf

/-- **Étale rational-point-injective upgrade over an algebraically closed field**: over an
algebraically closed field $k$, if $\pi : X \to \mathrm{Spec}(k)$ is of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`) and $f : X \to X$ ($f \gg \pi = \pi$) is an étale
$k$-endomorphism injective on $k$-rational points, then $f : X \to X$ is an isomorphism of
schemes. -/
theorem isIso_of_etale_of_injective_rationalPointMap
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π) [Etale f]
    (hinj : Function.Injective (Scheme.Hom.RationalPoint.map hf (L := k))) :
    IsIso f := by
  have : UniversallyInjective f := universallyInjective_of_injective_rationalPointMap π hf hinj
  have : Surjective f := ⟨surjective_of_injective_rationalPointMap π hf hinj⟩
  exact isIso_of_etale_of_universallyInjective_of_surjective f

/-- **Étale closed-point-injective upgrade over an algebraically closed field**: over an
algebraically closed field $k$, if $\pi : X \to \mathrm{Spec}(k)$ is of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`) and $f : X \to X$ ($f \gg \pi = \pi$) is an étale
$k$-endomorphism injective on $\mathrm{closedPoints}(X)$, then $f : X \to X$ is an isomorphism of
schemes. -/
theorem isIso_of_etale_of_injOn_closedPoints
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [CompactSpace X] {f : X ⟶ X} (hf : f ≫ π = π) [Etale f]
    (hinj : (closedPoints X).InjOn f) :
    IsIso f :=
  isIso_of_etale_of_injective_rationalPointMap π hf
    ((injOn_closedPoints_iff_injective_rationalPointMap π hf).mp hinj)
end AutomorphismUpgrades

/-! ### 3. Sharpness Counterexamples -/

section SharpnessCounterexamples
/-- **Necessity of quasi-compactness**: over any nontrivial commutative ring $k$ (in particular
any algebraically closed field $k$), the successor shift `Scheme.countableSpecShift k` on the
countable coproduct $\coprod_{n \in \mathbb{N}} \mathrm{Spec}(k)$ (locally of finite type over
$\mathrm{Spec}(k)$ via `Scheme.countableSpecCoprodToSpec k`) is an étale monomorphism locally of
finite presentation, yet is not surjective on scheme points. -/
theorem etale_mono_and_not_surjective_countableSpecShift (k : Type u) [CommRing k] [Nontrivial k] :
    Etale (Scheme.countableSpecShift k) ∧ Mono (Scheme.countableSpecShift k) ∧
      LocallyOfFinitePresentation (Scheme.countableSpecShift k) ∧
      ¬ Function.Surjective (Scheme.countableSpecShift k) :=
  ⟨inferInstance, inferInstance, inferInstance, Scheme.not_surjective_countableSpecShift k⟩

/-- **Necessity of finite type**: over any nontrivial commutative ring $k$ (in particular any
algebraically closed field $k$), the left-shift morphism `Scheme.mvPolynomialShiftLeftHom k` on
the affine $k$-scheme $\mathrm{Spec}(k[X_0, X_1, \dots])$ is a closed immersion, universally
injective, and quasi-compact on an affine scheme, yet is not surjective on scheme points. -/
theorem isClosedImmersion_and_not_surjective_mvPolynomialShiftLeftHom
    (k : Type u) [CommRing k] [Nontrivial k] :
    IsClosedImmersion (Scheme.mvPolynomialShiftLeftHom k) ∧
      UniversallyInjective (Scheme.mvPolynomialShiftLeftHom k) ∧
      QuasiCompact (Scheme.mvPolynomialShiftLeftHom k) ∧
      IsAffine (Spec (.of (MvPolynomial ℕ k))) ∧
      ¬ Function.Surjective (Scheme.mvPolynomialShiftLeftHom k) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    Scheme.not_surjective_mvPolynomialShiftLeftHom k⟩

/-- Structure morphism $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}(\mathbb{Q}[X]) \to
\mathrm{Spec}(\mathbb{Q})$. -/
abbrev ratAffineLineHom : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- Explicit unfolding equation for `AlgebraicGeometry.ratAffineLineHom`. -/
theorem ratAffineLineHom_def :
    ratAffineLineHom = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) := rfl

/-- The cubing $\mathbb{Q}$-endomorphism $\mathbb{A}^1_{\mathbb{Q}} \to \mathbb{A}^1_{\mathbb{Q}}$
induced by $X \mapsto X^3$. -/
@[expose] def ratAffineLineCube : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X])).toRingHom)

/-- Explicit unfolding equation for `AlgebraicGeometry.ratAffineLineCube`. -/
theorem ratAffineLineCube_def :
    ratAffineLineCube =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X])).toRingHom) := rfl

/-- `ratAffineLineCube` commutes with the structure morphism `ratAffineLineHom` to
$\mathrm{Spec}(\mathbb{Q})$. -/
@[simp, grind =] theorem ratAffineLineCube_comp_hom :
    ratAffineLineCube ≫ ratAffineLineHom = ratAffineLineHom := by
  rw [ratAffineLineCube_def, ratAffineLineHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact AlgHom.comp_algebraMap (Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X]))

private lemma not_exists_rat_cube_eq_two : ¬ ∃ r : ℚ, r ^ 3 = 2 := by
  rintro ⟨r, hr3⟩
  have hpos : 0 < r := by by_contra hle; push Not at hle; nlinarith [sq_nonneg r]
  let a : ℕ := r.num.natAbs; let b : ℕ := r.den
  have ha_int : r.num = (a : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hpos).le).symm
  have ha_eq : (r.num : ℚ) = (a : ℚ) := by rw [ha_int, Int.cast_natCast]
  have hab : a ^ 3 = 2 * b ^ 3 := by
    have h1 : (a : ℚ) ^ 3 / (b : ℚ) ^ 3 = 2 := by rw [← ha_eq, ← div_pow, Rat.num_div_den, hr3]
    exact_mod_cast (div_eq_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr r.pos.ne'))).mp h1
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 3, hab⟩
  have h8 : 8 * k ^ 3 = 2 * b ^ 3 := by
    calc 8 * k ^ 3 = (2 * k) ^ 3 := by ring
      _ = 2 * b ^ 3 := hk ▸ hab
  have hb3 : b ^ 3 = 2 * (2 * k ^ 3) := by omega
  have h21 : 2 ∣ 1 := r.reduced.gcd_eq_one ▸
    Nat.dvd_gcd ⟨k, hk⟩ (Nat.prime_two.dvd_of_dvd_pow ⟨2 * k ^ 3, hb3⟩)
  omega

/-- The cubing $\mathbb{Q}$-endomorphism `ratAffineLineCube` on $\mathbb{A}^1_{\mathbb{Q}}$ is
injective on $\mathbb{Q}$-rational points. -/
theorem injective_rationalPointMap_ratAffineLineCube :
    Function.Injective (Scheme.Hom.RationalPoint.map ratAffineLineCube_comp_hom (L := ℚ)) := by
  intro x y hxy
  apply (Scheme.Hom.rationalPointSpecEquivAlgHom (k := ℚ) (A := ℚ[X]) (L := ℚ)).injective
  let α := Scheme.Hom.rationalPointSpecEquivAlgHom x
  let β := Scheme.Hom.rationalPointSpecEquivAlgHom y
  let cubeAlg : ℚ[X] →ₐ[ℚ] ℚ[X] := Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X])
  have hhom : x.hom ≫ ratAffineLineCube = y.hom ≫ ratAffineLineCube := by
    have h := congrArg Scheme.Hom.RationalPoint.hom hxy
    rwa [Scheme.Hom.RationalPoint.map_hom, Scheme.Hom.RationalPoint.map_hom] at h
  have hspec :
      Spec.map (CommRingCat.ofHom ((α : ℚ[X] →+* ℚ).comp cubeAlg.toRingHom)) =
      Spec.map (CommRingCat.ofHom ((β : ℚ[X] →+* ℚ).comp cubeAlg.toRingHom)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp,
      ← ratAffineLineCube_def, Scheme.Hom.specMap_rationalPointSpecEquivAlgHom x,
      Scheme.Hom.specMap_rationalPointSpecEquivAlgHom y, hhom]
  have hpow3 : α Polynomial.X ^ 3 = β Polynomial.X ^ 3 := by
    simpa [cubeAlg, map_pow] using congr($(Spec.map_injective hspec).hom Polynomial.X)
  exact Polynomial.algHom_ext ((Odd.strictMono_pow (by decide : Odd 3)).injective hpow3)

/-- **Necessity of algebraic closure on rational points**: `ratAffineLineCube` is not surjective
on $\mathbb{Q}$-rational points of $\mathbb{A}^1_{\mathbb{Q}}$ (missing $2 \in \mathbb{Q}$). -/
theorem not_surjective_rationalPointMap_ratAffineLineCube :
    ¬ Function.Surjective (Scheme.Hom.RationalPoint.map ratAffineLineCube_comp_hom (L := ℚ)) := by
  intro hsurj
  let p2 := (Scheme.Hom.rationalPointSpecEquivAlgHom (k := ℚ) (A := ℚ[X]) (L := ℚ)).symm
    (Polynomial.aeval (2 : ℚ))
  obtain ⟨q, hq⟩ := hsurj p2
  let α := Scheme.Hom.rationalPointSpecEquivAlgHom q
  have hspec : q.hom ≫ ratAffineLineCube = p2.hom := by
    have h := congrArg Scheme.Hom.RationalPoint.hom hq
    rwa [Scheme.Hom.RationalPoint.map_hom] at h
  rw [← Scheme.Hom.specMap_rationalPointSpecEquivAlgHom q,
    Scheme.Hom.rationalPointSpecEquivAlgHom_symm_apply_hom (Polynomial.aeval (2 : ℚ)),
    ratAffineLineCube_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hspec
  have hpow3 : α Polynomial.X ^ 3 = (2 : ℚ) := by
    simpa [α, map_pow] using congr($(Spec.map_injective hspec).hom Polynomial.X)
  exact not_exists_rat_cube_eq_two ⟨α Polynomial.X, hpow3⟩

/-- **Necessity of algebraic closure / universal injectivity on scheme points**:
`ratAffineLineCube` is not injective on underlying scheme points of $\mathbb{A}^1_{\mathbb{Q}}$,
mapping the distinct maximal ideals $\langle X - 1 \rangle$ and $\langle X^2 + X + 1 \rangle$ of
$\mathbb{Q}[X]$ to the same maximal ideal $\langle X - 1 \rangle$. -/
theorem not_injective_ratAffineLineCube : ¬ Function.Injective ratAffineLineCube := by
  let I₁ : Ideal ℚ[X] := Ideal.span {(Polynomial.X - 1 : ℚ[X])}
  let I₂ : Ideal ℚ[X] := Ideal.span {(Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X])}
  have hI₁_max : I₁.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
  have hI₂_max : I₂.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible <|
    Polynomial.cyclotomic_three ℚ ▸ Polynomial.cyclotomic.irreducible_rat (by decide)
  let p₁ : Spec (.of ℚ[X]) := ⟨I₁, hI₁_max.isPrime⟩
  let p₂ : Spec (.of ℚ[X]) := ⟨I₂, hI₂_max.isPrime⟩
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have hmem : (Polynomial.X - 1 : ℚ[X]) ∈ I₂ := by
      have hI_eq : I₁ = I₂ := congrArg PrimeSpectrum.asIdeal h
      rw [← hI_eq]; exact Ideal.mem_span_singleton_self (Polynomial.X - 1 : ℚ[X])
    obtain ⟨Q, hQ⟩ : ∃ Q : ℚ[X],
        (Polynomial.X - 1 : ℚ[X]) = (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) * Q :=
      Ideal.mem_span_singleton.mp hmem
    have hQ0 : Q ≠ 0 := by
      rintro rfl; have h1 := congrArg (Polynomial.eval (0 : ℚ)) hQ; norm_num at h1
    have hdeg1 : (Polynomial.X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
    have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hp2_ne : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) ≠ 0 := by
      intro h0; rw [h0] at hdeg2; simp at hdeg2
    have hdeg_eq := congrArg Polynomial.natDegree hQ
    rw [hdeg1, Polynomial.natDegree_mul hp2_ne hQ0, hdeg2] at hdeg_eq; omega
  have hfac : Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X]) (Polynomial.X - 1 : ℚ[X]) =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    rw [map_sub, map_one, Polynomial.aeval_X]; ring
  have himg_eq : ratAffineLineCube p₁ = ratAffineLineCube p₂ := by
    have hsub₁ : I₁ ≤ (ratAffineLineCube p₁).asIdeal :=
      Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
        change Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X]) (Polynomial.X - 1 : ℚ[X]) ∈ I₁
        rw [hfac]; exact Ideal.mul_mem_right _ I₁ (Ideal.mem_span_singleton_self _)
    have hsub₂ : I₁ ≤ (ratAffineLineCube p₂).asIdeal :=
      Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
        change Polynomial.aeval (Polynomial.X ^ 3 : ℚ[X]) (Polynomial.X - 1 : ℚ[X]) ∈ I₂
        rw [hfac, mul_comm]; exact Ideal.mul_mem_right _ I₂ (Ideal.mem_span_singleton_self _)
    exact PrimeSpectrum.ext <|
      (hI₁_max.eq_of_le (ratAffineLineCube p₁).isPrime.ne_top hsub₁).symm.trans
        (hI₁_max.eq_of_le (ratAffineLineCube p₂).isPrime.ne_top hsub₂)
  exact fun hinj ↦ hp_ne (hinj himg_eq)
end SharpnessCounterexamples
end AlgebraicGeometry
