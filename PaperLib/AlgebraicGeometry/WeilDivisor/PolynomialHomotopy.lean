module

public import PaperLib.AlgebraicGeometry.WeilDivisor.QuadricCone
public import PaperLib.RingTheory.Polynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Gauss–Nagata Polynomial Homotopy Invariance for Weil Divisor Class Groups

For every Noetherian integrally closed domain $R$, extending height-one prime ideals along
$\pi : \mathrm{Spec}(R[X]) \to \mathrm{Spec}(R)$ commutes with principal divisors and induces a
canonical group isomorphism $\mathrm{Cl}(\mathrm{Spec}\,R) \simeq_+
\mathrm{Cl}(\mathrm{Spec}\,R[X])$, iterating to $\mathrm{Cl}(\mathrm{Spec}\,R) \simeq_+
\mathrm{Cl}(\mathrm{Spec}\,R[T_1, \dots, T_n])$ and giving $\mathrm{Cl}(\mathbb{A}^n_K) = 0$ over
any field $K$.

## Main declarations

- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.polynomialCodimOneMap`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.polynomialWeilPullback`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.polynomialWeilClassGroupEquiv`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.mvPolynomialWeilClassGroupEquiv`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.subsingleton_weilClassGroup_spec_mvPolynomial`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Order Polynomial TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace TauCeti.AlgebraicGeometry
noncomputable section

namespace SchemeWeilDivisor

section RingPreliminaries

/-- Over any Noetherian commutative ring $R$ and prime ideal $\mathfrak{p} \subset R$, the extended
prime ideal $\mathfrak{p} R[X] \subset R[X]$ has the same height as $\mathfrak{p}$. -/
theorem height_map_polynomial_C {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : _root_.Ideal R) [p.IsPrime] :
    (p.map (Polynomial.C : R →+* R[X])).height = p.height := by
  let Rₚ := Localization.AtPrime p
  let p' : _root_.Ideal Rₚ := p.map (algebraMap R Rₚ)
  have : p'.IsMaximal := by
    dsimp only [p']; rw [IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact maximalIdeal.isMaximal Rₚ
  let S := Rₚ[X]
  let pc := Submonoid.map (Polynomial.C : R →+* R[X]).toMonoidHom p.primeCompl
  let _ : Algebra R[X] S := Polynomial.algebra R Rₚ
  have _ : IsLocalization pc S := Polynomial.isLocalization p.primeCompl Rₚ
  have disj : Disjoint (pc : Set R[X]) ((p.map (Polynomial.C : R →+* R[X])) : Set R[X]) := by
    refine Set.disjoint_left.mpr fun a ⟨b, hb, hab⟩ ha ↦ hb ?_
    have hmem : a ∈ p.map Polynomial.C := ha
    rw [← hab, _root_.Ideal.mem_map_C_iff] at hmem; simpa using hmem 0
  have hmap_eq : (p.map (Polynomial.C : R →+* R[X])).map (algebraMap R[X] S) =
      p'.map (Polynomial.C : Rₚ →+* Rₚ[X]) := by
    rw [_root_.Ideal.map_map, _root_.Ideal.map_map]; congr 1; ext r n
    change (Polynomial.map (algebraMap R Rₚ) (Polynomial.C r)).coeff n =
      (Polynomial.C (algebraMap R Rₚ r)).coeff n
    rw [Polynomial.map_C]
  have h1 : p.height = p'.height := by
    dsimp only [p']
    rw [IsLocalization.height_map_of_disjoint p.primeCompl]
    exact Set.disjoint_left.mpr fun _ ha hb ↦ ha hb
  have h2 : (p.map (Polynomial.C : R →+* R[X])).height =
      ((p.map (Polynomial.C : R →+* R[X])).map (algebraMap R[X] S)).height := by
    rw [IsLocalization.height_map_of_disjoint pc _ disj]
  rw [h2, hmap_eq, Polynomial.height_map_C p', ← h1]

/-- **Height-one prime dichotomy in $R[X]$ over a Noetherian integral domain.** Every height-one
prime ideal $P \subset R[X]$ either contracts to $(0) \subset R$ (making $P$ an upper to $(0)$) or
equals $(P \cap R) R[X]$ for the height-one prime $P \cap R$ of $R$. -/
theorem comap_C_eq_bot_or_eq_map_C_of_height_eq_one {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {P : _root_.Ideal R[X]} [P.IsPrime] (hP : P.height = 1) :
    (P.comap (Polynomial.C : R →+* R[X]) = ⊥ ∧ P.IsUpperTo (⊥ : _root_.Ideal R)) ∨
      (P = (P.comap (Polynomial.C : R →+* R[X])).map (Polynomial.C : R →+* R[X]) ∧
        (P.comap (Polynomial.C : R →+* R[X])).height = 1) := by
  let p := P.comap (Polynomial.C : R →+* R[X])
  have : p.IsPrime := _root_.Ideal.IsPrime.comap (Polynomial.C : R →+* R[X])
  rcases eq_or_ne p ⊥ with hp_bot | hp_ne
  · exact Or.inl ⟨hp_bot, _root_.Ideal.isUpperTo_bot_iff.mpr ⟨‹_›, hp_bot,
      fun h0 ↦ zero_ne_one (by rw [h0, _root_.Ideal.height_bot] at hP; exact hP)⟩⟩
  · right
    have hbot : (⊥ : _root_.Ideal R[X]) < p.map Polynomial.C :=
      bot_lt_iff_ne_bot.mpr ((_root_.Ideal.map_C_eq_bot_iff).not.mpr hp_ne)
    have : (p.map (Polynomial.C : R →+* R[X])).IsPrime :=
      (_root_.Ideal.isPrime_map_C_iff_isPrime p).mpr ‹_›
    rcases _root_.Ideal.eq_map_C_or_isUpperTo_of_comap_C_eq (P := P) (p := p) rfl with hEq | hUp
    · exact ⟨hEq, by rw [← height_map_polynomial_C p, ← hEq, hP]⟩
    · have h1 := _root_.Ideal.height_add_one_le_of_lt_of_isPrime hbot
      have h2 := _root_.Ideal.height_add_one_le_of_lt_of_isPrime hUp.map_C_lt
      rw [_root_.Ideal.height_bot, zero_add] at h1; rw [hP] at h2
      exact absurd ((add_le_add_left h1 1).trans h2) (by decide)

end RingPreliminaries

section PolynomialPullback

/-- For an integral domain $R$, $\mathrm{Spec}(R[X])$ is an integral scheme. -/
scoped instance instIsIntegralSpecPolynomial (R : Type u) [CommRing R] [IsDomain R] :
    IsIntegral (Spec (.of R[X])) := inferInstance

/-- For a Noetherian commutative ring $R$, $\mathrm{Spec}(R[X])$ is a Noetherian scheme. -/
scoped instance instIsNoetherianSpecPolynomial (R : Type u) [CommRing R] [IsNoetherianRing R] :
    AlgebraicGeometry.IsNoetherian (Spec (.of R[X])) := inferInstance

/-- For an integrally closed domain $R$, $\mathrm{Spec}(R[X])$ is a normal scheme. -/
scoped instance instIsNormalSchemeSpecPolynomial (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsNormalScheme (Spec (.of R[X])) := inferInstance

/-- For an integral domain $R$ and $n \in \mathbb{N}$, $\mathrm{Spec}(R[T_1, \dots, T_n])$ is an
integral scheme. -/
scoped instance instIsIntegralSpecMvPolynomial (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    IsIntegral (Spec (.of (MvPolynomial (Fin n) R))) := inferInstance

/-- For a Noetherian commutative ring $R$ and $n \in \mathbb{N}$,
$\mathrm{Spec}(R[T_1, \dots, T_n])$ is a Noetherian scheme. -/
scoped instance instIsNoetherianSpecMvPolynomial (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) : AlgebraicGeometry.IsNoetherian (Spec (.of (MvPolynomial (Fin n) R))) :=
  inferInstance

/-- For an integrally closed domain $R$ and $n \in \mathbb{N}$,
$\mathrm{Spec}(R[T_1, \dots, T_n])$ is a normal scheme. -/
scoped instance instIsNormalSchemeSpecMvPolynomial (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) :
    IsNormalScheme (Spec (.of (MvPolynomial (Fin n) R))) := inferInstance

/-- The canonical projection morphism $\pi : \mathrm{Spec}(R[X]) \to \mathrm{Spec}(R)$. -/
def specPolynomialProj (R : Type u) [CommRing R] : Spec (.of R[X]) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))

/-- Definitional unfolding of `specPolynomialProj`. -/
theorem specPolynomialProj_def (R : Type u) [CommRing R] :
    specPolynomialProj R = Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) := rfl

/-- Over an integral domain $R$, `specPolynomialProj R` is dominant. -/
instance instIsDominantSpecPolynomialProj (R : Type u) [CommRing R] [IsDomain R] :
    IsDominant (specPolynomialProj R) := by
  rw [specPolynomialProj_def, isDominant_iff_genericPoint_eq, genericPoint_eq_bot_of_affine,
    genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext (_root_.Ideal.comap_bot_of_injective Polynomial.C Polynomial.C_injective)

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

/-- Extending height-one prime ideals along $R \hookrightarrow R[X]$ maps codimension-one points of
$\mathrm{Spec}(R)$ to codimension-one points of $\mathrm{Spec}(R[X])$. -/
def polynomialCodimOneMap (y : CodimensionOnePoint (Spec (.of R))) :
    CodimensionOnePoint (Spec (.of R[X])) :=
  let p : PrimeSpectrum R := y.1
  have hp : p.asIdeal.IsPrime := p.isPrime
  let P : PrimeSpectrum R[X] :=
    ⟨p.asIdeal.map Polynomial.C, (_root_.Ideal.isPrime_map_C_iff_isPrime p.asIdeal).mpr hp⟩
  ⟨P, by
    rw [← idealHeight_eq_coheight (.of R[X]) P]
    change (p.asIdeal.map Polynomial.C).height = 1
    rw [height_map_polynomial_C p.asIdeal, idealHeight_eq_coheight (.of R) p]
    exact y.2⟩

/-- Definitional ideal characterization of `polynomialCodimOneMap`. -/
theorem polynomialCodimOneMap_def (y : CodimensionOnePoint (Spec (.of R))) :
    ((polynomialCodimOneMap R y).1 : PrimeSpectrum R[X]).asIdeal =
      (y.1 : PrimeSpectrum R).asIdeal.map (Polynomial.C : R →+* R[X]) := rfl

/-- The prime ideal of `polynomialCodimOneMap R y` is the extension of `y`'s prime ideal along
`Polynomial.C`. -/
@[simp, grind =] lemma asIdeal_polynomialCodimOneMap (y : CodimensionOnePoint (Spec (.of R))) :
    ((polynomialCodimOneMap R y).1 : PrimeSpectrum R[X]).asIdeal =
      (y.1 : PrimeSpectrum R).asIdeal.map (Polynomial.C : R →+* R[X]) := rfl

/-- Projecting `polynomialCodimOneMap R y` back along `specPolynomialProj R` recovers `y`. -/
@[simp, grind =]
lemma specPolynomialProj_polynomialCodimOneMap (y : CodimensionOnePoint (Spec (.of R))) :
    specPolynomialProj R (polynomialCodimOneMap R y).1 = y.1 :=
  PrimeSpectrum.ext (_root_.Ideal.comap_C_map_C (y.1 : PrimeSpectrum R).asIdeal)

/-- Injectivity of `polynomialCodimOneMap R`, split by `specPolynomialProj R`. -/
theorem polynomialCodimOneMap_injective : Function.Injective (polynomialCodimOneMap R) :=
  fun y₁ y₂ h ↦ Subtype.ext <| (specPolynomialProj_polynomialCodimOneMap R y₁).symm.trans
    ((congrArg (fun z : CodimensionOnePoint (Spec (.of R[X])) ↦ specPolynomialProj R z.1) h).trans
      (specPolynomialProj_polynomialCodimOneMap R y₂))

/-- **Pullback homomorphism of Weil divisors** $\pi^* : \mathrm{Div}(\mathrm{Spec}\,R) \to
\mathrm{Div}(\mathrm{Spec}\,R[X])$ sending $[y_{\mathfrak{p}}] \mapsto [y_{\mathfrak{p} R[X]}]$. -/
def polynomialWeilPullback :
    SchemeWeilDivisor (Spec (.of R)) →+ SchemeWeilDivisor (Spec (.of R[X])) :=
  WeilDivisor.pushforward (polynomialCodimOneMap R)

/-- Definitional unfolding of `polynomialWeilPullback`. -/
theorem polynomialWeilPullback_def :
    polynomialWeilPullback R = WeilDivisor.pushforward (polynomialCodimOneMap R) := rfl

/-- `polynomialWeilPullback R` maps the prime divisor of `y` to the prime divisor of
`polynomialCodimOneMap R y`. -/
@[simp, grind =] lemma polynomialWeilPullback_ofPoint (y : CodimensionOnePoint (Spec (.of R))) :
    polynomialWeilPullback R (WeilDivisor.ofPoint y) =
      WeilDivisor.ofPoint (polynomialCodimOneMap R y) :=
  WeilDivisor.pushforward_ofPoint (polynomialCodimOneMap R) y

/-- The coefficient of `polynomialWeilPullback R D` at `polynomialCodimOneMap R y` equals the
coefficient of `D` at `y`. -/
@[simp, grind =] lemma coeff_polynomialWeilPullback_polynomialCodimOneMap
    (D : SchemeWeilDivisor (Spec (.of R))) (y : CodimensionOnePoint (Spec (.of R))) :
    WeilDivisor.coeff (polynomialWeilPullback R D) (polynomialCodimOneMap R y) =
      WeilDivisor.coeff D y := by
  rw [polynomialWeilPullback_def, ← WeilDivisor.coeff_pullback (polynomialCodimOneMap_injective R),
    WeilDivisor.pullback_pushforward]

/-- Range of `polynomialCodimOneMap R`: codimension-one points of $\mathrm{Spec}(R[X])$ whose prime
ideal does not contract to $(0) \subset R$. -/
theorem range_polynomialCodimOneMap [IsDomain R] :
    Set.range (polynomialCodimOneMap R) =
      {P : CodimensionOnePoint (Spec (.of R[X])) |
        (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) ≠ ⊥} := by
  ext P; simp only [Set.mem_range, Set.mem_ofPred_eq]
  let q : PrimeSpectrum R[X] := P.1
  have : q.asIdeal.IsPrime := q.isPrime
  have hht : q.asIdeal.height = 1 := (idealHeight_eq_coheight (.of R[X]) q).trans P.2
  refine ⟨fun ⟨y, hy⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · rw [← hy, asIdeal_polynomialCodimOneMap, _root_.Ideal.comap_C_map_C] at hbot
    have hyht : (y.1 : PrimeSpectrum R).asIdeal.height = 1 :=
      (idealHeight_eq_coheight (.of R) y.1).trans y.2
    rw [hbot, _root_.Ideal.height_bot] at hyht; exact zero_ne_one hyht
  · rcases comap_C_eq_bot_or_eq_map_C_of_height_eq_one hht with ⟨hbot, -⟩ | ⟨hEq, hp_ht⟩
    · exact False.elim (hne hbot)
    · let y_ps : PrimeSpectrum R :=
        ⟨q.asIdeal.comap Polynomial.C, _root_.Ideal.IsPrime.comap Polynomial.C⟩
      exact ⟨⟨y_ps, (idealHeight_eq_coheight (.of R) y_ps).symm.trans hp_ht⟩,
        Subtype.ext (PrimeSpectrum.ext hEq.symm)⟩

/-- At any generic-fiber codimension-one point ($P \cap R = (0)$), `polynomialWeilPullback R D` has
coefficient $0$. -/
theorem coeff_polynomialWeilPullback_of_comap_eq_bot [IsDomain R]
    (D : SchemeWeilDivisor (Spec (.of R))) (P : CodimensionOnePoint (Spec (.of R[X])))
    (hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥) :
    WeilDivisor.coeff (polynomialWeilPullback R D) P = 0 := by
  rw [polynomialWeilPullback_def, WeilDivisor.pushforward_apply, WeilDivisor.coeff]
  refine Finsupp.mapDomain_of_notMem_range D P ?_
  rw [range_polynomialCodimOneMap, Set.mem_ofPred_eq, not_not]; exact hbot

end PolynomialPullback

section PolynomialHomotopyHelpers

private lemma ringEquiv_map_maximalIdeal {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) : (maximalIdeal A).map (e : A →+* B) = maximalIdeal B :=
  eq_maximalIdeal ((maximalIdeal.isMaximal A).map_of_surjective_of_ker_le e.surjective fun _ hx ↦ by
    rw [RingHom.mem_ker, map_eq_zero_iff e e.injective] at hx; rw [hx]; exact zero_mem _)

private lemma ord_stalkMap_of_dvr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsDominant f] (x : CodimensionOnePoint X) (hfx : coheight (f x.1) = 1)
    (hmax : (maximalIdeal (Y.presheaf.stalk (f x.1))).map (f.stalkMap x.1).hom =
      maximalIdeal (X.presheaf.stalk x.1)) (g : Y.functionField) :
    X.ord (f.functionFieldMap g) x = Y.ord g (f x.1) := by
  rcases eq_or_ne g 0 with rfl | hg0; · simp
  have : IsDiscreteValuationRing (Y.presheaf.stalk (f x.1)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (f x.1) hfx
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    IsNormalScheme.isDiscreteValuationRing_stalk x.1 x.2
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Y.presheaf.stalk (f x.1)) g
  have ha0 : a ≠ 0 := fun h ↦ hg0 (by simp [h])
  have hb0 : (b : Y.presheaf.stalk (f x.1)) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hkey : ∀ {c : Y.presheaf.stalk (f x.1)}, c ≠ 0 →
      X.ord (f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x.1)) Y.functionField c)) x =
        Y.ord (algebraMap (Y.presheaf.stalk (f x.1)) Y.functionField c) (f x.1) := fun hc0 ↦ by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (f x.1))
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
    have hmap_ϖ : maximalIdeal (X.presheaf.stalk x.1) =
        _root_.Ideal.span {(f.stalkMap x.1).hom ϖ} := by
      rw [← hmax, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
        _root_.Ideal.map_span, Set.image_singleton]
    have hϖ' : Irreducible ((f.stalkMap x.1).hom ϖ) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmap_ϖ
    have hu' : IsUnit ((f.stalkMap x.1).hom (u : Y.presheaf.stalk (f x.1))) :=
      u.isUnit.map (f.stalkMap x.1).hom
    change X.ord (f.functionFieldMap.hom (algebraMap _ _ _)) x = _
    rw [f.functionFieldMap_algebraMap_stalk x.1, Scheme.ord_algebraMap_stalk x.2,
      Scheme.ord_algebraMap_stalk hfx]
    congr 2
    rw [map_mul, map_pow,
      Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hϖ'.ne_zero)),
      Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hϖ.ne_zero)),
      Ring.ord_of_isUnit hu', Ring.ord_of_isUnit u.isUnit,
      Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hϖ'.ne_zero),
      Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero),
      Ring.ord_of_irreducible hϖ', Ring.ord_of_irreducible hϖ]
  have hga0 := (map_ne_zero_iff (algebraMap (Y.presheaf.stalk (f x.1)) Y.functionField)
    (IsFractionRing.injective _ _)).mpr ha0
  have hgb0 := (map_ne_zero_iff (algebraMap (Y.presheaf.stalk (f x.1)) Y.functionField)
    (IsFractionRing.injective _ _)).mpr hb0
  have hfga0 := (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr hga0
  have hfgb0 := (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr hgb0
  change X.ord (f.functionFieldMap.hom (algebraMap _ _ a / algebraMap _ _ b)) x = _
  rw [map_div₀]
  change X.ord (f.functionFieldMap (algebraMap _ _ a) / f.functionFieldMap (algebraMap _ _ b)) x = _
  rw [div_eq_mul_inv, div_eq_mul_inv, X.ord_mul hfga0 (inv_ne_zero hfgb0),
    Y.ord_mul hga0 (inv_ne_zero hgb0), Scheme.ord_inv, Scheme.ord_inv, hkey ha0, hkey hb0]

private lemma ord_stalkMap_of_eq_genericPoint {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] (f : X ⟶ Y) [IsDominant f] (x : CodimensionOnePoint X)
    (hfx : f x.1 = genericPoint Y) (g : Y.functionField) :
    X.ord (f.functionFieldMap g) x = 0 := by
  rcases eq_or_ne g 0 with rfl | hg0; · simp
  let e : Y.functionField ≅ Y.presheaf.stalk (f x.1) :=
    eqToIso (congrArg Y.presheaf.stalk hfx.symm)
  have hu : IsUnit (f.stalkMap x.1 (e.hom g)) :=
    ((isUnit_iff_ne_zero.mpr hg0).map e.hom.hom).map (f.stalkMap x.1).hom
  have halg : ∀ (y : Y) (hy : y = genericPoint Y),
      algebraMap (Y.presheaf.stalk y) Y.functionField
        ((eqToIso (congrArg Y.presheaf.stalk hy.symm)).hom g) = g := by
    rintro y rfl
    change (Y.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint Y))) g = g; simp
  have hfg : f.functionFieldMap.hom g =
      algebraMap (X.presheaf.stalk x.1) X.functionField (f.stalkMap x.1 (e.hom g)) := by
    conv_lhs => rw [← halg (f x.1) hfx]
    exact f.functionFieldMap_algebraMap_stalk x.1 (e.hom g)
  change X.ord (f.functionFieldMap.hom g) x = 0
  rw [hfg, Scheme.ord_algebraMap_stalk x.2, Ring.ord_of_isUnit hu, ENat.toNat_zero, Nat.cast_zero]

private lemma map_maximalIdeal_specPolynomialProj {R : Type u} [CommRing R]
    [IsNoetherianRing R] (y : CodimensionOnePoint (Spec (.of R))) :
    let P := (polynomialCodimOneMap R y).1
    (maximalIdeal ((Spec (.of R)).presheaf.stalk (specPolynomialProj R P))).map
        ((specPolynomialProj R).stalkMap P).hom =
      maximalIdeal ((Spec (.of R[X])).presheaf.stalk P) := by
  intro P
  let f := specPolynomialProj R
  have : (f P : PrimeSpectrum R).asIdeal.IsPrime := (f P : PrimeSpectrum R).isPrime
  have : (P : PrimeSpectrum R[X]).asIdeal.IsPrime := (P : PrimeSpectrum R[X]).isPrime
  have hfP : (y.1 : PrimeSpectrum R).asIdeal = (f P : PrimeSpectrum R).asIdeal :=
    (_root_.Ideal.comap_C_map_C (y.1 : PrimeSpectrum R).asIdeal).symm
  have hcomp : (f.stalkMap P).hom =
      (Spec.stalkIso (.of R[X]) P).inv.hom.comp
        ((Localization.localRingHom (f P : PrimeSpectrum R).asIdeal
            (P : PrimeSpectrum R[X]).asIdeal Polynomial.C rfl).comp
          (Spec.stalkIso (.of R) (f P)).hom.hom) :=
    RingHom.ext fun z ↦ (Scheme.localRingHom_comp_stalkIso_apply
      (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) P z).symm
  have hmR : (maximalIdeal ((Spec (.of R)).presheaf.stalk (f P))).map
      (Spec.stalkIso (.of R) (f P)).hom.hom =
      maximalIdeal (Localization.AtPrime (f P : PrimeSpectrum R).asIdeal) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of R) (f P)).commRingCatIsoToRingEquiv
  have hmRX : (maximalIdeal (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal)).map
      (Spec.stalkIso (.of R[X]) P).inv.hom =
      maximalIdeal ((Spec (.of R[X])).presheaf.stalk P) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of R[X]) P).symm.commRingCatIsoToRingEquiv
  rw [hcomp, ← _root_.Ideal.map_map, ← _root_.Ideal.map_map, hmR, ← hmRX]
  congr 1
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (f P : PrimeSpectrum R).asIdeal
      (Localization.AtPrime (f P : PrimeSpectrum R).asIdeal),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal (P : PrimeSpectrum R[X]).asIdeal
      (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal),
    _root_.Ideal.map_map]
  change _root_.Ideal.map _ (f P : PrimeSpectrum R).asIdeal =
    _root_.Ideal.map (algebraMap R[X] (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal))
      ((y.1 : PrimeSpectrum R).asIdeal.map Polynomial.C)
  rw [hfP, _root_.Ideal.map_map]; congr 1; ext r
  exact Localization.localRingHom_to_map (f P : PrimeSpectrum R).asIdeal
    (P : PrimeSpectrum R[X]).asIdeal Polynomial.C rfl r

/-- Order of vanishing of a global section on an affine scheme `Spec A`. -/
theorem ord_spec_global_section {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Nonempty (⊤ : (Spec (.of A)).Opens)]
    (a : A) (Q : CodimensionOnePoint (Spec (.of A))) :
    let q : PrimeSpectrum A := Q.1
    have : q.asIdeal.IsPrime := q.isPrime
    (Spec (.of A)).ord ((Spec (.of A)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of A)).inv a)) Q =
      (Ring.ord (Localization.AtPrime q.asIdeal)
        (algebraMap A (Localization.AtPrime q.asIdeal) a)).toNat := by
  intro q _
  rw [← (Spec (.of A)).algebraMap_germ_eq_germToFunctionField (x := Q.1) trivial,
    Scheme.ord_algebraMap_stalk Q.2]
  let eStalk := (Spec.stalkIso (.of A) q).commRingCatIsoToRingEquiv
  have hmap : eStalk ((Spec (.of A)).presheaf.germ ⊤ Q.1 trivial
      ((Scheme.ΓSpecIso (.of A)).inv a)) =
      algebraMap A (Localization.AtPrime q.asIdeal) a := by
    change ((Spec (.of A)).presheaf.germ ⊤ q trivial ≫ (Spec.stalkIso (.of A) q).hom) _ = _
    rw [Spec.germ_stalkMapIso_hom, CommRingCat.comp_apply, Iso.inv_hom_id_apply]; rfl
  rw [← TauCeti.Ring.ord_ringEquiv eStalk, hmap]

private lemma dvd_map_fractionRing_of_ord_le {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Nonempty (⊤ : (Spec (.of R[X])).Opens)]
    {u v : R[X]} (hu0 : u ≠ 0)
    (hle : ∀ Q : CodimensionOnePoint (Spec (.of R[X])),
      (Q.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥ →
      (Spec (.of R[X])).ord
        ((Spec (.of R[X])).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv u)) Q ≤
      (Spec (.of R[X])).ord
        ((Spec (.of R[X])).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv v)) Q) :
    u.map (algebraMap R (FractionRing R)) ∣ v.map (algebraMap R (FractionRing R)) := by
  let K := FractionRing R
  let φ := Polynomial.mapRingHom (algebraMap R K)
  have hinj : Function.Injective φ := Polynomial.map_injective _ (IsFractionRing.injective R K)
  have huK0 : φ u ≠ 0 := (map_ne_zero_iff φ hinj).mpr hu0
  by_contra hnot_dvd
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (_root_.Ideal.span {φ u, φ v})
  have hu_mem : φ u ∈ _root_.Ideal.span {d} := by
    have : φ u ∈ _root_.Ideal.span {φ u, φ v} := _root_.Ideal.subset_span (by simp)
    rwa [hd] at this
  have hv_mem : φ v ∈ _root_.Ideal.span {d} := by
    have : φ v ∈ _root_.Ideal.span {φ u, φ v} := _root_.Ideal.subset_span (by simp)
    rwa [hd] at this
  obtain ⟨u₁, hu₁⟩ := _root_.Ideal.mem_span_singleton.mp hu_mem
  obtain ⟨v₁, hv₁⟩ := _root_.Ideal.mem_span_singleton.mp hv_mem
  have hd0 : d ≠ 0 := fun h0 ↦ huK0 (by rw [hu₁, h0, zero_mul])
  have hu₁_not_unit : ¬ IsUnit u₁ := fun hu₁_u ↦ hnot_dvd
    ⟨((hu₁_u.unit⁻¹ : (K[X])ˣ) : K[X]) * v₁, by
      change φ v = φ u * (((hu₁_u.unit⁻¹ : (K[X])ˣ) : K[X]) * v₁)
      rw [hv₁, hu₁, ← mul_assoc, mul_assoc d u₁, IsUnit.mul_val_inv hu₁_u, mul_one]⟩
  obtain ⟨M, hM_max, hu₁_M⟩ := _root_.Ideal.exists_le_maximal (_root_.Ideal.span {u₁})
    (_root_.Ideal.span_singleton_ne_top hu₁_not_unit)
  have hu₁_mem_M : u₁ ∈ M := hu₁_M (_root_.Ideal.mem_span_singleton_self u₁)
  have hv₁_not_M : v₁ ∉ M := fun hv₁_mem_M ↦ by
    have hd_mem : d ∈ _root_.Ideal.span {φ u, φ v} := hd ▸ Submodule.mem_span_singleton_self d
    obtain ⟨c₁, c₂, hc⟩ := _root_.Ideal.mem_span_pair.mp hd_mem
    have hsum1 : c₁ * u₁ + c₂ * v₁ = 1 := mul_left_cancel₀ hd0 <| by
      calc d * (c₁ * u₁ + c₂ * v₁) = c₁ * (d * u₁) + c₂ * (d * v₁) := by ring
        _ = c₁ * φ u + c₂ * φ v := by rw [← hu₁, ← hv₁]
        _ = d * 1 := by rw [hc, mul_one]
    exact hM_max.ne_top ((_root_.Ideal.eq_top_iff_one M).mpr
      (hsum1 ▸ M.add_mem (M.mul_mem_left c₁ hu₁_mem_M) (M.mul_mem_left c₂ hv₁_mem_M)))
  have hM_prime : M.IsPrime := hM_max.isPrime
  have hM_ht : M.height = 1 :=
    IsPrincipalIdealRing.height_eq_one_of_isMaximal M (Polynomial.not_isField K)
  have hM_ne_bot : M ≠ ⊥ := fun h0 ↦
    zero_ne_one (by rw [h0, _root_.Ideal.height_bot] at hM_ht; exact hM_ht)
  let _ : Algebra R[X] K[X] := φ.toAlgebra
  have hlocKX : IsLocalization (Polynomial.nonZeroConstantSubmonoid R) K[X] :=
    Polynomial.isLocalization_nonZeroConstantSubmonoid R K
  let P_up := (Polynomial.upperToBotEquivHeightOneSpectrum R K).symm ⟨M, hM_prime, hM_ne_bot⟩
  let P_id : _root_.Ideal R[X] := M.comap φ
  have hPup_coe : (P_up : _root_.Ideal R[X]) = P_id :=
    Polynomial.upperToBotEquivHeightOneSpectrum_symm_apply_coe R K ⟨M, hM_prime, hM_ne_bot⟩
  have hP_prime : P_id.IsPrime := hM_prime.comap φ
  have hP_bot : P_id.comap Polynomial.C = ⊥ := hPup_coe ▸ P_up.2.comap_C_eq
  have hP_ht : P_id.height = 1 := by
    have := @IsLocalization.height_map_of_disjoint R[X] _ K[X] _ _
      (Polynomial.nonZeroConstantSubmonoid R) hlocKX P_id hP_prime
      ((Polynomial.disjoint_nonZeroConstantSubmonoid_iff R).mpr hP_bot)
    have hmap_P : P_id.map (algebraMap R[X] K[X]) = M :=
      IsLocalization.map_under (Polynomial.nonZeroConstantSubmonoid R) K[X] M
    rw [← this, hmap_P, hM_ht]
  let Q : CodimensionOnePoint (Spec (.of R[X])) :=
    ⟨⟨P_id, hP_prime⟩,
      (idealHeight_eq_coheight (.of R[X])
        (⟨P_id, hP_prime⟩ : PrimeSpectrum R[X])).symm.trans hP_ht⟩
  have hord_le := hle Q hP_bot
  rw [ord_spec_global_section u Q, ord_spec_global_section v Q] at hord_le
  have : IsLocalization.AtPrime (Localization.AtPrime M) P_id :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Polynomial.nonZeroConstantSubmonoid R) (Localization.AtPrime M) M
  let eLoc : Localization.AtPrime P_id ≃+* Localization.AtPrime M :=
    (IsLocalization.algEquiv P_id.primeCompl
      (Localization.AtPrime P_id) (Localization.AtPrime M)).toRingEquiv
  have heu : eLoc (algebraMap R[X] (Localization.AtPrime P_id) u) =
      algebraMap K[X] (Localization.AtPrime M) (φ u) :=
    AlgEquiv.commutes (IsLocalization.algEquiv P_id.primeCompl _ _) u
  have hev : eLoc (algebraMap R[X] (Localization.AtPrime P_id) v) =
      algebraMap K[X] (Localization.AtPrime M) (φ v) :=
    AlgEquiv.commutes (IsLocalization.algEquiv P_id.primeCompl _ _) v
  have hordM_le :
      (Ring.ord (Localization.AtPrime M) (algebraMap K[X] (Localization.AtPrime M) (φ u))).toNat ≤
      (Ring.ord (Localization.AtPrime M)
        (algebraMap K[X] (Localization.AtPrime M) (φ v))).toNat := by
    rw [← heu, ← hev,
      @TauCeti.Ring.ord_ringEquiv (Localization.AtPrime P_id) (Localization.AtPrime M) _ _ eLoc,
      @TauCeti.Ring.ord_ringEquiv (Localization.AtPrime P_id) (Localization.AtPrime M) _ _ eLoc]
    exact Int.ofNat_le.mp hord_le
  have : IsDomain (Localization.AtPrime M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ M.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime M) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hM_ht (Localization.AtPrime M)
  have hinjM : Function.Injective (algebraMap K[X] (Localization.AtPrime M)) :=
    IsLocalization.injective (Localization.AtPrime M) M.primeCompl_le_nonZeroDivisors
  have hdM0 : algebraMap K[X] (Localization.AtPrime M) d ≠ 0 := (map_ne_zero_iff _ hinjM).mpr hd0
  have hu₁M0 : algebraMap K[X] (Localization.AtPrime M) u₁ ≠ 0 :=
    (map_ne_zero_iff _ hinjM).mpr (fun h0 ↦ huK0 (by rw [hu₁, h0, mul_zero]))
  have hu₁M_not_unit : ¬ IsUnit (algebraMap K[X] (Localization.AtPrime M) u₁) := fun hu ↦
    ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M u₁).mp hu) hu₁_mem_M
  have hv₁M_unit : IsUnit (algebraMap K[X] (Localization.AtPrime M) v₁) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M v₁).mpr hv₁_not_M
  have hval_d_fin : IsDiscreteValuationRing.addVal (Localization.AtPrime M)
      (algebraMap K[X] (Localization.AtPrime M) d) ≠ ⊤ :=
    fun htop ↦ hdM0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
  have hval_u₁_fin : IsDiscreteValuationRing.addVal (Localization.AtPrime M)
      (algebraMap K[X] (Localization.AtPrime M) u₁) ≠ ⊤ :=
    fun htop ↦ hu₁M0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
  have hval_u₁_pos : 0 < (IsDiscreteValuationRing.addVal (Localization.AtPrime M)
      (algebraMap K[X] (Localization.AtPrime M) u₁)).toNat :=
    ENat.toNat_pos (fun h0 ↦ hu₁M_not_unit (IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0))
      hval_u₁_fin
  have hval_v₁_zero : IsDiscreteValuationRing.addVal (Localization.AtPrime M)
      (algebraMap K[X] (Localization.AtPrime M) v₁) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hv₁M_unit
  rw [@Ring.ord_eq_addVal (Localization.AtPrime M) _ _ _
      (algebraMap K[X] (Localization.AtPrime M) (φ u)),
    @Ring.ord_eq_addVal (Localization.AtPrime M) _ _ _
      (algebraMap K[X] (Localization.AtPrime M) (φ v)),
    hu₁, hv₁, RingHom.map_mul, RingHom.map_mul, AddValuation.map_mul, AddValuation.map_mul,
    hval_v₁_zero, add_zero, ENat.toNat_add hval_d_fin hval_u₁_fin] at hordM_le
  omega

end PolynomialHomotopyHelpers

section PolynomialHomotopyMain

/-- At any generic-fiber codimension-one point $P$ ($P \cap R = (0)$), the pullback of every
rational function $g \in K(\mathrm{Spec}\,R)$ has order zero. -/
theorem ord_specPolynomialProj_of_comap_eq_bot (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (g : (Spec (.of R)).functionField)
    (P : CodimensionOnePoint (Spec (.of R[X])))
    (hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥) :
    (Spec (.of R[X])).ord ((specPolynomialProj R).functionFieldMap g) P = 0 :=
  ord_stalkMap_of_eq_genericPoint (specPolynomialProj R) P
    ((genericPoint_eq_bot_of_affine (.of R)).symm ▸ PrimeSpectrum.ext hbot) g

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- At an extended codimension-one point $y_{\mathfrak{p} R[X]}$, the order of vanishing of the
pullback of any rational function $g \in K(\mathrm{Spec}\,R)$ equals its order at
$y_{\mathfrak{p}}$. -/
theorem ord_specPolynomialProj_polynomialCodimOneMap
    (g : (Spec (.of R)).functionField) (y : CodimensionOnePoint (Spec (.of R))) :
    (Spec (.of R[X])).ord ((specPolynomialProj R).functionFieldMap g)
        (polynomialCodimOneMap R y) = (Spec (.of R)).ord g y := by
  have hy_eq := specPolynomialProj_polynomialCodimOneMap R y
  exact (ord_stalkMap_of_dvr (specPolynomialProj R) (polynomialCodimOneMap R y)
    (hy_eq.symm ▸ y.2) (map_maximalIdeal_specPolynomialProj y) g).trans
    (congrArg ((Spec (.of R)).ord g) hy_eq)

/-- **Principal-divisor compatibility of polynomial pullback.** -/
theorem polynomialWeilPullback_principalDivisor
    (g : Additive (Spec (.of R)).functionFieldˣ) :
    polynomialWeilPullback R
        ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).principalDivisor g) =
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).principalDivisor
        (Additive.ofMul (Units.map (specPolynomialProj R).functionFieldMap.hom.toMonoidHom
          (Additive.toMul g))) := by
  refine WeilDivisor.ext fun P ↦ ?_
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply, toMul_ofMul, Units.coe_map]
  by_cases hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥
  · rw [coeff_polynomialWeilPullback_of_comap_eq_bot R _ P hbot]
    exact (ord_specPolynomialProj_of_comap_eq_bot R _ P hbot).symm
  · obtain ⟨y, rfl⟩ := (range_polynomialCodimOneMap R).symm.subset hbot
    rw [coeff_polynomialWeilPullback_polynomialCodimOneMap,
      WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      orderAt_apply]
    exact (ord_specPolynomialProj_polynomialCodimOneMap R _ y).symm

/-- Induced homomorphism on Weil divisor class groups
$\pi^* : \mathrm{Cl}(\mathrm{Spec}\,R) \to \mathrm{Cl}(\mathrm{Spec}\,R[X])$. -/
def polynomialWeilClassGroupHom :
    (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme (Spec (.of R)))
    ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass.comp
      (polynomialWeilPullback R))
    fun g ↦ by
      simp only [AddMonoidHom.comp_apply, polynomialWeilPullback_principalDivisor,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Definitional unfolding of `polynomialWeilClassGroupHom`. -/
theorem polynomialWeilClassGroupHom_def :
    polynomialWeilClassGroupHom R =
      WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme (Spec (.of R)))
        ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass.comp
          (polynomialWeilPullback R))
        (fun g ↦ by
          simp only [AddMonoidHom.comp_apply, polynomialWeilPullback_principalDivisor,
            WeilDivisor.OrderSystem.divisorClass_principalDivisor]) := rfl

/-- Evaluation of `polynomialWeilClassGroupHom R` on the divisor class of `D`. -/
@[simp, grind =]
lemma polynomialWeilClassGroupHom_divisorClass (D : SchemeWeilDivisor (Spec (.of R))) :
    polynomialWeilClassGroupHom R
        ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass
        (polynomialWeilPullback R D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

private lemma exists_global_poly_for_genericFiber
    (P : CodimensionOnePoint (Spec (.of R[X])))
    (hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥) :
    have : Nonempty (⊤ : (Spec (.of R[X])).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    ∃ f : R[X], f ≠ 0 ∧
      (∀ Q : CodimensionOnePoint (Spec (.of R[X])),
        (Q.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥ → Q ≠ P →
        (Spec (.of R[X])).ord
          ((Spec (.of R[X])).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv f)) Q = 0) ∧
      (Spec (.of R[X])).ord
        ((Spec (.of R[X])).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv f)) P = 1 := by
  intro _
  let pP : PrimeSpectrum R[X] := P.1
  let K := FractionRing R
  have hhtP : pP.asIdeal.height = 1 := (idealHeight_eq_coheight (.of R[X]) pP).trans P.2
  have hup : pP.asIdeal.IsUpperTo (⊥ : _root_.Ideal R) :=
    _root_.Ideal.isUpperTo_bot_iff.mpr ⟨pP.isPrime, hbot,
      fun h0 ↦ zero_ne_one (by rw [h0, _root_.Ideal.height_bot] at hhtP; exact hhtP)⟩
  let qK := Polynomial.upperToBotEquivMonicIrreducible R K ⟨pP.asIdeal, hup⟩
  let _ : Algebra R[X] K[X] := Polynomial.algebra R K
  have _ : IsLocalization (Polynomial.nonZeroConstantSubmonoid R) K[X] :=
    Polynomial.isLocalization_nonZeroConstantSubmonoid R K
  have hspanK : _root_.Ideal.span {(qK : K[X])} = pP.asIdeal.map (algebraMap R[X] K[X]) :=
    Polynomial.span_upperToBotEquivMonicIrreducible_apply R K ⟨pP.asIdeal, hup⟩
  have hqK_mem : (qK : K[X]) ∈ pP.asIdeal.map (algebraMap R[X] K[X]) :=
    hspanK ▸ _root_.Ideal.mem_span_singleton_self _
  obtain ⟨⟨⟨f, hfP⟩, s⟩, hfs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Polynomial.nonZeroConstantSubmonoid R) K[X]).mp hqK_mem
  have hs_unit : IsUnit (algebraMap R[X] K[X] s) := IsLocalization.map_units K[X] s
  have hspan_f : pP.asIdeal.map (algebraMap R[X] K[X]) =
      _root_.Ideal.span {algebraMap R[X] K[X] f} :=
    hspanK.symm.trans (_root_.Ideal.span_singleton_eq_span_singleton.mpr
      ⟨hs_unit.unit, (congrArg ((qK : K[X]) * ·) (IsUnit.unit_spec hs_unit)).trans hfs⟩)
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, _root_.Ideal.span_singleton_eq_bot.mpr rfl] at hspan_f
    exact qK.2.1.ne_zero (_root_.Ideal.mem_bot.mp (hspan_f ▸ hqK_mem))
  refine ⟨f, hf0, fun Q hQbot hQP ↦ ?_, ?_⟩
  · let pQ : PrimeSpectrum R[X] := Q.1
    have : pQ.asIdeal.IsPrime := pQ.isPrime
    rw [ord_spec_global_section f Q]
    have hf_notQ : f ∉ pQ.asIdeal := fun hfQ ↦ by
      have hleK : pP.asIdeal.map (algebraMap R[X] K[X]) ≤ pQ.asIdeal.map (algebraMap R[X] K[X]) :=
        hspan_f ▸ (_root_.Ideal.span_singleton_le_iff_mem _).mpr (_root_.Ideal.mem_map_of_mem _ hfQ)
      have hle_iso : Polynomial.genericFiberOrderIso R K ⟨pP, hbot⟩ ≤
          Polynomial.genericFiberOrderIso R K ⟨pQ, hQbot⟩ := by
        change (Polynomial.genericFiberOrderIso R K ⟨pP, hbot⟩).asIdeal ≤
          (Polynomial.genericFiberOrderIso R K ⟨pQ, hQbot⟩).asIdeal
        rwa [Polynomial.genericFiberOrderIso_apply_asIdeal,
          Polynomial.genericFiberOrderIso_apply_asIdeal]
      exact hQP (Subtype.ext (PrimeSpectrum.ext
        (hup.eq_of_le ((Polynomial.genericFiberOrderIso R K).le_iff_le.mp hle_iso) hQbot))).symm
    rw [Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ pQ.asIdeal f).mpr hf_notQ),
      ENat.toNat_zero, Nat.cast_zero]
  · have : pP.asIdeal.IsPrime := pP.isPrime
    let L_P := Localization.AtPrime pP.asIdeal
    rw [ord_spec_global_section f P]
    have hmax : maximalIdeal L_P = _root_.Ideal.span {algebraMap R[X] L_P f} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pP.asIdeal L_P]
      refine le_antisymm (_root_.Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_)
        ((_root_.Ideal.span_singleton_le_iff_mem _).mpr (_root_.Ideal.mem_map_of_mem _ hfP))
      obtain ⟨hK, hhK⟩ := _root_.Ideal.mem_span_singleton.mp
        (hspan_f ▸ _root_.Ideal.mem_map_of_mem _ hg)
      obtain ⟨⟨h, t⟩, hht⟩ := IsLocalization.surj (Polynomial.nonZeroConstantSubmonoid R) hK
      have hht' : hK * algebraMap R[X] K[X] t.1 = algebraMap R[X] K[X] h := hht
      have hmulR : t.1 * g = f * h :=
        Polynomial.map_injective _ (IsFractionRing.injective R K) <| by
          change algebraMap R[X] K[X] (t.1 * g) = algebraMap R[X] K[X] (f * h)
          rw [map_mul, map_mul, hhK, mul_left_comm, mul_comm (algebraMap R[X] K[X] t.1) hK, hht']
      have ht_unit : IsUnit (algebraMap R[X] L_P t.1) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff L_P pP.asIdeal t.1).mpr
          (Set.disjoint_left.mp
            ((Polynomial.disjoint_nonZeroConstantSubmonoid_iff R).mpr hbot) t.2)
      rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_span_singleton]
      refine ⟨((ht_unit.unit⁻¹ : L_Pˣ) : L_P) * algebraMap R[X] L_P h, ht_unit.mul_left_cancel ?_⟩
      have h1 := congrArg (algebraMap R[X] L_P) hmulR
      rw [map_mul, map_mul] at h1; rw [h1]
      calc algebraMap R[X] L_P f * algebraMap R[X] L_P h
        _ = algebraMap R[X] L_P f *
              ((algebraMap R[X] L_P t.1 * ((ht_unit.unit⁻¹ : L_Pˣ) : L_P)) *
                algebraMap R[X] L_P h) := by rw [IsUnit.mul_val_inv ht_unit, one_mul]
        _ = algebraMap R[X] L_P t.1 *
              (algebraMap R[X] L_P f * (((ht_unit.unit⁻¹ : L_Pˣ) : L_P) *
                algebraMap R[X] L_P h)) := by ring
    have : IsDiscreteValuationRing L_P :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hhtP L_P
    rw [Ring.ord_of_irreducible ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax),
      ENat.toNat_one, Nat.cast_one]

/-- Surjectivity of $\pi^* : \mathrm{Cl}(\mathrm{Spec}\,R) \to \mathrm{Cl}(\mathrm{Spec}\,R[X])$. -/
theorem polynomialWeilClassGroupHom_surjective :
    Function.Surjective (polynomialWeilClassGroupHom R) := by
  intro c
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass_surjective c
  change (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass D ∈
    (polynomialWeilClassGroupHom R).range
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | single P m =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul]
    refine AddSubgroup.zsmul_mem _ ?_ m
    by_cases hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥
    · have : Nonempty (⊤ : (Spec (.of R[X])).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
      obtain ⟨f, hf0, hQ0, hP1⟩ := exists_global_poly_for_genericFiber R P hbot
      let eRX := (Scheme.ΓSpecIso (.of R[X])).commRingCatIsoToRingEquiv
      let sf : Γ(Spec (.of R[X]), ⊤) := (Scheme.ΓSpecIso (.of R[X])).inv f
      have hsf0 : (Spec (.of R[X])).germToFunctionField ⊤ sf ≠ 0 :=
        (map_ne_zero_iff _ ((Spec (.of R[X])).germToFunctionField_injective ⊤)).mpr
          ((map_ne_zero_iff eRX.symm eRX.symm.injective).mpr hf0)
      let E : SchemeWeilDivisor (Spec (.of R[X])) :=
        WeilDivisor.ofPoint P -
          (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).principalDivisor
            (Additive.ofMul (Units.mk0 _ hsf0))
      have hE_supp : ∀ Q ∈ E.support, Q ∈ Set.range (polynomialCodimOneMap R) := by
        intro Q hQ; rw [range_polynomialCodimOneMap, Set.mem_ofPred_eq]; intro hQbot
        apply WeilDivisor.mem_support_iff.mp hQ
        rw [WeilDivisor.coeff_sub, WeilDivisor.OrderSystem.coeff_principalDivisor,
          WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply, toMul_ofMul, Units.val_mk0]
        by_cases hQP : Q = P
        · subst hQP; rw [WeilDivisor.coeff_ofPoint_self, hP1, sub_self]
        · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, hQ0 Q hQbot hQP, sub_zero]
      let D₀ := WeilDivisor.pullback (polynomialCodimOneMap_injective R) E
      have hpush_D₀ : polynomialWeilPullback R D₀ = E := WeilDivisor.ext fun Q ↦ by
        by_cases hQ_mem : Q ∈ Set.range (polynomialCodimOneMap R)
        · obtain ⟨y, rfl⟩ := hQ_mem
          rw [coeff_polynomialWeilPullback_polynomialCodimOneMap]
          exact WeilDivisor.coeff_pullback (polynomialCodimOneMap_injective R) E y
        · have hQ_bot : (Q.1 : PrimeSpectrum R[X]).asIdeal.comap Polynomial.C = ⊥ := by
            rwa [range_polynomialCodimOneMap, Set.mem_ofPred_eq, not_not] at hQ_mem
          rw [coeff_polynomialWeilPullback_of_comap_eq_bot R D₀ Q hQ_bot]
          by_contra hE0
          exact hQ_mem (hE_supp Q (WeilDivisor.mem_support_iff.mpr (Ne.symm hE0)))
      refine ⟨(WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass D₀, ?_⟩
      rw [polynomialWeilClassGroupHom_divisorClass, hpush_D₀]
      dsimp only [E]; rw [map_sub, WeilDivisor.OrderSystem.divisorClass_principalDivisor, sub_zero]
    · obtain ⟨y, rfl⟩ := (range_polynomialCodimOneMap R).symm.subset hbot
      exact ⟨(WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass (WeilDivisor.ofPoint y),
        by rw [polynomialWeilClassGroupHom_divisorClass, polynomialWeilPullback_ofPoint]⟩

/-- Injectivity of $\pi^* : \mathrm{Cl}(\mathrm{Spec}\,R) \to \mathrm{Cl}(\mathrm{Spec}\,R[X])$. -/
theorem polynomialWeilClassGroupHom_injective :
    Function.Injective (polynomialWeilClassGroupHom R) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass_surjective c
  rw [polynomialWeilClassGroupHom_divisorClass,
    WeilDivisor.OrderSystem.divisorClass_eq_zero_iff] at hc
  obtain ⟨h_add, hh⟩ :=
    (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).mem_principalSubgroup.mp hc
  let h : (Spec (.of R[X])).functionFieldˣ := Additive.toMul h_add
  let X_RX := Spec (.of R[X]); let X_R := Spec (.of R)
  have : Nonempty (⊤ : X_RX.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have : Nonempty (⊤ : X_R.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have : IsFractionRing Γ(X_RX, ⊤) X_RX.functionField :=
    functionField_isFractionRing_of_isAffineOpen X_RX ⊤ (isAffineOpen_top _)
  obtain ⟨a_sec, b_sec, hb_sec, hab⟩ :=
    IsFractionRing.div_surjective (A := Γ(X_RX, ⊤)) (h : X_RX.functionField)
  let eRX := (Scheme.ΓSpecIso (.of R[X])).commRingCatIsoToRingEquiv
  let eR := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let a : R[X] := eRX a_sec; let b : R[X] := eRX b_sec
  have ha_sec : (Scheme.ΓSpecIso (.of R[X])).inv a = a_sec := eRX.symm_apply_apply a_sec
  have hb_sec' : (Scheme.ΓSpecIso (.of R[X])).inv b = b_sec := eRX.symm_apply_apply b_sec
  have ha0 : a ≠ 0 := fun h0 ↦ Units.ne_zero h <| by
    have : a_sec = 0 := by rw [← ha_sec, h0, map_zero]
    rw [← hab, this, map_zero, zero_div]
  have hb0 : b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb_sec (by rw [← hb_sec', h0, map_zero])
  have hord_gen : ∀ Q : CodimensionOnePoint X_RX,
      (Q.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥ →
      X_RX.ord (X_RX.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv a)) Q =
        X_RX.ord (X_RX.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R[X])).inv b)) Q := by
    intro Q hQbot; rw [ha_sec, hb_sec']
    have h0 : X_RX.ord (h : X_RX.functionField) Q = 0 := by
      have hcoeff := congrArg (fun E ↦ WeilDivisor.coeff E Q) hh
      rwa [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
        orderAt_apply, coeff_polynomialWeilPullback_of_comap_eq_bot R D Q hQbot] at hcoeff
    rw [← hab] at h0
    change X_RX.ord (X_RX.germToFunctionField ⊤ a_sec /
      X_RX.germToFunctionField ⊤ b_sec) Q = 0 at h0
    have hfa0 : X_RX.germToFunctionField ⊤ a_sec ≠ 0 :=
      (map_ne_zero_iff _ (X_RX.germToFunctionField_injective ⊤)).mpr fun hz ↦ ha0 (by simp [a, hz])
    have hfb0 : X_RX.germToFunctionField ⊤ b_sec ≠ 0 :=
      (map_ne_zero_iff _ (X_RX.germToFunctionField_injective ⊤)).mpr
        (nonZeroDivisors.ne_zero hb_sec)
    rw [div_eq_mul_inv, X_RX.ord_mul hfa0 (inv_ne_zero hfb0), Scheme.ord_inv] at h0; omega
  let K := FractionRing R
  have hspan_eq : _root_.Ideal.span {a.map (algebraMap R K)} =
      _root_.Ideal.span {b.map (algebraMap R K)} :=
    le_antisymm
      (_root_.Ideal.span_singleton_le_span_singleton.mpr
        (dvd_map_fractionRing_of_ord_le hb0 fun Q hQ ↦ (hord_gen Q hQ).ge))
      (_root_.Ideal.span_singleton_le_span_singleton.mpr
        (dvd_map_fractionRing_of_ord_le ha0 fun Q hQ ↦ (hord_gen Q hQ).le))
  obtain ⟨uK, huK⟩ := _root_.Ideal.span_singleton_eq_span_singleton.mp hspan_eq
  obtain ⟨cK, hcK⟩ : ∃ cK : Kˣ, (uK : K[X]) = Polynomial.C (cK : K) := by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp
      (Polynomial.natDegree_eq_zero_of_isUnit uK.isUnit)
    have hc_u : IsUnit c := Polynomial.isUnit_C.mp (by rw [hc]; exact uK.isUnit)
    exact ⟨hc_u.unit, by rw [IsUnit.unit_spec, hc]⟩
  obtain ⟨r₁, r₂, hr₂, hr_eq⟩ := IsFractionRing.div_surjective (A := R) (cK : K)
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ cK.ne_zero (by rw [← hr_eq, h0, map_zero, zero_div])
  have hr₂0 : (r₂ : R) ≠ 0 := nonZeroDivisors.ne_zero hr₂
  have hrelR : Polynomial.C (r₂ : R) * b = Polynomial.C r₁ * a := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    simp only [Polynomial.map_mul, Polynomial.map_C]
    have hb_eq : b.map (algebraMap R K) = a.map (algebraMap R K) * Polynomial.C (cK : K) :=
      hcK ▸ huK.symm
    rw [hb_eq, ← hr_eq]
    have hr₂K0 : algebraMap R K (r₂ : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₂0
    calc Polynomial.C (algebraMap R K (r₂ : R)) *
          (a.map (algebraMap R K) * Polynomial.C (algebraMap R K r₁ / algebraMap R K (r₂ : R)))
      _ = Polynomial.C (algebraMap R K (r₂ : R) *
            (algebraMap R K r₁ / algebraMap R K (r₂ : R))) * a.map (algebraMap R K) := by
            rw [Polynomial.C_mul]; ring
      _ = Polynomial.C (algebraMap R K r₁) * a.map (algebraMap R K) := by
            rw [mul_div_cancel₀ _ hr₂K0]
  have hs₁0 : X_R.germToFunctionField ⊤ (eR.symm r₁) ≠ 0 :=
    (map_ne_zero_iff _ (X_R.germToFunctionField_injective ⊤)).mpr
      ((map_ne_zero_iff eR.symm eR.symm.injective).mpr hr₁0)
  have hs₂0 : X_R.germToFunctionField ⊤ (eR.symm (r₂ : R)) ≠ 0 :=
    (map_ne_zero_iff _ (X_R.germToFunctionField_injective ⊤)).mpr
      ((map_ne_zero_iff eR.symm eR.symm.injective).mpr hr₂0)
  let g_unit : X_R.functionFieldˣ := Units.mk0 _ hs₂0 * (Units.mk0 _ hs₁0)⁻¹
  have hπg : (specPolynomialProj R).functionFieldMap (g_unit : X_R.functionField) =
      (h : X_RX.functionField) := by
    let π := specPolynomialProj R
    have hπs : ∀ r : R, π.functionFieldMap (X_R.germToFunctionField ⊤ (eR.symm r)) =
        X_RX.germToFunctionField ⊤ (eRX.symm (Polynomial.C r)) := fun r ↦ by
      refine (ConcreteCategory.congr_hom (π.germToFunctionField_functionFieldMap ⊤)
        (eR.symm r)).trans (congrArg (X_RX.germToFunctionField ⊤) ?_)
      apply eRX.injective; rw [eRX.apply_symm_apply]
      exact (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
        (eR.symm r)).trans (congrArg Polynomial.C (eR.apply_symm_apply r))
    change π.functionFieldMap.hom
      (X_R.germToFunctionField ⊤ (eR.symm (r₂ : R)) *
        (X_R.germToFunctionField ⊤ (eR.symm r₁))⁻¹) = _
    rw [map_mul, map_inv₀]
    change π.functionFieldMap (X_R.germToFunctionField ⊤ (eR.symm (r₂ : R))) *
      (π.functionFieldMap (X_R.germToFunctionField ⊤ (eR.symm r₁)))⁻¹ = _
    rw [hπs (r₂ : R), hπs r₁, ← hab]
    change X_RX.germToFunctionField ⊤ (eRX.symm (Polynomial.C (r₂ : R))) *
      (X_RX.germToFunctionField ⊤ (eRX.symm (Polynomial.C r₁)))⁻¹ =
      X_RX.germToFunctionField ⊤ a_sec / X_RX.germToFunctionField ⊤ b_sec
    have hc₁0 : X_RX.germToFunctionField ⊤ (eRX.symm (Polynomial.C r₁)) ≠ 0 :=
      hπs r₁ ▸ (map_ne_zero_iff π.functionFieldMap.hom π.functionFieldMap.hom.injective).mpr hs₁0
    have hfb0 : X_RX.germToFunctionField ⊤ b_sec ≠ 0 :=
      (map_ne_zero_iff _ (X_RX.germToFunctionField_injective ⊤)).mpr
        (nonZeroDivisors.ne_zero hb_sec)
    have ha_s : eRX.symm a = a_sec := ha_sec
    have hb_s : eRX.symm b = b_sec := hb_sec'
    rw [← div_eq_mul_inv, div_eq_div_iff hc₁0 hfb0, ← map_mul, ← map_mul,
      ← ha_s, ← hb_s, ← map_mul, ← map_mul, hrelR, mul_comm]
  rw [WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    WeilDivisor.OrderSystem.mem_principalSubgroup]
  refine ⟨Additive.ofMul g_unit, WeilDivisor.ext fun y ↦ ?_⟩
  have hpull_eq : polynomialWeilPullback R
      ((WeilDivisor.OrderSystem.ofScheme X_R).principalDivisor (Additive.ofMul g_unit)) =
      polynomialWeilPullback R D := by
    rw [polynomialWeilPullback_principalDivisor, ← hh]; congr 1
    exact Additive.toMul.injective (Units.ext hπg)
  simpa only [coeff_polynomialWeilPullback_polynomialCodimOneMap] using
    congrArg (fun E ↦ WeilDivisor.coeff E (polynomialCodimOneMap R y)) hpull_eq

/-- **Gauss–Nagata polynomial homotopy invariance ($\mathrm{Cl}(\mathrm{Spec}\,R) \simeq_+
\mathrm{Cl}(\mathrm{Spec}\,R[X])$).** Over any Noetherian integrally closed domain $R$, extending
prime Weil divisors along $\mathrm{Spec}(R[X]) \to \mathrm{Spec}(R)$ induces an isomorphism of Weil
divisor class groups. -/
def polynomialWeilClassGroupEquiv :
    (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).ClassGroup :=
  AddEquiv.ofBijective (polynomialWeilClassGroupHom R)
    ⟨polynomialWeilClassGroupHom_injective R, polynomialWeilClassGroupHom_surjective R⟩

/-- Definitional unfolding of `polynomialWeilClassGroupEquiv`. -/
theorem polynomialWeilClassGroupEquiv_def
    (c : (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup) :
    polynomialWeilClassGroupEquiv R c = polynomialWeilClassGroupHom R c := rfl

/-- Forward evaluation of `polynomialWeilClassGroupEquiv R` agrees with
`polynomialWeilClassGroupHom R`. -/
@[simp, grind =] lemma polynomialWeilClassGroupEquiv_apply
    (c : (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup) :
    polynomialWeilClassGroupEquiv R c = polynomialWeilClassGroupHom R c := rfl

/-- Action of `polynomialWeilClassGroupEquiv` on the class of a Weil divisor `D`. -/
@[grind =]
theorem polynomialWeilClassGroupEquiv_divisorClass (D : SchemeWeilDivisor (Spec (.of R))) :
    polynomialWeilClassGroupEquiv R
        ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R[X]))).divisorClass
        (polynomialWeilPullback R D) :=
  polynomialWeilClassGroupHom_divisorClass R D

end PolynomialHomotopyMain

section MultivariatePolynomialHomotopy

private instance instIsDominantIsoHom {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ≅ Y) : IsDominant e.hom :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)

private instance instIsDominantIsoInv {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ≅ Y) : IsDominant e.inv :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.inv)

/-- Equivalence of codimension-one points induced by an isomorphism of schemes `X ≅ Y`. -/
def isoCodimOneEquiv {X Y : Scheme.{u}} (e : X ≅ Y) :
    CodimensionOnePoint X ≃ CodimensionOnePoint Y where
  toFun x := ⟨e.hom x.1, (coheight_eq_of_isOpenImmersion e.hom).trans x.2⟩
  invFun y := ⟨e.inv y.1, (coheight_eq_of_isOpenImmersion e.inv).trans y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- The underlying point of `isoCodimOneEquiv e x` is `e.hom x`. -/
@[simp, grind =]
lemma isoCodimOneEquiv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : CodimensionOnePoint X) :
    (isoCodimOneEquiv e x : Y) = e.hom x.1 := rfl

/-- The underlying point of `(isoCodimOneEquiv e).symm y` is `e.inv y`. -/
@[simp, grind =]
lemma isoCodimOneEquiv_symm_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : CodimensionOnePoint Y) :
    ((isoCodimOneEquiv e).symm y : X) = e.inv y.1 := rfl

/-- Congruence of `Scheme.Hom.functionFieldMap` along morphism equality. -/
theorem functionFieldMap_congr {W Z : Scheme.{u}} [IsIntegral W] [IsIntegral Z]
    {f₁ f₂ : W ⟶ Z} [IsDominant f₁] [IsDominant f₂] (h : f₁ = f₂) :
    f₁.functionFieldMap = f₂.functionFieldMap := by subst h; rfl

/-- Ring isomorphism of function fields induced by a scheme isomorphism `X ≅ Y`. -/
def isoFunctionFieldEquiv {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ≅ Y) : Y.functionField ≃+* X.functionField where
  toFun := e.hom.functionFieldMap.hom
  invFun := e.inv.functionFieldMap.hom
  left_inv g := ConcreteCategory.congr_hom
    ((Scheme.Hom.functionFieldMap_comp e.inv e.hom).symm.trans
      ((functionFieldMap_congr e.inv_hom_id).trans Scheme.Hom.functionFieldMap_id)) g
  right_inv g := ConcreteCategory.congr_hom
    ((Scheme.Hom.functionFieldMap_comp e.hom e.inv).symm.trans
      ((functionFieldMap_congr e.hom_inv_id).trans Scheme.Hom.functionFieldMap_id)) g
  map_mul' := map_mul _
  map_add' := map_add _

/-- Forward evaluation of `isoFunctionFieldEquiv e` is pullback along `e.hom`. -/
@[simp, grind =]
lemma isoFunctionFieldEquiv_apply {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ≅ Y) (g : Y.functionField) :
    isoFunctionFieldEquiv e g = e.hom.functionFieldMap g := rfl

/-- Inverse evaluation of `isoFunctionFieldEquiv e` is pullback along `e.inv`. -/
@[simp, grind =]
lemma isoFunctionFieldEquiv_symm_apply {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X ≅ Y) (g : X.functionField) :
    (isoFunctionFieldEquiv e).symm g = e.inv.functionFieldMap g := rfl

/-- Isomorphism of Weil divisor class groups induced by an isomorphism of Noetherian integral
schemes `X ≅ Y`. -/
@[no_expose]
def isoWeilClassGroupEquiv {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] (e : X ≅ Y) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup :=
  let φ : Additive X.functionFieldˣ ≃+ Additive Y.functionFieldˣ :=
    MulEquiv.toAdditive (Units.mapEquiv (isoFunctionFieldEquiv e).symm.toMulEquiv)
  WeilDivisor.OrderSystem.classGroupCongr
    (S := WeilDivisor.OrderSystem.ofScheme X) (T := WeilDivisor.OrderSystem.ofScheme Y)
    (isoCodimOneEquiv e) φ fun g ↦ by
    ext y
    rw [Finsupp.domCongr_apply, WeilDivisor.coeff, Finsupp.equivMapDomain_apply,
      ← WeilDivisor.coeff, WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, WeilDivisor.OrderSystem.ofScheme_ord,
      orderAt_apply, orderAt_apply]
    have hval : ((Additive.toMul (φ g) : Y.functionFieldˣ) : Y.functionField) =
        e.inv.functionFieldMap ((Additive.toMul g : X.functionFieldˣ) : X.functionField) := rfl
    rw [hval, isoCodimOneEquiv_symm_apply]
    exact (Scheme.ord_functionFieldMap e.inv
      ((Additive.toMul g : X.functionFieldˣ) : X.functionField) y.1).symm

/-- Evaluation of `isoWeilClassGroupEquiv e` on the divisor class of a Weil divisor `D`. -/
@[simp, grind =]
lemma isoWeilClassGroupEquiv_divisorClass {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (e : X ≅ Y) (D : SchemeWeilDivisor X) :
    isoWeilClassGroupEquiv e ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme Y).divisorClass
        (Finsupp.domCongr (isoCodimOneEquiv e) D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D

/-- Scheme isomorphism `Spec B ≅ Spec A` induced by a ring isomorphism `A ≃+* B`. -/
def ringEquivSpecIso {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (.of B) ≅ Spec (.of A) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := RingHom.ext e.apply_symm_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := RingHom.ext e.symm_apply_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- Forward morphism of `ringEquivSpecIso e`. -/
@[simp, grind =]
lemma ringEquivSpecIso_hom {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (ringEquivSpecIso e).hom = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

/-- Inverse morphism of `ringEquivSpecIso e`. -/
@[simp, grind =]
lemma ringEquivSpecIso_inv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (ringEquivSpecIso e).inv = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

/-- **Multivariate Gauss–Nagata polynomial homotopy invariance
($\mathrm{Cl}(\mathrm{Spec}\,R) \simeq_+ \mathrm{Cl}(\mathrm{Spec}\,R[T_1, \dots, T_n])$).** -/
def mvPolynomialWeilClassGroupEquiv (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] :
    ∀ n : ℕ, (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of (MvPolynomial (Fin n) R)))).ClassGroup
  | 0 => isoWeilClassGroupEquiv
      (ringEquivSpecIso (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv)
  | n + 1 =>
    (mvPolynomialWeilClassGroupEquiv R n).trans
      ((polynomialWeilClassGroupEquiv (MvPolynomial (Fin n) R)).trans
        (isoWeilClassGroupEquiv
          (ringEquivSpecIso (MvPolynomial.finSuccEquiv R n).toRingEquiv)))

/-- Base case (`n = 0`) of `mvPolynomialWeilClassGroupEquiv R`. -/
@[simp, grind =] lemma mvPolynomialWeilClassGroupEquiv_zero (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    mvPolynomialWeilClassGroupEquiv R 0 =
      isoWeilClassGroupEquiv
        (ringEquivSpecIso (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv) := rfl

/-- Inductive step (`n + 1`) of `mvPolynomialWeilClassGroupEquiv R`. -/
@[simp, grind =] lemma mvPolynomialWeilClassGroupEquiv_succ (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (n : ℕ) :
    mvPolynomialWeilClassGroupEquiv R (n + 1) =
      (mvPolynomialWeilClassGroupEquiv R n).trans
        ((polynomialWeilClassGroupEquiv (MvPolynomial (Fin n) R)).trans
          (isoWeilClassGroupEquiv
            (ringEquivSpecIso (MvPolynomial.finSuccEquiv R n).toRingEquiv))) := rfl

/-- Over any field $K$, $\mathrm{Spec}(K)$ has no codimension-one points. -/
theorem isEmpty_codimensionOnePoint_spec_field (K : Type u) [Field K] :
    IsEmpty (CodimensionOnePoint (Spec (.of K))) :=
  ⟨fun y ↦ by
    have hht : (y.1 : PrimeSpectrum K).asIdeal.height = 1 :=
      (idealHeight_eq_coheight (.of K) y.1).trans y.2
    have hbot : (y.1 : PrimeSpectrum K).asIdeal = ⊥ :=
      (_root_.Ideal.eq_bot_or_top _).resolve_right (y.1 : PrimeSpectrum K).isPrime.ne_top
    rw [hbot, _root_.Ideal.height_bot] at hht; exact zero_ne_one hht⟩

/-- Over any field $K$, the Weil divisor class group $\mathrm{Cl}(\mathrm{Spec}\,K)$ is trivial. -/
instance subsingleton_weilClassGroup_spec_field (K : Type u) [Field K] :
    Subsingleton (WeilDivisor.OrderSystem.ofScheme (Spec (.of K))).ClassGroup :=
  have := isEmpty_codimensionOnePoint_spec_field K
  ⟨fun a b ↦ by
    obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme (Spec (.of K))).divisorClass_surjective a
    obtain ⟨E, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme (Spec (.of K))).divisorClass_surjective b
    exact congrArg _ (Subsingleton.elim D E)⟩

/-- **Vanishing of the Weil divisor class group of affine $n$-space over a field:**
$\mathrm{Cl}(\mathbb{A}^n_K) = \mathrm{Cl}(\mathrm{Spec}\,K[T_1, \dots, T_n]) = 0$. -/
instance subsingleton_weilClassGroup_spec_mvPolynomial (K : Type u) [Field K] (n : ℕ) :
    Subsingleton
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of (MvPolynomial (Fin n) K)))).ClassGroup :=
  (mvPolynomialWeilClassGroupEquiv K n).symm.toEquiv.subsingleton

end MultivariatePolynomialHomotopy

section HomotopyWitnesses

/-- Arithmetic polynomial homotopy witness: `Cl(Spec ℤ[T₁, …, Tₙ])` is trivial for every `n : ℕ`. -/
scoped instance instSubsingletonWeilClassGroupSpecMvPolynomialInt (n : ℕ) :
    Subsingleton
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of (MvPolynomial (Fin n) ℤ)))).ClassGroup :=
  (mvPolynomialWeilClassGroupEquiv ℤ n).symm.toEquiv.subsingleton

/-- Nontrivial univariate homotopy witness: `Cl(Spec R_cone(ℚ)[X])` is nontrivial (`≃+ ZMod 2`). -/
scoped instance instNontrivialWeilClassGroupSpecPolynomialQuadricConeRat :
    Nontrivial (WeilDivisor.OrderSystem.ofScheme (Spec (.of (QuadricConeRing ℚ)[X]))).ClassGroup :=
  (polynomialWeilClassGroupEquiv (QuadricConeRing ℚ)).symm.toEquiv.nontrivial

/-- Nontrivial multivariate homotopy witness: `Cl(Spec R_cone(ℚ)[T₁, …, Tₙ])` is nontrivial. -/
scoped instance instNontrivialWeilClassGroupSpecMvPolynomialQuadricConeRat (n : ℕ) :
    Nontrivial (WeilDivisor.OrderSystem.ofScheme
      (Spec (.of (MvPolynomial (Fin n) (QuadricConeRing ℚ))))).ClassGroup :=
  (mvPolynomialWeilClassGroupEquiv (QuadricConeRing ℚ) n).symm.toEquiv.nontrivial

end HomotopyWitnesses
end SchemeWeilDivisor
end
end TauCeti.AlgebraicGeometry
