/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

import PaperLib.FieldTheory.GaloisCohomology.CohomologicalDimension
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow

/-!
# Galois Cohomology and Profinite Structure over Finite Fields

For a finite field $K$ of cardinality $q = |K|$, the absolute arithmetic Frobenius automorphism
$\mathrm{Frob}_K : K^{\mathrm{sep}} \to K^{\mathrm{sep}}$, $x \mapsto x^q$, generates a dense
infinite-order cyclic subgroup of the absolute Galois group
$G_K = \mathrm{Gal}(K^{\mathrm{sep}} / K)$ and identifies $G_K$ (as well as
$\mathrm{Gal}(\overline{K} / K)$) canonically with the profinite integers $\widehat{\mathbb{Z}}$ as
topological groups.

Transporting profinite cohomological invariants along $G_K \simeq \widehat{\mathbb{Z}}$ gives
$\mathrm{cd}_\ell(G_K) = 1$ for every prime $\ell$, $\mathrm{cd}(G_K) = 1$, and
$H^1_{\mathrm{cont}}(G_K, \mathbb{F}_\ell) \simeq \mathbb{Z}/\ell\mathbb{Z}$. Moreover, evaluating
continuous $1$-cocycles at $\mathrm{Frob}_K$ injects $H^1_{\mathrm{cont}}(G_K, M)$ into the
Frobenius coinvariants $M / (\mathrm{Frob}_K - 1)M$ for every $T_1$ topological $G_K$-module $M$,
and yields an isomorphism whenever $M$ is discrete and torsion (whereas on trivial torsion-free
coefficients $\mathbb{Z}$ the map $0 = H^1_{\mathrm{cont}}(G_K, \mathbb{Z}) \to \mathbb{Z}$ fails
to be surjective). Finally, in every degree $n \ge 2$, continuous Galois cohomology
$H^n_{\mathrm{cont}}(G_K, M)$ vanishes for every discrete continuous torsion $G_K$-module $M$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius`: the arithmetic Frobenius automorphism
  $x \mapsto x^{|K|}$ in `TauCeti.AbsoluteGaloisGroup K`.
* `PaperLib.FieldTheory.GaloisCohomology.absoluteGaloisGroupEquivZHat`,
  `PaperLib.FieldTheory.GaloisCohomology.fieldAbsoluteGaloisGroupEquivZHat`: canonical topological
  group isomorphisms `AbsoluteGaloisGroup K ≃ₜ* zHat` and
  `Field.absoluteGaloisGroup K ≃ₜ* zHat` sending arithmetic Frobenius to `TauCeti.zHat.gen`.
* `PaperLib.FieldTheory.GaloisCohomology.cohomFpOneAbsoluteGaloisEquivZMod`: canonical
  `ZMod ℓ`-linear equivalence
  $H^1_{\mathrm{cont}}(G_K, \mathbb{F}_\ell) \simeq \mathbb{Z}/\ell\mathbb{Z}$.
* `PaperLib.FieldTheory.GaloisCohomology.frobeniusDiff`,
  `PaperLib.FieldTheory.GaloisCohomology.FrobeniusCoinvariants`,
  `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom`,
  `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Equiv`,
  `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1EquivOfFinite`: Frobenius difference map
  $m \mapsto \mathrm{Frob}_K \cdot m - m$, coinvariant quotient $M / (\mathrm{Frob}_K - 1)M$,
  cocycle evaluation homomorphism, and torsion isomorphism.

## Main results

* `PaperLib.FieldTheory.GaloisCohomology.fixedField_zpowers_absoluteFrobenius`,
  `PaperLib.FieldTheory.GaloisCohomology.topologicalClosure_zpowers_absoluteFrobenius`,
  `PaperLib.FieldTheory.GaloisCohomology.orderOf_restrictNormalHom_absoluteFrobenius`,
  `PaperLib.FieldTheory.GaloisCohomology.not_isOfFinOrder_absoluteFrobenius`: fixed field, density,
  finite-level order, and infinite order of arithmetic Frobenius.
* `PaperLib.FieldTheory.GaloisCohomology.restrictNormalHom_absoluteGaloisGroupEquivZHat_symm`,
  `PaperLib.FieldTheory.GaloisCohomology.mem_fixingSubgroup_absoluteGaloisGroupEquivZHat_symm_iff`:
  finite-level restriction compatibility of `G_K ≃ₜ* zHat`.
* Cohomological dimension $\mathrm{cd}_\ell(G_K) = 1$, $\mathrm{cd}(G_K) = 1$, and
  $\dim_{\mathbb{F}_\ell} H^1_{\mathrm{cont}}(G_K, \mathbb{F}_\ell) = 1$:
  `PaperLib.FieldTheory.GaloisCohomology.cohomologicalDimensionAt_absoluteGaloisGroup_of_finite`,
`PaperLib.FieldTheory.GaloisCohomology.cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_of_finite`
  (and
  `PaperLib.FieldTheory.GaloisCohomology.cohomologicalDimension_absoluteGaloisGroup_of_finite`,
  `PaperLib.FieldTheory.GaloisCohomology.cohomologicalDimension_fieldAbsoluteGaloisGroup_of_finite`,
  `PaperLib.FieldTheory.GaloisCohomology.finrank_cohomFp_one_absoluteGaloisGroup_of_finite`).
* `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom_injective`,
  `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom_surjective_of_isAddTorsion`,
  `PaperLib.FieldTheory.GaloisCohomology.not_surjective_frobEvalH1Hom_ulift_int_of_smul_eq_self`:
  unconditional injectivity of Frobenius evaluation, surjectivity on discrete torsion modules, and
  sharpness on trivial torsion-free `ULift ℤ`.
* Vanishing of $H^{n+2}_{\mathrm{cont}}(G_K, M)$ for every discrete continuous torsion
  $G_K$-module $M$:
`PaperLib.FieldTheory.GaloisCohomology.subsingleton_continuousCohomology_succ_succ_of_isAddTorsion`
  and
  `PaperLib.FieldTheory.GaloisCohomology.isZero_continuousCohomology_succ_succ_of_isAddTorsion`.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Publications de l'Université de Nancago
  VIII, Hermann, Paris, Ch. XIII, §1, Props. 1--2, MR354618.
* J.-P. Serre, *Galois Cohomology* (1997), Springer-Verlag, Berlin, Ch. I, §3.4 and Ch. II, §3.1.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields* (2008), 2nd ed.,
  Grundlehren der mathematischen Wissenschaften 323, Springer-Verlag, Berlin, Ch. I, §7 (1.7.7)
  and Ch. III, §3.

## Tags

Galois cohomology, finite field, arithmetic Frobenius, profinite integers, cohomological dimension
-/

public section

noncomputable section

namespace PaperLib.FieldTheory.GaloisCohomology

open TauCeti CategoryTheory IntermediateField ContCohomology Additive

universe u v w

/-! ### Arithmetic Frobenius and the isomorphism `G_K ≃ₜ* zHat` -/

section GaloisZHat

/-- The **absolute arithmetic Frobenius automorphism** of a finite field $K$, acting on the
separable closure $K^{\mathrm{sep}}$ by $x \mapsto x^{|K|}$. -/
def absoluteFrobenius (K : Type u) [Field K] [Finite K] : AbsoluteGaloisGroup K :=
  let _ := Fintype.ofFinite K
  FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)

/-- Unfolded definition of `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius` in terms of
`FiniteField.frobeniusAlgEquivOfAlgebraic`. -/
theorem absoluteFrobenius_def (K : Type u) [Field K] [Finite K] :
    absoluteFrobenius K =
      (let _ := Fintype.ofFinite K
       FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)) :=
  (rfl)

/-- Arithmetic Frobenius raises each element of `SeparableClosure K` to the `Nat.card K`-th
power. -/
@[simp, grind =]
theorem absoluteFrobenius_apply {K : Type u} [Field K] [Finite K] (x : SeparableClosure K) :
    absoluteFrobenius K x = x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  change FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K) x = x ^ Nat.card K
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- Iterating `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` `n` times sends `x` to
`x ^ (Nat.card K ^ n)`. -/
@[simp, grind =]
theorem absoluteFrobenius_iterate_apply {K : Type u} [Field K] [Finite K] (n : ℕ)
    (x : SeparableClosure K) :
    (⇑(absoluteFrobenius K))^[n] x = x ^ (Nat.card K ^ n) := by
  let _ := Fintype.ofFinite K
  change (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)))^[n] x =
    x ^ (Nat.card K ^ n)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]

/-- The `n`-th power of `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` sends `x` to
`x ^ (Nat.card K ^ n)`. -/
@[simp, grind =]
theorem absoluteFrobenius_pow_apply {K : Type u} [Field K] [Finite K] (n : ℕ)
    (x : SeparableClosure K) :
    (absoluteFrobenius K ^ n) x = x ^ (Nat.card K ^ n) := by
  rw [AlgEquiv.coe_pow, absoluteFrobenius_iterate_apply]

/-- Over a finite field $K$, the elements of $K^{\mathrm{sep}}$ fixed by arithmetic Frobenius are
precisely the base field $K$. -/
theorem fixedField_zpowers_absoluteFrobenius (K : Type u) [Field K] [Finite K] :
    fixedField (Subgroup.zpowers (absoluteFrobenius K)) = ⊥ := by
  let _ := Fintype.ofFinite K
  have h1 := finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow K (SeparableClosure K)
    one_ne_zero
  rw [pow_one] at h1
  exact IntermediateField.finrank_eq_one_iff.mp h1

/-- The cyclic subgroup generated by `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius` is
dense in `AbsoluteGaloisGroup K` for the Krull topology. -/
theorem topologicalClosure_zpowers_absoluteFrobenius (K : Type u) [Field K] [Finite K] :
    (Subgroup.zpowers (absoluteFrobenius K)).topologicalClosure = ⊤ := by
  set H := Subgroup.zpowers (absoluteFrobenius K)
  have h : (fixedField H.topologicalClosure).fixingSubgroup = H.topologicalClosure :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, H.isClosed_topologicalClosure⟩
  have hbot : fixedField H.topologicalClosure = ⊥ :=
    eq_bot_iff.2 ((fixedField_antitone H.le_topologicalClosure).trans
      (fixedField_zpowers_absoluteFrobenius K).le)
  rw [← h, hbot, fixingSubgroup_bot]

private theorem restrictNormalHom_absoluteFrobenius {K : Type u} [Field K] [Finite K]
    (E : IntermediateField K (SeparableClosure K)) [Normal K E] :
    AlgEquiv.restrictNormalHom E (absoluteFrobenius K) =
      (let _ := Fintype.ofFinite K; FiniteField.frobeniusAlgEquivOfAlgebraic K E) := by
  let _ := Fintype.ofFinite K
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply, absoluteFrobenius_apply]
  change (x : SeparableClosure K) ^ Nat.card K =
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E x : SeparableClosure K)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card,
    SubmonoidClass.coe_pow]

/-- Restricting `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius` to a finite normal
intermediate extension $E / K$ inside $K^{\mathrm{sep}}$ gives an automorphism of order
$[E : K]$. -/
theorem orderOf_restrictNormalHom_absoluteFrobenius {K : Type u} [Field K] [Finite K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [Normal K E] :
    orderOf (AlgEquiv.restrictNormalHom E (absoluteFrobenius K)) = Module.finrank K E := by
  let _ := Fintype.ofFinite K
  have : Finite E := Module.finite_of_finite K
  rw [restrictNormalHom_absoluteFrobenius, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

private theorem mem_zpowers_quotientGenerator
    (H : FiniteIndexNormalSubgroup (ULift.{w} (Multiplicative ℤ))) :
    ∀ x : ULift.{w} (Multiplicative ℤ) ⧸ H.toSubgroup,
      x ∈ Subgroup.zpowers
        (QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1))) := by
  have hf : zpowersHom _ (QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1)) :
      ULift.{w} (Multiplicative ℤ) ⧸ H.toSubgroup) =
      (QuotientGroup.mk' H.toSubgroup).comp MulEquiv.ulift.symm.toMonoidHom :=
    MonoidHom.ext_mint rfl
  rw [← Subgroup.eq_top_iff', ← Subgroup.range_zpowersHom, hf, MonoidHom.range_eq_top]
  exact (QuotientGroup.mk'_surjective _).comp MulEquiv.ulift.symm.surjective

private theorem exists_finiteQuotient_absoluteFrobenius (K : Type u) [Field K] [Finite K] :
    ∀ H : FiniteIndexNormalSubgroup (ULift.{u} (Multiplicative ℤ)),
      @Exists
        (@ContinuousMonoidHom (AbsoluteGaloisGroup K)
          (ULift.{u} (Multiplicative ℤ) ⧸ H.toSubgroup) _ _ _ ⊥)
        (fun q ↦ q (absoluteFrobenius K) =
          QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1))) := by
  let _ := Fintype.ofFinite K
  intro H
  let Q := ULift.{u} (Multiplicative ℤ) ⧸ H.toSubgroup
  let _ : TopologicalSpace Q := ⊥
  let _ : DiscreteTopology Q := ⟨rfl⟩
  let gQ : Q := QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1))
  let n := Nat.card Q
  have hn : n ≠ 0 := Nat.ne_zero_of_lt Nat.card_pos
  let E : IntermediateField K (SeparableClosure K) :=
    fixedField (Subgroup.zpowers (absoluteFrobenius K ^ n))
  have hfinrank : Module.finrank K E = n :=
    finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow K (SeparableClosure K) hn
  have : FiniteDimensional K E :=
    Module.finite_of_finrank_pos (hfinrank ▸ Nat.pos_of_ne_zero hn)
  have : Finite E := Module.finite_of_finite K
  let r : AbsoluteGaloisGroup K →ₜ* Gal(E/K) :=
    ⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩
  have hcardE : Nat.card Gal(E/K) = n :=
    (IsGalois.card_aut_eq_finrank K E).trans hfinrank
  have hgenE : ∀ x : Gal(E/K), x ∈ Subgroup.zpowers (r (absoluteFrobenius K)) := by
    rw [← (Subgroup.zpowers (r (absoluteFrobenius K))).eq_top_iff',
      ← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers]
    change orderOf (AlgEquiv.restrictNormalHom E (absoluteFrobenius K)) = Nat.card Gal(E/K)
    rw [orderOf_restrictNormalHom_absoluteFrobenius E, hfinrank, hcardE]
  have hgenQ : ∀ x : Q, x ∈ Subgroup.zpowers gQ :=
    mem_zpowers_quotientGenerator H
  let eE : Multiplicative (ZMod n) ≃* Gal(E/K) :=
    zmodMulEquivOfGenerator hgenE hcardE
  let eQ : Multiplicative (ZMod n) ≃* Q :=
    zmodMulEquivOfGenerator hgenQ rfl
  let e : Gal(E/K) ≃* Q := eE.symm.trans eQ
  let ec : Gal(E/K) →ₜ* Q := ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  refine ⟨ec.comp r, ?_⟩
  change eQ (eE.symm (r (absoluteFrobenius K))) = gQ
  rw [zmodMulEquivOfGenerator_symm_apply_generator hgenE hcardE,
    zmodMulEquivOfGenerator_apply_ofAdd_one hgenQ rfl]

private theorem absoluteFrobeniusLift_bijective (K : Type u) [Field K] [Finite K] :
    Function.Bijective (zHat.lift (absoluteFrobenius K) : zHat.{u} →ₜ* AbsoluteGaloisGroup K) :=
  ⟨zHat.lift_injective_of_finite_quotients _ (exists_finiteQuotient_absoluteFrobenius K),
    zHat.lift_surjective _ (topologicalClosure_zpowers_absoluteFrobenius K)⟩

/-- The canonical topological group isomorphism `AbsoluteGaloisGroup K ≃ₜ* zHat` over a finite
field $K$, sending arithmetic Frobenius
`PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` to the canonical generator
`zHat.gen`. -/
def absoluteGaloisGroupEquivZHat (K : Type u) [Field K] [Finite K] :
    AbsoluteGaloisGroup K ≃ₜ* zHat.{u} := by
  let f : zHat.{u} →ₜ* AbsoluteGaloisGroup K := zHat.lift (absoluteFrobenius K)
  have hf := absoluteFrobeniusLift_bijective K
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  let e : zHat.{u} ≃ₜ* AbsoluteGaloisGroup K :=
    ContinuousMulEquiv.mk (MulEquiv.ofBijective f.toMonoidHom hf) f.continuous
      (f.continuous.continuous_symm_of_equiv_compact_to_t2
        (f := (MulEquiv.ofBijective f.toMonoidHom hf).toEquiv))
  exact e.symm

/-- The inverse of `PaperLib.FieldTheory.GaloisCohomology.absoluteGaloisGroupEquivZHat K` sends
`zHat.gen` to `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K`. -/
@[simp, grind =]
theorem absoluteGaloisGroupEquivZHat_symm_apply_gen (K : Type u) [Field K] [Finite K] :
    (absoluteGaloisGroupEquivZHat K).symm zHat.gen = absoluteFrobenius K := by
  rw [absoluteGaloisGroupEquivZHat, ContinuousMulEquiv.symm_symm]
  exact zHat.lift_gen _

/-- `PaperLib.FieldTheory.GaloisCohomology.absoluteGaloisGroupEquivZHat K` sends
`PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` to `zHat.gen`. -/
@[simp, grind =]
theorem absoluteGaloisGroupEquivZHat_apply_absoluteFrobenius (K : Type u) [Field K] [Finite K] :
    absoluteGaloisGroupEquivZHat K (absoluteFrobenius K) = zHat.gen := by
  apply (absoluteGaloisGroupEquivZHat K).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply, absoluteGaloisGroupEquivZHat_symm_apply_gen]

/-- Integral powers of the canonical generator of `zHat` correspond under
`(absoluteGaloisGroupEquivZHat K).symm` to the same powers of arithmetic Frobenius. -/
@[grind =]
theorem absoluteGaloisGroupEquivZHat_symm_apply_ofInt (K : Type u) [Field K] [Finite K] (n : ℤ) :
    (absoluteGaloisGroupEquivZHat K).symm (zHat.ofInt (Multiplicative.ofAdd n)) =
      absoluteFrobenius K ^ n := by
  rw [zHat.ofInt_ofAdd, map_zpow, absoluteGaloisGroupEquivZHat_symm_apply_gen]

open scoped IsMulCommutative in
/-- The absolute Galois group of a finite field is commutative, being isomorphic to `zHat`. -/
scoped instance instIsMulCommutativeAbsoluteGaloisGroupOfFinite (K : Type u) [Field K] [Finite K] :
    IsMulCommutative (AbsoluteGaloisGroup K) :=
  ⟨⟨fun a b ↦ (absoluteGaloisGroupEquivZHat K).injective (by
    rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- Arithmetic Frobenius `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` has infinite
order in `AbsoluteGaloisGroup K`. -/
theorem not_isOfFinOrder_absoluteFrobenius (K : Type u) [Field K] [Finite K] :
    ¬ IsOfFinOrder (absoluteFrobenius K) := by
  refine injective_zpow_iff_not_isOfFinOrder.1 fun m n h ↦ ?_
  simp only [← absoluteGaloisGroupEquivZHat_symm_apply_ofInt] at h
  exact Multiplicative.ofAdd.injective (zHat.ofInt_injective
    ((absoluteGaloisGroupEquivZHat K).symm.injective h))

/-- The canonical topological group isomorphism `Field.absoluteGaloisGroup K ≃ₜ* zHat` over a
finite field $K$, obtained by composing `TauCeti.absoluteGaloisGroupRestrictEquiv` with
`PaperLib.FieldTheory.GaloisCohomology.absoluteGaloisGroupEquivZHat`. -/
def fieldAbsoluteGaloisGroupEquivZHat (K : Type u) [Field K] [Finite K] :
    Field.absoluteGaloisGroup K ≃ₜ* zHat.{u} :=
  (absoluteGaloisGroupRestrictEquiv K).trans (absoluteGaloisGroupEquivZHat K)

/-- Unfolded definition of
`PaperLib.FieldTheory.GaloisCohomology.fieldAbsoluteGaloisGroupEquivZHat`. -/
theorem fieldAbsoluteGaloisGroupEquivZHat_def (K : Type u) [Field K] [Finite K] :
    fieldAbsoluteGaloisGroupEquivZHat K =
      (absoluteGaloisGroupRestrictEquiv K).trans (absoluteGaloisGroupEquivZHat K) :=
  (rfl)

/-- `PaperLib.FieldTheory.GaloisCohomology.fieldAbsoluteGaloisGroupEquivZHat K` sends the lifted
arithmetic Frobenius to `zHat.gen`. -/
@[simp, grind =]
theorem fieldAbsoluteGaloisGroupEquivZHat_apply_symm_absoluteFrobenius (K : Type u) [Field K]
    [Finite K] :
    fieldAbsoluteGaloisGroupEquivZHat K
      ((absoluteGaloisGroupRestrictEquiv K).symm (absoluteFrobenius K)) = zHat.gen := by
  rw [fieldAbsoluteGaloisGroupEquivZHat, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, absoluteGaloisGroupEquivZHat_apply_absoluteFrobenius]

/-- The inverse of `PaperLib.FieldTheory.GaloisCohomology.fieldAbsoluteGaloisGroupEquivZHat K`
sends `zHat.gen` to the lifted arithmetic Frobenius. -/
@[simp, grind =]
theorem fieldAbsoluteGaloisGroupEquivZHat_symm_apply_gen (K : Type u) [Field K] [Finite K] :
    (fieldAbsoluteGaloisGroupEquivZHat K).symm zHat.gen =
      (absoluteGaloisGroupRestrictEquiv K).symm (absoluteFrobenius K) := by
  rw [fieldAbsoluteGaloisGroupEquivZHat, ContinuousMulEquiv.symm_trans_apply,
    absoluteGaloisGroupEquivZHat_symm_apply_gen]

/-- Integral powers of the canonical generator of `zHat` correspond under
`(fieldAbsoluteGaloisGroupEquivZHat K).symm` to the lifted powers of arithmetic Frobenius. -/
@[grind =]
theorem fieldAbsoluteGaloisGroupEquivZHat_symm_apply_ofInt (K : Type u) [Field K] [Finite K]
    (n : ℤ) :
    (fieldAbsoluteGaloisGroupEquivZHat K).symm (zHat.ofInt (Multiplicative.ofAdd n)) =
      (absoluteGaloisGroupRestrictEquiv K).symm (absoluteFrobenius K ^ n) := by
  rw [fieldAbsoluteGaloisGroupEquivZHat, ContinuousMulEquiv.symm_trans_apply,
    absoluteGaloisGroupEquivZHat_symm_apply_ofInt]

/-- **Finite-level compatibility of `AbsoluteGaloisGroup K ≃ₜ* zHat`.** For any finite Galois
intermediate field $E / K$ inside $K^{\mathrm{sep}}$ of degree $r = [E : K]$ and any
$a \in \widehat{\mathbb{Z}}$, the automorphism `(absoluteGaloisGroupEquivZHat K).symm a` restricts
on $E$ to the $(a \bmod r)$-th power of restricted arithmetic Frobenius. -/
theorem restrictNormalHom_absoluteGaloisGroupEquivZHat_symm {K : Type u} [Field K] [Finite K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (a : zHat.{u}) :
    AlgEquiv.restrictNormalHom E ((absoluteGaloisGroupEquivZHat K).symm a) =
      (AlgEquiv.restrictNormalHom E (absoluteFrobenius K)) ^
        (zHat.toZMod ⟨Module.finrank K E, Module.finrank_pos⟩ (Additive.ofMul a)).val := by
  let r : AbsoluteGaloisGroup K →ₜ* Gal(E/K) :=
    ⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩
  have hsymm : ((absoluteGaloisGroupEquivZHat K).symm : zHat.{u} →ₜ* AbsoluteGaloisGroup K) =
      zHat.lift (absoluteFrobenius K) :=
    zHat.lift_unique _ _ (absoluteGaloisGroupEquivZHat_symm_apply_gen K)
  let d : ℕ+ := ⟨Module.finrank K E, Module.finrank_pos⟩
  have hr : r (absoluteFrobenius K) ^ (d : ℕ) = 1 := by
    change AlgEquiv.restrictNormalHom E (absoluteFrobenius K) ^ Module.finrank K E = 1
    rw [← orderOf_restrictNormalHom_absoluteFrobenius E]
    exact pow_orderOf_eq_one _
  calc r ((absoluteGaloisGroupEquivZHat K).symm a)
      = r (zHat.lift (absoluteFrobenius K) a) := by
        rw [← hsymm, ContinuousMonoidHom.coe_coe]
    _ = zpowHat (r (absoluteFrobenius K)) (Additive.ofMul a) := by
        rw [zHat.map_lift, zpowHat_def, toMul_ofMul]
    _ = r (absoluteFrobenius K) ^ (zHat.toZMod d (Additive.ofMul a)).val := by
        rw [zpowHat_eq_pow_val_toZMod hr]

/-- For any finite Galois intermediate field $E / K$ inside $K^{\mathrm{sep}}$ of degree
$r = [E : K]$ and any $a \in \widehat{\mathbb{Z}}$, the automorphism
`(absoluteGaloisGroupEquivZHat K).symm a` fixes $E$ pointwise if and only if $a$ reduces to $0$ in
$\mathbb{Z}/r\mathbb{Z}$. -/
theorem mem_fixingSubgroup_absoluteGaloisGroupEquivZHat_symm_iff {K : Type u} [Field K] [Finite K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (a : zHat.{u}) :
    (absoluteGaloisGroupEquivZHat K).symm a ∈ E.fixingSubgroup ↔
      zHat.toZMod ⟨Module.finrank K E, Module.finrank_pos⟩ (Additive.ofMul a) = 0 := by
  set d : ℕ+ := ⟨Module.finrank K E, Module.finrank_pos⟩
  rw [← IntermediateField.restrictNormalHom_ker E, MonoidHom.mem_ker,
    restrictNormalHom_absoluteGaloisGroupEquivZHat_symm E a,
    ← orderOf_dvd_iff_pow_eq_one, orderOf_restrictNormalHom_absoluteFrobenius E]
  change (d : ℕ) ∣ (zHat.toZMod d (Additive.ofMul a)).val ↔ zHat.toZMod d (Additive.ofMul a) = 0
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

end GaloisZHat

/-! ### Cohomological dimension and `𝔽_ℓ`-cohomology over finite fields -/

section CohomologicalDimension

/-- For every finite field $K$ and every prime $\ell$, the $\ell$-cohomological dimension of
`AbsoluteGaloisGroup K` equals $1$. -/
@[scoped simp]
theorem cohomologicalDimensionAt_absoluteGaloisGroup_of_finite (K : Type u) [Field K] [Finite K]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) = 1 :=
  (cohomologicalDimensionAt_congr (absoluteGaloisGroupEquivZHat K)).trans
    (zHat.cohomologicalDimensionAt_eq_one ℓ)

/-- For every finite field $K$ and every prime $\ell$, the $\ell$-cohomological dimension of
`Field.absoluteGaloisGroup K` equals $1$. -/
@[scoped simp]
theorem cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_of_finite (K : Type u) [Field K]
    [Finite K] (ℓ : ℕ) [Fact ℓ.Prime] :
    cohomologicalDimensionAt.{u} ℓ (Field.absoluteGaloisGroup K) = 1 :=
  (cohomologicalDimensionAt_congr (fieldAbsoluteGaloisGroupEquivZHat K)).trans
    (zHat.cohomologicalDimensionAt_eq_one ℓ)

/-- For every finite field $K$, the total cohomological dimension of `AbsoluteGaloisGroup K`
equals $1$. -/
@[scoped simp]
theorem cohomologicalDimension_absoluteGaloisGroup_of_finite (K : Type u) [Field K] [Finite K] :
    cohomologicalDimension.{u} (AbsoluteGaloisGroup K) = 1 :=
  (cohomologicalDimension_congr (absoluteGaloisGroupEquivZHat K)).trans
    zHat.cohomologicalDimension_eq_one

/-- For every finite field $K$, the total cohomological dimension of `Field.absoluteGaloisGroup K`
equals $1$. -/
@[scoped simp]
theorem cohomologicalDimension_fieldAbsoluteGaloisGroup_of_finite (K : Type u) [Field K]
    [Finite K] :
    cohomologicalDimension.{u} (Field.absoluteGaloisGroup K) = 1 :=
  (cohomologicalDimension_congr (fieldAbsoluteGaloisGroupEquivZHat K)).trans
    zHat.cohomologicalDimension_eq_one

/-- Canonical `ZMod ℓ`-linear equivalence
$H^1_{\mathrm{cont}}(G_K, \mathbb{Z}/\ell\mathbb{Z}) \simeq \mathbb{Z}/\ell\mathbb{Z}$ over a
finite field $K$ for $\ell \ne 0$, normalized by evaluation at arithmetic Frobenius. -/
def cohomFpOneAbsoluteGaloisEquivZMod (K : Type u) [Field K] [Finite K] (ℓ : ℕ) [NeZero ℓ] :
    cohomFp ℓ (AbsoluteGaloisGroup K) 1 ≃ₗ[ZMod ℓ] ZMod ℓ :=
  (cohomFpLinearEquiv ℓ (absoluteGaloisGroupEquivZHat K) 1).trans (zHat.cohomFpOneEquivZMod ℓ)

/-- Unfolded definition of
`PaperLib.FieldTheory.GaloisCohomology.cohomFpOneAbsoluteGaloisEquivZMod`. -/
theorem cohomFpOneAbsoluteGaloisEquivZMod_def (K : Type u) [Field K] [Finite K] (ℓ : ℕ)
    [NeZero ℓ] :
    cohomFpOneAbsoluteGaloisEquivZMod K ℓ =
      (cohomFpLinearEquiv ℓ (absoluteGaloisGroupEquivZHat K) 1).trans
        (zHat.cohomFpOneEquivZMod ℓ) :=
  (rfl)

/-- Forward evaluation of
`PaperLib.FieldTheory.GaloisCohomology.cohomFpOneAbsoluteGaloisEquivZMod`. -/
@[simp]
theorem cohomFpOneAbsoluteGaloisEquivZMod_apply (K : Type u) [Field K] [Finite K] (ℓ : ℕ)
    [NeZero ℓ] (x : cohomFp ℓ (AbsoluteGaloisGroup K) 1) :
    cohomFpOneAbsoluteGaloisEquivZMod K ℓ x =
      zHat.cohomFpOneEquivZMod ℓ (cohomFpLinearEquiv ℓ (absoluteGaloisGroupEquivZHat K) 1 x) :=
  (rfl)

/-- Inverse evaluation of
`PaperLib.FieldTheory.GaloisCohomology.cohomFpOneAbsoluteGaloisEquivZMod`. -/
@[simp]
theorem cohomFpOneAbsoluteGaloisEquivZMod_symm_apply (K : Type u) [Field K] [Finite K] (ℓ : ℕ)
    [NeZero ℓ] (a : ZMod ℓ) :
    (cohomFpOneAbsoluteGaloisEquivZMod K ℓ).symm a =
      (cohomFpLinearEquiv ℓ (absoluteGaloisGroupEquivZHat K) 1).symm
        ((zHat.cohomFpOneEquivZMod ℓ).symm a) :=
  (rfl)

/-- For every finite field $K$ and every prime $\ell$, canonical continuous degree-one cohomology
$H^1_{\mathrm{cont}}(G_K, \mathbb{F}_\ell)$ has $\mathbb{F}_\ell$-dimension $1$. -/
@[scoped simp]
theorem finrank_cohomFp_one_absoluteGaloisGroup_of_finite (K : Type u) [Field K] [Finite K]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (ZMod ℓ) (cohomFp ℓ (AbsoluteGaloisGroup K) 1) = 1 :=
  (cohomFpOneAbsoluteGaloisEquivZMod K ℓ).finrank_eq.trans (Module.finrank_self (ZMod ℓ))

end CohomologicalDimension

/-! ### Frobenius coinvariants and degree-one continuous cohomology -/

section FrobeniusCoinvariants

/-- The **Frobenius difference endomorphism** $\Delta_K : M \to M$,
$m \mapsto \mathrm{Frob}_K \cdot m - m$, of an additive $G_K$-module $M$ over a finite field $K$. -/
def frobeniusDiff (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] : M →+ M where
  toFun m := absoluteFrobenius K • m - m
  map_zero' := by simp
  map_add' a b := by simp only [smul_add]; abel

/-- Unfolded function formula for `PaperLib.FieldTheory.GaloisCohomology.frobeniusDiff`. -/
theorem frobeniusDiff_def (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] :
    ⇑(frobeniusDiff K M) = fun m ↦ absoluteFrobenius K • m - m :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.FieldTheory.GaloisCohomology.frobeniusDiff K M` as
`absoluteFrobenius K • m - m`. -/
@[simp, grind =]
theorem frobeniusDiff_apply (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] (m : M) :
    frobeniusDiff K M m = absoluteFrobenius K • m - m :=
  (rfl)

/-- The **Frobenius coinvariants** $M / (\mathrm{Frob}_K - 1)M$ of an additive $G_K$-module $M$ over
a finite field $K$. -/
abbrev FrobeniusCoinvariants (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] : Type v :=
  M ⧸ (frobeniusDiff K M).range

/-- The cocycle evaluation homomorphism
$\mathrm{ev}_{\mathrm{Frob}_K} : H^1_{\mathrm{cont}}(G_K, M) \to M / (\mathrm{Frob}_K - 1)M$ sending
the class of a continuous $1$-cocycle $c$ to the coinvariant class of $c(\mathrm{Frob}_K)$. -/
def frobEvalH1Hom (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    ContCohomology.H1 (AbsoluteGaloisGroup K) M →+ FrobeniusCoinvariants K M :=
  QuotientAddGroup.lift
    ((ContCohomology.B1 (AbsoluteGaloisGroup K) M).addSubgroupOf
      (ContCohomology.Z1 (AbsoluteGaloisGroup K) M))
    ((QuotientAddGroup.mk' (frobeniusDiff K M).range).comp
      ((Pi.evalAddMonoidHom (fun _ : AbsoluteGaloisGroup K ↦ M) (absoluteFrobenius K)).comp
        (ContCohomology.Z1 (AbsoluteGaloisGroup K) M).subtype))
    (by
      intro c hc
      rw [AddSubgroup.mem_addSubgroupOf, ContCohomology.mem_B1_iff] at hc
      obtain ⟨m, hm⟩ := hc
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨m, hm (absoluteFrobenius K)⟩)

/-- `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom K M` evaluates a cocycle class at
`PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K`. -/
@[simp, grind =]
theorem frobEvalH1Hom_mk (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (c : ContCohomology.Z1 (AbsoluteGaloisGroup K) M) :
    frobEvalH1Hom K M (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) =
      QuotientAddGroup.mk ((c : AbsoluteGaloisGroup K → M) (absoluteFrobenius K)) :=
  (rfl)

/-- **Unconditional injectivity of Frobenius evaluation on `H¹`.** For any topological $G_K$-module
$M$ satisfying `T1Space M` (in particular any discrete continuous $G_K$-module), evaluating
continuous $1$-cocycles at `PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` injects
$H^1_{\mathrm{cont}}(G_K, M)$ into $M / (\mathrm{Frob}_K - 1)M$. -/
theorem frobEvalH1Hom_injective (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    Function.Injective (frobEvalH1Hom K M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [frobEvalH1Hom_mk, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff]
    set S : Set (AbsoluteGaloisGroup K) := {absoluteFrobenius K}
    have hgen : (Subgroup.closure S).topologicalClosure = ⊤ := by
      rw [← Subgroup.zpowers_eq_closure]
      exact topologicalClosure_zpowers_absoluteFrobenius K
    have heq := ContCohomology.eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top c.2
      (ContCohomology.B1_le_Z1 (AbsoluteGaloisGroup K) M (ContCohomology.d0_mem_B1 m)) hgen (by
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        subst hg
        rw [ContCohomology.d0_apply, ← frobeniusDiff_apply]
        exact hm.symm)
    exact ⟨m, fun g ↦ by simpa only [ContCohomology.d0_apply] using (congrFun heq g).symm⟩

private theorem exists_toZMod_ker_smul_eq_self (K : Type u) [Field K] [Finite K] {M : Type v}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (m : M) :
    ∃ r : ℕ+, ∀ g : AbsoluteGaloisGroup K,
      zHat.toZMod r (Additive.ofMul (absoluteGaloisGroupEquivZHat K g)) = 0 → g • m = m := by
  obtain ⟨U₀, hU₀⟩ := exists_openNormalSubgroup_smul_eq_self (G := AbsoluteGaloisGroup K) m
  let Uhat : OpenNormalSubgroup zHat.{u} :=
    { toSubgroup := U₀.toSubgroup.comap (absoluteGaloisGroupEquivZHat K).symm.toMonoidHom
      isOpen' := U₀.isOpen.preimage (absoluteGaloisGroupEquivZHat K).symm.continuous
      isNormal' := Subgroup.Normal.comap U₀.isNormal' _ }
  obtain ⟨r, _, hψ₀⟩ := zHat.exists_monoidHom_mk_eq_toZMod Uhat
  refine ⟨r, fun g hg ↦ hU₀ g ?_⟩
  have hmem : absoluteGaloisGroupEquivZHat K g ∈ Uhat.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff]
    have h1 := hψ₀ (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))
    rw [toMul_ofMul, hg, ofAdd_zero, map_one] at h1
    exact h1
  change (absoluteGaloisGroupEquivZHat K).symm (absoluteGaloisGroupEquivZHat K g) ∈ U₀.toSubgroup
    at hmem
  rwa [ContinuousMulEquiv.symm_apply_apply] at hmem

private theorem absoluteFrobenius_pow_smul_mod {K : Type u} [Field K] [Finite K] {M : Type v}
    [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] {m : M} {r : ℕ+}
    (hpow_r : (absoluteFrobenius K ^ (r : ℕ)) • m = m) (i : ℕ) :
    (absoluteFrobenius K ^ i) • m = (absoluteFrobenius K ^ (i % (r : ℕ))) • m := by
  have hpow_r_iter (q : ℕ) : ((absoluteFrobenius K ^ (r : ℕ)) ^ q) • m = m := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', mul_smul, ih, hpow_r]
  conv_lhs => rw [← Nat.div_add_mod i (r : ℕ)]
  rw [Nat.add_comm, pow_add, mul_smul, pow_mul, hpow_r_iter]

private theorem sum_range_absoluteFrobenius_pow_smul_eq_zero {K : Type u} [Field K] [Finite K]
    {M : Type v} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] {m : M} {r : ℕ+}
    {e : ℕ} (hpow_r : (absoluteFrobenius K ^ (r : ℕ)) • m = m) (hem : e • m = 0) :
    ∑ i ∈ Finset.range ((r : ℕ) * e), (absoluteFrobenius K ^ i) • m = 0 := by
  have hsplit : ∀ k : ℕ,
      ∑ i ∈ Finset.range ((r : ℕ) * k), (absoluteFrobenius K ^ i) • m =
        k • ∑ i ∈ Finset.range (r : ℕ), (absoluteFrobenius K ^ i) • m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [absoluteFrobenius_pow_smul_mod hpow_r ((r : ℕ) * k + j), Nat.mul_add_mod_self_left,
        ← absoluteFrobenius_pow_smul_mod hpow_r j]
  rw [hsplit e, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_comm, hem, smul_zero]

private theorem smul_eq_absoluteFrobenius_pow_of_ker {K : Type u} [Field K] [Finite K]
    {M : Type v} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] {m : M}
    {r N : ℕ+} (hdvd : (r : ℕ) ∣ (N : ℕ))
    (hker_r : ∀ g : AbsoluteGaloisGroup K,
      zHat.toZMod r (Additive.ofMul (absoluteGaloisGroupEquivZHat K g)) = 0 → g • m = m)
    (g : AbsoluteGaloisGroup K) :
    g • m = (absoluteFrobenius K ^
      (zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))).val) • m := by
  set ψg := zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))
  set k := ψg.val
  have hfix : ((absoluteFrobenius K ^ k)⁻¹ * g) • m = m := by
    apply hker_r
    have hcast := (zHat.cast_toZMod (m := r) (n := N) hdvd
      (Additive.ofMul (absoluteGaloisGroupEquivZHat K ((absoluteFrobenius K ^ k)⁻¹ * g)))).symm
    rw [hcast]
    have hN : zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K
        ((absoluteFrobenius K ^ k)⁻¹ * g))) = 0 := by
      rw [map_mul, map_inv, map_pow, absoluteGaloisGroupEquivZHat_apply_absoluteFrobenius,
        ofMul_mul, ofMul_inv, ofMul_pow, zHat.ofMul_gen, nsmul_one, map_add, map_neg,
        map_natCast]
      change -((k : ℕ) : ZMod N) + ψg = 0
      rw [ZMod.natCast_zmod_val, neg_add_cancel]
    rw [hN, ZMod.cast_zero]
  calc g • m = ((absoluteFrobenius K ^ k) * ((absoluteFrobenius K ^ k)⁻¹ * g)) • m := by
        rw [mul_inv_cancel_left]
    _ = (absoluteFrobenius K ^ k) • m := by rw [mul_smul, hfix]

private theorem isCocycle₁_frobeniusOrbitSum {K : Type u} [Field K] [Finite K] {M : Type v}
    [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] {m : M} {r N : ℕ+}
    (hdvd : (r : ℕ) ∣ (N : ℕ))
    (hker_r : ∀ g : AbsoluteGaloisGroup K,
      zHat.toZMod r (Additive.ofMul (absoluteGaloisGroupEquivZHat K g)) = 0 → g • m = m)
    (hpow_r : (absoluteFrobenius K ^ (r : ℕ)) • m = m)
    (hsum_N : ∑ i ∈ Finset.range (N : ℕ), (absoluteFrobenius K ^ i) • m = 0) :
    groupCohomology.IsCocycle₁ (fun g : AbsoluteGaloisGroup K ↦
      ∑ i ∈ Finset.range
        (zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))).val,
        (absoluteFrobenius K ^ i) • m) := by
  let ψ : AbsoluteGaloisGroup K → ZMod N :=
    fun g ↦ zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))
  have hψ_mul (g h : AbsoluteGaloisGroup K) : ψ (g * h) = ψ g + ψ h := by
    simp only [ψ, map_mul, ofMul_mul, map_add]
  have hact_pow (g : AbsoluteGaloisGroup K) (j : ℕ) :
      g • ((absoluteFrobenius K ^ j) • m) =
        (absoluteFrobenius K ^ ((ψ g).val + j)) • m := by
    rw [← mul_smul, mul_comm' g _, mul_smul,
      smul_eq_absoluteFrobenius_pow_of_ker hdvd hker_r g, ← mul_smul, ← pow_add, add_comm]
  have hpow_mod_N (i : ℕ) :
      (absoluteFrobenius K ^ i) • m = (absoluteFrobenius K ^ (i % (N : ℕ))) • m := by
    rw [absoluteFrobenius_pow_smul_mod hpow_r i,
      absoluteFrobenius_pow_smul_mod hpow_r (i % (N : ℕ))]
    congr 2
    exact (Nat.mod_mod_of_dvd i hdvd).symm
  intro g h
  rw [Finset.smul_sum]
  have hshift :
      (∑ x ∈ Finset.range (ψ h).val, g • (absoluteFrobenius K ^ x) • m) +
        ∑ x ∈ Finset.range (ψ g).val, (absoluteFrobenius K ^ x) • m =
        ∑ x ∈ Finset.range ((ψ g).val + (ψ h).val), (absoluteFrobenius K ^ x) • m := by
    rw [Finset.sum_range_add, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hact_pow g j
  change ∑ x ∈ Finset.range (ψ (g * h)).val, (absoluteFrobenius K ^ x) • m =
      (∑ x ∈ Finset.range (ψ h).val, g • (absoluteFrobenius K ^ x) • m) +
        ∑ x ∈ Finset.range (ψ g).val, (absoluteFrobenius K ^ x) • m
  rw [hshift, hψ_mul, ZMod.val_add]
  set s := (ψ g).val + (ψ h).val
  have hs_lt : s < 2 * (N : ℕ) := by
    have hg_lt : (ψ g).val < (N : ℕ) := ZMod.val_lt _
    have hh_lt : (ψ h).val < (N : ℕ) := ZMod.val_lt _
    omega
  by_cases hlt : s < (N : ℕ)
  · rw [Nat.mod_eq_of_lt hlt]
  · have hmod : s % (N : ℕ) = s - (N : ℕ) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hs_eq : s = (N : ℕ) + (s - (N : ℕ)) := by omega
    rw [hmod]
    conv_rhs => rw [hs_eq, Finset.sum_range_add, hsum_N, zero_add]
    symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpow_mod_N ((N : ℕ) + j), Nat.add_mod_left, ← hpow_mod_N j]

private theorem exists_Z1_apply_absoluteFrobenius_eq_of_isAddTorsion (K : Type u) [Field K]
    [Finite K] (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (hM : IsAddTorsion M) (m : M) :
    ∃ c : ContCohomology.Z1 (AbsoluteGaloisGroup K) M,
      (c : AbsoluteGaloisGroup K → M) (absoluteFrobenius K) = m := by
  -- Step 1: Find a finite modulus `N = r * e` killing both the Galois action on `m` and `m`.
  obtain ⟨r, hker_r⟩ := exists_toZMod_ker_smul_eq_self K m
  obtain ⟨e, he_pos, hem⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hM m)
  let N : ℕ+ := ⟨(r : ℕ) * e, Nat.mul_pos r.pos he_pos⟩
  have hpow_r : (absoluteFrobenius K ^ (r : ℕ)) • m = m := by
    apply hker_r
    rw [map_pow, absoluteGaloisGroupEquivZHat_apply_absoluteFrobenius, ofMul_pow, zHat.ofMul_gen,
      nsmul_one, map_natCast, ZMod.natCast_self]
  have hsum_N : ∑ i ∈ Finset.range (N : ℕ), (absoluteFrobenius K ^ i) • m = 0 :=
    sum_range_absoluteFrobenius_pow_smul_eq_zero hpow_r hem
  -- Step 2: Define the orbit-sum map `c` modulo `N` and verify continuity and the cocycle law.
  let ψ : AbsoluteGaloisGroup K → ZMod N :=
    fun g ↦ zHat.toZMod N (Additive.ofMul (absoluteGaloisGroupEquivZHat K g))
  have hψ_cont : Continuous ψ :=
    (zHat.continuous_toZMod N).comp
      (continuous_ofMul.comp (absoluteGaloisGroupEquivZHat K).continuous)
  have hψ_frob : ψ (absoluteFrobenius K) = 1 := by
    simp only [ψ, absoluteGaloisGroupEquivZHat_apply_absoluteFrobenius, zHat.ofMul_gen, map_one]
  let c : AbsoluteGaloisGroup K → M :=
    fun g ↦ ∑ i ∈ Finset.range (ψ g).val, (absoluteFrobenius K ^ i) • m
  have hc_cont : Continuous c :=
    (continuous_of_discreteTopology (f := fun z : ZMod N ↦
      ∑ i ∈ Finset.range z.val, (absoluteFrobenius K ^ i) • m)).comp hψ_cont
  have hc_coc : groupCohomology.IsCocycle₁ c :=
    isCocycle₁_frobeniusOrbitSum (dvd_mul_right (r : ℕ) e) hker_r hpow_r hsum_N
  -- Step 3: Evaluate `c` at `absoluteFrobenius K`.
  refine ⟨⟨c, ContCohomology.mem_Z1_iff.mpr ⟨hc_cont, hc_coc⟩⟩, ?_⟩
  dsimp only [c]
  by_cases hN1 : (N : ℕ) = 1
  · have he1 : e = 1 := Nat.eq_one_of_mul_eq_one_left (hN1 : (r : ℕ) * e = 1)
    have hm0 : m = 0 := by
      rw [he1, one_nsmul] at hem
      exact hem
    rw [hm0]
    exact Finset.sum_eq_zero fun _ _ ↦ smul_zero _
  · have hNgt1 : 1 < (N : ℕ) := by
      have hpos : 0 < (N : ℕ) := N.pos
      omega
    have : Fact (1 < (N : ℕ)) := ⟨hNgt1⟩
    rw [hψ_frob, ZMod.val_one, Finset.sum_range_one, pow_zero, one_smul]

/-- For every discrete continuous torsion $G_K$-module $M$ over a finite field $K$, cocycle
evaluation `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom K M` is surjective onto
`FrobeniusCoinvariants K M`. -/
theorem frobEvalH1Hom_surjective_of_isAddTorsion (K : Type u) [Field K] [Finite K]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (hM : IsAddTorsion M) :
    Function.Surjective (frobEvalH1Hom K M) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H m =>
    obtain ⟨c, hc⟩ := exists_Z1_apply_absoluteFrobenius_eq_of_isAddTorsion K M hM m
    exact ⟨(c : ContCohomology.H1 (AbsoluteGaloisGroup K) M), by rw [frobEvalH1Hom_mk, hc]⟩

/-- **Frobenius coinvariant isomorphism for `H¹` on torsion coefficients.** Over a finite field $K$,
evaluating continuous $1$-cocycles at
`PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` induces an additive group isomorphism
$H^1_{\mathrm{cont}}(G_K, M) \simeq+ M / (\mathrm{Frob}_K - 1)M$ for every discrete continuous
torsion $G_K$-module $M$. -/
def frobEvalH1Equiv (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] (hM : IsAddTorsion M) :
    ContCohomology.H1 (AbsoluteGaloisGroup K) M ≃+ FrobeniusCoinvariants K M :=
  AddEquiv.ofBijective (frobEvalH1Hom K M)
    ⟨frobEvalH1Hom_injective K M, frobEvalH1Hom_surjective_of_isAddTorsion K M hM⟩

/-- Forward evaluation of `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Equiv` agrees with
`PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom`. -/
@[simp, grind =]
theorem frobEvalH1Equiv_apply (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] (hM : IsAddTorsion M)
    (x : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    frobEvalH1Equiv K M hM x = frobEvalH1Hom K M x :=
  (rfl)

/-- Explicit formula for `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Equiv` on the class of
a continuous `1`-cocycle. -/
@[grind =]
theorem frobEvalH1Equiv_mk (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] (hM : IsAddTorsion M)
    (c : ContCohomology.Z1 (AbsoluteGaloisGroup K) M) :
    frobEvalH1Equiv K M hM (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) =
      QuotientAddGroup.mk ((c : AbsoluteGaloisGroup K → M) (absoluteFrobenius K)) :=
  (rfl)

/-- Over a finite field $K$, evaluating continuous $1$-cocycles at
`PaperLib.FieldTheory.GaloisCohomology.absoluteFrobenius K` induces an additive group isomorphism
$H^1_{\mathrm{cont}}(G_K, M) \simeq+ M / (\mathrm{Frob}_K - 1)M$ for every finite discrete
continuous $G_K$-module $M$. -/
def frobEvalH1EquivOfFinite (K : Type u) [Field K] [Finite K] (M : Type v) [AddCommGroup M]
    [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    ContCohomology.H1 (AbsoluteGaloisGroup K) M ≃+ FrobeniusCoinvariants K M :=
  frobEvalH1Equiv K M fun _ ↦ isOfFinAddOrder_of_finite _

/-- Forward evaluation of `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1EquivOfFinite` agrees
with `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom`. -/
@[simp, grind =]
theorem frobEvalH1EquivOfFinite_apply (K : Type u) [Field K] [Finite K] (M : Type v)
    [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (x : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    frobEvalH1EquivOfFinite K M x = frobEvalH1Hom K M x :=
  (rfl)

end FrobeniusCoinvariants

/-! ### Sharpness on torsion-free trivial integer coefficients -/

section TorsionFreeSharpness

/-- For any trivial action of $G_K$ on discrete `ULift.{u} ℤ`, degree-one continuous cohomology
`ContCohomology.H1 (AbsoluteGaloisGroup K) (ULift.{u} ℤ)` vanishes. -/
theorem subsingleton_H1_ulift_int_of_smul_eq_self (K : Type u) [Field K] [Finite K]
    [DistribMulAction (AbsoluteGaloisGroup K) (ULift.{u} ℤ)]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ULift.{u} ℤ)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : ULift.{u} ℤ), g • x = x) :
    Subsingleton (ContCohomology.H1 (AbsoluteGaloisGroup K) (ULift.{u} ℤ)) := by
  have : IsAddTorsionFree (ULift.{u} ℤ) :=
    Function.Injective.isAddTorsionFree
      (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom ULift.down_injective
  exact ContCohomology.subsingleton_H1_of_isAddTorsionFree htriv

/-- For any trivial action of $G_K$ on `ULift.{u} ℤ`, the Frobenius coinvariants
`FrobeniusCoinvariants K (ULift.{u} ℤ)` are nontrivial because
$(\mathrm{Frob}_K - 1)\mathbb{Z} = 0$. -/
theorem nontrivial_frobeniusCoinvariants_ulift_int_of_smul_eq_self (K : Type u) [Field K]
    [Finite K] [DistribMulAction (AbsoluteGaloisGroup K) (ULift.{u} ℤ)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : ULift.{u} ℤ), g • x = x) :
    Nontrivial (FrobeniusCoinvariants K (ULift.{u} ℤ)) := by
  refine ⟨QuotientAddGroup.mk (ULift.up 1), 0, fun h ↦ ?_⟩
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [frobeniusDiff_apply, htriv, sub_self] at hm
  exact one_ne_zero (congrArg ULift.down hm.symm)

/-- **Torsion-hypothesis sharpness of `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Equiv`.**
On the torsion-free trivial discrete $G_K$-module `ULift.{u} ℤ`, the injective evaluation map
`PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom` is not surjective. -/
theorem not_surjective_frobEvalH1Hom_ulift_int_of_smul_eq_self (K : Type u) [Field K] [Finite K]
    [DistribMulAction (AbsoluteGaloisGroup K) (ULift.{u} ℤ)]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ULift.{u} ℤ)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : ULift.{u} ℤ), g • x = x) :
    ¬ Function.Surjective (frobEvalH1Hom K (ULift.{u} ℤ)) := by
  intro hsurj
  have := subsingleton_H1_ulift_int_of_smul_eq_self K htriv
  have := nontrivial_frobeniusCoinvariants_ulift_int_of_smul_eq_self K htriv
  exact not_subsingleton (FrobeniusCoinvariants K (ULift.{u} ℤ)) hsurj.subsingleton

end TorsionFreeSharpness

/-! ### All-degree torsion vanishing for `n ≥ 2` -/

section TorsionVanishing

private theorem eq_zero_of_isAddTorsion_of_forall_primaryComponent_eq_bot
    {A : Type*} [AddCommGroup A] (hA : IsAddTorsion A)
    (hprim : ∀ p : ℕ, p.Prime → AddCommGroup.primaryComponent A p = ⊥) (x : A) :
    x = 0 := by
  by_contra hx
  have hfin : IsOfFinAddOrder x := hA x
  have hd_pos : 0 < addOrderOf x := hfin.addOrderOf_pos
  have hd_ne1 : addOrderOf x ≠ 1 := fun h1 ↦ hx (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  set p := (addOrderOf x).minFac
  have hp : p.Prime := Nat.minFac_prime hd_ne1
  have hp_dvd : p ∣ addOrderOf x := Nat.minFac_dvd _
  set y := (addOrderOf x / p) • x
  have hy_mem : y ∈ AddCommGroup.primaryComponent A p := by
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨1, ?_⟩
    rw [pow_one, ← mul_nsmul, Nat.div_mul_cancel hp_dvd, addOrderOf_nsmul_eq_zero]
  rw [hprim p hp, AddSubgroup.mem_bot] at hy_mem
  have hlt : addOrderOf x / p < addOrderOf x := Nat.div_lt_self hd_pos hp.one_lt
  have hdiv_pos : 0 < addOrderOf x / p := Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp.pos
  exact absurd (addOrderOf_dvd_of_nsmul_eq_zero hy_mem)
    (Nat.not_dvd_of_pos_of_lt hdiv_pos hlt)

/-- **All-degree torsion vanishing above degree `1` over a finite field.** For every finite field
$K$, every discrete continuous torsion $G_K$-module $M$, and every $n : \mathbb{N}$, canonical
continuous Galois cohomology $H^{n+2}_{\mathrm{cont}}(G_K, M)$ is a subsingleton. -/
theorem subsingleton_continuousCohomology_succ_succ_of_isAddTorsion (K : Type u) [Field K]
    [Finite K] (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (hM : IsAddTorsion M) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 2) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦
    eq_zero_of_isAddTorsion_of_forall_primaryComponent_eq_bot
      (ContinuousCohomology.isAddTorsion_continuousCohomology (n + 1)) (fun p hp ↦ ?_) x
  have : Fact p.Prime := ⟨hp⟩
  have hcd : cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) ≤ (1 : ℕ) :=
    (cohomologicalDimensionAt_absoluteGaloisGroup_of_finite K p).le
  exact (cohomologicalDimensionAt_le_iff_torsion hp 1).mp hcd M hM (n + 2) (by omega)

/-- For every finite field $K$, every discrete continuous torsion $G_K$-module $M$, and every
$n : \mathbb{N}$, canonical continuous Galois cohomology $H^{n+2}_{\mathrm{cont}}(G_K, M)$ is a zero
object. -/
theorem isZero_continuousCohomology_succ_succ_of_isAddTorsion (K : Type u) [Field K] [Finite K]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (hM : IsAddTorsion M) (n : ℕ) :
    Limits.IsZero
      (continuousCohomology (n + 2) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M)) :=
  have := subsingleton_continuousCohomology_succ_succ_of_isAddTorsion K M hM n
  TopModuleCat.isZero_of_subsingleton _

end TorsionVanishing

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 2` and `ZMod 3` -/

section Witnesses

private theorem nontrivial_absoluteGaloisGroup_of_finite (K : Type u) [Field K] [Finite K] :
    Nontrivial (AbsoluteGaloisGroup K) :=
  (absoluteGaloisGroupEquivZHat K).toEquiv.nontrivial_congr.mpr
    ⟨1, zHat.gen, fun h ↦ not_isOfFinOrder_absoluteFrobenius K <| by
      rw [← absoluteGaloisGroupEquivZHat_symm_apply_gen K, ← h, map_one]
      exact IsOfFinOrder.one⟩

/-- Over $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$, the absolute Galois group is nontrivial. -/
scoped instance instNontrivialAbsoluteGaloisGroupZModTwo :
    Nontrivial (AbsoluteGaloisGroup (ZMod 2)) :=
  nontrivial_absoluteGaloisGroup_of_finite (ZMod 2)

/-- Over $\mathbb{F}_3 = \mathbb{Z}/3\mathbb{Z}$, the absolute Galois group is nontrivial. -/
scoped instance instNontrivialAbsoluteGaloisGroupZModThree :
    Nontrivial (AbsoluteGaloisGroup (ZMod 3)) :=
  nontrivial_absoluteGaloisGroup_of_finite (ZMod 3)

/-- Degree-one $\mathbb{F}_2$-cohomology of $G_{\mathbb{F}_2}$ is nontrivial. -/
theorem nontrivial_cohomFp_one_zmodTwo :
    Nontrivial (cohomFp 2 (AbsoluteGaloisGroup (ZMod 2)) 1) :=
  (cohomFpOneAbsoluteGaloisEquivZMod (ZMod 2) 2).toEquiv.nontrivial

/-- Degree-one $\mathbb{F}_3$-cohomology of $G_{\mathbb{F}_3}$ is nontrivial. -/
theorem nontrivial_cohomFp_one_zmodThree :
    Nontrivial (cohomFp 3 (AbsoluteGaloisGroup (ZMod 3)) 1) :=
  (cohomFpOneAbsoluteGaloisEquivZMod (ZMod 3) 3).toEquiv.nontrivial

/-- Concrete active witness on $\mathbb{F}_2$ and $\mathbb{Z}/3\mathbb{Z}$: equipping `ZMod 3` with
the trivial $G_{\mathbb{F}_2}$-action gives a nontrivial `ContCohomology.H1` isomorphic via
`PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Equiv` to nontrivial Frobenius coinvariants. -/
theorem exists_nontrivial_H1_and_frobeniusCoinvariants_zmodTwo :
    ∃ (_ : DistribMulAction (AbsoluteGaloisGroup (ZMod 2)) (ZMod 3))
      (_ : ContinuousSMul (AbsoluteGaloisGroup (ZMod 2)) (ZMod 3)),
      Nontrivial (ContCohomology.H1 (AbsoluteGaloisGroup (ZMod 2)) (ZMod 3)) ∧
        Nontrivial (FrobeniusCoinvariants (ZMod 2) (ZMod 3)) := by
  let _ := trivialZModAction 3 (AbsoluteGaloisGroup (ZMod 2))
  have hcont : ContinuousSMul (AbsoluteGaloisGroup (ZMod 2)) (ZMod 3) := ⟨continuous_snd⟩
  refine ⟨trivialZModAction 3 (AbsoluteGaloisGroup (ZMod 2)), hcont, ?_⟩
  have hcoinv : Nontrivial (FrobeniusCoinvariants (ZMod 2) (ZMod 3)) := by
    refine ⟨QuotientAddGroup.mk (1 : ZMod 3), 0, fun h ↦ ?_⟩
    rw [QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    have hm' : m - m = (1 : ZMod 3) := hm
    rw [sub_self] at hm'
    exact zero_ne_one hm'
  exact ⟨(frobEvalH1EquivOfFinite (ZMod 2) (ZMod 3)).toEquiv.nontrivial_congr.mpr hcoinv, hcoinv⟩

/-- Concrete active witness of torsion-free non-surjectivity over $\mathbb{F}_2$: on `ULift ℤ` with
trivial $G_{\mathbb{F}_2}$-action, `ContCohomology.H1` is a subsingleton while
`FrobeniusCoinvariants` is nontrivial and `PaperLib.FieldTheory.GaloisCohomology.frobEvalH1Hom` is
not surjective. -/
theorem exists_not_surjective_frobEvalH1Hom_ulift_int_zmodTwo :
    ∃ (_ : DistribMulAction (AbsoluteGaloisGroup (ZMod 2)) (ULift.{0} ℤ))
      (_ : ContinuousSMul (AbsoluteGaloisGroup (ZMod 2)) (ULift.{0} ℤ)),
      Subsingleton (ContCohomology.H1 (AbsoluteGaloisGroup (ZMod 2)) (ULift.{0} ℤ)) ∧
        Nontrivial (FrobeniusCoinvariants (ZMod 2) (ULift.{0} ℤ)) ∧
        ¬ Function.Surjective (frobEvalH1Hom (ZMod 2) (ULift.{0} ℤ)) := by
  let act : DistribMulAction (AbsoluteGaloisGroup (ZMod 2)) (ULift.{0} ℤ) :=
    { smul := fun _ m ↦ m
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  have hcont : ContinuousSMul (AbsoluteGaloisGroup (ZMod 2)) (ULift.{0} ℤ) := ⟨continuous_snd⟩
  exact ⟨act, hcont,
    subsingleton_H1_ulift_int_of_smul_eq_self (ZMod 2) (fun _ _ ↦ rfl),
    nontrivial_frobeniusCoinvariants_ulift_int_of_smul_eq_self (ZMod 2) (fun _ _ ↦ rfl),
    not_surjective_frobEvalH1Hom_ulift_int_of_smul_eq_self (ZMod 2) (fun _ _ ↦ rfl)⟩

end Witnesses

end PaperLib.FieldTheory.GaloisCohomology
