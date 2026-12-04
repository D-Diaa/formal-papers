module

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension

import PaperLib.NumberTheory.NumberField.QuadraticSplitting
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Local-Global Polynomial Splitting over Number Fields

Let $K$ be a number field with primitive element $\alpha \in K$ ($\mathbb{Q}(\alpha) = K$) of
minimal polynomial $F \in \mathbb{Q}[X]$, and let $p$ be a rational prime. This module establishes
the canonical bijection between `NumberField.primesOverNat K p` and the monic irreducible factors
of $F$ in $\mathbb{Q}_p[X]$:

1. **Local-global generation**: `NumberField.ratPlace p` is the height-one prime of
   $\mathcal{O}_{\mathbb{Q}}$ for $p$, `NumberField.primesOverNatEquivLiesOverRatPlace`
   bijects `primesOverNat K p` with `{w // w.asIdeal.LiesOver (ratPlace p).asIdeal}` preserving
   `ramificationIdxNat` and `inertiaDegNat`, and `NumberField.adjoin_adicCompletion_eq_top` shows
   $\alpha$ generates $K_w$ over $\mathbb{Q}_p$.
2. **Local-global polynomial splitting bijection**: `NumberField.padicFactorOfPlace K α p w`
   is the minimal polynomial over $\mathbb{Q}_p$ of $\alpha$ in $K_w$ (via an explicit `RingHom`
   `NumberField.padicToAdicCompletion` to avoid global `Algebra ℚ_[p] _` diamonds). Its degree
   is $e_w f_w$, distinct places give distinct factors, $F = \prod_{w \mid p} g_w$,
   `primesOverNatEquivPadicFactors` is the resulting bijection, and `ramificationIdxNat` /
   `inertiaDegNat` match `TauCeti.ramificationIndex ℚ_[p] (AdjoinRoot g)` and
   `TauCeti.inertiaDegree ℚ_[p] (AdjoinRoot g)`.
3. **Splitting corollaries and quadratic criterion**: linear factors over $\mathbb{Q}_p$
   correspond injectively to split places with $e_w = f_w = 1$, irreducibility over
   $\mathbb{Q}_p$ forces a unique place above $p$, and irreducible quadratic factors
   $X^2 + c_1 X + c_0$ have $f_w = 2$ iff $c_1^2 - 4 c_0 \in 5 (\mathbb{Q}_2^\times)^2$ ($p=2$,
   or $2^{2k} u$ with $u \equiv 5 \pmod 8$) or $p^{2k} u$ with nonsquare residue $u$ ($p \ne 2$),
   witnessed on `CyclotomicField 4 ℚ` at $p = 2, 3, 5$.

## Main declarations

- `NumberField.ratPlace`, `NumberField.primesOverNatEquivLiesOverRatPlace`,
  `NumberField.adjoin_adicCompletion_eq_top`
- `NumberField.padicEquivRatPlace`, `NumberField.padicToAdicCompletion`,
  `NumberField.padicFactorOfPlace`, `NumberField.natDegree_padicFactorOfPlace`,
  `NumberField.padicFactorOfPlace_injective`, `NumberField.map_minpoly_eq_prod_padicFactorOfPlace`,
  `NumberField.primesOverNatEquivPadicFactors`,
  `NumberField.ramificationIdxNat_eq_adjoinRoot_ramificationIndex`,
  `NumberField.inertiaDegNat_eq_adjoinRoot_inertiaDegree`
- `NumberField.placeOfPadicRoot`,
  `NumberField.ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_root_padic`,
  `NumberField.card_roots_padic_le_card_primesOverNat_deg_one`,
  `NumberField.card_primesOverNat_eq_finrank_of_splits_padic`,
  `NumberField.card_primesOverNat_eq_one_of_irreducible_padic`,
  `NumberField.quadratic_padicFactor_splitting`,
  `NumberField.quadratic_padicFactor_splitting_two`,
  `NumberField.quadratic_padicFactor_splitting_odd`
- `NumberField.cyclotomicField_four_splitting_two`,
  `NumberField.cyclotomicField_four_splitting_three`,
  `NumberField.cyclotomicField_four_splitting_five`
-/

public section

noncomputable section

open IsDedekindDomain Polynomial ValuativeRel
open scoped NumberField TensorProduct WithZero

namespace NumberField

section LocalGlobalGeneration

/-- The height-one prime ideal of `𝓞 ℚ` associated to a rational prime `p`. -/
def ratPlace (p : ℕ) [Fact p.Prime] : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩

/-- Unfolding lemma for `NumberField.ratPlace`. -/
theorem ratPlace_def (p : ℕ) [Fact p.Prime] :
    ratPlace p = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩ := (rfl)

/-- The absolute norm of `(ratPlace p).asIdeal` is `p`. -/
theorem absNorm_ratPlace (p : ℕ) [Fact p.Prime] : Ideal.absNorm (ratPlace p).asIdeal = p := by
  rw [ratPlace_def, Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, Fact.out⟩)

/-- `(ratPlace p).asIdeal` is generated by `(p : 𝓞 ℚ)`. -/
theorem ratPlace_asIdeal (p : ℕ) [Fact p.Prime] :
    (ratPlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (ratPlace p).asIdeal, absNorm_ratPlace]

/-- A height-one prime of `𝓞 K` belongs to `primesOverNat K p` iff it lies over
`(ratPlace p).asIdeal`. -/
theorem mem_primesOverNat_iff_liesOver_ratPlace {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} :
    w ∈ primesOverNat K p ↔ w.asIdeal.LiesOver (ratPlace p).asIdeal := by
  constructor
  · intro hw
    rw [mem_primesOverNat_iff] at hw
    refine ⟨?_⟩
    rw [Ideal.under_ringOfIntegers_rat_eq_map, ← hw.over, Ideal.map_span,
      Set.image_singleton, ratPlace_asIdeal]; rfl
  · intro _
    rw [mem_primesOverNat_iff]
    have h := Rat.HeightOneSpectrum.liesOver_span_absNorm (ratPlace p) w.asIdeal
    rwa [absNorm_ratPlace] at h

/-- Canonical bijection between `primesOverNat K p` and the height-one primes of `𝓞 K` lying over
`(ratPlace p).asIdeal`. -/
def primesOverNatEquivLiesOverRatPlace (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    ↥(primesOverNat K p) ≃
      {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver (ratPlace p).asIdeal}
    where
  toFun w := ⟨w.1, mem_primesOverNat_iff_liesOver_ratPlace.mp w.2⟩
  invFun w := ⟨w.1, mem_primesOverNat_iff_liesOver_ratPlace.mpr w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding lemma for `NumberField.primesOverNatEquivLiesOverRatPlace`. -/
theorem primesOverNatEquivLiesOverRatPlace_def (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    primesOverNatEquivLiesOverRatPlace K p =
      { toFun := fun w ↦ ⟨w.1, mem_primesOverNat_iff_liesOver_ratPlace.mp w.2⟩
        invFun := fun w ↦ ⟨w.1, mem_primesOverNat_iff_liesOver_ratPlace.mpr w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := (rfl)

@[simp, grind =]
theorem primesOverNatEquivLiesOverRatPlace_apply_coe {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (w : ↥(primesOverNat K p)) :
    (primesOverNatEquivLiesOverRatPlace K p w).1 = w.1 := (rfl)

@[simp, grind =]
theorem primesOverNatEquivLiesOverRatPlace_symm_apply_coe {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]
    (w : {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
      w.asIdeal.LiesOver (ratPlace p).asIdeal}) :
    ((primesOverNatEquivLiesOverRatPlace K p).symm w).1 = w.1 := (rfl)

/-- For `w ∈ primesOverNat K p`, `ramificationIdxNat K p w = w.asIdeal.ramificationIdx (𝓞 ℚ)`. -/
theorem ramificationIdxNat_eq_ramificationIdx_ratPlace {K : Type*} [Field K] [NumberField K]
    {p : ℕ} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesOverNat K p) :
    ramificationIdxNat K p w = w.asIdeal.ramificationIdx (𝓞 ℚ) := by
  rw [ramificationIdxNat_of_mem hw, Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]

/-- For `w ∈ primesOverNat K p`, `inertiaDegNat K p w = w.asIdeal.inertiaDeg (𝓞 ℚ)`. -/
theorem inertiaDegNat_eq_inertiaDeg_ratPlace {K : Type*} [Field K] [NumberField K]
    {p : ℕ} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesOverNat K p) :
    inertiaDegNat K p w = w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  rw [inertiaDegNat_of_mem hw, Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]

/-- `primesOverNatEquivLiesOverRatPlace` preserves the ramification index. -/
theorem ramificationIdxNat_primesOverNatEquivLiesOverRatPlace {K : Type*} [Field K]
    [NumberField K] {p : ℕ} [Fact p.Prime] (w : ↥(primesOverNat K p)) :
    ramificationIdxNat K p (primesOverNatEquivLiesOverRatPlace K p w).1 =
      (primesOverNatEquivLiesOverRatPlace K p w).1.asIdeal.ramificationIdx (𝓞 ℚ) :=
  ramificationIdxNat_eq_ramificationIdx_ratPlace w.2

/-- `primesOverNatEquivLiesOverRatPlace` preserves the inertia degree. -/
theorem inertiaDegNat_primesOverNatEquivLiesOverRatPlace {K : Type*} [Field K]
    [NumberField K] {p : ℕ} [Fact p.Prime] (w : ↥(primesOverNat K p)) :
    inertiaDegNat K p (primesOverNatEquivLiesOverRatPlace K p w).1 =
      (primesOverNatEquivLiesOverRatPlace K p w).1.asIdeal.inertiaDeg (𝓞 ℚ) :=
  inertiaDegNat_eq_inertiaDeg_ratPlace w.2

section AdicCompletion

open scoped AdicCompletionExtension

/-- For `w` lying over `ratPlace p`, `[K_w : ℚ_{ratPlace p}] = e_w * f_w`. -/
theorem finrank_adicCompletion_ratPlace {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [hw : w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    Module.finrank ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) =
      ramificationIdxNat K p w * inertiaDegNat K p w := by
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hmem : w ∈ primesOverNat K p := mem_primesOverNat_iff_liesOver_ratPlace.mpr hw
  rw [HeightOneSpectrum.finrank_adicCompletion (ratPlace p) w,
    ramificationIdxNat_eq_ramificationIdx_ratPlace hmem,
    inertiaDegNat_eq_inertiaDeg_ratPlace hmem]

/-- If `α` generates `K` over `ℚ`, its image in `w.adicCompletion K` generates `w.adicCompletion K`
over `(ratPlace p).adicCompletion ℚ`. -/
theorem adjoin_adicCompletion_eq_top {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [hw : w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    IntermediateField.adjoin ((ratPlace p).adicCompletion ℚ)
      {algebraMap K (w.adicCompletion K) α} = ⊤ := by
  classical
  let _ : Algebra ℚ ((ratPlace p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (ratPlace p)
  have hsurj : Function.Surjective
      (aeval (algebraMap K (w.adicCompletion K) α) :
        ((ratPlace p).adicCompletion ℚ)[X] →ₐ[(ratPlace p).adicCompletion ℚ]
          w.adicCompletion K) := by
    intro y
    let z : (u : {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver (ratPlace p).asIdeal}) →
        u.1.adicCompletion K := Pi.single ⟨w, hw⟩ y
    obtain ⟨t, ht⟩ :=
      (ratPlace p).adicCompletionSemilocalHom_surjective (K := ℚ) (B := 𝓞 K) (L := K) z
    have hK_alg : Algebra.adjoin ℚ {α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), hα, IntermediateField.top_toSubalgebra]
    have hsub : ∀ s : (ratPlace p).adicCompletion ℚ ⊗[ℚ] K,
        ∃ f : ((ratPlace p).adicCompletion ℚ)[X],
          aeval (algebraMap K (w.adicCompletion K) α) f =
            (ratPlace p).adicCompletionSemilocalHom ℚ (𝓞 K) K s ⟨w, hw⟩ := by
      intro s
      induction s using TensorProduct.inductionOn with
      | tmul c x =>
        have hx_mem : x ∈ Algebra.adjoin ℚ {α} := by rw [hK_alg]; trivial
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
        obtain ⟨g, rfl⟩ := hx_mem
        refine ⟨C c * g.map (algebraMap ℚ ((ratPlace p).adicCompletion ℚ)), ?_⟩
        rw [map_mul, aeval_C, HeightOneSpectrum.adicCompletionSemilocalHom_tmul,
          aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]; rfl
      | add _ _ h₁ h₂ =>
        obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
        exact ⟨f₁ + f₂, by simp [map_add, hf₁, hf₂]⟩
    obtain ⟨f, hf⟩ := hsub t
    exact ⟨f, by rw [hf, ht]; simp [z]⟩
  have _ : Module.Finite ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
    HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
  apply IntermediateField.toSubalgebra_injective
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.of_finite ((ratPlace p).adicCompletion ℚ) _).isAlgebraic]
  exact (Algebra.adjoin_singleton_eq_range_aeval _ _).trans ((AlgHom.range_eq_top _).2 hsurj)

end AdicCompletion

end LocalGlobalGeneration

section PadicFactorization

open scoped AdicCompletionExtension

private noncomputable def padicEquivRatPlaceRing (p : ℕ) [Fact p.Prime] :
    ℚ_[p] ≃+* ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨p, Fact.out⟩).adicCompletion ℚ := by
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨p, Fact.out⟩).adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toRingEquiv

private theorem continuous_padicEquivRatPlaceRing (p : ℕ) [Fact p.Prime] :
    Continuous (padicEquivRatPlaceRing p) := by
  unfold padicEquivRatPlaceRing
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨p, Fact.out⟩).adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).continuous

private theorem continuous_padicEquivRatPlaceRing_symm (p : ℕ) [Fact p.Prime] :
    Continuous (padicEquivRatPlaceRing p).symm := by
  unfold padicEquivRatPlaceRing
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨p, Fact.out⟩).adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous

private def padicEquivRatPlaceAux (p : ℕ) [Fact p.Prime]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hv : v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩) :
    ℚ_[p] ≃A[ℚ] v.adicCompletion ℚ := by
  subst hv
  exact
    { toRingEquiv := padicEquivRatPlaceRing p
      continuous_toFun := continuous_padicEquivRatPlaceRing p
      continuous_invFun := continuous_padicEquivRatPlaceRing_symm p
      commutes' := fun q ↦ by
        have h1 : algebraMap ℚ ℚ_[p] q = (q : ℚ_[p]) := by
          simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[p]) q
        have h2 : algebraMap ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
            ⟨p, Fact.out⟩).adicCompletion ℚ) q = (q : _) := by
          simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ _) q
        rw [h1, h2]; exact map_ratCast (padicEquivRatPlaceRing p).toRingHom q }

/-- The continuous `ℚ`-algebra isomorphism between `ℚ_[p]` and `(ratPlace p).adicCompletion ℚ`. -/
def padicEquivRatPlace (p : ℕ) [Fact p.Prime] : ℚ_[p] ≃A[ℚ] (ratPlace p).adicCompletion ℚ :=
  padicEquivRatPlaceAux p (ratPlace p) (ratPlace_def p)

/-- `padicEquivRatPlace p` commutes with the canonical maps from `ℚ`. -/
theorem padicEquivRatPlace_algebraMap (p : ℕ) [Fact p.Prime] (q : ℚ) :
    padicEquivRatPlace p (algebraMap ℚ ℚ_[p] q) =
      algebraMap ℚ ((ratPlace p).adicCompletion ℚ) q := (padicEquivRatPlace p).commutes q

/-- Explicit continuous ring homomorphism `ℚ_[p] →+* w.adicCompletion K` for a finite place `w`
of `K` lying over `ratPlace p`, avoiding global `Algebra ℚ_[p] (w.adicCompletion K)` diamonds. -/
def padicToAdicCompletion (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    ℚ_[p] →+* w.adicCompletion K :=
  ((ratPlace p).adicCompletionExtension ℚ K w).comp (padicEquivRatPlace p).toAlgHom.toRingHom

/-- Unfolding lemma for `NumberField.padicToAdicCompletion`. -/
theorem padicToAdicCompletion_def (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    padicToAdicCompletion K p w = ((ratPlace p).adicCompletionExtension ℚ K w).comp
      (padicEquivRatPlace p).toAlgHom.toRingHom := (rfl)

/-- `padicToAdicCompletion` is continuous. -/
theorem continuous_padicToAdicCompletion (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (ratPlace p).asIdeal] : Continuous (padicToAdicCompletion K p w) :=
  ((ratPlace p).continuous_adicCompletionExtension ℚ K w).comp (padicEquivRatPlace p).continuous

/-- `padicToAdicCompletion` commutes with the canonical maps from `ℚ`. -/
theorem padicToAdicCompletion_algebraMap {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (ratPlace p).asIdeal] (q : ℚ) :
    padicToAdicCompletion K p w (algebraMap ℚ ℚ_[p] q) = algebraMap ℚ (w.adicCompletion K) q := by
  have h1 : algebraMap ℚ ℚ_[p] q = (q : ℚ_[p]) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[p]) q
  have h2 : algebraMap ℚ (w.adicCompletion K) q = (q : w.adicCompletion K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ (w.adicCompletion K)) q
  rw [h1, h2]; exact map_ratCast (padicToAdicCompletion K p w) q

/-- Compatibility of `padicToAdicCompletion` with `algebraMap ℚ ℚ_[p]` as `RingHom`s. -/
theorem padicToAdicCompletion_comp_algebraMap {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    (padicToAdicCompletion K p w).comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ (w.adicCompletion K) :=
  RingHom.ext (padicToAdicCompletion_algebraMap p w)

/-- Under `AdicCompletionExtension`, `padicToAdicCompletion` factors through `padicEquivRatPlace`
followed by `algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K)`. -/
theorem padicToAdicCompletion_eq_algebraMap {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (ratPlace p).asIdeal] (x : ℚ_[p]) :
    padicToAdicCompletion K p w x =
      algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) (padicEquivRatPlace p x) := by
  rw [padicToAdicCompletion_def, RingHom.comp_apply,
    HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]; rfl

private theorem finrank_padic_adicCompletion {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [hw : w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    Module.finrank ℚ_[p] (w.adicCompletion K) = ramificationIdxNat K p w * inertiaDegNat K p w := by
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  let _ : Algebra ℚ_[p] ((ratPlace p).adicCompletion ℚ) :=
    (padicEquivRatPlace p).toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ_[p] ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
    .of_algebraMap_eq fun x ↦ padicToAdicCompletion_eq_algebraMap p w x
  let linE : ℚ_[p] ≃ₗ[ℚ_[p]] (ratPlace p).adicCompletion ℚ :=
    { toFun := padicEquivRatPlace p, invFun := (padicEquivRatPlace p).symm,
      left_inv := (padicEquivRatPlace p).left_inv, right_inv := (padicEquivRatPlace p).right_inv,
      map_add' := map_add (padicEquivRatPlace p),
      map_smul' := fun r x ↦ map_mul (padicEquivRatPlace p) r x }
  have _ : FiniteDimensional ℚ_[p] ((ratPlace p).adicCompletion ℚ) := Module.Finite.equiv linE
  have _ : FiniteDimensional ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
    HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
  have hfin1 : Module.finrank ℚ_[p] ((ratPlace p).adicCompletion ℚ) = 1 := by
    rw [← linE.finrank_eq, Module.finrank_self]
  have hmul := Module.finrank_mul_finrank ℚ_[p] ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K)
  rw [hfin1, one_mul, finrank_adicCompletion_ratPlace] at hmul; exact hmul.symm

/-- The local `ℚ_[p]`-irreducible factor of `α : K` at a height-one prime `w` of `𝓞 K`: the
minimal polynomial over `ℚ_[p]` of `algebraMap K (w.adicCompletion K) α` (via
`padicToAdicCompletion`) when `w ∈ primesOverNat K p`, and `1` otherwise. -/
def padicFactorOfPlace (K : Type*) [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℚ_[p][X] := by
  classical
  exact if hw : w ∈ primesOverNat K p then
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    minpoly ℚ_[p] (algebraMap K (w.adicCompletion K) α)
  else 1

/-- Unfolding lemma for `NumberField.padicFactorOfPlace` when `w ∈ primesOverNat K p`. -/
theorem padicFactorOfPlace_of_mem {K : Type*} [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesOverNat K p) :
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    padicFactorOfPlace K α p w = minpoly ℚ_[p] (algebraMap K (w.adicCompletion K) α) := by
  classical
  unfold padicFactorOfPlace
  exact dite_eq_left_of_eq_true (eq_true hw)

/-- For `w ∉ primesOverNat K p`, `padicFactorOfPlace K α p w = 1`. -/
theorem padicFactorOfPlace_of_notMem {K : Type*} [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ primesOverNat K p) : padicFactorOfPlace K α p w = 1 := by
  classical
  unfold padicFactorOfPlace
  exact dite_eq_right_of_eq_false (eq_false hw)

private theorem padicFactorOfPlace_eq_minpoly_map {K : Type*} [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesOverNat K p) :
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    padicFactorOfPlace K α p w =
      (minpoly ((ratPlace p).adicCompletion ℚ) (algebraMap K (w.adicCompletion K) α)).map
        (padicEquivRatPlace p).symm.toRingEquiv.toRingHom := by
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Module.Finite ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
    HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  rw [padicFactorOfPlace_of_mem α p hw]
  set z : w.adicCompletion K := algebraMap K (w.adicCompletion K) α
  set q := minpoly ((ratPlace p).adicCompletion ℚ) z
  have hz_int : IsIntegral ((ratPlace p).adicCompletion ℚ) z := IsIntegral.of_finite _ _
  let e := (padicEquivRatPlace p).symm.toRingEquiv
  have hmap_mon : (q.map e.toRingHom).Monic := (minpoly.monic hz_int).map e.toRingHom
  have hmap_irr : Irreducible (q.map e.toRingHom) :=
    (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv e).toMulEquiv)).mpr
      (minpoly.irreducible hz_int)
  have hmap_root : aeval z (q.map e.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap ℚ_[p] (w.adicCompletion K)).comp e.toRingHom =
        algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) := by
      apply RingHom.ext; intro x
      rw [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      change padicToAdicCompletion K p w ((padicEquivRatPlace p).symm x) = _
      rw [padicToAdicCompletion_eq_algebraMap p w, (padicEquivRatPlace p).apply_symm_apply]
    rw [hcomp, ← aeval_def]; exact minpoly.aeval _ z
  exact (minpoly.eq_of_irreducible_of_monic hmap_irr hmap_root hmap_mon).symm

/-- `padicFactorOfPlace K α p w` is always monic. -/
theorem padicFactorOfPlace_monic (K : Type*) [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (padicFactorOfPlace K α p w).Monic := by
  by_cases hw : w ∈ primesOverNat K p
  · let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Module.Finite ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
      HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
    rw [padicFactorOfPlace_eq_minpoly_map α p hw]
    exact (minpoly.monic (IsIntegral.of_finite _ _)).map _
  · rw [padicFactorOfPlace_of_notMem α p hw]; exact monic_one

/-- For `w ∈ primesOverNat K p`, `padicFactorOfPlace K α p w` is irreducible in `ℚ_[p][X]`. -/
theorem padicFactorOfPlace_irreducible (K : Type*) [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesOverNat K p) : Irreducible (padicFactorOfPlace K α p w) := by
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Module.Finite ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
    HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
  rw [padicFactorOfPlace_eq_minpoly_map α p hw]
  exact (MulEquiv.irreducible_iff (f :=
    (Polynomial.mapEquiv (padicEquivRatPlace p).symm.toRingEquiv).toMulEquiv)).mpr
    (minpoly.irreducible (IsIntegral.of_finite _ _))

/-- `padicFactorOfPlace K α p w` divides `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])`. -/
theorem padicFactorOfPlace_dvd (K : Type*) [Field K] [NumberField K] (α : K)
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    padicFactorOfPlace K α p w ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) := by
  by_cases hw : w ∈ primesOverNat K p
  · let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    rw [padicFactorOfPlace_of_mem α p hw]
    apply minpoly.dvd
    rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra,
      padicToAdicCompletion_comp_algebraMap, ← aeval_def,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · rw [padicFactorOfPlace_of_notMem α p hw]; exact one_dvd _

/-- When `α` generates `K` over `ℚ`, `(padicFactorOfPlace K α p w).natDegree` equals
`ramificationIdxNat K p w * inertiaDegNat K p w`. -/
theorem natDegree_padicFactorOfPlace {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (padicFactorOfPlace K α p w).natDegree = ramificationIdxNat K p w * inertiaDegNat K p w := by
  by_cases hw : w ∈ primesOverNat K p
  · let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : FiniteDimensional ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :=
      HeightOneSpectrum.adicCompletion_moduleFinite ℚ K (ratPlace p) w
    rw [padicFactorOfPlace_eq_minpoly_map α p hw,
      natDegree_map_eq_of_injective (padicEquivRatPlace p).symm.toRingEquiv.injective]
    have hprim := (Field.primitive_element_iff_minpoly_natDegree_eq
      ((ratPlace p).adicCompletion ℚ) (algebraMap K (w.adicCompletion K) α)).mp
        (adjoin_adicCompletion_eq_top hα p w)
    rw [hprim, finrank_adicCompletion_ratPlace]
  · rw [padicFactorOfPlace_of_notMem α p hw, ramificationIdxNat_of_notMem hw,
      inertiaDegNat_of_notMem hw, natDegree_one, mul_zero]

private theorem adjoin_padic_adicCompletion_eq_top {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p) :
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    IntermediateField.adjoin ℚ_[p] {algebraMap K (w.adicCompletion K) α} = ⊤ := by
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : Module.Finite ℚ_[p] (w.adicCompletion K) := Module.finite_of_finrank_pos (by
    rw [finrank_padic_adicCompletion p w]
    exact Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw))
  rw [Field.primitive_element_iff_minpoly_natDegree_eq, ← padicFactorOfPlace_of_mem α p hw,
    natDegree_padicFactorOfPlace hα p w, finrank_padic_adicCompletion p w]

private def adjoinRootEquivAdicCompletion {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p)
    {g : ℚ_[p][X]} (hg : g = padicFactorOfPlace K α p w) :
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    AdjoinRoot g ≃ₐ[ℚ_[p]] w.adicCompletion K := by
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : Module.Finite ℚ_[p] (w.adicCompletion K) := Module.finite_of_finrank_pos (by
    rw [finrank_padic_adicCompletion p w]
    exact Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw))
  let z : w.adicCompletion K := algebraMap K (w.adicCompletion K) α
  have hmp : g = minpoly ℚ_[p] z := by rw [hg, padicFactorOfPlace_of_mem α p hw]
  exact (AdjoinRoot.algEquivOfEq ℚ_[p] _ _ hmp).trans
    ((IntermediateField.adjoinRootEquivAdjoin ℚ_[p] (IsIntegral.of_finite ℚ_[p] z)).trans
      ((IntermediateField.equivOfEq (adjoin_padic_adicCompletion_eq_top hα p hw)).trans
        IntermediateField.topEquiv))

private theorem adjoinRootEquivAdicCompletion_root {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p)
    {g : ℚ_[p][X]} (hg : g = padicFactorOfPlace K α p w) :
    let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    adjoinRootEquivAdicCompletion hα p hw hg (AdjoinRoot.root g) =
      algebraMap K (w.adicCompletion K) α := by
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  rw [adjoinRootEquivAdicCompletion, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root]
  change IntermediateField.topEquiv (IntermediateField.equivOfEq _
    (IntermediateField.adjoinRootEquivAdjoin ℚ_[p] _
      (AdjoinRoot.root (minpoly ℚ_[p] (algebraMap K (w.adicCompletion K) α))))) = _
  rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]; rfl

/-- Distinct places `w₁ ≠ w₂ ∈ primesOverNat K p` produce distinct irreducible `ℚ_[p]`-factors
`padicFactorOfPlace K α p w₁ ≠ padicFactorOfPlace K α p w₂`. -/
theorem padicFactorOfPlace_injective {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w₁ w₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hw₁ : w₁ ∈ primesOverNat K p) (hw₂ : w₂ ∈ primesOverNat K p)
    (heq : padicFactorOfPlace K α p w₁ = padicFactorOfPlace K α p w₂) : w₁ = w₂ := by
  classical
  by_contra hne
  let _ : w₁.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw₁
  let _ : w₂.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw₂
  let _ : Algebra ℚ_[p] (w₁.adicCompletion K) := (padicToAdicCompletion K p w₁).toAlgebra
  let _ : Algebra ℚ_[p] (w₂.adicCompletion K) := (padicToAdicCompletion K p w₂).toAlgebra
  have _ : Module.Finite ℚ_[p] (w₁.adicCompletion K) := Module.finite_of_finrank_pos (by
    rw [finrank_padic_adicCompletion p w₁]
    exact Nat.mul_pos (ramificationIdxNat_pos hw₁) (inertiaDegNat_pos hw₁))
  let e₁ := adjoinRootEquivAdicCompletion hα p hw₁ rfl
  let φ : w₁.adicCompletion K ≃ₐ[ℚ_[p]] w₂.adicCompletion K :=
    e₁.symm.trans (adjoinRootEquivAdicCompletion hα p hw₂ heq)
  have hφ_α : φ (algebraMap K (w₁.adicCompletion K) α) =
      algebraMap K (w₂.adicCompletion K) α := by
    rw [AlgEquiv.trans_apply, ← adjoinRootEquivAdicCompletion_root hα p hw₁ rfl,
      e₁.symm_apply_apply, adjoinRootEquivAdicCompletion_root hα p hw₂ heq]
  have hφ_K : ∀ y : K, φ (algebraMap K (w₁.adicCompletion K) y) =
      algebraMap K (w₂.adicCompletion K) y := by
    let f₁ : K →ₐ[ℚ] w₂.adicCompletion K :=
      { toRingHom := φ.toRingHom.comp (algebraMap K (w₁.adicCompletion K))
        commutes' := fun q ↦ by
          change φ (algebraMap K (w₁.adicCompletion K) (algebraMap ℚ K q)) = _
          rw [← IsScalarTower.algebraMap_apply ℚ K (w₁.adicCompletion K),
            ← padicToAdicCompletion_algebraMap p w₁ q]
          change φ (algebraMap ℚ_[p] (w₁.adicCompletion K) (algebraMap ℚ ℚ_[p] q)) = _
          rw [φ.commutes]; exact padicToAdicCompletion_algebraMap p w₂ q }
    let f₂ : K →ₐ[ℚ] w₂.adicCompletion K := IsScalarTower.toAlgHom ℚ K (w₂.adicCompletion K)
    have hK_alg : Algebra.adjoin ℚ {α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), hα, IntermediateField.top_toSubalgebra]
    have hf : f₁ = f₂ := by
      apply AlgHom.ext; intro y
      have hy : y ∈ Algebra.adjoin ℚ {α} := by rw [hK_alg]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy; obtain ⟨g, rfl⟩ := hy
      change f₁ (aeval α g) = f₂ (aeval α g)
      rw [← Polynomial.aeval_algHom_apply f₁ α g, ← Polynomial.aeval_algHom_apply f₂ α g,
        show f₁ α = f₂ α from hφ_α]
    exact fun y ↦ DFunLike.congr_fun hf y
  have _ : MulArchimedean (ValueGroupWithZero (w₁.adicCompletion K)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : MulArchimedean (ValueGroupWithZero (w₂.adicCompletion K)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : MulArchimedean (ValueGroupWithZero ℚ_[p]) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : ValuativeExtension ℚ_[p] (w₁.adicCompletion K) :=
    ValuativeExtension.of_continuous_algebraMap (continuous_padicToAdicCompletion K p w₁)
  have _ : ValuativeExtension ℚ_[p] (w₂.adicCompletion K) :=
    ValuativeExtension.of_continuous_algebraMap (continuous_padicToAdicCompletion K p w₂)
  let _ : Algebra (w₁.adicCompletion K) (w₂.adicCompletion K) := φ.toAlgHom.toAlgebra
  have _ : ValuativeExtension (w₁.adicCompletion K) (w₂.adicCompletion K) :=
    φ.toAlgHom.valuativeExtension
  have hnotle : ¬ w₁.asIdeal ≤ w₂.asIdeal := fun hle ↦
    hne (HeightOneSpectrum.ext (w₁.isMaximal.eq_of_le w₂.isPrime.ne_top hle))
  obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hv1 : Valued.v (algebraMap K (w₁.adicCompletion K) (x : K)) < 1 := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
    change w₁.valuation K (algebraMap (𝓞 K) K x) < 1
    rwa [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hv2 : Valued.v (algebraMap K (w₂.adicCompletion K) (x : K)) = 1 := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
    change w₂.valuation K (algebraMap (𝓞 K) K x) = 1
    rwa [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  have hvlt : algebraMap K (w₁.adicCompletion K) (x : K) <ᵥ (1 : w₁.adicCompletion K) :=
    (Valuation.vlt_one_iff (Valued.v : Valuation (w₁.adicCompletion K) ℤᵐ⁰)).mpr hv1
  have hvlt2 : φ (algebraMap K (w₁.adicCompletion K) (x : K)) <ᵥ (1 : w₂.adicCompletion K) := by
    have hvlt' := (ValuativeExtension.vlt_iff_vlt (A := w₁.adicCompletion K)
      (B := w₂.adicCompletion K)).mpr hvlt
    rw [RingHom.algebraMap_toAlgebra, map_one] at hvlt'; exact hvlt'
  rw [hφ_K (x : K), Valuation.vlt_one_iff
    (Valued.v : Valuation (w₂.adicCompletion K) ℤᵐ⁰), hv2] at hvlt2
  exact lt_irrefl 1 hvlt2

/-- **Global-to-local factorization**: if `α` generates `K` over `ℚ`, then its minimal polynomial
over `ℚ` factors in `ℚ_[p][X]` as the product of `padicFactorOfPlace K α p w` over
`w ∈ primesOverNat K p`. -/
theorem map_minpoly_eq_prod_padicFactorOfPlace {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] :
    (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) =
      ∏ w ∈ primesOverNat K p, padicFactorOfPlace K α p w := by
  have hprod_mon : (∏ w ∈ primesOverNat K p, padicFactorOfPlace K α p w).Monic :=
    monic_prod_of_monic _ _ fun w _ ↦ padicFactorOfPlace_monic K α p w
  have hF_mon : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
  have hcop : Pairwise fun w₁ w₂ : ↥(primesOverNat K p) ↦
      IsCoprime (padicFactorOfPlace K α p w₁.1) (padicFactorOfPlace K α p w₂.1) := by
    intro w₁ w₂ hne
    rw [(padicFactorOfPlace_irreducible K α p w₁.2).coprime_iff_not_dvd]
    intro hdvd
    have hassoc := (padicFactorOfPlace_irreducible K α p w₁.2).associated_of_dvd
      (padicFactorOfPlace_irreducible K α p w₂.2) hdvd
    exact hne (Subtype.ext (padicFactorOfPlace_injective hα p w₁.2 w₂.2
      (eq_of_monic_of_associated (padicFactorOfPlace_monic K α p w₁.1)
        (padicFactorOfPlace_monic K α p w₂.1) hassoc)))
  have hdvd : (∏ w ∈ primesOverNat K p, padicFactorOfPlace K α p w) ∣
      (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) := by
    rw [← Finset.prod_coe_sort (primesOverNat K p)]
    exact Fintype.prod_dvd_of_coprime hcop fun w ↦ padicFactorOfPlace_dvd K α p w.1
  refine eq_of_monic_of_dvd_of_natDegree_le hprod_mon hF_mon hdvd ?_
  rw [natDegree_prod_of_monic _ _ fun w _ ↦ padicFactorOfPlace_monic K α p w]
  simp_rw [natDegree_padicFactorOfPlace hα p]
  rw [sum_ramificationIdxNat_mul_inertiaDegNat K p,
    natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp hα]

/-- Explicit bijection between `primesOverNat K p` and the monic irreducible factors of
`(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` in `ℚ_[p][X]`. -/
def primesOverNatEquivPadicFactors (K : Type*) [Field K] [NumberField K] (α : K)
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] :
    ↥(primesOverNat K p) ≃
      {g : ℚ_[p][X] // g ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) ∧ g.Monic ∧ Irreducible g} :=
  Equiv.ofBijective
    (fun w ↦ ⟨padicFactorOfPlace K α p w.1, padicFactorOfPlace_dvd K α p w.1,
      padicFactorOfPlace_monic K α p w.1, padicFactorOfPlace_irreducible K α p w.2⟩)
    ⟨fun w₁ w₂ h ↦ Subtype.ext
        (padicFactorOfPlace_injective hα p w₁.2 w₂.2 (congrArg Subtype.val h)), fun g ↦ by
      have hdvd : g.1 ∣ ∏ w ∈ primesOverNat K p, padicFactorOfPlace K α p w := by
        rw [← map_minpoly_eq_prod_padicFactorOfPlace hα p]; exact g.2.1
      obtain ⟨w, hw, hgw⟩ := (Prime.dvd_finsetProd_iff g.2.2.2.prime _).mp hdvd
      have hassoc := g.2.2.2.associated_of_dvd (padicFactorOfPlace_irreducible K α p hw) hgw
      exact ⟨⟨w, hw⟩, Subtype.ext (eq_of_monic_of_associated g.2.2.1
        (padicFactorOfPlace_monic K α p w) hassoc).symm⟩⟩

/-- Unfolding lemma for `NumberField.primesOverNatEquivPadicFactors`. -/
theorem primesOverNatEquivPadicFactors_def (K : Type*) [Field K] [NumberField K] (α : K)
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] :
    primesOverNatEquivPadicFactors K α hα p =
      Equiv.ofBijective _ (primesOverNatEquivPadicFactors K α hα p).bijective := (rfl)

@[simp, grind =]
theorem primesOverNatEquivPadicFactors_apply_coe {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (w : ↥(primesOverNat K p)) :
    (primesOverNatEquivPadicFactors K α hα p w).1 = padicFactorOfPlace K α p w.1 := (rfl)

@[simp]
theorem padicFactorOfPlace_primesOverNatEquivPadicFactors_symm {K : Type*} [Field K]
    [NumberField K] {α : K} (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (g : {g : ℚ_[p][X] //
      g ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) ∧ g.Monic ∧ Irreducible g}) :
    padicFactorOfPlace K α p ((primesOverNatEquivPadicFactors K α hα p).symm g).1 = g.1 := by
  have h := primesOverNatEquivPadicFactors_apply_coe hα p
    ((primesOverNatEquivPadicFactors K α hα p).symm g)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

private theorem ramificationIndex_eq_of_algEquiv {F L M : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra F M] [ValuativeExtension F M] (e : L ≃ₐ[F] M) :
    TauCeti.ramificationIndex F L = TauCeti.ramificationIndex F M := by
  let _ : Algebra L M := e.toAlgHom.toAlgebra
  have _ : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have _ : Module.Finite F L := TauCeti.finite_of_valuativeExtension F L
  have _ : ValuativeExtension L M := e.toAlgHom.valuativeExtension
  have hfin : Module.finrank L M = 1 := by
    let lin : L ≃ₗ[L] M :=
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
        map_add' := map_add e, map_smul' := fun r x ↦ map_mul e r x }
    rw [← lin.finrank_eq, Module.finrank_self]
  have h1 : TauCeti.ramificationIndex L M = 1 :=
    (TauCeti.isUnramified_of_finrank_eq_one hfin).ramificationIndex_eq_one
  rw [TauCeti.ramificationIndex_tower (K := F) (L := L) M, h1, mul_one]

private theorem ramificationIdxNat_eq_ramificationIndex_adicCompletion {K : Type*} [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    [hw_lies : w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    ramificationIdxNat K p w = TauCeti.ramificationIndex ℚ_[p] (w.adicCompletion K) := by
  dsimp only
  have hw : w ∈ primesOverNat K p := mem_primesOverNat_iff_liesOver_ratPlace.mpr hw_lies
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : Finite (𝓞 ℚ ⧸ (ratPlace p).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPlace p).ne_bot
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [ramificationIdxNat_eq_ramificationIdx_ratPlace hw,
    ← HeightOneSpectrum.ramificationIndex_adicCompletion (K := ℚ) (L := K) (ratPlace p) w,
    TauCeti.ramificationIndex_def (K := (ratPlace p).adicCompletion ℚ) (L := w.adicCompletion K),
    TauCeti.ramificationIndex_def (K := ℚ_[p]) (L := w.adicCompletion K)]
  refine congrArg Subgroup.index ?_
  let uEquiv : ℚ_[p]ˣ ≃* ((ratPlace p).adicCompletion ℚ)ˣ :=
    Units.mapEquiv (padicEquivRatPlace p).toRingEquiv.toMulEquiv
  have hcomp :
      (TauCeti.normalizedValuation (w.adicCompletion K)).comp
          (Units.map (algebraMap ℚ_[p] (w.adicCompletion K) : ℚ_[p] →* w.adicCompletion K)) =
        ((TauCeti.normalizedValuation (w.adicCompletion K)).comp
          (Units.map (algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) :
            (ratPlace p).adicCompletion ℚ →* w.adicCompletion K))).comp uEquiv.toMonoidHom := by
    ext x; simp only [MonoidHom.comp_apply]
    refine congrArg (TauCeti.normalizedValuation (w.adicCompletion K)) (Units.ext ?_)
    change algebraMap ℚ_[p] (w.adicCompletion K) (x : ℚ_[p]) =
      algebraMap ((ratPlace p).adicCompletion ℚ) (w.adicCompletion K) (padicEquivRatPlace p x)
    rw [RingHom.algebraMap_toAlgebra]; exact padicToAdicCompletion_eq_algebraMap p w x
  rw [hcomp, MonoidHom.range_comp _ uEquiv.toMonoidHom,
    MonoidHom.range_eq_top.mpr (show Function.Surjective uEquiv.toMonoidHom from uEquiv.surjective),
    Subgroup.map_top]

private theorem valuativeExtension_padicToAdicCompletion {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    ValuativeExtension ℚ_[p] (w.adicCompletion K) := by
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : MulArchimedean (ValueGroupWithZero ℚ_[p]) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : MulArchimedean (ValueGroupWithZero (w.adicCompletion K)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  exact ValuativeExtension.of_continuous_algebraMap (continuous_padicToAdicCompletion K p w)

private theorem inertiaDegNat_eq_inertiaDegree_adicCompletion {K : Type*} [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    [hw_lies : w.asIdeal.LiesOver (ratPlace p).asIdeal] :
    let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
    let _ : ValuativeExtension ℚ_[p] (w.adicCompletion K) :=
      valuativeExtension_padicToAdicCompletion p w
    inertiaDegNat K p w = TauCeti.inertiaDegree ℚ_[p] (w.adicCompletion K) := by
  dsimp only
  have hw : w ∈ primesOverNat K p := mem_primesOverNat_iff_liesOver_ratPlace.mpr hw_lies
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : ValuativeExtension ℚ_[p] (w.adicCompletion K) :=
    valuativeExtension_padicToAdicCompletion p w
  have _ : MulArchimedean (ValueGroupWithZero ℚ_[p]) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : MulArchimedean (ValueGroupWithZero ((ratPlace p).adicCompletion ℚ)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : Finite (𝓞 ℚ ⧸ (ratPlace p).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPlace p).ne_bot
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [inertiaDegNat_eq_inertiaDeg_ratPlace hw,
    ← HeightOneSpectrum.finrank_residueField_adicCompletion (K := ℚ) (L := K) (ratPlace p) w,
    TauCeti.inertiaDegree_def (K := ℚ_[p]) (L := w.adicCompletion K)]
  have he_vle : ∀ x y : ℚ_[p], padicEquivRatPlace p x ≤ᵥ padicEquivRatPlace p y ↔ x ≤ᵥ y :=
    (padicEquivRatPlace p).toAlgHom.toRingHom.map_vle_map_iff_of_continuous
      (padicEquivRatPlace p).continuous
  let eO : 𝒪[ℚ_[p]] ≃+* 𝒪[(ratPlace p).adicCompletion ℚ] :=
    { toFun := fun x ↦ ⟨padicEquivRatPlace p x.1, by
        rw [Valuation.mem_integer_iff, ← (valuation _).vle_one_iff,
          ← map_one (padicEquivRatPlace p), he_vle, (valuation _).vle_one_iff]; exact x.2⟩
      invFun := fun y ↦ ⟨(padicEquivRatPlace p).symm y.1, by
        have hy := (he_vle ((padicEquivRatPlace p).symm y.1) 1).mp (by
          rw [map_one, (padicEquivRatPlace p).apply_symm_apply]
          exact (valuation _).vle_one_iff.mpr y.2)
        exact (valuation _).vle_one_iff.mp hy⟩
      left_inv := fun x ↦ Subtype.ext ((padicEquivRatPlace p).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((padicEquivRatPlace p).apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul (padicEquivRatPlace p) x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (padicEquivRatPlace p) x.1 y.1) }
  let ek : 𝓀[ℚ_[p]] ≃+* 𝓀[(ratPlace p).adicCompletion ℚ] := IsLocalRing.ResidueField.mapEquiv eO
  refine (Algebra.finrank_eq_of_equiv_equiv ek (RingEquiv.refl 𝓀[w.adicCompletion K]) ?_).symm
  ext x; obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  simp only [RingHom.comp_apply, IsLocalRing.ResidueField.algebraMap_residue, ek]
  refine congrArg (IsLocalRing.residue _) (Subtype.ext ?_)
  rw [Valuation.HasExtension.val_algebraMap, Valuation.HasExtension.val_algebraMap,
    RingHom.algebraMap_toAlgebra]
  exact (padicToAdicCompletion_eq_algebraMap p w y.1).symm

/-- For `w ∈ primesOverNat K p` and `g = padicFactorOfPlace K α p w`, `ramificationIdxNat K p w`
equals `TauCeti.ramificationIndex ℚ_[p] (AdjoinRoot g)` under the spectral-norm local field
structure on `AdjoinRoot g`. -/
theorem ramificationIdxNat_eq_adjoinRoot_ramificationIndex
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p)
    {g : ℚ_[p][X]} (hg : g = padicFactorOfPlace K α p w) :
    let _ : Fact (Irreducible g) := ⟨hg ▸ padicFactorOfPlace_irreducible K α p hw⟩
    let _ : Module.Finite ℚ_[p] (AdjoinRoot g) :=
      (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
    let _ : ValuativeRel (AdjoinRoot g) :=
      TauCeti.algebraicExtensionValuativeRel ℚ_[p] (AdjoinRoot g)
    let _ : TopologicalSpace (AdjoinRoot g) :=
      TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] (AdjoinRoot g)
    let _ : IsNonarchimedeanLocalField (AdjoinRoot g) :=
      TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] (AdjoinRoot g)
    ramificationIdxNat K p w = TauCeti.ramificationIndex ℚ_[p] (AdjoinRoot g) := by
  let _ : Fact (Irreducible g) := ⟨hg ▸ padicFactorOfPlace_irreducible K α p hw⟩
  let _ : Module.Finite ℚ_[p] (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
  let _ : ValuativeRel (AdjoinRoot g) := TauCeti.algebraicExtensionValuativeRel ℚ_[p] _
  let _ : TopologicalSpace (AdjoinRoot g) := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] _
  let _ : ValuativeExtension ℚ_[p] (AdjoinRoot g) :=
    TauCeti.algebraicExtension_valuativeExtension _ _
  let _ : IsNonarchimedeanLocalField (AdjoinRoot g) :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] _
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : ValuativeExtension ℚ_[p] (w.adicCompletion K) :=
    valuativeExtension_padicToAdicCompletion p w
  rw [ramificationIdxNat_eq_ramificationIndex_adicCompletion p,
    ramificationIndex_eq_of_algEquiv (adjoinRootEquivAdicCompletion hα p hw hg).symm]

/-- For `w ∈ primesOverNat K p` and `g = padicFactorOfPlace K α p w`, `inertiaDegNat K p w`
equals `TauCeti.inertiaDegree ℚ_[p] (AdjoinRoot g)` under the spectral-norm local field
structure on `AdjoinRoot g`. -/
theorem inertiaDegNat_eq_adjoinRoot_inertiaDegree
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p)
    {g : ℚ_[p][X]} (hg : g = padicFactorOfPlace K α p w) :
    let _ : Fact (Irreducible g) := ⟨hg ▸ padicFactorOfPlace_irreducible K α p hw⟩
    let _ : Module.Finite ℚ_[p] (AdjoinRoot g) :=
      (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
    let _ : ValuativeRel (AdjoinRoot g) :=
      TauCeti.algebraicExtensionValuativeRel ℚ_[p] (AdjoinRoot g)
    let _ : TopologicalSpace (AdjoinRoot g) :=
      TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] (AdjoinRoot g)
    let _ : ValuativeExtension ℚ_[p] (AdjoinRoot g) :=
      TauCeti.algebraicExtension_valuativeExtension ℚ_[p] (AdjoinRoot g)
    let _ : IsNonarchimedeanLocalField (AdjoinRoot g) :=
      TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] (AdjoinRoot g)
    inertiaDegNat K p w = TauCeti.inertiaDegree ℚ_[p] (AdjoinRoot g) := by
  let _ : Fact (Irreducible g) := ⟨hg ▸ padicFactorOfPlace_irreducible K α p hw⟩
  let _ : Module.Finite ℚ_[p] (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
  let _ : ValuativeRel (AdjoinRoot g) := TauCeti.algebraicExtensionValuativeRel ℚ_[p] _
  let _ : TopologicalSpace (AdjoinRoot g) := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] _
  let _ : ValuativeExtension ℚ_[p] (AdjoinRoot g) :=
    TauCeti.algebraicExtension_valuativeExtension _ _
  let _ : IsNonarchimedeanLocalField (AdjoinRoot g) :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] _
  let _ : w.asIdeal.LiesOver (ratPlace p).asIdeal := mem_primesOverNat_iff_liesOver_ratPlace.mp hw
  let _ : Algebra ℚ_[p] (w.adicCompletion K) := (padicToAdicCompletion K p w).toAlgebra
  have _ : ValuativeExtension ℚ_[p] (w.adicCompletion K) :=
    valuativeExtension_padicToAdicCompletion p w
  rw [inertiaDegNat_eq_inertiaDegree_adicCompletion p]
  exact TauCeti.inertiaDegree_eq_of_algEquiv ℚ_[p] (w.adicCompletion K) (AdjoinRoot g)
    (adjoinRootEquivAdicCompletion hα p hw hg).symm

end PadicFactorization

section SplittingCorollaries

/-! ### Linear factors, irreducible polynomials, and quadratic splitting over `ℚ_[p]` -/

/-- The place of `primesOverNat K p` corresponding to a root `r : ℚ_[p]` of
`(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])`. -/
def placeOfPadicRoot (K : Type*) [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {r : ℚ_[p]} (hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r) :
    ↥(primesOverNat K p) :=
  (primesOverNatEquivPadicFactors K α hα p).symm
    ⟨X - C r, Polynomial.dvd_iff_isRoot.mpr hr, monic_X_sub_C r, irreducible_X_sub_C r⟩

/-- Unfolding lemma for `NumberField.placeOfPadicRoot`. -/
theorem placeOfPadicRoot_def (K : Type*) [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {r : ℚ_[p]} (hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r) :
    placeOfPadicRoot K hα p hr =
      (primesOverNatEquivPadicFactors K α hα p).symm
        ⟨X - C r, Polynomial.dvd_iff_isRoot.mpr hr, monic_X_sub_C r, irreducible_X_sub_C r⟩ :=
  (rfl)

/-- The `ℚ_[p]`-factor at `placeOfPadicRoot K hα p hr` is `X - C r`. -/
@[simp]
theorem padicFactorOfPlace_placeOfPadicRoot {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {r : ℚ_[p]} (hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r) :
    padicFactorOfPlace K α p (placeOfPadicRoot K hα p hr).1 = X - C r := by
  rw [placeOfPadicRoot_def]; exact padicFactorOfPlace_primesOverNatEquivPadicFactors_symm hα p _

/-- Distinct `ℚ_[p]`-roots of `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` correspond to distinct
primes in `primesOverNat K p`. -/
theorem placeOfPadicRoot_injective {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {r₁ r₂ : ℚ_[p]} (hr₁ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r₁)
    (hr₂ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r₂)
    (heq : placeOfPadicRoot K hα p hr₁ = placeOfPadicRoot K hα p hr₂) : r₁ = r₂ := by
  have hfac : (X - C r₁ : ℚ_[p][X]) = X - C r₂ := by
    rw [← padicFactorOfPlace_placeOfPadicRoot hα p hr₁,
      ← padicFactorOfPlace_placeOfPadicRoot hα p hr₂, heq]
  simpa using congrArg (fun P : ℚ_[p][X] ↦ P.coeff 0) hfac

/-- If `r : ℚ_[p]` is a root of `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])`, then its matching prime
`w = placeOfPadicRoot K hα p hr` satisfies `e_w = 1` and `f_w = 1`. -/
theorem ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_root_padic
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {r : ℚ_[p]} (hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r) :
    ramificationIdxNat K p (placeOfPadicRoot K hα p hr).1 = 1 ∧
      inertiaDegNat K p (placeOfPadicRoot K hα p hr).1 = 1 := by
  have hmul : ramificationIdxNat K p (placeOfPadicRoot K hα p hr).1 *
      inertiaDegNat K p (placeOfPadicRoot K hα p hr).1 = 1 := by
    rw [← natDegree_padicFactorOfPlace hα p, padicFactorOfPlace_placeOfPadicRoot, natDegree_X_sub_C]
  exact mul_eq_one.mp hmul

/-- The number of roots of `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` in `ℚ_[p]` is at most the
number of primes `w ∈ primesOverNat K p` with `e_w = 1` and `f_w = 1`. -/
theorem card_roots_padic_le_card_primesOverNat_deg_one
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] :
    ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).roots.card ≤
      ((primesOverNat K p).filter fun w ↦
        ramificationIdxNat K p w = 1 ∧ inertiaDegNat K p w = 1).card := by
  classical
  have hne : (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) ≠ 0 :=
    ((minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _).ne_zero
  have hsep : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).Separable :=
    Separable.map (Algebra.IsSeparable.isSeparable ℚ α)
  rw [← Multiset.toFinset_card_of_nodup (nodup_roots hsep)]
  obtain ⟨w_def, _⟩ := nonempty_primesOverNat K p
  refine Finset.card_le_card_of_injOn
    (fun r ↦ if hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r then
      (placeOfPadicRoot K hα p hr).1 else w_def) ?_ ?_
  · intro r hr_mem
    have hr : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r :=
      (mem_roots hne).mp (Multiset.mem_toFinset.mp hr_mem)
    simp only [dite_eq_left_of_eq_true (eq_true hr), Finset.mem_coe, Finset.mem_filter]
    exact ⟨(placeOfPadicRoot K hα p hr).2,
      ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_root_padic hα p hr⟩
  · intro r₁ hr₁_mem r₂ hr₂_mem heq
    have hr₁ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r₁ :=
      (mem_roots hne).mp (Multiset.mem_toFinset.mp hr₁_mem)
    have hr₂ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).IsRoot r₂ :=
      (mem_roots hne).mp (Multiset.mem_toFinset.mp hr₂_mem)
    simp only [dite_eq_left_of_eq_true (eq_true hr₁),
      dite_eq_left_of_eq_true (eq_true hr₂)] at heq
    exact placeOfPadicRoot_injective hα p hr₁ hr₂ (Subtype.ext heq)

/-- If `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` splits over `ℚ_[p]`, then `p` splits completely
in `K`: `(primesOverNat K p).card = Module.finrank ℚ K` and every prime above `p` has
`e_w = 1` and `f_w = 1`. -/
theorem card_primesOverNat_eq_finrank_of_splits_padic
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (hsplits : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).Splits) :
    (primesOverNat K p).card = Module.finrank ℚ K ∧
      ∀ w ∈ primesOverNat K p, ramificationIdxNat K p w = 1 ∧ inertiaDegNat K p w = 1 := by
  have hroots_card : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).roots.card = Module.finrank ℚ K := by
    rw [← hsplits.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp hα]
  have hle_deg_one := card_roots_padic_le_card_primesOverNat_deg_one hα p
  rw [hroots_card] at hle_deg_one
  have hcard_le : (primesOverNat K p).card ≤ Module.finrank ℚ K := by
    calc (primesOverNat K p).card = ∑ _w ∈ primesOverNat K p, 1 := by simp
      _ ≤ ∑ w ∈ primesOverNat K p, ramificationIdxNat K p w * inertiaDegNat K p w :=
          Finset.sum_le_sum fun w hw ↦
            Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
      _ = Module.finrank ℚ K := sum_ramificationIdxNat_mul_inertiaDegNat K p
  have hcard_eq : (primesOverNat K p).card = Module.finrank ℚ K :=
    le_antisymm hcard_le (hle_deg_one.trans (Finset.card_filter_le _ _))
  exact ⟨hcard_eq, fun w hw ↦
    ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_totally_split hcard_eq hw⟩

/-- If `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` is irreducible over `ℚ_[p]`, then there is a
unique prime `w` of `𝓞 K` lying above `p` (`(primesOverNat K p).card = 1`). -/
theorem card_primesOverNat_eq_one_of_irreducible_padic
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (hirr : Irreducible ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p]))) :
    (primesOverNat K p).card = 1 := by
  obtain ⟨w₀, hw₀⟩ := nonempty_primesOverNat K p
  have hF_mon : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
  have heq : ∀ w ∈ primesOverNat K p, w = w₀ := fun w hw ↦
    padicFactorOfPlace_injective hα p hw hw₀ <|
      (eq_of_monic_of_associated (padicFactorOfPlace_monic K α p w) hF_mon
        ((padicFactorOfPlace_irreducible K α p hw).associated_of_dvd hirr
          (padicFactorOfPlace_dvd K α p w))).trans
      (eq_of_monic_of_associated (padicFactorOfPlace_monic K α p w₀) hF_mon
        ((padicFactorOfPlace_irreducible K α p hw₀).associated_of_dvd hirr
          (padicFactorOfPlace_dvd K α p w₀))).symm
  have hsing : primesOverNat K p = {w₀} := by
    ext w; simp only [Finset.mem_singleton]; exact ⟨fun hw ↦ heq w hw, fun h ↦ h ▸ hw₀⟩
  rw [hsing, Finset.card_singleton]

/-- If `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])` is irreducible over `ℚ_[p]`, then any prime
`w ∈ primesOverNat K p` satisfies `ramificationIdxNat K p w * inertiaDegNat K p w = [K : ℚ]`. -/
theorem ramificationIdxNat_mul_inertiaDegNat_eq_finrank_of_irreducible_padic
    {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    (hirr : Irreducible ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])))
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p) :
    ramificationIdxNat K p w * inertiaDegNat K p w = Module.finrank ℚ K := by
  obtain ⟨w₀, hw₀⟩ :=
    Finset.card_eq_one.mp (card_primesOverNat_eq_one_of_irreducible_padic hα p hirr)
  have hww₀ : w = w₀ := Finset.mem_singleton.mp (hw₀ ▸ hw)
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat K p
  rwa [hw₀, Finset.sum_singleton, ← hww₀] at hsum

private theorem natDegree_X_sq_add_C_mul_X_add_C {R : Type*} [CommRing R] [Nontrivial R]
    (c₁ c₀ : R) : (X ^ 2 + C c₁ * X + C c₀).natDegree = 2 := by compute_degree!

/-- **Quadratic splitting criterion (given a place `w`)**: if `w ∈ primesOverNat K p` has
`padicFactorOfPlace K α p w = X ^ 2 + C c₁ * X + C c₀`, then `e_w * f_w = 2`, and `f_w = 2`
is characterized at `p = 2` and at `p ≠ 2`. -/
theorem quadratic_padicFactor_splitting_of_mem {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime]
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesOverNat K p)
    (c₁ c₀ : ℚ_[p]) (hwq : padicFactorOfPlace K α p w = X ^ 2 + C c₁ * X + C c₀) :
    ramificationIdxNat K p w * inertiaDegNat K p w = 2 ∧
      (p = 2 → (inertiaDegNat K p w = 2 ↔
        ∃ y : ℚ_[p], y ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ = 5 * y ^ 2)) ∧
      (p = 2 → (inertiaDegNat K p w = 2 ↔
        ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
          (PadicInt.toZModPow 3 (u : ℤ_[p]) : ZMod (p ^ 3)) = 5)) ∧
      (p ≠ 2 → (inertiaDegNat K p w = 2 ↔
        ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
          ¬ IsSquare (IsLocalRing.residue ℤ_[p] (u : ℤ_[p])))) := by
  have hef : ramificationIdxNat K p w * inertiaDegNat K p w = 2 := by
    rw [← natDegree_padicFactorOfPlace hα p w, hwq, natDegree_X_sq_add_C_mul_X_add_C]
  have hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀) :=
    hwq ▸ padicFactorOfPlace_irreducible K α p hw
  let _ : Fact (Irreducible (X ^ 2 + C c₁ * X + C c₀)) := ⟨hq_irr⟩
  let L := AdjoinRoot (X ^ 2 + C c₁ * X + C c₀)
  let _ : Module.Finite ℚ_[p] L := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
  let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] L
  let _ : ValuativeExtension ℚ_[p] L := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] L
  let _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have he_eq : ramificationIdxNat K p w = TauCeti.ramificationIndex ℚ_[p] L :=
    ramificationIdxNat_eq_adjoinRoot_ramificationIndex hα p hw hwq.symm
  have hf_iff_unram : inertiaDegNat K p w = 2 ↔ TauCeti.IsUnramified ℚ_[p] L := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one, ← he_eq]
    exact ⟨fun hf2 ↦ by rw [hf2] at hef; omega, fun he1 ↦ by rwa [he1, one_mul] at hef⟩
  refine ⟨hef, fun hp2 ↦ ?_, fun hp2 ↦ ?_, fun hp_odd ↦ ?_⟩
  · subst hp2; exact hf_iff_unram.trans (isUnramified_adjoinRoot_quadratic_two_iff c₁ c₀ hq_irr)
  · subst hp2
    exact hf_iff_unram.trans ((isUnramified_adjoinRoot_quadratic_two_iff c₁ c₀ hq_irr).trans
      (padicTwo_five_mul_sq_iff _))
  · exact hf_iff_unram.trans (isUnramified_adjoinRoot_quadratic_odd_iff hp_odd c₁ c₀ hq_irr)

/-- **Quadratic splitting criterion over `ℚ_[p]`**: for an irreducible quadratic factor
`q = X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]` dividing `(minpoly ℚ α).map (algebraMap ℚ ℚ_[p])`,
its matching prime `w ∈ primesOverNat K p` has `e_w * f_w = 2` and satisfies the dyadic (`p = 2`)
and odd (`p ≠ 2`) inertness characterizations. -/
theorem quadratic_padicFactor_splitting {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] (c₁ c₀ : ℚ_[p])
    (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀))
    (hq_dvd : X ^ 2 + C c₁ * X + C c₀ ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p])) :
    let w := ((primesOverNatEquivPadicFactors K α hα p).symm
      ⟨X ^ 2 + C c₁ * X + C c₀, hq_dvd, by monicity!, hq_irr⟩).1
    ramificationIdxNat K p w * inertiaDegNat K p w = 2 ∧
      (p = 2 → (inertiaDegNat K p w = 2 ↔
        ∃ y : ℚ_[p], y ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ = 5 * y ^ 2)) ∧
      (p = 2 → (inertiaDegNat K p w = 2 ↔
        ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
          (PadicInt.toZModPow 3 (u : ℤ_[p]) : ZMod (p ^ 3)) = 5)) ∧
      (p ≠ 2 → (inertiaDegNat K p w = 2 ↔
        ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
          ¬ IsSquare (IsLocalRing.residue ℤ_[p] (u : ℤ_[p])))) := by
  let w_sub := (primesOverNatEquivPadicFactors K α hα p).symm
    ⟨X ^ 2 + C c₁ * X + C c₀, hq_dvd, by monicity!, hq_irr⟩
  exact quadratic_padicFactor_splitting_of_mem hα p w_sub.2 c₁ c₀
    (padicFactorOfPlace_primesOverNatEquivPadicFactors_symm hα p _)

/-- **Dyadic (`p = 2`) quadratic splitting criterion**: specialized form at `p = 2`. -/
theorem quadratic_padicFactor_splitting_two {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (c₁ c₀ : ℚ_[2])
    (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀))
    (hq_dvd : X ^ 2 + C c₁ * X + C c₀ ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[2])) :
    let w := ((primesOverNatEquivPadicFactors K α hα 2).symm
      ⟨X ^ 2 + C c₁ * X + C c₀, hq_dvd, by monicity!, hq_irr⟩).1
    ramificationIdxNat K 2 w * inertiaDegNat K 2 w = 2 ∧
      (inertiaDegNat K 2 w = 2 ↔ ∃ y : ℚ_[2], y ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ = 5 * y ^ 2) ∧
      (inertiaDegNat K 2 w = 2 ↔
        ∃ u : ℤ_[2]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (2 : ℚ_[2]) ^ (2 * k) * (u : ℚ_[2]) ∧
          (PadicInt.toZModPow 3 (u : ℤ_[2]) : ZMod 8) = 5) := by
  have h := quadratic_padicFactor_splitting hα 2 c₁ c₀ hq_irr hq_dvd
  exact ⟨h.1, h.2.1 rfl, h.2.2.1 rfl⟩

/-- **Odd-prime (`p ≠ 2`) quadratic splitting criterion**: specialized form for odd primes `p`. -/
theorem quadratic_padicFactor_splitting_odd {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (c₁ c₀ : ℚ_[p]) (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀))
    (hq_dvd : X ^ 2 + C c₁ * X + C c₀ ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p])) :
    let w := ((primesOverNatEquivPadicFactors K α hα p).symm
      ⟨X ^ 2 + C c₁ * X + C c₀, hq_dvd, by monicity!, hq_irr⟩).1
    ramificationIdxNat K p w * inertiaDegNat K p w = 2 ∧
      (inertiaDegNat K p w = 2 ↔
        ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
          ¬ IsSquare (IsLocalRing.residue ℤ_[p] (u : ℤ_[p]))) := by
  have h := quadratic_padicFactor_splitting hα p c₁ c₀ hq_irr hq_dvd
  exact ⟨h.1, h.2.2.2 hp⟩

/-! ### Concrete witnesses on `CyclotomicField 4 ℚ` at `p = 2, 3, 5` -/

private lemma cyclotomicField_four_zeta_data :
    ∃ ζ : CyclotomicField 4 ℚ,
      IntermediateField.adjoin ℚ {ζ} = ⊤ ∧ minpoly ℚ ζ = X ^ 2 + 1 := by
  let K := CyclotomicField 4 ℚ
  have _ : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hζsq : ζ ^ 2 = -1 := by
    rcases mul_eq_zero.mp (show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 by linear_combination hζ.pow_eq_one)
      with h | h
    · exact absurd (sub_eq_zero.mp h) (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    · exact eq_neg_of_add_eq_zero_left h
  have hcyc : Polynomial.cyclotomic 4 ℚ = X ^ 2 + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero]; ring
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    rw [← hcyc]; exact Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide)
  have hmp : minpoly ℚ ζ = X ^ 2 + 1 := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (by monicity!)).symm; simp [hζsq]
  have hfin : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.finrank K
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hadj : IntermediateField.adjoin ℚ {ζ} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ), hmp,
      IntermediateField.finrank_top', hfin]; compute_degree!
  exact ⟨ζ, hadj, hmp⟩

private lemma irreducible_X_sq_add_one_of_not_isSquare {p : ℕ} [Fact p.Prime]
    (h : ¬ IsSquare (-1 : ℚ_[p])) : Irreducible (X ^ 2 + 1 : ℚ_[p][X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ_[p][X]).natDegree = 2 := by compute_degree!
  have hmon : (X ^ 2 + 1 : ℚ_[p][X]).Monic := by monicity!
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmon.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  exact h ⟨r, by linear_combination -hr⟩

private lemma not_isSquare_neg_four_zmod_three : ¬ IsSquare (-4 : ZMod 3) := by decide

private lemma cyclotomicField_four_inert_or_ramified_setup (p : ℕ) [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ℚ_[p])) :
    ∃ (α : CyclotomicField 4 ℚ) (hα : IntermediateField.adjoin ℚ {α} = ⊤)
      (hirr : Irreducible (X ^ 2 + C (0 : ℚ_[p]) * X + C 1))
      (hdvd : X ^ 2 + C (0 : ℚ_[p]) * X + C 1 ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p])),
      let w := ((primesOverNatEquivPadicFactors _ α hα p).symm
        ⟨X ^ 2 + C 0 * X + C 1, hdvd, by monicity!, hirr⟩).1
      w ∈ primesOverNat (CyclotomicField 4 ℚ) p ∧
        primesOverNat (CyclotomicField 4 ℚ) p = {w} ∧
        padicFactorOfPlace (CyclotomicField 4 ℚ) α p w = X ^ 2 + 1 := by
  obtain ⟨α, hα, hmp⟩ := cyclotomicField_four_zeta_data
  have hirr0 : Irreducible (X ^ 2 + 1 : ℚ_[p][X]) := irreducible_X_sq_add_one_of_not_isSquare hns
  have hmap_eq : (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) = X ^ 2 + 1 := by rw [hmp]; simp
  have hcard := card_primesOverNat_eq_one_of_irreducible_padic hα p (hmap_eq ▸ hirr0)
  have hirr : Irreducible (X ^ 2 + C (0 : ℚ_[p]) * X + C 1) := by simpa using hirr0
  have hdvd : X ^ 2 + C (0 : ℚ_[p]) * X + C 1 ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) := by
    rw [hmap_eq]; simp
  refine ⟨α, hα, hirr, hdvd, ?_, ?_, ?_⟩
  · exact ((primesOverNatEquivPadicFactors _ α hα p).symm _).2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hmem : ((primesOverNatEquivPadicFactors _ α hα p).symm
        ⟨X ^ 2 + C 0 * X + C 1, hdvd, by monicity!, hirr⟩).1 = u :=
      Finset.mem_singleton.mp (hu ▸ ((primesOverNatEquivPadicFactors _ α hα p).symm _).2)
    rw [hmem]; exact hu
  · rw [padicFactorOfPlace_primesOverNatEquivPadicFactors_symm]; simp

/-- **Witness on `CyclotomicField 4 ℚ` at `p = 2` (ramified)**: unique prime `w` above `2` with
`ramificationIdxNat = 2`, `inertiaDegNat = 1`, and primitive factor `X ^ 2 + 1`. -/
theorem cyclotomicField_four_splitting_two :
    ∃ w ∈ primesOverNat (CyclotomicField 4 ℚ) 2,
      primesOverNat (CyclotomicField 4 ℚ) 2 = {w} ∧
      ramificationIdxNat (CyclotomicField 4 ℚ) 2 w = 2 ∧
      inertiaDegNat (CyclotomicField 4 ℚ) 2 w = 1 ∧
      ∃ α : CyclotomicField 4 ℚ, IntermediateField.adjoin ℚ {α} = ⊤ ∧
        padicFactorOfPlace (CyclotomicField 4 ℚ) α 2 w = X ^ 2 + 1 := by
  have hns : ¬ IsSquare (-1 : ℚ_[2]) := by
    have h := Padic.not_isSquare_intCast_of_not_isSquare_zmod (p := 2) (a := -1) (k := 2)
      (by rintro ⟨x, hx⟩; revert x hx; decide)
    simpa using h
  obtain ⟨α, hα, hirr', hdvd', hw, hsing, hfac⟩ :=
    cyclotomicField_four_inert_or_ramified_setup 2 hns
  obtain ⟨hef, _, h2⟩ := quadratic_padicFactor_splitting_two hα 0 1 hirr' hdvd'
  set w := ((primesOverNatEquivPadicFactors _ α hα 2).symm
    ⟨X ^ 2 + C 0 * X + C 1, hdvd', by monicity!, hirr'⟩).1
  have hnot_inert : inertiaDegNat (CyclotomicField 4 ℚ) 2 w ≠ 2 := by
    intro h_eq
    have h2' : inertiaDegNat (CyclotomicField 4 ℚ) 2 w = 2 ↔
        ∃ u : ℤ_[2]ˣ, ∃ k : ℤ, (0 : ℚ_[2]) ^ 2 - 4 * 1 = (2 : ℚ_[2]) ^ (2 * k) * (u : ℚ_[2]) ∧
          (PadicInt.toZModPow 3 (u : ℤ_[2]) : ZMod 8) = 5 := h2
    rw [h2'] at h_eq
    obtain ⟨u, k, hEq, hu⟩ := h_eq
    have hval := congrArg Padic.valuation hEq
    have h4val : ((0 : ℚ_[2]) ^ 2 - 4 * 1).valuation = 2 := by
      rw [show (0 : ℚ_[2]) ^ 2 - 4 * 1 = -(2 : ℚ_[2]) ^ 2 by norm_num,
        ← Units.val_mk0 (show -(2 : ℚ_[2]) ^ 2 ≠ 0 by norm_num),
        ← Padic.toAdd_normalizedValuation_eq_valuation,
        show Units.mk0 (-(2 : ℚ_[2]) ^ 2) (by norm_num) =
          -(Units.mk0 (2 : ℚ_[2]) two_ne_zero ^ 2) from Units.ext rfl,
        TauCeti.normalizedValuation_neg, map_pow, toAdd_pow, nsmul_eq_mul,
        Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0,
        show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl, Padic.valuation_p]
      norm_num
    have h2_nat : (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) := rfl
    rw [h4val, h2_nat, Padic.valuation_p_zpow_mul _ (PadicInt.coe_ne_zero.mpr u.ne_zero),
      PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit u.isUnit,
      Nat.cast_zero, add_zero] at hval
    have hk : k = 1 := by omega
    rw [hk, mul_one, zero_pow two_ne_zero, zero_sub] at hEq
    have hu_eq : (u : ℚ_[2]) = -1 := by
      rw [show (2 : ℚ_[2]) ^ (2 * (1 : ℤ)) = 4 by norm_num] at hEq
      linear_combination (1 / 4 : ℚ_[2]) * hEq.symm
    have hu_int : (u : ℤ_[2]) = -1 := Subtype.ext (by simpa using hu_eq)
    rw [hu_int, map_neg, map_one] at hu
    exact absurd hu (by decide)
  have hf1 : inertiaDegNat (CyclotomicField 4 ℚ) 2 w = 1 :=
    ((Nat.dvd_prime Nat.prime_two).mp ⟨ramificationIdxNat (CyclotomicField 4 ℚ) 2 w,
      by linarith⟩).resolve_right hnot_inert
  have he2 : ramificationIdxNat (CyclotomicField 4 ℚ) 2 w = 2 := by rwa [hf1, mul_one] at hef
  exact ⟨w, hw, hsing, he2, hf1, α, hα, hfac⟩

/-- **Witness on `CyclotomicField 4 ℚ` at `p = 3` (inert)**: unique prime `w` above `3` with
`ramificationIdxNat = 1`, `inertiaDegNat = 2`, and primitive factor `X ^ 2 + 1`. -/
theorem cyclotomicField_four_splitting_three :
    ∃ w ∈ primesOverNat (CyclotomicField 4 ℚ) 3,
      primesOverNat (CyclotomicField 4 ℚ) 3 = {w} ∧
      ramificationIdxNat (CyclotomicField 4 ℚ) 3 w = 1 ∧
      inertiaDegNat (CyclotomicField 4 ℚ) 3 w = 2 ∧
      ∃ α : CyclotomicField 4 ℚ, IntermediateField.adjoin ℚ {α} = ⊤ ∧
        padicFactorOfPlace (CyclotomicField 4 ℚ) α 3 w = X ^ 2 + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨α, hα, hirr', hdvd', hw, hsing, hfac⟩ := cyclotomicField_four_inert_or_ramified_setup 3
    (Padic.not_isSquare_neg_one_of_mod_four_ne_one 3 (by decide))
  obtain ⟨hef, h3⟩ := quadratic_padicFactor_splitting_odd hα 3 (by decide) 0 1 hirr' hdvd'
  set w := ((primesOverNatEquivPadicFactors _ α hα 3).symm
    ⟨X ^ 2 + C 0 * X + C 1, hdvd', by monicity!, hirr'⟩).1
  have hu4 : IsUnit (-4 : ℤ_[3]) := IsUnit.neg (PadicInt.isUnit_intCast_iff.mpr (by decide))
  have hres_ns : ¬ IsSquare (IsLocalRing.residue ℤ_[3] (hu4.unit : ℤ_[3])) := by
    intro hsq
    have hsq_zmod : IsSquare (-4 : ZMod 3) := by
      have h := hsq.map PadicInt.residueField.toRingHom
      rwa [IsUnit.unit_spec, show IsLocalRing.residue ℤ_[3] (-4) = (-4 : _) from rfl,
        map_neg, map_ofNat] at h
    exact not_isSquare_neg_four_zmod_three hsq_zmod
  have hf2 : inertiaDegNat (CyclotomicField 4 ℚ) 3 w = 2 := by
    have h4 : ((4 : ℤ_[3]) : ℚ_[3]) = 4 := by norm_cast
    refine h3.mpr ⟨hu4.unit, 0, ?_, hres_ns⟩
    simp [IsUnit.unit_spec, h4]
  have he1 : ramificationIdxNat (CyclotomicField 4 ℚ) 3 w = 1 := by rw [hf2] at hef; omega
  exact ⟨w, hw, hsing, he1, hf2, α, hα, hfac⟩

/-- **Witness on `CyclotomicField 4 ℚ` at `p = 5` (completely split)**: two distinct primes
`w₁ ≠ w₂` above `5` with `ramificationIdxNat = 1` and `inertiaDegNat = 1`. -/
theorem cyclotomicField_four_splitting_five :
    (primesOverNat (CyclotomicField 4 ℚ) 5).card = 2 ∧
      ∃ w₁ ∈ primesOverNat (CyclotomicField 4 ℚ) 5,
        ∃ w₂ ∈ primesOverNat (CyclotomicField 4 ℚ) 5,
          w₁ ≠ w₂ ∧
          ramificationIdxNat (CyclotomicField 4 ℚ) 5 w₁ = 1 ∧
          inertiaDegNat (CyclotomicField 4 ℚ) 5 w₁ = 1 ∧
          ramificationIdxNat (CyclotomicField 4 ℚ) 5 w₂ = 1 ∧
          inertiaDegNat (CyclotomicField 4 ℚ) 5 w₂ = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨α, hα, hmp⟩ := cyclotomicField_four_zeta_data
  have h2u : IsUnit (2 : 𝒪[ℚ_[5]]) := Padic.isUnit_two_integerRing (p := 5) (by decide)
  have hres : IsLocalRing.residue 𝒪[ℚ_[5]] 2 ^ 2 = IsLocalRing.residue 𝒪[ℚ_[5]] (-1) := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have h5mem : (5 : 𝒪[ℚ_[5]]) ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[5]] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (TauCeti.Padic.irreducible_natCast_self 5).not_isUnit
    simpa [show (2 : 𝒪[ℚ_[5]]) ^ 2 - -1 = 5 by norm_num] using h5mem
  obtain ⟨rO, hrO_sq, -⟩ :=
    TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (n := 2) h2u h2u hres
  let r : ℚ_[5] := (rO : ℚ_[5])
  have hr_sq : r ^ 2 = -1 := by simpa [r] using congrArg ((↑) : 𝒪[ℚ_[5]] → ℚ_[5]) hrO_sq
  have hr_ne : r ≠ -r := fun h ↦ by
    have hr0 : r = 0 := by linear_combination h / 2
    rw [hr0, zero_pow two_ne_zero] at hr_sq; norm_num at hr_sq
  have hmap_eq : (minpoly ℚ α).map (algebraMap ℚ ℚ_[5]) = X ^ 2 + 1 := by rw [hmp]; simp
  have hr₁ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[5])).IsRoot r := by
    rw [hmap_eq, IsRoot, eval_add, eval_pow, eval_X, eval_one, hr_sq, neg_add_cancel]
  have hr₂ : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[5])).IsRoot (-r) := by
    rw [hmap_eq, IsRoot, eval_add, eval_pow, eval_X, eval_one, neg_sq, hr_sq, neg_add_cancel]
  let w₁ := placeOfPadicRoot (CyclotomicField 4 ℚ) hα 5 hr₁
  let w₂ := placeOfPadicRoot (CyclotomicField 4 ℚ) hα 5 hr₂
  have hne : w₁.1 ≠ w₂.1 := fun heq ↦
    hr_ne (placeOfPadicRoot_injective hα 5 hr₁ hr₂ (Subtype.ext heq))
  have hef₁ := ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_root_padic hα 5 hr₁
  have hef₂ := ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_root_padic hα 5 hr₂
  have hsplits : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[5])).Splits := by
    rw [hmap_eq]
    have hfac : (X ^ 2 + 1 : ℚ_[5][X]) = (X - C r) * (X - C (-r)) := calc
      (X ^ 2 + 1 : ℚ_[5][X]) = X ^ 2 - C (r ^ 2) := by
        rw [hr_sq, map_neg, map_one, sub_neg_eq_add]
      _ = (X - C r) * (X - C (-r)) := by rw [map_pow, C_neg]; ring
    rw [hfac]; exact (Splits.X_sub_C r).mul (Splits.X_sub_C (-r))
  have hcard := (card_primesOverNat_eq_finrank_of_splits_padic hα 5 hsplits).1
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  rw [hfin] at hcard
  exact ⟨hcard, w₁.1, w₁.2, w₂.1, w₂.2, hne, hef₁.1, hef₁.2, hef₂.1, hef₂.2⟩

end SplittingCorollaries

end NumberField
