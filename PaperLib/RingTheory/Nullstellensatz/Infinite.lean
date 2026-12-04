module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Krull--Lang Infinite-Dimensional Nullstellensatz and Coordinate Pullbacks

This module establishes the Krull--Lang--Amitsur infinite-dimensional forms of Zariski's lemma and
Hilbert's weak and strong Nullstellensatz under the strict cardinal bound `#σ < #K`, develops the
coordinate-projection pullback formulas and finite-subset directed-colimit presentation for
multivariate polynomial rings in arbitrary variable sets, and provides both positive uncountable
witnesses over `ℂ` and countable sharpness counterexamples over `AlgebraicClosure ℚ`.

When `t : E` is transcendental over a field `F`, Amitsur's partial-fraction trick shows that the
family `fun a : F ↦ (t - algebraMap F E a)⁻¹` is `F`-linearly independent, forcing every field
extension `E / F` with `Module.rank F E < #F` to be algebraic. For a polynomial ring
`MvPolynomial σ K` with `#σ < #K`, combining Zariski's lemma in the finite case with the monomial
basis rank bound `Module.rank K (MvPolynomial σ K) = #(σ →₀ ℕ) = #σ` in the infinite case proves
that `MvPolynomial σ K ⧸ 𝔪` is algebraic over `K` for every maximal ideal `𝔪`. Over an
algebraically closed field `K` with `#σ < #K`, this yields the maximal-ideal point characterization,
the weak Nullstellensatz, and—via Rabinowitsch's trick on `Option σ` using `#(Option σ) < #K`—the
strong Nullstellensatz `vanishingIdeal K (zeroLocus K I) = I.radical`.

## Main declarations

* `Algebra.linearIndependent_inv_sub_algebraMap_of_not_isAlgebraic`: `F`-linear independence of
  `fun a : F ↦ (t - algebraMap F E a)⁻¹` for `t : E` transcendental over `F`.
* `Algebra.isAlgebraic_of_rank_lt_card`, `Algebra.isAlgebraic_of_rank_lt_card'`: algebraicity of a
  field extension `E / F` whose `F`-vector-space rank is strictly smaller than `#F`.
* `MvPolynomial.quotient_isAlgebraic_of_isMaximal_of_lift_card_lt`,
  `MvPolynomial.quotient_isAlgebraic_of_isMaximal_of_card_lt`: cardinality Zariski lemma for maximal
  ideals of `MvPolynomial σ K` when `#σ < #K`.
* `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal_of_lift_card_lt`,
  `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal_of_card_lt`,
  `MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton_of_lift_card_lt`,
  `MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton_of_card_lt`: maximal-ideal
  characterization over algebraically closed `K` when `#σ < #K`.
* `MvPolynomial.zeroLocus_eq_empty_iff_of_lift_card_lt`,
  `MvPolynomial.zeroLocus_eq_empty_iff_of_card_lt`,
  `MvPolynomial.zeroLocus_nonempty_iff_ne_top_of_lift_card_lt`,
  `MvPolynomial.zeroLocus_nonempty_iff_ne_top_of_card_lt`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical_of_lift_card_lt`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical_of_card_lt`: infinite-dimensional weak and
  strong Hilbert Nullstellensatz when `#σ < #K`.
* `MvPolynomial.mem_zeroLocus_map_rename_iff`, `MvPolynomial.zeroLocus_map_rename`,
  `MvPolynomial.zeroLocus_map_rename_subtype`, `MvPolynomial.vanishingIdeal_preimage_restrict`:
  coordinate-projection pullback identities for `zeroLocus` and `vanishingIdeal`.
* `MvPolynomial.finsetDirectLimitAlgEquiv`, `MvPolynomial.finsetDirectLimitAlgEquiv_of`,
  `MvPolynomial.finsetDirectLimitAlgEquiv_symm_X`: canonical `R`-algebra isomorphism identifying the
  directed colimit of `MvPolynomial I R` over `I : Finset σ` with `MvPolynomial σ R`.
* `MvPolynomial.vanishingIdeal_zeroLocus_nat_complex`,
  `MvPolynomial.exists_isMaximal_zeroLocus_eq_empty_of_countable`,
  `MvPolynomial.exists_isMaximal_zeroLocus_eq_empty_algebraicClosure_rat`: positive witness on
  `MvPolynomial ℕ ℂ` and countable sharpness counterexamples over `AlgebraicClosure ℚ`.
-/

public section

open scoped Cardinal

universe u v

/-! ### Amitsur's Resolvent Linear Independence and Cardinality Algebraicity -/

namespace Algebra

section AmitsurRankBound

private lemma sub_algebraMap_ne_zero_of_not_isAlgebraic {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] {t : E} (ht : ¬ IsAlgebraic F t) (a : F) :
    t - algebraMap F E a ≠ 0 := by
  intro h0
  refine ht ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, ?_⟩
  simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h0

/-- **Amitsur's resolvent linear-independence lemma**: if `t : E` in a field extension `E / F` is
not algebraic over `F`, then the indexed family `fun a : F ↦ (t - algebraMap F E a)⁻¹` is
`F`-linearly independent. -/
theorem linearIndependent_inv_sub_algebraMap_of_not_isAlgebraic
    {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E] {t : E}
    (ht : ¬ IsAlgebraic F t) :
    LinearIndependent F (fun a : F ↦ (t - algebraMap F E a)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro S c hsum a₀ ha₀
  have ht_ne : ∀ b : F, t - algebraMap F E b ≠ 0 :=
    sub_algebraMap_ne_zero_of_not_isAlgebraic ht
  let P : Polynomial F :=
    ∑ a ∈ S, Polynomial.C (c a) * ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)
  have haeval : Polynomial.aeval t P = 0 := by
    have hterm : ∀ a ∈ S,
        Polynomial.aeval t
            (Polynomial.C (c a) * ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)) =
          (c a • (t - algebraMap F E a)⁻¹) * ∏ b ∈ S, (t - algebraMap F E b) := by
      intro a ha
      rw [map_mul, Polynomial.aeval_C, map_prod, Algebra.smul_def, mul_assoc]
      congr 1
      have hprod :
          (t - algebraMap F E a) *
              ∏ b ∈ S.erase a, Polynomial.aeval t (Polynomial.X - Polynomial.C b) =
            ∏ b ∈ S, (t - algebraMap F E b) := by
        simp_rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        exact Finset.mul_prod_erase S (fun b ↦ t - algebraMap F E b) ha
      rw [← hprod, inv_mul_cancel_left₀ (ht_ne a)]
    calc
      Polynomial.aeval t P
        = ∑ a ∈ S, Polynomial.aeval t
            (Polynomial.C (c a) * ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)) :=
          map_sum _ _ _
      _ = ∑ a ∈ S, (c a • (t - algebraMap F E a)⁻¹) * ∏ b ∈ S, (t - algebraMap F E b) :=
          Finset.sum_congr rfl hterm
      _ = (∑ a ∈ S, c a • (t - algebraMap F E a)⁻¹) * ∏ b ∈ S, (t - algebraMap F E b) :=
          (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hsum, zero_mul]
  have hP0 : P = 0 := by_contra fun hP ↦ ht ⟨P, hP, haeval⟩
  have heval0 : Polynomial.aeval a₀ P = 0 := by simp [hP0]
  have heval_eq : Polynomial.aeval a₀ P = c a₀ * ∏ b ∈ S.erase a₀, (a₀ - b) := by
    simp only [P, map_sum, map_mul, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_self, RingHom.id_apply]
    refine Finset.sum_eq_single a₀ (fun a _ hne ↦ ?_) (fun hnotMem ↦ absurd ha₀ hnotMem)
    have hmem : a₀ ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, ha₀⟩
    have hprod0 : ∏ b ∈ S.erase a, (a₀ - b) = 0 :=
      Finset.prod_eq_zero hmem (sub_self a₀)
    rw [hprod0, mul_zero]
  rw [heval_eq] at heval0
  have hprod_ne : (∏ b ∈ S.erase a₀, (a₀ - b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  exact (mul_eq_zero.mp heval0).resolve_right hprod_ne

/-- **Amitsur--Krull--Lang rank criterion (universe-polymorphic form)**: a field extension `E / F`
satisfying `Cardinal.lift.{u} (Module.rank F E) < Cardinal.lift.{v} #F` is algebraic. -/
theorem isAlgebraic_of_rank_lt_card
    {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    (hrank : Cardinal.lift.{u} (Module.rank F E) < Cardinal.lift.{v} #F) :
    Algebra.IsAlgebraic F E :=
  ⟨fun t ↦ by_contra fun ht ↦
    not_lt_of_ge
      (linearIndependent_inv_sub_algebraMap_of_not_isAlgebraic (t := t) ht).cardinal_lift_le_rank
      hrank⟩

/-- **Amitsur--Krull--Lang rank criterion (same-universe form)**: a field extension `E / F` in a
common universe satisfying `Module.rank F E < #F` is algebraic. -/
theorem isAlgebraic_of_rank_lt_card'
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (hrank : Module.rank F E < #F) :
    Algebra.IsAlgebraic F E :=
  isAlgebraic_of_rank_lt_card (by simpa only [Cardinal.lift_id] using hrank)

end AmitsurRankBound

end Algebra

/-! ### Cardinality Zariski Lemma and Infinite-Dimensional Nullstellensatz -/

namespace MvPolynomial

section CardinalZariski

/-- **Cardinality Zariski lemma (universe-polymorphic form)**: over any field `K` and variable type
`σ` satisfying `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`, the residue field
`MvPolynomial σ K ⧸ 𝔪` at every maximal ideal `𝔪` is algebraic over `K`. -/
theorem quotient_isAlgebraic_of_isMaximal_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    {𝔪 : Ideal (MvPolynomial σ K)} [𝔪.IsMaximal] :
    Algebra.IsAlgebraic K (MvPolynomial σ K ⧸ 𝔪) := by
  rcases finite_or_infinite σ with hfin | hinf
  · let : Field (MvPolynomial σ K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
      (Ideal.Quotient.mk 𝔪) Ideal.Quotient.mk_surjective
  · let : Field (MvPolynomial σ K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have hquot : Module.rank K (MvPolynomial σ K ⧸ 𝔪) ≤ Module.rank K (MvPolynomial σ K) :=
      LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ K 𝔪).toLinearMap
        Ideal.Quotient.mk_surjective
    have hpoly : Module.rank K (MvPolynomial σ K) = Cardinal.lift.{u} #σ := by
      rw [MvPolynomial.rank_eq_lift, Cardinal.mk_finsupp_nat,
        max_eq_left (Cardinal.aleph0_le_mk σ)]
    refine Algebra.isAlgebraic_of_rank_lt_card ?_
    simpa only [Cardinal.lift_lift] using
      Cardinal.lift_lt.{_, u}.mpr ((hquot.trans_eq hpoly).trans_lt hcard)

/-- **Cardinality Zariski lemma**: over any field `K` and variable type `σ` in the same universe
with `#σ < #K`, the residue field `MvPolynomial σ K ⧸ 𝔪` at every maximal ideal `𝔪` is algebraic
over `K`. -/
theorem quotient_isAlgebraic_of_isMaximal_of_card_lt
    {K σ : Type u} [Field K] (hcard : #σ < #K)
    {𝔪 : Ideal (MvPolynomial σ K)} [𝔪.IsMaximal] :
    Algebra.IsAlgebraic K (MvPolynomial σ K ⧸ 𝔪) :=
  quotient_isAlgebraic_of_isMaximal_of_lift_card_lt
    (by simpa only [Cardinal.lift_id] using hcard)

end CardinalZariski

section InfiniteNullstellensatz

/-- **Maximal ideals in `MvPolynomial σ K` (universe-polymorphic form)**: over an algebraically
closed field `K` with `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`, every maximal ideal `I` of
`MvPolynomial σ K` is the vanishing ideal of a single point `x : σ → K`. -/
theorem eq_vanishingIdeal_singleton_of_isMaximal_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsMaximal) :
    ∃ x : σ → K, I = vanishingIdeal K {x} := by
  let : Field (MvPolynomial σ K ⧸ I) := Ideal.Quotient.field I
  have : Algebra.IsAlgebraic K (MvPolynomial σ K ⧸ I) :=
    quotient_isAlgebraic_of_isMaximal_of_lift_card_lt hcard
  let φ : (MvPolynomial σ K ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  let x : σ → K := fun s ↦ φ (Ideal.Quotient.mk I (X s))
  have haeval : aeval x = φ.comp (Ideal.Quotient.mkₐ K I) := by ext s; simp [x]
  refine ⟨x, ?_⟩
  ext p
  rw [mem_vanishingIdeal_singleton_iff, haeval, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- **Maximal ideals in `MvPolynomial σ K`**: over an algebraically closed field `K` with
`#σ < #K`, every maximal ideal `I` of `MvPolynomial σ K` is the vanishing ideal of a single point
`x : σ → K`. -/
theorem eq_vanishingIdeal_singleton_of_isMaximal_of_card_lt
    {K σ : Type u} [Field K] [IsAlgClosed K] (hcard : #σ < #K)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsMaximal) :
    ∃ x : σ → K, I = vanishingIdeal K {x} :=
  eq_vanishingIdeal_singleton_of_isMaximal_of_lift_card_lt
    (by simpa only [Cardinal.lift_id] using hcard) hI

/-- **Characterization of maximal ideals (universe-polymorphic form)**: over an algebraically
closed field `K` with `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`, an ideal `I` of
`MvPolynomial σ K` is maximal if and only if `I = vanishingIdeal K {x}` for some `x : σ → K`. -/
theorem isMaximal_iff_eq_vanishingIdeal_singleton_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    {I : Ideal (MvPolynomial σ K)} :
    I.IsMaximal ↔ ∃ x : σ → K, I = vanishingIdeal K {x} :=
  ⟨eq_vanishingIdeal_singleton_of_isMaximal_of_lift_card_lt hcard,
    fun ⟨_, hx⟩ ↦ hx ▸ inferInstance⟩

/-- **Characterization of maximal ideals**: over an algebraically closed field `K` with `#σ < #K`,
an ideal `I` of `MvPolynomial σ K` is maximal if and only if `I = vanishingIdeal K {x}` for some
`x : σ → K`. -/
theorem isMaximal_iff_eq_vanishingIdeal_singleton_of_card_lt
    {K σ : Type u} [Field K] [IsAlgClosed K] (hcard : #σ < #K)
    {I : Ideal (MvPolynomial σ K)} :
    I.IsMaximal ↔ ∃ x : σ → K, I = vanishingIdeal K {x} :=
  isMaximal_iff_eq_vanishingIdeal_singleton_of_lift_card_lt
    (by simpa only [Cardinal.lift_id] using hcard)

/-- **Infinite-dimensional weak Nullstellensatz (universe-polymorphic form)**: over an
algebraically closed field `K` with `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`, an ideal `I` of
`MvPolynomial σ K` satisfies `zeroLocus K I = ∅` if and only if `I = ⊤`. -/
theorem zeroLocus_eq_empty_iff_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    {I : Ideal (MvPolynomial σ K)} :
    zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun hemp ↦ by_contra fun hne ↦ ?_, fun htop ↦ by simp [htop]⟩
  obtain ⟨𝔪, h𝔪max, hI𝔪⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal_of_lift_card_lt hcard h𝔪max
  have hx : x ∈ zeroLocus K I :=
    zeroLocus_anti_mono hI𝔪 (zeroLocus_vanishingIdeal_le {x} rfl)
  rw [hemp] at hx
  exact hx

/-- **Infinite-dimensional weak Nullstellensatz**: over an algebraically closed field `K` with
`#σ < #K`, an ideal `I` of `MvPolynomial σ K` satisfies `zeroLocus K I = ∅` if and only if
`I = ⊤`. -/
theorem zeroLocus_eq_empty_iff_of_card_lt
    {K σ : Type u} [Field K] [IsAlgClosed K] (hcard : #σ < #K)
    {I : Ideal (MvPolynomial σ K)} :
    zeroLocus K I = ∅ ↔ I = ⊤ :=
  zeroLocus_eq_empty_iff_of_lift_card_lt (by simpa only [Cardinal.lift_id] using hcard)

/-- **Infinite-dimensional weak Nullstellensatz (nonemptiness, universe-polymorphic form)**: over
an algebraically closed field `K` with `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`,
`zeroLocus K I` is nonempty if and only if `I ≠ ⊤`. -/
theorem zeroLocus_nonempty_iff_ne_top_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    {I : Ideal (MvPolynomial σ K)} :
    (zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, zeroLocus_eq_empty_iff_of_lift_card_lt hcard]

/-- **Infinite-dimensional weak Nullstellensatz (nonemptiness form)**: over an algebraically closed
field `K` with `#σ < #K`, `zeroLocus K I` is nonempty if and only if `I ≠ ⊤`. -/
theorem zeroLocus_nonempty_iff_ne_top_of_card_lt
    {K σ : Type u} [Field K] [IsAlgClosed K] (hcard : #σ < #K)
    {I : Ideal (MvPolynomial σ K)} :
    (zeroLocus K I).Nonempty ↔ I ≠ ⊤ :=
  zeroLocus_nonempty_iff_ne_top_of_lift_card_lt (by simpa only [Cardinal.lift_id] using hcard)

/-- **Krull--Lang infinite-dimensional strong Nullstellensatz (universe-polymorphic form)**: over
an algebraically closed field `K` with `Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K`, every ideal
`I` of `MvPolynomial σ K` satisfies `vanishingIdeal K (zeroLocus K I) = I.radical`. -/
theorem vanishingIdeal_zeroLocus_eq_radical_of_lift_card_lt
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K]
    (hcard : Cardinal.lift.{u} #σ < Cardinal.lift.{v} #K)
    (I : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K I) = I.radical := by
  refine le_antisymm (fun f hf ↦ ?_) (radical_le_vanishingIdeal_zeroLocus I)
  have hopt : Cardinal.lift.{u} #(Option σ) < Cardinal.lift.{v} #K := by
    rw [Cardinal.mk_option, Cardinal.lift_add, Cardinal.lift_one]
    exact Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk K)) hcard
  let J : Ideal (MvPolynomial (Option σ) K) :=
    I.map (rename Option.some) ⊔ Ideal.span {rename Option.some f * X none - 1}
  have hemp : zeroLocus K J = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyI : (y ∘ Option.some) ∈ zeroLocus K I := by
      intro p hp
      have hp' := hy (rename Option.some p) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
      simpa only [aeval_rename] using hp'
    have hspan := hy (rename Option.some f * X none - 1)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simp only [map_sub, map_mul, aeval_rename, aeval_X, map_one, hf _ hyI, zero_mul,
      zero_sub, neg_eq_zero, one_ne_zero] at hspan
  have htop : J = ⊤ := (zeroLocus_eq_empty_iff_of_lift_card_lt hopt).mp hemp
  have h1 : (1 : MvPolynomial σ K) ∈ J.comap (rename (R := K) Option.some) := by
    rw [htop]
    trivial
  obtain ⟨n, hn⟩ := Ideal.mem_comap_rename_some_map_rename_some_sup_span_iff.mp h1
  rw [mul_one] at hn
  exact Ideal.mem_radical_iff.mpr ⟨n, hn⟩

/-- **Krull--Lang infinite-dimensional strong Nullstellensatz**: over an algebraically closed field
`K` with `#σ < #K`, every ideal `I` of `MvPolynomial σ K` satisfies
`vanishingIdeal K (zeroLocus K I) = I.radical`. -/
theorem vanishingIdeal_zeroLocus_eq_radical_of_card_lt
    {K σ : Type u} [Field K] [IsAlgClosed K] (hcard : #σ < #K)
    (I : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K I) = I.radical :=
  vanishingIdeal_zeroLocus_eq_radical_of_lift_card_lt
    (by simpa only [Cardinal.lift_id] using hcard) I

end InfiniteNullstellensatz

/-! ### Coordinate-Projection Pullbacks and Finite-Variable Colimit Presentation -/

section CoordinatePullbacks

section ZeroLocusRename

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

/-- Membership in the `K`-zero locus of the extended ideal `I.map (rename ι)` holds if and only if
the pulled-back tuple `x ∘ ι` belongs to `zeroLocus K I`. -/
@[grind =]
theorem mem_zeroLocus_map_rename_iff (ι : τ → σ) (I : Ideal (MvPolynomial τ k)) (x : σ → K) :
    x ∈ zeroLocus K (I.map (rename ι)) ↔ (x ∘ ι) ∈ zeroLocus K I := by
  refine ⟨fun hx p hp ↦ ?_, fun hx q hq ↦ ?_⟩
  · simpa only [aeval_rename] using hx (rename ι p) (Ideal.mem_map_of_mem _ hp)
  · rw [← RingHom.mem_ker]
    refine ((Ideal.map_le_iff_le_comap (I := I)).mpr fun p hp ↦ ?_) hq
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename]
    exact hx p hp

/-- **Coordinate pullback of affine zero loci**: over any field extension `K / k` and map of
variable sets `ι : τ → σ`, extending `I : Ideal (MvPolynomial τ k)` along `rename ι` pulls
`zeroLocus K I` back along precomposition `fun x : σ → K ↦ x ∘ ι`. -/
theorem zeroLocus_map_rename (ι : τ → σ) (I : Ideal (MvPolynomial τ k)) :
    zeroLocus K (I.map (rename ι)) = (fun x : σ → K ↦ x ∘ ι) ⁻¹' zeroLocus K I :=
  Set.ext fun x ↦ mem_zeroLocus_map_rename_iff ι I x

/-- **Coordinate-restriction pullback of affine zero loci**: for any subset `I : Set σ` and ideal
`J : Ideal (MvPolynomial I k)`, extending `J` along `rename Subtype.val` pulls `zeroLocus K J`
back along `I.domRestrict : (σ → K) → (I → K)`. -/
theorem zeroLocus_map_rename_subtype (I : Set σ) (J : Ideal (MvPolynomial I k)) :
    zeroLocus K (J.map (rename (Subtype.val : I → σ))) = I.domRestrict ⁻¹' zeroLocus K J :=
  zeroLocus_map_rename (Subtype.val : I → σ) J

end ZeroLocusRename

section VanishingIdealPreimage

/-- **Vanishing ideal of a coordinate-restriction cylinder**: over any infinite field `K`, variable
type `σ`, subset `I : Set σ`, and point set `X : Set (I → K)`, the vanishing ideal of
`I.domRestrict ⁻¹' X` in `MvPolynomial σ K` equals the extension of `vanishingIdeal K X` along
`rename (Subtype.val : I → σ)`. -/
theorem vanishingIdeal_preimage_restrict
    {K σ : Type*} [Field K] [Infinite K] (I : Set σ) (X : Set (I → K)) :
    vanishingIdeal K (I.domRestrict ⁻¹' X) =
      (vanishingIdeal K X).map (rename (Subtype.val : I → σ)) := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · let e : ↑(Iᶜ) ⊕ ↑I ≃ σ := (Equiv.sumComm ↑(Iᶜ) ↑I).trans (Equiv.Set.sumCompl I)
    let Ψ : MvPolynomial σ K ≃ₐ[K] MvPolynomial ↑(Iᶜ) (MvPolynomial ↑I K) :=
      (renameEquiv K e.symm).trans (sumAlgEquiv K ↑(Iᶜ) ↑I)
    let F_poly : MvPolynomial ↑(Iᶜ) (MvPolynomial ↑I K) := Ψ f
    have he_inr : ∀ a : ↑I, e (Sum.inr a) = a.1 := fun a ↦ by simp [e]
    have hΨ_symm_C : ∀ p : MvPolynomial ↑I K,
        Ψ.symm (C p) = rename (Subtype.val : ↑I → σ) p := by
      intro p
      have h1 : (sumAlgEquiv K ↑(Iᶜ) ↑I).symm (C p) = rename Sum.inr p := by
        apply (sumAlgEquiv K ↑(Iᶜ) ↑I).injective
        rw [AlgEquiv.apply_symm_apply]
        exact (DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr K ↑(Iᶜ) ↑I) p).symm
      change rename e ((sumAlgEquiv K ↑(Iᶜ) ↑I).symm (C p)) = _
      rw [h1, rename_rename]
      have hcomp : (e ∘ Sum.inr : ↑I → σ) = Subtype.val := _root_.funext he_inr
      rw [hcomp]
    have hcoeff_mem : ∀ m : ↑(Iᶜ) →₀ ℕ, F_poly.coeff m ∈ vanishingIdeal K X := by
      intro m
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [aeval_eq_eval, ← coeff_map]
      suffices MvPolynomial.map (eval y) F_poly = 0 by simp [this]
      refine MvPolynomial.funext fun z ↦ ?_
      rw [map_zero]
      let x : σ → K := Sum.elim z y ∘ e.symm
      have hx_mem : x ∈ I.domRestrict ⁻¹' X := by
        have hxy : I.domRestrict x = y := by
          ext a
          rw [Set.domRestrict_apply, ← he_inr a]
          change (Sum.elim z y) (e.symm (e (Sum.inr a))) = y a
          simp
        rw [Set.mem_preimage, hxy]
        exact hy
      have heval_eq :
          (eval z).comp (MvPolynomial.map (eval y)) =
            (eval x).comp Ψ.symm.toRingHom := by
        refine MvPolynomial.ringHom_ext' ?_ ?_
        · refine MvPolynomial.ringHom_ext' (RingHom.ext fun c ↦ ?_) (fun a ↦ ?_)
          · simp only [RingHom.comp_apply, map_C, eval_C]
            change c = eval x (Ψ.symm (C (C c)))
            simp [Ψ]
          · simp only [RingHom.comp_apply, map_C, eval_X, eval_C]
            change y a = eval x (Ψ.symm (C (MvPolynomial.X a)))
            rw [hΨ_symm_C, eval_rename, eval_X]
            change y a = x (a : σ)
            rw [← he_inr a]
            change y a = (Sum.elim z y) (e.symm (e (Sum.inr a)))
            simp
        · intro b
          simp only [RingHom.comp_apply, map_X, eval_X]
          change z b = eval x (Ψ.symm (MvPolynomial.X b))
          have hX : Ψ.symm (MvPolynomial.X b) = MvPolynomial.X (e (Sum.inl b)) := by
            change rename e ((sumAlgEquiv K ↑(Iᶜ) ↑I).symm (MvPolynomial.X b)) = _
            rw [sumAlgEquiv_symm_X, rename_X]
          rw [hX, eval_X]
          change z b = (Sum.elim z y) (e.symm (e (Sum.inl b)))
          simp
      have hval := DFunLike.congr_fun heval_eq F_poly
      have hval' : eval z (MvPolynomial.map (eval y) F_poly) = eval x (Ψ.symm F_poly) := hval
      rw [hval', AlgEquiv.symm_apply_apply, ← aeval_eq_eval]
      exact hf x hx_mem
    have hf_eq : f = Ψ.symm F_poly := (Ψ.symm_apply_apply f).symm
    rw [hf_eq, F_poly.as_sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rw [monomial_eq, map_mul, hΨ_symm_C]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff_mem m))
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_rename]
    exact hp (I.domRestrict x) hx

end VanishingIdealPreimage

end CoordinatePullbacks

section FinsetDirectLimit

/-- Variable-inclusion homomorphisms `rename (Set.inclusion h)` equip the family of finite-subset
polynomial rings `MvPolynomial I R` (`I : Finset σ`) with a `DirectedSystem` structure. -/
scoped instance instDirectedSystemFinsetRename (R σ : Type*) [CommSemiring R] :
    DirectedSystem (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h p ↦ (rename (Set.inclusion h)).toRingHom p) where
  map_self := fun ⦃_⦄ p ↦ by
    change rename id p = p
    simp
  map_map := fun ⦃_ _ _⦄ hIJ hJK p ↦ by
    change rename (Set.inclusion hJK) (rename (Set.inclusion hIJ) p) =
      rename (Set.inclusion (hIJ.trans hJK)) p
    rw [rename_rename]
    rfl

/-- Canonical `R`-algebra structure on the directed colimit of finite-variable polynomial rings
`Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R) ...`, induced from stage `∅ : Finset σ`. -/
noncomputable scoped instance instAlgebraFinsetDirectLimit
    {R σ : Type*} [CommRing R] :
    Algebra R
      (Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom)) :=
  ((Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
    (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ∅).comp C).toAlgebra

private noncomputable def finsetDirectLimitToMvPolynomialRingHom {R σ : Type*} [CommRing R] :
    Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) →+*
      MvPolynomial σ R :=
  Ring.DirectLimit.lift (fun I : Finset σ ↦ MvPolynomial I R)
    (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom)
    (MvPolynomial σ R)
    (fun I ↦ (rename (Subtype.val : I → σ)).toRingHom)
    fun _ _ h p ↦ by
      change rename Subtype.val (rename (Set.inclusion h) p) = rename Subtype.val p
      rw [rename_rename]
      rfl

private noncomputable def mvPolynomialToFinsetDirectLimitRingHom {R σ : Type*} [CommRing R] :
    MvPolynomial σ R →+*
      Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) :=
  eval₂Hom
    ((Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ∅).comp C)
    fun s ↦
      Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) {s}
        (X ⟨s, Finset.mem_singleton_self s⟩)

private noncomputable def finsetDirectLimitRingEquiv {R σ : Type*} [CommRing R] :
    Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ≃+*
      MvPolynomial σ R :=
  RingEquiv.ofRingHom finsetDirectLimitToMvPolynomialRingHom mvPolynomialToFinsetDirectLimitRingHom
    (MvPolynomial.ringHom_ext'
      (RingHom.ext fun r ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, mvPolynomialToFinsetDirectLimitRingHom,
          eval₂Hom_C, finsetDirectLimitToMvPolynomialRingHom, Ring.DirectLimit.lift_of,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C])
      (fun s ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, mvPolynomialToFinsetDirectLimitRingHom,
          eval₂Hom_X', finsetDirectLimitToMvPolynomialRingHom, Ring.DirectLimit.lift_of,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]))
    (Ring.DirectLimit.hom_ext _ fun I ↦ MvPolynomial.ringHom_ext'
      (RingHom.ext fun r ↦ by
        simp only [RingHom.comp_apply, RingHom.id_comp]
        have h1 : finsetDirectLimitToMvPolynomialRingHom
            (Ring.DirectLimit.of (fun J : Finset σ ↦ MvPolynomial J R)
              (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) I (C r)) = C r := by
          simp [finsetDirectLimitToMvPolynomialRingHom]
        have h2 : mvPolynomialToFinsetDirectLimitRingHom (C r : MvPolynomial σ R) =
            Ring.DirectLimit.of (fun J : Finset σ ↦ MvPolynomial J R)
              (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ∅ (C r) := by
          simp [mvPolynomialToFinsetDirectLimitRingHom]
        rw [h1, h2]
        have h0I : (∅ : Finset σ) ≤ I := Finset.empty_subset I
        have hof := Ring.DirectLimit.of_f (G := fun J : Finset σ ↦ MvPolynomial J R)
          (f := fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) h0I (C r)
        have hC : (rename (Set.inclusion h0I)).toRingHom (C r) = C r := rename_C _ r
        rw [hC] at hof
        exact hof.symm)
      (fun t ↦ by
        simp only [RingHom.comp_apply, RingHom.id_comp]
        have h1 : finsetDirectLimitToMvPolynomialRingHom
            (Ring.DirectLimit.of (fun J : Finset σ ↦ MvPolynomial J R)
              (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) I (X t)) = X t.1 := by
          simp [finsetDirectLimitToMvPolynomialRingHom]
        have h2 : mvPolynomialToFinsetDirectLimitRingHom (X t.1 : MvPolynomial σ R) =
            Ring.DirectLimit.of (fun J : Finset σ ↦ MvPolynomial J R)
              (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) {t.1}
              (X ⟨t.1, Finset.mem_singleton_self t.1⟩) := by
          simp [mvPolynomialToFinsetDirectLimitRingHom]
        rw [h1, h2]
        have ht : ({t.1} : Finset σ) ≤ I := Finset.singleton_subset_iff.mpr t.2
        have hof := Ring.DirectLimit.of_f (G := fun J : Finset σ ↦ MvPolynomial J R)
          (f := fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ht
          (X ⟨t.1, Finset.mem_singleton_self t.1⟩ : MvPolynomial ({t.1} : Finset σ) R)
        have hX : (rename (R := R) (Set.inclusion ht)).toRingHom
            (X ⟨t.1, Finset.mem_singleton_self t.1⟩) = X t := rename_X _ _
        rw [hX] at hof
        exact hof.symm))

/-- **Directed-colimit presentation of `MvPolynomial σ R`**: over any commutative ring `R` and
variable set `σ`, `MvPolynomial σ R` is canonically `R`-algebra isomorphic to the directed colimit
of `MvPolynomial I R` over all finite subsets `I : Finset σ` ordered by inclusion. -/
noncomputable def finsetDirectLimitAlgEquiv {R σ : Type*} [CommRing R] :
    Ring.DirectLimit (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ≃ₐ[R]
      MvPolynomial σ R where
  __ := finsetDirectLimitRingEquiv (R := R) (σ := σ)
  commutes' r := by
    change finsetDirectLimitToMvPolynomialRingHom
      (Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ∅ (C r)) = C r
    simp [finsetDirectLimitToMvPolynomialRingHom]

section FinsetDirectLimitAPI

variable {R σ : Type*} [CommRing R]

@[simp, grind =]
theorem finsetDirectLimitAlgEquiv_of (I : Finset σ) (p : MvPolynomial I R) :
    finsetDirectLimitAlgEquiv
        (Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
          (fun _ _ h ↦ ⇑(rename (Set.inclusion h))) I p) =
      rename (Subtype.val : I → σ) p := by
  change finsetDirectLimitToMvPolynomialRingHom
    (Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
      (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) I p) = _
  simp [finsetDirectLimitToMvPolynomialRingHom]

/-- Characterization of the underlying ring homomorphism of `MvPolynomial.finsetDirectLimitAlgEquiv`
as `Ring.DirectLimit.lift` along the variable inclusions `rename Subtype.val`. -/
theorem finsetDirectLimitAlgEquiv_def :
    (finsetDirectLimitAlgEquiv (R := R) (σ := σ)).toRingHom =
      Ring.DirectLimit.lift (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom)
        (MvPolynomial σ R)
        (fun I ↦ (rename (Subtype.val : I → σ)).toRingHom)
        fun _ _ h p ↦ by
          change rename Subtype.val (rename (Set.inclusion h) p) = rename Subtype.val p
          rw [rename_rename]
          rfl := by
  refine Ring.DirectLimit.hom_ext _ fun I ↦ RingHom.ext fun p ↦ ?_
  simp only [RingHom.comp_apply, Ring.DirectLimit.lift_of]
  exact finsetDirectLimitAlgEquiv_of I p

@[simp, grind =]
theorem finsetDirectLimitAlgEquiv_symm_X (s : σ) :
    (finsetDirectLimitAlgEquiv (R := R) (σ := σ)).symm (X s) =
      Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) {s}
        (X ⟨s, Finset.mem_singleton_self s⟩) := by
  change mvPolynomialToFinsetDirectLimitRingHom (X s : MvPolynomial σ R) = _
  simp [mvPolynomialToFinsetDirectLimitRingHom]

@[simp, grind =]
theorem finsetDirectLimitAlgEquiv_symm_C (r : R) :
    (finsetDirectLimitAlgEquiv (R := R) (σ := σ)).symm (C r) =
      Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) ∅ (C r) := by
  change mvPolynomialToFinsetDirectLimitRingHom (C r : MvPolynomial σ R) = _
  simp [mvPolynomialToFinsetDirectLimitRingHom]

/-- Applying `finsetDirectLimitAlgEquiv.symm` to `rename Subtype.val p` recovers the colimit stage
element `Ring.DirectLimit.of ... I p`. -/
@[simp, grind =]
theorem finsetDirectLimitAlgEquiv_symm_rename_subtype (I : Finset σ) (p : MvPolynomial I R) :
    (finsetDirectLimitAlgEquiv (R := R) (σ := σ)).symm (rename (Subtype.val : I → σ) p) =
      Ring.DirectLimit.of (fun I : Finset σ ↦ MvPolynomial I R)
        (fun _ _ h ↦ (rename (Set.inclusion h)).toRingHom) I p := by
  rw [← finsetDirectLimitAlgEquiv_of I p, AlgEquiv.symm_apply_apply]
  rfl

end FinsetDirectLimitAPI

end FinsetDirectLimit

/-! ### Concrete Witnesses: `ℂ[X_n | n : ℕ]` versus `AlgebraicClosure ℚ` -/

section Witnesses

/-- **Positive infinite-dimensional witness over `ℂ`**: since `#ℕ = ℵ₀ < 𝔠 = #ℂ`, every ideal `I`
of `MvPolynomial ℕ ℂ` satisfies the strong Nullstellensatz `vanishingIdeal ℂ (zeroLocus ℂ I) =
I.radical`. -/
theorem vanishingIdeal_zeroLocus_nat_complex (I : Ideal (MvPolynomial ℕ ℂ)) :
    vanishingIdeal ℂ (zeroLocus ℂ I) = I.radical :=
  vanishingIdeal_zeroLocus_eq_radical_of_card_lt
    (by rw [Cardinal.mk_nat, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) I

/-- **Sharpness of `#σ < #K` over any countable algebraically closed field**: for any countable
algebraically closed field `K`, `MvPolynomial ℕ K` admits a maximal ideal `𝔪` whose `K`-rational
affine zero locus `zeroLocus K 𝔪` is empty. -/
theorem exists_isMaximal_zeroLocus_eq_empty_of_countable
    (K : Type*) [Field K] [IsAlgClosed K] [Countable K] :
    ∃ 𝔪 : Ideal (MvPolynomial ℕ K), 𝔪.IsMaximal ∧ zeroLocus K 𝔪 = ∅ := by
  obtain ⟨e, he⟩ := exists_surjective_nat K
  let L := FractionRing (Polynomial K)
  let s : L := algebraMap (Polynomial K) L Polynomial.X
  have hs_sub : ∀ a : K,
      s - algebraMap K L a = algebraMap (Polynomial K) L (Polynomial.X - Polynomial.C a) :=
    fun a ↦ by
      rw [map_sub, IsScalarTower.algebraMap_apply K (Polynomial K) L, Polynomial.algebraMap_eq]
  have hs_ne : ∀ a : K, s - algebraMap K L a ≠ 0 := fun a ↦ by
    rw [hs_sub a]
    exact (map_ne_zero_iff (algebraMap (Polynomial K) L)
      (IsFractionRing.injective (Polynomial K) L)).mpr (Polynomial.X_sub_C_ne_zero a)
  let v : ℕ → L := fun n ↦ Nat.casesOn n s fun m ↦ (s - algebraMap K L (e m))⁻¹
  let ε : MvPolynomial ℕ K →ₐ[K] L := aeval v
  have hpoly_mem : ∀ p : Polynomial K, algebraMap (Polynomial K) L p ∈ ε.range := fun p ↦ by
    have hcomp : ε.comp (Polynomial.aeval (X 0 : MvPolynomial ℕ K)) =
        IsScalarTower.toAlgHom K (Polynomial K) L := by ext; simp [ε, v, s]
    exact ⟨Polynomial.aeval (X 0) p, DFunLike.congr_fun hcomp p⟩
  have hmultiset_inv_mem : ∀ M : Multiset K,
      (algebraMap (Polynomial K) L
        (M.map fun a : K ↦ Polynomial.X - Polynomial.C a).prod)⁻¹ ∈ ε.range := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, inv_one]
      exact one_mem ε.range
    | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_inv_rev]
      obtain ⟨m, rfl⟩ := he a
      exact mul_mem ih (hs_sub (e m) ▸ ⟨X (m + 1), by simp [ε, v]⟩)
  have hinv_mem : ∀ {q : Polynomial K}, q ≠ 0 →
      (algebraMap (Polynomial K) L q)⁻¹ ∈ ε.range := fun {q} _ ↦ by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, mul_inv_rev]
    have hc_mem : (algebraMap (Polynomial K) L (Polynomial.C q.leadingCoeff))⁻¹ ∈ ε.range := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) L,
        ← map_inv₀]
      exact ε.range.algebraMap_mem _
    exact mul_mem (hmultiset_inv_mem q.roots) hc_mem
  have hsurj : Function.Surjective ε := fun z ↦ by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) z
    rw [div_eq_mul_inv]
    exact mul_mem (hpoly_mem p) (hinv_mem (mem_nonZeroDivisors_iff_ne_zero.mp hq))
  refine ⟨RingHom.ker ε.toRingHom, RingHom.ker_isMaximal_of_surjective ε.toRingHom hsurj, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨m, hm⟩ := he (x 0)
  let p_m : MvPolynomial ℕ K := (X 0 - C (e m)) * X (m + 1) - 1
  have hp_mem : p_m ∈ RingHom.ker ε.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [p_m, ε, map_sub, map_mul, map_one, aeval_X, aeval_C, v]
    change (s - algebraMap K L (e m)) * (s - algebraMap K L (e m))⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ (hs_ne (e m)), sub_self]
  have hx0 : eval x p_m = 0 := by simpa only [aeval_eq_eval] using hx p_m hp_mem
  simp only [p_m, map_sub, map_mul, map_one, eval_X, eval_C, hm, sub_self, zero_mul, zero_sub,
    neg_eq_zero] at hx0
  exact one_ne_zero hx0

private lemma countable_algebraicClosure_rat : Countable (AlgebraicClosure ℚ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl)

/-- **Sharpness counterexample over `AlgebraicClosure ℚ`**: because `#ℕ = #(AlgebraicClosure ℚ) =
ℵ₀`, the polynomial ring `MvPolynomial ℕ (AlgebraicClosure ℚ)` admits a maximal ideal `𝔪` whose
`AlgebraicClosure ℚ`-valued zero locus is empty. -/
theorem exists_isMaximal_zeroLocus_eq_empty_algebraicClosure_rat :
    ∃ 𝔪 : Ideal (MvPolynomial ℕ (AlgebraicClosure ℚ)),
      𝔪.IsMaximal ∧ zeroLocus (AlgebraicClosure ℚ) 𝔪 = ∅ := by
  have : Countable (AlgebraicClosure ℚ) := countable_algebraicClosure_rat
  exact exists_isMaximal_zeroLocus_eq_empty_of_countable (AlgebraicClosure ℚ)

end Witnesses

end MvPolynomial
