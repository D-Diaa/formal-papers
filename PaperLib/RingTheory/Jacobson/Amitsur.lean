module

public import PaperLib.RingTheory.Spectrum.Goldman
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial

/-!
# Amitsur's Theorem for Countable-Dimensional Algebras over Uncountable Fields

This module proves Amitsur's theorem for countable-dimensional commutative algebras over
uncountable fields (the uncountable-field Nullstellensatz) and its finite-type subalgebra
corollaries:

1. **Transcendental inverse-shift independence and countable-dimensional field extensions**: if
   $t \in L$ is transcendental over a field $k$, the family $\{(t - c)^{-1} \mid c \in k\}$ is
   $k$-linearly independent (`Field.linearIndependent_sub_algebraMap_inv`). Consequently, when $k$
   is uncountable, every field extension $L / k$ with $\dim_k(L) \le \aleph_0$ is algebraic
   (`Field.isAlgebraic_of_rank_le_aleph0_of_uncountable`), and when $k$ is also algebraically
   closed, the structure map $k \to L$ is bijective
   (`Field.algebraMap_bijective_of_rank_le_aleph0_of_uncountable`).
2. **Amitsur's theorem for Goldman domains, Jacobson rings, and residue fields**: over an
   uncountable field $k$, every countable-dimensional Goldman domain $R$ is already a field
   (`Ring.IsGoldmanDomain.isField_of_rank_le_aleph0_of_uncountable`). Combining this with
   Kaplansky's Goldman criterion (`isJacobsonRing_iff_forall_isGoldman_isMaximal` from
   `PaperLib.RingTheory.Spectrum.Goldman`) shows that every countable-dimensional commutative
   $k$-algebra $R$ is a Jacobson ring (`Ring.isJacobsonRing_of_rank_le_aleph0_of_uncountable`), and
   when $k$ is algebraically closed every maximal ideal $M$ of $R$ satisfies $R / M \cong k$
   (`Ideal.IsMaximal.algebraMap_quotient_bijective_of_rank_le_aleph0`).
3. **Arbitrary subalgebras of finite-type algebras**: any subalgebra $R \subseteq S$ of a
   finite-type commutative $k$-algebra $S$ has countable $k$-rank
   (`Subalgebra.rank_le_aleph0_of_finiteType`) even when $R$ itself is not finitely generated. Over
   an uncountable field $k$, every such subalgebra $R$ is a Jacobson ring
   (`Subalgebra.isJacobsonRing_of_finiteType_of_uncountable`), and when $k$ is algebraically
   closed, $k \to R / M$ is bijective for every maximal ideal $M$ of $R$
   (`Subalgebra.IsMaximal.algebraMap_quotient_bijective_of_finiteType`).
4. **Concrete witnesses and sharpness**: every $\mathbb{C}$-subalgebra $R \subseteq
   \mathbb{C}[X_0, X_1]$ is a Jacobson ring (`Complex.isJacobsonRing_subalgebra_mvPolynomial`),
   whereas over the countable field $\mathbb{Q}$ the localization $\mathbb{Q}[X]_{(X)}$ has
   countable $\mathbb{Q}$-rank (`Rat.rank_localization_atPrime_span_X_le_aleph0`) yet is not a
   Jacobson ring (`Rat.not_isJacobsonRing_localization_atPrime_span_X`).

## Main declarations

* `Field.linearIndependent_sub_algebraMap_inv`: linear independence of
  $\{(t - c)^{-1} \mid c \in k\}$ for a transcendental element $t$ over $k$.
* `Field.isAlgebraic_of_rank_le_aleph0_of_uncountable`: countable-dimensional field extensions over
  uncountable fields are algebraic.
* `Field.algebraMap_bijective_of_rank_le_aleph0_of_uncountable`: countable-dimensional field
  extensions over uncountable algebraically closed fields are trivial.
* `Ring.IsGoldmanDomain.isField_of_rank_le_aleph0_of_uncountable`: countable-dimensional Goldman
  domains over uncountable fields are fields.
* `Ring.isJacobsonRing_of_rank_le_aleph0_of_uncountable`: **Amitsur's Theorem** — every
  countable-dimensional commutative algebra over an uncountable field is a Jacobson ring.
* `Ideal.IsMaximal.algebraMap_quotient_bijective_of_rank_le_aleph0`: weak Nullstellensatz for
  countable-dimensional commutative algebras over uncountable algebraically closed fields.
* `Algebra.rank_le_aleph0_of_finiteType`, `Subalgebra.rank_le_aleph0_of_finiteType`: countable
  rank bound for finite-type commutative algebras and arbitrary subalgebras thereof.
* `Subalgebra.isJacobsonRing_of_finiteType_of_uncountable`,
  `Subalgebra.IsMaximal.algebraMap_quotient_bijective_of_finiteType`: Jacobson and Nullstellensatz
  properties for arbitrary subalgebras of finite-type algebras over uncountable fields.
* `Complex.isJacobsonRing_subalgebra_mvPolynomial`,
  `Complex.algebraMap_quotient_bijective_subalgebra_mvPolynomial`, `Rat.instIsMaximalSpanX`,
  `Rat.rank_localization_atPrime_span_X_le_aleph0`,
  `Rat.not_isJacobsonRing_localization_atPrime_span_X`: positive $\mathbb{C}$-subalgebra
  witnesses and countable-field sharpness counterexample $\mathbb{Q}[X]_{(X)}$.
-/

@[expose] public section

open Cardinal

/-! ### 1. Transcendental Inverse Shifts and Countable-Dimensional Field Extensions -/

namespace Field

/-- If $t \in L$ is transcendental over a field $k$, then the shifted reciprocals
$\{(t - c)^{-1} \mid c \in k\}$ are linearly independent over $k$. -/
theorem linearIndependent_sub_algebraMap_inv {k L : Type*} [Field k] [Field L] [Algebra k L]
    {t : L} (ht : ¬ IsAlgebraic k t) :
    LinearIndependent k (fun c : k ↦ (t - algebraMap k L c)⁻¹) :=
  Transcendental.linearIndependent_sub_inv ht

/-- Every countable-dimensional field extension $L / k$ over an uncountable field $k$ is
algebraic. -/
theorem isAlgebraic_of_rank_le_aleph0_of_uncountable {k : Type*} {L : Type*} [Field k]
    [Uncountable k] [Field L] [Algebra k L] (hrank : Module.rank k L ≤ Cardinal.aleph0) :
    Algebra.IsAlgebraic k L := by
  refine ⟨fun t ↦ by_contra fun ht ↦ ?_⟩
  have hli := (linearIndependent_sub_algebraMap_inv ht).cardinal_lift_le_rank
  have hk : Cardinal.aleph0 < #k := Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable k›
  have hlt : Cardinal.aleph0 < Cardinal.lift #k := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.mpr hk
  have hle : Cardinal.lift (Module.rank k L) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hrank
  exact (hlt.trans_le (hli.trans hle)).false

/-- Every countable-dimensional field extension $L / k$ over an uncountable algebraically closed
field $k$ has bijective structure map $k \to L$. -/
theorem algebraMap_bijective_of_rank_le_aleph0_of_uncountable {k L : Type*} [Field k]
    [Uncountable k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hrank : Module.rank k L ≤ Cardinal.aleph0) :
    Function.Bijective (algebraMap k L) := by
  have : Algebra.IsAlgebraic k L := isAlgebraic_of_rank_le_aleph0_of_uncountable hrank
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Field

/-! ### 2. Amitsur's Theorem for Goldman Domains, Jacobson Rings, and Residue Fields -/

namespace Ring

/-- Over an uncountable field $k$, every countable-dimensional Goldman domain $R$ is a field. -/
theorem IsGoldmanDomain.isField_of_rank_le_aleph0_of_uncountable {k R : Type*} [Field k]
    [Uncountable k] [CommRing R] [Algebra k R] (hrank : Module.rank k R ≤ Cardinal.aleph0)
    (hG : Ring.IsGoldmanDomain R) : IsField R := by
  have : IsDomain R := hG.isDomain
  obtain ⟨u, hu, hFu⟩ := Ring.isGoldmanDomain_iff_exists_isField_away.mp hG
  let S := Localization.Away u
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b := Module.Basis.ofVectorSpace k R
  have hcnt_idx : Countable (Module.Basis.ofVectorSpaceIndex k R) :=
    Cardinal.mk_le_aleph0_iff.mp (b.mk_eq_rank''.symm ▸ hrank)
  let v : Module.Basis.ofVectorSpaceIndex k R × ℕ → S := fun p ↦
    algebraMap R S (b p.1) * IsLocalization.Away.invSelf u ^ p.2
  have hspan : Submodule.span k (Set.range v) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨n, r, hz⟩ := IsLocalization.Away.surj u z
    have hmul : algebraMap R S u ^ n * IsLocalization.Away.invSelf u ^ n = (1 : S) := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    have hzeq : z = algebraMap R S r * IsLocalization.Away.invSelf u ^ n := by
      calc z = z * (algebraMap R S u ^ n * IsLocalization.Away.invSelf u ^ n) := by
            rw [hmul, mul_one]
        _ = (z * algebraMap R S u ^ n) * IsLocalization.Away.invSelf u ^ n := by
            rw [mul_assoc]
        _ = algebraMap R S r * IsLocalization.Away.invSelf u ^ n := by rw [hz]
    let g : R →ₗ[k] S :=
      { toFun := fun x ↦ algebraMap R S x * IsLocalization.Away.invSelf u ^ n
        map_add' := fun x y ↦ by rw [map_add, add_mul]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply k R S, mul_assoc] }
    have hr_span : r ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    have hmem_map : g r ∈ Submodule.span k (g '' Set.range b) := by
      rw [← LinearMap.map_span]
      exact Submodule.mem_map_of_mem hr_span
    have hsub : g '' Set.range b ⊆ Set.range v := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨(i, n), rfl⟩
    exact hzeq ▸ Submodule.span_mono hsub hmem_map
  have hrankS : Module.rank k S ≤ Cardinal.aleph0 := by
    calc Module.rank k S = Module.rank k (⊤ : Submodule k S) :=
          (Submodule.topEquiv (R := k) (M := S)).rank_eq.symm
      _ = Module.rank k (Submodule.span k (Set.range v)) := by rw [hspan]
      _ ≤ #(Set.range v) := rank_span_le (Set.range v)
      _ ≤ #(Module.Basis.ofVectorSpaceIndex k R × ℕ) := Cardinal.mk_range_le
      _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  let _ : Field S := hFu.toField
  have : Algebra.IsAlgebraic k S := Field.isAlgebraic_of_rank_le_aleph0_of_uncountable hrankS
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
  have : Algebra.IsAlgebraic k R := Algebra.IsAlgebraic.tower_bot_of_injective hinj
  exact isField_of_isIntegral_of_isField' (Field.toIsField k)

/-- **Amitsur's Theorem**: every countable-dimensional commutative algebra $R$ over an uncountable
field $k$ is a Jacobson ring. -/
theorem isJacobsonRing_of_rank_le_aleph0_of_uncountable {k R : Type*} [Field k] [Uncountable k]
    [CommRing R] [Algebra k R] (hrank : Module.rank k R ≤ Cardinal.aleph0) :
    IsJacobsonRing R := by
  refine isJacobsonRing_iff_forall_isGoldman_isMaximal.mpr fun P hP ↦ ?_
  have hG : Ring.IsGoldmanDomain (R ⧸ P) := Ideal.isGoldman_iff_isGoldmanDomain_quotient.mp hP
  have hrankQ : Module.rank k (R ⧸ P) ≤ Cardinal.aleph0 :=
    (LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ k P).toLinearMap
      Ideal.Quotient.mk_surjective).trans hrank
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr
    (hG.isField_of_rank_le_aleph0_of_uncountable hrankQ)

end Ring

namespace Ideal

/-- Over an uncountable algebraically closed field $k$, the structure map $k \to R / M$ is
bijective for every maximal ideal $M$ of a countable-dimensional commutative $k$-algebra $R$. -/
theorem IsMaximal.algebraMap_quotient_bijective_of_rank_le_aleph0 {k R : Type*} [Field k]
    [Uncountable k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    (hrank : Module.rank k R ≤ Cardinal.aleph0) (M : Ideal R) [M.IsMaximal] :
    Function.Bijective (algebraMap k (R ⧸ M)) := by
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  have hrankQ : Module.rank k (R ⧸ M) ≤ Cardinal.aleph0 :=
    (LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ k M).toLinearMap
      Ideal.Quotient.mk_surjective).trans hrank
  exact Field.algebraMap_bijective_of_rank_le_aleph0_of_uncountable hrankQ

end Ideal

/-! ### 3. Arbitrary Subalgebras of Finite-Type Commutative Algebras -/

namespace Algebra

/-- Every finite-type commutative algebra $S$ over a commutative ring $k$ has $k$-rank at most
$\aleph_0$. -/
theorem rank_le_aleph0_of_finiteType {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] : Module.rank k S ≤ Cardinal.aleph0 := by
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k S›
  have hsurj := f.toLinearMap.lift_rank_le_of_surjective hf
  have hpoly : Module.rank k (MvPolynomial (Fin n) k) ≤ Cardinal.aleph0 := by
    cases subsingleton_or_nontrivial k
    · simp [rank_subsingleton]
    · have : Countable (Fin n →₀ ℕ) :=
        (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).injective.countable
      rw [MvPolynomial.rank_eq_lift]
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α := Fin n →₀ ℕ))
  have hpoly' : Cardinal.lift (Module.rank k (MvPolynomial (Fin n) k)) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hpoly
  exact Cardinal.lift_le.mp (by rw [Cardinal.lift_aleph0]; exact hsurj.trans hpoly')

end Algebra

namespace Subalgebra

/-- Any $k$-subalgebra $R$ of a finite-type commutative $k$-algebra $S$ has $k$-rank at most
$\aleph_0$ (even if $R$ is not finitely generated over $k$). -/
theorem rank_le_aleph0_of_finiteType {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (R : Subalgebra k S) : Module.rank k R ≤ Cardinal.aleph0 :=
  (LinearMap.rank_le_of_injective R.val.toLinearMap Subtype.val_injective).trans
    Algebra.rank_le_aleph0_of_finiteType

/-- Any subalgebra $R$ of a finite-type commutative algebra $S$ over an uncountable field $k$ is a
Jacobson ring. -/
theorem isJacobsonRing_of_finiteType_of_uncountable {k S : Type*} [Field k] [Uncountable k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (R : Subalgebra k S) :
    IsJacobsonRing R :=
  Ring.isJacobsonRing_of_rank_le_aleph0_of_uncountable R.rank_le_aleph0_of_finiteType

/-- For any subalgebra $R$ of a finite-type commutative algebra $S$ over an uncountable
algebraically closed field $k$ and any maximal ideal $M \subseteq R$, the structure map
$k \to R / M$ is bijective. -/
theorem IsMaximal.algebraMap_quotient_bijective_of_finiteType {k S : Type*} [Field k]
    [Uncountable k] [IsAlgClosed k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (R : Subalgebra k S) (M : Ideal R) [M.IsMaximal] :
    Function.Bijective (algebraMap k (R ⧸ M)) :=
  Ideal.IsMaximal.algebraMap_quotient_bijective_of_rank_le_aleph0
    R.rank_le_aleph0_of_finiteType M

end Subalgebra

/-! ### 4. Concrete Witnesses and Countable-Field Sharpness Counterexample -/

section Witnesses

namespace Complex

/-- Every $\mathbb{C}$-subalgebra $R$ of $\mathbb{C}[X_0, X_1]$ is a Jacobson ring. -/
theorem isJacobsonRing_subalgebra_mvPolynomial (R : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ)) :
    IsJacobsonRing R := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact R.isJacobsonRing_of_finiteType_of_uncountable

/-- For every $\mathbb{C}$-subalgebra $R$ of $\mathbb{C}[X_0, X_1]$ and every maximal ideal
$M \subseteq R$, the canonical map $\mathbb{C} \to R / M$ is bijective. -/
theorem algebraMap_quotient_bijective_subalgebra_mvPolynomial
    (R : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ)) (M : Ideal R) [M.IsMaximal] :
    Function.Bijective (algebraMap ℂ (R ⧸ M)) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact Subalgebra.IsMaximal.algebraMap_quotient_bijective_of_finiteType R M

end Complex

namespace Rat

open Polynomial in
/-- The principal ideal `(X)` of `ℚ[X]` is maximal (hence prime). -/
instance instIsMaximalSpanX : (Ideal.span {(X : ℚ[X])}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X

open Polynomial in
/-- The localization $\mathbb{Q}[X]_{(X)}$ has countable $\mathbb{Q}$-rank
`≤ Cardinal.aleph0`. -/
theorem rank_localization_atPrime_span_X_le_aleph0 :
    Module.rank ℚ (Localization.AtPrime (Ideal.span {(X : ℚ[X])})) ≤ Cardinal.aleph0 := by
  let P : Ideal ℚ[X] := Ideal.span {X}
  calc Module.rank ℚ (Localization.AtPrime P) ≤ #(Localization.AtPrime P) := rank_le_card _ _
    _ ≤ #(ℚ[X]) := IsLocalization.cardinalMk_le P.primeCompl
    _ ≤ max #ℚ Cardinal.aleph0 := Polynomial.cardinalMk_le_max
    _ ≤ Cardinal.aleph0 := max_le (Cardinal.mkRat.le) le_rfl

open Polynomial in
/-- Sharpness counterexample: although $\mathbb{Q}[X]_{(X)}$ is a countable-dimensional
commutative $\mathbb{Q}$-algebra, it is not a Jacobson ring (so `[Uncountable k]` is essential in
Amitsur's theorem). -/
theorem not_isJacobsonRing_localization_atPrime_span_X :
    ¬ IsJacobsonRing (Localization.AtPrime (Ideal.span {(X : ℚ[X])})) := by
  let P : Ideal ℚ[X] := Ideal.span {X}
  let A := Localization.AtPrime P
  intro hJ
  have hbot_jac : (⊥ : Ideal A).jacobson = ⊥ := hJ.out Ideal.isPrime_bot.isRadical
  have hmax_bot : IsLocalRing.maximalIdeal A = ⊥ := by
    rw [← hbot_jac, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hX_mem : algebraMap ℚ[X] A X ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A P X).mpr (Ideal.mem_span_singleton_self X)
  rw [hmax_bot, Ideal.mem_bot] at hX_mem
  have hinj : Function.Injective (algebraMap ℚ[X] A) :=
    IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  exact X_ne_zero ((injective_iff_map_eq_zero' (algebraMap ℚ[X] A)).mp hinj X |>.mp hX_mem)

end Rat

end Witnesses
