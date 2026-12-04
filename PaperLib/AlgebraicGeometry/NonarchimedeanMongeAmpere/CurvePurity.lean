module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Algebraic Purity on 1-Dimensional Special-Fiber Affine Charts

Proves the key algebraic purity lemma for integral proper flat curve models over a rank-1
valuation ring `R` (e.g. `K°`): on an affine chart `Spec A` whose special-fiber radical
`√(m_R A) = p_η` is a single prime ideal of `A` with every prime strictly above `p_η`
maximal, any element `f₁ ∈ A \ p_η` dividing a nonzero `c ∈ m_R` in `A` must be a unit in `A`.
-/

public section

namespace AlgebraicGeometry.CurvePurity

section Helpers

private lemma exists_dvd_all_of_finset {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → R) :
    ∃ k₀ ∈ s, ∀ k ∈ s, ∃ r : R, f k = f k₀ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hsn : s.Nonempty
    · obtain ⟨b, hbs, hb⟩ := ih hsn
      rcases ValuationRing.dvd_total (f a) (f b) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact ⟨1, (mul_one _).symm⟩
        · obtain ⟨r₁, hr₁⟩ := hb k hks
          obtain ⟨r₀, hr₀⟩ := h
          exact ⟨r₀ * r₁, by rw [hr₁, hr₀, mul_assoc]⟩
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact h
        · exact hb k hks
    · rw [Finset.not_nonempty_iff_eq_empty] at hsn
      subst hsn
      refine ⟨a, Finset.mem_singleton_self a, fun k hk ↦ ?_⟩
      rw [Finset.mem_singleton.mp hk]
      exact ⟨1, (mul_one _).symm⟩

private lemma injective_eval₂_of_mem_maximal_not_mem_prime {R A : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
    {pη m : Ideal A} [pη.IsPrime] [m.IsMaximal] (hpηm : pη ≤ m)
    (hmR : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ pη)
    {f₁ : A} (hf₁m : f₁ ∈ m) (hf₁p : f₁ ∉ pη) :
    Function.Injective (Polynomial.eval₂RingHom (algebraMap R A) f₁) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hPne
  obtain ⟨k₀, hk₀, hdiv⟩ := exists_dvd_all_of_finset P.support hsupp P.coeff
  have hk₀_ne : P.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀
  choose r_coeff hr_coeff using fun k (hk : k ∈ P.support) ↦ hdiv k hk
  let Q : Polynomial R := ∑ k ∈ P.support.attach, Polynomial.monomial k.1 (r_coeff k.1 k.2)
  have hQ_coeff : ∀ k, Q.coeff k =
      if hk : k ∈ P.support then r_coeff k hk else 0 := fun k ↦ by
    dsimp only [Q]
    change (Polynomial.lcoeff R k)
      (∑ x ∈ P.support.attach, Polynomial.monomial x.1 (r_coeff x.1 x.2)) = _
    rw [map_sum]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro ⟨j, hj⟩ _ hne
        have hjk : j ≠ k := fun heq ↦ hne (Subtype.ext heq)
        simp [Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact absurd (Finset.mem_attach _ ⟨k, hk⟩) hnot
    · refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
      have hjk : j ≠ k := fun heq ↦ hk (heq ▸ hj)
      simp [Polynomial.coeff_monomial, hjk]
  have hPQ : P = Polynomial.C (P.coeff k₀) * Q := by
    ext k
    rw [Polynomial.coeff_C_mul, hQ_coeff k]
    by_cases hk : k ∈ P.support
    · simp only [hk, dite_true]
      exact hr_coeff k hk
    · simp only [hk, dite_false, mul_zero]
      exact Polynomial.notMem_support_iff.mp hk
  have hQ0 : Polynomial.eval₂ (algebraMap R A) f₁ Q = 0 := by
    have hmul : algebraMap R A (P.coeff k₀) *
        Polynomial.eval₂ (algebraMap R A) f₁ Q = 0 := by
      have := congrArg (Polynomial.eval₂ (algebraMap R A) f₁) hPQ
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C] at this
      exact this.symm.trans hP
    exact (mul_eq_zero.mp hmul).resolve_left fun hz ↦ hk₀_ne
      (FaithfulSMul.algebraMap_injective R A (hz.trans (map_zero _).symm))
  have hrk₀ : r_coeff k₀ hk₀ = 1 := by
    have h1 : P.coeff k₀ * r_coeff k₀ hk₀ = P.coeff k₀ * 1 :=
      (hr_coeff k₀ hk₀).symm.trans (mul_one _).symm
    exact mul_left_cancel₀ hk₀_ne h1
  let κ := IsLocalRing.ResidueField R
  let Qbar : Polynomial κ := Q.map (IsLocalRing.residue R)
  have hQbar_ne : Qbar ≠ 0 := fun h0 ↦ by
    have hc : Qbar.coeff k₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hQ_coeff k₀] at hc
    simp only [hk₀, dite_true] at hc
    rw [hrk₀, map_one] at hc
    exact one_ne_zero hc
  let fbar : A ⧸ pη := Ideal.Quotient.mk pη f₁
  have hfbar_ne : fbar ≠ 0 := fun h0 ↦ hf₁p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let ψ : κ →+* A ⧸ pη := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
    ((Ideal.Quotient.mk pη).comp (algebraMap R A)) fun x hx ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hmR (Ideal.mem_map_of_mem _ hx)
  have hψ_comp : ψ.comp (IsLocalRing.residue R) =
      (Ideal.Quotient.mk pη).comp (algebraMap R A) := by
    ext x
    rfl
  have hQbar_eval : Qbar.eval₂ ψ fbar = 0 := by
    dsimp only [Qbar]
    rw [Polynomial.eval₂_map, hψ_comp, ← Polynomial.hom_eval₂, hQ0, map_zero]
  let n₀ := Qbar.natTrailingDegree
  let S : Polynomial κ := ∑ k ∈ Qbar.support, Polynomial.monomial (k - n₀) (Qbar.coeff k)
  have hS_coeff : ∀ j, S.coeff j = Qbar.coeff (j + n₀) := fun j ↦ by
    dsimp only [S]
    change (Polynomial.lcoeff κ j)
      (∑ k ∈ Qbar.support, Polynomial.monomial (k - n₀) (Qbar.coeff k)) = _
    rw [map_sum]
    by_cases hmem : j + n₀ ∈ Qbar.support
    · rw [Finset.sum_eq_single (j + n₀)]
      · simp
      · intro k hk hne
        have hle : n₀ ≤ k := by
          by_contra hlt
          exact Polynomial.mem_support_iff.mp hk
            (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hlt))
        have hkne : k - n₀ ≠ j := fun h ↦ hne (by omega)
        simp [Polynomial.coeff_monomial, hkne]
      · intro hnot; exact absurd hmem hnot
    · rw [Polynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hle : n₀ ≤ k := by
        by_contra hlt
        exact Polynomial.mem_support_iff.mp hk
          (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hlt))
      have hkne : k - n₀ ≠ j := fun h ↦ hmem (by rw [← h, Nat.sub_add_cancel hle]; exact hk)
      simp [Polynomial.coeff_monomial, hkne]
  have hSX : Polynomial.X ^ n₀ * S = Qbar := by
    ext k
    by_cases hk : k < n₀
    · rw [Polynomial.coeff_X_pow_mul']
      simp only [Nat.not_le_of_lt hk, ite_false]
      exact (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
      rw [Polynomial.coeff_X_pow_mul']
      simp only [Nat.le_add_left n₀ j, ite_true, Nat.add_sub_cancel_right]
      rw [hS_coeff, add_comm]
  have hS0 : S.coeff 0 ≠ 0 := by
    rw [hS_coeff, zero_add]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQbar_ne
  have hSeval : S.eval₂ ψ fbar = 0 := by
    have hmul : fbar ^ n₀ * S.eval₂ ψ fbar = 0 := by
      have := congrArg (Polynomial.eval₂ ψ fbar) hSX
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
      exact this.trans hQbar_eval
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n₀ hfbar_ne)
  let S₁ : Polynomial κ := ∑ k ∈ S.support.filter (0 < ·),
    Polynomial.monomial (k - 1) (S.coeff k)
  have hS_split : S = Polynomial.C (S.coeff 0) + Polynomial.X * S₁ := by
    ext k
    cases k with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
      dsimp only [S₁]
      change _ = (Polynomial.lcoeff κ m)
        (∑ k ∈ S.support.filter (0 < ·), Polynomial.monomial (k - 1) (S.coeff k))
      rw [map_sum]
      by_cases hmem : m + 1 ∈ S.support
      · have hfilt : m + 1 ∈ S.support.filter (0 < ·) :=
          Finset.mem_filter.mpr ⟨hmem, Nat.succ_pos m⟩
        rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro j hj hne
          have hjpos : 0 < j := (Finset.mem_filter.mp hj).2
          have hjne : j - 1 ≠ m := fun h ↦ hne (by omega)
          simp [Polynomial.coeff_monomial, hjne]
        · intro hnot; exact absurd hfilt hnot
      · rw [Polynomial.notMem_support_iff.mp hmem]
        refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
        have hjpos : 0 < j := (Finset.mem_filter.mp hj).2
        have hjne : j - 1 ≠ m := fun h ↦ hmem (by
          rw [← h, Nat.sub_add_cancel hjpos]
          exact (Finset.mem_filter.mp hj).1)
        simp [Polynomial.coeff_monomial, hjne]
  have h0 : ψ (S.coeff 0) + fbar * S₁.eval₂ ψ fbar = 0 := by
    have := congrArg (Polynomial.eval₂ ψ fbar) hS_split
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X] at this
    exact this.symm.trans hSeval
  have hneg : -(fbar * S₁.eval₂ ψ fbar) = ψ (S.coeff 0) :=
    (eq_neg_of_add_eq_zero_left h0).symm
  have hinv_eq : fbar * -(ψ (S.coeff 0)⁻¹ * S₁.eval₂ ψ fbar) = 1 := by
    calc fbar * -(ψ (S.coeff 0)⁻¹ * S₁.eval₂ ψ fbar)
        = ψ (S.coeff 0)⁻¹ * -(fbar * S₁.eval₂ ψ fbar) := by ring
      _ = ψ (S.coeff 0)⁻¹ * ψ (S.coeff 0) := by rw [hneg]
      _ = ψ ((S.coeff 0)⁻¹ * S.coeff 0) := (map_mul ψ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hS0, map_one]
  have hfbar_unit : IsUnit fbar :=
    ⟨⟨fbar, -(ψ (S.coeff 0)⁻¹ * S₁.eval₂ ψ fbar), hinv_eq, (mul_comm _ _).trans hinv_eq⟩, rfl⟩
  have hm_quot : (m.map (Ideal.Quotient.mk pη)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf₁m) hfbar_unit
  have h1m : (1 : A) ∈ m := by
    have : (1 : A ⧸ pη) ∈ m.map (Ideal.Quotient.mk pη) := by rw [hm_quot]; trivial
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
    obtain ⟨y, hym, hy⟩ := this
    have hy1 : y - 1 ∈ pη := Ideal.Quotient.eq.mp hy
    have : (1 : A) = y - (y - 1) := by ring
    rw [this]
    exact m.sub_mem hym (hpηm hy1)
  exact ‹m.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

private lemma isNoetherianRing_quot_of_finiteType {R A : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] {pη : Ideal A}
    (hmR : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ pη) :
    IsNoetherianRing (A ⧸ pη) := by
  let κ := IsLocalRing.ResidueField R
  let π : A →+* A ⧸ pη := Ideal.Quotient.mk pη
  let φκ : κ →+* A ⧸ pη := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
    (π.comp (algebraMap R A)) fun x hx ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hmR (Ideal.mem_map_of_mem _ hx)
  let _ : Algebra κ (A ⧸ pη) := φκ.toAlgebra
  have hftR : Algebra.FiniteType R (A ⧸ pη) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R pη) Ideal.Quotient.mk_surjective
  have _ : IsScalarTower R κ (A ⧸ pη) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  have _ : Algebra.FiniteType κ (A ⧸ pη) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R κ (A ⧸ pη)
  exact Algebra.FiniteType.isNoetherianRing κ (A ⧸ pη)

private lemma finite_fiber_of_comap {R A : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Algebra (Polynomial R) A] [IsScalarTower R (Polynomial R) A]
    {pη : Ideal A}
    (hmR : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ pη)
    (hrad : (Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)).radical = pη)
    (hdim : ∀ q : Ideal A, q.IsPrime → pη < q → q.IsMaximal)
    (hf₁_eq : algebraMap (Polynomial R) A Polynomial.X ∉ pη)
    (P : PrimeSpectrum (Polynomial R))
    (hPR : (IsLocalRing.maximalIdeal R).map Polynomial.C ≤ P.asIdeal)
    (hPX : Polynomial.X ∈ P.asIdeal) :
    (PrimeSpectrum.comap (algebraMap (Polynomial R) A) ⁻¹' {P}).Finite ∧
      ∀ q ∈ PrimeSpectrum.comap (algebraMap (Polynomial R) A) ⁻¹' {P}, q.asIdeal.IsMaximal := by
  let π : A →+* A ⧸ pη := Ideal.Quotient.mk pη
  have hnoeth : IsNoetherianRing (A ⧸ pη) := isNoetherianRing_quot_of_finiteType hmR
  let fbar : A ⧸ pη := π (algebraMap (Polynomial R) A Polynomial.X)
  have hmem : ∀ q ∈ PrimeSpectrum.comap (algebraMap (Polynomial R) A) ⁻¹' {P},
      (q.asIdeal.map π ∈ (Ideal.span {fbar}).minimalPrimes) ∧ q.asIdeal.IsMaximal := by
    intro q hq
    have hqP : q.asIdeal.comap (algebraMap (Polynomial R) A) = P.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hq
    have hm_le_q : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hCr : Polynomial.C r ∈ P.asIdeal := hPR (Ideal.mem_map_of_mem _ hr)
      rw [← hqP, Ideal.mem_comap] at hCr
      have hEq : algebraMap (Polynomial R) A (Polynomial.C r) = algebraMap R A r :=
        (IsScalarTower.algebraMap_apply R (Polynomial R) A r).symm
      rwa [Ideal.mem_comap, ← hEq]
    have hpη_le_q : pη ≤ q.asIdeal := by
      rw [← hrad]
      exact q.isPrime.radical_le_iff.mpr hm_le_q
    have hf₁_in_q : algebraMap (Polynomial R) A Polynomial.X ∈ q.asIdeal := by
      have : Polynomial.X ∈ q.asIdeal.comap (algebraMap (Polynomial R) A) := hqP ▸ hPX
      exact this
    have hq_gt : pη < q.asIdeal := lt_of_le_of_ne hpη_le_q fun heq ↦ hf₁_eq (heq ▸ hf₁_in_q)
    have hq_max : q.asIdeal.IsMaximal := hdim q.asIdeal q.isPrime hq_gt
    have hker_le : RingHom.ker π ≤ q.asIdeal := by
      simpa [π, Ideal.mk_ker] using hpη_le_q
    have hmap_max : (q.asIdeal.map π).IsMaximal := by
      have h := Ideal.map_eq_top_or_isMaximal_of_surjective π Ideal.Quotient.mk_surjective hq_max
      refine h.resolve_left fun htop ↦ ?_
      have hcom := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q.asIdeal
      rw [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker_le, htop] at hcom
      exact hq_max.ne_top (by rw [← hcom]; exact Ideal.comap_top)
    refine ⟨⟨⟨hmap_max.isPrime, ?_⟩, fun rbar ⟨hrbar_prime, hfbar_le⟩ hrq ↦ ?_⟩, hq_max⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hf₁_in_q
    · let r := rbar.comap π
      have hr_prime : r.IsPrime := Ideal.comap_isPrime π rbar
      have hpη_le_r : pη ≤ r := fun x hx ↦ by
        rw [Ideal.mem_comap, show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact rbar.zero_mem
      have hf₁_in_r : algebraMap (Polynomial R) A Polynomial.X ∈ r :=
        hfbar_le (Ideal.mem_span_singleton_self fbar)
      have hr_gt : pη < r := lt_of_le_of_ne hpη_le_r fun heq ↦ hf₁_eq (heq ▸ hf₁_in_r)
      have hr_max : r.IsMaximal := hdim r hr_prime hr_gt
      have hrmap_max : rbar.IsMaximal := by
        have := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective rbar
        rw [← this]
        have h := Ideal.map_eq_top_or_isMaximal_of_surjective π Ideal.Quotient.mk_surjective hr_max
        exact h.resolve_left fun htop ↦ hrbar_prime.ne_top (this ▸ htop)
      exact (hrmap_max.eq_of_le hmap_max.isPrime.ne_top hrq).ge
  have hfin_min : (Ideal.span {fbar}).minimalPrimes.Finite :=
    @Ideal.finite_minimalPrimes_of_isNoetherianRing (A ⧸ pη) _ hnoeth (Ideal.span {fbar})
  let g : PrimeSpectrum A → Ideal (A ⧸ pη) := fun q ↦ q.asIdeal.map π
  have hinj : Set.InjOn g (PrimeSpectrum.comap (algebraMap (Polynomial R) A) ⁻¹' {P}) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hq₁P : q₁.asIdeal.comap (algebraMap (Polynomial R) A) = P.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hq₁
    have hq₂P : q₂.asIdeal.comap (algebraMap (Polynomial R) A) = P.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hq₂
    have hm₁ : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ q₁.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hCr : Polynomial.C r ∈ P.asIdeal := hPR (Ideal.mem_map_of_mem _ hr)
      rw [← hq₁P, Ideal.mem_comap] at hCr
      have hEqR : algebraMap (Polynomial R) A (Polynomial.C r) = algebraMap R A r :=
        (IsScalarTower.algebraMap_apply R (Polynomial R) A r).symm
      rwa [Ideal.mem_comap, ← hEqR]
    have hm₂ : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ q₂.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hCr : Polynomial.C r ∈ P.asIdeal := hPR (Ideal.mem_map_of_mem _ hr)
      rw [← hq₂P, Ideal.mem_comap] at hCr
      have hEqR : algebraMap (Polynomial R) A (Polynomial.C r) = algebraMap R A r :=
        (IsScalarTower.algebraMap_apply R (Polynomial R) A r).symm
      rwa [Ideal.mem_comap, ← hEqR]
    have h1 : RingHom.ker π ≤ q₁.asIdeal := by
      rw [show RingHom.ker π = pη from Ideal.mk_ker, ← hrad]
      exact q₁.isPrime.radical_le_iff.mpr hm₁
    have h2 : RingHom.ker π ≤ q₂.asIdeal := by
      rw [show RingHom.ker π = pη from Ideal.mk_ker, ← hrad]
      exact q₂.isPrime.radical_le_iff.mpr hm₂
    ext1
    have hc1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q₁.asIdeal
    have hc2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q₂.asIdeal
    rw [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr h1] at hc1
    rw [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr h2] at hc2
    rw [← hc1, ← hc2]
    exact congrArg (Ideal.comap π) hEq
  refine ⟨Set.Finite.of_finite_image (hfin_min.subset ?_) hinj, fun q hq ↦ (hmem q hq).2⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (hmem q hq).1

private lemma isPrime_span_X {R : Type*} [CommRing R] [IsDomain R] :
    (Ideal.span ({Polynomial.X} : Set (Polynomial R))).IsPrime := by
  rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
  refine ⟨Polynomial.X_ne_zero, fun hunit ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X] at hdeg
    exact one_ne_zero hdeg
  · rcases hab with ⟨q, hq⟩
    have h0 : a.coeff 0 * b.coeff 0 = 0 := by
      have := congrArg (fun p : Polynomial R ↦ p.coeff 0) hq
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        zero_mul] at this
      exact this
    rcases mul_eq_zero.mp h0 with ha | hb
    · left; exact Polynomial.X_dvd_iff.mpr ha
    · right; exact Polynomial.X_dvd_iff.mpr hb

private lemma isUnit_of_mul_eq_of_algebra {R A : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A]
    [Algebra (Polynomial R) A] [IsScalarTower R (Polynomial R) A]
    {c : R} (hc0 : c ≠ 0) (hcm : c ∈ IsLocalRing.maximalIdeal R)
    (hcrad : IsLocalRing.maximalIdeal R = (Ideal.span {c}).radical)
    {pη : Ideal A}
    (hmR : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ pη)
    (hrad : (Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)).radical = pη)
    (hdim : ∀ q : Ideal A, q.IsPrime → pη < q → q.IsMaximal)
    (hinj : Function.Injective (algebraMap (Polynomial R) A))
    {f₂ : A} (hf₁_eq : algebraMap (Polynomial R) A Polynomial.X ∉ pη)
    (hmul : algebraMap (Polynomial R) A Polynomial.X * f₂ = algebraMap R A c) :
    IsUnit (algebraMap (Polynomial R) A Polynomial.X) := by
  by_contra hnu
  obtain ⟨m, hm, hf₁m⟩ := Ideal.exists_le_maximal
    (Ideal.span {algebraMap (Polynomial R) A Polynomial.X})
    ((Ideal.span_singleton_eq_top).not.mpr hnu)
  have hf₁_in_m : algebraMap (Polynomial R) A Polynomial.X ∈ m :=
    hf₁m (Ideal.mem_span_singleton_self _)
  have hc_in_m : algebraMap R A c ∈ m := by
    rw [← hmul]
    exact m.mul_mem_right f₂ hf₁_in_m
  have hm_le_m : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [hcrad, Ideal.mem_radical_iff] at hr
    obtain ⟨n, hn⟩ := hr
    rw [Ideal.mem_span_singleton] at hn
    obtain ⟨a, ha⟩ := hn
    have hpow : (algebraMap R A r) ^ n ∈ m := by
      rw [← map_pow, ha, map_mul]
      exact m.mul_mem_right _ hc_in_m
    exact hm.isPrime.mem_of_pow_mem n hpow
  let P : PrimeSpectrum (Polynomial R) :=
    ⟨m.comap (algebraMap (Polynomial R) A), Ideal.comap_isPrime _ m⟩
  have hPR : (IsLocalRing.maximalIdeal R).map Polynomial.C ≤ P.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have h1 : algebraMap R A r ∈ m := hm_le_m (Ideal.mem_map_of_mem _ hr)
    have h2 : algebraMap (Polynomial R) A (Polynomial.C r) = algebraMap R A r :=
      (IsScalarTower.algebraMap_apply R (Polynomial R) A r).symm
    change algebraMap (Polynomial R) A (Polynomial.C r) ∈ m
    rwa [h2]
  have hPX : Polynomial.X ∈ P.asIdeal := hf₁_in_m
  obtain ⟨hfin, hmax⟩ := finite_fiber_of_comap hmR hrad hdim hf₁_eq P hPR hPX
  let fib := PrimeSpectrum.comap (algebraMap (Polynomial R) A) ⁻¹' {P}
  let mPt : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  let mFib : fib := ⟨mPt, rfl⟩
  have hopen : IsOpen ({mFib} : Set fib) := by
    rw [← isClosed_compl_iff]
    let S : Set (PrimeSpectrum A) := fib \ {mPt}
    have hS_fin : S.Finite := hfin.sdiff
    have hS_closed : IsClosed S := by
      rw [← Set.biUnion_of_singleton S]
      exact hS_fin.isClosed_biUnion fun q hq ↦
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr (hmax q hq.1)
    have hpre : ({mFib} : Set fib)ᶜ = Subtype.val ⁻¹' S := by
      ext ⟨q, hq⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, S,
        mFib]
      exact ⟨fun h ↦ ⟨hq, fun heq ↦ h (Subtype.ext heq)⟩,
        fun h heq ↦ h.2 (congrArg Subtype.val heq)⟩
    rw [hpre]
    exact hS_closed.preimage continuous_subtype_val
  have _ : Algebra.FiniteType (Polynomial R) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (Polynomial R) A
  have _ : Algebra.QuasiFiniteAt (Polynomial R) m :=
    Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber mPt hopen
  have hzmt : Algebra.ZariskisMainProperty (Polynomial R) m :=
    Algebra.ZariskisMainProperty.of_finiteType m
  obtain ⟨r, hrp, hbij⟩ := hzmt
  let B' := integralClosure (Polynomial R) A
  have _ : FaithfulSMul (Polynomial R) A :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial R) A).mpr hinj
  have _ : FaithfulSMul (Polynomial R) B' :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial R) B').mpr fun a b hab ↦
      hinj (congrArg Subtype.val hab)
  have _ : IsDomain B' := Subalgebra.isDomain _
  have _ : IsIntegrallyClosed R :=
    (ValuationRing.integers R (FractionRing R)).isIntegrallyClosed
  let n_m : Ideal B' := m.comap B'.val.toRingHom
  have _ : n_m.IsPrime := Ideal.comap_isPrime _ m
  have _ : n_m.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun x ↦ ?_⟩
    simp only [Ideal.mem_comap, n_m, P]
    rfl
  have _ : (Ideal.span ({Polynomial.X} : Set (Polynomial R))).IsPrime := isPrime_span_X
  have hlt : Ideal.span ({Polynomial.X} : Set (Polynomial R)) < P.asIdeal := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hPX
    · have hC : Polynomial.C c ∈ P.asIdeal := hPR (Ideal.mem_map_of_mem _ hcm)
      rw [← heq, Ideal.mem_span_singleton] at hC
      obtain ⟨q, hq⟩ := hC
      have h0 : c = 0 := by
        have := congrArg (fun p : Polynomial R ↦ p.coeff 0) hq
        simpa using this
      exact hc0 h0
  obtain ⟨Q, hQlt, hQprime, hQover⟩ :=
    Ideal.exists_ideal_lt_liesOver_of_lt (p := Ideal.span {Polynomial.X}) n_m hlt
  have hrQ : r ∉ Q := fun hr ↦ hrp (hQlt.le hr)
  let M : Submonoid B' := Submonoid.powers r
  have hMQ : Disjoint (M : Set B') (Q : Set B') := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hrQ (hQprime.mem_of_pow_mem k hk)
  let isoM := IsLocalization.orderIsoOfPrime M (Localization.Away r)
  let Qloc : Ideal (Localization.Away r) := (isoM.symm ⟨Q, hQprime, hMQ⟩).1
  have hQloc_comap : Qloc.comap (algebraMap B' (Localization.Away r)) = Q := by
    have h1 := isoM.apply_symm_apply ⟨Q, hQprime, hMQ⟩
    exact congrArg (fun x : { p : Ideal B' // p.IsPrime ∧ Disjoint (M : Set B') p } ↦ x.1) h1
  let e : Localization.Away r ≃+* Localization.Away r.1 := RingEquiv.ofBijective _ hbij
  let QAloc : Ideal (Localization.Away r.1) := Qloc.comap e.symm.toRingHom
  let Q' : Ideal A := QAloc.comap (algebraMap A (Localization.Away r.1))
  have hQ'_comapB : Q'.comap B'.val.toRingHom = Q := by
    ext x
    have hcomm : e (algebraMap B' (Localization.Away r) x) =
        algebraMap A (Localization.Away r.1) (B'.val.toRingHom x) := by
      dsimp only [e, RingEquiv.ofBijective_apply, Localization.awayMap, IsLocalization.Away.map]
      have hy : Submonoid.powers r ≤
          Submonoid.comap (integralClosure (Polynomial R) A).val.toRingHom
            (Submonoid.powers r.1) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, by simp⟩
      exact IsLocalization.map_eq hy x
    simp only [Q', QAloc, Ideal.mem_comap]
    change algebraMap A (Localization.Away r.1) (B'.val.toRingHom x) ∈ QAloc ↔ x ∈ Q
    rw [← hcomm]
    change (e.symm (e (algebraMap B' (Localization.Away r) x))) ∈ Qloc ↔ x ∈ Q
    rw [RingEquiv.symm_apply_apply, ← hQloc_comap]
    rfl
  have hQ'_comapPoly : Q'.comap (algebraMap (Polynomial R) A) = Ideal.span {Polynomial.X} := by
    have heq : (algebraMap (Polynomial R) A) =
        B'.val.toRingHom.comp (algebraMap (Polynomial R) B') := rfl
    rw [heq, ← Ideal.comap_comap, hQ'_comapB]
    exact hQover.over.symm
  have hf₁Q' : algebraMap (Polynomial R) A Polynomial.X ∈ Q' := by
    rw [← Ideal.mem_comap, hQ'_comapPoly]
    exact Ideal.mem_span_singleton_self _
  have hcQ' : algebraMap R A c ∈ Q' := by
    rw [← hmul]
    exact Q'.mul_mem_right f₂ hf₁Q'
  have hCc : Polynomial.C c ∈ Ideal.span ({Polynomial.X} : Set (Polynomial R)) := by
    rw [← hQ'_comapPoly, Ideal.mem_comap]
    have h2 : algebraMap (Polynomial R) A (Polynomial.C c) = algebraMap R A c :=
      (IsScalarTower.algebraMap_apply R (Polynomial R) A c).symm
    rwa [h2]
  rw [Ideal.mem_span_singleton] at hCc
  obtain ⟨q, hq⟩ := hCc
  have h0 : c = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.coeff 0) hq
    simpa using this
  exact hc0 h0

end Helpers

/-- **Algebraic Purity on 1-Dimensional Special-Fiber Affine Charts**:
If `R` is a valuation domain whose maximal ideal `m_R` is the radical of `c R` for some
nonzero `c ∈ m_R`, `A` is a finite-type `R`-domain with `[FaithfulSMul R A]` whose special-fiber
radical `√(m_R A) = p_η` is a prime ideal such that every prime strictly above `p_η` is maximal,
then any `f₁ ∈ A \ p_η` dividing `algebraMap R A c` in `A` is a unit in `A`. -/
theorem isUnit_of_mul_eq_pseudoUniformizer {R A : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Algebra.FiniteType R A]
    {c : R} (hc0 : c ≠ 0) (hcm : c ∈ IsLocalRing.maximalIdeal R)
    (hcrad : IsLocalRing.maximalIdeal R = (Ideal.span {c}).radical)
    {pη : Ideal A} [pη.IsPrime]
    (hmR : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ pη)
    (hrad : (Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)).radical = pη)
    (hdim : ∀ q : Ideal A, q.IsPrime → pη < q → q.IsMaximal)
    {f₁ f₂ : A} (hf₁p : f₁ ∉ pη) (hmul : f₁ * f₂ = algebraMap R A c) :
    IsUnit f₁ := by
  by_contra hnu
  obtain ⟨m, hm, hf₁m⟩ := Ideal.exists_le_maximal (Ideal.span {f₁})
    ((Ideal.span_singleton_eq_top).not.mpr hnu)
  have hf₁_in_m : f₁ ∈ m := hf₁m (Ideal.mem_span_singleton_self f₁)
  have hc_in_m : algebraMap R A c ∈ m := by
    rw [← hmul]
    exact m.mul_mem_right f₂ hf₁_in_m
  have hm_le_m : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [hcrad, Ideal.mem_radical_iff] at hr
    obtain ⟨n, hn⟩ := hr
    rw [Ideal.mem_span_singleton] at hn
    obtain ⟨a, ha⟩ := hn
    have hpow : (algebraMap R A r) ^ n ∈ m := by
      rw [← map_pow, ha, map_mul]
      exact m.mul_mem_right _ hc_in_m
    exact hm.isPrime.mem_of_pow_mem n hpow
  have hpηm : pη ≤ m := by
    rw [← hrad]
    exact hm.isPrime.radical_le_iff.mpr hm_le_m
  have hinj : Function.Injective (Polynomial.eval₂RingHom (algebraMap R A) f₁) :=
    injective_eval₂_of_mem_maximal_not_mem_prime hpηm hmR hf₁_in_m hf₁p
  let _ : Algebra (Polynomial R) A :=
    (Polynomial.eval₂RingHom (algebraMap R A) f₁).toAlgebra
  have _ : IsScalarTower R (Polynomial R) A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R A r = Polynomial.eval₂RingHom (algebraMap R A) f₁ (Polynomial.C r)
      simp
  have hf₁_eq : algebraMap (Polynomial R) A Polynomial.X = f₁ := by
    change Polynomial.eval₂ (algebraMap R A) f₁ Polynomial.X = f₁
    simp
  exact hnu (hf₁_eq ▸ isUnit_of_mul_eq_of_algebra hc0 hcm hcrad hmR hrad hdim hinj
    (hf₁_eq ▸ hf₁p) (hf₁_eq.symm ▸ hmul))

end AlgebraicGeometry.CurvePurity
