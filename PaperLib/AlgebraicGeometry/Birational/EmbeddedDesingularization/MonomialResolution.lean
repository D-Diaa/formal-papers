module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Canonical Resolution of Monomial Marked Ideals in Arbitrary Dimension

This module formalizes the unconditional, arbitrary-dimension canonical resolution of principal
monomial marked ideals `(X^a, b)` on `𝔸ⁿ_K = Spec K[X_0, …, X_{n-1}]` (Bierstone–Milman 1997, §5,
Case A, Włodarczyk 2005, §3.3, Lemma 3.3.1, and Kollár 2007, Ch. 3, §§3.65–3.68) and bridges each
coordinate blowup step directly to `coordBlowupAlgEquiv` and `coordBlowupAlgebraicChart` in
`NormalCrossing.lean`.

## Main declarations

* `AlgebraicGeometry.EmbeddedDesingularization.MonomialResolution`:
  `monomialGenerator`, `monomialIdeal`, `multiMonomialIdeal`, `MonomialMarkedIdeal`, `zeroCoords`,
  `primeZeroCoords`, `ratPointPrime`, `IsMonomialResolved`, `orderAt_monomialIdeal`,
  `orderAt_monomialIdeal_ratPointPrime`, `isResolved_toMarkedIdeal_iff_isMonomialResolved`,
  `criticalSubsets`, `IsMinimalCritical`, `canonicalMonomialCenter`, `chartTransformExp`,
  `isMinimalCritical_canonicalMonomialCenter`, `sum_chartTransformExp_lt_of_isMinimalCritical`,
  `coordSubsetPerm`, `monomialIdeal_le_coordCenterIdeal_pow_iff`,
  `map_monomialIdeal_eq_pow_mul_chartTransform`, `colon_map_monomialIdeal_eq_chartTransform`,
  `boundaryChartTransformExp`, `map_boundaryChartTransformExp_coordBlowupAlgebraicChart`,
  `MonomialResolutionTree`, `canonicalResolutionTree`,
  `isCanonicalMonomialResolution_canonicalResolutionTree`,
  `allLeaves_resolved_canonicalResolutionTree`, `allLeaves_eq_zero_canonicalResolutionTree_one`,
  `depth_canonicalResolutionTree_le`, `depth_canonicalResolutionTree_dimOne_one`,
  `chartTransform_nonMinimal_two_two_stationary`.
-/

@[expose] public section
universe u
open CategoryTheory TauCeti.Localization TauCeti.SmoothPair

namespace AlgebraicGeometry.EmbeddedDesingularization.MonomialResolution

/-! ### 1. Monomial Marked Ideals and Exact Local Vanishing Order on `𝔸ⁿ_K` -/
section MonomialOrder
variable (K : Type u) [Field K] {n : ℕ}
/-- The monomial generator `X^a = ∏ i : Fin n, X_i^{a_i}` in `MvPolynomial (Fin n) K`. -/
noncomputable def monomialGenerator (a : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, MvPolynomial.X i ^ a i
/-- At exponent `0`, `monomialGenerator K 0 = 1`. -/
@[simp] theorem monomialGenerator_zero : monomialGenerator K (0 : Fin n → ℕ) = 1 := by
  simp [monomialGenerator]
/-- Every monomial generator `X^a` over a field `K` is nonzero. -/
theorem monomialGenerator_ne_zero (a : Fin n → ℕ) : monomialGenerator K a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a i) (MvPolynomial.X_ne_zero i)
/-- Principal monomial ideal `(∏ i : Fin n, X_i^{a_i})` in `MvPolynomial (Fin n) K`. -/
noncomputable def monomialIdeal (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {monomialGenerator K a}
/-- At exponent `0`, `monomialIdeal K 0 = ⊤`. -/
@[simp] theorem monomialIdeal_zero : monomialIdeal K (0 : Fin n → ℕ) = ⊤ := by
  rw [monomialIdeal, monomialGenerator_zero, Ideal.span_singleton_one]
/-- Multi-generator monomial ideal `(X^a : a ∈ A)` in `MvPolynomial (Fin n) K`. -/
noncomputable def multiMonomialIdeal (A : Finset (Fin n → ℕ)) : Ideal (MvPolynomial (Fin n) K) :=
  ⨆ a ∈ A, monomialIdeal K a
/-- Over the empty exponent family, `multiMonomialIdeal K ∅ = ⊥`. -/
@[simp] theorem multiMonomialIdeal_empty :
    multiMonomialIdeal K (∅ : Finset (Fin n → ℕ)) = ⊥ := by simp [multiMonomialIdeal]
/-- Over `{a}`, `multiMonomialIdeal K {a} = monomialIdeal K a`. -/
@[simp] theorem multiMonomialIdeal_singleton (a : Fin n → ℕ) :
    multiMonomialIdeal K ({a} : Finset (Fin n → ℕ)) = monomialIdeal K a := by
  simp [multiMonomialIdeal]
/-- Principal monomial marked ideal `(a, b)` (`b > 0`) in ambient dimension `n`. -/
@[ext] structure MonomialMarkedIdeal (n : ℕ) where
  /-- Coordinate exponent vector `a : Fin n → ℕ`. -/
  exp : Fin n → ℕ
  /-- Marking multiplicity threshold `b : ℕ`. -/
  mult : ℕ
  /-- Positivity of the marking multiplicity `0 < b`. -/
  mult_pos : 0 < mult
/-- Underlying polynomial ideal `monomialIdeal K M.exp` of `M : MonomialMarkedIdeal n`. -/
noncomputable def MonomialMarkedIdeal.ideal (M : MonomialMarkedIdeal n) :
    Ideal (MvPolynomial (Fin n) K) := monomialIdeal K M.exp
/-- Simp unfolding of `MonomialMarkedIdeal.ideal`. -/
@[simp] theorem MonomialMarkedIdeal.ideal_def (M : MonomialMarkedIdeal n) :
    M.ideal K = monomialIdeal K M.exp := rfl
/-- Associated scheme-theoretic `MarkedIdeal` on `𝔸ⁿ_K = Spec (.of (MvPolynomial (Fin n) K))`. -/
noncomputable def MonomialMarkedIdeal.toMarkedIdeal (M : MonomialMarkedIdeal n) :
    MarkedIdeal (Spec (.of (MvPolynomial (Fin n) K))) :=
  ⟨Scheme.IdealSheafData.ofIdealTop
    ((M.ideal K).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv.hom), M.mult⟩
/-- Multiplicity projection of `MonomialMarkedIdeal.toMarkedIdeal`. -/
@[simp] theorem MonomialMarkedIdeal.toMarkedIdeal_mult (M : MonomialMarkedIdeal n) :
    (M.toMarkedIdeal K).mult = M.mult := rfl
/-- Underlying ideal sheaf projection of `MonomialMarkedIdeal.toMarkedIdeal`. -/
@[simp] theorem MonomialMarkedIdeal.toMarkedIdeal_ideal (M : MonomialMarkedIdeal n) :
    (M.toMarkedIdeal K).ideal = Scheme.IdealSheafData.ofIdealTop
      ((monomialIdeal K M.exp).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv.hom) := rfl

variable {K}
/-- Zero-coordinate subset `Z(p) = {i : Fin n | p i = 0}` of `p : Fin n → K`. -/
def zeroCoords [DecidableEq K] (p : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ p i = 0
/-- Membership in `zeroCoords p` holds iff `p i = 0`. -/
@[simp] theorem mem_zeroCoords_iff [DecidableEq K] {p : Fin n → K} {i : Fin n} :
    i ∈ zeroCoords p ↔ p i = 0 := by simp [zeroCoords]
/-- At `0 : Fin n → K`, `zeroCoords 0 = Finset.univ`. -/
@[simp] theorem zeroCoords_zero [DecidableEq K] : zeroCoords (0 : Fin n → K) = Finset.univ := by
  ext i
  simp
/-- Vanishing-variable subset `Z(q) = {i : Fin n | X_i ∈ q}` of `q : PrimeSpectrum K[X]`. -/
noncomputable def primeZeroCoords (q : PrimeSpectrum (MvPolynomial (Fin n) K)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ MvPolynomial.X i ∈ q.asIdeal) (Classical.decPred _) Finset.univ
/-- Membership in `primeZeroCoords q` holds iff `X i ∈ q.asIdeal`. -/
@[simp] theorem mem_primeZeroCoords_iff {q : PrimeSpectrum (MvPolynomial (Fin n) K)} {i : Fin n} :
    i ∈ primeZeroCoords q ↔ MvPolynomial.X i ∈ q.asIdeal :=
  (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))
/-- Closed point `𝔪_p = ker(aeval p)` in `PrimeSpectrum (MvPolynomial (Fin n) K)`. -/
noncomputable def ratPointPrime (p : Fin n → K) : PrimeSpectrum (MvPolynomial (Fin n) K) :=
  ⟨RingHom.ker (MvPolynomial.aeval p).toRingHom, RingHom.ker_isPrime _⟩
/-- Membership in `(ratPointPrime p).asIdeal` holds iff `aeval p f = 0`. -/
@[simp] theorem mem_asIdeal_ratPointPrime_iff {p : Fin n → K} {f : MvPolynomial (Fin n) K} :
    f ∈ (ratPointPrime p).asIdeal ↔ MvPolynomial.aeval p f = 0 := Iff.rfl
/-- Coordinate variable membership in `ratPointPrime p` matches `zeroCoords p`. -/
@[simp] theorem primeZeroCoords_ratPointPrime [DecidableEq K] (p : Fin n → K) :
    primeZeroCoords (ratPointPrime p) = zeroCoords p := by
  ext i
  simp [mem_primeZeroCoords_iff, mem_asIdeal_ratPointPrime_iff]
/-- Combinatorial resolution predicate `∑ i : Fin n, a i < b`. -/
def IsMonomialResolved (a : Fin n → ℕ) (b : ℕ) : Prop := ∑ i : Fin n, a i < b
/-- `IsMonomialResolved a b` holds iff `∑ i : Fin n, a i < b`. -/
@[simp] theorem isMonomialResolved_iff {a : Fin n → ℕ} {b : ℕ} :
    IsMonomialResolved a b ↔ ∑ i : Fin n, a i < b := Iff.rfl
/-- Computable decidability instance for `IsMonomialResolved`. -/
instance instDecidableIsMonomialResolved (a : Fin n → ℕ) (b : ℕ) :
    Decidable (IsMonomialResolved a b) := Nat.decLt (∑ i : Fin n, a i) b
private lemma prod_mem_ideal_pow {R : Type*} [CommRing R] (I : Ideal R) {ι : Type*} (s : Finset ι)
    (f : ι → R) (e : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ I ^ e i) : ∏ i ∈ s, f i ∈ I ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, pow_add]
    exact Ideal.mul_mem_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma sum_primeZeroCoords_le_orderAt (a : Fin n → ℕ)
    (q : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    ((∑ i ∈ primeZeroCoords q, a i : ℕ) : ℕ∞) ≤ (monomialIdeal K a).orderAt q := by
  classical
  rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  refine Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  rw [monomialGenerator, ← Finset.prod_sdiff (Finset.subset_univ (primeZeroCoords q)), mul_comm]
  exact Ideal.mul_mem_right _ _ (prod_mem_ideal_pow q.asIdeal (primeZeroCoords q)
    (fun i ↦ MvPolynomial.X i ^ a i) a fun i hi ↦
      Ideal.pow_mem_pow (mem_primeZeroCoords_iff.mp hi) (a i))
private lemma exists_notMem_mul_mem_pow_of_le_orderAt (a : Fin n → ℕ)
    (q : PrimeSpectrum (MvPolynomial (Fin n) K)) {m : ℕ}
    (hm : (m : ℕ∞) ≤ (monomialIdeal K a).orderAt q) :
    ∃ s ∉ q.asIdeal, s * monomialGenerator K a ∈ q.asIdeal ^ m := by
  rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    at hm
  have hmem := hm (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  obtain ⟨⟨⟨y, hy_mem⟩, ⟨z, hz_mem⟩⟩, hyeq⟩ := (IsLocalization.mem_map_algebraMap_iff
    q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)).mp hmem
  rw [← map_mul] at hyeq
  obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := q.asIdeal.primeCompl) hyeq
  refine ⟨t.1 * z, q.asIdeal.primeCompl.mul_mem t.2 hz_mem, ?_⟩
  have hmul : t.1 * (monomialGenerator K a * z) = t.1 * y := ht
  exact (show (t.1 * z) * monomialGenerator K a = t.1 * y by linear_combination hmul) ▸
    Ideal.mul_mem_left _ t.1 hy_mem
private lemma coeff_eq_zero_of_mem_ker_constantCoeff_pow {k : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f ∈ (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) K →+* K)) ^ k) :
    ∀ {m : Fin n →₀ ℕ}, (∑ i : Fin n, m i) < k → f.coeff m = 0 := by
  induction k generalizing f with
  | zero =>
    intro _ hm
    omega
  | succ k ih =>
    rw [pow_succ] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      intro m' hm'
      classical
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : (∑ i : Fin n, x.1 i) + (∑ i : Fin n, x.2 i) = ∑ i : Fin n, m' i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, show v.coeff 0 = 0 from hv, mul_zero]
      · have hpos : 0 < ∑ i : Fin n, x.2 i := by
          by_contra h0
          apply hx2
          ext i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans (not_lt.mp h0))
        rw [ih hu (by omega), zero_mul]
    | add g₁ g₂ _ _ hg₁ hg₂ =>
      intro m' hm'
      simp [hg₁ hm', hg₂ hm']
private lemma prod_X_pow_eq_monomial (s : Finset (Fin n)) (a : Fin n → ℕ) :
    (∏ i ∈ s, (MvPolynomial.X i ^ a i : MvPolynomial (Fin n) K)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (a i)) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
private lemma sum_finsupp_single_subset (s : Finset (Fin n)) (a : Fin n → ℕ) :
    (∑ x : Fin n, (∑ i ∈ s, Finsupp.single i (a i)) x) = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ← ih, Finset.sum_add_distrib]
/-- **Exact rational vanishing order**: `ord_{𝔪_p}(X^a) = ∑ i ∈ zeroCoords p, a i`. -/
theorem orderAt_monomialIdeal_ratPointPrime [DecidableEq K] (a : Fin n → ℕ) (p : Fin n → K) :
    (monomialIdeal K a).orderAt (ratPointPrime p) = ((∑ i ∈ zeroCoords p, a i : ℕ) : ℕ∞) := by
  set P := (ratPointPrime p).asIdeal
  set d := ∑ i ∈ zeroCoords p, a i
  have hge : (d : ℕ∞) ≤ (monomialIdeal K a).orderAt (ratPointPrime p) := by
    simpa only [primeZeroCoords_ratPointPrime, d] using
      sum_primeZeroCoords_le_orderAt a (ratPointPrime p)
  refine le_antisymm ?_ hge
  by_contra hnot_le
  obtain ⟨s, hs_notMem, hs_mem⟩ := exists_notMem_mul_mem_pow_of_le_orderAt a (ratPointPrime p)
    (ENat.natCast_add_one_le_iff.mpr (not_le.mp hnot_le))
  let τ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (p i)
  have hhom : MvPolynomial.constantCoeff.comp τ.toRingHom = (MvPolynomial.aeval p).toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp [τ]) (fun i ↦ by simp [τ])
  have hconst_τ (g : MvPolynomial (Fin n) K) :
      MvPolynomial.constantCoeff (τ g) = MvPolynomial.aeval p g := RingHom.congr_fun hhom g
  set I0 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) K →+* K)
  have hP_le : P ≤ I0.comap τ.toRingHom := fun g hg ↦ (hconst_τ g).trans hg
  have hτ_mem : τ (s * monomialGenerator K a) ∈ I0 ^ (d + 1) := by
    have h1 := Ideal.map_mono (Ideal.pow_right_mono hP_le (d + 1))
      (Ideal.mem_map_of_mem τ.toRingHom hs_mem)
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono Ideal.map_comap_le (d + 1) h1
  let m₀ : Fin n →₀ ℕ := ∑ i ∈ zeroCoords p, Finsupp.single i (a i)
  have hm₀_sum : (∑ i : Fin n, m₀ i) = d := sum_finsupp_single_subset (zeroCoords p) a
  have hcoeff_zero := coeff_eq_zero_of_mem_ker_constantCoeff_pow hτ_mem (m := m₀) (by omega)
  let Q := τ s * ∏ i ∈ (zeroCoords p)ᶜ, (MvPolynomial.X i + MvPolynomial.C (p i)) ^ a i
  have hτ_eq : τ (s * monomialGenerator K a) = MvPolynomial.monomial m₀ 1 * Q := by
    rw [map_mul, monomialGenerator,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ p i = 0), map_mul, map_prod,
      map_prod]
    have hZ : (∏ x ∈ Finset.univ.filter (fun i ↦ p i = 0), τ (MvPolynomial.X x ^ a x)) =
        MvPolynomial.monomial m₀ 1 := by
      rw [← show zeroCoords p = Finset.univ.filter (fun i ↦ p i = 0) from rfl,
        ← prod_X_pow_eq_monomial]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [map_pow, show τ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (p i) from
        MvPolynomial.aeval_X _ i, mem_zeroCoords_iff.mp hi, map_zero, add_zero]
    have hZc : (∏ x ∈ Finset.univ.filter (fun i ↦ ¬ p i = 0), τ (MvPolynomial.X x ^ a x)) =
        ∏ i ∈ (zeroCoords p)ᶜ, (MvPolynomial.X i + MvPolynomial.C (p i)) ^ a i := by
      rw [show Finset.univ.filter (fun i ↦ ¬ p i = 0) = (zeroCoords p)ᶜ by
        ext i
        simp [zeroCoords]]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [map_pow, show τ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (p i) from
          MvPolynomial.aeval_X _ i]
    rw [hZ, hZc]
    ring
  have hcoeff_Q : (MvPolynomial.monomial m₀ 1 * Q).coeff m₀ = MvPolynomial.constantCoeff Q := by
    classical
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m₀, 0)]
    · simp [MvPolynomial.constantCoeff_eq]
    · intro x hx hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hm
      · have hx2 : x.2 = 0 := by simpa [← hm] using Finset.mem_antidiagonal.mp hx
        exact absurd (Prod.ext hm.symm hx2) hne
      · exact zero_mul _
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero m₀)) hnot
  have hQ_ne : MvPolynomial.constantCoeff Q ≠ 0 := by
    rw [show Q = _ from rfl, map_mul, map_prod, hconst_τ]
    refine mul_ne_zero hs_notMem (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    rw [map_pow, map_add, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_C, zero_add]
    exact pow_ne_zero (a i) (by simpa [mem_zeroCoords_iff] using Finset.mem_compl.mp hi)
  exact hQ_ne (hcoeff_Q ▸ hτ_eq ▸ hcoeff_zero)
/-- **Exact scheme-theoretic prime order**: `ord_q(X^a) = ∑ i ∈ primeZeroCoords q, a i`. -/
theorem orderAt_monomialIdeal (a : Fin n → ℕ) (q : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    (monomialIdeal K a).orderAt q = ((∑ i ∈ primeZeroCoords q, a i : ℕ) : ℕ∞) := by
  classical
  set dq := ∑ i ∈ primeZeroCoords q, a i
  refine le_antisymm ?_ (sum_primeZeroCoords_le_orderAt a q)
  by_contra hnot_le
  obtain ⟨s, hs_notMem, hs_mem⟩ := exists_notMem_mul_mem_pow_of_le_orderAt a q
    (ENat.natCast_add_one_le_iff.mpr (not_le.mp hnot_le))
  let Qring := MvPolynomial (Fin n) K ⧸ q.asIdeal
  let κ := FractionRing Qring
  let ι : MvPolynomial (Fin n) K →+* κ := (algebraMap Qring κ).comp (Ideal.Quotient.mk q.asIdeal)
  have hker_ι (g : MvPolynomial (Fin n) K) : ι g = 0 ↔ g ∈ q.asIdeal := by
    change algebraMap Qring κ (Ideal.Quotient.mk q.asIdeal g) = 0 ↔ g ∈ q.asIdeal
    rw [map_eq_zero_iff (algebraMap Qring κ) (IsFractionRing.injective Qring κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let pq : Fin n → κ := fun i ↦ ι (MvPolynomial.X i)
  let Ψ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) κ :=
    MvPolynomial.map (ι.comp MvPolynomial.C)
  have haeval_Ψ : (MvPolynomial.aeval pq).toRingHom.comp Ψ = ι :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp [Ψ]) (fun i ↦ by simp [Ψ, pq])
  have hq_le : q.asIdeal ≤ (ratPointPrime pq).asIdeal.comap Ψ := fun g hg ↦
    (RingHom.congr_fun haeval_Ψ g).trans ((hker_ι g).mpr hg)
  have hΨ_gen : Ψ (monomialGenerator K a) = monomialGenerator κ a := by simp [Ψ, monomialGenerator]
  have hΨ_mem : Ψ s * monomialGenerator κ a ∈ (ratPointPrime pq).asIdeal ^ (dq + 1) := by
    have h1 := Ideal.map_mono (Ideal.pow_right_mono hq_le (dq + 1)) (Ideal.mem_map_of_mem Ψ hs_mem)
    rw [Ideal.map_pow, map_mul, hΨ_gen] at h1
    exact Ideal.pow_right_mono Ideal.map_comap_le (dq + 1) h1
  have hΨs_notMem : Ψ s ∉ (ratPointPrime pq).asIdeal := by
    rw [mem_asIdeal_ratPointPrime_iff,
      show MvPolynomial.aeval pq (Ψ s) = ι s from RingHom.congr_fun haeval_Ψ s, hker_ι]
    exact hs_notMem
  have hloc_κ : ((dq + 1 : ℕ) : ℕ∞) ≤ (monomialIdeal κ a).orderAt (ratPointPrime pq) := by
    rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      monomialIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    obtain ⟨u, hu_eq⟩ := IsLocalization.map_units
      (Localization.AtPrime (ratPointPrime pq).asIdeal)
      (⟨Ψ s, hΨs_notMem⟩ : (ratPointPrime pq).asIdeal.primeCompl)
    have hprod := Ideal.mem_map_of_mem
      (algebraMap (MvPolynomial (Fin n) κ) (Localization.AtPrime (ratPointPrime pq).asIdeal)) hΨ_mem
    rw [map_mul, ← hu_eq] at hprod
    simpa using Ideal.mul_mem_left _ (↑u⁻¹) hprod
  have hzero_eq : zeroCoords pq = primeZeroCoords q := by
    ext i
    simp [mem_zeroCoords_iff, pq, hker_ι, mem_primeZeroCoords_iff]
  rw [orderAt_monomialIdeal_ratPointPrime a pq, hzero_eq, Nat.cast_le] at hloc_κ
  omega

/-- At the origin `0 : Fin n → K`, `(monomialIdeal K a).orderAt (ratPointPrime 0) = ∑ i, a i`. -/
@[simp] theorem orderAt_monomialIdeal_origin (a : Fin n → ℕ) :
    (monomialIdeal K a).orderAt (ratPointPrime (0 : Fin n → K)) =
      ((∑ i : Fin n, a i : ℕ) : ℕ∞) := by
  classical
  rw [orderAt_monomialIdeal_ratPointPrime, zeroCoords_zero]
/-- Rational order-`≥ b` locus membership criterion: `b ≤ ord_{𝔪_p}(X^a) ↔ b ≤ ∑_{i ∈ Z(p)} a_i`. -/
theorem le_orderAt_monomialIdeal_ratPointPrime_iff [DecidableEq K] (a : Fin n → ℕ) (b : ℕ)
    (p : Fin n → K) :
    (b : ℕ∞) ≤ (monomialIdeal K a).orderAt (ratPointPrime p) ↔ b ≤ ∑ i ∈ zeroCoords p, a i := by
  rw [orderAt_monomialIdeal_ratPointPrime, Nat.cast_le]
/-- Exact vanishing order of a multi-generator monomial ideal at any scheme point `q`. -/
theorem orderAt_multiMonomialIdeal (A : Finset (Fin n → ℕ))
    (q : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    (multiMonomialIdeal K A).orderAt q =
      ⨅ a ∈ A, ((∑ i ∈ primeZeroCoords q, a i : ℕ) : ℕ∞) := by
  rw [multiMonomialIdeal, Ideal.orderAt_def, Ideal.map_iSup, Ideal.localOrder_iSup]
  refine iInf_congr fun a ↦ ?_
  rw [Ideal.map_iSup, Ideal.localOrder_iSup]
  exact iInf_congr fun _ ↦ (Ideal.orderAt_def _ q).symm.trans (orderAt_monomialIdeal a q)
/-- Rational order-`≥ b` locus of `monomialIdeal K a` is empty iff `IsMonomialResolved a b`. -/
theorem ratSingularLocus_eq_empty_iff_isMonomialResolved (a : Fin n → ℕ) (b : ℕ) :
    {p : Fin n → K | (b : ℕ∞) ≤ (monomialIdeal K a).orderAt (ratPointPrime p)} = ∅ ↔
      IsMonomialResolved a b := by
  classical
  rw [Set.eq_empty_iff_forall_notMem, isMonomialResolved_iff]
  refine ⟨fun h ↦ ?_, fun hlt p hp ↦ ?_⟩
  · have h0 : ¬ (b : ℕ∞) ≤ (monomialIdeal K a).orderAt (ratPointPrime (0 : Fin n → K)) := h 0
    rwa [orderAt_monomialIdeal_origin, Nat.cast_le, not_le] at h0
  · have hp' := (le_orderAt_monomialIdeal_ratPointPrime_iff a b p).mp hp
    have hsub : ∑ i ∈ zeroCoords p, a i ≤ ∑ i : Fin n, a i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
/-- **Scheme-theoretic resolution equivalence**: `(M.toMarkedIdeal K).IsResolved` on `𝔸ⁿ_K` holds
if and only if `IsMonomialResolved M.exp M.mult` (`∑ i, M.exp i < M.mult`). -/
theorem isResolved_toMarkedIdeal_iff_isMonomialResolved (M : MonomialMarkedIdeal n) :
    (M.toMarkedIdeal K).IsResolved ↔ IsMonomialResolved M.exp M.mult := by
  rw [MarkedIdeal.isResolved_iff_forall_lt, isMonomialResolved_iff]
  refine ⟨fun h ↦ ?_, fun hlt x ↦ ?_⟩
  · have h0 := h (ratPointPrime (0 : Fin n → K) : Spec (.of (MvPolynomial (Fin n) K)))
    rwa [MonomialMarkedIdeal.toMarkedIdeal_ideal, MonomialMarkedIdeal.toMarkedIdeal_mult,
      Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv
        (R := .of (MvPolynomial (Fin n) K)) (monomialIdeal K M.exp)
        (ratPointPrime (0 : Fin n → K)),
      orderAt_monomialIdeal_origin, Nat.cast_lt] at h0
  · let q : PrimeSpectrum (MvPolynomial (Fin n) K) := x
    change (M.toMarkedIdeal K).ideal.orderAt (q : Spec (.of (MvPolynomial (Fin n) K))) <
      (M.toMarkedIdeal K).mult
    rw [MonomialMarkedIdeal.toMarkedIdeal_ideal, MonomialMarkedIdeal.toMarkedIdeal_mult,
      Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv
        (R := .of (MvPolynomial (Fin n) K)) (monomialIdeal K M.exp) q,
      orderAt_monomialIdeal, Nat.cast_lt]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_lt hlt
/-- Over any field `K`, `monomialIdeal K a = ⊤` iff `a = 0`. -/
@[simp] theorem monomialIdeal_eq_top_iff (a : Fin n → ℕ) : monomialIdeal K a = ⊤ ↔ a = 0 := by
  refine ⟨fun htop ↦ ?_, fun ha ↦ ha ▸ monomialIdeal_zero K⟩
  have hord : (monomialIdeal K a).orderAt (ratPointPrime (0 : Fin n → K)) = 0 := by
    rw [htop, Ideal.orderAt_top]
  rw [orderAt_monomialIdeal_origin, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hord
  exact funext fun i ↦ hord i (Finset.mem_univ i)
end MonomialOrder

/-! ### 2. Canonical Monomial Center Selection and Strict Exponent-Sum Descent -/
section CanonicalCenter
variable {n : ℕ}
/-- Family `𝒞(a, b)` of `b`-critical coordinate subsets `{J ⊆ Fin n | b ≤ ∑ i ∈ J, a i}`. -/
def criticalSubsets (a : Fin n → ℕ) (b : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun J ↦ b ≤ ∑ i ∈ J, a i
/-- Membership in `criticalSubsets a b` holds iff `b ≤ ∑ i ∈ J, a i`. -/
@[simp] theorem mem_criticalSubsets_iff {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)} :
    J ∈ criticalSubsets a b ↔ b ≤ ∑ i ∈ J, a i := by simp [criticalSubsets]
/-- `criticalSubsets a b` is nonempty iff `¬ IsMonomialResolved a b`. -/
theorem criticalSubsets_nonempty_iff {a : Fin n → ℕ} {b : ℕ} :
    (criticalSubsets a b).Nonempty ↔ ¬ IsMonomialResolved a b := by
  rw [isMonomialResolved_iff, not_lt]
  exact ⟨fun ⟨J, hJ⟩ ↦ (mem_criticalSubsets_iff.mp hJ).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _),
    fun hb ↦ ⟨Finset.univ, mem_criticalSubsets_iff.mpr hb⟩⟩
/-- Inclusion-minimal `b`-critical coordinate subset predicate. -/
def IsMinimalCritical (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n)) : Prop :=
  b ≤ ∑ i ∈ J, a i ∧ ∀ i ∈ J, ∑ k ∈ J.erase i, a k < b
/-- Simp characterization of `IsMinimalCritical`. -/
@[simp] theorem isMinimalCritical_iff {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)} :
    IsMinimalCritical a b J ↔ b ≤ ∑ i ∈ J, a i ∧ ∀ i ∈ J, ∑ k ∈ J.erase i, a k < b := Iff.rfl
/-- Computable decidability instance for `IsMinimalCritical`. -/
instance instDecidableIsMinimalCritical (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n)) :
    Decidable (IsMinimalCritical a b J) :=
  inferInstanceAs (Decidable (b ≤ ∑ i ∈ J, a i ∧ ∀ i ∈ J, ∑ k ∈ J.erase i, a k < b))
/-- Equivalence between single-element erasure minimality and proper-subset minimality. -/
theorem isMinimalCritical_iff_ssubset {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)} :
    IsMinimalCritical a b J ↔ b ≤ ∑ i ∈ J, a i ∧ ∀ S ⊂ J, ∑ k ∈ S, a k < b := by
  rw [isMinimalCritical_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h S hSJ ↦ ?_, fun h i hi ↦ h (J.erase i) (Finset.erase_ssubset hi)⟩
  obtain ⟨i, hiJ, hiS⟩ := Finset.exists_of_ssubset hSJ
  have hsub : S ⊆ J.erase i := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxi ↦ hiS (hxi ▸ hx), hSJ.1 hx⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans_lt (h i hiJ)
/-- Irreducible-component decomposition of `Sing(X^a, b)`: `b ≤ ord_q(X^a)` iff `q` contains all
variables in some inclusion-minimal `b`-critical coordinate subset `J`. -/
theorem le_orderAt_monomialIdeal_iff_exists_minimalCritical {K : Type u} [Field K]
    (a : Fin n → ℕ) (b : ℕ) (q : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    (b : ℕ∞) ≤ (monomialIdeal K a).orderAt q ↔
      ∃ J : Finset (Fin n), IsMinimalCritical a b J ∧ ∀ i ∈ J, MvPolynomial.X i ∈ q.asIdeal := by
  rw [orderAt_monomialIdeal, Nat.cast_le]
  refine ⟨fun h ↦ ?_, fun ⟨J, hJ, hJq⟩ ↦ ?_⟩
  · let F := (primeZeroCoords q).powerset.filter fun S ↦ b ≤ ∑ i ∈ S, a i
    obtain ⟨J, hJF, hmin⟩ := F.exists_min_image Finset.card
      ⟨primeZeroCoords q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), h⟩⟩
    obtain ⟨hJsub, hJsum⟩ := Finset.mem_filter.mp hJF
    rw [Finset.mem_powerset] at hJsub
    refine ⟨J, ⟨hJsum, fun i hi ↦ ?_⟩, fun i hi ↦ mem_primeZeroCoords_iff.mp (hJsub hi)⟩
    by_contra hnot
    have hcard := hmin (J.erase i) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i J).trans hJsub), not_lt.mp hnot⟩)
    exact absurd (hcard.trans_lt (Finset.card_erase_lt_of_mem hi)) (lt_irrefl _)
  · have hsub : J ⊆ primeZeroCoords q := fun i hi ↦ mem_primeZeroCoords_iff.mpr (hJq i hi)
    exact hJ.1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
/-- Binary bitmask `∑ i ∈ S, 2 ^ (i : ℕ)` of a coordinate subset `S : Finset (Fin n)`. -/
def bitmask (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)
private lemma lt_of_mem_of_ne {m : ℕ} {A : Finset ℕ} (hA : ∀ k ∈ A, k < m + 1) {k : ℕ}
    (hk : k ∈ A) (hne : k ≠ m) : k < m := by
  have := hA k hk
  omega
private lemma sum_two_pow_lt {m : ℕ} (A : Finset ℕ) (hA : ∀ k ∈ A, k < m) :
    ∑ k ∈ A, 2 ^ k < 2 ^ m := by
  induction m generalizing A with
  | zero =>
    rw [Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ Nat.not_lt_zero k (hA k hk)]
    simp
  | succ m ih =>
    have htwo : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hm : m ∈ A
    · have h1 := ih (A.erase m) fun k hk ↦
        lt_of_mem_of_ne hA (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
      have hsplit := Finset.add_sum_erase A (fun k ↦ 2 ^ k) hm
      omega
    · have h1 := ih A fun k hk ↦ lt_of_mem_of_ne hA hk fun h ↦ hm (h ▸ hk)
      omega
private lemma finset_nat_eq_of_sum_two_pow_eq {m : ℕ} {A B : Finset ℕ}
    (hA : ∀ k ∈ A, k < m) (hB : ∀ k ∈ B, k < m)
    (heq : ∑ k ∈ A, 2 ^ k = ∑ k ∈ B, 2 ^ k) : A = B := by
  induction m generalizing A B with
  | zero =>
    rw [Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ Nat.not_lt_zero k (hA k hk),
      Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ Nat.not_lt_zero k (hB k hk)]
  | succ m ih =>
    by_cases hmA : m ∈ A
    · have hAs := Finset.add_sum_erase A (fun k ↦ 2 ^ k) hmA
      by_cases hmB : m ∈ B
      · have hBs := Finset.add_sum_erase B (fun k ↦ 2 ^ k) hmB
        rw [← Finset.insert_erase hmA, ← Finset.insert_erase hmB,
          ih (fun k hk ↦ lt_of_mem_of_ne hA (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1)
            (fun k hk ↦ lt_of_mem_of_ne hB (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1)
            (by omega)]
      · have hB_lt := sum_two_pow_lt B fun k hk ↦ lt_of_mem_of_ne hB hk fun h ↦ hmB (h ▸ hk)
        omega
    · by_cases hmB : m ∈ B
      · have hA_lt := sum_two_pow_lt A fun k hk ↦ lt_of_mem_of_ne hA hk fun h ↦ hmA (h ▸ hk)
        have hBs := Finset.add_sum_erase B (fun k ↦ 2 ^ k) hmB
        omega
      · exact ih (fun k hk ↦ lt_of_mem_of_ne hA hk fun h ↦ hmA (h ▸ hk))
          (fun k hk ↦ lt_of_mem_of_ne hB hk fun h ↦ hmB (h ▸ hk)) heq
/-- Every bitmask on `Fin n` is strictly less than `2 ^ n`. -/
theorem bitmask_lt_two_pow (S : Finset (Fin n)) : bitmask S < 2 ^ n := by
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [show bitmask S = ∑ k ∈ S.map emb, 2 ^ k from (Finset.sum_map S emb (fun k ↦ 2 ^ k)).symm]
  refine sum_two_pow_lt (S.map emb) fun k hk ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
  exact i.2
/-- Injectivity of `bitmask` on `Finset (Fin n)`. -/
theorem bitmask_injective : Function.Injective (bitmask (n := n)) := by
  intro S T hST
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hS : bitmask S = ∑ k ∈ S.map emb, 2 ^ k := (Finset.sum_map S emb _).symm
  have hT : bitmask T = ∑ k ∈ T.map emb, 2 ^ k := (Finset.sum_map T emb _).symm
  have hlt (U : Finset (Fin n)) : ∀ k ∈ U.map emb, k < n := fun k hk ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact i.2
  exact Finset.map_inj.mp
    (finset_nat_eq_of_sum_two_pow_eq (hlt S) (hlt T) (hS.symm.trans (hST.trans hT)))
/-- Lexicographic total-order score `(min card, max sum, min bitmask)` on `Finset (Fin n)`. -/
def centerScore (a : Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  (S.card * (1 + ∑ i : Fin n, a i) + ((∑ i : Fin n, a i) - ∑ i ∈ S, a i)) * 2 ^ n + bitmask S
/-- `centerScore a` is strictly injective on `Finset (Fin n)`. -/
theorem centerScore_injective (a : Fin n → ℕ) : Function.Injective (centerScore a) := by
  intro S T hST
  have hmod (U : Finset (Fin n)) : centerScore a U % 2 ^ n = bitmask U := by
    rw [centerScore, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (bitmask_lt_two_pow U)]
  exact bitmask_injective ((hmod S).symm.trans ((congrArg (· % 2 ^ n) hST).trans (hmod T)))
/-- Canonical monomial blowup center `J_can(a, b) : Finset (Fin n)`. -/
def canonicalMonomialCenter (a : Fin n → ℕ) (b : ℕ) : Finset (Fin n) :=
  ((criticalSubsets a b).filter fun S ↦
    ∀ T ∈ criticalSubsets a b, centerScore a S ≤ centerScore a T).sup id
/-- When `IsMonomialResolved a b` holds, `canonicalMonomialCenter a b = ∅`. -/
theorem canonicalMonomialCenter_of_isMonomialResolved {a : Fin n → ℕ} {b : ℕ}
    (h : IsMonomialResolved a b) : canonicalMonomialCenter a b = ∅ := by
  have hemp : criticalSubsets a b = ∅ := by
    by_contra hne
    exact criticalSubsets_nonempty_iff.mp (Finset.nonempty_iff_ne_empty.mpr hne) h
  simp [canonicalMonomialCenter, hemp]
private lemma canonicalMonomialCenter_le_score {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) : canonicalMonomialCenter a b ∈ criticalSubsets a b ∧
      ∀ T ∈ criticalSubsets a b, centerScore a (canonicalMonomialCenter a b) ≤ centerScore a T := by
  obtain ⟨J₀, hJ₀, hmin⟩ :=
    (criticalSubsets a b).exists_min_image (centerScore a) (criticalSubsets_nonempty_iff.mpr h)
  have hsing : ((criticalSubsets a b).filter fun S ↦
      ∀ T ∈ criticalSubsets a b, centerScore a S ≤ centerScore a T) = {J₀} := by
    ext S
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hS, hSle⟩ ↦ centerScore_injective a (Nat.le_antisymm (hSle J₀ hJ₀) (hmin S hS)),
      fun hSJ₀ ↦ hSJ₀ ▸ ⟨hJ₀, hmin⟩⟩
  have heq : canonicalMonomialCenter a b = J₀ := by
    rw [canonicalMonomialCenter, hsing, Finset.sup_singleton, id_eq]
  exact heq ▸ ⟨hJ₀, hmin⟩
private lemma centerScore_div_two_pow (a : Fin n → ℕ) (U : Finset (Fin n)) :
    centerScore a U / 2 ^ n =
      U.card * (1 + ∑ i : Fin n, a i) + ((∑ i : Fin n, a i) - ∑ i ∈ U, a i) := by
  rw [centerScore, mul_comm _ (2 ^ n), Nat.mul_add_div (Nat.two_pow_pos n),
    Nat.div_eq_of_lt (bitmask_lt_two_pow U), add_zero]
/-- When `¬ IsMonomialResolved a b`, `canonicalMonomialCenter a b ∈ criticalSubsets a b`. -/
theorem canonicalMonomialCenter_mem_criticalSubsets {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) : canonicalMonomialCenter a b ∈ criticalSubsets a b :=
  (canonicalMonomialCenter_le_score h).1
/-- Minimum-cardinality property of `canonicalMonomialCenter a b` in `criticalSubsets a b`. -/
theorem canonicalMonomialCenter_card_le {a : Fin n → ℕ} {b : ℕ} (h : ¬ IsMonomialResolved a b)
    {S : Finset (Fin n)} (hS : S ∈ criticalSubsets a b) :
    (canonicalMonomialCenter a b).card ≤ S.card := by
  have hdiv : ∀ U : Finset (Fin n), centerScore a U / 2 ^ n / (1 + ∑ i : Fin n, a i) = U.card := by
    intro U
    have hlt : (∑ i : Fin n, a i) - ∑ i ∈ U, a i < 1 + ∑ i : Fin n, a i :=
      (Nat.sub_le _ _).trans_lt (by omega)
    rw [centerScore_div_two_pow, mul_comm U.card, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hlt, add_zero]
  rw [← hdiv (canonicalMonomialCenter a b), ← hdiv S]
  exact Nat.div_le_div_right (Nat.div_le_div_right ((canonicalMonomialCenter_le_score h).2 S hS))
/-- Maximum-multiplicity property among minimum-cardinality critical subsets. -/
theorem canonicalMonomialCenter_sum_le_of_card_eq {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) {S : Finset (Fin n)} (hS : S ∈ criticalSubsets a b)
    (hcard : S.card = (canonicalMonomialCenter a b).card) :
    ∑ i ∈ S, a i ≤ ∑ i ∈ canonicalMonomialCenter a b, a i := by
  have hle := Nat.div_le_div_right (c := 2 ^ n) ((canonicalMonomialCenter_le_score h).2 S hS)
  rw [centerScore_div_two_pow, centerScore_div_two_pow, hcard] at hle
  have hJ_ub : ∑ i ∈ canonicalMonomialCenter a b, a i ≤ ∑ i : Fin n, a i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hS_ub : ∑ i ∈ S, a i ≤ ∑ i : Fin n, a i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega
/-- **Inclusion-minimality of `canonicalMonomialCenter`**. -/
theorem isMinimalCritical_canonicalMonomialCenter {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) : IsMinimalCritical a b (canonicalMonomialCenter a b) := by
  refine ⟨mem_criticalSubsets_iff.mp (canonicalMonomialCenter_mem_criticalSubsets h), fun j hj ↦ ?_⟩
  by_contra hnot
  have hcard_le := canonicalMonomialCenter_card_le h (mem_criticalSubsets_iff.mpr (not_lt.mp hnot))
  exact absurd (hcard_le.trans_lt (Finset.card_erase_lt_of_mem hj)) (lt_irrefl _)
/-- When `0 < b` and `¬ IsMonomialResolved a b`, `canonicalMonomialCenter a b` is nonempty. -/
theorem canonicalMonomialCenter_nonempty {a : Fin n → ℕ} {b : ℕ} (hb : 0 < b)
    (h : ¬ IsMonomialResolved a b) : (canonicalMonomialCenter a b).Nonempty := by
  have hsum := mem_criticalSubsets_iff.mp (canonicalMonomialCenter_mem_criticalSubsets h)
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
  omega
/-- Every `j₀ ∈ canonicalMonomialCenter a b` has strictly positive exponent `0 < a j₀`. -/
theorem exp_pos_of_mem_canonicalMonomialCenter {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) {j₀ : Fin n} (hj₀ : j₀ ∈ canonicalMonomialCenter a b) :
    0 < a j₀ := by
  obtain ⟨hge, hmin⟩ := isMinimalCritical_canonicalMonomialCenter h
  have hlt := hmin j₀ hj₀
  have hsplit := Finset.add_sum_erase (canonicalMonomialCenter a b) a hj₀
  omega

/-- The `b`-controlled chart transform exponent vector `T_{b, J, j₀}(a) : Fin n → ℕ`. -/
def chartTransformExp (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n)) (j₀ i : Fin n) : ℕ :=
  if i = j₀ then (∑ k ∈ J, a k) - b else a i
/-- Evaluation of `chartTransformExp` at `j₀`. -/
@[simp] theorem chartTransformExp_self (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n)) (j₀ : Fin n) :
    chartTransformExp a b J j₀ j₀ = (∑ k ∈ J, a k) - b := by simp [chartTransformExp]
/-- Evaluation of `chartTransformExp` away from `j₀`. -/
@[simp] theorem chartTransformExp_of_ne (a : Fin n → ℕ) (b : ℕ) (J : Finset (Fin n))
    {j₀ i : Fin n} (hi : i ≠ j₀) : chartTransformExp a b J j₀ i = a i := by
  simp [chartTransformExp, hi]
/-- At `j₀ ∈ J` of an inclusion-minimal `b`-critical center `J`, `a'_{j₀} < a_{j₀}`. -/
theorem chartTransformExp_lt_self_of_isMinimalCritical {a : Fin n → ℕ} {b : ℕ}
    {J : Finset (Fin n)} (hJ : IsMinimalCritical a b J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :
    chartTransformExp a b J j₀ j₀ < a j₀ := by
  rw [chartTransformExp_self]
  have hge := hJ.1
  have hlt := hJ.2 j₀ hj₀
  have hsplit := Finset.add_sum_erase J a hj₀
  omega
/-- **Exact exponent-sum drop identity**: for an inclusion-minimal `b`-critical subset `J` and
`j₀ ∈ J`, `∑ i, chartTransformExp a b J j₀ i + (b - ∑ k ∈ J.erase j₀, a k) = ∑ i, a i`. -/
theorem sum_chartTransformExp_add_sub_eq {a : Fin n → ℕ} {b : ℕ} {J : Finset (Fin n)}
    (hJ : IsMinimalCritical a b J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :
    (∑ i : Fin n, chartTransformExp a b J j₀ i) + (b - ∑ k ∈ J.erase j₀, a k) =
      ∑ i : Fin n, a i := by
  have huniv_new := Finset.add_sum_erase Finset.univ (chartTransformExp a b J j₀)
    (Finset.mem_univ j₀)
  have huniv_old := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j₀)
  have herase_eq : ∑ i ∈ Finset.univ.erase j₀, chartTransformExp a b J j₀ i =
      ∑ i ∈ Finset.univ.erase j₀, a i :=
    Finset.sum_congr rfl fun i hi ↦ chartTransformExp_of_ne a b J (Finset.mem_erase.mp hi).1
  rw [chartTransformExp_self, herase_eq] at huniv_new
  have hsplitJ := Finset.add_sum_erase J a hj₀
  have hge := hJ.1
  have hlt := hJ.2 j₀ hj₀
  omega
/-- **Strict exponent-sum decrease** on every affine blowup chart `j₀ ∈ J`. -/
theorem sum_chartTransformExp_lt_of_isMinimalCritical {a : Fin n → ℕ} {b : ℕ}
    {J : Finset (Fin n)} (hJ : IsMinimalCritical a b J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :
    ∑ i : Fin n, chartTransformExp a b J j₀ i < ∑ i : Fin n, a i := by
  have hid := sum_chartTransformExp_add_sub_eq hJ hj₀
  have hlt := hJ.2 j₀ hj₀
  omega
/-- Strict exponent-sum decrease specialized to `J = canonicalMonomialCenter a b`. -/
theorem sum_chartTransformExp_lt_of_mem_canonicalMonomialCenter {a : Fin n → ℕ} {b : ℕ}
    (h : ¬ IsMonomialResolved a b) {j₀ : Fin n} (hj₀ : j₀ ∈ canonicalMonomialCenter a b) :
    ∑ i : Fin n, chartTransformExp a b (canonicalMonomialCenter a b) j₀ i < ∑ i : Fin n, a i :=
  sum_chartTransformExp_lt_of_isMinimalCritical (isMinimalCritical_canonicalMonomialCenter h) hj₀
end CanonicalCenter

/-! ### 3. Polynomial `coordBlowupAlgEquiv` & `coordBlowupAlgebraicChart` Realization -/
section BlowupChartRealization
variable (K : Type u) [Field K] {n r s : ℕ}
/-- Prefix coordinate subset `P_r = {0, …, r - 1} : Finset (Fin n)` for `hr : r ≤ n`. -/
def prefixFinset (hr : r ≤ n) : Finset (Fin n) :=
  Finset.univ.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
/-- Membership in `prefixFinset hr` holds iff `(k : ℕ) < r`. -/
@[simp] theorem mem_prefixFinset_iff (hr : r ≤ n) {k : Fin n} :
    k ∈ prefixFinset hr ↔ (k : ℕ) < r := by
  rw [prefixFinset, Finset.mem_map]
  exact ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ j.2, fun hk ↦ ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩⟩
/-- Summing over `prefixFinset hr` agrees with summing over `Fin r` via `Fin.castLE hr`. -/
theorem sum_prefixFinset {M : Type*} [AddCommMonoid M] (hr : r ≤ n) (f : Fin n → M) :
    ∑ k ∈ prefixFinset hr, f k = ∑ j : Fin r, f (Fin.castLE hr j) :=
  Finset.sum_map Finset.univ ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ f
/-- Coordinate subspace ideal `I_J = (X_j : j ∈ J)` in `MvPolynomial (Fin n) K`. -/
noncomputable def coordSubsetIdeal (J : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun j : Fin n ↦ (MvPolynomial.X j : MvPolynomial (Fin n) K)) '' (J : Set (Fin n)))
/-- Canonical permutation `σ_J : Equiv.Perm (Fin n)` sending `{0, …, |J| - 1}` onto `J`. -/
def coordSubsetPerm (J : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  have hcard : J.card + Jᶜ.card = n := by simp [Fintype.card_fin]
  ((finCongr hcard).symm.trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr (J.orderIsoOfFin rfl).toEquiv (Jᶜ.orderIsoOfFin rfl).toEquiv).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ J then .inl ⟨i, hi⟩ else .inr ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x ↦ x.casesOn (fun j ↦ by simp [j.2])
          (fun j ↦ by simp [Finset.mem_compl.mp j.2])
        right_inv := fun i ↦ if hi : i ∈ J then by simp [hi] else by simp [hi] })
/-- On `j : Fin J.card`, `coordSubsetPerm J` sends `Fin.castLE _ j` to `(J.orderIsoOfFin rfl j).1`.
-/
theorem coordSubsetPerm_castLE (J : Finset (Fin n))
    (hJ : J.card ≤ n := J.card_le_univ.trans_eq (Fintype.card_fin n)) (j : Fin J.card) :
    coordSubsetPerm J (Fin.castLE hJ j) = (J.orderIsoOfFin rfl j).1 := by
  have hcard : J.card + Jᶜ.card = n := by simp [Fintype.card_fin]
  have hcast : (finCongr hcard).symm (Fin.castLE hJ j) = Fin.castAdd Jᶜ.card j := Fin.ext rfl
  unfold coordSubsetPerm
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hcast,
    finSumFinEquiv_symm_apply_castAdd]
  rfl
/-- Variable renaming along `coordSubsetPerm J` transports `coordCenterIdeal K hJ` onto `I_J`. -/
theorem map_coordCenterIdeal_renameEquiv_coordSubsetPerm (J : Finset (Fin n))
    (hJ : J.card ≤ n := J.card_le_univ.trans_eq (Fintype.card_fin n)) :
    (coordCenterIdeal K hJ).map (MvPolynomial.renameEquiv K (coordSubsetPerm J)).toRingHom =
      coordSubsetIdeal K J := by
  rw [coordCenterIdeal_def, coordSubsetIdeal, Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Finset.mem_coe]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨x, hx, hfx⟩ ↦ ?_⟩
  · have hren : (MvPolynomial.renameEquiv K (coordSubsetPerm J)).toRingHom
        (MvPolynomial.X (Fin.castLE hJ j)) = MvPolynomial.X ((J.orderIsoOfFin rfl j).1) := by
      change MvPolynomial.rename (coordSubsetPerm J) (MvPolynomial.X (Fin.castLE hJ j)) = _
      rw [MvPolynomial.rename_X, coordSubsetPerm_castLE]
    exact ⟨(J.orderIsoOfFin rfl j).1, (J.orderIsoOfFin rfl j).2, hren ▸ hj⟩
  · refine ⟨(J.orderIsoOfFin rfl).symm ⟨x, hx⟩, ?_⟩
    change MvPolynomial.rename (coordSubsetPerm J) (MvPolynomial.X _) = f
    rw [MvPolynomial.rename_X, coordSubsetPerm_castLE, OrderIso.apply_symm_apply]
    exact hfx
/-- Variable renaming along `σ : Equiv.Perm (Fin n)` sends `monomialIdeal K (a ∘ σ)` to `I(a)`. -/
theorem map_monomialIdeal_renameEquiv (σ : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    (monomialIdeal K (a ∘ σ)).map (MvPolynomial.renameEquiv K σ).toRingHom = monomialIdeal K a := by
  rw [monomialIdeal, monomialIdeal, Ideal.map_span, Set.image_singleton]
  congr 1
  congr 1
  change MvPolynomial.rename σ (monomialGenerator K (a ∘ σ)) = monomialGenerator K a
  rw [monomialGenerator, monomialGenerator, map_prod]
  simp only [map_pow, MvPolynomial.rename_X, Function.comp_apply]
  exact Equiv.prod_comp σ fun i ↦ MvPolynomial.X i ^ a i

/-- **Algebraic permissibility criterion**: `monomialIdeal K a ≤ coordCenterIdeal K hr ^ b` holds
if and only if `b ≤ ∑ j : Fin r, a (Fin.castLE hr j)`. -/
theorem monomialIdeal_le_coordCenterIdeal_pow_iff (hr : r ≤ n) (a : Fin n → ℕ) (b : ℕ) :
    monomialIdeal K a ≤ coordCenterIdeal K hr ^ b ↔ b ≤ ∑ j : Fin r, a (Fin.castLE hr j) := by
  rw [monomialIdeal, Ideal.span_singleton_le_iff_mem]
  refine ⟨fun hmem ↦ ?_, fun hle ↦ ?_⟩
  · classical
    let pr : Fin n → K := fun k ↦ if (k : ℕ) < r then 0 else 1
    have hcenter_le : coordCenterIdeal K hr ≤ (ratPointPrime pr).asIdeal := by
      rw [coordCenterIdeal_def, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.aeval pr (MvPolynomial.X (Fin.castLE hr j)) = 0
      simp [pr, j.2]
    have hord : (b : ℕ∞) ≤ (monomialIdeal K a).orderAt (ratPointPrime pr) := by
      rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal,
        ← Ideal.map_pow, monomialIdeal, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_right_mono hcenter_le b hmem)
    rw [le_orderAt_monomialIdeal_ratPointPrime_iff] at hord
    have hZ : zeroCoords pr = prefixFinset hr := by
      ext k
      simp [mem_zeroCoords_iff, pr, one_ne_zero]
    rwa [hZ, sum_prefixFinset] at hord
  · rw [monomialGenerator, ← Finset.prod_sdiff (Finset.subset_univ (prefixFinset hr)), mul_comm]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (sum_prefixFinset hr a ▸ hle) ?_)
    refine prod_mem_ideal_pow (coordCenterIdeal K hr) (prefixFinset hr)
      (fun k ↦ MvPolynomial.X k ^ a k) a fun k hk ↦ Ideal.pow_mem_pow ?_ (a k)
    rw [coordCenterIdeal_def]
    exact Ideal.subset_span ⟨⟨k.1, (mem_prefixFinset_iff hr).mp hk⟩, rfl⟩

/-- The `i₀`-th affine coordinate blowup `K[X]`-subalgebra `K[X][I_{n, r} / X_{i₀}]`. -/
noncomputable abbrev coordBlowupChartAlg (hr : r ≤ n) (i₀ : Fin r) :=
  (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
    (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))

/-- **Exact Rees-chart generator factorization** on `coordBlowupChartAlg K hr i₀`. -/
theorem algebraMap_monomialGenerator_eq_coordBlowupAlgEquiv (hr : r ≤ n) (i₀ : Fin r)
    (a : Fin n → ℕ) :
    algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀) (monomialGenerator K a) =
      coordBlowupAlgEquiv K hr i₀
        (MvPolynomial.X (Fin.castLE hr i₀) ^ (∑ j : Fin r, a (Fin.castLE hr j)) *
          ∏ k ∈ Finset.univ.erase (Fin.castLE hr i₀), MvPolynomial.X k ^ a k) := by
  let x₀ : MvPolynomial (Fin n) K := MvPolynomial.X (Fin.castLE hr i₀)
  let sub (k : Fin n) : MvPolynomial (Fin n) K :=
    if (k : ℕ) < r then if k = Fin.castLE hr i₀ then x₀ else x₀ * MvPolynomial.X k
    else MvPolynomial.X k
  have hvar (k : Fin n) : algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀)
      (MvPolynomial.X k) = coordBlowupAlgEquiv K hr i₀ (sub k) := by
    by_cases hkr : (k : ℕ) < r
    · by_cases hki : k = Fin.castLE hr i₀
      · subst hki
        simp only [sub, Fin.val_castLE, i₀.2, ↓reduceIte, x₀]
        exact (coordBlowupAlgEquiv_apply_X_eq_of_eq K hr i₀).symm
      · let j : Fin r := ⟨k.1, hkr⟩
        have hj : j ≠ i₀ := fun h ↦ hki (congrArg (Fin.castLE hr) h)
        have hkj : Fin.castLE hr j = k := Fin.ext rfl
        simp only [sub, hkr, hki, ↓reduceIte, map_mul]
        rw [show x₀ = MvPolynomial.X (Fin.castLE hr i₀) from rfl,
          coordBlowupAlgEquiv_apply_X_eq_of_eq, ← hkj,
          coordBlowupAlgEquiv_apply_X_eq_divBy K hr i₀ j hj]
        exact Subtype.ext (algebraMap_mul_divBy (MvPolynomial.X (Fin.castLE hr j))
          (MvPolynomial.X (Fin.castLE hr i₀))).symm
    · simp only [sub, hkr, ↓reduceIte]
      exact (coordBlowupAlgEquiv_apply_X_eq_of_not_lt K hr i₀ hkr).symm
  rw [monomialGenerator, map_prod]
  have hprod_eq : (∏ x : Fin n, algebraMap (MvPolynomial (Fin n) K)
      (coordBlowupChartAlg K hr i₀) (MvPolynomial.X x) ^ a x) =
      coordBlowupAlgEquiv K hr i₀ (∏ k : Fin n, sub k ^ a k) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hvar k, map_pow]
  simp only [map_pow]
  rw [hprod_eq]
  congr 1
  rw [(Finset.prod_sdiff (Finset.subset_univ (prefixFinset hr))
    (f := fun k : Fin n ↦ sub k ^ a k)).symm]
  have hhi : ∏ k ∈ Finset.univ \ prefixFinset hr, sub k ^ a k =
      ∏ k ∈ Finset.univ \ prefixFinset hr, MvPolynomial.X k ^ a k :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hnot : ¬ (k : ℕ) < r := by simpa [mem_prefixFinset_iff] using (Finset.mem_sdiff.mp hk).2
      simp [sub, hnot]
  have hi₀_mem : Fin.castLE hr i₀ ∈ prefixFinset hr := (mem_prefixFinset_iff hr).mpr i₀.2
  have hlo : ∏ k ∈ prefixFinset hr, sub k ^ a k = x₀ ^ (∑ j : Fin r, a (Fin.castLE hr j)) *
      ∏ k ∈ (prefixFinset hr).erase (Fin.castLE hr i₀), MvPolynomial.X k ^ a k := by
    rw [← Finset.mul_prod_erase (prefixFinset hr) _ hi₀_mem]
    simp only [sub, Fin.val_castLE, i₀.2, ↓reduceIte]
    have herase : ∏ k ∈ (prefixFinset hr).erase (Fin.castLE hr i₀),
        (if (k : ℕ) < r then if k = Fin.castLE hr i₀ then x₀ else x₀ * MvPolynomial.X k
        else MvPolynomial.X k) ^ a k =
        x₀ ^ (∑ k ∈ (prefixFinset hr).erase (Fin.castLE hr i₀), a k) *
          ∏ k ∈ (prefixFinset hr).erase (Fin.castLE hr i₀), MvPolynomial.X k ^ a k := by
      trans ∏ k ∈ (prefixFinset hr).erase (Fin.castLE hr i₀), (x₀ ^ a k * MvPolynomial.X k ^ a k)
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        obtain ⟨hne, hkP⟩ := Finset.mem_erase.mp hk
        simp [(mem_prefixFinset_iff hr).mp hkP, hne, mul_pow]
      · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [herase, ← mul_assoc, ← pow_add, Finset.add_sum_erase (prefixFinset hr) a hi₀_mem,
      sum_prefixFinset]
  rw [hhi, hlo, mul_comm (∏ k ∈ Finset.univ \ prefixFinset hr, _), mul_assoc]
  congr 1
  rw [← Finset.prod_union (Disjoint.mono_left (Finset.erase_subset _ _) disjoint_sdiff_self_right)]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_erase, mem_prefixFinset_iff, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨hne, _⟩ ↦ ⟨hne, trivial⟩)
    (fun hnot ↦ ⟨fun heq ↦ hnot (heq ▸ i₀.2), trivial⟩),
    fun ⟨hne, _⟩ ↦ if hkr : (k : ℕ) < r then Or.inl ⟨hne, hkr⟩ else Or.inr hkr⟩

private lemma chartTransform_generator_factorization (hr : r ≤ n) (i₀ : Fin r) (a : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ ∑ j : Fin r, a (Fin.castLE hr j)) :
    MvPolynomial.X (R := K) (Fin.castLE hr i₀) ^ (∑ j : Fin r, a (Fin.castLE hr j)) *
        (∏ k ∈ Finset.univ.erase (Fin.castLE hr i₀), MvPolynomial.X k ^ a k) =
      MvPolynomial.X (Fin.castLE hr i₀) ^ b *
        monomialGenerator K (chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀)) := by
  rw [monomialGenerator, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.castLE hr i₀)),
    chartTransformExp_self, sum_prefixFinset]
  have herase : ∏ k ∈ Finset.univ.erase (Fin.castLE hr i₀),
      MvPolynomial.X (R := K) k ^ chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀) k =
      ∏ k ∈ Finset.univ.erase (Fin.castLE hr i₀), MvPolynomial.X k ^ a k :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [chartTransformExp_of_ne a b (prefixFinset hr) (Finset.mem_erase.mp hk).1]
  rw [herase, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hb]
private lemma map_coordCenterIdeal_chart (hr : r ≤ n) (i₀ : Fin r) :
    (coordCenterIdeal K hr).map
        (algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀)) =
      Ideal.span {(algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀)
        (MvPolynomial.X (Fin.castLE hr i₀)))} :=
  Ideal.map_algebraMap_affineBlowup (coordCenterIdeal_def K hr ▸ Ideal.subset_span ⟨i₀, rfl⟩)
/-- **Total-transform factorization**: `(I_K(a)) B = (I_{n, r} B)^b * Φ_{r, i₀}(I_K(a'))`. -/
theorem map_monomialIdeal_eq_pow_mul_chartTransform (hr : r ≤ n) (i₀ : Fin r) (a : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ ∑ j : Fin r, a (Fin.castLE hr j)) :
    (monomialIdeal K a).map (algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀)) =
      ((coordCenterIdeal K hr).map
          (algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀))) ^ b *
        (monomialIdeal K (chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀))).map
          (coordBlowupAlgEquiv K hr i₀).toRingHom := by
  rw [monomialIdeal, monomialIdeal, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, map_coordCenterIdeal_chart K hr i₀, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton,
    algebraMap_monomialGenerator_eq_coordBlowupAlgEquiv K hr i₀ a,
    chartTransform_generator_factorization K hr i₀ a hb, map_mul, map_pow,
    coordBlowupAlgEquiv_apply_X_eq_of_eq]
  rfl
private lemma colon_span_singleton_mul_of_isRegular {R : Type*} [CommRing R] {u : R}
    (hu : IsRegular u) (J : Ideal R) :
    (Ideal.span {u} * J).colon (Ideal.span {u} : Set R) = J := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have hxu : x * u ∈ Ideal.span {u} * J :=
      Submodule.mem_colon.mp hx u (Ideal.mem_span_singleton_self u)
    have hex : ∀ {w : R}, w ∈ Ideal.span {u} * J → ∃ q ∈ J, u * q = w := by
      intro w hw
      induction hw using Submodule.mul_induction_on' with
      | mem_mul_mem r hr j hj =>
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
        exact ⟨c * j, J.mul_mem_left c hj, by ring⟩
      | add w₁ w₂ _ _ hw₁ hw₂ =>
        obtain ⟨q₁, hq₁, h₁⟩ := hw₁
        obtain ⟨q₂, hq₂, h₂⟩ := hw₂
        exact ⟨q₁ + q₂, J.add_mem hq₁ hq₂, by rw [mul_add, h₁, h₂]⟩
    obtain ⟨q, hqJ, hqu⟩ := hex hxu
    exact (hu.left (by linear_combination -hqu) : x = q) ▸ hqJ
  · rintro y hy _ ⟨s, hs, rfl⟩
    have hsy : s * y ∈ Ideal.span {u} * J := Ideal.mul_mem_mul hs hy
    simpa [smul_eq_mul, mul_comm] using hsy
/-- **Exact `b`-controlled colon transform**: `((I_K(a)) B : (I_{n, r} B)^b) = Φ(I_K(a'))`. -/
theorem colon_map_monomialIdeal_eq_chartTransform (hr : r ≤ n) (i₀ : Fin r) (a : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ ∑ j : Fin r, a (Fin.castLE hr j)) :
    ((monomialIdeal K a).map
        (algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀))).colon
      ((((coordCenterIdeal K hr).map
          (algebraMap (MvPolynomial (Fin n) K) (coordBlowupChartAlg K hr i₀))) ^ b :
        Ideal (coordBlowupChartAlg K hr i₀)) : Set (coordBlowupChartAlg K hr i₀)) =
      (monomialIdeal K (chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀))).map
        (coordBlowupAlgEquiv K hr i₀).toRingHom := by
  rw [map_monomialIdeal_eq_pow_mul_chartTransform K hr i₀ a hb,
    map_coordCenterIdeal_chart K hr i₀, Ideal.span_singleton_pow]
  exact colon_span_singleton_mul_of_isRegular (Ideal.isRegular_algebraMap_affineBlowup.pow b) _
/-- Exponent vector of the `b`-controlled transform in `coordBlowupAlgebraicChart` coordinates. -/
def boundaryChartTransformExp (hr : r ≤ n) (s : ℕ) (i₀ : Fin r) (a : Fin n → ℕ) (b : ℕ)
    (k : Fin n) : ℕ :=
  if his : (i₀ : ℕ) < s then chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀) k
  else chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀)
    (Equiv.swap ⟨s, Nat.lt_of_le_of_lt (Nat.not_lt.mp his) (Nat.lt_of_lt_of_le i₀.2 hr)⟩
      (Fin.castLE hr i₀) k)
/-- Total exponent sum preservation under the normal crossings chart coordinate adjustment. -/
@[simp] theorem sum_boundaryChartTransformExp (hr : r ≤ n) (s : ℕ) (i₀ : Fin r) (a : Fin n → ℕ)
    (b : ℕ) : ∑ k : Fin n, boundaryChartTransformExp hr s i₀ a b k =
      ∑ k : Fin n, chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀) k := by
  by_cases his : (i₀ : ℕ) < s
  · simp [boundaryChartTransformExp, his]
  · simp only [boundaryChartTransformExp, his, ↓reduceDIte]
    exact Equiv.sum_comp
      (Equiv.swap ⟨s, Nat.lt_of_le_of_lt (Nat.not_lt.mp his) (Nat.lt_of_lt_of_le i₀.2 hr)⟩
        (Fin.castLE hr i₀))
      (chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀))
/-- **Normal crossings chart realization**: pushing `monomialIdeal` of `boundaryChartTransformExp`
along `(coordBlowupAlgebraicChart K hr hs i₀).coord` recovers the `b`-controlled transform. -/
theorem map_boundaryChartTransformExp_coordBlowupAlgebraicChart (hr : r ≤ n) (hs : s ≤ n)
    (i₀ : Fin r) (a : Fin n → ℕ) (b : ℕ) :
    (monomialIdeal K (fun k : Fin (coordBlowupAlgebraicChart K hr hs i₀).n ↦
        boundaryChartTransformExp hr s i₀ a b
          (Fin.cast (coordBlowupAlgebraicChart_n K hr hs i₀) k))).map
      (coordBlowupAlgebraicChart K hr hs i₀).coord =
      (monomialIdeal K (chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀))).map
        (coordBlowupAlgEquiv K hr i₀).toRingHom := by
  rw [monomialIdeal, monomialIdeal, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton]
  congr 1
  congr 1
  rw [coordBlowupAlgebraicChart_coord_apply]
  change coordBlowupAlgEquiv K hr i₀ _ = coordBlowupAlgEquiv K hr i₀ _
  congr 1
  let eCast := (Fin.castOrderIso (coordBlowupAlgebraicChart_n K hr hs i₀)).toEquiv
  split_ifs with his
  · rw [monomialGenerator, monomialGenerator, map_prod]
    simp only [map_pow, MvPolynomial.rename_X, boundaryChartTransformExp, his, ↓reduceDIte]
    exact Equiv.prod_comp eCast fun m ↦
      MvPolynomial.X m ^ chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀) m
  · let σ := Equiv.swap ⟨s, Nat.lt_of_le_of_lt (Nat.not_lt.mp his) (Nat.lt_of_lt_of_le i₀.2 hr)⟩
      (Fin.castLE hr i₀)
    rw [monomialGenerator, monomialGenerator, map_prod]
    simp only [map_pow, MvPolynomial.rename_X, Function.comp_apply, boundaryChartTransformExp,
      his, ↓reduceDIte]
    exact Equiv.prod_comp (eCast.trans σ) fun m ↦
      MvPolynomial.X m ^ chartTransformExp a b (prefixFinset hr) (Fin.castLE hr i₀) m
/-- **Normal crossings boundary support preservation**: if `a` is supported in `{0, …, s - 1}`,
then `boundaryChartTransformExp` is supported strictly within `{0, …, c.r - 1}` where
`c = coordBlowupAlgebraicChart K hr hs i₀`. -/
theorem boundaryChartTransformExp_eq_zero_of_ge_rank (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r)
    {a : Fin n → ℕ} (ha : ∀ k : Fin n, s ≤ (k : ℕ) → a k = 0) (b : ℕ) {k : Fin n}
    (hk : (coordBlowupAlgebraicChart K hr hs i₀).r ≤ (k : ℕ)) :
    boundaryChartTransformExp hr s i₀ a b k = 0 := by
  rw [coordBlowupAlgebraicChart_r] at hk
  rw [boundaryChartTransformExp]
  split_ifs with his
  · simp only [his, ↓reduceIte] at hk
    have hne : k ≠ Fin.castLE hr i₀ := fun h ↦ by
      have hk_eq : (k : ℕ) = (i₀ : ℕ) := congrArg Fin.val h
      omega
    rw [chartTransformExp_of_ne a b (prefixFinset hr) hne]
    exact ha k hk
  · simp only [his, ↓reduceIte] at hk
    let sFin : Fin n := ⟨s, Nat.lt_of_le_of_lt (Nat.not_lt.mp his) (Nat.lt_of_lt_of_le i₀.2 hr)⟩
    by_cases hki : k = Fin.castLE hr i₀
    · rw [hki, Equiv.swap_apply_right]
      have hs_ne : sFin ≠ Fin.castLE hr i₀ := fun h ↦ by
        have h1 : s = (i₀ : ℕ) := congrArg Fin.val h
        have h2 : (k : ℕ) = (i₀ : ℕ) := congrArg Fin.val hki
        omega
      rw [chartTransformExp_of_ne a b (prefixFinset hr) hs_ne]
      exact ha sFin le_rfl
    · have hks : k ≠ sFin := fun h ↦ by
        have hk_eq : (k : ℕ) = s := congrArg Fin.val h
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hks hki, chartTransformExp_of_ne a b (prefixFinset hr) hki]
      exact ha k (by omega)
end BlowupChartRealization

/-! ### 4. Canonical Arbitrary-Dimension `MonomialResolutionTree` -/
section ResolutionTree
variable {n : ℕ}
/-- Finite rooted blowup resolution tree for a principal monomial marked ideal in dimension `n`. -/
inductive MonomialResolutionTree (n : ℕ) : Type where
  /-- Resolved leaf labeled by exponent vector `a : Fin n → ℕ`. -/
  | leaf (a : Fin n → ℕ) : MonomialResolutionTree n
  /-- Coordinate blowup node at exponent `a` along center `J`, branching over every `j₀ ∈ J`. -/
  | blowup (a : Fin n → ℕ) (J : Finset (Fin n))
      (children : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) : MonomialResolutionTree n

namespace MonomialResolutionTree
/-- Root exponent vector of a `MonomialResolutionTree`. -/
def rootExp : MonomialResolutionTree n → (Fin n → ℕ)
  | leaf a => a
  | blowup a _ _ => a
/-- Root exponent of a leaf node. -/
@[simp] theorem rootExp_leaf (a : Fin n → ℕ) : (leaf a).rootExp = a := rfl
/-- Root exponent of a blowup node. -/
@[simp] theorem rootExp_blowup (a : Fin n → ℕ) (J : Finset (Fin n))
    (ch : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) : (blowup a J ch).rootExp = a := rfl
/-- Maximum blowup depth of a `MonomialResolutionTree`. -/
noncomputable def depth (T : MonomialResolutionTree n) : ℕ :=
  MonomialResolutionTree.rec (motive := fun _ ↦ ℕ) (fun _ ↦ 0)
    (fun _ J _ ih ↦ 1 + J.attach.sup fun j ↦ ih j.1 j.2) T
/-- Depth of a leaf node is `0`. -/
@[simp] theorem depth_leaf (a : Fin n → ℕ) : (leaf a).depth = 0 := rfl
/-- Depth of a blowup node is `1 + sup_{j ∈ J} depth(children j)`. -/
@[simp] theorem depth_blowup (a : Fin n → ℕ) (J : Finset (Fin n))
    (ch : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) :
    (blowup a J ch).depth = 1 + J.attach.sup fun j ↦ (ch j.1 j.2).depth := rfl
/-- Universal predicate holding on every leaf exponent vector of `T`. -/
def AllLeaves (P : (Fin n → ℕ) → Prop) (T : MonomialResolutionTree n) : Prop :=
  MonomialResolutionTree.rec (motive := fun _ ↦ Prop) (fun a ↦ P a)
    (fun _ J _ ih ↦ ∀ (j₀ : Fin n) (hj : j₀ ∈ J), ih j₀ hj) T
/-- `AllLeaves` on a leaf reduces to `P a`. -/
@[simp] theorem allLeaves_leaf (P : (Fin n → ℕ) → Prop) (a : Fin n → ℕ) :
    (leaf a).AllLeaves P ↔ P a := Iff.rfl
/-- `AllLeaves` on a blowup node holds iff it holds on every child chart. -/
@[simp] theorem allLeaves_blowup (P : (Fin n → ℕ) → Prop) (a : Fin n → ℕ) (J : Finset (Fin n))
    (ch : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) :
    (blowup a J ch).AllLeaves P ↔ ∀ (j₀ : Fin n) (hj : j₀ ∈ J), (ch j₀ hj).AllLeaves P := Iff.rfl
/-- Monotonicity of `AllLeaves` in the leaf predicate `P`. -/
theorem AllLeaves.mono {P Q : (Fin n → ℕ) → Prop} (hPQ : ∀ a, P a → Q a)
    {T : MonomialResolutionTree n} (hT : T.AllLeaves P) : T.AllLeaves Q := by
  induction T with
  | leaf a => exact hPQ a hT
  | blowup _ _ _ ih => exact fun j₀ hj ↦ ih j₀ hj (hT j₀ hj)
/-- Admissible monomial resolution tree for multiplicity `b`. -/
def IsMonomialResolution (b : ℕ) (T : MonomialResolutionTree n) : Prop :=
  MonomialResolutionTree.rec (motive := fun _ ↦ Prop) (fun a ↦ IsMonomialResolved a b)
    (fun a J ch ih ↦ ¬ IsMonomialResolved a b ∧ J.Nonempty ∧ IsMinimalCritical a b J ∧
      ∀ (j₀ : Fin n) (hj : j₀ ∈ J), (ch j₀ hj).rootExp = chartTransformExp a b J j₀ ∧ ih j₀ hj) T
/-- `IsMonomialResolution` on a leaf node. -/
@[simp] theorem isMonomialResolution_leaf (b : ℕ) (a : Fin n → ℕ) :
    (leaf a).IsMonomialResolution b ↔ IsMonomialResolved a b := Iff.rfl
/-- `IsMonomialResolution` on a blowup node. -/
@[simp] theorem isMonomialResolution_blowup (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n))
    (ch : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) :
    (blowup a J ch).IsMonomialResolution b ↔ ¬ IsMonomialResolved a b ∧ J.Nonempty ∧
      IsMinimalCritical a b J ∧ ∀ (j₀ : Fin n) (hj : j₀ ∈ J),
        (ch j₀ hj).rootExp = chartTransformExp a b J j₀ ∧ (ch j₀ hj).IsMonomialResolution b :=
  Iff.rfl
/-- Canonical monomial resolution tree predicate for multiplicity `b`. -/
def IsCanonicalMonomialResolution (b : ℕ) (T : MonomialResolutionTree n) : Prop :=
  MonomialResolutionTree.rec (motive := fun _ ↦ Prop) (fun a ↦ IsMonomialResolved a b)
    (fun a J ch ih ↦ ¬ IsMonomialResolved a b ∧ J = canonicalMonomialCenter a b ∧
      ∀ (j₀ : Fin n) (hj : j₀ ∈ J), (ch j₀ hj).rootExp = chartTransformExp a b J j₀ ∧ ih j₀ hj) T
/-- `IsCanonicalMonomialResolution` on a leaf node. -/
@[simp] theorem isCanonicalMonomialResolution_leaf (b : ℕ) (a : Fin n → ℕ) :
    (leaf a).IsCanonicalMonomialResolution b ↔ IsMonomialResolved a b := Iff.rfl
/-- `IsCanonicalMonomialResolution` on a blowup node. -/
@[simp] theorem isCanonicalMonomialResolution_blowup (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n))
    (ch : ∀ j₀ : Fin n, j₀ ∈ J → MonomialResolutionTree n) :
    (blowup a J ch).IsCanonicalMonomialResolution b ↔
      ¬ IsMonomialResolved a b ∧ J = canonicalMonomialCenter a b ∧ ∀ (j₀ : Fin n) (hj : j₀ ∈ J),
        (ch j₀ hj).rootExp = chartTransformExp a b J j₀ ∧
          (ch j₀ hj).IsCanonicalMonomialResolution b := Iff.rfl
/-- Every canonical monomial resolution tree for `b > 0` is admissible. -/
theorem IsCanonicalMonomialResolution.isMonomialResolution {b : ℕ} (hb : 0 < b)
    {T : MonomialResolutionTree n} (hT : T.IsCanonicalMonomialResolution b) :
    T.IsMonomialResolution b := by
  induction T with
  | leaf _ => exact hT
  | blowup _ _ _ ih =>
    obtain ⟨hnr, rfl, hch⟩ := hT
    exact ⟨hnr, canonicalMonomialCenter_nonempty hb hnr,
      isMinimalCritical_canonicalMonomialCenter hnr,
      fun j₀ hj ↦ ⟨(hch j₀ hj).1, ih j₀ hj (hch j₀ hj).2⟩⟩
/-- Every leaf of an admissible monomial resolution tree satisfies `IsMonomialResolved · b`. -/
theorem IsMonomialResolution.allLeaves_resolved {b : ℕ} {T : MonomialResolutionTree n}
    (hT : T.IsMonomialResolution b) : T.AllLeaves (fun a ↦ IsMonomialResolved a b) := by
  induction T with
  | leaf _ => exact hT
  | blowup _ _ _ ih =>
    obtain ⟨_, _, _, hch⟩ := hT
    exact fun j₀ hj ↦ ih j₀ hj (hch j₀ hj).2
/-- **Uniform depth bound**: `T.depth ≤ (∑ i, T.rootExp i) + 1 - b`. -/
theorem IsMonomialResolution.depth_le {b : ℕ} {T : MonomialResolutionTree n}
    (hT : T.IsMonomialResolution b) : T.depth ≤ (∑ i : Fin n, T.rootExp i) + 1 - b := by
  induction T with
  | leaf _ => simp
  | blowup a J ch ih =>
    obtain ⟨hnr, _, hmin, hch⟩ := hT
    rw [depth_blowup, rootExp_blowup]
    have hb_le : b ≤ ∑ i : Fin n, a i := not_lt.mp hnr
    have hsup : (J.attach.sup fun j ↦ (ch j.1 j.2).depth) ≤ (∑ i : Fin n, a i) - b := by
      refine Finset.sup_le fun j _ ↦ ?_
      have hchild_le := ih j.1 j.2 (hch j.1 j.2).2
      rw [(hch j.1 j.2).1] at hchild_le
      have hdrop := sum_chartTransformExp_lt_of_isMinimalCritical hmin j.2
      omega
    omega
end MonomialResolutionTree

/-- **Canonical arbitrary-dimension monomial resolution tree** `𝒯_can(a, b)`. -/
def canonicalResolutionTree (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) : MonomialResolutionTree n :=
  if _h : IsMonomialResolved a b then .leaf a
  else .blowup a (canonicalMonomialCenter a b) fun j₀ _hj₀ ↦
    canonicalResolutionTree (chartTransformExp a b (canonicalMonomialCenter a b) j₀) b hb
termination_by ∑ i : Fin n, a i
decreasing_by exact sum_chartTransformExp_lt_of_mem_canonicalMonomialCenter _h _hj₀

/-- Unfolding of `canonicalResolutionTree` in the resolved base case `IsMonomialResolved a b`. -/
theorem canonicalResolutionTree_of_resolved {a : Fin n → ℕ} {b : ℕ} (hb : 0 < b)
    (h : IsMonomialResolved a b) : canonicalResolutionTree a b hb = .leaf a := by
  rw [canonicalResolutionTree]
  simp only [h, ↓reduceDIte]
/-- Unfolding of `canonicalResolutionTree` in the unresolved case `¬ IsMonomialResolved a b`. -/
theorem canonicalResolutionTree_of_not_resolved {a : Fin n → ℕ} {b : ℕ} (hb : 0 < b)
    (h : ¬ IsMonomialResolved a b) : canonicalResolutionTree a b hb =
      .blowup a (canonicalMonomialCenter a b) fun j₀ _ ↦
        canonicalResolutionTree (chartTransformExp a b (canonicalMonomialCenter a b) j₀) b hb := by
  rw [canonicalResolutionTree]
  simp only [h, ↓reduceDIte]

private lemma depth_canonicalResolutionTree_eq_succ {a : Fin n → ℕ} {b d : ℕ} (hb : 0 < b)
    (hnr : ¬ IsMonomialResolved a b) (hch : ∀ j₀ ∈ canonicalMonomialCenter a b,
      (canonicalResolutionTree (chartTransformExp a b (canonicalMonomialCenter a b) j₀) b
        hb).depth = d) :
    (canonicalResolutionTree a b hb).depth = d + 1 := by
  rw [canonicalResolutionTree_of_not_resolved hb hnr, MonomialResolutionTree.depth_blowup]
  obtain ⟨j₀, hj₀⟩ := canonicalMonomialCenter_nonempty hb hnr
  have hsup : ((canonicalMonomialCenter a b).attach.sup fun j ↦
      (canonicalResolutionTree (chartTransformExp a b (canonicalMonomialCenter a b) j.1) b
        hb).depth) = d := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ le_of_eq (hch j.1 j.2)) ?_
    have hle := Finset.le_sup (f := fun j : {x // x ∈ canonicalMonomialCenter a b} ↦
      (canonicalResolutionTree (chartTransformExp a b (canonicalMonomialCenter a b) j.1) b
        hb).depth) (Finset.mem_attach _ ⟨j₀, hj₀⟩)
    rwa [hch j₀ hj₀] at hle
  rw [hsup]
  omega

/-- The root exponent of `canonicalResolutionTree a b hb` is `a`. -/
@[simp] theorem rootExp_canonicalResolutionTree (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) :
    (canonicalResolutionTree a b hb).rootExp = a := by
  by_cases h : IsMonomialResolved a b
  · rw [canonicalResolutionTree_of_resolved hb h, MonomialResolutionTree.rootExp_leaf]
  · rw [canonicalResolutionTree_of_not_resolved hb h, MonomialResolutionTree.rootExp_blowup]
/-- **Canonical soundness**: `canonicalResolutionTree a b hb` is canonical for `b`. -/
theorem isCanonicalMonomialResolution_canonicalResolutionTree (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) :
    (canonicalResolutionTree a b hb).IsCanonicalMonomialResolution b := by
  suffices ∀ N : ℕ, ∀ a' : Fin n → ℕ, ∑ i : Fin n, a' i = N →
      (canonicalResolutionTree a' b hb).IsCanonicalMonomialResolution b from
    this (∑ i : Fin n, a i) a rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a' hsum
    by_cases h : IsMonomialResolved a' b
    · rw [canonicalResolutionTree_of_resolved hb h,
        MonomialResolutionTree.isCanonicalMonomialResolution_leaf]
      exact h
    · rw [canonicalResolutionTree_of_not_resolved hb h,
        MonomialResolutionTree.isCanonicalMonomialResolution_blowup]
      exact ⟨h, rfl, fun j₀ hj₀ ↦ ⟨rootExp_canonicalResolutionTree _ b hb,
        ih _ (hsum ▸ sum_chartTransformExp_lt_of_mem_canonicalMonomialCenter h hj₀) _ rfl⟩⟩
/-- `canonicalResolutionTree a b hb` is an admissible monomial resolution tree for `b`. -/
theorem isMonomialResolution_canonicalResolutionTree (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) :
    (canonicalResolutionTree a b hb).IsMonomialResolution b :=
  (isCanonicalMonomialResolution_canonicalResolutionTree a b hb).isMonomialResolution hb
/-- Every leaf of `canonicalResolutionTree a b hb` satisfies `IsMonomialResolved · b`. -/
theorem allLeaves_resolved_canonicalResolutionTree (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) :
    (canonicalResolutionTree a b hb).AllLeaves (fun a_leaf ↦ IsMonomialResolved a_leaf b) :=
  (isMonomialResolution_canonicalResolutionTree a b hb).allLeaves_resolved
/-- Every leaf of `canonicalResolutionTree a b hb` induces a resolved `MarkedIdeal` on `𝔸ⁿ_K`. -/
theorem allLeaves_scheme_resolved_canonicalResolutionTree (K : Type u) [Field K] (a : Fin n → ℕ)
    (b : ℕ) (hb : 0 < b) : (canonicalResolutionTree a b hb).AllLeaves fun a_leaf ↦
      ((MonomialMarkedIdeal.mk a_leaf b hb).toMarkedIdeal K).IsResolved :=
  (allLeaves_resolved_canonicalResolutionTree a b hb).mono fun a_leaf ha ↦
    (isResolved_toMarkedIdeal_iff_isMonomialResolved
      (M := MonomialMarkedIdeal.mk a_leaf b hb)).mpr ha
/-- **Principalization at `b = 1`**: every leaf `a_leaf` of `canonicalResolutionTree a 1 _` is `0`.
-/
theorem allLeaves_eq_zero_canonicalResolutionTree_one (a : Fin n → ℕ) :
    (canonicalResolutionTree a 1 Nat.zero_lt_one).AllLeaves fun a_leaf ↦ a_leaf = 0 := by
  refine (allLeaves_resolved_canonicalResolutionTree a 1 Nat.zero_lt_one).mono fun a_leaf ha ↦ ?_
  rw [isMonomialResolved_iff, Nat.lt_one_iff, Finset.sum_eq_zero_iff] at ha
  exact funext fun i ↦ ha i (Finset.mem_univ i)
/-- **Uniform depth bound**: `(canonicalResolutionTree a b hb).depth ≤ (∑ i, a i) + 1 - b`. -/
theorem depth_canonicalResolutionTree_le (a : Fin n → ℕ) (b : ℕ) (hb : 0 < b) :
    (canonicalResolutionTree a b hb).depth ≤ (∑ i : Fin n, a i) + 1 - b := by
  simpa [rootExp_canonicalResolutionTree] using
    (isMonomialResolution_canonicalResolutionTree a b hb).depth_le
/-- **Sharpness of depth bound**: in dim `1` at `b = 1`, `canonicalResolutionTree` has depth `m`. -/
theorem depth_canonicalResolutionTree_dimOne_one (m : ℕ) :
    (canonicalResolutionTree (fun _ : Fin 1 ↦ m) 1 Nat.zero_lt_one).depth = m := by
  induction m with
  | zero =>
    have h0 : IsMonomialResolved (fun _ : Fin 1 ↦ 0) 1 := by decide
    rw [canonicalResolutionTree_of_resolved Nat.zero_lt_one h0, MonomialResolutionTree.depth_leaf]
  | succ m ih =>
    have hnr : ¬ IsMonomialResolved (fun _ : Fin 1 ↦ m + 1) 1 := by
      rw [isMonomialResolved_iff, Fin.sum_univ_one]
      omega
    refine depth_canonicalResolutionTree_eq_succ Nat.zero_lt_one hnr fun j₀ _ ↦ ?_
    have hJ : canonicalMonomialCenter (fun _ : Fin 1 ↦ m + 1) 1 = {0} := by
      obtain ⟨j, hj⟩ := canonicalMonomialCenter_nonempty Nat.zero_lt_one hnr
      ext i
      rw [Fin.eq_zero i, Finset.mem_singleton]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Fin.eq_zero j ▸ hj⟩
    have htr : chartTransformExp (fun _ : Fin 1 ↦ m + 1) 1 {0} 0 = (fun _ : Fin 1 ↦ m) := by
      ext i
      rw [Fin.eq_zero i, chartTransformExp_self, Finset.sum_singleton]
      omega
    rw [hJ, Fin.eq_zero j₀, htr, ih]
end ResolutionTree

/-! ### 5. Concrete Multi-Step Witnesses and Non-Minimal Center Sharpness Counterexample -/
section Witnesses
/-- Asymmetric surface monomial marked ideal witness `M = (![2, 3], 2)` in dimension `2`. -/
def witnessDim2MarkedIdeal : MonomialMarkedIdeal 2 := ⟨![2, 3], 2, by decide⟩
/-- Symmetric threefold monomial marked ideal witness `M = (![1, 1, 1], 2)` in dimension `3`. -/
def witnessDim3MarkedIdeal : MonomialMarkedIdeal 3 := ⟨![1, 1, 1], 2, by decide⟩
/-- Resolved surface monomial marked ideal witness `M = (![0, 1], 2)` in dimension `2`. -/
def resolvedDim2MarkedIdeal : MonomialMarkedIdeal 2 := ⟨![0, 1], 2, by decide⟩
/-- Exact vanishing order `5` of `(X_0^2 X_1^3)` at the origin `(0, 0) ∈ 𝔸²_ℚ`. -/
theorem orderAt_witnessDim2_origin :
    (monomialIdeal ℚ witnessDim2MarkedIdeal.exp).orderAt (ratPointPrime (![0, 0] : Fin 2 → ℚ)) =
      5 := by
  rw [orderAt_monomialIdeal_ratPointPrime]
  decide
/-- Exact vanishing orders `3` and `2` of `(X_0^2 X_1^3)` at `(1, 0)` and `(0, 1)` on `𝔸²_ℚ`. -/
theorem orderAt_witnessDim2_axes :
    (monomialIdeal ℚ witnessDim2MarkedIdeal.exp).orderAt (ratPointPrime (![1, 0] : Fin 2 → ℚ)) =
        3 ∧
      (monomialIdeal ℚ witnessDim2MarkedIdeal.exp).orderAt (ratPointPrime (![0, 1] : Fin 2 → ℚ)) =
        2 := by
  rw [orderAt_monomialIdeal_ratPointPrime, orderAt_monomialIdeal_ratPointPrime]
  decide
/-- Step 1 on `a = ![2, 3], b = 2`: `canonicalMonomialCenter` selects `{1}` (`a_1 = 3 > 2`). -/
theorem canonicalCenter_two_three_step1 :
    canonicalMonomialCenter (![2, 3] : Fin 2 → ℕ) 2 = {1} := by decide
/-- Step 1 transform on `a = ![2, 3], b = 2` along `J = {1}` (`j₀ = 1`) produces `![2, 1]`. -/
theorem chartTransform_two_three_step1 :
    chartTransformExp (![2, 3] : Fin 2 → ℕ) 2 {1} 1 = ![2, 1] := funext (by decide)
/-- Step 2 on `a' = ![2, 1], b = 2`: `canonicalMonomialCenter` selects `{0}`. -/
theorem canonicalCenter_two_three_step2 :
    canonicalMonomialCenter (![2, 1] : Fin 2 → ℕ) 2 = {0} := by decide
/-- Step 2 transform on `a' = ![2, 1], b = 2` along `J = {0}` gives resolved `![0, 1]`. -/
theorem chartTransform_two_three_step2 :
    chartTransformExp (![2, 1] : Fin 2 → ℕ) 2 {0} 0 = ![0, 1] ∧
      IsMonomialResolved (![0, 1] : Fin 2 → ℕ) 2 := ⟨funext (by decide), by decide⟩
/-- Exact blowup depth `2` of `canonicalResolutionTree ![2, 3] 2`. -/
theorem depth_canonicalResolutionTree_two_three :
    (canonicalResolutionTree (![2, 3] : Fin 2 → ℕ) 2 (by decide)).depth = 2 := by
  refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₁ hj₁ ↦ ?_
  have hj₁_eq : j₁ = 1 := Finset.mem_singleton.mp (canonicalCenter_two_three_step1 ▸ hj₁)
  rw [canonicalCenter_two_three_step1, hj₁_eq, chartTransform_two_three_step1]
  refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₂ hj₂ ↦ ?_
  have hj₂_eq : j₂ = 0 := Finset.mem_singleton.mp (canonicalCenter_two_three_step2 ▸ hj₂)
  rw [canonicalCenter_two_three_step2, hj₂_eq, chartTransform_two_three_step2.1,
    canonicalResolutionTree_of_resolved _ chartTransform_two_three_step2.2,
    MonomialResolutionTree.depth_leaf]
/-- Threefold witness `a = ![1, 1, 1], b = 2`: `canonicalMonomialCenter` selects `{0, 1}`. -/
theorem canonicalCenter_ones_dim3_step1 :
    canonicalMonomialCenter (![1, 1, 1] : Fin 3 → ℕ) 2 = {0, 1} := by decide
/-- Chart transforms of `![1, 1, 1]` along `J = {0, 1}` on charts `0` and `1`. -/
theorem chartTransform_ones_dim3_charts :
    chartTransformExp (![1, 1, 1] : Fin 3 → ℕ) 2 {0, 1} 0 = ![0, 1, 1] ∧
      chartTransformExp (![1, 1, 1] : Fin 3 → ℕ) 2 {0, 1} 1 = ![1, 0, 1] :=
  ⟨funext (by decide), funext (by decide)⟩
/-- Exact blowup depth `2` of `canonicalResolutionTree ![1, 1, 1] 2` in dimension `3`. -/
theorem depth_canonicalResolutionTree_ones_dim3 :
    (canonicalResolutionTree (![1, 1, 1] : Fin 3 → ℕ) 2 (by decide)).depth = 2 := by
  refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₁ hj₁ ↦ ?_
  have hj₁_mem : j₁ ∈ ({0, 1} : Finset (Fin 3)) := canonicalCenter_ones_dim3_step1 ▸ hj₁
  rw [canonicalCenter_ones_dim3_step1]
  rcases Finset.mem_insert.mp hj₁_mem with rfl | hj₁_one
  · rw [chartTransform_ones_dim3_charts.1]
    refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₂ hj₂ ↦ ?_
    have hres : IsMonomialResolved
        (chartTransformExp (![0, 1, 1] : Fin 3 → ℕ) 2
          (canonicalMonomialCenter (![0, 1, 1] : Fin 3 → ℕ) 2) j₂) 2 := by
      revert j₂ hj₂
      decide
    rw [canonicalResolutionTree_of_resolved _ hres, MonomialResolutionTree.depth_leaf]
  · rw [Finset.mem_singleton.mp hj₁_one, chartTransform_ones_dim3_charts.2]
    refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₂ hj₂ ↦ ?_
    have hres : IsMonomialResolved
        (chartTransformExp (![1, 0, 1] : Fin 3 → ℕ) 2
          (canonicalMonomialCenter (![1, 0, 1] : Fin 3 → ℕ) 2) j₂) 2 := by
      revert j₂ hj₂
      decide
    rw [canonicalResolutionTree_of_resolved _ hres, MonomialResolutionTree.depth_leaf]
/-- **Sharpness counterexample**: center `(X_0, X_1)` is permissible for `(![2, 2], 2)`. -/
theorem nonMinimalCenter_two_two_permissible :
    monomialIdeal ℚ (![2, 2] : Fin 2 → ℕ) ≤ coordCenterIdeal ℚ (le_rfl : 2 ≤ 2) ^ 2 := by
  rw [monomialIdeal_le_coordCenterIdeal_pow_iff]
  decide
/-- **Sharpness counterexample**: `{0, 1}` is `2`-critical yet not inclusion-minimal critical. -/
theorem not_isMinimalCritical_two_two_univ :
    (Finset.univ : Finset (Fin 2)) ∈ criticalSubsets (![2, 2] : Fin 2 → ℕ) 2 ∧
      ¬ IsMinimalCritical (![2, 2] : Fin 2 → ℕ) 2 (Finset.univ : Finset (Fin 2)) := by decide
/-- **Sharpness counterexample**: `{0, 1}` on `(![2, 2], 2)` gives `![2, 2]` on charts `0` and `1`.
-/
theorem chartTransform_nonMinimal_two_two_stationary :
    chartTransformExp (![2, 2] : Fin 2 → ℕ) 2 Finset.univ 0 = ![2, 2] ∧
      chartTransformExp (![2, 2] : Fin 2 → ℕ) 2 Finset.univ 1 = ![2, 2] :=
  ⟨funext (by decide), funext (by decide)⟩
/-- Iterating the non-minimal `j₀ = 0` blowup step on `(![2, 2], 2)` stalls at `![2, 2]` forever. -/
theorem iterate_chartTransform_nonMinimal_two_two (k : ℕ) :
    (fun a : Fin 2 → ℕ ↦ chartTransformExp a 2 Finset.univ 0)^[k] ![2, 2] = ![2, 2] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, chartTransform_nonMinimal_two_two_stationary.1]
/-- By contrast, `canonicalMonomialCenter ![2, 2] 2 = {0}` resolves `(![2, 2], 2)` in depth `2`. -/
theorem depth_canonicalResolutionTree_two_two :
    canonicalMonomialCenter (![2, 2] : Fin 2 → ℕ) 2 = {0} ∧
      (canonicalResolutionTree (![2, 2] : Fin 2 → ℕ) 2 (by decide)).depth = 2 := by
  refine ⟨by decide, ?_⟩
  refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₁ hj₁ ↦ ?_
  have hc1 : canonicalMonomialCenter (![2, 2] : Fin 2 → ℕ) 2 = {0} := by decide
  have hj₁_eq : j₁ = 0 := Finset.mem_singleton.mp (hc1 ▸ hj₁)
  have htr1 : chartTransformExp (![2, 2] : Fin 2 → ℕ) 2 {0} 0 = ![0, 2] := funext (by decide)
  rw [hc1, hj₁_eq, htr1]
  refine depth_canonicalResolutionTree_eq_succ (by decide) (by decide) fun j₂ hj₂ ↦ ?_
  have hres : IsMonomialResolved
      (chartTransformExp (![0, 2] : Fin 2 → ℕ) 2
        (canonicalMonomialCenter (![0, 2] : Fin 2 → ℕ) 2) j₂) 2 := by
    revert j₂ hj₂
    decide
  rw [canonicalResolutionTree_of_resolved _ hres, MonomialResolutionTree.depth_leaf]
/-- Negative witness for `MonomialResolutionTree.IsMonomialResolution`. -/
theorem not_isMonomialResolution_leaf_two_three :
    ¬ (MonomialResolutionTree.leaf (![2, 3] : Fin 2 → ℕ)).IsMonomialResolution 2 := by
  rw [MonomialResolutionTree.isMonomialResolution_leaf]
  decide
/-- Canonical resolution tree for `a = ![2, 3], b = 2` in dimension `2`. -/
def twoThreeMonomialTree : MonomialResolutionTree 2 :=
  canonicalResolutionTree (![2, 3] : Fin 2 → ℕ) 2 (by decide)
/-- Canonical resolution tree for `a = ![1, 1, 1], b = 2` in dimension `3`. -/
def onesDim3MonomialTree : MonomialResolutionTree 3 :=
  canonicalResolutionTree (![1, 1, 1] : Fin 3 → ℕ) 2 (by decide)
/-- Concrete `IsMonomialResolved` witness on `resolvedDim2MarkedIdeal = (![0, 1], 2)`. -/
theorem isMonomialResolved_resolvedDim2 :
    IsMonomialResolved resolvedDim2MarkedIdeal.exp resolvedDim2MarkedIdeal.mult := by decide
/-- Concrete `IsMonomialResolved` witness on `![1, 0, 0]` at multiplicity `2`. -/
theorem isMonomialResolved_one_zero_zero :
    IsMonomialResolved (![1, 0, 0] : Fin 3 → ℕ) 2 := by decide
/-- Concrete `IsMinimalCritical` witness `{1}` on `a = ![2, 3], b = 2`. -/
theorem isMinimalCritical_two_three_singleton :
    IsMinimalCritical (![2, 3] : Fin 2 → ℕ) 2 ({1} : Finset (Fin 2)) := by decide
/-- Concrete `IsMinimalCritical` witness `{0, 1}` on `a = ![1, 1, 1], b = 2`. -/
theorem isMinimalCritical_ones_dim3_pair :
    IsMinimalCritical (![1, 1, 1] : Fin 3 → ℕ) 2 ({0, 1} : Finset (Fin 3)) := by decide
/-- Concrete `IsCanonicalMonomialResolution` witness on `twoThreeMonomialTree`. -/
theorem isCanonicalMonomialResolution_twoThreeMonomialTree :
    twoThreeMonomialTree.IsCanonicalMonomialResolution 2 :=
  isCanonicalMonomialResolution_canonicalResolutionTree (![2, 3] : Fin 2 → ℕ) 2 (by decide)
/-- Concrete `IsCanonicalMonomialResolution` witness on `onesDim3MonomialTree`. -/
theorem isCanonicalMonomialResolution_onesDim3MonomialTree :
    onesDim3MonomialTree.IsCanonicalMonomialResolution 2 :=
  isCanonicalMonomialResolution_canonicalResolutionTree (![1, 1, 1] : Fin 3 → ℕ) 2 (by decide)
/-- Concrete `IsMonomialResolution` witness on `twoThreeMonomialTree`. -/
theorem isMonomialResolution_twoThreeMonomialTree :
    twoThreeMonomialTree.IsMonomialResolution 2 :=
  isMonomialResolution_canonicalResolutionTree (![2, 3] : Fin 2 → ℕ) 2 (by decide)
/-- Concrete `IsMonomialResolution` witness on `onesDim3MonomialTree`. -/
theorem isMonomialResolution_onesDim3MonomialTree :
    onesDim3MonomialTree.IsMonomialResolution 2 :=
  isMonomialResolution_canonicalResolutionTree (![1, 1, 1] : Fin 3 → ℕ) 2 (by decide)
/-- Concrete `AllLeaves` witness on `twoThreeMonomialTree`. -/
theorem allLeaves_resolved_twoThreeMonomialTree :
    twoThreeMonomialTree.AllLeaves (fun a ↦ IsMonomialResolved a 2) :=
  isMonomialResolution_twoThreeMonomialTree.allLeaves_resolved
/-- Concrete `AllLeaves` witness on `onesDim3MonomialTree`. -/
theorem allLeaves_resolved_onesDim3MonomialTree :
    onesDim3MonomialTree.AllLeaves (fun a ↦ IsMonomialResolved a 2) :=
  isMonomialResolution_onesDim3MonomialTree.allLeaves_resolved
end Witnesses

end AlgebraicGeometry.EmbeddedDesingularization.MonomialResolution
