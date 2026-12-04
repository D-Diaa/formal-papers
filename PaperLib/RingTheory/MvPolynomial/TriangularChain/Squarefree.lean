module

public import PaperLib.RingTheory.MvPolynomial.TriangularChain.RegularChain
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Squarefree Regular Chains, Resultant Regularity, and Radicality

This module builds the resultant regularity, squarefree regular system, and radicality theory
for triangular sets and regular chains over ordered multivariate polynomial rings
`MvPolynomial (Fin n) R` (`X 0 < X 1 < ⋯ < X (n - 1)`), extending
`PaperLib.RingTheory.MvPolynomial.TriangularChain.Basic` and
`PaperLib.RingTheory.MvPolynomial.TriangularChain.RegularChain`.

## Main declarations

* `PaperLib.MvPolynomial.exists_isPrime_colon_of_not_isRegularMod`,
  `PaperLib.MvPolynomial.isRegularMod_varResultant_of_isRegularMod`,
  `PaperLib.MvPolynomial.iteratedResultant_ne_zero_of_isRegularMod`,
  `PaperLib.MvPolynomial.iteratedResultant_notMem_satIdeal_of_isRegularMod`,
  `PaperLib.MvPolynomial.iteratedResultant_mainDeriv_mem_ideal_span_insert_init`: Noetherian
  prime-colon witnesses, regularity and nonvanishing of variable and iterated resultants, and
  ideal membership of the iterated main-derivative resultant.
* `PaperLib.MvPolynomial.varResultant_mul_left`,
  `PaperLib.MvPolynomial.iteratedResultant_mul_left`,
  `PaperLib.MvPolynomial.iteratedResultant_dvd_of_dvd`,
  `PaperLib.MvPolynomial.iteratedResultant_init_dvd_iteratedResultant_mainDeriv`: multiplicativity
  of variable and iterated resultants over integral domains, and divisibility of the iterated
  initial resultant into the iterated main-derivative resultant.
* `PaperLib.MvPolynomial.IsRegularSystem`, `PaperLib.MvPolynomial.isRegularSystem_def`,
  `PaperLib.MvPolynomial.isRegularSystem_iff`,
  `PaperLib.MvPolynomial.isRegularSystem_empty_right`,
  `PaperLib.MvPolynomial.IsRegularSystem.isRegularChain`,
  `PaperLib.MvPolynomial.IsRegularSystem.isTriangularSet`,
  `PaperLib.MvPolynomial.IsRegularSystem.isRegularMod`,
  `PaperLib.MvPolynomial.IsRegularSystem.subset_right`,
  `PaperLib.MvPolynomial.IsRegularSystem.rename_succAbove`,
  `PaperLib.MvPolynomial.IsRegularSystem.rename_castSucc`,
  `PaperLib.MvPolynomial.IsRegularSystem.iteratedResultant_ne_zero`,
  `PaperLib.MvPolynomial.IsRegularSystem.exists_mem_quasiComponent_ne_zero`: regular systems with
  projection, variable-lifting, resultant-nonvanishing, and quasi-component realization APIs.
* `PaperLib.MvPolynomial.IsSquarefreeChain`, `PaperLib.MvPolynomial.isSquarefreeChain_def`,
  `PaperLib.MvPolynomial.isSquarefreeChain_iff`, `PaperLib.MvPolynomial.isSquarefreeChain_empty`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.isRegularChain`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.isTriangularSet`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.isRegularMod_mainDeriv`,
  `PaperLib.MvPolynomial.isSquarefreeChain_image_rename_succAbove_iff`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.rename_succAbove`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.rename_castSucc`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.belowMvar`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.erase_max`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.iteratedResultant_mainDeriv_ne_zero`,
  `PaperLib.MvPolynomial.isSquarefreeChain_iff_varResultant`,
  `PaperLib.MvPolynomial.IsSquarefreeChain.isRadical_satIdeal`: squarefree regular chains,
  variable-lifting and slicing stability, resultant regularity characterization, and radicality of
  saturated ideals in characteristic zero.
* `PaperLib.MvPolynomial.IsSquarefreeRegularSystem`,
  `PaperLib.MvPolynomial.isSquarefreeRegularSystem_def`,
  `PaperLib.MvPolynomial.isSquarefreeRegularSystem_iff`,
  `PaperLib.MvPolynomial.isSquarefreeRegularSystem_empty_right`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.isSquarefreeChain`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.isRegularSystem`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.isRegularChain`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.isRegularMod`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.rename_succAbove`,
  `PaperLib.MvPolynomial.IsSquarefreeRegularSystem.rename_castSucc`: squarefree regular systems.
* `PaperLib.MvPolynomial.isSquarefreeChain_witness_fin_three_rat`,
  `PaperLib.MvPolynomial.quasiComponent_witness_fin_three_real_nonempty`: concrete `Fin 3`
  squarefree witness over `ℚ` and nonempty real quasi-component witness.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Domain resultant multiplicativity -/

section DomainResultant

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Over an integral domain `R`, if `0 < degVar v t`, then `varResultant v (·) t` is
multiplicative in its first argument. -/
theorem varResultant_mul_left {v : Fin n} {a b t : MvPolynomial (Fin n) R}
    (ht : 0 < degVar v t) :
    varResultant v (a * b) t = varResultant v a t * varResultant v b t := by
  let A := splitVarEquiv R v a
  let B := splitVarEquiv R v b
  let T := splitVarEquiv R v t
  have hT_ne : (splitVarEquiv R v t).natDegree ≠ 0 :=
    Nat.ne_of_gt (by simpa only [degVar_def] using ht)
  by_cases ha : a = 0
  · subst ha
    simp [varResultant_def, zero_pow hT_ne]
  · by_cases hb : b = 0
    · subst hb
      simp [varResultant_def, zero_pow hT_ne]
    · have hA0 : A ≠ 0 := fun h0 ↦ ha ((splitVarEquiv R v).injective (by simpa [A] using h0))
      have hB0 : B ≠ 0 := fun h0 ↦ hb ((splitVarEquiv R v).injective (by simpa [B] using h0))
      rw [varResultant_def, varResultant_def, varResultant_def, ← map_mul, map_mul]
      change rename Subtype.val ((A * B).resultant T (A * B).natDegree T.natDegree) =
        rename Subtype.val (A.resultant T A.natDegree T.natDegree *
          B.resultant T B.natDegree T.natDegree)
      rw [Polynomial.natDegree_mul hA0 hB0, Polynomial.resultant_mul_left A B T T.natDegree le_rfl]

private lemma varResultant_pow_left {v : Fin n} (p t : MvPolynomial (Fin n) R)
    (ht : 0 < degVar v t) (e : ℕ) :
    varResultant v (p ^ e) t = varResultant v p t ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, varResultant_eq_pow_of_notMem_vars (by simp), one_pow]
  | succ e ih =>
    rw [pow_succ, pow_succ, varResultant_mul_left ht, ih]

private lemma iteratedResultant_mul_left_aux :
    ∀ (c : ℕ) (T : Finset (MvPolynomial (Fin n) R)) (a b : MvPolynomial (Fin n) R),
      T.card ≤ c → IsTriangularSet T →
      iteratedResultant (a * b) T = iteratedResultant a T * iteratedResultant b T := by
  intro c
  induction c with
  | zero =>
    intro T a b hcard _
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp
  | succ c ih =>
    intro T a b hcard hT
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, w, hw, hmax⟩ := hT.exists_max_mvar hne
      rw [iteratedResultant_eq_of_max (a * b) hT htMax hw hmax,
        iteratedResultant_eq_of_max a hT htMax hw hmax,
        iteratedResultant_eq_of_max b hT htMax hw hmax,
        varResultant_mul_left (degVar_pos_of_mainVar_eq_some hw)]
      have hcard' : (T.erase tMax).card ≤ c := by
        have hlt := Finset.card_erase_lt_of_mem htMax
        omega
      exact ih (T.erase tMax) (varResultant w a tMax) (varResultant w b tMax) hcard'
        (isTriangularSet_erase hT tMax)
    · obtain rfl : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp

/-- Over an integral domain `R`, for any triangular set `T`, `iteratedResultant (·) T` is
multiplicative in its first argument. -/
theorem iteratedResultant_mul_left {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    (a b : MvPolynomial (Fin n) R) :
    iteratedResultant (a * b) T = iteratedResultant a T * iteratedResultant b T :=
  iteratedResultant_mul_left_aux T.card T a b le_rfl hT

/-- Over an integral domain `R`, for any triangular set `T`, `iteratedResultant (·) T` preserves
divisibility in its first argument. -/
theorem iteratedResultant_dvd_of_dvd {T : Finset (MvPolynomial (Fin n) R)} (hT : IsTriangularSet T)
    {a b : MvPolynomial (Fin n) R} (hab : a ∣ b) :
    iteratedResultant a T ∣ iteratedResultant b T := by
  rcases hab with ⟨c, rfl⟩
  rw [iteratedResultant_mul_left hT]
  exact dvd_mul_right _ _

end DomainResultant

/-! ### 2. Noetherian prime colons, resultant regularity, and initial divisibility -/

section ResultantRegularity

private lemma exists_isPrime_colon_of_not_regular {A : Type*} [CommRing A] [IsNoetherianRing A]
    {I : Ideal A} (hI : I ≠ ⊤) {r : A} (hr : ¬ (r ∉ I ∧ ∀ q, r * q ∈ I → q ∈ I)) :
    ∃ q ∉ I, (I.colon {q}).IsPrime ∧ r * q ∈ I := by
  have hq0 : ∃ q₀ ∉ I, r * q₀ ∈ I := by
    by_cases hrI : r ∈ I
    · exact ⟨1, (Ideal.ne_top_iff_one I).mp hI, by simpa using hrI⟩
    · simp only [hrI, not_false_eq_true, true_and, not_forall] at hr
      obtain ⟨q₀, hmul, hq₀⟩ := hr
      exact ⟨q₀, hq₀, hmul⟩
  obtain ⟨q₀, hq₀_notMem, hq₀_mul⟩ := hq0
  let S : Set (Ideal A) := {P | ∃ q ∉ I, r * q ∈ I ∧ P = I.colon {q}}
  have hS_ne : S.Nonempty := ⟨I.colon {q₀}, q₀, hq₀_notMem, hq₀_mul, rfl⟩
  obtain ⟨P, ⟨q, hq_notMem, hq_mul, rfl⟩, hP_max⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S hS_ne
  refine ⟨q, hq_notMem, ⟨?_, ?_⟩, hq_mul⟩
  · intro htop
    apply hq_notMem
    have h1 : (1 : A) ∈ I.colon {q} := htop ▸ Submodule.mem_top
    simpa [Submodule.mem_colon_singleton] using h1
  · intro a b hab
    rw [or_iff_not_imp_left]
    intro ha
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha hab ⊢
    let J := I.colon {a * q}
    have haq_notMem : a * q ∉ I := ha
    have haq_mul : r * (a * q) ∈ I := by
      rw [mul_left_comm]
      exact I.mul_mem_left a hq_mul
    have hJ_mem : J ∈ S := ⟨a * q, haq_notMem, haq_mul, rfl⟩
    have hle : I.colon {q} ≤ J := by
      intro c hc
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hc ⊢
      rw [← mul_assoc, mul_comm c a, mul_assoc]
      exact I.mul_mem_left a hc
    have heq : I.colon {q} = J := hle.eq_of_not_lt (hP_max J hJ_mem)
    have hmem_col : b ∈ J := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc, mul_comm b a]
      exact hab
    rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul] at hmem_col
    exact hmem_col

/-- **Noetherian prime colon helper**: over a Noetherian multivariate polynomial ring, if `I ≠ ⊤`
and `r` is not regular modulo `I`, then some `q ∉ I` has `r * q ∈ I` and prime colon ideal
`I.colon {q}`. -/
theorem exists_isPrime_colon_of_not_isRegularMod {R σ : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : I ≠ ⊤) {r : MvPolynomial σ R}
    (hr : ¬ IsRegularMod r I) :
    ∃ q ∉ I, (I.colon {q}).IsPrime ∧ r * q ∈ I :=
  exists_isPrime_colon_of_not_regular hI (by rwa [isRegularMod_iff] at hr)

private lemma coeff_range_sum_C_mul_X_pow {R : Type*} [CommRing R] (f : ℕ → R) (d i : ℕ) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff i =
      if i ≤ d then f i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp

private lemma exists_C_mul_eq_map_fractionRing {D : Type*} [CommRing D] [IsDomain D]
    (F : Polynomial (FractionRing D)) :
    ∃ (s : D) (F_D : Polynomial D), s ≠ 0 ∧ F_D.natDegree ≤ F.natDegree ∧
      Polynomial.C (algebraMap D (FractionRing D) s) * F =
        F_D.map (algebraMap D (FractionRing D)) := by
  classical
  let L := FractionRing D
  obtain ⟨⟨s, hs⟩, hmul⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D)
    (Finset.range (F.natDegree + 1)) F.coeff
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hex : ∀ i : ℕ, ∃ c : D,
      (i ≤ F.natDegree → algebraMap D L c = algebraMap D L s * F.coeff i) ∧
      (F.natDegree < i → c = 0) := by
    intro i
    by_cases hi : i ≤ F.natDegree
    · obtain ⟨c, hc⟩ := hmul i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      refine ⟨c, fun _ ↦ ?_, fun hlt ↦ absurd hi (not_le_of_gt hlt)⟩
      simpa [Algebra.smul_def] using hc
    · exact ⟨0, fun hle ↦ absurd hle hi, fun _ ↦ rfl⟩
  choose c hc_le hc_gt using hex
  let F_D : Polynomial D :=
    ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  refine ⟨s, F_D, hs0, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_range_sum_C_mul_X_pow]
    split_ifs with hi
    · exact (hc_le i hi).symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), mul_zero, map_zero]

private lemma exists_lift_polynomial_quotient {A : Type*} [CommRing A] (P : Ideal A)
    (F : Polynomial (A ⧸ P)) :
    ∃ F₀ : Polynomial A, F₀.natDegree ≤ F.natDegree ∧ F₀.map (Ideal.Quotient.mk P) = F := by
  classical
  have hmem : ∀ i : ℕ, ∃ a : A, Ideal.Quotient.mk P a = F.coeff i :=
    fun i ↦ Ideal.Quotient.mk_surjective (F.coeff i)
  choose a ha using hmem
  let F₀ : Polynomial A :=
    ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.C (a i) * Polynomial.X ^ i
  refine ⟨F₀, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · ext i
    rw [Polynomial.coeff_map, coeff_range_sum_C_mul_X_pow]
    split_ifs with hi
    · exact ha i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), map_zero]

private lemma map_resultant_eq_mul_resultant_map {A L : Type*} [CommRing A] [CommRing L]
    [IsDomain L] (π : A →+* L) (P_poly T_poly : Polynomial A) (hπ_c₀ : π T_poly.leadingCoeff ≠ 0) :
    ∃ c : L, c ≠ 0 ∧
      π (P_poly.resultant T_poly) = c * (P_poly.map π).resultant (T_poly.map π) := by
  let P_L := P_poly.map π
  let T_L := T_poly.map π
  have hT_L_deg : T_L.natDegree = T_poly.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero π hπ_c₀
  have hmap_res : π (P_poly.resultant T_poly) =
      P_L.resultant T_L P_poly.natDegree T_L.natDegree := by
    rw [hT_L_deg]
    exact (Polynomial.resultant_map_map P_poly T_poly P_poly.natDegree T_poly.natDegree π).symm
  have hP_le : P_L.natDegree ≤ P_poly.natDegree := Polynomial.natDegree_map_le
  let d := P_poly.natDegree - P_L.natDegree
  have hP_eq : P_poly.natDegree = P_L.natDegree + d := (Nat.add_sub_cancel' hP_le).symm
  have hmul := Polynomial.resultant_add_left_deg P_L T_L P_L.natDegree T_L.natDegree d le_rfl
  rw [← hP_eq, ← hmap_res] at hmul
  have hT_coeff : T_L.coeff T_L.natDegree ≠ 0 := by
    rw [hT_L_deg, Polynomial.coeff_map]
    exact hπ_c₀
  exact ⟨(-1 : L) ^ (T_L.natDegree * d) * T_L.coeff T_L.natDegree ^ d,
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hT_coeff), hmul⟩

private lemma exists_lift_syzygy_of_resultant_mem_prime {A : Type*} [CommRing A]
    {P₀ : Ideal A} (hP₀ : P₀.IsPrime) {P_poly T_poly : Polynomial A}
    (hT_deg_pos : 0 < T_poly.natDegree) (hlead : T_poly.leadingCoeff ∉ P₀)
    (hres : P_poly.resultant T_poly ∈ P₀) :
    ∃ (t₀ s₀ : A) (Q₀ H₀ : Polynomial A),
      t₀ ∉ P₀ ∧ Q₀.natDegree < T_poly.natDegree ∧ (∃ i : ℕ, Q₀.coeff i ∉ P₀) ∧
      ∀ i : ℕ,
        (Polynomial.C t₀ * (P_poly * Q₀) - Polynomial.C s₀ * (H₀ * T_poly)).coeff i ∈ P₀ := by
  classical
  let D := A ⧸ P₀
  let L := FractionRing D
  let mkP : A →+* D := Ideal.Quotient.mk P₀
  let π : A →+* L := (algebraMap D L).comp mkP
  have hπ_zero_iff : ∀ x, π x = 0 ↔ x ∈ P₀ := fun x ↦ by
    simp only [π, mkP, RingHom.comp_apply,
      map_eq_zero_iff _ (IsFractionRing.injective D L)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hπ_r₀ : π (P_poly.resultant T_poly) = 0 := (hπ_zero_iff _).mpr hres
  have hπ_c₀ : π T_poly.leadingCoeff ≠ 0 := mt (hπ_zero_iff _).mp hlead
  let P_L := P_poly.map π
  let T_L := T_poly.map π
  have hT_L_deg : T_L.natDegree = T_poly.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero π hπ_c₀
  have hT_L_pos : 0 < T_L.natDegree := hT_L_deg.symm ▸ hT_deg_pos
  have hT_L_ne : T_L ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hT_L_pos
    exact Nat.not_lt_zero 0 hT_L_pos
  have hres_L0 : P_L.resultant T_L = 0 := by
    obtain ⟨c, hc0, hce⟩ := map_resultant_eq_mul_resultant_map π P_poly T_poly hπ_c₀
    exact (mul_eq_zero.mp (hce ▸ hπ_r₀)).resolve_left hc0
  have hnc : ¬ IsCoprime P_L T_L := ((Polynomial.resultant_eq_zero_iff).mp hres_L0).2
  let G := EuclideanDomain.gcd P_L T_L
  have hG_ne : G ≠ 0 := fun h0 ↦ hT_L_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hG_nu : ¬ IsUnit G := fun hu ↦ hnc
    ⟨hu.unit⁻¹.1 * EuclideanDomain.gcdA P_L T_L, hu.unit⁻¹.1 * EuclideanDomain.gcdB P_L T_L, by
      calc
        hu.unit⁻¹.1 * EuclideanDomain.gcdA P_L T_L * P_L +
            hu.unit⁻¹.1 * EuclideanDomain.gcdB P_L T_L * T_L
          = hu.unit⁻¹.1 * (P_L * EuclideanDomain.gcdA P_L T_L +
              T_L * EuclideanDomain.gcdB P_L T_L) := by ring
        _ = hu.unit⁻¹.1 * G := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := hu.val_inv_mul⟩
  have hG_deg : 0 < G.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hG_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hG_ne, h0]
      rfl))
  obtain ⟨H_L, hH_L⟩ := EuclideanDomain.gcd_dvd_left P_L T_L
  obtain ⟨Q_L, hQ_L⟩ := EuclideanDomain.gcd_dvd_right P_L T_L
  have hQ_L_ne : Q_L ≠ 0 := fun h0 ↦ hT_L_ne (by rw [hQ_L, h0, mul_zero])
  have hQ_L_deg : Q_L.natDegree < T_poly.natDegree := by
    have hmul_deg : T_L.natDegree = G.natDegree + Q_L.natDegree := by
      rw [hQ_L, Polynomial.natDegree_mul hG_ne hQ_L_ne]
    omega
  obtain ⟨s, Q_D, hs0, hQ_D_deg, hQ_D_eq⟩ := exists_C_mul_eq_map_fractionRing Q_L
  obtain ⟨t, H_D, ht0, _, hH_D_eq⟩ := exists_C_mul_eq_map_fractionRing H_L
  have hQ_D_ne : Q_D ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (algebraMap D L s) * Q_L = 0 := by
      rw [hQ_D_eq, h0, Polynomial.map_zero]
    have hsL : Polynomial.C (algebraMap D L s) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (fun h ↦ hs0 (IsFractionRing.injective D L (by simpa using h)))
    exact (mul_eq_zero.mp h1).elim hsL hQ_L_ne
  obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨t₀, ht₀⟩ := Ideal.Quotient.mk_surjective t
  have ht₀_notMem : t₀ ∉ P₀ := fun htmem ↦ ht0 (by
    rw [← ht₀, Ideal.Quotient.eq_zero_iff_mem]
    exact htmem)
  obtain ⟨Q₀, hQ₀_deg, hQ₀_map⟩ := exists_lift_polynomial_quotient P₀ Q_D
  obtain ⟨H₀, _, hH₀_map⟩ := exists_lift_polynomial_quotient P₀ H_D
  have hD_poly_eq :
      Polynomial.C t * (P_poly * Q₀).map mkP = Polynomial.C s * (H₀ * T_poly).map mkP := by
    apply Polynomial.map_injective (algebraMap D L) (IsFractionRing.injective D L)
    simp only [Polynomial.map_mul, Polynomial.map_C]
    rw [hQ₀_map, hH₀_map, Polynomial.map_map, Polynomial.map_map]
    change Polynomial.C (algebraMap D L t) * (P_L * Q_D.map (algebraMap D L)) =
      Polynomial.C (algebraMap D L s) * (H_D.map (algebraMap D L) * T_L)
    calc
      Polynomial.C (algebraMap D L t) * (P_L * Q_D.map (algebraMap D L))
        = Polynomial.C (algebraMap D L t) * P_L * (Polynomial.C (algebraMap D L s) * Q_L) := by
            rw [← hQ_D_eq]; ring
      _ = Polynomial.C (algebraMap D L s) * (Polynomial.C (algebraMap D L t) * H_L) *
            (G * Q_L) := by
            rw [hH_L]; ring
      _ = Polynomial.C (algebraMap D L s) * (H_D.map (algebraMap D L) * T_L) := by
            rw [← hH_D_eq, ← hQ_L]; ring
  have hQ₀_notMem : ∃ i : ℕ, Q₀.coeff i ∉ P₀ := by
    by_contra hcon
    push Not at hcon
    apply hQ_D_ne
    ext i
    rw [← hQ₀_map, Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcon i)
  refine ⟨t₀, s₀, Q₀, H₀, ht₀_notMem, (hQ₀_deg.trans hQ_D_deg).trans_lt hQ_L_deg, hQ₀_notMem, ?_⟩
  intro i
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := congrArg (fun F ↦ F.coeff i) hD_poly_eq
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    map_sub, map_mul, hs₀, ht₀, sub_eq_zero] using h

/-- If `T` is a regular chain over a field `k` with maximum-variable element `tMax` (`mainVar tMax =
some v`) and `p` is regular modulo `satIdeal T`, then `varResultant v p tMax` is regular modulo
`satIdeal (T.erase tMax)`. -/
theorem isRegularMod_varResultant_of_isRegularMod {k : Type*} [Field k] {n : ℕ}
    [DecidableEq (MvPolynomial (Fin n) k)] {T : Finset (MvPolynomial (Fin n) k)}
    (hT : IsRegularChain T) {tMax : MvPolynomial (Fin n) k} (htMax : tMax ∈ T) {v : Fin n}
    (hv : mainVar tMax = some v) (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v)
    {p : MvPolynomial (Fin n) k} (hp : IsRegularMod p (satIdeal T)) :
    IsRegularMod (varResultant v p tMax) (satIdeal (T.erase tMax)) := by
  classical
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
    let T' := T.erase tMax
    have hv_notMem : ∀ s ∈ T', v ∉ s.vars := by
      intro s hs hvs
      change s ∈ T.erase tMax at hs
      rw [← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax] at hs
      exact ne_of_lt (vars_belowMvar_lt hs hvs) rfl
    obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
    let P_poly := finSuccEquiv' k v p
    let T_poly := finSuccEquiv' k v tMax
    let r₀ := P_poly.resultant T_poly
    have hres_eq : varResultant v p tMax = rename (Fin.succAbove v) r₀ :=
      varResultant_eq_rename_succAbove_finSuccEquiv' v p tMax
    rw [hres_eq, show T.erase tMax = T' from rfl, hT₀, isRegularMod_rename_succAbove_iff]
    by_contra hnot
    let c₀ := T_poly.leadingCoeff
    have hc₀_ren : rename (Fin.succAbove v) c₀ = init tMax :=
      rename_succAbove_leadingCoeff_finSuccEquiv' hv
    have hreg_T' :
        IsRegularMod (init tMax) (satIdeal (T₀.image (rename (Fin.succAbove v)))) := by
      rw [← hT₀, show T' = T.erase tMax from rfl,
        ← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
      exact (isRegularChain_iff.mp hT).2 tMax htMax v hv
    have hc₀_reg : IsRegularMod c₀ (satIdeal T₀) := by
      rw [← isRegularMod_rename_succAbove_iff (v := v), hc₀_ren]
      exact hreg_T'
    obtain ⟨q₀, hq₀_notMem, hP₀_prime, hrq₀⟩ :=
      exists_isPrime_colon_of_not_isRegularMod hc₀_reg.ne_top hnot
    let P₀ := (satIdeal T₀).colon {q₀}
    have hr₀_mem : r₀ ∈ P₀ := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact hrq₀
    have hc₀_notMem : c₀ ∉ P₀ := by
      intro hc
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hc
      exact hq₀_notMem (hc₀_reg.mem_of_mul_mem hc)
    have hT_deg_pos : 0 < T_poly.natDegree := by
      rw [natDegree_finSuccEquiv']
      exact degVar_pos_of_mainVar_eq_some hv
    obtain ⟨t₀, s₀, Q₀, H₀, ht₀_notMem, hQ₀_deg, ⟨i₀, hi₀_notMem⟩, hdiff_P₀⟩ :=
      exists_lift_syzygy_of_resultant_mem_prime hP₀_prime hT_deg_pos hc₀_notMem hr₀_mem
    have hdiff_sat : ∀ i : ℕ,
        (Polynomial.C (q₀ * t₀) * (P_poly * Q₀) -
          Polynomial.C (q₀ * s₀) * (H₀ * T_poly)).coeff i ∈ satIdeal T₀ := by
      intro i
      have hi := hdiff_P₀ i
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hi
      have hcoeff : (Polynomial.C (q₀ * t₀) * (P_poly * Q₀) -
          Polynomial.C (q₀ * s₀) * (H₀ * T_poly)).coeff i =
          q₀ * (Polynomial.C t₀ * (P_poly * Q₀) - Polynomial.C s₀ * (H₀ * T_poly)).coeff i := by
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        ring
      rw [hcoeff]
      exact hi
    let q_lift := (finSuccEquiv' k v).symm (Polynomial.C (q₀ * t₀) * Q₀)
    let h_lift := (finSuccEquiv' k v).symm (Polynomial.C (q₀ * s₀) * H₀)
    have hmem_T' : p * q_lift - h_lift * tMax ∈ satIdeal T' := by
      rw [hT₀, mem_satIdeal_image_rename_succAbove_iff]
      intro i
      have heq' : finSuccEquiv' k v (p * q_lift - h_lift * tMax) =
          Polynomial.C (q₀ * t₀) * (P_poly * Q₀) - Polynomial.C (q₀ * s₀) * (H₀ * T_poly) := by
        simp only [map_sub, map_mul, q_lift, h_lift, AlgEquiv.apply_symm_apply, P_poly, T_poly]
        ring
      rw [heq']
      exact hdiff_sat i
    have hpq_T : p * q_lift ∈ satIdeal T := by
      have h1 : p * q_lift - h_lift * tMax ∈ satIdeal T :=
        satIdeal_mono_of_subset (Finset.erase_subset tMax T) hmem_T'
      have h2 : h_lift * tMax ∈ satIdeal T :=
        Ideal.mul_mem_left _ _ (span_le_satIdeal T (Ideal.subset_span htMax))
      have h3 : p * q_lift = (p * q_lift - h_lift * tMax) + h_lift * tMax := by ring
      rw [h3]
      exact Ideal.add_mem _ h1 h2
    have hq_T : q_lift ∈ satIdeal (insert tMax (T₀.image (rename (Fin.succAbove v)))) := by
      rw [← hT₀, Finset.insert_erase htMax]
      exact hp.mem_of_mul_mem hpq_T
    have hq_deg : (finSuccEquiv' k v q_lift).natDegree < degVar v tMax := by
      simp only [q_lift, AlgEquiv.apply_symm_apply]
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      rwa [← natDegree_finSuccEquiv']
    have hq_T' := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt hv hreg_T' hq_T hq_deg
    rw [mem_satIdeal_image_rename_succAbove_iff] at hq_T'
    have hi₀ := hq_T' i₀
    simp only [q_lift, AlgEquiv.apply_symm_apply, Polynomial.coeff_C_mul, mul_assoc] at hi₀
    have hmem_P₀ : t₀ * Q₀.coeff i₀ ∈ P₀ := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hi₀
    exact hi₀_notMem ((hP₀_prime.mem_or_mem hmem_P₀).resolve_left ht₀_notMem)

private lemma iteratedResultant_ne_zero_of_isRegularMod_aux {k : Type*} [Field k] {n : ℕ} :
    ∀ (c : ℕ) (T : Finset (MvPolynomial (Fin n) k)) (p : MvPolynomial (Fin n) k),
      T.card ≤ c → IsRegularChain T → IsRegularMod p (satIdeal T) →
      iteratedResultant p T ≠ 0 := by
  intro c
  induction c with
  | zero =>
    intro T p hcard _ hp
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [iteratedResultant_empty]
    intro h0
    rw [h0] at hp
    exact isRegularMod_zero_iff _ hp
  | succ c ih =>
    intro T p hcard hRC hp
    classical
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, v, hv, hmax⟩ := hRC.isTriangularSet.exists_max_mvar hne
      rw [iteratedResultant_eq_of_max p hRC.isTriangularSet htMax hv hmax]
      have hcard' : (T.erase tMax).card ≤ c := by
        have hlt := Finset.card_erase_lt_of_mem htMax
        omega
      exact ih (T.erase tMax) (varResultant v p tMax) hcard' (hRC.erase_max htMax hv hmax)
        (isRegularMod_varResultant_of_isRegularMod hRC htMax hv hmax hp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, iteratedResultant_empty]
      intro h0
      rw [h0] at hp
      exact isRegularMod_zero_iff _ hp

/-- For a regular chain `T` over a field `k` and a polynomial `p` regular modulo `satIdeal T`, the
iterated resultant `iteratedResultant p T` is nonzero. -/
theorem iteratedResultant_ne_zero_of_isRegularMod {k : Type*} [Field k] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) k)} (hT : IsRegularChain T)
    {p : MvPolynomial (Fin n) k} (hp : IsRegularMod p (satIdeal T)) :
    iteratedResultant p T ≠ 0 :=
  iteratedResultant_ne_zero_of_isRegularMod_aux T.card T p le_rfl hT hp

/-- For a regular chain `T` over a field `k` and a polynomial `p` regular modulo `satIdeal T`,
`iteratedResultant p T ∉ satIdeal T`. -/
theorem iteratedResultant_notMem_satIdeal_of_isRegularMod {k : Type*} [Field k] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) k)} (hT : IsRegularChain T)
    {p : MvPolynomial (Fin n) k} (hp : IsRegularMod p (satIdeal T)) :
    iteratedResultant p T ∉ satIdeal T :=
  notMem_satIdeal_of_vars_disjoint_mvar hT (iteratedResultant_ne_zero_of_isRegularMod hT hp)
    fun _ ht _ hv ↦ notMem_vars_iteratedResultant_of_mainVar_eq_some p ht hv

private lemma vars_pow_subset {R σ : Type*} [CommSemiring R] (p : MvPolynomial σ R) (e : ℕ) :
    (p ^ e).vars ⊆ p.vars := by
  classical
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    exact (vars_mul _ _).trans (Finset.union_subset ih Finset.Subset.rfl)

private lemma iteratedResultant_mainDeriv_pow_mem_ideal_span_aux {k : Type*} [Field k] [CharZero k]
    {n : ℕ} :
    ∀ (c : ℕ) (S : Finset (MvPolynomial (Fin n) k)) (t : MvPolynomial (Fin n) k)
      {v : Fin n} (e : ℕ),
      S.card ≤ c → IsTriangularSet S → t ∈ S → mainVar t = some v → 1 ≤ e →
      iteratedResultant (mainDeriv t ^ e) S ∈
        Ideal.span (insert (init t) (S : Set (MvPolynomial (Fin n) k))) := by
  intro c
  induction c with
  | zero =>
    intro S t v e hcard _ ht _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact absurd ht (Finset.notMem_empty _)
  | succ c ih =>
    intro S t v e hcard hS ht hv he
    classical
    obtain ⟨tMax, htMax, w, hw, hmax⟩ := hS.exists_max_mvar ⟨t, ht⟩
    rw [iteratedResultant_eq_of_max (mainDeriv t ^ e) hS htMax hw hmax]
    have hvw : v ≤ w := hmax t ht v hv
    rcases eq_or_lt_of_le hvw with rfl | hlt
    · have htt : t = tMax := (isTriangularSet_iff.mp hS).2 ht htMax (hv.trans hw.symm)
      subst htt
      have hres_eq : varResultant v (mainDeriv t ^ e) t = varResultant v (mainDeriv t) t ^ e :=
        varResultant_pow_left (mainDeriv t) t (degVar_pos_of_mainVar_eq_some hv) e
      have hdvd : init t ∣ varResultant v (mainDeriv t ^ e) t := by
        rw [hres_eq]
        obtain ⟨u, hu⟩ := init_dvd_varResultant_mainDeriv hv
        obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
        refine ⟨u * varResultant v (mainDeriv t) t ^ e', ?_⟩
        rw [pow_succ', hu]
        ring
      have hmem_span : varResultant v (mainDeriv t ^ e) t ∈
          Ideal.span (insert (init t) (S : Set (MvPolynomial (Fin n) k))) := by
        obtain ⟨u, hu⟩ := hdvd
        rw [hu, mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      have hiter := iteratedResultant_mem_ideal_span
        (varResultant v (mainDeriv t ^ e) t) (S.erase t)
      have hle : Ideal.span (insert (varResultant v (mainDeriv t ^ e) t)
          ((S.erase t : Finset _) : Set _)) ≤
          Ideal.span (insert (init t) (S : Set _)) := by
        refine Ideal.span_le.mpr ?_
        rintro q (rfl | hq)
        · exact hmem_span
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Finset.erase_subset _ _ hq))
      exact hle hiter
    · have hne : t ≠ tMax := by
        rintro rfl
        rw [hv] at hw
        exact absurd (Option.some.inj hw) (ne_of_lt hlt)
      have hw_notMem : w ∉ (mainDeriv t ^ e).vars := by
        intro hwm
        have h1 := vars_mainDeriv_subset t (vars_pow_subset (mainDeriv t) e hwm)
        exact absurd hlt (not_lt_of_ge (le_of_mem_vars_of_mainVar_eq_some hv h1))
      rw [varResultant_eq_pow_of_notMem_vars hw_notMem, ← pow_mul]
      have hcard' : (S.erase tMax).card ≤ c := by
        have hlt_c := Finset.card_erase_lt_of_mem htMax
        omega
      have he' : 1 ≤ e * degVar w tMax :=
        Nat.mul_pos he (degVar_pos_of_mainVar_eq_some hw)
      have hih := ih (S.erase tMax) t (e * degVar w tMax) hcard'
        (isTriangularSet_erase hS tMax) (Finset.mem_erase.mpr ⟨hne, ht⟩) hv he'
      have hle : Ideal.span (insert (init t) ((S.erase tMax : Finset _) : Set _)) ≤
          Ideal.span (insert (init t) (S : Set _)) := by
        refine Ideal.span_mono ?_
        rintro q (rfl | hq)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Finset.erase_subset _ _ hq)
      exact hle hih

/-- Over a field `k` of characteristic zero, for any triangular set `T` and any `t ∈ T`, the
iterated resultant `iteratedResultant (mainDeriv t) T` belongs to the ideal generated by `init t`
and `T`. -/
theorem iteratedResultant_mainDeriv_mem_ideal_span_insert_init {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {T : Finset (MvPolynomial (Fin n) k)} (hT : IsTriangularSet T)
    {t : MvPolynomial (Fin n) k} (ht : t ∈ T) :
    iteratedResultant (mainDeriv t) T ∈
      Ideal.span (insert (init t) (T : Set (MvPolynomial (Fin n) k))) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hT).1 t ht)
  simpa using iteratedResultant_mainDeriv_pow_mem_ideal_span_aux T.card T t 1 le_rfl hT ht hv le_rfl

private lemma iteratedResultant_init_dvd_mainDeriv_pow_aux {k : Type*} [Field k] [CharZero k]
    {n : ℕ} :
    ∀ (c : ℕ) (S : Finset (MvPolynomial (Fin n) k)) (t : MvPolynomial (Fin n) k)
      {v : Fin n} (e : ℕ),
      S.card ≤ c → IsTriangularSet S → t ∈ S → mainVar t = some v → 1 ≤ e →
      iteratedResultant (init t) (belowMvar S v) ∣ iteratedResultant (mainDeriv t ^ e) S := by
  intro c
  induction c with
  | zero =>
    intro S t v e hcard _ ht _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact absurd ht (Finset.notMem_empty _)
  | succ c ih =>
    intro S t v e hcard hS ht hv he
    classical
    obtain ⟨tMax, htMax, w, hw, hmax⟩ := hS.exists_max_mvar ⟨t, ht⟩
    rw [iteratedResultant_eq_of_max (mainDeriv t ^ e) hS htMax hw hmax]
    have hvw : v ≤ w := hmax t ht v hv
    rcases eq_or_lt_of_le hvw with rfl | hlt
    · have htt : t = tMax := (isTriangularSet_iff.mp hS).2 ht htMax (hv.trans hw.symm)
      subst htt
      have hres_eq : varResultant v (mainDeriv t ^ e) t = varResultant v (mainDeriv t) t ^ e :=
        varResultant_pow_left (mainDeriv t) t (degVar_pos_of_mainVar_eq_some hv) e
      have hdvd : init t ∣ varResultant v (mainDeriv t ^ e) t := by
        rw [hres_eq]
        obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
        exact dvd_trans (init_dvd_varResultant_mainDeriv hv) (dvd_pow_self _ (Nat.succ_ne_zero e'))
      rw [hS.belowMvar_eq_erase ht hv hmax]
      exact iteratedResultant_dvd_of_dvd (isTriangularSet_erase hS t) hdvd
    · have hne : t ≠ tMax := by
        rintro rfl
        rw [hv] at hw
        exact absurd (Option.some.inj hw) (ne_of_lt hlt)
      have hw_notMem : w ∉ (mainDeriv t ^ e).vars := by
        intro hwm
        have h1 := vars_mainDeriv_subset t (vars_pow_subset (mainDeriv t) e hwm)
        exact absurd hlt (not_lt_of_ge (le_of_mem_vars_of_mainVar_eq_some hv h1))
      rw [varResultant_eq_pow_of_notMem_vars hw_notMem, ← pow_mul]
      have hbelow_eq : belowMvar (S.erase tMax) v = belowMvar S v := by
        ext s
        simp only [mem_belowMvar_iff, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, hs⟩, hu⟩ ↦ ⟨hs, hu⟩, fun ⟨hs, u, huv, hsu⟩ ↦ ⟨⟨?_, hs⟩, u, huv, hsu⟩⟩
        rintro rfl
        rw [hw] at hsu
        exact absurd (Option.some.inj hsu ▸ huv) (not_lt_of_gt hlt)
      have hcard' : (S.erase tMax).card ≤ c := by
        have hlt_c := Finset.card_erase_lt_of_mem htMax
        omega
      have he' : 1 ≤ e * degVar w tMax :=
        Nat.mul_pos he (degVar_pos_of_mainVar_eq_some hw)
      have hih := ih (S.erase tMax) t (e * degVar w tMax) hcard'
        (isTriangularSet_erase hS tMax) (Finset.mem_erase.mpr ⟨hne, ht⟩) hv he'
      rwa [hbelow_eq] at hih

/-- Over a field `k` of characteristic zero, for any triangular set `T` and any `t ∈ T` with
main variable `v`, `iteratedResultant (init t) (belowMvar T v)` divides
`iteratedResultant (mainDeriv t) T`. -/
theorem iteratedResultant_init_dvd_iteratedResultant_mainDeriv {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {T : Finset (MvPolynomial (Fin n) k)} (hT : IsTriangularSet T)
    {t : MvPolynomial (Fin n) k} (ht : t ∈ T) {v : Fin n} (hv : mainVar t = some v) :
    iteratedResultant (init t) (belowMvar T v) ∣ iteratedResultant (mainDeriv t) T := by
  simpa using
    iteratedResultant_init_dvd_mainDeriv_pow_aux T.card T t 1 le_rfl hT ht hv le_rfl

end ResultantRegularity

/-! ### 3. Regular systems, squarefree chains, and squarefree regular systems -/

section RegularSystemsAndSquarefree

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- A pair `(T, H)` of finite polynomial sets is a *regular system* if `T` is a regular chain and
every polynomial `h ∈ H` is regular modulo `satIdeal T`. -/
def IsRegularSystem (T H : Finset (MvPolynomial (Fin n) R)) : Prop :=
  IsRegularChain T ∧ ∀ h ∈ H, IsRegularMod h (satIdeal T)

/-- Definitional equality for `PaperLib.MvPolynomial.IsRegularSystem`. -/
theorem isRegularSystem_def (T H : Finset (MvPolynomial (Fin n) R)) :
    IsRegularSystem T H = (IsRegularChain T ∧ ∀ h ∈ H, IsRegularMod h (satIdeal T)) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsRegularSystem`. -/
theorem isRegularSystem_iff {T H : Finset (MvPolynomial (Fin n) R)} :
    IsRegularSystem T H ↔ IsRegularChain T ∧ ∀ h ∈ H, IsRegularMod h (satIdeal T) := by
  exact Iff.rfl

/-- `(T, ∅)` is a regular system iff `T` is a regular chain. -/
@[simp]
theorem isRegularSystem_empty_right (T : Finset (MvPolynomial (Fin n) R)) :
    IsRegularSystem T ∅ ↔ IsRegularChain T := by
  simp [isRegularSystem_def]

/-- Projection to `IsRegularChain T`. -/
theorem IsRegularSystem.isRegularChain {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsRegularSystem T H) : IsRegularChain T :=
  h.1

/-- Projection to `IsTriangularSet T`. -/
theorem IsRegularSystem.isTriangularSet {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsRegularSystem T H) : IsTriangularSet T :=
  h.1.isTriangularSet

/-- Projection to regularity of each `p ∈ H` modulo `satIdeal T`. -/
theorem IsRegularSystem.isRegularMod {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsRegularSystem T H) {p : MvPolynomial (Fin n) R} (hp : p ∈ H) :
    IsRegularMod p (satIdeal T) :=
  h.2 p hp

/-- Restricting the inequation set `H` preserves `IsRegularSystem`. -/
theorem IsRegularSystem.subset_right {T H₁ H₂ : Finset (MvPolynomial (Fin n) R)}
    (h : IsRegularSystem T H₂) (hH : H₁ ⊆ H₂) : IsRegularSystem T H₁ :=
  ⟨h.1, fun p hp ↦ h.2 p (hH hp)⟩

/-- Lifting a regular system along `Fin.succAbove v` yields a regular system. -/
theorem IsRegularSystem.rename_succAbove {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ H₀ : Finset (MvPolynomial (Fin m) R)} (h : IsRegularSystem T₀ H₀) (v : Fin (m + 1)) :
    IsRegularSystem (T₀.image (rename (Fin.succAbove v)))
      (H₀.image (rename (Fin.succAbove v))) := by
  refine ⟨h.isRegularChain.rename_succAbove v, fun p hp ↦ ?_⟩
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
  exact isRegularMod_rename_succAbove_iff.mpr (h.2 p₀ hp₀)

/-- Lifting a regular system along `Fin.castSucc` yields a regular system. -/
theorem IsRegularSystem.rename_castSucc {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ H₀ : Finset (MvPolynomial (Fin m) R)} (h : IsRegularSystem T₀ H₀) :
    IsRegularSystem (T₀.image (rename Fin.castSucc)) (H₀.image (rename Fin.castSucc)) := by
  simpa only [Fin.succAbove_last] using h.rename_succAbove (Fin.last m)

/-- A finite set `T ⊆ MvPolynomial (Fin n) R` is a *squarefree chain* if `T` is a regular chain
and `mainDeriv t` is regular modulo `satIdeal T` for every `t ∈ T`. -/
def IsSquarefreeChain (T : Finset (MvPolynomial (Fin n) R)) : Prop :=
  IsRegularChain T ∧ ∀ t ∈ T, IsRegularMod (mainDeriv t) (satIdeal T)

/-- Definitional equality for `PaperLib.MvPolynomial.IsSquarefreeChain`. -/
theorem isSquarefreeChain_def (T : Finset (MvPolynomial (Fin n) R)) :
    IsSquarefreeChain T =
      (IsRegularChain T ∧ ∀ t ∈ T, IsRegularMod (mainDeriv t) (satIdeal T)) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsSquarefreeChain`. -/
theorem isSquarefreeChain_iff {T : Finset (MvPolynomial (Fin n) R)} :
    IsSquarefreeChain T ↔ IsRegularChain T ∧ ∀ t ∈ T, IsRegularMod (mainDeriv t) (satIdeal T) := by
  exact Iff.rfl

/-- The empty finset is a squarefree chain. -/
@[simp]
theorem isSquarefreeChain_empty : IsSquarefreeChain (∅ : Finset (MvPolynomial (Fin n) R)) :=
  ⟨isRegularChain_empty, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Projection from `IsSquarefreeChain T` to `IsRegularChain T`. -/
theorem IsSquarefreeChain.isRegularChain {T : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeChain T) : IsRegularChain T :=
  h.1

/-- Projection from `IsSquarefreeChain T` to `IsTriangularSet T`. -/
theorem IsSquarefreeChain.isTriangularSet {T : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeChain T) : IsTriangularSet T :=
  h.1.isTriangularSet

/-- Projection to regularity of `mainDeriv t` modulo `satIdeal T`. -/
theorem IsSquarefreeChain.isRegularMod_mainDeriv {T : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeChain T) {t : MvPolynomial (Fin n) R} (ht : t ∈ T) :
    IsRegularMod (mainDeriv t) (satIdeal T) :=
  h.2 t ht

/-- Lifting a polynomial family along `Fin.succAbove v` preserves and reflects
`IsSquarefreeChain`. -/
theorem isSquarefreeChain_image_rename_succAbove_iff {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)] {v : Fin (m + 1)}
    {T₀ : Finset (MvPolynomial (Fin m) R)} :
    IsSquarefreeChain (T₀.image (rename (Fin.succAbove v))) ↔ IsSquarefreeChain T₀ := by
  let f : Fin m → Fin (m + 1) := Fin.succAbove v
  have hf : StrictMono f := Fin.strictMono_succAbove v
  rw [isSquarefreeChain_iff, isSquarefreeChain_iff, isRegularChain_image_rename_succAbove_iff]
  refine and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h s hs ↦ ?_⟩
  · have hreg := h (rename f t) (Finset.mem_image_of_mem _ ht)
    rwa [mainDeriv_rename_of_strictMono hf t, isRegularMod_rename_succAbove_iff] at hreg
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [mainDeriv_rename_of_strictMono hf t]
    exact isRegularMod_rename_succAbove_iff.mpr (h t ht)

/-- Lifting a squarefree chain along `Fin.succAbove v` yields a squarefree chain. -/
theorem IsSquarefreeChain.rename_succAbove {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ : Finset (MvPolynomial (Fin m) R)} (h : IsSquarefreeChain T₀) (v : Fin (m + 1)) :
    IsSquarefreeChain (T₀.image (rename (Fin.succAbove v))) :=
  isSquarefreeChain_image_rename_succAbove_iff.mpr h

/-- Lifting a squarefree chain along `Fin.castSucc` yields a squarefree chain. -/
theorem IsSquarefreeChain.rename_castSucc {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ : Finset (MvPolynomial (Fin m) R)} (h : IsSquarefreeChain T₀) :
    IsSquarefreeChain (T₀.image (rename Fin.castSucc)) := by
  simpa only [Fin.succAbove_last] using h.rename_succAbove (Fin.last m)

/-- A pair `(T, H)` is a *squarefree regular system* if `T` is a squarefree chain and
`(T, H)` is a regular system. -/
def IsSquarefreeRegularSystem (T H : Finset (MvPolynomial (Fin n) R)) : Prop :=
  IsSquarefreeChain T ∧ IsRegularSystem T H

/-- Definitional equality for `PaperLib.MvPolynomial.IsSquarefreeRegularSystem`. -/
theorem isSquarefreeRegularSystem_def (T H : Finset (MvPolynomial (Fin n) R)) :
    IsSquarefreeRegularSystem T H = (IsSquarefreeChain T ∧ IsRegularSystem T H) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsSquarefreeRegularSystem`. -/
theorem isSquarefreeRegularSystem_iff {T H : Finset (MvPolynomial (Fin n) R)} :
    IsSquarefreeRegularSystem T H ↔ IsSquarefreeChain T ∧ IsRegularSystem T H := by
  exact Iff.rfl

/-- `(T, ∅)` is a squarefree regular system iff `T` is a squarefree chain. -/
@[simp]
theorem isSquarefreeRegularSystem_empty_right (T : Finset (MvPolynomial (Fin n) R)) :
    IsSquarefreeRegularSystem T ∅ ↔ IsSquarefreeChain T := by
  simp only [isSquarefreeRegularSystem_def, isRegularSystem_empty_right, and_iff_left_iff_imp]
  exact IsSquarefreeChain.isRegularChain

/-- Projection to `IsSquarefreeChain T`. -/
theorem IsSquarefreeRegularSystem.isSquarefreeChain {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeRegularSystem T H) : IsSquarefreeChain T :=
  h.1

/-- Projection to `IsRegularSystem T H`. -/
theorem IsSquarefreeRegularSystem.isRegularSystem {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeRegularSystem T H) : IsRegularSystem T H :=
  h.2

/-- Projection to `IsRegularChain T`. -/
theorem IsSquarefreeRegularSystem.isRegularChain {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeRegularSystem T H) : IsRegularChain T :=
  h.1.isRegularChain

/-- Projection to regularity of each `p ∈ H` modulo `satIdeal T`. -/
theorem IsSquarefreeRegularSystem.isRegularMod {T H : Finset (MvPolynomial (Fin n) R)}
    (h : IsSquarefreeRegularSystem T H) {p : MvPolynomial (Fin n) R} (hp : p ∈ H) :
    IsRegularMod p (satIdeal T) :=
  h.2.isRegularMod hp

/-- Lifting a squarefree regular system along `Fin.succAbove v` yields a squarefree regular
system. -/
theorem IsSquarefreeRegularSystem.rename_succAbove {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ H₀ : Finset (MvPolynomial (Fin m) R)} (h : IsSquarefreeRegularSystem T₀ H₀)
    (v : Fin (m + 1)) :
    IsSquarefreeRegularSystem (T₀.image (rename (Fin.succAbove v)))
      (H₀.image (rename (Fin.succAbove v))) :=
  ⟨h.isSquarefreeChain.rename_succAbove v, h.isRegularSystem.rename_succAbove v⟩

/-- Lifting a squarefree regular system along `Fin.castSucc` yields a squarefree regular
system. -/
theorem IsSquarefreeRegularSystem.rename_castSucc {m : ℕ}
    [DecidableEq (MvPolynomial (Fin (m + 1)) R)]
    {T₀ H₀ : Finset (MvPolynomial (Fin m) R)} (h : IsSquarefreeRegularSystem T₀ H₀) :
    IsSquarefreeRegularSystem (T₀.image (rename Fin.castSucc))
      (H₀.image (rename Fin.castSucc)) := by
  simpa only [Fin.succAbove_last] using h.rename_succAbove (Fin.last m)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- Taking `belowMvar T v` of a squarefree chain yields a squarefree chain. -/
theorem IsSquarefreeChain.belowMvar {T : Finset (MvPolynomial (Fin n) R)}
    (hT : IsSquarefreeChain T) (v : Fin n) : IsSquarefreeChain (belowMvar T v) := by
  refine ⟨hT.isRegularChain.belowMvar v, fun t ht ↦ ?_⟩
  have htT : t ∈ T := belowMvar_subset T v ht
  have hr : ∀ s ∈ T, ∀ w : Fin n, mainVar s = some w → v ≤ w → w ∉ (mainDeriv t).vars := by
    intro s _ w _ hvw hw_mem
    have hlt := vars_belowMvar_lt ht (vars_mainDeriv_subset t hw_mem)
    exact absurd (lt_of_le_of_lt hvw hlt) (lt_irrefl v)
  exact (hT.isRegularChain.isRegularMod_belowMvar_iff v hr).mpr (hT.2 t htT)

/-- Erasing the element of maximum main variable from a squarefree chain yields a squarefree
chain. -/
theorem IsSquarefreeChain.erase_max [DecidableEq (MvPolynomial (Fin n) R)]
    {T : Finset (MvPolynomial (Fin n) R)} (hT : IsSquarefreeChain T)
    {tMax : MvPolynomial (Fin n) R} (htMax : tMax ∈ T) {v : Fin n} (hv : mainVar tMax = some v)
    (hmax : ∀ t ∈ T, ∀ w : Fin n, mainVar t = some w → w ≤ v) :
    IsSquarefreeChain (T.erase tMax) := by
  rw [← hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax]
  exact hT.belowMvar v

end CommRing

section Field

variable {k : Type*} [Field k] {n : ℕ}

/-- For any regular system `(T, H)` over a field `k`, every inequation `p ∈ H` has nonzero
iterated resultant modulo `T`. -/
theorem IsRegularSystem.iteratedResultant_ne_zero {T H : Finset (MvPolynomial (Fin n) k)}
    (h : IsRegularSystem T H) {p : MvPolynomial (Fin n) k} (hp : p ∈ H) :
    iteratedResultant p T ≠ 0 :=
  iteratedResultant_ne_zero_of_isRegularMod h.isRegularChain (h.isRegularMod hp)

/-- Over an algebraically closed extension `K` of a field `k`, any regular system `(T, H)` has a
point in `quasiComponent K T` at which every `p ∈ H` is nonzero. -/
theorem IsRegularSystem.exists_mem_quasiComponent_ne_zero {K : Type*} [Field K] [Algebra k K]
    [IsAlgClosed K] {T H : Finset (MvPolynomial (Fin n) k)} (h : IsRegularSystem T H) :
    ∃ x ∈ quasiComponent K T, ∀ p ∈ H, aeval x p ≠ 0 := by
  let P : MvPolynomial (Fin n) k := ∏ p ∈ H, p
  have hP_reg : IsRegularMod P (satIdeal T) :=
    (isRegularMod_prod_iff H id (satIdeal T)).mpr ⟨h.isRegularChain.satIdeal_ne_top, h.2⟩
  have hP_not_van : P ∉ vanishingIdeal k (quasiComponent K T) := by
    rw [vanishingIdeal_quasiComponent_eq_radical_satIdeal]
    rintro ⟨m, hm⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero] at hm
      exact hP_reg.ne_top ((Ideal.eq_top_iff_one _).mpr hm)
    · exact ((isRegularMod_pow_iff hm0).mpr hP_reg).notMem hm
  have hex : ∃ x ∈ quasiComponent K T, aeval x P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP_not_van (mem_vanishingIdeal_iff.mpr hcon)
  obtain ⟨x, hx, hxP⟩ := hex
  refine ⟨x, hx, fun p hp hpx ↦ hxP ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hp hpx

/-- For any squarefree chain `T` over a field `k` and `t ∈ T`, `iteratedResultant (mainDeriv t) T`
is nonzero. -/
theorem IsSquarefreeChain.iteratedResultant_mainDeriv_ne_zero {T : Finset (MvPolynomial (Fin n) k)}
    (hT : IsSquarefreeChain T) {t : MvPolynomial (Fin n) k} (ht : t ∈ T) :
    iteratedResultant (mainDeriv t) T ≠ 0 :=
  iteratedResultant_ne_zero_of_isRegularMod hT.isRegularChain (hT.2 t ht)

/-- Over a field of characteristic zero, a regular chain `T` is squarefree iff
`varResultant v (mainDeriv t) t` is regular modulo `satIdeal (belowMvar T v)` for every `t ∈ T`
with main variable `v`. -/
theorem isSquarefreeChain_iff_varResultant [CharZero k]
    {T : Finset (MvPolynomial (Fin n) k)} :
    IsSquarefreeChain T ↔
      IsRegularChain T ∧
        ∀ t ∈ T, ∀ v : Fin n, mainVar t = some v →
          IsRegularMod (varResultant v (mainDeriv t) t) (satIdeal (belowMvar T v)) := by
  classical
  have hle_slice : ∀ {T : Finset (MvPolynomial (Fin n) k)} (hRC : IsRegularChain T)
      {t : MvPolynomial (Fin n) k} (ht : t ∈ T) {v : Fin n} (hv : mainVar t = some v)
      {r : MvPolynomial (Fin n) k} (hr : ∀ j ∈ r.vars, j ≤ v),
      IsRegularChain (insert t (belowMvar T v)) ∧
        (IsRegularMod r (satIdeal (insert t (belowMvar T v))) ↔ IsRegularMod r (satIdeal T)) := by
    intro T hRC t ht v hv r hr
    let T_le := T.filter fun s ↦ ∃ w ≤ v, mainVar s = some w
    have hT_le_eq : T_le = insert t (belowMvar T v) := by
      ext s
      simp only [T_le, Finset.mem_filter, Finset.mem_insert, mem_belowMvar_iff]
      constructor
      · rintro ⟨hsT, w, hwv, hsw⟩
        rcases eq_or_lt_of_le hwv with rfl | hlt
        · exact Or.inl ((isTriangularSet_iff.mp hRC.isTriangularSet).2 hsT ht (hsw.trans hv.symm))
        · exact Or.inr ⟨hsT, w, hlt, hsw⟩
      · rintro (rfl | ⟨hsT, w, hwv, hsw⟩)
        · exact ⟨ht, v, le_rfl, hv⟩
        · exact ⟨hsT, w, hwv.le, hsw⟩
    have hT_le_rc : IsRegularChain (insert t (belowMvar T v)) := by
      refine (hRC.belowMvar v).insert_gt hv ?_ ((isRegularChain_iff.mp hRC).2 t ht v hv)
      intro s hs w hsw
      obtain ⟨_, u, huv, hsu⟩ := mem_belowMvar_iff.mp hs
      exact (Option.some.inj (hsw.symm.trans hsu)) ▸ huv
    refine ⟨hT_le_rc, ?_⟩
    have hfilt : T_le = T.filter fun s ↦ ∃ w, w ≤ v ∧ mainVar s = some w := rfl
    rw [← hT_le_eq, hfilt]
    exact hRC.isRegularMod_filter_downward_iff (· ≤ v) (fun _ _ hab hbv ↦ le_trans hab hbv)
      fun s _ w _ hnot hwm ↦ hnot (hr w hwm)
  refine ⟨fun h ↦ ⟨h.1, fun t ht v hv ↦ ?_⟩, fun ⟨hRC, hres⟩ ↦ ⟨hRC, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hT_le_rc, hmod_eq⟩ := hle_slice h.1 ht hv
      (fun j hj ↦ le_of_mem_vars_of_mainVar_eq_some hv (vars_mainDeriv_subset t hj))
    have hmd_le : IsRegularMod (mainDeriv t) (satIdeal (insert t (belowMvar T v))) :=
      hmod_eq.mpr (h.2 t ht)
    have hmax_le : ∀ s ∈ insert t (belowMvar T v), ∀ w : Fin n, mainVar s = some w → w ≤ v := by
      intro s hs w hsw
      rcases Finset.mem_insert.mp hs with rfl | hs_b
      · exact le_of_eq (Option.some.inj (hsw.symm.trans hv))
      · obtain ⟨_, u, huv, hsu⟩ := mem_belowMvar_iff.mp hs_b
        exact (Option.some.inj (hsw.symm.trans hsu) ▸ huv).le
    have hres_erase := isRegularMod_varResultant_of_isRegularMod hT_le_rc
      (Finset.mem_insert_self t _) hv hmax_le hmd_le
    have herase_eq : (insert t (belowMvar T v)).erase t = belowMvar T v := by
      refine Finset.erase_insert fun hmem ↦ ?_
      obtain ⟨_, u, huv, htu⟩ := mem_belowMvar_iff.mp hmem
      rw [hv] at htu
      exact ne_of_lt huv (Option.some.inj htu).symm
    rwa [herase_eq] at hres_erase
  · obtain ⟨v, hv⟩ :=
      Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hRC.isTriangularSet).1 t ht)
    obtain ⟨hT_le_rc, hmod_eq⟩ := hle_slice hRC ht hv
      (fun j hj ↦ le_of_mem_vars_of_mainVar_eq_some hv (vars_mainDeriv_subset t hj))
    rw [← hmod_eq]
    have hmax_le : ∀ s ∈ insert t (belowMvar T v), ∀ w : Fin n, mainVar s = some w → w ≤ v := by
      intro s hs w hsw
      rcases Finset.mem_insert.mp hs with rfl | hs_b
      · exact le_of_eq (Option.some.inj (hsw.symm.trans hv))
      · obtain ⟨_, u, huv, hsu⟩ := mem_belowMvar_iff.mp hs_b
        exact (Option.some.inj (hsw.symm.trans hsu) ▸ huv).le
    have herase_eq : (insert t (belowMvar T v)).erase t = belowMvar T v := by
      refine Finset.erase_insert fun hmem ↦ ?_
      obtain ⟨_, u, huv, htu⟩ := mem_belowMvar_iff.mp hmem
      rw [hv] at htu
      exact ne_of_lt huv (Option.some.inj htu).symm
    have hv_res : v ∉ (varResultant v (mainDeriv t) t).vars :=
      fun hvm ↦ Finset.notMem_erase v _ (vars_varResultant_subset v (mainDeriv t) t hvm)
    have hres_le : IsRegularMod (varResultant v (mainDeriv t) t)
        (satIdeal (insert t (belowMvar T v))) := by
      have heq :=
        hT_le_rc.isRegularMod_erase_max_iff (Finset.mem_insert_self t _) hv hmax_le hv_res
      rw [herase_eq] at heq
      exact heq.mp (hres t ht v hv)
    refine isRegularMod_iff.mpr ⟨fun hmem ↦ ?_, fun q hqmul ↦ ?_⟩
    · cases n with
      | zero => exact Fin.elim0 v
      | succ m =>
        have hv_notMem : ∀ s ∈ belowMvar T v, v ∉ s.vars := fun s hs hvs ↦
          ne_of_lt (vars_belowMvar_lt hs hvs) rfl
        obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
        have hreg_T' :
            IsRegularMod (init t) (satIdeal (T₀.image (rename (Fin.succAbove v)))) := by
          rw [← hT₀]
          exact (isRegularChain_iff.mp hRC).2 t ht v hv
        have hdeg_lt : (finSuccEquiv' k v (mainDeriv t)).natDegree < degVar v t := by
          rw [natDegree_finSuccEquiv', degVar_mainDeriv hv]
          have hp := degVar_pos_of_mainVar_eq_some hv
          omega
        have hdrop := mem_satIdeal_of_mem_satIdeal_insert_of_degVar_lt hv hreg_T'
          (by rwa [← hT₀]) hdeg_lt
        rw [mem_satIdeal_image_rename_succAbove_iff] at hdrop
        let F := finSuccEquiv' k v t
        have hderiv : finSuccEquiv' k v (mainDeriv t) = F.derivative := by
          rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hv, finSuccEquiv'_pderiv]
        have hF_deg : 0 < F.natDegree := by
          rw [natDegree_finSuccEquiv']
          exact degVar_pos_of_mainVar_eq_some hv
        have hlead_mem : F.derivative.leadingCoeff ∈ satIdeal T₀ := by
          rw [← hderiv]
          exact hdrop _
        rw [Polynomial.leadingCoeff_derivative,
          ← map_natCast (C : k →+* MvPolynomial (Fin m) k)] at hlead_mem
        have hc₀_mem : F.leadingCoeff ∈ satIdeal T₀ := by
          have h1 : (F.leadingCoeff * (C (F.natDegree : k) : MvPolynomial (Fin m) k)) *
              (C (F.natDegree : k)⁻¹ : MvPolynomial (Fin m) k) ∈ satIdeal T₀ :=
            Ideal.mul_mem_right _ _ hlead_mem
          rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hF_deg.ne'),
            map_one, mul_one] at h1
        have hinit_mem : init t ∈ satIdeal (belowMvar T v) := by
          rw [← rename_succAbove_leadingCoeff_finSuccEquiv' hv, hT₀,
            rename_succAbove_mem_satIdeal_iff]
          exact hc₀_mem
        exact ((isRegularChain_iff.mp hRC).2 t ht v hv).notMem hinit_mem
    · have hspan : varResultant v (mainDeriv t) t ∈
          Ideal.span ({mainDeriv t, t} : Set (MvPolynomial (Fin n) k)) :=
        varResultant_mem_ideal_span (Or.inr (Nat.ne_of_gt (degVar_pos_of_mainVar_eq_some hv)))
      rw [Ideal.mem_span_pair] at hspan
      obtain ⟨a, b, hab⟩ := hspan
      have hmul : varResultant v (mainDeriv t) t * q ∈
          satIdeal (insert t (belowMvar T v)) := by
        rw [← hab, add_mul, mul_assoc, mul_assoc]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hqmul)
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
            (span_le_satIdeal _ (Ideal.subset_span (Finset.mem_insert_self t _)))))
      exact hres_le.mem_of_mul_mem hmul

end Field

end RegularSystemsAndSquarefree

/-! ### 4. Radicality of saturated ideals of squarefree chains over characteristic zero -/

section RadicalSatIdeal

private lemma notMem_of_mem_minimalPrimes_of_isRegularMod {A : Type*} [CommRing A]
    [IsNoetherianRing A] {I₀ P₀ : Ideal A} (hP₀ : P₀ ∈ I₀.minimalPrimes)
    {r : A} (hr : r ∉ I₀ ∧ ∀ q, r * q ∈ I₀ → q ∈ I₀) : r ∉ P₀ := by
  have hcolon : I₀.colon {(1 : A)} = I₀ := by
    ext a
    simp [Submodule.mem_colon_singleton]
  have hP₀' : P₀ ∈ (I₀.colon {(1 : A)}).minimalPrimes := by rwa [hcolon]
  obtain ⟨y, hy⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hP₀'
  have hy_notMem : y ∉ I₀ := by
    intro hyI
    have h1 : (1 : A) ∈ P₀ := by
      rw [hy, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
      exact hyI
    exact hP₀.1.1.ne_top ((Ideal.eq_top_iff_one P₀).mpr h1)
  intro hrP
  rw [hy, Submodule.mem_colon_singleton, smul_eq_mul] at hrP
  exact hy_notMem (hr.2 y hrP)

/-- Over a field `k` of characteristic zero, the saturated ideal `satIdeal T` of any squarefree
chain `T` is radical. -/
theorem IsSquarefreeChain.isRadical_satIdeal {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {T : Finset (MvPolynomial (Fin n) k)} (hT : IsSquarefreeChain T) :
    (satIdeal T).IsRadical := by
  classical
  induction n with
  | zero =>
    have hT_empty : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨v, _⟩ :=
        Option.isSome_iff_exists.mp ((isTriangularSet_iff.mp hT.isTriangularSet).1 t ht)
      exact Fin.elim0 v
    subst hT_empty
    rw [satIdeal_empty]
    exact Ideal.isPrime_bot.isRadical
  | succ m ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨tMax, htMax, v, hv, hmax⟩ := hT.isTriangularSet.exists_max_mvar hne
      let T' := T.erase tMax
      have hbelow_eq : MvPolynomial.belowMvar T v = T' :=
        hT.isTriangularSet.belowMvar_eq_erase htMax hv hmax
      have hv_notMem : ∀ s ∈ T', v ∉ s.vars := fun s hs hvs ↦
        ne_of_lt (vars_belowMvar_lt (hbelow_eq ▸ hs) hvs) rfl
      obtain ⟨T₀, hT₀⟩ := exists_finset_image_rename_succAbove hv_notMem
      have hT'_sq : IsSquarefreeChain T' := hT.erase_max htMax hv hmax
      have hT₀_sq : IsSquarefreeChain T₀ :=
        isSquarefreeChain_image_rename_succAbove_iff.mp (hT₀ ▸ hT'_sq)
      have hI₀_rad : (satIdeal T₀).IsRadical := ih hT₀_sq
      let T_poly := finSuccEquiv' k v tMax
      let c₀ := T_poly.leadingCoeff
      let res₀ := T_poly.derivative.resultant T_poly
      have hc₀_ren : rename (Fin.succAbove v) c₀ = init tMax :=
        rename_succAbove_leadingCoeff_finSuccEquiv' hv
      have hc₀_reg : IsRegularMod c₀ (satIdeal T₀) := by
        rw [← isRegularMod_rename_succAbove_iff (v := v), hc₀_ren, ← hT₀, ← hbelow_eq]
        exact (isRegularChain_iff.mp hT.isRegularChain).2 tMax htMax v hv
      have hres₀_ren : rename (Fin.succAbove v) res₀ = varResultant v (mainDeriv tMax) tMax := by
        rw [varResultant_eq_rename_succAbove_finSuccEquiv',
          mainDeriv_eq_pderiv_of_mainVar_eq_some hv, finSuccEquiv'_pderiv]
      have hres₀_reg : IsRegularMod res₀ (satIdeal T₀) := by
        rw [← isRegularMod_rename_succAbove_iff (v := v), hres₀_ren, ← hT₀, ← hbelow_eq]
        exact (isSquarefreeChain_iff_varResultant.mp hT).2 tMax htMax v hv
      have hprod_reg : IsRegularMod (c₀ * initProd T₀) (satIdeal T₀) :=
        isRegularMod_mul_iff.mpr ⟨hc₀_reg, isRegularMod_initProd_satIdeal hc₀_reg.ne_top⟩
      have hT_deg_pos : 0 < T_poly.natDegree := by
        rw [natDegree_finSuccEquiv']
        exact degVar_pos_of_mainVar_eq_some hv
      have htMax_notMem : tMax ∉ T' := Finset.notMem_erase tMax T
      have hinit_eq : initProd T = rename (Fin.succAbove v) (c₀ * initProd T₀) := by
        rw [initProd_def, ← Finset.insert_erase htMax, Finset.prod_insert htMax_notMem,
          ← initProd_def, hT₀, initProd_image_rename_of_strictMono (Fin.strictMono_succAbove v),
          ← hc₀_ren, map_mul]
      rw [Ideal.isRadical_iff_pow_one_lt 2 one_lt_two]
      intro f hf2
      obtain ⟨e, U, Rem, hRem_deg, hdiv⟩ :=
        exists_pseudo_div_eq_mul_add (finSuccEquiv' k v f) T_poly hT_deg_pos
      let u := (finSuccEquiv' k v).symm U
      let rem := (finSuccEquiv' k v).symm Rem
      have hdiv_mv : init tMax ^ e * f = u * tMax + rem := by
        apply (finSuccEquiv' k v).injective
        rw [map_add, map_mul, map_mul, map_pow, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply, ← hc₀_ren, finSuccEquiv'_rename_succAbove, ← map_pow]
        exact hdiv
      have hrem2_sat : rem ^ 2 ∈ satIdeal T := by
        have hrem_eq : rem = init tMax ^ e * f - u * tMax := by linear_combination -hdiv_mv
        have hid : rem ^ 2 = (init tMax ^ e) ^ 2 * f ^ 2 +
            (-(2 * (init tMax ^ e * f) * u) + u ^ 2 * tMax) * tMax := by
          rw [hrem_eq]
          ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf2)
          (Ideal.mul_mem_left _ _ (span_le_satIdeal T (Ideal.subset_span htMax)))
      obtain ⟨M, hM⟩ := mem_satIdeal_iff.mp hrem2_sat
      have hspan_split : Ideal.span (T : Set _) =
          Ideal.span {tMax} ⊔ Ideal.span (T' : Set _) := by
        rw [← Finset.insert_erase htMax, Finset.coe_insert, Set.insert_eq, Ideal.span_union]
      rw [hspan_split, Submodule.mem_sup] at hM
      obtain ⟨u₁, hu₁, b, hb, hub⟩ := hM
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu₁
      rw [ha, mul_comm tMax a] at hub
      have hb_mem : ∀ i : ℕ, (finSuccEquiv' k v b).coeff i ∈ satIdeal T₀ := by
        have hb' : b ∈ satIdeal (T₀.image (rename (Fin.succAbove v))) :=
          hT₀ ▸ span_le_satIdeal T' hb
        exact mem_satIdeal_image_rename_succAbove_iff.mp hb'
      have heq_poly : Polynomial.C ((c₀ * initProd T₀) ^ M) * Rem ^ 2 =
          finSuccEquiv' k v a * T_poly + finSuccEquiv' k v b := by
        have h := congrArg (finSuccEquiv' k v) hub.symm
        simpa [rem, T_poly, hinit_eq, map_pow, map_mul, map_add,
          finSuccEquiv'_rename_succAbove] using h
      have hRem_coeff : ∀ i : ℕ, Rem.coeff i ∈ satIdeal T₀ := by
        have hsInf : sInf (satIdeal T₀).minimalPrimes = satIdeal T₀ := by
          rw [Ideal.sInf_minimalPrimes, hI₀_rad.radical]
        intro i
        rw [← hsInf, Ideal.mem_sInf]
        intro P₀ hP₀
        have hP₀_prime : P₀.IsPrime := hP₀.1.1
        let D := MvPolynomial (Fin m) k ⧸ P₀
        have hD_dom : IsDomain D := Ideal.Quotient.isDomain P₀
        let L := FractionRing D
        let π : MvPolynomial (Fin m) k →+* L := (algebraMap D L).comp (Ideal.Quotient.mk P₀)
        have hπ_zero_iff : ∀ x, π x = 0 ↔ x ∈ P₀ := fun x ↦ by
          simp only [π, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective D L)]
          exact Ideal.Quotient.eq_zero_iff_mem
        have hc₀_notP₀ : c₀ ∉ P₀ :=
          notMem_of_mem_minimalPrimes_of_isRegularMod hP₀ (isRegularMod_iff.mp hc₀_reg)
        have hres₀_notP₀ : res₀ ∉ P₀ :=
          notMem_of_mem_minimalPrimes_of_isRegularMod hP₀ (isRegularMod_iff.mp hres₀_reg)
        have hprod_notP₀ : c₀ * initProd T₀ ∉ P₀ :=
          notMem_of_mem_minimalPrimes_of_isRegularMod hP₀ (isRegularMod_iff.mp hprod_reg)
        have hπ_c₀ : π c₀ ≠ 0 := mt (hπ_zero_iff c₀).mp hc₀_notP₀
        have hπ_res₀ : π res₀ ≠ 0 := mt (hπ_zero_iff res₀).mp hres₀_notP₀
        have hπ_prod : π ((c₀ * initProd T₀) ^ M) ≠ 0 := by
          rw [map_pow]
          exact pow_ne_zero M (mt (hπ_zero_iff _).mp hprod_notP₀)
        let T_L := T_poly.map π
        have hT_L_deg : T_L.natDegree = T_poly.natDegree :=
          Polynomial.natDegree_map_of_leadingCoeff_ne_zero π hπ_c₀
        have hT_L_ne : T_L ≠ 0 := fun h0 ↦ by
          have hpos := hT_L_deg.symm ▸ hT_deg_pos
          rw [h0, Polynomial.natDegree_zero] at hpos
          exact Nat.not_lt_zero 0 hpos
        have hres_L_ne : T_L.derivative.resultant T_L ≠ 0 := by
          obtain ⟨c, -, hce⟩ :=
            map_resultant_eq_mul_resultant_map π T_poly.derivative T_poly hπ_c₀
          intro h0
          rw [← Polynomial.derivative_map] at hce
          change π res₀ = c * T_L.derivative.resultant T_L at hce
          rw [h0, mul_zero] at hce
          exact hπ_res₀ hce
        have hT_L_sq : Squarefree T_L := by
          have hcop : IsCoprime T_L.derivative T_L := by
            by_contra hnc
            exact hres_L_ne (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inr hT_L_ne, hnc⟩)
          exact Polynomial.Separable.squarefree hcop.symm
        have hb_L : (finSuccEquiv' k v b).map π = 0 := by
          ext j
          rw [Polynomial.coeff_map, Polynomial.coeff_zero, hπ_zero_iff]
          exact hP₀.1.2 (hb_mem j)
        have hdvd_pow : T_L ∣ (Rem.map π) ^ 2 := by
          have hmap_eq := congrArg (Polynomial.map π) heq_poly
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
            hb_L, add_zero] at hmap_eq
          refine ⟨Polynomial.C (π ((c₀ * initProd T₀) ^ M))⁻¹ *
            ((finSuccEquiv' k v a).map π), ?_⟩
          calc
            Rem.map π ^ 2
              = Polynomial.C (π ((c₀ * initProd T₀) ^ M))⁻¹ *
                  (Polynomial.C (π ((c₀ * initProd T₀) ^ M)) * Rem.map π ^ 2) := by
                    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hπ_prod,
                      Polynomial.C_1, one_mul]
            _ = Polynomial.C (π ((c₀ * initProd T₀) ^ M))⁻¹ *
                  ((finSuccEquiv' k v a).map π * T_L) := by rw [hmap_eq]
            _ = T_L * (Polynomial.C (π ((c₀ * initProd T₀) ^ M))⁻¹ *
                  (finSuccEquiv' k v a).map π) := by ring
        have hdvd : T_L ∣ Rem.map π := (hT_L_sq.dvd_pow_iff_dvd two_ne_zero).mp hdvd_pow
        have hRem_L0 : Rem.map π = 0 := by
          by_contra hne0
          have hle := Polynomial.natDegree_le_of_dvd hdvd hne0
          have hlt : (Rem.map π).natDegree < T_L.natDegree :=
            (Polynomial.natDegree_map_le).trans_lt (hT_L_deg.symm ▸ hRem_deg)
          omega
        have hcoeff0 := congrArg (fun F ↦ F.coeff i) hRem_L0
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, hπ_zero_iff] using hcoeff0
      have hrem_mem_T' : rem ∈ satIdeal T' := by
        rw [hT₀, mem_satIdeal_image_rename_succAbove_iff]
        simpa only [rem, AlgEquiv.apply_symm_apply] using hRem_coeff
      have hf_pow_mem : init tMax ^ e * f ∈ satIdeal T := by
        rw [hdiv_mv]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (span_le_satIdeal T (Ideal.subset_span htMax)))
          (satIdeal_mono_of_subset (Finset.erase_subset tMax T) hrem_mem_T')
      rcases eq_or_ne e 0 with rfl | he0
      · simpa using hf_pow_mem
      · have hinit_reg : IsRegularMod (init tMax) (satIdeal T) :=
          isRegularMod_init_of_mem_satIdeal hT.isRegularChain.satIdeal_ne_top htMax
        exact ((isRegularMod_pow_iff he0).mpr hinit_reg).mem_of_mul_mem hf_pow_mem
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, satIdeal_empty]
      exact Ideal.isPrime_bot.isRadical

end RadicalSatIdeal

/-! ### 5. Concrete witnesses on `Fin 3` over `ℚ` and `ℝ` -/

section ConcreteWitnesses

private lemma witness_fin_three_rat_mvar_init :
    let p₀ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - 2
    let p₁ : MvPolynomial (Fin 3) ℚ := 2 * X 1 ^ 2 - 3
    let p₂ : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - 1
    (mainVar p₀ = some 0 ∧ init p₀ = 1) ∧
    (mainVar p₁ = some 1 ∧ init p₁ = C 2) ∧
    (mainVar p₂ = some 2 ∧ init p₂ = X 0) := by
  intro p₀ p₁ p₂
  have h2 : (2 : MvPolynomial (Fin 3) ℚ) = C 2 := by
    rw [← Nat.cast_ofNat (R := ℚ), map_natCast, Nat.cast_ofNat]
  have h3 : (3 : MvPolynomial (Fin 3) ℚ) = C 3 := by
    rw [← Nat.cast_ofNat (R := ℚ), map_natCast, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [show p₀ = 1 * X 0 ^ 2 - C 2 by change X 0 ^ 2 - 2 = _; rw [one_mul, h2]]
    exact mainVar_and_init_mul_X_pow_sub_C one_ne_zero (fun _ h ↦ by simp at h) (by omega) 2
  · rw [show p₁ = C 2 * X 1 ^ 2 - C 3 by change 2 * X 1 ^ 2 - 3 = _; rw [h2, h3]]
    exact mainVar_and_init_mul_X_pow_sub_C (C_ne_zero.mpr (by norm_num))
      (fun _ h ↦ by simp at h) (by omega) 3
  · rw [show p₂ = X 0 * X 2 ^ 1 - C 1 by simp [p₂]]
    exact mainVar_and_init_mul_X_pow_sub_C (X_ne_zero 0)
      (fun j hj ↦ by simp only [vars_X, Finset.mem_singleton] at hj; rw [hj]; decide) le_rfl 1

/-- Positive squarefree witness in `MvPolynomial (Fin 3) ℚ`:
`T₁ = {X 0 ^ 2 - 2, 2 * X 1 ^ 2 - 3, X 0 * X 2 - 1}` is a squarefree chain. -/
theorem isSquarefreeChain_witness_fin_three_rat :
    IsSquarefreeChain
      ({(X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 - 2,
        2 * X (1 : Fin 3) ^ 2 - 3,
        X (0 : Fin 3) * X (2 : Fin 3) - 1} : Finset (MvPolynomial (Fin 3) ℚ)) := by
  let p₀ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - 2
  let p₁ : MvPolynomial (Fin 3) ℚ := 2 * X 1 ^ 2 - 3
  let p₂ : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - 1
  let T₁ : Finset (MvPolynomial (Fin 3) ℚ) := {p₀, p₁, p₂}
  have hrc : IsRegularChain T₁ := isRegularChain_witness_fin_three_rat
  have hne_top : satIdeal T₁ ≠ ⊤ := hrc.satIdeal_ne_top
  have hp₀_sat : p₀ ∈ satIdeal T₁ := span_le_satIdeal _ (Ideal.subset_span (by simp [T₁]))
  have hp₁_sat : p₁ ∈ satIdeal T₁ := span_le_satIdeal _ (Ideal.subset_span (by simp [T₁]))
  obtain ⟨⟨hp₀_mv, _⟩, ⟨hp₁_mv, _⟩, ⟨hp₂_mv, _⟩⟩ := witness_fin_three_rat_mvar_init
  have h24 : (2 : MvPolynomial (Fin 3) ℚ) * C (4⁻¹ : ℚ) = C (2⁻¹ : ℚ) := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have h22 : C (2⁻¹ : ℚ) * (2 : MvPolynomial (Fin 3) ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have h46 : (4 : MvPolynomial (Fin 3) ℚ) * C (6⁻¹ : ℚ) = C (3⁻¹ : ℚ) * 2 := by
    rw [← map_ofNat C 4, ← map_ofNat C 2, ← map_mul, ← map_mul]
    norm_num
  have h33 : C (3⁻¹ : ℚ) * (3 : MvPolynomial (Fin 3) ℚ) = 1 := by
    rw [← map_ofNat C 3, ← map_mul]
    norm_num
  refine ⟨hrc, fun t ht ↦ ?_⟩
  rcases Finset.mem_insert.mp ht with rfl | ht1
  · rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hp₀_mv]
    have hpd : pderiv 0 p₀ = 2 * X 0 := by
      rw [show p₀ = X 0 ^ 2 - C 2 by change X 0 ^ 2 - 2 = _; rw [map_ofNat]]
      simp
    rw [hpd]
    refine isRegularMod_of_mul_sub_one_mem hne_top (s := C (4⁻¹ : ℚ) * X 0) ?_
    have heq : (2 * X (0 : Fin 3)) * (C (4⁻¹ : ℚ) * X 0) - 1 = C (2⁻¹ : ℚ) * p₀ := by
      change (2 * X (0 : Fin 3)) * (C (4⁻¹ : ℚ) * X 0) - 1 = C (2⁻¹ : ℚ) * (X 0 ^ 2 - 2)
      linear_combination (X (0 : Fin 3)) ^ 2 * h24 + h22
    rw [heq]
    exact Ideal.mul_mem_left _ _ hp₀_sat
  · rcases Finset.mem_insert.mp ht1 with rfl | ht2
    · rw [mainDeriv_eq_pderiv_of_mainVar_eq_some hp₁_mv]
      have hpd : pderiv 1 p₁ = 4 * X 1 := by
        have h2 : (2 : MvPolynomial (Fin 3) ℚ) = C 2 := (map_ofNat C 2).symm
        have h3 : (3 : MvPolynomial (Fin 3) ℚ) = C 3 := (map_ofNat C 3).symm
        rw [show p₁ = C 2 * X 1 ^ 2 - C 3 by change 2 * X 1 ^ 2 - 3 = _; rw [h2, h3]]
        simp only [Fin.isValue, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
          Nat.add_one_sub_one, pow_one, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
          nsmul_eq_mul, Nat.cast_ofNat, derivation_C, mul_zero, add_zero, sub_zero]
        rw [← h2]
        ring
      rw [hpd]
      refine isRegularMod_of_mul_sub_one_mem hne_top (s := C (6⁻¹ : ℚ) * X 1) ?_
      have heq : (4 * X (1 : Fin 3)) * (C (6⁻¹ : ℚ) * X 1) - 1 = C (3⁻¹ : ℚ) * p₁ := by
        change (4 * X (1 : Fin 3)) * (C (6⁻¹ : ℚ) * X 1) - 1 = C (3⁻¹ : ℚ) * (2 * X 1 ^ 2 - 3)
        linear_combination (X (1 : Fin 3)) ^ 2 * h46 + h33
      rw [heq]
      exact Ideal.mul_mem_left _ _ hp₁_sat
    · rw [Finset.mem_singleton.mp ht2, mainDeriv_eq_pderiv_of_mainVar_eq_some hp₂_mv]
      have hpd : pderiv 2 p₂ = X 0 := by
        rw [show p₂ = X 0 * X 2 - C 1 by rfl]
        simp
      rw [hpd]
      refine isRegularMod_of_mul_sub_one_mem hne_top (s := C (2⁻¹ : ℚ) * X 0) ?_
      have heq : X (0 : Fin 3) * (C (2⁻¹ : ℚ) * X 0) - 1 = C (2⁻¹ : ℚ) * p₀ := by
        change X (0 : Fin 3) * (C (2⁻¹ : ℚ) * X 0) - 1 = C (2⁻¹ : ℚ) * (X 0 ^ 2 - 2)
        linear_combination h22
      rw [heq]
      exact Ideal.mul_mem_left _ _ hp₀_sat

/-- Real quasi-component nonemptiness witness for
`T₁ = {X 0 ^ 2 - 2, 2 * X 1 ^ 2 - 3, X 0 * X 2 - 1}` in `Fin 3 → ℝ`. -/
theorem quasiComponent_witness_fin_three_real_nonempty :
    (quasiComponent ℝ
      ({(X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 - 2,
        2 * X (1 : Fin 3) ^ 2 - 3,
        X (0 : Fin 3) * X (2 : Fin 3) - 1} : Finset (MvPolynomial (Fin 3) ℚ))).Nonempty := by
  let p₀ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - 2
  let p₁ : MvPolynomial (Fin 3) ℚ := 2 * X 1 ^ 2 - 3
  let p₂ : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - 1
  obtain ⟨⟨hp₀_mv, hp₀_init⟩, ⟨hp₁_mv, hp₁_init⟩, ⟨hp₂_mv, hp₂_init⟩⟩ :=
    witness_fin_three_rat_mvar_init
  have hne₀₁ : p₀ ≠ p₁ := fun h ↦ by
    apply_fun mainVar at h
    change mainVar (X 0 ^ 2 - 2) = mainVar (2 * X 1 ^ 2 - 3) at h
    rw [hp₀_mv, hp₁_mv] at h
    exact absurd (Option.some.inj h) (by decide)
  have hne₀₂ : p₀ ≠ p₂ := fun h ↦ by
    apply_fun mainVar at h
    change mainVar (X 0 ^ 2 - 2) = mainVar (X 0 * X 2 - 1) at h
    rw [hp₀_mv, hp₂_mv] at h
    exact absurd (Option.some.inj h) (by decide)
  have hne₁₂ : p₁ ≠ p₂ := fun h ↦ by
    apply_fun mainVar at h
    change mainVar (2 * X 1 ^ 2 - 3) = mainVar (X 0 * X 2 - 1) at h
    rw [hp₁_mv, hp₂_mv] at h
    exact absurd (Option.some.inj h) (by decide)
  let x : Fin 3 → ℝ := ![Real.sqrt 2, Real.sqrt (3 / 2), Real.sqrt 2 / 2]
  have hx0 : x 0 = Real.sqrt 2 := by simp [x]
  have hx1 : x 1 = Real.sqrt (3 / 2) := by simp [x]
  have hx2 : x 2 = Real.sqrt 2 / 2 := by simp [x]
  refine ⟨x, mem_quasiComponent_iff.mpr ⟨?_, ?_⟩⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht1
    · simp only [map_sub, map_pow, aeval_X, map_ofNat, hx0]
      rw [Real.sq_sqrt (by norm_num), sub_self]
    · rcases Finset.mem_insert.mp ht1 with rfl | ht2
      · simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, hx1]
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [Finset.mem_singleton.mp ht2]
        simp only [map_sub, map_mul, aeval_X, map_one, hx0, hx2]
        have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith
  · change aeval x (initProd ({p₀, p₁, p₂} : Finset (MvPolynomial (Fin 3) ℚ))) ≠ 0
    have hnot0 : p₀ ∉ ({p₁, p₂} : Finset (MvPolynomial (Fin 3) ℚ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne₀₁, hne₀₂⟩
    have hnot1 : p₁ ∉ ({p₂} : Finset (MvPolynomial (Fin 3) ℚ)) :=
      Finset.notMem_singleton.mpr hne₁₂
    rw [initProd_def, Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_singleton,
      hp₀_init, hp₁_init, hp₂_init, map_mul, map_mul, map_one, one_mul]
    simp only [aeval_C, aeval_X, hx0]
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp [hsq2]

end ConcreteWitnesses

end PaperLib.MvPolynomial

end
