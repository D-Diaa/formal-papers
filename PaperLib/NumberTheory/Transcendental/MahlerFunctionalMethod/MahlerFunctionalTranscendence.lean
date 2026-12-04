module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.NumberTheory.Transcendental.MahlerFunctionalMethod.MahlerFunctionField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.NumberTheory.Transcendental.MahlerThueMorse
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.NumberField.Norm

/-!
# Mahler's 1929 Transcendence Theorem at Reciprocal Integers

This module proves Mahler's 1929 transcendence theorem at reciprocal integer points `1 / m`
(`2 ≤ |m|`) for rank-one Mahler power series `f ∈ ℤ⟦X⟧` satisfying `f(z^d) = a(z) f(z) + b(z)`
(`d ≥ 2`, `a, b ∈ ℚ(z)`), and instantiates it explicitly to Fredholm's series `∑_{n ≥ 0} b^{-d^n}`
and the Thue--Morse infinite product `∏_{j ≥ 0} (1 - b^{-2^j})`, together with a concrete rational
sharpness witness, all under standard Lean axioms.

## Main declarations

* `NumberTheory.MahlerLiouvilleMethod.mahlerSeries_transcendental_at_invInt`: Mahler's 1929
  transcendence theorem at reciprocal integer points `1 / m` (`2 ≤ |m|`) avoiding poles of `a` and
  `b`.
* `NumberTheory.MahlerLiouvilleMethod.fredholmSeries_isRankOneMahlerSeries`,
  `NumberTheory.MahlerLiouvilleMethod.fredholmSeries_invInt_transcendental`,
  `NumberTheory.MahlerLiouvilleMethod.thueMorseSeries_isRankOneMahlerSeries`,
  `NumberTheory.MahlerLiouvilleMethod.thueMorseProduct_invInt_transcendental`, and
  `NumberTheory.MahlerLiouvilleMethod.rankOneMahler_rational_at_zero_witness`.
-/

open scoped Polynomial PowerSeries NumberField IntermediateField
open Filter Topology

namespace NumberTheory.MahlerLiouvilleMethod

public section

private lemma ratFunc_num_mul_eq {K : Type*} [Field K] {r : RatFunc K} {N D : K[X]}
    (hD : D ≠ 0) (hr : r = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) :
    r.num * D = N * r.denom := by
  have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (RatFunc.denom_ne_zero r)
  have hD' : algebraMap K[X] (RatFunc K) D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hD
  have h1 : algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom =
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D := by
    rw [RatFunc.num_div_denom, hr]
  have h2 : algebraMap K[X] (RatFunc K) (r.num * D) =
      algebraMap K[X] (RatFunc K) (N * r.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden hD').mp h1
  exact IsFractionRing.injective K[X] (RatFunc K) h2

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) f s

private lemma summable_and_tsum_mul_real (f g : ℝ⟦X⟧) (x : ℝ)
    (hf : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m f * x ^ m‖)
    (hg : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (f * g) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (f * g) * x ^ m) =
        (∑' m : ℕ, PowerSeries.coeff m f * x ^ m) * (∑' m : ℕ, PowerSeries.coeff m g * x ^ m) := by
  have hterm : ∀ m : ℕ, PowerSeries.coeff m (f * g) * x ^ m = ∑ kl ∈ Finset.antidiagonal m,
      (PowerSeries.coeff kl.1 f * x ^ kl.1) * (PowerSeries.coeff kl.2 g * x ^ kl.2) := fun m ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    fun m ↦ congr_arg (‖·‖) (hterm m).symm,
    (tsum_congr hterm).trans (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm⟩

private lemma summable_and_tsum_poly_real (P : ℝ[X]) (x : ℝ) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m) = P.eval x := by
  have hsupp : ∀ m ∉ Finset.range (P.natDegree + 1),
      PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m = 0 := fun m hm ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul]
  exact ⟨summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun m hm ↦ by
    rw [hsupp m hm, norm_zero], by rw [tsum_eq_sum hsupp, Polynomial.eval_eq_sum_range]; simp⟩

private lemma coeff_expand_eq_comp_X_pow {K : Type*} [CommRing K] {d : ℕ} (hd : d ≠ 0) (p : K[X]) :
    PowerSeries.expand d hd (p : K⟦X⟧) = ((p.comp (Polynomial.X ^ d) : K[X]) : K⟦X⟧) := by
  let f₁ : K[X] →ₐ[K] K⟦X⟧ :=
    (PowerSeries.expand d hd).comp (Polynomial.coeToPowerSeries.algHom K)
  let f₂ : K[X] →ₐ[K] K⟦X⟧ :=
    (Polynomial.coeToPowerSeries.algHom K).comp (Polynomial.aeval (Polynomial.X ^ d : K[X]))
  have h12 : f₁ = f₂ := Polynomial.algHom_ext <| by
    simp [f₁, f₂, PowerSeries.expand_X]
  have hp := AlgHom.congr_fun h12 p
  simpa [f₁, f₂, Polynomial.aeval_def, Polynomial.comp] using hp

/-! ### Section 3: Mahler's 1929 Transcendence Theorem at Reciprocal Integers -/

private lemma exists_common_int_polys (P₁ P₂ P₃ : ℚ[X]) :
    ∃ (L : ℕ) (Q₁ Q₂ Q₃ : ℤ[X]), 1 ≤ L ∧
      Q₁.map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * P₁ ∧
      Q₂.map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * P₂ ∧
      Q₃.map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * P₃ := by
  let N := max (max P₁.natDegree P₂.natDegree) P₃.natDegree + 1
  let L : ℕ := ∏ i ∈ Finset.range N, ((P₁.coeff i).den * (P₂.coeff i).den * (P₃.coeff i).den)
  have hL_pos : 1 ≤ L := by
    have : 0 < L := Finset.prod_pos fun i _ ↦
      mul_pos (mul_pos (P₁.coeff i).pos (P₂.coeff i).pos) (P₃.coeff i).pos
    omega
  have hdvd1 : ∀ i < N, (P₁.coeff i).den ∣ L := fun i hi ↦
    dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi))
  have hdvd2 : ∀ i < N, (P₂.coeff i).den ∣ L := fun i hi ↦
    dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
      (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi))
  have hdvd3 : ∀ i < N, (P₃.coeff i).den ∣ L := fun i hi ↦
    dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi))
  let clearPoly : ℚ[X] → ℤ[X] := fun P ↦
    ∑ i ∈ Finset.range N, Polynomial.monomial i ((P.coeff i).num * ((L / (P.coeff i).den : ℕ) : ℤ))
  have hclear : ∀ (P : ℚ[X]), P.natDegree < N → (∀ i < N, (P.coeff i).den ∣ L) →
      (clearPoly P).map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * P := by
    intro P hPdeg hPdvd
    ext i
    simp only [clearPoly, Polynomial.coeff_map, poly_finset_sum_coeff, Polynomial.coeff_C_mul]
    by_cases hi : i < N
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, Int.coe_castRingHom,
          Int.cast_mul, Int.cast_natCast]
        have hmul : (L : ℚ) = ((L / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel (hPdvd i hi)).symm
        rw [hmul, mul_assoc, mul_comm ((P.coeff i).den : ℚ), Rat.mul_den_eq_num, mul_comm]
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hi)).elim
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · intro j hj
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hji]
  refine ⟨L, clearPoly P₁, clearPoly P₂, clearPoly P₃, hL_pos,
    hclear P₁ (by omega) hdvd1, hclear P₂ (by omega) hdvd2, hclear P₃ (by omega) hdvd3⟩

private lemma one_le_prod_embeddings_of_isIntegral {K : Type*} [Field K] [NumberField K] {w : K}
    (hw_int : IsIntegral ℤ w) (hw_ne : w ≠ 0) : (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ w‖ := by
  classical
  let wO : 𝓞 K := ⟨w, hw_int⟩
  have hnorm_ge : (1 : ℝ) ≤ |(Algebra.norm ℚ w : ℝ)| := by
    have heq : (Algebra.norm ℚ (wO : K) : ℝ) = ((Algebra.norm ℤ wO : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int wO).symm
    rw [show w = (wO : K) from rfl, heq, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr fun h ↦ hw_ne (congr_arg Subtype.val h))
  have hemb := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ w)
  simp only [eq_ratCast] at hemb
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, norm_prod,
    ← Equiv.prod_comp (RingHom.equivRatAlgHom K ℂ)] at hemb
  exact hemb ▸ hnorm_ge

private lemma exists_pos_nat_mul_isIntegral {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * x) := by
  obtain ⟨y, hy_ne, hy_int⟩ := exists_integral_multiples ℤ ℚ ({x} : Finset K)
  refine ⟨y.natAbs, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_ne), ?_⟩
  have hyx : IsIntegral ℤ ((y : K) * x) := by
    simpa [zsmul_eq_mul] using hy_int x (Finset.mem_singleton_self x)
  rcases Int.natAbs_eq y with heq | heq
  · rw [← Int.cast_natCast, heq.symm]; exact hyx
  · rw [← Int.cast_natCast, show (y.natAbs : ℤ) = -y by omega, Int.cast_neg, neg_mul]
    exact hyx.neg

private noncomputable def intAuxPoly {p : ℕ} (c : Fin (p + 1) × Fin (p + 1) → ℤ)
    (i : Fin (p + 1)) : ℤ[X] :=
  ∑ j : Fin (p + 1), Polynomial.monomial (j : ℕ) (c (i, j))

private lemma coeff_fin_sum_monomial {R : Type*} [Semiring R] {n : ℕ} (g : Fin n → R)
    (i : Fin n) : (∑ k : Fin n, Polynomial.monomial (k : ℕ) (g k)).coeff (i : ℕ) = g i := by
  rw [poly_finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Fin.ext_iff.not.mp hk]
  · simp

private lemma exists_int_aux_poly {f : ℤ⟦X⟧}
    (htrans : Transcendental ℚ[X] (f.map (Int.castRingHom ℚ))) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (c : Fin (p + 1) × Fin (p + 1) → ℤ) (M : ℕ), (p + 1) * p ≤ M ∧
      let E : ℤ⟦X⟧ := ∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)
      PowerSeries.coeff M E ≠ 0 ∧ ∀ n < M, PowerSeries.coeff n E = 0 := by
  classical
  let fQ : ℚ⟦X⟧ := f.map (Int.castRingHom ℚ)
  let seriesOf : (Fin (p + 1) × Fin (p + 1) → ℚ) →ₗ[ℚ] ℚ⟦X⟧ :=
    ∑ ij : Fin (p + 1) × Fin (p + 1), (LinearMap.proj (R := ℚ) ij).smulRight
      (((Polynomial.monomial (ij.2 : ℕ) (1 : ℚ) : ℚ[X]) : ℚ⟦X⟧) * fQ ^ (ij.1 : ℕ))
  let Lmap : (Fin (p + 1) × Fin (p + 1) → ℚ) →ₗ[ℚ] (Fin ((p + 1) * p) → ℚ) :=
    LinearMap.pi fun r ↦ (PowerSeries.coeff (r : ℕ)).comp seriesOf
  have hnot_inj : ¬ Function.Injective Lmap := fun hinj ↦ by
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hfr
    nlinarith
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c₀, hc₀_zero, hc₀_ne⟩ := hnot_inj
  let D : ℕ := ∏ ij : Fin (p + 1) × Fin (p + 1), (c₀ ij).den
  have hD_pos : 0 < D := Finset.prod_pos fun ij _ ↦ (c₀ ij).pos
  let c : Fin (p + 1) × Fin (p + 1) → ℤ := fun ij ↦
    (c₀ ij).num * ((D / (c₀ ij).den : ℕ) : ℤ)
  have hc_cast : ∀ ij, (c ij : ℚ) = (D : ℚ) * c₀ ij := fun ij ↦ by
    have hdvd : (c₀ ij).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)
    have hD_eq : (D : ℚ) = ((D / (c₀ ij).den : ℕ) : ℚ) * ((c₀ ij).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hc_eq : (c ij : ℚ) = ((c₀ ij).num : ℚ) * ((D / (c₀ ij).den : ℕ) : ℚ) := by
      change (((c₀ ij).num * ((D / (c₀ ij).den : ℕ) : ℤ) : ℤ) : ℚ) = _
      rw [Int.cast_mul, Int.cast_natCast]
    rw [hc_eq, hD_eq, mul_assoc, mul_comm ((c₀ ij).den : ℚ), Rat.mul_den_eq_num, mul_comm]
  have hc_ne : c ≠ 0 := fun h0 ↦ hc₀_ne <| funext fun ij ↦ by
    have h := hc_cast ij
    rw [congr_fun h0 ij, Pi.zero_apply, Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  let E : ℤ⟦X⟧ := ∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)
  have hEQ : E.map (Int.castRingHom ℚ) = (D : ℚ) • seriesOf c₀ := by
    have hsc : seriesOf (fun ij ↦ (c ij : ℚ)) = E.map (Int.castRingHom ℚ) := by
      simp only [seriesOf, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, E, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpoly : ((intAuxPoly c i : ℤ⟦X⟧)).map (Int.castRingHom ℚ) =
          ∑ j : Fin (p + 1), (c (i, j) : ℚ) •
            ((Polynomial.monomial (j : ℕ) (1 : ℚ) : ℚ[X]) : ℚ⟦X⟧) := by
        ext n
        simp only [intAuxPoly, PowerSeries.coeff_map, Polynomial.coeff_coe,
          poly_finset_sum_coeff, Polynomial.coeff_monomial, map_sum, PowerSeries.coeff_smul,
          smul_eq_mul, Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (j : ℕ) = n <;> simp [h]
      rw [hpoly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc _ _ _).symm
    rw [← hsc, show (fun ij ↦ (c ij : ℚ)) = (D : ℚ) • c₀ from funext hc_cast, map_smul]
  have hE_vanish : ∀ n < (p + 1) * p, PowerSeries.coeff n E = 0 := fun n hn ↦ by
    apply Int.cast_injective (α := ℚ)
    have h := congr_arg (PowerSeries.coeff n) hEQ
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_smul, smul_eq_mul,
      show PowerSeries.coeff n (seriesOf c₀) = 0 by simpa [Lmap] using congr_fun hc₀_zero ⟨n, hn⟩,
      mul_zero] at h
    simpa using h
  have hE_ne : E ≠ 0 := fun hE0 ↦ by
    apply htrans
    let PA : Polynomial ℚ[X] :=
      ∑ i : Fin (p + 1), Polynomial.monomial (i : ℕ) ((intAuxPoly c i).map (Int.castRingHom ℚ))
    refine ⟨PA, fun hPA0 ↦ hc_ne <| funext fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · have hAi : (intAuxPoly c i).map (Int.castRingHom ℚ) = 0 := by
        have h := congr_arg (fun P : Polynomial ℚ[X] ↦ P.coeff (i : ℕ)) hPA0
        rwa [Polynomial.coeff_zero, coeff_fin_sum_monomial] at h
      have hcij := congr_arg (fun P : ℚ[X] ↦ P.coeff (j : ℕ)) hAi
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, intAuxPoly,
        coeff_fin_sum_monomial] at hcij
      exact Int.cast_injective (α := ℚ) (by simpa using hcij)
    · have hEQ0 : E.map (Int.castRingHom ℚ) = 0 := by rw [hE0, map_zero]
      rw [← hEQ0]
      simp only [PA, E, map_sum, Polynomial.aeval_monomial, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [PowerSeries.algebraMap_apply']
      ext n
      simp
  have hex_M : ∃ n : ℕ, PowerSeries.coeff n E ≠ 0 := by
    by_contra! hall; exact hE_ne (PowerSeries.ext hall)
  refine ⟨c, Nat.find hex_M, ?_, Nat.find_spec hex_M,
    fun n hn ↦ Decidable.byContradiction (Nat.find_min hex_M hn)⟩
  by_contra hlt_M
  exact Nat.find_spec hex_M (hE_vanish _ (by omega))

private lemma summable_and_tsum_pow_real (f : ℝ⟦X⟧) {x : ℝ}
    (hf : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m f * x ^ m‖) :
    ∀ k : ℕ, Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (f ^ k) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (f ^ k) * x ^ m) =
        (∑' m : ℕ, PowerSeries.coeff m f * x ^ m) ^ k
  | 0 => by
      have h1 := summable_and_tsum_poly_real (1 : ℝ[X]) x
      simpa using h1
  | k + 1 => by
      obtain ⟨hsk, htk⟩ := summable_and_tsum_pow_real f hf k
      obtain ⟨hsm, htm⟩ := summable_and_tsum_mul_real (f ^ k) f x hsk hf
      rw [pow_succ, pow_succ, htm, htk]
      exact ⟨hsm, rfl⟩

private lemma summable_and_tsum_aux_int_real {p : ℕ} (c : Fin (p + 1) × Fin (p + 1) → ℤ)
    (f : ℤ⟦X⟧) {x : ℝ}
    (hf : Summable fun m : ℕ ↦ ‖((PowerSeries.coeff m f : ℤ) : ℝ) * x ^ m‖) :
    let E : ℤ⟦X⟧ := ∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)
    Summable (fun m : ℕ ↦ ‖((PowerSeries.coeff m E : ℤ) : ℝ) * x ^ m‖) ∧
      (∑' m : ℕ, ((PowerSeries.coeff m E : ℤ) : ℝ) * x ^ m) =
        ∑ i : Fin (p + 1), ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval x *
          (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n) ^ (i : ℕ) := by
  intro E
  let fR : ℝ⟦X⟧ := f.map (Int.castRingHom ℝ)
  have hfR : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m fR * x ^ m‖ := by
    simpa [fR] using hf
  have hER : E.map (Int.castRingHom ℝ) =
      ∑ i : Fin (p + 1), (((intAuxPoly c i).map (Int.castRingHom ℝ) : ℝ[X]) : ℝ⟦X⟧) *
        fR ^ (i : ℕ) := by
    simp only [E, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext n; simp
  let term : Fin (p + 1) → ℕ → ℝ := fun i m ↦
    PowerSeries.coeff m
      ((((intAuxPoly c i).map (Int.castRingHom ℝ) : ℝ[X]) : ℝ⟦X⟧) * fR ^ (i : ℕ)) * x ^ m
  have hterm : ∀ i : Fin (p + 1), Summable (fun m ↦ ‖term i m‖) ∧
      (∑' m, term i m) = ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval x *
        (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n) ^ (i : ℕ) := fun i ↦ by
    obtain ⟨hsP, htP⟩ := summable_and_tsum_poly_real ((intAuxPoly c i).map (Int.castRingHom ℝ)) x
    obtain ⟨hsF, htF⟩ := summable_and_tsum_pow_real fR hfR (i : ℕ)
    obtain ⟨hsm, htm⟩ := summable_and_tsum_mul_real _ _ x hsP hsF
    refine ⟨hsm, ?_⟩
    rw [htm, htP, htF, show (∑' n : ℕ, PowerSeries.coeff n fR * x ^ n) =
      ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n from
      tsum_congr fun n ↦ by simp [fR]]
  have hE_sum : ∀ m : ℕ,
      ((PowerSeries.coeff m E : ℤ) : ℝ) * x ^ m = ∑ i : Fin (p + 1), term i m := by
    intro m
    have hcoeff : ((PowerSeries.coeff m E : ℤ) : ℝ) =
        PowerSeries.coeff m (E.map (Int.castRingHom ℝ)) := by simp
    rw [hcoeff, hER, map_sum, Finset.sum_mul]
  refine ⟨(summable_sum (s := Finset.univ) fun i _ ↦ (hterm i).1).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ (hE_sum m) ▸ norm_sum_le Finset.univ _, ?_⟩
  have hsum_eq : (fun m : ℕ ↦ ((PowerSeries.coeff m E : ℤ) : ℝ) * x ^ m) =
      fun m : ℕ ↦ ∑ i : Fin (p + 1), term i m := funext hE_sum
  rw [hsum_eq, Summable.tsum_finsetSum (f := term) fun i _ ↦ (hterm i).1.of_norm]
  exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2

private lemma exists_tail_bound_int_aux {p M : ℕ} (c : Fin (p + 1) × Fin (p + 1) → ℤ)
    (f : ℤ⟦X⟧) {α : ℝ} (hα_pos : 0 < |α|)
    (hconv : ∀ x : ℝ, |x| ≤ |α| →
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n‖)
    (hM_zero : ∀ n < M, PowerSeries.coeff n
      (∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)) = 0) :
    let E : ℤ⟦X⟧ := ∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)
    ∃ Ctail : ℝ, 0 ≤ Ctail ∧ ∀ {x : ℝ}, |x| ≤ |α| →
      |(∑ i : Fin (p + 1), ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval x *
          (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n) ^ (i : ℕ)) -
        ((PowerSeries.coeff M E : ℤ) : ℝ) * x ^ M| ≤ Ctail * |x| ^ (M + 1) := by
  intro E
  obtain ⟨hsum_α, _⟩ := summable_and_tsum_aux_int_real c f (hconv α le_rfl)
  have hsum_shift : Summable (fun j : ℕ ↦
      |((PowerSeries.coeff (M + 1 + j) E : ℤ) : ℝ)| * |α| ^ (M + 1 + j)) :=
    ((summable_nat_add_iff (M + 1)).mpr hsum_α).congr fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, add_comm j (M + 1)]
  let Stail : ℝ :=
    ∑' j : ℕ, |((PowerSeries.coeff (M + 1 + j) E : ℤ) : ℝ)| * |α| ^ (M + 1 + j)
  refine ⟨Stail / |α| ^ (M + 1),
    div_nonneg (tsum_nonneg fun _ ↦ by positivity) (pow_pos hα_pos _).le, fun {x} hx_le ↦ ?_⟩
  obtain ⟨hsum_x, htsum_x⟩ := summable_and_tsum_aux_int_real c f (hconv x hx_le)
  have hsplit := (hsum_x.of_norm).sum_add_tsum_nat_add (M + 1)
  have hinit : ∑ n ∈ Finset.range (M + 1), ((PowerSeries.coeff n E : ℤ) : ℝ) * x ^ n =
      ((PowerSeries.coeff M E : ℤ) : ℝ) * x ^ M := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn ↦ by
      rw [hM_zero n (Finset.mem_range.mp hn), Int.cast_zero, zero_mul], zero_add]
  rw [← htsum_x, show (∑' n : ℕ, ((PowerSeries.coeff n E : ℤ) : ℝ) * x ^ n) -
      ((PowerSeries.coeff M E : ℤ) : ℝ) * x ^ M =
      ∑' j : ℕ, ((PowerSeries.coeff (j + (M + 1)) E : ℤ) : ℝ) * x ^ (j + (M + 1)) by
    rw [← hsplit, hinit, add_sub_cancel_left]]
  have hsum_j := (summable_nat_add_iff (M + 1)).mpr hsum_x
  let ratio : ℝ := |x| ^ (M + 1) / |α| ^ (M + 1)
  have hnorm_le : |∑' j : ℕ, ((PowerSeries.coeff (j + (M + 1)) E : ℤ) : ℝ) * x ^ (j + (M + 1))| ≤
      ∑' j : ℕ, ‖((PowerSeries.coeff (j + (M + 1)) E : ℤ) : ℝ) * x ^ (j + (M + 1))‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_j
  refine hnorm_le.trans <|
    (hsum_j.tsum_le_tsum (fun j ↦ ?_) (hsum_shift.mul_left ratio)).trans_eq
      (by rw [tsum_mul_left]; dsimp [ratio]; ring)
  dsimp [ratio]
  change |((PowerSeries.coeff (j + (M + 1)) E : ℤ) : ℝ) * x ^ (j + (M + 1))| ≤
    |x| ^ (M + 1) / |α| ^ (M + 1) *
      (|((PowerSeries.coeff (M + 1 + j) E : ℤ) : ℝ)| * |α| ^ (M + 1 + j))
  rw [abs_mul, abs_pow, add_comm j (M + 1), pow_add |x| (M + 1) j,
    pow_add |α| (M + 1) j,
    show |x| ^ (M + 1) / |α| ^ (M + 1) *
        (|((PowerSeries.coeff (M + 1 + j) E : ℤ) : ℝ)| * (|α| ^ (M + 1) * |α| ^ j)) =
      (|((PowerSeries.coeff (M + 1 + j) E : ℤ) : ℝ)| * |x| ^ (M + 1)) * |α| ^ j by
        field_simp [hα_pos.ne'], ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le j) (by positivity)

/-- Iterated integer linear relation along the Mahler orbit `α ^ (d ^ k)` (`α = m⁻¹`) with
exponential height bounds `|uZ k|, |vZ k|, |wZ k| ≤ B₀ ^ (d ^ k)`. -/
private lemma exists_mahler_iterated_rel
    {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (hmah : IsRankOneMahlerSeries d f a b)
    (hconv : ∀ x : ℝ, |x| < 1 →
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n‖)
    {m : ℤ} (hm : 2 ≤ |m|)
    (ha_den : ∀ k : ℕ, (a.denom.map (algebraMap ℚ ℝ)).eval (((m : ℝ)⁻¹) ^ (d ^ k)) ≠ 0)
    (hb_den : ∀ k : ℕ, (b.denom.map (algebraMap ℚ ℝ)).eval (((m : ℝ)⁻¹) ^ (d ^ k)) ≠ 0) :
    let α : ℝ := (m : ℝ)⁻¹
    let evalF : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n
    ∃ (uZ vZ wZ : ℕ → ℤ) (B₀ : ℝ),
      2 ≤ B₀ ∧
      (∀ k : ℕ, uZ k ≠ 0) ∧
      (∀ k : ℕ, (uZ k : ℝ) * evalF (α ^ (d ^ k)) = (vZ k : ℝ) * evalF α + (wZ k : ℝ)) ∧
      (∀ k : ℕ, |(uZ k : ℝ)| ≤ B₀ ^ (d ^ k) ∧
        |(vZ k : ℝ)| ≤ B₀ ^ (d ^ k) ∧ |(wZ k : ℝ)| ≤ B₀ ^ (d ^ k)) := by
  intro α evalF
  have hd : 2 ≤ d := hmah.base_ge_two
  have hd0 : d ≠ 0 := by omega
  have hm_abs_ge : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hm_abs_ge; linarith
  have hα_lt1 : |α| < 1 := by
    have : |α| ≤ 1 / 2 := by
      rw [show |α| = |(m : ℝ)|⁻¹ by simp [α], inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  obtain ⟨L, Pu, Qp, Pv, hL_pos, hPu_eq, hQp_eq, hPv_eq⟩ :=
    exists_common_int_polys (a.denom * b.denom) (a.num * b.denom) (a.denom * b.num)
  let D : ℕ := max (max Pu.natDegree Qp.natDegree) Pv.natDegree + 1
  let pU : ℕ → ℤ := fun j ↦ ∑ r ∈ Finset.range (D + 1), Pu.coeff r * m ^ ((D - r) * d ^ j)
  let pQ : ℕ → ℤ := fun j ↦ ∑ r ∈ Finset.range (D + 1), Qp.coeff r * m ^ ((D - r) * d ^ j)
  let pV : ℕ → ℤ := fun j ↦ ∑ r ∈ Finset.range (D + 1), Pv.coeff r * m ^ ((D - r) * d ^ j)
  have hpoly_clear : ∀ (P : ℤ[X]) (hPdeg : P.natDegree ≤ D) (j : ℕ),
      ((∑ r ∈ Finset.range (D + 1), P.coeff r * m ^ ((D - r) * d ^ j) : ℤ) : ℝ) =
        (m : ℝ) ^ (D * d ^ j) * (P.map (Int.castRingHom ℝ)).eval (α ^ (d ^ j)) := by
    intro P hPdeg j
    have hdeg_lt : (P.map (Int.castRingHom ℝ)).natDegree < D + 1 :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_map_le (p := P)).trans hPdeg)
    rw [Polynomial.eval_eq_sum_range' hdeg_lt, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrD : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Int.cast_mul, Int.cast_pow, Polynomial.coeff_map, Int.coe_castRingHom, α,
      inv_pow, ← pow_mul]
    rw [mul_left_comm, mul_comm (d ^ j) r,
      show D * d ^ j = (D - r) * d ^ j + r * d ^ j by
        rw [← add_mul, Nat.sub_add_cancel hrD], pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hm_ne), mul_one]
  have hstep_rel : ∀ j : ℕ,
      (pU j : ℝ) * evalF (α ^ (d ^ (j + 1))) =
        (pQ j : ℝ) * evalF (α ^ (d ^ j)) + (pV j : ℝ) := fun j ↦ by
    have hxj_lt : |α ^ (d ^ j)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg α) hα_lt1 (pow_ne_zero j hd0)
    have hev := hmah.eval_eq hxj_lt (hconv _ hxj_lt) (ha_den j) (hb_den j)
    have hpow_succ : (α ^ (d ^ j)) ^ d = α ^ (d ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [hpow_succ] at hev
    have hcast : ∀ (P : ℤ[X]) (R : ℚ[X]), P.map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * R →
        (P.map (Int.castRingHom ℝ)).eval (α ^ (d ^ j)) =
          (L : ℝ) * (R.map (algebraMap ℚ ℝ)).eval (α ^ (d ^ j)) := fun P R hPR ↦ by
      have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℝ)) hPR
      have hleft : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
          P.map (Int.castRingHom ℝ) := by ext n; simp
      rw [hleft, Polynomial.map_mul, Polynomial.map_C] at hmap
      rw [hmap, Polynomial.eval_mul, Polynomial.eval_C]
      simp
    rw [hpoly_clear Pu (by omega) j, hpoly_clear Qp (by omega) j, hpoly_clear Pv (by omega) j,
      hcast Pu _ hPu_eq, hcast Qp _ hQp_eq, hcast Pv _ hPv_eq]
    simp only [Polynomial.map_mul, Polynomial.eval_mul]
    have hden_a : (a.denom.map (algebraMap ℚ ℝ)).eval (α ^ (d ^ j)) ≠ 0 := ha_den j
    have hden_b : (b.denom.map (algebraMap ℚ ℝ)).eval (α ^ (d ^ j)) ≠ 0 := hb_den j
    dsimp [evalF] at hev ⊢
    rw [hev]
    have hlhs : ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (α ^ (d ^ j)) ^ n =
        α ^ (d ^ j * n) * ((PowerSeries.coeff n f : ℤ) : ℝ) := fun n ↦ by
      rw [← pow_mul, mul_comm]
    have hev_tsum : (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (α ^ (d ^ j)) ^ n) =
        ∑' n : ℕ, α ^ (d ^ j * n) * ((PowerSeries.coeff n f : ℤ) : ℝ) :=
      tsum_congr hlhs
    rw [hev_tsum]
    field_simp [hden_a, hden_b]
  have hpU_ne : ∀ j : ℕ, pU j ≠ 0 := fun j h0 ↦ by
    have h1 : (pU j : ℝ) = 0 := by exact_mod_cast h0
    rw [hpoly_clear Pu (by omega) j] at h1
    have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℝ)) hPu_eq
    have hleft : (Pu.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
        Pu.map (Int.castRingHom ℝ) := by ext n; simp
    rw [hleft, Polynomial.map_mul, Polynomial.map_C] at hmap
    rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_mul, Polynomial.eval_mul] at h1
    simp only [eq_ratCast, Rat.cast_natCast] at h1
    exact mul_ne_zero (pow_ne_zero _ hm_ne) (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (mul_ne_zero (ha_den j) (hb_den j))) h1
  let recSeq : ℕ → ℤ × ℤ × ℤ := fun k ↦
    Nat.rec (1, 1, 0)
      (fun j acc ↦ (acc.1 * pU j, acc.2.1 * pQ j, pQ j * acc.2.2 + acc.1 * pV j)) k
  let uZ : ℕ → ℤ := fun k ↦ (recSeq k).1
  let vZ : ℕ → ℤ := fun k ↦ (recSeq k).2.1
  let wZ : ℕ → ℤ := fun k ↦ (recSeq k).2.2
  have huZ_ne : ∀ k : ℕ, uZ k ≠ 0 := fun k ↦ by
    induction k with
    | zero => simp [uZ, recSeq]
    | succ k ih => exact mul_ne_zero ih (hpU_ne k)
  have hiter_rel : ∀ k : ℕ,
      (uZ k : ℝ) * evalF (α ^ (d ^ k)) = (vZ k : ℝ) * evalF α + (wZ k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [uZ, vZ, wZ, recSeq]
    | succ k ih =>
      have hu : uZ (k + 1) = uZ k * pU k := rfl
      have hv : vZ (k + 1) = vZ k * pQ k := rfl
      have hw : wZ (k + 1) = pQ k * wZ k + uZ k * pV k := rfl
      rw [hu, hv, hw, Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
        mul_assoc, hstep_rel k, mul_add, mul_left_comm (uZ k : ℝ) (pQ k : ℝ), ih]
      ring
  let C₀ : ℝ := 1 + ∑ r ∈ Finset.range (D + 1),
    (|(Pu.coeff r : ℝ)| + |(Qp.coeff r : ℝ)| + |(Pv.coeff r : ℝ)|)
  have hC₀_ge1 : 1 ≤ C₀ := by
    have hnonneg : 0 ≤ ∑ r ∈ Finset.range (D + 1),
        (|(Pu.coeff r : ℝ)| + |(Qp.coeff r : ℝ)| + |(Pv.coeff r : ℝ)|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hp_bound : ∀ j : ℕ, |(pU j : ℝ)| ≤ C₀ * |(m : ℝ)| ^ (D * d ^ j) ∧
      |(pQ j : ℝ)| ≤ C₀ * |(m : ℝ)| ^ (D * d ^ j) ∧
      |(pV j : ℝ)| ≤ C₀ * |(m : ℝ)| ^ (D * d ^ j) := fun j ↦ by
    have hgen : ∀ (P : ℤ[X])
        (hle : ∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)| ≤ C₀),
        |((∑ r ∈ Finset.range (D + 1), P.coeff r * m ^ ((D - r) * d ^ j) : ℤ) : ℝ)| ≤
          C₀ * |(m : ℝ)| ^ (D * d ^ j) := fun P hle ↦ by
      rw [Int.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
        (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hle (by positivity))
      rw [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.sub_le D r))) (abs_nonneg _)
    have hsum_le_C₀ : ∑ r ∈ Finset.range (D + 1),
        (|(Pu.coeff r : ℝ)| + |(Qp.coeff r : ℝ)| + |(Pv.coeff r : ℝ)|) ≤ C₀ := by
      dsimp [C₀]; linarith
    refine ⟨hgen Pu ((Finset.sum_le_sum fun r _ ↦ by
        linarith [abs_nonneg (Qp.coeff r : ℝ), abs_nonneg (Pv.coeff r : ℝ)]).trans hsum_le_C₀),
      hgen Qp ((Finset.sum_le_sum fun r _ ↦ by
        linarith [abs_nonneg (Pu.coeff r : ℝ), abs_nonneg (Pv.coeff r : ℝ)]).trans hsum_le_C₀),
      hgen Pv ((Finset.sum_le_sum fun r _ ↦ by
        linarith [abs_nonneg (Pu.coeff r : ℝ), abs_nonneg (Qp.coeff r : ℝ)]).trans hsum_le_C₀)⟩
  let Sexp : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, d ^ j
  have hSexp_le : ∀ k : ℕ, Sexp k ≤ d ^ k := fun k ↦ by
    induction k with
    | zero => simp [Sexp]
    | succ k ih =>
      rw [show Sexp (k + 1) = Sexp k + d ^ k from Finset.sum_range_succ _ k, pow_succ]
      nlinarith
  have huvw_raw : ∀ k : ℕ,
      |(uZ k : ℝ)| ≤ C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) ∧
      |(vZ k : ℝ)| ≤ C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) ∧
      |(wZ k : ℝ)| ≤ (k : ℝ) * C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) := fun k ↦ by
    induction k with
    | zero => simp [uZ, vZ, wZ, recSeq, Sexp]
    | succ k ih =>
      obtain ⟨hu_b, hv_b, hw_b⟩ := ih
      obtain ⟨hpU_b, hpQ_b, hpV_b⟩ := hp_bound k
      have hS_step : D * Sexp (k + 1) = D * Sexp k + D * d ^ k := by
        rw [show Sexp (k + 1) = Sexp k + d ^ k from Finset.sum_range_succ _ k, mul_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [show uZ (k + 1) = uZ k * pU k from rfl, Int.cast_mul, abs_mul]
        exact (mul_le_mul hu_b hpU_b (abs_nonneg _) (by positivity)).trans_eq <| by
          rw [hS_step, pow_add, pow_succ]; ring
      · rw [show vZ (k + 1) = vZ k * pQ k from rfl, Int.cast_mul, abs_mul]
        exact (mul_le_mul hv_b hpQ_b (abs_nonneg _) (by positivity)).trans_eq <| by
          rw [hS_step, pow_add, pow_succ]; ring
      · rw [show wZ (k + 1) = pQ k * wZ k + uZ k * pV k from rfl, Int.cast_add, Int.cast_mul,
          Int.cast_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hpQ_b hw_b (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hu_b hpV_b (abs_nonneg _) (by positivity)
        have hsum : C₀ * |(m : ℝ)| ^ (D * d ^ k) * ((k : ℝ) * C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k)) +
            C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) * (C₀ * |(m : ℝ)| ^ (D * d ^ k)) =
            ((k + 1 : ℕ) : ℝ) * C₀ ^ (k + 1) * |(m : ℝ)| ^ (D * Sexp (k + 1)) := by
          rw [hS_step, pow_add, pow_succ, Nat.cast_add, Nat.cast_one]; ring
        linarith
  let B₀ : ℝ := 2 * C₀ * |(m : ℝ)| ^ D
  have hB₀_ge2 : 2 ≤ B₀ := by
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| ^ D := one_le_pow₀ (by linarith)
    dsimp [B₀]; nlinarith
  refine ⟨uZ, vZ, wZ, B₀, hB₀_ge2, huZ_ne, hiter_rel, fun k ↦ ?_⟩
  obtain ⟨hu_b, hv_b, hw_b⟩ := huvw_raw k
  have hk_le : k ≤ d ^ k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hd k)
  have hk_pow2 : (k : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := by
    exact_mod_cast hk_le.trans (Nat.lt_two_pow_self (n := d ^ k)).le
  have hC_pow : C₀ ^ k ≤ C₀ ^ (d ^ k) := pow_le_pow_right₀ hC₀_ge1 hk_le
  have hm_pow : |(m : ℝ)| ^ (D * Sexp k) ≤ (|(m : ℝ)| ^ D) ^ (d ^ k) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left D (hSexp_le k))
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := one_le_pow₀ (by norm_num)
  have hB_eq : (2 : ℝ) ^ (d ^ k) * C₀ ^ (d ^ k) * (|(m : ℝ)| ^ D) ^ (d ^ k) = B₀ ^ (d ^ k) := by
    dsimp [B₀]; rw [mul_pow, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · calc |(uZ k : ℝ)| ≤ 1 * C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) := by linarith
      _ ≤ (2 : ℝ) ^ (d ^ k) * C₀ ^ (d ^ k) * (|(m : ℝ)| ^ D) ^ (d ^ k) :=
        mul_le_mul (mul_le_mul h2_ge1 hC_pow (by positivity) (by positivity))
          hm_pow (by positivity) (by positivity)
      _ = B₀ ^ (d ^ k) := hB_eq
  · calc |(vZ k : ℝ)| ≤ 1 * C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) := by linarith
      _ ≤ (2 : ℝ) ^ (d ^ k) * C₀ ^ (d ^ k) * (|(m : ℝ)| ^ D) ^ (d ^ k) :=
        mul_le_mul (mul_le_mul h2_ge1 hC_pow (by positivity) (by positivity))
          hm_pow (by positivity) (by positivity)
      _ = B₀ ^ (d ^ k) := hB_eq
  · calc |(wZ k : ℝ)| ≤ (k : ℝ) * C₀ ^ k * |(m : ℝ)| ^ (D * Sexp k) := hw_b
      _ ≤ (2 : ℝ) ^ (d ^ k) * C₀ ^ (d ^ k) * (|(m : ℝ)| ^ D) ^ (d ^ k) :=
        mul_le_mul (mul_le_mul hk_pow2 hC_pow (by positivity) (by positivity))
          hm_pow (by positivity) (by positivity)
      _ = B₀ ^ (d ^ k) := hB_eq

/-- **Mahler's 1929 transcendence theorem at reciprocal integers**: if `f : ℤ⟦X⟧` satisfies a
rank-one Mahler functional equation `f(z ^ d) = a(z) f(z) + b(z)` (`d ≥ 2`), is not a rational
function over `ℚ`, and converges absolutely on `(-1, 1)`, then for every integer `m` with
`2 ≤ |m|` such that `a.denom` and `b.denom` do not vanish along the orbit `{(1 / m) ^ (d ^ k)}`,
the real value `∑' n, f_n * (1 / m) ^ n` is transcendental over `ℚ`. -/
theorem mahlerSeries_transcendental_at_invInt
    {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (hmah : IsRankOneMahlerSeries d f a b)
    (hirr : ∀ u v : ℚ[X], v ≠ 0 →
      (v : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) ≠ (u : ℚ⟦X⟧))
    (hconv : ∀ x : ℝ, |x| < 1 →
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n‖)
    {m : ℤ} (hm : 2 ≤ |m|)
    (ha_den : ∀ k : ℕ, (a.denom.map (algebraMap ℚ ℝ)).eval (((m : ℝ)⁻¹) ^ (d ^ k)) ≠ 0)
    (hb_den : ∀ k : ℕ, (b.denom.map (algebraMap ℚ ℝ)).eval (((m : ℝ)⁻¹) ^ (d ^ k)) ≠ 0) :
    Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ)⁻¹) ^ n) := by
  classical
  have hd : 2 ≤ d := hmah.base_ge_two
  have hd0 : d ≠ 0 := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    intro h0; rw [h0, abs_zero] at this; linarith
  have hm_abs_ge : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
  let α : ℝ := (m : ℝ)⁻¹
  have hα_pos : 0 < |α| := by simp [α, abs_pos, hm_ne]
  have hα_le_half : |α| ≤ 1 / 2 := by
    rw [show |α| = |(m : ℝ)|⁻¹ by simp [α], inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hα_lt1 : |α| < 1 := by linarith
  let evalF : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n
  let β : ℝ := evalF α
  obtain ⟨uZ, vZ, wZ, B₀, hB₀_ge2, huZ_ne, hiter_rel, huvw_bound⟩ :=
    exists_mahler_iterated_rel hmah hconv hm ha_den hb_den
  -- Assume for contradiction that β = evalF α is algebraic over ℚ
  intro hβ_alg
  let K : IntermediateField ℚ ℝ := ℚ⟮β⟯
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ_alg.isIntegral
  have : NumberField K := {}
  let s : ℕ := Module.finrank ℚ K
  have hs_pos : 1 ≤ s := Module.finrank_pos
  let ι : K →+* ℝ := K.val.toRingHom
  let βK : K := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  obtain ⟨q, hq_pos, hq_int⟩ := exists_pos_nat_mul_isIntegral βK
  let H : ℝ := max 2 ((q : ℝ) + ∑ φ : K →+* ℂ, ‖φ ((q : K) * βK)‖)
  have hH_ge2 : 2 ≤ H := le_max_left _ _
  have hq_le_H : (q : ℝ) ≤ H :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (le_max_right _ _)
  have hφ_le_H : ∀ φ : K →+* ℂ, ‖φ ((q : K) * βK)‖ ≤ H := fun φ ↦ by
    have hsum_le : ‖φ ((q : K) * βK)‖ ≤ ∑ ψ : K →+* ℂ, ‖ψ ((q : K) * βK)‖ :=
      Finset.single_le_sum (f := fun ψ : K →+* ℂ ↦ ‖ψ ((q : K) * βK)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ φ)
    have hle : ‖φ ((q : K) * βK)‖ ≤ (q : ℝ) + ∑ ψ : K →+* ℂ, ‖ψ ((q : K) * βK)‖ :=
      le_add_of_nonneg_of_le (Nat.cast_nonneg q) hsum_le
    exact hle.trans (le_max_right _ _)
  let B : ℝ := 2 * H * |(m : ℝ)| * B₀
  have hB_ge1 : 1 ≤ B := by
    have h2H : 4 ≤ 2 * H := by linarith
    have hmB : 4 ≤ |(m : ℝ)| * B₀ := by nlinarith
    dsimp [B]; nlinarith
  -- Choose p ≥ 1 so that B ^ s * |α| ^ (p + 1) ≤ 1 / 2
  have htend_p : Tendsto (fun p : ℕ ↦ B ^ s * |α| ^ (p + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg α) hα_lt1).comp
      (tendsto_add_atTop_nat 1) |>.const_mul (B ^ s)
  obtain ⟨p₀, hp₀⟩ := Metric.tendsto_atTop.mp htend_p (1 / 2) (by norm_num)
  let p : ℕ := max 1 p₀
  have hp_pos : 1 ≤ p := le_max_left _ _
  have hp_small : B ^ s * |α| ^ (p + 1) ≤ 1 / 2 := by
    have h := hp₀ p (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  -- Construct integer auxiliary polynomial E(X, f(X)) with order M ≥ (p + 1) * p
  have htransQ : Transcendental ℚ[X] (f.map (Int.castRingHom ℚ)) :=
    mahlerSeries_transcendental_over_ratFunc hmah hirr ℚ
  obtain ⟨c, M, hM_ge, hM_ne, hM_zero⟩ := exists_int_aux_poly htransQ hp_pos
  let E : ℤ⟦X⟧ := ∑ i : Fin (p + 1), (intAuxPoly c i : ℤ⟦X⟧) * f ^ (i : ℕ)
  let rM : ℤ := PowerSeries.coeff M E
  have hrM_ne : (rM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
  have hrM_abs_pos : 0 < |(rM : ℝ)| := abs_pos.mpr hrM_ne
  obtain ⟨Ctail, hCtail_nn, htail⟩ := exists_tail_bound_int_aux c f hα_pos
    (fun x hx ↦ hconv x (hx.trans_lt hα_lt1)) hM_zero
  -- Define algebraic integers γ k ∈ K
  let γ : ℕ → K := fun k ↦
    ∑ i : Fin (p + 1),
      (∑ j : Fin (p + 1), (c (i, j) : K) * (m : K) ^ ((p - (j : ℕ)) * d ^ k)) *
        (q : K) ^ (p - (i : ℕ)) * (uZ k : K) ^ (p - (i : ℕ)) *
        ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K)) ^ (i : ℕ)
  have hγ_int : ∀ k : ℕ, IsIntegral ℤ (γ k) := fun k ↦ by
    dsimp [γ]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    have hz : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z ↦ by
      simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := z)
    have hn : ∀ n : ℕ, IsIntegral ℤ (n : K) := fun n ↦ by
      simpa using hz (n : ℤ)
    refine (((IsIntegral.sum _ fun j _ ↦ (hz _).mul ((hz _).pow _)).mul ((hn _).pow _)).mul
      ((hz _).pow _)).mul ((((hz _).mul hq_int).add ((hn _).mul (hz _))).pow _)
  -- Real embedding of γ k
  let Rval : ℕ → ℝ := fun k ↦
    ∑ i : Fin (p + 1), ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) *
      evalF (α ^ (d ^ k)) ^ (i : ℕ)
  have hγ_real : ∀ k : ℕ,
      ι (γ k) = (m : ℝ) ^ (p * d ^ k) * (q : ℝ) ^ p * (uZ k : ℝ) ^ p * Rval k := fun k ↦ by
    dsimp [γ, Rval]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : (i : ℕ) ≤ p := Nat.le_of_lt_succ i.2
    have hpoly_i : (∑ j : Fin (p + 1), (c (i, j) : ℝ) * (m : ℝ) ^ ((p - (j : ℕ)) * d ^ k)) =
        (m : ℝ) ^ (p * d ^ k) *
          ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) := by
      have hdeg : ((intAuxPoly c i).map (Int.castRingHom ℝ)).natDegree ≤ p := by
        refine (Polynomial.natDegree_map_le (p := intAuxPoly c i)).trans ?_
        dsimp [intAuxPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        exact Finset.sup_le fun j _ ↦
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.2)
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : (j : ℕ) ≤ p := Nat.le_of_lt_succ j.2
      have hcoeff : ((intAuxPoly c i).map (Int.castRingHom ℝ)).coeff (j : ℕ) = (c (i, j) : ℝ) := by
        rw [Polynomial.coeff_map, intAuxPoly, coeff_fin_sum_monomial, Int.coe_castRingHom]
      rw [hcoeff]
      simp only [α, inv_pow, ← pow_mul]
      rw [mul_left_comm]
      congr 1
      rw [mul_comm (d ^ k) (j : ℕ), show p * d ^ k =
        (p - (j : ℕ)) * d ^ k + (j : ℕ) * d ^ k by
        rw [← add_mul, Nat.sub_add_cancel hj_le], pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hm_ne), mul_one]
    have hι_β : ι βK = β := rfl
    have hlin : (vZ k : ℝ) * ((q : ℝ) * β) + (q : ℝ) * (wZ k : ℝ) =
        (q : ℝ) * ((uZ k : ℝ) * evalF (α ^ (d ^ k))) := by
      rw [hiter_rel k]
      ring
    simp only [map_mul, map_add, map_pow, map_sum, map_intCast, map_natCast, hι_β]
    rw [hpoly_i, hlin, mul_pow, mul_pow]
    have hqpow : (q : ℝ) ^ (p - (i : ℕ)) * (q : ℝ) ^ (i : ℕ) = (q : ℝ) ^ p := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    have hupow : (uZ k : ℝ) ^ (p - (i : ℕ)) * (uZ k : ℝ) ^ (i : ℕ) = (uZ k : ℝ) ^ p := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    calc
      (m : ℝ) ^ (p * d ^ k) * ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) *
          (q : ℝ) ^ (p - (i : ℕ)) * (uZ k : ℝ) ^ (p - (i : ℕ)) *
          ((q : ℝ) ^ (i : ℕ) * ((uZ k : ℝ) ^ (i : ℕ) * evalF (α ^ (d ^ k)) ^ (i : ℕ)))
          = (m : ℝ) ^ (p * d ^ k) * ((q : ℝ) ^ (p - (i : ℕ)) * (q : ℝ) ^ (i : ℕ)) *
              ((uZ k : ℝ) ^ (p - (i : ℕ)) * (uZ k : ℝ) ^ (i : ℕ)) *
              (((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) *
                evalF (α ^ (d ^ k)) ^ (i : ℕ)) := by ring
      _ = (m : ℝ) ^ (p * d ^ k) * (q : ℝ) ^ p * (uZ k : ℝ) ^ p *
            (((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) *
              evalF (α ^ (d ^ k)) ^ (i : ℕ)) := by rw [hqpow, hupow]
  -- Embedding bound for every φ : K →+* ℂ
  let CE : ℝ := 1 + ∑ ij : Fin (p + 1) × Fin (p + 1), |(c ij : ℝ)|
  have hCE_pos : 0 < CE := by
    have : 0 ≤ ∑ ij : Fin (p + 1) × Fin (p + 1), |(c ij : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hφ_bound : ∀ (k : ℕ) (φ : K →+* ℂ), ‖φ (γ k)‖ ≤ CE * B ^ (p * d ^ k) := fun k φ ↦ by
    obtain ⟨hu_b, hv_b, hw_b⟩ := huvw_bound k
    have hdk_pos : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hlin_b : ‖φ ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K))‖ ≤
        2 * H * B₀ ^ (d ^ k) := by
      have hqw : φ ((q : K) * (wZ k : K)) = (q : ℂ) * (wZ k : ℂ) := by
        rw [map_mul, map_natCast, map_intCast]
      rw [map_add, map_mul, map_intCast, hqw]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_intCast]
      have h1 : |(vZ k : ℝ)| * ‖φ ((q : K) * βK)‖ ≤ B₀ ^ (d ^ k) * H :=
        mul_le_mul hv_b (hφ_le_H φ) (norm_nonneg _) (by positivity)
      have h2 : (q : ℝ) * |(wZ k : ℝ)| ≤ H * B₀ ^ (d ^ k) :=
        mul_le_mul hq_le_H hw_b (abs_nonneg _) (by linarith)
      linarith
    have hqu_b : ‖φ ((q : K))‖ * ‖φ ((uZ k : K))‖ ≤ 2 * H * B₀ ^ (d ^ k) := by
      rw [map_natCast, map_intCast, Complex.norm_natCast, Complex.norm_intCast]
      have h1 : (q : ℝ) * |(uZ k : ℝ)| ≤ H * B₀ ^ (d ^ k) :=
        mul_le_mul hq_le_H hu_b (abs_nonneg _) (by linarith)
      have h2 : 0 ≤ H * B₀ ^ (d ^ k) := by positivity
      linarith
    have h2H_pow : (2 * H) ^ p ≤ (2 * H) ^ (p * d ^ k) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right p (by omega))
    dsimp [γ]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ i : Fin (p + 1),
        ‖φ ((∑ j : Fin (p + 1), (c (i, j) : K) * (m : K) ^ ((p - (j : ℕ)) * d ^ k)) *
          (q : K) ^ (p - (i : ℕ)) * (uZ k : K) ^ (p - (i : ℕ)) *
          ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K)) ^ (i : ℕ))‖ ≤
        (∑ j : Fin (p + 1), |(c (i, j) : ℝ)|) * B ^ (p * d ^ k) := fun i ↦ by
      have hi_le : (i : ℕ) ≤ p := Nat.le_of_lt_succ i.2
      rw [map_mul, map_mul, map_mul, norm_mul, norm_mul, norm_mul, map_pow, map_pow, map_pow,
        norm_pow, norm_pow, norm_pow]
      have hsum_j : ‖φ (∑ j : Fin (p + 1), (c (i, j) : K) * (m : K) ^ ((p - (j : ℕ)) * d ^ k))‖ ≤
          (∑ j : Fin (p + 1), |(c (i, j) : ℝ)|) * |(m : ℝ)| ^ (p * d ^ k) := by
        rw [map_sum]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [map_mul, map_pow, map_intCast, map_intCast, norm_mul, norm_pow,
          Complex.norm_intCast, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.sub_le p _))) (abs_nonneg _)
      have hmid : ‖φ (q : K)‖ ^ (p - (i : ℕ)) * ‖φ (uZ k : K)‖ ^ (p - (i : ℕ)) *
          ‖φ ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K))‖ ^ (i : ℕ) ≤
          (2 * H * B₀ ^ (d ^ k)) ^ p := by
        rw [← mul_pow]
        calc
          (‖φ (q : K)‖ * ‖φ (uZ k : K)‖) ^ (p - (i : ℕ)) *
              ‖φ ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K))‖ ^ (i : ℕ)
              ≤ (2 * H * B₀ ^ (d ^ k)) ^ (p - (i : ℕ)) * (2 * H * B₀ ^ (d ^ k)) ^ (i : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hqu_b _)
              (pow_le_pow_left₀ (norm_nonneg _) hlin_b _) (by positivity) (by positivity)
          _ = (2 * H * B₀ ^ (d ^ k)) ^ p := by rw [← pow_add, Nat.sub_add_cancel hi_le]
      have hmul_B : |(m : ℝ)| ^ (p * d ^ k) * (2 * H * B₀ ^ (d ^ k)) ^ p ≤ B ^ (p * d ^ k) := by
        rw [mul_pow, ← pow_mul, mul_comm (d ^ k) p]
        have hB_exp : B ^ (p * d ^ k) =
            (2 * H) ^ (p * d ^ k) * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) := by
          dsimp [B]; rw [mul_pow, mul_pow]
        rw [hB_exp]
        calc
          |(m : ℝ)| ^ (p * d ^ k) * ((2 * H) ^ p * B₀ ^ (p * d ^ k))
              = (2 * H) ^ p * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) := by ring
          _ ≤ (2 * H) ^ (p * d ^ k) * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2H_pow (by positivity))
              (by positivity)
      calc
        ‖φ (∑ j : Fin (p + 1), (c (i, j) : K) * (m : K) ^ ((p - (j : ℕ)) * d ^ k))‖ *
            ‖φ (q : K)‖ ^ (p - (i : ℕ)) * ‖φ (uZ k : K)‖ ^ (p - (i : ℕ)) *
            ‖φ ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K))‖ ^ (i : ℕ)
            = ‖φ (∑ j : Fin (p + 1), (c (i, j) : K) *
                (m : K) ^ ((p - (j : ℕ)) * d ^ k))‖ *
              (‖φ (q : K)‖ ^ (p - (i : ℕ)) * ‖φ (uZ k : K)‖ ^ (p - (i : ℕ)) *
                ‖φ ((vZ k : K) * ((q : K) * βK) + (q : K) * (wZ k : K))‖ ^ (i : ℕ)) := by ring
        _ ≤ ((∑ j : Fin (p + 1), |(c (i, j) : ℝ)|) * |(m : ℝ)| ^ (p * d ^ k)) *
              (2 * H * B₀ ^ (d ^ k)) ^ p :=
            mul_le_mul hsum_j hmid (by positivity) (by positivity)
        _ = (∑ j : Fin (p + 1), |(c (i, j) : ℝ)|) *
              (|(m : ℝ)| ^ (p * d ^ k) * (2 * H * B₀ ^ (d ^ k)) ^ p) := by ring
        _ ≤ (∑ j : Fin (p + 1), |(c (i, j) : ℝ)|) * B ^ (p * d ^ k) :=
            mul_le_mul_of_nonneg_left hmul_B (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans ?_
    rw [← Finset.sum_mul, ← Fintype.sum_prod_type']
    exact mul_le_mul_of_nonneg_right (by dsimp [CE]; linarith) (by positivity)
  -- Choose k large enough to get contradiction with 1 ≤ ∏ φ, ‖φ (γ k)‖
  let Ctot : ℝ := 2 * |(rM : ℝ)| * (q : ℝ) ^ p * CE ^ (s - 1)
  have htend_tail : Tendsto (fun k : ℕ ↦ Ctail * |α| ^ (d ^ k)) atTop (𝓝 0) := by
    have hdk : Tendsto (fun k : ℕ ↦ d ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by omega)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg α) hα_lt1).comp hdk).const_mul
      Ctail
  have htend_half : Tendsto (fun k : ℕ ↦ Ctot * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      ).const_mul Ctot
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp htend_tail (|(rM : ℝ)| / 2) (by linarith)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp htend_half 1 one_pos
  let k : ℕ := max k₁ k₂
  have htail_k : Ctail * |α| ^ (d ^ k) < |(rM : ℝ)| / 2 := by
    have h := hk₁ k (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hhalf_k : Ctot * (1 / 2 : ℝ) ^ k < 1 := by
    have h := hk₂ k (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hxk_le : |α ^ (d ^ k)| ≤ |α| := by
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg α) hα_lt1.le (pow_ne_zero k hd0)
  have hR_tail := htail hxk_le
  rw [abs_pow, ← pow_mul, mul_comm (d ^ k) M,
    show Ctail * (|α| ^ d ^ k) ^ (M + 1) = Ctail * |α| ^ ((M + 1) * d ^ k) by
      rw [← pow_mul, mul_comm (d ^ k) (M + 1)]] at hR_tail
  have hR_ne : Rval k ≠ 0 := by
    intro h0
    dsimp [Rval] at h0
    rw [h0, zero_sub, abs_neg, abs_mul, abs_pow,
      show (M + 1) * d ^ k = M * d ^ k + d ^ k by ring, pow_add] at hR_tail
    have hpos : 0 < |α| ^ (M * d ^ k) := pow_pos hα_pos _
    have hlt : Ctail * (|α| ^ (M * d ^ k) * |α| ^ (d ^ k)) < |(rM : ℝ)| * |α| ^ (M * d ^ k) := by
      have : Ctail * |α| ^ (d ^ k) < |(rM : ℝ)| := by linarith
      nlinarith
    linarith
  have hR_upper : |Rval k| ≤ 2 * |(rM : ℝ)| * |α| ^ (M * d ^ k) := by
    have htri : |Rval k| ≤ |(rM : ℝ) * α ^ (M * d ^ k)| +
        |Rval k - (rM : ℝ) * α ^ (M * d ^ k)| := by
      have := abs_add_le ((rM : ℝ) * α ^ (M * d ^ k)) (Rval k - (rM : ℝ) * α ^ (M * d ^ k))
      simpa [add_sub_cancel] using this
    rw [abs_mul, abs_pow] at htri
    rw [show (M + 1) * d ^ k = M * d ^ k + d ^ k by ring, pow_add] at hR_tail
    have hpos : 0 < |α| ^ (M * d ^ k) := pow_pos hα_pos _
    have hbound1 : Ctail * (|α| ^ (M * d ^ k) * |α| ^ (d ^ k)) ≤
        |(rM : ℝ)| * |α| ^ (M * d ^ k) := by
      nlinarith
    have hbound2 : |Rval k - (rM : ℝ) * α ^ (M * d ^ k)| ≤ |(rM : ℝ)| * |α| ^ (M * d ^ k) := by
      have heq1 : Rval k - (rM : ℝ) * α ^ (M * d ^ k) =
          ∑ i : Fin (p + 1), ((intAuxPoly c i).map (Int.castRingHom ℝ)).eval (α ^ (d ^ k)) *
            (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (α ^ (d ^ k)) ^ n) ^ (i : ℕ) -
          ((PowerSeries.coeff M E : ℤ) : ℝ) * α ^ (M * d ^ k) := rfl
      rw [heq1]
      exact hR_tail.trans hbound1
    linarith
  have hγ_ne : γ k ≠ 0 := by
    intro h0
    have h := hγ_real k
    rw [h0, map_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hm_ne)
      (pow_ne_zero p (Nat.cast_ne_zero.mpr (by omega))))
      (pow_ne_zero p (Int.cast_ne_zero.mpr (huZ_ne k)))) hR_ne h.symm
  -- Combine lower bound 1 ≤ ∏ φ, ‖φ (γ k)‖ with upper bound < 1
  have hlower : (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ (γ k)‖ :=
    one_le_prod_embeddings_of_isIntegral (hγ_int k) hγ_ne
  let φ₀ : K →+* ℂ := Complex.ofRealHom.comp ι
  have hφ₀_le : ‖φ₀ (γ k)‖ ≤ 2 * |(rM : ℝ)| * (q : ℝ) ^ p * B ^ (p * d ^ k) *
      |α| ^ ((p + 1) * (p * d ^ k)) := by
    have hnorm0 : ‖φ₀ (γ k)‖ = |ι (γ k)| := by
      change ‖Complex.ofRealHom (ι (γ k))‖ = _
      rw [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm0, hγ_real k, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
      show |(q : ℝ)| = (q : ℝ) from abs_of_nonneg (Nat.cast_nonneg q)]
    have hu_b := (huvw_bound k).1
    have hα_mono : |α| ^ (M * d ^ k) ≤ |α| ^ ((p + 1) * (p * d ^ k)) := by
      rw [← mul_assoc]
      exact pow_le_pow_of_le_one (abs_nonneg α) hα_lt1.le (Nat.mul_le_mul_right _ hM_ge)
    have hmB_le : |(m : ℝ)| ^ (p * d ^ k) * |(uZ k : ℝ)| ^ p ≤ B ^ (p * d ^ k) := by
      have hu_p : |(uZ k : ℝ)| ^ p ≤ B₀ ^ (p * d ^ k) := by
        rw [mul_comm p (d ^ k), pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) hu_b p
      have h2H_ge1 : (1 : ℝ) ≤ (2 * H) ^ (p * d ^ k) := one_le_pow₀ (by linarith)
      have hB_exp : B ^ (p * d ^ k) =
          (2 * H) ^ (p * d ^ k) * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) := by
        dsimp [B]; rw [mul_pow, mul_pow]
      rw [hB_exp]
      calc
        |(m : ℝ)| ^ (p * d ^ k) * |(uZ k : ℝ)| ^ p
            ≤ 1 * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hu_p (by positivity)
        _ ≤ (2 * H) ^ (p * d ^ k) * |(m : ℝ)| ^ (p * d ^ k) * B₀ ^ (p * d ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2H_ge1 (by positivity))
            (by positivity)
    calc
      |(m : ℝ)| ^ (p * d ^ k) * (q : ℝ) ^ p * |(uZ k : ℝ)| ^ p * |Rval k|
          = (q : ℝ) ^ p * (|(m : ℝ)| ^ (p * d ^ k) * |(uZ k : ℝ)| ^ p) * |Rval k| := by ring
      _ ≤ (q : ℝ) ^ p * B ^ (p * d ^ k) * (2 * |(rM : ℝ)| * |α| ^ (M * d ^ k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmB_le (by positivity)) hR_upper
            (abs_nonneg _) (by positivity)
      _ ≤ (q : ℝ) ^ p * B ^ (p * d ^ k) * (2 * |(rM : ℝ)| * |α| ^ ((p + 1) * (p * d ^ k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_mono (by positivity))
            (by positivity)
      _ = 2 * |(rM : ℝ)| * (q : ℝ) ^ p * B ^ (p * d ^ k) * |α| ^ ((p + 1) * (p * d ^ k)) := by
          ring
  have hcard_erase : (Finset.univ.erase φ₀).card = s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ φ₀), Finset.card_univ,
      Fintype.card_congr (RingHom.equivRatAlgHom K ℂ), AlgHom.card ℚ K ℂ]
  have herase_prod : ∏ φ ∈ Finset.univ.erase φ₀, ‖φ (γ k)‖ ≤
      CE ^ (s - 1) * (B ^ (s - 1)) ^ (p * d ^ k) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun φ _ ↦ hφ_bound k φ).trans_eq <| by
      rw [Finset.prod_const, hcard_erase, mul_pow, ← pow_mul, ← pow_mul, mul_comm (p * d ^ k)]
  have hupper : ∏ φ : K →+* ℂ, ‖φ (γ k)‖ ≤ Ctot * (1 / 2 : ℝ) ^ k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φ₀)]
    have hprod_le := mul_le_mul hφ₀_le herase_prod
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have hB_comb : B ^ (p * d ^ k) * (B ^ (s - 1)) ^ (p * d ^ k) *
        |α| ^ ((p + 1) * (p * d ^ k)) = (B ^ s * |α| ^ (p + 1)) ^ (p * d ^ k) := by
      have hs1 : 1 + (s - 1) = s := by omega
      have hB_s : B ^ (p * d ^ k) * (B ^ (s - 1)) ^ (p * d ^ k) = (B ^ s) ^ (p * d ^ k) := by
        rw [← pow_mul B (s - 1), ← pow_add,
          show p * d ^ k + (s - 1) * (p * d ^ k) = s * (p * d ^ k) by
            calc p * d ^ k + (s - 1) * (p * d ^ k) = (1 + (s - 1)) * (p * d ^ k) := by ring
              _ = s * (p * d ^ k) := by rw [hs1],
          pow_mul]
      rw [hB_s, pow_mul |α| (p + 1) (p * d ^ k), ← mul_pow]
    have hk_le_pdk : k ≤ p * d ^ k :=
      ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hd k)).trans
        (Nat.le_mul_of_pos_left _ hp_pos)
    have hhalf_le : (B ^ s * |α| ^ (p + 1)) ^ (p * d ^ k) ≤ (1 / 2 : ℝ) ^ k :=
      (pow_le_pow_left₀ (by positivity) hp_small _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_pdk)
    have hrew : 2 * |(rM : ℝ)| * (q : ℝ) ^ p * B ^ (p * d ^ k) * |α| ^ ((p + 1) * (p * d ^ k)) *
        (CE ^ (s - 1) * (B ^ (s - 1)) ^ (p * d ^ k)) =
        Ctot * (B ^ s * |α| ^ (p + 1)) ^ (p * d ^ k) := by
      dsimp [Ctot]
      rw [← hB_comb]
      ring
    rw [hrew] at hprod_le
    exact hprod_le.trans (mul_le_mul_of_nonneg_left hhalf_le (by positivity))
  linarith

/-! ### Section 4: Fredholm Series, Thue–Morse Product, and Rational Witness -/

/-- The Mahler–Fredholm lacunary formal power series `∑_{n ≥ 0} X^{d^n} ∈ R⟦X⟧`. -/
noncomputable def fredholmPowerSeries (R : Type*) [Semiring R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ^ Nat.log d m = m then 1 else 0

/-- Definitional characterization of `fredholmPowerSeries`. -/
theorem fredholmPowerSeries_def (R : Type*) [Semiring R] (d : ℕ) :
    fredholmPowerSeries R d =
      PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ^ Nat.log d m = m then 1 else 0 := by rfl

/-- At every power `d ^ n` with `2 ≤ d`, the coefficient of `fredholmPowerSeries R d` is `1`. -/
@[simp]
theorem coeff_fredholmPowerSeries_pow {R : Type*} [Semiring R] {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    PowerSeries.coeff (d ^ n) (fredholmPowerSeries R d) = 1 := by
  simp [fredholmPowerSeries, Nat.one_le_pow n d (by omega), Nat.log_pow (by omega : 1 < d) n]

/-- At any exponent `m` that is not a power of `d`, the coefficient of `fredholmPowerSeries R d`
is `0`. -/
theorem coeff_fredholmPowerSeries_of_forall_ne {R : Type*} [Semiring R] {d m : ℕ}
    (hm : ∀ n : ℕ, d ^ n ≠ m) :
    PowerSeries.coeff m (fredholmPowerSeries R d) = 0 := by
  simp [fredholmPowerSeries, hm (Nat.log d m)]

/-- Functoriality of `fredholmPowerSeries` under ring homomorphisms. -/
@[simp]
theorem map_fredholmPowerSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (d : ℕ) :
    (fredholmPowerSeries R d).map φ = fredholmPowerSeries S d := by
  ext m
  simp only [fredholmPowerSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma summable_pow_pow_of_abs_lt_one_local {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ x ^ (d ^ n) := by
  refine Summable.of_norm ((summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.lt_pow_self (by omega : 1 < d)).le

private lemma fredholmPowerSeries_not_rational {d : ℕ} (hd : 2 ≤ d) (u v : ℚ[X]) (hv : v ≠ 0) :
    (v : ℚ⟦X⟧) * (fredholmPowerSeries ℤ d).map (Int.castRingHom ℚ) ≠ (u : ℚ⟦X⟧) := by
  intro heq
  rw [map_fredholmPowerSeries] at heq
  set D := max u.natDegree v.natDegree
  have hdk_gt : D < d ^ (D + 1) := lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by omega : 1 < d))
  have hm := congr_arg (PowerSeries.coeff (d ^ (D + 1) + v.natDegree)) heq
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    PowerSeries.coeff_mul] at hm
  have hsingle : ∑ p ∈ Finset.antidiagonal (d ^ (D + 1) + v.natDegree),
      PowerSeries.coeff p.1 (v : ℚ⟦X⟧) * PowerSeries.coeff p.2 (fredholmPowerSeries ℚ d) =
      v.leadingCoeff := by
    rw [Finset.sum_eq_single (v.natDegree, d ^ (D + 1))]
    · rw [Polynomial.coeff_coe, Polynomial.coeff_natDegree,
        coeff_fredholmPowerSeries_pow hd (D + 1), mul_one]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : v.natDegree < p.1
      · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hp1, zero_mul]
      · have hnotpow : ∀ n : ℕ, d ^ n ≠ p.2 := by
          intro n hn
          rcases lt_trichotomy n (D + 1) with hlt | rfl | hgt
          · have : d ^ n < d ^ (D + 1) := Nat.pow_lt_pow_right (by omega) hlt; omega
          · exact hne (Prod.ext (by omega) hn.symm)
          · have h1 : d ^ (D + 1) * d ≤ d ^ n := by
              rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hgt
            have : 2 * d ^ (D + 1) ≤ d ^ (D + 1) * d := by nlinarith
            omega
        rw [coeff_fredholmPowerSeries_of_forall_ne hnotpow, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  rw [hsingle] at hm
  exact Polynomial.leadingCoeff_ne_zero.mpr hv hm

/-- The Mahler–Fredholm formal power series `∑_{n ≥ 0} X^{d^n}` satisfies the rank-one Mahler
functional equation `F_d(X^d) = F_d(X) - X`. -/
theorem fredholmSeries_isRankOneMahlerSeries {d : ℕ} (hd : 2 ≤ d) :
    IsRankOneMahlerSeries d (fredholmPowerSeries ℤ d) 1 (-RatFunc.X) := by
  have heq : ∀ hd0 : d ≠ 0,
      ((1 : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.expand d hd0 ((fredholmPowerSeries ℤ d).map (Int.castRingHom ℚ)) =
      ((1 : ℚ[X]) : ℚ⟦X⟧) * (fredholmPowerSeries ℤ d).map (Int.castRingHom ℚ) +
        ((-Polynomial.X : ℚ[X]) : ℚ⟦X⟧) := by
    intro hd0
    rw [Polynomial.coe_one, one_mul, one_mul, map_fredholmPowerSeries]
    ext m
    rw [PowerSeries.coeff_expand, map_add, Polynomial.coeff_coe, Polynomial.coeff_neg,
      Polynomial.coeff_X]
    by_cases hm : ∃ n : ℕ, d ^ n = m
    · obtain ⟨n, rfl⟩ := hm
      rcases n with _ | n
      · simp only [pow_zero, ite_true]
        split_ifs with hdvd
        · exfalso; have := Nat.le_of_dvd one_pos hdvd; omega
        · rw [show (PowerSeries.coeff 1) (fredholmPowerSeries ℚ d) = 1 by
            simpa only [pow_zero] using coeff_fredholmPowerSeries_pow (R := ℚ) hd 0]; ring
      · have hdvd : d ∣ d ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_left d _
        have hne1 : d ^ (n + 1) ≠ 1 := by
          have : d ≤ d ^ (n + 1) := Nat.le_self_pow (by omega) d; omega
        rw [ite_eq_left hdvd, ite_eq_right (Ne.symm hne1),
          pow_succ', Nat.mul_div_cancel_left _ (by omega),
          coeff_fredholmPowerSeries_pow hd n]
        have hsucc := coeff_fredholmPowerSeries_pow (R := ℚ) hd (n + 1)
        rw [pow_succ'] at hsucc; rw [hsucc]; ring
    · push Not at hm
      have hne1 : m ≠ 1 := fun h1 ↦ hm 0 (by simp [h1])
      rw [coeff_fredholmPowerSeries_of_forall_ne hm]
      split_ifs with hdvd h1 h1
      · exact absurd h1.symm hne1
      · obtain ⟨k, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ (by omega), coeff_fredholmPowerSeries_of_forall_ne
          fun n hn ↦ hm (n + 1) (by rw [pow_succ', hn])]; ring
      · exact absurd h1.symm hne1
      · ring
  simpa only [map_one, map_neg, RatFunc.algebraMap_X, div_one] using
    IsRankOneMahlerSeries.of_poly_eq hd one_ne_zero heq

/-- Transcendence of the Mahler–Fredholm series `∑' n, (1 / b) ^ (d ^ n)` at every reciprocal
integer `1 / b` with `2 ≤ |b|` and `2 ≤ d`, proved from the general rank-one Mahler theorem. -/
theorem fredholmSeries_invInt_transcendental {d : ℕ} (hd : 2 ≤ d) {b : ℤ} (hb : 2 ≤ |b|) :
    Transcendental ℚ (∑' n : ℕ, ((b : ℝ)⁻¹) ^ (d ^ n)) := by
  have hmah := fredholmSeries_isRankOneMahlerSeries hd
  have hirr : ∀ u v : ℚ[X], v ≠ 0 →
      (v : ℚ⟦X⟧) * (fredholmPowerSeries ℤ d).map (Int.castRingHom ℚ) ≠ (u : ℚ⟦X⟧) :=
    fredholmPowerSeries_not_rational hd
  have hconv : ∀ x : ℝ, |x| < 1 → Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (fredholmPowerSeries ℤ d) : ℤ) : ℝ) * x ^ n‖ :=
    fun x hx ↦ (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [fredholmPowerSeries_def, PowerSeries.coeff_mk]
        split_ifs <;> simp
  have h1_den : (1 : RatFunc ℚ).denom = 1 := by simp
  have hX_den : (-RatFunc.X : RatFunc ℚ).denom = 1 := by
    have : (-RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (-Polynomial.X) := by
      simp only [map_neg, RatFunc.algebraMap_X]
    rw [this, RatFunc.denom_algebraMap]
  have htr := mahlerSeries_transcendental_at_invInt hmah hirr hconv hb
    (fun _ ↦ by simp [h1_den]) (fun _ ↦ by rw [hX_den]; simp)
  have hval : (∑' n : ℕ, ((PowerSeries.coeff n (fredholmPowerSeries ℤ d) : ℤ) : ℝ) *
      ((b : ℝ)⁻¹) ^ n) = ∑' n : ℕ, ((b : ℝ)⁻¹) ^ (d ^ n) := by
    have hb_lt : |((b : ℝ)⁻¹)| < 1 := by
      have : (2 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hb
      rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hhs : HasSum (fun n : ℕ ↦ ((b : ℝ)⁻¹) ^ (d ^ n))
        (∑' n : ℕ, ((b : ℝ)⁻¹) ^ (d ^ n)) :=
      (summable_pow_pow_of_abs_lt_one_local hd hb_lt).hasSum
    have hcomp : ((fun m : ℕ ↦ ((PowerSeries.coeff m (fredholmPowerSeries ℤ d) : ℤ) : ℝ) *
        ((b : ℝ)⁻¹) ^ m) ∘ (fun n : ℕ ↦ d ^ n)) = fun n : ℕ ↦ ((b : ℝ)⁻¹) ^ (d ^ n) := by
      ext n; simp [coeff_fredholmPowerSeries_pow hd n]
    have hhs' : HasSum ((fun m : ℕ ↦
        ((PowerSeries.coeff m (fredholmPowerSeries ℤ d) : ℤ) : ℝ) * ((b : ℝ)⁻¹) ^ m) ∘
        (fun n : ℕ ↦ d ^ n)) (∑' n : ℕ, ((b : ℝ)⁻¹) ^ (d ^ n)) :=
      hcomp ▸ hhs
    exact ((Function.Injective.hasSum_iff (Nat.pow_right_injective hd) fun m hm ↦ by
      rw [coeff_fredholmPowerSeries_of_forall_ne (fun n hn ↦ hm ⟨n, hn⟩), Int.cast_zero,
        zero_mul]).mp hhs').tsum_eq
  rwa [hval] at htr

/-- The Thue–Morse generating power series `∑_{n ≥ 0} (-1)^{s_2(n)} X^n` satisfies the rank-one
Mahler functional equation `T(X^2) = (1 - X)⁻¹ T(X)`. -/
theorem thueMorseSeries_isRankOneMahlerSeries :
    IsRankOneMahlerSeries 2 (PowerSeries.mk TauCeti.thueMorseSign)
      ((1 : RatFunc ℚ) / (1 - RatFunc.X)) 0 := by
  have hD : (1 - Polynomial.X : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun P : ℚ[X] ↦ P.eval 0) h0
    simp at this
  have heq : ∀ hd0 : (2 : ℕ) ≠ 0,
      ((1 - Polynomial.X : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.expand 2 hd0 ((PowerSeries.mk TauCeti.thueMorseSign).map (Int.castRingHom ℚ)) =
      ((1 : ℚ[X]) : ℚ⟦X⟧) * (PowerSeries.mk TauCeti.thueMorseSign).map (Int.castRingHom ℚ) +
        ((0 : ℚ[X]) : ℚ⟦X⟧) := by
    intro hd0
    rw [Polynomial.coe_one, Polynomial.coe_zero, one_mul, add_zero]
    ext m
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by omega
      rw [h2k, PowerSeries.coeff_expand, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right 2 k)).elim),
        Nat.mul_div_cancel_left k (by omega), PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rcases k with _ | k
      · simp [TauCeti.thueMorseSign_zero]
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand,
          ite_eq_right_iff.mpr (fun h ↦ ((by omega : ¬ 2 ∣ 2 * k + 1) h).elim), sub_zero]
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, TauCeti.thueMorseSign_two_mul]
    · rw [PowerSeries.coeff_expand,
        ite_eq_right_iff.mpr (fun h ↦ ((by omega : ¬ 2 ∣ 2 * k + 1) h).elim),
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand,
        ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right 2 k)).elim),
        Nat.mul_div_cancel_left k (by omega), PowerSeries.coeff_map, PowerSeries.coeff_mk,
        zero_sub, TauCeti.thueMorseSign_two_mul_add_one, map_neg]
  have hres := IsRankOneMahlerSeries.of_poly_eq (by omega : 2 ≤ 2) hD heq
  simpa only [map_one, map_sub, RatFunc.algebraMap_X, map_zero, zero_div] using hres

/-- Transcendence of the Thue–Morse infinite product `∏' j, (1 - (1 / b) ^ (2 ^ j))` at every
reciprocal integer `1 / b` with `2 ≤ |b|`, proved from the general rank-one Mahler theorem. -/
theorem thueMorseProduct_invInt_transcendental {b : ℤ} (hb : 2 ≤ |b|) :
    Transcendental ℚ (∏' j : ℕ, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j))) := by
  let T : ℤ⟦X⟧ := PowerSeries.mk TauCeti.thueMorseSign
  have hmah := thueMorseSeries_isRankOneMahlerSeries
  have hirr : ∀ u v : ℚ[X], v ≠ 0 →
      (v : ℚ⟦X⟧) * T.map (Int.castRingHom ℚ) ≠ (u : ℚ⟦X⟧) := by
    intro u v hv heq
    let P : Fin 2 → ℂ[X] := ![-(u.map (algebraMap ℚ ℂ)), v.map (algebraMap ℚ ℂ)]
    have hP0 : ∀ z : ℂ, ‖z‖ < 1 →
        ∑ i : Fin 2, (P i).eval z * Complex.thueMorseSeries z ^ (i : ℕ) = 0 := by
      intro z hz
      have hconv_z : Summable fun n : ℕ ↦ ‖(TauCeti.thueMorseSign n : ℂ) * z ^ n‖ := by
        refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        have hsign : ‖(TauCeti.thueMorseSign n : ℂ)‖ = 1 := by
          rw [Complex.norm_intCast, ← Int.cast_abs, TauCeti.abs_thueMorseSign, Int.cast_one]
        rw [norm_mul, hsign, one_mul, norm_pow]
      have hheq := congr_arg (PowerSeries.map (algebraMap ℚ ℂ)) heq
      have hv_eq : ((v.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) * T.map (Int.castRingHom ℂ) =
          ((u.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
        have hmap_T : (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
            T.map (Int.castRingHom ℂ) := by ext n; simp
        have hmap_poly : ∀ p : ℚ[X], ((p : ℚ⟦X⟧)).map (algebraMap ℚ ℂ) =
            ((p.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) := fun p ↦ by ext n; simp
        simpa only [map_mul, hmap_T, hmap_poly] using hheq
      have hsum_v : Summable fun m : ℕ ↦
          ‖PowerSeries.coeff m ((v.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) * z ^ m‖ := by
        refine summable_of_ne_finset_zero
          (s := Finset.range ((v.map (algebraMap ℚ ℂ)).natDegree + 1)) fun m hm ↦ ?_
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul, norm_zero]
      have htsum_v : (∑' m : ℕ, PowerSeries.coeff m ((v.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
          z ^ m) = (v.map (algebraMap ℚ ℂ)).eval z := by
        rw [tsum_eq_sum (s := Finset.range ((v.map (algebraMap ℚ ℂ)).natDegree + 1))]
        · rw [Polynomial.eval_eq_sum_range]; simp
        · intro m hm
          rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
            (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul]
      have htsum_u : (∑' m : ℕ, PowerSeries.coeff m ((u.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
          z ^ m) = (u.map (algebraMap ℚ ℂ)).eval z := by
        rw [tsum_eq_sum (s := Finset.range ((u.map (algebraMap ℚ ℂ)).natDegree + 1))]
        · rw [Polynomial.eval_eq_sum_range]; simp
        · intro m hm
          rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
            (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul]
      have hterm : ∀ m : ℕ, PowerSeries.coeff m
          (((v.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) * T.map (Int.castRingHom ℂ)) * z ^ m =
          ∑ kl ∈ Finset.antidiagonal m,
            (PowerSeries.coeff kl.1 ((v.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) * z ^ kl.1) *
              (PowerSeries.coeff kl.2 (T.map (Int.castRingHom ℂ)) * z ^ kl.2) := fun m ↦ by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun kl hkl ↦ by
          rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
      have hconv_T : Summable fun m : ℕ ↦
          ‖PowerSeries.coeff m (T.map (Int.castRingHom ℂ)) * z ^ m‖ := by
        simpa [T] using hconv_z
      have hmul_tsum := (tsum_congr hterm).trans
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_v hconv_T).symm
      rw [hv_eq, htsum_u, htsum_v] at hmul_tsum
      have hT_tsum : (∑' m : ℕ, PowerSeries.coeff m (T.map (Int.castRingHom ℂ)) * z ^ m) =
          Complex.thueMorseSeries z := by
        rw [Complex.thueMorseSeries_def]; exact tsum_congr fun n ↦ by simp [T]
      rw [hT_tsum] at hmul_tsum
      rw [Fin.sum_univ_two]
      simp only [P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, pow_zero, mul_one, Nat.one_mod, pow_one, Polynomial.eval_neg]
      linear_combination -hmul_tsum
    have hv_zero := Complex.not_exists_polynomial_thueMorseSeries hP0 1
    exact hv (Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by simpa [P] using hv_zero))
  have hconv : ∀ x : ℝ, |x| < 1 →
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n T : ℤ) : ℝ) * x ^ n‖ := fun x hx ↦
    (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
          show PowerSeries.coeff n T = TauCeti.thueMorseSign n by simp [T],
          ← Int.cast_abs, TauCeti.abs_thueMorseSign, Int.cast_one, one_mul]
  -- Nonvanishing of a.num, a.denom, b.denom for a = 1 / (1 - X), b = 0
  set a : RatFunc ℚ := (1 : RatFunc ℚ) / (1 - RatFunc.X)
  have ha_rel : a.num * (1 - Polynomial.X) = a.denom := by
    have h := ratFunc_num_mul_eq (r := a) (N := (1 : ℚ[X])) (D := 1 - Polynomial.X)
      (fun h0 ↦ by have := congr_arg (fun P : ℚ[X] ↦ P.eval 0) h0; simp at this)
      (by simp only [a, map_one, map_sub, RatFunc.algebraMap_X])
    simpa using h
  have ha_num_unit : IsUnit a.num :=
    (RatFunc.isCoprime_num_denom a).isUnit_of_dvd' dvd_rfl ⟨1 - Polynomial.X, ha_rel.symm⟩
  obtain ⟨c, hc_ne, hc_eq⟩ : ∃ c : ℚ, c ≠ 0 ∧ a.num = Polynomial.C c := by
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit ha_num_unit
    refine ⟨a.num.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
    intro h0
    apply ha_num_unit.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
  have ha_num : ∀ k : ℕ, (a.num.map (algebraMap ℚ ℝ)).eval (((b : ℝ)⁻¹) ^ (2 ^ k)) ≠ 0 :=
    fun k ↦ by
      rw [hc_eq, Polynomial.map_C, Polynomial.eval_C]
      exact (map_ne_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mpr hc_ne
  have ha_den : ∀ k : ℕ, (a.denom.map (algebraMap ℚ ℝ)).eval (((b : ℝ)⁻¹) ^ (2 ^ k)) ≠ 0 :=
    fun k ↦ by
      rw [← ha_rel, Polynomial.map_mul, Polynomial.eval_mul]
      refine mul_ne_zero (ha_num k) ?_
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      have hlt : |((b : ℝ)⁻¹) ^ (2 ^ k)| < 1 := by
        have hb_ge : (2 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hb
        rw [abs_pow, abs_inv]
        exact pow_lt_one₀ (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ (by linarith))
          (pow_ne_zero k (by omega))
      linarith [(abs_lt.mp hlt).2]
  have hb_den : ∀ k : ℕ, ((0 : RatFunc ℚ).denom.map (algebraMap ℚ ℝ)).eval
      (((b : ℝ)⁻¹) ^ (2 ^ k)) ≠ 0 := fun _ ↦ by
    have h0 : (0 : RatFunc ℚ).denom = 1 := RatFunc.denom_zero
    simp [h0]
  have htr := mahlerSeries_transcendental_at_invInt hmah hirr hconv hb ha_den hb_den
  -- Identify the power series sum with the infinite product ∏' j, (1 - (1 / b) ^ (2 ^ j))
  have hb_lt : |((b : ℝ)⁻¹)| < 1 := by
    have : (2 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hb
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hmult : Multipliable fun j : ℕ ↦ (1 - ((b : ℝ)⁻¹) ^ (2 ^ j)) := by
    have hsum : Summable fun j : ℕ ↦ -(((b : ℝ)⁻¹) ^ (2 ^ j)) :=
      (summable_pow_pow_of_abs_lt_one_local (by omega) hb_lt).neg
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum
  have htend_prod : Tendsto (fun K : ℕ ↦ ∏ j ∈ Finset.range K, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j)))
      atTop (𝓝 (∏' j : ℕ, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j)))) :=
    hmult.hasProd.tendsto_prod_nat
  have htend_series : Tendsto (fun K : ℕ ↦ ∏ j ∈ Finset.range K, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j)))
      atTop (𝓝 (Real.thueMorseSeries ((b : ℝ)⁻¹))) := by
    have hc := Complex.tendsto_prod_one_sub_pow_two_pow (z := (((b : ℝ)⁻¹ : ℝ) : ℂ))
      (by simpa [Complex.norm_real] using hb_lt)
    rw [← Real.thueMorseSeries_ofReal] at hc
    exact (Complex.continuous_re.continuousAt.tendsto.comp hc).congr fun K ↦ by
      have hrew : (∏ j ∈ Finset.range K, (1 - ((((b : ℝ)⁻¹ : ℝ) : ℂ) ^ (2 ^ j)))) =
          ((∏ j ∈ Finset.range K, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; rfl
      change (∏ j ∈ Finset.range K, (1 - ((((b : ℝ)⁻¹ : ℝ) : ℂ) ^ (2 ^ j)))).re = _
      rw [hrew, Complex.ofReal_re]
  have hprod_eq : (∏' j : ℕ, (1 - ((b : ℝ)⁻¹) ^ (2 ^ j))) =
      ∑' n : ℕ, ((PowerSeries.coeff n T : ℤ) : ℝ) * ((b : ℝ)⁻¹) ^ n := by
    rw [tendsto_nhds_unique htend_prod htend_series, Real.thueMorseSeries_def]
    exact tsum_congr fun n ↦ by simp [T]
  rwa [hprod_eq]

/-- Non-degenerate sharpness witness for the irrationality and nonzero-point hypotheses:
the geometric series `f(X) = ∑_{n ≥ 0} 2^n X^n = (1 - 2 X)⁻¹ ∈ ℤ⟦X⟧` satisfies the rank-one
Mahler equation `f(X^2) = ((1 - 2 X) / (1 - 2 X^2)) f(X)`, is rational over `ℚ(X)`, and takes
algebraic (indeed rational) values at both `0` and `1 / 3`. -/
theorem rankOneMahler_rational_at_zero_witness :
    let f : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (2 : ℤ) ^ n
    IsRankOneMahlerSeries 2 f ((1 - 2 * RatFunc.X) / (1 - 2 * RatFunc.X ^ 2)) 0 ∧
      (∃ u v : ℚ[X], v ≠ 0 ∧
        (v : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) = (u : ℚ⟦X⟧)) ∧
      ¬ Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (0 : ℝ) ^ n) ∧
      ¬ Transcendental ℚ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((3 : ℝ)⁻¹) ^ n) := by
  intro f
  have hf_rat : ((1 - 2 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) =
      ((1 : ℚ[X]) : ℚ⟦X⟧) := by
    ext n
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      show ((2 : ℚ[X]) : ℚ⟦X⟧) = PowerSeries.C 2 from Polynomial.coe_C 2,
      Polynomial.coe_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_map,
      PowerSeries.coeff_mk]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n)]
      simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_ofNat]
      rw [pow_succ']
      ring
  have hD_ne : (1 - 2 * Polynomial.X ^ 2 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun P : ℚ[X] ↦ P.eval 0) h0; simp at this
  have hmah : IsRankOneMahlerSeries 2 f ((1 - 2 * RatFunc.X) / (1 - 2 * RatFunc.X ^ 2)) 0 := by
    have heq : ∀ hd0 : (2 : ℕ) ≠ 0,
        ((1 - 2 * Polynomial.X ^ 2 : ℚ[X]) : ℚ⟦X⟧) *
          PowerSeries.expand 2 hd0 (f.map (Int.castRingHom ℚ)) =
        ((1 - 2 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
          ((0 : ℚ[X]) : ℚ⟦X⟧) := fun hd0 ↦ by
      rw [Polynomial.coe_zero, add_zero, hf_rat]
      have hexp := congr_arg (PowerSeries.expand 2 hd0) hf_rat
      rw [map_mul, Polynomial.coe_one, map_one] at hexp
      have hleft : PowerSeries.expand 2 hd0 ((1 - 2 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) =
          ((1 - 2 * Polynomial.X ^ 2 : ℚ[X]) : ℚ⟦X⟧) := by
        rw [coeff_expand_eq_comp_X_pow hd0]
        simp [Polynomial.sub_comp, Polynomial.mul_comp]
      rw [← hleft, Polynomial.coe_one]
      exact hexp
    have hres := IsRankOneMahlerSeries.of_poly_eq (by omega : 2 ≤ 2) hD_ne heq
    simpa only [map_sub, map_one, map_mul, map_ofNat, map_pow, RatFunc.algebraMap_X,
      map_zero, zero_div] using hres
  have h0_val : (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (0 : ℝ) ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [f]
    · intro n hn; simp [zero_pow hn]
  have h3_val : (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((3 : ℝ)⁻¹) ^ n) = 3 := by
    have hrew : ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((3 : ℝ)⁻¹) ^ n = (2 / 3 : ℝ) ^ n := by
      intro n; simp [f, div_eq_mul_inv, mul_pow]
    rw [tsum_congr hrew, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hmah, ⟨1, 1 - 2 * Polynomial.X, fun h0 ↦ by
      have := congr_arg (fun P : ℚ[X] ↦ P.eval 0) h0; simp at this, hf_rat⟩,
    ?_, ?_⟩
  · rw [h0_val]
    exact fun htr ↦ htr isAlgebraic_one
  · rw [h3_val]
    exact fun htr ↦ htr (isAlgebraic_natCast (R := ℚ) 3)

end

end NumberTheory.MahlerLiouvilleMethod
