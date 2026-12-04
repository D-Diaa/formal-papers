module

public import PaperLib.Algebra.Polynomial.PolyaPositive.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Topology.Algebra.Polynomial

/-!
# Dubickas' Theorem on Positive-Coefficient Annihilating Polynomials

This module establishes Dubickas' theorem (2007) characterizing nonzero algebraic numbers without
positive real conjugates as roots of nonzero integer (equivalently, positive natural) polynomials
having strictly positive coefficients in every degree up to their degree, via the one-dimensional
Pólya--Meissner theorem (`PaperLib.Algebra.Polynomial.PolyaPositive.Basic`).

1. **Clearing Denominators of Rational Polynomials**:
   Every univariate rational polynomial `m : ℚ[X]` admits a positive natural number `d` and an
   integer polynomial `q : ℤ[X]` whose image in `ℚ[X]` equals `(d : ℚ[X]) * m`
   (`PaperLib.Polynomial.exists_pos_nat_mul_eq_map_int`).
2. **Real-Conjugate Equivalence and Half-Line Positivity Bridge**:
   For an algebraic element `α` over `ℚ` in a field `E`, nonexistence of a positive real root of
   `minpoly ℚ α` is equivalent both to nonexistence of a positive real root in `ℂ`
   (`PaperLib.Polynomial.no_posReal_minpoly_root_iff_complex`) and to nonexistence of a field
   embedding `σ : ℚ⟮α⟯ →+* ℝ` sending `AdjoinSimple.gen ℚ α` to a positive real number
   (`PaperLib.Polynomial.no_posReal_embedding_iff_no_posReal_minpoly_root`). When `α ≠ 0` has no
   positive real conjugate over `ℚ`, the real image `(minpoly ℚ α).map (algebraMap ℚ ℝ)` is
   strictly positive on `[0, ∞)` (`PaperLib.Polynomial.minpoly_rat_isPosOnNonneg`).
3. **Converse and Dubickas' Theorem**:
   Every nonzero polynomial with nonnegative coefficients evaluates strictly positively on every
   strictly positive input (`PaperLib.Polynomial.HasNonnegCoeffs.eval_pos`,
   `PaperLib.Polynomial.aeval_pos_of_hasNonnegCoeffs_of_pos`,
   `PaperLib.Polynomial.aeval_ne_zero_of_hasNonnegCoeffs_of_pos`), so an algebraic number
   annihilated by a nonzero nonnegative-coefficient integer polynomial has no positive real
   conjugate (`PaperLib.Polynomial.no_posReal_conj_of_hasNonnegCoeffs_aeval_zero`). Conversely,
   clearing denominators from `minpoly ℚ α` and applying
   `PaperLib.Polynomial.exists_polya_int_even_pow` yields Dubickas' theorem
   (`PaperLib.Polynomial.exists_int_posCoeffs_aeval_zero_of_no_posReal_conj`), its full equivalence
   (`PaperLib.Polynomial.exists_int_posCoeffs_aeval_zero_iff_no_posReal_conj`), and the `ℕ[X]` /
   finite-sum variants (`PaperLib.Polynomial.exists_nat_posCoeffs_aeval_zero_of_no_posReal_conj`,
   `PaperLib.Polynomial.exists_nat_pos_sum_pow_eq_zero_of_no_posReal_conj`).
4. **Witnesses and Sharpness**:
   `Complex.I` provides an active positive witness (`PaperLib.Polynomial.dubickas_witness_I`),
   `(Real.sqrt 2 : ℂ)` provides a negative algebraic witness where no nonzero
   nonnegative-coefficient integer polynomial vanishes
   (`PaperLib.Polynomial.not_exists_int_hasNonnegCoeffs_aeval_sqrt_two`), and `(0 : ℂ)` witnesses
   sharpness of the `α ≠ 0` hypothesis for strictly positive coefficients up to degree `P.natDegree`
   (`PaperLib.Polynomial.not_exists_int_posCoeffs_aeval_zero`).

## Main results

* `PaperLib.Polynomial.exists_pos_nat_mul_eq_map_int`: clears denominators of `m : ℚ[X]` by a
  positive natural multiplier `d > 0`.
* `PaperLib.Polynomial.no_posReal_minpoly_root_iff_complex`,
  `PaperLib.Polynomial.no_posReal_embedding_iff_no_posReal_minpoly_root`: equivalences between real
  evaluations, complex-embedded real roots, and real embeddings of `ℚ⟮α⟯`.
* `PaperLib.Polynomial.minpoly_rat_isPosOnNonneg`: strict positivity on `[0, ∞)` of the minimal
  polynomial of a nonzero algebraic element without positive real conjugates.
* `PaperLib.Polynomial.HasNonnegCoeffs.eval_pos`,
  `PaperLib.Polynomial.aeval_pos_of_hasNonnegCoeffs_of_pos`,
  `PaperLib.Polynomial.aeval_ne_zero_of_hasNonnegCoeffs_of_pos`,
  `PaperLib.Polynomial.no_posReal_conj_of_hasNonnegCoeffs_aeval_zero`: strict positivity and
  nonvanishing converse for polynomials with nonnegative coefficients.
* `PaperLib.Polynomial.exists_int_posCoeffs_aeval_zero_of_no_posReal_conj`,
  `PaperLib.Polynomial.exists_int_posCoeffs_aeval_zero_iff_no_posReal_conj`: Dubickas' theorem and
  its full equivalence over `ℤ[X]`.
* `PaperLib.Polynomial.exists_nat_posCoeffs_aeval_zero_of_no_posReal_conj`,
  `PaperLib.Polynomial.exists_nat_pos_sum_pow_eq_zero_of_no_posReal_conj`: `ℕ[X]` and finite-sum
  variants of Dubickas' theorem.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer-Verlag,
  Berlin, 2004, `doi:10.1007/978-3-642-03980-5`.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and Monographs 146,
  American Mathematical Society, 2008, `doi:10.1090/surv/146`.
* D. Handelman, *Representing polynomials by positive linear functions on compact convex polyhedra*,
  Pacific Journal of Mathematics 132 (1988), 35--62, `doi:10.2140/pjm.1988.132.35`.

## Tags

Dubickas theorem, algebraic number, positive coefficients, minimal polynomial, Pólya positivity
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section ClearingDenominators

/-- Every univariate rational polynomial `m : ℚ[X]` admits a positive natural denominator `d` and
an integer polynomial `q : ℤ[X]` whose image in `ℚ[X]` equals `(d : ℚ[X]) * m`. -/
theorem exists_pos_nat_mul_eq_map_int (m : ℚ[X]) :
    ∃ (d : ℕ) (q : ℤ[X]), 0 < d ∧ q.map (Int.castRingHom ℚ) = (d : ℚ[X]) * m := by
  classical
  let d : ℕ := ∏ i ∈ m.support, (m.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (m.coeff i).pos
  let q : ℤ[X] := ∑ i ∈ m.support, monomial i ((m.coeff i).num * ((d / (m.coeff i).den : ℕ) : ℤ))
  refine ⟨d, q, hd_pos, ?_⟩
  ext k
  rw [coeff_map, eq_intCast]
  have hcast : (d : ℚ[X]) = C (d : ℚ) := by simp
  rw [hcast, coeff_C_mul]
  have hcoeff_q :
      q.coeff k =
        if k ∈ m.support then (m.coeff k).num * ((d / (m.coeff k).den : ℕ) : ℤ) else 0 := by
    simp only [q, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  rw [hcoeff_q]
  by_cases hk : k ∈ m.support
  · simp only [hk, ↓reduceIte]
    have hdvd : (m.coeff k).den ∣ d := Finset.dvd_prod_of_mem (fun i ↦ (m.coeff i).den) hk
    have hmul : (d / (m.coeff k).den : ℕ) * (m.coeff k).den = d := Nat.div_mul_cancel hdvd
    have hmul_rat : ((d / (m.coeff k).den : ℕ) : ℚ) * ((m.coeff k).den : ℚ) = (d : ℚ) := by
      exact_mod_cast hmul
    push_cast
    calc
      ((m.coeff k).num : ℚ) * ((d / (m.coeff k).den : ℕ) : ℚ)
          = ((m.coeff k) * ((m.coeff k).den : ℚ)) * ((d / (m.coeff k).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = (((d / (m.coeff k).den : ℕ) : ℚ) * ((m.coeff k).den : ℚ)) * m.coeff k := by ring
      _ = (d : ℚ) * m.coeff k := by rw [hmul_rat]
  · simp only [hk, ↓reduceIte]
    have hk0 : m.coeff k = 0 := notMem_support_iff.mp hk
    simp [hk0]

end ClearingDenominators

section NonnegCoeffsPosEval

/-- A nonzero polynomial with nonnegative coefficients over a strictly ordered semiring `R`
evaluates to a strictly positive element at every `0 < x`. -/
theorem HasNonnegCoeffs.eval_pos {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {p : R[X]} (hp : p.HasNonnegCoeffs) (hp0 : p ≠ 0)
    {x : R} (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  have hlc_nonneg : 0 ≤ p.leadingCoeff := hp.coeff_nonneg p.natDegree
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlc_pos : 0 < p.leadingCoeff := lt_of_le_of_ne hlc_nonneg hlc_ne.symm
  have hterm_pos : 0 < p.coeff p.natDegree * x ^ p.natDegree :=
    mul_pos hlc_pos (pow_pos hx p.natDegree)
  have hmem : p.natDegree ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hnonneg : ∀ i ∈ Finset.range (p.natDegree + 1), 0 ≤ p.coeff i * x ^ i :=
    fun i _ ↦ mul_nonneg (hp.coeff_nonneg i) (pow_nonneg hx.le i)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hmem)

/-- A nonzero integer polynomial with nonnegative coefficients evaluates strictly positively at
every positive real number `r > 0`. -/
theorem aeval_pos_of_hasNonnegCoeffs_of_pos {P : ℤ[X]} (hP0 : P ≠ 0)
    (hP : P.HasNonnegCoeffs) {r : ℝ} (hr : 0 < r) :
    0 < aeval r P := by
  have hmap_nonneg : (P.map (Int.castRingHom ℝ)).HasNonnegCoeffs := by
    rw [hasNonnegCoeffs_iff]
    intro k
    rw [coeff_map, eq_intCast]
    exact_mod_cast hP.coeff_nonneg k
  have hmap_ne : P.map (Int.castRingHom ℝ) ≠ 0 := by
    intro hzero
    apply hP0
    ext k
    have hk := congr_arg (fun f : ℝ[X] ↦ f.coeff k) hzero
    rw [coeff_map, coeff_zero, eq_intCast] at hk
    exact_mod_cast hk
  have hev : aeval r P = (P.map (Int.castRingHom ℝ)).eval r := by
    rw [aeval_def, eval_map]
    rfl
  rw [hev]
  exact HasNonnegCoeffs.eval_pos hmap_nonneg hmap_ne hr

/-- A nonzero integer polynomial with nonnegative coefficients never vanishes at a positive real
number viewed in `ℂ`. -/
theorem aeval_ne_zero_of_hasNonnegCoeffs_of_pos {P : ℤ[X]} (hP0 : P ≠ 0)
    (hP : P.HasNonnegCoeffs) {r : ℝ} (hr : 0 < r) :
    aeval (r : ℂ) P ≠ 0 := by
  have hpos : 0 < aeval r P := aeval_pos_of_hasNonnegCoeffs_of_pos hP0 hP hr
  have hcomp : aeval (r : ℂ) P = ((aeval r P : ℝ) : ℂ) := by
    simpa using aeval_algHom_apply Complex.ofRealHom.toIntAlgHom r P
  rw [hcomp]
  exact_mod_cast hpos.ne'

end NonnegCoeffsPosEval

section RealConjugateBridge

open scoped IntermediateField

private theorem aeval_complex_ofReal_eq_ofReal_aeval (p : ℚ[X]) (r : ℝ) :
    aeval (r : ℂ) p = ((aeval r p : ℝ) : ℂ) := by
  simpa using aeval_algHom_apply Complex.ofRealHom.toRatAlgHom r p

/-- Nonexistence of a positive real root of `minpoly ℚ α` evaluated in `ℝ` is equivalent to
nonexistence of a positive real root evaluated in `ℂ`. -/
theorem no_posReal_minpoly_root_iff_complex
    {E : Type*} [CommRing E] [Algebra ℚ E] {α : E} :
    (∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0) ↔
      ∀ r : ℝ, 0 < r → aeval (r : ℂ) (minpoly ℚ α) ≠ 0 := by
  constructor <;> intro h r hr
  · rw [aeval_complex_ofReal_eq_ofReal_aeval]
    exact_mod_cast h r hr
  · intro hr0
    apply h r hr
    rw [aeval_complex_ofReal_eq_ofReal_aeval, hr0]
    simp

/-- For an algebraic element `α` over `ℚ` in a field `E`, nonexistence of a real embedding
`σ : ℚ⟮α⟯ →+* ℝ` sending `AdjoinSimple.gen ℚ α` to a positive real number is equivalent to
nonexistence of a positive real root of `minpoly ℚ α`. -/
theorem no_posReal_embedding_iff_no_posReal_minpoly_root
    {E : Type*} [Field E] [Algebra ℚ E] {α : E} (halg : IsAlgebraic ℚ α) :
    (∀ σ : ℚ⟮α⟯ →+* ℝ, ¬ 0 < σ (IntermediateField.AdjoinSimple.gen ℚ α)) ↔
      ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0 := by
  constructor
  · intro hσ r hr hr0
    let pb := IntermediateField.adjoin.powerBasis halg.isIntegral
    have hmin : aeval r (minpoly ℚ pb.gen) = 0 := by
      have hgen : pb.gen = IntermediateField.AdjoinSimple.gen ℚ α :=
        IntermediateField.adjoin.powerBasis_gen halg.isIntegral
      rw [hgen, IntermediateField.minpoly_gen]
      exact hr0
    let φ : ℚ⟮α⟯ →ₐ[ℚ] ℝ := pb.lift r hmin
    have hgen_val : φ (IntermediateField.AdjoinSimple.gen ℚ α) = r := by
      have hlift := pb.lift_gen r hmin
      rwa [IntermediateField.adjoin.powerBasis_gen halg.isIntegral] at hlift
    exact hσ φ.toRingHom (by simpa [hgen_val] using hr)
  · intro hno σ hpos
    have haev :
        aeval (σ (IntermediateField.AdjoinSimple.gen ℚ α)) (minpoly ℚ α) = 0 := by
      have h := aeval_algHom_apply σ.toRatAlgHom
        (IntermediateField.AdjoinSimple.gen ℚ α) (minpoly ℚ α)
      rw [IntermediateField.aeval_gen_minpoly, map_zero] at h
      simpa using h
    exact hno _ hpos haev

/-- **Half-line positivity bridge**: if a nonzero element `α` in a `ℚ`-algebra domain `E` is
algebraic over `ℚ` and `minpoly ℚ α` has no positive real root, then the real polynomial
`(minpoly ℚ α).map (algebraMap ℚ ℝ)` is strictly positive on `[0, ∞)`. -/
theorem minpoly_rat_isPosOnNonneg
    {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {α : E}
    (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α)
    (hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0) :
    IsPosOnNonneg ((minpoly ℚ α).map (algebraMap ℚ ℝ)) := by
  let m : ℚ[X] := minpoly ℚ α
  let p : ℝ[X] := m.map (algebraMap ℚ ℝ)
  have hint : IsIntegral ℚ α := halg.isIntegral
  have hm_mon : m.Monic := minpoly.monic hint
  have hp_mon : p.Monic := hm_mon.map (algebraMap ℚ ℝ)
  have hm_nd_pos : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hp_nd_pos : 0 < p.natDegree := by
    rwa [hm_mon.natDegree_map (algebraMap ℚ ℝ)]
  have hp_deg_pos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp_nd_pos
  have hm0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hα0
  have hp0 : p.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map]
    exact fun h ↦ hm0 ((algebraMap ℚ ℝ).injective (by simpa using h))
  rw [isPosOnNonneg_iff]
  intro x hx
  by_contra hle
  push Not at hle
  have hx_ne : p.eval x ≠ 0 := by
    intro h0
    have hx_ne0 : x ≠ 0 := by
      rintro rfl
      exact hp0 h0
    have hx_pos : 0 < x := lt_of_le_of_ne hx hx_ne0.symm
    have haev : aeval x m = 0 := by
      rw [aeval_def, ← eval_map]
      exact h0
    exact hno x hx_pos haev
  have hx_lt : p.eval x < 0 := lt_of_le_of_ne hle hx_ne
  have hlc_nonneg : 0 ≤ p.leadingCoeff := by
    rw [hp_mon.leadingCoeff]
    exact zero_le_one
  have htend : Filter.Tendsto (fun y : ℝ ↦ p.eval y) Filter.atTop Filter.atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hp_deg_pos hlc_nonneg
  obtain ⟨y, hxy, hy_pos⟩ :=
    ((Filter.eventually_ge_atTop x).and (htend.eventually_gt_atTop 0)).exists
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) := ⟨hx_lt.le, hy_pos.le⟩
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hxy p.continuous.continuousOn h0_mem
  have hr_nonneg : 0 ≤ r := hx.trans hr_mem.1
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    exact hp0 hr0
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr_ne0.symm
  have haev : aeval r m = 0 := by
    rw [aeval_def, ← eval_map]
    exact hr0
  exact hno r hr_pos haev

/-- Converse to Dubickas' theorem: if an element `α` in a commutative `ℚ`-algebra `E` is a root
of a nonzero integer polynomial `P : ℤ[X]` with nonnegative coefficients, then `minpoly ℚ α` has no
positive real root. -/
theorem no_posReal_conj_of_hasNonnegCoeffs_aeval_zero
    {E : Type*} [CommRing E] [Algebra ℚ E] {α : E}
    {P : ℤ[X]} (hP0 : P ≠ 0) (hP : P.HasNonnegCoeffs)
    (hPα : aeval α P = 0) :
    ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0 := by
  intro r hr hroot
  have hQα : aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    have h := aeval_map_algebraMap ℚ α P
    simpa using h.trans hPα
  have hdvd : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α hQα
  obtain ⟨S, hS⟩ := hdvd
  have hPr0 : aeval r P = 0 := by
    have hmap : aeval r (P.map (Int.castRingHom ℚ)) = aeval r P := by
      simpa using (aeval_map_algebraMap ℚ r P)
    rw [← hmap, hS, map_mul, hroot, zero_mul]
  exact (aeval_pos_of_hasNonnegCoeffs_of_pos hP0 hP hr).ne' hPr0

end RealConjugateBridge

section DubickasTheorem

/-- **Dubickas' Theorem (2007)**: every nonzero algebraic element `α` over `ℚ` with no positive
real conjugate is a root of a nonzero integer polynomial `P : ℤ[X]` with nonnegative coefficients
everywhere and strictly positive coefficients in every degree `k ≤ P.natDegree`. -/
theorem exists_int_posCoeffs_aeval_zero_of_no_posReal_conj
    {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {α : E}
    (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α)
    (hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ aeval α P = 0 ∧
      P.HasNonnegCoeffs ∧ HasPosCoeffsUpTo P.natDegree P := by
  let m : ℚ[X] := minpoly ℚ α
  have hm_pos : IsPosOnNonneg (m.map (algebraMap ℚ ℝ)) :=
    minpoly_rat_isPosOnNonneg hα0 halg hno
  obtain ⟨d, q, hd_pos, hq_map⟩ := exists_pos_nat_mul_eq_map_int m
  have hq_real_eq :
      q.map (Int.castRingHom ℝ) = C (d : ℝ) * m.map (algebraMap ℚ ℝ) := by
    have hcomp :
        (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
      ext
      simp
    calc
      q.map (Int.castRingHom ℝ)
          = (q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
            rw [map_map, hcomp]
      _ = ((d : ℚ[X]) * m).map (algebraMap ℚ ℝ) := by rw [hq_map]
      _ = C (d : ℝ) * m.map (algebraMap ℚ ℝ) := by
            rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_natCast, C_eq_natCast]
  have hq_pos : IsPosOnNonneg (q.map (Int.castRingHom ℝ)) := by
    rw [hq_real_eq]
    exact hm_pos.C_mul (Nat.cast_pos.mpr hd_pos)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hzero : (q.map (Int.castRingHom ℝ)) = 0 := by simp [h0]
    exact hq_pos.ne_zero hzero
  obtain ⟨N₀, hN₀⟩ := exists_polya_int_even_pow hq_pos
  obtain ⟨hP_nonneg, hP_up⟩ := hN₀ N₀ le_rfl
  let P : ℤ[X] := (1 + X) ^ (2 * N₀) * q
  have h1X_mon : ((1 : ℤ[X]) + X).Monic := by
    rw [add_comm (1 : ℤ[X]) X, ← C_1]
    exact monic_X_add_C (1 : ℤ)
  have hpow_mon : ((1 + X : ℤ[X]) ^ (2 * N₀)).Monic := h1X_mon.pow (2 * N₀)
  have hP_ne : P ≠ 0 := mul_ne_zero hpow_mon.ne_zero hq_ne
  have hP_deg : P.natDegree = 2 * N₀ + q.natDegree := by
    have hpow_deg : ((1 + X : ℤ[X]) ^ (2 * N₀)).natDegree = 2 * N₀ := by
      rw [h1X_mon.natDegree_pow, add_comm (1 : ℤ[X]) X, ← C_1, natDegree_X_add_C, mul_one]
    rw [show P = (1 + X) ^ (2 * N₀) * q from rfl,
      hpow_mon.natDegree_mul' hq_ne, hpow_deg]
  have hqα : aeval α q = 0 := by
    have h1 : aeval α (q.map (Int.castRingHom ℚ)) = aeval α q := by
      simpa using (aeval_map_algebraMap ℚ α q)
    rw [← h1, hq_map, map_mul, minpoly.aeval, mul_zero]
  have hPα : aeval α P = 0 := by
    simp only [P, map_mul, hqα, mul_zero]
  refine ⟨P, hP_ne, hPα, hP_nonneg, ?_⟩
  rwa [hP_deg]

/-- **Full equivalence of Dubickas' Theorem**: for a nonzero algebraic element `α` over `ℚ` in a
`ℚ`-algebra domain `E`, `α` is annihilated by a nonzero integer polynomial with strictly positive
coefficients up to its degree if and only if `minpoly ℚ α` has no positive real root. -/
theorem exists_int_posCoeffs_aeval_zero_iff_no_posReal_conj
    {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {α : E}
    (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α) :
    (∃ P : ℤ[X], P ≠ 0 ∧ aeval α P = 0 ∧
      P.HasNonnegCoeffs ∧ HasPosCoeffsUpTo P.natDegree P) ↔
      ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0 :=
  ⟨fun ⟨_, hP0, hPα, hP_nonneg, _⟩ ↦
    no_posReal_conj_of_hasNonnegCoeffs_aeval_zero hP0 hP_nonneg hPα,
   exists_int_posCoeffs_aeval_zero_of_no_posReal_conj hα0 halg⟩

/-- **`ℕ[X]` variant of Dubickas' Theorem**: every nonzero algebraic element `α` over `ℚ` with no
positive real conjugate is a root of a nonzero polynomial `P : ℕ[X]` whose coefficients in every
degree `k ≤ P.natDegree` are strictly positive. -/
theorem exists_nat_posCoeffs_aeval_zero_of_no_posReal_conj
    {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {α : E}
    (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α)
    (hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0) :
    ∃ P : ℕ[X], P ≠ 0 ∧ aeval α P = 0 ∧ HasPosCoeffsUpTo P.natDegree P := by
  obtain ⟨Q, hQ0, hQα, hQ_nonneg, hQ_pos⟩ :=
    exists_int_posCoeffs_aeval_zero_of_no_posReal_conj hα0 halg hno
  let P : ℕ[X] := ∑ i ∈ Finset.range (Q.natDegree + 1), monomial i (Q.coeff i).toNat
  have hP_coeff : ∀ k, P.coeff k = (Q.coeff k).toNat := by
    intro k
    simp only [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · have hgt : Q.natDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      rfl
  have hP_map : P.map (Nat.castRingHom ℤ) = Q := by
    ext k
    rw [coeff_map, hP_coeff]
    exact Int.toNat_of_nonneg (hQ_nonneg.coeff_nonneg k)
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hQ0
    rw [← hP_map, h0, _root_.Polynomial.map_zero]
  have hP_deg : P.natDegree = Q.natDegree := by
    have hinj : Function.Injective (Nat.castRingHom ℤ) := Nat.cast_injective
    have hdeg := natDegree_map_eq_of_injective hinj P
    rw [hP_map] at hdeg
    exact hdeg.symm
  have hPα : aeval α P = 0 := by
    have h1 : aeval α (P.map (Nat.castRingHom ℤ)) = aeval α P := by
      change aeval α (P.map (algebraMap ℕ ℤ)) = aeval α P
      exact aeval_map_algebraMap ℤ α P
    rw [← h1, hP_map, hQα]
  have hP_pos : HasPosCoeffsUpTo P.natDegree P := by
    rw [hasPosCoeffsUpTo_iff, hP_deg]
    intro k hk
    rw [hP_coeff]
    exact Int.lt_toNat.mpr (hQ_pos.coeff_pos hk)
  exact ⟨P, hP_ne, hPα, hP_pos⟩

/-- **Finite-sum variant of Dubickas' Theorem**: every nonzero algebraic element `α` over `ℚ` with
no positive real conjugate satisfies `∑ i ∈ Finset.range (d + 1), (c i : E) * α ^ i = 0` for some
degree `d : ℕ` and coefficients `c : ℕ → ℕ` with `0 < c i` for all `i ≤ d`. -/
theorem exists_nat_pos_sum_pow_eq_zero_of_no_posReal_conj
    {E : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E] {α : E}
    (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α)
    (hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ α) ≠ 0) :
    ∃ (d : ℕ) (c : ℕ → ℕ), (∀ i ≤ d, 0 < c i) ∧
      ∑ i ∈ Finset.range (d + 1), (c i : E) * α ^ i = 0 := by
  obtain ⟨P, _, hPα, hP_pos⟩ :=
    exists_nat_posCoeffs_aeval_zero_of_no_posReal_conj hα0 halg hno
  refine ⟨P.natDegree, fun i ↦ P.coeff i, fun i hi ↦ hP_pos.coeff_pos hi, ?_⟩
  have hsum :
      aeval α P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : E) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [nsmul_eq_mul]
  rw [← hsum, hPα]

end DubickasTheorem

section Witnesses

/-- Active positive witness for Dubickas' theorem: `Complex.I` is nonzero, algebraic over `ℚ`, has
no positive real conjugate, and satisfies the concrete strictly-positive-coefficient relation
`aeval Complex.I ((1 + X) * (X ^ 2 + 1)) = 0`. -/
theorem dubickas_witness_I :
    Complex.I ≠ 0 ∧ IsAlgebraic ℚ Complex.I ∧
      (∀ r : ℝ, 0 < r → aeval r (minpoly ℚ Complex.I) ≠ 0) ∧
      aeval Complex.I ((1 + X) * (X ^ 2 + 1) : ℤ[X]) = 0 ∧
      ((1 + X) * (X ^ 2 + 1) : ℤ[X]).HasNonnegCoeffs ∧
      HasPosCoeffsUpTo 3 ((1 + X) * (X ^ 2 + 1) : ℤ[X]) := by
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hroot : aeval Complex.I (X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp [Complex.I_sq]
  have hne : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : ℚ[X] ↦ f.coeff 0) h0
    simp at hc
  have halg : IsAlgebraic ℚ Complex.I := ⟨X ^ 2 + 1, hne, hroot⟩
  have hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ Complex.I) ≠ 0 := by
    intro r _ hr0
    obtain ⟨S, hS⟩ := minpoly.dvd ℚ Complex.I hroot
    have h0 : aeval r (X ^ 2 + 1 : ℚ[X]) = 0 := by
      rw [hS, map_mul, hr0, zero_mul]
    have hsq : r ^ 2 + 1 = 0 := by simpa using h0
    nlinarith [sq_nonneg r]
  have hexp :
      ((1 + X) * (X ^ 2 + 1) : ℤ[X]) = 1 + X + X ^ 2 + X ^ 3 := by ring
  have hup : HasPosCoeffsUpTo 3 ((1 + X) * (X ^ 2 + 1) : ℤ[X]) := by
    rw [hexp, hasPosCoeffsUpTo_iff]
    intro k hk
    interval_cases k <;> simp [coeff_X_pow, coeff_one, coeff_X]
  have hdeg : ((1 + X) * (X ^ 2 + 1) : ℤ[X]).natDegree ≤ 3 := by
    rw [hexp]
    compute_degree!
  refine ⟨hI0, halg, hno, ?_, hup.hasNonnegCoeffs hdeg, hup⟩
  simp [Complex.I_sq]

/-- Negative algebraic witness for Dubickas' theorem: `(Real.sqrt 2 : ℂ)` is nonzero and algebraic
over `ℚ`, yet no nonzero integer polynomial with nonnegative coefficients vanishes at
`(Real.sqrt 2 : ℂ)`. -/
theorem not_exists_int_hasNonnegCoeffs_aeval_sqrt_two :
    (Real.sqrt 2 : ℂ) ≠ 0 ∧ IsAlgebraic ℚ (Real.sqrt 2 : ℂ) ∧
      ¬ ∃ P : ℤ[X], P ≠ 0 ∧ P.HasNonnegCoeffs ∧
        aeval (Real.sqrt 2 : ℂ) P = 0 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hne0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hroot : aeval (Real.sqrt 2 : ℂ) (X ^ 2 - C (2 : ℚ)) = 0 := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp [hsq]
  have hpoly_ne : (X ^ 2 - C (2 : ℚ)) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : ℚ[X] ↦ f.coeff 0) h0
    simp at hc
  have halg : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) := ⟨X ^ 2 - C 2, hpoly_ne, hroot⟩
  refine ⟨hne0, halg, ?_⟩
  rintro ⟨P, hP0, hP_nonneg, hPα⟩
  exact aeval_ne_zero_of_hasNonnegCoeffs_of_pos hP0 hP_nonneg hpos hPα

/-- Sharpness witness for the `α ≠ 0` hypothesis in Dubickas' theorem: `(0 : ℂ)` is algebraic over
`ℚ` and has no positive real conjugate, yet no integer polynomial with strictly positive
coefficients up to its degree vanishes at `(0 : ℂ)`. -/
theorem not_exists_int_posCoeffs_aeval_zero :
    IsAlgebraic ℚ (0 : ℂ) ∧
      (∀ r : ℝ, 0 < r → aeval r (minpoly ℚ (0 : ℂ)) ≠ 0) ∧
      ¬ ∃ P : ℤ[X], HasPosCoeffsUpTo P.natDegree P ∧
        aeval (0 : ℂ) P = 0 := by
  have halg : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  have hno : ∀ r : ℝ, 0 < r → aeval r (minpoly ℚ (0 : ℂ)) ≠ 0 := by
    intro r hr
    rw [minpoly.zero]
    simpa using hr.ne'
  refine ⟨halg, hno, ?_⟩
  rintro ⟨P, hP_pos, hP0⟩
  have hcoeff0 : 0 < P.coeff 0 := hP_pos.coeff_pos (Nat.zero_le P.natDegree)
  have hev : aeval (0 : ℂ) P = (P.coeff 0 : ℂ) := by
    simp [aeval_def]
  rw [hev] at hP0
  have hzero : P.coeff 0 = 0 := by exact_mod_cast hP0
  omega

end Witnesses

end PaperLib.Polynomial
