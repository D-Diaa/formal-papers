module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Defs

/-!
# Characteristic Polynomial, Dominant Zero, and Perron–Frobenius Binet Asymptotics

Analytic and spectral theory for periodic generalized Zeckendorf expansions associated with a
principal maximal block $L = (a_1, \dots, a_N) \in \mathbb{N}^N$ ($N \ge 2$, $a_1 \ge 1$):
characteristic polynomials, unique simple dominant zero $\psi_L > 1$, inverse-power sequence
$\widehat{H}_n = \psi_L^{-(n-1)}$, primitive automaton transition matrix $M_L$, explicit
positive Perron eigenvectors and projection convergence, automaton word-counting identity
$H_{m+1} = \sum_{u'} (M_L^m)_{0, u'}$, and generalized Binet asymptotics
$H_n = \delta \psi_L^n + O(\psi_L^{rn})$.

## Main declarations

- `PaperLib.GeneralizedZeckendorf.charPolyInt`, `PaperLib.GeneralizedZeckendorf.charPoly`,
  `PaperLib.GeneralizedZeckendorf.charPolyInt_monic`,
  `PaperLib.GeneralizedZeckendorf.natDegree_charPolyInt`
- `PaperLib.GeneralizedZeckendorf.dominantZero`,
  `PaperLib.GeneralizedZeckendorf.one_lt_dominantZero`,
  `PaperLib.GeneralizedZeckendorf.dominantZero_pos`,
  `PaperLib.GeneralizedZeckendorf.aeval_dominantZero`,
  `PaperLib.GeneralizedZeckendorf.isIntegral_dominantZero`,
  `PaperLib.GeneralizedZeckendorf.dominantZero_fib`,
  `PaperLib.GeneralizedZeckendorf.dominantZero_base`,
  `PaperLib.GeneralizedZeckendorf.eq_dominantZero_of_aeval_zero`,
  `PaperLib.GeneralizedZeckendorf.aeval_derivative_charPolyInt_pos`,
  `PaperLib.GeneralizedZeckendorf.norm_lt_dominantZero_of_aeval_zero`,
  `PaperLib.GeneralizedZeckendorf.isUniqueSimpleDominantRoot_charPolyInt`
- `PaperLib.GeneralizedZeckendorf.invPowerSeq`, `PaperLib.GeneralizedZeckendorf.invPowerSeq_zero`,
  `PaperLib.GeneralizedZeckendorf.invPowerSeq_one`,
  `PaperLib.GeneralizedZeckendorf.invPowerSeq_pos`,
  `PaperLib.GeneralizedZeckendorf.invPowerSeq_rec`
- `PaperLib.GeneralizedZeckendorf.transitionMatrix`,
  `PaperLib.GeneralizedZeckendorf.transitionMatrix_nonneg`,
  `PaperLib.GeneralizedZeckendorf.one_le_pow_transitionMatrix_two_mul`,
  `PaperLib.GeneralizedZeckendorf.transitionMatrix_isPrimitive`
- `PaperLib.GeneralizedZeckendorf.rightPerronVec`, `PaperLib.GeneralizedZeckendorf.leftPerronVec`,
  `PaperLib.GeneralizedZeckendorf.rightPerronVec_pos`,
  `PaperLib.GeneralizedZeckendorf.leftPerronVec_pos`,
  `PaperLib.GeneralizedZeckendorf.transitionMatrix_mulVec_rightPerronVec`,
  `PaperLib.GeneralizedZeckendorf.transpose_transitionMatrix_mulVec_leftPerronVec`,
  `PaperLib.GeneralizedZeckendorf.perronRoot_transitionMatrix`,
  `PaperLib.GeneralizedZeckendorf.exists_perronProjection_exp_bound_transitionMatrix`
- `PaperLib.GeneralizedZeckendorf.pow_transitionMatrix_eq_card`,
  `PaperLib.GeneralizedZeckendorf.fundamentalSeq_succ_eq_sum_pow_transitionMatrix`,
  `PaperLib.GeneralizedZeckendorf.exists_binet_asymptotics`

## References

* Steven J. Miller and Yinghui Wang, *From Fibonacci numbers to central limit type theorems*,
  Journal of Combinatorial Theory, Series A **119** (2012), no. 7, 1398–1413,
  `doi:10.1016/j.jcta.2012.03.014`.
* Peter J. Grabner, Robert F. Tichy, István Nemes, and Attila Pethő, *Generalized Zeckendorf
  expansions*, Applied Mathematics Letters **7** (1994), no. 2, 25–28,
  `doi:10.1016/0893-9659(94)90025-6`.
* Eugene Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer Series in
  Statistics, Springer, New York, 1981, `doi:10.1007/0-387-32792-4`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications **90**, Cambridge University Press, Cambridge, 2002,
  `doi:10.1017/cbo9781107326019`.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.GeneralizedZeckendorf

/-! ### 1. Characteristic polynomial -/

private def blockCoeff (L : List ℕ) (k : Fin L.length) : ℕ :=
  if (k : ℕ) + 1 = L.length then 1 + L[k] else L[k]

private lemma blockCoeff_int_eq (L : List ℕ) (k : Fin L.length) :
    (blockCoeff L k : ℤ) = if (k : ℕ) + 1 = L.length then (1 + L[k] : ℤ) else (L[k] : ℤ) := by
  unfold blockCoeff; split_ifs <;> push_cast <;> rfl

private lemma blockCoeff_real_eq (L : List ℕ) (k : Fin L.length) :
    (blockCoeff L k : ℝ) = if (k : ℕ) + 1 = L.length then (1 + L[k] : ℝ) else (L[k] : ℝ) := by
  unfold blockCoeff; split_ifs <;> push_cast <;> rfl

private lemma blockCoeff_zero_pos {L : List ℕ} (hL : IsPrincipalBlock L) :
    0 < blockCoeff L ⟨0, hL.pos_length⟩ := by
  have := hL.two_le_length
  simpa [blockCoeff, show (0 : ℕ) + 1 ≠ L.length by omega] using hL.head_pos

private lemma blockCoeff_last_pos {L : List ℕ} (hL : 0 < L.length) :
    0 < blockCoeff L ⟨L.length - 1, Nat.sub_lt hL zero_lt_one⟩ := by
  simp [blockCoeff, show L.length - 1 + 1 = L.length by omega]

/-- The integer characteristic polynomial `X^N - ∑_{k=0}^{N-1} b_k X^{N-1-k}` of `L`, where
`b_k = L[k]` for `k + 1 < N` and `b_{N-1} = 1 + L[N-1]`. -/
noncomputable def charPolyInt (L : List ℕ) : Polynomial ℤ :=
  Polynomial.X ^ L.length - ∑ k : Fin L.length,
    Polynomial.C (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℤ) else (L[k] : ℤ)) *
      Polynomial.X ^ (L.length - 1 - k)

theorem charPolyInt_def (L : List ℕ) :
    charPolyInt L = Polynomial.X ^ L.length - ∑ k : Fin L.length,
      Polynomial.C (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℤ) else (L[k] : ℤ)) *
        Polynomial.X ^ (L.length - 1 - k) := by rfl

/-- The real characteristic polynomial `(charPolyInt L).map (Int.castRingHom ℝ)`. -/
noncomputable def charPoly (L : List ℕ) : Polynomial ℝ := (charPolyInt L).map (Int.castRingHom ℝ)

theorem charPoly_def (L : List ℕ) :
    charPoly L = (charPolyInt L).map (Int.castRingHom ℝ) := by rfl

@[simp, grind =] theorem eval_charPoly (L : List ℕ) (x : ℝ) :
    (charPoly L).eval x = Polynomial.aeval x (charPolyInt L) := by
  rw [charPoly_def, Polynomial.eval_map, Polynomial.aeval_def]
  exact congrArg (fun f ↦ Polynomial.eval₂ f x (charPolyInt L)) (RingHom.ext_int _ _)

private lemma degree_tail_charPolyInt_lt {L : List ℕ} (hL : 0 < L.length) :
    (∑ k : Fin L.length,
      Polynomial.C (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℤ) else (L[k] : ℤ)) *
        Polynomial.X ^ (L.length - 1 - k)).degree < (L.length : WithBot ℕ) :=
  (Polynomial.degree_sum_le Finset.univ _).trans_lt <|
    (Finset.sup_lt_iff (WithBot.bot_lt_coe L.length)).mpr fun _ _ ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt <| Nat.cast_lt.mpr <|
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hL zero_lt_one)

/-- For `0 < L.length`, `charPolyInt L` is monic. -/
theorem charPolyInt_monic {L : List ℕ} (hL : 0 < L.length) : (charPolyInt L).Monic := by
  rw [charPolyInt_def]
  exact Polynomial.monic_X_pow_sub (degree_tail_charPolyInt_lt hL)

/-- For `0 < L.length`, `charPoly L` is monic. -/
theorem charPoly_monic {L : List ℕ} (hL : 0 < L.length) : (charPoly L).Monic := by
  rw [charPoly_def]
  exact (charPolyInt_monic hL).map _

/-- For `0 < L.length`, `(charPolyInt L).natDegree = L.length`. -/
theorem natDegree_charPolyInt {L : List ℕ} (hL : 0 < L.length) :
    (charPolyInt L).natDegree = L.length := by
  refine Polynomial.natDegree_eq_of_degree_eq_some ?_
  rw [charPolyInt_def, Polynomial.degree_sub_eq_left_of_degree_lt] <;>
    [simp; simpa using degree_tail_charPolyInt_lt hL]

/-- For `0 < L.length`, `(charPoly L).natDegree = L.length`. -/
theorem natDegree_charPoly {L : List ℕ} (hL : 0 < L.length) :
    (charPoly L).natDegree = L.length := by
  rw [charPoly_def, (charPolyInt_monic hL).natDegree_map _, natDegree_charPolyInt hL]

private lemma aeval_charPolyInt_eq_zero_mul {K : Type*} [Field K] [CharZero K]
    (L : List ℕ) {x : K} (hx : x ≠ 0) : Polynomial.aeval x (charPolyInt L) =
      x ^ L.length * (1 - ∑ k : Fin L.length, (blockCoeff L k : K) * x⁻¹ ^ ((k : ℕ) + 1)) := by
  rw [charPolyInt_def, map_sub, map_pow, Polynomial.aeval_X, map_sum, mul_sub, mul_one,
    Finset.mul_sum]
  refine congrArg (x ^ L.length - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, ← blockCoeff_int_eq]
  push_cast
  have hpow : x ^ L.length * x⁻¹ ^ ((k : ℕ) + 1) = x ^ (L.length - 1 - (k : ℕ)) := by
    rw [show x ^ L.length = x ^ ((L.length - 1 - (k : ℕ)) + ((k : ℕ) + 1)) from
      congrArg (x ^ ·) (by omega), pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow,
      mul_one]
  rw [← hpow]; ring

private lemma aeval_charPolyInt_at_zero_ne {K : Type*} [Field K] [CharZero K]
    {L : List ℕ} (hL : 0 < L.length) : Polynomial.aeval (0 : K) (charPolyInt L) ≠ 0 := by
  rw [charPolyInt_def, map_sub, map_pow, Polynomial.aeval_X, zero_pow hL.ne', zero_sub,
    map_sum, neg_ne_zero]
  let last : Fin L.length := ⟨L.length - 1, Nat.sub_lt hL zero_lt_one⟩
  rw [Finset.sum_eq_single last
    (fun k _ hkne ↦ by rw [map_mul, map_pow, Polynomial.aeval_X,
      zero_pow (fun h0 ↦ hkne (Fin.ext (by simp [last]; omega))), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ last) h), map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, show L.length - 1 - (last : ℕ) = 0 by simp [last], pow_zero, mul_one,
    eq_intCast, ← blockCoeff_int_eq]
  exact_mod_cast (blockCoeff_last_pos hL).ne'

private lemma aeval_charPolyInt_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    (L : List ℕ) {x : K} (hx : x ≠ 0) : Polynomial.aeval x (charPolyInt L) = 0 ↔
      ∑ k : Fin L.length, (blockCoeff L k : K) * x⁻¹ ^ ((k : ℕ) + 1) = 1 := by
  rw [aeval_charPolyInt_eq_zero_mul L hx, mul_eq_zero, or_iff_right (pow_ne_zero _ hx),
    sub_eq_zero, eq_comm]

/-! ### 2. Dominant zero, simplicity, strict dominance, and specializations -/

private noncomputable def invPowerSum (L : List ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin L.length, (blockCoeff L k : ℝ) * x⁻¹ ^ ((k : ℕ) + 1)

private lemma invPowerSum_strictAntiOn {L : List ℕ} (hL : IsPrincipalBlock L) :
    StrictAntiOn (invPowerSum L) (Set.Ioi 0) := fun _ hx _ hy hxy ↦
  Finset.sum_lt_sum (fun _ _ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hy).le (inv_strictAnti₀ hx hxy).le _) (Nat.cast_nonneg _))
    ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (by simpa using inv_strictAnti₀ hx hxy) (Nat.cast_pos.mpr (blockCoeff_zero_pos hL))⟩

private lemma one_lt_invPowerSum_one {L : List ℕ} (hL : IsPrincipalBlock L) :
    1 < invPowerSum L 1 := by
  dsimp only [invPowerSum]; simp only [inv_one, one_pow, mul_one]
  let k₀ : Fin L.length := ⟨0, hL.pos_length⟩
  let k₁ : Fin L.length := ⟨L.length - 1, Nat.sub_lt hL.pos_length zero_lt_one⟩
  have hne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by have := hL.two_le_length; simp [k₀, k₁]; omega)
  have hge := Finset.sum_le_univ_sum_of_nonneg (s := ({k₀, k₁} : Finset (Fin L.length)))
    fun (k : Fin L.length) ↦ (Nat.cast_nonneg (blockCoeff L k) : (0 : ℝ) ≤ _)
  rw [Finset.sum_pair hne] at hge
  linarith [(Nat.one_le_cast.mpr (blockCoeff_zero_pos hL) : (1 : ℝ) ≤ _),
    (Nat.one_le_cast.mpr (blockCoeff_last_pos hL.pos_length) : (1 : ℝ) ≤ _)]

/-- For any principal maximal block `L`, `charPolyInt L` has a unique positive real root. -/
theorem existsUnique_pos_aeval_charPolyInt_eq_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃! ψ : ℝ, 0 < ψ ∧ Polynomial.aeval ψ (charPolyInt L) = 0 := by
  set S : ℝ := ∑ k : Fin L.length, (blockCoeff L k : ℝ)
  have hS_gt : 1 < S := by simpa [invPowerSum, S] using one_lt_invPowerSum_one hL
  have hS1_pos : 0 < 1 + S := by linarith
  have h1_lt : Polynomial.aeval (1 : ℝ) (charPolyInt L) < 0 := by
    rw [aeval_charPolyInt_eq_zero_mul L one_ne_zero, one_pow, one_mul, sub_neg]
    exact one_lt_invPowerSum_one hL
  have hF_S1 : invPowerSum L (1 + S) < 1 := by
    have hle : invPowerSum L (1 + S) ≤ ∑ k : Fin L.length, (blockCoeff L k : ℝ) * (1 + S)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_of_le_one (inv_pos.mpr hS1_pos).le
          ((inv_le_one_iff₀).mpr (Or.inr (by linarith))) (Nat.le_add_left 1 (k : ℕ)))
        (Nat.cast_nonneg _)
    exact hle.trans_lt (by rw [← Finset.sum_mul, ← div_eq_mul_inv, div_lt_one hS1_pos]; linarith)
  have hS1_gt : 0 < Polynomial.aeval (1 + S) (charPolyInt L) := by
    rw [aeval_charPolyInt_eq_zero_mul L hS1_pos.ne']
    exact mul_pos (pow_pos hS1_pos _) (sub_pos.mpr hF_S1)
  have hcont : ContinuousOn (fun x : ℝ ↦ Polynomial.aeval x (charPolyInt L))
      (Set.Icc 1 (1 + S)) := Continuous.continuousOn <| by
    simp_rw [charPolyInt_def, map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul,
      Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]; fun_prop
  obtain ⟨ψ, hψ_mem, hψ_zero⟩ := intermediate_value_Icc (by linarith) hcont ⟨h1_lt.le, hS1_gt.le⟩
  have hψ_pos : 0 < ψ := lt_of_lt_of_le zero_lt_one hψ_mem.1
  refine ⟨ψ, ⟨hψ_pos, hψ_zero⟩, fun x ⟨hx_pos, hx_zero⟩ ↦
    (invPowerSum_strictAntiOn hL).injOn hx_pos hψ_pos <|
      ((aeval_charPolyInt_eq_zero_iff L hx_pos.ne').mp hx_zero).trans
        ((aeval_charPolyInt_eq_zero_iff L hψ_pos.ne').mp hψ_zero).symm⟩

/-- The unique positive real root `ψ_L` of `charPolyInt L` when `IsPrincipalBlock L` (and `0`
otherwise). -/
noncomputable def dominantZero (L : List ℕ) : ℝ :=
  if h : IsPrincipalBlock L then
    Classical.choose (existsUnique_pos_aeval_charPolyInt_eq_zero h).exists else 0

theorem dominantZero_def (L : List ℕ) :
    dominantZero L = if h : IsPrincipalBlock L then
      Classical.choose (existsUnique_pos_aeval_charPolyInt_eq_zero h).exists else 0 := by rfl

/-- If `¬ IsPrincipalBlock L`, then `dominantZero L = 0`. -/
theorem dominantZero_of_not_isPrincipalBlock {L : List ℕ} (hL : ¬ IsPrincipalBlock L) :
    dominantZero L = 0 := by simp [dominantZero_def, hL]

/-- For a principal maximal block `L`, `dominantZero L` is strictly positive. -/
theorem dominantZero_pos {L : List ℕ} (hL : IsPrincipalBlock L) : 0 < dominantZero L := by
  simp only [dominantZero_def, hL, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_pos_aeval_charPolyInt_eq_zero hL).exists).1

/-- For a principal maximal block `L`, `dominantZero L` is a root of `charPolyInt L`. -/
theorem aeval_dominantZero {L : List ℕ} (hL : IsPrincipalBlock L) :
    Polynomial.aeval (dominantZero L) (charPolyInt L) = 0 := by
  simp only [dominantZero_def, hL, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_pos_aeval_charPolyInt_eq_zero hL).exists).2

/-- For a principal maximal block `L`, `dominantZero L` is a root of `charPoly L`. -/
theorem eval_dominantZero {L : List ℕ} (hL : IsPrincipalBlock L) :
    (charPoly L).eval (dominantZero L) = 0 := by rw [eval_charPoly, aeval_dominantZero hL]

/-- For a principal maximal block `L`, `1 < dominantZero L`. -/
theorem one_lt_dominantZero {L : List ℕ} (hL : IsPrincipalBlock L) : 1 < dominantZero L := by
  have hpos := dominantZero_pos hL
  have hlt : invPowerSum L (dominantZero L) < invPowerSum L 1 := by
    dsimp only [invPowerSum]
    rw [(aeval_charPolyInt_eq_zero_iff L hpos.ne').mp (aeval_dominantZero hL)]
    exact one_lt_invPowerSum_one hL
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt1
  · rw [heq] at hlt; exact lt_irrefl _ hlt
  · exact lt_asymm hlt ((invPowerSum_strictAntiOn hL) hpos zero_lt_one hlt1)

/-- Any positive real root of `charPolyInt L` equals `dominantZero L`. -/
theorem eq_dominantZero_of_aeval_zero {L : List ℕ} (hL : IsPrincipalBlock L) {x : ℝ}
    (hx : 0 < x) (hx0 : Polynomial.aeval x (charPolyInt L) = 0) : x = dominantZero L :=
  (existsUnique_pos_aeval_charPolyInt_eq_zero hL).unique
    ⟨hx, hx0⟩ ⟨dominantZero_pos hL, aeval_dominantZero hL⟩

/-- For a principal maximal block `L`, `dominantZero L` is an algebraic integer over `ℤ`. -/
theorem isIntegral_dominantZero {L : List ℕ} (hL : IsPrincipalBlock L) :
    IsIntegral ℤ (dominantZero L) :=
  ⟨charPolyInt L, charPolyInt_monic hL.pos_length, aeval_dominantZero hL⟩

/-- `dominantZero L` is a simple root of `charPolyInt L` with strictly positive derivative. -/
theorem aeval_derivative_charPolyInt_pos {L : List ℕ} (hL : IsPrincipalBlock L) :
    0 < Polynomial.aeval (dominantZero L) (Polynomial.derivative (charPolyInt L)) := by
  set ψ := dominantZero L; have hψ_pos : 0 < ψ := dominantZero_pos hL
  have hchar_eq : charPolyInt L = Polynomial.X ^ L.length - ∑ k : Fin L.length,
      Polynomial.C (blockCoeff L k : ℤ) * Polynomial.X ^ (L.length - 1 - (k : ℕ)) := by
    rw [charPolyInt_def]; exact congrArg (Polynomial.X ^ L.length - ·)
      (Finset.sum_congr rfl fun k _ ↦ by rw [← blockCoeff_int_eq])
  have hzero : (L.length : ℝ) * ψ ^ L.length - ∑ k : Fin L.length,
      (L.length : ℝ) * (blockCoeff L k : ℝ) * ψ ^ (L.length - 1 - (k : ℕ)) = 0 := by
    have h := congrArg ((L.length : ℝ) * ·) (aeval_dominantZero hL)
    rw [hchar_eq, map_sub, map_pow, Polynomial.aeval_X, map_sum, mul_sub, mul_zero,
      Finset.mul_sum] at h
    simpa [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc] using h
  have hderiv : ψ * Polynomial.aeval ψ (Polynomial.derivative (charPolyInt L)) =
      (L.length : ℝ) * ψ ^ L.length - ∑ k : Fin L.length,
        ((L.length - 1 - (k : ℕ) : ℕ) : ℝ) * (blockCoeff L k : ℝ) *
          ψ ^ (L.length - 1 - (k : ℕ)) := by
    rw [hchar_eq, map_sub, Polynomial.derivative_X_pow, map_sum, map_sub, map_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_intCast, Int.cast_natCast,
      mul_sub, map_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (by rw [← mul_assoc, mul_comm ψ, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hL.pos_length]) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Polynomial.derivative_C_mul_X_pow]; simp only [map_mul, map_natCast, map_pow,
      Polynomial.aeval_X]
    cases L.length - 1 - (k : ℕ) with | zero => simp | succ d => simp [pow_succ]; ring
  have hsum_eq : ψ * Polynomial.aeval ψ (Polynomial.derivative (charPolyInt L)) =
      ∑ k : Fin L.length, ((k : ℕ) + 1 : ℝ) * (blockCoeff L k : ℝ) * ψ ^ (L.length - 1 - k) := by
    rw [hderiv, ← sub_zero (_ - ∑ k : Fin L.length, _), ← hzero,
      show ∀ a b c : ℝ, a - b - (a - c) = c - b from fun _ _ _ ↦ by ring, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    rw [← show (L.length : ℝ) - ((L.length - 1 - (k : ℕ) : ℕ) : ℝ) = ((k : ℕ) + 1 : ℝ) from by
      rw [← Nat.cast_sub (by omega)]
      exact_mod_cast show L.length - (L.length - 1 - (k : ℕ)) = (k : ℕ) + 1 by omega]; ring
  exact pos_of_mul_pos_right (hsum_eq ▸ Finset.sum_pos' (fun k _ ↦ by positivity)
    ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _, mul_pos (mul_pos (by positivity)
      (Nat.cast_pos.mpr (blockCoeff_zero_pos hL))) (pow_pos hψ_pos _)⟩) hψ_pos.le

/-- Every complex root `z ≠ dominantZero L` of `charPolyInt L` satisfies `‖z‖ < dominantZero L`. -/
theorem norm_lt_dominantZero_of_aeval_zero {L : List ℕ} (hL : IsPrincipalBlock L) {z : ℂ}
    (hz : Polynomial.aeval z (charPolyInt L) = 0) (hne : z ≠ dominantZero L) :
    ‖z‖ < dominantZero L := by
  set ψ := dominantZero L
  have hz0 : z ≠ 0 := fun h ↦ aeval_charPolyInt_at_zero_ne hL.pos_length (h ▸ hz)
  have hz_sum : ∑ k : Fin L.length, (blockCoeff L k : ℂ) * z⁻¹ ^ ((k : ℕ) + 1) = 1 :=
    (aeval_charPolyInt_eq_zero_iff L hz0).mp hz
  have hnorm_le_F : 1 ≤ invPowerSum L ‖z‖ := (by rw [hz_sum, norm_one] : (1 : ℝ) =
    ‖∑ k : Fin L.length, (blockCoeff L k : ℂ) * z⁻¹ ^ ((k : ℕ) + 1)‖).trans_le <|
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_inv])
  have hψ_F : invPowerSum L ψ = 1 :=
    (aeval_charPolyInt_eq_zero_iff L (dominantZero_pos hL).ne').mp (aeval_dominantZero hL)
  have hnorm_le_ψ : ‖z‖ ≤ ψ := by
    by_contra hgt; linarith [invPowerSum_strictAntiOn hL (dominantZero_pos hL)
      (norm_pos_iff.mpr hz0) (lt_of_not_ge hgt)]
  refine lt_of_le_of_ne hnorm_le_ψ fun heq ↦ ?_
  have hre_eq : ∑ k : Fin L.length, (blockCoeff L k : ℝ) * (z⁻¹ ^ ((k : ℕ) + 1)).re = 1 := by
    simpa [Complex.re_sum] using congrArg Complex.re hz_sum
  have hdiff_sum : ∑ k : Fin L.length,
      (blockCoeff L k : ℝ) * (ψ⁻¹ ^ ((k : ℕ) + 1) - (z⁻¹ ^ ((k : ℕ) + 1)).re) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change invPowerSum L ψ - ∑ k : Fin L.length, _ = 0; rw [hψ_F, hre_eq, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (by rw [norm_pow, norm_inv, heq])))).mp
    hdiff_sum ⟨0, hL.pos_length⟩ (Finset.mem_univ _)
  have hre_inv : (z⁻¹).re = ψ⁻¹ := by
    have hsub0 := (mul_eq_zero.mp hterm_zero).resolve_left
      (Nat.cast_pos.mpr (blockCoeff_zero_pos hL)).ne'
    simp only [zero_add, pow_one, sub_eq_zero] at hsub0; exact hsub0.symm
  have him0 : (z⁻¹).im = 0 := by
    have hsq : (z⁻¹).re ^ 2 + (z⁻¹).im ^ 2 = ‖z⁻¹‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hre_inv, norm_inv, heq] at hsq; nlinarith
  exact hne (inv_injective (Complex.ext (by simpa using hre_inv) (by simpa using him0)))

/-- Over `ℂ`, `charPolyInt L` has `dominantZero L` as its unique simple dominant root. -/
theorem isUniqueSimpleDominantRoot_charPolyInt {L : List ℕ} (hL : IsPrincipalBlock L) :
    (Polynomial.map (Int.castRingHom ℂ) (charPolyInt L)).IsUniqueSimpleDominantRoot
      (dominantZero L : ℂ) := by
  set Pℂ : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) (charPolyInt L)
  have hPℂ_ne : Pℂ ≠ 0 := ((charPolyInt_monic hL.pos_length).map _).ne_zero
  have hreal : ∀ p : Polynomial ℤ, (p.map (Int.castRingHom ℂ)).eval (dominantZero L : ℂ) =
      (Polynomial.aeval (dominantZero L) p : ℝ) := fun p ↦ by
    rw [Polynomial.eval_map, show Int.castRingHom ℂ =
        (Complex.ofRealHom).comp (Int.castRingHom ℝ) from RingHom.ext_int _ _,
      show (dominantZero L : ℂ) = Complex.ofRealHom (dominantZero L) from rfl,
      ← Polynomial.hom_eval₂, show Int.castRingHom ℝ = algebraMap ℤ ℝ from RingHom.ext_int _ _,
      ← Polynomial.aeval_def]; rfl
  have hisRoot : Pℂ.IsRoot (dominantZero L : ℂ) := by
    rw [Polynomial.IsRoot.def, hreal, aeval_dominantZero hL, Complex.ofReal_zero]
  have hderiv_ne : ¬ Pℂ.derivative.IsRoot (dominantZero L : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.derivative_map, hreal]
    exact Complex.ofReal_ne_zero.mpr (aeval_derivative_charPolyInt_pos hL).ne'
  have hmult : Pℂ.rootMultiplicity (dominantZero L : ℂ) = 1 := by
    have := (Polynomial.rootMultiplicity_pos hPℂ_ne).mpr hisRoot
    have := Polynomial.derivative_rootMultiplicity_of_root hisRoot
    rw [Polynomial.rootMultiplicity_eq_zero hderiv_ne] at this; omega
  rw [Polynomial.isUniqueSimpleDominantRoot_iff]
  refine ⟨hPℂ_ne, hmult, fun w hw hne ↦ ?_⟩
  have hwa : Polynomial.aeval w (charPolyInt L) = 0 := by
    rw [Polynomial.aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from RingHom.ext_int _ _,
      Polynomial.eval₂_eq_eval_map]
    simpa [Polynomial.aeval_def, Pℂ] using (Polynomial.mem_rootSet_of_ne hPℂ_ne).mp hw
  simpa [Complex.norm_real, Real.norm_of_nonneg (dominantZero_pos hL).le] using
    norm_lt_dominantZero_of_aeval_zero hL hwa hne

/-- For the Fibonacci block `[1, 0]`, `dominantZero [1, 0]` equals `Real.goldenRatio`. -/
theorem dominantZero_fib : dominantZero [1, 0] = Real.goldenRatio := by
  symm; refine eq_dominantZero_of_aeval_zero isPrincipalBlock_fib Real.goldenRatio_pos ?_
  rw [show Polynomial.aeval Real.goldenRatio (charPolyInt [1, 0]) =
    Real.goldenRatio ^ 2 - (Real.goldenRatio + 1) by simp [charPolyInt_def, Fin.sum_univ_two]]
  linarith [Real.goldenRatio_sq]

/-- For any base `b ≥ 2`, `dominantZero [b - 1, b - 1] = b`. -/
theorem dominantZero_base {b : ℕ} (hb : 2 ≤ b) : dominantZero [b - 1, b - 1] = b := by
  symm; refine eq_dominantZero_of_aeval_zero (isPrincipalBlock_base hb) (by positivity) ?_
  rw [show Polynomial.aeval (b : ℝ) (charPolyInt [b - 1, b - 1]) =
    (b : ℝ) ^ 2 - (((b - 1 : ℕ) : ℝ) * (b : ℝ) + (1 + ((b - 1 : ℕ) : ℝ))) by
      simp [charPolyInt_def, Fin.sum_univ_two], Nat.cast_sub (by omega), Nat.cast_one]; ring

/-! ### 3. Inverse-power recurrence sequence -/

/-- The $1$-indexed inverse-power sequence `invPowerSeq L n = (dominantZero L)⁻¹ ^ (n - 1)`
($\widehat{H}_n = \theta^{n-1}$). -/
noncomputable def invPowerSeq (L : List ℕ) (n : ℕ) : ℝ := (dominantZero L)⁻¹ ^ (n - 1)

theorem invPowerSeq_def (L : List ℕ) (n : ℕ) :
    invPowerSeq L n = (dominantZero L)⁻¹ ^ (n - 1) := by rfl

@[simp, grind =] theorem invPowerSeq_zero (L : List ℕ) : invPowerSeq L 0 = 1 := by
  simp [invPowerSeq_def]

@[simp, grind =] theorem invPowerSeq_one (L : List ℕ) : invPowerSeq L 1 = 1 := by
  simp [invPowerSeq_def]

theorem invPowerSeq_add_one (L : List ℕ) (n : ℕ) :
    invPowerSeq L (n + 1) = (dominantZero L)⁻¹ ^ n := by simp [invPowerSeq_def]

/-- Every term of `invPowerSeq L` is strictly positive when `IsPrincipalBlock L`. -/
theorem invPowerSeq_pos {L : List ℕ} (hL : IsPrincipalBlock L) (n : ℕ) : 0 < invPowerSeq L n := by
  rw [invPowerSeq_def]
  exact pow_pos (inv_pos.mpr (dominantZero_pos hL)) _

/-- Recurrence relation `Ĥ_n = ∑_{k=0}^{N-1} b_k Ĥ_{n+k+1}` for `n ≥ 1`. -/
theorem invPowerSeq_rec {L : List ℕ} (hL : IsPrincipalBlock L) {n : ℕ} (hn : 1 ≤ n) :
    invPowerSeq L n = ∑ k : Fin L.length,
      (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℝ) else (L[k] : ℝ)) *
        invPowerSeq L (n + k + 1) := by
  have hsum : ∑ k : Fin L.length, (blockCoeff L k : ℝ) * (dominantZero L)⁻¹ ^ ((k : ℕ) + 1) = 1 :=
    (aeval_charPolyInt_eq_zero_iff L (dominantZero_pos hL).ne').mp (aeval_dominantZero hL)
  (conv_lhs => rw [← mul_one (invPowerSeq L n), ← hsum]); rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← blockCoeff_real_eq, invPowerSeq_def, invPowerSeq_def,
    show n + (k : ℕ) + 1 - 1 = (n - 1) + ((k : ℕ) + 1) by omega, pow_add]; ring

/-! ### 4. Automaton transition matrix and primitivity -/

/-- The automaton transition matrix `M_L ∈ ℝ^{N × N}` indexed by `Fin L.length`. -/
def transitionMatrix (L : List ℕ) : Matrix (Fin L.length) (Fin L.length) ℝ :=
  Matrix.of fun (u u' : Fin L.length) ↦
    (if (u' : ℕ) = 0 then (if (u : ℕ) + 1 = L.length then (1 + L[u] : ℝ) else (L[u] : ℝ)) else 0) +
      (if (u : ℕ) + 1 = (u' : ℕ) then 1 else 0)

theorem transitionMatrix_def (L : List ℕ) :
    transitionMatrix L = Matrix.of fun (u u' : Fin L.length) ↦
      (if (u' : ℕ) = 0 then (if (u : ℕ) + 1 = L.length then (1 + L[u] : ℝ) else (L[u] : ℝ))
      else 0) + (if (u : ℕ) + 1 = (u' : ℕ) then 1 else 0) := by rfl

theorem transitionMatrix_apply (L : List ℕ) (u u' : Fin L.length) :
    transitionMatrix L u u' =
      (if (u' : ℕ) = 0 then (if (u : ℕ) + 1 = L.length then (1 + L[u] : ℝ) else (L[u] : ℝ))
      else 0) + (if (u : ℕ) + 1 = (u' : ℕ) then 1 else 0) := by rfl

/-- Every entry of `transitionMatrix L` is nonnegative. -/
theorem transitionMatrix_nonneg (L : List ℕ) (u u' : Fin L.length) :
    0 ≤ transitionMatrix L u u' := by rw [transitionMatrix_apply]; split_ifs <;> positivity

private lemma mul_ge_one_pow {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ} {i j k : n}
    (ha : 1 ≤ (A ^ a) i j) (hb : 1 ≤ (A ^ b) j k) : 1 ≤ (A ^ (a + b)) i k :=
  (one_mul (1 : ℝ) ▸ mul_le_mul ha hb zero_le_one (Matrix.pow_apply_nonneg hA a i j)).trans <| by
    rw [pow_add, Matrix.mul_apply]
    exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA a i l)
      (Matrix.pow_apply_nonneg hA b l k)) (Finset.mem_univ j)

private lemma one_le_pow_transitionMatrix_zero_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∀ t : ℕ, 1 ≤ (transitionMatrix L ^ t) ⟨0, hL.pos_length⟩ ⟨0, hL.pos_length⟩
  | 0 => by simp
  | t + 1 => mul_ge_one_pow (transitionMatrix_nonneg L)
      (one_le_pow_transitionMatrix_zero_zero hL t) (by
        have := hL.two_le_length; have hne : (0 : ℕ) + 1 ≠ L.length := by omega
        rw [pow_one, transitionMatrix_apply]; simp only [↓reduceIte, hne]
        simpa using (show (1 : ℝ) ≤ L[0]'(hL.pos_length) by exact_mod_cast hL.head_pos))

private lemma one_le_pow_transitionMatrix_to_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∀ d : ℕ, ∀ u : Fin L.length, L.length - (u : ℕ) = d →
      1 ≤ (transitionMatrix L ^ d) u ⟨0, hL.pos_length⟩
  | 0, u, hu => absurd hu (by have := u.isLt; omega)
  | d + 1, u, hu => by
    by_cases hlast : (u : ℕ) + 1 = L.length
    · obtain rfl : d = 0 := by omega
      rw [pow_one, transitionMatrix_apply]; simp only [↓reduceIte, hlast, hL.pos_length.ne',
        add_zero]; linarith [show (0 : ℝ) ≤ L[u] by positivity]
    · let u' : Fin L.length := ⟨(u : ℕ) + 1, by have := u.isLt; omega⟩
      rw [show d + 1 = 1 + d by omega]
      exact mul_ge_one_pow (transitionMatrix_nonneg L)
        (by rw [pow_one, transitionMatrix_apply]; simp [u'])
        (one_le_pow_transitionMatrix_to_zero hL d u' (by simp [u']; omega))

private lemma one_le_pow_transitionMatrix_from_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∀ k : ℕ, ∀ hk : k < L.length, 1 ≤ (transitionMatrix L ^ k) ⟨0, hL.pos_length⟩ ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => mul_ge_one_pow (transitionMatrix_nonneg L)
      (one_le_pow_transitionMatrix_from_zero hL k (by omega))
      (by rw [pow_one, transitionMatrix_apply]; simp)

/-- Every entry of `(transitionMatrix L) ^ (2 * L.length)` is at least `1`. -/
theorem one_le_pow_transitionMatrix_two_mul {L : List ℕ} (hL : IsPrincipalBlock L)
    (u u' : Fin L.length) : 1 ≤ (transitionMatrix L ^ (2 * L.length)) u u' := by
  let a := L.length - (u : ℕ); let c := (u' : ℕ); have := u'.isLt
  let b := 2 * L.length - (a + c)
  have h123 := mul_ge_one_pow (transitionMatrix_nonneg L)
    (mul_ge_one_pow (transitionMatrix_nonneg L)
      (one_le_pow_transitionMatrix_to_zero hL a u rfl) (one_le_pow_transitionMatrix_zero_zero hL b))
    (one_le_pow_transitionMatrix_from_zero hL c u'.isLt)
  rwa [show a + b + c = 2 * L.length by omega] at h123

/-- The automaton transition matrix `transitionMatrix L` is primitive for every principal maximal
block `L`. -/
theorem transitionMatrix_isPrimitive {L : List ℕ} (hL : IsPrincipalBlock L) :
    (transitionMatrix L).IsPrimitive :=
  ⟨transitionMatrix_nonneg L, 2 * L.length, by have := hL.pos_length; omega,
    fun u u' ↦ zero_lt_one.trans_le (one_le_pow_transitionMatrix_two_mul hL u u')⟩

/-! ### 5. Explicit Perron eigenvectors and quantitative Perron projection -/

/-- Explicit positive right Perron eigenvector `v_u = ∑_{k ≥ u} b_k θ^{k - u + 1}` of
`transitionMatrix L`. -/
noncomputable def rightPerronVec (L : List ℕ) : Fin L.length → ℝ := fun u ↦
  ∑ k : Fin L.length, if u ≤ k then
    (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℝ) else (L[k] : ℝ)) *
      (dominantZero L)⁻¹ ^ ((k : ℕ) - (u : ℕ) + 1) else 0

theorem rightPerronVec_def (L : List ℕ) (u : Fin L.length) :
    rightPerronVec L u = ∑ k : Fin L.length, if u ≤ k then
      (if (k : ℕ) + 1 = L.length then (1 + L[k] : ℝ) else (L[k] : ℝ)) *
        (dominantZero L)⁻¹ ^ ((k : ℕ) - (u : ℕ) + 1) else 0 := by rfl

/-- Explicit positive left Perron eigenvector `w_u = θ^u` of `transitionMatrix L`. -/
noncomputable def leftPerronVec (L : List ℕ) : Fin L.length → ℝ := fun u ↦
  (dominantZero L)⁻¹ ^ (u : ℕ)

theorem leftPerronVec_def (L : List ℕ) (u : Fin L.length) :
    leftPerronVec L u = (dominantZero L)⁻¹ ^ (u : ℕ) := by rfl

/-- At state `0`, the right Perron eigenvector is normalized to `rightPerronVec L ⟨0, _⟩ = 1`. -/
theorem rightPerronVec_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    rightPerronVec L ⟨0, hL.pos_length⟩ = 1 := by
  have hF := (aeval_charPolyInt_eq_zero_iff L (dominantZero_pos hL).ne').mp (aeval_dominantZero hL)
  rw [rightPerronVec_def]; conv_rhs => rw [← hF]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : (⟨0, hL.pos_length⟩ : Fin L.length) ≤ k := Fin.le_def.mpr (Nat.zero_le _)
  simp [hle, blockCoeff_real_eq]

/-- At state `0`, the left Perron eigenvector equals `1`. -/
theorem leftPerronVec_zero {L : List ℕ} (hL : 0 < L.length) :
    leftPerronVec L ⟨0, hL⟩ = 1 := by simp [leftPerronVec_def]

/-- Every entry of `rightPerronVec L` is strictly positive when `IsPrincipalBlock L`. -/
theorem rightPerronVec_pos {L : List ℕ} (hL : IsPrincipalBlock L) (u : Fin L.length) :
    0 < rightPerronVec L u := by
  rw [rightPerronVec_def]
  have hθ : 0 < (dominantZero L)⁻¹ := inv_pos.mpr (dominantZero_pos hL)
  let last : Fin L.length := ⟨L.length - 1, Nat.sub_lt hL.pos_length zero_lt_one⟩
  refine Finset.sum_pos' (fun k _ ↦ by split_ifs <;> positivity) ⟨last, Finset.mem_univ _, ?_⟩
  have hle : u ≤ last := Fin.le_def.mpr (by have := u.isLt; simp only [last]; omega)
  simp only [hle, ↓reduceIte, show (last : ℕ) + 1 = L.length by simp [last]; omega]
  exact mul_pos (by positivity) (pow_pos hθ _)

/-- Every entry of `leftPerronVec L` is strictly positive when `IsPrincipalBlock L`. -/
theorem leftPerronVec_pos {L : List ℕ} (hL : IsPrincipalBlock L) (u : Fin L.length) :
    0 < leftPerronVec L u := by
  rw [leftPerronVec_def]
  exact pow_pos (inv_pos.mpr (dominantZero_pos hL)) _

/-- Right eigenvector equation: `transitionMatrix L *ᵥ rightPerronVec L = dominantZero L •
rightPerronVec L`. -/
theorem transitionMatrix_mulVec_rightPerronVec {L : List ℕ} (hL : IsPrincipalBlock L) :
    transitionMatrix L *ᵥ rightPerronVec L = dominantZero L • rightPerronVec L := by
  have hψ0 : dominantZero L ≠ 0 := (dominantZero_pos hL).ne'
  ext u; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∑ u' : Fin L.length, transitionMatrix L u u' * rightPerronVec L u' =
      (blockCoeff L u : ℝ) + ∑ u' : Fin L.length,
        (if (u : ℕ) + 1 = (u' : ℕ) then 1 else 0) * rightPerronVec L u' := by
    simp_rw [transitionMatrix_apply, ← blockCoeff_real_eq, add_mul, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single ⟨0, hL.pos_length⟩
      (fun u' _ hu' ↦ by simp [show (u' : ℕ) ≠ 0 from fun h ↦ hu' (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [rightPerronVec_zero hL]
  have hrhs_scale : dominantZero L * rightPerronVec L u = (blockCoeff L u : ℝ) +
      ∑ k ∈ Finset.univ.erase u,
        if u ≤ k then (blockCoeff L k : ℝ) * (dominantZero L)⁻¹ ^ ((k : ℕ) - (u : ℕ)) else 0 := by
    rw [rightPerronVec_def, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    refine congrArg₂ (· + ·) (by rw [← blockCoeff_real_eq]; simp only [le_refl, ↓reduceIte,
      Nat.sub_self, zero_add, pow_one]; rw [mul_left_comm, mul_inv_cancel₀ hψ0, mul_one])
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [← blockCoeff_real_eq]; split_ifs
    · rw [pow_succ, mul_left_comm, mul_left_comm (dominantZero L), mul_inv_cancel₀ hψ0, mul_one]
    · simp
  rw [hsplit, hrhs_scale]; congr 1
  by_cases hlast : (u : ℕ) + 1 = L.length
  · rw [Finset.sum_eq_zero fun u' _ ↦ by
        simp [show (u : ℕ) + 1 ≠ (u' : ℕ) by have := u'.isLt; omega],
      Finset.sum_eq_zero fun k hk ↦ by
        have : ¬ u ≤ k := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by
          have := k.isLt; have := Fin.le_def.mp h; omega))
        simp [this]]
  · let u₁ : Fin L.length := ⟨(u : ℕ) + 1, by have := u.isLt; omega⟩
    have hu₁ : (u₁ : ℕ) = (u : ℕ) + 1 := rfl
    have hleft : ∑ u' : Fin L.length,
        (if (u : ℕ) + 1 = (u' : ℕ) then 1 else 0) * rightPerronVec L u' = rightPerronVec L u₁ := by
      rw [Finset.sum_eq_single u₁
        (fun u' _ hu' ↦ by simp [show (u : ℕ) + 1 ≠ (u' : ℕ) from fun h ↦ hu' (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hu₁]
    rw [hleft, rightPerronVec_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [show ¬ u₁ ≤ u by rw [Fin.le_def, hu₁]; omega, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : (k : ℕ) ≠ (u : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hiff : u₁ ≤ k ↔ u ≤ k := by rw [Fin.le_def, Fin.le_def, hu₁]; omega
    rw [← blockCoeff_real_eq]; by_cases huk : u ≤ k
    · simp only [hiff.mpr huk, huk, ↓reduceIte, show (k : ℕ) - (u₁ : ℕ) + 1 = (k : ℕ) - (u : ℕ) by
        have := Fin.le_def.mp huk; rw [hu₁]; omega]
    · simp [huk, mt hiff.mp huk]

/-- Left eigenvector equation: `(transitionMatrix L)ᵀ *ᵥ leftPerronVec L = dominantZero L •
leftPerronVec L`. -/
theorem transpose_transitionMatrix_mulVec_leftPerronVec {L : List ℕ} (hL : IsPrincipalBlock L) :
    (transitionMatrix L)ᵀ *ᵥ leftPerronVec L = dominantZero L • leftPerronVec L := by
  have hψ0 : dominantZero L ≠ 0 := (dominantZero_pos hL).ne'
  have hF : ∑ k : Fin L.length, (blockCoeff L k : ℝ) * (dominantZero L)⁻¹ ^ ((k : ℕ) + 1) = 1 :=
    (aeval_charPolyInt_eq_zero_iff L hψ0).mp (aeval_dominantZero hL)
  ext u'; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hu'0 : (u' : ℕ) = 0
  · have hlhs : ∑ u : Fin L.length, (transitionMatrix L)ᵀ u' u * leftPerronVec L u =
        ∑ u : Fin L.length, (blockCoeff L u : ℝ) * (dominantZero L)⁻¹ ^ (u : ℕ) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Matrix.transpose_apply, transitionMatrix_apply, ← blockCoeff_real_eq,
          leftPerronVec_def]; simp [hu'0]
    have hmul : (dominantZero L)⁻¹ *
        ∑ u : Fin L.length, (blockCoeff L u : ℝ) * (dominantZero L)⁻¹ ^ (u : ℕ) = 1 := by
      rw [Finset.mul_sum, ← hF]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [pow_succ']; ring
    have hsum : ∑ u : Fin L.length, (blockCoeff L u : ℝ) * (dominantZero L)⁻¹ ^ (u : ℕ) =
        dominantZero L := by
      have h := congrArg (dominantZero L * ·) hmul
      rwa [← mul_assoc, mul_inv_cancel₀ hψ0, one_mul, mul_one] at h
    rw [hlhs, hsum, leftPerronVec_def, hu'0, pow_zero, mul_one]
  · let u₀ : Fin L.length := ⟨(u' : ℕ) - 1, by have := u'.isLt; omega⟩
    have hlhs : ∑ u : Fin L.length, (transitionMatrix L)ᵀ u' u * leftPerronVec L u =
        leftPerronVec L u₀ := by
      rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ by
          rw [Matrix.transpose_apply, transitionMatrix_apply]
          simp [hu'0, show (u : ℕ) + 1 ≠ (u' : ℕ) from fun h ↦ hu (Fin.ext (by simp [u₀]; omega))])
        (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.transpose_apply, transitionMatrix_apply,
        leftPerronVec_def]
      simp [hu'0, show (u₀ : ℕ) + 1 = (u' : ℕ) by simp [u₀]; omega]
    rw [hlhs, leftPerronVec_def, leftPerronVec_def]
    conv_rhs => rw [show (u' : ℕ) = ((u' : ℕ) - 1) + 1 by omega, pow_succ']
    simp only [u₀]; rw [← mul_assoc, mul_inv_cancel₀ hψ0, one_mul]

/-- The Perron root of `transitionMatrix L` equals `dominantZero L`. -/
theorem perronRoot_transitionMatrix {L : List ℕ} (hL : IsPrincipalBlock L) :
    (transitionMatrix L).perronRoot = dominantZero L :=
  let _ : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩
  Matrix.perronRoot_eq_of_isIrreducible_mulVec (transitionMatrix_isPrimitive hL).isIrreducible
    (dominantZero_pos hL).le (rightPerronVec_pos hL) (transitionMatrix_mulVec_rightPerronVec hL)

/-- Quantitative Perron–Frobenius exponential convergence for `transitionMatrix L`. -/
theorem exists_perronProjection_exp_bound_transitionMatrix {L : List ℕ} (hL : IsPrincipalBlock L) :
    let M := transitionMatrix L; let ψ := dominantZero L
    let P := Matrix.vecMulVec (rightPerronVec L)
      ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ • leftPerronVec L)
    P * P = P ∧ M * P = ψ • P ∧ P * M = ψ • P ∧ (∀ u u', 0 < P u u') ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
        (∀ m ≥ 1, ‖(ψ⁻¹ • M) ^ m - P‖ ≤ C * ρ ^ m ∧
          ∀ u u', |((ψ⁻¹ • M) ^ m) u u' - P u u'| ≤ C * ρ ^ m) ∧
        Tendsto (fun m ↦ (ψ⁻¹ • M) ^ m) atTop (𝓝 P) := by
  intro M ψ P; have _ : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩
  set v := rightPerronVec L; set s := leftPerronVec L ⬝ᵥ v
  have hs_pos : 0 < s := Finset.sum_pos
    (fun u _ ↦ mul_pos (leftPerronVec_pos hL u) (rightPerronVec_pos hL u)) Finset.univ_nonempty
  set w := s⁻¹ • leftPerronVec L
  have hMw : Mᵀ *ᵥ w = ψ • w := by
    dsimp only [w]; rw [Matrix.mulVec_smul, transpose_transitionMatrix_mulVec_leftPerronVec hL,
      smul_comm]
  have hwv : w ⬝ᵥ v = 1 := by
    dsimp only [w]; rw [smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ hs_pos.ne'
  obtain ⟨ρ, hρ, C, hC, hexp, hlim⟩ :=
    (transitionMatrix_isPrimitive hL).exists_norm_pow_sub_vecMulVec_le
      (dominantZero_pos hL) (rightPerronVec_pos hL) (transitionMatrix_mulVec_rightPerronVec hL)
      hMw hwv
  have hwM : w ᵥ* M = ψ • w := by rwa [← Matrix.mulVec_transpose]
  exact ⟨by simp only [P]; rw [Matrix.vecMulVec_mul_vecMulVec, hwv, one_smul],
    by simp only [P, M]; rw [Matrix.mul_vecMulVec, transitionMatrix_mulVec_rightPerronVec hL,
      Matrix.smul_vecMulVec],
    by simp only [P, M]; rw [Matrix.vecMulVec_mul, hwM, Matrix.vecMulVec_smul],
    fun u u' ↦ mul_pos (rightPerronVec_pos hL u)
      (mul_pos (inv_pos.mpr hs_pos) (leftPerronVec_pos hL u')), ρ, hρ, C, hC, hexp, hlim⟩

/-! ### 6. Automaton word counting and generalized Binet asymptotics -/

private lemma genZeckStep_apply (L : List ℕ) (u : Fin L.length) (d : ℕ) :
    genZeckStep L u d = if d < L[u] then some ⟨0, Fin.pos u⟩
      else if d = L[u] then some ⟨(u + 1) % L.length, Nat.mod_lt _ (Fin.pos u)⟩ else none :=
  genZeckStep_def L u d

private def runStepEquiv (L : List ℕ) (m : ℕ) (u u' : Fin L.length) :
    {ε : List ℕ // ε.length = m + 1 ∧ runGenZeck L u ε = some u'} ≃
      Σ v : Fin L.length, {d : ℕ // genZeckStep L u d = some v} ×
        {t : List ℕ // t.length = m ∧ runGenZeck L v t = some u'} where
  toFun
    | ⟨[], hlen, _⟩ => absurd hlen (Nat.succ_ne_zero m).symm
    | ⟨d :: t, hlen, hrun⟩ => match hstep : genZeckStep L u d with
      | none => absurd (by simp [runGenZeck_cons, hstep] at hrun) id
      | some v => ⟨v, ⟨d, hstep⟩,
          ⟨t, by simpa using hlen, by simpa [runGenZeck_cons, hstep] using hrun⟩⟩
  invFun y := ⟨y.2.1.1 :: y.2.2.1, by simp [y.2.2.2.1],
    by rw [runGenZeck_cons, y.2.1.2, Option.bind_some]; exact y.2.2.2.2⟩
  left_inv
    | ⟨[], hlen, _⟩ => absurd hlen (Nat.succ_ne_zero m).symm
    | ⟨d :: t, _, hrun⟩ => by
      dsimp only; split <;> [rename_i hs; rfl]; simp [runGenZeck_cons, hs] at hrun
  right_inv
    | ⟨v, ⟨d, hd⟩, ⟨t, _, _⟩⟩ => by
      dsimp only; split <;> [rename_i hn; rename_i v' hv']
      · simp [hd] at hn
      · rw [hd] at hv'; cases hv'; rfl

private lemma finite_genZeckStep (L : List ℕ) (u v : Fin L.length) :
    Finite {d : ℕ // genZeckStep L u d = some v} :=
  Finite.of_injective (fun x : {d : ℕ // genZeckStep L u d = some v} ↦
      (⟨x.1, by have hx := x.2; rw [genZeckStep_apply] at hx; split_ifs at hx <;> omega⟩ :
        Fin (L[u] + 1))) fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)

private lemma card_lt_nat (n : ℕ) : Nat.card {d : ℕ // d < n} = n := by
  rw [Nat.card_congr (Equiv.ofBijective (fun x : Fin n ↦ ⟨x.1, x.2⟩)
    ⟨fun _ _ h ↦ Fin.ext (congrArg Subtype.val h), fun y ↦ ⟨⟨y.1, y.2⟩, rfl⟩⟩).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_genZeckStep {L : List ℕ} (hL : IsPrincipalBlock L) (u v : Fin L.length) :
    (Nat.card {d : ℕ // genZeckStep L u d = some v} : ℝ) = transitionMatrix L u v := by
  rw [transitionMatrix_apply]; have _h2 := hL.two_le_length
  by_cases hv0 : (v : ℕ) = 0
  · have hiff : ∀ d : ℕ, genZeckStep L u d = some v ↔ d < blockCoeff L u := fun d ↦ by
      rw [genZeckStep_apply, Fin.getElem_fin]; split_ifs with hlt heq
      · exact ⟨fun _ ↦ by simp only [blockCoeff, Fin.getElem_fin]; split_ifs <;> omega,
          fun _ ↦ congrArg some (Fin.ext hv0.symm)⟩
      · by_cases hlast : (u : ℕ) + 1 = L.length
        · exact ⟨fun _ ↦ by simp [blockCoeff, Fin.getElem_fin, hlast]; omega,
            fun _ ↦ congrArg some (Fin.ext (by dsimp only; rw [hlast, Nat.mod_self, hv0]))⟩
        · have hmod : ((u : ℕ) + 1) % L.length ≠ (v : ℕ) := by
            rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]; omega
          exact ⟨fun h ↦ absurd (by simpa using congrArg Fin.val (Option.some.inj h)) hmod,
            fun hd ↦ by simp [blockCoeff, Fin.getElem_fin, hlast] at hd; omega⟩
      · exact ⟨by simp, fun hd ↦ by
          simp only [blockCoeff, Fin.getElem_fin] at hd; split_ifs at hd <;> omega⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), card_lt_nat, ← blockCoeff_real_eq]
    simp [hv0]
  · have hv0' : (⟨0, Fin.pos u⟩ : Fin L.length) ≠ v := fun h ↦ hv0 (congrArg Fin.val h).symm
    by_cases hsucc : (u : ℕ) + 1 = (v : ℕ)
    · have _ : Unique {d : ℕ // genZeckStep L u d = some v} :=
        ⟨⟨L[u], by
            rw [genZeckStep_apply]
            simp only [Fin.getElem_fin, lt_self_iff_false, ↓reduceIte, Option.some.injEq]
            exact Fin.ext (by dsimp only; rw [hsucc, Nat.mod_eq_of_lt v.isLt])⟩,
          fun x ↦ Subtype.ext (by
            have hx := x.2; rw [genZeckStep_apply] at hx
            split_ifs at hx with _ heq' <;> [exact absurd (Option.some.inj hx) hv0'; exact heq'])⟩
      rw [Nat.card_unique]; simp [hv0, hsucc]
    · have hmod : ((u : ℕ) + 1) % L.length ≠ (v : ℕ) := by
        by_cases hlast : (u : ℕ) + 1 = L.length
        · rw [hlast, Nat.mod_self]; exact Ne.symm hv0
        · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]; exact hsucc
      have _ : IsEmpty {d : ℕ // genZeckStep L u d = some v} := ⟨fun x ↦ by
        have hx := x.2; rw [genZeckStep_apply] at hx
        split_ifs at hx <;> [exact hv0' (Option.some.inj hx);
          exact hmod (by simpa using congrArg Fin.val (Option.some.inj hx))]⟩
      rw [Nat.card_of_isEmpty]; simp [hv0, hsucc]

private lemma finite_runGenZeck_fibers (L : List ℕ) (m : ℕ) (u u' : Fin L.length) :
    Finite {ε : List ℕ // ε.length = m ∧ runGenZeck L u ε = some u'} := by
  induction m generalizing u with
  | zero => exact @Finite.of_subsingleton _ ⟨fun x y ↦ Subtype.ext (by
      rw [List.length_eq_zero_iff.mp x.2.1, List.length_eq_zero_iff.mp y.2.1])⟩
  | succ m ih =>
    have _ := finite_genZeckStep L u; have _ := ih
    exact Finite.of_equiv _ (runStepEquiv L m u u').symm

/-- Entry `(u, u')` of `(transitionMatrix L) ^ m` counts the length-`m` inputs steering the
automaton from state `u` to state `u'`. -/
theorem pow_transitionMatrix_eq_card {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ)
    (u u' : Fin L.length) :
    (transitionMatrix L ^ m) u u' =
      (Nat.card {ε : List ℕ // ε.length = m ∧ runGenZeck L u ε = some u'} : ℝ) := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero]; by_cases hu : u = u'
    · subst hu; have _ : Unique {ε : List ℕ // ε.length = 0 ∧ runGenZeck L u ε = some u} :=
        ⟨⟨[], rfl, runGenZeck_nil L u⟩, fun x ↦ Subtype.ext (List.length_eq_zero_iff.mp x.2.1)⟩
      rw [Nat.card_unique]; simp
    · have _ : IsEmpty {ε : List ℕ // ε.length = 0 ∧ runGenZeck L u ε = some u'} :=
        ⟨fun x ↦ hu (Option.some.inj (by simpa [List.length_eq_zero_iff.mp x.2.1] using x.2.2))⟩
      rw [Nat.card_of_isEmpty]; simp [hu]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    have _ : ∀ v : Fin L.length, Finite ({d : ℕ // genZeckStep L u d = some v} ×
        {t : List ℕ // t.length = m ∧ runGenZeck L v t = some u'}) := fun v ↦
      have _ := finite_genZeckStep L u v; have _ := finite_runGenZeck_fibers L m v u'; inferInstance
    rw [show ∑ v : Fin L.length, transitionMatrix L u v * (transitionMatrix L ^ m) v u' =
        ∑ v : Fin L.length, (Nat.card ({d : ℕ // genZeckStep L u d = some v} ×
          {t : List ℕ // t.length = m ∧ runGenZeck L v t = some u'}) : ℝ) from
      Finset.sum_congr rfl fun v _ ↦ by
        rw [← card_genZeckStep hL u v, ih v, Nat.card_prod, Nat.cast_mul],
      ← Nat.cast_sum, ← Nat.card_sigma, ← Nat.card_congr (runStepEquiv L m u u')]

/-- Fundamental sequence word-counting identity: `H_{m+1} = ∑_{u'} (M_L^m)_{0, u'}`. -/
theorem fundamentalSeq_succ_eq_sum_pow_transitionMatrix {L : List ℕ} (hL : IsPrincipalBlock L)
    (m : ℕ) :
    (fundamentalSeq L (m + 1) : ℝ) =
      ∑ u' : Fin L.length, (transitionMatrix L ^ m) ⟨0, hL.pos_length⟩ u' := by
  have _ := fun u' ↦ finite_runGenZeck_fibers L m ⟨0, hL.pos_length⟩ u'
  have hequiv : {ε : List ℕ // IsGenZeckendorfCirc L ε ∧ ε.length = m} ≃
      Σ u' : Fin L.length,
        {ε : List ℕ // ε.length = m ∧ runGenZeck L ⟨0, hL.pos_length⟩ ε = some u'} :=
    { toFun := fun x ↦ match hrun : runGenZeck L ⟨0, hL.pos_length⟩ x.1 with
        | none => absurd (by
            have hs := (isGenZeckendorfCirc_iff_runGenZeck hL x.1).mp x.2.1; simp [hrun] at hs) id
        | some u' => ⟨u', ⟨x.1, x.2.2, hrun⟩⟩
      invFun := fun y ↦ ⟨y.2.1, (isGenZeckendorfCirc_iff_runGenZeck hL y.2.1).mpr
        (by rw [y.2.2.2]; rfl), y.2.2.1⟩
      left_inv := fun x ↦ by
        dsimp only; split <;> [rename_i hr; rfl]
        have hs := (isGenZeckendorfCirc_iff_runGenZeck hL x.1).mp x.2.1; simp [hr] at hs
      right_inv := fun
        | ⟨u', ⟨ε, _, hr⟩⟩ => by
          dsimp only; split <;> [rename_i hn; rename_i v' hv']
          · simp [hr] at hn
          · rw [hr] at hv'; cases hv'; rfl }
  rw [show ∑ u' : Fin L.length, (transitionMatrix L ^ m) ⟨0, hL.pos_length⟩ u' =
      ∑ u' : Fin L.length, (Nat.card {ε : List ℕ // ε.length = m ∧
        runGenZeck L ⟨0, hL.pos_length⟩ ε = some u'} : ℝ) from
      Finset.sum_congr rfl fun u' _ ↦ pow_transitionMatrix_eq_card hL m ⟨0, hL.pos_length⟩ u',
    ← Nat.cast_sum, ← Nat.card_sigma (α := Fin L.length), ← Nat.card_congr hequiv,
    card_genZeckCirc hL m]

/-- **Generalized Binet Asymptotics**: for every principal maximal block `L`, there exist `δ > 0`
and `r ∈ (0, 1)` such that `|(H_n : ℝ) - δ * ψ_L ^ n| ≤ C * ψ_L ^ (r * n)` for all `n ≥ 1`
(and hence `H_n - δ * ψ_L^n = O(ψ_L^{r n})`). -/
theorem exists_binet_asymptotics {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃ δ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∃ C > 0, ∀ n ≥ 1,
        |(fundamentalSeq L n : ℝ) - δ * dominantZero L ^ n| ≤ C * dominantZero L ^ (r * n)) ∧
      (fun n : ℕ ↦ (fundamentalSeq L n : ℝ) - δ * dominantZero L ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ dominantZero L ^ (r * n)) := by
  have _ : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩
  obtain ⟨_, _, _, hPpos, ρ, hρ, C₀, _, hexp, _⟩ :=
    exists_perronProjection_exp_bound_transitionMatrix hL
  set M := transitionMatrix L; set ψ := dominantZero L
  set P := Matrix.vecMulVec (rightPerronVec L)
    ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ • leftPerronVec L)
  have hψ_gt1 : 1 < ψ := one_lt_dominantZero hL; have hψ_pos : 0 < ψ := zero_lt_one.trans hψ_gt1
  set z : Fin L.length := ⟨0, hL.pos_length⟩; set δ : ℝ := ψ⁻¹ * ∑ u' : Fin L.length, P z u'
  have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr hψ_pos)
    (Finset.sum_pos (fun u' _ ↦ hPpos z u') Finset.univ_nonempty)
  set r : ℝ := max (1 / 2 : ℝ) (1 + Real.log ρ / Real.log ψ)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt1 : r < 1 := max_lt (by norm_num)
    (by linarith [div_neg_of_neg_of_pos (Real.log_neg hρ.1 hρ.2) (Real.log_pos hψ_gt1)])
  have hψρ_le : ψ * ρ ≤ ψ ^ r := by
    rw [Real.rpow_def_of_pos hψ_pos, ← Real.exp_log (mul_pos hψ_pos hρ.1)]
    refine Real.exp_le_exp.mpr ?_; have hle : 1 + Real.log ρ / Real.log ψ ≤ r := le_max_right _ _
    have hmul := (div_le_iff₀ (Real.log_pos hψ_gt1)).mp
      (by linarith : Real.log ρ / Real.log ψ ≤ r - 1)
    rw [Real.log_mul hψ_pos.ne' hρ.1.ne']; linarith
  set C : ℝ := max ((L.length : ℝ) * C₀) (|1 - δ * ψ| + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hbound : ∀ n ≥ 1, |(fundamentalSeq L n : ℝ) - δ * ψ ^ n| ≤ C * ψ ^ (r * n) := by
    intro n hn; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_add, fundamentalSeq_one, Nat.cast_one, pow_one, mul_one]
      have hC_le : C ≤ C * ψ ^ r := by
        simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hψ_gt1.le hr_pos.le) hC_pos.le
      exact ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)).trans hC_le
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hdiff : (fundamentalSeq L (m + 1) : ℝ) - δ * ψ ^ (m + 1) =
          ψ ^ m * ∑ u' : Fin L.length, (((ψ⁻¹ • M) ^ m) z u' - P z u') := by
        rw [fundamentalSeq_succ_eq_sum_pow_transitionMatrix hL m, Finset.sum_sub_distrib, mul_sub]
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
          change (transitionMatrix L ^ m) z u' = _
          rw [smul_pow, Matrix.smul_apply, smul_eq_mul, inv_pow, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero m hψ_pos.ne'), one_mul]
        · dsimp only [δ]; rw [pow_succ', mul_assoc, mul_left_comm (∑ u', P z u') ψ (ψ ^ m),
            ← mul_assoc ψ⁻¹ ψ, inv_mul_cancel₀ hψ_pos.ne', one_mul, mul_comm _ (ψ ^ m)]
      have hsum_abs : |∑ u' : Fin L.length, (((ψ⁻¹ • M) ^ m) z u' - P z u')| ≤
          (L.length : ℝ) * C₀ * ρ ^ m := (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun u' _ ↦ (hexp m hm1).2 z u').trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      have hrpow_m : (ψ * ρ) ^ m ≤ ψ ^ (r * ((m + 1 : ℕ) : ℝ)) :=
        (pow_le_pow_left₀ (mul_pos hψ_pos hρ.1).le hψρ_le m).trans <| by
          rw [← Real.rpow_natCast (ψ ^ r) m, ← Real.rpow_mul hψ_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hψ_gt1.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ m) hr_pos.le)
      rw [hdiff, abs_mul, abs_of_pos (pow_pos hψ_pos m)]
      exact (mul_le_mul_of_nonneg_left hsum_abs (pow_pos hψ_pos m).le).trans_eq
        (by rw [mul_pow]; ring) |>.trans (mul_le_mul (le_max_left _ _) hrpow_m
        (pow_nonneg (mul_pos hψ_pos hρ.1).le m) hC_pos.le)
  refine ⟨δ, hδ_pos, r, ⟨hr_pos, hr_lt1⟩, ⟨C, hC_pos, hbound⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hψ_pos.le _)] using hbound n hn

end PaperLib.GeneralizedZeckendorf
