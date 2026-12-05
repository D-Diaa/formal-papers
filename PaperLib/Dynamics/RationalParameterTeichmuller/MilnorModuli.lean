module

public import PaperLib.Dynamics.RationalParameterTeichmuller.ProjectiveMultiplier

/-!
# Universal Quadratic Multiplier Invariants and Milnor's Moduli Equivalence

Universal commutative-ring quadratic multiplier numerators $S_1, S_2, S_3$
(`Polynomial.quadMultNum1`, `Polynomial.quadMultNum2`, `Polynomial.quadMultNum3`), Milnor's linear
relation $S_3 = S_1 - 2 \, \mathrm{Res}_{2, 2}$ and $\mathrm{M}_2(R)$-covariance, symmetric
invariants $\sigma_1, \sigma_2, \sigma_3$ on `RatMap 2 K` and `RationalModuli 2 K`,
quadratic normal forms (`Dynamics.RatMap.quadTwoFixNF`, `Dynamics.RatMap.quadUnipotentNF`), and the
characteristic-free Milnor--Silverman equivalence $\Sigma : \mathcal{M}_2(K) \simeq K \times K$.

## Main declarations
- `Polynomial.quadMultNum1`, `Polynomial.quadMultNum2`, `Polynomial.quadMultNum3`,
  `Polynomial.resultant_two_two`, `Polynomial.quadMultNum3_eq_sub_two_mul_resultant`,
  `Polynomial.quadMultNum1_pairAdjConj`, `Polynomial.quadMultNum2_pairAdjConj`,
  `Polynomial.quadMultNum3_pairAdjConj`.
- `Dynamics.RatMap.quadSigma1`, `Dynamics.RatMap.quadSigma2`, `Dynamics.RatMap.quadSigma3`,
  `Dynamics.RationalModuli.milnorCoord`, `Dynamics.RatMap.quadTwoFixNF`,
  `Dynamics.RatMap.quadUnipotentNF`, `Dynamics.RationalModuli.milnorEquiv`.
-/
@[expose] public section
open scoped Matrix MatrixGroups Polynomial

namespace Polynomial
section QuadraticInvariants
variable {R : Type*} [CommRing R]
/-- Homogeneous degree-$4$ quadratic multiplier numerator $S_1(p, q) \in R$. -/
noncomputable def quadMultNum1 (p q : R[X]) : R :=
  4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 + 2 * p.coeff 2 ^ 2 * q.coeff 0 ^ 2 -
    p.coeff 2 * p.coeff 1 ^ 2 * q.coeff 1 - 4 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 +
    4 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 - 2 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 +
    p.coeff 1 ^ 3 * q.coeff 2 - 2 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 +
    4 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 + 4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 -
    p.coeff 1 * q.coeff 1 ^ 2 * q.coeff 0 - 6 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 -
    4 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 ^ 3

/-- Definitional unfolding of `Polynomial.quadMultNum1`. -/
lemma quadMultNum1_def (p q : R[X]) : quadMultNum1 p q =
    4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 + 2 * p.coeff 2 ^ 2 * q.coeff 0 ^ 2 -
      p.coeff 2 * p.coeff 1 ^ 2 * q.coeff 1 - 4 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 +
      4 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 -
      2 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 + p.coeff 1 ^ 3 * q.coeff 2 -
      2 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 +
      4 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 +
      4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 - p.coeff 1 * q.coeff 1 ^ 2 * q.coeff 0 -
      6 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 - 4 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 +
      p.coeff 0 * q.coeff 1 ^ 3 := rfl

/-- Homogeneous degree-$4$ quadratic multiplier numerator $S_2(p, q) \in R$. -/
noncomputable def quadMultNum2 (p q : R[X]) : R :=
  4 * p.coeff 2 ^ 3 * p.coeff 0 - p.coeff 2 ^ 2 * p.coeff 1 ^ 2 +
    2 * p.coeff 2 ^ 2 * p.coeff 1 * q.coeff 0 - 4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 +
    10 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 -
    p.coeff 2 * p.coeff 1 * q.coeff 1 * q.coeff 0 -
    4 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 + 5 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 +
    2 * p.coeff 2 * q.coeff 1 * q.coeff 0 ^ 2 - 2 * p.coeff 1 ^ 3 * q.coeff 2 +
    5 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 - p.coeff 1 ^ 2 * q.coeff 1 ^ 2 -
    7 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 - 4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 +
    12 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 + 10 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 -
    2 * p.coeff 0 * q.coeff 1 ^ 3 + 4 * q.coeff 2 * q.coeff 0 ^ 3 - q.coeff 1 ^ 2 * q.coeff 0 ^ 2

/-- Definitional unfolding of `Polynomial.quadMultNum2`. -/
lemma quadMultNum2_def (p q : R[X]) : quadMultNum2 p q =
    4 * p.coeff 2 ^ 3 * p.coeff 0 - p.coeff 2 ^ 2 * p.coeff 1 ^ 2 +
      2 * p.coeff 2 ^ 2 * p.coeff 1 * q.coeff 0 - 4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 +
      10 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 -
      p.coeff 2 * p.coeff 1 * q.coeff 1 * q.coeff 0 -
      4 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 +
      5 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 + 2 * p.coeff 2 * q.coeff 1 * q.coeff 0 ^ 2 -
      2 * p.coeff 1 ^ 3 * q.coeff 2 + 5 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 -
      p.coeff 1 ^ 2 * q.coeff 1 ^ 2 - 7 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 -
      4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 + 12 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 +
      10 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 - 2 * p.coeff 0 * q.coeff 1 ^ 3 +
      4 * q.coeff 2 * q.coeff 0 ^ 3 - q.coeff 1 ^ 2 * q.coeff 0 ^ 2 := rfl

/-- Homogeneous degree-$4$ quadratic multiplier numerator $S_3(p, q) \in R$. -/
noncomputable def quadMultNum3 (p q : R[X]) : R :=
  4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 - p.coeff 2 * p.coeff 1 ^ 2 * q.coeff 1 -
    4 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 +
    2 * p.coeff 2 * p.coeff 1 * q.coeff 1 * q.coeff 0 +
    8 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 - 4 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 +
    p.coeff 1 ^ 3 * q.coeff 2 - 4 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 +
    6 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 + 4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 -
    p.coeff 1 * q.coeff 1 ^ 2 * q.coeff 0 - 8 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 -
    4 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 ^ 3

/-- Definitional unfolding of `Polynomial.quadMultNum3`. -/
lemma quadMultNum3_def (p q : R[X]) : quadMultNum3 p q =
    4 * p.coeff 2 ^ 2 * p.coeff 0 * q.coeff 1 -
      p.coeff 2 * p.coeff 1 ^ 2 * q.coeff 1 - 4 * p.coeff 2 * p.coeff 1 * p.coeff 0 * q.coeff 2 +
      2 * p.coeff 2 * p.coeff 1 * q.coeff 1 * q.coeff 0 +
      8 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 -
      4 * p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 + p.coeff 1 ^ 3 * q.coeff 2 -
      4 * p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 +
      6 * p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 +
      4 * p.coeff 1 * q.coeff 2 * q.coeff 0 ^ 2 - p.coeff 1 * q.coeff 1 ^ 2 * q.coeff 0 -
      8 * p.coeff 0 ^ 2 * q.coeff 2 ^ 2 - 4 * p.coeff 0 * q.coeff 2 * q.coeff 1 * q.coeff 0 +
      p.coeff 0 * q.coeff 1 ^ 3 := rfl

/-- Explicit polynomial expansion of $\mathrm{Res}_{2, 2}(p, q)$ over any commutative ring $R$. -/
theorem resultant_two_two (p q : R[X]) :
    resultant p q 2 2 = p.coeff 2 ^ 2 * q.coeff 0 ^ 2 -
      p.coeff 2 * p.coeff 1 * q.coeff 1 * q.coeff 0 -
      2 * p.coeff 2 * p.coeff 0 * q.coeff 2 * q.coeff 0 + p.coeff 2 * p.coeff 0 * q.coeff 1 ^ 2 +
      p.coeff 1 ^ 2 * q.coeff 2 * q.coeff 0 - p.coeff 1 * p.coeff 0 * q.coeff 2 * q.coeff 1 +
      p.coeff 0 ^ 2 * q.coeff 2 ^ 2 := by
  have hs (i j : Fin 4) : sylvester p q 2 2 i j =
      if (j : ℕ) < 2 then if (j : ℕ) ≤ i ∧ (i : ℕ) ≤ j + 2 then q.coeff (i - j) else 0
      else if (j : ℕ) ≤ i + 2 ∧ (i : ℕ) ≤ j then p.coeff (i + 2 - j) else 0 := by
    by_cases hj : (j : ℕ) < 2
    · rw [ite_eq_left hj]; exact sylvester_apply_of_lt p q (n := 2) (m := 2) i j hj
    · rw [ite_eq_right hj]; exact sylvester_apply_of_le p q (n := 2) (m := 2) i j (not_lt.mp hj)
  change (sylvester p q 2 2).det = _; rw [Matrix.det_succ_row_zero (n := 3)]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three, hs, Fin.succAbove,
    Fin.lt_def]; norm_num; ring

/-- Universal commutative-ring identity $S_3(p, q) = S_1(p, q) - 2 \, \mathrm{Res}_{2, 2}(p, q)$. -/
theorem quadMultNum3_eq_sub_two_mul_resultant (p q : R[X]) :
    quadMultNum3 p q = quadMultNum1 p q - 2 * resultant p q 2 2 := by
  rw [quadMultNum1_def, quadMultNum3_def, resultant_two_two]; ring

/-- Degree-$4$ homogeneity of `Polynomial.quadMultNum1` under simultaneous scalar scaling. -/
lemma quadMultNum1_C_mul (c : R) (p q : R[X]) :
    quadMultNum1 (C c * p) (C c * q) = c ^ 4 * quadMultNum1 p q := by
  simp only [quadMultNum1_def, coeff_C_mul]; ring

/-- Degree-$4$ homogeneity of `Polynomial.quadMultNum2` under simultaneous scalar scaling. -/
lemma quadMultNum2_C_mul (c : R) (p q : R[X]) :
    quadMultNum2 (C c * p) (C c * q) = c ^ 4 * quadMultNum2 p q := by
  simp only [quadMultNum2_def, coeff_C_mul]; ring

/-- Degree-$4$ homogeneity of `Polynomial.quadMultNum3` under simultaneous scalar scaling. -/
lemma quadMultNum3_C_mul (c : R) (p q : R[X]) :
    quadMultNum3 (C c * p) (C c * q) = c ^ 4 * quadMultNum3 p q := by
  simp only [quadMultNum3_def, coeff_C_mul]; ring

private lemma quadMultNum1_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p q : A[X]) :
    quadMultNum1 (p.map φ) (q.map φ) = φ (quadMultNum1 p q) := by simp [quadMultNum1_def, map_ofNat]

private lemma quadMultNum2_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p q : A[X]) :
    quadMultNum2 (p.map φ) (q.map φ) = φ (quadMultNum2 p q) := by simp [quadMultNum2_def, map_ofNat]

private lemma hadj_pairAdjConj_map {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (N : Matrix (Fin 2) (Fin 2) A) (r s : A[X]) :
    (pairAdjConj 2 N (r, s)).1.map ψ = (pairAdjConj 2 (ψ.mapMatrix N) (r.map ψ, s.map ψ)).1 ∧
      (pairAdjConj 2 N (r, s)).2.map ψ = (pairAdjConj 2 (ψ.mapMatrix N) (r.map ψ, s.map ψ)).2 := by
  have hadj_N : ψ.mapMatrix N.adjugate = (ψ.mapMatrix N).adjugate := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  refine ⟨?_, ?_⟩ <;> simp only [pairAdjConj_fst, pairAdjConj_snd, Polynomial.map_add,
    Polynomial.map_mul, map_C, map_homComp, map_mobiusNum, map_mobiusDen, hadj_N,
    RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma coeff_zero_one_two (a b c : R) :
    (C a + C b * X + C c * X ^ 2).coeff 0 = a ∧
      (C a + C b * X + C c * X ^ 2).coeff 1 = b ∧
      (C a + C b * X + C c * X ^ 2).coeff 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_C, coeff_mul_X, coeff_mul_X_pow']

private lemma quadMultNum_pairMobiusConj_field {K : Type*} [Field K] (g : GL (Fin 2) K)
    {p q : K[X]} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    quadMultNum1 (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 =
        (g.det : K) ^ 2 * ((g⁻¹).det : K) ^ 4 * quadMultNum1 p q ∧
      quadMultNum2 (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 =
        (g.det : K) ^ 2 * ((g⁻¹).det : K) ^ 4 * quadMultNum2 p q := by
  revert p q; refine Matrix.GeneralLinearGroup.fin_two_induction
    (P := fun g : GL (Fin 2) K ↦ ∀ {p q : K[X]}, p.natDegree ≤ 2 → q.natDegree ≤ 2 →
      quadMultNum1 (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 =
          (g.det : K) ^ 2 * ((g⁻¹).det : K) ^ 4 * quadMultNum1 p q ∧
        quadMultNum2 (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 =
          (g.det : K) ^ 2 * ((g⁻¹).det : K) ^ 4 * quadMultNum2 p q) ?_ ?_ ?_ ?_ g
  · intro g₁ g₂ ih₁ ih₂ p q hp hq; rw [pairMobiusConj_mul]
    obtain ⟨h1_2, h2_2⟩ := ih₂ hp hq
    obtain ⟨h1_1, h2_1⟩ := ih₁ (natDegree_pairMobiusConj_fst_le 2 g₂ (p, q))
      (natDegree_pairMobiusConj_snd_le 2 g₂ (p, q))
    rw [h1_1, h2_1, h1_2, h2_2, show ((g₁ * g₂).det : K) = (g₁.det : K) * (g₂.det : K) by simp,
      show (((g₁ * g₂)⁻¹).det : K) = ((g₁⁻¹).det : K) * ((g₂⁻¹).det : K) by
        rw [mul_inv_rev, map_mul, Units.val_mul]; ring]; exact ⟨by ring, by ring⟩
  · intro u v p q _ _
    have hdet : ((Matrix.GeneralLinearGroup.diag2 u v).det : K) = (u : K) * (v : K) := by simp
    have hdet_inv : (((Matrix.GeneralLinearGroup.diag2 u v)⁻¹).det : K) = (u : K)⁻¹ * (v : K)⁻¹ :=
      by simp
    rw [hdet, hdet_inv, pairMobiusConj_fst, pairMobiusConj_snd,
      Matrix.GeneralLinearGroup.diag2_inv, mobiusNum_diag2, mobiusDen_diag2,
      Matrix.GeneralLinearGroup.diag2_apply_00, Matrix.GeneralLinearGroup.diag2_apply_01,
      Matrix.GeneralLinearGroup.diag2_apply_10, Matrix.GeneralLinearGroup.diag2_apply_11,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    have hc (r : K[X]) :
        (homComp 2 r (C (u : K)⁻¹ * X) (C (v : K)⁻¹)).coeff 0 = r.coeff 0 * (v : K)⁻¹ ^ 2 ∧
          (homComp 2 r (C (u : K)⁻¹ * X) (C (v : K)⁻¹)).coeff 1 =
            r.coeff 1 * (u : K)⁻¹ * (v : K)⁻¹ ∧
          (homComp 2 r (C (u : K)⁻¹ * X) (C (v : K)⁻¹)).coeff 2 = r.coeff 2 * (u : K)⁻¹ ^ 2 := by
      have heq : homComp 2 r (C (u : K)⁻¹ * X) (C (v : K)⁻¹) =
          C (r.coeff 0 * (v : K)⁻¹ ^ 2) + C (r.coeff 1 * (u : K)⁻¹ * (v : K)⁻¹) * X +
            C (r.coeff 2 * (u : K)⁻¹ ^ 2) * X ^ 2 := by
        rw [homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, pow_zero, mul_one, pow_one, Nat.reduceSub, C_mul, C_pow]; ring
      rw [heq]; exact coeff_zero_one_two _ _ _
    obtain ⟨hp0, hp1, hp2⟩ := hc p; obtain ⟨hq0, hq1, hq2⟩ := hc q
    refine ⟨?_, ?_⟩ <;> · simp only [quadMultNum1_def, quadMultNum2_def, C_0, zero_mul, add_zero,
      zero_add, coeff_C_mul, hp0, hp1, hp2, hq0, hq1, hq2]; field_simp [u.ne_zero, v.ne_zero]
  · intro t p q _ _
    have hdet : ((Matrix.GeneralLinearGroup.trans2 t).det : K) = 1 := by simp
    have hdet_inv : (((Matrix.GeneralLinearGroup.trans2 t)⁻¹).det : K) = 1 := by simp
    rw [hdet, hdet_inv, one_pow, one_pow, one_mul, pairMobiusConj_fst, pairMobiusConj_snd,
      Matrix.GeneralLinearGroup.trans2_inv, mobiusNum_trans2, mobiusDen_trans2,
      Matrix.GeneralLinearGroup.trans2_apply_00, Matrix.GeneralLinearGroup.trans2_apply_01,
      Matrix.GeneralLinearGroup.trans2_apply_10, Matrix.GeneralLinearGroup.trans2_apply_11]
    have hc (r : K[X]) :
        (homComp 2 r (X + C (-t)) 1).coeff 0 = r.coeff 0 - r.coeff 1 * t + r.coeff 2 * t ^ 2 ∧
          (homComp 2 r (X + C (-t)) 1).coeff 1 = r.coeff 1 - 2 * r.coeff 2 * t ∧
          (homComp 2 r (X + C (-t)) 1).coeff 2 = r.coeff 2 := by
      have heq : homComp 2 r (X + C (-t)) 1 =
          C (r.coeff 0 - r.coeff 1 * t + r.coeff 2 * t ^ 2) +
            C (r.coeff 1 - 2 * r.coeff 2 * t) * X + C (r.coeff 2) * X ^ 2 := by
        rw [homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [one_pow, mul_one, pow_zero, pow_one, C_neg, C_add, C_sub, C_mul, C_pow, C_ofNat]
        ring
      rw [heq]; exact coeff_zero_one_two _ _ _
    obtain ⟨hp0, hp1, hp2⟩ := hc p; obtain ⟨hq0, hq1, hq2⟩ := hc q
    refine ⟨?_, ?_⟩ <;> · simp only [quadMultNum1_def, quadMultNum2_def, C_1, C_0, one_mul,
      zero_mul, zero_add, coeff_add, coeff_C_mul, hp0, hp1, hp2, hq0, hq1, hq2]; ring
  · intro p q hp hq; have hpq := pairMobiusConj_swapGL hp hq
    rw [congrArg Prod.fst hpq, congrArg Prod.snd hpq, Dynamics.swapGL_inv, Dynamics.det_swapGL,
      Units.val_neg, Units.val_one]
    have hr0 (r : K[X]) : (reflect 2 r).coeff 0 = r.coeff 2 := by simp [coeff_reflect]
    have hr1 (r : K[X]) : (reflect 2 r).coeff 1 = r.coeff 1 := by simp [coeff_reflect]
    have hr2 (r : K[X]) : (reflect 2 r).coeff 2 = r.coeff 0 := by simp [coeff_reflect]
    refine ⟨?_, ?_⟩ <;> · simp only [quadMultNum1_def, quadMultNum2_def, hr0, hr1, hr2]; ring

private abbrev QuadUnivIdx := Fin 3 ⊕ Fin 3 ⊕ Fin 2 × Fin 2

private lemma quadMultNum_pairAdjConj_aux (M : Matrix (Fin 2) (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    quadMultNum1 (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 =
        M.det ^ 6 * quadMultNum1 p q ∧
      quadMultNum2 (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 =
        M.det ^ 6 * quadMultNum2 p q := by
  let S := MvPolynomial QuadUnivIdx ℤ; let ι : S →+* FractionRing S := algebraMap S (FractionRing S)
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective S (FractionRing S)
  let up : S[X] := ∑ i : Fin 3, C (MvPolynomial.X (Sum.inl i)) * X ^ (i : ℕ)
  let uq : S[X] := ∑ i : Fin 3, C (MvPolynomial.X (Sum.inr (Sum.inl i))) * X ^ (i : ℕ)
  let uM : Matrix (Fin 2) (Fin 2) S := Matrix.of fun r s ↦ MvPolynomial.X (Sum.inr (Sum.inr (r, s)))
  let evalFn : QuadUnivIdx → R := fun
    | Sum.inl i => p.coeff i.1 | Sum.inr (Sum.inl i) => q.coeff i.1
    | Sum.inr (Sum.inr (r, s)) => M r s
  let φ : S →+* R := (MvPolynomial.aeval evalFn).toRingHom
  have hφ_X (idx : QuadUnivIdx) : φ (MvPolynomial.X idx) = evalFn idx := MvPolynomial.aeval_X _ idx
  have hp_map : up.map φ = p := by
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hφ_X]
  have hq_map : uq.map φ = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), ← Fin.sum_univ_eq_sum_range]
    rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hφ_X]
  have hM_map : φ.mapMatrix uM = M := Matrix.ext fun r s ↦ hφ_X (Sum.inr (Sum.inr (r, s)))
  have hup_deg : (up.map ι).natDegree ≤ 2 := natDegree_map_le.trans
    (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2))
  have huq_deg : (uq.map ι).natDegree ≤ 2 := natDegree_map_le.trans
    (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2))
  have huM_det : (ι.mapMatrix uM).det ≠ 0 := by
    rw [← RingHom.map_det, map_ne_zero_iff ι hι]; intro hd0
    let sp : QuadUnivIdx → ℤ := fun
      | Sum.inr (Sum.inr (0, 0)) => 1 | Sum.inr (Sum.inr (1, 1)) => 1 | _ => 0
    have hsp := congrArg (MvPolynomial.aeval sp) hd0; simp [uM, Matrix.det_fin_two, sp] at hsp
  let gF : GL (Fin 2) (FractionRing S) :=
    Matrix.nonsingInvUnit (ι.mapMatrix uM) (isUnit_iff_ne_zero.mpr huM_det)
  have hgF_det : (gF.det : FractionRing S) = (ι.mapMatrix uM).det := rfl
  have hgF_inv_det : ((gF⁻¹).det : FractionRing S) = ((ι.mapMatrix uM).det)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, hgF_det]
  obtain ⟨hf1, hf2⟩ := quadMultNum_pairMobiusConj_field gF hup_deg huq_deg
  have hc : pairAdjConj 2 (ι.mapMatrix uM) (up.map ι, uq.map ι) = _ :=
    pairAdjConj_coe_gl 2 gF (up.map ι, uq.map ι)
  obtain ⟨hm1, hm2⟩ := hadj_pairAdjConj_map ι uM up uq
  have hS1 : quadMultNum1 (pairAdjConj 2 uM (up, uq)).1 (pairAdjConj 2 uM (up, uq)).2 =
      uM.det ^ 6 * quadMultNum1 up uq := hι (by
    rw [← quadMultNum1_map, hm1, hm2, congrArg Prod.fst hc, congrArg Prod.snd hc,
      quadMultNum1_C_mul, hf1, hgF_det, hgF_inv_det, map_mul, map_pow, RingHom.map_det,
      ← quadMultNum1_map]; field_simp [huM_det])
  have hS2 : quadMultNum2 (pairAdjConj 2 uM (up, uq)).1 (pairAdjConj 2 uM (up, uq)).2 =
      uM.det ^ 6 * quadMultNum2 up uq := hι (by
    rw [← quadMultNum2_map, hm1, hm2, congrArg Prod.fst hc, congrArg Prod.snd hc,
      quadMultNum2_C_mul, hf2, hgF_det, hgF_inv_det, map_mul, map_pow, RingHom.map_det,
      ← quadMultNum2_map]; field_simp [huM_det])
  obtain ⟨hmR1, hmR2⟩ := hadj_pairAdjConj_map φ uM up uq; rw [hp_map, hq_map, hM_map] at hmR1 hmR2
  exact ⟨by have h1 := congrArg φ hS1; rwa [← quadMultNum1_map, hmR1, hmR2, map_mul, map_pow,
      RingHom.map_det, hM_map, ← quadMultNum1_map, hp_map, hq_map] at h1,
    by have h2 := congrArg φ hS2; rwa [← quadMultNum2_map, hmR1, hmR2, map_mul, map_pow,
      RingHom.map_det, hM_map, ← quadMultNum2_map, hp_map, hq_map] at h2⟩

/-- Universal covariance $S_1(\widetilde{\mathcal{C}}_2(M, (p, q))) = (\det M)^6 S_1(p, q)$. -/
theorem quadMultNum1_pairAdjConj (M : Matrix (Fin 2) (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    quadMultNum1 (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 =
      M.det ^ 6 * quadMultNum1 p q := (quadMultNum_pairAdjConj_aux M hp hq).1

/-- Universal covariance $S_2(\widetilde{\mathcal{C}}_2(M, (p, q))) = (\det M)^6 S_2(p, q)$. -/
theorem quadMultNum2_pairAdjConj (M : Matrix (Fin 2) (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    quadMultNum2 (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 =
      M.det ^ 6 * quadMultNum2 p q := (quadMultNum_pairAdjConj_aux M hp hq).2

/-- Universal covariance $S_3(\widetilde{\mathcal{C}}_2(M, (p, q))) = (\det M)^6 S_3(p, q)$. -/
theorem quadMultNum3_pairAdjConj (M : Matrix (Fin 2) (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    quadMultNum3 (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 =
      M.det ^ 6 * quadMultNum3 p q := by
  rw [quadMultNum3_eq_sub_two_mul_resultant, quadMultNum1_pairAdjConj M hp hq,
    resultant_pairAdjConj M hp hq, quadMultNum3_eq_sub_two_mul_resultant]; ring
end QuadraticInvariants
end Polynomial

namespace Dynamics
section QuadraticModuli
open Polynomial
variable {K : Type*} [Field K]
/-- Symmetric multiplier invariant $\sigma_1(f) := S_1(p, q) / \mathrm{Res}_{2, 2}(p, q) \in K$. -/
noncomputable def RatMap.quadSigma1 (f : RatMap 2 K) : K :=
  Quotient.liftOn f (fun pq ↦ quadMultNum1 pq.1.1 pq.1.2 / resultant pq.1.1 pq.1.2 2 2)
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ by rw [hp, hq, quadMultNum1_C_mul, resultant_C_mul_left,
      resultant_C_mul_right, ← mul_assoc, ← pow_add, mul_div_mul_left _ _ (pow_ne_zero 4 u.ne_zero)]

/-- Evaluation of `RatMap.quadSigma1` on a representative pair `[p : q]_2`. -/
@[simp, grind =] lemma RatMap.quadSigma1_mkPair (p q : K[X]) (h : IsRationalMapPair 2 p q) :
    (mkPair p q h).quadSigma1 = quadMultNum1 p q / resultant p q 2 2 := rfl

/-- Symmetric multiplier invariant $\sigma_2(f) := S_2(p, q) / \mathrm{Res}_{2, 2}(p, q) \in K$. -/
noncomputable def RatMap.quadSigma2 (f : RatMap 2 K) : K :=
  Quotient.liftOn f (fun pq ↦ quadMultNum2 pq.1.1 pq.1.2 / resultant pq.1.1 pq.1.2 2 2)
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ by rw [hp, hq, quadMultNum2_C_mul, resultant_C_mul_left,
      resultant_C_mul_right, ← mul_assoc, ← pow_add, mul_div_mul_left _ _ (pow_ne_zero 4 u.ne_zero)]

/-- Evaluation of `RatMap.quadSigma2` on a representative pair `[p : q]_2`. -/
@[simp, grind =] lemma RatMap.quadSigma2_mkPair (p q : K[X]) (h : IsRationalMapPair 2 p q) :
    (mkPair p q h).quadSigma2 = quadMultNum2 p q / resultant p q 2 2 := rfl

/-- Symmetric multiplier invariant $\sigma_3(f) := S_3(p, q) / \mathrm{Res}_{2, 2}(p, q) \in K$. -/
noncomputable def RatMap.quadSigma3 (f : RatMap 2 K) : K :=
  Quotient.liftOn f (fun pq ↦ quadMultNum3 pq.1.1 pq.1.2 / resultant pq.1.1 pq.1.2 2 2)
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ by rw [hp, hq, quadMultNum3_C_mul, resultant_C_mul_left,
      resultant_C_mul_right, ← mul_assoc, ← pow_add, mul_div_mul_left _ _ (pow_ne_zero 4 u.ne_zero)]

/-- Evaluation of `RatMap.quadSigma3` on a representative pair `[p : q]_2`. -/
@[simp, grind =] lemma RatMap.quadSigma3_mkPair (p q : K[X]) (h : IsRationalMapPair 2 p q) :
    (mkPair p q h).quadSigma3 = quadMultNum3 p q / resultant p q 2 2 := rfl

/-- Milnor's universal linear relation $\sigma_3(f) = \sigma_1(f) - 2$ on $\mathrm{Rat}_2(K)$. -/
theorem RatMap.quadSigma3_eq_quadSigma1_sub_two (f : RatMap 2 K) :
    f.quadSigma3 = f.quadSigma1 - 2 := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [quadSigma3_mkPair, quadSigma1_mkPair, quadMultNum3_eq_sub_two_mul_resultant, sub_div,
    mul_div_cancel_right₀ 2 (((isRationalMapPair_iff_resultant_ne_zero (by decide) p q).mp h).2.2)]

private lemma quadSigma_gl_smul_aux (S : K[X] → K[X] → K)
    (hC : ∀ (c : K) (p q : K[X]), S (C c * p) (C c * q) = c ^ 4 * S p q)
    (hadj : ∀ (M : Matrix (Fin 2) (Fin 2) K) {p q : K[X]}, p.natDegree ≤ 2 → q.natDegree ≤ 2 →
      S (pairAdjConj 2 M (p, q)).1 (pairAdjConj 2 M (p, q)).2 = M.det ^ 6 * S p q)
    (g : GL (Fin 2) K) {p q : K[X]} (h : IsRationalMapPair 2 p q) :
    S (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 /
        resultant (pairMobiusConj 2 g (p, q)).1 (pairMobiusConj 2 g (p, q)).2 2 2 =
      S p q / resultant p q 2 2 := by
  have hc := pairAdjConj_coe_gl 2 g (p, q)
  have hS := hadj ↑g h.natDegree_left_le h.natDegree_right_le
  have hr := resultant_pairAdjConj (g : Matrix (Fin 2) (Fin 2) K) h.natDegree_left_le
    h.natDegree_right_le
  rw [congrArg Prod.fst hc, congrArg Prod.snd hc, hC] at hS
  rw [congrArg Prod.fst hc, congrArg Prod.snd hc, resultant_C_mul_left, resultant_C_mul_right,
    ← mul_assoc, ← pow_add, show (2 + 2 : ℕ) = 4 from rfl, show (2 ^ 2 + 2 : ℕ) = 6 from rfl] at hr
  have hd0 : (g.det : K) ≠ 0 := Units.ne_zero g.det
  have hd6 : ((g : Matrix (Fin 2) (Fin 2) K).det) ^ 6 ≠ 0 :=
    Matrix.GeneralLinearGroup.val_det_apply g ▸ pow_ne_zero 6 hd0
  rw [← mul_div_mul_left _ _ (pow_ne_zero 4 (pow_ne_zero 2 hd0)), hS, hr, mul_div_mul_left _ _ hd6]

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.quadSigma1`. -/
@[simp] theorem RatMap.quadSigma1_gl_smul (g : GL (Fin 2) K) (f : RatMap 2 K) :
    (g • f).quadSigma1 = f.quadSigma1 :=
  RatMap.induction_on f fun _ _ h ↦
    quadSigma_gl_smul_aux quadMultNum1 quadMultNum1_C_mul quadMultNum1_pairAdjConj g h

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.quadSigma2`. -/
@[simp] theorem RatMap.quadSigma2_gl_smul (g : GL (Fin 2) K) (f : RatMap 2 K) :
    (g • f).quadSigma2 = f.quadSigma2 :=
  RatMap.induction_on f fun _ _ h ↦
    quadSigma_gl_smul_aux quadMultNum2 quadMultNum2_C_mul quadMultNum2_pairAdjConj g h

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.quadSigma3`. -/
@[simp] theorem RatMap.quadSigma3_gl_smul (g : GL (Fin 2) K) (f : RatMap 2 K) :
    (g • f).quadSigma3 = f.quadSigma3 := by
  rw [quadSigma3_eq_quadSigma1_sub_two, quadSigma1_gl_smul, ← quadSigma3_eq_quadSigma1_sub_two]

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.quadSigma1`. -/
@[simp] theorem RatMap.quadSigma1_smul (γ : PGL(2, K)) (f : RatMap 2 K) :
    (γ • f).quadSigma1 = f.quadSigma1 :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ quadSigma1_gl_smul g f

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.quadSigma2`. -/
@[simp] theorem RatMap.quadSigma2_smul (γ : PGL(2, K)) (f : RatMap 2 K) :
    (γ • f).quadSigma2 = f.quadSigma2 :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ quadSigma2_gl_smul g f

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.quadSigma3`. -/
@[simp] theorem RatMap.quadSigma3_smul (γ : PGL(2, K)) (f : RatMap 2 K) :
    (γ • f).quadSigma3 = f.quadSigma3 :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ quadSigma3_gl_smul g f

/-- First symmetric multiplier invariant descended to $\mathcal{M}_2(K)$. -/
noncomputable def RationalModuli.quadSigma1 (m : RationalModuli 2 K) : K :=
  Quotient.liftOn m RatMap.quadSigma1 fun _ _ ⟨γ, hγ⟩ ↦ hγ ▸ RatMap.quadSigma1_smul γ _

/-- Evaluation of `RationalModuli.quadSigma1` on a moduli class `f.toModuli`. -/
@[simp, grind =] lemma RationalModuli.quadSigma1_toModuli (f : RatMap 2 K) :
    RationalModuli.quadSigma1 f.toModuli = f.quadSigma1 := rfl

/-- Second symmetric multiplier invariant descended to $\mathcal{M}_2(K)$. -/
noncomputable def RationalModuli.quadSigma2 (m : RationalModuli 2 K) : K :=
  Quotient.liftOn m RatMap.quadSigma2 fun _ _ ⟨γ, hγ⟩ ↦ hγ ▸ RatMap.quadSigma2_smul γ _

/-- Evaluation of `RationalModuli.quadSigma2` on a moduli class `f.toModuli`. -/
@[simp, grind =] lemma RationalModuli.quadSigma2_toModuli (f : RatMap 2 K) :
    RationalModuli.quadSigma2 f.toModuli = f.quadSigma2 := rfl

/-- Third symmetric multiplier invariant descended to $\mathcal{M}_2(K)$. -/
noncomputable def RationalModuli.quadSigma3 (m : RationalModuli 2 K) : K :=
  Quotient.liftOn m RatMap.quadSigma3 fun _ _ ⟨γ, hγ⟩ ↦ hγ ▸ RatMap.quadSigma3_smul γ _

/-- Evaluation of `RationalModuli.quadSigma3` on a moduli class `f.toModuli`. -/
@[simp, grind =] lemma RationalModuli.quadSigma3_toModuli (f : RatMap 2 K) :
    RationalModuli.quadSigma3 f.toModuli = f.quadSigma3 := rfl

/-- Milnor's universal linear relation $\sigma_3([f]) = \sigma_1([f]) - 2$ on $\mathcal{M}_2(K)$. -/
theorem RationalModuli.quadSigma3_eq_quadSigma1_sub_two (m : RationalModuli 2 K) :
    m.quadSigma3 = m.quadSigma1 - 2 :=
  RatMap.moduli_induction_on m fun f ↦ f.quadSigma3_eq_quadSigma1_sub_two

/-- Milnor coordinate map $\Sigma([f]) := (\sigma_1([f]), \sigma_2([f]))$. -/
noncomputable def RationalModuli.milnorCoord (m : RationalModuli 2 K) : K × K :=
  (m.quadSigma1, m.quadSigma2)

/-- Definitional unfolding of `Dynamics.RationalModuli.milnorCoord`. -/
lemma RationalModuli.milnorCoord_def (m : RationalModuli 2 K) :
    m.milnorCoord = (m.quadSigma1, m.quadSigma2) := rfl

/-- Evaluation of `RationalModuli.milnorCoord` on a moduli class `f.toModuli`. -/
@[simp, grind =] lemma RationalModuli.milnorCoord_toModuli (f : RatMap 2 K) :
    f.toModuli.milnorCoord = (f.quadSigma1, f.quadSigma2) := rfl

/-- When $\mu_1 \mu_2 \neq 1$, $(X^2 + \mu_1 X, \mu_2 X + 1)$ has formal degree $2$. -/
theorem isRationalMapPair_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    IsRationalMapPair 2 (X ^ 2 + C μ₁ * X) (C μ₂ * X + 1) :=
  (isRationalMapPair_iff_resultant_ne_zero (by decide) _ _).mpr
    ⟨(natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 2)
        ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide)))),
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        (natDegree_X_le.trans (by decide))) (by simp)),
      (by rw [resultant_two_two]; simp [coeff_X_pow, coeff_one] :
        resultant (X ^ 2 + C μ₁ * X : K[X]) (C μ₂ * X + 1) 2 2 = 1 - μ₁ * μ₂) ▸
        sub_ne_zero.mpr h.symm⟩

/-- Normal form $f_{\mu_1, \mu_2} := [X^2 + \mu_1 X : \mu_2 X + 1]_2$ for $\mu_1 \mu_2 \neq 1$. -/
noncomputable def RatMap.quadTwoFixNF (μ₁ μ₂ : K) (h : μ₁ * μ₂ ≠ 1) : RatMap 2 K :=
  RatMap.mkPair (X ^ 2 + C μ₁ * X) (C μ₂ * X + 1) (isRationalMapPair_quadTwoFixNF h)

/-- Definitional unfolding of `Dynamics.RatMap.quadTwoFixNF`. -/
lemma RatMap.quadTwoFixNF_def (μ₁ μ₂ : K) (h : μ₁ * μ₂ ≠ 1) :
    RatMap.quadTwoFixNF μ₁ μ₂ h =
      RatMap.mkPair (X ^ 2 + C μ₁ * X) (C μ₂ * X + 1) (isRationalMapPair_quadTwoFixNF h) := rfl

variable (K) in
/-- Over any field $K$, $(X^2 + 1, X)$ is a rational map pair of formal degree $2$. -/
theorem isRationalMapPair_quadUnipotentNF : IsRationalMapPair 2 (X ^ 2 + 1 : K[X]) X :=
  (isRationalMapPair_iff_resultant_ne_zero (by decide) _ _).mpr
    ⟨(natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp)),
      natDegree_X_le.trans (by decide),
      (by rw [resultant_two_two]; simp [coeff_X_pow, coeff_one, coeff_X] :
        resultant (X ^ 2 + 1 : K[X]) X 2 2 = 1) ▸ one_ne_zero⟩

variable (K) in
/-- Unipotent quadratic normal form $f_{\mathrm{uni}} := [X^2 + 1 : X]_2 \in \mathrm{Rat}_2(K)$. -/
noncomputable def RatMap.quadUnipotentNF : RatMap 2 K :=
  RatMap.mkPair (X ^ 2 + 1) X (isRationalMapPair_quadUnipotentNF K)

variable (K) in
/-- Definitional unfolding of `Dynamics.RatMap.quadUnipotentNF`. -/
lemma RatMap.quadUnipotentNF_def :
    RatMap.quadUnipotentNF K = RatMap.mkPair (X ^ 2 + 1) X (isRationalMapPair_quadUnipotentNF K) :=
  rfl

/-- Evaluation $\sigma_1(f_{\mathrm{uni}}) = 3$. -/
@[simp, grind =] theorem RatMap.quadSigma1_quadUnipotentNF :
    (RatMap.quadUnipotentNF K).quadSigma1 = 3 := by
  rw [quadUnipotentNF_def, quadSigma1_mkPair, quadMultNum1_def, resultant_two_two]
  simp only [coeff_add, coeff_X_pow, coeff_one, coeff_X]; norm_num

/-- Evaluation $\sigma_2(f_{\mathrm{uni}}) = 3$. -/
@[simp, grind =] theorem RatMap.quadSigma2_quadUnipotentNF :
    (RatMap.quadUnipotentNF K).quadSigma2 = 3 := by
  rw [quadUnipotentNF_def, quadSigma2_mkPair, quadMultNum2_def, resultant_two_two]
  simp only [coeff_add, coeff_X_pow, coeff_one, coeff_X]; norm_num

/-- Evaluation $\sigma_3(f_{\mathrm{uni}}) = 1$. -/
@[simp, grind =] theorem RatMap.quadSigma3_quadUnipotentNF :
    (RatMap.quadUnipotentNF K).quadSigma3 = 1 := by
  rw [quadSigma3_eq_quadSigma1_sub_two, quadSigma1_quadUnipotentNF]; norm_num

/-- Evaluation $\Sigma([f_{\mathrm{uni}}]) = (3, 3)$ on $\mathcal{M}_2(K)$. -/
theorem RationalModuli.milnorCoord_quadUnipotentNF :
    (RatMap.quadUnipotentNF K).toModuli.milnorCoord = (3, 3) := by simp

/-- Formula for $\sigma_1(f_{\mu_1, \mu_2})$ in terms of $\mu_1$ and $\mu_2$. -/
theorem RatMap.quadSigma1_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).quadSigma1 = μ₁ + μ₂ + (2 - μ₁ - μ₂) / (1 - μ₁ * μ₂) := by
  rw [quadTwoFixNF_def, quadSigma1_mkPair, quadMultNum1_def, resultant_two_two]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num
  field_simp [sub_ne_zero.mpr h.symm]; ring

/-- Evaluation $\sigma_2(f_{\mu_1, \mu_2}) = \mu_1 \mu_2 + \mu_2 \mu_3 + \mu_3 \mu_1$. -/
theorem RatMap.quadSigma2_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).quadSigma2 = μ₁ * μ₂ + μ₂ * ((2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)) +
      ((2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)) * μ₁ := by
  rw [quadTwoFixNF_def, quadSigma2_mkPair, quadMultNum2_def, resultant_two_two]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num
  field_simp [sub_ne_zero.mpr h.symm]; ring

/-- Formula for $\sigma_3(f_{\mu_1, \mu_2})$ in terms of $\mu_1$ and $\mu_2$. -/
theorem RatMap.quadSigma3_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).quadSigma3 = μ₁ * μ₂ * ((2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)) := by
  rw [quadSigma3_eq_quadSigma1_sub_two, quadSigma1_quadTwoFixNF]
  field_simp [sub_ne_zero.mpr h.symm]; ring

/-- `0` is a fixed point of $f_{\mu_1, \mu_2}$. -/
lemma RatMap.zero_mem_fixedPoints_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    P1.finite 0 ∈ (RatMap.quadTwoFixNF μ₁ μ₂ h).fixedPoints := by
  rw [quadTwoFixNF_def, finite_mem_fixedPoints_mkPair_iff]; simp

/-- $\infty$ is a fixed point of $f_{\mu_1, \mu_2}$. -/
lemma RatMap.infty_mem_fixedPoints_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    P1.infty ∈ (RatMap.quadTwoFixNF μ₁ μ₂ h).fixedPoints := by
  rw [quadTwoFixNF_def, infty_mem_fixedPoints_mkPair_iff]; simp [coeff_one]

/-- When $\mu_2 \neq 1$, $(1 - \mu_1) / (1 - \mu_2)$ is a fixed point of $f_{\mu_1, \mu_2}$. -/
lemma RatMap.third_mem_fixedPoints_quadTwoFixNF {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) (hμ₂ : μ₂ ≠ 1) :
    P1.finite ((1 - μ₁) / (1 - μ₂)) ∈ (RatMap.quadTwoFixNF μ₁ μ₂ h).fixedPoints := by
  rw [quadTwoFixNF_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]
  simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one]
  field_simp [sub_ne_zero.mpr hμ₂.symm]; ring

/-- Projective multiplier of $f_{\mu_1, \mu_2}$ at $0$ equals $\mu_1$. -/
@[simp] theorem RatMap.projMultiplier_quadTwoFixNF_zero {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).projMultiplier (P1.finite 0) = μ₁ := by
  have hz := RatMap.zero_mem_fixedPoints_quadTwoFixNF h; rw [quadTwoFixNF_def] at hz ⊢
  rw [projMultiplier_mkPair_finite_eq_sub_div hz]; simp

/-- Projective multiplier of $f_{\mu_1, \mu_2}$ at $\infty$ equals $\mu_2$. -/
@[simp] theorem RatMap.projMultiplier_quadTwoFixNF_infty {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).projMultiplier P1.infty = μ₂ := by
  have hz := RatMap.infty_mem_fixedPoints_quadTwoFixNF h; rw [quadTwoFixNF_def] at hz ⊢
  rw [projMultiplier_mkPair_infty_of_mem hz]; simp [coeff_X_pow, coeff_one]

/-- Projective multiplier of $f_{\mu_1, \mu_2}$ at $(1 - \mu_1) / (1 - \mu_2)$ ($\mu_2 \neq 1$). -/
theorem RatMap.projMultiplier_quadTwoFixNF_third {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) (hμ₂ : μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).projMultiplier (P1.finite ((1 - μ₁) / (1 - μ₂))) =
      (2 - μ₁ - μ₂) / (1 - μ₁ * μ₂) := by
  have hz := RatMap.third_mem_fixedPoints_quadTwoFixNF h hμ₂
  have h12 : 1 - μ₁ * μ₂ ≠ 0 := sub_ne_zero.mpr h.symm
  have h2 : 1 - μ₂ ≠ 0 := sub_ne_zero.mpr hμ₂.symm
  have hden : μ₂ * ((1 - μ₁) / (1 - μ₂)) + 1 ≠ 0 := fun hd ↦ h12 (by
    field_simp [h2] at hd; linear_combination hd)
  rw [quadTwoFixNF_def] at hz ⊢; rw [projMultiplier_mkPair_finite_eq_sub_div hz]
  simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_one,
    Nat.cast_ofNat, mul_one, add_zero, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  rw [div_eq_div_iff hden h12]; apply mul_left_cancel₀ h2
  have hcancel : (1 - μ₂) * ((1 - μ₁) / (1 - μ₂)) = 1 - μ₁ := mul_div_cancel₀ _ h2
  linear_combination ((2 - μ₂) * (1 - μ₁ * μ₂) - (2 - μ₁ - μ₂) * μ₂) * hcancel

private lemma milnorCoord_quadTwoFixNF_ne_three_three {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    (RatMap.quadTwoFixNF μ₁ μ₂ h).toModuli.milnorCoord ≠ (3, 3) := fun heq ↦ by
  set μ₃ := (2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)
  have hs1 : μ₁ + μ₂ + μ₃ = 3 := by
    simpa [RatMap.quadSigma1_quadTwoFixNF, μ₃] using congrArg Prod.fst heq
  have hs2 : μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ = 3 := by
    simpa [RatMap.quadSigma2_quadTwoFixNF, μ₃] using congrArg Prod.snd heq
  have hs3 : μ₁ * μ₂ * μ₃ = 1 := by
    have hdef : μ₃ * (1 - μ₁ * μ₂) = 2 - μ₁ - μ₂ := div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)
    linear_combination -hdef + hs1
  have hμ₁ : μ₁ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 3)
    (by linear_combination μ₁ ^ 2 * hs1 - μ₁ * hs2 + hs3))
  have hμ₂ : μ₂ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 3)
    (by linear_combination μ₂ ^ 2 * hs1 - μ₂ * hs2 + hs3))
  exact h (by rw [hμ₁, hμ₂, mul_one])

private lemma isMobiusConjugate_quadTwoFixNF_of_fixedPoints_zero_infty {f : RatMap 2 K}
    (h0 : P1.finite 0 ∈ f.fixedPoints) (hinf : P1.infty ∈ f.fixedPoints) :
    ∃ (μ₁ μ₂ : K) (h : μ₁ * μ₂ ≠ 1), IsMobiusConjugate f (RatMap.quadTwoFixNF μ₁ μ₂ h) ∧
      f.projMultiplier (P1.finite 0) = μ₁ ∧ f.projMultiplier P1.infty = μ₂ := by
  induction f using RatMap.induction_on with | mk p q h =>
  have hq0 : q.coeff 0 ≠ 0 := coeff_zero_eq_eval_zero q ▸
    RatMap.eval_right_ne_zero_of_finite_mem_fixedPoints h0
  have hp0 : p.coeff 0 = 0 := by
    have hev := (RatMap.finite_mem_fixedPoints_mkPair_iff p q h 0).mp h0
    rwa [eval_fixedPtPoly, zero_mul, zero_sub, neg_eq_zero, ← coeff_zero_eq_eval_zero] at hev
  have hq2 : q.coeff 2 = 0 := (RatMap.infty_mem_fixedPoints_mkPair_iff p q h).mp hinf
  have hp2 : p.coeff 2 ≠ 0 := RatMap.coeff_left_ne_zero_of_infty_mem_fixedPoints hinf
  have hres := ((isRationalMapPair_iff_resultant_ne_zero (by decide) p q).mp h).2.2
  rw [resultant_two_two, hp0, hq2] at hres
  have hfac_ne : p.coeff 2 * q.coeff 0 - p.coeff 1 * q.coeff 1 ≠ 0 := fun hsub ↦
    hres (by linear_combination p.coeff 2 * q.coeff 0 * hsub)
  let μ₁ : K := p.coeff 1 / q.coeff 0; let μ₂ : K := q.coeff 1 / p.coeff 2
  have hμ : μ₁ * μ₂ ≠ 1 := fun h1 ↦ hfac_ne (by
    dsimp only [μ₁, μ₂] at h1; field_simp [hq0, hp2] at h1; linear_combination -h1)
  have hm0 : (RatMap.mkPair p q h).projMultiplier (P1.finite 0) = μ₁ := by
    rw [RatMap.projMultiplier_mkPair_finite_eq_sub_div h0, zero_mul, sub_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_derivative, zero_add,
      Nat.cast_zero, zero_add, mul_one]
  let g : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.diag2 (Units.mk0 (p.coeff 2) hp2) (Units.mk0 (q.coeff 0) hq0)
  refine ⟨μ₁, μ₂, hμ, ⟨Matrix.ProjGenLinGroup.mk g, ?_⟩, hm0,
    RatMap.projMultiplier_mkPair_infty_of_mem hinf⟩
  rw [RatMap.pgl_mk_smul_mkPair, RatMap.quadTwoFixNF_def, RatMap.mkPair_eq_mkPair_iff]
  have hn : mobiusNum ↑g⁻¹ = C (p.coeff 2)⁻¹ * X := by simp [g]
  have hd : mobiusDen ↑g⁻¹ = C (q.coeff 0)⁻¹ := by simp [g]
  have hg00 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = p.coeff 2 := by simp [g]
  have hg01 : (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by simp [g]
  have hg10 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by simp [g]
  have hg11 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = q.coeff 0 := by simp [g]
  have hp2i : C (p.coeff 2) * C (p.coeff 2)⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hp2, C_1]
  have hq0i : C (q.coeff 0) * C (q.coeff 0)⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hq0, C_1]
  refine ⟨1, ?_, ?_⟩
  · rw [Units.val_one, C_1, one_mul, pairMobiusConj_fst, hn, hd, hg00, hg01, C_0, zero_mul,
      add_zero, homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hp0]; dsimp only [μ₁]
    simp only [div_eq_mul_inv, Nat.sub_zero, pow_zero, mul_one, pow_one, C_0, zero_mul, zero_add,
      C_mul]
    linear_combination -C (p.coeff 1) * C (q.coeff 0)⁻¹ * X * hp2i -
      (C (p.coeff 2) * C (p.coeff 2)⁻¹ + 1) * X ^ 2 * hp2i
  · rw [Units.val_one, C_1, one_mul, pairMobiusConj_snd, hn, hd, hg10, hg11, C_0, zero_mul,
      zero_add, homComp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hq2]; dsimp only [μ₂]
    simp only [div_eq_mul_inv, Nat.sub_zero, pow_zero, mul_one, pow_one, C_0, zero_mul, add_zero,
      C_mul]
    linear_combination -(C (q.coeff 1) * C (p.coeff 2)⁻¹ * X +
      C (q.coeff 0) * C (q.coeff 0)⁻¹ + 1) * hq0i

private lemma isMobiusConjugate_quadTwoFixNF_swap {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1) :
    IsMobiusConjugate (RatMap.quadTwoFixNF μ₁ μ₂ h)
      (RatMap.quadTwoFixNF μ₂ μ₁ (mul_comm μ₂ μ₁ ▸ h)) := by
  obtain ⟨ν₁, ν₂, hν, hconj, hm0, hminf⟩ := isMobiusConjugate_quadTwoFixNF_of_fixedPoints_zero_infty
    (f := swapGL K • RatMap.quadTwoFixNF μ₁ μ₂ h)
    (by rw [RatMap.fixedPoints_gl_smul, ← P1.swapGL_smul_infty]
        exact Set.smul_mem_smul_set (RatMap.infty_mem_fixedPoints_quadTwoFixNF h))
    (by rw [RatMap.fixedPoints_gl_smul, ← P1.swapGL_smul_finite_zero]
        exact Set.smul_mem_smul_set (RatMap.zero_mem_fixedPoints_quadTwoFixNF h))
  have hν₁ : ν₁ = μ₂ := by rw [← hm0, ← P1.swapGL_smul_infty,
    RatMap.projMultiplier_gl_smul (by decide), RatMap.projMultiplier_quadTwoFixNF_infty]
  have hν₂ : ν₂ = μ₁ := by rw [← hminf, ← P1.swapGL_smul_finite_zero,
    RatMap.projMultiplier_gl_smul (by decide), RatMap.projMultiplier_quadTwoFixNF_zero]
  subst hν₁; subst hν₂
  exact IsMobiusConjugate.trans ⟨Matrix.ProjGenLinGroup.mk (swapGL K), rfl⟩ hconj

private lemma isMobiusConjugate_quadTwoFixNF_first_third {μ₁ μ₂ : K} (h : μ₁ * μ₂ ≠ 1)
    (hμ₁ : μ₁ ≠ 1) (hμ₂ : μ₂ ≠ 1) (h13 : μ₁ * ((2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)) ≠ 1) :
    IsMobiusConjugate (RatMap.quadTwoFixNF μ₁ μ₂ h)
      (RatMap.quadTwoFixNF μ₁ ((2 - μ₁ - μ₂) / (1 - μ₁ * μ₂)) h13) := by
  let z₃ : K := (1 - μ₁) / (1 - μ₂)
  have hz₃_ne : z₃ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ₁.symm) (sub_ne_zero.mpr hμ₂.symm)
  obtain ⟨g, hg0, hginf⟩ := P1.exists_gl_smul_pair_zero_infty
    (show P1.finite (0 : K) ≠ P1.finite z₃ from fun heq ↦ hz₃_ne (P1.finite_inj.mp heq).symm)
  obtain ⟨ν₁, ν₂, hν, hconj, hm0, hminf⟩ := isMobiusConjugate_quadTwoFixNF_of_fixedPoints_zero_infty
    (f := g • RatMap.quadTwoFixNF μ₁ μ₂ h)
    (by rw [RatMap.fixedPoints_gl_smul, ← hg0]
        exact Set.smul_mem_smul_set (RatMap.zero_mem_fixedPoints_quadTwoFixNF h))
    (by rw [RatMap.fixedPoints_gl_smul, ← hginf]
        exact Set.smul_mem_smul_set (RatMap.third_mem_fixedPoints_quadTwoFixNF h hμ₂))
  have hν₁ : ν₁ = μ₁ := by rw [← hm0, ← hg0, RatMap.projMultiplier_gl_smul (by decide),
    RatMap.projMultiplier_quadTwoFixNF_zero]
  have hν₂ : ν₂ = (2 - μ₁ - μ₂) / (1 - μ₁ * μ₂) := by
    rw [← hminf, ← hginf, RatMap.projMultiplier_gl_smul (by decide),
      RatMap.projMultiplier_quadTwoFixNF_third h hμ₂]
  subst hν₁; subst hν₂; exact IsMobiusConjugate.trans ⟨Matrix.ProjGenLinGroup.mk g, rfl⟩ hconj

private lemma cubic_pair_cases {a₁ a₂ a₃ b₁ b₂ b₃ : K} (hs1 : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (hs2 : a₁ * a₂ + a₂ * a₃ + a₃ * a₁ = b₁ * b₂ + b₂ * b₃ + b₃ * b₁)
    (hs3 : a₁ * a₂ * a₃ = b₁ * b₂ * b₃) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) ∨ (b₁ = a₁ ∧ b₂ = a₃) ∨
      (b₁ = a₃ ∧ b₂ = a₁) ∨ (b₁ = a₂ ∧ b₂ = a₃) ∨ (b₁ = a₃ ∧ b₂ = a₂) := by
  have hfac (x : K) (h : (x - a₁) * (x - a₂) * (x - a₃) = 0) : x = a₁ ∨ x = a₂ ∨ x = a₃ :=
    (mul_eq_zero.mp h).elim
      (fun h12 ↦ (mul_eq_zero.mp h12).elim (Or.inl ∘ sub_eq_zero.mp)
        (Or.inr ∘ Or.inl ∘ sub_eq_zero.mp)) (Or.inr ∘ Or.inr ∘ sub_eq_zero.mp)
  have hb1 := hfac b₁ (by linear_combination -b₁ ^ 2 * hs1 + b₁ * hs2 - hs3)
  have hb2 := hfac b₂ (by linear_combination -b₂ ^ 2 * hs1 + b₂ * hs2 - hs3)
  have hdup {u y z w : K} (h1 : u + y + z = u + u + w)
      (h2 : u * y + y * z + z * u = u * u + u * w + w * u) : y = u ∨ z = u :=
    (mul_eq_zero.mp (show (y - u) * (z - u) = 0 by linear_combination h2 - 2 * u * h1)).imp
      sub_eq_zero.mp sub_eq_zero.mp
  rcases hb1 with hb1 | hb1 | hb1 <;> rcases hb2 with hb2 | hb2 | hb2
  · rw [hb1, hb2] at hs1 hs2
    exact (hdup hs1 hs2).elim (fun h ↦ Or.inl ⟨hb1, hb2.trans h.symm⟩)
      (fun h ↦ Or.inr (Or.inr (Or.inl ⟨hb1, hb2.trans h.symm⟩)))
  · exact Or.inl ⟨hb1, hb2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hb1, hb2⟩))
  · exact Or.inr (Or.inl ⟨hb1, hb2⟩)
  · exact (hdup (u := a₂) (y := a₁) (z := a₃) (w := b₃)
        (by rw [hb1, hb2] at hs1; linear_combination hs1)
        (by rw [hb1, hb2] at hs2; linear_combination hs2)).elim
      (fun h ↦ Or.inr (Or.inl ⟨hb1, hb2.trans h.symm⟩))
      (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, hb2.trans h.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, hb2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, hb2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1, hb2⟩))))
  · exact (hdup (u := a₃) (y := a₁) (z := a₂) (w := b₃)
        (by rw [hb1, hb2] at hs1; linear_combination hs1)
        (by rw [hb1, hb2] at hs2; linear_combination hs2)).elim
      (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, hb2.trans h.symm⟩))))
      (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1, hb2.trans h.symm⟩)))))

private lemma isMobiusConjugate_quadTwoFixNF_of_milnorCoord_eq {μ₁ μ₂ ν₁ ν₂ : K}
    (hμ : μ₁ * μ₂ ≠ 1) (hν : ν₁ * ν₂ ≠ 1)
    (heq : (RatMap.quadTwoFixNF μ₁ μ₂ hμ).toModuli.milnorCoord =
      (RatMap.quadTwoFixNF ν₁ ν₂ hν).toModuli.milnorCoord) :
    IsMobiusConjugate (RatMap.quadTwoFixNF μ₁ μ₂ hμ) (RatMap.quadTwoFixNF ν₁ ν₂ hν) := by
  let μ₃ : K := (2 - μ₁ - μ₂) / (1 - μ₁ * μ₂); let ν₃ : K := (2 - ν₁ - ν₂) / (1 - ν₁ * ν₂)
  have hs1 : μ₁ + μ₂ + μ₃ = ν₁ + ν₂ + ν₃ := by
    simpa [RatMap.quadSigma1_quadTwoFixNF, μ₃, ν₃] using congrArg Prod.fst heq
  have hs2 : μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ = ν₁ * ν₂ + ν₂ * ν₃ + ν₃ * ν₁ := by
    simpa [RatMap.quadSigma2_quadTwoFixNF, μ₃, ν₃] using congrArg Prod.snd heq
  have hs3 : μ₁ * μ₂ * μ₃ = ν₁ * ν₂ * ν₃ := by
    have h := congrArg (fun x : K ↦ x - 2) (congrArg Prod.fst heq)
    simpa only [RationalModuli.milnorCoord_toModuli, ← RatMap.quadSigma3_eq_quadSigma1_sub_two,
      RatMap.quadSigma3_quadTwoFixNF] using h
  have hnf_eq {a₁ a₂ b₁ b₂ : K} (ha : a₁ * a₂ ≠ 1) (hb : b₁ * b₂ ≠ 1) (h1 : a₁ = b₁)
      (h2 : a₂ = b₂) : RatMap.quadTwoFixNF a₁ a₂ ha = RatMap.quadTwoFixNF b₁ b₂ hb := by
    subst h1; subst h2; rfl
  have hbranch {a b : K} (hab : a * b ≠ 1) (ha3 : a * ((2 - a - b) / (1 - a * b)) ≠ 1) :
      IsMobiusConjugate (RatMap.quadTwoFixNF a b hab)
        (RatMap.quadTwoFixNF a ((2 - a - b) / (1 - a * b)) ha3) := by
    by_cases ha : a = 1
    · subst ha; have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (by simpa using Ne.symm hab)
      exact absurd (by rw [one_mul, one_mul, show 2 - 1 - b = 1 - b by ring, div_self h1b]) ha3
    · by_cases hb : b = 1
      · subst hb; have hc1 : (2 - a - 1) / (1 - a * 1) = 1 := by
          rw [mul_one, show 2 - a - 1 = 1 - a by ring]
          exact div_self (sub_ne_zero.mpr (Ne.symm ha))
        rw [hnf_eq hab ha3 rfl hc1.symm]; exact IsMobiusConjugate.refl _
      · exact isMobiusConjugate_quadTwoFixNF_first_third hab ha hb ha3
  have hμ₃_swap : (2 - μ₂ - μ₁) / (1 - μ₂ * μ₁) = μ₃ := by dsimp [μ₃]; congr 1 <;> ring
  rcases cubic_pair_cases hs1 hs2 hs3 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hnf_eq hν hμ h1 h2]; exact IsMobiusConjugate.refl _
  · rw [hnf_eq hν (mul_comm μ₂ μ₁ ▸ hμ) h1 h2]; exact isMobiusConjugate_quadTwoFixNF_swap hμ
  · have h13 : μ₁ * μ₃ ≠ 1 := by rwa [h1, h2] at hν
    rw [hnf_eq hν h13 h1 h2]; exact hbranch hμ h13
  · have h13 : μ₁ * μ₃ ≠ 1 := by rw [mul_comm]; rwa [h1, h2] at hν
    rw [hnf_eq hν (mul_comm μ₃ μ₁ ▸ h13) h1 h2]
    exact (hbranch hμ h13).trans (isMobiusConjugate_quadTwoFixNF_swap h13)
  · have hμ' : μ₂ * μ₁ ≠ 1 := mul_comm μ₂ μ₁ ▸ hμ
    have h23' : μ₂ * ((2 - μ₂ - μ₁) / (1 - μ₂ * μ₁)) ≠ 1 := by rwa [hμ₃_swap, ← h1, ← h2]
    rw [hnf_eq hν h23' h1 (h2.trans hμ₃_swap.symm)]
    exact (isMobiusConjugate_quadTwoFixNF_swap hμ).trans (hbranch hμ' h23')
  · have hμ' : μ₂ * μ₁ ≠ 1 := mul_comm μ₂ μ₁ ▸ hμ
    have h23 : μ₂ * μ₃ ≠ 1 := by rw [mul_comm]; rwa [h1, h2] at hν
    have h23' : μ₂ * ((2 - μ₂ - μ₁) / (1 - μ₂ * μ₁)) ≠ 1 := by rwa [hμ₃_swap]
    rw [hnf_eq hν (mul_comm ((2 - μ₂ - μ₁) / (1 - μ₂ * μ₁)) μ₂ ▸ h23')
      (h1.trans hμ₃_swap.symm) h2]
    exact ((isMobiusConjugate_quadTwoFixNF_swap hμ).trans (hbranch hμ' h23')).trans
      (isMobiusConjugate_quadTwoFixNF_swap h23')
end QuadraticModuli
section AlgClosedModuliBijection
open Polynomial
variable {K : Type*} [Field K] [IsAlgClosed K]
private lemma exists_three_roots_cubic (s₁ s₂ s₃ : K) :
    ∃ μ₁ μ₂ μ₃ : K,
      μ₁ + μ₂ + μ₃ = s₁ ∧ μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ = s₂ ∧ μ₁ * μ₂ * μ₃ = s₃ := by
  let P : K[X] := X ^ 3 - C s₁ * X ^ 2 + C s₂ * X - C s₃
  have hlt1 : (C s₁ * X ^ 2 - C s₂ * X + C s₃).natDegree < 3 := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by simp))
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      (((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)).trans_lt (by decide))
      (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by decide)))
  have hP_sub : P = X ^ 3 - (C s₁ * X ^ 2 - C s₂ * X + C s₃) := by dsimp [P]; ring
  have hdeg : P.natDegree = 3 := by
    rw [hP_sub, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt1), natDegree_X_pow]
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hstep {R : K[X]} {n : ℕ} (hR0 : R ≠ 0) (hR : R.natDegree = n + 1) :
      ∃ μ : K, ∃ Q : K[X], R = (X - C μ) * Q ∧ Q ≠ 0 ∧ Q.natDegree = n := by
    have hpos : 0 < R.degree := by
      rw [degree_eq_natDegree hR0, hR]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root R hpos.ne'
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hμ
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hR0)
    have hdegQ : Q.natDegree = n := by
      have := congrArg natDegree hQ
      rw [hR, natDegree_mul (X_sub_C_ne_zero μ) hQ0, natDegree_X_sub_C] at this; omega
    exact ⟨μ, Q, hQ, hQ0, hdegQ⟩
  obtain ⟨μ₁, Q, hQ, hQ0, hdegQ⟩ := hstep hP0 hdeg
  obtain ⟨μ₂, L, hL, hL0, hdegL⟩ := hstep hQ0 hdegQ
  obtain ⟨μ₃, c_poly, hc_poly, _, hdegc⟩ := hstep hL0 hdegL
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdegc
  have hP_fac : P = C c * ((X - C μ₁) * (X - C μ₂) * (X - C μ₃)) := by rw [hQ, hL, hc_poly]; ring
  have hprod : (X - C μ₁) * (X - C μ₂) * (X - C μ₃) = X ^ 3 - C (μ₁ + μ₂ + μ₃) * X ^ 2 +
      C (μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁) * X - C (μ₁ * μ₂ * μ₃) := by simp only [C_add, C_mul]; ring
  have hc1 : c = 1 := by
    have h3 := congrArg (fun f : K[X] ↦ f.coeff 3) hP_fac; rw [hprod] at h3; dsimp [P] at h3
    simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C] at h3
    norm_num at h3; exact h3.symm
  rw [hc1, C_1, one_mul, hprod] at hP_fac
  have hk2 := congrArg (fun f : K[X] ↦ f.coeff 2) hP_fac
  have hk1 := congrArg (fun f : K[X] ↦ f.coeff 1) hP_fac
  have hk0 := congrArg (fun f : K[X] ↦ f.coeff 0) hP_fac
  dsimp [P] at hk2 hk1 hk0
  simp only [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hk2 hk1 hk0
  norm_num at hk2 hk1 hk0
  exact ⟨μ₁, μ₂, μ₃, by linear_combination hk2, by linear_combination -hk1,
    by linear_combination -hk0⟩

private lemma exists_quadTwoFixNF_of_ne_three_three {s₁ s₂ : K} (hs : (s₁, s₂) ≠ (3, 3)) :
    ∃ (μ₁ μ₂ : K) (h : μ₁ * μ₂ ≠ 1),
      (RatMap.quadTwoFixNF μ₁ μ₂ h).toModuli.milnorCoord = (s₁, s₂) := by
  obtain ⟨μ₁, μ₂, μ₃, h1, h2, h3⟩ := exists_three_roots_cubic s₁ s₂ (s₁ - 2)
  have hnot_all : ¬ (μ₁ * μ₂ = 1 ∧ μ₂ * μ₃ = 1 ∧ μ₃ * μ₁ = 1) := fun ⟨hp12, hp23, hp31⟩ ↦ by
    have h23_eq : μ₂ = μ₃ := mul_left_cancel₀ (left_ne_zero_of_mul (hp12.symm ▸ one_ne_zero))
      (hp12.trans (mul_comm μ₃ μ₁ ▸ hp31.symm)); subst h23_eq
    have h12_eq : μ₁ = μ₂ := mul_right_cancel₀ (left_ne_zero_of_mul (hp23.symm ▸ one_ne_zero))
      (hp12.trans hp23.symm); subst h12_eq
    have h2m : (2 : K) * (μ₁ - 1) = 0 := by linear_combination -(h3 - μ₁ * hp12 - h1)
    have hm1 : μ₁ = 1 := (mul_eq_zero.mp h2m).elim
      (fun h20 ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
        (by linear_combination hp12 + (1 - μ₁) * h20))) sub_eq_zero.mp
    subst hm1; exact hs (Prod.ext (by linear_combination -h1) (by linear_combination -h2))
  have hmk {a b c : K} (hab : a * b ≠ 1) (hs1 : a + b + c = s₁) (hs2 : a * b + b * c + c * a = s₂)
      (hs3 : a * b * c = s₁ - 2) :
      (RatMap.quadTwoFixNF a b hab).toModuli.milnorCoord = (s₁, s₂) := by
    have hc : c = (2 - a - b) / (1 - a * b) :=
      (eq_div_iff (sub_ne_zero.mpr hab.symm)).mpr (by linear_combination -hs3 + hs1)
    rw [RationalModuli.milnorCoord_toModuli, RatMap.quadSigma1_quadTwoFixNF,
      RatMap.quadSigma2_quadTwoFixNF, ← hc, hs1, hs2]
  by_cases h12 : μ₁ * μ₂ ≠ 1
  · exact ⟨μ₁, μ₂, h12, hmk h12 h1 h2 h3⟩
  · by_cases h23 : μ₂ * μ₃ ≠ 1
    · exact ⟨μ₂, μ₃, h23, hmk (a := μ₂) (b := μ₃) (c := μ₁) h23 (by linear_combination h1)
        (by linear_combination h2) (by linear_combination h3)⟩
    · have h31 : μ₃ * μ₁ ≠ 1 := fun h31 ↦ hnot_all ⟨not_ne_iff.mp h12, not_ne_iff.mp h23, h31⟩
      exact ⟨μ₃, μ₁, h31, hmk (a := μ₃) (b := μ₁) (c := μ₂) h31 (by linear_combination h1)
        (by linear_combination h2) (by linear_combination h3)⟩

private lemma fixedPoints_nonempty_ratMapTwo (f : RatMap 2 K) : f.fixedPoints.Nonempty := by
  induction f using RatMap.induction_on with | mk p q h =>
  by_cases hinf : P1.infty ∈ (RatMap.mkPair p q h).fixedPoints
  · exact ⟨P1.infty, hinf⟩
  · have hq2 : q.coeff 2 ≠ 0 := mt (RatMap.infty_mem_fixedPoints_mkPair_iff p q h).mpr hinf
    have hdeg3 : (fixedPtPoly p q).natDegree = 3 :=
      le_antisymm (natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (by decide))
        h.natDegree_right_le) (le_natDegree_of_ne_zero (by
          rw [fixedPtPoly_def, coeff_sub, coeff_X_mul,
            coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.natDegree_left_le), sub_zero]
          exact hq2))
    have hH0 : fixedPtPoly p q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg3
    have hpos : 0 < (fixedPtPoly p q).degree := by rw [degree_eq_natDegree hH0, hdeg3]; decide
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (fixedPtPoly p q) hpos.ne'
    exact ⟨P1.finite x, (RatMap.finite_mem_fixedPoints_mkPair_iff p q h x).mpr hx⟩

private lemma isMobiusConjugate_quadUnipotentNF_of_unique_infty {f : RatMap 2 K}
    (huniq : f.fixedPoints = {P1.infty}) : IsMobiusConjugate f (RatMap.quadUnipotentNF K) := by
  induction f using RatMap.induction_on with | mk p q h =>
  have hinf : P1.infty ∈ (RatMap.mkPair p q h).fixedPoints := huniq ▸ Set.mem_singleton _
  have hno_fin : ∀ x : K, (fixedPtPoly p q).eval x ≠ 0 := fun x hx0 ↦ by
    have hmem := (RatMap.finite_mem_fixedPoints_mkPair_iff p q h x).mpr hx0
    rw [huniq, Set.mem_singleton_iff] at hmem; exact P1.finite_ne_infty x hmem
  have hdeg0 : (fixedPtPoly p q).natDegree = 0 := by
    by_contra hpos
    have hH0 : fixedPtPoly p q ≠ 0 := fun h0 ↦ hpos (by simp [h0])
    have hd_pos : 0 < (fixedPtPoly p q).degree := by
      rw [degree_eq_natDegree hH0]; exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (fixedPtPoly p q) hd_pos.ne'; exact hno_fin x hx
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp hdeg0; have ha := ha.symm
  have ha0 : a ≠ 0 := fun h0 ↦ hno_fin 0 (by rw [ha, h0, C_0, eval_zero])
  have hq2 : q.coeff 2 = 0 := (RatMap.infty_mem_fixedPoints_mkPair_iff p q h).mp hinf
  have hp2 : p.coeff 2 ≠ 0 := RatMap.coeff_left_ne_zero_of_infty_mem_fixedPoints hinf
  have hc2 := congrArg (fun r : K[X] ↦ r.coeff 2) ha
  have hc1 := congrArg (fun r : K[X] ↦ r.coeff 1) ha
  have hc0 := congrArg (fun r : K[X] ↦ r.coeff 0) ha
  rw [fixedPtPoly_def, coeff_sub, coeff_X_mul] at hc2 hc1
  rw [fixedPtPoly_def, coeff_sub, coeff_X_mul_zero, zero_sub] at hc0
  simp only [coeff_C, reduceCtorEq, ↓reduceIte] at hc2 hc1 hc0
  have hq1 : q.coeff 1 = p.coeff 2 := sub_eq_zero.mp hc2
  have hp1 : p.coeff 1 = q.coeff 0 := (sub_eq_zero.mp hc1).symm
  have hrat : p.coeff 0 * (p.coeff 2)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_eq_iff_eq_neg.mp hc0 ▸ neg_ne_zero.mpr ha0) (inv_ne_zero hp2)
  let Qsq : K[X] := X ^ 2 - C (p.coeff 0 * (p.coeff 2)⁻¹)
  have hQdeg : Qsq.natDegree = 2 := by
    change (X ^ 2 - C (p.coeff 0 * (p.coeff 2)⁻¹)).natDegree = 2
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
      natDegree_X_pow]
  have hQpos : 0 < Qsq.degree := by
    rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hQdeg), hQdeg]; decide
  obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root Qsq hQpos.ne'
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hc_root
  have hc0_ne : c ≠ 0 := fun hc0 ↦ hrat (by rw [← hc_root, hc0, sq, zero_mul])
  have hp0_eq : p.coeff 0 = p.coeff 2 * c ^ 2 := by rw [hc_root]; field_simp [hp2]
  let t₀ : K := q.coeff 0 * (p.coeff 2)⁻¹
  let g : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.diag2 (Units.mk0 c⁻¹ (inv_ne_zero hc0_ne)) 1 *
      Matrix.GeneralLinearGroup.trans2 t₀
  refine IsMobiusConjugate.symm ⟨Matrix.ProjGenLinGroup.mk g⁻¹, ?_⟩
  rw [RatMap.quadUnipotentNF_def, RatMap.pgl_mk_smul_mkPair, RatMap.mkPair_eq_mkPair_iff]
  have hn : mobiusNum (g : Matrix (Fin 2) (Fin 2) K) = C c⁻¹ * X + C (c⁻¹ * t₀) := by
    rw [mobiusNum_def]; simp [g, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : mobiusDen (g : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [mobiusDen_def]; simp [g, Matrix.mul_apply, Fin.sum_univ_two]
  have hginv : ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 0 = c ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 1 = -t₀) ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧ (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [g, mul_inv_rev, Matrix.mul_apply, Fin.sum_univ_two]
  have hp_exp : p = C (p.coeff 2 * c ^ 2) + C (q.coeff 0) * X + C (p.coeff 2) * X ^ 2 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.natDegree_left_le)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hp0_eq, hp1]
    simp [add_assoc]
  have hq_exp : q = C (q.coeff 0) + C (p.coeff 2) * X := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.natDegree_right_le)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hq1, hq2]; simp
  have hcompX : homComp 2 (X : K[X]) (C c⁻¹ * X + C (c⁻¹ * t₀)) 1 = C c⁻¹ * X + C (c⁻¹ * t₀) := by
    simpa using homComp_X_pow (m := 2) (k := 1) (by decide) (C c⁻¹ * X + C (c⁻¹ * t₀)) 1
  have hexp1 : C (p.coeff 2 * c) *
      (C c * ((C c⁻¹ * X + C (c⁻¹ * t₀)) ^ 2 + 1) + C (-t₀) * (C c⁻¹ * X + C (c⁻¹ * t₀))) =
      C (p.coeff 2 * c * (c * ((c⁻¹ * t₀) ^ 2 + 1) + (-t₀) * (c⁻¹ * t₀))) +
        C (p.coeff 2 * c * (2 * c * c⁻¹ * (c⁻¹ * t₀) + (-t₀) * c⁻¹)) * X +
        C (p.coeff 2 * c * (c * (c⁻¹) ^ 2)) * X ^ 2 := by
    simp only [← C_1, C_add, C_neg, C_mul, C_pow, C_ofNat]; ring
  have hexp2 : C (p.coeff 2 * c) * (C c⁻¹ * X + C (c⁻¹ * t₀)) =
      C (p.coeff 2 * c * (c⁻¹ * t₀)) + C (p.coeff 2 * c * c⁻¹) * X := by simp only [C_mul]; ring
  refine ⟨Units.mk0 (p.coeff 2 * c) (mul_ne_zero hp2 hc0_ne), ?_, ?_⟩
  · conv_lhs => rw [hp_exp]
    rw [Units.val_mk0, pairMobiusConj_fst, inv_inv, hn, hd, hginv.1.1, hginv.1.2, homComp_add,
      homComp_X_pow (le_rfl : 2 ≤ 2), homComp_one, hcompX, one_pow, mul_one, one_pow, hexp1]
    congr 1
    · congr 1
      · congr 1; dsimp only [t₀]; field_simp [hp2, hc0_ne]; ring
      · congr 1; congr 1; dsimp only [t₀]; field_simp [hp2, hc0_ne]; ring
    · congr 1; congr 1; field_simp [hc0_ne]
  · conv_lhs => rw [hq_exp]
    rw [Units.val_mk0, pairMobiusConj_snd, inv_inv, hn, hd, hginv.2.1, hginv.2.2, C_0, zero_mul,
      zero_add, C_1, one_mul, hcompX, hexp2]
    congr 1
    · congr 1; dsimp only [t₀]; field_simp [hp2, hc0_ne]
    · congr 1; congr 1; field_simp [hc0_ne]

private lemma ratMapTwo_normal_form_dichotomy (f : RatMap 2 K) :
    IsMobiusConjugate f (RatMap.quadUnipotentNF K) ∨
      ∃ (μ₁ μ₂ : K) (h : μ₁ * μ₂ ≠ 1), IsMobiusConjugate f (RatMap.quadTwoFixNF μ₁ μ₂ h) := by
  obtain ⟨z₁, hz₁⟩ := fixedPoints_nonempty_ratMapTwo f
  by_cases hall : ∀ z ∈ f.fixedPoints, z = z₁
  · obtain ⟨g, hg⟩ := P1.exists_gl_smul_eq_infty z₁
    have huniq : (g • f).fixedPoints = {P1.infty} := by
      ext w; rw [RatMap.fixedPoints_gl_smul, Set.mem_smul_set_iff_inv_smul_mem,
        Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, ← hg, inv_smul_smul]; exact hz₁⟩
      calc w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
        _ = g • z₁ := congrArg (g • ·) (hall _ hw)
        _ = P1.infty := hg
    exact Or.inl (IsMobiusConjugate.trans ⟨Matrix.ProjGenLinGroup.mk g, rfl⟩
      (isMobiusConjugate_quadUnipotentNF_of_unique_infty huniq))
  · push Not at hall; obtain ⟨z₂, hz₂, hne⟩ := hall
    obtain ⟨g, hg1, hg2⟩ := P1.exists_gl_smul_pair_zero_infty hne.symm
    obtain ⟨μ₁, μ₂, hμ, hconj, _, _⟩ := isMobiusConjugate_quadTwoFixNF_of_fixedPoints_zero_infty
      (f := g • f) (by rw [RatMap.fixedPoints_gl_smul, ← hg1]; exact Set.smul_mem_smul_set hz₁)
      (by rw [RatMap.fixedPoints_gl_smul, ← hg2]; exact Set.smul_mem_smul_set hz₂)
    exact Or.inr ⟨μ₁, μ₂, hμ, IsMobiusConjugate.trans ⟨Matrix.ProjGenLinGroup.mk g, rfl⟩ hconj⟩

/-- Over any algebraically closed field $K$, `RationalModuli.milnorCoord` is bijective. -/
theorem RationalModuli.bijective_milnorCoord :
    Function.Bijective (RationalModuli.milnorCoord (K := K)) := by
  refine ⟨fun m₁ m₂ heq ↦ ?_, fun ⟨s₁, s₂⟩ ↦ ?_⟩
  · induction m₁ using RatMap.moduli_induction_on with | mk f₁ =>
    induction m₂ using RatMap.moduli_induction_on with | mk f₂ =>
    rcases ratMapTwo_normal_form_dichotomy f₁ with h1 | ⟨μ₁, μ₂, hμ, h1⟩ <;>
    rcases ratMapTwo_normal_form_dichotomy f₂ with h2 | ⟨ν₁, ν₂, hν, h2⟩
    · exact RatMap.toModuli_eq_iff.mpr (h1.trans h2.symm)
    · exact absurd (by rw [← RatMap.toModuli_eq_iff.mpr h2, ← heq, RatMap.toModuli_eq_iff.mpr h1,
        RationalModuli.milnorCoord_quadUnipotentNF]) (milnorCoord_quadTwoFixNF_ne_three_three hν)
    · exact absurd (by rw [← RatMap.toModuli_eq_iff.mpr h1, heq, RatMap.toModuli_eq_iff.mpr h2,
        RationalModuli.milnorCoord_quadUnipotentNF]) (milnorCoord_quadTwoFixNF_ne_three_three hμ)
    · exact RatMap.toModuli_eq_iff.mpr (h1.trans ((isMobiusConjugate_quadTwoFixNF_of_milnorCoord_eq
        hμ hν (by rw [← RatMap.toModuli_eq_iff.mpr h1, heq, RatMap.toModuli_eq_iff.mpr h2])).trans
        h2.symm))
  · by_cases hs : (s₁, s₂) = (3, 3)
    · exact ⟨(RatMap.quadUnipotentNF K).toModuli, by simp [hs]⟩
    · obtain ⟨μ₁, μ₂, hμ, hcoord⟩ := exists_quadTwoFixNF_of_ne_three_three hs
      exact ⟨(RatMap.quadTwoFixNF μ₁ μ₂ hμ).toModuli, hcoord⟩

variable (K) in
/-- Characteristic-free Milnor--Silverman equivalence $\mathcal{M}_2(K) \simeq K \times K$. -/
noncomputable def RationalModuli.milnorEquiv : RationalModuli 2 K ≃ K × K :=
  Equiv.ofBijective RationalModuli.milnorCoord RationalModuli.bijective_milnorCoord

/-- Forward evaluation of `RationalModuli.milnorEquiv` agrees with `RationalModuli.milnorCoord`. -/
@[simp, grind =] lemma RationalModuli.milnorEquiv_apply (m : RationalModuli 2 K) :
    RationalModuli.milnorEquiv K m = m.milnorCoord := rfl

/-- Right-inverse evaluation of `RationalModuli.milnorCoord` on `(milnorEquiv K).symm s`. -/
@[simp, grind =] lemma RationalModuli.milnorCoord_milnorEquiv_symm (s : K × K) :
    ((RationalModuli.milnorEquiv K).symm s).milnorCoord = s :=
  (RationalModuli.milnorEquiv K).apply_symm_apply s
end AlgClosedModuliBijection
end Dynamics
