module

public import PaperLib.NumberTheory.Pell.GeneralizedPell.ContinuedFraction
public import PaperLib.NumberTheory.Pell.GeneralizedPell.OrbitFiniteness

import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic

/-!
# The Lagrange–Matthews–Mollin (LMM) Algorithm for Negative Pell Equations

Develops the Lagrange–Matthews–Mollin (LMM) continued-fraction algorithm for solving generalized
negative Pell equations $X^2 - D Y^2 = -M$ ($D \ge 5$ nonsquare, $M > 0$) and establishes orbit
completeness and `Finset` orbit-counting bridges for positive-$Y$ solutions:

1. **Negative-$X$ Legendre hit lemma**: `PaperLib.NumberTheory.Pell.abs_div_sub_pqa_lt_of_neg_x`
   and `PaperLib.NumberTheory.Pell.pqa_legendre_hit_of_neg_x`, showing that any primitive
   negative-$X$ solution $(x, y)$ with $x < 0$, $y \ge 1$, $x^2 - D y^2 = -M'$, and
   $M' \mid P_0 y - x$ appears as an even-index PQa convergent
   `(pqaG D P₀ M' k, pqaB D P₀ M' k) = (-x, y)` with `pqaQ D P₀ M' (k + 1) = 1`.
2. **Computable PQa period-unit certificates**: `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`,
   `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_def`,
   `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_iff`,
   `PaperLib.NumberTheory.Pell.instDecidableHasPqaPeriodUnit`,
   `PaperLib.NumberTheory.Pell.checkPqaPeriodUnit`,
   `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_of_checkPqaPeriodUnit`, period propagation
   (`PaperLib.NumberTheory.Pell.HasPqaPeriodUnit.add_period`), unit action along PQa orbits
   (`PaperLib.NumberTheory.Pell.HasPqaPeriodUnit.solution₁_smul_eq`), and unconditional existence
   (`PaperLib.NumberTheory.Pell.exists_hasPqaPeriodUnit`) via Lagrange periodicity and
   `ZMod Q₀.natAbs` pigeonhole.
3. **LMM orbit completeness and counting bridges**: conditional and unconditional positive-$Y$ orbit
   completeness (`PaperLib.NumberTheory.Pell.exists_mem_lmm_hits_of_pos_y`,
   `PaperLib.NumberTheory.Pell.exists_mem_lmm_hits_uncond`), `Finset` positive-$Y$
   fundamental-orbit counting bridges
   (`PaperLib.NumberTheory.Pell.card_posY_fundOrbit_eq_of_lmm_reps`,
   `PaperLib.NumberTheory.Pell.card_posY_fundOrbit_eq_of_lmm_minimal_reps`), and concrete domain
   certificates (`PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_seven_one_six`,
   `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_sixty_one_one_sixty`,
   `PaperLib.NumberTheory.Pell.exists_not_hasPqaPeriodUnit`).

## Main declarations

- `PaperLib.NumberTheory.Pell.abs_div_sub_pqa_lt_of_neg_x`,
  `PaperLib.NumberTheory.Pell.pqa_legendre_hit_of_neg_x`
- `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`,
  `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_def`,
  `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_iff`,
  `PaperLib.NumberTheory.Pell.instDecidableHasPqaPeriodUnit`
- `PaperLib.NumberTheory.Pell.checkPqaPeriodUnit`,
  `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_of_checkPqaPeriodUnit`
- `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit.add_period`,
  `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit.solution₁_smul_eq`
- `PaperLib.NumberTheory.Pell.exists_hasPqaPeriodUnit`,
  `PaperLib.NumberTheory.Pell.exists_mem_lmm_hits_of_pos_y`,
  `PaperLib.NumberTheory.Pell.exists_mem_lmm_hits_uncond`
- `PaperLib.NumberTheory.Pell.card_posY_fundOrbit_eq_of_lmm_reps`,
  `PaperLib.NumberTheory.Pell.card_posY_fundOrbit_eq_of_lmm_minimal_reps`
- `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_seven_one_six`,
  `PaperLib.NumberTheory.Pell.hasPqaPeriodUnit_sixty_one_one_sixty`,
  `PaperLib.NumberTheory.Pell.exists_not_hasPqaPeriodUnit`

## References

- M. J. Jacobson and H. C. Williams, *Solving the Pell Equation*, Springer, 2008
  (`doi:10.1007/978-0-387-84923-2`).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008 (`doi:10.1093/oso/9780199219858.001.0001`).
-/

public section

namespace PaperLib.NumberTheory.Pell

open _root_.Pell

section LmmOrbitCompleteness

private lemma irrational_add_sqrt_div_lmm {D P Q : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hQ : Q ≠ 0) : Irrational (((P : ℝ) + Real.sqrt D) / Q) := by
  intro ⟨q, hq⟩
  have hQr : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hsqrt : Real.sqrt D = ((Q : ℚ) * q - P : ℚ) := by
    push_cast
    have hmul : (P : ℝ) + Real.sqrt D = (Q : ℝ) * q := by
      calc (P : ℝ) + Real.sqrt D = (((P : ℝ) + Real.sqrt D) / Q) * Q := by field_simp [hQr]
        _ = (q : ℝ) * Q := by rw [hq]
        _ = (Q : ℝ) * q := mul_comm _ _
    linarith
  exact ((irrational_sqrt_intCast_iff_of_nonneg hD.le).mpr hnsq) ⟨_, hsqrt.symm⟩

private lemma rat_num_den_of_isCoprime_lmm {a b : ℤ} (hb : 0 < b) (hcop : IsCoprime a b) :
    ((a : ℚ) / b).num = a ∧ (((a : ℚ) / b).den : ℤ) = b := by
  set q : ℚ := (a : ℚ) / b
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hqden_pos : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hcrossQ : (q.num : ℚ) / q.den = (a : ℚ) / b := by rw [← Rat.cast_def, Rat.cast_id]
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by
    have hqdenQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have := congrArg (· * (b : ℚ) * (q.den : ℚ)) hcrossQ
    rw [div_mul_cancel₀ _ hbQ, mul_right_comm _ (b : ℚ), div_mul_cancel₀ _ hqdenQ] at this
    exact_mod_cast this
  have hcop_q : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have hden_eq : (q.den : ℤ) = b := le_antisymm
    (Int.le_of_dvd hb (hcop_q.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
    (Int.le_of_dvd hqden_pos (hcop.symm.dvd_of_dvd_mul_left ⟨q.num, by linarith⟩))
  exact ⟨mul_right_cancel₀ hb.ne' (by rw [hcrossZ, hden_eq]), hden_eq⟩

private lemma eq_of_add_sqrt_div_eq {D P₁ Q₁ P₂ Q₂ : ℤ} (hD : 0 ≤ D) (hnsq : ¬ IsSquare D)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : ((P₁ : ℝ) + Real.sqrt D) / Q₁ = ((P₂ : ℝ) + Real.sqrt D) / Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hirr : Irrational (Real.sqrt D) := (irrational_sqrt_intCast_iff_of_nonneg hD).mpr hnsq
  have hQ₁R : (Q₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₁
  have hQ₂R : (Q₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₂
  have hcross : (P₁ : ℝ) * Q₂ - P₂ * Q₁ + ((Q₂ : ℝ) - Q₁) * Real.sqrt D = 0 := by
    have hmul := congrArg (· * (Q₁ : ℝ) * (Q₂ : ℝ)) h
    rw [div_mul_cancel₀ _ hQ₁R, mul_right_comm _ (Q₁ : ℝ),
      div_mul_cancel₀ _ hQ₂R] at hmul
    linarith
  have hQ_eq : Q₁ = Q₂ := by
    by_contra hne
    have hdiff : (Q₂ : ℝ) - (Q₁ : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
    refine hirr ⟨(-(P₁ * Q₂ - P₂ * Q₁) : ℚ) / (Q₂ - Q₁), ?_⟩
    push_cast; field_simp [hdiff]; linarith
  have hP_eq : P₁ = P₂ := by
    rw [hQ_eq] at hcross
    have hZ : (P₁ - P₂) * Q₂ = 0 := by exact_mod_cast (by linarith : ((P₁ : ℝ) - P₂) * Q₂ = 0)
    rcases mul_eq_zero.mp hZ with h0 | h0
    · omega
    · exact absurd h0 hQ₂
  exact ⟨hP_eq, hQ_eq⟩

/-- Negative-$X$ rational approximation bound for LMM reduction:
for $D \ge 5$, $M' > 0$, $x < 0$, $y \ge 1$ solving $x^2 - D y^2 = -M'$ with $M' \mid P_0 y - x$,
the integer $z' = (P_0 y - x) / M'$ satisfies
$|z' / y - (P_0 + \sqrt{D}) / M'| < 1 / (2 y^2)$. -/
theorem abs_div_sub_pqa_lt_of_neg_x {D M' x y P₀ : ℤ} (hD : 5 ≤ D) (hM' : 0 < M')
    (hx : x < 0) (hy : 1 ≤ y) (hsol : x ^ 2 - D * y ^ 2 = -M') (hdvd : M' ∣ P₀ * y - x) :
    let z' : ℤ := (P₀ * y - x) / M'
    |((z' : ℝ) / y) - ((P₀ : ℝ) + Real.sqrt D) / M'| < 1 / (2 * (y : ℝ) ^ 2) := by
  intro z'
  have hMz' : M' * z' = P₀ * y - x := Int.mul_ediv_cancel' hdvd
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ D))
  have hsqrt_gt2 : 2 < Real.sqrt D := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 4 < D)
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hM'R : (0 : ℝ) < M' := by exact_mod_cast hM'
  have huR : (0 : ℝ) < (-x : ℤ) := by exact_mod_cast (by omega : 0 < -x)
  have hsum_gt : 2 * (y : ℝ) < ((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D := by nlinarith
  have hsum_pos : 0 < ((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D := by linarith
  have hprod : (((-x : ℤ) : ℝ) - (y : ℝ) * Real.sqrt D) *
      (((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D) = -M' := by
    have hsolR : (x : ℝ) ^ 2 - D * (y : ℝ) ^ 2 = -(M' : ℝ) := by exact_mod_cast hsol
    push_cast; nlinarith [hsq, hsolR]
  have hMz'R : (M' : ℝ) * z' = P₀ * (y : ℝ) - x := by exact_mod_cast hMz'
  have hdiff_eq : ((z' : ℝ) / y) - ((P₀ : ℝ) + Real.sqrt D) / M' =
      -1 / ((y : ℝ) * (((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D)) := by
    field_simp [hyR.ne', hM'R.ne', hsum_pos.ne']
    have h1 : ((z' : ℝ) * M' - (y : ℝ) * (P₀ + Real.sqrt D)) *
        (((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D) =
        (((-x : ℤ) : ℝ) - (y : ℝ) * Real.sqrt D) *
          (((-x : ℤ) : ℝ) + (y : ℝ) * Real.sqrt D) := by
      push_cast; linear_combination hMz'R * ((-x : ℝ) + y * Real.sqrt D)
    rw [h1, hprod]
  rw [hdiff_eq, neg_div, abs_neg, abs_of_pos (div_pos one_pos (mul_pos hyR hsum_pos))]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- **Negative-$X$ Legendre hit lemma for integer PQa**:
under $D \ge 5$ nonsquare, $M' > 0$, $x < 0$, $y \ge 1$, $x^2 - D y^2 = -M'$,
$\mathrm{IsCoprime}\, x\, y$, and $M' \mid P_0 y - x$, the rational $z' / y$ (where
$z' = (P_0 y - x) / M'$) occurs as an even-index PQa convergent of $(P_0 + \sqrt{D}) / M'$,
yielding $k \in \mathbb{N}$ with `Even k`, `(pqaG D P₀ M' k, pqaB D P₀ M' k) = (-x, y)`,
and `pqaQ D P₀ M' (k + 1) = 1`. -/
theorem pqa_legendre_hit_of_neg_x {D M' x y P₀ : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D)
    (hM' : 0 < M') (hx : x < 0) (hy : 1 ≤ y) (hsol : x ^ 2 - D * y ^ 2 = -M')
    (hcop : IsCoprime x y) (hdvd : M' ∣ P₀ * y - x) :
    ∃ k : ℕ, Even k ∧ pqaG D P₀ M' k = -x ∧ pqaB D P₀ M' k = y ∧
      pqaQ D P₀ M' (k + 1) = 1 := by
  set z' : ℤ := (P₀ * y - x) / M'
  have hMz' : M' * z' = P₀ * y - x := Int.mul_ediv_cancel' hdvd
  obtain ⟨a, b, hab⟩ := hcop
  have hcop_zy : IsCoprime z' y := ⟨-a * M', a * P₀ + b, by linear_combination hab - a * hMz'⟩
  have hcop_My : IsCoprime M' y := ⟨-a * z', a * P₀ + b, by linear_combination hab - a * hMz'⟩
  have hcop_My2 : IsCoprime M' (y ^ 2) := hcop_My.pow_right
  have hdvd_D : M' ∣ D - P₀ ^ 2 := by
    refine hcop_My2.dvd_of_dvd_mul_right ⟨1 - 2 * P₀ * y * z' + M' * z' ^ 2, ?_⟩
    linear_combination (x + P₀ * y - M' * z') * hMz' - hsol
  have hD_pos : 0 < D := by omega
  set ξ : ℝ := ((P₀ : ℝ) + Real.sqrt D) / M'
  have hξ : Irrational ξ := irrational_add_sqrt_div_lmm (P := P₀) hD_pos hnsq hM'.ne'
  set q : ℚ := (z' : ℚ) / y
  obtain ⟨hq_num, hq_den⟩ := rat_num_den_of_isCoprime_lmm hy hcop_zy
  have happrox : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have hq_real : (q : ℝ) = (z' : ℝ) / y := by push_cast [q]; rfl
    have hq_denR : (q.den : ℝ) = y := by rw [← Int.cast_natCast q.den, hq_den]
    rw [abs_sub_comm, hq_real, hq_denR]; exact abs_div_sub_pqa_lt_of_neg_x hD hM' hx hy hsol hdvd
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat happrox
  have hconv : ξ.convergent k = q := by
    exact_mod_cast (Real.convs_eq_convergent ξ k).symm.trans hk
  have hnum_k : PaperLib.Dynamics.convNum ξ k = z' := by
    rw [PaperLib.Dynamics.convNum_eq_num_convergent hξ k, hconv, hq_num]
  have hden_k : (Dynamics.convDen ξ k : ℤ) = y := by
    rw [← Dynamics.den_convergent_eq_convDen hξ k, hconv, hq_den]
  have hGk : pqaG D P₀ M' k = -x := by
    rw [pqaG_eq_convNum_sub hD_pos hnsq hM'.ne' hdvd_D k, hnum_k, hden_k]
    linear_combination hMz'
  have hBk : pqaB D P₀ M' k = y := by
    rw [pqaB_eq_convDen hD_pos hnsq hM'.ne' hdvd_D k, hden_k]
  have hlin_pos : 0 < (Dynamics.convDen ξ k : ℝ) * ξ - (PaperLib.Dynamics.convNum ξ k : ℝ) := by
    have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
    have hM'R : (0 : ℝ) < M' := by exact_mod_cast hM'
    have hyR : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
    have hysqrt_nn : 0 ≤ (y : ℝ) * Real.sqrt D := mul_nonneg hyR (Real.sqrt_nonneg D)
    have hysqrt_gt : (-x : ℝ) < (y : ℝ) * Real.sqrt D := by
      have hsolR : (x : ℝ) ^ 2 - D * (y : ℝ) ^ 2 = -(M' : ℝ) := by exact_mod_cast hsol
      have hx_nn : 0 < (-x : ℝ) := by exact_mod_cast (by omega : 0 < -x)
      nlinarith [hsq, hM'R, hysqrt_nn]
    have hMz'R : (M' : ℝ) * z' = P₀ * (y : ℝ) - x := by exact_mod_cast hMz'
    have hdenR : (Dynamics.convDen ξ k : ℝ) = y := by exact_mod_cast hden_k
    have hnumR : (PaperLib.Dynamics.convNum ξ k : ℝ) = z' := by exact_mod_cast hnum_k
    have hnum_den_eq : (Dynamics.convDen ξ k : ℝ) * ξ - (PaperLib.Dynamics.convNum ξ k : ℝ) =
        ((y : ℝ) * Real.sqrt D + x) / M' := by
      rw [hnumR, hdenR]; dsimp only [ξ]; field_simp [hM'R.ne']; linear_combination -hMz'R
    rw [hnum_den_eq]; exact div_pos (by linarith) hM'R
  have hpow_pos : (0 : ℝ) < (-1 : ℝ) ^ k :=
    pos_of_mul_pos_left
      ((PaperLib.Dynamics.cfApproxDist_eq_neg_one_pow_mul hξ k) ▸
        PaperLib.Dynamics.cfApproxDist_pos hξ k)
      hlin_pos.le
  have hk_even : Even k := by
    rcases Nat.even_or_odd k with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hpow_pos; linarith
  have hnorm := (pqa_norm_invariant hnsq hM'.ne' hdvd_D k).1
  rw [hGk, hBk, show (-x) ^ 2 - D * y ^ 2 = x ^ 2 - D * y ^ 2 by ring, hsol,
    show (-1 : ℤ) ^ (k + 1) = -1 by rw [pow_succ, hk_even.neg_one_pow]; ring] at hnorm
  exact ⟨k, hk_even, hGk, hBk, mul_left_cancel₀ (neg_ne_zero.mpr hM'.ne') (by linarith)⟩

/-- Computable period-unit certificate predicate for `pqaSeq D P₀ Q₀`:
$m > 0$ is even, $(P_{s_0 + m}, Q_{s_0 + m}) = (P_{s_0}, Q_{s_0})$, $(x, y)$ solves
$x^2 - D y^2 = 1$ with $x > 1, y > 0$, and the two consecutive $(G, B)$ state columns at $s_0 + m$
equal $(x + y \sqrt{D})$ acting on the two consecutive $(G, B)$ state columns at $s_0$. -/
@[expose] def HasPqaPeriodUnit (D P₀ Q₀ : ℤ) (s₀ m : ℕ) (x y : ℤ) : Prop :=
  let st := pqaSeq D P₀ Q₀ s₀; let stm := pqaSeq D P₀ Q₀ (s₀ + m)
  0 < m ∧ Even m ∧ stm.P = st.P ∧ stm.Q = st.Q ∧ x ^ 2 - D * y ^ 2 = 1 ∧ 1 < x ∧ 0 < y ∧
    stm.Gprev = x * st.Gprev + D * y * st.Bprev ∧ stm.Bprev = x * st.Bprev + y * st.Gprev ∧
    stm.G = x * st.G + D * y * st.B ∧ stm.B = x * st.B + y * st.G

/-- Definitional formula unfolding `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`. -/
lemma hasPqaPeriodUnit_def (D P₀ Q₀ : ℤ) (s₀ m : ℕ) (x y : ℤ) :
    HasPqaPeriodUnit D P₀ Q₀ s₀ m x y =
      (let st := pqaSeq D P₀ Q₀ s₀; let stm := pqaSeq D P₀ Q₀ (s₀ + m)
       0 < m ∧ Even m ∧ stm.P = st.P ∧ stm.Q = st.Q ∧ x ^ 2 - D * y ^ 2 = 1 ∧ 1 < x ∧ 0 < y ∧
         stm.Gprev = x * st.Gprev + D * y * st.Bprev ∧ stm.Bprev = x * st.Bprev + y * st.Gprev ∧
         stm.G = x * st.G + D * y * st.B ∧ stm.B = x * st.B + y * st.G) := rfl

/-- Characterizing equivalence for `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`. -/
@[grind =]
lemma hasPqaPeriodUnit_iff {D P₀ Q₀ : ℤ} {s₀ m : ℕ} {x y : ℤ} :
    HasPqaPeriodUnit D P₀ Q₀ s₀ m x y ↔
      let st := pqaSeq D P₀ Q₀ s₀; let stm := pqaSeq D P₀ Q₀ (s₀ + m)
      0 < m ∧ Even m ∧ stm.P = st.P ∧ stm.Q = st.Q ∧ x ^ 2 - D * y ^ 2 = 1 ∧ 1 < x ∧ 0 < y ∧
        stm.Gprev = x * st.Gprev + D * y * st.Bprev ∧ stm.Bprev = x * st.Bprev + y * st.Gprev ∧
        stm.G = x * st.G + D * y * st.B ∧ stm.B = x * st.B + y * st.G := Iff.rfl

/-- Decidability of `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit` via parity reduction
`Even m ↔ m % 2 = 0`. -/
instance instDecidableHasPqaPeriodUnit (D P₀ Q₀ : ℤ) (s₀ m : ℕ) (x y : ℤ) :
    Decidable (HasPqaPeriodUnit D P₀ Q₀ s₀ m x y) :=
  let st := pqaSeq D P₀ Q₀ s₀; let stm := pqaSeq D P₀ Q₀ (s₀ + m)
  decidable_of_iff
    (0 < m ∧ m % 2 = 0 ∧ stm.P = st.P ∧ stm.Q = st.Q ∧ x ^ 2 - D * y ^ 2 = 1 ∧ 1 < x ∧ 0 < y ∧
      stm.Gprev = x * st.Gprev + D * y * st.Bprev ∧ stm.Bprev = x * st.Bprev + y * st.Gprev ∧
      stm.G = x * st.G + D * y * st.B ∧ stm.B = x * st.B + y * st.G)
    (by simp only [HasPqaPeriodUnit, Nat.even_iff]; exact Iff.rfl)

/-- Computable boolean period-unit verifier for `pqaSeqWith D a₀ P₀ Q₀`. -/
@[expose] def checkPqaPeriodUnit (D a₀ P₀ Q₀ : ℤ) (s₀ m : ℕ) (x y : ℤ) : Bool :=
  let st := pqaSeqWith D a₀ P₀ Q₀ s₀; let stm := pqaSeqWith D a₀ P₀ Q₀ (s₀ + m)
  decide (a₀ ^ 2 < D) && decide (D < (a₀ + 1) ^ 2) && decide (0 < m) && decide (m % 2 = 0) &&
    decide (stm.P = st.P) && decide (stm.Q = st.Q) && decide (x ^ 2 - D * y ^ 2 = 1) &&
    decide (1 < x) && decide (0 < y) && decide (stm.Gprev = x * st.Gprev + D * y * st.Bprev) &&
    decide (stm.Bprev = x * st.Bprev + y * st.Gprev) &&
    decide (stm.G = x * st.G + D * y * st.B) && decide (stm.B = x * st.B + y * st.G)

/-- Soundness of `PaperLib.NumberTheory.Pell.checkPqaPeriodUnit`. -/
theorem hasPqaPeriodUnit_of_checkPqaPeriodUnit {D a₀ P₀ Q₀ : ℤ} {s₀ m : ℕ} {x y : ℤ}
    (hc : checkPqaPeriodUnit D a₀ P₀ Q₀ s₀ m x y = true) :
    HasPqaPeriodUnit D P₀ Q₀ s₀ m x y := by
  simp only [checkPqaPeriodUnit, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hm⟩, hmod⟩, hP⟩, hQ⟩, hpel⟩, hx⟩, hy⟩, hGp⟩, hBp⟩,
    hG⟩, hB⟩
  have ha0 : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2 := ⟨ha1, ha2⟩
  rw [pqaSeqWith_eq_pqaSeq ha0, pqaSeqWith_eq_pqaSeq ha0] at hP hQ hGp hBp hG hB
  exact ⟨hm, Nat.even_iff.mpr hmod, hP, hQ, hpel, hx, hy, hGp, hBp, hG, hB⟩

/-- Propagation of a `HasPqaPeriodUnit` certificate by arbitrary steps $t \in \mathbb{N}$:
$(P_{s_0 + t + m}, Q_{s_0 + t + m}) = (P_{s_0 + t}, Q_{s_0 + t})$ and multiplication by
$x + y\sqrt{D}$ carries the $(G, B)$ columns at $s_0 + t$ to those at $s_0 + t + m$. -/
theorem HasPqaPeriodUnit.add_period {D P₀ Q₀ : ℤ} {s₀ m : ℕ} {x y : ℤ}
    (h : HasPqaPeriodUnit D P₀ Q₀ s₀ m x y) :
    ∀ t : ℕ,
      let st := pqaSeq D P₀ Q₀ (s₀ + t); let stm := pqaSeq D P₀ Q₀ (s₀ + t + m)
      stm.P = st.P ∧ stm.Q = st.Q ∧
      stm.Gprev = x * st.Gprev + D * y * st.Bprev ∧ stm.Bprev = x * st.Bprev + y * st.Gprev ∧
      stm.G = x * st.G + D * y * st.B ∧ stm.B = x * st.B + y * st.G
  | 0 => by
    rcases h with ⟨_, _, hP, hQ, _, _, _, hGp, hBp, hG, hB⟩
    exact ⟨hP, hQ, hGp, hBp, hG, hB⟩
  | t + 1 => by
    obtain ⟨ihP, ihQ, ihGp, ihBp, ihG, ihB⟩ := h.add_period t
    set st := pqaSeq D P₀ Q₀ (s₀ + t); set stm := pqaSeq D P₀ Q₀ (s₀ + t + m)
    have hdig : pqaDigitInt (Nat.sqrt D.toNat) stm.P stm.Q =
        pqaDigitInt (Nat.sqrt D.toNat) st.P st.Q := by rw [ihP, ihQ]
    rw [show s₀ + (t + 1) + m = (s₀ + t + m) + 1 by omega,
      show s₀ + (t + 1) = (s₀ + t) + 1 by omega]
    dsimp only; rw [pqaSeq_succ, pqaSeq_succ]
    refine ⟨?_, ?_, ihG, ihB, ?_, ?_⟩
    · simp only [pqaStep_P]
      rw [show pqaSeq D P₀ Q₀ (s₀ + t + m) = stm from rfl,
        show pqaSeq D P₀ Q₀ (s₀ + t) = st from rfl, hdig, ihP, ihQ]
    · simp only [pqaStep_Q]
      rw [show pqaSeq D P₀ Q₀ (s₀ + t + m) = stm from rfl,
        show pqaSeq D P₀ Q₀ (s₀ + t) = st from rfl, hdig, ihP, ihQ]
    · simp only [pqaStep_G, pqaStep_B]
      rw [show pqaSeq D P₀ Q₀ (s₀ + t + m) = stm from rfl,
        show pqaSeq D P₀ Q₀ (s₀ + t) = st from rfl, hdig, ihG, ihGp]; ring
    · simp only [pqaStep_B, pqaStep_G]
      rw [show pqaSeq D P₀ Q₀ (s₀ + t + m) = stm from rfl,
        show pqaSeq D P₀ Q₀ (s₀ + t) = st from rfl, hdig, ihB, ihBp]; ring

/-- Backward period step on `PaperLib.NumberTheory.Pell.GenSolution D N`: given
`HasPqaPeriodUnit D P₀ Q₀ s₀ m x y` and $k \ge s_0 + m$, multiplying
`GenSolution.mk (-pqaG D P₀ Q₀ k) (pqaB D P₀ Q₀ k)` by `Solution₁.mk x y` yields
`GenSolution.mk (-pqaG D P₀ Q₀ (k - m)) (pqaB D P₀ Q₀ (k - m))` with matching `pqaQ (· + 1)`. -/
theorem HasPqaPeriodUnit.solution₁_smul_eq {D P₀ Q₀ : ℤ} {s₀ m : ℕ} {x y : ℤ}
    (h : HasPqaPeriodUnit D P₀ Q₀ s₀ m x y) {N : ℤ} {k : ℕ} (hk : s₀ + m ≤ k)
    (hsol : (-pqaG D P₀ Q₀ k) ^ 2 - D * pqaB D P₀ Q₀ k ^ 2 = N) :
    pqaQ D P₀ Q₀ (k - m + 1) = pqaQ D P₀ Q₀ (k + 1) ∧
    ∃ hsol' : (-pqaG D P₀ Q₀ (k - m)) ^ 2 - D * pqaB D P₀ Q₀ (k - m) ^ 2 = N,
      Solution₁.mk x y h.2.2.2.2.1 • GenSolution.mk (-pqaG D P₀ Q₀ k) (pqaB D P₀ Q₀ k) hsol =
        GenSolution.mk (-pqaG D P₀ Q₀ (k - m)) (pqaB D P₀ Q₀ (k - m)) hsol' := by
  set j : ℕ := k - m
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show s₀ ≤ j by omega)
  have hper := h.add_period (t + 1)
  rw [show s₀ + (t + 1) + m = k + 1 by omega, show s₀ + (t + 1) = j + 1 by omega] at hper
  obtain ⟨-, hQk, -, -, hGk, hBk⟩ := hper
  change pqaG D P₀ Q₀ k = x * pqaG D P₀ Q₀ j + D * y * pqaB D P₀ Q₀ j at hGk
  change pqaB D P₀ Q₀ k = x * pqaB D P₀ Q₀ j + y * pqaG D P₀ Q₀ j at hBk
  have hQ_eq : pqaQ D P₀ Q₀ (j + 1) = pqaQ D P₀ Q₀ (k + 1) := by rw [pqaQ_def, pqaQ_def, hQk]
  have hpel : x ^ 2 - D * y ^ 2 = 1 := h.2.2.2.2.1
  have hsol' : (-pqaG D P₀ Q₀ j) ^ 2 - D * pqaB D P₀ Q₀ j ^ 2 = N := by
    have hid : (-pqaG D P₀ Q₀ k) ^ 2 - D * pqaB D P₀ Q₀ k ^ 2 =
        (x ^ 2 - D * y ^ 2) * ((-pqaG D P₀ Q₀ j) ^ 2 - D * pqaB D P₀ Q₀ j ^ 2) := by
      rw [hGk, hBk]; ring
    rwa [hid, hpel, one_mul] at hsol
  refine ⟨hQ_eq, hsol', GenSolution.ext_coords ?_ ?_⟩
  · simp only [GenSolution.x_smul, Solution₁.x_mk, Solution₁.y_mk,
      GenSolution.x_mk, GenSolution.y_mk]
    rw [hGk, hBk]; linear_combination -pqaG D P₀ Q₀ j * hpel
  · simp only [GenSolution.y_smul, Solution₁.x_mk, Solution₁.y_mk,
      GenSolution.x_mk, GenSolution.y_mk]
    rw [hGk, hBk]; linear_combination pqaB D P₀ Q₀ j * hpel

private lemma cfApproxDist_lt_of_lt {ξ : ℝ} (hξ : Irrational ξ) {a b : ℕ} (hab : a < b) :
    PaperLib.Dynamics.cfApproxDist ξ b < PaperLib.Dynamics.cfApproxDist ξ a :=
  strictAnti_nat_of_succ_lt (PaperLib.Dynamics.cfApproxDist_succ_lt hξ) hab

private lemma matrix_unit_algebra {D g₀ b₀ gp₀ bp₀ g₁ b₁ gp₁ bp₁ det : ℤ} (hD : 0 < D)
    (hdet_ne : det ≠ 0) (hdet₀ : g₀ * bp₀ - gp₀ * b₀ = det)
    (hdet₁ : g₁ * bp₁ - gp₁ * b₁ = det)
    (hd00 : det ∣ g₁ * bp₀ - gp₁ * b₀) (hd01 : det ∣ gp₁ * g₀ - g₁ * gp₀)
    (hd10 : det ∣ b₁ * bp₀ - bp₁ * b₀) (hd11 : det ∣ bp₁ * g₀ - b₁ * gp₀)
    (hq1 : g₁ ^ 2 - D * b₁ ^ 2 = g₀ ^ 2 - D * b₀ ^ 2)
    (hq2 : g₁ * gp₁ - D * b₁ * bp₁ = g₀ * gp₀ - D * b₀ * bp₀)
    (hq3 : gp₁ ^ 2 - D * bp₁ ^ 2 = gp₀ ^ 2 - D * bp₀ ^ 2) :
    let a := (g₁ * bp₀ - gp₁ * b₀) / det
    let c := (b₁ * bp₀ - bp₁ * b₀) / det
    a ^ 2 - D * c ^ 2 = 1 ∧
      gp₁ = a * gp₀ + D * c * bp₀ ∧ bp₁ = a * bp₀ + c * gp₀ ∧
      g₁ = a * g₀ + D * c * b₀ ∧ b₁ = a * b₀ + c * g₀ := by
  intro a c
  set b := (gp₁ * g₀ - g₁ * gp₀) / det
  set d := (bp₁ * g₀ - b₁ * gp₀) / det
  have ha_eq : det * a = g₁ * bp₀ - gp₁ * b₀ := Int.mul_ediv_cancel' hd00
  have hb_eq : det * b = gp₁ * g₀ - g₁ * gp₀ := Int.mul_ediv_cancel' hd01
  have hc_eq : det * c = b₁ * bp₀ - bp₁ * b₀ := Int.mul_ediv_cancel' hd10
  have hd_eq : det * d = bp₁ * g₀ - b₁ * gp₀ := Int.mul_ediv_cancel' hd11
  have hG : a * g₀ + b * b₀ = g₁ := mul_left_cancel₀ hdet_ne (by
    linear_combination g₀ * ha_eq + b₀ * hb_eq + g₁ * hdet₀)
  have hGp : a * gp₀ + b * bp₀ = gp₁ := mul_left_cancel₀ hdet_ne (by
    linear_combination gp₀ * ha_eq + bp₀ * hb_eq + gp₁ * hdet₀)
  have hB : c * g₀ + d * b₀ = b₁ := mul_left_cancel₀ hdet_ne (by
    linear_combination g₀ * hc_eq + b₀ * hd_eq + b₁ * hdet₀)
  have hBp : c * gp₀ + d * bp₀ = bp₁ := mul_left_cancel₀ hdet_ne (by
    linear_combination gp₀ * hc_eq + bp₀ * hd_eq + bp₁ * hdet₀)
  have hdet_num : (g₁ * bp₀ - gp₁ * b₀) * (bp₁ * g₀ - b₁ * gp₀) -
      (gp₁ * g₀ - g₁ * gp₀) * (b₁ * bp₀ - bp₁ * b₀) = det ^ 2 := by
    linear_combination (g₁ * bp₁ - gp₁ * b₁) * hdet₀ + det * hdet₁
  have hdet_u : a * d - b * c = 1 := mul_left_cancel₀ (pow_ne_zero 2 hdet_ne) (by
    linear_combination (det * d) * ha_eq + (g₁ * bp₀ - gp₁ * b₀) * hd_eq -
      (det * c) * hb_eq - (gp₁ * g₀ - g₁ * gp₀) * hc_eq + hdet_num)
  have h1' : (a * g₀ + b * b₀) ^ 2 - D * (c * g₀ + d * b₀) ^ 2 = g₀ ^ 2 - D * b₀ ^ 2 := by
    rw [hG, hB]; exact hq1
  have h2' : (a * g₀ + b * b₀) * (a * gp₀ + b * bp₀) -
      D * (c * g₀ + d * b₀) * (c * gp₀ + d * bp₀) = g₀ * gp₀ - D * b₀ * bp₀ := by
    rw [hG, hGp, hB, hBp]; exact hq2
  have h3' : (a * gp₀ + b * bp₀) ^ 2 - D * (c * gp₀ + d * bp₀) ^ 2 = gp₀ ^ 2 - D * bp₀ ^ 2 := by
    rw [hGp, hBp]; exact hq3
  have hE1 : det ^ 2 * (a ^ 2 - D * c ^ 2 - 1) = 0 := by
    linear_combination bp₀ ^ 2 * h1' - 2 * b₀ * bp₀ * h2' + b₀ ^ 2 * h3' -
      (a ^ 2 - D * c ^ 2 - 1) * (g₀ * bp₀ - gp₀ * b₀ + det) * hdet₀
  have hE2 : det ^ 2 * (a * b - D * c * d) = 0 := by
    linear_combination (-gp₀ * bp₀) * h1' + (g₀ * bp₀ + gp₀ * b₀) * h2' + (-g₀ * b₀) * h3' -
      (a * b - D * c * d) * (g₀ * bp₀ - gp₀ * b₀ + det) * hdet₀
  have hpel : a ^ 2 - D * c ^ 2 = 1 :=
    eq_of_sub_eq_zero ((mul_eq_zero.mp hE1).resolve_left (pow_ne_zero 2 hdet_ne))
  have horth : a * b - D * c * d = 0 := (mul_eq_zero.mp hE2).resolve_left (pow_ne_zero 2 hdet_ne)
  have hd_eq_a : d = a := by linear_combination -d * hpel + a * hdet_u + c * horth
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hc2 : 0 ≤ D * c ^ 2 := mul_nonneg hD.le (sq_nonneg c)
    rw [ha0, zero_pow two_ne_zero, zero_sub] at hpel
    linarith
  have hb_eq_Dc : b = D * c :=
    mul_left_cancel₀ ha_ne (by linear_combination horth + D * c * hd_eq_a)
  exact ⟨hpel, by rw [← hGp, hb_eq_Dc], by rw [← hBp, hd_eq_a]; ring,
    by rw [← hG, hb_eq_Dc], by rw [← hB, hd_eq_a]; ring⟩

private lemma unit_pos_of_approx_shrink {D a c : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hpel : a ^ 2 - D * c ^ 2 = 1) {di dj : ℝ} (hdi : 0 < di) (hdj : 0 < dj) (hlt : dj < di)
    (hmul : ((a : ℝ) - c * Real.sqrt D) * di = dj) : 1 < a ∧ 0 < c := by
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  have hsub_pos : 0 < (a : ℝ) - c * Real.sqrt D := by nlinarith
  have hsub_lt1 : (a : ℝ) - c * Real.sqrt D < 1 := by nlinarith
  have hprod1 : ((a : ℝ) - c * Real.sqrt D) * ((a : ℝ) + c * Real.sqrt D) = 1 := by
    have hpelR : (a : ℝ) ^ 2 - D * (c : ℝ) ^ 2 = 1 := by exact_mod_cast hpel
    nlinarith [hsq]
  have hadd_gt1 : 1 < (a : ℝ) + c * Real.sqrt D := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hc_pos : 0 < c := by
    have hcR : (0 : ℝ) < c := by nlinarith [mul_pos (by linarith : (0 : ℝ) < 2) hsqrt_pos]
    exact_mod_cast hcR
  have ha_ge1 : 1 ≤ a := by exact_mod_cast (by linarith : (0 : ℝ) < a)
  have ha_gt1 : 1 < a := by
    by_contra hle; have ha1 : a = 1 := by omega
    have hDc2 : D * c ^ 2 = 0 := by linarith [show a ^ 2 = 1 by rw [ha1]; ring]
    rcases mul_eq_zero.mp hDc2 with h0 | h0
    · exact hnsq ⟨1, by rw [show D = 1 by omega]; ring⟩
    · exact hc_pos.ne' (sq_eq_zero_iff.mp h0)
  exact ⟨ha_gt1, hc_pos⟩

private lemma pqa_matrix_unit_of_state_eq {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hQ₀ : Q₀ ≠ 0) (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) {i m : ℕ} (hi : 2 ≤ i) (hm : 0 < m)
    (hme : Even m) (hP : (pqaSeq D P₀ Q₀ (i + m)).P = (pqaSeq D P₀ Q₀ i).P)
    (hQ : (pqaSeq D P₀ Q₀ (i + m)).Q = (pqaSeq D P₀ Q₀ i).Q)
    (hdG : Q₀ ∣ (pqaSeq D P₀ Q₀ (i + m)).G - (pqaSeq D P₀ Q₀ i).G)
    (hdB : Q₀ ∣ (pqaSeq D P₀ Q₀ (i + m)).B - (pqaSeq D P₀ Q₀ i).B)
    (hdGp : Q₀ ∣ (pqaSeq D P₀ Q₀ (i + m)).Gprev - (pqaSeq D P₀ Q₀ i).Gprev)
    (hdBp : Q₀ ∣ (pqaSeq D P₀ Q₀ (i + m)).Bprev - (pqaSeq D P₀ Q₀ i).Bprev) :
    HasPqaPeriodUnit D P₀ Q₀ i m
      (((pqaSeq D P₀ Q₀ (i + m)).G * (pqaSeq D P₀ Q₀ i).Bprev -
        (pqaSeq D P₀ Q₀ (i + m)).Gprev * (pqaSeq D P₀ Q₀ i).B) / ((-1 : ℤ) ^ i * Q₀))
      (((pqaSeq D P₀ Q₀ (i + m)).B * (pqaSeq D P₀ Q₀ i).Bprev -
        (pqaSeq D P₀ Q₀ (i + m)).Bprev * (pqaSeq D P₀ Q₀ i).B) / ((-1 : ℤ) ^ i * Q₀)) := by
  set j : ℕ := i + m; set st := pqaSeq D P₀ Q₀ i; set stm := pqaSeq D P₀ Q₀ j
  set det : ℤ := (-1 : ℤ) ^ i * Q₀
  have hdet_ne : det ≠ 0 := mul_ne_zero (pow_ne_zero i (by omega)) hQ₀
  have hsign_sq : ((-1 : ℤ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow]
  have hdvd_det : ∀ z : ℤ, Q₀ ∣ z → det ∣ z := fun z ⟨k, hk⟩ ↦ ⟨(-1 : ℤ) ^ i * k, by
    calc z = 1 * (Q₀ * k) := by rw [hk, one_mul]
      _ = ((-1 : ℤ) ^ i) ^ 2 * (Q₀ * k) := by rw [hsign_sq]
      _ = det * ((-1 : ℤ) ^ i * k) := by dsimp only [det]; ring⟩
  have hdet_i : st.G * st.Bprev - st.Gprev * st.B = det := pqa_det_invariant D P₀ Q₀ i
  have hdet_j : stm.G * stm.Bprev - stm.Gprev * stm.B = det := by
    have h := pqa_det_invariant D P₀ Q₀ j
    rwa [show j = i + m from rfl, pow_add, hme.neg_one_pow, mul_one] at h
  have hd00 : det ∣ stm.G * st.Bprev - stm.Gprev * st.B := by
    have hdsub : Q₀ ∣ (stm.G * st.Bprev - stm.Gprev * st.B) - det := by
      have hid : (stm.G * st.Bprev - stm.Gprev * st.B) - det =
          (stm.G - st.G) * st.Bprev - (stm.Gprev - st.Gprev) * st.B := by linear_combination hdet_i
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hdG _) (dvd_mul_of_dvd_left hdGp _)
    simpa [sub_add_cancel] using dvd_add (hdvd_det _ hdsub) ⟨1, (mul_one det).symm⟩
  have hd01 : det ∣ stm.Gprev * st.G - stm.G * st.Gprev := hdvd_det _ (by
    rw [show stm.Gprev * st.G - stm.G * st.Gprev =
      (stm.Gprev - st.Gprev) * st.G - (stm.G - st.G) * st.Gprev by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hdGp _) (dvd_mul_of_dvd_left hdG _))
  have hd10 : det ∣ stm.B * st.Bprev - stm.Bprev * st.B := hdvd_det _ (by
    rw [show stm.B * st.Bprev - stm.Bprev * st.B =
      (stm.B - st.B) * st.Bprev - (stm.Bprev - st.Bprev) * st.B by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hdB _) (dvd_mul_of_dvd_left hdBp _))
  have hd11 : det ∣ stm.Bprev * st.G - stm.B * st.Gprev := by
    have hdsub : Q₀ ∣ (stm.Bprev * st.G - stm.B * st.Gprev) - det := by
      have hid : (stm.Bprev * st.G - stm.B * st.Gprev) - det =
          (stm.Bprev - st.Bprev) * st.G - (stm.B - st.B) * st.Gprev := by linear_combination hdet_i
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hdBp _) (dvd_mul_of_dvd_left hdB _)
    simpa [sub_add_cancel] using dvd_add (hdvd_det _ hdsub) ⟨1, (mul_one det).symm⟩
  set i1 := i - 1; set i2 := i - 2; set j1 := j - 1; set j2 := j - 2
  have hi1_succ : i1 + 1 = i := by omega
  have hi2_succ : i2 + 1 = i1 := by omega
  have hj1_succ : j1 + 1 = j := by omega
  have hj2_succ : j2 + 1 = j1 := by omega
  have hj1_eq : j1 = i1 + m := by omega
  have hpow_j1 : (-1 : ℤ) ^ j1 = (-1 : ℤ) ^ i1 := by
    rw [hj1_eq, pow_add, hme.neg_one_pow, mul_one]
  have hpow_j : (-1 : ℤ) ^ j = (-1 : ℤ) ^ i := by
    rw [show j = i + m from rfl, pow_add, hme.neg_one_pow, mul_one]
  obtain ⟨hni1, hni2⟩ := pqa_norm_invariant_state hnsq hQ₀ hdvd₀ i1
  obtain ⟨hnj1, hnj2⟩ := pqa_norm_invariant_state hnsq hQ₀ hdvd₀ j1
  obtain ⟨hni_p, -⟩ := pqa_norm_invariant_state hnsq hQ₀ hdvd₀ i2
  obtain ⟨hnj_p, -⟩ := pqa_norm_invariant_state hnsq hQ₀ hdvd₀ j2
  rw [hi1_succ] at hni1 hni2; rw [hj1_succ] at hnj1 hnj2
  rw [hi2_succ] at hni_p; rw [hj2_succ] at hnj_p
  have hGp_i : st.Gprev = (pqaSeq D P₀ Q₀ i1).G := by
    dsimp only [st]; rw [← hi1_succ, pqaSeq_succ, pqaStep_Gprev]
  have hBp_i : st.Bprev = (pqaSeq D P₀ Q₀ i1).B := by
    dsimp only [st]; rw [← hi1_succ, pqaSeq_succ, pqaStep_Bprev]
  have hGp_j : stm.Gprev = (pqaSeq D P₀ Q₀ j1).G := by
    dsimp only [stm]; rw [← hj1_succ, pqaSeq_succ, pqaStep_Gprev]
  have hBp_j : stm.Bprev = (pqaSeq D P₀ Q₀ j1).B := by
    dsimp only [stm]; rw [← hj1_succ, pqaSeq_succ, pqaStep_Bprev]
  have hQ_prev_eq : (pqaSeq D P₀ Q₀ j1).Q = (pqaSeq D P₀ Q₀ i1).Q := by
    have hmi := pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ i1
    have hmj := pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ j1
    rw [pqaQ_def, pqaQ_def, pqaP_def, hi1_succ] at hmi
    rw [pqaQ_def, pqaQ_def, pqaP_def, hj1_succ] at hmj
    have hQi_ne : (pqaSeq D P₀ Q₀ i).Q ≠ 0 := by
      rw [← pqaQ_def]; exact pqaQ_ne_zero hnsq hQ₀ hdvd₀ i
    exact mul_right_cancel₀ hQi_ne (by
      calc (pqaSeq D P₀ Q₀ j1).Q * (pqaSeq D P₀ Q₀ i).Q
          = (pqaSeq D P₀ Q₀ j1).Q * (pqaSeq D P₀ Q₀ j).Q := by rw [← hQ]
        _ = D - (pqaSeq D P₀ Q₀ j).P ^ 2 := hmj
        _ = D - (pqaSeq D P₀ Q₀ i).P ^ 2 := by rw [hP]
        _ = (pqaSeq D P₀ Q₀ i1).Q * (pqaSeq D P₀ Q₀ i).Q := hmi.symm)
  have hq1 : stm.G ^ 2 - D * stm.B ^ 2 = st.G ^ 2 - D * st.B ^ 2 := by
    change (pqaSeq D P₀ Q₀ j).G ^ 2 - D * (pqaSeq D P₀ Q₀ j).B ^ 2 =
      (pqaSeq D P₀ Q₀ i).G ^ 2 - D * (pqaSeq D P₀ Q₀ i).B ^ 2
    rw [hnj1, hni1, hpow_j, hQ]
  have hq2 : stm.G * stm.Gprev - D * stm.B * stm.Bprev =
      st.G * st.Gprev - D * st.B * st.Bprev := by
    change (pqaSeq D P₀ Q₀ j).G * (pqaSeq D P₀ Q₀ j).Gprev -
        D * (pqaSeq D P₀ Q₀ j).B * (pqaSeq D P₀ Q₀ j).Bprev =
      (pqaSeq D P₀ Q₀ i).G * (pqaSeq D P₀ Q₀ i).Gprev -
        D * (pqaSeq D P₀ Q₀ i).B * (pqaSeq D P₀ Q₀ i).Bprev
    rw [hnj2, hni2, hpow_j1, hP]
  have hq3 : stm.Gprev ^ 2 - D * stm.Bprev ^ 2 = st.Gprev ^ 2 - D * st.Bprev ^ 2 := by
    rw [hGp_j, hBp_j, hGp_i, hBp_i, hnj_p, hni_p, hpow_j1, hQ_prev_eq]
  obtain ⟨hpel, hGp_fin, hBp_fin, hG_fin, hB_fin⟩ :=
    matrix_unit_algebra hD hdet_ne hdet_i hdet_j hd00 hd01 hd10 hd11 hq1 hq2 hq3
  set a := (stm.G * st.Bprev - stm.Gprev * st.B) / det
  set c := (stm.B * st.Bprev - stm.Bprev * st.B) / det
  set ξ : ℝ := ((P₀ : ℝ) + Real.sqrt D) / Q₀
  have hξ : Irrational ξ := irrational_add_sqrt_div_lmm hD hnsq hQ₀
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  have hdiff_mul : (stm.G : ℝ) - stm.B * Real.sqrt D =
      ((a : ℝ) - c * Real.sqrt D) * ((st.G : ℝ) - st.B * Real.sqrt D) := by
    have hGR : (stm.G : ℝ) = a * st.G + D * c * st.B := by exact_mod_cast hG_fin
    have hBR : (stm.B : ℝ) = a * st.B + c * st.G := by exact_mod_cast hB_fin
    rw [hGR, hBR]; linear_combination -c * st.B * hsq
  have hcf_form : ∀ k : ℕ, ((pqaSeq D P₀ Q₀ (k + 1)).G : ℝ) -
      (pqaSeq D P₀ Q₀ (k + 1)).B * Real.sqrt D =
      -(Q₀ : ℝ) * (-1 : ℝ) ^ k * PaperLib.Dynamics.cfApproxDist ξ k := fun k ↦ by
    have hGk : (pqaSeq D P₀ Q₀ (k + 1)).G = pqaG D P₀ Q₀ k := by rw [pqaG_def]
    have hBk : (pqaSeq D P₀ Q₀ (k + 1)).B = pqaB D P₀ Q₀ k := by rw [pqaB_def]
    rw [hGk, hBk, pqaG_eq_convNum_sub hD hnsq hQ₀ hdvd₀ k, pqaB_eq_convDen hD hnsq hQ₀ hdvd₀ k]
    have hQR : (Q₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₀
    have happrox := PaperLib.Dynamics.cfApproxDist_eq_neg_one_pow_mul hξ k
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hξ_mul : (Q₀ : ℝ) * ξ = (P₀ : ℝ) + Real.sqrt D := by
      dsimp only [ξ]; exact mul_div_cancel₀ _ hQR
    have h1 : (Dynamics.convDen ξ k : ℝ) * ξ - PaperLib.Dynamics.convNum ξ k =
        (-1 : ℝ) ^ k * PaperLib.Dynamics.cfApproxDist ξ k := by
      calc (Dynamics.convDen ξ k : ℝ) * ξ - PaperLib.Dynamics.convNum ξ k
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              ((Dynamics.convDen ξ k : ℝ) * ξ - PaperLib.Dynamics.convNum ξ k) := by
            rw [hpow2, one_mul]
        _ = (-1 : ℝ) ^ k * PaperLib.Dynamics.cfApproxDist ξ k := by rw [mul_assoc, ← happrox]
    push_cast; linear_combination (Dynamics.convDen ξ k : ℝ) * hξ_mul - (Q₀ : ℝ) * h1
  have hcf_i := hcf_form i1; have hcf_j := hcf_form j1
  rw [hi1_succ] at hcf_i; rw [hj1_succ] at hcf_j
  change (st.G : ℝ) - st.B * Real.sqrt D = _ at hcf_i
  change (stm.G : ℝ) - stm.B * Real.sqrt D = _ at hcf_j
  have hpowR : (-1 : ℝ) ^ j1 = (-1 : ℝ) ^ i1 := by
    rw [hj1_eq, pow_add, hme.neg_one_pow, mul_one]
  rw [hcf_j, hcf_i, hpowR] at hdiff_mul
  have hcoef_ne : -(Q₀ : ℝ) * (-1 : ℝ) ^ i1 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hQ₀))
      (pow_ne_zero i1 (neg_ne_zero.mpr one_ne_zero))
  have hratio : ((a : ℝ) - c * Real.sqrt D) * PaperLib.Dynamics.cfApproxDist ξ i1 =
      PaperLib.Dynamics.cfApproxDist ξ j1 :=
    mul_left_cancel₀ hcoef_ne (by linear_combination -hdiff_mul)
  have hi1_lt_j1 : i1 < j1 := by rw [hj1_eq]; exact Nat.lt_add_of_pos_right hm
  obtain ⟨ha_gt1, hc_pos⟩ := unit_pos_of_approx_shrink hD hnsq hpel
    (PaperLib.Dynamics.cfApproxDist_pos hξ i1) (PaperLib.Dynamics.cfApproxDist_pos hξ j1)
    (cfApproxDist_lt_of_lt hξ hi1_lt_j1) hratio
  exact ⟨hm, hme, hP, hQ, hpel, ha_gt1, hc_pos, hGp_fin, hBp_fin, hG_fin, hB_fin⟩

/-- Unconditional existence of a PQa period-unit certificate
(`PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`): for every nonsquare $D > 0$ and integers
$P_0, Q_0$ with $Q_0 \ne 0$ and $Q_0 \mid D - P_0^2$, the PQa expansion of
$(P_0 + \sqrt{D}) / Q_0$ admits $s_0, m \in \mathbb{N}$ and $x, y \in \mathbb{Z}$ satisfying
`HasPqaPeriodUnit D P₀ Q₀ s₀ m x y`. -/
theorem exists_hasPqaPeriodUnit {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hQ₀ : Q₀ ≠ 0) (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ Q₀ s₀ m x y := by
  set ξ : ℝ := ((P₀ : ℝ) + Real.sqrt D) / Q₀
  have hξ : Irrational ξ := irrational_add_sqrt_div_lmm hD hnsq hQ₀
  have hquad : Real.IsQuadraticIrrational ξ := by
    refine ⟨hξ, Q₀ ^ 2, -2 * P₀ * Q₀, P₀ ^ 2 - D, pow_ne_zero 2 hQ₀, ?_⟩
    have hQr : (Q₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₀
    have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
    have hlin : (Q₀ : ℝ) * ξ - P₀ = Real.sqrt D := by dsimp only [ξ]; field_simp [hQr]; ring
    have h1 : ((Q₀ : ℝ) * ξ - P₀) ^ 2 - D = 0 := by rw [hlin, hsq, sub_self]
    push_cast; linear_combination h1
  obtain ⟨s₁, m₁, hm₁_pos, hm₁_even, hper⟩ := hquad.exists_isEventuallyPeriodicFrom_cfDigit
  set a : ℕ → ℕ := GenContFract.cfDigit (Int.fract ξ)
  have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit
      ⟨Int.fract_nonneg ξ, Int.fract_lt_one ξ⟩).mp (hξ.sub_intCast ⌊ξ⌋)
  have hfract_eq : Int.fract ξ = GenContFract.infEvalInt 0 a :=
    GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg ξ, Int.fract_lt_one ξ⟩ ha_pos
  set idx : ℕ → ℕ := fun t ↦ s₁ + 2 + t * m₁
  have hiter_eq : ∀ t : ℕ, Dynamics.cfIter ξ (idx t) = Dynamics.cfIter ξ (idx 0) := fun t ↦ by
    dsimp only [idx]
    rw [show s₁ + 2 + t * m₁ = (s₁ + 1 + t * m₁) + 1 by omega,
      show s₁ + 2 + 0 * m₁ = (s₁ + 1) + 1 by omega,
      Dynamics.cfIter_succ_eq_inv_iterate_gaussMap, Dynamics.cfIter_succ_eq_inv_iterate_gaussMap,
      hfract_eq, GenContFract.iterate_gaussMap_infEvalInt_zero ha_pos,
      GenContFract.iterate_gaussMap_infEvalInt_zero ha_pos]
    congr 1; refine GenContFract.infEvalInt_congr_pos 0 fun i hi ↦ ?_
    rw [show s₁ + 1 + t * m₁ + i = (s₁ + 1 + i) + t * m₁ by omega]
    exact hper.add_mul t (s₁ + 1 + i) (by omega)
  have hPQ_eq : ∀ t : ℕ, pqaP D P₀ Q₀ (idx t) = pqaP D P₀ Q₀ (idx 0) ∧
      pqaQ D P₀ Q₀ (idx t) = pqaQ D P₀ Q₀ (idx 0) := fun t ↦ by
    have hit := hiter_eq t
    rw [pqa_cfIter_eq hD hnsq hQ₀ hdvd₀ (idx t), pqa_cfIter_eq hD hnsq hQ₀ hdvd₀ (idx 0)] at hit
    exact eq_of_add_sqrt_div_eq hD.le hnsq
      (pqaQ_ne_zero hnsq hQ₀ hdvd₀ (idx t)) (pqaQ_ne_zero hnsq hQ₀ hdvd₀ (idx 0)) hit
  have hne_natAbs : NeZero Q₀.natAbs := ⟨Int.natAbs_ne_zero.mpr hQ₀⟩
  let f : ℕ → Fin 4 → ZMod Q₀.natAbs := fun t ↦
    let st := pqaSeq D P₀ Q₀ (idx t)
    ![(st.G : ZMod Q₀.natAbs), (st.B : ZMod Q₀.natAbs),
      (st.Gprev : ZMod Q₀.natAbs), (st.Bprev : ZMod Q₀.natAbs)]
  obtain ⟨u, v, huv_ne, huv_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨u', v', huv_lt, huv_eq'⟩ : ∃ u' v' : ℕ, u' < v' ∧ f u' = f v' := by
    rcases lt_or_gt_of_ne huv_ne with hlt | hlt
    · exact ⟨u, v, hlt, huv_eq⟩
    · exact ⟨v, u, hlt, huv_eq.symm⟩
  set i := idx u'; set j := idx v'; set m := (v' - u') * m₁
  have hm_pos : 0 < m := Nat.mul_pos (Nat.sub_pos_of_lt huv_lt) hm₁_pos
  have hm_even : Even m := hm₁_even.mul_left (v' - u')
  have hj_eq : j = i + m := by
    dsimp only [j, i, idx, m]
    have hmul : v' * m₁ = u' * m₁ + (v' - u') * m₁ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le huv_lt.le]
    omega
  have hP_eq : (pqaSeq D P₀ Q₀ (i + m)).P = (pqaSeq D P₀ Q₀ i).P := by
    rw [← hj_eq, ← pqaP_def, ← pqaP_def, (hPQ_eq v').1, (hPQ_eq u').1]
  have hQ_eq : (pqaSeq D P₀ Q₀ (i + m)).Q = (pqaSeq D P₀ Q₀ i).Q := by
    rw [← hj_eq, ← pqaQ_def, ← pqaQ_def, (hPQ_eq v').2, (hPQ_eq u').2]
  have hdvd_coord : ∀ c : Fin 4, f u' c = f v' c → Q₀ ∣
      match c with
      | 0 => (pqaSeq D P₀ Q₀ (i + m)).G - (pqaSeq D P₀ Q₀ i).G
      | 1 => (pqaSeq D P₀ Q₀ (i + m)).B - (pqaSeq D P₀ Q₀ i).B
      | 2 => (pqaSeq D P₀ Q₀ (i + m)).Gprev - (pqaSeq D P₀ Q₀ i).Gprev
      | 3 => (pqaSeq D P₀ Q₀ (i + m)).Bprev - (pqaSeq D P₀ Q₀ i).Bprev := fun c hc ↦ by
    fin_cases c <;>
      · dsimp [f] at hc; rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc; rw [← hj_eq]
        exact Int.natAbs_dvd.mp hc
  exact ⟨i, m, _, _, pqa_matrix_unit_of_state_eq hD hnsq hQ₀ hdvd₀ (by dsimp only [i, idx]; omega)
    hm_pos hm_even hP_eq hQ_eq (hdvd_coord 0 (congrFun huv_eq' 0))
    (hdvd_coord 1 (congrFun huv_eq' 1)) (hdvd_coord 2 (congrFun huv_eq' 2))
    (hdvd_coord 3 (congrFun huv_eq' 3))⟩

private lemma exists_zpow_smul_neg_x {D M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D) (hM : 0 < M)
    (s : GenSolution D (-M)) (hy : 0 < s.y) :
    ∃ n : ℤ, (fundOneSol D ^ n • s).x < 0 ∧ 0 < (fundOneSol D ^ n • s).y := by
  have hD_pos : 0 < D := by omega
  have hfund := isFundamental_fundOneSol (by omega : 2 ≤ D) hnsq
  set a := fundOneSol D
  set δ : ℝ := (a.x : ℝ) + (a.y : ℝ) * Real.sqrt D
  have hsqrt_gt2 : 2 < Real.sqrt D := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 4 < D)
  have hδ_gt1 : 1 < δ := by
    have haxR : (1 : ℝ) < a.x := by exact_mod_cast hfund.1
    have hayR : (0 : ℝ) < a.y := by exact_mod_cast hfund.2.1
    nlinarith
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ_gt1
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  have hs_prod : ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * ((s.x : ℝ) - (s.y : ℝ) * Real.sqrt D) =
      -(M : ℝ) := by
    have hsR : (s.x : ℝ) ^ 2 - D * (s.y : ℝ) ^ 2 = -(M : ℝ) := by exact_mod_cast s.prop
    nlinarith
  have hsyR : (0 : ℝ) < s.y := by exact_mod_cast hy
  have hs_lt_ysqrt : |((s.x : ℝ))| < (s.y : ℝ) * Real.sqrt D := by
    have _hsR : (s.x : ℝ) ^ 2 - D * (s.y : ℝ) ^ 2 = -(M : ℝ) := by exact_mod_cast s.prop
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hsq_lt : (s.x : ℝ) ^ 2 < ((s.y : ℝ) * Real.sqrt D) ^ 2 := by nlinarith [hsq]
    have habs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos (mul_pos hsyR (by linarith))] at habs
  have hs_plus_pos : 0 < (s.x : ℝ) + (s.y : ℝ) * Real.sqrt D := by
    linarith [(abs_lt.mp hs_lt_ysqrt).1]
  have hs_minus_pos : 0 < (s.y : ℝ) * Real.sqrt D - (s.x : ℝ) := by
    linarith [(abs_lt.mp hs_lt_ysqrt).2]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) /
    ((s.y : ℝ) * Real.sqrt D - (s.x : ℝ))) hδ_gt1
  set t := a ^ (-(k : ℤ)) • s
  have ht_plus : (t.x : ℝ) + (t.y : ℝ) * Real.sqrt D =
      ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * δ ^ (-(k : ℤ)) :=
    GenSolution.re_add_im_sqrt_zpow_smul hD_pos.le a s (-(k : ℤ))
  have ht_prod : ((t.x : ℝ) + (t.y : ℝ) * Real.sqrt D) * ((t.x : ℝ) - (t.y : ℝ) * Real.sqrt D) =
      -(M : ℝ) := by
    have htR : (t.x : ℝ) ^ 2 - D * (t.y : ℝ) ^ 2 = -(M : ℝ) := by exact_mod_cast t.prop
    nlinarith [hsq]
  have ht_minus : (t.y : ℝ) * Real.sqrt D - (t.x : ℝ) =
      ((s.y : ℝ) * Real.sqrt D - (s.x : ℝ)) * δ ^ k := by
    have hpow : δ ^ (-(k : ℤ)) * δ ^ k = 1 := by
      rw [← zpow_natCast δ k, ← zpow_add₀ hδ_pos.ne', neg_add_cancel, zpow_zero]
    have hmul : ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * δ ^ (-(k : ℤ)) *
        ((t.y : ℝ) * Real.sqrt D - (t.x : ℝ)) = ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) *
          δ ^ (-(k : ℤ)) * (((s.y : ℝ) * Real.sqrt D - (s.x : ℝ)) * δ ^ k) := by
      calc ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * δ ^ (-(k : ℤ)) *
            ((t.y : ℝ) * Real.sqrt D - (t.x : ℝ))
          = -(((t.x : ℝ) + (t.y : ℝ) * Real.sqrt D) * ((t.x : ℝ) - (t.y : ℝ) * Real.sqrt D)) := by
            rw [ht_plus]; ring
        _ = (M : ℝ) := by rw [ht_prod]; ring
        _ = ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * ((s.y : ℝ) * Real.sqrt D - (s.x : ℝ)) := by
            linarith [hs_prod]
        _ = ((s.x : ℝ) + (s.y : ℝ) * Real.sqrt D) * ((s.y : ℝ) * Real.sqrt D - (s.x : ℝ)) *
              (δ ^ (-(k : ℤ)) * δ ^ k) := by rw [hpow, mul_one]
        _ = _ := by ring
    exact mul_left_cancel₀ (mul_ne_zero hs_plus_pos.ne' (zpow_ne_zero _ hδ_pos.ne')) hmul
  have hδ_neg_le : δ ^ (-(k : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]; right; exact one_le_pow₀ hδ_gt1.le
  have hx_neg : (t.x : ℝ) < 0 := by
    have hk' : (s.x : ℝ) + (s.y : ℝ) * Real.sqrt D <
        ((s.y : ℝ) * Real.sqrt D - (s.x : ℝ)) * δ ^ k := by
      rw [mul_comm _ (δ ^ k)]; exact (div_lt_iff₀ hs_minus_pos).mp hk
    have h1 : (t.x : ℝ) + (t.y : ℝ) * Real.sqrt D ≤ (s.x : ℝ) + (s.y : ℝ) * Real.sqrt D := by
      rw [ht_plus]; exact mul_le_of_le_one_right hs_plus_pos.le hδ_neg_le
    linarith
  have hy_pos : 0 < (t.y : ℝ) * Real.sqrt D := by
    have h1 : 0 < (t.x : ℝ) + (t.y : ℝ) * Real.sqrt D := by
      rw [ht_plus]; exact mul_pos hs_plus_pos (zpow_pos hδ_pos _)
    have _h2 : 0 < (t.y : ℝ) * Real.sqrt D - (t.x : ℝ) := by
      rw [ht_minus]; exact mul_pos hs_minus_pos (pow_pos hδ_pos _)
    linarith
  exact ⟨-(k : ℤ), by exact_mod_cast hx_neg,
    by exact_mod_cast pos_of_mul_pos_left hy_pos (Real.sqrt_nonneg _)⟩

private lemma pqa_orbit_reduce {D M' g M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D)
    (hg : 1 ≤ g) (hgM' : g ^ 2 * M' = M) {P₀ : ℤ} {s₀ m : ℕ} {x y : ℤ}
    (hunit : HasPqaPeriodUnit D P₀ M' s₀ m x y) :
    ∀ k : ℕ, Even k → pqaQ D P₀ M' (k + 1) = 1 →
      ∀ hsol : (g * (-pqaG D P₀ M' k)) ^ 2 - D * (g * pqaB D P₀ M' k) ^ 2 = -M,
        ∃ k₀ : ℕ, k₀ < s₀ + m ∧ Even k₀ ∧ pqaQ D P₀ M' (k₀ + 1) = 1 ∧
          ∃ hsol₀ : (g * (-pqaG D P₀ M' k₀)) ^ 2 - D * (g * pqaB D P₀ M' k₀) ^ 2 = -M,
            ∃ r : ℤ, fundOneSol D ^ r •
                GenSolution.mk (g * (-pqaG D P₀ M' k)) (g * pqaB D P₀ M' k) hsol =
              GenSolution.mk (g * (-pqaG D P₀ M' k₀)) (g * pqaB D P₀ M' k₀) hsol₀ := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro hk_even hQk hsol
  by_cases hlt : k < s₀ + m
  · exact ⟨k, hlt, hk_even, hQk, hsol, 0, by simp⟩
  · have hk_ge : s₀ + m ≤ k := Nat.le_of_not_lt hlt
    have hm_pos : 0 < m := hunit.1
    have hk_sub_even : Even (k - m) := by
      obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := hunit.2.1; exact ⟨a - b, by omega⟩
    have hsol_base : (-pqaG D P₀ M' k) ^ 2 - D * pqaB D P₀ M' k ^ 2 = -M' := by
      have hid : (g * (-pqaG D P₀ M' k)) ^ 2 - D * (g * pqaB D P₀ M' k) ^ 2 =
          g ^ 2 * ((-pqaG D P₀ M' k) ^ 2 - D * pqaB D P₀ M' k ^ 2) := by ring
      rw [hid, ← hgM'] at hsol
      exact mul_left_cancel₀ (pow_ne_zero 2 (by omega : g ≠ 0)) (by linarith)
    obtain ⟨hQ_eq, hsol_sub_base, hsmul_base⟩ := hunit.solution₁_smul_eq hk_ge hsol_base
    have hsol_sub :
        (g * (-pqaG D P₀ M' (k - m))) ^ 2 - D * (g * pqaB D P₀ M' (k - m)) ^ 2 = -M := by
      have hid : (g * (-pqaG D P₀ M' (k - m))) ^ 2 - D * (g * pqaB D P₀ M' (k - m)) ^ 2 =
          g ^ 2 * ((-pqaG D P₀ M' (k - m)) ^ 2 - D * pqaB D P₀ M' (k - m) ^ 2) := by ring
      rw [hid, hsol_sub_base, ← hgM']; ring
    let u : Solution₁ D := Solution₁.mk x y hunit.2.2.2.2.1
    have hu_x : 0 < u.x := by simp only [u, Solution₁.x_mk]; linarith [hunit.2.2.2.2.2.1]
    have hu_y : 0 ≤ u.y := by simp only [u, Solution₁.y_mk]; linarith [hunit.2.2.2.2.2.2.1]
    obtain ⟨c, hc⟩ := (isFundamental_fundOneSol (by omega : 2 ≤ D) hnsq).eq_pow_of_nonneg hu_x hu_y
    have hsmul_scaled : fundOneSol D ^ (c : ℤ) •
          GenSolution.mk (g * (-pqaG D P₀ M' k)) (g * pqaB D P₀ M' k) hsol =
        GenSolution.mk (g * (-pqaG D P₀ M' (k - m))) (g * pqaB D P₀ M' (k - m)) hsol_sub := by
      rw [zpow_natCast, ← hc]
      have hx_b := congrArg GenSolution.x hsmul_base
      have hy_b := congrArg GenSolution.y hsmul_base
      simp only [GenSolution.x_smul, GenSolution.y_smul, GenSolution.x_mk,
        GenSolution.y_mk] at hx_b hy_b
      refine GenSolution.ext_coords ?_ ?_
      · simp only [GenSolution.x_smul, GenSolution.x_mk, GenSolution.y_mk]
        calc u.x * (g * -pqaG D P₀ M' k) + D * u.y * (g * pqaB D P₀ M' k)
            = g * (u.x * (-pqaG D P₀ M' k) + D * u.y * pqaB D P₀ M' k) := by ring
          _ = g * -pqaG D P₀ M' (k - m) := by rw [hx_b]
      · simp only [GenSolution.y_smul, GenSolution.x_mk, GenSolution.y_mk]
        calc u.x * (g * pqaB D P₀ M' k) + u.y * (g * -pqaG D P₀ M' k)
            = g * (u.x * pqaB D P₀ M' k + u.y * -pqaG D P₀ M' k) := by ring
          _ = g * pqaB D P₀ M' (k - m) := by rw [hy_b]
    obtain ⟨k₀, hk₀_lt, hk₀_even, hQk₀, hsol₀, r, hr⟩ :=
      ih (k - m) (Nat.sub_lt (by omega) hm_pos) hk_sub_even (hQ_eq.trans hQk) hsol_sub
    refine ⟨k₀, hk₀_lt, hk₀_even, hQk₀, hsol₀, r + (c : ℤ), ?_⟩
    rw [zpow_add, mul_smul, hsmul_scaled, hr]

/-- **LMM positive-$Y$ orbit completeness (certificate-parameterized)**:
for nonsquare $D \ge 5$, $M > 0$, and any witness supplier `hwit` producing a `HasPqaPeriodUnit`
for every valid $(g, P_0)$, every solution $s \in \mathrm{GenSolution}(D, -M)$ with $s_y > 0$ lies
in the `fundOneSol D`-orbit of an even-index PQa hit $k < s_0 + m$ with $Q_{k+1} = 1$. -/
theorem exists_mem_lmm_hits_of_pos_y {D M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D) (hM : 0 < M)
    (hwit : ∀ g P₀ : ℤ, 1 ≤ g → g ^ 2 ∣ M → 0 ≤ P₀ → P₀ < M / g ^ 2 →
      (M / g ^ 2) ∣ D - P₀ ^ 2 → ∃ s₀ m : ℕ, ∃ x y : ℤ,
        HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y)
    (s : GenSolution D (-M)) (hy : 0 < s.y) :
    ∃ g P₀ : ℤ, 1 ≤ g ∧ g ^ 2 ∣ M ∧ 0 ≤ P₀ ∧ P₀ < M / g ^ 2 ∧ (M / g ^ 2) ∣ D - P₀ ^ 2 ∧
      ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y ∧
        ∃ k : ℕ, k < s₀ + m ∧ Even k ∧ pqaQ D P₀ (M / g ^ 2) (k + 1) = 1 ∧
          ∃ hsol : (g * (-pqaG D P₀ (M / g ^ 2) k)) ^ 2 -
              D * (g * pqaB D P₀ (M / g ^ 2) k) ^ 2 = -M,
            ∃ n : ℤ, fundOneSol D ^ n • s =
              GenSolution.mk (g * (-pqaG D P₀ (M / g ^ 2) k))
                (g * pqaB D P₀ (M / g ^ 2) k) hsol := by
  obtain ⟨n₁, hx', hy'⟩ := exists_zpow_smul_neg_x hD hnsq hM s hy
  set s' : GenSolution D (-M) := fundOneSol D ^ n₁ • s
  set gn : ℕ := Int.gcd s'.x s'.y
  have hgn_pos : 0 < gn := Nat.gcd_pos_of_pos_right s'.x.natAbs (Int.natAbs_pos.mpr hy'.ne')
  set g : ℤ := (gn : ℤ)
  have hg_pos : 1 ≤ g := by change (1 : ℤ) ≤ (gn : ℤ); exact_mod_cast hgn_pos
  have hdvd_x : g ∣ s'.x := Int.gcd_dvd_left s'.x s'.y
  have hdvd_y : g ∣ s'.y := Int.gcd_dvd_right s'.x s'.y
  set x' : ℤ := s'.x / g; set y' : ℤ := s'.y / g
  have hgx' : g * x' = s'.x := Int.mul_ediv_cancel' hdvd_x
  have hgy' : g * y' = s'.y := Int.mul_ediv_cancel' hdvd_y
  have hx'_neg : x' < 0 := by nlinarith
  have hy'_ge1 : 1 ≤ y' := by nlinarith
  have hdvd_M : g ^ 2 ∣ M := by
    have hnegM : g ^ 2 ∣ -M := by
      rw [← s'.prop, ← hgx', ← hgy']; exact ⟨x' ^ 2 - D * y' ^ 2, by ring⟩
    exact Int.dvd_neg.mp hnegM
  set M' : ℤ := M / g ^ 2
  have hgM' : g ^ 2 * M' = M := Int.mul_ediv_cancel' hdvd_M
  have hM'_pos : 0 < M' := by nlinarith [pow_pos (by omega : 0 < g) 2]
  have hsol' : x' ^ 2 - D * y' ^ 2 = -M' := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (by omega : g ≠ 0)) ?_
    have h1 : g ^ 2 * (x' ^ 2 - D * y' ^ 2) = s'.x ^ 2 - D * s'.y ^ 2 := by
      rw [← hgx', ← hgy']; ring
    rw [h1, s'.prop, mul_neg, hgM']
  have hcop' : IsCoprime x' y' := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hx_abs : x'.natAbs = s'.x.natAbs / gn := by
      have hmul : (s'.x.natAbs : ℤ) = (gn : ℤ) * x'.natAbs := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs,
          show (gn : ℤ) = |(gn : ℤ)| from (abs_of_nonneg (Nat.cast_nonneg gn)).symm, ← abs_mul,
          show (gn : ℤ) * x' = s'.x from hgx']
      have : s'.x.natAbs = gn * x'.natAbs := by exact_mod_cast hmul
      rw [this, Nat.mul_div_cancel_left _ hgn_pos]
    have hy_abs : y'.natAbs = s'.y.natAbs / gn := by
      have hmul : (s'.y.natAbs : ℤ) = (gn : ℤ) * y'.natAbs := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs,
          show (gn : ℤ) = |(gn : ℤ)| from (abs_of_nonneg (Nat.cast_nonneg gn)).symm, ← abs_mul,
          show (gn : ℤ) * y' = s'.y from hgy']
      have : s'.y.natAbs = gn * y'.natAbs := by exact_mod_cast hmul
      rw [this, Nat.mul_div_cancel_left _ hgn_pos]
    rw [hx_abs, hy_abs]; exact Nat.coprime_div_gcd_div_gcd hgn_pos
  have hcop_My : IsCoprime M' y' := by
    have hadd := (hcop'.pow_left (m := 2)).neg_left.add_mul_left_left (D * y')
    rwa [show -(x' ^ 2) + y' * (D * y') = M' by linarith] at hadd
  have hcop_My2 : IsCoprime M' (y' ^ 2) := hcop_My.pow_right
  obtain ⟨u, v, huv⟩ := hcop_My
  set P₀ : ℤ := (v * x') % M'
  have hP₀_nonneg : 0 ≤ P₀ := Int.emod_nonneg (v * x') hM'_pos.ne'
  have hP₀_lt : P₀ < M' := Int.emod_lt_of_pos (v * x') hM'_pos
  have hdvd_P₀y : M' ∣ P₀ * y' - x' := by
    have hd1 : M' ∣ (v * x') - P₀ :=
      ⟨(v * x') / M', by linarith [Int.mul_ediv_add_emod (v * x') M']⟩
    have hd2 : M' ∣ (v * x') * y' - x' := ⟨-(u * x'), by linear_combination x' * huv⟩
    simpa [show (v * x' * y' - x') - (v * x' - P₀) * y' = P₀ * y' - x' by ring] using
      dvd_sub hd2 (dvd_mul_of_dvd_left hd1 y')
  have hdvd_D : M' ∣ D - P₀ ^ 2 := by
    obtain ⟨t, ht⟩ := hdvd_P₀y
    refine hcop_My2.dvd_of_dvd_mul_right ⟨1 - 2 * P₀ * y' * t + M' * t ^ 2, ?_⟩
    linear_combination -(x' + P₀ * y' - M' * t) * ht - hsol'
  obtain ⟨k, hk_even, hGk, hBk, hQk⟩ :=
    pqa_legendre_hit_of_neg_x hD hnsq hM'_pos hx'_neg hy'_ge1 hsol' hcop' hdvd_P₀y
  obtain ⟨s₀, m, x, y, hunit⟩ := hwit g P₀ hg_pos hdvd_M hP₀_nonneg hP₀_lt hdvd_D
  have hsol_k : (g * (-pqaG D P₀ M' k)) ^ 2 - D * (g * pqaB D P₀ M' k) ^ 2 = -M := by
    rw [hGk, hBk, neg_neg, show (g * x') ^ 2 - D * (g * y') ^ 2 = s'.x ^ 2 - D * s'.y ^ 2 by
      rw [hgx', hgy'], s'.prop]
  obtain ⟨k₀, hk₀_lt, hk₀_even, hQk₀, hsol₀, r, hr⟩ :=
    pqa_orbit_reduce hD hnsq hg_pos hgM' hunit k hk_even hQk hsol_k
  have hs'_eq : s' = GenSolution.mk (g * (-pqaG D P₀ M' k)) (g * pqaB D P₀ M' k) hsol_k := by
    refine GenSolution.ext_coords ?_ ?_
    · simp only [GenSolution.x_mk, hGk, neg_neg, hgx']
    · simp only [GenSolution.y_mk, hBk, hgy']
  refine ⟨g, P₀, hg_pos, hdvd_M, hP₀_nonneg, hP₀_lt, hdvd_D, s₀, m, x, y, hunit,
    k₀, hk₀_lt, hk₀_even, hQk₀, hsol₀, r + n₁, ?_⟩
  rw [zpow_add, mul_smul]; change fundOneSol D ^ r • s' = _; rw [hs'_eq]; exact hr

/-- **Unconditional LMM positive-$Y$ orbit completeness**:
for nonsquare $D \ge 5$ and $M > 0$, every solution $s \in \mathrm{GenSolution}(D, -M)$ with
$s_y > 0$ lies in the `fundOneSol D`-orbit of an even-index PQa hit $k < s_0 + m$ with
$Q_{k+1} = 1$ for some valid LMM parameter pair $(g, P_0)$ and period-unit certificate
`HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y`. -/
theorem exists_mem_lmm_hits_uncond {D M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D) (hM : 0 < M)
    (s : GenSolution D (-M)) (hy : 0 < s.y) :
    ∃ g P₀ : ℤ, 1 ≤ g ∧ g ^ 2 ∣ M ∧ 0 ≤ P₀ ∧ P₀ < M / g ^ 2 ∧ (M / g ^ 2) ∣ D - P₀ ^ 2 ∧
      ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y ∧
        ∃ k : ℕ, k < s₀ + m ∧ Even k ∧ pqaQ D P₀ (M / g ^ 2) (k + 1) = 1 ∧
          ∃ hsol : (g * (-pqaG D P₀ (M / g ^ 2) k)) ^ 2 -
              D * (g * pqaB D P₀ (M / g ^ 2) k) ^ 2 = -M,
            ∃ n : ℤ, fundOneSol D ^ n • s =
              GenSolution.mk (g * (-pqaG D P₀ (M / g ^ 2) k))
                (g * pqaB D P₀ (M / g ^ 2) k) hsol := by
  refine exists_mem_lmm_hits_of_pos_y hD hnsq hM (fun g P₀ _ hdvdM _ _ hdvdD ↦ ?_) s hy
  have hgM' : g ^ 2 * (M / g ^ 2) = M := Int.mul_ediv_cancel' hdvdM
  have hM'_ne : M / g ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hgM'; omega
  exact exists_hasPqaPeriodUnit (by omega) hnsq hM'_ne hdvdD

/-- **LMM positive-$Y$ orbit-counting bridge**: for nonsquare $D \ge 5$ and $M > 0$, if
$R \subseteq \mathrm{GenSolution}(D, -M)$ consists of pairwise `orbitRel (fundOneSol D)`-distinct
positive-$Y$ solutions covering every bounded LMM hit `(g, P₀, k₀)` (`k₀ < s₀ + m`, `Even k₀`,
`pqaQ = 1`), then `Nat.card (Quotient (GenSolution.posYFundOrbitSetoid D (-M))) = R.card`. -/
theorem card_posY_fundOrbit_eq_of_lmm_reps {D M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D)
    (hM : 0 < M) (R : Finset (GenSolution D (-M))) (hpos : ∀ r ∈ R, 0 < r.y)
    (hlmm : ∀ g P₀ : ℤ, 1 ≤ g → g ^ 2 ∣ M → 0 ≤ P₀ → P₀ < M / g ^ 2 →
      (M / g ^ 2) ∣ D - P₀ ^ 2 →
      ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y ∧
        ∀ k₀ : ℕ, k₀ < s₀ + m → Even k₀ → pqaQ D P₀ (M / g ^ 2) (k₀ + 1) = 1 →
          ∀ hsol : (g * (-pqaG D P₀ (M / g ^ 2) k₀)) ^ 2 -
              D * (g * pqaB D P₀ (M / g ^ 2) k₀) ^ 2 = -M,
            ∃ r ∈ R, GenSolution.orbitRel (fundOneSol D)
              (GenSolution.mk (g * (-pqaG D P₀ (M / g ^ 2) k₀))
                (g * pqaB D P₀ (M / g ^ 2) k₀) hsol) r)
    (hinj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, GenSolution.orbitRel (fundOneSol D) r₁ r₂ → r₁ = r₂) :
    Nat.card (Quotient (GenSolution.posYFundOrbitSetoid D (-M))) = R.card := by
  rw [GenSolution.posYFundOrbitSetoid_def]
  refine GenSolution.card_posY_quotient_eq_of_reps (fundOneSol D) R hpos (fun s hs ↦ ?_) hinj
  have hwit : ∀ g P₀ : ℤ, 1 ≤ g → g ^ 2 ∣ M → 0 ≤ P₀ → P₀ < M / g ^ 2 →
      (M / g ^ 2) ∣ D - P₀ ^ 2 →
      ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y :=
    fun g P₀ hg hdvdM hP₀0 hP₀lt hdvdD ↦
      let ⟨s₀, m, x, y, hu, _⟩ := hlmm g P₀ hg hdvdM hP₀0 hP₀lt hdvdD; ⟨s₀, m, x, y, hu⟩
  obtain ⟨g, P₀, hg, hdvdM, hP₀0, hP₀lt, hdvdD, _, _, _, _, _, k', _, hk'_even, hQk', hsol',
    n₁, hn₁⟩ := exists_mem_lmm_hits_of_pos_y hD hnsq hM hwit s hs
  obtain ⟨s₀, m, x, y, hunit, hhits⟩ := hlmm g P₀ hg hdvdM hP₀0 hP₀lt hdvdD
  obtain ⟨k₀, hk₀_lt, hk₀_even, hQk₀, hsol₀, n₂, hn₂⟩ :=
    pqa_orbit_reduce hD hnsq hg (Int.mul_ediv_cancel' hdvdM) hunit k' hk'_even hQk' hsol'
  obtain ⟨r, hrR, n₃, hn₃⟩ := hhits k₀ hk₀_lt hk₀_even hQk₀ hsol₀
  refine ⟨r, hrR, -(n₃ + n₂ + n₁), ?_⟩
  have hfwd : fundOneSol D ^ (n₃ + n₂ + n₁) • s = r := by
    rw [zpow_add, zpow_add, mul_smul, mul_smul, hn₁, hn₂, hn₃]
  rw [← hfwd, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- **Minimal-box LMM positive-$Y$ orbit-counting bridge**: specialization of
`PaperLib.NumberTheory.Pell.card_posY_fundOrbit_eq_of_lmm_reps` when `R` consists of
`GenSolution.IsMinimalPosY` representatives satisfying pairwise non-adjacency
`fundOneSol D • r₁ ≠ r₂` and `(fundOneSol D)⁻¹ • r₁ ≠ r₂`. -/
theorem card_posY_fundOrbit_eq_of_lmm_minimal_reps {D M : ℤ} (hD : 5 ≤ D) (hnsq : ¬ IsSquare D)
    (hM : 0 < M) (R : Finset (GenSolution D (-M)))
    (hmin : ∀ r ∈ R, GenSolution.IsMinimalPosY (fundOneSol D) r)
    (hlmm : ∀ g P₀ : ℤ, 1 ≤ g → g ^ 2 ∣ M → 0 ≤ P₀ → P₀ < M / g ^ 2 →
      (M / g ^ 2) ∣ D - P₀ ^ 2 →
      ∃ s₀ m : ℕ, ∃ x y : ℤ, HasPqaPeriodUnit D P₀ (M / g ^ 2) s₀ m x y ∧
        ∀ k₀ : ℕ, k₀ < s₀ + m → Even k₀ → pqaQ D P₀ (M / g ^ 2) (k₀ + 1) = 1 →
          ∀ hsol : (g * (-pqaG D P₀ (M / g ^ 2) k₀)) ^ 2 -
              D * (g * pqaB D P₀ (M / g ^ 2) k₀) ^ 2 = -M,
            ∃ r ∈ R, GenSolution.orbitRel (fundOneSol D)
              (GenSolution.mk (g * (-pqaG D P₀ (M / g ^ 2) k₀))
                (g * pqaB D P₀ (M / g ^ 2) k₀) hsol) r)
    (hdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
      fundOneSol D • r₁ ≠ r₂ ∧ (fundOneSol D)⁻¹ • r₁ ≠ r₂) :
    Nat.card (Quotient (GenSolution.posYFundOrbitSetoid D (-M))) = R.card := by
  refine card_posY_fundOrbit_eq_of_lmm_reps hD hnsq hM R (fun r hr ↦ (hmin r hr).1) hlmm
    fun r₁ hr₁ r₂ hr₂ hrel ↦ by
      by_contra hne
      rcases ((hmin r₁ hr₁).orbitRel_iff_small (hmin r₂ hr₂)
          (isFundamental_fundOneSol (by omega) hnsq).1
          (isFundamental_fundOneSol (by omega) hnsq).2.1.le).mp hrel with h | h | h
      · exact hne h
      · exact (hdisj r₁ hr₁ r₂ hr₂ hne).1 h
      · exact (hdisj r₁ hr₁ r₂ hr₂ hne).2 h

/-- Concrete LMM period-unit certificate at $(D, P_0, Q_0) = (7, 1, 6)$ with
$(s_0, m, x, y) = (2, 4, 8, 3)$. -/
theorem hasPqaPeriodUnit_seven_one_six : HasPqaPeriodUnit 7 1 6 2 4 8 3 :=
  hasPqaPeriodUnit_of_checkPqaPeriodUnit (by decide : checkPqaPeriodUnit 7 2 1 6 2 4 8 3 = true)

/-- Concrete LMM period-unit certificate at $(D, P_0, Q_0) = (61, 1, 60)$ with
$(s_0, m, x, y) = (2, 22, 1766319049, 226153980)$. -/
theorem hasPqaPeriodUnit_sixty_one_one_sixty :
    HasPqaPeriodUnit 61 1 60 2 22 1766319049 226153980 := by
  have h2 : pqaRun 61 7 2 ⟨1, 60, 60, 0, -1, 1⟩ = ⟨7, 12, 54, 6, -1, 1⟩ := rfl
  have h10 : pqaRun 61 7 8 ⟨7, 12, 54, 6, -1, 1⟩ = ⟨7, 3, 38403, 4917, 10372, 1328⟩ := rfl
  have h18 : pqaRun 61 7 8 ⟨7, 3, 38403, 4917, 10372, 1328⟩ =
      ⟨6, 5, 183361505, 23477035, 66386021, 8499859⟩ := rfl
  have h24 : pqaRun 61 7 6 ⟨6, 5, 183361505, 23477035, 66386021, 8499859⟩ =
      ⟨7, 12, 178153585326, 22810229214, 12029073731, 1540165069⟩ := rfl
  have h2_fix : pqaSeqWith 61 7 1 60 2 = ⟨7, 12, 54, 6, -1, 1⟩ := by rw [← pqaRun_eq_pqaSeqWith, h2]
  have h24_fix : pqaSeqWith 61 7 1 60 24 =
      ⟨7, 12, 178153585326, 22810229214, 12029073731, 1540165069⟩ := by
    rw [← pqaRun_eq_pqaSeqWith, show (24 : ℕ) = 2 + 8 + 8 + 6 by rfl,
      pqaRun_add, pqaRun_add, pqaRun_add, h2, h10, h18, h24]
  have hc : checkPqaPeriodUnit 61 7 1 60 2 22 1766319049 226153980 = true := by
    rw [checkPqaPeriodUnit, show (2 : ℕ) + 22 = 24 by rfl, h2_fix, h24_fix]; decide
  exact hasPqaPeriodUnit_of_checkPqaPeriodUnit hc

/-- Negative witness for `PaperLib.NumberTheory.Pell.HasPqaPeriodUnit`: odd period $m = 11$ fails
`HasPqaPeriodUnit 61 0 1 1 11 29718 3805`. -/
theorem exists_not_hasPqaPeriodUnit :
    ∃ D P₀ Q₀ : ℤ, ∃ s₀ m : ℕ, ∃ x y : ℤ, ¬ HasPqaPeriodUnit D P₀ Q₀ s₀ m x y :=
  ⟨61, 0, 1, 1, 11, 29718, 3805, by
    rw [hasPqaPeriodUnit_iff]; rintro ⟨_, hodd, -⟩; exact absurd hodd (by decide)⟩

end LmmOrbitCompleteness

end PaperLib.NumberTheory.Pell
