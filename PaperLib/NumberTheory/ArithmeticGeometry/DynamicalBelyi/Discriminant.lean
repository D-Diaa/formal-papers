module

public import PaperLib.NumberTheory.ArithmeticGeometry.DynamicalBelyi.Reduction
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
/-!
# Discriminants and Iterates of Normalized Dynamical Belyi Maps

This module establishes the closed-form discriminant formula for rational and polynomial normalized
dynamical Belyi maps, the root-product discriminant identities underlying the wreath-product sign
criterion for arithmetic Galois groups, and the dehomogenized rational iterates and integer
specialization polynomials of normalized dynamical Belyi maps.

## Main definitions

- `PaperLib.BelyiType.belyiDiscrConst`, `PaperLib.BelyiType.belyiProductDiscrConst`: rational
  constants in the specialized discriminant and root-product discriminant formulas.
- `PaperLib.BelyiType.iterP`, `PaperLib.BelyiType.iterQ`, `PaperLib.BelyiType.iterPInt`,
  `PaperLib.BelyiType.iterQInt`, `PaperLib.BelyiType.specializedPolyInt`: dehomogenized rational
  and primitive integer iterates via `Polynomial.iterateP`/`Polynomial.iterateQ`, and affine
  specialization polynomials.

## Main results

- `PaperLib.BelyiType.belyiDiscrConst_ne_zero`, `PaperLib.BelyiType.discr_belyiP_sub_C_mul_belyiQ`,
  `PaperLib.BelyiType.belyiDiscrConst_of_e₃_eq_d`, `PaperLib.BelyiType.discr_belyiP_sub_C`,
  `PaperLib.BelyiType.discr_belyiPInt_sub_C_mul_belyiQInt`: closed-form discriminant identities for
  rational, polynomial ($e_3 = d$), and primitive integer Belyi models.
- `PaperLib.BelyiType.prod_roots_eq_of_belyi_sub_C_mul_eq_prod`,
  `PaperLib.BelyiType.prod_one_sub_roots_eq_of_belyi_sub_C_mul_eq_prod`,
  `PaperLib.BelyiType.discr_mul_prod_discr_roots`,
  `PaperLib.BelyiType.isSquare_belyiProductDiscrConst_of_e₃_eq_d_of_odd`,
  `PaperLib.BelyiType.isSquare_belyiProductDiscrConst_symmetricFamilyType_of_odd`: Vieta root
  products, product discriminant formula, and odd-degree squareness for polynomial and symmetric
  families.
- `PaperLib.BelyiType.HasGoodMonomialReduction.map_iterPInt_and_iterQInt_mod`,
  `PaperLib.BelyiType.HasGoodMonomialReduction.map_iterPInt_mod`,
  `PaperLib.BelyiType.HasGoodMonomialReduction.map_iterQInt_mod`,
  `PaperLib.BelyiType.aeval_specializedPolyInt_eq_zero_iff`: mod-$p$ monomial iterate formulas and
  affine preimage characterization of `PaperLib.BelyiType.specializedPolyInt`.

## References

- G. V. Belyi, *On Galois extensions of a maximal cyclotomic field*, Math. USSR-Izv. **14** (1980),
  no. 2, 247–256, `doi:10.1070/im1980v014n02abeh001096`.
- S. Beckmann, *On extensions of number fields obtained by specializing branched coverings*,
  J. Reine Angew. Math. **419** (1991), 27–54, `doi:10.1515/crll.1991.419.27`.
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia Math.
  Sci. **141**, Springer, Berlin, 2004, `doi:10.1007/978-3-540-38361-1`.
- N. Boston and R. Jones, *Arboreal Galois representations*, Geom. Dedicata **124** (2007),
  no. 1, 27–35, `doi:10.1007/s10711-006-9113-9`.
- J. H. Silverman, *The Arithmetic of Dynamical Systems*, Grad. Texts in Math. **241**, Springer,
  New York, 2007, `doi:10.1007/978-0-387-69904-2`.
-/

public section

open _root_.Polynomial

namespace PaperLib.BelyiType

section DiscriminantFormula

/-- The leading rational constant $a(T) \in \mathbb{Q}$ in the discriminant formula
$\Delta(P(X) - t Q(X)) = a(T)\, t^{e_1 - 1}(1 - t)^{e_2 - 1}$ for a normalized Belyi map of
combinatorial type `T`. -/
noncomputable def belyiDiscrConst (T : BelyiType) : ℚ :=
  (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
    ((-1 : ℚ) ^ T.k₁ * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2) ^ T.d *
    (T.belyiQ.eval 0) ^ (T.e₁ - 1) /
    (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff)

lemma belyiDiscrConst_def (T : BelyiType) :
    T.belyiDiscrConst =
      (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        ((-1 : ℚ) ^ T.k₁ * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2) ^ T.d *
        (T.belyiQ.eval 0) ^ (T.e₁ - 1) /
        (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) := by rfl

lemma resultant_belyiP_belyiQ_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    resultant T.belyiP T.belyiQ T.d T.k₃ ≠ 0 := by
  rw [← natDegree_belyiP h, ← natDegree_belyiQ h]
  exact resultant_ne_zero T.belyiP T.belyiQ (isCoprime_belyiP_belyiQ h)

lemma belyiLeadCoeff_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiLeadCoeff ≠ 0 := by
  rw [belyiLeadCoeff_eq h]
  have hnorm : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  have hch : ((T.e₃ - 1).choose T.k₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := h.k₁_lt_e₃; omega)))
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hch) hnorm

/-- The rational discriminant constant $a(T)$ is nonzero for every genus-zero single-cycle type. -/
lemma belyiDiscrConst_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiDiscrConst ≠ 0 := by
  rw [belyiDiscrConst_def]
  have hcW : (T.wronskianConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (wronskianConst_pos h))
  have hnorm : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  have hnum :
      (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        ((-1 : ℚ) ^ T.k₁ * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2) ^ T.d *
        (T.belyiQ.eval 0) ^ (T.e₁ - 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hcW)
          (pow_ne_zero _ hnorm))))
      (pow_ne_zero _ (eval_zero_belyiQ_ne_zero h))
  exact div_ne_zero hnum
    (mul_ne_zero (resultant_belyiP_belyiQ_ne_zero h) (belyiLeadCoeff_ne_zero h))

section DomainAlgebra

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K]

lemma natDegree_belyiP_map {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    (T.belyiP.map (algebraMap ℚ K)).natDegree = T.d := by
  rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_belyiP h]

lemma natDegree_belyiQ_map {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    (T.belyiQ.map (algebraMap ℚ K)).natDegree = T.k₃ := by
  rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_belyiQ h]

lemma natDegree_C_mul_belyiQ_map_lt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (t : K) :
    (C t * T.belyiQ.map (algebraMap ℚ K)).natDegree < T.d := by
  have hk3_lt : T.k₃ < T.d := by
    have := h.one_le_e₃; have := h.e₃_le_d; rw [k₃_def]; omega
  exact (natDegree_C_mul_le t _).trans_lt (by rw [natDegree_belyiQ_map h]; exact hk3_lt)

/-- For any parameter $t$ in an integral domain $\mathbb{Q}$-algebra $K$, the specialized Belyi
pencil $P(X) - t Q(X)$ has exact degree $d$. -/
@[simp] lemma natDegree_belyiP_sub_C_mul_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).natDegree = T.d := by
  rw [natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_belyiP_map h]; exact natDegree_C_mul_belyiQ_map_lt h t),
    natDegree_belyiP_map h]

/-- For any parameter $t$ in an integral domain $\mathbb{Q}$-algebra $K$, the leading coefficient of
$P(X) - t Q(X)$ equals the image of $\ell(P)$ in $K$. -/
@[simp] lemma leadingCoeff_belyiP_sub_C_mul_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).leadingCoeff =
      algebraMap ℚ K T.belyiLeadCoeff := by
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree
      (by rw [natDegree_belyiP_map h]; exact natDegree_C_mul_belyiQ_map_lt h t)),
    leadingCoeff_map_of_injective (algebraMap ℚ K).injective, belyiLeadCoeff_def]

omit [IsDomain K] in
lemma eval_zero_belyiP_sub_C_mul_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).eval 0 =
      -(t * algebraMap ℚ K (T.belyiQ.eval 0)) := by
  rw [eval_sub, eval_mul, eval_C, ← map_zero (algebraMap ℚ K), eval_map_apply, eval_map_apply,
    eval_zero_belyiP h, map_zero, zero_sub]

omit [IsDomain K] in
lemma eval_one_belyiP_sub_C_mul_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).eval 1 = 1 - t := by
  rw [eval_sub, eval_mul, eval_C, ← map_one (algebraMap ℚ K), eval_map_apply, eval_map_apply,
    eval_one_belyiP h, eval_one_belyiQ h, map_one, mul_one]

/-- Closed-form discriminant formula for a normalized dynamical Belyi map: over any integral domain
$\mathbb{Q}$-algebra $K$ and any $t \in K$,
$\Delta(P(X) - t Q(X)) = a(T)\, t^{e_1 - 1} (1 - t)^{e_2 - 1}$. -/
theorem discr_belyiP_sub_C_mul_belyiQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).discr =
      algebraMap ℚ K T.belyiDiscrConst * t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by
  set φ := algebraMap ℚ K
  set P : K[X] := T.belyiP.map φ
  set Q : K[X] := T.belyiQ.map φ
  set F : K[X] := P - C t * Q
  have hF_deg : F.natDegree = T.d := natDegree_belyiP_sub_C_mul_belyiQ h t
  have hQ_deg : Q.natDegree = T.k₃ := natDegree_belyiQ_map h
  have hF_pos : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (by rw [hF_deg]; exact h.one_le_d)
  have hF'_deg : (derivative F).natDegree ≤ T.d - 1 := by
    rw [← hF_deg]; exact natDegree_derivative_le F
  have hdeg_sum : T.k₃ + (T.d - 1) = (T.e₁ - 1) + (T.e₂ - 1) := by
    have := h.one_le_d; have := h.one_le_e₁; have := h.one_le_e₂; have := h.e₃_le_d
    have := h.two_mul_d_add_one; rw [k₃_def]; omega
  -- Key differential identity: `Q * F' = -W(P, Q) + F * Q'`.
  have hdiff : Q * derivative F = -wronskian P Q + F * derivative Q := by
    have hF' : derivative F = derivative P - C t * derivative Q := by
      simp [F, derivative_sub]
    rw [hF', wronskian]
    simp only [F]
    ring
  -- Compute the LHS resultant `Res_{d, k₃ + (d - 1)}(F, Q * F')`.
  have hlhs : resultant F (Q * derivative F) T.d (T.k₃ + (T.d - 1)) =
      (-1 : K) ^ (T.d * (T.d - 1) / 2) *
        φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * F.discr := by
    rw [resultant_mul_right_of_natDegree_le F Q (derivative F) hF_deg.le hQ_deg.le hF'_deg]
    have hresFQ : resultant F Q T.d T.k₃ = φ (resultant T.belyiP T.belyiQ T.d T.k₃) := by
      have hk3_le : T.k₃ ≤ T.d := by rw [k₃_def]; exact Nat.sub_le _ _
      rw [show F = P + Q * (-C t) by simp only [F]; ring,
        resultant_add_mul_left P Q (-C t) T.d T.k₃ (by simpa using hk3_le) hQ_deg.le,
        resultant_map_map]
    have hresFF' : resultant F (derivative F) T.d (T.d - 1) =
        (-1 : K) ^ (T.d * (T.d - 1) / 2) * φ T.belyiLeadCoeff * F.discr := by
      rw [← hF_deg, resultant_deriv hF_pos, hF_deg, leadingCoeff_belyiP_sub_C_mul_belyiQ h t]
    rw [hresFQ, hresFF', map_mul]; ring
  -- Drop the `F * Q'` term in the RHS resultant.
  have hdrop : resultant F (-wronskian P Q + F * derivative Q) T.d (T.k₃ + (T.d - 1)) =
      resultant F (-wronskian P Q) T.d (T.k₃ + (T.d - 1)) := by
    rcases eq_or_ne T.k₃ 0 with hk3 | hk3
    · have hQ'0 : derivative Q = 0 := by
        rw [eq_C_of_natDegree_eq_zero (hQ_deg.trans hk3), derivative_C]
      rw [hQ'0, mul_zero, add_zero]
    · have hQ'_deg : (derivative Q).natDegree + T.d ≤ T.k₃ + (T.d - 1) := by
        have h1 : (derivative Q).natDegree ≤ T.k₃ - 1 := by
          rw [← hQ_deg]; exact natDegree_derivative_le Q
        have := h.one_le_d; omega
      exact resultant_add_mul_right F (-wronskian P Q) (derivative Q) T.d (T.k₃ + (T.d - 1))
        hQ'_deg hF_deg.le
  -- Express `-W(P, Q)` explicitly via `wronskian_belyiP_belyiQ`.
  set cW : ℚ := (-1 : ℚ) ^ T.k₁ * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2
  have hnegW : -wronskian P Q = C (φ cW) * (X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1)) := by
    have hWmap : wronskian P Q = (wronskian T.belyiP T.belyiQ).map φ := by
      simp [wronskian, P, Q, derivative_map, Polynomial.map_sub, Polynomial.map_mul]
    rw [hWmap, wronskian_belyiP_belyiQ h, Polynomial.map_mul, Polynomial.map_mul, map_C,
      Polynomial.map_pow, map_X, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one]
    have hnegC : -(φ ((-1 : ℚ) ^ (T.k₁ + 1) * (T.wronskianConst : ℚ) /
        (T.belyiNormConst : ℚ) ^ 2)) = φ cW := by
      rw [← map_neg]; congr 1; simp only [cW, pow_succ]; ring
    rw [← neg_mul, ← neg_mul, ← C_neg, hnegC, mul_assoc]
  -- Evaluate the RHS resultant `Res_{d, (e₁-1)+(e₂-1)}(F, -W(P, Q))`.
  have hrhs : resultant F (-wronskian P Q) T.d (T.k₃ + (T.d - 1)) =
      (-1 : K) ^ ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        φ (cW ^ T.d * (T.belyiQ.eval 0) ^ (T.e₁ - 1)) *
        t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by
    have hdeg_e2 : ((X - 1 : K[X]) ^ (T.e₂ - 1)).natDegree ≤ T.e₂ - 1 := by
      rw [← C_1]
      exact natDegree_pow_le.trans
        (by simpa using Nat.mul_le_mul_left (T.e₂ - 1) (natDegree_X_sub_C_le (1 : K)))
    rw [hdeg_sum, hnegW, resultant_C_mul_right,
      resultant_mul_right_of_natDegree_le F (X ^ (T.e₁ - 1)) ((X - 1) ^ (T.e₂ - 1))
        hF_deg.le (natDegree_X_pow_le _) hdeg_e2,
      resultant_X_pow_right F T.d (T.e₁ - 1) hF_deg.le,
      show (X - 1 : K[X]) = X - C (1 : K) by rw [C_1],
      resultant_X_sub_C_pow_right F (1 : K) T.d (T.e₂ - 1) hF_deg.le,
      coeff_zero_eq_eval_zero, eval_zero_belyiP_sub_C_mul_belyiQ h t,
      eval_one_belyiP_sub_C_mul_belyiQ h t, map_mul, map_pow, map_pow]
    have hneg_pow : (-(t * φ (T.belyiQ.eval 0))) ^ (T.e₁ - 1) =
        (-1 : K) ^ (T.e₁ - 1) * (φ (T.belyiQ.eval 0)) ^ (T.e₁ - 1) * t ^ (T.e₁ - 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
    rw [hneg_pow, pow_add, show (T.d + 1) * (T.e₁ - 1) = T.d * (T.e₁ - 1) + (T.e₁ - 1) by ring,
      pow_add]
    ring
  -- Equate LHS and RHS, then cancel the nonzero factor `(-1)^(d(d-1)/2) * φ(Res(P,Q) * ℓ(P))`.
  have heq : (-1 : K) ^ (T.d * (T.d - 1) / 2) *
      φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * F.discr =
      (-1 : K) ^ ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        φ (cW ^ T.d * (T.belyiQ.eval 0) ^ (T.e₁ - 1)) *
        t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by
    rw [← hlhs, hdiff, hdrop, hrhs]
  have hden_ne : φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr
      (mul_ne_zero (resultant_belyiP_belyiQ_ne_zero h) (belyiLeadCoeff_ne_zero h))
  have hsign_sq : ((-1 : K) ^ (T.d * (T.d - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hconst_mul :
      φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * φ T.belyiDiscrConst =
      (-1 : K) ^ (T.d * (T.d - 1) / 2) *
        (-1 : K) ^ ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        φ (cW ^ T.d * (T.belyiQ.eval 0) ^ (T.e₁ - 1)) := by
    rw [← map_mul, belyiDiscrConst_def,
      mul_div_cancel₀ _
        (mul_ne_zero (resultant_belyiP_belyiQ_ne_zero h) (belyiLeadCoeff_ne_zero h)),
      map_mul, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_pow,
      pow_add, pow_add]
    ring
  apply mul_left_cancel₀ hden_ne
  calc φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * F.discr
      = ((-1 : K) ^ (T.d * (T.d - 1) / 2)) ^ 2 *
          (φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * F.discr) := by
        rw [hsign_sq, one_mul]
    _ = (-1 : K) ^ (T.d * (T.d - 1) / 2) *
          ((-1 : K) ^ (T.d * (T.d - 1) / 2) *
            φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) * F.discr) := by ring
    _ = (-1 : K) ^ (T.d * (T.d - 1) / 2) *
          ((-1 : K) ^ ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
            φ (cW ^ T.d * (T.belyiQ.eval 0) ^ (T.e₁ - 1)) *
            t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1)) := by rw [heq]
    _ = ((-1 : K) ^ (T.d * (T.d - 1) / 2) *
          (-1 : K) ^ ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
            φ (cW ^ T.d * (T.belyiQ.eval 0) ^ (T.e₁ - 1))) *
          t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by ring
    _ = φ (resultant T.belyiP T.belyiQ T.d T.k₃ * T.belyiLeadCoeff) *
          (φ T.belyiDiscrConst * t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1)) := by
        rw [← hconst_mul]; ring

/-- Specialization of `BelyiType.discr_belyiP_sub_C_mul_belyiQ` to $\mathbb{Q}[X]$ itself. -/
theorem discr_belyiP_sub_C_mul_belyiQ_rat {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (t : ℚ) :
    (T.belyiP - C t * T.belyiQ).discr =
      T.belyiDiscrConst * t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by
  simpa using discr_belyiP_sub_C_mul_belyiQ (K := ℚ) h t

/-- Explicit evaluation of `BelyiType.belyiDiscrConst` in the polynomial case $e_3 = d$. -/
theorem belyiDiscrConst_of_e₃_eq_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (he₃ : T.e₃ = T.d) :
    T.belyiDiscrConst =
      (-1 : ℚ) ^ ((T.d - 1) * (T.d - 2) / 2 + (T.e₂ - 1)) *
        (T.d : ℚ) ^ T.d * T.belyiLeadCoeff ^ (T.d - 1) := by
  have hk3 : T.k₃ = 0 := by rw [k₃_def, he₃, Nat.sub_self]
  have hQ1 : T.belyiQ = 1 := belyiQ_of_e₃_eq_d h he₃
  have hnorm1 : T.belyiNormConst = 1 := belyiNormConst_of_e₃_eq_d h he₃
  have hres1 : resultant T.belyiP T.belyiQ T.d T.k₃ = 1 := by
    rw [hQ1, hk3, ← C_1, resultant_C_zero_right, one_pow]
  have hcW : (-1 : ℚ) ^ T.k₁ * (T.wronskianConst : ℚ) / (T.belyiNormConst : ℚ) ^ 2 =
      (T.d : ℚ) * T.belyiLeadCoeff := by
    rw [wronskianConst_def, he₃, hk3, Nat.choose_zero_right, mul_one, hnorm1,
      belyiLeadCoeff_eq h, he₃, hnorm1]
    push_cast; ring
  have hsign : (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) =
      (-1 : ℚ) ^ ((T.d - 1) * (T.d - 2) / 2 + (T.e₂ - 1)) := by
    have hd1 := h.one_le_d
    have he1 := h.one_le_e₁
    have he2 := h.one_le_e₂
    have hsum : (T.e₁ - 1) + (T.e₂ - 1) = T.d - 1 := by
      have := h.two_mul_d_add_one; omega
    have htri : T.d * (T.d - 1) / 2 = (T.d - 1) * (T.d - 2) / 2 + (T.d - 1) := by
      rcases eq_or_ne T.d 1 with hd_eq | hd_ne
      · simp [hd_eq]
      · have h2 : 2 ≤ T.d := by omega
        have hmul : T.d * (T.d - 1) = (T.d - 1) * (T.d - 2) + 2 * (T.d - 1) := by
          zify [hd1, h2]; ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have heven : Even ((T.d + 2) * (T.d - 1)) := by
      rcases Nat.even_or_odd T.d with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(m + 1) * (m + m - 1), ?_⟩; rw [hm]; ring
      · refine ⟨(2 * m + 3) * m, ?_⟩; rw [hm]; simp only [Nat.add_sub_cancel]; ring
    have hexp : T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1) + (T.e₂ - 1) =
        (T.d - 1) * (T.d - 2) / 2 + (T.d + 2) * (T.d - 1) := by
      have hlin : (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1) + (T.e₂ - 1) =
          (T.d + 1) * (T.d - 1) := by
        calc (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1) + (T.e₂ - 1)
            = (T.d + 1) * ((T.e₁ - 1) + (T.e₂ - 1)) := by ring
          _ = (T.d + 1) * (T.d - 1) := by rw [hsum]
      calc T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1) + (T.e₂ - 1)
          = ((T.d - 1) * (T.d - 2) / 2 + (T.d - 1)) +
              ((T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1) + (T.e₂ - 1)) := by rw [htri]; ring
        _ = ((T.d - 1) * (T.d - 2) / 2 + (T.d - 1)) + (T.d + 1) * (T.d - 1) := by rw [hlin]
        _ = (T.d - 1) * (T.d - 2) / 2 + (T.d + 2) * (T.d - 1) := by ring
    have hmul_eq : (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
        (-1 : ℚ) ^ (T.e₂ - 1) = (-1 : ℚ) ^ ((T.d - 1) * (T.d - 2) / 2) := by
      rw [← pow_add, hexp, pow_add, heven.neg_one_pow, mul_one]
    calc (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1))
        = (-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
            ((-1 : ℚ) ^ (T.e₂ - 1) * (-1 : ℚ) ^ (T.e₂ - 1)) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = ((-1 : ℚ) ^ (T.d * (T.d - 1) / 2 + (T.d + 1) * (T.e₁ - 1) + T.d * (T.e₂ - 1)) *
            (-1 : ℚ) ^ (T.e₂ - 1)) * (-1 : ℚ) ^ (T.e₂ - 1) := by ring
      _ = (-1 : ℚ) ^ ((T.d - 1) * (T.d - 2) / 2 + (T.e₂ - 1)) := by rw [hmul_eq, pow_add]
  have hpow : T.belyiLeadCoeff ^ T.d / T.belyiLeadCoeff = T.belyiLeadCoeff ^ (T.d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h.one_le_d, pow_succ]
    exact mul_div_cancel_right₀ _ (belyiLeadCoeff_ne_zero h)
  rw [belyiDiscrConst_def, hcW, hres1, hQ1, eval_one, one_pow, mul_one, one_mul, hsign, mul_pow,
    mul_assoc, mul_div_assoc, mul_div_assoc, hpow]

/-- Polynomial dynamical Belyi discriminant formula: when $e_3 = d$,
$\Delta(f(X) - t) = (-1)^{(d-1)(d-2)/2} d^d \ell(f)^{d-1} t^{e_1 - 1} (t - 1)^{e_2 - 1}$ over any
integral domain $\mathbb{Q}$-algebra $K$. -/
theorem discr_belyiP_sub_C {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d)
    (t : K) :
    (T.belyiP.map (algebraMap ℚ K) - C t).discr =
      (-1 : K) ^ ((T.d - 1) * (T.d - 2) / 2) * (T.d : K) ^ T.d *
        (algebraMap ℚ K T.belyiLeadCoeff) ^ (T.d - 1) *
        t ^ (T.e₁ - 1) * (t - 1) ^ (T.e₂ - 1) := by
  have hmain := discr_belyiP_sub_C_mul_belyiQ (K := K) h t
  rw [belyiQ_of_e₃_eq_d h he₃, Polynomial.map_one, mul_one, belyiDiscrConst_of_e₃_eq_d h he₃,
    map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, map_pow, pow_add] at hmain
  have hflip : (1 - t : K) ^ (T.e₂ - 1) = (-1 : K) ^ (T.e₂ - 1) * (t - 1) ^ (T.e₂ - 1) := by
    rw [show (1 - t : K) = (-1 : K) * (t - 1) by ring, mul_pow]
  rw [hmain, hflip]
  have hsq : (-1 : K) ^ (T.e₂ - 1) * (-1 : K) ^ (T.e₂ - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : K) ^ ((T.d - 1) * (T.d - 2) / 2) * (-1 : K) ^ (T.e₂ - 1) * (T.d : K) ^ T.d *
        algebraMap ℚ K T.belyiLeadCoeff ^ (T.d - 1) * t ^ (T.e₁ - 1) *
        ((-1 : K) ^ (T.e₂ - 1) * (t - 1) ^ (T.e₂ - 1))
      = ((-1 : K) ^ (T.e₂ - 1) * (-1 : K) ^ (T.e₂ - 1)) *
          ((-1 : K) ^ ((T.d - 1) * (T.d - 2) / 2) * (T.d : K) ^ T.d *
            algebraMap ℚ K T.belyiLeadCoeff ^ (T.d - 1) * t ^ (T.e₁ - 1) *
            (t - 1) ^ (T.e₂ - 1)) := by ring
    _ = _ := by rw [hsq, one_mul]

/-- Specialization of `BelyiType.discr_belyiP_sub_C` to $\mathbb{Q}[X]$ itself. -/
theorem discr_belyiP_sub_C_rat {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d)
    (t : ℚ) :
    (T.belyiP - C t).discr =
      (-1 : ℚ) ^ ((T.d - 1) * (T.d - 2) / 2) * (T.d : ℚ) ^ T.d *
        T.belyiLeadCoeff ^ (T.d - 1) * t ^ (T.e₁ - 1) * (t - 1) ^ (T.e₂ - 1) := by
  simpa using discr_belyiP_sub_C (K := ℚ) h he₃ t

/-- Discriminant formula for the primitive integer model $(P_{\mathbb{Z}}, Q_{\mathbb{Z}})$ mapped
into any integral domain $\mathbb{Q}$-algebra $K$. -/
theorem discr_belyiPInt_sub_C_mul_belyiQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (t : K) :
    (T.belyiPInt.map (algebraMap ℤ K) - C t * T.belyiQInt.map (algebraMap ℤ K)).discr =
      (T.belyiDenom : K) ^ (2 * T.d - 2) * algebraMap ℚ K T.belyiDiscrConst *
        t ^ (T.e₁ - 1) * (1 - t) ^ (T.e₂ - 1) := by
  have hcomp : algebraMap ℤ K = (algebraMap ℚ K).comp (Int.castRingHom ℚ) := by
    ext; simp
  have hP : T.belyiPInt.map (algebraMap ℤ K) =
      C (T.belyiDenom : K) * T.belyiP.map (algebraMap ℚ K) := by
    rw [hcomp, ← Polynomial.map_map, map_belyiPInt h, Polynomial.map_mul, map_C, map_natCast]
  have hQ : T.belyiQInt.map (algebraMap ℤ K) =
      C (T.belyiDenom : K) * T.belyiQ.map (algebraMap ℚ K) := by
    rw [hcomp, ← Polynomial.map_map, map_belyiQInt h, Polynomial.map_mul, map_C, map_natCast]
  have hden_ne : (T.belyiDenom : K) ≠ 0 := by
    rw [show (T.belyiDenom : K) = algebraMap ℚ K (T.belyiDenom : ℚ) by simp]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h)))
  rw [hP, hQ, show C (T.belyiDenom : K) * T.belyiP.map (algebraMap ℚ K) -
      C t * (C (T.belyiDenom : K) * T.belyiQ.map (algebraMap ℚ K)) =
      C (T.belyiDenom : K) *
        (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)) by ring,
    TauCeti.discr_C_mul _ hden_ne, natDegree_belyiP_sub_C_mul_belyiQ h t,
    discr_belyiP_sub_C_mul_belyiQ h t]
  ring

end DomainAlgebra

end DiscriminantFormula

section ProductDiscriminant

/-- Rational constant $u(T)$ in the root-product discriminant identity
$\Delta(P - t Q) \prod_{i=1}^d \Delta(P - r_i Q) = u(T)\,(1 - t)^{2(e_2 - 1)} t^{2(e_1 - 1)}$. -/
noncomputable def belyiProductDiscrConst (T : BelyiType) : ℚ :=
  (-1 : ℚ) ^ ((T.d + 1) * (T.e₁ - 1)) * T.belyiDiscrConst ^ (T.d + 1) *
    (T.belyiQ.eval 0) ^ (T.e₁ - 1) * (T.belyiP.eval 1) ^ (T.e₂ - 1) /
    T.belyiLeadCoeff ^ (T.e₁ + T.e₂ - 2)

lemma belyiProductDiscrConst_def (T : BelyiType) :
    T.belyiProductDiscrConst =
      (-1 : ℚ) ^ ((T.d + 1) * (T.e₁ - 1)) * T.belyiDiscrConst ^ (T.d + 1) *
        (T.belyiQ.eval 0) ^ (T.e₁ - 1) * (T.belyiP.eval 1) ^ (T.e₂ - 1) /
        T.belyiLeadCoeff ^ (T.e₁ + T.e₂ - 2) := by rfl

lemma belyiProductDiscrConst_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiProductDiscrConst ≠ 0 := by
  rw [belyiProductDiscrConst_def, eval_one_belyiP h, one_pow, mul_one]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (belyiDiscrConst_ne_zero h)))
      (pow_ne_zero _ (eval_zero_belyiQ_ne_zero h)))
    (pow_ne_zero _ (belyiLeadCoeff_ne_zero h))

section RootProductField

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Vieta product of the roots of $P(X) - t Q(X)$: if
$P(X) - t Q(X) = \ell(P) \prod_{i=1}^d (X - r_i)$, then
$\prod_{i=1}^d r_i = (-1)^{d+1} \frac{Q(0)}{\ell(P)} t$. -/
lemma prod_roots_eq_of_belyi_sub_C_mul_eq_prod {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {t : K} {r : Fin T.d → K}
    (hsplit : T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K) =
      C (algebraMap ℚ K T.belyiLeadCoeff) * ∏ i : Fin T.d, (X - C (r i))) :
    ∏ i : Fin T.d, r i =
      (-1 : K) ^ (T.d + 1) * algebraMap ℚ K (T.belyiQ.eval 0 / T.belyiLeadCoeff) * t := by
  have hev := congrArg (eval (0 : K)) hsplit
  rw [eval_zero_belyiP_sub_C_mul_belyiQ h t, eval_mul, eval_C, eval_prod] at hev
  simp only [eval_sub, eval_X, eval_C, zero_sub] at hev
  have hprod_neg : (∏ i : Fin T.d, -r i) = (-1 : K) ^ T.d * ∏ i : Fin T.d, r i := by
    calc (∏ i : Fin T.d, -r i)
        = ∏ i : Fin T.d, (-1 : K) * r i := Finset.prod_congr rfl fun _ _ ↦ neg_eq_neg_one_mul _
      _ = (-1 : K) ^ T.d * ∏ i : Fin T.d, r i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_neg] at hev
  have hlead_ne : algebraMap ℚ K T.belyiLeadCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (belyiLeadCoeff_ne_zero h)
  have hsign_ne : (-1 : K) ^ T.d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign_sq : (-1 : K) ^ T.d * (-1 : K) ^ T.d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  apply mul_left_cancel₀ (mul_ne_zero hlead_ne hsign_ne)
  rw [mul_assoc, ← hev, map_div₀]
  field_simp [hlead_ne]
  rw [pow_succ]
  calc -(t * algebraMap ℚ K (T.belyiQ.eval 0))
      = -(t * algebraMap ℚ K (T.belyiQ.eval 0)) * ((-1 : K) ^ T.d * (-1 : K) ^ T.d) := by
        rw [hsign_sq, mul_one]
    _ = _ := by ring

/-- Vieta product of $1 - r_i$ for the roots of $P(X) - t Q(X)$: if
$P(X) - t Q(X) = \ell(P) \prod_{i=1}^d (X - r_i)$, then
$\prod_{i=1}^d (1 - r_i) = \frac{P(1)}{\ell(P)} (1 - t)$. -/
lemma prod_one_sub_roots_eq_of_belyi_sub_C_mul_eq_prod {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {t : K} {r : Fin T.d → K}
    (hsplit : T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K) =
      C (algebraMap ℚ K T.belyiLeadCoeff) * ∏ i : Fin T.d, (X - C (r i))) :
    ∏ i : Fin T.d, (1 - r i) =
      algebraMap ℚ K (T.belyiP.eval 1 / T.belyiLeadCoeff) * (1 - t) := by
  have hev := congrArg (eval (1 : K)) hsplit
  rw [eval_one_belyiP_sub_C_mul_belyiQ h t, eval_mul, eval_C, eval_prod] at hev
  simp only [eval_sub, eval_X, eval_C] at hev
  have hlead_ne : algebraMap ℚ K T.belyiLeadCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (belyiLeadCoeff_ne_zero h)
  apply mul_left_cancel₀ hlead_ne
  rw [← hev, eval_one_belyiP h, map_div₀, map_one]
  field_simp [hlead_ne]

/-- Product discriminant identity: if $P(X) - t Q(X) = \ell(P) \prod_{i=1}^d (X - r_i)$ over a
field $K / \mathbb{Q}$, then
$\Delta(P - t Q) \prod_{i=1}^d \Delta(P - r_i Q) =
u(T)\, (1 - t)^{2(e_2 - 1)} t^{2(e_1 - 1)}$. -/
theorem discr_mul_prod_discr_roots {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {t : K} {r : Fin T.d → K}
    (hsplit : T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K) =
      C (algebraMap ℚ K T.belyiLeadCoeff) * ∏ i : Fin T.d, (X - C (r i))) :
    (T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).discr *
        ∏ i : Fin T.d,
          (T.belyiP.map (algebraMap ℚ K) - C (r i) * T.belyiQ.map (algebraMap ℚ K)).discr =
      algebraMap ℚ K T.belyiProductDiscrConst *
        (1 - t) ^ (2 * (T.e₂ - 1)) * t ^ (2 * (T.e₁ - 1)) := by
  have hlead_ne : algebraMap ℚ K T.belyiLeadCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (belyiLeadCoeff_ne_zero h)
  have hsum_exp : (T.e₁ - 1) + (T.e₂ - 1) = T.e₁ + T.e₂ - 2 := by
    have := h.one_le_e₁; have := h.one_le_e₂; omega
  rw [discr_belyiP_sub_C_mul_belyiQ h t]
  simp_rw [discr_belyiP_sub_C_mul_belyiQ h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, Finset.prod_pow,
    prod_roots_eq_of_belyi_sub_C_mul_eq_prod h hsplit,
    prod_one_sub_roots_eq_of_belyi_sub_C_mul_eq_prod h hsplit,
    belyiProductDiscrConst_def]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one]
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, ← hsum_exp, pow_add]
  have h2e1 : 2 * (T.e₁ - 1) = (T.e₁ - 1) + (T.e₁ - 1) := by ring
  have h2e2 : 2 * (T.e₂ - 1) = (T.e₂ - 1) + (T.e₂ - 1) := by ring
  rw [h2e1, h2e2, pow_add, pow_add, pow_succ]
  field_simp [hlead_ne]
  rw [pow_add]; ring

/-- Whenever `T.belyiProductDiscrConst` is a square in $\mathbb{Q}$, the product discriminant
$\Delta(P - t Q) \prod_{i=1}^d \Delta(P - r_i Q)$ is a square in $K$. -/
theorem isSquare_discr_mul_prod_discr_roots_of_isSquare {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (hsq : IsSquare T.belyiProductDiscrConst)
    {t : K} {r : Fin T.d → K}
    (hsplit : T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K) =
      C (algebraMap ℚ K T.belyiLeadCoeff) * ∏ i : Fin T.d, (X - C (r i))) :
    IsSquare ((T.belyiP.map (algebraMap ℚ K) - C t * T.belyiQ.map (algebraMap ℚ K)).discr *
      ∏ i : Fin T.d,
        (T.belyiP.map (algebraMap ℚ K) - C (r i) * T.belyiQ.map (algebraMap ℚ K)).discr) := by
  rw [discr_mul_prod_discr_roots h hsplit]
  rcases hsq with ⟨u, hu⟩
  refine ⟨algebraMap ℚ K u * (1 - t) ^ (T.e₂ - 1) * t ^ (T.e₁ - 1), ?_⟩
  rw [hu, map_mul, mul_comm 2 (T.e₂ - 1), mul_comm 2 (T.e₁ - 1), pow_mul, pow_mul]
  ring

end RootProductField

/-- For every odd-degree polynomial Belyi type ($e_3 = d$, $d$ odd), the product discriminant
constant $u(T)$ is a square in $\mathbb{Q}$. -/
theorem isSquare_belyiProductDiscrConst_of_e₃_eq_d_of_odd {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d) (hodd : Odd T.d) :
    IsSquare T.belyiProductDiscrConst := by
  rcases hodd with ⟨m, hm⟩
  have hsum : T.e₁ + T.e₂ - 2 = 2 * m := by
    have := h.two_mul_d_add_one; have := h.one_le_e₁; have := h.one_le_e₂; omega
  have heven : Even ((T.d + 1) * (T.e₁ - 1)) := by
    refine ⟨(m + 1) * (T.e₁ - 1), ?_⟩; rw [hm]; ring
  rw [belyiProductDiscrConst_def, heven.neg_one_pow, one_mul, belyiQ_of_e₃_eq_d h he₃, eval_one,
    one_pow, mul_one, eval_one_belyiP h, one_pow, mul_one, hsum, hm,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  refine ⟨T.belyiDiscrConst ^ (m + 1) / T.belyiLeadCoeff ^ m, ?_⟩
  rw [mul_comm, ← sq, div_pow, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2, mul_comm m 2]

/-- For every odd-degree symmetric Belyi type $(d; d - k, 2k + 1, d - k)$, the product discriminant
constant $u(T)$ is a square in $\mathbb{Q}$. -/
theorem isSquare_belyiProductDiscrConst_symmetricFamilyType_of_odd {d k : ℕ}
    (hd : 1 ≤ d) (hkd : 2 * k ≤ d - 1) (hodd : Odd d) :
    IsSquare (symmetricFamilyType d k).belyiProductDiscrConst := by
  have h := isGenusZeroSingleCycle_symmetricFamilyType hd hkd
  rcases hodd with ⟨m, hm⟩
  have heven : Even (((symmetricFamilyType d k).d + 1) * ((symmetricFamilyType d k).e₁ - 1)) := by
    refine ⟨(m + 1) * ((symmetricFamilyType d k).e₁ - 1), ?_⟩
    simp only [symmetricFamilyType_def]; rw [hm]; ring
  have hQ0 : (symmetricFamilyType d k).belyiQ.eval 0 = (symmetricFamilyType d k).belyiLeadCoeff :=
    eval_zero_belyiQ_symmetricFamilyType_eq_leadCoeff hd hkd
  have hlead_ne : (symmetricFamilyType d k).belyiLeadCoeff ≠ 0 := belyiLeadCoeff_ne_zero h
  have hsub_exp : (symmetricFamilyType d k).e₁ + (symmetricFamilyType d k).e₂ - 2 =
      ((symmetricFamilyType d k).e₁ - 1) + 2 * k := by
    simp only [symmetricFamilyType_def]; omega
  rw [belyiProductDiscrConst_def, heven.neg_one_pow, one_mul, eval_one_belyiP h, one_pow, mul_one,
    hQ0, hsub_exp, show (symmetricFamilyType d k).d + 1 = 2 * (m + 1) by
      simp only [symmetricFamilyType_def]; omega, pow_add]
  have hsimp : (symmetricFamilyType d k).belyiDiscrConst ^ (2 * (m + 1)) *
      (symmetricFamilyType d k).belyiLeadCoeff ^ ((symmetricFamilyType d k).e₁ - 1) /
      ((symmetricFamilyType d k).belyiLeadCoeff ^ ((symmetricFamilyType d k).e₁ - 1) *
        (symmetricFamilyType d k).belyiLeadCoeff ^ (2 * k)) =
      (symmetricFamilyType d k).belyiDiscrConst ^ (2 * (m + 1)) /
        (symmetricFamilyType d k).belyiLeadCoeff ^ (2 * k) := by
    field_simp [hlead_ne]
  rw [hsimp]
  refine ⟨(symmetricFamilyType d k).belyiDiscrConst ^ (m + 1) /
    (symmetricFamilyType d k).belyiLeadCoeff ^ k, ?_⟩
  rw [← sq, div_pow, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2, mul_comm k 2]

end ProductDiscriminant

section IteratesAndSpecialization

/-- Numerator polynomial $P_n \in \mathbb{Q}[X]$ of the $n$-th dehomogenized rational iterate of
`(T.belyiP, T.belyiQ)`. -/
noncomputable def iterP (T : BelyiType) (n : ℕ) : ℚ[X] :=
  Polynomial.iterateP T.d T.belyiP T.belyiQ n

/-- Denominator polynomial $Q_n \in \mathbb{Q}[X]$ of the $n$-th dehomogenized rational iterate of
`(T.belyiP, T.belyiQ)`. -/
noncomputable def iterQ (T : BelyiType) (n : ℕ) : ℚ[X] :=
  Polynomial.iterateQ T.d T.belyiP T.belyiQ n

@[simp] lemma iterP_zero (T : BelyiType) : T.iterP 0 = X := by rfl

@[simp] lemma iterQ_zero (T : BelyiType) : T.iterQ 0 = 1 := by rfl

lemma iterP_one {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.iterP 1 = T.belyiP :=
  Polynomial.iterateP_one (natDegree_belyiP h).le T.belyiQ

lemma iterQ_one {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.iterQ 1 = T.belyiQ :=
  Polynomial.iterateQ_one T.belyiP (by rw [natDegree_belyiQ h, k₃_def]; exact Nat.sub_le _ _)

lemma iterP_succ (T : BelyiType) (n : ℕ) :
    T.iterP (n + 1) = homComp T.d T.belyiP (T.iterP n) (T.iterQ n) := by rfl

lemma iterQ_succ (T : BelyiType) (n : ℕ) :
    T.iterQ (n + 1) = homComp T.d T.belyiQ (T.iterP n) (T.iterQ n) := by rfl

/-- For every $n \in \mathbb{N}$, the $n$-th iterate pair `(T.iterP n, T.iterQ n)` is a coprime
rational map pair of formal degree $d^n$ over $\mathbb{Q}$. -/
theorem isRationalMapPair_iterP_iterQ {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    IsRationalMapPair (T.d ^ n) (T.iterP n) (T.iterQ n) :=
  (isRationalMapPair_belyiP_belyiQ h).iterate n

/-- Evaluating `(T.iterP n, T.iterQ n)` on $\mathbb{P}^1(L)$ agrees with the $n$-fold iterate of
the normalized Belyi map on $\mathbb{P}^1(L)$. -/
theorem evalP1_iterP_iterQ (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (n : ℕ) (z : P1 L) :
    evalP1 L (T.d ^ n) (T.iterP n) (T.iterQ n) z =
      (evalP1 L T.d T.belyiP T.belyiQ)^[n] z :=
  evalP1_iterate (isRationalMapPair_belyiP_belyiQ h) n z

@[simp] lemma evalP1_iter_zero (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (evalP1 L T.d T.belyiP T.belyiQ)^[n] (P1.finite 0) = P1.finite 0 :=
  Function.IsFixedPt.iterate (evalP1_belyi_zero L h) n

@[simp] lemma evalP1_iter_one (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (evalP1 L T.d T.belyiP T.belyiQ)^[n] (P1.finite 1) = P1.finite 1 :=
  Function.IsFixedPt.iterate (evalP1_belyi_one L h) n

@[simp] lemma evalP1_iter_infty (L : Type*) [Field L] [Algebra ℚ L] {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (evalP1 L T.d T.belyiP T.belyiQ)^[n] P1.infty = P1.infty :=
  Function.IsFixedPt.iterate (evalP1_belyi_infty L h) n

/-- For every $n \in \mathbb{N}$, the $n$-th iterate numerator `T.iterP n` has exact degree
$d^n$. -/
theorem natDegree_iterP {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterP n).natDegree = T.d ^ n :=
  (isRationalMapPair_belyiP_belyiQ h).natDegree_iterateP_of_iterate_infty_ne_zero (by
    rw [evalP1_iter_infty ℚ h n]; exact P1.infty_ne_finite 0)

/-- For every $n \in \mathbb{N}$, the $n$-th iterate denominator `T.iterQ n` has degree strictly
less than $d^n$. -/
theorem natDegree_iterQ_lt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterQ n).natDegree < T.d ^ n := by
  have hle : (T.iterQ n).natDegree ≤ T.d ^ n :=
    (isRationalMapPair_iterP_iterQ h n).natDegree_right_le
  have hpos : 0 < T.d ^ n := pow_pos h.one_le_d n
  have hcoeff0 : (T.iterQ n).coeff (T.d ^ n) = 0 := by
    have hinf : evalP1 ℚ (T.d ^ n) (T.iterP n) (T.iterQ n) P1.infty = P1.infty := by
      rw [evalP1_iterP_iterQ ℚ h n, evalP1_iter_infty ℚ h n]
    rw [evalP1_infty] at hinf
    by_contra hq_ne
    have hq_ne' : algebraMap ℚ ℚ ((T.iterQ n).coeff (T.d ^ n)) ≠ 0 := by simpa using hq_ne
    rw [P1.mkHom_of_ne_zero _ hq_ne'] at hinf
    exact P1.finite_ne_infty _ hinf
  rcases eq_or_ne (T.iterQ n) 0 with hq0 | hq0
  · rw [hq0, natDegree_zero]; exact hpos
  · refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hlc : (T.iterQ n).leadingCoeff = 0 := by rw [← coeff_natDegree, heq, hcoeff0]
    exact leadingCoeff_ne_zero.mpr hq0 hlc

/-- Integer iterate numerator polynomial $P_{\mathbb{Z}, n} \in \mathbb{Z}[X]$ obtained by iterating
the primitive integer model `(T.belyiPInt, T.belyiQInt)` at formal degree `T.d`. -/
noncomputable def iterPInt (T : BelyiType) (n : ℕ) : ℤ[X] :=
  Polynomial.iterateP T.d T.belyiPInt T.belyiQInt n

/-- Integer iterate denominator polynomial $Q_{\mathbb{Z}, n} \in \mathbb{Z}[X]$ obtained by
iterating the primitive integer model `(T.belyiPInt, T.belyiQInt)` at formal degree `T.d`. -/
noncomputable def iterQInt (T : BelyiType) (n : ℕ) : ℤ[X] :=
  Polynomial.iterateQ T.d T.belyiPInt T.belyiQInt n

@[simp] lemma iterPInt_zero (T : BelyiType) : T.iterPInt 0 = X := by rfl

@[simp] lemma iterQInt_zero (T : BelyiType) : T.iterQInt 0 = 1 := by rfl

lemma iterPInt_one {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.iterPInt 1 = T.belyiPInt :=
  Polynomial.iterateP_one (natDegree_belyiPInt h).le T.belyiQInt

lemma iterQInt_one {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : T.iterQInt 1 = T.belyiQInt :=
  Polynomial.iterateQ_one T.belyiPInt (by rw [natDegree_belyiQInt h, k₃_def]; exact Nat.sub_le _ _)

lemma iterPInt_succ (T : BelyiType) (n : ℕ) :
    T.iterPInt (n + 1) = homComp T.d T.belyiPInt (T.iterPInt n) (T.iterQInt n) := by rfl

lemma iterQInt_succ (T : BelyiType) (n : ℕ) :
    T.iterQInt (n + 1) = homComp T.d T.belyiQInt (T.iterPInt n) (T.iterQInt n) := by rfl

/-- Over $\mathbb{Q}[X]$, `T.iterPInt n` equals `T.belyiDenom ^ (∑_{i < n} d^i) * T.iterP n`. -/
theorem map_iterPInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterPInt n).map (Int.castRingHom ℚ) =
      C ((T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) * T.iterP n := by
  rw [iterPInt, map_iterateP, map_belyiPInt h, map_belyiQInt h, iterateP_C_mul, iterP]

/-- Over $\mathbb{Q}[X]$, `T.iterQInt n` equals `T.belyiDenom ^ (∑_{i < n} d^i) * T.iterQ n`. -/
theorem map_iterQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterQInt n).map (Int.castRingHom ℚ) =
      C ((T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) * T.iterQ n := by
  rw [iterQInt, map_iterateQ, map_belyiPInt h, map_belyiQInt h, iterateQ_C_mul, iterQ]

lemma natDegree_iterPInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterPInt n).natDegree = T.d ^ n := by
  have hden : ((T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h)))
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
    map_iterPInt h, natDegree_C_mul hden, natDegree_iterP h]

lemma natDegree_iterQInt_lt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) :
    (T.iterQInt n).natDegree < T.d ^ n := by
  have hden : ((T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h)))
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
    map_iterQInt h, natDegree_C_mul hden]
  exact natDegree_iterQ_lt h n

private lemma polyIterate_X_pow {R : Type*} [CommSemiring R] (d n : ℕ) :
    (X ^ d : R[X]).polyIterate n = X ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyIterate_succ, ih, X_pow_comp, ← pow_mul, ← pow_succ]

/-- Under good monomial reduction modulo $p$, there exists a single nonzero constant
$c \in \mathbb{F}_p^\times$ such that for every $n \in \mathbb{N}$, the mod-$p$ reductions of the
$n$-th integer iterate numerator and denominator satisfy
$\overline{P_{\mathbb{Z}, n}}(X) = c^{\sum_{i < n} d^i} X^{d^n}$ and
$\overline{Q_{\mathbb{Z}, n}}(X) = c^{\sum_{i < n} d^i}$. -/
theorem HasGoodMonomialReduction.map_iterPInt_and_iterQInt_mod {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {p : ℕ} [Fact p.Prime] (hm : T.HasGoodMonomialReduction p) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ n : ℕ,
      (T.iterPInt n).map (Int.castRingHom (ZMod p)) =
          C (c ^ Nat.geomSumExp T.d n) * X ^ (T.d ^ n) ∧
        (T.iterQInt n).map (Int.castRingHom (ZMod p)) = C (c ^ Nat.geomSumExp T.d n) := by
  obtain ⟨c, hc, hF1mod, hQmod⟩ := (hasGoodMonomialReduction_iff_exists_const h p).mp hm
  have hPmod : T.belyiPMod p = C c * X ^ T.d := by
    rw [belyiPMod_eq_X_pow_mul_belyiF1Mod, hF1mod,
      show X ^ T.e₁ * (C c * X ^ T.k₁) = C c * X ^ (T.e₁ + T.k₁) by rw [pow_add]; ring,
      k₁_def, Nat.add_sub_of_le h.e₁_le_d]
  have hQ1 : T.belyiQMod p = C c * (1 : (ZMod p)[X]) := by rw [hQmod, mul_one]
  refine ⟨c, hc, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [iterPInt, map_iterateP, ← belyiPMod_def, ← belyiQMod_def, hPmod, hQ1, iterateP_C_mul,
      iterateP_one_right (natDegree_X_pow_le T.d) n, polyIterate_X_pow]
  · rw [iterQInt, map_iterateQ, ← belyiPMod_def, ← belyiQMod_def, hPmod, hQ1, iterateQ_C_mul,
      iterateQ_one_right, mul_one]

/-- Under good monomial reduction modulo $p$, the $n$-th integer iterate numerator reduces modulo
$p$ to a nonzero constant multiple of $X^{d^n}$. -/
theorem HasGoodMonomialReduction.map_iterPInt_mod {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {p : ℕ} [Fact p.Prime] (hm : T.HasGoodMonomialReduction p) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ n : ℕ,
      (T.iterPInt n).map (Int.castRingHom (ZMod p)) =
        C (c ^ Nat.geomSumExp T.d n) * X ^ (T.d ^ n) := by
  obtain ⟨c, hc, hPQ⟩ := hm.map_iterPInt_and_iterQInt_mod h
  exact ⟨c, hc, fun n ↦ (hPQ n).1⟩

/-- Under good monomial reduction modulo $p$, the $n$-th integer iterate denominator reduces modulo
$p$ to a nonzero constant $c^{\sum_{i < n} d^i}$. -/
theorem HasGoodMonomialReduction.map_iterQInt_mod {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {p : ℕ} [Fact p.Prime] (hm : T.HasGoodMonomialReduction p) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ n : ℕ,
      (T.iterQInt n).map (Int.castRingHom (ZMod p)) = C (c ^ Nat.geomSumExp T.d n) := by
  obtain ⟨c, hc, hPQ⟩ := hm.map_iterPInt_and_iterQInt_mod h
  exact ⟨c, hc, fun n ↦ (hPQ n).2⟩

/-- Integer specialization polynomial $f_n(x) - a$ cleared of denominators: for $a \in \mathbb{Q}$,
$\mathrm{specializedPolyInt}(T, n, a) = \mathrm{den}(a)\, P_{\mathbb{Z}, n}(X) -
\mathrm{num}(a)\, Q_{\mathbb{Z}, n}(X) \in \mathbb{Z}[X]$. -/
noncomputable def specializedPolyInt (T : BelyiType) (n : ℕ) (a : ℚ) : ℤ[X] :=
  C (a.den : ℤ) * T.iterPInt n - C a.num * T.iterQInt n

lemma specializedPolyInt_def (T : BelyiType) (n : ℕ) (a : ℚ) :
    T.specializedPolyInt n a = C (a.den : ℤ) * T.iterPInt n - C a.num * T.iterQInt n := by rfl

@[simp] lemma specializedPolyInt_zero (T : BelyiType) (a : ℚ) :
    T.specializedPolyInt 0 a = C (a.den : ℤ) * X - C a.num := by
  simp [specializedPolyInt_def]

/-- Over $\mathbb{Q}[X]$, `T.specializedPolyInt n a` is a nonzero rational constant multiple of
`T.iterP n - C a * T.iterQ n`. -/
theorem map_specializedPolyInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) (a : ℚ) :
    (T.specializedPolyInt n a).map (Int.castRingHom ℚ) =
      C ((a.den : ℚ) * (T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) *
        (T.iterP n - C a * T.iterQ n) := by
  have ha_num : (a.num : ℚ) = (a.den : ℚ) * a :=
    ((div_eq_iff (Nat.cast_ne_zero.mpr a.den_nz)).mp (Rat.num_div_den a)).trans (mul_comm _ _)
  rw [specializedPolyInt_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C,
    map_C, map_iterPInt h, map_iterQInt h, show (Int.castRingHom ℚ) (a.den : ℤ) = (a.den : ℚ) by
      simp, show (Int.castRingHom ℚ) a.num = (a.num : ℚ) by simp, ha_num, C_mul, C_mul]
  ring

/-- For every $n \in \mathbb{N}$ and $a \in \mathbb{Q}$, the integer specialization polynomial
`T.specializedPolyInt n a` has exact degree $d^n$. -/
theorem natDegree_specializedPolyInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ)
    (a : ℚ) : (T.specializedPolyInt n a).natDegree = T.d ^ n := by
  have hden : (a.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr a.den_nz
  have hdeg1 : (C (a.den : ℤ) * T.iterPInt n).natDegree = T.d ^ n := by
    rw [natDegree_C_mul hden, natDegree_iterPInt h n]
  have hdeg2 : (C a.num * T.iterQInt n).natDegree < (C (a.den : ℤ) * T.iterPInt n).natDegree := by
    rw [hdeg1]
    exact (natDegree_C_mul_le a.num _).trans_lt (natDegree_iterQInt_lt h n)
  rw [specializedPolyInt_def, natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdeg1]

/-- Over any field $L / \mathbb{Q}$, the roots of `T.specializedPolyInt n a` in $L$ are precisely
the $n$-th affine iterated preimages of $a$ under the normalized dynamical Belyi map on
$\mathbb{P}^1(L)$. -/
theorem aeval_specializedPolyInt_eq_zero_iff {L : Type*} [Field L] [Algebra ℚ L]
    {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (n : ℕ) (a : ℚ) (x : L) :
    aeval x (T.specializedPolyInt n a) = 0 ↔
      (evalP1 L T.d T.belyiP T.belyiQ)^[n] (P1.finite x) = P1.finite (algebraMap ℚ L a) := by
  have hpair := isRationalMapPair_iterP_iterQ h n
  have hcomp : algebraMap ℤ L = (algebraMap ℚ L).comp (Int.castRingHom ℚ) := by ext; simp
  have haeval_eq : aeval x (T.specializedPolyInt n a) =
      algebraMap ℚ L ((a.den : ℚ) * (T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) *
        (aeval x (T.iterP n) - algebraMap ℚ L a * aeval x (T.iterQ n)) := by
    rw [aeval_def, eval₂_eq_eval_map, hcomp, ← Polynomial.map_map, map_specializedPolyInt h n a,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul, map_C, map_C, eval_mul,
      eval_C, eval_sub, eval_mul, eval_C, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← aeval_def,
      ← aeval_def]
  have hc_ne : algebraMap ℚ L ((a.den : ℚ) * (T.belyiDenom : ℚ) ^ Nat.geomSumExp T.d n) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr a.den_nz)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h)))))
  rw [← evalP1_iterP_iterQ L h n, evalP1_finite hpair.natDegree_left_le hpair.natDegree_right_le x,
    haeval_eq, mul_eq_zero, or_iff_right hc_ne, sub_eq_zero]
  constructor
  · intro hPQ
    have hQ_ne : aeval x (T.iterQ n) ≠ 0 := by
      intro hQ0
      have hP0 : aeval x (T.iterP n) = 0 := by rw [hPQ, hQ0, mul_zero]
      obtain ⟨u, v, huv⟩ := hpair.isCoprime
      have h1 := congrArg (aeval x) huv
      simp [hP0, hQ0] at h1
    rw [P1.mkHom_of_ne_zero _ hQ_ne, hPQ, mul_div_cancel_right₀ _ hQ_ne]
  · intro hmk
    have hQ_ne : aeval x (T.iterQ n) ≠ 0 := by
      intro hQ0
      rw [hQ0, P1.mkHom_zero_right] at hmk
      exact P1.infty_ne_finite _ hmk
    rw [P1.mkHom_of_ne_zero _ hQ_ne] at hmk
    have hdiv := P1.finite_injective hmk
    exact (div_eq_iff hQ_ne).mp hdiv

end IteratesAndSpecialization

end PaperLib.BelyiType
