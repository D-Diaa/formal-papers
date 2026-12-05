module

public import PaperLib.NumberTheory.ArithmeticGeometry.DynamicalBelyi.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Nat.Prime.Factorial

/-!
# Primitive Integer Models and Modulo-$p$ Reduction of Dynamical Belyi Maps

This module constructs the canonical primitive integer model `(T.belyiPInt, T.belyiQInt)` over
$\mathbb{Z}[X]$ of a normalized dynamical Belyi map of type `T`, defines its modulo-$p$ reduction
`(T.belyiPRed p, T.belyiQRed p)` over $\mathbb{F}_p[X]$, proves non-constancy and branch-point
preservation (`0`, `1`, $\infty$) at every prime $p$, and establishes the combinatorial reduction
criteria for good, good separable, and good monomial reduction.

## Main definitions

- `PaperLib.Polynomial.exactDivNat`: coefficient-wise integer division of a polynomial in
  $\mathbb{Z}[X]$ by a natural number.
- `PaperLib.BelyiType.belyiF1Raw`, `PaperLib.BelyiType.belyiQRaw`,
  `PaperLib.BelyiType.belyiPRaw`, `PaperLib.BelyiType.belyiF2Raw`,
  `PaperLib.BelyiType.belyiContentGcd`, `PaperLib.BelyiType.belyiDenom`: raw Padé–Jacobi integer
  polynomials, their content gcd, and the exact clearing denominator `T.belyiDenom`.
- `PaperLib.BelyiType.belyiF1Int`, `PaperLib.BelyiType.belyiQInt`,
  `PaperLib.BelyiType.belyiPInt`, `PaperLib.BelyiType.belyiF2Int`: primitive integer model over
  $\mathbb{Z}[X]$ with `Nat.gcd content = 1`.
- `PaperLib.BelyiType.belyiF1Mod`, `PaperLib.BelyiType.belyiQMod`,
  `PaperLib.BelyiType.belyiPMod`, `PaperLib.BelyiType.belyiF2Mod`,
  `PaperLib.BelyiType.belyiGcdMod`, `PaperLib.BelyiType.belyiPRed`,
  `PaperLib.BelyiType.belyiQRed`, `PaperLib.BelyiType.reducedDegree`,
  `PaperLib.BelyiType.evalP1Red`: modulo-$p$ reduction and reduced coprime model.
- `PaperLib.BelyiType.HasGoodReduction`, `PaperLib.BelyiType.HasGoodSeparableReduction`,
  `PaperLib.BelyiType.HasGoodMonomialReduction`: reduction predicates modulo $p$.

## Main results

- `PaperLib.BelyiType.belyiPInt_sub_belyiQInt_eq`, `PaperLib.BelyiType.map_belyiPInt`,
  `PaperLib.BelyiType.map_belyiQInt`, `PaperLib.BelyiType.gcd_content_belyiPInt_belyiQInt`,
  `PaperLib.BelyiType.C_sq_mul_wronskian_belyiPInt_belyiQInt`: primitive integer model
  identities.
- `PaperLib.BelyiType.belyiPMod_ne_zero`, `PaperLib.BelyiType.belyiQMod_ne_zero`,
  `PaperLib.BelyiType.one_le_reducedDegree`, `PaperLib.BelyiType.reducedDegree_le_d`,
  `PaperLib.BelyiType.evalP1Red_zero`, `PaperLib.BelyiType.evalP1Red_one`,
  `PaperLib.BelyiType.evalP1Red_infty`: non-vanishing, degree bounds, and branch-point
  preservation modulo $p$.
- `PaperLib.BelyiType.hasGoodSeparableReduction_of_gt`,
  `PaperLib.BelyiType.hasGoodMonomialReduction_iff`,
  `PaperLib.BelyiType.hasGoodMonomialReduction_iff_of_eq_pow_mul`: prime threshold and
  combinatorial good monomial reduction criteria.

## References

- G. V. Belyi, *On Galois extensions of a maximal cyclotomic field*, Math. USSR-Izv. **14** (1980),
  no. 2, 247–256, `doi:10.1070/im1980v014n02abeh001096`.
- S. Beckmann, *On extensions of number fields obtained by specializing branched coverings*,
  J. Reine Angew. Math. **419** (1991), 27–54, `doi:10.1515/crll.1991.419.27`.
- L. Schneps (ed.), *The Grothendieck Theory of Dessins d'Enfants*, LMS Lecture Note Ser. **200**,
  Cambridge Univ. Press, Cambridge, 1994, `doi:10.1017/cbo9780511569302`.
- N. Boston and R. Jones, *Arboreal Galois representations*, Geom. Dedicata **124** (2007),
  no. 1, 27–35, `doi:10.1007/s10711-006-9113-9`.
- J. H. Silverman, *The Arithmetic of Dynamical Systems*, Grad. Texts in Math. **241**, Springer,
  New York, 2007, `doi:10.1007/978-0-387-69904-2`.
- R. L. Benedetto et al., *Current trends and open problems in arithmetic dynamics*, Bull. Amer.
  Math. Soc. **56** (2019), no. 4, 611–685, `doi:10.1090/bull/1665`.
-/

public section

open scoped Polynomial

namespace PaperLib

section IntegerModelHelpers

open _root_.Polynomial

/-- Coefficient-wise integer division of a polynomial $p \in \mathbb{Z}[X]$ by a natural number
$g$. -/
noncomputable def Polynomial.exactDivNat (g : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ p.support, monomial i (p.coeff i / (g : ℤ))

@[simp] lemma Polynomial.coeff_exactDivNat (g : ℕ) (p : ℤ[X]) (j : ℕ) :
    (PaperLib.Polynomial.exactDivNat g p).coeff j = p.coeff j / (g : ℤ) := by
  classical
  rw [PaperLib.Polynomial.exactDivNat, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hnot; exact absurd hj hnot
  · have h0 : p.coeff j = 0 := notMem_support_iff.mp hj
    rw [h0, Int.zero_ediv]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ j from fun h ↦ hj (h ▸ hi)]

lemma Polynomial.C_mul_exactDivNat {g : ℕ} {p : ℤ[X]} (hdvd : ∀ i, (g : ℤ) ∣ p.coeff i) :
    C (g : ℤ) * PaperLib.Polynomial.exactDivNat g p = p := by
  ext j; rw [coeff_C_mul, PaperLib.Polynomial.coeff_exactDivNat, Int.mul_ediv_cancel' (hdvd j)]

private lemma natAbs_content_dvd_coeff (p : ℤ[X]) (i : ℕ) :
    (p.content.natAbs : ℤ) ∣ p.coeff i :=
  (Int.natAbs_dvd.mpr dvd_rfl).trans (p.content_dvd_coeff i)

private lemma natAbs_content_dvd_eval (p : ℤ[X]) (a : ℤ) :
    (p.content.natAbs : ℤ) ∣ p.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (natAbs_content_dvd_coeff p i) _

private lemma int_dvd_map_zmod_zero_iff (p : ℕ) (q : ℤ[X]) :
    q.map (Int.castRingHom (ZMod p)) = 0 ↔ ∀ i, (p : ℤ) ∣ q.coeff i := by
  constructor
  · intro h0 i
    have hi := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) h0
    rw [coeff_map, coeff_zero] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff i) p).mp hi
  · intro hdvd; ext i; rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff i) p).mpr (hdvd i)

private lemma nat_dvd_natAbs_content_iff {p : ℕ} {q : ℤ[X]} :
    p ∣ q.content.natAbs ↔ ∀ i, (p : ℤ) ∣ q.coeff i := by
  constructor
  · intro hp i; exact (Int.ofNat_dvd.mpr hp).trans (natAbs_content_dvd_coeff q i)
  · intro hi
    have hdiv : (p : ℤ) ∣ q.content := by
      rw [_root_.Polynomial.content]; exact Finset.dvd_gcd fun i _ ↦ hi i
    exact Int.ofNat_dvd_left.mp hdiv

end IntegerModelHelpers

section PrimitiveIntegerModels

open _root_.Polynomial
open PaperLib.Polynomial

namespace BelyiType

/-- Raw unscaled Padé–Jacobi numerator cofactor $F_{1,\mathrm{raw}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiF1Raw (T : BelyiType) : ℤ[X] := padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃

lemma belyiF1Raw_def (T : BelyiType) : T.belyiF1Raw = padeJacobiF1 (R := ℤ) T.d T.k₁ T.k₃ := by
  rfl

/-- Raw unscaled Padé–Jacobi denominator $Q_{\mathrm{raw}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiQRaw (T : BelyiType) : ℤ[X] := padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃

lemma belyiQRaw_def (T : BelyiType) : T.belyiQRaw = padeJacobiQ (R := ℤ) T.d T.k₁ T.k₃ := by rfl

/-- Raw unscaled Padé–Jacobi numerator $P_{\mathrm{raw}} = X^{e_1} F_{1,\mathrm{raw}}$. -/
noncomputable def belyiPRaw (T : BelyiType) : ℤ[X] := X ^ T.e₁ * T.belyiF1Raw

lemma belyiPRaw_def (T : BelyiType) : T.belyiPRaw = X ^ T.e₁ * T.belyiF1Raw := by rfl

/-- Raw unscaled branch-$1$ cofactor $F_{2,\mathrm{raw}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiF2Raw (T : BelyiType) : ℤ[X] :=
  C ((-1 : ℤ) ^ T.k₁) * (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X)

lemma belyiF2Raw_def (T : BelyiType) :
    T.belyiF2Raw = C ((-1 : ℤ) ^ T.k₁) * (padeJacobiF1 (R := ℤ) T.d T.k₂ T.k₃).comp (1 - X) := by
  rfl

/-- Common content gcd $g(T) := \gcd(\mathrm{cont}(F_{1,\mathrm{raw}}),
\mathrm{cont}(Q_{\mathrm{raw}})) \in \mathbb{N}$. -/
noncomputable def belyiContentGcd (T : BelyiType) : ℕ :=
  Nat.gcd T.belyiF1Raw.content.natAbs T.belyiQRaw.content.natAbs

lemma belyiContentGcd_def (T : BelyiType) :
    T.belyiContentGcd = Nat.gcd T.belyiF1Raw.content.natAbs T.belyiQRaw.content.natAbs := by rfl

lemma belyiContentGcd_dvd_F1Raw_coeff (T : BelyiType) (i : ℕ) :
    (T.belyiContentGcd : ℤ) ∣ T.belyiF1Raw.coeff i :=
  (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (natAbs_content_dvd_coeff T.belyiF1Raw i)

lemma belyiContentGcd_dvd_QRaw_coeff (T : BelyiType) (i : ℕ) :
    (T.belyiContentGcd : ℤ) ∣ T.belyiQRaw.coeff i :=
  (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)).trans (natAbs_content_dvd_coeff T.belyiQRaw i)

lemma belyiContentGcd_dvd_PRaw_coeff (T : BelyiType) (i : ℕ) :
    (T.belyiContentGcd : ℤ) ∣ T.belyiPRaw.coeff i := by
  rw [belyiPRaw_def, coeff_X_pow_mul']
  split_ifs
  · exact belyiContentGcd_dvd_F1Raw_coeff T _
  · exact dvd_zero _

lemma belyiContentGcd_dvd_F2Raw_coeff {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (i : ℕ) :
    (T.belyiContentGcd : ℤ) ∣ T.belyiF2Raw.coeff i := by
  have hfac : T.belyiPRaw - T.belyiQRaw = (X - 1) ^ T.e₂ * T.belyiF2Raw := by
    rw [belyiPRaw_def, belyiF1Raw_def, belyiQRaw_def, belyiF2Raw_def]
    exact X_pow_mul_padeJacobiF1_sub_padeJacobiQ_eq (R := ℤ) h
  have hdvd_diff : T.belyiContentGcd ∣ (T.belyiPRaw - T.belyiQRaw).content.natAbs :=
    nat_dvd_natAbs_content_iff.mpr fun j ↦ by
      rw [coeff_sub]; exact dvd_sub (belyiContentGcd_dvd_PRaw_coeff T j)
        (belyiContentGcd_dvd_QRaw_coeff T j)
  have hmonic : ((X - 1 : ℤ[X]) ^ T.e₂).content = 1 :=
    isPrimitive_iff_content_eq_one.mp ((monic_X_sub_C (1 : ℤ)).pow T.e₂).isPrimitive
  rw [hfac, content_mul, hmonic, one_mul] at hdvd_diff
  exact nat_dvd_natAbs_content_iff.mp hdvd_diff i

lemma belyiContentGcd_pos (T : BelyiType) : 0 < T.belyiContentGcd := by
  have hQ_ne : T.belyiQRaw ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff T.k₃) h0
    rw [belyiQRaw_def, coeff_k₃_padeJacobiQ, coeff_zero] at hc
    have hpos : 0 < T.d.choose T.k₃ := Nat.choose_pos (Nat.sub_le _ _)
    omega
  have hcont_ne : T.belyiQRaw.content.natAbs ≠ 0 := fun h0 ↦
    hQ_ne (content_eq_zero_iff.mp (Int.natAbs_eq_zero.mp h0))
  exact Nat.pos_of_ne_zero fun h0 ↦ hcont_ne (Nat.gcd_eq_zero_iff.mp h0).2

lemma belyiContentGcd_dvd_belyiNormConst {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiContentGcd ∣ T.belyiNormConst := by
  have h1 : (T.belyiContentGcd : ℤ) ∣ T.belyiQRaw.eval 1 :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)).trans (natAbs_content_dvd_eval T.belyiQRaw 1)
  rw [belyiQRaw_def, eval_one_padeJacobiQ h] at h1
  exact Int.ofNat_dvd.mp h1

/-- Exact clearing denominator $D(T) := c_{\mathrm{norm}}(T) / g(T) \in \mathbb{N}_{>0}$
satisfying `T.belyiPInt.map (Int.castRingHom ℚ) = C (T.belyiDenom : ℚ) * T.belyiP`. -/
noncomputable def belyiDenom (T : BelyiType) : ℕ := T.belyiNormConst / T.belyiContentGcd

lemma belyiDenom_mul_belyiContentGcd {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiDenom * T.belyiContentGcd = T.belyiNormConst :=
  Nat.div_mul_cancel (belyiContentGcd_dvd_belyiNormConst h)

lemma belyiDenom_pos {T : BelyiType} (h : T.IsGenusZeroSingleCycle) : 0 < T.belyiDenom := by
  by_contra hle
  have h0 : T.belyiDenom = 0 := by omega
  have hprod := belyiDenom_mul_belyiContentGcd h
  rw [h0, zero_mul] at hprod
  exact absurd hprod.symm (Nat.ne_of_gt (belyiNormConst_pos h))

/-- Primitive integer numerator cofactor $F_{1,\mathbb{Z}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiF1Int (T : BelyiType) : ℤ[X] :=
  PaperLib.Polynomial.exactDivNat T.belyiContentGcd T.belyiF1Raw

/-- Primitive integer denominator $Q_{\mathbb{Z}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiQInt (T : BelyiType) : ℤ[X] :=
  PaperLib.Polynomial.exactDivNat T.belyiContentGcd T.belyiQRaw

/-- Primitive integer numerator $P_{\mathbb{Z}} = X^{e_1} F_{1,\mathbb{Z}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiPInt (T : BelyiType) : ℤ[X] := X ^ T.e₁ * T.belyiF1Int

lemma belyiPInt_eq_X_pow_mul_belyiF1Int (T : BelyiType) :
    T.belyiPInt = X ^ T.e₁ * T.belyiF1Int := by rfl

/-- Primitive integer branch-$1$ cofactor $F_{2,\mathbb{Z}} \in \mathbb{Z}[X]$. -/
noncomputable def belyiF2Int (T : BelyiType) : ℤ[X] :=
  PaperLib.Polynomial.exactDivNat T.belyiContentGcd T.belyiF2Raw

lemma C_belyiContentGcd_mul_belyiF1Int (T : BelyiType) :
    C (T.belyiContentGcd : ℤ) * T.belyiF1Int = T.belyiF1Raw :=
  PaperLib.Polynomial.C_mul_exactDivNat (belyiContentGcd_dvd_F1Raw_coeff T)

lemma C_belyiContentGcd_mul_belyiQInt (T : BelyiType) :
    C (T.belyiContentGcd : ℤ) * T.belyiQInt = T.belyiQRaw :=
  PaperLib.Polynomial.C_mul_exactDivNat (belyiContentGcd_dvd_QRaw_coeff T)

lemma C_belyiContentGcd_mul_belyiPInt (T : BelyiType) :
    C (T.belyiContentGcd : ℤ) * T.belyiPInt = T.belyiPRaw := by
  rw [belyiPInt_eq_X_pow_mul_belyiF1Int, belyiPRaw_def, mul_left_comm,
    C_belyiContentGcd_mul_belyiF1Int]

lemma C_belyiContentGcd_mul_belyiF2Int {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    C (T.belyiContentGcd : ℤ) * T.belyiF2Int = T.belyiF2Raw :=
  PaperLib.Polynomial.C_mul_exactDivNat (belyiContentGcd_dvd_F2Raw_coeff h)

/-- Exact integer factorization at $1$: $P_{\mathbb{Z}} - Q_{\mathbb{Z}} =
(X - 1)^{e_2} F_{2,\mathbb{Z}}$. -/
theorem belyiPInt_sub_belyiQInt_eq {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiPInt - T.belyiQInt = (X - 1) ^ T.e₂ * T.belyiF2Int := by
  have hg : C (T.belyiContentGcd : ℤ) ≠ 0 :=
    C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiContentGcd_pos T)))
  apply mul_left_cancel₀ hg
  rw [mul_sub, C_belyiContentGcd_mul_belyiPInt, C_belyiContentGcd_mul_belyiQInt, mul_left_comm,
    C_belyiContentGcd_mul_belyiF2Int h, belyiPRaw_def, belyiF1Raw_def, belyiQRaw_def,
    belyiF2Raw_def]
  exact X_pow_mul_padeJacobiF1_sub_padeJacobiQ_eq (R := ℤ) h

/-- Compatibility of `T.belyiF1Int` with `T.belyiF1` over $\mathbb{Q}[X]$. -/
theorem map_belyiF1Int {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiF1Int.map (Int.castRingHom ℚ) = C (T.belyiDenom : ℚ) * T.belyiF1 := by
  have hg : (T.belyiContentGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiContentGcd_pos T))
  have hnorm : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  have hmul : (T.belyiDenom : ℚ) * (T.belyiContentGcd : ℚ) = (T.belyiNormConst : ℚ) := by
    exact_mod_cast belyiDenom_mul_belyiContentGcd h
  have hmap := congrArg (_root_.Polynomial.map (Int.castRingHom ℚ))
    (C_belyiContentGcd_mul_belyiF1Int T)
  rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, belyiF1Raw_def, map_padeJacobiF1] at hmap
  simp only [eq_intCast, Int.cast_natCast] at hmap
  apply mul_left_cancel₀ (C_ne_zero.mpr hg)
  rw [hmap, belyiF1_def, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  have hsc : (T.belyiContentGcd : ℚ) * (T.belyiDenom : ℚ) * (T.belyiNormConst : ℚ)⁻¹ = 1 := by
    rw [mul_comm (T.belyiContentGcd : ℚ), hmul, mul_inv_cancel₀ hnorm]
  rw [hsc, C_1, one_mul]

/-- Compatibility of `T.belyiQInt` with `T.belyiQ` over $\mathbb{Q}[X]$. -/
theorem map_belyiQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiQInt.map (Int.castRingHom ℚ) = C (T.belyiDenom : ℚ) * T.belyiQ := by
  have hg : (T.belyiContentGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiContentGcd_pos T))
  have hnorm : (T.belyiNormConst : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiNormConst_pos h))
  have hmul : (T.belyiDenom : ℚ) * (T.belyiContentGcd : ℚ) = (T.belyiNormConst : ℚ) := by
    exact_mod_cast belyiDenom_mul_belyiContentGcd h
  have hmap := congrArg (_root_.Polynomial.map (Int.castRingHom ℚ))
    (C_belyiContentGcd_mul_belyiQInt T)
  rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, belyiQRaw_def, map_padeJacobiQ] at hmap
  simp only [eq_intCast, Int.cast_natCast] at hmap
  apply mul_left_cancel₀ (C_ne_zero.mpr hg)
  rw [hmap, belyiQ_def, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  have hsc : (T.belyiContentGcd : ℚ) * (T.belyiDenom : ℚ) * (T.belyiNormConst : ℚ)⁻¹ = 1 := by
    rw [mul_comm (T.belyiContentGcd : ℚ), hmul, mul_inv_cancel₀ hnorm]
  rw [hsc, C_1, one_mul]

/-- Compatibility of `T.belyiPInt` with `T.belyiP` over $\mathbb{Q}[X]$. -/
theorem map_belyiPInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiPInt.map (Int.castRingHom ℚ) = C (T.belyiDenom : ℚ) * T.belyiP := by
  rw [belyiPInt_eq_X_pow_mul_belyiF1Int, belyiP_eq_X_pow_mul_belyiF1,
    _root_.Polynomial.map_mul, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
    map_belyiF1Int h, mul_left_comm]

lemma natDegree_belyiF1Int {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiF1Int.natDegree = T.k₁ := by
  have hd : (T.belyiDenom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h))
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, map_belyiF1Int h,
    natDegree_C_mul hd, natDegree_belyiF1 h]

lemma natDegree_belyiQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiQInt.natDegree = T.k₃ := by
  have hd : (T.belyiDenom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h))
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, map_belyiQInt h,
    natDegree_C_mul hd, natDegree_belyiQ h]

lemma natDegree_belyiPInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    T.belyiPInt.natDegree = T.d := by
  have hd : (T.belyiDenom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (belyiDenom_pos h))
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, map_belyiPInt h,
    natDegree_C_mul hd, natDegree_belyiP h]

/-- Primitivity of the integer model `(T.belyiPInt, T.belyiQInt)`: the contents of `belyiPInt`
and `belyiQInt` are coprime. -/
theorem gcd_content_belyiPInt_belyiQInt (T : BelyiType) :
    Nat.gcd T.belyiPInt.content.natAbs T.belyiQInt.content.natAbs = 1 := by
  have hPcont : T.belyiPInt.content = T.belyiF1Int.content := by
    rw [belyiPInt_eq_X_pow_mul_belyiF1Int, content_mul, content_X_pow, one_mul]
  rw [hPcont]
  have hF1 : T.belyiF1Raw.content.natAbs = T.belyiContentGcd * T.belyiF1Int.content.natAbs := by
    have hc := congrArg (fun p : ℤ[X] ↦ p.content.natAbs) (C_belyiContentGcd_mul_belyiF1Int T)
    rw [content_C_mul, Int.natAbs_mul, Int.normalize_of_nonneg (Int.natCast_nonneg _),
      Int.natAbs_natCast] at hc
    exact hc.symm
  have hQ : T.belyiQRaw.content.natAbs = T.belyiContentGcd * T.belyiQInt.content.natAbs := by
    have hc := congrArg (fun p : ℤ[X] ↦ p.content.natAbs) (C_belyiContentGcd_mul_belyiQInt T)
    rw [content_C_mul, Int.natAbs_mul, Int.normalize_of_nonneg (Int.natCast_nonneg _),
      Int.natAbs_natCast] at hc
    exact hc.symm
  have hgcd : T.belyiContentGcd *
      Nat.gcd T.belyiF1Int.content.natAbs T.belyiQInt.content.natAbs = T.belyiContentGcd := by
    rw [← Nat.gcd_mul_left, ← hF1, ← hQ, ← belyiContentGcd_def]
  exact Nat.eq_of_mul_eq_mul_left (belyiContentGcd_pos T) (hgcd.trans (mul_one _).symm)

lemma belyiDenom_of_e₃_eq_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d) :
    T.belyiDenom = 1 := by
  have hmul := belyiDenom_mul_belyiContentGcd h
  rw [belyiNormConst_of_e₃_eq_d h he₃] at hmul
  exact (mul_eq_one.mp hmul).1

lemma belyiQInt_of_e₃_eq_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (he₃ : T.e₃ = T.d) :
    T.belyiQInt = 1 := by
  apply _root_.Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
  rw [map_belyiQInt h, belyiDenom_of_e₃_eq_d h he₃, belyiQ_of_e₃_eq_d h he₃,
    Nat.cast_one, C_1, mul_one, _root_.Polynomial.map_one]

/-- Integer Wronskian identity for the primitive model `(T.belyiPInt, T.belyiQInt)`. -/
theorem C_sq_mul_wronskian_belyiPInt_belyiQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) :
    C ((T.belyiContentGcd : ℤ) ^ 2) * wronskian T.belyiPInt T.belyiQInt =
      C ((-1 : ℤ) ^ (T.k₁ + 1) * (T.wronskianConst : ℤ)) * X ^ (T.e₁ - 1) *
        (X - 1) ^ (T.e₂ - 1) := by
  have hW := wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ (R := ℤ) h
  rw [← belyiF1Raw_def, ← belyiPRaw_def, ← belyiQRaw_def, ← C_belyiContentGcd_mul_belyiPInt,
    ← C_belyiContentGcd_mul_belyiQInt, wronskian_C_mul_left, wronskian_C_mul_right, ← mul_assoc,
    ← C_mul, ← sq] at hW
  exact hW

end BelyiType

end PrimitiveIntegerModels

section ModPReduction

open _root_.Polynomial

namespace BelyiType

/-- Reduction of `T.belyiF1Int` modulo $p$ in $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def belyiF1Mod (T : BelyiType) (p : ℕ) : (ZMod p)[X] :=
  T.belyiF1Int.map (Int.castRingHom (ZMod p))

lemma belyiF1Mod_def (T : BelyiType) (p : ℕ) :
    T.belyiF1Mod p = T.belyiF1Int.map (Int.castRingHom (ZMod p)) := by rfl

/-- Reduction of `T.belyiQInt` modulo $p$ in $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def belyiQMod (T : BelyiType) (p : ℕ) : (ZMod p)[X] :=
  T.belyiQInt.map (Int.castRingHom (ZMod p))

lemma belyiQMod_def (T : BelyiType) (p : ℕ) :
    T.belyiQMod p = T.belyiQInt.map (Int.castRingHom (ZMod p)) := by rfl

/-- Reduction of `T.belyiPInt` modulo $p$ in $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def belyiPMod (T : BelyiType) (p : ℕ) : (ZMod p)[X] :=
  T.belyiPInt.map (Int.castRingHom (ZMod p))

lemma belyiPMod_def (T : BelyiType) (p : ℕ) :
    T.belyiPMod p = T.belyiPInt.map (Int.castRingHom (ZMod p)) := by rfl

/-- Reduction of `T.belyiF2Int` modulo $p$ in $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def belyiF2Mod (T : BelyiType) (p : ℕ) : (ZMod p)[X] :=
  T.belyiF2Int.map (Int.castRingHom (ZMod p))

lemma belyiF2Mod_def (T : BelyiType) (p : ℕ) :
    T.belyiF2Mod p = T.belyiF2Int.map (Int.castRingHom (ZMod p)) := by rfl

lemma belyiPMod_eq_X_pow_mul_belyiF1Mod (T : BelyiType) (p : ℕ) :
    T.belyiPMod p = X ^ T.e₁ * T.belyiF1Mod p := by
  rw [belyiPMod_def, belyiF1Mod_def, belyiPInt_eq_X_pow_mul_belyiF1Int, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

lemma belyiPMod_sub_belyiQMod_eq {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) :
    T.belyiPMod p - T.belyiQMod p = (X - 1) ^ T.e₂ * T.belyiF2Mod p := by
  rw [belyiPMod_def, belyiQMod_def, belyiF2Mod_def, ← _root_.Polynomial.map_sub,
    belyiPInt_sub_belyiQInt_eq h, _root_.Polynomial.map_mul, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_sub, _root_.Polynomial.map_X, _root_.Polynomial.map_one]

lemma natDegree_belyiF1Mod_le {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) :
    (T.belyiF1Mod p).natDegree ≤ T.k₁ :=
  natDegree_map_le.trans (natDegree_belyiF1Int h).le

lemma natDegree_belyiQMod_le {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) :
    (T.belyiQMod p).natDegree ≤ T.k₃ :=
  natDegree_map_le.trans (natDegree_belyiQInt h).le

lemma natDegree_belyiPMod_le {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) :
    (T.belyiPMod p).natDegree ≤ T.d :=
  natDegree_map_le.trans (natDegree_belyiPInt h).le

/-- Neither `T.belyiPMod p` nor `T.belyiQMod p` can both vanish at any prime $p$. -/
private lemma belyiPMod_ne_zero_or_belyiQMod_ne_zero (T : BelyiType) {p : ℕ} [Fact p.Prime] :
    T.belyiPMod p ≠ 0 ∨ T.belyiQMod p ≠ 0 := by
  by_contra hboth
  push Not at hboth
  have hpP : p ∣ T.belyiPInt.content.natAbs :=
    nat_dvd_natAbs_content_iff.mpr ((int_dvd_map_zmod_zero_iff p T.belyiPInt).mp hboth.1)
  have hpQ : p ∣ T.belyiQInt.content.natAbs :=
    nat_dvd_natAbs_content_iff.mpr ((int_dvd_map_zmod_zero_iff p T.belyiQInt).mp hboth.2)
  have h1 : p ∣ 1 := gcd_content_belyiPInt_belyiQInt T ▸ Nat.dvd_gcd hpP hpQ
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- For every prime $p$, `T.belyiQMod p ≠ 0`. -/
theorem belyiQMod_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiQMod p ≠ 0 := by
  intro hQ0
  have hP0 : T.belyiPMod p = 0 := by
    have hfac := belyiPMod_sub_belyiQMod_eq h p
    rw [hQ0, sub_zero, belyiPMod_eq_X_pow_mul_belyiF1Mod] at hfac
    have hdvd : (X - 1 : (ZMod p)[X]) ^ T.e₂ ∣ T.belyiF1Mod p :=
      (IsCoprime.pow ⟨-1, 1, by ring⟩).dvd_of_dvd_mul_left ⟨T.belyiF2Mod p, hfac⟩
    have hF10 : T.belyiF1Mod p = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdvd hne
      have hdeg1 : ((X - 1 : (ZMod p)[X]) ^ T.e₂).natDegree = T.e₂ := by compute_degree!
      have hdegF := natDegree_belyiF1Mod_le h p
      have := h.k₁_add_k₃_add_one_eq_e₂; omega
    rw [belyiPMod_eq_X_pow_mul_belyiF1Mod, hF10, mul_zero]
  rcases belyiPMod_ne_zero_or_belyiQMod_ne_zero T (p := p) with hP | hQ
  · exact hP hP0
  · exact hQ hQ0

/-- For every prime $p$, `T.belyiPMod p ≠ 0`. -/
theorem belyiPMod_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiPMod p ≠ 0 := by
  intro hP0
  have hQ0 : T.belyiQMod p = 0 := by
    have hfac := belyiPMod_sub_belyiQMod_eq h p
    rw [hP0, zero_sub] at hfac
    have hdvd : (X - 1 : (ZMod p)[X]) ^ T.e₂ ∣ T.belyiQMod p :=
      ⟨-T.belyiF2Mod p, by linear_combination -hfac⟩
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    have hdeg1 : ((X - 1 : (ZMod p)[X]) ^ T.e₂).natDegree = T.e₂ := by compute_degree!
    have hdegQ := natDegree_belyiQMod_le h p
    have := h.k₁_add_k₃_add_one_eq_e₂; omega
  exact belyiQMod_ne_zero h p hQ0

lemma belyiF1Mod_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiF1Mod p ≠ 0 := fun h0 ↦
  belyiPMod_ne_zero h p (by rw [belyiPMod_eq_X_pow_mul_belyiF1Mod, h0, mul_zero])

/-- The common polynomial gcd $G_p := \gcd(\overline{P}, \overline{Q}) \in \mathbb{F}_p[X]$. -/
noncomputable def belyiGcdMod (T : BelyiType) (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  EuclideanDomain.gcd (T.belyiPMod p) (T.belyiQMod p)

lemma belyiGcdMod_def (T : BelyiType) (p : ℕ) [Fact p.Prime] :
    T.belyiGcdMod p = EuclideanDomain.gcd (T.belyiPMod p) (T.belyiQMod p) := by rfl

/-- Reduced coprime numerator $\overline{P}_{\mathrm{red}} := \overline{P} / G_p$. -/
noncomputable def belyiPRed (T : BelyiType) (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  T.belyiPMod p / T.belyiGcdMod p

/-- Reduced coprime denominator $\overline{Q}_{\mathrm{red}} := \overline{Q} / G_p$. -/
noncomputable def belyiQRed (T : BelyiType) (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  T.belyiQMod p / T.belyiGcdMod p

/-- Degree of the reduced rational map $\overline{f}$ modulo $p$. -/
noncomputable def reducedDegree (T : BelyiType) (p : ℕ) [Fact p.Prime] : ℕ :=
  max (T.belyiPRed p).natDegree (T.belyiQRed p).natDegree

lemma reducedDegree_def (T : BelyiType) (p : ℕ) [Fact p.Prime] :
    T.reducedDegree p = max (T.belyiPRed p).natDegree (T.belyiQRed p).natDegree := by rfl

/-- The reduced rational map $\overline{f} : \mathbb{P}^1(L) \to \mathbb{P}^1(L)$ over any
$\mathbb{F}_p$-algebra field $L$. -/
noncomputable def evalP1Red (L : Type*) [Field L] (T : BelyiType) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) L] : P1 L → P1 L :=
  _root_.Polynomial.evalP1 L (T.reducedDegree p) (T.belyiPRed p) (T.belyiQRed p)

lemma evalP1Red_def (L : Type*) [Field L] (T : BelyiType) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) L] :
    T.evalP1Red L p =
      _root_.Polynomial.evalP1 L (T.reducedDegree p) (T.belyiPRed p) (T.belyiQRed p) := by
  rfl

lemma belyiGcdMod_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiGcdMod p ≠ 0 := by
  intro h0
  rw [belyiGcdMod_def, EuclideanDomain.gcd_eq_zero_iff] at h0
  exact belyiPMod_ne_zero h p h0.1

lemma belyiGcdMod_mul_belyiPRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : T.belyiGcdMod p * T.belyiPRed p = T.belyiPMod p :=
  EuclideanDomain.mul_div_cancel' (belyiGcdMod_ne_zero h p) (EuclideanDomain.gcd_dvd_left _ _)

lemma belyiGcdMod_mul_belyiQRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : T.belyiGcdMod p * T.belyiQRed p = T.belyiQMod p :=
  EuclideanDomain.mul_div_cancel' (belyiGcdMod_ne_zero h p) (EuclideanDomain.gcd_dvd_right _ _)

lemma belyiPRed_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiPRed p ≠ 0 := fun h0 ↦
  belyiPMod_ne_zero h p (by rw [← belyiGcdMod_mul_belyiPRed h p, h0, mul_zero])

lemma belyiQRed_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.belyiQRed p ≠ 0 := fun h0 ↦
  belyiQMod_ne_zero h p (by rw [← belyiGcdMod_mul_belyiQRed h p, h0, mul_zero])

lemma isCoprime_belyiPRed_belyiQRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : IsCoprime (T.belyiPRed p) (T.belyiQRed p) := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set G := T.belyiGcdMod p
  set D := EuclideanDomain.gcd (T.belyiPRed p) (T.belyiQRed p)
  have hDP : G * D ∣ T.belyiPMod p := by
    rw [← belyiGcdMod_mul_belyiPRed h p]
    exact mul_dvd_mul_left G (EuclideanDomain.gcd_dvd_left _ _)
  have hDQ : G * D ∣ T.belyiQMod p := by
    rw [← belyiGcdMod_mul_belyiQRed h p]
    exact mul_dvd_mul_left G (EuclideanDomain.gcd_dvd_right _ _)
  rcases EuclideanDomain.dvd_gcd hDP hDQ with ⟨U, hU⟩
  rw [← belyiGcdMod_def] at hU
  have h1 : D * U = 1 := mul_left_cancel₀ (belyiGcdMod_ne_zero h p) (by linear_combination -hU)
  exact isUnit_iff_exists_inv.mpr ⟨U, h1⟩

lemma natDegree_belyiGcdMod_le {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : (T.belyiGcdMod p).natDegree ≤ T.k₃ :=
  (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) (belyiQMod_ne_zero h p)).trans
    (natDegree_belyiQMod_le h p)

lemma natDegree_belyiQRed_lt_belyiPRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : (T.belyiQRed p).natDegree < (T.belyiPRed p).natDegree := by
  have hPmod : T.e₁ ≤ (T.belyiPMod p).natDegree := by
    rw [belyiPMod_eq_X_pow_mul_belyiF1Mod,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (belyiF1Mod_ne_zero h p), natDegree_X_pow]
    omega
  have hQmod : (T.belyiQMod p).natDegree ≤ T.k₃ := natDegree_belyiQMod_le h p
  have hdegP : (T.belyiGcdMod p).natDegree + (T.belyiPRed p).natDegree =
      (T.belyiPMod p).natDegree := by
    rw [← natDegree_mul (belyiGcdMod_ne_zero h p) (belyiPRed_ne_zero h p),
      belyiGcdMod_mul_belyiPRed h p]
  have hdegQ : (T.belyiGcdMod p).natDegree + (T.belyiQRed p).natDegree =
      (T.belyiQMod p).natDegree := by
    rw [← natDegree_mul (belyiGcdMod_ne_zero h p) (belyiQRed_ne_zero h p),
      belyiGcdMod_mul_belyiQRed h p]
  have := h.k₃_lt_e₁; omega

lemma reducedDegree_eq_natDegree_belyiPRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : T.reducedDegree p = (T.belyiPRed p).natDegree := by
  rw [reducedDegree_def]
  exact max_eq_left (natDegree_belyiQRed_lt_belyiPRed h p).le

/-- For every prime $p$, the reduced Belyi map is non-constant (`1 ≤ T.reducedDegree p`). -/
theorem one_le_reducedDegree {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : 1 ≤ T.reducedDegree p := by
  rw [reducedDegree_eq_natDegree_belyiPRed h p]
  have := natDegree_belyiQRed_lt_belyiPRed h p; omega

/-- For every prime $p$, `T.reducedDegree p ≤ T.d`. -/
theorem reducedDegree_le_d {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ) [Fact p.Prime] :
    T.reducedDegree p ≤ T.d := by
  rw [reducedDegree_eq_natDegree_belyiPRed h p]
  have hdegP : (T.belyiGcdMod p).natDegree + (T.belyiPRed p).natDegree =
      (T.belyiPMod p).natDegree := by
    rw [← natDegree_mul (belyiGcdMod_ne_zero h p) (belyiPRed_ne_zero h p),
      belyiGcdMod_mul_belyiPRed h p]
  have := natDegree_belyiPMod_le h p; omega

theorem isRationalMapPair_belyiPRed_belyiQRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (p : ℕ) [Fact p.Prime] :
    IsRationalMapPair (T.reducedDegree p) (T.belyiPRed p) (T.belyiQRed p) :=
  ⟨Or.inl (belyiPRed_ne_zero h p), (reducedDegree_def T p).symm,
    isCoprime_belyiPRed_belyiQRed h p⟩

private lemma linear_dvd_of_pow_dvd_mul {K : Type*} [Field K] {a : K} {m : ℕ} {G R : K[X]}
    (hG : G ≠ 0) (hm : G.natDegree < m) (hdvd : (X - C a) ^ m ∣ G * R) : (X - C a) ∣ R := by
  rcases eq_or_ne R 0 with rfl | _
  · exact dvd_zero _
  · by_contra hndvd
    have hRa : R.eval a ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
    have hcop : IsCoprime ((X - C a) ^ m) R := by
      refine IsCoprime.pow_left ?_
      rcases (dvd_iff_isRoot (p := R - C (R.eval a)) (a := a)).mpr (by simp) with ⟨U, hU⟩
      refine ⟨-C (R.eval a)⁻¹ * U, C (R.eval a)⁻¹, ?_⟩
      have hinv : C (R.eval a)⁻¹ * C (R.eval a) = 1 := by rw [← C_mul, inv_mul_cancel₀ hRa, C_1]
      linear_combination C (R.eval a)⁻¹ * hU + hinv
    have hGdvd : (X - C a) ^ m ∣ G := hcop.dvd_of_dvd_mul_right hdvd
    have hle := natDegree_le_of_dvd hGdvd hG
    have hdeg : ((X - C a) ^ m).natDegree = m := by compute_degree!
    omega

@[simp] lemma eval_zero_belyiPRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] :
    (T.belyiPRed p).eval 0 = 0 := by
  have hXdvd : (X - C (0 : ZMod p)) ^ T.e₁ ∣ T.belyiGcdMod p * T.belyiPRed p := by
    rw [C_0, sub_zero, belyiGcdMod_mul_belyiPRed h p, belyiPMod_eq_X_pow_mul_belyiF1Mod]
    exact dvd_mul_right _ _
  have hdvd := linear_dvd_of_pow_dvd_mul (belyiGcdMod_ne_zero h p)
    ((natDegree_belyiGcdMod_le h p).trans_lt h.k₃_lt_e₁) hXdvd
  exact dvd_iff_isRoot.mp hdvd

lemma eval_zero_belyiQRed_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : (T.belyiQRed p).eval 0 ≠ 0 := by
  intro hQ0
  have hXP : (X : (ZMod p)[X]) ∣ T.belyiPRed p := by
    simpa using dvd_iff_isRoot.mpr (eval_zero_belyiPRed h p)
  have hXQ : (X : (ZMod p)[X]) ∣ T.belyiQRed p := by simpa using dvd_iff_isRoot.mpr hQ0
  have hunit : IsUnit (X : (ZMod p)[X]) :=
    (isCoprime_belyiPRed_belyiQRed h p).isUnit_of_dvd' hXP hXQ
  have hdeg := natDegree_eq_zero_of_isUnit hunit
  simp at hdeg

lemma eval_one_belyiPRed_eq_belyiQRed {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : (T.belyiPRed p).eval 1 = (T.belyiQRed p).eval 1 := by
  have h1dvd : (X - C (1 : ZMod p)) ^ T.e₂ ∣
      T.belyiGcdMod p * (T.belyiPRed p - T.belyiQRed p) := by
    rw [C_1, mul_sub, belyiGcdMod_mul_belyiPRed h p, belyiGcdMod_mul_belyiQRed h p,
      belyiPMod_sub_belyiQMod_eq h p]
    exact dvd_mul_right _ _
  have hlt : (T.belyiGcdMod p).natDegree < T.e₂ :=
    (natDegree_belyiGcdMod_le h p).trans_lt (by have := h.k₁_add_k₃_add_one_eq_e₂; omega)
  have hdvd := linear_dvd_of_pow_dvd_mul (belyiGcdMod_ne_zero h p) hlt h1dvd
  have h0 : (T.belyiPRed p - T.belyiQRed p).eval 1 = 0 := dvd_iff_isRoot.mp hdvd
  rw [eval_sub] at h0; exact sub_eq_zero.mp h0

lemma eval_one_belyiQRed_ne_zero {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : (T.belyiQRed p).eval 1 ≠ 0 := by
  intro hQ1
  have hP1 : (T.belyiPRed p).eval 1 = 0 := (eval_one_belyiPRed_eq_belyiQRed h p).trans hQ1
  have h1P : (X - C (1 : ZMod p)) ∣ T.belyiPRed p := dvd_iff_isRoot.mpr hP1
  have h1Q : (X - C (1 : ZMod p)) ∣ T.belyiQRed p := dvd_iff_isRoot.mpr hQ1
  have hunit : IsUnit (X - C (1 : ZMod p)) :=
    (isCoprime_belyiPRed_belyiQRed h p).isUnit_of_dvd' h1P h1Q
  have hdeg := natDegree_eq_zero_of_isUnit hunit
  rw [natDegree_X_sub_C] at hdeg; omega

/-- At every prime $p$, the reduced Belyi map fixes $0 \in \mathbb{P}^1(L)$. -/
theorem evalP1Red_zero (L : Type*) [Field L] {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] :
    T.evalP1Red L p (P1.finite 0) = P1.finite 0 := by
  have hr := isRationalMapPair_belyiPRed_belyiQRed h p
  rw [evalP1Red_def, evalP1_finite hr.natDegree_left_le hr.natDegree_right_le 0]
  have h0P : aeval (0 : L) (T.belyiPRed p) = 0 := by
    rw [show (0 : L) = algebraMap (ZMod p) L 0 from (map_zero _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_zero_belyiPRed h p]
  have h0Q : aeval (0 : L) (T.belyiQRed p) ≠ 0 := by
    rw [show (0 : L) = algebraMap (ZMod p) L 0 from (map_zero _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, map_zero]
    exact (map_ne_zero_iff (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective).mpr
      (eval_zero_belyiQRed_ne_zero h p)
  rw [h0P, P1.mkHom_of_ne_zero 0 h0Q, zero_div]

/-- At every prime $p$, the reduced Belyi map fixes $1 \in \mathbb{P}^1(L)$. -/
theorem evalP1Red_one (L : Type*) [Field L] {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] :
    T.evalP1Red L p (P1.finite 1) = P1.finite 1 := by
  have hr := isRationalMapPair_belyiPRed_belyiQRed h p
  rw [evalP1Red_def, evalP1_finite hr.natDegree_left_le hr.natDegree_right_le 1]
  have h1Q : aeval (1 : L) (T.belyiQRed p) ≠ 0 := by
    rw [show (1 : L) = algebraMap (ZMod p) L 1 from (map_one _).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval]
    exact (map_ne_zero_iff (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective).mpr
      (eval_one_belyiQRed_ne_zero h p)
  have h1PQ : aeval (1 : L) (T.belyiPRed p) = aeval (1 : L) (T.belyiQRed p) := by
    rw [show (1 : L) = algebraMap (ZMod p) L 1 from (map_one _).symm, aeval_algebraMap_apply,
      aeval_algebraMap_apply, coe_aeval_eq_eval, eval_one_belyiPRed_eq_belyiQRed h p]
  rw [h1PQ, P1.mkHom_of_ne_zero _ h1Q, div_self h1Q]

/-- At every prime $p$, the reduced Belyi map fixes $\infty \in \mathbb{P}^1(L)$. -/
theorem evalP1Red_infty (L : Type*) [Field L] {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] :
    T.evalP1Red L p P1.infty = P1.infty := by
  rw [evalP1Red_def, evalP1_infty]
  have hQd : (T.belyiQRed p).coeff (T.reducedDegree p) = 0 :=
    coeff_eq_zero_of_natDegree_lt <| by
      rw [reducedDegree_eq_natDegree_belyiPRed h p]
      exact natDegree_belyiQRed_lt_belyiPRed h p
  rw [hQd, map_zero, P1.mkHom_zero_right]

end BelyiType

end ModPReduction

section ReductionCriteria

open _root_.Polynomial
open PaperLib.Polynomial

namespace BelyiType

/-- Good reduction at a prime $p$: the degree of the reduced rational map equals $d$. -/
def HasGoodReduction (T : BelyiType) (p : ℕ) [Fact p.Prime] : Prop :=
  T.reducedDegree p = T.d

lemma hasGoodReduction_def (T : BelyiType) (p : ℕ) [Fact p.Prime] :
    T.HasGoodReduction p = (T.reducedDegree p = T.d) := by rfl

/-- Characterization of good reduction: $\overline{P}$ and $\overline{Q}$ are coprime and
$\deg \overline{P} = d$. -/
theorem hasGoodReduction_iff {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] :
    T.HasGoodReduction p ↔
      IsCoprime (T.belyiPMod p) (T.belyiQMod p) ∧ (T.belyiPMod p).natDegree = T.d := by
  rw [hasGoodReduction_def, reducedDegree_eq_natDegree_belyiPRed h p,
    ← EuclideanDomain.gcd_isUnit_iff, ← belyiGcdMod_def]
  have hdegP : (T.belyiGcdMod p).natDegree + (T.belyiPRed p).natDegree =
      (T.belyiPMod p).natDegree := by
    rw [← natDegree_mul (belyiGcdMod_ne_zero h p) (belyiPRed_ne_zero h p),
      belyiGcdMod_mul_belyiPRed h p]
  have hle := natDegree_belyiPMod_le h p
  constructor
  · intro hgood
    have hG0 : (T.belyiGcdMod p).natDegree = 0 := by omega
    have hPeq : (T.belyiPMod p).natDegree = T.d := by omega
    have hGunit : IsUnit (T.belyiGcdMod p) := by
      rw [eq_C_of_natDegree_eq_zero hG0, isUnit_C]
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ belyiGcdMod_ne_zero h p (by
        rw [eq_C_of_natDegree_eq_zero hG0, h0, C_0])
    exact ⟨hGunit, hPeq⟩
  · rintro ⟨hGunit, hPeq⟩
    have hG0 : (T.belyiGcdMod p).natDegree = 0 := natDegree_eq_zero_of_isUnit hGunit
    omega

/-- Good separable reduction at a prime $p$: good reduction with non-vanishing Wronskian
$W(\overline{P}_{\mathrm{red}}, \overline{Q}_{\mathrm{red}}) \neq 0$. -/
def HasGoodSeparableReduction (T : BelyiType) (p : ℕ) [Fact p.Prime] : Prop :=
  T.HasGoodReduction p ∧ wronskian (T.belyiPRed p) (T.belyiQRed p) ≠ 0

lemma hasGoodSeparableReduction_def (T : BelyiType) (p : ℕ) [Fact p.Prime] :
    T.HasGoodSeparableReduction p =
      (T.HasGoodReduction p ∧ wronskian (T.belyiPRed p) (T.belyiQRed p) ≠ 0) := by rfl

lemma hasGoodSeparableReduction_iff {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] :
    T.HasGoodSeparableReduction p ↔
      T.HasGoodReduction p ∧ wronskian (T.belyiPMod p) (T.belyiQMod p) ≠ 0 := by
  rw [hasGoodSeparableReduction_def]
  refine and_congr_right fun hgood ↦ ?_
  have hGunit : IsUnit (T.belyiGcdMod p) :=
    EuclideanDomain.gcd_isUnit_iff.mpr ((hasGoodReduction_iff h p).mp hgood).1
  have hG0 : (T.belyiGcdMod p).natDegree = 0 := natDegree_eq_zero_of_isUnit hGunit
  set c : ZMod p := (T.belyiGcdMod p).coeff 0
  have hGeq : T.belyiGcdMod p = C c := eq_C_of_natDegree_eq_zero hG0
  have hc_ne : c ≠ 0 := fun h0 ↦ belyiGcdMod_ne_zero h p (by rw [hGeq, h0, C_0])
  have hW : wronskian (T.belyiPMod p) (T.belyiQMod p) =
      C (c * c) * wronskian (T.belyiPRed p) (T.belyiQRed p) := by
    rw [← belyiGcdMod_mul_belyiPRed h p, ← belyiGcdMod_mul_belyiQRed h p, hGeq,
      wronskian_C_mul_left, wronskian_C_mul_right, ← mul_assoc, ← C_mul]
  rw [hW, mul_ne_zero_iff]
  exact ⟨fun hne ↦ ⟨C_ne_zero.mpr (mul_ne_zero hc_ne hc_ne), hne⟩, fun hne ↦ hne.2⟩

/-- Good monomial reduction at a prime $p$: good reduction with $\overline{f}(x) = x^d$,
equivalently $\overline{P}_{\mathrm{red}} = \overline{Q}_{\mathrm{red}} X^d$. -/
def HasGoodMonomialReduction (T : BelyiType) (p : ℕ) [Fact p.Prime] : Prop :=
  T.HasGoodReduction p ∧ T.belyiPRed p = T.belyiQRed p * X ^ T.d

lemma hasGoodMonomialReduction_def (T : BelyiType) (p : ℕ) [Fact p.Prime] :
    T.HasGoodMonomialReduction p =
      (T.HasGoodReduction p ∧ T.belyiPRed p = T.belyiQRed p * X ^ T.d) := by rfl

/-- Explicit polynomial characterization of good monomial reduction: there exists a nonzero
constant $c \in \mathbb{F}_p^\times$ such that $\overline{F}_1 = c X^{k_1}$ and
$\overline{Q} = c$. -/
theorem hasGoodMonomialReduction_iff_exists_const {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    (p : ℕ) [Fact p.Prime] :
    T.HasGoodMonomialReduction p ↔
      ∃ c : ZMod p, c ≠ 0 ∧ T.belyiF1Mod p = C c * X ^ T.k₁ ∧ T.belyiQMod p = C c := by
  rw [hasGoodMonomialReduction_def]
  constructor
  · rintro ⟨_, hmon⟩
    have hPmod : T.belyiPMod p = T.belyiQMod p * X ^ T.d := by
      rw [← belyiGcdMod_mul_belyiPRed h p, ← belyiGcdMod_mul_belyiQRed h p, hmon, mul_assoc]
    have hdegQ : (T.belyiQMod p).natDegree = 0 := by
      have hdeg := congrArg natDegree hPmod
      rw [natDegree_mul (belyiQMod_ne_zero h p) (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hdeg
      have hle := natDegree_belyiPMod_le h p; omega
    set c : ZMod p := (T.belyiQMod p).coeff 0
    have hQeq : T.belyiQMod p = C c := eq_C_of_natDegree_eq_zero hdegQ
    have hc_ne : c ≠ 0 := fun h0 ↦ belyiQMod_ne_zero h p (by rw [hQeq, h0, C_0])
    have hF1eq : T.belyiF1Mod p = C c * X ^ T.k₁ := by
      apply mul_left_cancel₀ (pow_ne_zero T.e₁ (X_ne_zero (R := ZMod p)))
      rw [← belyiPMod_eq_X_pow_mul_belyiF1Mod, hPmod, hQeq, mul_left_comm, ← pow_add,
        k₁_def, Nat.add_sub_of_le h.e₁_le_d]
    exact ⟨c, hc_ne, hF1eq, hQeq⟩
  · rintro ⟨c, hc_ne, hF1, hQ⟩
    have hP : T.belyiPMod p = C c * X ^ T.d := by
      rw [belyiPMod_eq_X_pow_mul_belyiF1Mod, hF1, mul_left_comm, ← pow_add,
        k₁_def, Nat.add_sub_of_le h.e₁_le_d]
    have hcop : IsCoprime (T.belyiPMod p) (T.belyiQMod p) := by
      rw [hQ]; exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc_ne, C_1]⟩
    have hdegP : (T.belyiPMod p).natDegree = T.d := by
      rw [hP, natDegree_C_mul hc_ne, natDegree_X_pow]
    have hgood : T.HasGoodReduction p := (hasGoodReduction_iff h p).mpr ⟨hcop, hdegP⟩
    have hmon : T.belyiPRed p = T.belyiQRed p * X ^ T.d := by
      apply mul_left_cancel₀ (belyiGcdMod_ne_zero h p)
      rw [belyiGcdMod_mul_belyiPRed h p, ← mul_assoc, belyiGcdMod_mul_belyiQRed h p, hP, hQ]
    exact ⟨hgood, hmon⟩

/-- Coefficient-divisibility consequences of good monomial reduction (for Eisenstein criteria). -/
lemma HasGoodMonomialReduction.coeff_belyiF1Int {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {p : ℕ} [Fact p.Prime] (hm : T.HasGoodMonomialReduction p) :
    ¬ (p : ℤ) ∣ T.belyiF1Int.coeff T.k₁ ∧ ∀ i < T.k₁, (p : ℤ) ∣ T.belyiF1Int.coeff i := by
  rcases (hasGoodMonomialReduction_iff_exists_const h p).mp hm with ⟨c, hc_ne, hF1, _⟩
  constructor
  · intro hdvd
    have h0 : (T.belyiF1Mod p).coeff T.k₁ = 0 := by
      rw [belyiF1Mod_def, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [hF1, coeff_C_mul, coeff_X_pow_self, mul_one] at h0
    exact hc_ne h0
  · intro i hi
    have h0 : (T.belyiF1Mod p).coeff i = 0 := by
      rw [hF1, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    rw [belyiF1Mod_def, coeff_map] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

lemma HasGoodMonomialReduction.coeff_belyiQInt {T : BelyiType} (h : T.IsGenusZeroSingleCycle)
    {p : ℕ} [Fact p.Prime] (hm : T.HasGoodMonomialReduction p) :
    ¬ (p : ℤ) ∣ T.belyiQInt.coeff 0 ∧ ∀ j, 1 ≤ j → (p : ℤ) ∣ T.belyiQInt.coeff j := by
  rcases (hasGoodMonomialReduction_iff_exists_const h p).mp hm with ⟨c, hc_ne, _, hQ⟩
  constructor
  · intro hdvd
    have h0 : (T.belyiQMod p).coeff 0 = 0 := by
      rw [belyiQMod_def, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [hQ, coeff_C_zero] at h0
    exact hc_ne h0
  · intro j hj
    have h0 : (T.belyiQMod p).coeff j = 0 := by
      rw [hQ, coeff_C, ite_eq_right (by omega : j ≠ 0)]
    rw [belyiQMod_def, coeff_map] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

private lemma not_dvd_choose_of_lt {p a b : ℕ} (hp : Nat.Prime p) (hab : b ≤ a) (ha : a < p) :
    ¬ p ∣ a.choose b := by
  intro hdvd
  have hfac : a.choose b ∣ a.factorial :=
    ⟨b.factorial * (a - b).factorial, by
      have := Nat.choose_mul_factorial_mul_factorial hab; linarith⟩
  have hp_le : p ≤ a := hp.dvd_factorial.mp (hdvd.trans hfac)
  omega

/-- Prime threshold criterion for good separable reduction: every prime $p > d$ has good separable
reduction. -/
theorem hasGoodSeparableReduction_of_gt {T : BelyiType} (h : T.IsGenusZeroSingleCycle) {p : ℕ}
    [Fact p.Prime] (hp : T.d < p) : T.HasGoodSeparableReduction p := by
  have hprime : Nat.Prime p := Fact.out
  have hgdvd : T.belyiContentGcd ∣ T.d.choose T.k₃ := by
    have h1 := belyiContentGcd_dvd_QRaw_coeff T T.k₃
    rw [belyiQRaw_def, coeff_k₃_padeJacobiQ] at h1
    exact Int.ofNat_dvd.mp h1
  have hg_ndvd : ¬ p ∣ T.belyiContentGcd := fun hdiv ↦
    not_dvd_choose_of_lt hprime (Nat.sub_le _ _) hp (hdiv.trans hgdvd)
  have hg_ne : (T.belyiContentGcd : ZMod p) ≠ 0 := fun h0 ↦
    hg_ndvd ((ZMod.natCast_eq_zero_iff T.belyiContentGcd p).mp h0)
  have hPraw : C (T.belyiContentGcd : ZMod p) * T.belyiPMod p =
      X ^ T.e₁ * padeJacobiF1 (R := ZMod p) T.d T.k₁ T.k₃ := by
    have hm := congrArg (_root_.Polynomial.map (Int.castRingHom (ZMod p)))
      (C_belyiContentGcd_mul_belyiPInt T)
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, belyiPRaw_def, belyiF1Raw_def,
      _root_.Polynomial.map_mul, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
      map_padeJacobiF1] at hm
    simpa [belyiPMod_def] using hm
  have hQraw : C (T.belyiContentGcd : ZMod p) * T.belyiQMod p =
      padeJacobiQ (R := ZMod p) T.d T.k₁ T.k₃ := by
    have hm := congrArg (_root_.Polynomial.map (Int.castRingHom (ZMod p)))
      (C_belyiContentGcd_mul_belyiQInt T)
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, belyiQRaw_def, map_padeJacobiQ] at hm
    simpa [belyiQMod_def] using hm
  have hcW : (T.wronskianConst : ZMod p) ≠ 0 := by
    rw [wronskianConst_def]; push_cast
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact fun h0 ↦ by
        have := (ZMod.natCast_eq_zero_iff T.e₃ p).mp h0
        have := Nat.le_of_dvd h.one_le_e₃ this; have := h.e₃_le_d; omega
    · exact fun h0 ↦ not_dvd_choose_of_lt hprime (by have := h.k₁_lt_e₃; omega)
        (by have := h.e₃_le_d; omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    · exact fun h0 ↦ not_dvd_choose_of_lt hprime (Nat.sub_le _ _) hp
        ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hQ0 : (padeJacobiQ (R := ZMod p) T.d T.k₁ T.k₃).eval 0 ≠ 0 := by
    rw [eval_zero_padeJacobiQ,
      show T.d - 1 - T.k₁ = T.e₁ - 1 by have := h.e₁_le_d; rw [k₁_def]; omega]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fun h0 ↦ ?_
    exact not_dvd_choose_of_lt hprime (by have := h.k₃_lt_e₁; omega)
      (by have := h.e₁_le_d; omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hQ1 : (padeJacobiQ (R := ZMod p) T.d T.k₁ T.k₃).eval 1 ≠ 0 := by
    rw [eval_one_padeJacobiQ h, belyiNormConst_def]
    intro h0
    exact not_dvd_choose_of_lt hprime (by have := h.k₁_add_k₃_add_one_eq_e₂; omega)
      (by have := h.e₂_le_d; omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hcop_raw := isCoprime_X_pow_mul_padeJacobiF1_padeJacobiQ (K := ZMod p) h hcW hQ0 hQ1
  rw [← hPraw, ← hQraw] at hcop_raw
  have hcop : IsCoprime (T.belyiPMod p) (T.belyiQMod p) :=
    (isCoprime_mul_unit_left_left (isUnit_C.mpr hg_ne.isUnit) _ _).mp
      ((isCoprime_mul_unit_left_right (isUnit_C.mpr hg_ne.isUnit) _ _).mp hcop_raw)
  have hdegP : (T.belyiPMod p).natDegree = T.d := by
    refine le_antisymm (natDegree_belyiPMod_le h p) ?_
    rw [← natDegree_C_mul hg_ne, hPraw]
    refine le_natDegree_of_ne_zero ?_
    have hd_eq : T.d = T.k₁ + T.e₁ := by have := h.e₁_le_d; rw [k₁_def]; omega
    have hcoeff : (X ^ T.e₁ * padeJacobiF1 (R := ZMod p) T.d T.k₁ T.k₃).coeff T.d =
        (X ^ T.e₁ * padeJacobiF1 (R := ZMod p) T.d T.k₁ T.k₃).coeff (T.k₁ + T.e₁) := by
      rw [hd_eq]
    rw [hcoeff, coeff_X_pow_mul, coeff_k₁_padeJacobiF1,
      show T.d - 1 - T.k₃ = T.e₃ - 1 by have := h.e₃_le_d; rw [k₃_def]; omega]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fun h0 ↦ ?_
    exact not_dvd_choose_of_lt hprime (by have := h.k₁_lt_e₃; omega)
      (by have := h.e₃_le_d; omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hgood : T.HasGoodReduction p := (hasGoodReduction_iff h p).mpr ⟨hcop, hdegP⟩
  refine (hasGoodSeparableReduction_iff h p).mpr ⟨hgood, ?_⟩
  intro hW0
  have hWraw := wronskian_X_pow_mul_padeJacobiF1_padeJacobiQ (R := ZMod p) h
  rw [← hPraw, ← hQraw, wronskian_C_mul_left, wronskian_C_mul_right, hW0, mul_zero,
    mul_zero] at hWraw
  have hX1_ne : (X - 1 : (ZMod p)[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero 1
  have hne : C ((-1 : ZMod p) ^ (T.k₁ + 1) * (T.wronskianConst : ZMod p)) *
      X ^ (T.e₁ - 1) * (X - 1) ^ (T.e₂ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcW))
      (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ hX1_ne)
  exact hne hWraw.symm

/-- Bidirectional good monomial reduction criterion: writing $d = p^n d'$ with $p \nmid d'$, $f$
has good monomial reduction at $p$ if and only if $e_2 \le p^n$. -/
theorem hasGoodMonomialReduction_iff_of_eq_pow_mul {T : BelyiType}
    (h : T.IsGenusZeroSingleCycle) {p n d' : ℕ} [Fact p.Prime] (hd : T.d = p ^ n * d')
    (hd' : ¬ p ∣ d') : T.HasGoodMonomialReduction p ↔ T.e₂ ≤ p ^ n := by
  have hd'_ne : (d' : ZMod p) ≠ 0 := fun h0 ↦ hd' ((ZMod.natCast_eq_zero_iff d' p).mp h0)
  have hfrobenius : ((X : (ZMod p)[X]) ^ d' - 1) ^ (p ^ n) = X ^ T.d - 1 := by
    rw [sub_pow_char_pow (R := (ZMod p)[X]) (p := p), ← pow_mul, one_pow, mul_comm d', ← hd]
  rw [hasGoodMonomialReduction_iff_exists_const h p]
  constructor
  · rintro ⟨c, hc_ne, hF1, hQ⟩
    have hPQ : T.belyiPMod p - T.belyiQMod p = C c * (X ^ T.d - 1) := by
      rw [belyiPMod_eq_X_pow_mul_belyiF1Mod, hF1, hQ, mul_left_comm, ← pow_add,
        k₁_def, Nat.add_sub_of_le h.e₁_le_d, mul_sub, mul_one]
    have hdvd1 : (X - 1 : (ZMod p)[X]) ^ T.e₂ ∣ X ^ T.d - 1 := by
      refine ⟨C c⁻¹ * T.belyiF2Mod p, ?_⟩
      have hfac := belyiPMod_sub_belyiQMod_eq h p
      rw [hPQ] at hfac
      have hinv : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc_ne, C_1]
      linear_combination C c⁻¹ * hfac - (X ^ T.d - 1) * hinv
    rcases (dvd_iff_isRoot (p := (X : (ZMod p)[X]) ^ d' - 1) (a := 1)).mpr (by simp) with
      ⟨S, hS⟩
    rw [C_1] at hS
    have hS1 : S.eval 1 ≠ 0 := by
      have hderiv := congrArg derivative hS
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
        derivative_sub, derivative_X, derivative_one, sub_zero, one_mul] at hderiv
      have hev := congrArg (eval (1 : ZMod p)) hderiv
      simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, eval_add, eval_sub,
        eval_one, sub_self, zero_mul, add_zero] at hev
      rw [← hev]; exact hd'_ne
    by_contra hlt
    have hle : p ^ n + 1 ≤ T.e₂ := by omega
    have hdvd2 : (X - 1 : (ZMod p)[X]) ^ (p ^ n) * (X - 1) ∣
        (X - 1) ^ (p ^ n) * S ^ (p ^ n) := by
      rw [← pow_succ, ← mul_pow, ← hS, hfrobenius]
      exact (pow_dvd_pow _ hle).trans hdvd1
    have hX1_ne : (X - 1 : (ZMod p)[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero 1
    have hdvdS : (X - 1 : (ZMod p)[X]) ∣ S ^ (p ^ n) := by
      rcases hdvd2 with ⟨U, hU⟩
      exact ⟨U, mul_left_cancel₀ (pow_ne_zero (p ^ n) hX1_ne) (by linear_combination hU)⟩
    have h0 : (S ^ (p ^ n)).eval 1 = 0 := by
      rw [← C_1] at hdvdS; exact dvd_iff_isRoot.mp hdvdS
    rw [eval_pow] at h0
    exact pow_ne_zero _ hS1 h0
  · intro he₂
    have hdvd1 : (X - 1 : (ZMod p)[X]) ^ T.e₂ ∣ X ^ T.d - 1 := by
      rw [← hfrobenius]
      have hX1 : (X - 1 : (ZMod p)[X]) ∣ X ^ d' - 1 := by
        rw [← C_1]; exact (dvd_iff_isRoot (p := (X : (ZMod p)[X]) ^ d' - 1) (a := 1)).mpr (by simp)
      exact (pow_dvd_pow _ he₂).trans (pow_dvd_pow_of_dvd hX1 (p ^ n))
    set H : (ZMod p)[X] := T.belyiPMod p - X ^ T.d * T.belyiQMod p
    have hdvdX : (X : (ZMod p)[X]) ^ T.e₁ ∣ H := by
      refine dvd_sub ?_ ?_
      · rw [belyiPMod_eq_X_pow_mul_belyiF1Mod]; exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow X h.e₁_le_d) _
    have hdvdX1 : (X - 1 : (ZMod p)[X]) ^ T.e₂ ∣ H := by
      rw [show H = (T.belyiPMod p - T.belyiQMod p) - (X ^ T.d - 1) * T.belyiQMod p by
        dsimp [H]; ring]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left hdvd1 _)
      rw [belyiPMod_sub_belyiQMod_eq h p]; exact dvd_mul_right _ _
    have hdvdH : (X : (ZMod p)[X]) ^ T.e₁ * (X - 1) ^ T.e₂ ∣ H :=
      (IsCoprime.pow ⟨1, -1, by ring⟩).mul_dvd hdvdX hdvdX1
    have hH0 : H = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdvdH hne
      have hdeg1 : ((X : (ZMod p)[X]) ^ T.e₁ * (X - 1) ^ T.e₂).natDegree = T.e₁ + T.e₂ := by
        compute_degree!
      have hdegH : H.natDegree ≤ T.d + T.k₃ :=
        (natDegree_sub_le _ _).trans (max_le
          ((natDegree_belyiPMod_le h p).trans (Nat.le_add_right _ _))
          (natDegree_mul_le.trans (by
            rw [natDegree_X_pow]; exact Nat.add_le_add_left (natDegree_belyiQMod_le h p) T.d)))
      have := h.two_mul_d_add_one; have := h.e₃_le_d; rw [k₃_def] at hdegH; omega
    have hPeq : T.belyiPMod p = X ^ T.d * T.belyiQMod p := sub_eq_zero.mp hH0
    have hdegQ : (T.belyiQMod p).natDegree = 0 := by
      have hdeg := congrArg natDegree hPeq
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (belyiQMod_ne_zero h p), natDegree_X_pow] at hdeg
      have := natDegree_belyiPMod_le h p; omega
    set c : ZMod p := (T.belyiQMod p).coeff 0
    have hQeq : T.belyiQMod p = C c := eq_C_of_natDegree_eq_zero hdegQ
    have hc_ne : c ≠ 0 := fun h0 ↦ belyiQMod_ne_zero h p (by rw [hQeq, h0, C_0])
    have hF1eq : T.belyiF1Mod p = C c * X ^ T.k₁ := by
      apply mul_left_cancel₀ (pow_ne_zero T.e₁ (X_ne_zero (R := ZMod p)))
      rw [← belyiPMod_eq_X_pow_mul_belyiF1Mod, hPeq, hQeq, mul_left_comm, ← pow_add,
        k₁_def, Nat.add_sub_of_le h.e₁_le_d, mul_comm]
    exact ⟨c, hc_ne, hF1eq, hQeq⟩

/-- Bidirectional good monomial reduction criterion using `Nat.factorization`:
`T.HasGoodMonomialReduction p ↔ T.e₂ ≤ p ^ (T.d.factorization p)`. -/
theorem hasGoodMonomialReduction_iff {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] : T.HasGoodMonomialReduction p ↔ T.e₂ ≤ p ^ (T.d.factorization p) :=
  hasGoodMonomialReduction_iff_of_eq_pow_mul h
    (Nat.ordProj_mul_ordCompl_eq_self T.d p).symm
    (Nat.not_dvd_ordCompl Fact.out (Nat.ne_of_gt h.one_le_d))

end BelyiType

end ReductionCriteria

section ReductionWitnesses

namespace BelyiType

/-- Existence of an abstract Belyi type with good separable reduction (`(3; 2, 2, 3)` at `p = 5`).
-/
private lemma exists_hasGoodSeparableReduction :
    ∃ (T : BelyiType) (p : ℕ) (_ : Fact p.Prime),
      T.IsAbstractBelyiType ∧ T.HasGoodSeparableReduction p := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hab : (⟨3, 2, 2, 3⟩ : BelyiType).IsAbstractBelyiType := by
    rw [isAbstractBelyiType_iff]; decide
  exact ⟨⟨3, 2, 2, 3⟩, 5, inferInstance, hab,
    hasGoodSeparableReduction_of_gt hab.isGenusZeroSingleCycle (by decide)⟩

/-- Existence of an abstract Belyi type with good monomial reduction
(`(3; 2, 2, 3)` at `p = 3`, since `e₂ = 2 ≤ 3¹`). -/
private lemma exists_hasGoodMonomialReduction :
    ∃ (T : BelyiType) (p : ℕ) (_ : Fact p.Prime),
      T.IsAbstractBelyiType ∧ T.HasGoodMonomialReduction p := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hab : (⟨3, 2, 2, 3⟩ : BelyiType).IsAbstractBelyiType := by
    rw [isAbstractBelyiType_iff]; decide
  refine ⟨⟨3, 2, 2, 3⟩, 3, inferInstance, hab, ?_⟩
  exact (hasGoodMonomialReduction_iff_of_eq_pow_mul hab.isGenusZeroSingleCycle
    (n := 1) (d' := 1) (by decide) (by decide)).mpr (by decide)

/-- Existence of an abstract Belyi type without good monomial reduction
(`(3; 2, 2, 3)` at `p = 2`, since `2 ∤ 3` so `2⁰ = 1 < 2 = e₂`). -/
private lemma exists_not_hasGoodMonomialReduction :
    ∃ (T : BelyiType) (p : ℕ) (_ : Fact p.Prime),
      T.IsAbstractBelyiType ∧ ¬ T.HasGoodMonomialReduction p := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hab : (⟨3, 2, 2, 3⟩ : BelyiType).IsAbstractBelyiType := by
    rw [isAbstractBelyiType_iff]; decide
  refine ⟨⟨3, 2, 2, 3⟩, 2, inferInstance, hab, ?_⟩
  rw [hasGoodMonomialReduction_iff_of_eq_pow_mul hab.isGenusZeroSingleCycle
    (n := 0) (d' := 3) (by decide) (by decide)]
  decide

end BelyiType

end ReductionWitnesses

end PaperLib
