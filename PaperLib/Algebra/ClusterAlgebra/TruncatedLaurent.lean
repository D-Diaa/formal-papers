module

public import PaperLib.Algebra.ClusterAlgebra.ScatteringChamber
public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeForward
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ray Wall Automorphism Action and Truncated Formal Laurent Series

This module develops the algebraic wall-crossing machinery needed to evaluate cluster scattering
automorphisms on initial torus monomials as truncated formal Laurent series:

1. `PaperLib.ClusterAlgebra.exp_smul_rayWallLie_apply`: explicit binomial operator action of
   `expMap hB₀ hU ((ε : ℚ) • rayWallLie 1 L a)` along any nonzero direction `a : I → ℕ` for a
   unimodular skew-symmetrizable matrix `(B₀, d)`.
2. `PaperLib.ClusterAlgebra.TruncLaurent`: degree-`≤ L` truncated formal power series over
   `AddMonoidAlgebra ℚ (I → ℤ)`, together with the polynomial embedding `mvPolyToTrunc`,
   injectivity on polynomials of total degree `≤ L`, and unit-leading-term cancellation.
3. `PaperLib.ClusterAlgebra.evalTrunc`, `PaperLib.ClusterAlgebra.evalTrunc_mul_rayWall_zero`, and
   `PaperLib.ClusterAlgebra.evalTrunc_mul_rayWall_one`: multiplicative evaluation of lifted
   scattering group elements and exact wall-crossing formulas.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. **31** (2018), no. 2, 497--608, Section 1 and Section 5.
  DOI: `10.1090/jams/890`.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix TauCeti

/-! ### 1. Explicit Operator Action of Ray Wall Automorphisms -/

section RayWallAction

private lemma smul_natVec_inj {I : Type*} {a : I → ℕ} (ha : a ≠ 0) {r₁ r₂ : ℕ}
    (h : r₁ • a = r₂ • a) : r₁ = r₂ := by
  have hex : ∃ i : I, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 := congr_fun h i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) h1

private lemma expDeg_pos_of_ne_zero {I : Type*} [Fintype I] {a : I → ℕ} (ha : a ≠ 0) :
    0 < expDeg a :=
  expDeg_pos_iff.mpr ha

private lemma weightedDot_self_pStar {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (v : I → ℤ) :
    weightedDot d v (pStar B₀ v) = 0 := by
  have h1 : weightedDot d v (pStar B₀ v) = -weightedDot d v (pStar B₀ v) := by
    simp only [weightedDot_def, pStar_apply, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib,
      neg_neg]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hskew := hB₀.mul_apply i j
    have : d i * B₀ i j = -(d j * B₀ j i) := by linarith
    calc -(d i * v i * (B₀ i j * v j)) = -(v i * (d i * B₀ i j) * v j) := by ring
      _ = -(v i * (-(d j * B₀ j i)) * v j) := by rw [this]
      _ = d j * v j * (B₀ j i * v i) := by ring
  linarith

private def rayShiftOp {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (a : I → ℕ) : TruncOp1 B₀ L where
  toFun n _ := if n = a ∧ expDeg a ≤ L then 1 else 0
  zero_of_gt n _ h := by
    split_ifs with hc
    · rw [hc.1] at h; omega
    · rfl

private lemma rayShiftOp_pow_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (a : I → ℕ) (r : ℕ) (n : I → ℕ) (m : I → ℤ) :
    (rayShiftOp B₀ L a ^ r).toFun n m =
      if n = r • a ∧ expDeg n ≤ L then 1 else 0 := by
  induction r generalizing n m with
  | zero =>
    simp only [pow_zero, TruncOp1.one_apply, zero_smul]
    by_cases h0 : n = 0
    · subst h0; simp [expDeg_def]
    · simp [h0]
  | succ r ih =>
    rw [pow_succ, TruncOp1.mul_apply]
    by_cases hL : expDeg n ≤ L
    · simp only [hL, ↓reduceIte, and_true]
      by_cases hle : a ≤ n
      · rw [Finset.sum_eq_single a]
        · rw [ih]
          simp only [rayShiftOp]
          have haL : expDeg a ≤ L := le_trans (expDeg_le_of_le hle) hL
          have hsubL : expDeg (n - a) ≤ L := le_trans (expDeg_sub_of_le hle ▸ Nat.sub_le _ _) hL
          simp only [haL, and_true, ↓reduceIte, one_mul, hsubL]
          have hiff : n - a = r • a ↔ n = (r + 1) • a := by
            constructor
            · intro hsub
              rw [← natVec_add_sub_cancel hle, hsub, add_smul, one_smul, add_comm]
            · intro hEq
              rw [hEq, add_smul, one_smul, add_comm, natVec_add_sub_cancel_left]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        · intro b _ hba
          simp [rayShiftOp, hba]
        · intro h; exact absurd (mem_boxFinset.mpr hle) h
      · rw [Finset.sum_eq_zero]
        · have hne : n ≠ (r + 1) • a := by
            intro hEq
            apply hle
            intro i
            rw [hEq, Pi.smul_apply, smul_eq_mul]
            exact Nat.le_mul_of_pos_left (a i) (Nat.succ_pos r)
          simp only [hne, ↓reduceIte]
        · intro b hb
          have hba : b ≠ a := fun hEq ↦ hle (hEq ▸ mem_boxFinset.mp hb)
          simp [rayShiftOp, hba]
    · simp only [hL, ↓reduceIte, and_false]

private lemma rayShiftOp_pow_succ_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (L : ℕ) {a : I → ℕ} (ha : a ≠ 0) :
    rayShiftOp B₀ L a ^ (L + 1) = 0 := by
  ext n m
  rw [rayShiftOp_pow_apply B₀ L a, TruncOp1.zero_apply]
  split_ifs with hc
  · exfalso
    have hdeg : expDeg n = (L + 1) * expDeg a := by rw [hc.1, expDeg_nsmul]
    have hpos : 1 ≤ expDeg a := expDeg_pos_of_ne_zero ha
    nlinarith [hc.2]
  · rfl

private def rayCoordOp {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ)
    (a : I → ℕ) (ε : ℤ) : TruncOp1 B₀ L where
  toFun n m := if n = 0 then ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) else 0
  zero_of_gt n _ h := by
    split_ifs with h0
    · subst h0; simp [expDeg_def] at h
    · rfl

private lemma rayCoordOp_pow_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ) (a : I → ℕ) (ε : ℤ) (s : ℕ) (A : TruncOp1 B₀ L)
    (n : I → ℕ) (m : I → ℤ) (hL : expDeg n ≤ L) :
    (rayCoordOp B₀ d L a ε ^ s * A).toFun n m =
      ((ε * weightedDot d (toIntVec a) (m + pStar B₀ (toIntVec n)) : ℤ) : ℚ) ^ s *
        A.toFun n m := by
  induction s generalizing A with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_assoc, ih (rayCoordOp B₀ d L a ε * A)]
    rw [TruncOp1.mul_apply]
    simp only [hL, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp only [natVec_sub_self, rayCoordOp, ↓reduceIte]
      ring
    · intro b _ hbn
      have hne : n - b ≠ 0 := by
        intro h0
        apply hbn
        have hle : b ≤ n := mem_boxFinset.mp (by assumption)
        have := natVec_add_sub_cancel hle
        rw [h0, add_zero] at this
        exact this
      simp [rayCoordOp, hne]
    · intro h; exact absurd (mem_boxFinset.mpr le_rfl) h

private lemma commute_rayCoordOp_rayShiftOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (L : ℕ)
    (a : I → ℕ) (ε : ℤ) :
    Commute (rayCoordOp B₀ d L a ε) (rayShiftOp B₀ L a) := by
  ext n m
  by_cases hL : expDeg n ≤ L
  · rw [TruncOp1.mul_apply, TruncOp1.mul_apply]
    simp only [hL, ↓reduceIte]
    rw [Finset.sum_eq_single n, Finset.sum_eq_single (0 : I → ℕ)]
    · simp only [natVec_sub_self, natVec_sub_zero, rayCoordOp, ↓reduceIte, toIntVec_zero,
        pStar_zero, add_zero, rayShiftOp]
      split_ifs with hc
      · rw [hc.1, weightedDot_add_right, weightedDot_self_pStar hB₀, add_zero]; ring
      · ring
    · intro b _ hb0; simp [rayCoordOp, hb0]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
    · intro b hb hbn
      have hne : n - b ≠ 0 := by
        intro h0; apply hbn
        have := natVec_add_sub_cancel (mem_boxFinset.mp hb)
        rw [h0, add_zero] at this; exact this
      simp [rayCoordOp, hne]
    · intro h; exact absurd (mem_boxFinset.mpr le_rfl) h
  · rw [TruncOp1.mul_apply, TruncOp1.mul_apply]; simp [hL]

private lemma truncOp1_sum_apply {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {α : Type*} (s : Finset α) (f : α → TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (∑ x ∈ s, f x).toFun n m = ∑ x ∈ s, (f x).toFun n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma poly_sum_coeff {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (r : ℕ) :
    (∑ x ∈ s, f x).coeff r = ∑ x ∈ s, (f x).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

private lemma aeval_rayShiftOp_apply {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (L : ℕ) {a : I → ℕ} (ha : a ≠ 0) (p : Polynomial ℚ)
    (n : I → ℕ) (m : I → ℤ) :
    (Polynomial.aeval (rayShiftOp B₀ L a) p).toFun n m =
      @dite _ (∃ r : ℕ, n = r • a ∧ expDeg n ≤ L) (Classical.propDecidable _)
        (fun h ↦ p.coeff (Classical.choose h)) (fun _ ↦ 0) := by
  set U := rayShiftOp B₀ L a
  have hnil : U ^ (L + 1) = 0 := rayShiftOp_pow_succ_eq_zero B₀ L ha
  let q : Polynomial ℚ := ∑ r ∈ Finset.range (L + 1), Polynomial.C (p.coeff r) * Polynomial.X ^ r
  have hmod : polyModEq L p q := by
    intro r hr
    rw [poly_sum_coeff, Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbr]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  have heval : Polynomial.aeval U p = ∑ r ∈ Finset.range (L + 1), p.coeff r • U ^ r := by
    rw [aeval_eq_of_polyModEq hnil hmod, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  rw [heval, truncOp1_sum_apply]
  split_ifs with h
  · set r₀ := Classical.choose h
    have hr₀ : n = r₀ • a ∧ expDeg n ≤ L := Classical.choose_spec h
    have hr₀L : r₀ ≤ L := by
      have hdeg : expDeg n = r₀ * expDeg a := by rw [hr₀.1, expDeg_nsmul]
      have hpos : 1 ≤ expDeg a := expDeg_pos_of_ne_zero ha
      nlinarith [hr₀.2]
    rw [Finset.sum_eq_single r₀]
    · rw [TruncOp1.smul_apply]
      change p.coeff r₀ * (rayShiftOp B₀ L a ^ r₀).toFun n m = p.coeff r₀
      rw [rayShiftOp_pow_apply B₀ L a]
      have hle : expDeg (r₀ • a) ≤ L := hr₀.1 ▸ hr₀.2
      simp only [hr₀.1, hle, and_self, ↓reduceIte, mul_one]
    · intro r _ hrr₀
      have hne : n ≠ r • a := fun hEq ↦ hrr₀ (smul_natVec_inj ha (hEq.symm.trans hr₀.1))
      simp only [U, TruncOp1.smul_apply, rayShiftOp_pow_apply B₀ L a, hne, false_and,
        ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀L)) hmem
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬(n = r • a ∧ expDeg n ≤ L) := fun hc ↦ h ⟨r, hc⟩
    simp only [U, TruncOp1.smul_apply, rayShiftOp_pow_apply B₀ L a, hnot, ↓reduceIte,
      mul_zero]

/-- Explicit binomial operator action of `expMap hB₀ hU ((ε : ℚ) • rayWallLie 1 L a)` along any
nonzero ray `a : I → ℕ` for a unimodular skew-symmetrizable matrix `(B₀, d)`. -/
theorem exp_smul_rayWallLie_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (L : ℕ) {a : I → ℕ} (ha : a ≠ 0) (ε : ℤ) (n : I → ℕ) (m : I → ℤ) :
    (expMap hB₀ hU ((ε : ℚ) • rayWallLie 1 L a)).op.toFun n m =
      @dite _ (∃ r : ℕ, n = r • a ∧ expDeg n ≤ L) (Classical.propDecidable _)
        (fun h ↦ descBinom (ε * weightedDot d (toIntVec a) m) (Classical.choose h))
        (fun _ ↦ 0) := by
  rw [expMap_op]
  set U := rayShiftOp B₀ L a
  set C := rayCoordOp B₀ d L a ε
  set A := Polynomial.aeval U (logPoly L)
  have hcomm : Commute C A := commute_aeval_right (commute_rayCoordOp_rayShiftOp hB₀ L a ε) _
  have hlie : lieOp B₀ d L ((ε : ℚ) • rayWallLie 1 L a) = C * A := by
    ext n' m'
    by_cases hL : expDeg n' ≤ L
    · have hmul := rayCoordOp_pow_mul_apply B₀ d L a ε 1 A n' m' hL
      rw [pow_one, pow_one] at hmul
      rw [hmul, aeval_rayShiftOp_apply B₀ L ha, lieOp_apply, ScatteringLie.smul_coeff]
      split_ifs with h
      · set r := Classical.choose h
        have hr : n' = r • a ∧ expDeg n' ≤ L := Classical.choose_spec h
        have hrL : r ≤ L := by
          have hdeg : expDeg n' = r * expDeg a := by rw [hr.1, expDeg_nsmul]
          have hpos : 1 ≤ expDeg a := expDeg_pos_of_ne_zero ha
          nlinarith [hr.2]
        have hp0 : weightedDot d (toIntVec a) (pStar B₀ (toIntVec n')) = 0 := by
          rw [hr.1, toIntVec_nsmul, pStar_smul, weightedDot_smul_right,
            weightedDot_self_pStar hB₀, mul_zero]
        rw [weightedDot_add_right, hp0, add_zero, coeff_logPoly]
        by_cases hr0 : r = 0
        · have hn'0 : n' = 0 := by rw [hr.1, hr0, zero_smul]
          subst hn'0
          simp [hr0, (rayWallLie 1 L a).coeff_zero]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          simp only [hr1, hrL, and_self, ↓reduceIte]
          rw [hr.1, rayWallLie_coeff_smul 1 L ha hr1 (hr.1 ▸ hr.2),
            toIntVec_nsmul, weightedDot_smul_left]
          have hrq : (r : ℚ) ≠ 0 := by positivity
          push_cast
          field_simp
      · have hnot : ¬(∃ r : ℕ, 1 ≤ r ∧ n' = r • a ∧ expDeg n' ≤ L) := by
          rintro ⟨r, _, hEq, hdeg⟩; exact h ⟨r, hEq, hdeg⟩
        rw [rayWallLie_coeff_of_not_ray 1 L a n' hnot]; ring
    · rw [TruncOp1.mul_apply, lieOp_apply, ScatteringLie.smul_coeff]
      simp only [hL, ↓reduceIte]
      have hnot : ¬(∃ r : ℕ, 1 ≤ r ∧ n' = r • a ∧ expDeg n' ≤ L) := by
        rintro ⟨_, _, _, hdeg⟩; exact hL hdeg
      rw [rayWallLie_coeff_of_not_ray 1 L a n' hnot]; simp
  rw [hlie, TruncOp1.exp_def, expPoly_def, map_sum, truncOp1_sum_apply]
  have hterm : ∀ s ∈ Finset.range (L + 1),
      (Polynomial.aeval (C * A) (Polynomial.C (s.factorial : ℚ)⁻¹ * Polynomial.X ^ s)).toFun n m =
        (s.factorial : ℚ)⁻¹ * ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) ^ s *
          (A ^ s).toFun n m := by
    intro s _
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
      TruncOp1.smul_apply, hcomm.mul_pow]
    by_cases hL : expDeg n ≤ L
    · rw [rayCoordOp_pow_mul_apply B₀ d L a ε s (A ^ s) n m hL]
      have hApow : A ^ s = Polynomial.aeval U (logPoly L ^ s) := (map_pow _ _ _).symm
      rw [hApow, aeval_rayShiftOp_apply B₀ L ha]
      split_ifs with h
      · set r := Classical.choose h
        have hr := Classical.choose_spec h
        have hp0 : weightedDot d (toIntVec a) (pStar B₀ (toIntVec n)) = 0 := by
          rw [hr.1, toIntVec_nsmul, pStar_smul, weightedDot_smul_right,
            weightedDot_self_pStar hB₀, mul_zero]
        rw [weightedDot_add_right, hp0, add_zero]
        ring
      · ring
    · rw [TruncOp1.mul_apply]
      simp only [hL, ↓reduceIte, mul_zero]
      have hApow : A ^ s = Polynomial.aeval U (logPoly L ^ s) := (map_pow _ _ _).symm
      rw [hApow, aeval_rayShiftOp_apply B₀ L ha]
      have hnot : ¬(∃ r : ℕ, n = r • a ∧ expDeg n ≤ L) := fun ⟨_, _, hdeg⟩ ↦ hL hdeg
      rw [dite_eq_right hnot, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hcomp : Polynomial.aeval U
      ((expPoly L).comp (Polynomial.C ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) * logPoly L)) =
      ∑ s ∈ Finset.range (L + 1),
        ((s.factorial : ℚ)⁻¹ * ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) ^ s) • A ^ s := by
    rw [Polynomial.aeval_comp, expPoly_def, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_pow, smul_smul]
  have hsum_eq : ∑ s ∈ Finset.range (L + 1),
      (s.factorial : ℚ)⁻¹ * ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) ^ s * (A ^ s).toFun n m =
      (Polynomial.aeval U
        ((expPoly L).comp
          (Polynomial.C ((ε * weightedDot d (toIntVec a) m : ℤ) : ℚ) * logPoly L))).toFun n m := by
    rw [hcomp, truncOp1_sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hsum_eq, aeval_rayShiftOp_apply B₀ L ha]
  split_ifs with h
  · set r := Classical.choose h
    have hr := Classical.choose_spec h
    have hrL : r ≤ L := by
      have hdeg : expDeg n = r * expDeg a := by rw [hr.1, expDeg_nsmul]
      have hpos : 1 ≤ expDeg a := expDeg_pos_of_ne_zero ha
      nlinarith [hr.2]
    exact expPoly_smul_logPoly L (ε * weightedDot d (toIntVec a) m) r hrL
  · rfl

end RayWallAction

/-! ### 2. Truncated Formal Laurent Series and Scattering Evaluation -/

section TruncLaurentRing

/-- Degree-`≤ L` truncated formal power series in `f : I → ℕ` with coefficients in the Laurent
polynomial ring `AddMonoidAlgebra ℚ (I → ℤ)`. -/
@[ext]
structure TruncLaurent (I : Type*) [Fintype I] (L : ℕ) where
  /-- Laurent polynomial coefficient of `f^n`. -/
  coeff : (I → ℕ) → AddMonoidAlgebra ℚ (I → ℤ)
  /-- Truncation vanishing condition above total degree `L`. -/
  zero_of_gt : ∀ n, L < expDeg n → coeff n = 0

noncomputable instance instZeroTruncLaurent {I : Type*} [Fintype I] (L : ℕ) :
    Zero (TruncLaurent I L) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩⟩

noncomputable instance instOneTruncLaurent {I : Type*} [Fintype I] (L : ℕ) :
    One (TruncLaurent I L) :=
  ⟨⟨fun n ↦ if n = 0 then 1 else 0, fun n h ↦ by
    split_ifs with h0
    · subst h0; simp [expDeg_def] at h
    · rfl⟩⟩

noncomputable instance instAddTruncLaurent {I : Type*} [Fintype I] (L : ℕ) :
    Add (TruncLaurent I L) :=
  ⟨fun u v ↦ ⟨fun n ↦ u.coeff n + v.coeff n,
    fun n h ↦ by rw [u.zero_of_gt n h, v.zero_of_gt n h, add_zero]⟩⟩

noncomputable instance instNegTruncLaurent {I : Type*} [Fintype I] (L : ℕ) :
    Neg (TruncLaurent I L) :=
  ⟨fun u ↦ ⟨fun n ↦ -u.coeff n, fun n h ↦ by rw [u.zero_of_gt n h, neg_zero]⟩⟩

noncomputable instance instMulTruncLaurent {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) :
    Mul (TruncLaurent I L) :=
  ⟨fun u v ↦ ⟨fun n ↦ if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * v.coeff (n - a) else 0,
    fun n h ↦ by simp [not_le.mpr h]⟩⟩

noncomputable instance instAddCommGroupTruncLaurent {I : Type*} [Fintype I] (L : ℕ) :
    AddCommGroup (TruncLaurent I L) where
  add_assoc u v w := TruncLaurent.ext (funext fun n ↦ add_assoc _ _ _)
  zero_add u := TruncLaurent.ext (funext fun n ↦ zero_add _)
  add_zero u := TruncLaurent.ext (funext fun n ↦ add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := TruncLaurent.ext (funext fun n ↦ neg_add_cancel _)
  add_comm u v := TruncLaurent.ext (funext fun n ↦ add_comm _ _)

noncomputable instance instCommRingTruncLaurent {I : Type*} [Fintype I] [DecidableEq I]
    (L : ℕ) : CommRing (TruncLaurent I L) where
  left_distrib u v w := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * (v.coeff (n - a) + w.coeff (n - a))
      else 0) = _
    by_cases hL : expDeg n ≤ L
    · change (if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, u.coeff a * (v.coeff (n - a) + w.coeff (n - a)) else 0) =
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * v.coeff (n - a) else 0) +
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * w.coeff (n - a) else 0)
      simp only [hL, ↓reduceIte, mul_add, Finset.sum_add_distrib]
    · change (if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, u.coeff a * (v.coeff (n - a) + w.coeff (n - a)) else 0) =
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * v.coeff (n - a) else 0) +
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * w.coeff (n - a) else 0)
      simp only [hL, ↓reduceIte, add_zero]
  right_distrib u v w := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then ∑ a ∈ boxFinset n, (u.coeff a + v.coeff a) * w.coeff (n - a)
      else 0) = _
    by_cases hL : expDeg n ≤ L
    · change (if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, (u.coeff a + v.coeff a) * w.coeff (n - a) else 0) =
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * w.coeff (n - a) else 0) +
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, v.coeff a * w.coeff (n - a) else 0)
      simp only [hL, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    · change (if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, (u.coeff a + v.coeff a) * w.coeff (n - a) else 0) =
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * w.coeff (n - a) else 0) +
        (if expDeg n ≤ L then ∑ a ∈ boxFinset n, v.coeff a * w.coeff (n - a) else 0)
      simp only [hL, ↓reduceIte, add_zero]
  zero_mul u := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then ∑ a ∈ boxFinset n, 0 * u.coeff (n - a) else 0) = 0
    simp
  mul_zero u := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * 0 else 0) = 0
    simp
  one_mul u := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then
      ∑ a ∈ boxFinset n, (if a = 0 then (1 : AddMonoidAlgebra ℚ (I → ℤ)) else 0) * u.coeff (n - a)
      else 0) = u.coeff n
    by_cases hL : expDeg n ≤ L
    · simp only [hL, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : I → ℕ)]
      · simp
      · intro b _ hb0; simp [hb0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
    · simp only [hL, ↓reduceIte]
      exact (u.zero_of_gt n (lt_of_not_ge hL)).symm
  mul_one u := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    change (if expDeg n ≤ L then
      ∑ a ∈ boxFinset n, u.coeff a * (if n - a = 0 then (1 : AddMonoidAlgebra ℚ (I → ℤ)) else 0)
      else 0) = u.coeff n
    by_cases hL : expDeg n ≤ L
    · simp only [hL, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b hb hbn
        have hne : n - b ≠ 0 := by
          intro h0; apply hbn
          have := natVec_add_sub_cancel (mem_boxFinset.mp hb)
          rw [h0, add_zero] at this; exact this
        simp [hne]
      · intro h; exact absurd (mem_boxFinset.mpr le_rfl) h
    · simp only [hL, ↓reduceIte]
      exact (u.zero_of_gt n (lt_of_not_ge hL)).symm
  mul_assoc u v w := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    by_cases hL : expDeg n ≤ L
    · change (if expDeg n ≤ L then
        ∑ c ∈ boxFinset n,
          (if expDeg c ≤ L then ∑ a ∈ boxFinset c, u.coeff a * v.coeff (c - a) else 0) *
            w.coeff (n - c)
        else 0) =
        if expDeg n ≤ L then
          ∑ a ∈ boxFinset n, u.coeff a *
            (if expDeg (n - a) ≤ L then
              ∑ b ∈ boxFinset (n - a), v.coeff b * w.coeff (n - a - b) else 0)
        else 0
      simp only [hL, ↓reduceIte]
      have hLHS : ∑ c ∈ boxFinset n,
          (if expDeg c ≤ L then ∑ a ∈ boxFinset c, u.coeff a * v.coeff (c - a) else 0) *
            w.coeff (n - c) =
          ∑ c ∈ boxFinset n, ∑ a ∈ boxFinset c, u.coeff a * v.coeff (c - a) * w.coeff (n - c) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcL : expDeg c ≤ L := le_trans (expDeg_le_of_le (mem_boxFinset.mp hc)) hL
        simp only [hcL, ↓reduceIte, Finset.sum_mul]
      have hRHS : ∑ a ∈ boxFinset n, u.coeff a *
          (if expDeg (n - a) ≤ L then
            ∑ b ∈ boxFinset (n - a), v.coeff b * w.coeff (n - a - b) else 0) =
          ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a),
            u.coeff a * v.coeff b * w.coeff (n - a - b) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haL : expDeg (n - a) ≤ L :=
          le_trans (expDeg_sub_of_le (mem_boxFinset.mp ha) ▸ Nat.sub_le _ _) hL
        simp only [haL, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hLHS, hRHS, ← sum_boxFinset_assoc n (fun a b c ↦ u.coeff a * v.coeff b * w.coeff c)]
    · change (if expDeg n ≤ L then _ else 0) = if expDeg n ≤ L then _ else 0
      simp [hL]
  mul_comm u v := by
    refine TruncLaurent.ext (funext fun n ↦ ?_)
    by_cases hL : expDeg n ≤ L
    · change (if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * v.coeff (n - a) else 0) =
        if expDeg n ≤ L then ∑ a ∈ boxFinset n, v.coeff a * u.coeff (n - a) else 0
      simp only [hL, ↓reduceIte]
      rw [sum_boxFinset_symm n (fun a b ↦ u.coeff a * v.coeff b)]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    · change (if expDeg n ≤ L then _ else 0) = if expDeg n ≤ L then _ else 0
      simp [hL]

private lemma truncLaurent_mul_coeff {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    (u v : TruncLaurent I L) (n : I → ℕ) :
    (u * v).coeff n =
      if expDeg n ≤ L then ∑ a ∈ boxFinset n, u.coeff a * v.coeff (n - a) else 0 := rfl

private lemma truncLaurent_add_coeff {I : Type*} [Fintype I] {L : ℕ}
    (u v : TruncLaurent I L) (n : I → ℕ) :
    (u + v).coeff n = u.coeff n + v.coeff n := rfl

private lemma truncLaurent_one_coeff {I : Type*} [Fintype I] {L : ℕ}
    (n : I → ℕ) :
    (1 : TruncLaurent I L).coeff n = if n = 0 then 1 else 0 := rfl

private lemma truncLaurent_zero_coeff {I : Type*} [Fintype I] {L : ℕ}
    (n : I → ℕ) :
    (0 : TruncLaurent I L).coeff n = 0 := rfl

private lemma truncLaurent_intCast_coeff {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ)
    (c : ℤ) (n : I → ℕ) :
    ((c : TruncLaurent I L)).coeff n =
      if n = 0 then AddMonoidAlgebra.single (0 : I → ℤ) (c : ℚ) else 0 := by
  induction c using Int.induction_on with
  | zero => simp [truncLaurent_zero_coeff]
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, truncLaurent_add_coeff, ih, truncLaurent_one_coeff]
    split_ifs with h0
    · rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]; simp
    · simp
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    change (((-k : ℤ) : TruncLaurent I L).coeff n) + (-(1 : TruncLaurent I L).coeff n) = _
    rw [ih, truncLaurent_one_coeff]
    split_ifs with h0
    · rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_neg,
        ← AddMonoidAlgebra.single_add]; simp [sub_eq_add_neg]
    · simp

/-- Left cancellation in `TruncLaurent I L` by any element whose degree-`0` term is a Laurent
monomial `AddMonoidAlgebra.single g 1`. -/
theorem truncLaurent_mul_left_cancel {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    {u v w : TruncLaurent I L} {g : I → ℤ} (hu : u.coeff 0 = AddMonoidAlgebra.single g 1)
    (h : u * v = u * w) : v = w := by
  suffices hd : ∀ d : TruncLaurent I L, u * d = 0 → d = 0 by
    have h0 : u * (v - w) = 0 := by rw [mul_sub, h, sub_self]
    exact sub_eq_zero.mp (hd (v - w) h0)
  intro d hd
  have hstrong : ∀ k : ℕ, ∀ n : I → ℕ, expDeg n = k → d.coeff n = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n hdeg
      by_cases hL : expDeg n ≤ L
      · have h0 := congrArg (fun x : TruncLaurent I L ↦ x.coeff n) hd
        rw [truncLaurent_mul_coeff, truncLaurent_zero_coeff] at h0; simp only [hL, ↓reduceIte] at h0
        rw [Finset.sum_eq_single (0 : I → ℕ)] at h0
        · rw [natVec_sub_zero, hu] at h0
          have hmul := congrArg (fun x ↦ AddMonoidAlgebra.single (-g) (1 : ℚ) * x) h0
          rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, one_mul, mul_zero] at hmul
          exact hmul
        · intro a ha ha0
          have hle : a ≤ n := mem_boxFinset.mp ha
          have ha_pos : 0 < expDeg a := expDeg_pos_of_ne_zero ha0
          have hsub_lt : expDeg (n - a) < k := by
            rw [expDeg_sub_of_le hle, hdeg]
            have : expDeg a ≤ k := hdeg ▸ expDeg_le_of_le hle
            omega
          rw [ih (expDeg (n - a)) hsub_lt (n - a) rfl, mul_zero]
        · intro hmem; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) hmem
      · exact d.zero_of_gt n (lt_of_not_ge hL)
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  exact hstrong (expDeg n) n rfl

/-- Constant-degree Laurent monomial `x^g` in `TruncLaurent I L`. -/
noncomputable def xMonomial {I : Type*} [Fintype I] (L : ℕ) (g : I → ℤ) :
    TruncLaurent I L where
  coeff n := if n = 0 then AddMonoidAlgebra.single g 1 else 0
  zero_of_gt n h := by
    split_ifs with h0
    · subst h0; simp [expDeg_def] at h
    · rfl

theorem xMonomial_zero {I : Type*} [Fintype I] (L : ℕ) :
    xMonomial L (0 : I → ℤ) = 1 :=
  TruncLaurent.ext (funext fun n ↦ by
    simp [xMonomial, truncLaurent_one_coeff, AddMonoidAlgebra.one_def])

theorem xMonomial_add {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (g₁ g₂ : I → ℤ) :
    xMonomial L (g₁ + g₂) = xMonomial L g₁ * xMonomial L g₂ := by
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  rw [truncLaurent_mul_coeff]
  by_cases h0 : n = 0
  · subst h0
    have hL : expDeg (0 : I → ℕ) ≤ L := by simp [expDeg_def]
    simp only [hL, ↓reduceIte]; rw [Finset.sum_eq_single (0 : I → ℕ)]
    · simp [xMonomial]
    · intro a ha ha0
      exfalso; exact ha0 (funext fun i ↦ Nat.eq_zero_of_le_zero (mem_boxFinset.mp ha i))
    · intro h; exact absurd (mem_boxFinset.mpr le_rfl) h
  · simp only [xMonomial, h0, ↓reduceIte]
    split_ifs with hL
    · symm
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      by_cases ha0 : a = 0
      · subst ha0; simp [h0]
      · simp [ha0]
    · rfl


/-- Degree-`0` coefficient of `xMonomial L g`. -/
theorem xMonomial_coeff_zero {I : Type*} [Fintype I] (L : ℕ) (g : I → ℤ) :
    (xMonomial L g).coeff 0 = AddMonoidAlgebra.single g 1 := by
  simp [xMonomial]

private lemma xMonomial_mul_coeff {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (g : I → ℤ)
    (u : TruncLaurent I L) (n : I → ℕ) :
    (u * xMonomial L g).coeff n = u.coeff n * AddMonoidAlgebra.single g 1 := by
  rw [truncLaurent_mul_coeff]
  by_cases hL : expDeg n ≤ L
  · simp only [hL, ↓reduceIte]; rw [Finset.sum_eq_single n]
    · simp [xMonomial]
    · intro a ha han
      have hne : n - a ≠ 0 := by
        intro h0; apply han
        have := natVec_add_sub_cancel (mem_boxFinset.mp ha)
        rw [h0, add_zero] at this; exact this
      simp [xMonomial, hne]
    · intro h; exact absurd (mem_boxFinset.mpr le_rfl) h
  · simp only [hL, ↓reduceIte]; rw [u.zero_of_gt n (lt_of_not_ge hL), zero_mul]

/-- Pure `f`-monomial `f^a` in `TruncLaurent I L` (truncated to `0` when `expDeg a > L`). -/
noncomputable def fMonomial {I : Type*} [Fintype I] (L : ℕ) (a : I → ℕ) :
    TruncLaurent I L where
  coeff n := if n = a ∧ expDeg a ≤ L then 1 else 0
  zero_of_gt n h := by
    split_ifs with hc
    · rw [hc.1] at h; omega
    · rfl

private lemma fMonomial_zero {I : Type*} [Fintype I] (L : ℕ) :
    fMonomial L (0 : I → ℕ) = 1 :=
  TruncLaurent.ext (funext fun n ↦ by simp [fMonomial, truncLaurent_one_coeff, expDeg_def])

private lemma fMonomial_add {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (a b : I → ℕ) :
    fMonomial L (a + b) = fMonomial L a * fMonomial L b := by
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  rw [truncLaurent_mul_coeff]
  by_cases hL : expDeg n ≤ L
  · simp only [hL, ↓reduceIte]
    by_cases hle : a ≤ n
    · rw [Finset.sum_eq_single a]
      · have haL : expDeg a ≤ L := le_trans (expDeg_le_of_le hle) hL
        have hsubL : expDeg (n - a) ≤ L := le_trans (expDeg_sub_of_le hle ▸ Nat.sub_le _ _) hL
        simp only [fMonomial, haL, and_true, ↓reduceIte, one_mul]
        have hiff : (n = a + b ∧ expDeg (a + b) ≤ L) ↔ (n - a = b ∧ expDeg b ≤ L) := by
          constructor
          · rintro ⟨hEq, _⟩
            refine ⟨by rw [hEq, natVec_add_sub_cancel_left], ?_⟩
            rw [← natVec_add_sub_cancel_left a b, ← hEq]; exact hsubL
          · rintro ⟨hsub, _⟩
            have hEq : n = a + b := by rw [← hsub, natVec_add_sub_cancel hle]
            exact ⟨hEq, hEq ▸ hL⟩
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      · intro c _ hca; simp [fMonomial, hca]
      · intro h; exact absurd (mem_boxFinset.mpr hle) h
    · rw [Finset.sum_eq_zero]
      · have hne : n ≠ a + b := fun hEq ↦ hle (hEq ▸ fun i ↦ Nat.le_add_right _ _)
        simp [fMonomial, hne]
      · intro c hc
        have hca : c ≠ a := fun hEq ↦ hle (hEq ▸ mem_boxFinset.mp hc)
        simp [fMonomial, hca]
  · simp only [hL, ↓reduceIte]
    simp only [fMonomial]
    split_ifs with hc
    · exfalso; rw [hc.1] at hL; exact hL hc.2
    · rfl

private lemma fMonomial_pow {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (a : I → ℕ) (k : ℕ) :
    fMonomial L a ^ k = fMonomial L (k • a) := by
  induction k with
  | zero => simp [fMonomial_zero]
  | succ k ih => rw [pow_succ, ih, ← fMonomial_add, add_smul, one_smul]

private lemma xMonomial_pow {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (g : I → ℤ) (k : ℕ) :
    xMonomial L g ^ k = xMonomial L ((k : ℤ) • g) := by
  induction k with
  | zero => simp [xMonomial_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← xMonomial_add]
    congr 1; ext i; simp; ring

theorem prod_xMonomial {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (e : I → ℕ) :
    (∏ i : I, xMonomial L (Pi.single i 1) ^ e i) = xMonomial L (toIntVec e) := by
  have hgen : ∀ s : Finset I,
      (∏ i ∈ s, xMonomial L (Pi.single i 1) ^ e i) =
        xMonomial L (fun j ↦ if j ∈ s then (e j : ℤ) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      exact (xMonomial_zero L).symm
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, xMonomial_pow, ← xMonomial_add]
      congr 1; ext j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  have h := hgen Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

theorem prod_fMonomial {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (a : I → ℕ) :
    (∏ i : I, fMonomial L (Pi.single i 1) ^ a i) = fMonomial L a := by
  have hgen : ∀ s : Finset I,
      (∏ i ∈ s, fMonomial L (Pi.single i 1) ^ a i) =
        fMonomial L (fun j ↦ if j ∈ s then a j else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      exact (fMonomial_zero L).symm
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, ih, fMonomial_pow, ← fMonomial_add]
      congr 1; ext j
      by_cases hjx : j = x
      · subst hjx; simp [hx]
      · simp [hjx]
  simpa using hgen Finset.univ

/-- Canonical ring homomorphism `MvPolynomial (I ⊕ I) ℤ →+* TruncLaurent I L` sending
`X (Sum.inl i) ↦ x_i` and `X (Sum.inr i) ↦ f_i`. -/
noncomputable def mvPolyToTrunc {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) :
    MvPolynomial (I ⊕ I) ℤ →+* TruncLaurent I L :=
  MvPolynomial.eval₂Hom (Int.castRingHom (TruncLaurent I L))
    (Sum.elim (fun i ↦ xMonomial L (Pi.single i 1)) (fun i ↦ fMonomial L (Pi.single i 1)))

theorem mvPolyToTrunc_X_inl {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (i : I) :
    mvPolyToTrunc L (MvPolynomial.X (Sum.inl i)) = xMonomial L (Pi.single i 1) := by
  simp [mvPolyToTrunc]

theorem mvPolyToTrunc_X_inr {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (i : I) :
    mvPolyToTrunc L (MvPolynomial.X (Sum.inr i)) = fMonomial L (Pi.single i 1) := by
  simp [mvPolyToTrunc]

private lemma mvPolyToTrunc_monomial_coeff {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ)
    (d : (I ⊕ I) →₀ ℕ) (c : ℤ) (n : I → ℕ) (hL : expDeg n ≤ L) :
    (mvPolyToTrunc L (MvPolynomial.monomial d c)).coeff n =
      if n = (fun i ↦ d (Sum.inr i)) then
        AddMonoidAlgebra.single (fun i ↦ (d (Sum.inl i) : ℤ)) (c : ℚ)
      else 0 := by
  have hprod : mvPolyToTrunc L (MvPolynomial.monomial d c) =
      (c : TruncLaurent I L) *
        xMonomial L (fun i ↦ (d (Sum.inl i) : ℤ)) *
        fMonomial L (fun i ↦ d (Sum.inr i)) := by
    rw [mvPolyToTrunc, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, eq_intCast]
    rw [prod_xMonomial, prod_fMonomial, mul_assoc]
    rfl
  rw [hprod, truncLaurent_mul_coeff]; simp only [hL, ↓reduceIte]
  have hcx : ∀ k : I → ℕ,
      ((c : TruncLaurent I L) * xMonomial L (fun i ↦ (d (Sum.inl i) : ℤ))).coeff k =
      if k = 0 then AddMonoidAlgebra.single (fun i ↦ (d (Sum.inl i) : ℤ)) (c : ℚ) else 0 := by
    intro k
    rw [xMonomial_mul_coeff, truncLaurent_intCast_coeff]
    split_ifs with h0
    · rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    · rw [zero_mul]
  rw [Finset.sum_eq_single (0 : I → ℕ)]
  · rw [hcx 0, natVec_sub_zero]; simp only [↓reduceIte]
    simp only [fMonomial]
    by_cases hEq : n = fun i ↦ d (Sum.inr i)
    · subst hEq; simp [hL]
    · simp [hEq]
  · intro a _ ha0; rw [hcx a]; simp only [ha0, ↓reduceIte, zero_mul]
  · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h

private lemma mvPolyToTrunc_coeff_apply {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ)
    (P : MvPolynomial (I ⊕ I) ℤ) (e n : I → ℕ) (hL : expDeg n ≤ L) :
    ((mvPolyToTrunc L P).coeff n).coeff (toIntVec e) =
      (P.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim e n)) : ℚ) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mvPolyToTrunc_monomial_coeff L d c n hL, MvPolynomial.coeff_monomial]
    by_cases hn : n = fun i ↦ d (Sum.inr i)
    · subst hn
      simp only [↓reduceIte]
      have hiff : (fun i ↦ (d (Sum.inl i) : ℤ)) = toIntVec e ↔
          d = Finsupp.equivFunOnFinite.symm (Sum.elim e (fun i ↦ d (Sum.inr i))) := by
        constructor
        · intro he
          ext (i | i)
          · have hi := congr_fun he i
            simp only [toIntVec_apply, Nat.cast_inj] at hi
            simp [hi]
          · simp
        · intro hd
          ext i
          have hi := congrArg (fun f : (I ⊕ I) →₀ ℕ ↦ f (Sum.inl i)) hd
          simp [toIntVec_apply, hi]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    · simp only [hn, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
      have hne : d ≠ Finsupp.equivFunOnFinite.symm (Sum.elim e n) := by
        intro hd; apply hn; ext i
        have hi := congrArg (fun f : (I ⊕ I) →₀ ℕ ↦ f (Sum.inr i)) hd
        simp [hi]
      simp [hne]
  | add p q hp hq =>
    rw [map_add, truncLaurent_add_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hp, hq, ← Int.cast_add]
    rfl

/-- Injectivity of `mvPolyToTrunc L` on polynomials of total degree at most `L`. -/
theorem mvPolyToTrunc_inj_of_totalDegree_le {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    {P Q : MvPolynomial (I ⊕ I) ℤ} (hP : P.totalDegree ≤ L) (hQ : Q.totalDegree ≤ L)
    (heq : mvPolyToTrunc L P = mvPolyToTrunc L Q) : P = Q := by
  ext d
  let e : I → ℕ := fun i ↦ d (Sum.inl i)
  let n : I → ℕ := fun i ↦ d (Sum.inr i)
  have hd : d = Finsupp.equivFunOnFinite.symm (Sum.elim e n) := by
    ext (i | i) <;> simp [e, n]
  by_cases hL : expDeg n ≤ L
  · have h1 := mvPolyToTrunc_coeff_apply L P e n hL
    have h2 := mvPolyToTrunc_coeff_apply L Q e n hL
    rw [heq, h2, ← hd] at h1
    exact Int.cast_injective h1.symm
  · have hgt : L < d.sum (fun _ k ↦ k) := by
      have hsub : expDeg n ≤ d.sum (fun _ k ↦ k) := by
        rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      omega
    have hP0 : P.coeff d = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)
      omega
    have hQ0 : Q.coeff d = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hP0, hQ0]

/-- Evaluation of a lifted scattering group element `g : ScatteringGroup (unimodularLiftMatrix B₀)`
on the initial character `Sum.elim m_x 0` as a truncated formal Laurent series.
With `x_i ↔ z^{(-e_i, 0)}` and `f_i ↔ z^{(0, -e_i)}`, the term at `n : I → ℕ` has `x`-exponent
`-m_x + B₀ *ᵥ toIntVec n`. -/
noncomputable def evalTrunc {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    (m_x : I → ℤ) : TruncLaurent I L where
  coeff n :=
    AddMonoidAlgebra.single (-m_x + B₀.mulVec (toIntVec n))
      (g.op.toFun (Sum.elim n 0) (Sum.elim m_x 0))
  zero_of_gt n h := by
    have hgt : L < expDeg (Sum.elim n (0 : I → ℕ)) := by
      simpa [expDeg_def, Fintype.sum_sum_type] using h
    rw [g.op.zero_of_gt _ _ hgt, AddMonoidAlgebra.single_zero]

theorem evalTrunc_coeff_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    (m_x : I → ℤ) :
    (evalTrunc L g m_x).coeff 0 = AddMonoidAlgebra.single (-m_x) 1 := by
  have hsum0 : (Sum.elim (0 : I → ℕ) (0 : I → ℕ) : I ⊕ I → ℕ) = 0 := by
    ext (i | i) <;> rfl
  simp [evalTrunc, hsum0, g.map_zero]

theorem evalTrunc_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (m_x : I → ℤ) :
    evalTrunc L (1 : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L) m_x = xMonomial L (-m_x) := by
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  change AddMonoidAlgebra.single (-m_x + B₀.mulVec (toIntVec n))
      (if Sum.elim n (0 : I → ℕ) = 0 then (1 : ℚ) else 0) = _
  by_cases h0 : n = 0
  · subst h0
    have hsum0 : (Sum.elim (0 : I → ℕ) (0 : I → ℕ) : I ⊕ I → ℕ) = 0 := by
      ext (i | i) <;> rfl
    simp [xMonomial, hsum0]
  · have hne : (Sum.elim n (0 : I → ℕ) : I ⊕ I → ℕ) ≠ 0 := fun h ↦
      h0 (funext fun i ↦ congr_fun h (Sum.inl i))
    simp [xMonomial, h0, hne]

theorem evalTrunc_add {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    (m₁ m₂ : I → ℤ) :
    evalTrunc L g (m₁ + m₂) = evalTrunc L g m₁ * evalTrunc L g m₂ := by
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  rw [truncLaurent_mul_coeff]
  have hdeg_eq : expDeg (Sum.elim n (0 : I → ℕ)) = expDeg n := by
    simp [expDeg_def, Fintype.sum_sum_type]
  by_cases hL : expDeg n ≤ L
  · simp only [hL, ↓reduceIte]
    change AddMonoidAlgebra.single (-(m₁ + m₂) + B₀.mulVec (toIntVec n))
      (g.op.toFun (Sum.elim n 0) (Sum.elim (m₁ + m₂) 0)) = _
    have hsum_m : Sum.elim (m₁ + m₂) (0 : I → ℤ) = Sum.elim m₁ 0 + Sum.elim m₂ 0 := by
      ext (i | i) <;> simp
    rw [hsum_m, g.map_add]; simp only [hdeg_eq.symm ▸ hL, ↓reduceIte]
    have hbij : ∑ a ∈ boxFinset (Sum.elim n (0 : I → ℕ)),
        g.op.toFun a (Sum.elim m₁ 0) *
          g.op.toFun (Sum.elim n 0 - a) (Sum.elim m₂ 0) =
        ∑ a ∈ boxFinset n,
          g.op.toFun (Sum.elim a 0) (Sum.elim m₁ 0) *
            g.op.toFun (Sum.elim (n - a) 0) (Sum.elim m₂ 0) := by
      symm
      refine Finset.sum_bij (fun a _ ↦ Sum.elim a 0) ?_ ?_ ?_ ?_
      · intro a ha
        rw [mem_boxFinset] at ha ⊢
        rintro (i | i)
        · exact ha i
        · exact le_rfl
      · intro a₁ _ a₂ _ hEq
        ext i; exact congr_fun hEq (Sum.inl i)
      · intro b hb
        rw [mem_boxFinset] at hb
        refine ⟨fun i ↦ b (Sum.inl i), mem_boxFinset.mpr (fun i ↦ hb (Sum.inl i)), ?_⟩
        ext (i | i)
        · rfl
        · exact (Nat.eq_zero_of_le_zero (hb (Sum.inr i))).symm
      · intro a _
        have hsub : Sum.elim n (0 : I → ℕ) - Sum.elim a 0 = Sum.elim (n - a) 0 := by
          ext (i | i) <;> simp
        rw [hsub]
    rw [hbij]
    have hRHS : ∑ a ∈ boxFinset n, (evalTrunc L g m₁).coeff a * (evalTrunc L g m₂).coeff (n - a) =
        ∑ a ∈ boxFinset n, AddMonoidAlgebra.single (-(m₁ + m₂) + B₀.mulVec (toIntVec n))
          (g.op.toFun (Sum.elim a 0) (Sum.elim m₁ 0) *
            g.op.toFun (Sum.elim (n - a) 0) (Sum.elim m₂ 0)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [evalTrunc, AddMonoidAlgebra.single_mul_single]
      congr 1
      have hadd : toIntVec a + toIntVec (n - a) = toIntVec n := by
        ext i
        have hle : a i ≤ n i := mem_boxFinset.mp ha i
        simp only [Pi.add_apply, toIntVec_apply, Pi.sub_apply]
        omega
      calc (-m₁ + B₀.mulVec (toIntVec a)) + (-m₂ + B₀.mulVec (toIntVec (n - a)))
          = -(m₁ + m₂) + (B₀.mulVec (toIntVec a) + B₀.mulVec (toIntVec (n - a))) := by
            ext i; simp; ring
        _ = -(m₁ + m₂) + B₀.mulVec (toIntVec a + toIntVec (n - a)) := by
            rw [Matrix.mulVec_add]
        _ = -(m₁ + m₂) + B₀.mulVec (toIntVec n) := by rw [hadd]
    rw [hRHS]
    exact map_sum (AddMonoidAlgebra.singleAddHom (-(m₁ + m₂) + B₀.mulVec (toIntVec n))) _ _
  · simp only [hL, ↓reduceIte]
    exact (evalTrunc L g (m₁ + m₂)).zero_of_gt n (lt_of_not_ge hL)

private lemma evalTrunc_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L) :
    evalTrunc L g 0 = 1 := by
  have hmul : evalTrunc L g 0 * evalTrunc L g 0 = evalTrunc L g 0 * 1 := by
    rw [← evalTrunc_add, add_zero, mul_one]
  exact truncLaurent_mul_left_cancel (evalTrunc_coeff_zero L g 0) hmul

theorem evalTrunc_nsmul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    (k : ℕ) (m : I → ℤ) :
    evalTrunc L g ((k : ℤ) • m) = evalTrunc L g m ^ k := by
  induction k with
  | zero => simp [evalTrunc_zero]
  | succ k ih =>
    rw [pow_succ, ← ih, ← evalTrunc_add]
    congr 1; ext i; simp; ring

theorem evalTrunc_sum {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    (s : Finset I) (f : I → (I → ℤ)) :
    evalTrunc L g (∑ i ∈ s, f i) = ∏ i ∈ s, evalTrunc L g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evalTrunc_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, evalTrunc_add, ih]

/-- Invariance of a lifted scattering group element under shifting the `Sum.inr` coordinates of
the character `m`. -/
def InrInvariant {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L) :
    Prop :=
  ∀ (n : I ⊕ I → ℕ) (m : I ⊕ I → ℤ) (m_f : I → ℤ),
    g.op.toFun n (m + Sum.elim (0 : I → ℤ) m_f) = g.op.toFun n m

theorem inrInvariant_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} (L : ℕ) :
    InrInvariant (1 : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L) := by
  intro _ _ _; rfl

theorem inrInvariant_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {g₁ g₂ : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L}
    (h₁ : InrInvariant g₁) (h₂ : InrInvariant g₂) :
    InrInvariant (g₁ * g₂) := by
  intro n m m_f
  change (g₁.op * g₂.op).toFun n (m + Sum.elim (0 : I → ℤ) m_f) = (g₁.op * g₂.op).toFun n m
  rw [TruncOp1.mul_apply, TruncOp1.mul_apply]
  split_ifs with hL
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h₂ a m m_f,
      show m + Sum.elim (0 : I → ℤ) m_f + pStar (unimodularLiftMatrix B₀) (toIntVec a) =
      (m + pStar (unimodularLiftMatrix B₀) (toIntVec a)) + Sum.elim (0 : I → ℤ) m_f by
        ext (i | i) <;> (simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr]; ring),
      h₁]
  · rfl

/-- Every skew-symmetric matrix `B₀ᵀ = -B₀` has constant-ones skew-symmetrizer `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_ones_of_skew {I : Type*} {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) :
    B₀.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by
    have h := congr_fun (congr_fun hSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega

theorem inrInvariant_exp_rayWall {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (L : ℕ) {a : I → ℕ} (ha : a ≠ 0) (ε : ℤ) :
    InrInvariant (expMap
      (isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew))
      (isUnit_det_unimodularLiftMatrix B₀) ((ε : ℚ) • rayWallLie 1 L (Sum.elim a 0))) := by
  have ha' : (Sum.elim a (0 : I → ℕ) : I ⊕ I → ℕ) ≠ 0 := fun h ↦
    ha (funext fun i ↦ congr_fun h (Sum.inl i))
  intro n m m_f
  rw [exp_smul_rayWallLie_apply _ _ L ha' ε, exp_smul_rayWallLie_apply _ _ L ha' ε]
  have hdot : weightedDot (unimodularLiftSymmetrizer (fun _ ↦ 1))
      (toIntVec (Sum.elim a (0 : I → ℕ))) (m + Sum.elim (0 : I → ℤ) m_f) =
      weightedDot (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (toIntVec (Sum.elim a (0 : I → ℕ))) m := by
    simp [weightedDot_def, Fintype.sum_sum_type, toIntVec_apply]
  rw [hdot]

private lemma pStar_unimodularLift_elim_zero {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (v : I → ℤ) :
    pStar (unimodularLiftMatrix B₀) (Sum.elim v 0) =
      Sum.elim (-B₀.mulVec v) (-v) := by
  ext (i | i)
  · simp [pStar_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  · rw [pStar_apply, Fintype.sum_sum_type]
    simp only [unimodularLiftMatrix_inr_inl, unimodularLiftMatrix_inr_inr, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Wall-crossing action on `evalTrunc` when `ε * (a ⬝ᵥ m_x) = 0`: the series is unchanged. -/
theorem evalTrunc_mul_rayWall_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (L : ℕ)
    (g : ScatteringGroup (unimodularLiftMatrix B₀)
      (unimodularLiftSymmetrizer (fun _ ↦ 1)) L)
    {a : I → ℕ} (ha : a ≠ 0) (ε : ℤ) (m_x : I → ℤ)
    (hdot0 : ε * weightedDot (fun _ ↦ 1) (toIntVec a) m_x = 0) :
    evalTrunc L (g * expMap
      (isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew))
      (isUnit_det_unimodularLiftMatrix B₀) ((ε : ℚ) • rayWallLie 1 L (Sum.elim a 0))) m_x =
      evalTrunc L g m_x := by
  set W := expMap (isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew))
    (isUnit_det_unimodularLiftMatrix B₀) ((ε : ℚ) • rayWallLie 1 L (Sum.elim a 0))
  have ha' : (Sum.elim a (0 : I → ℕ) : I ⊕ I → ℕ) ≠ 0 := fun h ↦
    ha (funext fun i ↦ congr_fun h (Sum.inl i))
  have hW : ∀ b : I ⊕ I → ℕ, W.op.toFun b (Sum.elim m_x 0) = if b = 0 then 1 else 0 := by
    intro b
    rw [exp_smul_rayWallLie_apply _ _ L ha' ε]
    have hwd : ε * weightedDot (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (toIntVec (Sum.elim a 0)) (Sum.elim m_x 0) = 0 := by
      simpa [weightedDot_def, Fintype.sum_sum_type, toIntVec_apply] using hdot0
    rw [hwd]
    split_ifs with h hb0 hb0
    · have hr := Classical.choose_spec h
      have hr0 : Classical.choose h = 0 := smul_natVec_inj ha' (by simpa [hb0] using hr.1.symm)
      rw [hr0]; exact descBinom_zero 0
    · have hr := Classical.choose_spec h
      have hr_pos : 0 < Classical.choose h := by
        rcases Nat.eq_zero_or_pos (Classical.choose h) with h0 | hpos
        · exfalso; exact hb0 (by rw [hr.1, h0, zero_smul])
        · exact hpos
      simpa using descBinom_eq_zero_of_gt (N := 0) hr_pos
    · exfalso; exact h ⟨0, by simp [hb0, expDeg_def]⟩
    · rfl
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  change AddMonoidAlgebra.single (-m_x + B₀.mulVec (toIntVec n))
      ((g.op * W.op).toFun (Sum.elim n 0) (Sum.elim m_x 0)) = _
  rw [TruncOp1.mul_apply]
  have hdeg_eq : expDeg (Sum.elim n (0 : I → ℕ)) = expDeg n := by
    simp [expDeg_def, Fintype.sum_sum_type]
  by_cases hL : expDeg n ≤ L
  · simp only [hdeg_eq.symm ▸ hL, ↓reduceIte]; rw [Finset.sum_eq_single (0 : I ⊕ I → ℕ)]
    · rw [hW 0]
      simp only [↓reduceIte, one_mul, natVec_sub_zero, toIntVec_zero, pStar_zero, add_zero]; rfl
    · intro b _ hb0; rw [hW b]; simp only [hb0, ↓reduceIte, zero_mul]
    · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le _)) h
  · simp only [hdeg_eq.symm ▸ hL, ↓reduceIte, AddMonoidAlgebra.single_zero]
    exact ((evalTrunc L g m_x).zero_of_gt n (lt_of_not_ge hL)).symm

/-- Wall-crossing action on `evalTrunc` when `ε * (a ⬝ᵥ m_x) = 1`, `expDeg a ≤ L`, and `g` is
`InrInvariant`: adds `evalTrunc L g (m_x - B₀ *ᵥ toIntVec a) * fMonomial L a`. -/
theorem evalTrunc_mul_rayWall_one {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (L : ℕ)
    {g : ScatteringGroup (unimodularLiftMatrix B₀) (unimodularLiftSymmetrizer (fun _ ↦ 1)) L}
    (hg : InrInvariant g)
    {a : I → ℕ} (ha : a ≠ 0) (haL : expDeg a ≤ L) (ε : ℤ) (m_x : I → ℤ)
    (hdot1 : ε * weightedDot (fun _ ↦ 1) (toIntVec a) m_x = 1) :
    evalTrunc L (g * expMap
      (isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew))
      (isUnit_det_unimodularLiftMatrix B₀) ((ε : ℚ) • rayWallLie 1 L (Sum.elim a 0))) m_x =
      evalTrunc L g m_x + evalTrunc L g (m_x - B₀.mulVec (toIntVec a)) * fMonomial L a := by
  set W := expMap (isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew))
    (isUnit_det_unimodularLiftMatrix B₀) ((ε : ℚ) • rayWallLie 1 L (Sum.elim a 0))
  set a' : I ⊕ I → ℕ := Sum.elim a 0
  have ha' : a' ≠ 0 := fun h ↦ ha (funext fun i ↦ congr_fun h (Sum.inl i))
  have ha'L : expDeg a' ≤ L := by simpa [a', expDeg_def, Fintype.sum_sum_type] using haL
  have hW : ∀ b : I ⊕ I → ℕ, W.op.toFun b (Sum.elim m_x 0) =
      if b = 0 ∨ b = a' then 1 else 0 := by
    intro b
    rw [exp_smul_rayWallLie_apply _ _ L ha' ε]
    have hwd : ε * weightedDot (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (toIntVec a') (Sum.elim m_x 0) = 1 := by
      simpa [a', weightedDot_def, Fintype.sum_sum_type, toIntVec_apply] using hdot1
    rw [hwd]
    split_ifs with h hc hc
    · have hr := Classical.choose_spec h
      rcases hc with rfl | rfl
      · have hr0 : Classical.choose h = 0 := smul_natVec_inj ha' (by simpa using hr.1.symm)
        rw [hr0]; exact descBinom_zero 1
      · have hr1 : Classical.choose h = 1 := smul_natVec_inj ha' (by simpa using hr.1.symm)
        rw [hr1]; simp [descBinom_one]
    · have hr := Classical.choose_spec h
      push Not at hc
      have hr_gt : 1 < Classical.choose h := by
        rcases eq_or_ne (Classical.choose h) 0 with h0 | h0
        · exfalso; exact hc.1 (by rw [hr.1, h0, zero_smul])
        · rcases eq_or_ne (Classical.choose h) 1 with h1 | h1
          · exfalso; exact hc.2 (by rw [hr.1, h1, one_smul])
          · omega
      simpa using descBinom_eq_zero_of_gt (N := 1) hr_gt
    · exfalso
      rcases hc with rfl | rfl
      · exact h ⟨0, by simp [expDeg_def]⟩
      · exact h ⟨1, by simp [ha'L]⟩
    · rfl
  refine TruncLaurent.ext (funext fun n ↦ ?_)
  rw [truncLaurent_add_coeff, truncLaurent_mul_coeff]
  change AddMonoidAlgebra.single (-m_x + B₀.mulVec (toIntVec n))
      ((g.op * W.op).toFun (Sum.elim n 0) (Sum.elim m_x 0)) = _
  rw [TruncOp1.mul_apply]
  have hdeg_eq : expDeg (Sum.elim n (0 : I → ℕ)) = expDeg n := by
    simp [expDeg_def, Fintype.sum_sum_type]
  by_cases hL : expDeg n ≤ L
  · simp only [hdeg_eq.symm ▸ hL, hL, ↓reduceIte]
    have hshift : Sum.elim m_x (0 : I → ℤ) + pStar (unimodularLiftMatrix B₀) (toIntVec a') =
        Sum.elim (m_x - B₀.mulVec (toIntVec a)) 0 + Sum.elim (0 : I → ℤ) (-toIntVec a) := by
      have hto : toIntVec a' = Sum.elim (toIntVec a) 0 := by
        ext (i | i) <;> simp [a', toIntVec_apply]
      rw [hto, pStar_unimodularLift_elim_zero]
      ext (i | i) <;> simp [sub_eq_add_neg]
    by_cases hle : a ≤ n
    · have hle' : a' ≤ Sum.elim n 0 := by
        rintro (i | i)
        · exact hle i
        · exact le_rfl
      have hLHS_sum : ∑ b ∈ boxFinset (Sum.elim n (0 : I → ℕ)),
          W.op.toFun b (Sum.elim m_x 0) *
            g.op.toFun (Sum.elim n 0 - b)
              (Sum.elim m_x 0 + pStar (unimodularLiftMatrix B₀) (toIntVec b)) =
          g.op.toFun (Sum.elim n 0) (Sum.elim m_x 0) +
            g.op.toFun (Sum.elim (n - a) 0) (Sum.elim (m_x - B₀.mulVec (toIntVec a)) 0) := by
        rw [← Finset.sum_subset (s₁ := {0, a'})]
        · rw [Finset.sum_pair ha'.symm, hW 0, hW a']
          simp only [true_or, or_true, ↓reduceIte, one_mul, natVec_sub_zero, toIntVec_zero,
            pStar_zero, add_zero]
          rw [hshift, hg]
          have hsub : Sum.elim n (0 : I → ℕ) - a' = Sum.elim (n - a) 0 := by
            ext (i | i) <;> simp [a']
          rw [hsub]
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact mem_boxFinset.mpr (natVec_zero_le _)
          · rw [Finset.mem_singleton.mp hb']; exact mem_boxFinset.mpr hle'
        · intro b _ hbnot
          have hne0 : b ≠ 0 := fun h ↦ hbnot (Finset.mem_insert.mpr (Or.inl h))
          have hnea : b ≠ a' := fun h ↦ hbnot (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_singleton.mpr h)))
          have hnot : ¬(b = 0 ∨ b = a') := by tauto
          rw [hW b]; simp only [hnot, ↓reduceIte, zero_mul]
      have hRHS_sum : ∑ b ∈ boxFinset n,
          (evalTrunc L g (m_x - B₀.mulVec (toIntVec a))).coeff b *
            (fMonomial L a).coeff (n - b) =
          AddMonoidAlgebra.single (-m_x + B₀.mulVec (toIntVec n))
            (g.op.toFun (Sum.elim (n - a) 0) (Sum.elim (m_x - B₀.mulVec (toIntVec a)) 0)) := by
        rw [Finset.sum_eq_single (n - a)]
        · have hsub_sub : n - (n - a) = a := by
            ext i; have hi : a i ≤ n i := hle i; simp only [Pi.sub_apply]; omega
          rw [hsub_sub]
          simp only [fMonomial, haL, and_self, ↓reduceIte, mul_one, evalTrunc]
          congr 1
          have hadd : toIntVec a + toIntVec (n - a) = toIntVec n := by
            ext i; have hi : a i ≤ n i := hle i
            simp only [Pi.add_apply, toIntVec_apply, Pi.sub_apply]; omega
          calc -(m_x - B₀.mulVec (toIntVec a)) + B₀.mulVec (toIntVec (n - a))
              = -m_x + (B₀.mulVec (toIntVec a) + B₀.mulVec (toIntVec (n - a))) := by
                ext i; simp; ring
            _ = -m_x + B₀.mulVec (toIntVec a + toIntVec (n - a)) := by rw [Matrix.mulVec_add]
            _ = -m_x + B₀.mulVec (toIntVec n) := by rw [hadd]
        · intro b hb hbne
          have hne : n - b ≠ a := by
            intro hEq; apply hbne
            have h1 := natVec_add_sub_cancel (mem_boxFinset.mp hb)
            rw [hEq] at h1
            ext i
            have hi := congr_fun h1 i
            simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega
          simp [fMonomial, hne]
        · intro hmem
          exact absurd (mem_boxFinset.mpr (fun i ↦ Nat.sub_le (n i) (a i))) hmem
      rw [hLHS_sum, hRHS_sum, AddMonoidAlgebra.single_add]; rfl
    · have hLHS_sum : ∑ b ∈ boxFinset (Sum.elim n (0 : I → ℕ)),
          W.op.toFun b (Sum.elim m_x 0) *
            g.op.toFun (Sum.elim n 0 - b)
              (Sum.elim m_x 0 + pStar (unimodularLiftMatrix B₀) (toIntVec b)) =
          g.op.toFun (Sum.elim n 0) (Sum.elim m_x 0) := by
        rw [Finset.sum_eq_single (0 : I ⊕ I → ℕ)]
        · rw [hW 0]
          simp only [true_or, ↓reduceIte, one_mul, natVec_sub_zero, toIntVec_zero, pStar_zero,
            add_zero]
        · intro b hb hb0
          have hnea : b ≠ a' := by
            intro hEq; apply hle; intro i
            have := mem_boxFinset.mp hb (Sum.inl i)
            simpa [hEq, a'] using this
          have hnot : ¬(b = 0 ∨ b = a') := by tauto
          rw [hW b]; simp only [hnot, ↓reduceIte, zero_mul]
        · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le _)) h
      have hRHS_sum : ∑ b ∈ boxFinset n,
          (evalTrunc L g (m_x - B₀.mulVec (toIntVec a))).coeff b *
            (fMonomial L a).coeff (n - b) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : n - b ≠ a := fun hEq ↦ hle (hEq ▸ fun i ↦ Nat.sub_le (n i) (b i))
        simp [fMonomial, hne]
      rw [hLHS_sum, hRHS_sum, add_zero]; rfl
  · simp only [hdeg_eq.symm ▸ hL, hL, ↓reduceIte, add_zero, AddMonoidAlgebra.single_zero]
    exact ((evalTrunc L g m_x).zero_of_gt n (lt_of_not_ge hL)).symm

end TruncLaurentRing

end PaperLib.ClusterAlgebra
