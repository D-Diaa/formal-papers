module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Denominator
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.Height.Naive
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Counting Primitive and Irreducible Integer Polynomials by Height

This module provides exact combinatorial counts and analytic bounds for integer polynomials of
prescribed degree and naive height, together with the Arno–Robinson–Wheeler criterion characterizing
when the leading coefficient of the primitive minimal polynomial of an algebraic number equals its
algebraic denominator.

## Main Definitions

* `Height.intPolyOfDegHeight`: integer polynomials of degree `d`, positive leading coefficient, and
  coefficients bounded in absolute value by `H`.
* `Height.primPolyOfDegHeight`, `Height.irredPolyOfDegHeight`: primitive and irreducible subsets.
* `Height.arnoPolyCond`: the Arno–Robinson–Wheeler divisibility condition on the top two
  coefficients of an integer polynomial.
* `Height.arnoPrimPolyOfDegHeight`, `Height.arnoIrredPolyOfDegHeight`: subsets satisfying
  `Height.arnoPolyCond`.

## Main Results

* `Height.card_intPolyOfDegHeight` and `Height.card_filter_dvd_intPolyOfDegHeight`: exact counts
  with and without coefficient divisibility constraints.
* `Height.leadingCoeff_primitiveMinpoly_eq_natDenominator_iff`: the Arno–Robinson–Wheeler
  characterization of algebraic numbers whose denominator equals the leading coefficient of their
  primitive minimal polynomial.
* `Height.ncard_algSetOfDegHeight_eq` and `Height.ncard_arnoSetOfDegHeight_eq`: exact `d`-to-`1`
  root-counting bijections in `AlgebraicClosure ℚ`.
* `Height.card_reduciblePoly_le`, `Height.tendsto_reduciblePoly_div_pow_zero`, and
  `Height.tendsto_arnoReduciblePoly_div_pow_zero`: Mahler-measure dyadic bounds showing that
  reducible primitive polynomials of degree `d ≥ 2` have negligible density `o(H^(d + 1))`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Polynomial

namespace Height

section PolySets

private noncomputable def mkDegPoly (d : ℕ) (p : ℤ × (Fin d → ℤ)) : ℤ[X] :=
  Polynomial.monomial d p.1 + ∑ i : Fin d, Polynomial.monomial i.val (p.2 i)

private lemma coeff_mkDegPoly_self (d : ℕ) (p : ℤ × (Fin d → ℤ)) :
    (mkDegPoly d p).coeff d = p.1 := by
  simp only [mkDegPoly, Polynomial.coeff_add, Polynomial.coeff_monomial_apply, ↓reduceIte,
    Polynomial.finsetSum_coeff]
  have hzero : ∑ i : Fin d, (if i.val = d then p.2 i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right (Nat.ne_of_lt i.isLt)
  rw [hzero, add_zero]

private lemma coeff_mkDegPoly_lt (d : ℕ) (p : ℤ × (Fin d → ℤ)) {k : ℕ} (hk : k < d) :
    (mkDegPoly d p).coeff k = p.2 ⟨k, hk⟩ := by
  simp only [mkDegPoly, Polynomial.coeff_add, Polynomial.coeff_monomial_apply,
    Polynomial.finsetSum_coeff]
  rw [ite_eq_right (Nat.ne_of_gt hk), zero_add]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hi
    exact ite_eq_right (fun h ↦ hi (Fin.ext h))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma coeff_mkDegPoly_gt (d : ℕ) (p : ℤ × (Fin d → ℤ)) {k : ℕ} (hk : d < k) :
    (mkDegPoly d p).coeff k = 0 := by
  simp only [mkDegPoly, Polynomial.coeff_add, Polynomial.coeff_monomial_apply,
    Polynomial.finsetSum_coeff]
  rw [ite_eq_right (Nat.ne_of_lt hk), zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact ite_eq_right (Nat.ne_of_lt (lt_trans i.isLt hk))

private lemma mkDegPoly_injective (d : ℕ) : Function.Injective (mkDegPoly d) := by
  intro p q hpq
  apply Prod.ext
  · simpa [coeff_mkDegPoly_self] using congrArg (fun P : ℤ[X] ↦ P.coeff d) hpq
  · funext i
    simpa [coeff_mkDegPoly_lt d _ i.isLt] using
      congrArg (fun P : ℤ[X] ↦ P.coeff i.val) hpq

private lemma natDegree_mkDegPoly {d : ℕ} {p : ℤ × (Fin d → ℤ)} (h1 : p.1 ≠ 0) :
    (mkDegPoly d p).natDegree = d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_mkDegPoly_gt d p hk
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rwa [coeff_mkDegPoly_self]

/-- The finite set of integer polynomials of degree `d` with positive leading coefficient and
every coefficient bounded in absolute value by `H`. -/
noncomputable def intPolyOfDegHeight (d H : ℕ) : Finset ℤ[X] :=
  (Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(H : ℤ)) (H : ℤ))).image
    (fun p ↦ Polynomial.monomial d p.1 + ∑ i : Fin d, Polynomial.monomial i.val (p.2 i))

theorem intPolyOfDegHeight_def (d H : ℕ) :
    intPolyOfDegHeight d H =
      (Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
          Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(H : ℤ)) (H : ℤ))).image
        (fun p ↦ Polynomial.monomial d p.1 + ∑ i : Fin d, Polynomial.monomial i.val (p.2 i)) := by
  rfl

@[simp]
theorem mem_intPolyOfDegHeight {d H : ℕ} {P : ℤ[X]} :
    P ∈ intPolyOfDegHeight d H ↔
      P.natDegree = d ∧ 0 < P.leadingCoeff ∧ ∀ i, (P.coeff i).natAbs ≤ H := by
  rw [intPolyOfDegHeight_def]
  change P ∈ (Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(H : ℤ)) (H : ℤ))).image (mkDegPoly d) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset] at hp
    have hp1_pos : 0 < p.1 := by omega
    have hdeg : (mkDegPoly d p).natDegree = d := natDegree_mkDegPoly (ne_of_gt hp1_pos)
    refine ⟨hdeg, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, hdeg, coeff_mkDegPoly_self]
      exact hp1_pos
    · intro k
      rcases lt_trichotomy k d with hk | rfl | hk
      · rw [coeff_mkDegPoly_lt d p hk]
        have := hp.2 ⟨k, hk⟩
        omega
      · rw [coeff_mkDegPoly_self]
        omega
      · rw [coeff_mkDegPoly_gt d p hk]
        simp
  · rintro ⟨hdeg, hlc, hbd⟩
    refine ⟨(P.coeff d, fun i ↦ P.coeff i.val), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      have hlc' : 0 < P.coeff d := by rwa [Polynomial.leadingCoeff, hdeg] at hlc
      have hd_bd := hbd d
      refine ⟨⟨by omega, by omega⟩, fun i ↦ ?_⟩
      have hi_bd := hbd i.val
      omega
    · ext k
      rcases lt_trichotomy k d with hk | hkd | hk
      · exact coeff_mkDegPoly_lt d _ hk
      · rw [hkd, coeff_mkDegPoly_self]
      · rw [coeff_mkDegPoly_gt d _ hk]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk)

theorem mem_intPolyOfDegHeight_iff_supNorm {d H : ℕ} {P : ℤ[X]} :
    P ∈ intPolyOfDegHeight d H ↔
      P.natDegree = d ∧ 0 < P.leadingCoeff ∧ P.supNorm ≤ (H : ℝ) := by
  rw [mem_intPolyOfDegHeight]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    obtain ⟨i, hi⟩ := P.exists_eq_supNorm
    rw [hi, Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h i
  · intro h i
    have hi : ‖P.coeff i‖ ≤ (H : ℝ) := le_trans (P.le_supNorm i) h
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs] at hi
    exact_mod_cast hi

theorem card_intPolyOfDegHeight (d H : ℕ) :
    (intPolyOfDegHeight d H).card = H * (2 * H + 1) ^ d := by
  rw [intPolyOfDegHeight_def]
  change ((Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(H : ℤ)) (H : ℤ))).image
      (mkDegPoly d)).card = _
  rw [Finset.card_image_of_injective _ (mkDegPoly_injective d), Finset.card_product,
    Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ((H : ℤ) + 1 - 1).toNat = H := by omega
  have h2 : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  rw [h1, h2]

private lemma card_filter_dvd_Icc_pos {H a : ℕ} (ha : 0 < a) :
    ((Finset.Icc (1 : ℤ) (H : ℤ)).filter (fun x ↦ (a : ℤ) ∣ x)).card = H / a := by
  have hEq : (Finset.Icc (1 : ℤ) (H : ℤ)).filter (fun x ↦ (a : ℤ) ∣ x) =
      (Finset.Icc 1 (H / a)).image (fun k : ℕ ↦ ((a * k : ℕ) : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxH⟩, ⟨m, rfl⟩⟩
      have hm_pos : 0 < m := by nlinarith
      have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
      refine ⟨m.toNat, ⟨by omega, ?_⟩, by push_cast; rw [hm_cast]⟩
      rw [Nat.le_div_iff_mul_le ha, mul_comm]
      have hmul_le : ((a * m.toNat : ℕ) : ℤ) ≤ (H : ℤ) := by
        push_cast; rw [hm_cast]; exact hxH
      exact_mod_cast hmul_le
    · rintro ⟨k, ⟨hk1, hkH⟩, rfl⟩
      have hmul : a * k ≤ H := by
        calc a * k ≤ a * (H / a) := Nat.mul_le_mul_left a hkH
          _ ≤ H := Nat.mul_div_le H a
      refine ⟨⟨?_, by exact_mod_cast hmul⟩, ⟨(k : ℤ), by push_cast; ring⟩⟩
      have : 1 ≤ a * k := Nat.mul_pos ha (by omega)
      exact_mod_cast this
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    dsimp only at h
    exact Nat.eq_of_mul_eq_mul_left ha (Int.ofNat.inj h)

private lemma card_filter_dvd_Icc_symm {H b : ℕ} (hb : 0 < b) :
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun x ↦ (b : ℤ) ∣ x)).card =
      2 * (H / b) + 1 := by
  have hEq : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun x ↦ (b : ℤ) ∣ x) =
      (Finset.Icc (-((H / b : ℕ) : ℤ)) ((H / b : ℕ) : ℤ)).image (fun m : ℤ ↦ (b : ℤ) * m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ?_, rfl⟩
      have habs : b * m.natAbs ≤ H := by
        have h1 : ((b : ℤ) * m).natAbs ≤ H := by omega
        simpa [Int.natAbs_mul] using h1
      have hm : m.natAbs ≤ H / b := (Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm])
      omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hm : m.natAbs ≤ H / b := by omega
      have habs : b * m.natAbs ≤ H := by
        calc b * m.natAbs ≤ b * (H / b) := Nat.mul_le_mul_left b hm
          _ ≤ H := Nat.mul_div_le H b
      have hbm : ((b : ℤ) * m).natAbs ≤ H := by
        simpa [Int.natAbs_mul] using habs
      exact ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
  rw [hEq, Finset.card_image_of_injective]
  · rw [Int.card_Icc]
    omega
  · intro m₁ m₂ h
    exact mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) h

theorem card_filter_dvd_intPolyOfDegHeight {d H : ℕ} {a : ℕ} {b : Fin d → ℕ}
    (ha : 0 < a) (hb : ∀ i, 0 < b i) :
    ((intPolyOfDegHeight d H).filter
      (fun P ↦ (a : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (b i : ℤ) ∣ P.coeff i.val)).card =
      (H / a) * ∏ i : Fin d, (2 * (H / b i) + 1) := by
  let S := (Finset.Icc (1 : ℤ) (H : ℤ)).filter (fun x ↦ (a : ℤ) ∣ x) ×ˢ
    Fintype.piFinset (fun i : Fin d ↦
      (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun x ↦ (b i : ℤ) ∣ x))
  have hEq : (intPolyOfDegHeight d H).filter
      (fun P ↦ (a : ℤ) ∣ P.coeff d ∧ ∀ i : Fin d, (b i : ℤ) ∣ P.coeff i.val) =
      S.image (mkDegPoly d) := by
    rw [intPolyOfDegHeight_def]
    change ((Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(H : ℤ)) (H : ℤ))).image
      (mkDegPoly d)).filter _ = _
    ext P
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hda, hdb⟩
      refine ⟨p, ⟨⟨hp1, ?_⟩, fun i ↦ ⟨hp2 i, ?_⟩⟩, rfl⟩
      · simpa [coeff_mkDegPoly_self] using hda
      · simpa [coeff_mkDegPoly_lt d p i.isLt] using hdb i
    · rintro ⟨p, ⟨⟨hp1, hda⟩, hp2⟩, rfl⟩
      refine ⟨⟨p, ⟨hp1, fun i ↦ (hp2 i).1⟩, rfl⟩, ?_, fun i ↦ ?_⟩
      · simpa [coeff_mkDegPoly_self] using hda
      · simpa [coeff_mkDegPoly_lt d p i.isLt] using (hp2 i).2
  rw [hEq, Finset.card_image_of_injective _ (mkDegPoly_injective d)]
  simp only [S, Finset.card_product, Fintype.card_piFinset, card_filter_dvd_Icc_pos ha]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ card_filter_dvd_Icc_symm (hb i)

/-- The finite set of primitive integer polynomials in `intPolyOfDegHeight d H`. -/
noncomputable def primPolyOfDegHeight (d H : ℕ) : Finset ℤ[X] :=
  @Finset.filter _ (fun P : ℤ[X] ↦ P.IsPrimitive) (Classical.decPred _)
    (intPolyOfDegHeight d H)

theorem primPolyOfDegHeight_def (d H : ℕ) :
    primPolyOfDegHeight d H =
      @Finset.filter _ (fun P : ℤ[X] ↦ P.IsPrimitive) (Classical.decPred _)
        (intPolyOfDegHeight d H) := by
  rfl

@[simp]
theorem mem_primPolyOfDegHeight {d H : ℕ} {P : ℤ[X]} :
    P ∈ primPolyOfDegHeight d H ↔ P ∈ intPolyOfDegHeight d H ∧ P.IsPrimitive := by
  simp [primPolyOfDegHeight_def]

/-- The finite set of irreducible integer polynomials in `intPolyOfDegHeight d H`. -/
noncomputable def irredPolyOfDegHeight (d H : ℕ) : Finset ℤ[X] :=
  @Finset.filter _ (fun P : ℤ[X] ↦ Irreducible P) (Classical.decPred _)
    (intPolyOfDegHeight d H)

theorem irredPolyOfDegHeight_def (d H : ℕ) :
    irredPolyOfDegHeight d H =
      @Finset.filter _ (fun P : ℤ[X] ↦ Irreducible P) (Classical.decPred _)
        (intPolyOfDegHeight d H) := by
  rfl

@[simp]
theorem mem_irredPolyOfDegHeight {d H : ℕ} {P : ℤ[X]} :
    P ∈ irredPolyOfDegHeight d H ↔ P ∈ intPolyOfDegHeight d H ∧ Irreducible P := by
  simp [irredPolyOfDegHeight_def]

/-- The Arno–Robinson–Wheeler condition on an integer polynomial `P`: no prime `p` satisfies
both `p^2 ∣ P.leadingCoeff` and `p ∣ P.coeff (P.natDegree - 1)`. -/
def arnoPolyCond (P : ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ P.leadingCoeff ∧ (p : ℤ) ∣ P.coeff (P.natDegree - 1))

theorem arnoPolyCond_def (P : ℤ[X]) :
    arnoPolyCond P ↔
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ P.leadingCoeff ∧ (p : ℤ) ∣ P.coeff (P.natDegree - 1)) :=
  Iff.rfl

/-- Primitive polynomials of degree `d` and height at most `H` satisfying `arnoPolyCond`. -/
noncomputable def arnoPrimPolyOfDegHeight (d H : ℕ) : Finset ℤ[X] :=
  @Finset.filter _ arnoPolyCond (Classical.decPred _) (primPolyOfDegHeight d H)

theorem arnoPrimPolyOfDegHeight_def (d H : ℕ) :
    arnoPrimPolyOfDegHeight d H =
      @Finset.filter _ arnoPolyCond (Classical.decPred _) (primPolyOfDegHeight d H) := by
  rfl

@[simp]
theorem mem_arnoPrimPolyOfDegHeight {d H : ℕ} {P : ℤ[X]} :
    P ∈ arnoPrimPolyOfDegHeight d H ↔ P ∈ primPolyOfDegHeight d H ∧ arnoPolyCond P := by
  simp [arnoPrimPolyOfDegHeight_def]

/-- Irreducible polynomials of degree `d` and height at most `H` satisfying `arnoPolyCond`. -/
noncomputable def arnoIrredPolyOfDegHeight (d H : ℕ) : Finset ℤ[X] :=
  @Finset.filter _ arnoPolyCond (Classical.decPred _) (irredPolyOfDegHeight d H)

theorem arnoIrredPolyOfDegHeight_def (d H : ℕ) :
    arnoIrredPolyOfDegHeight d H =
      @Finset.filter _ arnoPolyCond (Classical.decPred _) (irredPolyOfDegHeight d H) := by
  rfl

@[simp]
theorem mem_arnoIrredPolyOfDegHeight {d H : ℕ} {P : ℤ[X]} :
    P ∈ arnoIrredPolyOfDegHeight d H ↔ P ∈ irredPolyOfDegHeight d H ∧ arnoPolyCond P := by
  simp [arnoIrredPolyOfDegHeight_def]

theorem irredPolyOfDegHeight_subset_primPolyOfDegHeight {d : ℕ} (hd : 1 ≤ d) (H : ℕ) :
    irredPolyOfDegHeight d H ⊆ primPolyOfDegHeight d H := by
  intro P hP
  rw [mem_irredPolyOfDegHeight] at hP
  rw [mem_primPolyOfDegHeight]
  refine ⟨hP.1, ?_⟩
  have hdeg : P.natDegree = d := (mem_intPolyOfDegHeight.mp hP.1).1
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨Q, hQ⟩
  rcases hP.2.isUnit_or_isUnit hQ with hr | hQu
  · exact Polynomial.isUnit_C.mp hr
  · exfalso
    have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQu
    have hPdeg : P.natDegree = 0 := by
      rw [hQ]
      exact le_antisymm
        ((Polynomial.natDegree_mul_le).trans (by simp [hQdeg])) (Nat.zero_le _)
    omega

theorem arnoIrredPolyOfDegHeight_subset_arnoPrimPolyOfDegHeight {d : ℕ} (hd : 1 ≤ d) (H : ℕ) :
    arnoIrredPolyOfDegHeight d H ⊆ arnoPrimPolyOfDegHeight d H := by
  intro P hP
  rw [mem_arnoIrredPolyOfDegHeight] at hP
  rw [mem_arnoPrimPolyOfDegHeight]
  exact ⟨irredPolyOfDegHeight_subset_primPolyOfDegHeight hd H hP.1, hP.2⟩

end PolySets

section ArnoCriterion

private lemma not_prime_dvd_all_coeffs_of_isPrimitive {g : ℤ[X]} (hg : g.IsPrimitive)
    {p : ℕ} (hp : p.Prime) (hdvd : ∀ i, (p : ℤ) ∣ g.coeff i) : False := by
  have hC : Polynomial.C (p : ℤ) ∣ g := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    exact hdvd
  have hu : IsUnit (p : ℤ) :=
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hg) (p : ℤ) hC
  exact hp.not_isUnit (Int.isUnit_iff_natAbs_eq.mp hu |> fun h ↦ by
    have : p = 1 := by simpa using h
    rw [this]; exact isUnit_one)

private lemma minpoly_rat_smul_eq_scaleRoots {K : Type*} [Field K] [CharZero K]
    {γ : K} (hγ : IsAlgebraic ℚ γ) {m : ℕ} (hm : 0 < m) :
    minpoly ℚ (m • γ) = (minpoly ℚ γ).scaleRoots (m : ℚ) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hmon : ((minpoly ℚ γ).scaleRoots (m : ℚ)).Monic :=
    (Polynomial.monic_scaleRoots_iff (m : ℚ)).mpr (minpoly.monic hγ.isIntegral)
  have heval : Polynomial.aeval (m • γ) ((minpoly ℚ γ).scaleRoots (m : ℚ)) = 0 := by
    have hsmul : m • γ = algebraMap ℚ K (m : ℚ) * γ := by
      simp [Algebra.smul_def]
    rw [hsmul, Polynomial.aeval_def, Polynomial.scaleRoots_eval₂_mul,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have hdvd : minpoly ℚ (m • γ) ∣ (minpoly ℚ γ).scaleRoots (m : ℚ) :=
    minpoly.dvd ℚ (m • γ) heval
  have hmγ : IsIntegral ℚ (m • γ) :=
    ⟨(minpoly ℚ γ).scaleRoots (m : ℚ), hmon, heval⟩
  have hdeg_le : (minpoly ℚ γ).natDegree ≤ (minpoly ℚ (m • γ)).natDegree := by
    have heval' : Polynomial.aeval γ ((minpoly ℚ (m • γ)).scaleRoots ((m : ℚ)⁻¹)) = 0 := by
      have hγeq : γ = algebraMap ℚ K ((m : ℚ)⁻¹) * (m • γ) := by
        have hsmul : m • γ = algebraMap ℚ K (m : ℚ) * γ := by simp [Algebra.smul_def]
        rw [hsmul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hmQ, map_one, one_mul]
      have hzero : Polynomial.aeval (algebraMap ℚ K ((m : ℚ)⁻¹) * (m • γ))
          ((minpoly ℚ (m • γ)).scaleRoots ((m : ℚ)⁻¹)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.scaleRoots_eval₂_mul,
          ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
      rwa [← hγeq] at hzero
    have hdvd' : minpoly ℚ γ ∣ (minpoly ℚ (m • γ)).scaleRoots ((m : ℚ)⁻¹) :=
      minpoly.dvd ℚ γ heval'
    have hne : (minpoly ℚ (m • γ)).scaleRoots ((m : ℚ)⁻¹) ≠ 0 :=
      Polynomial.scaleRoots_ne_zero (minpoly.ne_zero hmγ) _
    calc (minpoly ℚ γ).natDegree
        ≤ ((minpoly ℚ (m • γ)).scaleRoots ((m : ℚ)⁻¹)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd' hne
      _ = (minpoly ℚ (m • γ)).natDegree := Polynomial.natDegree_scaleRoots _ _
  have hdeg_eq : ((minpoly ℚ γ).scaleRoots (m : ℚ)).natDegree ≤ (minpoly ℚ (m • γ)).natDegree := by
    rwa [Polynomial.natDegree_scaleRoots]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hmγ) hmon hdvd hdeg_eq).symm

/-- The Arno–Robinson–Wheeler criterion: for an algebraic number `γ` over `ℚ`, the leading
coefficient of its primitive minimal polynomial equals its algebraic denominator if and only if
no prime `p` divides `leadingCoeff` to the second power and the second-highest coefficient to the
first power. -/
theorem leadingCoeff_primitiveMinpoly_eq_natDenominator_iff
    {K : Type*} [Field K] [CharZero K] {γ : K} (hγ : IsAlgebraic ℚ γ) :
    (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ ↔
      arnoPolyCond (TauCeti.primitiveMinpoly γ) := by
  let g := TauCeti.primitiveMinpoly γ
  let d := g.natDegree
  let c := g.leadingCoeff
  have hg_prim : g.IsPrimitive := TauCeti.isPrimitive_primitiveMinpoly γ
  have hc_pos : 0 < c := TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  have hd_pos : 1 ≤ d := by
    dsimp only [d, g]
    rw [TauCeti.natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos hγ.isIntegral
  have hden_dvd_Z : (Algebra.natDenominator γ : ℤ) ∣ c :=
    TauCeti.natDenominator_dvd_leadingCoeff_primitiveMinpoly hγ
  have hden_dvd : Algebra.natDenominator γ ∣ c.natAbs := by
    simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hden_dvd_Z
  constructor
  · intro heq p hp ⟨hp2, hp1⟩
    have hd2 : 2 ≤ d := by
      by_contra hdlt
      have hd1 : d = 1 := by omega
      apply not_prime_dvd_all_coeffs_of_isPrimitive hg_prim hp
      intro i
      rcases lt_trichotomy i 1 with hi | rfl | hi
      · have hi0 : i = 0 := by omega
        subst hi0
        have hp1' : (p : ℤ) ∣ g.coeff (d - 1) := hp1
        rwa [hd1] at hp1'
      · have : g.coeff 1 = c := by
          dsimp only [c]
          rw [Polynomial.leadingCoeff, show g.natDegree = 1 from hd1]
        rw [this]
        exact dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact dvd_zero _
    obtain ⟨r, hr⟩ := hp2
    obtain ⟨s, hs⟩ := hp1
    have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_posZ
    have hr_pos : 0 < r := by
      have hc_eq : c = (p : ℤ) ^ 2 * r := hr
      nlinarith
    let m : ℕ := ((p : ℤ) * r).toNat
    have hm_nonneg : 0 ≤ (p : ℤ) * r := mul_nonneg (le_of_lt hp_posZ) (le_of_lt hr_pos)
    have hm_cast : (m : ℤ) = (p : ℤ) * r := Int.toNat_of_nonneg hm_nonneg
    have hm_pos : 0 < m := by
      have hpr_pos : (0 : ℤ) < (p : ℤ) * r := mul_pos hp_posZ hr_pos
      omega
    have hm_lt : m < c.natAbs := by
      have hp2_ge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have hc_eq : c = (p : ℤ) ^ 2 * r := hr
      have : (p : ℤ) * r < (p : ℤ) ^ 2 * r := by nlinarith
      omega
    have hc_dvd_coeff : ∀ i ≤ d, c ∣ g.coeff i * (m : ℤ) ^ (d - i) := by
      intro i hi
      by_cases hid : i = d
      · subst hid
        rw [Nat.sub_self, pow_zero, mul_one]
        exact ⟨1, by dsimp only [c, d]; rw [Polynomial.leadingCoeff, mul_one]⟩
      · by_cases hid1 : i = d - 1
        · subst hid1
          have hsub : d - (d - 1) = 1 := by omega
          have hs' : g.coeff (d - 1) = (p : ℤ) * s := hs
          have hr' : c = (p : ℤ) ^ 2 * r := hr
          rw [hsub, pow_one, hs', hm_cast, hr']
          exact ⟨s, by ring⟩
        · have hk2 : 2 ≤ d - i := by omega
          have hpow : (m : ℤ) ^ (d - i) =
              c * ((p : ℤ) ^ (d - i - 2) * r ^ (d - i - 1)) := by
            have hr' : c = (p : ℤ) ^ 2 * r := hr
            rw [hm_cast, hr', mul_pow]
            have h1 : (p : ℤ) ^ (d - i) = (p : ℤ) ^ 2 * (p : ℤ) ^ (d - i - 2) := by
              rw [← pow_add]; congr 1; omega
            have h2 : r ^ (d - i) = r * r ^ (d - i - 1) := by
              rw [← pow_succ']; congr 1; omega
            rw [h1, h2]; ring
          rw [hpow]
          exact ⟨g.coeff i * ((p : ℤ) ^ (d - i - 2) * r ^ (d - i - 1)), by ring⟩
    let Q : ℤ[X] := Polynomial.monomial d 1 +
      ∑ i ∈ Finset.range d, Polynomial.monomial i ((g.coeff i * (m : ℤ) ^ (d - i)) / c)
    have hQ_coeff : ∀ i, c * Q.coeff i = (g.scaleRoots (m : ℤ)).coeff i := by
      intro i
      rw [Polynomial.coeff_scaleRoots]
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_monomial_apply,
        Polynomial.finsetSum_coeff]
      rcases lt_trichotomy i d with hi | rfl | hi
      · rw [ite_eq_right (Nat.ne_of_gt hi), zero_add, Finset.sum_eq_single i]
        · rw [ite_eq_left rfl]
          exact Int.mul_ediv_cancel' (hc_dvd_coeff i (le_of_lt hi))
        · intro j _ hji
          exact ite_eq_right hji
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr hi))
      · rw [ite_eq_left rfl]
        have hzero : ∑ j ∈ Finset.range d,
            (if j = d then g.coeff j * (m : ℤ) ^ (d - j) / c else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))
        rw [hzero, add_zero, mul_one, show g.natDegree = d from rfl, Nat.sub_self, pow_zero,
          mul_one]
        rfl
      · rw [ite_eq_right (Nat.ne_of_lt hi), zero_add]
        have hzero : ∑ j ∈ Finset.range d,
            (if j = i then g.coeff j * (m : ℤ) ^ (d - j) / c else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact ite_eq_right (Nat.ne_of_lt (lt_trans (Finset.mem_range.mp hj) hi))
        rw [hzero, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    have hCQ : Polynomial.C c * Q = g.scaleRoots (m : ℤ) := by
      ext i
      rw [Polynomial.coeff_C_mul]
      exact hQ_coeff i
    have hQ_monic : Q.Monic := by
      have hQdeg : Q.natDegree = d := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          have h0 := hQ_coeff k
          rw [Polynomial.coeff_scaleRoots,
            Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc_pos)
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          have h0 := hQ_coeff d
          rw [Polynomial.coeff_scaleRoots, show g.natDegree = d from rfl,
            Nat.sub_self, pow_zero, mul_one] at h0
          have hc_eq : g.coeff d = c := rfl
          rw [hc_eq] at h0
          have h1 : Q.coeff d = 1 := mul_left_cancel₀ (ne_of_gt hc_pos) (by linarith)
          rw [h1]; exact one_ne_zero
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg]
      have h0 := hQ_coeff d
      rw [Polynomial.coeff_scaleRoots, show g.natDegree = d from rfl,
        Nat.sub_self, pow_zero, mul_one] at h0
      have hc_eq : g.coeff d = c := rfl
      rw [hc_eq] at h0
      exact mul_left_cancel₀ (ne_of_gt hc_pos) (by linarith)
    have hQ_eval : Polynomial.aeval (m • γ) Q = 0 := by
      have h0 : Polynomial.aeval (m • γ) (Polynomial.C c * Q) = 0 := by
        rw [hCQ]
        have hsmul : m • γ = algebraMap ℤ K (m : ℤ) * γ := by simp [Algebra.smul_def]
        rw [hsmul, Polynomial.aeval_def, Polynomial.scaleRoots_eval₂_mul,
          ← Polynomial.aeval_def]
        dsimp only [g]
        rw [TauCeti.aeval_primitiveMinpoly hγ, mul_zero]
      rw [map_mul, Polynomial.aeval_C] at h0
      have hcK : algebraMap ℤ K c ≠ 0 := by
        simp [ne_of_gt hc_pos]
      exact (mul_eq_zero.mp h0).resolve_left hcK
    have hm_int : IsIntegral ℤ (m • γ) := ⟨Q, hQ_monic, hQ_eval⟩
    have hden_dvd_m : Algebra.natDenominator γ ∣ m := Algebra.natDenominator_dvd_iff.mpr hm_int
    have heq' : c.natAbs = Algebra.natDenominator γ := heq
    rw [← heq'] at hden_dvd_m
    exact absurd (Nat.le_of_dvd hm_pos hden_dvd_m) (not_le_of_gt hm_lt)
  · intro harno
    by_contra hne
    obtain ⟨q, hq⟩ := hden_dvd
    have hq2 : 2 ≤ q := by
      have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq; omega
      have hq1 : q ≠ 1 := fun h1 ↦ by
        simp only [h1, mul_one] at hq
        exact hne hq
      omega
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
    obtain ⟨q', hq'⟩ := hp_dvd_q
    let m := Algebra.natDenominator γ * q'
    have hpm : p * m = c.natAbs := by
      dsimp only [m]
      rw [hq, hq']; ring
    have hm_pos : 0 < m := by
      have : 0 < c.natAbs := by omega
      exact Nat.pos_of_ne_zero (fun hm0 ↦ by simp [hm0] at hpm; omega)
    have hc_eq : c = (p : ℤ) * (m : ℤ) := by
      have : ((p * m : ℕ) : ℤ) = (c.natAbs : ℤ) := congrArg (Int.ofNat) hpm
      push_cast at this
      omega
    have hm_int : IsIntegral ℤ (m • γ) :=
      Algebra.natDenominator_dvd_iff.mp ⟨q', rfl⟩
    let Q := minpoly ℤ (m • γ)
    have hQ_map : Q.map (Int.castRingHom ℚ) = minpoly ℚ (m • γ) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hm_int).symm
    have hCQ_map : (Polynomial.C c * Q).map (Int.castRingHom ℚ) =
        (g.scaleRoots (m : ℤ)).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_C, hQ_map, minpoly_rat_smul_eq_scaleRoots hγ hm_pos]
      have hscale : (g.scaleRoots (m : ℤ)).map (Int.castRingHom ℚ) =
          (g.map (Int.castRingHom ℚ)).scaleRoots (m : ℚ) := by
        ext i
        simp [Polynomial.coeff_scaleRoots,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) g]
      rw [hscale]
      dsimp only [g, c]
      rw [TauCeti.map_primitiveMinpoly hγ]
      ext i
      have hdeg_eq : (Polynomial.C ((TauCeti.primitiveMinpoly γ).leadingCoeff : ℚ) *
          minpoly ℚ γ).natDegree = (minpoly ℚ γ).natDegree :=
        Polynomial.natDegree_C_mul (by
          exact_mod_cast ne_of_gt (TauCeti.leadingCoeff_primitiveMinpoly_pos γ))
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots, Int.coe_castRingHom,
        hdeg_eq, mul_assoc]
    have hCQ : Polynomial.C c * Q = g.scaleRoots (m : ℤ) :=
      Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) hCQ_map
    have hcoeff_rel : ∀ i < d, (p : ℤ) * Q.coeff i = g.coeff i * (m : ℤ) ^ (d - i - 1) := by
      intro i hi
      have hci := congrArg (fun P : ℤ[X] ↦ P.coeff i) hCQ
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots,
        show g.natDegree = d from rfl, hc_eq] at hci
      have hpow : (m : ℤ) ^ (d - i) = (m : ℤ) ^ (d - i - 1) * (m : ℤ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow] at hci
      have h1 : (p : ℤ) * Q.coeff i * (m : ℤ) =
          g.coeff i * (m : ℤ) ^ (d - i - 1) * (m : ℤ) := by linarith
      have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
      exact mul_right_cancel₀ hm_ne h1
    have hp_dvd_d1 : (p : ℤ) ∣ g.coeff (d - 1) := by
      have h1 := hcoeff_rel (d - 1) (by omega)
      have hsub : d - (d - 1) - 1 = 0 := by omega
      rw [hsub, pow_zero, mul_one] at h1
      exact ⟨Q.coeff (d - 1), h1.symm⟩
    have hnot_p2 : ¬ ((p : ℤ) ^ 2 ∣ c) := fun hp2 ↦ harno p hp ⟨hp2, hp_dvd_d1⟩
    have hnot_pm : ¬ ((p : ℤ) ∣ (m : ℤ)) := by
      rintro ⟨k, hk⟩
      apply hnot_p2
      exact ⟨k, by rw [hc_eq, hk]; ring⟩
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    apply not_prime_dvd_all_coeffs_of_isPrimitive hg_prim hp
    intro i
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hdvd_prod : (p : ℤ) ∣ g.coeff i * (m : ℤ) ^ (d - i - 1) :=
        ⟨Q.coeff i, (hcoeff_rel i hi).symm⟩
      rcases hp_primeZ.dvd_or_dvd hdvd_prod with hgi | hmp
      · exact hgi
      · exact False.elim (hnot_pm (hp_primeZ.dvd_of_dvd_pow hmp))
    · have hc_eq' : g.coeff d = c := rfl
      rw [hc_eq', hc_eq]
      exact dvd_mul_right _ _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero _

end ArnoCriterion

section RootCounting

private lemma card_roots_toFinset_of_mem_irred [DecidableEq (AlgebraicClosure ℚ)]
    {d H : ℕ} (hd : 1 ≤ d) {P : ℤ[X]} (hP : P ∈ irredPolyOfDegHeight d H) :
    ((P.map (Int.castRingHom (AlgebraicClosure ℚ))).roots.toFinset).card = d := by
  have hPprim : P.IsPrimitive :=
    (mem_primPolyOfDegHeight.mp (irredPolyOfDegHeight_subset_primPolyOfDegHeight hd H hP)).2
  have hPirr : Irreducible P := (mem_irredPolyOfDegHeight.mp hP).2
  have hPdeg : P.natDegree = d := (mem_intPolyOfDegHeight.mp (mem_irredPolyOfDegHeight.mp hP).1).1
  have hQirr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hPprim).mp hPirr
  have hQsep : (P.map (Int.castRingHom ℚ)).Separable := hQirr.separable
  have hmap_eq : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
      P.map (Int.castRingHom (AlgebraicClosure ℚ)) := by
    rw [Polynomial.map_map]
    congr 1
  have hKsep : (P.map (Int.castRingHom (AlgebraicClosure ℚ))).Separable := by
    rw [← hmap_eq]
    exact hQsep.map
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hKsep),
    IsAlgClosed.card_roots_eq_natDegree,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P,
    hPdeg]

private lemma ncard_preimage_primitiveMinpoly_eq {d H : ℕ} (hd : 1 ≤ d) {S : Finset ℤ[X]}
    (hS : S ⊆ irredPolyOfDegHeight d H) :
    ({γ : AlgebraicClosure ℚ | TauCeti.primitiveMinpoly γ ∈ S}).ncard = d * S.card := by
  classical
  let rootFin (P : ℤ[X]) : Finset (AlgebraicClosure ℚ) :=
    (P.map (Int.castRingHom (AlgebraicClosure ℚ))).roots.toFinset
  have hset : ({γ : AlgebraicClosure ℚ | TauCeti.primitiveMinpoly γ ∈ S}) =
      ((S.biUnion rootFin : Finset (AlgebraicClosure ℚ)) : Set (AlgebraicClosure ℚ)) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, rootFin,
      Multiset.mem_toFinset]
    constructor
    · intro hγS
      refine ⟨TauCeti.primitiveMinpoly γ, hγS, ?_⟩
      have hne : (TauCeti.primitiveMinpoly γ).map (Int.castRingHom (AlgebraicClosure ℚ)) ≠ 0 := by
        intro h0
        have hP0 : TauCeti.primitiveMinpoly γ = 0 :=
          Polynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
            Int.cast_injective (by simpa using h0)
        exact TauCeti.primitiveMinpoly_ne_zero γ hP0
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map]
      exact TauCeti.aeval_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic γ)
    · rintro ⟨P, hPS, hγP⟩
      have hPirr := mem_irredPolyOfDegHeight.mp (hS hPS)
      have hlc : 0 < P.leadingCoeff := (mem_intPolyOfDegHeight.mp hPirr.1).2.1
      have hne : P.map (Int.castRingHom (AlgebraicClosure ℚ)) ≠ 0 := by
        intro h0
        have hP0 : P = 0 := Polynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
          Int.cast_injective (by simpa using h0)
        simp [hP0] at hlc
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map] at hγP
      have hPeq : TauCeti.primitiveMinpoly γ = P :=
        TauCeti.primitiveMinpoly_eq_of_irreducible hPirr.2 hlc hγP
      rwa [hPeq]
  have hdisj : (S : Set ℤ[X]).PairwiseDisjoint rootFin := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ hγ₁ hγ₂
    have h1 := mem_irredPolyOfDegHeight.mp (hS hP₁)
    have h2 := mem_irredPolyOfDegHeight.mp (hS hP₂)
    have hlc1 : 0 < P₁.leadingCoeff := (mem_intPolyOfDegHeight.mp h1.1).2.1
    have hlc2 : 0 < P₂.leadingCoeff := (mem_intPolyOfDegHeight.mp h2.1).2.1
    have hne1 : P₁.map (Int.castRingHom (AlgebraicClosure ℚ)) ≠ 0 := by
      intro h0
      have : P₁ = 0 := Polynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
        Int.cast_injective (by simpa using h0)
      simp [this] at hlc1
    have hne2 : P₂.map (Int.castRingHom (AlgebraicClosure ℚ)) ≠ 0 := by
      intro h0
      have : P₂ = 0 := Polynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
        Int.cast_injective (by simpa using h0)
      simp [this] at hlc2
    simp only [rootFin, Multiset.mem_toFinset, Polynomial.mem_roots hne1, Polynomial.mem_roots hne2,
      Polynomial.IsRoot, Polynomial.eval_map] at hγ₁ hγ₂
    have eq1 := TauCeti.primitiveMinpoly_eq_of_irreducible h1.2 hlc1 hγ₁
    have eq2 := TauCeti.primitiveMinpoly_eq_of_irreducible h2.2 hlc2 hγ₂
    exact hne (eq1.symm.trans eq2)
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hsum : ∑ P ∈ S, (rootFin P).card = ∑ _P ∈ S, d :=
    Finset.sum_congr rfl fun P hP ↦ by
      convert card_roots_toFinset_of_mem_irred hd (hS hP)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact `d`-to-`1` count of algebraic numbers in `AlgebraicClosure ℚ` of degree `d` and naive
height at most `H`. -/
theorem ncard_algSetOfDegHeight_eq {d : ℕ} (hd : 1 ≤ d) (H : ℕ) :
    ({γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)}).ncard =
      d * (irredPolyOfDegHeight d H).card := by
  have hEq : {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ)} =
      {γ : AlgebraicClosure ℚ | TauCeti.primitiveMinpoly γ ∈ irredPolyOfDegHeight d H} := by
    ext γ
    have hγ : IsAlgebraic ℚ γ := Algebra.IsAlgebraic.isAlgebraic γ
    simp only [Set.mem_ofPred_eq, mem_irredPolyOfDegHeight, mem_intPolyOfDegHeight_iff_supNorm,
      TauCeti.natDegree_primitiveMinpoly, TauCeti.naiveHeight_def,
      TauCeti.leadingCoeff_primitiveMinpoly_pos, TauCeti.irreducible_primitiveMinpoly hγ,
      true_and, and_true]
  rw [hEq]
  exact ncard_preimage_primitiveMinpoly_eq hd (Finset.Subset.refl _)

/-- Exact `d`-to-`1` count of algebraic numbers in `AlgebraicClosure ℚ` of degree `d` and naive
height at most `H` whose denominator equals the leading coefficient of their primitive minimal
polynomial. -/
theorem ncard_arnoSetOfDegHeight_eq {d : ℕ} (hd : 1 ≤ d) (H : ℕ) :
    ({γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
        (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ}).ncard =
      d * (arnoIrredPolyOfDegHeight d H).card := by
  have hEq : {γ : AlgebraicClosure ℚ |
      (minpoly ℚ γ).natDegree = d ∧ TauCeti.naiveHeight γ ≤ (H : ℝ) ∧
        (TauCeti.primitiveMinpoly γ).leadingCoeff.natAbs = Algebra.natDenominator γ} =
      {γ : AlgebraicClosure ℚ | TauCeti.primitiveMinpoly γ ∈ arnoIrredPolyOfDegHeight d H} := by
    ext γ
    have hγ : IsAlgebraic ℚ γ := Algebra.IsAlgebraic.isAlgebraic γ
    simp only [Set.mem_ofPred_eq, mem_arnoIrredPolyOfDegHeight, mem_irredPolyOfDegHeight,
      mem_intPolyOfDegHeight_iff_supNorm, TauCeti.natDegree_primitiveMinpoly,
      TauCeti.naiveHeight_def, TauCeti.leadingCoeff_primitiveMinpoly_pos,
      TauCeti.irreducible_primitiveMinpoly hγ,
      leadingCoeff_primitiveMinpoly_eq_natDenominator_iff hγ, true_and, and_assoc]
  rw [hEq]
  exact ncard_preimage_primitiveMinpoly_eq hd
    (@Finset.filter_subset _ arnoPolyCond (Classical.decPred _) (irredPolyOfDegHeight d H))

end RootCounting

section ReducibleBounds

private noncomputable def boxPoly (deg M : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset (fun _ : Fin (deg + 1) ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))).image
    (fun c ↦ ∑ i : Fin (deg + 1), Polynomial.monomial i.val (c i))

private lemma mem_boxPoly_of_bounds {deg M : ℕ} {Q : ℤ[X]}
    (hdeg : Q.natDegree ≤ deg) (hbd : ∀ i, (Q.coeff i).natAbs ≤ M) :
    Q ∈ boxPoly deg M := by
  rw [boxPoly, Finset.mem_image]
  refine ⟨fun i ↦ Q.coeff i.val, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := hbd i.val
    omega
  · ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < deg + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        rw [Polynomial.coeff_monomial_apply]
        exact ite_eq_right (fun h ↦ hi (Fin.ext h))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero]
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro i _
        rw [Polynomial.coeff_monomial_apply]
        exact ite_eq_right (by omega)

private lemma card_boxPoly_le (deg M : ℕ) :
    (boxPoly deg M).card ≤ (2 * M + 1) ^ (deg + 1) := by
  calc (boxPoly deg M).card
      ≤ (Fintype.piFinset (fun _ : Fin (deg + 1) ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))).card :=
        Finset.card_image_le
    _ = (2 * M + 1) ^ (deg + 1) := by
        rw [Fintype.card_piFinset]
        simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
        rw [h]

private lemma supNorm_map_complex_eq (Q : ℤ[X]) :
    (Q.map (Int.castRingHom ℂ)).supNorm = Q.supNorm := by
  simp only [Polynomial.supNorm_eq_iSup, Polynomial.coeff_map, eq_intCast]
  congr 1
  ext i
  simp [Int.norm_eq_abs]

private lemma natHeight_eq_supNorm (Q : ℤ[X]) :
    ((Q.support.sup (fun i ↦ (Q.coeff i).natAbs) : ℕ) : ℝ) = Q.supNorm := by
  apply le_antisymm
  · by_cases hQ : Q = 0
    · simp [hQ]
    · have hne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ
      obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup Q.support hne (fun i ↦ (Q.coeff i).natAbs)
      rw [hmax]
      have hle := Q.le_supNorm i
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hle
      exact hle
  · obtain ⟨i, hi⟩ := Q.exists_eq_supNorm
    rw [hi, Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
    by_cases hci : Q.coeff i = 0
    · simp [hci]
    · exact_mod_cast Finset.le_sup (f := fun j ↦ (Q.coeff j).natAbs)
        (Polynomial.mem_support_iff.mpr hci)

private lemma natHeight_pos_of_ne_zero {Q : ℤ[X]} (hQ : Q ≠ 0) :
    0 < Q.support.sup (fun i ↦ (Q.coeff i).natAbs) := by
  have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hle : (Q.coeff Q.natDegree).natAbs ≤ Q.support.sup (fun i ↦ (Q.coeff i).natAbs) :=
    Finset.le_sup (f := fun j ↦ (Q.coeff j).natAbs) (Polynomial.mem_support_iff.mpr hlc)
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hlc) hle

private lemma mahler_factor_height_bound {d H : ℕ} {P A B : ℤ[X]}
    (hPdeg : P.natDegree = d) (hPsup : P.supNorm ≤ (H : ℝ))
    (hAB : P = A * B) (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    (A.support.sup (fun i ↦ (A.coeff i).natAbs)) *
        (B.support.sup (fun i ↦ (B.coeff i).natAbs)) ≤
      2 ^ d * (d + 1) * H := by
  let Aℂ := A.map (Int.castRingHom ℂ)
  let Bℂ := B.map (Int.castRingHom ℂ)
  let Pℂ := P.map (Int.castRingHom ℂ)
  have hPℂ : Pℂ = Aℂ * Bℂ := by
    dsimp only [Pℂ, Aℂ, Bℂ]
    rw [hAB, Polynomial.map_mul]
  have hAdeg : Aℂ.natDegree = A.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective A
  have hBdeg : Bℂ.natDegree = B.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective B
  have hPdegℂ : Pℂ.natDegree = d := by
    dsimp only [Pℂ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
  have hABdeg : A.natDegree + B.natDegree = d := by
    rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hPdeg]
  have hA_le : A.supNorm ≤ (2 : ℝ) ^ A.natDegree * Aℂ.mahlerMeasure := by
    calc A.supNorm = Aℂ.supNorm := (supNorm_map_complex_eq A).symm
      _ ≤ (Aℂ.natDegree.choose (Aℂ.natDegree / 2) : ℝ) * Aℂ.mahlerMeasure :=
        Polynomial.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure Aℂ
      _ ≤ (2 : ℝ) ^ A.natDegree * Aℂ.mahlerMeasure := by
        rw [hAdeg]
        refine mul_le_mul_of_nonneg_right ?_ (Polynomial.mahlerMeasure_nonneg Aℂ)
        exact_mod_cast Nat.choose_le_two_pow A.natDegree (A.natDegree / 2)
  have hB_le : B.supNorm ≤ (2 : ℝ) ^ B.natDegree * Bℂ.mahlerMeasure := by
    calc B.supNorm = Bℂ.supNorm := (supNorm_map_complex_eq B).symm
      _ ≤ (Bℂ.natDegree.choose (Bℂ.natDegree / 2) : ℝ) * Bℂ.mahlerMeasure :=
        Polynomial.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure Bℂ
      _ ≤ (2 : ℝ) ^ B.natDegree * Bℂ.mahlerMeasure := by
        rw [hBdeg]
        refine mul_le_mul_of_nonneg_right ?_ (Polynomial.mahlerMeasure_nonneg Bℂ)
        exact_mod_cast Nat.choose_le_two_pow B.natDegree (B.natDegree / 2)
  have hM_le : Pℂ.mahlerMeasure ≤ (d + 1 : ℝ) * (H : ℝ) := by
    have hsqrt : √((d : ℝ) + 1) ≤ (d : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    calc Pℂ.mahlerMeasure
        ≤ √((Pℂ.natDegree : ℝ) + 1) * Pℂ.supNorm :=
          Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm Pℂ
      _ = √((d : ℝ) + 1) * P.supNorm := by rw [hPdegℂ, supNorm_map_complex_eq]
      _ ≤ ((d : ℝ) + 1) * (H : ℝ) :=
          mul_le_mul hsqrt hPsup P.supNorm_nonneg (by positivity)
  have hreal : ((A.support.sup (fun i ↦ (A.coeff i).natAbs) *
      B.support.sup (fun i ↦ (B.coeff i).natAbs) : ℕ) : ℝ) ≤
      ((2 ^ d * (d + 1) * H : ℕ) : ℝ) := by
    push_cast
    rw [natHeight_eq_supNorm A, natHeight_eq_supNorm B]
    calc A.supNorm * B.supNorm
        ≤ ((2 : ℝ) ^ A.natDegree * Aℂ.mahlerMeasure) *
            ((2 : ℝ) ^ B.natDegree * Bℂ.mahlerMeasure) :=
          mul_le_mul hA_le hB_le B.supNorm_nonneg
            (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg Aℂ))
      _ = (2 : ℝ) ^ (A.natDegree + B.natDegree) * (Aℂ * Bℂ).mahlerMeasure := by
          rw [Polynomial.mahlerMeasure_mul, pow_add]; ring
      _ = (2 : ℝ) ^ d * Pℂ.mahlerMeasure := by rw [hABdeg, ← hPℂ]
      _ ≤ (2 : ℝ) ^ d * (((d : ℝ) + 1) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = (2 : ℝ) ^ d * ((d : ℝ) + 1) * (H : ℝ) := by ring
  exact_mod_cast hreal

private lemma exists_nontrivial_factor_of_prim_not_irred {d H : ℕ} (hd : 2 ≤ d) {P : ℤ[X]}
    (hP : P ∈ primPolyOfDegHeight d H \ irredPolyOfDegHeight d H) :
    ∃ A B : ℤ[X], P = A * B ∧ A ≠ 0 ∧ B ≠ 0 ∧ 1 ≤ A.natDegree ∧
      A.natDegree ≤ B.natDegree ∧ A.natDegree + B.natDegree = d := by
  rw [Finset.mem_sdiff, mem_primPolyOfDegHeight, mem_irredPolyOfDegHeight] at hP
  have hPmem := mem_intPolyOfDegHeight.mp hP.1.1
  have hPdeg : P.natDegree = d := hPmem.1
  have hP0 : P ≠ 0 := by
    intro h0; simp [h0] at hPdeg; omega
  have hPnu : ¬ IsUnit P := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hnirr : ¬ Irreducible P := fun hi ↦ hP.2 ⟨hP.1.1, hi⟩
  rw [irreducible_iff] at hnirr
  push Not at hnirr
  obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hnirr hPnu
  have ha0 : a ≠ 0 := fun h ↦ hP0 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hP0 (by simp [hab, h])
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra h
    have ha_deg : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at hab ha_nu
    have hu : IsUnit (a.coeff 0) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP.1.2) (a.coeff 0) ⟨b, hab⟩
    exact ha_nu (Polynomial.isUnit_C.mpr hu)
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra h
    have hb_deg : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg] at hab hb_nu
    have hu : IsUnit (b.coeff 0) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP.1.2) (b.coeff 0)
        ⟨a, by rw [hab, mul_comm]⟩
    exact hb_nu (Polynomial.isUnit_C.mpr hu)
  have hab_deg : a.natDegree + b.natDegree = d := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hPdeg]
  rcases le_total a.natDegree b.natDegree with hle | hle
  · exact ⟨a, b, hab, ha0, hb0, ha_pos, hle, hab_deg⟩
  · exact ⟨b, a, by rw [hab, mul_comm], hb0, ha0, hb_pos, hle, by omega⟩

/-- Dyadic Mahler-measure upper bound on the number of reducible primitive integer polynomials of
degree `d ≥ 2` and height at most `H`. -/
theorem card_reduciblePoly_le {d : ℕ} (hd : 2 ≤ d) (H : ℕ) :
    ((primPolyOfDegHeight d H \ irredPolyOfDegHeight d H).card : ℝ) ≤
      (d : ℝ) * (Nat.log 2 (2 ^ d * (d + 1) * H) + 1 : ℝ) *
        (15 * (2 ^ d * (d + 1) : ℝ)) ^ d * (H : ℝ) ^ d := by
  by_cases hH : H = 0
  · subst hH
    have hempty : intPolyOfDegHeight d 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      have := (mem_intPolyOfDegHeight.mp hP).2
      have hlc := this.1
      have hbd := this.2 P.natDegree
      rw [Polynomial.leadingCoeff] at hlc
      omega
    have hprim0 : primPolyOfDegHeight d 0 = ∅ := by
      rw [primPolyOfDegHeight_def, hempty]; simp
    simp [hprim0, show d ≠ 0 by omega]
  have hH_pos : 1 ≤ H := Nat.pos_of_ne_zero hH
  let K : ℕ := 2 ^ d * (d + 1)
  have hK_pos : 1 ≤ K := Nat.mul_pos (Nat.two_pow_pos d) (Nat.succ_pos d)
  have hKH_pos : 1 ≤ K * H := Nat.mul_pos hK_pos hH_pos
  let L := Nat.log 2 (K * H)
  let cover : Finset ℤ[X] :=
    (Finset.Icc 1 (d / 2)).biUnion fun a ↦
      (Finset.range (L + 1)).biUnion fun j ↦
        (boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly (d - a) (K * H / 2 ^ j)).image (fun p ↦ p.1 * p.2)
  have hsub : primPolyOfDegHeight d H \ irredPolyOfDegHeight d H ⊆ cover := by
    intro P hP
    obtain ⟨A, B, hAB, hA0, hB0, hA1, hAleB, hdegsum⟩ :=
      exists_nontrivial_factor_of_prim_not_irred hd hP
    have hPmem := mem_intPolyOfDegHeight_iff_supNorm.mp
      (mem_primPolyOfDegHeight.mp (Finset.mem_sdiff.mp hP).1).1
    let hA := A.support.sup (fun i ↦ (A.coeff i).natAbs)
    let hB := B.support.sup (fun i ↦ (B.coeff i).natAbs)
    have hA_pos : 0 < hA := natHeight_pos_of_ne_zero hA0
    have hB_pos : 0 < hB := natHeight_pos_of_ne_zero hB0
    have hprod : hA * hB ≤ K * H :=
      mahler_factor_height_bound hPmem.1 hPmem.2.2 hAB hA0 hB0
    let j := Nat.log 2 hA
    have hj_le : 2 ^ j ≤ hA := Nat.pow_log_le_self 2 (Nat.ne_of_gt hA_pos)
    have hj_lt : hA < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) hA
    have hj_range : j ∈ Finset.range (L + 1) := by
      rw [Finset.mem_range]
      have : hA ≤ K * H := le_trans (Nat.le_mul_of_pos_right hA hB_pos) hprod
      exact Nat.lt_succ_of_le (Nat.log_mono_right this)
    have hB_le : hB ≤ K * H / 2 ^ j := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos j)]
      calc hB * 2 ^ j = 2 ^ j * hB := mul_comm _ _
        _ ≤ hA * hB := Nat.mul_le_mul_right hB hj_le
        _ ≤ K * H := hprod
    have hA_box : A ∈ boxPoly A.natDegree (2 ^ (j + 1)) := by
      refine mem_boxPoly_of_bounds le_rfl fun i ↦ ?_
      by_cases hi : A.coeff i = 0
      · simp [hi]
      · exact le_trans (Finset.le_sup (f := fun k ↦ (A.coeff k).natAbs)
          (Polynomial.mem_support_iff.mpr hi)) (le_of_lt hj_lt)
    have hB_box : B ∈ boxPoly (d - A.natDegree) (K * H / 2 ^ j) := by
      refine mem_boxPoly_of_bounds (by omega) fun i ↦ ?_
      by_cases hi : B.coeff i = 0
      · simp [hi]
      · exact le_trans (Finset.le_sup (f := fun k ↦ (B.coeff k).natAbs)
          (Polynomial.mem_support_iff.mpr hi)) hB_le
    simp only [cover, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product]
    exact ⟨A.natDegree, ⟨hA1, by omega⟩, j, hj_range, (A, B), ⟨hA_box, hB_box⟩, hAB.symm⟩
  have hterm : ∀ a ∈ Finset.Icc 1 (d / 2), ∀ j ∈ Finset.range (L + 1),
      (((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly (d - a) (K * H / 2 ^ j)).image
        (fun p ↦ p.1 * p.2)).card : ℝ) ≤ (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by
    intro a ha j hj
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_range] at hj
    let b := d - a
    have hab : a ≤ b := by omega
    have hbd1 : b + 1 ≤ d := by omega
    have ha1d : a + 1 ≤ d := by omega
    have h2j_le : 2 ^ j ≤ K * H :=
      Nat.pow_le_of_le_log (Nat.ne_of_gt hKH_pos) (Nat.lt_succ_iff.mp hj)
    have hdiv_pos : 1 ≤ K * H / 2 ^ j := Nat.div_pos h2j_le (Nat.two_pow_pos j)
    have hA_card : ((boxPoly a (2 ^ (j + 1))).card : ℝ) ≤ (5 * (2 : ℝ) ^ j) ^ (a + 1) := by
      have h1 : (boxPoly a (2 ^ (j + 1))).card ≤ (2 * 2 ^ (j + 1) + 1) ^ (a + 1) :=
        card_boxPoly_le a (2 ^ (j + 1))
      have h2 : (2 * 2 ^ (j + 1) + 1 : ℝ) ≤ 5 * (2 : ℝ) ^ j := by
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      calc ((boxPoly a (2 ^ (j + 1))).card : ℝ)
          ≤ ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (a + 1) := by exact_mod_cast h1
        _ ≤ (5 * (2 : ℝ) ^ j) ^ (a + 1) := by
            gcongr; simpa [Nat.cast_pow] using h2
    have hB_card : ((boxPoly b (K * H / 2 ^ j)).card : ℝ) ≤
        (3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j) ^ (b + 1) := by
      have h1 : (boxPoly b (K * H / 2 ^ j)).card ≤ (2 * (K * H / 2 ^ j) + 1) ^ (b + 1) :=
        card_boxPoly_le b (K * H / 2 ^ j)
      have hq_le : ((K * H / 2 ^ j : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (K * H) (2 ^ j)
      have h2 : (2 * ((K * H / 2 ^ j : ℕ) : ℝ) + 1) ≤
          3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j := by
        have hq1 : (1 : ℝ) ≤ ((K * H / 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
        have h3q : 3 * ((K * H / 2 ^ j : ℕ) : ℝ) ≤ 3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j := by
          calc 3 * ((K * H / 2 ^ j : ℕ) : ℝ)
              ≤ 3 * ((K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hq_le (by norm_num)
            _ = 3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j := by ring
        linarith
      calc ((boxPoly b (K * H / 2 ^ j)).card : ℝ)
          ≤ ((2 * (K * H / 2 ^ j) + 1 : ℕ) : ℝ) ^ (b + 1) := by exact_mod_cast h1
        _ ≤ (3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j) ^ (b + 1) := by
            gcongr; simpa using h2
    have hcard_prod : (((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly b (K * H / 2 ^ j)).image
        (fun p ↦ p.1 * p.2)).card : ℝ) ≤
        ((boxPoly a (2 ^ (j + 1))).card : ℝ) * ((boxPoly b (K * H / 2 ^ j)).card : ℝ) := by
      have hci : ((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly b (K * H / 2 ^ j)).image
          (fun p : ℤ[X] × ℤ[X] ↦ p.1 * p.2)).card ≤
          (boxPoly a (2 ^ (j + 1))).card * (boxPoly b (K * H / 2 ^ j)).card :=
        le_trans Finset.card_image_le (le_of_eq (Finset.card_product _ _))
      exact_mod_cast hci
    calc (((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly b (K * H / 2 ^ j)).image
            (fun p ↦ p.1 * p.2)).card : ℝ)
        ≤ (5 * (2 : ℝ) ^ j) ^ (a + 1) * (3 * (K : ℝ) * (H : ℝ) / (2 : ℝ) ^ j) ^ (b + 1) :=
          le_trans hcard_prod (mul_le_mul hA_card hB_card (by positivity) (by positivity))
      _ = 5 ^ (a + 1) * (3 * (K : ℝ)) ^ (b + 1) * (H : ℝ) ^ (b + 1) *
            (((2 : ℝ) ^ j) ^ (a + 1) / ((2 : ℝ) ^ j) ^ (b + 1)) := by
          rw [mul_pow, div_pow, mul_pow, mul_pow]; ring
      _ ≤ 5 ^ d * (3 * (K : ℝ)) ^ d * (H : ℝ) ^ d * 1 := by
          have h1 : (5 : ℝ) ^ (a + 1) ≤ 5 ^ d := pow_le_pow_right₀ (by norm_num) ha1d
          have h2 : (3 * (K : ℝ)) ^ (b + 1) ≤ (3 * (K : ℝ)) ^ d := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
            exact pow_le_pow_right₀ (by linarith) hbd1
          have h3 : (H : ℝ) ^ (b + 1) ≤ (H : ℝ) ^ d :=
            pow_le_pow_right₀ (by exact_mod_cast hH_pos) hbd1
          have h4 : ((2 : ℝ) ^ j) ^ (a + 1) / ((2 : ℝ) ^ j) ^ (b + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
          gcongr
      _ = (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by
          rw [mul_one, ← mul_pow]; ring
  have hcover_card : (cover.card : ℝ) ≤
      (d : ℝ) * ((L : ℝ) + 1) * (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by
    have h1 : (cover.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 (d / 2),
        ∑ j ∈ Finset.range (L + 1),
          (((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly (d - a) (K * H / 2 ^ j)).image
            (fun p ↦ p.1 * p.2)).card : ℝ) := by
      have hc1 : cover.card ≤ ∑ a ∈ Finset.Icc 1 (d / 2),
          ∑ j ∈ Finset.range (L + 1),
            ((boxPoly a (2 ^ (j + 1)) ×ˢ boxPoly (d - a) (K * H / 2 ^ j)).image
              (fun p ↦ p.1 * p.2)).card := by
        refine le_trans Finset.card_biUnion_le ?_
        exact Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le
      exact_mod_cast hc1
    calc (cover.card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 (d / 2), ∑ _j ∈ Finset.range (L + 1),
            (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by
          refine le_trans h1 (Finset.sum_le_sum fun a ha ↦ ?_)
          exact Finset.sum_le_sum fun j hj ↦ hterm a ha j hj
      _ = ((Finset.Icc 1 (d / 2)).card : ℝ) * ((L + 1 : ℕ) : ℝ) *
            ((15 * (K : ℝ)) ^ d * (H : ℝ) ^ d) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (d : ℝ) * ((L : ℝ) + 1) * (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by
          have hcard_a : ((Finset.Icc 1 (d / 2)).card : ℝ) ≤ (d : ℝ) := by
            have : (Finset.Icc 1 (d / 2)).card ≤ d := by simp; omega
            exact_mod_cast this
          push_cast
          have hnonneg : 0 ≤ ((L : ℝ) + 1) * ((15 * (K : ℝ)) ^ d * (H : ℝ) ^ d) := by positivity
          calc ((Finset.Icc 1 (d / 2)).card : ℝ) * ((L : ℝ) + 1) *
                ((15 * (K : ℝ)) ^ d * (H : ℝ) ^ d)
              = ((Finset.Icc 1 (d / 2)).card : ℝ) *
                  (((L : ℝ) + 1) * ((15 * (K : ℝ)) ^ d * (H : ℝ) ^ d)) := by ring
            _ ≤ (d : ℝ) * (((L : ℝ) + 1) * ((15 * (K : ℝ)) ^ d * (H : ℝ) ^ d)) :=
                mul_le_mul_of_nonneg_right hcard_a hnonneg
            _ = (d : ℝ) * ((L : ℝ) + 1) * (15 * (K : ℝ)) ^ d * (H : ℝ) ^ d := by ring
  have hsub_card : ((primPolyOfDegHeight d H \ irredPolyOfDegHeight d H).card : ℝ) ≤
      (cover.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hK_eq : (K : ℝ) = (2 : ℝ) ^ d * ((d : ℝ) + 1) := by
    dsimp only [K]
    push_cast
    rfl
  rw [hK_eq] at hcover_card
  exact le_trans hsub_card hcover_card

private lemma sq_le_two_mul_two_pow (n : ℕ) : n ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hk : 3 ≤ k + 3 := by omega
      have hsq : (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := by nlinarith
      calc (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := hsq
        _ ≤ 2 * (2 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 3 + 1) := by rw [pow_succ]; ring

private lemma tendsto_log_add_one_div_zero (K : ℕ) :
    Filter.Tendsto (fun H : ℕ ↦ ((Nat.log 2 (K * H) : ℝ) + 1) / (H : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun H ↦ by positivity) ?_
    (show Filter.Tendsto (fun H : ℕ ↦ (√(2 * (K : ℝ)) * (√(H : ℝ))⁻¹ + (H : ℝ)⁻¹))
        Filter.atTop (nhds 0) by
      have hH_inv : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsqrt_atTop : Filter.Tendsto (fun H : ℕ ↦ √(H : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ ?_⟩
        have hb : max b 0 ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have h1 : max b 0 ≤ √(n : ℝ) := by
          rw [Real.le_sqrt (le_max_right _ _) (Nat.cast_nonneg n)]
          exact hb
        exact le_trans (le_max_left _ _) h1
      have hsqrt_inv : Filter.Tendsto (fun H : ℕ ↦ (√(H : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hsqrt_atTop
      simpa using (hsqrt_inv.const_mul (√(2 * (K : ℝ)))).add hH_inv)
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let j := Nat.log 2 (K * H)
  have hj_sq : (j : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (H : ℝ) := by
    by_cases hKH : K * H = 0
    · have hKH_R : (K : ℝ) * (H : ℝ) = 0 := by exact_mod_cast hKH
      rw [mul_assoc, hKH_R, mul_zero]
      simp [j, hKH]
    · have h1 : j ^ 2 ≤ 2 * 2 ^ j := sq_le_two_mul_two_pow j
      have h2 : 2 ^ j ≤ K * H := Nat.pow_log_le_self 2 hKH
      have h3 : j ^ 2 ≤ 2 * (K * H) := le_trans h1 (Nat.mul_le_mul_left 2 h2)
      have h3R : ((j ^ 2 : ℕ) : ℝ) ≤ ((2 * (K * H) : ℕ) : ℝ) := Nat.cast_le.mpr h3
      push_cast at h3R
      linarith
  have hj_le : (j : ℝ) ≤ √(2 * (K : ℝ)) * √(H : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hj_sq
  have hdiv : (j : ℝ) / (H : ℝ) ≤ √(2 * (K : ℝ)) * (√(H : ℝ))⁻¹ := by
    calc (j : ℝ) / (H : ℝ) ≤ (√(2 * (K : ℝ)) * √(H : ℝ)) / (H : ℝ) := by gcongr
      _ = √(2 * (K : ℝ)) * (√(H : ℝ) / (√(H : ℝ) * √(H : ℝ))) := by
          rw [Real.mul_self_sqrt (le_of_lt hH_pos)]; ring
      _ = √(2 * (K : ℝ)) * (√(H : ℝ))⁻¹ := by
          rw [div_mul_eq_div_div, div_self (ne_of_gt (Real.sqrt_pos.mpr hH_pos)), one_div]
  rw [add_div, one_div]
  linarith

/-- The proportion of reducible primitive integer polynomials of degree `d ≥ 2` among all
polynomials of degree `d` and height at most `H` tends to `0` relative to `H^(d + 1)`. -/
theorem tendsto_reduciblePoly_div_pow_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (((primPolyOfDegHeight d H \ irredPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1)))
      Filter.atTop (nhds 0) := by
  let C : ℝ := (d : ℝ) * (15 * (2 ^ d * (d + 1) : ℝ)) ^ d
  refine squeeze_zero' (Filter.Eventually.of_forall fun H ↦ by positivity) ?_
    (by simpa using (tendsto_log_add_one_div_zero (2 ^ d * (d + 1))).const_mul C)
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hbd := card_reduciblePoly_le hd H
  calc (((primPolyOfDegHeight d H \ irredPolyOfDegHeight d H).card : ℝ) / (H : ℝ) ^ (d + 1))
      ≤ ((d : ℝ) * (Nat.log 2 (2 ^ d * (d + 1) * H) + 1 : ℝ) *
          (15 * (2 ^ d * (d + 1) : ℝ)) ^ d * (H : ℝ) ^ d) / (H : ℝ) ^ (d + 1) := by gcongr
    _ = C * (((Nat.log 2 (2 ^ d * (d + 1) * H) : ℝ) + 1) / (H : ℝ)) := by
        rw [pow_succ]
        have hHd : (H : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hH_pos)
        dsimp only [C]
        field_simp [hHd, ne_of_gt hH_pos]

/-- The proportion of reducible Arno–Robinson–Wheeler primitive polynomials of degree `d ≥ 2`
tends to `0` relative to `H^(d + 1)`. -/
theorem tendsto_arnoReduciblePoly_div_pow_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun H : ℕ ↦
        (((arnoPrimPolyOfDegHeight d H \ arnoIrredPolyOfDegHeight d H).card : ℝ) /
          (H : ℝ) ^ (d + 1)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun H ↦ by positivity)
    (Filter.Eventually.of_forall fun H ↦ ?_) (tendsto_reduciblePoly_div_pow_zero hd)
  have hsub : arnoPrimPolyOfDegHeight d H \ arnoIrredPolyOfDegHeight d H ⊆
      primPolyOfDegHeight d H \ irredPolyOfDegHeight d H := by
    intro P hP
    rw [Finset.mem_sdiff, mem_arnoPrimPolyOfDegHeight, mem_arnoIrredPolyOfDegHeight] at hP
    rw [Finset.mem_sdiff]
    exact ⟨hP.1.1, fun hi ↦ hP.2 ⟨hi, hP.1.2⟩⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

end ReducibleBounds

end Height
