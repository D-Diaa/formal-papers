module

public import PaperLib.FieldTheory.QuadraticForm.PfisterWitt
public import PaperLib.FieldTheory.QuadraticForm.RationalAnisotropic
public import PaperLib.FieldTheory.QuadraticForm.Springer.QuadraticExact
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex
public import TauCeti.Algebra.CentralSimple.Quaternion

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Real
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.BaseChange

/-!
# Albert's Biquaternion Isotropy Theorem and Pfister's Ten-Dimensional Theorem

Over a field $K$ with $\mathrm{char}(K) \neq 2$ (`[Invertible (2 : K)]`), this module establishes
two classical pillars of the algebraic theory of quadratic forms via elementary Witt-ring and
Brauer-index arguments under standard Lean axioms:

1. **Albert's Biquaternion Isotropy Theorem** (Albert 1939; Lam, Ch. III, Thm. 4.8): for units
   $a_1, b_1, a_2, b_2 \in K^\times$, the biquaternion tensor product
   $(a_1, b_1)_K \otimes_K (a_2, b_2)_K$ fails to be a division algebra (equivalently has zero
   divisors, or has Schur index $\le 2$, or equals a single quaternion Brauer class $[(c, d)]$)
   if and only if the six-dimensional Albert form
   $\langle a_1, b_1, -a_1 b_1, -a_2, -b_2, a_2 b_2 \rangle$ (equivalently
   $\langle -a_1, -b_1, a_1 b_1, a_2, b_2, -a_2 b_2 \rangle$) is isotropic. Consequently, every
   $6$-dimensional regular form over $K$ with trivial signed discriminant and Clifford invariant
   of Schur index $\le 2$ (in particular, trivial Clifford invariant) is isotropic.
2. **Pfister's $10$-Dimensional Isotropy Theorem** (Pfister 1966, Satz 14; Lam, Ch. V, Prop. 2.8):
   every $10$-dimensional regular quadratic form over $K$ with trivial signed discriminant and
   trivial Clifford invariant is isotropic.
3. **Sharpness and non-vacuity witnesses**: over $\mathbb{R}$, the $8$-dimensional form
   $8 \langle 1 \rangle$ has trivial signed discriminant and trivial Clifford invariant yet is
   anisotropic (rank $8$ is sharp), and $10 \langle 1 \rangle$ is anisotropic of rank $10$ with
   nontrivial signed discriminant.

## Main declarations

* `PaperLib.RegularFormClass.exists_mkRankOne_mul_eq_pfisterFormClass_of_rank_eq_four`,
  `PaperLib.RegularFormClass.cliffordInvariant_eq_quaternionClass_of_rank_eq_four`: quaternion
  representation for rank-$4$ forms with trivial signed discriminant.
* `PaperLib.BrauerGroup.index_quaternionClass_le_two`: Schur index bound $\le 2$ for quaternion
  classes.
* `PaperLib.BrauerGroup.index_quaternionClass_mul_le_two_iff_not_anisotropic_albertForm`,
  `PaperLib.BrauerGroup.exists_eq_quaternionClass_iff_not_anisotropic_albertForm`,
  `PaperLib.QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_albertForm`,
  `PaperLib.QuaternionAlgebra.tensorProduct_exists_zeroDivisor_iff_not_anisotropic_albertForm`,
  `PaperLib.QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_signedAlbert`:
  **Albert's Biquaternion Isotropy Theorem**.
* `PaperLib.RegularFormClass.not_anisotropic_of_rank_eq_six_signedDiscr_zero_index_le_two`,
  `PaperLib.RegularFormClass.not_anisotropic_of_rank_eq_six_signedDiscr_zero_cliffordInvariant_one`:
  $6$-dimensional isotropy corollaries.
* `PaperLib.RegularFormClass.not_anisotropic_of_rank_ten_signedDiscr_zero_cliffordInvariant_one`:
  **Pfister's $10$-Dimensional Isotropy Theorem**.
* `PaperLib.RegularFormClass.anisotropic_nsmul_one_real`,
  `PaperLib.RegularFormClass.signedDiscr_eight_one_real`,
  `PaperLib.RegularFormClass.cliffordInvariant_eight_one_real`,
  `PaperLib.RegularFormClass.signedDiscr_ten_one_real_ne_zero`,
  `PaperLib.RegularFormClass.not_anisotropic_five_hyperbolic_real`: sharpness and non-vacuity
  witnesses over $\mathbb{R}$.
-/

public section

noncomputable section

open scoped Polynomial TensorProduct Quaternion
open Polynomial QuadraticMap QuadraticForm

namespace PaperLib

open TauCeti

universe u

/-! ### 1. Rank-Four Forms, Quaternion Invariants, and Quadratic Extensions -/

section Helpers

variable {K : Type u} [Field K]

private theorem even_nsmul_squareClass {n : ℕ} (hn : Even n) (x : SquareClassGroup K) :
    n • x = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, mul_nsmul']
  exact ZModModule.char_nsmul_eq_zero 2 (k • x)

private theorem odd_nsmul_squareClass {n : ℕ} (hn : Odd n) (x : SquareClassGroup K) :
    n • x = x := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_nsmul, one_nsmul, even_nsmul_squareClass ⟨k, by rw [two_mul]⟩]
  abel

private theorem add_self_squareClass (x : SquareClassGroup K) : x + x = 0 := by
  rw [← two_nsmul]
  exact ZModModule.char_nsmul_eq_zero 2 x

private theorem deg_quaternionAlgebra (a b : Kˣ) :
    Algebra.deg K ℍ[K, (a : K), (b : K)] = 2 :=
  Algebra.deg_eq_of_finrank_eq_sq
    (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)

private theorem exists_zeroDivisor_iff_not_forall_isUnit (A : Type*) [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    (∃ y z : A, y ≠ 0 ∧ z ≠ 0 ∧ y * z = 0) ↔ ¬ (∀ x : A, x ≠ 0 → IsUnit x) := by
  constructor
  · rintro ⟨y, z, hy0, hz0, hyz⟩ hunit
    obtain ⟨u, hu⟩ := hunit y hy0
    have hprod : (u : A) * z = 0 := hu.symm ▸ hyz
    exact hz0 (u.mul_right_eq_zero.mp hprod)
  · intro hnot
    push Not at hnot
    obtain ⟨y, hy0, hnu⟩ := hnot
    by_contra! hnozd
    have hinj : Function.Injective (LinearMap.mulLeft K y) := by
      intro a b hab
      have h0 : y * (a - b) = 0 := by
        calc y * (a - b) = y * a - y * b := mul_sub y a b
          _ = 0 := sub_eq_zero.mpr hab
      exact sub_eq_zero.mp (by_contra fun hne ↦ hnozd y (a - b) hy0 hne h0)
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
    have hzy : z * y = 1 := by
      have h0 : LinearMap.mulLeft K y (z * y - 1) = 0 := by
        simp only [LinearMap.mulLeft_apply, mul_sub, mul_one, ← mul_assoc]
        have hyz : y * z = 1 := hz
        rw [hyz, one_mul, sub_self]
      exact sub_eq_zero.mp (hinj (h0.trans (map_zero _).symm))
    exact hnu ⟨⟨y, z, hz, hzy⟩, rfl⟩

private theorem mkRankOne_congr_squareClass {a b : Kˣ} [Invertible (2 : K)]
    (h : squareClass a = squareClass b) :
    RegularFormClass.mkRankOne a = RegularFormClass.mkRankOne b := by
  obtain ⟨t, ht⟩ := (squareClass_eq_iff_isSquare_mul a b).mp h
  have hab : a = b * (t * b⁻¹) ^ 2 := by
    calc a = (a * b) * b⁻¹ := by group
      _ = t ^ 2 * b⁻¹ := by rw [ht, pow_two]
      _ = b * (t * b⁻¹) ^ 2 := by
        calc t ^ 2 * b⁻¹ = t ^ 2 * (b * (b⁻¹) ^ 2) := by congr 1; group
          _ = b * (t * b⁻¹) ^ 2 := by rw [mul_pow]; ac_rfl
  rw [hab, ← RegularFormClass.mkRankOne_mul]
  have hsq : RegularFormClass.mkRankOne ((t * b⁻¹) ^ 2) = 1 := by
    let p : RegularFormPresentation K := ⟨1, fun _ ↦ (t * b⁻¹) ^ 2⟩
    let q : RegularFormPresentation K := ⟨1, fun _ ↦ 1⟩
    have heq : (presentedForm p).Equivalent (presentedForm q) := by
      refine ⟨{
        toFun := fun v i ↦ ((t * b⁻¹ : Kˣ) : K) * v i
        invFun := fun v i ↦ ((t * b⁻¹ : Kˣ)⁻¹ : K) * v i
        left_inv := fun v ↦ funext fun i ↦ by
          dsimp only
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp
        right_inv := fun v ↦ funext fun i ↦ by
          dsimp only
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp
        map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add]
        map_smul' := fun r v ↦ funext fun i ↦ by simp [mul_left_comm]
        map_app' := fun v ↦ by
          change (presentedForm ⟨1, fun _ ↦ 1⟩) (fun i ↦ ((t * b⁻¹ : Kˣ) : K) * v i) =
            (presentedForm ⟨1, fun _ ↦ (t * b⁻¹) ^ 2⟩) v
          rw [presentedForm_apply, presentedForm_apply, Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, one_mul]
          ring }⟩
    rw [RegularFormClass.mkRankOne_def, ← RegularFormClass.mkRankOne_one,
      RegularFormClass.mkRankOne_def]
    exact Quotient.sound heq
  rw [hsq, mul_one]

private theorem mk_eq_sum_mkRankOne [Invertible (2 : K)] :
    ∀ (n : ℕ) (w : Fin n → Kˣ),
      Quotient.mk (regularFormSetoid K) ⟨n, w⟩ = ∑ i : Fin n, RegularFormClass.mkRankOne (w i)
  | 0, w => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, RegularFormClass.zero_def]
    exact congrArg (Quotient.mk (regularFormSetoid K))
      (RegularFormPresentation.ext rfl fun i ↦ Fin.elim0 i)
  | n + 1, w => by
    rw [RegularFormClass.mk_succ_eq_mk_rankOne_add, ← RegularFormClass.mkRankOne_def,
      mk_eq_sum_mkRankOne n (fun i ↦ w i.succ), Fin.sum_univ_succ]

private theorem isSquare_units_iff_coe {a : Kˣ} : IsSquare a ↔ IsSquare (a : K) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simp [hu]⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  have hr0 : r ≠ 0 := fun h0 ↦ a.ne_zero (by simp [hr, h0])
  exact ⟨Units.mk0 r hr0, Units.ext (by simp [hr])⟩

private theorem not_anisotropic_of_wittClass_eq_zero [Invertible (2 : K)]
    {q : RegularFormClass K} (hrank : q.rank ≠ 0) (hw : wittClass q = 0) :
    ¬ q.Anisotropic := by
  rw [← RegularFormClass.wittIndex_eq_zero_iff]
  intro hwi
  have hq0 : q = 0 := by
    have hw0 : wittClass q = wittClass (0 : RegularFormClass K) := by simpa using hw
    obtain ⟨m, n, hmn⟩ := wittClass_eq_iff_exists_nsmul.mp hw0
    have hq := RegularFormClass.wittDecomposition q
    rw [hwi, zero_nsmul, zero_add] at hq
    have han_q : q.Anisotropic := hq ▸ RegularFormClass.anisotropic_anisotropicPart q
    have hpart_m : RegularFormClass.anisotropicPart (m • hyperbolicClass K + q) = q :=
      RegularFormClass.anisotropicPart_eq han_q rfl
    have hpart_n : RegularFormClass.anisotropicPart (n • hyperbolicClass K + 0) = 0 :=
      RegularFormClass.anisotropicPart_eq RegularFormClass.anisotropic_zero rfl
    rw [hmn] at hpart_m
    exact hpart_m.symm.trans hpart_n
  rw [hq0, RegularFormClass.rank_zero] at hrank
  exact hrank rfl

section RankFourAndQuad

variable [Invertible (2 : K)]

/-- Every $4$-dimensional regular form class with trivial signed discriminant scales into a
$2$-fold Pfister form class $\langle\langle a, b \rangle\rangle$. -/
theorem RegularFormClass.exists_mkRankOne_mul_eq_pfisterFormClass_of_rank_eq_four
    {ψ : RegularFormClass K} (hrank : ψ.rank = 4) (hsd : ψ.signedDiscr = 0) :
    ∃ t a b : Kˣ, RegularFormClass.mkRankOne t * ψ = pfisterFormClass ![a, b] := by
  obtain ⟨⟨n, w⟩, rfl⟩ := Quotient.exists_rep ψ
  rw [RegularFormClass.rank_mk] at hrank
  subst hrank
  let t : Kˣ := w 0
  let a : Kˣ := -(t * w 1)
  let b : Kˣ := -(t * w 2)
  refine ⟨t, a, b, ?_⟩
  have heven4 : Even (RegularFormClass.rank (Quotient.mk (regularFormSetoid K) ⟨4, w⟩)) := by
    rw [RegularFormClass.rank_mk]; exact ⟨2, rfl⟩
  have hscaled_sd :
      (RegularFormClass.mkRankOne t * Quotient.mk (regularFormSetoid K) ⟨4, w⟩).signedDiscr =
        0 := by
    rw [RegularFormClass.mkRankOne_def, RegularFormClass.signedDiscr_mk_rankOne_mul_of_even t
      heven4, hsd]
  have htw : RegularFormClass.mkRankOne t * Quotient.mk (regularFormSetoid K) ⟨4, w⟩ =
      Quotient.mk (regularFormSetoid K) ⟨4, fun i ↦ t * w i⟩ := by
    rw [RegularFormClass.mkRankOne_def, RegularFormClass.mk_mul_mk,
      RegularFormPresentation.rankOne_tmul]
  have hmul : RegularFormClass.mkRankOne t * Quotient.mk (regularFormSetoid K) ⟨4, w⟩ =
      RegularFormClass.mkRankOne (t * w 0) + RegularFormClass.mkRankOne (t * w 1) +
        RegularFormClass.mkRankOne (t * w 2) + RegularFormClass.mkRankOne (t * w 3) := by
    rw [htw, mk_eq_sum_mkRankOne 4, Fin.sum_univ_four]
  have h0 : RegularFormClass.mkRankOne (t * w 0) = 1 := by
    rw [← RegularFormClass.mkRankOne_one]
    exact mkRankOne_congr_squareClass ((squareClass_eq_iff_isSquare_mul _ _).mpr
      ⟨t, by simp [t]⟩)
  have h3 : RegularFormClass.mkRankOne (t * w 3) = RegularFormClass.mkRankOne (a * b) := by
    apply mkRankOne_congr_squareClass
    rw [htw, RegularFormClass.signedDiscr_mk,
      even_nsmul_squareClass (⟨3, by decide⟩ : Even (Nat.choose 4 2))] at hscaled_sd
    have hsc : squareClass (∏ i : Fin 4, t * w i) = 0 := by
      rw [← hscaled_sd]; abel
    rw [squareClass_eq_zero_iff] at hsc
    obtain ⟨r, hr⟩ := hsc
    rw [Fin.prod_univ_four] at hr
    rw [squareClass_eq_iff_isSquare_mul]
    refine ⟨r * t⁻¹, ?_⟩
    calc (t * w 3) * (a * b)
        = t * t * t * w 1 * w 2 * w 3 := by simp [a, b, mul_neg, neg_mul]; ac_rfl
      _ = ((t * w 0) * (t * w 1) * (t * w 2) * (t * w 3)) * (t⁻¹) ^ 2 :=
        Units.ext (by simp [t]; field_simp)
      _ = (r * r) * (t⁻¹) ^ 2 := by rw [hr]
      _ = (r * t⁻¹) * (r * t⁻¹) := by rw [pow_two]; ac_rfl
  rw [hmul, h0, h3, show t * w 1 = -a by simp [a], show t * w 2 = -b by simp [b]]
  have hpf4 : Quotient.mk (regularFormSetoid K) ⟨4, ![1, -a, -b, a * b]⟩ =
      1 + RegularFormClass.mkRankOne (-a) + RegularFormClass.mkRankOne (-b) +
        RegularFormClass.mkRankOne (a * b) := by
    rw [mk_eq_sum_mkRankOne 4, Fin.sum_univ_four]
    simp [RegularFormClass.mkRankOne_one, add_assoc]
  exact ((pfisterFormClass_two a b).trans hpf4).symm

/-- Every $4$-dimensional regular form class with trivial signed discriminant has Clifford
invariant equal to a single quaternion symbol `[(a, b)]`. -/
theorem RegularFormClass.cliffordInvariant_eq_quaternionClass_of_rank_eq_four
    {ψ : RegularFormClass K} (hrank : ψ.rank = 4) (hsd : ψ.signedDiscr = 0) :
    ∃ a b : Kˣ, ψ.cliffordInvariant = BrauerGroup.quaternionClass a b := by
  obtain ⟨t, a, b, ht⟩ :=
    RegularFormClass.exists_mkRankOne_mul_eq_pfisterFormClass_of_rank_eq_four hrank hsd
  refine ⟨a, b, ?_⟩
  rw [← RegularFormClass.cliffordInvariant_mk_rankOne_mul_of_signedDiscr_eq_zero t hsd,
    ← RegularFormClass.mkRankOne_def, ht,
    RegularFormClass.cliffordInvariant_pfisterFormClass_two]

/-- Every quaternion symbol class `[(a, b)]` has Schur index at most `2`. -/
theorem BrauerGroup.index_quaternionClass_le_two (a b : Kˣ) :
    PaperLib.BrauerGroup.index (BrauerGroup.quaternionClass a b) ≤ 2 := by
  rw [BrauerGroup.quaternionClass_def, PaperLib.BrauerGroup.index_mk]
  exact (Algebra.index_le_deg K ℍ[K, (a : K), (b : K)]).trans_eq (deg_quaternionAlgebra a b)

end RankFourAndQuad

namespace FieldTheory.QuadraticForm

/-- A degree-$2$ field extension `L / K` in characteristic $\neq 2$ is generated by an element
`y ∉ Set.range (algebraMap K L)` with `y ^ 2 = algebraMap K L d` for a non-square `d : Kˣ`. -/
theorem exists_notMem_range_sq_eq_of_finrank_eq_two {L : Type*} [Field L] [Algebra K L]
    [Invertible (2 : K)] (hfin : Module.finrank K L = 2) :
    ∃ (y : L) (d : Kˣ),
      y ∉ Set.range (algebraMap K L) ∧ y ^ 2 = algebraMap K L (d : K) ∧ ¬ IsSquare (d : K) := by
  let _ : Algebra.IsQuadraticExtension K L := ⟨hfin⟩
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  obtain ⟨a, b, hθ2⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hθ (θ ^ 2)
  let y : L := θ - algebraMap K L (a * ⅟2)
  have hy : y ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    apply hθ
    refine ⟨c + a * ⅟2, ?_⟩
    rw [map_add, hc]
    dsimp [y]; ring
  have hy2 : y ^ 2 = algebraMap K L (b + (a * ⅟2) ^ 2) := by
    have h2 : algebraMap K L (2 * (a * ⅟2)) = algebraMap K L a := by
      congr 1; rw [mul_left_comm, mul_invOf_self, mul_one]
    calc y ^ 2 = θ ^ 2 - 2 * algebraMap K L (a * ⅟2) * θ + (algebraMap K L (a * ⅟2)) ^ 2 := by
          dsimp [y]; ring
      _ = (algebraMap K L b + algebraMap K L a * θ) - algebraMap K L (2 * (a * ⅟2)) * θ +
          algebraMap K L ((a * ⅟2) ^ 2) := by
          rw [hθ2, ← map_ofNat (algebraMap K L) 2, ← map_mul, ← map_pow]
      _ = algebraMap K L (b + (a * ⅟2) ^ 2) := by
          rw [h2, map_add]; ring
  have hd0 : b + (a * ⅟2) ^ 2 ≠ 0 := by
    intro h0
    have hy0 : y ^ 2 = 0 := by rw [hy2, h0, map_zero]
    exact hy ⟨0, by rw [map_zero]; exact (sq_eq_zero_iff.mp hy0).symm⟩
  let d : Kˣ := Units.mk0 (b + (a * ⅟2) ^ 2) hd0
  refine ⟨y, d, hy, hy2, ?_⟩
  rintro ⟨r, hr⟩
  have hsq : y ^ 2 = (algebraMap K L r) ^ 2 := by
    rw [hy2, ← map_pow]
    exact congrArg (algebraMap K L) (by simpa [d, pow_two] using hr)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact hy ⟨r, h.symm⟩
  · exact hy ⟨-r, by rw [map_neg, h]⟩

/-- For any non-square unit `d : Kˣ`, the polynomial `X ^ 2 - C (d : K)` is irreducible. -/
theorem irreducible_X_sq_sub_C_of_not_isSquare {d : Kˣ} (hd : ¬ IsSquare (d : K)) :
    Irreducible (X ^ 2 - C (d : K) : K[X]) :=
  _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two (a := (d : K))
    fun b hb ↦ hd ⟨b, by rw [← pow_two]; exact hb.symm⟩

end FieldTheory.QuadraticForm

end Helpers

/-! ### 2. Albert's Biquaternion Isotropy Theorem -/

section AlbertBiquaternion

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- The six-dimensional Albert form has trivial signed discriminant. -/
theorem RegularFormClass.signedDiscr_albertForm (a b c d : Kˣ) :
    (formClass (albertForm a b c d) (nondegenerate_albertForm a b c d)).signedDiscr = 0 := by
  have hclass : formClass (albertForm a b c d) (nondegenerate_albertForm a b c d) =
      Quotient.mk (regularFormSetoid K) ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩ :=
    formClass_mk _ _ _ (albertForm_eq_presentedForm a b c d ▸ QuadraticMap.Equivalent.refl _)
  rw [hclass, RegularFormClass.signedDiscr_mk]
  have hprod : squareClass (∏ i : Fin 6, (![a, b, -(a * b), -c, -d, c * d] : Fin 6 → Kˣ) i) =
      squareClass (-1 : Kˣ) := by
    rw [Fin.prod_univ_six, squareClass_eq_iff_isSquare_mul]
    refine ⟨a * b * c * d, ?_⟩
    simp [Fin.isValue, mul_neg, neg_mul]
    ac_rfl
  rw [odd_nsmul_squareClass (⟨7, by decide⟩ : Odd (Nat.choose 6 2)), hprod,
    add_self_squareClass]

/-- The Clifford invariant of the six-dimensional Albert form `albertForm a b c d` equals the
biquaternion Brauer class `[(a, b)] · [(c, d)]`. -/
theorem RegularFormClass.cliffordInvariant_albertForm (a b c d : Kˣ) :
    (formClass (albertForm a b c d) (nondegenerate_albertForm a b c d)).cliffordInvariant =
      BrauerGroup.quaternionClass a b * BrauerGroup.quaternionClass c d := by
  let q := formClass (albertForm a b c d) (nondegenerate_albertForm a b c d)
  have hw : wittClass q = pfisterClass ![c, d] - pfisterClass ![a, b] :=
    wittClass_albertForm_eq_sub a b c d
  have hmem_cd : pfisterClass ![c, d] ∈ fundamentalIdeal K ^ 2 :=
    pfisterClass_mem_fundamentalIdeal_pow ![c, d]
  have hmem_ab : pfisterClass ![a, b] ∈ fundamentalIdeal K ^ 2 :=
    pfisterClass_mem_fundamentalIdeal_pow ![a, b]
  have hmem_q : wittClass q ∈ fundamentalIdeal K ^ 2 := by
    rw [hw]; exact Submodule.sub_mem _ hmem_cd hmem_ab
  have hhom : cliffordHomI2 ⟨wittClass q, hmem_q⟩ =
      cliffordHomI2 ⟨pfisterClass ![c, d], hmem_cd⟩ -
        cliffordHomI2 ⟨pfisterClass ![a, b], hmem_ab⟩ := by
    rw [← map_sub]
    exact congrArg cliffordHomI2 (Subtype.ext hw)
  simp only [cliffordHomI2_apply, WittRing.cliffordInvariant_wittClass,
    WittRing.cliffordInvariant_pfisterClass_two] at hhom
  have h2 : Additive.ofMul (BrauerGroup.quaternionClass a b) +
      Additive.ofMul (BrauerGroup.quaternionClass a b) = 0 := by
    rw [← ofMul_mul, ← pow_two, BrauerGroup.quaternionClass_sq, ofMul_one]
  have hneg : -Additive.ofMul (BrauerGroup.quaternionClass a b) =
      Additive.ofMul (BrauerGroup.quaternionClass a b) := neg_eq_of_add_eq_zero_right h2
  rw [sub_eq_add_neg, hneg] at hhom
  exact (Additive.ofMul.injective hhom).trans (mul_comm _ _)

private theorem baseChange_one_add_mkRankOne_neg_eq_hyperbolicClass {L : Type*} [Field L]
    [Algebra K L] [Invertible (2 : L)] {y : L} {d : Kˣ} (hy2 : y ^ 2 = algebraMap K L (d : K)) :
    RegularFormClass.baseChange L (1 + RegularFormClass.mkRankOne (-d)) = hyperbolicClass L := by
  rw [RegularFormClass.baseChange_add, RegularFormClass.baseChange_one,
    PaperLib.RegularFormClass.baseChange_mkRankOne, RegularFormClass.mkRankOne_def]
  refine RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one
    (by rw [RegularFormClass.rank_add, RegularFormClass.rank_one, RegularFormClass.rank_mk]; rfl) ?_
  have hsqd : IsSquare (Units.map (algebraMap K L).toMonoidHom d) :=
    isSquare_units_iff_coe.mpr ⟨y, by simpa [pow_two] using hy2.symm⟩
  have hneg : Units.map (algebraMap K L).toMonoidHom (-d) =
      (-1 : Lˣ) * Units.map (algebraMap K L).toMonoidHom d := Units.ext (by simp)
  rw [RegularFormClass.discr_add, RegularFormClass.discr_one, RegularFormClass.discr_mk,
    Fin.prod_univ_one, hneg, squareClass_mul, (squareClass_eq_zero_iff _).mpr hsqd]
  abel

private theorem wittClass_baseChange_albertForm_eq_zero {L : Type u} [Field L] [Algebra K L]
    [Invertible (2 : L)] {a₁ b₁ a₂ b₂ : Kˣ}
    (hLx : BrauerGroup.baseChange K L
      (BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂) = 1) :
    wittClass ((formClass (albertForm a₁ b₁ a₂ b₂)
      (nondegenerate_albertForm a₁ b₁ a₂ b₂)).baseChange L) = 0 := by
  have hbc_eq : BrauerGroup.quaternionClass
      (Units.map (algebraMap K L).toMonoidHom a₁)
      (Units.map (algebraMap K L).toMonoidHom b₁) =
      BrauerGroup.quaternionClass
        (Units.map (algebraMap K L).toMonoidHom a₂)
        (Units.map (algebraMap K L).toMonoidHom b₂) := by
    rw [map_mul, BrauerGroup.baseChange_quaternionClass,
      BrauerGroup.baseChange_quaternionClass] at hLx
    calc BrauerGroup.quaternionClass
          (Units.map (algebraMap K L).toMonoidHom a₁)
          (Units.map (algebraMap K L).toMonoidHom b₁)
        = BrauerGroup.quaternionClass
            (Units.map (algebraMap K L).toMonoidHom a₁)
            (Units.map (algebraMap K L).toMonoidHom b₁) *
          (BrauerGroup.quaternionClass
            (Units.map (algebraMap K L).toMonoidHom a₂)
            (Units.map (algebraMap K L).toMonoidHom b₂) *
          BrauerGroup.quaternionClass
            (Units.map (algebraMap K L).toMonoidHom a₂)
            (Units.map (algebraMap K L).toMonoidHom b₂)) := by
          rw [← pow_two, BrauerGroup.quaternionClass_sq, mul_one]
      _ = 1 * BrauerGroup.quaternionClass
            (Units.map (algebraMap K L).toMonoidHom a₂)
            (Units.map (algebraMap K L).toMonoidHom b₂) := by
          rw [← mul_assoc, hLx]
      _ = _ := one_mul _
  rw [← WittRing.baseChange_wittClass, wittClass_albertForm_eq_sub, map_sub,
    WittRing.baseChange_pfisterClass, WittRing.baseChange_pfisterClass]
  have hcd : (fun i : Fin 2 ↦ Units.map (algebraMap K L).toMonoidHom (![a₂, b₂] i)) =
      ![Units.map (algebraMap K L).toMonoidHom a₂,
        Units.map (algebraMap K L).toMonoidHom b₂] := by
    funext i; fin_cases i <;> rfl
  have hab : (fun i : Fin 2 ↦ Units.map (algebraMap K L).toMonoidHom (![a₁, b₁] i)) =
      ![Units.map (algebraMap K L).toMonoidHom a₁,
        Units.map (algebraMap K L).toMonoidHom b₁] := by
    funext i; fin_cases i <;> rfl
  rw [hcd, hab, pfisterClass_two_eq_of_quaternionClass_eq hbc_eq, sub_self]

private theorem rank_mkRankOne_mul_one_add_neg (u d : Kˣ) :
    (RegularFormClass.mkRankOne u * (1 + RegularFormClass.mkRankOne (-d))).rank = 2 := by
  rw [RegularFormClass.rank_mul, RegularFormClass.rank_mkRankOne, one_mul,
    RegularFormClass.rank_add, RegularFormClass.rank_one, RegularFormClass.rank_mkRankOne]

private theorem signedDiscr_mkRankOne_mul_one_add_neg (u d : Kˣ) :
    (RegularFormClass.mkRankOne u * (1 + RegularFormClass.mkRankOne (-d))).signedDiscr =
      squareClass d := by
  rw [mul_add, mul_one, RegularFormClass.mkRankOne_mul, RegularFormClass.signedDiscr_add,
    RegularFormClass.rank_mkRankOne, RegularFormClass.rank_mkRankOne, one_mul,
    RegularFormClass.mkRankOne_def, RegularFormClass.mkRankOne_def,
    RegularFormClass.signedDiscr_mk_rankOne, RegularFormClass.signedDiscr_mk_rankOne,
    one_nsmul, ← squareClass_mul, ← squareClass_mul]
  have hneg : (-1 * u) * (u * -d) = d * u ^ 2 := Units.ext (by simp; ring)
  rw [hneg, squareClass_mul, (squareClass_eq_zero_iff (u ^ 2)).mpr ⟨u, pow_two u⟩]
  abel

private theorem quadratic_witt_descent_step {L : Type u} [Field L] [Algebra K L]
    [Invertible (2 : L)] (hLdeg : Module.finrank K L = 2) {y : L} {d : Kˣ}
    (hy : y ∉ Set.range (algebraMap K L)) (hy2 : y ^ 2 = algebraMap K L (d : K))
    {m : ℕ} {q : RegularFormClass K} (hm : q.rank = m + 2) (hq_ani : q.Anisotropic)
    (hwL : wittClass (q.baseChange L) = 0) :
    ∃ (u : Kˣ) (q' : RegularFormClass K),
      q = RegularFormClass.mkRankOne u * (1 + RegularFormClass.mkRankOne (-d)) + q' ∧
        q'.rank = m ∧ q'.Anisotropic ∧ wittClass (q'.baseChange L) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hqL_iso : ¬ (q.baseChange L).Anisotropic :=
      not_anisotropic_of_wittClass_eq_zero
        (by rw [RegularFormClass.rank_baseChange, hm]; decide) hwL
    obtain ⟨u, q', hsplit⟩ :=
      (RegularFormClass.not_anisotropic_baseChange_quadratic_iff hLdeg hy hy2 hq_ani).mp hqL_iso
    simp only [← RegularFormClass.mkRankOne_def] at hsplit
    have hq'_rank : q'.rank = 0 := by
      have hr := congrArg RegularFormClass.rank hsplit
      rw [hm, RegularFormClass.rank_add, rank_mkRankOne_mul_one_add_neg] at hr
      omega
    have hq'0 : q' = 0 := RegularFormClass.rank_eq_zero_iff.mp hq'_rank
    exact ⟨u, q', hsplit, hq'_rank, hq'0 ▸ RegularFormClass.anisotropic_zero,
      by rw [hq'0, RegularFormClass.baseChange_zero, map_zero]⟩
  · have hqL_iso : ¬ (q.baseChange L).Anisotropic :=
      not_anisotropic_of_wittClass_eq_zero
        (by rw [RegularFormClass.rank_baseChange, hm]; omega) hwL
    obtain ⟨u, q', hsplit⟩ :=
      (RegularFormClass.not_anisotropic_baseChange_quadratic_iff hLdeg hy hy2 hq_ani).mp hqL_iso
    simp only [← RegularFormClass.mkRankOne_def] at hsplit
    have hq'_ani : q'.Anisotropic :=
      PaperLib.RegularFormClass.anisotropic_of_anisotropic_add_right (hsplit ▸ hq_ani)
    have hq'_rank : q'.rank = m := by
      have hr := congrArg RegularFormClass.rank hsplit
      rw [hm, RegularFormClass.rank_add, rank_mkRankOne_mul_one_add_neg] at hr
      omega
    have hwL' : wittClass (q'.baseChange L) = 0 := by
      have hq_bc := congrArg (RegularFormClass.baseChange L) hsplit
      rw [RegularFormClass.baseChange_add, RegularFormClass.baseChange_mul,
        baseChange_one_add_mkRankOne_neg_eq_hyperbolicClass hy2,
        PaperLib.RegularFormClass.baseChange_mkRankOne, RegularFormClass.mkRankOne_def,
        RegularFormClass.mk_rankOne_mul_hyperbolicClass] at hq_bc
      have hw_eq := congrArg wittClass hq_bc
      rw [map_add, wittClass_hyperbolicClass, zero_add] at hw_eq
      exact hw_eq.symm.trans hwL
    exact ⟨u, q', hsplit, hq'_rank, hq'_ani, hwL'⟩

private theorem exists_eq_quaternionClass_of_not_anisotropic_albertForm {a₁ b₁ a₂ b₂ : Kˣ}
    (hiso : ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic) :
    ∃ c d : Kˣ, BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂ =
      BrauerGroup.quaternionClass c d := by
  let q := formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂)
  have hq_iso : ¬ q.Anisotropic := by
    rwa [← QuadraticForm.anisotropic_formClass (albertForm a₁ b₁ a₂ b₂) _] at hiso
  have hwi : q.wittIndex ≠ 0 := by
    rwa [ne_eq, RegularFormClass.wittIndex_eq_zero_iff]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hwi
  let ψ : RegularFormClass K := m • hyperbolicClass K + q.anisotropicPart
  have hq_split : q = hyperbolicClass K + ψ := by
    conv_lhs => rw [RegularFormClass.wittDecomposition q, hm, Nat.succ_eq_add_one, add_comm m 1,
      add_nsmul, one_nsmul, add_assoc]
  have hrank_ψ : ψ.rank = 4 := by
    have hr := congrArg RegularFormClass.rank hq_split
    have hq6 : q.rank = 6 := by rw [rank_formClass]; simp
    rw [hq6, RegularFormClass.rank_add, rank_hyperbolicClass] at hr
    omega
  have hsd_ψ : ψ.signedDiscr = 0 := by
    have hsd := RegularFormClass.signedDiscr_albertForm a₁ b₁ a₂ b₂
    change q.signedDiscr = 0 at hsd
    rw [hq_split, add_comm (hyperbolicClass K) ψ,
      RegularFormClass.signedDiscr_add_hyperbolicClass] at hsd
    exact hsd
  obtain ⟨c, d, hcd⟩ :=
    RegularFormClass.cliffordInvariant_eq_quaternionClass_of_rank_eq_four hrank_ψ hsd_ψ
  refine ⟨c, d, ?_⟩
  rw [← RegularFormClass.cliffordInvariant_albertForm a₁ b₁ a₂ b₂]
  change q.cliffordInvariant = BrauerGroup.quaternionClass c d
  rw [hq_split, ← one_nsmul (hyperbolicClass K),
    RegularFormClass.cliffordInvariant_nsmul_hyperbolicClass_add, hcd]

private theorem not_anisotropic_albertForm_of_index_le_two {a₁ b₁ a₂ b₂ : Kˣ}
    (hidx : PaperLib.BrauerGroup.index
      (BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂) ≤ 2) :
    ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
  let x : BrauerGroup K := BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂
  let q := formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂)
  change PaperLib.BrauerGroup.index x ≤ 2 at hidx
  have hpos : 0 < PaperLib.BrauerGroup.index x := PaperLib.BrauerGroup.index_pos x
  have hq6 : q.rank = 6 := by rw [rank_formClass]; simp
  rcases (by omega : PaperLib.BrauerGroup.index x = 1 ∨
      PaperLib.BrauerGroup.index x = 2) with h1 | h2
  · have hx1 : x = 1 := PaperLib.BrauerGroup.index_eq_one_iff.mp h1
    have heq : BrauerGroup.quaternionClass a₁ b₁ = BrauerGroup.quaternionClass a₂ b₂ := by
      calc BrauerGroup.quaternionClass a₁ b₁
          = BrauerGroup.quaternionClass a₁ b₁ * 1 := (mul_one _).symm
        _ = BrauerGroup.quaternionClass a₁ b₁ *
            (BrauerGroup.quaternionClass a₂ b₂ * BrauerGroup.quaternionClass a₂ b₂) := by
          rw [← pow_two, BrauerGroup.quaternionClass_sq]
        _ = x * BrauerGroup.quaternionClass a₂ b₂ := by simp [x, mul_assoc]
        _ = BrauerGroup.quaternionClass a₂ b₂ := by rw [hx1, one_mul]
    have hw0 : wittClass q = 0 := by
      rw [wittClass_albertForm_eq_sub, pfisterClass_two_eq_of_quaternionClass_eq heq, sub_self]
    rw [← QuadraticForm.anisotropic_formClass (albertForm a₁ b₁ a₂ b₂)
      (nondegenerate_albertForm a₁ b₁ a₂ b₂)]
    exact not_anisotropic_of_wittClass_eq_zero (by rw [hq6]; decide) hw0
  · obtain ⟨L, hLf, hLa, hLfin, _, hLdeg, hLx⟩ :=
      PaperLib.BrauerGroup.exists_isSeparable_finrank_eq_index_and_baseChange_eq_one x
    let _ := hLf
    let _ := hLa
    let _ : Invertible (2 : L) := invertibleTwoOfBaseField K L
    rw [h2] at hLdeg
    obtain ⟨y, d, hy, hy2, hdnsq⟩ :=
      FieldTheory.QuadraticForm.exists_notMem_range_sq_eq_of_finrank_eq_two hLdeg
    have hwL : wittClass (q.baseChange L) = 0 := wittClass_baseChange_albertForm_eq_zero hLx
    intro hani
    rw [← QuadraticForm.anisotropic_formClass (albertForm a₁ b₁ a₂ b₂)
      (nondegenerate_albertForm a₁ b₁ a₂ b₂)] at hani
    obtain ⟨u₁, q₄, hq_split1, hq4_rank, hq4_ani, hw4L⟩ :=
      quadratic_witt_descent_step hLdeg hy hy2 hq6 hani hwL
    obtain ⟨u₂, q₂, hq4_split, hq2_rank, hq2_ani, hw2L⟩ :=
      quadratic_witt_descent_step hLdeg hy hy2 hq4_rank hq4_ani hw4L
    obtain ⟨u₃, q₀, hq2_split, hq0_rank, _, _⟩ :=
      quadratic_witt_descent_step hLdeg hy hy2 hq2_rank hq2_ani hw2L
    have hq0_eq : q₀ = 0 := RegularFormClass.rank_eq_zero_iff.mp hq0_rank
    have hq_full : q =
        RegularFormClass.mkRankOne u₁ * (1 + RegularFormClass.mkRankOne (-d)) +
          (RegularFormClass.mkRankOne u₂ * (1 + RegularFormClass.mkRankOne (-d)) +
            RegularFormClass.mkRankOne u₃ * (1 + RegularFormClass.mkRankOne (-d))) := by
      rw [hq_split1, hq4_split, hq2_split, hq0_eq, add_zero]
    have hsd_q : q.signedDiscr = squareClass d := by
      rw [hq_full, RegularFormClass.signedDiscr_add, RegularFormClass.signedDiscr_add,
        RegularFormClass.rank_add, rank_mkRankOne_mul_one_add_neg, rank_mkRankOne_mul_one_add_neg,
        rank_mkRankOne_mul_one_add_neg, even_nsmul_squareClass (by decide),
        even_nsmul_squareClass (by decide), signedDiscr_mkRankOne_mul_one_add_neg,
        signedDiscr_mkRankOne_mul_one_add_neg, signedDiscr_mkRankOne_mul_one_add_neg]
      calc (0 : SquareClassGroup K) + squareClass d + (0 + squareClass d + squareClass d)
          = squareClass d + (squareClass d + squareClass d) := by abel
        _ = squareClass d := by rw [add_self_squareClass]; abel
    have hsd0 : q.signedDiscr = 0 := RegularFormClass.signedDiscr_albertForm a₁ b₁ a₂ b₂
    rw [hsd0, eq_comm, squareClass_eq_zero_iff, isSquare_units_iff_coe] at hsd_q
    exact hdnsq hsd_q

/-- **Albert's Biquaternion Isotropy Theorem (Schur index form)**: the product
`[(a₁, b₁)] · [(a₂, b₂)]` has Schur index at most `2` if and only if the Albert form
`albertForm a₁ b₁ a₂ b₂` is isotropic. -/
theorem BrauerGroup.index_quaternionClass_mul_le_two_iff_not_anisotropic_albertForm
    (a₁ b₁ a₂ b₂ : Kˣ) :
    PaperLib.BrauerGroup.index
        (BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂) ≤ 2 ↔
      ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
  refine ⟨not_anisotropic_albertForm_of_index_le_two, fun hiso ↦ ?_⟩
  obtain ⟨c, d, hcd⟩ := exists_eq_quaternionClass_of_not_anisotropic_albertForm hiso
  rw [hcd]
  exact BrauerGroup.index_quaternionClass_le_two c d

/-- **Albert's Biquaternion Isotropy Theorem (common-slot / single-quaternion form)**:
`[(a₁, b₁)] · [(a₂, b₂)]` equals a single quaternion Brauer class `[(c, d)]` if and only if
`albertForm a₁ b₁ a₂ b₂` is isotropic. -/
theorem BrauerGroup.exists_eq_quaternionClass_iff_not_anisotropic_albertForm (a₁ b₁ a₂ b₂ : Kˣ) :
    (∃ c d : Kˣ, BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂ =
        BrauerGroup.quaternionClass c d) ↔
      ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
  refine ⟨fun ⟨c, d, hcd⟩ ↦ not_anisotropic_albertForm_of_index_le_two ?_,
    exists_eq_quaternionClass_of_not_anisotropic_albertForm⟩
  rw [hcd]
  exact BrauerGroup.index_quaternionClass_le_two c d

/-- For a biquaternion Brauer class, `index ≠ 4` is equivalent to `index ≤ 2` (since the Schur
index divides `deg = 4`). -/
theorem BrauerGroup.index_quaternionClass_mul_ne_four_iff_index_le_two (a₁ b₁ a₂ b₂ : Kˣ) :
    PaperLib.BrauerGroup.index
        (BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂) ≠ 4 ↔
      PaperLib.BrauerGroup.index
        (BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂) ≤ 2 := by
  let A := ℍ[K, (a₁ : K), (b₁ : K)] ⊗[K] ℍ[K, (a₂ : K), (b₂ : K)]
  have hmk : BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂ =
      BrauerGroup.mk (CSA.of K A) := by
    rw [BrauerGroup.quaternionClass_def, BrauerGroup.quaternionClass_def,
      ← BrauerGroup.mk_tensorProduct]
  have hdvd : Algebra.index K (CSA.of K A) ∣ 4 := by
    have hdeg : Algebra.deg K (CSA.of K A) = 4 := by
      change Algebra.deg K A = 4
      rw [Algebra.deg_tensorProduct, deg_quaternionAlgebra a₁ b₁, deg_quaternionAlgebra a₂ b₂]
    exact hdeg ▸ Algebra.index_dvd_deg K (CSA.of K A)
  rw [hmk, PaperLib.BrauerGroup.index_mk]
  have hpos : 0 < Algebra.index K (CSA.of K A) := Algebra.index_pos K (CSA.of K A)
  have hle : Algebra.index K (CSA.of K A) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  constructor
  · intro hne
    rcases (by omega : Algebra.index K (CSA.of K A) = 1 ∨
        Algebra.index K (CSA.of K A) = 2 ∨ Algebra.index K (CSA.of K A) = 3) with h | h | h
    · omega
    · omega
    · exfalso; rw [h] at hdvd; norm_num at hdvd
  · intro hle2; omega

/-- **Albert's Biquaternion Isotropy Theorem (division-algebra form)**: the biquaternion tensor
product `ℍ[K, a₁, b₁] ⊗[K] ℍ[K, a₂, b₂]` fails to be a division algebra if and only if
`albertForm a₁ b₁ a₂ b₂` is isotropic. -/
theorem QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_albertForm
    (a₁ b₁ a₂ b₂ : Kˣ) :
    (¬ ∀ z : ℍ[K, (a₁ : K), (b₁ : K)] ⊗[K] ℍ[K, (a₂ : K), (b₂ : K)], z ≠ 0 → IsUnit z) ↔
      ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
  let A := ℍ[K, (a₁ : K), (b₁ : K)] ⊗[K] ℍ[K, (a₂ : K), (b₂ : K)]
  have hdeg : Algebra.deg K A = 4 := by
    rw [Algebra.deg_tensorProduct, deg_quaternionAlgebra a₁ b₁, deg_quaternionAlgebra a₂ b₂]
  have hmk : BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂ =
      BrauerGroup.mk (CSA.of K A) := by
    rw [BrauerGroup.quaternionClass_def, BrauerGroup.quaternionClass_def,
      ← BrauerGroup.mk_tensorProduct]
  rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg (K := K) (A := A), hdeg,
    ← PaperLib.BrauerGroup.index_mk (CSA.of K A), ← hmk, ← ne_eq,
    BrauerGroup.index_quaternionClass_mul_ne_four_iff_index_le_two,
    BrauerGroup.index_quaternionClass_mul_le_two_iff_not_anisotropic_albertForm]

/-- **Albert's Biquaternion Isotropy Theorem (zero-divisor form)**: `ℍ[K, a₁, b₁] ⊗[K] ℍ[K, a₂, b₂]`
contains nonzero zero divisors if and only if `albertForm a₁ b₁ a₂ b₂` is isotropic. -/
theorem QuaternionAlgebra.tensorProduct_exists_zeroDivisor_iff_not_anisotropic_albertForm
    (a₁ b₁ a₂ b₂ : Kˣ) :
    (∃ y z : ℍ[K, (a₁ : K), (b₁ : K)] ⊗[K] ℍ[K, (a₂ : K), (b₂ : K)],
        y ≠ 0 ∧ z ≠ 0 ∧ y * z = 0) ↔
      ¬ (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
  rw [exists_zeroDivisor_iff_not_forall_isUnit (K := K),
    QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_albertForm]

omit [Invertible (2 : K)] in
private theorem signedAlbertForm_eq_presentedForm (a₁ b₁ a₂ b₂ : Kˣ) :
    weightedSumSquares K ![-(a₁ : K), -(b₁ : K), (a₁ * b₁ : K), (a₂ : K), (b₂ : K),
        -(a₂ * b₂ : K)] =
      presentedForm (⟨6, ![-a₁, -b₁, a₁ * b₁, a₂, b₂, -(a₂ * b₂)]⟩ :
        RegularFormPresentation K) := by
  rw [presentedForm_eq_weightedSumSquares_coe]
  congr 1; funext i; fin_cases i <;> simp

/-- **Albert's Biquaternion Isotropy Theorem (signed form `⟨-a₁, -b₁, a₁ b₁, a₂, b₂, -a₂ b₂⟩`)**:
the biquaternion algebra fails to be a division algebra if and only if the opposite-sign
six-dimensional form `⟨-a₁, -b₁, a₁ b₁, a₂, b₂, -a₂ b₂⟩` is isotropic. -/
theorem QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_signedAlbert
    (a₁ b₁ a₂ b₂ : Kˣ) :
    (¬ ∀ z : ℍ[K, (a₁ : K), (b₁ : K)] ⊗[K] ℍ[K, (a₂ : K), (b₂ : K)], z ≠ 0 → IsUnit z) ↔
      ¬ (weightedSumSquares K ![-(a₁ : K), -(b₁ : K), (a₁ * b₁ : K), (a₂ : K), (b₂ : K),
        -(a₂ * b₂ : K)]).Anisotropic := by
  rw [QuaternionAlgebra.tensorProduct_not_division_iff_not_anisotropic_albertForm,
    signedAlbertForm_eq_presentedForm]
  have hneg_pres :
      formClass (presentedForm (⟨6, ![-a₁, -b₁, a₁ * b₁, a₂, b₂, -(a₂ * b₂)]⟩ :
          RegularFormPresentation K)) (nondegenerate_presentedForm _) =
        RegularFormClass.mkRankOne (-1) *
          formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂) := by
    have hp1 : formClass (presentedForm (⟨6, ![-a₁, -b₁, a₁ * b₁, a₂, b₂, -(a₂ * b₂)]⟩ :
        RegularFormPresentation K)) (nondegenerate_presentedForm _) =
        Quotient.mk (regularFormSetoid K) ⟨6, ![-a₁, -b₁, a₁ * b₁, a₂, b₂, -(a₂ * b₂)]⟩ :=
      formClass_presentedForm _
    have hp2 : formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂) =
        Quotient.mk (regularFormSetoid K) ⟨6, ![a₁, b₁, -(a₁ * b₁), -a₂, -b₂, a₂ * b₂]⟩ := by
      have heq : (albertForm a₁ b₁ a₂ b₂).Equivalent
          (presentedForm ⟨6, ![a₁, b₁, -(a₁ * b₁), -a₂, -b₂, a₂ * b₂]⟩) := by
        rw [albertForm_eq_presentedForm]
      exact formClass_mk _ _ _ heq
    rw [hp1, hp2, RegularFormClass.mkRankOne_def, RegularFormClass.mk_mul_mk,
      RegularFormPresentation.rankOne_tmul]
    exact congrArg (Quotient.mk (regularFormSetoid K))
      (RegularFormPresentation.ext rfl fun i ↦ by fin_cases i <;> simp)
  have heq_ani :
      (presentedForm (⟨6, ![-a₁, -b₁, a₁ * b₁, a₂, b₂, -(a₂ * b₂)]⟩ :
          RegularFormPresentation K)).Anisotropic ↔
        (albertForm a₁ b₁ a₂ b₂).Anisotropic := by
    rw [← QuadraticForm.anisotropic_formClass _ (nondegenerate_presentedForm _), hneg_pres,
      PaperLib.RegularFormClass.anisotropic_mkRankOne_mul_iff,
      QuadraticForm.anisotropic_formClass (albertForm a₁ b₁ a₂ b₂) _]
  exact not_congr heq_ani.symm

/-- **Rank-$6$ Albert Corollary**: every $6$-dimensional regular form class with trivial signed
discriminant and Clifford invariant of Schur index at most `2` is isotropic. -/
theorem RegularFormClass.not_anisotropic_of_rank_eq_six_signedDiscr_zero_index_le_two
    {q : RegularFormClass K} (hrank : q.rank = 6) (hsd : q.signedDiscr = 0)
    (hidx : PaperLib.BrauerGroup.index q.cliffordInvariant ≤ 2) :
    ¬ q.Anisotropic := by
  obtain ⟨⟨n, w⟩, rfl⟩ := Quotient.exists_rep q
  rw [RegularFormClass.rank_mk] at hrank
  subst hrank
  let δ : Kˣ := -(w 0 * w 1 * w 2)
  let a₁ : Kˣ := δ * w 0
  let b₁ : Kˣ := δ * w 1
  let a₂ : Kˣ := -(δ * w 3)
  let b₂ : Kˣ := -(δ * w 4)
  have hsd_prod : IsSquare (-(w 0 * w 1 * w 2 * w 3 * w 4 * w 5)) := by
    have hsd' := hsd
    rw [RegularFormClass.signedDiscr_mk,
      odd_nsmul_squareClass (⟨7, by decide⟩ : Odd (Nat.choose 6 2)), Fin.prod_univ_six] at hsd'
    have hsc : squareClass (w 0 * w 1 * w 2 * w 3 * w 4 * w 5) = squareClass (-1 : Kˣ) := by
      calc squareClass (w 0 * w 1 * w 2 * w 3 * w 4 * w 5)
          = (squareClass (-1 : Kˣ) + squareClass (-1 : Kˣ)) +
              squareClass (w 0 * w 1 * w 2 * w 3 * w 4 * w 5) := by
            rw [add_self_squareClass]; abel
        _ = squareClass (-1 : Kˣ) + (squareClass (-1 : Kˣ) +
              squareClass (w 0 * w 1 * w 2 * w 3 * w 4 * w 5)) := by abel
        _ = squareClass (-1 : Kˣ) := by rw [hsd']; abel
    rw [squareClass_eq_iff_isSquare_mul] at hsc
    rwa [mul_neg_one] at hsc
  obtain ⟨r, hr⟩ := hsd_prod
  have hq_eq : RegularFormClass.mkRankOne δ * Quotient.mk (regularFormSetoid K) ⟨6, w⟩ =
      formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂) := by
    have hmul : RegularFormClass.mkRankOne δ * Quotient.mk (regularFormSetoid K) ⟨6, w⟩ =
        RegularFormClass.mkRankOne (δ * w 0) + RegularFormClass.mkRankOne (δ * w 1) +
          RegularFormClass.mkRankOne (δ * w 2) + RegularFormClass.mkRankOne (δ * w 3) +
          RegularFormClass.mkRankOne (δ * w 4) + RegularFormClass.mkRankOne (δ * w 5) := by
      rw [RegularFormClass.mkRankOne_def, RegularFormClass.mk_mul_mk,
        RegularFormPresentation.rankOne_tmul, mk_eq_sum_mkRankOne 6, Fin.sum_univ_six]
    have h2 : RegularFormClass.mkRankOne (δ * w 2) =
        RegularFormClass.mkRankOne (-(a₁ * b₁)) := by
      apply mkRankOne_congr_squareClass
      rw [squareClass_eq_iff_isSquare_mul]
      refine ⟨(w 0 * w 1 * w 2) * w 2 * (w 0 * w 1), ?_⟩
      simp only [a₁, b₁, δ, mul_neg, neg_mul, neg_neg]
      ac_rfl
    have h5 : RegularFormClass.mkRankOne (δ * w 5) =
        RegularFormClass.mkRankOne (a₂ * b₂) := by
      apply mkRankOne_congr_squareClass
      rw [squareClass_eq_iff_isSquare_mul]
      refine ⟨(w 0 * w 1 * w 2) * r, ?_⟩
      rw [show (δ * w 5) * (a₂ * b₂) =
        (w 0 * w 1 * w 2) ^ 2 * -(w 0 * w 1 * w 2 * w 3 * w 4 * w 5) by
        simp only [δ, a₂, b₂, mul_neg, neg_mul, neg_neg, pow_two]; ac_rfl, hr, pow_two]
      ac_rfl
    have halb : formClass (albertForm a₁ b₁ a₂ b₂) (nondegenerate_albertForm a₁ b₁ a₂ b₂) =
        RegularFormClass.mkRankOne a₁ + RegularFormClass.mkRankOne b₁ +
          RegularFormClass.mkRankOne (-(a₁ * b₁)) + RegularFormClass.mkRankOne (-a₂) +
          RegularFormClass.mkRankOne (-b₂) + RegularFormClass.mkRankOne (a₂ * b₂) := by
      have heq : (albertForm a₁ b₁ a₂ b₂).Equivalent
          (presentedForm ⟨6, ![a₁, b₁, -(a₁ * b₁), -a₂, -b₂, a₂ * b₂]⟩) := by
        rw [albertForm_eq_presentedForm]
      rw [formClass_mk _ _ _ heq, mk_eq_sum_mkRankOne 6, Fin.sum_univ_six]
      simp [add_assoc]
    rw [hmul, h2, h5, halb]
    simp [a₁, b₁, a₂, b₂, neg_neg, add_assoc]
  have hcl_eq : RegularFormClass.cliffordInvariant (Quotient.mk (regularFormSetoid K) ⟨6, w⟩) =
      BrauerGroup.quaternionClass a₁ b₁ * BrauerGroup.quaternionClass a₂ b₂ := by
    rw [← RegularFormClass.cliffordInvariant_mk_rankOne_mul_of_signedDiscr_eq_zero δ hsd,
      ← RegularFormClass.mkRankOne_def, hq_eq, RegularFormClass.cliffordInvariant_albertForm]
  rw [hcl_eq] at hidx
  have hiso :=
    (BrauerGroup.index_quaternionClass_mul_le_two_iff_not_anisotropic_albertForm a₁ b₁ a₂ b₂).mp
      hidx
  rw [← QuadraticForm.anisotropic_formClass (albertForm a₁ b₁ a₂ b₂)
      (nondegenerate_albertForm a₁ b₁ a₂ b₂), ← hq_eq,
    PaperLib.RegularFormClass.anisotropic_mkRankOne_mul_iff] at hiso
  exact hiso

namespace RegularFormClass

/-- Every $6$-dimensional regular form class with trivial signed discriminant and trivial Clifford
invariant is isotropic. -/
theorem not_anisotropic_of_rank_eq_six_signedDiscr_zero_cliffordInvariant_one
    {q : RegularFormClass K} (hrank : q.rank = 6) (hsd : q.signedDiscr = 0)
    (hcl : q.cliffordInvariant = 1) :
    ¬ q.Anisotropic :=
  RegularFormClass.not_anisotropic_of_rank_eq_six_signedDiscr_zero_index_le_two hrank hsd
    (by rw [hcl, PaperLib.BrauerGroup.index_one]; decide)

end RegularFormClass

end AlbertBiquaternion

/-! ### 3. Pfister's 10-Dimensional Isotropy Theorem -/

section PfisterTen

variable {K : Type u} [Field K] [Invertible (2 : K)]

private theorem not_anisotropic_right_of_rank_four_six {ψ φ : RegularFormClass K}
    (hψ : ψ.rank = 4) (hφ : φ.rank = 6) (hψsd : ψ.signedDiscr = 0)
    (hqsd : (ψ + φ).signedDiscr = 0) (hqcl : (ψ + φ).cliffordInvariant = 1) :
    ¬ φ.Anisotropic := by
  have hφsd : φ.signedDiscr = 0 := by
    rw [RegularFormClass.signedDiscr_add, hψ, hφ, even_nsmul_squareClass (by decide), hψsd]
      at hqsd
    calc φ.signedDiscr = 0 + 0 + φ.signedDiscr := by abel
      _ = 0 := hqsd
  obtain ⟨a, b, hψcl⟩ :=
    RegularFormClass.cliffordInvariant_eq_quaternionClass_of_rank_eq_four hψ hψsd
  have hcl_sum : (ψ + φ).cliffordInvariant = ψ.cliffordInvariant * φ.cliffordInvariant :=
    RegularFormClass.cliffordInvariant_add_of_signedDiscr_eq_zero (by rw [hψ]; decide) hψsd φ
  rw [hqcl, hψcl] at hcl_sum
  have hφcl : φ.cliffordInvariant = BrauerGroup.quaternionClass a b := by
    calc φ.cliffordInvariant
        = BrauerGroup.quaternionClass a b *
            (BrauerGroup.quaternionClass a b * φ.cliffordInvariant) := by
          rw [← mul_assoc, ← pow_two, BrauerGroup.quaternionClass_sq, one_mul]
      _ = BrauerGroup.quaternionClass a b * 1 := by rw [← hcl_sum]
      _ = BrauerGroup.quaternionClass a b := mul_one _
  exact RegularFormClass.not_anisotropic_of_rank_eq_six_signedDiscr_zero_index_le_two hφ hφsd
    (by rw [hφcl]; exact BrauerGroup.index_quaternionClass_le_two a b)

namespace RegularFormClass

/-- **Pfister's $10$-Dimensional Isotropy Theorem** (Pfister 1966, Satz 14; Lam, Ch. V,
Prop. 2.8): every $10$-dimensional regular quadratic form class over a field of characteristic
$\neq 2$ with trivial signed discriminant and trivial Clifford invariant is isotropic. -/
theorem not_anisotropic_of_rank_ten_signedDiscr_zero_cliffordInvariant_one
    (q : RegularFormClass K) (hrank : q.rank = 10)
    (hsd : q.signedDiscr = 0) (hcl : q.cliffordInvariant = 1) :
    ¬ q.Anisotropic := by
  intro hani
  obtain ⟨⟨n, w⟩, rfl⟩ := Quotient.exists_rep q
  rw [RegularFormClass.rank_mk] at hrank
  subst hrank
  let ψ : RegularFormClass K :=
    Quotient.mk (regularFormSetoid K) ⟨4, fun i : Fin 4 ↦ w (Fin.castAdd 6 i)⟩
  let φ : RegularFormClass K :=
    Quotient.mk (regularFormSetoid K) ⟨6, fun i : Fin 6 ↦ w (Fin.natAdd 4 i)⟩
  have hsplit : Quotient.mk (regularFormSetoid K) ⟨10, w⟩ = ψ + φ := by
    rw [RegularFormClass.mk_add_mk]
    exact congrArg (Quotient.mk (regularFormSetoid K))
      (RegularFormPresentation.append_castAdd_natAdd (m := 4) (n := 6) w).symm
  have hψ4 : ψ.rank = 4 := RegularFormClass.rank_mk _
  have hφ6 : φ.rank = 6 := RegularFormClass.rank_mk _
  have hψφ_sd : (ψ + φ).signedDiscr = 0 := hsplit ▸ hsd
  have hψφ_cl : (ψ + φ).cliffordInvariant = 1 := hsplit ▸ hcl
  have hφ_ani : φ.Anisotropic :=
    PaperLib.RegularFormClass.anisotropic_of_anisotropic_add_right (hsplit ▸ hani)
  let δ : Kˣ := Additive.toMul (Quotient.out ψ.signedDiscr)
  have hδ : ψ.signedDiscr = squareClass δ := (squareClass_toMul_out ψ.signedDiscr).symm
  by_cases hsq : IsSquare (δ : K)
  · have hψsd0 : ψ.signedDiscr = 0 := by
      rw [hδ, squareClass_eq_zero_iff]
      exact isSquare_units_iff_coe.mpr hsq
    exact not_anisotropic_right_of_rank_four_six hψ4 hφ6 hψsd0 hψφ_sd hψφ_cl hφ_ani
  · let P : K[X] := X ^ 2 - C (δ : K)
    have hPirr : Irreducible P :=
      PaperLib.FieldTheory.QuadraticForm.irreducible_X_sq_sub_C_of_not_isSquare hsq
    let _ : Fact (Irreducible P) := ⟨hPirr⟩
    let L := AdjoinRoot P
    let _ : Invertible (2 : L) := invertibleTwoOfBaseField K L
    let y : L := AdjoinRoot.root P
    have hLfin : Module.finrank K L = 2 := by
      have hp0 : P ≠ 0 := hPirr.ne_zero
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hp0), AdjoinRoot.powerBasis_dim hp0]
      simp [P]
    have hy2 : y ^ 2 = algebraMap K L (δ : K) := by
      have h0 := AdjoinRoot.eval₂_root P
      simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
      exact sub_eq_zero.mp h0
    have hy : y ∉ Set.range (algebraMap K L) := by
      rintro ⟨r, hr⟩
      apply hsq
      refine ⟨r, ?_⟩
      apply FaithfulSMul.algebraMap_injective K L
      rw [← hy2, ← hr, map_mul, pow_two]
    have hψL_sd : (ψ.baseChange L).signedDiscr = 0 := by
      rw [RegularFormClass.signedDiscr_baseChange, hδ, RingHom.squareClassMap_apply,
        squareClass_eq_zero_iff]
      exact isSquare_units_iff_coe.mpr ⟨y, by simpa [pow_two] using hy2.symm⟩
    have hqL_sd : (ψ.baseChange L + φ.baseChange L).signedDiscr = 0 := by
      rw [← RegularFormClass.baseChange_add, RegularFormClass.signedDiscr_baseChange,
        hψφ_sd, map_zero]
    have hqL_cl : (ψ.baseChange L + φ.baseChange L).cliffordInvariant = 1 := by
      rw [← RegularFormClass.baseChange_add, RegularFormClass.cliffordInvariant_baseChange,
        hψφ_cl, map_one]
    have hφL_iso : ¬ (φ.baseChange L).Anisotropic :=
      not_anisotropic_right_of_rank_four_six
        (by rw [RegularFormClass.rank_baseChange, hψ4])
        (by rw [RegularFormClass.rank_baseChange, hφ6])
        hψL_sd hqL_sd hqL_cl
    obtain ⟨u, φ₄, hφ_split⟩ :=
      (RegularFormClass.not_anisotropic_baseChange_quadratic_iff hLfin hy hy2 hφ_ani).mp hφL_iso
    simp only [← RegularFormClass.mkRankOne_def] at hφ_split
    have hφ4_rank : φ₄.rank = 4 := by
      have hr := congrArg RegularFormClass.rank hφ_split
      rw [hφ6, RegularFormClass.rank_add, rank_mkRankOne_mul_one_add_neg] at hr
      omega
    have hφ_sd : φ.signedDiscr = squareClass δ := by
      rw [RegularFormClass.signedDiscr_add, hψ4, hφ6, even_nsmul_squareClass (by decide), hδ]
        at hψφ_sd
      calc φ.signedDiscr = (squareClass δ + squareClass δ) + φ.signedDiscr := by
            rw [add_self_squareClass]; abel
        _ = squareClass δ + (0 + squareClass δ + φ.signedDiscr) := by abel
        _ = squareClass δ := by rw [hψφ_sd]; abel
    have hφ4_sd : φ₄.signedDiscr = 0 := by
      have hsd_eq := congrArg RegularFormClass.signedDiscr hφ_split
      have h2r : (2 * φ₄.rank) • squareClass (-1 : Kˣ) = 0 :=
        even_nsmul_squareClass ⟨φ₄.rank, by rw [two_mul]⟩ _
      rw [hφ_sd, RegularFormClass.signedDiscr_add, rank_mkRankOne_mul_one_add_neg, h2r,
        signedDiscr_mkRankOne_mul_one_add_neg] at hsd_eq
      calc φ₄.signedDiscr = (squareClass δ + squareClass δ) + φ₄.signedDiscr := by
            rw [add_self_squareClass]; abel
        _ = squareClass δ + (0 + squareClass δ + φ₄.signedDiscr) := by abel
        _ = squareClass δ + squareClass δ := by rw [← hsd_eq]
        _ = 0 := add_self_squareClass _
    let φ₆ : RegularFormClass K :=
      ψ + RegularFormClass.mkRankOne u * (1 + RegularFormClass.mkRankOne (-δ))
    have hq_reassoc : Quotient.mk (regularFormSetoid K) ⟨10, w⟩ = φ₄ + φ₆ := by
      rw [hsplit, hφ_split]; dsimp [φ₆]; ac_rfl
    have hφ6_rank : φ₆.rank = 6 := by
      rw [RegularFormClass.rank_add, hψ4, rank_mkRankOne_mul_one_add_neg]
    have hφ6_iso : ¬ φ₆.Anisotropic :=
      not_anisotropic_right_of_rank_four_six hφ4_rank hφ6_rank hφ4_sd
        (hq_reassoc ▸ hsd) (hq_reassoc ▸ hcl)
    exact hφ6_iso
      (PaperLib.RegularFormClass.anisotropic_of_anisotropic_add_right (hq_reassoc ▸ hani))

end RegularFormClass

end PfisterTen

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- For every `n : ℕ`, `n • (1 : RegularFormClass ℝ)` is represented by the standard
positive-definite diagonal form `⟨1, …, 1⟩` of rank `n` and is anisotropic over `ℝ`. -/
theorem RegularFormClass.anisotropic_nsmul_one_real (n : ℕ) :
    (n • (1 : RegularFormClass ℝ)).Anisotropic := by
  have hmk : Quotient.mk (regularFormSetoid ℝ) ⟨n, fun _ ↦ 1⟩ = n • (1 : RegularFormClass ℝ) := by
    rw [mk_eq_sum_mkRankOne]
    simp [RegularFormClass.mkRankOne_one]
  rw [← hmk, RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe,
    QuadraticMap.anisotropic_weightedSumSquares_iff]
  exact Or.inl fun _ ↦ one_pos

/-- `8 • (1 : RegularFormClass ℝ)` has rank `8`. -/
theorem RegularFormClass.rank_eight_one_real : (8 • (1 : RegularFormClass ℝ)).rank = 8 := by
  rw [RegularFormClass.rank_nsmul, RegularFormClass.rank_one, mul_one]

/-- `8 • (1 : RegularFormClass ℝ)` has trivial signed discriminant (showing rank `8` is sharp in
Pfister's $10$-dimensional theorem). -/
theorem RegularFormClass.signedDiscr_eight_one_real :
    (8 • (1 : RegularFormClass ℝ)).signedDiscr = 0 := by
  rw [RegularFormClass.signedDiscr_eq_sign_add_discr, RegularFormClass.rank_eight_one_real,
    RegularFormClass.discr_nsmul, RegularFormClass.discr_one, smul_zero,
    even_nsmul_squareClass (by decide)]
  abel

/-- `8 • (1 : RegularFormClass ℝ)` has trivial Clifford invariant (together with
`signedDiscr_eight_one_real` and `anisotropic_nsmul_one_real 8`, showing rank `8` is sharp). -/
theorem RegularFormClass.cliffordInvariant_eight_one_real :
    (8 • (1 : RegularFormClass ℝ)).cliffordInvariant = 1 := by
  have h8 : (8 : ℕ) • (1 : RegularFormClass ℝ) = 4 • 1 + 4 • 1 := by rw [← add_nsmul]
  have h4r : (4 • (1 : RegularFormClass ℝ)).rank = 4 := by
    rw [RegularFormClass.rank_nsmul, RegularFormClass.rank_one, mul_one]
  have h4sd : (4 • (1 : RegularFormClass ℝ)).signedDiscr = 0 := by
    rw [RegularFormClass.signedDiscr_eq_sign_add_discr, h4r,
      RegularFormClass.discr_nsmul, RegularFormClass.discr_one, smul_zero,
      even_nsmul_squareClass (by decide)]
    abel
  rw [h8, RegularFormClass.cliffordInvariant_add_of_signedDiscr_eq_zero (by rw [h4r]; decide) h4sd,
    ← pow_two, RegularFormClass.cliffordInvariant_sq]

/-- `10 • (1 : RegularFormClass ℝ)` has rank `10` (and is anisotropic by
`anisotropic_nsmul_one_real 10`). -/
theorem RegularFormClass.rank_ten_one_real : (10 • (1 : RegularFormClass ℝ)).rank = 10 := by
  rw [RegularFormClass.rank_nsmul, RegularFormClass.rank_one, mul_one]

/-- `10 • (1 : RegularFormClass ℝ)` has nontrivial signed discriminant (showing `signedDiscr = 0`
cannot be dropped in Pfister's $10$-dimensional theorem). -/
theorem RegularFormClass.signedDiscr_ten_one_real_ne_zero :
    (10 • (1 : RegularFormClass ℝ)).signedDiscr ≠ 0 := by
  rw [RegularFormClass.signedDiscr_eq_sign_add_discr, RegularFormClass.rank_ten_one_real,
    RegularFormClass.discr_nsmul, RegularFormClass.discr_one, smul_zero,
    odd_nsmul_squareClass (by decide), ne_eq]
  have hadd : squareClass (-1 : ℝˣ) + 0 = squareClass (-1 : ℝˣ) := by abel
  rw [hadd, squareClass_eq_zero_iff, isSquare_units_iff_coe]
  rintro ⟨r, hr⟩
  simp only [Units.val_neg, Units.val_one] at hr
  nlinarith [sq_nonneg r]

/-- Active non-vacuity witness for Pfister's $10$-dimensional theorem: `5 • hyperbolicClass ℝ` has
rank `10`, trivial signed discriminant, and trivial Clifford invariant, and is isotropic. -/
theorem RegularFormClass.not_anisotropic_five_hyperbolic_real :
    ¬ (5 • hyperbolicClass ℝ).Anisotropic :=
  RegularFormClass.not_anisotropic_of_rank_ten_signedDiscr_zero_cliffordInvariant_one
    (5 • hyperbolicClass ℝ)
    (by rw [RegularFormClass.rank_nsmul, rank_hyperbolicClass])
    (by
      rw [RegularFormClass.signedDiscr_eq_sign_add_discr, RegularFormClass.rank_nsmul,
        rank_hyperbolicClass, RegularFormClass.discr_nsmul,
        RegularFormClass.discr_hyperbolicClass, odd_nsmul_squareClass (by decide),
        odd_nsmul_squareClass (by decide), add_self_squareClass])
    (by
      rw [show (5 : ℕ) • hyperbolicClass ℝ = 5 • hyperbolicClass ℝ + 0 by rw [add_zero],
        RegularFormClass.cliffordInvariant_nsmul_hyperbolicClass_add,
        RegularFormClass.cliffordInvariant_zero])

end Witnesses

end PaperLib
