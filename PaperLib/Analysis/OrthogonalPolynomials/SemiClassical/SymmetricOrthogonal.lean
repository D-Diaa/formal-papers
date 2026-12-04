module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousMarkov
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousRoots
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousInterlacing
import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.TodaHankel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Symmetric Orthogonal Polynomials, Symmetrization, and Symmetric Markov Monotonicity

This module develops the theory of monic orthogonal polynomial systems $\{S_n\}_{n \ge 0}$ with
respect to an even nonnegative weight $w(-x) = w(x)$ on a symmetric set $s \subseteq \mathbb{R}$
under standard Lean axioms:

1. **Even/odd symmetrization (`Polynomial.symmSqSet`, `Polynomial.evenSymmWeight`,
   `Polynomial.oddSymmWeight`)**: parity symmetry $S_n(-X) = (-1)^n S_n(X)$, vanishing diagonal
   recurrence coefficients $\alpha_n = 0$, symmetric three-term recurrence, and identification of
   $S_{2m}(x) = P_m^{\mathrm{even}}(x^2)$ and $S_{2m+1}(x) = x\,P_m^{\mathrm{odd}}(x^2)$ as
   monic orthogonal polynomial systems on the squared support under $w(\sqrt{u})/\sqrt{u}$ and
   $\sqrt{u}\,w(\sqrt{u})$.
2. **Zero symmetry and symmetric Markov monotonicity
   (`Polynomial.continuous_markov_symm_pos_root_strictMono`,
   `Polynomial.continuous_markov_symm_pos_root_strictAnti`)**: reflection symmetry of the roots
   of $S_n$, vanishing of the central root when $n$ is odd, square-root identification of the
   positive roots, and strict monotonicity of positive roots with respect to ratios $\psi(x)$
   monotone on $s \cap (0, \infty)$.
3. **Non-vacuity witness**: concrete symmetric weights $w_1(x) = 1$ and $w_2(x) = x^2$ on
   $(-1, 1)$, verifying symmetric Markov monotonicity.

## Main declarations

* `Polynomial.symmSqSet`, `Polynomial.evenSymmWeight`, `Polynomial.oddSymmWeight`,
  `Polynomial.polyEvenPart`, `Polynomial.polyOddPart`.
* `Polynomial.IsMonicOrthogonalOn.comp_neg_X_of_even`,
  `Polynomial.IsMonicOrthogonalOn.eval_neg_of_even`,
  `Polynomial.IsMonicOrthogonalOn.monicRecAlpha_eq_zero_of_even`,
  `Polynomial.IsMonicOrthogonalOn.three_term_recurrence_of_even`,
  `Polynomial.IsMonicOrthogonalOn.eq_polyEvenPart_comp_X_sq`,
  `Polynomial.IsMonicOrthogonalOn.eq_X_mul_polyOddPart_comp_X_sq`,
  `Polynomial.IsMonicOrthogonalOn.isMonicOrthogonalOn_evenSymm`,
  `Polynomial.IsMonicOrthogonalOn.isMonicOrthogonalOn_oddSymm`.
* `Polynomial.IsMonicOrthogonalOn.eval_zero_odd_of_even`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_neg_add_eq_zero_of_even`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_middle_eq_zero_of_even`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_pos_iff_of_even`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_even_pos_eq_sqrt`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_odd_pos_eq_sqrt`,
  `Polynomial.continuous_markov_symm_pos_root_strictMono`,
  `Polynomial.continuous_markov_symm_pos_root_strictAnti`,
  `Polynomial.symmetric_orthogonal_witness_Ioo_neg_one_one`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### 1. Symmetrized Support, Weights, and Polynomial Even/Odd Parts -/

section SymmDefs

/-- The positive squared support image `{ x ^ 2 | x ∈ s ∩ (0, ∞) }` of a set `s : Set ℝ`. -/
def symmSqSet (s : Set ℝ) : Set ℝ :=
  (fun x : ℝ ↦ x ^ 2) '' (s ∩ Set.Ioi 0)

/-- Definitional expansion of `symmSqSet`. -/
theorem symmSqSet_def (s : Set ℝ) :
    symmSqSet s = (fun x : ℝ ↦ x ^ 2) '' (s ∩ Set.Ioi 0) := by
  rfl

/-- Membership characterization for `symmSqSet s`. -/
@[simp, grind =]
theorem mem_symmSqSet_iff {s : Set ℝ} {u : ℝ} :
    u ∈ symmSqSet s ↔ 0 < u ∧ Real.sqrt u ∈ s := by
  rw [symmSqSet_def]
  constructor
  · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
    refine ⟨sq_pos_of_pos hx0, ?_⟩
    simpa [Real.sqrt_sq hx0.le] using hxs
  · rintro ⟨hu, hsu⟩
    refine ⟨Real.sqrt u, ⟨hsu, Real.sqrt_pos.mpr hu⟩, Real.sq_sqrt hu.le⟩

/-- The squared image of `Set.univ` is `Set.Ioi 0`. -/
@[simp, grind =]
theorem symmSqSet_univ : symmSqSet Set.univ = Set.Ioi 0 := by
  ext u
  simp

/-- The squared image of a symmetric open interval `(-b, b)` (`0 ≤ b`) is `(0, b ^ 2)`. -/
theorem symmSqSet_Ioo {b : ℝ} (hb : 0 ≤ b) :
    symmSqSet (Set.Ioo (-b) b) = Set.Ioo 0 (b ^ 2) := by
  ext u
  rw [mem_symmSqSet_iff, Set.mem_Ioo, Set.mem_Ioo]
  constructor
  · rintro ⟨hu, _, hlt2⟩
    refine ⟨hu, ?_⟩
    have hsq : (Real.sqrt u) ^ 2 < b ^ 2 :=
      pow_lt_pow_left₀ hlt2 (Real.sqrt_nonneg u) (by norm_num)
    rwa [Real.sq_sqrt hu.le] at hsq
  · rintro ⟨hu, hub⟩
    refine ⟨hu, by linarith [Real.sqrt_pos.mpr hu, hb], ?_⟩
    have hsq : (Real.sqrt u) ^ 2 < b ^ 2 := by
      simpa [Real.sq_sqrt hu.le] using hub
    exact lt_of_pow_lt_pow_left₀ 2 hb hsq

/-- The even-part symmetrized weight `u ↦ w (√u) / √u`. -/
def evenSymmWeight (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  w (Real.sqrt u) / Real.sqrt u

/-- Definitional expansion of `evenSymmWeight`. -/
theorem evenSymmWeight_def (w : ℝ → ℝ) :
    evenSymmWeight w = fun u ↦ w (Real.sqrt u) / Real.sqrt u := by
  rfl

/-- Evaluation of `evenSymmWeight`. -/
@[simp, grind =]
theorem evenSymmWeight_apply (w : ℝ → ℝ) (u : ℝ) :
    evenSymmWeight w u = w (Real.sqrt u) / Real.sqrt u := by
  rfl

/-- The odd-part symmetrized weight `u ↦ u * evenSymmWeight w u`, equal to `√u * w (√u)` for all
`u : ℝ`. -/
def oddSymmWeight (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * evenSymmWeight w u

/-- Definitional expansion of `oddSymmWeight`. -/
theorem oddSymmWeight_def (w : ℝ → ℝ) :
    oddSymmWeight w = fun u ↦ u * evenSymmWeight w u := by
  rfl

/-- Evaluation of `oddSymmWeight`. -/
@[simp, grind =]
theorem oddSymmWeight_apply (w : ℝ → ℝ) (u : ℝ) :
    oddSymmWeight w u = u * evenSymmWeight w u := by
  rfl

/-- Pointwise identity `oddSymmWeight w u = Real.sqrt u * w (Real.sqrt u)` for all `u : ℝ`. -/
theorem oddSymmWeight_eq_sqrt_mul (w : ℝ → ℝ) (u : ℝ) :
    oddSymmWeight w u = Real.sqrt u * w (Real.sqrt u) := by
  rw [oddSymmWeight_apply, evenSymmWeight_apply]
  rcases le_or_gt u 0 with hle | hgt
  · have hs : Real.sqrt u = 0 := Real.sqrt_eq_zero'.mpr hle
    simp [hs]
  · have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
    calc
      u * (w (Real.sqrt u) / Real.sqrt u)
          = (Real.sqrt u) ^ 2 * (w (Real.sqrt u) / Real.sqrt u) := by rw [Real.sq_sqrt hgt.le]
      _ = Real.sqrt u * w (Real.sqrt u) := by field_simp [hs]

/-- The even-coefficient polynomial `∑_{k ≤ deg p / 2} coeff(p, 2k) X^k`. -/
def polyEvenPart (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k)) * X ^ k

/-- Definitional expansion of `polyEvenPart`. -/
theorem polyEvenPart_def (p : ℝ[X]) :
    polyEvenPart p =
      ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k)) * X ^ k := by
  rfl

/-- The odd-coefficient polynomial `∑_{k ≤ deg p / 2} coeff(p, 2k + 1) X^k`. -/
def polyOddPart (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k + 1)) * X ^ k

/-- Definitional expansion of `polyOddPart`. -/
theorem polyOddPart_def (p : ℝ[X]) :
    polyOddPart p =
      ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k + 1)) * X ^ k := by
  rfl

/-- Coefficients of `polyEvenPart p`. -/
@[simp, grind =]
theorem coeff_polyEvenPart (p : ℝ[X]) (k : ℕ) :
    (polyEvenPart p).coeff k = p.coeff (2 * k) := by
  rw [polyEvenPart_def, finsetSum_coeff]
  by_cases hk : k < p.natDegree / 2 + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hlt : p.natDegree < 2 * k := by omega
    rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hlt]
    intro j hj
    have hjk : j ≠ k := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]

/-- Coefficients of `polyOddPart p`. -/
@[simp, grind =]
theorem coeff_polyOddPart (p : ℝ[X]) (k : ℕ) :
    (polyOddPart p).coeff k = p.coeff (2 * k + 1) := by
  rw [polyOddPart_def, finsetSum_coeff]
  by_cases hk : k < p.natDegree / 2 + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hlt : p.natDegree < 2 * k + 1 := by omega
    rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hlt]
    intro j hj
    have hjk : j ≠ k := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]

end SymmDefs

/-! ### 2. Symmetrization Reduction for Even Weights -/

section EvenWeightReduction

private lemma evenSymmWeight_nonneg {s : Set ℝ} {w : ℝ → ℝ} (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) :
    ∀ u ∈ symmSqSet s, 0 ≤ evenSymmWeight w u := by
  intro u hu
  rw [mem_symmSqSet_iff] at hu
  rw [evenSymmWeight_apply]
  exact div_nonneg (hw_nonneg (Real.sqrt u) hu.2) (Real.sqrt_pos.mpr hu.1).le

private lemma oddSymmWeight_nonneg {s : Set ℝ} {w : ℝ → ℝ} (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) :
    ∀ u ∈ symmSqSet s, 0 ≤ oddSymmWeight w u := by
  intro u hu
  rw [mem_symmSqSet_iff] at hu
  rw [oddSymmWeight_eq_sqrt_mul]
  exact mul_nonneg (Real.sqrt_pos.mpr hu.1).le (hw_nonneg (Real.sqrt u) hu.2)

private lemma integral_even_eq_two_mul_Ioi {s : Set ℝ} (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) {g : ℝ → ℝ} (hg_int : MeasureTheory.IntegrableOn g s)
    (hg_even : ∀ x ∈ s, g (-x) = g x) :
    ∫ x in s, g x = 2 * ∫ x in s ∩ Set.Ioi 0, g x := by
  let sPos : Set ℝ := s ∩ Set.Ioi 0
  let sNeg : Set ℝ := s ∩ Set.Iio 0
  have hsPos : MeasurableSet sPos := hs.inter measurableSet_Ioi
  have hsNeg : MeasurableSet sNeg := hs.inter measurableSet_Iio
  have hsZero : MeasurableSet (s ∩ ({0} : Set ℝ)) := hs.inter (measurableSet_singleton 0)
  have hsplit : s = (sPos ∪ sNeg) ∪ (s ∩ ({0} : Set ℝ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_singleton_iff, sPos, sNeg]
    rcases lt_trichotomy x 0 with h | rfl | h <;> tauto
  have hdisj0 : Disjoint (sPos ∪ sNeg) (s ∩ ({0} : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hx0
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_singleton_iff, sPos, sNeg] at hx hx0
    rcases hx with ⟨_, hgt⟩ | ⟨_, hlt⟩ <;> linarith [hx0.2]
  have hdisj_pn : Disjoint sPos sNeg := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [Set.mem_Ioi.mp hx1.2, Set.mem_Iio.mp hx2.2]
  have hint_pos : MeasureTheory.IntegrableOn g sPos := hg_int.mono_set Set.inter_subset_left
  have hint_neg : MeasureTheory.IntegrableOn g sNeg := hg_int.mono_set Set.inter_subset_left
  have hint_pn : MeasureTheory.IntegrableOn g (sPos ∪ sNeg) := hint_pos.union hint_neg
  have hint_zero : MeasureTheory.IntegrableOn g (s ∩ ({0} : Set ℝ)) :=
    hg_int.mono_set Set.inter_subset_left
  have hnull : volume (s ∩ ({0} : Set ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton (0 : ℝ))
  have hint_zero_val : ∫ x in s ∩ ({0} : Set ℝ), g x = 0 := by
    rw [Measure.restrict_eq_zero.mpr hnull]
    simp
  have hneg_eq : ∫ x in sNeg, g x = ∫ x in sPos, g x := by
    have hpre : sNeg = (fun x : ℝ ↦ -x) ⁻¹' sPos := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_preimage, neg_pos, sNeg,
        sPos]
      exact and_congr (hs_symm x) Iff.rfl
    have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have hcongr : ∫ x in sNeg, g x = ∫ x in sNeg, g (-x) := by
      refine MeasureTheory.setIntegral_congr_fun hsNeg fun x hx ↦ ?_
      exact (hg_even x hx.1).symm
    rw [hcongr, hpre, hmp.setIntegral_preimage_emb hemb g sPos]
  calc
    ∫ x in s, g x
        = (∫ x in sPos ∪ sNeg, g x) + (∫ x in s ∩ ({0} : Set ℝ), g x) := by
          conv_lhs => rw [hsplit]
          exact MeasureTheory.setIntegral_union hdisj0 hsZero hint_pn hint_zero
    _ = (∫ x in sPos, g x) + (∫ x in sNeg, g x) := by
          rw [hint_zero_val, add_zero]
          exact MeasureTheory.setIntegral_union hdisj_pn hsNeg hint_pos hint_neg
    _ = 2 * ∫ x in sPos, g x := by
          rw [hneg_eq, two_mul]

private lemma integrableOn_and_integral_symmSqSet {s : Set ℝ} (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) {w : ℝ → ℝ} (hw_even : ∀ x ∈ s, w (-x) = w x)
    (f : ℝ → ℝ) (hf_int : MeasureTheory.IntegrableOn (fun x ↦ f (x ^ 2) * w x) s) :
    MeasureTheory.IntegrableOn (fun u ↦ f u * evenSymmWeight w u) (symmSqSet s) ∧
      ∫ u in symmSqSet s, f u * evenSymmWeight w u = ∫ x in s, f (x ^ 2) * w x := by
  let sPos : Set ℝ := s ∩ Set.Ioi 0
  have hsPos : MeasurableSet sPos := hs.inter measurableSet_Ioi
  have hderiv : ∀ x ∈ sPos, HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * x) sPos x := fun x _ ↦
    ((hasDerivAt_pow 2 x).hasDerivWithinAt).congr_deriv (by ring)
  have hinj : Set.InjOn (fun y : ℝ ↦ y ^ 2) sPos := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := Set.mem_Ioi.mp hx.2
    have hy0 : 0 < y := Set.mem_Ioi.mp hy.2
    nlinarith
  have hfun_pos : ∀ x ∈ sPos,
      |(2 * x)| • (f (x ^ 2) * evenSymmWeight w (x ^ 2)) = 2 * (f (x ^ 2) * w x) := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx.2
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hx_pos), evenSymmWeight_apply,
      Real.sqrt_sq hx_pos.le]
    field_simp [hx_pos.ne']
  have hint_pos : MeasureTheory.IntegrableOn
      (fun x ↦ |(2 * x)| • (f (x ^ 2) * evenSymmWeight w (x ^ 2))) sPos :=
    MeasureTheory.IntegrableOn.congr_fun
      ((hf_int.mono_set Set.inter_subset_left).const_mul 2)
      (fun x hx ↦ (hfun_pos x hx).symm) hsPos
  have hint_sq : MeasureTheory.IntegrableOn (fun u ↦ f u * evenSymmWeight w u) (symmSqSet s) :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hsPos hderiv hinj
      (fun u ↦ f u * evenSymmWeight w u)).mpr hint_pos
  have heven : ∀ x ∈ s, f ((-x) ^ 2) * w (-x) = f (x ^ 2) * w x := fun x hx ↦ by
    rw [neg_sq, hw_even x hx]
  have hint_eq : ∫ u in symmSqSet s, f u * evenSymmWeight w u = ∫ x in s, f (x ^ 2) * w x := by
    rw [symmSqSet_def, MeasureTheory.integral_image_eq_integral_abs_deriv_smul hsPos hderiv hinj,
      MeasureTheory.setIntegral_congr_fun hsPos hfun_pos, MeasureTheory.integral_const_mul,
      ← integral_even_eq_two_mul_Ioi hs hs_symm hf_int heven]
  exact ⟨hint_sq, hint_eq⟩

private lemma coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  have hcomp : p.comp (-X) =
      ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j * (-1 : ℝ) ^ j) * X ^ j := by
    conv_lhs => rw [p.as_sum_range]
    simp only [sum_comp, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  rw [hcomp, finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp only [coeff_C_mul_X_pow, ↓reduceIte]; ring
    · intro j _ hjk
      rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hlt : p.natDegree < k := by omega
    rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    intro j hj
    have hjk : j ≠ k := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right hjk.symm]

private lemma comp_neg_X_monic_deg {p : ℝ[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n) :
    (C ((-1 : ℝ) ^ n) * p.comp (-X)).Monic ∧
      (C ((-1 : ℝ) ^ n) * p.comp (-X)).natDegree = n := by
  let q : ℝ[X] := C ((-1 : ℝ) ^ n) * p.comp (-X)
  have hq_coeff : ∀ k, q.coeff k = (-1 : ℝ) ^ (n + k) * p.coeff k := fun k ↦ by
    dsimp only [q]
    rw [coeff_C_mul, coeff_comp_neg_X, pow_add]
    ring
  have hqn : q.coeff n = 1 := by
    rw [hq_coeff n, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    simpa [hd] using hp.coeff_natDegree
  have hq_le : q.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hq_coeff k, coeff_eq_zero_of_natDegree_lt (hd ▸ hk), mul_zero]
  have hq_eq : q.natDegree = n := by
    refine le_antisymm hq_le ?_
    by_contra hlt; push Not at hlt
    have h0 := coeff_eq_zero_of_natDegree_lt hlt
    rw [hqn] at h0
    exact one_ne_zero h0
  exact ⟨by rw [Monic, leadingCoeff, hq_eq, hqn], hq_eq⟩

private lemma polyEvenPart_comp_sq_of_coeff_odd_zero {p : ℝ[X]}
    (hodd : ∀ j : ℕ, p.coeff (2 * j + 1) = 0) :
    (polyEvenPart p).comp (X ^ 2) = p := by
  ext k
  rw [polyEvenPart_def, sum_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2 : j + j = 2 * j := by ring
    rw [h2]
    by_cases hj : j < p.natDegree / 2 + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        split_ifs with h
        · exact absurd (by omega) hij
        · rfl
      · intro hnot
        exact absurd (Finset.mem_range.mpr hj) hnot
    · have hlt : p.natDegree < 2 * j := by omega
      rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hlt]
      intro i hi
      have hi_lt : i < p.natDegree / 2 + 1 := Finset.mem_range.mp hi
      split_ifs with h
      · exact absurd (by omega) hj
      · rfl
  · rw [hodd j, Finset.sum_eq_zero]
    intro i _
    split_ifs with h
    · omega
    · rfl

private lemma X_mul_polyOddPart_comp_sq_of_coeff_even_zero {p : ℝ[X]}
    (heven : ∀ j : ℕ, p.coeff (2 * j) = 0) :
    X * (polyOddPart p).comp (X ^ 2) = p := by
  ext k
  rw [polyOddPart_def, sum_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, Finset.mul_sum]
  simp only [finsetSum_coeff]
  have hterm : ∀ i : ℕ, (X * (C (p.coeff (2 * i + 1)) * X ^ (2 * i))).coeff k =
      if k = 2 * i + 1 then p.coeff (2 * i + 1) else 0 := fun i ↦ by
    rw [mul_left_comm, ← pow_succ', coeff_C_mul_X_pow]
  simp_rw [hterm]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2 : j + j = 2 * j := by ring
    rw [h2, heven j, Finset.sum_eq_zero]
    intro i _
    split_ifs with h
    · omega
    · rfl
  · by_cases hj : j < p.natDegree / 2 + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        split_ifs with h
        · exact absurd (by omega) hij
        · rfl
      · intro hnot
        exact absurd (Finset.mem_range.mpr hj) hnot
    · have hlt : p.natDegree < 2 * j + 1 := by omega
      rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hlt]
      intro i hi
      have hi_lt : i < p.natDegree / 2 + 1 := Finset.mem_range.mp hi
      split_ifs with h
      · exact absurd (by omega) hj
      · rfl

private lemma polyEvenPart_monic_natDegree {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w S h) (m : ℕ) :
    (polyEvenPart (S (2 * m))).Monic ∧ (polyEvenPart (S (2 * m))).natDegree = m := by
  let P := polyEvenPart (S (2 * m))
  have hPm : P.coeff m = 1 := by
    rw [coeff_polyEvenPart]
    simpa [hO.natDegree (2 * m)] using (hO.monic (2 * m)).coeff_natDegree
  have hle : P.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyEvenPart]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (2 * m)]; omega)
  have heq : P.natDegree = m := by
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have h0 := coeff_eq_zero_of_natDegree_lt hlt
    rw [hPm] at h0
    exact one_ne_zero h0
  exact ⟨by rw [Monic, leadingCoeff, heq, hPm], heq⟩

private lemma polyOddPart_monic_natDegree {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w S h) (m : ℕ) :
    (polyOddPart (S (2 * m + 1))).Monic ∧ (polyOddPart (S (2 * m + 1))).natDegree = m := by
  let P := polyOddPart (S (2 * m + 1))
  have hPm : P.coeff m = 1 := by
    rw [coeff_polyOddPart]
    simpa [hO.natDegree (2 * m + 1)] using (hO.monic (2 * m + 1)).coeff_natDegree
  have hle : P.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOddPart]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (2 * m + 1)]; omega)
  have heq : P.natDegree = m := by
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have h0 := coeff_eq_zero_of_natDegree_lt hlt
    rw [hPm] at h0
    exact one_ne_zero h0
  exact ⟨by rw [Monic, leadingCoeff, heq, hPm], heq⟩

namespace IsMonicOrthogonalOn

section Symmetry

variable {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w S h) (hs : MeasurableSet s) (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s)
  (hw_even : ∀ x ∈ s, w (-x) = w x)

include hO hs hs_symm hw_even

/-- Parity identity for monic orthogonal polynomials of an even weight on a symmetric set:
`C ((-1 : ℝ) ^ n) * (S n).comp (-X) = S n`. -/
theorem comp_neg_X_of_even (n : ℕ) :
    C ((-1 : ℝ) ^ n) * (S n).comp (-X) = S n := by
  let Q : ℕ → ℝ[X] := fun m ↦ C ((-1 : ℝ) ^ m) * (S m).comp (-X)
  have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' s = s := by
    ext x; exact (hs_symm x).symm
  have hrefl_int : ∀ {f : ℝ → ℝ},
      MeasureTheory.IntegrableOn f s → MeasureTheory.IntegrableOn (fun x ↦ f (-x)) s := by
    intro f hf
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hf
  have hrefl_eq : ∀ f : ℝ → ℝ, ∫ x in s, f (-x) = ∫ x in s, f x := fun f ↦ by
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb f s
  have hO' : IsMonicOrthogonalOn s w Q h :=
    { monic := fun m ↦ (comp_neg_X_monic_deg (hO.monic m) (hO.natDegree m)).1
      natDegree := fun m ↦ (comp_neg_X_monic_deg (hO.monic m) (hO.natDegree m)).2
      integrable := fun m k ↦ by
        refine MeasureTheory.IntegrableOn.congr_fun
          ((hrefl_int (hO.integrable m k)).const_mul ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k))
          (fun x hx ↦ ?_) hs
        simp only [Q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, hw_even x hx]
        ring
      integrable_mul_x := fun m k ↦ by
        refine MeasureTheory.IntegrableOn.congr_fun
          ((hrefl_int (hO.integrable_mul_x m k)).const_mul (-((-1 : ℝ) ^ m * (-1 : ℝ) ^ k)))
          (fun x hx ↦ ?_) hs
        simp only [Q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, hw_even x hx]
        ring
      normSq_pos := hO.normSq_pos
      ortho := fun m k ↦ by
        have hcongr : ∫ x in s, (Q m).eval x * (Q k).eval x * w x =
            ∫ x in s, ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
              ((S m).eval (-x) * (S k).eval (-x) * w (-x)) := by
          refine MeasureTheory.setIntegral_congr_fun hs fun x hx ↦ ?_
          simp only [Q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, hw_even x hx]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul,
          hrefl_eq (fun y ↦ (S m).eval y * (S k).eval y * w y), hO.ortho m k]
        split_ifs with heq
        · subst heq; simp [← mul_pow]
        · simp }
  exact (congrFun (hO.eq_of_isMonicOrthogonalOn hO').1 n).symm

/-- Pointwise parity identity `(S n).eval (-x) = (-1 : ℝ) ^ n * (S n).eval x`. -/
theorem eval_neg_of_even (n : ℕ) (x : ℝ) :
    (S n).eval (-x) = (-1 : ℝ) ^ n * (S n).eval x := by
  have h := congrArg (eval (-x)) (hO.comp_neg_X_of_even hs hs_symm hw_even n)
  simpa [eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_neg] using h.symm

private lemma coeff_even_odd_zero (n k : ℕ) (hne : n % 2 ≠ k % 2) :
    (S n).coeff k = 0 := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff k) (hO.comp_neg_X_of_even hs hs_symm hw_even n)
  rw [coeff_C_mul, coeff_comp_neg_X, ← mul_assoc, ← pow_add] at h
  have hodd : Odd (n + k) := by rw [Nat.odd_iff]; omega
  rw [hodd.neg_one_pow] at h
  linarith

/-- For an even weight on a symmetric set, every diagonal recurrence coefficient vanishes:
`monicRecAlpha s w S h n = 0`. -/
theorem monicRecAlpha_eq_zero_of_even (n : ℕ) :
    monicRecAlpha s w S h n = 0 := by
  rw [monicRecAlpha_def]
  let g : ℝ → ℝ := fun x ↦ x * ((S n).eval x) ^ 2 * w x
  have hodd : Function.Odd (s.indicator g) := fun x ↦ by
    by_cases hx : x ∈ s
    · have hnx : -x ∈ s := (hs_symm x).mp hx
      simp only [Set.indicator_of_mem hnx, Set.indicator_of_mem hx, g]
      rw [hO.eval_neg_of_even hs hs_symm hw_even n x, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
        neg_one_sq, one_pow, one_mul, hw_even x hx]
      ring
    · have hnx : -x ∉ s := fun h ↦ hx ((hs_symm x).mpr h)
      simp [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]
  have hint : ∫ x in s, g x = 0 := by
    rw [← MeasureTheory.integral_indicator hs]
    exact MeasureTheory.integral_eq_zero_of_odd hodd
  rw [hint, zero_div]

/-- Symmetric three-term recurrence relation:
`X * S n = S (n + 1) + C (monicRecBeta h n) * S (n - 1)`. -/
theorem three_term_recurrence_of_even (n : ℕ) :
    X * S n = S (n + 1) + C (monicRecBeta h n) * S (n - 1) := by
  have hrec := hO.three_term_recurrence n
  rwa [hO.monicRecAlpha_eq_zero_of_even hs hs_symm hw_even n, map_zero, zero_mul, add_zero]
    at hrec

/-- Even-degree symmetrization identity `S (2 * m) = (polyEvenPart (S (2 * m))).comp (X ^ 2)`. -/
theorem eq_polyEvenPart_comp_X_sq (m : ℕ) :
    S (2 * m) = (polyEvenPart (S (2 * m))).comp (X ^ 2) :=
  (polyEvenPart_comp_sq_of_coeff_odd_zero fun j ↦
    hO.coeff_even_odd_zero hs hs_symm hw_even (2 * m) (2 * j + 1) (by omega)).symm

/-- Odd-degree symmetrization identity
`S (2 * m + 1) = X * (polyOddPart (S (2 * m + 1))).comp (X ^ 2)`. -/
theorem eq_X_mul_polyOddPart_comp_X_sq (m : ℕ) :
    S (2 * m + 1) = X * (polyOddPart (S (2 * m + 1))).comp (X ^ 2) :=
  (X_mul_polyOddPart_comp_sq_of_coeff_even_zero fun j ↦
    hO.coeff_even_odd_zero hs hs_symm hw_even (2 * m + 1) (2 * j) (by omega)).symm

private lemma evenSymm_integrable_and_integral (m k : ℕ) :
    MeasureTheory.IntegrableOn (fun u ↦
        (polyEvenPart (S (2 * m))).eval u * (polyEvenPart (S (2 * k))).eval u *
          evenSymmWeight w u) (symmSqSet s) ∧
      ∫ u in symmSqSet s, (polyEvenPart (S (2 * m))).eval u *
          (polyEvenPart (S (2 * k))).eval u * evenSymmWeight w u =
        ∫ x in s, (S (2 * m)).eval x * (S (2 * k)).eval x * w x := by
  let f : ℝ → ℝ := fun u ↦ (polyEvenPart (S (2 * m))).eval u * (polyEvenPart (S (2 * k))).eval u
  have hfun_x : (fun x ↦ f (x ^ 2) * w x) =
      fun x ↦ (S (2 * m)).eval x * (S (2 * k)).eval x * w x := by
    ext x
    have hm := congrArg (eval x) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even m)
    have hk := congrArg (eval x) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even k)
    simp only [eval_comp, eval_pow, eval_X] at hm hk
    dsimp only [f]
    rw [← hm, ← hk]
  have hpull : MeasureTheory.IntegrableOn (fun x ↦ f (x ^ 2) * w x) s := by
    rw [hfun_x]; exact hO.integrable (2 * m) (2 * k)
  obtain ⟨hint, heq⟩ := integrableOn_and_integral_symmSqSet hs hs_symm hw_even f hpull
  refine ⟨?_, ?_⟩
  · simpa only [f, mul_assoc] using hint
  · simpa only [f, hfun_x] using heq

private lemma oddSymm_integrable_and_integral (m k : ℕ) :
    MeasureTheory.IntegrableOn (fun u ↦
        (polyOddPart (S (2 * m + 1))).eval u * (polyOddPart (S (2 * k + 1))).eval u *
          oddSymmWeight w u) (symmSqSet s) ∧
      ∫ u in symmSqSet s, (polyOddPart (S (2 * m + 1))).eval u *
          (polyOddPart (S (2 * k + 1))).eval u * oddSymmWeight w u =
        ∫ x in s, (S (2 * m + 1)).eval x * (S (2 * k + 1)).eval x * w x := by
  let f : ℝ → ℝ := fun u ↦
    u * (polyOddPart (S (2 * m + 1))).eval u * (polyOddPart (S (2 * k + 1))).eval u
  have hfun_x : (fun x ↦ f (x ^ 2) * w x) =
      fun x ↦ (S (2 * m + 1)).eval x * (S (2 * k + 1)).eval x * w x := by
    ext x
    have hm := congrArg (eval x) (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even m)
    have hk := congrArg (eval x) (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even k)
    simp only [eval_mul, eval_X, eval_comp, eval_pow] at hm hk
    dsimp only [f]
    rw [show x ^ 2 * (polyOddPart (S (2 * m + 1))).eval (x ^ 2) *
          (polyOddPart (S (2 * k + 1))).eval (x ^ 2) * w x =
        (x * (polyOddPart (S (2 * m + 1))).eval (x ^ 2)) *
          (x * (polyOddPart (S (2 * k + 1))).eval (x ^ 2)) * w x by ring, ← hm, ← hk]
  have hpull : MeasureTheory.IntegrableOn (fun x ↦ f (x ^ 2) * w x) s := by
    rw [hfun_x]; exact hO.integrable (2 * m + 1) (2 * k + 1)
  obtain ⟨hint, heq⟩ := integrableOn_and_integral_symmSqSet hs hs_symm hw_even f hpull
  have hfun_u : (fun u ↦ (polyOddPart (S (2 * m + 1))).eval u *
        (polyOddPart (S (2 * k + 1))).eval u * oddSymmWeight w u) =
      fun u ↦ f u * evenSymmWeight w u := by
    ext u; dsimp only [f]; rw [oddSymmWeight_apply]; ring
  rw [← hfun_u] at hint heq
  rw [hfun_x] at heq
  exact ⟨hint, heq⟩

/-- **Even-part orthogonal polynomial reduction**: `(polyEvenPart (S (2 * m)))` with squared norms
`h (2 * m)` is a monic orthogonal polynomial system on `symmSqSet s` with respect to
`evenSymmWeight w`. -/
theorem isMonicOrthogonalOn_evenSymm :
    IsMonicOrthogonalOn (symmSqSet s) (evenSymmWeight w)
      (fun m ↦ polyEvenPart (S (2 * m))) (fun m ↦ h (2 * m)) :=
  { monic := fun m ↦ (polyEvenPart_monic_natDegree hO m).1
    natDegree := fun m ↦ (polyEvenPart_monic_natDegree hO m).2
    integrable := fun m k ↦ (hO.evenSymm_integrable_and_integral hs hs_symm hw_even m k).1
    integrable_mul_x := fun m k ↦ by
      let f : ℝ → ℝ := fun u ↦
        u * (polyEvenPart (S (2 * m))).eval u * (polyEvenPart (S (2 * k))).eval u
      have hpull : MeasureTheory.IntegrableOn (fun x ↦ f (x ^ 2) * w x) s := by
        have hfun : (fun x ↦ f (x ^ 2) * w x) =
            fun x ↦ (X ^ 2 * S (2 * m)).eval x * (S (2 * k)).eval x * w x := by
          ext x
          have hm := congrArg (eval x) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even m)
          have hk := congrArg (eval x) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even k)
          simp only [eval_mul, eval_pow, eval_X, eval_comp] at hm hk ⊢
          dsimp only [f]
          rw [← hm, ← hk]
        rw [hfun]
        exact hO.integrableOn_eval_mul_eval_mul_weight (X ^ 2 * S (2 * m)) (S (2 * k))
      have hres := (integrableOn_and_integral_symmSqSet hs hs_symm hw_even f hpull).1
      simpa only [f, mul_assoc] using hres
    normSq_pos := fun m ↦ hO.normSq_pos (2 * m)
    ortho := fun m k ↦ by
      rw [(hO.evenSymm_integrable_and_integral hs hs_symm hw_even m k).2, hO.ortho (2 * m) (2 * k)]
      simp [Nat.mul_right_inj (by norm_num : (2 : ℕ) ≠ 0)] }

/-- **Odd-part orthogonal polynomial reduction**: `(polyOddPart (S (2 * m + 1)))` with squared
norms `h (2 * m + 1)` is a monic orthogonal polynomial system on `symmSqSet s` with respect to
`oddSymmWeight w`. -/
theorem isMonicOrthogonalOn_oddSymm :
    IsMonicOrthogonalOn (symmSqSet s) (oddSymmWeight w)
      (fun m ↦ polyOddPart (S (2 * m + 1))) (fun m ↦ h (2 * m + 1)) :=
  { monic := fun m ↦ (polyOddPart_monic_natDegree hO m).1
    natDegree := fun m ↦ (polyOddPart_monic_natDegree hO m).2
    integrable := fun m k ↦ (hO.oddSymm_integrable_and_integral hs hs_symm hw_even m k).1
    integrable_mul_x := fun m k ↦ by
      let f : ℝ → ℝ := fun u ↦
        u ^ 2 * (polyOddPart (S (2 * m + 1))).eval u * (polyOddPart (S (2 * k + 1))).eval u
      have hpull : MeasureTheory.IntegrableOn (fun x ↦ f (x ^ 2) * w x) s := by
        have hfun : (fun x ↦ f (x ^ 2) * w x) =
            fun x ↦ (X ^ 2 * S (2 * m + 1)).eval x * (S (2 * k + 1)).eval x * w x := by
          ext x
          have hm := congrArg (eval x) (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even m)
          have hk := congrArg (eval x) (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even k)
          simp only [eval_mul, eval_pow, eval_X, eval_comp] at hm hk ⊢
          dsimp only [f]
          rw [show (x ^ 2) ^ 2 * (polyOddPart (S (2 * m + 1))).eval (x ^ 2) *
                (polyOddPart (S (2 * k + 1))).eval (x ^ 2) * w x =
              (x ^ 2 * (x * (polyOddPart (S (2 * m + 1))).eval (x ^ 2))) *
                (x * (polyOddPart (S (2 * k + 1))).eval (x ^ 2)) * w x by ring, ← hm, ← hk]
        rw [hfun]
        exact hO.integrableOn_eval_mul_eval_mul_weight (X ^ 2 * S (2 * m + 1)) (S (2 * k + 1))
      have hres := (integrableOn_and_integral_symmSqSet hs hs_symm hw_even f hpull).1
      have hfun : (fun u ↦ u * (polyOddPart (S (2 * m + 1))).eval u *
            (polyOddPart (S (2 * k + 1))).eval u * oddSymmWeight w u) =
          fun u ↦ f u * evenSymmWeight w u := by
        ext u; dsimp only [f]; rw [oddSymmWeight_apply]; ring
      rwa [hfun]
    normSq_pos := fun m ↦ hO.normSq_pos (2 * m + 1)
    ortho := fun m k ↦ by
      rw [(hO.oddSymm_integrable_and_integral hs hs_symm hw_even m k).2,
        hO.ortho (2 * m + 1) (2 * k + 1)]
      simp }

end Symmetry

end IsMonicOrthogonalOn

end EvenWeightReduction

/-! ### 3. Zero Symmetry and Symmetric Markov Monotonicity -/

namespace IsMonicOrthogonalOn

section SymmRoots

variable {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w S h) (hs : MeasurableSet s) (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s)
  (hw_even : ∀ x ∈ s, w (-x) = w x)

include hO hs hs_symm hw_even

/-- Every odd-degree polynomial in a symmetric orthogonal sequence vanishes at `0`. -/
theorem eval_zero_odd_of_even (m : ℕ) : (S (2 * m + 1)).eval 0 = 0 := by
  have he := hO.eval_neg_of_even hs hs_symm hw_even (2 * m + 1) 0
  rw [neg_zero, Odd.neg_one_pow ⟨m, rfl⟩] at he
  linarith

/-- Reflection symmetry of the sorted roots of `S n`:
`r[i] + r[n - 1 - i] = 0` for all `i < n`. -/
theorem roots_sort_neg_add_eq_zero_of_even (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (n i : ℕ) (hi : i < n) :
    ((S n).roots.sort (· ≤ ·))[i]'(by rw [hO.roots_sort_length hw_nonneg n]; exact hi) +
      ((S n).roots.sort (· ≤ ·))[n - 1 - i]'(by
        rw [hO.roots_sort_length hw_nonneg n]; omega) = 0 := by
  let f : Fin n → ℝ := fun k ↦
    ((S n).roots.sort (· ≤ ·))[k.val]'(by rw [hO.roots_sort_length hw_nonneg n]; exact k.isLt)
  let g : Fin n → ℝ := fun k ↦
    -((S n).roots.sort (· ≤ ·))[n - 1 - k.val]'(by
      rw [hO.roots_sort_length hw_nonneg n]; omega)
  have hf_mono : StrictMono f := fun a b hab ↦
    hO.roots_sort_strictMono hw_nonneg n (by rw [hO.roots_sort_length hw_nonneg n]; exact a.isLt)
      (by rw [hO.roots_sort_length hw_nonneg n]; exact b.isLt) hab
  have hg_mono : StrictMono g := fun a b hab ↦ neg_lt_neg <|
    hO.roots_sort_strictMono hw_nonneg n (by rw [hO.roots_sort_length hw_nonneg n]; omega)
      (by rw [hO.roots_sort_length hw_nonneg n]; omega) (by omega)
  have hf_range : Set.range f = ((S n).roots.toFinset : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.mem_sort (· ≤ ·),
      f]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem _, fun hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hk' : k < n := by rwa [← hO.roots_sort_length hw_nonneg n]
      exact ⟨⟨k, hk'⟩, rfl⟩⟩
  have hg_range : Set.range g = ((S n).roots.toFinset : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (hO.monic n).ne_zero, IsRoot.def, g]
    constructor
    · rintro ⟨k, rfl⟩
      have hmem : ((S n).roots.sort (· ≤ ·))[n - 1 - k.val]'(by
          rw [hO.roots_sort_length hw_nonneg n]; omega) ∈ (S n).roots := by
        rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
      have hev := ((mem_roots (hO.monic n).ne_zero).mp hmem).eq_zero
      rw [hO.eval_neg_of_even hs hs_symm hw_even n, hev, mul_zero]
    · intro hx
      have hneg_ev : (S n).eval (-x) = 0 := by
        rw [hO.eval_neg_of_even hs hs_symm hw_even n x, hx, mul_zero]
      have hmem : -x ∈ (S n).roots.sort (· ≤ ·) := by
        rw [Multiset.mem_sort (· ≤ ·), mem_roots (hO.monic n).ne_zero]; exact hneg_ev
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hk' : k < n := by rwa [← hO.roots_sort_length hw_nonneg n]
      refine ⟨⟨n - 1 - k, by omega⟩, ?_⟩
      simp only [show n - 1 - (n - 1 - k) = k by omega]
      linarith
  have heq := congrFun ((hf_mono.range_inj_of_wellFoundedLT hg_mono).mp
    (hf_range.trans hg_range.symm)) ⟨i, hi⟩
  dsimp only [f, g] at heq
  linarith

/-- For odd degree `2 * m + 1`, the central sorted root of `S (2 * m + 1)` is `0`. -/
theorem roots_sort_middle_eq_zero_of_even (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (m : ℕ) :
    ((S (2 * m + 1)).roots.sort (· ≤ ·))[m]'(by
      rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega) = 0 := by
  have hsym := hO.roots_sort_neg_add_eq_zero_of_even hs hs_symm hw_even hw_nonneg
    (2 * m + 1) m (by omega)
  simp only [show 2 * m + 1 - 1 - m = m by omega] at hsym
  linarith

/-- For an even weight on a symmetric set, the strictly positive sorted roots of `S n` are
precisely those at indices `n - n / 2 ≤ i < n`. -/
theorem roots_sort_pos_iff_of_even (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    {n i : ℕ} (hi : i < n) :
    0 < ((S n).roots.sort (· ≤ ·))[i]'(by rw [hO.roots_sort_length hw_nonneg n]; exact hi) ↔
      n - n / 2 ≤ i := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : m + m - (m + m) / 2 = m := by omega
    rw [hhalf]
    by_cases him : m ≤ i
    · have hm0 : 0 < m := by omega
      have hsym := hO.roots_sort_neg_add_eq_zero_of_even hs hs_symm hw_even hw_nonneg
        (m + m) (m - 1) (by omega)
      have hsub : m + m - 1 - (m - 1) = m := by omega
      simp only [hsub] at hsym
      have hlt_m : ((S (m + m)).roots.sort (· ≤ ·))[m - 1]'(by
            rw [hO.roots_sort_length hw_nonneg (m + m)]; omega) <
          ((S (m + m)).roots.sort (· ≤ ·))[m]'(by
            rw [hO.roots_sort_length hw_nonneg (m + m)]; omega) :=
        hO.roots_sort_strictMono hw_nonneg (m + m)
          (by rw [hO.roots_sort_length hw_nonneg (m + m)]; omega)
          (by rw [hO.roots_sort_length hw_nonneg (m + m)]; omega) (by omega)
      have hm_pos : 0 < ((S (m + m)).roots.sort (· ≤ ·))[m]'(by
          rw [hO.roots_sort_length hw_nonneg (m + m)]; omega) := by linarith
      refine iff_of_true ?_ him
      rcases eq_or_lt_of_le him with rfl | hlt
      · exact hm_pos
      · exact hm_pos.trans (hO.roots_sort_strictMono hw_nonneg (m + m)
          (by rw [hO.roots_sort_length hw_nonneg (m + m)]; omega)
          (by rw [hO.roots_sort_length hw_nonneg (m + m)]; exact hi) hlt)
    · have hlt_m : i < m := by omega
      have hsym := hO.roots_sort_neg_add_eq_zero_of_even hs hs_symm hw_even hw_nonneg
        (m + m) i hi
      have hgt : i < m + m - 1 - i := by omega
      have hlt_val := hO.roots_sort_strictMono hw_nonneg (m + m)
        (by rw [hO.roots_sort_length hw_nonneg (m + m)]; exact hi)
        (by rw [hO.roots_sort_length hw_nonneg (m + m)]; omega) hgt
      exact iff_of_false (by linarith) him
  · have hhalf : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
    rw [hhalf]
    have hmid := hO.roots_sort_middle_eq_zero_of_even hs hs_symm hw_even hw_nonneg m
    constructor
    · intro hpos
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle) with rfl | hlt
      · linarith
      · have hlt_v := hO.roots_sort_strictMono hw_nonneg (2 * m + 1)
          (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; exact hi)
          (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega) hlt
        linarith
    · intro him
      have hlt : m < i := by omega
      have hlt_v := hO.roots_sort_strictMono hw_nonneg (2 * m + 1)
        (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega)
        (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; exact hi) hlt
      linarith

/-- Positive roots of `S (2 * m)` equal the square roots of the sorted roots of
`polyEvenPart (S (2 * m))`. -/
theorem roots_sort_even_pos_eq_sqrt (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (m j : ℕ) (hj : j < m) :
    ((S (2 * m)).roots.sort (· ≤ ·))[m + j]'(by
        rw [hO.roots_sort_length hw_nonneg (2 * m)]; omega) =
      Real.sqrt (((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[j]'(by
        rw [(hO.isMonicOrthogonalOn_evenSymm hs hs_symm hw_even).roots_sort_length
          (evenSymmWeight_nonneg hw_nonneg) m]; exact hj)) := by
  have hOe := hO.isMonicOrthogonalOn_evenSymm hs hs_symm hw_even
  have he_nn := evenSymmWeight_nonneg hw_nonneg
  let f : Fin m → ℝ := fun k ↦
    ((S (2 * m)).roots.sort (· ≤ ·))[m + k.val]'(by
      rw [hO.roots_sort_length hw_nonneg (2 * m)]; omega)
  let g : Fin m → ℝ := fun k ↦
    Real.sqrt (((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[k.val]'(by
      rw [hOe.roots_sort_length he_nn m]; exact k.isLt))
  have hf_mono : StrictMono f := fun a b hab ↦
    hO.roots_sort_strictMono hw_nonneg (2 * m)
      (by rw [hO.roots_sort_length hw_nonneg (2 * m)]; omega)
      (by rw [hO.roots_sort_length hw_nonneg (2 * m)]; omega) (by omega)
  have hu_pos : ∀ k : Fin m, 0 < ((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[k.val]'(by
      rw [hOe.roots_sort_length he_nn m]; exact k.isLt) := fun k ↦ by
    have hmem : ((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[k.val]'(by
        rw [hOe.roots_sort_length he_nn m]; exact k.isLt) ∈
        (polyEvenPart (S (2 * m))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    exact hOe.roots_mem_Ioi he_nn (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem
  have hg_mono : StrictMono g := fun a b hab ↦ by
    refine Real.sqrt_lt_sqrt (hu_pos a).le ?_
    exact hOe.roots_sort_strictMono he_nn m
      (by rw [hOe.roots_sort_length he_nn m]; exact a.isLt)
      (by rw [hOe.roots_sort_length he_nn m]; exact b.isLt) hab
  have hrange : Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hpos : 0 < f k := (hO.roots_sort_pos_iff_of_even hs hs_symm hw_even hw_nonneg
        (by omega : m + k.val < 2 * m)).mpr (by omega)
      have hrt : (S (2 * m)).eval (f k) = 0 := by
        have hmem : f k ∈ (S (2 * m)).roots := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        exact ((mem_roots (hO.monic (2 * m)).ne_zero).mp hmem).eq_zero
      have hev : (polyEvenPart (S (2 * m))).eval ((f k) ^ 2) = 0 := by
        have hc := congrArg (eval (f k)) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even m)
        simpa [eval_comp, eval_pow, eval_X] using hc.symm.trans hrt
      have hmem : (f k) ^ 2 ∈ (polyEvenPart (S (2 * m))).roots.sort (· ≤ ·) := by
        rw [Multiset.mem_sort (· ≤ ·), mem_roots (hOe.monic m).ne_zero]
        exact hev
      obtain ⟨k', hk', hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hk'' : k' < m := by rwa [← hOe.roots_sort_length he_nn m]
      refine ⟨⟨k', hk''⟩, ?_⟩
      dsimp only [g]
      rw [hkeq, Real.sqrt_sq hpos.le]
    · rintro ⟨k, rfl⟩
      have hrt : (polyEvenPart (S (2 * m))).eval
          (((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[k.val]'(by
            rw [hOe.roots_sort_length he_nn m]; exact k.isLt)) = 0 := by
        have hmem : ((polyEvenPart (S (2 * m))).roots.sort (· ≤ ·))[k.val]'(by
            rw [hOe.roots_sort_length he_nn m]; exact k.isLt) ∈
            (polyEvenPart (S (2 * m))).roots := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        exact ((mem_roots (hOe.monic m).ne_zero).mp hmem).eq_zero
      have hgk_pos : 0 < g k := Real.sqrt_pos.mpr (hu_pos k)
      have hev : (S (2 * m)).eval (g k) = 0 := by
        have hc := congrArg (eval (g k)) (hO.eq_polyEvenPart_comp_X_sq hs hs_symm hw_even m)
        simp only [g, eval_comp, eval_pow, eval_X, Real.sq_sqrt (hu_pos k).le] at hc
        exact hc.trans hrt
      have hmem : g k ∈ (S (2 * m)).roots.sort (· ≤ ·) := by
        rw [Multiset.mem_sort (· ≤ ·), mem_roots (hO.monic (2 * m)).ne_zero]; exact hev
      obtain ⟨idx, hidx, hidxeq⟩ := List.mem_iff_getElem.mp hmem
      have hidx' : idx < 2 * m := by rwa [← hO.roots_sort_length hw_nonneg (2 * m)]
      have hm_le : m ≤ idx := by
        have hpos' : 0 < ((S (2 * m)).roots.sort (· ≤ ·))[idx]'(by
            rw [hO.roots_sort_length hw_nonneg (2 * m)]; exact hidx') := by
          simpa [hidxeq] using hgk_pos
        have := (hO.roots_sort_pos_iff_of_even hs hs_symm hw_even hw_nonneg hidx').mp hpos'
        omega
      refine ⟨⟨idx - m, by omega⟩, ?_⟩
      simp only [f, show m + (idx - m) = idx by omega, hidxeq]
  exact congrFun ((hf_mono.range_inj_of_wellFoundedLT hg_mono).mp hrange) ⟨j, hj⟩

/-- Positive roots of `S (2 * m + 1)` equal the square roots of the sorted roots of
`polyOddPart (S (2 * m + 1))`. -/
theorem roots_sort_odd_pos_eq_sqrt (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (m j : ℕ) (hj : j < m) :
    ((S (2 * m + 1)).roots.sort (· ≤ ·))[m + 1 + j]'(by
        rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega) =
      Real.sqrt (((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[j]'(by
        rw [(hO.isMonicOrthogonalOn_oddSymm hs hs_symm hw_even).roots_sort_length
          (oddSymmWeight_nonneg hw_nonneg) m]; exact hj)) := by
  have hOo := hO.isMonicOrthogonalOn_oddSymm hs hs_symm hw_even
  have ho_nn := oddSymmWeight_nonneg hw_nonneg
  let f : Fin m → ℝ := fun k ↦
    ((S (2 * m + 1)).roots.sort (· ≤ ·))[m + 1 + k.val]'(by
      rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega)
  let g : Fin m → ℝ := fun k ↦
    Real.sqrt (((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
      rw [hOo.roots_sort_length ho_nn m]; exact k.isLt))
  have hf_mono : StrictMono f := fun a b hab ↦
    hO.roots_sort_strictMono hw_nonneg (2 * m + 1)
      (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega)
      (by rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; omega) (by omega)
  have hu_pos : ∀ k : Fin m, 0 < ((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
      rw [hOo.roots_sort_length ho_nn m]; exact k.isLt) := fun k ↦ by
    have hmem : ((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
        rw [hOo.roots_sort_length ho_nn m]; exact k.isLt) ∈
        (polyOddPart (S (2 * m + 1))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    exact hOo.roots_mem_Ioi ho_nn (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem
  have hg_mono : StrictMono g := fun a b hab ↦ by
    refine Real.sqrt_lt_sqrt (hu_pos a).le ?_
    exact hOo.roots_sort_strictMono ho_nn m
      (by rw [hOo.roots_sort_length ho_nn m]; exact a.isLt)
      (by rw [hOo.roots_sort_length ho_nn m]; exact b.isLt) hab
  have hrange : Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hpos : 0 < f k := (hO.roots_sort_pos_iff_of_even hs hs_symm hw_even hw_nonneg
        (by omega : m + 1 + k.val < 2 * m + 1)).mpr (by omega)
      have hrt : (S (2 * m + 1)).eval (f k) = 0 := by
        have hmem : f k ∈ (S (2 * m + 1)).roots := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        exact ((mem_roots (hO.monic (2 * m + 1)).ne_zero).mp hmem).eq_zero
      have hev : (polyOddPart (S (2 * m + 1))).eval ((f k) ^ 2) = 0 := by
        have hc := congrArg (eval (f k))
          (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even m)
        simp only [eval_mul, eval_X, eval_comp, eval_pow] at hc
        rw [hrt] at hc
        exact (mul_eq_zero.mp hc.symm).resolve_left hpos.ne'
      have hmem : (f k) ^ 2 ∈ (polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·) := by
        rw [Multiset.mem_sort (· ≤ ·), mem_roots (hOo.monic m).ne_zero]
        exact hev
      obtain ⟨k', hk', hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hk'' : k' < m := by rwa [← hOo.roots_sort_length ho_nn m]
      refine ⟨⟨k', hk''⟩, ?_⟩
      dsimp only [g]
      rw [hkeq, Real.sqrt_sq hpos.le]
    · rintro ⟨k, rfl⟩
      have hrt : (polyOddPart (S (2 * m + 1))).eval
          (((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
            rw [hOo.roots_sort_length ho_nn m]; exact k.isLt)) = 0 := by
        have hmem : ((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
            rw [hOo.roots_sort_length ho_nn m]; exact k.isLt) ∈
            (polyOddPart (S (2 * m + 1))).roots := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        exact ((mem_roots (hOo.monic m).ne_zero).mp hmem).eq_zero
      have hgk_pos : 0 < g k := Real.sqrt_pos.mpr (hu_pos k)
      have hev : (S (2 * m + 1)).eval (g k) = 0 := by
        have hc := congrArg (eval (g k))
          (hO.eq_X_mul_polyOddPart_comp_X_sq hs hs_symm hw_even m)
        simp only [eval_mul, eval_X, eval_comp, eval_pow] at hc
        have hsq : g k ^ 2 = ((polyOddPart (S (2 * m + 1))).roots.sort (· ≤ ·))[k.val]'(by
            rw [hOo.roots_sort_length ho_nn m]; exact k.isLt) := by
          dsimp only [g]; exact Real.sq_sqrt (hu_pos k).le
        rw [hc, hsq, hrt, mul_zero]
      have hmem : g k ∈ (S (2 * m + 1)).roots.sort (· ≤ ·) := by
        rw [Multiset.mem_sort (· ≤ ·), mem_roots (hO.monic (2 * m + 1)).ne_zero]; exact hev
      obtain ⟨idx, hidx, hidxeq⟩ := List.mem_iff_getElem.mp hmem
      have hidx' : idx < 2 * m + 1 := by rwa [← hO.roots_sort_length hw_nonneg (2 * m + 1)]
      have hm_le : m + 1 ≤ idx := by
        have hpos' : 0 < ((S (2 * m + 1)).roots.sort (· ≤ ·))[idx]'(by
            rw [hO.roots_sort_length hw_nonneg (2 * m + 1)]; exact hidx') := by
          simpa [hidxeq] using hgk_pos
        have := (hO.roots_sort_pos_iff_of_even hs hs_symm hw_even hw_nonneg hidx').mp hpos'
        omega
      refine ⟨⟨idx - (m + 1), by omega⟩, ?_⟩
      simp only [f, show m + 1 + (idx - (m + 1)) = idx by omega, hidxeq]
  exact congrFun ((hf_mono.range_inj_of_wellFoundedLT hg_mono).mp hrange) ⟨j, hj⟩

end SymmRoots

end IsMonicOrthogonalOn

section SymmMarkov

/-- **Symmetric Markov monotonicity theorem (strictly increasing positive weight ratio)**: let
`w₁, w₂` be even weights on a symmetric measurable set `s : Set ℝ` (`0 ≤ w₁` on `s`). If
`w₂ x = ψ x * w₁ x` on `s ∩ Set.Ioi 0` where `ψ ≥ 0` and `ψ` is strictly increasing on
`s ∩ Set.Ioi 0`, then every strictly positive root `n - n / 2 + j` (`0 ≤ j < n / 2`) of `S₁ n`
is strictly smaller than the corresponding positive root of `S₂ n`. -/
theorem continuous_markov_symm_pos_root_strictMono {s : Set ℝ} (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) {w₁ w₂ ψ : ℝ → ℝ}
    {S₁ S₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ S₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ S₂ h₂)
    (hw₁_even : ∀ x ∈ s, w₁ (-x) = w₁ x) (hw₂_even : ∀ x ∈ s, w₂ (-x) = w₂ x)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x)
    (hψ_nonneg : ∀ x ∈ s ∩ Set.Ioi 0, 0 ≤ ψ x)
    (hψ_mono : StrictMonoOn ψ (s ∩ Set.Ioi 0))
    (hw_ratio : ∀ x ∈ s ∩ Set.Ioi 0, w₂ x = ψ x * w₁ x)
    (n j : ℕ) (hj : j < n / 2) :
    ((S₁ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
        rw [hO₁.roots_sort_length hw₁_nonneg n]; omega) <
      ((S₂ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
        rw [hO₂.roots_sort_length hw₂_nonneg n]; omega) := by
  let ψ_sq : ℝ → ℝ := fun u ↦ ψ (Real.sqrt u)
  have hψ_sq_nn : ∀ u ∈ symmSqSet s, 0 ≤ ψ_sq u := fun u hu ↦ by
    rw [mem_symmSqSet_iff] at hu
    exact hψ_nonneg (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩
  have hψ_sq_mono : StrictMonoOn ψ_sq (symmSqSet s) := fun u hu v hv huv ↦ by
    rw [mem_symmSqSet_iff] at hu hv
    exact hψ_mono ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩ ⟨hv.2, Real.sqrt_pos.mpr hv.1⟩
      (Real.sqrt_lt_sqrt hu.1.le huv)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : m + m = 2 * m := by ring
    have hidx : 2 * m - (2 * m) / 2 + j = m + j := by omega
    have h1 := hO₁.roots_sort_even_pos_eq_sqrt hs hs_symm hw₁_even hw₁_nonneg m j (by omega)
    have h2 := hO₂.roots_sort_even_pos_eq_sqrt hs hs_symm hw₂_even hw₂_nonneg m j (by omega)
    have hOe₁ := hO₁.isMonicOrthogonalOn_evenSymm hs hs_symm hw₁_even
    have hm := continuous_markov_root_strictMono
      hOe₁
      (hO₂.isMonicOrthogonalOn_evenSymm hs hs_symm hw₂_even)
      (evenSymmWeight_nonneg hw₁_nonneg) hψ_sq_nn hψ_sq_mono
      (fun u hu ↦ by
        rw [mem_symmSqSet_iff] at hu
        dsimp only [ψ_sq]
        rw [evenSymmWeight_apply, evenSymmWeight_apply,
          hw_ratio (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩, mul_div_assoc])
      m j (by omega)
    have hmem : ((polyEvenPart (S₁ (2 * m))).roots.sort (· ≤ ·))[j]'(by
        rw [hOe₁.roots_sort_length (evenSymmWeight_nonneg hw₁_nonneg) m]; omega) ∈
        (polyEvenPart (S₁ (2 * m))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hu_nn : 0 ≤ ((polyEvenPart (S₁ (2 * m))).roots.sort (· ≤ ·))[j]'(by
        rw [hOe₁.roots_sort_length (evenSymmWeight_nonneg hw₁_nonneg) m]; omega) :=
      (hOe₁.roots_mem_Ioi (evenSymmWeight_nonneg hw₁_nonneg)
        (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem).le
    have hsqrt := Real.sqrt_lt_sqrt hu_nn hm
    simp only [hhalf, hidx]
    rw [h1, h2]
    exact hsqrt
  · have hidx : 2 * m + 1 - (2 * m + 1) / 2 + j = m + 1 + j := by omega
    have h1 := hO₁.roots_sort_odd_pos_eq_sqrt hs hs_symm hw₁_even hw₁_nonneg m j (by omega)
    have h2 := hO₂.roots_sort_odd_pos_eq_sqrt hs hs_symm hw₂_even hw₂_nonneg m j (by omega)
    have hOo₁ := hO₁.isMonicOrthogonalOn_oddSymm hs hs_symm hw₁_even
    have hm := continuous_markov_root_strictMono
      hOo₁
      (hO₂.isMonicOrthogonalOn_oddSymm hs hs_symm hw₂_even)
      (oddSymmWeight_nonneg hw₁_nonneg) hψ_sq_nn hψ_sq_mono
      (fun u hu ↦ by
        rw [mem_symmSqSet_iff] at hu
        dsimp only [ψ_sq]
        rw [oddSymmWeight_eq_sqrt_mul, oddSymmWeight_eq_sqrt_mul,
          hw_ratio (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩]
        ring)
      m j (by omega)
    have hmem : ((polyOddPart (S₁ (2 * m + 1))).roots.sort (· ≤ ·))[j]'(by
        rw [hOo₁.roots_sort_length (oddSymmWeight_nonneg hw₁_nonneg) m]; omega) ∈
        (polyOddPart (S₁ (2 * m + 1))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hu_nn : 0 ≤ ((polyOddPart (S₁ (2 * m + 1))).roots.sort (· ≤ ·))[j]'(by
        rw [hOo₁.roots_sort_length (oddSymmWeight_nonneg hw₁_nonneg) m]; omega) :=
      (hOo₁.roots_mem_Ioi (oddSymmWeight_nonneg hw₁_nonneg)
        (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem).le
    have hsqrt := Real.sqrt_lt_sqrt hu_nn hm
    simp only [hidx]
    rw [h1, h2]
    exact hsqrt

/-- **Symmetric Markov monotonicity theorem (strictly decreasing positive weight ratio)**: under
the same hypotheses as `Polynomial.continuous_markov_symm_pos_root_strictMono`, if `ψ` is
strictly decreasing on `s ∩ Set.Ioi 0`, then every strictly positive root of `S₂ n` is strictly
smaller than the corresponding positive root of `S₁ n`. -/
theorem continuous_markov_symm_pos_root_strictAnti {s : Set ℝ} (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) {w₁ w₂ ψ : ℝ → ℝ}
    {S₁ S₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ S₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ S₂ h₂)
    (hw₁_even : ∀ x ∈ s, w₁ (-x) = w₁ x) (hw₂_even : ∀ x ∈ s, w₂ (-x) = w₂ x)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x)
    (hψ_nonneg : ∀ x ∈ s ∩ Set.Ioi 0, 0 ≤ ψ x)
    (hψ_anti : StrictAntiOn ψ (s ∩ Set.Ioi 0))
    (hw_ratio : ∀ x ∈ s ∩ Set.Ioi 0, w₂ x = ψ x * w₁ x)
    (n j : ℕ) (hj : j < n / 2) :
    ((S₂ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
        rw [hO₂.roots_sort_length hw₂_nonneg n]; omega) <
      ((S₁ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
        rw [hO₁.roots_sort_length hw₁_nonneg n]; omega) := by
  let ψ_sq : ℝ → ℝ := fun u ↦ ψ (Real.sqrt u)
  have hψ_sq_nn : ∀ u ∈ symmSqSet s, 0 ≤ ψ_sq u := fun u hu ↦ by
    rw [mem_symmSqSet_iff] at hu
    exact hψ_nonneg (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩
  have hψ_sq_anti : StrictAntiOn ψ_sq (symmSqSet s) := fun u hu v hv huv ↦ by
    rw [mem_symmSqSet_iff] at hu hv
    exact hψ_anti ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩ ⟨hv.2, Real.sqrt_pos.mpr hv.1⟩
      (Real.sqrt_lt_sqrt hu.1.le huv)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : m + m = 2 * m := by ring
    have hidx : 2 * m - (2 * m) / 2 + j = m + j := by omega
    have h1 := hO₁.roots_sort_even_pos_eq_sqrt hs hs_symm hw₁_even hw₁_nonneg m j (by omega)
    have h2 := hO₂.roots_sort_even_pos_eq_sqrt hs hs_symm hw₂_even hw₂_nonneg m j (by omega)
    have hOe₂ := hO₂.isMonicOrthogonalOn_evenSymm hs hs_symm hw₂_even
    have hm := continuous_markov_root_strictAnti
      (hO₁.isMonicOrthogonalOn_evenSymm hs hs_symm hw₁_even)
      hOe₂
      (evenSymmWeight_nonneg hw₁_nonneg) hψ_sq_nn hψ_sq_anti
      (fun u hu ↦ by
        rw [mem_symmSqSet_iff] at hu
        dsimp only [ψ_sq]
        rw [evenSymmWeight_apply, evenSymmWeight_apply,
          hw_ratio (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩, mul_div_assoc])
      m j (by omega)
    have hmem : ((polyEvenPart (S₂ (2 * m))).roots.sort (· ≤ ·))[j]'(by
        rw [hOe₂.roots_sort_length (evenSymmWeight_nonneg hw₂_nonneg) m]; omega) ∈
        (polyEvenPart (S₂ (2 * m))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hu_nn : 0 ≤ ((polyEvenPart (S₂ (2 * m))).roots.sort (· ≤ ·))[j]'(by
        rw [hOe₂.roots_sort_length (evenSymmWeight_nonneg hw₂_nonneg) m]; omega) :=
      (hOe₂.roots_mem_Ioi (evenSymmWeight_nonneg hw₂_nonneg)
        (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem).le
    have hsqrt := Real.sqrt_lt_sqrt hu_nn hm
    simp only [hhalf, hidx]
    rw [h1, h2]
    exact hsqrt
  · have hidx : 2 * m + 1 - (2 * m + 1) / 2 + j = m + 1 + j := by omega
    have h1 := hO₁.roots_sort_odd_pos_eq_sqrt hs hs_symm hw₁_even hw₁_nonneg m j (by omega)
    have h2 := hO₂.roots_sort_odd_pos_eq_sqrt hs hs_symm hw₂_even hw₂_nonneg m j (by omega)
    have hOo₂ := hO₂.isMonicOrthogonalOn_oddSymm hs hs_symm hw₂_even
    have hm := continuous_markov_root_strictAnti
      (hO₁.isMonicOrthogonalOn_oddSymm hs hs_symm hw₁_even)
      hOo₂
      (oddSymmWeight_nonneg hw₁_nonneg) hψ_sq_nn hψ_sq_anti
      (fun u hu ↦ by
        rw [mem_symmSqSet_iff] at hu
        dsimp only [ψ_sq]
        rw [oddSymmWeight_eq_sqrt_mul, oddSymmWeight_eq_sqrt_mul,
          hw_ratio (Real.sqrt u) ⟨hu.2, Real.sqrt_pos.mpr hu.1⟩]
        ring)
      m j (by omega)
    have hmem : ((polyOddPart (S₂ (2 * m + 1))).roots.sort (· ≤ ·))[j]'(by
        rw [hOo₂.roots_sort_length (oddSymmWeight_nonneg hw₂_nonneg) m]; omega) ∈
        (polyOddPart (S₂ (2 * m + 1))).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    have hu_nn : 0 ≤ ((polyOddPart (S₂ (2 * m + 1))).roots.sort (· ≤ ·))[j]'(by
        rw [hOo₂.roots_sort_length (oddSymmWeight_nonneg hw₂_nonneg) m]; omega) :=
      (hOo₂.roots_mem_Ioi (oddSymmWeight_nonneg hw₂_nonneg)
        (fun u hu ↦ ((mem_symmSqSet_iff.mp hu).1).le) hmem).le
    have hsqrt := Real.sqrt_lt_sqrt hu_nn hm
    simp only [hidx]
    rw [h1, h2]
    exact hsqrt

end SymmMarkov

/-! ### 4. Non-Vacuity Witness -/

section SymmWitnesses

private lemma isMonicOrthogonalOn_Ioo_neg_one_one_const_one :
    IsMonicOrthogonalOn (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1)
      (gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1)) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) ?_ ?_
  · intro k
    exact ((continuous_pow k).mul continuous_const).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · intro Q hQ
    have hdiff : ((Set.Ioo (-1 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff
        Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_nr⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := fun h0 ↦
      hx₀_nr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)))
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * (1 : ℝ) := by
      rw [mul_one]; exact sq_pos_of_ne_zero hx₀_ne
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * (1 : ℝ)) :=
      (Q.continuous.pow 2).mul continuous_const
    have hint_pos : 0 < ∫ x in (-1 : ℝ)..1, (Q.eval x) ^ 2 * (1 : ℝ) :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun x _ ↦ by positivity) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
    rwa [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pos

private lemma isMonicOrthogonalOn_Ioo_neg_one_one_sq :
    IsMonicOrthogonalOn (Set.Ioo (-1 : ℝ) 1) (fun x ↦ x ^ 2)
      (gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun x ↦ x ^ 2))
      (gramSchmidtNormSq (Set.Ioo (-1 : ℝ) 1) (fun x ↦ x ^ 2)) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (-1 : ℝ) 1) (fun x ↦ x ^ 2) ?_ ?_
  · intro k
    exact ((continuous_pow k).mul (continuous_pow 2)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · intro Q hQ
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_nr⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := fun h0 ↦
      hx₀_nr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)))
    have hx₀_in : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀_mem.1], hx₀_mem.2⟩
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * x₀ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hx₀_ne) (sq_pos_of_pos hx₀_mem.1)
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * x ^ 2) :=
      (Q.continuous.pow 2).mul (continuous_pow 2)
    have hint_pos : 0 < ∫ x in (-1 : ℝ)..1, (Q.eval x) ^ 2 * x ^ 2 :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun x _ ↦ by positivity) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_in, hpos_x₀⟩
    rwa [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pos

/-- Positive joint witness for `Polynomial.continuous_markov_symm_pos_root_strictMono`: on
`(-1, 1)`, comparing `w₁(x) = 1` against `w₂(x) = x ^ 2` gives strict positive-root increase for
all `n` and `j < n / 2`. -/
theorem symmetric_orthogonal_witness_Ioo_neg_one_one :
    let s := Set.Ioo (-1 : ℝ) 1
    let S₁ := gramSchmidtMonicPoly s (fun _ ↦ 1)
    let S₂ := gramSchmidtMonicPoly s (fun x ↦ x ^ 2)
    let h₁ := gramSchmidtNormSq s (fun _ ↦ 1)
    let h₂ := gramSchmidtNormSq s (fun x ↦ x ^ 2)
    IsMonicOrthogonalOn s (fun _ ↦ 1) S₁ h₁ ∧ IsMonicOrthogonalOn s (fun x ↦ x ^ 2) S₂ h₂ ∧
      ∀ n j (hj : j < n / 2),
        ((S₁ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
          rw [isMonicOrthogonalOn_Ioo_neg_one_one_const_one.roots_sort_length
            (fun _ _ ↦ zero_le_one) n]; omega) <
        ((S₂ n).roots.sort (· ≤ ·))[n - n / 2 + j]'(by
          rw [isMonicOrthogonalOn_Ioo_neg_one_one_sq.roots_sort_length
            (fun x _ ↦ sq_nonneg x) n]; omega) := by
  have hO₁ := isMonicOrthogonalOn_Ioo_neg_one_one_const_one
  have hO₂ := isMonicOrthogonalOn_Ioo_neg_one_one_sq
  have hs_symm : ∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 ↔ -x ∈ Set.Ioo (-1 : ℝ) 1 := fun x ↦ by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨hO₁, hO₂, fun n j hj ↦ ?_⟩
  exact continuous_markov_symm_pos_root_strictMono measurableSet_Ioo hs_symm hO₁ hO₂
    (fun _ _ ↦ rfl) (fun x _ ↦ neg_sq x) (fun _ _ ↦ zero_le_one) (fun x _ ↦ sq_nonneg x)
    (fun x _ ↦ sq_nonneg x)
    (fun x hx y hy hxy ↦ sq_lt_sq' (by linarith [Set.mem_Ioi.mp hx.2]) hxy)
    (fun _ _ ↦ (mul_one _).symm) n j hj

end SymmWitnesses

end Polynomial

end
