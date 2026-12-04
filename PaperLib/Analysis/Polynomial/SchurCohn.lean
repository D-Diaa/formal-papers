module

public import PaperLib.Analysis.Polynomial.BernsteinLax

import PaperLib.Analysis.Polynomial.CohnDerivative
import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Schur–Cohn Disk Root Counting and Rational Certificate

This module develops the Schur–Cohn algorithm for counting roots of complex and rational
polynomials inside open disks $\{z \in \mathbb{C} : \|z\| < r\}$:

1. **Degree-`d` conjugate-reciprocal reversal and root-count duality**: reusing
   `Polynomial.conjReverse` (`PaperLib.Analysis.Polynomial.BernsteinLax`) and
   `Polynomial.natDegree_conjReverse_le` (`PaperLib.Analysis.Polynomial.CohnDerivative`), we
   establish unit-circle modulus preservation `Polynomial.norm_eval_conjReverse_eq_on_sphere`,
   identification with `(p.map (starRingEnd ℂ)).reflect d`
   (`Polynomial.conjReverse_eq_reflect_map_conj`), and the open-unit-disk root-count duality
   `Polynomial.card_roots_lt_one_conjReverse_add_card_roots_lt_one` for circle-zero-free
   polynomials.
2. **Schur–Cohn contraction and expansion steps**: for `p : ℂ[X]` with `p.natDegree ≤ d` and
   `Polynomial.schurCohnTransform d p = C (starRingEnd ℂ (p.coeff 0)) * p - C (p.coeff d) *
   p.conjReverse d`:
   - *Contraction* (`‖p.coeff d‖ < ‖p.coeff 0‖`): degree drops to at most `d - 1`
     (`Polynomial.natDegree_schurCohnTransform_le`), `schurCohnTransform d p ≠ 0`, unit-circle
     zero-freeness transfers from `schurCohnTransform d p` to `p`, and `TauCeti.rouche` with
     `Polynomial.finsum_analyticOrderNatAt_eval_ball` equates the open-unit-disk root counts
     (`Polynomial.card_roots_lt_one_eq_schurCohnTransform`).
   - *Expansion* (`‖p.coeff 0‖ < ‖p.coeff d‖`): applying contraction to `p.conjReverse d` yields
     degree drop, circle zero-freeness transfer, and the complementary root-count formula
     `Polynomial.card_roots_lt_one_eq_sub_schurCohnTransform_conjReverse`.
3. **Computable rational Schur–Cohn certifier and witnesses**: we define the computable
   coefficient-list certifier `Polynomial.schurCohnListCount`, the rational-polynomial wrappers
   `Polynomial.schurCohnUnitCount` and `Polynomial.schurCohnRootCount`, the soundness theorem
   `Polynomial.schurCohnRootCount_eq_some` (with closed-disk zero-freeness and open-disk root
   existence corollaries), and concrete degree-2 and degree-4 rational witnesses proved without
   `native_decide`.

## Main declarations

- `Polynomial.eval_conjReverse_of_natDegree_le_of_norm_eq_one`,
  `Polynomial.norm_eval_conjReverse_of_natDegree_le_of_norm_eq_one`,
  `Polynomial.norm_eval_conjReverse_eq_on_sphere`,
  `Polynomial.conjReverse_eq_reflect_map_conj`,
  `Polynomial.card_roots_lt_one_conjReverse_add_card_roots_lt_one`.
- `Polynomial.schurCohnTransform`, `Polynomial.schurCohnTransform_def`,
  `Polynomial.natDegree_schurCohnTransform_le`, `Polynomial.schurCohnTransform_ne_zero_of_norm_lt`,
  `Polynomial.eval_ne_zero_sphere_of_schurCohnTransform`,
  `Polynomial.card_roots_lt_one_eq_schurCohnTransform`,
  `Polynomial.natDegree_schurCohnTransform_conjReverse_le`,
  `Polynomial.eval_ne_zero_sphere_of_schurCohnTransform_conjReverse`,
  `Polynomial.card_roots_lt_one_eq_sub_schurCohnTransform_conjReverse`.
- `Polynomial.schurCohnListCount`, `Polynomial.schurCohnUnitCount`,
  `Polynomial.schurCohnRootCount`, `Polynomial.schurCohnUnitCount_eq_schurCohnListCount`,
  `Polynomial.schurCohnRootCount_eq_schurCohnListCount`, `Polynomial.schurCohnUnitCount_eq_some`,
  `Polynomial.schurCohnRootCount_eq_some`,
  `Polynomial.aeval_ne_zero_of_schurCohnRootCount_eq_some_zero`,
  `Polynomial.exists_norm_lt_aeval_eq_zero_of_schurCohnRootCount_eq_some`.
- Degree-2 and degree-4 witnesses: `Polynomial.schurCohnRootCount_quadratic_zero`,
  `Polynomial.schurCohnRootCount_quadratic_one`, `Polynomial.schurCohnRootCount_quadratic_two`,
  `Polynomial.schurCohnRootCount_quadratic_none`, `Polynomial.schurCohnRootCount_quartic_two`,
  `Polynomial.schurCohnRootCount_quartic_half_zero`,
  `Polynomial.schurCohnRootCount_quartic_three_four`.
-/

@[expose] public section

open scoped Polynomial Real

namespace Polynomial

/-! ### Degree-`d` Conjugate-Reciprocal Reversal and Root-Count Duality -/

section ConjReverseDuality

/-- On `‖z‖ = 1`, `(p.conjReverse d).eval z = z ^ d * starRingEnd ℂ (p.eval z)` whenever
`p.natDegree ≤ d`. -/
theorem eval_conjReverse_of_natDegree_le_of_norm_eq_one {d : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ d) {z : ℂ} (hz : ‖z‖ = 1) :
    (p.conjReverse d).eval z = z ^ d * starRingEnd ℂ (p.eval z) :=
  eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)) hz

/-- On `‖z‖ = 1`, `‖(p.conjReverse d).eval z‖ = ‖p.eval z‖` whenever `p.natDegree ≤ d`. -/
theorem norm_eval_conjReverse_of_natDegree_le_of_norm_eq_one {d : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ d) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse d).eval z‖ = ‖p.eval z‖ :=
  norm_eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)) hz

/-- On `Metric.sphere (0 : ℂ) 1`, `‖(p.conjReverse d).eval z‖ = ‖p.eval z‖` whenever
`p.natDegree ≤ d`. -/
theorem norm_eval_conjReverse_eq_on_sphere {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(p.conjReverse d).eval z‖ = ‖p.eval z‖ :=
  norm_eval_conjReverse_of_natDegree_le_of_norm_eq_one hdeg (mem_sphere_zero_iff_norm.mp hz)

/-- Whenever `p.natDegree ≤ d`, `p.conjReverse d` coincides with the degree-`d` algebraic
reflection of the coefficientwise complex conjugate `p.map (starRingEnd ℂ)`. -/
theorem conjReverse_eq_reflect_map_conj {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d) :
    p.conjReverse d = (p.map (starRingEnd ℂ)).reflect d := by
  ext j
  rw [coeff_conjReverse, coeff_reflect, coeff_map]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, revAt_le hj]
  · have hlt : d < j := Nat.lt_of_not_le hj
    rw [ite_eq_right hj, revAt_eq_self_of_lt hlt,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), map_zero]

/-- **Open-unit-disk root-count duality**: if `p ≠ 0`, `p.natDegree ≤ d`, and `p` does not vanish
on `Metric.sphere (0 : ℂ) 1`, then the open-unit-disk root multiplicities of `p` and
`p.conjReverse d` sum to `d`. -/
theorem card_roots_lt_one_conjReverse_add_card_roots_lt_one {d : ℕ} {p : ℂ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ d) (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, p.eval z ≠ 0) :
    (p.roots.filter fun z ↦ ‖z‖ < 1).card +
      ((p.conjReverse d).roots.filter fun z ↦ ‖z‖ < 1).card = d := by
  classical
  set q := p.conjReverse d
  set pConj := p.map (starRingEnd ℂ)
  have hq_eq : q = pConj.reflect d := conjReverse_eq_reflect_map_conj hdeg
  have hpConj_ne : pConj ≠ 0 :=
    (Polynomial.map_eq_zero_iff (RingHom.injective (starRingEnd ℂ))).not.mpr hp
  have hpConj_deg : pConj.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ)) _
  have hq_split : (q.roots.filter fun w ↦ ‖w‖ < 1).card =
      (q.roots.filter fun w ↦ w = 0).card + (q.roots.filter fun w ↦ w ≠ 0 ∧ ‖w‖ < 1).card := by
    have hadd := congrArg Multiset.card
      (Multiset.filter_add_not (fun w : ℂ ↦ w = 0) (q.roots.filter fun w ↦ ‖w‖ < 1))
    rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at hadd
    have h0 : (q.roots.filter fun w ↦ w = 0 ∧ ‖w‖ < 1) = q.roots.filter fun w ↦ w = 0 :=
      Multiset.filter_congr fun w _ ↦ ⟨And.left, fun hw ↦ ⟨hw, by simp [hw]⟩⟩
    rwa [h0, eq_comm] at hadd
  have hq_zero : (q.roots.filter fun w ↦ w = 0).card = d - p.natDegree := by
    have hfeq : (q.roots.filter fun w ↦ w = 0) = q.roots.filter (Eq (0 : ℂ)) :=
      Multiset.filter_congr fun _ _ ↦ eq_comm
    rw [hfeq, Multiset.filter_eq, Multiset.card_replicate, count_roots, hq_eq,
      rootMultiplicity_reflect_zero _ hpConj_ne (hpConj_deg.le.trans hdeg), hpConj_deg]
  let f : ℂ → ℂ := fun z ↦ (starRingEnd ℂ z)⁻¹
  have hf_invol : Function.Involutive f := fun z ↦ by simp [f]
  have hf_map : (p.roots.filter fun z ↦ 1 < ‖z‖).map f =
      q.roots.filter fun w ↦ w ≠ 0 ∧ ‖w‖ < 1 := by
    ext w
    have hcnt : ((p.roots.filter fun z ↦ 1 < ‖z‖).map f).count w =
        (p.roots.filter fun z ↦ 1 < ‖z‖).count (f w) := by
      conv_lhs => rw [← hf_invol w]
      exact Multiset.count_map_eq_count' f _ hf_invol.injective (f w)
    rw [hcnt, Multiset.count_filter, Multiset.count_filter]
    by_cases hw0 : w = 0
    · simp [hw0, f]
    · have hnorm : 1 < ‖f w‖ ↔ ‖w‖ < 1 := by
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        rw [show ‖f w‖ = ‖w‖⁻¹ by simp [f], one_lt_inv₀ hw_pos]
      have hmult : p.rootMultiplicity (f w) = q.rootMultiplicity w := by
        rw [hq_eq, rootMultiplicity_reflect_eq_inv _ (hpConj_deg.le.trans hdeg) hw0]
        simpa [pConj, f] using eq_rootMultiplicity_map (RingHom.injective (starRingEnd ℂ)) (f w)
      simp only [hw0, ne_eq, not_false_eq_true, true_and, hnorm, count_roots, hmult]
  have hq_nz : (q.roots.filter fun w ↦ w ≠ 0 ∧ ‖w‖ < 1).card =
      (p.roots.filter fun z ↦ 1 < ‖z‖).card := by
    rw [← hf_map, Multiset.card_map]
  have hp_split : (p.roots.filter fun z ↦ ‖z‖ < 1).card +
      (p.roots.filter fun z ↦ 1 < ‖z‖).card = p.natDegree := by
    have hadd := congrArg Multiset.card
      (Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ < 1) p.roots)
    rw [Multiset.card_add, IsAlgClosed.card_roots_eq_natDegree] at hadd
    have hgt : (p.roots.filter fun z ↦ ¬ ‖z‖ < 1) = p.roots.filter fun z ↦ 1 < ‖z‖ := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      have hne1 : ‖z‖ ≠ 1 := fun h1 ↦
        hsphere z (mem_sphere_zero_iff_norm.mpr h1) ((mem_roots hp).mp hz)
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne1.symm, fun h ↦ not_lt.mpr h.le⟩
    rw [hgt] at hadd
    exact hadd
  rw [hq_split, hq_zero, hq_nz]
  omega

end ConjReverseDuality

/-! ### Schur–Cohn Contraction and Expansion Steps on the Unit Disk -/

section SchurCohnSteps

noncomputable section

/-- The degree-`d` Schur–Cohn transform of `p : ℂ[X]`:
$T_d p(X) = \overline{p_0}\, p(X) - p_d\, p^{*,d}(X)$. -/
def schurCohnTransform (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C (starRingEnd ℂ (p.coeff 0)) * p - C (p.coeff d) * p.conjReverse d

/-- Definitional unfolding of `Polynomial.schurCohnTransform`. -/
theorem schurCohnTransform_def (d : ℕ) (p : ℂ[X]) :
    schurCohnTransform d p = C (starRingEnd ℂ (p.coeff 0)) * p - C (p.coeff d) * p.conjReverse d :=
  rfl

/-- Coefficient formula for `Polynomial.schurCohnTransform`. -/
@[simp, grind =] theorem coeff_schurCohnTransform (d : ℕ) (p : ℂ[X]) (k : ℕ) :
    (schurCohnTransform d p).coeff k =
      starRingEnd ℂ (p.coeff 0) * p.coeff k - p.coeff d * (p.conjReverse d).coeff k := by
  simp [schurCohnTransform_def]

/-- Evaluation formula for `Polynomial.schurCohnTransform`. -/
@[simp, grind =] theorem eval_schurCohnTransform (d : ℕ) (p : ℂ[X]) (z : ℂ) :
    (schurCohnTransform d p).eval z =
      starRingEnd ℂ (p.coeff 0) * p.eval z - p.coeff d * (p.conjReverse d).eval z := by
  simp [schurCohnTransform_def]

/-- Applying `schurCohnTransform d` to `p.conjReverse d` produces the dual expansion polynomial
`C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p` whenever
`p.natDegree ≤ d`. -/
theorem schurCohnTransform_conjReverse {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d) :
    schurCohnTransform d (p.conjReverse d) =
      C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p := by
  have hcr : ∀ j > d, p.coeff j = 0 := fun _ hj ↦ coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  rw [schurCohnTransform_def, coeff_conjReverse, ite_eq_left (Nat.zero_le d), Nat.sub_zero,
    Complex.conj_conj, coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self,
    conjReverse_conjReverse hcr]

/-- For `1 ≤ d` and `p.natDegree ≤ d`, the Schur–Cohn transform `schurCohnTransform d p` has degree
at most `d - 1`. -/
theorem natDegree_schurCohnTransform_le {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d) (hd : 1 ≤ d) :
    (schurCohnTransform d p).natDegree ≤ d - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_schurCohnTransform]
  rcases eq_or_lt_of_le (show d ≤ k by omega) with rfl | hgt
  · rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt), coeff_conjReverse_eq_zero_of_gt hgt,
      mul_zero, mul_zero, sub_zero]

/-- Under the contraction condition `‖p.coeff d‖ < ‖p.coeff 0‖`, `schurCohnTransform d p` has
nonzero constant term and is therefore nonzero. -/
theorem schurCohnTransform_ne_zero_of_norm_lt {d : ℕ} {p : ℂ[X]}
    (hlt : ‖p.coeff d‖ < ‖p.coeff 0‖) : schurCohnTransform d p ≠ 0 := by
  intro h0
  have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 0) h0
  rw [coeff_schurCohnTransform, coeff_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le d),
    Nat.sub_zero, mul_comm (starRingEnd ℂ (p.coeff 0)), Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sub_eq_zero] at hc
  have hre : ‖p.coeff 0‖ ^ 2 = ‖p.coeff d‖ ^ 2 := by exact_mod_cast hc
  have hle : ‖p.coeff 0‖ ≤ ‖p.coeff d‖ := by
    nlinarith [norm_nonneg (p.coeff 0), norm_nonneg (p.coeff d)]
  exact hlt.not_ge hle

/-- Unit-circle zero-freeness transfers from `schurCohnTransform d p` back to `p` whenever
`p.natDegree ≤ d`. -/
theorem eval_ne_zero_sphere_of_schurCohnTransform {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (schurCohnTransform d p).eval z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : p.eval z ≠ 0 := by
  intro hpz
  apply hsphere z hz
  rw [eval_schurCohnTransform, eval_conjReverse_of_natDegree_le_of_norm_eq_one hdeg
    (mem_sphere_zero_iff_norm.mp hz), hpz]
  simp

/-- **Schur–Cohn contraction step**: if `p.natDegree ≤ d`, `‖p.coeff d‖ < ‖p.coeff 0‖`, and
`schurCohnTransform d p` has no roots on `Metric.sphere (0 : ℂ) 1`, then `p` and
`schurCohnTransform d p` have the same number of complex roots (counted with multiplicity) in
`{‖z‖ < 1}`. -/
theorem card_roots_lt_one_eq_schurCohnTransform {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d)
    (hlt : ‖p.coeff d‖ < ‖p.coeff 0‖)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (schurCohnTransform d p).eval z ≠ 0) :
    (p.roots.filter fun z ↦ ‖z‖ < 1).card =
      ((schurCohnTransform d p).roots.filter fun z ↦ ‖z‖ < 1).card := by
  let a0bar : ℂ := starRingEnd ℂ (p.coeff 0)
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0; simp [h0] at hlt; exact hlt.not_ge (norm_nonneg _)
  have ha0bar : a0bar ≠ 0 := by simpa [a0bar] using hc0
  have hp0 : p ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hmul_ne : C a0bar * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha0bar) hp0
  have hst_ne : schurCohnTransform d p ≠ 0 := schurCohnTransform_ne_zero_of_norm_lt hlt
  let f : ℂ → ℂ := fun z ↦ (C a0bar * p).eval z
  let g : ℂ → ℂ := fun z ↦ (schurCohnTransform d p).eval z
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall 0 1) :=
    (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) :=
    (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hrouche_bd : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z - g z‖ < ‖f z‖ := by
    intro z hz
    have hpz_pos : 0 < ‖p.eval z‖ :=
      norm_pos_iff.mpr (eval_ne_zero_sphere_of_schurCohnTransform hdeg hsphere hz)
    have hfg : f z - g z = p.coeff d * (p.conjReverse d).eval z := by
      simp [f, g, a0bar]
    rw [hfg, norm_mul, norm_eval_conjReverse_eq_on_sphere hdeg hz]
    simpa [f, a0bar, norm_mul] using mul_lt_mul_of_pos_right hlt hpz_pos
  have hrouche := TauCeti.rouche hf_an hg_an hrouche_bd
  have hleft : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt f z) =
      (p.roots.filter fun z ↦ ‖z‖ < 1).card := by
    simpa [f, dist_zero_right, roots_C_mul _ ha0bar] using
      finsum_analyticOrderNatAt_eval_ball hmul_ne 0 1
  have hright : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt g z) =
      ((schurCohnTransform d p).roots.filter fun z ↦ ‖z‖ < 1).card := by
    simpa [g, dist_zero_right] using finsum_analyticOrderNatAt_eval_ball hst_ne 0 1
  rw [← hleft, ← hright]
  exact hrouche

/-- For `1 ≤ d` and `p.natDegree ≤ d`, the expansion transform
`C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p` has degree at most
`d - 1`. -/
theorem natDegree_schurCohnTransform_conjReverse_le {d : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ d) (hd : 1 ≤ d) :
    (C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p).natDegree ≤ d - 1 := by
  rw [← schurCohnTransform_conjReverse hdeg]
  exact natDegree_schurCohnTransform_le (natDegree_conjReverse_le d p) hd

/-- Unit-circle zero-freeness transfers from the expansion transform back to `p` whenever
`p.natDegree ≤ d`. -/
theorem eval_ne_zero_sphere_of_schurCohnTransform_conjReverse {d : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ d)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      (C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p).eval z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : p.eval z ≠ 0 := by
  rw [← schurCohnTransform_conjReverse hdeg] at hsphere
  have hcr := eval_ne_zero_sphere_of_schurCohnTransform (natDegree_conjReverse_le d p) hsphere hz
  intro hpz
  apply hcr
  rw [← norm_eq_zero, norm_eval_conjReverse_eq_on_sphere hdeg hz, hpz, norm_zero]

/-- **Schur–Cohn expansion step**: if `p.natDegree ≤ d`, `‖p.coeff 0‖ < ‖p.coeff d‖`, and
`p₁* := C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p` has no roots on
`Metric.sphere (0 : ℂ) 1`, then the number of complex roots of `p` in `{‖z‖ < 1}` equals
`d - (p₁*.roots.filter fun z ↦ ‖z‖ < 1).card`. -/
theorem card_roots_lt_one_eq_sub_schurCohnTransform_conjReverse {d : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ d) (hlt : ‖p.coeff 0‖ < ‖p.coeff d‖)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      (C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p).eval z ≠ 0) :
    (p.roots.filter fun z ↦ ‖z‖ < 1).card =
      d - ((C (p.coeff d) * p.conjReverse d - C (starRingEnd ℂ (p.coeff 0)) * p).roots.filter
        fun z ↦ ‖z‖ < 1).card := by
  have hcd : p.coeff d ≠ 0 := by
    intro hd0; simp [hd0] at hlt; exact hlt.not_ge (norm_nonneg _)
  have hp0 : p ≠ 0 := fun h ↦ hcd (by simp [h])
  have hlt_q : ‖(p.conjReverse d).coeff d‖ < ‖(p.conjReverse d).coeff 0‖ := by
    simpa [coeff_conjReverse] using hlt
  have hsphere_q : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      (schurCohnTransform d (p.conjReverse d)).eval z ≠ 0 := by
    simpa [schurCohnTransform_conjReverse hdeg] using hsphere
  have hsphere_p : ∀ z ∈ Metric.sphere (0 : ℂ) 1, p.eval z ≠ 0 :=
    fun z hz ↦ eval_ne_zero_sphere_of_schurCohnTransform_conjReverse hdeg hsphere hz
  have hdual := card_roots_lt_one_conjReverse_add_card_roots_lt_one hp0 hdeg hsphere_p
  have hcon :=
    card_roots_lt_one_eq_schurCohnTransform (natDegree_conjReverse_le d p) hlt_q hsphere_q
  rw [schurCohnTransform_conjReverse hdeg] at hcon
  omega

end

end SchurCohnSteps

/-! ### Computable Rational Schur–Cohn Certifier, Soundness, and Witnesses -/

section RationalCertifier

/-- Computable Schur–Cohn root counter on a rational coefficient list `[a₀, …, a_d]` of formal
degree `d`, counting roots in `{z ∈ ℂ : ‖z‖ < 1}` whenever all intermediate Schur–Cohn steps are
strictly contracting or strictly expanding. -/
def schurCohnListCount : ℕ → List ℚ → Option ℕ
  | 0, cs => if cs.getD 0 0 = 0 then none else some 0
  | d + 1, cs =>
    let a0 := cs.getD 0 0
    let ad := cs.getD (d + 1) 0
    if |ad| < |a0| then
      schurCohnListCount d
        ((List.range (d + 1)).map fun k ↦ a0 * cs.getD k 0 - ad * cs.getD (d + 1 - k) 0)
    else if |a0| < |ad| then
      (schurCohnListCount d
        ((List.range (d + 1)).map fun k ↦ ad * cs.getD (d + 1 - k) 0 - a0 * cs.getD k 0)).map
        (d + 1 - ·)
    else none

/-- Definitional unfolding of `Polynomial.schurCohnListCount` at degree `0`. -/
@[simp, grind =] theorem schurCohnListCount_zero (cs : List ℚ) :
    schurCohnListCount 0 cs = if cs.getD 0 0 = 0 then none else some 0 := rfl

/-- Definitional unfolding of `Polynomial.schurCohnListCount` at degree `d + 1`. -/
theorem schurCohnListCount_succ (d : ℕ) (cs : List ℚ) :
    schurCohnListCount (d + 1) cs =
      let a0 := cs.getD 0 0
      let ad := cs.getD (d + 1) 0
      if |ad| < |a0| then
        schurCohnListCount d
          ((List.range (d + 1)).map fun k ↦ a0 * cs.getD k 0 - ad * cs.getD (d + 1 - k) 0)
      else if |a0| < |ad| then
        (schurCohnListCount d
          ((List.range (d + 1)).map fun k ↦ ad * cs.getD (d + 1 - k) 0 - a0 * cs.getD k 0)).map
          (d + 1 - ·)
      else none := rfl

noncomputable section

/-- Schur–Cohn open-unit-disk root-count certifier on `ℚ[X]` at formal degree `d`. -/
def schurCohnUnitCount : ℕ → ℚ[X] → Option ℕ
  | 0, p => if p.coeff 0 = 0 then none else some 0
  | d + 1, p =>
    if |p.coeff (d + 1)| < |p.coeff 0| then
      schurCohnUnitCount d (C (p.coeff 0) * p - C (p.coeff (d + 1)) * p.reflect (d + 1))
    else if |p.coeff 0| < |p.coeff (d + 1)| then
      (schurCohnUnitCount d (C (p.coeff (d + 1)) * p.reflect (d + 1) - C (p.coeff 0) * p)).map
        (d + 1 - ·)
    else none

/-- Base case `d = 0` for `Polynomial.schurCohnUnitCount`. -/
@[simp, grind =] theorem schurCohnUnitCount_zero (p : ℚ[X]) :
    schurCohnUnitCount 0 p = if p.coeff 0 = 0 then none else some 0 := rfl

/-- Recursive step `d + 1` for `Polynomial.schurCohnUnitCount`. -/
theorem schurCohnUnitCount_succ (d : ℕ) (p : ℚ[X]) :
    schurCohnUnitCount (d + 1) p =
      if |p.coeff (d + 1)| < |p.coeff 0| then
        schurCohnUnitCount d (C (p.coeff 0) * p - C (p.coeff (d + 1)) * p.reflect (d + 1))
      else if |p.coeff 0| < |p.coeff (d + 1)| then
        (schurCohnUnitCount d (C (p.coeff (d + 1)) * p.reflect (d + 1) - C (p.coeff 0) * p)).map
          (d + 1 - ·)
      else none := rfl

/-- Rational Schur–Cohn certifier counting complex roots of `p : ℚ[X]` strictly inside the open
disk `{z ∈ ℂ : ‖z‖ < r}` for `r > 0`. -/
def schurCohnRootCount (p : ℚ[X]) (r : ℚ) : Option ℕ :=
  if 0 < r then schurCohnUnitCount p.natDegree (p.comp (C r * X)) else none

/-- Definitional unfolding of `Polynomial.schurCohnRootCount`. -/
theorem schurCohnRootCount_def (p : ℚ[X]) (r : ℚ) :
    schurCohnRootCount p r =
      if 0 < r then schurCohnUnitCount p.natDegree (p.comp (C r * X)) else none := rfl

/-- For `r ≤ 0`, `Polynomial.schurCohnRootCount p r` returns `none`. -/
@[simp, grind =] theorem schurCohnRootCount_of_nonpos (p : ℚ[X]) {r : ℚ} (hr : r ≤ 0) :
    schurCohnRootCount p r = none := by
  simp [schurCohnRootCount_def, not_lt.mpr hr]

private lemma getD_map_range {n k : ℕ} (hk : k < n) (f : ℕ → ℚ) :
    ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private lemma schurCohnUnitCount_eq_schurCohnListCount_aux :
    ∀ (d : ℕ) (p : ℚ[X]) (cs : List ℚ), (∀ k ≤ d, cs.getD k 0 = p.coeff k) →
      schurCohnUnitCount d p = schurCohnListCount d cs
  | 0, p, cs, hcs => by
    rw [schurCohnUnitCount_zero, schurCohnListCount_zero, hcs 0 le_rfl]
  | d + 1, p, cs, hcs => by
    rw [schurCohnUnitCount_succ, schurCohnListCount_succ]
    have h0 : cs.getD 0 0 = p.coeff 0 := hcs 0 (Nat.zero_le _)
    have hd : cs.getD (d + 1) 0 = p.coeff (d + 1) := hcs (d + 1) le_rfl
    dsimp only
    rw [h0, hd]
    split_ifs with hlt hgt
    · refine schurCohnUnitCount_eq_schurCohnListCount_aux d _ _ fun k hk ↦ ?_
      rw [getD_map_range (Nat.lt_succ_of_le hk), hcs k (by omega), hcs (d + 1 - k) (by omega),
        coeff_sub, coeff_C_mul, coeff_C_mul, coeff_reflect, revAt_le (by omega)]
    · refine congrArg (Option.map (d + 1 - ·))
        (schurCohnUnitCount_eq_schurCohnListCount_aux d _ _ fun k hk ↦ ?_)
      rw [getD_map_range (Nat.lt_succ_of_le hk), hcs k (by omega), hcs (d + 1 - k) (by omega),
        coeff_sub, coeff_C_mul, coeff_C_mul, coeff_reflect, revAt_le (by omega)]
    · rfl

/-- Exact equality between `Polynomial.schurCohnUnitCount` and the computable coefficient-list
certifier `Polynomial.schurCohnListCount`. -/
theorem schurCohnUnitCount_eq_schurCohnListCount (d : ℕ) (p : ℚ[X]) :
    schurCohnUnitCount d p =
      schurCohnListCount d ((List.range (d + 1)).map fun k ↦ p.coeff k) :=
  schurCohnUnitCount_eq_schurCohnListCount_aux d p _ fun _ hk ↦
    getD_map_range (Nat.lt_succ_of_le hk) _

private lemma coeff_comp_C_mul_X_rat (p : ℚ[X]) (r : ℚ) (k : ℕ) :
    (p.comp (C r * X)).coeff k = p.coeff k * r ^ k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    rcases eq_or_ne m k with rfl | hmk <;> simp_all [ne_comm]

/-- For `0 < r`, `Polynomial.schurCohnRootCount p r` reduces to `Polynomial.schurCohnListCount` on
the scaled coefficient list `[p.coeff 0, p.coeff 1 * r, …, p.coeff d * r^d]`. -/
theorem schurCohnRootCount_eq_schurCohnListCount (p : ℚ[X]) {r : ℚ} (hr : 0 < r) :
    schurCohnRootCount p r =
      schurCohnListCount p.natDegree
        ((List.range (p.natDegree + 1)).map fun k ↦ p.coeff k * r ^ k) := by
  rw [schurCohnRootCount_def, ite_eq_left hr, schurCohnUnitCount_eq_schurCohnListCount]
  congr 2; ext k
  exact coeff_comp_C_mul_X_rat p r k

private lemma map_rat_reflect_eq_conjReverse {d : ℕ} {p : ℚ[X]} (hdeg : p.natDegree ≤ d) :
    (p.reflect d).map (algebraMap ℚ ℂ) = (p.map (algebraMap ℚ ℂ)).conjReverse d := by
  rw [← reflect_map, conjReverse_eq_reflect_map_conj (natDegree_map_le.trans hdeg)]
  congr 1; ext k
  simp [coeff_map]

private lemma norm_algebraMap_rat_complex (q : ℚ) :
    ‖algebraMap ℚ ℂ q‖ = ((|q| : ℚ) : ℝ) := by
  rw [show algebraMap ℚ ℂ q = (((q : ℚ) : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs]
  norm_cast

/-- **Unit-disk soundness of `Polynomial.schurCohnUnitCount`**: if `p.natDegree ≤ d` and
`schurCohnUnitCount d p = some k`, then `p` has no roots on `Metric.sphere (0 : ℂ) 1` and
`p.map (algebraMap ℚ ℂ)` has exactly `k` roots in `{z ∈ ℂ : ‖z‖ < 1}`. -/
theorem schurCohnUnitCount_eq_some :
    ∀ (d : ℕ) {p : ℚ[X]} {k : ℕ}, p.natDegree ≤ d →
      schurCohnUnitCount d p = some k →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, (p.map (algebraMap ℚ ℂ)).eval z ≠ 0) ∧
        ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < 1).card = k
  | 0, p, k, hdeg, hres => by
    rw [schurCohnUnitCount_zero] at hres
    split_ifs at hres with h0
    have hk : k = 0 := by simpa using hres.symm
    subst hk
    have hP_eq : p.map (algebraMap ℚ ℂ) = C (algebraMap ℚ ℂ (p.coeff 0)) := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), Polynomial.map_C]
    have hc0 : algebraMap ℚ ℂ (p.coeff 0) ≠ 0 := by simpa using h0
    refine ⟨fun z _ ↦ by simpa [hP_eq] using hc0, by simp [hP_eq]⟩
  | d + 1, p, k, hdeg, hres => by
    set P := p.map (algebraMap ℚ ℂ)
    have hP_deg : P.natDegree ≤ d + 1 := natDegree_map_le.trans hdeg
    have hnorm : ∀ j : ℕ, ‖P.coeff j‖ = ((|p.coeff j| : ℚ) : ℝ) := fun j ↦ by
      rw [coeff_map, norm_algebraMap_rat_complex]
    have hstar0 : starRingEnd ℂ (algebraMap ℚ ℂ (p.coeff 0)) = algebraMap ℚ ℂ (p.coeff 0) :=
      Complex.conj_ofReal _
    rw [schurCohnUnitCount_succ] at hres
    split_ifs at hres with hlt hgt
    · set p₁ := C (p.coeff 0) * p - C (p.coeff (d + 1)) * p.reflect (d + 1)
      have hP₁ : p₁.map (algebraMap ℚ ℂ) = schurCohnTransform (d + 1) P := by
        simp only [p₁, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
          map_rat_reflect_eq_conjReverse hdeg, schurCohnTransform_def, P, coeff_map, hstar0]
      have hdeg₁ : p₁.natDegree ≤ d := by
        have hP₁_deg : (p₁.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
          rw [hP₁]; exact natDegree_schurCohnTransform_le hP_deg (by omega)
        rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at hP₁_deg
      obtain ⟨hsphere₁, hcard₁⟩ := schurCohnUnitCount_eq_some d hdeg₁ hres
      rw [hP₁] at hsphere₁ hcard₁
      have hlt_C : ‖P.coeff (d + 1)‖ < ‖P.coeff 0‖ := by
        rw [hnorm (d + 1), hnorm 0]; exact_mod_cast hlt
      refine ⟨fun z hz ↦ eval_ne_zero_sphere_of_schurCohnTransform hP_deg hsphere₁ hz, ?_⟩
      rw [card_roots_lt_one_eq_schurCohnTransform hP_deg hlt_C hsphere₁, hcard₁]
    · set p₁s := C (p.coeff (d + 1)) * p.reflect (d + 1) - C (p.coeff 0) * p
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hres
      have hP₁s : p₁s.map (algebraMap ℚ ℂ) =
          C (P.coeff (d + 1)) * P.conjReverse (d + 1) - C (starRingEnd ℂ (P.coeff 0)) * P := by
        simp only [p₁s, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
          map_rat_reflect_eq_conjReverse hdeg, P, coeff_map, hstar0]
      have hdeg₁s : p₁s.natDegree ≤ d := by
        have hP₁s_deg : (p₁s.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
          rw [hP₁s]; exact natDegree_schurCohnTransform_conjReverse_le hP_deg (by omega)
        rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at hP₁s_deg
      obtain ⟨hsphere₁s, hcard₁s⟩ := schurCohnUnitCount_eq_some d hdeg₁s hm
      rw [hP₁s] at hsphere₁s hcard₁s
      have hgt_C : ‖P.coeff 0‖ < ‖P.coeff (d + 1)‖ := by
        rw [hnorm 0, hnorm (d + 1)]; exact_mod_cast hgt
      refine ⟨fun z hz ↦ eval_ne_zero_sphere_of_schurCohnTransform_conjReverse hP_deg hsphere₁s hz,
        ?_⟩
      rw [card_roots_lt_one_eq_sub_schurCohnTransform_conjReverse hP_deg hgt_C hsphere₁s, hcard₁s]

private lemma roots_comp_C_mul_X {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (P.comp (C c * X)).roots = P.roots.map fun z ↦ z / c := by
  classical
  ext w
  rw [count_roots]
  have hdiv : Function.Injective (fun z : ℂ ↦ z / c) := fun z₁ z₂ h ↦ by
    simpa [div_mul_cancel₀ _ hc] using congrArg (· * c) h
  have hcw : (c * w) / c = w := by field_simp [hc]
  conv_rhs => rw [← hcw, Multiset.count_map_eq_count' (fun z : ℂ ↦ z / c) P.roots hdiv (c * w),
    count_roots]
  have hid : (P.comp (C c * X)).comp (C c⁻¹ * X) = P := by
    simp [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc]
  have hdvd : ∀ (R : ℂ[X]) (u a : ℂ) (n : ℕ),
      (X - C (u * a)) ^ n ∣ R → (X - C a) ^ n ∣ R.comp (C u * X) := by
    rintro R u a n ⟨H, hH⟩
    have hcomp := congrArg (fun T : ℂ[X] ↦ T.comp (C u * X)) hH
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp,
      show C u * X - C (u * a) = C u * (X - C a) by rw [mul_sub, ← C_mul],
      mul_pow, ← C_pow] at hcomp
    exact ⟨C (u ^ n) * H.comp (C u * X), by rw [hcomp]; ring⟩
  refine le_antisymm ?_ ?_
  · by_cases hP0 : P = 0; · simp [hP0]
    rw [le_rootMultiplicity_iff hP0]
    conv_rhs => rw [← hid]
    refine hdvd _ c⁻¹ (c * w) _ ?_
    simpa [inv_mul_cancel_left₀ hc] using pow_rootMultiplicity_dvd (P.comp (C c * X)) w
  · by_cases hQ0 : P.comp (C c * X) = 0
    · have hP0 : P = 0 := by rw [← hid, hQ0, zero_comp]
      simp [hP0]
    rw [le_rootMultiplicity_iff hQ0]
    exact hdvd P c w _ (pow_rootMultiplicity_dvd P (c * w))

/-- **Soundness of `Polynomial.schurCohnRootCount`**: if `schurCohnRootCount p r = some k`, then
`0 < r`, `p` has no complex roots on the circle `‖z‖ = r`, and `p.map (algebraMap ℚ ℂ)` has
exactly `k` complex roots (counted with multiplicity) in the open disk `‖z‖ < r`. -/
theorem schurCohnRootCount_eq_some {p : ℚ[X]} {r : ℚ} {k : ℕ}
    (hres : schurCohnRootCount p r = some k) :
    0 < r ∧ (∀ z : ℂ, ‖z‖ = (r : ℝ) → aeval z p ≠ 0) ∧
      ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < (r : ℝ)).card = k := by
  rw [schurCohnRootCount_def] at hres
  split_ifs at hres with hr
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_C : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set q := p.comp (C r * X)
  have hdeg_lin : (C r * X).natDegree ≤ 1 :=
    (natDegree_mul_le (p := C r) (q := X)).trans (by simp)
  have hdeg : q.natDegree ≤ p.natDegree := by
    simpa [q] using natDegree_comp_le.trans (Nat.mul_le_mul_left p.natDegree hdeg_lin)
  obtain ⟨hsphere, hcard⟩ := schurCohnUnitCount_eq_some p.natDegree hdeg hres
  have hmap_q : q.map (algebraMap ℚ ℂ) = (p.map (algebraMap ℚ ℂ)).comp (C (r : ℂ) * X) := by
    simp [q, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C]
  refine ⟨hr, fun z hz h0 ↦ ?_, ?_⟩
  · have hnorm_div : ‖z / (r : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_ratCast, abs_of_pos hr_real, hz, div_self hr_real.ne']
    apply hsphere (z / (r : ℂ)) (mem_sphere_zero_iff_norm.mpr hnorm_div)
    rw [hmap_q, eval_comp, eval_mul, eval_C, eval_X, mul_div_cancel₀ _ hr_C,
      ← eval_map_algebraMap] at *
    exact h0
  · rw [hmap_q, roots_comp_C_mul_X hr_C, Multiset.filter_map, Multiset.card_map] at hcard
    simp only [Function.comp_apply] at hcard
    have hcongr : ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z / (r : ℂ)‖ < 1) =
        (p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < (r : ℝ) := by
      refine Multiset.filter_congr fun z _ ↦ ?_
      rw [norm_div, Complex.norm_ratCast, abs_of_pos hr_real, div_lt_one hr_real]
    rwa [hcongr] at hcard

private lemma map_ne_zero_of_sphere_ne_zero {p : ℚ[X]} {r : ℚ} (hr : 0 < r)
    (hsphere : ∀ z : ℂ, ‖z‖ = (r : ℝ) → aeval z p ≠ 0) :
    p.map (algebraMap ℚ ℂ) ≠ 0 := fun h ↦ by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact hsphere (r : ℂ) (by simp [Complex.norm_ratCast, hr0.le])
    (by simp [← eval_map_algebraMap, h])

/-- If `schurCohnRootCount p r = some 0`, then `p` has no complex roots on the closed disk
`‖z‖ ≤ (r : ℝ)`. -/
theorem aeval_ne_zero_of_schurCohnRootCount_eq_some_zero {p : ℚ[X]} {r : ℚ}
    (hres : schurCohnRootCount p r = some 0) {z : ℂ} (hz : ‖z‖ ≤ (r : ℝ)) :
    aeval z p ≠ 0 := by
  obtain ⟨hr, hsphere, hcard⟩ := schurCohnRootCount_eq_some hres
  intro h0
  rcases eq_or_lt_of_le hz with heq | hlt
  · exact hsphere z heq h0
  · have hP0 := map_ne_zero_of_sphere_ne_zero hr hsphere
    have hmem : z ∈ (p.map (algebraMap ℚ ℂ)).roots.filter fun w ↦ ‖w‖ < (r : ℝ) :=
      Multiset.mem_filter.mpr ⟨(mem_roots hP0).mpr (by rwa [IsRoot.def, eval_map_algebraMap]), hlt⟩
    have hpos : 0 < ((p.map (algebraMap ℚ ℂ)).roots.filter fun w ↦ ‖w‖ < (r : ℝ)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩
    omega

/-- If `schurCohnRootCount p r = some k` with `0 < k`, then `p` admits a complex root in the open
disk `‖z‖ < (r : ℝ)`. -/
theorem exists_norm_lt_aeval_eq_zero_of_schurCohnRootCount_eq_some {p : ℚ[X]} {r : ℚ} {k : ℕ}
    (hres : schurCohnRootCount p r = some k) (hk : 0 < k) :
    ∃ z : ℂ, ‖z‖ < (r : ℝ) ∧ aeval z p = 0 := by
  obtain ⟨hr, hsphere, hcard⟩ := schurCohnRootCount_eq_some hres
  have hP0 := map_ne_zero_of_sphere_ne_zero hr hsphere
  have hpos : 0 < ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < (r : ℝ)).card := by omega
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hz_root, hz_lt⟩ := Multiset.mem_filter.mp hz
  exact ⟨z, hz_lt, by rwa [← eval_map_algebraMap, ← IsRoot.def, ← mem_roots hP0]⟩

end

/-! ### Concrete Degree-2 and Degree-4 Rational Witnesses -/

private lemma quadratic_natDegree {a b c : ℚ} (hc : c ≠ 0) :
    (C a + C b * X + C c * X ^ 2).natDegree = 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · simp [coeff_C, coeff_X, show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega, show k ≠ 2 by omega]
  · simp [hc]

private lemma quartic_natDegree :
    (C 5 + C 2 * X + C 11 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4 : ℚ[X]).natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · simp [coeff_C, coeff_X, show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
  · simp

private lemma schurCohnRootCount_quadratic_eval (a b c : ℚ) (hc : c ≠ 0) :
    schurCohnRootCount (C a + C b * X + C c * X ^ 2) 1 = schurCohnListCount 2 [a, b, c] := by
  rw [schurCohnRootCount_eq_schurCohnListCount _ one_pos, quadratic_natDegree hc]
  simp [List.range_succ, coeff_C, coeff_X]

private lemma schurCohnRootCount_quartic_eval {r : ℚ} (hr : 0 < r) :
    schurCohnRootCount (C 5 + C 2 * X + C 11 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4) r =
      schurCohnListCount 4 [5, 2 * r, 11 * r ^ 2, 4 * r ^ 3, 2 * r ^ 4] := by
  rw [schurCohnRootCount_eq_schurCohnListCount _ hr, quartic_natDegree]
  simp [List.range_succ, coeff_C, coeff_X]

/-- Non-vacuity witness (degree 2, contraction): $X^2 + 2X + 5$ has `0` roots in `‖z‖ ≤ 1`. -/
theorem schurCohnRootCount_quadratic_zero :
    let p : ℚ[X] := C 5 + C 2 * X + C 1 * X ^ 2
    schurCohnRootCount p 1 = some 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z p ≠ 0 := by
  intro p
  have hcount : schurCohnRootCount p 1 = some 0 := by
    rw [schurCohnRootCount_quadratic_eval 5 2 1 one_ne_zero]
    iterate 2 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, fun z hz ↦ by
    simpa using aeval_ne_zero_of_schurCohnRootCount_eq_some_zero hcount (by simpa using hz)⟩

/-- Non-vacuity witness (degree 2, mixed roots): $3X^2 - 7X + 2 = (3X - 1)(X - 2)$ has
`1` root in `‖z‖ < 1`. -/
theorem schurCohnRootCount_quadratic_one :
    let p : ℚ[X] := C 2 + C (-7) * X + C 3 * X ^ 2
    schurCohnRootCount p 1 = some 1 ∧
      ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < 1).card = 1 := by
  intro p
  have hcount : schurCohnRootCount p 1 = some 1 := by
    rw [schurCohnRootCount_quadratic_eval 2 (-7) 3 (by norm_num)]
    iterate 2 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, by simpa using (schurCohnRootCount_eq_some hcount).2.2⟩

/-- Non-vacuity witness (degree 2, expansion): $5X^2 + 2X + 1$ has `2` roots in `‖z‖ < 1`. -/
theorem schurCohnRootCount_quadratic_two :
    let p : ℚ[X] := C 1 + C 2 * X + C 5 * X ^ 2
    schurCohnRootCount p 1 = some 2 ∧
      ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < 1).card = 2 := by
  intro p
  have hcount : schurCohnRootCount p 1 = some 2 := by
    rw [schurCohnRootCount_quadratic_eval 1 2 5 (by norm_num)]
    iterate 2 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, by simpa using (schurCohnRootCount_eq_some hcount).2.2⟩

/-- Sharpness / failure witness (degree 2): $2X^2 - 5X + 2 = (2X - 1)(X - 2)$ has $|a_0| = |a_2|$,
so `schurCohnRootCount p 1 = none` despite having no roots on `‖z‖ = 1`. -/
theorem schurCohnRootCount_quadratic_none :
    schurCohnRootCount (C 2 + C (-5) * X + C 2 * X ^ 2) 1 = none := by
  rw [schurCohnRootCount_quadratic_eval 2 (-5) 2 (by norm_num), schurCohnListCount_succ]
  norm_num

/-- Non-vacuity witness (degree 4, unit circle): $(2X^2 + 1)(X^2 + 2X + 5) =
2X^4 + 4X^3 + 11X^2 + 2X + 5$ has `2` roots in `‖z‖ < 1` and none on `‖z‖ = 1`. -/
theorem schurCohnRootCount_quartic_two :
    let p : ℚ[X] := C 5 + C 2 * X + C 11 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4
    schurCohnRootCount p 1 = some 2 ∧ (∃ z : ℂ, ‖z‖ < 1 ∧ aeval z p = 0) := by
  intro p
  have hcount : schurCohnRootCount p 1 = some 2 := by
    rw [schurCohnRootCount_quartic_eval one_pos]; norm_num
    iterate 4 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, by
    simpa using exists_norm_lt_aeval_eq_zero_of_schurCohnRootCount_eq_some hcount (by decide)⟩

/-- Non-vacuity witness (degree 4, radius `1/2`): $2X^4 + 4X^3 + 11X^2 + 2X + 5$ has `0` roots
in `‖z‖ ≤ 1/2`. -/
theorem schurCohnRootCount_quartic_half_zero :
    let p : ℚ[X] := C 5 + C 2 * X + C 11 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4
    schurCohnRootCount p (1 / 2) = some 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → aeval z p ≠ 0 := by
  intro p
  have hcount : schurCohnRootCount p (1 / 2) = some 0 := by
    rw [schurCohnRootCount_quartic_eval (by norm_num)]; norm_num
    iterate 4 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, fun z hz ↦ by
    simpa using aeval_ne_zero_of_schurCohnRootCount_eq_some_zero hcount (by simpa using hz)⟩

/-- Non-vacuity witness (degree 4, radius `3`): $2X^4 + 4X^3 + 11X^2 + 2X + 5$ has `4` roots in
`‖z‖ < 3`. -/
theorem schurCohnRootCount_quartic_three_four :
    let p : ℚ[X] := C 5 + C 2 * X + C 11 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4
    schurCohnRootCount p 3 = some 4 ∧
      ((p.map (algebraMap ℚ ℂ)).roots.filter fun z ↦ ‖z‖ < (3 : ℝ)).card = 4 := by
  intro p
  have hcount : schurCohnRootCount p 3 = some 4 := by
    rw [schurCohnRootCount_quartic_eval (by norm_num)]; norm_num
    iterate 4 (rw [schurCohnListCount_succ]; simp only [List.range_succ]; norm_num)
  exact ⟨hcount, by simpa using (schurCohnRootCount_eq_some hcount).2.2⟩

end RationalCertifier

end Polynomial
