module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Exponential
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.LagrangeGridDual

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Multivariate Frequency Duals, High-Weight Truncation, and Sherstov Reweighting

This module provides the shared multivariate dual-polynomial machinery on bounded frequency grids
`Fin M → Fin (T + 1)`:

1. **Multivariate pure high degree (`mvPureHighDegree`)**: orthogonality to all multivariate
   polynomials `p : MvPolynomial (Fin M) ℝ` of total degree at most `D`, together with its
   monomial characterization and weak-duality refutation lemma.
2. **High-weight cancellation (`truncate_frequency_dual`)**: given a frequency dual `Φ₀` of pure
   high degree `D` with exponential tail decay above `W_max`, subtracts a linear combination of
   Minsky–Papert / Lagrange weight-canceling measures to obtain a dual `Φ` strictly supported on
   `{w | mvWeight w ≤ W_max}` preserving exact pure high degree `D` with exponentially small
   $\ell_1$ error.
3. **Sherstov reweighting polynomial (`sherstovWeightPoly`)**: nonnegativity, probability
   multilinearity, upper/lower bounds on constant inputs, pointwise exponential bound, and the
   general block-composed pure-high-degree theorem `mvPureHighDegree_sherstovReweight`.

## Main definitions

* `PaperLib.QueryComplexity.mvWeight`: total count `∑ r, (w r).1` of a frequency vector.
* `PaperLib.QueryComplexity.mvPureHighDegree`: orthogonality to `MvPolynomial`s of total degree
  at most `D`.
* `PaperLib.QueryComplexity.sherstovWeightPoly`: Sherstov's degree-`k` multilinear reweighting
  polynomial.

## Main results

* `PaperLib.QueryComplexity.mvDual_contradicts_mvApprox`: weak duality on the bounded simplex
  `{w | mvWeight w ≤ W_max}`.
* `PaperLib.QueryComplexity.truncate_frequency_dual`: exact pure-high-degree truncation to
  `mvWeight w ≤ W_max` with explicit $\ell_1$ error bound.
* `PaperLib.QueryComplexity.sherstovWeightPoly_spec`: nonnegativity, upper/lower constant-input
  bounds, and pointwise bound for `sherstovWeightPoly`.
* `PaperLib.QueryComplexity.mvPureHighDegree_sherstovReweight`: pure high degree of
  Sherstov-reweighted block-composed frequency duals.

## References

* [M. Bun, R. Kothari, J. Thaler, *The polynomial method strikes back: tight quantum query bounds
  via dual polynomials*, Theory of Computing 16 (2020), pp. 1–71;
  DOI: 10.4086/toc.2020.v016a010]
* [N. S. Mande, J. Thaler, S. Zhu, *Improved approximate degree bounds for $k$-distinctness*,
  TQC 2020, LIPIcs 158, pp. 2:1–2:22; DOI: 10.4230/LIPIcs.TQC.2020.2]
* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString MvPolynomial

namespace PaperLib.QueryComplexity

/-! ### Multivariate frequency weight and pure high degree -/

/-- Total count $\sum_r w_r$ of a bounded frequency vector `w : Fin M → Fin (T + 1)`. -/
def mvWeight {M T : ℕ} (w : Fin M → Fin (T + 1)) : ℕ :=
  ∑ r : Fin M, (w r).1

lemma mvWeight_eq_sum {M T : ℕ} (w : Fin M → Fin (T + 1)) :
    mvWeight w = ∑ r : Fin M, (w r).1 := by rfl

lemma mvWeight_le {M T : ℕ} (w : Fin M → Fin (T + 1)) : mvWeight w ≤ M * T := by
  calc mvWeight w = ∑ r : Fin M, (w r).1 := rfl
    _ ≤ ∑ _r : Fin M, T := Finset.sum_le_sum fun r _ => Nat.lt_succ_iff.mp (w r).2
    _ = M * T := by simp

/-- A real function `Φ` on `Fin M → Fin (T + 1)` has multivariate pure high degree `> D` when it
is orthogonal to every multivariate polynomial of total degree at most `D`. -/
def mvPureHighDegree {M T : ℕ} (Φ : (Fin M → Fin (T + 1)) → ℝ) (D : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin M) ℝ, p.totalDegree ≤ D →
    ∑ w : Fin M → Fin (T + 1), Φ w * MvPolynomial.eval (fun r => ((w r).1 : ℝ)) p = 0

lemma mvPureHighDegree_iff_monomial {M T D : ℕ} (Φ : (Fin M → Fin (T + 1)) → ℝ) :
    mvPureHighDegree Φ D ↔
      ∀ d : Fin M →₀ ℕ, (∑ r : Fin M, d r) ≤ D →
        ∑ w : Fin M → Fin (T + 1), Φ w * ∏ r : Fin M, ((w r).1 : ℝ) ^ (d r) = 0 := by
  constructor
  · intro h d hd
    have hdeg : (MvPolynomial.monomial d (1 : ℝ)).totalDegree ≤ D := by
      refine (MvPolynomial.totalDegree_monomial_le d (1 : ℝ)).trans ?_
      simpa [Finsupp.sum_fintype] using hd
    have h0 := h (MvPolynomial.monomial d (1 : ℝ)) hdeg
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · intro h p hp
    have hexp : ∀ w : Fin M → Fin (T + 1),
        MvPolynomial.eval (fun r => ((w r).1 : ℝ)) p =
          ∑ d ∈ p.support, p.coeff d * ∏ r : Fin M, ((w r).1 : ℝ) ^ (d r) := fun w =>
      MvPolynomial.eval_eq' (fun r => ((w r).1 : ℝ)) p
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hsum_le : (∑ r : Fin M, d r) ≤ D := by
      have h1 := (MvPolynomial.le_totalDegree hd).trans hp
      simpa [Finsupp.sum_fintype] using h1
    have hfac : ∑ w : Fin M → Fin (T + 1), Φ w * (p.coeff d * ∏ r : Fin M, ((w r).1 : ℝ) ^ (d r)) =
        p.coeff d * ∑ w : Fin M → Fin (T + 1), Φ w * ∏ r : Fin M, ((w r).1 : ℝ) ^ (d r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, h d hsum_le, mul_zero]

@[simp]
lemma mvPureHighDegree_zero {M T D : ℕ} :
    mvPureHighDegree (fun _ : Fin M → Fin (T + 1) => (0 : ℝ)) D := fun _ _ => by simp

lemma mvPureHighDegree_add {M T D : ℕ} {Φ₁ Φ₂ : (Fin M → Fin (T + 1)) → ℝ}
    (h₁ : mvPureHighDegree Φ₁ D) (h₂ : mvPureHighDegree Φ₂ D) :
    mvPureHighDegree (fun w => Φ₁ w + Φ₂ w) D := by
  intro p hp
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h₁ p hp, h₂ p hp, add_zero]

lemma mvPureHighDegree_sub {M T D : ℕ} {Φ₁ Φ₂ : (Fin M → Fin (T + 1)) → ℝ}
    (h₁ : mvPureHighDegree Φ₁ D) (h₂ : mvPureHighDegree Φ₂ D) :
    mvPureHighDegree (fun w => Φ₁ w - Φ₂ w) D := by
  intro p hp
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [h₁ p hp, h₂ p hp, sub_zero]

lemma mvPureHighDegree_smul {M T D : ℕ} {Φ : (Fin M → Fin (T + 1)) → ℝ} (c : ℝ)
    (h : mvPureHighDegree Φ D) : mvPureHighDegree (fun w => c * Φ w) D := by
  intro p hp
  have hfac : ∑ w, (c * Φ w) * MvPolynomial.eval (fun r => ((w r).1 : ℝ)) p =
      c * ∑ w, Φ w * MvPolynomial.eval (fun r => ((w r).1 : ℝ)) p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfac, h p hp, mul_zero]

lemma mvPureHighDegree_sum {ι : Type*} {M T D : ℕ} (s : Finset ι)
    (Φ : ι → (Fin M → Fin (T + 1)) → ℝ) (h : ∀ i ∈ s, mvPureHighDegree (Φ i) D) :
    mvPureHighDegree (fun w => ∑ i ∈ s, Φ i w) D := by
  intro p hp
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => h i hi p hp

lemma mvPureHighDegree_mono {M T D₁ D₂ : ℕ} {Φ : (Fin M → Fin (T + 1)) → ℝ}
    (h : mvPureHighDegree Φ D₂) (hd : D₁ ≤ D₂) : mvPureHighDegree Φ D₁ :=
  fun p hp => h p (hp.trans hd)

/-- Weak duality on the bounded simplex `{w | mvWeight w ≤ W_max}`: no total-degree-`≤ D`
polynomial can `ε`-approximate `F` on `mvWeight w ≤ W_max` if a dual supported on
`mvWeight w ≤ W_max` has pure high degree `> D` and correlation strictly exceeding `ε * ‖Φ‖₁`. -/
theorem mvDual_contradicts_mvApprox {M T D W_max : ℕ} {ε : ℝ}
    {Φ F : (Fin M → Fin (T + 1)) → ℝ} {Q : MvPolynomial (Fin M) ℝ}
    (hsupp : ∀ w, W_max < mvWeight w → Φ w = 0)
    (hphd : mvPureHighDegree Φ D)
    (hQ_deg : Q.totalDegree ≤ D)
    (hQ_approx : ∀ w, mvWeight w ≤ W_max →
      |MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q - F w| ≤ ε)
    (hcorr : ε * (∑ w, |Φ w|) < ∑ w, Φ w * F w) : False := by
  have h0 : ∑ w, Φ w * MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q = 0 := hphd Q hQ_deg
  have hle : ∑ w, Φ w * F w ≤ ε * ∑ w, |Φ w| := by
    have hdiff : ∑ w, Φ w * F w =
        ∑ w, Φ w * (F w - MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    rw [hdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : mvWeight w ≤ W_max
    · calc Φ w * (F w - MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q)
          ≤ |Φ w * (F w - MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q)| := le_abs_self _
        _ = |Φ w| * |MvPolynomial.eval (fun r => ((w r).1 : ℝ)) Q - F w| := by
            rw [abs_mul, abs_sub_comm]
        _ ≤ |Φ w| * ε := mul_le_mul_of_nonneg_left (hQ_approx w hw) (abs_nonneg _)
        _ = ε * |Φ w| := mul_comm _ _
    · have hzero : Φ w = 0 := hsupp w (Nat.lt_of_not_ge hw)
      simp [hzero]
  linarith

/-! ### High-weight cancellation on `Fin M → Fin (T + 1)` -/

/-- Item-level frequency subvector `subVec wStar a` induced by a Boolean subset `a` of the
`mvWeight wStar` items `(r, j)` with `j < (wStar r).1`. -/
private def subVec {M T : ℕ} (wStar : Fin M → Fin (T + 1))
    (a : (Σ r : Fin M, Fin (wStar r).1) → Bool) : Fin M → Fin (T + 1) :=
  fun r =>
    ⟨#{j : Fin (wStar r).1 | a ⟨r, j⟩ = true}, by
      have h1 : #{j : Fin (wStar r).1 | a ⟨r, j⟩ = true} ≤ (wStar r).1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ
          (Finset.univ.filter fun j : Fin (wStar r).1 => a ⟨r, j⟩ = true)
      exact Nat.lt_of_le_of_lt h1 (wStar r).2⟩

private lemma mvWeight_subVec {M T : ℕ} (wStar : Fin M → Fin (T + 1))
    (a : (Σ r : Fin M, Fin (wStar r).1) → Bool) :
    mvWeight (subVec wStar a) = weight a := by
  simp only [mvWeight, subVec, weight]
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_filter]

private lemma subVec_eq_self_of_weight_eq {M T : ℕ} (wStar : Fin M → Fin (T + 1))
    (a : (Σ r : Fin M, Fin (wStar r).1) → Bool) (ha : weight a = mvWeight wStar) :
    subVec wStar a = wStar := by
  have hcard : Fintype.card (Σ r : Fin M, Fin (wStar r).1) = mvWeight wStar := by
    simp [mvWeight, Fintype.card_sigma]
  have hfull : (Finset.univ.filter fun p : (Σ r : Fin M, Fin (wStar r).1) => a p = true) =
      Finset.univ :=
    Finset.eq_univ_of_card _ (ha.trans hcard.symm)
  have hall : ∀ p, a p = true := fun p => by
    have := Finset.ext_iff.mp hfull p; simpa using this
  funext r
  apply Fin.ext
  have hr : (Finset.univ.filter fun j : Fin (wStar r).1 => a ⟨r, j⟩ = true) = Finset.univ := by
    ext j; simp [hall ⟨r, j⟩]
  simp [subVec, hr]

private lemma eval_subVec_mem_lowDegree {M T D : ℕ} (wStar : Fin M → Fin (T + 1))
    (p : MvPolynomial (Fin M) ℝ) (hp : p.totalDegree ≤ D) :
    (fun a : (Σ r : Fin M, Fin (wStar r).1) → Bool =>
      MvPolynomial.eval (fun r => ((subVec wStar a r).1 : ℝ)) p) ∈
      lowDegree ℝ (Σ r : Fin M, Fin (wStar r).1) D := by
  have hcoord : ∀ r : Fin M,
      (fun a : (Σ r' : Fin M, Fin (wStar r').1) → Bool => ((subVec wStar a r).1 : ℝ)) ∈
        lowDegree ℝ (Σ r' : Fin M, Fin (wStar r').1) 1 := by
    intro r
    have heq : (fun a : (Σ r' : Fin M, Fin (wStar r').1) → Bool => ((subVec wStar a r).1 : ℝ)) =
        ∑ j : Fin (wStar r).1, fun a => bitVal ℝ (a ⟨r, j⟩) := by
      funext a
      simp only [subVec, Finset.card_filter, Nat.cast_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by cases a ⟨r, j⟩ <;> simp [bitVal]
    rw [heq]
    exact sum_mem_lowDegree _ fun j _ =>
      bitVal_mem_lowDegree (⟨r, j⟩ : Σ r' : Fin M, Fin (wStar r').1)
  have hexp : (fun a : (Σ r : Fin M, Fin (wStar r).1) → Bool =>
      MvPolynomial.eval (fun r => ((subVec wStar a r).1 : ℝ)) p) =
      ∑ d ∈ p.support, p.coeff d •
        ∏ r : Fin M, (fun a => ((subVec wStar a r).1 : ℝ)) ^ (d r) := by
    funext a
    rw [MvPolynomial.eval_eq']
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, smul_eq_mul]
  rw [hexp]
  refine sum_mem_lowDegree _ fun d hd => Submodule.smul_mem _ _ ?_
  have hsum_le : (∑ r : Fin M, d r) ≤ D := by
    have h1 := (MvPolynomial.le_totalDegree hd).trans hp
    simpa [Finsupp.sum_fintype] using h1
  refine lowDegree_mono hsum_le ?_
  have hprod : (∏ r : Fin M, (fun a => ((subVec wStar a r).1 : ℝ)) ^ (d r)) ∈
      lowDegree ℝ (Σ r : Fin M, Fin (wStar r).1) (∑ r : Fin M, d r) := by
    have hgen : ∀ (s : Finset (Fin M)),
        (∏ r ∈ s, (fun a : (Σ r' : Fin M, Fin (wStar r').1) → Bool =>
          ((subVec wStar a r).1 : ℝ)) ^ (d r)) ∈
        lowDegree ℝ (Σ r' : Fin M, Fin (wStar r').1) (∑ r ∈ s, d r) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact const_mem_lowDegree 0 (1 : ℝ)
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        have h1 : (fun a => ((subVec wStar a r).1 : ℝ)) ^ (d r) ∈
            lowDegree ℝ (Σ r' : Fin M, Fin (wStar r').1) (d r) := by
          simpa [mul_one] using pow_mem_lowDegree (hcoord r) (d r)
        exact mul_mem_lowDegree h1 ih
    exact hgen Finset.univ
  exact hprod

private lemma four_mul_exp_one_le_exp_three : 4 * Real.exp 1 ≤ Real.exp 3 := by
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  calc 4 * Real.exp 1 ≤ Real.exp 2 * Real.exp 1 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num

private lemma log_four_exp_mul_le {u : ℝ} (hu : 1 ≤ u) :
    Real.log (4 * Real.exp 1 * u) ≤ 3 * u := by
  have hpos : 0 < 4 * Real.exp 1 := by positivity
  have h1 : Real.log (4 * Real.exp 1) ≤ 3 := by
    rw [Real.log_le_iff_le_exp hpos]
    exact four_mul_exp_one_le_exp_three
  have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_mul hpos.ne' (by linarith)]
  linarith

private lemma cancelAtWeight_exists {M T D W_max : ℕ} (hD : 1 ≤ D) (hDW : 2 * D ≤ W_max)
    (wStar : Fin M → Fin (T + 1)) (hW : W_max < mvWeight wStar) :
    ∃ ν : (Fin M → Fin (T + 1)) → ℝ,
      (∀ v, W_max < mvWeight v → ν v = if v = wStar then 1 else 0) ∧
      mvPureHighDegree ν D ∧
      ∑ v, |ν v| ≤ 2 * (4 * Real.exp 1 * (mvWeight wStar : ℝ) / (W_max : ℝ)) ^ D := by
  classical
  set W := mvWeight wStar
  set Δ := W_max / D
  have hΔ_pos : 1 ≤ Δ := Nat.div_pos (by omega) (by omega)
  have hDΔ_le : D * Δ ≤ W_max := Nat.mul_div_le W_max D
  have hDΔ_ge : W_max ≤ 2 * (D * Δ) := by
    have hdiv := Nat.div_add_mod W_max D
    have hmod := Nat.mod_lt W_max (show 0 < D by omega)
    have h1 : D ≤ D * Δ := Nat.le_mul_of_pos_right D hΔ_pos
    have h2 : D * (W_max / D) = D * Δ := rfl
    omega
  set G : Finset ℕ := (Finset.range (D + 1)).image (fun i => i * Δ)
  have hinj : Function.Injective (fun i : ℕ => i * Δ) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab
  have hW_not_mem : W ∉ G := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : i * Δ ≤ D * Δ := Nat.mul_le_mul_right Δ hiD
    omega
  set S_w : Finset ℕ := insert W G
  have hSw_card : S_w.card = D + 2 := by
    rw [Finset.card_insert_of_notMem hW_not_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  have hW_pos_lag : 0 < lagrangeDualOn S_w W := by
    rw [lagrangeDualOn_of_mem (Finset.mem_insert_self W G)]
    refine inv_pos.mpr (Finset.prod_pos fun u hu => ?_)
    have huG : u ∈ G := by
      have := Finset.mem_erase.mp hu
      rcases Finset.mem_insert.mp this.2 with rfl | hG
      · exact absurd rfl this.1
      · exact hG
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huG
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : i * Δ ≤ D * Δ := Nat.mul_le_mul_right Δ hiD
    have hlt : ((i * Δ : ℕ) : ℝ) < (W : ℝ) := by exact_mod_cast (show i * Δ < W by omega)
    linarith
  let c : ℕ → ℝ := fun h => lagrangeDualOn S_w h / lagrangeDualOn S_w W
  have hcW : c W = 1 := div_self hW_pos_lag.ne'
  have hc_orth : ∀ q : Polynomial ℝ, q.natDegree ≤ D → ∑ h ∈ S_w, c h * q.eval (h : ℝ) = 0 := by
    intro q hq
    have h0 := lagrangeDualOn_sum_eval_eq_zero (S := S_w) (D := D) (by omega) q hq
    have hrew : ∑ h ∈ S_w, c h * q.eval (h : ℝ) =
        (lagrangeDualOn S_w W)⁻¹ * ∑ h ∈ S_w, lagrangeDualOn S_w h * q.eval (h : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by simp only [c]; ring
    rw [hrew, h0, mul_zero]
  -- Bound `∑_{h ∈ G} |c h| ≤ (4 * e * W / W_max)^D`
  have hc_G_sum : ∑ h ∈ G, |c h| ≤ (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D := by
    have hprod_W : ∏ u ∈ G, ((W : ℝ) - (u : ℝ)) = (lagrangeDualOn S_w W)⁻¹ := by
      rw [lagrangeDualOn_of_mem (Finset.mem_insert_self W G), inv_inv,
        Finset.erase_insert hW_not_mem]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hterm : ∀ i ∈ Finset.range (D + 1),
        |c (i * Δ)| ≤ ((W : ℝ) / (Δ : ℝ)) ^ D * (Nat.choose D i : ℝ) / (D.factorial : ℝ) := by
      intro i hi
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hiG : i * Δ ∈ G := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have hiS : i * Δ ∈ S_w := Finset.mem_insert_of_mem hiG
      rw [show c (i * Δ) = lagrangeDualOn S_w (i * Δ) / lagrangeDualOn S_w W from rfl,
        abs_div, abs_of_pos hW_pos_lag, div_eq_mul_inv, ← hprod_W,
        lagrangeDualOn_of_mem hiS, abs_inv, Finset.abs_prod]
      have herase_i : S_w.erase (i * Δ) = insert W (G.erase (i * Δ)) := by
        ext u; simp only [S_w, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | huG⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, huG⟩
        · rintro (rfl | ⟨hne, huG⟩)
          · exact ⟨fun heq => hW_not_mem (heq ▸ hiG), Or.inl rfl⟩
          · exact ⟨hne, Or.inr huG⟩
      rw [herase_i, Finset.prod_insert (fun h => hW_not_mem (Finset.mem_of_mem_erase h))]
      have hnum_split : ∏ u ∈ G, ((W : ℝ) - (u : ℝ)) =
          ((W : ℝ) - ((i * Δ : ℕ) : ℝ)) * ∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ)) :=
        (Finset.mul_prod_erase G (fun u => (W : ℝ) - (u : ℝ)) hiG).symm
      have hW_gt_i : 0 < (W : ℝ) - ((i * Δ : ℕ) : ℝ) := by
        have hle : i * Δ ≤ D * Δ := Nat.mul_le_mul_right Δ hiD
        have hlt : ((i * Δ : ℕ) : ℝ) < (W : ℝ) := by exact_mod_cast (show i * Δ < W by omega)
        linarith
      have hnum_le : ∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ)) ≤ (W : ℝ) ^ D := by
        calc ∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ))
            ≤ ∏ _u ∈ G.erase (i * Δ), (W : ℝ) := by
              refine Finset.prod_le_prod₀ (fun u hu => ?_)
                (fun u _ => by linarith [Nat.cast_nonneg (α := ℝ) u])
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hu)
              have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hle : j * Δ ≤ D * Δ := Nat.mul_le_mul_right Δ hjD
              have hlt : ((j * Δ : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show j * Δ ≤ W by omega)
              linarith
          _ = (W : ℝ) ^ D := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hiG,
                Finset.card_image_of_injective _ hinj, Finset.card_range, Nat.add_sub_cancel]
      have hden_eq : ∏ u ∈ G.erase (i * Δ), |((i * Δ : ℕ) : ℝ) - (u : ℝ)| =
          (Δ : ℝ) ^ D * (i.factorial : ℝ) * ((D - i).factorial : ℝ) := by
        have hG_erase : G.erase (i * Δ) =
            ((Finset.range (D + 1)).erase i).image (fun j => j * Δ) := by
          ext u; simp only [G, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hne, j, hj, rfl⟩; exact ⟨j, ⟨fun h => hne (by rw [h]), hj⟩, rfl⟩
          · rintro ⟨j, ⟨hne, hj⟩, rfl⟩; exact ⟨fun h => hne (hinj h), j, hj, rfl⟩
        rw [hG_erase, Finset.prod_image (fun a _ b _ h => hinj h)]
        have hrew : ∀ j ∈ (Finset.range (D + 1)).erase i,
            |((i * Δ : ℕ) : ℝ) - ((j * Δ : ℕ) : ℝ)| = (Δ : ℝ) * |(i : ℝ) - (j : ℝ)| := by
          intro j _
          have h1 : ((i * Δ : ℕ) : ℝ) - ((j * Δ : ℕ) : ℝ) = (Δ : ℝ) * ((i : ℝ) - (j : ℝ)) := by
            push_cast; ring
          rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg Δ)]
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
        have hpart : (Finset.range (D + 1)).erase i = Finset.range i ∪ Finset.Icc (i + 1) D := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        rw [hpart, Finset.prod_union (Finset.disjoint_iff_ne.mpr fun a ha b hb => by
          simp only [Finset.mem_range, Finset.mem_Icc] at ha hb; omega)]
        have h1 : ∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| = (i.factorial : ℝ) := by
          have hbij : ∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| =
              ∏ s ∈ Finset.Icc 1 i, (s : ℝ) := by
            refine Finset.prod_bij (fun j _ => i - j)
              (fun j hj => by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
              (fun a ha b hb hab => by simp only [Finset.mem_range] at ha hb; omega)
              (fun s hs => ⟨i - s, by simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega,
                by simp only [Finset.mem_Icc] at hs; omega⟩)
              (fun j hj => by
                have hji : j ≤ i := (Finset.mem_range.mp hj).le
                rw [abs_of_nonneg (by linarith [show (j : ℝ) ≤ i from Nat.cast_le.mpr hji]),
                  Nat.cast_sub hji])
          rw [hbij, prod_Icc_eq_factorial]
        have h2 : ∏ j ∈ Finset.Icc (i + 1) D, |(i : ℝ) - (j : ℝ)| = ((D - i).factorial : ℝ) := by
          have hbij : ∏ j ∈ Finset.Icc (i + 1) D, |(i : ℝ) - (j : ℝ)| =
              ∏ s ∈ Finset.Icc 1 (D - i), (s : ℝ) := by
            refine Finset.prod_bij (fun j _ => j - i)
              (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
              (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
              (fun s hs => ⟨i + s, by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
              (fun j hj => by
                have hij : i ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
                have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
                rw [abs_sub_comm, abs_of_nonneg (by linarith), Nat.cast_sub hij])
          rw [hbij, prod_Icc_eq_factorial]
        rw [h1, h2]; ring
      rw [hnum_split, hden_eq, abs_sub_comm, abs_of_pos hW_gt_i]
      have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_i : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac_Di : (0 : ℝ) < ((D - i).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac_D : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcancel : (((W : ℝ) - ((i * Δ : ℕ) : ℝ)) *
            ((Δ : ℝ) ^ D * (i.factorial : ℝ) * ((D - i).factorial : ℝ)))⁻¹ *
          (((W : ℝ) - ((i * Δ : ℕ) : ℝ)) * ∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ))) =
          (∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ))) /
            ((Δ : ℝ) ^ D * (i.factorial : ℝ) * ((D - i).factorial : ℝ)) := by
        field_simp [hW_gt_i.ne', hΔ_pos_r.ne', hfac_i.ne', hfac_Di.ne']
      rw [hcancel]
      have hchoose : (Nat.choose D i : ℝ) / (D.factorial : ℝ) =
          1 / ((i.factorial : ℝ) * ((D - i).factorial : ℝ)) := by
        have hnat : (Nat.choose D i : ℝ) * (i.factorial : ℝ) * ((D - i).factorial : ℝ) =
            (D.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiD
        rw [div_eq_div_iff hfac_D.ne' (mul_ne_zero hfac_i.ne' hfac_Di.ne')]
        linarith
      calc (∏ u ∈ G.erase (i * Δ), ((W : ℝ) - (u : ℝ))) /
            ((Δ : ℝ) ^ D * (i.factorial : ℝ) * ((D - i).factorial : ℝ))
          ≤ (W : ℝ) ^ D / ((Δ : ℝ) ^ D * (i.factorial : ℝ) * ((D - i).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = ((W : ℝ) / (Δ : ℝ)) ^ D * (1 / ((i.factorial : ℝ) * ((D - i).factorial : ℝ))) := by
            rw [div_pow]; field_simp [hΔ_pos_r.ne', hfac_i.ne', hfac_Di.ne']
        _ = ((W : ℝ) / (Δ : ℝ)) ^ D * (Nat.choose D i : ℝ) / (D.factorial : ℝ) := by
            rw [← hchoose]; ring
    have hsum_choose : ∑ i ∈ Finset.range (D + 1), (Nat.choose D i : ℝ) = (2 : ℝ) ^ D := by
      exact_mod_cast Nat.sum_range_choose D
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hWmax_pos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_exp : (D : ℝ) ^ D / (D.factorial : ℝ) ≤ (Real.exp 1) ^ D := by
      have h1 := Real.pow_div_factorial_le_exp (D : ℝ) (Nat.cast_nonneg D) D
      rwa [show Real.exp (D : ℝ) = (Real.exp 1) ^ D by rw [← Real.exp_nat_mul, mul_one]] at h1
    have hratio_le : 2 * Real.exp 1 * (W : ℝ) / ((D : ℝ) * (Δ : ℝ)) ≤
        4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ) := by
      have hcast : (W_max : ℝ) ≤ 2 * ((D : ℝ) * (Δ : ℝ)) := by exact_mod_cast hDΔ_ge
      rw [div_le_div_iff₀ (by positivity) hWmax_pos]
      nlinarith [show (0 : ℝ) ≤ Real.exp 1 * (W : ℝ) by positivity]
    calc ∑ i ∈ Finset.range (D + 1), |c (i * Δ)|
        ≤ ∑ i ∈ Finset.range (D + 1),
            ((W : ℝ) / (Δ : ℝ)) ^ D * (Nat.choose D i : ℝ) / (D.factorial : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((W : ℝ) / (Δ : ℝ)) ^ D / (D.factorial : ℝ) *
            ∑ i ∈ Finset.range (D + 1), (Nat.choose D i : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (2 * (W : ℝ) / ((D : ℝ) * (Δ : ℝ))) ^ D * ((D : ℝ) ^ D / (D.factorial : ℝ)) := by
          rw [hsum_choose, div_pow, div_pow, mul_pow, mul_pow]
          field_simp [hD_pos.ne', hΔ_pos_r.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D))]
      _ ≤ (2 * (W : ℝ) / ((D : ℝ) * (Δ : ℝ))) ^ D * (Real.exp 1) ^ D :=
          mul_le_mul_of_nonneg_left hfac_exp (by positivity)
      _ = (2 * Real.exp 1 * (W : ℝ) / ((D : ℝ) * (Δ : ℝ))) ^ D := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D :=
          pow_le_pow_left₀ (by positivity) hratio_le D
  -- Define `ν v = ∑ h ∈ S_w, c h * (layer prob of subVec = v given weight = h)`
  let I := Σ r : Fin M, Fin (wStar r).1
  have hI_card : Fintype.card I = W := by simp [I, W, mvWeight, Fintype.card_sigma]
  let ν : (Fin M → Fin (T + 1)) → ℝ := fun v =>
    ∑ h ∈ S_w, c h *
      ((#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) / (Nat.choose W h : ℝ))
  refine ⟨ν, ?_, ?_, ?_⟩
  · -- Support outside `W_max`: equals `if v = wStar then 1 else 0`
    intro v hv
    simp only [ν]
    rw [Finset.sum_insert hW_not_mem, hcW, one_mul]
    have hG_zero : ∑ h ∈ G, c h *
        ((#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) / (Nat.choose W h : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hle : i * Δ ≤ W_max := (Nat.mul_le_mul_right Δ hiD).trans hDΔ_le
      have hemp : (Finset.univ.filter fun a : I → Bool => weight a = i * Δ ∧ subVec wStar a = v) =
          ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hwa, hsv⟩
        have := mvWeight_subVec wStar a
        rw [hsv] at this; omega
      simp [hemp]
    rw [hG_zero, add_zero, Nat.choose_self, Nat.cast_one, div_one]
    by_cases hvw : v = wStar
    · rw [hvw]
      have hsingle : (Finset.univ.filter fun a : I → Bool =>
          weight a = W ∧ subVec wStar a = wStar) = {fun _ => true} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hwa, _⟩
          have hfull : (Finset.univ.filter fun p : I => a p = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (hwa.trans hI_card.symm)
          funext p; have := Finset.ext_iff.mp hfull p; simpa using this
        · rintro rfl
          have hw : weight (fun _ : I => true) = W := by
            simp only [weight, Finset.filter_true, Finset.card_univ, hI_card]
          exact ⟨hw, subVec_eq_self_of_weight_eq wStar _ hw⟩
      simp [hsingle]
    · have hemp : (Finset.univ.filter fun a : I → Bool =>
          weight a = W ∧ subVec wStar a = v) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hwa, hsv⟩
        exact hvw (hsv.symm.trans (subVec_eq_self_of_weight_eq wStar a hwa))
      simp [hvw, hemp]
  · -- `mvPureHighDegree ν D` via Minsky–Papert!
    intro p hp
    have hlow := eval_subVec_mem_lowDegree wStar p hp
    obtain ⟨q, hq_deg, hq_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hlow
    simp only [ν, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ S_w,
        ∑ v : Fin M → Fin (T + 1),
          c h * ((#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) / (Nat.choose W h : ℝ)) *
            MvPolynomial.eval (fun r => ((v r).1 : ℝ)) p =
        c h * q.eval (h : ℝ) := by
      intro h hh
      have hhW : h ≤ W := by
        rcases Finset.mem_insert.mp hh with rfl | hhG
        · exact le_rfl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hhG
          have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hle := (Nat.mul_le_mul_right Δ hiD).trans hDΔ_le
          omega
      have hcard_h : #{a : I → Bool | weight a = h} = Nat.choose W h := by
        rw [card_filter_weight_eq, hI_card]
      have havg := hq_avg h (by rw [hI_card]; exact hhW)
      rw [layerAverage, expect_eq_sum_div_card, hcard_h] at havg
      have hfib : ∑ a ∈ Finset.univ.filter (fun a : I → Bool => weight a = h),
            MvPolynomial.eval (fun r => ((subVec wStar a r).1 : ℝ)) p =
          ∑ v : Fin M → Fin (T + 1),
            (#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) *
              MvPolynomial.eval (fun r => ((v r).1 : ℝ)) p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := subVec wStar) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hfilt : (Finset.univ.filter (fun a : I → Bool => weight a = h)).filter
            (fun a => subVec wStar a = v) =
            Finset.univ.filter (fun a : I → Bool => weight a = h ∧ subVec wStar a = v) := by
          ext a; simp
        rw [hfilt, Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2.2],
          Finset.sum_const, nsmul_eq_mul]
      have hrew : ∑ v : Fin M → Fin (T + 1),
            c h * ((#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) /
              (Nat.choose W h : ℝ)) * MvPolynomial.eval (fun r => ((v r).1 : ℝ)) p =
          c h * ((∑ v : Fin M → Fin (T + 1),
            (#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) *
              MvPolynomial.eval (fun r => ((v r).1 : ℝ)) p) / (Nat.choose W h : ℝ)) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hrew, ← hfib, ← havg]
    rw [Finset.sum_congr rfl hinner]
    exact hc_orth q hq_deg
  · -- `ℓ_1` norm bound `≤ 2 * (4 * e * W / W_max)^D`
    have htri : ∑ v : Fin M → Fin (T + 1), |ν v| ≤ ∑ h ∈ S_w, |c h| := by
      calc ∑ v : Fin M → Fin (T + 1), |ν v|
          ≤ ∑ v : Fin M → Fin (T + 1), ∑ h ∈ S_w,
              |c h| * ((#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) /
                (Nat.choose W h : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
            have hnn : (0 : ℝ) ≤ (#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) /
                (Nat.choose W h : ℝ) := by positivity
            rw [abs_mul (c h), abs_of_nonneg hnn]
        _ = ∑ h ∈ S_w, |c h| *
              ((∑ v : Fin M → Fin (T + 1),
                (#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ)) /
                (Nat.choose W h : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_div, Finset.mul_sum]
        _ = ∑ h ∈ S_w, |c h| := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have hhW : h ≤ W := by
              rcases Finset.mem_insert.mp hh with rfl | hhG
              · exact le_rfl
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hhG
                have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hle := (Nat.mul_le_mul_right Δ hiD).trans hDΔ_le
                omega
            have hsum_card : ∑ v : Fin M → Fin (T + 1),
                (#{a : I → Bool | weight a = h ∧ subVec wStar a = v} : ℝ) =
                (Nat.choose W h : ℝ) := by
              have hnat : ∑ v : Fin M → Fin (T + 1),
                  #{a : I → Bool | weight a = h ∧ subVec wStar a = v} = Nat.choose W h := by
                have h1 := Finset.card_eq_sum_card_fiberwise
                  (s := Finset.univ.filter fun a : I → Bool => weight a = h)
                  (t := Finset.univ) (f := subVec wStar) (fun _ _ => Finset.mem_univ _)
                have hcard_h : #{a : I → Bool | weight a = h} = Nat.choose W h := by
                  rw [card_filter_weight_eq, hI_card]
                rw [hcard_h] at h1
                rw [h1]
                refine Finset.sum_congr rfl fun v _ => ?_
                congr 1; ext a; simp
              exact_mod_cast hnat
            have hne : (Nat.choose W h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhW).ne'
            rw [hsum_card, div_self hne, mul_one]
    have hge1 : (1 : ℝ) ≤ (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D := by
      refine one_le_pow₀ ?_
      have hWmax_pos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr (by omega)
      have hWW : (W_max : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.le
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      rw [one_le_div hWmax_pos]; nlinarith
    rw [Finset.sum_insert hW_not_mem, hcW, abs_one] at htri
    linarith

/-- **High-weight truncation theorem**: given a frequency dual `Φ₀ : (Fin M → Fin (T + 1)) → ℝ`
with `mvPureHighDegree Φ₀ D` (`1 ≤ D`, `2 * D ≤ W_max`) and exponential tail decay
`∑_{mvWeight w = W} |Φ₀ w| ≤ A * exp(-γ * W)` for all `W > W_max`, where
`3 * D / W_max ≤ γ / 2`, there exists `Φ` strictly supported on `{w | mvWeight w ≤ W_max}` with
`mvPureHighDegree Φ D` and
`∑ w, |Φ w - Φ₀ w| ≤ 2 * A * (M * T + 1) * exp(-(γ / 2) * W_max)`. -/
theorem truncate_frequency_dual {M T D W_max : ℕ} {A γ : ℝ}
    (hD : 1 ≤ D) (hDW : 2 * D ≤ W_max) (hA : 0 ≤ A) (hγ : 0 ≤ γ)
    (hstep : 3 * (D : ℝ) / (W_max : ℝ) ≤ γ / 2)
    (Φ₀ : (Fin M → Fin (T + 1)) → ℝ) (hphd : mvPureHighDegree Φ₀ D)
    (htail : ∀ W : ℕ, W_max < W →
      ∑ w : Fin M → Fin (T + 1) with mvWeight w = W, |Φ₀ w| ≤ A * Real.exp (-γ * (W : ℝ))) :
    ∃ Φ : (Fin M → Fin (T + 1)) → ℝ,
      (∀ w, W_max < mvWeight w → Φ w = 0) ∧
      mvPureHighDegree Φ D ∧
      ∑ w, |Φ w - Φ₀ w| ≤ 2 * A * ((M * T + 1 : ℕ) : ℝ) * Real.exp (-(γ / 2) * (W_max : ℝ)) := by
  classical
  have hchoose : ∀ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w},
      ∃ ν : (Fin M → Fin (T + 1)) → ℝ,
        (∀ v, W_max < mvWeight v → ν v = if v = w.1 then 1 else 0) ∧
        mvPureHighDegree ν D ∧
        ∑ v, |ν v| ≤ 2 * (4 * Real.exp 1 * (mvWeight w.1 : ℝ) / (W_max : ℝ)) ^ D :=
    fun w => cancelAtWeight_exists hD hDW w.1 w.2
  choose ν hν_supp hν_phd hν_l1 using hchoose
  let Φ : (Fin M → Fin (T + 1)) → ℝ := fun v =>
    Φ₀ v - ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, Φ₀ w.1 * ν w v
  refine ⟨Φ, ?_, ?_, ?_⟩
  · -- Support on `mvWeight v ≤ W_max`
    intro v hv
    simp only [Φ]
    have hsum : ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, Φ₀ w.1 * ν w v = Φ₀ v := by
      rw [Finset.sum_eq_single (⟨v, hv⟩ : {w : Fin M → Fin (T + 1) // W_max < mvWeight w})]
      · rw [hν_supp ⟨v, hv⟩ v hv]; simp
      · intro w _ hne
        rw [hν_supp w v hv]
        have hvne : v ≠ w.1 := fun h => hne (Subtype.ext h.symm)
        simp [hvne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  · -- `mvPureHighDegree Φ D`
    refine mvPureHighDegree_sub hphd ?_
    exact mvPureHighDegree_sum Finset.univ (fun w v => Φ₀ w.1 * ν w v)
      fun w _ => mvPureHighDegree_smul (Φ₀ w.1) (hν_phd w)
  · -- `ℓ_1` error bound
    have hWmax_pos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ∑ v, |Φ v - Φ₀ v| ≤
        ∑ w : Fin M → Fin (T + 1) with W_max < mvWeight w,
          |Φ₀ w| * (2 * (4 * Real.exp 1 * (mvWeight w : ℝ) / (W_max : ℝ)) ^ D) := by
      have h1 : ∑ v, |Φ v - Φ₀ v| ≤
          ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, |Φ₀ w.1| * ∑ v, |ν w v| := by
        calc ∑ v, |Φ v - Φ₀ v|
            = ∑ v, |∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, Φ₀ w.1 * ν w v| := by
              refine Finset.sum_congr rfl fun v _ => by simp only [Φ, sub_sub_cancel_left, abs_neg]
          _ ≤ ∑ v, ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, |Φ₀ w.1| * |ν w v| := by
              refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
              exact Finset.sum_le_sum fun w _ => by rw [abs_mul]
          _ = ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, |Φ₀ w.1| * ∑ v, |ν w v| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      refine h1.trans ?_
      have h2 : ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w}, |Φ₀ w.1| * ∑ v, |ν w v| ≤
          ∑ w : {w : Fin M → Fin (T + 1) // W_max < mvWeight w},
            |Φ₀ w.1| * (2 * (4 * Real.exp 1 * (mvWeight w.1 : ℝ) / (W_max : ℝ)) ^ D) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hν_l1 w) (abs_nonneg _)
      refine h2.trans_eq ?_
      refine Finset.sum_bij (fun w _ => w.1)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    refine hdiff.trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := mvWeight) (t := Finset.range (M * T + 1))
      (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (mvWeight_le w)))]
    have hterm_W : ∀ W ∈ Finset.range (M * T + 1),
        ∑ w ∈ (Finset.univ.filter fun w : Fin M → Fin (T + 1) => W_max < mvWeight w).filter
            (fun w => mvWeight w = W),
          |Φ₀ w| * (2 * (4 * Real.exp 1 * (mvWeight w : ℝ) / (W_max : ℝ)) ^ D) ≤
        2 * A * Real.exp (-(γ / 2) * (W_max : ℝ)) := by
      intro W _
      by_cases hW : W_max < W
      · have hfilt : (Finset.univ.filter fun w : Fin M → Fin (T + 1) => W_max < mvWeight w).filter
            (fun w => mvWeight w = W) =
            Finset.univ.filter (fun w : Fin M → Fin (T + 1) => mvWeight w = W) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
          · exact fun h => h.2
          · intro heq; exact ⟨heq ▸ hW, heq⟩
        rw [hfilt]
        have hcongr : ∑ w ∈ Finset.univ.filter (fun w : Fin M → Fin (T + 1) => mvWeight w = W),
              |Φ₀ w| * (2 * (4 * Real.exp 1 * (mvWeight w : ℝ) / (W_max : ℝ)) ^ D) =
            (∑ w ∈ Finset.univ.filter (fun w : Fin M → Fin (T + 1) => mvWeight w = W), |Φ₀ w|) *
              (2 * (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [hcongr]
        have hpow_le : (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D ≤
            Real.exp ((γ / 2) * (W : ℝ)) := by
          have hu : (1 : ℝ) ≤ (W : ℝ) / (W_max : ℝ) := by
            rw [one_le_div hWmax_pos]; exact_mod_cast hW.le
          have hpos_arg : 0 < 4 * Real.exp 1 * ((W : ℝ) / (W_max : ℝ)) := by positivity
          have hlog := log_four_exp_mul_le hu
          have hmul : (D : ℝ) * Real.log (4 * Real.exp 1 * ((W : ℝ) / (W_max : ℝ))) ≤
              (γ / 2) * (W : ℝ) := by
            have h1 : (D : ℝ) * (3 * ((W : ℝ) / (W_max : ℝ))) =
                (3 * (D : ℝ) / (W_max : ℝ)) * (W : ℝ) := by ring
            have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)
            have h3 := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg W)
            linarith
          have hrew : 4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ) =
              4 * Real.exp 1 * ((W : ℝ) / (W_max : ℝ)) := by ring
          rw [hrew, ← Real.exp_log hpos_arg, ← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr hmul
        have hdecay : Real.exp (-γ * (W : ℝ)) * Real.exp ((γ / 2) * (W : ℝ)) ≤
            Real.exp (-(γ / 2) * (W_max : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hWW : (W_max : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.le
          nlinarith
        calc (∑ w with mvWeight w = W, |Φ₀ w|) *
              (2 * (4 * Real.exp 1 * (W : ℝ) / (W_max : ℝ)) ^ D)
            ≤ (A * Real.exp (-γ * (W : ℝ))) * (2 * Real.exp ((γ / 2) * (W : ℝ))) :=
              mul_le_mul (htail W hW) (mul_le_mul_of_nonneg_left hpow_le zero_le_two)
                (by positivity) (by positivity)
          _ = 2 * A * (Real.exp (-γ * (W : ℝ)) * Real.exp ((γ / 2) * (W : ℝ))) := by ring
          _ ≤ 2 * A * Real.exp (-(γ / 2) * (W_max : ℝ)) :=
              mul_le_mul_of_nonneg_left hdecay (by positivity)
      · have hemp : (Finset.univ.filter fun w : Fin M → Fin (T + 1) => W_max < mvWeight w).filter
            (fun w => mvWeight w = W) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨h1, rfl⟩; exact hW h1
        rw [hemp, Finset.sum_empty]
        positivity
    calc ∑ W ∈ Finset.range (M * T + 1), _
        ≤ ∑ _W ∈ Finset.range (M * T + 1), (2 * A * Real.exp (-(γ / 2) * (W_max : ℝ))) :=
          Finset.sum_le_sum hterm_W
      _ = 2 * A * ((M * T + 1 : ℕ) : ℝ) * Real.exp (-(γ / 2) * (W_max : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### Sherstov's reweighting polynomial and general pure-high-degree composition -/

/-- Sherstov's degree-`k` multilinear reweighting polynomial on `[-1, 1]^m`:
`sherstovWeightPoly k z = k! * ∑_{|S| ≤ k} (-1)^{k - |S|} ∏_{j ∈ S} ((1 - z_j) / 2)`. -/
noncomputable def sherstovWeightPoly {m : ℕ} (k : ℕ) (z : Fin m → ℝ) : ℝ :=
  (Nat.factorial k : ℝ) *
    ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k),
      (-1 : ℝ) ^ (k - S.card) * ∏ j ∈ S, ((1 - z j) / 2)

@[simp]
lemma sherstovWeightPoly_zero {m : ℕ} (z : Fin m → ℝ) :
    sherstovWeightPoly 0 z = 1 := by
  have hfilt : (Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ 0) = {∅} := by
    ext S; simp
  rw [sherstovWeightPoly, hfilt]
  simp

private lemma alt_choose_eq_falling {k w : ℕ} :
    (Nat.factorial k : ℝ) *
        ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ) =
      ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | zero =>
      have hlhs : ∑ s ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose 0 s : ℝ) = (-1 : ℝ) ^ (k + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hs0)]
        · simp
      rw [hlhs]
      have hprod : ∏ i ∈ Finset.Icc 1 (k + 1), ((0 : ℝ) - (i : ℝ)) =
          (-1 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by
        have h1 : ∀ i ∈ Finset.Icc 1 (k + 1), ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
          fun _ _ => by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show k + 1 + 1 - 1 = k + 1 by omega, prod_Icc_eq_factorial]
      simp only [Nat.cast_zero]; rw [hprod]; ring
    | succ w ihw =>
      have hpascal : ∑ s ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose (w + 1) s : ℝ) =
          (∑ s ∈ Finset.range (k + 2), (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose w s : ℝ)) +
          (∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ)) := by
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
          Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib,
          show ∀ s, k + 1 - (s + 1) = k - s by intro s; omega]
        ring
      rw [hpascal, mul_add, ihw, show (Nat.factorial (k + 1) : ℝ) *
          ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ) =
          ((k : ℝ) + 1) * ((Nat.factorial k : ℝ) *
            ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ)) by
          rw [Nat.factorial_succ]; push_cast; ring, ih]
      have hprod_split : ∏ i ∈ Finset.Icc 1 (k + 1), ((w : ℝ) - (i : ℝ)) =
          ((w : ℝ) - ((k : ℝ) + 1)) * ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]; push_cast; rfl
      have hprod_succ : ∏ i ∈ Finset.Icc 1 (k + 1), (((w + 1 : ℕ) : ℝ) - (i : ℝ)) =
          (w : ℝ) * ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
        rw [show Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        have hshift : ∏ i ∈ Finset.Icc 2 (k + 1), (((w + 1 : ℕ) : ℝ) - (i : ℝ)) =
            ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
          refine Finset.prod_bij (fun i _ => i - 1)
            (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
            (fun i hi => by
              have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
              rw [Nat.cast_sub hi1]; push_cast; ring)
        rw [hshift]; push_cast; ring
      rw [hprod_split, hprod_succ]; ring

lemma sherstovWeightPoly_signVal {m k : ℕ} (z : BitString m) :
    sherstovWeightPoly k (fun j => signVal (z j)) =
      ∏ i ∈ Finset.Icc 1 k, ((weight z : ℝ) - (i : ℝ)) := by
  rw [← alt_choose_eq_falling]
  simp only [sherstovWeightPoly]; congr 1
  have h1 : ∀ S : Finset (Fin m),
      ∏ j ∈ S, ((1 - signVal (z j)) / 2) = if ∀ j ∈ S, z j = true then 1 else 0 := by
    intro S; split_ifs with hS
    · exact Finset.prod_eq_one fun j hj => by simp [hS j hj]
    · push Not at hS; obtain ⟨j₀, hj₀, hne⟩ := hS
      exact Finset.prod_eq_zero hj₀ (by simp [Bool.eq_false_iff.mpr hne])
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
  let Zset : Finset (Fin m) := Finset.univ.filter fun j => z j = true
  have hsub_eq : ∑ S ∈ Finset.univ.powerset,
      (if S.card ≤ k then if ∀ j ∈ S, z j = true then (-1 : ℝ) ^ (k - S.card) else 0 else 0) =
      ∑ S ∈ Zset.powerset with S.card ≤ k, (-1 : ℝ) ^ (k - S.card) := by
    rw [Finset.sum_filter]
    trans ∑ S ∈ Zset.powerset,
        (if S.card ≤ k then if ∀ j ∈ S, z j = true then (-1 : ℝ) ^ (k - S.card) else 0 else 0)
    · refine (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _))
        fun S _ hnot => ?_).symm
      have hnot_all : ¬ ∀ j ∈ S, z j = true := fun hall =>
        hnot (Finset.mem_powerset.mpr fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩)
      simp [hnot_all]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hall : ∀ j ∈ S, z j = true := fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hj)).2
      split_ifs <;> rfl
  rw [hsub_eq, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hfilter : (Zset.powerset.filter (fun S => S.card ≤ k)).filter (fun S => S.card = s) =
      Zset.powersetCard s := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hsle⟩, h2⟩⟩
  rw [hfilter, Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rfl

/-- Probability-distribution multilinearity of `sherstovWeightPoly`. -/
lemma sherstovWeightPoly_expect_prob {m k : ℕ} {α : Type*} [Fintype α]
    (w : Fin m → α → ℝ) (hw : ∀ j, ∑ a : α, w j a = 1) (z : Fin m → α → ℝ) :
    ∑ x : Fin m → α, (∏ j : Fin m, w j (x j)) * sherstovWeightPoly k (fun j => z j (x j)) =
      sherstovWeightPoly k (fun j => ∑ a : α, w j a * z j a) := by
  simp only [sherstovWeightPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : ∀ x : Fin m → α,
      (∏ j : Fin m, w j (x j)) *
        ((Nat.factorial k : ℝ) * ((-1 : ℝ) ^ (k - S.card) *
          ∏ j ∈ S, ((1 - z j (x j)) / 2))) =
      ((Nat.factorial k : ℝ) * (-1 : ℝ) ^ (k - S.card)) *
        ∏ j : Fin m, (w j (x j) * (if j ∈ S then (1 - z j (x j)) / 2 else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]
    ring
  simp_rw [← mul_assoc]
  have h1' : ∀ x : Fin m → α,
      (∏ j : Fin m, w j (x j)) * (Nat.factorial k : ℝ) * (-1 : ℝ) ^ (k - S.card) *
        ∏ j ∈ S, ((1 - z j (x j)) / 2) =
      ((Nat.factorial k : ℝ) * (-1 : ℝ) ^ (k - S.card)) *
        ∏ j : Fin m, (w j (x j) * (if j ∈ S then (1 - z j (x j)) / 2 else 1)) := fun x => by
    have := h1 x; linarith
  simp_rw [h1', ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j a => w j a * (if j ∈ S then (1 - z j a) / 2 else 1))]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
  have hA : ∏ j ∈ Finset.univ.filter (fun j => j ∈ S),
      ∑ a : α, w j a * (if j ∈ S then (1 - z j a) / 2 else 1) =
      ∏ j ∈ S, ((1 - ∑ a : α, w j a * z j a) / 2) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [hj, ↓reduceIte]
    have hdiv : (∑ a : α, w j a * (1 / 2 : ℝ) - ∑ a : α, w j a * (z j a / 2)) =
        (1 - ∑ a : α, w j a * z j a) / 2 := by
      have h1 : ∑ a : α, w j a * (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
        rw [← Finset.sum_mul, hw j, one_mul]
      have h2 : ∑ a : α, w j a * (z j a / 2) = (∑ a : α, w j a * z j a) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, h2]; ring
    rw [← hdiv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hB : ∏ j ∈ Finset.univ.filter (fun j => j ∉ S),
      ∑ a : α, w j a * (if j ∈ S then (1 - z j a) / 2 else 1) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2, hw j]
  rw [hA, hB, mul_one]

/-- Complete analytic specification of `sherstovWeightPoly` for even `k`:
1. nonnegativity on `[-1, 1]^m`,
2. pointwise upper bound `≤ k! * (m + 1)^k` on `[-1, 1]^m`,
3. value `k!` at the all-ones vector,
4. lower and upper bounds at constant `1 - 2 * η` (`0 ≤ η < 1`):
   `k! * (1 - η)^m ≤ p_k(1 - 2η) ≤ k! * (1 - η)^m * (1 + η^{k+1} / (1 - η)^m * C(m, k + 1))`. -/
theorem sherstovWeightPoly_spec {m k : ℕ} (hk : Even k) :
    (∀ z : Fin m → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) → 0 ≤ sherstovWeightPoly k z) ∧
    (∀ z : Fin m → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) →
      sherstovWeightPoly k z ≤ (Nat.factorial k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k) ∧
    (sherstovWeightPoly k (fun _ : Fin m => (1 : ℝ)) = (Nat.factorial k : ℝ)) ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      (Nat.factorial k : ℝ) * (1 - η) ^ m ≤ sherstovWeightPoly k (fun _ : Fin m => 1 - 2 * η) ∧
      sherstovWeightPoly k (fun _ : Fin m => 1 - 2 * η) ≤
        (Nat.factorial k : ℝ) * (1 - η) ^ m *
          (1 + η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ))) := by
  have hp1 : sherstovWeightPoly k (fun _ : Fin m => (1 : ℝ)) = (Nat.factorial k : ℝ) := by
    have h0 := sherstovWeightPoly_signVal (m := m) (k := k) (fun _ => false)
    have hw0 : weight (fun _ : Fin m => false) = 0 := by simp [weight]
    simp only [signVal_false] at h0
    rw [h0, hw0]
    have h1 : ∀ i ∈ Finset.Icc 1 k, (((0 : ℕ) : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
      fun _ _ => by simp
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul, prod_Icc_eq_factorial]
  have hbool_nonneg : ∀ y : BitString m, 0 ≤ sherstovWeightPoly k (fun j => signVal (y j)) := by
    intro y; rw [sherstovWeightPoly_signVal]
    rcases Nat.eq_zero_or_pos (weight y) with hw0 | hwpos
    · rw [hw0]
      have h1 : ∀ i ∈ Finset.Icc 1 k, (((0 : ℕ) : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
        fun _ _ => by simp
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul, prod_Icc_eq_factorial]
      positivity
    · by_cases hwk : weight y ≤ k
      · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hwpos, hwk⟩) (sub_self _)]
      · refine Finset.prod_nonneg fun i hi => ?_
        have his : (i : ℝ) ≤ (weight y : ℝ) :=
          Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
        linarith
  have hnonneg : ∀ z : Fin m → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) → 0 ≤ sherstovWeightPoly k z := by
    intro z hz
    let w : Fin m → Bool → ℝ := fun j b => if b then (1 - z j) / 2 else (1 + z j) / 2
    have hw_prob : ∀ j, ∑ b : Bool, w j b = 1 := fun j => by simp [w]; ring
    have hw_nn : ∀ j b, 0 ≤ w j b := fun j b => by
      cases b <;> simp [w] <;> linarith [(hz j).1, (hz j).2]
    have hmean : ∀ j, ∑ b : Bool, w j b * signVal b = z j := fun j => by simp [w, signVal]; ring
    have hexp := sherstovWeightPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
    simp_rw [hmean] at hexp; rw [← hexp]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hw_nn j (y j)) (hbool_nonneg y)
  have hpt_le : ∀ z : Fin m → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) →
      sherstovWeightPoly k z ≤ (Nat.factorial k : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k := by
    intro z hz
    rw [sherstovWeightPoly]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have htri : ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k),
          (-1 : ℝ) ^ (k - S.card) * ∏ j ∈ S, ((1 - z j) / 2) ≤
        ((Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k)).card : ℝ) := by
      calc ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k),
            (-1 : ℝ) ^ (k - S.card) * ∏ j ∈ S, ((1 - z j) / 2)
          ≤ ∑ _S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k), (1 : ℝ) := by
            refine Finset.sum_le_sum fun S _ => (le_abs_self _).trans ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
            calc ∏ j ∈ S, |(1 - z j) / 2|
                ≤ ∏ _j ∈ S, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
                    rw [abs_le]; constructor <;> linarith [(hz j).1, (hz j).2]
              _ = 1 := Finset.prod_const_one
        _ = _ := by simp
    refine htri.trans ?_
    have hcard_le : (Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k)).card ≤
        (m + 1) ^ k := by
      have hfib : (Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k)).card =
          ∑ s ∈ Finset.range (k + 1), Nat.choose m s := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))
          (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hEq : ((Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ k)).filter
            (fun S => S.card = s) = (Finset.univ : Finset (Fin m)).powersetCard s := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hsle⟩, h2⟩⟩
        rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hfib]
      have h1 : ∀ s ∈ Finset.range (k + 1), Nat.choose m s ≤ Nat.choose k s * m ^ s := by
        intro s hs
        have hch1 : 1 ≤ Nat.choose k s :=
          Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
        have hch2 : Nat.choose m s ≤ m ^ s := by
          have hdesc := Nat.descFactorial_eq_factorial_mul_choose m s
          have hle := Nat.descFactorial_le_pow m s
          have hpos : 1 ≤ s.factorial := Nat.factorial_pos s
          nlinarith
        nlinarith
      calc ∑ s ∈ Finset.range (k + 1), Nat.choose m s
          ≤ ∑ s ∈ Finset.range (k + 1), Nat.choose k s * m ^ s := Finset.sum_le_sum h1
        _ = (m + 1) ^ k := by
            have := add_pow m 1 k
            simp only [one_pow, mul_one] at this
            rw [this]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact_mod_cast hcard_le
  refine ⟨hnonneg, hpt_le, hp1, fun η hη0 hη1 => ?_⟩
  let w : Fin m → Bool → ℝ := fun _ b => if b then η else 1 - η
  have hw_prob : ∀ j, ∑ b : Bool, w j b = 1 := fun _ => by simp [w]
  have hmean : ∀ j, ∑ b : Bool, w j b * signVal b = 1 - 2 * η := fun _ => by simp [w, signVal]; ring
  have hexp := sherstovWeightPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
  simp_rw [hmean] at hexp; rw [← hexp]
  have hprod_w : ∀ y : BitString m,
      ∏ j : Fin m, w j (y j) = η ^ weight y * (1 - η) ^ (m - weight y) := by
    intro y
    have hcard : #{j : Fin m | y j = false} = m - weight y := by
      simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight y
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => y j = true)]
    have hA : ∏ j ∈ Finset.univ.filter (fun j => y j = true), w j (y j) = η ^ weight y := by
      trans ∏ _j ∈ Finset.univ.filter (fun j => y j = true), η
      · exact Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
      · rw [Finset.prod_const]; rfl
    have hB : ∏ j ∈ Finset.univ.filter (fun j => ¬ y j = true), w j (y j) =
        (1 - η) ^ (m - weight y) := by
      have hnot : Finset.univ.filter (fun j : Fin m => ¬ y j = true) =
          Finset.univ.filter (fun j : Fin m => y j = false) := by ext j; simp
      rw [hnot]
      trans ∏ _j ∈ Finset.univ.filter (fun j => y j = false), (1 - η)
      · exact Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
      · rw [Finset.prod_const, hcard]
    rw [hA, hB]
  simp_rw [hprod_w, sherstovWeightPoly_signVal]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
    (t := Finset.range (m + 1))
    (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using weight_le (x := y))))]
  have hgroup : ∀ s ∈ Finset.range (m + 1),
      ∑ y ∈ Finset.univ.filter (fun y : BitString m => weight y = s),
        η ^ weight y * (1 - η) ^ (m - weight y) *
          ∏ i ∈ Finset.Icc 1 k, ((weight y : ℝ) - (i : ℝ)) =
      (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
        ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) := by
    intro s _
    have hcard_s : #{y : BitString m | weight y = s} = Nat.choose m s := by
      simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin m) s
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const,
      hcard_s, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hgroup]
  have hsplit : ∑ s ∈ Finset.range (m + 1),
        (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
          ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) =
      (Nat.factorial k : ℝ) * (1 - η) ^ m +
      ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
        (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
          ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun s => k + 1 ≤ s),
      add_comm]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        Nat.cast_zero]
      have h1 : ∀ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul, prod_Icc_eq_factorial]; ring
    · intro s hs hs0
      have hsk : s ≤ k := by have := (Finset.mem_filter.mp hs).2; omega
      rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs0, hsk⟩) (sub_self _),
        mul_zero]
    · intro h0; exfalso; apply h0
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by omega⟩
  rw [hsplit]
  constructor
  · have htail_nn : 0 ≤ ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
        (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
          ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) := by
      refine Finset.sum_nonneg fun s hs => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hη0 _)) (pow_nonneg (by linarith) _)) ?_
      refine Finset.prod_nonneg fun i hi => ?_
      have : (i : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by
        have := (Finset.mem_filter.mp hs).2; have := (Finset.mem_Icc.mp hi).2; omega)
      linarith
    linarith
  · have htail : ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) ≤
        (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := by
      have hterm_le : ∀ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) ≤
          (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
            ((Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) * η ^ (s - (k + 1)) *
              (1 - η) ^ (m - (k + 1) - (s - (k + 1)))) := by
        intro s hs
        have hsk : k + 1 ≤ s := (Finset.mem_filter.mp hs).2
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        have hfall_eq : ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) =
            (Nat.factorial k : ℝ) * (Nat.choose (s - 1) k : ℝ) := by
          have h1 : ∀ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) = ((s - i : ℕ) : ℝ) := fun i hi => by
            have := (Finset.mem_Icc.mp hi).2; rw [Nat.cast_sub (by omega)]
          rw [Finset.prod_congr rfl h1, ← Nat.cast_prod]
          have hnat : (∏ i ∈ Finset.Icc 1 k, (s - i)) = Nat.factorial k * Nat.choose (s - 1) k := by
            have hprod_desc : ∀ r : ℕ, r + 1 ≤ s →
                ∏ i ∈ Finset.Icc 1 r, (s - i) = (s - 1).descFactorial r := by
              intro r; induction r with
              | zero => intro _; simp
              | succ r ihr =>
                intro hr
                rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                rw [Finset.prod_insert (by simp), ihr (by omega), Nat.descFactorial_succ,
                  show s - 1 - r = s - (r + 1) by omega, mul_comm]
            rw [hprod_desc k hsk, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          exact_mod_cast hnat
        have hchoose_le : (Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ) ≤
            (Nat.choose m (k + 1) : ℝ) * (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) := by
          have hnat : s * Nat.choose m s * Nat.choose (s - 1) k =
              (k + 1) * Nat.choose m (k + 1) * Nat.choose (m - (k + 1)) (s - (k + 1)) := by
            have h1 : s * Nat.choose (s - 1) k = (k + 1) * Nat.choose s (k + 1) := by
              have hcm := Nat.choose_mul (n := s) (k := k + 1) (s := 1) (by omega)
              simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hcm; linarith
            have h2 := Nat.choose_mul (n := m) (k := s) (s := k + 1) hsk
            calc s * Nat.choose m s * Nat.choose (s - 1) k
                = Nat.choose m s * (s * Nat.choose (s - 1) k) := by ring
              _ = (k + 1) * (Nat.choose m s * Nat.choose s (k + 1)) := by rw [h1]; ring
              _ = (k + 1) * Nat.choose m (k + 1) * Nat.choose (m - (k + 1)) (s - (k + 1)) := by
                  rw [h2]; ring
          have hcast : (s : ℝ) * ((Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ)) =
              ((k + 1 : ℕ) : ℝ) * ((Nat.choose m (k + 1) : ℝ) *
                (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ)) := by
            have : ((s * Nat.choose m s * Nat.choose (s - 1) k : ℕ) : ℝ) =
                (((k + 1) * Nat.choose m (k + 1) *
                  Nat.choose (m - (k + 1)) (s - (k + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at this ⊢; linarith
          have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
          have hk1s : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hsk
          refine le_of_mul_le_mul_left ?_ hspos
          rw [hcast]; exact mul_le_mul_of_nonneg_right hk1s (by positivity)
        rw [hfall_eq, show η ^ s = η ^ (k + 1) * η ^ (s - (k + 1)) by
          rw [← pow_add, Nat.add_sub_of_le hsk], show m - (k + 1) - (s - (k + 1)) = m - s by omega]
        calc (Nat.choose m s : ℝ) * (η ^ (k + 1) * η ^ (s - (k + 1))) * (1 - η) ^ (m - s) *
              ((Nat.factorial k : ℝ) * (Nat.choose (s - 1) k : ℝ))
            = (Nat.factorial k : ℝ) * η ^ (k + 1) *
                ((Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ)) *
                (η ^ (s - (k + 1)) * (1 - η) ^ (m - s)) := by ring
          _ ≤ (Nat.factorial k : ℝ) * η ^ (k + 1) *
                ((Nat.choose m (k + 1) : ℝ) * (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ)) *
                (η ^ (s - (k + 1)) * (1 - η) ^ (m - s)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hchoose_le (by positivity))
                (mul_nonneg (pow_nonneg hη0 _) (pow_nonneg (by linarith) _))
          _ = _ := by ring
      calc ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s), _
          ≤ (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
              ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
                (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) * η ^ (s - (k + 1)) *
                  (1 - η) ^ (m - (k + 1) - (s - (k + 1))) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
        _ ≤ (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hkm : k + 1 ≤ m
            · have hsum_bin : ∑ j ∈ Finset.range (m - (k + 1) + 1),
                  (Nat.choose (m - (k + 1)) j : ℝ) * η ^ j * (1 - η) ^ (m - (k + 1) - j) = 1 := by
                have h := add_pow η (1 - η) (m - (k + 1))
                simp only [add_sub_cancel, one_pow] at h
                exact (Finset.sum_congr rfl fun _ _ => by ring).trans h.symm
              refine (le_of_eq (Finset.sum_bij (fun s _ => s - (k + 1))
                (fun s hs => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hs).2
                  have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega))
                (fun a ha b hb h => by
                  have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
                (fun j hj => ⟨j + (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                  have := Finset.mem_range.mp hj; omega), by omega⟩, by omega⟩)
                (fun _ _ => rfl))).trans_eq hsum_bin
            · have hemp : (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s) = ∅ := by
                ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
                  iff_false]; omega
              rw [hemp, Finset.sum_empty]; norm_num
        _ = (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := mul_one _
    have hpos : 0 < (1 - η) ^ m := pow_pos (by linarith) m
    have hrew : (Nat.factorial k : ℝ) * (1 - η) ^ m *
        (1 + η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ)) =
        (Nat.factorial k : ℝ) * (1 - η) ^ m +
        (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := by
      field_simp [hpos.ne']
    linarith

/-- Signed component `ω_signed ω b u := |ω u| + signVal b * ω u` (equals `2 * max(ω u, 0)` for
`b = false` and `2 * max(-ω u, 0)` for `b = true`). -/
def signedComponent {α : Type*} (ω : α → ℝ) (b : Bool) (u : α) : ℝ :=
  |ω u| + signVal b * ω u

lemma signedComponent_eq {α : Type*} (ω : α → ℝ) (b : Bool) (u : α) :
    signedComponent ω b u = |ω u| + signVal b * ω u := by rfl

lemma signedComponent_nonneg {α : Type*} (ω : α → ℝ) (b : Bool) (u : α) :
    0 ≤ signedComponent ω b u := by
  cases b <;> simp only [signedComponent, signVal_false, signVal_true, one_mul, neg_one_mul]
  · linarith [neg_abs_le (ω u)]
  · linarith [le_abs_self (ω u)]

lemma signedComponent_mul_disjoint {α : Type*} (ω : α → ℝ) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) (u : α) :
    signedComponent ω b₁ u * signedComponent ω b₂ u = 0 := by
  cases b₁ <;> cases b₂
  · exact absurd rfl hne
  · simp only [signedComponent, signVal_false, signVal_true, one_mul, neg_one_mul]
    have : (|ω u| + ω u) * (|ω u| + -ω u) = |ω u| ^ 2 - (ω u) ^ 2 := by ring
    rw [this, sq_abs, sub_self]
  · simp only [signedComponent, signVal_false, signVal_true, one_mul, neg_one_mul]
    have : (|ω u| + -ω u) * (|ω u| + ω u) = |ω u| ^ 2 - (ω u) ^ 2 := by ring
    rw [this, sq_abs, sub_self]
  · exact absurd rfl hne

lemma sum_signedComponent {α : Type*} [Fintype α] {ω : α → ℝ}
    (hl1 : ∑ u : α, |ω u| = 1) (hbal : ∑ u : α, ω u = 0) (b : Bool) :
    ∑ u : α, signedComponent ω b u = 1 := by
  simp only [signedComponent, Finset.sum_add_distrib, ← Finset.mul_sum, hl1, hbal, mul_zero,
    add_zero]

/-- **General Sherstov-reweighted block composition pure high degree**:
if `ψ : BitString N → ℝ` has `PureHighDegree ψ d_out`, `ω : (Fin L → Fin (T + 1)) → ℝ` has
`mvPureHighDegree ω d_in`, `α : Bool → (Fin L → Fin (T + 1)) → ℝ` is arbitrary, and `k ≤ d_out`,
then the block-composed reweighted dual on `Fin (N * L) → Fin (T + 1)`
`Φ(w) = ∑ y : BitString N, ψ y * (∏ v, signedComponent ω (y v) (blk w v)) *
  sherstovWeightPoly k (fun v => α (y v) (blk w v))`
has `mvPureHighDegree Φ ((d_out + 1 - k) * (d_in + 1) - 1)`. -/
theorem mvPureHighDegree_sherstovReweight {N L T d_out d_in k : ℕ} (hk : k ≤ d_out)
    (ψ : BitString N → ℝ) (hψ : PureHighDegree ψ d_out)
    (ω : (Fin L → Fin (T + 1)) → ℝ) (hω : mvPureHighDegree ω d_in)
    (α : Bool → (Fin L → Fin (T + 1)) → ℝ) :
    let blk : (Fin (N * L) → Fin (T + 1)) → Fin N → Fin L → Fin (T + 1) :=
      fun w v q => w (finProdFinEquiv (v, q))
    mvPureHighDegree (fun w : Fin (N * L) → Fin (T + 1) =>
      ∑ y : BitString N, ψ y * (∏ v : Fin N, signedComponent ω (y v) (blk w v)) *
        sherstovWeightPoly k (fun v => α (y v) (blk w v)))
      ((d_out + 1 - k) * (d_in + 1) - 1) := by
  classical
  intro blk
  rw [mvPureHighDegree_iff_monomial]
  intro d hd
  let blockEquiv : (Fin (N * L) → Fin (T + 1)) ≃ (Fin N → Fin L → Fin (T + 1)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have hblk_eq : ∀ w, blockEquiv w = blk w := fun w => by
    funext v q; simp [blockEquiv, blk]
  -- Expand `sherstovWeightPoly k` and push sums outside
  have hrewrite :
      ∑ w : Fin (N * L) → Fin (T + 1),
        (∑ y : BitString N, ψ y * (∏ v : Fin N, signedComponent ω (y v) (blk w v)) *
          sherstovWeightPoly k (fun v => α (y v) (blk w v))) *
        ∏ p : Fin (N * L), ((w p).1 : ℝ) ^ (d p) =
      (Nat.factorial k : ℝ) *
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin N) => S.card ≤ k),
          (-1 : ℝ) ^ (k - S.card) *
          ∑ w : Fin N → Fin L → Fin (T + 1),
            (∑ y : BitString N, ψ y *
              ∏ v : Fin N,
                (signedComponent ω (y v) (w v) *
                  if v ∈ S then (1 - α (y v) (w v)) / 2 else 1)) *
            ∏ v : Fin N, ∏ q : Fin L, ((w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q))) := by
    have hprod_w : ∀ w : Fin (N * L) → Fin (T + 1),
        ∏ p : Fin (N * L), ((w p).1 : ℝ) ^ (d p) =
        ∏ v : Fin N, ∏ q : Fin L, ((blk w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q))) := by
      intro w
      rw [← Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl), Fintype.prod_prod_type]
    have hstep1 : ∀ w : Fin (N * L) → Fin (T + 1),
        (∑ y : BitString N, ψ y * (∏ v : Fin N, signedComponent ω (y v) (blk w v)) *
          sherstovWeightPoly k (fun v => α (y v) (blk w v))) *
        ∏ p : Fin (N * L), ((w p).1 : ℝ) ^ (d p) =
        (Nat.factorial k : ℝ) *
          ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin N) => S.card ≤ k),
            (-1 : ℝ) ^ (k - S.card) *
            ((∑ y : BitString N, ψ y *
              ∏ v : Fin N, (signedComponent ω (y v) (blk w v) *
                if v ∈ S then (1 - α (y v) (blk w v)) / 2 else 1)) *
              ∏ v : Fin N, ∏ q : Fin L, ((blk w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q)))) := by
      intro w
      rw [hprod_w w]
      simp only [sherstovWeightPoly]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]
      ring
    simp_rw [hstep1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv blockEquiv _ _ (fun w => by simp [hblk_eq w])
  rw [hrewrite]
  suffices hzero : ∀ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin N) => S.card ≤ k),
      ∑ w : Fin N → Fin L → Fin (T + 1),
        (∑ y : BitString N, ψ y *
          ∏ v : Fin N,
            (signedComponent ω (y v) (w v) * if v ∈ S then (1 - α (y v) (w v)) / 2 else 1)) *
        ∏ v : Fin N, ∏ q : Fin L, ((w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q))) = 0 by
    rw [Finset.sum_eq_zero fun S hS => by rw [hzero S hS, mul_zero], mul_zero]
  intro S hS
  have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
  -- Write each factor as `P v (w v) + signVal (y v) * Q v (w v)` where `Q v = ω` for `v ∉ S`!
  let f : Fin N → Bool → (Fin L → Fin (T + 1)) → ℝ := fun v b u =>
    signedComponent ω b u * if v ∈ S then (1 - α b u) / 2 else 1
  let P : Fin N → (Fin L → Fin (T + 1)) → ℝ := fun v u =>
    if v ∈ S then (f v false u + f v true u) / 2 else |ω u|
  let Q : Fin N → (Fin L → Fin (T + 1)) → ℝ := fun v u =>
    if v ∈ S then (f v false u - f v true u) / 2 else ω u
  have hf_eq : ∀ v b u, f v b u = P v u + signVal b * Q v u := by
    intro v b u
    by_cases hv : v ∈ S
    · cases b <;> simp [P, Q, hv, signVal] <;> ring
    · simp [f, P, Q, hv, signedComponent]
  have hprod_expand : ∀ (w : Fin N → Fin L → Fin (T + 1)) (y : BitString N),
      ∏ v : Fin N, f v (y v) (w v) =
        ∑ R : Finset (Fin N), chi ℝ R y *
          ∏ v : Fin N, (if v ∈ R then Q v (w v) else P v (w v)) := by
    intro w y
    have h1 : ∏ v : Fin N, f v (y v) (w v) =
        ∏ v : Fin N, (signVal (y v) * Q v (w v) + P v (w v)) :=
      Finset.prod_congr rfl fun v _ => (hf_eq v (y v) (w v)).trans (add_comm _ _)
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [chi_eq_prod_signVal, Finset.prod_mul_distrib]
    have hcompl : (Finset.univ \ R) = Finset.univ.filter (fun v : Fin N => v ∉ R) := by
      ext v; simp
    have hsplit : ∏ v : Fin N, (if v ∈ R then Q v (w v) else P v (w v)) =
        (∏ v ∈ R, Q v (w v)) * (∏ v ∈ Finset.univ \ R, P v (w v)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ R), hcompl]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.prod_congr rfl fun v hv => by simp [hv]
      · exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    rw [hsplit]; ring
  have hsum_R : ∀ w : Fin N → Fin L → Fin (T + 1),
      (∑ y : BitString N, ψ y * ∏ v : Fin N, f v (y v) (w v)) =
        ∑ R : Finset (Fin N), innerSum ψ (chi ℝ R) *
          ∏ v : Fin N, (if v ∈ R then Q v (w v) else P v (w v)) := by
    intro w
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [innerSum_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [show ∀ (w : Fin N → Fin L → Fin (T + 1)) (y : BitString N),
      ∏ v : Fin N, (signedComponent ω (y v) (w v) *
        if v ∈ S then (1 - α (y v) (w v)) / 2 else 1) =
      ∏ v : Fin N, f v (y v) (w v) from fun _ _ => rfl, hsum_R, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases hR : R.card ≤ d_out
  · have h0 : innerSum ψ (chi ℝ R) = 0 := by
      rw [innerSum_chi_eq_two_pow_mul_fourierCoeff,
        (pureHighDegree_iff_fourierCoeff ψ d_out).mp hψ R hR, mul_zero]
    simp [h0]
  · -- `#(R \ S) ≥ d_out + 1 - k`, so by pigeonhole some `v₀ ∈ R \ S` has block degree `≤ d_in`!
    have hRS_card : d_out + 1 - k ≤ (R \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter R S
      have h2 : (R ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hex_v0 : ∃ v₀ ∈ R \ S, ∑ q : Fin L, d (finProdFinEquiv (v₀, q)) ≤ d_in := by
      by_contra hall
      push Not at hall
      have hsum_big : (R \ S).card * (d_in + 1) ≤ ∑ p : Fin (N * L), d p := by
        have h1 : (R \ S).card * (d_in + 1) ≤
            ∑ v ∈ R \ S, ∑ q : Fin L, d (finProdFinEquiv (v, q)) := by
          calc (R \ S).card * (d_in + 1)
              = ∑ _v ∈ R \ S, (d_in + 1) := by simp
            _ ≤ ∑ v ∈ R \ S, ∑ q : Fin L, d (finProdFinEquiv (v, q)) :=
                Finset.sum_le_sum fun v hv => hall v hv
        have h2 : ∑ v ∈ R \ S, ∑ q : Fin L, d (finProdFinEquiv (v, q)) ≤
            ∑ v : Fin N, ∑ q : Fin L, d (finProdFinEquiv (v, q)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h3 : ∑ v : Fin N, ∑ q : Fin L, d (finProdFinEquiv (v, q)) =
            ∑ p : Fin (N * L), d p := by
          have hpair : ∑ v : Fin N, ∑ q : Fin L, d (finProdFinEquiv (v, q)) =
              ∑ x : Fin N × Fin L, d (finProdFinEquiv x) :=
            (Fintype.sum_prod_type (fun x : Fin N × Fin L => d (finProdFinEquiv x))).symm
          rw [hpair]
          exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
        omega
      have hmul : (d_out + 1 - k) * (d_in + 1) ≤ (R \ S).card * (d_in + 1) :=
        Nat.mul_le_mul_right (d_in + 1) hRS_card
      have hpos_prod : 1 ≤ (d_out + 1 - k) * (d_in + 1) :=
        Nat.mul_pos (by omega) (Nat.succ_pos d_in)
      omega
    obtain ⟨v₀, hv₀, hv₀_deg⟩ := hex_v0
    have hv₀R : v₀ ∈ R := (Finset.mem_sdiff.mp hv₀).1
    have hv₀S : v₀ ∉ S := (Finset.mem_sdiff.mp hv₀).2
    have hfac : ∑ w : Fin N → Fin L → Fin (T + 1),
          innerSum ψ (chi ℝ R) *
            (∏ v : Fin N, (if v ∈ R then Q v (w v) else P v (w v))) *
            (∏ v : Fin N, ∏ q : Fin L, ((w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q)))) =
        innerSum ψ (chi ℝ R) *
          ∏ v : Fin N, ∑ u : Fin L → Fin (T + 1),
            (if v ∈ R then Q v u else P v u) *
              ∏ q : Fin L, ((u q).1 : ℝ) ^ (d (finProdFinEquiv (v, q))) := by
      have hstep : ∀ w : Fin N → Fin L → Fin (T + 1),
          innerSum ψ (chi ℝ R) *
            (∏ v : Fin N, (if v ∈ R then Q v (w v) else P v (w v))) *
            (∏ v : Fin N, ∏ q : Fin L, ((w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q)))) =
          innerSum ψ (chi ℝ R) *
            ∏ v : Fin N, ((if v ∈ R then Q v (w v) else P v (w v)) *
              ∏ q : Fin L, ((w v q).1 : ℝ) ^ (d (finProdFinEquiv (v, q)))) := fun w => by
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [hstep, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun v u => (if v ∈ R then Q v u else P v u) *
        ∏ q : Fin L, ((u q).1 : ℝ) ^ (d (finProdFinEquiv (v, q))))]
    rw [hfac]
    have hv₀_zero : ∑ u : Fin L → Fin (T + 1),
        (if v₀ ∈ R then Q v₀ u else P v₀ u) *
          ∏ q : Fin L, ((u q).1 : ℝ) ^ (d (finProdFinEquiv (v₀, q))) = 0 := by
      have hcongr : ∑ u : Fin L → Fin (T + 1),
            (if v₀ ∈ R then Q v₀ u else P v₀ u) *
              ∏ q : Fin L, ((u q).1 : ℝ) ^ (d (finProdFinEquiv (v₀, q))) =
          ∑ u : Fin L → Fin (T + 1),
            ω u * ∏ q : Fin L, ((u q).1 : ℝ) ^ (d (finProdFinEquiv (v₀, q))) :=
        Finset.sum_congr rfl fun u _ => by
          dsimp only [Q]
          simp only [hv₀R, hv₀S, ↓reduceIte]
      rw [hcongr]
      let d₀ : Fin L →₀ ℕ := Finsupp.onFinset Finset.univ (fun q => d (finProdFinEquiv (v₀, q)))
        (fun _ _ => Finset.mem_univ _)
      have hd₀_sum : (∑ q : Fin L, d₀ q) ≤ d_in := by simpa [d₀] using hv₀_deg
      have h0 := (mvPureHighDegree_iff_monomial ω).mp hω d₀ hd₀_sum
      simpa [d₀] using h0
    rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hv₀_zero, mul_zero]

end PaperLib.QueryComplexity
