module

public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.SatakeParamsCore
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Local Rankin–Selberg, Adjoint, and Asai Factors and Ichino–Ikeda Period Ratios

Building on `SatakeParamsCore`, this module constructs the unramified split ($\eta = 1$) and inert
($\eta = -1$) base-change Rankin–Selberg, adjoint, and twisted Asai Euler factors, together with
the normalized Ichino–Ikeda–Harris local $L$-factor ratios $\mathcal{L}^{\mathrm{split}}$,
$\mathcal{L}^{\mathrm{inert}}$, and $\mathcal{L}^{\mathrm{unr}}$ for unitary groups
$\mathrm{U}(n + 1) \times \mathrm{U}(n)$, proving Weyl/inversion symmetry, tempered reality and
strict positivity, quantitative Euler convergence bounds, rank-one/rank-two closed forms, the
Ramanujan-boundary pole counterexample `pole_at_untampered_boundary`, and finite partial Euler
product factorization.

## Main declarations

* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.splitRankinSelbergInvPoly`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.splitRankinSelbergFactor`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.splitAdjointFactor`:
  split-place ($\eta = 1$) base-change Rankin–Selberg and adjoint Euler factors, root-space
  decomposition, Weyl/inversion invariance, tempered positivity, and $1 + O(\|X\|)$ bounds.
* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.inertRankinSelbergFactor`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.inertAsaiFactor`:
  inert-place ($\eta = -1$) base-change Rankin–Selberg and twisted Asai $\mathrm{As}^{(-1)^m}$
  Euler factors, Weyl-permutation invariance, and tempered conjugate-self-dual positivity.
* `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.ichinoIkedaSplitRatio`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.ichinoIkedaInertRatio`,
  `UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler.ichinoIkedaUnramifiedRatio`:
  normalized local Ichino–Ikeda–Harris $L$-factor ratios, `ichinoIkedaRatio_perm_inv`, tempered
  positivity, $O(q^{-1/2})$ and $O(q^{-1})$ asymptotic bounds, rank-one/rank-two closed forms,
  `pole_at_untampered_boundary`, and global partial Euler product factorization.
-/

@[expose] public section

namespace UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler

open Complex Finset
open scoped Real

/-! ### Split-Place Base-Change Rankin–Selberg and Adjoint Euler Factors -/

section SplitEulerFactors

/-- Inverse polynomial of the split-place ($\eta = 1$) base-change Rankin–Selberg Euler factor:
$\prod_{i, j} (1 - X \alpha_i \beta_j)(1 - X \alpha_i^{-1} \beta_j^{-1})$. -/
noncomputable def splitRankinSelbergInvPoly {m n : ℕ} (X : ℂ) (α : Fin m → ℂ)
    (β : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - X * α i * β j) * (1 - X * (α i)⁻¹ * (β j)⁻¹)

/-- Split-place ($\eta = 1$) base-change Rankin–Selberg Euler factor
$L^{\mathrm{split}}(X, \alpha, \beta) = \prod_{i, j} (1 - X \alpha_i \beta_j)^{-1}
(1 - X \alpha_i^{-1} \beta_j^{-1})^{-1}$. -/
noncomputable def splitRankinSelbergFactor {m n : ℕ} (X : ℂ) (α : Fin m → ℂ)
    (β : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n,
    singleEulerFactor (X * α i * β j) * singleEulerFactor (X * (α i)⁻¹ * (β j)⁻¹)

theorem splitRankinSelbergFactor_def {m n : ℕ} (X : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) :
    splitRankinSelbergFactor X α β =
      ∏ i : Fin m, ∏ j : Fin n,
        singleEulerFactor (X * α i * β j) * singleEulerFactor (X * (α i)⁻¹ * (β j)⁻¹) := rfl

/-- At `X = 0`, `splitRankinSelbergInvPoly` evaluates to `1`. -/
@[simp]
theorem splitRankinSelbergInvPoly_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) :
    splitRankinSelbergInvPoly 0 α β = 1 := by simp [splitRankinSelbergInvPoly]

/-- At `X = 0`, `splitRankinSelbergFactor` evaluates to `1`. -/
@[simp]
theorem splitRankinSelbergFactor_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) :
    splitRankinSelbergFactor 0 α β = 1 := by simp [splitRankinSelbergFactor]

/-- `splitRankinSelbergFactor` is the multiplicative inverse of `splitRankinSelbergInvPoly`. -/
theorem splitRankinSelbergFactor_eq_inv_poly {m n : ℕ} (X : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) :
    splitRankinSelbergFactor X α β = (splitRankinSelbergInvPoly X α β)⁻¹ := by
  rw [splitRankinSelbergFactor, splitRankinSelbergInvPoly, ← prod_inv_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_inv_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [mul_inv, singleEulerFactor_eq_inv, singleEulerFactor_eq_inv]

/-- Weyl-permutation invariance of `splitRankinSelbergFactor` in both `α` and `β`. -/
theorem splitRankinSelbergFactor_perm {m n : ℕ} (X : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    splitRankinSelbergFactor X (α ∘ σ) (β ∘ τ) = splitRankinSelbergFactor X α β := by
  unfold splitRankinSelbergFactor
  simp only [Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  exact Fintype.prod_equiv τ _ _ fun _ ↦ rfl

/-- Contragredient-inversion invariance of `splitRankinSelbergFactor`. -/
theorem splitRankinSelbergFactor_inv {m n : ℕ} (X : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) :
    splitRankinSelbergFactor X (fun i ↦ (α i)⁻¹) (fun j ↦ (β j)⁻¹) =
      splitRankinSelbergFactor X α β := by
  unfold splitRankinSelbergFactor
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  rw [inv_inv, inv_inv, mul_comm]

/-- For real `X` with `|X| < 1` and tempered `α`, `β`, `splitRankinSelbergFactor` is real and
strictly positive. -/
theorem splitRankinSelbergFactor_real_pos {m n : ℕ} {X : ℝ} (hX : |X| < 1) {α : Fin m → ℂ}
    {β : Fin n → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    (splitRankinSelbergFactor (X : ℂ) α β).im = 0 ∧
      0 < (splitRankinSelbergFactor (X : ℂ) α β).re := by
  have heq : splitRankinSelbergFactor (X : ℂ) α β =
      ((∏ i : Fin m, ∏ j : Fin n, (‖(1 : ℂ) - (X : ℂ) * α i * β j‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [splitRankinSelbergFactor, ofReal_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [ofReal_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    have hconj : (X : ℂ) * (α i)⁻¹ * (β j)⁻¹ = starRingEnd ℂ ((X : ℂ) * α i * β j) := by
      rw [hα.inv_eq_conj i, hβ.inv_eq_conj j, map_mul, map_mul, conj_ofReal]
    rw [hconj, singleEulerFactor_mul_conj]
  rw [heq, ofReal_im, ofReal_re]
  refine ⟨rfl, prod_pos fun i _ ↦ prod_pos fun j _ ↦ ?_⟩
  have hnorm_lt : ‖(X : ℂ) * α i * β j‖ < 1 := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hα.norm_eq_one i, hβ.norm_eq_one j,
      mul_one, mul_one]
    exact hX
  have hnpos : 0 < ‖(1 : ℂ) - (X : ℂ) * α i * β j‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm_lt
    exact lt_irrefl (1 : ℝ) hnorm_lt
  positivity

/-- Nonvanishing of `splitRankinSelbergFactor` in the unit disk `‖X‖ < 1` for tempered `α`, `β`. -/
theorem splitRankinSelbergFactor_ne_zero {m n : ℕ} {X : ℂ} (hX : ‖X‖ < 1) {α : Fin m → ℂ}
    {β : Fin n → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    splitRankinSelbergFactor X α β ≠ 0 := by
  rw [splitRankinSelbergFactor]
  refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ ?_
  refine mul_ne_zero (singleEulerFactor_ne_zero_of_norm_lt_one ?_)
    (singleEulerFactor_ne_zero_of_norm_lt_one ?_)
  · rw [norm_mul, norm_mul, hα.norm_eq_one i, hβ.norm_eq_one j, mul_one, mul_one]
    exact hX
  · rw [norm_mul, norm_mul, norm_inv, norm_inv, hα.norm_eq_one i, hβ.norm_eq_one j, inv_one,
      mul_one, mul_one]
    exact hX

private lemma norm_splitRankinSelbergFactor_le_pow {m n : ℕ} {X : ℂ} {r : ℝ} (hr1 : r < 1)
    (hX : ‖X‖ ≤ r) {α : Fin m → ℂ} {β : Fin n → ℂ} (hα : IsTemperedSatake α)
    (hβ : IsTemperedSatake β) :
    ‖splitRankinSelbergFactor X α β - 1‖ ≤ (1 + r / (1 - r)) ^ (2 * m * n) - 1 := by
  let P := (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin n))
  rw [splitRankinSelbergFactor, ← prod_product', prod_mul_distrib, Nat.mul_assoc, Nat.two_mul]
  have h1 := norm_prod_sub_one_le_pow P
    (fun p ↦ singleEulerFactor (X * α p.1 * β p.2)) fun p _ ↦ by
      refine norm_singleEulerFactor_le_rho hr1 ?_
      rw [norm_mul, norm_mul, hα.norm_eq_one p.1, hβ.norm_eq_one p.2, mul_one, mul_one]
      exact hX
  have h2 := norm_prod_sub_one_le_pow P
    (fun p ↦ singleEulerFactor (X * (α p.1)⁻¹ * (β p.2)⁻¹)) fun p _ ↦ by
      refine norm_singleEulerFactor_le_rho hr1 ?_
      rw [norm_mul, norm_mul, norm_inv, norm_inv, hα.norm_eq_one p.1, hβ.norm_eq_one p.2, inv_one,
        mul_one, mul_one]
      exact hX
  have hcard : P.card = m * n := by simp [P]
  rw [hcard] at h1 h2
  exact norm_mul_sub_one_le_pow h1 h2

/-- Quantitative Euler convergence estimate
`‖splitRankinSelbergFactor X α β - 1‖ ≤ 4 * m * n * ‖X‖` whenever `1 ≤ m`, `1 ≤ n`, and
`(2 * m * n) * ‖X‖ ≤ 1 / 2` for tempered `α`, `β`. -/
theorem norm_splitRankinSelbergFactor_sub_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {X : ℂ}
    (hX : ((2 * m * n : ℕ) : ℝ) * ‖X‖ ≤ 1 / 2) {α : Fin m → ℂ} {β : Fin n → ℂ}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    ‖splitRankinSelbergFactor X α β - 1‖ ≤ 4 * (m : ℝ) * (n : ℝ) * ‖X‖ := by
  have hN : 1 ≤ 2 * m * n := by nlinarith [Nat.mul_le_mul hm hn]
  have hr0 : 0 ≤ ‖X‖ := norm_nonneg X
  have hr1 : ‖X‖ < 1 := by
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ (2 * m * n : ℕ)) hr0]
  have hpow := norm_splitRankinSelbergFactor_le_pow hr1 (le_refl ‖X‖) hα hβ
  have hlin := inv_one_sub_pow_sub_one_le hN hr0 hX
  have hcast : 2 * ((2 * m * n : ℕ) : ℝ) * ‖X‖ = 4 * (m : ℝ) * (n : ℝ) * ‖X‖ := by
    push_cast
    ring
  linarith

/-- Concrete evaluation witness for `splitRankinSelbergInvPoly` and `splitRankinSelbergFactor` on
`α = ![1, 1]`, `β = ![1]` at `X = 1 / 2`. -/
theorem splitRankinSelberg_ones_witness :
    splitRankinSelbergInvPoly (1 / 2 : ℂ) ![1, 1] ![1] = (1 / 16 : ℂ) ∧
      splitRankinSelbergFactor (1 / 2 : ℂ) ![1, 1] ![1] = 16 := by
  have hp : splitRankinSelbergInvPoly (1 / 2 : ℂ) ![1, 1] ![1] = (1 / 16 : ℂ) := by
    rw [splitRankinSelbergInvPoly, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    norm_num
  refine ⟨hp, ?_⟩
  rw [splitRankinSelbergFactor_eq_inv_poly, hp]
  norm_num

/-- Concrete evaluation witness for `splitRankinSelbergInvPoly` and `splitRankinSelbergFactor` on
`α = ![I, -I]`, `β = ![1]` at `X = 1 / 2`. -/
theorem splitRankinSelberg_imagPair_witness :
    splitRankinSelbergInvPoly (1 / 2 : ℂ) ![Complex.I, -Complex.I] ![1] = (25 / 16 : ℂ) ∧
      splitRankinSelbergFactor (1 / 2 : ℂ) ![Complex.I, -Complex.I] ![1] = (16 / 25 : ℂ) := by
  have hp :
      splitRankinSelbergInvPoly (1 / 2 : ℂ) ![Complex.I, -Complex.I] ![1] = (25 / 16 : ℂ) := by
    rw [splitRankinSelbergInvPoly, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one, inv_I, inv_neg,
      neg_neg]
    have h1 := one_sub_mul_I_pair (1 / 2 : ℂ)
    rw [h1, mul_comm (1 - (1 / 2 : ℂ) * -Complex.I), h1]
    norm_num
  refine ⟨hp, ?_⟩
  rw [splitRankinSelbergFactor_eq_inv_poly, hp]
  norm_num

/-- Split-place ($\eta = 1$) adjoint Euler factor
$L^{\mathrm{Ad}}_{\mathrm{split}}(t, \alpha) =
\prod_{i, i'} (1 - t \alpha_i \alpha_{i'}^{-1})^{-1}$. -/
noncomputable def splitAdjointFactor {m : ℕ} (t : ℂ) (α : Fin m → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ i' : Fin m, singleEulerFactor (t * α i * (α i')⁻¹)

theorem splitAdjointFactor_def {m : ℕ} (t : ℂ) (α : Fin m → ℂ) :
    splitAdjointFactor t α =
      ∏ i : Fin m, ∏ i' : Fin m, singleEulerFactor (t * α i * (α i')⁻¹) := rfl

/-- At `t = 0`, `splitAdjointFactor` evaluates to `1`. -/
@[simp]
theorem splitAdjointFactor_zero {m : ℕ} (α : Fin m → ℂ) : splitAdjointFactor 0 α = 1 := by
  simp [splitAdjointFactor]

/-- Diagonal / root-space factorization of `splitAdjointFactor`:
$L^{\mathrm{Ad}}_{\mathrm{split}}(t, \alpha) = (1 - t)^{-m} \prod_{i \neq i'}
(1 - t \alpha_i \alpha_{i'}^{-1})^{-1}$ whenever `IsNonvanishingSatake α`. -/
theorem splitAdjointFactor_eq_diag_mul_offDiag {m : ℕ} (t : ℂ) {α : Fin m → ℂ}
    (hα : IsNonvanishingSatake α) :
    splitAdjointFactor t α =
      ((1 - t)⁻¹) ^ m *
        ∏ p ∈ (univ : Finset (Fin m)).offDiag, singleEulerFactor (t * α p.1 * (α p.2)⁻¹) := by
  have huniv :
      (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m)) =
        (univ : Finset (Fin m)).diag ∪ (univ : Finset (Fin m)).offDiag := by
    ext p
    simp
  have hdisj : Disjoint (univ : Finset (Fin m)).diag (univ : Finset (Fin m)).offDiag := by
    simp [disjoint_left]
  rw [splitAdjointFactor, ← prod_product', huniv, prod_union hdisj]
  congr 1
  have hdiag :
      ∏ p ∈ (univ : Finset (Fin m)).diag, singleEulerFactor (t * α p.1 * (α p.2)⁻¹) =
        ∏ _i : Fin m, (1 - t)⁻¹ := by
    refine prod_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq (by rw [← (mem_diag.mp hp₁).2, ← (mem_diag.mp hp₂).2, heq])
    · intro i _
      exact ⟨(i, i), mem_diag.mpr ⟨mem_univ i, rfl⟩, rfl⟩
    · intro p hp
      rw [← (mem_diag.mp hp).2, mul_assoc, mul_inv_cancel₀ (hα.ne_zero p.1), mul_one,
        singleEulerFactor_eq_inv]
  rw [hdiag, prod_const, card_univ, Fintype.card_fin]

/-- Weyl-permutation invariance of `splitAdjointFactor`. -/
theorem splitAdjointFactor_perm {m : ℕ} (t : ℂ) (α : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    splitAdjointFactor t (α ∘ σ) = splitAdjointFactor t α := by
  unfold splitAdjointFactor
  simp only [Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Contragredient-inversion invariance of `splitAdjointFactor` under `α ↦ α⁻¹`. -/
theorem splitAdjointFactor_inv {m : ℕ} (t : ℂ) (α : Fin m → ℂ) :
    splitAdjointFactor t (fun i ↦ (α i)⁻¹) = splitAdjointFactor t α := by
  unfold splitAdjointFactor
  rw [prod_comm]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun i' _ ↦ ?_
  rw [inv_inv]
  ring_nf

/-- For real `t` with `|t| < 1` and tempered `α`, `splitAdjointFactor` is real and strictly
positive. -/
theorem splitAdjointFactor_real_pos {m : ℕ} {t : ℝ} (ht : |t| < 1) {α : Fin m → ℂ}
    (hα : IsTemperedSatake α) :
    (splitAdjointFactor (t : ℂ) α).im = 0 ∧ 0 < (splitAdjointFactor (t : ℂ) α).re := by
  rw [splitAdjointFactor, ← prod_product']
  refine prod_im_eq_zero_and_re_pos_of_involution
    ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m)))
    (fun p ↦ (p.2, p.1))
    (fun p ↦ singleEulerFactor ((t : ℂ) * α p.1 * (α p.2)⁻¹))
    (fun _ _ ↦ by simp) (fun p _ ↦ Prod.ext rfl rfl) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · rw [conj_singleEulerFactor]
    congr 1
    rw [hα.inv_eq_conj p.1, hα.inv_eq_conj p.2, map_mul, map_mul, conj_ofReal, conj_conj]
    ring
  · apply singleEulerFactor_re_pos_of_norm_lt_one
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, hα.norm_eq_one p.1,
      hα.norm_eq_one p.2, inv_one, mul_one, mul_one]
    exact ht

/-- Nonvanishing of `splitAdjointFactor` in the unit disk `‖t‖ < 1` for tempered `α`. -/
theorem splitAdjointFactor_ne_zero {m : ℕ} {t : ℂ} (ht : ‖t‖ < 1) {α : Fin m → ℂ}
    (hα : IsTemperedSatake α) : splitAdjointFactor t α ≠ 0 := by
  rw [splitAdjointFactor]
  refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun i' _ ↦ ?_
  apply singleEulerFactor_ne_zero_of_norm_lt_one
  rw [norm_mul, norm_mul, norm_inv, hα.norm_eq_one i, hα.norm_eq_one i', inv_one, mul_one, mul_one]
  exact ht

private lemma splitAdjointFactor_imagPair_eq (s : ℂ) :
    splitAdjointFactor s ![Complex.I, -Complex.I] = ((1 - s)⁻¹ * (1 + s)⁻¹) ^ 2 := by
  rw [splitAdjointFactor, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_I, inv_neg, neg_neg,
    singleEulerFactor_eq_inv]
  have h1 : s * Complex.I * -Complex.I = s := by
    calc
      s * Complex.I * -Complex.I = -s * (Complex.I * Complex.I) := by ring
      _ = -s * (-1) := by rw [I_mul_I]
      _ = s := by ring
  have h2 : s * Complex.I * Complex.I = -s := by
    calc
      s * Complex.I * Complex.I = s * (Complex.I * Complex.I) := by ring
      _ = s * (-1) := by rw [I_mul_I]
      _ = -s := by ring
  have h3 : s * -Complex.I * -Complex.I = -s := by
    calc
      s * -Complex.I * -Complex.I = s * (Complex.I * Complex.I) := by ring
      _ = s * (-1) := by rw [I_mul_I]
      _ = -s := by ring
  have h4 : s * -Complex.I * Complex.I = s := by
    calc
      s * -Complex.I * Complex.I = -s * (Complex.I * Complex.I) := by ring
      _ = -s * (-1) := by rw [I_mul_I]
      _ = s := by ring
  rw [h1, h2, h3, h4, sub_neg_eq_add]
  ring

/-- Concrete evaluation witness for `splitAdjointFactor` on `α = ![1]` at `t = 1 / 4`. -/
theorem splitAdjointFactor_one_witness : splitAdjointFactor (1 / 4 : ℂ) ![1] = (4 / 3 : ℂ) := by
  rw [splitAdjointFactor, Fin.prod_univ_one, Fin.prod_univ_one, singleEulerFactor_eq_inv]
  norm_num

/-- Concrete evaluation witness for `splitAdjointFactor` on `α = ![I, -I]` at `t = 1 / 5`. -/
theorem splitAdjointFactor_imagPair_witness :
    splitAdjointFactor (1 / 5 : ℂ) ![Complex.I, -Complex.I] = (625 / 576 : ℂ) := by
  rw [splitAdjointFactor_imagPair_eq]
  norm_num

end SplitEulerFactors

/-! ### Inert-Place Base-Change Rankin–Selberg and Twisted Asai Euler Factors -/

section InertEulerFactors

/-- Inert-place ($\eta = -1$) base-change Rankin–Selberg Euler factor
$L^{\mathrm{inert}}(Y, \Gamma, \Lambda) = \prod_{i, j} (1 - Y \Gamma_i \Lambda_j)^{-1}$
($Y = q_{E_v}^{-s} = q^{-2s}$, so $Y = q^{-1}$ at $s = 1 / 2$). -/
noncomputable def inertRankinSelbergFactor {m n : ℕ} (Y : ℂ) (Γ : Fin m → ℂ)
    (Λ : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, singleEulerFactor (Y * Γ i * Λ j)

theorem inertRankinSelbergFactor_def {m n : ℕ} (Y : ℂ) (Γ : Fin m → ℂ) (Λ : Fin n → ℂ) :
    inertRankinSelbergFactor Y Γ Λ =
      ∏ i : Fin m, ∏ j : Fin n, singleEulerFactor (Y * Γ i * Λ j) := rfl

/-- At `Y = 0`, `inertRankinSelbergFactor` evaluates to `1`. -/
@[simp]
theorem inertRankinSelbergFactor_zero {m n : ℕ} (Γ : Fin m → ℂ) (Λ : Fin n → ℂ) :
    inertRankinSelbergFactor 0 Γ Λ = 1 := by simp [inertRankinSelbergFactor]

/-- Weyl-permutation invariance of `inertRankinSelbergFactor` in both `Γ` and `Λ`. -/
theorem inertRankinSelbergFactor_perm {m n : ℕ} (Y : ℂ) (Γ : Fin m → ℂ) (Λ : Fin n → ℂ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    inertRankinSelbergFactor Y (Γ ∘ σ) (Λ ∘ τ) = inertRankinSelbergFactor Y Γ Λ := by
  unfold inertRankinSelbergFactor
  simp only [Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  exact Fintype.prod_equiv τ _ _ fun _ ↦ rfl

/-- For real `Y` with `|Y| < 1` and tempered conjugate-self-dual parameters `Γ`, `Λ`,
`inertRankinSelbergFactor` is real and strictly positive. -/
theorem inertRankinSelbergFactor_real_pos {m n : ℕ} {Y : ℝ} (hY : |Y| < 1) {Γ : Fin m → ℂ}
    {Λ : Fin n → ℂ} (hΓ_temp : IsTemperedSatake Γ) (hΓ_sd : IsConjugateSelfDualSatake Γ)
    (hΛ_temp : IsTemperedSatake Λ) (hΛ_sd : IsConjugateSelfDualSatake Λ) :
    (inertRankinSelbergFactor (Y : ℂ) Γ Λ).im = 0 ∧
      0 < (inertRankinSelbergFactor (Y : ℂ) Γ Λ).re := by
  rw [inertRankinSelbergFactor, ← prod_product']
  refine prod_im_eq_zero_and_re_pos_of_involution
    ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin n)))
    (fun p ↦ (Fin.rev p.1, Fin.rev p.2))
    (fun p ↦ singleEulerFactor ((Y : ℂ) * Γ p.1 * Λ p.2))
    (fun _ _ ↦ by simp)
    (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
    (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · rw [conj_singleEulerFactor]
    congr 1
    rw [hΓ_sd.rev_eq_conj hΓ_temp p.1, hΛ_sd.rev_eq_conj hΛ_temp p.2, map_mul, map_mul,
      conj_ofReal]
  · apply singleEulerFactor_re_pos_of_norm_lt_one
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hΓ_temp.norm_eq_one p.1,
      hΛ_temp.norm_eq_one p.2, mul_one, mul_one]
    exact hY

/-- Nonvanishing of `inertRankinSelbergFactor` in the unit disk `‖Y‖ < 1` for tempered `Γ`, `Λ`. -/
theorem inertRankinSelbergFactor_ne_zero {m n : ℕ} {Y : ℂ} (hY : ‖Y‖ < 1) {Γ : Fin m → ℂ}
    {Λ : Fin n → ℂ} (hΓ : IsTemperedSatake Γ) (hΛ : IsTemperedSatake Λ) :
    inertRankinSelbergFactor Y Γ Λ ≠ 0 := by
  rw [inertRankinSelbergFactor]
  refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ ?_
  apply singleEulerFactor_ne_zero_of_norm_lt_one
  rw [norm_mul, norm_mul, hΓ.norm_eq_one i, hΛ.norm_eq_one j, mul_one, mul_one]
  exact hY

/-- Concrete evaluation witness for `inertRankinSelbergFactor` on `Γ = ![1, 1]`, `Λ = ![1]` at
`Y = 1 / 5`. -/
theorem inertRankinSelbergFactor_ones_witness :
    inertRankinSelbergFactor (1 / 5 : ℂ) ![1, 1] ![1] = (25 / 16 : ℂ) := by
  rw [inertRankinSelbergFactor, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one,
    singleEulerFactor_eq_inv, singleEulerFactor_eq_inv]
  norm_num

/-- Concrete evaluation witness for `inertRankinSelbergFactor` on `Γ = ![I, -I]`, `Λ = ![1]` at
`Y = 1 / 5`. -/
theorem inertRankinSelbergFactor_imagPair_witness :
    inertRankinSelbergFactor (1 / 5 : ℂ) ![Complex.I, -Complex.I] ![1] = (25 / 26 : ℂ) := by
  rw [inertRankinSelbergFactor, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, singleEulerFactor_eq_inv,
    ← mul_inv]
  rw [one_sub_mul_I_pair]
  norm_num

/-- Inert-place ($\eta = -1$) twisted Asai Euler factor
$L^{\mathrm{As}}(t, \varepsilon, \Gamma) =
\left(\prod_i (1 - \varepsilon t \Gamma_i)^{-1}\right)
\prod_{i < k} (1 - t^2 \Gamma_i \Gamma_k)^{-1}$ ($\varepsilon = (-1)^m$ for the adjoint of
$\mathrm{U}(m)$). -/
noncomputable def inertAsaiFactor {m : ℕ} (t : ℂ) (ε : ℤ) (Γ : Fin m → ℂ) : ℂ :=
  (∏ i : Fin m, singleEulerFactor ((ε : ℂ) * t * Γ i)) *
    ∏ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
      singleEulerFactor (t ^ 2 * Γ p.1 * Γ p.2)

theorem inertAsaiFactor_def {m : ℕ} (t : ℂ) (ε : ℤ) (Γ : Fin m → ℂ) :
    inertAsaiFactor t ε Γ =
      (∏ i : Fin m, singleEulerFactor ((ε : ℂ) * t * Γ i)) *
        ∏ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
          singleEulerFactor (t ^ 2 * Γ p.1 * Γ p.2) := rfl

/-- At `t = 0`, `inertAsaiFactor` evaluates to `1`. -/
@[simp]
theorem inertAsaiFactor_zero {m : ℕ} (ε : ℤ) (Γ : Fin m → ℂ) : inertAsaiFactor 0 ε Γ = 1 := by
  simp [inertAsaiFactor]

private lemma orderedPairMap_invol {m : ℕ} (σ : Equiv.Perm (Fin m)) {p : Fin m × Fin m}
    (hp : p.1 < p.2) :
    (let q := if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
     if σ.symm q.1 < σ.symm q.2 then (σ.symm q.1, σ.symm q.2)
     else (σ.symm q.2, σ.symm q.1)) = p := by
  dsimp only
  split_ifs with h1 h2 h3
  · exact Prod.ext (σ.symm_apply_apply p.1) (σ.symm_apply_apply p.2)
  · exfalso
    rw [σ.symm_apply_apply, σ.symm_apply_apply] at h2
    exact h2 hp
  · exfalso
    rw [σ.symm_apply_apply, σ.symm_apply_apply] at h3
    exact lt_asymm hp h3
  · exact Prod.ext (σ.symm_apply_apply p.1) (σ.symm_apply_apply p.2)

/-- Weyl-permutation invariance of `inertAsaiFactor`. -/
theorem inertAsaiFactor_perm {m : ℕ} (t : ℂ) (ε : ℤ) (Γ : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    inertAsaiFactor t ε (Γ ∘ σ) = inertAsaiFactor t ε Γ := by
  unfold inertAsaiFactor
  simp only [Function.comp_apply]
  congr 1
  · exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  · let S : Finset (Fin m × Fin m) := (univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
    let ϕ : Equiv.Perm (Fin m) → Fin m × Fin m → Fin m × Fin m :=
      fun τ p ↦ if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
    have hmaps : ∀ (τ : Equiv.Perm (Fin m)) (p : Fin m × Fin m), p ∈ S → ϕ τ p ∈ S :=
      fun τ p hp ↦ by
        have hlt : p.1 < p.2 := (mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun heq ↦ ne_of_lt hlt (τ.injective heq)
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [ϕ]
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    refine prod_bij (fun p _ ↦ ϕ σ p) (hmaps σ) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hleft₁ := orderedPairMap_invol σ (mem_filter.mp hp₁).2
      have hleft₂ := orderedPairMap_invol σ (mem_filter.mp hp₂).2
      change ϕ σ.symm (ϕ σ p₁) = p₁ at hleft₁
      change ϕ σ.symm (ϕ σ p₂) = p₂ at hleft₂
      rw [← hleft₁, ← hleft₂, heq]
    · intro q hq
      exact ⟨ϕ σ.symm q, hmaps σ.symm q hq, by
        simpa [ϕ] using orderedPairMap_invol σ.symm (mem_filter.mp hq).2⟩
    · intro p _
      dsimp only [ϕ]
      split_ifs
      · rfl
      · congr 1
        ring

/-- For real `t` with `|t| < 1`, `ε ^ 2 = 1`, and tempered conjugate-self-dual `Γ`,
`inertAsaiFactor` is real and strictly positive. -/
theorem inertAsaiFactor_real_pos {m : ℕ} {t : ℝ} (ht : |t| < 1) {ε : ℤ} (hε : ε ^ 2 = 1)
    {Γ : Fin m → ℂ} (hΓ_temp : IsTemperedSatake Γ) (hΓ_sd : IsConjugateSelfDualSatake Γ) :
    (inertAsaiFactor (t : ℂ) ε Γ).im = 0 ∧ 0 < (inertAsaiFactor (t : ℂ) ε Γ).re := by
  rw [inertAsaiFactor]
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
    exact eta_abs_eq_one hε
  obtain ⟨him₁, hpos₁⟩ := prod_im_eq_zero_and_re_pos_of_involution
    (univ : Finset (Fin m)) Fin.rev (fun i ↦ singleEulerFactor ((ε : ℂ) * (t : ℂ) * Γ i))
    (fun _ _ ↦ mem_univ _) (fun i _ ↦ Fin.rev_rev i)
    (fun i _ ↦ by
      rw [conj_singleEulerFactor, hΓ_sd.rev_eq_conj hΓ_temp i, map_mul, map_mul, conj_ofReal,
        ← ofReal_intCast, conj_ofReal])
    (fun i _ ↦ by
      apply singleEulerFactor_re_pos_of_norm_lt_one
      rw [norm_mul, norm_mul, hε_norm, norm_real, Real.norm_eq_abs, hΓ_temp.norm_eq_one i,
        one_mul, mul_one]
      exact ht)
  obtain ⟨him₂, hpos₂⟩ := prod_im_eq_zero_and_re_pos_of_involution
    ((univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2))
    (fun p ↦ (Fin.rev p.2, Fin.rev p.1))
    (fun p ↦ singleEulerFactor ((t : ℂ) ^ 2 * Γ p.1 * Γ p.2))
    (fun p hp ↦ by
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [Fin.lt_def, Fin.val_rev] at hlt ⊢
      omega)
    (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
    (fun p _ ↦ by
      rw [conj_singleEulerFactor]
      congr 1
      rw [hΓ_sd.rev_eq_conj hΓ_temp p.2, hΓ_sd.rev_eq_conj hΓ_temp p.1, map_mul, map_mul, map_pow,
        conj_ofReal]
      ring)
    (fun p _ ↦ by
      apply singleEulerFactor_re_pos_of_norm_lt_one
      rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, hΓ_temp.norm_eq_one p.1,
        hΓ_temp.norm_eq_one p.2, mul_one, mul_one]
      nlinarith [abs_nonneg t])
  exact mul_pos_re_zero_im him₁ hpos₁ him₂ hpos₂

/-- Nonvanishing of `inertAsaiFactor` in the unit disk `‖t‖ < 1` for `ε ^ 2 = 1` and tempered `Γ`.
-/
theorem inertAsaiFactor_ne_zero {m : ℕ} {t : ℂ} (ht : ‖t‖ < 1) {ε : ℤ} (hε : ε ^ 2 = 1)
    {Γ : Fin m → ℂ} (hΓ : IsTemperedSatake Γ) : inertAsaiFactor t ε Γ ≠ 0 := by
  rw [inertAsaiFactor]
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
    exact eta_abs_eq_one hε
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ ?_) (prod_ne_zero_iff.mpr fun p _ ↦ ?_)
  · apply singleEulerFactor_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, hε_norm, hΓ.norm_eq_one i, one_mul, mul_one]
    exact ht
  · apply singleEulerFactor_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, norm_pow, hΓ.norm_eq_one p.1, hΓ.norm_eq_one p.2, mul_one, mul_one]
    nlinarith [norm_nonneg t]

/-- Rank-one evaluation of `inertAsaiFactor` (`m = 1`). -/
@[simp]
theorem inertAsaiFactor_rankOne (t : ℂ) (ε : ℤ) (Γ : Fin 1 → ℂ) :
    inertAsaiFactor t ε Γ = (1 - (ε : ℂ) * t * Γ 0)⁻¹ := by
  rw [inertAsaiFactor, Fin.prod_univ_one, singleEulerFactor_eq_inv]
  have hempty : ((univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2)) = ∅ := by
    ext p
    simp [Subsingleton.elim p.1 p.2]
  rw [hempty, prod_empty, mul_one]

/-- Rank-two evaluation of `inertAsaiFactor` (`m = 2`). -/
theorem inertAsaiFactor_rankTwo (t : ℂ) (ε : ℤ) (Γ : Fin 2 → ℂ) :
    inertAsaiFactor t ε Γ =
      (1 - (ε : ℂ) * t * Γ 0)⁻¹ * (1 - (ε : ℂ) * t * Γ 1)⁻¹ * (1 - t ^ 2 * Γ 0 * Γ 1)⁻¹ := by
  rw [inertAsaiFactor, Fin.prod_univ_two, singleEulerFactor_eq_inv, singleEulerFactor_eq_inv]
  have hsingleton :
      ((univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)) =
        {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨i, k⟩
    fin_cases i
    · fin_cases k
      · simp
      · simp
    · fin_cases k
      · simp
      · simp
  rw [hsingleton, prod_singleton, singleEulerFactor_eq_inv, mul_assoc]

/-- Concrete evaluation witness for `inertAsaiFactor` on `Γ = ![1]` (`m = 1, ε = -1, t = 1 / 5`).
-/
theorem inertAsaiFactor_rankOne_witness :
    inertAsaiFactor (1 / 5 : ℂ) (-1) ![1] = (5 / 6 : ℂ) := by
  rw [inertAsaiFactor_rankOne]
  norm_num

/-- Concrete evaluation witness for `inertAsaiFactor` on `Γ = ![1, 1]` (`m = 2, ε = 1, t = 1 / 5`).
-/
theorem inertAsaiFactor_rankTwo_witness :
    inertAsaiFactor (1 / 5 : ℂ) 1 ![1, 1] = (625 / 384 : ℂ) := by
  rw [inertAsaiFactor_rankTwo]
  norm_num

end InertEulerFactors

/-! ### Normalized Local Ichino–Ikeda–Harris Ratios, Positivity, Asymptotics, and Sharpness -/

section IchinoIkedaRatio

private lemma sqrt_inv_and_inv_lt_one {q : ℝ} (hq : 1 < q) :
    0 < (Real.sqrt q)⁻¹ ∧ (Real.sqrt q)⁻¹ < 1 ∧ 0 < q⁻¹ ∧ q⁻¹ < 1 := by
  have hsq_gt : 1 < Real.sqrt q := by
    have hpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hsq_gt,
    inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hq⟩

/-- Normalized split-place ($\eta = 1$) unramified Ichino–Ikeda–Harris local $L$-factor ratio
$\mathcal{L}^{\mathrm{split}}(q, \alpha, \beta)$. -/
noncomputable def ichinoIkedaSplitRatio {n : ℕ} (q : ℝ) (α : Fin (n + 1) → ℂ)
    (β : Fin n → ℂ) : ℂ :=
  grossMotiveDelta (n + 1) q 1 *
    splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) α β /
      (splitAdjointFactor ((q : ℂ)⁻¹) α * splitAdjointFactor ((q : ℂ)⁻¹) β)

theorem ichinoIkedaSplitRatio_def {n : ℕ} (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    ichinoIkedaSplitRatio q α β =
      grossMotiveDelta (n + 1) q 1 *
        splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) α β /
          (splitAdjointFactor ((q : ℂ)⁻¹) α * splitAdjointFactor ((q : ℂ)⁻¹) β) := rfl

/-- Simultaneous Weyl-permutation and contragredient-inversion symmetry of
`ichinoIkedaSplitRatio`. -/
theorem ichinoIkedaRatio_perm_inv {n : ℕ} (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) :
    ichinoIkedaSplitRatio q (α ∘ σ) (β ∘ τ) = ichinoIkedaSplitRatio q α β ∧
      ichinoIkedaSplitRatio q (fun i ↦ (α i)⁻¹) (fun j ↦ (β j)⁻¹) =
        ichinoIkedaSplitRatio q α β :=
  ⟨by simp only [ichinoIkedaSplitRatio, splitRankinSelbergFactor_perm, splitAdjointFactor_perm],
   by simp only [ichinoIkedaSplitRatio, splitRankinSelbergFactor_inv, splitAdjointFactor_inv]⟩

/-- For `1 < q` and tempered `α`, `β`, `ichinoIkedaSplitRatio q α β` is real and strictly positive.
-/
theorem ichinoIkedaSplitRatio_real_pos {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin (n + 1) → ℂ}
    {β : Fin n → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    (ichinoIkedaSplitRatio q α β).im = 0 ∧ 0 < (ichinoIkedaSplitRatio q α β).re := by
  obtain ⟨hsq0, _, hq0, _⟩ := sqrt_inv_and_inv_lt_one hq
  have hrs := splitRankinSelbergFactor_real_pos (X := (Real.sqrt q)⁻¹) (by rwa [abs_of_pos hsq0])
    hα hβ
  have had_a := splitAdjointFactor_real_pos (t := q⁻¹) (by rwa [abs_of_pos hq0]) hα
  have had_b := splitAdjointFactor_real_pos (t := q⁻¹) (by rwa [abs_of_pos hq0]) hβ
  rw [ichinoIkedaSplitRatio, ← ofReal_inv, ← ofReal_inv]
  obtain ⟨hnum_im, hnum_re⟩ := mul_pos_re_zero_im (grossMotiveDelta_im_eq_zero (n + 1) q 1)
    (grossMotiveDelta_real_pos hq (by norm_num) (n + 1)) hrs.1 hrs.2
  obtain ⟨hden_im, hden_re⟩ := mul_pos_re_zero_im had_a.1 had_a.2 had_b.1 had_b.2
  exact div_pos_re_zero_im hnum_im hnum_re hden_im hden_re

/-- Nonvanishing of `ichinoIkedaSplitRatio` for `1 < q` and tempered `α`, `β`. -/
theorem ichinoIkedaSplitRatio_ne_zero {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin (n + 1) → ℂ}
    {β : Fin n → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    ichinoIkedaSplitRatio q α β ≠ 0 := fun h0 ↦ by
  have hpos := (ichinoIkedaSplitRatio_real_pos hq hα hβ).2
  rw [h0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Quantitative central-point convergence estimate for `ichinoIkedaSplitRatio`: for `1 < q` and
tempered `α`, `β` with `(4 n^2 + 5 n + 2) q^{-1/2} ≤ 1 / 2`,
`‖ichinoIkedaSplitRatio q α β - 1‖ ≤ 2 (4 n^2 + 5 n + 2) q^{-1/2}`. -/
theorem norm_ichinoIkedaSplitRatio_sub_one_le {n : ℕ} {q : ℝ} (hq : 1 < q)
    (hsmall : ((4 * n ^ 2 + 5 * n + 2 : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ≤ 1 / 2)
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    ‖ichinoIkedaSplitRatio q α β - 1‖ ≤
      2 * ((4 * n ^ 2 + 5 * n + 2 : ℕ) : ℝ) * (Real.sqrt q)⁻¹ := by
  obtain ⟨hr0, hr1, _, _⟩ := sqrt_inv_and_inv_lt_one hq
  let r : ℝ := (Real.sqrt q)⁻¹
  have hqinv_le_r : q⁻¹ ≤ r := by
    have hsq_eq : r ^ 2 = q⁻¹ := by
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt (by linarith)]
    rw [← hsq_eq]
    nlinarith
  have hb_delta := norm_grossMotiveDelta_le_pow hq hr1 hqinv_le_r (η := 1) (by norm_num) (n + 1)
  have hb_rs :
      ‖splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) α β - 1‖ ≤
        (1 + r / (1 - r)) ^ (2 * (n + 1) * n) - 1 := by
    refine norm_splitRankinSelbergFactor_le_pow hr1 ?_ hα hβ
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
  have hb_ad : ∀ {m : ℕ} {γ : Fin m → ℂ}, IsTemperedSatake γ →
      ‖(splitAdjointFactor ((q : ℂ)⁻¹) γ)⁻¹ - 1‖ ≤ (1 + r / (1 - r)) ^ (m ^ 2) - 1 := by
    intro m γ hγ
    let P := (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m))
    rw [splitAdjointFactor, ← prod_product', ← prod_inv_distrib]
    have hraw := norm_prod_sub_one_le_pow P
      (fun p ↦ (singleEulerFactor ((q : ℂ)⁻¹ * γ p.1 * (γ p.2)⁻¹))⁻¹) fun p _ ↦ by
        rw [singleEulerFactor_eq_inv, inv_inv]
        refine norm_polyFactor_le_rho hr1 ?_
        rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < q), hγ.norm_eq_one p.1, hγ.norm_eq_one p.2, inv_one,
          mul_one, mul_one]
        exact hqinv_le_r
    have hcard : P.card = m ^ 2 := by simp [P, sq]
    rwa [hcard] at hraw
  rw [ichinoIkedaSplitRatio, div_eq_mul_inv, mul_inv]
  have htot := norm_mul_sub_one_le_pow (norm_mul_sub_one_le_pow hb_delta hb_rs)
    (norm_mul_sub_one_le_pow (hb_ad hα) (hb_ad hβ))
  have hexp :
      (n + 1) + 2 * (n + 1) * n + ((n + 1) ^ 2 + n ^ 2) = 4 * n ^ 2 + 5 * n + 2 := by ring
  rw [hexp] at htot
  exact le_trans htot (inv_one_sub_pow_sub_one_le (by omega) (le_of_lt hr0) hsmall)

/-- Normalized inert-place ($\eta = -1$) unramified Ichino–Ikeda–Harris local $L$-factor ratio
$\mathcal{L}^{\mathrm{inert}}(q, \Gamma, \Lambda)$. -/
noncomputable def ichinoIkedaInertRatio {n : ℕ} (q : ℝ) (Γ : Fin (n + 1) → ℂ)
    (Λ : Fin n → ℂ) : ℂ :=
  grossMotiveDelta (n + 1) q (-1) *
    inertRankinSelbergFactor ((q : ℂ)⁻¹) Γ Λ /
      (inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ (n + 1)) Γ *
        inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ n) Λ)

theorem ichinoIkedaInertRatio_def {n : ℕ} (q : ℝ) (Γ : Fin (n + 1) → ℂ) (Λ : Fin n → ℂ) :
    ichinoIkedaInertRatio q Γ Λ =
      grossMotiveDelta (n + 1) q (-1) *
        inertRankinSelbergFactor ((q : ℂ)⁻¹) Γ Λ /
          (inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ (n + 1)) Γ *
            inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ n) Λ) := rfl

/-- Weyl-permutation symmetry of `ichinoIkedaInertRatio`. -/
theorem ichinoIkedaInertRatio_perm {n : ℕ} (q : ℝ) (Γ : Fin (n + 1) → ℂ) (Λ : Fin n → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) :
    ichinoIkedaInertRatio q (Γ ∘ σ) (Λ ∘ τ) = ichinoIkedaInertRatio q Γ Λ := by
  simp only [ichinoIkedaInertRatio, inertRankinSelbergFactor_perm, inertAsaiFactor_perm]

/-- For `1 < q` and tempered conjugate-self-dual `Γ`, `Λ`, `ichinoIkedaInertRatio q Γ Λ` is real
and strictly positive. -/
theorem ichinoIkedaInertRatio_real_pos {n : ℕ} {q : ℝ} (hq : 1 < q) {Γ : Fin (n + 1) → ℂ}
    {Λ : Fin n → ℂ} (hΓ_temp : IsTemperedSatake Γ) (hΓ_sd : IsConjugateSelfDualSatake Γ)
    (hΛ_temp : IsTemperedSatake Λ) (hΛ_sd : IsConjugateSelfDualSatake Λ) :
    (ichinoIkedaInertRatio q Γ Λ).im = 0 ∧ 0 < (ichinoIkedaInertRatio q Γ Λ).re := by
  obtain ⟨_, _, hq0, _⟩ := sqrt_inv_and_inv_lt_one hq
  have hsign : ∀ k : ℕ, ((-1 : ℤ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hrs := inertRankinSelbergFactor_real_pos (Y := q⁻¹) (by rwa [abs_of_pos hq0])
    hΓ_temp hΓ_sd hΛ_temp hΛ_sd
  have has_a := inertAsaiFactor_real_pos (t := q⁻¹) (by rwa [abs_of_pos hq0]) (hsign (n + 1))
    hΓ_temp hΓ_sd
  have has_b := inertAsaiFactor_real_pos (t := q⁻¹) (by rwa [abs_of_pos hq0]) (hsign n)
    hΛ_temp hΛ_sd
  rw [ichinoIkedaInertRatio, ← ofReal_inv]
  obtain ⟨hnum_im, hnum_re⟩ := mul_pos_re_zero_im (grossMotiveDelta_im_eq_zero (n + 1) q (-1))
    (grossMotiveDelta_real_pos hq (by norm_num) (n + 1)) hrs.1 hrs.2
  obtain ⟨hden_im, hden_re⟩ := mul_pos_re_zero_im has_a.1 has_a.2 has_b.1 has_b.2
  exact div_pos_re_zero_im hnum_im hnum_re hden_im hden_re

/-- Nonvanishing of `ichinoIkedaInertRatio` for `1 < q` and tempered conjugate-self-dual `Γ`, `Λ`.
-/
theorem ichinoIkedaInertRatio_ne_zero {n : ℕ} {q : ℝ} (hq : 1 < q) {Γ : Fin (n + 1) → ℂ}
    {Λ : Fin n → ℂ} (hΓ_temp : IsTemperedSatake Γ) (hΓ_sd : IsConjugateSelfDualSatake Γ)
    (hΛ_temp : IsTemperedSatake Λ) (hΛ_sd : IsConjugateSelfDualSatake Λ) :
    ichinoIkedaInertRatio q Γ Λ ≠ 0 := fun h0 ↦ by
  have hpos := (ichinoIkedaInertRatio_real_pos hq hΓ_temp hΓ_sd hΛ_temp hΛ_sd).2
  rw [h0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Quantitative $O(q^{-1})$ inert central-point convergence estimate: for `1 < q` and tempered
`Γ`, `Λ` with `(3 n^2 + 6 n + 3) q^{-1} ≤ 1 / 2`,
`‖ichinoIkedaInertRatio q Γ Λ - 1‖ ≤ 2 (3 n^2 + 6 n + 3) q^{-1}`. -/
theorem norm_ichinoIkedaInertRatio_sub_one_le {n : ℕ} {q : ℝ} (hq : 1 < q)
    (hsmall : ((3 * n ^ 2 + 6 * n + 3 : ℕ) : ℝ) * q⁻¹ ≤ 1 / 2)
    {Γ : Fin (n + 1) → ℂ} {Λ : Fin n → ℂ} (hΓ : IsTemperedSatake Γ) (hΛ : IsTemperedSatake Λ) :
    ‖ichinoIkedaInertRatio q Γ Λ - 1‖ ≤ 2 * ((3 * n ^ 2 + 6 * n + 3 : ℕ) : ℝ) * q⁻¹ := by
  obtain ⟨_, _, hr0, hr1⟩ := sqrt_inv_and_inv_lt_one hq
  let r : ℝ := q⁻¹
  have hρ : 0 ≤ r / (1 - r) := div_nonneg (le_of_lt hr0) (le_of_lt (sub_pos.mpr hr1))
  have hb_delta := norm_grossMotiveDelta_le_pow hq hr1 (le_refl r) (η := -1) (by norm_num) (n + 1)
  have hb_rs :
      ‖inertRankinSelbergFactor ((q : ℂ)⁻¹) Γ Λ - 1‖ ≤
        (1 + r / (1 - r)) ^ ((n + 1) * n) - 1 := by
    let P := (univ : Finset (Fin (n + 1))) ×ˢ (univ : Finset (Fin n))
    rw [inertRankinSelbergFactor, ← prod_product']
    have hraw := norm_prod_sub_one_le_pow P
      (fun p ↦ singleEulerFactor ((q : ℂ)⁻¹ * Γ p.1 * Λ p.2)) fun p _ ↦ by
        refine norm_singleEulerFactor_le_rho hr1 ?_
        rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < q), hΓ.norm_eq_one p.1, hΛ.norm_eq_one p.2, mul_one,
          mul_one]
    have hcard : P.card = (n + 1) * n := by simp [P]
    rwa [hcard] at hraw
  have hb_asai : ∀ {m : ℕ} (k : ℕ) {γ : Fin m → ℂ}, IsTemperedSatake γ →
      ‖(inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ k) γ)⁻¹ - 1‖ ≤
        (1 + r / (1 - r)) ^ (m + m ^ 2) - 1 := by
    intro m k γ hγ
    rw [inertAsaiFactor, mul_inv, ← prod_inv_distrib, ← prod_inv_distrib]
    have hε_norm : ‖(((-1 : ℤ) ^ k : ℤ) : ℂ)‖ = 1 := by
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
    have h1_raw := norm_prod_sub_one_le_pow (univ : Finset (Fin m))
      (fun i ↦ (singleEulerFactor ((((-1 : ℤ) ^ k : ℤ) : ℂ) * (q : ℂ)⁻¹ * γ i))⁻¹) fun i _ ↦ by
        rw [singleEulerFactor_eq_inv, inv_inv]
        refine norm_polyFactor_le_rho hr1 ?_
        rw [norm_mul, norm_mul, hε_norm, norm_inv, norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < q), hγ.norm_eq_one i, one_mul, mul_one]
    have hcard1 : (univ : Finset (Fin m)).card = m := by simp
    rw [hcard1] at h1_raw
    let S := (univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
    have h2_raw := norm_prod_sub_one_le_pow S
      (fun p ↦ (singleEulerFactor (((q : ℂ)⁻¹) ^ 2 * γ p.1 * γ p.2))⁻¹) fun p _ ↦ by
        rw [singleEulerFactor_eq_inv, inv_inv]
        refine norm_polyFactor_le_rho hr1 ?_
        rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < q), hγ.norm_eq_one p.1, hγ.norm_eq_one p.2, mul_one,
          mul_one]
        nlinarith
    have hcard_le : S.card ≤ m ^ 2 := by
      calc
        S.card ≤ (univ : Finset (Fin m × Fin m)).card := card_filter_le _ _
        _ = m ^ 2 := by simp [sq]
    have hpow_mono : (1 + r / (1 - r)) ^ S.card - 1 ≤ (1 + r / (1 - r)) ^ (m ^ 2) - 1 :=
      sub_le_sub_right (pow_le_pow_right₀ (by linarith) hcard_le) 1
    exact norm_mul_sub_one_le_pow h1_raw (le_trans h2_raw hpow_mono)
  rw [ichinoIkedaInertRatio, div_eq_mul_inv, mul_inv]
  have htot := norm_mul_sub_one_le_pow (norm_mul_sub_one_le_pow hb_delta hb_rs)
    (norm_mul_sub_one_le_pow (hb_asai (n + 1) hΓ) (hb_asai n hΛ))
  have hexp :
      (n + 1) + (n + 1) * n + ((n + 1 + (n + 1) ^ 2) + (n + n ^ 2)) =
        3 * n ^ 2 + 6 * n + 3 := by ring
  rw [hexp] at htot
  exact le_trans htot (inv_one_sub_pow_sub_one_le (by omega) (le_of_lt hr0) hsmall)

/-- Closed-form split rank-one Ichino–Ikeda ratio on `α = ![I, -I]`, `β = ![1]`:
`ichinoIkedaSplitRatio q ![I, -I] ![1] = (q - 1) / (q + 1)` for all `1 < q`. -/
theorem ichinoIkedaSplitRatio_rankOne_imag_eq {q : ℝ} (hq : 1 < q) :
    ichinoIkedaSplitRatio q ![Complex.I, -Complex.I] ![1] = (((q - 1) / (q + 1) : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hsq_sq : ((Real.sqrt q : ℂ)⁻¹) ^ 2 = (q : ℂ)⁻¹ := by
    rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (by linarith)]
  have hqm1 : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : q ≠ 1))
  have hqp1 : (q : ℂ) + 1 ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [add_re, ofReal_re, one_re, zero_re] at hre
    linarith
  have hd : grossMotiveDelta 2 q 1 = (1 - (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹ := by
    rw [grossMotiveDelta_two]
    push_cast
    ring_nf
  have hrs : splitRankinSelbergFactor ((Real.sqrt q : ℂ)⁻¹) ![Complex.I, -Complex.I] ![1] =
      ((1 + (q : ℂ)⁻¹)⁻¹) ^ 2 := by
    rw [splitRankinSelbergFactor, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one, inv_I, inv_neg,
      neg_neg, singleEulerFactor_eq_inv, ← mul_inv]
    have hp1 := one_sub_mul_I_pair ((Real.sqrt q : ℂ)⁻¹)
    rw [hp1, mul_comm (1 - ((Real.sqrt q : ℂ)⁻¹) * -Complex.I), hp1, hsq_sq, sq, mul_inv]
  have had_b : splitAdjointFactor ((q : ℂ)⁻¹) ![1] = (1 - (q : ℂ)⁻¹)⁻¹ := by
    rw [splitAdjointFactor, Fin.prod_univ_one, Fin.prod_univ_one, singleEulerFactor_eq_inv]
    simp
  have h1m : 1 - (q : ℂ)⁻¹ ≠ 0 := fun h0 ↦ hqm1 (by
    have hm := congr_arg ((q : ℂ) * ·) h0
    rw [mul_sub, mul_one, mul_inv_cancel₀ hq0, mul_zero] at hm
    exact hm)
  have h1p : 1 + (q : ℂ)⁻¹ ≠ 0 := fun h0 ↦ hqp1 (by
    have hm := congr_arg ((q : ℂ) * ·) h0
    rw [mul_add, mul_one, mul_inv_cancel₀ hq0, mul_zero] at hm
    exact hm)
  have h1m2 : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ = (1 - (q : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹) := by
    rw [← inv_pow]
    ring
  rw [ichinoIkedaSplitRatio, hd, hrs, splitAdjointFactor_imagPair_eq, had_b, h1m2, mul_inv,
    ofReal_div, ofReal_sub, ofReal_add, ofReal_one]
  field_simp [hq0, hqm1, hqp1, h1m, h1p]

/-- Concrete tempered split witness 1 (`q = 4`, `α = ![1, 1]`, `β = ![1]`): evaluates to `27 / 5`.
-/
theorem ichinoIkedaSplitRatio_witness_one :
    ichinoIkedaSplitRatio 4 ![1, 1] ![1] = (27 / 5 : ℂ) := by
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ichinoIkedaSplitRatio, hsq4, grossMotiveDelta_two, splitRankinSelbergFactor,
    Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, splitAdjointFactor,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, splitAdjointFactor,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleEulerFactor_eq_inv]
  push_cast
  norm_num

/-- Concrete tempered split witness 2 (`q = 5`, `α = ![I, -I]`, `β = ![1]`): evaluates to `2 / 3`.
-/
theorem ichinoIkedaSplitRatio_witness_two :
    ichinoIkedaSplitRatio 5 ![Complex.I, -Complex.I] ![1] = (2 / 3 : ℂ) := by
  rw [ichinoIkedaSplitRatio_rankOne_imag_eq (by norm_num : (1 : ℝ) < 5)]
  norm_num

/-- Exact inert rank-one cancellation theorem for $\mathrm{U}(1, 1) \times \mathrm{U}(1)$:
`ichinoIkedaInertRatio q ![c, c⁻¹] ![1] = 1` away from the polar hyperplanes. -/
theorem ichinoIkedaInertRatio_rankOne_eq_one {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0)
    (hc1 : 1 - (q : ℂ)⁻¹ * c ≠ 0) (hc2 : 1 - (q : ℂ)⁻¹ * c⁻¹ ≠ 0) :
    ichinoIkedaInertRatio q ![c, c⁻¹] ![1] = 1 := by
  obtain ⟨_, _, hqinv0, _⟩ := sqrt_inv_and_inv_lt_one hq
  have h1p : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    rw [← ofReal_inv, add_re, one_re, ofReal_re, zero_re] at hre
    linarith
  have h1m2 : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    have hq2 : (q ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by norm_num))
    rw [← ofReal_pow, ← ofReal_inv, sub_re, one_re, ofReal_re, zero_re] at hre
    linarith
  have hrs : inertRankinSelbergFactor ((q : ℂ)⁻¹) ![c, c⁻¹] ![1] =
      (1 - (q : ℂ)⁻¹ * c)⁻¹ * (1 - (q : ℂ)⁻¹ * c⁻¹)⁻¹ := by
    rw [inertRankinSelbergFactor, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    simp [singleEulerFactor_eq_inv]
  have has2 : inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ 2) ![c, c⁻¹] =
      (1 - (q : ℂ)⁻¹ * c)⁻¹ * (1 - (q : ℂ)⁻¹ * c⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹ := by
    rw [inertAsaiFactor_rankTwo]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcc : ((q : ℂ)⁻¹) ^ 2 * c * c⁻¹ = ((q : ℂ) ^ 2)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hc, mul_one, inv_pow]
    rw [hcc]
    norm_num
  have has1 : inertAsaiFactor ((q : ℂ)⁻¹) ((-1 : ℤ) ^ 1) ![1] = (1 + (q : ℂ)⁻¹)⁻¹ := by
    rw [inertAsaiFactor_rankOne]
    simp only [Matrix.cons_val_zero, pow_one, Int.cast_neg, Int.cast_one, mul_one, neg_mul,
      one_mul, sub_neg_eq_add]
  rw [ichinoIkedaInertRatio, grossMotiveDelta_inert_two, hrs, has2, has1]
  have hden_ne :
      ((1 - (q : ℂ)⁻¹ * c)⁻¹ * (1 - (q : ℂ)⁻¹ * c⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹) *
        (1 + (q : ℂ)⁻¹)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hc1) (inv_ne_zero hc2)) (inv_ne_zero h1m2))
      (inv_ne_zero h1p)
  have heq :
      ((1 + (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹) *
          ((1 - (q : ℂ)⁻¹ * c)⁻¹ * (1 - (q : ℂ)⁻¹ * c⁻¹)⁻¹) =
        ((1 - (q : ℂ)⁻¹ * c)⁻¹ * (1 - (q : ℂ)⁻¹ * c⁻¹)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)⁻¹) *
          (1 + (q : ℂ)⁻¹)⁻¹ := by ring
  rw [heq]
  exact div_self hden_ne

/-- Tempered specialization of `ichinoIkedaInertRatio_rankOne_eq_one` for `‖c‖ = 1` and `1 < q`.
-/
theorem ichinoIkedaInertRatio_rankOne_tempered_eq_one {q : ℝ} (hq : 1 < q) {c : ℂ}
    (hc : ‖c‖ = 1) : ichinoIkedaInertRatio q ![c, c⁻¹] ![1] = 1 := by
  obtain ⟨_, _, _, hqinv1⟩ := sqrt_inv_and_inv_lt_one hq
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  have hc1 : 1 - (q : ℂ)⁻¹ * c ≠ 0 := fun h0 ↦ by
    have hn : ‖(q : ℂ)⁻¹ * c‖ < 1 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hc, mul_one]
      exact hqinv1
    rw [← sub_eq_zero.mp h0, norm_one] at hn
    exact lt_irrefl 1 hn
  have hc2 : 1 - (q : ℂ)⁻¹ * c⁻¹ ≠ 0 := fun h0 ↦ by
    have hn : ‖(q : ℂ)⁻¹ * c⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hc,
        inv_one, mul_one]
      exact hqinv1
    rw [← sub_eq_zero.mp h0, norm_one] at hn
    exact lt_irrefl 1 hn
  exact ichinoIkedaInertRatio_rankOne_eq_one hq hc0 hc1 hc2

/-- Concrete tempered inert rank-two witness (`n = 2, q = 3`, `Γ = ![1, 1, 1]`, `Λ = ![1, 1]`):
evaluates to `128 / 21`. -/
theorem ichinoIkedaInertRatio_rankTwo_witness :
    ichinoIkedaInertRatio 3 ![1, 1, 1] ![1, 1] = (128 / 21 : ℂ) := by
  have h13 : (![1, 1, 1] : Fin 3 → ℂ) = fun _ ↦ 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have h12 : (![1, 1] : Fin 2 → ℂ) = fun _ ↦ 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hd3 : grossMotiveDelta 3 3 (-1) = (729 / 896 : ℂ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, grossMotiveDelta_succ, grossMotiveDelta_inert_two,
      singleEulerFactor_eq_inv]
    simp only [Int.cast_neg, Int.cast_one, ofReal_ofNat]
    norm_num
  have hrs : inertRankinSelbergFactor ((3 : ℝ) : ℂ)⁻¹ (fun _ : Fin 3 ↦ 1) (fun _ : Fin 2 ↦ 1) =
      (729 / 64 : ℂ) := by
    rw [inertRankinSelbergFactor]
    simp only [mul_one, singleEulerFactor_eq_inv, prod_const, card_univ, Fintype.card_fin,
      ofReal_ofNat]
    norm_num
  have has3 : inertAsaiFactor ((3 : ℝ) : ℂ)⁻¹ ((-1 : ℤ) ^ 3) (fun _ : Fin 3 ↦ 1) =
      (19683 / 32768 : ℂ) := by
    have hcard3 : ((univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2)).card = 3 := by
      decide
    rw [inertAsaiFactor]
    simp only [mul_one, singleEulerFactor_eq_inv, prod_const, card_univ, Fintype.card_fin, hcard3,
      ofReal_ofNat]
    push_cast
    norm_num
  have has2 : inertAsaiFactor ((3 : ℝ) : ℂ)⁻¹ ((-1 : ℤ) ^ 2) ![1, 1] = (81 / 32 : ℂ) := by
    rw [inertAsaiFactor_rankTwo]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_ofNat]
    push_cast
    norm_num
  rw [ichinoIkedaInertRatio, hd3, has2, h13, h12, hrs, has3]
  norm_num

/-- **Sharpness Counterexample (`pole_at_untampered_boundary`)**: at the untempered Ramanujan
boundary parameter `α = ![√q, (√q)⁻¹]` paired with `β = ![1]` for any `1 < q`, both parameters
are nonvanishing and `β` is tempered, yet `¬ IsTemperedSatake α`, the central denominator
`1 - q^{-1/2} α_0 β_0` vanishes, `splitRankinSelbergInvPoly` vanishes, and strict positivity of
`ichinoIkedaSplitRatio` fails (`¬ 0 < re`). -/
theorem pole_at_untampered_boundary {q : ℝ} (hq : 1 < q) :
    let α : Fin 2 → ℂ := ![(Real.sqrt q : ℂ), (Real.sqrt q : ℂ)⁻¹]
    let β : Fin 1 → ℂ := ![(1 : ℂ)]
    IsNonvanishingSatake α ∧ IsTemperedSatake β ∧ ¬ IsTemperedSatake α ∧
      1 - ((Real.sqrt q : ℂ)⁻¹) * α 0 * β 0 = 0 ∧
      splitRankinSelbergInvPoly ((Real.sqrt q : ℂ)⁻¹) α β = 0 ∧
      ¬ 0 < (ichinoIkedaSplitRatio q α β).re := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hsq_gt : 1 < Real.sqrt q := by nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)]
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hsq_pos)
  have hpoly0 :
      splitRankinSelbergInvPoly ((Real.sqrt q : ℂ)⁻¹)
        ![(Real.sqrt q : ℂ), (Real.sqrt q : ℂ)⁻¹] ![(1 : ℂ)] = 0 := by
    rw [splitRankinSelbergInvPoly, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, mul_one]
    rw [inv_mul_cancel₀ hsq_ne, sub_self, zero_mul, zero_mul]
  refine ⟨isNonvanishingSatake_of_forall ?_, isTemperedSatake_of_forall ?_, ?_, ?_, hpoly0, ?_⟩
  · intro i
    fin_cases i
    · exact hsq_ne
    · exact inv_ne_zero hsq_ne
  · intro j
    fin_cases j
    exact norm_one
  · intro htemp
    have h0 := htemp.norm_eq_one 0
    simp only [Matrix.cons_val_zero, norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos] at h0
    linarith
  · simp only [Matrix.cons_val_zero, mul_one]
    rw [inv_mul_cancel₀ hsq_ne, sub_self]
  · rw [ichinoIkedaSplitRatio, splitRankinSelbergFactor_eq_inv_poly, hpoly0, inv_zero, mul_zero,
      zero_div, zero_re]
    exact lt_irrefl 0

end IchinoIkedaRatio

/-! ### Unified Unramified Ratio and Finite Partial Euler Product Factorization -/

section PartialEulerProduct

/-- Unified local unramified Ichino–Ikeda–Harris $L$-factor ratio parameterized by `η : ℤ`. -/
noncomputable def ichinoIkedaUnramifiedRatio {n : ℕ} (η : ℤ) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  if 0 ≤ η then ichinoIkedaSplitRatio q α β else ichinoIkedaInertRatio q α β

theorem ichinoIkedaUnramifiedRatio_def {n : ℕ} (η : ℤ) (q : ℝ)
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    ichinoIkedaUnramifiedRatio η q α β =
      if 0 ≤ η then ichinoIkedaSplitRatio q α β else ichinoIkedaInertRatio q α β := rfl

/-- Split evaluation (`η = 1`) of `ichinoIkedaUnramifiedRatio`. -/
@[simp]
theorem ichinoIkedaUnramifiedRatio_split {n : ℕ} (q : ℝ) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) :
    ichinoIkedaUnramifiedRatio 1 q α β = ichinoIkedaSplitRatio q α β := by
  simp [ichinoIkedaUnramifiedRatio]

/-- Inert evaluation (`η = -1`) of `ichinoIkedaUnramifiedRatio`. -/
@[simp]
theorem ichinoIkedaUnramifiedRatio_inert {n : ℕ} (q : ℝ) (Γ : Fin (n + 1) → ℂ) (Λ : Fin n → ℂ) :
    ichinoIkedaUnramifiedRatio (-1) q Γ Λ = ichinoIkedaInertRatio q Γ Λ := by
  simp [ichinoIkedaUnramifiedRatio]

/-- Concrete witness 1 for `ichinoIkedaUnramifiedRatio` at a split place (`η = 1, q = 5`). -/
theorem ichinoIkedaUnramifiedRatio_split_witness :
    ichinoIkedaUnramifiedRatio 1 5 ![Complex.I, -Complex.I] ![1] = (2 / 3 : ℂ) := by
  rw [ichinoIkedaUnramifiedRatio_split, ichinoIkedaSplitRatio_witness_two]

/-- Concrete witness 2 for `ichinoIkedaUnramifiedRatio` at an inert place (`η = -1, q = 5`). -/
theorem ichinoIkedaUnramifiedRatio_inert_witness :
    ichinoIkedaUnramifiedRatio (-1) 5 ![1, 1] ![1] = 1 := by
  rw [ichinoIkedaUnramifiedRatio_inert]
  simpa using ichinoIkedaInertRatio_rankOne_tempered_eq_one (by norm_num : (1 : ℝ) < 5)
    (c := 1) norm_one

/-- Disjoint-union factorization of the global partial Euler product of unramified Ichino–Ikeda
ratios across finite sets of places. -/
theorem prod_ichinoIkedaUnramifiedRatio_union {ι : Type*} [DecidableEq ι] {n : ℕ}
    {U₁ U₂ : Finset ι} (hdisj : Disjoint U₁ U₂) (η : ι → ℤ) (q : ι → ℝ)
    (α : ι → Fin (n + 1) → ℂ) (β : ι → Fin n → ℂ) :
    (∏ v ∈ U₁ ∪ U₂, ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)) =
      (∏ v ∈ U₁, ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)) *
        (∏ v ∈ U₂, ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)) :=
  prod_union hdisj

/-- Reality and strict positivity of any finite partial Euler product of unramified local
Ichino–Ikeda ratios over places `v ∈ U` with `1 < q v` and tempered conjugate-self-dual local
parameters. -/
theorem prod_ichinoIkedaUnramifiedRatio_real_pos {ι : Type*} {n : ℕ}
    (U : Finset ι) (η : ι → ℤ) (q : ι → ℝ) (α : ι → Fin (n + 1) → ℂ) (β : ι → Fin n → ℂ)
    (hq : ∀ v ∈ U, 1 < q v)
    (hα_temp : ∀ v ∈ U, IsTemperedSatake (α v))
    (hα_sd : ∀ v ∈ U, IsConjugateSelfDualSatake (α v))
    (hβ_temp : ∀ v ∈ U, IsTemperedSatake (β v))
    (hβ_sd : ∀ v ∈ U, IsConjugateSelfDualSatake (β v)) :
    (∏ v ∈ U, ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)).im = 0 ∧
      0 < (∏ v ∈ U, ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)).re := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [prod_insert hv]
    have hv_mem : v ∈ insert v s := mem_insert_self v s
    have hloc : (ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)).im = 0 ∧
        0 < (ichinoIkedaUnramifiedRatio (η v) (q v) (α v) (β v)).re := by
      rw [ichinoIkedaUnramifiedRatio]
      split_ifs
      · exact ichinoIkedaSplitRatio_real_pos (hq v hv_mem) (hα_temp v hv_mem) (hβ_temp v hv_mem)
      · exact ichinoIkedaInertRatio_real_pos (hq v hv_mem) (hα_temp v hv_mem) (hα_sd v hv_mem)
          (hβ_temp v hv_mem) (hβ_sd v hv_mem)
    obtain ⟨hs_im, hs_re⟩ := ih
      (fun w hw ↦ hq w (mem_insert_of_mem hw))
      (fun w hw ↦ hα_temp w (mem_insert_of_mem hw))
      (fun w hw ↦ hα_sd w (mem_insert_of_mem hw))
      (fun w hw ↦ hβ_temp w (mem_insert_of_mem hw))
      (fun w hw ↦ hβ_sd w (mem_insert_of_mem hw))
    exact mul_pos_re_zero_im hloc.1 hloc.2 hs_im hs_re

end PartialEulerProduct

end UnitaryShimura.MacdonaldBesselIntegral.SatakeEuler
