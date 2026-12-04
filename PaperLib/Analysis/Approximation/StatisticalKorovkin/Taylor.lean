/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Approximation.StatisticalKorovkin.Abstract
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.Dini

/-!
# $r$-th Order Kirov–Popova Taylor Generalizations and Infinite-Series Positive Operators

General $r$-th order Taylor operator construction `PositiveLinearMap.taylorApproxOp` on
`C([a, b], ℝ)` for `ψ ∈ C^r([a, b])`, qualitative $P$-statistical convergence deduced from the
abstract $P$-statistical Korovkin theorem, quantitative Lagrange–Hölder remainder estimates for
`ψ^(r)` in `Lip_M(α)`, and Dini-justified infinite-series positive linear operators
`PositiveLinearMap.seriesPosLinearMap`.

## Main declarations

* `PositiveLinearMap.taylorLocalPoly`, `PositiveLinearMap.taylorApproxOp`,
  `PositiveLinearMap.taylorApproxOp_apply`: the local $r$-th Taylor map `t ↦ taylorWithinEval ψ r
  [a, b] t x` and the induced (in general non-positive for `r ≥ 1`) operator `L^{[r]}(ψ)(x) =
  L (t ↦ taylorWithinEval ψ r [a, b] t x) x`.
* `PositiveLinearMap.tendstoPStat_taylorApproxOp`: qualitative $P$-statistical uniform
  convergence `T_j^{[r]}(ψ) →_{st_P} ψ` on `[a, b]` for all `r : ℕ` and `ContDiffOn ℝ r ψ [a, b]`
  whenever `T_j` fixes `1, τ, τ ^ 2` $P$-statistically.
* `PositiveLinearMap.abs_taylorWithinEval_sub_le_of_holderOnWith`,
  `PositiveLinearMap.abs_taylorApproxOp_sub_le_of_holderOnWith`: quantitative pointwise Taylor and
  operator approximation estimates for `1 ≤ r` and `HolderOnWith M α (iteratedDerivWithin r ψ
  [a, b]) [a, b]`.
* `PositiveLinearMap.seriesPosLinearMap`, `PositiveLinearMap.seriesPosLinearMap_apply`,
  `PositiveLinearMap.seriesPosLinearMap_one`, `PositiveLinearMap.taylorApproxOp_seriesPosLinearMap`:
  Dini-uniform continuous positive linear operators `(f, x) ↦ ∑' k, ρ k x * f (xNode k)` and
  evaluation of their $r$-th order Taylor generalizations.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology NNReal Nat

namespace PositiveLinearMap

section TaylorOperators

private lemma taylorWithinEval_eq_sum_binomial (ψ : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (t x : ℝ) :
    taylorWithinEval ψ r s t x =
      ∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * x ^ j) *
          ((k ! : ℝ)⁻¹ * (-t) ^ (k - j) * iteratedDerivWithin k ψ s t) := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def taylorCoeffMap {ψ : ℝ → ℝ} {r : ℕ} {a b : ℝ} (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (k j : ℕ) : C(Icc a b, ℝ) :=
  if hk : k ≤ r then
    ⟨fun t : Icc a b ↦
        (k ! : ℝ)⁻¹ * (-(t : ℝ)) ^ (k - j) * iteratedDerivWithin k ψ (Icc a b) t,
      by
        have hderiv : ContinuousOn (iteratedDerivWithin k ψ (Icc a b)) (Icc a b) :=
          hψ.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Icc hab)
        have h1 : Continuous fun t : Icc a b ↦
            ((k ! : ℝ)⁻¹ : ℝ) * (-(t : ℝ)) ^ (k - j) := by fun_prop
        exact h1.mul hderiv.domRestrict⟩
  else 0

private lemma taylorCoeffMap_apply_of_le {ψ : ℝ → ℝ} {r : ℕ} {a b : ℝ} (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) {k : ℕ} (hk : k ≤ r) (j : ℕ) (t : Icc a b) :
    taylorCoeffMap hab hψ k j t =
      (k ! : ℝ)⁻¹ * (-(t : ℝ)) ^ (k - j) * iteratedDerivWithin k ψ (Icc a b) t := by
  simp [taylorCoeffMap, hk]

/-- The local $r$-th Taylor approximation map `t ↦ taylorWithinEval ψ r (Icc a b) t x` in
`C(Icc a b, ℝ)`. -/
noncomputable def taylorLocalPoly (ψ : ℝ → ℝ) (r : ℕ) (a b : ℝ) (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (x : ℝ) : C(Icc a b, ℝ) :=
  ⟨fun t : Icc a b ↦ taylorWithinEval ψ r (Icc a b) t x,
    (continuousOn_taylorWithinEval (uniqueDiffOn_Icc hab) hψ).domRestrict⟩

theorem taylorLocalPoly_def (ψ : ℝ → ℝ) (r : ℕ) (a b : ℝ) (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (x : ℝ) :
    (taylorLocalPoly ψ r a b hab hψ x : Icc a b → ℝ) =
      fun t : Icc a b ↦ taylorWithinEval ψ r (Icc a b) t x := rfl

@[simp, grind =]
theorem taylorLocalPoly_apply (ψ : ℝ → ℝ) (r : ℕ) (a b : ℝ) (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (x : ℝ) (t : Icc a b) :
    taylorLocalPoly ψ r a b hab hψ x t = taylorWithinEval ψ r (Icc a b) t x := rfl

private lemma taylorLocalPoly_eq_sum (ψ : ℝ → ℝ) (r : ℕ) (a b : ℝ) (hab : a < b)
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (x : ℝ) :
    taylorLocalPoly ψ r a b hab hψ x =
      ∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * x ^ j) • taylorCoeffMap hab hψ k j := by
  ext t
  rw [taylorLocalPoly_apply, taylorWithinEval_eq_sum_binomial]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [taylorCoeffMap_apply_of_le hab hψ hk_le j t]

/-- The $r$-th order Kirov–Popova Taylor generalization of `L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ)`
applied to `ψ` (`ContDiffOn ℝ r ψ (Icc a b)`): `x ↦ L (taylorLocalPoly ψ r a b hab hψ x) x`. -/
noncomputable def taylorApproxOp (a b : ℝ) (hab : a < b) (r : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) where
  toFun x := L (taylorLocalPoly ψ r a b hab hψ x) x
  continuous_toFun := by
    have heq : (fun x : Icc a b ↦ L (taylorLocalPoly ψ r a b hab hψ x) x) =
        fun x : Icc a b ↦ ∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (x : ℝ) ^ j) * L (taylorCoeffMap hab hψ k j) x := by
      ext x
      rw [taylorLocalPoly_eq_sum]
      simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [heq]
    fun_prop

@[simp, grind =]
theorem taylorApproxOp_apply (a b : ℝ) (hab : a < b) (r : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ))
    (x : Icc a b) :
    taylorApproxOp a b hab r hψ L x = L (taylorLocalPoly ψ r a b hab hψ x) x := rfl

private lemma korovkin_Icc_nonneg (a b : ℝ) (x y : Icc a b) :
    let τ : C(Icc a b, ℝ) := ContinuousMap.restrict (Icc a b) (.id ℝ)
    let ψs : Fin 3 → C(Icc a b, ℝ) := ![1, τ, τ ^ 2]
    let gs : Fin 3 → C(Icc a b, ℝ) := ![τ ^ 2, (-2 : ℝ) • τ, 1]
    0 ≤ ∑ i : Fin 3, gs i x * ψs i y := by
  intro τ ψs gs
  have heq : (∑ i : Fin 3, gs i x * ψs i y) = ((y : ℝ) - x) ^ 2 := by
    dsimp only [ψs, gs, τ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.pow_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, ContinuousMap.one_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact sq_nonneg _

private lemma korovkin_Icc_zero_iff (a b : ℝ) (x y : Icc a b) :
    let τ : C(Icc a b, ℝ) := ContinuousMap.restrict (Icc a b) (.id ℝ)
    let ψs : Fin 3 → C(Icc a b, ℝ) := ![1, τ, τ ^ 2]
    let gs : Fin 3 → C(Icc a b, ℝ) := ![τ ^ 2, (-2 : ℝ) • τ, 1]
    ∑ i : Fin 3, gs i x * ψs i y = 0 ↔ y = x := by
  intro τ ψs gs
  have heq : (∑ i : Fin 3, gs i x * ψs i y) = ((y : ℝ) - x) ^ 2 := by
    dsimp only [ψs, gs, τ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.pow_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, ContinuousMap.one_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, sq_eq_zero_iff, sub_eq_zero, Subtype.coe_inj]

/-- Qualitative $P$-statistical uniform convergence of the $r$-th order Taylor generalization
`taylorApproxOp a b hab r hψ (T j)` to `ψ` on `[a, b]` whenever `T j` converges $P$-statistically
to the identity on `1, τ, τ ^ 2`. -/
theorem tendstoPStat_taylorApproxOp {P : PowerSeriesMethod} {a b : ℝ} (hab : a < b)
    (T : ℕ → C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ))
    (h1 : P.TendstoPStat (fun j ↦ T j 1) 1)
    (hτ : P.TendstoPStat (fun j ↦ T j (ContinuousMap.restrict (Icc a b) (.id ℝ)))
      (ContinuousMap.restrict (Icc a b) (.id ℝ)))
    (hτ2 : P.TendstoPStat (fun j ↦ T j (ContinuousMap.restrict (Icc a b) (.id ℝ) ^ 2))
      (ContinuousMap.restrict (Icc a b) (.id ℝ) ^ 2))
    {r : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ r ψ (Icc a b)) :
    P.TendstoPStat (fun j ↦ taylorApproxOp a b hab r hψ (T j))
      ⟨fun x : Icc a b ↦ ψ x, hψ.continuousOn.domRestrict⟩ := by
  have hNontriv : Nontrivial (Icc a b) :=
    ⟨⟨⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩, Subtype.coe_ne_coe.mp hab.ne⟩⟩
  let τ : C(Icc a b, ℝ) := ContinuousMap.restrict (Icc a b) (.id ℝ)
  let ψs : Fin 3 → C(Icc a b, ℝ) := ![1, τ, τ ^ 2]
  let gs : Fin 3 → C(Icc a b, ℝ) := ![τ ^ 2, (-2 : ℝ) • τ, 1]
  have hconv : ∀ i : Fin 3, P.TendstoPStat (fun j ↦ T j (ψs i)) (ψs i) := by
    intro i; fin_cases i
    · exact h1
    · exact hτ
    · exact hτ2
  let ψC : C(Icc a b, ℝ) := ⟨fun x : Icc a b ↦ ψ x, hψ.continuousOn.domRestrict⟩
  let σ : C(Icc a b × Icc a b, ℝ) :=
    ⟨fun p : Icc a b × Icc a b ↦ taylorWithinEval ψ r (Icc a b) p.2 p.1 - ψ p.1,
      by
        have hsum : (fun p : Icc a b × Icc a b ↦
              taylorWithinEval ψ r (Icc a b) p.2 p.1 - ψ p.1) =
            fun p : Icc a b × Icc a b ↦
              (∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℝ) * (p.1 : ℝ) ^ j) * taylorCoeffMap hab hψ k j p.2) - ψC p.1 := by
          funext p
          rw [taylorWithinEval_eq_sum_binomial]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [taylorCoeffMap_apply_of_le hab hψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) j p.2]
        rw [hsum]
        have hfirst : Continuous fun p : Icc a b × Icc a b ↦
            ∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℝ) * (p.1 : ℝ) ^ j) * taylorCoeffMap hab hψ k j p.2 := by
          fun_prop
        exact hfirst.sub (ψC.continuous.comp continuous_fst)⟩
  have hσ_diag : ∀ x : Icc a b, σ (x, x) = 0 := fun x ↦ by
    change taylorWithinEval ψ r (Icc a b) x x - ψ x = 0
    rw [taylorWithinEval_self, sub_self]
  have hσ_lim := tendstoPStat_diag_continuous (ψ := ψs) (g := gs)
    (korovkin_Icc_nonneg a b) (korovkin_Icc_zero_iff a b) hconv σ hσ_diag
  rw [PowerSeriesMethod.TendstoPStat.sub_zero_iff]
  refine PowerSeriesMethod.TendstoPStat.of_norm_le
    (b := fun j ↦ sSup (Set.range fun x : Icc a b ↦ |T j (σ.curry x) x|) + ‖ψC‖ * ‖T j 1 - 1‖)
    (fun j ↦ ?_) ?_
  · have hcurry_eq : ∀ x : Icc a b,
        σ.curry x = taylorLocalPoly ψ r a b hab hψ x - (ψC x) • (1 : C(Icc a b, ℝ)) := fun x ↦
      ContinuousMap.ext fun t ↦ by
        change taylorWithinEval ψ r (Icc a b) t x - ψ x =
          taylorWithinEval ψ r (Icc a b) t x - ψ x * 1
        rw [mul_one]
    have hcont_diag : Continuous fun x : Icc a b ↦ T j (σ.curry x) x := by
      have heq : (fun x : Icc a b ↦ T j (σ.curry x) x) =
          fun x : Icc a b ↦ taylorApproxOp a b hab r hψ (T j) x - ψC x * T j 1 x := by
        ext x
        rw [hcurry_eq x, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          smul_eq_mul, taylorApproxOp_apply]
      rw [heq]; fun_prop
    have hbdd : BddAbove (Set.range fun x : Icc a b ↦ |T j (σ.curry x) x|) :=
      (isCompact_range (continuous_abs.comp hcont_diag)).bddAbove
    have hsup_nn : 0 ≤ sSup (Set.range fun x : Icc a b ↦ |T j (σ.curry x) x|) :=
      Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
    refine (ContinuousMap.norm_le _
      (add_nonneg hsup_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr fun x ↦ ?_
    have hdiff : taylorApproxOp a b hab r hψ (T j) x - ψC x =
        T j (σ.curry x) x + ψC x * (T j 1 x - 1) := by
      rw [hcurry_eq x, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul, taylorApproxOp_apply]
      ring
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hdiff]
    have h1x : |T j (σ.curry x) x| ≤ sSup (Set.range fun y : Icc a b ↦ |T j (σ.curry y) y|) :=
      le_csSup hbdd ⟨x, rfl⟩
    have h2x : |ψC x * (T j 1 x - 1)| ≤ ‖ψC‖ * ‖T j 1 - 1‖ := by
      rw [abs_mul]
      exact mul_le_mul (ψC.norm_coe_le_norm x) ((T j 1 - 1).norm_coe_le_norm x)
        (abs_nonneg _) (norm_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1x h2x)
  · have h1_norm : P.TendstoPStat (fun j ↦ ‖T j 1 - 1‖) 0 :=
      (PowerSeriesMethod.TendstoPStat.norm_zero_iff _).mp
        ((PowerSeriesMethod.TendstoPStat.sub_zero_iff _ _).mp h1)
    simpa [smul_eq_mul] using hσ_lim.add (h1_norm.smul ‖ψC‖)

private lemma iteratedDerivWithin_uIcc_eq {ψ : ℝ → ℝ} {r k : ℕ} {a b t x z : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hψ : ContDiffOn ℝ r ψ (Icc a b)) (hk : k ≤ r)
    (htx : t ≠ x) (hz : z ∈ uIcc t x) :
    iteratedDerivWithin k ψ (uIcc t x) z = iteratedDerivWithin k ψ (Icc a b) z := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  congr 1
  exact iteratedFDerivWithin_subset (uIcc_subset_Icc ht hx) (uniqueDiffOn_uIcc htx)
    (uniqueDiffOn_Icc hab) (hψ.of_le (by exact_mod_cast hk)) hz

/-- Pointwise Lagrange–Hölder Taylor remainder bound for `ψ ∈ C^r([a, b])` with
`HolderOnWith M α (iteratedDerivWithin r ψ (Icc a b)) (Icc a b)` (`1 ≤ r`). -/
theorem abs_taylorWithinEval_sub_le_of_holderOnWith {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ r ψ (Icc a b)) {M α : ℝ≥0}
    (hHolder : HolderOnWith M α (iteratedDerivWithin r ψ (Icc a b)) (Icc a b))
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    |ψ x - taylorWithinEval ψ r (Icc a b) t x| ≤
      (M : ℝ) / (r ! : ℝ) * |t - x| ^ ((r : ℝ) + (α : ℝ)) := by
  by_cases htx : t = x
  · subst htx
    rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.succ_eq_add_one] at hm
    have hr_cast : ((m : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by
      exact_mod_cast hm.symm
    have hmono : ContDiffOn ℝ (m + 1) ψ (uIcc t x) := hr_cast ▸ hψ.mono (uIcc_subset_Icc ht hx)
    have hd : DifferentiableOn ℝ (iteratedDerivWithin m ψ (uIcc t x)) (uIoo t x) :=
      (hmono.differentiableOn_iteratedDerivWithin (mod_cast m.lt_succ_self)
        (uniqueDiffOn_uIcc htx)).mono uIoo_subset_uIcc_self
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange htx hmono.of_succ hd
    have hm_eq : taylorWithinEval ψ m (uIcc t x) t x = taylorWithinEval ψ m (Icc a b) t x := by
      simp only [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := by
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      rw [iteratedDerivWithin_uIcc_eq hab ht hx hψ hkr htx left_mem_uIcc]
    have hξ_mem : ξ ∈ Icc a b := uIcc_subset_Icc ht hx (uIoo_subset_uIcc_self hξ)
    have hξ_eq : iteratedDerivWithin (m + 1) ψ (uIcc t x) ξ =
        iteratedDerivWithin r ψ (Icc a b) ξ := by
      rw [← hm]
      exact iteratedDerivWithin_uIcc_eq hab ht hx hψ le_rfl htx (uIoo_subset_uIcc_self hξ)
    have hsplit : ψ x - taylorWithinEval ψ r (Icc a b) t x =
        (iteratedDerivWithin r ψ (Icc a b) ξ - iteratedDerivWithin r ψ (Icc a b) t) *
          (x - t) ^ r / (r ! : ℝ) := by
      have hsucc := taylorWithinEval_succ ψ m (Icc a b) t x
      rw [← hm] at hsucc
      rw [hsucc, ← hm_eq, show ψ x - (taylorWithinEval ψ m (uIcc t x) t x +
          (((m + 1 : ℝ) * (m ! : ℝ))⁻¹ * (x - t) ^ r) • iteratedDerivWithin r ψ (Icc a b) t) =
          (ψ x - taylorWithinEval ψ m (uIcc t x) t x) -
            (iteratedDerivWithin r ψ (Icc a b) t * (x - t) ^ r / (r ! : ℝ)) by
          rw [smul_eq_mul, div_eq_inv_mul, hm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          ring,
        hlag, hξ_eq, ← hm]
      ring
    have hξt_le : |ξ - t| ≤ |t - x| := by
      rcases hξ with ⟨hmin, hmax⟩
      rcases le_total t x with hle | hle
      · rw [min_eq_left hle] at hmin
        rw [max_eq_right hle] at hmax
        rw [abs_of_nonneg (sub_nonneg.mpr hmin.le), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · rw [min_eq_right hle] at hmin
        rw [max_eq_left hle] at hmax
        rw [abs_of_nonpos (sub_nonpos.mpr hmax.le), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
    have hholder_ξ :
        |iteratedDerivWithin r ψ (Icc a b) ξ - iteratedDerivWithin r ψ (Icc a b) t| ≤
          (M : ℝ) * |t - x| ^ (α : ℝ) := by
      have hd_le := hHolder.dist_le hξ_mem ht
      rw [Real.dist_eq, Real.dist_eq] at hd_le
      exact hd_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hξt_le α.coe_nonneg) M.coe_nonneg)
    have htx_pos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr htx)
    rw [hsplit, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r ! : ℝ)), abs_mul, abs_pow,
      abs_sub_comm x t]
    have hrpow : |t - x| ^ (α : ℝ) * |t - x| ^ r = |t - x| ^ ((r : ℝ) + (α : ℝ)) := by
      rw [← Real.rpow_natCast |t - x| r, ← Real.rpow_add htx_pos, add_comm (α : ℝ) (r : ℝ)]
    calc
      |iteratedDerivWithin r ψ (Icc a b) ξ - iteratedDerivWithin r ψ (Icc a b) t| * |t - x| ^ r /
          (r ! : ℝ)
          ≤ ((M : ℝ) * |t - x| ^ (α : ℝ)) * |t - x| ^ r / (r ! : ℝ) := by gcongr
      _ = (M : ℝ) / (r ! : ℝ) * |t - x| ^ ((r : ℝ) + (α : ℝ)) := by
          rw [mul_assoc, hrpow]; ring

/-- Quantitative Kirov–Popova pointwise error estimate for `taylorApproxOp a b hab r hψ L` when
`1 ≤ r` and `iteratedDerivWithin r ψ (Icc a b)` is `(M, α)`-Hölder on `[a, b]`. -/
theorem abs_taylorApproxOp_sub_le_of_holderOnWith {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ r ψ (Icc a b)) {M α : ℝ≥0}
    (hHolder : HolderOnWith M α (iteratedDerivWithin r ψ (Icc a b)) (Icc a b))
    (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ)) (x : Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    |taylorApproxOp a b hab r hψ L x - ψ x| ≤
      |ψ x| * |L 1 x - 1| +
        ((M : ℝ) / (r ! : ℝ)) *
          (δ ^ ((r : ℝ) + (α : ℝ)) * L 1 x +
            ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2) * L.centralMoment 2 x) := by
  let d : C(Icc a b, ℝ) := ContinuousMap.restrict (Icc a b) (.id ℝ) - .const _ (x : ℝ)
  let A : ℝ := (M : ℝ) / (r ! : ℝ) * δ ^ ((r : ℝ) + (α : ℝ))
  let B : ℝ := (M : ℝ) / (r ! : ℝ) * ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2)
  have hpt : |taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))| ≤
      A • (1 : C(Icc a b, ℝ)) + B • d ^ 2 := by
    refine ContinuousMap.le_def.mpr fun t ↦ ?_
    change |taylorWithinEval ψ r (Icc a b) t x - ψ x * 1| ≤ A * 1 + B * ((t : ℝ) - x) ^ 2
    rw [mul_one, mul_one, ← abs_sub_comm (ψ x)]
    have hrem := abs_taylorWithinEval_sub_le_of_holderOnWith hab hr hψ hHolder t.2 x.2
    have hpow : |((t : ℝ) - x)| ^ ((r : ℝ) + (α : ℝ)) ≤
        δ ^ ((r : ℝ) + (α : ℝ)) + ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2) * ((t : ℝ) - x) ^ 2 := by
      by_cases htd : |((t : ℝ) - x)| ≤ δ
      · have h1 : |((t : ℝ) - x)| ^ ((r : ℝ) + (α : ℝ)) ≤ δ ^ ((r : ℝ) + (α : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) htd (by positivity)
        have h2 : 0 ≤ ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2) * ((t : ℝ) - x) ^ 2 := by positivity
        linarith
      · have hgt : δ < |((t : ℝ) - x)| := not_le.mp htd
        have hba : |((t : ℝ) - x)| ≤ b - a := abs_le.mpr
          ⟨by linarith [t.2.1, x.2.2], by linarith [t.2.2, x.2.1]⟩
        have hpow_le : |((t : ℝ) - x)| ^ ((r : ℝ) + (α : ℝ)) ≤
            (b - a) ^ ((r : ℝ) + (α : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hba (by positivity)
        have hsq : 1 ≤ ((t : ℝ) - x) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr
          (by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hgt.le 2)
        have h2 : (b - a) ^ ((r : ℝ) + (α : ℝ)) ≤
            ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2) * ((t : ℝ) - x) ^ 2 :=
          (mul_one _).symm.trans_le
            ((mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)).trans_eq
              (by ring))
        have h1 : 0 ≤ δ ^ ((r : ℝ) + (α : ℝ)) := Real.rpow_nonneg hδ.le _
        linarith
    have hmul := mul_le_mul_of_nonneg_left hpow
      (div_nonneg M.coe_nonneg (by positivity : (0 : ℝ) < (r ! : ℝ)).le)
    exact hrem.trans (hmul.trans_eq (by dsimp [A, B]; ring))
  have hL_rem : |L (taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))) x| ≤
      A * L 1 x + B * L.centralMoment 2 x := by
    calc
      |L (taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))) x|
          ≤ L |taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))| x :=
            L.abs_apply_le_apply_abs _ x
      _ ≤ L (A • (1 : C(Icc a b, ℝ)) + B • d ^ 2) x := L.monotone hpt x
      _ = A * L 1 x + B * L.centralMoment 2 x := by
          rw [map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
          dsimp only [d]
          rw [← centralMoment_def]
  have hsplit : taylorApproxOp a b hab r hψ L x - ψ x =
      ψ x * (L 1 x - 1) +
        L (taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))) x := by
    rw [taylorApproxOp_apply, map_sub, map_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  calc
    |ψ x * (L 1 x - 1) + L (taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))) x|
        ≤ |ψ x| * |L 1 x - 1| +
            |L (taylorLocalPoly ψ r a b hab hψ x - (ψ x) • (1 : C(Icc a b, ℝ))) x| := by
          rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |ψ x| * |L 1 x - 1| + (A * L 1 x + B * L.centralMoment 2 x) :=
          add_le_add le_rfl hL_rem
    _ = |ψ x| * |L 1 x - 1| +
          ((M : ℝ) / (r ! : ℝ)) *
            (δ ^ ((r : ℝ) + (α : ℝ)) * L 1 x +
              ((b - a) ^ ((r : ℝ) + (α : ℝ)) / δ ^ 2) * L.centralMoment 2 x) := by
          dsimp [A, B]; ring

end TaylorOperators

section SeriesOperators

private lemma tendstoUniformly_partialSum_of_hasSum_one (a b : ℝ) (ρ : ℕ → C(Icc a b, ℝ))
    (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ρ k) atTop (𝓝 (1 : C(Icc a b, ℝ))) := by
  let R : ℕ → C(Icc a b, ℝ) := fun n ↦ ∑ k ∈ Finset.range n, ρ k
  have hR_mono : Monotone R := by
    refine monotone_nat_of_le_succ fun n x ↦ ?_
    simp only [R, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hρ_nonneg n x)
  have hR_pt : ∀ x : Icc a b, Tendsto (fun n ↦ R n x) atTop (𝓝 ((1 : C(Icc a b, ℝ)) x)) := by
    intro x
    simpa [R, ContinuousMap.coe_sum, Finset.sum_apply] using (hρ_sum x).tendsto_sum_nat
  exact ContinuousMap.tendsto_of_monotone_of_pointwise hR_mono hR_pt

private lemma tendstoUniformly_seriesPosLinearMap (a b : ℝ) (xNode : ℕ → Icc a b)
    (ρ : ℕ → C(Icc a b, ℝ)) (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) (f : C(Icc a b, ℝ)) :
    TendstoUniformly (fun n (x : Icc a b) ↦ ∑ k ∈ Finset.range n, ρ k x * f (xNode k))
      (fun x : Icc a b ↦ ∑' k : ℕ, ρ k x * f (xNode k)) atTop := by
  have hR_lim := tendstoUniformly_partialSum_of_hasSum_one a b ρ hρ_nonneg hρ_sum
  rw [tendsto_iff_norm_sub_tendsto_zero] at hR_lim
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hR_lim.const_mul (‖f‖ + 1))) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hsum_k : Summable fun k : ℕ ↦ ρ k x * f (xNode k) := by
    refine ((hρ_sum x).summable.mul_right ‖f‖).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg k x)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (xNode k)) (hρ_nonneg k x)
  have hrem_eq : (∑' k : ℕ, ρ k x * f (xNode k)) -
      (∑ k ∈ Finset.range n, ρ k x * f (xNode k)) =
      ∑' k : ℕ, ρ (k + n) x * f (xNode (k + n)) := by
    rw [← hsum_k.sum_add_tsum_nat_add n]; ring
  have hrho_tail_sum : Summable fun k : ℕ ↦ ρ (k + n) x :=
    (summable_nat_add_iff n).mpr (hρ_sum x).summable
  have hrho_tail : ∑' k : ℕ, ρ (k + n) x = 1 - ∑ k ∈ Finset.range n, ρ k x := by
    have hsplit := (hρ_sum x).summable.sum_add_tsum_nat_add n
    rw [(hρ_sum x).tsum_eq] at hsplit
    linarith
  have htail_le : |∑' k : ℕ, ρ (k + n) x * f (xNode (k + n))| ≤
      ‖f‖ * (1 - ∑ k ∈ Finset.range n, ρ k x) := by
    have hsum_tail := (summable_nat_add_iff n).mpr hsum_k
    have hbound_seq : Summable fun k : ℕ ↦ ‖f‖ * ρ (k + n) x := hrho_tail_sum.mul_left ‖f‖
    have hle := hsum_tail.tsum_le_tsum (fun k ↦ by
      rw [mul_comm ‖f‖ (ρ (k + n) x)]
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hρ_nonneg (k + n) x)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hρ_nonneg (k + n) x))) hbound_seq
    have hge := hbound_seq.neg.tsum_le_tsum (fun k ↦ by
      have habs : |f (xNode (k + n))| ≤ ‖f‖ := f.norm_coe_le_norm (xNode (k + n))
      nlinarith [(abs_le.mp habs).1, hρ_nonneg (k + n) x]) hsum_tail
    rw [hrho_tail_sum.tsum_mul_left ‖f‖, hrho_tail] at hle
    rw [tsum_neg, hrho_tail_sum.tsum_mul_left ‖f‖, hrho_tail] at hge
    exact abs_le.mpr ⟨hge, hle⟩
  have hnorm_sub : 1 - ∑ k ∈ Finset.range n, ρ k x ≤ ‖(∑ k ∈ Finset.range n, ρ k) - 1‖ := by
    have h1 := ((∑ k ∈ Finset.range n, ρ k) - 1).norm_coe_le_norm x
    rw [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply,
      Real.norm_eq_abs, abs_sub_comm] at h1
    exact (le_abs_self _).trans h1
  have hNn := hN n hn
  rw [Real.dist_eq, mul_zero, sub_zero,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))] at hNn
  rw [Real.dist_eq, hrem_eq]
  have h0_nn : 0 ≤ ‖(∑ k ∈ Finset.range n, ρ k) - 1‖ := norm_nonneg _
  have hle1 : |∑' k : ℕ, ρ (k + n) x * f (xNode (k + n))| ≤
      ‖f‖ * ‖(∑ k ∈ Finset.range n, ρ k) - 1‖ :=
    htail_le.trans (mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _))
  nlinarith

/-- Positive linear operator on `C([a, b], ℝ)` defined by an infinite positive partition-of-unity
series `(f, x) ↦ ∑' k, ρ k x * f (xNode k)`, justified via Dini's theorem. -/
noncomputable def seriesPosLinearMap (a b : ℝ) (xNode : ℕ → Icc a b) (ρ : ℕ → C(Icc a b, ℝ))
    (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) :
    C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ) where
  toFun f := ⟨fun x : Icc a b ↦ ∑' k : ℕ, ρ k x * f (xNode k), by
    refine (tendstoUniformly_seriesPosLinearMap a b xNode ρ hρ_nonneg hρ_sum f).continuous ?_
    exact (Filter.Eventually.of_forall fun n ↦ by fun_prop).frequently⟩
  map_add' f g := ContinuousMap.ext fun x ↦ by
    have hf : Summable fun k ↦ ρ k x * f (xNode k) :=
      ((hρ_sum x).summable.mul_right ‖f‖).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg k x)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hρ_nonneg k x)
    have hg : Summable fun k ↦ ρ k x * g (xNode k) :=
      ((hρ_sum x).summable.mul_right ‖g‖).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg k x)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (hρ_nonneg k x)
    change (∑' k, ρ k x * (f (xNode k) + g (xNode k))) = _
    simp only [mul_add]
    exact hf.tsum_add hg
  map_smul' c f := ContinuousMap.ext fun x ↦ by
    have heq : (fun k : ℕ ↦ ρ k x * (c * f (xNode k))) =
        fun k : ℕ ↦ c * (ρ k x * f (xNode k)) := funext fun k ↦ mul_left_comm _ _ _
    change (∑' k, ρ k x * (c * f (xNode k))) = c * ∑' k, ρ k x * f (xNode k)
    rw [heq, tsum_mul_left]
  monotone' f g hfg := ContinuousMap.le_def.mpr fun x ↦ by
    have hf : Summable fun k ↦ ρ k x * f (xNode k) :=
      ((hρ_sum x).summable.mul_right ‖f‖).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg k x)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hρ_nonneg k x)
    have hg : Summable fun k ↦ ρ k x * g (xNode k) :=
      ((hρ_sum x).summable.mul_right ‖g‖).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg k x)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (hρ_nonneg k x)
    exact hf.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hfg (xNode k)) (hρ_nonneg k x)) hg

@[simp, grind =]
theorem seriesPosLinearMap_apply (a b : ℝ) (xNode : ℕ → Icc a b) (ρ : ℕ → C(Icc a b, ℝ))
    (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) (f : C(Icc a b, ℝ)) (x : Icc a b) :
    seriesPosLinearMap a b xNode ρ hρ_nonneg hρ_sum f x = ∑' k : ℕ, ρ k x * f (xNode k) := rfl

@[simp, grind =]
theorem seriesPosLinearMap_one (a b : ℝ) (xNode : ℕ → Icc a b) (ρ : ℕ → C(Icc a b, ℝ))
    (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) :
    seriesPosLinearMap a b xNode ρ hρ_nonneg hρ_sum 1 = 1 :=
  ContinuousMap.ext fun x ↦ by
    simpa [seriesPosLinearMap_apply] using (hρ_sum x).tsum_eq

/-- Explicit series formula for the $r$-th order Taylor generalization of `seriesPosLinearMap`. -/
theorem taylorApproxOp_seriesPosLinearMap {a b : ℝ} (hab : a < b) (r : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ r ψ (Icc a b)) (xNode : ℕ → Icc a b) (ρ : ℕ → C(Icc a b, ℝ))
    (hρ_nonneg : ∀ k : ℕ, ∀ x : Icc a b, 0 ≤ ρ k x)
    (hρ_sum : ∀ x : Icc a b, HasSum (fun k ↦ ρ k x) 1) (x : Icc a b) :
    taylorApproxOp a b hab r hψ (seriesPosLinearMap a b xNode ρ hρ_nonneg hρ_sum) x =
      ∑' k : ℕ, ρ k x * taylorWithinEval ψ r (Icc a b) (xNode k) x := by
  simp [taylorApproxOp_apply, seriesPosLinearMap_apply, taylorLocalPoly_apply]

end SeriesOperators

end PositiveLinearMap
