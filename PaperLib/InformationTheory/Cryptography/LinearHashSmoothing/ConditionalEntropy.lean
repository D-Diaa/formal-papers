module

public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.Distances

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Rényi Entropy Decomposition Bounds

This module defines coordinate-subset marginal distributions
`PaperLib.InformationTheory.marginalPMF` and conditional slice distributions
`PaperLib.InformationTheory.condSlicePMF` on product spaces `I → A`, bridges conditional slices
to first-coordinate conditional distributions `PaperLib.InformationTheory.condFstPMF`, and proves
the conditional Rényi entropy decomposition bounds (`\label{thm:lhs-conditional-renyi}`).

## Main declarations

* `PaperLib.InformationTheory.marginalPMF`, `PaperLib.InformationTheory.marginalPMF_def`,
  `PaperLib.InformationTheory.marginalPMF_apply`,
  `PaperLib.InformationTheory.marginalPMF_apply_fintype`: marginal probability mass function of
  `pX : PMF (I → A)` on a finite coordinate subset `R : Finset I`.
* `PaperLib.InformationTheory.condSlicePMF`, `PaperLib.InformationTheory.condSlicePMF_def`,
  `PaperLib.InformationTheory.condSlicePMF_apply`,
  `PaperLib.InformationTheory.toReal_condSlicePMF_apply`,
  `PaperLib.InformationTheory.support_condSlicePMF`: conditional slice probability mass function
  of `pX : PMF (I → A)` given coordinate restriction `(fun i : R ↦ x i.1) = z` for
  `z ∈ (marginalPMF pX R).support`.
* `PaperLib.InformationTheory.exists_mem_support_renyiEntropyBase_le_sub`: product conditional
  Rényi entropy bound $\min_{y \in \mathrm{supp}(p_Y)} H_p^{(q)}(X \mid Y = y) \le
  H_p^{(q)}(X, Y) - H_p^{(q)}(Y)$ for $q > 1$ and $p > 1$.
* `PaperLib.InformationTheory.exists_mem_support_condSlicePMF_renyiEntropyBase_le`:
  coordinate-slice conditional Rényi entropy bound $\min_{z \in \mathrm{supp}(p_{X_R})}
  H_p^{(q)}(X \mid X_R = z) \le H_p^{(q)}(X) - H_p^{(q)}(X_R)$ on `Fin n → A`.
* `PaperLib.InformationTheory.exists_mem_powersetCard_support_renyiEntropyBase_le`: uniform
  $r$-subset conditional Rényi entropy bound
  $\min_{R \in \binom{[n]}{r},\, z \in \mathrm{supp}(p_{X_R})}
  H_p^{(q)}(X \mid X_R = z) \le H_p^{(q)}(X) - \max_{R \in \binom{[n]}{r}} H_p^{(q)}(X_R)$.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section ConditionalSlice

/-- Marginal probability mass function of `pX : PMF (I → A)` on a coordinate subset
`R : Finset I`, obtained by pushing forward along coordinate restriction
`x ↦ (fun i : R ↦ x i.1)`. -/
noncomputable def marginalPMF {I A : Type*} (pX : PMF (I → A)) (R : Finset I) : PMF (R → A) :=
  pX.map fun x i ↦ x i.1

/-- Definitional unfolding of `marginalPMF`. -/
theorem marginalPMF_def {I A : Type*} (pX : PMF (I → A)) (R : Finset I) :
    marginalPMF pX R = pX.map fun x i ↦ x i.1 := by
  rfl

/-- Pointwise evaluation of `marginalPMF pX R` at `z : R → A`. -/
@[simp, grind =]
theorem marginalPMF_apply {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A) :
    marginalPMF pX R z =
      ∑' x : I → A, @ite ℝ≥0∞ ((fun i : R ↦ x i.1) = z) (Classical.propDecidable _) (pX x) 0 := by
  classical
  rw [marginalPMF_def, PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases h : (fun i : R ↦ x i.1) = z
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Finite-type summation formula for `marginalPMF pX R z` when `I` has decidable equality and
`I`, `A` are finite. -/
theorem marginalPMF_apply_fintype {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (pX : PMF (I → A)) (R : Finset I) (z : R → A) :
    marginalPMF pX R z =
      ∑ x : I → A, @ite ℝ≥0∞ ((fun i : R ↦ x i.1) = z) (Classical.propDecidable _) (pX x) 0 := by
  rw [marginalPMF_apply, tsum_fintype]

/-- Conditional slice probability mass function of `pX : PMF (I → A)` given coordinate
restriction `(fun i : R ↦ x i.1) = z`, for `z ∈ (marginalPMF pX R).support`. -/
noncomputable def condSlicePMF {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ (marginalPMF pX R).support) : PMF (I → A) :=
  pX.filter {x : I → A | (fun i : R ↦ x i.1) = z} (by
    obtain ⟨x, hx, hxz⟩ :=
      (PMF.mem_support_map_iff (fun x (i : R) ↦ x i.1) pX z).1 (marginalPMF_def pX R ▸ hz)
    exact ⟨x, hxz, hx⟩)

/-- Definitional unfolding of `condSlicePMF`. -/
theorem condSlicePMF_def {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ (marginalPMF pX R).support) :
    condSlicePMF pX R z hz =
      pX.filter {x : I → A | (fun i : R ↦ x i.1) = z} (by
        obtain ⟨x, hx, hxz⟩ :=
          (PMF.mem_support_map_iff (fun x (i : R) ↦ x i.1) pX z).1 (marginalPMF_def pX R ▸ hz)
        exact ⟨x, hxz, hx⟩) := by
  rfl

/-- Pointwise evaluation of `condSlicePMF pX R z hz` at `x : I → A`. -/
@[simp, grind =]
theorem condSlicePMF_apply {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ (marginalPMF pX R).support) (x : I → A) :
    condSlicePMF pX R z hz x =
      @ite ℝ≥0∞ ((fun i : R ↦ x i.1) = z) (Classical.propDecidable _)
        (pX x / marginalPMF pX R z) 0 := by
  classical
  rw [condSlicePMF_def, PMF.filter_apply]
  have hden : (∑' x' : I → A, ({x' : I → A | (fun i : R ↦ x' i.1) = z}.indicator pX) x') =
      marginalPMF pX R z := by
    rw [marginalPMF_apply]
    refine tsum_congr fun x' ↦ ?_
    by_cases hx' : (fun i : R ↦ x' i.1) = z
    · rw [Set.indicator_of_mem hx', ite_eq_left hx']
    · rw [Set.indicator_of_notMem hx', ite_eq_right hx']
  rw [hden]
  by_cases hx : (fun i : R ↦ x i.1) = z
  · rw [Set.indicator_of_mem hx, ite_eq_left hx, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem hx, ite_eq_right hx, zero_mul]

/-- Real-valued pointwise evaluation of `condSlicePMF pX R z hz` at `x : I → A`. -/
theorem toReal_condSlicePMF_apply {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ (marginalPMF pX R).support) (x : I → A) :
    (condSlicePMF pX R z hz x).toReal =
      @ite ℝ ((fun i : R ↦ x i.1) = z) (Classical.propDecidable _)
        ((pX x).toReal / (marginalPMF pX R z).toReal) 0 := by
  rw [condSlicePMF_apply]
  by_cases hx : (fun i : R ↦ x i.1) = z
  · rw [ite_eq_left hx, ite_eq_left hx, ENNReal.toReal_div]
  · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.toReal_zero]

/-- The support of `condSlicePMF pX R z hz` consists of all `x ∈ pX.support` restricting to `z`
on `R`. -/
@[simp]
theorem support_condSlicePMF {I A : Type*} (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ (marginalPMF pX R).support) :
    (condSlicePMF pX R z hz).support = {x : I → A | (fun i : R ↦ x i.1) = z} ∩ pX.support := by
  rw [condSlicePMF_def, PMF.support_filter]

end ConditionalSlice

section ConditionalRenyi

private def piSplitEquiv (I A : Type*) [Fintype I] [DecidableEq I] (R : Finset I) :
    (I → A) ≃ (↥(Rᶜ) → A) × (R → A) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p i := if hi : i ∈ R then p.2 ⟨i, hi⟩ else p.1 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := funext fun i ↦ by
    by_cases hi : i ∈ R
    · exact dite_eq_left hi
    · exact dite_eq_right hi
  right_inv p := Prod.ext
    (funext fun ⟨i, hi⟩ ↦ dite_eq_right (Finset.mem_compl.mp hi))
    (funext fun ⟨i, hi⟩ ↦ dite_eq_left hi)

private lemma map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply]
  refine (tsum_eq_single (e.symm b) fun a ha ↦ ?_).trans (by simp)
  simp [show b ≠ e a from fun h ↦ ha (e.injective (by simpa using h.symm))]

private lemma map_snd_piSplitEquiv {I A : Type*} [Fintype I] [DecidableEq I]
    (pX : PMF (I → A)) (R : Finset I) :
    (pX.map (piSplitEquiv I A R)).map Prod.snd = marginalPMF pX R :=
  (PMF.map_comp (piSplitEquiv I A R) pX Prod.snd).trans (marginalPMF_def pX R).symm

private lemma renyiEntropyBase_condSlicePMF {I A : Type*} [Fintype I] [DecidableEq I]
    (q : ℝ) (α : ℝ≥0∞) (pX : PMF (I → A)) (R : Finset I) (z : R → A)
    (hz : z ∈ ((pX.map (piSplitEquiv I A R)).map Prod.snd).support) :
    renyiEntropyBase q α (condSlicePMF pX R z (map_snd_piSplitEquiv pX R ▸ hz)) =
      renyiEntropyBase q α (condFstPMF (pX.map (piSplitEquiv I A R)) z hz) := by
  classical
  set e := piSplitEquiv I A R
  set pXY := pX.map e
  have hmap_snd : pXY.map Prod.snd = marginalPMF pX R := map_snd_piSplitEquiv pX R
  have hz' : z ∈ (marginalPMF pX R).support := hmap_snd ▸ hz
  have hmap_slice :
      (condSlicePMF pX R z hz').map e = (condFstPMF pXY z hz).prod (PMF.pure z) := by
    ext ⟨u, w⟩
    rw [map_equiv_apply e (condSlicePMF pX R z hz') (u, w), condSlicePMF_apply,
      PMF.prod_apply, PMF.pure_apply]
    have hrest : (fun i : R ↦ (e.symm (u, w)) i.1) = w :=
      congrArg Prod.snd (e.apply_symm_apply (u, w))
    rw [hrest]
    by_cases hwz : w = z
    · subst hwz
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, condFstPMF_apply,
        ← map_equiv_apply e pX (u, w), hmap_snd]
    · rw [ite_eq_right hwz, ite_eq_right hwz, mul_zero]
  have hpmf : pmfRenyiEntropy α (condSlicePMF pX R z hz') =
      pmfRenyiEntropy α (condFstPMF pXY z hz) := by
    calc
      pmfRenyiEntropy α (condSlicePMF pX R z hz')
          = pmfRenyiEntropy α ((condSlicePMF pX R z hz').map e) :=
            (pmfRenyiEntropy_map_equiv e α (condSlicePMF pX R z hz')).symm
      _ = pmfRenyiEntropy α ((condFstPMF pXY z hz).prod (PMF.pure z)) := by rw [hmap_slice]
      _ = pmfRenyiEntropy α (condFstPMF pXY z hz) + pmfRenyiEntropy α (PMF.pure z) :=
            pmfRenyiEntropy_prod α _ _
      _ = pmfRenyiEntropy α (condFstPMF pXY z hz) := by rw [pmfRenyiEntropy_pure, add_zero]
  rw [renyiEntropyBase_def, renyiEntropyBase_def, hpmf]

private lemma sum_rpow_pos_of_fintype {Z : Type*} [Fintype Z] (P : PMF Z) (p : ℝ) :
    0 < ∑ z : Z, (P z).toReal ^ p := by
  obtain ⟨z₀, hz₀⟩ := P.support_nonempty
  have hz₀_pos : 0 < (P z₀).toReal :=
    ENNReal.toReal_pos ((P.mem_support_iff z₀).1 hz₀) (P.apply_ne_top z₀)
  exact (Real.rpow_pos_of_pos hz₀_pos p).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
      (Finset.mem_univ z₀))

/-- **Conditional Rényi entropy decomposition bound (product form)**: for finite types `X` and `Y`,
a joint probability mass function `pXY : PMF (X × Y)`, and real orders `q > 1` and `p > 1`, there
exists a supported outcome `y ∈ (pXY.map Prod.snd).support` such that
$H_p^{(q)}(X \mid Y = y) \le H_p^{(q)}(X, Y) - H_p^{(q)}(Y)$. -/
theorem exists_mem_support_renyiEntropyBase_le_sub {X Y : Type*} [Finite X] [Finite Y]
    (pXY : PMF (X × Y)) {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    ∃ (y : Y) (hy : y ∈ (pXY.map Prod.snd).support),
      renyiEntropyBase q (ENNReal.ofReal p) (condFstPMF pXY y hy) ≤
        renyiEntropyBase q (ENNReal.ofReal p) pXY -
          renyiEntropyBase q (ENNReal.ofReal p) (pXY.map Prod.snd) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  set pY : PMF Y := pXY.map Prod.snd
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hα0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hα1 : ENNReal.ofReal p ≠ 1 := (ENNReal.one_lt_ofReal.mpr hp).ne'
  have hαtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let condSum : Y → ℝ := fun y ↦ ∑ x : X, ((pXY (x, y)).toReal / (pY y).toReal) ^ p
  let suppFinset : Finset Y := Finset.univ.filter (fun y ↦ y ∈ pY.support)
  obtain ⟨y₀, hy₀⟩ := pY.support_nonempty
  obtain ⟨y', hy'_mem, hy'_max⟩ :=
    Finset.exists_max_image suppFinset condSum ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  have hy' : y' ∈ pY.support := (Finset.mem_filter.mp hy'_mem).2
  have hsum_le : ∑ z : X × Y, (pXY z).toReal ^ p ≤
      (∑ y : Y, (pY y).toReal ^ p) * condSum y' := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ pY.support
    · have hy_pos : 0 < (pY y).toReal :=
        ENNReal.toReal_pos ((pY.mem_support_iff y).1 hy) (pY.apply_ne_top y)
      have hrow : ∑ x : X, (pXY (x, y)).toReal ^ p = (pY y).toReal ^ p * condSum y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Real.mul_rpow hy_pos.le (div_nonneg ENNReal.toReal_nonneg hy_pos.le),
          mul_div_cancel₀ _ hy_pos.ne']
      rw [hrow]
      exact mul_le_mul_of_nonneg_left
        (hy'_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩))
        (Real.rpow_nonneg ENNReal.toReal_nonneg p)
    · have hy0 : pY y = 0 := (pY.apply_eq_zero_iff y).2 hy
      have hxy0 : ∀ x : X, pXY (x, y) = 0 := fun x ↦ by
        have hsum_y : pY y = ∑ x' : X, pXY (x', y) := pXY.map_snd_apply_fintype y
        rw [hy0, eq_comm, Finset.sum_eq_zero_iff] at hsum_y
        exact hsum_y x (Finset.mem_univ x)
      simp [hy0, hxy0, Real.zero_rpow hp_pos.ne']
  have hS_cond_eq : ∑ x : X, (condFstPMF pXY y' hy' x).toReal ^ p = condSum y' :=
    Finset.sum_congr rfl fun x _ ↦ by rw [toReal_condFstPMF_apply]
  have hS_xy_pos : 0 < ∑ z : X × Y, (pXY z).toReal ^ p := sum_rpow_pos_of_fintype pXY p
  have hS_y_pos : 0 < ∑ y : Y, (pY y).toReal ^ p := sum_rpow_pos_of_fintype pY p
  have hS_cond_pos : 0 < condSum y' :=
    hS_cond_eq ▸ sum_rpow_pos_of_fintype (condFstPMF pXY y' hy') p
  have hlog_le : Real.log (∑ z : X × Y, (pXY z).toReal ^ p) ≤
      Real.log (∑ y : Y, (pY y).toReal ^ p) + Real.log (condSum y') := by
    rw [← Real.log_mul hS_y_pos.ne' hS_cond_pos.ne']
    exact Real.log_le_log hS_xy_pos hsum_le
  have hlogb_le : -Real.logb q (condSum y') ≤
      Real.logb q (∑ y : Y, (pY y).toReal ^ p) -
        Real.logb q (∑ z : X × Y, (pXY z).toReal ^ p) := by
    rw [Real.logb, Real.logb, Real.logb, ← neg_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos hq).le
  have hinv_eq : (1 - p)⁻¹ = -(p - 1)⁻¹ := by
    rw [← inv_neg, neg_sub]
  refine ⟨y', hy', ?_⟩
  rw [renyiEntropyBase_fintype q hα0 hα1 hαtop, renyiEntropyBase_fintype q hα0 hα1 hαtop,
    renyiEntropyBase_fintype q hα0 hα1 hαtop, hα_toReal, hS_cond_eq, hinv_eq]
  calc
    -(p - 1)⁻¹ * Real.logb q (condSum y')
        = (p - 1)⁻¹ * (-Real.logb q (condSum y')) := by ring
    _ ≤ (p - 1)⁻¹ * (Real.logb q (∑ y : Y, (pY y).toReal ^ p) -
          Real.logb q (∑ z : X × Y, (pXY z).toReal ^ p)) :=
        mul_le_mul_of_nonneg_left hlogb_le (inv_nonneg.2 (sub_pos.2 hp).le)
    _ = -(p - 1)⁻¹ * Real.logb q (∑ z : X × Y, (pXY z).toReal ^ p) -
          -(p - 1)⁻¹ * Real.logb q (∑ y : Y, (pY y).toReal ^ p) := by ring

/-- **Conditional Rényi entropy decomposition bound (coordinate-slice form)**: for a finite
alphabet `A`, a probability mass function `pX : PMF (Fin n → A)`, a coordinate subset
`R : Finset (Fin n)`, and real orders `q > 1` and `p > 1`, there exists
`z ∈ (marginalPMF pX R).support` such that
$H_p^{(q)}(X \mid X_R = z) \le H_p^{(q)}(X) - H_p^{(q)}(X_R)$. -/
theorem exists_mem_support_condSlicePMF_renyiEntropyBase_le {A : Type*} [Finite A]
    {n : ℕ} (pX : PMF (Fin n → A)) (R : Finset (Fin n)) {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    ∃ (z : R → A) (hz : z ∈ (marginalPMF pX R).support),
      renyiEntropyBase q (ENNReal.ofReal p) (condSlicePMF pX R z hz) ≤
        renyiEntropyBase q (ENNReal.ofReal p) pX -
          renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R) := by
  cases nonempty_fintype A
  set e := piSplitEquiv (Fin n) A R
  set pXY := pX.map e
  obtain ⟨z, hz, hle⟩ := exists_mem_support_renyiEntropyBase_le_sub pXY hq hp
  have hmap_snd : pXY.map Prod.snd = marginalPMF pX R := map_snd_piSplitEquiv pX R
  have hz' : z ∈ (marginalPMF pX R).support := hmap_snd ▸ hz
  refine ⟨z, hz', ?_⟩
  have hslice_eq :
      renyiEntropyBase q (ENNReal.ofReal p) (condSlicePMF pX R z hz') =
        renyiEntropyBase q (ENNReal.ofReal p) (condFstPMF pXY z hz) :=
    renyiEntropyBase_condSlicePMF q (ENNReal.ofReal p) pX R z hz
  have hpX_eq :
      renyiEntropyBase q (ENNReal.ofReal p) pXY = renyiEntropyBase q (ENNReal.ofReal p) pX := by
    rw [renyiEntropyBase_def, renyiEntropyBase_def, pmfRenyiEntropy_map_equiv]
  have hmarg_eq :
      renyiEntropyBase q (ENNReal.ofReal p) (pXY.map Prod.snd) =
        renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R) := by
    rw [hmap_snd]
  linarith

/-- **Conditional Rényi entropy decomposition bound (uniform $r$-subset form)**: for a finite
alphabet `A`, `r ≤ n`, a probability mass function `pX : PMF (Fin n → A)`, and real orders
`q > 1` and `p > 1`, letting $S = \binom{[n]}{r}$, there exist `R₀ ∈ S` and
`z ∈ (marginalPMF pX R₀).support` such that for every `R ∈ S`,
$H_p^{(q)}(X \mid X_{R_0} = z) \le H_p^{(q)}(X) - H_p^{(q)}(X_R)$. -/
theorem exists_mem_powersetCard_support_renyiEntropyBase_le {A : Type*} [Finite A]
    {n r : ℕ} (hr : r ≤ n) (pX : PMF (Fin n → A)) {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    ∃ R₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ∃ (z : R₀ → A) (hz : z ∈ (marginalPMF pX R₀).support),
        ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          renyiEntropyBase q (ENNReal.ofReal p) (condSlicePMF pX R₀ z hz) ≤
            renyiEntropyBase q (ENNReal.ofReal p) pX -
              renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R) := by
  classical
  cases nonempty_fintype A
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have hS_ne : S.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ, Fintype.card_fin] using hr)
  obtain ⟨R₀, hR₀, hR₀_max⟩ :=
    Finset.exists_max_image S (fun R ↦ renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R))
      hS_ne
  obtain ⟨z, hz, hle⟩ := exists_mem_support_condSlicePMF_renyiEntropyBase_le pX R₀ hq hp
  refine ⟨R₀, hR₀, z, hz, fun R hR ↦ ?_⟩
  have hmax_R :
      renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R) ≤
        renyiEntropyBase q (ENNReal.ofReal p) (marginalPMF pX R₀) := hR₀_max R hR
  linarith

end ConditionalRenyi

section Witnesses

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t i := match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv
    | (_, _, _) => rfl

private def singletonBoolEquiv (i₀ : Fin 3) : (({i₀} : Finset (Fin 3)) → Bool) ≃ Bool where
  toFun z := z ⟨i₀, Finset.mem_singleton_self i₀⟩
  invFun b _ := b
  left_inv z := funext fun ⟨j, hj⟩ ↦ by
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  right_inv _ := rfl

private lemma sum_finThreeBool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ x : Fin 3 → Bool, f x) =
      f (finThreeBoolEquiv.symm (true, true, true)) +
        f (finThreeBoolEquiv.symm (true, true, false)) +
      (f (finThreeBoolEquiv.symm (true, false, true)) +
        f (finThreeBoolEquiv.symm (true, false, false))) +
      (f (finThreeBoolEquiv.symm (false, true, true)) +
        f (finThreeBoolEquiv.symm (false, true, false)) +
      (f (finThreeBoolEquiv.symm (false, false, true)) +
        f (finThreeBoolEquiv.symm (false, false, false)))) := by
  rw [Fintype.sum_equiv finThreeBoolEquiv _
    (fun t ↦ f (finThreeBoolEquiv.symm t)) (fun x ↦ by simp)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

private lemma restrict_singleton_eq_iff (i : Fin 3) (x : Fin 3 → Bool) (b : Bool) :
    ((fun j : ({i} : Finset (Fin 3)) ↦ x j.1) = fun _ ↦ b) ↔ x i = b := by
  constructor
  · intro h
    exact congrArg (fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩) h
  · intro h
    ext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact h

/-- Concrete non-vacuity and strict-gap witness on `Fin 3 → Bool`: exhibits a correlated
distribution `pX` on `Fin 3 → Bool` (`q = 2`, `p = 2`, `r = 1`), a coordinate singleton
`R₀ = {1}`, and a supported outcome `z₀` with strictly positive conditional collision entropy
satisfying the strict decomposition inequality against every `1`-element coordinate subset. -/
private theorem exists_fin_three_bool_conditional_renyi_witness :
    ∃ pX : PMF (Fin 3 → Bool),
      ∃ R₀ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1,
        ∃ (z : R₀ → Bool) (hz : z ∈ (marginalPMF pX R₀).support),
      0 < renyiEntropyBase 2 (ENNReal.ofReal 2) (condSlicePMF pX R₀ z hz) ∧
      ∀ R ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1,
        renyiEntropyBase 2 (ENNReal.ofReal 2) (condSlicePMF pX R₀ z hz) <
          renyiEntropyBase 2 (ENNReal.ofReal 2) pX -
            renyiEntropyBase 2 (ENNReal.ofReal 2) (marginalPMF pX R) := by
  let w : (Fin 3 → Bool) → ℝ≥0∞ := fun x ↦
    if x 0 = true ∧ x 1 = true ∧ x 2 = true then ENNReal.ofReal (1 / 2)
    else if x 0 = true ∧ x 1 = false ∧ x 2 = false then ENNReal.ofReal (1 / 4)
    else if x 0 = false ∧ x 1 = true ∧ x 2 = false then ENNReal.ofReal (1 / 8)
    else if x 0 = false ∧ x 1 = false ∧ x 2 = true then ENNReal.ofReal (1 / 8)
    else 0
  have hw_sum : ∑ x : Fin 3 → Bool, w x = 1 := by
    refine (sum_finThreeBool w).trans ?_
    dsimp [w, finThreeBoolEquiv]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let pX : PMF (Fin 3 → Bool) := PMF.ofFintype w hw_sum
  have hpX_apply : ∀ x, pX x = w x := fun _ ↦ rfl
  have hpX_rpow : ∑ x : Fin 3 → Bool, (pX x).toReal ^ (2 : ℝ) = 11 / 32 := by
    refine (sum_finThreeBool fun x ↦ (pX x).toReal ^ (2 : ℝ)).trans ?_
    simp only [hpX_apply]
    dsimp [w, finThreeBoolEquiv]
    norm_num
  have hmarg_eval : ∀ (i : Fin 3) (b : Bool),
      marginalPMF pX {i} ((singletonBoolEquiv i).symm b) =
        ∑ x : Fin 3 → Bool, if x i = b then w x else 0 := fun i b ↦ by
    rw [marginalPMF_apply_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : ((fun j : ({i} : Finset (Fin 3)) ↦ x j.1) = (singletonBoolEquiv i).symm b) ↔
        x i = b :=
      restrict_singleton_eq_iff i x b
    by_cases h : x i = b
    · rw [ite_eq_left (heq.mpr h), ite_eq_left h, hpX_apply]
    · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]
  let R₀ : Finset (Fin 3) := {1}
  have hR₀ : R₀ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1 := by decide
  let z₀ : R₀ → Bool := fun _ ↦ true
  have hmarg1_true : marginalPMF pX R₀ z₀ = ENNReal.ofReal (5 / 8) := by
    have hz₀_eq : z₀ = (singletonBoolEquiv 1).symm true := rfl
    rw [hz₀_eq, hmarg_eval 1 true]
    refine (sum_finThreeBool _).trans ?_
    dsimp [w, finThreeBoolEquiv]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hz₀ : z₀ ∈ (marginalPMF pX R₀).support := by
    rw [PMF.mem_support_iff, hmarg1_true]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have hcond_rpow :
      ∑ x : Fin 3 → Bool, (condSlicePMF pX R₀ z₀ hz₀ x).toReal ^ (2 : ℝ) = 17 / 25 := by
    refine (sum_finThreeBool fun x ↦ (condSlicePMF pX R₀ z₀ hz₀ x).toReal ^ (2 : ℝ)).trans ?_
    have hterm : ∀ x : Fin 3 → Bool,
        (condSlicePMF pX R₀ z₀ hz₀ x).toReal ^ (2 : ℝ) =
          if x 1 = true then ((w x).toReal / (5 / 8 : ℝ)) ^ (2 : ℝ) else 0 := fun x ↦ by
      rw [toReal_condSlicePMF_apply, hpX_apply, hmarg1_true, ENNReal.toReal_ofReal (by norm_num)]
      have heq : ((fun j : ({1} : Finset (Fin 3)) ↦ x j.1) = z₀) ↔ x 1 = true :=
        restrict_singleton_eq_iff 1 x true
      by_cases h : x 1 = true
      · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]; norm_num
    simp_rw [hterm]
    dsimp [w, finThreeBoolEquiv]
    norm_num
  have hα0 : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have hα1 : ENNReal.ofReal 2 ≠ 1 := by norm_num
  have hαtop : ENNReal.ofReal 2 ≠ ∞ := ENNReal.ofReal_ne_top
  have hα2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
  have hH_cond :
      renyiEntropyBase 2 (ENNReal.ofReal 2) (condSlicePMF pX R₀ z₀ hz₀) =
        -Real.logb 2 (17 / 25) := by
    rw [renyiEntropyBase_fintype 2 hα0 hα1 hαtop, hα2, hcond_rpow]
    norm_num
  have hH_pX :
      renyiEntropyBase 2 (ENNReal.ofReal 2) pX = -Real.logb 2 (11 / 32) := by
    rw [renyiEntropyBase_fintype 2 hα0 hα1 hαtop, hα2, hpX_rpow]
    norm_num
  have hpos : 0 < renyiEntropyBase 2 (ENNReal.ofReal 2) (condSlicePMF pX R₀ z₀ hz₀) := by
    rw [hH_cond, neg_pos]
    exact Real.logb_neg one_lt_two (by norm_num) (by norm_num)
  refine ⟨pX, R₀, hR₀, z₀, hz₀, hpos, fun R hR ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hR).2
  have hmarg_rpow :
      17 / 32 ≤ ∑ z : ({i} : Finset (Fin 3)) → Bool, (marginalPMF pX {i} z).toReal ^ (2 : ℝ) := by
    rw [Fintype.sum_equiv (singletonBoolEquiv i) _
      (fun b ↦ (marginalPMF pX {i} ((singletonBoolEquiv i).symm b)).toReal ^ (2 : ℝ))
      (fun z ↦ by simp)]
    rw [Fintype.sum_bool, hmarg_eval i true, hmarg_eval i false]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · have ht : (∑ x : Fin 3 → Bool, if x ⟨0, hi⟩ = true then w x else 0) =
          ENNReal.ofReal (3 / 4) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hf : (∑ x : Fin 3 → Bool, if x ⟨0, hi⟩ = false then w x else 0) =
          ENNReal.ofReal (1 / 4) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [ht, hf]; norm_num
    · have ht : (∑ x : Fin 3 → Bool, if x ⟨1, hi⟩ = true then w x else 0) =
          ENNReal.ofReal (5 / 8) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hf : (∑ x : Fin 3 → Bool, if x ⟨1, hi⟩ = false then w x else 0) =
          ENNReal.ofReal (3 / 8) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [ht, hf]; norm_num
    · have ht : (∑ x : Fin 3 → Bool, if x ⟨2, hi⟩ = true then w x else 0) =
          ENNReal.ofReal (5 / 8) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hf : (∑ x : Fin 3 → Bool, if x ⟨2, hi⟩ = false then w x else 0) =
          ENNReal.ofReal (3 / 8) := by
        refine (sum_finThreeBool _).trans ?_
        dsimp [w, finThreeBoolEquiv]; norm_num
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [ht, hf]; norm_num
    · omega
  have hH_marg :
      renyiEntropyBase 2 (ENNReal.ofReal 2) (marginalPMF pX {i}) ≤ -Real.logb 2 (17 / 32) := by
    rw [renyiEntropyBase_fintype 2 hα0 hα1 hαtop, hα2]
    have hlog : Real.logb 2 (17 / 32) ≤
        Real.logb 2
          (∑ z : ({i} : Finset (Fin 3)) → Bool, (marginalPMF pX {i} z).toReal ^ (2 : ℝ)) :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) hmarg_rpow
    linarith
  have hstrict : -Real.logb 2 (17 / 25) < -Real.logb 2 (11 / 32) - (-Real.logb 2 (17 / 32)) := by
    rw [Real.logb, Real.logb, Real.logb, ← neg_div, ← neg_div, ← neg_div, ← sub_div]
    refine div_lt_div_of_pos_right ?_ (Real.log_pos one_lt_two)
    rw [neg_sub_neg, neg_lt_sub_iff_lt_add', ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Witnesses

end PaperLib.InformationTheory
