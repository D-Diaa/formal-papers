module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Probability.GaussianTail.GaussianGuerra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Vitale's Modified Gaussian Comparison Inequalities (Finite-Dimensional Case)

This module formalizes Vitale's (1996, 2000) finite-dimensional modified Gaussian comparison
inequalities under combined increment and marginal variance dominance, proved from standard Lean
axioms via the shared Guerra covariance interpolation engine in
`PaperLib.Probability.GaussianTail.GaussianGuerra`:

1. **Finite-dimensional modified Gaussian comparison**:
   If centered Gaussian vectors $X, Y$ on a nonempty finite index set $\iota$ satisfy both
   $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all $i, j \in \iota$ and
   $\mathbb{E}[X_i^2] \le \mathbb{E}[Y_i^2]$ for all $i \in \iota$, then for every deterministic
   drift $b : \iota \to \mathbb{R}$ and threshold $c \in \mathbb{R}$,
   $\mathbb{E}[\max(\sup_{i \in \iota} (b_i + X_i), c)] \le
   \mathbb{E}[\max(\sup_{i \in \iota} (b_i + Y_i), c)]$.
2. **Monotone convex comparison**:
   Decomposing monotone nondecreasing convex functions $g : \mathbb{R} \to \mathbb{R}$ via
   dyadic positive-part approximations yields
   $\mathbb{E}[g(\sup_{i \in \iota} (b_i + X_i))] \le
   \mathbb{E}[g(\sup_{i \in \iota} (b_i + Y_i))]$.

For continuous Gaussian processes on compact spaces, integrated tail comparisons, anchored
increment comparisons, and sharpness witnesses, see
`PaperLib.Probability.GaussianTail.VitaleProcessComparison`.

## Main declarations

- `ProbabilityTheory.integral_max_iSup_add_le_of_hasGaussianLaw`: finite-dimensional modified
  Gaussian comparison for truncated suprema.
- `ProbabilityTheory.integral_convex_iSup_add_le_of_hasGaussianLaw`: finite-dimensional modified
  Gaussian comparison for monotone nondecreasing convex functions.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-Dimensional Modified Gaussian Comparison -/

section VitaleFinite

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u := by
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i)) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  exact hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀

private lemma iSup_sub_const_of_bddAbove {T : Type*} [Nonempty T] {f : T → ℝ}
    (hf : BddAbove (Set.range f)) (r : ℝ) : (⨆ t : T, (f t - r)) = (⨆ t : T, f t) - r := by
  have hbr : BddAbove (Set.range fun t : T ↦ f t - r) :=
    let ⟨M, hM⟩ := hf; ⟨M - r, Set.forall_mem_range.mpr fun t ↦ sub_le_sub_right (hM ⟨t, rfl⟩) r⟩
  exact le_antisymm (ciSup_le fun t ↦ sub_le_sub_right (le_ciSup hf t) r)
    (sub_le_iff_le_add.mpr (ciSup_le fun t ↦ by linarith [le_ciSup hbr t]))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup'_insert hse]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse; subst hse
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuous_iSup_add {ι : Type*} [Finite ι] [Nonempty ι] (b : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, (b i + v i)) := by
  have := Fintype.ofFinite ι; simp_rw [ciSup_eq_sup'_univ]
  exact continuous_finset_sup' Finset.univ_nonempty
    fun _ _ ↦ continuous_const.add (continuous_apply _)

private lemma vitale_hessian_sum_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β p : ℝ} (hβ : 0 ≤ β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwsum : ∑ i : ι, w i = 1)
    {D : ι → ι → ℝ} (hDdiag : ∀ i, D i i ≤ 0) (hDinc : ∀ i j, D i i + D j j - 2 * D i j ≤ 0) :
    ∑ i : ι, ∑ j : ι,
        (β * p * w i * (if i = j then 1 else 0) - β * p ^ 2 * w i * w j) * D i j ≤ 0 := by
  have hlhs : (∑ i : ι, ∑ j : ι,
        (β * p * w i * (if i = j then 1 else 0) - β * p ^ 2 * w i * w j) * D i j) =
      β * p * (∑ i : ι, w i * D i i) - β * p ^ 2 * ∑ i : ι, ∑ j : ι, w i * w j * D i j := by
    have ht (i j : ι) :
        (β * p * w i * (if i = j then 1 else 0) - β * p ^ 2 * w i * w j) * D i j =
          (if i = j then β * p * w i * D i i else 0) - β * p ^ 2 * (w i * w j * D i j) := by
      split_ifs with hij <;> [subst hij; skip] <;> ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
  have hdiag :
      ∑ i : ι, ∑ j : ι, w i * w j * (D i i + D j j) = 2 * ∑ i : ι, w i * D i i := by
    have ht (i j : ι) :
        w i * w j * (D i i + D j j) = w i * D i i * w j + w i * (w j * D j j) := by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hwsum, mul_one,
      one_mul]; ring
  have hinc_exp : ∑ i : ι, ∑ j : ι, w i * w j * (D i i + D j j - 2 * D i j) =
      2 * (∑ i : ι, w i * D i i) - 2 * ∑ i : ι, ∑ j : ι, w i * w j * D i j := by
    simp_rw [show ∀ i j, w i * w j * (D i i + D j j - 2 * D i j) =
      w i * w j * (D i i + D j j) - 2 * (w i * w j * D i j) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hdiag]
  rw [show (∑ i : ι, ∑ j : ι,
        (β * p * w i * (if i = j then 1 else 0) - β * p ^ 2 * w i * w j) * D i j) =
      β * p * (1 - p) * (∑ i : ι, w i * D i i) +
        (β * p ^ 2 / 2) * ∑ i : ι, ∑ j : ι, w i * w j * (D i i + D j j - 2 * D i j) by
    rw [hlhs, hinc_exp]; ring]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ hp0) (sub_nonneg.mpr hp1))
      (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw0 i) (hDdiag i)))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦
      Finset.sum_nonpos fun j _ ↦ mul_nonneg (hw0 i) (hw0 j) |> fun h ↦
        mul_nonpos_of_nonneg_of_nonpos h (hDinc i j)))

private lemma integrable_max_iSup_add_of_hasGaussianLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Finite ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : ι → ℝ) (c : ℝ) {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ max (⨆ i : ι, (b i + X ω i)) c) P := by
  have := Fintype.ofFinite ι
  refine ((integrable_const |c|).add (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_const |b i|).add ((hX.eval i).memLp_two.integrable one_le_two).norm)).mono'
    (((continuous_iSup_add b).max continuous_const).aestronglyMeasurable.comp_aemeasurable
      hX.aemeasurable) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [ciSup_eq_sup'_univ]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + X ω i)
  rw [hi₀]
  have hsum := Finset.single_le_sum (f := fun i ↦ |b i| + |X ω i|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀)
  rcases le_total c (b i₀ + X ω i₀) with h | h
  · rw [max_eq_left h]
    exact ((abs_add_le _ _).trans hsum).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma integrable_iSup_add_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : ι → ℝ) {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ⨆ i : ι, (b i + X ω i)) P := by
  have := Fintype.ofFinite ι
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_const |b i|).add ((hX.eval i).memLp_two.integrable one_le_two).norm).mono'
    ((continuous_iSup_add b).aestronglyMeasurable.comp_aemeasurable hX.aemeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ciSup_eq_sup'_univ]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + X ω i)
  rw [hi₀]; exact (abs_add_le _ _).trans (Finset.single_le_sum (f := fun i ↦ |b i| + |X ω i|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀))

private lemma hasFDerivAt_logSumExp_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : β ≠ 0) (b x : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ ↦ β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + v i)))
      (∑ i : ι, (Finset.univ.softmax (fun k ↦ β * (b k + x k)) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have hf (i : ι) : HasFDerivAt (fun v : ι → ℝ ↦ β * (b i + v i))
      (β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x)
    simpa using (hp.const_add (b i)).const_mul β
  have hsum : HasFDerivAt (fun v : ι → ℝ ↦ ∑ i : ι, Real.exp (β * (b i + v i)))
      (∑ i : ι, Real.exp (β * (b i + x i)) •
        (β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).exp
  have hZ : ∑ i : ι, Real.exp (β * (b i + x i)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [show (fun v : ι → ℝ ↦ β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + v i))) =
      fun v ↦ β⁻¹ * Real.log (∑ i : ι, Real.exp (β * (b i + v i))) from
    funext fun v ↦ by simp [Finset.logSumExp_def]]
  refine ((hsum.log hZ).const_mul β⁻¹).congr_fderiv ?_; rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, Finset.softmax_apply]; congr 1; field_simp [hβ, hZ]

private lemma hasFDerivAt_softmax_add {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (β : ℝ) (b x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun v : ι → ℝ ↦ Finset.univ.softmax (fun k ↦ β * (b k + v k)) i)
      (∑ j : ι, (β * Finset.univ.softmax (fun k ↦ β * (b k + x k)) i *
        ((if i = j then 1 else 0) - Finset.univ.softmax (fun k ↦ β * (b k + x k)) j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
  have hf (k : ι) : HasFDerivAt (fun v : ι → ℝ ↦ β * (b k + v k))
      (β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).hasFDerivAt (x := x)
    simpa using (hp.const_add (b k)).const_mul β
  let e : ι → ℝ := fun k ↦ Real.exp (β * (b k + x k)); let Z : ℝ := ∑ k : ι, e k
  have hZ : Z ≠ 0 := (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hsum : HasFDerivAt (fun v : ι → ℝ ↦ ∑ k : ι, Real.exp (β * (b k + v k)))
      (∑ k : ι, e k • (β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hf k).exp
  rw [show (fun v : ι → ℝ ↦ Finset.univ.softmax (fun k ↦ β * (b k + v k)) i) =
      fun v ↦ Real.exp (β * (b i + v i)) * (∑ k : ι, Real.exp (β * (b k + v k)))⁻¹ from
    funext fun v ↦ by rw [Finset.softmax_apply, div_eq_mul_inv]]
  refine ((hf i).exp.mul ((hasFDerivAt_inv hZ).comp x hsum)).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, sum_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.softmax_apply]
  have h2 :
      (∑ j : ι, e j * (β * v j)) * -(Z ^ 2)⁻¹ = (β * -(Z ^ 2)⁻¹) * ∑ j : ι, e j * v j := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show (∑ j : ι, (β * (e i / Z) * ((if i = j then 1 else 0) - e j / Z)) * v j) =
      (β * (e i / Z)) * (v i - (∑ j : ι, e j * v j) / Z) by
    have h1 (j : ι) : (β * (e i / Z) * ((if i = j then 1 else 0) - e j / Z)) * v j =
        (β * (e i / Z)) * ((if i = j then 1 else 0) * v j - (e j * v j) / Z) := by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_div]; congr 2
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]; simp, h2]
  change e i * ((β * -(Z ^ 2)⁻¹) * ∑ j : ι, e j * v j) + Z⁻¹ * (e i * (β * v i)) =
    β * (e i / Z) * (v i - (∑ j : ι, e j * v j) / Z)
  field_simp [hZ]; ring

/-- **Vitale's (1996, 2000) modified Gaussian comparison inequality (finite index sets)**: if
centered Gaussian vectors `X` and `Y` on a nonempty finite index set `ι` satisfy both increment
variance dominance `∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂` and marginal
variance dominance `∫ ω, X ω i ^ 2 ∂P₁ ≤ ∫ ω, Y ω i ^ 2 ∂P₂`, then for every deterministic drift
`b : ι → ℝ` and threshold `c : ℝ`,
`∫ ω, max (⨆ i : ι, (b i + X ω i)) c ∂P₁ ≤ ∫ ω, max (⨆ i : ι, (b i + Y ω i)) c ∂P₂`. -/
theorem integral_max_iSup_add_le_of_hasGaussianLaw
    {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι] [Nonempty ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (b : ι → ℝ) (c : ℝ)
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂)
    (hvar : ∀ i, ∫ ω, X ω i ^ 2 ∂P₁ ≤ ∫ ω, Y ω i ^ 2 ∂P₂) :
    ∫ ω, max (⨆ i : ι, (b i + X ω i)) c ∂P₁ ≤ ∫ ω, max (⨆ i : ι, (b i + Y ω i)) c ∂P₂ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨AX, hAX_sa, hAX_sq, hmapX⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  obtain ⟨AY, hAY_sa, hAY_sq, hmapY⟩ := exists_cov_sqrt_pi_gaussianReal hY hEY
  let C_err : ℝ := Real.log (Fintype.card ι : ℝ) + Real.log 2
  have hC_nn : 0 ≤ C_err := add_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) (Real.log_nonneg (by norm_num))
  refine integral_le_of_sand_approx (C := C_err)
    (integrable_max_iSup_add_of_hasGaussianLaw b c hX)
    (integrable_max_iSup_add_of_hasGaussianLaw b c hY) hC_nn fun β hβ ↦ ?_
  let L (x : ι → ℝ) : ℝ := β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + x i))
  let w (x : ι → ℝ) (i : ι) : ℝ := Finset.univ.softmax (fun k ↦ β * (b k + x k)) i
  let ψ (z : ℝ) : ℝ := β⁻¹ * Real.log (1 + Real.exp (β * (z - c))) + c
  let σ (z : ℝ) : ℝ := Real.exp (β * (z - c)) / (1 + Real.exp (β * (z - c)))
  let F (x : ι → ℝ) : ℝ := ψ (L x)
  let gF (x : ι → ℝ) (i : ι) : ℝ := σ (L x) * w x i
  let hF (x : ι → ℝ) (i j : ι) : ℝ :=
    β * σ (L x) * w x i * (if i = j then 1 else 0) - β * σ (L x) ^ 2 * w x i * w x j
  have hψ_deriv (z : ℝ) : HasDerivAt ψ (σ z) z := by
    have hd : HasDerivAt (fun r : ℝ ↦ β * (r - c)) β z := by
      simpa using ((hasDerivAt_id z).sub_const c).const_mul β
    have hp : 0 < 1 + Real.exp (β * (z - c)) := by positivity
    refine ((((by simpa using hd.exp.const_add (1 : ℝ) :
      HasDerivAt (fun r ↦ 1 + Real.exp (β * (r - c))) _ z).log hp.ne').const_mul β⁻¹).add_const
      c).congr_deriv ?_
    dsimp only [σ]; field_simp [hβ.ne', hp.ne']
  have hσ_deriv (z : ℝ) : HasDerivAt σ (β * σ z * (1 - σ z)) z := by
    have hd : HasDerivAt (fun r : ℝ ↦ β * (r - c)) β z := by
      simpa using ((hasDerivAt_id z).sub_const c).const_mul β
    have hp : 0 < 1 + Real.exp (β * (z - c)) := by positivity
    have h1 : HasDerivAt (fun r ↦ Real.exp (β * (r - c))) (Real.exp (β * (z - c)) * β) z := by
      simpa using hd.exp
    refine (h1.div (h1.const_add (1 : ℝ)) hp.ne').congr_deriv ?_
    dsimp only [σ]; field_simp [hp.ne']
  have hσ_mem (z : ℝ) : σ z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,
      (div_le_one (by positivity : 0 < 1 + Real.exp (β * (z - c)))).mpr (by linarith)⟩
  have hL_fderiv (x : ι → ℝ) : HasFDerivAt L
      (∑ i : ι, w x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x :=
    hasFDerivAt_logSumExp_add hβ.ne' b x
  have hw_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ w z i)
      (∑ j : ι, (β * w x i * ((if i = j then 1 else 0) - w x j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x :=
    hasFDerivAt_softmax_add β b x i
  have hF_fderiv (x : ι → ℝ) : HasFDerivAt F
      (∑ i : ι, gF x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    refine ((hψ_deriv (L x)).comp_hasFDerivAt x (hL_fderiv x)).congr_fderiv ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [gF]; rw [smul_smul]
  have hgF_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ gF z i)
      (∑ j : ι, hF x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    refine (((hσ_deriv (L x)).comp_hasFDerivAt x (hL_fderiv x)).mul
      (hw_fderiv x i)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, sum_apply, Function.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hF, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_fderiv x).continuousAt
  have hgF_cont (i : ι) : Continuous (fun x ↦ gF x i) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgF_fderiv x i).continuousAt
  have hhF_cont (i j : ι) : Continuous (fun x ↦ hF x i j) := by
    have : Continuous L := continuous_iff_continuousAt.mpr fun x ↦ (hL_fderiv x).continuousAt
    have : Continuous σ := continuous_iff_continuousAt.mpr fun z ↦ (hσ_deriv z).continuousAt
    have : ∀ k, Continuous (fun x ↦ w x k) :=
      fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ (hw_fderiv x k).continuousAt
    dsimp only [hF]; fun_prop
  have hL_sand (x : ι → ℝ) : (⨆ i : ι, (b i + x i)) ≤ L x ∧
      L x ≤ (⨆ i : ι, (b i + x i)) + β⁻¹ * Real.log (Fintype.card ι : ℝ) := by
    have h1 := Finset.sup'_le_logSumExp Finset.univ_nonempty (fun i ↦ β * (b i + x i))
    have h2 :=
      Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun i ↦ β * (b i + x i))
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β * (b i + x i)) =
        β * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ b i + x i) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ b k + x k) (Finset.mem_univ i)) hβ.le) ?_
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + x i)
      rw [hi₀]; exact Finset.le_sup' (fun k ↦ β * (b k + x k)) (Finset.mem_univ i₀)
    rw [hsup] at h1 h2; rw [ciSup_eq_sup'_univ]
    refine ⟨?_, (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβ.le)).trans_eq
      (by rw [mul_add, inv_mul_cancel_left₀ hβ.ne', Finset.card_univ])⟩
    rw [← inv_mul_cancel_left₀ hβ.ne' (Finset.univ.sup' Finset.univ_nonempty fun i ↦ b i + x i)]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
  have hF_sand (x : ι → ℝ) : max (⨆ i : ι, (b i + x i)) c ≤ F x ∧
      F x ≤ max (⨆ i : ι, (b i + x i)) c + β⁻¹ * C_err := by
    have hψ_sand (z : ℝ) : max z c ≤ ψ z ∧ ψ z ≤ max z c + β⁻¹ * Real.log 2 := by
      refine ⟨?_, ?_⟩
      · rcases le_total z c with hzc | hzc
        · rw [max_eq_right hzc]
          exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hβ.le)
            (Real.log_nonneg (by linarith [Real.exp_pos (β * (z - c))])))
        · rw [max_eq_left hzc]
          have hlog := Real.log_le_log (Real.exp_pos _)
            (by linarith : Real.exp (β * (z - c)) ≤ 1 + Real.exp (β * (z - c)))
          rw [Real.log_exp] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
          rw [inv_mul_cancel_left₀ hβ.ne'] at hmul; dsimp only [ψ]; linarith
      · have h1 : (1 : ℝ) ≤ Real.exp (β * max (z - c) 0) :=
          Real.one_le_exp (mul_nonneg hβ.le (le_max_right _ _))
        have h2 : Real.exp (β * (z - c)) ≤ Real.exp (β * max (z - c) 0) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
        have hlog := Real.log_le_log (by positivity : 0 < 1 + Real.exp (β * (z - c)))
          (by linarith : 1 + Real.exp (β * (z - c)) ≤ 2 * Real.exp (β * max (z - c) 0))
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
        have hmul := (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)).trans_eq
          (by rw [mul_add, inv_mul_cancel_left₀ hβ.ne', add_comm])
        have hmc : max (z - c) 0 + c = max z c := by rcases le_total z c with h | h <;> simp [h]
        dsimp only [ψ]; linarith
    refine ⟨(max_le_max_right c (hL_sand x).1).trans (hψ_sand (L x)).1, ?_⟩
    have hm_le : max (L x) c ≤
        max (⨆ i : ι, (b i + x i)) c + β⁻¹ * Real.log (Fintype.card ι : ℝ) :=
      max_le (by linarith [(hL_sand x).2, le_max_left (⨆ i : ι, (b i + x i)) c])
        (by linarith [le_max_right (⨆ i : ι, (b i + x i)) c,
          show 0 ≤ β⁻¹ * Real.log (Fintype.card ι : ℝ) by positivity])
    dsimp only [C_err]; linarith [(hψ_sand (L x)).2]
  have hF_bnd (x : ι → ℝ) :
      |F x| ≤ ((∑ i : ι, |b i|) + |c| + β⁻¹ * C_err) + 1 * ∑ i : ι, |x i| := by
    have hsup_abs : |⨆ i : ι, (b i + x i)| ≤ ∑ i : ι, (|b i| + |x i|) := by
      rw [ciSup_eq_sup'_univ]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + x i)
      rw [hi₀]; exact (abs_add_le _ _).trans (Finset.single_le_sum
        (f := fun i ↦ |b i| + |x i|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀))
    have hmax_abs : |max (⨆ i : ι, (b i + x i)) c| ≤
        |c| + (∑ i : ι, |b i|) + ∑ i : ι, |x i| := by
      rcases le_total c (⨆ i : ι, (b i + x i)) with h | h
      · rw [max_eq_left h]
        linarith [abs_nonneg c, hsup_abs, Finset.sum_add_distrib (f := fun i ↦ |b i|)
          (g := fun i ↦ |x i|) (s := Finset.univ)]
      · rw [max_eq_right h]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (b i),
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i)]
    have hCe : 0 ≤ β⁻¹ * C_err := by positivity
    rw [abs_le]; exact ⟨by linarith [(hF_sand x).1, (abs_le.mp hmax_abs).1],
      by linarith [(hF_sand x).2, (abs_le.mp hmax_abs).2]⟩
  have hgF_bnd (x : ι → ℝ) (i : ι) : |gF x i| ≤ max 1 (2 * β) := by
    rw [abs_mul, abs_of_nonneg (hσ_mem _).1, abs_of_nonneg (Finset.univ.softmax_nonneg _ i)]
    exact ((mul_le_of_le_one_left (Finset.univ.softmax_nonneg _ i) (hσ_mem _).2).trans
      (Finset.univ.softmax_le_one _ (Finset.mem_univ i))).trans (le_max_left _ _)
  have hhF_bnd (x : ι → ℝ) (i j : ι) : |hF x i j| ≤ max 1 (2 * β) := by
    have hpw : σ (L x) * w x i ≤ 1 :=
      (mul_le_of_le_one_left (Finset.univ.softmax_nonneg _ i) (hσ_mem _).2).trans
        (Finset.univ.softmax_le_one _ (Finset.mem_univ i))
    have h1 : |β * σ (L x) * w x i * (if i = j then 1 else 0)| ≤ β := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hβ.le (hσ_mem _).1)
        (Finset.univ.softmax_nonneg _ i))]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, abs_one, mul_one]; rw [mul_assoc]
        exact mul_le_of_le_one_right hβ.le hpw
      · simp [hij, hβ.le]
    have h2 : |β * σ (L x) ^ 2 * w x i * w x j| ≤ β := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le (sq_nonneg _))
        (Finset.univ.softmax_nonneg _ i)) (Finset.univ.softmax_nonneg _ j))]
      have hp2 : σ (L x) ^ 2 ≤ 1 := by nlinarith [(hσ_mem (L x)).1, (hσ_mem (L x)).2]
      have hpwj : σ (L x) ^ 2 * w x i * w x j ≤ 1 :=
        (mul_le_of_le_one_left (Finset.univ.softmax_nonneg _ j)
          ((mul_le_of_le_one_left (Finset.univ.softmax_nonneg _ i) hp2).trans
            (Finset.univ.softmax_le_one _ (Finset.mem_univ i)))).trans
          (Finset.univ.softmax_le_one _ (Finset.mem_univ j))
      nlinarith
    exact ((abs_sub _ _).trans (by linarith)).trans (le_max_right _ _)
  have hDdiag (i : ι) :
      cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P₁] - cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i; P₂] ≤ 0 := by
    have h1 := covariance_self (hX.eval i).memLp_two.aemeasurable (μ := P₁)
    have h2 := covariance_self (hY.eval i).memLp_two.aemeasurable (μ := P₂)
    rw [variance_eq_sub (hX.eval i).memLp_two, hEX i] at h1
    rw [variance_eq_sub (hY.eval i).memLp_two, hEY i] at h2
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2
    dsimp only [Pi.pow_apply] at h1 h2; linarith [hvar i]
  have hguerra := integral_guerra_comp_le_of_hessian hAX_sa hAX_sq hAY_sa hAY_sq
    F gF hF hF_cont hgF_cont hhF_cont hF_fderiv hgF_fderiv zero_le_one hF_bnd hgF_bnd hhF_bnd
    fun x ↦ vitale_hessian_sum_nonpos hβ.le (hσ_mem (L x)).1 (hσ_mem (L x)).2
      (fun i ↦ Finset.univ.softmax_nonneg _ i)
      (Finset.univ.sum_softmax Finset.univ_nonempty _)
      hDdiag (cov_sub_matrix_neg_type hX hEX hY hEY hinc)
  rw [← integral_comp_cov_sqrt_pi hX hmapX hF_cont,
    ← integral_comp_cov_sqrt_pi hY hmapY hF_cont] at hguerra
  exact ⟨fun ω ↦ F (X ω), fun ω ↦ F (Y ω),
    integrable_comp_linear_bound hX hF_cont hF_bnd,
    integrable_comp_linear_bound hY hF_cont hF_bnd,
    fun ω ↦ (hF_sand (X ω)).1, fun ω ↦ (hF_sand (Y ω)).2, hguerra⟩

end VitaleFinite

/-! ### Monotone Convex Comparison via Positive-Part Decomposition -/

section ConvexComparison

private def dyadicGrid (N k : ℕ) : ℝ := -1 + (k : ℝ) * (2⁻¹ : ℝ) ^ N

private def dyadicSlope (g : ℝ → ℝ) (N k : ℕ) : ℝ :=
  if k = 0 then 0 else (g (dyadicGrid N k) - g (dyadicGrid N (k - 1))) / (2⁻¹ : ℝ) ^ N

private def piecewiseLinearClamp (g : ℝ → ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  g (-1) + ∑ k ∈ Finset.range ((N + 1) * 2 ^ N),
    (dyadicSlope g N (k + 1) - dyadicSlope g N k) * max (z - dyadicGrid N (k + 1)) 0

private lemma dyadicGrid_step (N k : ℕ) :
    dyadicGrid N (k + 1) - dyadicGrid N k = (2⁻¹ : ℝ) ^ N := by
  dsimp [dyadicGrid]; push_cast; ring

private lemma dyadicGrid_lt_succ (N k : ℕ) : dyadicGrid N k < dyadicGrid N (k + 1) :=
  sub_pos.mp (dyadicGrid_step N k ▸ (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ N))

private lemma dyadicSlope_nonneg {g : ℝ → ℝ} (hg_mono : Monotone g) (N k : ℕ) :
    0 ≤ dyadicSlope g N k := by
  dsimp [dyadicSlope]; split_ifs with hk
  · exact le_rfl
  · refine div_nonneg (sub_nonneg.mpr (hg_mono ?_)) (by positivity)
    have hlt := dyadicGrid_lt_succ N (k - 1); have hkk : k - 1 + 1 = k := by omega
    rw [hkk] at hlt; exact hlt.le

private lemma dyadicSlope_mono {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_conv : ConvexOn ℝ Set.univ g) (N k : ℕ) :
    dyadicSlope g N k ≤ dyadicSlope g N (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [dyadicSlope] using dyadicSlope_nonneg hg_mono N 1
  · have hkk : k - 1 + 1 = k := by omega
    have h1 : dyadicGrid N (k - 1) < dyadicGrid N k := by
      simpa [hkk] using dyadicGrid_lt_succ N (k - 1)
    have hsl := hg_conv.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) h1
      (dyadicGrid_lt_succ N k)
    have hd1 : dyadicGrid N k - dyadicGrid N (k - 1) = (2⁻¹ : ℝ) ^ N := by
      simpa [hkk] using dyadicGrid_step N (k - 1)
    rw [hd1, dyadicGrid_step N k] at hsl; simpa [dyadicSlope, hk] using hsl

private def dyadicVal (g : ℝ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => g (-1)
  | m + 1 => dyadicVal g N m + dyadicSlope g N m * (2⁻¹ : ℝ) ^ N

private lemma dyadicVal_le_grid {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_conv : ConvexOn ℝ Set.univ g) (N : ℕ) : ∀ m : ℕ, dyadicVal g N m ≤ g (dyadicGrid N m)
  | 0 => by simp [dyadicVal, dyadicGrid]
  | m + 1 => by
    have hmul : dyadicSlope g N (m + 1) * (2⁻¹ : ℝ) ^ N =
        g (dyadicGrid N (m + 1)) - g (dyadicGrid N m) := by
      simp only [dyadicSlope, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact div_mul_cancel₀ _ (by positivity)
    dsimp [dyadicVal]; linarith [dyadicVal_le_grid hg_mono hg_conv N m,
      mul_le_mul_of_nonneg_right (dyadicSlope_mono hg_mono hg_conv N m)
        (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ N)]

private lemma grid_pred_le_dyadicVal {g : ℝ → ℝ} (N : ℕ) :
    ∀ m : ℕ, 1 ≤ m → g (dyadicGrid N (m - 1)) ≤ dyadicVal g N m
  | 0, h => by omega
  | 1, _ => by simp [dyadicVal, dyadicGrid, dyadicSlope]
  | m + 2, _ => by
    have hmul : dyadicSlope g N (m + 1) * (2⁻¹ : ℝ) ^ N =
        g (dyadicGrid N (m + 1)) - g (dyadicGrid N m) := by
      simp only [dyadicSlope, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact div_mul_cancel₀ _ (by positivity)
    have ih := grid_pred_le_dyadicVal (g := g) N (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢; dsimp [dyadicVal] at ih ⊢; linarith

private lemma piecewiseLinearClamp_eq_segment {g : ℝ → ℝ} (N : ℕ) {m : ℕ}
    (hm : m ≤ (N + 1) * 2 ^ N) {z : ℝ} (hz : dyadicGrid N m ≤ z) :
    piecewiseLinearClamp g N z =
      dyadicVal g N m + dyadicSlope g N m * (z - dyadicGrid N m) +
        ∑ k ∈ Finset.Ico m ((N + 1) * 2 ^ N),
          (dyadicSlope g N (k + 1) - dyadicSlope g N k) * max (z - dyadicGrid N (k + 1)) 0 := by
  dsimp [piecewiseLinearClamp]; rw [← Finset.sum_range_add_sum_Ico _ hm]
  suffices hpref : g (-1) + ∑ k ∈ Finset.range m,
      (dyadicSlope g N (k + 1) - dyadicSlope g N k) * max (z - dyadicGrid N (k + 1)) 0 =
      dyadicVal g N m + dyadicSlope g N m * (z - dyadicGrid N m) by linarith
  induction m with
  | zero => simp [dyadicVal, dyadicGrid, dyadicSlope]
  | succ m ih =>
    have hzm : dyadicGrid N m ≤ z := (dyadicGrid_lt_succ N m).le.trans hz
    rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.le_of_succ_le hm) hzm,
      max_eq_left (sub_nonneg.mpr hz)]
    have hstep := dyadicGrid_step N m
    dsimp [dyadicVal]; linear_combination dyadicSlope g N m * hstep

private lemma piecewiseLinearClamp_eq_of_le {g : ℝ → ℝ} (N : ℕ) {z : ℝ}
    (hz : z ≤ dyadicGrid N 1) : piecewiseLinearClamp g N z = g (-1) := by
  dsimp [piecewiseLinearClamp]
  rw [Finset.sum_eq_zero fun k _ ↦ by
    have hle : dyadicGrid N 1 ≤ dyadicGrid N (k + 1) := by dsimp [dyadicGrid]; gcongr; omega
    rw [max_eq_right (sub_nonpos.mpr (hz.trans hle)), mul_zero], add_zero]

private lemma piecewiseLinearClamp_bounds {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_conv : ConvexOn ℝ Set.univ g) (N : ℕ) (z : ℝ) :
    g (-1) ≤ piecewiseLinearClamp g N z ∧ piecewiseLinearClamp g N z ≤ max (g z) (g (-1)) := by
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (dyadicSlope_mono hg_mono hg_conv N k)) (le_max_right _ 0)), ?_⟩
  by_cases hz : z ≤ dyadicGrid N 1
  · rw [piecewiseLinearClamp_eq_of_le N hz]; exact le_max_right _ _
  · push Not at hz
    let M := (N + 1) * 2 ^ N
    have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos N) (pow_pos (by decide) N)
    let S := (Finset.Icc 1 M).filter (fun m ↦ dyadicGrid N m ≤ z)
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt hM_pos⟩, hz.le⟩⟩
    let m := S.max' hS_ne; have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have htail_zero : ∑ k ∈ Finset.Ico m M,
        (dyadicSlope g N (k + 1) - dyadicSlope g N k) * max (z - dyadicGrid N (k + 1)) 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_gt : m < k + 1 := Nat.lt_succ_of_le (Finset.mem_Ico.mp hk).1
        have hz_lt : z < dyadicGrid N (k + 1) := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ico.mp hk).2⟩, hle⟩)) hk_gt
        rw [max_eq_right (sub_nonpos.mpr hz_lt.le), mul_zero]
    rw [piecewiseLinearClamp_eq_segment N (Finset.mem_Icc.mp hm_mem.1).2 hm_mem.2,
      htail_zero, add_zero]
    suffices hle_g : dyadicVal g N m + dyadicSlope g N m * (z - dyadicGrid N m) ≤ g z from
      hle_g.trans (le_max_left _ _)
    have hval := dyadicVal_le_grid hg_mono hg_conv N m
    rcases eq_or_lt_of_le hm_mem.2 with hzeq | hz_gt
    · rw [← hzeq, sub_self, mul_zero, add_zero]; exact hval
    · have hm_ge1 := (Finset.mem_Icc.mp hm_mem.1).1; have hmm : m - 1 + 1 = m := by omega
      have h1 : dyadicGrid N (m - 1) < dyadicGrid N m := by
        simpa [hmm] using dyadicGrid_lt_succ N (m - 1)
      have hsl := hg_conv.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) h1 hz_gt
      have hd1 : dyadicGrid N m - dyadicGrid N (m - 1) = (2⁻¹ : ℝ) ^ N := by
        simpa [hmm] using dyadicGrid_step N (m - 1)
      rw [hd1, le_div_iff₀ (sub_pos.mpr hz_gt)] at hsl
      have hslope_eq : dyadicSlope g N m =
          (g (dyadicGrid N m) - g (dyadicGrid N (m - 1))) / (2⁻¹ : ℝ) ^ N := by
        simp [dyadicSlope, show m ≠ 0 by omega]
      rw [hslope_eq]; linarith

private lemma tendsto_piecewiseLinearClamp {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_conv : ConvexOn ℝ Set.univ g) (z : ℝ) :
    Tendsto (fun N : ℕ ↦ piecewiseLinearClamp g N z) atTop (𝓝 (max (g z) (g (-1)))) := by
  by_cases hz : z ≤ -1
  · have hev : ∀ N : ℕ, piecewiseLinearClamp g N z = max (g z) (g (-1)) := fun N ↦ by
      rw [piecewiseLinearClamp_eq_of_le N (hz.trans (by
        dsimp [dyadicGrid]; linarith [show (0 : ℝ) ≤ (1 : ℕ) * (2⁻¹ : ℝ) ^ N by positivity])),
        max_eq_right (hg_mono hz)]
    simp_rw [hev]; exact tendsto_const_nhds
  · push Not at hz
    have hmax_gz : max (g z) (g (-1)) = g z := max_eq_left (hg_mono hz.le); rw [hmax_gz]
    have hg_cont : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt z; let N₁ := max N₀ (Nat.ceil (z + 1)⁻¹)
    let m (N : ℕ) : ℕ := Nat.floor ((z + 1) * (2 : ℝ) ^ N)
    have hz1 (N : ℕ) : 0 ≤ (z + 1) * (2 : ℝ) ^ N := mul_nonneg (by linarith) (by positivity)
    have hm_ge1 (N : ℕ) (hN : N₁ ≤ N) : 1 ≤ m N := by
      refine Nat.le_floor ?_; push_cast
      have hceil : (z + 1)⁻¹ ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
      have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      calc (1 : ℝ) = (z + 1) * (z + 1)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
        _ ≤ (z + 1) * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left (hceil.trans h2N) (by linarith)
    have hm_le (N : ℕ) (hN : N₁ ≤ N) : m N ≤ (N + 1) * 2 ^ N := by
      have h1 : ((m N : ℕ) : ℝ) ≤ (z + 1) * (2 : ℝ) ^ N := Nat.floor_le (hz1 N)
      have hzN : z + 1 ≤ (N + 1 : ℝ) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hN); linarith
      exact Nat.cast_le.mp (h1.trans
        (by push_cast; exact mul_le_mul_of_nonneg_right hzN (by positivity)))
    have hgrid_le (N : ℕ) : dyadicGrid N (m N) ≤ z := by
      dsimp [dyadicGrid, m]
      have hmul : (Nat.floor ((z + 1) * (2 : ℝ) ^ N) : ℝ) * (2⁻¹ : ℝ) ^ N ≤ z + 1 :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (hz1 N)) (by positivity)).trans_eq
          (by rw [mul_assoc, ← mul_pow]; norm_num)
      linarith
    have hsub_le (N : ℕ) : z - dyadicGrid N (m N) ≤ (2⁻¹ : ℝ) ^ N := by
      dsimp [dyadicGrid, m]
      have hmul : z + 1 ≤ ((Nat.floor ((z + 1) * (2 : ℝ) ^ N) : ℝ) + 1) * (2⁻¹ : ℝ) ^ N :=
        (by rw [mul_assoc, ← mul_pow]; norm_num :
          z + 1 = ((z + 1) * (2 : ℝ) ^ N) * (2⁻¹ : ℝ) ^ N).trans_le
          (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity))
      linarith
    have hpow : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpred_tendsto : Tendsto (fun N : ℕ ↦ dyadicGrid N (m N - 1)) atTop (𝓝 z) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (hpow.const_mul 2))
        (tendsto_const_nhds (x := z)) ?_
        (.of_forall fun N ↦ (by dsimp [dyadicGrid]; gcongr; omega :
          dyadicGrid N (m N - 1) ≤ dyadicGrid N (m N)).trans (hgrid_le N))
      filter_upwards [eventually_ge_atTop N₁] with N hN
      have hstep := dyadicGrid_step N (m N - 1); rw [Nat.sub_add_cancel (hm_ge1 N hN)] at hstep
      have hinv : (2⁻¹ : ℝ) ^ N = (2 ^ N)⁻¹ := by rw [inv_pow]
      linarith [hsub_le N]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hg_cont.tendsto z).comp hpred_tendsto) (tendsto_const_nhds (x := g z)) ?_
      (.of_forall fun N ↦ hmax_gz ▸ (piecewiseLinearClamp_bounds hg_mono hg_conv N z).2)
    filter_upwards [eventually_ge_atTop N₁] with N hN
    dsimp only [Function.comp_apply]
    rw [piecewiseLinearClamp_eq_segment N (hm_le N hN) (hgrid_le N)]
    have hval := grid_pred_le_dyadicVal (g := g) N (m N) (hm_ge1 N hN)
    have h1 : 0 ≤ dyadicSlope g N (m N) * (z - dyadicGrid N (m N)) :=
      mul_nonneg (dyadicSlope_nonneg hg_mono N (m N)) (sub_nonneg.mpr (hgrid_le N))
    have h2 : 0 ≤ ∑ k ∈ Finset.Ico (m N) ((N + 1) * 2 ^ N),
        (dyadicSlope g N (k + 1) - dyadicSlope g N k) * max (z - dyadicGrid N (k + 1)) 0 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (dyadicSlope_mono hg_mono hg_conv N k)) (le_max_right _ 0)
    linarith

private lemma integrable_posPart_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_int : Integrable Z P) (r : ℝ) :
    Integrable (fun ω ↦ max (Z ω - r) 0) P :=
  (hZ_int.norm.add (integrable_const |r|)).mono'
    ((hZ_int.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ))]
      exact max_le (by linarith [le_abs_self (Z ω), neg_abs_le r]) (by positivity))

private lemma convexOn_shift_add {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ g (z + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : a * x + b * y + c = a * (x + c) + b * (y + c) := by
    calc a * x + b * y + c = a * x + b * y + (a + b) * c := by rw [hab, one_mul]
      _ = _ := by ring
  change g (a * x + b * y + c) ≤ a * g (x + c) + b * g (y + c)
  rw [hlin]; exact hg_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma tendsto_integral_piecewiseLinearClamp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint : Integrable (fun ω ↦ g (Z ω)) P) (s : ℝ) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, piecewiseLinearClamp (fun z ↦ g (z + (s + 1))) N (Z ω - (s + 1)) ∂P)
      atTop (𝓝 (∫ ω, max (g (Z ω)) (g s) ∂P)) := by
  let g_s (z : ℝ) : ℝ := g (z + (s + 1))
  have hg_s_mono : Monotone g_s := fun a b hab ↦ hg_mono (by linarith)
  have hg_s_conv : ConvexOn ℝ Set.univ g_s := convexOn_shift_add hg_conv (s + 1)
  have hg_s_neg1 : g_s (-1) = g s := by change g (-1 + (s + 1)) = g s; congr 1; ring
  have hgs_eq (ω : Ω) : g_s (Z ω - (s + 1)) = g (Z ω) := by
    change g (Z ω - (s + 1) + (s + 1)) = g (Z ω); congr 1; ring
  have hcont_pl (N : ℕ) : Continuous (piecewiseLinearClamp g_s N) :=
    continuous_const.add (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |g (Z ω)| + |g s|)
    (fun N ↦ ((hcont_pl N).measurable.comp_aemeasurable
      (hZ.aemeasurable.sub aestronglyMeasurable_const.aemeasurable)).aestronglyMeasurable)
    (hint.norm.add (integrable_const |g s|)) (fun N ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ by
      have ht := tendsto_piecewiseLinearClamp hg_s_mono hg_s_conv (Z ω - (s + 1))
      rwa [hgs_eq ω, hg_s_neg1] at ht)
  obtain ⟨_, hhi⟩ := piecewiseLinearClamp_bounds hg_s_mono hg_s_conv N (Z ω - (s + 1))
  have hlo := (piecewiseLinearClamp_bounds hg_s_mono hg_s_conv N (Z ω - (s + 1))).1
  rw [hg_s_neg1] at hlo; rw [hgs_eq ω, hg_s_neg1] at hhi
  simp only [Real.norm_eq_abs, abs_le]
  refine ⟨by linarith [neg_abs_le (g s), abs_nonneg (g (Z ω))], ?_⟩
  rcases le_total (g (Z ω)) (g s) with h | h
  · rw [max_eq_right h] at hhi; linarith [le_abs_self (g s), abs_nonneg (g (Z ω))]
  · rw [max_eq_left h] at hhi; linarith [le_abs_self (g (Z ω)), abs_nonneg (g s)]

private lemma tendsto_integral_max_g_neg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hint : Integrable (fun ω ↦ g (Z ω)) P) :
    Tendsto (fun M : ℕ ↦ ∫ ω, max (g (Z ω)) (g (-((M : ℝ) + 1))) ∂P)
      atTop (𝓝 (∫ ω, g (Z ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |g (Z ω)| + |g 0|)
    (fun M ↦ hint.aestronglyMeasurable.sup aestronglyMeasurable_const)
    (hint.norm.add (integrable_const |g 0|)) (fun M ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ ?_)
  · have hM_le : g (-((M : ℝ) + 1)) ≤ g 0 :=
      hg_mono (by linarith [Nat.cast_nonneg (α := ℝ) M])
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (g (Z ω)), le_max_left (g (Z ω)) (g (-((M : ℝ) + 1))),
        abs_nonneg (g 0)],
      max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (hM_le.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))⟩
  · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-Z ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hle : -((M : ℝ) + 1) ≤ Z ω := by
      have : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
    rw [max_eq_left (hg_mono hle)]

private lemma integral_piecewiseLinearClamp_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P)
    (g : ℝ → ℝ) (N : ℕ) (s : ℝ) :
    ∫ ω, piecewiseLinearClamp g N (Z ω - (s + 1)) ∂P =
      g (-1) + ∑ k ∈ Finset.range ((N + 1) * 2 ^ N),
        ∫ ω, (dyadicSlope g N (k + 1) - dyadicSlope g N k) *
          max (Z ω - (s + 1) - dyadicGrid N (k + 1)) 0 ∂P := by
  let S := Finset.range ((N + 1) * 2 ^ N)
  let w (k : ℕ) : ℝ := dyadicSlope g N (k + 1) - dyadicSlope g N k
  have hint_w (k : ℕ) :
      Integrable (fun ω ↦ w k * max (Z ω - (s + 1) - dyadicGrid N (k + 1)) 0) P :=
    ((integrable_posPart_sub_const hZ (s + 1 + dyadicGrid N (k + 1))).const_mul (w k)).congr
      (.of_forall fun ω ↦ by ring_nf)
  dsimp only [piecewiseLinearClamp]
  change ∫ ω, g (-1) +
      ∑ k ∈ S, w k * max (Z ω - (s + 1) - dyadicGrid N (k + 1)) 0 ∂P = _
  rw [integral_add (integrable_const _)
      (integrable_finsetSum S
        (f := fun k ω ↦ w k * max (Z ω - (s + 1) - dyadicGrid N (k + 1)) 0)
        fun k _ ↦ hint_w k),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum S
      (f := fun k ω ↦ w k * max (Z ω - (s + 1) - dyadicGrid N (k + 1)) 0)
      fun k _ ↦ hint_w k]

private lemma integral_convex_le_of_integral_posPart_sub_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ} (hZ₁_int : Integrable Z₁ P₁) (hZ₂_int : Integrable Z₂ P₂)
    (hpos : ∀ r : ℝ, ∫ ω, max (Z₁ ω - r) 0 ∂P₁ ≤ ∫ ω, max (Z₂ ω - r) 0 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint₁ : Integrable (fun ω ↦ g (Z₁ ω)) P₁) (hint₂ : Integrable (fun ω ↦ g (Z₂ ω)) P₂) :
    ∫ ω, g (Z₁ ω) ∂P₁ ≤ ∫ ω, g (Z₂ ω) ∂P₂ := by
  have hclamp_le (M : ℕ) :
      ∫ ω, max (g (Z₁ ω)) (g (-((M : ℝ) + 1))) ∂P₁ ≤
        ∫ ω, max (g (Z₂ ω)) (g (-((M : ℝ) + 1))) ∂P₂ := by
    let s : ℝ := -((M : ℝ) + 1); let g_s (z : ℝ) : ℝ := g (z + (s + 1))
    have hg_s_mono : Monotone g_s := fun a b hab ↦ hg_mono (by linarith)
    have hg_s_conv : ConvexOn ℝ Set.univ g_s := convexOn_shift_add hg_conv (s + 1)
    have hstepN (N : ℕ) :
        ∫ ω, piecewiseLinearClamp g_s N (Z₁ ω - (s + 1)) ∂P₁ ≤
          ∫ ω, piecewiseLinearClamp g_s N (Z₂ ω - (s + 1)) ∂P₂ := by
      let w (k : ℕ) : ℝ := dyadicSlope g_s N (k + 1) - dyadicSlope g_s N k
      have hw0 (k : ℕ) : 0 ≤ w k := sub_nonneg.mpr (dyadicSlope_mono hg_s_mono hg_s_conv N k)
      rw [integral_piecewiseLinearClamp_eq hZ₁_int g_s N s,
        integral_piecewiseLinearClamp_eq hZ₂_int g_s N s]
      refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
      rw [integral_const_mul, integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
      have hrewrite₁ : (fun ω ↦ max (Z₁ ω - (s + 1) - dyadicGrid N (k + 1)) 0) =
          fun ω ↦ max (Z₁ ω - (s + 1 + dyadicGrid N (k + 1))) 0 := by ext ω; ring_nf
      have hrewrite₂ : (fun ω ↦ max (Z₂ ω - (s + 1) - dyadicGrid N (k + 1)) 0) =
          fun ω ↦ max (Z₂ ω - (s + 1 + dyadicGrid N (k + 1))) 0 := by ext ω; ring_nf
      rw [hrewrite₁, hrewrite₂]; exact hpos _
    exact le_of_tendsto_of_tendsto
      (tendsto_integral_piecewiseLinearClamp hZ₁_int hg_mono hg_conv hint₁ s)
      (tendsto_integral_piecewiseLinearClamp hZ₂_int hg_mono hg_conv hint₂ s) (.of_forall hstepN)
  exact le_of_tendsto_of_tendsto (tendsto_integral_max_g_neg_succ hg_mono hint₁)
    (tendsto_integral_max_g_neg_succ hg_mono hint₂) (.of_forall hclamp_le)

/-- **Vitale's (2000) monotone convex Gaussian comparison inequality (finite index sets)**: if
centered Gaussian vectors `X` and `Y` on a nonempty finite index set `ι` satisfy both increment
variance dominance `∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂` and marginal
variance dominance `∫ ω, X ω i ^ 2 ∂P₁ ≤ ∫ ω, Y ω i ^ 2 ∂P₂`, then for every deterministic drift
`b : ι → ℝ` and every monotone nondecreasing convex function `g : ℝ → ℝ` with `g (⨆ i, b i + X i)`
and `g (⨆ i, b i + Y i)` integrable,
`∫ ω, g (⨆ i : ι, (b i + X ω i)) ∂P₁ ≤ ∫ ω, g (⨆ i : ι, (b i + Y ω i)) ∂P₂`. -/
theorem integral_convex_iSup_add_le_of_hasGaussianLaw
    {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι] [Nonempty ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (b : ι → ℝ)
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂)
    (hvar : ∀ i, ∫ ω, X ω i ^ 2 ∂P₁ ≤ ∫ ω, Y ω i ^ 2 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint₁ : Integrable (fun ω ↦ g (⨆ i : ι, (b i + X ω i))) P₁)
    (hint₂ : Integrable (fun ω ↦ g (⨆ i : ι, (b i + Y ω i))) P₂) :
    ∫ ω, g (⨆ i : ι, (b i + X ω i)) ∂P₁ ≤ ∫ ω, g (⨆ i : ι, (b i + Y ω i)) ∂P₂ := by
  refine integral_convex_le_of_integral_posPart_sub_le
    (integrable_iSup_add_of_hasGaussianLaw b hX)
    (integrable_iSup_add_of_hasGaussianLaw b hY) (fun r ↦ ?_) hg_mono hg_conv hint₁ hint₂
  have heq₁ : (fun ω ↦ max ((⨆ i : ι, (b i + X ω i)) - r) 0) =
      fun ω ↦ max (⨆ i : ι, ((b i - r) + X ω i)) 0 := by
    ext ω; congr 1; simp_rw [sub_add_eq_add_sub]
    exact (iSup_sub_const_of_bddAbove (Finite.bddAbove_range _) r).symm
  have heq₂ : (fun ω ↦ max ((⨆ i : ι, (b i + Y ω i)) - r) 0) =
      fun ω ↦ max (⨆ i : ι, ((b i - r) + Y ω i)) 0 := by
    ext ω; congr 1; simp_rw [sub_add_eq_add_sub]
    exact (iSup_sub_const_of_bddAbove (Finite.bddAbove_range _) r).symm
  rw [heq₁, heq₂]
  exact integral_max_iSup_add_le_of_hasGaussianLaw
    (fun i ↦ b i - r) 0 hX hEX hY hEY hinc hvar

end ConvexComparison

end ProbabilityTheory
