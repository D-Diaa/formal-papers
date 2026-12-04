module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Compact-Interval Linear Vector ODE Existence, Uniqueness, and Quadratic Integrability

Reusable continuous-time linear vector ODE theory on canonical `Matrix n n ℝ` and `n → ℝ` carriers
over compact intervals `[t₀, t₁]`, together with weighted quadratic domination lemmas for
deterministic and stochastic disturbance pairings (proved under standard Lean axioms):

- Forward initial-value existence and uniqueness
  (`PaperLib.Matrix.exists_hasDerivAt_linearODE_init`,
  `PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_init`) for `x'(τ) = M(τ) x(τ) + f(τ)` on
  `[t₀, t₁]` with `x(t₀) = x₀`, proved via `Set.IccExtend` clamping and
  `TauCeti.dysonSeriesLeft` variation of constants.
- Backward terminal-value existence and uniqueness
  (`PaperLib.Matrix.exists_hasDerivAt_linearODE_terminal`,
  `PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_terminal`) for `z'(τ) = M(τ) z(τ) + f(τ)` on
  `[t₀, t₁]` with `z(t₁) = z₁`, deduced by time reversal `s ↦ t₁ - s`.
- Weighted quadratic AM–GM domination and Fubini swap helpers deriving interval integrability and
  joint product integrability of linear pairings `w(τ) ⬝ᵥ v(τ)` directly from finite quadratic
  energy bounds without mentioning internal adjoint trajectories in outer theorem signatures.

## Main declarations

- `PaperLib.Matrix.exists_hasDerivAt_linearODE_init`,
  `PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_init`: compact-interval existence and uniqueness
  for forward inhomogeneous linear vector ODEs.
- `PaperLib.Matrix.exists_hasDerivAt_linearODE_terminal`,
  `PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_terminal`: compact-interval existence and
  uniqueness for backward terminal-value linear vector ODEs.
- `PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_mem_Icc`: two-sided uniqueness on `[t₀, t₁]` from
  agreement at any interior or boundary point `c ∈ Icc t₀ t₁`.
- `PaperLib.Matrix.abs_dotProduct_le_half_add_quadForm`: weighted AM–GM bound
  `|w ⬝ᵥ v| ≤ (v ⬝ᵥ (M *ᵥ v) + w ⬝ᵥ (MInv *ᵥ w)) / 2` for positive semidefinite `M` with right
  inverse `MInv`.
- `PaperLib.Matrix.intervalIntegrable_dotProduct_of_quadForm`: deterministic interval
  integrability of `τ ↦ w τ ⬝ᵥ v τ` from `AEStronglyMeasurable v` and quadratic energy
  integrability.
- `PaperLib.Matrix.integrable_prod_dotProduct_of_quadForm`: joint product-measure integrability on
  `(volume.restrict (uIoc t₀ t₁)).prod μ` for stochastic processes `η : Ω → ℝ → k → ℝ` with finite
  expected weighted energy.
- `PaperLib.Matrix.continuous_matrix_entry`: entrywise matrix continuity helper.
- `PaperLib.Matrix.rotGenFin2`, `PaperLib.Matrix.rotGenFin2_def`,
  `PaperLib.Matrix.rotGenFin2_apply`: skew-symmetric `2 × 2` rotation generator and entrywise
  evaluation API.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, doi:10.1007/978-3-0348-8081-7.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
-/

public section

open MeasureTheory Set _root_.Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Matrix-to-CLM bridge and compact-interval linear ODE existence & uniqueness -/

section LinearODE

/-- Helper lemma: entrywise projection from `Matrix m n ℝ` is continuous. -/
theorem continuous_matrix_entry {m n : Type*} (i : m) (j : n) :
    Continuous fun M : Matrix m n ℝ ↦ M i j :=
  (continuous_apply j).comp (continuous_apply (ι := m) (A := fun _ ↦ n → ℝ) i)

private noncomputable def basisCLM {n : Type*} (i j : n) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  let := Classical.decEq n
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).smulRight (Pi.single i (1 : ℝ))

private noncomputable def mulVecCLM {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  ∑ i : n, ∑ j : n, M i j • basisCLM i j

@[simp]
private lemma mulVecCLM_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) :
    mulVecCLM M v = M *ᵥ v := by
  classical
  ext k
  simp [mulVecCLM, basisCLM, mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ]

private lemma continuous_mulVecCLM {n : Type*} [Fintype n] :
    Continuous (mulVecCLM (n := n)) :=
  continuous_finsetSum (Finset.univ (α := n)) fun i _ ↦
    continuous_finsetSum (Finset.univ (α := n)) fun j _ ↦
      (continuous_matrix_entry i j).smul continuous_const

private lemma exists_bound_matrix_of_continuousOn {n : Type*} [Finite n]
    {M : ℝ → Matrix n n ℝ} {t₀ t₁ : ℝ} (hM : ContinuousOn M (Icc t₀ t₁)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc t₀ t₁, ∀ i j : n, |M τ i j| ≤ C := by
  cases nonempty_fintype n
  have hsum : ContinuousOn (fun τ ↦ ∑ i : n, ∑ j : n, |M τ i j|) (Icc t₀ t₁) :=
    continuousOn_finsetSum (Finset.univ (α := n)) fun i _ ↦
      continuousOn_finsetSum (Finset.univ (α := n)) fun j _ ↦
        ((continuous_matrix_entry i j).comp_continuousOn hM).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum
  refine ⟨max C 0, le_max_right C 0, fun τ hτ i j ↦ ?_⟩
  have hij : |M τ i j| ≤ ∑ a : n, ∑ b : n, |M τ a b| := by
    calc |M τ i j| ≤ ∑ b : n, |M τ i b| :=
          Finset.single_le_sum (f := fun b ↦ |M τ i b|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ a : n, ∑ b : n, |M τ a b| :=
          Finset.single_le_sum (f := fun a ↦ ∑ b : n, |M τ a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hsum_nn : 0 ≤ ∑ a : n, ∑ b : n, |M τ a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm : ∑ a : n, ∑ b : n, |M τ a b| ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hsum_nn] using hC τ hτ
  exact hij.trans (hnorm.trans (le_max_left C 0))

private lemma norm_mulVec_le_card_mul_entryBound {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ i j : n, |M i j| ≤ C) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n * C) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_nn) (norm_nonneg v))]
  intro i
  calc ‖(M *ᵥ v) i‖ = ‖∑ j : n, M i j * v j‖ := rfl
    _ ≤ ∑ j : n, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, C * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hC i j) (norm_le_pi_norm v j) (norm_nonneg _) hC_nn
    _ = (Fintype.card n * C) * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma exists_hasDerivAt_linearODE_global {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ} (hM : Continuous M) (hf : Continuous f)
    (t₀ : ℝ) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, Continuous x ∧ x t₀ = x₀ ∧
      ∀ τ : ℝ, HasDerivAt x (M τ *ᵥ x τ + f τ) τ := by
  let L : ℝ → (n → ℝ) →L[ℝ] (n → ℝ) := fun s ↦ mulVecCLM (M (s + t₀))
  let g : ℝ → n → ℝ := fun s ↦ f (s + t₀)
  have hshift : Continuous (fun s : ℝ ↦ s + t₀) := continuous_id.add continuous_const
  have hL : Continuous L := continuous_mulVecCLM.comp (hM.comp hshift)
  have hg : Continuous g := hf.comp hshift
  let w : ℝ → n → ℝ := fun s ↦
    TauCeti.dysonSeriesLeft L s (x₀ + ∫ r in (0 : ℝ)..s, TauCeti.dysonSeries (-L) r (g r))
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (L s (w s) + g s) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hL hg x₀
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
  refine ⟨fun τ ↦ w (τ - t₀), hw_cont.comp (continuous_id.sub continuous_const), ?_, fun τ ↦ ?_⟩
  · simp [w]
  · have hsub : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const t₀
    have hcomp := (hw_deriv (τ - t₀)).scomp τ hsub
    have heq : (1 : ℝ) • (L (τ - t₀) (w (τ - t₀)) + g (τ - t₀)) = M τ *ᵥ w (τ - t₀) + f τ := by
      simp [L, g, sub_add_cancel]
    exact heq ▸ hcomp

/-- **Forward initial-value existence for continuous linear vector ODEs on `[t₀, t₁]`.**
For `t₀ ≤ t₁`, continuous `M : ℝ → Matrix n n ℝ` and `f : ℝ → n → ℝ` on `Icc t₀ t₁`, and any
initial vector `x₀ : n → ℝ`, there exists a globally continuous trajectory `x : ℝ → n → ℝ`
satisfying `x t₀ = x₀` and `HasDerivAt x (M τ *ᵥ x τ + f τ) τ` for all `τ ∈ uIcc t₀ t₁`. -/
theorem exists_hasDerivAt_linearODE_init {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ContinuousOn M (Icc t₀ t₁)) (hf : ContinuousOn f (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, Continuous x ∧ x t₀ = x₀ ∧
      ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (M τ *ᵥ x τ + f τ) τ := by
  let M_ext : ℝ → Matrix n n ℝ := IccExtend ht (fun τ : Icc t₀ t₁ ↦ M τ)
  let f_ext : ℝ → n → ℝ := IccExtend ht (fun τ : Icc t₀ t₁ ↦ f τ)
  have hM_ext : Continuous M_ext := (continuousOn_iff_continuous_domRestrict.mp hM).Icc_extend'
  have hf_ext : Continuous f_ext := (continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'
  obtain ⟨x, hx_cont, hx_init, hx_deriv⟩ :=
    exists_hasDerivAt_linearODE_global hM_ext hf_ext t₀ x₀
  refine ⟨x, hx_cont, hx_init, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ hτ
  simpa only [M_ext, f_ext, IccExtend_of_mem ht _ hτ'] using hx_deriv τ

/-- **Backward terminal-value existence for continuous linear vector ODEs on `[t₀, t₁]`.**
For `t₀ ≤ t₁`, continuous `M : ℝ → Matrix n n ℝ` and `f : ℝ → n → ℝ` on `Icc t₀ t₁`, and any
terminal vector `z₁ : n → ℝ`, there exists a globally continuous trajectory `z : ℝ → n → ℝ`
satisfying `z t₁ = z₁` and `HasDerivAt z (M τ *ᵥ z τ + f τ) τ` for all `τ ∈ uIcc t₀ t₁`. -/
theorem exists_hasDerivAt_linearODE_terminal {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ContinuousOn M (Icc t₀ t₁)) (hf : ContinuousOn f (Icc t₀ t₁)) (z₁ : n → ℝ) :
    ∃ z : ℝ → n → ℝ, Continuous z ∧ z t₁ = z₁ ∧
      ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z (M τ *ᵥ z τ + f τ) τ := by
  have hmap : MapsTo (fun s : ℝ ↦ t₁ - s) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_cont : ContinuousOn (fun s : ℝ ↦ t₁ - s) (Icc 0 (t₁ - t₀)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hM_rev : ContinuousOn (fun s ↦ -M (t₁ - s)) (Icc 0 (t₁ - t₀)) :=
    (hM.comp hrev_cont hmap).neg
  have hf_rev : ContinuousOn (fun s ↦ -f (t₁ - s)) (Icc 0 (t₁ - t₀)) :=
    (hf.comp hrev_cont hmap).neg
  obtain ⟨w, hw_cont, hw_init, hw_deriv⟩ :=
    exists_hasDerivAt_linearODE_init (sub_nonneg.mpr ht) hM_rev hf_rev z₁
  refine ⟨fun τ ↦ w (t₁ - τ), hw_cont.comp (continuous_const.sub continuous_id), ?_, fun τ hτ ↦ ?_⟩
  · simp [hw_init]
  · have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ hτ
    have hs : t₁ - τ ∈ uIcc 0 (t₁ - t₀) := by
      rw [uIcc_of_le (sub_nonneg.mpr ht)]
      exact ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
    have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t₁
    have hcomp := (hw_deriv (t₁ - τ) hs).scomp τ hsub
    have heq : (-1 : ℝ) • (-M (t₁ - (t₁ - τ)) *ᵥ w (t₁ - τ) + -f (t₁ - (t₁ - τ))) =
        M τ *ᵥ w (t₁ - τ) + f τ := by
      ext i
      simp [sub_sub_cancel, neg_mulVec]
      ring
    exact heq ▸ hcomp

/-- **Two-sided uniqueness on `[t₀, t₁]` for linear vector ODEs.** If `x₁` and `x₂` both solve
`x'(τ) = M(τ) x(τ) + f(τ)` on `uIcc t₀ t₁` with continuous `M` on `Icc t₀ t₁` and agree at any
point `c ∈ Icc t₀ t₁`, then `EqOn x₁ x₂ (Icc t₀ t₁)`. -/
theorem eqOn_of_hasDerivAt_linearODE_mem_Icc {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f x₁ x₂ : ℝ → n → ℝ} {t₀ t₁ c : ℝ}
    (hM : ContinuousOn M (Icc t₀ t₁)) (hc : c ∈ Icc t₀ t₁) (hxc : x₁ c = x₂ c)
    (hx₁ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x₁ (M τ *ᵥ x₁ τ + f τ) τ)
    (hx₂ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x₂ (M τ *ᵥ x₂ τ + f τ) τ) :
    EqOn x₁ x₂ (Icc t₀ t₁) := by
  have ht : t₀ ≤ t₁ := hc.1.trans hc.2
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_matrix_of_continuousOn hM
  set K : ℝ := Fintype.card n * C
  have hdiff : ∀ τ ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun t ↦ x₁ t - x₂ t) (M τ *ᵥ (x₁ τ - x₂ τ)) (Icc t₀ t₁) τ := by
    intro τ hτ
    have hτu : τ ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hτ
    refine ((hx₁ τ hτu).sub (hx₂ τ hτu)).congr_deriv ?_ |>.hasDerivWithinAt
    rw [mulVec_sub]; abel
  have hbound : ∀ τ ∈ Icc t₀ t₁, ‖M τ *ᵥ (x₁ τ - x₂ τ)‖ ≤ K * ‖x₁ τ - x₂ τ‖ :=
    fun τ hτ ↦ norm_mulVec_le_card_mul_entryBound hC_nn (hC τ hτ) (x₁ τ - x₂ τ)
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff hbound hc
    (sub_eq_zero.mpr hxc)
  exact fun τ hτ ↦ sub_eq_zero.mp (hzero τ hτ)

/-- **Forward initial-value uniqueness on `[t₀, t₁]` for linear vector ODEs.** -/
theorem eqOn_of_hasDerivAt_linearODE_init {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f x₁ x₂ : ℝ → n → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ContinuousOn M (Icc t₀ t₁)) (hx₀ : x₁ t₀ = x₂ t₀)
    (hx₁ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x₁ (M τ *ᵥ x₁ τ + f τ) τ)
    (hx₂ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x₂ (M τ *ᵥ x₂ τ + f τ) τ) :
    EqOn x₁ x₂ (Icc t₀ t₁) :=
  eqOn_of_hasDerivAt_linearODE_mem_Icc hM ⟨le_rfl, ht⟩ hx₀ hx₁ hx₂

/-- **Backward terminal-value uniqueness on `[t₀, t₁]` for linear vector ODEs.** -/
theorem eqOn_of_hasDerivAt_linearODE_terminal {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {f z₁ z₂ : ℝ → n → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ContinuousOn M (Icc t₀ t₁)) (hz₁ : z₁ t₁ = z₂ t₁)
    (hd₁ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z₁ (M τ *ᵥ z₁ τ + f τ) τ)
    (hd₂ : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z₂ (M τ *ᵥ z₂ τ + f τ) τ) :
    EqOn z₁ z₂ (Icc t₀ t₁) :=
  eqOn_of_hasDerivAt_linearODE_mem_Icc hM ⟨ht, le_rfl⟩ hz₁ hd₁ hd₂

end LinearODE

/-! ### 2. Weighted quadratic AM–GM domination and stochastic Fubini helpers -/

section QuadraticIntegrability

/-- **Weighted quadratic AM–GM bound.** If `M` is positive semidefinite and `M * MInv = 1`, then
`|w ⬝ᵥ v| ≤ (v ⬝ᵥ (M *ᵥ v) + w ⬝ᵥ (MInv *ᵥ w)) / 2`. -/
theorem abs_dotProduct_le_half_add_quadForm {k : Type*} [Fintype k] [DecidableEq k]
    {M MInv : Matrix k k ℝ} (hM : M.PosSemidef) (hMInv : M * MInv = 1) (v w : k → ℝ) :
    |w ⬝ᵥ v| ≤ (v ⬝ᵥ (M *ᵥ v) + w ⬝ᵥ (MInv *ᵥ w)) / 2 := by
  have hQsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hMv : M *ᵥ (MInv *ᵥ w) = w := by rw [mulVec_mulVec, hMInv, one_mulVec]
  have hsymm : (MInv *ᵥ w) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ w := by
    calc (MInv *ᵥ w) ⬝ᵥ (M *ᵥ v) = (MInv *ᵥ w) ᵥ* M ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = (Mᵀ *ᵥ (MInv *ᵥ w)) ⬝ᵥ v := by rw [← mulVec_transpose]
      _ = w ⬝ᵥ v := by rw [hQsymm.eq, hMv]
      _ = v ⬝ᵥ w := dotProduct_comm w v
  have hexp (s : ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) + 2 * s * (w ⬝ᵥ v) + s ^ 2 * (w ⬝ᵥ (MInv *ᵥ w)) := by
    have hnn : 0 ≤ (v + s • (MInv *ᵥ w)) ⬝ᵥ (M *ᵥ (v + s • (MInv *ᵥ w))) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v + s • (MInv *ᵥ w))
    convert hnn using 1
    rw [mulVec_add, mulVec_smul, hMv, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsymm,
      dotProduct_comm v w, dotProduct_comm (MInv *ᵥ w) w]
    simp only [smul_eq_mul]; ring
  rw [abs_le]
  exact ⟨by linarith [hexp 1], by linarith [hexp (-1)]⟩

/-- **Deterministic interval integrability from quadratic energy integrability.** If `w` is
continuous on `[t₀, t₁]`, `MInv` is continuous on `[t₀, t₁]` with `M τ * MInv τ = 1` and
`(M τ).PosSemidef`, `v` is a.e. strongly measurable on `uIoc t₀ t₁`, and `τ ↦ v τ ⬝ᵥ (M τ *ᵥ v τ)`
is interval integrable, then `τ ↦ w τ ⬝ᵥ v τ` is interval integrable on `[t₀, t₁]`. -/
theorem intervalIntegrable_dotProduct_of_quadForm {k : Type*} [Fintype k] [DecidableEq k]
    {M MInv : ℝ → Matrix k k ℝ} {v w : ℝ → k → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ τ ∈ Icc t₀ t₁, (M τ).PosSemidef) (hMInv : ∀ τ ∈ Icc t₀ t₁, M τ * MInv τ = 1)
    (hMInv_cont : ContinuousOn MInv (Icc t₀ t₁)) (hw_cont : ContinuousOn w (Icc t₀ t₁))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (uIoc t₀ t₁)))
    (hint_vMv : IntervalIntegrable (fun τ ↦ v τ ⬝ᵥ (M τ *ᵥ v τ)) volume t₀ t₁) :
    IntervalIntegrable (fun τ ↦ w τ ⬝ᵥ v τ) volume t₀ t₁ := by
  have hMInvw_cont : ContinuousOn (fun τ ↦ MInv τ *ᵥ w τ) (Icc t₀ t₁) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_matrix_entry i j).comp_continuousOn hMInv_cont).mul
        ((continuous_apply j).comp_continuousOn hw_cont)
  have hwMw_cont : ContinuousOn (fun τ ↦ w τ ⬝ᵥ (MInv τ *ᵥ w τ)) (Icc t₀ t₁) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_continuousOn hw_cont).mul
        ((continuous_apply i).comp_continuousOn hMInvw_cont)
  have hint_wMw : IntervalIntegrable (fun τ ↦ w τ ⬝ᵥ (MInv τ *ᵥ w τ)) volume t₀ t₁ :=
    (uIcc_of_le ht ▸ hwMw_cont).intervalIntegrable
  have hint_dom : IntervalIntegrable
      (fun τ ↦ (v τ ⬝ᵥ (M τ *ᵥ v τ) + w τ ⬝ᵥ (MInv τ *ᵥ w τ)) / 2) volume t₀ t₁ :=
    (hint_vMv.add hint_wMw).div_const 2
  rw [intervalIntegrable_iff] at hint_dom ⊢
  have hw_meas : AEStronglyMeasurable w (volume.restrict (uIoc t₀ t₁)) :=
    (hw_cont.mono (uIoc_of_le ht ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
      (uIoc_of_le ht ▸ measurableSet_Ioc)
  have hdot_meas : AEStronglyMeasurable (fun τ ↦ w τ ⬝ᵥ v τ) (volume.restrict (uIoc t₀ t₁)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hw_meas).mul
        ((continuous_apply i).comp_aestronglyMeasurable hv_meas)
  refine hint_dom.mono' hdot_meas ?_
  filter_upwards [ae_restrict_mem (uIoc_of_le ht ▸ measurableSet_Ioc)] with τ hτ
  have hτ' : τ ∈ Icc t₀ t₁ := Ioc_subset_Icc_self (uIoc_of_le ht ▸ hτ)
  simpa only [Real.norm_eq_abs] using
    abs_dotProduct_le_half_add_quadForm (hM τ hτ') (hMInv τ hτ') (v τ) (w τ)

/-- **Joint product integrability for stochastic processes under quadratic energy bounds.**
On a probability space `(Ω, μ)`, if `η` is jointly measurable on `(uIoc t₀ t₁) × Ω` with
samplewise interval-integrable and `μ`-integrable quadratic energy `∫_{t₀}^{t₁} ηᵀ R⁻¹ η`, and
`u`, `RInv`, and `RCov` are continuous on `[t₀, t₁]`, then `(τ, ω) ↦ u τ ⬝ᵥ η ω τ` is jointly
integrable on `(volume.restrict (uIoc t₀ t₁)).prod μ`. -/
theorem integrable_prod_dotProduct_of_quadForm {Ω k : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype k] [DecidableEq k]
    {RInv RCov : ℝ → Matrix k k ℝ} {u : ℝ → k → ℝ} {η : Ω → ℝ → k → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
    (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1)
    (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁)) (hRCov_cont : ContinuousOn RCov (Icc t₀ t₁))
    (hu_cont : ContinuousOn u (Icc t₀ t₁))
    (hη_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ η p.2 p.1)
      ((volume.restrict (uIoc t₀ t₁)).prod μ))
    (hint_ηRη : ∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁)
    (hE_int : Integrable (fun ω ↦ ∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) :
    Integrable (Function.uncurry fun τ ω ↦ u τ ⬝ᵥ η ω τ)
      ((volume.restrict (uIoc t₀ t₁)).prod μ) := by
  set ν := volume.restrict (uIoc t₀ t₁)
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  have hmeas_Ioc : MeasurableSet (uIoc t₀ t₁) := uIoc_of_le ht ▸ measurableSet_Ioc
  have : IsFiniteMeasure ν := by
    change IsFiniteMeasure (volume.restrict (uIoc t₀ t₁))
    rw [uIoc_of_le ht]
    infer_instance
  have hu_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ u p.1) (ν.prod μ) :=
    ((hu_cont.mono hIoc_sub).aestronglyMeasurable hmeas_Ioc).comp_fst
  have hRInv_entry_meas : ∀ i j : k,
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ RInv p.1 i j) (ν.prod μ) := fun i j ↦
    (((continuous_matrix_entry i j).comp_continuousOn
      (hRInv_cont.mono hIoc_sub)).aestronglyMeasurable hmeas_Ioc).comp_fst
  have hquad_meas : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ η p.2 p.1 ⬝ᵥ (RInv p.1 *ᵥ η p.2 p.1)) (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hη_meas).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hRInv_entry_meas i j).mul ((continuous_apply j).comp_aestronglyMeasurable hη_meas))
  have hquad_prod : Integrable
      (fun p : ℝ × Ω ↦ η p.2 p.1 ⬝ᵥ (RInv p.1 *ᵥ η p.2 p.1)) (ν.prod μ) := by
    rw [integrable_prod_iff' hquad_meas]
    refine ⟨Filter.Eventually.of_forall fun ω ↦ (intervalIntegrable_iff.mp (hint_ηRη ω)), ?_⟩
    refine hE_int.congr ?_
    filter_upwards with ω
    rw [intervalIntegral.integral_of_le ht]
    change (∫ τ in Ioc t₀ t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) =
      ∫ τ in uIoc t₀ t₁, ‖η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)‖
    rw [uIoc_of_le ht]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards with τ hτ
    have hnn : 0 ≤ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) := by
      simpa only [star_trivial] using
        (hRInvPSD τ (Ioc_subset_Icc_self hτ)).dotProduct_mulVec_nonneg (η ω τ)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have huRu_cont : ContinuousOn (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) (Icc t₀ t₁) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_continuousOn hu_cont).mul
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          ((continuous_matrix_entry i j).comp_continuousOn hRCov_cont).mul
            ((continuous_apply j).comp_continuousOn hu_cont))
  have huRu_int_ν : Integrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) ν :=
    intervalIntegrable_iff.mp ((uIcc_of_le ht ▸ huRu_cont).intervalIntegrable)
  have huRu_prod : Integrable (fun p : ℝ × Ω ↦ u p.1 ⬝ᵥ (RCov p.1 *ᵥ u p.1)) (ν.prod μ) :=
    huRu_int_ν.comp_fst μ
  have hdom : Integrable (fun p : ℝ × Ω ↦
      (η p.2 p.1 ⬝ᵥ (RInv p.1 *ᵥ η p.2 p.1) + u p.1 ⬝ᵥ (RCov p.1 *ᵥ u p.1)) / 2) (ν.prod μ) :=
    (hquad_prod.add huRu_prod).div_const 2
  have hdot_meas : AEStronglyMeasurable
      (Function.uncurry fun τ ω ↦ u τ ⬝ᵥ η ω τ) (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hu_meas).mul
        ((continuous_apply i).comp_aestronglyMeasurable hη_meas)
  refine hdom.mono' hdot_meas ?_
  have hae_mem : ∀ᵐ p : ℝ × Ω ∂(ν.prod μ), p.1 ∈ uIoc t₀ t₁ :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem hmeas_Ioc)
  filter_upwards [hae_mem] with p hp
  have hτ : p.1 ∈ Icc t₀ t₁ := hIoc_sub hp
  change ‖u p.1 ⬝ᵥ η p.2 p.1‖ ≤
    (η p.2 p.1 ⬝ᵥ (RInv p.1 *ᵥ η p.2 p.1) + u p.1 ⬝ᵥ (RCov p.1 *ᵥ u p.1)) / 2
  rw [Real.norm_eq_abs]
  exact abs_dotProduct_le_half_add_quadForm (hRInvPSD p.1 hτ) (hRInvRCov p.1 hτ) (η p.2 p.1) (u p.1)

end QuadraticIntegrability

/-! ### 3. Nontrivial `Fin 2` positive and negative witnesses -/

section Witnesses

/-- Skew-symmetric `2 × 2` rotation generator used in `Fin 2` linear ODE witnesses. -/
@[expose] def rotGenFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1

/-- Definitional unfolding lemma for `PaperLib.Matrix.rotGenFin2`. -/
theorem rotGenFin2_def :
    rotGenFin2 =
      _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1 := rfl

/-- Entrywise evaluation lemma for `PaperLib.Matrix.rotGenFin2`. -/
@[simp, grind =] theorem rotGenFin2_apply (i j : Fin 2) :
    rotGenFin2 i j = if i = j then 0 else if i = 0 then 1 else -1 := rfl

/-- Nontrivial `Fin 2` witness for `PaperLib.Matrix.exists_hasDerivAt_linearODE_terminal` and
`PaperLib.Matrix.eqOn_of_hasDerivAt_linearODE_terminal`: `PaperLib.Matrix.rotGenFin2` on `[0, 1]`
admits a unique backward terminal-value solution `z` with `z 1 = ![1, 0]`. -/
private theorem exists_hasDerivAt_linearODE_fin2_witness :
    ∃ z : ℝ → Fin 2 → ℝ, Continuous z ∧ z 1 = ![1, 0] ∧
      (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt z (rotGenFin2 *ᵥ z τ) τ) ∧
      ∀ w : ℝ → Fin 2 → ℝ, w 1 = ![1, 0] →
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt w (rotGenFin2 *ᵥ w τ) τ) →
        EqOn w z (Icc 0 1) := by
  obtain ⟨z, hz_cont, hz_end, hz_deriv⟩ := exists_hasDerivAt_linearODE_terminal
    (M := fun _ ↦ rotGenFin2) (f := fun _ ↦ 0) (t₀ := 0) (t₁ := 1)
    zero_le_one continuousOn_const continuousOn_const ![1, 0]
  have hz' : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt z (rotGenFin2 *ᵥ z τ) τ :=
    fun τ hτ ↦ by simpa only [add_zero] using hz_deriv τ hτ
  refine ⟨z, hz_cont, hz_end, hz', fun w hw_end hw_deriv ↦ ?_⟩
  exact eqOn_of_hasDerivAt_linearODE_terminal zero_le_one continuousOn_const
    (hw_end.trans hz_end.symm)
    (fun τ hτ ↦ by simpa only [add_zero] using hw_deriv τ hτ) hz_deriv

/-- Negative `Fin 2` witness: the constant trajectory `fun _ ↦ ![1, 0]` does NOT solve
`z' = PaperLib.Matrix.rotGenFin2 *ᵥ z` on `uIcc 0 1`. -/
private theorem not_constant_linearODE_fin2_witness :
    ¬ ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ ↦ (![1, 0] : Fin 2 → ℝ)) (rotGenFin2 *ᵥ ![1, 0]) τ := by
  intro h
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  have hd := (hasDerivAt_pi.mp (h 0 h0) 1).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  change (∑ j : Fin 2, rotGenFin2 1 j * (![1, 0] : Fin 2 → ℝ) j) = 0 at hd
  norm_num [rotGenFin2_apply, Fin.sum_univ_two] at hd

end Witnesses

end PaperLib.Matrix
