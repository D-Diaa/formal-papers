module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.PosDef

/-!
# Planar Hessian Spectral Criteria, Strict Convexity, and Smooth Closure Embeddings

This module establishes elementary `2 × 2` symmetric trace–determinant inequalities and positive
definiteness criteria, deduces strict convexity of `C²` functions with pointwise positive-definite
Hessians on arbitrary open convex subsets of `ℝⁿ`, constructs embeddings of functions smooth on an
open neighborhood of `closure U` into `PaperLib.PDE.DomainCkHolderSpace k α U F`, and verifies
joint intended-domain non-vacuity and sharpness counterexamples.

## Main declarations

* `Matrix.trace_sq_sub_four_mul_det_fin_two`: exact discriminant identity
  `A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2` for symmetric `2 × 2`
  real matrices.
* `Matrix.four_mul_det_le_trace_sq_of_isSymm`: inequality `4 * A.det ≤ A.trace ^ 2` for
  symmetric `2 × 2` real matrices.
* `Matrix.two_mul_sqrt_det_le_trace_of_posSemidef`: AM–GM spectral bound
  `2 * Real.sqrt A.det ≤ A.trace` for positive-semidefinite `2 × 2` real matrices.
* `Matrix.posDef_of_isSymm_trace_pos_det_pos` and
  `Matrix.posDef_iff_isSymm_trace_pos_det_pos`: characterization `A.PosDef ↔ A.IsSymm ∧
  0 < A.trace ∧ 0 < A.det` for `2 × 2` real matrices.
* `MongeAmpere.mongeAmpereHessian_posDef_of_trace_pos_det_pos` and
  `MongeAmpere.mongeAmpereHessian_posDef_of_convexOn_det_pos`: positive definiteness of
  `mongeAmpereHessian u x` from positive trace and determinant (in `ℝ²`) or convexity and
  positive determinant (in `ℝⁿ`).
* `MongeAmpere.strictConvexOn_of_mongeAmpereHessian_posDef` and
  `MongeAmpere.strictConvexOn_of_trace_pos_det_pos_fin_two`: `StrictConvexOn ℝ Ω u` from
  pointwise positive-definite Hessians on an open convex set `Ω ⊆ ℝⁿ`.
* `MongeAmpere.ofContDiffOnClosureNbhdOfLe` and
  `MongeAmpere.ofContDiffOnClosureNbhd`: embedding of `C^m` / `C^∞` maps on
  an open neighborhood `W ⊇ closure U` into `DomainCkHolderSpace k α U F` for bounded convex open
  sets `U`.
* `MongeAmpere.strictConvexHessian_quadraticBowl_witness`,
  `MongeAmpere.strictConvexHessian_holder_witness`,
  `MongeAmpere.strictConvexHessian_saddle_matrix_counterexample`,
  `MongeAmpere.strictConvexHessian_negDef_matrix_counterexample`,
  `MongeAmpere.strictConvexHessian_skew_matrix_counterexample`,
  `MongeAmpere.strictConvexHessian_negBowl_counterexample`, and
  `MongeAmpere.strictConvexHessian_semidef_not_strictConvex_counterexample`: non-vacuity and
  sharpness witnesses in Lean under standard Lean axioms.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec
  mongeAmpereDet mongeAmpereDet_mongeAmpereParaboloid mongeAmpereHessian mongeAmpereHessian_isSymm
  mongeAmpereHessian_mongeAmpereParaboloid mongeAmpereHessian_posSemidef_of_convexOn)
namespace Matrix

/-! ### Section 1: 2×2 symmetric matrix spectral/trace/determinant inequalities -/

/-- Exact discriminant identity for any `2 × 2` real symmetric matrix `A`:
`A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2`. -/
theorem trace_sq_sub_four_mul_det_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2 := by
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h10]
  ring

/-- For any `2 × 2` real symmetric matrix `A`, `4 * A.det ≤ A.trace ^ 2`. -/
theorem four_mul_det_le_trace_sq_of_isSymm (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    4 * A.det ≤ A.trace ^ 2 := by
  have hid := trace_sq_sub_four_mul_det_fin_two A hA
  linarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]

/-- For any `2 × 2` real positive-semidefinite matrix `A`, `2 * Real.sqrt A.det ≤ A.trace`. -/
theorem two_mul_sqrt_det_le_trace_of_posSemidef (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.PosSemidef) : 2 * Real.sqrt A.det ≤ A.trace := by
  have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have htr : 0 ≤ A.trace := hA.trace_nonneg
  have hdet : 0 ≤ A.det := hA.det_nonneg
  have hsq : (2 * Real.sqrt A.det) ^ 2 ≤ A.trace ^ 2 := by
    calc (2 * Real.sqrt A.det) ^ 2
        = 4 * (Real.sqrt A.det) ^ 2 := by ring
      _ = 4 * A.det := by rw [Real.sq_sqrt hdet]
      _ ≤ A.trace ^ 2 := four_mul_det_le_trace_sq_of_isSymm A hsymm
  exact (sq_le_sq₀ (by positivity) htr).mp hsq

/-- A `2 × 2` real symmetric matrix with strictly positive trace and strictly positive determinant
is positive definite. -/
theorem posDef_of_isSymm_trace_pos_det_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm)
    (htr : 0 < A.trace) (hdet : 0 < A.det) : A.PosDef := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, h10] at hdet
  have hprod : 0 < A 0 0 * A 1 1 := by
    nlinarith [sq_nonneg (A 0 1)]
  have h00_pos : 0 < A 0 0 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, zero_mul] at hprod
      exact lt_irrefl 0 hprod
    · have h11_neg : A 1 1 < 0 := by nlinarith
      linarith
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hquad : A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) =
      (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 * A 0 1) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  have hpos_lhs : 0 < A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      rw [hquad, hx1]
      have hterm : 0 < (A 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00_pos.ne' hx0)
      simpa using hterm
    · have hsq1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      have hterm2 : 0 < (A 0 0 * A 1 1 - A 0 1 * A 0 1) * (x 1) ^ 2 := mul_pos hdet hsq1
      have hterm1 : 0 ≤ (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 := sq_nonneg _
      linarith [hquad]
  exact pos_of_mul_pos_right hpos_lhs h00_pos.le

/-- Characterization of positive definiteness for `2 × 2` real matrices via symmetry, positive
trace, and positive determinant. -/
theorem posDef_iff_isSymm_trace_pos_det_pos (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.PosDef ↔ A.IsSymm ∧ 0 < A.trace ∧ 0 < A.det :=
  ⟨fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mp h.isHermitian, h.trace_pos, h.det_pos⟩,
   fun ⟨h1, h2, h3⟩ ↦ posDef_of_isSymm_trace_pos_det_pos A h1 h2 h3⟩

end Matrix

namespace MongeAmpere

open Filter Metric Set TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal

/-! ### Section 2: Hessian positive definiteness and strict convexity -/

/-- A `C²` planar function `u : EuclideanSpace ℝ (Fin 2) → ℝ` with strictly positive Hessian trace
and strictly positive Monge–Ampère determinant at `x` has positive-definite Hessian at `x`. -/
theorem mongeAmpereHessian_posDef_of_trace_pos_det_pos
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (htr : 0 < (mongeAmpereHessian u x).trace)
    (hdet : 0 < mongeAmpereDet u x) : (mongeAmpereHessian u x).PosDef := by
  refine Matrix.posDef_of_isSymm_trace_pos_det_pos _ (mongeAmpereHessian_isSymm hu) htr ?_
  rwa [det_mongeAmpereHessian]

/-- A `C²` convex function on an open set `Ω ⊆ ℝⁿ` with strictly positive Monge–Ampère
determinant at `x ∈ Ω` has positive-definite Hessian at `x`. -/
theorem mongeAmpereHessian_posDef_of_convexOn_det_pos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hdet : 0 < mongeAmpereDet u x) :
    (mongeAmpereHessian u x).PosDef := by
  have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [det_mongeAmpereHessian]
  exact hdet.ne'

/-- A `C²` function on an open convex set `Ω ⊆ ℝⁿ` whose Hessian `mongeAmpereHessian u x` is
pointwise positive definite at every `x ∈ Ω` is strictly convex on `Ω`. -/
theorem strictConvexOn_of_mongeAmpereHessian_posDef {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hpd : ∀ x ∈ Ω, (mongeAmpereHessian u x).PosDef) :
    StrictConvexOn ℝ Ω u := by
  refine ⟨hΩ_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let φ : ℝ → ℝ := fun t ↦ u (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have hγ_eq : γ t = (1 - t) • x + t • y := by
      simp only [γ, v]
      module
    rw [hγ_eq]
    exact hΩ_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hpre_open : IsOpen (γ ⁻¹' Ω) := hΩ_open.preimage hγ_cont
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    change HasDerivAt (fun s : ℝ ↦ x + s • v) v t
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hφ_deriv1 : ∀ t ∈ γ ⁻¹' Ω, HasDerivAt φ (fderiv ℝ u (γ t) v) t := fun t ht ↦ by
    have hu_at : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds ht)
    exact (hu_at.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := fun t ht ↦
    (hφ_deriv1 t (hγ_mem t ht)).continuousAt.continuousWithinAt
  have hφ_deriv2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv^[2] φ) t := fun t ht ↦ by
    have hγt : γ t ∈ Ω := hγ_mem t ht
    have hu_at : ContDiffAt ℝ (1 + 1 : ℕ) u (γ t) := by
      simpa using hu.contDiffAt (hΩ_open.mem_nhds hγt)
    have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) (γ t) :=
      (hu_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdu_γ : HasDerivAt (fun s ↦ fderiv ℝ u (γ s))
        (fderiv ℝ (fderiv ℝ u) (γ t) v) t :=
      hdu_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hψ_deriv : HasDerivAt (fun s ↦ fderiv ℝ u (γ s) v)
        (fderiv ℝ (fderiv ℝ u) (γ t) v v) t := by
      simpa using hdu_γ.clm_apply (hasDerivAt_const t v)
    have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ fderiv ℝ u (γ s) v :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨γ ⁻¹' Ω, hpre_open.mem_nhds hγt, fun s hs ↦ (hφ_deriv1 s hs).deriv⟩
    have hderiv2_eq : (deriv^[2] φ) t = fderiv ℝ (fderiv ℝ u) (γ t) v v :=
      (hψ_deriv.congr_of_eventuallyEq hev).deriv
    rw [hderiv2_eq, ← dotProduct_mongeAmpereHessian_mulVec u (γ t) v v]
    have hv_lp : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)
    simpa [star_trivial] using (hpd (γ t) hγt).dotProduct_mulVec_pos hv_lp
  have hφ_sc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hφ_cont hφ_deriv2
  have hlt := hφ_sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hconv_pt : γ (a * 0 + b * 1) = a • x + b • y := by
    have hba : a = 1 - b := eq_sub_of_add_eq hab
    simp only [mul_zero, zero_add, mul_one, γ, v, hba]
    module
  have h0 : φ 0 = u x := by simp [φ, γ]
  have h1 : φ 1 = u y := by simp [φ, γ, v]
  have hmid : φ (a * 0 + b * 1) = u (a • x + b • y) := by
    change u (γ (a * 0 + b * 1)) = u (a • x + b • y)
    rw [hconv_pt]
  simp only [smul_eq_mul] at hlt
  rw [hmid, h0, h1] at hlt
  simpa only [smul_eq_mul] using hlt

/-- A `C²` planar function on an open convex set `Ω ⊆ ℝ²` whose Hessian trace and Monge–Ampère
determinant are strictly positive everywhere on `Ω` is strictly convex on `Ω`. -/
theorem strictConvexOn_of_trace_pos_det_pos_fin_two
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (htr : ∀ x ∈ Ω, 0 < (mongeAmpereHessian u x).trace)
    (hdet : ∀ x ∈ Ω, 0 < mongeAmpereDet u x) :
    StrictConvexOn ℝ Ω u :=
  strictConvexOn_of_mongeAmpereHessian_posDef hΩ_open hΩ_conv hu fun x hx ↦
    mongeAmpereHessian_posDef_of_trace_pos_det_pos
      (hu.contDiffAt (hΩ_open.mem_nhds hx)) (htr x hx) (hdet x hx)

/-! ### Section 3: Smooth neighborhood embedding into `DomainCkHolderSpace` -/

section SmoothEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_bound_of_contDiffOn_closure_nbhd
    {U : TopologicalSpace.Opens E} (hU_bdd : Bornology.IsBounded (U : Set E))
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    {k : ℕ} {m : WithTop ℕ∞} (hm : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m)
    (g : E → F) (hg : ContDiffOn ℝ m g W) :
    ∀ i ≤ k + 1, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C := by
  intro i hi
  have hi_le : ((i : ℕ) : WithTop ℕ∞) ≤ m :=
    (WithTop.coe_le_coe.mpr (by exact_mod_cast hi)).trans hm
  have hcont_within : ContinuousOn (_root_.iteratedFDerivWithin ℝ i g W) W :=
    hg.continuousOn_iteratedFDerivWithin hi_le hW.uniqueDiffOn
  have hcont_W : ContinuousOn (_root_.iteratedFDeriv ℝ i g) W :=
    hcont_within.congr fun x hx ↦ (iteratedFDerivWithin_of_isOpen i hW hx).symm
  obtain ⟨C, hC⟩ := hU_bdd.isCompact_closure.exists_bound_of_continuousOn
    ((hcont_W.mono hUW).norm)
  refine ⟨C, fun x hx ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC x (subset_closure hx)

private lemma holderOnWith_iteratedFDeriv_of_contDiffOn_closure_nbhd
    {U : TopologicalSpace.Opens E} (hU_bdd : Bornology.IsBounded (U : Set E))
    (hU_conv : Convex ℝ (U : Set E))
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {m : WithTop ℕ∞} (hm : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m)
    (g : E → F) (hg : ContDiffOn ℝ m g W) :
    ∃ K : ℝ≥0, HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) (U : Set E) := by
  obtain ⟨C, hC⟩ :=
    iteratedFDeriv_bound_of_contDiffOn_closure_nbhd hU_bdd hW hUW hm g hg (k + 1) le_rfl
  have hk1_le : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m := hm
  have hcd_k1 : ContDiffOn ℝ (k + 1) g (U : Set E) :=
    (hg.of_le hk1_le).mono (subset_closure.trans hUW)
  have hlip : LipschitzOnWith (max C 0).toNNReal (_root_.iteratedFDeriv ℝ k g) (U : Set E) :=
    hU_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x ↦
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
          (_root_.iteratedFDeriv ℝ (k + 1) g x))
      (fun x hx ↦ by
        have hdiff := (hcd_k1.differentiableOn_iteratedFDerivWithin (m := k)
          (by exact_mod_cast Nat.lt_succ_self k) U.isOpen.uniqueDiffOn x hx).differentiableAt
          (U.isOpen.mem_nhds hx)
        have heq : _root_.iteratedFDerivWithin ℝ k g (U : Set E) =ᶠ[𝓝 x]
            _root_.iteratedFDeriv ℝ k g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨(U : Set E), U.isOpen.mem_nhds hx,
            fun y hy ↦ iteratedFDerivWithin_of_isOpen k U.isOpen hy⟩
        have hf := hdiff.hasFDerivAt.congr_of_eventuallyEq heq.symm
        rw [heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at hf
        exact hf.hasFDerivWithinAt)
      (fun x hx ↦ by
        have hnorm :
            ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
              (_root_.iteratedFDeriv ℝ (k + 1) g x)‖ =
              ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).norm_map _
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
        exact hnorm.trans_le ((hC x hx).trans (le_max_left C 0)))
  refine ⟨(max C 0).toNNReal * (Metric.diam (U : Set E)).toNNReal ^ ((1 : ℝ≥0) - α : ℝ),
    hlip.holderOnWith.of_le (D := (Metric.diam (U : Set E)).toNNReal) (fun y hy z hz ↦ ?_) hα1⟩
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    ((Metric.dist_le_diam_of_mem hU_bdd hy hz).trans (Real.le_coe_toNNReal _))

variable [CompleteSpace F]

/-- Embed a function `g : E → F` of class `C^m` (`m ≥ k + 1`) on an open neighborhood
`W ⊇ closure U` of a bounded convex open set `U ⊆ E` into `DomainCkHolderSpace k α U F` for any
`0 < α ≤ 1`. -/
def ofContDiffOnClosureNbhdOfLe (k : ℕ) {α : ℝ≥0} {U : TopologicalSpace.Opens E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    {m : WithTop ℕ∞} (hm : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m)
    (g : E → F) (hg : ContDiffOn ℝ m g W) :
    DomainCkHolderSpace k α U F :=
  let hbdd := iteratedFDeriv_bound_of_contDiffOn_closure_nbhd hU_bdd hW hUW hm g hg
  let hhol := holderOnWith_iteratedFDeriv_of_contDiffOn_closure_nbhd
    hU_bdd hU_conv hW hUW hα1 hm g hg
  DomainCkHolderSpace.ofContDiffOn hU_conv g
    ((hg.of_le ((Nat.cast_le.mpr (Nat.le_succ k)).trans hm)).mono
      (subset_closure.trans hUW))
    (fun i hi ↦ hbdd i (hi.trans (Nat.le_succ k))) hα0 hhol.choose_spec

/-- Pointwise evaluation of `MongeAmpere.ofContDiffOnClosureNbhdOfLe` on
`closure U` recovers `g`. -/
@[simp]
theorem ofContDiffOnClosureNbhdOfLe_apply (k : ℕ) {α : ℝ≥0} {U : TopologicalSpace.Opens E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    {m : WithTop ℕ∞} (hm : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ m)
    (g : E → F) (hg : ContDiffOn ℝ m g W) (z : closure (U : Set E)) :
    ofContDiffOnClosureNbhdOfLe k hU_bdd hU_conv hα0 hα1 hW hUW hm g hg z = g z.1 :=
  DomainCkHolderSpace.ofContDiffOn_apply_closure hU_conv g
    (hg.continuousOn.mono hUW) _ _ hα0 _ z

/-- Embed a function `g : E → F` of class `C^⊤` on an open neighborhood `W ⊇ closure U` of a
bounded convex open set `U ⊆ E` into `DomainCkHolderSpace k α U F` for any `0 < α ≤ 1`. -/
def ofContDiffOnClosureNbhd (k : ℕ) {α : ℝ≥0} {U : TopologicalSpace.Opens E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    (g : E → F) (hg : ContDiffOn ℝ ⊤ g W) :
    DomainCkHolderSpace k α U F :=
  ofContDiffOnClosureNbhdOfLe k hU_bdd hU_conv hα0 hα1 hW hUW le_top g hg

/-- Pointwise evaluation of `MongeAmpere.ofContDiffOnClosureNbhd` on `closure U`
recovers `g`. -/
@[simp]
theorem ofContDiffOnClosureNbhd_apply (k : ℕ) {α : ℝ≥0} {U : TopologicalSpace.Opens E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {W : Set E} (hW : IsOpen W) (hUW : closure (U : Set E) ⊆ W)
    (g : E → F) (hg : ContDiffOn ℝ ⊤ g W) (z : closure (U : Set E)) :
    ofContDiffOnClosureNbhd k hU_bdd hU_conv hα0 hα1 hW hUW g hg z = g z.1 :=
  ofContDiffOnClosureNbhdOfLe_apply k hU_bdd hU_conv hα0 hα1 hW hUW le_top g hg z

end SmoothEmbedding

/-! ### Section 4: Positive witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive witness in Lean under standard Lean axioms: for every `n : ℕ`, the quadratic bowl
`x ↦ ‖x‖ ^ 2` on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` has positive-definite Hessian at
every point and is strictly convex on `Metric.ball 0 1`; in dimension `n = 2`, its Hessian has
constant trace `4` and constant determinant `4`. -/
theorem strictConvexHessian_quadraticBowl_witness (n : ℕ) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    ContDiff ℝ ⊤ u ∧
      (∀ x ∈ B, (mongeAmpereHessian u x).PosDef) ∧
      StrictConvexOn ℝ B u ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (mongeAmpereHessian (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x).trace = 4 ∧
        mongeAmpereDet (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4) := by
  intro u B
  have hu_eq : u = mongeAmpereParaboloid 2 0 0 0 := by
    ext x
    simp [u, mongeAmpereParaboloid_apply]
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid 2 0 0 0
  have hpd : ∀ x ∈ B, (mongeAmpereHessian u x).PosDef := fun x _ ↦ by
    rw [hu_eq, mongeAmpereHessian_mongeAmpereParaboloid]
    exact (Matrix.PosDef.one (R := ℝ) (n := Fin n)).smul (by norm_num : (0 : ℝ) < 2)
  have hsc : StrictConvexOn ℝ B u :=
    strictConvexOn_of_mongeAmpereHessian_posDef isOpen_ball (convex_ball 0 1)
      (hu_cd.of_le le_top).contDiffOn hpd
  refine ⟨hu_cd, hpd, hsc, fun x ↦ ?_⟩
  have h2_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = mongeAmpereParaboloid 2 0 0 0 := by
    ext y
    simp [mongeAmpereParaboloid_apply]
  rw [h2_eq, mongeAmpereHessian_mongeAmpereParaboloid, mongeAmpereDet_mongeAmpereParaboloid,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Positive witness in Lean under standard Lean axioms: the quadratic bowl `x ↦ ‖x‖ ^ 2` on the
planar unit disk `ball 0 1` embeds into `DomainCkHolderSpace k α U ℝ` for all `k : ℕ` and
`0 < α ≤ 1`, recovering `‖z‖ ^ 2` everywhere on `closure (ball 0 1)`. -/
theorem strictConvexHessian_holder_witness (k : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ∃ g_space : DomainCkHolderSpace k α U ℝ, ∀ z : closure (U : Set _), g_space z = g z.1 := by
  intro U g
  have hg_eq : g = mongeAmpereParaboloid 2 0 0 0 := by
    ext x
    simp [g, mongeAmpereParaboloid_apply]
  have hg_cd : ContDiffOn ℝ ⊤ g univ := (hg_eq ▸ contDiff_mongeAmpereParaboloid 2 0 0 0).contDiffOn
  refine ⟨ofContDiffOnClosureNbhd k isBounded_ball (convex_ball 0 1)
    hα0 hα1 isOpen_univ (subset_univ _) g hg_cd, fun z ↦ ?_⟩
  exact ofContDiffOnClosureNbhd_apply k isBounded_ball (convex_ball 0 1)
    hα0 hα1 isOpen_univ (subset_univ _) g hg_cd z

/-- Sharpness counterexample in Lean under standard Lean axioms: the symmetric saddle matrix
`Matrix.of ![![1, 0], ![0, -1]]` has zero trace, determinant `-1 < 0`, and is neither positive
definite nor positive semidefinite. -/
theorem strictConvexHessian_saddle_matrix_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    S.IsSymm ∧ S.trace = 0 ∧ S.det = -1 ∧ ¬ S.PosDef ∧ ¬ S.PosSemidef := by
  intro S
  have hsymm : S.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have htr : S.trace = 0 := by simp [S, Matrix.trace_fin_two]
  have hdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
  have hnpsd : ¬ S.PosSemidef := fun h ↦ by
    have h11 : 0 ≤ S 1 1 := h.diag_nonneg
    simp [S] at h11
    linarith
  have hnpd : ¬ S.PosDef := fun h ↦ hnpsd h.posSemidef
  exact ⟨hsymm, htr, hdet, hnpd, hnpsd⟩

/-- Sharpness counterexample in Lean under standard Lean axioms: the negative-definite matrix
`Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]` is symmetric with `0 < det`, yet has negative trace `-2`,
is not positive definite, and fails `2 * √(det N) ≤ trace N`. -/
theorem strictConvexHessian_negDef_matrix_counterexample :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]
    N.IsSymm ∧ 0 < N.det ∧ N.trace = -2 ∧ N.trace < 0 ∧
      ¬ N.PosDef ∧ ¬ (2 * Real.sqrt N.det ≤ N.trace) := by
  intro N
  have hsymm : N.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  have htr : N.trace = -2 := by simp [N, Matrix.trace_fin_two]; norm_num
  have hdet : N.det = 1 := by simp [N, Matrix.det_fin_two]
  have hnpd : ¬ N.PosDef := fun h ↦ by
    have ht := h.trace_pos
    linarith
  have hnsqrt : ¬ (2 * Real.sqrt N.det ≤ N.trace) := by
    rw [hdet, htr, Real.sqrt_one]
    norm_num
  exact ⟨hsymm, by rw [hdet]; norm_num, htr, by linarith, hnpd, hnsqrt⟩

/-- Sharpness counterexample in Lean under standard Lean axioms: the skew-symmetric matrix
`Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]` fails `4 * det J ≤ (trace J) ^ 2` because symmetry is
omitted. -/
theorem strictConvexHessian_skew_matrix_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
    ¬ J.IsSymm ∧ J.trace = 0 ∧ J.det = 1 ∧ ¬ (4 * J.det ≤ J.trace ^ 2) := by
  intro J
  have hnsymm : ¬ J.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    simp [J] at h01
    linarith
  have htr : J.trace = 0 := by simp [J, Matrix.trace_fin_two]
  have hdet : J.det = 1 := by simp [J, Matrix.det_fin_two]
  refine ⟨hnsymm, htr, hdet, ?_⟩
  rw [htr, hdet]
  norm_num

/-- Sharpness counterexample in Lean under standard Lean axioms: the inverted planar radial bowl
`v x = -(1 / 2) * ‖x‖ ^ 2` on `Metric.ball 0 1 ⊆ ℝ²` satisfies `mongeAmpereDet v x = 1 > 0`
everywhere, yet has negative Hessian trace `-2` and is neither convex nor strictly convex. -/
theorem strictConvexHessian_negBowl_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2) * ‖x‖ ^ 2
    ContDiff ℝ ⊤ v ∧
      (∀ x ∈ Ω, mongeAmpereDet v x = 1) ∧
      (∀ x ∈ Ω, (mongeAmpereHessian v x).trace = -2) ∧
      ¬ ConvexOn ℝ Ω v ∧ ¬ StrictConvexOn ℝ Ω v := by
  intro Ω v
  have hv_eq : v = mongeAmpereParaboloid (-1) 0 0 0 := by
    ext x
    simp [v, mongeAmpereParaboloid_apply]
    ring
  have hv_cd : ContDiff ℝ ⊤ v := hv_eq ▸ contDiff_mongeAmpereParaboloid (-1) 0 0 0
  have hdet : ∀ x ∈ Ω, mongeAmpereDet v x = 1 := fun x _ ↦ by
    rw [hv_eq, mongeAmpereDet_mongeAmpereParaboloid]
    norm_num
  have htr : ∀ x ∈ Ω, (mongeAmpereHessian v x).trace = -2 := fun x _ ↦ by
    rw [hv_eq, mongeAmpereHessian_mongeAmpereParaboloid, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    norm_num
  have hnconv : ¬ ConvexOn ℝ Ω v := by
    intro hc
    let e₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ Ω := by
      simp [Ω, e₀, mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num
    have hme₀ : (-e₀) ∈ Ω := by
      simp [Ω, e₀, mem_ball, dist_zero_right, norm_neg, norm_smul, PiLp.norm_single]
      norm_num
    have hmid := hc.2 he₀ hme₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hzero : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by
      simp [smul_neg]
    rw [hzero] at hmid
    have hn_e₀ : ‖e₀‖ = 1 / 2 := by
      simp [e₀, norm_smul, PiLp.norm_single]
    simp only [v, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      norm_neg, hn_e₀, smul_eq_mul] at hmid
    norm_num at hmid
  exact ⟨hv_cd, hdet, htr, hnconv, fun hsc ↦ hnconv hsc.convexOn⟩

/-- Sharpness counterexample in Lean under standard Lean axioms: the degenerate convex function
`w x = (x 0) ^ 2` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is `C^⊤` and `ConvexOn` with
positive-semidefinite Hessian everywhere, yet fails `StrictConvexOn` because its Hessian is not
positive definite. -/
theorem strictConvexHessian_semidef_not_strictConvex_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    ContDiff ℝ ⊤ w ∧ ConvexOn ℝ Ω w ∧
      (∀ x ∈ Ω, (mongeAmpereHessian w x).PosSemidef) ∧
      ¬ StrictConvexOn ℝ Ω w := by
  intro Ω w
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hw_eq : w = fun x ↦ (p₀ x) ^ 2 := by
    ext x
    simp [w, p₀]
  have hw_cd : ContDiff ℝ ⊤ w := by
    rw [hw_eq]
    exact p₀.contDiff.pow 2
  have hw_conv : ConvexOn ℝ Ω w := by
    rw [hw_eq]
    refine ⟨convex_ball 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : p₀ (a • x + b • y) = a * p₀ x + b * p₀ y := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only
    simp only [smul_eq_mul]
    rw [hlin]
    nlinarith [sq_nonneg (p₀ x - p₀ y), mul_nonneg ha hb]
  have hpsd : ∀ x ∈ Ω, (mongeAmpereHessian w x).PosSemidef := fun x hx ↦
    mongeAmpereHessian_posSemidef_of_convexOn isOpen_ball hw_conv
      (hw_cd.of_le le_top).contDiffOn hx
  have hnsc : ¬ StrictConvexOn ℝ Ω w := by
    intro hsc
    let y₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    let y₂ : EuclideanSpace ℝ (Fin 2) := (-(1 / 2 : ℝ)) • EuclideanSpace.single 1 1
    have hy₁ : y₁ ∈ Ω := by
      simp [Ω, y₁, mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num
    have hy₂ : y₂ ∈ Ω := by
      simp [Ω, y₂, mem_ball, dist_zero_right, norm_neg, norm_smul, PiLp.norm_single]
      norm_num
    have hne : y₁ ≠ y₂ := fun h ↦ by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      simp [y₁, y₂] at h1
      norm_num at h1
    have hlt := hsc.2 hy₁ hy₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hzero : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = 0 := by
      simp only [y₁, y₂, smul_smul]
      norm_num
    rw [hzero] at hlt
    have h0_1 : y₁ 0 = 0 := by simp [y₁]
    have h0_2 : y₂ 0 = 0 := by simp [y₂]
    simp [w, h0_1, h0_2] at hlt
  exact ⟨hw_cd, hw_conv, hpsd, hnsc⟩

end Witnesses

end MongeAmpere
