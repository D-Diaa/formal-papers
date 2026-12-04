module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.OrthogonalGroup

import Mathlib.Analysis.Analytic.IsolatedZeros
import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Geometry.Euclidean.CayleyTransform
import TauCeti.Analysis.Matrix.Cayley
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Real-Analytic Zero Sets on Unitary and Orthogonal Groups

This module proves that real-analytic zero sets on the compact Lie groups $U(n)$,
$\mathrm{SO}(n)$, and componentwise on $O(n)$ have empty interior (open dense complements) and
normalized Haar probability measure zero whenever the ambient real-analytic function does not
vanish identically on the relevant connected component.

The proof establishes real-analyticity of determinants, adjugates, matrix inversion, and both the
complex and real Cayley transforms from entrywise Cramer formulas, constructs explicit
right-translated Cayley homeomorphism charts around every group element, and reduces topological
and Haar-measure conclusions to Euclidean space via the real-analytic identity principle, Tonelli's
theorem, and Mityagin's zero-set theorem (`AnalyticOnNhd.volume_setOf_eq_zero_pi`). As an
application, orthogonal matrices whose every square submatrix is invertible form an open, dense,
full-Haar-measure subset of $O(n)$.

All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Matrix.continuousOn_inv_of_isUnit`,
  `PaperLib.Matrix.analyticAt_det`,
  `PaperLib.Matrix.analyticAt_inv_pi_of_isUnit`: continuity and real-analyticity of determinants
  and matrix inversion over an `RCLike` field.
* `PaperLib.Matrix.UnitaryGroup.isOpen_setOf_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.isOpen_setOf_forall_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.interior_setOf_eq_zero_eq_empty`,
  `PaperLib.Matrix.UnitaryGroup.dense_setOf_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.haarProb_setOf_eq_zero`,
  `PaperLib.Matrix.UnitaryGroup.dense_setOf_forall_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.haarProb_setOf_exists_eq_zero`: single-function and finite-family
  zero-set theorems on `Matrix.unitaryGroup n ℂ`.
* `PaperLib.Matrix.SpecialOrthogonalGroup.isOpen_setOf_ne_zero`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.isOpen_setOf_forall_ne_zero`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.interior_setOf_eq_zero_eq_empty`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.dense_setOf_ne_zero`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.haarProb_setOf_eq_zero`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.dense_setOf_forall_ne_zero`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.haarProb_setOf_exists_eq_zero`: real-analytic zero-set
  theorems on `Matrix.specialOrthogonalGroup n ℝ`.
* `PaperLib.Matrix.OrthogonalGroup.isOpen_setOf_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.isOpen_setOf_forall_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.interior_setOf_eq_zero_eq_empty`,
  `PaperLib.Matrix.OrthogonalGroup.dense_setOf_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.haarProb_setOf_eq_zero`,
  `PaperLib.Matrix.OrthogonalGroup.dense_setOf_forall_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.haarProb_setOf_exists_eq_zero`: componentwise real-analytic
  zero-set theorems on `Matrix.orthogonalGroup n ℝ`.
* `PaperLib.Matrix.OrthogonalGroup.isOpen_forall_submatrix_det_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.dense_forall_submatrix_det_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.haarProb_exists_submatrix_det_eq_zero`: openness, density, and
  Haar-fullness of orthogonal matrices with all square minors non-vanishing.
* `PaperLib.Matrix.OrthogonalGroup.exists_finTwo_forall_submatrix_det_ne_zero`,
  `PaperLib.Matrix.OrthogonalGroup.finTwo_det_component_vanishing_sharpness`: concrete $O(2)$
  existence and componentwise sharpness theorems.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics **21**, Springer, 1975.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991.
* A. Horn, *Doubly stochastic matrices and the diagonal of a rotation matrix*, Amer. J. Math. **76**
  (1954), no. 3, 620–630.
* B. C. Hall, *The Segal–Bargmann "coherent state" transform for compact Lie groups*, J. Funct.
  Anal. **122** (1994), no. 1, 103–151.
* B. S. Mityagin, *The zero set of a real analytic function*, Math. Notes **107** (2020), 529–530.
-/

public section

open Filter MeasureTheory Metric Set Topology
open _root_.Matrix
open scoped _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Determinants, Matrix Inversion, and Affine Cayley Analyticity -/

section MatrixInversion

/-- Entrywise matrix inversion `A ↦ A⁻¹` is continuous on `{A | IsUnit A.det}` over any `RCLike`
field. -/
theorem continuousOn_inv_of_isUnit {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜] :
    ContinuousOn (fun A : Matrix m m 𝕜 ↦ A⁻¹) {A : Matrix m m 𝕜 | IsUnit A.det} := by
  intro A hA
  have hcont_det : ContinuousAt (fun B : Matrix m m 𝕜 ↦ B.det⁻¹) A :=
    (Continuous.matrix_det continuous_id).continuousAt.inv₀ hA.ne_zero
  have hcont_adj : ContinuousAt (fun B : Matrix m m 𝕜 ↦ B.adjugate) A :=
    (Continuous.matrix_adjugate continuous_id).continuousAt
  have heq : (fun B : Matrix m m 𝕜 ↦ B⁻¹) = fun B : Matrix m m 𝕜 ↦ B.det⁻¹ • B.adjugate := by
    ext B i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hcont_det.smul hcont_adj).continuousWithinAt

/-- Real-analyticity of the determinant of a matrix whose entries are real-analytic functions on a
real normed space `E`. -/
theorem analyticAt_det {E n 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {g : n → n → E → 𝕜} {x₀ : E} (hg : ∀ r s, AnalyticAt ℝ (g r s) x₀) :
    AnalyticAt ℝ (fun x ↦ (Matrix.of fun r s ↦ g r s x).det) x₀ := by
  have heq : (fun x ↦ (Matrix.of fun r s ↦ g r s x).det) =
      fun x ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ r : n, g (σ r) r x := by
    ext x; simp [Matrix.det_apply']
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod Finset.univ fun r _ ↦ hg (σ r) r)

private lemma analyticAt_entry {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (i j : n) (A₀ : n → n → 𝕜) :
    AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ A i j) A₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ 𝕜) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → 𝕜) i)).analyticAt A₀

/-- Matrix inversion viewed on raw coordinate arrays `(n → n → 𝕜) → (n → n → 𝕜)` is
real-analytic at every invertible matrix `Matrix.of A₀`. -/
theorem analyticAt_inv_pi_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A₀ : n → n → 𝕜} (hA₀ : IsUnit (Matrix.of A₀)) :
    AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ fun i j ↦ (Matrix.of A)⁻¹ i j) A₀ := by
  refine AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ ?_
  have hdet : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ (Matrix.of A).det) A₀ :=
    analyticAt_det fun r s ↦ analyticAt_entry r s _
  have hdet0 : (Matrix.of A₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hA₀).ne_zero
  have hadj : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ (Matrix.of A).adjugate i j) A₀ := by
    have heq : (fun A : n → n → 𝕜 ↦ (Matrix.of A).adjugate i j) =
        fun A ↦ (Matrix.of fun r s ↦ if r = j then Pi.single i (1 : 𝕜) s else A r s).det := by
      ext A; rw [Matrix.adjugate_apply]; congr 1; ext r s; simp [Matrix.updateRow_apply]
    rw [heq]
    refine analyticAt_det fun r s ↦ ?_
    by_cases hr : r = j
    · simp only [hr, ↓reduceIte]; exact analyticAt_const
    · simp only [hr, ↓reduceIte]; exact analyticAt_entry r s _
  have heq_inv : (fun A : n → n → 𝕜 ↦ (Matrix.of A)⁻¹ i j) =
      fun A ↦ (Matrix.of A).det⁻¹ * (Matrix.of A).adjugate i j := by
    ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq_inv]
  exact (hdet.inv hdet0).mul hadj

private lemma analyticAt_affineCayley_pi {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (c₁ c₂ : 𝕜) {A₀ : n → n → 𝕜} (hu : IsUnit (1 + c₂ • Matrix.of A₀)) :
    AnalyticAt ℝ
      (fun A : n → n → 𝕜 ↦ fun i j ↦ ((1 + c₁ • Matrix.of A) * (1 + c₂ • Matrix.of A)⁻¹) i j)
      A₀ := by
  let denom : (n → n → 𝕜) → (n → n → 𝕜) :=
    fun A r s ↦ (if r = s then (1 : 𝕜) else 0) + c₂ * A r s
  have hdenom_eq : ∀ A : n → n → 𝕜, Matrix.of (denom A) = 1 + c₂ • Matrix.of A := by
    intro A; ext r s; simp [denom, Matrix.one_apply]
  have hdenom_pi : AnalyticAt ℝ denom A₀ :=
    AnalyticAt.pi fun r ↦ AnalyticAt.pi fun s ↦
      analyticAt_const.add (analyticAt_const.mul (analyticAt_entry r s A₀))
  have hinv_pi : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ fun r s ↦ (Matrix.of (denom A))⁻¹ r s) A₀ :=
    (analyticAt_inv_pi_of_isUnit (hdenom_eq A₀ ▸ hu)).comp hdenom_pi
  refine AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ ?_
  have hsum : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦
      ∑ k : n, ((if i = k then (1 : 𝕜) else 0) + c₁ * A i k) *
        (Matrix.of (denom A))⁻¹ k j) A₀ := by
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ?_
    have hleft : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦
        (if i = k then (1 : 𝕜) else 0) + c₁ * A i k) A₀ :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_entry i k A₀))
    have hright : AnalyticAt ℝ (fun A : n → n → 𝕜 ↦ (Matrix.of (denom A))⁻¹ k j) A₀ := by
      have hk := analyticAt_entry k j (fun r s ↦ (Matrix.of (denom A₀))⁻¹ r s)
      exact hk.comp hinv_pi
    exact hleft.mul hright
  refine hsum.congr ?_
  filter_upwards with A
  simp only [Matrix.mul_apply, ← hdenom_eq A, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

private def mulRightCLM {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (G : Matrix n n 𝕜) :
    (n → n → 𝕜) →L[ℝ] (n → n → 𝕜) where
  toFun A i j := (Matrix.of A * G) i j
  map_add' A B := by
    ext i j; exact congrFun (congrFun (Matrix.add_mul (Matrix.of A) (Matrix.of B) G) i) j
  map_smul' r A := by
    ext i j
    change (Matrix.of (r • A) * G) i j = r • (Matrix.of A * G) i j
    rw [show Matrix.of (r • A) = r • Matrix.of A by rfl, Matrix.smul_mul]
    rfl
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun A : n → n → 𝕜 ↦ (Matrix.of A * G) i j
    exact (Continuous.matrix_mul continuous_id continuous_const).matrix_elem i j

private lemma isUnit_two_mul_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    IsUnit ((2 : 𝕜) • (1 : Matrix n n 𝕜)) :=
  isUnit_iff_exists_inv.mpr ⟨(2 : 𝕜)⁻¹ • (1 : Matrix n n 𝕜), by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h <;> norm_num [h]⟩

private lemma isOpen_isUnit_one_add {G n 𝕜 : Type*} [TopologicalSpace G]
    [Fintype n] [DecidableEq n] [NormedField 𝕜]
    (val : G → Matrix n n 𝕜) (hval : Continuous val) :
    IsOpen {V : G | IsUnit (1 + val V)} := by
  have heq : {V : G | IsUnit (1 + val V)} = (fun V : G ↦ (1 + val V).det) ⁻¹' {0}ᶜ := by
    ext V; simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  exact isOpen_compl_singleton.preimage (Continuous.matrix_det (continuous_const.add hval))

end MatrixInversion

/-! ### 2. Shared Chart-Based Zero-Set and Right-Translation Lemmas -/

section SharedZeroSet

private def rightMulChartDomain {G : Type*} [Group G] (D₁ : Set G) (g : G) : Set G :=
  {W | W * g⁻¹ ∈ D₁}

private lemma isOpen_rightMulChartDomain {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {D₁ : Set G} (hD₁ : IsOpen D₁) (g : G) :
    IsOpen (rightMulChartDomain D₁ g) :=
  hD₁.preimage (continuous_id.mul continuous_const)

private lemma mem_rightMulChartDomain_self {G : Type*} [Group G] {D₁ : Set G} (h1 : (1 : G) ∈ D₁)
    (g : G) : g ∈ rightMulChartDomain D₁ g := by
  simpa [rightMulChartDomain] using h1

private noncomputable def rightMulChartHomeomorph {G E : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace E] {D₁ : Set G} (φ₁ : E ≃ₜ D₁) (g : G) :
    E ≃ₜ rightMulChartDomain D₁ g where
  toFun v := ⟨(φ₁ v : G) * g, by simp [rightMulChartDomain, mul_assoc]⟩
  invFun W := φ₁.symm ⟨W.1 * g⁻¹, W.2⟩
  left_inv v := by
    have h : (⟨(φ₁ v : G) * g * g⁻¹, by simp [mul_assoc]⟩ : D₁) = φ₁ v := by
      ext1; simp [mul_assoc]
    exact (congrArg φ₁.symm h).trans (φ₁.left_inv v)
  right_inv W := by
    ext1
    have hw : W.1 * g⁻¹ ∈ D₁ := W.2
    have h := congrArg Subtype.val (φ₁.apply_symm_apply ⟨W.1 * g⁻¹, hw⟩)
    change (φ₁ (φ₁.symm ⟨W.1 * g⁻¹, hw⟩) : G) * g = W.1
    rw [h, inv_mul_cancel_right]
  continuous_toFun :=
    ((continuous_subtype_val.comp φ₁.continuous).mul continuous_const).subtype_mk _
  continuous_invFun :=
    φ₁.symm.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)

private lemma interior_eq_empty_of_charts
    {G E F : Type*} [TopologicalSpace G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : G → F} {U : G → Set G} (hU_open : ∀ g, IsOpen (U g)) (hg_mem : ∀ g, g ∈ U g)
    (φ : ∀ g, E ≃ₜ U g)
    (hφ_an : ∀ g, AnalyticOnNhd ℝ (fun v : E ↦ h (φ g v).1) Set.univ)
    (hne : ∃ g₀ : G, h g₀ ≠ 0) :
    interior {g : G | h g = 0} = ∅ := by
  let S : Set G := interior {g : G | h g = 0}
  have hS_open : IsOpen S := isOpen_interior
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro g hg
    have hnonemp : (S ∩ U g).Nonempty :=
      (Set.inter_comm (U g) S) ▸ (_root_.mem_closure_iff.mp hg (U g) (hU_open g) (hg_mem g))
    obtain ⟨w, hwS, hwU⟩ := hnonemp
    have hw_pre : (φ g).symm ⟨w, hwU⟩ ∈ φ g ⁻¹' {y : U g | (y : G) ∈ S} := by simpa using hwS
    have hpre_open : IsOpen (φ g ⁻¹' {y : U g | (y : G) ∈ S}) :=
      (hS_open.preimage continuous_subtype_val).preimage (φ g).continuous
    have hev0 : (fun v : E ↦ h (φ g v).1) =ᶠ[𝓝 ((φ g).symm ⟨w, hwU⟩)] 0 := by
      filter_upwards [hpre_open.mem_nhds hw_pre] with v hv
      exact (interior_subset hv : h (φ g v).1 = 0)
    have hall0 : ∀ v : E, h (φ g v).1 = 0 := fun v ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (hφ_an g) convex_univ.isPreconnected (Set.mem_univ _) hev0 (Set.mem_univ v)
    have hdom_sub : U g ⊆ {q : G | h q = 0} := fun q hq ↦ by
      have h0 := hall0 ((φ g).symm ⟨q, hq⟩); simpa using h0
    exact (interior_maximal hdom_sub (hU_open g)) (hg_mem g)
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h
  · exact h
  · obtain ⟨g₀, hg₀⟩ := hne
    exact absurd (interior_subset (h ▸ Set.mem_univ g₀)) hg₀

private lemma haarProb_eq_zero_of_charts
    {G F : Type*} {d : ℕ}
    [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {h : G → F} (hh_cont : Continuous h)
    {U : G → Set G} (hU_open : ∀ g, IsOpen (U g))
    (φ : ∀ g, (Fin d → ℝ) ≃ₜ U g)
    (hφ_zero : ∀ g, ((φ g 0 : U g) : G) = g)
    {c : (Fin d → ℝ) → G} (hc_cont : Continuous c)
    (hφ_mul : ∀ g v, ((φ g v : U g) : G) = c v * g)
    (hφ_an : ∀ g, AnalyticOnNhd ℝ (fun v : Fin d → ℝ ↦ h (φ g v).1) Set.univ)
    (hint_empty : interior {g : G | h g = 0} = ∅) :
    μ {g : G | h g = 0} = 0 := by
  let B : Set (Fin d → ℝ) := Metric.ball 0 1
  let Z : Set G := {g | h g = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_singleton.preimage hh_cont).measurableSet
  have hmul_cont : Continuous fun p : (Fin d → ℝ) × G ↦ c p.1 * p.2 :=
    (hc_cont.comp continuous_fst).mul continuous_snd
  let P : Set ((Fin d → ℝ) × G) :=
    (B ×ˢ Set.univ) ∩ (fun p : (Fin d → ℝ) × G ↦ c p.1 * p.2) ⁻¹' Z
  have hP_meas : MeasurableSet P :=
    (measurableSet_ball.prod MeasurableSet.univ).inter (hZ_meas.preimage hmul_cont.measurable)
  have hvolB_pos : (0 : ENNReal) < (volume : Measure (Fin d → ℝ)) B :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hleft : ((volume : Measure (Fin d → ℝ)).prod μ) P =
      (volume : Measure (Fin d → ℝ)) B * μ Z := by
    rw [Measure.prod_apply hP_meas]
    have hfun : (fun v : Fin d → ℝ ↦ μ (Prod.mk v ⁻¹' P)) = B.indicator (fun _ ↦ μ Z) := by
      ext v
      by_cases hv : v ∈ B
      · simp only [Set.indicator_of_mem hv]
        have hslice : Prod.mk v ⁻¹' P = (fun g : G ↦ c v * g) ⁻¹' Z := by ext g; simp [P, hv]
        rw [hslice, measure_preimage_mul μ (c v) Z]
      · simp only [Set.indicator_of_notMem hv]
        have hempty : Prod.mk v ⁻¹' P = ∅ := by ext g; simp [P, hv]
        rw [hempty, measure_empty]
    rw [hfun, lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm]
  have hright : ((volume : Measure (Fin d → ℝ)).prod μ) P = 0 := by
    rw [Measure.prod_apply_symm hP_meas]
    have hslice0 : ∀ g : G, (volume : Measure (Fin d → ℝ)) ((fun v ↦ (v, g)) ⁻¹' P) = 0 := by
      intro g
      have heq_slice : (fun v ↦ (v, g)) ⁻¹' P = {v ∈ B | h (φ g v).1 = 0} := by
        ext v
        simp only [P, Z, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
          and_true, Set.mem_ofPred_eq, hφ_mul g v]
      rw [heq_slice]
      have hne_B : ∃ v ∈ B, h (φ g v).1 ≠ 0 := by
        let V : Set (U g) := φ g '' B
        have hV_amb : IsOpen (Subtype.val '' V) :=
          (hU_open g).isOpenEmbedding_subtypeVal.isOpenMap V ((φ g).isOpenMap B isOpen_ball)
        have hV_nonemp : (Subtype.val '' V).Nonempty :=
          ⟨g, φ g 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, hφ_zero g⟩
        have hnot_sub : ¬ (Subtype.val '' V ⊆ Z) := by
          intro hsub
          have hsub_int : Subtype.val '' V ⊆ interior Z := interior_maximal hsub hV_amb
          rw [hint_empty, Set.subset_empty_iff] at hsub_int
          exact hV_nonemp.ne_empty hsub_int
        obtain ⟨q, hqV, hqZ⟩ := Set.not_subset.mp hnot_sub
        rcases hqV with ⟨y, ⟨v, hvB, rfl⟩, rfl⟩
        exact ⟨v, hvB, fun hv0 ↦ hqZ hv0⟩
      exact AnalyticOnNhd.volume_setOf_eq_zero_pi
        ((hφ_an g).mono (Set.subset_univ B)) (convex_ball 0 1).isPreconnected hne_B
    simp_rw [hslice0]; simp
  exact (_root_.mul_eq_zero.mp (hleft.symm.trans hright)).resolve_left hvolB_pos.ne'

private lemma isOpen_setOf_forall_ne_zero {G ι F : Type*} [TopologicalSpace G] [Finite ι]
    [Zero F] {f : ι → G → F} (hopen : ∀ a, IsOpen {g : G | f a g ≠ 0}) :
    IsOpen {g : G | ∀ a, f a g ≠ 0} := by
  have heq : {g : G | ∀ a, f a g ≠ 0} = ⋂ a : ι, {g : G | f a g ≠ 0} := by ext g; simp
  rw [heq]
  exact isOpen_iInter_of_finite hopen

private lemma dense_setOf_ne_zero_of_interior {G F : Type*} [TopologicalSpace G] [Zero F]
    {h : G → F} (hint : interior {g : G | h g = 0} = ∅) :
    Dense {g : G | h g ≠ 0} := by
  rw [← interior_compl_eq_empty_iff_dense]
  simpa [Set.compl_ofPred] using hint

private lemma dense_setOf_forall_ne_zero {G ι F : Type*} [TopologicalSpace G] [Finite ι]
    [Zero F] {f : ι → G → F}
    (hdense : ∀ a, Dense {g : G | f a g ≠ 0}) (hopen : ∀ a, IsOpen {g : G | f a g ≠ 0}) :
    Dense {g : G | ∀ a, f a g ≠ 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, Dense {g : G | ∀ a ∈ s, f a g ≠ 0} := by
    intro s
    refine Finset.induction_on s (by simp) fun a s _ ih ↦ ?_
    have heq : {g : G | ∀ b ∈ insert a s, f b g ≠ 0} =
        {g : G | f a g ≠ 0} ∩ {g : G | ∀ b ∈ s, f b g ≠ 0} := by
      ext g; simp
    rw [heq]
    exact (hdense a).inter_of_isOpen_left ih (hopen a)
  simpa using hfin Finset.univ

private lemma haarProb_setOf_exists_eq_zero {G ι F : Type*} [MeasurableSpace G] [Finite ι]
    [Zero F] (μ : Measure G) {f : ι → G → F} (hnull : ∀ a, μ {g : G | f a g = 0} = 0) :
    μ {g : G | ∃ a, f a g = 0} = 0 := by
  have heq : {g : G | ∃ a, f a g = 0} = ⋃ a : ι, {g : G | f a g = 0} := by ext g; simp
  rw [heq]
  exact measure_iUnion_null hnull

end SharedZeroSet

/-! ### 3. Global Complex Cayley Charts on $U(n)$ -/

section ComplexCayleyChart

private lemma analyticAt_cayley_pi {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ : n → n → ℂ} (hH₀ : (Matrix.of H₀).IsHermitian) :
    AnalyticAt ℝ (fun A : n → n → ℂ ↦ fun i j ↦ Matrix.cayley (Matrix.of A) i j) H₀ := by
  have hu : IsUnit (1 + (-Complex.I) • Matrix.of H₀) := by
    rw [neg_smul, ← sub_eq_add_neg]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hH₀.isUnit_det_one_sub_I_smul
  refine (analyticAt_affineCayley_pi Complex.I (-Complex.I) hu).congr ?_
  filter_upwards with A
  simp [Matrix.cayley_def, sub_eq_add_neg]

private def hermitianSubmodule (n : Type*) : Submodule ℝ (n → n → ℂ) where
  carrier := {A | (Matrix.of A).IsHermitian}
  add_mem' ha hb := by simpa using Matrix.IsHermitian.add ha hb
  zero_mem' := by simp [Matrix.isHermitian_zero]
  smul_mem' r a ha := by
    change (Matrix.of (r • a)).IsHermitian
    ext i j
    have hij := congrFun (congrFun ha i) j
    simpa [Matrix.conjTranspose_apply, Complex.conj_ofReal] using congrArg ((r : ℂ) * ·) hij

private noncomputable def hermitianCoordEquiv (n : Type*) [Fintype n] :
    (Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ) ≃L[ℝ] hermitianSubmodule n :=
  (Module.finBasis ℝ (hermitianSubmodule n)).equivFun.symm.toContinuousLinearEquiv

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma one_add_cayley_isUnit {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsUnit (1 + Matrix.cayley A) := by
  have hmul : (1 + Matrix.cayley A) * (1 - Complex.I • A) = (2 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, hA.cayley_mul_one_sub_I_smul]
    ext i j; simp; ring
  have hdet_prod : IsUnit ((1 + Matrix.cayley A).det * (1 - Complex.I • A).det) := by
    rw [← Matrix.det_mul, hmul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp isUnit_two_mul_one
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet_prod)

private noncomputable def unitaryCayleyInv (V : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • ((1 - V) * (1 + V)⁻¹)

private lemma unitaryCayleyInv_isHermitian {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (hUV : IsUnit (1 + V)) :
    (unitaryCayleyInv V).IsHermitian := by
  rw [Matrix.IsHermitian]
  have hVsV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVVs : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hdV : IsUnit (1 + V).det := (Matrix.isUnit_iff_isUnit_det _).mp hUV
  have h1 : 1 + Vᴴ = Vᴴ * (1 + V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hVsV, add_comm]
  have h2 : 1 - Vᴴ = -(Vᴴ * (1 - V)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hVsV, neg_sub]
  have hinv : ((1 + V)ᴴ)⁻¹ = (1 + V)⁻¹ * V := Matrix.inv_eq_right_inv <| by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 + V), Matrix.mul_nonsing_inv _ hdV, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hVsV]
  have hcomm : Commute (1 - V) (1 + V) :=
    (Commute.one_left (1 + V)).sub_left ((Commute.one_right V).add_right (Commute.refl V))
  have hswap : (1 - V) * (1 + V)⁻¹ = (1 + V)⁻¹ * (1 - V) := by
    calc (1 - V) * (1 + V)⁻¹
        = (1 + V)⁻¹ * ((1 + V) * (1 - V)) * (1 + V)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdV, Matrix.one_mul]
      _ = (1 + V)⁻¹ * (1 - V) := by
            rw [hcomm.symm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hdV, Matrix.mul_one]
  calc (unitaryCayleyInv V)ᴴ
      = (-Complex.I) • (((1 + V)ᴴ)⁻¹ * (1 - V)ᴴ) := by
          simp [unitaryCayleyInv, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_nonsing_inv]
    _ = (-Complex.I) • (((1 + V)⁻¹ * V) * (-(Vᴴ * (1 - V)))) := by
          rw [hinv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h2]
    _ = Complex.I • ((1 + V)⁻¹ * (V * Vᴴ) * (1 - V)) := by
          simp only [Matrix.mul_neg, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc]
    _ = unitaryCayleyInv V := by
          rw [← Matrix.star_eq_conjTranspose, hVVs, Matrix.mul_one, ← hswap]; rfl

private lemma cayley_unitaryCayleyInv {V : Matrix n n ℂ} (hUV : IsUnit (1 + V)) :
    Matrix.cayley (unitaryCayleyInv V) = V := by
  have hdV : IsUnit (1 + V).det := (Matrix.isUnit_iff_isUnit_det _).mp hUV
  have hsmul : Complex.I • unitaryCayleyInv V = -(1 - V) * (1 + V)⁻¹ := by
    rw [unitaryCayleyInv, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.neg_mul]
  have h1 : 1 - Complex.I • unitaryCayleyInv V = (2 : ℂ) • (1 + V)⁻¹ := by
    calc 1 - Complex.I • unitaryCayleyInv V
        = (1 + V) * (1 + V)⁻¹ + (1 - V) * (1 + V)⁻¹ := by
            rw [hsmul, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_nonsing_inv _ hdV]
      _ = ((1 + V) + (1 - V)) * (1 + V)⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = (2 : ℂ) • (1 + V)⁻¹ := by
            rw [show (1 + V) + (1 - V) = (2 : ℂ) • 1 by ext i j; simp; ring,
              Matrix.smul_mul, Matrix.one_mul]
  have h2 : 1 + Complex.I • unitaryCayleyInv V = ((2 : ℂ) • V) * (1 + V)⁻¹ := by
    calc 1 + Complex.I • unitaryCayleyInv V
        = (1 + V) * (1 + V)⁻¹ - (1 - V) * (1 + V)⁻¹ := by
            rw [hsmul, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_nonsing_inv _ hdV]
      _ = ((1 + V) - (1 - V)) * (1 + V)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = ((2 : ℂ) • V) * (1 + V)⁻¹ := by
            rw [show (1 + V) - (1 - V) = (2 : ℂ) • V by ext i j; simp; ring]
  have hinv : ((2 : ℂ) • (1 + V)⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 + V) := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdV, smul_smul]; norm_num
  rw [Matrix.cayley_def, h1, h2, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdV, Matrix.mul_one]
  norm_num

private lemma unitaryCayleyInv_cayley {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    unitaryCayleyInv (Matrix.cayley A) = A := by
  have hd : IsUnit (1 - Complex.I • A).det := hA.isUnit_det_one_sub_I_smul
  have hadd : 1 + Matrix.cayley A = (2 : ℂ) • (1 - Complex.I • A)⁻¹ := by
    calc 1 + Matrix.cayley A
        = (1 - Complex.I • A) * (1 - Complex.I • A)⁻¹ +
            (1 + Complex.I • A) * (1 - Complex.I • A)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hd, Matrix.cayley_def]
      _ = ((1 - Complex.I • A) + (1 + Complex.I • A)) * (1 - Complex.I • A)⁻¹ :=
            (Matrix.add_mul _ _ _).symm
      _ = (2 : ℂ) • (1 - Complex.I • A)⁻¹ := by
            rw [show (1 - Complex.I • A) + (1 + Complex.I • A) = (2 : ℂ) • 1 by
                ext i j; simp; ring,
              Matrix.smul_mul, Matrix.one_mul]
  have hsub : 1 - Matrix.cayley A = ((-2 * Complex.I : ℂ) • A) * (1 - Complex.I • A)⁻¹ := by
    calc 1 - Matrix.cayley A
        = (1 - Complex.I • A) * (1 - Complex.I • A)⁻¹ -
            (1 + Complex.I • A) * (1 - Complex.I • A)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hd, Matrix.cayley_def]
      _ = ((1 - Complex.I • A) - (1 + Complex.I • A)) * (1 - Complex.I • A)⁻¹ :=
            (Matrix.sub_mul _ _ _).symm
      _ = ((-2 * Complex.I : ℂ) • A) * (1 - Complex.I • A)⁻¹ := by
            rw [show (1 - Complex.I • A) - (1 + Complex.I • A) = (-2 * Complex.I : ℂ) • A by
              ext i j; simp; ring]
  have hinv : ((2 : ℂ) • (1 - Complex.I • A)⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 - Complex.I • A) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hd, smul_smul]; norm_num
  rw [unitaryCayleyInv, hsub, hadd, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, smul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  rw [show Complex.I * (2 : ℂ)⁻¹ * (-2 * Complex.I) = 1 by
    calc Complex.I * (2 : ℂ)⁻¹ * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp, one_smul]

variable (n) in
private noncomputable def unitaryChartDomain₁ : Set (Matrix.unitaryGroup n ℂ) :=
  {V | IsUnit (1 + (V : Matrix n n ℂ))}

private lemma isOpen_unitaryChartDomain₁ : IsOpen (unitaryChartDomain₁ n) :=
  isOpen_isUnit_one_add (fun V : Matrix.unitaryGroup n ℂ ↦ (V : Matrix n n ℂ))
    continuous_subtype_val

private lemma one_mem_unitaryChartDomain₁ :
    (1 : Matrix.unitaryGroup n ℂ) ∈ unitaryChartDomain₁ n := by
  simp only [unitaryChartDomain₁, Set.mem_ofPred_eq, Submonoid.coe_one]
  rw [show (1 + (1 : Matrix n n ℂ)) = (2 : ℂ) • 1 by ext i j; simp; ring]
  exact isUnit_two_mul_one

variable (n) in
private noncomputable def unitaryCayleyChart₁ :
    (Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ) ≃ₜ unitaryChartDomain₁ n where
  toFun v :=
    let H := Matrix.of ((hermitianCoordEquiv n v : hermitianSubmodule n) : n → n → ℂ)
    have hH : H.IsHermitian := (hermitianCoordEquiv n v).2
    ⟨⟨Matrix.cayley H, hH.cayley_mem_unitaryGroup⟩, one_add_cayley_isUnit hH⟩
  invFun V :=
    (hermitianCoordEquiv n).symm
      ⟨Matrix.of.symm (unitaryCayleyInv (V.1 : Matrix n n ℂ)),
        unitaryCayleyInv_isHermitian V.1.2 V.2⟩
  left_inv v := by
    change (hermitianCoordEquiv n).symm
      ⟨Matrix.of.symm (unitaryCayleyInv (Matrix.cayley
        (Matrix.of (hermitianCoordEquiv n v : n → n → ℂ)))), _⟩ = v
    simp_rw [unitaryCayleyInv_cayley (hermitianCoordEquiv n v).2]
    exact (hermitianCoordEquiv n).symm_apply_apply v
  right_inv V := by
    apply Subtype.ext
    apply Subtype.ext
    have hof (M : Matrix n n ℂ) : Matrix.of M.row = M := rfl
    simpa [hof] using cayley_unitaryCayleyInv V.2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hlin : Continuous fun v : Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ ↦
        Matrix.of ((hermitianCoordEquiv n v : hermitianSubmodule n) : n → n → ℂ) :=
      Continuous.matrixOf (continuous_subtype_val.comp (hermitianCoordEquiv n).continuous)
    have hinv : Continuous fun v ↦
        (1 - Complex.I • Matrix.of
          ((hermitianCoordEquiv n v : hermitianSubmodule n) : n → n → ℂ))⁻¹ :=
      continuousOn_inv_of_isUnit.comp_continuous
        (continuous_const.sub ((continuous_const (y := Complex.I)).smul hlin))
        fun v ↦ isUnit_iff_ne_zero.mpr (hermitianCoordEquiv n v).2.isUnit_det_one_sub_I_smul.ne_zero
    have hplus : Continuous fun v ↦
        1 + Complex.I • Matrix.of
          ((hermitianCoordEquiv n v : hermitianSubmodule n) : n → n → ℂ) :=
      continuous_const.add ((continuous_const (y := Complex.I)).smul hlin)
    simpa only [Matrix.cayley_def] using hplus.matrix_mul hinv
  continuous_invFun := by
    refine (hermitianCoordEquiv n).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    change Continuous fun V : unitaryChartDomain₁ n ↦ unitaryCayleyInv (V.1 : Matrix n n ℂ)
    have hV : Continuous fun V : unitaryChartDomain₁ n ↦ (V.1 : Matrix n n ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hinv : Continuous fun V : unitaryChartDomain₁ n ↦ (1 + (V.1 : Matrix n n ℂ))⁻¹ :=
      continuousOn_inv_of_isUnit.comp_continuous (continuous_const.add hV)
        fun V ↦ isUnit_iff_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp V.2).ne_zero
    exact (continuous_const (y := Complex.I)).smul ((continuous_const.sub hV).matrix_mul hinv)

private lemma mulRightCLM_unitary (g U : Matrix.unitaryGroup n ℂ) :
    mulRightCLM (g : Matrix n n ℂ) ⇑U = ⇑(U * g) := by
  ext i j; rfl

private lemma analyticOnNhd_unitaryChart₁_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (n → n → ℂ) → F} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ
      (fun v : Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ ↦
        f ⇑(unitaryCayleyChart₁ n v : Matrix.unitaryGroup n ℂ)) Set.univ := by
  intro v _
  let eCoord := hermitianCoordEquiv n
  let linIn : (Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ) →L[ℝ] (n → n → ℂ) :=
    (hermitianSubmodule n).subtypeL.comp eCoord.toContinuousLinearMap
  have hcayley : AnalyticAt ℝ
      (fun w ↦ fun i j ↦ Matrix.cayley (Matrix.of (linIn w)) i j) v :=
    AnalyticAt.comp (g := fun A ↦ fun i j ↦ Matrix.cayley (Matrix.of A) i j) (f := linIn)
      (analyticAt_cayley_pi (eCoord v).2) (linIn.analyticAt (𝕜 := ℝ) v)
  exact ((hf _ (Set.mem_univ _)).comp hcayley).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma analyticOnNhd_unitaryChart_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (n → n → ℂ) → F} (hf : AnalyticOnNhd ℝ f Set.univ) (g : Matrix.unitaryGroup n ℂ) :
    AnalyticOnNhd ℝ
      (fun v : Fin (Module.finrank ℝ (hermitianSubmodule n)) → ℝ ↦
        f ⇑(rightMulChartHomeomorph (unitaryCayleyChart₁ n) g v : Matrix.unitaryGroup n ℂ))
      Set.univ := by
  let fg : (n → n → ℂ) → F := fun A ↦ f (mulRightCLM (g : Matrix n n ℂ) A)
  have hfg : AnalyticOnNhd ℝ fg Set.univ := fun A _ ↦
    (hf _ (Set.mem_univ _)).comp ((mulRightCLM (g : Matrix n n ℂ)).analyticAt (𝕜 := ℝ) A)
  have heq :
      (fun v ↦ f ⇑(rightMulChartHomeomorph (unitaryCayleyChart₁ n) g v :
        Matrix.unitaryGroup n ℂ)) =
      fun v ↦ fg ⇑(unitaryCayleyChart₁ n v : Matrix.unitaryGroup n ℂ) :=
    funext fun v ↦ congrArg f (mulRightCLM_unitary g (unitaryCayleyChart₁ n v).1).symm
  rw [heq]
  exact analyticOnNhd_unitaryChart₁_comp hfg

end ComplexCayleyChart

/-! ### 4. Complex Unitary Group Zero-Set Theorems -/

namespace UnitaryGroup

section GeneralUnitaryZeroSet

variable {n F : Type*} [Fintype n] [DecidableEq n]

/-- If `f : (n → n → ℂ) → F` is continuous, then its non-vanishing locus in `U(n)` is open. -/
theorem isOpen_setOf_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {f : (n → n → ℂ) → F} (hf : Continuous f) :
    IsOpen {U : Matrix.unitaryGroup n ℂ | f ⇑U ≠ 0} :=
  isOpen_compl_singleton.preimage (hf.comp continuous_subtype_val)

/-- Finite-family openness for simultaneous non-vanishing of continuous matrix-entry maps on
`U(n)`. -/
theorem isOpen_setOf_forall_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {ι : Type*} [Finite ι] {f : ι → (n → n → ℂ) → F} (hf : ∀ a, Continuous (f a)) :
    IsOpen {U : Matrix.unitaryGroup n ℂ | ∀ a, f a ⇑U ≠ 0} :=
  PaperLib.Matrix.isOpen_setOf_forall_ne_zero fun a ↦ isOpen_setOf_ne_zero (hf a)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : (n → n → ℂ) → F` is real-analytic everywhere and does not vanish identically on
`Matrix.unitaryGroup n ℂ`, then its zero set inside `U(n)` has empty interior. -/
theorem interior_setOf_eq_zero_eq_empty {f : (n → n → ℂ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ U₀ : Matrix.unitaryGroup n ℂ, f ⇑U₀ ≠ 0) :
    interior {U : Matrix.unitaryGroup n ℂ | f ⇑U = 0} = ∅ :=
  interior_eq_empty_of_charts
    (isOpen_rightMulChartDomain isOpen_unitaryChartDomain₁)
    (mem_rightMulChartDomain_self one_mem_unitaryChartDomain₁)
    (rightMulChartHomeomorph (unitaryCayleyChart₁ n))
    (analyticOnNhd_unitaryChart_comp hf) hne

/-- If `f : (n → n → ℂ) → F` is real-analytic everywhere and does not vanish identically on
`Matrix.unitaryGroup n ℂ`, then `{U : Matrix.unitaryGroup n ℂ | f ⇑U ≠ 0}` is dense in `U(n)`. -/
theorem dense_setOf_ne_zero {f : (n → n → ℂ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ U₀ : Matrix.unitaryGroup n ℂ, f ⇑U₀ ≠ 0) :
    Dense {U : Matrix.unitaryGroup n ℂ | f ⇑U ≠ 0} :=
  dense_setOf_ne_zero_of_interior (interior_setOf_eq_zero_eq_empty hf hne)

/-- **Haar-null zero-set theorem on $U(n)$**: if `f : (n → n → ℂ) → F` is real-analytic everywhere
and does not vanish at some `U₀ : Matrix.unitaryGroup n ℂ`, then its zero set inside `U(n)` has
normalized Haar measure zero. -/
theorem haarProb_setOf_eq_zero
    {f : (n → n → ℂ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ U₀ : Matrix.unitaryGroup n ℂ, f ⇑U₀ ≠ 0) :
    TauCeti.haarProb (Matrix.unitaryGroup n ℂ) {U : Matrix.unitaryGroup n ℂ | f ⇑U = 0} = 0 :=
  haarProb_eq_zero_of_charts (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))
    (hf.continuousOn.comp_continuous continuous_subtype_val fun _ ↦ Set.mem_univ _)
    (isOpen_rightMulChartDomain isOpen_unitaryChartDomain₁)
    (rightMulChartHomeomorph (unitaryCayleyChart₁ n))
    (fun g ↦ by apply Subtype.ext; simp [rightMulChartHomeomorph, unitaryCayleyChart₁])
    (continuous_subtype_val.comp (unitaryCayleyChart₁ n).continuous)
    (fun _ _ ↦ rfl)
    (analyticOnNhd_unitaryChart_comp hf)
    (interior_setOf_eq_zero_eq_empty hf hne)

/-- Finite-family density for simultaneous non-vanishing of real-analytic maps on `U(n)`. -/
theorem dense_setOf_forall_ne_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℂ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a, ∃ U₀ : Matrix.unitaryGroup n ℂ, f a ⇑U₀ ≠ 0) :
    Dense {U : Matrix.unitaryGroup n ℂ | ∀ a, f a ⇑U ≠ 0} :=
  PaperLib.Matrix.dense_setOf_forall_ne_zero
    (fun a ↦ dense_setOf_ne_zero (hf a) (hne a))
    (fun a ↦ isOpen_setOf_ne_zero (continuousOn_univ.mp (hf a).continuousOn))

/-- Finite-family full Haar measure for simultaneous non-vanishing of real-analytic maps on
`U(n)`. -/
theorem haarProb_setOf_exists_eq_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℂ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a, ∃ U₀ : Matrix.unitaryGroup n ℂ, f a ⇑U₀ ≠ 0) :
    TauCeti.haarProb (Matrix.unitaryGroup n ℂ)
        {U : Matrix.unitaryGroup n ℂ | ∃ a, f a ⇑U = 0} = 0 :=
  PaperLib.Matrix.haarProb_setOf_exists_eq_zero
    (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))
    fun a ↦ haarProb_setOf_eq_zero (hf a) (hne a)

end GeneralUnitaryZeroSet

end UnitaryGroup

/-! ### 5. Real Cayley Charts on $\mathrm{SO}(n)$ and $O(n)$ -/

section RealCayleyChart

private def skewAdjointSubmodule (n : Type*) : Submodule ℝ (n → n → ℝ) where
  carrier := {A | Matrix.of A ∈ skewAdjoint (Matrix n n ℝ)}
  add_mem' ha hb := by change Matrix.of (_ + _) ∈ skewAdjoint (Matrix n n ℝ); exact add_mem ha hb
  zero_mem' := by change Matrix.of (0 : n → n → ℝ) ∈ skewAdjoint (Matrix n n ℝ); exact zero_mem _
  smul_mem' r a ha := by
    change Matrix.of (r • a) ∈ skewAdjoint (Matrix n n ℝ)
    change Matrix.of a ∈ skewAdjoint (Matrix n n ℝ) at ha
    rw [Matrix.mem_skewAdjoint_matrix_iff] at ha ⊢
    change (r • Matrix.of a)ᵀ = -(r • Matrix.of a)
    rw [Matrix.transpose_smul, ha, smul_neg]

private lemma mem_skewAdjoint_of_mem_skewSubmodule {n : Type*} (a : skewAdjointSubmodule n) :
    Matrix.of (a : n → n → ℝ) ∈ skewAdjoint (Matrix n n ℝ) :=
  a.2

private noncomputable def skewCoordEquiv (n : Type*) [Fintype n] :
    (Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ) ≃L[ℝ] skewAdjointSubmodule n :=
  (Module.finBasis ℝ (skewAdjointSubmodule n)).equivFun.symm.toContinuousLinearEquiv

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma analyticAt_orthCayley_pi {A₀ : n → n → ℝ}
    (hA₀ : Matrix.of A₀ ∈ skewAdjoint (Matrix n n ℝ)) :
    AnalyticAt ℝ (fun A : n → n → ℝ ↦ fun i j ↦ Matrix.orthCayley (Matrix.of A) i j) A₀ := by
  have hu : IsUnit (1 + (1 : ℝ) • Matrix.of A₀) := by
    simpa using Matrix.isUnit_one_add_of_mem_skewAdjoint hA₀
  refine (analyticAt_affineCayley_pi (-1 : ℝ) 1 hu).congr ?_
  filter_upwards with A
  simp [Matrix.orthCayley_def, sub_eq_add_neg]

variable (n) in
private noncomputable def soChartDomain₁ : Set (Matrix.specialOrthogonalGroup n ℝ) :=
  {V | IsUnit (1 + (V : Matrix n n ℝ))}

private lemma isOpen_soChartDomain₁ : IsOpen (soChartDomain₁ n) :=
  isOpen_isUnit_one_add (fun V : Matrix.specialOrthogonalGroup n ℝ ↦ (V : Matrix n n ℝ))
    continuous_subtype_val

private lemma one_mem_soChartDomain₁ :
    (1 : Matrix.specialOrthogonalGroup n ℝ) ∈ soChartDomain₁ n := by
  simp only [soChartDomain₁, Set.mem_ofPred_eq, Submonoid.coe_one]
  rw [show (1 + (1 : Matrix n n ℝ)) = (2 : ℝ) • 1 by ext i j; simp; ring]
  exact isUnit_two_mul_one

variable (n) in
private noncomputable def soCayleyChart₁ :
    (Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ) ≃ₜ soChartDomain₁ n where
  toFun v :=
    let A := Matrix.of ((skewCoordEquiv n v : skewAdjointSubmodule n) : n → n → ℝ)
    have hA : A ∈ skewAdjoint (Matrix n n ℝ) := mem_skewAdjoint_of_mem_skewSubmodule _
    ⟨⟨Matrix.orthCayley A, Matrix.orthCayley_mem_specialOrthogonalGroup hA⟩,
      Matrix.isUnit_one_add_orthCayley (Matrix.isUnit_one_add_of_mem_skewAdjoint hA)⟩
  invFun V :=
    (skewCoordEquiv n).symm
      ⟨Matrix.of.symm (Matrix.orthCayleyInv (V.1 : Matrix n n ℝ)),
        Matrix.orthCayleyInv_mem_skewAdjoint
          (Matrix.mem_specialOrthogonalGroup_iff.mp V.1.2).1 V.2⟩
  left_inv v := by
    change (skewCoordEquiv n).symm
      ⟨Matrix.of.symm (Matrix.orthCayleyInv (Matrix.orthCayley
        (Matrix.of (skewCoordEquiv n v : n → n → ℝ)))), _⟩ = v
    simp_rw [Matrix.orthCayleyInv_orthCayley
      (Matrix.isUnit_one_add_of_mem_skewAdjoint (mem_skewAdjoint_of_mem_skewSubmodule _))]
    exact (skewCoordEquiv n).symm_apply_apply v
  right_inv V := by
    apply Subtype.ext
    apply Subtype.ext
    have hof (M : Matrix n n ℝ) : Matrix.of M.row = M := Matrix.ext fun _ _ ↦ rfl
    simpa [hof] using Matrix.orthCayley_orthCayleyInv V.2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hlin : Continuous fun v : Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ ↦
        Matrix.of ((skewCoordEquiv n v : skewAdjointSubmodule n) : n → n → ℝ) :=
      Continuous.matrixOf (continuous_subtype_val.comp (skewCoordEquiv n).continuous)
    have hinv : Continuous fun v ↦
        (1 + Matrix.of ((skewCoordEquiv n v : skewAdjointSubmodule n) : n → n → ℝ))⁻¹ :=
      continuousOn_inv_of_isUnit.comp_continuous (continuous_const.add hlin) fun v ↦
        isUnit_iff_ne_zero.mpr
          (Matrix.det_one_add_ne_zero_of_mem_skewAdjoint (mem_skewAdjoint_of_mem_skewSubmodule _))
    have hsub : Continuous fun v ↦
        1 - Matrix.of ((skewCoordEquiv n v : skewAdjointSubmodule n) : n → n → ℝ) :=
      continuous_const.sub hlin
    simpa only [Matrix.orthCayley_def] using hsub.matrix_mul hinv
  continuous_invFun := by
    refine (skewCoordEquiv n).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    change Continuous fun V : soChartDomain₁ n ↦ Matrix.orthCayleyInv (V.1 : Matrix n n ℝ)
    have hV : Continuous fun V : soChartDomain₁ n ↦ (V.1 : Matrix n n ℝ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hinv : Continuous fun V : soChartDomain₁ n ↦ (1 + (V.1 : Matrix n n ℝ))⁻¹ :=
      continuousOn_inv_of_isUnit.comp_continuous (continuous_const.add hV)
        fun V ↦ isUnit_iff_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp V.2).ne_zero
    have hsub : Continuous fun V : soChartDomain₁ n ↦ 1 - (V.1 : Matrix n n ℝ) :=
      continuous_const.sub hV
    simpa only [Matrix.orthCayleyInv_def] using hsub.matrix_mul hinv

private lemma mulRightCLM_so (g S : Matrix.specialOrthogonalGroup n ℝ) :
    mulRightCLM (g : Matrix n n ℝ) (Matrix.of.symm (S : Matrix n n ℝ)) =
      Matrix.of.symm ((S * g : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) := by
  ext i j; rfl

private lemma analyticOnNhd_soChart₁_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ
      (fun v : Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ ↦
        f (Matrix.of.symm ((soCayleyChart₁ n v : Matrix.specialOrthogonalGroup n ℝ) :
          Matrix n n ℝ))) Set.univ := by
  intro v _
  let eCoord := skewCoordEquiv n
  let linIn : (Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ) →L[ℝ] (n → n → ℝ) :=
    (skewAdjointSubmodule n).subtypeL.comp eCoord.toContinuousLinearMap
  have hcayley : AnalyticAt ℝ
      (fun w ↦ fun i j ↦ Matrix.orthCayley (Matrix.of (linIn w)) i j) v :=
    AnalyticAt.comp (g := fun A ↦ fun i j ↦ Matrix.orthCayley (Matrix.of A) i j) (f := linIn)
      (analyticAt_orthCayley_pi (mem_skewAdjoint_of_mem_skewSubmodule (eCoord v)))
      (linIn.analyticAt (𝕜 := ℝ) v)
  exact ((hf _ (Set.mem_univ _)).comp hcayley).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma analyticOnNhd_soChart_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (g : Matrix.specialOrthogonalGroup n ℝ) :
    AnalyticOnNhd ℝ
      (fun v : Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ ↦
        f (Matrix.of.symm ((rightMulChartHomeomorph (soCayleyChart₁ n) g v :
          Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ))) Set.univ := by
  let fg : (n → n → ℝ) → F := fun A ↦ f (mulRightCLM (g : Matrix n n ℝ) A)
  have hfg : AnalyticOnNhd ℝ fg Set.univ := fun A _ ↦
    (hf _ (Set.mem_univ _)).comp ((mulRightCLM (g : Matrix n n ℝ)).analyticAt (𝕜 := ℝ) A)
  have heq :
      (fun v ↦ f (Matrix.of.symm ((rightMulChartHomeomorph (soCayleyChart₁ n) g v :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ))) =
      fun v ↦ fg (Matrix.of.symm ((soCayleyChart₁ n v :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ)) :=
    funext fun v ↦ congrArg f (mulRightCLM_so g (soCayleyChart₁ n v).1).symm
  rw [heq]
  exact analyticOnNhd_soChart₁_comp hfg

private def toOrth (S : Matrix.specialOrthogonalGroup n ℝ) : Matrix.orthogonalGroup n ℝ :=
  ⟨(S : Matrix n n ℝ), (Matrix.mem_specialOrthogonalGroup_iff.mp S.2).1⟩

private def toSO {Q : Matrix.orthogonalGroup n ℝ} (hdet : (Q : Matrix n n ℝ).det = 1) :
    Matrix.specialOrthogonalGroup n ℝ :=
  ⟨(Q : Matrix n n ℝ), Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Q.2, hdet⟩⟩

private lemma det_inv_mul_eq_one_of_det_eq {Q C : Matrix.orthogonalGroup n ℝ}
    (hdet : (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det) :
    ((Q * C⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).det = 1 := by
  have hCC : ((C : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *
      ((C⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel C)
  have hdet_mul := congrArg Matrix.det hCC
  rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
  change ((Q : Matrix n n ℝ) * ((C⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ)).det = 1
  rw [Matrix.det_mul, hdet]
  exact hdet_mul

private lemma orth_det_eq_iff_dist_lt_one (W g : Matrix.orthogonalGroup n ℝ) :
    |(W : Matrix n n ℝ).det - (g : Matrix n n ℝ).det| < 1 ↔
      (W : Matrix n n ℝ).det = (g : Matrix n n ℝ).det := by
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup W.2 with hW | hW <;>
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup g.2 with hg | hg <;>
    simp [hW, hg] <;> norm_num

variable (n) in
private noncomputable def orthChartDomain₁ : Set (Matrix.orthogonalGroup n ℝ) :=
  {V | (V : Matrix n n ℝ).det = 1 ∧ IsUnit (1 + (V : Matrix n n ℝ))}

private lemma isOpen_orthChartDomain₁ : IsOpen (orthChartDomain₁ n) := by
  have hdet_open : IsOpen {V : Matrix.orthogonalGroup n ℝ | (V : Matrix n n ℝ).det = 1} := by
    have heq : {V : Matrix.orthogonalGroup n ℝ | (V : Matrix n n ℝ).det = 1} =
        (fun V : Matrix.orthogonalGroup n ℝ ↦ (V : Matrix n n ℝ).det) ⁻¹' Metric.ball 1 1 := by
      ext V
      simpa [Metric.mem_ball, Real.dist_eq] using (orth_det_eq_iff_dist_lt_one V 1).symm
    rw [heq]
    exact Metric.isOpen_ball.preimage (Continuous.matrix_det continuous_subtype_val)
  exact hdet_open.inter
    (isOpen_isUnit_one_add (fun V : Matrix.orthogonalGroup n ℝ ↦ (V : Matrix n n ℝ))
      continuous_subtype_val)

private lemma one_mem_orthChartDomain₁ :
    (1 : Matrix.orthogonalGroup n ℝ) ∈ orthChartDomain₁ n := by
  refine ⟨by simp, ?_⟩
  simp only [Submonoid.coe_one]
  rw [show (1 + (1 : Matrix n n ℝ)) = (2 : ℝ) • 1 by ext i j; simp; ring]
  exact isUnit_two_mul_one

variable (n) in
private noncomputable def orthChartEquivSo₁ : soChartDomain₁ n ≃ₜ orthChartDomain₁ n where
  toFun V := ⟨toOrth V.1, (Matrix.mem_specialOrthogonalGroup_iff.mp V.1.2).2, V.2⟩
  invFun W := ⟨toSO W.2.1, W.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

variable (n) in
private noncomputable def orthCayleyChart₁ :
    (Fin (Module.finrank ℝ (skewAdjointSubmodule n)) → ℝ) ≃ₜ orthChartDomain₁ n :=
  (soCayleyChart₁ n).trans (orthChartEquivSo₁ n)

private lemma mulRightCLM_orth (g : Matrix.orthogonalGroup n ℝ)
    (S : Matrix.specialOrthogonalGroup n ℝ) :
    mulRightCLM (g : Matrix n n ℝ) (Matrix.of.symm (S : Matrix n n ℝ)) =
      ⇑(toOrth S * g) := by
  ext i j; rfl

end RealCayleyChart

/-! ### 6. Real-Analytic Zero Sets on $\mathrm{SO}(n)$ and Componentwise on $O(n)$ -/

namespace SpecialOrthogonalGroup

section SpecialOrthogonalZeroSet

variable {n F : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_soVal :
    Continuous fun S : Matrix.specialOrthogonalGroup n ℝ ↦ Matrix.of.symm (S : Matrix n n ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.matrix_elem continuous_subtype_val i j

/-- If `f : (n → n → ℝ) → F` is continuous, its non-vanishing locus in $\mathrm{SO}(n)$ is open.
-/
theorem isOpen_setOf_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {f : (n → n → ℝ) → F} (hf : Continuous f) :
    IsOpen {S : Matrix.specialOrthogonalGroup n ℝ | f (Matrix.of.symm (S : Matrix n n ℝ)) ≠ 0} :=
  isOpen_compl_singleton.preimage (hf.comp continuous_soVal)

/-- Finite-family openness for simultaneous non-vanishing on $\mathrm{SO}(n)$. -/
theorem isOpen_setOf_forall_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {ι : Type*} [Finite ι] {f : ι → (n → n → ℝ) → F} (hf : ∀ a, Continuous (f a)) :
    IsOpen {S : Matrix.specialOrthogonalGroup n ℝ |
      ∀ a, f a (Matrix.of.symm (S : Matrix n n ℝ)) ≠ 0} :=
  PaperLib.Matrix.isOpen_setOf_forall_ne_zero fun a ↦ isOpen_setOf_ne_zero (hf a)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : (n → n → ℝ) → F` is real-analytic everywhere and does not vanish identically on
$\mathrm{SO}(n)$, its zero set inside $\mathrm{SO}(n)$ has empty interior. -/
theorem interior_setOf_eq_zero_eq_empty {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ S₀ : Matrix.specialOrthogonalGroup n ℝ,
      f (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0) :
    interior {S : Matrix.specialOrthogonalGroup n ℝ |
      f (Matrix.of.symm (S : Matrix n n ℝ)) = 0} = ∅ :=
  interior_eq_empty_of_charts
    (isOpen_rightMulChartDomain isOpen_soChartDomain₁)
    (mem_rightMulChartDomain_self one_mem_soChartDomain₁)
    (rightMulChartHomeomorph (soCayleyChart₁ n))
    (analyticOnNhd_soChart_comp hf) hne

/-- Non-vanishing locus of a non-identically-zero real-analytic map on $\mathrm{SO}(n)$ is dense.
-/
theorem dense_setOf_ne_zero {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ S₀ : Matrix.specialOrthogonalGroup n ℝ,
      f (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0) :
    Dense {S : Matrix.specialOrthogonalGroup n ℝ | f (Matrix.of.symm (S : Matrix n n ℝ)) ≠ 0} :=
  dense_setOf_ne_zero_of_interior (interior_setOf_eq_zero_eq_empty hf hne)

/-- **Haar-null zero-set theorem on $\mathrm{SO}(n)$**. -/
theorem haarProb_setOf_eq_zero
    {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ S₀ : Matrix.specialOrthogonalGroup n ℝ,
      f (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0) :
    TauCeti.haarProb (Matrix.specialOrthogonalGroup n ℝ)
        {S : Matrix.specialOrthogonalGroup n ℝ |
          f (Matrix.of.symm (S : Matrix n n ℝ)) = 0} = 0 :=
  haarProb_eq_zero_of_charts (TauCeti.haarProb (Matrix.specialOrthogonalGroup n ℝ))
    (hf.continuousOn.comp_continuous continuous_soVal fun _ ↦ Set.mem_univ _)
    (isOpen_rightMulChartDomain isOpen_soChartDomain₁)
    (rightMulChartHomeomorph (soCayleyChart₁ n))
    (fun g ↦ by apply Subtype.ext; simp [rightMulChartHomeomorph, soCayleyChart₁])
    (continuous_subtype_val.comp (soCayleyChart₁ n).continuous)
    (fun _ _ ↦ rfl)
    (analyticOnNhd_soChart_comp hf)
    (interior_setOf_eq_zero_eq_empty hf hne)

/-- Finite-family density for simultaneous non-vanishing of real-analytic maps on $\mathrm{SO}(n)$.
-/
theorem dense_setOf_forall_ne_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℝ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a, ∃ S₀ : Matrix.specialOrthogonalGroup n ℝ,
      f a (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0) :
    Dense {S : Matrix.specialOrthogonalGroup n ℝ |
      ∀ a, f a (Matrix.of.symm (S : Matrix n n ℝ)) ≠ 0} :=
  PaperLib.Matrix.dense_setOf_forall_ne_zero
    (fun a ↦ dense_setOf_ne_zero (hf a) (hne a))
    (fun a ↦ isOpen_setOf_ne_zero (continuousOn_univ.mp (hf a).continuousOn))

/-- Finite-family full Haar measure for simultaneous non-vanishing of real-analytic maps on
$\mathrm{SO}(n)$. -/
theorem haarProb_setOf_exists_eq_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℝ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a, ∃ S₀ : Matrix.specialOrthogonalGroup n ℝ,
      f a (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0) :
    TauCeti.haarProb (Matrix.specialOrthogonalGroup n ℝ)
        {S : Matrix.specialOrthogonalGroup n ℝ |
          ∃ a, f a (Matrix.of.symm (S : Matrix n n ℝ)) = 0} = 0 :=
  PaperLib.Matrix.haarProb_setOf_exists_eq_zero
    (TauCeti.haarProb (Matrix.specialOrthogonalGroup n ℝ))
    fun a ↦ haarProb_setOf_eq_zero (hf a) (hne a)

end SpecialOrthogonalZeroSet

end SpecialOrthogonalGroup

namespace OrthogonalGroup

section OrthogonalZeroSet

variable {n F : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_orthVal :
    Continuous fun Q : Matrix.orthogonalGroup n ℝ ↦ (⇑Q : n → n → ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.matrix_elem continuous_subtype_val i j

/-- If `f : (n → n → ℝ) → F` is continuous, its non-vanishing locus in $O(n)$ is open. -/
theorem isOpen_setOf_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {f : (n → n → ℝ) → F} (hf : Continuous f) :
    IsOpen {Q : Matrix.orthogonalGroup n ℝ | f ⇑Q ≠ 0} :=
  isOpen_compl_singleton.preimage (hf.comp continuous_orthVal)

/-- Finite-family openness for simultaneous non-vanishing on $O(n)$. -/
theorem isOpen_setOf_forall_ne_zero [TopologicalSpace F] [T1Space F] [Zero F]
    {ι : Type*} [Finite ι] {f : ι → (n → n → ℝ) → F} (hf : ∀ a, Continuous (f a)) :
    IsOpen {Q : Matrix.orthogonalGroup n ℝ | ∀ a, f a ⇑Q ≠ 0} :=
  PaperLib.Matrix.isOpen_setOf_forall_ne_zero fun a ↦ isOpen_setOf_ne_zero (hf a)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : (n → n → ℝ) → F` is real-analytic everywhere and fails to vanish identically on both
determinant components of $O(n)$, its zero set inside $O(n)$ has empty interior. -/
theorem interior_setOf_eq_zero_eq_empty {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∀ C : Matrix.orthogonalGroup n ℝ,
      ∃ Q : Matrix.orthogonalGroup n ℝ,
        (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧ f ⇑Q ≠ 0) :
    interior {Q : Matrix.orthogonalGroup n ℝ | f ⇑Q = 0} = ∅ := by
  by_contra hne_int
  obtain ⟨C, hC⟩ := Set.nonempty_iff_ne_empty.mpr hne_int
  let fC : (n → n → ℝ) → F := fun A ↦ f (mulRightCLM (C : Matrix n n ℝ) A)
  have hfC : AnalyticOnNhd ℝ fC Set.univ := fun A _ ↦
    (hf _ (Set.mem_univ _)).comp ((mulRightCLM (C : Matrix n n ℝ)).analyticAt (𝕜 := ℝ) A)
  obtain ⟨Q₀, hdet, hQ₀⟩ := hne C
  let S₀ : Matrix.specialOrthogonalGroup n ℝ := toSO (det_inv_mul_eq_one_of_det_eq hdet)
  have hS₀ : fC (Matrix.of.symm (S₀ : Matrix n n ℝ)) ≠ 0 := by
    have hmul : (S₀ : Matrix n n ℝ) * (C : Matrix n n ℝ) = (Q₀ : Matrix n n ℝ) :=
      congrArg Subtype.val (inv_mul_cancel_right Q₀ C)
    have heq : mulRightCLM (C : Matrix n n ℝ) (Matrix.of.symm (S₀ : Matrix n n ℝ)) = ⇑Q₀ := by
      ext i j; exact congrFun (congrFun hmul i) j
    change f (mulRightCLM (C : Matrix n n ℝ) (Matrix.of.symm (S₀ : Matrix n n ℝ))) ≠ 0
    rwa [heq]
  let mulRight : Matrix.specialOrthogonalGroup n ℝ → Matrix.orthogonalGroup n ℝ :=
    fun S ↦ toOrth S * C
  have hmul_cont : Continuous mulRight := (continuous_subtype_val.subtype_mk _).mul continuous_const
  let U : Set (Matrix.specialOrthogonalGroup n ℝ) :=
    mulRight ⁻¹' interior {Q : Matrix.orthogonalGroup n ℝ | f ⇑Q = 0}
  have h1_mem : (1 : Matrix.specialOrthogonalGroup n ℝ) ∈ U := by
    have hmul1 : mulRight 1 = C := by apply Subtype.ext; simp [mulRight, toOrth]
    simpa [U, hmul1] using hC
  have hU_sub : U ⊆
      {S : Matrix.specialOrthogonalGroup n ℝ | fC (Matrix.of.symm (S : Matrix n n ℝ)) = 0} :=
    fun S hS ↦ (interior_subset hS : f ⇑(mulRight S) = 0)
  have h1_int : (1 : Matrix.specialOrthogonalGroup n ℝ) ∈
      interior {S : Matrix.specialOrthogonalGroup n ℝ |
        fC (Matrix.of.symm (S : Matrix n n ℝ)) = 0} :=
    (interior_maximal hU_sub (isOpen_interior.preimage hmul_cont)) h1_mem
  rw [SpecialOrthogonalGroup.interior_setOf_eq_zero_eq_empty hfC ⟨S₀, hS₀⟩] at h1_int
  exact Set.notMem_empty _ h1_int

/-- Non-vanishing locus on $O(n)$ is dense whenever `f` does not vanish identically on either
determinant component of $O(n)$. -/
theorem dense_setOf_ne_zero {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∀ C : Matrix.orthogonalGroup n ℝ,
      ∃ Q : Matrix.orthogonalGroup n ℝ,
        (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧ f ⇑Q ≠ 0) :
    Dense {Q : Matrix.orthogonalGroup n ℝ | f ⇑Q ≠ 0} :=
  dense_setOf_ne_zero_of_interior (interior_setOf_eq_zero_eq_empty hf hne)

/-- **Componentwise Haar-null zero-set theorem on $O(n)$**. -/
theorem haarProb_setOf_eq_zero
    {f : (n → n → ℝ) → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∀ C : Matrix.orthogonalGroup n ℝ,
      ∃ Q : Matrix.orthogonalGroup n ℝ,
        (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧ f ⇑Q ≠ 0) :
    TauCeti.haarProb (Matrix.orthogonalGroup n ℝ)
        {Q : Matrix.orthogonalGroup n ℝ | f ⇑Q = 0} = 0 :=
  haarProb_eq_zero_of_charts (TauCeti.haarProb (Matrix.orthogonalGroup n ℝ))
    (hf.continuousOn.comp_continuous continuous_orthVal fun _ ↦ Set.mem_univ _)
    (isOpen_rightMulChartDomain isOpen_orthChartDomain₁)
    (rightMulChartHomeomorph (orthCayleyChart₁ n))
    (fun g ↦ by
      apply Subtype.ext
      simp [rightMulChartHomeomorph, orthCayleyChart₁, orthChartEquivSo₁, soCayleyChart₁, toOrth])
    (continuous_subtype_val.comp (orthCayleyChart₁ n).continuous)
    (fun _ _ ↦ rfl)
    (fun g ↦ by
      let fg : (n → n → ℝ) → F := fun A ↦ f (mulRightCLM (g : Matrix n n ℝ) A)
      have hfg : AnalyticOnNhd ℝ fg Set.univ := fun A _ ↦
        (hf _ (Set.mem_univ _)).comp ((mulRightCLM (g : Matrix n n ℝ)).analyticAt (𝕜 := ℝ) A)
      have heq :
          (fun v ↦ f ⇑(rightMulChartHomeomorph (orthCayleyChart₁ n) g v :
            Matrix.orthogonalGroup n ℝ)) =
          fun v ↦ fg (Matrix.of.symm ((soCayleyChart₁ n v :
            Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ)) :=
        funext fun v ↦ congrArg f (mulRightCLM_orth g (soCayleyChart₁ n v).1).symm
      rw [heq]
      exact analyticOnNhd_soChart₁_comp hfg)
    (interior_setOf_eq_zero_eq_empty hf hne)

/-- Finite-family density for simultaneous non-vanishing of real-analytic maps on $O(n)$. -/
theorem dense_setOf_forall_ne_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℝ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a (C : Matrix.orthogonalGroup n ℝ),
      ∃ Q : Matrix.orthogonalGroup n ℝ,
        (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧ f a ⇑Q ≠ 0) :
    Dense {Q : Matrix.orthogonalGroup n ℝ | ∀ a, f a ⇑Q ≠ 0} :=
  PaperLib.Matrix.dense_setOf_forall_ne_zero
    (fun a ↦ dense_setOf_ne_zero (hf a) (hne a))
    (fun a ↦ isOpen_setOf_ne_zero (continuousOn_univ.mp (hf a).continuousOn))

/-- Finite-family full Haar measure for simultaneous non-vanishing of real-analytic maps on $O(n)$.
-/
theorem haarProb_setOf_exists_eq_zero {ι : Type*} [Finite ι]
    {f : ι → (n → n → ℝ) → F} (hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ)
    (hne : ∀ a (C : Matrix.orthogonalGroup n ℝ),
      ∃ Q : Matrix.orthogonalGroup n ℝ,
        (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧ f a ⇑Q ≠ 0) :
    TauCeti.haarProb (Matrix.orthogonalGroup n ℝ)
        {Q : Matrix.orthogonalGroup n ℝ | ∃ a, f a ⇑Q = 0} = 0 :=
  PaperLib.Matrix.haarProb_setOf_exists_eq_zero
    (TauCeti.haarProb (Matrix.orthogonalGroup n ℝ))
    fun a ↦ haarProb_setOf_eq_zero (hf a) (hne a)

end OrthogonalZeroSet

/-! ### 7. Minor Avoidance on $O(n)$ -/

section MinorAvoidance

private abbrev MinorIndex (n : Type*) [Fintype n] :=
  Σ k : Fin (Fintype.card n + 1),
    {r : Fin k.1 → n // Function.Injective r} × {c : Fin k.1 → n // Function.Injective c}

private lemma analyticOnNhd_submatrix_det {n : Type*} [Fintype n] (k : ℕ) (r c : Fin k → n) :
    AnalyticOnNhd ℝ (fun A : n → n → ℝ ↦ ((Matrix.of A).submatrix r c).det) Set.univ := by
  classical
  intro A₀ _
  exact analyticAt_det fun i j ↦ analyticAt_entry (r i) (c j) A₀

private lemma continuous_submatrix_det {n : Type*} (k : ℕ) (r c : Fin k → n) :
    Continuous fun A : n → n → ℝ ↦ ((Matrix.of A).submatrix r c).det :=
  Continuous.matrix_det <| continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (c j)).comp (continuous_apply (r i))

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_orthogonal_det_eq_submatrix_det_ne_zero {k : ℕ} (r c : Fin k → n)
    (hr : Function.Injective r) (hc : Function.Injective c) (C : Matrix.orthogonalGroup n ℝ) :
    ∃ Q : Matrix.orthogonalGroup n ℝ,
      (Q : Matrix n n ℝ).det = (C : Matrix n n ℝ).det ∧
        ((Q : Matrix n n ℝ).submatrix r c).det ≠ 0 := by
  classical
  by_cases hk : k = 0
  · subst hk; exact ⟨C, rfl, by simp [Matrix.det_eq_one_of_card_eq_zero]⟩
  let eR : Fin k ≃ Set.range r := Equiv.ofInjective r hr
  let eC : Fin k ≃ Set.range c := Equiv.ofInjective c hc
  have hcomp_card : Fintype.card {x : n // x ∉ Set.range r} =
      Fintype.card {y : n // y ∉ Set.range c} := by
    have hrange : Fintype.card (Set.range r) = Fintype.card (Set.range c) :=
      (Fintype.card_congr eR).symm.trans (Fintype.card_congr eC)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hrange]
  let σ : Equiv.Perm n :=
    (Equiv.Set.sumCompl (Set.range r)).symm.trans
      ((Equiv.sumCongr (eR.symm.trans eC) (Fintype.equivOfCardEq hcomp_card)).trans
        (Equiv.Set.sumCompl (Set.range c)))
  have hσ_map : ∀ i : Fin k, σ (r i) = c i := by
    intro i
    change Equiv.Set.sumCompl (Set.range c)
      (Equiv.sumCongr (eR.symm.trans eC) (Fintype.equivOfCardEq hcomp_card)
        ((Equiv.Set.sumCompl (Set.range r)).symm (r i))) = c i
    have hpre : (Equiv.Set.sumCompl (Set.range r)).symm (r i) =
        Sum.inl ⟨r i, ⟨i, rfl⟩⟩ := (Equiv.Set.sumCompl (Set.range r)).symm_apply_eq.mpr rfl
    rw [hpre]
    simp [eR, eC]
    rfl
  let P : Matrix.orthogonalGroup n ℝ :=
    ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  have hP_sub : (P : Matrix n n ℝ).submatrix r c = 1 := by
    ext i j
    simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ_map, hc.eq_iff, Matrix.one_apply]
  by_cases hdet : (P : Matrix n n ℝ).det = (C : Matrix n n ℝ).det
  · exact ⟨P, hdet, by rw [hP_sub, Matrix.det_one]; norm_num⟩
  · let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    let R : Matrix.orthogonalGroup n ℝ := TauCeti.orthogonalDiagonalReflection ℝ (c i₀)
    refine ⟨P * R, ?_, ?_⟩
    · have hP_det := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup P.2
      have hC_det := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup C.2
      have hR_det := TauCeti.det_orthogonalDiagonalReflection ℝ (c i₀)
      change ((P : Matrix n n ℝ) * (R : Matrix n n ℝ)).det = (C : Matrix n n ℝ).det
      rw [Matrix.det_mul, hR_det]
      rcases hP_det with h1 | h1 <;> rcases hC_det with h2 | h2 <;> simp_all
    · have hsub_eq : ((P * R : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).submatrix r c =
          Matrix.diagonal (Function.update (1 : Fin k → ℝ) i₀ (-1)) := by
        ext i j
        change ∑ z : n, (P : Matrix n n ℝ) (r i) z * (R : Matrix n n ℝ) z (c j) =
          Matrix.diagonal (Function.update (1 : Fin k → ℝ) i₀ (-1)) i j
        have hterm : ∀ z : n, (P : Matrix n n ℝ) (r i) z * (R : Matrix n n ℝ) z (c j) =
            if c j = z then
              (P : Matrix n n ℝ) (r i) (c j) * Function.update (1 : n → ℝ) (c i₀) (-1) (c j)
            else 0 := fun z ↦ by
          by_cases hz : c j = z
          · subst hz; simp [R]
          · rw [TauCeti.coe_orthogonalDiagonalReflection,
              Matrix.diagonal_apply_ne _ (Ne.symm hz), mul_zero]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h hz).symm
        simp_rw [hterm]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hPr : (P : Matrix n n ℝ) (r i) (c j) = (1 : Matrix (Fin k) (Fin k) ℝ) i j :=
          congrFun (congrFun hP_sub i) j
        by_cases hij : i = j
        · subst hij
          rw [show (P : Matrix n n ℝ) (r i) (c i) = 1 by simpa using hPr, one_mul,
            Matrix.diagonal_apply_eq]
          by_cases hi : i = i₀
          · subst hi; simp
          · have hci : c i ≠ c i₀ := hc.ne hi
            simp [hi, hci]
        · rw [show (P : Matrix n n ℝ) (r i) (c j) = 0 by simpa [Matrix.one_apply, hij] using hPr,
            zero_mul, Matrix.diagonal_apply_ne _ hij]
      rw [hsub_eq, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
      simp

private lemma minorAvoidance_set_eq :
    {Q : Matrix.orthogonalGroup n ℝ |
      ∀ (k : ℕ) (r c : Fin k → n), Function.Injective r → Function.Injective c →
        ((Q : Matrix n n ℝ).submatrix r c).det ≠ 0} =
    {Q : Matrix.orthogonalGroup n ℝ |
      ∀ a : MinorIndex n, ((Matrix.of ⇑Q).submatrix a.2.1.1 a.2.2.1).det ≠ 0} := by
  ext Q
  refine ⟨fun h a ↦ h a.1.1 a.2.1.1 a.2.2.1 a.2.1.2 a.2.2.2, fun h k r c hr hc ↦ ?_⟩
  have hk_le : k ≤ Fintype.card n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr
  exact h ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨r, hr⟩, ⟨c, hc⟩⟩

/-- Orthogonal matrices with every square minor invertible form an open subset of $O(n)$. -/
theorem isOpen_forall_submatrix_det_ne_zero :
    IsOpen {Q : Matrix.orthogonalGroup n ℝ |
      ∀ (k : ℕ) (r c : Fin k → n), Function.Injective r → Function.Injective c →
        ((Q : Matrix n n ℝ).submatrix r c).det ≠ 0} := by
  rw [minorAvoidance_set_eq]
  exact isOpen_setOf_forall_ne_zero
    (f := fun (a : MinorIndex n) A ↦ ((Matrix.of A).submatrix a.2.1.1 a.2.2.1).det)
    fun a ↦ continuous_submatrix_det a.1.1 a.2.1.1 a.2.2.1

/-- Orthogonal matrices with every square minor invertible form a dense subset of $O(n)$. -/
theorem dense_forall_submatrix_det_ne_zero :
    Dense {Q : Matrix.orthogonalGroup n ℝ |
      ∀ (k : ℕ) (r c : Fin k → n), Function.Injective r → Function.Injective c →
        ((Q : Matrix n n ℝ).submatrix r c).det ≠ 0} := by
  rw [minorAvoidance_set_eq]
  exact dense_setOf_forall_ne_zero
    (f := fun (a : MinorIndex n) A ↦ ((Matrix.of A).submatrix a.2.1.1 a.2.2.1).det)
    (fun a ↦ analyticOnNhd_submatrix_det a.1.1 a.2.1.1 a.2.2.1)
    fun a C ↦ exists_orthogonal_det_eq_submatrix_det_ne_zero a.2.1.1 a.2.2.1 a.2.1.2 a.2.2.2 C

/-- Orthogonal matrices with at least one vanishing square minor have normalized Haar probability
measure zero in $O(n)$. -/
theorem haarProb_exists_submatrix_det_eq_zero :
    TauCeti.haarProb (Matrix.orthogonalGroup n ℝ)
        {Q : Matrix.orthogonalGroup n ℝ |
          ∃ (k : ℕ) (r c : Fin k → n), Function.Injective r ∧ Function.Injective c ∧
            ((Q : Matrix n n ℝ).submatrix r c).det = 0} = 0 := by
  have heq :
      {Q : Matrix.orthogonalGroup n ℝ |
        ∃ (k : ℕ) (r c : Fin k → n), Function.Injective r ∧ Function.Injective c ∧
          ((Q : Matrix n n ℝ).submatrix r c).det = 0} =
      {Q : Matrix.orthogonalGroup n ℝ |
        ∃ a : MinorIndex n, ((Matrix.of ⇑Q).submatrix a.2.1.1 a.2.2.1).det = 0} := by
    ext Q
    constructor
    · rintro ⟨k, r, c, hr, hc, hdet⟩
      have hk_le : k ≤ Fintype.card n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr
      exact ⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨r, hr⟩, ⟨c, hc⟩⟩, hdet⟩
    · rintro ⟨a, hdet⟩
      exact ⟨a.1.1, a.2.1.1, a.2.2.1, a.2.1.2, a.2.2.2, hdet⟩
  rw [heq]
  exact haarProb_setOf_exists_eq_zero
    (f := fun (a : MinorIndex n) A ↦ ((Matrix.of A).submatrix a.2.1.1 a.2.2.1).det)
    (fun a ↦ analyticOnNhd_submatrix_det a.1.1 a.2.1.1 a.2.2.1)
    fun a C ↦ exists_orthogonal_det_eq_submatrix_det_ne_zero a.2.1.1 a.2.2.1 a.2.1.2 a.2.2.2 C

end MinorAvoidance

/-! ### 8. Concrete $O(2)$ Existence and Sharpness Theorems -/

section ConcreteO2

private noncomputable def rotPiDiv4Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => -((Real.sqrt 2)⁻¹)
    | 1, 0 => (Real.sqrt 2)⁻¹
    | 1, 1 => (Real.sqrt 2)⁻¹

private lemma rotPiDiv4Mat_mem_orthogonalGroup :
    rotPiDiv4Mat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotPiDiv4Mat, mul_neg, neg_mul, hinv2] <;>
    norm_num

/-- Existence in $O(2)$: the $\pi/4$ rotation matrix has every square submatrix invertible. -/
theorem exists_finTwo_forall_submatrix_det_ne_zero :
    ∃ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
      ∀ (k : ℕ) (r c : Fin k → Fin 2), Function.Injective r → Function.Injective c →
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix r c).det ≠ 0 := by
  refine ⟨⟨rotPiDiv4Mat, rotPiDiv4Mat_mem_orthogonalGroup⟩, fun k r c hr hc ↦ ?_⟩
  have hk_le : k ≤ 2 := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr
  interval_cases k
  · simp [Matrix.det_eq_one_of_card_eq_zero]
  · have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [Matrix.det_unique]
    change rotPiDiv4Mat (r 0) (c 0) ≠ 0
    generalize r 0 = i₀; generalize c 0 = j₀
    fin_cases i₀ <;> fin_cases j₀ <;> simp [rotPiDiv4Mat, hs2]
  · have hdetQ : rotPiDiv4Mat.det = 1 := by
      have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Matrix.det_fin_two]; simp [rotPiDiv4Mat, hinv2]; norm_num
    let eR : Fin 2 ≃ Fin 2 := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
      ⟨hr, rfl⟩)
    let eC : Fin 2 ≃ Fin 2 := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr
      ⟨hc, rfl⟩)
    change (rotPiDiv4Mat.submatrix eR eC).det ≠ 0
    rw [← abs_ne_zero, Matrix.abs_det_submatrix_equiv_equiv, hdetQ]
    norm_num

/-- Sharpness for `PaperLib.Matrix.OrthogonalGroup.interior_setOf_eq_zero_eq_empty`: on
disconnected $O(2)$, `A ↦ 1 - det A` is nonzero on the $\det = -1$ component
(`TauCeti.orthogonalDiagonalReflection ℝ 0`) yet vanishes identically on the open $\mathrm{SO}(2)$
component (`interior ≠ ∅`), showing the two-component hypothesis is essential. -/
theorem finTwo_det_component_vanishing_sharpness :
    let f : (Fin 2 → Fin 2 → ℝ) → ℝ := fun A ↦ 1 - (Matrix.of A).det
    AnalyticOnNhd ℝ f Set.univ ∧
      (∃ Q₁ : Matrix.orthogonalGroup (Fin 2) ℝ, f ⇑Q₁ ≠ 0) ∧
      (interior {Q : Matrix.orthogonalGroup (Fin 2) ℝ | f ⇑Q = 0}).Nonempty := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro A₀ _
    exact analyticAt_const.sub (analyticOnNhd_submatrix_det 2 id id A₀ (Set.mem_univ _))
  · refine ⟨TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 2), ?_⟩
    change 1 - (TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ).det ≠
      0
    rw [TauCeti.det_orthogonalDiagonalReflection]; norm_num
  · refine ⟨1, ?_⟩
    let S : Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
      {Q : Matrix.orthogonalGroup (Fin 2) ℝ | (Q : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
    have hS_open : IsOpen S := by
      have heq : S = (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ ↦
          (Q : Matrix (Fin 2) (Fin 2) ℝ).det) ⁻¹' Metric.ball 1 1 := by
        ext Q; simpa [S, Metric.mem_ball, Real.dist_eq] using (orth_det_eq_iff_dist_lt_one Q 1).symm
      rw [heq]
      exact Metric.isOpen_ball.preimage (Continuous.matrix_det continuous_subtype_val)
    have hS_sub : S ⊆ {Q : Matrix.orthogonalGroup (Fin 2) ℝ | f ⇑Q = 0} := by
      intro Q hQ
      change 1 - (Q : Matrix (Fin 2) (Fin 2) ℝ).det = 0
      rw [hQ, sub_self]
    exact (interior_maximal hS_sub hS_open) (by simp [S])

end ConcreteO2

end OrthogonalGroup

end PaperLib.Matrix
