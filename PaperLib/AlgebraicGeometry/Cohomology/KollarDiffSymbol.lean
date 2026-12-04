module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarElliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous

/-!
# Coordinate-Chart Elliptic Second-Order Differential Operators and Symbols

Bridges second-order scalar-principal-symbol elliptic differential operators on `CoordinateSpace n`
with the pseudodifferential Sobolev calculus and the elliptic compactness and interior regularity
theorems of `KollarElliptic.lean`. Sections cover: (1) smooth `[0, 1]` bump cutoffs and local-to-
global smooth extensions; (2) second-order differential operators, classical symbols, exact
quantization, ellipticity, and global elliptic extensions; (3) `H¹` derivative bounds and `H^{-s}`
dual norm estimates; (4) formal Lebesgue adjoint, commutator with cutoffs, and local weak-to-smooth
interior elliptic regularity (both unweighted and weighted).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution Topology Filter Set
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff RealInnerProductSpace LineDeriv
open TauCeti

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Smooth `[0, 1]` Cutoffs and Local-to-Global Smooth Extensions -/

section BumpExtensions

/-- The `j`-th standard coordinate unit vector `e_j` in `CoordinateSpace n`. -/
abbrev coordBasis {n : ℕ} (j : Fin n) : CoordinateSpace n := EuclideanSpace.single j (1 : ℝ)

/-- Coercing a smooth real-valued function to `ℂ` preserves `C^∞` smoothness. -/
theorem contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem contDiffOn_ofReal_comp {n : ℕ} {U : Set (CoordinateSpace n)}
    {f : CoordinateSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x : ℂ)) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hf

private theorem lineDeriv_zero_fun {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x v : CoordinateSpace n) :
    lineDeriv ℝ (0 : CoordinateSpace n → F) x v = 0 :=
  ((hasFDerivAt_const (0 : F) x).hasLineDerivAt v).lineDeriv

private theorem lineDeriv_add_fun {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : CoordinateSpace n → F}
    {x v : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ f y + g y) x v = lineDeriv ℝ f x v + lineDeriv ℝ g x v := by
  change lineDeriv ℝ (f + g) x v = _
  rw [((hf.hasFDerivAt.add hg.hasFDerivAt).hasLineDerivAt v).lineDeriv, add_apply,
    hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv]

private theorem tsupport_subset_of_zero_imp {α β γ : Type*} [TopologicalSpace α]
    [Zero β] [Zero γ] {f : α → β} {g : α → γ} (h : ∀ x, f x = 0 → g x = 0) :
    tsupport g ⊆ tsupport f :=
  closure_minimal (fun x hx ↦ subset_tsupport f fun hf0 ↦ hx (h x hf0)) isClosed_closure

private theorem hasCompactSupport_of_zero_imp {α β γ : Type*} [TopologicalSpace α]
    [Zero β] [Zero γ] {f : α → β} {g : α → γ} (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  hf.of_isClosed_subset isClosed_closure (tsupport_subset_of_zero_imp h)

private theorem lineDeriv_eq_zero_of_notMem_tsupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : CoordinateSpace n → F}
    {x : CoordinateSpace n} (hx : x ∉ tsupport f) (v : CoordinateSpace n) :
    lineDeriv ℝ f x v = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.lineDeriv_eq, lineDeriv_zero_fun]

private theorem hasCompactSupport_lineDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : CoordinateSpace n → F}
    (hf : HasCompactSupport f) (v : CoordinateSpace n) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ f x v) :=
  hf.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ by
    by_contra hnot; exact hx (lineDeriv_eq_zero_of_notMem_tsupport hnot v)) isClosed_closure)

private theorem contDiff_clm_apply {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : CoordinateSpace n → (V →L[ℂ] W)} {u : CoordinateSpace n → V}
    (hT : ContDiff ℝ ∞ T) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fun x ↦ T x (u x)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.comp hT).clm_apply hu

private def adjointRCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
  LinearMap.mkContinuous {
    toFun := fun T ↦ T.adjoint
    map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
    map_smul' := fun r T ↦ by
      simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ,
        RCLike.conj_ofReal] } 1 fun T ↦ by simp

private theorem contDiff_adjoint_comp {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {T : CoordinateSpace n → (V →L[ℂ] V)} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x ↦ (T x).adjoint) := (adjointRCLM V).contDiff.comp hT

private theorem contDiffOn_adjoint_comp {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {U : Set (CoordinateSpace n)} {T : CoordinateSpace n → (V →L[ℂ] V)} (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (fun x ↦ (T x).adjoint) U := (adjointRCLM V).contDiff.comp_contDiffOn hT

/-- Smooth `[0, 1]`-valued compactly supported bump function supported inside open `U` and equal to
`1` on a neighborhood of compact `K ⊆ U`. -/
theorem exists_smooth_bump_zero_one_nhds {n : ℕ} {U K : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ η : CoordinateSpace n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ ∀ᶠ y in 𝓝ˢ K, η y = 1 := by
  have hrad : ∀ x : CoordinateSpace n, ∃ r : ℝ,
      0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      exact ⟨ε / 3, by positivity, fun _ ↦
        (Metric.closedBall_subset_ball (by linarith : 2 * (ε / 3) < ε)).trans hεU⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose r hr_pos hrU using hrad
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (hr_pos x)))
  classical
  let s : Finset (CoordinateSpace n) := ht_fin.toFinset
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ htK (ht_fin.mem_toFinset.mp hx)
  have hs_cov : K ⊆ ⋃ x ∈ s, Metric.ball x (r x) := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact Set.mem_biUnion (ht_fin.mem_toFinset.mpr hx) hxy
  let b : ∀ x : CoordinateSpace n, ContDiffBump x := fun x ↦
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let η : CoordinateSpace n → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - b x y)
  let C : Set (CoordinateSpace n) := ⋃ x ∈ s, Metric.closedBall x (2 * r x)
  have hC_compact : IsCompact C := s.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (2 * r x)
  have hη_tsupp : tsupport η ⊆ C := closure_minimal (fun y hy ↦ by
    by_contra hyC
    have hprod : ∏ x ∈ s, (1 - b x y) = 1 := Finset.prod_eq_one fun x hx ↦ by
      have hlt : 2 * r x < dist y x :=
        not_le.mp (by simpa [Metric.mem_closedBall] using fun h ↦ hyC (Set.mem_biUnion hx h))
      rw [(b x).zero_of_le_dist hlt.le, sub_zero]
    exact hy (by simp [η, hprod])) hC_compact.isClosed
  refine ⟨η, contDiff_const.sub (contDiff_prod fun x _ ↦ contDiff_const.sub (b x).contDiff),
    hC_compact.of_isClosed_subset isClosed_closure hη_tsupp,
    hη_tsupp.trans (Set.iUnion₂_subset fun x hx ↦ hrU x (hsK x hx)), fun y ↦ ?_, ?_⟩
  · have hprod_bd : 0 ≤ ∏ x ∈ s, (1 - b x y) ∧ ∏ x ∈ s, (1 - b x y) ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - b a y := sub_nonneg.mpr (b a).le_one
        have ha1 : 1 - b a y ≤ 1 := sub_le_self 1 (b a).nonneg
        exact ⟨mul_nonneg ha0 ih.1, (mul_le_mul_of_nonneg_left ih.2 ha0).trans (by linarith)⟩
    exact ⟨by dsimp only [η]; linarith, by dsimp only [η]; linarith⟩
  · filter_upwards [(isOpen_biUnion fun x _ ↦ Metric.isOpen_ball).mem_nhdsSet.mpr hs_cov] with y hy
    obtain ⟨x₀, hx₀, hyx₀⟩ := Set.mem_iUnion₂.mp hy
    have hprod0 : ∏ x ∈ s, (1 - b x y) = 0 := Finset.prod_eq_zero hx₀ (by
      rw [(b x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx₀), sub_self])
    simp [η, hprod0]

/-- Multiplying a function smooth on open `U` by a smooth real scalar supported inside `U` is
globally smooth. -/
theorem contDiff_smul_of_contDiffOn_of_tsupport_subset {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {η : CoordinateSpace n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηU : tsupport η ⊆ U) {f : CoordinateSpace n → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x ↦ η x • f x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ U
  · exact hη.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (show (fun y ↦ η y • f y) =ᶠ[𝓝 x] 0 by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hx (hηU h))] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy])

/-- Real-valued specialization of `contDiff_smul_of_contDiffOn_of_tsupport_subset`. -/
theorem contDiff_mul_of_contDiffOn_of_tsupport_subset {n : ℕ} {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {η : CoordinateSpace n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηU : tsupport η ⊆ U) {f : CoordinateSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x ↦ η x * f x) := contDiff_smul_of_contDiffOn_of_tsupport_subset hU hη hηU hf

/-- Packages a smooth, compactly supported function `CoordinateSpace n → F` as a Schwartz map. -/
def schwartzOfSmoothCompact {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CoordinateSpace n → F) (hf_sm : ContDiff ℝ ∞ f) (hf_comp : HasCompactSupport f) :
    𝓢(CoordinateSpace n, F) := hf_comp.toSchwartzMap hf_sm

/-- Pointwise evaluation of `schwartzOfSmoothCompact` recovers `f`. -/
@[simp]
theorem schwartzOfSmoothCompact_apply {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CoordinateSpace n → F) (hf_sm : ContDiff ℝ ∞ f) (hf_comp : HasCompactSupport f)
    (x : CoordinateSpace n) : schwartzOfSmoothCompact f hf_sm hf_comp x = f x :=
  HasCompactSupport.toSchwartzMap_toFun hf_comp hf_sm x

end BumpExtensions
/-! ### Section 2: Second-Order Differential Operators and Their Classical Symbols -/
section SecondOrderOperators
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A second-order differential operator on `CoordinateSpace n`:
`(P u)(x) = - ∑_{j, k} A_{jk}(x) ∂_j ∂_k u(x) + ∑_j B_j(x) (∂_j u(x)) + C(x) (u(x))`. -/
def secondOrderDiffOp (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (u : CoordinateSpace n → V) (x : CoordinateSpace n) : V :=
  - ∑ j : Fin n, ∑ k : Fin n,
      A x j k • lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j) +
    ∑ j : Fin n, B x j (lineDeriv ℝ u x (coordBasis j)) + C x (u x)

/-- Evaluation of `secondOrderDiffOp` on a Schwartz function via `∂_{coordBasis j}`. -/
theorem secondOrderDiffOp_schwartz (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    secondOrderDiffOp A B C (u : CoordinateSpace n → V) x =
      - ∑ j : Fin n, ∑ k : Fin n, A x j k • (∂_{coordBasis j} (∂_{coordBasis k} u) x) +
        ∑ j : Fin n, B x j (∂_{coordBasis j} u x) + C x (u x) := by
  simp only [secondOrderDiffOp, SchwartzMap.lineDerivOp_apply]; congr 2; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → V) y (coordBasis k)) =
    ((∂_{coordBasis k} u : 𝓢(CoordinateSpace n, V)) : CoordinateSpace n → V) from
      funext fun y ↦ (SchwartzMap.lineDerivOp_apply (coordBasis k) u y).symm]

/-- Scaling all coefficients of `secondOrderDiffOp` by `η` scales its value at `x` by `η x`. -/
theorem secondOrderDiffOp_smul_coeffs (η : CoordinateSpace n → ℝ)
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (u : CoordinateSpace n → V) (x : CoordinateSpace n) :
    secondOrderDiffOp (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j) (fun y ↦ η y • C y) u x =
      η x • secondOrderDiffOp A B C u x := by
  simp only [secondOrderDiffOp, mul_smul, smul_apply, smul_add, smul_neg, Finset.smul_sum]

/-- Locality of `secondOrderDiffOp`: if `x ∉ tsupport u`, then `secondOrderDiffOp A B C u x = 0`. -/
theorem secondOrderDiffOp_eq_zero_of_notMem_tsupport (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    {u : CoordinateSpace n → V} {x : CoordinateSpace n} (hx : x ∉ tsupport u) :
    secondOrderDiffOp A B C u x = 0 := by
  have h1 := fun k ↦ lineDeriv_eq_zero_of_notMem_tsupport hx (coordBasis k)
  have h2 : ∀ j k, lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j) = 0 :=
    fun j k ↦ by
      have hev : (fun y ↦ lineDeriv ℝ u y (coordBasis k)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact lineDeriv_eq_zero_of_notMem_tsupport hy _
      rw [hev.lineDeriv_eq, lineDeriv_zero_fun]
  simp [secondOrderDiffOp, h1, h2, image_eq_zero_of_notMem_tsupport hx]

variable (V) in
/-- The linear frequency symbol `(x, ξ) ↦ ⟪ξ, v⟫ • id_V` as a classical symbol of order `1`. -/
def classicalOfInner (v : CoordinateSpace n) : ClassicalSymbol n V V 1 :=
  let h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1 :=
    { coefficient := fun p ↦ ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V
      zero_covector := fun _ ↦ by simp
      contDiffOn_coefficient :=
        ((contDiff_ofReal_comp (contDiff_snd.inner ℝ (contDiff_const (c := v)))).smul
          contDiff_const).contDiffOn
      homogeneous := fun _ _ _ _ ↦ by
        simp only [real_inner_smul_left, Real.rpow_one, Complex.ofReal_mul, mul_smul,
          Complex.coe_smul] }
  ClassicalSymbol.ofHomogeneous default h +
    ClassicalSymbol.ofIsSmoothing (Symbol.ofInner v - HomogeneousSymbol.cutoffSymbol default h)
      (Symbol.isSmoothing_of_coefficient_eq_zero 2 fun _ _ hξ ↦ by
        simp [HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm _ _ hξ, h])

/-- The full symbol of `classicalOfInner V v` is `Symbol.ofInner v`. -/
@[simp] theorem toSymbol_classicalOfInner (v : CoordinateSpace n) :
    (classicalOfInner V v).toSymbol = Symbol.ofInner v := by ext p; simp [classicalOfInner]

/-- Pointwise evaluation of the full symbol of `classicalOfInner V v`. -/
theorem coefficient_toSymbol_classicalOfInner (v : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) : (classicalOfInner V v).toSymbol.coefficient p =
      ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by simp

/-- Pointwise evaluation of the principal symbol of `classicalOfInner V v`. -/
@[simp] theorem coefficient_principal_classicalOfInner (v : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) : (classicalOfInner V v).principal.coefficient p =
      ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by simp [classicalOfInner]

/-- Order-`2` classical symbol of `secondOrderDiffOp A B C` with smooth coefficients `A, B, C`. -/
def secondOrderClassicalSymbol (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C) : ClassicalSymbol n V V 2 :=
  (∑ j : Fin n, ∑ k : Fin n, ClassicalSymbol.inclusion 0 (by norm_num)
    ((ClassicalSymbol.ofSpatial (fun x ↦ ((A x j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
      ((contDiff_ofReal_comp (hA j k)).smul contDiff_const)).comp
      ((classicalOfInner V (coordBasis j)).comp (classicalOfInner V (coordBasis k))))) +
  (∑ j : Fin n, ClassicalSymbol.inclusion 1 (by norm_num)
    ((ClassicalSymbol.ofSpatial (fun x ↦ Complex.I • B x j) ((hB j).const_smul Complex.I)).comp
      (classicalOfInner V (coordBasis j)))) +
  ClassicalSymbol.inclusion 2 (by norm_num) (ClassicalSymbol.ofSpatial C hC)

/-- Pointwise evaluation of the full symbol of `secondOrderClassicalSymbol`. -/
@[simp]
theorem coefficient_toSymbol_secondOrderClassicalSymbol
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (secondOrderClassicalSymbol A B C hA hB hC).toSymbol.coefficient p =
      (∑ j : Fin n, ∑ k : Fin n,
        (((A p.1 j k * p.2 j * p.2 k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)) +
      (∑ j : Fin n, (Complex.I * (p.2 j : ℂ)) • B p.1 j) + C p.1 := by
  have hinner : ∀ j : Fin n, ⟪p.2, coordBasis j⟫ = p.2 j := fun j ↦ by
    simp [coordBasis, EuclideanSpace.inner_single_right]
  simp only [secondOrderClassicalSymbol, ClassicalSymbol.toSymbol_add, ClassicalSymbol.toSymbol_sum,
    ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_comp,
    ClassicalSymbol.toSymbol_ofSpatial, toSymbol_classicalOfInner, Symbol.coefficient_add,
    Symbol.coefficient_sum, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    Symbol.coefficient_ofSpatial, Symbol.coefficient_ofInner, Pi.add_apply, Finset.sum_apply,
    hinner]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, Complex.ofReal_mul]; congr 1; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul]; congr 1; ring

/-- Pointwise evaluation of the principal symbol of `secondOrderClassicalSymbol` at `ξ ≠ 0`. -/
@[simp]
theorem coefficient_principal_secondOrderClassicalSymbol_of_ne_zero
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (secondOrderClassicalSymbol A B C hA hB hC).principal.coefficient (x, ξ) =
      ((∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  have hinner : ∀ j : Fin n, ⟪ξ, coordBasis j⟫ = ξ j := fun j ↦ by
    simp [coordBasis, EuclideanSpace.inner_single_right]
  have hpr1 : ∀ {m' : ℝ} (h : m' = (2 : ℝ) - (1 : ℕ)) (b : ClassicalSymbol n V V m'),
      (ClassicalSymbol.inclusion 1 h b).principal = 0 := fun _ _ ↦ by ext p; simp
  have hpr2 : ∀ {m' : ℝ} (h : m' = (2 : ℝ) - (2 : ℕ)) (b : ClassicalSymbol n V V m'),
      (ClassicalSymbol.inclusion 2 h b).principal = 0 := fun _ _ ↦ by ext p; simp
  have hpr_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ClassicalSymbol n V V 2),
      (∑ i ∈ s, f i).principal = ∑ i ∈ s, (f i).principal := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hterm : ∀ {h : (0 : ℝ) + (1 + 1) = (2 : ℝ) - (0 : ℕ)} (j k : Fin n),
      (ClassicalSymbol.inclusion 0 h
        ((ClassicalSymbol.ofSpatial
          (fun x ↦ ((A x j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
          ((contDiff_ofReal_comp (hA j k)).smul contDiff_const)).comp
          ((classicalOfInner V (coordBasis j)).comp
            (classicalOfInner V (coordBasis k))))).principal.coefficient (x, ξ) =
      (((A x j k * ξ j * ξ k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) := fun j k ↦ by
    rw [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion]
    simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero, HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_comp,
      HomogeneousSymbol.coefficient_comp,
      ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ x hξ,
      ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
      coefficient_principal_classicalOfInner, coefficient_principal_classicalOfInner,
      hinner j, hinner k]
    ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, Complex.ofReal_mul]; congr 1; ring
  simp only [secondOrderClassicalSymbol, ClassicalSymbol.principal_add, hpr_sum, hpr1, hpr2,
    Finset.sum_const_zero, add_zero, HomogeneousSymbol.coefficient_sum, Finset.sum_apply, hterm,
    ← Finset.sum_smul, Complex.ofReal_sum]

/-- Compact spatial support of `secondOrderClassicalSymbol` when `A, B, C` vanish outside `K`. -/
theorem hasCompactSpatialSupport_secondOrderClassicalSymbol
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hAK : ∀ x ∉ K, ∀ j k, A x j k = 0) (hBK : ∀ x ∉ K, ∀ j, B x j = 0) (hCK : ∀ x ∉ K, C x = 0) :
    (secondOrderClassicalSymbol A B C hA hB hC).toSymbol.HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.mpr ⟨K, hK, fun x hx ξ ↦ by
    rw [coefficient_toSymbol_secondOrderClassicalSymbol]; simp [hAK x hx, hBK x hx, hCK x hx]⟩

private theorem secondOrder_monomial_fourier (a : ℝ) (j k : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) (ζ : CoordinateSpace n) :
    (((a * ((2 * π) • ζ) j * ((2 * π) • ζ) k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) (𝓕 u ζ) =
      (-((a : ℂ) • ContinuousLinearMap.id ℂ V))
        (𝓕 (∂_{coordBasis j} (∂_{coordBasis k} u)) ζ) := by
  rw [SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply]
  simp only [coordBasis, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    PiLp.smul_apply, smul_eq_mul, smul_smul, Complex.coe_smul]
  rw [← neg_smul]; congr 1; ring

private theorem firstOrder_monomial_fourier (B : V →L[ℂ] V) (j : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) (ζ : CoordinateSpace n) :
    ((Complex.I * ((((2 * π) • ζ) j : ℝ) : ℂ)) • B) (𝓕 u ζ) = B (𝓕 (∂_{coordBasis j} u) ζ) := by
  rw [SchwartzMap.fourier_lineDerivOp_apply, smul_apply, map_smul]; congr 1
  simp only [coordBasis, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul, PiLp.smul_apply, smul_eq_mul]; push_cast; ring

private theorem integrable_fourierChar_clm (T : V →L[ℂ] V) (w : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) : Integrable fun ζ : CoordinateSpace n ↦ 𝐞 ⟪ζ, x⟫ • T (𝓕 w ζ) := by
  have h : Integrable (fun ζ : CoordinateSpace n ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 w ζ) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-x)).2 (𝓕 w).integrable
  simpa only [Circle.smul_def, map_smul] using T.integrable_comp h

private theorem integral_three_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin n → Fin n → CoordinateSpace n → E) (g : Fin n → CoordinateSpace n → E)
    (h : CoordinateSpace n → E)
    (hf : ∀ j k, Integrable (f j k)) (hg : ∀ j, Integrable (g j)) (hh : Integrable h) :
    ∫ x, ((∑ j, ∑ k, f j k x) + (∑ j, g j x) + h x) =
      (∑ j, ∑ k, ∫ x, f j k x) + (∑ j, ∫ x, g j x) + ∫ x, h x := by
  have hfs : Integrable (fun x ↦ ∑ j, ∑ k, f j k x) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hf j k
  have hgs : Integrable (fun x ↦ ∑ j, g j x) := integrable_finsetSum _ fun j _ ↦ hg j
  have h1 := integral_add (hfs.add hgs) hh; have h2 := integral_add hfs hgs
  dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hf j k,
    integral_finsetSum _ fun j _ ↦ hg j]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hf j k

/-- Exact Kohn–Nirenberg quantization of `secondOrderClassicalSymbol A B C` on Schwartz functions
equals `secondOrderDiffOp A B C` pointwise. -/
theorem quantizeSchwartzValue_secondOrderClassicalSymbol [CompleteSpace V]
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (secondOrderClassicalSymbol A B C hA hB hC).toSymbol.coefficient u x =
      secondOrderDiffOp A B C (u : CoordinateSpace n → V) x := by
  rw [quantizeSchwartzValue_def, secondOrderDiffOp_schwartz]
  have hcoeff : ∀ ζ : CoordinateSpace n,
      𝐞 ⟪ζ, x⟫ • (secondOrderClassicalSymbol A B C hA hB hC).toSymbol.coefficient
        (x, (2 * π) • ζ) (𝓕 u ζ) =
      (∑ j : Fin n, ∑ k : Fin n, 𝐞 ⟪ζ, x⟫ • (-(((A x j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V))
        (𝓕 (∂_{coordBasis j} (∂_{coordBasis k} u)) ζ)) +
      (∑ j : Fin n, 𝐞 ⟪ζ, x⟫ • B x j (𝓕 (∂_{coordBasis j} u) ζ)) +
      𝐞 ⟪ζ, x⟫ • C x (𝓕 u ζ) := fun ζ ↦ by
    rw [coefficient_toSymbol_secondOrderClassicalSymbol]
    simp only [add_apply, sum_apply, smul_add, Finset.smul_sum, secondOrder_monomial_fourier,
      firstOrder_monomial_fourier]
  simp_rw [hcoeff]
  rw [integral_three_finset_sum _ _ _ (fun _ _ ↦ integrable_fourierChar_clm _ _ x)
    (fun _ ↦ integrable_fourierChar_clm _ _ x) (integrable_fourierChar_clm _ _ x)]
  have h2 : ∑ j : Fin n, ∑ k : Fin n, ∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ •
      (-(((A x j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V))
        (𝓕 (∂_{coordBasis j} (∂_{coordBasis k} u)) ζ) =
      - ∑ j : Fin n, ∑ k : Fin n, A x j k • (∂_{coordBasis j} (∂_{coordBasis k} u) x) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [quantizeSchwartzValue_def, Complex.coe_smul] using quantizeSchwartzValue_comp_fst
      (fun _ : CoordinateSpace n ↦ -(((A x j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V))
      (∂_{coordBasis j} (∂_{coordBasis k} u)) x
  have h1 : ∑ j : Fin n, ∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ • B x j (𝓕 (∂_{coordBasis j} u) ζ) =
      ∑ j : Fin n, B x j (∂_{coordBasis j} u x) := Finset.sum_congr rfl fun j _ ↦ by
    simpa [quantizeSchwartzValue_def] using
      quantizeSchwartzValue_comp_fst (fun _ : CoordinateSpace n ↦ B x j) (∂_{coordBasis j} u) x
  have h0 : (∫ ζ : CoordinateSpace n, 𝐞 ⟪ζ, x⟫ • C x (𝓕 u ζ)) = C x (u x) := by
    simpa [quantizeSchwartzValue_def] using quantizeSchwartzValue_comp_fst C u x
  rw [h2, h1, h0]

/-- Pointwise positive definiteness of `A` implies ellipticity of `secondOrderClassicalSymbol`. -/
theorem secondOrderClassicalSymbol_isElliptic (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    (hPos : ∀ x (ξ : CoordinateSpace n), ξ ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k) :
    (secondOrderClassicalSymbol A B C hA hB hC).IsElliptic := by
  rw [ClassicalSymbol.isElliptic_iff]; intro x ξ hξ
  rw [coefficient_principal_secondOrderClassicalSymbol_of_ne_zero A B C hA hB hC x hξ,
    ContinuousLinearMap.isInvertible_smul_iff (by exact_mod_cast (hPos x ξ hξ).ne')]
  exact ContinuousLinearMap.isInvertible_equiv (f := .refl ℂ V)

/-- Uniform positive definiteness of `A` implies ellipticity of `secondOrderClassicalSymbol`. -/
theorem secondOrderClassicalSymbol_isElliptic_of_uniform
    (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C) {c : ℝ} (hc : 0 < c)
    (hUnif : ∀ x (ξ : CoordinateSpace n),
      c * ‖ξ‖ ^ 2 ≤ ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k) :
    (secondOrderClassicalSymbol A B C hA hB hC).IsElliptic :=
  secondOrderClassicalSymbol_isElliptic A B C hA hB hC fun x ξ hξ ↦
    lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))) (hUnif x ξ)

private theorem sum_kronecker_mul_eq_norm_sq (ξ : CoordinateSpace n) :
    (∑ j : Fin n, ∑ k : Fin n, (if j = k then (1 : ℝ) else 0) * ξ j * ξ k) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]

/-- Global elliptic extension and localized compactly supported symbol of a chart-local
second-order elliptic differential operator near `tsupport χ ⊆ U`. -/
theorem exists_global_elliptic_extension [CompleteSpace V]
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ}
    {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)} {C : CoordinateSpace n → (V →L[ℂ] V)}
    (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ A x j k) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun x ↦ B x j) U) (hC : ContDiffOn ℝ ∞ C U)
    (hPos : ∀ x ∈ U, ∀ ξ : CoordinateSpace n, ξ ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ))
    (hχU : tsupport (χ : CoordinateSpace n → ℂ) ⊆ U) :
    ∃ (a a_loc : ClassicalSymbol n V V 2) (η : CoordinateSpace n → ℝ),
      a.IsElliptic ∧ a_loc.toSymbol.HasCompactSpatialSupport ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport (χ : CoordinateSpace n → ℂ)), η y = 1) ∧
      (∀ y, η y = 1 → ∀ ξ, a.toSymbol.coefficient (y, ξ) =
        (∑ j : Fin n, ∑ k : Fin n,
          (((A y j k * ξ j * ξ k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)) +
        (∑ j : Fin n, (Complex.I * (ξ j : ℂ)) • B y j) + C y) ∧
      (∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
        ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      (∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue a_loc.toSymbol.coefficient u x =
          η x • secondOrderDiffOp A B C (u : CoordinateSpace n → V) x) := by
  obtain ⟨η, hη_sm, hη_comp, hηU, hη_bd, hη_one⟩ := exists_smooth_bump_zero_one_nhds hU hχ hχU
  let A_loc := fun x j k ↦ η x * A x j k; let B_loc := fun x j ↦ η x • B x j
  let C_loc := fun x ↦ η x • C x
  let A_ext := fun x j k ↦ η x * A x j k + (1 - η x) * (if j = k then 1 else 0)
  have hA_loc := fun j k ↦ contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU (hA j k)
  have hB_loc := fun j ↦ contDiff_smul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU (hB j)
  have hC_loc := contDiff_smul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU hC
  have hA_ext : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A_ext x j k) := fun j k ↦
    (hA_loc j k).add ((contDiff_const.sub hη_sm).mul contDiff_const)
  let a := secondOrderClassicalSymbol A_ext B_loc C_loc hA_ext hB_loc hC_loc
  let a_loc := secondOrderClassicalSymbol A_loc B_loc C_loc hA_loc hB_loc hC_loc
  have ha_ell : a.IsElliptic :=
    secondOrderClassicalSymbol_isElliptic A_ext B_loc C_loc hA_ext hB_loc hC_loc fun x ξ hξ ↦ by
      have hsplit : ∑ j : Fin n, ∑ k : Fin n, A_ext x j k * ξ j * ξ k =
          η x * (∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k) + (1 - η x) * ‖ξ‖ ^ 2 := by
        have h1 : ∀ j k : Fin n, A_ext x j k * ξ j * ξ k = η x * (A x j k * ξ j * ξ k) +
            (1 - η x) * ((if j = k then (1 : ℝ) else 0) * ξ j * ξ k) := fun j k ↦ by
          dsimp only [A_ext]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_kronecker_mul_eq_norm_sq]
      rw [hsplit]; have hξ2 : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      by_cases hxU : x ∈ U
      · have hAx := hPos x hxU ξ hξ; have h01 := hη_bd x
        by_cases hη0 : η x = 0
        · rw [hη0]; linarith
        · have hηpos : 0 < η x := lt_of_le_of_ne h01.1 (Ne.symm hη0); nlinarith [h01.2]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hηU h))]; linarith
  refine ⟨a, a_loc, η, ha_ell,
    hasCompactSpatialSupport_secondOrderClassicalSymbol A_loc B_loc C_loc hA_loc hB_loc hC_loc
      hη_comp (fun x hx j k ↦ by simp [A_loc, image_eq_zero_of_notMem_tsupport hx])
      (fun x hx j ↦ by simp [B_loc, image_eq_zero_of_notMem_tsupport hx])
      (fun x hx ↦ by simp [C_loc, image_eq_zero_of_notMem_tsupport hx]),
    hη_sm, hη_comp, hηU, hη_bd, hη_one, fun y hy ξ ↦ ?_, fun x hx ↦ ?_, fun u x ↦ ?_⟩
  · rw [coefficient_toSymbol_secondOrderClassicalSymbol]; simp [A_ext, B_loc, C_loc, hy]
  · filter_upwards [nhds_le_nhdsSet hx hη_one] with y hy ξ
    rw [coefficient_toSymbol_secondOrderClassicalSymbol,
      coefficient_toSymbol_secondOrderClassicalSymbol]; simp [A_loc, A_ext, hy]
  · rw [quantizeSchwartzValue_secondOrderClassicalSymbol, secondOrderDiffOp_smul_coeffs]

end SecondOrderOperators
/-! ### Section 3: `H¹` Derivative Bounds and `H^{-s}` Dual Norm Estimates -/
section DualNormBounds
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The `H⁰` norm of a Schwartz function is bounded by its `H¹` norm. -/
theorem norm_toBesselPotentialSpaceCLM_zero_le_one (φ : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  refine ENNReal.toReal_mono
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 1 φ 2).eLpNorm_ne_top
    (MeasureTheory.eLpNorm_mono
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 0 φ 2).aestronglyMeasurable fun ξ ↦ ?_)
  have h1 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have h2 : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
  simp only [zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg h1]
  exact le_mul_of_one_le_left (norm_nonneg _) h2

/-- The `L²` norm of a Schwartz function is bounded by its `H¹` norm. -/
theorem norm_toLp_le_H1 (φ : 𝓢(CoordinateSpace n, V)) :
    ‖φ.toLp 2 (volume : Measure (CoordinateSpace n))‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
  simpa only [← SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero (p := 2) φ,
    BesselPotentialSpace.norm_toLp_eq] using norm_toBesselPotentialSpaceCLM_zero_le_one φ

/-- Elementary `H¹` directional-derivative bound: `‖∂_v φ‖_{H⁰} ≤ (2π ‖v‖) ‖φ‖_{H¹}`. -/
theorem norm_toBesselPotentialSpaceCLM_zero_lineDerivOp_le (v : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, V)) : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (∂_{v} φ)‖ ≤
      (2 * π * ‖v‖) * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  have hc : 0 ≤ 2 * π * ‖v‖ := by positivity
  rw [← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 1 φ 2).eLpNorm_ne_top) ?_
  rw [← Real.eNorm_eq_ofReal hc, ← eLpNorm_const_smul]
  refine MeasureTheory.eLpNorm_mono
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 0 (∂_{v} φ) 2).aestronglyMeasurable
    fun ξ ↦ ?_
  have h1 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [Pi.smul_apply, zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul,
    SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hc, Complex.norm_real, Real.norm_of_nonneg h1]
  have hI : ‖(2 * π * Complex.I) * (⟪ξ, v⟫ : ℂ)‖ = (2 * π) * |⟪ξ, v⟫| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
      show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hcs : |⟪ξ, v⟫| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
  have hbr : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  rw [hI]
  calc (2 * π) * |⟪ξ, v⟫| * ‖𝓕 φ ξ‖ ≤ (2 * π) * (‖ξ‖ * ‖v‖) * ‖𝓕 φ ξ‖ := by gcongr
    _ ≤ (2 * π) * ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖v‖) * ‖𝓕 φ ξ‖ := by gcongr
    _ = (2 * π * ‖v‖) * ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖𝓕 φ ξ‖) := by ring

/-- `L²`-to-`H¹` directional-derivative bound: `‖(∂_v φ).toLp 2‖ ≤ (2π ‖v‖) ‖φ‖_{H¹}`. -/
theorem norm_toLp_lineDerivOp_le_H1 (v : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, V)) :
    ‖(∂_{v} φ).toLp 2 (volume : Measure (CoordinateSpace n))‖ ≤
      (2 * π * ‖v‖) * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
  simpa only [← SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero (p := 2) (∂_{v} φ),
    BesselPotentialSpace.norm_toLp_eq] using norm_toBesselPotentialSpaceCLM_zero_lineDerivOp_le v φ

private theorem fourier_fourierMultiplierCLM_apply_pt {w : CoordinateSpace n → ℂ}
    (hw : w.HasTemperateGrowth) (g : 𝓢(CoordinateSpace n, V)) (ξ : CoordinateSpace n) :
    𝓕 (SchwartzMap.fourierMultiplierCLM V w g) ξ = w ξ • 𝓕 g ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hw]

/-- Exact `H^{-s}` duality estimate on Schwartz functions via `BesselPotentialSpace.dualEquiv`. -/
theorem norm_toBesselPotentialSpaceCLM_neg_le_of_forall_integral_inner_le (s : ℝ)
    (g : 𝓢(CoordinateSpace n, V)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ : 𝓢(CoordinateSpace n, V),
      ‖∫ x, inner ℂ (g x) (φ x)‖ ≤ M * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 g‖ ≤ M := by
  let R : V →SL[starRingEnd ℂ] StrongDual ℂ V :=
    (InnerProductSpace.toDual ℂ V).toContinuousLinearEquiv
  let u : H^{-s}(CoordinateSpace n, V) := SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 g
  let w : H^{-s}(CoordinateSpace n, StrongDual ℂ V) :=
    BesselPotentialSpace.ofLp (-s) (R.compLp u.toLp)
  have hw_ae : ∀ᵐ x, w.toLp x = InnerProductSpace.toDual ℂ V (u.toLp x) := by
    simpa [w, R] using R.coeFn_compLp u.toLp
  have hw_norm : ‖w‖ = ‖u‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq w, ← BesselPotentialSpace.norm_toLp_eq u,
      Lp.norm_def, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (hw_ae.mono fun x hx ↦ by simp [hx])
  have hpair : ∀ φ : 𝓢(CoordinateSpace n, V),
      BesselPotentialSpace.dualEquiv s w (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
        ∫ x, inner ℂ (g x) (φ x) := fun φ ↦ by
    rw [BesselPotentialSpace.dualEquiv_apply_eq_integral]
    let wneg : CoordinateSpace n → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
    let wpos : CoordinateSpace n → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
    have hstep1 : ∫ x, w.toLp x ((SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp x) =
        ∫ x, inner ℂ (SchwartzMap.fourierMultiplierCLM V wneg g x)
          (SchwartzMap.fourierMultiplierCLM V wpos φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hw_ae, SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := -s) (p := 2) g,
        SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := s) (p := 2) φ] with x h1 h2 h3
      rw [h1, InnerProductSpace.toDual_apply_apply, h2, h3]
    rw [hstep1, ← SchwartzMap.integral_inner_fourier_fourier,
      ← SchwartzMap.integral_inner_fourier_fourier g φ]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [fourier_fourierMultiplierCLM_apply_pt (by dsimp only [wneg]; fun_prop),
      fourier_fourierMultiplierCLM_apply_pt (by dsimp only [wpos]; fun_prop),
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  rw [← hw_norm, ← (BesselPotentialSpace.dualEquiv s).norm_map w]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top).induction_on
      v (isClosed_le (BesselPotentialSpace.dualEquiv s w).continuous.norm
        (continuous_const.mul continuous_norm)) fun φ ↦ by rw [hpair φ]; exact h φ

/-- Exact `H⁻¹` dual-norm estimate for `quantizeSobolev` at `s = 1`. -/
theorem norm_quantizeSobolev_one_le_of_forall_integral_inner_le
    {a_loc : Symbol n V V 2} (ha_supp : a_loc.HasCompactSpatialSupport)
    (f : 𝓢(CoordinateSpace n, V)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ : 𝓢(CoordinateSpace n, V),
      ‖∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (φ x)‖ ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖) :
    ‖a_loc.quantizeSobolev ha_supp 1 (SchwartzMap.toBesselPotentialSpaceCLM 1 2 f)‖ ≤ M := by
  let g : 𝓢(CoordinateSpace n, V) := schwartzOfSmoothCompact
    (quantizeSchwartzValue a_loc.coefficient f) (a_loc.contDiff_quantizeSchwartzValue f)
    (ha_supp.hasCompactSupport_quantizeSchwartzValue f)
  have heq : a_loc.quantizeSobolev ha_supp 1 (SchwartzMap.toBesselPotentialSpaceCLM 1 2 f) =
      BesselPotentialSpace.inclusion (le_of_eq (by norm_num : (1 : ℝ) - 2 = -1))
        (SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 g) := by
    refine BesselPotentialSpace.ext ?_; ext θ
    rw [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      BesselPotentialSpace.toDistr_inclusion, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.coe_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [g])
  rw [heq]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (BesselPotentialSpace.norm_inclusion_le _))).trans
    (norm_toBesselPotentialSpaceCLM_neg_le_of_forall_integral_inner_le 1 g hM fun φ ↦ by
      simpa [g] using h φ)

/-- Weighted `H⁻¹` dual-norm estimate on a chart with smooth strictly positive density `ρ`. -/
theorem norm_quantizeSobolev_one_le_of_forall_weighted_integral_inner_le
    {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {a_loc : Symbol n V V 2} (ha_supp : a_loc.HasCompactSpatialSupport)
    (haK : ∀ x ∉ K, ∀ ξ, a_loc.coefficient (x, ξ) = 0)
    {ρ : CoordinateSpace n → ℝ} (hρ_sm : ContDiffOn ℝ ∞ ρ U) (hρ_pos : ∀ x ∈ U, 0 < ρ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓢(CoordinateSpace n, V)) (M : ℝ), 0 ≤ M →
      (∀ φ : 𝓢(CoordinateSpace n, V),
        HasCompactSupport (φ : CoordinateSpace n → V) →
        tsupport (φ : CoordinateSpace n → V) ⊆ U →
        ‖∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (φ x) * (ρ x : ℂ)‖ ≤
          M * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖) →
      ‖a_loc.quantizeSobolev ha_supp 1 (SchwartzMap.toBesselPotentialSpaceCLM 1 2 f)‖ ≤ C * M := by
  obtain ⟨η, hη_sm, hη_comp, hηU, _, hη_one⟩ := exists_smooth_bump_zero_one_nhds hU hK hKU
  let invρ_fun : CoordinateSpace n → ℂ := fun x ↦ ((η x * (ρ x)⁻¹ : ℝ) : ℂ)
  let κ : 𝓢(CoordinateSpace n, ℂ) := schwartzOfSmoothCompact invρ_fun
    (contDiff_ofReal_comp (contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU
      (hρ_sm.inv fun x hx ↦ (hρ_pos x hx).ne')))
    (hasCompactSupport_of_zero_imp hη_comp fun x hx ↦ by simp [invρ_fun, hx])
  refine ⟨‖BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace n) (F := V) 1 κ‖,
    norm_nonneg _, fun f M hM hbd ↦
      norm_quantizeSobolev_one_le_of_forall_integral_inner_le ha_supp f (by positivity) fun φ ↦ ?_⟩
  let ψ : 𝓢(CoordinateSpace n, V) := SchwartzMap.smulLeftCLM V (κ : CoordinateSpace n → ℂ) φ
  have hψ_apply : ∀ x, ψ x = κ x • φ x := fun x ↦
    SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth φ x
  have hψ_tsupp : tsupport (ψ : CoordinateSpace n → V) ⊆ tsupport η :=
    tsupport_subset_of_zero_imp fun x hx ↦ by simp [hψ_apply, κ, invρ_fun, hx]
  have hint_eq : ∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (φ x) =
      ∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (ψ x) * (ρ x : ℂ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    by_cases hxK : x ∈ K
    · have hρne : (ρ x : ℂ) ≠ 0 := by exact_mod_cast (hρ_pos x (hKU hxK)).ne'
      rw [hψ_apply, inner_smul_right]
      simp only [κ, schwartzOfSmoothCompact_apply, invρ_fun, hη_one.self_of_nhdsSet x hxK,
        one_mul, Complex.ofReal_inv]; ring_nf; rw [mul_inv_cancel₀ hρne, one_mul]
    · simp [quantizeSchwartzValue_def, haK x hxK]
  have hψ_clm : SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ =
      BesselPotentialSpace.smulLeftCLM 1 κ (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) := by
    refine BesselPotentialSpace.ext ?_; ext θ
    rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_smulLeftCLM,
      TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.coe_apply, SchwartzMap.coe_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [hψ_apply, SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth, smul_eq_mul,
      mul_comm (κ x), mul_smul]
  rw [hint_eq]
  calc ‖∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (ψ x) * (ρ x : ℂ)‖
      ≤ M * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ :=
        hbd ψ (hη_comp.of_isClosed_subset isClosed_closure hψ_tsupp) (hψ_tsupp.trans hηU)
    _ ≤ M * (‖BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace n) (F := V) 1 κ‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖) :=
        mul_le_mul_of_nonneg_left (by rw [hψ_clm]; exact ContinuousLinearMap.le_opNorm _ _) hM
    _ = (‖BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace n) (F := V) 1 κ‖ * M) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by ring

end DualNormBounds
/-! ### Section 4: Formal Adjoint, Commutator Lemma, and Weak-to-Smooth Elliptic Regularity -/
section WeakRegularity
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Principal coefficient of the formal Lebesgue adjoint of `secondOrderDiffOp A B C`. -/
def formalAdjointA (A : CoordinateSpace n → Fin n → Fin n → ℝ) :
    CoordinateSpace n → Fin n → Fin n → ℝ := fun x j k ↦ A x k j

/-- First-order coefficient of the formal Lebesgue adjoint of `secondOrderDiffOp A B C`. -/
def formalAdjointB (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) : CoordinateSpace n → Fin n → (V →L[ℂ] V) :=
  fun x j ↦ -(∑ k : Fin n,
      ((lineDeriv ℝ (fun y ↦ A y k j + A y j k) x (coordBasis k) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ V) - (B x j).adjoint

/-- Zeroth-order coefficient of the formal Lebesgue adjoint of `secondOrderDiffOp A B C`. -/
def formalAdjointC (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V)) :
    CoordinateSpace n → (V →L[ℂ] V) :=
  fun x ↦ -(∑ j : Fin n, ∑ k : Fin n,
      ((lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z j k) y (coordBasis j)) x
        (coordBasis k) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) -
    (∑ j : Fin n, lineDeriv ℝ (fun y ↦ (B y j).adjoint) x (coordBasis j)) + (C x).adjoint

/-- Pointwise evaluation of `formalAdjointA`. -/
@[simp] theorem formalAdjointA_apply (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (x : CoordinateSpace n) (j k : Fin n) : formalAdjointA A x j k = A x k j := rfl

variable (V) in
private def innerBilinR : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂ {
    toFun := fun u ↦ {
      toFun := fun v ↦ inner ℂ u v, map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
          smul_eq_mul] }
    map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
    map_smul' := fun r u ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, smul_eq_mul] }
    1 fun u v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_inner_le_norm u v

omit [CompleteSpace V] in
private theorem integral_inner_lineDerivOp_left (f g : 𝓢(CoordinateSpace n, V))
    (v : CoordinateSpace n) : ∫ x, inner ℂ (∂_{v} f x) (g x) = -∫ x, inner ℂ (f x) (∂_{v} g x) :=
  neg_eq_iff_eq_neg.mp (SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure (CoordinateSpace n))) f g (innerBilinR V) v).symm

omit [CompleteSpace V] in
private theorem lineDeriv_smul_fun {a : CoordinateSpace n → ℝ} {f : CoordinateSpace n → V}
    {x v : CoordinateSpace n} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (fun y ↦ a y • f y) x v = lineDeriv ℝ a x v • f x + a x • lineDeriv ℝ f x v := by
  have hfd : HasFDerivAt (fun y ↦ a y • f y) (a x • fderiv ℝ f x +
      (fderiv ℝ a x).smulRight (f x)) x := ha.hasFDerivAt.smul hf.hasFDerivAt
  rw [(hfd.hasLineDerivAt v).lineDeriv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ha.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, add_comm]

omit [CompleteSpace V] in
private theorem lineDeriv_clm_apply_fun {T : CoordinateSpace n → (V →L[ℂ] V)}
    {f : CoordinateSpace n → V} {x v : CoordinateSpace n}
    (hT : DifferentiableAt ℝ T x) (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (fun y ↦ T y (f y)) x v = (lineDeriv ℝ T x v) (f x) + T x (lineDeriv ℝ f x v) := by
  let Rclm : (V →L[ℂ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hclm := (Rclm.hasFDerivAt.comp x hT.hasFDerivAt).clm_apply hf.hasFDerivAt
  change lineDeriv ℝ (fun y ↦ ((⇑Rclm ∘ T) y) (f y)) x v = _
  rw [(hclm.hasLineDerivAt v).lineDeriv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, Rclm,
    ContinuousLinearMap.coe_restrict_scalarsL', ContinuousLinearMap.coe_restrictScalars',
    hT.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, add_comm]; rfl

private theorem contDiff_lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CoordinateSpace n → F} (hf : ContDiff ℝ ∞ f) (v : CoordinateSpace n) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  rw [show (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v from
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiffOn_lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {f : CoordinateSpace n → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : CoordinateSpace n) :
    ContDiffOn ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).congr fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm
  exact (hfd.clm_apply contDiffOn_const).congr fun x hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).lineDeriv_eq_fderiv

omit [CompleteSpace V] in
private theorem integral_inner_secondOrder_ibp {a : CoordinateSpace n → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha_comp : HasCompactSupport a) (j k : Fin n)
    (φ ψ : 𝓢(CoordinateSpace n, V)) :
    -(∫ x, inner ℂ (a x • (∂_{coordBasis j} (∂_{coordBasis k} φ) x)) (ψ x)) =
      -(∫ x, inner ℂ (φ x)
        (a x • (∂_{coordBasis k} (∂_{coordBasis j} ψ) x) +
         lineDeriv ℝ a x (coordBasis j) • (∂_{coordBasis k} ψ x) +
         lineDeriv ℝ a x (coordBasis k) • (∂_{coordBasis j} ψ x) +
         lineDeriv ℝ (fun y ↦ lineDeriv ℝ a y (coordBasis j)) x (coordBasis k) • ψ x)) := by
  let aψ : 𝓢(CoordinateSpace n, V) :=
    schwartzOfSmoothCompact (fun x ↦ a x • ψ x) (ha.smul (ψ.smooth ⊤)) ha_comp.smul_right
  have h1 : ∫ x, inner ℂ (a x • (∂_{coordBasis j} (∂_{coordBasis k} φ) x)) (ψ x) =
      ∫ x, inner ℂ (∂_{coordBasis j} (∂_{coordBasis k} φ) x) (aψ x) :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [aψ, schwartzOfSmoothCompact_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal])
  rw [h1, integral_inner_lineDerivOp_left (∂_{coordBasis k} φ) aψ, neg_neg,
    integral_inner_lineDerivOp_left φ (∂_{coordBasis j} aψ)]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; congr 1
  have hd1 : ((∂_{coordBasis j} aψ : 𝓢(CoordinateSpace n, V)) : CoordinateSpace n → V) =
      fun y ↦ lineDeriv ℝ a y (coordBasis j) • ψ y + a y • (∂_{coordBasis j} ψ y) :=
    funext fun y ↦ by
      rw [SchwartzMap.lineDerivOp_apply,
        show (aψ : CoordinateSpace n → V) = fun z ↦ a z • ψ z from
          funext fun z ↦ schwartzOfSmoothCompact_apply _ _ _ z,
        lineDeriv_smul_fun (ha.differentiable (by simp) y) ψ.differentiableAt,
        SchwartzMap.lineDerivOp_apply]
  have hda := contDiff_lineDeriv ha (coordBasis j)
  have hd_t1 : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ a y (coordBasis j) • ψ y) x :=
    (hda.differentiable (by simp) x).smul ψ.differentiableAt
  have hd_t2 : DifferentiableAt ℝ (fun y ↦ a y • (∂_{coordBasis j} ψ y)) x :=
    (ha.differentiable (by simp) x).smul (∂_{coordBasis j} ψ).differentiableAt
  rw [SchwartzMap.lineDerivOp_apply, hd1, lineDeriv_add_fun hd_t1 hd_t2,
    lineDeriv_smul_fun (hda.differentiable (by simp) x) ψ.differentiableAt,
    lineDeriv_smul_fun (ha.differentiable (by simp) x) (∂_{coordBasis j} ψ).differentiableAt,
    ← SchwartzMap.lineDerivOp_apply, ← SchwartzMap.lineDerivOp_apply]; abel

private theorem integral_inner_firstOrder_ibp {B : CoordinateSpace n → (V →L[ℂ] V)}
    (hB : ContDiff ℝ ∞ B) (hB_comp : HasCompactSupport B) (j : Fin n)
    (φ ψ : 𝓢(CoordinateSpace n, V)) :
    ∫ x, inner ℂ (B x (∂_{coordBasis j} φ x)) (ψ x) =
      -(∫ x, inner ℂ (φ x)
        ((lineDeriv ℝ (fun y ↦ (B y).adjoint) x (coordBasis j)) (ψ x) +
         (B x).adjoint (∂_{coordBasis j} ψ x))) := by
  have hBadj_sm := contDiff_adjoint_comp hB
  let bψ : 𝓢(CoordinateSpace n, V) :=
    schwartzOfSmoothCompact (fun y ↦ (B y).adjoint (ψ y))
      (contDiff_clm_apply hBadj_sm (ψ.smooth ⊤))
      (hasCompactSupport_of_zero_imp hB_comp fun x hx ↦ by simp [hx])
  have h1 : ∫ x, inner ℂ (B x (∂_{coordBasis j} φ x)) (ψ x) =
      ∫ x, inner ℂ (∂_{coordBasis j} φ x) (bψ x) :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [bψ, schwartzOfSmoothCompact_apply, ContinuousLinearMap.adjoint_inner_right])
  rw [h1, integral_inner_lineDerivOp_left φ bψ]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; congr 1
  rw [SchwartzMap.lineDerivOp_apply,
    show (bψ : CoordinateSpace n → V) = fun y ↦ (B y).adjoint (ψ y) from
      funext fun y ↦ schwartzOfSmoothCompact_apply _ _ _ y,
    lineDeriv_clm_apply_fun (hBadj_sm.differentiable (by simp) x) ψ.differentiableAt,
    SchwartzMap.lineDerivOp_apply]

/-- Integration by parts for second-order differential operators with smooth compactly supported
coefficients. -/
theorem integral_inner_secondOrderDiffOp_eq (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C)
    (hA_comp : ∀ j k, HasCompactSupport (fun x ↦ A x j k))
    (hB_comp : ∀ j, HasCompactSupport (fun x ↦ B x j))
    (hC_comp : HasCompactSupport C) (φ ψ : 𝓢(CoordinateSpace n, V)) :
    ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (ψ x) =
      ∫ x, inner ℂ (φ x)
        (secondOrderDiffOp (formalAdjointA A) (formalAdjointB A B) (formalAdjointC A B C)
          (ψ : CoordinateSpace n → V) x) := by
  have hIntL : ∀ {g : CoordinateSpace n → V}, Continuous g → HasCompactSupport g →
      Integrable fun x ↦ inner ℂ (g x) (ψ x) := fun hg hgc ↦
    (hg.inner ψ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp hgc fun x hx ↦ by simp [hx])
  have hIntR : ∀ {g : CoordinateSpace n → V}, Continuous g → HasCompactSupport g →
      Integrable fun x ↦ inner ℂ (φ x) (g x) := fun hg hgc ↦
    (φ.continuous.inner hg).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp hgc fun x hx ↦ by simp [hx])
  have hIA := fun j k ↦ (hIntL ((hA j k).continuous.smul
    (∂_{coordBasis j} (∂_{coordBasis k} φ)).continuous) (hA_comp j k).smul_right).neg
  have hIB := fun j ↦ hIntL ((hB j).continuous.clm_apply (∂_{coordBasis j} φ).continuous)
    (hasCompactSupport_of_zero_imp (hB_comp j) fun x hx ↦ by simp [hx])
  have hIC := hIntL (hC.continuous.clm_apply φ.continuous)
    (hasCompactSupport_of_zero_imp hC_comp fun x hx ↦ by simp [hx])
  have hIRA := fun j k ↦ by
    have h1 := (contDiff_lineDeriv (hA j k) (coordBasis j)).continuous
    have h2 := (contDiff_lineDeriv (hA j k) (coordBasis k)).continuous
    have h3 := (contDiff_lineDeriv (contDiff_lineDeriv (hA j k) (coordBasis j))
      (coordBasis k)).continuous
    have hc1 := hasCompactSupport_lineDeriv (hA_comp j k) (coordBasis j)
    have hc2 := hasCompactSupport_lineDeriv (hA_comp j k) (coordBasis k)
    have hc3 := hasCompactSupport_lineDeriv hc1 (coordBasis k)
    exact (hIntR (((((hA j k).continuous.smul (∂_{coordBasis k} (∂_{coordBasis j} ψ)).continuous)
      |>.add (h1.smul (∂_{coordBasis k} ψ).continuous)).add
      (h2.smul (∂_{coordBasis j} ψ).continuous)).add (h3.smul ψ.continuous))
      (((((hA_comp j k).smul_right).add hc1.smul_right).add hc2.smul_right).add hc3.smul_right)).neg
  have hIRB := fun j ↦ by
    have hBs := contDiff_adjoint_comp (hB j)
    have hBc : HasCompactSupport (fun x ↦ (B x j).adjoint) :=
      hasCompactSupport_of_zero_imp (hB_comp j) fun x hx ↦ by rw [hx, map_zero]
    exact (hIntR (((contDiff_lineDeriv hBs (coordBasis j)).continuous.clm_apply ψ.continuous).add
        (hBs.continuous.clm_apply (∂_{coordBasis j} ψ).continuous))
      ((hasCompactSupport_of_zero_imp (hasCompactSupport_lineDeriv hBc (coordBasis j))
          fun x hx ↦ by rw [hx, zero_apply]).add
        (hasCompactSupport_of_zero_imp hBc fun x hx ↦ by rw [hx, zero_apply]))).neg
  have hIRC := hIntR ((contDiff_adjoint_comp hC).continuous.clm_apply ψ.continuous)
    (hasCompactSupport_of_zero_imp hC_comp fun x hx ↦ by simp [hx])
  have hL : ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (ψ x) =
      (∑ j : Fin n, ∑ k : Fin n, -(∫ x, inner ℂ
        (A x j k • (∂_{coordBasis j} (∂_{coordBasis k} φ) x)) (ψ x))) +
      (∑ j : Fin n, ∫ x, inner ℂ (B x j (∂_{coordBasis j} φ x)) (ψ x)) +
      ∫ x, inner ℂ (φ x) ((C x).adjoint (ψ x)) := by
    have hpt : ∀ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (ψ x) =
        (∑ j : Fin n, ∑ k : Fin n, -(inner ℂ (A x j k • (∂_{coordBasis j}
          (∂_{coordBasis k} φ) x)) (ψ x))) +
        (∑ j : Fin n, inner ℂ (B x j (∂_{coordBasis j} φ x)) (ψ x)) +
        inner ℂ (C x (φ x)) (ψ x) := fun x ↦ by
      simp only [secondOrderDiffOp_schwartz, inner_add_left, inner_neg_left, sum_inner,
        ← Finset.sum_neg_distrib]
    simp_rw [hpt]
    rw [integral_three_finset_sum (fun j k x ↦ -(inner ℂ (A x j k •
      (∂_{coordBasis j} (∂_{coordBasis k} φ) x)) (ψ x))) _ _ hIA hIB hIC]
    simp_rw [integral_neg]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm)
  rw [hL]
  simp_rw [fun j k ↦ integral_inner_secondOrder_ibp (hA j k) (hA_comp j k) j k φ ψ,
    fun j ↦ integral_inner_firstOrder_ibp (hB j) (hB_comp j) j φ ψ, ← integral_neg]
  rw [← integral_three_finset_sum (fun j k x ↦ -(inner ℂ (φ x)
      (A x j k • (∂_{coordBasis k} (∂_{coordBasis j} ψ) x) +
       lineDeriv ℝ (fun y ↦ A y j k) x (coordBasis j) • (∂_{coordBasis k} ψ x) +
       lineDeriv ℝ (fun y ↦ A y j k) x (coordBasis k) • (∂_{coordBasis j} ψ x) +
       lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ A z j k) y (coordBasis j)) x
         (coordBasis k) • ψ x)))
    (fun j x ↦ -(inner ℂ (φ x) ((lineDeriv ℝ (fun y ↦ (B y j).adjoint) x (coordBasis j)) (ψ x) +
      (B x j).adjoint (∂_{coordBasis j} ψ x)))) _ hIRA hIRB hIRC]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [secondOrderDiffOp_schwartz]
  simp only [formalAdjointA, formalAdjointB, formalAdjointC, add_apply, sub_apply, neg_apply,
    sum_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul,
    ← inner_neg_right, ← inner_sum, ← inner_add_right]; congr 1
  have hadd_ld : ∀ j k : Fin n, lineDeriv ℝ (fun y ↦ A y k j + A y j k) x (coordBasis k) =
      lineDeriv ℝ (fun y ↦ A y k j) x (coordBasis k) +
      lineDeriv ℝ (fun y ↦ A y j k) x (coordBasis k) := fun j k ↦
    lineDeriv_add_fun ((hA k j).differentiable (by simp) x) ((hA j k).differentiable (by simp) x)
  simp_rw [hadd_ld, add_smul, neg_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]; simp only [Finset.sum_add_distrib, neg_add]
  rw [Finset.sum_comm (f := fun j k : Fin n ↦ A x j k • (∂_{coordBasis k} (∂_{coordBasis j} ψ) x)),
    Finset.sum_comm (f := fun j k : Fin n ↦
      lineDeriv ℝ (fun y ↦ A y j k) x (coordBasis j) • (∂_{coordBasis k} ψ x))]; abel

/-- On `H⁰`, `BesselPotentialSpace.smulLeftCLM 0 ψ` acts on `L²` representatives pointwise a.e. -/
theorem coeFn_toLp_smulLeftCLM_zero (ψ : 𝓢(CoordinateSpace n, ℂ))
    (u : H^{0}(CoordinateSpace n, V)) :
    (BesselPotentialSpace.smulLeftCLM 0 ψ u).toLp =ᵐ[volume] fun x ↦ ψ x • u.toLp x := by
  have hbd : ∀ x, ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := fun x ↦ by
    simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 ψ x
  have hmem : MemLp (fun x ↦ ψ x • u.toLp x) 2 (volume : Measure (CoordinateSpace n)) :=
    ((Lp.memLp u.toLp).norm.const_mul (SchwartzMap.seminorm ℂ 0 0 ψ)).mono'
      (ψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.toLp))
      (.of_forall fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))
  have heq : (BesselPotentialSpace.smulLeftCLM 0 ψ u).toLp = hmem.toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := V)
      (μ := (volume : Measure (CoordinateSpace n))) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]; ext θ
    have h0 : ∀ w : H^{0}(CoordinateSpace n, V),
        (w.toLp : 𝓢'(CoordinateSpace n, V)) = w.toDistr := fun w ↦ by
      have hb := w.bessel_toDistr_eq_toLp
      rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at hb
      exact hb.symm
    rw [h0, BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
      ← h0, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_); dsimp only
    rw [hx, SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul,
      mul_comm (ψ x), mul_smul]
  rw [heq]; exact hmem.coeFn_toLp

/-- Order-`1` commutator of a compactly supported order-`2` classical symbol with `smulLeftCLM`. -/
theorem exists_commutator_symbol_smulLeftCLM
    {a_loc : ClassicalSymbol n V V 2} (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ)) :
    ∃ (c : Symbol n V V 1) (hc_supp : c.HasCompactSpatialSupport),
      ∀ (s : ℝ) (w : H^{s}(CoordinateSpace n, V)),
        a_loc.toSymbol.quantizeSobolev ha_supp s (BesselPotentialSpace.smulLeftCLM s χ w) =
          BesselPotentialSpace.smulLeftCLM (s - 2) χ (a_loc.toSymbol.quantizeSobolev ha_supp s w) +
            BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (c.quantizeSobolev hc_supp s w) := by
  let Mχ : ClassicalSymbol n V V 0 := ClassicalSymbol.ofSpatialSchwartz V χ
  have hMχ_eq : Mχ.toSymbol = Symbol.ofSpatialSchwartz V χ :=
    ClassicalSymbol.toSymbol_ofSpatialSchwartz χ
  have hMχ : Mχ.toSymbol.HasCompactSpatialSupport := by
    rw [hMχ_eq]; exact Symbol.hasCompactSpatialSupport_ofSpatialSchwartz V hχ
  have hcomm_pr : ∀ z, (a_loc.principal.coefficient z).comp (Mχ.principal.coefficient z) =
      (Mχ.principal.coefficient z).comp (a_loc.principal.coefficient z) := by
    rintro ⟨x, ξ⟩; rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero χ x hξ]; ext v; simp
  obtain ⟨c_cl, hc_cl_eq, _⟩ :=
    ClassicalSymbol.exists_inclusion_eq_sharpCommutator a_loc Mχ ha_supp hMχ hcomm_pr
  let s1 := a_loc.toSymbol.sharp Mχ.toSymbol hMχ; let s2 := Mχ.toSymbol.sharp a_loc.toSymbol ha_supp
  have hs1 : s1.HasCompactSpatialSupport := ha_supp.sharp hMχ
  have hs2 : s2.HasCompactSpatialSupport := hMχ.sharp ha_supp
  have hc_coeff : ∀ z, c_cl.toSymbol.coefficient z = s1.coefficient z - s2.coefficient z :=
    fun z ↦ by
      simpa [s1, s2, ClassicalSymbol.coefficient_toSymbol_sharpCommutator] using
        congrArg (fun s : ClassicalSymbol n V V (2 + 0) ↦ s.toSymbol.coefficient z) hc_cl_eq
  have hc_cl_supp : c_cl.toSymbol.HasCompactSpatialSupport :=
    (hs1.sub (hs2.inclusion (le_of_eq (by norm_num : (0 : ℝ) + 2 = 2 + 0)))).of_coefficient_eq
      (funext fun z ↦ by simp [hc_coeff])
  let c : Symbol n V V 1 :=
    Symbol.inclusion (le_of_eq (by norm_num : (2 : ℝ) + 0 - 1 = 1)) c_cl.toSymbol
  have hc_supp : c.HasCompactSpatialSupport := hc_cl_supp.inclusion _
  refine ⟨c, hc_supp, fun s w ↦ ?_⟩
  have hsm_eq : ∀ (r : ℝ) (v : H^{r}(CoordinateSpace n, V)),
      BesselPotentialSpace.smulLeftCLM r χ v =
        BesselPotentialSpace.inclusion ((sub_zero r).symm.le : r ≤ r - 0)
          (Mχ.toSymbol.quantizeSobolev hMχ r v) := fun r v ↦ by
    have hq := (DFunLike.congr_fun
      (Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM (V := V) hχ r) v).symm
    simp only [ContinuousLinearMap.comp_apply, ← hMχ_eq] at hq; exact hq
  have hop : a_loc.toSymbol.quantizeSobolev ha_supp s ∘L BesselPotentialSpace.smulLeftCLM s χ =
      BesselPotentialSpace.smulLeftCLM (s - 2) χ ∘L a_loc.toSymbol.quantizeSobolev ha_supp s +
        BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) ∘L
          c.quantizeSobolev hc_supp s := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
      BesselPotentialSpace.ext ?_; ext φ
    have h1 : (a_loc.toSymbol.quantizeSobolev ha_supp s (BesselPotentialSpace.smulLeftCLM s χ
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u))).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue s1.coefficient u x := by
      have hic := DFunLike.congr_fun
        (Symbol.inclusion_comp_quantizeSobolev ha_supp ((sub_zero s).symm.le : s ≤ s - 0))
        (Mχ.toSymbol.quantizeSobolev hMχ s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u))
      have hsh := DFunLike.congr_fun (Symbol.quantizeSobolev_sharp_algebra ha_supp hMχ s)
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
      simp only [ContinuousLinearMap.comp_apply] at hic hsh
      rw [hsm_eq s, ← hic, hsh, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_inclusion,
        Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    have h2 : (BesselPotentialSpace.smulLeftCLM (s - 2) χ (a_loc.toSymbol.quantizeSobolev ha_supp s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u))).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue s2.coefficient u x := by
      have hsh := DFunLike.congr_fun (Symbol.quantizeSobolev_sharp_algebra hMχ ha_supp s)
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
      simp only [ContinuousLinearMap.comp_apply] at hsh
      rw [hsm_eq (s - 2), hsh, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_inclusion,
        Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    simp only [add_apply, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_inclusion,
      Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    have hi2 : Integrable fun x ↦ φ x • quantizeSchwartzValue s2.coefficient u x :=
      (φ.continuous.smul (s2.contDiff_quantizeSchwartzValue u).continuous)
        |>.integrable_of_hasCompactSupport (hs2.hasCompactSupport_quantizeSchwartzValue u).smul_left
    have hi3 : Integrable fun x ↦ φ x • quantizeSchwartzValue c.coefficient u x :=
      (φ.continuous.smul (c.contDiff_quantizeSchwartzValue u).continuous)
        |>.integrable_of_hasCompactSupport
          (hc_supp.hasCompactSupport_quantizeSchwartzValue u).smul_left
    rw [h1, h2, ← integral_add hi2 hi3]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [← smul_add]; congr 1
    obtain ⟨C1, -, hC1⟩ := Symbol.isUniform_iff.mp hs1.isUniform [] []
    obtain ⟨C2, -, hC2⟩ := Symbol.isUniform_iff.mp hs2.isUniform [] []
    have hq_sub : quantizeSchwartzValue c.coefficient u x =
        quantizeSchwartzValue s1.coefficient u x - quantizeSchwartzValue s2.coefficient u x := by
      rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, quantizeSchwartzValue_def,
        ← integral_sub (integrable_quantizeSchwartzValue_integrand (m := (2 : ℝ))
          (s1.continuous_coefficient_slice x).aestronglyMeasurable
          (fun ξ ↦ by simpa using hC1 x ξ) (𝓕 u))
        (integrable_quantizeSchwartzValue_integrand (m := (2 : ℝ))
          (s2.continuous_coefficient_slice x).aestronglyMeasurable
          (fun ξ ↦ by simpa using hC2 x ξ) (𝓕 u))]
      congr 1; funext ζ; simp [c, hc_coeff, sub_apply, smul_sub]
    rw [hq_sub, add_sub_cancel]
  simpa only [ContinuousLinearMap.comp_apply, add_apply] using DFunLike.congr_fun hop w

private theorem continuous_toDistr_apply {s : ℝ} (θ : 𝓢(CoordinateSpace n, ℂ)) :
    Continuous (fun u : H^{s}(CoordinateSpace n, V) ↦ u.toDistr θ) := by
  rw [show (fun u : H^{s}(CoordinateSpace n, V) ↦ u.toDistr θ) =
      fun u ↦ (ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing s 2 2 u
        (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 θ) from
    funext fun u ↦ BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 u θ]
  exact (((ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing s 2 2).flip
    (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 θ)).continuous

private theorem contDiffOn_formalAdjointB {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ} {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)}
    (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ A x j k) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun x ↦ B x j) U) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ formalAdjointB A B x j) U :=
  (ContDiffOn.sum fun k _ ↦ (contDiffOn_ofReal_comp
    (contDiffOn_lineDeriv hU ((hA k j).add (hA j k)) _)).smul contDiffOn_const).neg.sub
    (contDiffOn_adjoint_comp (hB j))

private theorem contDiffOn_formalAdjointC {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ} {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)}
    {C : CoordinateSpace n → (V →L[ℂ] V)} (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ A x j k) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun x ↦ B x j) U) (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (formalAdjointC A B C) U :=
  ((ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ (contDiffOn_ofReal_comp
      (contDiffOn_lineDeriv hU (contDiffOn_lineDeriv hU (hA j k) _) _)).smul
      contDiffOn_const).neg.sub
    (ContDiffOn.sum fun j _ ↦ contDiffOn_lineDeriv hU (contDiffOn_adjoint_comp (hB j)) _)).add
    (contDiffOn_adjoint_comp hC)

private theorem contDiff_formalAdjointB
    {A : CoordinateSpace n → Fin n → Fin n → ℝ} {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)}
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k)) (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j))
    (j : Fin n) : ContDiff ℝ ∞ (fun x ↦ formalAdjointB A B x j) :=
  (ContDiff.sum fun k _ ↦ (contDiff_ofReal_comp
    (contDiff_lineDeriv ((hA k j).add (hA j k)) _)).smul contDiff_const).neg.sub
    (contDiff_adjoint_comp (hB j))

private theorem contDiff_formalAdjointC
    {A : CoordinateSpace n → Fin n → Fin n → ℝ} {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)}
    {C : CoordinateSpace n → (V →L[ℂ] V)} (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ B x j)) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (formalAdjointC A B C) :=
  ((ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ (contDiff_ofReal_comp
      (contDiff_lineDeriv (contDiff_lineDeriv (hA j k) _) _)).smul contDiff_const).neg.sub
    (ContDiff.sum fun j _ ↦ contDiff_lineDeriv (contDiff_adjoint_comp (hB j)) _)).add
    (contDiff_adjoint_comp hC)

private theorem inner_toDistr_quantizeSobolev_zero_formalAdjoint
    {η : CoordinateSpace n → ℝ} (hη_comp : HasCompactSupport η)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ}
    {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)} {C : CoordinateSpace n → (V →L[ℂ] V)}
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ η x * A x j k))
    (hB : ∀ j, ContDiff ℝ ∞ (fun x ↦ η x • B x j)) (hC : ContDiff ℝ ∞ (fun x ↦ η x • C x))
    {a_loc : ClassicalSymbol n V V 2} (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    (ha_eq : ∀ u : 𝓢(CoordinateSpace n, V), ∀ x,
      quantizeSchwartzValue a_loc.toSymbol.coefficient u x =
        secondOrderDiffOp (formalAdjointA (fun y j k ↦ η y * A y j k))
          (formalAdjointB (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j))
          (formalAdjointC (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j) (fun y ↦ η y • C y))
          (u : CoordinateSpace n → V) x)
    (w₀ : H^{0}(CoordinateSpace n, V)) (θ : 𝓢(CoordinateSpace n, ℂ)) (v_vec : V) :
    inner ℂ v_vec ((a_loc.toSymbol.quantizeSobolev ha_supp 0 w₀).toDistr θ) =
      ∫ x, inner ℂ (secondOrderDiffOp (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j)
        (fun y ↦ η y • C y) (SchwartzMap.postcompCLM
          ((((ContinuousLinearMap.id ℂ ℂ).smulRight v_vec).restrictScalars ℝ).comp
            Complex.conjCLE.toContinuousLinearMap) θ : CoordinateSpace n → V) x) (w₀.toLp x) := by
  let L : ℂ →L[ℝ] V := (((ContinuousLinearMap.id ℂ ℂ).smulRight v_vec).restrictScalars ℝ).comp
    Complex.conjCLE.toContinuousLinearMap
  let φ : 𝓢(CoordinateSpace n, V) := SchwartzMap.postcompCLM L θ
  let Pφ : CoordinateSpace n → V :=
    secondOrderDiffOp (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j) (fun y ↦ η y • C y) ⇑φ
  have hPφ_eq : Pφ = fun x ↦ -(∑ j : Fin n, ∑ k : Fin n,
      (η x * A x j k) • (∂_{coordBasis j} (∂_{coordBasis k} φ) x)) +
    (∑ j : Fin n, (η x • B x j) (∂_{coordBasis j} φ x)) + (η x • C x) (φ x) :=
    funext fun x ↦ secondOrderDiffOp_schwartz _ _ _ φ x
  have hPφ_cont : Continuous Pφ := by
    rw [hPφ_eq]
    exact (((ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
        (hA j k).smul ((∂_{coordBasis j} (∂_{coordBasis k} φ)).smooth ⊤)).neg.add
      (ContDiff.sum fun j _ ↦ contDiff_clm_apply (hB j) ((∂_{coordBasis j} φ).smooth ⊤))).add
      (contDiff_clm_apply hC (φ.smooth ⊤))).continuous
  have hPφ_mem : MemLp Pφ 2 (volume : Measure (CoordinateSpace n)) :=
    hPφ_cont.memLp_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp hη_comp fun x hx ↦ by
        simp [Pφ, secondOrderDiffOp_smul_coeffs, hx])
  have hrhs_eq : ∀ w : H^{0}(CoordinateSpace n, V), (∫ x, inner ℂ (Pφ x) (w.toLp x)) =
      inner ℂ (hPφ_mem.toLp Pφ) (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V 0 2 w) :=
    fun w ↦ by
      rw [L2.inner_def]
      exact integral_congr_ae (hPφ_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, BesselPotentialSpace.toLpₗᵢ_apply])
  change _ = ∫ x, inner ℂ (Pφ x) (w₀.toLp x); rw [hrhs_eq w₀]
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) 0
      ENNReal.ofNat_ne_top).induction_on w₀
    (isClosed_eq
      (continuous_const.inner
        ((continuous_toDistr_apply θ).comp (a_loc.toSymbol.quantizeSobolev ha_supp 0).continuous))
      (continuous_const.inner (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V 0 2).continuous))
    fun u ↦ ?_
  rw [← hrhs_eq, Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  have hint_u : Integrable fun x ↦ θ x • quantizeSchwartzValue a_loc.toSymbol.coefficient u x :=
    (θ.continuous.smul (a_loc.toSymbol.contDiff_quantizeSchwartzValue u).continuous)
      |>.integrable_of_hasCompactSupport
        ((ha_supp.hasCompactSupport_quantizeSchwartzValue u).smul_left)
  have hL : ∫ x, inner ℂ v_vec (θ x • quantizeSchwartzValue a_loc.toSymbol.coefficient u x) =
      ∫ x, inner ℂ (φ x) (secondOrderDiffOp (formalAdjointA (fun y j k ↦ η y * A y j k))
        (formalAdjointB (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j))
        (formalAdjointC (fun y j k ↦ η y * A y j k) (fun y j ↦ η y • B y j) (fun y ↦ η y • C y))
        (u : CoordinateSpace n → V) x) :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [φ, L, SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        ha_eq u x, inner_smul_left, inner_smul_right, starRingEnd_self_apply])
  have hR : ∫ x, inner ℂ (Pφ x) ((SchwartzMap.toBesselPotentialSpaceCLM 0 2 u).toLp x) =
      ∫ x, inner ℂ (Pφ x) (u x) := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    exact integral_congr_ae ((u.coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
  have hcomm_in : inner ℂ v_vec
      (∫ x, θ x • quantizeSchwartzValue a_loc.toSymbol.coefficient u x) =
      ∫ x, inner ℂ v_vec (θ x • quantizeSchwartzValue a_loc.toSymbol.coefficient u x) := by
    simpa only [innerSL_apply_apply] using ((innerSL ℂ v_vec).integral_comp_comm hint_u).symm
  rw [hcomm_in, hL, hR]
  exact (integral_inner_secondOrderDiffOp_eq _ _ _ hA hB hC (fun _ _ ↦ hη_comp.mul_right)
    (fun _ ↦ hη_comp.smul_right) hη_comp.smul_right φ u).symm

private theorem hasCompactSpatialSupport_formalAdjoint_loc
    {η : CoordinateSpace n → ℝ} (hη_comp : HasCompactSupport η)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ}
    {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)} {C : CoordinateSpace n → (V →L[ℂ] V)}
    (hA : ∀ j k, ContDiff ℝ ∞ (fun x ↦ formalAdjointA (fun y i l ↦ η y * A y i l) x j k))
    (hB : ∀ j, ContDiff ℝ ∞
      (fun x ↦ formalAdjointB (fun y i l ↦ η y * A y i l) (fun y i ↦ η y • B y i) x j))
    (hC : ContDiff ℝ ∞
      (formalAdjointC (fun y i l ↦ η y * A y i l) (fun y i ↦ η y • B y i) (fun y ↦ η y • C y))) :
    (secondOrderClassicalSymbol
      (formalAdjointA (fun y i l ↦ η y * A y i l))
      (formalAdjointB (fun y i l ↦ η y * A y i l) (fun y i ↦ η y • B y i))
      (formalAdjointC (fun y i l ↦ η y * A y i l) (fun y i ↦ η y • B y i) (fun y ↦ η y • C y))
      hA hB hC).toSymbol.HasCompactSpatialSupport := by
  refine hasCompactSpatialSupport_secondOrderClassicalSymbol _ _ _ hA hB hC hη_comp
    (fun x hx j k ↦ by simp [formalAdjointA, image_eq_zero_of_notMem_tsupport hx])
    (fun x hx j ↦ ?_) (fun x hx ↦ ?_)
  · have hld0 : ∀ k, lineDeriv ℝ (fun y ↦ η y * A y k j + η y * A y j k) x (coordBasis k) = 0 :=
      fun k ↦ lineDeriv_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (tsupport_subset_of_zero_imp (fun y hy ↦ by simp [hy]) h)) _
    simp [formalAdjointB, hld0, image_eq_zero_of_notMem_tsupport hx]
  · have hldA : ∀ j k, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ η z * A z j k) y (coordBasis j))
        x (coordBasis k) = 0 := fun j k ↦ by
      have hev : (fun y ↦ lineDeriv ℝ (fun z ↦ η z * A z j k) y (coordBasis j)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact lineDeriv_eq_zero_of_notMem_tsupport
          (fun h ↦ hy (tsupport_subset_of_zero_imp (fun z hz ↦ by simp [hz]) h)) _
      rw [hev.lineDeriv_eq, lineDeriv_zero_fun]
    have hldB : ∀ j, lineDeriv ℝ (fun y ↦ (η y • B y j).adjoint) x (coordBasis j) = 0 := fun j ↦
      lineDeriv_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (tsupport_subset_of_zero_imp (fun y hy ↦ by simp [hy]) h)) _
    simp [formalAdjointC, hldA, hldB, image_eq_zero_of_notMem_tsupport hx]

/-- Local interior `C^∞` regularity for weak solutions of second-order elliptic equations. -/
theorem exists_contDiff_ae_eq_of_weak_secondOrder_elliptic
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ}
    {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)}
    {C : CoordinateSpace n → (V →L[ℂ] V)} {f : CoordinateSpace n → V}
    (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ A x j k) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun x ↦ B x j) U)
    (hC : ContDiffOn ℝ ∞ C U) (hf : ContDiffOn ℝ ∞ f U)
    (hPos : ∀ x ∈ U, ∀ ξ : CoordinateSpace n, ξ ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k)
    {u₀ : H^{0}(CoordinateSpace n, V)}
    (hWeak : ∀ φ : 𝓢(CoordinateSpace n, V),
      HasCompactSupport (φ : CoordinateSpace n → V) →
      tsupport (φ : CoordinateSpace n → V) ⊆ U →
      ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (u₀.toLp x) =
        ∫ x, inner ℂ (φ x) (f x))
    {χ₀ : 𝓢(CoordinateSpace n, ℂ)} (hχ₀ : HasCompactSupport (χ₀ : CoordinateSpace n → ℂ))
    (hχ₀U : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U) :
    ∃ g : CoordinateSpace n → V, ContDiff ℝ ∞ g ∧
      ((BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀).toLp : CoordinateSpace n → V) =ᵐ[volume] g := by
  have hPosStar : ∀ x ∈ U, ∀ ξ : CoordinateSpace n, ξ ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, formalAdjointA A x j k * ξ j * ξ k := fun x hx ξ hξ ↦ by
    have hcomm : ∑ j : Fin n, ∑ k : Fin n, formalAdjointA A x j k * ξ j * ξ k =
        ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp [formalAdjointA]; ring
    rw [hcomm]; exact hPos x hx ξ hξ
  obtain ⟨a, _, η₀, ha_ell, _, _, _, hη₀U, _, hη₀_one, ha_one, _, _⟩ :=
    exists_global_elliptic_extension (V := V) hU (fun j k ↦ hA k j)
      (contDiffOn_formalAdjointB hU hA hB) (contDiffOn_formalAdjointC hU hA hB hC) hPosStar hχ₀ hχ₀U
  let U₀ : Set (CoordinateSpace n) := interior {y | η₀ y = 1}
  have hU₀_open : IsOpen U₀ := isOpen_interior
  have hχ₀_U₀ : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U₀ := fun x hx ↦
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet hx hη₀_one)
  have hU₀_sub_U : U₀ ⊆ U := fun x hx ↦
    hη₀U (subset_tsupport η₀ (by rw [Function.mem_support, interior_subset hx]; exact one_ne_zero))
  refine exists_contDiff_ae_eq_near_of_elliptic_bootstrap hU₀_open ha_ell ?_ hχ₀ hχ₀_U₀
  intro χ ψ hχ hψ hχU₀ hψU₀ hψ_one
  obtain ⟨η, hη_sm, hη_comp, hηU₀, _, hη_one⟩ := exists_smooth_bump_zero_one_nhds hU₀_open hψ hψU₀
  have hηU : tsupport η ⊆ U := hηU₀.trans hU₀_sub_U
  let A_loc := fun x j k ↦ η x * A x j k
  let B_loc := fun x j ↦ η x • B x j; let C_loc := fun x ↦ η x • C x
  have hA_loc := fun j k ↦ contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU (hA j k)
  have hB_loc := fun j ↦ contDiff_smul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU (hB j)
  have hC_loc := contDiff_smul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU hC
  have hA_loc_star : ∀ j k, ContDiff ℝ ∞ (fun x ↦ formalAdjointA A_loc x j k) :=
    fun j k ↦ hA_loc k j
  have hB_loc_star := contDiff_formalAdjointB hA_loc hB_loc
  have hC_loc_star := contDiff_formalAdjointC hA_loc hB_loc hC_loc
  let a_loc : ClassicalSymbol n V V 2 := secondOrderClassicalSymbol (formalAdjointA A_loc)
    (formalAdjointB A_loc B_loc) (formalAdjointC A_loc B_loc C_loc)
    hA_loc_star hB_loc_star hC_loc_star
  have ha_loc_supp : a_loc.toSymbol.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_formalAdjoint_loc hη_comp hA_loc_star hB_loc_star hC_loc_star
  obtain ⟨c, hc_supp, hcomm⟩ := exists_commutator_symbol_smulLeftCLM ha_loc_supp hχ
  have hχf_sm : ContDiff ℝ ∞ (fun x ↦ χ x • f x) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U
    · exact (χ.smooth ⊤).contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (show (fun y ↦ χ y • f y) =ᶠ[𝓝 x] 0 by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
          (fun h ↦ hx (hU₀_sub_U (hχU₀ h)))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy])
  let χf : 𝓢(CoordinateSpace n, V) :=
    schwartzOfSmoothCompact (fun x ↦ χ x • f x) hχf_sm hχ.smul_right
  have hsub_χψ : tsupport (χ : CoordinateSpace n → ℂ) ⊆ tsupport (ψ : CoordinateSpace n → ℂ) :=
    fun x hx ↦ subset_tsupport _ (by
      rw [Function.mem_support, hψ_one.self_of_nhdsSet x hx]; exact one_ne_zero)
  have ha_loc_near : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := fun x hx ↦ by
    have hη_x : ∀ᶠ y in 𝓝 x, η y = 1 := nhds_le_nhdsSet (hsub_χψ hx) hη_one
    filter_upwards [hη_x.eventually_nhds, hU₀_open.mem_nhds (hχU₀ hx)] with y hy_nhds hyU₀ ξ
    have hy1 : η y = 1 := hy_nhds.self_of_nhds
    have hBeq : ∀ j, formalAdjointB A_loc B_loc y j = formalAdjointB A B y j := fun j ↦ by
      have hld : ∀ k, lineDeriv ℝ (fun z ↦ A_loc z k j + A_loc z j k) y (coordBasis k) =
          lineDeriv ℝ (fun z ↦ A z k j + A z j k) y (coordBasis k) := fun k ↦
        Filter.EventuallyEq.lineDeriv_eq (hy_nhds.mono fun z hz ↦ by simp [A_loc, hz])
      simp [formalAdjointB, B_loc, hy1, hld]
    have hCeq : formalAdjointC A_loc B_loc C_loc y = formalAdjointC A B C y := by
      have hldA : ∀ j k, lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ A_loc w j k) z (coordBasis j))
          y (coordBasis k) =
          lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ A w j k) z (coordBasis j)) y (coordBasis k) :=
        fun j k ↦ Filter.EventuallyEq.lineDeriv_eq (hy_nhds.eventually_nhds.mono fun z hz ↦
          Filter.EventuallyEq.lineDeriv_eq (hz.mono fun w hw ↦ by simp [A_loc, hw]))
      have hldB : ∀ j, lineDeriv ℝ (fun z ↦ (B_loc z j).adjoint) y (coordBasis j) =
          lineDeriv ℝ (fun z ↦ (B z j).adjoint) y (coordBasis j) := fun j ↦
        Filter.EventuallyEq.lineDeriv_eq (hy_nhds.mono fun z hz ↦ by simp [B_loc, hz])
      simp [formalAdjointC, C_loc, hy1, hldA, hldB]
    rw [coefficient_toSymbol_secondOrderClassicalSymbol, ha_one y (interior_subset hyU₀) ξ]
    simp [formalAdjointA, A_loc, hy1, hBeq, hCeq]
  have h0_eq : BesselPotentialSpace.smulLeftCLM (0 - 2) χ
      (a_loc.toSymbol.quantizeSobolev ha_loc_supp 0 (BesselPotentialSpace.smulLeftCLM 0 ψ u₀)) =
      SchwartzMap.toBesselPotentialSpaceCLM (0 - 2) 2 χf := by
    refine BesselPotentialSpace.ext ?_; ext θ₀; refine ext_inner_left ℂ fun v_vec ↦ ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
      inner_toDistr_quantizeSobolev_zero_formalAdjoint hη_comp hA_loc hB_loc hC_loc ha_loc_supp
        (fun u x ↦ quantizeSchwartzValue_secondOrderClassicalSymbol _ _ _ hA_loc_star
          hB_loc_star hC_loc_star u x)]
    let L : ℂ →L[ℝ] V := (((ContinuousLinearMap.id ℂ ℂ).smulRight v_vec).restrictScalars ℝ).comp
      Complex.conjCLE.toContinuousLinearMap
    let φ : 𝓢(CoordinateSpace n, V) :=
      SchwartzMap.postcompCLM L (SchwartzMap.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) θ₀)
    have hφ_apply : ∀ x, φ x = star (χ x * θ₀ x) • v_vec := fun x ↦ by
      simp [φ, L, SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    have hφ_tsupp : tsupport (φ : CoordinateSpace n → V) ⊆ tsupport (χ : CoordinateSpace n → ℂ) :=
      tsupport_subset_of_zero_imp fun x hx ↦ by simp [hφ_apply, hx]
    have hStep1 : ∫ x, inner ℂ (secondOrderDiffOp A_loc B_loc C_loc (φ : CoordinateSpace n → V) x)
          ((BesselPotentialSpace.smulLeftCLM 0 ψ u₀).toLp x) =
        ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (u₀.toLp x) := by
      refine integral_congr_ae ((coeFn_toLp_smulLeftCLM_zero ψ u₀).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, secondOrderDiffOp_smul_coeffs]; dsimp only
      by_cases hxp : x ∈ tsupport (φ : CoordinateSpace n → V)
      · rw [hη_one.self_of_nhdsSet x (hsub_χψ (hφ_tsupp hxp)), one_smul,
          hψ_one.self_of_nhdsSet x (hφ_tsupp hxp), one_smul]
      · simp [secondOrderDiffOp_eq_zero_of_notMem_tsupport A B C hxp]
    rw [hStep1, hWeak φ (hχ.of_isClosed_subset isClosed_closure hφ_tsupp)
        ((hφ_tsupp.trans hχU₀).trans hU₀_sub_U),
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply]
    have hint_χf : Integrable fun x ↦ θ₀ x • χf x :=
      (θ₀.continuous.smul χf.continuous).integrable_of_hasCompactSupport ((hχ.smul_right).smul_left)
    have hcomm_in : inner ℂ v_vec (∫ x, θ₀ x • χf x) = ∫ x, inner ℂ v_vec (θ₀ x • χf x) := by
      simpa only [innerSL_apply_apply] using ((innerSL ℂ v_vec).integral_comp_comm hint_χf).symm
    rw [hcomm_in]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [hφ_apply]
    simp only [χf, schwartzOfSmoothCompact_apply, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_star]; ring
  refine ⟨a_loc, ha_loc_supp, c, hc_supp, χf, ha_loc_near, fun s hs v w hv hw ↦ ?_⟩
  have hmul_χψ : ∀ x, ψ x * χ x = χ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (χ : CoordinateSpace n → ℂ)
    · rw [hψ_one.self_of_nhdsSet x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hv_eq : v = BesselPotentialSpace.smulLeftCLM s χ w := by
    refine BesselPotentialSpace.ext ?_
    rw [← BesselPotentialSpace.toDistr_inclusion hs v,
      ← BesselPotentialSpace.toDistr_inclusion hs (BesselPotentialSpace.smulLeftCLM s χ w),
      inclusion_smulLeftCLM hs χ w, hv, hw]
    simp only [BesselPotentialSpace.toDistr_smulLeftCLM]
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply ψ.hasTemperateGrowth
      χ.hasTemperateGrowth, show ((ψ : CoordinateSpace n → ℂ) * (χ : CoordinateSpace n → ℂ)) =
        (χ : CoordinateSpace n → ℂ) from funext hmul_χψ]
  rw [hv_eq, hcomm s w]; congr 1; refine BesselPotentialSpace.ext ?_
  have hinc := DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev ha_loc_supp hs) w
  simp only [ContinuousLinearMap.comp_apply] at hinc
  have hstep : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) - 2 ≤ s - 2)
      (BesselPotentialSpace.smulLeftCLM (s - 2) χ
        (a_loc.toSymbol.quantizeSobolev ha_loc_supp s w)) =
      SchwartzMap.toBesselPotentialSpaceCLM (0 - 2) 2 χf := by
    rw [inclusion_smulLeftCLM (by linarith : (0 : ℝ) - 2 ≤ s - 2), hinc, hw, h0_eq]
  rw [← BesselPotentialSpace.toDistr_inclusion (by linarith : (0 : ℝ) - 2 ≤ s - 2), hstep,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- Weighted interior `C^∞` elliptic regularity on a coordinate chart with smooth positive
volume density `ρ`. -/
theorem exists_contDiff_ae_eq_of_weighted_weak_secondOrder_elliptic
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {A : CoordinateSpace n → Fin n → Fin n → ℝ}
    {B : CoordinateSpace n → Fin n → (V →L[ℂ] V)} {C : CoordinateSpace n → (V →L[ℂ] V)}
    {f : CoordinateSpace n → V} {ρ : CoordinateSpace n → ℝ}
    (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ A x j k) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun x ↦ B x j) U) (hC : ContDiffOn ℝ ∞ C U)
    (hf : ContDiffOn ℝ ∞ f U) (hρ_sm : ContDiffOn ℝ ∞ ρ U) (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    (hPos : ∀ x ∈ U, ∀ ξ : CoordinateSpace n, ξ ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, A x j k * ξ j * ξ k)
    {u₀ : H^{0}(CoordinateSpace n, V)}
    (hWeak : ∀ φ : 𝓢(CoordinateSpace n, V),
      HasCompactSupport (φ : CoordinateSpace n → V) → tsupport (φ : CoordinateSpace n → V) ⊆ U →
      ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (u₀.toLp x) *
          (ρ x : ℂ) = ∫ x, inner ℂ (φ x) (f x) * (ρ x : ℂ))
    {χ₀ : 𝓢(CoordinateSpace n, ℂ)} (hχ₀ : HasCompactSupport (χ₀ : CoordinateSpace n → ℂ))
    (hχ₀U : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U) :
    ∃ g : CoordinateSpace n → V, ContDiff ℝ ∞ g ∧
      ((BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀).toLp : CoordinateSpace n → V) =ᵐ[volume] g := by
  obtain ⟨η, hη_sm, hη_comp, hηU, _, hη_one⟩ := exists_smooth_bump_zero_one_nhds hU hχ₀ hχ₀U
  let U₀ : Set (CoordinateSpace n) := interior {y | η y = 1}
  have hχ₀_U₀ : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U₀ := fun x hx ↦
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet hx hη_one)
  have hU₀_sub_U : U₀ ⊆ U := fun x hx ↦
    hηU (subset_tsupport η (by rw [Function.mem_support, interior_subset hx]; exact one_ne_zero))
  let ηρ_fun : CoordinateSpace n → ℂ := fun x ↦ ((η x * ρ x : ℝ) : ℂ)
  let ψρ : 𝓢(CoordinateSpace n, ℂ) := schwartzOfSmoothCompact ηρ_fun
    (contDiff_ofReal_comp (contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU hρ_sm))
    (hasCompactSupport_of_zero_imp hη_comp fun x hx ↦ by simp [ηρ_fun, hx])
  let v₀ : H^{0}(CoordinateSpace n, V) := BesselPotentialSpace.smulLeftCLM 0 ψρ u₀
  have hv₀_weak : ∀ φ : 𝓢(CoordinateSpace n, V),
      HasCompactSupport (φ : CoordinateSpace n → V) → tsupport (φ : CoordinateSpace n → V) ⊆ U₀ →
      ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (v₀.toLp x) =
        ∫ x, inner ℂ (φ x) (ρ x • f x) := fun φ hφ_comp hφU₀ ↦ by
    have hL : ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (v₀.toLp x) =
        ∫ x, inner ℂ (secondOrderDiffOp A B C (φ : CoordinateSpace n → V) x) (u₀.toLp x) *
          (ρ x : ℂ) := by
      refine integral_congr_ae ((coeFn_toLp_smulLeftCLM_zero ψρ u₀).mono fun x hx ↦ ?_)
      dsimp only; rw [hx]
      by_cases hxp : x ∈ tsupport (φ : CoordinateSpace n → V)
      · rw [inner_smul_right]; simp only [ψρ, schwartzOfSmoothCompact_apply, ηρ_fun,
          show η x = 1 from interior_subset (hφU₀ hxp), one_mul]; ring
      · simp [secondOrderDiffOp_eq_zero_of_notMem_tsupport A B C hxp]
    have hR : ∫ x, inner ℂ (φ x) (f x) * (ρ x : ℂ) = ∫ x, inner ℂ (φ x) (ρ x • f x) :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, mul_comm]; rfl)
    rw [hL, hWeak φ hφ_comp (hφU₀.trans hU₀_sub_U), hR]
  obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := exists_contDiff_ae_eq_of_weak_secondOrder_elliptic isOpen_interior
    (fun j k ↦ (hA j k).mono hU₀_sub_U) (fun j ↦ (hB j).mono hU₀_sub_U) (hC.mono hU₀_sub_U)
    ((hρ_sm.mono hU₀_sub_U).smul (hf.mono hU₀_sub_U))
    (fun x hx ↦ hPos x (hU₀_sub_U hx)) hv₀_weak hχ₀ hχ₀_U₀
  let invρ_fun : CoordinateSpace n → ℝ := fun x ↦ η x * (ρ x)⁻¹
  refine ⟨fun x ↦ invρ_fun x • g₁ x,
    (contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU
      (hρ_sm.inv fun x hx ↦ (hρ_pos x hx).ne')).smul hg₁_sm, ?_⟩
  have hsm_ae : (BesselPotentialSpace.smulLeftCLM 0 χ₀ v₀).toLp =ᵐ[volume]
      fun x ↦ (χ₀ x * ψρ x) • u₀.toLp x := by
    filter_upwards [coeFn_toLp_smulLeftCLM_zero χ₀ v₀, coeFn_toLp_smulLeftCLM_zero ψρ u₀]
      with x h1 h2; rw [h1, h2, mul_smul]
  filter_upwards [coeFn_toLp_smulLeftCLM_zero χ₀ u₀, hg₁_ae, hsm_ae] with x h1 h2 h3
  rw [h1, ← h2, h3]
  by_cases hx : x ∈ tsupport (χ₀ : CoordinateSpace n → ℂ)
  · have hρc : (ρ x : ℂ) ≠ 0 := by exact_mod_cast (hρ_pos x (hχ₀U hx)).ne'
    simp only [invρ_fun, ψρ, schwartzOfSmoothCompact_apply, ηρ_fun,
      show η x = 1 from interior_subset (hχ₀_U₀ hx), one_mul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv]
    congr 1; field_simp [hρc]
  · simp [image_eq_zero_of_notMem_tsupport hx]
end WeakRegularity
end AlgebraicGeometry.Kollar
