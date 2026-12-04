module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Projective Zero Loci, Low-Dimensional Chow Theorems, and Affine Sharpness

Every projective algebraic subset `TauCeti.complexProjectiveZeroLocus p ⊆ ℙ ℂ (Fin (n + 1) → ℂ)`
defined by finitely many homogeneous polynomials is a global manifold complex-analytic set,
witnessed in each standard affine chart `Projectivization.affineOpenPartialHomeomorph` by the
dehomogenizations `TauCeti.dehomogenize`. Conversely, in projective dimensions `0` and `1`
(`ℙ ℂ (Fin 1 → ℂ)` and `ℙ ℂ (Fin 2 → ℂ)`), every global manifold complex-analytic subset is a
projective zero locus (on `ℙ¹(ℂ)`, cut out by a single homogeneous polynomial) by connectedness,
compactness, and the one-variable identity principle. By contrast, on non-compact affine space
`ℂ`, the zero locus `{z : ℂ | Complex.sin z = 0}` is globally complex-analytic yet cannot be cut
out by any finite polynomial system.

## Main declarations

* `TauCeti.isMComplexAnalyticSet_complexProjectiveZeroLocus`
* `TauCeti.exists_homogeneous_complexProjectiveZeroLocus_fin_one`
* `TauCeti.exists_complexProjectiveZeroLocus_fin_one`
* `TauCeti.IsMComplexAnalyticSet.exists_complexProjectiveZeroLocus_fin_one`
* `TauCeti.exists_homogeneous_complexProjectiveZeroLocus_fin_two`
* `TauCeti.exists_complexProjectiveZeroLocus_fin_two`
* `TauCeti.isComplexAnalyticSet_setOf_sin_eq_zero`
* `TauCeti.isMComplexAnalyticSet_setOf_sin_eq_zero`
* `TauCeti.isComplexAnalyticSet_fin_one_setOf_sin_eq_zero`
* `TauCeti.not_exists_polynomial_eq_setOf_sin_eq_zero`
* `TauCeti.not_exists_mvPolynomial_eq_setOf_sin_eq_zero`
-/

public section

open Filter IsManifold MvPolynomial PaperLib.Geometry.Complex.Analytic Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

/-! ### Analyticity of projective algebraic sets -/

/-- Every projective zero locus of a finite family of homogeneous polynomials over `ℂ` is a global
manifold complex-analytic set in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem isMComplexAnalyticSet_complexProjectiveZeroLocus {n : ℕ} {ι : Type*} [Finite ι]
    {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) :
    IsMComplexAnalyticSet (Fin n → ℂ) (complexProjectiveZeroLocus p) := by
  classical
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  refine isMComplexAnalyticSet_iff.2 fun x ↦ ?_
  obtain ⟨j, hj⟩ := Projectivization.exists_mem_affineOpen x
  have hxsrc : x ∈ (Projectivization.affineOpenPartialHomeomorph (K := ℂ) j).source := by
    simpa only [Projectivization.affineOpenPartialHomeomorph_toPartialEquiv,
      Projectivization.affineChart_source] using hj
  rw [mComplexAnalyticAt_iff_of_mem_atlas
    (Projectivization.affineOpenPartialHomeomorph_mem_atlas j) hxsrc]
  refine complexAnalyticAt_def.2 ⟨univ, univ_mem, Fintype.card ι,
    fun k z ↦ eval z (dehomogenize j (p (e.symm k))),
    fun _ ↦ AnalyticOnNhd.eval_mvPolynomial _, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, mem_ofPred_eq,
    Projectivization.coe_affineOpenPartialHomeomorph_symm,
    Projectivization.affineChart_symm_apply,
    complexProjectiveZeroLocus_mk_insertNth_iff hp j z]
  exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩

/-! ### Unconditional Chow theorems on `ℙ⁰(ℂ)` and `ℙ¹(ℂ)` -/

private lemma subsingleton_projectivization_fin_one : Subsingleton (ℙ ℂ (Fin 1 → ℂ)) :=
  ⟨fun x y ↦ by
    induction x using Projectivization.ind with | h v hv =>
    induction y using Projectivization.ind with | h w hw =>
    have hw0 : w 0 ≠ 0 := by simpa [Function.ne_iff] using hw
    refine (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2 ⟨v 0 / w 0, funext fun i ↦ ?_⟩
    rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw0]⟩

/-- Every subset of `ℙ ℂ (Fin 1 → ℂ)` is the projective zero locus of a single homogeneous
polynomial (of degree `0`). -/
theorem exists_homogeneous_complexProjectiveZeroLocus_fin_one (X : Set (ℙ ℂ (Fin 1 → ℂ))) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (d : ℕ),
      P.IsHomogeneous d ∧ X = complexProjectiveZeroLocus (fun _ : Fin 1 ↦ P) := by
  have hsub := subsingleton_projectivization_fin_one
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    refine ⟨0, 0, isHomogeneous_zero (Fin 1) ℂ 0, ?_⟩
    rw [show (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℂ)) = 0 from rfl,
      complexProjectiveZeroLocus_zero]
    exact eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
  · rw [not_nonempty_iff_eq_empty.1 hX]
    exact ⟨1, 0, isHomogeneous_one (Fin 1) ℂ,
      (complexProjectiveZeroLocus_eq_empty_of_eq_C (i := 0) (c := 1)
        (map_one C).symm one_ne_zero).symm⟩

/-- Every subset of `ℙ ℂ (Fin 1 → ℂ)` is the projective zero locus of a finite family of
homogeneous polynomials. -/
theorem exists_complexProjectiveZeroLocus_fin_one (X : Set (ℙ ℂ (Fin 1 → ℂ))) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin 1) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  obtain ⟨P, d, hP, hX⟩ := exists_homogeneous_complexProjectiveZeroLocus_fin_one X
  exact ⟨1, fun _ ↦ P, fun _ ↦ d, fun _ ↦ hP, hX⟩

/-- Every global manifold complex-analytic subset of `ℙ ℂ (Fin 1 → ℂ)` is the projective zero locus
of a finite family of homogeneous polynomials. -/
theorem IsMComplexAnalyticSet.exists_complexProjectiveZeroLocus_fin_one
    {X : Set (ℙ ℂ (Fin 1 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 0 → ℂ) X) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin 1) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  have hsub := subsingleton_projectivization_fin_one
  let x₀ : ℙ ℂ (Fin 1 → ℂ) :=
    Projectivization.mk ℂ (fun _ ↦ 1) (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
  obtain ⟨W, hW, m, f, _, hWX⟩ :=
    complexAnalyticAt_def.1 (mComplexAnalyticAt_def.1 (hX.mComplexAnalyticAt x₀))
  by_cases h0 : ∀ i, f i (extChartAt 𝓘(ℂ, Fin 0 → ℂ) x₀ x₀) = 0
  · have hx₀ : x₀ ∈ X := by
      have hmem : extChartAt 𝓘(ℂ, Fin 0 → ℂ) x₀ x₀ ∈
          (extChartAt 𝓘(ℂ, Fin 0 → ℂ) x₀).symm ⁻¹' X ∩ W := by
        rw [hWX]
        exact ⟨h0, mem_of_mem_nhds hW⟩
      simpa only [mem_preimage, extChartAt_to_inv] using hmem.1
    refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ isHomogeneous_zero (Fin 1) ℂ 0, ?_⟩
    rw [show (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℂ)) = 0 from rfl,
      complexProjectiveZeroLocus_zero]
    exact eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀ ▸ hx₀
  · have hx₀ : x₀ ∉ X := fun hxmem ↦ by
      have hmem : extChartAt 𝓘(ℂ, Fin 0 → ℂ) x₀ x₀ ∈ {y | ∀ i, f i y = 0} ∩ W := by
        rw [← hWX]
        exact ⟨by simpa only [mem_preimage, extChartAt_to_inv] using hxmem, mem_of_mem_nhds hW⟩
      exact h0 hmem.1
    rw [eq_empty_of_forall_notMem fun y hy ↦ hx₀ (Subsingleton.elim y x₀ ▸ hy)]
    exact ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ isHomogeneous_one (Fin 1) ℂ,
      (complexProjectiveZeroLocus_eq_empty_of_eq_C (i := 0) (c := 1)
        (map_one C).symm one_ne_zero).symm⟩

private lemma interior_eq_empty_of_isMComplexAnalyticSet_ne_univ
    {X : Set (ℙ ℂ (Fin 2 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 1 → ℂ) X) (hXne : X ≠ univ) :
    interior X = ∅ := by
  have hclosed : IsClosed (interior X) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    let c := chartAt (Fin 1 → ℂ) y
    have hyc : MComplexAnalyticAt (Fin 1 → ℂ) X y := hX.mComplexAnalyticAt y
    rw [mComplexAnalyticAt_iff_of_mem_atlas (chart_mem_atlas _ y) (mem_chart_source _ y)] at hyc
    obtain ⟨W, hWo, hyW, m, f, hf, hWX⟩ := hyc.exists_isOpen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hWo.inter c.open_target) (c y)
      ⟨hyW, c.map_source (mem_chart_source _ y)⟩
    let B := Metric.ball (c y) r
    let U := c.source ∩ c ⁻¹' B
    have hUo : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hyU : y ∈ U := ⟨mem_chart_source _ y, Metric.mem_ball_self hr⟩
    obtain ⟨p, hpU, hpint⟩ := _root_.mem_closure_iff.1 hy U hUo hyU
    have hfi_ev : ∀ i, f i =ᶠ[𝓝 (c p)] 0 := fun i ↦ by
      have hp_nhds : c.symm ⁻¹' interior X ∈ 𝓝 (c p) :=
        (c.continuousOn_symm.continuousAt
          (c.open_target.mem_nhds (hball hpU.2).2)).preimage_mem_nhds
          (by simpa [c.left_inv hpU.1] using isOpen_interior.mem_nhds hpint)
      filter_upwards [hp_nhds, Metric.isOpen_ball.mem_nhds hpU.2] with z hzint hzB
      have hcs : c.symm z ∈ X := interior_subset hzint
      have hzc : z ∈ c.symm ⁻¹' X ∩ W := ⟨hcs, (hball hzB).1⟩
      rw [hWX] at hzc
      exact hzc.1 i
    have hfi_zero : ∀ i, EqOn (f i) 0 B := fun i ↦
      ((hf i).mono (hball.trans inter_subset_left)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (c y) r).isPreconnected hpU.2 (hfi_ev i)
    refine mem_interior.2 ⟨U, fun q hqU ↦ ?_, hUo, hyU⟩
    have hqc : c q ∈ c.symm ⁻¹' X ∩ W := by
      rw [hWX]
      exact ⟨fun i ↦ hfi_zero i hqU.2, (hball hqU.2).1⟩
    simpa only [mem_preimage, c.left_inv hqU.1] using hqc.1
  rcases isClopen_iff.1 ⟨hclosed, isOpen_interior⟩ with hempty | huniv
  · exact hempty
  · exfalso
    exact hXne (eq_univ_of_univ_subset (huniv ▸ interior_subset))

private lemma exists_nhds_inter_eq_singleton_of_isMComplexAnalyticSet
    {X : Set (ℙ ℂ (Fin 2 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 1 → ℂ) X)
    (hint : interior X = ∅) {x : ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ X) :
    ∃ U ∈ 𝓝 x, X ∩ U = {x} := by
  let c := chartAt (Fin 1 → ℂ) x
  have hxc : MComplexAnalyticAt (Fin 1 → ℂ) X x := hX.mComplexAnalyticAt x
  rw [mComplexAnalyticAt_iff_of_mem_atlas (chart_mem_atlas _ x) (mem_chart_source _ x)] at hxc
  obtain ⟨W, hWo, hxW, m, f, hf, hWX⟩ := hxc.exists_isOpen
  have hnot_all : ∃ i₀ : Fin m, ¬ ∀ᶠ z in 𝓝 (c x), f i₀ z = 0 := by
    by_contra! hall
    have hW_nhds : c.symm ⁻¹' X ∩ W ∈ 𝓝 (c x) := by
      filter_upwards [eventually_all.2 hall, hWo.mem_nhds hxW] with z hz hzW
      rw [hWX]
      exact ⟨hz, hzW⟩
    have hX_nhds : X ∈ 𝓝 x := by
      have hsrc : c.source ∈ 𝓝 x := c.open_source.mem_nhds (mem_chart_source _ x)
      have hpre : c ⁻¹' (c.symm ⁻¹' X ∩ W) ∈ 𝓝 x :=
        (c.continuousOn.continuousAt hsrc).preimage_mem_nhds hW_nhds
      filter_upwards [hsrc, hpre] with q hqsrc hqpre
      simpa only [mem_preimage, c.left_inv hqsrc] using hqpre.1
    have hxint : x ∈ interior X := mem_interior_iff_mem_nhds.2 hX_nhds
    rw [hint] at hxint
    exact hxint
  obtain ⟨i₀, hi₀⟩ := hnot_all
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let g : ℂ → ℂ := f i₀ ∘ e.symm
  have hg_an : AnalyticAt ℂ g (e (c x)) := by
    have hfi : AnalyticAt ℂ (f i₀) (e.symm (e (c x))) := by
      simpa only [e.symm_apply_apply] using (hf i₀) (c x) hxW
    exact hfi.comp (e.symm.analyticAt (e (c x)))
  have hg_not_ev : ¬ ∀ᶠ w in 𝓝 (e (c x)), g w = 0 := fun hgev ↦ hi₀ <| by
    have hev := (e.continuous.continuousAt.tendsto).eventually hgev
    simpa only [g, Function.comp_apply, e.symm_apply_apply] using hev
  let V₀ : Set ℂ := {w | w ≠ e (c x) → g w ≠ 0}
  have hV₀ : V₀ ∈ 𝓝 (e (c x)) :=
    eventually_nhdsWithin_iff.1
      (hg_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg_not_ev)
  let V := e ⁻¹' V₀ ∩ W
  have hV : V ∈ 𝓝 (c x) :=
    inter_mem (e.continuous.continuousAt.preimage_mem_nhds hV₀) (hWo.mem_nhds hxW)
  let U := c.source ∩ c ⁻¹' V
  refine ⟨U, inter_mem (c.open_source.mem_nhds (mem_chart_source _ x))
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds (mem_chart_source _ x))).preimage_mem_nhds
      hV), ?_⟩
  ext q
  refine ⟨fun ⟨hqX, hqsrc, hqV₀, hqW⟩ ↦ ?_, fun hq ↦ ?_⟩
  · have hqc : c q ∈ c.symm ⁻¹' X ∩ W :=
      ⟨by simpa only [mem_preimage, c.left_inv hqsrc] using hqX, hqW⟩
    rw [hWX] at hqc
    have hg0 : g (e (c q)) = 0 := by
      simpa only [g, Function.comp_apply, e.symm_apply_apply] using hqc.1 i₀
    have heq : e (c q) = e (c x) := by
      by_contra hne
      exact hqV₀ hne hg0
    have hcq : c q = c x := e.injective heq
    have hq_inv := congrArg c.symm hcq
    simpa only [mem_singleton_iff, c.left_inv hqsrc, c.left_inv (mem_chart_source _ x)] using
      hq_inv
  · rw [mem_singleton_iff] at hq
    rw [hq]
    exact ⟨hx, mem_chart_source _ x, show c x ∈ V from mem_of_mem_nhds hV⟩

private lemma finite_of_isMComplexAnalyticSet_ne_univ
    {X : Set (ℙ ℂ (Fin 2 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 1 → ℂ) X) (hXne : X ≠ univ) :
    X.Finite := by
  classical
  have hint : interior X = ∅ := interior_eq_empty_of_isMComplexAnalyticSet_ne_univ hX hXne
  have hopen (x : X) : ∃ V, IsOpen V ∧ x.1 ∈ V ∧ X ∩ V = {x.1} := by
    obtain ⟨U, hU, hXU⟩ := exists_nhds_inter_eq_singleton_of_isMComplexAnalyticSet hX hint x.2
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, hVo, hxV, Subset.antisymm (fun y ⟨hyX, hyV⟩ ↦ hXU ▸ ⟨hyX, hVU hyV⟩) ?_⟩
    rintro y rfl
    exact ⟨x.2, hxV⟩
  choose V hVo hxV hXV using hopen
  obtain ⟨t, ht⟩ := hX.isClosed.isCompact.elim_finite_subcover V hVo fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  refine (t.image Subtype.val).finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hxt, hyV⟩ := mem_iUnion₂.1 (ht hy)
  have hyx : y ∈ ({x.1} : Set (ℙ ℂ (Fin 2 → ℂ))) := hXV x ▸ ⟨hy, hyV⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨x, hxt, hyx.symm⟩

private lemma rep_det_eq_zero_iff_eq (x q : ℙ ℂ (Fin 2 → ℂ)) :
    q.rep 1 * x.rep 0 - q.rep 0 * x.rep 1 = 0 ↔ x = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have hmul : q.rep 1 * x.rep 0 = q.rep 0 * x.rep 1 := sub_eq_zero.1 h
  rw [← x.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff' ℂ _ _ x.rep_ne_zero q.rep_ne_zero]
  by_cases hq0 : q.rep 0 = 0
  · have hq1 : q.rep 1 ≠ 0 := fun hq1 ↦ q.rep_ne_zero <| funext fun i ↦ by
      fin_cases i <;> assumption
    refine ⟨x.rep 1 / q.rep 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, mul_comm (x.rep 1) (q.rep 0), ← hmul, mul_div_cancel_left₀ _ hq1]
    · simp [div_mul_cancel₀ _ hq1]
  · refine ⟨x.rep 0 / q.rep 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [div_mul_cancel₀ _ hq0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, mul_comm (x.rep 0) (q.rep 1), hmul, mul_div_cancel_left₀ _ hq0]

/-- Every global manifold complex-analytic subset of `ℙ ℂ (Fin 2 → ℂ)` is the projective zero locus
of a single homogeneous polynomial. -/
theorem exists_homogeneous_complexProjectiveZeroLocus_fin_two
    {X : Set (ℙ ℂ (Fin 2 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 1 → ℂ) X) :
    ∃ (P : MvPolynomial (Fin 2) ℂ) (d : ℕ),
      P.IsHomogeneous d ∧ X = complexProjectiveZeroLocus (fun _ : Fin 1 ↦ P) := by
  by_cases hXuniv : X = univ
  · refine ⟨0, 0, isHomogeneous_zero (Fin 2) ℂ 0, ?_⟩
    rw [hXuniv, show (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 2) ℂ)) = 0 from rfl,
      complexProjectiveZeroLocus_zero]
  · have hfin : X.Finite := finite_of_isMComplexAnalyticSet_ne_univ hX hXuniv
    let S : Finset (ℙ ℂ (Fin 2 → ℂ)) := hfin.toFinset
    let P : MvPolynomial (Fin 2) ℂ :=
      ∏ q ∈ S, (C (q.rep 1) * MvPolynomial.X 0 - C (q.rep 0) * MvPolynomial.X 1)
    have hP : P.IsHomogeneous S.card := by
      have hlin (q : ℙ ℂ (Fin 2 → ℂ)) :
          (C (σ := Fin 2) (q.rep 1) * MvPolynomial.X 0 -
            C (σ := Fin 2) (q.rep 0) * MvPolynomial.X 1).IsHomogeneous 1 :=
        (isHomogeneous_C_mul_X (q.rep 1) (0 : Fin 2)).sub
          (isHomogeneous_C_mul_X (q.rep 0) (1 : Fin 2))
      dsimp only [P]
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        IsHomogeneous.prod (σ := Fin 2) S _ (fun _ ↦ 1) fun q _ ↦ hlin q
    refine ⟨P, S.card, hP, ?_⟩
    ext x
    rw [mem_complexProjectiveZeroLocus_iff_eval_rep (fun _ : Fin 1 ↦ hP)]
    simp only [Fin.forall_fin_one, P, map_prod, map_sub, map_mul, eval_C, eval_X,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · intro hx
      exact ⟨x, hfin.mem_toFinset.2 hx, by ring⟩
    · rintro ⟨q, hqS, hqeq⟩
      have hxq : x = q := (rep_det_eq_zero_iff_eq x q).1 (sub_eq_zero.2 hqeq)
      exact hxq ▸ hfin.mem_toFinset.1 hqS

/-- Every global manifold complex-analytic subset of `ℙ ℂ (Fin 2 → ℂ)` is the projective zero locus
of a finite family of homogeneous polynomials. -/
theorem exists_complexProjectiveZeroLocus_fin_two
    {X : Set (ℙ ℂ (Fin 2 → ℂ))} (hX : IsMComplexAnalyticSet (Fin 1 → ℂ) X) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin 2) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  obtain ⟨P, d, hP, hXeq⟩ := exists_homogeneous_complexProjectiveZeroLocus_fin_two hX
  exact ⟨1, fun _ ↦ P, fun _ ↦ d, fun _ ↦ hP, hXeq⟩

/-! ### Non-compactness sharpness on affine `ℂ¹` -/

/-- The zero locus `{z : ℂ | Complex.sin z = 0}` is a global complex-analytic set in `ℂ`. -/
theorem isComplexAnalyticSet_setOf_sin_eq_zero :
    IsComplexAnalyticSet {z : ℂ | Complex.sin z = 0} :=
  PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero
    Complex.analyticOnNhd_sin

/-- The zero locus `{z : ℂ | Complex.sin z = 0}` is a global manifold complex-analytic set in
`ℂ`. -/
theorem isMComplexAnalyticSet_setOf_sin_eq_zero :
    IsMComplexAnalyticSet ℂ {z : ℂ | Complex.sin z = 0} :=
  isMComplexAnalyticSet_model_iff.2 isComplexAnalyticSet_setOf_sin_eq_zero

/-- The zero locus `{z : Fin 1 → ℂ | Complex.sin (z 0) = 0}` is a global complex-analytic set in
`Fin 1 → ℂ`. -/
theorem isComplexAnalyticSet_fin_one_setOf_sin_eq_zero :
    IsComplexAnalyticSet {z : Fin 1 → ℂ | Complex.sin (z 0) = 0} :=
  (isComplexAnalyticSet_setOf_sin_eq_zero.preimage
    (fun z _ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z))

/-- The global complex-analytic set `{z : ℂ | Complex.sin z = 0}` is not the common zero locus of
any finite family of univariate complex polynomials. -/
theorem not_exists_polynomial_eq_setOf_sin_eq_zero :
    ¬ ∃ (m : ℕ) (p : Fin m → Polynomial ℂ),
      {z : ℂ | Complex.sin z = 0} = {z : ℂ | ∀ i, (p i).eval z = 0} := by
  rintro ⟨m, p, hp⟩
  have hinf : ({z : ℂ | Complex.sin z = 0}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℂ) * Real.pi) ?_ ?_
    · intro k₁ k₂ hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      exact Nat.cast_injective (mul_right_cancel₀ hpi hk)
    · intro k
      exact Complex.sin_nat_mul_pi k
  have hp0 : ∀ i : Fin m, p i = 0 := fun i ↦ by
    by_contra hne
    have hsub : {z : ℂ | Complex.sin z = 0} ⊆ ((p i).roots.toFinset : Set ℂ) := fun z hz ↦ by
      rw [hp] at hz
      exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hz i)))
    exact hinf ((p i).roots.toFinset.finite_toSet.subset hsub)
  have hpi2 : (Real.pi / 2 : ℂ) ∈ {z : ℂ | Complex.sin z = 0} := by
    rw [hp]
    intro i
    simp [hp0 i]
  have hsin : Complex.sin (Real.pi / 2) = 0 := hpi2
  rw [Complex.sin_pi_div_two] at hsin
  exact one_ne_zero hsin

/-- The global complex-analytic set `{z : Fin 1 → ℂ | Complex.sin (z 0) = 0}` is not the common
zero locus of any finite family of polynomials in `MvPolynomial (Fin 1) ℂ`. -/
theorem not_exists_mvPolynomial_eq_setOf_sin_eq_zero :
    ¬ ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin 1) ℂ),
      {z : Fin 1 → ℂ | Complex.sin (z 0) = 0} = {z : Fin 1 → ℂ | ∀ i, eval z (p i) = 0} := by
  rintro ⟨m, p, hp⟩
  refine not_exists_polynomial_eq_setOf_sin_eq_zero
    ⟨m, fun i ↦ aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)) (p i), ?_⟩
  ext z
  have heval (i : Fin m) :
      (aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)) (p i)).eval z =
        eval (fun _ : Fin 1 ↦ z) (p i) := by
    change (Polynomial.aeval z).comp
      (aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))) (p i) =
      aeval (fun _ : Fin 1 ↦ z) (p i)
    have hhom : (Polynomial.aeval z).comp
        (aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))) =
        aeval (fun _ : Fin 1 ↦ z) :=
      MvPolynomial.algHom_ext fun _ ↦ by simp
    exact AlgHom.congr_fun hhom (p i)
  have hz := congrArg (fun S : Set (Fin 1 → ℂ) ↦ (fun _ : Fin 1 ↦ z) ∈ S) hp
  simp only [mem_ofPred_eq, eq_iff_iff] at hz
  simp only [mem_ofPred_eq, heval]
  exact hz

end TauCeti
