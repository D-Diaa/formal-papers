module

public import PaperLib.Geometry.CRHypersurface.SegreLevi
public import PaperLib.Geometry.RealAnalytic.AnalyticSet

/-!
# Real-Analyticity and Codimension of the CR Levi-Degenerate Locus

Global structure of the CR Levi-degenerate locus `PaperLib.crLeviDegenerateLocus M` on a smooth
real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$:
1. Equipping `↥M` with its canonical `C^ω` manifold structure `hM.chartedSpace` modeled on
   `EuclideanSpace ℝ (Fin (2 * n + 1))`, the subspace Levi-degenerate locus
   `{y : ↥M | y.1 ∈ crLeviDegenerateLocus M}` is a global manifold real-analytic set
   (`TauCeti.IsRealAnalyticCRHypersurface.isMRealAnalyticSet_crLeviDegenerateLocus`), closed in `↥M`
   (`TauCeti.IsRealAnalyticCRHypersurface.isClosed_preimage_crLeviDegenerateLocus`), with open
   nondegenerate complement in `↥M`
   (`TauCeti.IsRealAnalyticCRHypersurface.isOpen_preimage_diff_crLeviDegenerateLocus`), and
   `crLeviDegenerateLocus M` is locally closed in $(\mathrm{Fin}\, n \to \mathbb{C}) \times
   \mathbb{C}$ (`TauCeti.IsRealAnalyticCRHypersurface.isLocallyClosed_crLeviDegenerateLocus`).
2. If $M$ is connected and admits at least one CR Levi-nondegenerate point $p_0$, then
   `crLeviDegenerateLocus M ⊂ M` (`TauCeti.crLeviDegenerateLocus_ssubset`), its preimage in `↥M`
   has empty interior
   (`TauCeti.IsRealAnalyticCRHypersurface.interior_preimage_crLeviDegenerateLocus_eq_empty`), its
   complement in $M$ is dense in $M$
   (`TauCeti.IsRealAnalyticCRHypersurface.dense_preimage_compl_crLeviDegenerateLocus`,
   `TauCeti.IsRealAnalyticCRHypersurface.subset_closure_diff_crLeviDegenerateLocus`), and its
   Lebesgue covering dimension satisfies `HasCoveringDimLT ↥(crLeviDegenerateLocus M) (2 * n + 1)`
   and $\dim(\Sigma_{\mathrm{Levi}}(M)) \le 2n$
   (`TauCeti.IsRealAnalyticCRHypersurface.hasCoveringDimLT_crLeviDegenerateLocus`,
   `TauCeti.IsRealAnalyticCRHypersurface.coveringDim_crLeviDegenerateLocus_le`,
   `TauCeti.IsRealAnalyticCRHypersurface.crLeviDegenerateLocus_structure`).

## Main declarations

- `TauCeti.IsRealAnalyticCRHypersurface.isMRealAnalyticSet_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.isClosed_preimage_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.isOpen_preimage_diff_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.isLocallyClosed_crLeviDegenerateLocus`.
- `TauCeti.crLeviDegenerateLocus_ssubset`,
  `TauCeti.IsRealAnalyticCRHypersurface.interior_preimage_crLeviDegenerateLocus_eq_empty`,
  `TauCeti.IsRealAnalyticCRHypersurface.dense_preimage_compl_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.subset_closure_diff_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.hasCoveringDimLT_crLeviDegenerateLocus`,
  `TauCeti.IsRealAnalyticCRHypersurface.coveringDim_crLeviDegenerateLocus_le`,
  `TauCeti.IsRealAnalyticCRHypersurface.crLeviDegenerateLocus_structure`.
-/

@[expose] public section

open Filter IsManifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open PaperLib

/-! ### Local Zero-Locus Presentation and Manifold Identity Dichotomy -/

section Helpers

/-- Around any $x_0 \in M$, the CR Levi-degenerate locus of $M$ is cut out inside $M \cap O$ by a
single nonnegative real-analytic scalar function $F : (\mathrm{Fin}\, n \to \mathbb{C}) \times
\mathbb{C} \to \mathbb{R}$. -/
private lemma exists_analyticOnNhd_crLeviDegenerateLocus_eq_zero {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    {x₀ : (Fin n → ℂ) × ℂ} (hx₀ : x₀ ∈ M) :
    ∃ (O : Set ((Fin n → ℂ) × ℂ)) (F : (Fin n → ℂ) × ℂ → ℝ),
      IsOpen O ∧ x₀ ∈ O ∧ AnalyticOnNhd ℝ F O ∧
      ∀ p ∈ M ∩ O, p ∈ crLeviDegenerateLocus M ↔ F p = 0 := by
  obtain ⟨A, r₀, hr₀, _, Θ, _, _, hΘ_ball, _, _, hM_gr, hΘ_real⟩ :=
    hM.exists_complexifiedGraphingChart hx₀
  let aff : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun p ↦ A (p - x₀)
  have haff_cont : Continuous aff := A.continuous.comp (continuous_id.sub continuous_const)
  let O : Set ((Fin n → ℂ) × ℂ) := aff ⁻¹' ball 0 r₀
  have hO_open : IsOpen O := isOpen_ball.preimage haff_cont
  have hx₀O : x₀ ∈ O := by
    change A (x₀ - x₀) ∈ ball 0 r₀
    rw [sub_self, map_zero]
    exact mem_ball_self hr₀
  let δ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ leviDetCn1 n Θ (conjTBar n (aff p))
  have hδ_an : AnalyticOnNhd ℝ δ O := by
    intro p hpO
    have hκ : conjTBar n (aff p) ∈ ball 0 r₀ := by
      rw [mem_ball_zero_iff, norm_conjTBar]
      exact mem_ball_zero_iff.mp hpO
    have haff_an : AnalyticAt ℝ aff p :=
      ((A.restrictScalars ℝ).toContinuousLinearMap.analyticAt (p - x₀)).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl
    exact (analyticAt_leviDetCn1 (hΘ_ball _ hκ)).restrictScalars.comp_of_eq
      ((analyticAt_real_conjTBar n (aff p)).comp_of_eq haff_an rfl) rfl
  let F : (Fin n → ℂ) × ℂ → ℝ := fun p ↦ (δ p).re ^ 2 + (δ p).im ^ 2
  have hF_an : AnalyticOnNhd ℝ F O := fun p hpO ↦
    (((Complex.reCLM.analyticAt _).comp (hδ_an p hpO)).pow 2).add
      (((Complex.imCLM.analyticAt _).comp (hδ_an p hpO)).pow 2)
  have hM'_eq : aff '' M = {q | x₀ + A.symm q ∈ M} := by
    ext q
    simp only [mem_image, mem_ofPred_eq, aff]
    constructor
    · rintro ⟨w, hwM, rfl⟩
      simpa using hwM
    · intro hq
      exact ⟨x₀ + A.symm q, hq, by simp⟩
  refine ⟨O, F, hO_open, hx₀O, hF_an, fun p ⟨hpM, hpO⟩ ↦ ?_⟩
  have hq_ball : aff p ∈ ball 0 r₀ := hpO
  have hκ_ball : conjTBar n (aff p) ∈ ball 0 r₀ := by
    rw [mem_ball_zero_iff, norm_conjTBar]
    exact mem_ball_zero_iff.mp hq_ball
  have hq_gr : aff p ∈ graphedHypersurfaceTBar n Θ (ball 0 r₀) := by
    rw [← hM_gr, ← hM'_eq]
    exact ⟨mem_image_of_mem aff hpM, hq_ball⟩
  have hnd_iff : IsCRLeviNondegenerateAt M p ↔
      IsLeviNondegenerateCn1At n Θ (conjTBar n (aff p)) := by
    rw [← isCRLeviNondegenerateAt_affine_image_iff A x₀ (M := M) (p := p)]
    change IsCRLeviNondegenerateAt (aff '' M) (aff p) ↔ _
    rw [← isCRLeviNondegenerateAt_inter_open_iff isOpen_ball hq_ball,
      hM'_eq, hM_gr,
      isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
        isOpen_ball hq_gr (hΘ_ball _ hκ_ball) (hΘ_real _ hκ_ball)]
  rw [mem_crLeviDegenerateLocus_iff, and_iff_right hpM, hnd_iff, isLeviNondegenerateCn1At_iff,
    not_not]
  change δ p = 0 ↔ (δ p).re ^ 2 + (δ p).im ^ 2 = 0
  constructor
  · intro h0
    simp [h0]
  · intro h0
    exact Complex.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (δ p).re, sq_nonneg (δ p).im]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (δ p).re, sq_nonneg (δ p).im]))

/-- On any charted space modeled on a real normed space $E$, the interior of any global manifold
real-analytic set $s \subseteq X$ is clopen in $X$. -/
private lemma isClopen_interior_of_isMRealAnalyticSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {s : Set X} (hs : IsMRealAnalyticSet 𝓘(ℝ, E) s) :
    IsClopen (interior s) := by
  refine ⟨isClosed_of_closure_subset fun x hxcl ↦ ?_, isOpen_interior⟩
  let e := chartAt E x
  have hra : RealAnalyticAt (e.symm ⁻¹' s) (e x) := by
    simpa [e, extChartAt] using (mRealAnalyticAt_def 𝓘(ℝ, E)).mp
      (isMRealAnalyticSet_iff.mp hs x)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (mem_chart_target E x)) hra.eventually)
  rcases subset_or_interior_inter_eq_empty_of_realAnalyticAt isOpen_ball
    (convex_ball (e x) ε).isPreconnected (fun u hu ↦ (hball hu).2) with hsub | hemp
  · refine mem_interior.mpr ⟨e.source ∩ e ⁻¹' ball (e x) ε, fun y ⟨hys, hyb⟩ ↦ ?_,
      e.isOpen_inter_preimage isOpen_ball, mem_chart_source E x, mem_ball_self hε⟩
    have hmem := hsub hyb
    rwa [mem_preimage, e.left_inv hys] at hmem
  · obtain ⟨y, ⟨hysrc, hyb⟩, hyint⟩ := mem_closure_iff.mp hxcl
      (e.source ∩ e ⁻¹' ball (e x) ε) (e.isOpen_inter_preimage isOpen_ball)
      ⟨mem_chart_source E x, mem_ball_self hε⟩
    have hey_tgt : e y ∈ e.target := (hball hyb).1
    have hey_int : e y ∈ interior (e.symm ⁻¹' s) :=
      mem_interior.mpr ⟨e.target ∩ e.symm ⁻¹' interior s,
        fun z hz ↦ mem_preimage.mpr (interior_subset hz.2),
        e.isOpen_inter_preimage_symm isOpen_interior, hey_tgt, by
          rw [mem_preimage, e.left_inv hysrc]
          exact hyint⟩
    exact False.elim ((Set.ext_iff.mp hemp (e y)).mp ⟨hey_int, hyb⟩)

end Helpers

/-! ### Part 1: Manifold Real-Analyticity and Topological Closedness -/

/-- **Manifold real-analyticity of the CR Levi-degenerate locus.** Equipping `↥M` with its canonical
`C^ω` manifold structure `hM.chartedSpace` modeled on `EuclideanSpace ℝ (Fin (2 * n + 1))`, the
subspace CR Levi-degenerate locus `{y : ↥M | y.1 ∈ crLeviDegenerateLocus M}` is a global manifold
real-analytic set. -/
theorem IsRealAnalyticCRHypersurface.isMRealAnalyticSet_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) :
    let _ := hM.chartedSpace
    IsMRealAnalyticSet 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M := hM.chartedSpace
  refine isMRealAnalyticSet_iff.mpr fun x ↦ ?_
  obtain ⟨O, F, hO_open, hxO, hF_an, hF_iff⟩ :=
    exists_analyticOnNhd_crLeviDegenerateLocus_eq_zero hM x.2
  let e := chartAt (EuclideanSpace ℝ (Fin (2 * n + 1))) x
  have hval_an := hM.analyticOnNhd_chartAt_symm_val x
  have hu₀_tgt : e x ∈ e.target := mem_chart_target _ x
  have hleft : (e.symm (e x)).1 = x.1 := by rw [e.left_inv (mem_chart_source _ x)]
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ := fun u ↦ F (e.symm u).1
  have hg_an : AnalyticAt ℝ g (e x) :=
    (hF_an x.1 hxO).comp_of_eq (hval_an (e x) hu₀_tgt) hleft
  have hval_cont : ContinuousAt (fun u ↦ (e.symm u).1) (e x) :=
    (hval_an (e x) hu₀_tgt).continuousAt
  have hev : e.symm ⁻¹' {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} =ᶠ[𝓝 (e x)]
      {u | g u = 0} := by
    have hO_nhds : (fun u ↦ (e.symm u).1) ⁻¹' O ∈ 𝓝 (e x) :=
      hval_cont.preimage_mem_nhds (hO_open.mem_nhds (hleft.symm ▸ hxO))
    filter_upwards [e.open_target.mem_nhds hu₀_tgt, hO_nhds] with u _ huO
    exact hF_iff (e.symm u).1 ⟨(e.symm u).2, huO⟩
  rw [mRealAnalyticAt_def]
  simpa [e, extChartAt] using
    realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.mpr ⟨g, hg_an, hev⟩

/-- The subspace CR Levi-degenerate locus `{y : ↥M | y.1 ∈ crLeviDegenerateLocus M}` is closed in
`↥M`. -/
theorem IsRealAnalyticCRHypersurface.isClosed_preimage_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) :
    IsClosed {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M := hM.chartedSpace
  exact hM.isMRealAnalyticSet_crLeviDegenerateLocus.isClosed

/-- The CR Levi-nondegenerate locus `{y : ↥M | y.1 ∈ M \ crLeviDegenerateLocus M}` is open in
`↥M`. -/
theorem IsRealAnalyticCRHypersurface.isOpen_preimage_diff_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) :
    IsOpen {y : ↥M | y.1 ∈ M \ crLeviDegenerateLocus M} := by
  have heq : {y : ↥M | y.1 ∈ M \ crLeviDegenerateLocus M} =
      {y : ↥M | y.1 ∈ crLeviDegenerateLocus M}ᶜ := by
    ext y
    simp
  rw [heq]
  exact hM.isClosed_preimage_crLeviDegenerateLocus.isOpen_compl

/-- On any smooth real-analytic CR hypersurface $M$, `crLeviDegenerateLocus M` is locally closed
in $(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$. -/
theorem IsRealAnalyticCRHypersurface.isLocallyClosed_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) :
    IsLocallyClosed (crLeviDegenerateLocus M) := by
  obtain ⟨F, hF_closed, hF_pre⟩ :=
    isClosed_induced_iff.mp hM.isClosed_preimage_crLeviDegenerateLocus
  have heq : crLeviDegenerateLocus M = M ∩ F := by
    ext p
    constructor
    · intro hp
      have hpM : p ∈ M := crLeviDegenerateLocus_subset M hp
      have hmem : (⟨p, hpM⟩ : ↥M) ∈ (Subtype.val : ↥M → _) ⁻¹' F := hF_pre ▸ hp
      exact ⟨hpM, hmem⟩
    · rintro ⟨hpM, hpF⟩
      have hmem : (⟨p, hpM⟩ : ↥M) ∈ {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} :=
        hF_pre.symm ▸ hpF
      exact hmem
  rw [heq]
  exact hM.isLocallyClosed.inter hF_closed.isLocallyClosed

/-! ### Part 2: Properness, Nowhere-Density, and Codimension Bound under Connectedness -/

/-- Whenever $M$ admits at least one CR Levi-nondegenerate point $p_0$, the CR Levi-degenerate locus
is a strict subset of $M$. -/
theorem crLeviDegenerateLocus_ssubset {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p₀ : (Fin n → ℂ) × ℂ} (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    crLeviDegenerateLocus M ⊂ M :=
  ssubset_of_subset_not_subset (crLeviDegenerateLocus_subset M) fun hsub ↦
    (mem_crLeviDegenerateLocus_iff.mp (hsub hp₀.mem)).2 hp₀

/-- On a connected smooth real-analytic CR hypersurface $M$ admitting at least one CR
Levi-nondegenerate point $p_0$, `{y : ↥M | y.1 ∈ crLeviDegenerateLocus M}` has empty interior in
`↥M`. -/
theorem IsRealAnalyticCRHypersurface.interior_preimage_crLeviDegenerateLocus_eq_empty {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    interior {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} = ∅ := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M := hM.chartedSpace
  let _ : PreconnectedSpace ↥M := Subtype.preconnectedSpace hconn.isPreconnected
  let S : Set ↥M := {y : ↥M | y.1 ∈ crLeviDegenerateLocus M}
  rcases isClopen_iff.mp (isClopen_interior_of_isMRealAnalyticSet
    hM.isMRealAnalyticSet_crLeviDegenerateLocus) with hemp | huniv
  · exact hemp
  · exfalso
    have hp₀_mem : (⟨p₀, hp₀.mem⟩ : ↥M) ∈ S := interior_subset (huniv ▸ mem_univ _)
    exact (mem_crLeviDegenerateLocus_iff.mp hp₀_mem).2 hp₀

/-- On a connected smooth real-analytic CR hypersurface $M$ admitting a CR Levi-nondegenerate point,
the CR Levi-nondegenerate points form a dense subset of `↥M`. -/
theorem IsRealAnalyticCRHypersurface.dense_preimage_compl_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    Dense {y : ↥M | y.1 ∉ crLeviDegenerateLocus M} :=
  interior_eq_empty_iff_dense_compl.mp
    (hM.interior_preimage_crLeviDegenerateLocus_eq_empty hconn hp₀)

/-- On a connected smooth real-analytic CR hypersurface $M$ admitting a CR Levi-nondegenerate point,
$M$ is contained in the ambient closure of $M \setminus \Sigma_{\mathrm{Levi}}(M)$. -/
theorem IsRealAnalyticCRHypersurface.subset_closure_diff_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    M ⊆ closure (M \ crLeviDegenerateLocus M) := by
  intro x hx
  have hd := hM.dense_preimage_compl_crLeviDegenerateLocus hconn hp₀ ⟨x, hx⟩
  rw [closure_subtype] at hd
  refine closure_mono ?_ hd
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2, hy⟩

/-- **Strict covering-dimension drop of the CR Levi-degenerate locus.** On a connected smooth
real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$
admitting a CR Levi-nondegenerate point, `HasCoveringDimLT ↥(crLeviDegenerateLocus M) (2 * n + 1)`
holds. -/
theorem IsRealAnalyticCRHypersurface.hasCoveringDimLT_crLeviDegenerateLocus {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    HasCoveringDimLT ↥(crLeviDegenerateLocus M) (2 * n + 1) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M := hM.chartedSpace
  have hlt_pre : HasCoveringDimLT
      ↥((Subtype.val : ↥M → _) ⁻¹' crLeviDegenerateLocus M) (2 * n + 1) :=
    (ChartedSpace.hasCoveringDimLT_iff_interior_eq_empty_of_isClosed
      hM.isClosed_preimage_crLeviDegenerateLocus).mpr
      (hM.interior_preimage_crLeviDegenerateLocus_eq_empty hconn hp₀)
  exact ((Set.subtypePreimageHomeomorph (crLeviDegenerateLocus_subset M)).hasCoveringDimLT
    (2 * n + 1)).mp hlt_pre

/-- **Lebesgue covering dimension bound on the CR Levi-degenerate locus.** On a connected smooth
real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$
admitting a CR Levi-nondegenerate point, $\dim(\Sigma_{\mathrm{Levi}}(M)) \le 2n$. -/
theorem IsRealAnalyticCRHypersurface.coveringDim_crLeviDegenerateLocus_le {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    coveringDim ↥(crLeviDegenerateLocus M) ≤ 2 * n := by
  have h : coveringDim ↥(crLeviDegenerateLocus M) ≤ ((2 * n : ℕ) : WithBot ℕ∞) :=
    coveringDim_le_iff.mpr (hM.hasCoveringDimLT_crLeviDegenerateLocus hconn hp₀)
  exact_mod_cast h

/-- **Combined structure theorem for the CR Levi-degenerate locus.** On a connected smooth
real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$
admitting at least one CR Levi-nondegenerate point $p_0$, the CR Levi-degenerate locus
$\Sigma_{\mathrm{Levi}}(M)$ is a proper locally closed subset of $M$ whose preimage in `↥M` is a
closed nowhere-dense manifold real-analytic set with dense complement in $M$ and Lebesgue covering
dimension at most $2n$. -/
theorem IsRealAnalyticCRHypersurface.crLeviDegenerateLocus_structure {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    (hconn : IsConnected M) {p₀ : (Fin n → ℂ) × ℂ}
    (hp₀ : IsCRLeviNondegenerateAt M p₀) :
    let _ := hM.chartedSpace
    IsMRealAnalyticSet 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} ∧
    IsClosed {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} ∧
    IsLocallyClosed (crLeviDegenerateLocus M) ∧
    crLeviDegenerateLocus M ⊂ M ∧
    interior {y : ↥M | y.1 ∈ crLeviDegenerateLocus M} = ∅ ∧
    M ⊆ closure (M \ crLeviDegenerateLocus M) ∧
    coveringDim ↥(crLeviDegenerateLocus M) ≤ 2 * n :=
  ⟨hM.isMRealAnalyticSet_crLeviDegenerateLocus,
    hM.isClosed_preimage_crLeviDegenerateLocus,
    hM.isLocallyClosed_crLeviDegenerateLocus,
    crLeviDegenerateLocus_ssubset hp₀,
    hM.interior_preimage_crLeviDegenerateLocus_eq_empty hconn hp₀,
    hM.subset_closure_diff_crLeviDegenerateLocus hconn hp₀,
    hM.coveringDim_crLeviDegenerateLocus_le hconn hp₀⟩

end TauCeti
