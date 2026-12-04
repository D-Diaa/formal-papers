module

public import PaperLib.Analysis.MicrolocalRadialPropagation.HalfSpaceCalculus
public import TauCeti.Geometry.Manifold.Boundary.Collar.Diffeomorph

import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.Diffeomorph

/-!
# Global Smooth $\rho$-Adapted Boundary Collars

Constructs a global smooth boundary collar diffeomorphism adapted to an arbitrary smooth boundary
defining function $\rho$ on a compact smooth manifold with boundary $(X, \rho)$:
$$\{x \in X \mid \rho(x) < \varepsilon_0\} \simeq_m^\infty \partial X \times [0, \varepsilon_0)$$
fixing $\partial X$ at height $0$ and intertwining $\rho$ with the normal coordinate.

## Main declarations

- `Microlocal.RhoCollar`: bundled global smooth $\rho$-adapted boundary collar diffeomorphism.
- `Microlocal.exists_sublevel_subset_of_isOpen_boundary`: compactness sublevel-set lemma near
  $\partial X$.
- `Microlocal.exists_rhoCollar`: existence of a global smooth $\rho$-adapted boundary collar on
  every compact smooth manifold with boundary $(X, \rho)$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: global $\rho$-adapted collar
  infrastructure supporting the proof of `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle Function
open scoped Manifold ContDiff

namespace Microlocal

/-- Global smooth $\rho$-adapted boundary collar on a compact manifold with boundary $(X, \rho)$:
a positive collar height $\varepsilon > 0$ and a $C^\infty$ diffeomorphism
`{x : X | ρ x < ε} ≃ₘ^∞ ∂X × [0, ε)` fixing $\partial X$ at height $0$ and sending $\rho$ to
the normal coordinate. -/
structure RhoCollar {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) where
  /-- Positive collar thickness $\varepsilon > 0$. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- Open collar neighborhood $\{x \in X \mid \rho(x) < \varepsilon\}$. -/
  collarOpens : TopologicalSpace.Opens X
  collarOpens_eq : (collarOpens : Set X) = {x : X | ρ x < eps}
  /-- Smooth collar diffeomorphism `{x | ρ x < ε} ≃ₘ^∞ ∂X × [0, ε)`. -/
  toDiffeomorph :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
      collarOpens
      (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens eps) ∞
  snd_eq_rho : ∀ x : collarOpens,
    ((toDiffeomorph x).2 : EuclideanHalfSpace 1).1 0 = ρ x.1
  apply_boundary : ∀ (y : ↥((𝓡∂ (n + 1)).boundary X)) (hy : y.1 ∈ collarOpens),
    (toDiffeomorph ⟨y.1, hy⟩).1 = y

private lemma isClosed_boundary_of_isSmoothBoundaryDefFun {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ) :
    IsClosed ((𝓡∂ (n + 1)).boundary X) := by
  have heq : (𝓡∂ (n + 1)).boundary X = ρ ⁻¹' {0} := by
    ext x
    exact (hρ.eq_zero_iff x).symm
  rw [heq]
  exact isClosed_singleton.preimage ρ.contMDiff.continuous

/-- Every open neighborhood of $\partial X$ in a compact manifold with boundary contains a
sublevel set `{x | ρ x < ε}` for some `ε > 0`. -/
theorem exists_sublevel_subset_of_isOpen_boundary {n : ℕ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ)
    {U : Set X} (hU : IsOpen U) (hbU : (𝓡∂ (n + 1)).boundary X ⊆ U) :
    ∃ ε > 0, {x : X | ρ x < ε} ⊆ U := by
  by_cases hUc : Uᶜ.Nonempty
  · have hcomp : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hUc ρ.contMDiff.continuous.continuousOn
    have hpos : 0 < ρ x₀ := by
      have hnb : ¬ (𝓡∂ (n + 1)).IsBoundaryPoint x₀ := fun hb ↦ hx₀ (hbU hb)
      exact (hρ.pos_iff_isInteriorPoint x₀).mpr
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x₀).mpr hnb)
    refine ⟨ρ x₀, hpos, fun x hx ↦ ?_⟩
    by_contra hxU
    exact not_lt_of_ge (hmin hxU) hx
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
    exact ⟨1, one_pos, fun _ _ ↦ hUc ▸ mem_univ _⟩

private lemma contMDiffOn_swapNormalRay (n : ℕ) (S : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (hS : S ⊆ TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin n))) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.2, TauCeti.EuclideanHalfSpace.normalRay p.1)) S := by
  intro p hp
  have hp0 : 0 ≤ p.1 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp (hS hp)
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2) S p :=
    (contDiff_snd.contMDiff p).contMDiffWithinAt
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡∂ 1) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.EuclideanHalfSpace.normalRay q.1) S p := by
    rw [contMDiffWithinAt_iff]
    refine ⟨(TauCeti.EuclideanHalfSpace.continuous_normalRay.comp
      continuous_fst).continuousWithinAt, ?_⟩
    have hlin : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        EuclideanSpace.single (0 : Fin 1) q.1) := by
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          EuclideanSpace.single (0 : Fin 1) q.1) =
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
        funext q; ext i; fin_cases i; simp
      rw [heq]
      exact ContinuousLinearMap.contDiff _
    refine hlin.contDiffWithinAt.congr ?_ ?_
    · intro q hq
      have hq0 : 0 ≤ q.1 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp (hS hq.1)
      ext i; fin_cases i
      simp [extChartAt, chartAt_self_eq,
        TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hq0]
    · ext i; fin_cases i
      simp [extChartAt, chartAt_self_eq,
        TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hp0]
  exact h1.prodMk h2

private def prodToHalfSpace (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1 → EuclideanHalfSpace (n + 1) :=
  fun q ↦ ⟨(halfSpaceLinearEquiv n).symm (q.2.1 0, q.1), q.2.2⟩

private lemma contMDiff_prod_to_halfSpace (n : ℕ) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ (prodToHalfSpace n) := by
  intro q
  rw [contMDiffAt_iff]
  have hcont : Continuous (fun r : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1 ↦
      (halfSpaceLinearEquiv n).symm (r.2.1 0, r.1)) :=
    (halfSpaceLinearEquiv n).symm.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
  refine ⟨(hcont.subtype_mk fun r ↦ r.2.2).continuousAt, ?_⟩
  have hlin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      (halfSpaceLinearEquiv n).symm (p.2 0, p.1)) :=
    (halfSpaceLinearEquiv n).symm.contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).prodMk
        contDiff_fst)
  refine hlin.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 ≤ p.2 0 := by
      rcases hp with ⟨⟨q₁, q₂⟩, hq⟩
      have hq2 : p.2 = q₂.1 := (congrArg Prod.snd hq).symm
      rw [hq2]
      exact q₂.2
    simp [prodToHalfSpace, extChartAt, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hp0]
  · simp [prodToHalfSpace, extChartAt, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le q.2.2]

private lemma derivWithin_nonneg_of_eventually_ge_zero {g : ℝ → ℝ} {c : ℝ}
    (hg : HasDerivWithinAt g c (Ici 0) 0)
    (hge : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, g 0 ≤ g t) : 0 ≤ c := by
  have hlim : Tendsto (slope g 0) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 c) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ⟨ht.le, ht.ne'⟩)
  have hnonneg : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, (0 : ℝ) ≤ slope g 0 t := by
    have hge' : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, g 0 ≤ g t :=
      hge.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin, hge'] with t (ht : 0 < t) hgt
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hgt) ht.le
  exact ge_of_tendsto hlim hnonneg

private lemma exists_boundary_retraction {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (hρ : IsSmoothBoundaryDefFun ρ)
    (hbdry : Nonempty ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    ∃ (U₀ : TopologicalSpace.Opens X) (r : U₀ → ↥((𝓡∂ (n + 1)).boundary X)),
      (𝓡∂ (n + 1)).boundary X ⊆ (U₀ : Set X) ∧
      ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ r ∧
      ∀ (y : ↥((𝓡∂ (n + 1)).boundary X)) (hy : y.1 ∈ (U₀ : Set X)),
        r ⟨y.1, hy⟩ = y := by
  classical
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  have hclosed_b : IsClosed ((𝓡∂ (n + 1)).boundary X) :=
    isClosed_boundary_of_isSmoothBoundaryDefFun hρ
  have hcomp_b : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) :=
    isCompact_iff_compactSpace.mp hclosed_b.isCompact
  obtain ⟨N, ⟨e⟩⟩ :=
    TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact
      (I := 𝓡 n) (M := ↥((𝓡∂ (n + 1)).boundary X))
  have hle_dim : n ≤ N := by
    obtain ⟨y₀⟩ := hbdry
    have hfin := LinearMap.finrank_le_finrank_of_injective
      (e.isImmersion.mfderiv_injective (by simp) y₀)
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) at hfin
    simpa [finrank_euclideanSpace_fin] using hfin
  let F := EuclideanSpace ℝ (Fin (N - n))
  have hdim : Module.finrank ℝ F =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) -
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [F, finrank_euclideanSpace_fin]
  have he_cd : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e := e.contMDiff
  have he_imm : ∀ y : ↥((𝓡∂ (n + 1)).boundary X),
      Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y) :=
    fun y ↦ e.isImmersion.mfderiv_injective (by simp) y
  have he_ind : IsInducing e := e.isEmbedding.isInducing
  let := TauCeti.normalFiberBundle (he_cd.of_le (by simp)) he_imm hdim
  obtain ⟨W, -, Φtub, hΦtub_zero⟩ :=
    TauCeti.exists_diffeomorph_wholeNormalBundle_subset (F := F) he_cd he_imm he_ind hdim
      isOpen_univ (subset_univ _)
  let retr : W → ↥((𝓡∂ (n + 1)).boundary X) := fun w ↦ (Φtub.symm w).proj
  have hretr_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 n) ∞ retr :=
    (Bundle.contMDiff_proj _).comp Φtub.symm.contMDiff
  have hretr_fix : ∀ (y : ↥((𝓡∂ (n + 1)).boundary X)) (hy : e y ∈ W),
      retr ⟨e y, hy⟩ = y := fun y hy ↦ by
    have hsub : (⟨e y, hy⟩ : W) =
        Φtub (zeroSection F (fun z ↦ TauCeti.normalSubspace (𝓡 n) e z) y) :=
      Subtype.ext (hΦtub_zero y).symm
    simp only [retr, hsub, Diffeomorph.symm_apply_apply]
    rfl
  have he_mem_W : ∀ y : ↥((𝓡∂ (n + 1)).boundary X), e y ∈ W := fun y ↦ by
    rw [← hΦtub_zero y]
    exact (Φtub _).2
  let eExt0 : X → EuclideanSpace ℝ (Fin N) := fun x ↦
    if hx : x ∈ (𝓡∂ (n + 1)).boundary X then e ⟨x, hx⟩ else 0
  have hloc_ext : ∀ x ∈ (𝓡∂ (n + 1)).boundary X,
      ∃ V ∈ 𝓝 x, ∃ g' : X → EuclideanSpace ℝ (Fin N),
        ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g' V ∧
        EqOn g' eExt0 ((𝓡∂ (n + 1)).boundary X ∩ V) := by
    intro x hx
    obtain ⟨φ, Vb, εb, hxφ, hφ⟩ :=
      TauCeti.exists_isProductCollarChart_of_mem_boundary (k := ∞) hx
    let g_open : hφ.sourceOpens → EuclideanSpace ℝ (Fin N) :=
      fun z ↦ e (hφ.diffeomorphProd z).1.1
    have hg_open_cd :
        ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g_open :=
      he_cd.comp (contMDiff_subtype_val.comp
        (contMDiff_fst.comp hφ.diffeomorphProd.contMDiff))
    let g' : X → EuclideanSpace ℝ (Fin N) := Function.extend Subtype.val g_open 0
    refine ⟨(hφ.sourceOpens : Set X),
      hφ.sourceOpens.isOpen.mem_nhds (hφ.mem_sourceOpens.mpr hxφ), g',
      ContMDiffMap.contMDiffOn_extend hφ.sourceOpens ⟨g_open, hg_open_cd⟩ 0, ?_⟩
    rintro y ⟨hyb, hyφ⟩
    have hgy : g' y = g_open ⟨y, hyφ⟩ :=
      Function.Injective.extend_apply Subtype.val_injective g_open 0 ⟨y, hyφ⟩
    rw [hgy]
    change e (hφ.diffeomorphProd ⟨y, hyφ⟩).1.1 =
      if hx : y ∈ (𝓡∂ (n + 1)).boundary X then e ⟨y, hx⟩ else 0
    rw [hφ.diffeomorphProd_apply_of_mem_boundary ⟨y, hyφ⟩ hyb,
      dite_eq_left_of_eq_true (eq_true hyb)]
  obtain ⟨Eext, hEext_eq, -⟩ := hclosed_b.exists_contMDiffMap_eqOn (n := ⊤)
    isOpen_univ (subset_univ _) hloc_ext
  let U₀ : TopologicalSpace.Opens X :=
    ⟨Eext ⁻¹' (W : Set (EuclideanSpace ℝ (Fin N))),
      W.isOpen.preimage Eext.contMDiff.continuous⟩
  have hb_sub_U₀ : (𝓡∂ (n + 1)).boundary X ⊆ (U₀ : Set X) := fun x hx ↦ by
    change Eext x ∈ (W : Set (EuclideanSpace ℝ (Fin N)))
    have hx' : Eext x = e ⟨x, hx⟩ := by
      have h1 := hEext_eq hx
      rwa [show eExt0 x = e ⟨x, hx⟩ from dite_eq_left_of_eq_true (eq_true hx)] at h1
    rw [hx']
    exact he_mem_W ⟨x, hx⟩
  let EextU : U₀ → W := fun x ↦ ⟨Eext x.1, x.2⟩
  have hEextU_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ EextU :=
    (ContMDiff.subtypeVal_comp_iff W _).mp (Eext.contMDiff.comp contMDiff_subtype_val)
  let r : U₀ → ↥((𝓡∂ (n + 1)).boundary X) := fun x ↦ retr (EextU x)
  have hr_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ r := hretr_cd.comp hEextU_cd
  refine ⟨U₀, r, hb_sub_U₀, hr_cd, fun y hy ↦ ?_⟩
  have hEy : Eext y.1 = e y := by
    have h1 := hEext_eq y.2
    rwa [show eExt0 y.1 = e y from dite_eq_left_of_eq_true (eq_true y.2)] at h1
  have hEeq : EextU ⟨y.1, hy⟩ = ⟨e y, he_mem_W y⟩ := Subtype.ext hEy
  simp only [r, hEeq]
  exact hretr_fix y (he_mem_W y)

private lemma exists_local_collar_diffeo {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (hρ : IsSmoothBoundaryDefFun ρ)
    (U₀ : TopologicalSpace.Opens X)
    (r :
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      U₀ → ↥((𝓡∂ (n + 1)).boundary X))
    (hb_sub_U₀ : (𝓡∂ (n + 1)).boundary X ⊆ (U₀ : Set X))
    (hr_cd :
      let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ r)
    (hr_bdry : ∀ (y : ↥((𝓡∂ (n + 1)).boundary X)) (hy : y.1 ∈ (U₀ : Set X)),
      r ⟨y.1, hy⟩ = y)
    (y₀ : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let Φcol : U₀ → ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 :=
      fun x ↦ (r x, ⟨EuclideanSpace.single (0 : Fin 1) (ρ x.1), by simp [hρ.nonneg x.1]⟩)
    ∃ (A : Set X) (B : Set (↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1))
      (inv : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 → X),
      ∃ (hA_sub : A ⊆ (U₀ : Set X)) (hinv_BA : MapsTo inv B A),
      IsOpen A ∧ y₀.1 ∈ A ∧
      IsOpen B ∧ (y₀, (0 : EuclideanHalfSpace 1)) ∈ B ∧
      (∀ x (hx : x ∈ A), Φcol ⟨x, hA_sub hx⟩ ∈ B) ∧
      (∀ x (hx : x ∈ A), inv (Φcol ⟨x, hA_sub hx⟩) = x) ∧
      (∀ p (hp : p ∈ B), Φcol ⟨inv p, hA_sub (hinv_BA hp)⟩ = p) ∧
      ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ inv B := by
  classical
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let ρHalf : X → EuclideanHalfSpace 1 :=
    fun x ↦ ⟨EuclideanSpace.single (0 : Fin 1) (ρ x), by simp [hρ.nonneg x]⟩
  have hρHalf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ 1) ∞ ρHalf := by
    intro x
    rw [contMDiffAt_iff]
    have hvec : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun z : X ↦ EuclideanSpace.single (0 : Fin 1) (ρ z)) := by
      have heq : (fun z : X ↦ EuclideanSpace.single (0 : Fin 1) (ρ z)) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ ρ := by
        funext z; ext i; fin_cases i; simp
      rw [heq]
      exact (ContinuousLinearMap.contDiff _).contMDiff.comp ρ.contMDiff
    refine ⟨(hvec.continuous.subtype_mk fun z ↦ by simp [hρ.nonneg z]).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (hvec x)).2
  let Φcol : U₀ → ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 :=
    fun x ↦ (r x, ρHalf x.1)
  have hΦcol_cd : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ Φcol :=
    hr_cd.prodMk (hρHalf_cd.comp contMDiff_subtype_val)
  obtain ⟨φ, Vb, εb, hy₀_φ, hφ⟩ :=
    TauCeti.exists_isProductCollarChart_of_mem_boundary (k := ∞) y₀.2
  let swap : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1 :=
    fun p ↦ (p.2, TauCeti.EuclideanHalfSpace.normalRay p.1)
  let u₀ : EuclideanSpace ℝ (Fin n) := (φ y₀.1).1
  have hu₀_Vb : u₀ ∈ Vb := hφ.fst_mem_base hy₀_φ
  have hφ_y₀ : φ y₀.1 = (u₀, 0) :=
    Prod.ext rfl (TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
      ((hφ.mem_boundary_iff y₀.1 hy₀_φ).mp y₀.2))
  let Uopen : Set X := (U₀ : Set X) ∩ φ.source ∩
    (Subtype.val '' (r ⁻¹' (Subtype.val ⁻¹' φ.source)))
  have hUopen_open : IsOpen Uopen := by
    have h1 : IsOpen (r ⁻¹' (Subtype.val ⁻¹' φ.source)) :=
      (φ.open_source.preimage continuous_subtype_val).preimage hr_cd.continuous
    have h2 : IsOpen (Subtype.val '' (r ⁻¹' (Subtype.val ⁻¹' φ.source))) :=
      U₀.isOpen.isOpenMap_subtype_val _ h1
    exact (U₀.isOpen.inter φ.open_source).inter h2
  have hy₀_Uopen : y₀.1 ∈ Uopen := by
    refine ⟨⟨hb_sub_U₀ y₀.2, hy₀_φ⟩, ⟨⟨y₀.1, hb_sub_U₀ y₀.2⟩, ?_, rfl⟩⟩
    change (r ⟨y₀.1, hb_sub_U₀ y₀.2⟩ : X) ∈ φ.source
    rwa [hr_bdry y₀ (hb_sub_U₀ y₀.2)]
  have htarget_sub : φ '' (Uopen ∩ φ.source) ⊆ φ.target :=
    (image_mono inter_subset_right).trans (by rw [φ.image_source_eq_target])
  have himg_open : IsOpen (φ '' (Uopen ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hUopen_open.inter φ.open_source) inter_subset_right
  have h0u₀_mem : (u₀, (0 : EuclideanHalfSpace 1)) ∈ φ '' (Uopen ∩ φ.source) :=
    ⟨y₀.1, ⟨hy₀_Uopen, hy₀_φ⟩, hφ_y₀⟩
  obtain ⟨V₁, W₁, hV₁_open, hW₁_open, hu₀_V₁, h0_W₁, hVW₁⟩ :=
    isOpen_prod_iff.mp himg_open u₀ 0 h0u₀_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    TauCeti.EuclideanHalfSpace.exists_normalIio_subset hW₁_open h0_W₁
  let ε₁ := min δ εb
  have hε₁_pos : 0 < ε₁ := lt_min hδ_pos hφ.height_pos
  let V₂ := V₁ ∩ Vb
  have hV₂_open : IsOpen V₂ := hV₁_open.inter hφ.isOpen_base
  have hu₀_V₂ : u₀ ∈ V₂ := ⟨hu₀_V₁, hu₀_Vb⟩
  let Uloc : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Iio ε₁ ×ˢ V₂
  have hUloc_open : IsOpen Uloc := isOpen_Iio.prod hV₂_open
  have h0u₀_Uloc : ((0 : ℝ), u₀) ∈ Uloc := ⟨hε₁_pos, hu₀_V₂⟩
  let Hn := TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin n))
  have hswap_mem : ∀ p ∈ Hn ∩ Uloc, swap p ∈ φ '' (Uopen ∩ φ.source) := by
    rintro ⟨t, u⟩ ⟨ht0, ⟨htε, huV₁, -⟩⟩
    have ht0' : 0 ≤ t := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp ht0
    have hnt : TauCeti.EuclideanHalfSpace.normalRay t ∈
        TauCeti.EuclideanHalfSpace.normalIio δ := by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIio,
        TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht0']
      exact lt_of_lt_of_le htε (min_le_left _ _)
    exact hVW₁ ⟨huV₁, hδ_sub hnt⟩
  have hψ_mem_Uopen : ∀ p ∈ Hn ∩ Uloc,
      φ.symm (swap p) ∈ Uopen ∧ φ.symm (swap p) ∈ φ.source := by
    intro p hp
    obtain ⟨x, hx, hφx⟩ := hswap_mem p hp
    have : φ.symm (swap p) = x := by rw [← hφx, φ.left_inv hx.2]
    rwa [this]
  let f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦
    if h : φ.symm (swap p) ∈ (U₀ : Set X) then
      (ρ (φ.symm (swap p)), (φ (r ⟨φ.symm (swap p), h⟩ : X)).1)
    else (0, 0)
  have hf_eq : ∀ (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p ∈ Hn ∩ Uloc),
      f p = (ρ (φ.symm (swap p)),
        (φ (r ⟨φ.symm (swap p), (hψ_mem_Uopen p hp).1.1.1⟩ : X)).1) := fun p hp ↦
    dite_eq_left_of_eq_true (eq_true (hψ_mem_Uopen p hp).1.1.1)
  have hswap_cd :
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        swap (Hn ∩ Uloc) :=
    contMDiffOn_swapNormalRay n (Hn ∩ Uloc) inter_subset_left
  have hf_smooth : ContDiffOn ℝ ∞ f (Hn ∩ Uloc) := by
    have hψ_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) ∞
        (fun p ↦ φ.symm (swap p)) (Hn ∩ Uloc) := by
      intro p hp
      have hmt : swap p ∈ φ.target := htarget_sub (hswap_mem p hp)
      exact ((hφ.contMDiffOn_symm (swap p) hmt).contMDiffAt
        (φ.open_target.mem_nhds hmt)).comp_contMDiffWithinAt p (hswap_cd p hp)
    have hf1_cd : ContDiffOn ℝ ∞ (fun p ↦ ρ (φ.symm (swap p))) (Hn ∩ Uloc) :=
      contMDiffOn_iff_contDiffOn.mp (ρ.contMDiff.comp_contMDiffOn hψ_cd)
    have hr_glob_cd : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞
        (fun x : X ↦
          if hx : x ∈ (U₀ : Set X) then (φ (r ⟨x, hx⟩ : X)).1 else 0) Uopen := by
      intro x hx
      have hxU₀ : x ∈ (U₀ : Set X) := hx.1.1
      have hrx_φ : (r ⟨x, hxU₀⟩ : X) ∈ φ.source := by
        rcases hx.2 with ⟨z, hz, hzx⟩
        have : z = ⟨x, hxU₀⟩ := Subtype.ext hzx
        rwa [← this]
      have hmap_r : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
          (fun z : U₀ ↦ (r z : X)) (⟨x, hxU₀⟩ : U₀) :=
        ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞)
          X).contMDiff.comp hr_cd) (⟨x, hxU₀⟩ : U₀)
      have hφ_r : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞
          (fun z : U₀ ↦ (φ (r z : X)).1) (⟨x, hxU₀⟩ : U₀) :=
        contMDiffAt_fst.comp (⟨x, hxU₀⟩ : U₀)
          (((hφ.contMDiffOn _ hrx_φ).contMDiffAt (φ.open_source.mem_nhds hrx_φ)).comp
            (⟨x, hxU₀⟩ : U₀) hmap_r)
      have h1 : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞
          (fun y : X ↦
            if hy : y ∈ (U₀ : Set X) then (φ (r ⟨y, hy⟩ : X)).1 else 0) x := by
        refine (contMDiffAt_subtype_iff (U := U₀) (x := (⟨x, hxU₀⟩ : U₀))).mp ?_
        exact hφ_r.congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            change (if hy : z.1 ∈ (U₀ : Set X) then (φ (r ⟨z.1, hy⟩ : X)).1 else 0) =
              (φ (r z : X)).1
            exact dite_eq_left_of_eq_true (eq_true z.2))
      exact h1.contMDiffWithinAt
    have hf2_cd : ContDiffOn ℝ ∞
        (fun p ↦ if h : φ.symm (swap p) ∈ (U₀ : Set X) then
          (φ (r ⟨φ.symm (swap p), h⟩ : X)).1 else 0) (Hn ∩ Uloc) :=
      contMDiffOn_iff_contDiffOn.mp
        (hr_glob_cd.comp hψ_cd fun p hp ↦ (hψ_mem_Uopen p hp).1)
    refine (hf1_cd.prodMk hf2_cd).congr fun p hp ↦ ?_
    have hmem := (hψ_mem_Uopen p hp).1.1.1
    rw [hf_eq p hp]
    refine Prod.ext rfl ?_
    change (φ (r ⟨φ.symm (swap p), hmem⟩ : X)).1 =
      if h : φ.symm (swap p) ∈ (U₀ : Set X) then
        (φ (r ⟨φ.symm (swap p), h⟩ : X)).1 else 0
    simp [hmem]
  have hf_bdry : ∀ u, ((0 : ℝ), u) ∈ Uloc → f (0, u) = (0, u) := by
    intro u hu
    have hmem : ((0 : ℝ), u) ∈ Hn ∩ Uloc :=
      ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr le_rfl, hu⟩
    have hψ := hψ_mem_Uopen (0, u) hmem
    have hsw : swap (0, u) = (u, 0) := by
      simp [swap, TauCeti.EuclideanHalfSpace.normalRay_zero]
    have hmt : (u, (0 : EuclideanHalfSpace 1)) ∈ φ.target :=
      hsw ▸ htarget_sub (hswap_mem _ hmem)
    have hφ_symm : φ (φ.symm (u, 0)) = (u, 0) := φ.right_inv hmt
    have hxb : (𝓡∂ (n + 1)).IsBoundaryPoint (φ.symm (u, 0)) := by
      have h1 := (hφ.mem_boundary_iff (φ.symm (u, 0)) (hsw ▸ hψ.2)).mpr
      rw [hφ_symm] at h1
      exact h1 rfl
    rw [hf_eq (0, u) hmem]
    have hρ0 : ρ (φ.symm (u, 0)) = 0 := (hρ.eq_zero_iff _).mpr hxb
    have hmemU₀ : φ.symm (u, 0) ∈ (U₀ : Set X) := by
      rw [← hsw]
      exact hψ.1.1.1
    have hsub_eq :
        (⟨φ.symm (swap (0, u)), hψ.1.1.1⟩ : U₀) = ⟨φ.symm (u, 0), hmemU₀⟩ :=
      Subtype.ext (congrArg φ.symm hsw)
    have hr0 : (r ⟨φ.symm (u, 0), hmemU₀⟩ : X) = φ.symm (u, 0) :=
      congrArg Subtype.val (hr_bdry ⟨φ.symm (u, 0), hxb⟩ hmemU₀)
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hsw, hρ0]
    · dsimp only
      rw [hsub_eq, hr0, hφ_symm]
  have hf0 : ∀ u, ((0 : ℝ), u) ∈ Uloc → (f (0, u)).1 = 0 := fun u hu ↦ by
    rw [hf_bdry u hu]
  have hf_nonneg : ∀ p ∈ Hn ∩ Uloc, 0 ≤ (f p).1 := fun p hp ↦ by
    rw [hf_eq p hp]
    exact hρ.nonneg _
  have hf_dwithin : DifferentiableWithinAt ℝ f Hn (0, u₀) :=
    ((hf_smooth (0, u₀) ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr le_rfl,
      h0u₀_Uloc⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (hUloc_open.mem_nhds h0u₀_Uloc))
  set D₀ := fderivWithin ℝ f Hn (0, u₀)
  have hD₀ : HasFDerivWithinAt f D₀ Hn (0, u₀) := hf_dwithin.hasFDerivWithinAt
  have hD₀_tang : ∀ v : EuclideanSpace ℝ (Fin n), D₀ (0, v) = (0, v) := by
    intro v
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun s ↦ (0, u₀ + s • v)
    have hγ0 : γ 0 = (0, u₀) := by simp [γ]
    have hγ_maps : ∀ s, γ s ∈ Hn :=
      fun _ ↦ TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr le_rfl
    have hγ_d : HasDerivAt γ (0, v) 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ u₀ + s • v) v 0 := by
        simpa using HasDerivAt.const_add u₀ ((hasDerivAt_id (0 : ℝ)).smul_const v)
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h2
    have hD₀' : HasFDerivWithinAt f D₀ Hn (γ 0) := by rwa [hγ0]
    have hcomp : HasDerivAt (f ∘ γ) (D₀ (0, v)) 0 :=
      hD₀'.comp_hasDerivAt 0 hγ_d (Eventually.of_forall hγ_maps)
    have hfg_ev : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := by
      have hpre : γ ⁻¹' Uloc ∈ 𝓝 (0 : ℝ) :=
        hγ_d.continuousAt.preimage_mem_nhds (hγ0 ▸ hUloc_open.mem_nhds h0u₀_Uloc)
      filter_upwards [hpre] with s hs
      exact hf_bdry (u₀ + s • v) hs
    exact hcomp.unique (hγ_d.congr_of_eventuallyEq hfg_ev)
  set c : ℝ := (D₀ (1, 0)).1
  set w : EuclideanSpace ℝ (Fin n) := (D₀ (1, 0)).2
  have hD₀_apply :
      ∀ p : ℝ × EuclideanSpace ℝ (Fin n), D₀ p = (c * p.1, p.1 • w + p.2) := by
    intro ⟨s, v⟩
    have hdecomp : (s, v) = s • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, v) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, hD₀_tang v]
    ext
    · simp [c, mul_comm]
    · simp [w]
  have hc_nonneg : 0 ≤ c := by
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun t ↦ (t, u₀)
    have hγ_d : HasDerivWithinAt γ (1, 0) (Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).prodMk (hasDerivWithinAt_const 0 (Ici 0) u₀)
    have hcomp1 : HasDerivWithinAt (f ∘ γ) (D₀ (1, 0)) (Ici 0) 0 :=
      hD₀.comp_hasDerivWithinAt 0 hγ_d
        (fun t ht ↦ TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr ht)
    have hfst : HasFDerivAt
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))) (f (γ 0)) :=
      ContinuousLinearMap.hasFDerivAt _
    have hcomp : HasDerivWithinAt (fun t ↦ (f (t, u₀)).1) c (Ici 0) 0 := by
      convert hfst.comp_hasDerivWithinAt 0 hcomp1 <;> rfl
    have hloc_nonneg : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, (f (0, u₀)).1 ≤ (f (t, u₀)).1 := by
      rw [hf0 u₀ h0u₀_Uloc]
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hε₁_pos)] with t ht0 htε
      exact hf_nonneg (t, u₀)
        ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr ht0, ⟨htε, hu₀_V₂⟩⟩
    exact derivWithin_nonneg_of_eventually_ge_zero hcomp hloc_nonneg
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    have hρ_zero_d : HasFDerivWithinAt (fun p ↦ ρ (φ.symm (swap p)))
        (0 : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) Hn (0, u₀) := by
      have h1 : HasFDerivWithinAt (fun p ↦ (f p).1)
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp D₀) Hn (0, u₀) := by
        convert (ContinuousLinearMap.fst ℝ ℝ
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasFDerivWithinAt (0, u₀) hD₀
        rfl
      have hzeroL :
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp D₀ = 0 := by
        apply ContinuousLinearMap.ext
        intro p
        simp [hD₀_apply, hc0]
      rw [hzeroL] at h1
      refine h1.congr_of_eventuallyEq ?_ ?_
      · rw [eventuallyEq_iff_exists_mem]
        refine ⟨Hn ∩ Uloc,
          inter_mem_nhdsWithin _ (hUloc_open.mem_nhds h0u₀_Uloc), fun p hp ↦ ?_⟩
        dsimp only
        rw [hf_eq p hp]
      · rw [hf_eq (0, u₀)
          ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr le_rfl, h0u₀_Uloc⟩]
    let ψ_map : EuclideanHalfSpace (n + 1) → X := fun z ↦
      φ.symm (swap (halfSpaceLinearEquiv n z.1))
    let p₀ : EuclideanHalfSpace (n + 1) :=
      ⟨(halfSpaceLinearEquiv n).symm (0, u₀), by simp⟩
    have hψ_at : ψ_map p₀ = y₀.1 := by
      have hsw : swap (0, u₀) = (u₀, 0) := by
        simp [swap, TauCeti.EuclideanHalfSpace.normalRay_zero]
      simp only [ψ_map, p₀, ContinuousLinearEquiv.apply_symm_apply, hsw, ← hφ_y₀,
        φ.left_inv hy₀_φ]
    have hψ_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ψ_map p₀ := by
      have h1 : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
          (fun z : EuclideanHalfSpace (n + 1) ↦ swap (halfSpaceLinearEquiv n z.1)) p₀ := by
        have heq : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ((𝓡 n).prod (𝓡∂ 1)) ∞
            swap Hn :=
          contMDiffOn_swapNormalRay n Hn Subset.rfl
        have hlin : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
            (fun z : EuclideanHalfSpace (n + 1) ↦ halfSpaceLinearEquiv n z.1) :=
          (halfSpaceLinearEquiv n).contDiff.contMDiff.comp (𝓡∂ (n + 1)).contMDiff
        have hcomp := heq.comp_contMDiff hlin fun z ↦
          TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr z.2
        exact hcomp p₀
      have hmt : swap (halfSpaceLinearEquiv n p₀.1) ∈ φ.target := by
        have hsw : swap (0, u₀) = (u₀, 0) := by
          simp [swap, TauCeti.EuclideanHalfSpace.normalRay_zero]
        simpa [p₀, hsw, ← hφ_y₀] using φ.map_source hy₀_φ
      exact ((hφ.contMDiffOn_symm _ hmt).contMDiffAt
        (φ.open_target.mem_nhds hmt)).comp p₀ h1
    let φ_map : X → EuclideanHalfSpace (n + 1) := fun x ↦ prodToHalfSpace n (φ x)
    have hφ_map_at : φ_map y₀.1 = p₀ := by
      ext i; simp [φ_map, prodToHalfSpace, hφ_y₀, p₀]
    have hφ_map_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ φ_map y₀.1 :=
      (contMDiff_prod_to_halfSpace n (φ y₀.1)).comp y₀.1
        ((hφ.contMDiffOn y₀.1 hy₀_φ).contMDiffAt (φ.open_source.mem_nhds hy₀_φ))
    have hcomp_id : (ψ_map ∘ φ_map) =ᶠ[𝓝 y₀.1] id := by
      filter_upwards [φ.open_source.mem_nhds hy₀_φ] with x hx
      have hsw : swap ((φ x).2.1 0, (φ x).1) = φ x :=
        Prod.ext rfl (TauCeti.EuclideanHalfSpace.normalRay_normalCoord (φ x).2)
      simp only [Function.comp_apply, ψ_map, φ_map, prodToHalfSpace,
        ContinuousLinearEquiv.apply_symm_apply, hsw, φ.left_inv hx, id_eq]
    have hρ_comp_zero : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ ∘ ψ_map) p₀ = 0 := by
      have hfd_comp : HasFDerivWithinAt ((ρ ∘ ψ_map) ∘ (𝓡∂ (n + 1)).symm)
          (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
          (range (𝓡∂ (n + 1))) p₀.1 := by
        have h1 := hρ_zero_d.comp p₀.1 (halfSpaceLinearEquiv n).hasFDerivWithinAt
          (halfSpaceLinearEquiv_mapsTo_upperHalfSpace n)
        rw [ContinuousLinearMap.zero_comp] at h1
        refine h1.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : 0 ≤ z 0 := by simpa [range_modelWithCornersEuclideanHalfSpace] using hz
          simp [ψ_map, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0]
        · simp only [Function.comp_apply, ψ_map,
            modelWithCornersEuclideanHalfSpace_symm_apply_of_le p₀.2]
      have hmf : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ ∘ ψ_map) p₀ 0 :=
        ⟨ρ.contMDiff.continuous.continuousAt.comp hψ_cd.continuousAt, hfd_comp⟩
      exact hmf.mfderiv
    have hmf_ρ : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ y₀.1 = 0 := by
      have h1 : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ ∘ ψ_map ∘ φ_map) y₀.1 =
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ y₀.1 :=
        Filter.EventuallyEq.mfderiv_eq (by
          filter_upwards [hcomp_id] with x hx
          exact congrArg ρ hx)
      rw [← h1]
      have hmd1 :
          MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ ∘ ψ_map) (φ_map y₀.1) := by
        rw [hφ_map_at]
        exact ((ρ.contMDiff (ψ_map p₀)).comp p₀ hψ_cd).mdifferentiableAt (by simp)
      have h2 := mfderiv_comp y₀.1 hmd1 (hφ_map_cd.mdifferentiableAt (by simp))
      have hzero : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ ∘ ψ_map) (φ_map y₀.1) = 0 := by
        rw [hφ_map_at]
        exact hρ_comp_zero
      change mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ((ρ ∘ ψ_map) ∘ φ_map) y₀.1 = 0
      rw [h2, hzero, ContinuousLinearMap.zero_comp]
    exact hρ.mfderiv_ne_zero y₀.2 hmf_ρ
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne_zero)
  let L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ (c * p.1, p.1 • w + p.2)
        invFun := fun q ↦ (c⁻¹ * q.1, q.2 - (c⁻¹ * q.1) • w)
        map_add' := fun p₁ p₂ ↦ Prod.ext (mul_add c p₁.1 p₂.1)
          (by
            change (p₁.1 + p₂.1) • w + (p₁.2 + p₂.2) =
              (p₁.1 • w + p₁.2) + (p₂.1 • w + p₂.2)
            rw [add_smul]; abel)
        map_smul' := fun s p ↦ Prod.ext (by simp [mul_left_comm])
          (by simp [smul_add, smul_smul])
        left_inv := fun ⟨s, v⟩ ↦ Prod.ext (inv_mul_cancel_left₀ hc_ne_zero s)
          (by dsimp only; rw [inv_mul_cancel_left₀ hc_ne_zero, add_sub_cancel_left])
        right_inv := fun ⟨s, v⟩ ↦ Prod.ext (mul_inv_cancel_left₀ hc_ne_zero s)
          (by dsimp only; rw [add_sub_cancel]) }
  have hL_eq : (L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] _) = D₀ :=
    ContinuousLinearMap.ext fun p ↦ (hD₀_apply p).symm
  have hL_deriv :
      HasFDerivWithinAt f (L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] _) Hn (0, u₀) := by
    rwa [hL_eq]
  have hL_pos : 0 < (L (1, 0)).1 := by simpa [L] using hc_pos
  obtain ⟨V_inv, W_inv, g_inv, hV_inv_open, h0u₀_V, hV_sub_Uloc, hW_inv_open, hf0_W,
      hg_inv_cd, hf_maps, hg_maps, hleft, hright⟩ :=
    exists_halfSpace_localInverse_contDiffOn hUloc_open h0u₀_Uloc hf_smooth hf0 hf_nonneg
      hL_deriv hL_pos
  have h0u₀_W : ((0 : ℝ), u₀) ∈ W_inv := by rwa [hf_bdry u₀ h0u₀_Uloc] at hf0_W
  let W_shrunk := W_inv ∩ (Iio εb ×ˢ Vb)
  have hW_sh_open : IsOpen W_shrunk := hW_inv_open.inter (isOpen_Iio.prod hφ.isOpen_base)
  have h0u₀_Wsh : ((0 : ℝ), u₀) ∈ W_shrunk := ⟨h0u₀_W, hφ.height_pos, hu₀_Vb⟩
  let B : Set (↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1) :=
    {p | (p.1 : X) ∈ φ.source ∧ (p.2.1 0, (φ (p.1 : X)).1) ∈ W_shrunk}
  have hB_open : IsOpen B := by
    have h1 : IsOpen {p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 |
        (p.1 : X) ∈ φ.source} :=
      (φ.open_source.preimage continuous_subtype_val).preimage continuous_fst
    have hcont_toW : ContinuousOn
        (fun p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦
          (p.2.1 0, (φ (p.1 : X)).1))
        {p | (p.1 : X) ∈ φ.source} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn.prodMk
        (continuous_fst.comp_continuousOn
          (φ.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
            fun _ hp ↦ hp))
    exact hcont_toW.isOpen_inter_preimage h1 hW_sh_open
  have hy₀_B : (y₀, (0 : EuclideanHalfSpace 1)) ∈ B :=
    ⟨hy₀_φ, by simpa [hφ_y₀] using h0u₀_Wsh⟩
  let inv : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 → X := fun p ↦
    φ.symm (swap (g_inv (p.2.1 0, (φ (p.1 : X)).1)))
  let A : Set X :=
    {x | ∃ hx : x ∈ (U₀ : Set X), x ∈ φ.source ∧ ((φ x).2.1 0, (φ x).1) ∈ V_inv ∧
      Φcol ⟨x, hx⟩ ∈ B}
  have hA_sub_U₀ : A ⊆ (U₀ : Set X) := fun _ hx ↦ hx.1
  have hA_open : IsOpen A := by
    have h1 : IsOpen (Subtype.val '' (Φcol ⁻¹' B)) :=
      U₀.isOpen.isOpenMap_subtype_val _ (hB_open.preimage hΦcol_cd.continuous)
    have h2 : IsOpen (φ.source ∩ (fun x ↦ ((φ x).2.1 0, (φ x).1)) ⁻¹' V_inv) := by
      have hcont : ContinuousOn (fun x : X ↦ ((φ x).2.1 0, (φ x).1)) φ.source :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst).comp_continuousOn
            φ.continuousOn
      exact hcont.isOpen_inter_preimage φ.open_source hV_inv_open
    have hA_eq : A = (Subtype.val '' (Φcol ⁻¹' B)) ∩
        (φ.source ∩ (fun x ↦ ((φ x).2.1 0, (φ x).1)) ⁻¹' V_inv) := by
      ext x
      constructor
      · rintro ⟨hxU, hxφ, hxV, hxB⟩
        exact ⟨⟨⟨x, hxU⟩, hxB, rfl⟩, hxφ, hxV⟩
      · rintro ⟨⟨z, hzB, rfl⟩, hxφ, hxV⟩
        exact ⟨z.2, hxφ, hxV, hzB⟩
    rw [hA_eq]
    exact h1.inter h2
  have hy₀_A : y₀.1 ∈ A := by
    refine ⟨hb_sub_U₀ y₀.2, hy₀_φ, by simpa [hφ_y₀] using h0u₀_V, ?_⟩
    have hΦ0 : Φcol ⟨y₀.1, hb_sub_U₀ y₀.2⟩ = (y₀, 0) := by
      refine Prod.ext (hr_bdry y₀ (hb_sub_U₀ y₀.2)) ?_
      ext i; fin_cases i
      simp [Φcol, ρHalf, (hρ.eq_zero_iff y₀.1).mpr y₀.2]
    rwa [hΦ0]
  have hinv_prop : ∀ p ∈ B,
      ∃ hmem : inv p ∈ (U₀ : Set X),
        inv p ∈ φ.source ∧ ((φ (inv p)).2.1 0, (φ (inv p)).1) ∈ V_inv ∧
        Φcol ⟨inv p, hmem⟩ = p := by
    intro p hp
    have hp_mem : (p.2.1 0, (φ (p.1 : X)).1) ∈ Hn ∩ W_inv :=
      ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr p.2.2, hp.2.1⟩
    have hg_in_V : g_inv (p.2.1 0, (φ (p.1 : X)).1) ∈ Hn ∩ V_inv := hg_maps hp_mem
    have hg_in_Uloc : g_inv (p.2.1 0, (φ (p.1 : X)).1) ∈ Hn ∩ Uloc :=
      ⟨hg_in_V.1, hV_sub_Uloc hg_in_V.2⟩
    have hψ_mem := hψ_mem_Uopen _ hg_in_Uloc
    have hswap_tgt : swap (g_inv (p.2.1 0, (φ (p.1 : X)).1)) ∈ φ.target :=
      htarget_sub (hswap_mem _ hg_in_Uloc)
    have hφ_inv : φ (inv p) = swap (g_inv (p.2.1 0, (φ (p.1 : X)).1)) :=
      φ.right_inv hswap_tgt
    have hcoord_inv :
        ((φ (inv p)).2.1 0, (φ (inv p)).1) = g_inv (p.2.1 0, (φ (p.1 : X)).1) := by
      rw [hφ_inv]
      have hg0 : 0 ≤ (g_inv (p.2.1 0, (φ (p.1 : X)).1)).1 :=
        TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hg_in_V.1
      ext
      · simp [swap, TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hg0]
      · rfl
    refine ⟨hψ_mem.1.1.1, hψ_mem.2, hcoord_inv.symm ▸ hg_in_V.2, ?_⟩
    have hfg : f (g_inv (p.2.1 0, (φ (p.1 : X)).1)) = (p.2.1 0, (φ (p.1 : X)).1) :=
      hright hp_mem
    rw [hf_eq _ hg_in_Uloc] at hfg
    have h1 : ρ (inv p) = p.2.1 0 := congrArg Prod.fst hfg
    have h2 : (φ (r ⟨inv p, hψ_mem.1.1.1⟩ : X)).1 = (φ (p.1 : X)).1 :=
      congrArg Prod.snd hfg
    refine Prod.ext ?_ ?_
    · have hr_src : (r ⟨inv p, hψ_mem.1.1.1⟩ : X) ∈ φ.source := by
        rcases hψ_mem.1.2 with ⟨z, hz, hzx⟩
        have : z = ⟨inv p, hψ_mem.1.1.1⟩ := Subtype.ext hzx
        rwa [← this]
      have hr_0 : (φ (r ⟨inv p, hψ_mem.1.1.1⟩ : X)).2 = 0 :=
        TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
          ((hφ.mem_boundary_iff _ hr_src).mp (r ⟨inv p, hψ_mem.1.1.1⟩).2)
      have hp_0 : (φ (p.1 : X)).2 = 0 :=
        TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr ((hφ.mem_boundary_iff _ hp.1).mp p.1.2)
      exact Subtype.ext (φ.injOn hr_src hp.1 (Prod.ext h2 (hr_0.trans hp_0.symm)))
    · ext i; fin_cases i
      simpa [Φcol, ρHalf] using h1
  have hinv_maps : MapsTo inv B A := fun p hp ↦ by
    obtain ⟨hU, hφm, hV, hΦ⟩ := hinv_prop p hp
    exact ⟨hU, hφm, hV, hΦ.symm ▸ hp⟩
  have hright_AB :
      ∀ p (hp : p ∈ B), Φcol ⟨inv p, hA_sub_U₀ (hinv_maps hp)⟩ = p := fun p hp ↦ by
    obtain ⟨_, _, _, hΦ⟩ := hinv_prop p hp
    exact hΦ
  have hleft_AB : ∀ x (hx : x ∈ A), inv (Φcol ⟨x, hA_sub_U₀ hx⟩) = x := by
    intro x hx
    have hx_in_V : ((φ x).2.1 0, (φ x).1) ∈ Hn ∩ V_inv :=
      ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (φ x).2.2, hx.2.2.1⟩
    have hx_in_Uloc : ((φ x).2.1 0, (φ x).1) ∈ Hn ∩ Uloc :=
      ⟨hx_in_V.1, hV_sub_Uloc hx_in_V.2⟩
    have hsw_x : swap ((φ x).2.1 0, (φ x).1) = φ x :=
      Prod.ext rfl (TauCeti.EuclideanHalfSpace.normalRay_normalCoord (φ x).2)
    have hψ_x : φ.symm (swap ((φ x).2.1 0, (φ x).1)) = x := by
      rw [hsw_x, φ.left_inv hx.2.1]
    have hfx : f ((φ x).2.1 0, (φ x).1) =
        ((Φcol ⟨x, hA_sub_U₀ hx⟩).2.1 0,
          (φ ((Φcol ⟨x, hA_sub_U₀ hx⟩).1 : X)).1) := by
      rw [hf_eq _ hx_in_Uloc]
      simp only [hψ_x, Φcol, ρHalf]
      ext
      · simp
      · rfl
    have hgf := hleft hx_in_V
    rw [hfx] at hgf
    change φ.symm (swap (g_inv ((Φcol ⟨x, hA_sub_U₀ hx⟩).2.1 0,
      (φ ((Φcol ⟨x, hA_sub_U₀ hx⟩).1 : X)).1))) = x
    rw [hgf, hψ_x]
  have hinv_cd : ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ inv B := by
    have hcoord_cd :
        ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
          (fun p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦
            (p.2.1 0, (φ (p.1 : X)).1)) B := by
      have h1 : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦ p.2.1 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp
          (𝓡∂ 1).contMDiff).comp contMDiff_snd
      have h2 : ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) ∞
          (fun p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦
            (φ (p.1 : X)).1) B := by
        intro p hp
        have hsub : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞
            (fun q : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦ (q.1 : X)) :=
          (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞)
            X).contMDiff.comp contMDiff_fst
        exact (contMDiffAt_fst.comp p (((hφ.contMDiffOn _ hp.1).contMDiffAt
          (φ.open_source.mem_nhds hp.1)).comp p (hsub p))).contMDiffWithinAt
      exact h1.contMDiffOn.prodMk_space h2
    have hginv_comp :
        ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
          (fun p : ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 ↦
            g_inv (p.2.1 0, (φ (p.1 : X)).1)) B :=
      (contMDiffOn_iff_contDiffOn.mpr hg_inv_cd).comp hcoord_cd fun p hp ↦
        ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr p.2.2, hp.2.1⟩
    have hsw_comp : ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun p ↦ swap (g_inv (p.2.1 0, (φ (p.1 : X)).1))) B :=
      hswap_cd.comp hginv_comp fun p hp ↦ by
        have hm := hg_maps ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr p.2.2, hp.2.1⟩
        exact ⟨hm.1, hV_sub_Uloc hm.2⟩
    exact hφ.contMDiffOn_symm.comp hsw_comp fun p hp ↦ by
      have hm := hg_maps ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr p.2.2, hp.2.1⟩
      exact htarget_sub (hswap_mem _ ⟨hm.1, hV_sub_Uloc hm.2⟩)
  exact ⟨A, B, inv, hA_sub_U₀, hinv_maps, hA_open, hy₀_A, hB_open, hy₀_B,
    fun _ hx ↦ hx.2.2.2, hleft_AB, hright_AB, hinv_cd⟩

/-- Every compact smooth manifold with boundary $(X, \rho)$ admits a global smooth $\rho$-adapted
collar diffeomorphism `{x | ρ x < ε} ≃ₘ^∞ ∂X × [0, ε)`. -/
theorem exists_rhoCollar {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (hρ : IsSmoothBoundaryDefFun ρ) :
    Nonempty (RhoCollar ρ) := by
  classical
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  by_cases hbdry : IsEmpty ↥((𝓡∂ (n + 1)).boundary X)
  · have hb_empty : (𝓡∂ (n + 1)).boundary X = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      exact fun hx ↦ hbdry.false ⟨x, hx⟩
    obtain ⟨ε, hε, hsub⟩ :=
      exists_sublevel_subset_of_isOpen_boundary hρ isOpen_empty (hb_empty ▸ Subset.rfl)
    let U : TopologicalSpace.Opens X :=
      ⟨{x : X | ρ x < ε}, isOpen_lt ρ.contMDiff.continuous continuous_const⟩
    have hU_empty : IsEmpty U := ⟨fun x ↦ hsub x.2⟩
    have hP_empty :
        IsEmpty (↥((𝓡∂ (n + 1)).boundary X) ×
          TauCeti.EuclideanHalfSpace.normalIioOpens ε) :=
      ⟨fun p ↦ hbdry.false p.1⟩
    let Φ : Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
        U (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε) ∞ :=
      { toEquiv := Equiv.equivOfIsEmpty U _
        contMDiff_toFun := fun x ↦ (hU_empty.false x).elim
        contMDiff_invFun := fun p ↦ (hP_empty.false p).elim }
    exact ⟨⟨ε, hε, U, rfl, Φ, fun x ↦ (hU_empty.false x).elim,
      fun y ↦ (hbdry.false y).elim⟩⟩
  rw [not_isEmpty_iff] at hbdry
  have hcomp_b : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) :=
    isCompact_iff_compactSpace.mp (isClosed_boundary_of_isSmoothBoundaryDefFun hρ).isCompact
  obtain ⟨U₀, r, hb_sub_U₀, hr_cd, hr_bdry⟩ := exists_boundary_retraction ρ hρ hbdry
  let ρHalf : X → EuclideanHalfSpace 1 :=
    fun x ↦ ⟨EuclideanSpace.single (0 : Fin 1) (ρ x), by simp [hρ.nonneg x]⟩
  have hρHalf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ 1) ∞ ρHalf := by
    intro x
    rw [contMDiffAt_iff]
    have hvec : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun z : X ↦ EuclideanSpace.single (0 : Fin 1) (ρ z)) := by
      have heq : (fun z : X ↦ EuclideanSpace.single (0 : Fin 1) (ρ z)) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ ρ := by
        funext z; ext i; fin_cases i; simp
      rw [heq]
      exact (ContinuousLinearMap.contDiff _).contMDiff.comp ρ.contMDiff
    refine ⟨(hvec.continuous.subtype_mk fun z ↦ by simp [hρ.nonneg z]).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (hvec x)).2
  let Φcol : U₀ → ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 :=
    fun x ↦ (r x, ρHalf x.1)
  have hΦcol_cd : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ Φcol :=
    hr_cd.prodMk (hρHalf_cd.comp contMDiff_subtype_val)
  have hlocal_diffeo := exists_local_collar_diffeo ρ hρ U₀ r hb_sub_U₀ hr_cd hr_bdry
  choose A B inv hA_sub hinv_BA hA_open hy_A hB_open hy_B hΦ_AB hleft_AB hright_AB hinv_cd
    using hlocal_diffeo
  let Ucov : Set X := ⋃ y : ↥((𝓡∂ (n + 1)).boundary X), A y
  have hUcov_open : IsOpen Ucov := isOpen_iUnion hA_open
  have hb_Ucov : (𝓡∂ (n + 1)).boundary X ⊆ Ucov := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hy_A ⟨x, hx⟩⟩
  have hUcov_sub : Ucov ⊆ (U₀ : Set X) := iUnion_subset hA_sub
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ :=
    exists_sublevel_subset_of_isOpen_boundary hρ hUcov_open hb_Ucov
  have hex_inj : ∃ ε₂ > 0, ∃ hε₂ : ε₂ ≤ ε₁,
      ∀ x₁ x₂ (h₁ : ρ x₁ < ε₂) (h₂ : ρ x₂ < ε₂),
        Φcol ⟨x₁, hUcov_sub (hε₁_sub (lt_of_lt_of_le h₁ hε₂))⟩ =
          Φcol ⟨x₂, hUcov_sub (hε₁_sub (lt_of_lt_of_le h₂ hε₂))⟩ →
        x₁ = x₂ := by
    by_contra hnot
    push Not at hnot
    have hseq : ∀ m : ℕ, ∃ x₁ x₂ : X,
        ∃ (h₁ : ρ x₁ < min ε₁ (1 / ((m : ℝ) + 1)))
          (h₂ : ρ x₂ < min ε₁ (1 / ((m : ℝ) + 1))),
          Φcol ⟨x₁, hUcov_sub (hε₁_sub (lt_of_lt_of_le h₁ (min_le_left _ _)))⟩ =
            Φcol ⟨x₂, hUcov_sub (hε₁_sub (lt_of_lt_of_le h₂ (min_le_left _ _)))⟩ ∧
          x₁ ≠ x₂ := fun m ↦ by
      have hm_pos : 0 < min ε₁ (1 / ((m : ℝ) + 1)) := lt_min hε₁_pos (by positivity)
      obtain ⟨x₁, x₂, h₁, h₂, hΦ, hne⟩ :=
        hnot (min ε₁ (1 / ((m : ℝ) + 1))) hm_pos (min_le_left _ _)
      exact ⟨x₁, x₂, h₁, h₂, hΦ, hne⟩
    choose x₁ x₂ hx₁ hx₂ hΦeq hne using hseq
    obtain ⟨ab, -, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun m ↦ (x₁ m, x₂ m)) (fun _ ↦ mem_univ _)
    rcases ab with ⟨a, b⟩
    have ha_lim : Tendsto (x₁ ∘ ψ) atTop (𝓝 a) :=
      (continuous_fst.tendsto (a, b)).comp hψ_lim
    have hb_lim : Tendsto (x₂ ∘ ψ) atTop (𝓝 b) :=
      (continuous_snd.tendsto (a, b)).comp hψ_lim
    have hρ_tendsto : ∀ (u : ℕ → X) (z : X),
        Tendsto u atTop (𝓝 z) → (∀ k, ρ (u k) < 1 / ((ψ k : ℝ) + 1)) → ρ z = 0 := by
      intro u z hu hlt
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
      have hρu : Tendsto (fun k ↦ ρ (u k)) atTop (𝓝 (ρ z)) :=
        (ρ.contMDiff.continuous.tendsto z).comp hu
      exact le_antisymm
        (le_of_tendsto_of_tendsto hρu h0 (Eventually.of_forall fun k ↦ (hlt k).le))
        (hρ.nonneg z)
    have ha_bdry : (𝓡∂ (n + 1)).IsBoundaryPoint a :=
      (hρ.eq_zero_iff a).mp (hρ_tendsto (x₁ ∘ ψ) a ha_lim fun k ↦
        lt_of_lt_of_le (hx₁ (ψ k)) (min_le_right _ _))
    have hb_bdry : (𝓡∂ (n + 1)).IsBoundaryPoint b :=
      (hρ.eq_zero_iff b).mp (hρ_tendsto (x₂ ∘ ψ) b hb_lim fun k ↦
        lt_of_lt_of_le (hx₂ (ψ k)) (min_le_right _ _))
    have hra_lim : Tendsto (fun k ↦ r ⟨x₁ (ψ k),
        hUcov_sub (hε₁_sub (lt_of_lt_of_le (hx₁ (ψ k)) (min_le_left _ _)))⟩) atTop
        (𝓝 (r ⟨a, hb_sub_U₀ ha_bdry⟩)) :=
      (hr_cd.continuous.tendsto _).comp (tendsto_subtype_rng.mpr ha_lim)
    have hrb_lim : Tendsto (fun k ↦ r ⟨x₂ (ψ k),
        hUcov_sub (hε₁_sub (lt_of_lt_of_le (hx₂ (ψ k)) (min_le_left _ _)))⟩) atTop
        (𝓝 (r ⟨b, hb_sub_U₀ hb_bdry⟩)) :=
      (hr_cd.continuous.tendsto _).comp (tendsto_subtype_rng.mpr hb_lim)
    have hr_eq_lim : r ⟨a, hb_sub_U₀ ha_bdry⟩ = r ⟨b, hb_sub_U₀ hb_bdry⟩ := by
      have hrb_lim' : Tendsto (fun k ↦ r ⟨x₁ (ψ k),
          hUcov_sub (hε₁_sub (lt_of_lt_of_le (hx₁ (ψ k)) (min_le_left _ _)))⟩) atTop
          (𝓝 (r ⟨b, hb_sub_U₀ hb_bdry⟩)) := by
        have hreq : ∀ k,
            r ⟨x₁ (ψ k),
              hUcov_sub (hε₁_sub (lt_of_lt_of_le (hx₁ (ψ k)) (min_le_left _ _)))⟩ =
            r ⟨x₂ (ψ k),
              hUcov_sub (hε₁_sub (lt_of_lt_of_le (hx₂ (ψ k)) (min_le_left _ _)))⟩ :=
          fun k ↦ congrArg Prod.fst (hΦeq (ψ k))
        simpa only [hreq] using hrb_lim
      exact tendsto_nhds_unique hra_lim hrb_lim'
    have hab : a = b := by
      have hra := congrArg Subtype.val (hr_bdry ⟨a, ha_bdry⟩ (hb_sub_U₀ ha_bdry))
      have hrb := congrArg Subtype.val (hr_bdry ⟨b, hb_bdry⟩ (hb_sub_U₀ hb_bdry))
      have := congrArg Subtype.val hr_eq_lim
      rwa [hra, hrb] at this
    subst hab
    have hev₁ : ∀ᶠ k in atTop, x₁ (ψ k) ∈ A ⟨a, ha_bdry⟩ :=
      ha_lim.eventually ((hA_open ⟨a, ha_bdry⟩).mem_nhds (hy_A ⟨a, ha_bdry⟩))
    have hev₂ : ∀ᶠ k in atTop, x₂ (ψ k) ∈ A ⟨a, ha_bdry⟩ :=
      hb_lim.eventually ((hA_open ⟨a, ha_bdry⟩).mem_nhds (hy_A ⟨a, ha_bdry⟩))
    obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
    have h1 := hleft_AB ⟨a, ha_bdry⟩ (x₁ (ψ k)) hk₁
    have h2 := hleft_AB ⟨a, ha_bdry⟩ (x₂ (ψ k)) hk₂
    have heq_x : x₁ (ψ k) = x₂ (ψ k) := by
      rw [← h1, ← h2]
      exact congrArg (inv ⟨a, ha_bdry⟩) (hΦeq (ψ k))
    exact hne (ψ k) heq_x
  obtain ⟨ε₂, hε₂_pos, hε₂_le, hΦ_inj⟩ := hex_inj
  -- Find `ε₃ > 0` with `∂X × [0, ε₃) ⊆ ⋃ y, B y` and set `ε₀ = min ε₂ ε₃`.
  have hex_eps3 : ∃ ε₃ > 0, ∀ (y : ↥((𝓡∂ (n + 1)).boundary X))
      (t : EuclideanHalfSpace 1),
      t.1 0 < ε₃ → (y, t) ∈ ⋃ z : ↥((𝓡∂ (n + 1)).boundary X), B z := by
    have hcover : ∀ y : ↥((𝓡∂ (n + 1)).boundary X),
        ∃ (V : Set ↥((𝓡∂ (n + 1)).boundary X)) (δ : ℝ),
          IsOpen V ∧ y ∈ V ∧ 0 < δ ∧
          V ×ˢ TauCeti.EuclideanHalfSpace.normalIio δ ⊆ B y := fun y ↦ by
      obtain ⟨V, W, hV, hW, hyV, h0W, hVW⟩ :=
        isOpen_prod_iff.mp (hB_open y) y 0 (hy_B y)
      obtain ⟨δ, hδ, hδW⟩ := TauCeti.EuclideanHalfSpace.exists_normalIio_subset hW h0W
      exact ⟨V, δ, hV, hyV, hδ, fun p hp ↦ hVW ⟨hp.1, hδW hp.2⟩⟩
    choose V δ hV_open hyV hδ_pos hVδ using hcover
    obtain ⟨s, hs⟩ :=
      isCompact_univ.elim_finite_subcover V hV_open (fun y _ ↦ mem_iUnion.mpr ⟨y, hyV y⟩)
    obtain ⟨y₀⟩ := hbdry
    have hs_ne : s.Nonempty := by
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hs (mem_univ y₀))
      exact ⟨z, hz⟩
    let ε₃ := s.inf' hs_ne δ
    have hε₃_pos : 0 < ε₃ := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hδ_pos z
    refine ⟨ε₃, hε₃_pos, fun y t ht ↦ ?_⟩
    obtain ⟨z, hzs, hyVz⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have ht_δ : t ∈ TauCeti.EuclideanHalfSpace.normalIio (δ z) := by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIio]
      exact lt_of_lt_of_le ht (Finset.inf'_le δ hzs)
    exact mem_iUnion.mpr ⟨z, hVδ z ⟨hyVz, ht_δ⟩⟩
  obtain ⟨ε₃, hε₃_pos, hε₃_cov⟩ := hex_eps3
  let ε₀ := min ε₂ ε₃
  have hε₀_pos : 0 < ε₀ := lt_min hε₂_pos hε₃_pos
  have hε₀_le₂ : ε₀ ≤ ε₂ := min_le_left _ _
  have hε₀_le₃ : ε₀ ≤ ε₃ := min_le_right _ _
  let Ucol : TopologicalSpace.Opens X :=
    ⟨{x : X | ρ x < ε₀}, isOpen_lt ρ.contMDiff.continuous continuous_const⟩
  have hUcol_sub_U₀ : (Ucol : Set X) ⊆ (U₀ : Set X) := fun x hx ↦
    hUcov_sub (hε₁_sub (lt_of_lt_of_le hx (hε₀_le₂.trans hε₂_le)))
  let fwd : Ucol →
      ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀ :=
    fun x ↦
      ((Φcol ⟨x.1, hUcol_sub_U₀ x.2⟩).1,
        ⟨(Φcol ⟨x.1, hUcol_sub_U₀ x.2⟩).2, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
          have hx_lt : ρ x.1 < ε₀ := x.2
          simpa [Φcol, ρHalf] using hx_lt⟩)
  have hbwd_ex :
      ∀ p : ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀,
        ∃ z : ↥((𝓡∂ (n + 1)).boundary X),
          (p.1, (p.2 : EuclideanHalfSpace 1)) ∈ B z := fun p ↦
    mem_iUnion.mp (hε₃_cov p.1 p.2
      (lt_of_lt_of_le (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2) hε₀_le₃))
  have hinv_indep :
      ∀ (p : ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀)
        (z : ↥((𝓡∂ (n + 1)).boundary X))
        (hz : (p.1, (p.2 : EuclideanHalfSpace 1)) ∈ B z),
        ∃ hmem : inv z (p.1, (p.2 : EuclideanHalfSpace 1)) ∈ Ucol,
          fwd ⟨inv z (p.1, (p.2 : EuclideanHalfSpace 1)), hmem⟩ = p := by
    intro p z hz
    have hΦ := hright_AB z (p.1, (p.2 : EuclideanHalfSpace 1)) hz
    have hρ_eq :
        ρ (inv z (p.1, (p.2 : EuclideanHalfSpace 1))) = (p.2 : EuclideanHalfSpace 1).1 0 := by
      have := congrArg (fun q ↦ (q.2 : EuclideanHalfSpace 1).1 0) hΦ
      simpa [Φcol, ρHalf] using this
    have hmem : inv z (p.1, (p.2 : EuclideanHalfSpace 1)) ∈ Ucol := by
      change ρ _ < ε₀
      rw [hρ_eq]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2
    have hΦ1 := congrArg Prod.fst hΦ
    have hΦ2 := congrArg Prod.snd hΦ
    refine ⟨hmem, Prod.ext ?_ (Subtype.ext ?_)⟩
    · exact hΦ1
    · exact hΦ2
  let bwd :
      ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀ →
        Ucol := fun p ↦
    ⟨inv (hbwd_ex p).choose (p.1, (p.2 : EuclideanHalfSpace 1)),
      (hinv_indep p _ (hbwd_ex p).choose_spec).1⟩
  have hfwd_inj : Injective fwd := fun x₁ x₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p ↦ (p.2 : EuclideanHalfSpace 1)) h
    exact Subtype.ext (hΦ_inj x₁.1 x₂.1 (lt_of_lt_of_le x₁.2 hε₀_le₂)
      (lt_of_lt_of_le x₂.2 hε₀_le₂) (Prod.ext h1 h2))
  have hright_global : RightInverse bwd fwd := fun p ↦
    (hinv_indep p _ (hbwd_ex p).choose_spec).2
  have hleft_global : LeftInverse bwd fwd := fun x ↦
    hfwd_inj (hright_global (fwd x))
  have hfwd_cd : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ fwd := by
    have hincl : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
        (fun x : Ucol ↦ (⟨x.1, hUcol_sub_U₀ x.2⟩ : U₀)) :=
      (ContMDiff.subtypeVal_comp_iff U₀ _).mp contMDiff_subtype_val
    have hcomp := hΦcol_cd.comp hincl
    exact hcomp.fst.prodMk
      ((ContMDiff.subtypeVal_comp_iff (TauCeti.EuclideanHalfSpace.normalIioOpens ε₀) _).mp
        hcomp.snd)
  have hbwd_cd : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ bwd := by
    refine (ContMDiff.subtypeVal_comp_iff Ucol _).mp (fun p ↦ ?_)
    obtain ⟨z, hz⟩ := hbwd_ex p
    let incl :
        ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀ →
          ↥((𝓡∂ (n + 1)).boundary X) × EuclideanHalfSpace 1 :=
      fun q ↦ (q.1, (q.2 : EuclideanHalfSpace 1))
    have hincl_cd : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ incl :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    have hloc : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ (inv z ∘ incl) p :=
      ((hinv_cd z _ hz).contMDiffAt ((hB_open z).mem_nhds hz)).comp p (hincl_cd p)
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [hincl_cd.continuous.continuousAt.preimage_mem_nhds
      ((hB_open z).mem_nhds hz)] with q hq
    have h1 := hfwd_inj ((hinv_indep q z hq).2.trans (hright_global q).symm)
    exact (congrArg Subtype.val h1).symm
  let Φglobal : Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
      Ucol
      (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens ε₀) ∞ :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft_global
      right_inv := hright_global
      contMDiff_toFun := hfwd_cd
      contMDiff_invFun := hbwd_cd }
  refine ⟨⟨ε₀, hε₀_pos, Ucol, rfl, Φglobal, fun x ↦ ?_, fun y hy ↦ ?_⟩⟩
  · change ((fwd x).2 : EuclideanHalfSpace 1).1 0 = ρ x.1
    simp [fwd, Φcol, ρHalf]
  · change (fwd ⟨y.1, hy⟩).1 = y
    exact hr_bdry y (hUcol_sub_U₀ hy)

end Microlocal
