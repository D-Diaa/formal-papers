module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.ProperSpace
public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralLift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.Torus.ZLattice
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Toral and Euclidean Homological Orientations, Degree, and Local Index

This module constructs canonical homological orientations on `EuclideanTorus n` and
`EuclideanSpace ℝ (Fin n)` for `1 ≤ n`, establishes that the degree of `toralEndo M` equals
`M.det`, proves local-index lifting, composition, homotopy invariance, local-surjectivity
(open-ball covering from nonzero local index), and global surjectivity for bounded perturbations
of invertible linear maps.
-/

@[expose] public section

namespace Dynamics

open CategoryTheory Metric Module Set Topology TauCeti

/-! ### 1. Canonical homological orientations on Euclidean space and the torus -/

section Orientations

lemma finrank_euclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  finrank_euclideanSpace_fin

/-- Standard orientation of `EuclideanSpace ℝ (Fin (d + 1))` induced by the standard basis. -/
noncomputable def stdOrientation (d : ℕ) :
    Orientation ℝ (EuclideanSpace ℝ (Fin (d + 1))) (Fin (d + 1)) :=
  (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation

/-- Canonical homological orientation of `EuclideanSpace ℝ (Fin (d + 1))` selected by the
standard orientation in the identity chart. -/
noncomputable def euclideanOrientationSucc (d : ℕ) :
    HomologicalOrientation (EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1))) (d + 1) where
  toFun x :=
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1)))).localOrientationOfOrientedChart
      (by simp) (stdOrientation d) (finrank_euclidean (d + 1))
  localOrientationTransport_toFun' {x y} f := by
    induction f using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have hK_cpt : IsCompact (Set.range γ) := isCompact_range γ.continuous
      obtain ⟨R, hR⟩ :=
        hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
      have hγ : ∀ t, γ t ∈
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1)))).symm ''
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R := fun t ↦
        ⟨γ t, hR (Set.mem_range_self t), rfl⟩
      exact (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1))))
        |>.localOrientationTransport_localOrientationOfOrientedChart (stdOrientation d)
        (finrank_euclidean (d + 1)) (convex_closedBall _ _) (isCompact_closedBall _ _)
        (by simp) γ hγ (by simp) (by simp)

/-- Canonical homological orientation of `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
noncomputable def euclideanOrientation : (n : ℕ) → 1 ≤ n →
    HomologicalOrientation (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) n
  | 0, hn => absurd hn (by decide)
  | d + 1, _ => euclideanOrientationSucc d

@[simp]
lemma euclideanOrientation_succ (d : ℕ) (h : 1 ≤ d + 1) :
    euclideanOrientation (d + 1) h = euclideanOrientationSucc d := rfl

private lemma quarterBall_symm_apply_mk {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball x (1 / 4)) :
    (quarterBallOpenPartialHomeomorph n x).symm (euclideanTorusMk n y) = y := by
  have h1 : (quarterBallOpenPartialHomeomorph n x) y = euclideanTorusMk n y := rfl
  have h2 : y ∈ (quarterBallOpenPartialHomeomorph n x).source := hy
  rw [← h1]
  exact (quarterBallOpenPartialHomeomorph n x).left_inv h2

private lemma quarterBall_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    quarterBallOpenPartialHomeomorph n x y = euclideanTorusMk n y := rfl

private lemma quarterBall_source {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (quarterBallOpenPartialHomeomorph n x).source = Metric.ball x (1 / 4) := rfl

private lemma quarterBall_target {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (quarterBallOpenPartialHomeomorph n x).target =
      Metric.ball (euclideanTorusMk n x) (1 / 4) := rfl

/-- On overlaps of two quarter-ball charts on `EuclideanTorus n`, the transition map is locally
a translation by a lattice vector, hence has derivative `id`. -/
private lemma hasFDerivAt_quarterBall_transition {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    {q : EuclideanTorus n}
    (hqx : q ∈ (quarterBallOpenPartialHomeomorph n x).symm.source)
    (hqy : q ∈ (quarterBallOpenPartialHomeomorph n y).symm.source) :
    HasFDerivAt
      ((quarterBallOpenPartialHomeomorph n y).symm ∘ (quarterBallOpenPartialHomeomorph n x))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ((quarterBallOpenPartialHomeomorph n x).symm q) := by
  set u := (quarterBallOpenPartialHomeomorph n x).symm q
  set v := (quarterBallOpenPartialHomeomorph n y).symm q
  have hu : u ∈ Metric.ball x (1 / 4) :=
    (quarterBallOpenPartialHomeomorph n x).symm.map_source hqx
  have hv : v ∈ Metric.ball y (1 / 4) :=
    (quarterBallOpenPartialHomeomorph n y).symm.map_source hqy
  have hπu : euclideanTorusMk n u = q :=
    (quarterBallOpenPartialHomeomorph n x).symm.left_inv hqx
  have hπv : euclideanTorusMk n v = q :=
    (quarterBallOpenPartialHomeomorph n y).symm.left_inv hqy
  have hvu : v - u ∈ euclideanIntLattice n := euclideanTorusMk_eq_iff.mp (hπv.trans hπu.symm)
  have hopen : IsOpen (Metric.ball x (1 / 4) ∩
      (fun z ↦ z + (v - u)) ⁻¹' Metric.ball y (1 / 4)) :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_id.add continuous_const))
  have hu_mem : u ∈ Metric.ball x (1 / 4) ∩
      (fun z ↦ z + (v - u)) ⁻¹' Metric.ball y (1 / 4) := by
    refine ⟨hu, ?_⟩
    simpa [add_sub_cancel] using hv
  have hev : ((quarterBallOpenPartialHomeomorph n y).symm ∘
      (quarterBallOpenPartialHomeomorph n x)) =ᶠ[𝓝 u] fun z ↦ z + (v - u) := by
    filter_upwards [hopen.mem_nhds hu_mem] with z hz
    simp only [Function.comp_apply, quarterBall_apply]
    have hπeq : euclideanTorusMk n z = euclideanTorusMk n (z + (v - u)) := by
      refine euclideanTorusMk_eq_iff.mpr ?_
      simpa using (euclideanIntLattice n).neg_mem hvu
    rw [hπeq]
    exact quarterBall_symm_apply_mk hz.2
  have hderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z + (v - u))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u :=
    (hasFDerivAt_id u).add_const (v - u)
  exact hderiv.congr_of_eventuallyEq hev

/-- Any two quarter-ball charts on `EuclideanTorus (d + 1)` select the same local orientation
at every point of their overlap. -/
private lemma quarterBall_localOrientationOfOrientedChart_eq {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin (d + 1))) {q : EuclideanTorus (d + 1)}
    (hqx : q ∈ (quarterBallOpenPartialHomeomorph (d + 1) x).symm.source)
    (hqy : q ∈ (quarterBallOpenPartialHomeomorph (d + 1) y).symm.source) :
    (quarterBallOpenPartialHomeomorph (d + 1) y).symm.localOrientationOfOrientedChart hqy
        (stdOrientation d) (finrank_euclidean (d + 1)) =
      (quarterBallOpenPartialHomeomorph (d + 1) x).symm.localOrientationOfOrientedChart hqx
        (stdOrientation d) (finrank_euclidean (d + 1)) := by
  have hderiv := hasFDerivAt_quarterBall_transition x y hqx hqy
  have hdet : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))).det = 1 := by
    simp [ContinuousLinearMap.det]
  have hdet_ne : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))).det ≠ 0 := by
    rw [hdet]; exact one_ne_zero
  apply Subtype.ext
  have h := (quarterBallOpenPartialHomeomorph (d + 1) x).symm
    |>.coe_localOrientationOfOrientedChart_eq_sign_det_smul (stdOrientation d)
    (finrank_euclidean (d + 1)) (quarterBallOpenPartialHomeomorph (d + 1) y).symm hqx hqy
    hderiv hdet_ne
  rw [hdet, sign_one, SignType.coe_one, one_zsmul] at h
  exact h

/-- Canonical homological orientation of `EuclideanTorus (d + 1)`. -/
noncomputable def torusOrientationSucc (d : ℕ) :
    HomologicalOrientation (EuclideanTorus (d + 1))
      (EuclideanSpace ℝ (Fin (d + 1))) (d + 1) where
  toFun q :=
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) q).localOrientationOfOrientedChart
      (mem_chart_source _ q) (stdOrientation d) (finrank_euclidean (d + 1))
  localOrientationTransport_toFun' {x y} f := by
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let z : ∀ q : EuclideanTorus (d + 1), LocalOrientation (EuclideanTorus (d + 1)) q (d + 1) :=
      fun q ↦ (chartAt E q).localOrientationOfOrientedChart
        (mem_chart_source E q) (stdOrientation d) (finrank_euclidean (d + 1))
    let U (b : EuclideanTorus (d + 1)) : Set (EuclideanTorus (d + 1)) :=
      (chartAt E b).symm '' Metric.ball (chartAt E b b) (1 / 8)
    have hball_sub (b : EuclideanTorus (d + 1)) :
        Metric.closedBall (chartAt E b b) (1 / 8) ⊆ (chartAt E b).target := by
      have hcenter : chartAt E b b = Quotient.out b := by
        change (quarterBallOpenPartialHomeomorph (d + 1) (Quotient.out b)).symm b = Quotient.out b
        have hq := (quarterBallOpenPartialHomeomorph (d + 1) (Quotient.out b)).left_inv
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
        have hb : euclideanTorusMk (d + 1) (Quotient.out b) = b := Quotient.out_eq b
        rw [quarterBall_apply, hb] at hq
        exact hq
      rw [hcenter]
      change Metric.closedBall (Quotient.out b) (1 / 8) ⊆ Metric.ball (Quotient.out b) (1 / 4)
      exact Metric.closedBall_subset_ball (by norm_num)
    have hU (b : EuclideanTorus (d + 1)) : U b ∈ 𝓝 b := by
      have h := (chartAt E b).symm.image_mem_nhds (mem_chart_target E b)
        (Metric.ball_mem_nhds (chartAt E b b) (by norm_num : (0 : ℝ) < 1 / 8))
      rwa [(chartAt E b).left_inv (mem_chart_source E b)] at h
    have hpath (b : EuclideanTorus (d + 1)) {c c' : EuclideanTorus (d + 1)} (γ : Path c c')
        (hγ : ∀ t, γ t ∈ U b) :
        localOrientationTransport (EuclideanTorus (d + 1)) E (d + 1)
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk c ⟶ FundamentalGroupoid.mk c')
          (z c) = z c' := by
      set φ := chartAt E b
      have hγK (t) : γ t ∈ φ.symm '' Metric.closedBall (φ b) (1 / 8) :=
        Set.image_mono Metric.ball_subset_closedBall (hγ t)
      have hmem {e : EuclideanTorus (d + 1)}
          (he : e ∈ φ.symm '' Metric.closedBall (φ b) (1 / 8)) :
          ∃ h : e ∈ φ.source,
            z e = φ.localOrientationOfOrientedChart h (stdOrientation d)
              (finrank_euclidean (d + 1)) := by
        obtain ⟨q, hq, rfl⟩ := he
        have hq' : φ.symm q ∈ φ.source := φ.map_target (hball_sub b hq)
        refine ⟨hq', ?_⟩
        exact quarterBall_localOrientationOfOrientedChart_eq
          (Quotient.out b) (Quotient.out (φ.symm q)) hq' (mem_chart_source E (φ.symm q))
      obtain ⟨hc, hzc⟩ := hmem (γ.source ▸ hγK 0)
      obtain ⟨hc', hzc'⟩ := hmem (γ.target ▸ hγK 1)
      rw [hzc, hzc']
      exact φ.localOrientationTransport_localOrientationOfOrientedChart (stdOrientation d)
        (finrank_euclidean (d + 1)) (convex_closedBall _ _) (isCompact_closedBall _ _)
        (hball_sub b) γ hγK hc hc'
    let S : Subgroupoid (FundamentalGroupoid (EuclideanTorus (d + 1))) :=
      { arrows c c' :=
          {g | localOrientationTransport (EuclideanTorus (d + 1)) E (d + 1) g (z c.as) = z c'.as}
        inv {c c' g} hg := by
          rw [Set.mem_ofPred_eq, ← hg, ← Equiv.trans_apply, ← localOrientationTransport_comp]
          simp
        mul {c c' e g} hg {g'} hg' := by
          rw [Set.mem_ofPred_eq, localOrientationTransport_comp, Equiv.trans_apply, hg, hg'] }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (U := U)
        fun b ↦ ⟨b, hU b⟩]
      refine iSup_le fun b ↦ ?_
      rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
      rintro ⟨⟨c⟩, ⟨c'⟩, g⟩ -
      induction g using Path.Homotopic.Quotient.ind with
      | mk γ => exact hpath b (γ.map continuous_subtype_val) fun t ↦ (γ t).2
    exact (hS ▸ trivial : f ∈ S.arrows x y)

/-- Canonical homological orientation of `EuclideanTorus n` for `1 ≤ n`. -/
noncomputable def torusOrientation : (n : ℕ) → 1 ≤ n →
    HomologicalOrientation (EuclideanTorus n) (EuclideanSpace ℝ (Fin n)) n
  | 0, hn => absurd hn (by decide)
  | d + 1, _ => torusOrientationSucc d

@[simp]
lemma torusOrientation_succ (d : ℕ) (h : 1 ≤ d + 1) :
    torusOrientation (d + 1) h = torusOrientationSucc d := rfl

/-- The torus orientation at `q` agrees with the local orientation selected by any quarter-ball
chart whose source contains `q`. -/
lemma torusOrientationSucc_eq_quarterBall (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1)))
    {q : EuclideanTorus (d + 1)}
    (hq : q ∈ (quarterBallOpenPartialHomeomorph (d + 1) x).symm.source) :
    torusOrientationSucc d q =
      (quarterBallOpenPartialHomeomorph (d + 1) x).symm.localOrientationOfOrientedChart hq
        (stdOrientation d) (finrank_euclidean (d + 1)) :=
  quarterBall_localOrientationOfOrientedChart_eq x (Quotient.out q) hq (mem_chart_source _ q)

/-- The quotient map `ℝ^n → 𝕋^n` restricts to an open embedding on any open ball of radius
`≤ 1 / 4`. -/
theorem isOpenEmbedding_euclideanTorusMk_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : τ ≤ 1 / 4) :
    IsOpenEmbedding (fun z : (⟨Metric.ball x τ, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ↦ euclideanTorusMk n z.1) :=
  isOpenEmbedding_euclideanTorusMk_domRestrict_ball x hτ

/-- Pulling back `torusOrientation` along the restriction of `euclideanTorusMk` to a ball of
radius `τ ≤ 1 / 4` coincides with restricting `euclideanOrientation` to that ball. -/
theorem torusOrientation_comap_ball {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : τ ≤ 1 / 4) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball x τ, Metric.isOpen_ball⟩
    let hπU : IsOpenEmbedding (fun z : U ↦ euclideanTorusMk n z.1) :=
      isOpenEmbedding_euclideanTorusMk_ball x hτ
    let hjU : IsOpenEmbedding (fun z : U ↦ z.1) :=
      U.isOpen.isOpenEmbedding_subtypeVal
    (torusOrientation n hn).comap hπU = (euclideanOrientation n hn).comap hjU := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ d =>
    intro U hπU hjU
    ext ⟨y, hy⟩ : 1
    apply (hπU.localOrientationEquiv ⟨y, hy⟩ (d + 1)).injective
    rw [HomologicalOrientation.localOrientationEquiv_comap_apply,
      HomologicalOrientation.comap_apply]
    apply Subtype.ext
    rw [IsOpenEmbedding.coe_localOrientationEquiv]
    symm
    rw [localHomologyIsoOfIsOpenEmbedding_hom]
    have hy_q : y ∈ Metric.ball x (1 / 4) := Metric.ball_subset_ball hτ hy
    have hπy_src : euclideanTorusMk (d + 1) y ∈
        (quarterBallOpenPartialHomeomorph (d + 1) x).symm.source :=
      (bijOn_euclideanTorusMk_ball x (τ := 1 / 4) le_rfl).mapsTo hy_q
    change localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((⟨euclideanTorusMk (d + 1), continuous_euclideanTorusMk (d + 1)⟩ :
          C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanTorus (d + 1))).restrict U.1)
        (S := {⟨y, hy⟩}) (T := {euclideanTorusMk (d + 1) y}) _ (d + 1)
        ((hjU.localOrientationEquiv ⟨y, hy⟩ (d + 1)).symm
          (euclideanOrientationSucc d y)).val =
      (torusOrientationSucc d (euclideanTorusMk (d + 1) y)).val
    rw [torusOrientationSucc_eq_quarterBall d x hπy_src]
    have hderiv : HasFDerivAt
        ((quarterBallOpenPartialHomeomorph (d + 1) x).symm ∘ (euclideanTorusMk (d + 1)) ∘
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1)))).symm)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))) y := by
      let rflCh := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1)))
      have hev :
          ((quarterBallOpenPartialHomeomorph (d + 1) x).symm ∘
            (euclideanTorusMk (d + 1)) ∘ rflCh.symm) =ᶠ[𝓝 y] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_q] with z hz
        simp only [Function.comp_apply, rflCh, OpenPartialHomeomorph.refl_symm,
          OpenPartialHomeomorph.refl_apply, id_eq]
        exact quarterBall_symm_apply_mk hz
      exact (hasFDerivAt_id y).congr_of_eventuallyEq hev
    have hdet : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))).det = 1 := by
      simp [ContinuousLinearMap.det]
    have hdet_ne : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))).det ≠ 0 := by
      rw [hdet]; exact one_ne_zero
    have hUinj : ∀ z ∈ U.1, euclideanTorusMk (d + 1) z = euclideanTorusMk (d + 1) y → z = y :=
      fun z hz hzy ↦ (bijOn_euclideanTorusMk_ball x hτ).injOn hz hy hzy
    have hres := (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1))))
      |>.localHomologyMap_restrict_localOrientationOfOrientedChart (stdOrientation d)
      (finrank_euclidean (d + 1)) (quarterBallOpenPartialHomeomorph (d + 1) x).symm
      ⟨euclideanTorusMk (d + 1), continuous_euclideanTorusMk (d + 1)⟩ (by simp) hπy_src
      U.isOpen hy hUinj hderiv hdet_ne
    rw [hdet, sign_one, SignType.coe_one, one_zsmul] at hres
    exact hres

end Orientations

/-! ### 2. Degree of linear toral endomorphisms -/

section DegreeToralEndo

private noncomputable abbrev stdIntSubmodule (n : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

private lemma mem_stdIntSubmodule_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ stdIntSubmodule n ↔ v ∈ euclideanIntLattice n := by
  rw [stdIntSubmodule, mem_euclideanIntLattice_iff]
  constructor
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    refine ⟨c, ?_⟩
    rw [← hc]
    ext i
    simp [euclideanIntCastHom_apply, Finset.sum_apply, EuclideanSpace.basisFun_apply,
      Pi.single_apply]
  · rintro ⟨k, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨k, ?_⟩
    ext i
    simp [euclideanIntCastHom_apply, Finset.sum_apply, EuclideanSpace.basisFun_apply,
      Pi.single_apply]

private noncomputable def stdIntSubmoduleBasis (n : ℕ) :
    Module.Basis (Fin n) ℤ (stdIntSubmodule n) :=
  let e : (Fin n → ℤ) ≃ₗ[ℤ] stdIntSubmodule n :=
    LinearEquiv.ofBijective
      { toFun := fun k ↦ ⟨euclideanIntCastHom n k,
          mem_stdIntSubmodule_iff.mpr ⟨k, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (euclideanIntCastHom n) a b)
        map_smul' := fun r a ↦ Subtype.ext (map_zsmul (euclideanIntCastHom n) r a) }
      ⟨fun a b hab ↦ injective_euclideanIntCastHom n (congrArg Subtype.val hab),
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨k, rfl⟩ := mem_stdIntSubmodule_iff.mp hv
          exact ⟨k, rfl⟩⟩
  (Pi.basisFun ℤ (Fin n)).map e

private lemma stdIntSubmoduleBasis_apply {n : ℕ} (j : Fin n) :
    (stdIntSubmoduleBasis n j : EuclideanSpace ℝ (Fin n)) =
      euclideanIntCastHom n (Pi.single j 1) := by
  simp only [stdIntSubmoduleBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

private lemma stdIntSubmoduleBasis_repr_apply {n : ℕ} (k : Fin n → ℤ)
    (hk : euclideanIntCastHom n k ∈ stdIntSubmodule n) (i : Fin n) :
    (stdIntSubmoduleBasis n).repr ⟨euclideanIntCastHom n k, hk⟩ i = k i := by
  have hmk : (⟨euclideanIntCastHom n k, hk⟩ : stdIntSubmodule n) =
      ∑ j : Fin n, k j • stdIntSubmoduleBasis n j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, stdIntSubmoduleBasis_apply, ← map_zsmul, ← map_sum]
    congr 1
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hmk, map_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Homeomorphism between `EuclideanTorus n` and the orbit quotient by `stdIntSubmodule n`. -/
private noncomputable def torusHomeomorphOrbitQuotient (n : ℕ) :
    EuclideanTorus n ≃ₜ
      AddAction.orbitRel.Quotient (stdIntSubmodule n) (EuclideanSpace ℝ (Fin n)) := by
  let L := stdIntSubmodule n
  have hrel : ∀ x y : EuclideanSpace ℝ (Fin n),
      (QuotientAddGroup.leftRel (euclideanIntLattice n)) x y ↔
        (AddAction.orbitRel L (EuclideanSpace ℝ (Fin n))) x y := fun x y ↦ by
    rw [QuotientAddGroup.leftRel_apply, AddAction.orbitRel_apply]
    constructor
    · intro h
      refine ⟨⟨x - y, mem_stdIntSubmodule_iff.mpr ?_⟩, ?_⟩
      · have hneg : -(-x + y) = x - y := by abel
        rw [← hneg]
        exact (euclideanIntLattice n).neg_mem h
      · change (x - y) + y = x; abel
    · rintro ⟨⟨w, hw⟩, hwy⟩
      have hwx : w = x - y := eq_sub_of_add_eq hwy
      have hmem : x - y ∈ euclideanIntLattice n := hwx ▸ mem_stdIntSubmodule_iff.mp hw
      have hneg : -(x - y) = -x + y := by abel
      rw [← hneg]
      exact (euclideanIntLattice n).neg_mem hmem
  let e : EuclideanTorus n ≃
      AddAction.orbitRel.Quotient L (EuclideanSpace ℝ (Fin n)) :=
    Quotient.congrRight hrel
  have hcont_to : Continuous e :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
      continuous_quot_mk
  have hcont_inv : Continuous e.symm :=
    (isQuotientMap_quotient_mk').continuous_iff.mpr (continuous_euclideanTorusMk n)
  exact ⟨e, hcont_to, hcont_inv⟩

private lemma torusHomeomorphOrbitQuotient_mk (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    torusHomeomorphOrbitQuotient n (euclideanTorusMk n v) =
      Quotient.mk'' v := rfl

/-- **Degree of a linear toral endomorphism equals its matrix determinant.** -/
theorem degree_toralEndo_eq_det {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) :
    (torusOrientation n hn).degree (torusOrientation n hn) (finrank_euclidean n)
      ⟨toralEndo M, continuous_toralEndo M⟩ = M.det := by
  let E := EuclideanSpace ℝ (Fin n)
  let L := stdIntSubmodule n
  let f : E →ₗ[ℤ] E := (euclideanMatrixCLM M).toLinearMap.restrictScalars ℤ
  have hf_cont : Continuous f := (euclideanMatrixCLM M).continuous
  have hfL : L ≤ L.comap f := by
    intro v hv
    rw [Submodule.mem_comap, mem_stdIntSubmodule_iff]
    exact euclideanMatrixCLM_mem_euclideanIntLattice M (mem_stdIntSubmodule_iff.mp hv)
  have hfL' : ∀ v ∈ L, f v ∈ L := fun v hv ↦ hfL hv
  let gT : C(EuclideanTorus n, EuclideanTorus n) := ⟨toralEndo M, continuous_toralEndo M⟩
  let gQ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L E) :=
    ⟨L.orbitRelQuotientMap L f hfL, L.continuous_orbitRelQuotientMap L hfL hf_cont⟩
  let eT := torusHomeomorphOrbitQuotient n
  let eTMap : C(EuclideanTorus n, AddAction.orbitRel.Quotient L E) := ⟨eT, eT.continuous⟩
  let eTInv : C(AddAction.orbitRel.Quotient L E, EuclideanTorus n) :=
    ⟨eT.symm, eT.symm.continuous⟩
  have hconj : gQ.comp eTMap = eTMap.comp gT := by
    ext q
    obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk n q
    change L.orbitRelQuotientMap L f hfL (Quotient.mk'' v) =
      torusHomeomorphOrbitQuotient n (toralEndo M (euclideanTorusMk n v))
    rw [toralEndo_mk, torusHomeomorphOrbitQuotient_mk]
    exact L.orbitRelQuotientMap_mk L f hfL v
  -- The action of `gT` on `H_n(T^n; ℤ)` via `torusOrientation` is multiplication by `deg gT`.
  have hdeg_act : ∀ c : ((singularChains ℤ).obj (TopCat.of (EuclideanTorus n))).homology n,
      ContinuousMap.singularHomologyMap ℤ n gT c =
        ((torusOrientation n hn).degree (torusOrientation n hn) (finrank_euclidean n) gT) •
          c := by
    intro c
    let α := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
    let eα := α.app (TopCat.of (EuclideanTorus n))
    obtain ⟨γ, rfl⟩ := (ConcreteCategory.bijective_of_isIso eα.hom).2 c
    have hnat : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom gT) ≫ eα.hom =
        eα.hom ≫ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom gT) :=
      α.hom.naturality (TopCat.ofHom gT)
    have hnat_γ := congrArg (fun φ ↦ φ.hom γ) hnat
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_γ
    change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom gT)).hom (eα.hom.hom γ) = _
    rw [← hnat_γ, (torusOrientation n hn).singularHomologyMap_eq_degree_smul
      (finrank_euclidean n) gT γ, map_zsmul]
    rfl
  -- On the other hand, under `eT` and `orbitRelQuotientHomologyEquiv`, `gT` acts as `M.det`.
  let bL := stdIntSubmoduleBasis n
  have hmat : LinearMap.toMatrix bL bL (f.restrict hfL') = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hval : (f.restrict hfL' (bL j) : E) =
        euclideanIntCastHom n (Matrix.mulVec M (Pi.single j 1)) := by
      change euclideanMatrixCLM M (bL j : E) = _
      rw [stdIntSubmoduleBasis_apply]
      exact euclideanMatrixCLM_euclideanIntCastHom M (Pi.single j 1)
    have hrepr : bL.repr (f.restrict hfL' (bL j)) i = Matrix.mulVec M (Pi.single j 1) i := by
      have h1 : f.restrict hfL' (bL j) =
          ⟨euclideanIntCastHom n (Matrix.mulVec M (Pi.single j 1)),
            mem_stdIntSubmodule_iff.mpr ⟨Matrix.mulVec M (Pi.single j 1), rfl⟩⟩ :=
        Subtype.ext hval
      rw [h1]
      exact stdIntSubmoduleBasis_repr_apply _ _ i
    rw [hrepr]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdet_eq : LinearMap.det (f.restrict hfL') = M.det := by
    rw [← LinearMap.det_toMatrix bL, hmat]
  -- Evaluate both actions on a generator `c₀`.
  let cQ := (L.orbitRelQuotientHomologyEquiv n).symm (bL.exteriorPowerTopEquiv.symm 1)
  let c₀ := ContinuousMap.singularHomologyMap ℤ n eTInv cQ
  have heTc₀ : ContinuousMap.singularHomologyMap ℤ n eTMap c₀ = cQ := by
    rw [← ContinuousMap.singularHomologyMap_comp]
    have hcomp : eTMap.comp eTInv = ContinuousMap.id _ := by
      ext x; exact eT.apply_symm_apply x
    rw [hcomp, ContinuousMap.singularHomologyMap_id]
  have h1 : L.orbitRelQuotientHomologyEquiv n
      (ContinuousMap.singularHomologyMap ℤ n (eTMap.comp gT) c₀) =
      ((torusOrientation n hn).degree (torusOrientation n hn) (finrank_euclidean n) gT) •
        bL.exteriorPowerTopEquiv.symm 1 := by
    rw [ContinuousMap.singularHomologyMap_comp, hdeg_act c₀, map_zsmul, map_zsmul, heTc₀,
      LinearEquiv.apply_symm_apply]
  have h2 : L.orbitRelQuotientHomologyEquiv n
      (ContinuousMap.singularHomologyMap ℤ n (gQ.comp eTMap) c₀) =
      M.det • bL.exteriorPowerTopEquiv.symm 1 := by
    rw [ContinuousMap.singularHomologyMap_comp, heTc₀,
      L.orbitRelQuotientHomologyEquiv_singularHomologyMap L hf_cont hfL n cQ,
      LinearEquiv.apply_symm_apply, bL.map_exteriorPower_top_eq_det_smul (f.restrict hfL'),
      hdet_eq, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hconj] at h2
  have heq := congrArg bL.exteriorPowerTopEquiv (h1.symm.trans h2)
  rw [map_zsmul, map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, zsmul_eq_mul,
    mul_one, mul_one] at heq
  exact heq

end DegreeToralEndo

/-! ### 3. Local index functoriality, lifting, and fixed-point index sum -/

section LocalIndexTools

/-- **Multiplicativity of the local index under composition** at isolated fibre points. -/
theorem localIndex_comp_of_isolated {M N P E F G : Type}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
    {n : ℕ}
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (oP : HomologicalOrientation P G n) (hG : Module.finrank ℝ G = n)
    {f : C(M, N)} {g : C(N, P)} {x : M}
    (hf : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x)
    (hg : ∀ᶠ y in 𝓝[≠] (f x), g y ≠ g (f x)) :
    oM.localIndex oP (g.comp f) x = oM.localIndex oN f x * oN.localIndex oP g (f x) := by
  obtain ⟨U₀, hU₀_iso, hU₀_open, hxU₀⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  obtain ⟨V, hV_iso, hV_open, hfxV⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hg)
  have hU₀ : ∀ z ∈ U₀, f z = f x → z = x := fun z hz hfz ↦
    by_contra fun hne ↦ hU₀_iso z hz hne hfz
  have hV : ∀ y ∈ V, g y = g (f x) → y = f x := fun y hy hgy ↦
    by_contra fun hne ↦ hV_iso y hy hne hgy
  set U : Set M := U₀ ∩ f ⁻¹' V
  have hUo : IsOpen U := hU₀_open.inter (hV_open.preimage f.continuous)
  have hxU : x ∈ U := ⟨hxU₀, hfxV⟩
  have hgfU : ∀ z ∈ U, (g.comp f) z = g (f x) → z = x := fun z hz hgfz ↦
    hU₀ z hz.1 (hV (f z) hz.2 hgfz)
  rw [oM.localIndex_eq_iff oP hG (g.comp f) rfl hUo hxU hgfU]
  let fUV : C(U, V) :=
    ⟨fun z ↦ ⟨f z.1, z.2.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let gV : C(V, P) := g.restrict V
  have hfac : (g.comp f).restrict U = gV.comp fUV := rfl
  have hfUV_pre : fUV ⁻¹' {⟨f x, hfxV⟩} ⊆ {⟨x, hxU⟩} := fun z hz ↦
    Subtype.ext (hU₀ z.1 z.2.1 (congrArg Subtype.val hz))
  have hgV_pre : gV ⁻¹' {g (f x)} ⊆ {⟨f x, hfxV⟩} := fun y hy ↦
    Subtype.ext (hV y.1 y.2 hy)
  have hfUV_act :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) fUV hfUV_pre n
        ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU⟩ n).symm (oM x)).val =
      oM.localIndex oN f x •
        ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨f x, hfxV⟩ n).symm
          (oN (f x))).val := by
    apply (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
      (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      hV_open.isOpenEmbedding_subtypeVal ⟨f x, hfxV⟩ n).hom).1
    rw [localHomologyIsoOfIsOpenEmbedding_hom, map_zsmul,
      hV_open.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm,
      ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    exact oM.localHomologyMap_restrict_localOrientationEquiv_symm oN f rfl hUo hxU
      (fun z hz ↦ hU₀ z hz.1)
  have hcomp := ConcreteCategory.congr_hom
    (localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) fUV gV hfUV_pre hgV_pre n)
    ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU⟩ n).symm (oM x)).val
  simp only [ConcreteCategory.comp_apply] at hcomp
  have hgfU_pre : (ContinuousMap.restrict U (g.comp f)) ⁻¹' {g (f x)} ⊆ {⟨x, hxU⟩} :=
    fun z hz ↦ Subtype.ext (hgfU z.1 z.2 hz)
  have hcongr := ConcreteCategory.congr_hom
    (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfac hgfU_pre n)
    ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU⟩ n).symm (oM x)).val
  exact hcongr.trans <| hcomp.symm.trans <| by
    rw [hfUV_act, map_zsmul,
      oN.localHomologyMap_restrict_localOrientationEquiv_symm oP g rfl hV_open hfxV hV, smul_smul]
    rfl

/-- Composition with a homeomorphism on the left multiplies the local index unconditionally. -/
theorem localIndex_comp_homeomorph_left {M N P E F G : Type}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
    {n : ℕ}
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (oP : HomologicalOrientation P G n) (hG : Module.finrank ℝ G = n)
    (e : N ≃ₜ P) (f : C(M, N)) (x : M) :
    oM.localIndex oP ((e : C(N, P)).comp f) x =
      oM.localIndex oN f x * oN.localIndex oP (e : C(N, P)) (f x) := by
  have he_iso : ∀ᶠ y in 𝓝[≠] (f x), e y ≠ e (f x) :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ hy h ↦ hy (e.injective h))
  by_cases hf : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x
  · exact localIndex_comp_of_isolated oM oN oP hG hf he_iso
  · have hf_freq : ∃ᶠ z in 𝓝[≠] x, f z = f x := by simpa using Filter.not_eventually.mp hf
    have hef_freq : ∃ᶠ z in 𝓝[≠] x, ((e : C(N, P)).comp f) z = ((e : C(N, P)).comp f) x :=
      hf_freq.mono fun z hz ↦ congrArg e hz
    rw [oM.localIndex_of_frequently_eq oP _ hef_freq,
      oM.localIndex_of_frequently_eq oN f hf_freq, zero_mul]

/-- Composition with a homeomorphism on the right multiplies the local index unconditionally. -/
theorem localIndex_comp_homeomorph_right {M N P E F G : Type}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
    {n : ℕ}
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (oP : HomologicalOrientation P G n) (hG : Module.finrank ℝ G = n)
    (g : C(N, P)) (e : M ≃ₜ N) (x : M) :
    oM.localIndex oP (g.comp (e : C(M, N))) x =
      oM.localIndex oN (e : C(M, N)) x * oN.localIndex oP g (e x) := by
  have he_iso : ∀ᶠ z in 𝓝[≠] x, e z ≠ e x :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ hz h ↦ hz (e.injective h))
  by_cases hg : ∀ᶠ y in 𝓝[≠] (e x), g y ≠ g (e x)
  · exact localIndex_comp_of_isolated oM oN oP hG he_iso hg
  · have hg_freq : ∃ᶠ y in 𝓝[≠] (e x), g y = g (e x) := by
      simpa using Filter.not_eventually.mp hg
    have hge_freq :
        ∃ᶠ z in 𝓝[≠] x, (g.comp (e : C(M, N))) z = (g.comp (e : C(M, N))) x := by
      rw [Filter.frequently_iff]
      intro U hU
      have hU' : e '' (U ∩ {x}ᶜ) ∈ 𝓝[≠] (e x) := by
        rw [nhdsWithin]
        have hmem : U ∈ 𝓝[≠] x := hU
        rw [mem_nhdsWithin] at hmem
        obtain ⟨W, hWo, hxW, hWU⟩ := hmem
        refine mem_nhdsWithin.mpr ⟨e '' W, e.isOpenMap W hWo, ⟨x, hxW, rfl⟩, ?_⟩
        rintro _ ⟨⟨z, hzW, rfl⟩, hne⟩
        have hzx : z ≠ x := fun h ↦ hne (congrArg e h)
        exact ⟨z, ⟨hWU ⟨hzW, hzx⟩, hzx⟩, rfl⟩
      obtain ⟨y, ⟨z, ⟨hzU, hzx⟩, rfl⟩, hgz⟩ := Filter.frequently_iff.mp hg_freq hU'
      exact ⟨z, hzU, hgz⟩
    rw [oM.localIndex_of_frequently_eq oP _ hge_freq,
      oN.localIndex_of_frequently_eq oP g hg_freq, mul_zero]

/-- Post-composing a Euclidean map with a translation preserves its local index. -/
theorem localIndex_addRight_comp {n : ℕ} (hn : 1 ≤ n)
    (f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) :
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn)
      ((ContinuousMap.addRight v).comp f) x =
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f x := by
  have h := localIndex_comp_homeomorph_left (euclideanOrientation n hn)
    (euclideanOrientation n hn) (euclideanOrientation n hn) (finrank_euclidean n)
    (Homeomorph.addRight v) f x
  have heq : (Homeomorph.addRight v : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) =
      ContinuousMap.addRight v := rfl
  rw [heq, HomologicalOrientation.localIndex_addRight (euclideanOrientation n hn)
    (finrank_euclidean n) v (f x), mul_one] at h
  exact h

/-- Pre-composing a Euclidean map with a translation shifts the basepoint of the local index. -/
theorem localIndex_comp_addRight {n : ℕ} (hn : 1 ≤ n)
    (f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) :
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn)
      (f.comp (ContinuousMap.addRight v)) x =
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f (x + v) := by
  have h := localIndex_comp_homeomorph_right (euclideanOrientation n hn)
    (euclideanOrientation n hn) (euclideanOrientation n hn) (finrank_euclidean n)
    f (Homeomorph.addRight v) x
  have heq : (Homeomorph.addRight v : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) =
      ContinuousMap.addRight v := rfl
  rw [heq, HomologicalOrientation.localIndex_addRight (euclideanOrientation n hn)
    (finrank_euclidean n) v x, one_mul] at h
  exact h

/-- Local index of a map on `EuclideanTorus n` equals the local index of any continuous lift
on `EuclideanSpace ℝ (Fin n)`. -/
theorem localIndex_toral_eq_lift {n : ℕ} (hn : 1 ≤ n)
    (g : C(EuclideanTorus n, EuclideanTorus n))
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hlift : ∀ y, euclideanTorusMk n (gLift y) = g (euclideanTorusMk n y))
    (x : EuclideanSpace ℝ (Fin n)) :
    (torusOrientation n hn).localIndex (torusOrientation n hn) g (euclideanTorusMk n x) =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) gLift x := by
  -- Choose `r ∈ (0, 1/4]` so that `gLift '' ball x r ⊆ ball (gLift x) (1/4)`.
  have hcont : ContinuousAt gLift x := gLift.continuous.continuousAt
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num)
  let r : ℝ := min (1 / 4) r₀
  have hr_pos : 0 < r := lt_min (by norm_num) hr₀_pos
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball x r, Metric.isOpen_ball⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (gLift x) (1 / 4), Metric.isOpen_ball⟩
  have hxU : x ∈ U.1 := Metric.mem_ball_self hr_pos
  have hgxV : gLift x ∈ V.1 := Metric.mem_ball_self (by norm_num)
  have hmaps : ∀ z ∈ U.1, gLift z ∈ V.1 := fun z hz ↦
    hr₀ ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
  -- On `U`, `gLift z = gLift x` iff `g (π z) = g (π x)`.
  have hiff_fib : ∀ z ∈ U.1, gLift z = gLift x ↔
      g (euclideanTorusMk n z) = g (euclideanTorusMk n x) := fun z hz ↦ by
    rw [← hlift z, ← hlift x]
    exact ⟨fun h ↦ congrArg (euclideanTorusMk n) h, fun h ↦
      (bijOn_euclideanTorusMk_ball (gLift x) (τ := 1 / 4) le_rfl).injOn (hmaps z hz) hgxV h⟩
  let πV : IsOpenEmbedding (fun z : V ↦ euclideanTorusMk n z.1) :=
    isOpenEmbedding_euclideanTorusMk_ball (gLift x) le_rfl
  let hjV : IsOpenEmbedding (fun z : V ↦ z.1) := V.isOpen.isOpenEmbedding_subtypeVal
  have hbijU := bijOn_euclideanTorusMk_ball x hr_le
  by_cases hiso : ∀ᶠ z in 𝓝[≠] x, gLift z ≠ gLift x
  · obtain ⟨W₀, hW₀, hW₀o, hxW₀⟩ :=
      _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.isOpen_iff.mp (hW₀o.inter U.isOpen) x ⟨hxW₀, hxU⟩
    let ρ' : ℝ := min ρ r
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos hr_pos
    have hρ'_le : ρ' ≤ 1 / 4 := (min_le_right _ _).trans hr_le
    let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball x ρ', Metric.isOpen_ball⟩
    let πW_emb : IsOpenEmbedding (fun z : W ↦ euclideanTorusMk n z.1) :=
      isOpenEmbedding_euclideanTorusMk_ball x hρ'_le
    let hjW : IsOpenEmbedding (fun z : W ↦ z.1) := W.isOpen.isOpenEmbedding_subtypeVal
    have hxW : x ∈ W.1 := Metric.mem_ball_self hρ'_pos
    have hW_sub_U : W.1 ⊆ U.1 := Metric.ball_subset_ball (min_le_right _ _)
    have hW_iso : ∀ z ∈ W.1, gLift z = gLift x → z = x := fun z hz hgz ↦
      by_contra fun hne ↦ hW₀ z (hρ (Metric.ball_subset_ball (min_le_left _ _) hz)).1 hne hgz
    let W_T : Set (EuclideanTorus n) := Metric.ball (euclideanTorusMk n x) ρ'
    have hW_To : IsOpen W_T := Metric.isOpen_ball
    have hπxW_T : euclideanTorusMk n x ∈ W_T := Metric.mem_ball_self hρ'_pos
    have hbijW := bijOn_euclideanTorusMk_ball x hρ'_le
    have hW_T_iso : ∀ q ∈ W_T, g q = g (euclideanTorusMk n x) → q = euclideanTorusMk n x := by
      intro q hq hgq
      obtain ⟨z, hzW, rfl⟩ := hbijW.2.2 hq
      have hgz : gLift z = gLift x := (hiff_fib z (hW_sub_U hzW)).mpr hgq
      rw [hW_iso z hzW hgz]
    -- Establish equality via `localIndex_eq_iff` and `torusOrientation_comap_ball`.
    rw [(torusOrientation n hn).localIndex_eq_iff (torusOrientation n hn) (finrank_euclidean n)
      g rfl hW_To hπxW_T hW_T_iso]
    let πW : C(W, W_T) :=
      ⟨fun z ↦ ⟨euclideanTorusMk n z.1, hbijW.mapsTo z.2⟩,
        ((continuous_euclideanTorusMk n).comp continuous_subtype_val).subtype_mk _⟩
    let gLiftV : C(W, V) :=
      ⟨fun z ↦ ⟨gLift z.1, hmaps z.1 (hW_sub_U z.2)⟩,
        (gLift.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let πV_map : C(V, EuclideanTorus n) :=
      ⟨fun z ↦ euclideanTorusMk n z.1, πV.continuous⟩
    have hcomm : (g.restrict W_T).comp πW = πV_map.comp gLiftV := by
      ext z; exact (hlift z.1).symm
    have hπW_pre :
        πW ⁻¹' {⟨euclideanTorusMk n x, hπxW_T⟩} ⊆ {(⟨x, hxW⟩ : W)} := fun z hz ↦
      Subtype.ext (hbijW.injOn z.2 hxW (congrArg Subtype.val hz))
    have hgWT_pre : (g.restrict W_T) ⁻¹' {g (euclideanTorusMk n x)} ⊆
        {⟨euclideanTorusMk n x, hπxW_T⟩} := fun q hq ↦
      Subtype.ext (hW_T_iso q.1 q.2 hq)
    have hgLiftV_pre :
        gLiftV ⁻¹' {(⟨gLift x, hgxV⟩ : V)} ⊆ {(⟨x, hxW⟩ : W)} := fun z hz ↦
      Subtype.ext (hW_iso z.1 z.2 (congrArg Subtype.val hz))
    have hπV_pre :
        πV_map ⁻¹' {g (euclideanTorusMk n x)} ⊆ {(⟨gLift x, hgxV⟩ : V)} := fun z hz ↦ by
      have hz' : euclideanTorusMk n z.1 = euclideanTorusMk n (gLift x) := hz.trans (hlift x).symm
      exact Subtype.ext ((bijOn_euclideanTorusMk_ball (gLift x) le_rfl).injOn z.2 hgxV hz')
    -- On `W`, `πW` sends the Euclidean local orientation to the torus local orientation.
    have hπW_orient :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) πW hπW_pre n
          ((hjW.localOrientationEquiv ⟨x, hxW⟩ n).symm
            (euclideanOrientation n hn x)).val =
        ((hW_To.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨euclideanTorusMk n x, hπxW_T⟩ n).symm
            (torusOrientation n hn (euclideanTorusMk n x))).val := by
      apply (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
        (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        hW_To.isOpenEmbedding_subtypeVal ⟨euclideanTorusMk n x, hπxW_T⟩ n).hom).1
      rw [localHomologyIsoOfIsOpenEmbedding_hom,
        hW_To.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm,
        ← ConcreteCategory.comp_apply, localHomologyMap_comp]
      have hcomap := congrArg (fun o ↦ o ⟨x, hxW⟩)
        (torusOrientation_comap_ball hn x hρ'_le)
      rw [HomologicalOrientation.comap_apply, HomologicalOrientation.comap_apply] at hcomap
      rw [← hcomap]
      exact πW_emb.localHomologyMap_localOrientationEquiv_symm ⟨x, hxW⟩
        (torusOrientation n hn (euclideanTorusMk n x)) _
    -- On `V`, `πV_map` sends the Euclidean local orientation at `gLift x` to `torusOrientation`.
    have hπV_orient :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) πV_map hπV_pre n
          ((hjV.localOrientationEquiv ⟨gLift x, hgxV⟩ n).symm
            (euclideanOrientation n hn (gLift x))).val =
        (torusOrientation n hn (g (euclideanTorusMk n x))).val := by
      have hcomap := congrArg (fun o ↦ o ⟨gLift x, hgxV⟩)
        (torusOrientation_comap_ball hn (gLift x) le_rfl)
      rw [HomologicalOrientation.comap_apply, HomologicalOrientation.comap_apply] at hcomap
      rw [← hcomap]
      have h1 := πV.localHomologyMap_localOrientationEquiv_symm ⟨gLift x, hgxV⟩
        (torusOrientation n hn (euclideanTorusMk n (gLift x)))
        (fun z hz ↦ Subtype.ext
          ((bijOn_euclideanTorusMk_ball (gLift x) le_rfl).injOn z.2 hgxV hz))
      have hgx_eq : euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x) := hlift x
      revert hπV_pre
      rw [← hgx_eq]
      intro hπV_pre
      exact h1
    -- On `W`, `gLiftV` acts by `localIndex gLift x`.
    have hgLiftV_act :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) gLiftV hgLiftV_pre n
          ((hjW.localOrientationEquiv ⟨x, hxW⟩ n).symm
            (euclideanOrientation n hn x)).val =
        (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) gLift x •
          ((hjV.localOrientationEquiv ⟨gLift x, hgxV⟩ n).symm
            (euclideanOrientation n hn (gLift x))).val := by
      apply (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
        (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        hjV ⟨gLift x, hgxV⟩ n).hom).1
      rw [localHomologyIsoOfIsOpenEmbedding_hom, map_zsmul,
        hjV.localHomologyMap_localOrientationEquiv_symm,
        ← ConcreteCategory.comp_apply, localHomologyMap_comp]
      exact (euclideanOrientation n hn).localHomologyMap_restrict_localOrientationEquiv_symm
        (euclideanOrientation n hn) gLift rfl W.isOpen hxW hW_iso
    -- Combine through the commutative square `hcomm`.
    have hsq := ConcreteCategory.congr_hom
      ((localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) πW (g.restrict W_T)
          hπW_pre hgWT_pre n).trans
        ((localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hcomm _ n).trans
          (localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) gLiftV πV_map
            hgLiftV_pre hπV_pre n).symm))
      ((hjW.localOrientationEquiv ⟨x, hxW⟩ n).symm
        (euclideanOrientation n hn x)).val
    simp only [ConcreteCategory.comp_apply] at hsq
    rw [← hπW_orient, hsq, hgLiftV_act, map_zsmul, hπV_orient]
  · -- Non-isolated case: both sides vanish.
    have hfreq_lift : ∃ᶠ z in 𝓝[≠] x, gLift z = gLift x := by
      simpa using Filter.not_eventually.mp hiso
    have hfreq_torus :
        ∃ᶠ q in 𝓝[≠] (euclideanTorusMk n x), g q = g (euclideanTorusMk n x) := by
      rw [Filter.frequently_iff]
      intro S hS
      obtain ⟨W, hWo, hπxW, hWS⟩ := mem_nhdsWithin.mp hS
      have hU_nhds : (euclideanTorusMk n ⁻¹' W ∩ U.1) ∈ 𝓝 x :=
        Filter.inter_mem ((hWo.preimage (continuous_euclideanTorusMk n)).mem_nhds hπxW)
          (U.isOpen.mem_nhds hxU)
      have hnhds' : {x}ᶜ ∩ (euclideanTorusMk n ⁻¹' W ∩ U.1) ∈ 𝓝[≠] x :=
        inter_mem_nhdsWithin {x}ᶜ hU_nhds
      obtain ⟨z, ⟨hzx, hzW, hzU⟩, hgz⟩ := Filter.frequently_iff.mp hfreq_lift hnhds'
      refine ⟨euclideanTorusMk n z, hWS ⟨hzW, fun h ↦ hzx (hbijU.injOn hzU hxU h)⟩,
        (hiff_fib z hzU).mp hgz⟩
    rw [(torusOrientation n hn).localIndex_of_frequently_eq _ g hfreq_torus,
      (euclideanOrientation n hn).localIndex_of_frequently_eq _ gLift hfreq_lift]

/-- **Fixed-point index sum on the torus**: if `g : C(𝕋^n, 𝕋^n)` lifts to `gLift` with integer
matrix `C` and has finitely many fixed points, the sum of local indices of `q ↦ q - g q` over
`Fix(g)` equals `(1 - C).det`. -/
theorem sum_localIndex_sub_eq_det {n : ℕ} (hn : 1 ≤ n)
    (g : C(EuclideanTorus n, EuclideanTorus n))
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (C : Matrix (Fin n) (Fin n) ℤ)
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x))
    (hequiv : ∀ x k, gLift (x + euclideanIntCastHom n k) =
      gLift x + euclideanIntCastHom n (Matrix.mulVec C k))
    (hfin : {q : EuclideanTorus n | g q = q}.Finite) :
    ∑ q ∈ hfin.toFinset,
        (torusOrientation n hn).localIndex (torusOrientation n hn)
          ⟨fun z ↦ z - g z, continuous_id.sub g.continuous⟩ q =
      (1 - C).det := by
  let F : C(EuclideanTorus n, EuclideanTorus n) :=
    ⟨fun z ↦ z - g z, continuous_id.sub g.continuous⟩
  let FLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x ↦ x - gLift x, continuous_id.sub gLift.continuous⟩
  have hFlift : ∀ x, euclideanTorusMk n (FLift x) = F (euclideanTorusMk n x) := fun x ↦ by
    change euclideanTorusMk n (x - gLift x) = euclideanTorusMk n x - g (euclideanTorusMk n x)
    rw [map_sub, hlift]
  have hFequiv : ∀ x k, FLift (x + euclideanIntCastHom n k) =
      FLift x + euclideanIntCastHom n (Matrix.mulVec (1 - C) k) := fun x k ↦ by
    change (x + euclideanIntCastHom n k) - gLift (x + euclideanIntCastHom n k) =
      (x - gLift x) + euclideanIntCastHom n (Matrix.mulVec (1 - C) k)
    rw [hequiv x k, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
    abel
  have hhomot := toralMap_homotopic_toralEndo F FLift (1 - C) hFlift hFequiv
  obtain ⟨H⟩ := hhomot
  have hdeg_eq : (torusOrientation n hn).degree (torusOrientation n hn) (finrank_euclidean n) F =
      (torusOrientation n hn).degree (torusOrientation n hn) (finrank_euclidean n)
        ⟨toralEndo (1 - C), continuous_toralEndo (1 - C)⟩ :=
    (torusOrientation n hn).degree_eq_of_homotopy (torusOrientation n hn)
      (finrank_euclidean n) (finrank_euclidean n) H H.continuous.isProperMap
  rw [degree_toralEndo_eq_det hn (1 - C)] at hdeg_eq
  have hfib : F ⁻¹' {0} = {q : EuclideanTorus n | g q = q} := by
    ext q
    simp only [F, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk,
      Set.mem_ofPred_eq, sub_eq_zero]
    exact eq_comm
  have hfin' : (F ⁻¹' {0}).Finite := hfib.symm ▸ hfin
  have hsum := (torusOrientation n hn).degree_eq_sum_localIndex (torusOrientation n hn)
    (finrank_euclidean n) (finrank_euclidean n) F.continuous.isProperMap hfin'
  rw [hdeg_eq] at hsum
  have hset : hfin'.toFinset = hfin.toFinset := by
    ext q; simp [hfib]
  rw [hset] at hsum
  exact hsum.symm

/-- At a lifted fixed point `gLift x = x + ι k`, the local index of `q ↦ q - g q` at `π x`
equals the local index of `z ↦ z - (gLift z - ι k)` at `x`. -/
theorem localIndex_toralSub_eq_liftSub {n : ℕ} (hn : 1 ≤ n)
    (g : C(EuclideanTorus n, EuclideanTorus n))
    (gLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hlift : ∀ y, euclideanTorusMk n (gLift y) = g (euclideanTorusMk n y))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    (torusOrientation n hn).localIndex (torusOrientation n hn)
        ⟨fun q ↦ q - g q, continuous_id.sub g.continuous⟩ (euclideanTorusMk n x) =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn)
        ⟨fun z ↦ z - (gLift z - euclideanIntCastHom n k),
          continuous_id.sub (gLift.continuous.sub continuous_const)⟩ x := by
  let F : C(EuclideanTorus n, EuclideanTorus n) :=
    ⟨fun q ↦ q - g q, continuous_id.sub g.continuous⟩
  let FLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun z ↦ z - gLift z, continuous_id.sub gLift.continuous⟩
  let G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun z ↦ z - (gLift z - euclideanIntCastHom n k),
      continuous_id.sub (gLift.continuous.sub continuous_const)⟩
  have h1 : (torusOrientation n hn).localIndex (torusOrientation n hn) F (euclideanTorusMk n x) =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) FLift x :=
    localIndex_toral_eq_lift hn F FLift (fun y ↦ by
      change euclideanTorusMk n (y - gLift y) = euclideanTorusMk n y - g (euclideanTorusMk n y)
      rw [map_sub, hlift]) x
  have h2 : G = (ContinuousMap.addRight (euclideanIntCastHom n k)).comp FLift :=
    ContinuousMap.ext fun z ↦ by dsimp [G, FLift]; abel
  change (torusOrientation n hn).localIndex (torusOrientation n hn) F (euclideanTorusMk n x) =
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G x
  rw [h1, h2, localIndex_addRight_comp hn FLift (euclideanIntCastHom n k) x]

end LocalIndexTools

/-! ### 4. Homotopy invariance, open-ball covering, and surjectivity on Euclidean space -/

section EuclideanDegreeTools

/-- **Homotopy invariance of the local index** when the fibre over `y` stays isolated at `x`
throughout the homotopy on an open neighbourhood `U` of `x`. -/
theorem localIndex_eq_of_isolated_homotopy {M N E F : Type}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    {n : ℕ}
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (hF : Module.finrank ℝ F = n)
    {f₀ f₁ : C(M, N)} (H : f₀.Homotopy f₁)
    {x : M} {y : N} {U : Set M} (hUo : IsOpen U) (hxU : x ∈ U)
    (hHx : ∀ t : unitInterval, H (t, x) = y)
    (hHiso : ∀ (t : unitInterval) (z : M), z ∈ U → H (t, z) = y → z = x) :
    oM.localIndex oN f₀ x = oM.localIndex oN f₁ x := by
  have hf₀x : f₀ x = y := by simpa using hHx 0
  have hf₁x : f₁ x = y := by simpa using hHx 1
  have hf₀U : ∀ z ∈ U, f₀ z = y → z = x := fun z hz h ↦ hHiso 0 z hz (by simpa using h)
  have hf₁U : ∀ z ∈ U, f₁ z = y → z = x := fun z hz h ↦ hHiso 1 z hz (by simpa using h)
  rw [oM.localIndex_eq_iff oN hF f₀ hf₀x hUo hxU hf₀U]
  let hHU : (f₀.restrict U).Homotopy (f₁.restrict U) :=
    { toFun := fun p ↦ H (p.1, p.2.1)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun z ↦ by simp [ContinuousMap.restrict]
      map_one_left := fun z ↦ by simp [ContinuousMap.restrict] }
  have hmaps : ∀ (t : unitInterval) (z : U), z ∈ ({⟨x, hxU⟩}ᶜ : Set U) →
      hHU (t, z) ∈ ({y}ᶜ : Set N) := fun t z hz hzy ↦ by
    have hH : H (t, z.1) = y := Set.mem_singleton_iff.mp hzy
    exact hz (Subtype.ext (hHiso t z.1 z.2 hH))
  have hpair := (TopPair.ofSubsetHomotopy
    (X := TopCat.of U) (Y := TopCat.of N)
    (B := ({⟨x, hxU⟩}ᶜ : Set (TopCat.of U))) (B' := ({y}ᶜ : Set (TopCat.of N)))
    (g₀ := TopCat.ofHom (f₀.restrict U)) (g₁ := TopCat.ofHom (f₁.restrict U))
    hHU hmaps).congr_singularHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) n
  have hpre₀ : (f₀.restrict U) ⁻¹' {y} ⊆ {⟨x, hxU⟩} := fun z hz ↦
    Subtype.ext (hf₀U z.1 z.2 hz)
  have hpre₁ : (f₁.restrict U) ⁻¹' {y} ⊆ {⟨x, hxU⟩} := fun z hz ↦
    Subtype.ext (hf₁U z.1 z.2 hz)
  have hmap :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f₀.restrict U) hpre₀ n =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f₁.restrict U) hpre₁ n := by
    rw [localHomologyMap_def, localHomologyMap_def]
    exact hpair
  have hstep := ConcreteCategory.congr_hom hmap
    ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU⟩ n).symm (oM x)).val
  exact hstep.trans
    (oM.localHomologyMap_restrict_localOrientationEquiv_symm oN f₁ hf₁x hUo hxU hf₁U)

/-- Restricting a continuous map on `E` to an open subset `U` preserves its local index with
respect to the pulled-back orientation on `U`. -/
private lemma localIndex_restrict_opens {n : ℕ} (hn : 1 ≤ n)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U.1) :
    let hj : IsOpenEmbedding (fun z : U ↦ z.1) := U.isOpen.isOpenEmbedding_subtypeVal
    let fU : C(U, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun z ↦ f z.1, f.continuous.comp continuous_subtype_val⟩
    ((euclideanOrientation n hn).comap hj).localIndex
        (euclideanOrientation n hn) fU ⟨x, hx⟩ =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f x := by
  intro hj fU
  let oE := euclideanOrientation n hn
  let oU := oE.comap hj
  by_cases hf : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x
  · obtain ⟨W, hW, hWo, hxW⟩ :=
      _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
    let WU : Set U := Subtype.val ⁻¹' W
    have hWUo : IsOpen WU := hWo.preimage continuous_subtype_val
    have hxWU : (⟨x, hx⟩ : U) ∈ WU := hxW
    have hWU : ∀ z ∈ WU, fU z = f x → z = ⟨x, hx⟩ := fun z hz hfz ↦
      Subtype.ext (by_contra fun hne ↦ hW z.1 hz hne hfz)
    have hUW : ∀ z ∈ U.1 ∩ W, f z = f x → z = x := fun z hz hfz ↦
      by_contra fun hne ↦ hW z hz.2 hne hfz
    rw [oU.localIndex_eq_iff oE (finrank_euclidean n) fU rfl hWUo hxWU hWU]
    -- Identify the open subset `WU ⊆ U` with `U ∩ W ⊆ E`.
    let e : WU ≃ₜ ↥(U.1 ∩ W) :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val).subtype_mk _).subtype_mk _ }
    let eMap : C(WU, ↥(U.1 ∩ W)) := ⟨e, e.continuous⟩
    have hxUW : x ∈ U.1 ∩ W := ⟨hx, hxW⟩
    have hfac : fU.restrict WU = (f.restrict (U.1 ∩ W)).comp eMap := rfl
    have he_pre : eMap ⁻¹' {(⟨x, hxUW⟩ : ↥(U.1 ∩ W))} ⊆ {⟨⟨x, hx⟩, hxWU⟩} :=
      fun z hz ↦ by
        have hzeq : eMap z = ⟨x, hxUW⟩ := hz
        have hval : z.1.1 = x := congrArg Subtype.val hzeq
        exact Subtype.ext (Subtype.ext hval)
    have hfUW_pre : (f.restrict (U.1 ∩ W)) ⁻¹' {f x} ⊆ {(⟨x, hxUW⟩ : ↥(U.1 ∩ W))} :=
      fun z hz ↦ Subtype.ext (hUW z.1 z.2 hz)
    have he_orient :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) eMap he_pre n
          ((hWUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x, hx⟩, hxWU⟩ n).symm
            (oU ⟨x, hx⟩)).val =
        (((U.isOpen.inter hWo).isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨x, hxUW⟩ n).symm (oE x)).val := by
      apply (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
        (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (U.isOpen.inter hWo).isOpenEmbedding_subtypeVal ⟨x, hxUW⟩ n).hom).1
      rw [localHomologyIsoOfIsOpenEmbedding_hom,
        (U.isOpen.inter hWo).isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm,
        ← ConcreteCategory.comp_apply, localHomologyMap_comp]
      have hcomp_eq :
          (⟨Subtype.val, (U.isOpen.inter hWo).isOpenEmbedding_subtypeVal.continuous⟩ :
            C(↥(U.1 ∩ W), EuclideanSpace ℝ (Fin n))).comp eMap =
          (⟨Subtype.val, hj.continuous⟩ : C(U, EuclideanSpace ℝ (Fin n))).comp
            ⟨Subtype.val, hWUo.isOpenEmbedding_subtypeVal.continuous⟩ := rfl
      have hcomp_pre :
          ((⟨Subtype.val, (U.isOpen.inter hWo).isOpenEmbedding_subtypeVal.continuous⟩ :
            C(↥(U.1 ∩ W), EuclideanSpace ℝ (Fin n))).comp eMap) ⁻¹' {x} ⊆
            {⟨⟨x, hx⟩, hxWU⟩} := fun z hz ↦
        Subtype.ext (Subtype.ext (Set.mem_singleton_iff.mp hz))
      have hcongr1 := ConcreteCategory.congr_hom
        (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hcomp_eq hcomp_pre n)
        ((hWUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x, hx⟩, hxWU⟩ n).symm
          (oU ⟨x, hx⟩)).val
      refine hcongr1.trans ?_
      have hpre1 :
          (⟨Subtype.val, hWUo.isOpenEmbedding_subtypeVal.continuous⟩ : C(WU, U)) ⁻¹'
            {⟨x, hx⟩} ⊆ {⟨⟨x, hx⟩, hxWU⟩} := fun _ hz ↦ Subtype.ext hz
      have hpre2 :
          (⟨Subtype.val, hj.continuous⟩ : C(U, EuclideanSpace ℝ (Fin n))) ⁻¹'
            {x} ⊆ {⟨x, hx⟩} := fun _ hz ↦ Subtype.ext hz
      rw [← localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
          ⟨Subtype.val, hWUo.isOpenEmbedding_subtypeVal.continuous⟩
          ⟨Subtype.val, hj.continuous⟩ hpre1 hpre2 n,
        ConcreteCategory.comp_apply]
      have hstep1 := hWUo.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
        ⟨⟨x, hx⟩, hxWU⟩ (oU ⟨x, hx⟩) hpre1
      rw [hstep1]
      have hcomap : oU ⟨x, hx⟩ = (hj.localOrientationEquiv ⟨x, hx⟩ n).symm (oE x) :=
        HomologicalOrientation.comap_apply oE hj ⟨x, hx⟩
      rw [hcomap]
      exact hj.localHomologyMap_localOrientationEquiv_symm ⟨x, hx⟩ (oE x) hpre2
    have hcomp := ConcreteCategory.congr_hom
      (localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) eMap
        (f.restrict (U.1 ∩ W)) he_pre hfUW_pre n)
      ((hWUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x, hx⟩, hxWU⟩ n).symm
        (oU ⟨x, hx⟩)).val
    simp only [ConcreteCategory.comp_apply] at hcomp
    have hfWU_pre : (ContinuousMap.restrict WU fU) ⁻¹' {f x} ⊆ {⟨⟨x, hx⟩, hxWU⟩} :=
      fun z hz ↦ Subtype.ext (hWU z.1 z.2 hz)
    have hcongr2 := ConcreteCategory.congr_hom
      (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfac hfWU_pre n)
      ((hWUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x, hx⟩, hxWU⟩ n).symm
        (oU ⟨x, hx⟩)).val
    refine hcongr2.trans (hcomp.symm.trans ?_)
    rw [he_orient]
    exact oE.localHomologyMap_restrict_localOrientationEquiv_symm oE f rfl
      (U.isOpen.inter hWo) hxUW hUW
  · have hf_freq : ∃ᶠ z in 𝓝[≠] x, f z = f x := by simpa using Filter.not_eventually.mp hf
    have hfU_freq : ∃ᶠ z in 𝓝[≠] (⟨x, hx⟩ : U), fU z = f x := by
      rw [Filter.frequently_iff]
      intro S hS
      obtain ⟨W, hWo, hxW, hWS⟩ := mem_nhdsWithin.mp hS
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
      have hnhds : {x}ᶜ ∩ (V ∩ U.1) ∈ 𝓝[≠] x :=
        inter_mem_nhdsWithin {x}ᶜ ((hVo.inter U.isOpen).mem_nhds ⟨hxW, hx⟩)
      obtain ⟨z, ⟨hzx, hzV, hzU⟩, hfz⟩ := Filter.frequently_iff.mp hf_freq hnhds
      exact ⟨⟨z, hzU⟩, hWS ⟨hzV, fun h ↦ hzx (congrArg Subtype.val h)⟩, hfz⟩
    rw [oU.localIndex_of_frequently_eq oE fU hfU_freq, oE.localIndex_of_frequently_eq oE f hf_freq]

/-- **Brouwer boundary homotopy invariance of the local index** on a closed ball: if `H` never
hits `y` on `sphere x r` and `f₀, f₁` each have unique preimage `x` of `y` in `closedBall x r`,
then `f₀` and `f₁` have the same local index at `x`. -/
theorem localIndex_eq_of_boundary_homotopy {n : ℕ} (hn : 1 ≤ n)
    {f₀ f₁ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))}
    (H : f₀.Homotopy f₁)
    {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hbdry : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin n)),
      z ∈ Metric.sphere x r → H (t, z) ≠ y)
    (hf₀x : f₀ x = y) (hf₀ : ∀ z ∈ Metric.closedBall x r, f₀ z = y → z = x)
    (hf₁x : f₁ x = y) (hf₁ : ∀ z ∈ Metric.closedBall x r, f₁ z = y → z = x) :
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f₀ x =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f₁ x := by
  let E := EuclideanSpace ℝ (Fin n)
  let oE := euclideanOrientation n hn
  let U : TopologicalSpace.Opens E := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  let hjU : IsOpenEmbedding (fun z : U ↦ z.1) := U.isOpen.isOpenEmbedding_subtypeVal
  let oU := oE.comap hjU
  have hxU : x ∈ U.1 := Metric.mem_ball_self hr
  let f₀U : C(U, E) := ⟨fun z ↦ f₀ z.1, f₀.continuous.comp continuous_subtype_val⟩
  let f₁U : C(U, E) := ⟨fun z ↦ f₁ z.1, f₁.continuous.comp continuous_subtype_val⟩
  -- Compact projection `A ⊆ U` of `H⁻¹(y) ∩ (I × closedBall x r)`.
  let K0 : Set (unitInterval × E) :=
    (Set.univ ×ˢ Metric.closedBall x r) ∩ H ⁻¹' {y}
  have hK0_cpt : IsCompact K0 :=
    (isCompact_univ.prod (isCompact_closedBall x r)).inter_right
      (isClosed_singleton.preimage H.continuous)
  have hK0_sub : Prod.snd '' K0 ⊆ U.1 := by
    rintro z ⟨⟨t, z⟩, ⟨⟨_, hzcb⟩, hHz⟩, rfl⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_ne (Metric.mem_closedBall.mp hzcb) fun heq ↦
      hbdry t z (Metric.mem_sphere.mpr heq) hHz
  let A : Set U := Subtype.val ⁻¹' (Prod.snd '' K0)
  have hA_cpt : IsCompact A := by
    have himg : IsCompact (Prod.snd '' K0) := hK0_cpt.image continuous_snd
    have hrange : Prod.snd '' K0 ⊆ Set.range (fun z : U ↦ z.1) := fun z hz ↦
      ⟨⟨z, hK0_sub hz⟩, rfl⟩
    exact (hjU.isInducing.isCompact_preimage_iff hrange).mpr himg
  have h₀ : f₀U ⁻¹' {y} ⊆ A := fun z hz ↦
    ⟨(0, z.1), ⟨⟨trivial, Metric.ball_subset_closedBall z.2⟩,
      (H.map_zero_left z.1).trans (Set.mem_singleton_iff.mp hz)⟩, rfl⟩
  have h₁ : f₁U ⁻¹' {y} ⊆ A := fun z hz ↦
    ⟨(1, z.1), ⟨⟨trivial, Metric.ball_subset_closedBall z.2⟩,
      (H.map_one_left z.1).trans (Set.mem_singleton_iff.mp hz)⟩, rfl⟩
  have hdeg (g : C(U, E)) (hg : g ⁻¹' {y} ⊆ A) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg n
        (oU.fundamentalClassOn (finrank_euclidean n) hA_cpt) =
      oU.localDegree oE (finrank_euclidean n) g y • (oE y).val := by
    have hc : IsCompact (g ⁻¹' {y}) :=
      hA_cpt.of_isClosed_subset (isClosed_singleton.preimage g.continuous) hg
    rw [← oU.localHomologyMap_fundamentalClassOn_preimage_singleton oE (finrank_euclidean n) g hc,
      ← oU.localHomologyRestriction_fundamentalClassOn_of_subset
        (finrank_euclidean n) hA_cpt hc hg,
      ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap]
  let HU : f₀U.Homotopy f₁U :=
    { toFun := fun p ↦ H (p.1, p.2.1)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun z ↦ H.map_zero_left z.1
      map_one_left := fun z ↦ H.map_one_left z.1 }
  have hmap :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₀U h₀ n =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₁U h₁ n := by
    rw [localHomologyMap_def, localHomologyMap_def]
    exact (TopPair.ofSubsetHomotopy (X := TopCat.of U) (Y := TopCat.of E)
      (B := Aᶜ) (B' := {y}ᶜ)
      (g₀ := TopCat.ofHom f₀U) (g₁ := TopCat.ofHom f₁U)
      HU fun t z hz hHz ↦
        hz ⟨(t, z.1), ⟨⟨trivial, Metric.ball_subset_closedBall z.2⟩,
          Set.mem_singleton_iff.mp hHz⟩, rfl⟩
      ).congr_singularHomologyMap _ n
  have heq_deg :
      oU.localDegree oE (finrank_euclidean n) f₀U y =
      oU.localDegree oE (finrank_euclidean n) f₁U y := by
    have h := hdeg f₀U h₀
    rw [hmap, hdeg f₁U h₁] at h
    exact oE.zsmul_left_injective (finrank_euclidean n) y h.symm
  have hfib₀ : f₀U ⁻¹' {y} = {⟨x, hxU⟩} := by
    ext z
    simp only [f₀U, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk,
      Subtype.ext_iff]
    exact ⟨fun h ↦ hf₀ z.1 (Metric.ball_subset_closedBall z.2) h, fun h ↦ h ▸ hf₀x⟩
  have hfib₁ : f₁U ⁻¹' {y} = {⟨x, hxU⟩} := by
    ext z
    simp only [f₁U, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk,
      Subtype.ext_iff]
    exact ⟨fun h ↦ hf₁ z.1 (Metric.ball_subset_closedBall z.2) h, fun h ↦ h ▸ hf₁x⟩
  rw [oU.localDegree_eq_localIndex oE (finrank_euclidean n) (finrank_euclidean n) f₀U hfib₀,
    oU.localDegree_eq_localIndex oE (finrank_euclidean n) (finrank_euclidean n) f₁U hfib₁,
    localIndex_restrict_opens hn U f₀ hxU, localIndex_restrict_opens hn U f₁ hxU] at heq_deg
  exact heq_deg

/-- **Open-ball covering from nonzero local index**: if `f : C(ℝ^n, ℝ^n)` has nonzero local
index at `x`, then for every `r > 0`, `f '' ball x r` contains an open ball around `f x`. -/
theorem exists_ball_subset_image_of_localIndex_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)}
    (hidx : (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) f x ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, Metric.ball (f x) δ ⊆ f '' Metric.ball x r := by
  let E := EuclideanSpace ℝ (Fin n)
  let oE := euclideanOrientation n hn
  have hiso : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x := by
    by_contra h
    exact hidx (oE.localIndex_of_frequently_eq oE f (by simpa using Filter.not_eventually.mp h))
  obtain ⟨W, hW, hWo, hxW⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hWo x hxW
  let r' : ℝ := min (r / 2) (r₁ / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos hr) (half_pos hr₁_pos)
  have hcb_sub_W : Metric.closedBall x r' ⊆ W :=
    (Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))).trans hr₁
  have hcb_sub_r : Metric.closedBall x r' ⊆ Metric.ball x r :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hcb_iso : ∀ z ∈ Metric.closedBall x r', f z = f x → z = x := fun z hz hfz ↦
    by_contra fun hne ↦ hW z (hcb_sub_W hz) hne hfz
  -- `f '' sphere x r'` is compact and misses `f x`, hence misses a small ball around `f x`.
  have hsphere_cpt : IsCompact (f '' Metric.sphere x r') :=
    (isCompact_sphere x r').image f.continuous
  have hfx_notMem : f x ∉ f '' Metric.sphere x r' := by
    rintro ⟨z, hz, hfz⟩
    have hzx : z = x := hcb_iso z (Metric.sphere_subset_closedBall hz) hfz
    rw [hzx, Metric.mem_sphere, dist_self] at hz
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.isOpen_iff.mp hsphere_cpt.isClosed.isOpen_compl (f x) hfx_notMem
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  let K : Set E := Metric.closedBall (f x) (δ / 2)
  have hK_cpt : IsCompact K := isCompact_closedBall (f x) (δ / 2)
  have hK_disj : ∀ z ∈ Metric.sphere x r', f z ∉ K := fun z hz hfzK ↦
    hδ (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hfzK) ⟨z, hz, rfl⟩
  let U : TopologicalSpace.Opens E := ⟨Metric.ball x r', Metric.isOpen_ball⟩
  let hjU : IsOpenEmbedding (fun z : U ↦ z.1) := U.isOpen.isOpenEmbedding_subtypeVal
  let oU := oE.comap hjU
  have hxU : x ∈ U.1 := Metric.mem_ball_self hr'_pos
  let fU : C(U, E) := ⟨fun z ↦ f z.1, f.continuous.comp continuous_subtype_val⟩
  -- The preimage `fU⁻¹(K)` is compact in `U`.
  have hpre_eq : Subtype.val '' (fU ⁻¹' K) = Metric.closedBall x r' ∩ f ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨⟨z, hzU⟩, hzK, rfl⟩
      exact ⟨Metric.ball_subset_closedBall hzU, hzK⟩
    · rintro ⟨hzcb, hzK⟩
      have hzU : z ∈ U.1 := by
        rw [Metric.mem_ball]
        exact lt_of_le_of_ne (Metric.mem_closedBall.mp hzcb) fun heq ↦
          hK_disj z (Metric.mem_sphere.mpr heq) hzK
      exact ⟨⟨z, hzU⟩, hzK, rfl⟩
  have hpre_cpt : IsCompact (fU ⁻¹' K) := by
    have hcbK_cpt : IsCompact (Metric.closedBall x r' ∩ f ⁻¹' K) :=
      (isCompact_closedBall x r').inter_right (hK_cpt.isClosed.preimage f.continuous)
    rw [← hpre_eq] at hcbK_cpt
    exact (hjU.isInducing.isCompact_iff).mpr hcbK_cpt
  -- On the convex compact set `K`, local homology restriction at every point is an isomorphism.
  have hiso_K : ∀ (y : E) (hy : y ∈ K),
      IsIso (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.mpr hy) n) := fun y hy ↦ by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((convex_closedBall (f x) (δ / 2)).starConvex hy) hy hK_cpt.isBounded n
  have hfxK : f x ∈ K := Metric.mem_closedBall_self (half_pos hδ_pos).le
  have hkey :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) fU (subset_refl _) n
        (oU.fundamentalClassOn (finrank_euclidean n) hpre_cpt) =
      oU.localDegree oE (finrank_euclidean n) fU (f x) •
        oE.fundamentalClassOn (finrank_euclidean n) hK_cpt := by
    have := hiso_K (f x) hfxK
    refine (ConcreteCategory.bijective_of_isIso
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.mpr hfxK) n)).1 ?_
    rw [oU.localHomologyRestriction_localHomologyMap_fundamentalClassOn oE (finrank_euclidean n)
        fU hpre_cpt hfxK,
      map_zsmul, oE.localHomologyRestriction_fundamentalClassOn (finrank_euclidean n) hK_cpt hfxK]
  have hfib : fU ⁻¹' {f x} = {⟨x, hxU⟩} := by
    ext z
    simp only [fU, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk, Subtype.ext_iff]
    exact ⟨fun h ↦ hcb_iso z.1 (Metric.ball_subset_closedBall z.2) h, fun h ↦ h ▸ rfl⟩
  have hdeg_fx : oU.localDegree oE (finrank_euclidean n) fU (f x) ≠ 0 := by
    rw [oU.localDegree_eq_localIndex oE (finrank_euclidean n) (finrank_euclidean n) fU hfib,
      localIndex_restrict_opens hn U f hxU]
    exact hidx
  intro y hy
  have hyK : y ∈ K := Metric.ball_subset_closedBall hy
  have hdeg_y : oU.localDegree oE (finrank_euclidean n) fU y =
      oU.localDegree oE (finrank_euclidean n) fU (f x) := by
    have h := oU.localHomologyRestriction_localHomologyMap_fundamentalClassOn oE
      (finrank_euclidean n) fU hpre_cpt hyK
    rw [hkey, map_zsmul,
      oE.localHomologyRestriction_fundamentalClassOn (finrank_euclidean n) hK_cpt hyK] at h
    exact oE.zsmul_left_injective (finrank_euclidean n) y h.symm
  have hy_range : y ∈ Set.range fU := by
    by_contra hnot
    exact hdeg_fx (hdeg_y.symm.trans
      (oU.localDegree_eq_zero_of_notMem_range oE (finrank_euclidean n) (finrank_euclidean n)
        fU hnot))
  obtain ⟨⟨z, hzU⟩, rfl⟩ := hy_range
  exact ⟨z, hcb_sub_r (Metric.ball_subset_closedBall hzU), rfl⟩

/-- **Global surjectivity of a bounded perturbation of an invertible linear map** on `ℝ^n`. -/
theorem exists_preimage_of_bounded_sub_linear {n : ℕ} (hn : 1 ≤ n)
    (f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : L.det ≠ 0)
    (hbd : ∃ C : ℝ, ∀ x, ‖f x - L x‖ ≤ C) :
    Function.Surjective f := by
  let E := EuclideanSpace ℝ (Fin n)
  let oE := euclideanOrientation n hn
  obtain ⟨C, hC⟩ := hbd
  let eL : E ≃L[ℝ] E := L.toContinuousLinearEquivOfDetNeZero hdet
  have heL_apply : ∀ x : E, eL x = L x := L.toContinuousLinearEquivOfDetNeZero_apply hdet
  let fL : C(E, E) := ⟨eL, eL.continuous⟩
  have hnorm_eL : ∀ x : E, ‖x‖ ≤ ‖(eL.symm : E →L[ℝ] E)‖ * ‖eL x‖ :=
    fun x ↦ by
      have hx : x = eL.symm (eL x) := (eL.symm_apply_apply x).symm
      conv_lhs => rw [hx]
      exact (eL.symm : E →L[ℝ] E).le_opNorm (eL x)
  -- Straight-line homotopy `H (t, x) = eL x + t • (f x - eL x)` from `fL` to `f`.
  let H : ContinuousMap.Homotopy fL f :=
    { toFun := fun p ↦ eL p.2 + (p.1 : ℝ) • (f p.2 - eL p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp [fL]
      map_one_left := fun x ↦ by simp }
  -- `H` is proper since `‖H (t, x) - eL x‖ ≤ C`.
  have hH_proper : IsProperMap H := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨H.continuous, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    let M : ℝ := ‖(eL.symm : E →L[ℝ] E)‖ * (max R 0 + C)
    have hsub : H ⁻¹' K ⊆ Set.univ ×ˢ Metric.closedBall (0 : E) M := by
      rintro ⟨t, x⟩ htx
      refine ⟨trivial, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hHnorm : ‖H (t, x)‖ ≤ max R 0 := by
        have h1 := Metric.mem_closedBall.mp (hR htx)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left R 0)
      have hdiff : ‖H (t, x) - eL x‖ ≤ C := by
        have : H (t, x) - eL x = (t : ℝ) • (f x - eL x) := by
          change (eL x + (t : ℝ) • (f x - eL x)) - eL x = _
          abel
        rw [this, norm_smul, Real.norm_of_nonneg t.2.1, heL_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hC x)
      have heLx : ‖eL x‖ ≤ max R 0 + C := by
        have := norm_sub_le (H (t, x)) (H (t, x) - eL x)
        have heq : H (t, x) - (H (t, x) - eL x) = eL x := by abel
        rw [heq] at this
        linarith
      exact (hnorm_eL x).trans (mul_le_mul_of_nonneg_left heLx (norm_nonneg _))
    exact (isCompact_univ.prod (isCompact_closedBall 0 M)).of_isClosed_subset
      (hK.isClosed.preimage H.continuous) hsub
  have hf_proper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨f.continuous, fun K hK ↦ ?_⟩
    have hK_cpt : IsCompact (Prod.snd '' (H ⁻¹' K)) :=
      (hH_proper.isCompact_preimage hK).image continuous_snd
    have hsub : f ⁻¹' K ⊆ Prod.snd '' (H ⁻¹' K) := fun x hx ↦
      ⟨(1, x), by simpa [H] using hx, rfl⟩
    exact hK_cpt.of_isClosed_subset (hK.isClosed.preimage f.continuous) hsub
  have hdeg_eq : oE.degree oE (finrank_euclidean n) fL =
      oE.degree oE (finrank_euclidean n) f :=
    oE.degree_eq_of_homotopy oE (finrank_euclidean n) (finrank_euclidean n) H hH_proper
  have hL_deg : oE.degree oE (finrank_euclidean n) fL = 1 ∨
      oE.degree oE (finrank_euclidean n) fL = -1 := by
    have hfib : fL ⁻¹' {fL 0} = {0} := by
      ext x
      exact eL.injective.eq_iff
    have hloc : IsLocalHomeomorphOn fL Set.univ := fun _ _ ↦
      ⟨eL.toHomeomorph.toOpenPartialHomeomorph, trivial, rfl⟩
    have hL_proper : IsProperMap fL := eL.toHomeomorph.isProperMap
    exact oE.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oE
      (finrank_euclidean n) (finrank_euclidean n) hL_proper hfib hloc trivial
  have hdeg_ne : oE.degree oE (finrank_euclidean n) f ≠ 0 := by
    rw [← hdeg_eq]
    rcases hL_deg with h | h <;> rw [h] <;> decide
  exact oE.surjective_of_degree_ne_zero oE (finrank_euclidean n) (finrank_euclidean n)
    hf_proper hdeg_ne

/-- A continuous map `h : 𝕋^n → 𝕋^n` whose lift `hLift : ℝ^n → ℝ^n` has bounded
displacement from the identity is surjective, and so is its lift. -/
theorem surjective_of_bounded_displacement_equivariant {n : ℕ} (hn : 1 ≤ n)
    (h : C(EuclideanTorus n, EuclideanTorus n))
    (hLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hlift : ∀ x, euclideanTorusMk n (hLift x) = h (euclideanTorusMk n x))
    (hbd : ∃ C : ℝ, ∀ x, ‖hLift x - x‖ ≤ C) :
    Function.Surjective hLift ∧ Function.Surjective h := by
  have hsurj_lift : Function.Surjective hLift :=
    exists_preimage_of_bounded_sub_linear hn hLift
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (by simp [ContinuousLinearMap.det]) hbd
  refine ⟨hsurj_lift, fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := surjective_euclideanTorusMk n q
  obtain ⟨x, hx⟩ := hsurj_lift y
  exact ⟨euclideanTorusMk n x, by rw [← hlift x, hx]⟩

end EuclideanDegreeTools

end Dynamics
