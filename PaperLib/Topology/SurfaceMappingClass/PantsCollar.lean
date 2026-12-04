module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
public import PaperLib.Topology.SurfaceMappingClass.PlanarThreeHole

import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import PaperLib.Topology.SurfaceMappingClass.GeodesicChord
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Hyperbolic Geodesic Collars and Embedded Annulus Expansion

Tubular open-embedding collars around simple closed geodesics on `HyperbolicSurface g hg` and
embedded open-annulus expansion between a simple closed curve and its disjoint hyperbolic geodesic
representative, with radial push-out isotopies and pairwise disjointness.

## Main declarations

- `TopologicalSpace.dist_geodesicLine_le_of_annularCoverHomeo`
- `TopologicalSpace.exists_geodesicCollar_openEmbedding`
- `TopologicalSpace.exists_embedded_annulus_between_curve_and_geodesic`
- `TopologicalSpace.disjoint_embedded_annuli`
-/

@[expose] public section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology
open scoped MatrixGroups Pointwise UpperHalfPlane unitInterval

namespace TopologicalSpace

section HyperbolicAnnularCollar

/-- Hyperbolic distance from any `z ∈ ℍ` to the axis of `γ` is bounded by the absolute value of
the second coordinate of `annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z)`. -/
theorem dist_geodesicLine_le_of_annularCoverHomeo {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    let h := hyperbolicAxisFrame g hg γ hγ hne
    dist z (geodesicLine h (Real.log (h⁻¹ • z).im)) ≤
      |(annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z)).2| := by
  intro h
  set w : ℍ := h⁻¹ • z
  set w₀ : ℍ := geodesicLine 1 (Real.log w.im)
  have hgeod : geodesicLine h (Real.log w.im) = h • w₀ := by
    dsimp only [w₀]; rw [smul_geodesicLine, mul_one]
  have hdist_eq : dist z (geodesicLine h (Real.log w.im)) = dist w w₀ := by
    rw [hgeod, ← dist_smul h⁻¹ z (h • w₀), inv_smul_smul]
  have hw₀_re : w₀.re = 0 := by
    dsimp only [w₀]; rw [geodesicLine_one_apply]; simp
  have hw₀_im : w₀.im = w.im := by
    dsimp only [w₀]; rw [geodesicLine_one_apply]; simp [Real.exp_log w.im_pos]
  have hsub : (w : ℂ) - (w₀ : ℂ) = (w.re : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_re, hw₀_re, sub_zero,
        Complex.ofReal_re]
    · rw [Complex.sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, hw₀_im, sub_self,
        Complex.ofReal_im]
  have hcoe : dist (w : ℂ) (w₀ : ℂ) = |w.re| := by
    rw [Complex.dist_eq, hsub, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt : √(w.im * w₀.im) = w.im := by
    rw [hw₀_im, Real.sqrt_mul_self w.im_pos.le]
  have hle := UpperHalfPlane.dist_le_dist_coe_div_sqrt w w₀
  rw [hdist_eq]
  calc dist w w₀ ≤ dist (w : ℂ) (w₀ : ℂ) / √(w.im * w₀.im) := hle
    _ = |w.re| / w.im := by rw [hcoe, hsqrt]
    _ = |w.re / w.im| := by rw [abs_div, abs_of_pos w.im_pos]
    _ = |(annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z)).2| := by
      rw [annularCoverHomeo_apply_quot]

private lemma mem_zpowers_of_smul_axis_inter_nonempty {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {δ : PSL(2, ℝ)} (hδ : δ ∈ hyperbolicSurfaceGroup g hg)
    (hinter : (δ • hyperbolicAxis g hg γ hγ hne ∩ hyperbolicAxis g hg γ hγ hne).Nonempty) :
    δ ∈ Subgroup.zpowers γ := by
  have hstab : δ ∈ axisStabilizer g hg γ hγ hne :=
    ⟨hδ, (hdisj δ hδ).resolve_right (Set.not_disjoint_iff.mpr hinter)⟩
  obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg hγ hne
  have hγ₀_mem : γ₀ ∈ axisStabilizer g hg γ hγ hne := by
    rw [hγ₀gen]; exact Subgroup.mem_zpowers γ₀
  have hγ₀_ax : hyperbolicAxis g hg γ₀ hγ₀prim.1 hγ₀prim.2.1 = hyperbolicAxis g hg γ hγ hne :=
    (hyperbolicAxis_eq_of_smul_eq hg hγ₀prim.1 hγ₀prim.2.1 hγ₀_mem.2).symm
  have hγ_eq : γ = γ₀ ∨ γ = γ₀⁻¹ :=
    eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq hg hγ₀prim hprim hγ₀_ax
  rw [hγ₀gen] at hstab
  rcases hγ_eq with rfl | rfl
  · exact hstab
  · rwa [Subgroup.zpowers_inv]

private lemma injOn_annularCoverProj_axis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    Set.InjOn (annularCoverProj hg γ hγ hne)
      (annularCoverQuot hg γ hγ hne '' hyperbolicAxis g hg γ hγ hne) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hpeq
  rw [annularCoverProj_quot, annularCoverProj_quot, hyperbolicSurfaceProj_eq_iff] at hpeq
  obtain ⟨⟨δ, hδ⟩, hδeq⟩ := hpeq
  have hinter : (δ • hyperbolicAxis g hg γ hγ hne ∩ hyperbolicAxis g hg γ hγ hne).Nonempty :=
    ⟨z₁, ⟨z₂, hz₂, hδeq⟩, hz₁⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_smul_axis_inter_nonempty hg hγ hne hprim hdisj hδ hinter)
  refine Quotient.sound ⟨⟨(⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ m,
    Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m⟩, ?_⟩
  change (γ ^ m) • z₂ = z₁
  rw [hm]; exact hδeq

/-- **Geodesic collar open embedding**: around any simple closed geodesic on `HyperbolicSurface`,
there exists a tubular collar `Circle × (-δ, δ)` in `AnnularCover` on which `annularCoverProj`
is an open embedding. -/
theorem exists_geodesicCollar_openEmbedding {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    ∃ δ > 0,
      Topology.IsOpenEmbedding
        (((annularCoverHomeo hg γ hγ hne) ⁻¹' (Set.univ ×ˢ Set.Ioo (-δ) δ)).domRestrict
          (annularCoverProj hg γ hγ hne)) := by
  let e := annularCoverHomeo hg γ hγ hne
  let p := annularCoverProj hg γ hγ hne
  let pe : Circle × ℝ → HyperbolicSurface g hg := p ∘ e.symm
  have hpe_lh : IsLocalHomeomorph pe :=
    (isCoveringMap_annularCoverProj hg hγ hne).isLocalHomeomorph.comp e.symm.isLocalHomeomorph
  let K : Set (Circle × ℝ) := Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hK_inj : Set.InjOn pe K := by
    intro a ha b hb hab
    have hcore := annularCoverHomeo_image_axis hg hγ hne
    have ha' : e.symm a ∈ annularCoverQuot hg γ hγ hne '' hyperbolicAxis g hg γ hγ hne := by
      dsimp only [K] at ha; rw [← hcore] at ha
      obtain ⟨x, hx, hxa⟩ := ha; rwa [← hxa, e.symm_apply_apply]
    have hb' : e.symm b ∈ annularCoverQuot hg γ hγ hne '' hyperbolicAxis g hg γ hγ hne := by
      dsimp only [K] at hb; rw [← hcore] at hb
      obtain ⟨x, hx, hxb⟩ := hb; rwa [← hxb, e.symm_apply_apply]
    exact e.symm.injective (injOn_annularCoverProj_axis hg hγ hne hprim hdisj ha' hb' hab)
  obtain ⟨δ, hδ, hδ_inj, _⟩ := exists_isOpen_injOn_of_isCompact_injOn hpe_lh hK_comp hK_inj
  refine ⟨δ, hδ, isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
    (isCoveringMap_annularCoverProj hg hγ hne).isLocalHomeomorph
    ((isOpen_univ.prod isOpen_Ioo).preimage e.continuous) ?_⟩
  intro a ha b hb hab
  have ha_th : e a ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨((e a).1, 0), ⟨trivial, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ha.2
  have hb_th : e b ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨((e b).1, 0), ⟨trivial, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hb.2
  have hpe_eq : pe (e a) = pe (e b) := by
    dsimp only [pe, Function.comp_apply]; rw [e.symm_apply_apply, e.symm_apply_apply]; exact hab
  exact e.injective (hδ_inj ha_th hb_th hpe_eq)

private lemma zpow_smul_hyperbolicAxis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, mul_smul, smul_hyperbolicAxis_self, ih]
  | pred k ih =>
    have hinv : γ⁻¹ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne :=
      inv_smul_eq_iff.mpr (smul_hyperbolicAxis_self g hg γ hγ hne).symm
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]

/-- **Embedded Annulus Expansion Theorem**: given an injective loop `f : C(Circle, S)` on
`HyperbolicSurface g hg` with nontrivial `γ`-equivariant lift `c : C(ℝ, ℍ)` whose range is disjoint
from its closed geodesic representative `G = closedGeodesicSet hg γ γ.2 hne`, there exists an
embedded open connected annulus `A ⊆ S` with `frontier A = G ∪ Set.range f` such that:
1. `A` is disjoint from `G ∪ Set.range f` and from every closed geodesic `H ≠ G` disjoint from
   `G ∪ Set.range f`;
2. `Set.range f` is ambiently isotopic to `G` in `S`;
3. for every open neighborhood `V` of `Set.range f` and every compact `D ⊆ S` disjoint from `G`,
   there is an ambient isotopy `Φ` of `S` compactly supported inside `A ∪ V` (disjoint from `G`)
   that pushes `D ∩ (A ∪ Set.range f)` into `V \ (A ∪ Set.range f)` while keeping every point
   outside `A ∪ Set.range f` outside `A ∪ Set.range f`. -/
theorem exists_embedded_annulus_between_curve_and_geodesic {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (hdisj_fG : Disjoint (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne)) :
    let G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
    ∃ A : Set (HyperbolicSurface g hg),
      IsOpen A ∧ IsConnected A ∧ Disjoint A (G ∪ Set.range f) ∧
      frontier A = G ∪ Set.range f ∧
      (∀ {γ' : PSL(2, ℝ)} (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg) (hne' : γ' ≠ 1),
        closedGeodesicSet hg γ' hγ' hne' ≠ G →
        Disjoint (closedGeodesicSet hg γ' hγ' hne') (G ∪ Set.range f) →
        Disjoint A (closedGeodesicSet hg γ' hγ' hne')) ∧
      IsAmbientlyIsotopicSet (Set.range f) G ∧
      (∀ {V D : Set (HyperbolicSurface g hg)},
        IsOpen V → Set.range f ⊆ V → IsCompact D → Disjoint D G →
        ∃ (K : Set (HyperbolicSurface g hg)) (Φ : AmbientIsotopy (HyperbolicSurface g hg)),
          IsCompact K ∧ K ⊆ A ∪ V ∧ Disjoint K G ∧
          (∀ (t : I) (x : HyperbolicSurface g hg), x ∉ K → Φ.toContinuousMap (t, x) = x) ∧
          (∀ x ∈ D ∩ (A ∪ Set.range f), Φ.finalHomeomorph x ∈ V \ (A ∪ Set.range f)) ∧
          (∀ x : HyperbolicSurface g hg, x ∉ A ∪ Set.range f →
            Φ.finalHomeomorph x ∉ A ∪ Set.range f)) := by
  classical
  intro G
  have hprim : IsPrimitiveHyp g hg (γ : PSL(2, ℝ)) :=
    isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hdisj_ax := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  set q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  set p := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  set e := annularCoverHomeo hg (γ : PSL(2, ℝ)) γ.2 hne
  set eC := e.trans circleProdRealHomeomorphComplZero
  let ι : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne → ℂ := fun a ↦ (eC a : ℂ)
  have hι_cont : Continuous ι := continuous_subtype_val.comp eC.continuous
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp eC.injective
  have hι_eq : ∀ a, ι a = cylinderMap (e a) := fun a ↦ by
    dsimp only [ι, eC]; rw [Homeomorph.trans_apply, coe_circleProdRealHomeomorphComplZero]
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_per : ∀ t : ℝ, q (c (t + 1)) = q (c t) := fun t ↦ by
    rw [hper t]
    exact Quotient.sound ⟨⟨γ, Subgroup.mem_zpowers γ⟩, rfl⟩
  let ft : C(Circle, AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) :=
    descendPeriodicCircle (fun t ↦ q (c t)) (hq_cont.comp c.continuous) hq_per
  have hpft : ∀ u : Circle, p (ft u) = f u := fun u ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hθ : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by field_simp [h2pi]
    rw [hθ]; dsimp only [ft, p, q]; rw [descendPeriodicCircle_apply_exp, annularCoverProj_quot]
    exact hproj _
  have hft_inj : Function.Injective ft := fun u₁ u₂ hu ↦
    hf_inj (by rw [← hpft u₁, ← hpft u₂, hu])
  let C_tilde : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := Set.range ft
  let C_ℂ : Set ℂ := ι '' C_tilde
  have hC_ℂ_J : IsJordanCurve C_ℂ := by
    rw [isJordanCurve_iff]
    let gmap : Circle → ℂ := fun u ↦ ι (ft u)
    have hg_cont : Continuous gmap := hι_cont.comp ft.continuous
    have hg_inj : Function.Injective gmap := hι_inj.comp hft_inj
    have hg_rng : Set.range gmap = C_ℂ := by
      ext z; constructor
      · rintro ⟨u, rfl⟩; exact ⟨ft u, ⟨u, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    exact ⟨(((hg_cont.isClosedEmbedding hg_inj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hg_rng)).symm⟩
  have hS1_J : IsJordanCurve (sphere (0 : ℂ) 1) := isJordanCurve_sphere 0 zero_lt_one
  have hι_ax : ι '' (q '' hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) = sphere (0 : ℂ) 1 := by
    have h1 := annularCoverHomeo_image_axis hg γ.2 hne
    ext z; simp only [Set.mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hea : e a ∈ Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) := h1 ▸ ⟨a, ha, rfl⟩
      rw [hι_eq a, norm_cylinderMap, hea.2, Real.exp_zero]
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      let a := eC.symm ⟨z, hz0⟩
      have hea_snd : (e a).2 = 0 := by
        have hcy : cylinderMap (e a) = z := by
          rw [← hι_eq a]; change (eC (eC.symm ⟨z, hz0⟩) : ℂ) = z; simp
        have hexp : Real.exp (e a).2 = 1 := by rw [← norm_cylinderMap, hcy, hz]
        exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
      have ha_ax : a ∈ q '' hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
        have : e a ∈ e '' (q '' hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) := by
          rw [h1]; exact ⟨trivial, hea_snd⟩
        obtain ⟨b, hb, hba⟩ := this
        exact (e.injective hba) ▸ hb
      exact ⟨a, ha_ax, by change (eC (eC.symm ⟨z, hz0⟩) : ℂ) = z; simp⟩
  have hdisj_CS : Disjoint C_ℂ (sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, ⟨u, rfl⟩, rfl⟩ hzS
    rw [← hι_ax] at hzS
    obtain ⟨b, hb, hbeq⟩ := hzS
    have hftb : ft u = b := hι_inj hbeq.symm
    have hpf : p (ft u) ∈ Set.range f := ⟨u, (hpft u).symm⟩
    have hpb : p b ∈ G := by
      obtain ⟨w, hw, rfl⟩ := hb
      dsimp only [p, q, G]
      rw [annularCoverProj_quot, closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨w, hw, rfl⟩
    rw [← hftb] at hpb
    exact Set.disjoint_left.mp hdisj_fG hpf hpb
  have h0_not_C : (0 : ℂ) ∉ C_ℂ := by
    rintro ⟨a, _, ha0⟩
    exact (eC a).2 ha0
  have h0_in_C : (0 : ℂ) ∈ jordanInside C_ℂ := by
    by_contra hnot
    have h0_not_fh : (0 : ℂ) ∉ filledHull C_ℂ :=
      fun h ↦ hnot (mem_jordanInside_iff.mpr ⟨h, h0_not_C⟩)
    obtain ⟨u₀, ⟨H⟩⟩ := nullhomotopic_of_filledHull_subset (U := {z : ℂ | z ≠ 0}) hC_ℂ_J
      (fun z hz hz0 ↦ h0_not_fh (hz0 ▸ hz))
    have hnull_f : ∃ x : HyperbolicSurface g hg, f.Homotopic (ContinuousMap.const Circle x) := by
      let fC : C(Circle, C_ℂ) := ⟨fun u ↦ ⟨ι (ft u), ⟨ft u, ⟨u, rfl⟩, rfl⟩⟩,
        (hι_cont.comp ft.continuous).subtype_mk _⟩
      refine ⟨p (eC.symm u₀), ⟨⟨⟨fun s ↦ p (eC.symm (H (s.1, fC s.2))),
        (isCoveringMap_annularCoverProj hg γ.2 hne).continuous.comp
          (eC.symm.continuous.comp (H.continuous.comp
            (continuous_fst.prodMk (fC.continuous.comp continuous_snd))))⟩,
        fun u ↦ ?_, fun u ↦ ?_⟩⟩⟩
      · change p (eC.symm (H (0, fC u))) = f u
        rw [H.apply_zero]
        have h1 : (⟨ι (ft u), (eC (ft u)).2⟩ : ({z : ℂ | z ≠ 0} : Set ℂ)) = eC (ft u) := rfl
        change p (eC.symm ⟨ι (ft u), _⟩) = f u
        rw [h1, eC.symm_apply_apply]; exact hpft u
      · change p (eC.symm (H (1, fC u))) = p (eC.symm u₀)
        rw [H.apply_one]; rfl
    exact hne ((nullhomotopic_circleMap_iff_deck_eq_one hg hproj hper).mp hnull_f)
  have h0_in_S1 : (0 : ℂ) ∈ jordanInside (sphere (0 : ℂ) 1) := zero_mem_jordanInside_unitSphere
  have hnest : JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1) ∨
      JordanStrictlyEncloses (sphere (0 : ℂ) 1) C_ℂ := by
    rcases hC_ℂ_J.disjoint_trichotomy hS1_J hdisj_CS with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (mem_jordanInside_iff.mp h0_in_S1).1
        (Set.disjoint_left.mp h3 (mem_jordanInside_iff.mp h0_in_C).1)
  let A_ℂ : Set ℂ :=
    if JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1) then jordanAnnulus C_ℂ (sphere (0 : ℂ) 1)
    else jordanAnnulus (sphere (0 : ℂ) 1) C_ℂ
  have hA_ℂ_pos : JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1) →
      A_ℂ = jordanAnnulus C_ℂ (sphere (0 : ℂ) 1) := fun h ↦ by
    dsimp only [A_ℂ]; split_ifs; rfl
  have hA_ℂ_neg : ¬ JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1) →
      A_ℂ = jordanAnnulus (sphere (0 : ℂ) 1) C_ℂ := fun h ↦ by
    dsimp only [A_ℂ]; split_ifs; rfl
  have hA_ℂ_props : IsOpen A_ℂ ∧ IsConnected A_ℂ ∧ IsCompact (closure A_ℂ) ∧
      (0 : ℂ) ∉ closure A_ℂ ∧ frontier A_ℂ = C_ℂ ∪ sphere (0 : ℂ) 1 := by
    by_cases hCS : JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1)
    · rw [hA_ℂ_pos hCS]
      refine ⟨hC_ℂ_J.isOpen_jordanAnnulus hS1_J, hCS.isConnected_jordanAnnulus hC_ℂ_J hS1_J,
        ?_, ?_, ?_⟩
      · rw [hCS.closure_jordanAnnulus hC_ℂ_J hS1_J]
        exact hS1_J.isCompact_filledHull.diff hC_ℂ_J.isOpen_jordanInside
      · rw [hCS.closure_jordanAnnulus hC_ℂ_J hS1_J]; exact fun h ↦ h.2 h0_in_C
      · exact hCS.frontier_jordanAnnulus hC_ℂ_J hS1_J
    · have hSC : JordanStrictlyEncloses (sphere (0 : ℂ) 1) C_ℂ := hnest.resolve_left hCS
      rw [hA_ℂ_neg hCS]
      refine ⟨hS1_J.isOpen_jordanAnnulus hC_ℂ_J, hSC.isConnected_jordanAnnulus hS1_J hC_ℂ_J,
        ?_, ?_, ?_⟩
      · rw [hSC.closure_jordanAnnulus hS1_J hC_ℂ_J]
        exact hC_ℂ_J.isCompact_filledHull.diff hS1_J.isOpen_jordanInside
      · rw [hSC.closure_jordanAnnulus hS1_J hC_ℂ_J]; exact fun h ↦ h.2 h0_in_S1
      · rw [hSC.frontier_jordanAnnulus hS1_J hC_ℂ_J, Set.union_comm]
  obtain ⟨hAℂ_open, hAℂ_conn, hAℂ_cl_comp, h0_not_cl, hAℂ_fr⟩ := hA_ℂ_props
  let Ã : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := ι ⁻¹' A_ℂ
  have hÃ_img : ι '' Ã = A_ℂ := by
    ext z; simp only [Set.mem_image, Set.mem_preimage, Ã]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hz
      have hz0 : z ≠ 0 := fun h ↦ h0_not_cl (h ▸ subset_closure hz)
      exact ⟨eC.symm ⟨z, hz0⟩, by change (eC (eC.symm ⟨z, hz0⟩) : ℂ) ∈ A_ℂ; simpa using hz,
        by change (eC (eC.symm ⟨z, hz0⟩) : ℂ) = z; simp⟩
  have hι_openEmb : Topology.IsOpenEmbedding ι :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp eC.isOpenEmbedding
  have hÃ_open : IsOpen Ã := hAℂ_open.preimage hι_cont
  have hÃ_cl : closure Ã = ι ⁻¹' closure A_ℂ := by
    ext a; constructor
    · intro ha; exact hι_cont.closure_preimage_subset A_ℂ ha
    · intro ha
      rw [_root_.mem_closure_iff]
      intro W hW haW
      have hιW_open : IsOpen (ι '' W) := hι_openEmb.isOpenMap W hW
      obtain ⟨z, ⟨b, hbW, rfl⟩, hzA⟩ :=
        _root_.mem_closure_iff.mp ha (ι '' W) hιW_open ⟨a, haW, rfl⟩
      exact ⟨b, hbW, hzA⟩
  have hÃ_cl_comp : IsCompact (closure Ã) := by
    have hsub : closure A_ℂ ⊆ {z : ℂ | z ≠ 0} := fun z hz hz0 ↦ h0_not_cl (hz0 ▸ hz)
    have hpre : (Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ⁻¹' closure A_ℂ =
        eC '' closure Ã := by
      ext ⟨z, hz0⟩; simp only [Set.mem_preimage, Set.mem_image, hÃ_cl]
      refine ⟨fun hz ↦ ⟨eC.symm ⟨z, hz0⟩,
          (by change (eC (eC.symm ⟨z, hz0⟩) : ℂ) ∈ closure A_ℂ; simpa using hz),
          eC.apply_symm_apply _⟩, fun ⟨a, ha, haeq⟩ ↦ ?_⟩
      have hza : z = ι a := (congrArg Subtype.val haeq).symm
      rwa [hza]
    have hcomp1 : IsCompact ((Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ⁻¹' closure A_ℂ) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ''
          ((Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ⁻¹' closure A_ℂ) = closure A_ℂ := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hsub hz, hz⟩⟩
      rwa [himg]
    have hcomp2 : IsCompact (eC.symm '' (eC '' closure Ã)) :=
      (hpre ▸ hcomp1).image eC.symm.continuous
    rw [Set.image_image] at hcomp2
    simpa [Homeomorph.symm_apply_apply] using hcomp2
  have hÃ_conn : IsConnected Ã := by
    have hpre : eC.symm '' ((Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ⁻¹' A_ℂ) = Ã := by
      ext a; simp only [Set.mem_image, Set.mem_preimage, Ã]
      constructor
      · rintro ⟨⟨z, hz0⟩, hzA, rfl⟩
        change (eC (eC.symm ⟨z, hz0⟩) : ℂ) ∈ A_ℂ; simpa using hzA
      · intro ha; exact ⟨eC a, ha, eC.symm_apply_apply a⟩
    rw [← hpre]
    refine IsConnected.image ?_ _ eC.symm.continuous.continuousOn
    have hsub : A_ℂ ⊆ {z : ℂ | z ≠ 0} := fun z hz hz0 ↦ h0_not_cl (hz0 ▸ subset_closure hz)
    have hne : ((Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) ⁻¹' A_ℂ).Nonempty := by
      obtain ⟨z, hz⟩ := hAℂ_conn.nonempty
      exact ⟨⟨z, hsub hz⟩, hz⟩
    refine ⟨hne, fun U V hU hV hcov hU_ne hV_ne ↦ ?_⟩
    have hval_open : IsOpenMap (Subtype.val : ({z : ℂ | z ≠ 0} : Set ℂ) → ℂ) :=
      (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap
    have hcov' : A_ℂ ⊆ Subtype.val '' U ∪ Subtype.val '' V := fun z hz ↦ by
      rcases hcov (a := ⟨z, hsub hz⟩) hz with h1 | h2
      · exact Or.inl ⟨⟨z, hsub hz⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨z, hsub hz⟩, h2, rfl⟩
    obtain ⟨w, hwA, hwU⟩ := hU_ne
    obtain ⟨v, hvA, hvV⟩ := hV_ne
    obtain ⟨z, hzA, ⟨⟨z', hz'0⟩, hz'U, rfl⟩, ⟨⟨z'', hz''0⟩, hz''V, hz''eq⟩⟩ :=
      hAℂ_conn.isPreconnected (Subtype.val '' U) (Subtype.val '' V) (hval_open U hU)
        (hval_open V hV) hcov' ⟨w.1, hwA, ⟨w, hwU, rfl⟩⟩ ⟨v.1, hvA, ⟨v, hvV, rfl⟩⟩
    have hzz : (⟨z', hz'0⟩ : ({z : ℂ | z ≠ 0} : Set ℂ)) = ⟨z'', hz''0⟩ := Subtype.ext hz''eq.symm
    exact ⟨⟨z', hz'0⟩, hzA, hz'U, hzz ▸ hz''V⟩
  have hÃ_fr : frontier Ã = C_tilde ∪ (q '' hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) := by
    rw [frontier, hÃ_cl, hÃ_open.interior_eq]
    ext a
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_union, Ã]
    have hfr_iff : ι a ∈ closure A_ℂ ∧ ι a ∉ A_ℂ ↔ ι a ∈ C_ℂ ∪ sphere (0 : ℂ) 1 := by
      rw [← hAℂ_fr, frontier, hAℂ_open.interior_eq]; rfl
    rw [hfr_iff, Set.mem_union, ← hι_ax]
    exact ⟨fun h ↦ h.elim (fun ⟨b, hb, hba⟩ ↦ Or.inl (hι_inj hba ▸ hb))
      (fun ⟨b, hb, hba⟩ ↦ Or.inr (hι_inj hba ▸ hb)),
      fun h ↦ h.elim (fun ha ↦ Or.inl ⟨a, ha, rfl⟩) (fun ha ↦ Or.inr ⟨a, ha, rfl⟩)⟩
  have hR_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ closure Ã, |(e a).2| ≤ R := by
    obtain ⟨a₀, ha₀, hmax⟩ := (hÃ_cl_comp.image e.continuous).exists_isMaxOn
      ((hÃ_conn.nonempty.mono subset_closure).image e)
      (continuous_abs.comp continuous_snd).continuousOn
    exact ⟨max 0 |a₀.2|, le_max_left _ _, fun a ha ↦
      (hmax ⟨a, ha, rfl⟩).trans (le_max_right _ _)⟩
  obtain ⟨R, hR0, hR_bdd⟩ := hR_bdd
  -- Lift `Ã` to `ℍ` and prove every non-`⟨γ⟩` translate of `L_c ∪ L₀` is disjoint from `Ã_H`.
  set L₀ : Set ℍ := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L_c : Set ℍ := Set.range c
  set Ã_H : Set ℍ := q ⁻¹' Ã
  have hq_open : IsOpenMap q := fun W hW ↦ by
    change IsOpen (q ⁻¹' (q '' W))
    have hpre : q ⁻¹' (q '' W) =
        ⋃ δ : Subgroup.zpowers (⟨(γ : PSL(2, ℝ)), γ.2⟩ : hyperbolicSurfaceGroup g hg),
          (δ : hyperbolicSurfaceGroup g hg) • W := by
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_smul_set]
      constructor
      · rintro ⟨w, hw, hwz⟩
        obtain ⟨δ, hδ⟩ := Quotient.exact hwz
        refine ⟨δ⁻¹, w, hw, ?_⟩
        have hδ' : (δ : hyperbolicSurfaceGroup g hg) • z = w := hδ
        change ((δ⁻¹ : Subgroup.zpowers (⟨(γ : PSL(2, ℝ)), γ.2⟩ :
          hyperbolicSurfaceGroup g hg)) : hyperbolicSurfaceGroup g hg) • w = z
        rw [Subgroup.coe_inv, ← hδ', inv_smul_smul]
      · rintro ⟨δ, w, hw, rfl⟩
        refine ⟨w, hw, Quotient.sound ⟨δ⁻¹, ?_⟩⟩
        change ((δ⁻¹ : Subgroup.zpowers (⟨(γ : PSL(2, ℝ)), γ.2⟩ :
          hyperbolicSurfaceGroup g hg)) : hyperbolicSurfaceGroup g hg) •
            ((δ : hyperbolicSurfaceGroup g hg) • w) = w
        rw [Subgroup.coe_inv, inv_smul_smul]
    rw [hpre]
    exact isOpen_iUnion fun δ ↦ hW.smul (δ : hyperbolicSurfaceGroup g hg)
  have hÃH_open : IsOpen Ã_H := hÃ_open.preimage hq_cont
  have hÃH_cl : closure Ã_H = q ⁻¹' closure Ã := by
    ext z; constructor
    · intro hz; exact hq_cont.closure_preimage_subset Ã hz
    · intro hz
      rw [_root_.mem_closure_iff]
      intro W hW hzW
      obtain ⟨_, ⟨w, hwW, rfl⟩, hwÃ⟩ :=
        _root_.mem_closure_iff.mp hz (q '' W) (hq_open W hW) ⟨z, hzW, rfl⟩
      exact ⟨w, hwW, hwÃ⟩
  have hq_pre_C : q ⁻¹' C_tilde = L_c := by
    ext z; simp only [Set.mem_preimage, C_tilde, Set.mem_range, L_c]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set t := θ / (2 * Real.pi)
      have hθ : θ = 2 * Real.pi * t := by dsimp [t]; field_simp [h2pi]
      rw [hθ] at hu; dsimp only [ft] at hu; rw [descendPeriodicCircle_apply_exp] at hu
      obtain ⟨⟨δ, hδ⟩, hδeq⟩ := Quotient.exact hu
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hδ
      have hδeq' : (γ ^ (-n)) • c t = z := by
        have h1 : (γ ^ n) • z = c t := by rw [hn]; exact hδeq
        rw [← h1, ← mul_smul, zpow_neg, inv_mul_cancel, one_smul]
      exact ⟨t + (-n : ℤ), by rw [eq_zpow_smul_of_add_one hper (-n) t]; exact hδeq'⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), by
        dsimp only [ft]; rw [descendPeriodicCircle_apply_exp]⟩
  have hq_pre_L₀ : q ⁻¹' (q '' L₀) = L₀ := by
    ext z; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨⟨δ, hδ⟩, hδeq⟩ := Quotient.exact hwz
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hδ
      have hδeq' : ((γ : PSL(2, ℝ)) ^ (-n)) • w = z := by
        have h1 : (γ ^ n) • z = w := by rw [hn]; exact hδeq
        have h2 : (γ ^ (-n)) • w = z := by
          rw [← h1, ← mul_smul, zpow_neg, inv_mul_cancel, one_smul]
        simpa [Subgroup.smul_def] using h2
      rw [← hδeq']
      have hinv := zpow_smul_hyperbolicAxis hg γ.2 hne (-n)
      dsimp only [L₀]; rw [← hinv]; exact ⟨w, hw, rfl⟩
    · intro hz; exact ⟨z, hz, rfl⟩
  have hÃH_fr : frontier Ã_H = L_c ∪ L₀ := by
    rw [frontier, hÃH_cl, hÃH_open.interior_eq]
    have : q ⁻¹' closure Ã \ q ⁻¹' Ã = q ⁻¹' frontier Ã := by
      rw [frontier, hÃ_open.interior_eq]; rfl
    rw [this, hÃ_fr, Set.preimage_union, hq_pre_C, hq_pre_L₀]
  have hdist_ÃH : ∀ z ∈ closure Ã_H,
      ∃ t : ℝ, dist z (geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) t) ≤ R :=
    fun z hz ↦ ⟨Real.log ((hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)⁻¹ • z).im,
      (dist_geodesicLine_le_of_annularCoverHomeo hg γ.2 hne z).trans
        (hR_bdd (q z) (by rw [hÃH_cl] at hz; exact hz))⟩
  have hdisj_fr_smul : ∀ δ : hyperbolicSurfaceGroup g hg,
      (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) →
      Disjoint ((δ : PSL(2, ℝ)) • (L_c ∪ L₀)) (L_c ∪ L₀) := by
    intro δ hδ_not
    rw [Set.smul_set_union, Set.disjoint_union_left, Set.disjoint_union_right,
      Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
      exact hδ_not (mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper
        (Set.nonempty_iff_ne_empty.mpr hne_i))
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hz0
      have hf_m : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • c t) ∈ Set.range f := by
        rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul, hproj t]; exact ⟨_, rfl⟩
      have hG_m : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • c t) ∈ G := by
        dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨_, hz0, rfl⟩
      exact Set.disjoint_left.mp hdisj_fG hf_m hG_m
    · rw [Set.disjoint_left]; rintro _ ⟨w, hw0, rfl⟩ ⟨t, ht⟩
      have hf_m : hyperbolicSurfaceProj g hg (c t) ∈ Set.range f := by
        rw [hproj t]; exact ⟨_, rfl⟩
      have hG_m : hyperbolicSurfaceProj g hg (c t) ∈ G := by
        have hproj_eq : hyperbolicSurfaceProj g hg (c t) =
            hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • w) := congrArg _ ht
        rw [hproj_eq, ← Subgroup.smul_def, hyperbolicSurfaceProj_smul]
        dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨w, hw0, rfl⟩
      exact Set.disjoint_left.mp hdisj_fG hf_m hG_m
    · rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
      exact hδ_not (mem_zpowers_of_smul_axis_inter_nonempty hg γ.2 hne hprim hdisj_ax δ.2
        (Set.nonempty_iff_ne_empty.mpr hne_i))
  have hdisj_L₀_ÃH : ∀ δ : hyperbolicSurfaceGroup g hg,
      (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) →
      Disjoint ((δ : PSL(2, ℝ)) • L₀) Ã_H := by
    intro δ hδ_not
    rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
    have hconn : IsConnected ((δ : PSL(2, ℝ)) • L₀) := by
      have hL₀_conn : IsConnected L₀ :=
        isConnected_range (isometry_geodesicLine _).continuous
      exact hL₀_conn.image _ (continuous_const_smul _).continuousOn
    have hsub : (δ : PSL(2, ℝ)) • L₀ ⊆ Ã_H :=
      subset_open_of_isConnected_disjoint_frontier hÃH_open hconn
        (hÃH_fr ▸ (hdisj_fr_smul δ hδ_not).mono_left
          (Set.smul_set_mono Set.subset_union_right))
        (Set.nonempty_iff_ne_empty.mpr hne_i)
    set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
    have hsmul_eq : (δ : PSL(2, ℝ)) • L₀ = Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) := by
      rw [show L₀ = Set.range (geodesicLine h) from hyperbolicAxis_def g hg (γ : PSL(2, ℝ)) γ.2 hne]
      ext z; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hreq : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) = Set.range (geodesicLine h) :=
      range_geodesicLine_eq_of_bounded_dist hR0 fun s ↦
        hdist_ÃH _ (subset_closure (hsub (hsmul_eq ▸ ⟨s, rfl⟩)))
    have hax_eq : (δ : PSL(2, ℝ)) • L₀ = L₀ := by
      rw [hsmul_eq, hreq]; exact (hyperbolicAxis_def g hg (γ : PSL(2, ℝ)) γ.2 hne).symm
    have hL₀_ne : L₀.Nonempty := ⟨geodesicLine h 0, 0, rfl⟩
    exact hδ_not (mem_zpowers_of_smul_axis_inter_nonempty hg γ.2 hne hprim hdisj_ax δ.2
      (by rw [hax_eq, Set.inter_self]; exact hL₀_ne))
  have hdisj_Lc_ÃH : ∀ δ : hyperbolicSurfaceGroup g hg,
      (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) →
      Disjoint ((δ : PSL(2, ℝ)) • L_c) Ã_H := by
    intro δ hδ_not
    rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_i
    have hconn : IsConnected ((δ : PSL(2, ℝ)) • L_c) :=
      (isConnected_range c.continuous).image _ (continuous_const_smul _).continuousOn
    have hsub : (δ : PSL(2, ℝ)) • L_c ⊆ Ã_H :=
      subset_open_of_isConnected_disjoint_frontier hÃH_open hconn
        (hÃH_fr ▸ (hdisj_fr_smul δ hδ_not).mono_left
          (Set.smul_set_mono Set.subset_union_left))
        (Set.nonempty_iff_ne_empty.mpr hne_i)
    obtain ⟨M, hM0, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
    set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
    set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
    have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
    have hreq : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) = Set.range (geodesicLine h) := by
      refine range_geodesicLine_eq_of_bounded_dist (add_nonneg hM0 hR0) fun s ↦ ?_
      have hs : (s / ℓ) * ℓ = s := div_mul_cancel₀ s hℓ.ne'
      have h1 : dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) ((δ : PSL(2, ℝ)) • c (s / ℓ)) ≤ M := by
        rw [← smul_geodesicLine, dist_smul, dist_comm]
        simpa [hs] using hM (s / ℓ)
      obtain ⟨t, ht⟩ := hdist_ÃH ((δ : PSL(2, ℝ)) • c (s / ℓ))
        (subset_closure (hsub ⟨c (s / ℓ), ⟨s / ℓ, rfl⟩, rfl⟩))
      exact ⟨t, (dist_triangle _ _ _).trans (add_le_add h1 ht)⟩
    have hax_eq : (δ : PSL(2, ℝ)) • L₀ = L₀ := by
      have hsmul_eq : (δ : PSL(2, ℝ)) • L₀ = Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) := by
        rw [show L₀ = Set.range (geodesicLine h) from
          hyperbolicAxis_def g hg (γ : PSL(2, ℝ)) γ.2 hne]
        ext z; simp only [Set.mem_smul_set, Set.mem_range]
        exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩,
          fun ⟨t, ht⟩ ↦ ⟨geodesicLine h t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
      rw [hsmul_eq, hreq]; exact (hyperbolicAxis_def g hg (γ : PSL(2, ℝ)) γ.2 hne).symm
    exact hδ_not (mem_zpowers_of_smul_axis_inter_nonempty hg γ.2 hne hprim hdisj_ax δ.2
      (by rw [hax_eq, Set.inter_self]; exact ⟨geodesicLine h 0, 0, rfl⟩))
  -- Deduce `Disjoint (p '' Ã) (G ∪ Set.range f)` and `Set.InjOn p Ã`.
  let A : Set (HyperbolicSurface g hg) := p '' Ã
  have hA_disj : Disjoint A (G ∪ Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, haÃ, rfl⟩ hx
    obtain ⟨z, rfl⟩ := Quotient.exists_rep a
    have hzÃ : z ∈ Ã_H := haÃ
    have hpz : p (Quotient.mk _ z) = hyperbolicSurfaceProj g hg z := rfl
    have hw_ex : ∃ w ∈ L_c ∪ L₀, hyperbolicSurfaceProj g hg w = hyperbolicSurfaceProj g hg z := by
      rcases hx with hG | hf
      · dsimp only [G] at hG
        rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hG
        obtain ⟨w, hw, hwz⟩ := hG
        exact ⟨w, Or.inr hw, hwz⟩
      · obtain ⟨u, hu⟩ := hf
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        set t := θ / (2 * Real.pi)
        have hθ : θ = 2 * Real.pi * t := by dsimp [t]; field_simp [h2pi]
        exact ⟨c t, Or.inl ⟨t, rfl⟩, by rw [hproj t, ← hθ, hu]; exact hpz⟩
    obtain ⟨w, hw, hweq⟩ := hw_ex
    obtain ⟨δ, hδeq⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hweq.symm
    by_cases hδz : (δ : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ : PSL(2, ℝ))
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hδz
      have hz_fr : z ∈ L_c ∪ L₀ := by
        have hδw : ((γ : PSL(2, ℝ)) ^ n) • w = z := by rw [hn]; exact hδeq
        rw [← hδw]
        rcases hw with ⟨t, rfl⟩ | hw0
        · exact Or.inl ⟨t + n, by rw [eq_zpow_smul_of_add_one hper n t]; rfl⟩
        · right; dsimp only [L₀]
          rw [← zpow_smul_hyperbolicAxis hg γ.2 hne n]; exact ⟨w, hw0, rfl⟩
      have : z ∈ frontier Ã_H := hÃH_fr ▸ hz_fr
      exact this.2 (hÃH_open.interior_eq.symm ▸ hzÃ)
    · have hz_in : z ∈ (δ : PSL(2, ℝ)) • (L_c ∪ L₀) := ⟨w, hw, hδeq⟩
      rw [Set.smul_set_union] at hz_in
      rcases hz_in with h1 | h2
      · exact Set.disjoint_left.mp (hdisj_Lc_ÃH δ hδz) h1 hzÃ
      · exact Set.disjoint_left.mp (hdisj_L₀_ÃH δ hδz) h2 hzÃ
  have hÃ_inj : Set.InjOn p Ã := by
    intro a₁ ha₁ a₂ ha₂ hp12
    by_contra hne12
    obtain ⟨z₁, rfl⟩ := Quotient.exists_rep a₁
    obtain ⟨z₂, rfl⟩ := Quotient.exists_rep a₂
    obtain ⟨δ, hδeq⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₂ z₁).mp hp12.symm
    have hδ_not : (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) := fun hmem ↦ by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
      apply hne12
      refine Quotient.sound ?_
      refine ⟨⟨γ ^ (-n), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) (-n)⟩, ?_⟩
      change ((γ : PSL(2, ℝ)) ^ (-n)) • z₂ = z₁
      have h1 : ((γ : PSL(2, ℝ)) ^ n) • z₁ = z₂ := by rw [hn]; exact hδeq
      rw [← h1, ← mul_smul, zpow_neg, inv_mul_cancel, one_smul]
    have hδinv_not : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ∉
        Subgroup.zpowers (γ : PSL(2, ℝ)) := fun hmem ↦
      hδ_not (by simpa using Subgroup.inv_mem _ hmem)
    let W : Set ℍ := connectedComponentIn Ã_H z₁
    have hW_open : IsOpen W := hÃH_open.connectedComponentIn
    have hW_conn : IsConnected W :=
      ⟨⟨z₁, mem_connectedComponentIn ha₁⟩, isPreconnected_connectedComponentIn⟩
    have hW_sub : W ⊆ Ã_H := connectedComponentIn_subset Ã_H z₁
    have hW_fr_sub : frontier W ⊆ frontier Ã_H := by
      intro x ⟨hxcl, hxnint⟩
      have hxclÃ : x ∈ closure Ã_H := closure_mono hW_sub hxcl
      refine ⟨hxclÃ, ?_⟩
      rw [hÃH_open.interior_eq]
      intro hxÃ
      have hVx_open : IsOpen (connectedComponentIn Ã_H x) := hÃH_open.connectedComponentIn
      obtain ⟨y, hyVx, hyW⟩ :=
        _root_.mem_closure_iff.mp hxcl _ hVx_open (mem_connectedComponentIn hxÃ)
      have heq : connectedComponentIn Ã_H x = W :=
        (connectedComponentIn_eq hyVx).trans (connectedComponentIn_eq (x := z₁) hyW).symm
      exact hxnint (hW_open.interior_eq.symm ▸ (heq ▸ mem_connectedComponentIn hxÃ))
    have hW_fr_ne : (frontier W).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hW_closed : IsClosed W := isClosed_of_closure_subset fun x hx ↦ by
        by_contra hxW
        exact Set.notMem_empty x (hempty ▸ ⟨hx, by rwa [hW_open.interior_eq]⟩)
      have hclopen : IsClopen W := ⟨hW_closed, hW_open⟩
      have hW_univ : W = Set.univ := hclopen.eq_univ ⟨z₁, mem_connectedComponentIn ha₁⟩
      have hz0 : geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) 0 ∈ Ã_H :=
        hW_sub (hW_univ ▸ trivial)
      have hfr0 : geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) 0 ∈
          frontier Ã_H := hÃH_fr ▸ Or.inr ⟨0, rfl⟩
      exact hfr0.2 (hÃH_open.interior_eq.symm ▸ hz0)
    have hδW_disj : Disjoint ((δ : PSL(2, ℝ)) • W) (frontier Ã_H) := by
      rw [Set.disjoint_left, hÃH_fr]
      rintro _ ⟨w, hwW, rfl⟩ hmem
      have hw_in : w ∈ ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • (L_c ∪ L₀) :=
        ⟨(δ : PSL(2, ℝ)) • w, hmem, by change (δ : PSL(2, ℝ))⁻¹ • ((δ : PSL(2, ℝ)) • w) = w; simp⟩
      rw [Set.smul_set_union] at hw_in
      rcases hw_in with h1 | h2
      · exact Set.disjoint_left.mp (hdisj_Lc_ÃH δ⁻¹ hδinv_not) h1 (hW_sub hwW)
      · exact Set.disjoint_left.mp (hdisj_L₀_ÃH δ⁻¹ hδinv_not) h2 (hW_sub hwW)
    have hδW_sub : (δ : PSL(2, ℝ)) • W ⊆ Ã_H :=
      subset_open_of_isConnected_disjoint_frontier hÃH_open
        (hW_conn.image _ (continuous_const_smul _).continuousOn) hδW_disj
        ⟨z₂, ⟨z₁, mem_connectedComponentIn ha₁, hδeq⟩, ha₂⟩
    obtain ⟨w, hw_fr⟩ := hW_fr_ne
    have hδw_cl : (δ : PSL(2, ℝ)) • w ∈ closure Ã_H :=
      closure_mono hδW_sub (image_closure_subset_closure_image (continuous_const_smul _)
        ⟨w, hw_fr.1, rfl⟩)
    have hw_LcL0 : w ∈ L_c ∪ L₀ := hÃH_fr ▸ hW_fr_sub hw_fr
    have hδw_mem : (δ : PSL(2, ℝ)) • w ∈ (δ : PSL(2, ℝ)) • (L_c ∪ L₀) := ⟨w, hw_LcL0, rfl⟩
    by_cases hδw_in : (δ : PSL(2, ℝ)) • w ∈ Ã_H
    · rw [Set.smul_set_union] at hδw_mem
      rcases hδw_mem with h1 | h2
      · exact Set.disjoint_left.mp (hdisj_Lc_ÃH δ hδ_not) h1 hδw_in
      · exact Set.disjoint_left.mp (hdisj_L₀_ÃH δ hδ_not) h2 hδw_in
    · have hδw_fr : (δ : PSL(2, ℝ)) • w ∈ L_c ∪ L₀ :=
        hÃH_fr ▸ ⟨hδw_cl, by rwa [hÃH_open.interior_eq]⟩
      exact Set.disjoint_left.mp (hdisj_fr_smul δ hδ_not) hδw_mem hδw_fr
  -- `p` is injective on the ENTIRE compact closure `closure Ã`, hence an open embedding on an open
  -- neighborhood `W ⊇ closure Ã`.
  have hcl_inj : Set.InjOn p (closure Ã) := by
    have hsplit : closure Ã = Ã ∪ (C_tilde ∪ q '' L₀) := by
      rw [← hÃ_fr, frontier, hÃ_open.interior_eq]
      exact (Set.union_sdiff_cancel subset_closure).symm
    have hC_inj : Set.InjOn p C_tilde := by
      rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hp12
      rw [hpft u₁, hpft u₂] at hp12; rw [hf_inj hp12]
    have hL₀_inj : Set.InjOn p (q '' L₀) :=
      injOn_annularCoverProj_axis hg γ.2 hne hprim hdisj_ax
    have hpC : p '' C_tilde = Set.range f := by
      ext x; simp only [Set.mem_image, C_tilde, Set.mem_range]
      exact ⟨fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, by rw [← hu, hpft u]⟩,
        fun ⟨u, hu⟩ ↦ ⟨ft u, ⟨u, rfl⟩, by rw [hpft u, hu]⟩⟩
    have hpL₀ : p '' (q '' L₀) = G := by
      dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hz'⟩ ↦ ⟨z, hz, hz'⟩,
        fun ⟨z, hz, hz'⟩ ↦ ⟨q z, ⟨z, hz, rfl⟩, hz'⟩⟩
    intro a ha b hb hab
    rw [hsplit] at ha hb
    rcases ha with haA | haC | haL <;> rcases hb with hbA | hbC | hbL
    · exact hÃ_inj haA hbA hab
    · exfalso
      have h1 : p b ∈ Set.range f := hpC ▸ ⟨b, hbC, rfl⟩
      exact Set.disjoint_left.mp hA_disj ⟨a, haA, rfl⟩ (Or.inr (hab ▸ h1))
    · exfalso
      have h1 : p b ∈ G := hpL₀ ▸ ⟨b, hbL, rfl⟩
      exact Set.disjoint_left.mp hA_disj ⟨a, haA, rfl⟩ (Or.inl (hab ▸ h1))
    · exfalso
      have h1 : p a ∈ Set.range f := hpC ▸ ⟨a, haC, rfl⟩
      exact Set.disjoint_left.mp hA_disj ⟨b, hbA, rfl⟩ (Or.inr (hab.symm ▸ h1))
    · exact hC_inj haC hbC hab
    · exfalso
      have h1 : p a ∈ Set.range f := hpC ▸ ⟨a, haC, rfl⟩
      have h2 : p b ∈ G := hpL₀ ▸ ⟨b, hbL, rfl⟩
      exact Set.disjoint_left.mp hdisj_fG h1 (hab ▸ h2)
    · exfalso
      have h1 : p a ∈ G := hpL₀ ▸ ⟨a, haL, rfl⟩
      exact Set.disjoint_left.mp hA_disj ⟨b, hbA, rfl⟩ (Or.inl (hab.symm ▸ h1))
    · exfalso
      have h1 : p b ∈ Set.range f := hpC ▸ ⟨b, hbC, rfl⟩
      have h2 : p a ∈ G := hpL₀ ▸ ⟨a, haL, rfl⟩
      exact Set.disjoint_left.mp hdisj_fG (hab ▸ h1) h2
    · exact hL₀_inj haL hbL hab
  -- Transport `p` to `ℂ \ {0}` and extend injectivity to an open `U_ℂ ⊆ ℂ \ {0}` containing
  -- `closure A_ℂ`.
  have hA_open : IsOpen A := (isCoveringMap_annularCoverProj hg γ.2 hne).isOpenMap Ã hÃ_open
  have hA_conn : IsConnected A :=
    hÃ_conn.image p (isCoveringMap_annularCoverProj hg γ.2 hne).continuous.continuousOn
  have hA_cl : closure A = p '' closure Ã := by
    apply subset_antisymm
    · have hp_cont := (isCoveringMap_annularCoverProj hg γ.2 hne).continuous
      exact (hÃ_cl_comp.image hp_cont).isClosed.closure_subset_iff.mpr
        (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image
        (isCoveringMap_annularCoverProj hg γ.2 hne).continuous
  have hA_fr : frontier A = G ∪ Set.range f := by
    have hp_fr : p '' frontier Ã = G ∪ Set.range f := by
      rw [hÃ_fr, Set.image_union, Set.union_comm]
      congr 1
      · dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
        ext x; simp only [Set.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hz'⟩ ↦ ⟨z, hz, hz'⟩,
          fun ⟨z, hz, hz'⟩ ↦ ⟨q z, ⟨z, hz, rfl⟩, hz'⟩⟩
      · ext x; simp only [Set.mem_image, C_tilde, Set.mem_range]
        exact ⟨fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, by rw [← hu, hpft u]⟩,
          fun ⟨u, hu⟩ ↦ ⟨ft u, ⟨u, rfl⟩, by rw [hpft u, hu]⟩⟩
    rw [frontier, hA_cl, hA_open.interior_eq]
    apply subset_antisymm
    · rintro x ⟨⟨a, ha_cl, rfl⟩, hxA⟩
      have ha_fr : a ∈ frontier Ã := ⟨ha_cl, by
        rw [hÃ_open.interior_eq]; exact fun haÃ ↦ hxA ⟨a, haÃ, rfl⟩⟩
      exact hp_fr ▸ ⟨a, ha_fr, rfl⟩
    · intro x hx
      refine ⟨?_, fun hxA ↦ Set.disjoint_left.mp hA_disj hxA hx⟩
      rw [← hp_fr] at hx
      obtain ⟨a, ha_fr, rfl⟩ := hx
      exact ⟨a, ha_fr.1, rfl⟩
  -- Build open neighborhood `U_ℂ ⊆ ℂ \ {0}` of `closure A_ℂ` on which `p_ℂ := p ∘ eC.symm` is
  -- an open embedding.
  have hU_ex : ∃ U_ℂ : Set ℂ, IsOpen U_ℂ ∧ closure A_ℂ ⊆ U_ℂ ∧ (0 : ℂ) ∉ U_ℂ ∧
      ∃ ψ : ℂ → HyperbolicSurface g hg,
        (∀ z : ℂ, (hz : z ≠ 0) → ψ z = p (eC.symm ⟨z, hz⟩)) ∧
        Topology.IsOpenEmbedding (U_ℂ.domRestrict ψ) := by
    let pe : Circle × ℝ → HyperbolicSurface g hg := p ∘ e.symm
    have hpe_lh : IsLocalHomeomorph pe :=
      (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph.comp e.symm.isLocalHomeomorph
    have hecl_inj : Set.InjOn pe (e '' closure Ã) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      dsimp only [pe, Function.comp_apply] at hab
      rw [e.symm_apply_apply, e.symm_apply_apply] at hab
      exact congrArg e (hcl_inj ha hb hab)
    obtain ⟨δ, hδ, hδ_inj, _⟩ :=
      exists_isOpen_injOn_of_isCompact_injOn hpe_lh (hÃ_cl_comp.image e.continuous) hecl_inj
    let U_CR : Set (Circle × ℝ) := Metric.thickening δ (e '' closure Ã)
    let U_ℂ : Set ℂ := cylinderMap '' U_CR
    have hcyl_eq : (fun v : Circle × ℝ ↦ (circleProdRealHomeomorphComplZero v : ℂ)) =
        cylinderMap := funext coe_circleProdRealHomeomorphComplZero
    have hU_ℂ_open : IsOpen U_ℂ := by
      have hopenEmb : Topology.IsOpenEmbedding cylinderMap := by
        rw [← hcyl_eq]
        exact (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
          circleProdRealHomeomorphComplZero.isOpenEmbedding
      exact hopenEmb.isOpenMap _ Metric.isOpen_thickening
    have h0_not_U : (0 : ℂ) ∉ U_ℂ := by
      rintro ⟨v, _, hv0⟩; exact cylinderMap_ne_zero v hv0
    have hcl_sub_U : closure A_ℂ ⊆ U_ℂ := fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h ↦ h0_not_cl (h ▸ hz)
      have ha_cl : eC.symm ⟨z, hz0⟩ ∈ closure Ã := by
        rw [hÃ_cl]; change (eC (eC.symm ⟨z, hz0⟩) : ℂ) ∈ closure A_ℂ; simpa using hz
      refine ⟨e (eC.symm ⟨z, hz0⟩),
        Metric.self_subset_thickening hδ _ ⟨eC.symm ⟨z, hz0⟩, ha_cl, rfl⟩, ?_⟩
      rw [← hι_eq]; change (eC (eC.symm ⟨z, hz0⟩) : ℂ) = z; simp
    let ψ : ℂ → HyperbolicSurface g hg := fun z ↦
      if hz : z = 0 then hyperbolicSurfaceProj g hg (c 0) else p (eC.symm ⟨z, hz⟩)
    have hψ_ne : ∀ z : ℂ, (hz : z ≠ 0) → ψ z = p (eC.symm ⟨z, hz⟩) := fun z hz ↦ by
      dsimp only [ψ]; simp [hz]
    have hψ_emb : Topology.IsOpenEmbedding (U_ℂ.domRestrict ψ) := by
      let fU : U_CR → U_ℂ := fun v ↦ ⟨cylinderMap v.1, ⟨v.1, v.2, rfl⟩⟩
      let eU : U_CR ≃ₜ U_ℂ :=
        { toFun := fU
          invFun := fun z ↦ ⟨circleProdRealHomeomorphComplZero.symm
            ⟨z.1, fun h ↦ h0_not_U (h ▸ z.2)⟩, by
            obtain ⟨v, hv, hvz⟩ := z.2
            have heq : circleProdRealHomeomorphComplZero.symm ⟨z.1, fun h ↦ h0_not_U (h ▸ z.2)⟩ =
                v := by
              apply circleProdRealHomeomorphComplZero.injective
              rw [circleProdRealHomeomorphComplZero.apply_symm_apply]
              exact Subtype.ext (by rw [coe_circleProdRealHomeomorphComplZero]; exact hvz.symm)
            rwa [heq]⟩
          left_inv := fun v ↦ Subtype.ext <| by
            dsimp only
            apply circleProdRealHomeomorphComplZero.injective
            rw [circleProdRealHomeomorphComplZero.apply_symm_apply]
            exact Subtype.ext (coe_circleProdRealHomeomorphComplZero v.1).symm
          right_inv := fun z ↦ Subtype.ext <| by
            dsimp only [fU]
            rw [← coe_circleProdRealHomeomorphComplZero,
              circleProdRealHomeomorphComplZero.apply_symm_apply]
          continuous_toFun := by
            have hcont : Continuous (fun v : U_CR ↦ cylinderMap v.1) := by
              rw [← hcyl_eq]
              exact (continuous_subtype_val.comp circleProdRealHomeomorphComplZero.continuous).comp
                continuous_subtype_val
            exact hcont.subtype_mk _
          continuous_invFun := by
            have hsub : Continuous (fun z : U_ℂ ↦
                (⟨z.1, fun h ↦ h0_not_U (h ▸ z.2)⟩ : ({z : ℂ | z ≠ 0} : Set ℂ))) :=
              continuous_subtype_val.subtype_mk _
            exact (circleProdRealHomeomorphComplZero.symm.continuous.comp hsub).subtype_mk _ }
      have hcomp : U_ℂ.domRestrict ψ ∘ eU = U_CR.domRestrict pe := by
        ext ⟨v, hv⟩
        change ψ (cylinderMap v) = p (e.symm v)
        rw [hψ_ne _ (cylinderMap_ne_zero v)]
        congr 1; apply eC.injective
        rw [eC.apply_symm_apply]
        exact Subtype.ext (by
          change cylinderMap v = (circleProdRealHomeomorphComplZero (e (e.symm v)) : ℂ)
          rw [e.apply_symm_apply, coe_circleProdRealHomeomorphComplZero])
      have hCR_emb : Topology.IsOpenEmbedding (U_CR.domRestrict pe) :=
        isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn hpe_lh Metric.isOpen_thickening hδ_inj
      have heq2 : U_ℂ.domRestrict ψ = U_CR.domRestrict pe ∘ eU.symm := by
        ext z; have := congrFun hcomp (eU.symm z)
        simpa [Function.comp_apply, eU.apply_symm_apply] using this
      rw [heq2]
      exact hCR_emb.comp eU.symm.isOpenEmbedding
    exact ⟨U_ℂ, hU_ℂ_open, hcl_sub_U, h0_not_U, ψ, hψ_ne, hψ_emb⟩
  obtain ⟨U_ℂ, hU_ℂ_open, hcl_sub_U, h0_not_U, ψ, hψ_ne, hψ_emb⟩ := hU_ex
  have hψ_ι : ∀ a : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne, ψ (ι a) = p a := fun a ↦ by
    rw [hψ_ne (ι a) (eC a).2]
    have : (⟨ι a, (eC a).2⟩ : ({z : ℂ | z ≠ 0} : Set ℂ)) = eC a := rfl
    rw [this, eC.symm_apply_apply]
  have hψ_C : ψ '' C_ℂ = Set.range f := by
    ext x; simp only [Set.mem_image, C_ℂ, C_tilde, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, (hψ_ι (ft u)).trans (hpft u) |>.symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨ι (ft u), ⟨ft u, ⟨u, rfl⟩, rfl⟩, (hψ_ι (ft u)).trans (hpft u)⟩
  have hψ_S1 : ψ '' sphere (0 : ℂ) 1 = G := by
    dsimp only [G]; rw [← hι_ax, Set.image_image, closedGeodesicSet_eq_image_hyperbolicAxis]
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩; exact ⟨z, hz, by rwa [hψ_ι] at hx⟩
    · rintro ⟨z, hz, hx⟩; exact ⟨q z, ⟨z, hz, rfl⟩, by rwa [hψ_ι]⟩
  have hψ_A : ψ '' A_ℂ = A := by
    rw [← hÃ_img, Set.image_image]
    ext x; simp only [Set.mem_image, A]
    constructor
    · rintro ⟨a, ha, hx⟩; exact ⟨a, ha, by rwa [hψ_ι] at hx⟩
    · rintro ⟨a, ha, hx⟩; exact ⟨a, ha, by rwa [hψ_ι]⟩
  refine ⟨A, hA_open, hA_conn, hA_disj, hA_fr, ?_, ?_, ?_⟩
  · -- Disjointness from any other closed geodesic `H ≠ G` disjoint from `G ∪ Set.range f`.
    intro γ' hγ' hne' hne_G hdisj_H
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_i
    obtain ⟨x, ⟨a, haÃ, rfl⟩, hxH⟩ := Set.nonempty_iff_ne_empty.mpr hne_i
    obtain ⟨z, rfl⟩ := Quotient.exists_rep a
    have hpz : p (Quotient.mk _ z) = hyperbolicSurfaceProj g hg z := rfl
    rw [hpz, closedGeodesicSet_eq_image_hyperbolicAxis] at hxH
    obtain ⟨w, hw, hweq⟩ := hxH
    obtain ⟨δ, hδeq⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hweq.symm
    set h' := hyperbolicAxisFrame g hg γ' hγ' hne'
    set L' : Set ℍ := (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ' hγ' hne'
    have hL'_conn : IsConnected L' :=
      (isConnected_range (isometry_geodesicLine h').continuous).image _
        (continuous_const_smul _).continuousOn
    have hL'_disj : Disjoint L' (frontier Ã_H) := by
      rw [Set.disjoint_left, hÃH_fr]
      rintro _ ⟨u, hu, rfl⟩ hmem
      have hH : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • u) ∈
          closedGeodesicSet hg γ' hγ' hne' := by
        rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul,
          closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨u, hu, rfl⟩
      have hGF : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • u) ∈ G ∪ Set.range f := by
        rcases hmem with ⟨t, ht⟩ | hu0
        · exact Or.inr ⟨Circle.exp (2 * Real.pi * t), by rw [← hproj t, ht]⟩
        · dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact Or.inl ⟨_, hu0, rfl⟩
      exact Set.disjoint_left.mp hdisj_H hH hGF
    have hL'_sub : L' ⊆ Ã_H :=
      subset_open_of_isConnected_disjoint_frontier hÃH_open hL'_conn hL'_disj
        ⟨z, ⟨w, hw, hδeq⟩, haÃ⟩
    set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
    have hL'_eq : L' = Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h')) := by
      dsimp only [L']; rw [hyperbolicAxis_def]
      ext u; simp only [Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, hu⟩ ↦ ⟨t, by rw [← hu, smul_geodesicLine]⟩,
        fun ⟨t, ht⟩ ↦ ⟨geodesicLine h' t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩
    have hreq : Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h')) = Set.range (geodesicLine h) :=
      range_geodesicLine_eq_of_bounded_dist hR0 fun s ↦
        hdist_ÃH _ (subset_closure (hL'_sub (hL'_eq ▸ ⟨s, rfl⟩)))
    apply hne_G
    dsimp only [G]
    rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
    have hproj_L' : hyperbolicSurfaceProj g hg '' L' =
        hyperbolicSurfaceProj g hg '' hyperbolicAxis g hg γ' hγ' hne' := by
      ext y; simp only [Set.mem_image, L', Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(δ : PSL(2, ℝ)) • u, ⟨u, hu, rfl⟩,
          by rw [← Subgroup.smul_def, hyperbolicSurfaceProj_smul]⟩
    rw [← hproj_L', hL'_eq, hreq, ← hyperbolicAxis_def]
  · -- Ambient isotopy `Set.range f ~ G`.
    by_cases hCS : JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1)
    · have hAeq : A_ℂ = jordanAnnulus C_ℂ (sphere (0 : ℂ) 1) := hA_ℂ_pos hCS
      obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
        exists_ambientIsotopy_complex_nested_jordan hU_ℂ_open hC_ℂ_J hS1_J hCS (hAeq ▸ hcl_sub_U)
      refine ⟨pushAmbientIsotopyOn hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp, ?_⟩
      have hC_sub_U : C_ℂ ⊆ U_ℂ := fun z hz ↦
        hcl_sub_U (hAeq ▸ (hCS.frontier_jordanAnnulus hC_ℂ_J hS1_J ▸ Or.inl hz :
          z ∈ frontier (jordanAnnulus C_ℂ (sphere 0 1))).1)
      rw [← hψ_C, ← hψ_S1, ← himg]
      ext x; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨Φ.finalHomeomorph z, ⟨z, hz, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact (pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp 1
          (hC_sub_U hz)).symm
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨ψ z, ⟨z, hz, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp 1
          (hC_sub_U hz)
    · have hSC : JordanStrictlyEncloses (sphere (0 : ℂ) 1) C_ℂ := hnest.resolve_left hCS
      have hAeq : A_ℂ = jordanAnnulus (sphere (0 : ℂ) 1) C_ℂ := hA_ℂ_neg hCS
      obtain ⟨K, Φ, hK_comp, hK_sub, hsupp, himg⟩ :=
        exists_ambientIsotopy_complex_nested_jordan hU_ℂ_open hS1_J hC_ℂ_J hSC (hAeq ▸ hcl_sub_U)
      have hS1_sub_U : sphere (0 : ℂ) 1 ⊆ U_ℂ := fun z hz ↦
        hcl_sub_U (hAeq ▸ (hSC.frontier_jordanAnnulus hS1_J hC_ℂ_J ▸ Or.inl hz :
          z ∈ frontier (jordanAnnulus (sphere 0 1) C_ℂ)).1)
      refine IsAmbientlyIsotopicSet.symm
        ⟨pushAmbientIsotopyOn hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp, ?_⟩
      rw [← hψ_C, ← hψ_S1, ← himg]
      ext x; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨Φ.finalHomeomorph z, ⟨z, hz, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact (pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp 1
          (hS1_sub_U hz)).symm
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨ψ z, ⟨z, hz, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_sub Φ hsupp 1
          (hS1_sub_U hz)
  · -- Push-out isotopy clearing `D ∩ (A ∪ Set.range f)` into `V \ (A ∪ Set.range f)`.
    intro V D hV_open hfV hD_comp hD_disjG
    let V_ℂ : Set ℂ := U_ℂ ∩ ψ ⁻¹' V
    have hVℂ_open : IsOpen V_ℂ := by
      have hpre : IsOpen ((U_ℂ.domRestrict ψ) ⁻¹' V) := hV_open.preimage hψ_emb.continuous
      have heq : (Subtype.val : U_ℂ → ℂ) '' ((U_ℂ.domRestrict ψ) ⁻¹' V) = V_ℂ := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, V_ℂ, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [← heq]; exact hU_ℂ_open.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
    have hCℂ_sub_U : C_ℂ ⊆ U_ℂ := fun z hz ↦
      hcl_sub_U (hAℂ_fr ▸ Or.inl hz : z ∈ frontier A_ℂ).1
    have hCℂ_sub_V : C_ℂ ⊆ V_ℂ := fun z hz ↦ ⟨hCℂ_sub_U hz, hfV (hψ_C ▸ ⟨z, hz, rfl⟩)⟩
    let D_ℂ : Set ℂ := closure A_ℂ ∩ ψ ⁻¹' D
    have hDℂ_comp : IsCompact D_ℂ := by
      have hD_cl : IsClosed D := hD_comp.isClosed
      have hclosed_in : IsClosed D_ℂ := by
        rw [← isOpen_compl_iff]
        have hcompl_eq : D_ℂᶜ = (closure A_ℂ)ᶜ ∪ (Subtype.val : U_ℂ → ℂ) ''
            ((U_ℂ.domRestrict ψ) ⁻¹' Dᶜ) := by
          ext z; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_preimage,
            Subtype.exists, exists_and_right, exists_eq_right, D_ℂ, Set.mem_inter_iff, not_and]
          constructor
          · intro h
            by_cases hcl : z ∈ closure A_ℂ
            · exact Or.inr ⟨hcl_sub_U hcl, h hcl⟩
            · exact Or.inl hcl
          · rintro (h | ⟨_, h⟩) hcl
            · exact (h hcl).elim
            · exact h
        rw [hcompl_eq]
        exact isClosed_closure.isOpen_compl.union
          (hU_ℂ_open.isOpenEmbedding_subtypeVal.isOpenMap _
            (hD_cl.isOpen_compl.preimage hψ_emb.continuous))
      exact hAℂ_cl_comp.of_isClosed_subset hclosed_in Set.inter_subset_left
    have hDℂ_disj_S1 : Disjoint D_ℂ (sphere (0 : ℂ) 1) := Set.disjoint_left.mpr fun z ⟨_, hzD⟩ hzS ↦
      Set.disjoint_left.mp hD_disjG hzD (hψ_S1 ▸ ⟨z, hzS, rfl⟩)
    have hDℂ_eq : ∀ z ∈ A_ℂ ∪ C_ℂ, ψ z ∈ D → z ∈ D_ℂ := fun z hz hzD ↦ by
      refine ⟨?_, hzD⟩
      rcases hz with hA | hC
      · exact subset_closure hA
      · exact (hAℂ_fr ▸ Or.inl hC : z ∈ frontier A_ℂ).1
    have h_push : ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
        IsCompact K ∧ K ⊆ U_ℂ ∩ (A_ℂ ∪ V_ℂ) ∧ Disjoint K (sphere (0 : ℂ) 1) ∧
        (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
        (∀ z ∈ D_ℂ ∩ (A_ℂ ∪ C_ℂ), Φ.finalHomeomorph z ∈ V_ℂ \ (A_ℂ ∪ C_ℂ)) ∧
        (∀ z : ℂ, z ∉ A_ℂ ∪ C_ℂ → Φ.finalHomeomorph z ∉ A_ℂ ∪ C_ℂ) := by
      by_cases hCS : JordanStrictlyEncloses C_ℂ (sphere (0 : ℂ) 1)
      · have hAeq : A_ℂ = jordanAnnulus C_ℂ (sphere (0 : ℂ) 1) := hA_ℂ_pos hCS
        rw [hAeq]
        exact radialPushIn_annulus hU_ℂ_open hVℂ_open hC_ℂ_J hS1_J hCS
          (hAeq ▸ hcl_sub_U) hCℂ_sub_V hDℂ_comp hDℂ_disj_S1
      · have hSC : JordanStrictlyEncloses (sphere (0 : ℂ) 1) C_ℂ := hnest.resolve_left hCS
        have hAeq : A_ℂ = jordanAnnulus (sphere (0 : ℂ) 1) C_ℂ := hA_ℂ_neg hCS
        rw [hAeq]
        exact radialPushOut_annulus hU_ℂ_open hVℂ_open hS1_J hC_ℂ_J hSC
          (hAeq ▸ hcl_sub_U) hCℂ_sub_V hDℂ_comp hDℂ_disj_S1
    obtain ⟨K, Φ, hK_comp, hK_sub, hK_disjS, hsupp, hpush_D, hkeep_out⟩ := h_push
    have hK_subU : K ⊆ U_ℂ := hK_sub.trans Set.inter_subset_left
    let Ψ : AmbientIsotopy (HyperbolicSurface g hg) :=
      pushAmbientIsotopyOn hU_ℂ_open hψ_emb hK_comp hK_subU Φ hsupp
    have hK_S_comp : IsCompact (ψ '' K) := by
      have heq : ψ '' K = U_ℂ.domRestrict ψ '' (Subtype.val ⁻¹' K) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨z, hzK, hzx⟩ ↦ ⟨z, hK_subU hzK, hzK, hzx⟩,
          fun ⟨z, _, hzK, hzx⟩ ↦ ⟨z, hzK, hzx⟩⟩
      rw [heq]
      have hcomp_sub : IsCompact ((Subtype.val : U_ℂ → ℂ) ⁻¹' K) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have himg : (Subtype.val : U_ℂ → ℂ) '' ((Subtype.val : U_ℂ → ℂ) ⁻¹' K) = K := by
          ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hK_subU hz, hz⟩⟩
        rwa [himg]
      exact hcomp_sub.image hψ_emb.continuous
    refine ⟨ψ '' K, Ψ, hK_S_comp, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hzK, rfl⟩
      rcases (hK_sub hzK).2 with hA | hV
      · exact Or.inl (hψ_A ▸ ⟨z, hA, rfl⟩)
      · exact Or.inr hV.2
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hzK, rfl⟩ hxG
      rw [← hψ_S1] at hxG
      obtain ⟨w, hwS, hwz⟩ := hxG
      have hwU : w ∈ U_ℂ := hcl_sub_U (hAℂ_fr ▸ Or.inr hwS : w ∈ frontier A_ℂ).1
      have hzw : z = w := congrArg Subtype.val
        (hψ_emb.injective (a₁ := ⟨z, hK_subU hzK⟩) (a₂ := ⟨w, hwU⟩) hwz.symm)
      exact Set.disjoint_left.mp hK_disjS hzK (hzw ▸ hwS)
    · intro t x hx
      exact pushAmbientIsotopyOn_apply_of_notMem hU_ℂ_open hψ_emb hK_comp hK_subU Φ hsupp t hx
    · intro x ⟨hxD, hxAF⟩
      have hx_mem : ∃ z ∈ A_ℂ ∪ C_ℂ, ψ z = x := by
        rcases hxAF with hA | hF
        · rw [← hψ_A] at hA; obtain ⟨z, hz, hzx⟩ := hA; exact ⟨z, Or.inl hz, hzx⟩
        · rw [← hψ_C] at hF; obtain ⟨z, hz, hzx⟩ := hF; exact ⟨z, Or.inr hz, hzx⟩
      obtain ⟨z, hzAC, rfl⟩ := hx_mem
      have hzU : z ∈ U_ℂ := by
        rcases hzAC with hA | hC
        · exact hcl_sub_U (subset_closure hA)
        · exact hCℂ_sub_U hC
      have hval : Ψ.finalHomeomorph (ψ z) = ψ (Φ.finalHomeomorph z) := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
          AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_subU Φ hsupp 1 hzU
      rw [hval]
      have hres := hpush_D z ⟨hDℂ_eq z hzAC hxD, hzAC⟩
      refine ⟨hres.1.2, ?_⟩
      rintro (hA | hF)
      · rw [← hψ_A] at hA; obtain ⟨w, hw, hweq⟩ := hA
        have hwU : w ∈ U_ℂ := hcl_sub_U (subset_closure hw)
        have heq : Φ.finalHomeomorph z = w := congrArg Subtype.val
          (hψ_emb.injective (a₁ := ⟨Φ.finalHomeomorph z, hres.1.1⟩) (a₂ := ⟨w, hwU⟩) hweq.symm)
        exact hres.2 (Or.inl (heq ▸ hw))
      · rw [← hψ_C] at hF; obtain ⟨w, hw, hweq⟩ := hF
        have heq : Φ.finalHomeomorph z = w := congrArg Subtype.val
          (hψ_emb.injective (a₁ := ⟨Φ.finalHomeomorph z, hres.1.1⟩)
            (a₂ := ⟨w, hCℂ_sub_U hw⟩) hweq.symm)
        exact hres.2 (Or.inr (heq ▸ hw))
    · intro x hx
      by_cases hxK : x ∈ ψ '' K
      · obtain ⟨z, hzK, rfl⟩ := hxK
        have hzU : z ∈ U_ℂ := hK_subU hzK
        have hz_not : z ∉ A_ℂ ∪ C_ℂ := by
          rintro (hA | hC)
          · exact hx (Or.inl (hψ_A ▸ ⟨z, hA, rfl⟩))
          · exact hx (Or.inr (hψ_C ▸ ⟨z, hC, rfl⟩))
        have hval : Ψ.finalHomeomorph (ψ z) = ψ (Φ.finalHomeomorph z) := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
            AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact pushAmbientIsotopyOn_apply_of_mem hU_ℂ_open hψ_emb hK_comp hK_subU Φ hsupp 1 hzU
        have hΦz_K : Φ.finalHomeomorph z ∈ K := by
          by_contra hnot
          have h1 := hsupp 1 (Φ.finalHomeomorph z) hnot
          have h2 : Φ.finalHomeomorph (Φ.finalHomeomorph z) = Φ.finalHomeomorph z := by
            rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]; exact h1
          exact hnot ((Φ.finalHomeomorph.injective h2).symm ▸ hzK)
        rw [hval]
        have hnot2 := hkeep_out z hz_not
        rintro (hA | hF)
        · rw [← hψ_A] at hA; obtain ⟨w, hw, hweq⟩ := hA
          have hwU : w ∈ U_ℂ := hcl_sub_U (subset_closure hw)
          have heq : Φ.finalHomeomorph z = w := congrArg Subtype.val
            (hψ_emb.injective (a₁ := ⟨Φ.finalHomeomorph z, hK_subU hΦz_K⟩)
              (a₂ := ⟨w, hwU⟩) hweq.symm)
          exact hnot2 (Or.inl (heq ▸ hw))
        · rw [← hψ_C] at hF; obtain ⟨w, hw, hweq⟩ := hF
          have heq : Φ.finalHomeomorph z = w := congrArg Subtype.val
            (hψ_emb.injective (a₁ := ⟨Φ.finalHomeomorph z, hK_subU hΦz_K⟩)
              (a₂ := ⟨w, hCℂ_sub_U hw⟩) hweq.symm)
          exact hnot2 (Or.inr (heq ▸ hw))
      · have hfix : Ψ.finalHomeomorph x = x := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact pushAmbientIsotopyOn_apply_of_notMem hU_ℂ_open hψ_emb hK_comp hK_subU Φ hsupp 1 hxK
        rwa [hfix]

/-- **Pairwise disjointness of expanded annuli**: two open connected sets `A₁, A₂` whose frontiers
are `G₁ ∪ F₁` and `G₂ ∪ F₂` are disjoint whenever each is disjoint from the other's frontier and
`F₁` is nonempty and disjoint from `G₂ ∪ F₂` (even if `G₁ = G₂`!). -/
theorem disjoint_embedded_annuli {X : Type*} [TopologicalSpace X] {A₁ A₂ G₁ G₂ F₁ F₂ : Set X}
    (hA₁_open : IsOpen A₁) (hA₂_open : IsOpen A₂)
    (hA₁_conn : IsConnected A₁) (hA₂_conn : IsConnected A₂)
    (hfr₁ : frontier A₁ = G₁ ∪ F₁) (hfr₂ : frontier A₂ = G₂ ∪ F₂)
    (hF₁_ne : F₁.Nonempty) (hF₁F₂ : Disjoint F₁ F₂) (hF₁G₂ : Disjoint F₁ G₂)
    (hdisj₁₂ : Disjoint A₁ (G₂ ∪ F₂)) (hdisj₂₁ : Disjoint A₂ (G₁ ∪ F₁)) :
    Disjoint A₁ A₂ := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hinter : (A₁ ∩ A₂).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have h12 : A₁ ⊆ A₂ :=
    subset_open_of_isConnected_disjoint_frontier hA₂_open hA₁_conn (hfr₂ ▸ hdisj₁₂) hinter
  have h21 : A₂ ⊆ A₁ :=
    subset_open_of_isConnected_disjoint_frontier hA₁_open hA₂_conn (hfr₁ ▸ hdisj₂₁)
      (Set.inter_comm A₁ A₂ ▸ hinter)
  have hEq : A₁ = A₂ := subset_antisymm h12 h21
  have hfrEq : G₁ ∪ F₁ = G₂ ∪ F₂ := by rw [← hfr₁, ← hfr₂, hEq]
  obtain ⟨x, hxF₁⟩ := hF₁_ne
  have hx2 : x ∈ G₂ ∪ F₂ := hfrEq ▸ Or.inr hxF₁
  exact hx2.elim (fun h ↦ Set.disjoint_left.mp hF₁G₂ hxF₁ h)
    (fun h ↦ Set.disjoint_left.mp hF₁F₂ hxF₁ h)

end HyperbolicAnnularCollar

end TopologicalSpace
