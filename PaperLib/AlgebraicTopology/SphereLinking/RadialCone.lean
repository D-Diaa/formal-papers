module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

import PaperLib.AlgebraicTopology.Sphere.Degree
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Radial Cones, Sphere Subspaces, and Proper Linking Cone Maps

This module develops the topological sphere-subspace predicates, homogeneous radial-cone and closed
disk extensions, the bundled radial-cone difference map `AlgebraicTopology.linkingConeMap`, uniform
homotopy properness, and local affine transversality in Euclidean spaces. These constructions form
the analytical and proper-map foundation for the mod-`2` Euclidean linking number
`AlgebraicTopology.zmod2LinkingNumber` in
`PaperLib.AlgebraicTopology.SphereLinking.LinkingNumber`.

## Main declarations

- `AlgebraicTopology.SphereModel`, `AlgebraicTopology.IsSphereSubspace`,
  `AlgebraicTopology.isSphereSubspace_iff`, `AlgebraicTopology.IsSphereSubspace.isCompact`,
  `AlgebraicTopology.IsSphereSubspace.nonempty`, `Topology.IsEmbedding.isSphereSubspace_image`:
  standard Euclidean `d`-sphere model `S^d ⊆ ℝ^{d+1}` and topological `d`-sphere subspaces.
- `AlgebraicTopology.radialCone`, `AlgebraicTopology.continuous_radialCone`,
  `AlgebraicTopology.radialCone_apply_sphere`, `AlgebraicTopology.radialCone_smul_nonneg`,
  `AlgebraicTopology.radialHomeomorph`, `AlgebraicTopology.radialDiskExtension`:
  continuous `1`-homogeneous radial-cone extensions, sphere homeomorphism extensions, and closed
  disk radial extensions.
- `AlgebraicTopology.linkingConeMap`, `AlgebraicTopology.isProperMap_linkingConeMap`,
  `AlgebraicTopology.linkingConeMap_preimage_zero`,
  `AlgebraicTopology.linkingConeMapZeroFiberEquiv`:
  proper radial-cone difference map and characterization of its `(0, 0)`-fiber as interior
  disk-sphere intersections.
- `AlgebraicTopology.exists_isOpen_isLocalHomeomorphOn_linkingConeMap_of_affine`,
  `AlgebraicTopology.isLocalHomeomorphOn_linkingConeMap_of_affine`:
  local affine transversality criterion ensuring `linkingConeMap` is a local homeomorphism at
  transverse disk-sphere intersections.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

/-! ### 1. Standard sphere model and topological sphere subspaces -/

/-- Standard Euclidean `d`-sphere `S^d = {x ∈ ℝ^{d+1} | ‖x‖ = 1}`. -/
abbrev SphereModel (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

scoped instance instNonemptySphereModel (d : ℕ) : Nonempty (SphereModel d) :=
  let ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (d + 1)))
    (x := 0) (r := 1)).mpr zero_le_one
  ⟨⟨x, hx⟩⟩

scoped instance instCompactSpaceSphereModel (d : ℕ) :
    CompactSpace (SphereModel d) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- A subset `S` of a topological space `E` is a topological `d`-sphere subspace when `S` is
homeomorphic to `SphereModel d`. -/
def IsSphereSubspace (d : ℕ) {E : Type*} [TopologicalSpace E] (S : Set E) : Prop :=
  Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- Definitional unfolding of `AlgebraicTopology.IsSphereSubspace`. -/
theorem isSphereSubspace_def (d : ℕ) {E : Type*} [TopologicalSpace E] (S : Set E) :
    IsSphereSubspace d S =
      Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := (rfl)

@[simp, grind =]
theorem isSphereSubspace_iff {d : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E} :
    IsSphereSubspace d S ↔
      Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by rfl

/-- `SphereModel d` is a `d`-sphere subspace of `ℝ^{d+1}`. -/
theorem isSphereSubspace_sphereModel (d : ℕ) : IsSphereSubspace d (SphereModel d) :=
  isSphereSubspace_iff.mpr ⟨Homeomorph.refl _⟩

/-- Every topological `d`-sphere subspace is nonempty. -/
theorem IsSphereSubspace.nonempty {d : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsSphereSubspace d S) : S.Nonempty := by
  obtain ⟨e⟩ := hS
  obtain ⟨x₀⟩ := instNonemptySphereModel d
  exact ⟨(e.symm x₀).1, (e.symm x₀).2⟩

/-- Every topological `d`-sphere subspace is compact, as the continuous image of
`SphereModel d`. -/
theorem IsSphereSubspace.isCompact {d : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsSphereSubspace d S) : IsCompact S := by
  obtain ⟨e⟩ := hS
  have hrange : S = Set.range (Subtype.val ∘ e.symm) := by
    ext x
    exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩, fun ⟨y, hy⟩ ↦ hy ▸ (e.symm y).2⟩
  rw [hrange]
  exact isCompact_range (continuous_subtype_val.comp e.symm.continuous)

/-- In a `T₂` space, every topological `d`-sphere subspace is closed. -/
theorem IsSphereSubspace.isClosed {d : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set E} (hS : IsSphereSubspace d S) : IsClosed S :=
  hS.isCompact.isClosed

/-- Dimension uniqueness of sphere subspaces: if `S` is both a `p`-sphere and a `q`-sphere
subspace, then `p = q`. -/
theorem IsSphereSubspace.eq_of_isSphereSubspace {p q : ℕ} {E : Type*} [TopologicalSpace E]
    {S : Set E} (hp : IsSphereSubspace p S) (hq : IsSphereSubspace q S) : p = q := by
  obtain ⟨ep⟩ := hp; obtain ⟨eq⟩ := hq
  have hfin := Homeomorph.finrank_eq_of_sphere (ep.symm.trans eq)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfin
  omega

/-- Topological embeddings preserve `d`-sphere subspaces. -/
theorem _root_.Topology.IsEmbedding.isSphereSubspace_image {d : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {f : E → F} (hf : Topology.IsEmbedding f)
    {S : Set E} (hS : IsSphereSubspace d S) : IsSphereSubspace d (f '' S) := by
  obtain ⟨e⟩ := hS
  have hg : Topology.IsEmbedding (fun x : S ↦ f x.1) := hf.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range (fun x : S ↦ f x.1) = f '' S := by ext y; simp
  exact ⟨(Homeomorph.setCongr hrange.symm).trans (hg.toHomeomorph.symm.trans e)⟩

/-! ### 2. Radial-cone, radial-homeomorphism, and closed-disk extensions -/

section RadialCone

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalizing any nonzero vector in `ℝ^{d+1}` lands in `SphereModel d`. -/
theorem norm_inv_smul_mem_sphereModel {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ SphereModel d := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Homogeneous radial-cone extension `ℝ^{d+1} → F` of a map `f : SphereModel d → F`, sending `0`
to `0` and `u ≠ 0` to `‖u‖ • f (‖u‖⁻¹ • u)`. -/
def radialCone (f : SphereModel d → F) (u : EuclideanSpace ℝ (Fin (d + 1))) : F :=
  @dite F (u = 0) (Classical.propDecidable (u = 0)) (fun _ ↦ 0)
    (fun hu ↦ ‖u‖ • f ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩)

/-- Definitional unfolding of `AlgebraicTopology.radialCone`. -/
theorem radialCone_def (f : SphereModel d → F) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCone f u = @dite F (u = 0) (Classical.propDecidable (u = 0)) (fun _ ↦ 0)
      (fun hu ↦ ‖u‖ • f ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩) := (rfl)

@[simp, grind =]
theorem radialCone_zero (f : SphereModel d → F) : radialCone f 0 = 0 := by simp [radialCone]

/-- Formula for `radialCone f u` away from the origin. -/
theorem radialCone_of_ne_zero (f : SphereModel d → F) {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : u ≠ 0) :
    radialCone f u = ‖u‖ • f ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩ := by
  simp [radialCone, hu]

/-- On the unit sphere `‖u‖ = 1`, `radialCone f` agrees with `f`. -/
theorem radialCone_apply_sphere (f : SphereModel d → F) {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : ‖u‖ = 1) :
    radialCone f u = f ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hsub : (⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu0⟩ : SphereModel d) =
      ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ := Subtype.ext (by simp [hu])
  rw [radialCone_of_ne_zero f hu0, hsub]
  simp only [hu, one_smul]

@[simp, grind =]
theorem radialCone_coe_sphere (f : SphereModel d → F) (x : SphereModel d) :
    radialCone f x.1 = f x :=
  radialCone_apply_sphere f (mem_sphere_zero_iff_norm.mp x.2)

/-- Nonnegative homogeneity: `radialCone f (r • u) = r • radialCone f u` for `0 ≤ r`. -/
theorem radialCone_smul_nonneg (f : SphereModel d → F) {r : ℝ} (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCone f (r • u) = r • radialCone f u := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · by_cases hu : u = 0
    · simp [hu]
    · have hru : r • u ≠ 0 := smul_ne_zero hr_pos.ne' hu
      have hsub : (⟨‖r • u‖⁻¹ • (r • u), norm_inv_smul_mem_sphereModel hru⟩ : SphereModel d) =
          ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩ := Subtype.ext <| by
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg hr, mul_inv, mul_comm r⁻¹, mul_smul,
          inv_smul_smul₀ hr_pos.ne']
      rw [radialCone_of_ne_zero f hru, radialCone_of_ne_zero f hu, hsub,
        norm_smul, Real.norm_of_nonneg hr, mul_smul]

/-- Joint continuity of `radialCone` across a compact parameter space `Y`. -/
theorem continuous_radialCone_uncurry {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Y × SphereModel d → F} (hG : Continuous G) :
    Continuous (fun p : Y × EuclideanSpace ℝ (Fin (d + 1)) ↦
      radialCone (fun x ↦ G (p.1, x)) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, u₀⟩
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    obtain ⟨B, hB_pos, hB⟩ := (isCompact_range hG).isBounded.exists_pos_norm_le
    rw [ContinuousAt, radialCone_zero, Metric.tendsto_nhds]
    intro ε hε
    have hball := Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (d + 1))) (div_pos hε hB_pos)
    filter_upwards [prod_mem_nhds univ_mem hball] with ⟨y, u⟩ ⟨_, hu_ball⟩
    have hu_lt : ‖u‖ < ε / B := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
    rw [dist_zero_right]
    by_cases hu : u = 0
    · simp [hu, hε]
    · rw [radialCone_of_ne_zero _ hu, norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
      calc ‖u‖ * ‖G (y, ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩)‖
          ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left (hB _ ⟨(y, _), rfl⟩) (norm_nonneg u)
        _ < (ε / B) * B := mul_lt_mul_of_pos_right hu_lt hB_pos
        _ = ε := div_mul_cancel₀ ε hB_pos.ne'
  · let U : Set (Y × EuclideanSpace ℝ (Fin (d + 1))) := {p | p.2 ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage continuous_snd
    have hinv : Continuous (fun p : U ↦ ‖p.1.2‖⁻¹) :=
      Continuous.inv₀ (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
        fun p ↦ norm_ne_zero_iff.mpr p.2
    have hdir : Continuous (fun p : U ↦
        (⟨‖p.1.2‖⁻¹ • p.1.2, norm_inv_smul_mem_sphereModel p.2⟩ : SphereModel d)) :=
      Continuous.subtype_mk (hinv.smul (continuous_snd.comp continuous_subtype_val)) _
    have hψ : Continuous (fun p : U ↦ ‖p.1.2‖ • G (p.1.1,
        ⟨‖p.1.2‖⁻¹ • p.1.2, norm_inv_smul_mem_sphereModel p.2⟩)) :=
      (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).smul
        (hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk hdir))
    have hcontOn : ContinuousOn
        (fun p : Y × EuclideanSpace ℝ (Fin (d + 1)) ↦ radialCone (fun x ↦ G (p.1, x)) p.2) U :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hψ.congr fun p ↦ (radialCone_of_ne_zero (fun x ↦ G (p.1.1, x)) p.2).symm)
    exact hcontOn.continuousAt (hU_open.mem_nhds hu₀)

/-- For any continuous `f : SphereModel d → F`, `radialCone f` is continuous on `ℝ^{d+1}`. -/
theorem continuous_radialCone {f : SphereModel d → F} (hf : Continuous f) :
    Continuous (radialCone f) :=
  (continuous_radialCone_uncurry (Y := Unit) (G := fun p ↦ f p.2) (hf.comp continuous_snd)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

private lemma norm_radialCone_subtypeVal {d' : ℕ} (g : SphereModel d → SphereModel d')
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖radialCone (Subtype.val ∘ g) u‖ = ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [radialCone_of_ne_zero _ hu, Function.comp_apply, norm_smul,
      Real.norm_of_nonneg (norm_nonneg u), mem_sphere_zero_iff_norm.mp (g _).2, mul_one]

private lemma radialCone_comp_subtypeVal {d' : ℕ} (f : SphereModel d' → F)
    (g : SphereModel d → SphereModel d') (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCone f (radialCone (Subtype.val ∘ g) u) = radialCone (f ∘ g) u := by
  by_cases hu : u = 0
  · simp [hu]
  · set w := radialCone (Subtype.val ∘ g) u
    have hnw : ‖w‖ = ‖u‖ := norm_radialCone_subtypeVal g u
    have hw : w ≠ 0 := norm_ne_zero_iff.mp (hnw.symm ▸ norm_ne_zero_iff.mpr hu)
    have hsub : (⟨‖w‖⁻¹ • w, norm_inv_smul_mem_sphereModel hw⟩ : SphereModel d') =
        g ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu⟩ := by
      apply Subtype.ext
      rw [Subtype.coe_mk, hnw]
      change ‖u‖⁻¹ • radialCone (Subtype.val ∘ g) u = _
      rw [radialCone_of_ne_zero (Subtype.val ∘ g) hu, Function.comp_apply,
        inv_smul_smul₀ (norm_ne_zero_iff.mpr hu)]
    rw [radialCone_of_ne_zero f hw, radialCone_of_ne_zero (f ∘ g) hu, hsub, hnw,
      Function.comp_apply]

@[simp]
private lemma radialCone_subtypeVal_id (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCone (Subtype.val : SphereModel d → EuclideanSpace ℝ (Fin (d + 1))) u = u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [radialCone_of_ne_zero _ hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

/-- Norm-preserving homeomorphism of `ℝ^{d+1}` extending `h : SphereModel d ≃ₜ SphereModel d`. -/
def radialHomeomorph (h : SphereModel d ≃ₜ SphereModel d) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) where
  toFun := radialCone (Subtype.val ∘ h)
  invFun := radialCone (Subtype.val ∘ h.symm)
  left_inv u := by
    rw [radialCone_comp_subtypeVal, show (Subtype.val ∘ h.symm) ∘ h = Subtype.val by ext x; simp,
      radialCone_subtypeVal_id]
  right_inv u := by
    rw [radialCone_comp_subtypeVal, show (Subtype.val ∘ h) ∘ h.symm = Subtype.val by ext x; simp,
      radialCone_subtypeVal_id]
  continuous_toFun := continuous_radialCone (continuous_subtype_val.comp h.continuous)
  continuous_invFun := continuous_radialCone (continuous_subtype_val.comp h.symm.continuous)

/-- Definitional unfolding of `AlgebraicTopology.radialHomeomorph`. -/
theorem radialHomeomorph_def (h : SphereModel d ≃ₜ SphereModel d) :
    ⇑(radialHomeomorph h) = radialCone (Subtype.val ∘ h) := (rfl)

@[simp, grind =]
theorem norm_radialHomeomorph (h : SphereModel d ≃ₜ SphereModel d)
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖radialHomeomorph h u‖ = ‖u‖ :=
  norm_radialCone_subtypeVal h u

@[simp]
theorem radialCone_radialHomeomorph (f : SphereModel d → F)
    (h : SphereModel d ≃ₜ SphereModel d) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialCone f (radialHomeomorph h u) = radialCone (f ∘ h) u :=
  radialCone_comp_subtypeVal f h u

/-- Radial clamping `(max 1 ‖u‖)⁻¹ • u` lands inside the unit closed ball. -/
theorem max_one_norm_inv_smul_mem_closedBall (u : EuclideanSpace ℝ (Fin (d + 1))) :
    (max (1 : ℝ) ‖u‖)⁻¹ • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  have hpos : (0 : ℝ) < max 1 ‖u‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖u‖)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right 1 ‖u‖

/-- Continuous extension of `g : closedBall 0 1 → F` to `ℝ^{d+1}` via
`u ↦ max 1 ‖u‖ • g ((max 1 ‖u‖)⁻¹ • u)`, agreeing with `g` on `closedBall 0 1` and scaling
`1`-homogeneously on `{u | 1 ≤ ‖u‖}`. -/
def radialDiskExtension
    (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (u : EuclideanSpace ℝ (Fin (d + 1))) : F :=
  max (1 : ℝ) ‖u‖ • g ⟨(max (1 : ℝ) ‖u‖)⁻¹ • u, max_one_norm_inv_smul_mem_closedBall u⟩

/-- Definitional unfolding of `AlgebraicTopology.radialDiskExtension`. -/
theorem radialDiskExtension_def
    (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    radialDiskExtension g u =
      max (1 : ℝ) ‖u‖ • g ⟨(max (1 : ℝ) ‖u‖)⁻¹ • u, max_one_norm_inv_smul_mem_closedBall u⟩ := (rfl)

/-- On `{u | ‖u‖ ≤ 1}`, `radialDiskExtension g` agrees with `g`. -/
theorem radialDiskExtension_of_norm_le_one
    (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ ≤ 1) :
    radialDiskExtension g u = g ⟨u, mem_closedBall_zero_iff.mpr hu⟩ := by
  have hm : max (1 : ℝ) ‖u‖ = 1 := max_eq_left hu
  have hsub : (⟨(max (1 : ℝ) ‖u‖)⁻¹ • u, max_one_norm_inv_smul_mem_closedBall u⟩ :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ⟨u, mem_closedBall_zero_iff.mpr hu⟩ := Subtype.ext (by simp [hm])
  rw [radialDiskExtension_def, hsub, hm, one_smul]

/-- On `{u | 1 ≤ ‖u‖}`, `radialDiskExtension g` agrees with `radialCone α` whenever `g` extends `α`
from `SphereModel d`. -/
theorem radialDiskExtension_of_one_le_norm
    (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F)
    {α : SphereModel d → F}
    (hgα : ∀ x : SphereModel d, g ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = α x)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : 1 ≤ ‖u‖) :
    radialDiskExtension g u = radialCone α u := by
  have hm : max (1 : ℝ) ‖u‖ = ‖u‖ := max_eq_right hu
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
  have hsub : (⟨(max (1 : ℝ) ‖u‖)⁻¹ • u, max_one_norm_inv_smul_mem_closedBall u⟩ :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ⟨‖u‖⁻¹ • u, Metric.sphere_subset_closedBall (norm_inv_smul_mem_sphereModel hu0)⟩ :=
    Subtype.ext (by simp [hm])
  rw [radialDiskExtension_def, radialCone_of_ne_zero α hu0, hsub, hm,
    hgα ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu0⟩]

/-- Continuity of `radialDiskExtension g` on `ℝ^{d+1}` whenever `g` is continuous. -/
theorem continuous_radialDiskExtension
    {g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F} (hg : Continuous g) :
    Continuous (radialDiskExtension g) := by
  unfold radialDiskExtension
  have hmax : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ max (1 : ℝ) ‖u‖) :=
    continuous_const.max continuous_norm
  have hinv := hmax.inv₀ fun u ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖u‖)).ne'
  exact hmax.smul (hg.comp (Continuous.subtype_mk (hinv.smul continuous_id) _))

end RadialCone

/-! ### 3. Proper radial-cone difference map and `(0, 0)`-fiber -/

section LinkingConeMap

/-- Bundled radial-cone difference map
`(u, v) ↦ (Φ u - radialCone β v, ‖v‖ - max 1 ‖u‖)` from `ℝ^{p+1} × ℝ^{q+1}` to `ℝ^m × ℝ`. -/
def linkingConeMap {p q m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m))
    (β : SphereModel q → EuclideanSpace ℝ (Fin m))
    (hΦ : Continuous Φ) (hβ : Continuous β) :
    C(EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)),
      EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun z := (Φ z.1 - radialCone β z.2, ‖z.2‖ - max 1 ‖z.1‖)
  continuous_toFun := Continuous.prodMk
    ((hΦ.comp continuous_fst).sub ((continuous_radialCone hβ).comp continuous_snd))
    ((continuous_norm.comp continuous_snd).sub
      (continuous_const.max (continuous_norm.comp continuous_fst)))

/-- Definitional unfolding of `AlgebraicTopology.linkingConeMap`. -/
theorem linkingConeMap_def {p q m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m))
    (β : SphereModel q → EuclideanSpace ℝ (Fin m))
    (hΦ : Continuous Φ) (hβ : Continuous β) :
    ⇑(linkingConeMap Φ β hΦ hβ) =
      fun z ↦ (Φ z.1 - radialCone β z.2, ‖z.2‖ - max 1 ‖z.1‖) := (rfl)

@[simp, grind =]
theorem linkingConeMap_apply {p q m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m))
    (β : SphereModel q → EuclideanSpace ℝ (Fin m))
    (hΦ : Continuous Φ) (hβ : Continuous β)
    (z : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    linkingConeMap Φ β hΦ hβ z = (Φ z.1 - radialCone β z.2, ‖z.2‖ - max 1 ‖z.1‖) := (rfl)

/-- Uniform properness of `(y, (u, v)) ↦ (radialCone (A_hom y) u - radialCone (B_hom y) v,
‖v‖ - ‖u‖)` over a compact parameter space `Y` when `A_hom y` and `B_hom y` are pointwise
disjoint. -/
theorem isProperMap_radialCone_sub_homotopy {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {p q m : ℕ}
    {A_hom : Y × SphereModel p → EuclideanSpace ℝ (Fin m)}
    {B_hom : Y × SphereModel q → EuclideanSpace ℝ (Fin m)}
    (hA : Continuous A_hom) (hB : Continuous B_hom)
    (hdisj : ∀ y (x : SphereModel p) (w : SphereModel q), A_hom (y, x) ≠ B_hom (y, w)) :
    IsProperMap (fun q_pt : Y × (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) ↦
      (radialCone (fun x ↦ A_hom (q_pt.1, x)) q_pt.2.1 -
        radialCone (fun w ↦ B_hom (q_pt.1, w)) q_pt.2.2,
        ‖q_pt.2.2‖ - ‖q_pt.2.1‖)) := by
  let Dom := Y × (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))
  set F₀ : Dom → EuclideanSpace ℝ (Fin m) × ℝ := fun q_pt ↦
    (radialCone (fun x ↦ A_hom (q_pt.1, x)) q_pt.2.1 -
      radialCone (fun w ↦ B_hom (q_pt.1, w)) q_pt.2.2,
      ‖q_pt.2.2‖ - ‖q_pt.2.1‖)
  have hF₀_cont : Continuous F₀ := Continuous.prodMk
    (((continuous_radialCone_uncurry hA).comp
        (Continuous.prodMk continuous_fst (continuous_fst.comp continuous_snd))).sub
      ((continuous_radialCone_uncurry hB).comp
        (Continuous.prodMk continuous_fst (continuous_snd.comp continuous_snd))))
    ((continuous_norm.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_norm.comp (continuous_fst.comp continuous_snd)))
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hF₀_cont, fun K hK ↦ ?_⟩
  rcases isEmpty_or_nonempty Y with hY_empty | hY_nonempty
  · have : IsEmpty Dom := ⟨fun p ↦ hY_empty.false p.1⟩
    rw [Set.eq_empty_of_isEmpty (F₀ ⁻¹' K)]
    exact isCompact_empty
  · obtain ⟨M, hM_pos, hM⟩ := hK.isBounded.exists_pos_norm_le
    obtain ⟨B_bound, _, hB_le⟩ := (isCompact_range hB).isBounded.exists_pos_norm_le
    let distFun : Y × SphereModel p × SphereModel q → ℝ :=
      fun t ↦ ‖A_hom (t.1, t.2.1) - B_hom (t.1, t.2.2)‖
    have hdist_cont : Continuous distFun := by fun_prop
    obtain ⟨t₀, -, ht₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hdist_cont.continuousOn
    set δ : ℝ := distFun t₀
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj t₀.1 t₀.2.1 t₀.2.2))
    have hδ_le : ∀ y x w, δ ≤ ‖A_hom (y, x) - B_hom (y, w)‖ := fun y x w ↦
      isMinOn_iff.mp ht₀_min (y, x, w) (mem_univ _)
    set R : ℝ := max (M + 1) ((M + M * B_bound) / δ) + M
    let B_prod : Set (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :=
      Metric.closedBall 0 R
    have hK_box : IsCompact ((Set.univ : Set Y) ×ˢ B_prod) :=
      isCompact_univ.prod (isCompact_closedBall _ R)
    refine hK_box.of_isClosed_subset (hK.isClosed.preimage hF₀_cont) ?_
    rintro ⟨y, u, v⟩ hmem
    refine ⟨mem_univ y, ?_⟩
    have hnormF : ‖F₀ (y, u, v)‖ ≤ M := hM _ hmem
    have h1 : ‖radialCone (fun x ↦ A_hom (y, x)) u - radialCone (fun w ↦ B_hom (y, w)) v‖ ≤ M :=
      (le_max_left _ _).trans hnormF
    have h2 : |‖v‖ - ‖u‖| ≤ M := by
      simpa only [Real.norm_eq_abs] using (le_max_right _ _).trans hnormF
    have hu_bound : ‖u‖ ≤ max (M + 1) ((M + M * B_bound) / δ) := by
      by_cases hu_small : ‖u‖ ≤ M + 1
      · exact hu_small.trans (le_max_left _ _)
      · push Not at hu_small
        have hu_pos : 0 < ‖u‖ := by linarith
        have hu0 : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
        have hv_pos : 0 < ‖v‖ := by have := (abs_le.mp h2).1; linarith
        have hv0 : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
        set u_hat : SphereModel p := ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu0⟩
        set v_hat : SphereModel q := ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphereModel hv0⟩
        have hdecomp : radialCone (fun x ↦ A_hom (y, x)) u -
            radialCone (fun w ↦ B_hom (y, w)) v =
            ‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat)) + (‖u‖ - ‖v‖) • B_hom (y, v_hat) := by
          rw [radialCone_of_ne_zero _ hu0, radialCone_of_ne_zero _ hv0]; module
        have htri : ‖‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat))‖ -
            ‖(‖u‖ - ‖v‖) • B_hom (y, v_hat)‖ ≤
            ‖radialCone (fun x ↦ A_hom (y, x)) u - radialCone (fun w ↦ B_hom (y, w)) v‖ := by
          have hadd := norm_add_le
            (‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat)) + (‖u‖ - ‖v‖) • B_hom (y, v_hat))
            (-((‖u‖ - ‖v‖) • B_hom (y, v_hat)))
          have hcancel : (‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat)) +
              (‖u‖ - ‖v‖) • B_hom (y, v_hat)) + -((‖u‖ - ‖v‖) • B_hom (y, v_hat)) =
              ‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat)) := by abel
          rw [hcancel, norm_neg, ← hdecomp] at hadd
          linarith
        have hterm1 : ‖u‖ * δ ≤ ‖‖u‖ • (A_hom (y, u_hat) - B_hom (y, v_hat))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hu_pos.le]
          exact mul_le_mul_of_nonneg_left (hδ_le y u_hat v_hat) hu_pos.le
        have hterm2 : ‖(‖u‖ - ‖v‖) • B_hom (y, v_hat)‖ ≤ M * B_bound := by
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul h2 (hB_le _ ⟨(y, v_hat), rfl⟩) (norm_nonneg _) hM_pos.le
        exact ((le_div_iff₀ hδ_pos).mpr (by linarith)).trans (le_max_right _ _)
    have hv_bound : ‖v‖ ≤ R := by have := (abs_le.mp h2).2; dsimp only [R]; linarith
    change (u, v) ∈ Metric.closedBall 0 R
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hu_bound.trans (by dsimp only [R]; linarith)) hv_bound

/-- Clamping `r ↦ max 1 r` perturbs any nonnegative real `r` by at most `1`. -/
theorem abs_max_one_sub_self_le_one {r : ℝ} (hr : 0 ≤ r) : |max 1 r - r| ≤ 1 := by
  by_cases h1 : r ≤ 1
  · rw [max_eq_left h1, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  · push Not at h1; rw [max_eq_right h1.le, sub_self, abs_zero]; exact zero_le_one

/-- Unclamped radial-cone difference map `(u, v) ↦ (radialCone α u - radialCone β v, ‖v‖ - ‖u‖)`
is proper whenever `Set.range α` and `Set.range β` are disjoint. -/
theorem isProperMap_radialCone_sub {p q m : ℕ}
    {α : SphereModel p → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    (hα : Continuous α) (hβ : Continuous β)
    (hdisj : Disjoint (Set.range α) (Set.range β)) :
    IsProperMap (fun z : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) ↦
      (radialCone α z.1 - radialCone β z.2, ‖z.2‖ - ‖z.1‖)) := by
  have hne : ∀ (_ : Unit) (x : SphereModel p) (w : SphereModel q), α x ≠ β w :=
    fun _ x w hEq ↦ Set.disjoint_left.mp hdisj ⟨x, rfl⟩ ⟨w, hEq.symm⟩
  exact (isProperMap_radialCone_sub_homotopy (Y := Unit)
    (A_hom := fun p ↦ α p.2) (B_hom := fun p ↦ β p.2)
    (hα.comp continuous_snd) (hβ.comp continuous_snd) hne).comp
    (Homeomorph.punitProd _).symm.isProperMap

/-- `linkingConeMap Φ β` is a proper map whenever `Φ` agrees outside `ball 0 1` with `radialCone α`
for a continuous `α : SphereModel p → ℝ^m` with `Disjoint (Set.range α) (Set.range β)`. -/
theorem isProperMap_linkingConeMap {p q m : ℕ}
    {α : SphereModel p → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hα : Continuous α) (hβ : Continuous β) (hΦ : Continuous Φ)
    (hdisj : Disjoint (Set.range α) (Set.range β))
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone α u) :
    IsProperMap (linkingConeMap Φ β hΦ hβ) := by
  have hf₀ := isProperMap_radialCone_sub hα hβ hdisj
  have hK_ball : IsCompact
      ((fun u ↦ Φ u - radialCone α u) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :=
    (isCompact_closedBall _ _).image (hΦ.sub (continuous_radialCone hα))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hK_ball.isBounded.exists_pos_norm_le
  refine hf₀.of_dist_le (linkingConeMap Φ β hΦ hβ).continuous (C := max C₁ 1) fun z ↦ ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [linkingConeMap_apply, dist_eq_norm]; dsimp only
    rw [show (radialCone α z.1 - radialCone β z.2) - (Φ z.1 - radialCone β z.2) =
      -(Φ z.1 - radialCone α z.1) by abel, norm_neg]
    by_cases hz1 : ‖z.1‖ ≤ 1
    · exact (hC₁ _ ⟨z.1, mem_closedBall_zero_iff.mpr hz1, rfl⟩).trans (le_max_left _ _)
    · push Not at hz1
      rw [hΦ_ext z.1 hz1.le, sub_self, norm_zero]
      exact hC₁_pos.le.trans (le_max_left _ _)
  · rw [linkingConeMap_apply, Real.dist_eq]; dsimp only
    rw [show (‖z.2‖ - ‖z.1‖) - (‖z.2‖ - max 1 ‖z.1‖) = max 1 ‖z.1‖ - ‖z.1‖ by ring]
    exact (abs_max_one_sub_self_le_one (norm_nonneg z.1)).trans (le_max_right _ _)

/-- When `Φ` extends `radialCone α` outside `ball 0 1` and `Set.range α` is disjoint from
`Set.range β`, the `(0, 0)`-fiber of `linkingConeMap Φ β` consists of pairs `(u, v)` with
`‖u‖ < 1`, `‖v‖ = 1`, and `Φ u = β ⟨v, ...⟩`. -/
theorem linkingConeMap_preimage_zero {p q m : ℕ}
    {α : SphereModel p → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hβ : Continuous β)
    (hdisj : Disjoint (Set.range α) (Set.range β))
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone α u) :
    linkingConeMap Φ β hΦ hβ ⁻¹' {(0, 0)} =
      {z : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) |
        ∃ hv : ‖z.2‖ = 1, ‖z.1‖ < 1 ∧
          Φ z.1 = β ⟨z.2, mem_sphere_zero_iff_norm.mpr hv⟩} := by
  ext ⟨u, v⟩
  simp only [mem_preimage, mem_singleton_iff, linkingConeMap_apply, Prod.mk.injEq, mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hv1, hu_lt, hEq⟩ ↦ ⟨by rw [radialCone_apply_sphere β hv1, hEq,
    sub_self], by rw [hv1, max_eq_left hu_lt.le, sub_self]⟩⟩
  have hv_eq : ‖v‖ = max 1 ‖u‖ := sub_eq_zero.mp h2
  have hΦ_eq : Φ u = radialCone β v := sub_eq_zero.mp h1
  have hu_lt : ‖u‖ < 1 := by
    by_contra hu_ge; push Not at hu_ge
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_ge; linarith
    have hv_norm : ‖v‖ = ‖u‖ := by rw [hv_eq, max_eq_right hu_ge]
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ norm_ne_zero_iff.mpr hu0)
    have heq_cone : ‖u‖ • α ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu0⟩ =
        ‖u‖ • β ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphereModel hv0⟩ := by
      have h0 := hΦ_eq
      rw [hΦ_ext u hu_ge, radialCone_of_ne_zero α hu0, radialCone_of_ne_zero β hv0] at h0
      exact h0.trans (congrArg (· • β ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphereModel hv0⟩) hv_norm)
    have hpt := smul_right_injective (EuclideanSpace ℝ (Fin m)) (norm_ne_zero_iff.mpr hu0)
      heq_cone
    exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hpt.symm⟩
  have hv1 : ‖v‖ = 1 := by rw [hv_eq, max_eq_left hu_lt.le]
  exact ⟨hv1, hu_lt, by rwa [radialCone_apply_sphere β hv1] at hΦ_eq⟩

/-- Bijection between the `(0, 0)`-fiber of `linkingConeMap Φ β` and the interior disk-sphere
incidence locus `{p : ball 0 1 × SphereModel q | Φ p.1.1 = β p.2}`. -/
def linkingConeMapZeroFiberEquiv {p q m : ℕ}
    {α : SphereModel p → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hβ : Continuous β)
    (hdisj : Disjoint (Set.range α) (Set.range β))
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone α u) :
    ↥(linkingConeMap Φ β hΦ hβ ⁻¹' {(0, 0)}) ≃
      ↥{x : Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × SphereModel q |
        Φ x.1.1 = β x.2} where
  toFun z :=
    let hz := (Set.ext_iff.mp (linkingConeMap_preimage_zero hΦ hβ hdisj hΦ_ext) z.1).mp z.2
    ⟨(⟨z.1.1, mem_ball_zero_iff.mpr hz.choose_spec.1⟩,
      ⟨z.1.2, mem_sphere_zero_iff_norm.mpr hz.choose⟩), hz.choose_spec.2⟩
  invFun x :=
    ⟨(x.1.1.1, x.1.2.1),
      (Set.ext_iff.mp (linkingConeMap_preimage_zero hΦ hβ hdisj hΦ_ext)
        (x.1.1.1, x.1.2.1)).mpr
        ⟨mem_sphere_zero_iff_norm.mp x.1.2.2, mem_ball_zero_iff.mp x.1.1.2, x.2⟩⟩
  left_inv z := by ext <;> rfl
  right_inv x := by ext <;> rfl

end LinkingConeMap

/-! ### 4. Local affine transversality of `linkingConeMap` -/

section LocalAffineTransversality

private lemma affineMap_apply_eq_linear_add_zero {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ᵃ[ℝ] W) (x : V) : f x = f.linear x + f 0 := by
  have h := f.linear_apply_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  exact eq_add_of_sub_eq h.symm

/-- **Local affine transversality**: if `‖u₀‖ < 1`, `‖v₀‖ = 1`, `Φ` agrees near `u₀` with an affine
map `A_aff : ℝ^{p+1} →ᵃ[ℝ] ℝ^m`, and on an open chart `χ : U_chart ≃ₜ V_sphere` around `v₀` in
`SphereModel q` (`U_chart ⊆ ℝ^q` open) `β` agrees with an affine map `B_aff : ℝ^q →ᵃ[ℝ] ℝ^m`
whose linear span together with `A_aff.linear` fills `ℝ^m`, then `linkingConeMap Φ β` restricts to
a local homeomorphism on an open neighborhood of `(u₀, v₀)`. -/
theorem exists_isOpen_isLocalHomeomorphOn_linkingConeMap_of_affine {p q m : ℕ}
    (hm : p + q + 1 = m)
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hβ : Continuous β)
    {u₀ : EuclideanSpace ℝ (Fin (p + 1))} (hu₀ : ‖u₀‖ < 1)
    {v₀ : EuclideanSpace ℝ (Fin (q + 1))} (hv₀ : ‖v₀‖ = 1)
    (A_aff : EuclideanSpace ℝ (Fin (p + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (hΦ_aff : Φ =ᶠ[𝓝 u₀] A_aff)
    {U_chart : Set (EuclideanSpace ℝ (Fin q))} (hU_open : IsOpen U_chart)
    {V_sphere : Set (SphereModel q)} (hV_open : IsOpen V_sphere)
    (hx₀ : (⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩ : SphereModel q) ∈ V_sphere)
    (χ : U_chart ≃ₜ V_sphere)
    (B_aff : EuclideanSpace ℝ (Fin q) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (hβ_aff : ∀ w : U_chart, β (χ w).1 = B_aff w.1)
    (htrans : LinearMap.range A_aff.linear ⊔ LinearMap.range B_aff.linear = ⊤) :
    ∃ W : Set (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))),
      IsOpen W ∧ (u₀, v₀) ∈ W ∧ IsLocalHomeomorphOn (linkingConeMap Φ β hΦ hβ) W := by
  let E₁ := EuclideanSpace ℝ (Fin (p + 1))
  let E₂ := EuclideanSpace ℝ (Fin (q + 1))
  let Eq_chart := EuclideanSpace ℝ (Fin q)
  let E_amb := EuclideanSpace ℝ (Fin m)
  obtain ⟨U₁, hU₁_eq, hU₁_open, hu₀U₁⟩ := _root_.eventually_nhds_iff.mp hΦ_aff
  let U₁' : Set E₁ := Metric.ball 0 1 ∩ U₁
  have hU₁'_open : IsOpen U₁' := Metric.isOpen_ball.inter hU₁_open
  let π_sphere : {v : E₂ | v ≠ 0} → SphereModel q := fun v ↦
    ⟨‖v.1‖⁻¹ • v.1, norm_inv_smul_mem_sphereModel v.2⟩
  have hπ_cont : Continuous π_sphere := Continuous.subtype_mk
    ((Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
      fun v ↦ norm_ne_zero_iff.mpr v.2).smul continuous_subtype_val) _
  let W₂ : Set E₂ := Subtype.val '' (π_sphere ⁻¹' V_sphere)
  have hW₂_open : IsOpen W₂ := isOpen_ne.isOpenMap_subtype_val _ (hV_open.preimage hπ_cont)
  have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hv₀W₂ : v₀ ∈ W₂ := ⟨⟨v₀, hv₀_ne⟩, by
    change π_sphere ⟨v₀, hv₀_ne⟩ ∈ V_sphere
    rwa [show π_sphere ⟨v₀, hv₀_ne⟩ = ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩ from
      Subtype.ext (by simp [π_sphere, hv₀])], rfl⟩
  have hW₂_iff : ∀ v : E₂, v ∈ W₂ ↔ ∃ hv : v ≠ 0, π_sphere ⟨v, hv⟩ ∈ V_sphere := fun v ↦
    ⟨by rintro ⟨⟨v', hv'⟩, hvV, rfl⟩; exact ⟨hv', hvV⟩, fun ⟨hv, hvV⟩ ↦ ⟨⟨v, hv⟩, hvV, rfl⟩⟩
  let θ₂ : (↥(Set.Ioi (0 : ℝ)) × ↥U_chart) ≃ₜ ↥W₂ :=
    { toFun := fun rw_pt ↦ ⟨rw_pt.1.1 • ((χ rw_pt.2).1 : E₂), by
        rw [hW₂_iff]
        have hr_pos : 0 < rw_pt.1.1 := rw_pt.1.2
        have hs_norm : ‖((χ rw_pt.2).1 : E₂)‖ = 1 := mem_sphere_zero_iff_norm.mp (χ rw_pt.2).1.2
        have hv_ne := smul_ne_zero hr_pos.ne' (norm_ne_zero_iff.mp (hs_norm.symm ▸ one_ne_zero))
        refine ⟨hv_ne, ?_⟩
        rw [show π_sphere ⟨rw_pt.1.1 • ((χ rw_pt.2).1 : E₂), hv_ne⟩ = (χ rw_pt.2).1 from
          Subtype.ext (by simp only [π_sphere]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le,
            hs_norm, mul_one, inv_smul_smul₀ hr_pos.ne'])]
        exact (χ rw_pt.2).2⟩
      invFun := fun v ↦
        let hv := (hW₂_iff v.1).mp v.2
        (⟨‖v.1‖, norm_pos_iff.mpr hv.choose⟩, χ.symm ⟨π_sphere ⟨v.1, hv.choose⟩, hv.choose_spec⟩)
      left_inv := fun ⟨⟨r, hr⟩, w⟩ ↦ by
        have hs_norm : ‖((χ w).1 : E₂)‖ = 1 := mem_sphere_zero_iff_norm.mp (χ w).1.2
        have hnorm_rw : ‖r • ((χ w).1 : E₂)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hs_norm, mul_one]
        ext1
        · exact Subtype.ext hnorm_rw
        · have hv_ne := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (hs_norm.symm ▸ one_ne_zero))
          have hπ_mem : π_sphere ⟨r • ((χ w).1 : E₂), hv_ne⟩ = (χ w).1 :=
            Subtype.ext (by simp only [π_sphere]; rw [hnorm_rw, inv_smul_smul₀ hr.ne'])
          have hvW : r • ((χ w).1 : E₂) ∈ W₂ :=
            (hW₂_iff _).mpr ⟨hv_ne, hπ_mem.symm ▸ (χ w).2⟩
          exact (congrArg χ.symm (Subtype.ext hπ_mem :
            (⟨π_sphere ⟨r • ((χ w).1 : E₂), ((hW₂_iff _).mp hvW).choose⟩,
              ((hW₂_iff _).mp hvW).choose_spec⟩ : V_sphere) = χ w)).trans (χ.symm_apply_apply w)
      right_inv := fun ⟨v, hvW⟩ ↦ by
        obtain ⟨hv_ne, hvV⟩ := (hW₂_iff v).mp hvW
        apply Subtype.ext; dsimp only
        rw [congrArg Subtype.val (χ.apply_symm_apply ⟨π_sphere ⟨v, hv_ne⟩, hvV⟩)]
        exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv_ne) v
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (χ.continuous.comp continuous_snd)))
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _
        · refine χ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
          exact hπ_cont.comp (Continuous.subtype_mk continuous_subtype_val _) }
  let Ω_src : Set (E₁ × E₂) := U₁' ×ˢ W₂
  have hΩ_src_open : IsOpen Ω_src := hU₁'_open.prod hW₂_open
  let Ω_param : Set (E₁ × (ℝ × Eq_chart)) := U₁' ×ˢ (Set.Ioi (0 : ℝ) ×ˢ U_chart)
  have hΩ_param_open : IsOpen Ω_param := hU₁'_open.prod (isOpen_Ioi.prod hU_open)
  let Θ : ↥Ω_param ≃ₜ ↥Ω_src :=
    (Homeomorph.Set.prod U₁' (Set.Ioi (0 : ℝ) ×ˢ U_chart)).trans
      (((Homeomorph.refl ↥U₁').prodCongr
        ((Homeomorph.Set.prod (Set.Ioi (0 : ℝ)) U_chart).trans θ₂)).trans
        (Homeomorph.Set.prod U₁' W₂).symm)
  let L : (E₁ × Eq_chart) →ₗ[ℝ] E_amb := A_aff.linear.coprod (-B_aff.linear)
  have hL_surj : Function.Surjective L := LinearMap.range_eq_top.mp <| by
    rw [LinearMap.range_coprod, LinearMap.range_neg, htrans]
  have hfin_eq : Module.finrank ℝ (E₁ × Eq_chart) = Module.finrank ℝ E_amb := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]; omega
  let eL : (E₁ × Eq_chart) ≃L[ℝ] E_amb :=
    (LinearEquiv.ofBijective L
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hL_surj,
        hL_surj⟩).toContinuousLinearEquiv
  have heL_apply : ∀ u w, eL (u, w) = A_aff.linear u - B_aff.linear w := fun u w ↦ by
    change A_aff.linear u + (-B_aff.linear) w = _; simp [sub_eq_add_neg]
  have hA_cont : Continuous A_aff := by
    rw [show ⇑A_aff = fun u ↦ A_aff.linear u + A_aff 0 from
      funext (affineMap_apply_eq_linear_add_zero A_aff)]
    exact A_aff.linear.continuous_of_finiteDimensional.add continuous_const
  have hB_cont : Continuous B_aff := by
    rw [show ⇑B_aff = fun w ↦ B_aff.linear w + B_aff 0 from
      funext (affineMap_apply_eq_linear_add_zero B_aff)]
    exact B_aff.linear.continuous_of_finiteDimensional.add continuous_const
  let M_dom : Set (E₁ × (ℝ × Eq_chart)) := {x | 0 < x.2.1}
  let M_cod : Set (E_amb × ℝ) := {y | -1 < y.2}
  have hM_cod_open : IsOpen M_cod := isOpen_lt continuous_const continuous_snd
  let Ψ_homeo : ↥M_dom ≃ₜ ↥M_cod :=
    { toFun := fun x ↦ ⟨(A_aff x.1.1 - x.1.2.1 • B_aff x.1.2.2, x.1.2.1 - 1), by
        change -1 < x.1.2.1 - 1; have : 0 < x.1.2.1 := x.2; linarith⟩
      invFun := fun y ↦
        let r := y.1.2 + 1
        let p_lin := eL.symm (y.1.1 - A_aff 0 + r • B_aff 0)
        ⟨(p_lin.1, (r, r⁻¹ • p_lin.2)), by
          change 0 < y.1.2 + 1; have : -1 < y.1.2 := y.2; linarith⟩
      left_inv := fun ⟨⟨u, r, w⟩, hr⟩ ↦ by
        change 0 < r at hr; apply Subtype.ext; dsimp only
        have hr_add : r - 1 + 1 = r := sub_add_cancel r 1
        rw [show A_aff u - r • B_aff w - A_aff 0 + (r - 1 + 1) • B_aff 0 = eL (u, r • w) by
          rw [hr_add, affineMap_apply_eq_linear_add_zero A_aff u,
            affineMap_apply_eq_linear_add_zero B_aff w, heL_apply, LinearMap.map_smul]; module,
          eL.symm_apply_apply]
        ext1
        · rfl
        · ext1
          · exact hr_add
          · simp only [hr_add, inv_smul_smul₀ hr.ne']
      right_inv := fun ⟨⟨z, t⟩, ht⟩ ↦ by
        change -1 < t at ht
        have hr : 0 < t + 1 := by linarith
        apply Subtype.ext; dsimp only
        set p_lin := eL.symm (z - A_aff 0 + (t + 1) • B_aff 0)
        have hp_eq : A_aff.linear p_lin.1 - B_aff.linear p_lin.2 =
            z - A_aff 0 + (t + 1) • B_aff 0 := (heL_apply _ _).symm.trans (eL.apply_symm_apply _)
        ext1
        · rw [affineMap_apply_eq_linear_add_zero A_aff p_lin.1,
            affineMap_apply_eq_linear_add_zero B_aff ((t + 1)⁻¹ • p_lin.2),
            LinearMap.map_smul, smul_add, smul_inv_smul₀ hr.ne']
          calc A_aff.linear p_lin.1 + A_aff 0 - (B_aff.linear p_lin.2 + (t + 1) • B_aff 0)
              = (A_aff.linear p_lin.1 - B_aff.linear p_lin.2) + A_aff 0 - (t + 1) • B_aff 0 := by
                abel
            _ = (z - A_aff 0 + (t + 1) • B_aff 0) + A_aff 0 - (t + 1) • B_aff 0 := by rw [hp_eq]
            _ = z := by abel
        · ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (hA_cont.comp (continuous_fst.comp continuous_subtype_val)).sub
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).smul
              (hB_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
        · exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).sub
            continuous_const
      continuous_invFun := by
        have hr_cont : Continuous (fun y : ↥M_cod ↦ y.1.2 + 1) :=
          (continuous_snd.comp continuous_subtype_val).add continuous_const
        have hp_cont : Continuous (fun y : ↥M_cod ↦
            eL.symm (y.1.1 - A_aff 0 + (y.1.2 + 1) • B_aff 0)) :=
          eL.symm.continuous.comp
            (((continuous_fst.comp continuous_subtype_val).sub continuous_const).add
              (hr_cont.smul continuous_const))
        refine Continuous.subtype_mk ((continuous_fst.comp hp_cont).prodMk (hr_cont.prodMk ?_)) _
        refine (hr_cont.inv₀ fun y ↦ ?_).smul (continuous_snd.comp hp_cont)
        have : -1 < y.1.2 := y.2; linarith }
  have hΩ_sub : Ω_param ⊆ M_dom := fun _ hx ↦ hx.2.1
  have hincl_open : Topology.IsOpenEmbedding (Set.inclusion hΩ_sub) :=
    ⟨Topology.IsEmbedding.inclusion hΩ_sub, by
      rw [show Set.range (Set.inclusion hΩ_sub) = Subtype.val ⁻¹' Ω_param by
        ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩⟩]
      exact hΩ_param_open.preimage continuous_subtype_val⟩
  have hcomp_open : Topology.IsOpenEmbedding
      (Subtype.val ∘ Ψ_homeo ∘ Set.inclusion hΩ_sub ∘ Θ.symm) :=
    hM_cod_open.isOpenEmbedding_subtypeVal.comp
      (Ψ_homeo.isOpenEmbedding.comp (hincl_open.comp Θ.symm.isOpenEmbedding))
  have hdom_eq : Ω_src.domRestrict (linkingConeMap Φ β hΦ hβ) =
      Subtype.val ∘ Ψ_homeo ∘ Set.inclusion hΩ_sub ∘ Θ.symm := by
    funext z; obtain ⟨⟨⟨u, r, w⟩, hx_mem⟩, rfl⟩ := Θ.surjective z
    have hΘ : (Θ ⟨(u, r, w), hx_mem⟩ : E₁ × E₂) = (u, r • ((χ ⟨w, hx_mem.2.2⟩).1 : E₂)) := rfl
    change linkingConeMap Φ β hΦ hβ (Θ ⟨(u, r, w), hx_mem⟩) =
      (Ψ_homeo (Set.inclusion hΩ_sub (Θ.symm (Θ ⟨(u, r, w), hx_mem⟩)))).1
    rw [Θ.symm_apply_apply, hΘ, linkingConeMap_apply]; dsimp only
    rw [hU₁_eq u hx_mem.1.2, radialCone_smul_nonneg β (le_of_lt hx_mem.2.1), radialCone_coe_sphere,
      hβ_aff ⟨w, hx_mem.2.2⟩, norm_smul, Real.norm_of_nonneg (le_of_lt hx_mem.2.1),
      mem_sphere_zero_iff_norm.mp (χ ⟨w, hx_mem.2.2⟩).1.2, mul_one,
      max_eq_left (mem_ball_zero_iff.mp hx_mem.1.1).le]; rfl
  rw [← hdom_eq] at hcomp_open
  refine ⟨Ω_src, hΩ_src_open, ⟨⟨mem_ball_zero_iff.mpr hu₀, hu₀U₁⟩, hv₀W₂⟩, ?_⟩
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  exact fun z hz ↦ ⟨Ω_src, hΩ_src_open.mem_nhds hz, hcomp_open⟩

/-- Pointwise corollary of `exists_isOpen_isLocalHomeomorphOn_linkingConeMap_of_affine` at
`{(u₀, v₀)}`. -/
theorem isLocalHomeomorphOn_linkingConeMap_of_affine {p q m : ℕ}
    (hm : p + q + 1 = m)
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    {β : SphereModel q → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hβ : Continuous β)
    {u₀ : EuclideanSpace ℝ (Fin (p + 1))} (hu₀ : ‖u₀‖ < 1)
    {v₀ : EuclideanSpace ℝ (Fin (q + 1))} (hv₀ : ‖v₀‖ = 1)
    (A_aff : EuclideanSpace ℝ (Fin (p + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (hΦ_aff : Φ =ᶠ[𝓝 u₀] A_aff)
    {U_chart : Set (EuclideanSpace ℝ (Fin q))} (hU_open : IsOpen U_chart)
    {V_sphere : Set (SphereModel q)} (hV_open : IsOpen V_sphere)
    (hx₀ : (⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩ : SphereModel q) ∈ V_sphere)
    (χ : U_chart ≃ₜ V_sphere)
    (B_aff : EuclideanSpace ℝ (Fin q) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (hβ_aff : ∀ w : U_chart, β (χ w).1 = B_aff w.1)
    (htrans : LinearMap.range A_aff.linear ⊔ LinearMap.range B_aff.linear = ⊤) :
    IsLocalHomeomorphOn (linkingConeMap Φ β hΦ hβ) {(u₀, v₀)} := by
  obtain ⟨W, _, hW_mem, hW_loc⟩ := exists_isOpen_isLocalHomeomorphOn_linkingConeMap_of_affine
    hm hΦ hβ hu₀ hv₀ A_aff hΦ_aff hU_open hV_open hx₀ χ B_aff hβ_aff htrans
  exact fun z hz ↦ hW_loc z ((mem_singleton_iff.mp hz).symm ▸ hW_mem)

end LocalAffineTransversality

end AlgebraicTopology
