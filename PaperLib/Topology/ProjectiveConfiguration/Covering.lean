/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction
public import TauCeti.LinearAlgebra.Projectivization.UnitSphere
public import TauCeti.Topology.Algebra.Projectivization
public import PaperLib.Topology.ProjectiveConfiguration.Defs

/-!
# Antipodal Sphere Coverings, Co-Orientation Lifting, and Sharpness (under standard Lean axioms)

This module establishes the unconditional two-sheeted `ℤˣ`-quotient covering map
`sphereToProjectivization : Metric.sphere (0 : W) 1 → ℙ ℝ W` for any real normed vector space `W`
(finite- or infinite-dimensional), coordinatewise path and relative homotopy lifting from ordered
projective configurations `OrderedConfigurationSpace (ℙ ℝ W) I` to `LinearConfigurationSpace ℝ W I`,
the strand monodromy invariant `strandMonodromy : Path L L → I → ℤˣ`, and four standard Lean axioms
base-case, dimension-sharpness, endpoint-sharpness, and nontrivial-monodromy results.
-/

public section

namespace Topology

open Filter Function Metric Set PaperLib.Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ### 1. Unconditional antipodal sphere covering of `ℙ ℝ W` -/

section SphereCovering

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The unit-sphere projectivization map `π_W : S(W) → ℙ ℝ W` sending each unit vector to its
spanned real projective line, with no finite-dimensionality assumption on `W`. -/
def sphereToProjectivization (u : sphere (0 : W) 1) : ℙ ℝ W :=
  Projectivization.mk ℝ u.1 (ne_zero_of_mem_sphere one_ne_zero u)

theorem sphereToProjectivization_apply (u : sphere (0 : W) 1) :
    sphereToProjectivization u =
      Projectivization.mk ℝ u.1 (ne_zero_of_mem_sphere one_ne_zero u) := by
  rfl

@[fun_prop]
theorem continuous_sphereToProjectivization :
    Continuous (sphereToProjectivization (W := W)) :=
  Projectivization.continuous_mk continuous_subtype_val fun u ↦ ne_zero_of_mem_sphere one_ne_zero u

@[simp]
theorem sphereToProjectivization_neg (u : sphere (0 : W) 1) :
    sphereToProjectivization (-u) = sphereToProjectivization u := by
  rw [sphereToProjectivization_apply, sphereToProjectivization_apply,
    Projectivization.mk_eq_mk_iff']
  exact ⟨-1, by simp⟩

@[simp]
theorem sphereToProjectivization_smul (ε : ℤˣ) (u : sphere (0 : W) 1) :
    sphereToProjectivization (ε • u) = sphereToProjectivization u := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [TauCeti.Sphere.neg_one_smul, sphereToProjectivization_neg]

/-- Two unit vectors in `W` span the same real projective line if and only if they are equal or
antipodal. -/
theorem sphereToProjectivization_eq_iff_eq_or_eq_neg {u v : sphere (0 : W) 1} :
    sphereToProjectivization u = sphereToProjectivization v ↔ u = v ∨ u = -v := by
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [sphereToProjectivization_apply, sphereToProjectivization_apply]
  refine (Projectivization.mk_eq_mk_iff_of_norm_eq_one hu hv).trans ?_
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Two unit vectors span the same real projective line if and only if they lie in the same `ℤˣ`
antipodal orbit. -/
theorem sphereToProjectivization_eq_iff_mem_orbit {u v : sphere (0 : W) 1} :
    sphereToProjectivization u = sphereToProjectivization v ↔ u ∈ MulAction.orbit ℤˣ v := by
  rw [sphereToProjectivization_eq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · subst h; exact ⟨1, one_smul ℤˣ u⟩
    · subst h; exact ⟨-1, TauCeti.Sphere.neg_one_smul v⟩
  · rintro ⟨ε, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Or.inl (one_smul ℤˣ v)
    · exact Or.inr (TauCeti.Sphere.neg_one_smul v)

/-- Radial normalization of a nonzero vector in `W` onto the unit sphere `S(W)`. -/
def radialNormalize (w : {x : W // x ≠ 0}) : sphere (0 : W) 1 :=
  ⟨‖w.1‖⁻¹ • w.1, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm w.2)⟩

@[fun_prop]
theorem continuous_radialNormalize : Continuous (radialNormalize (W := W)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun w ↦ norm_ne_zero_iff.mpr w.2)).smul continuous_subtype_val

@[simp]
theorem sphereToProjectivization_radialNormalize (w : {x : W // x ≠ 0}) :
    sphereToProjectivization (radialNormalize w) = Projectivization.mk' ℝ w := by
  rw [sphereToProjectivization_apply, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨Units.mk0 ‖w.1‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr w.2)), ?_⟩
  rfl

/-- The unit-sphere projectivization map `S(W) → ℙ ℝ W` is a topological quotient map for any real
normed space `W`. -/
theorem isQuotientMap_sphereToProjectivization :
    IsQuotientMap (sphereToProjectivization (W := W)) := by
  refine IsQuotientMap.of_comp continuous_radialNormalize continuous_sphereToProjectivization ?_
  have hcomp : sphereToProjectivization ∘ radialNormalize (W := W) = Projectivization.mk' ℝ := by
    ext w
    exact sphereToProjectivization_radialNormalize w
  rw [hcomp]
  exact Projectivization.isQuotientMap_mk'

/-- **Unconditional antipodal quotient covering**: for any real normed space `W` (not assumed
finite-dimensional or locally compact), `sphereToProjectivization : S(W) → ℙ ℝ W` is a `ℤˣ`-quotient
covering map. -/
theorem isQuotientCoveringMap_sphereToProjectivization :
    IsQuotientCoveringMap (sphereToProjectivization (W := W)) ℤˣ where
  __ := isQuotientMap_sphereToProjectivization
  continuous_const_smul := (inferInstance : ContinuousConstSMul ℤˣ (sphere (0 : W) 1)).1
  apply_eq_iff_mem_orbit := sphereToProjectivization_eq_iff_mem_orbit
  disjoint e := by
    refine ⟨Metric.ball e 1, Metric.ball_mem_nhds e zero_lt_one, fun g hg ↦ ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exfalso
      rcases hg with ⟨y, ⟨x, hx, hyx⟩, hy⟩
      change (-1 : ℤˣ) • x = y at hyx
      rw [TauCeti.Sphere.neg_one_smul] at hyx
      subst hyx
      have hx' : ‖x.1 - e.1‖ < 1 := by
        simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hx
      have hy' : ‖-x.1 - e.1‖ < 1 := by
        simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hy
      have he1 : ‖e.1‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
      have htwo : ‖(2 : ℝ) • e.1‖ = 2 := by
        rw [norm_smul, Real.norm_ofNat, he1, mul_one]
      have hdecomp : (2 : ℝ) • e.1 = -(x.1 - e.1) + -(-x.1 - e.1) := by
        module
      have hle : (2 : ℝ) ≤ ‖x.1 - e.1‖ + ‖-x.1 - e.1‖ := by
        calc
          (2 : ℝ) = ‖(2 : ℝ) • e.1‖ := htwo.symm
          _ = ‖-(x.1 - e.1) + -(-x.1 - e.1)‖ := by rw [hdecomp]
          _ ≤ ‖-(x.1 - e.1)‖ + ‖-(-x.1 - e.1)‖ := norm_add_le _ _
          _ = ‖x.1 - e.1‖ + ‖-x.1 - e.1‖ := by rw [norm_neg, norm_neg]
      linarith

/-- The unit-sphere projectivization map `S(W) → ℙ ℝ W` is a covering map for every real normed
space `W`. -/
theorem isCoveringMap_sphereToProjectivization :
    IsCoveringMap (sphereToProjectivization (W := W)) :=
  isQuotientCoveringMap_sphereToProjectivization.isCoveringMap

/-- Map descended from `sphereToProjectivization` to the antipodal orbit quotient
`S(W) / ℤˣ`. -/
def sphereQuotientToProjectivization :
    MulAction.orbitRel.Quotient ℤˣ (sphere (0 : W) 1) → ℙ ℝ W :=
  Quotient.lift sphereToProjectivization fun _ _ h ↦
    sphereToProjectivization_eq_iff_mem_orbit.mpr h

/-- The antipodal quotient `S(W) / ℤˣ` is homeomorphic to `ℙ ℝ W` for every real normed
space `W`. -/
def sphereQuotientHomeomorphProjectivization :
    MulAction.orbitRel.Quotient ℤˣ (sphere (0 : W) 1) ≃ₜ ℙ ℝ W := by
  let _ : Setoid (sphere (0 : W) 1) := MulAction.orbitRel ℤˣ (sphere (0 : W) 1)
  have hmk : IsQuotientMap
      (Quotient.mk' : sphere (0 : W) 1 → MulAction.orbitRel.Quotient ℤˣ (sphere (0 : W) 1)) :=
    isQuotientMap_quotient_mk'
  have hf_comp : sphereQuotientToProjectivization (W := W) ∘ Quotient.mk' =
      sphereToProjectivization := rfl
  have hf_quot : IsQuotientMap (sphereQuotientToProjectivization (W := W)) :=
    IsQuotientMap.of_comp_isQuotientMap hmk (hf_comp.symm ▸ isQuotientMap_sphereToProjectivization)
  have hf_inj : Injective (sphereQuotientToProjectivization (W := W)) := by
    intro a b hab
    induction a using Quotient.inductionOn with | h u => ?_
    induction b using Quotient.inductionOn with | h v => ?_
    exact Quotient.sound (sphereToProjectivization_eq_iff_mem_orbit.mp hab)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hf_quot, hf_inj⟩).homeomorph
    (sphereQuotientToProjectivization (W := W))

@[simp]
theorem sphereQuotientHomeomorphProjectivization_mk (u : sphere (0 : W) 1) :
    sphereQuotientHomeomorphProjectivization (W := W)
      (Quotient.mk (MulAction.orbitRel ℤˣ (sphere (0 : W) 1)) u) =
      sphereToProjectivization u := by
  change sphereQuotientToProjectivization (Quotient.mk _ u) = sphereToProjectivization u
  rfl

end SphereCovering

/-! ### 2. Unit-sphere lifts, coordinatewise path/homotopy lifting, and strand monodromy -/

section ConfigLifting

variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A unit-sphere (or co-orientation) lift of an ordered projective configuration
`L : OrderedConfigurationSpace (ℙ ℝ W) I`. -/
structure SphereLift (L : OrderedConfigurationSpace (ℙ ℝ W) I) where
  /-- Unit-norm representative chosen for each strand `i : I`. -/
  vec : I → sphere (0 : W) 1
  /-- Each unit vector projects to the corresponding projective point `L i`. -/
  proj_eq : ∀ i, sphereToProjectivization (vec i) = L i

instance {L : OrderedConfigurationSpace (ℙ ℝ W) I} :
    FunLike (SphereLift L) I (sphere (0 : W) 1) :=
  ⟨SphereLift.vec, fun u₁ u₂ h ↦ by cases u₁; cases u₂; congr⟩

@[ext]
theorem SphereLift.ext {L : OrderedConfigurationSpace (ℙ ℝ W) I} {u₁ u₂ : SphereLift L}
    (h : ∀ i, u₁ i = u₂ i) : u₁ = u₂ :=
  DFunLike.ext u₁ u₂ h

@[simp]
theorem SphereLift.mk_apply {L : OrderedConfigurationSpace (ℙ ℝ W) I}
    (v : I → sphere (0 : W) 1) (hv : ∀ i, sphereToProjectivization (v i) = L i) (i : I) :
    (⟨v, hv⟩ : SphereLift L) i = v i := by
  rfl

@[simp]
theorem SphereLift.proj {L : OrderedConfigurationSpace (ℙ ℝ W) I} (u : SphereLift L) (i : I) :
    sphereToProjectivization (u i) = L i :=
  u.proj_eq i

/-- Canonical choice of unit-sphere lift of `L` obtained by normalizing `Projectivization.rep`. -/
def SphereLift.arbitrary (L : OrderedConfigurationSpace (ℙ ℝ W) I) : SphereLift L where
  vec i := radialNormalize ⟨(L i).rep, (L i).rep_ne_zero⟩
  proj_eq i := by
    rw [sphereToProjectivization_radialNormalize, Projectivization.mk'_eq_mk,
      Projectivization.mk_rep]

instance {L : OrderedConfigurationSpace (ℙ ℝ W) I} : Nonempty (SphereLift L) :=
  ⟨SphereLift.arbitrary L⟩

/-- Helper: pairwise linear independence of unit-sphere representatives over distinct points of
`L : OrderedConfigurationSpace (ℙ ℝ W) I`. -/
theorem pairwiseLinearIndependent_of_sphereToProjectivization_eq
    (L : OrderedConfigurationSpace (ℙ ℝ W) I)
    (v : I → sphere (0 : W) 1)
    (hv : ∀ i, sphereToProjectivization (v i) = L i) :
    ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent ℝ ![(v i).1, (v j).1] := by
  intro i j hij
  have hi0 : (v i).1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero (v i)
  have hj0 : (v j).1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero (v j)
  rw [← Projectivization.independent_mk_iff_LinearIndependent (K := ℝ) hi0 hj0,
    Projectivization.independent_pair_iff_ne]
  intro heq
  have hproj : L i = L j := by
    rw [← hv i, ← hv j, sphereToProjectivization_apply, sphereToProjectivization_apply]
    exact heq
  exact hij (L.injective' hproj)

/-- A unit-sphere lift `u : SphereLift L` defines an element of `LinearConfigurationSpace ℝ W I`
whose projectivization is `L`. -/
def SphereLift.toLinearConfig {L : OrderedConfigurationSpace (ℙ ℝ W) I} (u : SphereLift L) :
    LinearConfigurationSpace ℝ W I where
  toFun i := (u i).1
  ne_zero' i := ne_zero_of_mem_sphere one_ne_zero (u i)
  pairwiseLinearIndependent' :=
    pairwiseLinearIndependent_of_sphereToProjectivization_eq L u u.proj

@[simp]
theorem SphereLift.toLinearConfig_apply {L : OrderedConfigurationSpace (ℙ ℝ W) I}
    (u : SphereLift L) (i : I) :
    u.toLinearConfig i = (u i).1 := by
  rfl

@[simp]
theorem SphereLift.toProjectiveConfig_toLinearConfig {L : OrderedConfigurationSpace (ℙ ℝ W) I}
    (u : SphereLift L) :
    u.toLinearConfig.toProjectiveConfig = L := by
  ext i
  rw [LinearConfigurationSpace.toProjectiveConfig_apply]
  have hp := u.proj i
  rw [sphereToProjectivization_apply] at hp
  exact hp

@[simp]
theorem SphereLift.isGenericLinearConfig_toLinearConfig_iff
    {L : OrderedConfigurationSpace (ℙ ℝ W) I} (u : SphereLift L) :
    IsGenericLinearConfig ℝ (u.toLinearConfig : I → W) ↔ IsGenericProjectiveConfig L := by
  rw [← LinearConfigurationSpace.isGenericProjectiveConfig_toProjectiveConfig_iff,
    u.toProjectiveConfig_toLinearConfig]

/-- Continuous projection of an ordered projective configuration onto its `i`-th coordinate. -/
def projectiveCoordMap (i : I) : C(OrderedConfigurationSpace (ℙ ℝ W) I, ℙ ℝ W) where
  toFun L := L i
  continuous_toFun := (continuous_apply i).comp OrderedConfigurationSpace.isInducing_coe.continuous

@[simp]
theorem projectiveCoordMap_apply (i : I) (L : OrderedConfigurationSpace (ℙ ℝ W) I) :
    projectiveCoordMap i L = L i := by
  rfl

/-- Unique lifted path in `S(W)` of the `i`-th strand of a path `β : Path L₀ L₁` starting at
`u₀ i`. -/
def liftCoordPath {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (i : I) : C(unitInterval, sphere (0 : W) 1) :=
  isCoveringMap_sphereToProjectivization.liftPath
    ((projectiveCoordMap i).comp β.toContinuousMap) (u₀ i)
    (by
      change β 0 i = sphereToProjectivization (u₀ i)
      rw [β.source, u₀.proj])

@[simp]
theorem liftCoordPath_zero {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (i : I) :
    liftCoordPath β u₀ i 0 = u₀ i :=
  isCoveringMap_sphereToProjectivization.liftPath_zero _ _ _

@[simp]
theorem sphereToProjectivization_liftCoordPath {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (i : I) (t : unitInterval) :
    sphereToProjectivization (liftCoordPath β u₀ i t) = β t i :=
  congr_fun (isCoveringMap_sphereToProjectivization.liftPath_lifts
    ((projectiveCoordMap i).comp β.toContinuousMap) (u₀ i) _) t

/-- Uniqueness characterization of the lifted `i`-th coordinate path in `S(W)`. -/
theorem eq_liftCoordPath_iff {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (i : I)
    (Γ : C(unitInterval, sphere (0 : W) 1)) :
    Γ = liftCoordPath β u₀ i ↔
      (∀ t, sphereToProjectivization (Γ t) = β t i) ∧ Γ 0 = u₀ i := by
  rw [liftCoordPath, isCoveringMap_sphereToProjectivization.eq_liftPath_iff']
  refine and_congr_left' ⟨fun h t ↦ congr_fun h t, fun h ↦ ?_⟩
  ext t
  exact h t

/-- Terminal unit-sphere lift of `L₁` induced by transporting `u₀ : SphereLift L₀` along
`β : Path L₀ L₁`. -/
def terminalSphereLift {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) : SphereLift L₁ where
  vec i := liftCoordPath β u₀ i 1
  proj_eq i := by
    rw [sphereToProjectivization_liftCoordPath, β.target]

@[simp]
theorem terminalSphereLift_apply {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (i : I) :
    terminalSphereLift β u₀ i = liftCoordPath β u₀ i 1 := by
  rfl

/-- Coordinatewise lift of a continuous path `β : Path L₀ L₁` in
`OrderedConfigurationSpace (ℙ ℝ W) I` starting from `u₀ : SphereLift L₀` to a continuous path in
`LinearConfigurationSpace ℝ W I`. -/
def liftProjectiveConfigPath {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) :
    Path u₀.toLinearConfig (terminalSphereLift β u₀).toLinearConfig where
  toFun t :=
    { toFun := fun i ↦ (liftCoordPath β u₀ i t).1
      ne_zero' := fun i ↦ ne_zero_of_mem_sphere one_ne_zero (liftCoordPath β u₀ i t)
      pairwiseLinearIndependent' :=
        pairwiseLinearIndependent_of_sphereToProjectivization_eq (β t)
          (fun i ↦ liftCoordPath β u₀ i t)
          (fun i ↦ sphereToProjectivization_liftCoordPath β u₀ i t) }
  continuous_toFun :=
    LinearConfigurationSpace.continuous_iff.mpr fun i ↦
      continuous_subtype_val.comp (liftCoordPath β u₀ i).continuous
  source' := by
    ext i
    simp
  target' := by
    ext i
    simp

@[simp]
theorem liftProjectiveConfigPath_apply {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (t : unitInterval) (i : I) :
    liftProjectiveConfigPath β u₀ t i = (liftCoordPath β u₀ i t).1 := by
  rfl

@[simp]
theorem toProjectiveConfig_liftProjectiveConfigPath_apply
    {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (t : unitInterval) :
    (liftProjectiveConfigPath β u₀ t).toProjectiveConfig = β t := by
  ext i
  rw [LinearConfigurationSpace.toProjectiveConfig_apply]
  simpa [liftProjectiveConfigPath_apply, sphereToProjectivization_apply] using
    sphereToProjectivization_liftCoordPath β u₀ i t

@[simp]
theorem terminalSphereLift_refl {L : OrderedConfigurationSpace (ℙ ℝ W) I} (u₀ : SphereLift L) :
    terminalSphereLift (Path.refl L) u₀ = u₀ := by
  apply SphereLift.ext
  intro i
  rw [terminalSphereLift_apply]
  have hconst : ContinuousMap.const unitInterval (u₀ i) = liftCoordPath (Path.refl L) u₀ i := by
    rw [eq_liftCoordPath_iff]
    exact ⟨fun _ ↦ u₀.proj i, rfl⟩
  exact (congr_fun (congrArg DFunLike.coe hconst) 1).symm

theorem terminalSphereLift_trans {L₀ L₁ L₂ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β₁ : Path L₀ L₁) (β₂ : Path L₁ L₂) (u₀ : SphereLift L₀) :
    terminalSphereLift (β₁.trans β₂) u₀ =
      terminalSphereLift β₂ (terminalSphereLift β₁ u₀) := by
  apply SphereLift.ext
  intro i
  rw [terminalSphereLift_apply, terminalSphereLift_apply]
  let p₁ : Path (u₀ i) (terminalSphereLift β₁ u₀ i) :=
    ⟨liftCoordPath β₁ u₀ i, liftCoordPath_zero β₁ u₀ i, rfl⟩
  let p₂ : Path (terminalSphereLift β₁ u₀ i)
      (terminalSphereLift β₂ (terminalSphereLift β₁ u₀) i) :=
    ⟨liftCoordPath β₂ (terminalSphereLift β₁ u₀) i, liftCoordPath_zero _ _ i, rfl⟩
  have hcat : (p₁.trans p₂).toContinuousMap = liftCoordPath (β₁.trans β₂) u₀ i := by
    rw [eq_liftCoordPath_iff]
    refine ⟨fun t ↦ ?_, (p₁.trans p₂).source⟩
    change sphereToProjectivization ((p₁.trans p₂) t) = (β₁.trans β₂) t i
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact sphereToProjectivization_liftCoordPath β₁ u₀ i _
    · exact sphereToProjectivization_liftCoordPath β₂ (terminalSphereLift β₁ u₀) i _
  have h1 := congr_fun (congrArg DFunLike.coe hcat) 1
  simpa [p₁, p₂] using h1.symm

/-- Endpoint-preserving homotopy invariance of the terminal unit-sphere lift. -/
theorem terminalSphereLift_eq_of_homotopic {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    {β₁ β₂ : Path L₀ L₁} (h : β₁.Homotopic β₂) (u₀ : SphereLift L₀) :
    terminalSphereLift β₁ u₀ = terminalSphereLift β₂ u₀ := by
  apply SphereLift.ext
  intro i
  rw [terminalSphereLift_apply, terminalSphereLift_apply]
  rcases h with ⟨H⟩
  have hi : ((projectiveCoordMap i).comp β₁.toContinuousMap).HomotopicRel
      ((projectiveCoordMap i).comp β₂.toContinuousMap) {0, 1} :=
    ⟨H.compContinuousMap (projectiveCoordMap i)⟩
  exact isCoveringMap_sphereToProjectivization.liftPath_apply_one_eq_of_homotopicRel hi (u₀ i) _ _

/-- **Homotopy lifting on ordered projective configurations**: endpoint-preserving homotopic paths
`β₁, β₂ : Path L₀ L₁` lift from any `u₀ : SphereLift L₀` to endpoint-preserving homotopic paths in
`LinearConfigurationSpace ℝ W I`. -/
theorem liftProjectiveConfigPath_homotopic_of_homotopic
    {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    {β₁ β₂ : Path L₀ L₁} (h : β₁.Homotopic β₂) (u₀ : SphereLift L₀) :
    ((liftProjectiveConfigPath β₁ u₀).cast rfl
      (congrArg SphereLift.toLinearConfig (terminalSphereLift_eq_of_homotopic h u₀)).symm).Homotopic
      (liftProjectiveConfigPath β₂ u₀) := by
  rcases h with ⟨H⟩
  let Hi (i : I) :
      ((projectiveCoordMap i).comp β₁.toContinuousMap).HomotopyRel
        ((projectiveCoordMap i).comp β₂.toContinuousMap) {0, 1} :=
    H.compContinuousMap (projectiveCoordMap i)
  let Hlift (i : I) : (liftCoordPath β₁ u₀ i).HomotopyRel (liftCoordPath β₂ u₀ i) {0, 1} :=
    isCoveringMap_sphereToProjectivization.liftHomotopyRel (Hi i)
      ⟨0, Or.inl rfl, by rw [liftCoordPath_zero, liftCoordPath_zero]⟩
      (isCoveringMap_sphereToProjectivization.liftPath_lifts _ _ _)
      (isCoveringMap_sphereToProjectivization.liftPath_lifts _ _ _)
  have hHi0 (i : I) (a : unitInterval) :
      (Hi i).toContinuousMap (0, a) = sphereToProjectivization (liftCoordPath β₁ u₀ i a) :=
    ((Hi i).apply_zero a).trans (sphereToProjectivization_liftCoordPath β₁ u₀ i a).symm
  have hproj (st : unitInterval × unitInterval) (i : I) :
      sphereToProjectivization (Hlift i st) = H st i := by
    have hl := isCoveringMap_sphereToProjectivization.liftHomotopy_lifts (Hi i).toContinuousMap
      (liftCoordPath β₁ u₀ i) (hHi0 i)
    exact congr_fun hl st
  refine ⟨{
    toFun := fun st ↦
      { toFun := fun i ↦ (Hlift i st).1
        ne_zero' := fun i ↦ ne_zero_of_mem_sphere one_ne_zero (Hlift i st)
        pairwiseLinearIndependent' :=
          pairwiseLinearIndependent_of_sphereToProjectivization_eq (H st)
            (fun i ↦ Hlift i st) (hproj st) }
    continuous_toFun :=
      LinearConfigurationSpace.continuous_iff.mpr fun i ↦
        continuous_subtype_val.comp (Hlift i).continuous
    map_zero_left := fun t ↦ by
      ext i
      exact congrArg Subtype.val ((Hlift i).apply_zero t)
    map_one_left := fun t ↦ by
      ext i
      exact congrArg Subtype.val ((Hlift i).apply_one t)
    prop' := fun s t ht ↦ by
      ext i
      rcases ht with rfl | rfl
      · simpa using congrArg Subtype.val ((Hlift i).eq_fst s (Or.inl rfl))
      · simpa using congrArg Subtype.val ((Hlift i).eq_snd s (Or.inr rfl)) }⟩

/-- Equivariance of coordinate path lifting under the deck group `ℤˣ`. -/
theorem smul_liftCoordPath {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) (ε : I → ℤˣ) (i : I) :
    let u₀' : SphereLift L₀ :=
      ⟨fun j ↦ ε j • u₀ j,
        fun j ↦ (sphereToProjectivization_smul (ε j) (u₀ j)).trans (u₀.proj j)⟩
    (⟨fun t ↦ ε i • liftCoordPath β u₀ i t,
      (continuous_const_smul (ε i)).comp (liftCoordPath β u₀ i).continuous⟩ :
      C(unitInterval, sphere (0 : W) 1)) = liftCoordPath β u₀' i := by
  intro u₀'
  rw [eq_liftCoordPath_iff]
  refine ⟨fun t ↦ ?_, ?_⟩
  · change sphereToProjectivization (ε i • liftCoordPath β u₀ i t) = β t i
    rw [sphereToProjectivization_smul, sphereToProjectivization_liftCoordPath]
  · change ε i • liftCoordPath β u₀ i 0 = u₀' i
    rw [liftCoordPath_zero]
    rfl

/-- The `i`-th strand monodromy `μ_i(β) ∈ ℤˣ = {1, -1}` of a closed loop `β : Path L L` in
`OrderedConfigurationSpace (ℙ ℝ W) I`. -/
def strandMonodromy {L : OrderedConfigurationSpace (ℙ ℝ W) I} (β : Path L L) (i : I) : ℤˣ :=
  let u₀ := SphereLift.arbitrary L
  isQuotientCoveringMap_sphereToProjectivization.fiberEquivGroup
    ⟨u₀ i, u₀.proj i⟩
    ⟨terminalSphereLift β u₀ i, (terminalSphereLift β u₀).proj i⟩

/-- Independence of initial lift: for **every** unit-sphere lift `u : SphereLift L`, transporting
`u` around `β : Path L L` multiplies its `i`-th coordinate by `strandMonodromy β i`. -/
theorem terminalSphereLift_loop_eq_strandMonodromy_smul
    {L : OrderedConfigurationSpace (ℙ ℝ W) I} (β : Path L L) (u : SphereLift L) (i : I) :
    terminalSphereLift β u i = strandMonodromy β i • u i := by
  let u₀ := SphereLift.arbitrary L
  let e₀ : sphereToProjectivization ⁻¹' {L i} := ⟨u₀ i, u₀.proj i⟩
  let e₁ : sphereToProjectivization ⁻¹' {L i} :=
    ⟨terminalSphereLift β u₀ i, (terminalSphereLift β u₀).proj i⟩
  have hbase : terminalSphereLift β u₀ i = strandMonodromy β i • u₀ i :=
    (isQuotientCoveringMap_sphereToProjectivization.fiberEquivGroup_smul_self e₀ (e' := e₁)).symm
  have horb : ∀ j, ∃ ε : ℤˣ, ε • u₀ j = u j := fun j ↦
    sphereToProjectivization_eq_iff_mem_orbit.mp ((u.proj j).trans (u₀.proj j).symm)
  choose ε hε using horb
  have hu : u = ⟨fun j ↦ ε j • u₀ j,
      fun j ↦ (sphereToProjectivization_smul (ε j) (u₀ j)).trans (u₀.proj j)⟩ := by
    apply SphereLift.ext
    intro j
    exact (hε j).symm
  have hlift := congr_fun (congrArg DFunLike.coe (smul_liftCoordPath β u₀ ε i)) 1
  rw [terminalSphereLift_apply, hu]
  change liftCoordPath β _ i 1 = _
  rw [← hlift]
  change ε i • terminalSphereLift β u₀ i = strandMonodromy β i • (ε i • u₀ i)
  rw [hbase, smul_comm]

@[simp]
theorem strandMonodromy_refl (L : OrderedConfigurationSpace (ℙ ℝ W) I) (i : I) :
    strandMonodromy (Path.refl L) i = 1 := by
  let u₀ := SphereLift.arbitrary L
  have h := terminalSphereLift_loop_eq_strandMonodromy_smul (Path.refl L) u₀ i
  rw [terminalSphereLift_refl] at h
  exact IsCancelSMul.right_cancel (strandMonodromy (Path.refl L) i) 1 (u₀ i)
    (h.symm.trans (one_smul ℤˣ (u₀ i)).symm)

theorem strandMonodromy_trans {L : OrderedConfigurationSpace (ℙ ℝ W) I}
    (β₁ β₂ : Path L L) (i : I) :
    strandMonodromy (β₁.trans β₂) i = strandMonodromy β₁ i * strandMonodromy β₂ i := by
  let u₀ := SphereLift.arbitrary L
  have h12 := terminalSphereLift_loop_eq_strandMonodromy_smul (β₁.trans β₂) u₀ i
  rw [terminalSphereLift_trans,
    terminalSphereLift_loop_eq_strandMonodromy_smul β₂ (terminalSphereLift β₁ u₀) i,
    terminalSphereLift_loop_eq_strandMonodromy_smul β₁ u₀ i, ← mul_smul, mul_comm] at h12
  exact IsCancelSMul.right_cancel (strandMonodromy (β₁.trans β₂) i)
    (strandMonodromy β₁ i * strandMonodromy β₂ i) (u₀ i) h12.symm

theorem strandMonodromy_eq_of_homotopic {L : OrderedConfigurationSpace (ℙ ℝ W) I}
    {β₁ β₂ : Path L L} (h : β₁.Homotopic β₂) (i : I) :
    strandMonodromy β₁ i = strandMonodromy β₂ i := by
  let u₀ := SphereLift.arbitrary L
  have h1 := terminalSphereLift_loop_eq_strandMonodromy_smul β₁ u₀ i
  have h2 := terminalSphereLift_loop_eq_strandMonodromy_smul β₂ u₀ i
  rw [terminalSphereLift_eq_of_homotopic h u₀] at h1
  exact IsCancelSMul.right_cancel (strandMonodromy β₁ i) (strandMonodromy β₂ i) (u₀ i)
    (h1.symm.trans h2)

end ConfigLifting

/-! ### 3. Base cases (under standard Lean axioms), hypothesis-sharpness counterexamples, and
  nontrivial monodromy -/

section StandardLeanAxiomsWitnesses

/-- **Unconditional low-cardinality base case**: when `Fintype.card I ≤ 2`, every pairwise linearly
independent configuration `α : LinearConfigurationSpace K W I` is `K`-generic under standard Lean
axioms. -/
theorem isGenericLinearConfig_of_card_le_two {K W I : Type*}
    [DivisionRing K] [AddCommGroup W] [Module K W] [Fintype I]
    (hcard : Fintype.card I ≤ 2) (α : LinearConfigurationSpace K W I) :
    IsGenericLinearConfig K (α : I → W) := by
  rw [isGenericLinearConfig_def]
  refine ⟨α.isPairwiseLinearIndependent, fun i j k hij hjk hik ↦ ?_⟩
  have hinj : Injective ![i, j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hik hab).elim
    · exact (hij hab.symm).elim
    · rfl
    · exact (hjk hab).elim
    · exact (hik hab.symm).elim
    · exact (hjk hab.symm).elim
    · rfl
  have h3 : 3 ≤ Fintype.card I := by
    simpa using Fintype.card_le_of_injective ![i, j, k] hinj
  omega

/-- When `Fintype.card I ≤ 2`, every ordered projective configuration is generic under standard Lean
  axioms. -/
theorem isGenericProjectiveConfig_of_card_le_two {K W I : Type*}
    [DivisionRing K] [AddCommGroup W] [Module K W] [Fintype I]
    (hcard : Fintype.card I ≤ 2) (L : OrderedConfigurationSpace (ℙ K W) I) :
    IsGenericProjectiveConfig L := by
  rw [isGenericProjectiveConfig_def]
  intro i j k hij hjk hik
  have hinj : Injective ![i, j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hik hab).elim
    · exact (hij hab.symm).elim
    · rfl
    · exact (hjk hab).elim
    · exact (hik hab.symm).elim
    · exact (hjk hab.symm).elim
    · rfl
  have h3 : 3 ≤ Fintype.card I := by
    simpa using Fintype.card_le_of_injective ![i, j, k] hinj
  omega

/-- **Unconditional standard Lean axioms wall-crossing for `Fintype.card I ≤ 2`**: in any real
  topological
vector space `W` (of arbitrary dimension), every continuous path in
`LinearConfigurationSpace ℝ W I` is itself a single-segment `WallCrossingPath`. -/
theorem exists_wallCrossingPath_of_card_le_two {W I : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [Fintype I]
    (hcard : Fintype.card I ≤ 2) {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) :
    ∃ p : WallCrossingPath α₀ α₁, p.toPath = γ :=
  ⟨.generic γ
      ((isGenericSegment_def γ).mpr fun t ↦ isGenericLinearConfig_of_card_le_two hcard (γ t)),
    WallCrossingPath.toPath_generic _ _⟩

/-- **Dimension-sharpness obstruction**: when `Module.finrank K W ≤ 2` and `3 ≤ Fintype.card I`, no
family `α : I → W` is `K`-generic. -/
theorem not_isGenericLinearConfig_of_finrank_le_two {K W I : Type*}
    [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (hdim : Module.finrank K W ≤ 2) (hcard : 3 ≤ Fintype.card I) (α : I → W) :
    ¬ IsGenericLinearConfig K α := by
  rw [isGenericLinearConfig_def]
  rintro ⟨-, hgen⟩
  have hemb : Nonempty (Fin 3 ↪ I) := by
    have hle : Fintype.card (Fin 3) ≤ Fintype.card I := by simpa using hcard
    exact Function.Embedding.nonempty_of_card_le hle
  rcases hemb with ⟨e⟩
  have hli : LinearIndependent K ![α (e 0), α (e 1), α (e 2)] :=
    hgen (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have h3 : 3 ≤ Module.finrank K W := by
    simpa using hli.fintype_card_le_finrank
  omega

/-- **Dimension-sharpness obstruction for projective configurations**: when
`Module.finrank K W ≤ 2` and `3 ≤ Fintype.card I`, no ordered projective configuration in `ℙ K W`
is generic. -/
theorem not_isGenericProjectiveConfig_of_finrank_le_two {K W I : Type*}
    [DivisionRing K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype I]
    (hdim : Module.finrank K W ≤ 2) (hcard : 3 ≤ Fintype.card I)
    (L : OrderedConfigurationSpace (ℙ K W) I) :
    ¬ IsGenericProjectiveConfig L := by
  rw [isGenericProjectiveConfig_def]
  intro hgen
  have hemb : Nonempty (Fin 3 ↪ I) := by
    have hle : Fintype.card (Fin 3) ≤ Fintype.card I := by simpa using hcard
    exact Function.Embedding.nonempty_of_card_le hle
  rcases hemb with ⟨e⟩
  have hind : Projectivization.Independent ![L (e 0), L (e 1), L (e 2)] :=
    hgen (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hli : LinearIndependent K (Projectivization.rep ∘ ![L (e 0), L (e 1), L (e 2)]) :=
    Projectivization.independent_iff.mp hind
  have h3 : 3 ≤ Module.finrank K W := by
    simpa using hli.fintype_card_le_finrank
  omega

/-- **Endpoint-sharpness obstruction (left)**: if `α₀` is not `ℝ`-generic, then
`WallCrossingPath α₀ α₁` is empty. -/
theorem isEmpty_wallCrossingPath_of_not_isGenericLinearConfig_left {W I : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (hα₀ : ¬ IsGenericLinearConfig ℝ (α₀ : I → W)) :
    IsEmpty (WallCrossingPath α₀ α₁) :=
  ⟨fun p ↦ hα₀ p.isGenericLinearConfig_left⟩

/-- **Endpoint-sharpness obstruction (right)**: if `α₁` is not `ℝ`-generic, then
`WallCrossingPath α₀ α₁` is empty. -/
theorem isEmpty_wallCrossingPath_of_not_isGenericLinearConfig_right {W I : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (hα₁ : ¬ IsGenericLinearConfig ℝ (α₁ : I → W)) :
    IsEmpty (WallCrossingPath α₀ α₁) :=
  ⟨fun p ↦ hα₁ p.isGenericLinearConfig_right⟩

/-- **Nontrivial antipodal monodromy loop in `ℙ ℝ (EuclideanSpace ℝ (Fin 3))`**: the semicircle
`t ↦ (cos(π t), sin(π t), 0)` on the unit sphere projects to a closed loop in
`OrderedConfigurationSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 3))) (Fin 1)` with
`strandMonodromy β 0 = -1`. In particular, closed loops in `OrderedConfigurationSpace (ℙ ℝ W) I`
need not lift to closed loops in `LinearConfigurationSpace ℝ W I`. -/
theorem exists_loop_strandMonodromy_eq_neg_one :
    ∃ (L : OrderedConfigurationSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 3))) (Fin 1))
      (β : Path L L), strandMonodromy β 0 = -1 := by
  let γVec (t : unitInterval) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]
  have hγ_cont : Continuous γVec := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
    · exact continuous_const
  have hγ_mem (t : unitInterval) : γVec t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖γVec t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, γVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ))]
    nlinarith [norm_nonneg (γVec t)]
  let Γ : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun t ↦ ⟨γVec t, hγ_mem t⟩, hγ_cont.subtype_mk hγ_mem⟩
  let LOf (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      OrderedConfigurationSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 3))) (Fin 1) :=
    ⟨fun _ ↦ sphereToProjectivization u, fun i j _ ↦ Subsingleton.elim i j⟩
  have hΓ1 : Γ 1 = (-1 : ℤˣ) • Γ 0 := by
    rw [TauCeti.Sphere.neg_one_smul]
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [Γ, γVec]
  let L₀ := LOf (Γ 0)
  have hL1 : LOf (Γ 1) = L₀ := by
    ext i
    change sphereToProjectivization (Γ 1) = sphereToProjectivization (Γ 0)
    rw [hΓ1, sphereToProjectivization_smul]
  have hβ_cont : Continuous fun t ↦ LOf (Γ t) := by
    rw [OrderedConfigurationSpace.isInducing_coe.continuous_iff]
    exact continuous_pi fun _ ↦ continuous_sphereToProjectivization.comp Γ.continuous
  let β : Path L₀ L₀ :=
    { toFun := fun t ↦ LOf (Γ t)
      continuous_toFun := hβ_cont
      source' := rfl
      target' := hL1 }
  let u₀ : SphereLift L₀ := ⟨fun _ ↦ Γ 0, fun _ ↦ rfl⟩
  have hΓ_lift : Γ = liftCoordPath β u₀ 0 := by
    rw [eq_liftCoordPath_iff]
    exact ⟨fun _ ↦ rfl, rfl⟩
  have hterm : terminalSphereLift β u₀ 0 = (-1 : ℤˣ) • u₀ 0 := by
    change liftCoordPath β u₀ 0 1 = (-1 : ℤˣ) • Γ 0
    rw [← hΓ_lift]
    exact hΓ1
  refine ⟨L₀, β, ?_⟩
  have hmon := terminalSphereLift_loop_eq_strandMonodromy_smul β u₀ 0
  exact IsCancelSMul.right_cancel (strandMonodromy β 0) (-1) (u₀ 0) (hmon.symm.trans hterm)

end StandardLeanAxiomsWitnesses

end

end Topology
