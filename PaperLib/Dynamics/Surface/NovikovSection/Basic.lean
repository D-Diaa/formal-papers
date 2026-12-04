module

public import PaperLib.Dynamics.Torus.AntiPeriodic
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Novikov Planar Sections on the 3-Torus: Lifts, Homology Rank, Foliations, and Regimes

Foundational geometric, differential-topological, and homological infrastructure for S. P. Novikov's
problem of hyperplane sections of triply-periodic surfaces in `ℝ³` (`M ⊆ 𝕋³ = ℝ³ / ℤ³`):

1. **Lattice embedding, torus projection, smooth descent, and periodic lifts**: `intVec`, open
   quotient map `torusProj`, smooth and Morse descent `descendToTorus` with regular-value criterion
   `isRegularValue_descendToTorus_iff`, `zeroSurface`, `periodicLift`, `HasNoHeightLocalExtrema`.
2. **First singular homology pushforward into `H₁(𝕋³; ℤ) ≅ ℤ³` and topological rank**:
   `inclusionHomologyMap`, `inclusionHomologySubmodule`, `inclusionHomologySubgroup`,
   `topologicalRank`, vanishing on balls (`R ≤ 1 / 2`) and compact/bounded injective lifts,
   path-lifting criteria, rank-`3` criterion for path-connected periodic lifts, slab-orthogonality
   criterion, and rank-`2` formula for unimodular orthogonal sublattices.
3. **Planar foliation `ℱ_H(M)`, cylinders, carriers, regimes, and stability zones**: `orthoPlane`,
   `liftedLeaf`, `IsEssentialCylinderLeaf`, `liftedCylinderUnion`, `essentialCylinderUnion`,
   `liftedCylinders`, `torusCylinders`, `nonCylinderComponents`, `liftedCarriers`, `torusCarriers`,
   `HasCappedGenusOne`, regime trichotomy (`IsTrivialRegime`, `IsIntegrableWithSoul`,
   `IsIntegrableFoliation`, `IsChaoticRegime`), and `stabilityZone` / `IsStabilityZoneSoul`.

## Main definitions

- `PaperLib.Dynamics.intVec`, `PaperLib.Dynamics.torusProj`, `PaperLib.Dynamics.descendToTorus`,
  `PaperLib.Dynamics.zeroSurface`, `PaperLib.Dynamics.periodicLift`,
  `PaperLib.Dynamics.HasNoHeightLocalExtrema`
- `PaperLib.Dynamics.inclusionHomologyMap`, `PaperLib.Dynamics.inclusionHomologySubmodule`,
  `PaperLib.Dynamics.inclusionHomologySubgroup`, `PaperLib.Dynamics.topologicalRank`
- `PaperLib.Dynamics.orthoPlane`, `PaperLib.Dynamics.liftedLeaf`,
  `PaperLib.Dynamics.IsEssentialCylinderLeaf`, `PaperLib.Dynamics.liftedCylinderUnion`,
  `PaperLib.Dynamics.essentialCylinderUnion`, `PaperLib.Dynamics.liftedCylinders`,
  `PaperLib.Dynamics.torusCylinders`, `PaperLib.Dynamics.nonCylinderComponents`,
  `PaperLib.Dynamics.liftedCarriers`, `PaperLib.Dynamics.torusCarriers`,
  `PaperLib.Dynamics.HasCappedGenusOne`
- `PaperLib.Dynamics.IsTrivialRegime`, `PaperLib.Dynamics.IsIntegrableWithSoul`,
  `PaperLib.Dynamics.IsIntegrableFoliation`, `PaperLib.Dynamics.IsChaoticRegime`,
  `PaperLib.Dynamics.stabilityZone`, `PaperLib.Dynamics.IsStabilityZoneSoul`

## Main results

- `PaperLib.Dynamics.contMDiff_descendToTorus`, `PaperLib.Dynamics.isMorse_descendToTorus`,
  `PaperLib.Dynamics.isRegularValue_descendToTorus_iff`
- `PaperLib.Dynamics.inclusionHomologySubmodule_eq_bot_of_subset_image_ball`,
  `PaperLib.Dynamics.inclusionHomologySubmodule_torusProj_image_of_isBounded`,
  `PaperLib.Dynamics.mem_inclusionHomologySubgroup_of_joinedIn_periodicLift`,
  `PaperLib.Dynamics.inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift`,
  `PaperLib.Dynamics.inclusionHomologySubgroup_le_of_forall_joinedIn_periodicLift`,
  `PaperLib.Dynamics.inclusionHomologySubgroup_le_orthSubgroup_of_slab_bounded`,
  `PaperLib.Dynamics.topologicalRank_eq_two_of_inclusionHomologySubgroup_eq_orthSubgroup`
- `PaperLib.Dynamics.regime_trichotomy`, `PaperLib.Dynamics.eq_or_eq_neg_of_isIntegrableWithSoul`,
  `PaperLib.Dynamics.isTrivialRegime_smallSphere`,
  `PaperLib.Dynamics.topologicalRank_horizontalTwoTorus`,
  `PaperLib.Dynamics.not_isStabilityZoneSoul_zero`
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open scoped ContDiff Manifold Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝕋³" => UnitAddTorus (Fin 3)

/-! ### Section 1: Lattice Embedding, Unit 3-Torus Projection, Smooth Descent, and Periodic Lifts -/

section TorusProjAndLift

/-- Canonical embedding of an integer triple `z : Fin 3 → ℤ` into `EuclideanSpace ℝ (Fin 3)`. -/
def intVec (z : Fin 3 → ℤ) : E₃ := WithLp.toLp 2 fun i ↦ (z i : ℝ)

lemma intVec_def (z : Fin 3 → ℤ) : intVec z = WithLp.toLp 2 fun i ↦ (z i : ℝ) := by rfl
@[simp, grind =] lemma intVec_apply (z : Fin 3 → ℤ) (i : Fin 3) : intVec z i = (z i : ℝ) := by rfl
@[simp] lemma intVec_zero : intVec 0 = 0 := by ext i; simp [intVec_apply]
@[simp] lemma intVec_add (u v : Fin 3 → ℤ) : intVec (u + v) = intVec u + intVec v := by ext i; simp
@[simp] lemma intVec_neg (z : Fin 3 → ℤ) : intVec (-z) = -intVec z := by ext i; simp [intVec_apply]
@[simp] lemma intVec_sub (u v : Fin 3 → ℤ) : intVec (u - v) = intVec u - intVec v := by ext i; simp
lemma intVec_zsmul (k : ℤ) (z : Fin 3 → ℤ) : intVec (k • z) = (k : ℝ) • intVec z := by
  ext i; simp [intVec_apply]
lemma intVec_nsmul (k : ℕ) (z : Fin 3 → ℤ) : intVec (k • z) = (k : ℝ) • intVec z := by
  ext i; simp [intVec_apply]

/-- The lattice embedding `intVec : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3)` is injective. -/
theorem intVec_injective : Function.Injective intVec := fun z₁ z₂ h ↦ by
  ext i
  have hi : intVec z₁ i = intVec z₂ i := congr_arg (fun y : E₃ ↦ y i) h
  simp only [intVec_apply] at hi; exact_mod_cast hi

@[simp] lemma intVec_eq_zero_iff {z : Fin 3 → ℤ} : intVec z = 0 ↔ z = 0 :=
  ⟨fun h ↦ intVec_injective (h.trans intVec_zero.symm), fun h ↦ h ▸ intVec_zero⟩

/-- The Euclidean inner product of `intVec u` and `intVec v` equals `u ⬝ᵥ v` cast to `ℝ`. -/
theorem inner_intVec_eq_dotProduct (u v : Fin 3 → ℤ) :
    inner ℝ (intVec u) (intVec v) = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, intVec_apply, mul_comm]

/-- The Euclidean inner product `⟨intVec z, x⟩` expands as `∑ i, (z i : ℝ) * x i`. -/
theorem inner_intVec_left (z : Fin 3 → ℤ) (x : E₃) :
    inner ℝ (intVec z) x = ∑ i : Fin 3, (z i : ℝ) * x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, intVec_apply, mul_comm]

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin 3)` to `UnitAddTorus (Fin 3)`. -/
def torusProj (x : E₃) : 𝕋³ := UnitAddTorus.torusMk (WithLp.ofLp x)

lemma torusProj_def (x : E₃) : torusProj x = UnitAddTorus.torusMk (WithLp.ofLp x) := by rfl
@[simp, grind =] lemma torusProj_apply (x : E₃) (i : Fin 3) :
    torusProj x i = (x i : UnitAddCircle) := by rfl
@[simp] lemma torusProj_zero : torusProj 0 = 0 := by ext i; simp
lemma torusProj_add (x y : E₃) : torusProj (x + y) = torusProj x + torusProj y := by ext i; simp
lemma torusProj_neg (x : E₃) : torusProj (-x) = -torusProj x := by ext i; simp
lemma torusProj_sub (x y : E₃) : torusProj (x - y) = torusProj x - torusProj y := by ext i; simp
lemma torusProj_nsmul (m : ℕ) (x : E₃) : torusProj (m • x) = m • torusProj x := by ext i; simp
lemma torusProj_zsmul (m : ℤ) (x : E₃) : torusProj (m • x) = m • torusProj x := by ext i; simp
@[simp] lemma torusProj_intVec (z : Fin 3 → ℤ) : torusProj (intVec z) = 0 := by
  ext i; simp [intVec_apply]
@[simp] lemma torusProj_add_intVec (x : E₃) (z : Fin 3 → ℤ) :
    torusProj (x + intVec z) = torusProj x := by rw [torusProj_add, torusProj_intVec, add_zero]

/-- Two points in `EuclideanSpace ℝ (Fin 3)` have equal image under `torusProj` iff they differ by
an integer lattice vector `intVec z`. -/
theorem torusProj_eq_iff {x y : E₃} :
    torusProj x = torusProj y ↔ ∃ z : Fin 3 → ℤ, y = x + intVec z := by
  rw [torusProj_def, torusProj_def, UnitAddTorus.torusMk_eq_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  · ext i; simpa [intVec_apply] using congr_fun hz i
  · ext i; simpa [intVec_apply] using congr_arg (fun u : E₃ ↦ u i) hz

/-- `torusProj x = 0` iff `x` belongs to the integer lattice `ℤ³`. -/
theorem torusProj_eq_zero_iff {x : E₃} : torusProj x = 0 ↔ ∃ z : Fin 3 → ℤ, x = intVec z := by
  rw [← torusProj_zero, eq_comm, torusProj_eq_iff]; simp

/-- `torusProj` is an open quotient map onto `UnitAddTorus (Fin 3)`. -/
theorem isOpenQuotientMap_torusProj : IsOpenQuotientMap torusProj :=
  UnitAddTorus.isOpenQuotientMap_torusMk.comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isOpenQuotientMap

/-- `torusProj` is continuous. -/
@[fun_prop] theorem continuous_torusProj : Continuous torusProj :=
  isOpenQuotientMap_torusProj.continuous

/-- `torusProj` is surjective. -/
theorem surjective_torusProj : Function.Surjective torusProj :=
  isOpenQuotientMap_torusProj.surjective

/-- Unique descent of a `ℤ³`-periodic function `F : EuclideanSpace ℝ (Fin 3) → ℝ` to `𝕋³`. -/
noncomputable def descendToTorus (F : E₃ → ℝ)
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (q : 𝕋³) : ℝ :=
  Quotient.liftOn (Quotient.mk (Setoid.ker torusProj) (surjective_torusProj q).choose) F
    (fun x y hxy ↦ by obtain ⟨z, hz⟩ := torusProj_eq_iff.mp hxy; rw [hz, hf z x])

lemma descendToTorus_def (F : E₃ → ℝ) (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z))
    (q : 𝕋³) : descendToTorus F hf q = F (surjective_torusProj q).choose := by rfl

/-- Evaluating `descendToTorus F hf` at `torusProj x` recovers `F x`. -/
@[simp] theorem descendToTorus_torusProj {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (x : E₃) :
    descendToTorus F hf (torusProj x) = F x := by
  rw [descendToTorus_def]
  obtain ⟨z, hz⟩ := torusProj_eq_iff.mp (surjective_torusProj (torusProj x)).choose_spec.symm
  rw [hz, hf z x]

/-- Evaluating `descendToTorus F hf` at `UnitAddTorus.torusMk y` recovers `F (WithLp.toLp 2 y)`. -/
theorem descendToTorus_torusMk {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (y : Fin 3 → ℝ) :
    descendToTorus F hf (UnitAddTorus.torusMk y) = F (WithLp.toLp 2 y) :=
  descendToTorus_torusProj hf (WithLp.toLp 2 y)

/-- Uniqueness of the torus descent from `g (torusProj x) = F x`. -/
theorem eq_descendToTorus_of_comp {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) {g : 𝕋³ → ℝ}
    (hg : ∀ x : E₃, g (torusProj x) = F x) : g = descendToTorus F hf := by
  funext q; obtain ⟨x, rfl⟩ := surjective_torusProj q; rw [hg x, descendToTorus_torusProj]

/-- Antiperiodicity of `F` along `v` descends to `(torusProj v)`-antiperiodicity on `𝕋³`. -/
theorem descendToTorus_antiperiodic {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) {v : E₃}
    (hanti : Function.Antiperiodic F v) :
    Function.Antiperiodic (descendToTorus F hf) (torusProj v) := fun q ↦ by
  obtain ⟨x, rfl⟩ := surjective_torusProj q
  rw [← torusProj_add, descendToTorus_torusProj, descendToTorus_torusProj, hanti x]

/-- Near the preferred chart image of `q : 𝕋³`, the coordinate expression of `descendToTorus F hf`
agrees with `y ↦ F (WithLp.toLp 2 y)`. -/
theorem descendToTorus_comp_extChartAt_symm_eventuallyEq {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (q : 𝕋³) :
    descendToTorus F hf ∘ (extChartAt (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) q).symm
      =ᶠ[𝓝 (extChartAt (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) q q)]
      fun y : Fin 3 → ℝ ↦ F (WithLp.toLp 2 y) := by
  filter_upwards [extChartAt_target_mem_nhds (I := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) q]
    with y hy
  rw [TauCeti.extChartAt_pi] at hy ⊢
  have hsymm : (PartialEquiv.pi fun i : Fin 3 ↦ extChartAt 𝓘(ℝ) (q i)).symm y =
      UnitAddTorus.torusMk y := by
    rw [PartialEquiv.pi_symm_apply]
    exact funext fun i ↦ AddCircle.extChartAt_symm_apply (q i) (hy i (mem_univ i))
  rw [Function.comp_apply, hsymm, descendToTorus_torusMk]

/-- A `C^n` `ℤ³`-periodic function `F : EuclideanSpace ℝ (Fin 3) → ℝ` descends to a `C^n` function
on `UnitAddTorus (Fin 3)`. -/
theorem contMDiff_descendToTorus {n : WithTop ℕ∞} {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (hF : ContDiff ℝ n F) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ) n (descendToTorus F hf) := by
  intro q
  let e : (Fin 3 → ℝ) ≃L[ℝ] E₃ := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hcomp : ContDiff ℝ n (fun y : Fin 3 → ℝ ↦ F (WithLp.toLp 2 y)) := hF.comp e.contDiff
  exact TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.2 <|
    ContDiffAt.congr_of_eventuallyEq hcomp.contDiffAt
      (descendToTorus_comp_extChartAt_symm_eventuallyEq hf q)

/-- **Smooth Morse descent to `UnitAddTorus (Fin 3)`**: every smooth `ℤ³`-periodic function on `ℝ³`
with nondegenerate critical points descends to a Morse function on `UnitAddTorus (Fin 3)`. -/
theorem isMorse_descendToTorus {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (hF : ContDiff ℝ ∞ F)
    (hnd : TauCeti.HasNondegenerateCriticalPointsOn F Set.univ) :
    TauCeti.IsMorse (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (descendToTorus F hf) := by
  let mdl := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let e : (Fin 3 → ℝ) ≃L[ℝ] E₃ := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine TauCeti.isMorse_iff.2 ⟨contMDiff_descendToTorus hf hF, fun q hcrit ↦ ?_⟩
  set y₀ : Fin 3 → ℝ := extChartAt mdl q q
  have hev : descendToTorus F hf ∘ (extChartAt mdl q).symm =ᶠ[𝓝 y₀] (F ∘ e) :=
    descendToTorus_comp_extChartAt_symm_eventuallyEq hf q
  rw [hev.fderiv_eq] at hcrit
  have he_inv : (fderiv ℝ (e : (Fin 3 → ℝ) → E₃) y₀).IsInvertible := by
    rw [e.hasFDerivAt.fderiv]; exact ContinuousLinearMap.isInvertible_equiv
  have hF_diff : DifferentiableAt ℝ F (e y₀) := hF.differentiable (by simp) (e y₀)
  have hF_crit : fderiv ℝ F (e y₀) = 0 := by
    rw [(hF_diff.hasFDerivAt.comp y₀ e.hasFDerivAt).fderiv] at hcrit
    ext v; simpa using congr_arg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (e.symm v)) hcrit
  have hF_nd : TauCeti.IsNondegenerateCriticalPoint F (e y₀) :=
    TauCeti.hasNondegenerateCriticalPointsOn_iff.1 hnd (mem_univ _) hF_crit
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  exact (hF_nd.comp e.contDiff.contDiffAt he_inv).congr_of_eventuallyEq hev.symm

/-- For a `C¹` `ℤ³`-periodic function `F : EuclideanSpace ℝ (Fin 3) → ℝ`, `c : ℝ` is a regular
value of `descendToTorus F hf` on `UnitAddTorus (Fin 3)` iff `gradient F x ≠ 0` at every `x` with
`F x = c`. -/
theorem isRegularValue_descendToTorus_iff {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) (hF : ContDiff ℝ 1 F) (c : ℝ) :
    TauCeti.IsRegularValue (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ)
        (descendToTorus F hf) c ↔
      ∀ x : E₃, F x = c → gradient F x ≠ 0 := by
  let mdl := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let e : (Fin 3 → ℝ) ≃L[ℝ] E₃ := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hchart_proj : ∀ q : 𝕋³, torusProj (e (extChartAt mdl q q)) = q := fun q ↦ by
    ext i; rw [torusProj_apply, TauCeti.extChartAt_pi, PartialEquiv.pi_apply]
    exact AddCircle.coe_extChartAt_apply (q i) (mem_extChartAt_source (q i))
  have hmv : ∀ q : 𝕋³,
      mvfderiv mdl (descendToTorus F hf) q = 0 ↔ gradient F (e (extChartAt mdl q q)) = 0 :=
    fun q ↦ by
      set y₀ : Fin 3 → ℝ := extChartAt mdl q q
      have hev : descendToTorus F hf ∘ (extChartAt mdl q).symm =ᶠ[𝓝 y₀] (F ∘ e) :=
        descendToTorus_comp_extChartAt_symm_eventuallyEq hf q
      have hcomp : fderiv ℝ (F ∘ e) y₀ =
          (fderiv ℝ F (e y₀)).comp (e : (Fin 3 → ℝ) →L[ℝ] E₃) :=
        ((hdiff (e y₀)).hasFDerivAt.comp y₀ e.hasFDerivAt).fderiv
      have hmveq : (mvfderiv mdl (descendToTorus F hf) q : (Fin 3 → ℝ) →L[ℝ] ℝ) =
          fderiv ℝ (descendToTorus F hf ∘ (extChartAt mdl q).symm) y₀ :=
        TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
      have hiff0 : mvfderiv mdl (descendToTorus F hf) q = 0 ↔
          fderiv ℝ (descendToTorus F hf ∘ (extChartAt mdl q).symm) y₀ = 0 := by
        rw [← hmveq]; rfl
      rw [hiff0, hev.fderiv_eq, hcomp]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have hf0 : fderiv ℝ F (e y₀) = 0 := by
          ext v; simpa using congr_arg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (e.symm v)) h0
        rw [gradient, hf0, map_zero]
      · have hf0 : fderiv ℝ F (e y₀) = 0 := by rw [← toDual_gradient, h0, map_zero]
        rw [hf0, ContinuousLinearMap.zero_comp]
  rw [TauCeti.isRegularValue_iff]
  refine ⟨fun hreg x hFx ↦ ?_, fun hgrad q hfq ↦ ?_⟩
  · set q := torusProj x
    obtain ⟨z, hz⟩ := torusProj_eq_iff.mp (hchart_proj q)
    rw [hz, (hf z).gradient_add]
    exact (hmv q).not.mp <| TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mp <|
      hreg q (by rw [descendToTorus_torusProj, hFx])
  · exact TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr <| (hmv q).not.mpr <|
      hgrad (e (extChartAt mdl q q)) (by rw [← descendToTorus_torusProj hf, hchart_proj q, hfq])

/-- Zero-level set `{q ∈ 𝕋³ | f q = 0}` of a scalar function on `UnitAddTorus (Fin 3)`. -/
@[expose] def zeroSurface (f : 𝕋³ → ℝ) : Set 𝕋³ := {q | f q = 0}

lemma zeroSurface_def (f : 𝕋³ → ℝ) : zeroSurface f = {q | f q = 0} := by rfl

@[simp, grind =] lemma mem_zeroSurface {f : 𝕋³ → ℝ} {q : 𝕋³} : q ∈ zeroSurface f ↔ f q = 0 := by
  rfl

/-- Periodic lift `torusProj ⁻¹' M ⊆ ℝ³` of a subset `M ⊆ UnitAddTorus (Fin 3)`. -/
def periodicLift (M : Set 𝕋³) : Set E₃ := torusProj ⁻¹' M

lemma periodicLift_def (M : Set 𝕋³) : periodicLift M = torusProj ⁻¹' M := by rfl

@[simp, grind =] lemma mem_periodicLift {M : Set 𝕋³} {x : E₃} :
    x ∈ periodicLift M ↔ torusProj x ∈ M := by rfl

/-- The periodic lift of `zeroSurface f` is `{x | f (torusProj x) = 0}`. -/
theorem periodicLift_zeroSurface (f : 𝕋³ → ℝ) :
    periodicLift (zeroSurface f) = {x | f (torusProj x) = 0} := by rfl

/-- The periodic lift of `zeroSurface (descendToTorus F hf)` is `{x | F x = 0}`. -/
@[simp] theorem periodicLift_zeroSurface_descendToTorus {F : E₃ → ℝ}
    (hf : ∀ z : Fin 3 → ℤ, Function.Periodic F (intVec z)) :
    periodicLift (zeroSurface (descendToTorus F hf)) = {x | F x = 0} := by ext x; simp

/-- `periodicLift M` is invariant under translation by every `intVec z`. -/
theorem translate_intVec_periodicLift (M : Set 𝕋³) (z : Fin 3 → ℤ) :
    (· + intVec z) '' periodicLift M = periodicLift M := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y - intVec z, ?_, sub_add_cancel y (intVec z)⟩⟩
  · rw [← hxy, mem_periodicLift, torusProj_add_intVec]; exact hx
  · rw [mem_periodicLift, sub_eq_add_neg, ← intVec_neg, torusProj_add_intVec]; exact hy

/-- Projecting `periodicLift M` back to `UnitAddTorus (Fin 3)` recovers `M`. -/
@[simp] theorem torusProj_image_periodicLift (M : Set 𝕋³) :
    torusProj '' periodicLift M = M := Set.image_preimage_eq M surjective_torusProj

/-- The periodic lift of a closed subset of `UnitAddTorus (Fin 3)` is closed in `ℝ³`. -/
theorem isClosed_periodicLift_of_isClosed {M : Set 𝕋³} (hM : IsClosed M) :
    IsClosed (periodicLift M) := hM.preimage continuous_torusProj

/-- `torusProj` maps open subsets of `EuclideanSpace ℝ (Fin 3)` to open subsets of `𝕋³`. -/
theorem isOpen_torusProj_image {U : Set E₃} (hU : IsOpen U) : IsOpen (torusProj '' U) :=
  isOpenQuotientMap_torusProj.isOpenMap U hU

/-- Absence of local maxima and local minima of every nonzero linear height function `⟨H, ·⟩` on a
subset `S ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def HasNoHeightLocalExtrema (S : Set E₃) : Prop :=
  ∀ H : E₃, H ≠ 0 → ∀ x ∈ S, ¬ IsLocalMaxOn (inner ℝ H) S x ∧ ¬ IsLocalMinOn (inner ℝ H) S x

lemma hasNoHeightLocalExtrema_def (S : Set E₃) :
    HasNoHeightLocalExtrema S = (∀ H : E₃, H ≠ 0 →
      ∀ x ∈ S, ¬ IsLocalMaxOn (inner ℝ H) S x ∧ ¬ IsLocalMinOn (inner ℝ H) S x) := by rfl

lemma hasNoHeightLocalExtrema_iff {S : Set E₃} :
    HasNoHeightLocalExtrema S ↔ ∀ H : E₃, H ≠ 0 →
      ∀ x ∈ S, ¬ IsLocalMaxOn (inner ℝ H) S x ∧ ¬ IsLocalMinOn (inner ℝ H) S x := by rfl

private lemma isLocalMaxOn_inner_translate_iff (H u : E₃) (S : Set E₃) (x : E₃) :
    IsLocalMaxOn (inner ℝ H) ((· + u) '' S) (x + u) ↔ IsLocalMaxOn (inner ℝ H) S x := by
  simp only [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ⟨fun h y hyx hyS ↦ ?_, fun h z hzx hzS ↦ ?_⟩
  · have hz := @h (y + u) (by rwa [dist_add_right]) ⟨y, hyS, rfl⟩
    simpa [inner_add_right] using hz
  · rcases hzS with ⟨y, hyS, rfl⟩
    have hy := @h y (by rwa [dist_add_right] at hzx) hyS
    simpa [inner_add_right] using hy

private lemma isLocalMinOn_inner_translate_iff (H u : E₃) (S : Set E₃) (x : E₃) :
    IsLocalMinOn (inner ℝ H) ((· + u) '' S) (x + u) ↔ IsLocalMinOn (inner ℝ H) S x := by
  simp only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ⟨fun h y hyx hyS ↦ ?_, fun h z hzx hzS ↦ ?_⟩
  · have hz := @h (y + u) (by rwa [dist_add_right]) ⟨y, hyS, rfl⟩
    simpa [inner_add_right] using hz
  · rcases hzS with ⟨y, hyS, rfl⟩
    have hy := @h y (by rwa [dist_add_right] at hzx) hyS
    simpa [inner_add_right] using hy

/-- Translation invariance of `HasNoHeightLocalExtrema`. -/
theorem hasNoHeightLocalExtrema_translate_iff (S : Set E₃) (u : E₃) :
    HasNoHeightLocalExtrema ((· + u) '' S) ↔ HasNoHeightLocalExtrema S := by
  simp only [hasNoHeightLocalExtrema_iff, mem_image, forall_exists_index, and_imp]
  refine forall₂_congr fun H _ ↦ ⟨fun h x hx ↦ ?_, fun h y x hx hxy ↦ ?_⟩
  · simpa only [isLocalMaxOn_inner_translate_iff, isLocalMinOn_inner_translate_iff] using
      h (x + u) x hx rfl
  · subst hxy
    simpa only [isLocalMaxOn_inner_translate_iff, isLocalMinOn_inner_translate_iff] using h x hx

end TorusProjAndLift

/-! ### Section 2: Homology Pushforward into `H₁(𝕋³; ℤ) ≅ ℤ³` and Topological Rank -/

section HomologyPushforward

/-- First singular homology pushforward `H₁(X; ℤ) →ₗ[ℤ] (Fin 3 → ℤ)` induced by the subspace
inclusion `X ↪ UnitAddTorus (Fin 3)` followed by `TauCeti.torusFirstHomologyEquiv`. -/
noncomputable def inclusionHomologyMap (X : Set 𝕋³) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of ↥X)).homology 1 →ₗ[ℤ] (Fin 3 → ℤ) :=
  (TauCeti.torusFirstHomologyEquiv (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)).toLinearMap.comp
    (HomologicalComplex.homologyMap
      ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥X, 𝕋³)))) 1).hom

lemma inclusionHomologyMap_def (X : Set 𝕋³) :
    inclusionHomologyMap X =
      (TauCeti.torusFirstHomologyEquiv (fun _ : Fin 3 ↦ (1 : ℝ))
        (fun _ ↦ one_ne_zero)).toLinearMap.comp
        (HomologicalComplex.homologyMap
          ((TauCeti.singularChains ℤ).map
            (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥X, 𝕋³)))) 1).hom := by rfl

/-- Image `ℤ`-submodule of `H₁(X; ℤ) → H₁(𝕋³; ℤ) ≅ ℤ³`. -/
noncomputable def inclusionHomologySubmodule (X : Set 𝕋³) : Submodule ℤ (Fin 3 → ℤ) :=
  LinearMap.range (inclusionHomologyMap X)

lemma inclusionHomologySubmodule_def (X : Set 𝕋³) :
    inclusionHomologySubmodule X = LinearMap.range (inclusionHomologyMap X) := by rfl

/-- Image additive subgroup of `H₁(X; ℤ) → H₁(𝕋³; ℤ) ≅ ℤ³`. -/
noncomputable def inclusionHomologySubgroup (X : Set 𝕋³) : AddSubgroup (Fin 3 → ℤ) :=
  (inclusionHomologySubmodule X).toAddSubgroup

lemma inclusionHomologySubgroup_def (X : Set 𝕋³) :
    inclusionHomologySubgroup X = (inclusionHomologySubmodule X).toAddSubgroup := by rfl

@[simp, grind =] lemma mem_inclusionHomologySubgroup_iff {X : Set 𝕋³} {z : Fin 3 → ℤ} :
    z ∈ inclusionHomologySubgroup X ↔ z ∈ inclusionHomologySubmodule X := by rfl

/-- Topological rank `rk(ι_* H₁(X; ℤ)) ∈ {0, 1, 2, 3}` of a subset `X ⊆ UnitAddTorus (Fin 3)`. -/
noncomputable def topologicalRank (X : Set 𝕋³) : ℕ :=
  Module.finrank ℤ (inclusionHomologySubmodule X)

lemma topologicalRank_def (X : Set 𝕋³) :
    topologicalRank X = Module.finrank ℤ (inclusionHomologySubmodule X) := by rfl

/-- `topologicalRank X` is bounded above by `3` for every `X ⊆ UnitAddTorus (Fin 3)`. -/
theorem topologicalRank_le_three (X : Set 𝕋³) : topologicalRank X ≤ 3 := by
  rw [topologicalRank_def]
  exact (Submodule.finrank_le (inclusionHomologySubmodule X)).trans (by simp)

/-- `topologicalRank X = 0` iff `inclusionHomologySubmodule X = ⊥`. -/
@[simp] theorem topologicalRank_eq_zero_iff {X : Set 𝕋³} :
    topologicalRank X = 0 ↔ inclusionHomologySubmodule X = ⊥ := by
  rw [topologicalRank_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact Module.finrank_zero_of_subsingleton⟩
  have hsub : Subsingleton (inclusionHomologySubmodule X) :=
    (Module.finrank_zero_iff (R := ℤ) (M := inclusionHomologySubmodule X)).mp h
  rw [eq_bot_iff]; intro z hz
  exact congr_arg Subtype.val (hsub.elim ⟨z, hz⟩ ⟨0, zero_mem _⟩)

/-- Monotonicity of `inclusionHomologySubmodule` under set inclusion `X ⊆ Y`. -/
theorem inclusionHomologySubmodule_mono {X Y : Set 𝕋³} (hXY : X ⊆ Y) :
    inclusionHomologySubmodule X ≤ inclusionHomologySubmodule Y := by
  rintro z ⟨c, rfl⟩
  let incXY : C(↥X, ↥Y) := ⟨Set.inclusion hXY, continuous_inclusion hXY⟩
  let incY : C(↥Y, 𝕋³) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨ContinuousMap.singularHomologyMap ℤ 1 incXY c, ?_⟩
  rw [inclusionHomologyMap_def, inclusionHomologyMap_def, LinearMap.comp_apply,
    LinearMap.comp_apply]
  exact congr_arg _ (ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 1) incY incXY c).symm

/-- Monotonicity of `inclusionHomologySubgroup` under set inclusion `X ⊆ Y`. -/
theorem inclusionHomologySubgroup_mono {X Y : Set 𝕋³} (hXY : X ⊆ Y) :
    inclusionHomologySubgroup X ≤ inclusionHomologySubgroup Y := inclusionHomologySubmodule_mono hXY

/-- If `X ↪ UnitAddTorus (Fin 3)` lifts continuously to `EuclideanSpace ℝ (Fin 3)`, then
`inclusionHomologySubmodule X = ⊥`. -/
theorem inclusionHomologySubmodule_eq_bot_of_exists_lift {X : Set 𝕋³}
    (hlift : ∃ s : C(↥X, E₃), ∀ q : ↥X, torusProj (s q) = q.1) :
    inclusionHomologySubmodule X = ⊥ := by
  rcases hlift with ⟨s, hs⟩
  rw [eq_bot_iff]; rintro z ⟨c, rfl⟩
  let p : C(E₃, 𝕋³) := ⟨torusProj, continuous_torusProj⟩
  let incX : C(↥X, 𝕋³) := ⟨Subtype.val, continuous_subtype_val⟩
  have hps : p.comp s = incX := ContinuousMap.ext hs
  have hsub : Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of E₃)).homology 1) :=
    inferInstanceAs (Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      (0 + 1)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E₃)))
  have hzero : ContinuousMap.singularHomologyMap ℤ 1 incX c = 0 := by
    rw [← hps, ContinuousMap.singularHomologyMap_comp,
      hsub.elim (ContinuousMap.singularHomologyMap ℤ 1 s c) 0, map_zero]
  rw [inclusionHomologyMap_def, LinearMap.comp_apply]
  change (TauCeti.torusFirstHomologyEquiv _ _) (ContinuousMap.singularHomologyMap ℤ 1 incX c) = 0
  rw [hzero, map_zero]

private lemma injOn_torusProj_ball {x₀ : E₃} {R : ℝ} (hR : R ≤ 1 / 2) :
    Set.InjOn torusProj (Metric.ball x₀ R) := by
  intro x hx y hy hxy
  obtain ⟨z, rfl⟩ := torusProj_eq_iff.mp hxy
  have hdist : ‖intVec z‖ < 1 := by
    have h1 : ‖(x + intVec z) - x₀‖ < R := by simpa [dist_eq_norm] using hy
    have h2 : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hx
    calc ‖intVec z‖ = ‖((x + intVec z) - x₀) - (x - x₀)‖ := congr_arg norm (by abel)
      _ ≤ ‖(x + intVec z) - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < R + R := add_lt_add h1 h2
      _ ≤ 1 := by linarith
  have hz : z = 0 := by
    ext i
    have hi : |(z i : ℝ)| < 1 := (Real.norm_eq_abs _).symm.trans_lt <|
      (PiLp.norm_apply_le (intVec z) i).trans_lt hdist
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
  simp [hz]

/-- Any subset `X ⊆ torusProj '' Metric.ball x₀ R` of radius `R ≤ 1 / 2` has trivial homology image
`inclusionHomologySubmodule X = ⊥` (`torusProj` embeds `Metric.ball x₀ R` homeomorphically). -/
theorem inclusionHomologySubmodule_eq_bot_of_subset_image_ball {X : Set 𝕋³} {x₀ : E₃} {R : ℝ}
    (hR : R ≤ 1 / 2) (hX : X ⊆ torusProj '' Metric.ball x₀ R) :
    inclusionHomologySubmodule X = ⊥ := by
  set B := Metric.ball x₀ R
  have hinj : Set.InjOn torusProj B := injOn_torusProj_ball hR
  let f : B ≃ torusProj '' B := hinj.bijOn_image.equiv torusProj
  have hf_open : IsOpenMap f := by
    intro U hU; obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    refine ⟨torusProj '' (B ∩ W), isOpen_torusProj_image (Metric.isOpen_ball.inter hW), ?_⟩
    ext q; simp only [mem_preimage, mem_image, Subtype.exists]
    exact ⟨fun ⟨y, ⟨hyB, hyW⟩, hyq⟩ ↦ ⟨y, hyB, hyW, Subtype.ext hyq⟩,
      fun ⟨y, hyB, hyW, hyq⟩ ↦ ⟨y, ⟨hyB, hyW⟩, congr_arg Subtype.val hyq⟩⟩
  have hf_cont : Continuous f :=
    continuous_torusProj.continuousOn.mapsToRestrict hinj.bijOn_image.mapsTo
  let e : ↥B ≃ₜ ↥(torusProj '' B) := f.toHomeomorphOfContinuousOpen hf_cont hf_open
  refine inclusionHomologySubmodule_eq_bot_of_exists_lift
    ⟨⟨fun q ↦ (e.symm ⟨q.1, hX q.2⟩).1,
      continuous_subtype_val.comp (e.symm.continuous.comp (continuous_inclusion hX))⟩, fun q ↦ ?_⟩
  exact congr_arg Subtype.val (f.apply_symm_apply ⟨q.1, hX q.2⟩)

/-- Any subset `X ⊆ torusProj '' Metric.ball x₀ R` with `R ≤ 1 / 2` has `topologicalRank X = 0`. -/
theorem topologicalRank_eq_zero_of_subset_image_ball {X : Set 𝕋³} {x₀ : E₃} {R : ℝ}
    (hR : R ≤ 1 / 2) (hX : X ⊆ torusProj '' Metric.ball x₀ R) : topologicalRank X = 0 :=
  topologicalRank_eq_zero_iff.mpr (inclusionHomologySubmodule_eq_bot_of_subset_image_ball hR hX)

/-- If `K ⊆ EuclideanSpace ℝ (Fin 3)` is compact and `torusProj` is injective on `K`, then
`inclusionHomologySubmodule (torusProj '' K) = ⊥`. -/
theorem inclusionHomologySubmodule_torusProj_image_of_isCompact_injOn {K : Set E₃}
    (hK : IsCompact K) (hinj : Set.InjOn torusProj K) :
    inclusionHomologySubmodule (torusProj '' K) = ⊥ := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let f : K ≃ torusProj '' K := hinj.bijOn_image.equiv torusProj
  let e : ↥K ≃ₜ ↥(torusProj '' K) := Continuous.homeoOfEquivCompactToT2 (f := f)
    (continuous_torusProj.continuousOn.mapsToRestrict hinj.bijOn_image.mapsTo)
  refine inclusionHomologySubmodule_eq_bot_of_exists_lift
    ⟨⟨fun q ↦ (e.symm q).1, continuous_subtype_val.comp e.symm.continuous⟩, fun q ↦ ?_⟩
  exact congr_arg Subtype.val (f.apply_symm_apply q)

/-- If `S ⊆ EuclideanSpace ℝ (Fin 3)` is bounded and `torusProj` is injective on `closure S`, then
`inclusionHomologySubmodule (torusProj '' S) = ⊥`. -/
theorem inclusionHomologySubmodule_torusProj_image_of_isBounded {S : Set E₃}
    (hS : Bornology.IsBounded S) (hinj : Set.InjOn torusProj (closure S)) :
    inclusionHomologySubmodule (torusProj '' S) = ⊥ := by
  rw [← le_bot_iff, ← inclusionHomologySubmodule_torusProj_image_of_isCompact_injOn
    hS.isCompact_closure hinj]
  exact inclusionHomologySubmodule_mono (Set.image_mono subset_closure)

/-- If `S ⊆ EuclideanSpace ℝ (Fin 3)` is bounded and `torusProj` is injective on `closure S`, then
`topologicalRank (torusProj '' S) = 0`. -/
theorem topologicalRank_torusProj_image_of_isBounded {S : Set E₃}
    (hS : Bornology.IsBounded S) (hinj : Set.InjOn torusProj (closure S)) :
    topologicalRank (torusProj '' S) = 0 :=
  topologicalRank_eq_zero_iff.mpr
    (inclusionHomologySubmodule_torusProj_image_of_isBounded hS hinj)

private theorem torusFirstHomologyEquiv_projected_path (x₀ : E₃) (z : Fin 3 → ℤ)
    (Γ : Path x₀ (x₀ + intVec z)) :
    TauCeti.torusFirstHomologyEquiv (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
      (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of 𝕋³)
        (TauCeti.HurewiczOne.loopClass
          ((Γ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ z).symm))) = z := by
  let q₀ : 𝕋³ := torusProj x₀
  let σ : Path x₀ (x₀ + intVec z) :=
    { toFun t := x₀ + (t : ℝ) • intVec z, continuous_toFun := by fun_prop,
      source' := by simp, target' := by simp }
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic Γ σ
  have hloop₁ : TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
      ((Γ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ z).symm) =
      TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
        ((σ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ z).symm) :=
    (TauCeti.HurewiczOne.loopClass_eq_iff (X := TopCat.of 𝕋³) _ _).2
      (TauCeti.HurewiczOne.pathChain_sub_mem_boundaries₁_of_homotopy
        (X := TopCat.of 𝕋³) (F.map ⟨torusProj, continuous_torusProj⟩))
  let tr : C(𝕋³, 𝕋³) := ⟨fun q ↦ q₀ + q, by fun_prop⟩
  have hloop₂ : TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
      ((σ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ z).symm) =
      TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
        ((TauCeti.torusLoop (fun _ : Fin 3 ↦ (1 : ℝ)) z).map tr.continuous) := by
    refine TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
    ext i; simp [σ, tr, q₀, intVec_apply, zsmul_eq_mul]
  let Htr : ContinuousMap.Homotopy (ContinuousMap.id 𝕋³) tr :=
    { toFun p := torusProj ((p.1 : ℝ) • x₀) + p.2
      continuous_toFun := (continuous_torusProj.comp (by fun_prop)).add continuous_snd
      map_zero_left q := by simp
      map_one_left q := by simp [tr, q₀] }
  have hHom : HomologicalComplex.homologyMap
      ((TauCeti.singularChains ℤ).map (TopCat.ofHom tr)) 1 =
      HomologicalComplex.homologyMap
        ((TauCeti.singularChains ℤ).map (TopCat.ofHom (ContinuousMap.id 𝕋³))) 1 :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor Htr.symm (ModuleCat.of ℤ ℤ) 1
  have hpush := TauCeti.HurewiczOne.homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom tr)
    (TauCeti.torusLoop (fun _ : Fin 3 ↦ (1 : ℝ)) z)
  rw [hHom, TopCat.ofHom_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    ModuleCat.hom_id, LinearMap.id_apply] at hpush
  rw [hloop₁, hloop₂, ← hpush, TauCeti.torusFirstHomologyEquiv_loopClass]

/-- **Path-to-homology criterion**: if `x₀ ∈ periodicLift X` is joined inside `periodicLift X` to
`x₀ + intVec z`, then `z ∈ inclusionHomologySubgroup X`. -/
theorem mem_inclusionHomologySubgroup_of_joinedIn_periodicLift {X : Set 𝕋³} {x₀ : E₃}
    {z : Fin 3 → ℤ} (hx₀ : x₀ ∈ periodicLift X)
    (hjoin : JoinedIn (periodicLift X) x₀ (x₀ + intVec z)) :
    z ∈ inclusionHomologySubgroup X := by
  obtain ⟨Γ, hΓ⟩ := hjoin
  let q₀ : ↥X := ⟨torusProj x₀, hx₀⟩
  let γ : Path q₀ q₀ :=
    { toFun t := ⟨torusProj (Γ t), hΓ t⟩
      continuous_toFun := (continuous_torusProj.comp Γ.continuous).subtype_mk _
      source' := Subtype.ext (by simp [q₀])
      target' := Subtype.ext (by simp [q₀, torusProj_add_intVec]) }
  let incX : C(↥X, 𝕋³) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of ↥X)
    (TauCeti.HurewiczOne.loopClass (X := TopCat.of ↥X) γ), ?_⟩
  rw [inclusionHomologyMap_def, LinearMap.comp_apply,
    TauCeti.HurewiczOne.homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom incX) γ]
  have heq : TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³) (γ.map incX.continuous) =
      TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
        ((Γ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ z).symm) :=
    TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun _ ↦ rfl
  rw [heq]; exact torusFirstHomologyEquiv_projected_path x₀ z Γ

/-- If `periodicLift M` is nonempty and path-connected, then `inclusionHomologySubmodule M = ⊤`. -/
theorem inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift {M : Set 𝕋³}
    (hne : (periodicLift M).Nonempty) (hpc : IsPathConnected (periodicLift M)) :
    inclusionHomologySubmodule M = ⊤ := by
  rcases hne with ⟨x₀, hx₀⟩
  rw [eq_top_iff]; intro z _
  have hx₁ : x₀ + intVec z ∈ periodicLift M := by
    rw [mem_periodicLift, torusProj_add_intVec]; exact hx₀
  exact mem_inclusionHomologySubgroup_of_joinedIn_periodicLift hx₀ (hpc.joinedIn x₀ hx₀ _ hx₁)

/-- If `periodicLift M` is nonempty and path-connected, then `inclusionHomologySubgroup M = ⊤`. -/
theorem inclusionHomologySubgroup_eq_top_of_isPathConnected_periodicLift {M : Set 𝕋³}
    (hne : (periodicLift M).Nonempty) (hpc : IsPathConnected (periodicLift M)) :
    inclusionHomologySubgroup M = ⊤ := by
  rw [inclusionHomologySubgroup_def,
    inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift hne hpc,
    Submodule.top_toAddSubgroup]

/-- If `periodicLift M` is nonempty and path-connected, then `topologicalRank M = 3`. -/
theorem topologicalRank_eq_three_of_isPathConnected_periodicLift {M : Set 𝕋³}
    (hne : (periodicLift M).Nonempty) (hpc : IsPathConnected (periodicLift M)) :
    topologicalRank M = 3 := by
  rw [topologicalRank_def,
    inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift hne hpc]
  simp

private lemma exists_torusProj_path_lift (γ : C(unitInterval, 𝕋³)) (x₀ : E₃)
    (h0 : γ 0 = torusProj x₀) :
    ∃ Γ : C(unitInterval, E₃), torusProj ∘ Γ = γ ∧ Γ 0 = x₀ := by
  choose Γi hΓi_comp hΓi_zero using fun i : Fin 3 ↦
    (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts
      ⟨fun t ↦ γ t i, (continuous_apply i).comp γ.continuous⟩ (x₀ i) (congr_fun h0 i)
  refine ⟨⟨fun t ↦ WithLp.toLp 2 fun i ↦ Γi i t,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (Γi i).continuous)⟩, ?_, ?_⟩
  · ext t i; exact congr_fun (hΓi_comp i) t
  · ext i; exact hΓi_zero i

/-- **Path-lifting upper-bound criterion**: if `X ⊆ 𝕋³` is path-connected with `x₀ ∈ periodicLift X`
and every `z : Fin 3 → ℤ` with `JoinedIn (periodicLift X) x₀ (x₀ + intVec z)` lies in `G`, then
`inclusionHomologySubgroup X ≤ G`. -/
theorem inclusionHomologySubgroup_le_of_forall_joinedIn_periodicLift {X : Set 𝕋³} {x₀ : E₃}
    {G : AddSubgroup (Fin 3 → ℤ)} (hX : IsPathConnected X) (hx₀ : x₀ ∈ periodicLift X)
    (hG : ∀ z : Fin 3 → ℤ, JoinedIn (periodicLift X) x₀ (x₀ + intVec z) → z ∈ G) :
    inclusionHomologySubgroup X ≤ G := by
  have : PathConnectedSpace (TopCat.of ↥X) := isPathConnected_iff_pathConnectedSpace.mp hX
  let q₀ : TopCat.of ↥X := ⟨torusProj x₀, hx₀⟩
  rintro z ⟨c, rfl⟩
  set a := (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv q₀).symm c
  have hc_eq : TauCeti.HurewiczOne.hurewiczHomologyAddEquiv q₀ a = c :=
    AddEquiv.apply_symm_apply _ c
  revert hc_eq
  induction a using Additive.rec with | ofMul m =>
  induction m using Quot.ind with | mk p =>
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  intro hc_eq
  rw [Group.Abelianization.mk_eq_of,
    TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk] at hc_eq
  let incX : C(↥X, 𝕋³) := ⟨Subtype.val, continuous_subtype_val⟩
  let γT : Path (torusProj x₀) (torusProj x₀) := γ.map incX.continuous
  obtain ⟨Γ₀, hΓ₀_comp, hΓ₀_zero⟩ := exists_torusProj_path_lift γT.toContinuousMap x₀ γT.source
  obtain ⟨w, hw⟩ := torusProj_eq_iff.mp ((congr_fun hΓ₀_comp 1).trans γT.target).symm
  let Γ : Path x₀ (x₀ + intVec w) := { toContinuousMap := Γ₀, source' := hΓ₀_zero, target' := hw }
  have hjoined : JoinedIn (periodicLift X) x₀ (x₀ + intVec w) := ⟨Γ, fun t ↦ by
    rw [mem_periodicLift]; change torusProj (Γ₀ t) ∈ X
    have ht : torusProj (Γ₀ t) = (γ t).1 := congr_fun hΓ₀_comp t
    rw [ht]; exact (γ t).2⟩
  have hw_eq : inclusionHomologyMap X c = w := by
    rw [← hc_eq, inclusionHomologyMap_def, LinearMap.comp_apply,
      TauCeti.HurewiczOne.homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom incX) γ]
    have hl : TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³) (γ.map incX.continuous) =
        TauCeti.HurewiczOne.loopClass (X := TopCat.of 𝕋³)
          ((Γ.map continuous_torusProj).cast rfl (torusProj_add_intVec x₀ w).symm) :=
      TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ by
        have ht : torusProj (Γ₀ t) = incX (γ t) := congr_fun hΓ₀_comp t
        exact ht.symm
    rw [hl]; exact torusFirstHomologyEquiv_projected_path x₀ w Γ
  rw [hw_eq]; exact hG w hjoined

private lemma joinedIn_periodicLift_nsmul {X : Set 𝕋³} {x₀ : E₃} {z : Fin 3 → ℤ}
    (hx₀ : x₀ ∈ periodicLift X) (hj : JoinedIn (periodicLift X) x₀ (x₀ + intVec z)) (n : ℕ) :
    JoinedIn (periodicLift X) x₀ (x₀ + intVec (n • z)) := by
  induction n with
  | zero => simpa using JoinedIn.refl hx₀
  | succ n ih =>
    obtain ⟨Γ, hΓ⟩ := hj
    let u := intVec (n • z)
    let Γ' : Path (x₀ + u) (x₀ + intVec ((n + 1 : ℕ) • z)) :=
      { toFun t := Γ t + u
        continuous_toFun := Γ.continuous.add continuous_const
        source' := by simp
        target' := by
          rw [Γ.target, add_assoc]
          congr 1
          rw [← intVec_add, add_nsmul, one_nsmul, add_comm] }
    refine ih.trans ⟨Γ', fun t ↦ ?_⟩
    change torusProj (Γ t + intVec (n • z)) ∈ X
    rw [torusProj_add_intVec]; exact hΓ t

/-- **Slab-boundedness orthogonality criterion**: if `X ⊆ 𝕋³` is path-connected,
`x₀ ∈ periodicLift X`, and `connectedComponentIn (periodicLift X) x₀` lies inside a slab
`|⟨intVec L, y - x₀⟩| ≤ B`, then `inclusionHomologySubgroup X ≤ Int.orthSubgroup L`. -/
theorem inclusionHomologySubgroup_le_orthSubgroup_of_slab_bounded {X : Set 𝕋³} {x₀ : E₃}
    {L : Fin 3 → ℤ} (hX : IsPathConnected X) (hx₀ : x₀ ∈ periodicLift X)
    (hB : ∃ B : ℝ, ∀ y ∈ connectedComponentIn (periodicLift X) x₀,
      |inner ℝ (intVec L) (y - x₀)| ≤ B) :
    inclusionHomologySubgroup X ≤ Int.orthSubgroup L := by
  rcases hB with ⟨B, hB⟩
  refine inclusionHomologySubgroup_le_of_forall_joinedIn_periodicLift hX hx₀ fun z hz ↦ ?_
  rw [Int.mem_orthSubgroup_iff]; by_contra hne
  have hpos : (0 : ℝ) < |((L ⬝ᵥ z : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 B / |((L ⬝ᵥ z : ℤ) : ℝ)|)
  obtain ⟨Γn, hΓn⟩ := joinedIn_periodicLift_nsmul hx₀ hz n
  have hmem : x₀ + intVec (n • z) ∈ connectedComponentIn (periodicLift X) x₀ :=
    (isPreconnected_range Γn.continuous).subset_connectedComponentIn
      ⟨0, Γn.source⟩ (range_subset_iff.mpr hΓn) ⟨1, Γn.target⟩
  have hle := hB (x₀ + intVec (n • z)) hmem
  rw [add_sub_cancel_left, intVec_nsmul, inner_smul_right, inner_intVec_eq_dotProduct,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  have hlt : B < (n : ℝ) * |((L ⬝ᵥ z : ℤ) : ℝ)| :=
    (le_max_right 0 B).trans_lt <| by
      rw [← div_mul_cancel₀ (max 0 B) hpos.ne']; exact mul_lt_mul_of_pos_right hn hpos
  linarith

/-- If `X ⊆ 𝕋³` is path-connected and a connected component of `periodicLift X` is bounded, then
`inclusionHomologySubmodule X = ⊥`. -/
theorem inclusionHomologySubmodule_eq_bot_of_isBounded_component_periodicLift {X : Set 𝕋³}
    {x₀ : E₃} (hX : IsPathConnected X) (hx₀ : x₀ ∈ periodicLift X)
    (hbdd : Bornology.IsBounded (connectedComponentIn (periodicLift X) x₀)) :
    inclusionHomologySubmodule X = ⊥ := by
  rw [eq_bot_iff]; intro z hz; ext i
  have hle : inclusionHomologySubgroup X ≤ Int.orthSubgroup (Pi.single i 1) := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
    refine inclusionHomologySubgroup_le_orthSubgroup_of_slab_bounded hX hx₀
      ⟨‖intVec (Pi.single i 1)‖ * max 0 R, fun y hy ↦ ?_⟩
    have hyR : ‖y - x₀‖ ≤ max 0 R := (Metric.mem_closedBall.mp (hR hy)).trans (le_max_right 0 R)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
  simpa [Int.mem_orthSubgroup_iff, dotProduct, Pi.single_apply] using hle hz

/-- If `L : Fin 3 → ℤ` is `ℤ`-unimodular and `inclusionHomologySubgroup X = Int.orthSubgroup L`,
then `topologicalRank X = 2`. -/
theorem topologicalRank_eq_two_of_inclusionHomologySubgroup_eq_orthSubgroup {X : Set 𝕋³}
    {L : Fin 3 → ℤ} (hL : Module.IsUnimodular ℤ L)
    (hsub : inclusionHomologySubgroup X = Int.orthSubgroup L) : topologicalRank X = 2 := by
  obtain ⟨z₀, hz₀⟩ := (Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one L).mp hL
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun z := L ⬝ᵥ z, map_add' u v := dotProduct_add L u v,
      map_smul' c z := by rw [dotProduct_smul]; rfl }
  have hker : inclusionHomologySubmodule X = LinearMap.ker φ := by
    apply Submodule.toAddSubgroup_injective
    rw [← inclusionHomologySubgroup_def, hsub]; ext z; simp [φ, Int.mem_orthSubgroup_iff]
  let splitEquiv : (LinearMap.ker φ × ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
    { toFun p := p.1.1 + p.2 • z₀
      map_add' p q := by rw [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' c p := by simp [mul_smul, smul_add]
      invFun v := (⟨v - (φ v) • z₀, LinearMap.mem_ker.mpr (by
        change L ⬝ᵥ (v - (L ⬝ᵥ v) • z₀) = 0
        rw [dotProduct_sub, dotProduct_smul, hz₀, smul_eq_mul, mul_one, sub_self])⟩, φ v)
      left_inv p := by
        rcases p with ⟨⟨u, hu⟩, m⟩
        have hφm : φ (u + m • z₀) = m := by
          change L ⬝ᵥ (u + m • z₀) = m
          rw [dotProduct_add, dotProduct_smul, show L ⬝ᵥ u = 0 from LinearMap.mem_ker.mp hu, hz₀,
            smul_eq_mul, mul_one, zero_add]
        ext : 1
        · apply Subtype.ext; dsimp only; rw [hφm, add_sub_cancel_right]
        · exact hφm
      right_inv v := sub_add_cancel v ((φ v) • z₀) }
  have hprod : Module.finrank ℤ (LinearMap.ker φ) + Module.finrank ℤ ℤ =
      Module.finrank ℤ (Fin 3 → ℤ) := by rw [← Module.finrank_prod, splitEquiv.finrank_eq]
  rw [topologicalRank_def, hker]
  simp only [Module.finrank_self, Module.finrank_fin_fun] at hprod
  omega

end HomologyPushforward

/-! ### Section 3: Planar Foliation `ℱ_H(M)`, Cylinders, Carriers, Regimes, and Stability Zones -/

section PlanarFoliationAndRegimes

/-- Affine plane through `x` orthogonal to `H` in `EuclideanSpace ℝ (Fin 3)`. -/
def orthoPlane (H x : E₃) : Set E₃ := {y | inner ℝ H y = inner ℝ H x}

lemma orthoPlane_def (H x : E₃) : orthoPlane H x = {y | inner ℝ H y = inner ℝ H x} := by rfl

@[simp, grind =] lemma mem_orthoPlane {H x y : E₃} :
    y ∈ orthoPlane H x ↔ inner ℝ H y = inner ℝ H x := by rfl

lemma self_mem_orthoPlane (H x : E₃) : x ∈ orthoPlane H x := by rfl

lemma orthoPlane_eq_of_mem {H x y : E₃} (hy : y ∈ orthoPlane H x) :
    orthoPlane H y = orthoPlane H x := by ext z; simp [mem_orthoPlane.mp hy]

/-- Translating `orthoPlane H x` by `u` gives `orthoPlane H (x + u)`. -/
theorem orthoPlane_translate (H x u : E₃) :
    (· + u) '' orthoPlane H x = orthoPlane H (x + u) := by
  ext z
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ⟨z - u, ?_, sub_add_cancel z u⟩⟩
  · rw [← hyz, mem_orthoPlane, inner_add_right, inner_add_right, mem_orthoPlane.mp hy]
  · rw [mem_orthoPlane, inner_sub_right]
    have hz' : inner ℝ H z = inner ℝ H x + inner ℝ H u := by
      simpa [inner_add_right] using mem_orthoPlane.mp hz
    linarith

/-- Scaling `H` by a nonzero real `c` leaves `orthoPlane H x` unchanged. -/
theorem orthoPlane_smul_left {c : ℝ} (hc : c ≠ 0) (H x : E₃) :
    orthoPlane (c • H) x = orthoPlane H x := by
  ext y; simp [mem_orthoPlane, inner_smul_left, mul_right_inj' hc]

/-- Negating `H` leaves `orthoPlane H x` unchanged. -/
@[simp] theorem orthoPlane_neg_left (H x : E₃) : orthoPlane (-H) x = orthoPlane H x := by
  simpa using orthoPlane_smul_left (neg_ne_zero.mpr one_ne_zero) H x

/-- Lifted leaf of the planar foliation through `x` in `S`: the connected component of `x` in
`S ∩ orthoPlane H x`. -/
noncomputable def liftedLeaf (H : E₃) (S : Set E₃) (x : E₃) : Set E₃ :=
  connectedComponentIn (S ∩ orthoPlane H x) x

lemma liftedLeaf_def (H : E₃) (S : Set E₃) (x : E₃) :
    liftedLeaf H S x = connectedComponentIn (S ∩ orthoPlane H x) x := by rfl

/-- Every `x ∈ S` belongs to its own lifted leaf `liftedLeaf H S x`. -/
theorem mem_liftedLeaf_self {H : E₃} {S : Set E₃} {x : E₃} (hx : x ∈ S) : x ∈ liftedLeaf H S x :=
  mem_connectedComponentIn ⟨hx, self_mem_orthoPlane H x⟩

/-- `liftedLeaf H S x` is contained in `S ∩ orthoPlane H x`. -/
theorem liftedLeaf_subset_inter (H : E₃) (S : Set E₃) (x : E₃) :
    liftedLeaf H S x ⊆ S ∩ orthoPlane H x := connectedComponentIn_subset _ _

/-- `liftedLeaf H S x` is contained in `S`. -/
theorem liftedLeaf_subset (H : E₃) (S : Set E₃) (x : E₃) : liftedLeaf H S x ⊆ S :=
  (liftedLeaf_subset_inter H S x).trans inter_subset_left

/-- For `x ∈ S`, `liftedLeaf H S x` is connected. -/
theorem isConnected_liftedLeaf {H : E₃} {S : Set E₃} {x : E₃} (hx : x ∈ S) :
    IsConnected (liftedLeaf H S x) :=
  isConnected_connectedComponentIn_iff.mpr ⟨hx, self_mem_orthoPlane H x⟩

/-- Any `y ∈ liftedLeaf H S x` defines the same leaf `liftedLeaf H S y = liftedLeaf H S x`. -/
theorem liftedLeaf_eq_of_mem {H : E₃} {S : Set E₃} {x y : E₃} (hy : y ∈ liftedLeaf H S x) :
    liftedLeaf H S y = liftedLeaf H S x := by
  rw [liftedLeaf_def, liftedLeaf_def, orthoPlane_eq_of_mem (liftedLeaf_subset_inter H S x hy).2]
  exact (connectedComponentIn_eq hy).symm

private lemma homeomorph_image_connectedComponentIn {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (s : Set α) (x : α) :
    e '' connectedComponentIn s x = connectedComponentIn (e '' s) (e x) := by
  by_cases hx : x ∈ s
  · apply Subset.antisymm
    · exact ((isConnected_connectedComponentIn_iff.mpr hx).image e e.continuous.continuousOn
        ).isPreconnected.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
        (image_mono (connectedComponentIn_subset s x))
    · have hex : e x ∈ e '' s := ⟨x, hx, rfl⟩
      have hsub := ((isConnected_connectedComponentIn_iff.mpr hex).image e.symm
        e.symm.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨e x, mem_connectedComponentIn hex, e.symm_apply_apply x⟩
        ((image_mono (connectedComponentIn_subset (e '' s) (e x))).trans (e.symm_image_image s).le)
      calc connectedComponentIn (e '' s) (e x)
          = e '' (e.symm '' connectedComponentIn (e '' s) (e x)) := (e.image_symm_image _).symm
        _ ⊆ e '' connectedComponentIn s x := image_mono hsub
  · have hex : e x ∉ e '' s := fun ⟨y, hy, hye⟩ ↦ hx (e.injective hye ▸ hy)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hex, image_empty]

private lemma liftedLeaf_image_add (H u : E₃) (S : Set E₃) (x : E₃) :
    liftedLeaf H ((· + u) '' S) (x + u) = (· + u) '' liftedLeaf H S x := by
  let e := Homeomorph.addRight u
  have hinter : e '' (S ∩ orthoPlane H x) = (e '' S) ∩ orthoPlane H (x + u) := by
    rw [Set.image_inter e.injective]
    change e '' S ∩ ((· + u) '' orthoPlane H x) = (e '' S) ∩ orthoPlane H (x + u)
    rw [orthoPlane_translate]
  rw [liftedLeaf_def, liftedLeaf_def]
  change connectedComponentIn ((e '' S) ∩ orthoPlane H (e x)) (e x) =
    e '' connectedComponentIn (S ∩ orthoPlane H x) x
  rw [homeomorph_image_connectedComponentIn, hinter]; rfl

/-- Translation equivariance of `liftedLeaf` when `(· + u) '' S = S`. -/
theorem liftedLeaf_translate {H u : E₃} {S : Set E₃} (hS : (· + u) '' S = S) (x : E₃) :
    liftedLeaf H S (x + u) = (· + u) '' liftedLeaf H S x := by
  simpa only [hS] using liftedLeaf_image_add H u S x

/-- Scaling `H` by `c ≠ 0` leaves `liftedLeaf H S x` unchanged. -/
theorem liftedLeaf_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (S : Set E₃) (x : E₃) :
    liftedLeaf (c • H) S x = liftedLeaf H S x := by
  rw [liftedLeaf_def, liftedLeaf_def, orthoPlane_smul_left hc]

/-- Negating `H` leaves `liftedLeaf H S x` unchanged. -/
@[simp] theorem liftedLeaf_neg_left (H : E₃) (S : Set E₃) (x : E₃) :
    liftedLeaf (-H) S x = liftedLeaf H S x := by
  rw [liftedLeaf_def, liftedLeaf_def, orthoPlane_neg_left]

/-- A lifted leaf `γ` of `(H, S)` is an *essential compact leaf* (cylinder leaf) if `γ` is a Jordan
curve and every connected component of `S \ γ` in `ℝ³` is unbounded. -/
def IsEssentialCylinderLeaf (H : E₃) (S γ : Set E₃) : Prop :=
  (∃ x ∈ S, γ = liftedLeaf H S x) ∧ TauCeti.IsJordanCurve γ ∧
    ∀ U : Set E₃, (∃ y ∈ S \ γ, U = connectedComponentIn (S \ γ) y) → ¬ Bornology.IsBounded U

lemma isEssentialCylinderLeaf_def (H : E₃) (S γ : Set E₃) :
    IsEssentialCylinderLeaf H S γ =
      ((∃ x ∈ S, γ = liftedLeaf H S x) ∧ TauCeti.IsJordanCurve γ ∧
        ∀ U : Set E₃,
          (∃ y ∈ S \ γ, U = connectedComponentIn (S \ γ) y) → ¬ Bornology.IsBounded U) := by rfl

/-- Every essential cylinder leaf is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem IsEssentialCylinderLeaf.isCompact {H : E₃} {S γ : Set E₃}
    (h : IsEssentialCylinderLeaf H S γ) : IsCompact γ := h.2.1.isCompact

/-- Every essential cylinder leaf is bounded in `EuclideanSpace ℝ (Fin 3)`. -/
theorem IsEssentialCylinderLeaf.isBounded {H : E₃} {S γ : Set E₃}
    (h : IsEssentialCylinderLeaf H S γ) : Bornology.IsBounded γ := h.isCompact.isBounded

/-- Every essential cylinder leaf is nonempty. -/
theorem IsEssentialCylinderLeaf.nonempty {H : E₃} {S γ : Set E₃}
    (h : IsEssentialCylinderLeaf H S γ) : γ.Nonempty := h.2.1.nonempty

private lemma isBounded_image_add_iff (u : E₃) (S : Set E₃) :
    Bornology.IsBounded ((· + u) '' S) ↔ Bornology.IsBounded S := by
  simp only [Metric.isBounded_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, dist_add_right]

private lemma isEssentialCylinderLeaf_image_add_iff (H u : E₃) (S γ : Set E₃) :
    IsEssentialCylinderLeaf H ((· + u) '' S) ((· + u) '' γ) ↔ IsEssentialCylinderLeaf H S γ := by
  let e := Homeomorph.addRight u
  have he_coe : (e : E₃ → E₃) = (· + u) := rfl
  have hdiff : ((· + u) '' S) \ ((· + u) '' γ) = (· + u) '' (S \ γ) :=
    (Set.image_sdiff e.injective S γ).symm
  refine ⟨fun ⟨⟨x', hx', hγ'⟩, hj', hunb'⟩ ↦ ?_, fun ⟨⟨x, hx, hγ⟩, hj, hunb⟩ ↦ ?_⟩
  · rcases hx' with ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx, Set.image_injective.mpr e.injective ?_⟩,
      (TauCeti.isJordanCurve_image_homeomorph_iff e).mp hj', fun U ⟨y, hy, hU⟩ hbdd ↦ ?_⟩
    · rw [he_coe, ← liftedLeaf_image_add, ← hγ']
    · refine hunb' ((· + u) '' U) ⟨y + u, ?_, ?_⟩ ((isBounded_image_add_iff u U).mpr hbdd)
      · rw [hdiff]; exact ⟨y, hy, rfl⟩
      · have hcomp := homeomorph_image_connectedComponentIn e (S \ γ) y
        rw [he_coe, ← hdiff] at hcomp; rw [hU, hcomp]
  · refine ⟨⟨x + u, ⟨x, hx, rfl⟩, by rw [hγ, liftedLeaf_image_add]⟩, hj.image_homeomorph e,
      fun U' ⟨y', hy', hU'⟩ hbdd' ↦ ?_⟩
    rw [hdiff] at hy'; rcases hy' with ⟨y, hy, rfl⟩
    have hcomp := (homeomorph_image_connectedComponentIn e (S \ γ) y).symm
    rw [he_coe, ← hdiff] at hcomp; rw [hcomp] at hU'; subst hU'
    exact hunb (connectedComponentIn (S \ γ) y) ⟨y, hy, rfl⟩
      ((isBounded_image_add_iff u _).mp hbdd')

/-- Translation invariance of `IsEssentialCylinderLeaf` when `(· + u) '' S = S`. -/
theorem isEssentialCylinderLeaf_translate_iff {H u : E₃} {S γ : Set E₃} (hS : (· + u) '' S = S) :
    IsEssentialCylinderLeaf H S ((· + u) '' γ) ↔ IsEssentialCylinderLeaf H S γ := by
  simpa only [hS] using isEssentialCylinderLeaf_image_add_iff H u S γ

/-- Scaling `H` by `c ≠ 0` preserves `IsEssentialCylinderLeaf`. -/
theorem isEssentialCylinderLeaf_smul_left_iff {c : ℝ} (hc : c ≠ 0) (H : E₃) (S γ : Set E₃) :
    IsEssentialCylinderLeaf (c • H) S γ ↔ IsEssentialCylinderLeaf H S γ := by
  simp only [isEssentialCylinderLeaf_def, liftedLeaf_smul_left hc]

/-- Negating `H` preserves `IsEssentialCylinderLeaf`. -/
@[simp] theorem isEssentialCylinderLeaf_neg_left_iff (H : E₃) (S γ : Set E₃) :
    IsEssentialCylinderLeaf (-H) S γ ↔ IsEssentialCylinderLeaf H S γ := by
  simp only [isEssentialCylinderLeaf_def, liftedLeaf_neg_left]

/-- On any `ℤ³`-periodic subset `S ⊆ ℝ³`, `torusProj` is injective on every essential cylinder
leaf `γ` of `S`. -/
theorem IsEssentialCylinderLeaf.injOn_torusProj {H : E₃} {S γ : Set E₃}
    (h : IsEssentialCylinderLeaf H S γ) (hper : ∀ z : Fin 3 → ℤ, (· + intVec z) '' S = S) :
    Set.InjOn torusProj γ := by
  obtain ⟨x, _, rfl⟩ := h.1
  intro y₁ hy₁ y₂ hy₂ hproj
  obtain ⟨z, rfl⟩ := torusProj_eq_iff.mp hproj
  have hleaf₁ : liftedLeaf H S y₁ = liftedLeaf H S x := liftedLeaf_eq_of_mem hy₁
  have hleaf₂ : liftedLeaf H S (y₁ + intVec z) = liftedLeaf H S x := liftedLeaf_eq_of_mem hy₂
  have hinv : (· + intVec z) '' liftedLeaf H S x = liftedLeaf H S x := by
    rw [← hleaf₁, ← liftedLeaf_translate (hper z) y₁, hleaf₂, hleaf₁]
  have hn_mem : ∀ n : ℕ, y₁ + (n : ℝ) • intVec z ∈ liftedLeaf H S x := fun n ↦ by
    induction n with
    | zero => simpa using hy₁
    | succ n ih =>
      have : (y₁ + (n : ℝ) • intVec z) + intVec z ∈ (· + intVec z) '' liftedLeaf H S x :=
        ⟨_, ih, rfl⟩
      rw [hinv] at this; convert this using 1; push_cast; rw [add_smul, one_smul, add_assoc]
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall y₁
  have hz0 : intVec z = 0 := by
    by_contra hne
    have hpos : 0 < ‖intVec z‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 R / ‖intVec z‖)
    have hle : ‖(n : ℝ) • intVec z‖ ≤ R := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR (hn_mem n))
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    have hlt : R < (n : ℝ) * ‖intVec z‖ :=
      (le_max_right 0 R).trans_lt <| by
        rw [← div_mul_cancel₀ (max 0 R) hpos.ne']; exact mul_lt_mul_of_pos_right hn hpos
    linarith
  simp [hz0]

/-- On any `ℤ³`-periodic subset `S ⊆ ℝ³`, `torusProj '' γ` of an essential cylinder leaf `γ` has
trivial homology image in `H₁(𝕋³; ℤ)`. -/
theorem IsEssentialCylinderLeaf.inclusionHomologySubmodule_image_eq_bot {H : E₃} {S γ : Set E₃}
    (h : IsEssentialCylinderLeaf H S γ) (hper : ∀ z : Fin 3 → ℤ, (· + intVec z) '' S = S) :
    inclusionHomologySubmodule (torusProj '' γ) = ⊥ :=
  inclusionHomologySubmodule_torusProj_image_of_isCompact_injOn h.isCompact (h.injOn_torusProj hper)

/-- On `periodicLift M`, `torusProj '' γ` of an essential cylinder leaf `γ` has trivial homology
image `inclusionHomologySubmodule (torusProj '' γ) = ⊥`. -/
theorem IsEssentialCylinderLeaf.inclusionHomologySubmodule_image_periodicLift {H : E₃}
    {M : Set 𝕋³} {γ : Set E₃} (h : IsEssentialCylinderLeaf H (periodicLift M) γ) :
    inclusionHomologySubmodule (torusProj '' γ) = ⊥ :=
  h.inclusionHomologySubmodule_image_eq_bot (translate_intVec_periodicLift M)

/-- Union of open cylindrical neighborhoods of essential compact leaves inside `S ⊆ ℝ³`. -/
def liftedCylinderUnion (H : E₃) (S : Set E₃) : Set E₃ :=
  {x ∈ S | ∃ U : Set E₃,
    IsOpen U ∧ x ∈ U ∧ ∀ y ∈ S ∩ U, IsEssentialCylinderLeaf H S (liftedLeaf H S y)}

lemma liftedCylinderUnion_def (H : E₃) (S : Set E₃) :
    liftedCylinderUnion H S =
      {x ∈ S | ∃ U : Set E₃,
        IsOpen U ∧ x ∈ U ∧ ∀ y ∈ S ∩ U, IsEssentialCylinderLeaf H S (liftedLeaf H S y)} := by rfl

lemma liftedCylinderUnion_subset (H : E₃) (S : Set E₃) : liftedCylinderUnion H S ⊆ S :=
  fun _ hx ↦ hx.1

/-- `liftedCylinderUnion H S` is relatively open in `S`. -/
theorem exists_isOpen_liftedCylinderUnion_eq_inter (H : E₃) (S : Set E₃) :
    ∃ W : Set E₃, IsOpen W ∧ liftedCylinderUnion H S = S ∩ W := by
  refine ⟨⋃₀ {U | IsOpen U ∧ ∀ y ∈ S ∩ U, IsEssentialCylinderLeaf H S (liftedLeaf H S y)},
    isOpen_sUnion fun _ hU ↦ hU.1, ?_⟩
  ext x; simp only [liftedCylinderUnion_def, mem_inter_iff, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨hx, U, hUo, hxU, hy⟩ ↦ ⟨hx, U, ⟨hUo, hy⟩, hxU⟩,
    fun ⟨hx, U, ⟨hUo, hy⟩, hxU⟩ ↦ ⟨hx, U, hUo, hxU, hy⟩⟩

private lemma translate_neg_of_translate_eq {u : E₃} {S : Set E₃} (hS : (· + u) '' S = S) :
    (· + (-u)) '' S = S := by
  conv_lhs => rw [← hS]
  ext x; simp

/-- Translation equivariance of `liftedCylinderUnion H S` under any `u` preserving `S`. -/
theorem liftedCylinderUnion_translate {H u : E₃} {S : Set E₃} (hS : (· + u) '' S = S) :
    (· + u) '' liftedCylinderUnion H S = liftedCylinderUnion H S := by
  have hsub : ∀ v : E₃, (· + v) '' S = S →
      (· + v) '' liftedCylinderUnion H S ⊆ liftedCylinderUnion H S := fun v hv ↦ by
    rintro _ ⟨x, ⟨hxM, U, hUo, hxU, hleaf⟩, rfl⟩
    let e := Homeomorph.addRight v
    refine ⟨hv ▸ ⟨x, hxM, rfl⟩, e '' U, e.isOpenMap U hUo, ⟨x, hxU, rfl⟩, ?_⟩
    rintro _ ⟨hyM, y, hyU, rfl⟩
    have hyM₀ : y ∈ S := by
      have : (y + v) + (-v) ∈ (· + (-v)) '' S := ⟨y + v, hyM, rfl⟩
      simpa [translate_neg_of_translate_eq hv] using this
    change IsEssentialCylinderLeaf H S (liftedLeaf H S (y + v))
    rw [liftedLeaf_translate hv y, isEssentialCylinderLeaf_translate_iff hv]
    exact hleaf y ⟨hyM₀, hyU⟩
  apply Subset.antisymm (hsub u hS)
  intro x hx
  exact ⟨x + (-u), hsub (-u) (translate_neg_of_translate_eq hS) ⟨x, hx, rfl⟩,
    neg_add_cancel_right x u⟩

/-- Scaling `H` by `c ≠ 0` preserves `liftedCylinderUnion`. -/
theorem liftedCylinderUnion_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (S : Set E₃) :
    liftedCylinderUnion (c • H) S = liftedCylinderUnion H S := by
  simp only [liftedCylinderUnion_def, liftedLeaf_smul_left hc,
    isEssentialCylinderLeaf_smul_left_iff hc]

/-- Negating `H` preserves `liftedCylinderUnion`. -/
@[simp] theorem liftedCylinderUnion_neg_left (H : E₃) (S : Set E₃) :
    liftedCylinderUnion (-H) S = liftedCylinderUnion H S := by
  simp only [liftedCylinderUnion_def, liftedLeaf_neg_left, isEssentialCylinderLeaf_neg_left_iff]

/-- Union of essential open cylinders on `M ⊆ UnitAddTorus (Fin 3)`. -/
def essentialCylinderUnion (H : E₃) (M : Set 𝕋³) : Set 𝕋³ :=
  torusProj '' liftedCylinderUnion H (periodicLift M)

lemma essentialCylinderUnion_def (H : E₃) (M : Set 𝕋³) :
    essentialCylinderUnion H M = torusProj '' liftedCylinderUnion H (periodicLift M) := by rfl

/-- `periodicLift (essentialCylinderUnion H M)` equals `liftedCylinderUnion H (periodicLift M)`. -/
@[simp] theorem periodicLift_essentialCylinderUnion (H : E₃) (M : Set 𝕋³) :
    periodicLift (essentialCylinderUnion H M) = liftedCylinderUnion H (periodicLift M) := by
  apply Subset.antisymm
  · rintro x ⟨y, hy, hyx⟩
    obtain ⟨z, rfl⟩ := torusProj_eq_iff.mp hyx
    rw [← liftedCylinderUnion_translate (H := H) (translate_intVec_periodicLift M z)]
    exact ⟨y, hy, rfl⟩
  · exact subset_preimage_image torusProj _

/-- `essentialCylinderUnion H M` is contained in `M`. -/
theorem essentialCylinderUnion_subset (H : E₃) (M : Set 𝕋³) : essentialCylinderUnion H M ⊆ M :=
  (image_mono (liftedCylinderUnion_subset H (periodicLift M))).trans
    (torusProj_image_periodicLift M).le

/-- `essentialCylinderUnion H M` is relatively open in `M`. -/
theorem exists_isOpen_essentialCylinderUnion_eq_inter (H : E₃) (M : Set 𝕋³) :
    ∃ V : Set 𝕋³, IsOpen V ∧ essentialCylinderUnion H M = M ∩ V := by
  obtain ⟨W, hW, hLW⟩ := exists_isOpen_liftedCylinderUnion_eq_inter H (periodicLift M)
  refine ⟨torusProj '' W, isOpen_torusProj_image hW, ?_⟩
  ext q; rw [essentialCylinderUnion_def, hLW]
  refine ⟨fun ⟨x, ⟨hxM, hxW⟩, hxq⟩ ↦ ⟨hxq ▸ hxM, ⟨x, hxW, hxq⟩⟩,
    fun ⟨hqM, x, hxW, hxq⟩ ↦ ⟨x, ⟨?_, hxW⟩, hxq⟩⟩
  rw [mem_periodicLift, hxq]; exact hqM

/-- Scaling `H` by `c ≠ 0` preserves `essentialCylinderUnion`. -/
theorem essentialCylinderUnion_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (M : Set 𝕋³) :
    essentialCylinderUnion (c • H) M = essentialCylinderUnion H M := by
  rw [essentialCylinderUnion_def, essentialCylinderUnion_def, liftedCylinderUnion_smul_left hc]

/-- Negating `H` preserves `essentialCylinderUnion`. -/
@[simp] theorem essentialCylinderUnion_neg_left (H : E₃) (M : Set 𝕋³) :
    essentialCylinderUnion (-H) M = essentialCylinderUnion H M := by
  rw [essentialCylinderUnion_def, essentialCylinderUnion_def, liftedCylinderUnion_neg_left]

/-- Connected components of `liftedCylinderUnion H S` in `ℝ³`. -/
def liftedCylinders (H : E₃) (S : Set E₃) : Set (Set E₃) :=
  {Z | ∃ x ∈ liftedCylinderUnion H S, Z = connectedComponentIn (liftedCylinderUnion H S) x}

lemma liftedCylinders_def (H : E₃) (S : Set E₃) :
    liftedCylinders H S =
      {Z | ∃ x ∈ liftedCylinderUnion H S,
        Z = connectedComponentIn (liftedCylinderUnion H S) x} := by
  rfl
/-- Scaling `H` by `c ≠ 0` preserves `liftedCylinders`. -/
theorem liftedCylinders_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (S : Set E₃) :
    liftedCylinders (c • H) S = liftedCylinders H S := by
  simp only [liftedCylinders_def, liftedCylinderUnion_smul_left hc]
@[simp] theorem liftedCylinders_neg_left (H : E₃) (S : Set E₃) :
    liftedCylinders (-H) S = liftedCylinders H S := by
  simp only [liftedCylinders_def, liftedCylinderUnion_neg_left]

/-- Connected components of `essentialCylinderUnion H M` on `UnitAddTorus (Fin 3)`. -/
def torusCylinders (H : E₃) (M : Set 𝕋³) : Set (Set 𝕋³) :=
  {Z | ∃ q ∈ essentialCylinderUnion H M, Z = connectedComponentIn (essentialCylinderUnion H M) q}
lemma torusCylinders_def (H : E₃) (M : Set 𝕋³) :
    torusCylinders H M =
      {Z | ∃ q ∈ essentialCylinderUnion H M,
        Z = connectedComponentIn (essentialCylinderUnion H M) q} := by rfl
/-- Scaling `H` by `c ≠ 0` preserves `torusCylinders`. -/
theorem torusCylinders_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (M : Set 𝕋³) :
    torusCylinders (c • H) M = torusCylinders H M := by
  simp only [torusCylinders_def, essentialCylinderUnion_smul_left hc]
@[simp] theorem torusCylinders_neg_left (H : E₃) (M : Set 𝕋³) :
    torusCylinders (-H) M = torusCylinders H M := by
  simp only [torusCylinders_def, essentialCylinderUnion_neg_left]

/-- Connected components of `M \ essentialCylinderUnion H M` in `UnitAddTorus (Fin 3)`. -/
def nonCylinderComponents (H : E₃) (M : Set 𝕋³) : Set (Set 𝕋³) :=
  {K | ∃ q ∈ M \ essentialCylinderUnion H M,
    K = connectedComponentIn (M \ essentialCylinderUnion H M) q}
lemma nonCylinderComponents_def (H : E₃) (M : Set 𝕋³) :
    nonCylinderComponents H M =
      {K | ∃ q ∈ M \ essentialCylinderUnion H M,
        K = connectedComponentIn (M \ essentialCylinderUnion H M) q} := by rfl
/-- Scaling `H` by `c ≠ 0` preserves `nonCylinderComponents`. -/
theorem nonCylinderComponents_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (M : Set 𝕋³) :
    nonCylinderComponents (c • H) M = nonCylinderComponents H M := by
  simp only [nonCylinderComponents_def, essentialCylinderUnion_smul_left hc]
@[simp] theorem nonCylinderComponents_neg_left (H : E₃) (M : Set 𝕋³) :
    nonCylinderComponents (-H) M = nonCylinderComponents H M := by
  simp only [nonCylinderComponents_def, essentialCylinderUnion_neg_left]

/-- Connected components of the lifted complement `S \ liftedCylinderUnion H S` in `ℝ³`. -/
def liftedCarriers (H : E₃) (S : Set E₃) : Set (Set E₃) :=
  {T | ∃ x ∈ S \ liftedCylinderUnion H S, T = connectedComponentIn (S \ liftedCylinderUnion H S) x}
lemma liftedCarriers_def (H : E₃) (S : Set E₃) :
    liftedCarriers H S =
      {T | ∃ x ∈ S \ liftedCylinderUnion H S,
        T = connectedComponentIn (S \ liftedCylinderUnion H S) x} := by rfl
/-- Scaling `H` by `c ≠ 0` preserves `liftedCarriers`. -/
theorem liftedCarriers_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (S : Set E₃) :
    liftedCarriers (c • H) S = liftedCarriers H S := by
  simp only [liftedCarriers_def, liftedCylinderUnion_smul_left hc]
@[simp] theorem liftedCarriers_neg_left (H : E₃) (S : Set E₃) :
    liftedCarriers (-H) S = liftedCarriers H S := by
  simp only [liftedCarriers_def, liftedCylinderUnion_neg_left]

/-- Homologically nontrivial non-cylinder components (carriers of open leaves) of `ℱ_H(M)` in
`UnitAddTorus (Fin 3)`. -/
def torusCarriers (H : E₃) (M : Set 𝕋³) : Set (Set 𝕋³) :=
  {K ∈ nonCylinderComponents H M | inclusionHomologySubmodule K ≠ ⊥}
lemma torusCarriers_def (H : E₃) (M : Set 𝕋³) :
    torusCarriers H M = {K ∈ nonCylinderComponents H M | inclusionHomologySubmodule K ≠ ⊥} := by rfl
@[simp, grind =] lemma mem_torusCarriers_iff {H : E₃} {M K : Set 𝕋³} :
    K ∈ torusCarriers H M ↔ K ∈ nonCylinderComponents H M ∧ inclusionHomologySubmodule K ≠ ⊥ := by
  rfl
/-- Scaling `H` by `c ≠ 0` preserves `torusCarriers`. -/
theorem torusCarriers_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (M : Set 𝕋³) :
    torusCarriers (c • H) M = torusCarriers H M := by
  simp only [torusCarriers_def, nonCylinderComponents_smul_left hc]
@[simp] theorem torusCarriers_neg_left (H : E₃) (M : Set 𝕋³) :
    torusCarriers (-H) M = torusCarriers H M := by
  simp only [torusCarriers_def, nonCylinderComponents_neg_left]

/-- A carrier `K ∈ torusCarriers H M` has *capped genus `1`* if it admits a relatively open
collar neighborhood `W = M ∩ U` in `M`, disjoint from all other carriers and with the same
homology image in `H₁(𝕋³; ℤ)`, homeomorphic to a finitely punctured `2`-torus. -/
def HasCappedGenusOne (H : E₃) (M K : Set 𝕋³) : Prop :=
  K ∈ torusCarriers H M ∧
    ∃ W : Set 𝕋³,
      (∃ U : Set 𝕋³, IsOpen U ∧ W = M ∩ U) ∧ K ⊆ W ∧
      (∀ K' ∈ torusCarriers H M, K' ≠ K → Disjoint W K') ∧
      inclusionHomologySubmodule W = inclusionHomologySubmodule K ∧
      ∃ S : Finset (Circle × Circle), S.Nonempty ∧ Nonempty (↥W ≃ₜ ↥((S : Set (Circle × Circle))ᶜ))
lemma hasCappedGenusOne_def (H : E₃) (M K : Set 𝕋³) :
    HasCappedGenusOne H M K =
      (K ∈ torusCarriers H M ∧
        ∃ W : Set 𝕋³,
          (∃ U : Set 𝕋³, IsOpen U ∧ W = M ∩ U) ∧ K ⊆ W ∧
          (∀ K' ∈ torusCarriers H M, K' ≠ K → Disjoint W K') ∧
          inclusionHomologySubmodule W = inclusionHomologySubmodule K ∧
          ∃ S : Finset (Circle × Circle), S.Nonempty ∧
            Nonempty (↥W ≃ₜ ↥((S : Set (Circle × Circle))ᶜ))) := by rfl
/-- Scaling `H` by `c ≠ 0` preserves `HasCappedGenusOne`. -/
theorem hasCappedGenusOne_smul_left_iff {c : ℝ} (hc : c ≠ 0) (H : E₃) (M K : Set 𝕋³) :
    HasCappedGenusOne (c • H) M K ↔ HasCappedGenusOne H M K := by
  simp only [hasCappedGenusOne_def, torusCarriers_smul_left hc]
@[simp] theorem hasCappedGenusOne_neg_left_iff (H : E₃) (M K : Set 𝕋³) :
    HasCappedGenusOne (-H) M K ↔ HasCappedGenusOne H M K := by
  simp only [hasCappedGenusOne_def, torusCarriers_neg_left]

/-- **Trivial regime** of `ℱ_H(M)`: `H ≠ 0` and `torusCarriers H M = ∅`. -/
def IsTrivialRegime (H : E₃) (M : Set 𝕋³) : Prop := H ≠ 0 ∧ torusCarriers H M = ∅
lemma isTrivialRegime_def (H : E₃) (M : Set 𝕋³) :
    IsTrivialRegime H M = (H ≠ 0 ∧ torusCarriers H M = ∅) := by rfl

/-- **Integrable regime with soul `L`**: `H ≠ 0`, `L ∈ ℤ³` is primitive, `torusCarriers H M` is
nonempty, and every carrier `K` has capped genus `1` with `inclusionHomologySubgroup K = Lᗮ`. -/
def IsIntegrableWithSoul (H : E₃) (M : Set 𝕋³) (L : Fin 3 → ℤ) : Prop :=
  H ≠ 0 ∧ Module.IsUnimodular ℤ L ∧ (torusCarriers H M).Nonempty ∧
    ∀ K ∈ torusCarriers H M,
      HasCappedGenusOne H M K ∧ inclusionHomologySubgroup K = Int.orthSubgroup L
lemma isIntegrableWithSoul_def (H : E₃) (M : Set 𝕋³) (L : Fin 3 → ℤ) :
    IsIntegrableWithSoul H M L =
      (H ≠ 0 ∧ Module.IsUnimodular ℤ L ∧ (torusCarriers H M).Nonempty ∧
        ∀ K ∈ torusCarriers H M,
          HasCappedGenusOne H M K ∧ inclusionHomologySubgroup K = Int.orthSubgroup L) := by rfl

/-- **Integrable foliation**: `ℱ_H(M)` is integrable with some primitive soul `L ∈ ℤ³`. -/
def IsIntegrableFoliation (H : E₃) (M : Set 𝕋³) : Prop :=
  ∃ L : Fin 3 → ℤ, IsIntegrableWithSoul H M L
lemma isIntegrableFoliation_def (H : E₃) (M : Set 𝕋³) :
    IsIntegrableFoliation H M = ∃ L : Fin 3 → ℤ, IsIntegrableWithSoul H M L := by rfl

/-- **Chaotic regime** of `ℱ_H(M)`: `H ≠ 0` and the foliation is neither trivial nor integrable. -/
def IsChaoticRegime (H : E₃) (M : Set 𝕋³) : Prop :=
  H ≠ 0 ∧ ¬ IsTrivialRegime H M ∧ ¬ IsIntegrableFoliation H M
lemma isChaoticRegime_def (H : E₃) (M : Set 𝕋³) :
    IsChaoticRegime H M = (H ≠ 0 ∧ ¬ IsTrivialRegime H M ∧ ¬ IsIntegrableFoliation H M) := by rfl

/-- Stability zone `𝒟(L) = {H ∈ ℝ³ | IsIntegrableWithSoul H M L}` associated with `L ∈ ℤ³`. -/
def stabilityZone (M : Set 𝕋³) (L : Fin 3 → ℤ) : Set E₃ := {H | IsIntegrableWithSoul H M L}
lemma stabilityZone_def (M : Set 𝕋³) (L : Fin 3 → ℤ) :
    stabilityZone M L = {H | IsIntegrableWithSoul H M L} := by rfl
@[simp, grind =] lemma mem_stabilityZone_iff {M : Set 𝕋³} {L : Fin 3 → ℤ} {H : E₃} :
    H ∈ stabilityZone M L ↔ IsIntegrableWithSoul H M L := by rfl

/-- `L ∈ ℤ³` is a *stability-zone soul* of `M` if `stabilityZone M L` has nonempty interior. -/
def IsStabilityZoneSoul (M : Set 𝕋³) (L : Fin 3 → ℤ) : Prop :=
  (interior (stabilityZone M L)).Nonempty
lemma isStabilityZoneSoul_def (M : Set 𝕋³) (L : Fin 3 → ℤ) :
    IsStabilityZoneSoul M L = (interior (stabilityZone M L)).Nonempty := by rfl

/-- Mutual exclusivity of `IsTrivialRegime` and `IsIntegrableFoliation`. -/
theorem not_isTrivialRegime_and_isIntegrableFoliation (H : E₃) (M : Set 𝕋³) :
    ¬ (IsTrivialRegime H M ∧ IsIntegrableFoliation H M) := by
  rintro ⟨⟨_, hempty⟩, _, _, _, hne, -⟩; rw [hempty] at hne; exact Set.not_nonempty_empty hne

/-- Mutual exclusivity of `IsTrivialRegime` and `IsChaoticRegime`. -/
theorem not_isTrivialRegime_and_isChaoticRegime (H : E₃) (M : Set 𝕋³) :
    ¬ (IsTrivialRegime H M ∧ IsChaoticRegime H M) := fun ⟨ht, _, hnt, _⟩ ↦ hnt ht

/-- Mutual exclusivity of `IsIntegrableFoliation` and `IsChaoticRegime`. -/
theorem not_isIntegrableFoliation_and_isChaoticRegime (H : E₃) (M : Set 𝕋³) :
    ¬ (IsIntegrableFoliation H M ∧ IsChaoticRegime H M) := fun ⟨hi, _, _, hni⟩ ↦ hni hi

/-- **Regime trichotomy**: for every `H ≠ 0`, `ℱ_H(M)` is trivial, integrable, or chaotic. -/
theorem regime_trichotomy {H : E₃} (hH : H ≠ 0) (M : Set 𝕋³) :
    IsTrivialRegime H M ∨ IsIntegrableFoliation H M ∨ IsChaoticRegime H M := by
  by_cases ht : IsTrivialRegime H M
  · exact Or.inl ht
  · by_cases hi : IsIntegrableFoliation H M
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr ⟨hH, ht, hi⟩)

/-- Every soul `L` of an integrable foliation is `ℤ`-unimodular. -/
theorem IsIntegrableWithSoul.isUnimodular {H : E₃} {M : Set 𝕋³} {L : Fin 3 → ℤ}
    (h : IsIntegrableWithSoul H M L) : Module.IsUnimodular ℤ L := h.2.1

/-- Every stability-zone soul `L` of `M` is `ℤ`-unimodular. -/
theorem IsStabilityZoneSoul.isUnimodular {M : Set 𝕋³} {L : Fin 3 → ℤ}
    (h : IsStabilityZoneSoul M L) : Module.IsUnimodular ℤ L := by
  rcases h with ⟨H, hH⟩; exact (interior_subset hH).isUnimodular

private lemma orthSubgroup_neg (L : Fin 3 → ℤ) : Int.orthSubgroup (-L) = Int.orthSubgroup L := by
  ext z; simp [Int.mem_orthSubgroup_iff]
@[simp] theorem isIntegrableWithSoul_neg_soul_iff {H : E₃} {M : Set 𝕋³} {L : Fin 3 → ℤ} :
    IsIntegrableWithSoul H M (-L) ↔ IsIntegrableWithSoul H M L := by
  simp only [isIntegrableWithSoul_def, Module.isUnimodular_neg_iff, orthSubgroup_neg]
@[simp] theorem stabilityZone_neg (M : Set 𝕋³) (L : Fin 3 → ℤ) :
    stabilityZone M (-L) = stabilityZone M L := by ext H; simp
@[simp] theorem isStabilityZoneSoul_neg_iff {M : Set 𝕋³} {L : Fin 3 → ℤ} :
    IsStabilityZoneSoul M (-L) ↔ IsStabilityZoneSoul M L := by simp [isStabilityZoneSoul_def]

/-- Scaling `H` by `c ≠ 0` preserves `IsIntegrableWithSoul`. -/
theorem isIntegrableWithSoul_smul_left {c : ℝ} (hc : c ≠ 0) {H : E₃} {M : Set 𝕋³}
    {L : Fin 3 → ℤ} : IsIntegrableWithSoul (c • H) M L ↔ IsIntegrableWithSoul H M L := by
  have hcH : c • H ≠ 0 ↔ H ≠ 0 := ⟨fun h h0 ↦ h (by simp [h0]), smul_ne_zero hc⟩
  rw [isIntegrableWithSoul_def, isIntegrableWithSoul_def, hcH, torusCarriers_smul_left hc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun K _ ↦ by rw [hasCappedGenusOne_smul_left_iff hc]

/-- `stabilityZone M L` is invariant under scaling by any nonzero real `c ≠ 0`. -/
theorem stabilityZone_smul_mem {c : ℝ} (hc : c ≠ 0) {H : E₃} {M : Set 𝕋³} {L : Fin 3 → ℤ}
    (hH : H ∈ stabilityZone M L) : c • H ∈ stabilityZone M L :=
  (isIntegrableWithSoul_smul_left hc).mpr hH

/-- **Uniqueness of the soul up to sign**: if `IsIntegrableWithSoul H M L₁` and
`IsIntegrableWithSoul H M L₂`, then `L₁ = L₂ ∨ L₁ = -L₂`. -/
theorem eq_or_eq_neg_of_isIntegrableWithSoul {H : E₃} {M : Set 𝕋³} {L₁ L₂ : Fin 3 → ℤ}
    (h₁ : IsIntegrableWithSoul H M L₁) (h₂ : IsIntegrableWithSoul H M L₂) :
    L₁ = L₂ ∨ L₁ = -L₂ := by
  rcases h₁.2.2.1 with ⟨K, hK⟩
  have horth : Int.orthSubgroup L₁ = Int.orthSubgroup L₂ :=
    (h₁.2.2.2 K hK).2.symm.trans (h₂.2.2.2 K hK).2
  have hle : Int.orthSubgroup L₂ ≤ (Int.dotProductAddHom L₁).ker := by
    rw [Int.ker_dotProductAddHom, horth]
  obtain ⟨c, hc, -⟩ := Int.exists_eq_mul_dotProduct_of_orthSubgroup_le_ker h₂.isUnimodular hle
  have hL₁_eq : L₁ = c • L₂ := by
    ext i
    simpa [Int.dotProductAddHom_apply, dotProduct, Pi.smul_apply, Pi.single_apply] using
      hc (Pi.single i 1)
  have hgcd₁ : Int.vecGcd L₁ = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one L₁).mp h₁.isUnimodular
  have hgcd₂ : Int.vecGcd L₂ = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one L₂).mp h₂.isUnimodular
  have habs : c.natAbs = 1 := by
    calc c.natAbs = c.natAbs * Int.vecGcd L₂ := by rw [hgcd₂, mul_one]
      _ = Int.vecGcd (c • L₂) := (Int.vecGcd_smul_int c L₂).symm
      _ = 1 := by rw [← hL₁_eq, hgcd₁]
  rcases Int.natAbs_eq_natAbs_iff.mp (habs.trans Int.natAbs_one.symm) with rfl | rfl
  · exact Or.inl (by simpa using hL₁_eq)
  · exact Or.inr (by simpa using hL₁_eq)

/-! ### Section 4: Concrete Standard Lean axioms Positive and Negative Witnesses -/

/-- Positive witness: an embedded small $2$-sphere `torusProj '' Metric.sphere 0 (1 / 8)` in `𝕋³` is
nonempty and lies in `IsTrivialRegime H` for every nonzero `H`. -/
theorem isTrivialRegime_smallSphere {H : E₃} (hH : H ≠ 0) :
    (torusProj '' Metric.sphere (0 : E₃) (1 / 8)).Nonempty ∧
      IsTrivialRegime H (torusProj '' Metric.sphere (0 : E₃) (1 / 8)) := by
  set S := torusProj '' Metric.sphere (0 : E₃) (1 / 8)
  have hmem : WithLp.toLp 2 (![1 / 8, 0, 0] : Fin 3 → ℝ) ∈ Metric.sphere (0 : E₃) (1 / 8) := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  refine ⟨⟨_, _, hmem, rfl⟩, hH, eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_⟩
  rcases hK with ⟨⟨q, _, rfl⟩, hne⟩
  have hsub : connectedComponentIn (S \ essentialCylinderUnion H S) q ⊆
      torusProj '' Metric.ball (0 : E₃) (1 / 4) :=
    (connectedComponentIn_subset _ _).trans <| sdiff_subset.trans <|
      image_mono (Metric.sphere_subset_ball (by norm_num))
  exact hne (inclusionHomologySubmodule_eq_bot_of_subset_image_ball (by norm_num) hsub)

/-- Positive rank-`2` witness: the horizontal $2$-torus `{q ∈ 𝕋³ | q 2 = 0}` has homology image
`Int.orthSubgroup ![0, 0, 1]` and `topologicalRank = 2`. -/
theorem topologicalRank_horizontalTwoTorus :
    inclusionHomologySubgroup {q : 𝕋³ | q 2 = 0} = Int.orthSubgroup ![0, 0, 1] ∧
      topologicalRank {q : 𝕋³ | q 2 = 0} = 2 := by
  set T₂ : Set 𝕋³ := {q | q 2 = 0}
  let P : Set E₃ := {x | x 2 = 0}
  have hPT : torusProj '' P = T₂ := by
    ext q; refine ⟨fun ⟨x, hx, hxq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · rw [← hxq, mem_ofPred_eq, torusProj_apply, show x 2 = 0 from hx, AddCircle.coe_zero]
    · obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_torusMk q
      have hq2 : (y 2 : UnitAddCircle) = 0 := hq
      refine ⟨WithLp.toLp 2 ![y 0, y 1, 0], rfl, ?_⟩
      ext i; fin_cases i <;> simp [hq2]
  have hP_conv : Convex ℝ P := fun x hx y hy a b _ _ _ ↦ by
    change a * x 2 + b * y 2 = 0; rw [show x 2 = 0 from hx, show y 2 = 0 from hy]; ring
  have hpc : IsPathConnected T₂ := by
    rw [← hPT]
    exact (hP_conv.isPathConnected ⟨0, rfl⟩).image continuous_torusProj
  have h0_mem : (0 : E₃) ∈ periodicLift T₂ := by simp [T₂]
  have hsub_orth : inclusionHomologySubgroup T₂ = Int.orthSubgroup ![0, 0, 1] := by
    apply le_antisymm
    · refine inclusionHomologySubgroup_le_orthSubgroup_of_slab_bounded hpc h0_mem ⟨1 / 2, ?_⟩
      intro y hy
      have hU₁ : IsOpen {w : E₃ | |w 2| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 2)) continuous_const
      have hU₂ : IsOpen {w : E₃ | 1 / 2 < |w 2|} :=
        isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 2))
      have hunion : connectedComponentIn (periodicLift T₂) 0 ⊆
          {w : E₃ | |w 2| < 1 / 2} ∪ {w : E₃ | 1 / 2 < |w 2|} := fun w hw ↦ by
        have hw0 : (w 2 : UnitAddCircle) = 0 := connectedComponentIn_subset _ _ hw
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hw0
        rcases eq_or_ne k 0 with rfl | hk0
        · left; simp [← hk]
        · right
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          simp only [zsmul_one] at hk
          change 1 / 2 < |w 2|; rw [← hk]; linarith
      have hdisj : Disjoint {w : E₃ | |w 2| < 1 / 2} {w : E₃ | 1 / 2 < |w 2|} :=
        disjoint_left.mpr fun w (h1 : |w 2| < 1 / 2) (h2 : 1 / 2 < |w 2|) ↦ not_lt.mpr h1.le h2
      have hyU₁ : |y 2| < 1 / 2 :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hU₁ hU₂ hdisj hunion
          ⟨0, mem_connectedComponentIn h0_mem, by change |(0 : E₃) 2| < 1 / 2; simp⟩ hy
      rw [sub_zero, inner_intVec_left, Fin.sum_univ_three]
      simpa using hyU₁.le
    · intro z hz
      have hz2 : z 2 = 0 := by
        simpa [Int.mem_orthSubgroup_iff, dotProduct, Fin.sum_univ_three] using hz
      let Γ : Path (0 : E₃) (0 + intVec z) :=
        { toFun t := (t : ℝ) • intVec z, continuous_toFun := by fun_prop,
          source' := by simp, target' := by simp }
      refine mem_inclusionHomologySubgroup_of_joinedIn_periodicLift h0_mem ⟨Γ, fun t ↦ ?_⟩
      simp [T₂, Γ, intVec_apply, hz2]
  have hunim : Module.IsUnimodular ℤ (![0, 0, 1] : Fin 3 → ℤ) :=
    (Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one _).mpr
      ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three]⟩
  exact ⟨hsub_orth, topologicalRank_eq_two_of_inclusionHomologySubgroup_eq_orthSubgroup hunim
    hsub_orth⟩

/-- Negative witness: `0 : Fin 3 → ℤ` is never a stability-zone soul of any `M ⊆ 𝕋³`. -/
theorem not_isStabilityZoneSoul_zero (M : Set 𝕋³) : ¬ IsStabilityZoneSoul M 0 :=
  fun h ↦ Module.not_isUnimodular_zero ℤ (Fin 3 → ℤ) h.isUnimodular

/-- Sharpness witness for `inclusionHomologySubmodule_eq_bot_of_subset_image_ball`: at `R = 2`,
`Set.univ ⊆ torusProj '' Metric.ball 0 2` yet `inclusionHomologySubmodule Set.univ = ⊤`
(`topologicalRank Set.univ = 3 ≠ 0`). -/
theorem subset_image_ball_two_and_topologicalRank_univ :
    (Set.univ : Set 𝕋³) ⊆ torusProj '' Metric.ball (0 : E₃) 2 ∧
      inclusionHomologySubmodule (Set.univ : Set 𝕋³) = ⊤ ∧
      topologicalRank (Set.univ : Set 𝕋³) = 3 := by
  have huniv_lift : periodicLift (Set.univ : Set 𝕋³) = Set.univ := rfl
  have hsub : (Set.univ : Set 𝕋³) ⊆ torusProj '' Metric.ball (0 : E₃) 2 := by
    intro q _
    obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_torusMk q
    let x : E₃ := WithLp.toLp 2 fun i ↦ Int.fract (y i)
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq]
      have hle : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [Int.fract_nonneg (y i), Int.fract_lt_one (y i)]
      linarith [hle 0, hle 1, hle 2, Fin.sum_univ_three fun i ↦ ‖x i‖ ^ 2]
    · have hyx : y = (fun i ↦ Int.fract (y i)) + fun i ↦ ((⌊y i⌋ : ℤ) : ℝ) := by
        ext i; simp [Int.fract_add_floor]
      rw [hyx, UnitAddTorus.torusMk_add_intCast]; rfl
  refine ⟨hsub, ?_, ?_⟩
  · exact inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift
      (by rw [huniv_lift]; exact Set.univ_nonempty) (by rw [huniv_lift]; exact isPathConnected_univ)
  · exact topologicalRank_eq_three_of_isPathConnected_periodicLift
      (by rw [huniv_lift]; exact Set.univ_nonempty) (by rw [huniv_lift]; exact isPathConnected_univ)

end PlanarFoliationAndRegimes

end PaperLib.Dynamics
