/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import PaperLib.Dynamics.Teichmuller.InfiniteSurface.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Group.Basic
import PaperLib.Dynamics.Teichmuller.InfiniteSurface.Cylinders

/-!
# Affine Diffeomorphisms and Veech Groups on Infinite Translation Surfaces

Pure proofs (under standard Lean axioms) for affine diffeomorphisms and Veech groups on
`PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface`:

1. **Affine diffeomorphisms and Veech groups
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.veechGroup`)**: group operations (`refl`, `comp`,
   `symm`), pushforward of saddle connections, flat cylinders, cylinder decompositions, and rigid
   spines, and $\mathrm{SL}(X)$-invariance of
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.rigidSpineHolonomies`.
2. **Discreteness of Veech groups
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.discreteTopology_of_invariant_discrete_span`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.discreteTopology_veechGroup_of_rigidSpines`)**:
   any subgroup of $\mathrm{SL}_2(\mathbb{R})$ preserving a discrete subset of $\mathbb{R}^2$
   containing two linearly independent vectors is discrete; in particular, a discrete set of
   developed rigid-spine holonomies containing two linearly independent vectors forces discreteness
   of `veechGroup X`.

## Main definitions

- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.refl`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.comp`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.symm`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.vecNorm`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapAngle`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.stretchFactor`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapSaddleConnection`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapDecomposition`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.veechGroup`.

## Main results

- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapSaddleConnection_holonomy`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder_openImage`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder_closedSet`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder_area`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder_modulus`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.mapCylinder_invModulus`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.map_isRigidSpine`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo.map_hasRigidSpineDecomposition`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.mulVec_mem_rigidSpineHolonomies`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.discreteTopology_of_invariant_discrete_span`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.discreteTopology_veechGroup_of_rigidSpines`.

## References

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete **5**,
  Springer-Verlag, Berlin, 1984, `doi:10.1007/978-3-662-02414-0`.
- P. Hubert and T. A. Schmidt, *Infinitely generated Veech groups*, Duke Math. J. **123** (2004),
  no. 1, 49–69, `doi:10.1215/s0012-7094-04-12312-8`.
- P. Hubert and G. Schmithüsen, *Infinite translation surfaces with infinitely generated Veech
  groups*, J. Mod. Dyn. **4** (2010), no. 4, 715–732, `doi:10.3934/jmd.2010.4.715`.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
  Princeton University Press, 2011, `doi:10.1515/9781400839049`.
- K. Frączek and C. Ulcigrai, *Non-ergodic $\mathbb{Z}$-periodic billiards and infinite
  translation surfaces*, Invent. Math. **197** (2014), no. 2, 241–298,
  `doi:10.1007/s00222-013-0482-z`.

## Tags

translation surface, infinite-type translation surface, affine diffeomorphism, Veech group,
saddle connection, flat cylinder, rigid spine
-/

public section

noncomputable section

universe u v

open Filter Set Topology
open scoped Matrix MatrixGroups Topology

namespace PaperLib.Dynamics.Teichmuller.InfiniteSurface

/-! ### 1. Affine Diffeomorphisms and Pushforwards -/

/-- An **affine diffeomorphism** of an infinite-type translation surface `X`: a homeomorphism
$\phi : X \simeq_t X$ extending continuously to a homeomorphism $\widehat{\phi} : \widehat{X}
\simeq_t \widehat{X}$ (preserving the singular locus) which is locally affine in translation charts
with constant linear derivative `deriv : SL(2, ℝ)` and preserves `areaMeasure`. -/
structure AffineDiffeo (X : InfiniteTranslationSurface.{u}) where
  /-- Underlying homeomorphism of the regular locus $X$. -/
  toHomeomorph : X.Carrier ≃ₜ X.Carrier
  /-- Constant linear derivative $D\phi \in \mathrm{SL}_2(\mathbb{R})$. -/
  deriv : SL(2, ℝ)
  /-- Local affine law in translation charts near every point of $X$. -/
  local_affine : ∀ x₀ : X.Carrier, ∀ᶠ x in 𝓝 x₀,
    x ∈ (chartAt (Fin 2 → ℝ) x₀).source ∧
    toHomeomorph x ∈ (chartAt (Fin 2 → ℝ) (toHomeomorph x₀)).source ∧
    chartAt (Fin 2 → ℝ) (toHomeomorph x₀) (toHomeomorph x) =
      chartAt (Fin 2 → ℝ) (toHomeomorph x₀) (toHomeomorph x₀) +
        (deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          (chartAt (Fin 2 → ℝ) x₀ x - chartAt (Fin 2 → ℝ) x₀ x₀)
  /-- Continuous extension $\widehat{\phi} : \widehat{X} \simeq_t \widehat{X}$ to the completion. -/
  extHomeomorph : X.Completion ≃ₜ X.Completion
  /-- Compatibility of the extension with `toCompletion`. -/
  ext_toCompletion : ∀ x : X.Carrier,
    extHomeomorph (X.toCompletion x) = X.toCompletion (toHomeomorph x)
  /-- Area preservation $\phi_* \mu_X = \mu_X$. -/
  measure_image : ∀ s : Set X.Carrier, X.areaMeasure (toHomeomorph '' s) = X.areaMeasure s

namespace AffineDiffeo

/-- Identity affine diffeomorphism on `X`. -/
def refl (X : InfiniteTranslationSurface.{u}) : AffineDiffeo X where
  toHomeomorph := Homeomorph.refl X.Carrier
  deriv := 1
  local_affine x₀ := by
    filter_upwards [(chartAt (Fin 2 → ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
    exact ⟨hx, hx, by simp [Matrix.one_mulVec]⟩
  extHomeomorph := Homeomorph.refl X.Completion
  ext_toCompletion _ := rfl
  measure_image s := by simp

/-- Composition `ψ.comp φ` of affine diffeomorphisms (`x ↦ ψ (φ x)`), with derivative
`ψ.deriv * φ.deriv`. -/
def comp {X : InfiniteTranslationSurface.{u}} (ψ φ : AffineDiffeo X) : AffineDiffeo X where
  toHomeomorph := φ.toHomeomorph.trans ψ.toHomeomorph
  deriv := ψ.deriv * φ.deriv
  local_affine x₀ := by
    have hφ := φ.local_affine x₀
    have hψ := (φ.toHomeomorph.continuous.continuousAt).eventually
      (ψ.local_affine (φ.toHomeomorph x₀))
    filter_upwards [hφ, hψ] with x ⟨hx_src, _, hφ_eq⟩ ⟨_, hψφx_src, hψ_eq⟩
    refine ⟨hx_src, hψφx_src, ?_⟩
    change chartAt (Fin 2 → ℝ) (ψ.toHomeomorph (φ.toHomeomorph x₀))
        (ψ.toHomeomorph (φ.toHomeomorph x)) = _
    rw [hψ_eq, hφ_eq, add_sub_cancel_left]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
    rfl
  extHomeomorph := φ.extHomeomorph.trans ψ.extHomeomorph
  ext_toCompletion x := by
    change ψ.extHomeomorph (φ.extHomeomorph (X.toCompletion x)) =
      X.toCompletion (ψ.toHomeomorph (φ.toHomeomorph x))
    rw [φ.ext_toCompletion, ψ.ext_toCompletion]
  measure_image s := by
    change X.areaMeasure ((ψ.toHomeomorph ∘ φ.toHomeomorph) '' s) = X.areaMeasure s
    rw [Set.image_comp, ψ.measure_image, φ.measure_image]

/-- Inverse `φ.symm` of an affine diffeomorphism `φ`, with derivative `φ.deriv⁻¹`. -/
def symm {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) : AffineDiffeo X where
  toHomeomorph := φ.toHomeomorph.symm
  deriv := φ.deriv⁻¹
  local_affine y₀ := by
    set x₀ := φ.toHomeomorph.symm y₀
    have hy₀ : φ.toHomeomorph x₀ = y₀ := φ.toHomeomorph.apply_symm_apply y₀
    have hφ := (φ.toHomeomorph.symm.continuous.continuousAt).eventually (φ.local_affine x₀)
    filter_upwards [hφ] with y ⟨hyx_src, hy_src, hφ_eq⟩
    have hy_src' : y ∈ (chartAt (Fin 2 → ℝ) y₀).source := by
      have h' : φ.toHomeomorph (φ.toHomeomorph.symm y) ∈
          (chartAt (Fin 2 → ℝ) (φ.toHomeomorph x₀)).source := hy_src
      have hy_eq : φ.toHomeomorph (φ.toHomeomorph.symm y) = y := φ.toHomeomorph.apply_symm_apply y
      rwa [hy_eq, hy₀] at h'
    refine ⟨hy_src', hyx_src, ?_⟩
    rw [hy₀] at hφ_eq
    have hsub : chartAt (Fin 2 → ℝ) y₀ y - chartAt (Fin 2 → ℝ) y₀ y₀ =
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          (chartAt (Fin 2 → ℝ) x₀ (φ.toHomeomorph.symm y) - chartAt (Fin 2 → ℝ) x₀ x₀) := by
      have h1 := congrArg (· - chartAt (Fin 2 → ℝ) y₀ y₀) hφ_eq
      simpa only [φ.toHomeomorph.apply_symm_apply, add_sub_cancel_left] using h1
    have hmul := congrArg ((φ.deriv⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec hsub
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hmul
    exact eq_add_of_sub_eq' hmul.symm
  extHomeomorph := φ.extHomeomorph.symm
  ext_toCompletion y := by
    apply φ.extHomeomorph.injective
    rw [φ.extHomeomorph.apply_symm_apply, φ.ext_toCompletion, φ.toHomeomorph.apply_symm_apply]
  measure_image s := by
    have h := φ.measure_image (φ.toHomeomorph.symm '' s)
    rw [← Set.image_comp] at h
    have hid : φ.toHomeomorph ∘ φ.toHomeomorph.symm = id :=
      funext φ.toHomeomorph.apply_symm_apply
    rw [hid, Set.image_id] at h
    exact h.symm

@[simp] lemma refl_deriv (X : InfiniteTranslationSurface.{u}) : (refl X).deriv = 1 := by rfl

@[simp] lemma refl_toHomeomorph (X : InfiniteTranslationSurface.{u}) :
    (refl X).toHomeomorph = Homeomorph.refl X.Carrier := by rfl

@[simp] lemma refl_extHomeomorph (X : InfiniteTranslationSurface.{u}) :
    (refl X).extHomeomorph = Homeomorph.refl X.Completion := by rfl

@[simp] lemma comp_deriv {X : InfiniteTranslationSurface.{u}} (ψ φ : AffineDiffeo X) :
    (ψ.comp φ).deriv = ψ.deriv * φ.deriv := by rfl

@[simp] lemma comp_toHomeomorph {X : InfiniteTranslationSurface.{u}} (ψ φ : AffineDiffeo X) :
    (ψ.comp φ).toHomeomorph = φ.toHomeomorph.trans ψ.toHomeomorph := by rfl

@[simp] lemma comp_extHomeomorph {X : InfiniteTranslationSurface.{u}} (ψ φ : AffineDiffeo X) :
    (ψ.comp φ).extHomeomorph = φ.extHomeomorph.trans ψ.extHomeomorph := by rfl

@[simp] lemma symm_deriv {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) :
    φ.symm.deriv = φ.deriv⁻¹ := by rfl

@[simp] lemma symm_toHomeomorph {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) :
    φ.symm.toHomeomorph = φ.toHomeomorph.symm := by rfl

@[simp] lemma symm_extHomeomorph {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) :
    φ.symm.extHomeomorph = φ.extHomeomorph.symm := by rfl

lemma extHomeomorph_maps_singularSet {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    {p : X.Completion} (hp : p ∈ X.singularSet) :
    φ.extHomeomorph p ∈ X.singularSet := by
  rw [InfiniteTranslationSurface.mem_singularSet_iff] at hp ⊢
  intro ⟨y, hy⟩
  apply hp
  refine ⟨φ.toHomeomorph.symm y, ?_⟩
  apply φ.extHomeomorph.injective
  rw [φ.ext_toCompletion, φ.toHomeomorph.apply_symm_apply, hy]

lemma extHomeomorph_mem_singularSet_iff {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    {p : X.Completion} :
    φ.extHomeomorph p ∈ X.singularSet ↔ p ∈ X.singularSet := by
  refine ⟨fun h ↦ ?_, φ.extHomeomorph_maps_singularSet⟩
  have h1 := φ.symm.extHomeomorph_maps_singularSet h
  simpa [symm_extHomeomorph] using h1

/-- Euclidean norm of a planar vector `v : Fin 2 → ℝ`. -/
def vecNorm (v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

lemma vecNorm_def (v : Fin 2 → ℝ) : vecNorm v = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := by rfl

lemma vecNorm_pos_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < vecNorm v := by
  rw [vecNorm_def]
  apply Real.sqrt_pos.mpr
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

lemma mulVec_ne_zero_of_sl2 (A : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec h
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

/-- Direction angle of the image of `dirVec θ` under `A ∈ SL(2, ℝ)`. -/
def mapAngle (A : SL(2, ℝ)) (θ : ℝ) : ℝ :=
  Complex.arg (⟨((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)) 0,
    ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)) 1⟩ : ℂ)

lemma mapAngle_def (A : SL(2, ℝ)) (θ : ℝ) :
    mapAngle A θ =
      Complex.arg (⟨((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)) 0,
        ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)) 1⟩ : ℂ) := by rfl

/-- Stretching factor `‖A · dirVec θ‖ > 0` along direction `θ`. -/
def stretchFactor (A : SL(2, ℝ)) (θ : ℝ) : ℝ :=
  vecNorm ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ))

lemma stretchFactor_def (A : SL(2, ℝ)) (θ : ℝ) :
    stretchFactor A θ = vecNorm ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)) := by rfl

lemma stretchFactor_pos (A : SL(2, ℝ)) (θ : ℝ) : 0 < stretchFactor A θ :=
  vecNorm_pos_of_ne_zero (mulVec_ne_zero_of_sl2 A (dirVec_ne_zero θ))

lemma stretchFactor_smul_dirVec_mapAngle (A : SL(2, ℝ)) (θ : ℝ) :
    stretchFactor A θ • dirVec (mapAngle A θ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ) := by
  set w := (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ)
  set z : ℂ := ⟨w 0, w 1⟩
  have hz_ne : z ≠ 0 := by
    intro hz
    apply mulVec_ne_zero_of_sl2 A (dirVec_ne_zero θ)
    ext i; fin_cases i
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
  have hnorm : ‖z‖ = vecNorm w := by
    rw [Complex.norm_def, vecNorm_def, Complex.normSq_apply]
    simp [z, sq]
  have hcos := Complex.cos_arg hz_ne
  have hsin := Complex.sin_arg z
  have hpos : 0 < vecNorm w := vecNorm_pos_of_ne_zero (mulVec_ne_zero_of_sl2 A (dirVec_ne_zero θ))
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, dirVec_zero,
      stretchFactor_def]
    change vecNorm w * Real.cos (Complex.arg z) = w 0
    rw [hcos, hnorm]
    exact mul_div_cancel₀ (w 0) hpos.ne'
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, dirVec_one,
      stretchFactor_def]
    change vecNorm w * Real.sin (Complex.arg z) = w 1
    rw [hsin, hnorm]
    exact mul_div_cancel₀ (w 1) hpos.ne'

/-- Pushforward of a saddle connection `σ` under an affine diffeomorphism `φ`, reparametrized by
arc length. -/
def mapSaddleConnection {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (σ : SaddleConnection X) : SaddleConnection X :=
  let s := stretchFactor φ.deriv σ.angle
  have hs : 0 < s := stretchFactor_pos φ.deriv σ.angle
  { length := s * σ.length
    length_pos := mul_pos hs σ.length_pos
    angle := mapAngle φ.deriv σ.angle
    toFun := fun u ↦ φ.toHomeomorph (σ.toFun (u / s))
    straight := by
      rw [InfiniteTranslationSurface.isStraightInDirection_def]
      intro u₀ hu₀
      have ht₀ : u₀ / s ∈ Set.Ioo 0 σ.length :=
        ⟨div_pos hu₀.1 hs, (div_lt_iff₀ hs).mpr (by linarith [hu₀.2])⟩
      have hσ := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸ σ.straight)
        (u₀ / s) ht₀
      have hdiv_cont : ContinuousWithinAt (fun u : ℝ ↦ u / s)
          (Set.Ioo 0 (s * σ.length)) u₀ := (continuous_id.div_const s).continuousWithinAt
      have hdiv_maps : MapsTo (fun u : ℝ ↦ u / s) (Set.Ioo 0 (s * σ.length))
          (Set.Ioo 0 σ.length) := fun u hu ↦
        ⟨div_pos hu.1 hs, (div_lt_iff₀ hs).mpr (by linarith [hu.2])⟩
      have hσ_u : ∀ᶠ u in 𝓝[Set.Ioo 0 (s * σ.length)] u₀,
          σ.toFun (u / s) ∈ (chartAt (Fin 2 → ℝ) (σ.toFun (u₀ / s))).source ∧
          chartAt (Fin 2 → ℝ) (σ.toFun (u₀ / s)) (σ.toFun (u / s)) =
            chartAt (Fin 2 → ℝ) (σ.toFun (u₀ / s)) (σ.toFun (u₀ / s)) +
              (u / s - u₀ / s) • dirVec σ.angle :=
        (hdiv_cont.tendsto_nhdsWithin hdiv_maps).eventually hσ
      have hσ_cont : ContinuousWithinAt (fun u : ℝ ↦ σ.toFun (u / s))
          (Set.Ioo 0 (s * σ.length)) u₀ :=
        ContinuousWithinAt.comp (g := σ.toFun) (f := fun u : ℝ ↦ u / s)
          (InfiniteTranslationSurface.continuousOn_of_isStraightInDirection σ.straight _ ht₀)
          hdiv_cont hdiv_maps
      have hφ_u := hσ_cont.eventually (φ.local_affine (σ.toFun (u₀ / s)))
      filter_upwards [hσ_u, hφ_u] with u ⟨_, hσ_eq⟩ ⟨_, hφ_src, hφ_eq⟩
      refine ⟨hφ_src, ?_⟩
      rw [hφ_eq, hσ_eq, add_sub_cancel_left, Matrix.mulVec_smul,
        ← stretchFactor_smul_dirVec_mapAngle φ.deriv σ.angle, smul_smul]
      congr 2
      change (u / s - u₀ / s) * s = u - u₀
      field_simp [hs.ne']
    extFun := fun u ↦ φ.extHomeomorph (σ.extFun (u / s))
    continuousOn_ext := by
      refine φ.extHomeomorph.continuous.comp_continuousOn ?_
      refine σ.continuousOn_ext.comp (continuous_id.div_const s).continuousOn ?_
      intro u hu
      exact ⟨div_nonneg hu.1 hs.le, (div_le_iff₀ hs).mpr (by linarith [hu.2])⟩
    ext_eq_on_Ioo := fun u hu ↦ by
      have ht : u / s ∈ Set.Ioo 0 σ.length :=
        ⟨div_pos hu.1 hs, (div_lt_iff₀ hs).mpr (by linarith [hu.2])⟩
      rw [σ.ext_eq_on_Ioo _ ht, φ.ext_toCompletion]
    start_singular := by
      rw [zero_div]
      exact φ.extHomeomorph_maps_singularSet σ.start_singular
    end_singular := by
      rw [mul_div_cancel_left₀ _ hs.ne']
      exact φ.extHomeomorph_maps_singularSet σ.end_singular }

lemma mapSaddleConnection_length {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (σ : SaddleConnection X) :
    (φ.mapSaddleConnection σ).length = stretchFactor φ.deriv σ.angle * σ.length := by rfl

lemma mapSaddleConnection_angle {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (σ : SaddleConnection X) :
    (φ.mapSaddleConnection σ).angle = mapAngle φ.deriv σ.angle := by rfl

lemma mapSaddleConnection_holonomy {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (σ : SaddleConnection X) :
    (φ.mapSaddleConnection σ).holonomy =
      (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec σ.holonomy := by
  rw [SaddleConnection.holonomy_def, SaddleConnection.holonomy_def]
  change (stretchFactor φ.deriv σ.angle * σ.length) • dirVec (mapAngle φ.deriv σ.angle) =
    (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec (σ.length • dirVec σ.angle)
  rw [mul_comm, mul_smul, stretchFactor_smul_dirVec_mapAngle, Matrix.mulVec_smul]

lemma mapSaddleConnection_image {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (σ : SaddleConnection X) :
    (φ.mapSaddleConnection σ).image = φ.toHomeomorph '' σ.image := by
  set s := stretchFactor φ.deriv σ.angle
  have hs : 0 < s := stretchFactor_pos φ.deriv σ.angle
  ext y; simp only [SaddleConnection.mem_image_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu2 : u < s * σ.length := hu.2
    exact ⟨σ.toFun (u / s), ⟨u / s, ⟨div_pos hu.1 hs, (div_lt_iff₀ hs).mpr (by linarith)⟩,
      rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s * t, ⟨mul_pos hs ht.1, mul_lt_mul_of_pos_left ht.2 hs⟩, by
      change φ.toHomeomorph (σ.toFun (s * t / s)) = φ.toHomeomorph (σ.toFun t)
      rw [mul_div_cancel_left₀ _ hs.ne']⟩

/-- Pushforward of a flat cylinder `C` under an affine diffeomorphism `φ`. -/
def mapCylinder {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) : InfFlatCylinder X :=
  let s := stretchFactor φ.deriv C.angle
  have hs : 0 < s := stretchFactor_pos φ.deriv C.angle
  let θ' := mapAngle φ.deriv C.angle
  let wPerp := (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec C.angle)
  let α : ℝ := wPerp 0 * Real.cos θ' + wPerp 1 * Real.sin θ'
  have hwPerp_eq : wPerp = α • dirVec θ' + s⁻¹ • perpDirVec θ' := by
    have hAdir := stretchFactor_smul_dirVec_mapAngle φ.deriv C.angle
    have hdetA : (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ) 0 1 *
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      have h := φ.deriv.2; rwa [Matrix.det_fin_two] at h
    have hcs := Real.cos_sq_add_sin_sq C.angle
    have hcs' := Real.cos_sq_add_sin_sq θ'
    set u := (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec C.angle)
    have hdet_uw : u 0 * wPerp 1 - u 1 * wPerp 0 = 1 := by
      simp only [u, wPerp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dirVec_zero, dirVec_one,
        perpDirVec_zero, perpDirVec_one]
      linear_combination (Real.cos C.angle ^ 2 + Real.sin C.angle ^ 2) * hdetA + hcs
    have hu0 : u 0 = s * Real.cos θ' := by
      simpa only [Pi.smul_apply, smul_eq_mul, dirVec_zero] using (congrFun hAdir 0).symm
    have hu1 : u 1 = s * Real.sin θ' := by
      simpa only [Pi.smul_apply, smul_eq_mul, dirVec_one] using (congrFun hAdir 1).symm
    have hcross : Real.cos θ' * wPerp 1 - Real.sin θ' * wPerp 0 = s⁻¹ := by
      rw [hu0, hu1] at hdet_uw
      apply mul_left_cancel₀ hs.ne'
      rw [mul_inv_cancel₀ hs.ne']
      linarith
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dirVec_zero, perpDirVec_zero]
      dsimp only [α]
      rw [← hcross]
      linear_combination -wPerp 0 * hcs'
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dirVec_one, perpDirVec_one]
      dsimp only [α]
      rw [← hcross]
      linear_combination -wPerp 1 * hcs'
  { circumference := s * C.circumference
    circumference_pos := mul_pos hs C.circumference_pos
    width := s⁻¹ * C.width
    width_pos := mul_pos (inv_pos.mpr hs) C.width_pos
    angle := θ'
    toFun := fun p ↦ φ.toHomeomorph (C.toFun ((p.1 - α * s * p.2) / s, s * p.2))
    periodic := fun p1 p2 hp2 ↦ by
      have ht : s * p2 ∈ Set.Ioo 0 C.width :=
        ⟨mul_pos hs hp2.1, by
          have := mul_lt_mul_of_pos_left hp2.2 hs
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      have harg : (p1 + s * C.circumference - α * s * p2) / s =
          (p1 - α * s * p2) / s + C.circumference := by
        field_simp [hs.ne']; ring
      rw [harg, C.periodic _ _ ht]
    injOn_strip := by
      rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq
      have heq' := φ.toHomeomorph.injective heq
      have hv₁' : s * v₁ ∈ Set.Ioo 0 C.width :=
        ⟨mul_pos hs hv₁.1, by
          have := mul_lt_mul_of_pos_left hv₁.2 hs
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      have hv₂' : s * v₂ ∈ Set.Ioo 0 C.width :=
        ⟨mul_pos hs hv₂.1, by
          have := mul_lt_mul_of_pos_left hv₂.2 hs
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      have hmod : ∀ x : ℝ, ∃ k : ℤ, x - (k : ℝ) * C.circumference ∈ Set.Ico 0 C.circumference :=
        fun x ↦ ⟨⌊x / C.circumference⌋,
          ⟨by have := (le_div_iff₀ C.circumference_pos).mp (Int.floor_le (x / C.circumference))
              linarith,
           by have := (div_lt_iff₀ C.circumference_pos).mp
                (Int.lt_floor_add_one (x / C.circumference))
              linarith⟩⟩
      obtain ⟨k₁, hk₁⟩ := hmod ((u₁ - α * s * v₁) / s)
      obtain ⟨k₂, hk₂⟩ := hmod ((u₂ - α * s * v₂) / s)
      have heq1 : C.toFun ((u₁ - α * s * v₁) / s - (k₁ : ℝ) * C.circumference, s * v₁) =
          C.toFun ((u₂ - α * s * v₂) / s - (k₂ : ℝ) * C.circumference, s * v₂) := by
        have h1 := C.periodic_zsmul k₁ ((u₁ - α * s * v₁) / s - (k₁ : ℝ) * C.circumference)
          (s * v₁) hv₁'
        have h2 := C.periodic_zsmul k₂ ((u₂ - α * s * v₂) / s - (k₂ : ℝ) * C.circumference)
          (s * v₂) hv₂'
        rw [sub_add_cancel] at h1 h2
        rw [← h1, ← h2, heq']
      have hp_eq := C.injOn_strip ⟨hk₁, hv₁'⟩ ⟨hk₂, hv₂'⟩ heq1
      have hv_eq : v₁ = v₂ := mul_left_cancel₀ hs.ne' (congrArg Prod.snd hp_eq)
      subst hv_eq
      have hu_diff : u₁ - u₂ = ((k₁ - k₂ : ℤ) : ℝ) * (s * C.circumference) := by
        have hx := congrArg Prod.fst hp_eq
        dsimp only at hx
        have hmul := congrArg (· * s) hx
        field_simp [hs.ne'] at hmul
        push_cast
        linarith
      have hlt_sc : |u₁ - u₂| < s * C.circumference := by
        rw [abs_lt]
        exact ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
      have hk_zero : k₁ - k₂ = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne
        have hsc : 0 < s * C.circumference := mul_pos hs C.circumference_pos
        rw [hu_diff, abs_mul, abs_of_pos hsc] at hlt_sc
        nlinarith
      have hu_eq : u₁ = u₂ := by
        rw [hk_zero, Int.cast_zero, zero_mul] at hu_diff
        linarith
      exact Prod.ext hu_eq rfl
    local_translation := fun u₀ v₀ hv₀ ↦ by
      set ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((p.1 - α * s * p.2) / s, s * p.2)
      have hψ_cont : Continuous ψ :=
        (((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const s)).prodMk
          (continuous_const.mul continuous_snd)
      have hv₀' : s * v₀ ∈ Set.Ioo 0 C.width :=
        ⟨mul_pos hs hv₀.1, by
          have := mul_lt_mul_of_pos_left hv₀.2 hs
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      have hC := hψ_cont.continuousAt.eventually (C.local_translation (ψ (u₀, v₀)).1
        (ψ (u₀, v₀)).2 hv₀')
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 C.width) := isOpen_univ.prod isOpen_Ioo
      have hC_cont : ContinuousAt (fun p ↦ C.toFun (ψ p)) (u₀, v₀) :=
        ((C.openImage_continuousOn.continuousAt
          (hopen.mem_nhds ⟨trivial, hv₀'⟩))).comp hψ_cont.continuousAt
      have hφ := hC_cont.eventually (φ.local_affine (C.toFun (ψ (u₀, v₀))))
      filter_upwards [hC, hφ] with p ⟨_, hC_eq⟩ ⟨_, hφ_src, hφ_eq⟩
      refine ⟨hφ_src, ?_⟩
      rw [hφ_eq, hC_eq, add_sub_cancel_left]
      congr 1
      rw [dirFrame_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        ← stretchFactor_smul_dirVec_mapAngle φ.deriv C.angle]
      change (((p.1 - α * s * p.2) / s - (u₀ - α * s * v₀) / s) • (s • dirVec θ') +
        (s * p.2 - s * v₀) • wPerp) = dirFrame θ' (p.1 - u₀) (p.2 - v₀)
      rw [hwPerp_eq, smul_add, smul_smul, smul_smul, smul_smul, dirFrame_def]
      rw [← add_assoc, ← add_smul]
      congr 1
      · congr 1; field_simp [hs.ne']; ring
      · congr 1; field_simp [hs.ne']
    extFun := fun p ↦ φ.extHomeomorph (C.extFun ((p.1 - α * s * p.2) / s, s * p.2))
    continuousOn_ext := by
      refine φ.extHomeomorph.continuous.comp_continuousOn ?_
      refine C.continuousOn_ext.comp
        ((((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const s)).prodMk
          (continuous_const.mul continuous_snd)).continuousOn ?_
      rintro ⟨u, v⟩ ⟨_, hv1, hv2⟩
      refine ⟨trivial, mul_nonneg hs.le hv1, ?_⟩
      have := mul_le_mul_of_nonneg_left hv2 hs.le
      rwa [mul_inv_cancel_left₀ hs.ne'] at this
    ext_eq_on_open := fun p1 p2 hp2 ↦ by
      have ht : s * p2 ∈ Set.Ioo 0 C.width :=
        ⟨mul_pos hs hp2.1, by
          have := mul_lt_mul_of_pos_left hp2.2 hs
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      rw [C.ext_eq_on_open _ _ ht, φ.ext_toCompletion]
    ext_periodic := fun p1 p2 hp2 ↦ by
      have ht : s * p2 ∈ Set.Icc 0 C.width :=
        ⟨mul_nonneg hs.le hp2.1, by
          have := mul_le_mul_of_nonneg_left hp2.2 hs.le
          rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
      have harg : (p1 + s * C.circumference - α * s * p2) / s =
          (p1 - α * s * p2) / s + C.circumference := by
        field_simp [hs.ne']; ring
      rw [harg, C.ext_periodic _ _ ht]
    bot_singular := by
      obtain ⟨s₀, hs₀, hsing⟩ := C.bot_singular
      refine ⟨s * s₀, ⟨mul_nonneg hs.le hs₀.1, mul_lt_mul_of_pos_left hs₀.2 hs⟩, ?_⟩
      have harg : ((s * s₀ - α * s * 0) / s, s * 0) = (s₀, 0) := by
        ext
        · simp [mul_div_cancel_left₀ _ hs.ne']
        · simp
      rw [harg]
      exact φ.extHomeomorph_maps_singularSet hsing
    top_singular := by
      obtain ⟨s₁, hs₁, hsing⟩ := C.top_singular
      let sc := s * C.circumference
      have hsc : 0 < sc := mul_pos hs C.circumference_pos
      let x := s * s₁ + α * C.width
      let k : ℤ := ⌊x / sc⌋
      let s' := x - (k : ℝ) * sc
      refine ⟨s', ⟨by have := (le_div_iff₀ hsc).mp (Int.floor_le (x / sc)); linarith,
          by have := (div_lt_iff₀ hsc).mp (Int.lt_floor_add_one (x / sc)); linarith⟩, ?_⟩
      have harg1 : (s' - α * s * (s⁻¹ * C.width)) / s = s₁ + (-(k : ℝ)) * C.circumference := by
        dsimp only [s', x, sc]
        field_simp [hs.ne']
        ring
      have harg2 : s * (s⁻¹ * C.width) = C.width := mul_inv_cancel_left₀ hs.ne' C.width
      rw [harg1, harg2]
      have hper := C.ext_periodic_zsmul (-k) s₁ C.width ⟨C.width_pos.le, le_rfl⟩
      rw [Int.cast_neg] at hper
      rw [hper]
      exact φ.extHomeomorph_maps_singularSet hsing }

lemma mapCylinder_circumference {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).circumference = stretchFactor φ.deriv C.angle * C.circumference := by rfl

lemma mapCylinder_width {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).width = (stretchFactor φ.deriv C.angle)⁻¹ * C.width := by rfl

lemma mapCylinder_angle {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).angle = mapAngle φ.deriv C.angle := by rfl

lemma mapCylinder_extFun {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) (u v : ℝ) :
    let s := stretchFactor φ.deriv C.angle
    let θ' := mapAngle φ.deriv C.angle
    let wPerp := (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec C.angle)
    let α := wPerp 0 * Real.cos θ' + wPerp 1 * Real.sin θ'
    (φ.mapCylinder C).extFun (u, v) =
      φ.extHomeomorph (C.extFun ((u - α * s * v) / s, s * v)) := by rfl

lemma mapCylinder_openImage {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).openImage = φ.toHomeomorph '' C.openImage := by
  set s := stretchFactor φ.deriv C.angle
  have hs : 0 < s := stretchFactor_pos φ.deriv C.angle
  set θ' := mapAngle φ.deriv C.angle
  set wPerp := (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec C.angle)
  set α : ℝ := wPerp 0 * Real.cos θ' + wPerp 1 * Real.sin θ'
  ext y
  simp only [InfFlatCylinder.mem_openImage_iff, Set.mem_image]
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    have hv2 : v < s⁻¹ * C.width := hv.2
    refine ⟨C.toFun ((u - α * s * v) / s, s * v), ⟨(u - α * s * v) / s, s * v, ?_, rfl⟩, rfl⟩
    exact ⟨mul_pos hs hv.1, by
      have := mul_lt_mul_of_pos_left hv2 hs
      rwa [mul_inv_cancel_left₀ hs.ne'] at this⟩
  · rintro ⟨_, ⟨a, b, hb, rfl⟩, rfl⟩
    refine ⟨s * a + α * b, s⁻¹ * b,
      ⟨mul_pos (inv_pos.mpr hs) hb.1, mul_lt_mul_of_pos_left hb.2 (inv_pos.mpr hs)⟩, ?_⟩
    change φ.toHomeomorph (C.toFun ((s * a + α * b - α * s * (s⁻¹ * b)) / s, s * (s⁻¹ * b))) =
      φ.toHomeomorph (C.toFun (a, b))
    congr 2
    ext
    · dsimp only; field_simp [hs.ne']; ring
    · dsimp only; exact mul_inv_cancel_left₀ hs.ne' b

lemma mapCylinder_closedSet {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).closedSet = φ.toHomeomorph '' C.closedSet := by
  rw [InfFlatCylinder.closedSet_def, InfFlatCylinder.closedSet_def, mapCylinder_openImage,
    ← φ.toHomeomorph.image_closure]

/-- Pushing forward a flat cylinder by an affine diffeomorphism preserves its flat area. -/
theorem mapCylinder_area {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).area = C.area := by
  have hs : stretchFactor φ.deriv C.angle ≠ 0 := (stretchFactor_pos φ.deriv C.angle).ne'
  rw [InfFlatCylinder.area_def, InfFlatCylinder.area_def, mapCylinder_circumference,
    mapCylinder_width]
  field_simp [hs]

/-- Pushing forward a flat cylinder by `φ` scales its standard conformal modulus `w / c` by
`(stretchFactor φ.deriv C.angle)⁻²`. -/
theorem mapCylinder_modulus {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).modulus = C.modulus / (stretchFactor φ.deriv C.angle) ^ 2 := by
  have hs : stretchFactor φ.deriv C.angle ≠ 0 := (stretchFactor_pos φ.deriv C.angle).ne'
  rw [InfFlatCylinder.modulus_def, InfFlatCylinder.modulus_def, mapCylinder_circumference,
    mapCylinder_width]
  field_simp [hs]

/-- Pushing forward a flat cylinder by `φ` scales its inverse modulus `c / w` by
`(stretchFactor φ.deriv C.angle) ^ 2`. -/
theorem mapCylinder_invModulus {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    (C : InfFlatCylinder X) :
    (φ.mapCylinder C).invModulus = (stretchFactor φ.deriv C.angle) ^ 2 * C.invModulus := by
  have hs : stretchFactor φ.deriv C.angle ≠ 0 := (stretchFactor_pos φ.deriv C.angle).ne'
  rw [InfFlatCylinder.invModulus_def, InfFlatCylinder.invModulus_def, mapCylinder_circumference,
    mapCylinder_width]
  field_simp [hs]

lemma isParallelDir_mapAngle (A : SL(2, ℝ)) {θ₁ θ₂ : ℝ} (h : IsParallelDir θ₁ θ₂) :
    IsParallelDir (mapAngle A θ₁) (mapAngle A θ₂) := by
  obtain ⟨ε, hε, hdir⟩ := dirVec_eq_sign_of_isParallelDir h
  have hw : (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ₁) =
      ε • (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ₂) := by
    rw [hdir, Matrix.mulVec_smul]
  have hs1 := stretchFactor_smul_dirVec_mapAngle A θ₁
  have hs2 := stretchFactor_smul_dirVec_mapAngle A θ₂
  rw [hw, ← hs2, smul_smul] at hs1
  have h0 := congrFun hs1 0
  have h1 := congrFun hs1 1
  simp only [Pi.smul_apply, smul_eq_mul, dirVec_zero, dirVec_one] at h0 h1
  rw [isParallelDir_iff_sin_sub_eq_zero, Real.sin_sub]
  have hs1_pos := stretchFactor_pos A θ₁
  have hs2_pos := stretchFactor_pos A θ₂
  have hmul : (stretchFactor A θ₁) * (ε * stretchFactor A θ₂) *
      (Real.sin (mapAngle A θ₁) * Real.cos (mapAngle A θ₂) -
        Real.cos (mapAngle A θ₁) * Real.sin (mapAngle A θ₂)) = 0 := by
    linear_combination Real.cos (mapAngle A θ₂) * ε * stretchFactor A θ₂ * h1 -
      Real.sin (mapAngle A θ₂) * ε * stretchFactor A θ₂ * h0
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hne : (stretchFactor A θ₁) * (ε * stretchFactor A θ₂) ≠ 0 :=
    mul_ne_zero hs1_pos.ne' (mul_ne_zero hε_ne hs2_pos.ne')
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Pushforward of a cylinder decomposition under an affine diffeomorphism `φ`. -/
def mapDecomposition {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) :
    InfCylinderDecomposition.{u, v} X (mapAngle φ.deriv θ) where
  Index := D.Index
  countableIndex := D.countableIndex
  cyl i := φ.mapCylinder (D.cyl i)
  parallel i := isParallelDir_mapAngle φ.deriv (D.parallel i)
  pairwise_disjoint i j hij := by
    change Disjoint (φ.mapCylinder (D.cyl i)).openImage (φ.mapCylinder (D.cyl j)).openImage
    rw [mapCylinder_openImage, mapCylinder_openImage]
    exact Set.disjoint_image_of_injective φ.toHomeomorph.injective (D.pairwise_disjoint hij)
  dense_union := by
    have hunion : (⋃ i, (φ.mapCylinder (D.cyl i)).closedSet) =
        φ.toHomeomorph '' (⋃ i, (D.cyl i).closedSet) := by
      simp_rw [mapCylinder_closedSet]
      exact (Set.image_iUnion).symm
    rw [hunion, ← φ.toHomeomorph.image_closure, D.dense_union, Set.image_univ,
      φ.toHomeomorph.range_coe]

/-- An affine diffeomorphism maps every rigid spine of `D` to a rigid spine of
`φ.mapDecomposition D`. -/
theorem map_isRigidSpine {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X) {θ : ℝ}
    {D : InfCylinderDecomposition.{u, v} X θ} {σ : SaddleConnection X} (h : IsRigidSpine D σ) :
    IsRigidSpine (φ.mapDecomposition D) (φ.mapSaddleConnection σ) := by
  rw [isRigidSpine_iff] at h ⊢
  refine ⟨isParallelDir_mapAngle φ.deriv h.1, ?_⟩
  rw [mapSaddleConnection_image, InfCylinderDecomposition.unionClosed_def]
  change Disjoint (φ.toHomeomorph '' σ.image) (⋃ i, (φ.mapCylinder (D.cyl i)).closedSet)
  have hunion : (⋃ i, (φ.mapCylinder (D.cyl i)).closedSet) =
      φ.toHomeomorph '' D.unionClosed := by
    simp_rw [mapCylinder_closedSet, InfCylinderDecomposition.unionClosed_def]
    exact (Set.image_iUnion).symm
  rw [hunion]
  exact Set.disjoint_image_of_injective φ.toHomeomorph.injective h.2

/-- An affine diffeomorphism maps any rigid spine on `X` to a rigid spine on `X`. -/
theorem map_hasRigidSpineDecomposition {X : InfiniteTranslationSurface.{u}} (φ : AffineDiffeo X)
    {σ : SaddleConnection X} (h : HasRigidSpineDecomposition σ) :
    HasRigidSpineDecomposition (φ.mapSaddleConnection σ) := by
  rw [hasRigidSpineDecomposition_def] at h ⊢
  obtain ⟨D, hD⟩ := h
  exact ⟨φ.mapDecomposition D, φ.map_isRigidSpine hD⟩

end AffineDiffeo

/-! ### 2. The Veech Group and Discreteness from Rigid Spines -/

/-- The **Veech group** $\mathrm{SL}(X) \le \mathrm{SL}_2(\mathbb{R})$ of an infinite-type
translation surface `X`, consisting of the constant linear derivatives $D\phi$ of affine
diffeomorphisms $\phi$ of `X`. -/
def veechGroup (X : InfiniteTranslationSurface.{u}) : Subgroup SL(2, ℝ) where
  carrier := {A : SL(2, ℝ) | ∃ φ : AffineDiffeo X, φ.deriv = A}
  one_mem' := ⟨AffineDiffeo.refl X, rfl⟩
  mul_mem' := fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ ↦ ⟨ψ.comp φ, by simp [hψ, hφ]⟩
  inv_mem' := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by simp [hφ]⟩

@[grind =] lemma mem_veechGroup_iff (X : InfiniteTranslationSurface.{u}) (A : SL(2, ℝ)) :
    A ∈ veechGroup X ↔ ∃ φ : AffineDiffeo X, φ.deriv = A := by exact Iff.rfl

/-- The set of developed holonomy vectors of rigid spines on `X` is invariant under the Veech
group $\mathrm{SL}(X)$. -/
theorem mulVec_mem_rigidSpineHolonomies {X : InfiniteTranslationSurface.{u}} {A : SL(2, ℝ)}
    (hA : A ∈ veechGroup X) {v : Fin 2 → ℝ} (hv : v ∈ rigidSpineHolonomies X) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v ∈ rigidSpineHolonomies X := by
  rw [mem_rigidSpineHolonomies_iff] at hv ⊢
  obtain ⟨φ, rfl⟩ := hA
  obtain ⟨σ, hσ, rfl⟩ := hv
  exact ⟨φ.mapSaddleConnection σ, φ.map_hasRigidSpineDecomposition hσ,
    φ.mapSaddleConnection_holonomy σ⟩

/-- **General discreteness criterion**: any subgroup `Γ ≤ SL(2, ℝ)` preserving a discrete subset
`S ⊆ ℝ²` containing two $\mathbb{R}$-linearly independent vectors has the discrete topology. -/
theorem discreteTopology_of_invariant_discrete_span {Γ : Subgroup SL(2, ℝ)}
    {S : Set (Fin 2 → ℝ)} (hS_disc : DiscreteTopology S)
    (hS_inv : ∀ g ∈ Γ, ∀ v ∈ S, (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v ∈ S)
    {v₁ v₂ : Fin 2 → ℝ} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hind : LinearIndependent ℝ ![v₁, v₂]) :
    DiscreteTopology Γ := by
  have hopen_one : IsOpen ({(1 : Γ)} : Set Γ) := by
    have h1_open : IsOpen ({(⟨v₁, hv₁⟩ : S)} : Set S) := isOpen_discrete _
    have h2_open : IsOpen ({(⟨v₂, hv₂⟩ : S)} : Set S) := isOpen_discrete _
    obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := isOpen_induced_iff.mp h1_open
    obtain ⟨U₂, hU₂_open, hU₂_eq⟩ := isOpen_induced_iff.mp h2_open
    have hv₁_mem : v₁ ∈ U₁ := show (⟨v₁, hv₁⟩ : S) ∈ Subtype.val ⁻¹' U₁ by rw [hU₁_eq]; rfl
    have hv₂_mem : v₂ ∈ U₂ := show (⟨v₂, hv₂⟩ : S) ∈ Subtype.val ⁻¹' U₂ by rw [hU₂_eq]; rfl
    have hU₁_inter : ∀ v ∈ S, v ∈ U₁ → v = v₁ := fun v hv hvU ↦
      congrArg Subtype.val (show (⟨v, hv⟩ : S) ∈ ({⟨v₁, hv₁⟩} : Set S) by rw [← hU₁_eq]; exact hvU)
    have hU₂_inter : ∀ v ∈ S, v ∈ U₂ → v = v₂ := fun v hv hvU ↦
      congrArg Subtype.val (show (⟨v, hv⟩ : S) ∈ ({⟨v₂, hv₂⟩} : Set S) by rw [← hU₂_eq]; exact hvU)
    let eval1 : Γ → (Fin 2 → ℝ) := fun g ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v₁
    let eval2 : Γ → (Fin 2 → ℝ) := fun g ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v₂
    have heval_cont : ∀ v : Fin 2 → ℝ,
        Continuous (fun g : Γ ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := fun v ↦ by
      refine continuous_pi fun i ↦ ?_
      have hsum : (fun g : Γ ↦ ((g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) i) =
          fun g : Γ ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 * v 0 +
            (g.1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 * v 1 := by
        ext g; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hsum]
      have hmat : Continuous (fun g : Γ ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hentry : ∀ j, Continuous (fun g : Γ ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := fun j ↦
        (continuous_apply (ι := Fin 2) (A := fun _ ↦ ℝ) j).comp
          ((continuous_apply (ι := Fin 2) (A := fun _ ↦ Fin 2 → ℝ) i).comp hmat)
      exact ((hentry 0).mul continuous_const).add ((hentry 1).mul continuous_const)
    have hW_open : IsOpen (eval1 ⁻¹' U₁ ∩ eval2 ⁻¹' U₂) :=
      (hU₁_open.preimage (heval_cont v₁)).inter (hU₂_open.preimage (heval_cont v₂))
    have hW_eq : eval1 ⁻¹' U₁ ∩ eval2 ⁻¹' U₂ = {(1 : Γ)} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg1, hg2⟩
        have hfix1 : (g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v₁ = v₁ :=
          hU₁_inter _ (hS_inv g.1 g.2 v₁ hv₁) hg1
        have hfix2 : (g.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v₂ = v₂ :=
          hU₂_inter _ (hS_inv g.1 g.2 v₂ hv₂) hg2
        have hdet_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
          intro hdet0
          by_cases hv1_0 : v₁ 0 = 0
          · by_cases hv1_1 : v₁ 1 = 0
            · exact hind.ne_zero (0 : Fin 2) (by ext i; fin_cases i <;> assumption)
            · have hv2_0 : v₂ 0 = 0 := (mul_eq_zero.mp (by
                linear_combination -hdet0 + v₂ 1 * hv1_0)).resolve_left hv1_1
              exact hv1_1 (Fintype.linearIndependent_iff.mp hind ![-v₂ 1, v₁ 1] (by
                ext i; fin_cases i <;> [simp [Fin.sum_univ_two, hv1_0, hv2_0];
                  (simp [Fin.sum_univ_two]; ring)]) 1)
          · exact hv1_0 (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hind ![v₂ 0, -v₁ 0] (by
              ext i; fin_cases i <;> [(simp [Fin.sum_univ_two]; ring);
                (simp [Fin.sum_univ_two]; linear_combination -hdet0)]) 1))
        have hA : (g.1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          set A := (g.1 : Matrix (Fin 2) (Fin 2) ℝ)
          have h10 := congrFun hfix1 0; have h11 := congrFun hfix1 1
          have h20 := congrFun hfix2 0; have h21 := congrFun hfix2 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h10 h11 h20 h21
          ext i j; fin_cases i <;> fin_cases j
          · change A 0 0 = 1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (A 0 0 - 1) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
              = 0 by linear_combination v₂ 1 * h10 - v₁ 1 * h20)).resolve_right hdet_ne)
          · change A 0 1 = 0
            exact (mul_eq_zero.mp (show A 0 1 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 by
              linear_combination -v₂ 0 * h10 + v₁ 0 * h20)).resolve_right hdet_ne
          · change A 1 0 = 0
            exact (mul_eq_zero.mp (show A 1 0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 by
              linear_combination v₂ 1 * h11 - v₁ 1 * h21)).resolve_right hdet_ne
          · change A 1 1 = 1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (A 1 1 - 1) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
              = 0 by linear_combination -v₂ 0 * h11 + v₁ 0 * h21)).resolve_right hdet_ne)
        exact Subtype.ext (Subtype.ext hA)
      · rintro rfl
        exact ⟨by simpa [eval1, Matrix.one_mulVec] using hv₁_mem,
          by simpa [eval2, Matrix.one_mulVec] using hv₂_mem⟩
    rw [← hW_eq]
    exact hW_open
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hmul : IsOpen ((g⁻¹ * ·) ⁻¹' ({(1 : Γ)} : Set Γ)) :=
    hopen_one.preimage (continuous_const.mul continuous_id)
  have heq : (g⁻¹ * ·) ⁻¹' ({(1 : Γ)} : Set Γ) = {g} := by ext x; simp
  rwa [heq] at hmul

/-- **Discreteness of the Veech group via rigid spines**: if the set of developed holonomy vectors
of rigid spines on an infinite-type translation surface `X` is discrete in $\mathbb{R}^2$ and
contains two $\mathbb{R}$-linearly independent vectors, then `veechGroup X` is discrete. -/
theorem discreteTopology_veechGroup_of_rigidSpines (X : InfiniteTranslationSurface.{u})
    (hdisc : DiscreteTopology (rigidSpineHolonomies X))
    {v₁ v₂ : Fin 2 → ℝ} (hv₁ : v₁ ∈ rigidSpineHolonomies X) (hv₂ : v₂ ∈ rigidSpineHolonomies X)
    (hind : LinearIndependent ℝ ![v₁, v₂]) : DiscreteTopology (veechGroup X) :=
  discreteTopology_of_invariant_discrete_span hdisc
    (fun _ hg _ hv ↦ mulVec_mem_rigidSpineHolonomies hg hv) hv₁ hv₂ hind

end PaperLib.Dynamics.Teichmuller.InfiniteSurface
