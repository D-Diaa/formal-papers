/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Orthogonal Complement Distributions, Orthonormal Frames, and Global Section Extensions

Let `M` be a `C^1` manifold modelled on a real normed space `E` and equipped with a `C^n`
Riemannian metric on its tangent bundle, and let `D : Π x : M, Submodule ℝ (TangentSpace I x)` be a
`C^n` tangent distribution of rank `k` (`TauCeti.IsContMDiffDistribution I n k D`).

This module establishes the smooth Riemannian bundle geometry of `D` and its fibrewise orthogonal
complement `x ↦ (D x)ᗮ`:

1. **Local orthonormal frames (`exists_orthonormal_isDistributionFrameOn`)**: applying fibrewise
   normalized Gram–Schmidt (`ContMDiffAt.gramSchmidtNormed_bundle`) to a local `C^n` frame of `D`
   produces a `C^n` local frame of `D` whose vectors are orthonormal at every point of the frame
   neighbourhood.
2. **Smoothness of orthogonal projections (`contMDiff_starProjection`,
   `contMDiff_starProjection_orthogonal`)**: when `E` is finite-dimensional and `M` is `C^(n + 1)`,
   expressing `(D x).starProjection` in a local orthonormal frame of `D` shows that both
   `x ↦ (D x).starProjection` and `x ↦ (D x)ᗮ.starProjection` are `C^n` sections of the tangent
   endomorphism bundle.
3. **Orthogonal complement distribution (`orthogonal`, `exists_orthonormal_adapted_frames`)**:
   projecting a local trivialization frame of `TM` orthogonally onto `Dᗮ` and extracting a linearly
   independent subfamily on an open neighbourhood shows that `x ↦ (D x)ᗮ` is a `C^n` distribution
   of rank `Module.finrank ℝ E - k`, yielding simultaneous `C^n` orthonormal local frames adapted to
   the splitting `TM = D ⊕ Dᗮ`.
4. **Global smooth section extensions (`exists_contMDiff_section_apply_eq`,
   `exists_contMDiff_section_orthogonal_apply_eq`)**: on a finite-dimensional Hausdorff `C^∞`
   manifold, cutting off a local smooth extension by a smooth bump function extends any tangent
   vector in `D p` (or `(D p)ᗮ`) to a globally smooth vector field valued everywhere in `D`
   (respectively `Dᗮ`).

## Main declarations

* `PaperLib.IsContMDiffDistribution.exists_orthonormal_isDistributionFrameOn`: local `C^n`
  orthonormal frame of a `C^n` distribution on a `C^1` manifold with a `C^n` Riemannian metric.
* `PaperLib.IsContMDiffDistribution.contMDiff_starProjection`: `C^n` regularity of the fibrewise
  orthogonal projection `x ↦ (D x).starProjection` as a tangent endomorphism bundle section.
* `PaperLib.IsContMDiffDistribution.contMDiff_starProjection_orthogonal`: `C^n` regularity of the
  orthogonal-complement projection `x ↦ (D x)ᗮ.starProjection`.
* `PaperLib.IsContMDiffDistribution.finrank_orthogonal_eq`: each orthogonal-complement fibre
  `(D x)ᗮ` has dimension `Module.finrank ℝ E - k`.
* `PaperLib.IsContMDiffDistribution.orthogonal`: the orthogonal complement `x ↦ (D x)ᗮ` of a `C^n`
  distribution of rank `k` is a `C^n` distribution of rank `Module.finrank ℝ E - k`.
* `PaperLib.IsContMDiffDistribution.exists_orthonormal_adapted_frames`: simultaneous `C^n`
  orthonormal local frames of `D` and `Dᗮ` on a common open neighbourhood.
* `PaperLib.IsContMDiffDistribution.exists_contMDiff_section_apply_eq`: global `C^∞` vector field
  valued in `D` realizing a prescribed vector `v ∈ D p` at `p`.
* `PaperLib.IsContMDiffDistribution.exists_contMDiff_section_orthogonal_apply_eq`: global `C^∞`
  vector field valued in `Dᗮ` realizing a prescribed vector `v ∈ (D p)ᗮ` at `p`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2.
-/

public section

noncomputable section

open Bundle InnerProductSpace Manifold Module Set TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold

namespace PaperLib.IsContMDiffDistribution

/-! ### 1. Local orthonormal frames of distributions -/

section OrthonormalFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- Every point of a `C^1` manifold equipped with a `C^n` Riemannian metric has an open
neighbourhood on which a `C^n` distribution `D` of rank `k` admits a `C^n` local frame whose
vectors are orthonormal at each point. -/
theorem exists_orthonormal_isDistributionFrameOn
    (hD : IsContMDiffDistribution I n k D) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ X : Fin k → Π y : M, TangentSpace I y,
        IsDistributionFrameOn I n D X U ∧ ∀ y ∈ U, Orthonormal ℝ (X · y) := by
  obtain ⟨U, hU, hx₀, Y, hY⟩ := isContMDiffDistribution_iff.mp hD x₀
  let X : Fin k → Π y : M, TangentSpace I y :=
    fun i y ↦ gramSchmidtNormed ℝ (fun j ↦ Y j y) i
  refine ⟨U, hU, hx₀, X, ⟨fun i y hy ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩,
    fun y hy ↦ gramSchmidtNormed_orthonormal (hY.linearIndependent hy)⟩
  · apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.gramSchmidtNormed_bundle (I := I) (F := E) (v := Y) (j := i)
    · exact fun j _ ↦ (hY.contMDiffOn j).contMDiffAt (hU.mem_nhds hy)
    · exact (hY.linearIndependent hy).linearIndepOn _
  · exact (gramSchmidtNormed_orthonormal (hY.linearIndependent hy)).linearIndependent
  · rw [span_gramSchmidtNormed_range, span_gramSchmidt, hY.span_eq hy]

end OrthonormalFrame

/-! ### 2. Smoothness of orthogonal projections and the orthogonal complement distribution -/

private theorem orthonormal_sum_inner_smul_eq_starProjection {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Submodule ℝ V} [S.HasOrthogonalProjection]
    {X : Fin k → V} (horth : Orthonormal ℝ X) (hspan : Submodule.span ℝ (range X) = S)
    (v : V) :
    ∑ i, inner ℝ (X i) v • X i = S.starProjection v := by
  let u : V := ∑ i, inner ℝ (X i) v • X i
  have hu : u ∈ S := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinner (j : Fin k) : inner ℝ (X j) u = inner ℝ (X j) v := by
    classical
    simp only [u, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp horth, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsub : v - u ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hspan] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [inner_sub_right, hinner j, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hu hsub).symm

section OrthogonalDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {n : ℕ∞ω} {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- Every orthogonal-complement fibre `(D x)ᗮ` of a `C^n` distribution `D` of rank `k` has
dimension `Module.finrank ℝ E - k`. -/
theorem finrank_orthogonal_eq (hD : IsContMDiffDistribution I n k D) (x : M) :
    Module.finrank ℝ (D x)ᗮ = Module.finrank ℝ E - k := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (D x)
  rw [hD.finrank_eq x, TauCeti.finrank_tangentSpace] at hsum
  omega

variable [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- For a `C^n` distribution `D` of rank `k` on a `C^(n + 1)` Riemannian manifold with `C^n`
metric, the fibrewise orthogonal projection `x ↦ (D x).starProjection` is a `C^n` section of the
tangent endomorphism bundle. -/
theorem contMDiff_starProjection (hD : IsContMDiffDistribution I n k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (D x).starProjection) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  intro a
  obtain ⟨U, hU, haU, X, hX, horth⟩ := exists_orthonormal_isDistributionFrameOn hD a
  let e := trivializationAt E (TangentSpace I) a
  have hae : a ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  let b := Module.finBasis ℝ E
  have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := n) (e := e) (e' := e) b
    (f := id) contMDiffOn_id (fun _ hx ↦ ⟨hx.2, hx.2⟩) (u := U ∩ e.baseSet)
    (A := fun x ↦ (D x).starProjection) fun m x hx ↦ by
      have hF : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y (e.localFrame b m y)) (U ∩ e.baseSet) :=
        (e.contMDiffOn_localFrame_baseSet (I := I) n b m).mono inter_subset_right
      have hcoeff (i : Fin k) : ContMDiffOn I 𝓘(ℝ) n
          (fun y ↦ inner ℝ (X i y) (e.localFrame b m y)) (U ∩ e.baseSet) :=
        ContMDiffOn.inner_bundle (IB := I) (n := n) (F := E)
          (E := fun y : M ↦ TangentSpace I y) (b := id)
          ((hX.contMDiffOn i).mono inter_subset_left) hF
      have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y
            (∑ i, inner ℝ (X i y) (e.localFrame b m y) • X i y)) (U ∩ e.baseSet) :=
        ContMDiffOn.sum_section fun i _ ↦
          (hcoeff i).smul_section ((hX.contMDiffOn i).mono inter_subset_left)
      have hcongr : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y ((D y).starProjection (e.localFrame b m y)))
          (U ∩ e.baseSet) :=
        hsum.congr fun y hy ↦ congrArg (TotalSpace.mk' E y)
          (orthonormal_sum_inner_smul_eq_starProjection (horth y hy.1) (hX.span_eq hy.1) _).symm
      exact hcongr x hx
  exact hs.contMDiffAt ((hU.inter e.open_baseSet).mem_nhds ⟨haU, hae⟩)

/-- For a `C^n` distribution `D` of rank `k` on a `C^(n + 1)` Riemannian manifold with `C^n`
metric, the orthogonal-complement projection `x ↦ (D x)ᗮ.starProjection` is a `C^n` section of the
tangent endomorphism bundle. -/
theorem contMDiff_starProjection_orthogonal (hD : IsContMDiffDistribution I n k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (D x)ᗮ.starProjection) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    (TauCeti.contMDiff_hom_bundle_iff _).mpr contMDiff_id
  refine (hid.sub_section (contMDiff_starProjection hD)).congr fun x ↦ ?_
  simp only [Pi.sub_apply, Submodule.starProjection_orthogonal]

/-- The fibrewise orthogonal complement `x ↦ (D x)ᗮ` of a `C^n` distribution `D` of rank `k` on a
`C^(n + 1)` Riemannian manifold with `C^n` metric is a `C^n` distribution of rank
`Module.finrank ℝ E - k`. -/
theorem orthogonal (hD : IsContMDiffDistribution I n k D) :
    IsContMDiffDistribution I n (Module.finrank ℝ E - k) (fun x ↦ (D x)ᗮ) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  refine isContMDiffDistribution_iff.mpr fun x₀ ↦ ?_
  let r := Module.finrank ℝ E - k
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have he (x : M) (hx : x ∈ e.baseSet) (v : TangentSpace I x) :
      e.continuousLinearEquivAt ℝ x hx v = (e ⟨x, v⟩).2 :=
    congrFun (e.continuousLinearEquivAt_apply ℝ x hx) v
  let b := Module.finBasis ℝ E
  let Y : Fin (Module.finrank ℝ E) → Π x : M, TangentSpace I x :=
    fun j x ↦ (D x)ᗮ.starProjection (e.localFrame b j x)
  have hY (j : Fin (Module.finrank ℝ E)) : CMDiff[e.baseSet] n (T% (Y j)) :=
    (contMDiff_starProjection_orthogonal hD).contMDiffOn.clm_bundle_apply
      (e.contMDiffOn_localFrame_baseSet (I := I) n b j)
  have hYmem (j : Fin (Module.finrank ℝ E)) (x : M) : Y j x ∈ (D x)ᗮ :=
    (D x)ᗮ.starProjection_apply_mem _
  have hspan (x : M) (hx : x ∈ e.baseSet) :
      Submodule.span ℝ (range (Y · x)) = (D x)ᗮ := by
    refine le_antisymm (Submodule.span_le.mpr (range_subset_iff.mpr fun j ↦ hYmem j x))
      fun w hw ↦ ?_
    have hw_exp := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hx w
    have hw_proj : (D x)ᗮ.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
    rw [← hw_proj, hw_exp, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨κ, a, ha, hsa, hla⟩ := exists_linearIndependent' ℝ (Y · x₀)
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hκ : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hla, hsa, hspan x₀ hx₀, finrank_orthogonal_eq hD x₀]
  let f : Fin r → Fin (Module.finrank ℝ E) := a ∘ (Fintype.equivFinOfCardEq hκ).symm
  let Z : Fin r → Π x : M, TangentSpace I x := fun j ↦ Y (f j)
  let T : M → Fin r → E := fun x j ↦ (e ⟨x, Z j x⟩).2
  have hT : ContinuousOn T e.baseSet := continuousOn_pi.mpr fun j ↦
    continuous_snd.comp_continuousOn (e.continuousOn.comp (hY (f j)).continuousOn
      fun x hx ↦ e.mem_source.mpr hx)
  have hTli (x : M) (hx : x ∈ e.baseSet) :
      LinearIndependent ℝ (T x) ↔ LinearIndependent ℝ (Z · x) := by
    have hTeq : T x = e.continuousLinearEquivAt ℝ x hx ∘ (Z · x) :=
      funext fun j ↦ (he x hx _).symm
    rw [hTeq]
    exact LinearMap.linearIndependent_iff (e.continuousLinearEquivAt ℝ x hx).toLinearMap
      (LinearEquiv.ker _)
  let U := e.baseSet ∩ T ⁻¹' {v | LinearIndependent ℝ v}
  have hUli {x : M} (hx : x ∈ U) : LinearIndependent ℝ (Z · x) := (hTli x hx.1).mp hx.2
  refine ⟨U, hT.isOpen_inter_preimage e.open_baseSet isOpen_setOfPred_linearIndependent,
    ⟨hx₀, (hTli x₀ hx₀).mpr (hla.comp _ (Fintype.equivFinOfCardEq hκ).symm.injective)⟩, Z,
    ⟨fun j ↦ (hY (f j)).mono inter_subset_left, hUli, fun {x} hx ↦ ?_⟩⟩
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (range_subset_iff.mpr fun j ↦ hYmem (f j) x)) ?_
  rw [finrank_span_eq_card (hUli hx), Fintype.card_fin, finrank_orthogonal_eq hD x]

/-- Near any point `p` of a `C^(n + 1)` Riemannian manifold with `C^n` metric, a `C^n` distribution
`D` of rank `k` and its orthogonal complement `Dᗮ` simultaneously admit `C^n` orthonormal local
frames on a common open neighbourhood of `p`. -/
theorem exists_orthonormal_adapted_frames (hD : IsContMDiffDistribution I n k D) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ (X : Fin k → Π y : M, TangentSpace I y)
        (Y : Fin (Module.finrank ℝ E - k) → Π y : M, TangentSpace I y),
        IsDistributionFrameOn I n D X U ∧ (∀ y ∈ U, Orthonormal ℝ (X · y)) ∧
        IsDistributionFrameOn I n (fun x ↦ (D x)ᗮ) Y U ∧ (∀ y ∈ U, Orthonormal ℝ (Y · y)) := by
  obtain ⟨U₁, hU₁, hp₁, X, hX, horthX⟩ := exists_orthonormal_isDistributionFrameOn hD p
  obtain ⟨U₂, hU₂, hp₂, Y, hY, horthY⟩ :=
    exists_orthonormal_isDistributionFrameOn (orthogonal hD) p
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩, X, Y, hX.mono inter_subset_left,
    fun y hy ↦ horthX y hy.1, hY.mono inter_subset_right, fun y hy ↦ horthY y hy.2⟩

end OrthogonalDistribution

/-! ### 3. Global smooth section extensions for `D` and `Dᗮ` -/

section GlobalExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- On a finite-dimensional Hausdorff smooth manifold, every vector `v ∈ D p` of a smooth
distribution `D` extends to a globally smooth vector field `X` valued everywhere in `D` with
`X p = v`. -/
theorem exists_contMDiff_section_apply_eq (hD : IsContMDiffDistribution I ∞ k D)
    {p : M} {v : TangentSpace I p} (hv : v ∈ D p) :
    ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧ (∀ x, X x ∈ D x) ∧ X p = v := by
  obtain ⟨U, hU, hpU, V, hV, hVD, hVp⟩ := hD.exists_contMDiffOn_apply_eq ⟨v, hv⟩
  obtain ⟨ρ, hρU, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hpU)).mem_iff.mp (hU.mem_nhds hpU)
  refine ⟨(ρ : M → ℝ) • V,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρU hV, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact (D x).smul_mem (ρ x) (hVD x hx)
    · have hρx : ρ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρU h)
      change ρ x • V x ∈ D x
      rw [hρx, zero_smul]
      exact (D x).zero_mem
  · have hρp : ρ p = 1 := ρ.eventuallyEq_one.eq_of_nhds
    change ρ p • V p = v
    rw [hρp, one_smul, hVp]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a finite-dimensional Hausdorff smooth Riemannian manifold, every vector `v ∈ (D p)ᗮ`
orthogonal to a smooth distribution `D` at `p` extends to a globally smooth vector field `X`
valued everywhere in `Dᗮ` with `X p = v`. -/
theorem exists_contMDiff_section_orthogonal_apply_eq (hD : IsContMDiffDistribution I ∞ k D)
    {p : M} {v : TangentSpace I p} (hv : v ∈ (D p)ᗮ) :
    ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧ (∀ x, X x ∈ (D x)ᗮ) ∧ X p = v := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  exact exists_contMDiff_section_apply_eq (orthogonal hD) hv

end GlobalExtension

end PaperLib.IsContMDiffDistribution
