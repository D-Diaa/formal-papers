/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding

import PaperLib.Geometry.Riemannian.NashCorollaries
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Nash Embedding Dimension of a Smooth Manifold

This module defines the **Nash dimension** `RiemannianGeometry.nashDim I M` of a `C¹` smooth
manifold `M`: the smallest natural number `N` such that `M`, equipped with any `C^∞` Riemannian
metric, admits a `C^∞` isometric embedding into `EuclideanSpace ℝ (Fin N)`.

Using Nash's smooth isometric embedding theorem
(`TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash`), the defining set is nonempty on every
second-countable Hausdorff boundaryless finite-dimensional smooth manifold, yielding
`RiemannianGeometry.nashDim I M ≤ TauCeti.nashEmbeddingDim (Module.finrank ℝ E)` and an embedding
into `ℝ^(RiemannianGeometry.nashDim I M)`. We also establish pointwise inner-product metric-bundle
congruence, `C^∞` diffeomorphism invariance, empty-manifold evaluation, dimensional lower bounds
on nonempty and compact manifolds, and the round-sphere bound `n + 1 ≤ nashDim (𝓡 n) Sⁿ`.

All results are proved unconditionally in PaperLib under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `RiemannianGeometry.nashDim`: the Nash embedding dimension of a smooth manifold `M`.

## Main results

* `Bundle.RiemannianBundle.isIsometricImmersion_congr`,
  `Bundle.RiemannianBundle.isIsometricEmbedding_congr`: pointwise inner-product congruence for `C^r`
  isometric immersions and isometric embeddings.
* `RiemannianGeometry.nashDim_def`, `RiemannianGeometry.nashDim_le_of_forall`: definitional
  unfolding and universal upper-bound criterion for `RiemannianGeometry.nashDim`.
* `RiemannianGeometry.nashDim_le_nashEmbeddingDim`,
  `RiemannianGeometry.exists_isIsometricEmbedding_nashDim`,
  `RiemannianGeometry.exists_isIsometricEmbedding_nashDim_of_bundle`: Nash's upper bound and
  existence of `C^∞` isometric embeddings into `ℝ^(RiemannianGeometry.nashDim I M)`.
* `RiemannianGeometry.nashDim_le_of_diffeomorph`,
  `RiemannianGeometry.nashDim_eq_of_diffeomorph`: monotonicity and invariance of
  `RiemannianGeometry.nashDim` under `C^∞` diffeomorphisms.
* `RiemannianGeometry.nashDim_empty`, `RiemannianGeometry.finrank_le_nashDim`,
  `RiemannianGeometry.finrank_add_one_le_nashDim_of_compactSpace`,
  `RiemannianGeometry.succ_le_nashDim_sphere`: empty-manifold value, tangent-dimension lower
  bound, compact codimension-zero obstruction bound, and round-sphere lower bound.

## References

* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York, Chapters 1, 2,
  4, and 13, doi:10.1007/978-1-4419-9982-5.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018.
* J. Nash, *The imbedding problem for Riemannian manifolds*, Ann. of Math. (2) **63** (1956),
  no. 1, 20–63.
* M. Günther, *Zum Einbettungssatz von J. Nash*, Math. Nachr. **144** (1989), 165–187.

## Tags

Riemannian manifold, isometric embedding, Nash dimension, diffeomorphism invariance
-/

public section

open Bundle Manifold Metric Set Topology TauCeti
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold TauCeti

noncomputable section

/-! ### Metric-bundle congruence for isometric immersions and embeddings -/

namespace Bundle.RiemannianBundle

section Congruence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private lemma inner_riemannianBundle_eq
    (hRB : RiemannianBundle (fun x : M ↦ TangentSpace I x)) (x : M) (v w : TangentSpace I x) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := hRB
    Inner.inner ℝ v w = hRB.g.inner x v w := rfl

/-- Two `RiemannianBundle` structures on `M` with the same pointwise inner product define the
same `C^r` isometric immersions into `N`. -/
theorem isIsometricImmersion_congr
    (h₁ h₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ (x : M) (v w : TangentSpace I x), h₁.g.inner x v w = h₂.g.inner x v w)
    {r : ℕ∞ω} {f : M → N} :
    (@IsIsometricImmersion E _ _ H _ I M _ _ h₁ F _ _ G _ J N _ _ _ r f) ↔
      (@IsIsometricImmersion E _ _ H _ I M _ _ h₂ F _ _ G _ J N _ _ _ r f) := by
  simp only [@isIsometricImmersion_iff E _ _ H _ I M _ _ h₁,
    @isIsometricImmersion_iff E _ _ H _ I M _ _ h₂]
  refine and_congr_right fun _ ↦ forall₃_congr fun x v w ↦ ?_
  rw [inner_riemannianBundle_eq h₁, inner_riemannianBundle_eq h₂, hinner x v w]

/-- Two `RiemannianBundle` structures on `M` with the same pointwise inner product define the
same `C^r` isometric embeddings into `N`. -/
theorem isIsometricEmbedding_congr
    (h₁ h₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ (x : M) (v w : TangentSpace I x), h₁.g.inner x v w = h₂.g.inner x v w)
    {r : ℕ∞ω} {f : M → N} :
    (@IsIsometricEmbedding E _ _ H _ I M _ _ h₁ F _ _ G _ J N _ _ _ r f) ↔
      (@IsIsometricEmbedding E _ _ H _ I M _ _ h₂ F _ _ G _ J N _ _ _ r f) := by
  simp only [@isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding E _ _ H _ I M _ _ h₁,
    @isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding E _ _ H _ I M _ _ h₂,
    isIsometricImmersion_congr h₁ h₂ hinner]

end Congruence

end Bundle.RiemannianBundle

/-! ### Nash dimension of a smooth manifold -/

namespace RiemannianGeometry

section NashDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **Nash dimension** of a smooth manifold `M`: the smallest `N : ℕ` such that `M` equipped
with any `C^∞` Riemannian metric admits a `C^∞` isometric embedding into `ℝ^N`. -/
@[expose] def nashDim : ℕ :=
  sInf {N : ℕ | ∀ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f}

/-- Definitional unfolding of `RiemannianGeometry.nashDim`. -/
theorem nashDim_def :
    nashDim I M =
      sInf {N : ℕ | ∀ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        ∃ f : M → EuclideanSpace ℝ (Fin N),
          let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
          IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f} :=
  rfl

variable {I M}

/-- If every `C^∞` Riemannian metric on `M` embeds `C^∞` isometrically into `ℝ^N`, then
`nashDim I M ≤ N`. -/
theorem nashDim_le_of_forall {N : ℕ}
    (h : ∀ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∃ f : M → EuclideanSpace ℝ (Fin N),
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
        IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f) :
    nashDim I M ≤ N :=
  Nat.sInf_le h

private theorem exists_nash_for_metric [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsIsometricEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)

/-- On every second-countable Hausdorff boundaryless finite-dimensional smooth manifold, the Nash
dimension is bounded above by `nashEmbeddingDim (Module.finrank ℝ E)`. -/
theorem nashDim_le_nashEmbeddingDim [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M] :
    nashDim I M ≤ nashEmbeddingDim (Module.finrank ℝ E) :=
  nashDim_le_of_forall exists_nash_for_metric

/-- Every `C^∞` Riemannian metric on a second-countable Hausdorff boundaryless finite-dimensional
smooth manifold `M` admits a `C^∞` isometric embedding into `ℝ^(nashDim I M)`. -/
theorem exists_isIsometricEmbedding_nashDim [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashDim I M)),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashDim I M))) ∞ f := by
  let S : Set ℕ :=
    {N : ℕ | ∀ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∃ f : M → EuclideanSpace ℝ (Fin N),
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
        IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f}
  have hne : S.Nonempty := ⟨nashEmbeddingDim (Module.finrank ℝ E), exists_nash_for_metric⟩
  exact Nat.sInf_mem hne g

/-- Bundle-instance variant of `RiemannianGeometry.exists_isIsometricEmbedding_nashDim`. -/
theorem exists_isIsometricEmbedding_nashDim_of_bundle [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]
    [hRB : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashDim I M)),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashDim I M))) ∞ f := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_nashDim g
  refine ⟨f,
    (Bundle.RiemannianBundle.isIsometricEmbedding_congr ⟨g.toRiemannianMetric⟩ hRB ?_).mp hf⟩
  intro x v w
  exact Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w

end NashDim

/-! ### Diffeomorphism invariance and lower bounds -/

section InvarianceAndBounds

private lemma diffeomorph_isIsometricEmbedding_pullback
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂)
    (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)) :
    let hinv : ∀ y : M₂, Function.Injective (mfderiv I₂ I₁ Φ.symm y) := fun y ↦
      (Diffeomorph.isInvertible_mfderiv (Φ := Φ.symm) (x := y) (by simp)).injective
    let g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
      g₁.pullback Φ.symm (Φ.symm.contMDiff.of_le (by simp)) hinv
    let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.toRiemannianMetric⟩
    IsIsometricEmbedding I₁ I₂ ∞ Φ := by
  intro hinv g₂
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.toRiemannianMetric⟩
  rw [isIsometricEmbedding_iff]
  refine ⟨Φ.isSmoothEmbedding_comp (by simp) (IsSmoothEmbedding.id (I := I₁)), fun x v w ↦ ?_⟩
  change g₂.inner (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = g₁.inner x v w
  simp only [g₂, Bundle.ContMDiffRiemannianMetric.pullback_inner]
  have hmd_Φ : MDifferentiableAt I₁ I₂ Φ x := (Φ.mdifferentiable (by simp)).mdifferentiableAt
  have hmd_symm : MDifferentiableAt I₂ I₁ Φ.symm (Φ x) :=
    (Φ.symm.mdifferentiable (by simp)).mdifferentiableAt
  have hcomp (u : TangentSpace I₁ x) :
      mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x u) = u := by
    rw [← mfderiv_comp_apply x hmd_symm hmd_Φ]
    have hid : (⇑Φ.symm ∘ ⇑Φ) = id := funext fun z ↦ Φ.left_inv z
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply]
  have hinner_eq (y : M₁) (hy : y = x) (a b : TangentSpace I₁ y)
      (ha : (a : E₁) = (v : E₁)) (hb : (b : E₁) = (w : E₁)) :
      g₁.inner y a b = g₁.inner x v w := by
    subst hy
    have ha' : a = v := ha
    have hb' : b = w := hb
    subst ha' hb'
    rfl
  exact hinner_eq (Φ.symm (Φ x)) (Φ.symm_apply_apply x) _ _ (hcomp v) (hcomp w)

/-- A `C^∞` diffeomorphism `M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂` implies `nashDim I₁ M₁ ≤ nashDim I₂ M₂`. -/
theorem nashDim_le_of_diffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂]
    [SecondCountableTopology M₂] [IsManifold I₂ ∞ M₂]
    (Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂) :
    nashDim I₁ M₁ ≤ nashDim I₂ M₂ := by
  refine nashDim_le_of_forall fun g₁ ↦ ?_
  let hinv : ∀ y : M₂, Function.Injective (mfderiv I₂ I₁ Φ.symm y) := fun y ↦
    (Diffeomorph.isInvertible_mfderiv (Φ := Φ.symm) (x := y) (by simp)).injective
  let g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
    g₁.pullback Φ.symm (Φ.symm.contMDiff.of_le (by simp)) hinv
  obtain ⟨f₂, hf₂⟩ := exists_isIsometricEmbedding_nashDim g₂
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.toRiemannianMetric⟩
  exact ⟨f₂ ∘ Φ,
    TauCeti.IsIsometricEmbedding.comp hf₂ (diffeomorph_isIsometricEmbedding_pullback Φ g₁)
      (by simp)⟩

/-- Diffeomorphic manifolds have the same Nash dimension. -/
theorem nashDim_eq_of_diffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁]
    [SecondCountableTopology M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂]
    [SecondCountableTopology M₂] [IsManifold I₂ ∞ M₂]
    (Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂) :
    nashDim I₁ M₁ = nashDim I₂ M₂ :=
  le_antisymm (nashDim_le_of_diffeomorph Φ) (nashDim_le_of_diffeomorph Φ.symm)

/-- The Nash dimension of an empty manifold is `0`. -/
theorem nashDim_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsEmpty M] :
    nashDim I M = 0 := by
  refine Nat.eq_zero_of_le_zero (nashDim_le_of_forall fun g ↦ ?_)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  refine ⟨isEmptyElim, ?_⟩
  rw [isIsometricEmbedding_iff, isSmoothEmbedding_iff]
  have himm : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞
      (isEmptyElim : M → EuclideanSpace ℝ (Fin 0)) :=
    IsImmersionOfComplement.isImmersion (F := Unit)
      (f := (isEmptyElim : M → EuclideanSpace ℝ (Fin 0))) fun x ↦ isEmptyElim x
  refine ⟨⟨himm, ?_⟩, isEmptyElim⟩
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ ?_⟩, isEmptyElim⟩
  rw [Set.eq_empty_of_isEmpty s]
  exact ⟨fun _ ↦ ⟨∅, isOpen_empty, Set.preimage_empty⟩, fun _ ↦ isOpen_empty⟩

/-- For any nonempty manifold admitting a `C^∞` Riemannian metric, `dim M ≤ nashDim I M`. -/
theorem finrank_le_nashDim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    Module.finrank ℝ E ≤ nashDim I M := by
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_nashDim_of_bundle (I := I) (M := M)
  have hle := hf.isIsometricImmersion.finrank_le
  rwa [finrank_euclideanSpace_fin] at hle

/-- For any nonempty compact boundaryless positive-dimensional smooth Riemannian manifold,
`dim M + 1 ≤ nashDim I M`. -/
theorem finrank_add_one_le_nashDim_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hE : 0 < Module.finrank ℝ E) :
    Module.finrank ℝ E + 1 ≤ nashDim I M := by
  have : SecondCountableTopology M := by
    have : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have hle : Module.finrank ℝ E ≤ nashDim I M := finrank_le_nashDim (I := I) (M := M)
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_nashDim_of_bundle (I := I) (M := M)
    have hcomp : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
        (euclideanSpaceIncl (nashDim I M) (Module.finrank ℝ E) ∘ f) :=
      ((isIsometricEmbedding_euclideanSpaceIncl heq.ge).isIsometricImmersion.of_le (by simp)).comp
        (hf.isIsometricImmersion.of_le (by simp)) le_rfl
    exact not_exists_isIsometricImmersion_euclideanSpace_of_compactSpace (I := I) (M := M) hE
      ⟨_, hcomp⟩
  · omega

/-- Base-case lower bound: for `n ≥ 1`, the round `n`-sphere satisfies
`n + 1 ≤ nashDim (𝓡 n) Sⁿ`. -/
theorem succ_le_nashDim_sphere {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ nashDim (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1))).mpr
    (zero_le_one : (0 : ℝ) ≤ 1)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨⟨p, hp⟩⟩
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have h := finrank_add_one_le_nashDim_of_compactSpace (I := 𝓡 n)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) hpos
  rwa [finrank_euclideanSpace_fin] at h

end InvarianceAndBounds

end RiemannianGeometry

end
