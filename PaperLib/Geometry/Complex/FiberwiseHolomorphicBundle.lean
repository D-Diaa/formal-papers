module

public import PaperLib.Geometry.Complex.AlmostComplexHermitian
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic

import Mathlib.Tactic.Module

/-!
# Fiberwise Holomorphic Vector Bundles, Line Cocycles, and Parametric Dolbeault Forms

This module develops the general geometric and cohomological theory of fiberwise (`𝒥`-)holomorphic
maps, vector bundles, line-bundle cocycles, and Dolbeault complexes over a product `T × X` carrying
a parameter-indexed family `J : T → AlmostComplexField I X` of almost complex structures on the
fiber manifold `X`:

1. **Fiberwise `𝒥`-holomorphic maps (`IsFamilyJHolomorphicOn`, `IsFamilyJHolomorphic`)**:
   continuous maps `f : T × X → Y` whose slices `x ↦ f (t, x)` are `(J t, J')`-holomorphic, with
   functoriality, restriction, constants, `T`-linear combinations, and scalar products.
2. **Fiberwise holomorphic vector bundles (`FiberwiseHolomorphicBundle`, `LocalCocycleSection`,
   `IsHolomorphicSectionOn`)**: complex vector bundles over `T × X` presented by `VectorBundleCore`
   cocycles whose transition maps into `F →L[ℂ] F` are `𝒥`-holomorphic on overlaps, together with
   partition-of-unity linear gluing of local `𝒥`-holomorphic sections preserving fine fiberwise
   approximation.
3. **Topological vs `𝒥`-holomorphic bundle isomorphisms and the cocycle Picard group
   (`IsTopologicallyBundleIsomorphic`, `IsHolomorphicallyBundleIsomorphic`,
   `FiberwiseLineCocycle`, `FiberwisePicard`)**: reflexivity, symmetry, forgetful implication from
   holomorphic to topological isomorphism, construction of rank-1 `FiberwiseHolomorphicBundle`s from
   multiplicative `ℂ`-valued 1-cocycles, and the `CommGroup` structure on `FiberwisePicard`.
4. **Parametric Dolbeault operator and cohomology (`familyDelBar`,
   `familyDelBar_comp_familyDelBar`, `FamilyDolbeaultCohomologySucc`)**: the fiberwise `∂̄_𝒥`
   operator on families of `(p,q)`-forms, `∂̄_𝒥² = 0` for integrable families, and the equivalence
   between global `∂̄_𝒥`-solvability and vanishing of `FamilyDolbeaultCohomologySucc`.
-/

@[expose] public section

namespace FiberwiseHolomorphic

open AlmostComplexGeometry ProperFiber Filter Function IsManifold Set Topology
open scoped ContDiff Manifold

section FamilyHolomorphicMaps

variable {T E H X E' H' Y E'' H'' Z : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- A map `f : T × X → Y` is *`𝒥$-holomorphic on `U ⊆ T × X`* if `f` is continuous on `U` and for
every `t : T`, the slice `x ↦ f (t, x)` is `(J t, J')`-holomorphic on `fiberSlice U t`. -/
def IsFamilyJHolomorphicOn (J : T → AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : T × X → Y) (U : Set (T × X)) : Prop :=
  ContinuousOn f U ∧
    ∀ t : T, IsJHolomorphicOn (J t) J' (fun x ↦ f (t, x)) (fiberSlice U t)

/-- Definitional unfolding of `IsFamilyJHolomorphicOn`. -/
theorem isFamilyJHolomorphicOn_def (J : T → AlmostComplexField I X)
    (J' : AlmostComplexField I' Y) (f : T × X → Y) (U : Set (T × X)) :
    IsFamilyJHolomorphicOn J J' f U ↔
      ContinuousOn f U ∧
        ∀ t : T, IsJHolomorphicOn (J t) J' (fun x ↦ f (t, x)) (fiberSlice U t) :=
  Iff.rfl

/-- A map `f : T × X → Y` is globally *`𝒥$-holomorphic* if `f` is continuous on `T × X` and every
slice `x ↦ f (t, x)` is `(J t, J')`-holomorphic on `X`. -/
def IsFamilyJHolomorphic (J : T → AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : T × X → Y) : Prop :=
  Continuous f ∧ ∀ t : T, IsJHolomorphic (J t) J' (fun x ↦ f (t, x))

/-- Definitional unfolding of `IsFamilyJHolomorphic`. -/
theorem isFamilyJHolomorphic_def (J : T → AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : T × X → Y) :
    IsFamilyJHolomorphic J J' f ↔
      Continuous f ∧ ∀ t : T, IsJHolomorphic (J t) J' (fun x ↦ f (t, x)) :=
  Iff.rfl

/-- Equivalence between `IsFamilyJHolomorphic` and `IsFamilyJHolomorphicOn ... Set.univ`. -/
theorem isFamilyJHolomorphic_iff_on_univ (J : T → AlmostComplexField I X)
    (J' : AlmostComplexField I' Y) (f : T × X → Y) :
    IsFamilyJHolomorphic J J' f ↔ IsFamilyJHolomorphicOn J J' f Set.univ := by
  rw [isFamilyJHolomorphic_def, isFamilyJHolomorphicOn_def, ← continuousOn_univ]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [fiberSlice_univ, isJHolomorphicOn_iff_at_of_isOpen isOpen_univ, isJHolomorphic_def]
  simp

/-- Any constant map `fun _ ↦ c` is `𝒥`-holomorphic on every subset `U ⊆ T × X`. -/
theorem isFamilyJHolomorphicOn_const (J : T → AlmostComplexField I X)
    (J' : AlmostComplexField I' Y) (c : Y) (U : Set (T × X)) :
    IsFamilyJHolomorphicOn J J' (fun _ ↦ c) U :=
  ⟨continuousOn_const, fun _ _ _ ↦ ⟨0, hasMFDerivWithinAt_const c _ _, fun _ ↦ by simp⟩⟩

/-- Restriction of a `𝒥`-holomorphic map between open subsets `U₁ ⊆ U₂ ⊆ T × X`. -/
theorem IsFamilyJHolomorphicOn.mono_open {J : T → AlmostComplexField I X}
    {J' : AlmostComplexField I' Y} {f : T × X → Y} {U₁ U₂ : Set (T × X)}
    (hf : IsFamilyJHolomorphicOn J J' f U₂) (hsub : U₁ ⊆ U₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    IsFamilyJHolomorphicOn J J' f U₁ := by
  refine ⟨hf.1.mono hsub, fun t ↦ ?_⟩
  have hslice₁ : IsOpen (fiberSlice U₁ t) := by
    rw [fiberSlice_def]
    exact hU₁.preimage (Continuous.prodMk_right t)
  have hslice₂ : IsOpen (fiberSlice U₂ t) := by
    rw [fiberSlice_def]
    exact hU₂.preimage (Continuous.prodMk_right t)
  rw [isJHolomorphicOn_iff_at_of_isOpen hslice₁]
  have h₂ := (isJHolomorphicOn_iff_at_of_isOpen hslice₂).mp (hf.2 t)
  exact fun x hx ↦ h₂ x (hsub hx)

/-- Composition of `𝒥`-holomorphic maps with a `(J', J'')`-holomorphic map `g : Y → Z`. -/
theorem IsFamilyJHolomorphic.comp_left {J : T → AlmostComplexField I X}
    {J' : AlmostComplexField I' Y} {J'' : AlmostComplexField I'' Z}
    {f : T × X → Y} {g : Y → Z}
    (hg : IsJHolomorphic J' J'' g) (hf : IsFamilyJHolomorphic J J' f) :
    IsFamilyJHolomorphic J J'' (g ∘ f) :=
  ⟨hg.continuous.comp hf.1, fun t ↦ hg.comp (hf.2 t)⟩

/-- Any continuous map `c : T → Y` depending only on `t ∈ T` defines a globally `𝒥`-holomorphic map
`(t, _) ↦ c t`. -/
theorem isFamilyJHolomorphic_of_base (J : T → AlmostComplexField I X)
    (J' : AlmostComplexField I' Y) {c : T → Y} (hc : Continuous c) :
    IsFamilyJHolomorphic J J' (fun p : T × X ↦ c p.1) := by
  refine ⟨hc.comp continuous_fst, fun t x ↦ ?_⟩
  refine ⟨0, hasMFDerivAt_const (c t) x, fun _ ↦ ?_⟩
  simp

end FamilyHolomorphicMaps

section NormedTargetOperations

variable {T E H X F : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma isJHolomorphicAt_comp_differentiableAt_complex {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {J : AlmostComplexField I X} {f : X → F₁} {g : F₁ → F₂} {x : X}
    (hg : DifferentiableAt ℂ g (f x))
    (hf : IsJHolomorphicAt J (AlmostComplexField.ofComplexManifold F₁ F₁) f x) :
    IsJHolomorphicAt J (AlmostComplexField.ofComplexManifold F₂ F₂) (g ∘ f) x := by
  have _ : IsManifold 𝓘(ℝ, F₁) ∞ F₁ := TauCeti.ComplexManifold.isManifold_real
  have _ : IsManifold 𝓘(ℝ, F₂) ∞ F₂ := TauCeti.ComplexManifold.isManifold_real
  have hg_pseudo := (TauCeti.isPseudoholomorphicAt_ofComplexManifold_iff
    (E := F₁) (M := F₁) (E' := F₂) (N := F₂) (f := g) (x := f x)).mpr hg.mdifferentiableAt
  rcases TauCeti.isPseudoholomorphicAt_iff_mfderiv.mp hg_pseudo with ⟨hdg, hcomm⟩
  have hg_J : IsJHolomorphicAt (AlmostComplexField.ofComplexManifold F₁ F₁)
      (AlmostComplexField.ofComplexManifold F₂ F₂) g (f x) :=
    ⟨mfderiv 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) g (f x), hdg.hasMFDerivAt, hcomm⟩
  exact IsJHolomorphicAt.comp (f := f) (g := g) hg_J hf

private lemma isJHolomorphicAt_prodMk_space {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {J : AlmostComplexField I X} {f : X → F₁} {g : X → F₂} {x : X}
    (hf : IsJHolomorphicAt J (AlmostComplexField.ofComplexManifold F₁ F₁) f x)
    (hg : IsJHolomorphicAt J (AlmostComplexField.ofComplexManifold F₂ F₂) g x) :
    IsJHolomorphicAt J (AlmostComplexField.ofComplexManifold (F₁ × F₂) (F₁ × F₂))
      (fun y ↦ (f y, g y)) x := by
  rcases hf with ⟨f', hf', hfJ⟩
  rcases hg with ⟨g', hg', hgJ⟩
  let f₀ : TangentSpace I x →L[ℝ] F₁ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp f'
  let g₀ : TangentSpace I x →L[ℝ] F₂ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).toContinuousLinearMap.comp g'
  let fg' : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, F₁ × F₂) (f x, g x) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x, g x)).symm.toContinuousLinearMap.comp
      (f₀.prod g₀)
  refine ⟨fg', ⟨hf'.1.prodMk hg'.1, ?_⟩, fun v ↦ ?_⟩
  · exact hf'.2.prodMk hg'.2
  · have h1 : f₀ (J x v) = Complex.I • f₀ v :=
      (hfJ v).trans (AlmostComplexField.ofComplexManifold_apply F₁ F₁ (f x) (f₀ v))
    have h2 : g₀ (J x v) = Complex.I • g₀ v :=
      (hgJ v).trans (AlmostComplexField.ofComplexManifold_apply F₂ F₂ (g x) (g₀ v))
    have hfg : (f₀.prod g₀) (J x v) = Complex.I • (f₀.prod g₀) v := Prod.ext h1 h2
    exact hfg.trans
      (AlmostComplexField.ofComplexManifold_apply (F₁ × F₂) (F₁ × F₂) (f x, g x)
        ((f₀.prod g₀) v)).symm

private lemma isOpen_fiberSlice_of_isOpen {U : Set (T × X)} (hU : IsOpen U) (t : T) :
    IsOpen (fiberSlice U t) := by
  rw [fiberSlice_def]
  exact hU.preimage (Continuous.prodMk_right t)

/-- Pointwise sum of two `F`-valued `𝒥`-holomorphic maps on an open set `U ⊆ T × X`. -/
theorem IsFamilyJHolomorphicOn.add {J : T → AlmostComplexField I X} {f g : T × X → F}
    {U : Set (T × X)} (hU : IsOpen U)
    (hf : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) f U)
    (hg : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) g U) :
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F)
      (fun p ↦ f p + g p) U := by
  refine ⟨hf.1.add hg.1, fun t ↦ ?_⟩
  have hslice : IsOpen (fiberSlice U t) := isOpen_fiberSlice_of_isOpen hU t
  rw [isJHolomorphicOn_iff_at_of_isOpen hslice]
  have hf_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hf.2 t)
  have hg_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hg.2 t)
  intro x hx
  exact isJHolomorphicAt_comp_differentiableAt_complex
    (g := fun q : F × F ↦ q.1 + q.2)
    (differentiable_fst.add differentiable_snd).differentiableAt
    (isJHolomorphicAt_prodMk_space (hf_t x hx) (hg_t x hx))

/-- Scalar multiplication of an `F`-valued `𝒥`-holomorphic map on an open set `U ⊆ T × X` by a
continuous base function `χ : T → ℂ` (constant along each fiber `{t} × X`). -/
theorem IsFamilyJHolomorphicOn.smul_base {J : T → AlmostComplexField I X} {f : T × X → F}
    {U : Set (T × X)} (hU : IsOpen U) {χ : T → ℂ} (hχ : Continuous χ)
    (hf : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) f U) :
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F)
      (fun p ↦ χ p.1 • f p) U := by
  refine ⟨(hχ.comp continuous_fst).continuousOn.smul hf.1, fun t ↦ ?_⟩
  have hslice : IsOpen (fiberSlice U t) := isOpen_fiberSlice_of_isOpen hU t
  rw [isJHolomorphicOn_iff_at_of_isOpen hslice]
  have hf_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hf.2 t)
  intro x hx
  exact isJHolomorphicAt_comp_differentiableAt_complex
    (g := fun w : F ↦ χ t • w)
    (differentiableAt_id.const_smul (χ t))
    (hf_t x hx)

/-- Finite sum of `F`-valued `𝒥`-holomorphic maps on an open set `U ⊆ T × X`. -/
theorem isFamilyJHolomorphicOn_finset_sum {α : Type*}
    {J : T → AlmostComplexField I X} {U : Set (T × X)} (hU : IsOpen U) (A : Finset α)
    {f : α → T × X → F}
    (hf : ∀ a ∈ A, IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) (f a) U) :
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F)
      (fun p ↦ ∑ a ∈ A, f a p) U := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa using isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold F F) 0 U
  | @insert a₀ B ha₀ ih =>
    have hsum : (fun p ↦ ∑ a ∈ insert a₀ B, f a p) =
        fun p ↦ f a₀ p + ∑ a ∈ B, f a p := by
      ext p
      exact Finset.sum_insert ha₀
    rw [hsum]
    exact (hf a₀ (Finset.mem_insert_self a₀ B)).add hU
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Pointwise product of two `ℂ`-valued `𝒥`-holomorphic functions on an open set `U ⊆ T × X`. -/
theorem IsFamilyJHolomorphicOn.mul_complex {J : T → AlmostComplexField I X} {f g : T × X → ℂ}
    {U : Set (T × X)} (hU : IsOpen U)
    (hf : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) f U)
    (hg : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) g U) :
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ)
      (fun p ↦ f p * g p) U := by
  refine ⟨hf.1.mul hg.1, fun t ↦ ?_⟩
  have hslice : IsOpen (fiberSlice U t) := isOpen_fiberSlice_of_isOpen hU t
  rw [isJHolomorphicOn_iff_at_of_isOpen hslice]
  have hf_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hf.2 t)
  have hg_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hg.2 t)
  intro x hx
  exact isJHolomorphicAt_comp_differentiableAt_complex
    (g := fun q : ℂ × ℂ ↦ q.1 * q.2)
    (differentiable_fst.mul differentiable_snd).differentiableAt
    (isJHolomorphicAt_prodMk_space (hf_t x hx) (hg_t x hx))

/-- Pointwise reciprocal `(f p)⁻¹` of a nowhere-vanishing `ℂ`-valued `𝒥`-holomorphic function on an
open set `U ⊆ T × X`. -/
theorem IsFamilyJHolomorphicOn.inv_complex {J : T → AlmostComplexField I X} {f : T × X → ℂ}
    {U : Set (T × X)} (hU : IsOpen U)
    (hf : IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) f U)
    (hne : ∀ p ∈ U, f p ≠ 0) :
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ)
      (fun p ↦ (f p)⁻¹) U := by
  refine ⟨hf.1.inv₀ hne, fun t ↦ ?_⟩
  have hslice : IsOpen (fiberSlice U t) := isOpen_fiberSlice_of_isOpen hU t
  rw [isJHolomorphicOn_iff_at_of_isOpen hslice]
  have hf_t := (isJHolomorphicOn_iff_at_of_isOpen hslice).mp (hf.2 t)
  intro x hx
  exact isJHolomorphicAt_comp_differentiableAt_complex
    (g := Inv.inv) (differentiableAt_inv (hne (t, x) hx)) (hf_t x hx)

end NormedTargetOperations

section VectorBundles

variable {T E H X : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- A *fiberwise (`𝒥$-)holomorphic vector bundle* over `T × X` with complex normed fiber `F` and
open trivialization index type `ι`, extending `VectorBundleCore ℂ (T × X) F ι` with the requirement
that every transition map `coordChange i j` into `F →L[ℂ] F` is `𝒥`-holomorphic on `baseSet i ∩
baseSet j`. For finite rank `r`, take `F := Fin r → ℂ`. -/
structure FiberwiseHolomorphicBundle (J : T → AlmostComplexField I X) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ι : Type*) extends
    VectorBundleCore ℂ (T × X) F ι where
  /-- Fiberwise `(J t)`-holomorphicity of all cocycle transition maps on overlaps. -/
  holomorphic_coordChange :
    ∀ i j : ι,
      IsFamilyJHolomorphicOn J
        (AlmostComplexField.ofComplexManifold (F →L[ℂ] F) (F →L[ℂ] F))
        (toVectorBundleCore.coordChange i j)
        (toVectorBundleCore.baseSet i ∩ toVectorBundleCore.baseSet j)

/-- Trivial `𝒥`-holomorphic vector bundle `(T × X) × F` over `T × X`. -/
noncomputable def trivialFiberwiseBundle (J : T → AlmostComplexField I X) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ι : Type*) [Inhabited ι] :
    FiberwiseHolomorphicBundle J F ι where
  toVectorBundleCore := trivialVectorBundleCore ℂ (T × X) F ι
  holomorphic_coordChange _ _ :=
    isFamilyJHolomorphicOn_const J
      (AlmostComplexField.ofComplexManifold (F →L[ℂ] F) (F →L[ℂ] F))
      (ContinuousLinearMap.id ℂ F) _

/-- A cocycle-compatible continuous section of a `VectorBundleCore ℂ (T × X) F ι` over an open set
`U ⊆ T × X`, given by local fiber representatives `loc i : T × X → F` satisfying
`loc j z = coordChange i j z (loc i z)` on `U ∩ baseSet i ∩ baseSet j`. -/
structure LocalCocycleSection {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : VectorBundleCore ℂ (T × X) F ι) (U : Set (T × X)) where
  /-- Local trivialization representatives of the section. -/
  loc : ι → T × X → F
  /-- Continuity of each local representative on `U ∩ B.baseSet i`. -/
  continuousOn_loc : ∀ i : ι, ContinuousOn (loc i) (U ∩ B.baseSet i)
  /-- Cocycle transition law on overlaps. -/
  compat :
    ∀ (i j : ι), ∀ z ∈ U ∩ B.baseSet i ∩ B.baseSet j,
      loc j z = B.coordChange i j z (loc i z)

/-- Predicate stating that a `LocalCocycleSection` of a `FiberwiseHolomorphicBundle` over an open
set `U ⊆ T × X` is `𝒥`-holomorphic on every chart overlap `U ∩ baseSet i`. -/
def IsHolomorphicSectionOn {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {J : T → AlmostComplexField I X} (B : FiberwiseHolomorphicBundle J F ι)
    {U : Set (T × X)} (s : LocalCocycleSection B.toVectorBundleCore U) : Prop :=
  ∀ i : ι,
    IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) (s.loc i)
      (U ∩ B.baseSet i)

/-- Definitional unfolding of `IsHolomorphicSectionOn`. -/
theorem isHolomorphicSectionOn_def {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {J : T → AlmostComplexField I X} (B : FiberwiseHolomorphicBundle J F ι)
    {U : Set (T × X)} (s : LocalCocycleSection B.toVectorBundleCore U) :
    IsHolomorphicSectionOn B s ↔
      ∀ i : ι,
        IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold F F) (s.loc i)
          (U ∩ B.baseSet i) :=
  Iff.rfl

/-- Zero section of a `VectorBundleCore` over `U ⊆ T × X`. -/
def zeroCocycleSection {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : VectorBundleCore ℂ (T × X) F ι) (U : Set (T × X)) :
    LocalCocycleSection B U where
  loc _ _ := 0
  continuousOn_loc _ := continuousOn_const
  compat _ _ _ _ := by simp

/-- The zero section of any `FiberwiseHolomorphicBundle` over an open set `U` is
`𝒥`-holomorphic. -/
theorem isHolomorphicSectionOn_zero {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {J : T → AlmostComplexField I X} (B : FiberwiseHolomorphicBundle J F ι)
    {U : Set (T × X)} (_hU : IsOpen U) :
    IsHolomorphicSectionOn B (zeroCocycleSection B.toVectorBundleCore U) :=
  fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold F F) 0
    (U ∩ B.baseSet i)

/-- Finite `T`-partition-of-unity linear combination `∑ a ∈ A, (χ a t : ℂ) • s_a` of sections over a
common open subset `U ⊆ T × X`. -/
noncomputable def partitionLinearCombSection {α F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (B : VectorBundleCore ℂ (T × X) F ι) {U : Set (T × X)}
    (A : Finset α) (χ : α → T → ℝ) (hχ : ∀ a ∈ A, Continuous (χ a))
    (s : α → LocalCocycleSection B U) :
    LocalCocycleSection B U where
  loc i p := ∑ a ∈ A, ((χ a p.1 : ℂ) • (s a).loc i p)
  continuousOn_loc i :=
    continuousOn_finsetSum A fun a ha ↦
      ((Complex.continuous_ofReal.comp ((hχ a ha).comp continuous_fst)).continuousOn).smul
        ((s a).continuousOn_loc i)
  compat i j z hz := by
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg ((χ a z.1 : ℂ) • ·) ((s a).compat i j z hz)

/-- **Partition-of-unity linear gluing of `𝒥`-holomorphic sections**: a finite combination
`∑ a ∈ A, χ_a(t) s_a(t, x)` with continuous parameter weights `χ_a : T → ℝ` and `𝒥`-holomorphic
sections `s_a` over an open set `U ⊆ T × X` is again a `𝒥`-holomorphic section over `U`. -/
theorem isHolomorphicSectionOn_partitionLinearComb {α F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : T → AlmostComplexField I X}
    (B : FiberwiseHolomorphicBundle J F ι) {U : Set (T × X)} (hU : IsOpen U)
    (A : Finset α) (χ : α → T → ℝ) (hχ : ∀ a ∈ A, Continuous (χ a))
    (s : α → LocalCocycleSection B.toVectorBundleCore U)
    (hs : ∀ a ∈ A, IsHolomorphicSectionOn B (s a)) :
    IsHolomorphicSectionOn B (partitionLinearCombSection B.toVectorBundleCore A χ hχ s) := by
  intro i
  have hopen : IsOpen (U ∩ B.baseSet i) := hU.inter (B.isOpen_baseSet i)
  exact isFamilyJHolomorphicOn_finset_sum hopen A fun a ha ↦
    (hs a ha i).smul_base hopen (Complex.continuous_ofReal.comp (hχ a ha))

omit [TopologicalSpace T] [TopologicalSpace X] in
/-- **Fine approximation under `T`-partition-of-unity gluing**: if nonnegative weights `χ_a : T → ℝ`
(`a ∈ A`) sum to `1` at every `t : T`, and each `g a` approximates `f` within `ε t` on `fiberSlice K
t` whenever `χ a t ≠ 0`, then `∑ a ∈ A, (χ a t : ℂ) • g a (t, x)` approximates `f` within `ε t` on
every fiber of `K`. -/
theorem approximatesOnFibers_partitionLinearComb {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (K : Set (T × X)) (A : Finset α) (χ : α → T → ℝ)
    (hχ_nonneg : ∀ a ∈ A, ∀ t : T, 0 ≤ χ a t)
    (hχ_sum : ∀ t : T, ∑ a ∈ A, χ a t = 1)
    (f : T × X → F) (g : α → T × X → F) {ε : T → ℝ}
    (happrox : ∀ a ∈ A, ∀ t : T, χ a t ≠ 0 →
      ∀ x ∈ fiberSlice K t, dist (g a (t, x)) (f (t, x)) < ε t) :
    ApproximatesOnFibers K f (fun p ↦ ∑ a ∈ A, (χ a p.1 : ℂ) • g a p) ε := by
  intro t x hx
  have hf_sum : ∑ a ∈ A, (χ a t : ℂ) • f (t, x) = f (t, x) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hχ_sum t, Complex.ofReal_one, one_smul]
  have hdiff : (∑ a ∈ A, (χ a t : ℂ) • g a (t, x)) - f (t, x) =
      ∑ a ∈ A, (χ a t : ℂ) • (g a (t, x) - f (t, x)) := by
    conv_lhs => rw [← hf_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (smul_sub (χ a t : ℂ) (g a (t, x)) (f (t, x))).symm
  rw [dist_eq_norm, hdiff]
  have hex_pos : ∃ a₀ ∈ A, 0 < χ a₀ t := by
    by_contra hnone
    simp only [not_exists, not_and, not_lt] at hnone
    have hzero : ∑ a ∈ A, χ a t = 0 :=
      Finset.sum_eq_zero fun a ha ↦ le_antisymm (hnone a ha) (hχ_nonneg a ha t)
    linarith [hχ_sum t]
  calc
    ‖∑ a ∈ A, (χ a t : ℂ) • (g a (t, x) - f (t, x))‖
        ≤ ∑ a ∈ A, ‖(χ a t : ℂ) • (g a (t, x) - f (t, x))‖ := norm_sum_le _ _
    _ = ∑ a ∈ A, χ a t * dist (g a (t, x)) (f (t, x)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ_nonneg a ha t), dist_eq_norm]
    _ < ∑ a ∈ A, χ a t * ε t := by
      refine Finset.sum_lt_sum (fun a ha ↦ ?_) ?_
      · by_cases h0 : χ a t = 0
        · simp [h0]
        · have hpos : 0 < χ a t := lt_of_le_of_ne (hχ_nonneg a ha t) (Ne.symm h0)
          exact mul_le_mul_of_nonneg_left (happrox a ha t h0 x hx).le hpos.le
      · rcases hex_pos with ⟨a₀, ha₀A, ha₀_pos⟩
        exact ⟨a₀, ha₀A, mul_lt_mul_of_pos_left (happrox a₀ ha₀A t ha₀_pos.ne' x hx) ha₀_pos⟩
    _ = ε t := by
      rw [← Finset.sum_mul, hχ_sum t, one_mul]

end VectorBundles

section BundleIsomorphismsAndLineBundles

variable {T E H X : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- Topological isomorphism between two `VectorBundleCore`s over `T × X`, witnessed by mutually
inverse continuous linear trivialization intertwiners on all chart overlaps `baseSet i₁ ∩
baseSet i₂` commuting with the cocycles. -/
def IsTopologicallyBundleIsomorphic {F₁ F₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (B₁ : VectorBundleCore ℂ (T × X) F₁ ι₁) (B₂ : VectorBundleCore ℂ (T × X) F₂ ι₂) : Prop :=
  ∃ (Φ : ι₁ → ι₂ → T × X → (F₁ →L[ℂ] F₂)) (Ψ : ι₁ → ι₂ → T × X → (F₂ →L[ℂ] F₁)),
    (∀ i₁ i₂, ContinuousOn (Φ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
    (∀ i₁ i₂, ContinuousOn (Ψ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
    (∀ i₁ i₂, ∀ z ∈ B₁.baseSet i₁ ∩ B₂.baseSet i₂,
      (Ψ i₁ i₂ z).comp (Φ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₁ ∧
        (Φ i₁ i₂ z).comp (Ψ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₂) ∧
    (∀ i₁ j₁ i₂ j₂, ∀ z ∈ (B₁.baseSet i₁ ∩ B₁.baseSet j₁) ∩ (B₂.baseSet i₂ ∩ B₂.baseSet j₂),
      (Φ j₁ j₂ z).comp (B₁.coordChange i₁ j₁ z) =
        (B₂.coordChange i₂ j₂ z).comp (Φ i₁ i₂ z))

/-- Definitional unfolding of `IsTopologicallyBundleIsomorphic`. -/
theorem isTopologicallyBundleIsomorphic_def {F₁ F₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (B₁ : VectorBundleCore ℂ (T × X) F₁ ι₁) (B₂ : VectorBundleCore ℂ (T × X) F₂ ι₂) :
    IsTopologicallyBundleIsomorphic B₁ B₂ ↔
      ∃ (Φ : ι₁ → ι₂ → T × X → (F₁ →L[ℂ] F₂)) (Ψ : ι₁ → ι₂ → T × X → (F₂ →L[ℂ] F₁)),
        (∀ i₁ i₂, ContinuousOn (Φ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
        (∀ i₁ i₂, ContinuousOn (Ψ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
        (∀ i₁ i₂, ∀ z ∈ B₁.baseSet i₁ ∩ B₂.baseSet i₂,
          (Ψ i₁ i₂ z).comp (Φ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₁ ∧
            (Φ i₁ i₂ z).comp (Ψ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₂) ∧
        (∀ i₁ j₁ i₂ j₂, ∀ z ∈ (B₁.baseSet i₁ ∩ B₁.baseSet j₁) ∩ (B₂.baseSet i₂ ∩ B₂.baseSet j₂),
          (Φ j₁ j₂ z).comp (B₁.coordChange i₁ j₁ z) =
            (B₂.coordChange i₂ j₂ z).comp (Φ i₁ i₂ z)) :=
  Iff.rfl

/-- `𝒥`-holomorphic vector bundle isomorphism between two `FiberwiseHolomorphicBundle`s over
`T × X`. -/
def IsHolomorphicallyBundleIsomorphic {F₁ F₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {J : T → AlmostComplexField I X}
    (B₁ : FiberwiseHolomorphicBundle J F₁ ι₁) (B₂ : FiberwiseHolomorphicBundle J F₂ ι₂) : Prop :=
  ∃ (Φ : ι₁ → ι₂ → T × X → (F₁ →L[ℂ] F₂)) (Ψ : ι₁ → ι₂ → T × X → (F₂ →L[ℂ] F₁)),
    (∀ i₁ i₂, IsFamilyJHolomorphicOn J
      (AlmostComplexField.ofComplexManifold (F₁ →L[ℂ] F₂) (F₁ →L[ℂ] F₂))
      (Φ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
    (∀ i₁ i₂, IsFamilyJHolomorphicOn J
      (AlmostComplexField.ofComplexManifold (F₂ →L[ℂ] F₁) (F₂ →L[ℂ] F₁))
      (Ψ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
    (∀ i₁ i₂, ∀ z ∈ B₁.baseSet i₁ ∩ B₂.baseSet i₂,
      (Ψ i₁ i₂ z).comp (Φ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₁ ∧
        (Φ i₁ i₂ z).comp (Ψ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₂) ∧
    (∀ i₁ j₁ i₂ j₂, ∀ z ∈ (B₁.baseSet i₁ ∩ B₁.baseSet j₁) ∩ (B₂.baseSet i₂ ∩ B₂.baseSet j₂),
      (Φ j₁ j₂ z).comp (B₁.coordChange i₁ j₁ z) =
        (B₂.coordChange i₂ j₂ z).comp (Φ i₁ i₂ z))

/-- Definitional unfolding of `IsHolomorphicallyBundleIsomorphic`. -/
theorem isHolomorphicallyBundleIsomorphic_def {F₁ F₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {J : T → AlmostComplexField I X}
    (B₁ : FiberwiseHolomorphicBundle J F₁ ι₁) (B₂ : FiberwiseHolomorphicBundle J F₂ ι₂) :
    IsHolomorphicallyBundleIsomorphic B₁ B₂ ↔
      ∃ (Φ : ι₁ → ι₂ → T × X → (F₁ →L[ℂ] F₂)) (Ψ : ι₁ → ι₂ → T × X → (F₂ →L[ℂ] F₁)),
        (∀ i₁ i₂, IsFamilyJHolomorphicOn J
          (AlmostComplexField.ofComplexManifold (F₁ →L[ℂ] F₂) (F₁ →L[ℂ] F₂))
          (Φ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
        (∀ i₁ i₂, IsFamilyJHolomorphicOn J
          (AlmostComplexField.ofComplexManifold (F₂ →L[ℂ] F₁) (F₂ →L[ℂ] F₁))
          (Ψ i₁ i₂) (B₁.baseSet i₁ ∩ B₂.baseSet i₂)) ∧
        (∀ i₁ i₂, ∀ z ∈ B₁.baseSet i₁ ∩ B₂.baseSet i₂,
          (Ψ i₁ i₂ z).comp (Φ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₁ ∧
            (Φ i₁ i₂ z).comp (Ψ i₁ i₂ z) = ContinuousLinearMap.id ℂ F₂) ∧
        (∀ i₁ j₁ i₂ j₂, ∀ z ∈ (B₁.baseSet i₁ ∩ B₁.baseSet j₁) ∩ (B₂.baseSet i₂ ∩ B₂.baseSet j₂),
          (Φ j₁ j₂ z).comp (B₁.coordChange i₁ j₁ z) =
            (B₂.coordChange i₂ j₂ z).comp (Φ i₁ i₂ z)) :=
  Iff.rfl

/-- Every `𝒥`-holomorphic vector bundle isomorphism induces a topological vector bundle
isomorphism. -/
theorem IsHolomorphicallyBundleIsomorphic.isTopologicallyBundleIsomorphic
    {F₁ F₂ ι₁ ι₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {J : T → AlmostComplexField I X}
    {B₁ : FiberwiseHolomorphicBundle J F₁ ι₁} {B₂ : FiberwiseHolomorphicBundle J F₂ ι₂}
    (h : IsHolomorphicallyBundleIsomorphic B₁ B₂) :
    IsTopologicallyBundleIsomorphic B₁.toVectorBundleCore B₂.toVectorBundleCore := by
  rcases h with ⟨Φ, Ψ, hΦ, hΨ, hinv, hcoc⟩
  exact ⟨Φ, Ψ, fun i₁ i₂ ↦ (hΦ i₁ i₂).1, fun i₁ i₂ ↦ (hΨ i₁ i₂).1, hinv, hcoc⟩

/-- Reflexivity of `IsHolomorphicallyBundleIsomorphic`. -/
theorem isHolomorphicallyBundleIsomorphic_refl {F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {J : T → AlmostComplexField I X} (B : FiberwiseHolomorphicBundle J F ι) :
    IsHolomorphicallyBundleIsomorphic B B := by
  refine ⟨B.coordChange, fun i₁ i₂ ↦ B.coordChange i₂ i₁, B.holomorphic_coordChange,
    fun i₁ i₂ ↦ ?_, fun i₁ i₂ z hz ↦ ⟨?_, ?_⟩, fun i₁ j₁ i₂ j₂ z hz ↦ ?_⟩
  · have h := B.holomorphic_coordChange i₂ i₁
    simpa [Set.inter_comm] using h
  · ext v
    rw [ContinuousLinearMap.comp_apply,
      B.coordChange_comp i₁ i₂ i₁ z ⟨⟨hz.1, hz.2⟩, hz.1⟩ v, B.coordChange_self i₁ z hz.1 v]
    rfl
  · ext v
    rw [ContinuousLinearMap.comp_apply,
      B.coordChange_comp i₂ i₁ i₂ z ⟨⟨hz.2, hz.1⟩, hz.2⟩ v, B.coordChange_self i₂ z hz.2 v]
    rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [B.coordChange_comp i₁ j₁ j₂ z ⟨⟨hz.1.1, hz.1.2⟩, hz.2.2⟩ v,
      B.coordChange_comp i₁ i₂ j₂ z ⟨⟨hz.1.1, hz.2.1⟩, hz.2.2⟩ v]

/-- Symmetry of `IsHolomorphicallyBundleIsomorphic`. -/
theorem IsHolomorphicallyBundleIsomorphic.symm {F₁ F₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {J : T → AlmostComplexField I X}
    {B₁ : FiberwiseHolomorphicBundle J F₁ ι₁} {B₂ : FiberwiseHolomorphicBundle J F₂ ι₂}
    (h : IsHolomorphicallyBundleIsomorphic B₁ B₂) :
    IsHolomorphicallyBundleIsomorphic B₂ B₁ := by
  rcases h with ⟨Φ, Ψ, hΦ, hΨ, hinv, hcoc⟩
  refine ⟨fun i₂ i₁ ↦ Ψ i₁ i₂, fun i₂ i₁ ↦ Φ i₁ i₂,
    fun i₂ i₁ ↦ by simpa [Set.inter_comm] using hΨ i₁ i₂,
    fun i₂ i₁ ↦ by simpa [Set.inter_comm] using hΦ i₁ i₂,
    fun i₂ i₁ z hz ↦ ⟨(hinv i₁ i₂ z hz.symm).2, (hinv i₁ i₂ z hz.symm).1⟩,
    fun i₂ j₂ i₁ j₁ z hz ↦ ?_⟩
  have hz' : z ∈ (B₁.baseSet i₁ ∩ B₁.baseSet j₁) ∩ (B₂.baseSet i₂ ∩ B₂.baseSet j₂) :=
    ⟨hz.2, hz.1⟩
  have hrel := hcoc i₁ j₁ i₂ j₂ z hz'
  have hinv_j := (hinv j₁ j₂ z ⟨hz.2.2, hz.1.2⟩).1
  have hinv_i2 := (hinv i₁ i₂ z ⟨hz.2.1, hz.1.1⟩).2
  ext w
  have step1 := DFunLike.congr_fun hrel (Ψ i₁ i₂ z w)
  simp only [ContinuousLinearMap.comp_apply] at step1 ⊢
  have hw : Φ i₁ i₂ z (Ψ i₁ i₂ z w) = w := DFunLike.congr_fun hinv_i2 w
  rw [hw] at step1
  have step2 := congrArg (Ψ j₁ j₂ z) step1
  have hleft : Ψ j₁ j₂ z (Φ j₁ j₂ z (B₁.coordChange i₁ j₁ z (Ψ i₁ i₂ z w))) =
      B₁.coordChange i₁ j₁ z (Ψ i₁ i₂ z w) :=
    DFunLike.congr_fun hinv_j _
  rw [hleft] at step2
  exact step2.symm

/-- A multiplicative `𝒥`-holomorphic 1-cocycle on an open cover `U : ι → Set (T × X)` of `T × X`,
representing a `𝒥`-holomorphic line bundle. -/
structure FiberwiseLineCocycle (J : T → AlmostComplexField I X) {ι : Type*}
    (U : ι → Set (T × X)) where
  /-- Transition function `g_{i,j} : T × X → ℂ`. -/
  val : ι → ι → T × X → ℂ
  /-- Fiberwise `𝒥`-holomorphicity on `U i ∩ U j`. -/
  holomorphic_val :
    ∀ i j : ι,
      IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) (val i j) (U i ∩ U j)
  /-- Nonvanishing of `val i j` on `U i ∩ U j`. -/
  ne_zero : ∀ (i j : ι), ∀ z ∈ U i ∩ U j, val i j z ≠ 0
  /-- Identity on self-overlaps `g_{i,i} = 1`. -/
  cocycle_self : ∀ (i : ι), ∀ z ∈ U i, val i i z = 1
  /-- Multiplicative 1-cocycle law `g_{j,k} * g_{i,j} = g_{i,k}` on triple overlaps. -/
  cocycle_comp :
    ∀ (i j k : ι), ∀ z ∈ U i ∩ U j ∩ U k, val j k z * val i j z = val i k z

/-- Canonical rank-1 `FiberwiseHolomorphicBundle` over `T × X` with fiber `ℂ` associated to a
`FiberwiseLineCocycle`. -/
noncomputable def FiberwiseLineCocycle.toBundle {J : T → AlmostComplexField I X} {ι : Type*}
    {U : ι → Set (T × X)} (hU_open : ∀ i, IsOpen (U i)) (indexAt : T × X → ι)
    (hmem : ∀ z, z ∈ U (indexAt z)) (g : FiberwiseLineCocycle J U) :
    FiberwiseHolomorphicBundle J ℂ ι where
  baseSet := U
  isOpen_baseSet := hU_open
  indexAt := indexAt
  mem_baseSet_at := hmem
  coordChange i j z := ContinuousLinearMap.lsmul ℂ ℂ (g.val i j z)
  coordChange_self i z hz v := by
    simp [g.cocycle_self i z hz]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn
      (g.holomorphic_val i j).1
  coordChange_comp i j k z hz v := by
    change g.val j k z * (g.val i j z * v) = g.val i k z * v
    rw [← mul_assoc, g.cocycle_comp i j k z hz]
  holomorphic_coordChange i j := by
    let L : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) := ContinuousLinearMap.lsmul ℂ ℂ
    refine ⟨L.continuous.comp_continuousOn (g.holomorphic_val i j).1, fun t ↦ ?_⟩
    have hopen : IsOpen (fiberSlice (U i ∩ U j) t) := by
      rw [fiberSlice_def]
      exact ((hU_open i).inter (hU_open j)).preimage (Continuous.prodMk_right t)
    rw [isJHolomorphicOn_iff_at_of_isOpen hopen]
    have hg_t := (isJHolomorphicOn_iff_at_of_isOpen hopen).mp ((g.holomorphic_val i j).2 t)
    exact fun x hx ↦ isJHolomorphicAt_comp_differentiableAt_complex
      (g := L) L.differentiableAt (hg_t x hx)

/-- Trivial line cocycle `g_{i,j} = 1`. -/
def trivialLineCocycle (J : T → AlmostComplexField I X) {ι : Type*} (U : ι → Set (T × X))
    (_hU_open : ∀ i, IsOpen (U i)) :
    FiberwiseLineCocycle J U where
  val _ _ _ := 1
  holomorphic_val i j :=
    isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i ∩ U j)
  ne_zero _ _ _ _ := one_ne_zero
  cocycle_self _ _ _ := rfl
  cocycle_comp _ _ _ _ _ := mul_one 1

/-- Pointwise tensor product of two `FiberwiseLineCocycle`s on an open cover `U`. -/
def mulLineCocycle {J : T → AlmostComplexField I X} {ι : Type*} {U : ι → Set (T × X)}
    (hU_open : ∀ i, IsOpen (U i))
    (g₁ g₂ : FiberwiseLineCocycle J U) :
    FiberwiseLineCocycle J U where
  val i j z := g₁.val i j z * g₂.val i j z
  holomorphic_val i j :=
    (g₁.holomorphic_val i j).mul_complex ((hU_open i).inter (hU_open j)) (g₂.holomorphic_val i j)
  ne_zero i j z hz := mul_ne_zero (g₁.ne_zero i j z hz) (g₂.ne_zero i j z hz)
  cocycle_self i z hz := by simp [g₁.cocycle_self i z hz, g₂.cocycle_self i z hz]
  cocycle_comp i j k z hz := by
    calc
      (g₁.val j k z * g₂.val j k z) * (g₁.val i j z * g₂.val i j z)
          = (g₁.val j k z * g₁.val i j z) * (g₂.val j k z * g₂.val i j z) := by ring
      _ = g₁.val i k z * g₂.val i k z := by
        rw [g₁.cocycle_comp i j k z hz, g₂.cocycle_comp i j k z hz]

/-- Dual / inverse `FiberwiseLineCocycle` given on overlaps by the transposed cocycle
`(g⁻¹)_{i,j} = g_{j,i}` (since `g_{j,i} * g_{i,j} = g_{i,i} = 1`). -/
def invLineCocycle {J : T → AlmostComplexField I X} {ι : Type*} {U : ι → Set (T × X)}
    (g : FiberwiseLineCocycle J U) :
    FiberwiseLineCocycle J U where
  val i j z := g.val j i z
  holomorphic_val i j := by simpa [Set.inter_comm] using g.holomorphic_val j i
  ne_zero i j z hz := g.ne_zero j i z hz.symm
  cocycle_self i z hz := g.cocycle_self i z hz
  cocycle_comp i j k z hz := by
    rw [mul_comm]
    exact g.cocycle_comp k j i z ⟨⟨hz.2, hz.1.2⟩, hz.1.1⟩

/-- Multiplicative `𝒥`-holomorphic coboundary equivalence on `FiberwiseLineCocycle J U`. -/
def LineCocycleEquiv {J : T → AlmostComplexField I X} {ι : Type*} {U : ι → Set (T × X)}
    (g₁ g₂ : FiberwiseLineCocycle J U) : Prop :=
  ∃ h : ι → T × X → ℂ,
    (∀ i, IsFamilyJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) (h i) (U i)) ∧
    (∀ i, ∀ z ∈ U i, h i z ≠ 0) ∧
    (∀ i j, ∀ z ∈ U i ∩ U j, g₂.val i j z * h i z = g₁.val i j z * h j z)

/-- Setoid of `FiberwiseLineCocycle`s modulo `𝒥`-holomorphic coboundaries on an open cover `U`. -/
def lineCocycleSetoid (J : T → AlmostComplexField I X) {ι : Type*} {U : ι → Set (T × X)}
    (hU_open : ∀ i, IsOpen (U i)) :
    Setoid (FiberwiseLineCocycle J U) where
  r := LineCocycleEquiv
  iseqv :=
    { refl := fun _ ↦
        ⟨fun _ _ ↦ 1,
          fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
          fun _ _ _ ↦ one_ne_zero, fun _ _ _ _ ↦ rfl⟩
      symm := by
        rintro g₁ g₂ ⟨h, hh_hol, hh_ne, hrel⟩
        refine ⟨fun i z ↦ (h i z)⁻¹,
          fun i ↦ (hh_hol i).inv_complex (hU_open i) (hh_ne i),
          fun i z hz ↦ inv_ne_zero (hh_ne i z hz),
          fun i j z hz ↦ ?_⟩
        have hi := hh_ne i z hz.1
        have hj := hh_ne j z hz.2
        have hmul := congrArg (fun w : ℂ ↦ w * (h i z)⁻¹ * (h j z)⁻¹) (hrel i j z hz)
        have hleft : (g₂.val i j z * h i z) * (h i z)⁻¹ * (h j z)⁻¹ =
            g₂.val i j z * (h j z)⁻¹ := by
          rw [mul_assoc (g₂.val i j z) (h i z) (h i z)⁻¹, mul_inv_cancel₀ hi, mul_one]
        have hright : (g₁.val i j z * h j z) * (h i z)⁻¹ * (h j z)⁻¹ =
            g₁.val i j z * (h i z)⁻¹ := by
          calc
            (g₁.val i j z * h j z) * (h i z)⁻¹ * (h j z)⁻¹
                = g₁.val i j z * (h i z)⁻¹ * (h j z * (h j z)⁻¹) := by ring
            _ = g₁.val i j z * (h i z)⁻¹ := by rw [mul_inv_cancel₀ hj, mul_one]
        change (g₂.val i j z * h i z) * (h i z)⁻¹ * (h j z)⁻¹ =
          (g₁.val i j z * h j z) * (h i z)⁻¹ * (h j z)⁻¹ at hmul
        rw [hleft, hright] at hmul
        exact hmul.symm
      trans := by
        rintro g₁ g₂ g₃ ⟨h₁, hh₁_hol, hh₁_ne, hrel₁⟩ ⟨h₂, hh₂_hol, hh₂_ne, hrel₂⟩
        refine ⟨fun i z ↦ h₁ i z * h₂ i z,
          fun i ↦ (hh₁_hol i).mul_complex (hU_open i) (hh₂_hol i),
          fun i z hz ↦ mul_ne_zero (hh₁_ne i z hz) (hh₂_ne i z hz),
          fun i j z hz ↦ ?_⟩
        calc
          g₃.val i j z * (h₁ i z * h₂ i z)
              = (g₃.val i j z * h₂ i z) * h₁ i z := by ring
          _ = (g₂.val i j z * h₂ j z) * h₁ i z := by rw [hrel₂ i j z hz]
          _ = (g₂.val i j z * h₁ i z) * h₂ j z := by ring
          _ = (g₁.val i j z * h₁ j z) * h₂ j z := by rw [hrel₁ i j z hz]
          _ = g₁.val i j z * (h₁ j z * h₂ j z) := by ring }

/-- Čech-cocycle Picard group `Pic_U(T × X, 𝒥)` of `𝒥`-holomorphic line-bundle cocycles on an open
cover `U` modulo `𝒥`-holomorphic coboundaries. -/
def FiberwisePicard (J : T → AlmostComplexField I X) {ι : Type*} {U : ι → Set (T × X)}
    (hU_open : ∀ i, IsOpen (U i)) : Type _ :=
  Quotient (lineCocycleSetoid J hU_open)

/-- Abelian group (`CommGroup`) structure on `FiberwisePicard J hU_open`. -/
noncomputable instance instCommGroupFiberwisePicard (J : T → AlmostComplexField I X) {ι : Type*}
    {U : ι → Set (T × X)} (hU_open : ∀ i, IsOpen (U i)) :
    CommGroup (FiberwisePicard J hU_open) where
  one := Quotient.mk (lineCocycleSetoid J hU_open) (trivialLineCocycle J U hU_open)
  mul := Quotient.lift₂
    (fun g₁ g₂ ↦ Quotient.mk (lineCocycleSetoid J hU_open) (mulLineCocycle hU_open g₁ g₂))
    (by
      rintro a₁ a₂ b₁ b₂ ⟨h₁, hh₁_hol, hh₁_ne, hrel₁⟩ ⟨h₂, hh₂_hol, hh₂_ne, hrel₂⟩
      apply Quotient.sound
      change LineCocycleEquiv _ _
      refine ⟨fun i z ↦ h₁ i z * h₂ i z,
        fun i ↦ (hh₁_hol i).mul_complex (hU_open i) (hh₂_hol i),
        fun i z hz ↦ mul_ne_zero (hh₁_ne i z hz) (hh₂_ne i z hz),
        fun i j z hz ↦ ?_⟩
      change (b₁.val i j z * b₂.val i j z) * (h₁ i z * h₂ i z) =
        (a₁.val i j z * a₂.val i j z) * (h₁ j z * h₂ j z)
      calc
        (b₁.val i j z * b₂.val i j z) * (h₁ i z * h₂ i z)
            = (b₁.val i j z * h₁ i z) * (b₂.val i j z * h₂ i z) := by ring
        _ = (a₁.val i j z * h₁ j z) * (a₂.val i j z * h₂ j z) := by
          rw [hrel₁ i j z hz, hrel₂ i j z hz]
        _ = (a₁.val i j z * a₂.val i j z) * (h₁ j z * h₂ j z) := by ring)
  inv := Quotient.lift
    (fun g ↦ Quotient.mk (lineCocycleSetoid J hU_open) (invLineCocycle g))
    (by
      rintro g₁ g₂ ⟨h, hh_hol, hh_ne, hrel⟩
      apply Quotient.sound
      change LineCocycleEquiv _ _
      refine ⟨fun i z ↦ (h i z)⁻¹,
        fun i ↦ (hh_hol i).inv_complex (hU_open i) (hh_ne i),
        fun i z hz ↦ inv_ne_zero (hh_ne i z hz),
        fun i j z hz ↦ ?_⟩
      change g₂.val j i z * (h i z)⁻¹ = g₁.val j i z * (h j z)⁻¹
      have hi := hh_ne i z hz.1
      have hj := hh_ne j z hz.2
      have hji := hrel j i z hz.symm
      have hmul := congrArg (fun w : ℂ ↦ w * (h j z)⁻¹ * (h i z)⁻¹) hji
      have hleft : (g₂.val j i z * h j z) * (h j z)⁻¹ * (h i z)⁻¹ =
          g₂.val j i z * (h i z)⁻¹ := by
        rw [mul_assoc (g₂.val j i z) (h j z) (h j z)⁻¹, mul_inv_cancel₀ hj, mul_one]
      have hright : (g₁.val j i z * h i z) * (h j z)⁻¹ * (h i z)⁻¹ =
          g₁.val j i z * (h j z)⁻¹ := by
        calc
          (g₁.val j i z * h i z) * (h j z)⁻¹ * (h i z)⁻¹
              = g₁.val j i z * (h j z)⁻¹ * (h i z * (h i z)⁻¹) := by ring
          _ = g₁.val j i z * (h j z)⁻¹ := by rw [mul_inv_cancel₀ hi, mul_one]
      change (g₂.val j i z * h j z) * (h j z)⁻¹ * (h i z)⁻¹ =
        (g₁.val j i z * h i z) * (h j z)⁻¹ * (h i z)⁻¹ at hmul
      rwa [hleft, hright] at hmul)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun g₁ g₂ g₃ ↦ Quotient.sound <|
    (⟨fun _ _ ↦ 1,
      fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
      fun _ _ _ ↦ one_ne_zero,
      fun i j z _ ↦ by
        change (g₁.val i j z * (g₂.val i j z * g₃.val i j z)) * 1 =
          ((g₁.val i j z * g₂.val i j z) * g₃.val i j z) * 1
        ring⟩ : LineCocycleEquiv _ _)
  one_mul a := Quotient.inductionOn a fun g ↦ Quotient.sound <|
    (⟨fun _ _ ↦ 1,
      fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
      fun _ _ _ ↦ one_ne_zero,
      fun i j z _ ↦ by
        change g.val i j z * 1 = (1 * g.val i j z) * 1
        ring⟩ : LineCocycleEquiv _ _)
  mul_one a := Quotient.inductionOn a fun g ↦ Quotient.sound <|
    (⟨fun _ _ ↦ 1,
      fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
      fun _ _ _ ↦ one_ne_zero,
      fun i j z _ ↦ by
        change g.val i j z * 1 = (g.val i j z * 1) * 1
        ring⟩ : LineCocycleEquiv _ _)
  inv_mul_cancel a := Quotient.inductionOn a fun g ↦ Quotient.sound <|
    (⟨fun _ _ ↦ 1,
      fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
      fun _ _ _ ↦ one_ne_zero,
      fun i j z hz ↦ by
        change (1 : ℂ) * 1 = (g.val j i z * g.val i j z) * 1
        rw [g.cocycle_comp i j i z ⟨⟨hz.1, hz.2⟩, hz.1⟩, g.cocycle_self i z hz.1]⟩ :
      LineCocycleEquiv _ _)
  mul_comm a b := Quotient.inductionOn₂ a b fun g₁ g₂ ↦ Quotient.sound <|
    (⟨fun _ _ ↦ 1,
      fun i ↦ isFamilyJHolomorphicOn_const J (AlmostComplexField.ofComplexManifold ℂ ℂ) 1 (U i),
      fun _ _ _ ↦ one_ne_zero,
      fun i j z _ ↦ by
        change (g₂.val i j z * g₁.val i j z) * 1 = (g₁.val i j z * g₂.val i j z) * 1
        ring⟩ : LineCocycleEquiv _ _)

end BundleIsomorphismsAndLineBundles

section ParametricDolbeault

variable {T E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Parameter-indexed family `α = {α_t}_{t ∈ T}` of smooth complex `(p,q)`-forms `α_t ∈
𝒟^{p,q}(X, J_t)` along a family `J : T → TauCeti.SmoothAlmostComplexStructure I X`. -/
abbrev FamilyTypeForm (J : T → TauCeti.SmoothAlmostComplexStructure I X) (p q : ℕ) : Type _ :=
  ∀ t : T, (J t).typeForms (F := ℂ) p q

/-- The fiberwise Dolbeault operator `∂̄_𝒥 : FamilyTypeForm J p q →ₗ[ℂ] FamilyTypeForm J p (q + 1)`
evaluating `(∂̄_𝒥 α)_t = ∂̄_{J_t} α_t` on each fiber `(X, J_t)`. -/
noncomputable def familyDelBar (J : T → TauCeti.SmoothAlmostComplexStructure I X) (p q : ℕ) :
    FamilyTypeForm J p q →ₗ[ℂ] FamilyTypeForm J p (q + 1) where
  toFun α t := (J t).delBarType p q (α t)
  map_add' α β := funext fun t ↦ map_add ((J t).delBarType p q) (α t) (β t)
  map_smul' c α := funext fun t ↦ map_smul ((J t).delBarType p q) c (α t)

@[simp]
theorem familyDelBar_apply (J : T → TauCeti.SmoothAlmostComplexStructure I X) (p q : ℕ)
    (α : FamilyTypeForm J p q) (t : T) :
    familyDelBar J p q α t = (J t).delBarType p q (α t) :=
  rfl

/-- **Integrable fiberwise Dolbeault identity `∂̄_𝒥 ∘ ∂̄_𝒥 = 0`**: when every `J t` has vanishing
Nijenhuis tensor (`(J t).nijenhuis = 0`), applying `familyDelBar` twice in consecutive `q`-degrees
yields zero. -/
theorem familyDelBar_comp_familyDelBar [FiniteDimensional ℝ E]
    (J : T → TauCeti.SmoothAlmostComplexStructure I X)
    (hint : ∀ t : T, (J t).nijenhuis = 0) (p q : ℕ) :
    (familyDelBar J p (q + 1)).comp (familyDelBar J p q) = 0 := by
  ext α t : 2
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, familyDelBar_apply, Pi.zero_apply,
    ZeroMemClass.coe_zero, TauCeti.SmoothAlmostComplexStructure.coe_delBarType]
  exact (J t).delBar_delBar_eq_zero_of_nijenhuis_eq_zero (hint t) (α t).1

/-- Exact image inclusion `range (familyDelBar J p q) ≤ ker (familyDelBar J p (q + 1))` for any
integrable family `J`. -/
theorem range_familyDelBar_le_ker [FiniteDimensional ℝ E]
    (J : T → TauCeti.SmoothAlmostComplexStructure I X)
    (hint : ∀ t : T, (J t).nijenhuis = 0) (p q : ℕ) :
    LinearMap.range (familyDelBar J p q) ≤ LinearMap.ker (familyDelBar J p (q + 1)) := by
  rintro _ ⟨β, rfl⟩
  rw [LinearMap.mem_ker]
  exact LinearMap.congr_fun (familyDelBar_comp_familyDelBar J hint p q) β

/-- Parametric Dolbeault cohomology `H^{p, q+1}_{∂̄_𝒥}(T × X)` in positive `q`-degree `q + 1`,
defined as the quotient of `∂̄_𝒥`-closed `(p, q+1)`-form families by `∂̄_𝒥`-exact ones. -/
abbrev FamilyDolbeaultCohomologySucc (J : T → TauCeti.SmoothAlmostComplexStructure I X)
    (p q : ℕ) : Type _ :=
  LinearMap.ker (familyDelBar J p (q + 1)) ⧸
    (LinearMap.range (familyDelBar J p q)).comap (LinearMap.ker (familyDelBar J p (q + 1))).subtype

/-- Equivalence between global solvability of `∂̄_𝒥 β = α` for all `∂̄_𝒥`-closed `(p, q+1)`-form
families `α` and vanishing (`Subsingleton`) of `FamilyDolbeaultCohomologySucc J p q`. -/
theorem subsingleton_familyDolbeaultCohomologySucc_iff
    (J : T → TauCeti.SmoothAlmostComplexStructure I X) (p q : ℕ) :
    Subsingleton (FamilyDolbeaultCohomologySucc J p q) ↔
      ∀ α : FamilyTypeForm J p (q + 1),
        familyDelBar J p (q + 1) α = 0 →
          ∃ β : FamilyTypeForm J p q, familyDelBar J p q β = α := by
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro htop α hclosed
    have hmem : (⟨α, hclosed⟩ : LinearMap.ker (familyDelBar J p (q + 1))) ∈
        (LinearMap.range (familyDelBar J p q)).comap
          (LinearMap.ker (familyDelBar J p (q + 1))).subtype := by
      rw [htop]
      trivial
    exact LinearMap.mem_range.mp hmem
  · intro hsolv
    rw [eq_top_iff]
    rintro ⟨α, hclosed⟩ _
    exact LinearMap.mem_range.mpr (hsolv α hclosed)

end ParametricDolbeault

end FiberwiseHolomorphic
