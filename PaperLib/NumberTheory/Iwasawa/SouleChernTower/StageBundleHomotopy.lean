/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Grassmannian Homotopy Calculus and Equivariant Frame Operations on Finite Stages

Develops the finite-stage Grassmannian homotopy calculus on `ClassifyingStage G M`:

1. **Stable Grassmannian Homotopy Equivalence `GrassmannHomotopic`**: equivalence relation on
   finite-Grassmannian maps (reflexive, symmetric, transitive, functorial under precomposition,
   congruence for `blockSum`, descending to homotopy in `complexBU`).
2. **Master `cos/sin` Equivariant Frame Homotopy Theorem**: two continuous orthonormal frames on
   `MilnorStage G M` transforming by the same unitary representation `ρ : G →* U(r)` descend to
   `GrassmannHomotopic` maps on `ClassifyingStage G M`.
3. **Unitary Operation Compatibility**: proves `unitaryStageGrassmann` intertwines
   `unitaryDirectSum ↔ blockSum`, `unitaryTensor ↔ tensorGrassmann`,
   `unitaryExtPower ↔ extPowerGrassmann`, `unitaryPolyBundle ↔ polyBundleGrassmann`,
   `unitaryTrivOne ↔ const ⊤`, unitary conjugacy, and `unitaryCast`.
4. **Virtual-Bundle Cancellation & Brauer Compatibility**: proves general virtual-bundle
   cancellation in `complexBU` and deduces stage compatibility, `stabilizeGLHom` compatibility,
   `diagonalTorusHom` compatibility, and `blockDirectSumHom` compatibility for virtual Brauer
   pairs `(ρPos, ρNeg)`.
-/

public noncomputable section

open AbstractSimplicialComplex CategoryTheory Matrix Module Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open scoped BigOperators InnerProductSpace Matrix Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy

/-! ### 1. Stable Finite-Grassmannian Homotopy Equivalence -/

section GrassmannHomotopy

/-- Stable finite-Grassmannian homotopy equivalence: `f` and `g` embed via constant coordinate
injections into homotopic maps into a common finite Grassmannian (`\label{def:sct-sbh-grhom}`). -/
def GrassmannHomotopic {B : Type*} [TopologicalSpace B] {r₁ N₁ r₂ N₂ : ℕ}
    (f : C(B, finiteGrassmannian ℂ r₁ N₁)) (g : C(B, finiteGrassmannian ℂ r₂ N₂)) : Prop :=
  ∃ (r N : ℕ) (f' g' : C(B, finiteGrassmannian ℂ r N)),
    GrassmannEmbed f f' ∧ GrassmannEmbed g g' ∧ f'.Homotopic g'

@[simp] theorem GrassmannHomotopic.refl {B : Type*} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) : GrassmannHomotopic f f :=
  ⟨r, N, f, f, GrassmannEmbed.refl f, GrassmannEmbed.refl f, ContinuousMap.Homotopic.refl f⟩

theorem GrassmannHomotopic.symm {B : Type*} [TopologicalSpace B] {r₁ N₁ r₂ N₂ : ℕ}
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannHomotopic f g) : GrassmannHomotopic g f :=
  let ⟨r, N, f', g', hf, hg, hH⟩ := h; ⟨r, N, g', f', hg, hf, hH.symm⟩

theorem GrassmannHomotopic.of_embed {B : Type*} [TopologicalSpace B] {r₁ N₁ r₂ N₂ : ℕ}
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannEmbed f g) : GrassmannHomotopic f g :=
  ⟨r₂, N₂, g, g, h, GrassmannEmbed.refl g, ContinuousMap.Homotopic.refl g⟩

theorem GrassmannHomotopic.of_equiv {B : Type*} [TopologicalSpace B] {r₁ N₁ r₂ N₂ : ℕ}
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannEquiv f g) : GrassmannHomotopic f g :=
  GrassmannHomotopic.of_embed h.toEmbed

theorem GrassmannHomotopic.of_homotopic {B : Type*} [TopologicalSpace B] {r N : ℕ}
    {f g : C(B, finiteGrassmannian ℂ r N)} (h : f.Homotopic g) : GrassmannHomotopic f g :=
  ⟨r, N, f, g, GrassmannEmbed.refl f, GrassmannEmbed.refl g, h⟩

theorem GrassmannHomotopic.comp {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r₁ N₁ r₂ N₂ : ℕ} {f : C(B, finiteGrassmannian ℂ r₁ N₁)}
    {g : C(B, finiteGrassmannian ℂ r₂ N₂)} (h : GrassmannHomotopic f g) (φ : C(A, B)) :
    GrassmannHomotopic (f.comp φ) (g.comp φ) := by
  obtain ⟨r, N, f', g', ⟨ι₁, hι₁⟩, ⟨ι₂, hι₂⟩, hH⟩ := h
  exact ⟨r, N, f'.comp φ, g'.comp φ, ⟨ι₁, fun a ↦ hι₁ (φ a)⟩, ⟨ι₂, fun a ↦ hι₂ (φ a)⟩,
    hH.comp (ContinuousMap.Homotopic.refl φ)⟩

theorem GrassmannHomotopic.trans {B : Type*} [TopologicalSpace B] {r₁ N₁ r₂ N₂ r₃ N₃ : ℕ}
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    {h : C(B, finiteGrassmannian ℂ r₃ N₃)}
    (h1 : GrassmannHomotopic f g) (h2 : GrassmannHomotopic g h) :
    GrassmannHomotopic f h := by
  by_cases hB : IsEmpty B
  · let e : C(B, finiteGrassmannian ℂ 0 (max N₁ N₃)) :=
      ⟨fun x ↦ hB.elim x, continuous_of_discreteTopology⟩
    refine ⟨0, max N₁ N₃, e, e,
      ⟨⟨Fin.castLE (le_max_left _ _), Fin.castLE_injective _⟩, fun x ↦ hB.elim x⟩,
      ⟨⟨Fin.castLE (le_max_right _ _), Fin.castLE_injective _⟩, fun x ↦ hB.elim x⟩,
      ContinuousMap.Homotopic.refl e⟩
  rw [not_isEmpty_iff] at hB
  obtain ⟨b₀⟩ := hB
  obtain ⟨rA, A, fA, gA, hffA, hggA, hHA⟩ := h1
  obtain ⟨rB, B', gB, hB', hggB, hhhB, hHB⟩ := h2
  obtain ⟨ι₁, hι₁⟩ := hffA
  obtain ⟨ι₂, hι₂⟩ := hggA
  obtain ⟨κ₂, hκ₂⟩ := hggB
  obtain ⟨κ₃, hκ₃⟩ := hhhB
  have hrAB : rA = rB := by
    have h1 := congrArg (fun S : Submodule ℂ (Fin A → ℂ) ↦ finrank ℂ S) (hι₂ b₀)
    have h2 := congrArg (fun S : Submodule ℂ (Fin B' → ℂ) ↦ finrank ℂ S) (hκ₂ b₀)
    rw [(gA b₀).2, finrank_map_extendByZero ι₂, (g b₀).2] at h1
    rw [(gB b₀).2, finrank_map_extendByZero κ₂, (g b₀).2] at h2
    exact h1.trans h2.symm
  subst hrAB
  have hrg : r₂ = rA := by
    have h1 := congrArg (fun S : Submodule ℂ (Fin A → ℂ) ↦ finrank ℂ S) (hι₂ b₀)
    rw [(gA b₀).2, finrank_map_extendByZero ι₂, (g b₀).2] at h1
    exact h1.symm
  subst hrg
  let embL : Fin A ↪ Fin (A + B') := ⟨Fin.castAdd B', Fin.castAdd_injective A B'⟩
  let embR : Fin B' ↪ Fin (A + B') := ⟨Fin.natAdd A, Fin.natAdd_injective B' A⟩
  let mapL : C(finiteGrassmannian ℂ r₂ A, finiteGrassmannian ℂ r₂ (A + B')) :=
    ⟨grassmannMapIso (embedLinearIsometry embL), continuous_grassmannMapIso _⟩
  let mapR : C(finiteGrassmannian ℂ r₂ B', finiteGrassmannian ℂ r₂ (A + B')) :=
    ⟨grassmannMapIso (embedLinearIsometry embR), continuous_grassmannMapIso _⟩
  have hEmbL (u : B → finiteGrassmannian ℂ r₂ A) : GrassmannEmbed u (mapL ∘ u) :=
    ⟨embL, fun x ↦ grassmannMapIso_embedLinearIsometry embL (u x)⟩
  have hEmbR (u : B → finiteGrassmannian ℂ r₂ B') : GrassmannEmbed u (mapR ∘ u) :=
    ⟨embR, fun x ↦ grassmannMapIso_embedLinearIsometry embR (u x)⟩
  have horth : ∀ x y, ⟪embedLinearIsometry (ι₂.trans embL) x,
      embedLinearIsometry (κ₂.trans embR) y⟫_ℂ = 0 := fun x y ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < A
    · have hnot : k ∉ range (κ₂.trans embR) := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [embR] at this; omega
      have hzero : (embedLinearIsometry (κ₂.trans embR) y).ofLp k = 0 :=
        Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot
      change inner ℂ ((embedLinearIsometry (ι₂.trans embL) x).ofLp k)
        ((embedLinearIsometry (κ₂.trans embR) y).ofLp k) = 0
      rw [hzero, inner_zero_right]
    · have hnot : k ∉ range (ι₂.trans embL) := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        have hj' := (ι₂ j).isLt
        simp [embL] at hv; omega
      have hzero : (embedLinearIsometry (ι₂.trans embL) x).ofLp k = 0 :=
        Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot
      change inner ℂ ((embedLinearIsometry (ι₂.trans embL) x).ofLp k)
        ((embedLinearIsometry (κ₂.trans embR) y).ofLp k) = 0
      rw [hzero, inner_zero_left]
  have hExtComp : ∀ {M₁ M₂ M₃ : ℕ} (a : Fin M₁ ↪ Fin M₂) (b : Fin M₂ ↪ Fin M₃),
      (Function.ExtendByZero.linearMap ℂ ℂ b).comp (Function.ExtendByZero.linearMap ℂ ℂ a) =
        Function.ExtendByZero.linearMap ℂ ℂ (a.trans b) := by
    intro M₁ M₂ M₃ a b
    apply LinearMap.ext; intro v; funext k
    change Function.ExtendByZero.linearMap ℂ ℂ b
      (Function.ExtendByZero.linearMap ℂ ℂ a v) k =
      Function.ExtendByZero.linearMap ℂ ℂ (a.trans b) v k
    by_cases hk : k ∈ range (a.trans b)
    · rcases hk with ⟨j, rfl⟩
      change Function.ExtendByZero.linearMap ℂ ℂ b
        (Function.ExtendByZero.linearMap ℂ ℂ a v) (b (a j)) =
        Function.ExtendByZero.linearMap ℂ ℂ (a.trans b) v ((a.trans b) j)
      rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ b.injective,
        Function.ExtendByZero.linearMap_apply_of_injective ℂ a.injective,
        Function.ExtendByZero.linearMap_apply_of_injective ℂ (a.trans b).injective]
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ v hk]
      by_cases hk2 : k ∈ range b
      · rcases hk2 with ⟨j, rfl⟩
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ b.injective]
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ v
          (fun ⟨i, hi⟩ ↦ hk ⟨i, by simp [hi]⟩)
      · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk2
  have hBridge_eqL : mapL.comp gA =
      (⟨grassmannMapIso (embedLinearIsometry (ι₂.trans embL)),
        continuous_grassmannMapIso _⟩ :
        C(finiteGrassmannian ℂ r₂ N₂, finiteGrassmannian ℂ r₂ (A + B'))).comp g := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    change (grassmannMapIso (embedLinearIsometry embL) (gA x)).1 =
      (grassmannMapIso (embedLinearIsometry (ι₂.trans embL)) (g x)).1
    rw [grassmannMapIso_embedLinearIsometry embL, hι₂ x, ← Submodule.map_comp,
      grassmannMapIso_embedLinearIsometry (ι₂.trans embL), hExtComp]
  have hBridge_eqR : mapR.comp gB =
      (⟨grassmannMapIso (embedLinearIsometry (κ₂.trans embR)),
        continuous_grassmannMapIso _⟩ :
        C(finiteGrassmannian ℂ r₂ N₂, finiteGrassmannian ℂ r₂ (A + B'))).comp g := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    change (grassmannMapIso (embedLinearIsometry embR) (gB x)).1 =
      (grassmannMapIso (embedLinearIsometry (κ₂.trans embR)) (g x)).1
    rw [grassmannMapIso_embedLinearIsometry embR, hκ₂ x, ← Submodule.map_comp,
      grassmannMapIso_embedLinearIsometry (κ₂.trans embR), hExtComp]
  have hMid : (mapL.comp gA).Homotopic (mapR.comp gB) := by
    rw [hBridge_eqL, hBridge_eqR]
    exact (homotopic_grassmannMapIso_of_orth (r := r₂) _ _ horth).comp
      (ContinuousMap.Homotopic.refl g)
  refine ⟨r₂, A + B', mapL.comp fA, mapR.comp hB',
    GrassmannEmbed.trans ⟨ι₁, hι₁⟩ (hEmbL fA),
    GrassmannEmbed.trans ⟨κ₃, hκ₃⟩ (hEmbR hB'),
    (((ContinuousMap.Homotopic.refl mapL).comp hHA).trans hMid).trans
      ((ContinuousMap.Homotopic.refl mapR).comp hHB)⟩

/-- `GrassmannHomotopic` is a congruence for `blockSum` (`\label{thm:sct-sbh-grhom}`). -/
theorem GrassmannHomotopic.blockSum {B : Type*} [TopologicalSpace B]
    {a₁ M₁ a₂ M₂ b₁ N₁ b₂ N₂ : ℕ}
    {f₁ : C(B, finiteGrassmannian ℂ a₁ M₁)} {g₁ : C(B, finiteGrassmannian ℂ b₁ N₁)}
    {f₂ : C(B, finiteGrassmannian ℂ a₂ M₂)} {g₂ : C(B, finiteGrassmannian ℂ b₂ N₂)}
    (h1 : GrassmannHomotopic f₁ g₁) (h2 : GrassmannHomotopic f₂ g₂) :
    GrassmannHomotopic
      (⟨fun x ↦ finiteGrassmannian.blockSum (f₁ x) (f₂ x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f₁.continuous.prodMk f₂.continuous)⟩ :
        C(B, finiteGrassmannian ℂ (a₁ + a₂) (M₁ + M₂)))
      (⟨fun x ↦ finiteGrassmannian.blockSum (g₁ x) (g₂ x),
        (continuous_blockSum (𝕜 := ℂ)).comp (g₁.continuous.prodMk g₂.continuous)⟩ :
        C(B, finiteGrassmannian ℂ (b₁ + b₂) (N₁ + N₂))) := by
  obtain ⟨r₁, K₁, f₁', g₁', hf₁, hg₁, ⟨H₁⟩⟩ := h1
  obtain ⟨r₂, K₂, f₂', g₂', hf₂, hg₂, ⟨H₂⟩⟩ := h2
  let lhs' : C(B, finiteGrassmannian ℂ (r₁ + r₂) (K₁ + K₂)) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (f₁' x) (f₂' x),
      (continuous_blockSum (𝕜 := ℂ)).comp (f₁'.continuous.prodMk f₂'.continuous)⟩
  let rhs' : C(B, finiteGrassmannian ℂ (r₁ + r₂) (K₁ + K₂)) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (g₁' x) (g₂' x),
      (continuous_blockSum (𝕜 := ℂ)).comp (g₁'.continuous.prodMk g₂'.continuous)⟩
  refine ⟨r₁ + r₂, K₁ + K₂, lhs', rhs', GrassmannEmbed.blockSum hf₁ hf₂,
    GrassmannEmbed.blockSum hg₁ hg₂, ⟨{
      toFun := fun p ↦ finiteGrassmannian.blockSum (H₁ p) (H₂ p)
      continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp (H₁.continuous.prodMk H₂.continuous)
      map_zero_left := fun x ↦ by simp [lhs', H₁.apply_zero, H₂.apply_zero]
      map_one_left := fun x ↦ by simp [rhs', H₁.apply_one, H₂.apply_one] }⟩⟩

/-- `GrassmannHomotopic` maps induce homotopic maps into `complexBU`
(`\label{thm:sct-sbh-grhom}`). -/
theorem homotopic_grassmannToComplexBU_of_grassmannHomotopic {B : Type*} [TopologicalSpace B]
    {r₁ N₁ r₂ N₂ : ℕ} (h1 : r₁ ≤ N₁) (h2 : r₂ ≤ N₂)
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannHomotopic f g) :
    ((grassmannToComplexBU h1).comp f).Homotopic ((grassmannToComplexBU h2).comp g) := by
  by_cases hB : IsEmpty B
  · exact ⟨{ toFun := fun p ↦ hB.elim p.2
             continuous_toFun := continuous_of_discreteTopology
             map_zero_left := fun x ↦ hB.elim x
             map_one_left := fun x ↦ hB.elim x }⟩
  rw [not_isEmpty_iff] at hB
  obtain ⟨b₀⟩ := hB
  obtain ⟨r, N, f', g', hf', hg', hH⟩ := h
  have hrN : r ≤ N := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℂ)).mp ⟨f' b₀⟩
  exact (homotopic_grassmannToComplexBU_of_embed h1 hrN f f' hf').trans
    (((ContinuousMap.Homotopic.refl (grassmannToComplexBU hrN)).comp hH).trans
      (homotopic_grassmannToComplexBU_of_embed h2 hrN g g' hg').symm)

end GrassmannHomotopy

/-! ### 2. Master `cos/sin` Equivariant Frame Homotopy and Operation Compatibility -/

section EquivariantFrames

/-- **Master `cos/sin` Equivariant Frame Homotopy Theorem**: two continuous orthonormal frames on
`MilnorStage G M` transforming by the same unitary representation `ρ : G →* U(r)` descend to
`GrassmannHomotopic` maps on `ClassifyingStage G M` (`\label{thm:sct-sbh-cossin}`). -/
theorem grassmannHomotopic_of_same_equivariantFrame {G : Type*} [Group G] {r M N₁ N₂ : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (F₁ : C(MilnorStage G M, finiteOrthonormalFrame ℂ r N₁))
    (F₂ : C(MilnorStage G M, finiteOrthonormalFrame ℂ r N₂))
    (hF₁ : ∀ (g : G) (x : MilnorStage G M), F₁ (g • x) = ρ g • F₁ x)
    (hF₂ : ∀ (g : G) (x : MilnorStage G M), F₂ (g • x) = ρ g • F₂ x) :
    let V₁ : C(ClassifyingStage G M, finiteGrassmannian ℂ r N₁) :=
      classifyingStageLift
        ((⟨fun f ↦ frameSpan f.toFullRankFrame,
          continuous_frameSpan.comp continuous_toFullRankFrame⟩ :
          C(finiteOrthonormalFrame ℂ r N₁, finiteGrassmannian ℂ r N₁)).comp F₁)
        (fun g x ↦ by
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF₁,
            frameSpan_toFullRankFrame_smul])
    let V₂ : C(ClassifyingStage G M, finiteGrassmannian ℂ r N₂) :=
      classifyingStageLift
        ((⟨fun f ↦ frameSpan f.toFullRankFrame,
          continuous_frameSpan.comp continuous_toFullRankFrame⟩ :
          C(finiteOrthonormalFrame ℂ r N₂, finiteGrassmannian ℂ r N₂)).comp F₂)
        (fun g x ↦ by
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF₂,
            frameSpan_toFullRankFrame_smul])
    GrassmannHomotopic V₁ V₂ := by
  intro V₁ V₂
  let θ (t : I) : ℝ := (t : ℝ) * (Real.pi / 2)
  let c (t : I) : ℂ := ((Real.cos (θ t) : ℝ) : ℂ)
  let s (t : I) : ℂ := ((Real.sin (θ t) : ℝ) : ℂ)
  let Hmat (p : I × MilnorStage G M) : Fin r → Fin (N₁ + N₂) → ℂ := fun a k ↦
    Fin.addCases (fun i ↦ c p.1 * (F₁ p.2).1 a i) (fun j ↦ s p.1 * (F₂ p.2).1 a j) k
  have hHorth (p : I × MilnorStage G M) :
      Orthonormal ℂ fun a : Fin r ↦
        (WithLp.toLp 2 (Hmat p a) : EuclideanSpace ℂ (Fin (N₁ + N₂))) := by
    rw [orthonormal_iff_ite]; intro a₁ a₂
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp only [Hmat, Fin.addCases_left, Fin.addCases_right, RCLike.inner_apply, map_mul]
    have hc_conj : starRingEnd ℂ (c p.1) = c p.1 := Complex.conj_ofReal _
    have hs_conj : starRingEnd ℂ (s p.1) = s p.1 := Complex.conj_ofReal _
    have hsc : c p.1 * c p.1 + s p.1 * s p.1 = 1 := by
      dsimp only [c, s]
      exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq] :
        Real.cos (θ p.1) * Real.cos (θ p.1) + Real.sin (θ p.1) * Real.sin (θ p.1) = 1)
    have h1 := orthonormal_iff_ite.mp (F₁ p.2).2 a₁ a₂
    have h2 := orthonormal_iff_ite.mp (F₂ p.2).2 a₁ a₂
    rw [PiLp.inner_apply] at h1 h2
    simp only [RCLike.inner_apply] at h1 h2
    have hL1 : ∑ i : Fin N₁, (c p.1 * (F₁ p.2).1 a₂ i) *
          (starRingEnd ℂ (c p.1) * starRingEnd ℂ ((F₁ p.2).1 a₁ i)) =
        (c p.1 * c p.1) * (if a₁ = a₂ then 1 else 0) := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hc_conj]; ring
    have hL2 : ∑ j : Fin N₂, (s p.1 * (F₂ p.2).1 a₂ j) *
          (starRingEnd ℂ (s p.1) * starRingEnd ℂ ((F₂ p.2).1 a₁ j)) =
        (s p.1 * s p.1) * (if a₁ = a₂ then 1 else 0) := by
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hs_conj]; ring
    rw [hL1, hL2, ← add_mul, hsc, one_mul]
  let Hframe : I × MilnorStage G M → finiteOrthonormalFrame ℂ r (N₁ + N₂) :=
    fun p ↦ ⟨Hmat p, hHorth p⟩
  have hHframe_cont : Continuous Hframe := by
    have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
    have hc_cont : Continuous c := Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
    have hs_cont : Continuous s := Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
    refine Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun k ↦ ?_) _
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Hmat, Fin.addCases_left]
      exact (hc_cont.comp continuous_fst).mul
        ((continuous_apply i).comp ((continuous_apply a).comp
          (continuous_subtype_val.comp (F₁.continuous.comp continuous_snd))))
    · simp only [Hmat, Fin.addCases_right]
      exact (hs_cont.comp continuous_fst).mul
        ((continuous_apply j).comp ((continuous_apply a).comp
          (continuous_subtype_val.comp (F₂.continuous.comp continuous_snd))))
  have hHframe_smul (t : I) (g : G) (x : MilnorStage G M) :
      Hframe (t, g • x) = ρ g • Hframe (t, x) := by
    apply Subtype.ext; funext a k
    change Hmat (t, g • x) a k = (∑ d : Fin r, (ρ g).1 a d • Hmat (t, x) d) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Hmat, Fin.addCases_left, hF₁ g x, finiteOrthonormalFrame.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    · simp only [Hmat, Fin.addCases_right, hF₂ g x, finiteOrthonormalFrame.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
  let H_tot : I × MilnorStage G M → finiteGrassmannian ℂ r (N₁ + N₂) :=
    fun p ↦ frameSpan (Hframe p).toFullRankFrame
  have hH_tot_cont : Continuous H_tot :=
    (continuous_frameSpan.comp continuous_toFullRankFrame).comp hHframe_cont
  have hH_inv (t : I) (g : G) (x : MilnorStage G M) : H_tot (t, g • x) = H_tot (t, x) := by
    change frameSpan (Hframe (t, g • x)).toFullRankFrame = _
    rw [hHframe_smul, frameSpan_toFullRankFrame_smul]
  let Hfun : I × ClassifyingStage G M → finiteGrassmannian ℂ r (N₁ + N₂) := fun p ↦
    classifyingStageLift
      ⟨fun x ↦ H_tot (p.1, x), hH_tot_cont.comp (continuous_const.prodMk continuous_id)⟩
      (hH_inv p.1) p.2
  have hHfun_proj (t : I) (x : MilnorStage G M) :
      Hfun (t, classifyingStageProj G M x) = H_tot (t, x) :=
    classifyingStageLift_apply _ _ x
  have hHfun_cont : Continuous Hfun :=
    (isQuotientMap_classifyingStageProj G M).continuous_lift_prod_right
      (hH_tot_cont.congr fun p ↦ (hHfun_proj p.1 p.2).symm)
  let embL : Fin N₁ ↪ Fin (N₁ + N₂) := ⟨Fin.castAdd N₂, Fin.castAdd_injective N₁ N₂⟩
  let embR : Fin N₂ ↪ Fin (N₁ + N₂) := ⟨Fin.natAdd N₁, Fin.natAdd_injective N₂ N₁⟩
  let V₁' : C(ClassifyingStage G M, finiteGrassmannian ℂ r (N₁ + N₂)) :=
    ⟨fun b ↦ Hfun (0, b), hHfun_cont.comp (continuous_const.prodMk continuous_id)⟩
  let V₂' : C(ClassifyingStage G M, finiteGrassmannian ℂ r (N₁ + N₂)) :=
    ⟨fun b ↦ Hfun (1, b), hHfun_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hEmb1 : GrassmannEmbed V₁ V₁' := by
    refine ⟨embL, fun b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
    change (Hfun (0, classifyingStageProj G M x)).1 =
      (V₁ (classifyingStageProj G M x)).1.map (Function.ExtendByZero.linearMap ℂ ℂ embL)
    rw [hHfun_proj]
    change (frameSpan (Hframe (0, x)).toFullRankFrame).1 =
      (frameSpan (F₁ x).toFullRankFrame).1.map (Function.ExtendByZero.linearMap ℂ ℂ embL)
    rw [coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame,
      Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(F₁ x).1 a, ⟨a, rfl⟩, funext fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Function.ExtendByZero.linearMap ℂ ℂ embL ((F₁ x).1 a) (embL i) =
          Hmat (0, x) a (Fin.castAdd N₂ i)
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ embL.injective]
        dsimp only [Hmat, c, θ]
        simp only [Fin.addCases_left, Icc.coe_zero, zero_mul, Real.cos_zero, Complex.ofReal_one,
          one_mul]
      · have hnot : Fin.natAdd N₁ j ∉ range embL := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [embL] at this; omega
        change Function.ExtendByZero.linearMap ℂ ℂ embL ((F₁ x).1 a) (Fin.natAdd N₁ j) =
          Hmat (0, x) a (Fin.natAdd N₁ j)
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        dsimp only [Hmat, s, θ]
        simp only [Fin.addCases_right, Icc.coe_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero,
          zero_mul]
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, funext fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Hmat (0, x) a (Fin.castAdd N₂ i) =
          Function.ExtendByZero.linearMap ℂ ℂ embL ((F₁ x).1 a) (embL i)
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ embL.injective]
        dsimp only [Hmat, c, θ]
        simp only [Fin.addCases_left, Icc.coe_zero, zero_mul, Real.cos_zero, Complex.ofReal_one,
          one_mul]
      · have hnot : Fin.natAdd N₁ j ∉ range embL := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [embL] at this; omega
        change Hmat (0, x) a (Fin.natAdd N₁ j) =
          Function.ExtendByZero.linearMap ℂ ℂ embL ((F₁ x).1 a) (Fin.natAdd N₁ j)
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        dsimp only [Hmat, s, θ]
        simp only [Fin.addCases_right, Icc.coe_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero,
          zero_mul]
  have hEmb2 : GrassmannEmbed V₂ V₂' := by
    refine ⟨embR, fun b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
    change (Hfun (1, classifyingStageProj G M x)).1 =
      (V₂ (classifyingStageProj G M x)).1.map (Function.ExtendByZero.linearMap ℂ ℂ embR)
    rw [hHfun_proj]
    change (frameSpan (Hframe (1, x)).toFullRankFrame).1 =
      (frameSpan (F₂ x).toFullRankFrame).1.map (Function.ExtendByZero.linearMap ℂ ℂ embR)
    rw [coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame,
      Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(F₂ x).1 a, ⟨a, rfl⟩, funext fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hnot : Fin.castAdd N₂ i ∉ range embR := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [embR] at this; omega
        change Function.ExtendByZero.linearMap ℂ ℂ embR ((F₂ x).1 a) (Fin.castAdd N₂ i) =
          Hmat (1, x) a (Fin.castAdd N₂ i)
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        dsimp only [Hmat, c, θ]
        simp only [Fin.addCases_left, Icc.coe_one, one_mul, Real.cos_pi_div_two,
          Complex.ofReal_zero, zero_mul]
      · change Function.ExtendByZero.linearMap ℂ ℂ embR ((F₂ x).1 a) (embR j) =
          Hmat (1, x) a (Fin.natAdd N₁ j)
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ embR.injective]
        dsimp only [Hmat, s, θ]
        simp only [Fin.addCases_right, Icc.coe_one, one_mul, Real.sin_pi_div_two,
          Complex.ofReal_one, one_mul]
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, funext fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hnot : Fin.castAdd N₂ i ∉ range embR := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [embR] at this; omega
        change Hmat (1, x) a (Fin.castAdd N₂ i) =
          Function.ExtendByZero.linearMap ℂ ℂ embR ((F₂ x).1 a) (Fin.castAdd N₂ i)
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        dsimp only [Hmat, c, θ]
        simp only [Fin.addCases_left, Icc.coe_one, one_mul, Real.cos_pi_div_two,
          Complex.ofReal_zero, zero_mul]
      · change Hmat (1, x) a (Fin.natAdd N₁ j) =
          Function.ExtendByZero.linearMap ℂ ℂ embR ((F₂ x).1 a) (embR j)
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ embR.injective]
        dsimp only [Hmat, s, θ]
        simp only [Fin.addCases_right, Icc.coe_one, one_mul, Real.sin_pi_div_two,
          Complex.ofReal_one, one_mul]
  exact ⟨r, N₁ + N₂, V₁', V₂', hEmb1, hEmb2, ⟨{
    toFun := Hfun
    continuous_toFun := hHfun_cont
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }⟩⟩

private def blockSumFrame {a b N₁ N₂ : ℕ}
    (f : finiteOrthonormalFrame ℂ a N₁) (g : finiteOrthonormalFrame ℂ b N₂) :
    finiteOrthonormalFrame ℂ (a + b) (N₁ + N₂) :=
  ⟨Fin.addCases
      (fun i ↦ Fin.addCases (f.1 i) (fun _ ↦ 0))
      (fun j ↦ Fin.addCases (fun _ ↦ 0) (g.1 j)), by
    rw [orthonormal_iff_ite]; intro p q
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) p <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) q
    · rw [PiLp.inner_apply, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, inner_zero_left, Finset.sum_const_zero,
        add_zero]
      have h := orthonormal_iff_ite.mp f.2 i₁ i₂
      rw [PiLp.inner_apply] at h
      simpa [Fin.castAdd_inj] using h
    · rw [PiLp.inner_apply, Fin.sum_univ_add]
      have hne : Fin.castAdd b i₁ ≠ Fin.natAdd a j₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · rw [PiLp.inner_apply, Fin.sum_univ_add]
      have hne : Fin.natAdd a j₁ ≠ Fin.castAdd b i₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · rw [PiLp.inner_apply, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, inner_zero_left, Finset.sum_const_zero,
        zero_add]
      have h := orthonormal_iff_ite.mp g.2 j₁ j₂
      rw [PiLp.inner_apply] at h
      simpa [Fin.natAdd_inj] using h⟩

private lemma continuous_blockSumFrame {a b N₁ N₂ : ℕ} :
    Continuous (fun p : finiteOrthonormalFrame ℂ a N₁ × finiteOrthonormalFrame ℂ b N₂ ↦
      blockSumFrame p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ continuous_pi fun m ↦ ?_) _
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    refine Fin.addCases (fun m₁ ↦ ?_) (fun m₂ ↦ ?_) m
  · simp only [Fin.addCases_left]
    exact (continuous_apply m₁).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst))
  · simp only [Fin.addCases_left, Fin.addCases_right]; exact continuous_const
  · simp only [Fin.addCases_right, Fin.addCases_left]; exact continuous_const
  · simp only [Fin.addCases_right]
    exact (continuous_apply m₂).comp ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd))

private lemma frameSpan_blockSumFrame {a b N₁ N₂ : ℕ}
    (f : finiteOrthonormalFrame ℂ a N₁) (g : finiteOrthonormalFrame ℂ b N₂) :
    frameSpan (blockSumFrame f g).toFullRankFrame =
      finiteGrassmannian.blockSum (frameSpan f.toFullRankFrame) (frameSpan g.toFullRankFrame) := by
  apply Subtype.ext
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (finiteGrassmannian.blockSum _ _).2.symm)
  rw [coe_frameSpan, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, mem_blockSum, coe_frameSpan, coe_frameSpan, coe_toFullRankFrame,
    coe_toFullRankFrame]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [blockSumFrame, Fin.addCases_left]
    refine ⟨?_, ?_⟩
    · convert Submodule.subset_span (Set.mem_range_self i)
    · convert Submodule.zero_mem _ using 1; ext m; simp
  · simp only [blockSumFrame, Fin.addCases_right]
    refine ⟨?_, ?_⟩
    · convert Submodule.zero_mem _ using 1; ext m; simp
    · convert Submodule.subset_span (Set.mem_range_self j)

private lemma blockSumFrame_smul {G : Type*} [Group G] {a b N₁ N₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin a) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (g : G) (f₁ : finiteOrthonormalFrame ℂ a N₁) (f₂ : finiteOrthonormalFrame ℂ b N₂) :
    blockSumFrame (ρ₁ g • f₁) (ρ₂ g • f₂) =
      unitaryDirectSum ρ₁ ρ₂ g • blockSumFrame f₁ f₂ := by
  apply Subtype.ext; funext k m
  change (blockSumFrame (ρ₁ g • f₁) (ρ₂ g • f₂)).1 k m =
    (∑ d : Fin (a + b), (unitaryDirectSum ρ₁ ρ₂ g).1 k d • (blockSumFrame f₁ f₂).1 d) m
  rw [Finset.sum_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have h2 : ∑ d : Fin b, ((unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.castAdd b i) (Fin.natAdd a d) •
        (blockSumFrame f₁ f₂).1 (Fin.natAdd a d)) m = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by simp
    rw [h2, add_zero]
    refine Fin.addCases (fun m₁ ↦ ?_) (fun m₂ ↦ ?_) m
    · simp only [blockSumFrame, Fin.addCases_left, finiteOrthonormalFrame.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitaryDirectSum_castAdd_castAdd]
    · simp only [blockSumFrame, Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, smul_zero,
        Finset.sum_const_zero]
  · have h1 : ∑ d : Fin a, ((unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.natAdd a j) (Fin.castAdd b d) •
        (blockSumFrame f₁ f₂).1 (Fin.castAdd b d)) m = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by simp
    rw [h1, zero_add]
    refine Fin.addCases (fun m₁ ↦ ?_) (fun m₂ ↦ ?_) m
    · simp only [blockSumFrame, Fin.addCases_right, Fin.addCases_left, Pi.smul_apply, smul_zero,
        Finset.sum_const_zero]
    · simp only [blockSumFrame, Fin.addCases_right, finiteOrthonormalFrame.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitaryDirectSum_natAdd_natAdd]

private lemma kronFrame_smul {G : Type*} [Group G] {a b N₁ N₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin a) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (g : G) (f₁ : finiteOrthonormalFrame ℂ a N₁) (f₂ : finiteOrthonormalFrame ℂ b N₂) :
    kronFrame (ρ₁ g • f₁) (ρ₂ g • f₂) = unitaryTensor ρ₁ ρ₂ g • kronFrame f₁ f₂ := by
  apply Subtype.ext; funext p m
  change kronVec ((ρ₁ g • f₁).1 (finProdFinEquiv.symm p).1)
      ((ρ₂ g • f₂).1 (finProdFinEquiv.symm p).2) m =
    (∑ q : Fin (a * b), (unitaryTensor ρ₁ ρ₂ g).1 p q • (kronFrame f₁ f₂).1 q) m
  simp only [kronVec_apply, finiteOrthonormalFrame.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, unitaryTensor_apply, kronFrame_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

private lemma extFrame_unitaryExtPower_smul {G : Type*} [Group G] (k : ℕ) {r N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (g : G) (f : finiteOrthonormalFrame ℂ r N) :
    extFrame k (ρ g • f) = unitaryExtPower k ρ g • extFrame k f := by
  apply Subtype.ext; funext idx₁ idx₂
  have h := congrFun (congrFun (extFrame_smul k (ρ g) f) idx₁) idx₂
  simpa only [Matrix.mul_apply, Matrix.of_apply, finiteOrthonormalFrame.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, unitaryExtPower_coe] using h

private lemma continuous_kronFrame {a b N₁ N₂ : ℕ} :
    Continuous (fun p : finiteOrthonormalFrame ℂ a N₁ × finiteOrthonormalFrame ℂ b N₂ ↦
      kronFrame p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun q ↦ continuous_pi fun m ↦ ?_) _
  have hf : Continuous fun p : finiteOrthonormalFrame ℂ a N₁ × finiteOrthonormalFrame ℂ b N₂ ↦
      p.1.1 := continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : finiteOrthonormalFrame ℂ a N₁ × finiteOrthonormalFrame ℂ b N₂ ↦
      p.2.1 := continuous_subtype_val.comp continuous_snd
  simp only [kronVec_apply]
  exact ((continuous_apply _).comp ((continuous_apply _).comp hf)).mul
    ((continuous_apply _).comp ((continuous_apply _).comp hg))

private lemma continuous_extFrame (k r N : ℕ) :
    Continuous (extFrame k (r := r) (N := N)) := by
  refine Continuous.subtype_mk (continuous_pi fun idx₁ ↦ continuous_pi fun idx₂ ↦ ?_) _
  have hEq : (fun f : finiteOrthonormalFrame ℂ r N ↦ (extFrame k f).1 idx₁ idx₂) =
      fun f ↦ Matrix.det (fun a b : Fin k ↦
        f.1 (((kSubsetEquiv k r).symm idx₁).1.orderEmbOfFin ((kSubsetEquiv k r).symm idx₁).2 a)
          (((kSubsetEquiv k N).symm idx₂).1.orderEmbOfFin ((kSubsetEquiv k N).symm idx₂).2 b)) :=
    funext fun _ ↦ rfl
  change Continuous fun f : finiteOrthonormalFrame ℂ r N ↦ (extFrame k f).1 idx₁ idx₂
  rw [hEq]
  refine Continuous.matrix_det (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

private def extMonomFrame {r N : ℕ} :
    (a : List ℕ) → finiteOrthonormalFrame ℂ r N →
      finiteOrthonormalFrame ℂ (extMonomRank r a) (extMonomAmb N a)
  | [], _ => standard ℂ (le_refl 1)
  | k :: ks, f => kronFrame (extFrame k f) (extMonomFrame ks f)

private lemma continuous_extMonomFrame (r N : ℕ) :
    ∀ a : List ℕ, Continuous (extMonomFrame (r := r) (N := N) a)
  | [] => continuous_const
  | k :: ks => continuous_kronFrame.comp
      ((continuous_extFrame k r N).prodMk (continuous_extMonomFrame r N ks))

private lemma frameSpan_extMonomFrame {r N : ℕ} :
    ∀ (a : List ℕ) (f : finiteOrthonormalFrame ℂ r N),
      frameSpan (extMonomFrame a f).toFullRankFrame =
        extMonomGrassmann a (frameSpan f.toFullRankFrame)
  | [], _ => by
      change (frameSpan _ : finiteGrassmannian ℂ 1 1) = _
      exact Subsingleton.elim _ _
  | k :: ks, f => by
      change frameSpan (kronFrame (extFrame k f) (extMonomFrame ks f)).toFullRankFrame =
        tensorGrassmann (extPowerGrassmann k (frameSpan f.toFullRankFrame))
          (extMonomGrassmann ks (frameSpan f.toFullRankFrame))
      rw [extPowerGrassmann_frameSpan k f, ← frameSpan_extMonomFrame ks f,
        tensorGrassmann_frameSpan]

private lemma extMonomFrame_smul {G : Type*} [Group G] {r N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (g : G) :
    ∀ (a : List ℕ) (f : finiteOrthonormalFrame ℂ r N),
      extMonomFrame a (ρ g • f) = unitaryExtMonom a ρ g • extMonomFrame a f
  | [], _ => by
      change standard ℂ (le_refl 1) =
        (1 : Matrix.unitaryGroup (Fin 1) ℂ) • standard ℂ (le_refl 1)
      simp
  | k :: ks, f => by
      simp only [extMonomFrame, unitaryExtMonom, extFrame_unitaryExtPower_smul,
        extMonomFrame_smul ρ g ks f, kronFrame_smul]
      rfl

private def polyBundleFrame {r N : ℕ} :
    (L : List (List ℕ)) → finiteOrthonormalFrame ℂ r N →
      finiteOrthonormalFrame ℂ (polyBundleRank r L) (polyBundleAmb N L)
  | [], _ => standard ℂ (le_refl 0)
  | a :: L, f => blockSumFrame (extMonomFrame a f) (polyBundleFrame L f)

private lemma continuous_polyBundleFrame (r N : ℕ) :
    ∀ L : List (List ℕ), Continuous (polyBundleFrame (r := r) (N := N) L)
  | [] => continuous_const
  | a :: L => continuous_blockSumFrame.comp
      ((continuous_extMonomFrame r N a).prodMk (continuous_polyBundleFrame r N L))

private lemma frameSpan_polyBundleFrame {r N : ℕ} :
    ∀ (L : List (List ℕ)) (f : finiteOrthonormalFrame ℂ r N),
      frameSpan (polyBundleFrame L f).toFullRankFrame =
        polyBundleGrassmann L (frameSpan f.toFullRankFrame)
  | [], _ => by
      change (frameSpan _ : finiteGrassmannian ℂ 0 0) = _
      exact Subsingleton.elim _ _
  | a :: L, f => by
      change frameSpan (blockSumFrame (extMonomFrame a f) (polyBundleFrame L f)).toFullRankFrame =
        finiteGrassmannian.blockSum (extMonomGrassmann a (frameSpan f.toFullRankFrame))
          (polyBundleGrassmann L (frameSpan f.toFullRankFrame))
      rw [frameSpan_blockSumFrame, frameSpan_extMonomFrame, frameSpan_polyBundleFrame L f]

private lemma polyBundleFrame_smul {G : Type*} [Group G] {r N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (g : G) :
    ∀ (L : List (List ℕ)) (f : finiteOrthonormalFrame ℂ r N),
      polyBundleFrame L (ρ g • f) = unitaryPolyBundle L ρ g • polyBundleFrame L f
  | [], _ => by
      change standard ℂ (le_refl 0) =
        (1 : Matrix.unitaryGroup (Fin 0) ℂ) • standard ℂ (le_refl 0)
      simp
  | a :: L, f => by
      simp only [polyBundleFrame, unitaryPolyBundle, extMonomFrame_smul,
        polyBundleFrame_smul ρ g L f, blockSumFrame_smul]
      rfl

private lemma grassmannHomotopic_of_frame_stage {G : Type*} [Group G] {r N M : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hM : 1 ≤ M)
    (V : C(ClassifyingStage G M, finiteGrassmannian ℂ r N))
    (F₁ : C(MilnorStage G M, finiteOrthonormalFrame ℂ r N))
    (hF₁ : ∀ (g : G) (x : MilnorStage G M), F₁ (g • x) = ρ g • F₁ x)
    (hV : ∀ x : MilnorStage G M,
      V (classifyingStageProj G M x) = frameSpan (F₁ x).toFullRankFrame) :
    GrassmannHomotopic V (unitaryStageGrassmann ρ hM) := by
  have h := grassmannHomotopic_of_same_equivariantFrame ρ F₁ (unitaryStageFrame ρ hM)
    hF₁ (fun g x ↦ unitaryStageFrame_smul ρ hM g x)
  have hL : V = classifyingStageLift
      ((⟨fun f ↦ frameSpan f.toFullRankFrame,
        continuous_frameSpan.comp continuous_toFullRankFrame⟩ :
        C(finiteOrthonormalFrame ℂ r N, finiteGrassmannian ℂ r N)).comp F₁)
      (fun g x ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF₁,
          frameSpan_toFullRankFrame_smul]) := by
    apply ContinuousMap.ext; intro b
    obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
    rw [classifyingStageLift_apply]; exact hV x
  have hR : unitaryStageGrassmann ρ hM = classifyingStageLift
      ((⟨fun f ↦ frameSpan f.toFullRankFrame,
        continuous_frameSpan.comp continuous_toFullRankFrame⟩ :
        C(finiteOrthonormalFrame ℂ r (M * r), finiteGrassmannian ℂ r (M * r))).comp
        (unitaryStageFrame ρ hM))
      (fun g x ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitaryStageFrame_smul,
          frameSpan_toFullRankFrame_smul]) := by
    apply ContinuousMap.ext; intro b
    obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
    rw [unitaryStageGrassmann_proj, classifyingStageLift_apply]; rfl
  rw [hL, hR]; exact h

/-- **Direct-Sum Compatibility on `ClassifyingStage`** (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryDirectSum {G : Type*} [Group G] {r₁ r₂ M : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (hM : 1 ≤ M) :
    GrassmannHomotopic
      (⟨fun b ↦ finiteGrassmannian.blockSum (unitaryStageGrassmann ρ₁ hM b)
          (unitaryStageGrassmann ρ₂ hM b),
        (continuous_blockSum (𝕜 := ℂ)).comp
          ((unitaryStageGrassmann ρ₁ hM).continuous.prodMk
            (unitaryStageGrassmann ρ₂ hM).continuous)⟩ :
        C(ClassifyingStage G M, finiteGrassmannian ℂ (r₁ + r₂) (M * r₁ + M * r₂)))
      (unitaryStageGrassmann (unitaryDirectSum ρ₁ ρ₂) hM) :=
  grassmannHomotopic_of_frame_stage (unitaryDirectSum ρ₁ ρ₂) hM _
    ⟨fun x ↦ blockSumFrame (unitaryStageFrame ρ₁ hM x) (unitaryStageFrame ρ₂ hM x),
      continuous_blockSumFrame.comp
        ((unitaryStageFrame ρ₁ hM).continuous.prodMk (unitaryStageFrame ρ₂ hM).continuous)⟩
    (fun g x ↦ by
      change blockSumFrame (unitaryStageFrame ρ₁ hM (g • x))
        (unitaryStageFrame ρ₂ hM (g • x)) = _
      rw [unitaryStageFrame_smul, unitaryStageFrame_smul, blockSumFrame_smul]; rfl)
    (fun x ↦ by
      change finiteGrassmannian.blockSum (unitaryStageGrassmann ρ₁ hM (classifyingStageProj G M x))
        (unitaryStageGrassmann ρ₂ hM (classifyingStageProj G M x)) = _
      rw [unitaryStageGrassmann_proj, unitaryStageGrassmann_proj]
      exact (frameSpan_blockSumFrame _ _).symm)

/-- **Tensor-Product Compatibility on `ClassifyingStage`** (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryTensor {G : Type*} [Group G] {r₁ r₂ M : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (hM : 1 ≤ M) :
    GrassmannHomotopic
      (⟨fun b ↦ tensorGrassmann (unitaryStageGrassmann ρ₁ hM b)
          (unitaryStageGrassmann ρ₂ hM b),
        (continuous_tensorGrassmann _ _ _ _).comp
          ((unitaryStageGrassmann ρ₁ hM).continuous.prodMk
            (unitaryStageGrassmann ρ₂ hM).continuous)⟩ :
        C(ClassifyingStage G M, finiteGrassmannian ℂ (r₁ * r₂) ((M * r₁) * (M * r₂))))
      (unitaryStageGrassmann (unitaryTensor ρ₁ ρ₂) hM) :=
  grassmannHomotopic_of_frame_stage (unitaryTensor ρ₁ ρ₂) hM _
    ⟨fun x ↦ kronFrame (unitaryStageFrame ρ₁ hM x) (unitaryStageFrame ρ₂ hM x),
      continuous_kronFrame.comp
        ((unitaryStageFrame ρ₁ hM).continuous.prodMk (unitaryStageFrame ρ₂ hM).continuous)⟩
    (fun g x ↦ by
      change kronFrame (unitaryStageFrame ρ₁ hM (g • x))
        (unitaryStageFrame ρ₂ hM (g • x)) = _
      rw [unitaryStageFrame_smul, unitaryStageFrame_smul, kronFrame_smul]; rfl)
    (fun x ↦ by
      change tensorGrassmann (unitaryStageGrassmann ρ₁ hM (classifyingStageProj G M x))
        (unitaryStageGrassmann ρ₂ hM (classifyingStageProj G M x)) = _
      rw [unitaryStageGrassmann_proj, unitaryStageGrassmann_proj]
      exact tensorGrassmann_frameSpan _ _)

/-- **Exterior-Power Compatibility on `ClassifyingStage`** (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryExtPower {G : Type*} [Group G] (k : ℕ) {r M : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hM : 1 ≤ M) :
    GrassmannHomotopic
      (⟨fun b ↦ extPowerGrassmann k (unitaryStageGrassmann ρ hM b),
        (continuous_extPowerGrassmann k r (M * r)).comp
          (unitaryStageGrassmann ρ hM).continuous⟩ :
        C(ClassifyingStage G M, finiteGrassmannian ℂ (r.choose k) ((M * r).choose k)))
      (unitaryStageGrassmann (unitaryExtPower k ρ) hM) :=
  grassmannHomotopic_of_frame_stage (unitaryExtPower k ρ) hM _
    ⟨fun x ↦ extFrame k (unitaryStageFrame ρ hM x),
      (continuous_extFrame k r (M * r)).comp (unitaryStageFrame ρ hM).continuous⟩
    (fun g x ↦ by
      change extFrame k (unitaryStageFrame ρ hM (g • x)) = _
      rw [unitaryStageFrame_smul, extFrame_unitaryExtPower_smul]; rfl)
    (fun x ↦ by
      change extPowerGrassmann k (unitaryStageGrassmann ρ hM (classifyingStageProj G M x)) = _
      rw [unitaryStageGrassmann_proj]
      exact extPowerGrassmann_frameSpan k _)

/-- **Polynomial-Bundle Compatibility on `ClassifyingStage`** (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryPolyBundle {G : Type*} [Group G] (L : List (List ℕ)) {r M : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hM : 1 ≤ M) :
    GrassmannHomotopic
      (⟨fun b ↦ polyBundleGrassmann L (unitaryStageGrassmann ρ hM b),
        (continuous_polyBundleGrassmann r (M * r) L).comp
          (unitaryStageGrassmann ρ hM).continuous⟩ :
        C(ClassifyingStage G M,
          finiteGrassmannian ℂ (polyBundleRank r L) (polyBundleAmb (M * r) L)))
      (unitaryStageGrassmann (unitaryPolyBundle L ρ) hM) :=
  grassmannHomotopic_of_frame_stage (unitaryPolyBundle L ρ) hM _
    ⟨fun x ↦ polyBundleFrame L (unitaryStageFrame ρ hM x),
      (continuous_polyBundleFrame r (M * r) L).comp (unitaryStageFrame ρ hM).continuous⟩
    (fun g x ↦ by
      change polyBundleFrame L (unitaryStageFrame ρ hM (g • x)) = _
      rw [unitaryStageFrame_smul, polyBundleFrame_smul]; rfl)
    (fun x ↦ by
      change polyBundleGrassmann L (unitaryStageGrassmann ρ hM (classifyingStageProj G M x)) = _
      rw [unitaryStageGrassmann_proj]
      exact (frameSpan_polyBundleFrame L _).symm)

/-- **Trivial Line Representation Compatibility**: `unitaryStageGrassmann (unitaryTrivOne G)` is
`GrassmannHomotopic` to the constant `1`-plane `⊤ : Gr_1(ℂ^1)` (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryTrivOne (G : Type*) [Group G] {M : ℕ} (hM : 1 ≤ M) :
    GrassmannHomotopic
      (ContinuousMap.const (ClassifyingStage G M)
        (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1))
      (unitaryStageGrassmann (unitaryTrivOne G) hM) :=
  grassmannHomotopic_of_frame_stage (unitaryTrivOne G) hM _
    (ContinuousMap.const _ (standard ℂ (le_refl 1)))
    (fun _ _ ↦ by
      change standard ℂ (le_refl 1) =
        (1 : Matrix.unitaryGroup (Fin 1) ℂ) • standard ℂ (le_refl 1)
      simp)
    (fun _ ↦ Subsingleton.elim _ _)

/-- **Finite-Stage Conjugacy Homotopy** inside `Gr_r(ℂ^{M * r})` for unitarily conjugate
representations (`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryStage_of_conj {G : Type*} [Group G] {r M : ℕ}
    (ρ₁ ρ₂ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hM : 1 ≤ M)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (hconj : ∀ g : G, ρ₂ g = U * ρ₁ g * U⁻¹) :
    GrassmannHomotopic (unitaryStageGrassmann ρ₁ hM) (unitaryStageGrassmann ρ₂ hM) := by
  obtain ⟨γ⟩ := (inferInstance : PathConnectedSpace (Matrix.unitaryGroup (Fin r) ℂ)).joined 1 U
  let H_tot : I × MilnorStage G M → finiteGrassmannian ℂ r (M * r) := fun p ↦
    frameSpan (milnorFrameAt ρ₁ (γ p.1) M (milnorStageIncl G M p.2)
      (milnorStageIncl_support_lt M p.2)).toFullRankFrame
  have hH_cont : Continuous H_tot := by
    classical
    have hcomp : Continuous fun p : I × (indexedJoin fun _ : Fin M ↦ G).Realization ↦
        H_tot (p.1, ⟨p.2⟩) := by
      rw [AbstractSimplicialComplex.continuous_prod_iff_faceInclusion]
      intro τ
      let Fτ : I × StandardSimplex τ.1 → finiteOrthonormalFrame ℂ r (M * r) := fun p ↦
        milnorFrameAt ρ₁ (γ p.1) M (milnorStageIncl G M ⟨faceInclusion _ τ p.2⟩)
          (milnorStageIncl_support_lt M ⟨faceInclusion _ τ p.2⟩)
      have hFτ_cont : Continuous Fτ := by
        refine Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun q ↦ ?_) _
        set i := (finProdFinEquiv.symm q).1
        set b := (finProdFinEquiv.symm q).2
        have hsupp_sub (y : StandardSimplex τ.1) :
            (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1.support ⊆ τ.1 := by
          intro v hv
          by_contra hvnot
          have hset : y.1 ∈ {z : (Σ _ : Fin M, G) →₀ ℝ | z v = 0} :=
            convexHull_min (by
              rintro z hz
              simp only [Finset.coe_image, Set.mem_image] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              exact Finsupp.single_eq_of_ne (fun h : v = w ↦ hvnot (h ▸ hw)))
              (by
                intro u₁ hu₁ u₂ hu₂ s t _ _ _
                simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply] at hu₁ hu₂ ⊢
                rw [hu₁, hu₂]; ring) y.2
          have h0 : (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1 v = 0 := by
            rw [faceInclusion_val]; exact hset
          exact Finsupp.mem_support_iff.mp hv h0
        have hEq : (fun p : I × StandardSimplex τ.1 ↦ (Fτ p).1 a q) =
            fun p ↦ ∑ v ∈ τ.1, if v.1 = i then
              ((Real.sqrt ((faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ p.2).1 v) : ℝ) : ℂ) *
                ((ρ₁ v.2 * (γ p.1)⁻¹).1 a b) else 0 := funext fun p ↦ by
          set x := faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ p.2
          let f : (Σ _ : Fin M, G) → Σ _ : ℕ, G := fun v ↦ ⟨v.1.1, v.2⟩
          have hf_inj : Function.Injective f := fun v w h ↦ by
            cases v; cases w; simp only [f, Sigma.mk.injEq] at h
            rcases h with ⟨h1, h2⟩
            have h1' : _ = _ := Fin.ext h1; subst h1'
            exact Sigma.ext rfl h2
          have hsupp : (milnorStageIncl G M ⟨x⟩).1.support = x.1.support.image f := by
            rw [milnorStageIncl_val]
            exact support_mapDomain_of_injOn x.1 hf_inj.injOn
          change ∑ w ∈ (milnorStageIncl G M ⟨x⟩).1.support, _ = _
          rw [hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
          have hterm : ∀ v ∈ x.1.support,
              (if (f v).1 = i.1 then ((Real.sqrt ((milnorStageIncl G M ⟨x⟩).1 (f v)) : ℝ) : ℂ) *
                ((ρ₁ (f v).2 * (γ p.1)⁻¹).1 a b) else 0) =
              if v.1 = i then ((Real.sqrt (x.1 v) : ℝ) : ℂ) *
                ((ρ₁ v.2 * (γ p.1)⁻¹).1 a b) else 0 := fun v hv ↦ by
            have hvval : (milnorStageIncl G M ⟨x⟩).1 (f v) = x.1 v := by
              rw [milnorStageIncl_val]; exact mapDomain_apply_of_injOn x.1 hf_inj.injOn v hv
            rw [hvval]
            have hiff : (f v).1 = i.1 ↔ v.1 = i := by simp [f, Fin.ext_iff]
            simp only [f, hiff]
          rw [Finset.sum_congr rfl hterm]
          exact Finset.sum_subset (hsupp_sub p.2) fun v _ hvnot ↦ by
            have h0 : x.1 v = 0 := Finsupp.notMem_support_iff.mp hvnot
            rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, ite_self]
        change Continuous fun p : I × StandardSimplex τ.1 ↦ (Fτ p).1 a q
        rw [hEq]
        have hSumCont : ∀ (s : Finset (Σ _ : Fin M, G))
            (f : (Σ _ : Fin M, G) → I × StandardSimplex τ.1 → ℂ),
            (∀ v ∈ s, Continuous (f v)) → Continuous fun p ↦ ∑ v ∈ s, f v p := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using continuous_const
          | insert v s hv ih =>
            exact ((hf v (Finset.mem_insert_self _ _)).add
              (ih fun w hw ↦ hf w (Finset.mem_insert_of_mem hw))).congr fun p ↦ by
                change f v p + ∑ w ∈ s, f w p = ∑ w ∈ insert v s, f w p
                exact (Finset.sum_insert (f := fun w ↦ f w p) hv).symm
        refine hSumCont τ.1 _ fun v _ ↦ ?_
        by_cases hvi : v.1 = i
        · simp only [hvi, ↓reduceIte]
          have hcoord : Continuous fun p : I × StandardSimplex τ.1 ↦
              (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ p.2).1 v :=
            (continuous_apply v).comp
              ((continuous_realization_coe _).comp
                ((continuous_faceInclusion _ τ).comp continuous_snd))
          have hmat : Continuous fun p : I × StandardSimplex τ.1 ↦
              (ρ₁ v.2 * (γ p.1)⁻¹).1 a b := by
            have hEqMat : (fun p : I × StandardSimplex τ.1 ↦ (ρ₁ v.2 * (γ p.1)⁻¹).1 a b) =
                fun p ↦ ∑ c : Fin r, (ρ₁ v.2).1 a c * star ((γ p.1).1 b c) := funext fun p ↦ by
              change ((ρ₁ v.2).1 * (γ p.1).1ᴴ) a b = _
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [hEqMat]
            have hFinCont : ∀ (s : Finset (Fin r)) (f : Fin r → I × StandardSimplex τ.1 → ℂ),
                (∀ c ∈ s, Continuous (f c)) → Continuous fun p ↦ ∑ c ∈ s, f c p := by
              intro s f hf
              induction s using Finset.induction_on with
              | empty => simpa only [Finset.sum_empty] using continuous_const
              | insert c s hc ih =>
                exact ((hf c (Finset.mem_insert_self _ _)).add
                  (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))).congr fun p ↦ by
                    change f c p + ∑ d ∈ s, f d p = ∑ d ∈ insert c s, f d p
                    exact (Finset.sum_insert (f := fun d ↦ f d p) hc).symm
            have hMcont : Continuous fun p : I × StandardSimplex τ.1 ↦ (γ p.1).1 :=
              continuous_subtype_val.comp (γ.continuous.comp continuous_fst)
            refine hFinCont Finset.univ _ fun c _ ↦ continuous_const.mul (continuous_star.comp ?_)
            exact (continuous_apply c).comp ((continuous_apply b).comp hMcont)
          exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcoord)).mul hmat
        · simp only [hvi, ↓reduceIte]; exact continuous_const
      exact (continuous_frameSpan.comp continuous_toFullRankFrame).comp hFτ_cont
    exact (hcomp.comp (continuous_fst.prodMk
      ((milnorStageHomeomorph G M).continuous.comp continuous_snd))).congr fun ⟨_, ⟨_⟩⟩ ↦ rfl
  have hH_inv (t : I) (g : G) (x : MilnorStage G M) : H_tot (t, g • x) = H_tot (t, x) := by
    have h1 : milnorStageIncl G M (g • x) = g • milnorStageIncl G M x :=
      milnorStageIncl_smul M g x
    have h2 := milnorFrameAt_smul ρ₁ (γ t) M g (milnorStageIncl G M x)
      (milnorStageIncl_support_lt M x) (by rw [← h1]; exact milnorStageIncl_support_lt M (g • x))
    have h3 : milnorFrameAt ρ₁ (γ t) M (milnorStageIncl G M (g • x))
        (milnorStageIncl_support_lt M (g • x)) =
        ρ₁ g • milnorFrameAt ρ₁ (γ t) M (milnorStageIncl G M x)
          (milnorStageIncl_support_lt M x) := by
      have h4 : milnorFrameAt ρ₁ (γ t) M (milnorStageIncl G M (g • x))
          (milnorStageIncl_support_lt M (g • x)) =
          milnorFrameAt ρ₁ (γ t) M (g • milnorStageIncl G M x)
            (by rw [← h1]; exact milnorStageIncl_support_lt M (g • x)) := by
        apply Subtype.ext; funext a p
        change milnorRowMatrix ρ₁ (γ t) M (milnorStageIncl G M (g • x)) a p =
          milnorRowMatrix ρ₁ (γ t) M (g • milnorStageIncl G M x) a p
        rw [h1]
      exact h4.trans h2
    change frameSpan (milnorFrameAt ρ₁ (γ t) M (milnorStageIncl G M (g • x)) _).toFullRankFrame = _
    rw [h3, frameSpan_toFullRankFrame_smul]
  let Hfun : I × ClassifyingStage G M → finiteGrassmannian ℂ r (M * r) := fun p ↦
    classifyingStageLift
      ⟨fun x ↦ H_tot (p.1, x), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
      (hH_inv p.1) p.2
  have hHfun_proj (t : I) (x : MilnorStage G M) :
      Hfun (t, classifyingStageProj G M x) = H_tot (t, x) :=
    classifyingStageLift_apply _ _ x
  refine GrassmannHomotopic.of_homotopic ⟨{
    toFun := Hfun
    continuous_toFun :=
      (isQuotientMap_classifyingStageProj G M).continuous_lift_prod_right
        (hH_cont.congr fun p ↦ (hHfun_proj p.1 p.2).symm)
    map_zero_left := fun b ↦ by
      obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
      rw [hHfun_proj]
      simp only [H_tot, γ.source]
      exact (unitaryStageGrassmann_proj ρ₁ hM x).symm
    map_one_left := fun b ↦ by
      obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
      rw [hHfun_proj, unitaryStageGrassmann_proj]
      simp only [H_tot, γ.target]
      have hF : milnorFrameAt ρ₁ U M (milnorStageIncl G M x) (milnorStageIncl_support_lt M x) =
          U⁻¹ • milnorFrameAt ρ₂ 1 M (milnorStageIncl G M x) (milnorStageIncl_support_lt M x) := by
        apply Subtype.ext; funext a p
        set y := milnorStageIncl G M x
        change ∑ v ∈ y.1.support, (if v.1 = (finProdFinEquiv.symm p).1.1 then
            ((Real.sqrt (y.1 v) : ℝ) : ℂ) *
              ((ρ₁ v.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2) else 0) =
          (∑ c : Fin r, (U⁻¹).1 a c • milnorRowMatrix ρ₂ 1 M y c) p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, milnorRowMatrix_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvi : v.1 = (finProdFinEquiv.symm p).1.1
        · have hmul : U⁻¹ * ρ₂ v.2 = ρ₁ v.2 * U⁻¹ := by rw [hconj v.2]; group
          have hent : (ρ₁ v.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2 =
              ∑ c : Fin r, (U⁻¹).1 a c * (ρ₂ v.2).1 c (finProdFinEquiv.symm p).2 := by
            rw [← hmul, Submonoid.coe_mul, Matrix.mul_apply]
          simp only [hvi, ↓reduceIte, mul_one, inv_one, hent, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        · simp only [hvi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [hF, frameSpan_toFullRankFrame_smul]; rfl }⟩

/-- `unitaryStageGrassmann` respects `unitaryCast` via `GrassmannHomotopic`
(`\label{thm:sct-sbh-ops}`). -/
theorem grassmannHomotopic_unitaryStage_unitaryCast {G : Type*} [Group G] {r₁ r₂ M : ℕ}
    (h : r₁ = r₂) (ρ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (hM : 1 ≤ M) :
    GrassmannHomotopic (unitaryStageGrassmann (unitaryCast h ρ) hM)
      (unitaryStageGrassmann ρ hM) := by
  subst h
  rw [unitaryCast_rfl]; exact GrassmannHomotopic.refl _

end EquivariantFrames

/-! ### 3. Stable Virtual-Bundle Cancellation and Brauer Compatibility -/

section VirtualCancellation

/-- **General Stable Virtual-Bundle Cancellation**: if `A₁ ⊕ B₂` and `A₂ ⊕ B₁` are
`GrassmannHomotopic`, then `A₁ ⊕ B₁ᗮ` and `A₂ ⊕ B₂ᗮ` are homotopic in `complexBU`
(`\label{thm:sct-sbh-vcancel}`). -/
theorem homotopic_virtual_of_grassmannHomotopic_sum {B : Type*} [TopologicalSpace B]
    {a₁ M₁ b₁ N₁ a₂ M₂ b₂ N₂ : ℕ}
    (ha₁ : a₁ ≤ M₁) (hb₁ : b₁ ≤ N₁) (ha₂ : a₂ ≤ M₂) (hb₂ : b₂ ≤ N₂)
    (A₁ : C(B, finiteGrassmannian ℂ a₁ M₁)) (B₁ : C(B, finiteGrassmannian ℂ b₁ N₁))
    (A₂ : C(B, finiteGrassmannian ℂ a₂ M₂)) (B₂ : C(B, finiteGrassmannian ℂ b₂ N₂))
    (hSum : GrassmannHomotopic
      (⟨fun x ↦ finiteGrassmannian.blockSum (A₁ x) (B₂ x),
        (continuous_blockSum (𝕜 := ℂ)).comp (A₁.continuous.prodMk B₂.continuous)⟩ :
        C(B, finiteGrassmannian ℂ (a₁ + b₂) (M₁ + N₂)))
      (⟨fun x ↦ finiteGrassmannian.blockSum (A₂ x) (B₁ x),
        (continuous_blockSum (𝕜 := ℂ)).comp (A₂.continuous.prodMk B₁.continuous)⟩ :
        C(B, finiteGrassmannian ℂ (a₂ + b₁) (M₂ + N₁)))) :
    let V₁ : C(B, finiteGrassmannian ℂ (a₁ + (N₁ - b₁)) (M₁ + N₁)) :=
      ⟨fun x ↦ finiteGrassmannian.blockSum (A₁ x) (orthoComplement (B₁ x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (A₁.continuous.prodMk ((continuous_orthoComplement b₁ N₁).comp B₁.continuous))⟩
    let V₂ : C(B, finiteGrassmannian ℂ (a₂ + (N₂ - b₂)) (M₂ + N₂)) :=
      ⟨fun x ↦ finiteGrassmannian.blockSum (A₂ x) (orthoComplement (B₂ x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (A₂.continuous.prodMk ((continuous_orthoComplement b₂ N₂).comp B₂.continuous))⟩
    ((grassmannToComplexBU (by omega : a₁ + (N₁ - b₁) ≤ M₁ + N₁)).comp V₁).Homotopic
      ((grassmannToComplexBU (by omega : a₂ + (N₂ - b₂) ≤ M₂ + N₂)).comp V₂) := by
  intro V₁ V₂
  let B₁O : C(B, finiteGrassmannian ℂ (N₁ - b₁) N₁) :=
    ⟨fun x ↦ orthoComplement (B₁ x), (continuous_orthoComplement b₁ N₁).comp B₁.continuous⟩
  let B₂O : C(B, finiteGrassmannian ℂ (N₂ - b₂) N₂) :=
    ⟨fun x ↦ orthoComplement (B₂ x), (continuous_orthoComplement b₂ N₂).comp B₂.continuous⟩
  let BO : C(B, finiteGrassmannian ℂ ((N₁ - b₁) + (N₂ - b₂)) (N₁ + N₂)) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (B₁O x) (B₂O x),
      (continuous_blockSum (𝕜 := ℂ)).comp (B₁O.continuous.prodMk B₂O.continuous)⟩
  have hAdd := hSum.blockSum (GrassmannHomotopic.refl BO)
  have hBU := homotopic_grassmannToComplexBU_of_grassmannHomotopic
    (by omega : (a₁ + b₂) + ((N₁ - b₁) + (N₂ - b₂)) ≤ (M₁ + N₂) + (N₁ + N₂))
    (by omega : (a₂ + b₁) + ((N₁ - b₁) + (N₂ - b₂)) ≤ (M₂ + N₁) + (N₁ + N₂)) hAdd
  let B₂B₂O : C(B, finiteGrassmannian ℂ (b₂ + (N₂ - b₂)) (N₂ + N₂)) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (B₂ x) (B₂O x),
      (continuous_blockSum (𝕜 := ℂ)).comp (B₂.continuous.prodMk B₂O.continuous)⟩
  let Lrearr : C(B, finiteGrassmannian ℂ ((a₁ + (N₁ - b₁)) + (b₂ + (N₂ - b₂)))
      ((M₁ + N₁) + (N₂ + N₂))) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (V₁ x) (B₂B₂O x),
      (continuous_blockSum (𝕜 := ℂ)).comp (V₁.continuous.prodMk B₂B₂O.continuous)⟩
  have hL_eq : GrassmannEquiv
      (fun x ↦ finiteGrassmannian.blockSum (finiteGrassmannian.blockSum (A₁ x) (B₂ x)) (BO x))
      Lrearr :=
    (grassmannEquiv_blockSum_assoc A₁ B₂ BO).trans
      (((GrassmannEquiv.refl A₁).blockSum
        ((grassmannEquiv_blockSum_assoc B₂ B₁O B₂O).symm.trans
          (((grassmannEquiv_blockSum_comm B₂ B₁O).blockSum (GrassmannEquiv.refl B₂O)).trans
            (grassmannEquiv_blockSum_assoc B₁O B₂ B₂O)))).trans
        (grassmannEquiv_blockSum_assoc A₁ B₁O B₂B₂O).symm)
  obtain ⟨Wc₂, ⟨H₂⟩⟩ := exists_const_homotopic_blockSum_orthoComplement hb₂ B₂
  have hL_const : Lrearr.Homotopic
      ⟨fun x ↦ finiteGrassmannian.blockSum (V₁ x) Wc₂,
        (continuous_blockSum (𝕜 := ℂ)).comp (V₁.continuous.prodMk continuous_const)⟩ :=
    ⟨{ toFun := fun p ↦ finiteGrassmannian.blockSum (V₁ p.2) (H₂ p)
       continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
         ((V₁.continuous.comp continuous_snd).prodMk H₂.continuous)
       map_zero_left := fun x ↦ by simp [Lrearr, B₂B₂O, B₂O, H₂.apply_zero]
       map_one_left := fun x ↦ by simp [H₂.apply_one] }⟩
  have hL_to_V₁ :
      ((grassmannToComplexBU (by omega : (a₁ + b₂) + ((N₁ - b₁) + (N₂ - b₂)) ≤
        (M₁ + N₂) + (N₁ + N₂))).comp
        ⟨fun x ↦ finiteGrassmannian.blockSum (finiteGrassmannian.blockSum (A₁ x) (B₂ x)) (BO x),
          (continuous_blockSum (𝕜 := ℂ)).comp
            (((continuous_blockSum (𝕜 := ℂ)).comp (A₁.continuous.prodMk B₂.continuous)).prodMk
              BO.continuous)⟩).Homotopic
      ((grassmannToComplexBU (by omega : a₁ + (N₁ - b₁) ≤ M₁ + N₁)).comp V₁) :=
    (homotopic_grassmannToComplexBU_of_embed _ _ _ Lrearr hL_eq.toEmbed).trans
      (((ContinuousMap.Homotopic.refl _).comp hL_const).trans
        (homotopic_grassmannToComplexBU_blockSum_const (by omega) (by omega) V₁ Wc₂))
  let B₁B₁O : C(B, finiteGrassmannian ℂ (b₁ + (N₁ - b₁)) (N₁ + N₁)) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (B₁ x) (B₁O x),
      (continuous_blockSum (𝕜 := ℂ)).comp (B₁.continuous.prodMk B₁O.continuous)⟩
  let Rrearr : C(B, finiteGrassmannian ℂ ((a₂ + (N₂ - b₂)) + (b₁ + (N₁ - b₁)))
      ((M₂ + N₂) + (N₁ + N₁))) :=
    ⟨fun x ↦ finiteGrassmannian.blockSum (V₂ x) (B₁B₁O x),
      (continuous_blockSum (𝕜 := ℂ)).comp (V₂.continuous.prodMk B₁B₁O.continuous)⟩
  have hR_eq : GrassmannEquiv
      (fun x ↦ finiteGrassmannian.blockSum (finiteGrassmannian.blockSum (A₂ x) (B₁ x)) (BO x))
      Rrearr :=
    (grassmannEquiv_blockSum_assoc A₂ B₁ BO).trans
      (((GrassmannEquiv.refl A₂).blockSum
        ((grassmannEquiv_blockSum_assoc B₁ B₁O B₂O).symm.trans
          (grassmannEquiv_blockSum_comm B₁B₁O B₂O))).trans
        (grassmannEquiv_blockSum_assoc A₂ B₂O B₁B₁O).symm)
  obtain ⟨Wc₁, ⟨H₁⟩⟩ := exists_const_homotopic_blockSum_orthoComplement hb₁ B₁
  have hR_const : Rrearr.Homotopic
      ⟨fun x ↦ finiteGrassmannian.blockSum (V₂ x) Wc₁,
        (continuous_blockSum (𝕜 := ℂ)).comp (V₂.continuous.prodMk continuous_const)⟩ :=
    ⟨{ toFun := fun p ↦ finiteGrassmannian.blockSum (V₂ p.2) (H₁ p)
       continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
         ((V₂.continuous.comp continuous_snd).prodMk H₁.continuous)
       map_zero_left := fun x ↦ by simp [Rrearr, B₁B₁O, B₁O, H₁.apply_zero]
       map_one_left := fun x ↦ by simp [H₁.apply_one] }⟩
  have hR_to_V₂ :
      ((grassmannToComplexBU (by omega : (a₂ + b₁) + ((N₁ - b₁) + (N₂ - b₂)) ≤
        (M₂ + N₁) + (N₁ + N₂))).comp
        ⟨fun x ↦ finiteGrassmannian.blockSum (finiteGrassmannian.blockSum (A₂ x) (B₁ x)) (BO x),
          (continuous_blockSum (𝕜 := ℂ)).comp
            (((continuous_blockSum (𝕜 := ℂ)).comp (A₂.continuous.prodMk B₁.continuous)).prodMk
              BO.continuous)⟩).Homotopic
      ((grassmannToComplexBU (by omega : a₂ + (N₂ - b₂) ≤ M₂ + N₂)).comp V₂) :=
    (homotopic_grassmannToComplexBU_of_embed _ _ _ Rrearr hR_eq.toEmbed).trans
      (((ContinuousMap.Homotopic.refl _).comp hR_const).trans
        (homotopic_grassmannToComplexBU_blockSum_const (by omega) (by omega) V₂ Wc₁))
  exact hL_to_V₁.symm.trans (hBU.trans hR_to_V₂)

/-- Virtual Grassmannian map `V_{ρPos} ⊕ V_{ρNeg}ᗮ` on `ClassifyingStage G M`
(`\label{def:sct-sbh-vstage}`). -/
def virtualStageGrassmann {G : Type*} [Group G] {rPos rNeg M : ℕ}
    (ρPos : G →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : G →* Matrix.unitaryGroup (Fin rNeg) ℂ) (hM : 1 ≤ M) :
    C(ClassifyingStage G M,
      finiteGrassmannian ℂ (rPos + (M * rNeg - rNeg)) (M * rPos + M * rNeg)) :=
  ⟨fun b ↦ finiteGrassmannian.blockSum (unitaryStageGrassmann ρPos hM b)
      (orthoComplement (unitaryStageGrassmann ρNeg hM b)),
    (continuous_blockSum (𝕜 := ℂ)).comp
      ((unitaryStageGrassmann ρPos hM).continuous.prodMk
        ((continuous_orthoComplement rNeg (M * rNeg)).comp
          (unitaryStageGrassmann ρNeg hM).continuous))⟩

/-- Virtual classifying map `B_M G → complexBU` associated to a unitary pair `(ρPos, ρNeg)`
(`\label{def:sct-sbh-vstage}`). -/
def virtualStageToComplexBU {G : Type*} [Group G] {rPos rNeg M : ℕ}
    (ρPos : G →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : G →* Matrix.unitaryGroup (Fin rNeg) ℂ) (hM : 1 ≤ M) :
    C(ClassifyingStage G M, complexBU) :=
  (grassmannToComplexBU (by
    have h1 : rPos ≤ M * rPos := Nat.le_mul_of_pos_left rPos hM
    have h2 : rNeg ≤ M * rNeg := Nat.le_mul_of_pos_left rNeg hM
    omega)).comp (virtualStageGrassmann ρPos ρNeg hM)

/-- Stage compatibility of `virtualStageToComplexBU` along `classifyingStageStep`
(`\label{thm:sct-sbh-vstage}`). -/
theorem homotopic_virtualStageToComplexBU_step {G : Type*} [Group G] {rPos rNeg M N : ℕ}
    (ρPos : G →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : G →* Matrix.unitaryGroup (Fin rNeg) ℂ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ((virtualStageToComplexBU ρPos ρNeg (hM.trans hMN)).comp
      (classifyingStageStep G hMN)).Homotopic (virtualStageToComplexBU ρPos ρNeg hM) := by
  have h1 : GrassmannEmbed (unitaryStageGrassmann ρPos hM)
      ((unitaryStageGrassmann ρPos (hM.trans hMN)).comp (classifyingStageStep G hMN)) := by
    rw [unitaryStageGrassmann_comp_step ρPos hM hMN]
    exact ⟨⟨Fin.castLE (Nat.mul_le_mul_right rPos hMN), Fin.castLE_injective _⟩,
      fun b ↦ coe_ambientInclusion _ _⟩
  have h2 : GrassmannEmbed (unitaryStageGrassmann ρNeg hM)
      ((unitaryStageGrassmann ρNeg (hM.trans hMN)).comp (classifyingStageStep G hMN)) := by
    rw [unitaryStageGrassmann_comp_step ρNeg hM hMN]
    exact ⟨⟨Fin.castLE (Nat.mul_le_mul_right rNeg hMN), Fin.castLE_injective _⟩,
      fun b ↦ coe_ambientInclusion _ _⟩
  exact homotopic_virtual_of_grassmannHomotopic_sum
    (Nat.le_mul_of_pos_left rPos (hM.trans hMN)) (Nat.le_mul_of_pos_left rNeg (hM.trans hMN))
    (Nat.le_mul_of_pos_left rPos hM) (Nat.le_mul_of_pos_left rNeg hM)
    ((unitaryStageGrassmann ρPos (hM.trans hMN)).comp (classifyingStageStep G hMN))
    ((unitaryStageGrassmann ρNeg (hM.trans hMN)).comp (classifyingStageStep G hMN))
    (unitaryStageGrassmann ρPos hM) (unitaryStageGrassmann ρNeg hM)
    ((GrassmannHomotopic.of_embed h1).symm.blockSum (GrassmannHomotopic.of_embed h2))

/-- **Virtual Pair Stabilization Compatibility**: Brauer unitary pairs for `GL_N(Fq)` and
`GL_{N+1}(Fq)` induce homotopic maps `B_M(GL_N(Fq)) → complexBU` along `stabilizeGLHom`
(`\label{thm:sct-sbh-brauer-compat}`). -/
theorem homotopic_virtualStage_stabilize (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos₁ rNeg₁ rPos₂ rNeg₂ M : ℕ} (hM : 1 ≤ M)
    (ρPos₁ : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos₁) ℂ)
    (ρNeg₁ : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg₁) ℂ)
    (hdiff₁ : unitaryChar ρPos₁ - unitaryChar ρNeg₁ = brauerChar Fq N)
    (ρPos₂ : GL (Fin (N + 1)) Fq →* Matrix.unitaryGroup (Fin rPos₂) ℂ)
    (ρNeg₂ : GL (Fin (N + 1)) Fq →* Matrix.unitaryGroup (Fin rNeg₂) ℂ)
    (hdiff₂ : unitaryChar ρPos₂ - unitaryChar ρNeg₂ = brauerChar Fq (N + 1)) :
    ((virtualStageToComplexBU ρPos₂ ρNeg₂ hM).comp
      (classifyingStageMap (Iwasawa.SouleChern.Simplicial.stabilizeGLHom Fq N) M)).Homotopic
      (virtualStageToComplexBU ρPos₁ ρNeg₁ hM) := by
  obtain ⟨hdim, U, hU⟩ :=
    brauerUnitaryPair_stabilize_conj Fq N ρPos₁ ρNeg₁ hdiff₁ ρPos₂ ρNeg₂ hdiff₂
  set stab := Iwasawa.SouleChern.Simplicial.stabilizeGLHom Fq N
  let P₂ : C(ClassifyingStage (GL (Fin N) Fq) M, finiteGrassmannian ℂ rPos₂ (M * rPos₂)) :=
    unitaryStageGrassmann (ρPos₂.comp stab) hM
  let N₂ : C(ClassifyingStage (GL (Fin N) Fq) M, finiteGrassmannian ℂ rNeg₂ (M * rNeg₂)) :=
    unitaryStageGrassmann (ρNeg₂.comp stab) hM
  let P₁ : C(ClassifyingStage (GL (Fin N) Fq) M, finiteGrassmannian ℂ rPos₁ (M * rPos₁)) :=
    unitaryStageGrassmann ρPos₁ hM
  let N₁ : C(ClassifyingStage (GL (Fin N) Fq) M, finiteGrassmannian ℂ rNeg₁ (M * rNeg₁)) :=
    unitaryStageGrassmann ρNeg₁ hM
  let C₁ : C(ClassifyingStage (GL (Fin N) Fq) M, finiteGrassmannian ℂ 1 1) :=
    ContinuousMap.const _ ⟨⊤, by simp⟩
  have h1 : GrassmannHomotopic
      (⟨fun b ↦ finiteGrassmannian.blockSum (P₂ b) (N₁ b),
        (continuous_blockSum (𝕜 := ℂ)).comp (P₂.continuous.prodMk N₁.continuous)⟩ :
        C(_, finiteGrassmannian ℂ (rPos₂ + rNeg₁) (M * rPos₂ + M * rNeg₁)))
      (⟨fun b ↦ finiteGrassmannian.blockSum
          (finiteGrassmannian.blockSum (N₂ b) (P₁ b)) (C₁ b),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (((continuous_blockSum (𝕜 := ℂ)).comp (N₂.continuous.prodMk P₁.continuous)).prodMk
            C₁.continuous)⟩ :
        C(_, finiteGrassmannian ℂ (rNeg₂ + rPos₁ + 1) (M * rNeg₂ + M * rPos₁ + 1))) :=
    (grassmannHomotopic_unitaryDirectSum (ρPos₂.comp stab) ρNeg₁ hM).trans
      ((grassmannHomotopic_unitaryStage_unitaryCast hdim _ hM).symm.trans
        ((grassmannHomotopic_unitaryStage_of_conj _ _ hM U hU).trans
          ((grassmannHomotopic_unitaryDirectSum
              (unitaryDirectSum (ρNeg₂.comp stab) ρPos₁) (unitaryTrivOne _) hM).symm.trans
            ((grassmannHomotopic_unitaryDirectSum (ρNeg₂.comp stab) ρPos₁ hM).symm.blockSum
              (grassmannHomotopic_unitaryTrivOne _ hM).symm))))
  let P₁C₁ : C(ClassifyingStage (GL (Fin N) Fq) M,
      finiteGrassmannian ℂ (rPos₁ + 1) (M * rPos₁ + 1)) :=
    ⟨fun b ↦ finiteGrassmannian.blockSum (P₁ b) (C₁ b),
      (continuous_blockSum (𝕜 := ℂ)).comp (P₁.continuous.prodMk C₁.continuous)⟩
  have h2 : GrassmannHomotopic
      (⟨fun b ↦ finiteGrassmannian.blockSum
          (finiteGrassmannian.blockSum (N₂ b) (P₁ b)) (C₁ b),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (((continuous_blockSum (𝕜 := ℂ)).comp (N₂.continuous.prodMk P₁.continuous)).prodMk
            C₁.continuous)⟩ :
        C(_, finiteGrassmannian ℂ (rNeg₂ + rPos₁ + 1) (M * rNeg₂ + M * rPos₁ + 1)))
      (⟨fun b ↦ finiteGrassmannian.blockSum (P₁C₁ b) (N₂ b),
        (continuous_blockSum (𝕜 := ℂ)).comp (P₁C₁.continuous.prodMk N₂.continuous)⟩ :
        C(_, finiteGrassmannian ℂ ((rPos₁ + 1) + rNeg₂) ((M * rPos₁ + 1) + M * rNeg₂))) :=
    GrassmannHomotopic.of_equiv
      ((grassmannEquiv_blockSum_assoc N₂ P₁ C₁).trans (grassmannEquiv_blockSum_comm N₂ P₁C₁))
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum
    (Nat.le_mul_of_pos_left rPos₂ hM) (Nat.le_mul_of_pos_left rNeg₂ hM)
    (by have := Nat.le_mul_of_pos_left rPos₁ hM; omega : rPos₁ + 1 ≤ M * rPos₁ + 1)
    (Nat.le_mul_of_pos_left rNeg₁ hM) P₂ N₂ P₁C₁ N₁ (h1.trans h2)
  have hLHS : (virtualStageToComplexBU ρPos₂ ρNeg₂ hM).comp (classifyingStageMap stab M) =
      (grassmannToComplexBU (by
        have h1' := Nat.le_mul_of_pos_left rPos₂ hM
        have h2' := Nat.le_mul_of_pos_left rNeg₂ hM; omega)).comp
      ⟨fun b ↦ finiteGrassmannian.blockSum (P₂ b) (orthoComplement (N₂ b)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (P₂.continuous.prodMk ((continuous_orthoComplement _ _).comp N₂.continuous))⟩ := by
    apply ContinuousMap.ext; intro b
    change grassmannToComplexBU _ (finiteGrassmannian.blockSum
      ((unitaryStageGrassmann ρPos₂ hM).comp (classifyingStageMap stab M) b)
      (orthoComplement ((unitaryStageGrassmann ρNeg₂ hM).comp (classifyingStageMap stab M) b))) = _
    rw [unitaryStageGrassmann_comp_map, unitaryStageGrassmann_comp_map]; rfl
  rw [hLHS]
  let N₁O : C(ClassifyingStage (GL (Fin N) Fq) M,
      finiteGrassmannian ℂ (M * rNeg₁ - rNeg₁) (M * rNeg₁)) :=
    ⟨fun b ↦ orthoComplement (N₁ b), (continuous_orthoComplement _ _).comp N₁.continuous⟩
  have hDrop : GrassmannEquiv
      (fun b ↦ finiteGrassmannian.blockSum (P₁C₁ b) (N₁O b))
      (fun b ↦ finiteGrassmannian.blockSum (virtualStageGrassmann ρPos₁ ρNeg₁ hM b) (C₁ b)) :=
    (grassmannEquiv_blockSum_assoc P₁ C₁ N₁O).trans
      (((GrassmannEquiv.refl P₁).blockSum (grassmannEquiv_blockSum_comm C₁ N₁O)).trans
        (grassmannEquiv_blockSum_assoc P₁ N₁O C₁).symm)
  exact hVC.trans
    ((homotopic_grassmannToComplexBU_of_embed _ _ _
      ⟨fun b ↦ finiteGrassmannian.blockSum (virtualStageGrassmann ρPos₁ ρNeg₁ hM b) (C₁ b),
        (continuous_blockSum (𝕜 := ℂ)).comp
          ((virtualStageGrassmann ρPos₁ ρNeg₁ hM).continuous.prodMk C₁.continuous)⟩
      hDrop.toEmbed).trans
      (homotopic_grassmannToComplexBU_blockSum_const
        (by have := Nat.le_mul_of_pos_left rPos₁ hM; have := Nat.le_mul_of_pos_left rNeg₁ hM; omega)
        (le_refl 1) (virtualStageGrassmann ρPos₁ ρNeg₁ hM) ⟨⊤, by simp⟩))

/-- **Virtual Pair Diagonal-Torus Compatibility**: pulling back a Brauer unitary pair along
`diagonalTorusHom` recovers `classifyingMapOfUnitary (unitaryDiagTorusLift Fq N)` on
`ClassifyingStage (Fin N → Fqˣ) M` (`\label{thm:sct-sbh-brauer-compat}`). -/
theorem homotopic_virtualStage_torus (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos rNeg M : ℕ} (hM : 1 ≤ M)
    (ρPos : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg) ℂ)
    (hdiff : unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N) :
    ((virtualStageToComplexBU ρPos ρNeg hM).comp
      (classifyingStageMap (Iwasawa.SouleChern.Simplicial.diagonalTorusHom Fq N) M)).Homotopic
      ((classifyingMapOfUnitary (unitaryDiagTorusLift Fq N)).comp
        (classifyingStageIncl (Fin N → Fqˣ) M)) := by
  obtain ⟨hdim, U, hU⟩ := brauerUnitaryPair_torus_conj Fq N ρPos ρNeg hdiff
  set diag := Iwasawa.SouleChern.Simplicial.diagonalTorusHom Fq N
  let P : C(ClassifyingStage (Fin N → Fqˣ) M, finiteGrassmannian ℂ rPos (M * rPos)) :=
    unitaryStageGrassmann (ρPos.comp diag) hM
  let Q : C(ClassifyingStage (Fin N → Fqˣ) M, finiteGrassmannian ℂ rNeg (M * rNeg)) :=
    unitaryStageGrassmann (ρNeg.comp diag) hM
  let T : C(ClassifyingStage (Fin N → Fqˣ) M, finiteGrassmannian ℂ N (M * N)) :=
    unitaryStageGrassmann (unitaryDiagTorusLift Fq N) hM
  let Z : C(ClassifyingStage (Fin N → Fqˣ) M, finiteGrassmannian ℂ 0 0) :=
    ContinuousMap.const _ default
  have h1 : GrassmannHomotopic
      (⟨fun b ↦ finiteGrassmannian.blockSum (P b) (Z b),
        (continuous_blockSum (𝕜 := ℂ)).comp (P.continuous.prodMk Z.continuous)⟩ :
        C(_, finiteGrassmannian ℂ (rPos + 0) (M * rPos + 0)))
      (⟨fun b ↦ finiteGrassmannian.blockSum (T b) (Q b),
        (continuous_blockSum (𝕜 := ℂ)).comp (T.continuous.prodMk Q.continuous)⟩ :
        C(_, finiteGrassmannian ℂ (N + rNeg) (M * N + M * rNeg))) :=
    (GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_zero_right P Z)).symm.trans
      ((grassmannHomotopic_unitaryStage_unitaryCast hdim _ hM).symm.trans
        ((grassmannHomotopic_unitaryStage_of_conj _ _ hM U hU).trans
          ((grassmannHomotopic_unitaryDirectSum (ρNeg.comp diag)
              (unitaryDiagTorusLift Fq N) hM).symm.trans
            (GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_comm Q T)))))
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum
    (Nat.le_mul_of_pos_left rPos hM) (Nat.le_mul_of_pos_left rNeg hM)
    (Nat.le_mul_of_pos_left N hM) (le_refl 0) P Q T Z h1
  have hLHS : (virtualStageToComplexBU ρPos ρNeg hM).comp (classifyingStageMap diag M) =
      (grassmannToComplexBU (by
        have := Nat.le_mul_of_pos_left rPos hM
        have := Nat.le_mul_of_pos_left rNeg hM; omega)).comp
      ⟨fun b ↦ finiteGrassmannian.blockSum (P b) (orthoComplement (Q b)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (P.continuous.prodMk ((continuous_orthoComplement _ _).comp Q.continuous))⟩ := by
    apply ContinuousMap.ext; intro b
    change grassmannToComplexBU _ (finiteGrassmannian.blockSum
      ((unitaryStageGrassmann ρPos hM).comp (classifyingStageMap diag M) b)
      (orthoComplement ((unitaryStageGrassmann ρNeg hM).comp (classifyingStageMap diag M) b))) = _
    rw [unitaryStageGrassmann_comp_map, unitaryStageGrassmann_comp_map]; rfl
  rw [hLHS, ← grassmannToComplexBU_comp_unitaryStageGrassmann (unitaryDiagTorusLift Fq N) hM]
  have hZeq : (⟨fun b ↦ finiteGrassmannian.blockSum (T b) (orthoComplement (Z b)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (T.continuous.prodMk ((continuous_orthoComplement _ _).comp Z.continuous))⟩ :
        C(_, finiteGrassmannian ℂ (N + (0 - 0)) (M * N + 0))) =
      ⟨fun b ↦ finiteGrassmannian.blockSum (T b)
          (orthoComplement (default : finiteGrassmannian ℂ 0 0)),
        (continuous_blockSum (𝕜 := ℂ)).comp (T.continuous.prodMk continuous_const)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hZeq] at hVC
  have hDrop := homotopic_grassmannToComplexBU_blockSum_const
    (Nat.le_mul_of_pos_left N hM) (le_refl 0) T
    (orthoComplement (default : finiteGrassmannian ℂ 0 0))
  exact hVC.trans hDrop

end VirtualCancellation

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `StageBundleHomotopy` (`\label{prop:sct-sbh-ground}`). -/
theorem ground_and_sharpness_stageBundleHomotopy :
    GrassmannHomotopic
      (ContinuousMap.const (ClassifyingStage PUnit 1) (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1))
      (unitaryStageGrassmann (unitaryTrivOne PUnit) (le_refl 1)) ∧
    GrassmannHomotopic (unitaryStageGrassmann (unitaryTrivOne ℤˣ) (le_refl 1))
      (unitaryStageGrassmann (unitaryTrivOne ℤˣ) (le_refl 1)) :=
  ⟨grassmannHomotopic_unitaryTrivOne PUnit (le_refl 1), GrassmannHomotopic.refl _⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
