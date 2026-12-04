/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Manifold.Contractible
public import TauCeti.Geometry.Manifold.Smoothable

import PaperLib.KnotTheory.Slice.AmbientIsotopy
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Smooth Existence, Smooth Uniqueness, and Dimension-One Smooth Classification

This module develops reusable infrastructure (under standard Lean axioms) for topological
smoothability (`Manifold.SmoothStructureExistence`), smooth structure uniqueness
(`Manifold.SmoothStructureUniqueness`), and unconditional smooth classifications in dimensions
`n = 0` and `n = 1`:

1. **Smooth existence and smooth uniqueness (`n = 0` base cases)**:
   - `Manifold.SmoothStructureExistence` and `Manifold.SmoothStructureUniqueness`: canonical
     propositions asserting smoothability of Hausdorff second-countable topological `n`-manifolds
     without boundary and smooth diffeomorphism between homeomorphic Hausdorff second-countable
     smooth `n`-manifolds without boundary.
   - `Manifold.isManifold_zero_of_chartedSpace`, `Manifold.smoothStructureExistence_zero`, and
     `Manifold.smoothStructureUniqueness_zero`: unconditional smooth existence and smooth uniqueness
     in dimension `0`.
2. **Dimension-one smooth classification**:
   - `Manifold.diffeomorph_of_homeomorph_connected_noncompact_one`,
     `Manifold.diffeomorph_circle_of_connected_compact_one`, and
     `Manifold.diffeomorph_of_homeomorph_connected_one`: complete smooth classification and smooth
     uniqueness for connected Hausdorff second-countable smooth `1`-manifolds.

## Main declarations

- `Manifold.SmoothStructureExistence`, `Manifold.smoothStructureExistence_def`,
  `Manifold.smoothStructureExistence_iff`
- `Manifold.SmoothStructureUniqueness`, `Manifold.smoothStructureUniqueness_def`,
  `Manifold.smoothStructureUniqueness_iff`
- `Manifold.isManifold_zero_of_chartedSpace`, `Manifold.smoothStructureExistence_zero`,
  `Manifold.smoothStructureUniqueness_zero`
- `Manifold.diffeomorph_of_homeomorph_connected_noncompact_one`,
  `Manifold.diffeomorph_circle_of_connected_compact_one`,
  `Manifold.diffeomorph_of_homeomorph_connected_one`
-/

public section

open Bundle Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ContinuousMap Manifold

universe u v

namespace Manifold

/-! ### 1. Smooth Existence, Smooth Uniqueness, and Dimension Zero -/

section SmoothExistenceAndUniqueness

/-- **Topological smoothability (smooth structure existence) in dimension `n`**: every Hausdorff
second-countable topological `n`-manifold without boundary (modelled on
`EuclideanSpace ℝ (Fin n)`) admits a `C^∞` smooth structure compatible with its topology. -/
def SmoothStructureExistence (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    IsSmoothable (𝓡 n) M

/-- Definitional unfolding of `Manifold.SmoothStructureExistence`. -/
theorem smoothStructureExistence_def (n : ℕ) :
    SmoothStructureExistence.{u} n =
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
        IsSmoothable (𝓡 n) M := by
  rfl

/-- Characterization of `Manifold.SmoothStructureExistence`. -/
@[simp, grind =]
theorem smoothStructureExistence_iff (n : ℕ) :
    SmoothStructureExistence.{u} n ↔
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
        IsSmoothable (𝓡 n) M :=
  Iff.rfl

/-- **Smooth structure uniqueness in dimension `n`**: any two homeomorphic Hausdorff
second-countable smooth `n`-manifolds without boundary are smoothly diffeomorphic. -/
def SmoothStructureUniqueness (n : ℕ) : Prop :=
  ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
    Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N)

/-- Definitional unfolding of `Manifold.SmoothStructureUniqueness`. -/
theorem smoothStructureUniqueness_def (n : ℕ) :
    SmoothStructureUniqueness.{u} n =
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
        Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) := by
  rfl

/-- Characterization of `Manifold.SmoothStructureUniqueness`. -/
@[simp, grind =]
theorem smoothStructureUniqueness_iff (n : ℕ) :
    SmoothStructureUniqueness.{u} n ↔
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
        Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :=
  Iff.rfl

/-- Every continuous map between `0`-manifolds is smooth, since charts map into the subsingleton
model `EuclideanSpace ℝ (Fin 0)` and are therefore locally constant. -/
private theorem contMDiff_of_model_zero
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    {f : M → N} (hf : Continuous f) : ContMDiff (𝓡 0) (𝓡 0) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  have hconst : (extChartAt (𝓡 0) (f x) ∘ f ∘ (extChartAt (𝓡 0) x).symm) =
      fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : EuclideanSpace ℝ (Fin 0)) :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [hconst]
  exact contDiffWithinAt_const

/-- Every topological `0`-manifold modelled on `EuclideanSpace ℝ (Fin 0)` is automatically a `C^∞`
manifold with its given atlas, as all chart transitions take values in the subsingleton `ℝ⁰`. -/
theorem isManifold_zero_of_chartedSpace
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    IsManifold (𝓡 0) ∞ M :=
  isManifold_of_contDiffOn (𝓡 0) ∞ M fun _ _ _ _ ↦
    (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).contDiffOn.congr
      fun _ _ ↦ Subsingleton.elim _ _

/-- **Zero-dimensional smooth existence**: every Hausdorff second-countable topological
`0`-manifold without boundary is smoothable. -/
theorem smoothStructureExistence_zero : SmoothStructureExistence.{u} 0 := by
  intro M _ _ _ c
  rw [isSmoothable_iff]
  exact ⟨c, isManifold_zero_of_chartedSpace M⟩

/-- **Zero-dimensional smooth uniqueness**: any two homeomorphic smooth `0`-manifolds are smoothly
diffeomorphic (with the same underlying homeomorphism). -/
theorem smoothStructureUniqueness_zero : SmoothStructureUniqueness.{u} 0 := by
  intro M N _ _ _ _ _ _ _ _ _ _ ⟨e⟩
  exact ⟨{
    toEquiv := e.toEquiv
    contMDiff_toFun := contMDiff_of_model_zero e.continuous
    contMDiff_invFun := contMDiff_of_model_zero e.symm.continuous
  }⟩

end SmoothExistenceAndUniqueness

/-! ### 2. Dimension One: Complete Smooth Classification and Smooth Uniqueness -/

section DimensionOneClassification

/-- Every two homeomorphic connected noncompact Hausdorff second-countable smooth `1`-manifolds
are smoothly diffeomorphic (via `ℝ¹`). -/
theorem diffeomorph_of_homeomorph_connected_noncompact_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hnc : ¬ CompactSpace M) [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N) := by
  have _ : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  have hncN : ¬ CompactSpace N := fun hc ↦ hnc e.symm.compactSpace
  obtain ⟨φM⟩ :=
    PaperLib.Topology.Manifold.diffeomorph_euclideanSpace_one_of_connected_noncompact
      (M := M) hnc
  obtain ⟨φN⟩ :=
    PaperLib.Topology.Manifold.diffeomorph_euclideanSpace_one_of_connected_noncompact
      (M := N) hncN
  exact ⟨φM.trans φN.symm⟩

/-- **Classification of connected compact smooth `1`-manifolds**: every connected compact
Hausdorff second-countable smooth `1`-manifold is smoothly diffeomorphic to `Circle`. -/
theorem diffeomorph_circle_of_connected_compact_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] :
    Nonempty (M ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) := by
  obtain ⟨γ, hγ_loc, hγ_surj, hper_of_eq⟩ :=
    PaperLib.Topology.Manifold.exists_surjective_localDiffeomorph_periodic_of_connected_one
      (M := M)
  have hnot_inj : ¬ Function.Injective γ := by
    intro hinj
    let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ M := hγ_loc.diffeomorphOfBijective ⟨hinj, hγ_surj⟩
    have hcompR : CompactSpace ℝ := Φ.symm.toHomeomorph.compactSpace
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) hcompR
  let p : M := γ 0
  set S : Set ℝ := {t : ℝ | 0 < t ∧ γ t = p}
  have hS_nonempty : S.Nonempty := by
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper := hper_of_eq heq
      exact ⟨t₂ - t₁, sub_pos.mpr hlt, by simpa [p] using hper 0⟩
    · have hper := hper_of_eq heq.symm
      exact ⟨t₁ - t₂, sub_pos.mpr hgt, by simpa [p] using hper 0⟩
  obtain ⟨u, hu_nhds, hu_inj⟩ := (hγ_loc 0).exists_mem_nhds_injOn
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hS_bdd : ∀ t ∈ S, δ ≤ t := by
    intro t ⟨ht_pos, hγt⟩
    by_contra hlt
    have hlt' : t < δ := not_le.mp hlt
    have ht_ball : t ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact hlt'
    have h0_ball : (0 : ℝ) ∈ ball (0 : ℝ) δ := mem_ball_self hδ_pos
    have h0eq : t = 0 := hu_inj (hδ_sub ht_ball) (hδ_sub h0_ball) hγt
    exact ht_pos.ne' h0eq
  set T : ℝ := sInf S
  have hT_pos : 0 < T := lt_of_lt_of_le hδ_pos (le_csInf hS_nonempty hS_bdd)
  have hS_closed : IsClosed S := by
    have heq : S = Ici δ ∩ γ ⁻¹' {p} := by
      ext t
      constructor
      · intro ht
        exact ⟨hS_bdd t ht, ht.2⟩
      · rintro ⟨htδ, hγt⟩
        exact ⟨lt_of_lt_of_le hδ_pos htδ, hγt⟩
    rw [heq]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hγ_loc.contMDiff.continuous)
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_nonempty ⟨δ, hS_bdd⟩
  have hγ_per : Function.Periodic γ T := by
    have h0 : γ 0 = γ T := hT_mem.2.symm
    simpa [sub_zero] using hper_of_eq h0
  have _ : Fact (0 < T) := ⟨hT_pos⟩
  let ψ : AddCircle T → M := Quotient.lift γ (by
    intro a b hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.leftRel_apply (s := AddSubgroup.zmultiples T)).mp hab)
    have hb : b = a + k * T := by
      have hk' : (k : ℝ) * T = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hb]
    exact (hγ_per.int_mul k a).symm)
  have hψ_comp : ψ ∘ ((↑) : ℝ → AddCircle T) = γ := rfl
  have hψ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ ψ := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hcoe_loc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : ℝ → AddCircle T) t :=
      AddCircle.isLocalDiffeomorph_coe T ∞ t
    exact (hψ_comp.symm ▸ hγ_loc t).of_comp_right hcoe_loc
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨t, rfl⟩ := hγ_surj q
    exact ⟨(t : AddCircle T), rfl⟩
  have hψ_inj : Function.Injective ψ := by
    intro x₁ x₂ hψeq
    obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    have hper12 : Function.Periodic γ (t₂ - t₁) := hper_of_eq hψeq
    let k : ℤ := ⌊(t₂ - t₁) / T⌋
    let r : ℝ := (t₂ - t₁) - k * T
    have hr_nonneg : 0 ≤ r := by
      have hfl := Int.floor_le ((t₂ - t₁) / T)
      have h1 : (k : ℝ) * T ≤ t₂ - t₁ := (le_div_iff₀ hT_pos).mp hfl
      dsimp only [r]
      linarith
    have hr_lt : r < T := by
      have hlt := Int.lt_floor_add_one ((t₂ - t₁) / T)
      have h2 : t₂ - t₁ < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp hlt
      dsimp only [r]
      linarith
    have hγr : γ r = p := by
      have h1 : γ (r + k * T) = γ r := hγ_per.int_mul k r
      have h2 : r + k * T = t₂ - t₁ := by dsimp only [r]; ring
      rw [h2] at h1
      have h3 : γ (t₂ - t₁) = p := by simpa [p] using hper12 0
      exact h1.symm.trans h3
    have hr0 : r = 0 := by
      by_contra hrne
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hrne)
      have hT_le : T ≤ r := csInf_le ⟨δ, hS_bdd⟩ ⟨hr_pos, hγr⟩
      exact not_lt_of_ge hT_le hr_lt
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    have _ : t₂ - t₁ = k * T := by dsimp only [r] at hr0; linarith
    linarith
  let Φ₁ : AddCircle T ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ M :=
    hψ_loc.diffeomorphOfBijective ⟨hψ_inj, hψ_surj⟩
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Φ₂ : AddCircle T ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (2 * Real.pi) :=
    AddCircle.diffeomorphAddCircle T (2 * Real.pi) ∞
  let Φ₃ : AddCircle (2 * Real.pi) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ Circle :=
    addCircleDiffeomorphCircle ∞
  exact ⟨Φ₁.symm.trans (Φ₂.trans Φ₃)⟩

/-- **Smooth uniqueness for connected `1`-manifolds**: any two homeomorphic connected Hausdorff
second-countable smooth `1`-manifolds are smoothly diffeomorphic. -/
theorem diffeomorph_of_homeomorph_connected_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N) := by
  by_cases hcomp : CompactSpace M
  · have _ : ConnectedSpace N := e.surjective.connectedSpace e.continuous
    have _ : CompactSpace N := e.compactSpace
    obtain ⟨φM⟩ := diffeomorph_circle_of_connected_compact_one (M := M)
    obtain ⟨φN⟩ := diffeomorph_circle_of_connected_compact_one (M := N)
    exact ⟨φM.trans φN.symm⟩
  · exact diffeomorph_of_homeomorph_connected_noncompact_one hcomp e

end DimensionOneClassification

end Manifold
