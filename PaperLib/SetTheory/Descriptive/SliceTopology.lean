module

public import PaperLib.SetTheory.Descriptive.EffrosWijsman
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Normed.Module.Dual

/-!
# Closed-Ball Slices, the Slice Topology, and Beer's Slice Theorems

This module develops Beer's slice topology on `ClosedSubmodule ℝ X` for a real normed space `X` and
proves its structural, Borel, and Polishness characterizations:
1. **Gap functional, closed-ball slices, and the slice topology**: `ClosedSubmodule.sliceGap`,
   `ClosedSubmodule.ballSlice`, `ClosedSubmodule.IsBallSlice`, `ClosedSubmodule.sliceTopology`, the
   Hahn–Banach subbasis theorem `ClosedSubmodule.sliceTopology_eq_generateFrom_isBallSlice`, and
   homeomorphism functoriality `ClosedSubmodule.mapHomeomorphSliceTopology` under `X ≃L[ℝ] W`.
2. **Beer's infimum, proper-space coincidence, Effros Borel, and Polishness theorems**:
   `ClosedSubmodule.sliceTopology_le_wijsmanTopologyOfNorm`,
   `ClosedSubmodule.sliceTopology_le_wijsmanTopology`,
   `ClosedSubmodule.sliceTopology_eq_iInf_wijsmanTopologyOfNorm`,
   `ClosedSubmodule.sliceTopology_eq_wijsmanTopology_of_properSpace`,
   `ClosedSubmodule.secondCountableTopology_sliceTopology`,
   `ClosedSubmodule.borel_sliceTopology_eq_effrosMeasurableSpace`, and
   `ClosedSubmodule.polishSpace_sliceTopology`.

## Main declarations

- `ClosedSubmodule.sliceGap`, `ClosedSubmodule.ballSlice`, `ClosedSubmodule.IsBallSlice`,
  `ClosedSubmodule.sliceTopology`, `ClosedSubmodule.sliceTopology_eq_generateFrom_isBallSlice`,
  `ClosedSubmodule.mapHomeomorphSliceTopology`: slice gap, closed-ball slices, slice topology,
  Hahn–Banach subbasis equivalence, and homeomorphism invariance.
- `ClosedSubmodule.sliceTopology_le_wijsmanTopologyOfNorm`,
  `ClosedSubmodule.sliceTopology_le_wijsmanTopology`,
  `ClosedSubmodule.sliceTopology_eq_iInf_wijsmanTopologyOfNorm`,
  `ClosedSubmodule.le_sliceTopology_iff_forall_isEquivalentNorm`,
  `ClosedSubmodule.sliceTopology_eq_wijsmanTopology_of_properSpace`,
  `ClosedSubmodule.borel_sliceTopology_eq_effrosMeasurableSpace`,
  `ClosedSubmodule.polishSpace_sliceTopology`: Beer's infimum characterization, proper-space
  equality with `wijsmanTopology`, Effros Borel coincidence, and Polishness.
-/

@[expose] public section

open Set Function TopologicalSpace Filter
open scoped Topology Pointwise NNReal

namespace ClosedSubmodule

/-! ### Gap functional, closed-ball slices, and the slice topology -/

section SliceDefinitions
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Gap functional `sliceGap Y C = sInf ((fun x ↦ Metric.infDist x Y) '' C)` between
`Y : ClosedSubmodule ℝ X` and `C : Set X` (`0` when `C = ∅`). -/
noncomputable def sliceGap (Y : ClosedSubmodule ℝ X) (C : Set X) : ℝ :=
  sInf ((fun x : X ↦ Metric.infDist x (Y : Set X)) '' C)

theorem sliceGap_def (Y : ClosedSubmodule ℝ X) (C : Set X) :
    sliceGap Y C = sInf ((fun x : X ↦ Metric.infDist x (Y : Set X)) '' C) := rfl

@[simp, grind =] theorem sliceGap_empty (Y : ClosedSubmodule ℝ X) : sliceGap Y ∅ = 0 := by
  simp [sliceGap]

@[simp, grind =] theorem sliceGap_singleton (Y : ClosedSubmodule ℝ X) (x : X) :
    sliceGap Y {x} = Metric.infDist x (Y : Set X) := by simp [sliceGap]

private lemma bddBelow_image_infDist (Y : ClosedSubmodule ℝ X) (C : Set X) :
    BddBelow ((fun x : X ↦ Metric.infDist x (Y : Set X)) '' C) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Metric.infDist_nonneg⟩

/-- Nonnegativity of `sliceGap Y C`. -/
theorem sliceGap_nonneg (Y : ClosedSubmodule ℝ X) (C : Set X) : 0 ≤ sliceGap Y C :=
  Real.sInf_nonneg (by rintro _ ⟨_, -, rfl⟩; exact Metric.infDist_nonneg)

/-- If `x ∈ C` and `x ∈ Y`, then `sliceGap Y C = 0`. -/
theorem sliceGap_zero_of_mem {Y : ClosedSubmodule ℝ X} {C : Set X} {x : X}
    (hxC : x ∈ C) (hxY : x ∈ Y) : sliceGap Y C = 0 := by
  refine le_antisymm ?_ (sliceGap_nonneg Y C)
  have hle : sliceGap Y C ≤ Metric.infDist x (Y : Set X) :=
    csInf_le (bddBelow_image_infDist Y C) ⟨x, hxC, rfl⟩
  rwa [Metric.infDist_zero_of_mem hxY] at hle

/-- For nonempty `C : Set X`, `0 < sliceGap Y C` iff some `0 < η` separates `C` and `Y`. -/
theorem sliceGap_pos_iff {Y : ClosedSubmodule ℝ X} {C : Set X} (hC : C.Nonempty) :
    0 < sliceGap Y C ↔ ∃ η : ℝ, 0 < η ∧ ∀ x ∈ C, ∀ y ∈ Y, η ≤ ‖x - y‖ :=
  ⟨fun hpos ↦ ⟨sliceGap Y C, hpos, fun x hx y hy ↦ dist_eq_norm x y ▸
      (csInf_le (bddBelow_image_infDist Y C) ⟨x, hx, rfl⟩).trans
        (Metric.infDist_le_dist_of_mem hy)⟩,
    fun ⟨η, hη, hsep⟩ ↦ lt_of_lt_of_le hη (le_csInf (hC.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (Metric.le_infDist Y.coe_nonempty).mpr fun y hy ↦ dist_eq_norm x y ▸ hsep x hx y hy))⟩

private lemma sliceGap_anti {Y : ClosedSubmodule ℝ X} {C₁ C₂ : Set X}
    (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) : sliceGap Y C₂ ≤ sliceGap Y C₁ :=
  csInf_le_csInf (bddBelow_image_infDist Y C₂) (hC₁.image _) (image_mono hsub)

/-- Closed-ball slice `{x : X | ‖x‖ ≤ r ∧ a ≤ f x}` associated to `r : ℝ`, `f : StrongDual ℝ X`,
and `a : ℝ`. -/
def ballSlice (r : ℝ) (f : StrongDual ℝ X) (a : ℝ) : Set X := {x : X | ‖x‖ ≤ r ∧ a ≤ f x}

theorem ballSlice_def (r : ℝ) (f : StrongDual ℝ X) (a : ℝ) :
    ballSlice r f a = {x : X | ‖x‖ ≤ r ∧ a ≤ f x} := rfl

@[simp, grind =] theorem mem_ballSlice_iff {r : ℝ} {f : StrongDual ℝ X} {a : ℝ} {x : X} :
    x ∈ ballSlice r f a ↔ ‖x‖ ≤ r ∧ a ≤ f x := Iff.rfl

/-- `S : Set X` is a closed-ball slice (`IsBallSlice S`) if `S.Nonempty` and `S = ballSlice r f a`
for some `0 < r`, `f : StrongDual ℝ X`, and `a : ℝ`. -/
def IsBallSlice (S : Set X) : Prop :=
  S.Nonempty ∧ ∃ (r : ℝ) (f : StrongDual ℝ X) (a : ℝ), 0 < r ∧ S = ballSlice r f a

theorem isBallSlice_def (S : Set X) :
    IsBallSlice S =
      (S.Nonempty ∧ ∃ (r : ℝ) (f : StrongDual ℝ X) (a : ℝ), 0 < r ∧ S = ballSlice r f a) := rfl

@[simp, grind =] theorem isBallSlice_iff {S : Set X} :
    IsBallSlice S ↔
      S.Nonempty ∧ ∃ (r : ℝ) (f : StrongDual ℝ X) (a : ℝ), 0 < r ∧ S = ballSlice r f a := Iff.rfl

/-- Every closed-ball slice is nonempty. -/
theorem IsBallSlice.nonempty {S : Set X} (hS : IsBallSlice S) : S.Nonempty := hS.1

/-- Every closed-ball slice is bounded. -/
theorem IsBallSlice.isBounded {S : Set X} (hS : IsBallSlice S) : Bornology.IsBounded S := by
  rcases hS with ⟨_, r, _, _, _, rfl⟩
  exact (Metric.isBounded_closedBall (x := (0 : X)) (r := r)).subset fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1

/-- Every closed-ball slice is closed. -/
theorem IsBallSlice.isClosed {S : Set X} (hS : IsBallSlice S) : IsClosed S := by
  rcases hS with ⟨_, r, f, a, _, rfl⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const f.continuous)

/-- Every closed-ball slice is convex. -/
theorem IsBallSlice.convex {S : Set X} (hS : IsBallSlice S) : Convex ℝ S := by
  rcases hS with ⟨_, r, f, a, _, rfl⟩
  have hEq : ballSlice r f a = Metric.closedBall (0 : X) r ∩ f ⁻¹' Ici a := by ext x; simp
  exact hEq ▸ (convex_closedBall 0 r).inter ((convex_Ici a).linear_preimage f.toLinearMap)

variable (X) in
/-- Slice topology on `ClosedSubmodule ℝ X`, generated by `effrosLowerSet ℝ U` (`U` open) and
`{Y | 0 < sliceGap Y C}` over nonempty bounded closed convex subsets `C : Set X`. -/
@[instance_reducible] noncomputable def sliceTopology : TopologicalSpace (ClosedSubmodule ℝ X) :=
  TopologicalSpace.generateFrom
    ({S : Set (ClosedSubmodule ℝ X) | ∃ U : Set X, IsOpen U ∧ S = effrosLowerSet ℝ U} ∪
      {S : Set (ClosedSubmodule ℝ X) |
        ∃ C : Set X, C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Convex ℝ C ∧
          S = {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y C}})

theorem sliceTopology_def :
    sliceTopology X =
      TopologicalSpace.generateFrom
        ({S : Set (ClosedSubmodule ℝ X) | ∃ U : Set X, IsOpen U ∧ S = effrosLowerSet ℝ U} ∪
          {S : Set (ClosedSubmodule ℝ X) |
            ∃ C : Set X, C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Convex ℝ C ∧
              S = {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y C}}) := rfl

/-- Openness of `effrosLowerSet ℝ U` (`IsOpen U`) in `sliceTopology X`. -/
theorem isOpen_sliceTopology_effrosLowerSet {U : Set X} (hU : IsOpen U) :
    @IsOpen (ClosedSubmodule ℝ X) (sliceTopology X) (effrosLowerSet ℝ U) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

/-- Openness of `{Y | 0 < sliceGap Y C}` in `sliceTopology X` for nonempty bounded closed convex
`C : Set X`. -/
theorem isOpen_sliceTopology_sliceGap_pos {C : Set X} (hCne : C.Nonempty)
    (hCbdd : Bornology.IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    @IsOpen (ClosedSubmodule ℝ X) (sliceTopology X)
      {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y C} :=
  isOpen_generateFrom_of_mem (Or.inr ⟨C, hCne, hCbdd, hCcl, hCconv, rfl⟩)

/-- Refinement criterion `τ ≤ sliceTopology X` in terms of subbasic open sets. -/
theorem le_sliceTopology_iff {τ : TopologicalSpace (ClosedSubmodule ℝ X)} :
    τ ≤ sliceTopology X ↔
      (∀ U : Set X, IsOpen U → @IsOpen (ClosedSubmodule ℝ X) τ (effrosLowerSet ℝ U)) ∧
      ∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C → Convex ℝ C →
        @IsOpen (ClosedSubmodule ℝ X) τ {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y C} := by
  rw [sliceTopology_def, le_generateFrom_iff_subset_isOpen]
  exact ⟨fun h ↦ ⟨fun U hU ↦ h (Or.inl ⟨U, hU, rfl⟩),
      fun C hCne hCbdd hCcl hCconv ↦ h (Or.inr ⟨C, hCne, hCbdd, hCcl, hCconv, rfl⟩)⟩,
    fun ⟨h₁, h₂⟩ _ hS ↦ hS.elim (fun ⟨U, hU, h⟩ ↦ h ▸ h₁ U hU)
      fun ⟨C, hCne, hCbdd, hCcl, hCconv, h⟩ ↦ h ▸ h₂ C hCne hCbdd hCcl hCconv⟩

end SliceDefinitions

/-! ### Hahn–Banach ball-slice subbasis and homeomorphism invariance -/

section SliceSubbasisAndInvariance
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma exists_strongDual_vanishing_of_sliceGap_pos {Y : ClosedSubmodule ℝ X} {C : Set X}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hpos : 0 < sliceGap Y C) :
    ∃ (f : StrongDual ℝ X) (a : ℝ), 0 < a ∧ (∀ y ∈ Y, f y = 0) ∧ ∀ x ∈ C, a ≤ f x := by
  rcases (sliceGap_pos_iff hCne).mp hpos with ⟨η, hη, hsep⟩
  let U : Set X := (Y : Set X) + Metric.ball (0 : X) η
  have hdisj : Disjoint U C := disjoint_left.mpr fun _ ⟨y, hy, b, hb, hEq⟩ hxC ↦ by
    subst hEq
    have hb_lt : ‖b‖ < η := by simpa using hb
    have hge : η ≤ ‖(y + b) - y‖ := hsep (y + b) hxC y hy
    rw [add_sub_cancel_left] at hge; exact hb_lt.not_ge hge
  obtain ⟨f, a, hfU, hfC⟩ := geometric_hahn_banach_open
    (Y.toSubmodule.convex.add (convex_ball 0 η)) Metric.isOpen_ball.add_left hCconv hdisj
  have hf0_lt : (0 : ℝ) < a := by
    simpa using hfU 0 ⟨0, zero_mem Y, 0, Metric.mem_ball_self hη, add_zero 0⟩
  have hfY : ∀ y ∈ Y, f y = 0 := fun y hy ↦ by
    by_contra hne
    let t : ℝ := (a + 1) / f y
    have hlt := hfU (t • y) ⟨t • y, Y.toSubmodule.smul_mem t hy, 0, Metric.mem_ball_self hη,
      add_zero _⟩
    have heq : f (t • y) = a + 1 := by
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
    linarith
  exact ⟨f, a, hf0_lt, hfY, hfC⟩

/-- **Ball-slice subbasis characterization**: `sliceTopology X` equals the topology generated by
`effrosLowerSet ℝ U` (`IsOpen U`) and `{Y | 0 < sliceGap Y S}` over `IsBallSlice S`. -/
theorem sliceTopology_eq_generateFrom_isBallSlice :
    sliceTopology X =
      TopologicalSpace.generateFrom
        ({T : Set (ClosedSubmodule ℝ X) | ∃ U : Set X, IsOpen U ∧ T = effrosLowerSet ℝ U} ∪
          {T : Set (ClosedSubmodule ℝ X) |
            ∃ S : Set X, IsBallSlice S ∧ T = {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y S}}) := by
  let τb : TopologicalSpace (ClosedSubmodule ℝ X) :=
    TopologicalSpace.generateFrom
      ({T : Set (ClosedSubmodule ℝ X) | ∃ U : Set X, IsOpen U ∧ T = effrosLowerSet ℝ U} ∪
        {T : Set (ClosedSubmodule ℝ X) |
          ∃ S : Set X, IsBallSlice S ∧ T = {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y S}})
  apply le_antisymm
  · rw [le_generateFrom_iff_subset_isOpen]; rintro T (⟨U, hU, rfl⟩ | ⟨S, hS, rfl⟩)
    · exact isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)
    · exact isOpen_generateFrom_of_mem
        (Or.inr ⟨S, hS.nonempty, hS.isBounded, hS.isClosed, hS.convex, rfl⟩)
  · rw [sliceTopology_def, le_generateFrom_iff_subset_isOpen]
    rintro T (⟨U, hU, rfl⟩ | ⟨C, hCne, hCbdd, -, hCconv, rfl⟩)
    · exact isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)
    · refine @isOpen_iff_forall_mem_open _ τb _ |>.mpr fun Y hY ↦ ?_
      obtain ⟨f, a, ha, hfY, hfC⟩ := exists_strongDual_vanishing_of_sliceGap_pos hCne hCconv hY
      obtain ⟨R, hCR⟩ := hCbdd.subset_closedBall 0
      let r : ℝ := max R 1
      have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let S : Set X := ballSlice r f a
      have hCS : C ⊆ S := fun x hx ↦
        ⟨(by simpa using Metric.mem_closedBall.mp (hCR hx) : ‖x‖ ≤ R).trans (le_max_left R 1),
          hfC x hx⟩
      have hBS : IsBallSlice S := ⟨hCne.mono hCS, r, f, a, hr, rfl⟩
      refine ⟨{Z : ClosedSubmodule ℝ X | 0 < sliceGap Z S},
        fun Z hZ ↦ lt_of_lt_of_le hZ (sliceGap_anti hCne hCS),
        isOpen_generateFrom_of_mem (Or.inr ⟨S, hBS, rfl⟩), ?_⟩
      rw [mem_ofPred_eq, sliceGap_pos_iff hBS.nonempty]
      have hfpos : 0 < ‖f‖ := by
        rcases hCne with ⟨x₀, hx₀⟩; by_contra hle
        have hf0 : f = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
        have := hfC x₀ hx₀; simp [hf0] at this; linarith
      refine ⟨a / ‖f‖, div_pos ha hfpos, fun x hx y hy ↦ ?_⟩
      rw [div_le_iff₀ hfpos]
      calc a ≤ f x := hx.2
        _ = f (x - y) := by rw [map_sub, hfY y hy, sub_zero]
        _ ≤ ‖f (x - y)‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖x - y‖ * ‖f‖ := mul_comm ‖f‖ ‖x - y‖ ▸ f.le_opNorm (x - y)

/-- Openness of `{Y | 0 < sliceGap Y S}` in `sliceTopology X` for any `IsBallSlice S`. -/
theorem isOpen_sliceTopology_sliceGap_pos_of_isBallSlice {S : Set X} (hS : IsBallSlice S) :
    @IsOpen (ClosedSubmodule ℝ X) (sliceTopology X)
      {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y S} :=
  isOpen_sliceTopology_sliceGap_pos hS.nonempty hS.isBounded hS.isClosed hS.convex

/-- Ball-slice refinement criterion for `τ ≤ sliceTopology X`. -/
theorem le_sliceTopology_iff_isBallSlice {τ : TopologicalSpace (ClosedSubmodule ℝ X)} :
    τ ≤ sliceTopology X ↔
      (∀ U : Set X, IsOpen U → @IsOpen (ClosedSubmodule ℝ X) τ (effrosLowerSet ℝ U)) ∧
      ∀ S : Set X, IsBallSlice S →
        @IsOpen (ClosedSubmodule ℝ X) τ {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y S} := by
  rw [sliceTopology_eq_generateFrom_isBallSlice, le_generateFrom_iff_subset_isOpen]
  exact ⟨fun h ↦ ⟨fun U hU ↦ h (Or.inl ⟨U, hU, rfl⟩), fun S hS ↦ h (Or.inr ⟨S, hS, rfl⟩)⟩,
    fun ⟨h₁, h₂⟩ _ hT ↦ hT.elim (fun ⟨U, hU, h⟩ ↦ h ▸ h₁ U hU) fun ⟨S, hS, h⟩ ↦ h ▸ h₂ S hS⟩

/-- Continuity of `mapEquiv T` for `sliceTopology` under `T : X ≃L[ℝ] W`. -/
theorem continuous_mapEquiv_sliceTopology (T : X ≃L[ℝ] W) :
    @Continuous (ClosedSubmodule ℝ X) (ClosedSubmodule ℝ W)
      (sliceTopology X) (sliceTopology W) (mapEquiv T) := by
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := sliceTopology X
  rw [continuous_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨C, hCne, hCbdd, hCcl, hCconv, rfl⟩)
  · have hpre : mapEquiv T ⁻¹' effrosLowerSet ℝ U = effrosLowerSet ℝ (T ⁻¹' U) := by
      ext V; simp only [mem_preimage, mem_effrosLowerSet_iff, Set.Nonempty, mem_inter_iff,
        SetLike.mem_coe, mem_mapEquiv_iff]
      exact ⟨fun ⟨w, hwV, hwU⟩ ↦ ⟨T.symm w, hwV, by simpa using hwU⟩,
        fun ⟨x, hxV, hxU⟩ ↦ ⟨T x, by simpa using hxV, hxU⟩⟩
    exact hpre ▸ isOpen_generateFrom_of_mem (Or.inl ⟨T ⁻¹' U, hU.preimage T.continuous, rfl⟩)
  · let C' : Set X := T ⁻¹' C
    have hC'_eq : C' = T.symm '' C := by ext x; simp [C', T.symm_apply_eq]
    have hC'ne : C'.Nonempty := hC'_eq ▸ hCne.image _
    have hC'bdd : Bornology.IsBounded C' :=
      hC'_eq ▸ (T.symm : W →L[ℝ] X).lipschitzWith.isBounded_image hCbdd
    have hpre : mapEquiv T ⁻¹' {Z : ClosedSubmodule ℝ W | 0 < sliceGap Z C} =
        {Y : ClosedSubmodule ℝ X | 0 < sliceGap Y C'} := by
      ext Y; simp only [mem_preimage, mem_ofPred_eq, sliceGap_pos_iff hCne, sliceGap_pos_iff hC'ne]
      constructor
      · rintro ⟨η, hη, hsep⟩
        have hM : 0 < ‖(T : X →L[ℝ] W)‖ + 1 := by positivity
        refine ⟨η / (‖(T : X →L[ℝ] W)‖ + 1), div_pos hη hM, fun x hx y hy ↦ ?_⟩
        rw [div_le_iff₀ hM]
        have hw : η ≤ ‖T x - T y‖ := hsep (T x) hx (T y) (by simpa using hy)
        refine hw.trans ?_; rw [← map_sub]
        exact ((T : X →L[ℝ] W).le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])
      · rintro ⟨η, hη, hsep⟩
        have hM : 0 < ‖(T.symm : W →L[ℝ] X)‖ + 1 := by positivity
        refine ⟨η / (‖(T.symm : W →L[ℝ] X)‖ + 1), div_pos hη hM, fun w hw z hz ↦ ?_⟩
        rw [div_le_iff₀ hM]
        have hx : η ≤ ‖T.symm w - T.symm z‖ :=
          hsep (T.symm w) (by simpa [C'] using hw) (T.symm z) (by simpa using hz)
        refine hx.trans ?_; rw [← map_sub]
        exact ((T.symm : W →L[ℝ] X).le_opNorm (w - z)).trans (by nlinarith [norm_nonneg (w - z)])
    exact hpre ▸ isOpen_generateFrom_of_mem
      (Or.inr ⟨C', hC'ne, hC'bdd, hCcl.preimage T.continuous,
        hCconv.linear_preimage T.toLinearMap, rfl⟩)

/-- Homeomorphism `(ClosedSubmodule ℝ X, sliceTopology X) ≃ₜ (ClosedSubmodule ℝ W, sliceTopology W)`
induced by `T : X ≃L[ℝ] W`. -/
noncomputable def mapHomeomorphSliceTopology (T : X ≃L[ℝ] W) :
    @Homeomorph (ClosedSubmodule ℝ X) (ClosedSubmodule ℝ W) (sliceTopology X) (sliceTopology W) :=
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := sliceTopology X
  let _ : TopologicalSpace (ClosedSubmodule ℝ W) := sliceTopology W
  { toEquiv := mapEquiv T
    continuous_toFun := continuous_mapEquiv_sliceTopology T
    continuous_invFun := continuous_mapEquiv_sliceTopology T.symm }

theorem toEquiv_mapHomeomorphSliceTopology (T : X ≃L[ℝ] W) :
    @Homeomorph.toEquiv _ _ (sliceTopology X) (sliceTopology W)
      (mapHomeomorphSliceTopology T) = mapEquiv T := rfl

@[simp, grind =] theorem mapHomeomorphSliceTopology_apply (T : X ≃L[ℝ] W)
    (Y : ClosedSubmodule ℝ X) :
    @DFunLike.coe
      (@Homeomorph (ClosedSubmodule ℝ X) (ClosedSubmodule ℝ W) (sliceTopology X) (sliceTopology W))
      _ _ (@EquivLike.toFunLike _ _ _
        (@Homeomorph.instEquivLike _ _ (sliceTopology X) (sliceTopology W)))
      (mapHomeomorphSliceTopology T) Y = Y.mapEquiv T := rfl

@[simp, grind =] theorem mapHomeomorphSliceTopology_symm_apply (T : X ≃L[ℝ] W)
    (Z : ClosedSubmodule ℝ W) :
    @DFunLike.coe
      (@Homeomorph (ClosedSubmodule ℝ W) (ClosedSubmodule ℝ X) (sliceTopology W) (sliceTopology X))
      _ _ (@EquivLike.toFunLike _ _ _
        (@Homeomorph.instEquivLike _ _ (sliceTopology W) (sliceTopology X)))
      (@Homeomorph.symm _ _ (sliceTopology X) (sliceTopology W)
        (mapHomeomorphSliceTopology T)) Z = Z.mapEquiv T.symm := rfl

end SliceSubbasisAndInvariance

/-! ### Beer's infimum theorem, proper-space coincidence, and Polishness -/

section BeerSliceCharacterization
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def maxFunctionalSeminorm (q : ℝ) (hq : 0 < q) (f : StrongDual ℝ X) : Seminorm ℝ X :=
  Seminorm.of (fun x ↦ max (q * ‖x‖) |f x|)
    (fun x y ↦ max_le
      ((mul_le_mul_of_nonneg_left (norm_add_le x y) hq.le).trans
        (by rw [mul_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _)))
      (by
        rw [map_add]
        exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
    (fun c x ↦ by
      rw [norm_smul, Real.norm_eq_abs, ← mul_left_comm, map_smul, smul_eq_mul, abs_mul,
        ← mul_max_of_nonneg _ _ (abs_nonneg c)])

private lemma maxFunctionalSeminorm_apply (q : ℝ) (hq : 0 < q) (f : StrongDual ℝ X) (x : X) :
    maxFunctionalSeminorm q hq f x = max (q * ‖x‖) |f x| := rfl

private lemma isEquivalentNorm_maxFunctionalSeminorm {q : ℝ} (hq : 0 < q) (f : StrongDual ℝ X) :
    IsEquivalentNorm (maxFunctionalSeminorm q hq f) := by
  refine isEquivalentNorm_iff.mpr ⟨q, q + ‖f‖, hq, by positivity, fun x ↦ ?_⟩
  rw [maxFunctionalSeminorm_apply]
  refine ⟨le_max_left _ _, max_le (by nlinarith [norm_nonneg f, norm_nonneg x]) ?_⟩
  exact (Real.norm_eq_abs (f x)).symm ▸ (f.le_opNorm x).trans (by nlinarith [norm_nonneg x])

/-- Every equivalent-norm Wijsman topology `wijsmanTopologyOfNorm N` is coarser than (`≥` in
Mathlib's `TopologicalSpace` order) `sliceTopology X`. -/
theorem sliceTopology_le_wijsmanTopologyOfNorm {N : Seminorm ℝ X} (hN : IsEquivalentNorm N) :
    sliceTopology X ≤ wijsmanTopologyOfNorm N := by
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := sliceTopology X
  rw [wijsmanTopologyOfNorm_def, ← continuous_iff_le_induced, continuous_pi_iff]; intro x
  refine Real.isTopologicalBasis_Ioo_rat.continuous_iff.mpr ?_
  rintro V hV; simp only [mem_iUnion, mem_singleton_iff] at hV; rcases hV with ⟨a, b, _, rfl⟩
  have hpre : (fun Y : ClosedSubmodule ℝ X ↦ seminormInfDist N Y x) ⁻¹' Ioo (a : ℝ) (b : ℝ) =
      {Y : ClosedSubmodule ℝ X | (a : ℝ) < seminormInfDist N Y x} ∩
        {Y : ClosedSubmodule ℝ X | seminormInfDist N Y x < (b : ℝ)} := rfl
  rw [hpre]; rcases isEquivalentNorm_iff.mp hN with ⟨c, K, hc, hK, hbd⟩
  refine IsOpen.inter ?_ ?_
  · rcases lt_or_ge (a : ℝ) 0 with ha0 | ha0
    · have huniv : {Y : ClosedSubmodule ℝ X | (a : ℝ) < seminormInfDist N Y x} = univ :=
        eq_univ_of_forall fun Y ↦ ha0.trans_le (seminormInfDist_nonneg N Y x)
      exact huniv ▸ isOpen_univ
    · have hEq : {Y : ClosedSubmodule ℝ X | (a : ℝ) < seminormInfDist N Y x} =
          ⋃ m : ℕ, {Y : ClosedSubmodule ℝ X |
            0 < sliceGap Y {z : X | N (z - x) ≤ (a : ℝ) + 1 / ((m : ℝ) + 1)}} := by
        ext Y; simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hlt; rcases exists_nat_one_div_lt (sub_pos.mpr hlt) with ⟨m, hm⟩
          let C_m : Set X := {z : X | N (z - x) ≤ (a : ℝ) + 1 / ((m : ℝ) + 1)}
          have hCne : C_m.Nonempty := ⟨x, by
            dsimp only [C_m, mem_ofPred_eq]; rw [sub_self, map_zero]; positivity⟩
          refine ⟨m, (sliceGap_pos_iff hCne).mpr ?_⟩
          let δ : ℝ := seminormInfDist N Y x - ((a : ℝ) + 1 / ((m : ℝ) + 1))
          have hδ : 0 < δ := by dsimp [δ]; linarith
          refine ⟨δ / K, div_pos hδ hK, fun z hz y hy ↦ ?_⟩
          rw [div_le_iff₀ hK]
          have h1 := seminormInfDist_le_of_mem N x hy
          have h2 : N (x - y) ≤ N (x - z) + N (z - y) :=
            (show x - y = (x - z) + (z - y) by abel) ▸ map_add_le_add N _ _
          have h3 := map_sub_rev N x z; have h4 := (hbd (z - y)).2
          have hz' : N (z - x) ≤ (a : ℝ) + 1 / ((m : ℝ) + 1) := hz
          dsimp [δ]; linarith
        · rintro ⟨m, hm⟩
          let C_m : Set X := {z : X | N (z - x) ≤ (a : ℝ) + 1 / ((m : ℝ) + 1)}
          have hCne : C_m.Nonempty := ⟨x, by
            dsimp only [C_m, mem_ofPred_eq]; rw [sub_self, map_zero]; positivity⟩
          rcases (sliceGap_pos_iff hCne).mp hm with ⟨η, hη, hsep⟩
          have hge : (a : ℝ) + 1 / ((m : ℝ) + 1) ≤ seminormInfDist N Y x := by
            rw [le_seminormInfDist_iff]; intro y hy; by_contra! hlt_y
            have hyC : y ∈ C_m := by
              dsimp only [C_m, mem_ofPred_eq]; rw [map_sub_rev]; exact hlt_y.le
            have := hsep y hyC y hy; rw [sub_self, norm_zero] at this; linarith
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      rw [hEq]; refine isOpen_iUnion fun m ↦ ?_
      let ρ : ℝ := (a : ℝ) + 1 / ((m : ℝ) + 1)
      let C_m : Set X := {z : X | N (z - x) ≤ ρ}
      have hCne : C_m.Nonempty := ⟨x, by
        dsimp only [C_m, mem_ofPred_eq]; rw [sub_self, map_zero]; dsimp [ρ]; positivity⟩
      have hCbdd : Bornology.IsBounded C_m :=
        (Metric.isBounded_closedBall (x := x) (r := ρ / c)).subset fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀' hc]
          exact ((hbd (z - x)).1).trans hz
      have hcontN : Continuous (fun z : X ↦ N (z - x)) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨K, hK.le⟩) fun z₁ z₂ ↦ by
          rw [Real.dist_eq, dist_eq_norm]
          have hsub := abs_sub_map_le_sub N (z₁ - x) (z₂ - x)
          rw [show (z₁ - x) - (z₂ - x) = z₁ - z₂ by abel] at hsub
          exact hsub.trans (hbd (z₁ - z₂)).2).continuous
      have hCconv : Convex ℝ C_m := fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ by
        dsimp only [C_m, mem_ofPred_eq]
        have heq : (u • z₁ + v • z₂) - x = u • (z₁ - x) + v • (z₂ - x) := by
          calc (u • z₁ + v • z₂) - x = (u • z₁ + v • z₂) - (u + v) • x := by rw [huv, one_smul]
            _ = u • (z₁ - x) + v • (z₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [heq]
        calc N (u • (z₁ - x) + v • (z₂ - x))
            ≤ N (u • (z₁ - x)) + N (v • (z₂ - x)) := map_add_le_add N _ _
          _ = u * N (z₁ - x) + v * N (z₂ - x) := by
              rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
          _ ≤ u * ρ + v * ρ := add_le_add (mul_le_mul_of_nonneg_left hz₁ hu)
              (mul_le_mul_of_nonneg_left hz₂ hv)
          _ = ρ := by rw [← add_mul, huv, one_mul]
      exact isOpen_generateFrom_of_mem
        (Or.inr ⟨C_m, hCne, hCbdd, isClosed_le hcontN continuous_const, hCconv, rfl⟩)
  · have hEqU : {Y : ClosedSubmodule ℝ X | seminormInfDist N Y x < (b : ℝ)} =
        effrosLowerSet ℝ {y : X | N (x - y) < (b : ℝ)} := by
      ext Y; simp only [mem_ofPred_eq, seminormInfDist_lt_iff, mem_effrosLowerSet_iff,
        Set.Nonempty, mem_inter_iff, SetLike.mem_coe]
    have hcontN : Continuous (fun y : X ↦ N (x - y)) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨K, hK.le⟩) fun z₁ z₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        have hsub := abs_sub_map_le_sub N (x - z₁) (x - z₂)
        rw [show (x - z₁) - (x - z₂) = z₂ - z₁ by abel, map_sub_rev N z₂ z₁] at hsub
        exact hsub.trans (hbd (z₁ - z₂)).2).continuous
    exact hEqU ▸ isOpen_generateFrom_of_mem
      (Or.inl ⟨{y : X | N (x - y) < (b : ℝ)}, isOpen_lt hcontN continuous_const, rfl⟩)

/-- `sliceTopology X` refines `wijsmanTopology ℝ X` (`sliceTopology X ≤ wijsmanTopology ℝ X` in
Mathlib's `TopologicalSpace` lattice). -/
theorem sliceTopology_le_wijsmanTopology : sliceTopology X ≤ wijsmanTopology ℝ X :=
  wijsmanTopologyOfNorm_normSeminorm (𝕜 := ℝ) (X := X) ▸
    sliceTopology_le_wijsmanTopologyOfNorm isEquivalentNorm_normSeminorm

/-- On any `ProperSpace X` (in particular every finite-dimensional real normed space),
`sliceTopology X` coincides with `wijsmanTopology ℝ X`. -/
theorem sliceTopology_eq_wijsmanTopology_of_properSpace [ProperSpace X] :
    sliceTopology X = wijsmanTopology ℝ X := by
  refine le_antisymm sliceTopology_le_wijsmanTopology (le_sliceTopology_iff.mpr
    ⟨fun _ hU ↦ isOpen_wijsmanTopology_effrosLowerSet hU, fun C _ hCbdd hCcl _ ↦ ?_⟩)
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := wijsmanTopology ℝ X
  have hCcomp : IsCompact C := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hCcl, hCbdd⟩
  rw [isOpen_iff_forall_mem_open]; intro Y₀ hY₀
  let δ := sliceGap Y₀ C / 2
  have hδ : 0 < δ := half_pos hY₀
  obtain ⟨s, hsC, hcov⟩ := hCcomp.elim_nhds_subcover (fun x ↦ Metric.ball x (δ / 2))
    fun x _ ↦ Metric.ball_mem_nhds x (half_pos hδ)
  refine ⟨⋂ x ∈ s, {Y : ClosedSubmodule ℝ X | 3 * δ / 2 < Metric.infDist x (Y : Set X)}, ?_,
    isOpen_biInter_finset fun x _ ↦ isOpen_wijsmanTopology_lt_infDist x _, ?_⟩
  · intro Y hY; rw [mem_ofPred_eq]
    refine lt_of_lt_of_le (half_pos hδ) (le_csInf (by
      rcases mem_ofPred_eq.mp hY₀ with hpos
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      simp [sliceGap, image_eq_empty.mp hemp] at hpos) ?_)
    rintro _ ⟨x, hxC, rfl⟩
    obtain ⟨w, hws, hxw⟩ := mem_iUnion₂.mp (hcov hxC)
    have hwY : 3 * δ / 2 < Metric.infDist w (Y : Set X) := mem_iInter₂.mp hY w hws
    have htri := Metric.infDist_le_infDist_add_dist (x := w) (y := x) (s := (Y : Set X))
    have hdx : dist w x < δ / 2 := dist_comm x w ▸ Metric.mem_ball.mp hxw
    linarith
  · refine mem_iInter₂.mpr fun x hxs ↦ ?_
    have hle : sliceGap Y₀ C ≤ Metric.infDist x (Y₀ : Set X) :=
      csInf_le (bddBelow_image_infDist Y₀ C) ⟨x, hsC x hxs, rfl⟩
    have hpos : 0 < sliceGap Y₀ C := hY₀
    dsimp [δ]; linarith

private lemma exists_rat_dense_maxSeminorm_nhds_of_sliceGap_pos
    {D : Set (StrongDual ℝ X)} (hD : Dense D) {Y₀ : ClosedSubmodule ℝ X} {C : Set X}
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    (hY₀ : 0 < sliceGap Y₀ C) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)) (g : StrongDual ℝ X) (_ : g ∈ D) (z₀ : X) (ρ : ℝ),
      0 < ρ ∧
      ρ < seminormInfDist (maxFunctionalSeminorm (q : ℝ) hq g) Y₀ z₀ ∧
      ∀ Z : ClosedSubmodule ℝ X,
        ρ < seminormInfDist (maxFunctionalSeminorm (q : ℝ) hq g) Z z₀ → 0 < sliceGap Z C := by
  obtain ⟨f₀, a₀, ha₀, hf₀Y, hf₀C⟩ :=
    exists_strongDual_vanishing_of_sliceGap_pos hCne hCconv hY₀
  let f : StrongDual ℝ X := a₀⁻¹ • f₀
  have hfY : ∀ y ∈ Y₀, f y = 0 := fun y hy ↦ by simp [f, hf₀Y y hy]
  have hfC : ∀ x ∈ C, 1 ≤ f x := fun x hx ↦ by
    simp only [f, smul_apply, smul_eq_mul]
    exact (inv_mul_cancel₀ ha₀.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hf₀C x hx) (inv_nonneg.mpr ha₀.le))
  obtain ⟨R₀, hCR₀⟩ := hCbdd.subset_closedBall 0
  let r : ℝ := max R₀ 1
  have hr : 1 ≤ r := le_max_right R₀ 1
  have hCr : ∀ x ∈ C, ‖x‖ ≤ r := fun x hx ↦
    (by simpa using Metric.mem_closedBall.mp (hCR₀ hx) : ‖x‖ ≤ R₀).trans (le_max_left R₀ 1)
  rcases hCne with ⟨x₀, hx₀⟩
  have hfx₀_pos : 0 < f x₀ := lt_of_lt_of_le zero_lt_one (hfC x₀ hx₀)
  let w₀ : X := (f x₀)⁻¹ • x₀
  have hfw₀ : f w₀ = 1 := by simp [w₀, inv_mul_cancel₀ hfx₀_pos.ne']
  let M : ℝ := max (‖f‖ * r) 1
  have hCf_le : ∀ x ∈ C, f x ≤ M := fun x hx ↦
    ((le_abs_self (f x)).trans (by rw [← Real.norm_eq_abs]; exact f.le_opNorm x)).trans
      ((mul_le_mul_of_nonneg_left (hCr x hx) (norm_nonneg f)).trans (le_max_left _ _))
  let t : ℝ := 2 * M + 4
  have ht_ge : 6 ≤ t := by have : 1 ≤ M := le_max_right _ _; dsimp [t]; linarith
  let z₀ : X := t • w₀
  have hfz₀ : f z₀ = t := by simp [z₀, hfw₀]
  let R : ℝ := r + ‖z₀‖ + 1
  have hR_pos : 0 < R := by have := norm_nonneg z₀; dsimp [R]; linarith
  have hCz₀ : ∀ x ∈ C, ‖x - z₀‖ ≤ R := fun x hx ↦ by
    have := norm_sub_le x z₀; have := hCr x hx; dsimp [R]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (div_lt_div_of_pos_left (by linarith : 0 < t - 1) hR_pos (by linarith : R < 2 * R))
  have hq_pos : 0 < (q : ℝ) := (div_pos (by linarith) (by positivity)).trans hq1
  rcases Metric.mem_closure_iff.mp (hD f) (1 / (16 * R)) (by positivity) with ⟨g, hgD, hfg⟩
  rw [dist_comm, dist_eq_norm] at hfg
  let N := maxFunctionalSeminorm (q : ℝ) hq_pos g
  let ρ : ℝ := t - 1 / 2
  refine ⟨q, hq_pos, g, hgD, z₀, ρ, by dsimp [ρ]; linarith, ?_, ?_⟩
  · have hge : t - 3 / 16 ≤ seminormInfDist N Y₀ z₀ := by
      rw [le_seminormInfDist_iff]; intro y hy; rw [maxFunctionalSeminorm_apply]
      by_cases hnorm : ‖z₀ - y‖ ≤ 3 * R
      · refine le_trans ?_ (le_max_right _ _)
        have hfy : f (z₀ - y) = t := by rw [map_sub, hfz₀, hfY y hy, sub_zero]
        have hdiff : |g (z₀ - y) - f (z₀ - y)| ≤ (1 / (16 * R)) * (3 * R) :=
          calc |g (z₀ - y) - f (z₀ - y)|
              = ‖(g - f) (z₀ - y)‖ := by rw [sub_apply, Real.norm_eq_abs]
            _ ≤ ‖g - f‖ * ‖z₀ - y‖ := (g - f).le_opNorm _
            _ ≤ (1 / (16 * R)) * (3 * R) := mul_le_mul hfg.le hnorm (norm_nonneg _) (by positivity)
        have hval : (1 / (16 * R)) * (3 * R) = 3 / 16 := by field_simp
        rw [hfy, hval] at hdiff
        have hlow := (abs_sub_le_iff.mp hdiff).2
        have hle_abs : g (z₀ - y) ≤ |g (z₀ - y)| := le_abs_self _; linarith
      · push Not at hnorm; refine le_trans ?_ (le_max_left _ _)
        have hmul : ((t - 1) / (2 * R)) * (3 * R) < (q : ℝ) * ‖z₀ - y‖ :=
          mul_lt_mul'' hq1 hnorm (div_nonneg (by linarith) (by positivity)) (by positivity)
        have hval : ((t - 1) / (2 * R)) * (3 * R) = 3 * (t - 1) / 2 := by field_simp
        rw [hval] at hmul; linarith
    dsimp [ρ]; linarith
  · intro Z hZ; rw [sliceGap_pos_iff ⟨x₀, hx₀⟩]
    have hCN : ∀ x ∈ C, N (x - z₀) ≤ t - 15 / 16 := fun x hx ↦ by
      rw [maxFunctionalSeminorm_apply]; refine max_le ?_ ?_
      · calc (q : ℝ) * ‖x - z₀‖ ≤ ((t - 1) / R) * R :=
              mul_le_mul hq2.le (hCz₀ x hx) (norm_nonneg _) (by linarith)
          _ = t - 1 := div_mul_cancel₀ _ hR_pos.ne'
          _ ≤ t - 15 / 16 := by linarith
      · have hfx_le : |f (x - z₀)| ≤ t - 1 := by
          rw [map_sub, hfz₀]
          have h1 := hfC x hx; have h2 := hCf_le x hx
          have htM : M < t := by dsimp [t]; linarith
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        have hdiff : |g (x - z₀) - f (x - z₀)| ≤ 1 / 16 :=
          calc |g (x - z₀) - f (x - z₀)|
              = ‖(g - f) (x - z₀)‖ := by rw [sub_apply, Real.norm_eq_abs]
            _ ≤ ‖g - f‖ * ‖x - z₀‖ := (g - f).le_opNorm _
            _ ≤ (1 / (16 * R)) * R := mul_le_mul hfg.le (hCz₀ x hx) (norm_nonneg _) (by positivity)
            _ = 1 / 16 := by field_simp
        have htri : |g (x - z₀)| ≤ |f (x - z₀)| + |g (x - z₀) - f (x - z₀)| := by
          simpa using abs_add_le (f (x - z₀)) (g (x - z₀) - f (x - z₀))
        linarith
    let K : ℝ := (q : ℝ) + ‖g‖ + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨(7 / 16) / K, div_pos (by positivity) hK_pos, fun x hx z hz ↦ ?_⟩
    rw [div_le_iff₀ hK_pos]
    have h1 : ρ < N (z₀ - z) := hZ.trans_le (seminormInfDist_le_of_mem N z₀ hz)
    have h2 : N (z₀ - z) ≤ N (z₀ - x) + N (x - z) :=
      (show z₀ - z = (z₀ - x) + (x - z) by abel) ▸ map_add_le_add N _ _
    have h3 : N (z₀ - x) ≤ t - 15 / 16 := map_sub_rev N x z₀ ▸ hCN x hx
    have h4 : N (x - z) ≤ K * ‖x - z‖ := by
      rw [maxFunctionalSeminorm_apply]
      refine max_le (by dsimp [K]; nlinarith [norm_nonneg g, norm_nonneg (x - z)]) ?_
      exact (Real.norm_eq_abs (g (x - z))).symm ▸
        (g.le_opNorm (x - z)).trans (by dsimp [K]; nlinarith [norm_nonneg (x - z)])
    dsimp [ρ] at h1; linarith

/-- **Beer's infimum theorem**: `sliceTopology X` is the coarsest topology refining all
equivalent-norm Wijsman topologies on `X` (`⨅` in Mathlib's `TopologicalSpace` lattice). -/
theorem sliceTopology_eq_iInf_wijsmanTopologyOfNorm :
    sliceTopology X =
      ⨅ N : {p : Seminorm ℝ X // IsEquivalentNorm p}, wijsmanTopologyOfNorm N.1 := by
  refine le_antisymm (le_iInf fun N ↦ sliceTopology_le_wijsmanTopologyOfNorm N.2) ?_
  let τi := ⨅ N : {p : Seminorm ℝ X // IsEquivalentNorm p}, wijsmanTopologyOfNorm N.1
  rw [sliceTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro _ (⟨U, hU, rfl⟩ | ⟨C, hCne, hCbdd, -, hCconv, rfl⟩)
  · have hle : τi ≤ wijsmanTopology ℝ X :=
      wijsmanTopologyOfNorm_normSeminorm (𝕜 := ℝ) (X := X) ▸
        iInf_le (fun N : {p : Seminorm ℝ X // IsEquivalentNorm p} ↦ wijsmanTopologyOfNorm N.1)
          ⟨normSeminorm ℝ X, isEquivalentNorm_normSeminorm⟩
    exact hle _ (isOpen_wijsmanTopology_effrosLowerSet hU)
  · refine @isOpen_iff_forall_mem_open _ τi _ |>.mpr fun Y₀ hY₀ ↦ ?_
    obtain ⟨q, hq, g, -, z₀, ρ, _, hY₀_mem, hsub⟩ :=
      exists_rat_dense_maxSeminorm_nhds_of_sliceGap_pos (D := univ) dense_univ
        hCne hCbdd hCconv hY₀
    let N := maxFunctionalSeminorm (q : ℝ) hq g
    have hle : τi ≤ wijsmanTopologyOfNorm N :=
      iInf_le (fun P : {p : Seminorm ℝ X // IsEquivalentNorm p} ↦ wijsmanTopologyOfNorm P.1)
        ⟨N, isEquivalentNorm_maxFunctionalSeminorm hq g⟩
    exact ⟨{Z : ClosedSubmodule ℝ X | ρ < seminormInfDist N Z z₀}, hsub,
      hle _ (isOpen_wijsmanTopologyOfNorm_lt_seminormInfDist N z₀ ρ), hY₀_mem⟩

/-- Universal property of `sliceTopology X` with respect to `wijsmanTopologyOfNorm`. -/
theorem le_sliceTopology_iff_forall_isEquivalentNorm (τ : TopologicalSpace (ClosedSubmodule ℝ X)) :
    τ ≤ sliceTopology X ↔ ∀ N : Seminorm ℝ X, IsEquivalentNorm N → τ ≤ wijsmanTopologyOfNorm N := by
  rw [sliceTopology_eq_iInf_wijsmanTopologyOfNorm, le_iInf_iff]
  exact ⟨fun h N hN ↦ h ⟨N, hN⟩, fun h ⟨N, hN⟩ ↦ h N hN⟩

private lemma exists_countable_equivNormSeq_sliceTopology [SeparableSpace (StrongDual ℝ X)] :
    ∃ N : ℕ → Seminorm ℝ X,
      N 0 = normSeminorm ℝ X ∧
      (∀ k : ℕ, IsEquivalentNorm (N k)) ∧
      sliceTopology X = ⨅ k : ℕ, wijsmanTopologyOfNorm (N k) := by
  have _ : Nonempty (StrongDual ℝ X) := ⟨0⟩
  let gSeq : ℕ → StrongDual ℝ X := denseSeq (StrongDual ℝ X)
  have hgSeq : DenseRange gSeq := denseRange_denseSeq (StrongDual ℝ X)
  let Idx := {q : ℚ // 0 < (q : ℝ)} × ℕ
  have _ : Nonempty Idx := ⟨(⟨1, by norm_num⟩, 0)⟩
  obtain ⟨enc, henc⟩ := exists_surjective_nat Idx
  let N : ℕ → Seminorm ℝ X := fun
    | 0 => normSeminorm ℝ X
    | m + 1 => maxFunctionalSeminorm ((enc m).1.1 : ℝ) (enc m).1.2 (gSeq (enc m).2)
  have hN : ∀ k, IsEquivalentNorm (N k) := fun
    | 0 => isEquivalentNorm_normSeminorm
    | m + 1 => isEquivalentNorm_maxFunctionalSeminorm (enc m).1.2 (gSeq (enc m).2)
  refine ⟨N, rfl, hN, le_antisymm (le_iInf fun k ↦ sliceTopology_le_wijsmanTopologyOfNorm (hN k))
    ?_⟩
  let τc := ⨅ k : ℕ, wijsmanTopologyOfNorm (N k)
  rw [sliceTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro _ (⟨U, hU, rfl⟩ | ⟨C, hCne, hCbdd, -, hCconv, rfl⟩)
  · have h0 : τc ≤ wijsmanTopologyOfNorm (N 0) :=
      iInf_le (fun k : ℕ ↦ wijsmanTopologyOfNorm (N k)) 0
    have hle : τc ≤ wijsmanTopology ℝ X :=
      wijsmanTopologyOfNorm_normSeminorm (𝕜 := ℝ) (X := X) ▸ h0
    exact hle _ (isOpen_wijsmanTopology_effrosLowerSet hU)
  · refine @isOpen_iff_forall_mem_open _ τc _ |>.mpr fun Y₀ hY₀ ↦ ?_
    obtain ⟨q, hq, _, ⟨j, rfl⟩, z₀, ρ, _, hY₀_mem, hsub⟩ :=
      exists_rat_dense_maxSeminorm_nhds_of_sliceGap_pos hgSeq hCne hCbdd hCconv hY₀
    obtain ⟨m, hm⟩ := henc (⟨q, hq⟩, j)
    have hNm : N (m + 1) = maxFunctionalSeminorm (q : ℝ) hq (gSeq j) := by simp [N, hm]
    have hle : τc ≤ wijsmanTopologyOfNorm (N (m + 1)) :=
      iInf_le (fun k : ℕ ↦ wijsmanTopologyOfNorm (N k)) (m + 1)
    rw [← hNm] at hY₀_mem hsub
    exact ⟨{Z : ClosedSubmodule ℝ X | ρ < seminormInfDist (N (m + 1)) Z z₀},
      hsub, hle _ (isOpen_wijsmanTopologyOfNorm_lt_seminormInfDist (N (m + 1)) z₀ ρ), hY₀_mem⟩

private structure SubspaceCoord (α : Type*) (k : ℕ) where
  ofSub ::
  val : α

private def subspaceCoordEquiv (k : ℕ) :
    SubspaceCoord (ClosedSubmodule ℝ X) k ≃ ClosedSubmodule ℝ X :=
  ⟨SubspaceCoord.val, SubspaceCoord.ofSub, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

private lemma sliceTopology_eq_induced_subspaceCoord (N : ℕ → Seminorm ℝ X)
    (hSlice : sliceTopology X = ⨅ k : ℕ, wijsmanTopologyOfNorm (N k)) :
    let _ : ∀ k : ℕ, TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
      fun k ↦ TopologicalSpace.induced (subspaceCoordEquiv (X := X) k)
        (wijsmanTopologyOfNorm (N k))
    sliceTopology X =
      TopologicalSpace.induced (fun Y : ClosedSubmodule ℝ X ↦ fun k : ℕ ↦
        SubspaceCoord.ofSub (k := k) Y) inferInstance := by
  dsimp only
  let tC : ∀ k : ℕ, TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    fun k ↦ TopologicalSpace.induced (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k))
  have hpi : (@Pi.topologicalSpace ℕ (SubspaceCoord (ClosedSubmodule ℝ X)) tC) =
      ⨅ k : ℕ, TopologicalSpace.induced
        (fun f : ∀ j : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) j ↦ f k) (tC k) := rfl
  rw [hSlice, hpi, induced_iInf]; refine iInf_congr fun k ↦ ?_
  rw [induced_compose, induced_compose]
  exact (@induced_id _ (wijsmanTopologyOfNorm (N k))).symm

private lemma secondCountableTopology_subspaceCoord [SeparableSpace X]
    {N : ℕ → Seminorm ℝ X} (hN : ∀ k : ℕ, IsEquivalentNorm (N k)) (k : ℕ) :
    @SecondCountableTopology (SubspaceCoord (ClosedSubmodule ℝ X) k)
      (TopologicalSpace.induced (subspaceCoordEquiv (X := X) k)
        (wijsmanTopologyOfNorm (N k))) := by
  have _ : @SecondCountableTopology (ClosedSubmodule ℝ X) (wijsmanTopologyOfNorm (N k)) :=
    secondCountableTopology_wijsmanTopologyOfNorm (hN k)
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := wijsmanTopologyOfNorm (N k)
  let _ : TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    TopologicalSpace.induced (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k))
  exact (⟨rfl⟩ : Topology.IsInducing (subspaceCoordEquiv (X := X) k)).secondCountableTopology

/-- Whenever both `X` and `StrongDual ℝ X` are separable, `(ClosedSubmodule ℝ X, sliceTopology X)`
is second-countable. -/
theorem secondCountableTopology_sliceTopology [SeparableSpace X]
    [SeparableSpace (StrongDual ℝ X)] :
    @SecondCountableTopology (ClosedSubmodule ℝ X) (sliceTopology X) := by
  obtain ⟨N, _, hN, hSlice⟩ := exists_countable_equivNormSeq_sliceTopology (X := X)
  let _ : ∀ k : ℕ, TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    fun k ↦ TopologicalSpace.induced (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k))
  have _ : ∀ k : ℕ, SecondCountableTopology (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    secondCountableTopology_subspaceCoord hN
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := sliceTopology X
  exact (⟨sliceTopology_eq_induced_subspaceCoord N hSlice⟩ : Topology.IsInducing
    (fun Y : ClosedSubmodule ℝ X ↦ fun k : ℕ ↦
      SubspaceCoord.ofSub (k := k) Y)).secondCountableTopology

/-- **Effros Borel coincidence for the slice topology**: whenever both `X` and `StrongDual ℝ X` are
separable, `@borel (ClosedSubmodule ℝ X) (sliceTopology X) = effrosMeasurableSpace ℝ X`. -/
theorem borel_sliceTopology_eq_effrosMeasurableSpace [SeparableSpace X]
    [SeparableSpace (StrongDual ℝ X)] :
    @borel (ClosedSubmodule ℝ X) (sliceTopology X) = effrosMeasurableSpace ℝ X := by
  obtain ⟨N, _, hN, hSlice⟩ := exists_countable_equivNormSeq_sliceTopology (X := X)
  refine le_antisymm ?_
    (borel_wijsmanTopology_eq_effrosMeasurableSpace (𝕜 := ℝ) (X := X) ▸
      borel_anti sliceTopology_le_wijsmanTopology)
  let _ : ∀ k : ℕ, TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    fun k ↦ TopologicalSpace.induced (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k))
  let _ : ∀ k : ℕ, MeasurableSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    fun k ↦ MeasurableSpace.comap (subspaceCoordEquiv (X := X) k) inferInstance
  have _ : ∀ k : ℕ, SecondCountableTopology (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    secondCountableTopology_subspaceCoord hN
  have _ : ∀ k : ℕ, BorelSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) := fun k ↦
    ⟨by rw [@borel_comap _ _ (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k)),
          borel_wijsmanTopologyOfNorm_eq_effrosMeasurableSpace (hN k)]; rfl⟩
  have hpi_borel : borel (∀ k : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) k) =
      (inferInstance : MeasurableSpace (∀ k : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) k)) :=
    BorelSpace.measurable_eq.symm
  let diag : ClosedSubmodule ℝ X → ∀ k : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) k := fun Y _ ↦ ⟨Y⟩
  rw [sliceTopology_eq_induced_subspaceCoord N hSlice, @borel_comap _ _ diag inferInstance,
    hpi_borel, ← measurable_iff_comap_le]
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hid : (subspaceCoordEquiv (X := X) k ∘ fun x ↦ diag x k) = id := rfl
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, hid, MeasurableSpace.comap_id]
  exact le_refl (effrosMeasurableSpace ℝ X)

/-- Whenever both `X` and `StrongDual ℝ X` are separable, `sliceTopology X` and
`wijsmanTopology ℝ X` generate the same Borel $\sigma$-algebra. -/
theorem borel_sliceTopology_eq_borel_wijsmanTopology [SeparableSpace X]
    [SeparableSpace (StrongDual ℝ X)] :
    @borel (ClosedSubmodule ℝ X) (sliceTopology X) =
      @borel (ClosedSubmodule ℝ X) (wijsmanTopology ℝ X) :=
  borel_sliceTopology_eq_effrosMeasurableSpace.trans
    borel_wijsmanTopology_eq_effrosMeasurableSpace.symm

private lemma isClosed_le_prod_wijsmanTopologyOfNorm [SeparableSpace X]
    {N₁ N₂ : Seminorm ℝ X} (hN₁ : IsEquivalentNorm N₁) (hN₂ : IsEquivalentNorm N₂) :
    @IsClosed (ClosedSubmodule ℝ X × ClosedSubmodule ℝ X)
      (@instTopologicalSpaceProd _ _ (wijsmanTopologyOfNorm N₁) (wijsmanTopologyOfNorm N₂))
      {p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X | p.1 ≤ p.2} := by
  have _ : Nonempty X := ⟨0⟩
  let d : ℕ → X := denseSeq X
  have hd : DenseRange d := denseRange_denseSeq X
  rcases isEquivalentNorm_iff.mp hN₁ with ⟨c₁, C₁, hc₁, hC₁, hbd₁⟩
  rcases isEquivalentNorm_iff.mp hN₂ with ⟨c₂, C₂, hc₂, hC₂, hbd₂⟩
  let tProd : TopologicalSpace (ClosedSubmodule ℝ X × ClosedSubmodule ℝ X) :=
    @instTopologicalSpaceProd _ _ (wijsmanTopologyOfNorm N₁) (wijsmanTopologyOfNorm N₂)
  let _ : TopologicalSpace (ClosedSubmodule ℝ X × ClosedSubmodule ℝ X) := tProd
  have hEq : {p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X | p.1 ≤ p.2} =
      ⋂ (i : ℕ) (m : ℕ),
        ({p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X |
            1 / ((m : ℝ) + 1) ≤ seminormInfDist N₁ p.1 (d i)} ∪
          {p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X |
            seminormInfDist N₂ p.2 (d i) ≤ (C₂ / c₁) * (1 / ((m : ℝ) + 1))}) := by
    ext ⟨Y, Z⟩; simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro hYZ i m
      by_cases hlt : seminormInfDist N₁ Y (d i) < 1 / ((m : ℝ) + 1)
      · right; rcases (seminormInfDist_lt_iff N₁ Y (d i)).mp hlt with ⟨y, hy, hyN⟩
        have hle2 := seminormInfDist_le_of_mem N₂ (d i) (hYZ hy)
        have hnorm : ‖d i - y‖ ≤ N₁ (d i - y) / c₁ := (le_div_iff₀' hc₁).mpr (hbd₁ (d i - y)).1
        calc seminormInfDist N₂ Z (d i) ≤ C₂ * ‖d i - y‖ := hle2.trans (hbd₂ (d i - y)).2
          _ ≤ C₂ * (N₁ (d i - y) / c₁) := mul_le_mul_of_nonneg_left hnorm hC₂.le
          _ = (C₂ / c₁) * N₁ (d i - y) := by ring
          _ ≤ (C₂ / c₁) * (1 / ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hyN.le (div_nonneg hC₂.le hc₁.le)
      · exact Or.inl (not_lt.mp hlt)
    · intro hcond y hy
      rw [← SetLike.mem_coe, ← Z.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
      have hden : 0 < C₂ / c₁ + 1 := by positivity
      have hδ : 0 < min (ε / 2) ((c₂ * ε) / (2 * (C₂ / c₁ + 1))) :=
        lt_min (half_pos hε) (by positivity)
      rcases exists_nat_one_div_lt hδ with ⟨m, hm⟩
      have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := hm.trans_le (min_le_left _ _)
      have hm2 : 1 / ((m : ℝ) + 1) < (c₂ * ε) / (2 * (C₂ / c₁ + 1)) :=
        hm.trans_le (min_le_right _ _)
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hC1pos : 0 < C₁ + 1 := by positivity
      rcases hd.exists_dist_lt y (div_pos hm_pos hC1pos) with ⟨i, hi⟩
      rw [dist_comm, dist_eq_norm] at hi
      have hN₁lt : seminormInfDist N₁ Y (d i) < 1 / ((m : ℝ) + 1) :=
        calc seminormInfDist N₁ Y (d i)
            ≤ C₁ * ‖d i - y‖ := (seminormInfDist_le_of_mem N₁ (d i) hy).trans (hbd₁ (d i - y)).2
          _ ≤ (C₁ + 1) * ‖d i - y‖ := by nlinarith [norm_nonneg (d i - y)]
          _ < (C₁ + 1) * ((1 / ((m : ℝ) + 1)) / (C₁ + 1)) := mul_lt_mul_of_pos_left hi hC1pos
          _ = 1 / ((m : ℝ) + 1) := mul_div_cancel₀ _ hC1pos.ne'
      have hN₂le := (hcond i m).resolve_left hN₁lt.not_ge
      have hN₂lt : seminormInfDist N₂ Z (d i) < c₂ * (ε / 2) :=
        calc seminormInfDist N₂ Z (d i)
            ≤ (C₂ / c₁ + 1) * (1 / ((m : ℝ) + 1)) := hN₂le.trans (by nlinarith)
          _ < (C₂ / c₁ + 1) * ((c₂ * ε) / (2 * (C₂ / c₁ + 1))) := mul_lt_mul_of_pos_left hm2 hden
          _ = c₂ * (ε / 2) := by field_simp
      rcases (seminormInfDist_lt_iff N₂ Z (d i)).mp hN₂lt with ⟨z, hz, hzN⟩
      refine ⟨z, hz, ?_⟩
      have hiz : ‖d i - z‖ < ε / 2 := lt_of_mul_lt_mul_left (((hbd₂ _).1).trans_lt hzN) hc₂.le
      have hyi : ‖y - d i‖ < ε / 2 :=
        norm_sub_rev y (d i) ▸ hi.trans ((div_le_self hm_pos.le (by linarith)).trans_lt hm1)
      rw [dist_comm, dist_eq_norm, norm_sub_rev z y]
      have htri := norm_sub_le_norm_sub_add_norm_sub y (d i) z; linarith
  rw [hEq]; refine isClosed_iInter fun i ↦ isClosed_iInter fun m ↦ IsClosed.union ?_ ?_
  · refine isOpen_compl_iff.mp ?_
    have hcompl : {p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X |
        1 / ((m : ℝ) + 1) ≤ seminormInfDist N₁ p.1 (d i)}ᶜ =
        Prod.fst ⁻¹' {Y : ClosedSubmodule ℝ X |
          seminormInfDist N₁ Y (d i) < 1 / ((m : ℝ) + 1)} := by ext p; simp
    exact hcompl ▸ @IsOpen.preimage _ _ tProd (wijsmanTopologyOfNorm N₁) Prod.fst
      (@continuous_fst _ _ (wijsmanTopologyOfNorm N₁) (wijsmanTopologyOfNorm N₂)) _
      (isOpen_wijsmanTopologyOfNorm_seminormInfDist_lt N₁ (d i) _)
  · refine isOpen_compl_iff.mp ?_
    have hcompl : {p : ClosedSubmodule ℝ X × ClosedSubmodule ℝ X |
        seminormInfDist N₂ p.2 (d i) ≤ (C₂ / c₁) * (1 / ((m : ℝ) + 1))}ᶜ =
        Prod.snd ⁻¹' {Z : ClosedSubmodule ℝ X |
          (C₂ / c₁) * (1 / ((m : ℝ) + 1)) < seminormInfDist N₂ Z (d i)} := by ext p; simp
    exact hcompl ▸ @IsOpen.preimage _ _ tProd (wijsmanTopologyOfNorm N₂) Prod.snd
      (@continuous_snd _ _ (wijsmanTopologyOfNorm N₁) (wijsmanTopologyOfNorm N₂)) _
      (isOpen_wijsmanTopologyOfNorm_lt_seminormInfDist N₂ (d i) _)

/-- **Beer's Polishness theorem for the slice topology**: whenever `X` is a separable Banach space
whose dual `StrongDual ℝ X` is also separable, `(ClosedSubmodule ℝ X, sliceTopology X)` is a
`PolishSpace`. -/
theorem polishSpace_sliceTopology [SeparableSpace X] [CompleteSpace X]
    [SeparableSpace (StrongDual ℝ X)] :
    @PolishSpace (ClosedSubmodule ℝ X) (sliceTopology X) := by
  obtain ⟨N, _, hN, hSlice⟩ := exists_countable_equivNormSeq_sliceTopology (X := X)
  let _ : ∀ k : ℕ, TopologicalSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) :=
    fun k ↦ TopologicalSpace.induced (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k))
  have _ : ∀ k : ℕ, PolishSpace (SubspaceCoord (ClosedSubmodule ℝ X) k) := fun k ↦
    @Equiv.polishSpace_induced _ _ (wijsmanTopologyOfNorm (N k))
      (polishSpace_wijsmanTopologyOfNorm (hN k)) (subspaceCoordEquiv (X := X) k)
  let diag : ClosedSubmodule ℝ X → ∀ k : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) k := fun Y _ ↦ ⟨Y⟩
  have hinj : Injective diag := fun _ _ h ↦ congrArg SubspaceCoord.val (congr_fun h 0)
  have heq_ind : sliceTopology X = TopologicalSpace.induced diag inferInstance :=
    sliceTopology_eq_induced_subspaceCoord N hSlice
  have hRange : range diag = ⋂ k : ℕ,
      ({f : ∀ j : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) j | (f 0).val ≤ (f k).val} ∩
        {f : ∀ j : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) j | (f k).val ≤ (f 0).val}) := by
    ext f; simp only [mem_range, mem_iInter, mem_inter_iff, mem_ofPred_eq, diag]
    refine ⟨by rintro ⟨Y, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩, fun h ↦ ⟨(f 0).val, funext fun k ↦ ?_⟩⟩
    cases hk : f k with
    | ofSub Z =>
      exact congrArg SubspaceCoord.ofSub
        (le_antisymm (by simpa [hk] using (h k).1) (by simpa [hk] using (h k).2))
  have hval_cont : ∀ k : ℕ,
      @Continuous (∀ j : ℕ, SubspaceCoord (ClosedSubmodule ℝ X) j) (ClosedSubmodule ℝ X)
      inferInstance (wijsmanTopologyOfNorm (N k)) (fun f ↦ (f k).val) := fun k ↦
    @Continuous.comp _ _ _ inferInstance _ (wijsmanTopologyOfNorm (N k)) _ _
      (@continuous_induced_dom _ _ (subspaceCoordEquiv (X := X) k) (wijsmanTopologyOfNorm (N k)))
      (continuous_apply k)
  have hClosed : IsClosed (range diag) := by
    rw [hRange]; refine isClosed_iInter fun k ↦ IsClosed.inter ?_ ?_
    · let tP := @instTopologicalSpaceProd _ _ (wijsmanTopologyOfNorm (N 0))
        (wijsmanTopologyOfNorm (N k))
      exact @IsClosed.preimage _ _ inferInstance tP _
        (@Continuous.prodMk _ _ _ (wijsmanTopologyOfNorm (N 0)) (wijsmanTopologyOfNorm (N k))
          inferInstance _ _ (hval_cont 0) (hval_cont k)) _
        (isClosed_le_prod_wijsmanTopologyOfNorm (hN 0) (hN k))
    · let tP := @instTopologicalSpaceProd _ _ (wijsmanTopologyOfNorm (N k))
        (wijsmanTopologyOfNorm (N 0))
      exact @IsClosed.preimage _ _ inferInstance tP _
        (@Continuous.prodMk _ _ _ (wijsmanTopologyOfNorm (N k)) (wijsmanTopologyOfNorm (N 0))
          inferInstance _ _ (hval_cont k) (hval_cont 0)) _
        (isClosed_le_prod_wijsmanTopologyOfNorm (hN k) (hN 0))
  let _ : TopologicalSpace (ClosedSubmodule ℝ X) := sliceTopology X
  exact Topology.IsClosedEmbedding.polishSpace ⟨{ eq_induced := heq_ind, injective := hinj },
    hClosed⟩

end BeerSliceCharacterization

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `Icc (1 : ℝ) 2` is a closed-ball slice in `ℝ`. -/
theorem isBallSlice_Icc_one_two : IsBallSlice (Icc (1 : ℝ) 2) := by
  refine ⟨⟨1, by norm_num⟩, 2, ContinuousLinearMap.id ℝ ℝ, 1, by positivity, ?_⟩
  ext x; simp only [mem_Icc, mem_ballSlice_iff, Real.norm_eq_abs, ContinuousLinearMap.id_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨abs_le.mpr ⟨by linarith, h2⟩, h1⟩,
    fun ⟨habs, h1⟩ ↦ ⟨h1, (abs_le.mp habs).2⟩⟩

/-- Negative `[Nontrivial]` witness: `univ : Set ℝ` is not a closed-ball slice. -/
theorem not_isBallSlice_univ_real : ¬ IsBallSlice (univ : Set ℝ) := fun h ↦ by
  rcases h.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hmem := hR (mem_univ (|R| + 1))
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)] at hmem
  linarith [le_abs_self R]

end Witnesses

end ClosedSubmodule
