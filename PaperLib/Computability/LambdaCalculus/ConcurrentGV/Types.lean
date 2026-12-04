module

public import Mathlib.Basic.Nontrivial.Defs

/-!
# Concurrent GV Value and Session Types

This module formalizes the mutually inductive value and session types of Concurrent GV over an
arbitrary branch-label alphabet `Label : Type v`, together with involutive session duality and
nontriviality results.

## Main declarations

- `ConcurrentGV.GVType`, `ConcurrentGV.GVSessionType`: mutually inductive value and session
  types of Concurrent GV.
- `ConcurrentGV.GVType.instInhabited`, `ConcurrentGV.GVType.instNontrivial`,
  `ConcurrentGV.GVSessionType.instInhabited`, `ConcurrentGV.GVSessionType.instNontrivial`:
  canonical inhabitedness and nontriviality instances.
- `ConcurrentGV.GVSessionType.dual`, `ConcurrentGV.GVSessionType.dual_def`,
  `ConcurrentGV.GVSessionType.dual_dual`: involutive session duality.
- `ConcurrentGV.exists_gvType_nontrivial`: existence of distinct value types and a
  non-self-dual session type with involutive duality.
-/

public section

universe v

namespace ConcurrentGV

mutual
  /-- Value and linear function types of Concurrent GV over a label alphabet `Label`. -/
  inductive GVType (Label : Type v) : Type v
    /-- Linear tensor product `T₁ ⊗ T₂`. -/
    | prod (fst snd : GVType Label) : GVType Label
    /-- Linear function type `T₁ ⊸ T₂`. -/
    | lolli (dom cod : GVType Label) : GVType Label
    /-- Unit type `1`. -/
    | unit : GVType Label
    /-- Session type embedded as a value type. -/
    | session (sess : GVSessionType Label) : GVType Label

  /-- Session types of Concurrent GV over a label alphabet `Label`. -/
  inductive GVSessionType (Label : Type v) : Type v
    /-- Output session type `!T.S`. -/
    | send (msg : GVType Label) (cont : GVSessionType Label) : GVSessionType Label
    /-- Input session type `?T.S`. -/
    | recv (msg : GVType Label) (cont : GVSessionType Label) : GVSessionType Label
    /-- Internal choice `⊕{ℓᵢ : Sᵢ}` over labeled session continuations. -/
    | select (branches : List (Label × GVSessionType Label)) : GVSessionType Label
    /-- External choice `&{ℓᵢ : Sᵢ}` over labeled session continuations. -/
    | branch (branches : List (Label × GVSessionType Label)) : GVSessionType Label
    /-- Terminated session `end`. -/
    | sessEnd : GVSessionType Label
end

namespace GVType

/-- Unit type `GVType.unit` provides a canonical `Inhabited` instance. -/
instance instInhabited {Label : Type v} : Inhabited (GVType Label) := ⟨.unit⟩

/-- `GVType` is nontrivial since `.unit ≠ .prod .unit .unit`. -/
instance instNontrivial {Label : Type v} : Nontrivial (GVType Label) :=
  ⟨⟨.unit, .prod .unit .unit, fun h ↦ by cases h⟩⟩

end GVType

namespace GVSessionType

/-- Terminated session `GVSessionType.sessEnd` provides a canonical `Inhabited` instance. -/
instance instInhabited {Label : Type v} : Inhabited (GVSessionType Label) := ⟨.sessEnd⟩

/-- `GVSessionType` is nontrivial since `.sessEnd ≠ .send .unit .sessEnd`. -/
instance instNontrivial {Label : Type v} : Nontrivial (GVSessionType Label) :=
  ⟨⟨.sessEnd, .send .unit .sessEnd, fun h ↦ by cases h⟩⟩

mutual
  /-- Session duality on Concurrent GV session types. -/
  def dual {Label : Type v} : GVSessionType Label → GVSessionType Label
    | .send T S => .recv T S.dual
    | .recv T S => .send T S.dual
    | .select bs => .branch (dualBranches bs)
    | .branch bs => .select (dualBranches bs)
    | .sessEnd => .sessEnd

  private def dualBranches {Label : Type v} :
      List (Label × GVSessionType Label) → List (Label × GVSessionType Label)
    | [] => []
    | (ℓ, S) :: bs => (ℓ, S.dual) :: dualBranches bs
end

private theorem dualBranches_eq {Label : Type v} (bs : List (Label × GVSessionType Label)) :
    dualBranches bs = bs.map (Prod.map id dual) := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rcases p with ⟨ℓ, S⟩; simp [dualBranches, ih]

/-- Duality turns `send` into `recv` with dualized continuation. -/
@[simp]
theorem dual_send {Label : Type v} (T : GVType Label) (S : GVSessionType Label) :
    (GVSessionType.send T S).dual = .recv T S.dual := by
  rw [dual]

/-- Duality turns `recv` into `send` with dualized continuation. -/
@[simp]
theorem dual_recv {Label : Type v} (T : GVType Label) (S : GVSessionType Label) :
    (GVSessionType.recv T S).dual = .send T S.dual := by
  rw [dual]

/-- Duality turns `select` into `branch` with dualized continuations. -/
@[simp]
theorem dual_select {Label : Type v} (bs : List (Label × GVSessionType Label)) :
    (GVSessionType.select bs).dual = .branch (bs.map (Prod.map id dual)) := by
  rw [dual, dualBranches_eq]

/-- Duality turns `branch` into `select` with dualized continuations. -/
@[simp]
theorem dual_branch {Label : Type v} (bs : List (Label × GVSessionType Label)) :
    (GVSessionType.branch bs).dual = .select (bs.map (Prod.map id dual)) := by
  rw [dual, dualBranches_eq]

/-- Duality fixes `sessEnd`. -/
@[simp]
theorem dual_sessEnd {Label : Type v} :
    (GVSessionType.sessEnd : GVSessionType Label).dual = .sessEnd := by
  rw [dual]

/-- Unfolding characterization of `GVSessionType.dual`. -/
theorem dual_def {Label : Type v} (S : GVSessionType Label) :
    S.dual = match S with
      | .send T S' => .recv T S'.dual
      | .recv T S' => .send T S'.dual
      | .select bs => .branch (bs.map (Prod.map id dual))
      | .branch bs => .select (bs.map (Prod.map id dual))
      | .sessEnd => .sessEnd := by
  cases S <;> simp

private theorem map_dual_dual {Label : Type v} (bs : List (Label × GVSessionType Label))
    (ih : ∀ p ∈ bs, p.2.dual.dual = p.2) :
    (bs.map (Prod.map id dual)).map (Prod.map id dual) = bs := by
  induction bs with
  | nil => rfl
  | cons p bs' ihbs =>
    rcases p with ⟨ℓ, S⟩
    simp only [List.map_cons, Prod.map_apply, id_eq]
    rw [ih (ℓ, S) (by simp), ihbs (fun q hq ↦ ih q (by simp [hq]))]

/-- Session duality is an involution. -/
@[simp]
theorem dual_dual {Label : Type v} (S : GVSessionType Label) : S.dual.dual = S := by
  match S with
  | .send _ S' => simp [dual_dual S']
  | .recv _ S' => simp [dual_dual S']
  | .select bs =>
    simp only [dual_select, dual_branch]
    congr 1
    exact map_dual_dual bs fun p _ ↦ dual_dual p.2
  | .branch bs =>
    simp only [dual_branch, dual_select]
    congr 1
    exact map_dual_dual bs fun p _ ↦ dual_dual p.2
  | .sessEnd => simp
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  · omega
  · omega
  · have h1 : sizeOf p < sizeOf bs := by
      have := List.sizeOf_lt_of_mem (by assumption)
      omega
    have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
    omega
  · have h1 : sizeOf p < sizeOf bs := by
      have := List.sizeOf_lt_of_mem (by assumption)
      omega
    have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
    omega

end GVSessionType

/-- There exist distinct Concurrent GV value types and a non-self-dual session type whose
duality is involutive. -/
theorem exists_gvType_nontrivial {Label : Type v} :
    ∃ (T₁ T₂ : GVType Label) (S : GVSessionType Label),
      T₁ ≠ T₂ ∧ S.dual ≠ S ∧ S.dual.dual = S := by
  refine ⟨.unit, .lolli .unit (.session (.send .unit .sessEnd)),
    .send .unit .sessEnd, by simp, ?_, by simp⟩
  intro h
  simp only [GVSessionType.dual_send] at h
  cases h

end ConcurrentGV
