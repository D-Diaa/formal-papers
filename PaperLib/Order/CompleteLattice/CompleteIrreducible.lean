module

public import Mathlib.Order.Irreducible

/-!
# Complete Join- and Meet-Irreducibility and Dense Subsets

This module develops completely join-irreducible (`CompleteSupIrred`) and completely
meet-irreducible (`CompleteInfIrred`) elements of a complete lattice, together with join-dense
(`IsSupDense`) and meet-dense (`IsInfDense`) subsets.

## Main declarations

- `CompleteSupIrred`, `CompleteInfIrred`: completely join-irreducible and completely
  meet-irreducible elements of a complete lattice, with characterizations
  `completeSupIrred_iff_sSup_lt` and `completeInfIrred_iff_lt_sInf`, order-dual bridges,
  `OrderIso` invariance (`OrderIso.completeSupIrred_iff`, `OrderIso.completeInfIrred_iff`),
  and implications `CompleteSupIrred.supIrred` and `CompleteInfIrred.infIrred`.
- `IsSupDense`, `IsInfDense`: join-dense and meet-dense subsets of a complete lattice,
  characterized via `isSupDense_iff_eq_sSup` and `isInfDense_iff_eq_sInf`, with order
  characterizations `IsSupDense.le_iff` and `IsInfDense.le_iff`.
-/

@[expose] public section

open OrderDual Set

/-! ### Complete join- and meet-irreducibility -/

section CompleteIrred

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- An element `x` of a complete lattice `α` is completely join-irreducible if whenever
`x = sSup S` for a subset `S : Set α`, one has `x ∈ S`. -/
def CompleteSupIrred (x : α) : Prop :=
  ∀ S : Set α, x = sSup S → x ∈ S

/-- An element `x` of a complete lattice `α` is completely meet-irreducible if whenever
`x = sInf S` for a subset `S : Set α`, one has `x ∈ S`. -/
def CompleteInfIrred (x : α) : Prop :=
  ∀ S : Set α, x = sInf S → x ∈ S

/-- Definitional unfolding of `CompleteSupIrred`. -/
theorem completeSupIrred_def (x : α) :
    CompleteSupIrred x = ∀ S : Set α, x = sSup S → x ∈ S := rfl

/-- Definitional unfolding of `CompleteInfIrred`. -/
theorem completeInfIrred_def (x : α) :
    CompleteInfIrred x = ∀ S : Set α, x = sInf S → x ∈ S := rfl

/-- Definitional equivalence for `CompleteSupIrred`. -/
theorem completeSupIrred_iff {x : α} :
    CompleteSupIrred x ↔ ∀ S : Set α, x = sSup S → x ∈ S := Iff.rfl

/-- Definitional equivalence for `CompleteInfIrred`. -/
theorem completeInfIrred_iff {x : α} :
    CompleteInfIrred x ↔ ∀ S : Set α, x = sInf S → x ∈ S := Iff.rfl

/-- No completely join-irreducible element equals `⊥`. -/
theorem CompleteSupIrred.ne_bot {x : α} (hx : CompleteSupIrred x) : x ≠ ⊥ := by
  rintro rfl
  exact hx ∅ sSup_empty.symm

/-- No completely meet-irreducible element equals `⊤`. -/
theorem CompleteInfIrred.ne_top {x : α} (hx : CompleteInfIrred x) : x ≠ ⊤ := by
  rintro rfl
  exact hx ∅ sInf_empty.symm

/-- Every completely join-irreducible element is finitely join-irreducible (`SupIrred`). -/
theorem CompleteSupIrred.supIrred {x : α} (hx : CompleteSupIrred x) : SupIrred x :=
  ⟨fun hmin ↦ hx.ne_bot (bot_unique (hmin bot_le)), fun a b hab ↦ by
    have hmem : x ∈ ({a, b} : Set α) := hx {a, b} (by rw [sSup_pair, hab])
    simpa [eq_comm] using hmem⟩

/-- Every completely meet-irreducible element is finitely meet-irreducible (`InfIrred`). -/
theorem CompleteInfIrred.infIrred {x : α} (hx : CompleteInfIrred x) : InfIrred x :=
  ⟨fun hmax ↦ hx.ne_top (top_unique (hmax le_top)), fun a b hab ↦ by
    have hmem : x ∈ ({a, b} : Set α) := hx {a, b} (by rw [sInf_pair, hab])
    simpa [eq_comm] using hmem⟩

@[simp, grind =]
theorem completeInfIrred_toDual {x : α} :
    CompleteInfIrred (toDual x) ↔ CompleteSupIrred x := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hmem : toDual x ∈ (ofDual ⁻¹' S : Set αᵒᵈ) :=
      h (ofDual ⁻¹' S) (by simpa using congrArg toDual hS)
    exact hmem
  · have hmem : x ∈ (toDual ⁻¹' S : Set α) :=
      h (toDual ⁻¹' S) (by simpa using congrArg ofDual hS)
    exact hmem

@[simp, grind =]
theorem completeSupIrred_toDual {x : α} :
    CompleteSupIrred (toDual x) ↔ CompleteInfIrred x := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hmem : toDual x ∈ (ofDual ⁻¹' S : Set αᵒᵈ) :=
      h (ofDual ⁻¹' S) (by simpa using congrArg toDual hS)
    exact hmem
  · have hmem : x ∈ (toDual ⁻¹' S : Set α) :=
      h (toDual ⁻¹' S) (by simpa using congrArg ofDual hS)
    exact hmem

@[simp, grind =]
theorem completeSupIrred_ofDual {x : αᵒᵈ} :
    CompleteSupIrred (ofDual x) ↔ CompleteInfIrred x :=
  (completeInfIrred_toDual (x := ofDual x)).symm

@[simp, grind =]
theorem completeInfIrred_ofDual {x : αᵒᵈ} :
    CompleteInfIrred (ofDual x) ↔ CompleteSupIrred x :=
  (completeSupIrred_toDual (x := ofDual x)).symm

/-- An order isomorphism between complete lattices preserves and reflects
complete join-irreducibility. -/
@[simp, grind =]
theorem OrderIso.completeSupIrred_iff (e : α ≃o β) {x : α} :
    CompleteSupIrred (e x) ↔ CompleteSupIrred x := by
  refine ⟨fun h S hS ↦ ?_, fun h T hT ↦ ?_⟩
  · have hmem : e x ∈ e '' S := h (e '' S) (by rw [sSup_image, ← map_sSup e, hS])
    rcases hmem with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  · have hmem : x ∈ e.symm '' T :=
      h (e.symm '' T) (by rw [sSup_image, ← map_sSup e.symm, ← hT, e.symm_apply_apply])
    rcases hmem with ⟨y, hy, hyx⟩
    rw [← hyx, e.apply_symm_apply]
    exact hy

/-- An order isomorphism between complete lattices preserves and reflects
complete meet-irreducibility. -/
@[simp, grind =]
theorem OrderIso.completeInfIrred_iff (e : α ≃o β) {x : α} :
    CompleteInfIrred (e x) ↔ CompleteInfIrred x := by
  rw [← completeSupIrred_toDual, ← completeSupIrred_toDual]
  exact e.dual.completeSupIrred_iff (x := toDual x)

/-- An element `x` of a complete lattice is completely join-irreducible if and only if
the supremum of all elements strictly below `x` is strictly less than `x`. -/
theorem completeSupIrred_iff_sSup_lt {x : α} :
    CompleteSupIrred x ↔ sSup {y : α | y < x} < x := by
  refine ⟨fun hx ↦ lt_of_le_of_ne (sSup_le fun _ hy ↦ hy.le) fun heq ↦
    lt_irrefl x (hx {y : α | y < x} heq.symm), fun hlt S hS ↦ ?_⟩
  by_contra hnot
  have hsub : S ⊆ {y : α | y < x} := fun y hy ↦
    lt_of_le_of_ne (hS ▸ le_sSup hy) fun hyx ↦ hnot (hyx ▸ hy)
  exact not_le_of_gt hlt (hS.trans_le (sSup_le_sSup hsub))

/-- An element `x` of a complete lattice is completely meet-irreducible if and only if
`x` is strictly less than the infimum of all elements strictly above `x`. -/
theorem completeInfIrred_iff_lt_sInf {x : α} :
    CompleteInfIrred x ↔ x < sInf {y : α | x < y} := by
  refine ⟨fun hx ↦ lt_of_le_of_ne (le_sInf fun _ hy ↦ hy.le) fun heq ↦
    lt_irrefl x (hx {y : α | x < y} heq), fun hlt S hS ↦ ?_⟩
  by_contra hnot
  have hsub : S ⊆ {y : α | x < y} := fun y hy ↦
    lt_of_le_of_ne (hS ▸ sInf_le hy) fun hxy ↦ hnot (hxy ▸ hy)
  exact not_le_of_gt hlt ((sInf_le_sInf hsub).trans_eq hS.symm)

end CompleteIrred

/-! ### Join-dense and meet-dense subsets -/

section SupInfDense

variable {α : Type*} [CompleteLattice α]

/-- A subset `J` of a complete lattice `α` is join-dense (sup-dense) if every element of `α`
is the supremum of some subset of `J`. -/
def IsSupDense (J : Set α) : Prop :=
  ∀ z : α, ∃ S ⊆ J, z = sSup S

/-- A subset `M` of a complete lattice `α` is meet-dense (inf-dense) if every element of `α`
is the infimum of some subset of `M`. -/
def IsInfDense (M : Set α) : Prop :=
  ∀ z : α, ∃ S ⊆ M, z = sInf S

/-- Definitional unfolding of `IsSupDense`. -/
theorem isSupDense_def (J : Set α) :
    IsSupDense J = ∀ z : α, ∃ S ⊆ J, z = sSup S := rfl

/-- Definitional unfolding of `IsInfDense`. -/
theorem isInfDense_def (M : Set α) :
    IsInfDense M = ∀ z : α, ∃ S ⊆ M, z = sInf S := rfl

/-- Definitional equivalence for `IsSupDense`. -/
theorem isSupDense_iff {J : Set α} :
    IsSupDense J ↔ ∀ z : α, ∃ S ⊆ J, z = sSup S := Iff.rfl

/-- Definitional equivalence for `IsInfDense`. -/
theorem isInfDense_iff {M : Set α} :
    IsInfDense M ↔ ∀ z : α, ∃ S ⊆ M, z = sInf S := Iff.rfl

/-- A subset `J` of a complete lattice is join-dense if and only if every element `z` equals
the supremum of `{x ∈ J | x ≤ z}`. -/
theorem isSupDense_iff_eq_sSup {J : Set α} :
    IsSupDense J ↔ ∀ z : α, z = sSup {x ∈ J | x ≤ z} := by
  refine ⟨fun hJ z ↦ ?_, fun h z ↦ ⟨{x ∈ J | x ≤ z}, fun _ hx ↦ hx.1, h z⟩⟩
  obtain ⟨S, hSJ, rfl⟩ := hJ z
  refine le_antisymm (sSup_le_sSup fun x hx ↦ ⟨hSJ hx, le_sSup hx⟩) (sSup_le fun _ hx ↦ hx.2)

/-- A subset `M` of a complete lattice is meet-dense if and only if every element `z` equals
the infimum of `{y ∈ M | z ≤ y}`. -/
theorem isInfDense_iff_eq_sInf {M : Set α} :
    IsInfDense M ↔ ∀ z : α, z = sInf {y ∈ M | z ≤ y} := by
  refine ⟨fun hM z ↦ ?_, fun h z ↦ ⟨{y ∈ M | z ≤ y}, fun _ hy ↦ hy.1, h z⟩⟩
  obtain ⟨S, hSM, rfl⟩ := hM z
  refine le_antisymm (le_sInf fun _ hy ↦ hy.2) (sInf_le_sInf fun y hy ↦ ⟨hSM hy, sInf_le hy⟩)

/-- Every element `z` equals `sSup {x ∈ J | x ≤ z}` when `J` is join-dense. -/
theorem IsSupDense.eq_sSup {J : Set α} (hJ : IsSupDense J) (z : α) :
    z = sSup {x ∈ J | x ≤ z} :=
  isSupDense_iff_eq_sSup.mp hJ z

/-- Every element `z` equals `sInf {y ∈ M | z ≤ y}` when `M` is meet-dense. -/
theorem IsInfDense.eq_sInf {M : Set α} (hM : IsInfDense M) (z : α) :
    z = sInf {y ∈ M | z ≤ y} :=
  isInfDense_iff_eq_sInf.mp hM z

/-- Order characterization via a join-dense subset `J`: `a ≤ b` iff every `x ∈ J` below `a`
is below `b`. -/
theorem IsSupDense.le_iff {J : Set α} (hJ : IsSupDense J) {a b : α} :
    a ≤ b ↔ ∀ x ∈ J, x ≤ a → x ≤ b := by
  refine ⟨fun hab _ _ hxa ↦ hxa.trans hab, fun h ↦ ?_⟩
  rw [hJ.eq_sSup a]
  exact sSup_le fun x hx ↦ h x hx.1 hx.2

/-- Order characterization via a meet-dense subset `M`: `a ≤ b` iff every `y ∈ M` above `b`
is above `a`. -/
theorem IsInfDense.le_iff {M : Set α} (hM : IsInfDense M) {a b : α} :
    a ≤ b ↔ ∀ y ∈ M, b ≤ y → a ≤ y := by
  refine ⟨fun hab _ _ hby ↦ hab.trans hby, fun h ↦ ?_⟩
  rw [hM.eq_sInf b]
  exact le_sInf fun y hy ↦ h y hy.1 hy.2

@[simp, grind =]
theorem isInfDense_toDual {J : Set α} :
    IsInfDense (ofDual ⁻¹' J : Set αᵒᵈ) ↔ IsSupDense J := by
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨S, hS, hz⟩ := h (toDual z)
    refine ⟨toDual ⁻¹' S, fun x hx ↦ hS hx, ?_⟩
    simpa using congrArg ofDual hz
  · obtain ⟨S, hS, hz⟩ := h (ofDual z)
    refine ⟨ofDual ⁻¹' S, fun x hx ↦ hS hx, ?_⟩
    simpa using congrArg toDual hz

@[simp, grind =]
theorem isSupDense_ofDual {M : Set αᵒᵈ} :
    IsSupDense (toDual ⁻¹' M : Set α) ↔ IsInfDense M := by
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨S, hS, hz⟩ := h (ofDual z)
    refine ⟨ofDual ⁻¹' S, fun x hx ↦ hS hx, ?_⟩
    simpa using congrArg toDual hz
  · obtain ⟨S, hS, hz⟩ := h (toDual z)
    refine ⟨toDual ⁻¹' S, fun x hx ↦ hS hx, ?_⟩
    simpa using congrArg ofDual hz

end SupInfDense
