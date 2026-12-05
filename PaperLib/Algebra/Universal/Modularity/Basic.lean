module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Algebra.Universal.Polynomial

/-!
# Term-Condition Commutators, Congruence Modularity, Distributivity, and Step Chains

This module develops the foundational commutator and lattice-property layer of universal algebra
over `FirstOrder.Language`:

- **Polynomial term condition, centralizers, commutator, and abelian structures**:
  `PolyTermCondition`, centralization `CentralizesMod` ($C(\alpha, \beta; \delta)$), left
  centralizers `leftCentralizer` ($Z_L(\beta; \delta)$) with its antitone Galois connection
  (`gc_centralizesMod_leftCentralizer`), join additivity and meet closure, substructure
  restriction, the term-condition congruence commutator `Congruence.commutator`
  ($[\alpha, \beta]_M$) with its monotonicity and sub-meet bound
  $[\alpha, \beta]_M \le \alpha \sqcap \beta$, and abelian structures `IsAbelianStructure`.
- **Congruence modularity, congruence distributivity, and step chains**:
  structure-level and class-level predicates `IsCongruenceModular`, `IsCongruenceDistributive`,
  `IsCongruenceModularClass`, and `IsCongruenceDistributiveClass`, surjective homomorphism descent
  and isomorphism invariance, and balanced $m$-fold step chains `Congruence.StepChain` for joins of
  congruences.

## Main declarations

- `FirstOrder.Language.PolyTermCondition`, `FirstOrder.Language.CentralizesMod`,
  `FirstOrder.Language.leftCentralizer`, `FirstOrder.Language.le_leftCentralizer_iff`,
  `FirstOrder.Language.isGreatest_leftCentralizer`,
  `FirstOrder.Language.gc_centralizesMod_leftCentralizer`,
  `FirstOrder.Language.centralizesMod_iSup_left_iff`,
  `FirstOrder.Language.centralizesMod_sup_left_iff`,
  `FirstOrder.Language.CentralizesMod.restrictSubstructure`,
  `FirstOrder.Language.Congruence.commutator`, `FirstOrder.Language.Congruence.isLeast_commutator`,
  `FirstOrder.Language.Congruence.commutator_le_inf`,
  `FirstOrder.Language.Congruence.commutator_mono`,
  `FirstOrder.Language.Congruence.commutator_restrict_le`,
  `FirstOrder.Language.IsAbelianStructure`,
  `FirstOrder.Language.IsAbelianStructure.commutator_eq_bot`,
  `FirstOrder.Language.isAbelianStructure_boolXor`,
  `FirstOrder.Language.leftCentralizer_boolXor_top`,
  `FirstOrder.Language.not_leftCentralizer_boolAnd_top`,
  `FirstOrder.Language.not_isAbelianStructure_boolAnd`,
  `FirstOrder.Language.commutator_top_boolAnd`.
- `FirstOrder.Language.IsCongruenceModular`, `FirstOrder.Language.IsCongruenceDistributive`,
  `FirstOrder.Language.IsCongruenceModularClass`,
  `FirstOrder.Language.IsCongruenceDistributiveClass`,
  `FirstOrder.Language.IsCongruenceModular.of_surjective`,
  `FirstOrder.Language.IsCongruenceDistributive.of_surjective`,
  `FirstOrder.Language.Equiv.isCongruenceModular_iff`,
  `FirstOrder.Language.Equiv.isCongruenceDistributive_iff`,
  `FirstOrder.Language.Congruence.StepChain`, `FirstOrder.Language.Congruence.stepChain_refl`,
  `FirstOrder.Language.Congruence.stepChain_symm`,
  `FirstOrder.Language.Congruence.stepChain_realize_term`,
  `FirstOrder.Language.Congruence.exists_stepChain_of_sup`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)
open PaperLib (IsDistribLattice)

namespace FirstOrder.Language

/-! ### Polynomial Term Condition, Centralizers, Commutator, and Abelian Structures -/

section TermConditionAndCommutator
/-- Single-operation polynomial term condition for `t : M → (ι → M) → M` over `(α, β; δ)`. -/
@[nolint unusedArguments]
def PolyTermCondition (L : Language.{u, v}) {M : Type w} [L.Structure M] {ι : Type*}
    (α β δ : M → M → Prop) (t : M → (ι → M) → M) : Prop :=
  ∀ ⦃a b : M⦄, α a b → ∀ ⦃u v : ι → M⦄, (∀ i, β (u i) (v i)) →
    δ (t a u) (t a v) → δ (t b u) (t b v)

/-- Definitional unfolding of `PolyTermCondition L α β δ t`. -/
@[nolint unusedArguments]
theorem polyTermCondition_def (L : Language.{u, v}) {M : Type w} [L.Structure M] {ι : Type*}
    (α β δ : M → M → Prop) (t : M → (ι → M) → M) : PolyTermCondition L α β δ t =
      (∀ ⦃a b : M⦄, α a b → ∀ ⦃u v : ι → M⦄, (∀ i, β (u i) (v i)) →
        δ (t a u) (t a v) → δ (t b u) (t b v)) := rfl

/-- Pointwise characterization of the polynomial term condition `PolyTermCondition L α β δ t`. -/
@[simp, grind =, nolint unusedArguments]
theorem polyTermCondition_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {ι : Type*}
    {α β δ : M → M → Prop} {t : M → (ι → M) → M} : PolyTermCondition L α β δ t ↔
      ∀ ⦃a b : M⦄, α a b → ∀ ⦃u v : ι → M⦄, (∀ i, β (u i) (v i)) →
        δ (t a u) (t a v) → δ (t b u) (t b v) := Iff.rfl

/-- Centralization `C(α, β; δ)` on `M` across all `(1 + n)`-ary polynomial matrix operations. -/
def CentralizesMod (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (α β δ : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t → PolyTermCondition L α β δ t

/-- Definitional unfolding of `CentralizesMod L α β δ`. -/
theorem centralizesMod_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (α β δ : M → M → Prop) : CentralizesMod L α β δ =
      ∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t → PolyTermCondition L α β δ t := rfl

/-- Characterization of `CentralizesMod L α β δ` via `PolyTermCondition` on all `IsPolyOp`s. -/
@[grind =] theorem centralizesMod_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α β δ : M → M → Prop} : CentralizesMod L α β δ ↔
      ∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t → PolyTermCondition L α β δ t := Iff.rfl

/-- Left centralizer relation `Z_L(β; δ)` on `M`. -/
def leftCentralizer (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (β δ : M → M → Prop) (a b : M) : Prop :=
  ∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t →
    ∀ ⦃u v : Fin n → M⦄, (∀ i, β (u i) (v i)) → δ (t a u) (t a v) → δ (t b u) (t b v)

/-- Definitional unfolding of `leftCentralizer L β δ a b`. -/
theorem leftCentralizer_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (β δ : M → M → Prop) (a b : M) : leftCentralizer L β δ a b =
      (∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t →
        ∀ ⦃u v : Fin n → M⦄, (∀ i, β (u i) (v i)) → δ (t a u) (t a v) → δ (t b u) (t b v)) := rfl

/-- Pointwise characterization of membership `(a, b)` in the left centralizer `Z_L(β; δ)`. -/
@[simp, grind =] theorem leftCentralizer_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {β δ : M → M → Prop} {a b : M} : leftCentralizer L β δ a b ↔
      ∀ (n : ℕ) (t : M → (Fin n → M) → M), IsPolyOp L t →
        ∀ ⦃u v : Fin n → M⦄, (∀ i, β (u i) (v i)) → δ (t a u) (t a v) → δ (t b u) (t b v) := Iff.rfl
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Inclusion of `α` in `leftCentralizer L β δ` is equivalent to `CentralizesMod L α β δ`. -/
theorem le_leftCentralizer_iff {α β δ : M → M → Prop} :
    (∀ ⦃a b⦄, α a b → leftCentralizer L β δ a b) ↔ CentralizesMod L α β δ :=
  ⟨fun h n t ht _ _ hab _ _ huv hta ↦ h hab n t ht huv hta,
   fun h _ _ hab n t ht _ _ huv hta ↦ h n t ht hab huv hta⟩

/-- `leftCentralizer L β δ` is the greatest binary relation `α` satisfying `C(α, β; δ)`. -/
theorem isGreatest_leftCentralizer (β δ : M → M → Prop) :
    IsGreatest {α : M → M → Prop | CentralizesMod L α β δ} (leftCentralizer L β δ) :=
  ⟨le_leftCentralizer_iff.mp fun _ _ h ↦ h, fun _ hα _ _ h ↦ le_leftCentralizer_iff.mpr hα h⟩

/-- Antitone Galois connection induced by `CentralizesMod` and `leftCentralizer`. -/
theorem gc_centralizesMod_leftCentralizer (β : M → M → Prop) :
    GaloisConnection
      (fun α : M → M → Prop ↦ OrderDual.toDual {δ : L.Congruence M | CentralizesMod L α β δ})
      (fun T : OrderDual (Set (L.Congruence M)) ↦
        ⨅ δ ∈ OrderDual.ofDual T, leftCentralizer L β δ) := fun _ T ↦ by
  rw [← OrderDual.toDual_ofDual T, OrderDual.toDual_le_toDual, le_iInf₂_iff]
  exact forall₂_congr fun _ _ ↦ le_leftCentralizer_iff.symm

/-- Centralization `C(α, β; δ)` is closed under indexed intersections `⨅ i, δ i` of relations. -/
theorem CentralizesMod.iInf_right {ι : Sort*} {α β : M → M → Prop} {δ : ι → M → M → Prop}
    (h : ∀ i, CentralizesMod L α β (δ i)) : CentralizesMod L α β (⨅ i, δ i) := by
  intro n t ht a b hab u v huv hta
  simp only [iInf_apply, iInf_Prop_eq] at hta ⊢; exact fun i ↦ h i n t ht hab huv (hta i)

/-- Centralization `C(α, β; δ)` is closed under `sInf` of any set of congruences. -/
theorem CentralizesMod.sInf_congruence {α β : M → M → Prop} {S : Set (L.Congruence M)}
    (h : ∀ δ ∈ S, CentralizesMod L α β δ) : CentralizesMod L α β (sInf S : L.Congruence M) :=
  fun n t ht _ _ hab _ _ huv hta ↦
    Congruence.sInf_rel.mpr fun δ hδ ↦ h δ hδ n t ht hab huv (Congruence.sInf_rel.mp hta δ hδ)

/-- Binary intersection closure of `CentralizesMod` in its third argument. -/
theorem CentralizesMod.inf_right {α β δ₁ δ₂ : M → M → Prop}
    (h₁ : CentralizesMod L α β δ₁) (h₂ : CentralizesMod L α β δ₂) :
    CentralizesMod L α β (δ₁ ⊓ δ₂) :=
  fun n t ht _ _ hab _ _ huv hta ↦ ⟨h₁ n t ht hab huv hta.1, h₂ n t ht hab huv hta.2⟩

/-- `CentralizesMod` is antitone in its first relation argument. -/
theorem CentralizesMod.anti_left {α₁ α₂ β δ : M → M → Prop}
    (hα : ∀ ⦃x y⦄, α₁ x y → α₂ x y) (h : CentralizesMod L α₂ β δ) : CentralizesMod L α₁ β δ :=
  fun n t ht _ _ hab _ _ huv hta ↦ h n t ht (hα hab) huv hta

/-- `CentralizesMod` is antitone in its second relation argument. -/
theorem CentralizesMod.anti_right {α β₁ β₂ δ : M → M → Prop}
    (hβ : ∀ ⦃x y⦄, β₁ x y → β₂ x y) (h : CentralizesMod L α β₂ δ) : CentralizesMod L α β₁ δ :=
  fun n t ht _ _ hab _ _ huv hta ↦ h n t ht hab (fun i ↦ hβ (huv i)) hta

/-- Relational union additivity in the first argument: `C(⋃_i α_i, β; δ) ↔ ∀ i, C(α_i, β; δ)`. -/
theorem centralizesMod_iSup_rel_left_iff {ι : Sort*} {α : ι → M → M → Prop} {β δ : M → M → Prop} :
    CentralizesMod L (⨆ i, α i) β δ ↔ ∀ i, CentralizesMod L (α i) β δ := by
  rw [← le_leftCentralizer_iff]; change (⨆ i, α i) ≤ leftCentralizer L β δ ↔ _
  rw [iSup_le_iff]; exact forall_congr' fun _ ↦ le_leftCentralizer_iff

/-- Equivalence-closure characterization of an indexed join `⨆ i, α i` in `L.Congruence M`. -/
theorem Congruence.iSup_rel_iff_reflTransGen {ι : Sort*} {α : ι → L.Congruence M} {x y : M} :
    (⨆ i, α i) x y ↔ Relation.ReflTransGen (fun u v ↦ ∃ i, α i u v) x y := by
  have heq : (⨆ i, α i) = Congruence.conGen (fun u v ↦ ∃ i, α i u v) :=
    le_antisymm (iSup_le fun i _ _ h ↦ Congruence.le_conGen_of_rel ⟨i, h⟩)
      (Congruence.conGen_le_iff.mpr fun _ _ ⟨i, h⟩ ↦ le_iSup α i h)
  rw [heq, Congruence.conGen_iff_reflTransGen_malcevStep]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      rcases hs with ⟨p, a, b, hp, ⟨i, hab⟩ | ⟨i, hba⟩, rfl, rfl⟩
      exacts [ih.tail ⟨i, hp.congr_congruence (α i) hab⟩,
        ih.tail ⟨i, hp.congr_congruence (α i) ((α i).symm hba)⟩]
  · induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (Congruence.le_malcevStep hs)

/-- Congruence join additivity in the first argument. -/
theorem centralizesMod_iSup_left_iff {ι : Sort*} {α : ι → L.Congruence M} {β δ : M → M → Prop} :
    CentralizesMod L (⨆ i, α i : L.Congruence M) β δ ↔ ∀ i, CentralizesMod L (α i) β δ := by
  refine ⟨fun h i ↦ h.anti_left (le_iSup α i : α i ≤ ⨆ j, α j),
    fun h n t ht a b hab u v huv hta ↦ ?_⟩
  replace hab := Congruence.iSup_rel_iff_reflTransGen.mp hab
  induction hab with
  | refl => exact hta
  | tail _ hs ih => rcases hs with ⟨i, hxb⟩; exact h i n t ht hxb huv ih

/-- Binary congruence join additivity in the first argument. -/
theorem centralizesMod_sup_left_iff {α₁ α₂ : L.Congruence M} {β δ : M → M → Prop} :
    CentralizesMod L (α₁ ⊔ α₂ : L.Congruence M) β δ ↔
      CentralizesMod L α₁ β δ ∧ CentralizesMod L α₂ β δ := by
  refine ⟨fun h ↦ ⟨h.anti_left (le_sup_left : α₁ ≤ α₁ ⊔ α₂),
      h.anti_left (le_sup_right : α₂ ≤ α₁ ⊔ α₂)⟩, fun ⟨h₁, h₂⟩ n t ht a b hab u v huv hta ↦ ?_⟩
  replace hab := Congruence.sup_rel_iff_reflTransGen.mp hab
  induction hab with
  | refl => exact hta
  | tail _ hs ih => exact hs.elim (fun hxb ↦ h₁ n t ht hxb huv ih) (fun hxb ↦ h₂ n t ht hxb huv ih)

/-- Any congruence `δ` containing `α` satisfies `C(α, β; δ)` for every relation `β`. -/
theorem centralizesMod_of_le_left {α : M → M → Prop} {δ : L.Congruence M}
    (h : ∀ ⦃x y⦄, α x y → δ x y) (β : M → M → Prop) : CentralizesMod L α β δ :=
  fun _ _ ht _ _ hab _ _ _ hta ↦
    δ.trans (δ.symm (ht.congr_congruence δ (h hab) fun _ ↦ δ.refl _))
      (δ.trans hta (ht.congr_congruence δ (h hab) fun _ ↦ δ.refl _))

/-- Any congruence `δ` containing `β` satisfies `C(α, β; δ)` for every relation `α`. -/
theorem centralizesMod_of_le_right (α : M → M → Prop) {β : M → M → Prop} {δ : L.Congruence M}
    (h : ∀ ⦃x y⦄, β x y → δ x y) : CentralizesMod L α β δ :=
  fun _ _ ht _ b _ _ _ huv _ ↦ ht.congr_congruence δ (δ.refl b) fun i ↦ h (huv i)

/-- Left annihilation `[⊥, β']_M = ⊥` for any binary relation `β' : M → M → Prop`. -/
@[simp] theorem sInf_centralizesMod_bot_left (β' : M → M → Prop) :
    sInf {δ : L.Congruence M | CentralizesMod L (⊥ : L.Congruence M) β' δ} = ⊥ :=
  le_bot_iff.mp (sInf_le (centralizesMod_of_le_left (fun _ _ h ↦ h) β'))

/-- Right annihilation `[α', ⊥]_M = ⊥` for any binary relation `α' : M → M → Prop`. -/
@[simp] theorem sInf_centralizesMod_bot_right (α' : M → M → Prop) :
    sInf {δ : L.Congruence M | CentralizesMod L α' (⊥ : L.Congruence M) δ} = ⊥ :=
  le_bot_iff.mp (sInf_le (centralizesMod_of_le_right α' fun _ _ h ↦ h))

/-- Restricting congruences `α, β, δ` to `S : L.Substructure M` preserves `CentralizesMod`. -/
theorem CentralizesMod.restrictSubstructure {S : L.Substructure M} {α β δ : L.Congruence M}
    (h : CentralizesMod L α β δ) :
    CentralizesMod L (α.restrict S) (β.restrict S) (δ.restrict S) := by
  intro n t ht a b hab u v huv hta
  obtain ⟨t', ht', hval⟩ := ht.liftSubstructure
  rw [Congruence.restrict_rel] at hab hta ⊢
  rw [← hval a u, ← hval a v] at hta; rw [← hval b u, ← hval b v]
  exact h n t' ht' hab (fun i ↦ huv i) hta

namespace Congruence
/-- Term-condition congruence commutator `α.commutator β` (`[α, β]_M`). -/
def commutator (α β : L.Congruence M) : L.Congruence M :=
  sInf {δ : L.Congruence M | CentralizesMod L α β δ}

/-- Definitional unfolding of `α.commutator β`. -/
theorem commutator_def (α β : L.Congruence M) :
    α.commutator β = sInf {δ : L.Congruence M | CentralizesMod L α β δ} := rfl

/-- Every congruence `α` centralizes `β` modulo `α.commutator β`. -/
theorem centralizesMod_commutator (α β : L.Congruence M) :
    CentralizesMod L α β (α.commutator β) := CentralizesMod.sInf_congruence fun _ hδ ↦ hδ

/-- Any congruence `δ` satisfying `CentralizesMod L α β δ` upper-bounds `α.commutator β`. -/
theorem commutator_le_of_centralizesMod {α β δ : L.Congruence M}
    (h : CentralizesMod L α β δ) : α.commutator β ≤ δ := sInf_le h

/-- `α.commutator β` is the least congruence `δ` satisfying `CentralizesMod L α β δ`. -/
theorem isLeast_commutator (α β : L.Congruence M) :
    IsLeast {δ : L.Congruence M | CentralizesMod L α β δ} (α.commutator β) :=
  ⟨centralizesMod_commutator α β, fun _ hδ ↦ commutator_le_of_centralizesMod hδ⟩

/-- Vanishing criterion for the commutator: `α.commutator β = ⊥` iff `C(α, β; ⊥)`. -/
@[grind =] theorem commutator_eq_bot_iff {α β : L.Congruence M} :
    α.commutator β = ⊥ ↔ CentralizesMod L α β (⊥ : L.Congruence M) :=
  ⟨fun h ↦ h ▸ centralizesMod_commutator α β,
   fun h ↦ le_bot_iff.mp (commutator_le_of_centralizesMod h)⟩

/-- Monotonicity of `Congruence.commutator` in both congruence arguments. -/
theorem commutator_mono {α₁ α₂ β₁ β₂ : L.Congruence M} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    α₁.commutator β₁ ≤ α₂.commutator β₂ :=
  commutator_le_of_centralizesMod (((centralizesMod_commutator α₂ β₂).anti_left hα).anti_right hβ)

/-- Left upper bound `α.commutator β ≤ α`. -/
theorem commutator_le_left (α β : L.Congruence M) : α.commutator β ≤ α :=
  commutator_le_of_centralizesMod (centralizesMod_of_le_left (fun _ _ h ↦ h) β)

/-- Right upper bound `α.commutator β ≤ β`. -/
theorem commutator_le_right (α β : L.Congruence M) : α.commutator β ≤ β :=
  commutator_le_of_centralizesMod (centralizesMod_of_le_right α fun _ _ h ↦ h)

/-- Sub-meet bound `[α, β]_M ≤ α ⊓ β` for all congruences `α, β : L.Congruence M`. -/
theorem commutator_le_inf (α β : L.Congruence M) : α.commutator β ≤ α ⊓ β :=
  le_inf (commutator_le_left α β) (commutator_le_right α β)

/-- Left annihilation of the congruence commutator: `(⊥ : L.Congruence M).commutator β = ⊥`. -/
@[simp] theorem bot_commutator (β : L.Congruence M) : (⊥ : L.Congruence M).commutator β = ⊥ :=
  le_bot_iff.mp (commutator_le_left ⊥ β)

/-- Right annihilation of the congruence commutator: `α.commutator ⊥ = ⊥`. -/
@[simp] theorem commutator_bot (α : L.Congruence M) : α.commutator ⊥ = ⊥ :=
  le_bot_iff.mp (commutator_le_right α ⊥)

/-- Superadditivity of `Congruence.commutator` over binary joins in the first argument. -/
theorem sup_commutator_le (α₁ α₂ β : L.Congruence M) :
    α₁.commutator β ⊔ α₂.commutator β ≤ (α₁ ⊔ α₂).commutator β :=
  sup_le (commutator_mono le_sup_left le_rfl) (commutator_mono le_sup_right le_rfl)

/-- Superadditivity of `Congruence.commutator` over indexed joins in the first argument. -/
theorem iSup_commutator_le {ι : Sort*} (α : ι → L.Congruence M) (β : L.Congruence M) :
    (⨆ i, (α i).commutator β) ≤ (⨆ i, α i).commutator β :=
  iSup_le fun i ↦ commutator_mono (le_iSup α i) le_rfl

/-- Subalgebra restriction bound `[α|_S, β|_S]_S ≤ [α, β]_M|_S` for `S : L.Substructure M`. -/
theorem commutator_restrict_le (S : L.Substructure M) (α β : L.Congruence M) :
    (α.restrict S).commutator (β.restrict S) ≤ (α.commutator β).restrict S :=
  commutator_le_of_centralizesMod (centralizesMod_commutator α β).restrictSubstructure
end Congruence
end TermConditionAndCommutator

section Abelian
/-- An `L`-structure `M` is *abelian* if `[⊤, ⊤]_M = ⊥` in `L.Congruence M`. -/
def IsAbelianStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  (⊤ : L.Congruence M).commutator ⊤ = ⊥

/-- Definitional unfolding of `IsAbelianStructure L M`. -/
theorem isAbelianStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsAbelianStructure L M = ((⊤ : L.Congruence M).commutator ⊤ = ⊥) := rfl
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Characterization of `IsAbelianStructure L M` as `(⊤ : L.Congruence M).commutator ⊤ = ⊥`. -/
@[simp, grind =] theorem isAbelianStructure_iff :
    IsAbelianStructure L M ↔ (⊤ : L.Congruence M).commutator ⊤ = ⊥ := Iff.rfl

/-- Characterization of `IsAbelianStructure L M` via centralization `C(⊤, ⊤; ⊥)`. -/
theorem isAbelianStructure_iff_centralizesMod :
    IsAbelianStructure L M ↔ CentralizesMod L (⊤ : M → M → Prop) ⊤ (⊥ : L.Congruence M) :=
  Congruence.commutator_eq_bot_iff

/-- On an abelian `L`-structure `M`, every congruence commutator `[α, β]_M` vanishes. -/
theorem IsAbelianStructure.commutator_eq_bot (h : IsAbelianStructure L M)
    (α β : L.Congruence M) : α.commutator β = ⊥ :=
  le_bot_iff.mp ((Congruence.commutator_mono le_top le_top).trans_eq h)

/-- On an abelian `L`-structure `M`, the commutator of any binary relations `α, β` vanishes. -/
theorem IsAbelianStructure.sInf_centralizesMod_eq_bot (h : IsAbelianStructure L M)
    (α β : M → M → Prop) : sInf {δ : L.Congruence M | CentralizesMod L α β δ} = ⊥ :=
  le_bot_iff.mp <| sInf_le <|
    ((isAbelianStructure_iff_centralizesMod.mp h).anti_left fun _ _ _ ↦ trivial).anti_right
      fun _ _ _ ↦ trivial
end Abelian

/-! ### Congruence Modularity, Congruence Distributivity, and Step Chains -/

section ModularityAndDistributivity
/-- An `L`-structure `M` is *congruence-modular* if `L.Congruence M` is a modular lattice. -/
def IsCongruenceModular (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsModularLattice (L.Congruence M)

/-- Definitional unfolding of `IsCongruenceModular L M`. -/
theorem isCongruenceModular_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongruenceModular L M = IsModularLattice (L.Congruence M) := rfl

/-- Characterization of `IsCongruenceModular L M` as `IsModularLattice (L.Congruence M)`. -/
@[simp, grind =] theorem isCongruenceModular_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsCongruenceModular L M ↔ IsModularLattice (L.Congruence M) := Iff.rfl

/-- An `L`-structure `M` is *congruence-distributive* if `L.Congruence M` is distributive. -/
def IsCongruenceDistributive (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsDistribLattice (L.Congruence M)

/-- Definitional unfolding of `IsCongruenceDistributive L M`. -/
theorem isCongruenceDistributive_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongruenceDistributive L M = IsDistribLattice (L.Congruence M) := rfl

/-- Characterization of `IsCongruenceDistributive L M` as `IsDistribLattice (L.Congruence M)`. -/
@[simp, grind =] theorem isCongruenceDistributive_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsCongruenceDistributive L M ↔ IsDistribLattice (L.Congruence M) := Iff.rfl

/-- A class `K` of bundled `L`-structures is *congruence-modular* if every `A ∈ K` is. -/
def IsCongruenceModularClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsCongruenceModular L A

/-- Definitional unfolding of `IsCongruenceModularClass K`. -/
theorem isCongruenceModularClass_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    IsCongruenceModularClass K = ∀ A ∈ K, IsCongruenceModular L A := rfl

/-- Pointwise characterization of `IsCongruenceModularClass K` across members `A ∈ K`. -/
@[simp, grind =] theorem isCongruenceModularClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruenceModularClass K ↔ ∀ A ∈ K, IsCongruenceModular L A := Iff.rfl

/-- A class `K` of bundled `L`-structures is *congruence-distributive* if every `A ∈ K` is. -/
def IsCongruenceDistributiveClass {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ A ∈ K, IsCongruenceDistributive L A

/-- Definitional unfolding of `IsCongruenceDistributiveClass K`. -/
theorem isCongruenceDistributiveClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    IsCongruenceDistributiveClass K = ∀ A ∈ K, IsCongruenceDistributive L A := rfl

/-- Pointwise characterization of `IsCongruenceDistributiveClass K` across members `A ∈ K`. -/
@[simp, grind =] theorem isCongruenceDistributiveClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruenceDistributiveClass K ↔ ∀ A ∈ K, IsCongruenceDistributive L A := Iff.rfl

/-- Every congruence-distributive `L`-structure is congruence-modular. -/
theorem IsCongruenceDistributive.isCongruenceModular {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsCongruenceDistributive L M) : IsCongruenceModular L M :=
  @IsDistribLattice.toIsModularLattice (L.Congruence M) _ h

/-- Every congruence-distributive class of `L`-structures is congruence-modular. -/
theorem IsCongruenceDistributiveClass.isCongruenceModularClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsCongruenceDistributiveClass K) :
    IsCongruenceModularClass K := fun A hA ↦ (hK A hA).isCongruenceModular

section SurjectiveTransfer
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
private lemma comap_sup_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (d₁ d₂ : L.Congruence N) : (d₁ ⊔ d₂).comap φ = d₁.comap φ ⊔ d₂.comap φ := by
  have hker : Congruence.ker φ ≤ d₁.comap φ ⊔ d₂.comap φ :=
    (Congruence.ker_le_comap φ d₁).trans le_sup_left
  rw [← Congruence.comap_map_of_surjective_of_ker_le hφ hker, Congruence.map_sup,
    Congruence.map_comap_of_surjective hφ, Congruence.map_comap_of_surjective hφ]

private lemma comap_le_comap_iff_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    {d₁ d₂ : L.Congruence N} : d₁.comap φ ≤ d₂.comap φ ↔ d₁ ≤ d₂ :=
  ⟨fun h ↦ Congruence.map_comap_of_surjective hφ d₁ ▸ Congruence.map_comap_of_surjective hφ d₂ ▸
    Congruence.map_mono φ h, Congruence.comap_mono φ⟩

/-- Congruence modularity descends along surjective `L`-homomorphisms. -/
theorem IsCongruenceModular.of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruenceModular L M) : IsCongruenceModular L N := by
  let _ : IsModularLattice (L.Congruence M) := hM
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  rw [← comap_le_comap_iff_of_surjective hφ, Congruence.comap_inf, comap_sup_of_surjective hφ,
    comap_sup_of_surjective hφ, Congruence.comap_inf]
  exact sup_inf_le_assoc_of_le (y.comap φ) (Congruence.comap_mono φ hxz)

/-- Congruence distributivity descends along surjective `L`-homomorphisms. -/
theorem IsCongruenceDistributive.of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruenceDistributive L M) : IsCongruenceDistributive L N := by
  let _ : IsDistribLattice (L.Congruence M) := hM
  refine ⟨fun x y z ↦ ?_⟩
  rw [← comap_le_comap_iff_of_surjective hφ, Congruence.comap_inf, comap_sup_of_surjective hφ,
    comap_sup_of_surjective hφ, comap_sup_of_surjective hφ, Congruence.comap_inf]
  exact IsDistribLattice.le_sup_inf (x.comap φ) (y.comap φ) (z.comap φ)

/-- Congruence modularity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isCongruenceModular_iff (e : M ≃[L] N) :
    IsCongruenceModular L M ↔ IsCongruenceModular L N :=
  ⟨IsCongruenceModular.of_surjective (φ := e.toHom) e.surjective,
   IsCongruenceModular.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Congruence distributivity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isCongruenceDistributive_iff (e : M ≃[L] N) :
    IsCongruenceDistributive L M ↔ IsCongruenceDistributive L N :=
  ⟨IsCongruenceDistributive.of_surjective (φ := e.toHom) e.surjective,
   IsCongruenceDistributive.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩
end SurjectiveTransfer

namespace Congruence
/-- Balanced `m`-fold step chain `S_m(α, θ)` between binary relations `α, θ` on `X`. -/
def StepChain {X : Type*} (α θ : X → X → Prop) : ℕ → X → X → Prop
  | 0, a, d => α a d
  | m + 1, a, d => ∃ b c : X, StepChain α θ m a b ∧ θ b c ∧ StepChain α θ m c d

/-- Depth-zero balanced step chain `StepChain α θ 0 a d` is `α a d`. -/
@[simp, grind =] theorem stepChain_zero {X : Type*} {α θ : X → X → Prop} {a d : X} :
    StepChain α θ 0 a d ↔ α a d := Iff.rfl

/-- Recursive step characterization of `StepChain α θ (m + 1) a d`. -/
@[simp, grind =] theorem stepChain_succ {X : Type*} {α θ : X → X → Prop} {m : ℕ} {a d : X} :
    StepChain α θ (m + 1) a d ↔
      ∃ b c : X, StepChain α θ m a b ∧ θ b c ∧ StepChain α θ m c d := Iff.rfl
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Reflexivity of balanced `m`-fold step chains between congruences `α, θ`. -/
theorem stepChain_refl (α θ : L.Congruence M) : ∀ (m : ℕ) (x : M), StepChain α θ m x x
  | 0, x => α.refl x
  | m + 1, x => ⟨x, x, stepChain_refl α θ m x, θ.refl x, stepChain_refl α θ m x⟩

/-- Symmetry of balanced `m`-fold step chains between congruences `α, θ`. -/
theorem stepChain_symm (α θ : L.Congruence M) :
    ∀ {m : ℕ} ⦃x y : M⦄, StepChain α θ m x y → StepChain α θ m y x
  | 0, _, _, h => α.symm h
  | _ + 1, _, _, ⟨b, c, hxb, hbc, hcy⟩ =>
    ⟨c, b, stepChain_symm α θ hcy, θ.symm hbc, stepChain_symm α θ hxb⟩

/-- Monotonicity of balanced step chains in their depth parameter `m`. -/
theorem stepChain_mono_nat (α θ : L.Congruence M) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x y : M}
    (h : StepChain α θ m₁ x y) : StepChain α θ m₂ x y := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ⟨y, y, ih, θ.refl y, stepChain_refl α θ _ y⟩

/-- Compatibility of balanced `m`-fold step chains with realization of any term `t : L.Term ι`. -/
theorem stepChain_realize_term {ι : Type*} (α θ : L.Congruence M) (t : L.Term ι) :
    ∀ {m : ℕ} {u v : ι → M},
      (∀ i, StepChain α θ m (u i) (v i)) → StepChain α θ m (t.realize u) (t.realize v)
  | 0, _, _, huv => α.realize_term_equiv t huv
  | _ + 1, _, _, huv => by
    choose b c h₁ h₂ h₃ using huv
    exact ⟨t.realize b, t.realize c,
      stepChain_realize_term α θ t h₁, θ.realize_term_equiv t h₂, stepChain_realize_term α θ t h₃⟩

/-- Every pair related by the binary join `α ⊔ θ` is witnessed by some balanced step chain
`StepChain α θ m`. -/
theorem exists_stepChain_of_sup {α θ : L.Congruence M} {x y : M} (hxy : (α ⊔ θ) x y) :
    ∃ m : ℕ, StepChain α θ m x y := by
  replace hxy := sup_rel_iff_reflTransGen.mp hxy
  induction hxy with
  | refl => exact ⟨0, α.refl x⟩
  | @tail u _ _ hs ih =>
    rcases ih with ⟨m, hm⟩
    exact hs.elim (fun hα ↦ ⟨m + 1, u, u, hm, θ.refl u, stepChain_mono_nat α θ m.zero_le hα⟩)
      fun hθ ↦ ⟨m + 1, u, _, hm, hθ, stepChain_refl α θ m _⟩
end Congruence
end ModularityAndDistributivity

/-! ### Boolean Abelian Separation Witnesses -/

section BooleanAbelianWitnesses
/-- On `BoolXor`, `⊤` centralizes `⊤` modulo `⊥`. -/
theorem centralizesMod_boolXor_top :
    CentralizesMod binLanguage (⊤ : BoolXor → BoolXor → Prop) ⊤
      (⊥ : binLanguage.Congruence BoolXor) := fun _ _ ht a b _ u v _ heq ↦
  Congruence.bot_rel.mpr <| BoolXor.ext <|
    (by decide : ∀ x₁ x₂ y₁ y₂ : Bool, x₁ = x₂ → (x₁ != x₂) = (y₁ != y₂) → y₁ = y₂)
      _ _ _ _ (congrArg BoolXor.toBool (Congruence.bot_rel.mp heq)) (ht.bxor_invariant a b u v)

/-- Positive witness for `IsAbelianStructure`: `BoolXor` is an abelian `binLanguage`-structure. -/
theorem isAbelianStructure_boolXor : IsAbelianStructure binLanguage BoolXor :=
  isAbelianStructure_iff_centralizesMod.mpr centralizesMod_boolXor_top

/-- On `BoolXor`, `(⟨false⟩, ⟨true⟩)` belongs to `leftCentralizer binLanguage ⊤ ⊥`. -/
theorem leftCentralizer_boolXor_top :
    leftCentralizer binLanguage (⊤ : BoolXor → BoolXor → Prop)
      (⊥ : binLanguage.Congruence BoolXor) ⟨false⟩ ⟨true⟩ :=
  le_leftCentralizer_iff.mpr centralizesMod_boolXor_top trivial

private lemma isPolyOp_boolAnd_and :
    IsPolyOp binLanguage (fun (a : BoolAnd) (u : Fin 1 → BoolAnd) ↦ ⟨a.toBool && (u 0).toBool⟩) :=
  .funMap binOp (g := Fin.cases (fun a _ ↦ a) (fun _ _ u ↦ u 0))
    (Fin.cases .fst fun _ ↦ .proj 0)

/-- On `BoolAnd`, `(⟨false⟩, ⟨true⟩)` does not belong to `leftCentralizer binLanguage ⊤ ⊥`. -/
theorem not_leftCentralizer_boolAnd_top :
    ¬ leftCentralizer binLanguage (⊤ : BoolAnd → BoolAnd → Prop)
      (⊥ : binLanguage.Congruence BoolAnd) ⟨false⟩ ⟨true⟩ := fun hL ↦
  Bool.false_ne_true <| congrArg BoolAnd.toBool <| Congruence.bot_rel.mp <|
    hL 1 _ isPolyOp_boolAnd_and (u := fun _ ↦ ⟨false⟩) (v := fun _ ↦ ⟨true⟩)
      (fun _ ↦ trivial) (Congruence.bot_rel.mpr rfl)

/-- Negative witness for `IsAbelianStructure`: `BoolAnd` is not abelian. -/
theorem not_isAbelianStructure_boolAnd : ¬ IsAbelianStructure binLanguage BoolAnd := fun hA ↦
  not_leftCentralizer_boolAnd_top <|
    le_leftCentralizer_iff.mpr (isAbelianStructure_iff_centralizesMod.mp hA) trivial

/-- On `BoolAnd`, the commutator `[⊤, ⊤]` equals `⊤`. -/
theorem commutator_top_boolAnd : (⊤ : binLanguage.Congruence BoolAnd).commutator ⊤ = ⊤ := by
  refine eq_top_iff.mpr fun x y _ ↦ ?_
  let δ := (⊤ : binLanguage.Congruence BoolAnd).commutator ⊤
  have h01 : δ ⟨false⟩ ⟨true⟩ := by
    by_contra hnot
    refine not_isAbelianStructure_boolAnd (Congruence.ext fun ⟨a⟩ ⟨b⟩ ↦ ⟨fun hab ↦ ?_,
      fun hab ↦ (Congruence.bot_rel.mp hab) ▸ δ.refl ⟨a⟩⟩)
    cases a <;> cases b
    exacts [Congruence.bot_rel.mpr rfl, False.elim (hnot hab),
      False.elim (hnot (δ.symm hab)), Congruence.bot_rel.mpr rfl]
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
  exacts [δ.refl _, h01, δ.symm h01, δ.refl _]
end BooleanAbelianWitnesses

end FirstOrder.Language
