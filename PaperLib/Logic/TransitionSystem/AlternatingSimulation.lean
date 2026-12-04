module

public import PaperLib.Logic.TransitionSystem.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Alternating Simulation Relations and Controller Refinement

This module develops alternating simulation relations, approximate alternating simulations,
controller refinement, and closed-loop trajectory preservation on action-labeled transition
systems `T : A → SetRel P P` equipped with state-dependent enabled control-input sets
`E : P → Set A`, supporting heterogeneous input alphabets `A₁ : Type v₁` and `A₂ : Type v₂`:

- Exact alternating simulations (`SetRel.IsAltSimulation`), full alternating simulations
  (`SetRel.IsFullAltSimulation`), and the alternating simulation preorder (`SetRel.AltSimulates`),
  together with identity, relational composition, and binary/set-theoretic/indexed union closure,
  preorder reflexivity and transitivity, and bridges to plain simulations (`SetRel.IsSimulation`).
- Pseudometric $\varepsilon$-approximate alternating simulations (`SetRel.IsApproxAltSimulation` and
  `SetRel.ApproxAltSimulates`) into an output space `Y` with `[PseudoMetricSpace Y]`, including
  exact reduction, identity, triangle-inequality composition, union closure, and precision
  monotonicity.
- Closed-loop runs (`SetRel.IsClosedLoopRun`), state-feedback and augmented-state controller
  refinement (`SetRel.IsAltSimulation.exists_refined_controller`,
  `SetRel.IsAltSimulation.exists_product_refined_controller`), and closed-loop trajectory
  preservation for both exact and approximate alternating simulations
  (`SetRel.IsAltSimulation.exists_closedLoopRun_of_refined`,
  `SetRel.IsApproxAltSimulation.exists_closedLoopRun_of_refined`).
- Concrete non-vacuity, asymmetric controllability separation, and refinement-uniqueness sharpness
  witnesses on the infinite state carrier `ℤ`.

## Main declarations

- `SetRel.IsAltSimulation`, `SetRel.isAltSimulation_def`, `SetRel.isAltSimulation_iff`,
  `SetRel.IsAltSimulation.step`, `SetRel.isAltSimulation_id`, `SetRel.IsAltSimulation.comp`,
  `SetRel.IsAltSimulation.union`, `SetRel.isAltSimulation_sUnion`, `SetRel.isAltSimulation_iUnion`.
- `SetRel.IsFullAltSimulation`, `SetRel.isFullAltSimulation_def`,
  `SetRel.isFullAltSimulation_iff`, `SetRel.IsFullAltSimulation.step`,
  `SetRel.isFullAltSimulation_id`, `SetRel.IsFullAltSimulation.comp`,
  `SetRel.AltSimulates`, `SetRel.altSimulates_def`, `SetRel.altSimulates_iff`,
  `SetRel.AltSimulates.refl`, `SetRel.AltSimulates.trans`.
- `SetRel.IsApproxAltSimulation`, `SetRel.isApproxAltSimulation_def`,
  `SetRel.isApproxAltSimulation_iff`, `SetRel.IsApproxAltSimulation.dist_le`,
  `SetRel.IsApproxAltSimulation.step`, `SetRel.isAltSimulation_of_isApproxAltSimulation`,
  `SetRel.isApproxAltSimulation_id`, `SetRel.IsApproxAltSimulation.comp`,
  `SetRel.ApproxAltSimulates`, `SetRel.approxAltSimulates_def`, `SetRel.approxAltSimulates_iff`,
  `SetRel.altSimulates_of_approxAltSimulates`, `SetRel.ApproxAltSimulates.refl`,
  `SetRel.ApproxAltSimulates.trans`.
- `SetRel.IsClosedLoopRun`, `SetRel.isClosedLoopRun_def`, `SetRel.isClosedLoopRun_iff`,
  `SetRel.IsClosedLoopRun.step`, `SetRel.IsAltSimulation.exists_refined_controller`,
  `SetRel.IsAltSimulation.exists_refined_controller_of_map`,
  `SetRel.IsAltSimulation.exists_product_refined_controller`,
  `SetRel.IsAltSimulation.exists_closedLoopRun_of_refined`,
  `SetRel.IsAltSimulation.exists_closedLoopRun_of_product_refined`,
  `SetRel.IsApproxAltSimulation.exists_refined_controller`,
  `SetRel.IsApproxAltSimulation.exists_closedLoopRun_of_refined`.
- `SetRel.isAltSimulation_unit_iff_isSimulation_inv`,
  `SetRel.IsSimulation.isAltSimulation_of_deterministic`.
- `SetRel.exists_nontrivial_approxAltSimulates`, `SetRel.exists_nontrivial_altSimulates`,
  `SetRel.exists_nontrivial_altSimulates_not_symm`,
  `SetRel.not_exists_state_refined_controller_of_nonfunctional`.
-/

universe u v v₁ v₂ v₃ w w₁ w₂ w₃ ι

namespace SetRel

private lemma exists_closedLoopRun_aux {P₁ : Type w₁} {P₂ : Type w₂}
    {W₁ : Set P₁} {R : SetRel P₁ P₂} {step₁ : P₁ → SetRel P₁ P₁}
    (hinv : ∀ p₁ ∈ W₁, ∀ p₁', (p₁, p₁') ∈ step₁ p₁ → p₁' ∈ W₁)
    {p₁ : P₁} (hp₁ : p₁ ∈ W₁) {p₂ : P₂} (hp₁₂ : (p₁, p₂) ∈ R)
    {ξ : ℕ → P₂} (hξ0 : ξ 0 = p₂)
    (hstep : ∀ k (x : P₁), x ∈ W₁ → (x, ξ k) ∈ R →
      ∃ x' : P₁, (x, x') ∈ step₁ x ∧ (x', ξ (k + 1)) ∈ R) :
    ∃ s : ℕ → P₁, s 0 = p₁ ∧ (∀ k : ℕ, (s k, s (k + 1)) ∈ step₁ (s k)) ∧
      ∀ k : ℕ, s k ∈ W₁ ∧ (s k, ξ k) ∈ R := by
  classical
  let seq : ∀ k : ℕ, { x : P₁ // x ∈ W₁ ∧ (x, ξ k) ∈ R } :=
    Nat.rec ⟨p₁, hp₁, hξ0 ▸ hp₁₂⟩ fun k cur ↦
      let ex := hstep k cur.1 cur.2.1 cur.2.2
      ⟨Classical.choose ex, hinv cur.1 cur.2.1 _ (Classical.choose_spec ex).1,
        (Classical.choose_spec ex).2⟩
  refine ⟨fun k ↦ (seq k).1, rfl, fun k ↦ ?_, fun k ↦ (seq k).2⟩
  exact (Classical.choose_spec (hstep k (seq k).1 (seq k).2.1 (seq k).2.2)).1

end SetRel

public section

section AlternatingSimulations

namespace SetRel

section ExactAltSimulation

variable {A : Type v} {A₁ : Type v₁} {A₂ : Type v₂} {A₃ : Type v₃}
variable {P : Type w} {P₁ : Type w₁} {P₂ : Type w₂} {P₃ : Type w₃}

/-- A relation `R : SetRel P₁ P₂` is an *alternating simulation* from `(T₁, E₁)` to `(T₂, E₂)` if
for every related pair `(p₁, p₂) ∈ R` and every enabled abstract input `a₁ ∈ E₁ p₁`, there exists
an enabled concrete input `a₂ ∈ E₂ p₂` such that every concrete `a₂`-successor `p₂'` of `p₂` is
matched by an abstract `a₁`-successor `p₁'` of `p₁` with `(p₁', p₂') ∈ R`. -/
@[expose]
def IsAltSimulation (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (R : SetRel P₁ P₂) : Prop :=
  ∀ p₁ p₂, (p₁, p₂) ∈ R → ∀ a₁ ∈ E₁ p₁, ∃ a₂ ∈ E₂ p₂,
    ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R

/-- Definitional expansion of `SetRel.IsAltSimulation`. -/
lemma isAltSimulation_def (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (R : SetRel P₁ P₂) :
    IsAltSimulation T₁ E₁ T₂ E₂ R =
      (∀ p₁ p₂, (p₁, p₂) ∈ R → ∀ a₁ ∈ E₁ p₁, ∃ a₂ ∈ E₂ p₂,
        ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsAltSimulation`. -/
theorem isAltSimulation_iff {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂} :
    IsAltSimulation T₁ E₁ T₂ E₂ R ↔
      ∀ p₁ p₂, (p₁, p₂) ∈ R → ∀ a₁ ∈ E₁ p₁, ∃ a₂ ∈ E₂ p₂,
        ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R := Iff.rfl

/-- Step-projection lemma for `SetRel.IsAltSimulation`. -/
lemma IsAltSimulation.step {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    (hR : IsAltSimulation T₁ E₁ T₂ E₂ R) {p₁ : P₁} {p₂ : P₂} (hp : (p₁, p₂) ∈ R)
    {a₁ : A₁} (ha₁ : a₁ ∈ E₁ p₁) :
    ∃ a₂ ∈ E₂ p₂, ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R :=
  hR p₁ p₂ hp a₁ ha₁

/-- The empty relation is vacuously an alternating simulation. -/
theorem isAltSimulation_empty (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) :
    IsAltSimulation T₁ E₁ T₂ E₂ ∅ := by
  rintro p₁ p₂ hp
  exact False.elim hp

/-- The diagonal relation `SetRel.id` is an alternating simulation on any `(T, E)`. -/
theorem isAltSimulation_id (T : A → SetRel P P) (E : P → Set A) :
    IsAltSimulation T E T E SetRel.id := by
  rintro p q (rfl : p = q) a ha
  exact ⟨a, ha, fun p' hp' ↦ ⟨p', hp', rfl⟩⟩

/-- Relational composition `R₁.comp R₂` of alternating simulations is an alternating simulation. -/
theorem IsAltSimulation.comp {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂}
    {T₃ : A₃ → SetRel P₃ P₃} {E₃ : P₃ → Set A₃}
    {R₁ : SetRel P₁ P₂} {R₂ : SetRel P₂ P₃}
    (h₁ : IsAltSimulation T₁ E₁ T₂ E₂ R₁) (h₂ : IsAltSimulation T₂ E₂ T₃ E₃ R₂) :
    IsAltSimulation T₁ E₁ T₃ E₃ (R₁.comp R₂) := by
  rintro p₁ p₃ ⟨p₂, h₁₂, h₂₃⟩ a₁ ha₁
  obtain ⟨a₂, ha₂, hstep₁⟩ := h₁.step h₁₂ ha₁
  obtain ⟨a₃, ha₃, hstep₂⟩ := h₂.step h₂₃ ha₂
  refine ⟨a₃, ha₃, fun p₃' hp₃' ↦ ?_⟩
  obtain ⟨p₂', hp₂', hp₂₃'⟩ := hstep₂ p₃' hp₃'
  obtain ⟨p₁', hp₁', hp₁₂'⟩ := hstep₁ p₂' hp₂'
  exact ⟨p₁', hp₁', ⟨p₂', hp₁₂', hp₂₃'⟩⟩

/-- Binary union `R₁ ∪ R₂` of alternating simulations is an alternating simulation. -/
theorem IsAltSimulation.union {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R₁ R₂ : SetRel P₁ P₂}
    (h₁ : IsAltSimulation T₁ E₁ T₂ E₂ R₁) (h₂ : IsAltSimulation T₁ E₁ T₂ E₂ R₂) :
    IsAltSimulation T₁ E₁ T₂ E₂ (R₁ ∪ R₂) := by
  rintro p₁ p₂ (h | h) a₁ ha₁
  · obtain ⟨a₂, ha₂, hstep⟩ := h₁.step h ha₁
    exact ⟨a₂, ha₂, fun p₂' hp₂' ↦
      let ⟨p₁', hp₁', hr⟩ := hstep p₂' hp₂'
      ⟨p₁', hp₁', Or.inl hr⟩⟩
  · obtain ⟨a₂, ha₂, hstep⟩ := h₂.step h ha₁
    exact ⟨a₂, ha₂, fun p₂' hp₂' ↦
      let ⟨p₁', hp₁', hr⟩ := hstep p₂' hp₂'
      ⟨p₁', hp₁', Or.inr hr⟩⟩

/-- Set-theoretic union `⋃₀ ℛ` of any family of alternating simulations is an alternating
simulation. -/
theorem isAltSimulation_sUnion {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {ℛ : Set (SetRel P₁ P₂)}
    (hℛ : ∀ R ∈ ℛ, IsAltSimulation T₁ E₁ T₂ E₂ R) :
    IsAltSimulation T₁ E₁ T₂ E₂ (⋃₀ ℛ) := by
  rintro p₁ p₂ ⟨R, hRmem, hp⟩ a₁ ha₁
  obtain ⟨a₂, ha₂, hstep⟩ := (hℛ R hRmem).step hp ha₁
  exact ⟨a₂, ha₂, fun p₂' hp₂' ↦
    let ⟨p₁', hp₁', hr⟩ := hstep p₂' hp₂'
    ⟨p₁', hp₁', ⟨R, hRmem, hr⟩⟩⟩

/-- Indexed union `⋃ i, R i` of any family of alternating simulations is an alternating
simulation. -/
theorem isAltSimulation_iUnion {ι : Sort ι} {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : ι → SetRel P₁ P₂}
    (hR : ∀ i, IsAltSimulation T₁ E₁ T₂ E₂ (R i)) :
    IsAltSimulation T₁ E₁ T₂ E₂ (⋃ i, R i) :=
  isAltSimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- A relation `R : SetRel P₁ P₂` is a *full alternating simulation* from `(T₁, E₁)` to `(T₂, E₂)`
if every state `p₁ : P₁` is related to some `p₂ : P₂` and `R` is an alternating simulation. -/
@[expose]
def IsFullAltSimulation (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (R : SetRel P₁ P₂) : Prop :=
  (∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧ IsAltSimulation T₁ E₁ T₂ E₂ R

/-- Definitional expansion of `SetRel.IsFullAltSimulation`. -/
lemma isFullAltSimulation_def (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (R : SetRel P₁ P₂) :
    IsFullAltSimulation T₁ E₁ T₂ E₂ R =
      ((∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧ IsAltSimulation T₁ E₁ T₂ E₂ R) := rfl

/-- Unfolding characterization of `SetRel.IsFullAltSimulation`. -/
theorem isFullAltSimulation_iff {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂} :
    IsFullAltSimulation T₁ E₁ T₂ E₂ R ↔
      (∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧ IsAltSimulation T₁ E₁ T₂ E₂ R := Iff.rfl

/-- Step-projection lemma for `SetRel.IsFullAltSimulation`. -/
lemma IsFullAltSimulation.step {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    (hR : IsFullAltSimulation T₁ E₁ T₂ E₂ R) {p₁ : P₁} {p₂ : P₂} (hp : (p₁, p₂) ∈ R)
    {a₁ : A₁} (ha₁ : a₁ ∈ E₁ p₁) :
    ∃ a₂ ∈ E₂ p₂, ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R :=
  hR.2.step hp ha₁

/-- The diagonal relation `SetRel.id` is a full alternating simulation on any `(T, E)`. -/
theorem isFullAltSimulation_id (T : A → SetRel P P) (E : P → Set A) :
    IsFullAltSimulation T E T E SetRel.id :=
  ⟨fun p ↦ ⟨p, rfl⟩, isAltSimulation_id T E⟩

/-- Relational composition of full alternating simulations is a full alternating simulation. -/
theorem IsFullAltSimulation.comp {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂}
    {T₃ : A₃ → SetRel P₃ P₃} {E₃ : P₃ → Set A₃}
    {R₁ : SetRel P₁ P₂} {R₂ : SetRel P₂ P₃}
    (h₁ : IsFullAltSimulation T₁ E₁ T₂ E₂ R₁) (h₂ : IsFullAltSimulation T₂ E₂ T₃ E₃ R₂) :
    IsFullAltSimulation T₁ E₁ T₃ E₃ (R₁.comp R₂) := by
  refine ⟨fun p₁ ↦ ?_, h₁.2.comp h₂.2⟩
  obtain ⟨p₂, h₁₂⟩ := h₁.1 p₁
  obtain ⟨p₃, h₂₃⟩ := h₂.1 p₂
  exact ⟨p₃, ⟨p₂, h₁₂, h₂₃⟩⟩

/-- System `(T₂, E₂)` *alternatingly simulates* `(T₁, E₁)` if there exists a full alternating
simulation relation `R : SetRel P₁ P₂` from `(T₁, E₁)` to `(T₂, E₂)`. -/
@[expose]
def AltSimulates (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) : Prop :=
  ∃ R : SetRel P₁ P₂, IsFullAltSimulation T₁ E₁ T₂ E₂ R

/-- Definitional expansion of `SetRel.AltSimulates`. -/
lemma altSimulates_def (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) :
    AltSimulates T₁ E₁ T₂ E₂ =
      (∃ R : SetRel P₁ P₂, IsFullAltSimulation T₁ E₁ T₂ E₂ R) := rfl

/-- Unfolding characterization of `SetRel.AltSimulates`. -/
theorem altSimulates_iff {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} :
    AltSimulates T₁ E₁ T₂ E₂ ↔
      ∃ R : SetRel P₁ P₂, IsFullAltSimulation T₁ E₁ T₂ E₂ R := Iff.rfl

/-- Reflexivity of `SetRel.AltSimulates`. -/
theorem AltSimulates.refl (T : A → SetRel P P) (E : P → Set A) :
    AltSimulates T E T E :=
  ⟨SetRel.id, isFullAltSimulation_id T E⟩

/-- Transitivity of `SetRel.AltSimulates`. -/
theorem AltSimulates.trans {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂}
    {T₃ : A₃ → SetRel P₃ P₃} {E₃ : P₃ → Set A₃}
    (h₁₂ : AltSimulates T₁ E₁ T₂ E₂) (h₂₃ : AltSimulates T₂ E₂ T₃ E₃) :
    AltSimulates T₁ E₁ T₃ E₃ := by
  obtain ⟨R₁, hR₁⟩ := h₁₂
  obtain ⟨R₂, hR₂⟩ := h₂₃
  exact ⟨R₁.comp R₂, hR₁.comp hR₂⟩

/-- On single-input (`Unit`-labeled) transition systems with all inputs enabled, alternating
simulation from `T₁` to `T₂` is equivalent to plain simulation of `T₂` by `T₁` along `R.inv`. -/
theorem isAltSimulation_unit_iff_isSimulation_inv
    (T₁ : Unit → SetRel P₁ P₁) (T₂ : Unit → SetRel P₂ P₂) (R : SetRel P₁ P₂) :
    IsAltSimulation T₁ (fun _ ↦ Set.univ) T₂ (fun _ ↦ Set.univ) R ↔
      IsSimulation T₂ T₁ R.inv := by
  constructor
  · intro hR p₂ p₁ hp₂₁ a p₂' hp₂'
    obtain ⟨a₂, -, hstep⟩ := hR.step hp₂₁ (Set.mem_univ ())
    cases a; cases a₂
    obtain ⟨p₁', hp₁', hp₁₂'⟩ := hstep p₂' hp₂'
    exact ⟨p₁', hp₁', hp₁₂'⟩
  · intro hS p₁ p₂ hp₁₂ a₁ _
    refine ⟨(), Set.mem_univ (), fun p₂' hp₂' ↦ ?_⟩
    obtain ⟨p₁', hp₁', hp₂₁'⟩ := hS.step hp₁₂ hp₂'
    cases a₁
    exact ⟨p₁', hp₁', hp₂₁'⟩

/-- Every plain simulation `S` from `(P₁, T₁)` to a deterministic transition system `(P₂, T₂)`
is an alternating simulation with respect to `SetRel.initActions`. -/
theorem IsSimulation.isAltSimulation_of_deterministic
    {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂} {S : SetRel P₁ P₂}
    (hS : IsSimulation T₁ T₂ S)
    (hdet : ∀ p₂ a p₂' p₂'', (p₂, p₂') ∈ T₂ a → (p₂, p₂'') ∈ T₂ a → p₂' = p₂'') :
    IsAltSimulation T₁ (initActions T₁) T₂ (initActions T₂) S := by
  intro p₁ p₂ hp a ha₁
  obtain ⟨p₁', hp₁'⟩ := (mem_initActions_iff.mp ha₁)
  obtain ⟨p₂', hp₂', hp'⟩ := hS.step hp hp₁'
  refine ⟨a, mem_initActions_iff.mpr ⟨p₂', hp₂'⟩, fun p₂'' hp₂'' ↦ ?_⟩
  obtain rfl : p₂'' = p₂' := hdet p₂ a p₂'' p₂' hp₂'' hp₂'
  exact ⟨p₁', hp₁', hp'⟩

end ExactAltSimulation

section ApproxAltSimulation

variable {A : Type v} {A₁ : Type v₁} {A₂ : Type v₂} {A₃ : Type v₃}
variable {P : Type w} {P₁ : Type w₁} {P₂ : Type w₂} {P₃ : Type w₃}
variable {Y : Type u} [PseudoMetricSpace Y]

/-- A relation `R : SetRel P₁ P₂` is an `ε`-approximate alternating simulation from
`(T₁, E₁, H₁)` to `(T₂, E₂, H₂)` (with outputs in a pseudometric space `Y`) if every related pair
`(p₁, p₂) ∈ R` satisfies `dist (H₁ p₁) (H₂ p₂) ≤ ε` and `R` is an alternating simulation. -/
@[expose]
def IsApproxAltSimulation (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → Y)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → Y)
    (ε : ℝ) (R : SetRel P₁ P₂) : Prop :=
  (∀ p₁ p₂, (p₁, p₂) ∈ R → dist (H₁ p₁) (H₂ p₂) ≤ ε) ∧ IsAltSimulation T₁ E₁ T₂ E₂ R

/-- Definitional expansion of `SetRel.IsApproxAltSimulation`. -/
lemma isApproxAltSimulation_def (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → Y)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → Y)
    (ε : ℝ) (R : SetRel P₁ P₂) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R =
      ((∀ p₁ p₂, (p₁, p₂) ∈ R → dist (H₁ p₁) (H₂ p₂) ≤ ε) ∧
        IsAltSimulation T₁ E₁ T₂ E₂ R) := rfl

/-- Unfolding characterization of `SetRel.IsApproxAltSimulation`. -/
theorem isApproxAltSimulation_iff {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂} :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R ↔
      (∀ p₁ p₂, (p₁, p₂) ∈ R → dist (H₁ p₁) (H₂ p₂) ≤ ε) ∧
        IsAltSimulation T₁ E₁ T₂ E₂ R := Iff.rfl

/-- Output-distance bound for `SetRel.IsApproxAltSimulation`. -/
lemma IsApproxAltSimulation.dist_le {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂}
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) {p₁ : P₁} {p₂ : P₂}
    (hp : (p₁, p₂) ∈ R) : dist (H₁ p₁) (H₂ p₂) ≤ ε :=
  hR.1 p₁ p₂ hp

/-- Step-projection lemma for `SetRel.IsApproxAltSimulation`. -/
lemma IsApproxAltSimulation.step {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂}
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) {p₁ : P₁} {p₂ : P₂}
    (hp : (p₁, p₂) ∈ R) {a₁ : A₁} (ha₁ : a₁ ∈ E₁ p₁) :
    ∃ a₂ ∈ E₂ p₂, ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ a₁ ∧ (p₁', p₂') ∈ R :=
  hR.2.step hp ha₁

/-- Every `ε`-approximate alternating simulation is in particular an alternating simulation. -/
theorem isAltSimulation_of_isApproxAltSimulation
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂}
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) :
    IsAltSimulation T₁ E₁ T₂ E₂ R :=
  hR.2

/-- The empty relation is vacuously an `ε`-approximate alternating simulation. -/
theorem isApproxAltSimulation_empty (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → Y)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → Y) (ε : ℝ) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε ∅ :=
  ⟨fun _ _ hp ↦ False.elim hp, isAltSimulation_empty T₁ E₁ T₂ E₂⟩

/-- For any `ε ≥ 0`, the diagonal relation `SetRel.id` is an `ε`-approximate alternating
simulation on `(T, E, H)`. -/
theorem isApproxAltSimulation_id (T : A → SetRel P P) (E : P → Set A) (H : P → Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxAltSimulation T E H T E H ε SetRel.id := by
  refine ⟨?_, isAltSimulation_id T E⟩
  rintro p q (rfl : p = q)
  simpa only [dist_self] using hε

/-- Relational composition of an `ε₁`-approximate alternating simulation and an `ε₂`-approximate
alternating simulation is an `(ε₁ + ε₂)`-approximate alternating simulation. -/
theorem IsApproxAltSimulation.comp
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {T₃ : A₃ → SetRel P₃ P₃} {E₃ : P₃ → Set A₃} {H₃ : P₃ → Y}
    {ε₁ ε₂ : ℝ} {R₁ : SetRel P₁ P₂} {R₂ : SetRel P₂ P₃}
    (h₁ : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε₁ R₁)
    (h₂ : IsApproxAltSimulation T₂ E₂ H₂ T₃ E₃ H₃ ε₂ R₂) :
    IsApproxAltSimulation T₁ E₁ H₁ T₃ E₃ H₃ (ε₁ + ε₂) (R₁.comp R₂) := by
  refine ⟨?_, h₁.2.comp h₂.2⟩
  rintro p₁ p₃ ⟨p₂, h₁₂, h₂₃⟩
  exact le_trans (dist_triangle (H₁ p₁) (H₂ p₂) (H₃ p₃))
    (add_le_add (h₁.dist_le h₁₂) (h₂.dist_le h₂₃))

/-- Binary union `R₁ ∪ R₂` of `ε`-approximate alternating simulations is an `ε`-approximate
alternating simulation. -/
theorem IsApproxAltSimulation.union
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R₁ R₂ : SetRel P₁ P₂}
    (h₁ : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R₁)
    (h₂ : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R₂) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε (R₁ ∪ R₂) := by
  refine ⟨?_, h₁.2.union h₂.2⟩
  rintro p₁ p₂ (h | h)
  · exact h₁.dist_le h
  · exact h₂.dist_le h

/-- Set-theoretic union `⋃₀ ℛ` of any family of `ε`-approximate alternating simulations is an
`ε`-approximate alternating simulation. -/
theorem isApproxAltSimulation_sUnion
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {ℛ : Set (SetRel P₁ P₂)}
    (hℛ : ∀ R ∈ ℛ, IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε (⋃₀ ℛ) :=
  ⟨fun _ _ ⟨R, hRmem, hp⟩ ↦ (hℛ R hRmem).dist_le hp,
    isAltSimulation_sUnion fun R hRmem ↦ (hℛ R hRmem).2⟩

/-- Indexed union `⋃ i, R i` of any family of `ε`-approximate alternating simulations is an
`ε`-approximate alternating simulation. -/
theorem isApproxAltSimulation_iUnion {ι : Sort ι}
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : ι → SetRel P₁ P₂}
    (hR : ∀ i, IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε (R i)) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε (⋃ i, R i) :=
  isApproxAltSimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- Monotonicity of `SetRel.IsApproxAltSimulation` in the precision parameter `ε`. -/
theorem IsApproxAltSimulation.mono
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε₁ ε₂ : ℝ} {R : SetRel P₁ P₂} (hε : ε₁ ≤ ε₂)
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε₁ R) :
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε₂ R :=
  ⟨fun _ _ hp ↦ le_trans (hR.dist_le hp) hε, hR.2⟩

/-- System `(T₂, E₂, H₂)` *`ε`-approximately alternatingly simulates* `(T₁, E₁, H₁)` if there
exists a left-total `ε`-approximate alternating simulation relation `R : SetRel P₁ P₂`. -/
@[expose]
def ApproxAltSimulates (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → Y)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → Y) (ε : ℝ) : Prop :=
  ∃ R : SetRel P₁ P₂,
    (∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧
    IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R

/-- Definitional expansion of `SetRel.ApproxAltSimulates`. -/
lemma approxAltSimulates_def (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → Y)
    (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → Y) (ε : ℝ) :
    ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε =
      (∃ R : SetRel P₁ P₂,
        (∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧
        IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) := rfl

/-- Unfolding characterization of `SetRel.ApproxAltSimulates`. -/
theorem approxAltSimulates_iff {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y} {ε : ℝ} :
    ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε ↔
      ∃ R : SetRel P₁ P₂,
        (∀ p₁ : P₁, ∃ p₂ : P₂, (p₁, p₂) ∈ R) ∧
        IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R := Iff.rfl

/-- Approximate alternating simulation implies exact alternating simulation. -/
theorem altSimulates_of_approxAltSimulates
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y} {ε : ℝ}
    (h : ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε) :
    AltSimulates T₁ E₁ T₂ E₂ := by
  obtain ⟨R, htot, hR⟩ := h
  exact ⟨R, htot, hR.2⟩

/-- Reflexivity of `SetRel.ApproxAltSimulates` for any precision `ε ≥ 0`. -/
theorem ApproxAltSimulates.refl (T : A → SetRel P P) (E : P → Set A) (H : P → Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ApproxAltSimulates T E H T E H ε :=
  ⟨SetRel.id, fun p ↦ ⟨p, rfl⟩, isApproxAltSimulation_id T E H hε⟩

/-- Transitivity of `SetRel.ApproxAltSimulates` with additive precision `ε₁ + ε₂`. -/
theorem ApproxAltSimulates.trans
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {T₃ : A₃ → SetRel P₃ P₃} {E₃ : P₃ → Set A₃} {H₃ : P₃ → Y}
    {ε₁ ε₂ : ℝ}
    (h₁₂ : ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε₁)
    (h₂₃ : ApproxAltSimulates T₂ E₂ H₂ T₃ E₃ H₃ ε₂) :
    ApproxAltSimulates T₁ E₁ H₁ T₃ E₃ H₃ (ε₁ + ε₂) := by
  obtain ⟨R₁, htot₁, hR₁⟩ := h₁₂
  obtain ⟨R₂, htot₂, hR₂⟩ := h₂₃
  refine ⟨R₁.comp R₂, fun p₁ ↦ ?_, hR₁.comp hR₂⟩
  obtain ⟨p₂, h₁₂'⟩ := htot₁ p₁
  obtain ⟨p₃, h₂₃'⟩ := htot₂ p₂
  exact ⟨p₃, ⟨p₂, h₁₂', h₂₃'⟩⟩

/-- Monotonicity of `SetRel.ApproxAltSimulates` in the precision parameter `ε`. -/
theorem ApproxAltSimulates.mono
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε₁) :
    ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ ε₂ := by
  obtain ⟨R, htot, hR⟩ := h
  exact ⟨R, htot, hR.mono hε⟩

end ApproxAltSimulation

section ControllerRefinement

variable {A : Type v} {A₁ : Type v₁} {A₂ : Type v₂}
variable {P : Type w} {P₁ : Type w₁} {P₂ : Type w₂}
variable {Y : Type u} [PseudoMetricSpace Y]

/-- A trajectory `traj : ℕ → P` is a *closed-loop run* of `(P, T)` under a state-feedback
controller `c : P → A` if every step satisfies `(traj k, traj (k + 1)) ∈ T (c (traj k))`. -/
@[expose]
def IsClosedLoopRun (T : A → SetRel P P) (c : P → A) (traj : ℕ → P) : Prop :=
  ∀ k : ℕ, (traj k, traj (k + 1)) ∈ T (c (traj k))

/-- Definitional expansion of `SetRel.IsClosedLoopRun`. -/
lemma isClosedLoopRun_def (T : A → SetRel P P) (c : P → A) (traj : ℕ → P) :
    IsClosedLoopRun T c traj = ∀ k : ℕ, (traj k, traj (k + 1)) ∈ T (c (traj k)) := rfl

/-- Unfolding characterization of `SetRel.IsClosedLoopRun`. -/
theorem isClosedLoopRun_iff {T : A → SetRel P P} {c : P → A} {traj : ℕ → P} :
    IsClosedLoopRun T c traj ↔ ∀ k : ℕ, (traj k, traj (k + 1)) ∈ T (c (traj k)) := Iff.rfl

/-- Step-projection lemma for `SetRel.IsClosedLoopRun`. -/
lemma IsClosedLoopRun.step {T : A → SetRel P P} {c : P → A} {traj : ℕ → P}
    (h : IsClosedLoopRun T c traj) (k : ℕ) :
    (traj k, traj (k + 1)) ∈ T (c (traj k)) :=
  h k

/-- State-feedback controller refinement: given an alternating simulation `R` from `(T₁, E₁)` to
`(T₂, E₂)` that is single-valued in `P₁` on a region `W₁ ⊆ P₁`, any valid abstract controller
`c₁ : P₁ → A₁` on `W₁` refines to a state-feedback concrete controller `c₂ : P₂ → A₂`. -/
theorem IsAltSimulation.exists_refined_controller [Nonempty A₂]
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    (hR : IsAltSimulation T₁ E₁ T₂ E₂ R) {W₁ : Set P₁}
    (hsingle : ∀ p₁ p₁' p₂, p₁ ∈ W₁ → p₁' ∈ W₁ →
      (p₁, p₂) ∈ R → (p₁', p₂) ∈ R → p₁ = p₁')
    {c₁ : P₁ → A₁} (hc₁ : ∀ p₁ ∈ W₁, c₁ p₁ ∈ E₁ p₁) :
    ∃ c₂ : P₂ → A₂, ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R := by
  classical
  have hchoice : ∀ p₂ : P₂, (∃ p₁ ∈ W₁, (p₁, p₂) ∈ R) →
      ∃ a₂ ∈ E₂ p₂, ∀ p₁ ∈ W₁, (p₁, p₂) ∈ R →
        ∀ p₂', (p₂, p₂') ∈ T₂ a₂ → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R := by
    rintro p₂ ⟨p₁, hp₁W, hp₁₂⟩
    obtain ⟨a₂, ha₂, hstep⟩ := hR.step hp₁₂ (hc₁ p₁ hp₁W)
    refine ⟨a₂, ha₂, fun q₁ hq₁W hq₁₂ ↦ ?_⟩
    obtain rfl : q₁ = p₁ := hsingle q₁ p₁ p₂ hq₁W hp₁W hq₁₂ hp₁₂
    exact hstep
  refine ⟨fun p₂ ↦ if h : ∃ p₁ ∈ W₁, (p₁, p₂) ∈ R
    then Classical.choose (hchoice p₂ h)
    else Classical.arbitrary A₂, ?_⟩
  intro p₁ hp₁W p₂ hp₁₂
  dsimp only
  split_ifs with hex
  · obtain ⟨ha₂, hstep⟩ := Classical.choose_spec (hchoice p₂ hex)
    exact ⟨ha₂, hstep p₁ hp₁W hp₁₂⟩
  · exact False.elim (hex ⟨p₁, hp₁W, hp₁₂⟩)

/-- Specialization of `SetRel.IsAltSimulation.exists_refined_controller` to abstraction relations
`R = {(p₁, p₂) | p₁ = q p₂}` induced by a state-abstraction map `q : P₂ → P₁`. -/
theorem IsAltSimulation.exists_refined_controller_of_map [Nonempty A₂]
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} (q : P₂ → P₁)
    (hR : IsAltSimulation T₁ E₁ T₂ E₂ {r : P₁ × P₂ | r.1 = q r.2})
    {W₁ : Set P₁} {c₁ : P₁ → A₁} (hc₁ : ∀ p₁ ∈ W₁, c₁ p₁ ∈ E₁ p₁) :
    ∃ c₂ : P₂ → A₂, ∀ p₂, q p₂ ∈ W₁ →
      c₂ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → (q p₂, q p₂') ∈ T₁ (c₁ (q p₂)) := by
  have hsingle : ∀ p₁ p₁' p₂, p₁ ∈ W₁ → p₁' ∈ W₁ →
      (p₁, p₂) ∈ {r : P₁ × P₂ | r.1 = q r.2} →
      (p₁', p₂) ∈ {r : P₁ × P₂ | r.1 = q r.2} → p₁ = p₁' := by
    intro p₁ p₁' p₂ _ _ hp₁ hp₁'
    exact hp₁.trans hp₁'.symm
  obtain ⟨c₂, hc₂⟩ := hR.exists_refined_controller hsingle hc₁
  refine ⟨c₂, fun p₂ hqW ↦ ?_⟩
  obtain ⟨ha₂, hpost⟩ := hc₂ (q p₂) hqW p₂ rfl
  refine ⟨ha₂, fun p₂' hp₂' ↦ ?_⟩
  obtain ⟨p₁', hp₁', hp₁'eq⟩ := hpost p₂' hp₂'
  have hqeq : p₁' = q p₂' := hp₁'eq
  exact hqeq ▸ hp₁'

/-- Augmented-state (product) controller refinement: for an arbitrary alternating simulation `R`
(without single-valuedness in `P₁`), any valid abstract controller `c₁ : P₁ → A₁` on `W₁` refines
to a product controller `c₂ : P₁ → P₂ → A₂` tracking the abstract state alongside `p₂`. -/
theorem IsAltSimulation.exists_product_refined_controller [Nonempty A₂]
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    (hR : IsAltSimulation T₁ E₁ T₂ E₂ R) {W₁ : Set P₁}
    {c₁ : P₁ → A₁} (hc₁ : ∀ p₁ ∈ W₁, c₁ p₁ ∈ E₁ p₁) :
    ∃ c₂ : P₁ → P₂ → A₂, ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₁ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₁ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R := by
  classical
  refine ⟨fun p₁ p₂ ↦ if h : p₁ ∈ W₁ ∧ (p₁, p₂) ∈ R
    then Classical.choose (hR.step h.2 (hc₁ p₁ h.1))
    else Classical.arbitrary A₂, ?_⟩
  intro p₁ hp₁W p₂ hp₁₂
  dsimp only
  split_ifs with hex
  · exact Classical.choose_spec (hR.step hex.2 (hc₁ p₁ hex.1))
  · exact False.elim (hex ⟨hp₁W, hp₁₂⟩)

/-- Closed-loop trajectory preservation: if `W₁` is controlled invariant under `c₁`, `c₂` refines
`c₁` along `R`, `(p₁, p₂) ∈ R` with `p₁ ∈ W₁`, and `ξ : ℕ → P₂` is a concrete closed-loop run
from `ξ 0 = p₂`, then there exists an abstract closed-loop run `s : ℕ → P₁` from `s 0 = p₁`
satisfying `s k ∈ W₁` and `(s k, ξ k) ∈ R` for all `k : ℕ`. -/
theorem IsAltSimulation.exists_closedLoopRun_of_refined
    {T₁ : A₁ → SetRel P₁ P₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    {W₁ : Set P₁} {c₁ : P₁ → A₁}
    (hinv : ∀ p₁ ∈ W₁, ∀ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) → p₁' ∈ W₁)
    {c₂ : P₂ → A₂}
    (href : ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R)
    {p₁ : P₁} (hp₁ : p₁ ∈ W₁) {p₂ : P₂} (hp₁₂ : (p₁, p₂) ∈ R)
    {ξ : ℕ → P₂} (hξ0 : ξ 0 = p₂) (hξ : IsClosedLoopRun T₂ c₂ ξ) :
    ∃ s : ℕ → P₁, s 0 = p₁ ∧ IsClosedLoopRun T₁ c₁ s ∧
      ∀ k : ℕ, s k ∈ W₁ ∧ (s k, ξ k) ∈ R :=
  exists_closedLoopRun_aux hinv hp₁ hp₁₂ hξ0 fun k x hxW hxR ↦
    (href x hxW (ξ k) hxR).2 (ξ (k + 1)) (hξ.step k)

/-- Closed-loop trajectory preservation for an augmented-state (product) controller `c₂ : P₁ → P₂ →
A₂`: if `W₁` is controlled invariant under `c₁`, `c₂` refines `c₁` along `R`, `(p₁, p₂) ∈ R` with
`p₁ ∈ W₁`, and `ξ : ℕ → P₂` with `ξ 0 = p₂` follows `c₂` along the joint state, then there exists
an abstract closed-loop run `s : ℕ → P₁` from `s 0 = p₁` with `s k ∈ W₁` and `(s k, ξ k) ∈ R`. -/
theorem IsAltSimulation.exists_closedLoopRun_of_product_refined
    {T₁ : A₁ → SetRel P₁ P₁}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {R : SetRel P₁ P₂}
    {W₁ : Set P₁} {c₁ : P₁ → A₁}
    (hinv : ∀ p₁ ∈ W₁, ∀ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) → p₁' ∈ W₁)
    {c₂ : P₁ → P₂ → A₂}
    (href : ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₁ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₁ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R)
    {p₁ : P₁} (hp₁ : p₁ ∈ W₁) {p₂ : P₂} (hp₁₂ : (p₁, p₂) ∈ R)
    {ξ : ℕ → P₂} (hξ0 : ξ 0 = p₂)
    (hξ : ∀ k : ℕ, ∀ x ∈ W₁, (x, ξ k) ∈ R → (ξ k, ξ (k + 1)) ∈ T₂ (c₂ x (ξ k))) :
    ∃ s : ℕ → P₁, s 0 = p₁ ∧ IsClosedLoopRun T₁ c₁ s ∧
      ∀ k : ℕ, s k ∈ W₁ ∧ (s k, ξ k) ∈ R :=
  exists_closedLoopRun_aux hinv hp₁ hp₁₂ hξ0 fun k x hxW hxR ↦
    (href x hxW (ξ k) hxR).2 (ξ (k + 1)) (hξ k x hxW hxR)

/-- State-feedback controller refinement for an `ε`-approximate alternating simulation. -/
theorem IsApproxAltSimulation.exists_refined_controller [Nonempty A₂]
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂}
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R) {W₁ : Set P₁}
    (hsingle : ∀ p₁ p₁' p₂, p₁ ∈ W₁ → p₁' ∈ W₁ →
      (p₁, p₂) ∈ R → (p₁', p₂) ∈ R → p₁ = p₁')
    {c₁ : P₁ → A₁} (hc₁ : ∀ p₁ ∈ W₁, c₁ p₁ ∈ E₁ p₁) :
    ∃ c₂ : P₂ → A₂, ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R :=
  hR.2.exists_refined_controller hsingle hc₁

/-- Closed-loop trajectory preservation for an `ε`-approximate alternating simulation: in addition
to invariance in `W₁` and relatedness in `R`, the abstract and concrete closed-loop outputs satisfy
`dist (H₁ (s k)) (H₂ (ξ k)) ≤ ε` at every step `k : ℕ`. -/
theorem IsApproxAltSimulation.exists_closedLoopRun_of_refined
    {T₁ : A₁ → SetRel P₁ P₁} {E₁ : P₁ → Set A₁} {H₁ : P₁ → Y}
    {T₂ : A₂ → SetRel P₂ P₂} {E₂ : P₂ → Set A₂} {H₂ : P₂ → Y}
    {ε : ℝ} {R : SetRel P₁ P₂}
    (hR : IsApproxAltSimulation T₁ E₁ H₁ T₂ E₂ H₂ ε R)
    {W₁ : Set P₁} {c₁ : P₁ → A₁}
    (hinv : ∀ p₁ ∈ W₁, ∀ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) → p₁' ∈ W₁)
    {c₂ : P₂ → A₂}
    (href : ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
      c₂ p₂ ∈ E₂ p₂ ∧
      ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R)
    {p₁ : P₁} (hp₁ : p₁ ∈ W₁) {p₂ : P₂} (hp₁₂ : (p₁, p₂) ∈ R)
    {ξ : ℕ → P₂} (hξ0 : ξ 0 = p₂) (hξ : IsClosedLoopRun T₂ c₂ ξ) :
    ∃ s : ℕ → P₁, s 0 = p₁ ∧ IsClosedLoopRun T₁ c₁ s ∧
      ∀ k : ℕ, s k ∈ W₁ ∧ (s k, ξ k) ∈ R ∧ dist (H₁ (s k)) (H₂ (ξ k)) ≤ ε := by
  obtain ⟨s, hs0, hs, hinvR⟩ :=
    IsAltSimulation.exists_closedLoopRun_of_refined hinv href hp₁ hp₁₂ hξ0 hξ
  exact ⟨s, hs0, hs, fun k ↦ ⟨(hinvR k).1, (hinvR k).2, hR.dist_le (hinvR k).2⟩⟩

end ControllerRefinement

section Witnesses

/-- Non-vacuity witness: on the infinite state carrier `ℤ` with distinct action alphabets `Bool`
and `ℤ`, a quantized shift abstraction is `1`-approximately alternatingly simulated (hence also
exactly alternatingly simulated) by a nondeterministic disturbed integrator via the non-identity
relation `R = {(z₁, z₂) | |z₁ - z₂| ≤ 1}`. -/
theorem exists_nontrivial_approxAltSimulates :
    ∃ (A₁ A₂ P₁ P₂ : Type) (_ : Nontrivial P₁) (_ : Infinite P₁)
      (_ : Nontrivial P₂) (_ : Infinite P₂)
      (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁) (H₁ : P₁ → ℝ)
      (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂) (H₂ : P₂ → ℝ),
      ApproxAltSimulates T₁ E₁ H₁ T₂ E₂ H₂ 1 := by
  let T₁ : Bool → SetRel ℤ ℤ := fun b ↦
    if b then {r : ℤ × ℤ | r.2 = r.1 + 2} else {r : ℤ × ℤ | r.2 = r.1 - 2}
  let E₁ : ℤ → Set Bool := fun _ ↦ Set.univ
  let H₁ : ℤ → ℝ := fun z ↦ (z : ℝ)
  let T₂ : ℤ → SetRel ℤ ℤ := fun u ↦
    {r : ℤ × ℤ | ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ r.2 = r.1 + u + d}
  let E₂ : ℤ → Set ℤ := fun _ ↦ {u : ℤ | -3 ≤ u ∧ u ≤ 3}
  let H₂ : ℤ → ℝ := fun z ↦ (z : ℝ)
  let R : SetRel ℤ ℤ := {r : ℤ × ℤ | r.2 - 1 ≤ r.1 ∧ r.1 ≤ r.2 + 1}
  refine ⟨Bool, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    T₁, E₁, H₁, T₂, E₂, H₂, R, fun z ↦ ⟨z, by simp only [R, Set.mem_ofPred_eq]; omega⟩,
    ⟨?_, ?_⟩⟩
  · intro z₁ z₂ hz
    simp only [R, Set.mem_ofPred_eq] at hz
    change |(z₁ : ℝ) - (z₂ : ℝ)| ≤ 1
    rw [abs_sub_le_iff]
    have hlo : (z₂ : ℝ) - 1 ≤ (z₁ : ℝ) := by exact_mod_cast hz.1
    have hhi : (z₁ : ℝ) ≤ (z₂ : ℝ) + 1 := by exact_mod_cast hz.2
    constructor <;> linarith
  · intro z₁ z₂ hz b _
    simp only [R, Set.mem_ofPred_eq] at hz
    cases b
    · refine ⟨z₁ - z₂ - 2, ?_, fun z₂' hz₂' ↦ ?_⟩
      · simp only [E₂, Set.mem_ofPred_eq]; omega
      · obtain ⟨d, hdlo, hdhi, hz₂eq⟩ := hz₂'
        refine ⟨z₁ - 2, ?_, ?_⟩
        · simp only [T₁, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq]
        · simp only [R, Set.mem_ofPred_eq]; omega
    · refine ⟨z₁ - z₂ + 2, ?_, fun z₂' hz₂' ↦ ?_⟩
      · simp only [E₂, Set.mem_ofPred_eq]; omega
      · obtain ⟨d, hdlo, hdhi, hz₂eq⟩ := hz₂'
        refine ⟨z₁ + 2, ?_, ?_⟩
        · simp only [T₁, ite_true, Set.mem_ofPred_eq]
        · simp only [R, Set.mem_ofPred_eq]; omega

/-- Non-vacuity witness for exact alternating simulation `SetRel.AltSimulates` on infinite state
carriers `ℤ`. -/
theorem exists_nontrivial_altSimulates :
    ∃ (A₁ A₂ P₁ P₂ : Type) (_ : Nontrivial P₁) (_ : Infinite P₁)
      (_ : Nontrivial P₂) (_ : Infinite P₂)
      (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
      (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂),
      AltSimulates T₁ E₁ T₂ E₂ := by
  obtain ⟨A₁, A₂, P₁, P₂, hN₁, hI₁, hN₂, hI₂, T₁, E₁, H₁, T₂, E₂, H₂, happrox⟩ :=
    exists_nontrivial_approxAltSimulates
  exact ⟨A₁, A₂, P₁, P₂, hN₁, hI₁, hN₂, hI₂, T₁, E₁, T₂, E₂,
    altSimulates_of_approxAltSimulates happrox⟩

/-- Separation witness: on infinite state carriers `ℤ`, there exist transition systems `(T₁, E₁)`
and `(T₂, E₂)` such that `AltSimulates T₁ E₁ T₂ E₂` holds while `AltSimulates T₂ E₂ T₁ E₁`
fails. -/
theorem exists_nontrivial_altSimulates_not_symm :
    ∃ (A P₁ P₂ : Type) (_ : Nontrivial P₁) (_ : Infinite P₁)
      (_ : Nontrivial P₂) (_ : Infinite P₂)
      (T₁ : A → SetRel P₁ P₁) (E₁ : P₁ → Set A)
      (T₂ : A → SetRel P₂ P₂) (E₂ : P₂ → Set A),
      AltSimulates T₁ E₁ T₂ E₂ ∧ ¬ AltSimulates T₂ E₂ T₁ E₁ := by
  let T₁ : Unit → SetRel ℤ ℤ := fun _ ↦ {r : ℤ × ℤ | r.1 ≠ 0 ∧ r.2 = 0}
  let E₁ : ℤ → Set Unit := fun z ↦ if z = 0 then ∅ else Set.univ
  let T₂ : Unit → SetRel ℤ ℤ := fun _ ↦ {r : ℤ × ℤ | r.2 = r.1 + 1}
  let E₂ : ℤ → Set Unit := fun _ ↦ Set.univ
  refine ⟨Unit, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    T₁, E₁, T₂, E₂, ?_, ?_⟩
  · refine ⟨{r : ℤ × ℤ | r.1 = 0 ∨ r.1 = r.2},
      fun z ↦ ⟨z, Or.inr rfl⟩, fun z w hzw a ha ↦ ?_⟩
    have hz0 : z ≠ 0 := by
      intro hzeq
      simp only [E₁, hzeq, ite_true, Set.mem_empty_iff_false] at ha
    have hzw' : z = w := hzw.resolve_left hz0
    subst hzw'
    refine ⟨(), Set.mem_univ (), fun w' hw' ↦ ?_⟩
    exact ⟨0, ⟨hz0, rfl⟩, Or.inl rfl⟩
  · rintro ⟨R, htot, hR⟩
    obtain ⟨p₁, hp₁⟩ := htot 0
    obtain ⟨a₁, ha₁, hstep⟩ := hR.step hp₁ (Set.mem_univ ())
    have hp₁ne : p₁ ≠ 0 := by
      intro hp₁eq
      simp only [E₁, hp₁eq, ite_true, Set.mem_empty_iff_false] at ha₁
    obtain ⟨p₂', hp₂', hp'⟩ := hstep 0 ⟨hp₁ne, rfl⟩
    obtain ⟨a₁', ha₁', -⟩ := hR.step hp' (Set.mem_univ ())
    simp only [E₁, ite_true, Set.mem_empty_iff_false] at ha₁'

/-- Sharpness witness for state-feedback controller refinement: without single-valuedness of `R`
in `P₁` on `W₁`, an alternating simulation need not admit a pure state-feedback controller
`c₂ : P₂ → A₂` (even when `P₁, P₂, A₁, A₂` are nonempty and `c₁` is everywhere enabled). -/
theorem not_exists_state_refined_controller_of_nonfunctional :
    ∃ (A₁ A₂ P₁ P₂ : Type)
      (T₁ : A₁ → SetRel P₁ P₁) (E₁ : P₁ → Set A₁)
      (T₂ : A₂ → SetRel P₂ P₂) (E₂ : P₂ → Set A₂)
      (R : SetRel P₁ P₂) (W₁ : Set P₁) (c₁ : P₁ → A₁),
      IsAltSimulation T₁ E₁ T₂ E₂ R ∧
      (∀ p₁ ∈ W₁, c₁ p₁ ∈ E₁ p₁) ∧
      ¬ ∃ c₂ : P₂ → A₂, ∀ p₁ ∈ W₁, ∀ p₂, (p₁, p₂) ∈ R →
        c₂ p₂ ∈ E₂ p₂ ∧
        ∀ p₂', (p₂, p₂') ∈ T₂ (c₂ p₂) → ∃ p₁', (p₁, p₁') ∈ T₁ (c₁ p₁) ∧ (p₁', p₂') ∈ R := by
  let T₁ : Bool → SetRel Bool Bool := fun a ↦ {r : Bool × Bool | r.1 = a ∧ r.2 = a}
  let E₁ : Bool → Set Bool := fun b ↦ {b}
  let T₂ : Bool → SetRel (Fin 3) (Fin 3) := fun a ↦
    if a then {(0, 1), (1, 1), (2, 2)} else {(0, 2), (1, 1), (2, 2)}
  let E₂ : Fin 3 → Set Bool := fun i ↦
    if i = 0 then Set.univ else if i = 1 then {true} else {false}
  let R : SetRel Bool (Fin 3) := {(true, 0), (false, 0), (true, 1), (false, 2)}
  refine ⟨Bool, Bool, Bool, Fin 3, T₁, E₁, T₂, E₂, R, Set.univ, id, ?_, ?_, ?_⟩
  · intro p₁ p₂ hp a₁ ha₁
    obtain rfl : a₁ = p₁ := Set.mem_singleton_iff.mp ha₁
    rcases hp with h | h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨true, by simp [E₂], fun p₂' hp₂' ↦ ?_⟩
      simp only [T₂, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₂'
      rcases hp₂' with h' | h' | h' <;> simp only [Prod.mk.injEq] at h'
      · exact ⟨true, ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl (h'.2 ▸ rfl)))⟩
      · exact absurd h'.1 (by decide)
      · exact absurd h'.1 (by decide)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨false, by simp [E₂], fun p₂' hp₂' ↦ ?_⟩
      simp only [T₂, Bool.false_eq_true, ite_false, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp₂'
      rcases hp₂' with h' | h' | h' <;> simp only [Prod.mk.injEq] at h'
      · exact ⟨false, ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr (h'.2 ▸ rfl)))⟩
      · exact absurd h'.1 (by decide)
      · exact absurd h'.1 (by decide)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨true, by simp [E₂], fun p₂' hp₂' ↦ ?_⟩
      simp only [T₂, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₂'
      rcases hp₂' with h' | h' | h' <;> simp only [Prod.mk.injEq] at h'
      · exact absurd h'.1 (by decide)
      · exact ⟨true, ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl (h'.2 ▸ rfl)))⟩
      · exact absurd h'.1 (by decide)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨false, by simp [E₂], fun p₂' hp₂' ↦ ?_⟩
      simp only [T₂, Bool.false_eq_true, ite_false, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp₂'
      rcases hp₂' with h' | h' | h' <;> simp only [Prod.mk.injEq] at h'
      · exact absurd h'.1 (by decide)
      · exact absurd h'.1 (by decide)
      · exact ⟨false, ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr (h'.2 ▸ rfl)))⟩
  · intro p₁ _
    exact Set.mem_singleton p₁
  · rintro ⟨c₂, hc₂⟩
    cases hc20 : c₂ 0
    · obtain ⟨-, hpost⟩ := hc₂ true (Set.mem_univ true) 0 (Or.inl rfl)
      have hmem : (0, (2 : Fin 3)) ∈ T₂ (c₂ 0) := by
        rw [hc20]
        simp only [T₂, Bool.false_eq_true, ite_false, Set.mem_insert_iff, Prod.mk.injEq,
          Fin.isValue, true_or]
      obtain ⟨p₁', hp₁', hp₁'R⟩ := hpost 2 hmem
      simp only [T₁, id_eq, Set.mem_ofPred_eq] at hp₁'
      obtain ⟨-, rfl⟩ := hp₁'
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁'R
      rcases hp₁'R with h | h | h | h <;> simp only [Prod.mk.injEq] at h
      · exact absurd h.2 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.2 (by decide)
      · exact absurd h.1 (by decide)
    · obtain ⟨-, hpost⟩ := hc₂ false (Set.mem_univ false) 0 (Or.inr (Or.inl rfl))
      have hmem : (0, (1 : Fin 3)) ∈ T₂ (c₂ 0) := by
        rw [hc20]
        simp only [T₂, ite_true, Set.mem_insert_iff, Prod.mk.injEq, Fin.isValue, true_or]
      obtain ⟨p₁', hp₁', hp₁'R⟩ := hpost 1 hmem
      simp only [T₁, id_eq, Set.mem_ofPred_eq] at hp₁'
      obtain ⟨-, rfl⟩ := hp₁'
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁'R
      rcases hp₁'R with h | h | h | h <;> simp only [Prod.mk.injEq] at h
      · exact absurd h.1 (by decide)
      · exact absurd h.2 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.2 (by decide)

end Witnesses

end SetRel

end AlternatingSimulations
