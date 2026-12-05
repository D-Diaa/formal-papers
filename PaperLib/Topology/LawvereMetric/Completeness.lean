module

public import PaperLib.Topology.LawvereMetric.Defs

/-!
# Completeness, Cocompleteness, Tensors, and Cotensors of Lawvere Metric Spaces

This module develops the theory of weighted colimits, weighted limits, tensors, cotensors,
cocompleteness, and completeness for Lawvere metric spaces (categories enriched over
$([0, \infty], \ge, +, 0)$), following Lawvere (1973) and Stubbe (2005, 2006).

## Main declarations

* **Colimits, limits, and Yoneda adjunction**: `LawvereMetric.IsColimit`,
  `LawvereMetric.IsLimit`, `LawvereMetric.IsCocomplete`, `LawvereMetric.IsComplete`,
  `LawvereMetric.IsColimit.specializationLE_of_isColimit`,
  `LawvereMetric.IsColimit.eq_of_isColimit`, `LawvereMetric.IsLimit.specializationLE_of_isLimit`,
  `LawvereMetric.IsLimit.eq_of_isLimit`, `LawvereMetric.isCocomplete_iff_exists_leftAdjoint`.
* **Tensors and cotensors**: `LawvereMetric.IsTensor`, `LawvereMetric.IsTensored`,
  `LawvereMetric.IsCotensor`, `LawvereMetric.IsCotensored`,
  `LawvereMetric.isColimit_const_add_yonedaMap_iff`, `LawvereMetric.IsColimit.isTensor`,
  `LawvereMetric.IsCocomplete.isTensored`, `LawvereMetric.IsComplete.isCotensored`.
* **Stubbe's characterization and completeness equivalence**:
  `LawvereMetric.isCocomplete_iff_isTensored_and_join`,
  `LawvereMetric.isComplete_iff_isCotensored_and_meet`,
  `LawvereMetric.isCocomplete_iff_isComplete`, `LawvereMetric.isCocomplete_lawvereOp_iff`,
  `LawvereMetric.isComplete_lawvereOp_iff`.
* **Canonical complete spaces and closed subfamilies**: `LawvereMetric.isCocomplete_rhoDist`,
  `LawvereMetric.isComplete_rhoDist`, `LawvereMetric.isCocomplete_subtype_rhoDist_of_iInf`,
  `LawvereMetric.isComplete_subtype_rhoDist_of_iSup`, `LawvereMetric.isCocomplete_lawvereLeft`,
  `LawvereMetric.isComplete_lawvereLeft`, `LawvereMetric.isCocomplete_lawvereRight`,
  `LawvereMetric.isComplete_lawvereRight`.
* **Non-expansiveness via tensors and cotensors**:
  `LawvereMetric.isNonExpansive_iff_monotone_and_tensor`,
  `LawvereMetric.isNonExpansive_iff_monotone_and_cotensor`.
* **Non-vacuity and separation witnesses**:
  `LawvereMetric.nontrivial_separated_isCocomplete_rhoDist_bool`,
  `LawvereMetric.nontrivial_separated_isCocomplete_lawvereLeft`,
  `LawvereMetric.not_isTensored_discrete_bool`, `LawvereMetric.not_isCocomplete_discrete_bool`,
  `LawvereMetric.exists_nontrivial_separated_isTensored_not_isCocomplete`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace LawvereMetric

/-! ### 1. Colimits, Limits, and Yoneda Adjunction -/

section ColimitsAndLimits

variable {X : Type*}

/-- A point `a : X` is a *colimit* of `φ : X → ℝ≥0∞` in `(X, d)` if `d a y = ρ_X(φ, d(-, y))`
for all `y : X`. -/
def IsColimit {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) (a : X) : Prop :=
  ∀ y : X, d a y = rhoDist X φ (fun z ↦ d z y)

lemma isColimit_def (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) (a : X) :
    IsColimit d φ a = (∀ y : X, d a y = rhoDist X φ (fun z ↦ d z y)) := rfl

@[simp, grind =] lemma isColimit_iff {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} {a : X} :
    IsColimit d φ a ↔ ∀ y : X, d a y = rhoDist X φ (fun z ↦ d z y) := Iff.rfl

lemma isColimit_iff_yonedaMap {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} {a : X} :
    IsColimit d φ a ↔ ∀ y : X, d a y = rhoDist X φ (yonedaMap d y) := by
  simp only [isColimit_iff, yonedaMap_def]

lemma IsColimit.eq_rhoDist {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} {a : X}
    (ha : IsColimit d φ a) (y : X) : d a y = rhoDist X φ (fun z ↦ d z y) := ha y

/-- If `a` is a colimit of `φ` in a Lawvere metric space `(X, d)`, then `d z a ≤ φ z` for all
`z : X`. -/
theorem IsColimit.dist_le {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞} {a : X}
    (ha : IsColimit d φ a) (z : X) : d z a ≤ φ z := by
  have h0 : rhoDist X φ (fun w ↦ d w a) = 0 := by rw [← ha a, hd.self a]
  exact (rhoDist_eq_zero_iff X).mp h0 z

/-- Colimits of the same function in a Lawvere metric space are isomorphic in the specialization
preorder. -/
theorem IsColimit.specializationLE_of_isColimit {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} {a b : X} (ha : IsColimit d φ a) (hb : IsColimit d φ b) :
    specializationLE d a b ∧ specializationLE d b a := by
  rw [specializationLE_iff, specializationLE_iff]
  exact ⟨by rw [ha b, ← hb b, hd.self b], by rw [hb a, ← ha a, hd.self a]⟩

/-- Colimits of the same function in a separated Lawvere metric space are equal. -/
theorem IsColimit.eq_of_isColimit {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) {φ : X → ℝ≥0∞} {a b : X}
    (ha : IsColimit d φ a) (hb : IsColimit d φ b) : a = b :=
  have ⟨hab, hba⟩ := ha.specializationLE_of_isColimit hd hb
  hsep.eq_of_eq_zero (specializationLE_iff.mp hab) (specializationLE_iff.mp hba)

/-- In a Lawvere metric space, being a colimit is invariant under specialization equivalence. -/
theorem IsColimit.of_specializationLE {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} {a b : X} (ha : IsColimit d φ a)
    (hab : specializationLE d a b) (hba : specializationLE d b a) : IsColimit d φ b := by
  intro y
  rw [specializationLE_iff] at hab hba
  have hle1 : d b y ≤ d a y := (hd.triangle b a y).trans_eq (by rw [hba, zero_add])
  have hle2 : d a y ≤ d b y := (hd.triangle a b y).trans_eq (by rw [hab, zero_add])
  rw [le_antisymm hle1 hle2, ha y]

/-- Every point `x : X` is a colimit of its representable weight `yonedaMap d x`. -/
theorem isColimit_yonedaMap {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsColimit d (yonedaMap d x) x := fun y ↦ (isIsometry_yonedaMap hd x y).symm

/-- A point `a : X` is a *limit* of `ψ : X → ℝ≥0∞` in `(X, d)` if it is a colimit of `ψ` in the
opposite space `(X, lawvereOp d)`, equivalently `d y a = ρ_X(ψ, d(y, -))` for all `y : X`. -/
def IsLimit {X : Type*} (d : X → X → ℝ≥0∞) (ψ : X → ℝ≥0∞) (a : X) : Prop :=
  IsColimit (lawvereOp d) ψ a

lemma isLimit_def (d : X → X → ℝ≥0∞) (ψ : X → ℝ≥0∞) (a : X) :
    IsLimit d ψ a = IsColimit (lawvereOp d) ψ a := rfl

lemma isLimit_iff_isColimit_lawvereOp {d : X → X → ℝ≥0∞} {ψ : X → ℝ≥0∞} {a : X} :
    IsLimit d ψ a ↔ IsColimit (lawvereOp d) ψ a := Iff.rfl

lemma isColimit_lawvereOp_iff {d : X → X → ℝ≥0∞} {ψ : X → ℝ≥0∞} {a : X} :
    IsColimit (lawvereOp d) ψ a ↔ IsLimit d ψ a := Iff.rfl

lemma isLimit_lawvereOp_iff {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} {a : X} :
    IsLimit (lawvereOp d) φ a ↔ IsColimit d φ a := by
  rw [isLimit_iff_isColimit_lawvereOp, lawvereOp_lawvereOp]

@[simp, grind =] lemma isLimit_iff {d : X → X → ℝ≥0∞} {ψ : X → ℝ≥0∞} {a : X} :
    IsLimit d ψ a ↔ ∀ y : X, d y a = rhoDist X ψ (fun z ↦ d y z) := by
  simp only [isLimit_iff_isColimit_lawvereOp, isColimit_iff, lawvereOp_apply]

lemma IsLimit.eq_rhoDist {d : X → X → ℝ≥0∞} {ψ : X → ℝ≥0∞} {a : X}
    (ha : IsLimit d ψ a) (y : X) : d y a = rhoDist X ψ (fun z ↦ d y z) := isLimit_iff.mp ha y

/-- If `a` is a limit of `ψ` in a Lawvere metric space `(X, d)`, then `d a z ≤ ψ z` for all
`z : X`. -/
theorem IsLimit.dist_le {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {ψ : X → ℝ≥0∞} {a : X}
    (ha : IsLimit d ψ a) (z : X) : d a z ≤ ψ z :=
  (isLimit_iff_isColimit_lawvereOp.mp ha).dist_le hd.lawvereOp z

/-- Limits of the same function in a Lawvere metric space are isomorphic in the specialization
preorder. -/
theorem IsLimit.specializationLE_of_isLimit {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {ψ : X → ℝ≥0∞} {a b : X} (ha : IsLimit d ψ a) (hb : IsLimit d ψ b) :
    specializationLE d a b ∧ specializationLE d b a :=
  have ⟨hab, hba⟩ :=
    (isLimit_iff_isColimit_lawvereOp.mp ha).specializationLE_of_isColimit
      hd.lawvereOp (isLimit_iff_isColimit_lawvereOp.mp hb)
  ⟨specializationLE_lawvereOp_iff.mp hba, specializationLE_lawvereOp_iff.mp hab⟩

/-- Limits of the same function in a separated Lawvere metric space are equal. -/
theorem IsLimit.eq_of_isLimit {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) {ψ : X → ℝ≥0∞} {a b : X}
    (ha : IsLimit d ψ a) (hb : IsLimit d ψ b) : a = b :=
  (isLimit_iff_isColimit_lawvereOp.mp ha).eq_of_isColimit
    hd.lawvereOp (isSeparated_lawvereOp_iff.mpr hsep) (isLimit_iff_isColimit_lawvereOp.mp hb)

/-- In a Lawvere metric space, being a limit is invariant under specialization equivalence. -/
theorem IsLimit.of_specializationLE {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {ψ : X → ℝ≥0∞} {a b : X} (ha : IsLimit d ψ a)
    (hab : specializationLE d a b) (hba : specializationLE d b a) : IsLimit d ψ b :=
  isLimit_iff_isColimit_lawvereOp.mpr <|
    (isLimit_iff_isColimit_lawvereOp.mp ha).of_specializationLE hd.lawvereOp
      (specializationLE_lawvereOp_iff.mpr hba) (specializationLE_lawvereOp_iff.mpr hab)

/-- Every point `x : X` is a limit of its corepresentable coweight `fun y ↦ d x y`. -/
theorem isLimit_dist_left {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsLimit d (fun y ↦ d x y) x :=
  isLimit_iff_isColimit_lawvereOp.mpr (isColimit_yonedaMap hd.lawvereOp x)

/-- A Lawvere distance `d` on `X` is *cocomplete* if every weight of `(X, d)` has a colimit in
`X`. -/
def IsCocomplete {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ φ : X → ℝ≥0∞, IsWeight d φ → ∃ a : X, IsColimit d φ a

lemma isCocomplete_def (d : X → X → ℝ≥0∞) :
    IsCocomplete d = (∀ φ : X → ℝ≥0∞, IsWeight d φ → ∃ a : X, IsColimit d φ a) := rfl

@[simp, grind =] lemma isCocomplete_iff {d : X → X → ℝ≥0∞} :
    IsCocomplete d ↔ ∀ φ : X → ℝ≥0∞, IsWeight d φ → ∃ a : X, IsColimit d φ a := Iff.rfl

/-- Every cocomplete space is nonempty (witnessed by a colimit of the constant weight `⊤`). -/
theorem IsCocomplete.nonempty {d : X → X → ℝ≥0∞} (hc : IsCocomplete d) : Nonempty X :=
  let ⟨a, _⟩ := hc (fun _ ↦ ⊤) (isWeight_const d ⊤)
  ⟨a⟩

/-- A Lawvere distance `d` on `X` is *complete* if every coweight of `(X, d)` has a limit in
`X`. -/
def IsComplete {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ ψ : X → ℝ≥0∞, IsCoweight d ψ → ∃ a : X, IsLimit d ψ a

lemma isComplete_def (d : X → X → ℝ≥0∞) :
    IsComplete d = (∀ ψ : X → ℝ≥0∞, IsCoweight d ψ → ∃ a : X, IsLimit d ψ a) := rfl

@[simp, grind =] lemma isComplete_iff {d : X → X → ℝ≥0∞} :
    IsComplete d ↔ ∀ ψ : X → ℝ≥0∞, IsCoweight d ψ → ∃ a : X, IsLimit d ψ a := Iff.rfl

/-- Completeness of `d` is definitionally cocompleteness of `lawvereOp d`. -/
theorem isComplete_iff_isCocomplete_lawvereOp {d : X → X → ℝ≥0∞} :
    IsComplete d ↔ IsCocomplete (lawvereOp d) := by
  simp only [isComplete_iff, isCocomplete_iff, isWeight_lawvereOp_iff,
    isLimit_iff_isColimit_lawvereOp]

/-- Cocompleteness of `d` is equivalent to completeness of `lawvereOp d`. -/
theorem isCocomplete_iff_isComplete_lawvereOp {d : X → X → ℝ≥0∞} :
    IsCocomplete d ↔ IsComplete (lawvereOp d) := by
  rw [isComplete_iff_isCocomplete_lawvereOp, lawvereOp_lawvereOp]

/-- Every complete space is nonempty. -/
theorem IsComplete.nonempty {d : X → X → ℝ≥0∞} (hc : IsComplete d) : Nonempty X :=
  (isComplete_iff_isCocomplete_lawvereOp.mp hc).nonempty

/-- Restricting a Lawvere metric to any subtype gives a Lawvere metric. -/
theorem IsLawvereMetric.subtype {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (P : X → Prop) :
    IsLawvereMetric (fun a b : Subtype P ↦ d a.1 b.1) where
  self a := hd.self a.1
  triangle a b c := hd.triangle a.1 b.1 c.1

/-- Restricting a separated distance to any subtype preserves separation. -/
theorem IsSeparated.subtype {d : X → X → ℝ≥0∞} (hsep : IsSeparated d) (P : X → Prop) :
    IsSeparated (fun a b : Subtype P ↦ d a.1 b.1) := fun _ _ hab hba ↦
  Subtype.ext (hsep.eq_of_eq_zero hab hba)

/-- A Lawvere metric space `(X, d)` is cocomplete if and only if the Yoneda embedding into its
space of weights admits a left adjoint. -/
theorem isCocomplete_iff_exists_leftAdjoint {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsCocomplete d ↔
      ∃ L : { φ : X → ℝ≥0∞ // IsWeight d φ } → X,
        IsLeftAdjoint (fun φ ψ : { φ : X → ℝ≥0∞ // IsWeight d φ } ↦ rhoDist X φ.1 ψ.1)
          d L (yonedaEmbedding d hd) := by
  have hrho :
      IsLawvereMetric (fun φ ψ : { φ : X → ℝ≥0∞ // IsWeight d φ } ↦ rhoDist X φ.1 ψ.1) :=
    (isLawvereMetric_rhoDist X).subtype (IsWeight d)
  constructor
  · intro hc
    choose L hL using fun φ : { φ : X → ℝ≥0∞ // IsWeight d φ } ↦ hc φ.1 φ.2
    refine ⟨L, (isLeftAdjoint_iff_of_isLawvereMetric hrho hd).mpr fun φ y ↦ ?_⟩
    rw [yonedaEmbedding_coe, yonedaMap_def]
    exact hL φ y
  · rintro ⟨L, hL⟩ φ hφ
    refine ⟨L ⟨φ, hφ⟩, fun y ↦ ?_⟩
    simpa only [yonedaEmbedding_coe, yonedaMap_def] using hL.eq ⟨φ, hφ⟩ y

end ColimitsAndLimits

/-! ### 2. Tensors and Cotensors -/

section TensorsAndCotensors

variable {X : Type*}

/-- A point `t : X` is a *tensor* of `r : ℝ≥0∞` with `x : X` in `(X, d)` if
`d t y = d x y - r` for all `y : X`. -/
def IsTensor {X : Type*} (d : X → X → ℝ≥0∞) (r : ℝ≥0∞) (x t : X) : Prop :=
  ∀ y : X, d t y = d x y - r

lemma isTensor_def (d : X → X → ℝ≥0∞) (r : ℝ≥0∞) (x t : X) :
    IsTensor d r x t = (∀ y : X, d t y = d x y - r) := rfl

@[simp, grind =] lemma isTensor_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} :
    IsTensor d r x t ↔ ∀ y : X, d t y = d x y - r := Iff.rfl

lemma IsTensor.eq_sub {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} (ht : IsTensor d r x t) (y : X) :
    d t y = d x y - r := ht y

lemma IsTensor.le_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} (ht : IsTensor d r x t)
    (y : X) (s : ℝ≥0∞) : d t y ≤ s ↔ d x y ≤ r + s := by rw [ht y, tsub_le_iff_left]

lemma IsTensor.specializationLE_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X}
    (ht : IsTensor d r x t) (y : X) : specializationLE d t y ↔ d x y ≤ r := by
  rw [LawvereMetric.specializationLE_iff, ht y, tsub_eq_zero_iff_le]

/-- If `t` is a tensor of `r` with `x` in a Lawvere metric space `(X, d)`, then `d x t ≤ r`. -/
theorem IsTensor.dist_le {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞} {x t : X}
    (ht : IsTensor d r x t) : d x t ≤ r :=
  (ht.specializationLE_iff t).mp (specializationLE_refl hd t)

/-- If `t` is a tensor of `r` with `x` in a Lawvere metric space `(X, d)`, then
`specializationLE d t x`. -/
theorem IsTensor.specializationLE_self {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞}
    {x t : X} (ht : IsTensor d r x t) : specializationLE d t x := by
  rw [LawvereMetric.specializationLE_iff, ht x, hd.self x, zero_tsub]

/-- Tensors of the same pair `(r, x)` in a Lawvere metric space are specialization equivalent. -/
theorem IsTensor.specializationLE_of_isTensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {r : ℝ≥0∞} {x t₁ t₂ : X} (h₁ : IsTensor d r x t₁) (h₂ : IsTensor d r x t₂) :
    specializationLE d t₁ t₂ ∧ specializationLE d t₂ t₁ :=
  ⟨(h₁.specializationLE_iff t₂).mpr (h₂.dist_le hd),
   (h₂.specializationLE_iff t₁).mpr (h₁.dist_le hd)⟩

/-- Tensors of the same pair `(r, x)` in a separated Lawvere metric space are equal. -/
theorem IsTensor.eq_of_isTensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) {r : ℝ≥0∞} {x t₁ t₂ : X}
    (h₁ : IsTensor d r x t₁) (h₂ : IsTensor d r x t₂) : t₁ = t₂ :=
  have ⟨h12, h21⟩ := h₁.specializationLE_of_isTensor hd h₂
  hsep.eq_of_eq_zero (LawvereMetric.specializationLE_iff.mp h12)
    (LawvereMetric.specializationLE_iff.mp h21)

/-- Every point `x` is a tensor of `0` with itself. -/
theorem isTensor_zero_self (d : X → X → ℝ≥0∞) (x : X) : IsTensor d 0 x x := fun y ↦
  (tsub_zero (d x y)).symm

/-- Taking tensors preserves the specialization preorder in a Lawvere metric space. -/
theorem IsTensor.mono {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞}
    {x₁ x₂ t₁ t₂ : X} (h₁ : IsTensor d r x₁ t₁) (h₂ : IsTensor d r x₂ t₂)
    (hx : specializationLE d x₁ x₂) : specializationLE d t₁ t₂ :=
  (h₁.specializationLE_iff t₂).mpr <| (hd.triangle x₁ x₂ t₂).trans
    (by rw [LawvereMetric.specializationLE_iff.mp hx, zero_add]; exact h₂.dist_le hd)

/-- A Lawvere metric space `(X, d)` is *tensored* if every pair `(r, x)` admits a tensor. -/
def IsTensored {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsTensor d r x t

lemma isTensored_def (d : X → X → ℝ≥0∞) :
    IsTensored d = (∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsTensor d r x t) := rfl

@[simp, grind =] lemma isTensored_iff {d : X → X → ℝ≥0∞} :
    IsTensored d ↔ ∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsTensor d r x t := Iff.rfl

/-- A point `t : X` is a *cotensor* of `r : ℝ≥0∞` with `x : X` in `(X, d)` if
`d y t = d y x - r` for all `y : X`. -/
def IsCotensor {X : Type*} (d : X → X → ℝ≥0∞) (r : ℝ≥0∞) (x t : X) : Prop :=
  ∀ y : X, d y t = d y x - r

lemma isCotensor_def (d : X → X → ℝ≥0∞) (r : ℝ≥0∞) (x t : X) :
    IsCotensor d r x t = (∀ y : X, d y t = d y x - r) := rfl

@[simp, grind =] lemma isCotensor_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} :
    IsCotensor d r x t ↔ ∀ y : X, d y t = d y x - r := Iff.rfl

lemma isCotensor_iff_isTensor_lawvereOp {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} :
    IsCotensor d r x t ↔ IsTensor (lawvereOp d) r x t := by
  simp only [isCotensor_iff, isTensor_iff, lawvereOp_apply]

lemma isTensor_lawvereOp_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} :
    IsTensor (lawvereOp d) r x t ↔ IsCotensor d r x t := isCotensor_iff_isTensor_lawvereOp.symm

lemma isCotensor_lawvereOp_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} :
    IsCotensor (lawvereOp d) r x t ↔ IsTensor d r x t := by
  rw [isCotensor_iff_isTensor_lawvereOp, lawvereOp_lawvereOp]

lemma IsCotensor.eq_sub {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} (ht : IsCotensor d r x t)
    (y : X) : d y t = d y x - r := ht y

lemma IsCotensor.le_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X} (ht : IsCotensor d r x t)
    (y : X) (s : ℝ≥0∞) : d y t ≤ s ↔ d y x ≤ r + s :=
  (isCotensor_iff_isTensor_lawvereOp.mp ht).le_iff y s

lemma IsCotensor.specializationLE_iff {d : X → X → ℝ≥0∞} {r : ℝ≥0∞} {x t : X}
    (ht : IsCotensor d r x t) (y : X) : specializationLE d y t ↔ d y x ≤ r :=
  (specializationLE_lawvereOp_iff.symm).trans
    ((isCotensor_iff_isTensor_lawvereOp.mp ht).specializationLE_iff y)

/-- If `t` is a cotensor of `r` with `x` in a Lawvere metric space `(X, d)`, then `d t x ≤ r`. -/
theorem IsCotensor.dist_le {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞} {x t : X}
    (ht : IsCotensor d r x t) : d t x ≤ r :=
  (isCotensor_iff_isTensor_lawvereOp.mp ht).dist_le hd.lawvereOp

/-- If `t` is a cotensor of `r` with `x` in a Lawvere metric space `(X, d)`, then
`specializationLE d x t`. -/
theorem IsCotensor.self_specializationLE {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞}
    {x t : X} (ht : IsCotensor d r x t) : specializationLE d x t :=
  specializationLE_lawvereOp_iff.mp
    ((isCotensor_iff_isTensor_lawvereOp.mp ht).specializationLE_self hd.lawvereOp)

/-- Cotensors of the same pair `(r, x)` in a Lawvere metric space are specialization equivalent. -/
theorem IsCotensor.specializationLE_of_isCotensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {r : ℝ≥0∞} {x t₁ t₂ : X} (h₁ : IsCotensor d r x t₁) (h₂ : IsCotensor d r x t₂) :
    specializationLE d t₁ t₂ ∧ specializationLE d t₂ t₁ :=
  have ⟨h12, h21⟩ := (isCotensor_iff_isTensor_lawvereOp.mp h₁).specializationLE_of_isTensor
    hd.lawvereOp (isCotensor_iff_isTensor_lawvereOp.mp h₂)
  ⟨specializationLE_lawvereOp_iff.mp h21, specializationLE_lawvereOp_iff.mp h12⟩

/-- Cotensors of the same pair `(r, x)` in a separated Lawvere metric space are equal. -/
theorem IsCotensor.eq_of_isCotensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) {r : ℝ≥0∞} {x t₁ t₂ : X}
    (h₁ : IsCotensor d r x t₁) (h₂ : IsCotensor d r x t₂) : t₁ = t₂ :=
  (isCotensor_iff_isTensor_lawvereOp.mp h₁).eq_of_isTensor
    hd.lawvereOp (isSeparated_lawvereOp_iff.mpr hsep) (isCotensor_iff_isTensor_lawvereOp.mp h₂)

/-- Every point `x` is a cotensor of `0` with itself. -/
theorem isCotensor_zero_self (d : X → X → ℝ≥0∞) (x : X) : IsCotensor d 0 x x :=
  isCotensor_iff_isTensor_lawvereOp.mpr (isTensor_zero_self (lawvereOp d) x)

/-- Taking cotensors preserves the specialization preorder in a Lawvere metric space. -/
theorem IsCotensor.mono {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞}
    {x₁ x₂ t₁ t₂ : X} (h₁ : IsCotensor d r x₁ t₁) (h₂ : IsCotensor d r x₂ t₂)
    (hx : specializationLE d x₁ x₂) : specializationLE d t₁ t₂ :=
  specializationLE_lawvereOp_iff.mp <| (isCotensor_iff_isTensor_lawvereOp.mp h₂).mono hd.lawvereOp
    (isCotensor_iff_isTensor_lawvereOp.mp h₁) (specializationLE_lawvereOp_iff.mpr hx)

/-- A Lawvere metric space `(X, d)` is *cotensored* if every pair `(r, x)` admits a cotensor. -/
def IsCotensored {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsCotensor d r x t

lemma isCotensored_def (d : X → X → ℝ≥0∞) :
    IsCotensored d = (∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsCotensor d r x t) := rfl

@[simp, grind =] lemma isCotensored_iff {d : X → X → ℝ≥0∞} :
    IsCotensored d ↔ ∀ (r : ℝ≥0∞) (x : X), ∃ t : X, IsCotensor d r x t := Iff.rfl

lemma isCotensored_iff_isTensored_lawvereOp {d : X → X → ℝ≥0∞} :
    IsCotensored d ↔ IsTensored (lawvereOp d) := by
  simp only [isCotensored_iff, isTensored_iff, isCotensor_iff_isTensor_lawvereOp]

lemma isTensored_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsTensored (lawvereOp d) ↔ IsCotensored d := isCotensored_iff_isTensored_lawvereOp.symm

lemma isCotensored_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsCotensored (lawvereOp d) ↔ IsTensored d := by
  rw [isCotensored_iff_isTensored_lawvereOp, lawvereOp_lawvereOp]

/-- In a Lawvere metric space `(X, d)`, colimits of the shifted representable weight
`fun z ↦ r + d z x` are precisely tensors of `r` with `x`. -/
theorem isColimit_const_add_yonedaMap_iff {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {r : ℝ≥0∞} {x t : X} : IsColimit d (fun z ↦ r + d z x) t ↔ IsTensor d r x t := by
  refine forall_congr' fun y ↦ ?_
  have h1 : (fun z ↦ r + d z x) = fun z ↦ r + yonedaMap d x z :=
    funext fun z ↦ by rw [yonedaMap_apply]
  have h2 : (fun z ↦ d z y) = yonedaMap d y := (yonedaMap_def d y).symm
  rw [show rhoDist X (fun z ↦ r + d z x) (fun z ↦ d z y) = d x y - r from by
    rw [h1, h2, rhoDist_const_add_left, isIsometry_yonedaMap hd x y]]

/-- Any colimit of `fun z ↦ r + d z x` in a Lawvere metric space is a tensor of `r` with `x`. -/
theorem IsColimit.isTensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞} {x t : X}
    (ht : IsColimit d (fun z ↦ r + d z x) t) : IsTensor d r x t :=
  (isColimit_const_add_yonedaMap_iff hd).mp ht

/-- In a Lawvere metric space `(X, d)`, limits of the shifted corepresentable coweight
`fun z ↦ r + d x z` are precisely cotensors of `r` with `x`. -/
theorem isLimit_const_add_dist_left_iff {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {r : ℝ≥0∞} {x t : X} : IsLimit d (fun z ↦ r + d x z) t ↔ IsCotensor d r x t := by
  rw [isLimit_iff_isColimit_lawvereOp, isCotensor_iff_isTensor_lawvereOp]
  have h := isColimit_const_add_yonedaMap_iff hd.lawvereOp (r := r) (x := x) (t := t)
  simp only [lawvereOp_apply] at h; exact h

/-- Any limit of `fun z ↦ r + d x z` in a Lawvere metric space is a cotensor of `r` with `x`. -/
theorem IsLimit.isCotensor {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {r : ℝ≥0∞} {x t : X}
    (ht : IsLimit d (fun z ↦ r + d x z) t) : IsCotensor d r x t :=
  (isLimit_const_add_dist_left_iff hd).mp ht

/-- Every cocomplete Lawvere metric space is tensored. -/
theorem IsCocomplete.isTensored {d : X → X → ℝ≥0∞} (hc : IsCocomplete d)
    (hd : IsLawvereMetric d) : IsTensored d := fun r x ↦
  let ⟨t, ht⟩ := hc (fun z ↦ r + d z x) ((isWeight_dist_right hd x).const_add r)
  ⟨t, ht.isTensor hd⟩

/-- Every complete Lawvere metric space is cotensored. -/
theorem IsComplete.isCotensored {d : X → X → ℝ≥0∞} (hc : IsComplete d)
    (hd : IsLawvereMetric d) : IsCotensored d :=
  isCotensored_iff_isTensored_lawvereOp.mpr
    ((isComplete_iff_isCocomplete_lawvereOp.mp hc).isTensored hd.lawvereOp)

end TensorsAndCotensors

/-! ### 3. Stubbe's Join/Meet Characterization and Completeness Equivalence -/

section StubbeCompleteness

variable {X : Type*}

/-- If `d u y = ⨆ a : A, d a.1 y` for every `y : X`, then `u` is a least upper bound of `A` in
the specialization preorder of `(X, d)`. -/
theorem isLUB_specializationPreorder_of_dist_eq_iSup {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {A : Set X} {u : X} (hu : ∀ y : X, d u y = ⨆ a : A, d a.1 y) :
    @IsLUB X (specializationPreorder d hd).toLE A u := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [specializationPreorder_le, ← nonpos_iff_eq_zero]
    calc
      d a u ≤ ⨆ x : A, d x.1 u := le_iSup (fun x : A ↦ d x.1 u) ⟨a, ha⟩
      _ = d u u := (hu u).symm
      _ = 0 := hd.self u
  · rw [specializationPreorder_le, hu b]
    refine ENNReal.iSup_eq_zero.mpr fun a ↦ ?_
    have hle : (specializationPreorder d hd).le a.1 b := hb a.2
    exact (specializationPreorder_le d hd a.1 b).mp hle

/-- If `d y u = ⨆ a : A, d y a.1` for every `y : X`, then `u` is a greatest lower bound of `A` in
the specialization preorder of `(X, d)`. -/
theorem isGLB_specializationPreorder_of_dist_eq_iSup {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {A : Set X} {u : X} (hu : ∀ y : X, d y u = ⨆ a : A, d y a.1) :
    @IsGLB X (specializationPreorder d hd).toLE A u := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [specializationPreorder_le, ← nonpos_iff_eq_zero]
    calc
      d u a ≤ ⨆ x : A, d u x.1 := le_iSup (fun x : A ↦ d u x.1) ⟨a, ha⟩
      _ = d u u := (hu u).symm
      _ = 0 := hd.self u
  · rw [specializationPreorder_le, hu b]
    refine ENNReal.iSup_eq_zero.mpr fun a ↦ ?_
    have hle : (specializationPreorder d hd).le b a.1 := hb a.2
    exact (specializationPreorder_le d hd b a.1).mp hle

private lemma exists_isColimit_of_isTensored_and_join {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) (htens : IsTensored d)
    (hjoin : ∀ A : Set X, ∃ u : X,
      @IsLUB X (specializationPreorder d hd).toLE A u ∧ ∀ y : X, d u y = ⨆ a : A, d a.1 y)
    (φ : X → ℝ≥0∞) : ∃ a : X, IsColimit d φ a := by
  choose t ht using fun z : X ↦ htens (φ z) z
  obtain ⟨u, _, hu⟩ := hjoin (Set.range t)
  refine ⟨u, fun y ↦ ?_⟩
  calc
    d u y = ⨆ a : Set.range t, d a.1 y := hu y
    _ = ⨆ z : X, d (t z) y := iSup_range' (fun x ↦ d x y) t
    _ = ⨆ z : X, (d z y - φ z) := iSup_congr fun z ↦ (ht z).eq_sub y
    _ = rhoDist X φ (fun z ↦ d z y) := by rw [rhoDist_def]

/-- A Lawvere metric space `(X, d)` is cocomplete if and only if it is tensored and every subset
`A : Set X` admits a specialization join `u` preserving distances on the left:
`d u y = ⨆ a : A, d a.1 y`. -/
theorem isCocomplete_iff_isTensored_and_join {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsCocomplete d ↔
      IsTensored d ∧
        ∀ A : Set X, ∃ u : X,
          @IsLUB X (specializationPreorder d hd).toLE A u ∧ ∀ y : X, d u y = ⨆ a : A, d a.1 y := by
  constructor
  · intro hc
    refine ⟨hc.isTensored hd, fun A ↦ ?_⟩
    let φ : X → ℝ≥0∞ := fun z ↦ ⨅ a : A, d z a.1
    have hφ : IsWeight d φ := isWeight_iInf_apply fun a ↦ isWeight_dist_right hd a.1
    obtain ⟨u, hu⟩ := hc φ hφ
    have hdist : ∀ y : X, d u y = ⨆ a : A, d a.1 y := fun y ↦ by
      calc
        d u y = rhoDist X φ (fun z ↦ d z y) := hu y
        _ = ⨆ z : X, (d z y - ⨅ a : A, d z a.1) := by rw [rhoDist_def]
        _ = ⨆ z : X, ⨆ a : A, (d z y - d z a.1) := by simp only [ENNReal.sub_iInf]
        _ = ⨆ a : A, ⨆ z : X, (d z y - d z a.1) := iSup_comm
        _ = ⨆ a : A, rhoDist X (yonedaMap d a.1) (yonedaMap d y) := by
            simp only [rhoDist_def, yonedaMap_apply]
        _ = ⨆ a : A, d a.1 y := by
            simp only [(isIsometry_yonedaMap hd).apply_eq]
    exact ⟨u, isLUB_specializationPreorder_of_dist_eq_iSup hd hdist, hdist⟩
  · rintro ⟨htens, hjoin⟩ φ _
    exact exists_isColimit_of_isTensored_and_join hd htens hjoin φ

/-- Dual characterization of completeness for a Lawvere metric space `(X, d)`: `d` is complete if
and only if it is cotensored and every subset `A : Set X` admits a specialization meet `u`
preserving distances on the right: `d y u = ⨆ a : A, d y a.1`. -/
theorem isComplete_iff_isCotensored_and_meet {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsComplete d ↔
      IsCotensored d ∧
        ∀ A : Set X, ∃ u : X,
          @IsGLB X (specializationPreorder d hd).toLE A u ∧ ∀ y : X, d y u = ⨆ a : A, d y a.1 := by
  rw [isComplete_iff_isCocomplete_lawvereOp, isCocomplete_iff_isTensored_and_join hd.lawvereOp,
    isCotensored_iff_isTensored_lawvereOp]
  refine and_congr_right fun _ ↦ forall_congr' fun A ↦ exists_congr fun u ↦ ?_
  have hdual :
      @IsLUB X (specializationPreorder (lawvereOp d) hd.lawvereOp).toLE A u ↔
        @IsGLB X (specializationPreorder d hd).toLE A u := by
    change (u ∈ @upperBounds X (specializationPreorder (lawvereOp d) hd.lawvereOp).toLE A ∧
        ∀ b ∈ @upperBounds X (specializationPreorder (lawvereOp d) hd.lawvereOp).toLE A,
          (specializationPreorder (lawvereOp d) hd.lawvereOp).le u b) ↔
      (u ∈ @lowerBounds X (specializationPreorder d hd).toLE A ∧
        ∀ b ∈ @lowerBounds X (specializationPreorder d hd).toLE A,
          (specializationPreorder d hd).le b u)
    simp only [upperBounds, lowerBounds, mem_ofPred_eq, specializationPreorder_le, lawvereOp_apply]
  simp only [hdual, lawvereOp_apply]

/-- In a cocomplete Lawvere metric space, every function `φ : X → ℝ≥0∞` (not just weights)
admits a colimit. -/
theorem IsCocomplete.exists_isColimit {d : X → X → ℝ≥0∞} (hc : IsCocomplete d)
    (hd : IsLawvereMetric d) (φ : X → ℝ≥0∞) : ∃ a : X, IsColimit d φ a :=
  have ⟨htens, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
  exists_isColimit_of_isTensored_and_join hd htens hjoin φ

/-- **Stubbe's Cocomplete-vs-Complete Theorem**: a Lawvere metric space `(X, d)` is cocomplete if
and only if it is complete. -/
theorem isCocomplete_iff_isComplete {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsCocomplete d ↔ IsComplete d := by
  have forward : ∀ {d' : X → X → ℝ≥0∞}, IsLawvereMetric d' → IsCocomplete d' → IsComplete d' := by
    intro d' hd' hc' ψ _
    have ⟨htens, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd').mp hc'
    let A : Set X := { z : X | ∀ w : X, d' z w ≤ ψ w }
    obtain ⟨u, hu_lub, hu_eq⟩ := hjoin A
    refine ⟨u, isLimit_iff.mpr fun y ↦ le_antisymm ?_ ?_⟩
    · set r : ℝ≥0∞ := rhoDist X ψ (fun w ↦ d' y w)
      obtain ⟨t, ht⟩ := htens r y
      have htA : t ∈ A := fun w ↦ by
        rw [ht w, tsub_le_iff_left]
        exact le_rhoDist_add ψ (fun z ↦ d' y z) w
      have htu : (specializationPreorder d' hd').le t u := hu_lub.1 htA
      have hdtu : d' t u = 0 := (specializationPreorder_le d' hd' t u).mp htu
      rw [ht u, tsub_eq_zero_iff_le] at hdtu
      exact hdtu
    · have huA : u ∈ A := fun w ↦ by
        rw [hu_eq w]
        exact iSup_le fun z ↦ z.2 w
      rw [rhoDist_le_iff_le_add]
      intro w
      exact (hd'.triangle y u w).trans (add_le_add le_rfl (huA w))
  refine ⟨forward hd, fun hcomp ↦ ?_⟩
  rw [isCocomplete_iff_isComplete_lawvereOp]
  exact forward hd.lawvereOp (isComplete_iff_isCocomplete_lawvereOp.mp hcomp)

/-- Every cocomplete Lawvere metric space is complete. -/
theorem IsCocomplete.isComplete {d : X → X → ℝ≥0∞} (hc : IsCocomplete d)
    (hd : IsLawvereMetric d) : IsComplete d := (isCocomplete_iff_isComplete hd).mp hc

/-- Every complete Lawvere metric space is cocomplete. -/
theorem IsComplete.isCocomplete {d : X → X → ℝ≥0∞} (hc : IsComplete d)
    (hd : IsLawvereMetric d) : IsCocomplete d := (isCocomplete_iff_isComplete hd).mpr hc

/-- In a complete Lawvere metric space, every function `ψ : X → ℝ≥0∞` admits a limit. -/
theorem IsComplete.exists_isLimit {d : X → X → ℝ≥0∞} (hc : IsComplete d)
    (hd : IsLawvereMetric d) (ψ : X → ℝ≥0∞) : ∃ a : X, IsLimit d ψ a :=
  (isComplete_iff_isCocomplete_lawvereOp.mp hc).exists_isColimit hd.lawvereOp ψ

/-- `(X, lawvereOp d)` is cocomplete iff `(X, d)` is cocomplete. -/
theorem isCocomplete_lawvereOp_iff {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsCocomplete (lawvereOp d) ↔ IsCocomplete d :=
  isComplete_iff_isCocomplete_lawvereOp.symm.trans (isCocomplete_iff_isComplete hd).symm

/-- `(X, lawvereOp d)` is complete iff `(X, d)` is complete. -/
theorem isComplete_lawvereOp_iff {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsComplete (lawvereOp d) ↔ IsComplete d :=
  isCocomplete_iff_isComplete_lawvereOp.symm.trans (isCocomplete_iff_isComplete hd)

end StubbeCompleteness

/-! ### 4. Canonical Cocomplete/Complete Spaces and Closed Subfamilies -/

section CanonicalCompleteSpaces

/-- In `(X → ℝ≥0∞, rhoDist X)`, `fun x ↦ r + f x` is the tensor of `r` with `f`. -/
theorem isTensor_rhoDist (X : Type*) (r : ℝ≥0∞) (f : X → ℝ≥0∞) :
    IsTensor (rhoDist X) r f (fun x ↦ r + f x) := fun g ↦ rhoDist_const_add_left X r f g

/-- In `(X → ℝ≥0∞, rhoDist X)`, `fun x ↦ f x - r` is the cotensor of `r` with `f`. -/
theorem isCotensor_rhoDist (X : Type*) (r : ℝ≥0∞) (f : X → ℝ≥0∞) :
    IsCotensor (rhoDist X) r f (fun x ↦ f x - r) := fun g ↦ rhoDist_sub_const_right X r g f

/-- `(X → ℝ≥0∞, rhoDist X)` is tensored. -/
theorem isTensored_rhoDist (X : Type*) : IsTensored (rhoDist X) := fun r f ↦
  ⟨fun x ↦ r + f x, isTensor_rhoDist X r f⟩

/-- `(X → ℝ≥0∞, rhoDist X)` is cotensored. -/
theorem isCotensored_rhoDist (X : Type*) : IsCotensored (rhoDist X) := fun r f ↦
  ⟨fun x ↦ f x - r, isCotensor_rhoDist X r f⟩

private lemma rhoDist_iInf_left {X ι : Type*} (f : ι → X → ℝ≥0∞) (g : X → ℝ≥0∞) :
    rhoDist X (fun x ↦ ⨅ i : ι, f i x) g = ⨆ i : ι, rhoDist X (f i) g := by
  simp only [rhoDist_def, ENNReal.sub_iInf]; exact iSup_comm

private lemma rhoDist_iSup_right {X ι : Type*} (g : X → ℝ≥0∞) (f : ι → X → ℝ≥0∞) :
    rhoDist X g (fun x ↦ ⨆ i : ι, f i x) = ⨆ i : ι, rhoDist X g (f i) := by
  simp only [rhoDist_def, ENNReal.iSup_sub]; exact iSup_comm

/-- `(X → ℝ≥0∞, rhoDist X)` is cocomplete. -/
theorem isCocomplete_rhoDist (X : Type*) : IsCocomplete (rhoDist X) := by
  have hd := isLawvereMetric_rhoDist X
  refine (isCocomplete_iff_isTensored_and_join hd).mpr ⟨isTensored_rhoDist X, fun A ↦ ?_⟩
  let u : X → ℝ≥0∞ := fun x ↦ ⨅ a : A, a.1 x
  have hdist : ∀ g : X → ℝ≥0∞, rhoDist X u g = ⨆ a : A, rhoDist X a.1 g := fun g ↦
    rhoDist_iInf_left (fun a : A ↦ a.1) g
  exact ⟨u, isLUB_specializationPreorder_of_dist_eq_iSup hd hdist, hdist⟩

/-- `(X → ℝ≥0∞, rhoDist X)` is complete. -/
theorem isComplete_rhoDist (X : Type*) : IsComplete (rhoDist X) :=
  (isCocomplete_rhoDist X).isComplete (isLawvereMetric_rhoDist X)

private lemma iInf_subtype_val_eq_image {X : Type*} {P : (X → ℝ≥0∞) → Prop}
    (A : Set (Subtype P)) (x : X) :
    ⨅ a : A, a.1.1 x = ⨅ f : (Subtype.val '' A : Set (X → ℝ≥0∞)), f.1 x :=
  le_antisymm
    (le_iInf fun f ↦ let ⟨a, ha, hfa⟩ := f.2; (iInf_le (fun b : A ↦ b.1.1 x) ⟨a, ha⟩).trans_eq
      (congrFun hfa x))
    (le_iInf fun a ↦ iInf_le (fun g : (Subtype.val '' A : Set (X → ℝ≥0∞)) ↦ g.1 x)
      ⟨a.1.1, a.1, a.2, rfl⟩)

private lemma iSup_subtype_val_eq_image {X : Type*} {P : (X → ℝ≥0∞) → Prop}
    (A : Set (Subtype P)) (x : X) :
    ⨆ a : A, a.1.1 x = ⨆ f : (Subtype.val '' A : Set (X → ℝ≥0∞)), f.1 x :=
  le_antisymm
    (iSup_le fun a ↦ le_iSup (fun g : (Subtype.val '' A : Set (X → ℝ≥0∞)) ↦ g.1 x)
      ⟨a.1.1, a.1, a.2, rfl⟩)
    (iSup_le fun f ↦ let ⟨a, ha, hfa⟩ := f.2; (congrFun hfa x).symm.le.trans
      (le_iSup (fun b : A ↦ b.1.1 x) ⟨a, ha⟩))

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under set infima `fun x ↦ ⨅ f : S, f.1 x` and
left tensor shifts `fun x ↦ r + φ x` is cocomplete with respect to the restricted `rhoDist X`. -/
theorem isCocomplete_subtype_rhoDist_of_sInf {X : Type*} {P : (X → ℝ≥0∞) → Prop}
    (hInf : ∀ S : Set (X → ℝ≥0∞), (∀ f ∈ S, P f) → P (fun x ↦ ⨅ f : S, f.1 x))
    (hAdd : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ r + φ x)) :
    IsCocomplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) := by
  have hdP := (isLawvereMetric_rhoDist X).subtype P
  refine (isCocomplete_iff_isTensored_and_join hdP).mpr ⟨fun r a ↦ ?_, fun A ↦ ?_⟩
  · exact ⟨⟨fun x ↦ r + a.1 x, hAdd a.1 r a.2⟩, fun b ↦ isTensor_rhoDist X r a.1 b.1⟩
  · have huP : P (fun x ↦ ⨅ a : A, a.1.1 x) := by
      simpa only [funext (iInf_subtype_val_eq_image A)] using
        hInf (Subtype.val '' A) (fun _ ⟨a, _, h⟩ ↦ h ▸ a.2)
    have hdist : ∀ b : Subtype P, rhoDist X (fun x ↦ ⨅ a : A, a.1.1 x) b.1 =
        ⨆ a : A, rhoDist X a.1.1 b.1 := fun b ↦ rhoDist_iInf_left (fun a : A ↦ a.1.1) b.1
    exact ⟨⟨_, huP⟩, isLUB_specializationPreorder_of_dist_eq_iSup hdP hdist, hdist⟩

universe u

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under arbitrary pointwise infima and left
tensor shifts `fun x ↦ r + φ x` is cocomplete with respect to the restricted `rhoDist X`. -/
theorem isCocomplete_subtype_rhoDist_of_iInf {X : Type u} {P : (X → ℝ≥0∞) → Prop}
    (hInf : ∀ {ι : Type u} (f : ι → X → ℝ≥0∞), (∀ i, P (f i)) → P (fun x ↦ ⨅ i, f i x))
    (hAdd : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ r + φ x)) :
    IsCocomplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) :=
  isCocomplete_subtype_rhoDist_of_sInf
    (fun S hS ↦ hInf (fun f : S ↦ f.1) fun f ↦ hS f.1 f.2) hAdd

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under arbitrary pointwise infima and left
tensor shifts `fun x ↦ r + φ x` is complete with respect to the restricted `rhoDist X`. -/
theorem isComplete_subtype_rhoDist_of_iInf {X : Type u} {P : (X → ℝ≥0∞) → Prop}
    (hInf : ∀ {ι : Type u} (f : ι → X → ℝ≥0∞), (∀ i, P (f i)) → P (fun x ↦ ⨅ i, f i x))
    (hAdd : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ r + φ x)) :
    IsComplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) :=
  (isCocomplete_subtype_rhoDist_of_iInf hInf hAdd).isComplete
    ((isLawvereMetric_rhoDist X).subtype P)

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under set suprema `fun x ↦ ⨆ f : S, f.1 x` and
right cotensor shifts `fun x ↦ φ x - r` is complete with respect to the restricted `rhoDist X`. -/
theorem isComplete_subtype_rhoDist_of_sSup {X : Type*} {P : (X → ℝ≥0∞) → Prop}
    (hSup : ∀ S : Set (X → ℝ≥0∞), (∀ f ∈ S, P f) → P (fun x ↦ ⨆ f : S, f.1 x))
    (hSub : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ φ x - r)) :
    IsComplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) := by
  have hdP := (isLawvereMetric_rhoDist X).subtype P
  refine (isComplete_iff_isCotensored_and_meet hdP).mpr ⟨fun r a ↦ ?_, fun A ↦ ?_⟩
  · exact ⟨⟨fun x ↦ a.1 x - r, hSub a.1 r a.2⟩, fun b ↦ isCotensor_rhoDist X r a.1 b.1⟩
  · have huP : P (fun x ↦ ⨆ a : A, a.1.1 x) := by
      simpa only [funext (iSup_subtype_val_eq_image A)] using
        hSup (Subtype.val '' A) (fun _ ⟨a, _, h⟩ ↦ h ▸ a.2)
    have hdist : ∀ b : Subtype P, rhoDist X b.1 (fun x ↦ ⨆ a : A, a.1.1 x) =
        ⨆ a : A, rhoDist X b.1 a.1.1 := fun b ↦ rhoDist_iSup_right b.1 (fun a : A ↦ a.1.1)
    exact ⟨⟨_, huP⟩, isGLB_specializationPreorder_of_dist_eq_iSup hdP hdist, hdist⟩

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under arbitrary pointwise suprema and right
cotensor shifts `fun x ↦ φ x - r` is complete with respect to the restricted `rhoDist X`. -/
theorem isComplete_subtype_rhoDist_of_iSup {X : Type u} {P : (X → ℝ≥0∞) → Prop}
    (hSup : ∀ {ι : Type u} (f : ι → X → ℝ≥0∞), (∀ i, P (f i)) → P (fun x ↦ ⨆ i, f i x))
    (hSub : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ φ x - r)) :
    IsComplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) :=
  isComplete_subtype_rhoDist_of_sSup
    (fun S hS ↦ hSup (fun f : S ↦ f.1) fun f ↦ hS f.1 f.2) hSub

/-- Any subfamily `P : (X → ℝ≥0∞) → Prop` closed under arbitrary pointwise suprema and right
cotensor shifts `fun x ↦ φ x - r` is cocomplete with respect to the restricted `rhoDist X`. -/
theorem isCocomplete_subtype_rhoDist_of_iSup {X : Type u} {P : (X → ℝ≥0∞) → Prop}
    (hSup : ∀ {ι : Type u} (f : ι → X → ℝ≥0∞), (∀ i, P (f i)) → P (fun x ↦ ⨆ i, f i x))
    (hSub : ∀ (φ : X → ℝ≥0∞) (r : ℝ≥0∞), P φ → P (fun x ↦ φ x - r)) :
    IsCocomplete (fun a b : Subtype P ↦ rhoDist X a.1 b.1) :=
  (isComplete_subtype_rhoDist_of_iSup hSup hSub).isCocomplete
    ((isLawvereMetric_rhoDist X).subtype P)

/-- In `(ℝ≥0∞, lawvereLeft)`, `r + a` is the tensor of `r` with `a`. -/
theorem isTensor_lawvereLeft (r a : ℝ≥0∞) : IsTensor lawvereLeft r a (r + a) := fun b ↦ by
  simp only [lawvereLeft_apply, add_comm r a, tsub_tsub]

/-- In `(ℝ≥0∞, lawvereLeft)`, `a - r` is the cotensor of `r` with `a`. -/
theorem isCotensor_lawvereLeft (r a : ℝ≥0∞) : IsCotensor lawvereLeft r a (a - r) := fun b ↦ by
  simp only [lawvereLeft_apply, tsub_right_comm]

/-- `(ℝ≥0∞, lawvereLeft)` is tensored. -/
theorem isTensored_lawvereLeft : IsTensored lawvereLeft := fun r a ↦
  ⟨r + a, isTensor_lawvereLeft r a⟩

/-- `(ℝ≥0∞, lawvereLeft)` is cotensored. -/
theorem isCotensored_lawvereLeft : IsCotensored lawvereLeft := fun r a ↦
  ⟨a - r, isCotensor_lawvereLeft r a⟩

/-- `(ℝ≥0∞, lawvereLeft)` is cocomplete. -/
theorem isCocomplete_lawvereLeft : IsCocomplete lawvereLeft := by
  have hd := isLawvereMetric_lawvereLeft
  refine (isCocomplete_iff_isTensored_and_join hd).mpr ⟨isTensored_lawvereLeft, fun A ↦ ?_⟩
  have hdist : ∀ y : ℝ≥0∞, lawvereLeft (⨅ a : A, a.1) y = ⨆ a : A, lawvereLeft a.1 y :=
    fun y ↦ by simp only [lawvereLeft_apply, ENNReal.sub_iInf]
  exact ⟨⨅ a : A, a.1, isLUB_specializationPreorder_of_dist_eq_iSup hd hdist, hdist⟩

/-- `(ℝ≥0∞, lawvereLeft)` is complete. -/
theorem isComplete_lawvereLeft : IsComplete lawvereLeft :=
  isCocomplete_lawvereLeft.isComplete isLawvereMetric_lawvereLeft

/-- In `(ℝ≥0∞, lawvereRight)`, `a - r` is the tensor of `r` with `a`. -/
theorem isTensor_lawvereRight (r a : ℝ≥0∞) : IsTensor lawvereRight r a (a - r) :=
  (isTensor_lawvereOp_iff (d := lawvereLeft)).mpr (isCotensor_lawvereLeft r a)

/-- In `(ℝ≥0∞, lawvereRight)`, `r + a` is the cotensor of `r` with `a`. -/
theorem isCotensor_lawvereRight (r a : ℝ≥0∞) : IsCotensor lawvereRight r a (r + a) :=
  (isCotensor_lawvereOp_iff (d := lawvereLeft)).mpr (isTensor_lawvereLeft r a)

/-- `(ℝ≥0∞, lawvereRight)` is tensored. -/
theorem isTensored_lawvereRight : IsTensored lawvereRight := fun r a ↦
  ⟨a - r, isTensor_lawvereRight r a⟩

/-- `(ℝ≥0∞, lawvereRight)` is cotensored. -/
theorem isCotensored_lawvereRight : IsCotensored lawvereRight := fun r a ↦
  ⟨r + a, isCotensor_lawvereRight r a⟩

/-- `(ℝ≥0∞, lawvereRight)` is cocomplete. -/
theorem isCocomplete_lawvereRight : IsCocomplete lawvereRight :=
  (isCocomplete_lawvereOp_iff isLawvereMetric_lawvereLeft).mpr isCocomplete_lawvereLeft

/-- `(ℝ≥0∞, lawvereRight)` is complete. -/
theorem isComplete_lawvereRight : IsComplete lawvereRight :=
  (isComplete_lawvereOp_iff isLawvereMetric_lawvereLeft).mpr isComplete_lawvereLeft

end CanonicalCompleteSpaces

/-! ### 5. Non-Expansiveness via Tensors and Cotensors -/

section NonExpansiveViaTensor

variable {X Y : Type*}

/-- A map between tensored Lawvere metric spaces is non-expansive if and only if it preserves the
specialization preorder and satisfies `r ⊗ f x ⊑ f (r ⊗ x)` for all tensors. -/
theorem isNonExpansive_iff_monotone_and_tensor
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    (htX : IsTensored dX) (htY : IsTensored dY) {f : X → Y} :
    IsNonExpansive dX dY f ↔
      @Monotone X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f ∧
        ∀ ⦃r : ℝ≥0∞⦄ ⦃x tX : X⦄ ⦃tY : Y⦄,
          IsTensor dX r x tX → IsTensor dY r (f x) tY → specializationLE dY tY (f tX) := by
  constructor
  · intro hf
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun r x tX tY htx hty ↦ ?_⟩
    · rw [specializationPreorder_le]
      exact specializationLE_iff.mp
        (hf.specializationLE_mono ((specializationPreorder_le dX hdX x₁ x₂).mp hx))
    · rw [hty.specializationLE_iff (f tX)]
      exact (hf x tX).trans (htx.dist_le hdX)
  · rintro ⟨hmono, htens⟩ x₁ x₂
    obtain ⟨tX, htX'⟩ := htX (dX x₁ x₂) x₁
    obtain ⟨tY, htY'⟩ := htY (dX x₁ x₂) (f x₁)
    have htx₂ : (specializationPreorder dX hdX).le tX x₂ := by
      rw [specializationPreorder_le, htX' x₂, tsub_self]
    have hftx₂ : dY (f tX) (f x₂) = 0 :=
      (specializationPreorder_le dY hdY (f tX) (f x₂)).mp (hmono htx₂)
    have htyft : dY tY (f tX) = 0 := specializationLE_iff.mp (htens htX' htY')
    have htyfx₂ : dY tY (f x₂) = 0 := by
      rw [← nonpos_iff_eq_zero]
      exact (hdY.triangle tY (f tX) (f x₂)).trans_eq (by rw [htyft, hftx₂, zero_add])
    exact (htY'.specializationLE_iff (f x₂)).mp (specializationLE_iff.mpr htyfx₂)

private lemma monotone_specializationPreorder_lawvereOp_iff
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY) {f : X → Y} :
    @Monotone X Y (specializationPreorder (lawvereOp dX) hdX.lawvereOp)
        (specializationPreorder (lawvereOp dY) hdY.lawvereOp) f ↔
      @Monotone X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f := by
  refine ⟨fun h x₁ x₂ hx ↦ ?_, fun h x₁ x₂ hx ↦ ?_⟩
  · exact (specializationPreorder_le (lawvereOp dY) hdY.lawvereOp (f x₂) (f x₁)).mp <|
      h ((specializationPreorder_le (lawvereOp dX) hdX.lawvereOp x₂ x₁).mpr
        ((specializationPreorder_le dX hdX x₁ x₂).mp hx))
  · exact (specializationPreorder_le dY hdY (f x₂) (f x₁)).mp <|
      h ((specializationPreorder_le dX hdX x₂ x₁).mpr
        ((specializationPreorder_le (lawvereOp dX) hdX.lawvereOp x₁ x₂).mp hx))

/-- Dual tensor criterion: a map between cotensored Lawvere metric spaces is non-expansive if and
only if it preserves the specialization preorder and satisfies `f (r ↣ x) ⊑ r ↣ f x` for all
cotensors. -/
theorem isNonExpansive_iff_monotone_and_cotensor
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    (hcX : IsCotensored dX) (hcY : IsCotensored dY) {f : X → Y} :
    IsNonExpansive dX dY f ↔
      @Monotone X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f ∧
        ∀ ⦃r : ℝ≥0∞⦄ ⦃x tX : X⦄ ⦃tY : Y⦄,
          IsCotensor dX r x tX → IsCotensor dY r (f x) tY → specializationLE dY (f tX) tY := by
  rw [← isNonExpansive_lawvereOp_iff,
    isNonExpansive_iff_monotone_and_tensor hdX.lawvereOp hdY.lawvereOp
      (isCotensored_iff_isTensored_lawvereOp.mp hcX)
      (isCotensored_iff_isTensored_lawvereOp.mp hcY)]
  simp only [monotone_specializationPreorder_lawvereOp_iff hdX hdY,
    isCotensor_iff_isTensor_lawvereOp, specializationLE_lawvereOp_iff]

/-- Specialization of `isNonExpansive_iff_monotone_and_tensor` to explicit tensor operations. -/
theorem isNonExpansive_iff_monotone_and_tensor_of
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    {tensX : ℝ≥0∞ → X → X} {tensY : ℝ≥0∞ → Y → Y}
    (htX : ∀ r x, IsTensor dX r x (tensX r x)) (htY : ∀ r y, IsTensor dY r y (tensY r y))
    {f : X → Y} :
    IsNonExpansive dX dY f ↔
      @Monotone X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f ∧
        ∀ (r : ℝ≥0∞) (x : X), specializationLE dY (tensY r (f x)) (f (tensX r x)) := by
  rw [isNonExpansive_iff_monotone_and_tensor hdX hdY (fun r x ↦ ⟨_, htX r x⟩)
    (fun r y ↦ ⟨_, htY r y⟩)]
  refine and_congr_right fun hmono ↦ ⟨fun h r x ↦ h (htX r x) (htY r (f x)), ?_⟩
  intro h r x tX tY htx hty
  have ⟨_, htx2⟩ := htx.specializationLE_of_isTensor hdX (htX r x)
  have ⟨hty1, _⟩ := hty.specializationLE_of_isTensor hdY (htY r (f x))
  have hft : specializationLE dY (f (tensX r x)) (f tX) :=
    specializationLE_iff.mpr ((specializationPreorder_le dY hdY _ _).mp
      (hmono ((specializationPreorder_le dX hdX _ _).mpr (specializationLE_iff.mp htx2))))
  exact specializationLE_trans hdY hty1 (specializationLE_trans hdY (h r x) hft)

/-- Specialization of `isNonExpansive_iff_monotone_and_cotensor` to explicit cotensor
operations. -/
theorem isNonExpansive_iff_monotone_and_cotensor_of
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    {cotX : ℝ≥0∞ → X → X} {cotY : ℝ≥0∞ → Y → Y}
    (hcX : ∀ r x, IsCotensor dX r x (cotX r x)) (hcY : ∀ r y, IsCotensor dY r y (cotY r y))
    {f : X → Y} :
    IsNonExpansive dX dY f ↔
      @Monotone X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f ∧
        ∀ (r : ℝ≥0∞) (x : X), specializationLE dY (f (cotX r x)) (cotY r (f x)) := by
  rw [isNonExpansive_iff_monotone_and_cotensor hdX hdY (fun r x ↦ ⟨_, hcX r x⟩)
    (fun r y ↦ ⟨_, hcY r y⟩)]
  refine and_congr_right fun hmono ↦ ⟨fun h r x ↦ h (hcX r x) (hcY r (f x)), ?_⟩
  intro h r x tX tY htx hty
  have ⟨htx1, _⟩ := htx.specializationLE_of_isCotensor hdX (hcX r x)
  have ⟨_, hty2⟩ := hty.specializationLE_of_isCotensor hdY (hcY r (f x))
  have hft : specializationLE dY (f tX) (f (cotX r x)) :=
    specializationLE_iff.mpr ((specializationPreorder_le dY hdY _ _).mp
      (hmono ((specializationPreorder_le dX hdX _ _).mpr (specializationLE_iff.mp htx1))))
  exact specializationLE_trans hdY hft (specializationLE_trans hdY (h r x) hty2)

end NonExpansiveViaTensor

/-! ### 6. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- `(Bool → ℝ≥0∞, rhoDist Bool)` is nontrivial, separated, cocomplete, and complete. -/
theorem nontrivial_separated_isCocomplete_rhoDist_bool :
    Nontrivial (Bool → ℝ≥0∞) ∧ IsLawvereMetric (rhoDist Bool) ∧
      IsSeparated (rhoDist Bool) ∧ IsCocomplete (rhoDist Bool) ∧ IsComplete (rhoDist Bool) :=
  ⟨inferInstance, isLawvereMetric_rhoDist Bool, isSeparated_rhoDist Bool,
   isCocomplete_rhoDist Bool, isComplete_rhoDist Bool⟩

/-- `(ℝ≥0∞, lawvereLeft)` is nontrivial, separated, cocomplete, and complete. -/
theorem nontrivial_separated_isCocomplete_lawvereLeft :
    Nontrivial ℝ≥0∞ ∧ IsLawvereMetric lawvereLeft ∧ IsSeparated lawvereLeft ∧
      IsCocomplete lawvereLeft ∧ IsComplete lawvereLeft :=
  ⟨inferInstance, isLawvereMetric_lawvereLeft, isSeparated_lawvereLeft,
   isCocomplete_lawvereLeft, isComplete_lawvereLeft⟩

/-- The discrete `0`/`⊤` distance on `Bool` is a nontrivial, symmetric, separated Lawvere metric. -/
theorem isLawvereMetric_discrete_bool :
    Nontrivial Bool ∧
      IsLawvereMetric (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) ∧
      IsSymmetric (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) ∧
      IsSeparated (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) := by
  refine ⟨inferInstance, ⟨fun a ↦ by simp only [↓reduceIte], fun a b c ↦ ?_⟩,
    fun a b ↦ ?_, fun a b hab _ ↦ ?_⟩
  · cases a <;> cases b <;> cases c <;> simp
  · cases a <;> cases b <;> simp
  · cases a <;> cases b <;> simp at hab ⊢

/-- The discrete `0`/`⊤` metric on `Bool` is not tensored. -/
theorem not_isTensored_discrete_bool :
    ¬ IsTensored (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) := by
  intro htens
  obtain ⟨t, ht⟩ := htens ⊤ true
  have ht1 := ht true
  have ht2 := ht false
  cases t <;> simp at ht1 ht2

/-- The discrete `0`/`⊤` metric on `Bool` is not cocomplete (and not complete). -/
theorem not_isCocomplete_discrete_bool :
    ¬ IsCocomplete (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) ∧
      ¬ IsComplete (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) := by
  have hd := isLawvereMetric_discrete_bool.2.1
  have hnc : ¬ IsCocomplete (fun a b : Bool ↦ if a = b then 0 else (⊤ : ℝ≥0∞)) :=
    fun hc ↦ not_isTensored_discrete_bool (hc.isTensored hd)
  exact ⟨hnc, fun hcomp ↦ hnc (hcomp.isCocomplete hd)⟩

/-- On `Fin 3`, the poset distance `d i j = if i = 0 ∨ i = j then 0 else ⊤` witnesses that a
nontrivial, separated, tensored Lawvere metric space need not be cocomplete. -/
theorem exists_nontrivial_separated_isTensored_not_isCocomplete :
    ∃ d : Fin 3 → Fin 3 → ℝ≥0∞,
      Nontrivial (Fin 3) ∧ IsLawvereMetric d ∧ IsSeparated d ∧ IsTensored d ∧ ¬ IsCocomplete d := by
  let d : Fin 3 → Fin 3 → ℝ≥0∞ := fun i j ↦ if i = 0 ∨ i = j then 0 else ⊤
  have hd : IsLawvereMetric d := by
    refine ⟨fun i ↦ by simp only [d, or_true, ↓reduceIte], fun i j k ↦ ?_⟩
    by_cases hij : i = 0 ∨ i = j
    · rcases hij with rfl | rfl <;> simp [d]
    · simp only [d, hij, ↓reduceIte, top_add, le_top]
  have hsep : IsSeparated d := fun i j hij hji ↦ by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · exact hj.symm
      · simp [d, hj] at hji
    · simpa only [d, hi, false_or, ite_eq_left_iff, ENNReal.top_ne_zero, imp_false,
        not_not] using hij
  have htens : IsTensored d := fun r i ↦ by
    by_cases hr : r = ⊤
    · refine ⟨0, fun j ↦ ?_⟩
      subst hr; simp [d]
    · refine ⟨i, fun j ↦ ?_⟩
      by_cases hij : i = 0 ∨ i = j <;> simp [d, hij, hr]
  have hnc : ¬ IsCocomplete d := fun hc ↦ by
    obtain ⟨_, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
    obtain ⟨u, hu_lub, _⟩ := hjoin ({1, 2} : Set (Fin 3))
    have heq_of_ne : ∀ a : Fin 3, a ≠ 0 → d a u = 0 → a = u := fun a ha0 hda ↦ by
      simpa only [d, ha0, false_or, ite_eq_left_iff, ENNReal.top_ne_zero, imp_false, not_not]
        using hda
    have h1 := heq_of_ne 1 (by decide) ((specializationPreorder_le d hd 1 u).mp
      (hu_lub.1 (Set.mem_insert 1 {2})))
    have h2 := heq_of_ne 2 (by decide) ((specializationPreorder_le d hd 2 u).mp
      (hu_lub.1 (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))))
    exact (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)
  exact ⟨d, ⟨⟨0, 1, by decide⟩⟩, hd, hsep, htens, hnc⟩

end Witnesses

end LawvereMetric
