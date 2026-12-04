module

public import PaperLib.Topology.ApproachSpace.Metric
public import PaperLib.Topology.LawvereMetric.Scott
public import Mathlib.Topology.Sober

/-!
# Sobriety of Approach Spaces

This module develops sobriety for approach spaces via irreducible lower regular functions,
establishing four foundational results:

1. Irreducible lower regular functions (`Topology.ApproachSpace.IsIrreducibleLowerRegular`),
   closure under constant shifts, irreducibility of singleton approach distances
   `y ↦ δ.appDist y {x}`, the sobriety typeclass `Topology.ApproachSpace.IsSoberApproachSpace`,
   and separation of the specialization Lawvere metric `Topology.ApproachSpace.specMetric` on any
   sober approach space.
2. The shifted-point characterization
   `Topology.ApproachSpace.isSoberApproachSpace_iff_forall_ne_top` (and its non-vacuous weight
   counterpart `Topology.ApproachSpace.isSoberApproachSpace_iff_forall_not_isVacuousWeight`),
   identifying non-top irreducible lower regular functions on a sober approach space with unique
   pairs `(x, s) : X × ℝ≥0` via `y ↦ (s : ℝ≥0∞) + δ.appDist y {x}`.
3. The topological sobriety equivalence `Topology.ApproachSpace.isSoberApproachSpace_omega_iff`:
   for any topological space `X`, `Topology.ApproachSpace.omega X` is a sober approach space if
   and only if `X` is sober (`QuasiSober X ∧ T0Space X`).
4. The metric approach sobriety equivalence
   `Topology.ApproachSpace.isSoberApproachSpace_ofLawvereMetric_iff`: for any Lawvere metric space
   `(X, d)`, `Topology.ApproachSpace.ofLawvereMetric d hd` is a sober approach space if and only
   if `(X, d)` is Smyth complete (`LawvereMetric.IsSmythComplete d`).

Concrete positive and negative witnesses include sobriety of Lowen's Sierpiński space
`Topology.ApproachSpace.sierpinski`, `Topology.ApproachSpace.omega ℝ`, and
`ofLawvereMetric absRealDist` on `ℝ`, contrasted with non-sobriety of
`ofLawvereMetric lawvereRight` on `ℝ≥0∞` (sharing the same specialization metric as
`sierpinski`), the rational half-open interval `[0, 1) ∩ ℚ`, and the indiscrete topology on
`Bool`.

## Main declarations

- `Topology.ApproachSpace.IsIrreducibleLowerRegular`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_iff`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_top`,
  `Topology.ApproachSpace.IsIrreducibleLowerRegular.add_const`,
  `Topology.ApproachSpace.IsIrreducibleLowerRegular.const_add`,
  `Topology.ApproachSpace.IsIrreducibleLowerRegular.sub_const`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_iff_rhoDist_min`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_iff_fork_max`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_tfae`,
  `Topology.ApproachSpace.isIrreducibleLowerRegular_appDist_singleton`,
  `Topology.ApproachSpace.isInhabitedWeight_appDist_singleton`:
  irreducible lower regular functions, metric/pairing characterizations, and point-distance
  irreducibility.
- `Topology.ApproachSpace.IsSoberApproachSpace`,
  `Topology.ApproachSpace.isSoberApproachSpace_iff`,
  `Topology.ApproachSpace.soberPoint`, `Topology.ApproachSpace.soberPoint_spec`,
  `Topology.ApproachSpace.eq_soberPoint_of_eq`,
  `Topology.ApproachSpace.isSeparated_specMetric_of_isSoberApproachSpace`,
  `Topology.ApproachSpace.eq_iff_appDist_singleton_eq_zero`,
  `Topology.ApproachSpace.isSoberApproachSpace_iff_isSeparated_and_exists`:
  sober approach spaces, canonical representing points, and specialization separation.
- `Topology.ApproachSpace.isSoberApproachSpace_iff_forall_ne_top`,
  `Topology.ApproachSpace.isSoberApproachSpace_iff_forall_not_isVacuousWeight`:
  shifted-point characterization of sober approach spaces over `X × ℝ≥0`.
- `Topology.ApproachSpace.isLowerRegular_omega_constAt_zero`,
  `Topology.ApproachSpace.isSoberApproachSpace_omega_iff`:
  equivalence between sobriety of `omega X` and `QuasiSober X ∧ T0Space X`.
- `Topology.ApproachSpace.isIrreducibleLowerRegular_ofLawvereMetric_iff`,
  `Topology.ApproachSpace.isSoberApproachSpace_ofLawvereMetric_iff`:
  equivalence between sobriety of `ofLawvereMetric d hd` and `LawvereMetric.IsSmythComplete d`.
- `Topology.ApproachSpace.isSoberApproachSpace_sierpinski`,
  `Topology.ApproachSpace.isSoberApproachSpace_omega_real`,
  `Topology.ApproachSpace.isSmythComplete_absRealDist`,
  `Topology.ApproachSpace.isSoberApproachSpace_ofLawvereMetric_absRealDist`,
  `Topology.ApproachSpace.not_isSoberApproachSpace_unitIntervalRat`,
  `Topology.ApproachSpace.not_isSmythComplete_lawvereRight`,
  `Topology.ApproachSpace.not_isSoberApproachSpace_ofLawvereMetric_lawvereRight`,
  `Topology.ApproachSpace.not_isSoberApproachSpace_omega_indiscrete_bool`,
  `Topology.ApproachSpace.not_isIrreducibleLowerRegular_absRealDist_sub_one`:
  concrete sobriety and non-sobriety witnesses across topological, metric, and non-symmetric
  approach spaces.
-/

@[expose] public section

open Set Topology
open scoped ENNReal NNReal

namespace Topology.ApproachSpace

/-! ### 1. Irreducible Lower Regular Functions and Sober Approach Spaces -/

section SoberDefs

/-- A lower regular function $\varphi : X \to [0, \infty]$ on an approach space $(X, \delta)$ is
*irreducible* if whenever $\min(\varphi_1(x), \varphi_2(x)) \le \varphi(x)$ for all $x \in X$ with
$\varphi_1, \varphi_2$ lower regular, either $\varphi_1 \le \varphi$ pointwise or
$\varphi_2 \le \varphi$ pointwise. -/
def IsIrreducibleLowerRegular {X : Type*} (δ : ApproachSpace X) (φ : X → ℝ≥0∞) : Prop :=
  IsLowerRegular δ φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsLowerRegular δ φ₁ → IsLowerRegular δ φ₂ →
    (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x)

lemma isIrreducibleLowerRegular_def {X : Type*} (δ : ApproachSpace X) (φ : X → ℝ≥0∞) :
    IsIrreducibleLowerRegular δ φ =
      (IsLowerRegular δ φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsLowerRegular δ φ₁ → IsLowerRegular δ φ₂ →
        (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x)) := rfl

lemma isIrreducibleLowerRegular_iff {X : Type*} {δ : ApproachSpace X} {φ : X → ℝ≥0∞} :
    IsIrreducibleLowerRegular δ φ ↔
      IsLowerRegular δ φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsLowerRegular δ φ₁ → IsLowerRegular δ φ₂ →
        (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x) := Iff.rfl

/-- Every irreducible lower regular function is lower regular. -/
theorem IsIrreducibleLowerRegular.isLowerRegular {X : Type*} {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsIrreducibleLowerRegular δ φ) : IsLowerRegular δ φ := hφ.1

/-- Elimination rule for `ApproachSpace.IsIrreducibleLowerRegular` on a binary pointwise minimum. -/
theorem IsIrreducibleLowerRegular.le_or_le_of_min_le {X : Type*} {δ : ApproachSpace X}
    {φ φ₁ φ₂ : X → ℝ≥0∞} (hφ : IsIrreducibleLowerRegular δ φ)
    (h₁ : IsLowerRegular δ φ₁) (h₂ : IsLowerRegular δ φ₂)
    (hmin : ∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) :
    (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x) :=
  hφ.2 φ₁ φ₂ h₁ h₂ hmin

/-- The constant $\infty$ function on any approach space is irreducible lower regular. -/
theorem isIrreducibleLowerRegular_top {X : Type*} (δ : ApproachSpace X) :
    IsIrreducibleLowerRegular δ (fun _ : X ↦ (⊤ : ℝ≥0∞)) :=
  ⟨isLowerRegular_top δ, fun _ _ _ _ _ ↦ Or.inl fun _ ↦ le_top⟩

/-- Adding a constant $r \in [0, \infty]$ on the right preserves irreducible lower regularity. -/
theorem IsIrreducibleLowerRegular.add_const {X : Type*} {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsIrreducibleLowerRegular δ φ) (r : ℝ≥0∞) :
    IsIrreducibleLowerRegular δ (fun x ↦ φ x + r) := by
  by_cases hr : r = ⊤
  · subst hr
    simpa only [add_top] using isIrreducibleLowerRegular_top δ
  · refine ⟨hφ.isLowerRegular.add_const r, fun φ₁ φ₂ h₁ h₂ hmin ↦ ?_⟩
    have hmin_sub : ∀ x : X, min (φ₁ x - r) (φ₂ x - r) ≤ φ x := fun x ↦ by
      have hsub : min (φ₁ x - r) (φ₂ x - r) = min (φ₁ x) (φ₂ x) - r := by
        rcases le_total (φ₁ x) (φ₂ x) with hle | hle
        · rw [min_eq_left hle, min_eq_left (tsub_le_tsub_right hle r)]
        · rw [min_eq_right hle, min_eq_right (tsub_le_tsub_right hle r)]
      rw [hsub]
      exact (tsub_le_tsub_right (hmin x) r).trans_eq (ENNReal.add_sub_cancel_right hr)
    rcases hφ.le_or_le_of_min_le (h₁.sub_const r) (h₂.sub_const r) hmin_sub with hle₁ | hle₂
    · exact Or.inl fun x ↦ tsub_le_iff_right.mp (hle₁ x)
    · exact Or.inr fun x ↦ tsub_le_iff_right.mp (hle₂ x)

/-- Adding a constant $r \in [0, \infty]$ on the left preserves irreducible lower regularity. -/
theorem IsIrreducibleLowerRegular.const_add {X : Type*} {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsIrreducibleLowerRegular δ φ) (r : ℝ≥0∞) :
    IsIrreducibleLowerRegular δ (fun x ↦ r + φ x) := by
  simpa only [add_comm r] using hφ.add_const r

/-- Subtracting a finite constant $r \neq \infty$ bounded above by $\varphi$ pointwise preserves
irreducible lower regularity. -/
theorem IsIrreducibleLowerRegular.sub_const {X : Type*} {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsIrreducibleLowerRegular δ φ) {r : ℝ≥0∞} (hr : r ≠ ⊤) (hle : ∀ x : X, r ≤ φ x) :
    IsIrreducibleLowerRegular δ (fun x ↦ φ x - r) := by
  refine ⟨hφ.isLowerRegular.sub_const r, fun φ₁ φ₂ h₁ h₂ hmin ↦ ?_⟩
  have hmin_add : ∀ x : X, min (φ₁ x + r) (φ₂ x + r) ≤ φ x := fun x ↦ by
    have hadd : min (φ₁ x + r) (φ₂ x + r) = min (φ₁ x) (φ₂ x) + r := by
      rcases le_total (φ₁ x) (φ₂ x) with h | h
      · rw [min_eq_left h, min_eq_left (add_le_add_left h r)]
      · rw [min_eq_right h, min_eq_right (add_le_add_left h r)]
    rw [hadd]
    exact (add_le_add_left (hmin x) r).trans_eq (tsub_add_cancel_of_le (hle x))
  rcases hφ.le_or_le_of_min_le (h₁.add_const r) (h₂.add_const r) hmin_add with hle₁ | hle₂
  · exact Or.inl fun x ↦ ENNReal.le_sub_of_add_le_right hr (hle₁ x)
  · exact Or.inr fun x ↦ ENNReal.le_sub_of_add_le_right hr (hle₂ x)

/-- Metric characterization of irreducible lower regular functions: a lower regular function
$\varphi \in \mathfrak{L}(X)$ is irreducible if and only if
$\rho_X(\varphi, \min\{\varphi_1, \varphi_2\}) =
\min\{\rho_X(\varphi, \varphi_1), \rho_X(\varphi, \varphi_2)\}$
for all $\varphi_1, \varphi_2 \in \mathfrak{L}(X)$. -/
theorem isIrreducibleLowerRegular_iff_rhoDist_min {X : Type*} {δ : ApproachSpace X}
    {φ : X → ℝ≥0∞} (hφ : IsLowerRegular δ φ) :
    IsIrreducibleLowerRegular δ φ ↔
      ∀ φ₁ φ₂ : X → ℝ≥0∞, IsLowerRegular δ φ₁ → IsLowerRegular δ φ₂ →
        LawvereMetric.rhoDist X φ (fun x ↦ min (φ₁ x) (φ₂ x)) =
          min (LawvereMetric.rhoDist X φ φ₁) (LawvereMetric.rhoDist X φ φ₂) := by
  constructor
  · intro hirr φ₁ φ₂ h₁ h₂
    refine le_antisymm ?_ ?_
    · refine le_min
        (LawvereMetric.rhoDist_le_iff.mpr fun x ↦
          (tsub_le_tsub_right (min_le_left _ _) (φ x)).trans
            (LawvereMetric.sub_le_rhoDist φ φ₁ x))
        (LawvereMetric.rhoDist_le_iff.mpr fun x ↦
          (tsub_le_tsub_right (min_le_right _ _) (φ x)).trans
            (LawvereMetric.sub_le_rhoDist φ φ₂ x))
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨r, hr₁, hr₂⟩ := exists_between hlt
      lift r to ℝ≥0 using (hr₂.trans_le le_top).ne
      have hmin_le : ∀ x : X, min (φ₁ x - (r : ℝ≥0∞)) (φ₂ x - (r : ℝ≥0∞)) ≤ φ x := by
        intro x
        have hsub : min (φ₁ x - (r : ℝ≥0∞)) (φ₂ x - (r : ℝ≥0∞)) =
            min (φ₁ x) (φ₂ x) - (r : ℝ≥0∞) := by
          rcases le_total (φ₁ x) (φ₂ x) with h | h
          · rw [min_eq_left h, min_eq_left (tsub_le_tsub_right h _)]
          · rw [min_eq_right h, min_eq_right (tsub_le_tsub_right h _)]
        rw [hsub]
        exact tsub_le_iff_right.mpr
          ((tsub_le_iff_right.mp
            ((LawvereMetric.sub_le_rhoDist φ (fun y ↦ min (φ₁ y) (φ₂ y)) x).trans hr₁.le)).trans_eq
            (add_comm _ _))
      rcases hirr.le_or_le_of_min_le (h₁.sub_const r) (h₂.sub_const r) hmin_le with hle | hle
      · have hrho₁ : LawvereMetric.rhoDist X φ φ₁ ≤ (r : ℝ≥0∞) :=
          LawvereMetric.rhoDist_le_iff.mpr fun x ↦
            tsub_le_iff_right.mpr ((tsub_le_iff_right.mp (hle x)).trans_eq (add_comm _ _))
        exact (hr₂.trans_le (min_le_left _ _)).not_ge hrho₁
      · have hrho₂ : LawvereMetric.rhoDist X φ φ₂ ≤ (r : ℝ≥0∞) :=
          LawvereMetric.rhoDist_le_iff.mpr fun x ↦
            tsub_le_iff_right.mpr ((tsub_le_iff_right.mp (hle x)).trans_eq (add_comm _ _))
        exact (hr₂.trans_le (min_le_right _ _)).not_ge hrho₂
  · intro hmin
    refine ⟨hφ, fun φ₁ φ₂ h₁ h₂ hle ↦ ?_⟩
    have h0 : LawvereMetric.rhoDist X φ (fun x ↦ min (φ₁ x) (φ₂ x)) = 0 :=
      nonpos_iff_eq_zero.mp
        (LawvereMetric.rhoDist_le_iff.mpr fun x ↦ (tsub_eq_zero_of_le (hle x)).le)
    rw [hmin φ₁ φ₂ h₁ h₂, min_eq_iff] at h0
    rcases h0 with ⟨h10, _⟩ | ⟨h20, _⟩
    · exact Or.inl fun x ↦ tsub_eq_zero_iff_le.mp
        (nonpos_iff_eq_zero.mp ((LawvereMetric.sub_le_rhoDist φ φ₁ x).trans_eq h10))
    · exact Or.inr fun x ↦ tsub_eq_zero_iff_le.mp
        (nonpos_iff_eq_zero.mp ((LawvereMetric.sub_le_rhoDist φ φ₂ x).trans_eq h20))

/-- Pairing characterization of irreducible lower regular functions: a lower regular function
$\varphi \in \mathfrak{L}(X)$ is irreducible if and only if
$\varphi \pitchfork \max\{\psi_1, \psi_2\} =
\max\{\varphi \pitchfork \psi_1, \varphi \pitchfork \psi_2\}$
for all upper regular functions $\psi_1, \psi_2 \in \mathfrak{U}(X)$. -/
theorem isIrreducibleLowerRegular_iff_fork_max {X : Type*} {δ : ApproachSpace X}
    {φ : X → ℝ≥0∞} (hφ : IsLowerRegular δ φ) :
    IsIrreducibleLowerRegular δ φ ↔
      ∀ ψ₁ ψ₂ : X → ℝ≥0∞, IsUpperRegular δ ψ₁ → IsUpperRegular δ ψ₂ →
        LawvereMetric.fork φ (fun x ↦ max (ψ₁ x) (ψ₂ x)) =
          max (LawvereMetric.fork φ ψ₁) (LawvereMetric.fork φ ψ₂) := by
  constructor
  · intro hirr ψ₁ ψ₂ hψ₁ hψ₂
    have hmin := (isIrreducibleLowerRegular_iff_rhoDist_min hφ).mp hirr
    refine le_antisymm ?_ (max_le
      (LawvereMetric.fork_mono (fun _ ↦ le_rfl) fun _ ↦ le_max_left _ _)
      (LawvereMetric.fork_mono (fun _ ↦ le_rfl) fun _ ↦ le_max_right _ _))
    by_cases h1 : ψ₁ = fun _ ↦ ⊤
    · subst h1
      have htop : (fun x : X ↦ max (⊤ : ℝ≥0∞) (ψ₂ x)) = fun _ ↦ ⊤ :=
        funext fun _ ↦ max_eq_left le_top
      rw [htop, LawvereMetric.fork_top_right]
      exact le_max_left _ _
    · by_cases h2 : ψ₂ = fun _ ↦ ⊤
      · subst h2
        have htop : (fun x : X ↦ max (ψ₁ x) (⊤ : ℝ≥0∞)) = fun _ ↦ ⊤ :=
          funext fun _ ↦ max_eq_right le_top
        rw [htop, LawvereMetric.fork_top_right]
        exact le_max_right _ _
      · by_cases hφtop : φ = fun _ ↦ ⊤
        · subst hφtop
          simp
        · obtain ⟨b₁, hb₁⟩ := hψ₁.bddAbove_of_ne_top h1
          obtain ⟨b₂, hb₂⟩ := hψ₂.bddAbove_of_ne_top h2
          obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφtop
          change φ x₀ ≠ ⊤ at hx₀
          let t : ℝ≥0 := (φ x₀).toNNReal
          have ht : (t : ℝ≥0∞) = φ x₀ := ENNReal.coe_toNNReal hx₀
          let B : ℝ≥0 := t + max b₁ b₂
          have hψ₁_max : ψ₁ x₀ ≤ ((max b₁ b₂ : ℝ≥0) : ℝ≥0∞) :=
            (hb₁ x₀).trans (ENNReal.coe_le_coe.mpr (le_max_left b₁ b₂))
          have hψ₂_max : ψ₂ x₀ ≤ ((max b₁ b₂ : ℝ≥0) : ℝ≥0∞) :=
            (hb₂ x₀).trans (ENNReal.coe_le_coe.mpr (le_max_right b₁ b₂))
          have hfork_max : LawvereMetric.fork φ (fun x ↦ max (ψ₁ x) (ψ₂ x)) ≤ (B : ℝ≥0∞) :=
            (LawvereMetric.fork_le_add φ _ x₀).trans
              ((add_le_add ht.symm.le (max_le hψ₁_max hψ₂_max)).trans_eq
                (ENNReal.coe_add t (max b₁ b₂)).symm)
          have hfork_1 : LawvereMetric.fork φ ψ₁ ≤ (B : ℝ≥0∞) :=
            (LawvereMetric.fork_le_add φ ψ₁ x₀).trans
              ((add_le_add ht.symm.le hψ₁_max).trans_eq (ENNReal.coe_add t (max b₁ b₂)).symm)
          have hfork_2 : LawvereMetric.fork φ ψ₂ ≤ (B : ℝ≥0∞) :=
            (LawvereMetric.fork_le_add φ ψ₂ x₀).trans
              ((add_le_add ht.symm.le hψ₂_max).trans_eq (ENNReal.coe_add t (max b₁ b₂)).symm)
          let φ₁ : X → ℝ≥0∞ := fun x ↦ (B : ℝ≥0∞) - ψ₁ x
          let φ₂ : X → ℝ≥0∞ := fun x ↦ (B : ℝ≥0∞) - ψ₂ x
          have hφ₁ : IsLowerRegular δ φ₁ := hψ₁.const_sub_isLowerRegular B
          have hφ₂ : IsLowerRegular δ φ₂ := hψ₂.const_sub_isLowerRegular B
          have hmin_sub : (fun x ↦ (B : ℝ≥0∞) - max (ψ₁ x) (ψ₂ x)) =
              fun x ↦ min (φ₁ x) (φ₂ x) := by
            funext x
            rcases le_total (ψ₁ x) (ψ₂ x) with h | h
            · rw [max_eq_right h, min_eq_right (tsub_le_tsub_left h _)]
            · rw [max_eq_left h, min_eq_left (tsub_le_tsub_left h _)]
          have hcomp_max : LawvereMetric.fork φ (fun x ↦ max (ψ₁ x) (ψ₂ x)) =
              (B : ℝ≥0∞) - LawvereMetric.rhoDist X φ (fun x ↦ min (φ₁ x) (φ₂ x)) := by
            rw [LawvereMetric.fork_eq_sub_rhoDist B hfork_max, hmin_sub]
          have hcomp_1 : LawvereMetric.fork φ ψ₁ =
              (B : ℝ≥0∞) - LawvereMetric.rhoDist X φ φ₁ :=
            LawvereMetric.fork_eq_sub_rhoDist B hfork_1
          have hcomp_2 : LawvereMetric.fork φ ψ₂ =
              (B : ℝ≥0∞) - LawvereMetric.rhoDist X φ φ₂ :=
            LawvereMetric.fork_eq_sub_rhoDist B hfork_2
          rw [hcomp_max, hmin φ₁ φ₂ hφ₁ hφ₂, hcomp_1, hcomp_2]
          rcases le_total (LawvereMetric.rhoDist X φ φ₁) (LawvereMetric.rhoDist X φ φ₂) with
            h | h
          · rw [min_eq_left h, max_eq_left (tsub_le_tsub_left h _)]
          · rw [min_eq_right h, max_eq_right (tsub_le_tsub_left h _)]
  · intro hmax
    refine ⟨hφ, fun φ₁ φ₂ h₁ h₂ hle ↦ ?_⟩
    by_contra hcontra
    push Not at hcontra
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hcontra
    have hx₁_ne : φ x₁ ≠ ⊤ := (hx₁.trans_le le_top).ne
    have hx₂_ne : φ x₂ ≠ ⊤ := (hx₂.trans_le le_top).ne
    let b : ℝ≥0 := max (φ x₁).toNNReal (φ x₂).toNNReal + 1
    have hφx₁_lt : φ x₁ < (b : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hx₁_ne]
      exact ENNReal.coe_lt_coe.mpr ((le_max_left _ _).trans_lt (lt_add_one _))
    have hφx₂_lt : φ x₂ < (b : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hx₂_ne]
      exact ENNReal.coe_lt_coe.mpr ((le_max_right _ _).trans_lt (lt_add_one _))
    let ψ₁ : X → ℝ≥0∞ := fun x ↦ (b : ℝ≥0∞) - φ₁ x
    let ψ₂ : X → ℝ≥0∞ := fun x ↦ (b : ℝ≥0∞) - φ₂ x
    have hψ₁ : IsUpperRegular δ ψ₁ := h₁.const_sub_isUpperRegular ENNReal.coe_ne_top
    have hψ₂ : IsUpperRegular δ ψ₂ := h₂.const_sub_isUpperRegular ENNReal.coe_ne_top
    have hfork_ge : (b : ℝ≥0∞) ≤ LawvereMetric.fork φ (fun x ↦ max (ψ₁ x) (ψ₂ x)) := by
      refine LawvereMetric.le_fork_iff.mpr fun x ↦ ?_
      have hmax_sub : max (ψ₁ x) (ψ₂ x) = (b : ℝ≥0∞) - min (φ₁ x) (φ₂ x) := by
        rcases le_total (φ₁ x) (φ₂ x) with h | h
        · rw [min_eq_left h, max_eq_left (tsub_le_tsub_left h _)]
        · rw [min_eq_right h, max_eq_right (tsub_le_tsub_left h _)]
      rw [hmax_sub]
      exact le_add_tsub.trans (add_le_add (hle x) le_rfl)
    rw [hmax ψ₁ ψ₂ hψ₁ hψ₂, le_max_iff] at hfork_ge
    have hcontra_pt : ∀ (x : X) (g : X → ℝ≥0∞),
        φ x < g x → φ x < (b : ℝ≥0∞) →
        (b : ℝ≥0∞) ≤ LawvereMetric.fork φ (fun y ↦ (b : ℝ≥0∞) - g y) → False := by
      intro x g hxg hxb hfork_g
      have hpt : (b : ℝ≥0∞) ≤ φ x + ((b : ℝ≥0∞) - g x) :=
        hfork_g.trans (LawvereMetric.fork_le_add φ _ x)
      rcases le_or_gt (g x) (b : ℝ≥0∞) with hgb | hbg
      · have hsub_ne : (b : ℝ≥0∞) - g x ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.coe_lt_top).ne
        have hlt_b : φ x + ((b : ℝ≥0∞) - g x) < (b : ℝ≥0∞) :=
          (ENNReal.add_lt_add_right hsub_ne hxg).trans_eq (add_tsub_cancel_of_le hgb)
        exact hlt_b.not_ge hpt
      · rw [tsub_eq_zero_of_le hbg.le, add_zero] at hpt
        exact hxb.not_ge hpt
    rcases hfork_ge with hfork_1 | hfork_2
    · exact hcontra_pt x₁ φ₁ hx₁ hφx₁_lt hfork_1
    · exact hcontra_pt x₂ φ₂ hx₂ hφx₂_lt hfork_2

/-- Three-way `List.TFAE` equivalence for a lower regular function $\varphi \in \mathfrak{L}(X)$
characterizing irreducibility via binary minima under $\rho_X(\varphi, -)$ and binary maxima
under $\varphi \pitchfork (-)$. -/
theorem isIrreducibleLowerRegular_tfae {X : Type*} {δ : ApproachSpace X}
    {φ : X → ℝ≥0∞} (hφ : IsLowerRegular δ φ) :
    List.TFAE
      [IsIrreducibleLowerRegular δ φ,
       ∀ φ₁ φ₂ : X → ℝ≥0∞, IsLowerRegular δ φ₁ → IsLowerRegular δ φ₂ →
         LawvereMetric.rhoDist X φ (fun x ↦ min (φ₁ x) (φ₂ x)) =
           min (LawvereMetric.rhoDist X φ φ₁) (LawvereMetric.rhoDist X φ φ₂),
       ∀ ψ₁ ψ₂ : X → ℝ≥0∞, IsUpperRegular δ ψ₁ → IsUpperRegular δ ψ₂ →
         LawvereMetric.fork φ (fun x ↦ max (ψ₁ x) (ψ₂ x)) =
           max (LawvereMetric.fork φ ψ₁) (LawvereMetric.fork φ ψ₂)] := by
  have h12 := isIrreducibleLowerRegular_iff_rhoDist_min hφ
  have h13 := isIrreducibleLowerRegular_iff_fork_max hφ
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  exacts [Iff.rfl, h12, h13, h12.symm, Iff.rfl, h12.symm.trans h13,
    h13.symm, h13.symm.trans h12, Iff.rfl]

/-- For every point $x \in X$, the singleton approach distance $y \mapsto \delta(y, \{x\})$ is an
irreducible lower regular function. -/
theorem isIrreducibleLowerRegular_appDist_singleton {X : Type*} (δ : ApproachSpace X) (x : X) :
    IsIrreducibleLowerRegular δ (fun y ↦ δ.appDist y {x}) := by
  refine ⟨isLowerRegular_appDist_singleton δ x, fun φ₁ φ₂ h₁ h₂ hmin ↦ ?_⟩
  have hx0 : min (φ₁ x) (φ₂ x) = 0 :=
    nonpos_iff_eq_zero.mp ((hmin x).trans_eq (δ.appDist_singleton x))
  rcases min_eq_iff.mp hx0 with ⟨h10, _⟩ | ⟨h20, _⟩
  · refine Or.inl fun y ↦ ?_
    simpa only [Set.image_singleton, sSup_singleton, h10, add_zero] using
      h₁.le_add_sSup y (Set.singleton_nonempty x)
  · refine Or.inr fun y ↦ ?_
    simpa only [Set.image_singleton, sSup_singleton, h20, add_zero] using
      h₂.le_add_sSup y (Set.singleton_nonempty x)

/-- For every point $x \in X$, $y \mapsto \delta(y, \{x\})$ is an inhabited weight. -/
theorem isInhabitedWeight_appDist_singleton {X : Type*} (δ : ApproachSpace X) (x : X) :
    LawvereMetric.IsInhabitedWeight (fun y ↦ δ.appDist y {x}) := by
  rw [LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
  exact (iInf_le (fun y ↦ δ.appDist y {x}) x).trans_eq (δ.appDist_singleton x)

/-- An approach space $(X, \delta)$ is *sober* if every inhabited irreducible lower regular
function $\varphi : X \to [0, \infty]$ is uniquely represented as $y \mapsto \delta(y, \{x\})$ for
some point $x \in X$. -/
class IsSoberApproachSpace (X : Type*) [δ : ApproachSpace X] : Prop where
  /-- Every inhabited irreducible lower regular function has a unique representing point. -/
  existsUnique_appDist_singleton :
    ∀ ⦃φ : X → ℝ≥0∞⦄, LawvereMetric.IsInhabitedWeight φ →
      IsIrreducibleLowerRegular δ φ → ∃! x : X, φ = fun y ↦ δ.appDist y {x}

lemma isSoberApproachSpace_iff {X : Type*} [δ : ApproachSpace X] :
    IsSoberApproachSpace X ↔
      ∀ ⦃φ : X → ℝ≥0∞⦄, LawvereMetric.IsInhabitedWeight φ →
        IsIrreducibleLowerRegular δ φ → ∃! x : X, φ = fun y ↦ δ.appDist y {x} :=
  ⟨fun h ↦ h.existsUnique_appDist_singleton, fun h ↦ ⟨h⟩⟩

/-- The unique representing point $x \in X$ of an inhabited irreducible lower regular function
$\varphi$ in a sober approach space. -/
noncomputable def soberPoint {X : Type*} [δ : ApproachSpace X] [IsSoberApproachSpace X]
    {φ : X → ℝ≥0∞} (hinh : LawvereMetric.IsInhabitedWeight φ)
    (hirr : IsIrreducibleLowerRegular δ φ) : X :=
  (IsSoberApproachSpace.existsUnique_appDist_singleton hinh hirr).choose

/-- Defining identity for `ApproachSpace.soberPoint`:
$\varphi(y) = \delta(y, \{\mathrm{soberPoint}\,\varphi\})$ for all $y \in X$. -/
theorem soberPoint_spec {X : Type*} [δ : ApproachSpace X] [IsSoberApproachSpace X]
    {φ : X → ℝ≥0∞} (hinh : LawvereMetric.IsInhabitedWeight φ)
    (hirr : IsIrreducibleLowerRegular δ φ) :
    φ = fun y ↦ δ.appDist y {soberPoint hinh hirr} :=
  (IsSoberApproachSpace.existsUnique_appDist_singleton hinh hirr).choose_spec.1

/-- Uniqueness of `ApproachSpace.soberPoint`. -/
theorem eq_soberPoint_of_eq {X : Type*} [δ : ApproachSpace X] [IsSoberApproachSpace X]
    {φ : X → ℝ≥0∞} (hinh : LawvereMetric.IsInhabitedWeight φ)
    (hirr : IsIrreducibleLowerRegular δ φ) {x : X}
    (hx : φ = fun y ↦ δ.appDist y {x}) :
    x = soberPoint hinh hirr :=
  (IsSoberApproachSpace.existsUnique_appDist_singleton hinh hirr).choose_spec.2 x hx

/-- In any sober approach space $(X, \delta)$, the specialization Lawvere metric `specMetric δ` is
separated. -/
theorem isSeparated_specMetric_of_isSoberApproachSpace {X : Type*} [δ : ApproachSpace X]
    [IsSoberApproachSpace X] : LawvereMetric.IsSeparated (specMetric δ) := by
  intro x y hxy hyx
  rw [specMetric_apply] at hxy hyx
  have hfn : (fun z ↦ δ.appDist z {x}) = fun z ↦ δ.appDist z {y} := funext fun z ↦ by
    refine le_antisymm ?_ ?_
    · exact (δ.appDist_singleton_triangle z y x).trans_eq (by rw [hyx, zero_add])
    · exact (δ.appDist_singleton_triangle z x y).trans_eq (by rw [hxy, zero_add])
  have hinh := isInhabitedWeight_appDist_singleton δ x
  have hirr := isIrreducibleLowerRegular_appDist_singleton δ x
  exact (eq_soberPoint_of_eq hinh hirr rfl).trans (eq_soberPoint_of_eq hinh hirr hfn).symm

/-- In a sober approach space $(X, \delta)$, two points are equal if and only if their mutual
singleton distances vanish (`δ.appDist x {y} = 0 ∧ δ.appDist y {x} = 0`). -/
theorem eq_iff_appDist_singleton_eq_zero {X : Type*} [δ : ApproachSpace X]
    [IsSoberApproachSpace X] {x y : X} :
    x = y ↔ δ.appDist x {y} = 0 ∧ δ.appDist y {x} = 0 :=
  ⟨by rintro rfl; exact ⟨δ.appDist_singleton x, δ.appDist_singleton x⟩,
   fun ⟨hxy, hyx⟩ ↦ isSeparated_specMetric_of_isSoberApproachSpace hxy hyx⟩

/-- Separation-plus-existence characterization of `ApproachSpace.IsSoberApproachSpace`: an approach
space is sober if and only if `specMetric δ` is separated and every inhabited irreducible lower
regular function admits a representing point. -/
theorem isSoberApproachSpace_iff_isSeparated_and_exists {X : Type*} [δ : ApproachSpace X] :
    IsSoberApproachSpace X ↔
      LawvereMetric.IsSeparated (specMetric δ) ∧
        ∀ ⦃φ : X → ℝ≥0∞⦄, LawvereMetric.IsInhabitedWeight φ →
          IsIrreducibleLowerRegular δ φ → ∃ x : X, φ = fun y ↦ δ.appDist y {x} := by
  refine ⟨fun h ↦ ⟨@isSeparated_specMetric_of_isSoberApproachSpace X δ h,
      fun φ hinh hirr ↦ let ⟨x, hx, _⟩ := h.existsUnique_appDist_singleton hinh hirr; ⟨x, hx⟩⟩,
    fun ⟨hsep, hex⟩ ↦ ⟨fun φ hinh hirr ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hex hinh hirr
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  have heq : LawvereMetric.yonedaMap (specMetric δ) x' = LawvereMetric.yonedaMap (specMetric δ) x :=
    funext fun y ↦ by
      simpa only [LawvereMetric.yonedaMap_apply, specMetric_apply] using
        (congrFun hx' y).symm.trans (congrFun hx y)
  exact LawvereMetric.yonedaMap_injective (isLawvereMetric_specMetric δ) hsep heq

end SoberDefs

/-! ### 2. Shifted-Point Characterization -/

section ShiftedPointCharacterization

private lemma isInhabitedWeight_sub_iInf {X : Type*} {φ : X → ℝ≥0∞}
    (hne : φ ≠ fun _ ↦ ⊤) :
    LawvereMetric.IsInhabitedWeight (fun y ↦ φ y - ⨅ z : X, φ z) := by
  have hex : ∃ z₀ : X, φ z₀ ≠ ⊤ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨z₀, hz₀⟩ := hex
  let s : ℝ≥0∞ := ⨅ z : X, φ z
  have hs_top : s ≠ ⊤ := ((iInf_le φ z₀).trans_lt (lt_top_iff_ne_top.mpr hz₀)).ne
  rw [LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hlt : s < s + (ε : ℝ≥0∞) := ENNReal.lt_add_right hs_top (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
  exact (iInf_le (fun w ↦ φ w - s) y).trans
    ((tsub_le_tsub_right hy.le s).trans_eq (ENNReal.add_sub_cancel_left hs_top))

/-- **Shifted-Point Characterization of Sober Approach Spaces**: an approach space $(X, \delta)$ is
sober if and only if every lower regular irreducible function $\varphi \neq \infty_X$ is uniquely
represented as $y \mapsto s + \delta(y, \{x\})$ for a pair $(x, s) \in X \times \mathbb{R}_{\ge 0}$.
-/
theorem isSoberApproachSpace_iff_forall_ne_top {X : Type*} [δ : ApproachSpace X] :
    IsSoberApproachSpace X ↔
      ∀ ⦃φ : X → ℝ≥0∞⦄, φ ≠ (fun _ ↦ ⊤) → IsIrreducibleLowerRegular δ φ →
        ∃! p : X × ℝ≥0, φ = fun y ↦ (p.2 : ℝ≥0∞) + δ.appDist y {p.1} := by
  constructor
  · intro hsob φ hne hirr
    have hex : ∃ z₀ : X, φ z₀ ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨z₀, hz₀⟩ := hex
    let s : ℝ≥0∞ := ⨅ z : X, φ z
    have hs_top : s ≠ ⊤ := ((iInf_le φ z₀).trans_lt (lt_top_iff_ne_top.mpr hz₀)).ne
    let s₀ : ℝ≥0 := s.toNNReal
    have hs₀ : (s₀ : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs_top
    have hs_le : ∀ y : X, (s₀ : ℝ≥0∞) ≤ φ y := fun y ↦ hs₀.trans_le (iInf_le φ y)
    let ψ : X → ℝ≥0∞ := fun y ↦ φ y - (s₀ : ℝ≥0∞)
    have hψ_inh : LawvereMetric.IsInhabitedWeight ψ := by
      simpa only [ψ, hs₀] using isInhabitedWeight_sub_iInf hne
    have hψ_irr : IsIrreducibleLowerRegular δ ψ :=
      hirr.sub_const ENNReal.coe_ne_top hs_le
    obtain ⟨x₀, hx₀, hx₀_uniq⟩ := hsob.existsUnique_appDist_singleton hψ_inh hψ_irr
    refine ⟨(x₀, s₀), funext fun y ↦ ?_, ?_⟩
    · have hval := congrFun hx₀ y
      dsimp only [ψ] at hval
      rw [← hval, add_comm, tsub_add_cancel_of_le (hs_le y)]
    · rintro ⟨x', r'⟩ hφ'
      have hr'_eq : (r' : ℝ≥0∞) = s := by
        refine le_antisymm (le_iInf fun y ↦ ?_) ?_
        · rw [congrFun hφ' y]
          exact le_self_add
        · refine (iInf_le φ x').trans_eq ?_
          rw [congrFun hφ' x', δ.appDist_singleton x', add_zero]
      have hrs₀ : r' = s₀ := ENNReal.coe_inj.mp (hr'_eq.trans hs₀.symm)
      subst hrs₀
      have hψ' : ψ = fun y ↦ δ.appDist y {x'} := funext fun y ↦ by
        dsimp only [ψ]
        rw [congrFun hφ' y, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
      exact Prod.ext (hx₀_uniq x' hψ') rfl
  · refine fun hshift ↦ ⟨fun φ hinh hirr ↦ ?_⟩
    have hne : φ ≠ fun _ ↦ ⊤ := fun htop ↦
      (LawvereMetric.isVacuousWeight_iff_eq_top.mpr htop).not_isInhabitedWeight hinh
    obtain ⟨⟨x₀, s₀⟩, hφ₀, huniq⟩ := hshift hne hirr
    have hs₀_zero : s₀ = 0 := by
      have hinf0 : (⨅ y : X, φ y) = 0 :=
        LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero.mp hinh
      have hle0 : (s₀ : ℝ≥0∞) ≤ 0 := by
        rw [← hinf0]
        have : Nonempty X := ⟨x₀⟩
        exact le_iInf fun y ↦ by rw [congrFun hφ₀ y]; exact le_self_add
      exact ENNReal.coe_eq_zero.mp (nonpos_iff_eq_zero.mp hle0)
    subst hs₀_zero
    have hx₀ : φ = fun y ↦ δ.appDist y {x₀} := by
      simpa only [ENNReal.coe_zero, zero_add] using hφ₀
    refine ⟨x₀, hx₀, fun x' hx' ↦ ?_⟩
    have hp' : φ = fun y ↦ ((0 : ℝ≥0) : ℝ≥0∞) + δ.appDist y {x'} := by
      simpa only [ENNReal.coe_zero, zero_add] using hx'
    exact congrArg Prod.fst (huniq (x', 0) hp')

/-- Non-vacuous weight formulation of `ApproachSpace.isSoberApproachSpace_iff_forall_ne_top`. -/
theorem isSoberApproachSpace_iff_forall_not_isVacuousWeight {X : Type*} [δ : ApproachSpace X] :
    IsSoberApproachSpace X ↔
      ∀ ⦃φ : X → ℝ≥0∞⦄, ¬ LawvereMetric.IsVacuousWeight φ → IsIrreducibleLowerRegular δ φ →
        ∃! p : X × ℝ≥0, φ = fun y ↦ (p.2 : ℝ≥0∞) + δ.appDist y {p.1} := by
  simp only [isSoberApproachSpace_iff_forall_ne_top, LawvereMetric.isVacuousWeight_iff_eq_top]

end ShiftedPointCharacterization

/-! ### 3. Topological Sobriety Equivalence -/

section TopologicalSobriety

/-- On `omega X`, the `{0, ⊤}`-valued indicator `LawvereMetric.constAt 0 F` of any closed set `F`
is lower regular. -/
theorem isLowerRegular_omega_constAt_zero {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) : IsLowerRegular (omega X) (LawvereMetric.constAt 0 F) := by
  rw [isLowerRegular_omega_iff, lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  by_cases hr : r = ⊤
  · subst hr
    have huniv : LawvereMetric.constAt 0 F ⁻¹' Set.Iic ⊤ = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (le_top : LawvereMetric.constAt 0 F x ≤ ⊤)
    rw [huniv]
    exact isClosed_univ
  · have heq : LawvereMetric.constAt 0 F ⁻¹' Set.Iic r = F := by
      ext x
      by_cases hx : x ∈ F
      · simp [hx]
      · simp [hx, hr]
    rw [heq]
    exact hF

private lemma omega_appDist_singleton_eq_constAt {X : Type*} [TopologicalSpace X] (x : X) :
    (fun y ↦ (omega X).appDist y {x}) = LawvereMetric.constAt 0 (closure ({x} : Set X)) := by
  funext y
  by_cases hy : y ∈ closure ({x} : Set X)
  · rw [omega_appDist_of_mem hy, LawvereMetric.constAt_of_mem hy]
  · rw [omega_appDist_of_notMem hy, LawvereMetric.constAt_of_notMem hy]

private lemma constAt_zero_eq_iff {X : Type*} {S₁ S₂ : Set X} :
    LawvereMetric.constAt 0 S₁ = LawvereMetric.constAt 0 S₂ ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ Set.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  have hx := congrFun h x
  by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂
  · simp [h1, h2]
  · simp [h1, h2] at hx
  · simp [h1, h2] at hx
  · simp [h1, h2]

private lemma eq_zero_or_eq_top_of_omega_irreducible {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ≥0∞} (hinh : LawvereMetric.IsInhabitedWeight φ)
    (hirr : IsIrreducibleLowerRegular (omega X) φ) (x₀ : X) :
    φ x₀ = 0 ∨ φ x₀ = ⊤ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hne0, hnetop⟩ := hnot
  obtain ⟨r, hr0, hrx₀⟩ := exists_between (pos_iff_ne_zero.mpr hne0)
  have hlsc : LowerSemicontinuous φ := isLowerRegular_omega_iff.mp hirr.isLowerRegular
  let F : Set X := φ ⁻¹' Set.Iic r
  have hF : IsClosed F := hlsc.isClosed_preimage r
  have h₁ : IsLowerRegular (omega X) (LawvereMetric.constAt 0 F) :=
    isLowerRegular_omega_constAt_zero hF
  have h₂ : IsLowerRegular (omega X) (fun _ : X ↦ r) := isLowerRegular_const (omega X) r
  have hmin : ∀ x : X, min (LawvereMetric.constAt 0 F x) r ≤ φ x := fun x ↦ by
    by_cases hx : x ∈ F
    · rw [LawvereMetric.constAt_of_mem hx, min_eq_left zero_le]
      exact zero_le
    · have hgt : r < φ x := lt_of_not_ge hx
      exact (min_le_right _ _).trans hgt.le
  rcases hirr.le_or_le_of_min_le h₁ h₂ hmin with hle₁ | hle₂
  · have hx₀F : x₀ ∉ F := not_le_of_gt hrx₀
    have htop : (⊤ : ℝ≥0∞) ≤ φ x₀ := by
      simpa only [LawvereMetric.constAt_of_notMem hx₀F] using hle₁ x₀
    exact hnetop (top_le_iff.mp htop)
  · have hinf0 : (⨅ x : X, φ x) = 0 :=
      LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero.mp hinh
    have hlt : (⨅ x : X, φ x) < r := by rw [hinf0]; exact hr0
    obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp hlt
    exact hx₁.not_ge (hle₂ x₁)

private lemma isIrreducible_zeroSet_of_omega_irreducible {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ≥0∞} (hinh : LawvereMetric.IsInhabitedWeight φ)
    (hirr : IsIrreducibleLowerRegular (omega X) φ) :
    IsIrreducible (φ ⁻¹' Set.Iic 0) ∧ IsClosed (φ ⁻¹' Set.Iic 0) ∧
      φ = LawvereMetric.constAt 0 (φ ⁻¹' Set.Iic 0) := by
  let S : Set X := φ ⁻¹' Set.Iic 0
  have hlsc : LowerSemicontinuous φ := isLowerRegular_omega_iff.mp hirr.isLowerRegular
  have hS_closed : IsClosed S := hlsc.isClosed_preimage 0
  have hφ_eq : φ = LawvereMetric.constAt 0 S := funext fun x ↦ by
    rcases eq_zero_or_eq_top_of_omega_irreducible hinh hirr x with hx0 | hxtop
    · have hxS : x ∈ S := hx0.le
      rw [hx0, LawvereMetric.constAt_of_mem hxS]
    · have hxS : x ∉ S := by
        change ¬ φ x ≤ 0
        rw [hxtop]
        exact not_le_of_gt ENNReal.zero_lt_top
      rw [hxtop, LawvereMetric.constAt_of_notMem hxS]
  have hS_ne : S.Nonempty := by
    have hinf0 : (⨅ x : X, φ x) = 0 :=
      LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero.mp hinh
    have hlt : (⨅ x : X, φ x) < 1 := by rw [hinf0]; exact zero_lt_one
    obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp hlt
    refine ⟨x₁, ?_⟩
    rcases eq_zero_or_eq_top_of_omega_irreducible hinh hirr x₁ with hx0 | hxtop
    · exact hx0.le
    · rw [hxtop] at hx₁
      exact (not_lt_of_ge le_top hx₁).elim
  have hS_pre : IsPreirreducible S := by
    intro U V hU hV ⟨x₁, hx₁S, hx₁U⟩ ⟨x₂, hx₂S, hx₂V⟩
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have h₁ : IsLowerRegular (omega X) (LawvereMetric.constAt 0 Uᶜ) :=
      isLowerRegular_omega_constAt_zero hU.isClosed_compl
    have h₂ : IsLowerRegular (omega X) (LawvereMetric.constAt 0 Vᶜ) :=
      isLowerRegular_omega_constAt_zero hV.isClosed_compl
    have hmin : ∀ x : X,
        min (LawvereMetric.constAt 0 Uᶜ x) (LawvereMetric.constAt 0 Vᶜ x) ≤ φ x := fun x ↦ by
      rw [hφ_eq]
      by_cases hxS : x ∈ S
      · by_cases hxU : x ∈ U
        · have hxVc : x ∈ Vᶜ := fun hxV ↦ by
            have hmem : x ∈ S ∩ (U ∩ V) := ⟨hxS, hxU, hxV⟩
            rw [hdisj] at hmem
            exact hmem
          rw [LawvereMetric.constAt_of_mem hxVc, min_eq_right zero_le,
            LawvereMetric.constAt_of_mem hxS]
        · rw [LawvereMetric.constAt_of_mem hxU, min_eq_left zero_le,
            LawvereMetric.constAt_of_mem hxS]
      · rw [LawvereMetric.constAt_of_notMem hxS]
        exact le_top
    rcases hirr.le_or_le_of_min_le h₁ h₂ hmin with hle₁ | hle₂
    · have h1 := hle₁ x₁
      rw [hφ_eq, LawvereMetric.constAt_of_notMem (not_not.mpr hx₁U),
        LawvereMetric.constAt_of_mem hx₁S] at h1
      exact ENNReal.zero_ne_top (top_le_iff.mp h1)
    · have h2 := hle₂ x₂
      rw [hφ_eq, LawvereMetric.constAt_of_notMem (not_not.mpr hx₂V),
        LawvereMetric.constAt_of_mem hx₂S] at h2
      exact ENNReal.zero_ne_top (top_le_iff.mp h2)
  exact ⟨⟨hS_ne, hS_pre⟩, hS_closed, hφ_eq⟩

private lemma isIrreducibleLowerRegular_omega_constAt_zero {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS_irr : IsIrreducible S) (hS_closed : IsClosed S) :
    IsIrreducibleLowerRegular (omega X) (LawvereMetric.constAt 0 S) := by
  refine ⟨isLowerRegular_omega_constAt_zero hS_closed, fun φ₁ φ₂ h₁ h₂ hmin ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hnot
  have hx₁S : x₁ ∈ S := by
    by_contra hx₁n
    rw [LawvereMetric.constAt_of_notMem hx₁n] at hx₁
    exact not_lt_of_ge le_top hx₁
  have hx₂S : x₂ ∈ S := by
    by_contra hx₂n
    rw [LawvereMetric.constAt_of_notMem hx₂n] at hx₂
    exact not_lt_of_ge le_top hx₂
  rw [LawvereMetric.constAt_of_mem hx₁S] at hx₁
  rw [LawvereMetric.constAt_of_mem hx₂S] at hx₂
  obtain ⟨r, hr0, hrm⟩ := exists_between (lt_min hx₁ hx₂)
  have hlsc₁ : LowerSemicontinuous φ₁ := isLowerRegular_omega_iff.mp h₁
  have hlsc₂ : LowerSemicontinuous φ₂ := isLowerRegular_omega_iff.mp h₂
  let U₁ : Set X := φ₁ ⁻¹' Set.Ioi r
  let U₂ : Set X := φ₂ ⁻¹' Set.Ioi r
  have hU₁ : IsOpen U₁ := hlsc₁.isOpen_preimage r
  have hU₂ : IsOpen U₂ := hlsc₂.isOpen_preimage r
  have hSU₁ : (S ∩ U₁).Nonempty := ⟨x₁, hx₁S, hrm.trans_le (min_le_left _ _)⟩
  have hSU₂ : (S ∩ U₂).Nonempty := ⟨x₂, hx₂S, hrm.trans_le (min_le_right _ _)⟩
  obtain ⟨z, hzS, hzU₁, hzU₂⟩ := hS_irr.isPreirreducible U₁ U₂ hU₁ hU₂ hSU₁ hSU₂
  have hz_min : r < min (φ₁ z) (φ₂ z) := lt_min hzU₁ hzU₂
  have hz_le : min (φ₁ z) (φ₂ z) ≤ 0 := by
    simpa only [LawvereMetric.constAt_of_mem hzS] using hmin z
  exact (hr0.trans hz_min).not_ge hz_le

/-- For any topological space $X$, the topologically generated approach space `omega X` is sober
if and only if $X$ is sober (`QuasiSober X ∧ T0Space X`). -/
theorem isSoberApproachSpace_omega_iff {X : Type*} [TopologicalSpace X] :
    @IsSoberApproachSpace X (omega X) ↔ QuasiSober X ∧ T0Space X := by
  constructor
  · intro hsob
    have ht0 : T0Space X :=
      ⟨fun x y hxy ↦ by
        have hy_mem : y ∈ closure ({x} : Set X) := specializes_iff_mem_closure.mp hxy.specializes
        have hx_mem : x ∈ closure ({y} : Set X) :=
          specializes_iff_mem_closure.mp hxy.symm.specializes
        exact @isSeparated_specMetric_of_isSoberApproachSpace X (omega X) hsob x y
          (by rw [specMetric_apply, omega_appDist_of_mem hx_mem])
          (by rw [specMetric_apply, omega_appDist_of_mem hy_mem])⟩
    have hqs : QuasiSober X :=
      ⟨fun {S} hS_irr hS_closed ↦ by
        obtain ⟨x₀, hx₀S⟩ := hS_irr.nonempty
        have hinh : LawvereMetric.IsInhabitedWeight (LawvereMetric.constAt 0 S) := by
          rw [LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
          exact (iInf_le (LawvereMetric.constAt 0 S) x₀).trans_eq
            (LawvereMetric.constAt_of_mem hx₀S)
        have hirr := isIrreducibleLowerRegular_omega_constAt_zero hS_irr hS_closed
        obtain ⟨x, hx, _⟩ :=
          @IsSoberApproachSpace.existsUnique_appDist_singleton X (omega X) hsob _ hinh hirr
        rw [omega_appDist_singleton_eq_constAt, constAt_zero_eq_iff] at hx
        exact ⟨x, hx.symm⟩⟩
    exact ⟨hqs, ht0⟩
  · rintro ⟨hqs, ht0⟩
    refine (@isSoberApproachSpace_iff X (omega X)).mpr fun φ hinh hirr ↦ ?_
    obtain ⟨hS_irr, hS_closed, hφ_eq⟩ := isIrreducible_zeroSet_of_omega_irreducible hinh hirr
    obtain ⟨x, hx⟩ := @QuasiSober.sober X _ hqs _ hS_irr hS_closed
    refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
    · dsimp only
      rw [hφ_eq, omega_appDist_singleton_eq_constAt, hx.def]
    · dsimp only at hx'
      rw [hφ_eq, omega_appDist_singleton_eq_constAt, constAt_zero_eq_iff] at hx'
      have hx'_gen : IsGenericPoint x' (φ ⁻¹' Set.Iic 0) := hx'.symm
      exact @IsGenericPoint.eq X _ _ _ _ ht0 hx'_gen hx

end TopologicalSobriety

/-! ### 4. Metric Approach Sobriety Equivalence -/

section MetricSobriety

/-- A function $\varphi : X \to [0, \infty]$ is an irreducible lower regular function on
`ofLawvereMetric d hd` if and only if it is an irreducible weight of $(X, d)$. -/
theorem isIrreducibleLowerRegular_ofLawvereMetric_iff {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : LawvereMetric.IsLawvereMetric d) {φ : X → ℝ≥0∞} :
    IsIrreducibleLowerRegular (ofLawvereMetric d hd) φ ↔ LawvereMetric.IsIrreducibleWeight d φ := by
  simp only [isIrreducibleLowerRegular_iff, LawvereMetric.isIrreducibleWeight_iff,
    isLowerRegular_ofLawvereMetric_iff hd]

/-- For any Lawvere metric $d$ on $X$, the metric approach space `ofLawvereMetric d hd` is sober
if and only if $(X, d)$ is Smyth complete (`LawvereMetric.IsSmythComplete d`). -/
theorem isSoberApproachSpace_ofLawvereMetric_iff {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : LawvereMetric.IsLawvereMetric d) :
    @IsSoberApproachSpace X (ofLawvereMetric d hd) ↔ LawvereMetric.IsSmythComplete d := by
  rw [← LawvereMetric.isSmythComplete_iff_forall_isWeightIdeal_yonedaMap hd,
    @isSoberApproachSpace_iff_isSeparated_and_exists X (ofLawvereMetric d hd),
    specMetric_ofLawvereMetric d hd]
  refine and_congr_right fun _ ↦ ⟨fun hex φ hφ ↦ ?_, fun hrep φ hinh hirr ↦ ?_⟩
  · obtain ⟨hinh, hirr_w⟩ :=
      (LawvereMetric.isWeightIdeal_iff_isInhabited_and_isIrreducible hd).mp hφ
    obtain ⟨a, ha⟩ := hex hinh ((isIrreducibleLowerRegular_ofLawvereMetric_iff hd).mpr hirr_w)
    refine ⟨a, funext fun y ↦ ?_⟩
    simpa only [ofLawvereMetric_appDist_singleton, LawvereMetric.yonedaMap_apply] using
      congrFun ha y
  · have hirr_w : LawvereMetric.IsIrreducibleWeight d φ :=
      (isIrreducibleLowerRegular_ofLawvereMetric_iff hd).mp hirr
    have hid : LawvereMetric.IsWeightIdeal d φ :=
      (LawvereMetric.isWeightIdeal_iff_isInhabited_and_isIrreducible hd).mpr ⟨hinh, hirr_w⟩
    obtain ⟨a, ha⟩ := hrep φ hid
    refine ⟨a, funext fun y ↦ ?_⟩
    simpa only [ofLawvereMetric_appDist_singleton, LawvereMetric.yonedaMap_apply] using
      congrFun ha y

end MetricSobriety

/-! ### 5. Non-Vacuity and Concrete Separation Witnesses -/

section Witnesses

/-- Lowen's Sierpiński approach space `ApproachSpace.sierpinski` on $\mathbb{R}_{\ge 0}^\infty$ is
a sober approach space. -/
theorem isSoberApproachSpace_sierpinski : @IsSoberApproachSpace ℝ≥0∞ sierpinski := by
  refine (@isSoberApproachSpace_iff_isSeparated_and_exists ℝ≥0∞ sierpinski).mpr ⟨?_, ?_⟩
  · have hspec : specMetric sierpinski = LawvereMetric.lawvereRight :=
      funext fun x ↦ funext fun y ↦ by
        rw [specMetric_apply, sierpinski_appDist_singleton, LawvereMetric.lawvereRight_apply]
    rw [hspec]
    exact LawvereMetric.isSeparated_lawvereRight
  · intro φ hinh hirr
    have hmono : Monotone φ := fun y₁ y₂ hle ↦ by
      have h0 : sierpinski.appDist y₁ {y₂} = 0 := by
        rw [sierpinski_appDist_singleton, tsub_eq_zero_iff_le]
        exact hle
      simpa only [Set.image_singleton, sSup_singleton, h0, zero_add] using
        hirr.isLowerRegular.le_add_sSup y₁ (Set.singleton_nonempty y₂)
    have hφ0 : φ 0 = 0 := by
      have hinf0 : (⨅ y : ℝ≥0∞, φ y) = 0 :=
        LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero.mp hinh
      have hle0 : φ 0 ≤ ⨅ y : ℝ≥0∞, φ y := le_iInf fun y ↦ hmono zero_le
      exact nonpos_iff_eq_zero.mp (hle0.trans_eq hinf0)
    let Z : Set ℝ≥0∞ := { z : ℝ≥0∞ | φ z = 0 }
    have hZ_ne : Z.Nonempty := ⟨0, hφ0⟩
    let x₀ : ℝ≥0∞ := sSup Z
    have hφx₀ : φ x₀ = 0 := by
      have hsZ : sSup (φ '' Z) = 0 := by
        rw [← nonpos_iff_eq_zero]
        exact sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hz.le)
      have hle := hirr.isLowerRegular.le_add_sSup x₀ hZ_ne
      rw [sierpinski_appDist_of_nonempty x₀ hZ_ne, tsub_self, hsZ, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hupper : ∀ y : ℝ≥0∞, φ y ≤ y - x₀ := fun y ↦ by
      simpa only [sierpinski_appDist_singleton, Set.image_singleton, sSup_singleton, hφx₀,
        add_zero] using hirr.isLowerRegular.le_add_sSup y (Set.singleton_nonempty x₀)
    let b : { c : ℝ≥0 // 0 < c } → ℝ≥0∞ := fun c ↦ sSup { z : ℝ≥0∞ | φ z ≤ (c.1 : ℝ≥0∞) }
    have hb_le : ∀ (c : { c : ℝ≥0 // 0 < c }) (y : ℝ≥0∞), y - b c ≤ φ y := fun c ↦ by
      have h₁ : IsLowerRegular sierpinski (fun y ↦ y - b c) := by
        simpa only [sierpinski_appDist_singleton] using
          isLowerRegular_appDist_singleton sierpinski (b c)
      have h₂ : IsLowerRegular sierpinski (fun y ↦ max (c.1 : ℝ≥0∞) (φ y)) :=
        (isLowerRegular_const sierpinski (c.1 : ℝ≥0∞)).max hirr.isLowerRegular
      have hmin : ∀ y : ℝ≥0∞, min (y - b c) (max (c.1 : ℝ≥0∞) (φ y)) ≤ φ y := fun y ↦ by
        rcases le_or_gt (φ y) (c.1 : ℝ≥0∞) with hyc | hcy
        · have hyb : y ≤ b c := le_sSup hyc
          rw [tsub_eq_zero_of_le hyb, min_eq_left zero_le]
          exact zero_le
        · rw [max_eq_right hcy.le]
          exact min_le_right _ _
      rcases hirr.le_or_le_of_min_le h₁ h₂ hmin with hle₁ | hle₂
      · exact hle₁
      · exfalso
        have hc0 := hle₂ x₀
        rw [hφx₀, max_eq_left zero_le] at hc0
        exact (ENNReal.coe_pos.mpr c.2).not_ge hc0
    have hbinf : (⨅ c : { c : ℝ≥0 // 0 < c }, b c) ≤ x₀ := by
      by_contra hnot
      obtain ⟨w, hx₀w, hwb⟩ := exists_between (lt_of_not_ge hnot)
      have hφw : φ w = 0 := by
        rw [← nonpos_iff_eq_zero]
        refine ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
        rw [zero_add]
        have hlt_bc : w < b ⟨c, hc⟩ := hwb.trans_le (iInf_le b ⟨c, hc⟩)
        obtain ⟨z, hzc, hwz⟩ := lt_sSup_iff.mp hlt_bc
        exact (hmono hwz.le).trans hzc
      have hwZ : w ∈ Z := hφw
      exact hx₀w.not_ge (le_sSup hwZ)
    refine ⟨x₀, funext fun y ↦ ?_⟩
    rw [sierpinski_appDist_singleton]
    refine le_antisymm (hupper y) ?_
    have : Nonempty { c : ℝ≥0 // 0 < c } := ⟨⟨1, zero_lt_one⟩⟩
    calc
      y - x₀ ≤ y - ⨅ c : { c : ℝ≥0 // 0 < c }, b c := tsub_le_tsub_left hbinf y
      _ = ⨆ c : { c : ℝ≥0 // 0 < c }, (y - b c) := ENNReal.sub_iInf
      _ ≤ φ y := iSup_le fun c ↦ hb_le c y

/-- `ApproachSpace.omega ℝ` is a sober approach space. -/
theorem isSoberApproachSpace_omega_real : @IsSoberApproachSpace ℝ (omega ℝ) :=
  isSoberApproachSpace_omega_iff.mpr ⟨inferInstance, inferInstance⟩

/-- `(ℝ, absRealDist)` is a Smyth complete Lawvere metric space. -/
theorem isSmythComplete_absRealDist : LawvereMetric.IsSmythComplete absRealDist := by
  refine ⟨isSeparated_absRealDist, fun {I} _ x hx ↦ ?_⟩
  have hdir : IsDirectedOrder I := hx.isDirectedOrder
  have hstep : ∀ n : ℕ, ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k →
      absRealDist (x j) (x k) ≤ ((1 / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
    fun n ↦ hx.exists_le (div_pos one_pos (by positivity))
  choose step hstep_le using hstep
  let idx : ℕ → I := fun n ↦
    Nat.recOn n (step 0) fun m prev ↦ (exists_ge_ge prev (step (m + 1))).choose
  have hidx_prev : ∀ n : ℕ, idx n ≤ idx (n + 1) :=
    fun n ↦ (exists_ge_ge (idx n) (step (n + 1))).choose_spec.1
  have hidx_step : ∀ n : ℕ, step n ≤ idx n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact (exists_ge_ge (idx m) (step (m + 1))).choose_spec.2
  have hidx_mono : Monotone idx := monotone_nat_of_le_succ hidx_prev
  have hreal_le : ∀ (n : ℕ) (j k : I), idx n ≤ j → j ≤ k →
      |x j - x k| ≤ 1 / (n + 1 : ℝ) := fun n j k hij hjk ↦ by
    have h1 := hstep_le n j k ((hidx_step n).trans hij) hjk
    rw [absRealDist_apply, ← ENNReal.ofReal_coe_nnreal] at h1
    have hnn : (((1 / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ)) = 1 / (n + 1 : ℝ) := by
      simp [NNReal.coe_add]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hnn ▸ h1)
  have hcauchy : CauchySeq (fun n : ℕ ↦ x (idx n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN_lt : 1 / (N + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp (hN.trans (by linarith : (N : ℝ) < N + 1))
      linarith
    rcases le_total m n with hmn | hnm
    · have hle := hreal_le m (idx m) (idx n) le_rfl (hidx_mono hmn)
      have hmN : 1 / (m + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      rw [Real.dist_eq]
      exact (hle.trans hmN).trans_lt hN_lt
    · have hle := hreal_le n (idx n) (idx m) le_rfl (hidx_mono hnm)
      have hnN : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      rw [Real.dist_eq, abs_sub_comm]
      exact (hle.trans hnN).trans_lt hN_lt
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, fun ε hε ↦ ?_⟩
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha ((ε : ℝ) / 2) hε2
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ((ε : ℝ) / 2))
  let N := max N₁ N₂
  refine ⟨idx N, fun j hij ↦ ?_⟩
  have h1 : |x (idx N) - x j| < (ε : ℝ) / 2 := by
    refine (hreal_le N (idx N) j le_rfl hij).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have hN₂_lt : (N₂ : ℝ) < N + 1 :=
      (Nat.cast_le.mpr (le_max_right N₁ N₂)).trans_lt (by linarith)
    have hmul := (div_lt_iff₀ hε2).mp (hN₂.trans hN₂_lt)
    linarith
  have h2 : |x (idx N) - a| < (ε : ℝ) / 2 := by
    simpa only [Real.dist_eq] using hN₁ N (le_max_left N₁ N₂)
  have hja : |x j - a| < (ε : ℝ) := by
    calc
      |x j - a| ≤ |x j - x (idx N)| + |x (idx N) - a| := abs_sub_le (x j) (x (idx N)) a
      _ = |x (idx N) - x j| + |x (idx N) - a| := by rw [abs_sub_comm (x j)]
      _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add h1 h2
      _ = (ε : ℝ) := add_halves (ε : ℝ)
  have hja_enn : absRealDist (x j) a < (ε : ℝ≥0∞) := by
    rw [absRealDist_apply, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hε) |>.mpr hja
  exact ⟨hja_enn, by rwa [isSymmetric_absRealDist a (x j)]⟩

/-- The metric approach space `ofLawvereMetric absRealDist isLawvereMetric_absRealDist` on `ℝ` is
sober. -/
theorem isSoberApproachSpace_ofLawvereMetric_absRealDist :
    @IsSoberApproachSpace ℝ (ofLawvereMetric absRealDist isLawvereMetric_absRealDist) :=
  (isSoberApproachSpace_ofLawvereMetric_iff isLawvereMetric_absRealDist).mpr
    isSmythComplete_absRealDist

/-- On `{ q : ℚ // 0 ≤ q ∧ q < 1 }` equipped with `ENNReal.ofReal |(a.1 : ℝ) - b.1|`, the induced
metric approach space is not sober. -/
theorem not_isSoberApproachSpace_unitIntervalRat :
    Nontrivial { q : ℚ // 0 ≤ q ∧ q < 1 } ∧
      ¬ @IsSoberApproachSpace { q : ℚ // 0 ≤ q ∧ q < 1 }
        (ofLawvereMetric
          (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|)
          LawvereMetric.not_isSmythComplete_unitIntervalRat.2.1) := by
  obtain ⟨hnt, hd, _, _, _, hnsc⟩ := LawvereMetric.not_isSmythComplete_unitIntervalRat
  exact ⟨hnt, fun hsob ↦ hnsc ((isSoberApproachSpace_ofLawvereMetric_iff hd).mp hsob)⟩

/-- `(ℝ≥0∞, lawvereRight)` is separated and non-symmetric, yet is not Smyth complete (witnessed by
the forward Cauchy sequence `n ↦ (n : ℝ≥0∞)`). -/
theorem not_isSmythComplete_lawvereRight :
    Nontrivial ℝ≥0∞ ∧
      LawvereMetric.IsSeparated LawvereMetric.lawvereRight ∧
      ¬ LawvereMetric.IsSmythComplete LawvereMetric.lawvereRight := by
  refine ⟨inferInstance, LawvereMetric.isSeparated_lawvereRight, fun hsc ↦ ?_⟩
  let x : ℕ → ℝ≥0∞ := fun n ↦ (n : ℝ≥0∞)
  have hfc : LawvereMetric.IsForwardCauchy LawvereMetric.lawvereRight x := by
    rw [LawvereMetric.isForwardCauchy_iff_forall_pos]
    refine ⟨inferInstance, inferInstance, fun ε _ ↦ ⟨0, fun j k _ hjk ↦ ?_⟩⟩
    have h0 : LawvereMetric.lawvereRight (x j) (x k) = 0 := by
      rw [LawvereMetric.lawvereRight_apply, tsub_eq_zero_iff_le]
      exact Nat.cast_le.mpr hjk
    rw [h0]
    exact zero_le
  obtain ⟨a, ha⟩ := hsc.2 x hfc
  obtain ⟨i₀, hi₀⟩ := ha 1 zero_lt_one
  by_cases ha_top : a = ⊤
  · subst ha_top
    have hlt := (hi₀ i₀ le_rfl).2
    rw [LawvereMetric.lawvereRight_apply, ENNReal.top_sub (ENNReal.natCast_ne_top i₀)] at hlt
    exact not_lt_of_ge le_top hlt
  · lift a to ℝ≥0 using ha_top
    obtain ⟨N, hN⟩ := exists_nat_ge (a + 1)
    let j := max i₀ N
    have hlt := (hi₀ j (le_max_left i₀ N)).1
    have hge : (a : ℝ≥0∞) + 1 ≤ (j : ℝ≥0∞) := by
      have h1 : ((a + 1 : ℝ≥0) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hN
      have h1' : (a : ℝ≥0∞) + 1 ≤ (N : ℝ≥0∞) := by
        simpa only [ENNReal.coe_add, ENNReal.coe_one] using h1
      exact h1'.trans (Nat.cast_le.mpr (le_max_right i₀ N))
    have hsub : (1 : ℝ≥0∞) ≤ LawvereMetric.lawvereRight (x j) (a : ℝ≥0∞) := by
      rw [LawvereMetric.lawvereRight_apply]
      exact ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top (by simpa only [add_comm] using hge)
    exact hlt.not_ge hsub

/-- The metric approach space `ofLawvereMetric lawvereRight` on `ℝ≥0∞` is not sober, separating it
from `ApproachSpace.sierpinski` despite sharing the same specialization metric `lawvereRight`. -/
theorem not_isSoberApproachSpace_ofLawvereMetric_lawvereRight :
    specMetric (ofLawvereMetric LawvereMetric.lawvereRight
        LawvereMetric.isLawvereMetric_lawvereRight) = specMetric sierpinski ∧
      ¬ @IsSoberApproachSpace ℝ≥0∞ (ofLawvereMetric LawvereMetric.lawvereRight
        LawvereMetric.isLawvereMetric_lawvereRight) := by
  refine ⟨?_, fun hsob ↦ not_isSmythComplete_lawvereRight.2.2
    ((isSoberApproachSpace_ofLawvereMetric_iff LawvereMetric.isLawvereMetric_lawvereRight).mp hsob)⟩
  funext x y
  rw [specMetric_ofLawvereMetric, specMetric_apply, sierpinski_appDist_singleton,
    LawvereMetric.lawvereRight_apply]

/-- On `Bool` with the indiscrete topology `⊤`, `omega Bool` is not a sober approach space (since
`Bool` is quasi-sober yet not $T_0$). -/
theorem not_isSoberApproachSpace_omega_indiscrete_bool :
    Nontrivial Bool ∧ ¬ @IsSoberApproachSpace Bool (@omega Bool ⊤) := by
  refine ⟨inferInstance, fun hsob ↦ ?_⟩
  obtain ⟨_, ht0⟩ := (@isSoberApproachSpace_omega_iff Bool ⊤).mp hsob
  have hins : @Inseparable Bool ⊤ false true :=
    (@nhds_top Bool false).trans (@nhds_top Bool true).symm
  exact Bool.false_ne_true (@Inseparable.eq Bool ⊤ ht0 false true hins)

/-- Hypothesis-sharpness witness for `IsIrreducibleLowerRegular.sub_const`: on
`ofLawvereMetric absRealDist`, `x ↦ ENNReal.ofReal |x| - 1` is inhabited and lower regular, yet is
not irreducible because `1` is not bounded above by `x ↦ ENNReal.ofReal |x|`. -/
theorem not_isIrreducibleLowerRegular_absRealDist_sub_one :
    LawvereMetric.IsInhabitedWeight (fun x : ℝ ↦ ENNReal.ofReal |x| - 1) ∧
      IsLowerRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
        (fun x : ℝ ↦ ENNReal.ofReal |x| - 1) ∧
      ¬ IsIrreducibleLowerRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
        (fun x : ℝ ↦ ENNReal.ofReal |x| - 1) := by
  let δR := ofLawvereMetric absRealDist isLawvereMetric_absRealDist
  let ψ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |x| - 1
  have hinh : LawvereMetric.IsInhabitedWeight ψ := by
    rw [LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
    exact (iInf_le ψ 0).trans_eq (by simp [ψ])
  have hlr : IsLowerRegular δR ψ := isLowerRegular_absRealDist_abs.sub_const 1
  refine ⟨hinh, hlr, fun hirr ↦ ?_⟩
  let φ₁ : ℝ → ℝ≥0∞ := fun x ↦ δR.appDist x (Set.Icc (0 : ℝ) 1)
  let φ₂ : ℝ → ℝ≥0∞ := fun x ↦ δR.appDist x (Set.Icc (-1 : ℝ) 0)
  have h₁ : IsLowerRegular δR φ₁ := isLowerRegular_appDist_set δR (Set.Icc 0 1)
  have h₂ : IsLowerRegular δR φ₂ := isLowerRegular_appDist_set δR (Set.Icc (-1) 0)
  have hmin : ∀ x : ℝ, min (φ₁ x) (φ₂ x) ≤ ψ x := fun x ↦ by
    rcases le_total 0 x with hx0 | hx0
    · rcases le_total x 1 with hx1 | hx1
      · have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
        rw [show φ₁ x = 0 from δR.appDist_eq_zero_of_mem hmem, min_eq_left zero_le]
        exact zero_le
      · have hle1 : φ₁ x ≤ δR.appDist x {1} :=
          δR.appDist_le_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
        rw [ofLawvereMetric_appDist_singleton, absRealDist_apply,
          abs_of_nonneg (sub_nonneg.mpr hx1)] at hle1
        have hψ : ψ x = ENNReal.ofReal (x - 1) := by
          simp only [ψ, abs_of_nonneg hx0, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_sub x zero_le_one).symm
        exact (min_le_left _ _).trans (hle1.trans_eq hψ.symm)
    · rcases le_total (-1) x with hxm1 | hxm1
      · have hmem : x ∈ Set.Icc (-1 : ℝ) 0 := ⟨hxm1, hx0⟩
        rw [show φ₂ x = 0 from δR.appDist_eq_zero_of_mem hmem, min_eq_right zero_le]
        exact zero_le
      · have hle2 : φ₂ x ≤ δR.appDist x {-1} :=
          δR.appDist_le_of_mem (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 0)
        rw [ofLawvereMetric_appDist_singleton, absRealDist_apply,
          show x - (-1 : ℝ) = x + 1 by ring,
          abs_of_nonpos (by linarith : x + 1 ≤ 0)] at hle2
        have hψ : ψ x = ENNReal.ofReal (-(x + 1)) := by
          simp only [ψ, abs_of_nonpos hx0, ← ENNReal.ofReal_one]
          rw [← ENNReal.ofReal_sub (-x) zero_le_one, show -x - 1 = -(x + 1) by ring]
        exact (min_le_right _ _).trans (hle2.trans_eq hψ.symm)
  rcases hirr.le_or_le_of_min_le h₁ h₂ hmin with hle₁ | hle₂
  · have hm1 := hle₁ (-1)
    have hψm1 : ψ (-1) = 0 := by simp [ψ]
    have hφ₁m1 : (1 : ℝ≥0∞) ≤ φ₁ (-1) := by
      have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
      change (1 : ℝ≥0∞) ≤ (ofLawvereMetric absRealDist isLawvereMetric_absRealDist).appDist (-1) _
      rw [ofLawvereMetric_appDist_of_nonempty _ _ (-1) hne]
      refine le_iInf fun a ↦ ?_
      rw [absRealDist_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonpos (by linarith [a.2.1] : (-1 : ℝ) - a.1 ≤ 0)]
      linarith [a.2.1]
    exact one_ne_zero (nonpos_iff_eq_zero.mp (hφ₁m1.trans (hm1.trans_eq hψm1)))
  · have hp1 := hle₂ 1
    have hψp1 : ψ 1 = 0 := by simp [ψ]
    have hφ₂p1 : (1 : ℝ≥0∞) ≤ φ₂ 1 := by
      have hne : (Set.Icc (-1 : ℝ) 0).Nonempty := ⟨0, by norm_num⟩
      change (1 : ℝ≥0∞) ≤ (ofLawvereMetric absRealDist isLawvereMetric_absRealDist).appDist 1 _
      rw [ofLawvereMetric_appDist_of_nonempty _ _ 1 hne]
      refine le_iInf fun a ↦ ?_
      rw [absRealDist_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (by linarith [a.2.2] : 0 ≤ (1 : ℝ) - a.1)]
      linarith [a.2.2]
    exact one_ne_zero (nonpos_iff_eq_zero.mp (hφ₂p1.trans (hp1.trans_eq hψp1)))

end Witnesses

end Topology.ApproachSpace
