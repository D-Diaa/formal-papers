module

public import PaperLib.Analysis.VeryWeakSolution.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Locally Convex Colombeau Generalized Functions

This module develops the general locally convex theory of Colombeau generalized functions
following Grosser–Kunzinger–Oberguggenberger–Steinbauer and Garetto: moderate and negligible nets
with respect to a seminorm family `p : SeminormFamily 𝕜 E ι`, the quotient space
`Colombeau.Generalized p`, linear operator lifting for seminorm-bounded operators, commutative
and differential algebra structures under `Colombeau.HasBoundedMul`, generalized scalar rings
`Colombeau.GenScalar`, and bridges from `VeryWeakSolution` net predicates, all under standard
Lean axioms.

## Main declarations

* `Colombeau.IsModerate`, `Colombeau.IsNegligible`, `Colombeau.isModerate_iff`,
  `Colombeau.isNegligible_iff`, `Colombeau.IsNegligible.tendsto_zero`: moderate and negligible nets
  with respect to `p : SeminormFamily 𝕜 E ι`, quantitative `Ioc 0 ε₀` characterizations, and
  convergence of negligible nets to `0` under `WithSeminorms p`.
* `Colombeau.moderateSubmodule`, `Colombeau.negligibleSubmodule`, `Colombeau.Generalized`,
  `Colombeau.mk`, `Colombeau.exists_rep`, `Colombeau.const`, `Colombeau.const_injective`:
  moderate and negligible submodules, the Colombeau quotient `Generalized p`, additive and scalar
  module operations, and injectivity of constant nets when `p` separates points.
* `Colombeau.liftLinear`, `Colombeau.liftLinear_mk`, `Colombeau.liftLinear_const`,
  `Colombeau.liftLinear_comp_comm`: lifting of `Seminorm.IsBounded` linear operators to
  `Generalized p →ₗ[𝕜] Generalized q` and preservation of commutation.
* `Colombeau.HasBoundedMul`, `Colombeau.instCommRingGeneralized`,
  `Colombeau.instAlgebraGeneralized`, `Colombeau.liftLinear_mul`,
  `Colombeau.liftLinear_const_one_of_leibniz`: bounded-multiplication seminorm families, the
  induced commutative `𝕜`-algebra structure on `Generalized p`, and the Leibniz rule for lifted
  operators.
* `Colombeau.moderateSubalgebra`, `Colombeau.negligibleIdeal`,
  `Colombeau.quotientAlgEquivGeneralized`, `Colombeau.quotientEquivGeneralized`,
  `Colombeau.liftDerivation`, `Colombeau.liftDerivation_comp_comm`: the moderate subalgebra,
  negligible ideal, quotient algebra isomorphism to `Generalized p`, and lifted derivations.
* `Colombeau.normSeminormFamily`, `Colombeau.GenScalar`, `Colombeau.instNontrivialGenScalar`,
  `Colombeau.isModerate_of_isModerateNet`, `Colombeau.isNegligible_of_isNegligibleNet`:
  generalized scalar rings `G_𝕜` over any normed field `𝕜` and bridges from `VeryWeakSolution`.

## Formalization notes

None.
-/

public section

noncomputable section

open TopologicalSpace Set Filter Function
open scoped Topology

namespace Colombeau

section Nets

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable (p : SeminormFamily 𝕜 E ι)

/-- A net `u : ℝ → E` is moderate with respect to a seminorm family `p` if for every index `j`,
`p j (u ε) = O(ε ^ (-N))` as `ε → 0⁺` for some `N : ℕ`. -/
def IsModerate (u : ℝ → E) : Prop :=
  ∀ j : ι, ∃ N : ℕ, (fun ε : ℝ ↦ p j (u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-(N : ℤ)))

/-- Definitional unfolding of `Colombeau.IsModerate`. -/
theorem isModerate_def (u : ℝ → E) :
    IsModerate p u =
      ∀ j : ι, ∃ N : ℕ, (fun ε : ℝ ↦ p j (u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-(N : ℤ))) := by
  unfold IsModerate; rfl

/-- A net `u : ℝ → E` is negligible with respect to a seminorm family `p` if for every index `j`
and every `q : ℕ`, `p j (u ε) = O(ε ^ q)` as `ε → 0⁺`. -/
def IsNegligible (u : ℝ → E) : Prop :=
  ∀ j : ι, ∀ q : ℕ, (fun ε : ℝ ↦ p j (u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ q)

/-- Definitional unfolding of `Colombeau.IsNegligible`. -/
theorem isNegligible_def (u : ℝ → E) :
    IsNegligible p u =
      ∀ j : ι, ∀ q : ℕ, (fun ε : ℝ ↦ p j (u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ q) := by
  unfold IsNegligible; rfl

private lemma extract_Ioc_of_mem_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, P ε := by
  obtain ⟨U, hUo, h0U, hUP⟩ := mem_nhdsWithin.mp h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let ε₀ := min (δ / 2) 1
  refine ⟨ε₀, ⟨lt_min (half_pos hδ) zero_lt_one, min_le_right _ _⟩,
    fun ε hε ↦ hUP ⟨hball ?_, hε.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
  exact hε.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

private lemma zpow_neg_mono_Ioc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {M N : ℕ} (hMN : M ≤ N) :
    ε ^ (-(M : ℤ)) ≤ ε ^ (-(N : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hε0 N) (pow_le_pow_of_le_one hε0.le hε1 hMN)

variable {p}

/-- Quantitative `Ioc 0 ε₀` characterization of `Colombeau.IsModerate`. -/
@[grind =]
theorem isModerate_iff {u : ℝ → E} :
    IsModerate p u ↔
      ∀ j : ι, ∃ N : ℕ, ∃ C > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, p j (u ε) ≤ C * ε ^ (-(N : ℤ)) := by
  rw [isModerate_def]
  constructor
  · intro hu j
    obtain ⟨N, hO⟩ := hu j
    obtain ⟨C, hC⟩ := hO.bound
    obtain ⟨ε₀, hε₀, hbd⟩ := extract_Ioc_of_mem_nhdsGT hC
    refine ⟨N, max C 0 + 1, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
    have h1 := hbd ε hε
    rw [Real.norm_of_nonneg (apply_nonneg (p j) _),
      Real.norm_of_nonneg (zpow_nonneg hε.1.le _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (by linarith)) (zpow_nonneg hε.1.le _))
  · intro hu j
    obtain ⟨N, C, hC, ε₀, hε₀, hbd⟩ := hu j
    refine ⟨N, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε₀.1] with ε hε
    rw [Real.norm_of_nonneg (apply_nonneg (p j) _),
      Real.norm_of_nonneg (zpow_nonneg hε.1.le _)]
    exact hbd ε hε

/-- Quantitative `Ioc 0 ε₀` characterization of `Colombeau.IsNegligible`. -/
@[grind =]
theorem isNegligible_iff {u : ℝ → E} :
    IsNegligible p u ↔
      ∀ j : ι, ∀ q : ℕ, ∃ C > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, p j (u ε) ≤ C * ε ^ q := by
  rw [isNegligible_def]
  constructor
  · intro hu j q
    obtain ⟨C, hC⟩ := (hu j q).bound
    obtain ⟨ε₀, hε₀, hbd⟩ := extract_Ioc_of_mem_nhdsGT hC
    refine ⟨max C 0 + 1, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
    have h1 := hbd ε hε
    rw [Real.norm_of_nonneg (apply_nonneg (p j) _),
      Real.norm_of_nonneg (pow_nonneg hε.1.le q)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (by linarith)) (pow_nonneg hε.1.le q))
  · intro hu j q
    obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu j q
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioc_mem_nhdsGT hε₀.1] with ε hε
    rw [Real.norm_of_nonneg (apply_nonneg (p j) _),
      Real.norm_of_nonneg (pow_nonneg hε.1.le q)]
    exact hbd ε hε

private lemma sup_moderate (s : Finset ι) {u : ℝ → E} (hu : IsModerate p u) :
    ∃ N : ℕ, ∃ C > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, (s.sup p) (u ε) ≤ C * ε ^ (-(N : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, one_pos, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ by simp⟩
  | @insert j s _ ih =>
    obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, hbd₁⟩ := isModerate_iff.mp hu j
    obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, hbd₂⟩ := ih
    refine ⟨max N₁ N₂, max C₁ C₂, lt_max_of_lt_left hC₁, min ε₁ ε₂,
      ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
    have hε_le1 : ε ≤ 1 := hε.2.trans ((min_le_left _ _).trans hε₁.2)
    rw [Finset.sup_insert, Seminorm.sup_apply]
    refine max_le ?_ ?_
    · exact (hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).trans
        (mul_le_mul (le_max_left _ _) (zpow_neg_mono_Ioc hε.1 hε_le1 (le_max_left _ _))
          (zpow_nonneg hε.1.le _) (lt_max_of_lt_left hC₁).le)
    · exact (hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩).trans
        (mul_le_mul (le_max_right _ _) (zpow_neg_mono_Ioc hε.1 hε_le1 (le_max_right _ _))
          (zpow_nonneg hε.1.le _) (lt_max_of_lt_left hC₁).le)

private lemma sup_negligible (s : Finset ι) {u : ℝ → E} (hu : IsNegligible p u) (q : ℕ) :
    ∃ C > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, (s.sup p) (u ε) ≤ C * ε ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ by simpa using pow_nonneg hε.1.le q⟩
  | @insert j s _ ih =>
    obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := isNegligible_iff.mp hu j q
    obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := ih
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, min ε₁ ε₂,
      ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
    rw [Finset.sup_insert, Seminorm.sup_apply]
    refine max_le ?_ ?_
    · exact (hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.1.le q))
    · exact (hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε.1.le q))

/-- Every negligible net is moderate. -/
theorem IsNegligible.isModerate {u : ℝ → E} (hu : IsNegligible p u) : IsModerate p u := by
  rw [isModerate_iff]
  rw [isNegligible_iff] at hu
  intro j
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu j 0
  exact ⟨0, C, hC, ε₀, hε₀, fun ε hε ↦ by simpa using hbd ε hε⟩

/-- The zero net is negligible. -/
theorem isNegligible_zero : IsNegligible p 0 := by
  rw [isNegligible_iff]
  intro j q
  exact ⟨1, one_pos, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ by simpa using pow_nonneg hε.1.le q⟩

/-- The zero net is moderate. -/
theorem isModerate_zero : IsModerate p 0 :=
  isNegligible_zero.isModerate

/-- Any constant net `fun _ ↦ x` is moderate. -/
theorem isModerate_const (x : E) : IsModerate p (fun _ ↦ x) := by
  rw [isModerate_iff]
  intro j
  exact ⟨0, p j x + 1, by positivity, 1, ⟨zero_lt_one, le_rfl⟩,
    fun _ _ ↦ by simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]; linarith⟩

/-- Addition preserves `IsModerate`. -/
theorem IsModerate.add {u v : ℝ → E} (hu : IsModerate p u) (hv : IsModerate p v) :
    IsModerate p (u + v) := by
  rw [isModerate_iff] at hu hv ⊢
  intro j
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hu j
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hv j
  refine ⟨max N₁ N₂, C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂,
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := hε.2.trans ((min_le_left _ _).trans hε₁.2)
  have h1 := hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have h2 := hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  calc p j ((u + v) ε)
      ≤ p j (u ε) + p j (v ε) := map_add_le_add (p j) (u ε) (v ε)
    _ ≤ C₁ * ε ^ (-(N₁ : ℤ)) + C₂ * ε ^ (-(N₂ : ℤ)) := add_le_add h1 h2
    _ ≤ C₁ * ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) + C₂ * ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (zpow_neg_mono_Ioc hε.1 hε_le1 (le_max_left _ _)) hC₁.le)
          (mul_le_mul_of_nonneg_left (zpow_neg_mono_Ioc hε.1 hε_le1 (le_max_right _ _)) hC₂.le)
    _ = (C₁ + C₂) * ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by ring

/-- Negation preserves `IsModerate`. -/
theorem IsModerate.neg {u : ℝ → E} (hu : IsModerate p u) : IsModerate p (-u) := by
  rw [isModerate_iff] at hu ⊢
  intro j
  obtain ⟨N, C, hC, ε₀, hε₀, hbd⟩ := hu j
  exact ⟨N, C, hC, ε₀, hε₀, fun ε hε ↦ by simpa [Pi.neg_apply, map_neg_eq_map] using hbd ε hε⟩

/-- Subtraction preserves `IsModerate`. -/
theorem IsModerate.sub {u v : ℝ → E} (hu : IsModerate p u) (hv : IsModerate p v) :
    IsModerate p (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Scalar multiplication by `c : 𝕜` preserves `IsModerate`. -/
theorem IsModerate.smul (c : 𝕜) {u : ℝ → E} (hu : IsModerate p u) : IsModerate p (c • u) := by
  rw [isModerate_iff] at hu ⊢
  intro j
  obtain ⟨N, C, hC, ε₀, hε₀, hbd⟩ := hu j
  refine ⟨N, (‖c‖ + 1) * C, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  calc p j ((c • u) ε)
      = ‖c‖ * p j (u ε) := map_smul_eq_mul (p j) c (u ε)
    _ ≤ (‖c‖ + 1) * (C * ε ^ (-(N : ℤ))) :=
        mul_le_mul (by linarith) (hbd ε hε) (apply_nonneg _ _) (by positivity)
    _ = ((‖c‖ + 1) * C) * ε ^ (-(N : ℤ)) := by ring

/-- Addition preserves `IsNegligible`. -/
theorem IsNegligible.add {u v : ℝ → E} (hu : IsNegligible p u) (hv : IsNegligible p v) :
    IsNegligible p (u + v) := by
  rw [isNegligible_iff] at hu hv ⊢
  intro j q
  obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hu j q
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hv j q
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂,
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
  calc p j ((u + v) ε)
      ≤ p j (u ε) + p j (v ε) := map_add_le_add (p j) (u ε) (v ε)
    _ ≤ C₁ * ε ^ q + C₂ * ε ^ q := add_le_add
        (hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩)
        (hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)
    _ = (C₁ + C₂) * ε ^ q := by ring

/-- Negation preserves `IsNegligible`. -/
theorem IsNegligible.neg {u : ℝ → E} (hu : IsNegligible p u) : IsNegligible p (-u) := by
  rw [isNegligible_iff] at hu ⊢
  intro j q
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu j q
  exact ⟨C, hC, ε₀, hε₀, fun ε hε ↦ by simpa [Pi.neg_apply, map_neg_eq_map] using hbd ε hε⟩

/-- Subtraction preserves `IsNegligible`. -/
theorem IsNegligible.sub {u v : ℝ → E} (hu : IsNegligible p u) (hv : IsNegligible p v) :
    IsNegligible p (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Scalar multiplication by `c : 𝕜` preserves `IsNegligible`. -/
theorem IsNegligible.smul (c : 𝕜) {u : ℝ → E} (hu : IsNegligible p u) :
    IsNegligible p (c • u) := by
  rw [isNegligible_iff] at hu ⊢
  intro j q
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu j q
  refine ⟨(‖c‖ + 1) * C, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  calc p j ((c • u) ε)
      = ‖c‖ * p j (u ε) := map_smul_eq_mul (p j) c (u ε)
    _ ≤ (‖c‖ + 1) * (C * ε ^ q) :=
        mul_le_mul (by linarith) (hbd ε hε) (apply_nonneg _ _) (by positivity)
    _ = ((‖c‖ + 1) * C) * ε ^ q := by ring

/-- When the topology of `E` is induced by `p`, every `p`-negligible net converges to `0`
as `ε → 0⁺`. -/
theorem IsNegligible.tendsto_zero [TopologicalSpace E] (hp : WithSeminorms p)
    {n : ℝ → E} (hn : IsNegligible p n) :
    Tendsto n (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [hp.tendsto_nhds n 0]
  intro j δ hδ
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := isNegligible_iff.mp hn j 1
  let ε₁ := min ε₀ (δ / (2 * C))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀.1 (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hε₁_pos] with ε hε
  rw [sub_zero]
  calc p j (n ε)
      ≤ C * ε ^ 1 := hbd ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    _ ≤ C * (δ / (2 * C)) := by
        simpa using mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hC.le
    _ = δ / 2 := by field_simp [hC.ne']
    _ < δ := half_lt_self hδ

end Nets

/-! ### Submodules and Generalized Quotient -/

section Quotient

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable (p : SeminormFamily 𝕜 E ι)

/-- The `𝕜`-submodule `𝓜_E` of `p`-moderate nets `ℝ → E`. -/
def moderateSubmodule : Submodule 𝕜 (ℝ → E) where
  carrier := {u | IsModerate p u}
  zero_mem' := isModerate_zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

@[simp, grind =]
theorem mem_moderateSubmodule_iff {u : ℝ → E} :
    u ∈ moderateSubmodule p ↔ IsModerate p u := by
  change IsModerate p u ↔ IsModerate p u; rfl

/-- The `𝕜`-submodule `𝓝_E` of `p`-negligible nets `ℝ → E`. -/
def negligibleSubmodule : Submodule 𝕜 (ℝ → E) where
  carrier := {u | IsNegligible p u}
  zero_mem' := isNegligible_zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

@[simp, grind =]
theorem mem_negligibleSubmodule_iff {u : ℝ → E} :
    u ∈ negligibleSubmodule p ↔ IsNegligible p u := by
  change IsNegligible p u ↔ IsNegligible p u; rfl

/-- `negligibleSubmodule p` is contained in `moderateSubmodule p`. -/
theorem negligibleSubmodule_le_moderateSubmodule :
    negligibleSubmodule p ≤ moderateSubmodule p :=
  fun _ hn ↦ hn.isModerate

/-- The Colombeau space `𝓖_E = 𝓜_E / 𝓝_E` of generalized elements associated to a locally convex
seminorm family `p : SeminormFamily 𝕜 E ι`. -/
@[expose] def Generalized : Type _ :=
  (moderateSubmodule p) ⧸ (negligibleSubmodule p).comap (moderateSubmodule p).subtype

/-- Additive commutative group structure on `Colombeau.Generalized p`. -/
instance instAddCommGroupGeneralized : AddCommGroup (Generalized p) :=
  Submodule.Quotient.addCommGroup _

/-- `𝕜`-module structure on `Colombeau.Generalized p`. -/
instance instModuleGeneralized : Module 𝕜 (Generalized p) :=
  Submodule.Quotient.module _

variable {p}

/-- Construct a Colombeau generalized element from a moderate net `u : ℝ → E` and its moderateness
proof `hu : IsModerate p u`. -/
def mk (u : ℝ → E) (hu : IsModerate p u) : Generalized p :=
  Submodule.Quotient.mk (p := (negligibleSubmodule p).comap (moderateSubmodule p).subtype) ⟨u, hu⟩

/-- Surjectivity of `Colombeau.mk`: every generalized element is represented by a moderate net. -/
theorem exists_rep (u : Generalized p) :
    ∃ (f : ℝ → E) (hf : IsModerate p f), mk f hf = u := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact ⟨f, hf, rfl⟩

@[simp]
theorem mk_zero : mk (0 : ℝ → E) (isModerate_zero (p := p)) = 0 := by
  unfold mk; rfl

@[simp]
theorem mk_add {u v : ℝ → E} (hu : IsModerate p u) (hv : IsModerate p v) :
    mk (u + v) (hu.add hv) = mk u hu + mk v hv := by
  unfold mk; rfl

@[simp]
theorem mk_neg {u : ℝ → E} (hu : IsModerate p u) :
    mk (-u) hu.neg = -mk u hu := by
  unfold mk; rfl

@[simp]
theorem mk_sub {u v : ℝ → E} (hu : IsModerate p u) (hv : IsModerate p v) :
    mk (u - v) (hu.sub hv) = mk u hu - mk v hv := by
  unfold mk; rfl

@[simp]
theorem mk_smul (c : 𝕜) {u : ℝ → E} (hu : IsModerate p u) :
    mk (c • u) (hu.smul c) = c • mk u hu := by
  unfold mk; rfl

/-- Two moderate nets define the same Colombeau element iff their difference is negligible. -/
@[simp, grind =]
theorem mk_eq_mk_iff {u v : ℝ → E} (hu : IsModerate p u) (hv : IsModerate p v) :
    mk u hu = mk v hv ↔ IsNegligible p (u - v) := by
  unfold mk
  exact Submodule.Quotient.eq _

/-- A moderate net defines `0` in `Generalized p` iff it is negligible. -/
@[simp, grind =]
theorem mk_eq_zero_iff {u : ℝ → E} (hu : IsModerate p u) :
    mk u hu = 0 ↔ IsNegligible p u := by
  rw [← mk_zero (p := p), mk_eq_mk_iff, sub_zero]

variable (p) in
/-- Constant embedding `E →ₗ[𝕜] Generalized p` sending `x` to the class of `fun _ ↦ x`. -/
def const : E →ₗ[𝕜] Generalized p where
  toFun x := mk (fun _ ↦ x) (isModerate_const x)
  map_add' _ _ := by unfold mk; rfl
  map_smul' _ _ := by unfold mk; rfl

/-- Definitional characterization of `Colombeau.const`. -/
theorem const_def (x : E) : const p x = mk (fun _ ↦ x) (isModerate_const x) := by
  unfold const; rfl

/-- If the seminorms `p` separate points, then `Colombeau.const p` is injective. -/
theorem const_injective (hsep : ∀ x : E, x ≠ 0 → ∃ j : ι, p j x ≠ 0) :
    Function.Injective (const p) := by
  intro x y hxy
  by_contra hne
  obtain ⟨j, hj⟩ := hsep (x - y) (sub_ne_zero.mpr hne)
  have hpos : 0 < p j (x - y) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hj)
  have hneg : IsNegligible p (fun _ ↦ x - y) := by
    rw [const_def, const_def, mk_eq_mk_iff] at hxy
    exact hxy
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := isNegligible_iff.mp hneg j 1
  let ε₁ := min ε₀ (p j (x - y) / (2 * C))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀.1 (by positivity)
  have hle := hbd ε₁ ⟨hε₁_pos, min_le_left _ _⟩
  have hlt : C * ε₁ ^ 1 < p j (x - y) := by
    calc C * ε₁ ^ 1 ≤ C * (p j (x - y) / (2 * C)) := by
          simpa using mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = p j (x - y) / 2 := by field_simp [hC.ne']
      _ < p j (x - y) := half_lt_self hpos
  linarith

end Quotient

/-! ### Operator Lifting and Bounded Multiplication -/

section LiftLinear

variable {𝕜 E F ι ι' : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F ι'}

/-- A linear map bounded with respect to seminorm families preserves moderate nets. -/
theorem IsModerate.comp_linearMap (L : E →ₗ[𝕜] F) (hL : Seminorm.IsBounded p q L)
    {u : ℝ → E} (hu : IsModerate p u) :
    IsModerate q (fun ε ↦ L (u ε)) := by
  rw [isModerate_iff]
  intro j
  obtain ⟨s, C, hbound⟩ := hL j
  obtain ⟨N, C₁, hC₁, ε₀, hε₀, hbd⟩ := sup_moderate s hu
  refine ⟨N, ((C : ℝ) + 1) * C₁, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  calc q j (L (u ε))
      ≤ (C : ℝ) * (s.sup p) (u ε) := Seminorm.le_def.mp hbound (u ε)
    _ ≤ ((C : ℝ) + 1) * (C₁ * ε ^ (-(N : ℤ))) :=
        mul_le_mul (by linarith [C.coe_nonneg]) (hbd ε hε) (apply_nonneg _ _) (by positivity)
    _ = (((C : ℝ) + 1) * C₁) * ε ^ (-(N : ℤ)) := by ring

/-- A linear map bounded with respect to seminorm families preserves negligible nets. -/
theorem IsNegligible.comp_linearMap (L : E →ₗ[𝕜] F) (hL : Seminorm.IsBounded p q L)
    {u : ℝ → E} (hu : IsNegligible p u) :
    IsNegligible q (fun ε ↦ L (u ε)) := by
  rw [isNegligible_iff]
  intro j m
  obtain ⟨s, C, hbound⟩ := hL j
  obtain ⟨C₁, hC₁, ε₀, hε₀, hbd⟩ := sup_negligible s hu m
  refine ⟨((C : ℝ) + 1) * C₁, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  calc q j (L (u ε))
      ≤ (C : ℝ) * (s.sup p) (u ε) := Seminorm.le_def.mp hbound (u ε)
    _ ≤ ((C : ℝ) + 1) * (C₁ * ε ^ m) :=
        mul_le_mul (by linarith [C.coe_nonneg]) (hbd ε hε) (apply_nonneg _ _) (by positivity)
    _ = (((C : ℝ) + 1) * C₁) * ε ^ m := by ring

/-- Lift a `Seminorm.IsBounded` linear map `L : E →ₗ[𝕜] F` to a linear map
`Generalized p →ₗ[𝕜] Generalized q`. -/
def liftLinear (L : E →ₗ[𝕜] F) (hL : Seminorm.IsBounded p q L) :
    Generalized p →ₗ[𝕜] Generalized q :=
  Submodule.mapQ
    ((negligibleSubmodule p).comap (moderateSubmodule p).subtype)
    ((negligibleSubmodule q).comap (moderateSubmodule q).subtype)
    { toFun := fun u ↦ ⟨fun ε ↦ L (u.1 ε), u.2.comp_linearMap L hL⟩
      map_add' := fun u v ↦ by ext ε; exact map_add L (u.1 ε) (v.1 ε)
      map_smul' := fun c u ↦ by ext ε; exact map_smul L c (u.1 ε) }
    fun u hu ↦ hu.comp_linearMap L hL

@[simp, grind =]
theorem liftLinear_mk (L : E →ₗ[𝕜] F) (hL : Seminorm.IsBounded p q L)
    {u : ℝ → E} (hu : IsModerate p u) :
    liftLinear L hL (mk u hu) = mk (fun ε ↦ L (u ε)) (hu.comp_linearMap L hL) := by
  unfold liftLinear mk; rfl

@[simp]
theorem liftLinear_const (L : E →ₗ[𝕜] F) (hL : Seminorm.IsBounded p q L) (x : E) :
    liftLinear L hL (const p x) = const q (L x) := by
  rw [const_def, const_def, liftLinear_mk]

end LiftLinear

section LiftLinearComm

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Commuting bounded `𝕜`-linear endomorphisms induce commuting lifted maps on `Generalized p`. -/
theorem liftLinear_comp_comm {p : SeminormFamily 𝕜 E ι}
    (D₁ D₂ : E →ₗ[𝕜] E) (hD₁ : Seminorm.IsBounded p p D₁) (hD₂ : Seminorm.IsBounded p p D₂)
    (hcomm : ∀ x : E, D₁ (D₂ x) = D₂ (D₁ x)) (u : Generalized p) :
    liftLinear D₁ hD₁ (liftLinear D₂ hD₂ u) = liftLinear D₂ hD₂ (liftLinear D₁ hD₁ u) := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  simp only [liftLinear_mk]
  congr 1
  ext ε
  exact hcomm (f ε)

end LiftLinearComm

section Algebra

variable {𝕜 A ι : Type*} [NormedField 𝕜] [CommRing A] [Module 𝕜 A]

/-- Predicate asserting that multiplication on a commutative ring and `𝕜`-module `A` is bounded
with respect to a seminorm family `p : SeminormFamily 𝕜 A ι`. -/
class HasBoundedMul (p : SeminormFamily 𝕜 A ι) : Prop where
  /-- Every seminorm of `x * y` is bounded by a constant times finite suprema of seminorms. -/
  mul_bound : ∀ j : ι, ∃ (s : Finset ι) (C : ℝ), 0 ≤ C ∧
    ∀ x y : A, p j (x * y) ≤ C * (s.sup p x) * (s.sup p y)

section MulLemmas

variable {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]

/-- Pointwise multiplication of moderate nets is moderate under `HasBoundedMul p`. -/
theorem IsModerate.mul {u v : ℝ → A} (hu : IsModerate p u) (hv : IsModerate p v) :
    IsModerate p (u * v) := by
  rw [isModerate_iff]
  intro j
  obtain ⟨s, C, hC, hmul⟩ := HasBoundedMul.mul_bound (p := p) j
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, hbd₁⟩ := sup_moderate s hu
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, hbd₂⟩ := sup_moderate s hv
  refine ⟨N₁ + N₂, (C + 1) * (C₁ * C₂), by positivity, min ε₁ ε₂,
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have h1 := hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have h2 := hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  calc p j ((u * v) ε)
      ≤ C * (s.sup p (u ε)) * (s.sup p (v ε)) := hmul (u ε) (v ε)
    _ ≤ (C + 1) * (C₁ * ε ^ (-(N₁ : ℤ))) * (C₂ * ε ^ (-(N₂ : ℤ))) :=
        mul_le_mul (mul_le_mul (by linarith) h1 (apply_nonneg _ _) (by positivity))
          h2 (apply_nonneg _ _) (by positivity)
    _ = ((C + 1) * (C₁ * C₂)) * (ε ^ (-(N₁ : ℤ)) * ε ^ (-(N₂ : ℤ))) := by ring
    _ = ((C + 1) * (C₁ * C₂)) * ε ^ (-((N₁ + N₂ : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hε0.ne']; congr 2; push_cast; ring

/-- Moderate net times negligible net is negligible under `HasBoundedMul p`. -/
theorem IsModerate.mul_isNegligible {u v : ℝ → A} (hu : IsModerate p u) (hv : IsNegligible p v) :
    IsNegligible p (u * v) := by
  rw [isNegligible_iff]
  intro j q
  obtain ⟨s, C, hC, hmul⟩ := HasBoundedMul.mul_bound (p := p) j
  obtain ⟨N, C₁, hC₁, ε₁, hε₁, hbd₁⟩ := sup_moderate s hu
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := sup_negligible s hv (q + N)
  refine ⟨(C + 1) * (C₁ * C₂), by positivity, min ε₁ ε₂,
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans hε₁.2⟩, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have h1 := hbd₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have h2 := hbd₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hz : ε ^ (-(N : ℤ)) * ε ^ (q + N) = ε ^ q := by
    rw [← zpow_natCast ε (q + N), ← zpow_natCast ε q, ← zpow_add₀ hε0.ne']
    congr 1; push_cast; ring
  calc p j ((u * v) ε)
      ≤ C * (s.sup p (u ε)) * (s.sup p (v ε)) := hmul (u ε) (v ε)
    _ ≤ (C + 1) * (C₁ * ε ^ (-(N : ℤ))) * (C₂ * ε ^ (q + N)) :=
        mul_le_mul (mul_le_mul (by linarith) h1 (apply_nonneg _ _) (by positivity))
          h2 (apply_nonneg _ _) (by positivity)
    _ = ((C + 1) * (C₁ * C₂)) * (ε ^ (-(N : ℤ)) * ε ^ (q + N)) := by ring
    _ = ((C + 1) * (C₁ * C₂)) * ε ^ q := by rw [hz]

/-- Negligible net times moderate net is negligible under `HasBoundedMul p`. -/
theorem IsNegligible.mul_isModerate {u v : ℝ → A} (hu : IsNegligible p u) (hv : IsModerate p v) :
    IsNegligible p (u * v) := by
  rw [mul_comm]; exact hv.mul_isNegligible hu

end MulLemmas

section QuotientOne

variable (p : SeminormFamily 𝕜 A ι)

/-- Multiplicative identity on `Colombeau.Generalized p`. -/
instance instOneGeneralized : One (Generalized p) where
  one := mk (1 : ℝ → A) (isModerate_const (p := p) 1)

@[simp]
theorem mk_one : mk (1 : ℝ → A) (isModerate_const (p := p) 1) = 1 :=
  rfl

@[simp]
theorem const_one : const p (1 : A) = 1 := by
  rw [const_def]; exact mk_one p

end QuotientOne

/-- Any bounded `𝕜`-linear endomorphism satisfying the Leibniz rule maps `1` to `0` in
`Generalized p`. -/
theorem liftLinear_const_one_of_leibniz {p : SeminormFamily 𝕜 A ι}
    (D : A →ₗ[𝕜] A) (hD : Seminorm.IsBounded p p D)
    (hLeib : ∀ x y : A, D (x * y) = D x * y + x * D y) :
    liftLinear D hD 1 = 0 := by
  have hD1 : D 1 = 0 := by
    have h := hLeib 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  rw [← const_one p, liftLinear_const, hD1, map_zero]

section QuotientRing

variable (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p]

/-- Multiplication on `Colombeau.Generalized p` defined directly on representatives via
`Quotient.lift₂`, sharing the additive group structure of `instAddCommGroupGeneralized`. -/
instance instMulGeneralized : Mul (Generalized p) where
  mul := Quotient.lift₂
    (s₁ := Submodule.quotientRel ((negligibleSubmodule p).comap (moderateSubmodule p).subtype))
    (s₂ := Submodule.quotientRel ((negligibleSubmodule p).comap (moderateSubmodule p).subtype))
    (fun u v ↦ mk (u.1 * v.1) (((mem_moderateSubmodule_iff p).mp u.2).mul
      ((mem_moderateSubmodule_iff p).mp v.2)))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have ha1 : IsModerate p a₁.1 := (mem_moderateSubmodule_iff p).mp a₁.2
      have ha2 : IsModerate p a₂.1 := (mem_moderateSubmodule_iff p).mp a₂.2
      have hb1 : IsModerate p b₁.1 := (mem_moderateSubmodule_iff p).mp b₁.2
      have hb2 : IsModerate p b₂.1 := (mem_moderateSubmodule_iff p).mp b₂.2
      have hqa : mk a₁.1 ha1 = mk a₂.1 ha2 := by unfold mk; exact Quotient.sound ha
      have hqb : mk b₁.1 hb1 = mk b₂.1 hb2 := by unfold mk; exact Quotient.sound hb
      have hna : IsNegligible p (a₁.1 - a₂.1) := (mk_eq_mk_iff ha1 ha2).mp hqa
      have hnb : IsNegligible p (b₁.1 - b₂.1) := (mk_eq_mk_iff hb1 hb2).mp hqb
      have heq : a₁.1 * b₁.1 - a₂.1 * b₂.1 =
          (a₁.1 - a₂.1) * b₁.1 + a₂.1 * (b₁.1 - b₂.1) := by
        ext ε; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring
      rw [mk_eq_mk_iff, heq]
      exact (hna.mul_isModerate hb1).add (ha2.mul_isNegligible hnb))

variable {p}

@[simp]
theorem mk_mul {u v : ℝ → A} (hu : IsModerate p u) (hv : IsModerate p v) :
    mk (u * v) (hu.mul hv) = mk u hu * mk v hv := by
  have h1 : mk u hu = Submodule.Quotient.mk ⟨u, hu⟩ := by unfold mk; rfl
  have h2 : mk v hv = Submodule.Quotient.mk ⟨v, hv⟩ := by unfold mk; rfl
  rw [h1, h2]
  rfl

variable (p)

/-- Commutative ring structure on `Generalized p` when `HasBoundedMul p` holds, sharing
`instAddCommGroupGeneralized` without diamonds. -/
instance instCommRingGeneralized : CommRing (Generalized p) where
  __ := instAddCommGroupGeneralized p
  one := (instOneGeneralized p).one
  mul := (instMulGeneralized p).mul
  mul_assoc x y z := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; obtain ⟨g, hg, rfl⟩ := exists_rep y
    obtain ⟨h, hh, rfl⟩ := exists_rep z; simp only [← mk_mul]; congr 1; exact mul_assoc f g h
  one_mul x := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; simp only [← mk_one p, ← mk_mul]
    congr 1; exact one_mul f
  mul_one x := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; simp only [← mk_one p, ← mk_mul]
    congr 1; exact mul_one f
  left_distrib x y z := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; obtain ⟨g, hg, rfl⟩ := exists_rep y
    obtain ⟨h, hh, rfl⟩ := exists_rep z; simp only [← mk_add, ← mk_mul]
    congr 1; exact mul_add f g h
  right_distrib x y z := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; obtain ⟨g, hg, rfl⟩ := exists_rep y
    obtain ⟨h, hh, rfl⟩ := exists_rep z; simp only [← mk_add, ← mk_mul]
    congr 1; exact add_mul f g h
  zero_mul x := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; simp only [← mk_zero, ← mk_mul]
    congr 1; exact zero_mul f
  mul_zero x := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; simp only [← mk_zero, ← mk_mul]
    congr 1; exact mul_zero f
  mul_comm x y := by
    obtain ⟨f, hf, rfl⟩ := exists_rep x; obtain ⟨g, hg, rfl⟩ := exists_rep y
    simp only [← mk_mul]; congr 1; exact mul_comm f g

@[simp]
theorem const_mul (x y : A) : const p (x * y) = const p x * const p y := by
  rw [const_def, const_def, const_def, ← mk_mul]; rfl

/-- `𝕜`-algebra structure on `Generalized p` when `HasBoundedMul p` holds. -/
instance instAlgebraGeneralized [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    Algebra 𝕜 (Generalized p) :=
  Algebra.ofModule
    (fun c x y ↦ by
      obtain ⟨f, hf, rfl⟩ := exists_rep x
      obtain ⟨g, hg, rfl⟩ := exists_rep y
      simp only [← mk_smul, ← mk_mul]
      congr 1
      ext ε
      exact smul_mul_assoc c (f ε) (g ε))
    (fun c x y ↦ by
      obtain ⟨f, hf, rfl⟩ := exists_rep x
      obtain ⟨g, hg, rfl⟩ := exists_rep y
      simp only [← mk_smul, ← mk_mul]
      congr 1
      ext ε
      exact mul_smul_comm c (f ε) (g ε))

@[simp]
theorem algebraMap_eq_const [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (c : 𝕜) :
    algebraMap 𝕜 (Generalized p) c = const p (c • (1 : A)) := by
  rw [Algebra.algebraMap_eq_smul_one, ← const_one p, ← map_smul]

end QuotientRing

/-- A bounded `𝕜`-linear endomorphism satisfying the Leibniz rule on `A` satisfies the Leibniz
rule on `Generalized p`. -/
theorem liftLinear_mul {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : A →ₗ[𝕜] A) (hD : Seminorm.IsBounded p p D)
    (hLeib : ∀ x y : A, D (x * y) = D x * y + x * D y) (u v : Generalized p) :
    liftLinear D hD (u * v) = liftLinear D hD u * v + u * liftLinear D hD v := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  obtain ⟨g, hg, rfl⟩ := exists_rep v
  simp only [← mk_mul, liftLinear_mk, ← mk_add]
  congr 1
  ext ε
  exact hLeib (f ε) (g ε)

end Algebra

/-! ### Moderate Subalgebra, Negligible Ideal, and Lifted Derivations -/

section DifferentialAlgebra

variable {𝕜 A ι : Type*} [NormedField 𝕜] [CommRing A] [Algebra 𝕜 A]

/-- The `𝕜`-subalgebra `𝓜_A` of `p`-moderate nets inside `ℝ → A` when `HasBoundedMul p`
holds. -/
def moderateSubalgebra (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    Subalgebra 𝕜 (ℝ → A) where
  carrier := {u | IsModerate p u}
  zero_mem' := isModerate_zero
  add_mem' hu hv := hu.add hv
  one_mem' := isModerate_const (p := p) 1
  mul_mem' hu hv := hu.mul hv
  algebraMap_mem' c := isModerate_const (p := p) (algebraMap 𝕜 A c)

@[simp, grind =]
theorem mem_moderateSubalgebra_iff (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] {u : ℝ → A} :
    u ∈ moderateSubalgebra p ↔ IsModerate p u := by
  change IsModerate p u ↔ IsModerate p u
  rfl

/-- Coercing `moderateSubalgebra p` to a `𝕜`-submodule recovers `moderateSubmodule p`. -/
theorem coe_toSubmodule_moderateSubalgebra (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    (moderateSubalgebra p).toSubmodule = moderateSubmodule p := by
  ext u
  simp [mem_moderateSubalgebra_iff, mem_moderateSubmodule_iff]

/-- The ideal `𝓝_A` of `p`-negligible nets inside `moderateSubalgebra p`. -/
def negligibleIdeal (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    Ideal (moderateSubalgebra p) where
  carrier := {u | IsNegligible p u.1}
  zero_mem' := isNegligible_zero
  add_mem' hu hv := hu.add hv
  smul_mem' u _ hx := ((mem_moderateSubalgebra_iff p).mp u.2).mul_isNegligible hx

@[simp, grind =]
theorem mem_negligibleIdeal_iff (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p]
    {u : moderateSubalgebra p} :
    u ∈ negligibleIdeal p ↔ IsNegligible p u.1 := by
  change IsNegligible p u.1 ↔ IsNegligible p u.1
  rfl

private def moderateToGeneralized (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    moderateSubalgebra p →ₐ[𝕜] Generalized p where
  toFun u := mk u.1 ((mem_moderateSubalgebra_iff p).mp u.2)
  map_one' := mk_one p
  map_mul' u v := mk_mul ((mem_moderateSubalgebra_iff p).mp u.2)
    ((mem_moderateSubalgebra_iff p).mp v.2)
  map_zero' := mk_zero
  map_add' u v := mk_add ((mem_moderateSubalgebra_iff p).mp u.2)
    ((mem_moderateSubalgebra_iff p).mp v.2)
  commutes' c := by
    rw [algebraMap_eq_const, const_def]
    congr 1
    ext _
    exact Algebra.algebraMap_eq_smul_one c

private lemma ker_moderateToGeneralized (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    RingHom.ker (moderateToGeneralized p).toRingHom = negligibleIdeal p := by
  ext u
  rw [RingHom.mem_ker, mem_negligibleIdeal_iff]
  exact mk_eq_zero_iff ((mem_moderateSubalgebra_iff p).mp u.2)

private lemma surjective_moderateToGeneralized (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    Function.Surjective (moderateToGeneralized p) := by
  intro x
  obtain ⟨f, hf, rfl⟩ := exists_rep x
  exact ⟨⟨f, (mem_moderateSubalgebra_iff p).mpr hf⟩, rfl⟩

/-- Canonical `𝕜`-algebra isomorphism between `(moderateSubalgebra p) ⧸ (negligibleIdeal p)`
and `Generalized p`. -/
def quotientAlgEquivGeneralized (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    ((moderateSubalgebra p) ⧸ (negligibleIdeal p)) ≃ₐ[𝕜] Generalized p :=
  (Ideal.quotientEquivAlgOfEq 𝕜 (ker_moderateToGeneralized p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_moderateToGeneralized p))

@[simp]
theorem quotientAlgEquivGeneralized_mk {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (u : moderateSubalgebra p) :
    quotientAlgEquivGeneralized p (Ideal.Quotient.mk (negligibleIdeal p) u) =
      mk u.1 ((mem_moderateSubalgebra_iff p).mp u.2) := by
  unfold quotientAlgEquivGeneralized
  rfl

@[simp]
theorem quotientAlgEquivGeneralized_symm_mk {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    {u : ℝ → A} (hu : IsModerate p u) :
    (quotientAlgEquivGeneralized p).symm (mk u hu) =
      Ideal.Quotient.mk (negligibleIdeal p) ⟨u, (mem_moderateSubalgebra_iff p).mpr hu⟩ := by
  apply (quotientAlgEquivGeneralized p).injective
  simp

/-- Canonical ring isomorphism between `(moderateSubalgebra p) ⧸ (negligibleIdeal p)` and
`Generalized p`. -/
def quotientEquivGeneralized (p : SeminormFamily 𝕜 A ι) [HasBoundedMul p] :
    ((moderateSubalgebra p) ⧸ (negligibleIdeal p)) ≃+* Generalized p :=
  (quotientAlgEquivGeneralized p).toRingEquiv

@[simp]
theorem quotientEquivGeneralized_mk {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (u : moderateSubalgebra p) :
    quotientEquivGeneralized p (Ideal.Quotient.mk (negligibleIdeal p) u) =
      mk u.1 ((mem_moderateSubalgebra_iff p).mp u.2) := by
  unfold quotientEquivGeneralized
  exact quotientAlgEquivGeneralized_mk u

@[simp]
theorem quotientEquivGeneralized_symm_mk {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    {u : ℝ → A} (hu : IsModerate p u) :
    (quotientEquivGeneralized p).symm (mk u hu) =
      Ideal.Quotient.mk (negligibleIdeal p) ⟨u, (mem_moderateSubalgebra_iff p).mpr hu⟩ := by
  unfold quotientEquivGeneralized
  exact quotientAlgEquivGeneralized_symm_mk hu

/-- Lift a seminorm-bounded `𝕜`-derivation `D : Derivation 𝕜 A A` to a `𝕜`-derivation on
`Generalized p`. -/
def liftDerivation {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : Derivation 𝕜 A A) (hD : Seminorm.IsBounded p p D.toLinearMap) :
    Derivation 𝕜 (Generalized p) (Generalized p) where
  toLinearMap := liftLinear D.toLinearMap hD
  map_one_eq_zero' := liftLinear_const_one_of_leibniz D.toLinearMap hD
    (fun x y ↦ by rw [Derivation.coeFn_coe, D.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  leibniz' u v := by
    have hLeib :
        ∀ x y : A, D.toLinearMap (x * y) = D.toLinearMap x * y + x * D.toLinearMap y :=
      fun x y ↦ by rw [Derivation.coeFn_coe, D.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h := liftLinear_mul D.toLinearMap hD hLeib u v
    rw [add_comm (liftLinear D.toLinearMap hD u * v),
      mul_comm (liftLinear D.toLinearMap hD u) v] at h
    rw [smul_eq_mul, smul_eq_mul]
    exact h

/-- Underlying linear map of `Colombeau.liftDerivation`. -/
theorem liftDerivation_toLinearMap {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : Derivation 𝕜 A A) (hD : Seminorm.IsBounded p p D.toLinearMap) :
    (liftDerivation D hD).toLinearMap = liftLinear D.toLinearMap hD := by
  unfold liftDerivation; rfl

/-- Pointwise evaluation of `Colombeau.liftDerivation` agrees with `Colombeau.liftLinear`. -/
theorem liftDerivation_apply {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : Derivation 𝕜 A A) (hD : Seminorm.IsBounded p p D.toLinearMap) (u : Generalized p) :
    liftDerivation D hD u = liftLinear D.toLinearMap hD u := by
  unfold liftDerivation; rfl

@[simp, grind =]
theorem liftDerivation_mk {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : Derivation 𝕜 A A) (hD : Seminorm.IsBounded p p D.toLinearMap)
    {u : ℝ → A} (hu : IsModerate p u) :
    liftDerivation D hD (mk u hu) =
      mk (fun ε ↦ D (u ε)) (hu.comp_linearMap D.toLinearMap hD) := by
  rw [liftDerivation_apply, liftLinear_mk]
  rfl

@[simp]
theorem liftDerivation_const {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D : Derivation 𝕜 A A) (hD : Seminorm.IsBounded p p D.toLinearMap) (x : A) :
    liftDerivation D hD (const p x) = const p (D x) := by
  rw [liftDerivation_apply, liftLinear_const]
  rfl

/-- Commuting bounded derivations on `A` lift to commuting derivations on `Generalized p`. -/
theorem liftDerivation_comp_comm {p : SeminormFamily 𝕜 A ι} [HasBoundedMul p]
    (D₁ D₂ : Derivation 𝕜 A A)
    (hD₁ : Seminorm.IsBounded p p D₁.toLinearMap)
    (hD₂ : Seminorm.IsBounded p p D₂.toLinearMap)
    (hcomm : ∀ x : A, D₁ (D₂ x) = D₂ (D₁ x)) (u : Generalized p) :
    liftDerivation D₁ hD₁ (liftDerivation D₂ hD₂ u) =
      liftDerivation D₂ hD₂ (liftDerivation D₁ hD₁ u) := by
  rw [liftDerivation_apply, liftDerivation_apply, liftDerivation_apply, liftDerivation_apply]
  exact liftLinear_comp_comm D₁.toLinearMap D₂.toLinearMap hD₁ hD₂ hcomm u

end DifferentialAlgebra

/-! ### Bridges to `VeryWeakSolution` Net Predicates and Generalized Scalars -/

section NormedBridge

/-- The canonical single-seminorm family `Unit → Seminorm 𝕜 E` of a normed `𝕜`-space `E`. -/
def normSeminormFamily (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    SeminormFamily 𝕜 E Unit :=
  fun _ ↦ normSeminorm 𝕜 E

@[simp, grind =]
theorem normSeminormFamily_apply (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u : Unit) (x : E) :
    normSeminormFamily 𝕜 E u x = ‖x‖ := by
  unfold normSeminormFamily; rfl

/-- `WithSeminorms` holds for `Colombeau.normSeminormFamily 𝕜 E`. -/
theorem withSeminorms_normSeminormFamily (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    WithSeminorms (normSeminormFamily 𝕜 E) := by
  unfold normSeminormFamily; exact norm_withSeminorms 𝕜 E

/-- Every `VeryWeakSolution.IsModerateNet` on `Ioc 0 1` is `Colombeau.IsModerate` for
`normSeminormFamily`. -/
theorem isModerate_of_isModerateNet {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {v : ℝ → E} (hv : VeryWeakSolution.IsModerateNet v) :
    IsModerate (normSeminormFamily 𝕜 E) v := by
  rw [isModerate_iff]
  rintro ⟨⟩
  obtain ⟨N, c, hc, hbd⟩ := hv
  exact ⟨N, c, hc, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ by
    rw [normSeminormFamily_apply]; exact hbd ε hε⟩

/-- Every `VeryWeakSolution.IsNegligibleNet` on `Ioc 0 1` is `Colombeau.IsNegligible` for
`normSeminormFamily`. -/
theorem isNegligible_of_isNegligibleNet {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {v : ℝ → E} (hv : VeryWeakSolution.IsNegligibleNet v) :
    IsNegligible (normSeminormFamily 𝕜 E) v := by
  rw [isNegligible_iff]
  rintro ⟨⟩ q
  obtain ⟨c, hc, hbd⟩ := hv q
  exact ⟨c, hc, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ by
    rw [normSeminormFamily_apply]; exact hbd ε hε⟩

/-- `HasBoundedMul` instance for any normed commutative `𝕜`-algebra `A` under
`normSeminormFamily 𝕜 A`. -/
instance instHasBoundedMulNormSeminormFamily (𝕜 A : Type*) [NormedField 𝕜] [NormedCommRing A]
    [NormedAlgebra 𝕜 A] : HasBoundedMul (normSeminormFamily 𝕜 A) where
  mul_bound _ := ⟨{()}, 1, zero_le_one, fun x y ↦ by
    simp only [Finset.sup_singleton, normSeminormFamily_apply, one_mul]
    exact norm_mul_le x y⟩

/-- The Colombeau ring `G_𝕜` (`\widetilde{ℝ}`, `\widetilde{ℂ}`) of generalized scalars over a
normed field `𝕜`. -/
abbrev GenScalar (𝕜 : Type*) [NormedField 𝕜] : Type _ :=
  Generalized (normSeminormFamily 𝕜 𝕜)

/-- `GenScalar 𝕜` is nontrivial for every normed field `𝕜`. -/
instance instNontrivialGenScalar (𝕜 : Type*) [NormedField 𝕜] : Nontrivial (GenScalar 𝕜) := by
  refine ⟨0, 1, fun h ↦ ?_⟩
  have hinj := const_injective (p := normSeminormFamily 𝕜 𝕜) fun x hx ↦ ⟨(), by simpa using hx⟩
  have h01 : (0 : 𝕜) = 1 := hinj (by simpa using h)
  exact zero_ne_one h01

end NormedBridge

end Colombeau
