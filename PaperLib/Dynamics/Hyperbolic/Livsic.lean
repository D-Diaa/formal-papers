module

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Exponential Anosov Closing, Periodic Obstructions, and Livšic's Cohomology Theorem

Discrete dynamical coboundaries, continuous cohomology, quantitative exponential Anosov closing,
dense-orbit transfer rigidity, Livšic's periodic-orbit cohomology theorem (local-Hölder equivalence
on metric spaces, compact global-Hölder promotion, Banach-valued observables, and `HolderWith`
bridges), the symmetric dyadic shift realization, and `[Nontrivial]` witnesses.

## Main declarations

* `Dynamics.IsDiscreteCoboundaryWith`, `Dynamics.IsDiscreteCoboundary`,
  `Dynamics.IsContCoboundary`, `Dynamics.IsContCohomologous`, `Dynamics.contCohomologousSetoid`.
* `Dynamics.HasAnosovClosingWith`, `Dynamics.HasAnosovClosing`.
* `Dynamics.IsDiscreteCoboundaryWith.birkhoffSum_eq`,
  `Dynamics.sub_eq_sub_of_isDiscreteCoboundaryWith_of_dense`, `Dynamics.livsicTransfer`,
  `Dynamics.livsic_cohomology_tfae`, `Dynamics.exists_holder_livsicTransfer_of_compactSpace`,
  `Dynamics.exists_holderWith_livsicTransfer_of_compactSpace`.
* `Dynamics.symmShiftDist`, `Dynamics.symmShiftMetricSpace`,
  `Dynamics.hasAnosovClosingWith_twoSidedShift`, `Dynamics.exists_nontrivial_hasAnosovClosing`,
  `Dynamics.exists_nontrivial_not_hasAnosovClosing`,
  `Dynamics.not_isDiscreteCoboundaryWith_const_of_ne_zero`,
  `Dynamics.exists_nontrivial_not_isDiscreteCoboundaryWith`,
  `Dynamics.exists_nontrivial_not_isContCoboundary`,
  `Dynamics.exists_nontrivial_not_isContCohomologous`.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology

namespace Dynamics

/-! ### Discrete coboundaries and continuous cohomology -/

section CoboundaryDefs
variable {X G : Type*} [AddCommGroup G]

/-- An observable `φ : X → G` is a discrete coboundary for `f` with transfer `u` if
`φ x = u (f x) - u x` for all `x : X`. -/
def IsDiscreteCoboundaryWith (f : X → X) (φ u : X → G) : Prop := ∀ x : X, φ x = u (f x) - u x

lemma isDiscreteCoboundaryWith_def (f : X → X) (φ u : X → G) :
    IsDiscreteCoboundaryWith f φ u = ∀ x : X, φ x = u (f x) - u x := rfl

@[simp, grind =] lemma isDiscreteCoboundaryWith_iff {f : X → X} {φ u : X → G} :
    IsDiscreteCoboundaryWith f φ u ↔ ∀ x : X, φ x = u (f x) - u x := Iff.rfl

/-- Subtracting a constant `c : G` from a transfer function preserves `IsDiscreteCoboundaryWith`. -/
theorem IsDiscreteCoboundaryWith.sub_const {f : X → X} {φ u : X → G}
    (h : IsDiscreteCoboundaryWith f φ u) (c : G) :
    IsDiscreteCoboundaryWith f φ (fun x ↦ u x - c) := fun x ↦ by dsimp only; rw [h x]; abel

/-- An observable `φ : X → G` is a discrete coboundary for `f` if it admits a transfer function. -/
def IsDiscreteCoboundary (f : X → X) (φ : X → G) : Prop :=
  ∃ u : X → G, IsDiscreteCoboundaryWith f φ u

lemma isDiscreteCoboundary_def (f : X → X) (φ : X → G) :
    IsDiscreteCoboundary f φ = ∃ u : X → G, IsDiscreteCoboundaryWith f φ u := rfl

@[simp, grind =] lemma isDiscreteCoboundary_iff {f : X → X} {φ : X → G} :
    IsDiscreteCoboundary f φ ↔ ∃ u : X → G, IsDiscreteCoboundaryWith f φ u := Iff.rfl

/-- An explicit transfer witness yields `IsDiscreteCoboundary`. -/
theorem IsDiscreteCoboundaryWith.isDiscreteCoboundary {f : X → X} {φ u : X → G}
    (h : IsDiscreteCoboundaryWith f φ u) : IsDiscreteCoboundary f φ := ⟨u, h⟩
end CoboundaryDefs

section ContCohomologyDefs
variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [AddCommGroup G]

/-- An observable `φ : X → G` is a continuous coboundary for `f` if it admits a continuous transfer
function `u : X → G`. -/
def IsContCoboundary (f : X → X) (φ : X → G) : Prop :=
  ∃ u : X → G, Continuous u ∧ IsDiscreteCoboundaryWith f φ u

lemma isContCoboundary_def (f : X → X) (φ : X → G) :
    IsContCoboundary f φ = ∃ u : X → G, Continuous u ∧ IsDiscreteCoboundaryWith f φ u := rfl

@[simp, grind =] lemma isContCoboundary_iff {f : X → X} {φ : X → G} :
    IsContCoboundary f φ ↔ ∃ u : X → G, Continuous u ∧ IsDiscreteCoboundaryWith f φ u := Iff.rfl

/-- Every continuous coboundary is a discrete coboundary. -/
theorem IsContCoboundary.isDiscreteCoboundary {f : X → X} {φ : X → G}
    (h : IsContCoboundary f φ) : IsDiscreteCoboundary f φ := let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

/-- The zero observable is a continuous coboundary. -/
theorem IsContCoboundary.zero (f : X → X) : IsContCoboundary f (0 : X → G) :=
  ⟨0, continuous_const, fun _ ↦ (sub_self 0).symm⟩

/-- Continuous coboundaries are closed under addition when addition in `G` is continuous. -/
theorem IsContCoboundary.add [ContinuousAdd G] {f : X → X} {φ₁ φ₂ : X → G}
    (h₁ : IsContCoboundary f φ₁) (h₂ : IsContCoboundary f φ₂) : IsContCoboundary f (φ₁ + φ₂) := by
  obtain ⟨u₁, hc₁, hu₁⟩ := h₁; obtain ⟨u₂, hc₂, hu₂⟩ := h₂
  exact ⟨u₁ + u₂, hc₁.add hc₂, fun x ↦ by simp only [Pi.add_apply, hu₁ x, hu₂ x]; abel⟩

/-- Continuous coboundaries are closed under negation when negation in `G` is continuous. -/
theorem IsContCoboundary.neg [ContinuousNeg G] {f : X → X} {φ : X → G}
    (h : IsContCoboundary f φ) : IsContCoboundary f (-φ) := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨-u, hc.neg, fun x ↦ by simp only [Pi.neg_apply, hu x]; abel⟩

/-- Two observables `φ, ψ : X → G` are continuously cohomologous under `f` if `φ - ψ` is a
continuous coboundary. -/
def IsContCohomologous (f : X → X) (φ ψ : X → G) : Prop := IsContCoboundary f (φ - ψ)

lemma isContCohomologous_def (f : X → X) (φ ψ : X → G) :
    IsContCohomologous f φ ψ = IsContCoboundary f (φ - ψ) := rfl

@[simp, grind =] lemma isContCohomologous_iff {f : X → X} {φ ψ : X → G} :
    IsContCohomologous f φ ψ ↔ IsContCoboundary f (φ - ψ) := Iff.rfl

/-- Reflexivity of `IsContCohomologous`. -/
theorem IsContCohomologous.refl (f : X → X) (φ : X → G) : IsContCohomologous f φ φ := by
  rw [isContCohomologous_def, sub_self]; exact IsContCoboundary.zero f

/-- Symmetry of `IsContCohomologous` when negation in `G` is continuous. -/
theorem IsContCohomologous.symm [ContinuousNeg G] {f : X → X} {φ ψ : X → G}
    (h : IsContCohomologous f φ ψ) : IsContCohomologous f ψ φ := by
  rw [isContCohomologous_def, ← neg_sub]; exact h.neg

/-- Transitivity of `IsContCohomologous` when addition in `G` is continuous. -/
theorem IsContCohomologous.trans [ContinuousAdd G] {f : X → X} {φ ψ χ : X → G}
    (h₁ : IsContCohomologous f φ ψ) (h₂ : IsContCohomologous f ψ χ) :
    IsContCohomologous f φ χ := by
  rw [isContCohomologous_def, ← sub_add_sub_cancel φ ψ χ]; exact h₁.add h₂

/-- On a topological additive group `G`, `IsContCohomologous f` is an equivalence relation. -/
theorem equivalence_isContCohomologous [IsTopologicalAddGroup G] (f : X → X) :
    Equivalence (IsContCohomologous (G := G) f) :=
  ⟨IsContCohomologous.refl f, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of observables `X → G` modulo continuous coboundaries for `f : X → X`. -/
def contCohomologousSetoid [IsTopologicalAddGroup G] (f : X → X) : Setoid (X → G) where
  r := IsContCohomologous f
  iseqv := equivalence_isContCohomologous f

lemma contCohomologousSetoid_def [IsTopologicalAddGroup G] (f : X → X) :
    contCohomologousSetoid (G := G) f = ⟨IsContCohomologous f, equivalence_isContCohomologous f⟩ :=
  rfl

@[simp] lemma contCohomologousSetoid_rel [IsTopologicalAddGroup G] {f : X → X} {φ ψ : X → G} :
    (contCohomologousSetoid f).r φ ψ ↔ IsContCohomologous f φ ψ := Iff.rfl
end ContCohomologyDefs

/-! ### Quantitative exponential Anosov closing property -/

section AnosovClosingDefs
variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative exponential Anosov closing with `(δ₀, K, θ)`: `0 < δ₀`, `0 ≤ K`, `0 < θ < 1`, and
every orbit segment with `1 ≤ n` and `dist (f^[n] x) x < δ₀` is shadowed by an `n`-periodic point
`p` satisfying `dist (f^[k] x) (f^[k] p) ≤ K * θ ^ min k (n - k) * dist (f^[n] x) x` for `k ≤ n`. -/
def HasAnosovClosingWith (δ₀ K θ : ℝ) (f : X → X) : Prop :=
  0 < δ₀ ∧ 0 ≤ K ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (x : X) (n : ℕ), 1 ≤ n → dist (f^[n] x) x < δ₀ →
      ∃ p : X, IsPeriodicPt f n p ∧
        ∀ k : ℕ, k ≤ n → dist (f^[k] x) (f^[k] p) ≤ K * θ ^ min k (n - k) * dist (f^[n] x) x

lemma hasAnosovClosingWith_def (δ₀ K θ : ℝ) (f : X → X) :
    HasAnosovClosingWith δ₀ K θ f = (0 < δ₀ ∧ 0 ≤ K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : X) (n : ℕ), 1 ≤ n → dist (f^[n] x) x < δ₀ → ∃ p : X, IsPeriodicPt f n p ∧
        ∀ k : ℕ, k ≤ n → dist (f^[k] x) (f^[k] p) ≤ K * θ ^ min k (n - k) * dist (f^[n] x) x) := rfl

@[simp, grind =] lemma hasAnosovClosingWith_iff {δ₀ K θ : ℝ} {f : X → X} :
    HasAnosovClosingWith δ₀ K θ f ↔ 0 < δ₀ ∧ 0 ≤ K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : X) (n : ℕ), 1 ≤ n → dist (f^[n] x) x < δ₀ → ∃ p : X, IsPeriodicPt f n p ∧
        ∀ k : ℕ, k ≤ n → dist (f^[k] x) (f^[k] p) ≤ K * θ ^ min k (n - k) * dist (f^[n] x) x :=
  Iff.rfl

/-- Parameter monotonicity of `HasAnosovClosingWith` when shrinking `δ₀` and enlarging `K, θ`. -/
theorem HasAnosovClosingWith.mono {δ₀ δ₀' K K' θ θ' : ℝ} {f : X → X}
    (h : HasAnosovClosingWith δ₀ K θ f) (hδ₀' : 0 < δ₀') (hδ : δ₀' ≤ δ₀) (hK : K ≤ K')
    (hθ : θ ≤ θ') (hθ' : θ' < 1) : HasAnosovClosingWith δ₀' K' θ' f := by
  obtain ⟨_, hK0, hθ0, _, hshadow⟩ := h
  refine ⟨hδ₀', hK0.trans hK, hθ0.trans_le hθ, hθ', fun x n hn hlt ↦ ?_⟩
  obtain ⟨p, hp, hbound⟩ := hshadow x n hn (hlt.trans_le hδ)
  exact ⟨p, hp, fun k hk ↦ (hbound k hk).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hK (pow_le_pow_left₀ hθ0.le hθ _) (pow_nonneg hθ0.le _) (hK0.trans hK))
    dist_nonneg⟩

/-- Quantitative Anosov closing property: existence of `(δ₀, K, θ)` satisfying
`HasAnosovClosingWith δ₀ K θ f`. -/
def HasAnosovClosing (f : X → X) : Prop := ∃ δ₀ K θ : ℝ, HasAnosovClosingWith δ₀ K θ f

lemma hasAnosovClosing_def (f : X → X) :
    HasAnosovClosing f = ∃ δ₀ K θ : ℝ, HasAnosovClosingWith δ₀ K θ f := rfl

@[simp, grind =] lemma hasAnosovClosing_iff {f : X → X} :
    HasAnosovClosing f ↔ ∃ δ₀ K θ : ℝ, HasAnosovClosingWith δ₀ K θ f := Iff.rfl

/-- `HasAnosovClosingWith` implies `HasAnosovClosing`. -/
theorem HasAnosovClosingWith.hasAnosovClosing {δ₀ K θ : ℝ} {f : X → X}
    (h : HasAnosovClosingWith δ₀ K θ f) : HasAnosovClosing f := ⟨δ₀, K, θ, h⟩
end AnosovClosingDefs

/-! ### Telescoping Birkhoff sums, periodic obstructions, and dense-orbit rigidity -/

section CoboundaryRigidity
/-- Telescoping Birkhoff sum identity `birkhoffSum f φ n x = u (f^[n] x) - u x` for a discrete
coboundary with transfer `u`. -/
theorem IsDiscreteCoboundaryWith.birkhoffSum_eq {X G : Type*} [AddCommGroup G] {f : X → X}
    {φ u : X → G} (hu : IsDiscreteCoboundaryWith f φ u) (n : ℕ) (x : X) :
    birkhoffSum f φ n x = u (f^[n] x) - u x := by
  rw [show φ = u ∘ f - u from funext hu, birkhoffSum_sub_apply, birkhoffSum_comp_apply,
    birkhoffSum_apply_sub_birkhoffSum]

/-- Periodic vanishing `birkhoffSum f φ n p = 0` for `IsDiscreteCoboundaryWith f φ u`. -/
theorem IsDiscreteCoboundaryWith.birkhoffSum_eq_zero_of_isPeriodicPt {X G : Type*}
    [AddCommGroup G] {f : X → X} {φ u : X → G} (hu : IsDiscreteCoboundaryWith f φ u) {n : ℕ}
    {p : X} (hp : IsPeriodicPt f n p) : birkhoffSum f φ n p = 0 := by
  rw [hu.birkhoffSum_eq, hp.eq, sub_self]

/-- Periodic vanishing `birkhoffSum f φ n p = 0` for `IsDiscreteCoboundary f φ`. -/
theorem IsDiscreteCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt {X G : Type*} [AddCommGroup G]
    {f : X → X} {φ : X → G} (hφ : IsDiscreteCoboundary f φ) {n : ℕ} {p : X}
    (hp : IsPeriodicPt f n p) : birkhoffSum f φ n p = 0 :=
  let ⟨_, hu⟩ := hφ; hu.birkhoffSum_eq_zero_of_isPeriodicPt hp

/-- Periodic vanishing `birkhoffSum f φ n p = 0` for `IsContCoboundary f φ`. -/
theorem IsContCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddCommGroup G] {f : X → X} {φ : X → G} (hφ : IsContCoboundary f φ)
    {n : ℕ} {p : X} (hp : IsPeriodicPt f n p) : birkhoffSum f φ n p = 0 :=
  hφ.isDiscreteCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt hp

/-- Continuously cohomologous observables have equal Birkhoff sums at every `n`-periodic point. -/
theorem IsContCohomologous.birkhoffSum_eq_of_isPeriodicPt {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddCommGroup G] {f : X → X} {φ ψ : X → G}
    (hcoh : IsContCohomologous f φ ψ) {n : ℕ} {p : X} (hp : IsPeriodicPt f n p) :
    birkhoffSum f φ n p = birkhoffSum f ψ n p :=
  sub_eq_zero.mp (birkhoffSum_sub_apply f φ ψ n p ▸ hcoh.birkhoffSum_eq_zero_of_isPeriodicPt hp)

/-- **Dense-orbit transfer rigidity**: if `x₀ : X` has a dense forward orbit under `f : X → X` and
`u₁, u₂ : X → G` are continuous transfer functions for `φ` into a Hausdorff group with continuous
subtraction, then `u₁ x - u₂ x = u₁ x₀ - u₂ x₀` for every `x : X`. -/
theorem sub_eq_sub_of_isDiscreteCoboundaryWith_of_dense {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G] [T2Space G] {f : X → X}
    {φ u₁ u₂ : X → G} {x₀ : X} (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hc₁ : Continuous u₁)
    (hc₂ : Continuous u₂) (hu₁ : IsDiscreteCoboundaryWith f φ u₁)
    (hu₂ : IsDiscreteCoboundaryWith f φ u₂) (x : X) :
    u₁ x - u₂ x = u₁ x₀ - u₂ x₀ := by
  have hstep : ∀ y : X, u₁ (f y) - u₂ (f y) = u₁ y - u₂ y := fun y ↦ by
    have heq := (hu₁ y).symm.trans (hu₂ y)
    rw [show u₁ (f y) - u₂ (f y) = (u₁ (f y) - u₁ y) - (u₂ (f y) - u₂ y) + (u₁ y - u₂ y) by abel,
      heq, sub_self, zero_add]
  have horb : ∀ n : ℕ, u₁ (f^[n] x₀) - u₂ (f^[n] x₀) = u₁ x₀ - u₂ x₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', hstep, ih]
  exact closure_minimal (range_subset_iff.mpr horb)
    (isClosed_eq (hc₁.sub hc₂) continuous_const) (hdense x)

/-- Two continuous transfer functions for `φ` agreeing at `x₀` with dense forward orbit coincide. -/
theorem eq_of_isDiscreteCoboundaryWith_of_dense_of_apply_eq {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G] [T2Space G] {f : X → X}
    {φ u₁ u₂ : X → G} {x₀ : X} (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hc₁ : Continuous u₁)
    (hc₂ : Continuous u₂) (hu₁ : IsDiscreteCoboundaryWith f φ u₁)
    (hu₂ : IsDiscreteCoboundaryWith f φ u₂) (hx₀ : u₁ x₀ = u₂ x₀) : u₁ = u₂ := by
  funext x
  have hsub := sub_eq_sub_of_isDiscreteCoboundaryWith_of_dense hdense hc₁ hc₂ hu₁ hu₂ x
  rw [hx₀, sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-- Uniqueness of the continuous transfer function normalized by `u x₀ = 0` along a dense orbit. -/
theorem eq_of_isDiscreteCoboundaryWith_of_dense_of_apply_eq_zero {X G : Type*}
    [TopologicalSpace X] [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G] [T2Space G]
    {f : X → X} {φ u₁ u₂ : X → G} {x₀ : X} (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    (hc₁ : Continuous u₁) (hc₂ : Continuous u₂) (hu₁ : IsDiscreteCoboundaryWith f φ u₁)
    (hu₂ : IsDiscreteCoboundaryWith f φ u₂) (hz₁ : u₁ x₀ = 0) (hz₂ : u₂ x₀ = 0) : u₁ = u₂ :=
  eq_of_isDiscreteCoboundaryWith_of_dense_of_apply_eq hdense hc₁ hc₂ hu₁ hu₂ (hz₁.trans hz₂.symm)
end CoboundaryRigidity

/-! ### Livšic's periodic-orbit cohomology theorem and compact Hölder promotion -/

section LivsicTheorem
private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1), geom_sum_mul_neg]; linarith [pow_nonneg hr0 n]

private lemma sum_pow_min_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ min k (n - k) ≤ 2 / (1 - r) := by
  have hterm : ∀ k ∈ Finset.range n, r ^ min k (n - k) ≤ r ^ k + r ^ (n - k) := fun k _ ↦ by
    rcases min_cases k (n - k) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [pow_nonneg hr0 (n - k)]
    · linarith [pow_nonneg hr0 k]
  have hrefl : ∑ k ∈ Finset.range n, r ^ (n - k) ≤ ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.sum_congr rfl fun k hk ↦ congrArg (r ^ ·)
        (by have := Finset.mem_range.mp hk; omega : n - k = n - 1 - k + 1),
      Finset.sum_range_reflect (fun j ↦ r ^ (j + 1)) n]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 j) hr1.le
  linarith [Finset.sum_le_sum hterm, Finset.sum_add_distrib (s := Finset.range n)
    (f := (r ^ ·)) (g := fun k ↦ r ^ (n - k)), geom_sum_le_inv_one_sub hr0 hr1 n,
    hrefl.trans (geom_sum_le_inv_one_sub hr0 hr1 n),
    (by ring : (1 : ℝ) / (1 - r) + 1 / (1 - r) = 2 / (1 - r))]

private lemma uniformContinuous_of_local_rpow_bound {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {g : X → E} {δ₀ M α : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 ≤ M) (hα : 0 < α)
    (hg : ∀ x y : X, dist x y < δ₀ → ‖g x - g y‖ ≤ M * dist x y ^ α) : UniformContinuous g := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  have hb : 0 < (ε / 2) / (M + 1) := div_pos (half_pos hε) (by linarith)
  refine ⟨min δ₀ (((ε / 2) / (M + 1)) ^ (1 / α)), lt_min hδ₀ (Real.rpow_pos_of_pos hb (1 / α)),
    fun {x y} hxy ↦ ?_⟩
  have hrpow : dist x y ^ α ≤ (ε / 2) / (M + 1) := by
    refine (Real.rpow_le_rpow dist_nonneg (hxy.le.trans (min_le_right _ _)) hα.le).trans_eq ?_
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [dist_eq_norm]
  exact ((hg x y (hxy.trans_le (min_le_left _ _))).trans
    (mul_le_mul (by linarith) hrpow (Real.rpow_nonneg dist_nonneg α) (by linarith))).trans_lt
    ((mul_div_cancel₀ (ε / 2) (by linarith : M + 1 ≠ 0)).trans_lt (half_lt_self hε))

private lemma holderWith_of_norm_sub_le {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {g : X → E} {C r : ℝ≥0}
    (hg : ∀ x y : X, ‖g x - g y‖ ≤ (C : ℝ) * dist x y ^ (r : ℝ)) : HolderWith C r g := fun x y ↦ by
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, ← dist_nndist, ← dist_nndist, dist_eq_norm]
  exact hg x y

private lemma livsicConst_nonneg {K θ Cφ α : ℝ} (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hCφ : 0 ≤ Cφ) (hα : 0 < α) : 0 ≤ 2 * Cφ * K ^ α / (1 - θ ^ α) :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two hCφ) (Real.rpow_nonneg hK α))
    (sub_pos.mpr (Real.rpow_lt_one hθ0.le hθ1 hα)).le

private lemma norm_birkhoffSum_sub_le_of_le_of_dist_iterate_lt {X E : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup E] {f : X → X} {δ₀ K θ : ℝ}
    (hclose : HasAnosovClosingWith δ₀ K θ f) {φ : X → E} {Cφ α : ℝ} (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0)
    (x₀ : X) {m m' : ℕ} (hmm' : m ≤ m') (hdist : dist (f^[m] x₀) (f^[m'] x₀) < δ₀) :
    ‖birkhoffSum f φ m' x₀ - birkhoffSum f φ m x₀‖ ≤
      (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist (f^[m'] x₀) (f^[m] x₀) ^ α := by
  obtain ⟨_, hK0, hθ0, hθ1, hclose_fn⟩ := hclose
  rcases eq_or_lt_of_le hmm' with rfl | hlt
  · rw [sub_self, norm_zero]
    exact mul_nonneg (livsicConst_nonneg hK0 hθ0 hθ1 hCφ hα) (Real.rpow_nonneg dist_nonneg α)
  · set n := m' - m
    have hn1 : 1 ≤ n := by omega
    have hm'_eq : m + n = m' := Nat.add_sub_of_le hmm'
    set z := f^[m] x₀
    have hzn : f^[n] z = f^[m'] x₀ := by rw [← hm'_eq, add_comm m n, iterate_add_apply]
    obtain ⟨p, hp, hshadow⟩ := hclose_fn z n hn1 (by rw [hzn, dist_comm]; exact hdist)
    have hdiff_sum : birkhoffSum f φ m' x₀ - birkhoffSum f φ m x₀ =
        ∑ k ∈ Finset.range n, (φ (f^[k] z) - φ (f^[k] p)) := by
      have hadd := birkhoffSum_add_right_apply f φ m n x₀
      rw [hm'_eq] at hadd
      rw [show birkhoffSum f φ m' x₀ - birkhoffSum f φ m x₀ = birkhoffSum f φ n z by
          rw [hadd, add_sub_cancel_left],
        ← sub_zero (birkhoffSum f φ n z), ← hper p n hn1 hp, birkhoffSum, birkhoffSum,
        ← Finset.sum_sub_distrib]
    have hterm_bound : ∀ k ∈ Finset.range n, ‖φ (f^[k] z) - φ (f^[k] p)‖ ≤
        (Cφ * K ^ α * dist (f^[n] z) z ^ α) * (θ ^ α) ^ min k (n - k) := fun k hk ↦ by
      have hrpow_dk : dist (f^[k] z) (f^[k] p) ^ α ≤
          K ^ α * (θ ^ α) ^ min k (n - k) * dist (f^[n] z) z ^ α := by
        calc dist (f^[k] z) (f^[k] p) ^ α
            ≤ (K * θ ^ min k (n - k) * dist (f^[n] z) z) ^ α :=
              Real.rpow_le_rpow dist_nonneg (hshadow k (Finset.mem_range.mp hk).le) hα.le
          _ = K ^ α * (θ ^ min k (n - k)) ^ α * dist (f^[n] z) z ^ α := by
              rw [Real.mul_rpow (mul_nonneg hK0 (pow_nonneg hθ0.le _)) dist_nonneg,
                Real.mul_rpow hK0 (pow_nonneg hθ0.le _)]
          _ = K ^ α * (θ ^ α) ^ min k (n - k) * dist (f^[n] z) z ^ α := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, mul_comm _ α, Real.rpow_mul hθ0.le,
                Real.rpow_natCast]
      calc ‖φ (f^[k] z) - φ (f^[k] p)‖
          ≤ Cφ * dist (f^[k] z) (f^[k] p) ^ α := hφ (f^[k] z) (f^[k] p)
        _ ≤ Cφ * (K ^ α * (θ ^ α) ^ min k (n - k) * dist (f^[n] z) z ^ α) :=
            mul_le_mul_of_nonneg_left hrpow_dk hCφ
        _ = (Cφ * K ^ α * dist (f^[n] z) z ^ α) * (θ ^ α) ^ min k (n - k) := by ring
    rw [hdiff_sum]
    calc ‖∑ k ∈ Finset.range n, (φ (f^[k] z) - φ (f^[k] p))‖
        ≤ ∑ k ∈ Finset.range n, ‖φ (f^[k] z) - φ (f^[k] p)‖ := norm_sum_le _ _
      _ ≤ (Cφ * K ^ α * dist (f^[n] z) z ^ α) * ∑ k ∈ Finset.range n, (θ ^ α) ^ min k (n - k) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_bound
      _ ≤ (Cφ * K ^ α * dist (f^[n] z) z ^ α) * (2 / (1 - θ ^ α)) :=
          mul_le_mul_of_nonneg_left
            (sum_pow_min_le (Real.rpow_nonneg hθ0.le α) (Real.rpow_lt_one hθ0.le hθ1 hα) n)
            (mul_nonneg (mul_nonneg hCφ (Real.rpow_nonneg hK0 α)) (Real.rpow_nonneg dist_nonneg α))
      _ = (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist (f^[m'] x₀) (f^[m] x₀) ^ α := by rw [hzn]; ring

/-- **Orbit Birkhoff Hölder Estimate**: under quantitative Anosov closing `(δ₀, K, θ)`, an
`α`-Hölder bound on `φ : X → E`, and vanishing periodic Birkhoff sums, any two iterates `f^[m] x₀`
and `f^[m'] x₀` within distance `δ₀` satisfy `‖birkhoffSum f φ m' x₀ - birkhoffSum f φ m x₀‖ ≤
(2 * Cφ * K ^ α / (1 - θ ^ α)) * dist (f^[m'] x₀) (f^[m] x₀) ^ α`. -/
theorem norm_birkhoffSum_sub_le_of_dist_iterate_lt {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {f : X → X} {δ₀ K θ : ℝ} (hclose : HasAnosovClosingWith δ₀ K θ f)
    {φ : X → E} {Cφ α : ℝ} (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0)
    (x₀ : X) {m m' : ℕ} (hdist : dist (f^[m] x₀) (f^[m'] x₀) < δ₀) :
    ‖birkhoffSum f φ m' x₀ - birkhoffSum f φ m x₀‖ ≤
      (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist (f^[m'] x₀) (f^[m] x₀) ^ α := by
  rcases le_total m m' with hmm' | hm'm
  · exact norm_birkhoffSum_sub_le_of_le_of_dist_iterate_lt hclose hCφ hα hφ hper x₀ hmm' hdist
  · rw [norm_sub_rev, dist_comm]
    exact norm_birkhoffSum_sub_le_of_le_of_dist_iterate_lt hclose hCφ hα hφ hper x₀ hm'm
      (dist_comm (f^[m'] x₀) (f^[m] x₀) ▸ hdist)

/-- Under quantitative Anosov closing and periodic Birkhoff vanishing, coinciding forward iterates
`f^[m] x₀ = f^[m'] x₀` have identical Birkhoff sums `birkhoffSum f φ m x₀ = birkhoffSum f φ m' x₀`.
-/
theorem birkhoffSum_eq_of_iterate_eq_of_hasAnosovClosingWith {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {f : X → X} {δ₀ K θ : ℝ} (hclose : HasAnosovClosingWith δ₀ K θ f)
    {φ : X → E} {Cφ α : ℝ} (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0)
    {x₀ : X} {m m' : ℕ} (heq : f^[m] x₀ = f^[m'] x₀) :
    birkhoffSum f φ m x₀ = birkhoffSum f φ m' x₀ := by
  have hd : dist (f^[m] x₀) (f^[m'] x₀) < δ₀ := by rw [heq, dist_self]; exact hclose.1
  have hle := norm_birkhoffSum_sub_le_of_dist_iterate_lt hclose hCφ hα hφ hper x₀ hd
  rw [heq, dist_self, Real.zero_rpow hα.ne', mul_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private noncomputable def livsicOrbitMap {X E : Type*} [AddCommMonoid E] (f : X → X) (φ : X → E)
    (x₀ : X) (z : range fun n : ℕ ↦ f^[n] x₀) : E := birkhoffSum f φ z.2.choose x₀

private lemma livsicOrbitMap_apply_eq {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {f : X → X} {δ₀ K θ : ℝ} (hclose : HasAnosovClosingWith δ₀ K θ f) {φ : X → E} {Cφ α : ℝ}
    (hCφ : 0 ≤ Cφ) (hα : 0 < α) (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0)
    {x₀ : X} (z : range fun n : ℕ ↦ f^[n] x₀) {m : ℕ} (hm : f^[m] x₀ = z.1) :
    livsicOrbitMap f φ x₀ z = birkhoffSum f φ m x₀ :=
  birkhoffSum_eq_of_iterate_eq_of_hasAnosovClosingWith hclose hCφ hα hφ hper
    (z.2.choose_spec.trans hm.symm)

private lemma uniformContinuous_livsicOrbitMap {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {f : X → X} {δ₀ K θ : ℝ} (hclose : HasAnosovClosingWith δ₀ K θ f)
    {φ : X → E} {Cφ α : ℝ} (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) (x₀ : X) :
    UniformContinuous (livsicOrbitMap f φ x₀) := by
  refine uniformContinuous_of_local_rpow_bound hclose.1
    (livsicConst_nonneg hclose.2.1 hclose.2.2.1 hclose.2.2.2.1 hCφ hα) hα fun z₁ z₂ hz ↦ ?_
  rw [Subtype.dist_eq] at hz ⊢
  obtain ⟨m₁, hm₁⟩ := z₁.2; obtain ⟨m₂, hm₂⟩ := z₂.2
  dsimp only at hm₁ hm₂
  rw [livsicOrbitMap_apply_eq hclose hCφ hα hφ hper z₁ hm₁,
    livsicOrbitMap_apply_eq hclose hCφ hα hφ hper z₂ hm₂, ← hm₁, ← hm₂]
  exact norm_birkhoffSum_sub_le_of_dist_iterate_lt hclose hCφ hα hφ hper x₀
    (by rwa [hm₂, hm₁, dist_comm])

/-- The canonical Livšic transfer function `livsicTransfer f φ x₀ : X → E`, defined at `x : X` as
the topological limit along `Set.range (fun n : ℕ ↦ f^[n] x₀)` of `f^[n] x₀ ↦ birkhoffSum f φ n x₀`.
-/
noncomputable def livsicTransfer {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] (f : X → X) (φ : X → E) (x₀ : X) (x : X) : E :=
  limUnder (comap (Subtype.val : (range fun n : ℕ ↦ f^[n] x₀) → X) (𝓝 x))
    (fun z ↦ birkhoffSum f φ z.2.choose x₀)

lemma livsicTransfer_def {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [AddCommMonoid E]
    (f : X → X) (φ : X → E) (x₀ : X) (x : X) :
    livsicTransfer f φ x₀ x =
      limUnder (comap (Subtype.val : (range fun n : ℕ ↦ f^[n] x₀) → X) (𝓝 x))
        (fun z ↦ birkhoffSum f φ z.2.choose x₀) := rfl

section LivsicTransferProperties
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [CompleteSpace E]
  {f : X → X} {δ₀ K θ : ℝ} {x₀ : X} {φ : X → E} {Cφ α : ℝ}

private lemma livsicTransfer_eq_extend (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    livsicTransfer f φ x₀ = hdense.extend (livsicOrbitMap f φ x₀) := by
  have hu_unif := uniformContinuous_livsicOrbitMap hclose hCφ hα hφ hper x₀
  funext x
  have hne : (comap (Subtype.val : (range fun n : ℕ ↦ f^[n] x₀) → X) (𝓝 x)).NeBot :=
    hdense.isDenseInducing_val.comap_nhds_neBot x
  exact (hdense.extend_spec hu_unif x).limUnder_eq

/-- Uniform continuity of `livsicTransfer f φ x₀` under the hypotheses of Livšic's theorem. -/
theorem uniformContinuous_livsicTransfer (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    UniformContinuous (livsicTransfer f φ x₀) := by
  rw [livsicTransfer_eq_extend hclose hdense hCφ hα hφ hper]
  exact hdense.uniformContinuous_extend (uniformContinuous_livsicOrbitMap hclose hCφ hα hφ hper x₀)

/-- Continuity of `livsicTransfer f φ x₀` under the hypotheses of Livšic's theorem. -/
theorem continuous_livsicTransfer (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    Continuous (livsicTransfer f φ x₀) :=
  (uniformContinuous_livsicTransfer hclose hdense hCφ hα hφ hper).continuous

/-- Along the forward orbit of `x₀`, `livsicTransfer f φ x₀ (f^[m] x₀) = birkhoffSum f φ m x₀`. -/
theorem livsicTransfer_iterate (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) (m : ℕ) :
    livsicTransfer f φ x₀ (f^[m] x₀) = birkhoffSum f φ m x₀ := by
  rw [livsicTransfer_eq_extend hclose hdense hCφ hα hφ hper]
  let z : range fun n : ℕ ↦ f^[n] x₀ := ⟨f^[m] x₀, ⟨m, rfl⟩⟩
  exact (hdense.extend_of_ind (uniformContinuous_livsicOrbitMap hclose hCφ hα hφ hper x₀) z).trans
    (livsicOrbitMap_apply_eq hclose hCφ hα hφ hper z rfl)

/-- Basepoint normalization `livsicTransfer f φ x₀ x₀ = 0`. -/
theorem livsicTransfer_base (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    livsicTransfer f φ x₀ x₀ = 0 := by
  simpa using livsicTransfer_iterate hclose hdense hCφ hα hφ hper 0

/-- Under `Continuous f`, `livsicTransfer f φ x₀` solves the discrete coboundary equation on `X`. -/
theorem isDiscreteCoboundaryWith_livsicTransfer (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    (hCφ : 0 ≤ Cφ) (hα : 0 < α) (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    IsDiscreteCoboundaryWith f φ (livsicTransfer f φ x₀) := by
  have hu := continuous_livsicTransfer hclose hdense hCφ hα hφ hper
  have hφ_cont : Continuous φ :=
    (uniformContinuous_of_local_rpow_bound zero_lt_one hCφ hα fun x y _ ↦ hφ x y).continuous
  have horb : ∀ m : ℕ,
      φ (f^[m] x₀) = livsicTransfer f φ x₀ (f (f^[m] x₀)) - livsicTransfer f φ x₀ (f^[m] x₀) :=
    fun m ↦ by
      rw [← iterate_succ_apply' f m x₀,
        livsicTransfer_iterate hclose hdense hCφ hα hφ hper (m + 1),
        livsicTransfer_iterate hclose hdense hCφ hα hφ hper m,
        birkhoffSum_succ_apply, add_sub_cancel_left]
  exact fun x ↦ closure_minimal (range_subset_iff.mpr horb)
    (isClosed_eq hφ_cont ((hu.comp hf).sub hu)) (hdense x)

/-- Local `α`-Hölder bound on `livsicTransfer f φ x₀` whenever `dist x y < δ₀`. -/
theorem norm_livsicTransfer_sub_le_of_dist_lt (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0)
    {x y : X} (hxy : dist x y < δ₀) :
    ‖livsicTransfer f φ x₀ x - livsicTransfer f φ x₀ y‖ ≤
      (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist x y ^ α := by
  let O := range fun n : ℕ ↦ f^[n] x₀
  let l := (comap (Subtype.val : O → X) (𝓝 x)) ×ˢ (comap (Subtype.val : O → X) (𝓝 y))
  have hl : l.NeBot := prod_neBot.mpr
    ⟨hdense.isDenseInducing_val.comap_nhds_neBot x, hdense.isDenseInducing_val.comap_nhds_neBot y⟩
  have hval : Tendsto (fun q : O × O ↦ (q.1.1, q.2.1)) l (𝓝 (x, y)) :=
    nhds_prod_eq (x := x) (y := y) ▸ Tendsto.prodMap tendsto_comap tendsto_comap
  have hu := continuous_livsicTransfer hclose hdense hCφ hα hφ hper
  have hlhs : Continuous fun p : X × X ↦ ‖livsicTransfer f φ x₀ p.1 - livsicTransfer f φ x₀ p.2‖ :=
    ((hu.comp continuous_fst).sub (hu.comp continuous_snd)).norm
  have hrhs : Continuous fun p : X × X ↦ (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist p.1 p.2 ^ α :=
    continuous_const.mul (continuous_dist.rpow_const fun _ ↦ Or.inr hα.le)
  refine le_of_tendsto_of_tendsto (hlhs.continuousAt.tendsto.comp hval)
    (hrhs.continuousAt.tendsto.comp hval) ((hval.eventually
      ((isOpen_lt continuous_dist continuous_const).mem_nhds hxy)).mono fun q hq ↦ ?_)
  dsimp only [Function.comp_apply]
  obtain ⟨m₁, hm₁⟩ := q.1.2; obtain ⟨m₂, hm₂⟩ := q.2.2
  dsimp only at hm₁ hm₂
  rw [← hm₁, ← hm₂] at hq ⊢
  rw [livsicTransfer_iterate hclose hdense hCφ hα hφ hper m₁,
    livsicTransfer_iterate hclose hdense hCφ hα hφ hper m₂]
  exact norm_birkhoffSum_sub_le_of_dist_iterate_lt hclose hCφ hα hφ hper x₀
    (dist_comm (f^[m₁] x₀) (f^[m₂] x₀) ▸ hq)

/-- **Livšic's Periodic-Orbit Cohomology Theorem** (`List.TFAE` form): periodic Birkhoff vanishing,
`IsContCoboundary f φ`, and existence of a basepoint-normalized locally `α`-Hölder continuous
transfer function are equivalent. -/
theorem livsic_cohomology_tfae (hf : Continuous f) (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α) :
    [∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0,
      IsContCoboundary f φ,
      ∃ u : X → E, Continuous u ∧ u x₀ = 0 ∧ IsDiscreteCoboundaryWith f φ u ∧
        ∀ x y : X, dist x y < δ₀ →
          ‖u x - u y‖ ≤ (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist x y ^ α].TFAE := by
  tfae_have 1 → 3 := fun hper ↦
    ⟨livsicTransfer f φ x₀, continuous_livsicTransfer hclose hdense hCφ hα hφ hper,
      livsicTransfer_base hclose hdense hCφ hα hφ hper,
      isDiscreteCoboundaryWith_livsicTransfer hf hclose hdense hCφ hα hφ hper,
      fun _ _ hxy ↦ norm_livsicTransfer_sub_le_of_dist_lt hclose hdense hCφ hα hφ hper hxy⟩
  tfae_have 3 → 2 := fun ⟨u, hu_cont, _, hu_cob, _⟩ ↦ ⟨u, hu_cont, hu_cob⟩
  tfae_have 2 → 1 := fun hcob p n _ hp ↦ hcob.birkhoffSum_eq_zero_of_isPeriodicPt hp
  tfae_finish

/-- Equivalence between `IsContCoboundary f φ` and periodic Birkhoff vanishing. -/
theorem isContCoboundary_iff_forall_isPeriodicPt_birkhoffSum_eq_zero (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    (hCφ : 0 ≤ Cφ) (hα : 0 < α) (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α) :
    IsContCoboundary f φ ↔
      ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0 :=
  (livsic_cohomology_tfae hf hclose hdense hCφ hα hφ).out 2 1

/-- Equivalence between `IsContCoboundary f φ` and existence of a normalized locally `α`-Hölder
continuous transfer function. -/
theorem isContCoboundary_iff_exists_localHolder (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    (hCφ : 0 ≤ Cφ) (hα : 0 < α) (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α) :
    IsContCoboundary f φ ↔
      ∃ u : X → E, Continuous u ∧ u x₀ = 0 ∧ IsDiscreteCoboundaryWith f φ u ∧
        ∀ x y : X, dist x y < δ₀ →
          ‖u x - u y‖ ≤ (2 * Cφ * K ^ α / (1 - θ ^ α)) * dist x y ^ α :=
  (livsic_cohomology_tfae hf hclose hdense hCφ hα hφ).out 2 3

/-- `HolderWith` specialization of Livšic's periodic-orbit coboundary characterization. -/
theorem isContCoboundary_iff_forall_isPeriodicPt_of_holderWith (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    {Cφ α : ℝ≥0} (hα : 0 < α) (hφ : HolderWith Cφ α φ) :
    IsContCoboundary f φ ↔
      ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0 :=
  isContCoboundary_iff_forall_isPeriodicPt_birkhoffSum_eq_zero hf hclose hdense Cφ.coe_nonneg
    (NNReal.coe_pos.mpr hα) fun x y ↦ by simpa only [dist_eq_norm] using hφ.dist_le x y

/-- Two `α`-Hölder observables `φ, ψ : X → E` are continuously cohomologous under Livšic's
hypotheses if and only if they have equal Birkhoff sums at every periodic point. -/
theorem isContCohomologous_iff_forall_isPeriodicPt_birkhoffSum_eq (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    {ψ : X → E} {Cψ : ℝ} (hCφ : 0 ≤ Cφ) (hCψ : 0 ≤ Cψ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hψ : ∀ x y : X, ‖ψ x - ψ y‖ ≤ Cψ * dist x y ^ α) :
    IsContCohomologous f φ ψ ↔
      ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p →
        birkhoffSum f φ n p = birkhoffSum f ψ n p := by
  have hdiff : ∀ x y : X, ‖(φ - ψ) x - (φ - ψ) y‖ ≤ (Cφ + Cψ) * dist x y ^ α := fun x y ↦ by
    rw [show (φ - ψ) x - (φ - ψ) y = (φ x - φ y) - (ψ x - ψ y) by simp only [Pi.sub_apply]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (hφ x y) (hψ x y)).trans_eq (add_mul Cφ Cψ _).symm)
  rw [isContCohomologous_def,
    isContCoboundary_iff_forall_isPeriodicPt_birkhoffSum_eq_zero hf hclose hdense
      (add_nonneg hCφ hCψ) hα hdiff]
  exact forall₄_congr fun p n _ _ ↦ by rw [birkhoffSum_sub_apply, sub_eq_zero]

/-- `HolderWith` specialization of the two-observable Livšic cohomology criterion. -/
theorem isContCohomologous_iff_forall_isPeriodicPt_of_holderWith (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    {ψ : X → E} {Cφ Cψ α : ℝ≥0} (hα : 0 < α) (hφ : HolderWith Cφ α φ) (hψ : HolderWith Cψ α ψ) :
    IsContCohomologous f φ ψ ↔
      ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p →
        birkhoffSum f φ n p = birkhoffSum f ψ n p :=
  isContCohomologous_iff_forall_isPeriodicPt_birkhoffSum_eq hf hclose hdense Cφ.coe_nonneg
    Cψ.coe_nonneg (NNReal.coe_pos.mpr hα)
    (fun x y ↦ by simpa only [dist_eq_norm] using hφ.dist_le x y)
    (fun x y ↦ by simpa only [dist_eq_norm] using hψ.dist_le x y)
end LivsicTransferProperties

section CompactGlobalHolder
/-- Any continuous map `u : Y → F` on a compact pseudometric space satisfying a local `α`-Hölder
bound at scale `δ₀ > 0` is globally `α`-Hölder on `Y`. -/
theorem exists_holder_of_localHolder_of_compactSpace {Y F : Type*} [PseudoMetricSpace Y]
    [CompactSpace Y] [SeminormedAddCommGroup F] {u : Y → F} (hu : Continuous u) {δ₀ M α : ℝ}
    (hδ₀ : 0 < δ₀) (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hloc : ∀ x y : Y, dist x y < δ₀ → ‖u x - u y‖ ≤ M * dist x y ^ α) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ x y : Y, ‖u x - u y‖ ≤ Cu * dist x y ^ α := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  set B' := max B 0
  have hδpow_pos : 0 < δ₀ ^ α := Real.rpow_pos_of_pos hδ₀ α
  refine ⟨max M (2 * B' / δ₀ ^ α), hM.trans (le_max_left _ _), fun x y ↦ ?_⟩
  rcases lt_or_ge (dist x y) δ₀ with hlt | hge
  · exact (hloc x y hlt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg α))
  · have hu_le : ∀ z : Y, ‖u z‖ ≤ B' := fun z ↦ (hB z (mem_univ z)).trans (le_max_left B 0)
    calc ‖u x - u y‖
        ≤ B' + B' := (norm_sub_le _ _).trans (add_le_add (hu_le x) (hu_le y))
      _ = (2 * B' / δ₀ ^ α) * δ₀ ^ α := by rw [div_mul_cancel₀ _ hδpow_pos.ne']; ring
      _ ≤ max M (2 * B' / δ₀ ^ α) * dist x y ^ α :=
          mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hδ₀.le hge hα) hδpow_pos.le
            ((div_nonneg (mul_nonneg zero_le_two (le_max_right B 0)) hδpow_pos.le).trans
              (le_max_right _ _))

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E] [CompleteSpace E]
  {f : X → X} {δ₀ K θ : ℝ} {x₀ : X} {φ : X → E} {Cφ α : ℝ}

/-- **Global Hölder Promotion of `livsicTransfer` on Compact Spaces**: when `X` is compact and all
periodic Birkhoff sums vanish, `livsicTransfer f φ x₀` is globally `α`-Hölder on `X`. -/
theorem exists_holder_livsicTransfer_of_compactSpace (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) (hCφ : 0 ≤ Cφ) (hα : 0 < α)
    (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧
      ∀ x y : X, ‖livsicTransfer f φ x₀ x - livsicTransfer f φ x₀ y‖ ≤ Cu * dist x y ^ α :=
  exists_holder_of_localHolder_of_compactSpace
    (continuous_livsicTransfer hclose hdense hCφ hα hφ hper) hclose.1
    (livsicConst_nonneg hclose.2.1 hclose.2.2.1 hclose.2.2.2.1 hCφ hα) hα.le
    fun _ _ hxy ↦ norm_livsicTransfer_sub_le_of_dist_lt hclose hdense hCφ hα hφ hper hxy

/-- On a compact metric space under Livšic's hypotheses, any continuous transfer function `u` for an
`α`-Hölder observable `φ` is globally `α`-Hölder on `X`. -/
theorem exists_holder_of_isDiscreteCoboundaryWith_of_compactSpace (hf : Continuous f)
    (hclose : HasAnosovClosingWith δ₀ K θ f) (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀))
    {u : X → E} (hCφ : 0 ≤ Cφ) (hα : 0 < α) (hφ : ∀ x y : X, ‖φ x - φ y‖ ≤ Cφ * dist x y ^ α)
    (hu_cont : Continuous u) (hu_cob : IsDiscreteCoboundaryWith f φ u) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ x y : X, ‖u x - u y‖ ≤ Cu * dist x y ^ α := by
  have hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0 :=
    fun _ _ _ hp ↦ hu_cob.birkhoffSum_eq_zero_of_isPeriodicPt hp
  have hu_norm : (fun x ↦ u x - u x₀) = livsicTransfer f φ x₀ :=
    eq_of_isDiscreteCoboundaryWith_of_dense_of_apply_eq_zero hdense
    (hu_cont.sub continuous_const) (continuous_livsicTransfer hclose hdense hCφ hα hφ hper)
    (hu_cob.sub_const (u x₀))
    (isDiscreteCoboundaryWith_livsicTransfer hf hclose hdense hCφ hα hφ hper)
    (sub_self (u x₀)) (livsicTransfer_base hclose hdense hCφ hα hφ hper)
  obtain ⟨Cu, hCu, hbound⟩ := exists_holder_livsicTransfer_of_compactSpace hclose hdense hCφ hα hφ
    hper
  exact ⟨Cu, hCu, fun x y ↦ by
    rw [show u x - u y = (u x - u x₀) - (u y - u x₀) by abel, congrFun hu_norm x,
      congrFun hu_norm y]; exact hbound x y⟩

/-- `HolderWith` formulation of compact global Hölder promotion for `livsicTransfer f φ x₀`. -/
theorem exists_holderWith_livsicTransfer_of_compactSpace (hclose : HasAnosovClosingWith δ₀ K θ f)
    (hdense : Dense (range fun n : ℕ ↦ f^[n] x₀)) {Cφ α : ℝ≥0} (hα : 0 < α)
    (hφ : HolderWith Cφ α φ)
    (hper : ∀ (p : X) (n : ℕ), 1 ≤ n → IsPeriodicPt f n p → birkhoffSum f φ n p = 0) :
    ∃ Cu : ℝ≥0, HolderWith Cu α (livsicTransfer f φ x₀) := by
  obtain ⟨Cu, hCu, hbound⟩ := exists_holder_livsicTransfer_of_compactSpace hclose hdense
    Cφ.coe_nonneg (NNReal.coe_pos.mpr hα)
    (fun x y ↦ by simpa only [dist_eq_norm] using hφ.dist_le x y) hper
  exact ⟨⟨Cu, hCu⟩, holderWith_of_norm_sub_le hbound⟩
end CompactGlobalHolder

end LivsicTheorem

/-! ### Symmetric dyadic shift metric, Anosov closing realization, and `[Nontrivial]` witnesses -/

section SymmetricShiftMetric
/-- Symmetric dyadic ultrametric distance on `ℤ → A`:
`symmShiftDist x y = sSup (insert 0 ((fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) '' {j | x j ≠ y j}))`. -/
noncomputable def symmShiftDist {A : Type*} (x y : ℤ → A) : ℝ :=
  sSup (insert (0 : ℝ) ((fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) '' {j : ℤ | x j ≠ y j}))

lemma symmShiftDist_def {A : Type*} (x y : ℤ → A) :
    symmShiftDist x y =
      sSup (insert (0 : ℝ) ((fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) '' {j : ℤ | x j ≠ y j})) := rfl

private lemma bddAbove_symmShiftSet {A : Type*} (x y : ℤ → A) :
    BddAbove (insert (0 : ℝ) ((fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) '' {j : ℤ | x j ≠ y j})) := by
  refine ⟨1, ?_⟩; rintro r (rfl | ⟨_, -, rfl⟩)
  · exact zero_le_one
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Self-distance vanishes under `symmShiftDist`. -/
@[simp, grind =] theorem symmShiftDist_self {A : Type*} (x : ℤ → A) : symmShiftDist x x = 0 := by
  simp [symmShiftDist_def]

/-- Symmetry of `symmShiftDist`. -/
theorem symmShiftDist_comm {A : Type*} (x y : ℤ → A) : symmShiftDist x y = symmShiftDist y x := by
  simp only [symmShiftDist_def, ne_comm]

/-- Nonnegativity of `symmShiftDist`. -/
theorem symmShiftDist_nonneg {A : Type*} (x y : ℤ → A) : 0 ≤ symmShiftDist x y :=
  le_csSup (bddAbove_symmShiftSet x y) (mem_insert 0 _)

/-- For `r ≥ 0`, `symmShiftDist x y ≤ r` iff `(1 / 2) ^ j.natAbs ≤ r` whenever `x j ≠ y j`. -/
theorem symmShiftDist_le_iff {A : Type*} {x y : ℤ → A} {r : ℝ} (hr : 0 ≤ r) :
    symmShiftDist x y ≤ r ↔ ∀ j : ℤ, x j ≠ y j → (1 / 2 : ℝ) ^ j.natAbs ≤ r := by
  rw [symmShiftDist_def, csSup_le_iff (bddAbove_symmShiftSet x y) (insert_nonempty 0 _)]
  refine ⟨fun h j hj ↦ h _ (mem_insert_of_mem _ ⟨j, hj, rfl⟩), fun h s hs ↦ ?_⟩
  rcases hs with rfl | ⟨j, hj, rfl⟩
  · exact hr
  · exact h j hj

/-- Lower bound `(1 / 2) ^ j.natAbs ≤ symmShiftDist x y` whenever `x j ≠ y j`. -/
theorem le_symmShiftDist_of_ne {A : Type*} {x y : ℤ → A} {j : ℤ} (hj : x j ≠ y j) :
    (1 / 2 : ℝ) ^ j.natAbs ≤ symmShiftDist x y :=
  le_csSup (bddAbove_symmShiftSet x y) (mem_insert_of_mem _ ⟨j, hj, rfl⟩)

/-- Strong ultrametric inequality `symmShiftDist x z ≤ max (symmShiftDist x y) (symmShiftDist y z)`.
-/
theorem symmShiftDist_ultrametric {A : Type*} (x y z : ℤ → A) :
    symmShiftDist x z ≤ max (symmShiftDist x y) (symmShiftDist y z) := by
  refine (symmShiftDist_le_iff
    ((symmShiftDist_nonneg x y).trans (le_max_left _ _))).mpr fun j hxz ↦ ?_
  by_cases hxy : x j = y j
  · exact (le_symmShiftDist_of_ne fun hyz ↦ hxz (hxy.trans hyz)).trans (le_max_right _ _)
  · exact (le_symmShiftDist_of_ne hxy).trans (le_max_left _ _)

/-- Triangle inequality for `symmShiftDist`. -/
theorem symmShiftDist_triangle {A : Type*} (x y z : ℤ → A) :
    symmShiftDist x z ≤ symmShiftDist x y + symmShiftDist y z :=
  (symmShiftDist_ultrametric x y z).trans
    (max_le_add_of_nonneg (symmShiftDist_nonneg x y) (symmShiftDist_nonneg y z))

/-- Separation property `symmShiftDist x y = 0 ↔ x = y`. -/
@[simp, grind =] theorem symmShiftDist_eq_zero_iff {A : Type*} {x y : ℤ → A} :
    symmShiftDist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ funext fun j ↦ ?_, fun h ↦ h ▸ symmShiftDist_self x⟩
  by_contra hj
  linarith [le_symmShiftDist_of_ne hj, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j.natAbs]

private lemma eq_pow_and_forall_natAbs_lt_eq_of_ne {A : Type*} {x y : ℤ → A} (hne : x ≠ y) :
    ∃ M : ℕ, symmShiftDist x y = (1 / 2 : ℝ) ^ M ∧ ∀ j : ℤ, j.natAbs < M → x j = y j := by
  classical
  have hex : ∃ m : ℕ, ∃ j : ℤ, j.natAbs = m ∧ x j ≠ y j :=
    let ⟨j, hj⟩ := Function.ne_iff.mp hne; ⟨j.natAbs, j, rfl, hj⟩
  set M := Nat.find hex
  obtain ⟨j₀, hj₀_abs, hj₀_ne⟩ := Nat.find_spec hex
  have hlt_eq : ∀ j : ℤ, j.natAbs < M → x j = y j := fun j hjlt ↦ by
    by_contra hjne; exact Nat.find_min hex hjlt ⟨j, rfl, hjne⟩
  refine ⟨M, le_antisymm ((symmShiftDist_le_iff (pow_nonneg (by norm_num) M)).mpr fun j hjne ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      by_contra! hlt; exact hjne (hlt_eq j hlt))) ?_, hlt_eq⟩
  change j₀.natAbs = M at hj₀_abs; rw [← hj₀_abs]; exact le_symmShiftDist_of_ne hj₀_ne

/-- Over a discrete alphabet `A`, open sets for the product topology on `ℤ → A` coincide with
metric-open sets for `symmShiftDist`. -/
theorem isOpen_iff_symmShiftDist {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (s : Set (ℤ → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, symmShiftDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
  · have hmem : s ∈ Filter.pi fun j : ℤ ↦ 𝓝 (x j) := by
      simpa only [nhds_pi] using hs.mem_nhds hx
    obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp hmem
    set N := I.sup Int.natAbs
    refine ⟨(1 / 2 : ℝ) ^ (N + 1), pow_pos (by norm_num) (N + 1), fun y hy ↦ hsub fun j hj ↦ ?_⟩
    have hj_le : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hj
    have hxj_eq : x j = y j := by
      by_contra hjne
      exact absurd ((le_symmShiftDist_of_ne hjne).trans_lt hy) (not_lt_of_ge
        (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_of_le hj_le)).le)
    exact hxj_eq ▸ mem_of_mem_nhds (ht j)
  · obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let I : Finset ℤ := Finset.Icc (- (N : ℤ)) (N : ℤ)
    have hU_open : IsOpen ((I : Set ℤ).pi fun j ↦ {x j}) :=
      isOpen_set_pi I.finite_toSet fun j _ ↦ isOpen_discrete {x j}
    refine mem_of_superset (hU_open.mem_nhds fun j _ ↦ rfl) fun y hy ↦
      hball y (lt_of_le_of_lt ?_ hN)
    refine (symmShiftDist_le_iff (pow_nonneg (by norm_num) N)).mpr fun j hjne ↦ ?_
    have hj_notMem : j ∉ I := fun hjI ↦ hjne (hy j hjI).symm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj_notMem
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N ≤ j.natAbs)

/-- Symmetric dyadic metric space structure on `ℤ → A` over a discrete alphabet `A`, with
`dist = symmShiftDist` and induced topology definitionally equal to the product topology. -/
@[instance_reducible]
noncomputable def symmShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ → A) :=
  MetricSpace.ofDistTopology symmShiftDist symmShiftDist_self symmShiftDist_comm
    symmShiftDist_triangle isOpen_iff_symmShiftDist fun _ _ h ↦ symmShiftDist_eq_zero_iff.mp h

private lemma periodic_ext_of_local_shift_eq {A : Type*} {x : ℤ → A} {n M : ℕ} (hn : 1 ≤ n)
    (hper : ∀ j : ℤ, j.natAbs < M → x (j + (n : ℤ)) = x j) {t : ℤ} (ht_lo : - (M : ℤ) < t)
    (ht_hi : t < (n : ℤ) + (M : ℤ)) : x t = x (t % (n : ℤ)) := by
  have hpos : ∀ m : ℕ, m < n + M → x (m : ℤ) = x ((m : ℤ) % (n : ℤ)) := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm_lt; by_cases hmn : m < n
    · rw [Int.emod_eq_of_lt (Nat.cast_nonneg m) (Nat.cast_lt.mpr hmn)]
    · rw [show (m : ℤ) = ((m - n : ℕ) : ℤ) + (n : ℤ) by omega, hper _ (by omega),
        Int.add_emod_right, ih (m - n) (by omega) (by omega)]
  have hneg : ∀ m : ℕ, m + 1 < M → x (Int.negSucc m) = x (Int.negSucc m % (n : ℤ)) := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm_lt; rw [← hper (Int.negSucc m) hm_lt, ← Int.add_emod_right (Int.negSucc m) (n : ℤ)]
    rcases le_or_gt 0 (Int.negSucc m + (n : ℤ)) with hge0 | hlt0
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hge0; rw [hk]; exact hpos k (by omega)
    · obtain ⟨k, hk⟩ := Int.eq_negSucc_of_lt_zero hlt0; rw [hk]; exact ih k (by omega) (by omega)
  match t with
  | Int.ofNat m => rw [Int.ofNat_eq_natCast] at ht_hi ⊢; exact hpos m (by omega)
  | Int.negSucc m => exact hneg m (by omega)

section SymmShiftClosing
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] symmShiftMetricSpace

/-- Under `Dynamics.symmShiftMetricSpace A`, `Dynamics.twoSidedShift A` is `2`-Lipschitz. -/
theorem lipschitzWith_twoSidedShift_symmShift : LipschitzWith 2 ⇑(twoSidedShift A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change symmShiftDist (twoSidedShift A x) (twoSidedShift A y) ≤ 2 * symmShiftDist x y
  refine (symmShiftDist_le_iff
    (mul_nonneg zero_le_two (symmShiftDist_nonneg x y))).mpr fun j hj ↦ ?_
  have h1 : (1 / 2 : ℝ) ^ (j.natAbs + 1) ≤ (1 / 2 : ℝ) ^ (j + 1).natAbs :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ j.natAbs = 2 * (1 / 2 : ℝ) ^ (j.natAbs + 1) := by rw [pow_succ]; ring
  exact (by linarith : (1 / 2 : ℝ) ^ j.natAbs ≤ 2 * (1 / 2 : ℝ) ^ (j + 1).natAbs).trans
    (mul_le_mul_of_nonneg_left (le_symmShiftDist_of_ne hj) zero_le_two)

/-- Sharp quantitative Anosov closing (`δ₀ = 1`, `K = 1`, `θ = 1 / 2`) for `Dynamics.twoSidedShift`
on `ℤ → A` equipped with `Dynamics.symmShiftMetricSpace A`. -/
theorem hasAnosovClosingWith_one_twoSidedShift :
    HasAnosovClosingWith 1 1 (1 / 2) ⇑(twoSidedShift A) := by
  refine ⟨zero_lt_one, zero_le_one, by norm_num, by norm_num, fun x n hn hlt ↦ ?_⟩
  rcases eq_or_ne ((⇑(twoSidedShift A))^[n] x) x with heq | hne
  · refine ⟨x, heq, fun k _ ↦ ?_⟩
    rw [dist_self]; positivity
  · obtain ⟨M, hdist_eq, hlocal⟩ := eq_pow_and_forall_natAbs_lt_eq_of_ne hne
    change symmShiftDist ((⇑(twoSidedShift A))^[n] x) x < 1 at hlt
    have hM_pos : 1 ≤ M := by
      by_contra! hM0; rw [show M = 0 by omega, pow_zero] at hdist_eq; linarith
    have hlocal' : ∀ j : ℤ, j.natAbs < M → x (j + (n : ℤ)) = x j := fun j hj ↦ by
      simpa only [twoSidedShift_iterate_apply] using hlocal j hj
    let p : ℤ → A := fun t ↦ x (t % (n : ℤ))
    refine ⟨p, funext fun t ↦ by simp only [twoSidedShift_iterate_apply, p, Int.add_emod_right],
      fun k hk ↦ ?_⟩
    change symmShiftDist ((⇑(twoSidedShift A))^[k] x) ((⇑(twoSidedShift A))^[k] p) ≤
      1 * (1 / 2 : ℝ) ^ min k (n - k) * symmShiftDist ((⇑(twoSidedShift A))^[n] x) x
    rw [hdist_eq, one_mul, ← pow_add]
    refine (symmShiftDist_le_iff (pow_nonneg (by norm_num) _)).mpr fun j hjne ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    by_contra! hjlt
    exact hjne (by
      simpa only [twoSidedShift_iterate_apply] using
        periodic_ext_of_local_shift_eq hn hlocal' (t := j + (k : ℤ)) (by omega) (by omega))

/-- Quantitative Anosov closing with `(1, 2, 1 / 2)` for `Dynamics.twoSidedShift A` under
`Dynamics.symmShiftMetricSpace A`. -/
theorem hasAnosovClosingWith_twoSidedShift :
    HasAnosovClosingWith 1 2 (1 / 2) ⇑(twoSidedShift A) :=
  (hasAnosovClosingWith_one_twoSidedShift A).mono zero_lt_one le_rfl one_le_two le_rfl (by norm_num)

/-- `Dynamics.twoSidedShift A` satisfies `HasAnosovClosing` under
`Dynamics.symmShiftMetricSpace A`. -/
theorem hasAnosovClosing_twoSidedShift : HasAnosovClosing ⇑(twoSidedShift A) :=
  (hasAnosovClosingWith_twoSidedShift A).hasAnosovClosing
end SymmShiftClosing

end SymmetricShiftMetric

/-! ### `[Nontrivial]` positive and negative witnesses -/

section NontrivialWitnesses
/-- `[Nontrivial]` positive witness for `HasAnosovClosing` on a compact metric space. -/
theorem exists_nontrivial_hasAnosovClosing :
    ∃ (X : Type) (instM : MetricSpace X), @CompactSpace X instM.toUniformSpace.toTopologicalSpace ∧
      Nontrivial X ∧ ∃ f : X → X, @Continuous X X instM.toUniformSpace.toTopologicalSpace
        instM.toUniformSpace.toTopologicalSpace f ∧
        @HasAnosovClosing X instM.toPseudoMetricSpace f :=
  ⟨ℤ → Bool, symmShiftMetricSpace Bool, Pi.compactSpace, inferInstance,
    ⇑(twoSidedShift Bool), (twoSidedShift Bool).continuous, hasAnosovClosing_twoSidedShift Bool⟩

/-- Unit translation `x ↦ x + 1` on `ℝ` fails `HasAnosovClosingWith δ₀ K θ` whenever `δ₀ > 1`. -/
theorem not_hasAnosovClosingWith_add_one_of_one_lt {δ₀ K θ : ℝ} (hδ₀ : 1 < δ₀) :
    ¬ HasAnosovClosingWith δ₀ K θ (fun x : ℝ ↦ x + 1) := by
  rintro ⟨_, _, _, _, hclose⟩
  obtain ⟨p, hp, -⟩ := hclose 0 1 le_rfl (by simpa [Real.dist_eq] using hδ₀)
  have hp' : p + 1 = p := hp
  linarith

/-- Slow-drift map `x ↦ x + 1 / (|x| + 1)` on `ℝ` fails `HasAnosovClosing` at every scale. -/
theorem not_hasAnosovClosing_add_inv_abs_add_one :
    ¬ HasAnosovClosing (fun x : ℝ ↦ x + 1 / (|x| + 1)) := by
  rintro ⟨δ₀, _, _, hδ₀, _, _, _, hclose⟩
  set x : ℝ := 1 / δ₀ + 1
  have hd : dist (((fun y : ℝ ↦ y + 1 / (|y| + 1))^[1]) x) x < δ₀ := by
    change |x + 1 / (|x| + 1) - x| < δ₀
    have hden : 0 < x + 1 := by positivity
    rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < x), abs_of_pos (one_div_pos.mpr hden),
      div_lt_iff₀ hden]
    nlinarith [mul_one_div_cancel hδ₀.ne']
  obtain ⟨p, hp, -⟩ := hclose x 1 le_rfl hd
  linarith [show p + 1 / (|p| + 1) = p from hp, one_div_pos.mpr (by positivity : (0 : ℝ) < |p| + 1)]

/-- `[Nontrivial]` negative witness for `HasAnosovClosing` on `ℝ`. -/
theorem exists_nontrivial_not_hasAnosovClosing :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ HasAnosovClosing f :=
  ⟨fun x : ℝ ↦ x + 1 / (|x| + 1),
    continuous_id.add (continuous_const.div (continuous_abs.add continuous_const)
      fun _ ↦ by positivity),
    not_hasAnosovClosing_add_inv_abs_add_one⟩

/-- `[Nontrivial]` positive witness for `IsContCoboundary` on `ℝ`: `x ↦ 2 * x + 1` along `x + 1`. -/
theorem exists_nontrivial_isContCoboundary :
    ∃ (f φ : ℝ → ℝ), Continuous f ∧ φ ≠ 0 ∧ IsContCoboundary f φ := by
  refine ⟨fun x ↦ x + 1, fun x ↦ 2 * x + 1, continuous_id.add continuous_const, ?_,
    ⟨fun x : ℝ ↦ x ^ 2, continuous_pow 2, fun x ↦ by ring⟩⟩
  intro h0; have hval := congrFun h0 0; norm_num at hval

/-- Any nonzero constant observable `fun _ ↦ c` fails `IsDiscreteCoboundary` for `id : X → X`. -/
theorem not_isDiscreteCoboundary_const_of_ne_zero {X G : Type*} [Nonempty X] [AddCommGroup G]
    {c : G} (hc : c ≠ 0) : ¬ IsDiscreteCoboundary (id : X → X) (fun _ ↦ c) := by
  rintro ⟨u, hu⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx := hu x₀; rw [id_eq, sub_self] at hx; exact hc hx

/-- Any nonzero constant observable `fun _ ↦ c` fails `IsDiscreteCoboundaryWith` for `id : X → X`
and any transfer function `u : X → G`. -/
theorem not_isDiscreteCoboundaryWith_const_of_ne_zero {X G : Type*} [Nonempty X] [AddCommGroup G]
    {c : G} (hc : c ≠ 0) (u : X → G) :
    ¬ IsDiscreteCoboundaryWith (id : X → X) (fun _ ↦ c) u :=
  fun hu ↦ not_isDiscreteCoboundary_const_of_ne_zero hc ⟨u, hu⟩

/-- `[Nontrivial]` negative witness for `IsDiscreteCoboundaryWith` on `ℝ`. -/
theorem exists_nontrivial_not_isDiscreteCoboundaryWith :
    ∃ (f φ u : ℝ → ℝ), Continuous f ∧ Continuous φ ∧ Continuous u ∧
      ¬ IsDiscreteCoboundaryWith f φ u :=
  ⟨id, fun _ ↦ 1, 0, continuous_id, continuous_const, continuous_const,
    not_isDiscreteCoboundaryWith_const_of_ne_zero one_ne_zero 0⟩

/-- `[Nontrivial]` negative witness for `IsDiscreteCoboundary` on `ℝ`. -/
theorem exists_nontrivial_not_isDiscreteCoboundary :
    ∃ (f φ : ℝ → ℝ), Continuous f ∧ Continuous φ ∧ ¬ IsDiscreteCoboundary f φ :=
  ⟨id, fun _ ↦ 1, continuous_id, continuous_const,
    not_isDiscreteCoboundary_const_of_ne_zero one_ne_zero⟩

/-- `[Nontrivial]` negative witness for `IsContCoboundary` on `ℝ`. -/
theorem exists_nontrivial_not_isContCoboundary :
    ∃ (f φ : ℝ → ℝ), Continuous f ∧ Continuous φ ∧ ¬ IsContCoboundary f φ :=
  ⟨id, fun _ ↦ 1, continuous_id, continuous_const,
    fun h ↦ not_isDiscreteCoboundary_const_of_ne_zero one_ne_zero h.isDiscreteCoboundary⟩

/-- `[Nontrivial]` negative witness for `IsContCohomologous` on `ℝ`: the constant observables `1`
and `0` are not continuously cohomologous under `id : ℝ → ℝ`. -/
theorem exists_nontrivial_not_isContCohomologous :
    ∃ (f φ ψ : ℝ → ℝ), Continuous f ∧ Continuous φ ∧ Continuous ψ ∧ ¬ IsContCohomologous f φ ψ :=
  ⟨id, fun _ ↦ 1, 0, continuous_id, continuous_const, continuous_const, fun h ↦ by
    rw [isContCohomologous_iff, sub_zero] at h
    exact not_isDiscreteCoboundary_const_of_ne_zero one_ne_zero h.isDiscreteCoboundary⟩
end NontrivialWitnesses

end Dynamics
