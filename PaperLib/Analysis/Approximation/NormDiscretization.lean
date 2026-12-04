module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact $L^2$-Norm Discretization of Function Subspaces

This module develops Marcinkiewicz exact $L^2$-norm discretization infrastructure for real function
subspaces `X : Submodule ℝ (α → ℝ)` over a measurable space `(α, μ)` and sample domain
`Ω : Set α`. An `m`-point exact $L^2$ discretization on `Ω` reproduces $\int f^2 \, \mathrm{d}\mu$
for every `f ∈ X` as $\sum_{j=0}^{m-1} w_j f(\xi_j)^2$ at nodes $\xi_j \in \Omega$, either with
signed real weights (`PaperLib.Approximation.AdmitsExactL2Discretization`) or nonnegative weights
(`PaperLib.Approximation.AdmitsNonnegExactL2Discretization`), alongside injective-node variants and
guarded discretization numbers.

## Main declarations

* `PaperLib.Approximation.AdmitsExactL2Discretization`,
  `PaperLib.Approximation.admitsExactL2Discretization_def`,
  `PaperLib.Approximation.admitsExactL2Discretization_iff`,
  `PaperLib.Approximation.AdmitsNonnegExactL2Discretization`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_def`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_iff`,
  `PaperLib.Approximation.AdmitsExactL2DiscretizationInj`,
  `PaperLib.Approximation.admitsExactL2DiscretizationInj_def`,
  `PaperLib.Approximation.admitsExactL2DiscretizationInj_iff`,
  `PaperLib.Approximation.AdmitsNonnegExactL2DiscretizationInj`,
  `PaperLib.Approximation.admitsNonnegExactL2DiscretizationInj_def`,
  `PaperLib.Approximation.admitsNonnegExactL2DiscretizationInj_iff`,
  `PaperLib.Approximation.exactL2DiscretizationNumber`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_def`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_def`: predicates and minimal node
  counts.
* `PaperLib.Approximation.AdmitsNonnegExactL2Discretization.admitsExactL2Discretization`,
  `PaperLib.Approximation.AdmitsExactL2DiscretizationInj.admitsExactL2Discretization`,
  `PaperLib.Approximation.AdmitsNonnegExactL2DiscretizationInj.admitsNonnegExactL2Discretization`,
  `PaperLib.Approximation.AdmitsNonnegExactL2DiscretizationInj.admitsExactL2DiscretizationInj`,
  `PaperLib.Approximation.AdmitsExactL2Discretization.mono_domain`,
  `PaperLib.Approximation.AdmitsNonnegExactL2Discretization.mono_domain`,
  `PaperLib.Approximation.AdmitsExactL2Discretization.mono_subspace`,
  `PaperLib.Approximation.AdmitsNonnegExactL2Discretization.mono_subspace`,
  `PaperLib.Approximation.AdmitsExactL2Discretization.mono_card`,
  `PaperLib.Approximation.AdmitsNonnegExactL2Discretization.mono_card`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_bot_zero`: monotonicity, padding, and
  `⊥`.
* `PaperLib.Approximation.AdmitsExactL2Discretization.exists_injective_le`,
  `PaperLib.Approximation.AdmitsNonnegExactL2Discretization.exists_injective_le`,
  `PaperLib.Approximation.AdmitsExactL2DiscretizationInj.mono_card`,
  `PaperLib.Approximation.AdmitsNonnegExactL2DiscretizationInj.mono_card`,
  `PaperLib.Approximation.admitsExactL2DiscretizationInj_iff_of_infinite`,
  `PaperLib.Approximation.admitsNonnegExactL2DiscretizationInj_iff_of_infinite`,
  `PaperLib.Approximation.sInf_admitsExactL2DiscretizationInj_eq`,
  `PaperLib.Approximation.sInf_admitsNonnegExactL2DiscretizationInj_eq`: node merging and
  injective-node API.
* `PaperLib.Approximation.exactL2DiscretizationNumber_le`,
  `PaperLib.Approximation.admitsExactL2Discretization_exactL2DiscretizationNumber`,
  `PaperLib.Approximation.admitsExactL2DiscretizationInj_exactL2DiscretizationNumber`,
  `PaperLib.Approximation.le_exactL2DiscretizationNumber`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_eq_iff`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_le`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber`,
  `PaperLib.Approximation.admitsNonnegExactL2DiscretizationInj_nonnegExactL2DiscretizationNumber`,
  `PaperLib.Approximation.le_nonnegExactL2DiscretizationNumber`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_eq_iff`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_le_nonnegExactL2DiscretizationNumber`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_eq_of_admitsNonneg`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_anti_domain`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_anti_domain`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_mono_subspace`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_mono_subspace`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_bot`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_bot`: guarded discretization-number
  calculus.
* `PaperLib.Approximation.card_le_of_linearIndependent_of_admitsExactL2Discretization`,
  `PaperLib.Approximation.finite_of_admitsExactL2Discretization`,
  `PaperLib.Approximation.finrank_le_of_admitsExactL2Discretization`,
  `PaperLib.Approximation.finrank_le_exactL2DiscretizationNumber`,
  `PaperLib.Approximation.finrank_le_nonnegExactL2DiscretizationNumber`: dimension lower bounds.
* `PaperLib.Approximation.not_admitsExactL2Discretization_zero_span_const_one`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_one_span_const_one`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_span_const_one`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_span_const_one`,
  `PaperLib.Approximation.admitsNonnegExactL2Discretization_two_span_affine`,
  `PaperLib.Approximation.not_admitsExactL2Discretization_one_span_affine`,
  `PaperLib.Approximation.exactL2DiscretizationNumber_span_affine`,
  `PaperLib.Approximation.nonnegExactL2DiscretizationNumber_span_affine`: `(0, 1)` Lebesgue
  witnesses.
-/

public section

open MeasureTheory

namespace PaperLib.Approximation

/-! ### Definitions -/

section Definitions

variable {α : Type*} [MeasurableSpace α]

/-- Exact `m`-point $L^2$-norm discretization predicate on `Ω : Set α`, `μ : Measure α`, and
`X : Submodule ℝ (α → ℝ)`: there exist `ξ : Fin m → α` in `Ω` and `w : Fin m → ℝ` reproducing
`∫ x, (f x) ^ 2 ∂μ` for every `f ∈ X`. -/
def AdmitsExactL2Discretization (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ))
    (m : ℕ) : Prop :=
  ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
    (∀ j, ξ j ∈ Ω) ∧ ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2

/-- Definitional unfolding for `PaperLib.Approximation.AdmitsExactL2Discretization`. -/
theorem admitsExactL2Discretization_def (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ))
    (m : ℕ) : AdmitsExactL2Discretization Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      (∀ j, ξ j ∈ Ω) ∧ ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

@[grind =]
theorem admitsExactL2Discretization_iff {Ω : Set α} {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    {m : ℕ} : AdmitsExactL2Discretization Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      (∀ j, ξ j ∈ Ω) ∧ ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

/-- Exact `m`-point $L^2$-norm discretization predicate with nonnegative weights `0 ≤ w j`. -/
def AdmitsNonnegExactL2Discretization (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ))
    (m : ℕ) : Prop :=
  ∃ (ξ : Fin m → α) (w : Fin m → ℝ), (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
    ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2

/-- Definitional unfolding for `PaperLib.Approximation.AdmitsNonnegExactL2Discretization`. -/
theorem admitsNonnegExactL2Discretization_def (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) (m : ℕ) :
    AdmitsNonnegExactL2Discretization Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

@[grind =]
theorem admitsNonnegExactL2Discretization_iff {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} :
    AdmitsNonnegExactL2Discretization Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

/-- Injective-node exact `m`-point $L^2$-norm discretization predicate (`Function.Injective ξ`). -/
def AdmitsExactL2DiscretizationInj (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ))
    (m : ℕ) : Prop :=
  ∃ (ξ : Fin m → α) (w : Fin m → ℝ), Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧
    ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2

/-- Definitional unfolding for `PaperLib.Approximation.AdmitsExactL2DiscretizationInj`. -/
theorem admitsExactL2DiscretizationInj_def (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) (m : ℕ) :
    AdmitsExactL2DiscretizationInj Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

@[grind =]
theorem admitsExactL2DiscretizationInj_iff {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} :
    AdmitsExactL2DiscretizationInj Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

/-- Injective-node exact `m`-point $L^2$-norm discretization predicate with nonnegative weights. -/
def AdmitsNonnegExactL2DiscretizationInj (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ))
    (m : ℕ) : Prop :=
  ∃ (ξ : Fin m → α) (w : Fin m → ℝ), Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
    ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2

/-- Definitional unfolding for `PaperLib.Approximation.AdmitsNonnegExactL2DiscretizationInj`. -/
theorem admitsNonnegExactL2DiscretizationInj_def (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) (m : ℕ) :
    AdmitsNonnegExactL2DiscretizationInj Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

@[grind =]
theorem admitsNonnegExactL2DiscretizationInj_iff {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} :
    AdmitsNonnegExactL2DiscretizationInj Ω μ X m ↔ ∃ (ξ : Fin m → α) (w : Fin m → ℝ),
      Function.Injective ξ ∧ (∀ j, ξ j ∈ Ω) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := Iff.rfl

/-- Minimal node count admitting an exact $L^2$-norm discretization of `X` on `(Ω, μ)`.
Quantitative lemmas carry `∃ m, AdmitsExactL2Discretization Ω μ X m` to guard `sInf ∅ = 0`. -/
noncomputable def exactL2DiscretizationNumber (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) : ℕ :=
  sInf { m : ℕ | AdmitsExactL2Discretization Ω μ X m }

/-- Definitional formula for `PaperLib.Approximation.exactL2DiscretizationNumber`. -/
theorem exactL2DiscretizationNumber_def (Ω : Set α) (μ : Measure α) (X : Submodule ℝ (α → ℝ)) :
    exactL2DiscretizationNumber Ω μ X = sInf { m : ℕ | AdmitsExactL2Discretization Ω μ X m } := by
  rfl

/-- Minimal node count admitting a nonnegative-weight exact $L^2$-norm discretization of `X` on
`(Ω, μ)`. Quantitative lemmas carry `∃ m, AdmitsNonnegExactL2Discretization Ω μ X m`. -/
noncomputable def nonnegExactL2DiscretizationNumber (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) : ℕ :=
  sInf { m : ℕ | AdmitsNonnegExactL2Discretization Ω μ X m }

/-- Definitional formula for `PaperLib.Approximation.nonnegExactL2DiscretizationNumber`. -/
theorem nonnegExactL2DiscretizationNumber_def (Ω : Set α) (μ : Measure α)
    (X : Submodule ℝ (α → ℝ)) : nonnegExactL2DiscretizationNumber Ω μ X =
      sInf { m : ℕ | AdmitsNonnegExactL2Discretization Ω μ X m } := by
  rfl

end Definitions

/-! ### Implications, Monotonicity, and Padding -/

section Monotonicity

variable {α : Type*} [MeasurableSpace α]

/-- A nonnegative exact $L^2$ discretization is an exact $L^2$ discretization. -/
theorem AdmitsNonnegExactL2Discretization.admitsExactL2Discretization {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (h : AdmitsNonnegExactL2Discretization Ω μ X m) :
    AdmitsExactL2Discretization Ω μ X m := by
  rcases h with ⟨ξ, w, hξ, -, hquad⟩; exact ⟨ξ, w, hξ, hquad⟩

/-- An injective-node exact $L^2$ discretization is an exact $L^2$ discretization. -/
theorem AdmitsExactL2DiscretizationInj.admitsExactL2Discretization {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (h : AdmitsExactL2DiscretizationInj Ω μ X m) :
    AdmitsExactL2Discretization Ω μ X m := by
  rcases h with ⟨ξ, w, -, hξ, hquad⟩; exact ⟨ξ, w, hξ, hquad⟩

/-- An injective-node nonnegative exact $L^2$ discretization is a nonnegative exact $L^2$
discretization. -/
theorem AdmitsNonnegExactL2DiscretizationInj.admitsNonnegExactL2Discretization {Ω : Set α}
    {μ : Measure α} {X : Submodule ℝ (α → ℝ)} {m : ℕ}
    (h : AdmitsNonnegExactL2DiscretizationInj Ω μ X m) :
    AdmitsNonnegExactL2Discretization Ω μ X m := by
  rcases h with ⟨ξ, w, -, hξ, hw, hquad⟩; exact ⟨ξ, w, hξ, hw, hquad⟩

/-- An injective-node nonnegative exact $L^2$ discretization is an injective-node exact $L^2$
discretization. -/
theorem AdmitsNonnegExactL2DiscretizationInj.admitsExactL2DiscretizationInj {Ω : Set α}
    {μ : Measure α} {X : Submodule ℝ (α → ℝ)} {m : ℕ}
    (h : AdmitsNonnegExactL2DiscretizationInj Ω μ X m) :
    AdmitsExactL2DiscretizationInj Ω μ X m := by
  rcases h with ⟨ξ, w, hinj, hξ, -, hquad⟩; exact ⟨ξ, w, hinj, hξ, hquad⟩

/-- Enlarging the sample domain preserves exact $L^2$ discretization. -/
theorem AdmitsExactL2Discretization.mono_domain {Ω₁ Ω₂ : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (hsub : Ω₁ ⊆ Ω₂)
    (h : AdmitsExactL2Discretization Ω₁ μ X m) : AdmitsExactL2Discretization Ω₂ μ X m := by
  rcases h with ⟨ξ, w, hξ, hquad⟩; exact ⟨ξ, w, fun j ↦ hsub (hξ j), hquad⟩

/-- Enlarging the sample domain preserves nonnegative exact $L^2$ discretization. -/
theorem AdmitsNonnegExactL2Discretization.mono_domain {Ω₁ Ω₂ : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (hsub : Ω₁ ⊆ Ω₂)
    (h : AdmitsNonnegExactL2Discretization Ω₁ μ X m) :
    AdmitsNonnegExactL2Discretization Ω₂ μ X m := by
  rcases h with ⟨ξ, w, hξ, hw, hquad⟩; exact ⟨ξ, w, fun j ↦ hsub (hξ j), hw, hquad⟩

/-- Shrinking the function subspace preserves exact $L^2$ discretization. -/
theorem AdmitsExactL2Discretization.mono_subspace {Ω : Set α} {μ : Measure α}
    {X₁ X₂ : Submodule ℝ (α → ℝ)} {m : ℕ} (hsub : X₁ ≤ X₂)
    (h : AdmitsExactL2Discretization Ω μ X₂ m) : AdmitsExactL2Discretization Ω μ X₁ m := by
  rcases h with ⟨ξ, w, hξ, hquad⟩; exact ⟨ξ, w, hξ, fun f hf ↦ hquad f (hsub hf)⟩

/-- Shrinking the function subspace preserves nonnegative exact $L^2$ discretization. -/
theorem AdmitsNonnegExactL2Discretization.mono_subspace {Ω : Set α} {μ : Measure α}
    {X₁ X₂ : Submodule ℝ (α → ℝ)} {m : ℕ} (hsub : X₁ ≤ X₂)
    (h : AdmitsNonnegExactL2Discretization Ω μ X₂ m) :
    AdmitsNonnegExactL2Discretization Ω μ X₁ m := by
  rcases h with ⟨ξ, w, hξ, hw, hquad⟩; exact ⟨ξ, w, hξ, hw, fun f hf ↦ hquad f (hsub hf)⟩

private def padTuple {β : Type*} {m m' : ℕ} (hm : m ≤ m') (f : Fin m → β)
    (g : Fin (m' - m) → β) : Fin m' → β :=
  Fin.append f g ∘ finCongr (Nat.add_sub_of_le hm).symm

private lemma padTuple_mem {β : Type*} {Ω : Set β} {m m' : ℕ} (hm : m ≤ m')
    {ξ : Fin m → β} {η : Fin (m' - m) → β} (hξ : ∀ j, ξ j ∈ Ω) (hη : ∀ i, η i ∈ Ω) :
    ∀ j, padTuple hm ξ η j ∈ Ω := fun j ↦ by
  dsimp only [padTuple, Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) (finCongr (Nat.add_sub_of_le hm).symm j)
  · simpa using hξ i
  · simpa using hη i

private lemma padTuple_nonneg {m m' : ℕ} (hm : m ≤ m') {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) : ∀ j, 0 ≤ padTuple hm w (fun _ ↦ 0) j := fun j ↦ by
  dsimp only [padTuple, Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) (finCongr (Nat.add_sub_of_le hm).symm j)
  · simpa using hw i
  · simp

private lemma sum_padTuple_zero {β : Type*} {m m' : ℕ} (hm : m ≤ m')
    (ξ : Fin m → β) (η : Fin (m' - m) → β) (w : Fin m → ℝ) (f : β → ℝ) :
    ∑ j : Fin m', padTuple hm w (fun _ ↦ 0) j * (f (padTuple hm ξ η j)) ^ 2 =
      ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := by
  dsimp only [padTuple, Function.comp_apply]
  rw [Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hm).symm) _
      (fun i ↦ Fin.append w (fun _ ↦ 0) i * (f (Fin.append ξ η i)) ^ 2) (fun _ ↦ rfl),
    Fin.sum_univ_add]
  have hleft : (∑ i : Fin m, Fin.append w (fun _ ↦ 0) (Fin.castAdd (m' - m) i) *
      (f (Fin.append ξ η (Fin.castAdd (m' - m) i))) ^ 2) =
      ∑ i : Fin m, w i * (f (ξ i)) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp
  have hright : (∑ i : Fin (m' - m), Fin.append w (fun _ ↦ 0) (Fin.natAdd m i) *
      (f (Fin.append ξ η (Fin.natAdd m i))) ^ 2) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hleft, hright, add_zero]

/-- On a nonempty domain, padding extra nodes with weight `0` gives monotonicity of
`PaperLib.Approximation.AdmitsExactL2Discretization` in the node count. -/
theorem AdmitsExactL2Discretization.mono_card {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m m' : ℕ} (hΩ : Ω.Nonempty) (hm : m ≤ m')
    (h : AdmitsExactL2Discretization Ω μ X m) : AdmitsExactL2Discretization Ω μ X m' := by
  rcases hΩ with ⟨x₀, hx₀⟩; rcases h with ⟨ξ, w, hξ, hquad⟩
  refine ⟨padTuple hm ξ (fun _ ↦ x₀), padTuple hm w (fun _ ↦ 0),
    padTuple_mem hm hξ (fun _ ↦ hx₀), fun f hf ↦ ?_⟩
  rw [hquad f hf, sum_padTuple_zero]

/-- On a nonempty domain, padding extra nodes with weight `0` gives monotonicity of
`PaperLib.Approximation.AdmitsNonnegExactL2Discretization` in the node count. -/
theorem AdmitsNonnegExactL2Discretization.mono_card {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m m' : ℕ} (hΩ : Ω.Nonempty) (hm : m ≤ m')
    (h : AdmitsNonnegExactL2Discretization Ω μ X m) :
    AdmitsNonnegExactL2Discretization Ω μ X m' := by
  rcases hΩ with ⟨x₀, hx₀⟩; rcases h with ⟨ξ, w, hξ, hw, hquad⟩
  refine ⟨padTuple hm ξ (fun _ ↦ x₀), padTuple hm w (fun _ ↦ 0),
    padTuple_mem hm hξ (fun _ ↦ hx₀), padTuple_nonneg hm hw, fun f hf ↦ ?_⟩
  rw [hquad f hf, sum_padTuple_zero]

/-- The trivial zero subspace `⊥` admits a `0`-point nonnegative exact $L^2$ discretization. -/
theorem admitsNonnegExactL2Discretization_bot_zero (Ω : Set α) (μ : Measure α) :
    AdmitsNonnegExactL2Discretization Ω μ ⊥ 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun f hf ↦ ?_⟩
  rw [(Submodule.mem_bot ℝ).mp hf]; simp

end Monotonicity

/-! ### Node Merging and Injective-Node Equivalence -/

section InjectiveNodes

variable {α : Type*} [MeasurableSpace α]

private lemma exists_injective_quadrature_le {α : Type*} (Ω : Set α) {m : ℕ}
    (ξ : Fin m → α) (w : Fin m → ℝ) (hξ : ∀ j, ξ j ∈ Ω) :
    ∃ (m' : ℕ) (_ : m' ≤ m) (ξ' : Fin m' → α) (w' : Fin m' → ℝ),
      Function.Injective ξ' ∧ (∀ i, ξ' i ∈ Ω) ∧ ((∀ j, 0 ≤ w j) → ∀ i, 0 ≤ w' i) ∧
      ∀ f : α → ℝ, ∑ i : Fin m', w' i * (f (ξ' i)) ^ 2 = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := by
  classical
  let S : Finset α := Finset.univ.image ξ
  let m' : ℕ := S.card
  have hm' : m' ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
  let e : Fin m' ≃ S := S.equivFin.symm
  let ξ' : Fin m' → α := fun i ↦ (e i).1
  let w' : Fin m' → ℝ := fun i ↦ ∑ j : Fin m, if ξ j = ξ' i then w j else 0
  have hinj : Function.Injective ξ' := Subtype.val_injective.comp e.injective
  have hξ' : ∀ i, ξ' i ∈ Ω := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (e i).2
    have hmem : ξ' i = ξ j := hj.symm
    rw [hmem]; exact hξ j
  have hw' : (∀ j, 0 ≤ w j) → ∀ i, 0 ≤ w' i := fun hw i ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl]
  refine ⟨m', hm', ξ', w', hinj, hξ', hw', fun f ↦ ?_⟩
  calc
    ∑ i : Fin m', w' i * (f (ξ' i)) ^ 2
        = ∑ i : Fin m', ∑ j : Fin m, (if ξ j = ξ' i then w j else 0) * (f (ξ' i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : Fin m', ∑ j : Fin m, if ξ j = ξ' i then w j * (f (ξ j)) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hij <;> [rw [hij]; rw [zero_mul]]
    _ = ∑ j : Fin m, ∑ i : Fin m', if ξ j = ξ' i then w j * (f (ξ j)) ^ 2 else 0 :=
          Finset.sum_comm
    _ = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          let i₀ : Fin m' := e.symm ⟨ξ j, Finset.mem_image_of_mem ξ (Finset.mem_univ j)⟩
          have hi₀ : ξ' i₀ = ξ j := by simp [ξ', i₀]
          have hcongr : (∑ i : Fin m', if ξ j = ξ' i then w j * (f (ξ j)) ^ 2 else 0) =
              ∑ i : Fin m', if i = i₀ then w j * (f (ξ j)) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hiff : ξ j = ξ' i ↔ i = i₀ := by
              rw [← hi₀]; exact ⟨fun h ↦ (hinj h).symm, fun h ↦ h ▸ rfl⟩
            simp [hiff]
          rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]

/-- Merging coinciding nodes produces an injective-node exact $L^2$ discretization using at most
`m` nodes. -/
theorem AdmitsExactL2Discretization.exists_injective_le {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (h : AdmitsExactL2Discretization Ω μ X m) :
    ∃ m' ≤ m, AdmitsExactL2DiscretizationInj Ω μ X m' := by
  rcases h with ⟨ξ, w, hξ, hquad⟩
  obtain ⟨m', hm', ξ', w', hinj, hξ', -, hsum⟩ := exists_injective_quadrature_le Ω ξ w hξ
  exact ⟨m', hm', ξ', w', hinj, hξ', fun f hf ↦ (hquad f hf).trans (hsum f).symm⟩

/-- Merging coinciding nodes by summing nonnegative weights produces an injective-node nonnegative
exact $L^2$ discretization using at most `m` nodes. -/
theorem AdmitsNonnegExactL2Discretization.exists_injective_le {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (h : AdmitsNonnegExactL2Discretization Ω μ X m) :
    ∃ m' ≤ m, AdmitsNonnegExactL2DiscretizationInj Ω μ X m' := by
  rcases h with ⟨ξ, w, hξ, hw, hquad⟩
  obtain ⟨m', hm', ξ', w', hinj, hξ', hw', hsum⟩ := exists_injective_quadrature_le Ω ξ w hξ
  exact ⟨m', hm', ξ', w', hinj, hξ', hw' hw, fun f hf ↦ (hquad f hf).trans (hsum f).symm⟩

private lemma exists_injective_quadrature_pad {α : Type*} {Ω : Set α} (hΩ : Ω.Infinite)
    {m m' : ℕ} (hm : m ≤ m') (ξ : Fin m → α) (w : Fin m → ℝ)
    (hinj : Function.Injective ξ) (hξ : ∀ j, ξ j ∈ Ω) :
    ∃ (ξ' : Fin m' → α) (w' : Fin m' → ℝ), Function.Injective ξ' ∧ (∀ j, ξ' j ∈ Ω) ∧
      ((∀ j, 0 ≤ w j) → ∀ j, 0 ≤ w' j) ∧
      ∀ f : α → ℝ, ∑ j : Fin m', w' j * (f (ξ' j)) ^ 2 = ∑ j : Fin m, w j * (f (ξ j)) ^ 2 := by
  have hdiffInf : (Ω \ Set.range ξ).Infinite := hΩ.sdiff (Set.finite_range ξ)
  have : Infinite ↑(Ω \ Set.range ξ) := hdiffInf.to_subtype
  let ηEmb : ℕ ↪ ↑(Ω \ Set.range ξ) := Infinite.natEmbedding ↑(Ω \ Set.range ξ)
  let η : Fin (m' - m) → α := fun i ↦ (ηEmb i.1).1
  have hηInj : Function.Injective η :=
    Subtype.val_injective.comp (ηEmb.injective.comp Fin.val_injective)
  have hηMem : ∀ i, η i ∈ Ω \ Set.range ξ := fun i ↦ (ηEmb i.1).2
  have hdisj : ∀ i j, ξ i ≠ η j := fun i j heq ↦ (hηMem j).2 ⟨i, heq⟩
  have hξ₀Inj : Function.Injective (padTuple hm ξ η) :=
    (Fin.append_injective_iff.mpr ⟨hinj, hηInj, hdisj⟩).comp (Equiv.injective _)
  exact ⟨padTuple hm ξ η, padTuple hm w (fun _ ↦ 0), hξ₀Inj,
    padTuple_mem hm hξ (fun i ↦ (hηMem i).1), fun hw ↦ padTuple_nonneg hm hw,
    fun f ↦ sum_padTuple_zero hm ξ η w f⟩

/-- On an infinite domain, injective-node exact $L^2$ discretization is monotone in `m`. -/
theorem AdmitsExactL2DiscretizationInj.mono_card {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m m' : ℕ} (hΩ : Ω.Infinite) (hm : m ≤ m')
    (h : AdmitsExactL2DiscretizationInj Ω μ X m) : AdmitsExactL2DiscretizationInj Ω μ X m' := by
  rcases h with ⟨ξ, w, hinj, hξ, hquad⟩
  obtain ⟨ξ', w', hinj', hξ', -, hsum⟩ := exists_injective_quadrature_pad hΩ hm ξ w hinj hξ
  exact ⟨ξ', w', hinj', hξ', fun f hf ↦ (hquad f hf).trans (hsum f).symm⟩

/-- On an infinite domain, injective-node nonnegative exact $L^2$ discretization is monotone in
`m`. -/
theorem AdmitsNonnegExactL2DiscretizationInj.mono_card {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m m' : ℕ} (hΩ : Ω.Infinite) (hm : m ≤ m')
    (h : AdmitsNonnegExactL2DiscretizationInj Ω μ X m) :
    AdmitsNonnegExactL2DiscretizationInj Ω μ X m' := by
  rcases h with ⟨ξ, w, hinj, hξ, hw, hquad⟩
  obtain ⟨ξ', w', hinj', hξ', hw', hsum⟩ := exists_injective_quadrature_pad hΩ hm ξ w hinj hξ
  exact ⟨ξ', w', hinj', hξ', hw' hw, fun f hf ↦ (hquad f hf).trans (hsum f).symm⟩

/-- When `Ω` is infinite, `m`-point exact $L^2$ discretization is equivalent to `m`-point
injective-node exact $L^2$ discretization. -/
theorem admitsExactL2DiscretizationInj_iff_of_infinite {Ω : Set α} (hΩ : Ω.Infinite)
    (μ : Measure α) (X : Submodule ℝ (α → ℝ)) (m : ℕ) :
    AdmitsExactL2DiscretizationInj Ω μ X m ↔ AdmitsExactL2Discretization Ω μ X m := by
  refine ⟨fun h ↦ h.admitsExactL2Discretization, fun h ↦ ?_⟩
  obtain ⟨m', hm', h'⟩ := h.exists_injective_le
  exact h'.mono_card hΩ hm'

/-- When `Ω` is infinite, `m`-point nonnegative exact $L^2$ discretization is equivalent to
`m`-point injective-node nonnegative exact $L^2$ discretization. -/
theorem admitsNonnegExactL2DiscretizationInj_iff_of_infinite {Ω : Set α} (hΩ : Ω.Infinite)
    (μ : Measure α) (X : Submodule ℝ (α → ℝ)) (m : ℕ) :
    AdmitsNonnegExactL2DiscretizationInj Ω μ X m ↔ AdmitsNonnegExactL2Discretization Ω μ X m := by
  refine ⟨fun h ↦ h.admitsNonnegExactL2Discretization, fun h ↦ ?_⟩
  obtain ⟨m', hm', h'⟩ := h.exists_injective_le
  exact h'.mono_card hΩ hm'

/-- Unconditionally, whenever an exact $L^2$ discretization exists,
`exactL2DiscretizationNumber Ω μ X` equals the infimum over injective-node discretizations. -/
theorem sInf_admitsExactL2DiscretizationInj_eq {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hex : ∃ m, AdmitsExactL2Discretization Ω μ X m) :
    exactL2DiscretizationNumber Ω μ X =
      sInf { m : ℕ | AdmitsExactL2DiscretizationInj Ω μ X m } := by
  obtain ⟨m, hm⟩ := hex; obtain ⟨m', -, hm'⟩ := hm.exists_injective_le
  have hexInj : { m : ℕ | AdmitsExactL2DiscretizationInj Ω μ X m }.Nonempty := ⟨m', hm'⟩
  rw [exactL2DiscretizationNumber_def]
  refine le_antisymm (Nat.sInf_le (Nat.sInf_mem hexInj).admitsExactL2Discretization) ?_
  have hmin : AdmitsExactL2Discretization Ω μ X
      (sInf { m : ℕ | AdmitsExactL2Discretization Ω μ X m }) :=
    Nat.sInf_mem (s := { m : ℕ | AdmitsExactL2Discretization Ω μ X m }) ⟨m, hm⟩
  obtain ⟨k, hk_le, hk_inj⟩ := hmin.exists_injective_le
  exact (Nat.sInf_le hk_inj).trans hk_le

/-- Unconditionally, whenever a nonnegative exact $L^2$ discretization exists,
`nonnegExactL2DiscretizationNumber Ω μ X` equals the injective-node infimum. -/
theorem sInf_admitsNonnegExactL2DiscretizationInj_eq {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m) :
    nonnegExactL2DiscretizationNumber Ω μ X =
      sInf { m : ℕ | AdmitsNonnegExactL2DiscretizationInj Ω μ X m } := by
  obtain ⟨m, hm⟩ := hexPos; obtain ⟨m', -, hm'⟩ := hm.exists_injective_le
  have hexInj : { m : ℕ | AdmitsNonnegExactL2DiscretizationInj Ω μ X m }.Nonempty := ⟨m', hm'⟩
  rw [nonnegExactL2DiscretizationNumber_def]
  refine le_antisymm (Nat.sInf_le (Nat.sInf_mem hexInj).admitsNonnegExactL2Discretization) ?_
  have hmin : AdmitsNonnegExactL2Discretization Ω μ X
      (sInf { m : ℕ | AdmitsNonnegExactL2Discretization Ω μ X m }) :=
    Nat.sInf_mem (s := { m : ℕ | AdmitsNonnegExactL2Discretization Ω μ X m }) ⟨m, hm⟩
  obtain ⟨k, hk_le, hk_inj⟩ := hmin.exists_injective_le
  exact (Nat.sInf_le hk_inj).trans hk_le

end InjectiveNodes

/-! ### Guarded Discretization-Number Calculus -/

section DiscretizationNumber

variable {α : Type*} [MeasurableSpace α]

/-- Any `m`-point exact $L^2$ discretization gives `exactL2DiscretizationNumber Ω μ X ≤ m`. -/
theorem exactL2DiscretizationNumber_le {Ω : Set α} {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    {m : ℕ} (h : AdmitsExactL2Discretization Ω μ X m) :
    exactL2DiscretizationNumber Ω μ X ≤ m := Nat.sInf_le h

/-- Provided an exact $L^2$ discretization exists, `exactL2DiscretizationNumber Ω μ X` is
attained by an exact $L^2$ discretization. -/
theorem admitsExactL2Discretization_exactL2DiscretizationNumber {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hex : ∃ m, AdmitsExactL2Discretization Ω μ X m) :
    AdmitsExactL2Discretization Ω μ X (exactL2DiscretizationNumber Ω μ X) := by
  rw [exactL2DiscretizationNumber_def]
  exact Nat.sInf_mem (s := { m : ℕ | AdmitsExactL2Discretization Ω μ X m }) hex

/-- Provided an exact $L^2$ discretization exists, `exactL2DiscretizationNumber Ω μ X` is
attained by an injective-node exact $L^2$ discretization. -/
theorem admitsExactL2DiscretizationInj_exactL2DiscretizationNumber {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hex : ∃ m, AdmitsExactL2Discretization Ω μ X m) :
    AdmitsExactL2DiscretizationInj Ω μ X (exactL2DiscretizationNumber Ω μ X) := by
  obtain ⟨k, hk_le, hk_inj⟩ :=
    (admitsExactL2Discretization_exactL2DiscretizationNumber hex).exists_injective_le
  have hk_eq : k = exactL2DiscretizationNumber Ω μ X :=
    le_antisymm hk_le (exactL2DiscretizationNumber_le hk_inj.admitsExactL2Discretization)
  rwa [hk_eq] at hk_inj

/-- Lower bound on `exactL2DiscretizationNumber Ω μ X`, guarded by `hex`. -/
theorem le_exactL2DiscretizationNumber {Ω : Set α} {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    (hex : ∃ m, AdmitsExactL2Discretization Ω μ X m) {n : ℕ}
    (h : ∀ m, AdmitsExactL2Discretization Ω μ X m → n ≤ m) :
    n ≤ exactL2DiscretizationNumber Ω μ X :=
  h _ (admitsExactL2Discretization_exactL2DiscretizationNumber hex)

/-- Exact characterization of `exactL2DiscretizationNumber Ω μ X = m`, guarded by `hex`. -/
theorem exactL2DiscretizationNumber_eq_iff {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hex : ∃ k, AdmitsExactL2Discretization Ω μ X k) (m : ℕ) :
    exactL2DiscretizationNumber Ω μ X = m ↔
      AdmitsExactL2Discretization Ω μ X m ∧ ∀ k, AdmitsExactL2Discretization Ω μ X k → m ≤ k := by
  rw [exactL2DiscretizationNumber_def]
  exact csInf_eq_iff (s := { k : ℕ | AdmitsExactL2Discretization Ω μ X k }) hex m

/-- Any `m`-point nonnegative exact $L^2$ discretization gives
`nonnegExactL2DiscretizationNumber Ω μ X ≤ m`. -/
theorem nonnegExactL2DiscretizationNumber_le {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (h : AdmitsNonnegExactL2Discretization Ω μ X m) :
    nonnegExactL2DiscretizationNumber Ω μ X ≤ m := Nat.sInf_le h

/-- Provided a nonnegative exact $L^2$ discretization exists,
`nonnegExactL2DiscretizationNumber Ω μ X` is itself attained. -/
theorem admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber {Ω : Set α}
    {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m) :
    AdmitsNonnegExactL2Discretization Ω μ X (nonnegExactL2DiscretizationNumber Ω μ X) := by
  rw [nonnegExactL2DiscretizationNumber_def]
  exact Nat.sInf_mem (s := { m : ℕ | AdmitsNonnegExactL2Discretization Ω μ X m }) hexPos

/-- Provided a nonnegative exact $L^2$ discretization exists,
`nonnegExactL2DiscretizationNumber Ω μ X` is attained by an injective-node discretization. -/
theorem admitsNonnegExactL2DiscretizationInj_nonnegExactL2DiscretizationNumber {Ω : Set α}
    {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m) :
    AdmitsNonnegExactL2DiscretizationInj Ω μ X (nonnegExactL2DiscretizationNumber Ω μ X) := by
  obtain ⟨k, hk_le, hk_inj⟩ :=
    (admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber
      hexPos).exists_injective_le
  have hk_eq : k = nonnegExactL2DiscretizationNumber Ω μ X :=
    le_antisymm hk_le
      (nonnegExactL2DiscretizationNumber_le hk_inj.admitsNonnegExactL2Discretization)
  rwa [hk_eq] at hk_inj

/-- Lower bound on `nonnegExactL2DiscretizationNumber Ω μ X`, guarded by `hexPos`. -/
theorem le_nonnegExactL2DiscretizationNumber {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m)
    {n : ℕ} (h : ∀ m, AdmitsNonnegExactL2Discretization Ω μ X m → n ≤ m) :
    n ≤ nonnegExactL2DiscretizationNumber Ω μ X :=
  h _ (admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber hexPos)

/-- Exact characterization of `nonnegExactL2DiscretizationNumber Ω μ X = m`, guarded by
`hexPos`. -/
theorem nonnegExactL2DiscretizationNumber_eq_iff {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hexPos : ∃ k, AdmitsNonnegExactL2Discretization Ω μ X k)
    (m : ℕ) : nonnegExactL2DiscretizationNumber Ω μ X = m ↔
      AdmitsNonnegExactL2Discretization Ω μ X m ∧
        ∀ k, AdmitsNonnegExactL2Discretization Ω μ X k → m ≤ k := by
  rw [nonnegExactL2DiscretizationNumber_def]
  exact csInf_eq_iff (s := { k : ℕ | AdmitsNonnegExactL2Discretization Ω μ X k }) hexPos m

/-- Provided a nonnegative exact $L^2$ discretization exists, `exactL2DiscretizationNumber`
does not exceed `nonnegExactL2DiscretizationNumber`. -/
theorem exactL2DiscretizationNumber_le_nonnegExactL2DiscretizationNumber {Ω : Set α}
    {μ : Measure α} {X : Submodule ℝ (α → ℝ)}
    (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m) :
    exactL2DiscretizationNumber Ω μ X ≤ nonnegExactL2DiscretizationNumber Ω μ X :=
  exactL2DiscretizationNumber_le
    (admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber
      hexPos).admitsExactL2Discretization

/-- If a nonnegative exact $L^2$ discretization exists at `exactL2DiscretizationNumber Ω μ X`,
then the signed and nonnegative discretization numbers coincide. -/
theorem exactL2DiscretizationNumber_eq_of_admitsNonneg {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)}
    (h : AdmitsNonnegExactL2Discretization Ω μ X (exactL2DiscretizationNumber Ω μ X)) :
    exactL2DiscretizationNumber Ω μ X = nonnegExactL2DiscretizationNumber Ω μ X :=
  le_antisymm (exactL2DiscretizationNumber_le_nonnegExactL2DiscretizationNumber ⟨_, h⟩)
    (nonnegExactL2DiscretizationNumber_le h)

/-- Enlarging the sample domain cannot increase `exactL2DiscretizationNumber` (guarded). -/
theorem exactL2DiscretizationNumber_anti_domain {Ω₁ Ω₂ : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hsub : Ω₁ ⊆ Ω₂)
    (hex₁ : ∃ m, AdmitsExactL2Discretization Ω₁ μ X m) :
    exactL2DiscretizationNumber Ω₂ μ X ≤ exactL2DiscretizationNumber Ω₁ μ X :=
  exactL2DiscretizationNumber_le
    ((admitsExactL2Discretization_exactL2DiscretizationNumber hex₁).mono_domain hsub)

/-- Enlarging the sample domain cannot increase `nonnegExactL2DiscretizationNumber` (guarded). -/
theorem nonnegExactL2DiscretizationNumber_anti_domain {Ω₁ Ω₂ : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} (hsub : Ω₁ ⊆ Ω₂)
    (hex₁ : ∃ m, AdmitsNonnegExactL2Discretization Ω₁ μ X m) :
    nonnegExactL2DiscretizationNumber Ω₂ μ X ≤ nonnegExactL2DiscretizationNumber Ω₁ μ X :=
  nonnegExactL2DiscretizationNumber_le
    ((admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber hex₁).mono_domain hsub)

/-- Enlarging the subspace cannot decrease `exactL2DiscretizationNumber` (guarded). -/
theorem exactL2DiscretizationNumber_mono_subspace {Ω : Set α} {μ : Measure α}
    {X₁ X₂ : Submodule ℝ (α → ℝ)} (hsub : X₁ ≤ X₂)
    (hex₂ : ∃ m, AdmitsExactL2Discretization Ω μ X₂ m) :
    exactL2DiscretizationNumber Ω μ X₁ ≤ exactL2DiscretizationNumber Ω μ X₂ :=
  exactL2DiscretizationNumber_le
    ((admitsExactL2Discretization_exactL2DiscretizationNumber hex₂).mono_subspace hsub)

/-- Enlarging the subspace cannot decrease `nonnegExactL2DiscretizationNumber` (guarded). -/
theorem nonnegExactL2DiscretizationNumber_mono_subspace {Ω : Set α} {μ : Measure α}
    {X₁ X₂ : Submodule ℝ (α → ℝ)} (hsub : X₁ ≤ X₂)
    (hex₂ : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X₂ m) :
    nonnegExactL2DiscretizationNumber Ω μ X₁ ≤ nonnegExactL2DiscretizationNumber Ω μ X₂ :=
  nonnegExactL2DiscretizationNumber_le
    ((admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber hex₂).mono_subspace hsub)

/-- The trivial zero subspace has exact $L^2$ discretization number `0`. -/
theorem exactL2DiscretizationNumber_bot (Ω : Set α) (μ : Measure α) :
    exactL2DiscretizationNumber Ω μ ⊥ = 0 :=
  Nat.eq_zero_of_le_zero (exactL2DiscretizationNumber_le
    (admitsNonnegExactL2Discretization_bot_zero Ω μ).admitsExactL2Discretization)

/-- The trivial zero subspace has nonnegative exact $L^2$ discretization number `0`. -/
theorem nonnegExactL2DiscretizationNumber_bot (Ω : Set α) (μ : Measure α) :
    nonnegExactL2DiscretizationNumber Ω μ ⊥ = 0 :=
  Nat.eq_zero_of_le_zero
    (nonnegExactL2DiscretizationNumber_le (admitsNonnegExactL2Discretization_bot_zero Ω μ))

end DiscretizationNumber

/-! ### Dimension Lower Bound -/

section DimensionLowerBound

variable {α : Type*} [MeasurableSpace α]

/-- **Linear-algebraic node lower bound**: if `b : Fin n → α → ℝ` is linearly independent in `X`
and `X` is $L^2(\mu)$-definite (`∫ x, (f x) ^ 2 ∂μ = 0 → f = 0` for `f ∈ X`), then any exact
$L^2$ discretization of `X` uses at least `n` nodes (even with signed weights). -/
theorem card_le_of_linearIndependent_of_admitsExactL2Discretization {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {n m : ℕ} {b : Fin n → α → ℝ}
    (hbX : ∀ i, b i ∈ X) (hbli : LinearIndependent ℝ b)
    (hdef : ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = 0 → f = 0)
    (hdisc : AdmitsExactL2Discretization Ω μ X m) : n ≤ m := by
  rcases hdisc with ⟨ξ, w, -, hquad⟩
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c j ↦ (∑ i : Fin n, c i • b i) (ξ j)
      map_add' := fun c₁ c₂ ↦ by ext j; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext j; simp [mul_smul, Finset.mul_sum] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let f : α → ℝ := ∑ i : Fin n, c i • b i
    have hfX : f ∈ X := X.sum_mem fun i _ ↦ X.smul_mem (c i) (hbX i)
    have hfeval : ∀ j : Fin m, f (ξ j) = 0 := fun j ↦ congrFun hc j
    have hint : ∫ x, (f x) ^ 2 ∂μ = 0 := by
      rw [hquad f hfX]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hfeval j]
    exact funext ((Fintype.linearIndependent_iff.mp hbli) c (hdef f hfX hint))
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hLinj

/-- Every $L^2(\mu)$-definite subspace `X` admitting an `m`-point exact $L^2$ discretization is
finite-dimensional. -/
theorem finite_of_admitsExactL2Discretization {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ} (hdef : ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = 0 → f = 0)
    (hdisc : AdmitsExactL2Discretization Ω μ X m) : Module.Finite ℝ X := by
  rcases hdisc with ⟨ξ, w, -, hquad⟩
  let T : X →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun f j ↦ (f : α → ℝ) (ξ j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hfeval : ∀ j : Fin m, (f : α → ℝ) (ξ j) = 0 := fun j ↦ congrFun hf j
    have hint : ∫ x, ((f : α → ℝ) x) ^ 2 ∂μ = 0 := by
      rw [hquad f f.2]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hfeval j]
    exact Subtype.ext (hdef f f.2 hint)
  exact Module.Finite.of_injective T hTinj

/-- Any $L^2(\mu)$-definite subspace `X` admitting an `m`-point exact $L^2$ discretization
satisfies `Module.finrank ℝ X ≤ m`. -/
theorem finrank_le_of_admitsExactL2Discretization {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)} {m : ℕ}
    (hdef : ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = 0 → f = 0)
    (hdisc : AdmitsExactL2Discretization Ω μ X m) : Module.finrank ℝ X ≤ m := by
  obtain ⟨b₀, hb₀⟩ :=
    exists_linearIndependent_of_le_finrank (le_rfl : Module.finrank ℝ X ≤ Module.finrank ℝ X)
  have hbli : LinearIndependent ℝ (fun i ↦ (b₀ i : α → ℝ)) :=
    hb₀.map' X.subtype (Submodule.ker_subtype X)
  exact card_le_of_linearIndependent_of_admitsExactL2Discretization
    (fun i ↦ (b₀ i).2) hbli hdef hdisc

/-- For any $L^2(\mu)$-definite subspace `X` admitting a finite exact $L^2$ discretization,
`Module.finrank ℝ X ≤ exactL2DiscretizationNumber Ω μ X`. -/
theorem finrank_le_exactL2DiscretizationNumber {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)}
    (hdef : ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = 0 → f = 0)
    (hex : ∃ m, AdmitsExactL2Discretization Ω μ X m) :
    Module.finrank ℝ X ≤ exactL2DiscretizationNumber Ω μ X :=
  finrank_le_of_admitsExactL2Discretization hdef
    (admitsExactL2Discretization_exactL2DiscretizationNumber hex)

/-- For any $L^2(\mu)$-definite subspace `X` admitting a finite nonnegative exact $L^2$
discretization, `Module.finrank ℝ X ≤ nonnegExactL2DiscretizationNumber Ω μ X`. -/
theorem finrank_le_nonnegExactL2DiscretizationNumber {Ω : Set α} {μ : Measure α}
    {X : Submodule ℝ (α → ℝ)}
    (hdef : ∀ f ∈ X, ∫ x, (f x) ^ 2 ∂μ = 0 → f = 0)
    (hexPos : ∃ m, AdmitsNonnegExactL2Discretization Ω μ X m) :
    Module.finrank ℝ X ≤ nonnegExactL2DiscretizationNumber Ω μ X :=
  finrank_le_of_admitsExactL2Discretization hdef
    (admitsNonnegExactL2Discretization_nonnegExactL2DiscretizationNumber
      hexPos).admitsExactL2Discretization

end DimensionLowerBound

/-! ### Concrete Witnesses on `(0, 1)` -/

section UnitIntervalWitnesses

private lemma integral_Ioo_zero_one_const (c : ℝ) : ∫ _ in Set.Ioo (0 : ℝ) 1, c = c := by
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]; ring

/-- The constant-function span on `(0, 1)` with Lebesgue measure cannot be exact-$L^2$-discretized
with `0` nodes. -/
theorem not_admitsExactL2Discretization_zero_span_const_one :
    ¬ AdmitsExactL2Discretization (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}) 0 := by
  rintro ⟨ξ, w, -, hquad⟩
  have hmem : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)} :=
    Submodule.subset_span (Set.mem_singleton _)
  have h1 := hquad (fun _ : ℝ ↦ (1 : ℝ)) hmem
  simp only [one_pow, Finset.univ_eq_empty, Finset.sum_empty] at h1
  rw [integral_Ioo_zero_one_const] at h1; norm_num at h1

/-- The constant-function span on `(0, 1)` with Lebesgue measure admits a `1`-point nonnegative
exact $L^2$ discretization at node `1 / 2` with weight `1`. -/
theorem admitsNonnegExactL2Discretization_one_span_const_one :
    AdmitsNonnegExactL2Discretization (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}) 1 := by
  refine ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ zero_le_one, fun f hf ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Fin.sum_univ_one, one_mul]
  exact integral_Ioo_zero_one_const (c ^ 2)

/-- The exact $L^2$ discretization number of `span {1}` on `(0, 1)` with Lebesgue measure equals
`1`. -/
theorem exactL2DiscretizationNumber_span_const_one :
    exactL2DiscretizationNumber (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}) = 1 := by
  have hex : ∃ m, AdmitsExactL2Discretization (Set.Ioo (0 : ℝ) 1)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}) m :=
    ⟨1, admitsNonnegExactL2Discretization_one_span_const_one.admitsExactL2Discretization⟩
  refine le_antisymm
    (exactL2DiscretizationNumber_le
      admitsNonnegExactL2Discretization_one_span_const_one.admitsExactL2Discretization)
    (le_exactL2DiscretizationNumber hex fun m hm ↦ ?_)
  by_contra hm0
  have hm_eq : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hm0)
  subst hm_eq; exact not_admitsExactL2Discretization_zero_span_const_one hm

/-- The nonnegative exact $L^2$ discretization number of `span {1}` on `(0, 1)` with Lebesgue
measure equals `1`. -/
theorem nonnegExactL2DiscretizationNumber_span_const_one :
    nonnegExactL2DiscretizationNumber (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}) = 1 := by
  rw [← exactL2DiscretizationNumber_span_const_one]
  refine (exactL2DiscretizationNumber_eq_of_admitsNonneg ?_).symm
  rw [exactL2DiscretizationNumber_span_const_one]
  exact admitsNonnegExactL2Discretization_one_span_const_one

private lemma mem_span_affine_iff (f : ℝ → ℝ) :
    f ∈ Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)) ↔
      ∃ a b : ℝ, f = fun x ↦ a + b * x := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h ▸ by ext x; simp [smul_eq_mul]⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, h ▸ by ext x; simp [smul_eq_mul]⟩⟩

private lemma integral_Ioo_zero_one_affine_sq (a b : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (a + b * x) ^ 2 = a ^ 2 + a * b + b ^ 2 / 3 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x ↦ a ^ 2 * x + a * b * x ^ 2 + b ^ 2 * x ^ 3 / 3
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((a + b * x) ^ 2) x := fun x _ ↦ by
    have h1 := (hasDerivAt_id x).const_mul (a ^ 2)
    have h2 := (hasDerivAt_pow 2 x).const_mul (a * b)
    have h3 := ((hasDerivAt_pow 3 x).const_mul (b ^ 2)).div_const (3 : ℝ)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ (a + b * x) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [F]; ring

/-- The `2`-dimensional affine subspace `span {1, id}` on `(0, 1)` with Lebesgue measure admits
a `2`-point nonnegative exact $L^2$ discretization at nodes `1 / 6` and `3 / 4` with weights
`3 / 7` and `4 / 7`. -/
theorem admitsNonnegExactL2Discretization_two_span_affine :
    AdmitsNonnegExactL2Discretization (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ))) 2 := by
  refine ⟨![1 / 6, 3 / 4], ![3 / 7, 4 / 7], ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [Set.mem_Ioo] <;> norm_num
  · intro j; fin_cases j <;> simp <;> norm_num
  · intro f hf
    obtain ⟨a, b, rfl⟩ := (mem_span_affine_iff f).mp hf
    rw [integral_Ioo_zero_one_affine_sq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The `2`-dimensional affine subspace `span {1, id}` on `(0, 1)` with Lebesgue measure admits
no `1`-point exact $L^2$ discretization (even with signed weights). -/
theorem not_admitsExactL2Discretization_one_span_affine :
    ¬ AdmitsExactL2Discretization (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ))) 1 := by
  intro hdisc
  let b : Fin 2 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), id]
  have hbX : ∀ i : Fin 2, b i ∈ Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)) := by
    intro i; fin_cases i
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hbli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, mul_one, mul_zero, add_zero, b] at h0 h1
    have hc0 : c 0 = 0 := h0; have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  have hdef : ∀ f ∈ Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)),
      ∫ x, (f x) ^ 2 ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) = 0 → f = 0 := by
    intro f hf hint
    obtain ⟨a, d, rfl⟩ := (mem_span_affine_iff f).mp hf
    rw [integral_Ioo_zero_one_affine_sq] at hint
    have hsq : (a + d / 2) ^ 2 + d ^ 2 / 12 = 0 := by linarith
    have hd : d = 0 := by nlinarith [sq_nonneg (a + d / 2), sq_nonneg d]
    have ha : a = 0 := by nlinarith [sq_nonneg (a + d / 2), hd]
    ext x; simp [ha, hd]
  have hle := card_le_of_linearIndependent_of_admitsExactL2Discretization hbX hbli hdef hdisc
  omega

/-- The exact $L^2$ discretization number of `span {1, id}` on `(0, 1)` with Lebesgue measure
equals `2`. -/
theorem exactL2DiscretizationNumber_span_affine :
    exactL2DiscretizationNumber (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ))) = 2 := by
  let X : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ))
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict Ω
  have hex : ∃ m, AdmitsExactL2Discretization Ω μ X m :=
    ⟨2, admitsNonnegExactL2Discretization_two_span_affine.admitsExactL2Discretization⟩
  refine le_antisymm
    (exactL2DiscretizationNumber_le
      admitsNonnegExactL2Discretization_two_span_affine.admitsExactL2Discretization)
    (le_exactL2DiscretizationNumber hex fun m hm ↦ ?_)
  by_contra hm_lt
  have hm_le : m ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hm_lt)
  exact not_admitsExactL2Discretization_one_span_affine
    (hm.mono_card ⟨1 / 2, by norm_num, by norm_num⟩ hm_le)

/-- The nonnegative exact $L^2$ discretization number of `span {1, id}` on `(0, 1)` with Lebesgue
measure equals `2`. -/
theorem nonnegExactL2DiscretizationNumber_span_affine :
    nonnegExactL2DiscretizationNumber (Set.Ioo (0 : ℝ) 1) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ))) = 2 := by
  rw [← exactL2DiscretizationNumber_span_affine]
  refine (exactL2DiscretizationNumber_eq_of_admitsNonneg ?_).symm
  rw [exactL2DiscretizationNumber_span_affine]
  exact admitsNonnegExactL2Discretization_two_span_affine

end UnitIntervalWitnesses

end PaperLib.Approximation
