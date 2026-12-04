module

public import PaperLib.Topology.Baire.BaireClassOne
public import PaperLib.Topology.Baire.ZeroSetHierarchy
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Set.Restrict
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Transfinite Baire Function Classes and Ambiguous Set Indicators

This module develops Baire's transfinite hierarchy of function classes
$\mathcal{B}_\alpha(X, Y)$ (`TopologicalSpace.IsBaireClass`) indexed by `α : Ordinal.{0}`
between arbitrary topological spaces `X` and `Y`:

1. **Transfinite definition and level characterizations**: `TopologicalSpace.IsBaireClass`,
   agreement with `Continuous` at `0` and `IsBaireClassOne` at `1`, ordinal monotonicity
   (`of_lt`, `of_le`), successor characterization (`isBaireClass_succ_iff`), and basic
   constructions (`IsBaireClass.of_continuous`, `isBaireClass_const`, `isBaireClass_id`).
2. **Functorial, algebraic, lattice, and open-interval closure**: composition with continuous
   maps, domain restriction (`domRestrict`, `restrict`), binary products (`prodMk`), finite
   indexed products (`pi` for `[Finite ι]`), algebraic and lattice operations (`add`, `sub`,
   `neg`, `mul`, `inv`, `div`, `smul`, `vadd`, `const_smul`, `const_mul`, `sup`, `inf`, `abs`,
   `finset_sum`, `finset_prod`), continuous postcomposition on open real intervals
   (`comp_continuousOn_Ioo`), and pointwise reciprocals (`inv_of_pos`, `inv_of_ne_zero`).
3. **Uniform convergence closure**: `IsBaireClass.of_tendstoUniformly` via clamped telescoping
   series, plus `tsum_of_tendstoUniformly` and `tsum_of_norm_le`.
4. **Stabilization at $\omega_1$**: `IsBaireClass.exists_lt_omega_one` and
   `isBaireClass_of_omega_one_le` via regularity of $\omega_1$.
5. **Ambiguous set indicator theorem**: `BaireAmbiguousSet.isBaireClass_indicator` proving that
   for every `1 ≤ α` and every `H` with `BaireAmbiguousSet α H`, every scaled indicator
   `H.indicator (fun _ ↦ c)` belongs to `IsBaireClass α`.

## Main declarations

- `TopologicalSpace.IsBaireClass`, `TopologicalSpace.isBaireClass_zero_iff`,
  `TopologicalSpace.isBaireClass_iff_of_pos`, `TopologicalSpace.isBaireClass_one_iff`,
  `TopologicalSpace.IsBaireClass.of_lt`, `TopologicalSpace.IsBaireClass.of_le`,
  `TopologicalSpace.isBaireClass_succ_iff`, `TopologicalSpace.IsBaireClass.of_continuous`,
  `TopologicalSpace.isBaireClass_const`, `TopologicalSpace.isBaireClass_id`,
  `TopologicalSpace.isBaireClass_id'`.
- `TopologicalSpace.IsBaireClass.comp_continuous`,
  `TopologicalSpace.IsBaireClass.continuous_comp`,
  `TopologicalSpace.IsBaireClass.domRestrict`, `TopologicalSpace.IsBaireClass.restrict`,
  `TopologicalSpace.IsBaireClass.prodMk`, `TopologicalSpace.IsBaireClass.pi`,
  `TopologicalSpace.IsBaireClass.add`, `TopologicalSpace.IsBaireClass.sub`,
  `TopologicalSpace.IsBaireClass.neg`, `TopologicalSpace.IsBaireClass.mul`,
  `TopologicalSpace.IsBaireClass.smul`, `TopologicalSpace.IsBaireClass.const_mul`,
  `TopologicalSpace.IsBaireClass.sup`, `TopologicalSpace.IsBaireClass.inf`,
  `TopologicalSpace.IsBaireClass.abs`, `TopologicalSpace.IsBaireClass.finset_sum`,
  `TopologicalSpace.IsBaireClass.comp_continuousOn_Ioo`,
  `TopologicalSpace.IsBaireClass.inv_of_pos`, `TopologicalSpace.IsBaireClass.inv_of_ne_zero`.
- `TopologicalSpace.IsBaireClass.of_tendstoUniformly`,
  `TopologicalSpace.IsBaireClass.tsum_of_tendstoUniformly`,
  `TopologicalSpace.IsBaireClass.tsum_of_norm_le`.
- `TopologicalSpace.IsBaireClass.exists_lt_omega_one`,
  `TopologicalSpace.IsBaireClass.to_omega_one`,
  `TopologicalSpace.isBaireClass_of_omega_one_le`.
- `TopologicalSpace.BaireAmbiguousSet.isBaireClass_indicator_one`,
  `TopologicalSpace.BaireAmbiguousSet.isBaireClass_indicator`,
  `TopologicalSpace.isBaireClassOne_indicator_of_baireAmbiguousSet`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Ordinal Topology

namespace TopologicalSpace

/-! ### Transfinite Baire function classes and basic properties -/

section Defs

universe u v

/-- A map `f : X → Y` between topological spaces belongs to the transfinite Baire function class
$\mathcal{B}_\alpha(X, Y)$ (`IsBaireClass α f`) for `α : Ordinal.{0}` if:
- at level `0`, `f` is continuous;
- for `0 < α`, `f` is the sequential pointwise limit of maps `g n` in classes `ξ n < α`. -/
inductive IsBaireClass {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] :
    Ordinal.{0} → (X → Y) → Prop where
  | zero {f : X → Y} (hf : Continuous f) : IsBaireClass 0 f
  | pos {α : Ordinal.{0}} (hα : 0 < α) (ξ : ℕ → Ordinal.{0}) (g : ℕ → X → Y)
      (hξ : ∀ n, ξ n < α) (hg : ∀ n, IsBaireClass (ξ n) (g n))
      {f : X → Y} (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
      IsBaireClass α f

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- At level `0`, `IsBaireClass 0 f` holds if and only if `f` is continuous. -/
@[simp, grind =]
theorem isBaireClass_zero_iff {f : X → Y} : IsBaireClass 0 f ↔ Continuous f := by
  refine ⟨fun h ↦ ?_, IsBaireClass.zero⟩
  cases h with
  | zero hf => exact hf
  | pos hα => exact (lt_irrefl 0 hα).elim

/-- Characterization of `IsBaireClass α f` for positive ordinals `0 < α`. -/
theorem isBaireClass_iff_of_pos {α : Ordinal.{0}} (hα : 0 < α) {f : X → Y} :
    IsBaireClass α f ↔
      ∃ (ξ : ℕ → Ordinal.{0}) (g : ℕ → X → Y),
        (∀ n, ξ n < α) ∧ (∀ n, IsBaireClass (ξ n) (g n)) ∧
          ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  refine ⟨fun h ↦ ?_, fun ⟨ξ, g, hξ, hg, hlim⟩ ↦ IsBaireClass.pos hα ξ g hξ hg hlim⟩
  cases h with
  | zero => exact (ne_of_gt hα rfl).elim
  | pos _ ξ g hξ hg hlim => exact ⟨ξ, g, hξ, hg, hlim⟩

/-- At level `1`, `IsBaireClass 1 f` coincides with `IsBaireClassOne f`. -/
theorem isBaireClass_one_iff {f : X → Y} : IsBaireClass 1 f ↔ IsBaireClassOne f := by
  rw [isBaireClass_iff_of_pos zero_lt_one, isBaireClassOne_iff]
  refine ⟨fun ⟨ξ, g, hξ, hg, hlim⟩ ↦ ⟨g, fun n ↦ ?_, hlim⟩,
    fun ⟨g, hgc, hlim⟩ ↦ ⟨fun _ ↦ 0, g, fun _ ↦ zero_lt_one,
      fun n ↦ IsBaireClass.zero (hgc n), hlim⟩⟩
  have h0 : ξ n = 0 := by
    have hle : ξ n ≤ 0 := Order.lt_succ_iff.mp (by simpa using hξ n)
    exact le_antisymm hle (zero_le : 0 ≤ ξ n)
  exact isBaireClass_zero_iff.mp (h0 ▸ hg n)

/-- Strict ordinal monotonicity: `IsBaireClass ξ f` implies `IsBaireClass α f` for `ξ < α`. -/
theorem IsBaireClass.of_lt {ξ α : Ordinal.{0}} (hξα : ξ < α) {f : X → Y}
    (hf : IsBaireClass ξ f) : IsBaireClass α f :=
  IsBaireClass.pos (lt_of_le_of_lt (zero_le : 0 ≤ ξ) hξα) (fun _ ↦ ξ) (fun _ ↦ f)
    (fun _ ↦ hξα) (fun _ ↦ hf) (fun _ ↦ tendsto_const_nhds)

/-- Cumulative ordinal monotonicity: `IsBaireClass ξ f` implies `IsBaireClass α f` for
`ξ ≤ α`. -/
theorem IsBaireClass.of_le {ξ α : Ordinal.{0}} (hξα : ξ ≤ α) {f : X → Y}
    (hf : IsBaireClass ξ f) : IsBaireClass α f := by
  rcases eq_or_lt_of_le hξα with rfl | hlt
  · exact hf
  · exact hf.of_lt hlt

/-- Characterization of `IsBaireClass (β + 1) f` as pointwise sequential limits of maps in
`IsBaireClass β`. -/
theorem isBaireClass_succ_iff {β : Ordinal.{0}} {f : X → Y} :
    IsBaireClass (β + 1) f ↔
      ∃ g : ℕ → X → Y, (∀ n, IsBaireClass β (g n)) ∧
        ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  have hpos : 0 < β + 1 := lt_of_le_of_lt (zero_le : 0 ≤ β) (Order.lt_succ β)
  rw [isBaireClass_iff_of_pos hpos]
  refine ⟨fun ⟨ξ, g, hξ, hg, hlim⟩ ↦ ⟨g, fun n ↦ ?_, hlim⟩,
    fun ⟨g, hg, hlim⟩ ↦ ⟨fun _ ↦ β, g, fun _ ↦ Order.lt_succ β, hg, hlim⟩⟩
  exact (hg n).of_le (Order.lt_succ_iff.mp (hξ n))

end Defs

section Continuous

universe u v

/-- Every continuous map belongs to `IsBaireClass α` for every ordinal `α`. -/
theorem IsBaireClass.of_continuous {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {α : Ordinal.{0}} {f : X → Y} (hf : Continuous f) : IsBaireClass α f :=
  (IsBaireClass.zero hf).of_le (zero_le : 0 ≤ α)

end Continuous

section BasicConstants

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every constant map belongs to `IsBaireClass α` for every ordinal `α`. -/
@[simp]
theorem isBaireClass_const {α : Ordinal.{0}} {y : Y} : IsBaireClass α (fun _ : X ↦ y) :=
  IsBaireClass.of_continuous continuous_const

/-- The identity map belongs to `IsBaireClass α` for every ordinal `α`. -/
@[simp]
theorem isBaireClass_id {α : Ordinal.{0}} : IsBaireClass α (id : X → X) :=
  IsBaireClass.of_continuous continuous_id

/-- The eta-expanded identity map belongs to `IsBaireClass α` for every ordinal `α`. -/
@[simp]
theorem isBaireClass_id' {α : Ordinal.{0}} : IsBaireClass α (fun x : X ↦ x) :=
  isBaireClass_id

end BasicConstants

/-! ### Functorial, algebraic, lattice, and open-interval closure -/

section Functorial

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Precomposing a map of Baire class `α` with a continuous map preserves `IsBaireClass α`. -/
theorem IsBaireClass.comp_continuous {α : Ordinal.{0}} {f : Y → Z} {φ : X → Y}
    (hf : IsBaireClass α f) (hφ : Continuous φ) : IsBaireClass α (f ∘ φ) := by
  induction hf with
  | zero hc => exact IsBaireClass.zero (hc.comp hφ)
  | pos hα ξ g hξ _ hlim ih =>
    exact IsBaireClass.pos hα ξ (fun n ↦ g n ∘ φ) hξ ih fun x ↦ hlim (φ x)

/-- Restricting the domain of a map of Baire class `α` to a subspace (`Set.domRestrict`)
preserves `IsBaireClass α`. -/
theorem IsBaireClass.domRestrict {α : Ordinal.{0}} {f : X → Y}
    (hf : IsBaireClass α f) (s : Set X) : IsBaireClass α (s.domRestrict f) :=
  hf.comp_continuous continuous_subtype_val

/-- Restricting a map of Baire class `α` to a subtype preserves `IsBaireClass α`. -/
theorem IsBaireClass.restrict {α : Ordinal.{0}} {f : X → Y}
    (hf : IsBaireClass α f) (s : Set X) : IsBaireClass α (fun x : s ↦ f x) :=
  hf.comp_continuous continuous_subtype_val

end Functorial

section Postcomp

universe u v w

/-- Postcomposing a map of Baire class `α` with a continuous map preserves `IsBaireClass α`. -/
theorem IsBaireClass.continuous_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {α : Ordinal.{0}} {ψ : Y → Z} {f : X → Y}
    (hψ : Continuous ψ) (hf : IsBaireClass α f) : IsBaireClass α (ψ ∘ f) := by
  induction hf with
  | zero hc => exact IsBaireClass.zero (hψ.comp hc)
  | pos hα ξ g hξ _ hlim ih =>
    exact IsBaireClass.pos hα ξ (fun n ↦ ψ ∘ g n) hξ ih fun x ↦
      (hψ.tendsto _).comp (hlim x)

end Postcomp

section Products

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pairing two maps of Baire class `α` into a binary product space yields a map of Baire
class `α`. -/
theorem IsBaireClass.prodMk {α : Ordinal.{0}} {f₁ : X → Y} {f₂ : X → Z}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) :
    IsBaireClass α (fun x ↦ (f₁ x, f₂ x)) := by
  induction α using WellFoundedLT.induction generalizing f₁ f₂ with
  | ind α ih =>
    rcases eq_or_ne α 0 with rfl | hα0
    · exact IsBaireClass.zero
        ((isBaireClass_zero_iff.mp hf₁).prodMk (isBaireClass_zero_iff.mp hf₂))
    · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
      obtain ⟨ξ₁, g₁, hξ₁, hg₁, hlim₁⟩ := (isBaireClass_iff_of_pos hα).mp hf₁
      obtain ⟨ξ₂, g₂, hξ₂, hg₂, hlim₂⟩ := (isBaireClass_iff_of_pos hα).mp hf₂
      let η : ℕ → Ordinal.{0} := fun n ↦ max (ξ₁ n) (ξ₂ n)
      have hη (n : ℕ) : η n < α := max_lt (hξ₁ n) (hξ₂ n)
      refine IsBaireClass.pos hα η (fun n x ↦ (g₁ n x, g₂ n x)) hη (fun n ↦ ?_)
        (fun x ↦ (hlim₁ x).prodMk_nhds (hlim₂ x))
      exact ih (η n) (hη n) ((hg₁ n).of_le (le_max_left _ _))
        ((hg₂ n).of_le (le_max_right _ _))

/-- Finite indexed tupling of maps of Baire class `α` into a dependent product space yields a
map of Baire class `α`. -/
theorem IsBaireClass.pi {ι : Type w} [Finite ι] {W : ι → Type v}
    [∀ i, TopologicalSpace (W i)] {α : Ordinal.{0}} {f : ∀ i, X → W i}
    (hf : ∀ i, IsBaireClass α (f i)) :
    IsBaireClass α (fun x i ↦ f i x) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    rcases eq_or_ne α 0 with rfl | hα0
    · exact IsBaireClass.zero (continuous_pi fun i ↦ isBaireClass_zero_iff.mp (hf i))
    · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
      rcases isEmpty_or_nonempty ι with hι | hι
      · exact IsBaireClass.of_continuous (continuous_pi fun i ↦ hι.elim i)
      · choose ξ g hξ hg hlim using fun i ↦ (isBaireClass_iff_of_pos hα).mp (hf i)
        let η : ℕ → Ordinal.{0} := fun n ↦ Finset.univ.sup (fun i ↦ ξ i n)
        have hη (n : ℕ) : η n < α :=
          (Finset.sup_lt_iff hα).mpr fun i _ ↦ hξ i n
        refine IsBaireClass.pos hα η (fun n x i ↦ g i n x) hη (fun n ↦ ?_)
          (fun x ↦ tendsto_pi_nhds.mpr fun i ↦ hlim i x)
        exact ih (η n) (hη n) fun i ↦
          (hg i n).of_le (Finset.le_sup (f := fun j ↦ ξ j n) (Finset.mem_univ i))

end Products

section Algebraic

universe u v w
variable {X : Type u} {Y : Type v} {M : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise product of two maps of Baire class `α` into a space with continuous multiplication
has Baire class `α`. -/
@[to_additive /-- Pointwise sum of two maps of Baire class `α` into a space with continuous
addition has Baire class `α`. -/]
theorem IsBaireClass.mul [Mul Y] [ContinuousMul Y] {α : Ordinal.{0}} {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) :
    IsBaireClass α (fun x ↦ f₁ x * f₂ x) :=
  IsBaireClass.continuous_comp continuous_mul (hf₁.prodMk hf₂)

/-- Pointwise inverse of a map of Baire class `α` into a space with continuous inversion has
Baire class `α`. -/
@[to_additive /-- Pointwise negation of a map of Baire class `α` into a space with continuous
negation has Baire class `α`. -/]
theorem IsBaireClass.inv [Inv Y] [ContinuousInv Y] {α : Ordinal.{0}} {f : X → Y}
    (hf : IsBaireClass α f) : IsBaireClass α (fun x ↦ (f x)⁻¹) :=
  IsBaireClass.continuous_comp continuous_inv hf

/-- Pointwise quotient of two maps of Baire class `α` into a space with continuous division
has Baire class `α`. -/
@[to_additive /-- Pointwise difference of two maps of Baire class `α` into a space with
continuous subtraction has Baire class `α`. -/]
theorem IsBaireClass.div [Div Y] [ContinuousDiv Y] {α : Ordinal.{0}} {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) :
    IsBaireClass α (fun x ↦ f₁ x / f₂ x) :=
  IsBaireClass.continuous_comp continuous_div' (hf₁.prodMk hf₂)

/-- Pointwise scalar action of two maps of Baire class `α` under `[ContinuousSMul M Y]` has
Baire class `α`. -/
@[to_additive /-- Pointwise additive action of two maps of Baire class `α` under
`[ContinuousVAdd M Y]` has Baire class `α`. -/]
theorem IsBaireClass.smul [TopologicalSpace M] [SMul M Y] [ContinuousSMul M Y]
    {α : Ordinal.{0}} {c : X → M} {f : X → Y} (hc : IsBaireClass α c) (hf : IsBaireClass α f) :
    IsBaireClass α (fun x ↦ c x • f x) :=
  IsBaireClass.continuous_comp continuous_smul (hc.prodMk hf)

/-- Scaling a map of Baire class `α` by a constant under `[ContinuousConstSMul M Y]` preserves
`IsBaireClass α`. -/
@[to_additive /-- Translating a map of Baire class `α` by a constant under
`[ContinuousConstVAdd M Y]` preserves `IsBaireClass α`. -/]
theorem IsBaireClass.const_smul [SMul M Y] [ContinuousConstSMul M Y] {α : Ordinal.{0}}
    (c : M) {f : X → Y} (hf : IsBaireClass α f) :
    IsBaireClass α (fun x ↦ c • f x) :=
  IsBaireClass.continuous_comp (continuous_const_smul c) hf

/-- Left multiplication by a constant preserves `IsBaireClass α` under `[ContinuousMul Y]`. -/
@[to_additive /-- Left addition by a constant preserves `IsBaireClass α` under
`[ContinuousAdd Y]`. -/]
theorem IsBaireClass.const_mul [Mul Y] [ContinuousMul Y] {α : Ordinal.{0}}
    (c : Y) {f : X → Y} (hf : IsBaireClass α f) :
    IsBaireClass α (fun x ↦ c * f x) :=
  isBaireClass_const.mul hf

/-- Pointwise binary supremum of two maps of Baire class `α` under `[ContinuousSup Y]` has
Baire class `α`. -/
theorem IsBaireClass.sup [Max Y] [ContinuousSup Y] {α : Ordinal.{0}} {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) :
    IsBaireClass α (fun x ↦ f₁ x ⊔ f₂ x) :=
  IsBaireClass.continuous_comp continuous_sup (hf₁.prodMk hf₂)

/-- Pointwise binary infimum of two maps of Baire class `α` under `[ContinuousInf Y]` has
Baire class `α`. -/
theorem IsBaireClass.inf [Min Y] [ContinuousInf Y] {α : Ordinal.{0}} {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) :
    IsBaireClass α (fun x ↦ f₁ x ⊓ f₂ x) :=
  IsBaireClass.continuous_comp continuous_inf (hf₁.prodMk hf₂)

/-- Pointwise absolute value of a real-valued map of Baire class `α` has Baire class `α`. -/
theorem IsBaireClass.abs {α : Ordinal.{0}} {f : X → ℝ} (hf : IsBaireClass α f) :
    IsBaireClass α (fun x ↦ |f x|) :=
  IsBaireClass.continuous_comp continuous_abs hf

/-- Finite products of maps of Baire class `α` into a commutative topological monoid belong to
`IsBaireClass α`. -/
@[to_additive /-- Finite sums of maps of Baire class `α` into an additive commutative
topological monoid belong to `IsBaireClass α`. -/]
theorem IsBaireClass.finset_prod [CommMonoid Y] [ContinuousMul Y] {ι : Type w}
    {α : Ordinal.{0}} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, IsBaireClass α (f i)) :
    IsBaireClass α (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Algebraic

section OpenIntervalAndReciprocal

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Postcomposing a real-valued map of Baire class `α` taking values in `Set.Ioo a b` with a
function continuous on `Set.Ioo a b` yields a map of Baire class `α`. -/
theorem IsBaireClass.comp_continuousOn_Ioo {α : Ordinal.{0}} {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ioo a b)) {f : X → ℝ} (hf : IsBaireClass α f)
    (hfmem : ∀ x, f x ∈ Set.Ioo a b) :
    IsBaireClass α (ψ ∘ f) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact IsBaireClass.of_continuous (continuous_iff_continuousAt.mpr fun x ↦ hX.elim x)
  · obtain ⟨x₀⟩ := hX
    rcases eq_or_ne α 0 with rfl | hα0
    · exact IsBaireClass.zero (hψ.comp_continuous (isBaireClass_zero_iff.mp hf) hfmem)
    · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
      have hab : 0 < b - a := sub_pos.mpr ((hfmem x₀).1.trans (hfmem x₀).2)
      obtain ⟨ξ, g, hξ, hg, hlim⟩ := (isBaireClass_iff_of_pos hα).mp hf
      let δ : ℕ → ℝ := fun n ↦ ((b - a) / 2) * ((n : ℝ) + 2)⁻¹
      have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
      have hδ_lt (n : ℕ) : δ n < (b - a) / 2 := by
        have hlt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hhalf : 0 < (b - a) / 2 := half_pos hab
        simpa [δ] using mul_lt_mul_of_pos_left hlt1 hhalf
      have hle_ends (n : ℕ) : a + δ n ≤ b - δ n := by linarith [hδ_lt n]
      let cl : ℕ → ℝ → ℝ := fun n y ↦ max (a + δ n) (min (b - δ n) y)
      have hcl_cont (n : ℕ) : Continuous (cl n) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hcl_mem (n : ℕ) (y : ℝ) : cl n y ∈ Set.Ioo a b :=
        ⟨lt_of_lt_of_le (lt_add_of_pos_right a (hδ_pos n)) (le_max_left _ _),
          lt_of_le_of_lt (max_le (hle_ends n) (min_le_left _ _)) (sub_lt_self b (hδ_pos n))⟩
      have hcomp_cont (n : ℕ) : Continuous (ψ ∘ cl n) :=
        hψ.comp_continuous (hcl_cont n) (hcl_mem n)
      refine IsBaireClass.pos hα ξ (fun n ↦ (ψ ∘ cl n) ∘ g n) hξ
        (fun n ↦ IsBaireClass.continuous_comp (hcomp_cont n) (hg n)) fun x ↦ ?_
      have hδ_lim : Tendsto δ atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa [δ] using tendsto_const_nhds.mul hinv
      have hleft_lim : Tendsto (fun n ↦ g n x - (a + δ n)) atTop (𝓝 (f x - a)) := by
        simpa using (hlim x).sub (tendsto_const_nhds.add hδ_lim)
      have hright_lim : Tendsto (fun n ↦ (b - δ n) - g n x) atTop (𝓝 (b - f x)) := by
        simpa using (tendsto_const_nhds.sub hδ_lim).sub (hlim x)
      have hev_left : ∀ᶠ n in atTop, a + δ n ≤ g n x := by
        filter_upwards [hleft_lim.eventually (Ioi_mem_nhds (sub_pos.mpr (hfmem x).1))]
          with n hn
        linarith [mem_Ioi.mp hn]
      have hev_right : ∀ᶠ n in atTop, g n x ≤ b - δ n := by
        filter_upwards [hright_lim.eventually (Ioi_mem_nhds (sub_pos.mpr (hfmem x).2))]
          with n hn
        linarith [mem_Ioi.mp hn]
      have hcl_eq : (fun n ↦ (ψ ∘ cl n) (g n x)) =ᶠ[atTop] fun n ↦ ψ (g n x) := by
        filter_upwards [hev_left, hev_right] with n hl hr
        simp only [Function.comp_apply, cl, min_eq_right hr, max_eq_right hl]
      have hψ_lim : Tendsto (fun n ↦ ψ (g n x)) atTop (𝓝 (ψ (f x))) :=
        ((hψ.continuousAt (isOpen_Ioo.mem_nhds (hfmem x))).tendsto).comp (hlim x)
      exact hψ_lim.congr' hcl_eq.symm

/-- Pointwise reciprocal of a strictly positive real-valued map of Baire class `α` has Baire
class `α`. -/
theorem IsBaireClass.inv_of_pos {α : Ordinal.{0}} {f : X → ℝ}
    (hf : IsBaireClass α f) (hfpos : ∀ x, 0 < f x) :
    IsBaireClass α (fun x ↦ (f x)⁻¹) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact IsBaireClass.zero
      ((isBaireClass_zero_iff.mp hf).inv₀ fun x ↦ (hfpos x).ne')
  · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
    obtain ⟨ξ, g, hξ, hg, hlim⟩ := (isBaireClass_iff_of_pos hα).mp hf
    let ψ : ℕ → ℝ → ℝ := fun n y ↦ (max y (((n : ℝ) + 1)⁻¹))⁻¹
    have hψc (n : ℕ) : Continuous (ψ n) :=
      (continuous_id.max continuous_const).inv₀ fun y ↦
        ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
    refine IsBaireClass.pos hα ξ (fun n ↦ ψ n ∘ g n) hξ
      (fun n ↦ IsBaireClass.continuous_comp (hψc n) (hg n)) fun x ↦ ?_
    have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hmax_lim :
        Tendsto (fun n ↦ max (g n x) (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (max (f x) 0)) :=
      (hlim x).max hinv_lim
    rw [max_eq_left (hfpos x).le] at hmax_lim
    exact hmax_lim.inv₀ (hfpos x).ne'

/-- Pointwise reciprocal of a nowhere-vanishing real-valued map of Baire class `α` has Baire
class `α`. -/
theorem IsBaireClass.inv_of_ne_zero {α : Ordinal.{0}} {f : X → ℝ}
    (hf : IsBaireClass α f) (hfne : ∀ x, f x ≠ 0) :
    IsBaireClass α (fun x ↦ (f x)⁻¹) := by
  have hsq : IsBaireClass α (fun x ↦ (f x * f x)⁻¹) :=
    (hf.mul hf).inv_of_pos fun x ↦ mul_self_pos.mpr (hfne x)
  have heq : (fun x ↦ f x * (f x * f x)⁻¹) = fun x ↦ (f x)⁻¹ := by
    ext x
    field_simp [hfne x]
  exact heq ▸ hf.mul hsq

/-- Pointwise quotient by a strictly positive real-valued map of Baire class `α` has Baire
class `α`. -/
theorem IsBaireClass.div_of_pos {α : Ordinal.{0}} {f₁ f₂ : X → ℝ}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) (hf₂pos : ∀ x, 0 < f₂ x) :
    IsBaireClass α (fun x ↦ f₁ x / f₂ x) := by
  simpa only [div_eq_mul_inv] using hf₁.mul (hf₂.inv_of_pos hf₂pos)

/-- Pointwise quotient by a nowhere-vanishing real-valued map of Baire class `α` has Baire
class `α`. -/
theorem IsBaireClass.div_of_ne_zero {α : Ordinal.{0}} {f₁ f₂ : X → ℝ}
    (hf₁ : IsBaireClass α f₁) (hf₂ : IsBaireClass α f₂) (hf₂ne : ∀ x, f₂ x ≠ 0) :
    IsBaireClass α (fun x ↦ f₁ x / f₂ x) := by
  simpa only [div_eq_mul_inv] using hf₁.mul (hf₂.inv_of_ne_zero hf₂ne)

end OpenIntervalAndReciprocal

/-! ### Closure under uniform convergence and infinite series -/

section UniformLimit

universe u
variable {X : Type u} [TopologicalSpace X]

/-- **Uniform convergence closure**: if `g : ℕ → X → ℝ` is a sequence of maps in
`IsBaireClass α` converging uniformly on `X` to `f : X → ℝ`, then `f` belongs to
`IsBaireClass α`. -/
theorem IsBaireClass.of_tendstoUniformly {α : Ordinal.{0}} {g : ℕ → X → ℝ} {f : X → ℝ}
    (hg : ∀ n, IsBaireClass α (g n)) (hunif : TendstoUniformly g f atTop) :
    IsBaireClass α f := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact IsBaireClass.zero
      (hunif.continuous (Eventually.of_forall fun n ↦ isBaireClass_zero_iff.mp (hg n)).frequently)
  · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
    have hex (k : ℕ) :
        ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, |f x - g n x| < ((2 : ℝ)⁻¹) ^ (k + 1) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hunif (((2 : ℝ)⁻¹) ^ (k + 1)) (by positivity))
      exact ⟨N, fun n hn x ↦ by simpa [Real.dist_eq] using hN n hn x⟩
    choose N hN using hex
    let m : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hm_bound (k : ℕ) (x : X) : |f x - g (m k) x| < ((2 : ℝ)⁻¹) ^ (k + 1) :=
      hN k (m k) (by cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _) x
    have hdiff_bound (k : ℕ) (x : X) : |g (m (k + 1)) x - g (m k) x| ≤ ((2 : ℝ)⁻¹) ^ k := by
      have htri : |g (m (k + 1)) x - g (m k) x| ≤
          |f x - g (m k) x| + |f x - g (m (k + 1)) x| := by
        have hsub : g (m (k + 1)) x - g (m k) x =
            (f x - g (m k) x) - (f x - g (m (k + 1)) x) := by ring
        exact hsub ▸ abs_sub _ _
      have hpow1 : ((2 : ℝ)⁻¹) ^ (k + 1) = ((2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ := pow_succ _ k
      have hpow2 : ((2 : ℝ)⁻¹) ^ (k + 2) = ((2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
        rw [pow_succ, pow_succ]
      have hpos : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
      linarith [hm_bound k x, hm_bound (k + 1) x]
    obtain ⟨ξ₀, u₀, hξ₀, hu₀, hu₀t⟩ := (isBaireClass_iff_of_pos hα).mp (hg (m 0))
    choose ξ v hξ hv hvt using
      fun k ↦ (isBaireClass_iff_of_pos hα).mp ((hg (m (k + 1))).sub (hg (m k)))
    let cl (k : ℕ) (t : ℝ) : ℝ := max (-(((2 : ℝ)⁻¹) ^ k)) (min (((2 : ℝ)⁻¹) ^ k) t)
    have hcl_cont (k : ℕ) : Continuous (cl k) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hcl_abs (k : ℕ) (t : ℝ) : |cl k t| ≤ ((2 : ℝ)⁻¹) ^ k :=
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩
    have hcl_eq (k : ℕ) {t : ℝ} (ht : |t| ≤ ((2 : ℝ)⁻¹) ^ k) : cl k t = t := by
      rw [abs_le] at ht
      simp only [cl, min_eq_right ht.2, max_eq_right ht.1]
    let η : ℕ → Ordinal.{0} := fun n ↦ max (ξ₀ n) ((Finset.range n).sup fun k ↦ ξ k n)
    have hη (n : ℕ) : η n < α :=
      max_lt (hξ₀ n) ((Finset.sup_lt_iff hα).mpr fun k _ ↦ hξ k n)
    let H : ℕ → X → ℝ := fun n x ↦ u₀ n x + ∑ k ∈ Finset.range n, cl k (v k n x)
    refine IsBaireClass.pos hα η H hη (fun n ↦ ?_) (fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    · refine (hu₀ n).of_le (le_max_left _ _) |>.add (IsBaireClass.finset_sum _ fun k hk ↦ ?_)
      have hle : ξ k n ≤ η n :=
        (Finset.le_sup (f := fun j ↦ ξ j n) hk).trans (le_max_right _ _)
      exact IsBaireClass.continuous_comp (ψ := cl k) (hcl_cont k) ((hv k n).of_le hle)
    · obtain ⟨K, hK⟩ :=
        exists_pow_lt_of_lt_one (by positivity : 0 < ε / 6) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hK_half : ((2 : ℝ)⁻¹) ^ (K + 1) < ε / 6 :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans_lt hK
      have hu₀_ev : ∀ᶠ n in atTop, |u₀ n x - g (m 0) x| < ε / 6 := by
        filter_upwards
          [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hu₀t x) (ε / 6) (by positivity))]
          with n hn
        rwa [Real.dist_eq] at hn
      have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, cl k (v k n x)) atTop
          (𝓝 (∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x))) := by
        induction Finset.range K using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          have hlim := ((hcl_cont k).tendsto _).comp (hvt k x)
          rw [hcl_eq k (hdiff_bound k x)] at hlim
          exact hlim.add ih
      have hsum_ev : ∀ᶠ n in atTop,
          |(∑ k ∈ Finset.range K, cl k (v k n x)) -
            ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x)| < ε / 6 := by
        filter_upwards
          [eventually_atTop.mpr (Metric.tendsto_atTop.mp hsum_tend (ε / 6) (by positivity))]
          with n hn
        rwa [Real.dist_eq] at hn
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((hu₀_ev.and hsum_ev).and (eventually_ge_atTop K))
      refine ⟨M, fun n hn ↦ ?_⟩
      obtain ⟨⟨hu0, hsum⟩, hKn⟩ := hM n hn
      have htele :
          g (m 0) x + ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x) = g (m K) x := by
        rw [Finset.sum_range_sub (fun k ↦ g (m k) x) K]
        ring
      have hsplit : ∑ k ∈ Finset.range n, cl k (v k n x) =
          (∑ k ∈ Finset.range K, cl k (v k n x)) +
            ∑ k ∈ Finset.Ico K n, cl k (v k n x) :=
        (Finset.sum_range_add_sum_Ico _ hKn).symm
      have hgeom : ∀ d, K ≤ d → ∑ k ∈ Finset.Ico K d, ((2 : ℝ)⁻¹) ^ k =
          2 * ((2 : ℝ)⁻¹) ^ K - 2 * ((2 : ℝ)⁻¹) ^ d := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => simp
        | succ d hd ihd => rw [Finset.sum_Ico_succ_top hd, ihd, pow_succ]; ring
      have htail : |∑ k ∈ Finset.Ico K n, cl k (v k n x)| ≤ 2 * ((2 : ℝ)⁻¹) ^ K :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hcl_abs k (v k n x)).trans
            (hgeom n hKn ▸ sub_le_self _ (by positivity)))
      set a₁ := u₀ n x - g (m 0) x
      set a₂ := (∑ k ∈ Finset.range K, cl k (v k n x)) -
        ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x)
      set a₃ := ∑ k ∈ Finset.Ico K n, cl k (v k n x)
      set a₄ := f x - g (m K) x
      have hdist_eq : H n x - f x = a₁ + a₂ + a₃ - a₄ := by
        dsimp only [H, a₁, a₂, a₃, a₄]
        rw [hsplit]
        linarith [htele]
      rw [Real.dist_eq, hdist_eq]
      have htri1 := abs_sub (a₁ + a₂ + a₃) a₄
      have htri2 := abs_add_le (a₁ + a₂) a₃
      have htri3 := abs_add_le a₁ a₂
      linarith [hm_bound K x]

/-- Infinite series of maps in `IsBaireClass α` whose partial sums converge uniformly belong to
`IsBaireClass α`. -/
theorem IsBaireClass.tsum_of_tendstoUniformly {α : Ordinal.{0}} {f : ℕ → X → ℝ}
    (hf : ∀ n, IsBaireClass α (f n))
    (hunif : TendstoUniformly (fun N x ↦ ∑ n ∈ Finset.range N, f n x)
      (fun x ↦ ∑' n, f n x) atTop) :
    IsBaireClass α (fun x ↦ ∑' n, f n x) :=
  IsBaireClass.of_tendstoUniformly
    (fun N ↦ IsBaireClass.finset_sum (Finset.range N) fun n _ ↦ hf n) hunif

/-- Weierstrass M-test for `IsBaireClass α`: if `∀ n, IsBaireClass α (f n)`, `Summable u`,
and `∀ n x, ‖f n x‖ ≤ u n`, then `fun x ↦ ∑' n, f n x` belongs to `IsBaireClass α`. -/
theorem IsBaireClass.tsum_of_norm_le {α : Ordinal.{0}} {f : ℕ → X → ℝ} {u : ℕ → ℝ}
    (hf : ∀ n, IsBaireClass α (f n)) (hu : Summable u) (hfu : ∀ n x, ‖f n x‖ ≤ u n) :
    IsBaireClass α (fun x ↦ ∑' n, f n x) :=
  IsBaireClass.tsum_of_tendstoUniformly hf (tendstoUniformly_tsum_nat hu hfu)

end UniformLimit

/-! ### Stabilization at the first uncountable ordinal `ω₁` -/

section OmegaOne

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every map in `IsBaireClass ω₁` already belongs to `IsBaireClass ξ` for some countable
ordinal `ξ < ω₁`. -/
theorem IsBaireClass.exists_lt_omega_one {f : X → Y} (hf : IsBaireClass ω₁ f) :
    ∃ ξ < ω₁, IsBaireClass ξ f := by
  have hpos : (0 : Ordinal.{0}) < ω₁ := Ordinal.omega_pos 1
  obtain ⟨ξ, g, hξ, hg, hlim⟩ := (isBaireClass_iff_of_pos hpos).mp hf
  let β : Ordinal.{0} := ⨆ n, ξ n
  have hβ_lt : β < ω₁ := Ordinal.iSup_lt_omega_one hξ
  have hbdd : BddAbove (range ξ) := ⟨ω₁, forall_mem_range.mpr fun n ↦ (hξ n).le⟩
  have hξ_le (n : ℕ) : ξ n ≤ β := le_ciSup hbdd n
  have hβ1_lt : β + 1 < ω₁ := (Cardinal.isSuccLimit_omega 1).add_one_lt hβ_lt
  refine ⟨β + 1, hβ1_lt, isBaireClass_succ_iff.mpr ⟨g, fun n ↦ (hg n).of_le (hξ_le n), hlim⟩⟩

/-- Every map in `IsBaireClass α` for any ordinal `α` belongs to `IsBaireClass ω₁`. -/
theorem IsBaireClass.to_omega_one {α : Ordinal.{0}} {f : X → Y} (hf : IsBaireClass α f) :
    IsBaireClass ω₁ f := by
  induction hf with
  | zero hc => exact IsBaireClass.of_continuous hc
  | pos _ _ g _ _ hlim ih =>
    choose ζ hζlt hζ using fun n ↦ (ih n).exists_lt_omega_one
    exact IsBaireClass.pos (Ordinal.omega_pos 1) ζ g hζlt hζ hlim

/-- **Stabilization at `ω₁`**: for every `α ≥ ω₁`, `IsBaireClass α f` coincides with
`IsBaireClass ω₁ f`. -/
theorem isBaireClass_of_omega_one_le {α : Ordinal.{0}} (hα : ω₁ ≤ α) {f : X → Y} :
    IsBaireClass α f ↔ IsBaireClass ω₁ f :=
  ⟨fun hf ↦ hf.to_omega_one, fun hf ↦ hf.of_le hα⟩

end OmegaOne

/-! ### Baire class membership of ambiguous set indicators -/

section AmbiguousIndicator

universe u
variable {X : Type u} [TopologicalSpace X]

private lemma baireAmbiguousSet_biInter_range {α : Ordinal.{0}}
    {S : ℕ → Set X} {N : ℕ} (hS : ∀ i < N, BaireAmbiguousSet α (S i)) :
    BaireAmbiguousSet α (⋂ i ∈ Finset.range N, S i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biInter_insert, inter_comm]
    exact (ih fun i hi ↦ hS i (Nat.lt_succ_of_lt hi)).inter (hS N (Nat.lt_succ_self N))

private lemma baireAmbiguousSet_biUnion_range {α : Ordinal.{0}}
    {S : ℕ → Set X} {N : ℕ} (hS : ∀ i < N, BaireAmbiguousSet α (S i)) :
    BaireAmbiguousSet α (⋃ i ∈ Finset.range N, S i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact (ih fun i hi ↦ hS i (Nat.lt_succ_of_lt hi)).union (hS N (Nat.lt_succ_self N))

private lemma increasing_baireZeroSet_of_baireCozeroSet_succ {β : Ordinal.{0}}
    {S : Set X} (hS : BaireCozeroSet (β + 1) S) :
    ∃ P : ℕ → Set X, (∀ n, BaireZeroSet β (P n)) ∧ Monotone P ∧ S = ⋃ n, P n := by
  obtain ⟨P₀, hP₀, hSeq⟩ := baireCozeroSet_succ_iff.mp hS
  let P : ℕ → Set X := Nat.rec (P₀ 0) fun n prev ↦ prev ∪ P₀ (n + 1)
  have hP (n : ℕ) : BaireZeroSet β (P n) := by
    induction n with
    | zero => exact hP₀ 0
    | succ n ih => exact ih.union (hP₀ (n + 1))
  have hmono : Monotone P := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ d _ ih => exact ih.trans subset_union_left
  have hP₀_sub (n : ℕ) : P₀ n ⊆ P n := by
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact subset_union_right
  have hP_sub (n : ℕ) : P n ⊆ S := by
    rw [hSeq]
    induction n with
    | zero => exact subset_iUnion P₀ 0
    | succ n ih => exact union_subset ih (subset_iUnion P₀ (n + 1))
  exact ⟨P, hP, hmono, Subset.antisymm (hSeq ▸ iUnion_subset fun n ↦ hP₀_sub n |>.trans
    (subset_iUnion P n)) (iUnion_subset hP_sub)⟩

/-- For every ordinal `1 ≤ α` and every ambiguous set `H` in `BaireAmbiguousSet α`, the indicator
function `H.indicator (fun _ ↦ (1 : ℝ))` belongs to `IsBaireClass α`. -/
theorem BaireAmbiguousSet.isBaireClass_indicator_one {α : Ordinal.{0}} (hα : 1 ≤ α)
    {H : Set X} (hH : BaireAmbiguousSet α H) :
    IsBaireClass α (H.indicator (fun _ ↦ (1 : ℝ))) := by
  suffices hmain : ∀ (γ : Ordinal.{0}), 1 ≤ γ → ∀ {A : Set X}, BaireAmbiguousSet γ A →
      IsBaireClass γ (A.indicator (fun _ ↦ (1 : ℝ))) from hmain α hα hH
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro hle
    exact (not_le_of_gt zero_lt_one hle).elim
  | add_one β ih =>
    intro hle A hA
    rcases eq_or_ne β 0 with rfl | hβ0
    · obtain ⟨P, hP, hPmono, hPH⟩ :=
        increasing_baireZeroSet_of_baireCozeroSet_succ hA.baireCozeroSet
      obtain ⟨Q, hQ, hQmono, hQHc⟩ :=
        increasing_baireZeroSet_of_baireCozeroSet_succ hA.compl.baireCozeroSet
      rw [zero_add] at hA ⊢
      choose φ hφ using fun n ↦ baireZeroSet_zero_iff.mp (hP n)
      choose ψ hψ using fun n ↦ baireZeroSet_zero_iff.mp (hQ n)
      have hdisj (n : ℕ) : P n ∩ Q n = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxP, hxQ⟩
        have hxA : x ∈ A := hPH ▸ mem_iUnion.mpr ⟨n, hxP⟩
        have hxAc : x ∈ Aᶜ := hQHc ▸ mem_iUnion.mpr ⟨n, hxQ⟩
        exact hxAc hxA
      have hpos (n : ℕ) (x : X) : 0 < |φ n x| + |ψ n x| := by
        by_contra! hle0
        have hsum0 : |φ n x| + |ψ n x| = 0 :=
          le_antisymm hle0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
        have h1 : φ n x = 0 :=
          abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (ψ n x)]) (abs_nonneg _))
        have h2 : ψ n x = 0 :=
          abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (φ n x)]) (abs_nonneg _))
        have hxP : x ∈ P n := by rw [hφ n]; exact h1
        have hxQ : x ∈ Q n := by rw [hψ n]; exact h2
        exact (eq_empty_iff_forall_notMem.mp (hdisj n) x) ⟨hxP, hxQ⟩
      let g : ℕ → X → ℝ := fun n x ↦ |ψ n x| / (|φ n x| + |ψ n x|)
      have hgc (n : ℕ) : Continuous (g n) :=
        (continuous_abs.comp (ψ n).continuous).div
          ((continuous_abs.comp (φ n).continuous).add (continuous_abs.comp (ψ n).continuous))
          (fun x ↦ (hpos n x).ne')
      refine isBaireClass_one_iff.mpr (isBaireClassOne_iff.mpr ⟨g, hgc, fun x ↦ ?_⟩)
      by_cases hxA : x ∈ A
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hPH ▸ hxA)
        have hev : ∀ᶠ n in atTop, g n x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [eventually_ge_atTop n₀] with n hn
          have hxP : x ∈ P n := hPmono hn hn₀
          have hxφ : φ n x = 0 := by rw [← mem_singleton_iff, ← mem_preimage, ← hφ n]; exact hxP
          have hxnotQ : x ∉ Q n := fun hxQ ↦
            (eq_empty_iff_forall_notMem.mp (hdisj n) x) ⟨hxP, hxQ⟩
          have hxψ : ψ n x ≠ 0 := fun h0 ↦ hxnotQ (by rw [hψ n]; exact h0)
          simp [g, hxφ, abs_ne_zero.mpr hxψ, indicator_of_mem hxA]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hQHc ▸ (mem_compl_iff _ _).mpr hxA)
        have hev : ∀ᶠ n in atTop, g n x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [eventually_ge_atTop n₀] with n hn
          have hxQ : x ∈ Q n := hQmono hn hn₀
          have hxψ : ψ n x = 0 := by rw [← mem_singleton_iff, ← mem_preimage, ← hψ n]; exact hxQ
          simp [g, hxψ, indicator_of_notMem hxA]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hβ : 1 ≤ β := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hβ0)
      obtain ⟨P, hP, hPmono, hPA⟩ :=
        increasing_baireZeroSet_of_baireCozeroSet_succ hA.baireCozeroSet
      obtain ⟨Q, hQ, hQmono, hQAc⟩ :=
        increasing_baireZeroSet_of_baireCozeroSet_succ hA.compl.baireCozeroSet
      have hdisj (n : ℕ) : Disjoint (P n) (Q n) := disjoint_left.mpr fun x hxP hxQ ↦
        (hQAc ▸ mem_iUnion.mpr ⟨n, hxQ⟩) (hPA ▸ mem_iUnion.mpr ⟨n, hxP⟩)
      choose E hEA hPE hQE using fun n ↦
        exists_baireAmbiguousSet_separating hβ (hP n) (hQ n) (hdisj n)
      refine isBaireClass_succ_iff.mpr ⟨fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)),
        fun n ↦ ih hβ (hEA n), fun x ↦ ?_⟩
      by_cases hxA : x ∈ A
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hPA ▸ hxA)
        have hev : ∀ᶠ n in atTop,
            (E n).indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [eventually_ge_atTop n₀] with n hn
          rw [indicator_of_mem (hPE n (hPmono hn hn₀)), indicator_of_mem hxA]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hQAc ▸ (mem_compl_iff _ _).mpr hxA)
        have hev : ∀ᶠ n in atTop,
            (E n).indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [eventually_ge_atTop n₀] with n hn
          have hxnotE : x ∉ E n := disjoint_left.mp (hQE n) (hQmono hn hn₀)
          rw [indicator_of_notMem hxnotE, indicator_of_notMem hxA]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  | limit lam hlim ih =>
    intro _ A hA
    have hlam0 : 0 < lam := hlim.bot_lt
    obtain ⟨α', A', hα', hA', hA_inter⟩ := (baireZeroSet_iff_of_pos hlam0).mp hA.baireZeroSet
    obtain ⟨β', B', hβ', hB', hA_union⟩ := (baireCozeroSet_iff_of_pos hlam0).mp hA.baireCozeroSet
    let E : ℕ → Set X := fun N ↦
      ⋃ m ∈ Finset.range (N + 1),
        (⋂ j ∈ Finset.range (N + 1), B' m j) \
          ⋃ k ∈ Finset.range (m + 1), ⋂ j ∈ Finset.range (N + 1), (A' k j)ᶜ
    let γ_sup : ℕ → Ordinal.{0} := fun N ↦
      max ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup fun p ↦ α' p.1 p.2)
        ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup fun p ↦ β' p.1 p.2)
    have hγ_lt (N : ℕ) : γ_sup N < lam :=
      max_lt ((Finset.sup_lt_iff hlam0).mpr fun p _ ↦ hα' p.1 p.2)
        ((Finset.sup_lt_iff hlam0).mpr fun p _ ↦ hβ' p.1 p.2)
    let ξ : ℕ → Ordinal.{0} := fun N ↦ γ_sup N + 1
    have hξ (N : ℕ) : ξ N < lam := hlim.add_one_lt (hγ_lt N)
    have hξ1 (N : ℕ) : 1 ≤ ξ N := le_add_self
    have hE_amb (N : ℕ) : BaireAmbiguousSet (ξ N) (E N) := by
      have hA_amb {k j : ℕ} (hk : k < N + 1) (hj : j < N + 1) :
          BaireAmbiguousSet (ξ N) (A' k j) := by
        have hmem : (k, j) ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hj⟩
        have hlt : α' k j < ξ N :=
          Order.lt_succ_iff.mpr
            ((Finset.le_sup (f := fun p ↦ α' p.1 p.2) hmem).trans (le_max_left _ _))
        exact (hA' k j).baireAmbiguousSet_of_lt hlt
      have hB_amb {m j : ℕ} (hm : m < N + 1) (hj : j < N + 1) :
          BaireAmbiguousSet (ξ N) (B' m j) := by
        have hmem : (m, j) ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, Finset.mem_range.mpr hj⟩
        have hlt : β' m j < ξ N :=
          Order.lt_succ_iff.mpr
            ((Finset.le_sup (f := fun p ↦ β' p.1 p.2) hmem).trans (le_max_right _ _))
        exact (hB' m j).baireAmbiguousSet_of_lt hlt
      refine baireAmbiguousSet_biUnion_range fun m hm ↦ ?_
      refine (baireAmbiguousSet_biInter_range fun j hj ↦ hB_amb hm hj).sdiff
        (baireAmbiguousSet_biUnion_range fun k hk ↦
          baireAmbiguousSet_biInter_range fun j hj ↦
            (hA_amb (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) hm) hj).compl)
    have hE_class (N : ℕ) : IsBaireClass (ξ N) ((E N).indicator (fun _ ↦ (1 : ℝ))) :=
      ih (ξ N) (hξ N) (hξ1 N) (hE_amb N)
    refine IsBaireClass.pos hlam0 ξ (fun N ↦ (E N).indicator (fun _ ↦ (1 : ℝ))) hξ hE_class
      fun x ↦ ?_
    by_cases hxA : x ∈ A
    · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hA_union ▸ hxA)
      have hm₀B (j : ℕ) : x ∈ B' m₀ j := mem_iInter.mp hm₀ j
      have hex_j (k : ℕ) : ∃ j, x ∈ A' k j :=
        mem_iUnion.mp (mem_iInter.mp (hA_inter ▸ hxA) k)
      choose jfn hjfn using hex_j
      let N₀ : ℕ := max m₀ ((Finset.range (m₀ + 1)).sup jfn)
      have hev : ∀ᶠ N in atTop,
          (E N).indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have hxE : x ∈ E N := by
            refine mem_iUnion₂.mpr ⟨m₀, Finset.mem_range.mpr
              (Nat.lt_succ_of_le ((le_max_left _ _).trans hN)), ?_, ?_⟩
            · exact mem_iInter₂.mpr fun j _ ↦ hm₀B j
            · intro hk_mem
              obtain ⟨k, hk_range, hk_inter⟩ := mem_iUnion₂.mp hk_mem
              have hj_le : jfn k ≤ N :=
                (Finset.le_sup hk_range).trans ((le_max_right _ _).trans hN)
              have hxAc := mem_iInter₂.mp hk_inter (jfn k)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
              exact hxAc (hjfn k)
          rw [indicator_of_mem hxE, indicator_of_mem hxA]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hnot_inter : ¬ ∀ k, ∃ j, x ∈ A' k j := by
        intro h
        exact hxA (hA_inter ▸ mem_iInter.mpr fun k ↦ mem_iUnion.mpr (h k))
      push Not at hnot_inter
      obtain ⟨k₀, hk₀⟩ := hnot_inter
      have hnot_union : ∀ m, ∃ l, x ∉ B' m l := by
        intro m
        by_contra hB
        push Not at hB
        exact hxA (hA_union ▸ mem_iUnion.mpr ⟨m, mem_iInter.mpr hB⟩)
      choose lfn hlfn using hnot_union
      let N₀ : ℕ := (Finset.range k₀).sup lfn
      have hev : ∀ᶠ N in atTop,
          (E N).indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (fun _ ↦ (1 : ℝ)) x := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hxnotE : x ∉ E N := by
          intro hxE
          obtain ⟨m, _, hmB, hmnotA⟩ := mem_iUnion₂.mp hxE
          rcases le_or_gt k₀ m with hk₀m | hmk₀
          · refine hmnotA (mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀m),
              mem_iInter₂.mpr fun j _ ↦ hk₀ j⟩)
          · have hl_le : lfn m ≤ N :=
              (Finset.le_sup (Finset.mem_range.mpr hmk₀)).trans hN
            exact hlfn m (mem_iInter₂.mp hmB (lfn m)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hl_le)))
        rw [indicator_of_notMem hxnotE, indicator_of_notMem hxA]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- For every ordinal `1 ≤ α`, every ambiguous set `H` in `BaireAmbiguousSet α`, and every
scalar `c : ℝ`, the scaled indicator `H.indicator (fun _ ↦ c)` belongs to `IsBaireClass α`. -/
theorem BaireAmbiguousSet.isBaireClass_indicator {α : Ordinal.{0}} (hα : 1 ≤ α)
    {H : Set X} (hH : BaireAmbiguousSet α H) (c : ℝ) :
    IsBaireClass α (H.indicator (fun _ ↦ c)) := by
  have heq : H.indicator (fun _ ↦ c) = fun x ↦ c * H.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ H <;> simp [hx]
  rw [heq]
  exact (hH.isBaireClass_indicator_one hα).const_mul c

/-- At level `1`, every scaled indicator `H.indicator (fun _ ↦ c)` of a set `H` in
`BaireAmbiguousSet 1` is of Baire class one (`IsBaireClassOne`). -/
theorem isBaireClassOne_indicator_of_baireAmbiguousSet {H : Set X}
    (hH : BaireAmbiguousSet 1 H) (c : ℝ) :
    IsBaireClassOne (H.indicator (fun _ ↦ c)) :=
  isBaireClass_one_iff.mp (hH.isBaireClass_indicator le_rfl c)

end AmbiguousIndicator

end TopologicalSpace
