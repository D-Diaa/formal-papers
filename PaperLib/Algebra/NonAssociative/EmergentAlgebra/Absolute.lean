module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Absolutes on Commutative Scalar Groups

This file defines **absolutes** (`PaperLib.EmergentAlgebra.IsAbsoluteFilter`) on commutative scalar
groups
and their additive companions (`PaperLib.EmergentAlgebra.IsAddAbsoluteFilter`), together with the
three
canonical examples used in the theory of emergent algebras and conical groups:

- `PaperLib.EmergentAlgebra.posRealAbs`: the filter of small positive reals `{a : ℝ // 0 < a}`
  approaching
  `0⁺`, obtained by pulling back `𝓝[>] (0 : ℝ)` along `Subtype.val`.
- `PaperLib.EmergentAlgebra.intTopAbs`: the tail filter at `+∞` on `Multiplicative ℤ`, obtained by
  pushing
  `Filter.atTop` forward along `Multiplicative.ofAdd`.
- `PaperLib.EmergentAlgebra.complexUnitsAbs`: the punctured neighborhood filter of `0` on `ℂˣ`,
  obtained by
  pulling back `𝓝[≠] (0 : ℂ)` along `Units.val`.

## Main declarations

- `PaperLib.EmergentAlgebra.IsAbsoluteFilter`, `PaperLib.EmergentAlgebra.IsAddAbsoluteFilter`:
  proper, translation-
  invariant filters on commutative multiplicative and additive groups.
- `PaperLib.EmergentAlgebra.isAbsoluteFilter_iff`, `PaperLib.EmergentAlgebra.isAbsoluteFilter_def`,
  `PaperLib.EmergentAlgebra.IsAbsoluteFilter.instNeBot`,
  `PaperLib.EmergentAlgebra.IsAbsoluteFilter.neBot_filter`,
  `PaperLib.EmergentAlgebra.IsAbsoluteFilter.of_tendsto`,
  `PaperLib.EmergentAlgebra.IsAbsoluteFilter.prod`,
  `PaperLib.EmergentAlgebra.isAddAbsoluteFilter_atTop`,
  `PaperLib.EmergentAlgebra.isAbsoluteFilter_map_ofAdd`:
  characterizations, invariance API, product construction, and additive-to-multiplicative bridge.
- `PaperLib.EmergentAlgebra.posRealAbs`, `PaperLib.EmergentAlgebra.posRealAbs_def`,
  `PaperLib.EmergentAlgebra.hasBasis_posRealAbs`, `PaperLib.EmergentAlgebra.mem_posRealAbs_iff`,
  `PaperLib.EmergentAlgebra.tendsto_posRealAbs_iff`,
  `PaperLib.EmergentAlgebra.isAbsoluteFilter_posRealAbs`,
  `PaperLib.EmergentAlgebra.tendsto_coe_posRealAbs`,
  `PaperLib.EmergentAlgebra.tendsto_coe_posRealAbs_nhds`,
  `PaperLib.EmergentAlgebra.Ioo_mem_posRealAbs`, `PaperLib.EmergentAlgebra.Ioo_one_mem_posRealAbs`,
  `PaperLib.EmergentAlgebra.eventually_lt_posRealAbs`,
  `PaperLib.EmergentAlgebra.tendsto_pow_posRealAbs_of_lt_one`,
  `PaperLib.EmergentAlgebra.continuous_posReal_val`,
  `PaperLib.EmergentAlgebra.tendsto_posReal_val_nhds_one`: the standard absolute on `{a : ℝ // 0 <
  a}`.
- `PaperLib.EmergentAlgebra.intTopAbs`, `PaperLib.EmergentAlgebra.intTopAbs_def`,
  `PaperLib.EmergentAlgebra.hasBasis_intTopAbs`, `PaperLib.EmergentAlgebra.mem_intTopAbs_iff`,
  `PaperLib.EmergentAlgebra.tendsto_intTopAbs_iff`,
  `PaperLib.EmergentAlgebra.isAbsoluteFilter_intTopAbs`,
  `PaperLib.EmergentAlgebra.tendsto_pow_intTopAbs_iff`,
  `PaperLib.EmergentAlgebra.tendsto_pow_intTopAbs_of_pos`,
  `PaperLib.EmergentAlgebra.tendsto_pow_intTopAbs_of_one_lt`: the standard absolute on
  `Multiplicative ℤ`.
- `PaperLib.EmergentAlgebra.complexUnitsAbs`, `PaperLib.EmergentAlgebra.complexUnitsAbs_def`,
  `PaperLib.EmergentAlgebra.hasBasis_complexUnitsAbs`,
  `PaperLib.EmergentAlgebra.mem_complexUnitsAbs_iff`,
  `PaperLib.EmergentAlgebra.tendsto_complexUnitsAbs_iff`,
  `PaperLib.EmergentAlgebra.isAbsoluteFilter_complexUnitsAbs`,
  `PaperLib.EmergentAlgebra.tendsto_norm_complexUnitsAbs`,
  `PaperLib.EmergentAlgebra.tendsto_norm_complexUnitsAbs_nhds`,
  `PaperLib.EmergentAlgebra.eventually_norm_lt_complexUnitsAbs`,
  `PaperLib.EmergentAlgebra.tendsto_pow_complexUnitsAbs_of_norm_lt_one`: the standard absolute on
  `ℂˣ`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.EmergentAlgebra

/-! ### Absolute Filters on Commutative Groups -/

section AbsoluteFilter

/-- An **additive absolute** on a commutative additive group `Γ` is a proper filter
`abs : Filter Γ` that is invariant under left addition by every element `a : Γ`. -/
class IsAddAbsoluteFilter {Γ : Type*} [AddCommGroup Γ] (abs : Filter Γ) : Prop where
  /-- An additive absolute filter is nontrivial (`abs ≠ ⊥`). -/
  neBot : abs.NeBot
  /-- Pushforward along left addition by any element preserves `abs`. -/
  map_add_eq : ∀ a : Γ, Filter.map (a + ·) abs = abs

/-- An **absolute** on a commutative multiplicative group `Γ` is a proper filter `abs : Filter Γ`
that is invariant under left multiplication by every scalar `a : Γ`. -/
@[to_additive existing IsAddAbsoluteFilter]
class IsAbsoluteFilter {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) : Prop where
  /-- An absolute filter is nontrivial (`abs ≠ ⊥`). -/
  neBot : abs.NeBot
  /-- Pushforward along left multiplication by any scalar preserves `abs`. -/
  map_mul_eq : ∀ a : Γ, Filter.map (a * ·) abs = abs

attribute [simp, grind =] IsAbsoluteFilter.map_mul_eq IsAddAbsoluteFilter.map_add_eq

/-- Characterization of `PaperLib.EmergentAlgebra.IsAbsoluteFilter`. -/
@[to_additive isAddAbsoluteFilter_iff
/-- Characterization of `PaperLib.EmergentAlgebra.IsAddAbsoluteFilter`. -/]
theorem isAbsoluteFilter_iff {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) :
    IsAbsoluteFilter abs ↔ abs.NeBot ∧ ∀ a : Γ, Filter.map (a * ·) abs = abs :=
  ⟨fun h ↦ ⟨h.neBot, h.map_mul_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Definitional propositional equality for `PaperLib.EmergentAlgebra.IsAbsoluteFilter`. -/
@[to_additive isAddAbsoluteFilter_def
/-- Definitional propositional equality for `PaperLib.EmergentAlgebra.IsAddAbsoluteFilter`. -/]
theorem isAbsoluteFilter_def {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) :
    IsAbsoluteFilter abs = (abs.NeBot ∧ ∀ a : Γ, Filter.map (a * ·) abs = abs) :=
  propext (isAbsoluteFilter_iff abs)

namespace IsAbsoluteFilter

/-- Explicit theorem witnessing `Filter.NeBot` for an absolute filter. -/
@[to_additive /-- Explicit theorem witnessing `Filter.NeBot` for an additive absolute filter. -/]
theorem neBot_filter {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) [h : IsAbsoluteFilter abs] :
    abs.NeBot :=
  h.neBot

section Basic

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [habs : IsAbsoluteFilter abs]

/-- An absolute filter is nontrivial (`Filter.NeBot`). -/
@[to_additive /-- An additive absolute filter is nontrivial (`Filter.NeBot`). -/]
scoped instance instNeBot : abs.NeBot := habs.neBot

/-- Left multiplication by any scalar tends from `abs` to `abs`. -/
@[to_additive /-- Left addition by any element tends from `abs` to `abs`. -/]
lemma tendsto_const_mul (a : Γ) : Filter.Tendsto (a * ·) abs abs :=
  (habs.map_mul_eq a).le

/-- Pushforward along right multiplication by any scalar preserves `abs`. -/
@[to_additive (attr := simp)
/-- Pushforward along right addition by any element preserves `abs`. -/]
lemma map_mul_const_eq (a : Γ) : Filter.map (· * a) abs = abs := by
  simp_rw [mul_comm _ a]
  exact habs.map_mul_eq a

/-- Right multiplication by any scalar tends from `abs` to `abs`. -/
@[to_additive /-- Right addition by any element tends from `abs` to `abs`. -/]
lemma tendsto_mul_const (a : Γ) : Filter.Tendsto (· * a) abs abs :=
  (map_mul_const_eq a).le

/-- Pushforward along left multiplication by `a⁻¹` preserves `abs`. -/
@[to_additive /-- Pushforward along left addition by `-a` preserves `abs`. -/]
lemma map_inv_mul_eq (a : Γ) : Filter.map (a⁻¹ * ·) abs = abs :=
  habs.map_mul_eq a⁻¹

/-- Pushforward along division by any scalar preserves `abs`. -/
@[to_additive (attr := simp)
/-- Pushforward along subtraction by any element preserves `abs`. -/]
lemma map_div_const_eq (a : Γ) : Filter.map (· / a) abs = abs := by
  simp_rw [div_eq_mul_inv]
  exact map_mul_const_eq a⁻¹

/-- Pullback along left multiplication by any scalar preserves `abs`. -/
@[to_additive (attr := simp, grind =)
/-- Pullback along left addition by any element preserves `abs`. -/]
lemma comap_mul_eq (a : Γ) : Filter.comap (a * ·) abs = abs := by
  have heq : Filter.comap (Equiv.mulLeft a⁻¹).symm abs = Filter.map (Equiv.mulLeft a⁻¹) abs :=
    Filter.comap_equiv_symm (Equiv.mulLeft a⁻¹) abs
  simpa only [Equiv.mulLeft_symm_apply, inv_inv, Equiv.coe_mulLeft, habs.map_mul_eq a⁻¹] using heq

/-- Pullback along right multiplication by any scalar preserves `abs`. -/
@[to_additive (attr := simp)
/-- Pullback along right addition by any element preserves `abs`. -/]
lemma comap_mul_const_eq (a : Γ) : Filter.comap (· * a) abs = abs := by
  simp_rw [mul_comm _ a]
  exact comap_mul_eq a

/-- Eventual membership under left scalar translation in `abs`. -/
@[to_additive (attr := simp)
/-- Eventual membership under left additive translation in `abs`. -/]
lemma eventually_const_mul_iff (a : Γ) (p : Γ → Prop) :
    (∀ᶠ x in abs, p (a * x)) ↔ ∀ᶠ x in abs, p x := by
  rw [← Filter.eventually_map, habs.map_mul_eq a]

/-- Eventual membership under right scalar translation in `abs`. -/
@[to_additive (attr := simp)
/-- Eventual membership under right additive translation in `abs`. -/]
lemma eventually_mul_const_iff (a : Γ) (p : Γ → Prop) :
    (∀ᶠ x in abs, p (x * a)) ↔ ∀ᶠ x in abs, p x := by
  rw [← Filter.eventually_map, map_mul_const_eq a]

/-- Left multiplication by a constant preserves convergence to `abs`. -/
@[to_additive /-- Left addition by a constant preserves convergence to `abs`. -/]
lemma tendsto_const_mul_iff {α : Type*} {l : Filter α} {f : α → Γ} (a : Γ) :
    Filter.Tendsto (fun x ↦ a * f x) l abs ↔ Filter.Tendsto f l abs := by
  calc
    Filter.Tendsto (fun x ↦ a * f x) l abs
      ↔ Filter.Tendsto f l (Filter.comap (a * ·) abs) := Filter.tendsto_comap_iff.symm
    _ ↔ Filter.Tendsto f l abs := by rw [comap_mul_eq]

/-- Right multiplication by a constant preserves convergence to `abs`. -/
@[to_additive /-- Right addition by a constant preserves convergence to `abs`. -/]
lemma tendsto_mul_const_iff {α : Type*} {l : Filter α} {f : α → Γ} (a : Γ) :
    Filter.Tendsto (fun x ↦ f x * a) l abs ↔ Filter.Tendsto f l abs := by
  simp_rw [mul_comm _ a]
  exact tendsto_const_mul_iff a

end Basic

/-- A proper filter `abs` on a commutative group `Γ` is an absolute filter whenever left
multiplication by every scalar maps `abs` into itself (`Filter.Tendsto (a * ·) abs abs`). -/
@[to_additive
/-- A proper filter `abs` on a commutative additive group `Γ` is an additive absolute filter
whenever left addition by every element maps `abs` into itself. -/]
theorem of_tendsto {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [hne : abs.NeBot]
    (ht : ∀ a : Γ, Filter.Tendsto (a * ·) abs abs) : IsAbsoluteFilter abs where
  neBot := hne
  map_mul_eq a := by
    refine le_antisymm (ht a) ?_
    have hcomp : Filter.map (a * ·) (Filter.map (a⁻¹ * ·) abs) = abs := by
      rw [Filter.map_map]
      simp [Function.comp_def]
    calc
      abs = Filter.map (a * ·) (Filter.map (a⁻¹ * ·) abs) := hcomp.symm
      _ ≤ Filter.map (a * ·) abs := Filter.map_mono (ht a⁻¹)

/-- The product filter `abs₁ ×ˢ abs₂` of two absolute filters is an absolute filter on the
product group `Γ₁ × Γ₂`. -/
@[to_additive IsAddAbsoluteFilter.prod
/-- The product filter `abs₁ ×ˢ abs₂` of two additive absolute filters is an additive absolute
filter on the product group `Γ₁ × Γ₂`. -/]
theorem prod {Γ₁ Γ₂ : Type*} [CommGroup Γ₁] [CommGroup Γ₂]
    (abs₁ : Filter Γ₁) (abs₂ : Filter Γ₂) [IsAbsoluteFilter abs₁] [IsAbsoluteFilter abs₂] :
    IsAbsoluteFilter (abs₁ ×ˢ abs₂) where
  neBot := Filter.prod_neBot.mpr ⟨instNeBot, instNeBot⟩
  map_mul_eq a := by
    change Filter.map (fun x : Γ₁ × Γ₂ ↦ (a.1 * x.1, a.2 * x.2)) (abs₁ ×ˢ abs₂) = abs₁ ×ˢ abs₂
    rw [← Filter.prod_map_map_eq, map_mul_eq a.1, map_mul_eq a.2]

end IsAbsoluteFilter

/-- The filter `Filter.atTop` on a directed, nonempty ordered commutative additive group is an
additive absolute filter. -/
theorem isAddAbsoluteFilter_atTop {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [Nonempty G] [IsDirectedOrder G] :
    IsAddAbsoluteFilter (Filter.atTop : Filter G) :=
  IsAddAbsoluteFilter.of_tendsto fun a ↦ Filter.tendsto_atTop_add_const_left _ a Filter.tendsto_id

/-- Pushing forward an additive absolute filter along `Multiplicative.ofAdd` yields a
multiplicative absolute filter on `Multiplicative G`. -/
theorem isAbsoluteFilter_map_ofAdd {G : Type*} [AddCommGroup G] {f : Filter G}
    [hf : IsAddAbsoluteFilter f] :
    IsAbsoluteFilter (Filter.map Multiplicative.ofAdd f) where
  neBot := hf.neBot.map Multiplicative.ofAdd
  map_mul_eq a := by
    rw [Filter.map_map]
    have hcomp :
        ((a * ·) ∘ (Multiplicative.ofAdd : G → Multiplicative G)) =
          Multiplicative.ofAdd ∘ (Multiplicative.toAdd a + ·) := by
      funext x
      rfl
    rw [hcomp, ← Filter.map_map, hf.map_add_eq (Multiplicative.toAdd a)]

end AbsoluteFilter

/-! ### Standard Absolute on Positive Reals -/

section PosRealAbs

/-- The standard absolute on the multiplicative group `{a : ℝ // 0 < a}`, obtained by pulling back
the right-hand neighborhood filter `𝓝[>] (0 : ℝ)` along `Subtype.val`. -/
def posRealAbs : Filter {a : ℝ // 0 < a} :=
  Filter.comap Subtype.val (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem posRealAbs_def : posRealAbs = Filter.comap Subtype.val (𝓝[>] (0 : ℝ)) := by
  rfl

/-- Basis of upper-bounded intervals `{a : {a : ℝ // 0 < a} | (a : ℝ) < δ}` (`0 < δ`) for
`PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem hasBasis_posRealAbs :
    posRealAbs.HasBasis (0 < ·) (fun δ : ℝ ↦ {a : {a : ℝ // 0 < a} | (a : ℝ) < δ}) := by
  have hb : (𝓝[>] (0 : ℝ)).HasBasis (0 < ·) (Set.Ioo 0) := nhdsGT_basis (0 : ℝ)
  refine (hb.comap (Subtype.val : {a : ℝ // 0 < a} → ℝ)).congr (fun _ ↦ Iff.rfl) fun δ _ ↦ ?_
  ext a
  simp [Set.mem_Ioo, a.2]

/-- Membership characterization for `PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem mem_posRealAbs_iff {s : Set {a : ℝ // 0 < a}} :
    s ∈ posRealAbs ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ a : {a : ℝ // 0 < a}, (a : ℝ) < δ → a ∈ s :=
  hasBasis_posRealAbs.mem_iff.trans <| by simp [Set.subset_def]

/-- Convergence criterion into `PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem tendsto_posRealAbs_iff {α : Type*} {l : Filter α} {f : α → {a : ℝ // 0 < a}} :
    Filter.Tendsto f l posRealAbs ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ x in l, (f x : ℝ) < δ :=
  hasBasis_posRealAbs.tendsto_right_iff

/-- `PaperLib.EmergentAlgebra.posRealAbs` is an absolute filter on `{a : ℝ // 0 < a}`. -/
instance isAbsoluteFilter_posRealAbs : IsAbsoluteFilter posRealAbs where
  neBot := by
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp ht
    exact ⟨⟨δ / 2, half_pos hδ⟩, hsub ⟨half_pos hδ, half_lt_self hδ⟩⟩
  map_mul_eq a := by
    have hcomap : Filter.comap (a⁻¹ * ·) posRealAbs = posRealAbs := by
      rw [posRealAbs_def, Filter.comap_comap]
      have hcomp :
          (Subtype.val ∘ (a⁻¹ * ·) : {x : ℝ // 0 < x} → ℝ) =
            (((a⁻¹ : {x : ℝ // 0 < x}) : ℝ) * ·) ∘ Subtype.val := by
        funext x
        rfl
      rw [hcomp, ← Filter.comap_comap, comap_mulLeft_nhdsGT_zero a⁻¹.2]
    have heq :
        Filter.comap (Equiv.mulLeft a⁻¹) posRealAbs = Filter.map (Equiv.mulLeft a) posRealAbs := by
      simpa [Equiv.mulLeft_symm] using
        (Filter.comap_equiv_symm (Equiv.mulLeft a) posRealAbs)
    simpa [Equiv.coe_mulLeft] using heq.symm.trans hcomap

/-- The coercion `Subtype.val : {a : ℝ // 0 < a} → ℝ` tends to `𝓝[>] 0` along
`PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem tendsto_coe_posRealAbs :
    Filter.Tendsto (fun a : {a : ℝ // 0 < a} ↦ (a : ℝ)) posRealAbs (𝓝[>] 0) :=
  Filter.tendsto_comap

/-- The coercion `Subtype.val : {a : ℝ // 0 < a} → ℝ` tends to `𝓝 0` along
`PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem tendsto_coe_posRealAbs_nhds :
    Filter.Tendsto (fun a : {a : ℝ // 0 < a} ↦ (a : ℝ)) posRealAbs (𝓝 0) :=
  tendsto_coe_posRealAbs.mono_right nhdsWithin_le_nhds

/-- Every interval `{a : {a : ℝ // 0 < a} | (a : ℝ) < c}` with `0 < c` belongs to
`PaperLib.EmergentAlgebra.posRealAbs`. -/
theorem Ioo_mem_posRealAbs {c : ℝ} (hc : 0 < c) :
    {a : {a : ℝ // 0 < a} | (a : ℝ) < c} ∈ posRealAbs :=
  hasBasis_posRealAbs.mem_of_mem hc

/-- The unit interval `{a : {a : ℝ // 0 < a} | (a : ℝ) < 1}` belongs to
`PaperLib.EmergentAlgebra.posRealAbs`. -/
@[simp]
theorem Ioo_one_mem_posRealAbs :
    {a : {a : ℝ // 0 < a} | (a : ℝ) < 1} ∈ posRealAbs :=
  Ioo_mem_posRealAbs zero_lt_one

/-- Elements in `PaperLib.EmergentAlgebra.posRealAbs` eventually satisfy `(a : ℝ) < c` for any `0 <
c`. -/
theorem eventually_lt_posRealAbs {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : {a : ℝ // 0 < a} in posRealAbs, (a : ℝ) < c :=
  Ioo_mem_posRealAbs hc

/-- For any `ε : {a : ℝ // 0 < a}` with `(ε : ℝ) < 1`, the geometric sequence `ε ^ n` tends to
`PaperLib.EmergentAlgebra.posRealAbs` as `n → ∞`. -/
theorem tendsto_pow_posRealAbs_of_lt_one {ε : {a : ℝ // 0 < a}} (hε : (ε : ℝ) < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop posRealAbs := by
  rw [posRealAbs_def, Filter.tendsto_comap_iff]
  simpa only [Function.comp_def, Positive.val_pow] using
    tendsto_pow_atTop_nhdsWithin_zero_of_lt_one ε.2 hε

/-- Continuity of the canonical embedding `{a : ℝ // 0 < a} → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_posReal_val : Continuous (Subtype.val : {a : ℝ // 0 < a} → ℝ) :=
  continuous_subtype_val

/-- The canonical embedding `{a : ℝ // 0 < a} → ℝ` tends to `1` at `𝓝 1`. -/
theorem tendsto_posReal_val_nhds_one :
    Filter.Tendsto (fun a : {a : ℝ // 0 < a} ↦ (a : ℝ)) (𝓝 1) (𝓝 1) :=
  continuous_posReal_val.continuousAt

end PosRealAbs

/-! ### Standard Absolute on Multiplicative Integers -/

section IntTopAbs

/-- The standard absolute on `Multiplicative ℤ`, defined as the pushforward of `Filter.atTop`
on `ℤ` along `Multiplicative.ofAdd`. -/
def intTopAbs : Filter (Multiplicative ℤ) :=
  Filter.map Multiplicative.ofAdd Filter.atTop

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.intTopAbs`. -/
theorem intTopAbs_def : intTopAbs = Filter.map Multiplicative.ofAdd Filter.atTop := by
  rfl

/-- Filter basis for `PaperLib.EmergentAlgebra.intTopAbs` indexed by lower bounds `N : ℤ`. -/
theorem hasBasis_intTopAbs :
    intTopAbs.HasBasis (fun _ : ℤ ↦ True)
      (fun N : ℤ ↦ {x : Multiplicative ℤ | N ≤ Multiplicative.toAdd x}) := by
  refine (Filter.atTop_basis.map Multiplicative.ofAdd).congr (fun _ ↦ Iff.rfl) fun N _ ↦ ?_
  ext x
  simp

/-- Membership characterization for `PaperLib.EmergentAlgebra.intTopAbs`. -/
theorem mem_intTopAbs_iff {s : Set (Multiplicative ℤ)} :
    s ∈ intTopAbs ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → Multiplicative.ofAdd n ∈ s := by
  simp only [intTopAbs_def, Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]

/-- Convergence criterion into `PaperLib.EmergentAlgebra.intTopAbs`. -/
theorem tendsto_intTopAbs_iff {α : Type*} {l : Filter α} {f : α → Multiplicative ℤ} :
    Filter.Tendsto f l intTopAbs ↔ ∀ N : ℤ, ∀ᶠ x in l, N ≤ Multiplicative.toAdd (f x) :=
  hasBasis_intTopAbs.tendsto_right_iff.trans <| by simp

/-- `PaperLib.EmergentAlgebra.intTopAbs` is an absolute filter on `Multiplicative ℤ`. -/
instance isAbsoluteFilter_intTopAbs : IsAbsoluteFilter intTopAbs :=
  have h := isAddAbsoluteFilter_atTop (G := ℤ)
  @isAbsoluteFilter_map_ofAdd ℤ _ Filter.atTop h

/-- Characterization of when geometric powers `ε ^ n` tend to
`PaperLib.EmergentAlgebra.intTopAbs`. -/
theorem tendsto_pow_intTopAbs_iff {ε : Multiplicative ℤ} :
    Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop intTopAbs ↔ 0 < Multiplicative.toAdd ε := by
  rw [tendsto_intTopAbs_iff]
  simp only [toAdd_pow, nsmul_eq_mul]
  refine ⟨fun h ↦ ?_, fun hε N ↦ ?_⟩
  · by_contra hle
    push Not at hle
    obtain ⟨n, hn⟩ := (h 1).exists
    have hnonpos : (n : ℤ) * Multiplicative.toAdd ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hle
    omega
  · refine Filter.eventually_atTop.mpr ⟨N.toNat, fun n hn ↦ ?_⟩
    have hmul : (n : ℤ) * 1 ≤ (n : ℤ) * Multiplicative.toAdd ε :=
      mul_le_mul_of_nonneg_left hε (Int.natCast_nonneg n)
    omega

/-- For `ε : Multiplicative ℤ` with `0 < Multiplicative.toAdd ε`, the powers `ε ^ n` tend to
`PaperLib.EmergentAlgebra.intTopAbs` as `n → ∞`. -/
theorem tendsto_pow_intTopAbs_of_pos {ε : Multiplicative ℤ} (hε : 0 < Multiplicative.toAdd ε) :
    Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop intTopAbs :=
  tendsto_pow_intTopAbs_iff.mpr hε

/-- For `ε : Multiplicative ℤ` with `1 < Multiplicative.toAdd ε`, the powers `ε ^ n` tend to
`PaperLib.EmergentAlgebra.intTopAbs` as `n → ∞`. -/
theorem tendsto_pow_intTopAbs_of_one_lt {ε : Multiplicative ℤ} (hε : 1 < Multiplicative.toAdd ε) :
    Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop intTopAbs :=
  tendsto_pow_intTopAbs_of_pos (zero_lt_one.trans hε)

end IntTopAbs

/-! ### Standard Absolute on Nonzero Complex Numbers -/

section ComplexUnitsAbs

/-- The standard absolute on `ℂˣ`, obtained by pulling back the punctured neighborhood filter
`𝓝[≠] (0 : ℂ)` along `Units.val`. -/
noncomputable def complexUnitsAbs : Filter ℂˣ :=
  Filter.comap Units.val (𝓝[≠] (0 : ℂ))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem complexUnitsAbs_def : complexUnitsAbs = Filter.comap Units.val (𝓝[≠] (0 : ℂ)) := by
  rfl

/-- Filter basis of punctured open balls `{w : ℂˣ | ‖(w : ℂ)‖ < r}` (`0 < r`) for
`PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem hasBasis_complexUnitsAbs :
    complexUnitsAbs.HasBasis (0 < ·) (fun r : ℝ ↦ {w : ℂˣ | ‖(w : ℂ)‖ < r}) := by
  have hb : (𝓝[≠] (0 : ℂ)).HasBasis (0 < ·) (fun r : ℝ ↦ Metric.ball (0 : ℂ) r ∩ {0}ᶜ) :=
    nhdsWithin_hasBasis Metric.nhds_basis_ball {0}ᶜ
  refine (hb.comap (Units.val : ℂˣ → ℂ)).congr (fun _ ↦ Iff.rfl) fun r _ ↦ ?_
  ext w
  simp [Metric.mem_ball, dist_zero_right, w.ne_zero]

/-- Membership characterization for `PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem mem_complexUnitsAbs_iff {s : Set ℂˣ} :
    s ∈ complexUnitsAbs ↔ ∃ r : ℝ, 0 < r ∧ ∀ w : ℂˣ, ‖(w : ℂ)‖ < r → w ∈ s :=
  hasBasis_complexUnitsAbs.mem_iff.trans <| by simp [Set.subset_def]

/-- Convergence criterion into `PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem tendsto_complexUnitsAbs_iff {α : Type*} {l : Filter α} {f : α → ℂˣ} :
    Filter.Tendsto f l complexUnitsAbs ↔ ∀ r : ℝ, 0 < r → ∀ᶠ x in l, ‖((f x : ℂˣ) : ℂ)‖ < r :=
  hasBasis_complexUnitsAbs.tendsto_right_iff

/-- `PaperLib.EmergentAlgebra.complexUnitsAbs` is an absolute filter on `ℂˣ`. -/
instance isAbsoluteFilter_complexUnitsAbs : IsAbsoluteFilter complexUnitsAbs where
  neBot := by
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨r, hr, hsub⟩ :=
      (nhdsWithin_hasBasis Metric.nhds_basis_ball {0}ᶜ).mem_iff.mp ht
    have hhalf_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
    refine ⟨Units.mk0 ((r / 2 : ℝ) : ℂ) hhalf_ne, hsub ⟨?_, hhalf_ne⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Units.val_mk0,
      Complex.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  map_mul_eq w := by
    have hcomap_nhds :
        Filter.comap (((w⁻¹ : ℂˣ) : ℂ) * ·) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] (0 : ℂ) := by
      have hw0 : ((w⁻¹ : ℂˣ) : ℂ) ≠ 0 := w⁻¹.ne_zero
      rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal]
      have h0 : Filter.comap (((w⁻¹ : ℂˣ) : ℂ) * ·) (𝓝 (0 : ℂ)) = 𝓝 0 := by
        simpa using (Homeomorph.mulLeft₀ ((w⁻¹ : ℂˣ) : ℂ) hw0).comap_nhds_eq 0
      have hpre : (((w⁻¹ : ℂˣ) : ℂ) * ·) ⁻¹' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
        ext z
        simp
      rw [h0, hpre]
    have hcomap : Filter.comap (w⁻¹ * ·) complexUnitsAbs = complexUnitsAbs := by
      rw [complexUnitsAbs_def, Filter.comap_comap]
      have hcomp :
          (Units.val ∘ (w⁻¹ * ·) : ℂˣ → ℂ) = (((w⁻¹ : ℂˣ) : ℂ) * ·) ∘ Units.val := by
        funext x
        rfl
      rw [hcomp, ← Filter.comap_comap, hcomap_nhds]
    have heq :
        Filter.comap (Equiv.mulLeft w⁻¹) complexUnitsAbs =
          Filter.map (Equiv.mulLeft w) complexUnitsAbs := by
      simpa [Equiv.mulLeft_symm] using
        (Filter.comap_equiv_symm (Equiv.mulLeft w) complexUnitsAbs)
    simpa [Equiv.coe_mulLeft] using heq.symm.trans hcomap

/-- The norm `w ↦ ‖(w : ℂ)‖` tends to `𝓝[>] 0` along `PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem tendsto_norm_complexUnitsAbs :
    Filter.Tendsto (fun w : ℂˣ ↦ ‖(w : ℂ)‖) complexUnitsAbs (𝓝[>] 0) :=
  tendsto_norm_nhdsNE_zero.comp Filter.tendsto_comap

/-- The norm `w ↦ ‖(w : ℂ)‖` tends to `𝓝 0` along `PaperLib.EmergentAlgebra.complexUnitsAbs`. -/
theorem tendsto_norm_complexUnitsAbs_nhds :
    Filter.Tendsto (fun w : ℂˣ ↦ ‖(w : ℂ)‖) complexUnitsAbs (𝓝 0) :=
  tendsto_norm_complexUnitsAbs.mono_right nhdsWithin_le_nhds

/-- Elements in `PaperLib.EmergentAlgebra.complexUnitsAbs` eventually satisfy `‖(w : ℂ)‖ < r` for
any
`0 < r`. -/
theorem eventually_norm_lt_complexUnitsAbs {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w : ℂˣ in complexUnitsAbs, ‖(w : ℂ)‖ < r :=
  hasBasis_complexUnitsAbs.mem_of_mem hr

/-- For any `w : ℂˣ` with `‖(w : ℂ)‖ < 1`, the geometric sequence `w ^ n` tends to
`PaperLib.EmergentAlgebra.complexUnitsAbs` as `n → ∞`. -/
theorem tendsto_pow_complexUnitsAbs_of_norm_lt_one {w : ℂˣ} (hw : ‖(w : ℂ)‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ w ^ n) Filter.atTop complexUnitsAbs := by
  rw [tendsto_complexUnitsAbs_iff]
  intro r hr
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖(w : ℂ)‖ ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw
  exact (hlim.eventually (Iio_mem_nhds hr)).mono fun n hn ↦ by
    simpa [Units.val_pow_eq_pow_val, Complex.norm_pow] using hn

end ComplexUnitsAbs

end PaperLib.EmergentAlgebra
