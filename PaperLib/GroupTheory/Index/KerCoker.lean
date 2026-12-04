module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Comp
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.Index.PrimaryComponent
import TauCeti.GroupTheory.Index.Quotient

/-!
# Kernel–Cokernel Index Ratios of Group Homomorphisms

For a homomorphism `f : A →* B` between arbitrary (not necessarily commutative) groups, the coset
index `f.range.index` (`[B : f(A)]`) and kernel order `Nat.card f.ker` (`#ker(f)`) measure the size
of the cokernel coset space and kernel of `f`. When both quantities are finite—captured here by the
predicate `MonoidHom.HasFiniteKerCoker f` (and its additive counterpart
`AddMonoidHom.HasFiniteKerCoker f`)—their rational quotient

`f.indexRatio = (f.range.index : ℚ) / (Nat.card f.ker : ℚ)`

is strictly positive and multiplicative along compositions (`(g.comp f).indexRatio = g.indexRatio *
f.indexRatio`). Outside `HasFiniteKerCoker`, Mathlib's conventions `Subgroup.index = 0` on infinite
coset spaces and `Nat.card = 0` on infinite types send `f.indexRatio` to `0`; the positivity and
vanishing characterizations `indexRatio_pos_iff` and `indexRatio_eq_zero_iff` isolate this boundary
explicitly.

Building on `TauCeti.GroupTheory.Index.{Basic,Comp,Quotient,NSmul,PrimaryComponent}`, this module
establishes:
1. The predicate `MonoidHom.HasFiniteKerCoker`, its equivalence-invariance and finiteness-transfer
   laws, closure under composition, and the sharp two-out-of-three calculus for composites `g ∘ f`
   whose composite has finite kernel and finite-index range (`Finite g.ker ↔ f.range.FiniteIndex`).
2. The rational kernel–cokernel index ratio `MonoidHom.indexRatio` (also known as the Herbrand
   quotient or `z`-ratio in arithmetic duality), its positivity/vanishing trichotomy, values on
   bijections and endomorphisms of finite groups, invariance under group equivalences, and
   multiplicativity on composites.
3. The quotient comparison identity `MonoidHom.indexRatio_mul_card_comap` relating `f.indexRatio`
   to the image index modulo a normal subgroup `S ≤ B`.
4. The rank power law `AddMonoidHom.indexRatio_nsmulAddMonoidHom_of_fg` (and multiplicative
   `MonoidHom.indexRatio_powMonoidHom_of_fg`), showing that for a finitely generated commutative
   group `G` and `n ≠ 0`, multiplication by `n` satisfies `HasFiniteKerCoker` with
   `indexRatio = (n : ℚ) ^ Module.finrank ℤ G`, cancelling the finite `n`-torsion order.
5. The local primary-component formula `AddMonoidHom.indexRatio_eq_div_card_primaryComponent` for
   homomorphisms `f : A →+ B` and `g : B →+ A` satisfying `g ∘ f = n • id` and `f ∘ g = n • id` in
   the presence of finite-index subgroups where multiplication by `n` is injective on `A` and
   bijective on `B`.

## Main declarations

* `MonoidHom.HasFiniteKerCoker`, `AddMonoidHom.HasFiniteKerCoker`: predicate asserting
  `Finite f.ker ∧ f.range.FiniteIndex`.
* `MonoidHom.HasFiniteKerCoker.comp`, `MonoidHom.HasFiniteKerCoker.of_comp_of_finite_ker`,
  `MonoidHom.HasFiniteKerCoker.of_comp_of_finiteIndex_range`,
  `MonoidHom.HasFiniteKerCoker.finite_ker_iff_finiteIndex_range_of_comp`: composition closure and
  two-out-of-three calculus for `HasFiniteKerCoker`.
* `MonoidHom.indexRatio`, `AddMonoidHom.indexRatio`: rational kernel–cokernel index ratio
  `(f.range.index : ℚ) / (Nat.card f.ker : ℚ)`.
* `MonoidHom.indexRatio_pos_iff`, `MonoidHom.indexRatio_eq_zero_iff`: exact positivity and
  totalized-zero characterizations in terms of `HasFiniteKerCoker`.
* `MonoidHom.indexRatio_eq_card_div_card`, `MonoidHom.indexRatio_endomorphism_of_finite`: order
  ratio formula from a finite domain and unit index ratio for endomorphisms of finite groups.
* `MonoidHom.HasFiniteKerCoker.indexRatio_comp`: multiplicativity
  `(g.comp f).indexRatio = g.indexRatio * f.indexRatio`.
* `MonoidHom.indexRatio_mul_card_comap`, `AddMonoidHom.indexRatio_mul_card_comap`: normal-subgroup
  quotient comparison formula for `indexRatio`.
* `AddMonoidHom.hasFiniteKerCoker_nsmulAddMonoidHom_of_fg`,
  `AddMonoidHom.indexRatio_nsmulAddMonoidHom_of_fg`,
  `MonoidHom.hasFiniteKerCoker_powMonoidHom_of_fg`,
  `MonoidHom.indexRatio_powMonoidHom_of_fg`: finitely generated commutative group rank formulas.
* `AddMonoidHom.hasFiniteKerCoker_of_comp_eq_nsmul`,
  `AddMonoidHom.indexRatio_eq_div_card_primaryComponent`: primary-component ratio formula for
  homomorphisms invertible up to `n`.
* `AddMonoidHom.int_prod_zmod_two_nsmul_indexRatio_witness`,
  `AddMonoidHom.int_zero_not_hasFiniteKerCoker_witness`: `[Nontrivial]` positive and negative
  witnesses on `ℤ × ZMod 2` and `ℤ`.
-/

public section

namespace MonoidHom

section Group

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-! ### `HasFiniteKerCoker` and two-out-of-three calculus -/

/-- A group homomorphism `f : A →* B` has *finite kernel and finite-index range* if `f.ker` is a
finite subgroup of `A` and `f.range` has finite index in `B`. When `f.range` is normal (for
instance when `B` is commutative), `f.range.index` is the order of the cokernel `B ⧸ f.range`. -/
@[to_additive /-- An additive group homomorphism `f : A →+ B` has *finite kernel and finite-index
range* if `f.ker` is a finite subgroup of `A` and `f.range` has finite index in `B`. When
`f.range` is normal (for instance when `B` is commutative), `f.range.index` is the order of the
cokernel `B ⧸ f.range`. -/]
def HasFiniteKerCoker (f : A →* B) : Prop :=
  Finite f.ker ∧ f.range.FiniteIndex

/-- Definitional unfolding of `MonoidHom.HasFiniteKerCoker`. -/
@[to_additive /-- Definitional unfolding of `AddMonoidHom.HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_def (f : A →* B) :
    f.HasFiniteKerCoker = (Finite f.ker ∧ f.range.FiniteIndex) := by
  rfl

/-- `f.HasFiniteKerCoker` holds if and only if `f.ker` is finite and `f.range` has finite index. -/
@[to_additive (attr := simp, grind =) /-- `f.HasFiniteKerCoker` holds if and only if `f.ker` is
finite and `f.range` has finite index. -/]
theorem hasFiniteKerCoker_iff (f : A →* B) :
    f.HasFiniteKerCoker ↔ Finite f.ker ∧ f.range.FiniteIndex := by
  rfl

/-- Projection extracting finiteness of `f.ker` from `f.HasFiniteKerCoker`. -/
@[to_additive /-- Projection extracting finiteness of `f.ker` from `f.HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.finite_ker {f : A →* B} (hf : f.HasFiniteKerCoker) : Finite f.ker :=
  hf.1

/-- Projection extracting `f.range.FiniteIndex` from `f.HasFiniteKerCoker`. -/
@[to_additive /-- Projection extracting `f.range.FiniteIndex` from `f.HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.finiteIndex_range {f : A →* B} (hf : f.HasFiniteKerCoker) :
    f.range.FiniteIndex :=
  hf.2

/-- If `f` satisfies `HasFiniteKerCoker`, then `Nat.card f.ker` is nonzero. -/
@[to_additive /-- If `f` satisfies `HasFiniteKerCoker`, then `Nat.card f.ker` is nonzero. -/]
theorem HasFiniteKerCoker.card_ker_ne_zero {f : A →* B} (hf : f.HasFiniteKerCoker) :
    Nat.card f.ker ≠ 0 := by
  have := hf.finite_ker
  exact Nat.card_pos.ne'

/-- If `f` satisfies `HasFiniteKerCoker`, then `f.range.index` is nonzero. -/
@[to_additive /-- If `f` satisfies `HasFiniteKerCoker`, then `f.range.index` is nonzero. -/]
theorem HasFiniteKerCoker.index_range_ne_zero {f : A →* B} (hf : f.HasFiniteKerCoker) :
    f.range.index ≠ 0 :=
  hf.finiteIndex_range.index_ne_zero

/-- A bijective group homomorphism has trivial (hence finite) kernel and full (hence finite-index)
range. -/
@[to_additive /-- A bijective additive group homomorphism has trivial (hence finite) kernel and
full (hence finite-index) range. -/]
theorem hasFiniteKerCoker_of_bijective {f : A →* B} (hf : Function.Bijective f) :
    f.HasFiniteKerCoker := by
  have hker : f.ker = ⊥ := (ker_eq_bot_iff f).mpr hf.1
  have hrange : f.range = ⊤ := f.range_eq_top_of_surjective hf.2
  rw [hasFiniteKerCoker_iff, hker, hrange]
  exact ⟨inferInstance, inferInstance⟩

/-- The identity homomorphism on any group satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- The identity homomorphism on any additive group satisfies
`HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_id : (MonoidHom.id A).HasFiniteKerCoker :=
  hasFiniteKerCoker_of_bijective Function.bijective_id

/-- Any multiplicative equivalence coerced to `A →* B` satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- Any additive equivalence coerced to `A →+ B` satisfies `HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_coe_mulEquiv (e : A ≃* B) : (e : A →* B).HasFiniteKerCoker :=
  hasFiniteKerCoker_of_bijective e.bijective

/-- Any homomorphism between finite groups satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- Any homomorphism between finite additive groups satisfies `HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_of_finite [Finite A] [Finite B] (f : A →* B) : f.HasFiniteKerCoker :=
  ⟨inferInstance, inferInstance⟩

/-- A homomorphism satisfying `HasFiniteKerCoker` transfers finiteness in both directions between
its domain and codomain. -/
@[to_additive /-- An additive homomorphism satisfying `HasFiniteKerCoker` transfers finiteness in
both directions between its domain and codomain. -/]
theorem HasFiniteKerCoker.finite_iff {f : A →* B} (hf : f.HasFiniteKerCoker) :
    Finite A ↔ Finite B := by
  constructor
  · intro _
    have hrange : Finite f.range := Set.finite_range f
    refine Nat.finite_of_card_ne_zero ?_
    rw [← f.range.card_mul_index]
    exact mul_ne_zero Nat.card_pos.ne' hf.index_range_ne_zero
  · intro _
    have := hf.finite_ker
    refine Nat.finite_of_card_ne_zero ?_
    rw [← Subgroup.card_ker_mul_card_range f]
    exact mul_ne_zero hf.card_ker_ne_zero Nat.card_pos.ne'

/-- `HasFiniteKerCoker` is closed under composition of group homomorphisms. -/
@[to_additive /-- `HasFiniteKerCoker` is closed under composition of additive group
homomorphisms. -/]
theorem HasFiniteKerCoker.comp {f : A →* B} {g : B →* C} (hg : g.HasFiniteKerCoker)
    (hf : f.HasFiniteKerCoker) : (g.comp f).HasFiniteKerCoker := by
  have := hf.finiteIndex_range
  have := hg.finiteIndex_range
  have hfi : (g.comp f).range.FiniteIndex := finiteIndex_range_comp f g
  refine ⟨Nat.finite_of_card_ne_zero ?_, hfi⟩
  intro hker0
  have hid := index_range_comp_mul_card_ker_mul_card_ker f g
  rw [hker0, mul_zero] at hid
  exact mul_ne_zero hfi.index_ne_zero (mul_ne_zero hf.card_ker_ne_zero hg.card_ker_ne_zero) hid

@[to_additive]
private lemma HasFiniteKerCoker.finite_ker_right_of_comp {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) : Finite f.ker := by
  have := hcomp.finite_ker
  have hle : f.ker ≤ (g.comp f).ker := fun x hx ↦ by simp [mem_ker.mp hx]
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

@[to_additive]
private lemma HasFiniteKerCoker.finiteIndex_range_left_of_comp {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) : g.range.FiniteIndex := by
  have := hcomp.finiteIndex_range
  have hle : (g.comp f).range ≤ g.range := by
    rw [range_comp]
    exact Subgroup.map_le_range g f.range
  exact Subgroup.finiteIndex_of_le hle

/-- **Two-out-of-three kernel–cokernel equivalence for a composite**: whenever `(g.comp f)`
satisfies `HasFiniteKerCoker`, `f.ker` is automatically finite and `g.range` automatically has
finite index, while `Finite g.ker` holds if and only if `f.range.FiniteIndex` holds. -/
@[to_additive /-- **Two-out-of-three kernel–cokernel equivalence for a composite**: whenever
`(g.comp f)` satisfies `HasFiniteKerCoker`, `f.ker` is automatically finite and `g.range`
automatically has finite index, while `Finite g.ker` holds if and only if `f.range.FiniteIndex`
holds. -/]
theorem HasFiniteKerCoker.finite_ker_iff_finiteIndex_range_of_comp {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) : Finite g.ker ↔ f.range.FiniteIndex := by
  have hfin_fker : Finite f.ker := hcomp.finite_ker_right_of_comp
  have hfi_grange : g.range.FiniteIndex := hcomp.finiteIndex_range_left_of_comp
  have hid := index_range_comp_mul_card_ker_mul_card_ker f g
  constructor
  · intro _
    refine ⟨fun hidx0 ↦ ?_⟩
    rw [hidx0, mul_zero, zero_mul] at hid
    exact mul_ne_zero hcomp.index_range_ne_zero (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') hid
  · intro hfi_frange
    refine Nat.finite_of_card_ne_zero fun hcard0 ↦ ?_
    rw [hcard0, mul_zero, mul_zero] at hid
    exact mul_ne_zero (mul_ne_zero hfi_grange.index_ne_zero hfi_frange.index_ne_zero)
      hcomp.card_ker_ne_zero hid.symm

/-- If `g.comp f` satisfies `HasFiniteKerCoker` and `g.ker` is finite, then both `f` and `g`
satisfy `HasFiniteKerCoker`. -/
@[to_additive /-- If `g.comp f` satisfies `HasFiniteKerCoker` and `g.ker` is finite, then both `f`
and `g` satisfy `HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.of_comp_of_finite_ker {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) [Finite g.ker] :
    f.HasFiniteKerCoker ∧ g.HasFiniteKerCoker :=
  ⟨⟨hcomp.finite_ker_right_of_comp,
      hcomp.finite_ker_iff_finiteIndex_range_of_comp.mp inferInstance⟩,
    ⟨inferInstance, hcomp.finiteIndex_range_left_of_comp⟩⟩

/-- If `g.comp f` satisfies `HasFiniteKerCoker` and `f.range` has finite index, then both `f` and
`g` satisfy `HasFiniteKerCoker`. -/
@[to_additive /-- If `g.comp f` satisfies `HasFiniteKerCoker` and `f.range` has finite index, then
both `f` and `g` satisfy `HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.of_comp_of_finiteIndex_range {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) [f.range.FiniteIndex] :
    f.HasFiniteKerCoker ∧ g.HasFiniteKerCoker := by
  have := hcomp.finite_ker_iff_finiteIndex_range_of_comp.mpr inferInstance
  exact hcomp.of_comp_of_finite_ker

/-- Two-out-of-three left cancellation: if `g.comp f` and `g` satisfy `HasFiniteKerCoker`, then
`f` satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- Two-out-of-three left cancellation: if `g.comp f` and `g` satisfy
`HasFiniteKerCoker`, then `f` satisfies `HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.of_comp_left {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) (hg : g.HasFiniteKerCoker) : f.HasFiniteKerCoker := by
  have := hg.finite_ker
  exact hcomp.of_comp_of_finite_ker.1

/-- Two-out-of-three right cancellation: if `g.comp f` and `f` satisfy `HasFiniteKerCoker`, then
`g` satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- Two-out-of-three right cancellation: if `g.comp f` and `f` satisfy
`HasFiniteKerCoker`, then `g` satisfies `HasFiniteKerCoker`. -/]
theorem HasFiniteKerCoker.of_comp_right {f : A →* B} {g : B →* C}
    (hcomp : (g.comp f).HasFiniteKerCoker) (hf : f.HasFiniteKerCoker) : g.HasFiniteKerCoker := by
  have := hf.finiteIndex_range
  exact hcomp.of_comp_of_finiteIndex_range.2

/-- Precomposing `f` with a multiplicative equivalence preserves `HasFiniteKerCoker`. -/
@[to_additive /-- Precomposing `f` with an additive equivalence preserves `HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_comp_mulEquiv {A' : Type*} [Group A'] (f : A →* B) (e : A' ≃* A) :
    (f.comp (e : A' →* A)).HasFiniteKerCoker ↔ f.HasFiniteKerCoker :=
  ⟨fun h ↦ h.of_comp_right (hasFiniteKerCoker_coe_mulEquiv e),
    fun h ↦ h.comp (hasFiniteKerCoker_coe_mulEquiv e)⟩

/-- Postcomposing `f` with a multiplicative equivalence preserves `HasFiniteKerCoker`. -/
@[to_additive /-- Postcomposing `f` with an additive equivalence preserves `HasFiniteKerCoker`. -/]
theorem hasFiniteKerCoker_mulEquiv_comp {B' : Type*} [Group B'] (e : B ≃* B') (f : A →* B) :
    ((e : B →* B').comp f).HasFiniteKerCoker ↔ f.HasFiniteKerCoker :=
  ⟨fun h ↦ h.of_comp_left (hasFiniteKerCoker_coe_mulEquiv e),
    fun h ↦ (hasFiniteKerCoker_coe_mulEquiv e).comp h⟩

/-! ### Rational kernel–cokernel index ratio `indexRatio` -/

/-- The rational *kernel–cokernel index ratio* `(f.range.index : ℚ) / (Nat.card f.ker : ℚ)` of a
group homomorphism `f : A →* B`. When `f` satisfies `HasFiniteKerCoker`, this is the positive
rational ratio `[B : f(A)] / #ker(f)`; when either `f.ker` is infinite or `f.range` has infinite
index, Mathlib's conventions `Nat.card = 0` and `Subgroup.index = 0` evaluate `f.indexRatio` to
`0` (characterized by `indexRatio_pos_iff` and `indexRatio_eq_zero_iff`). -/
@[to_additive /-- The rational *kernel–cokernel index ratio*
`(f.range.index : ℚ) / (Nat.card f.ker : ℚ)` of an additive group homomorphism `f : A →+ B`. When
`f` satisfies `HasFiniteKerCoker`, this is the positive rational ratio `[B : f(A)] / #ker(f)`;
when either `f.ker` is infinite or `f.range` has infinite index, Mathlib's conventions
`Nat.card = 0` and `AddSubgroup.index = 0` evaluate `f.indexRatio` to `0` (characterized by
`indexRatio_pos_iff` and `indexRatio_eq_zero_iff`). -/]
noncomputable def indexRatio (f : A →* B) : ℚ :=
  (f.range.index : ℚ) / (Nat.card f.ker : ℚ)

/-- Definitional unfolding of `MonoidHom.indexRatio`. -/
@[to_additive /-- Definitional unfolding of `AddMonoidHom.indexRatio`. -/]
theorem indexRatio_def (f : A →* B) :
    f.indexRatio = (f.range.index : ℚ) / (Nat.card f.ker : ℚ) := by
  rfl

/-- `f.indexRatio` is always nonnegative. -/
@[to_additive /-- `f.indexRatio` is always nonnegative. -/]
theorem indexRatio_nonneg (f : A →* B) : 0 ≤ f.indexRatio :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `f.indexRatio` is strictly positive if and only if `f` satisfies `HasFiniteKerCoker`. -/
@[to_additive (attr := simp, grind =) /-- `f.indexRatio` is strictly positive if and only if `f`
satisfies `HasFiniteKerCoker`. -/]
theorem indexRatio_pos_iff (f : A →* B) : 0 < f.indexRatio ↔ f.HasFiniteKerCoker := by
  rw [indexRatio_def, hasFiniteKerCoker_iff]
  constructor
  · intro hpos
    have hnum : f.range.index ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hden : Nat.card f.ker ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, div_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨Nat.finite_of_card_ne_zero hden, ⟨hnum⟩⟩
  · rintro ⟨hker, hrange⟩
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrange.index_ne_zero))
      (Nat.cast_pos.mpr Nat.card_pos)

/-- `f.indexRatio` vanishes if and only if `f` fails `HasFiniteKerCoker`. -/
@[to_additive (attr := simp, grind =) /-- `f.indexRatio` vanishes if and only if `f` fails
`HasFiniteKerCoker`. -/]
theorem indexRatio_eq_zero_iff (f : A →* B) : f.indexRatio = 0 ↔ ¬ f.HasFiniteKerCoker := by
  rw [← indexRatio_pos_iff]
  exact ⟨fun h hpos ↦ hpos.ne' h, fun h ↦ le_antisymm (not_lt.mp h) (indexRatio_nonneg f)⟩

/-- `f.indexRatio` is nonzero if and only if `f` satisfies `HasFiniteKerCoker`. -/
@[to_additive /-- `f.indexRatio` is nonzero if and only if `f` satisfies `HasFiniteKerCoker`. -/]
theorem indexRatio_ne_zero_iff (f : A →* B) : f.indexRatio ≠ 0 ↔ f.HasFiniteKerCoker := by
  rw [ne_eq, indexRatio_eq_zero_iff, not_not]

/-- A bijective group homomorphism has `indexRatio` equal to `1`. -/
@[to_additive indexRatio_eq_one_of_bijective
  /-- A bijective additive group homomorphism has `indexRatio` equal to `1`. -/]
theorem indexRatio_eq_one_of_bijective {f : A →* B} (hf : Function.Bijective f) :
    f.indexRatio = 1 := by
  have hker : f.ker = ⊥ := (ker_eq_bot_iff f).mpr hf.1
  have hrange : f.range = ⊤ := f.range_eq_top_of_surjective hf.2
  rw [indexRatio_def, hker, hrange, Subgroup.index_top, Subgroup.card_bot]
  simp

/-- The identity homomorphism on any group has `indexRatio` equal to `1`. -/
@[to_additive (attr := simp, grind =) /-- The identity homomorphism on any additive group has
`indexRatio` equal to `1`. -/]
theorem indexRatio_id : (MonoidHom.id A).indexRatio = 1 :=
  indexRatio_eq_one_of_bijective Function.bijective_id

/-- Any multiplicative equivalence coerced to `A →* B` has `indexRatio` equal to `1`. -/
@[to_additive (attr := simp, grind =) /-- Any additive equivalence coerced to `A →+ B` has
`indexRatio` equal to `1`. -/]
theorem indexRatio_coe_mulEquiv (e : A ≃* B) : (e : A →* B).indexRatio = 1 :=
  indexRatio_eq_one_of_bijective e.bijective

/-- For any homomorphism `f : A →* B` from a finite group `A`, `f.indexRatio` equals
`(Nat.card B : ℚ) / (Nat.card A : ℚ)` (with positive denominators `#ker(f) ≥ 1` and `#A ≥ 1`, and
both sides vanishing if `B` is infinite). In particular, between finite groups `f.indexRatio`
depends only on the ambient group orders `#B / #A`. -/
@[to_additive indexRatio_eq_card_div_card /-- For any homomorphism `f : A →+ B` from a finite
additive group `A`, `f.indexRatio` equals `(Nat.card B : ℚ) / (Nat.card A : ℚ)` (with positive
denominators `#ker(f) ≥ 1` and `#A ≥ 1`, and both sides vanishing if `B` is infinite). In
particular, between finite additive groups `f.indexRatio` depends only on the ambient group orders
`#B / #A`. -/]
theorem indexRatio_eq_card_div_card [Finite A] (f : A →* B) :
    f.indexRatio = (Nat.card B : ℚ) / (Nat.card A : ℚ) := by
  have hrange : Finite f.range := Set.finite_range f
  have hrcard : (Nat.card f.range : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [indexRatio_def, ← mul_div_mul_right (f.range.index : ℚ) (Nat.card f.ker : ℚ) hrcard]
  norm_cast
  rw [f.range.index_mul_card, Subgroup.card_ker_mul_card_range f]

/-- Every endomorphism of a finite group has `indexRatio` equal to `1`. -/
@[to_additive /-- Every endomorphism of a finite additive group has `indexRatio` equal to `1`. -/]
theorem indexRatio_endomorphism_of_finite [Finite A] (f : A →* A) : f.indexRatio = 1 := by
  rw [indexRatio_eq_card_div_card, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- **Multiplicativity of `indexRatio` along composites**: if `f : A →* B` and `g : B →* C` satisfy
`HasFiniteKerCoker`, then `(g.comp f).indexRatio = g.indexRatio * f.indexRatio`. -/
@[to_additive /-- **Multiplicativity of `indexRatio` along composites**: if `f : A →+ B` and
`g : B →+ C` satisfy `HasFiniteKerCoker`, then
`(g.comp f).indexRatio = g.indexRatio * f.indexRatio`. -/]
theorem HasFiniteKerCoker.indexRatio_comp {f : A →* B} {g : B →* C} (hg : g.HasFiniteKerCoker)
    (hf : f.HasFiniteKerCoker) : (g.comp f).indexRatio = g.indexRatio * f.indexRatio := by
  have hf0 : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.card_ker_ne_zero
  have hg0 : (Nat.card g.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.card_ker_ne_zero
  have hgf0 : (Nat.card (g.comp f).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hg.comp hf).card_ker_ne_zero
  have hid : ((g.comp f).range.index : ℚ) * ((Nat.card f.ker : ℚ) * (Nat.card g.ker : ℚ)) =
      (g.range.index : ℚ) * (f.range.index : ℚ) * (Nat.card (g.comp f).ker : ℚ) := by
    exact_mod_cast index_range_comp_mul_card_ker_mul_card_ker f g
  rw [indexRatio_def, indexRatio_def, indexRatio_def, div_mul_div_comm,
    div_eq_div_iff hgf0 (mul_ne_zero hg0 hf0)]
  calc
    ((g.comp f).range.index : ℚ) * ((Nat.card g.ker : ℚ) * (Nat.card f.ker : ℚ)) =
        ((g.comp f).range.index : ℚ) * ((Nat.card f.ker : ℚ) * (Nat.card g.ker : ℚ)) := by
      ring
    _ = (g.range.index : ℚ) * (f.range.index : ℚ) * (Nat.card (g.comp f).ker : ℚ) := hid

/-- Precomposing `f` with a multiplicative equivalence leaves `indexRatio` unchanged, with no
finiteness assumption on `f`. -/
@[to_additive (attr := simp, grind =) /-- Precomposing `f` with an additive equivalence leaves
`indexRatio` unchanged, with no finiteness assumption on `f`. -/]
theorem indexRatio_comp_mulEquiv {A' : Type*} [Group A'] (f : A →* B) (e : A' ≃* A) :
    (f.comp (e : A' →* A)).indexRatio = f.indexRatio := by
  by_cases hf : f.HasFiniteKerCoker
  · rw [hf.indexRatio_comp (hasFiniteKerCoker_coe_mulEquiv e), indexRatio_coe_mulEquiv, mul_one]
  · rw [(indexRatio_eq_zero_iff _).mpr ((hasFiniteKerCoker_comp_mulEquiv f e).not.mpr hf),
      (indexRatio_eq_zero_iff f).mpr hf]

/-- Postcomposing `f` with a multiplicative equivalence leaves `indexRatio` unchanged, with no
finiteness assumption on `f`. -/
@[to_additive (attr := simp, grind =) /-- Postcomposing `f` with an additive equivalence leaves
`indexRatio` unchanged, with no finiteness assumption on `f`. -/]
theorem indexRatio_mulEquiv_comp {B' : Type*} [Group B'] (e : B ≃* B') (f : A →* B) :
    ((e : B →* B').comp f).indexRatio = f.indexRatio := by
  by_cases hf : f.HasFiniteKerCoker
  · rw [(hasFiniteKerCoker_coe_mulEquiv e).indexRatio_comp hf, indexRatio_coe_mulEquiv, one_mul]
  · rw [(indexRatio_eq_zero_iff _).mpr ((hasFiniteKerCoker_mulEquiv_comp e f).not.mpr hf),
      (indexRatio_eq_zero_iff f).mpr hf]

/-! ### Normal-subgroup quotient comparison formula -/

/-- **Normal-subgroup quotient formula for `indexRatio`**: for `f : A →* B` with finite kernel and
any normal subgroup `S ≤ B`,
`f.indexRatio * #(f⁻¹(S)) = [B ⧸ S : image(f)] · #S` in `ℚ`. -/
@[to_additive indexRatio_mul_card_comap
  /-- **Normal-subgroup quotient formula for `indexRatio`**: for `f : A →+ B` with finite kernel
  and any normal additive subgroup `S ≤ B`,
  `f.indexRatio * #(f⁻¹(S)) = [B ⧸ S : image(f)] · #S` in `ℚ`. -/]
theorem indexRatio_mul_card_comap {f : A →* B} [Finite f.ker] (S : Subgroup B) [S.Normal] :
    f.indexRatio * (Nat.card (S.comap f) : ℚ) =
      ((f.range.map (QuotientGroup.mk' S)).index : ℚ) * (Nat.card S : ℚ) := by
  have hker : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hid : (f.range.index : ℚ) * (Nat.card (S.comap f) : ℚ) =
      ((f.range.map (QuotientGroup.mk' S)).index : ℚ) * (Nat.card S : ℚ) *
        (Nat.card f.ker : ℚ) := by
    exact_mod_cast TauCeti.index_range_mul_card_comap_mul (f := f) (S := S)
  rw [indexRatio_def, div_mul_eq_mul_div, hid, mul_div_cancel_right₀ _ hker]

end Group

end MonoidHom

/-! ### Finitely generated commutative groups: multiplication by `n` and `n`-th powers -/

namespace AddMonoidHom

open scoped DirectSum in
/-- On a finitely generated commutative group `G`, multiplication by any nonzero natural number `n`
has finite `n`-torsion kernel and finite-index range `n • G`. -/
theorem hasFiniteKerCoker_nsmulAddMonoidHom_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    {n : ℕ} (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).HasFiniteKerCoker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (ker_eq_bot_iff _).mpr (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  have hprod : nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n =
      (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).prodMap
        (nsmulAddMonoidHom (α := ⨁ i, ZMod (p i ^ e i)) n) := by
    ext x <;> simp
  have hcard : Nat.card (nsmulAddMonoidHom (α := G) n).ker ≠ 0 := by
    rw [eqv.card_ker_nsmulAddMonoidHom n, hprod, ker_prodMap,
      Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, hkerF,
      AddSubgroup.card_bot, one_mul]
    exact Nat.card_pos.ne'
  refine ⟨Nat.finite_of_card_ne_zero hcard, ⟨?_⟩⟩
  rw [AddSubgroup.index_range_nsmul_of_fg G n]
  exact mul_ne_zero (pow_ne_zero _ hn) hcard

/-- **Rank formula for `indexRatio` of multiplication by `n`**: on a finitely generated commutative
group `G` and for `n ≠ 0`, the kernel–cokernel index ratio `[G : n • G] / #G[n]` equals
`(n : ℚ) ^ Module.finrank ℤ G`, cancelling the finite `n`-torsion contribution. -/
theorem indexRatio_nsmulAddMonoidHom_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] {n : ℕ}
    (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).indexRatio = (n : ℚ) ^ Module.finrank ℤ G := by
  have hf := hasFiniteKerCoker_nsmulAddMonoidHom_of_fg G hn
  have hker : (Nat.card (nsmulAddMonoidHom (α := G) n).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hf.card_ker_ne_zero
  rw [indexRatio_def, AddSubgroup.index_range_nsmul_of_fg G n]
  push_cast
  exact mul_div_cancel_right₀ _ hker

end AddMonoidHom

namespace MonoidHom

/-- On a finitely generated commutative group `G` written multiplicatively, the `n`-th power
endomorphism for `n ≠ 0` has finite `n`-torsion kernel and finite-index range. -/
theorem hasFiniteKerCoker_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] {n : ℕ}
    (hn : n ≠ 0) : (powMonoidHom (α := G) n).HasFiniteKerCoker := by
  have hfg : AddGroup.FG (Additive G) := AddGroup.fg_iff_mul_fg.mpr inferInstance
  have hpow : (powMonoidHom (α := G) n).toAdditive = nsmulAddMonoidHom (α := Additive G) n := by
    ext x
    simp
  have hadd := AddMonoidHom.hasFiniteKerCoker_nsmulAddMonoidHom_of_fg (Additive G) hn
  rw [← hpow] at hadd
  refine ⟨Nat.finite_of_card_ne_zero ?_, ⟨?_⟩⟩
  · have hcard : Nat.card (powMonoidHom (α := G) n).ker =
        Nat.card (powMonoidHom (α := G) n).toAdditive.ker := by
      rw [coe_toAdditive_ker]
      rfl
    rw [hcard]
    exact hadd.card_ker_ne_zero
  · rw [← Subgroup.index_toAddSubgroup, ← coe_toAdditive_range]
    exact hadd.index_range_ne_zero

/-- **Rank formula for `indexRatio` of the `n`-th power map**: on a finitely generated commutative
group `G` written multiplicatively and for `n ≠ 0`, the kernel–cokernel index ratio of
`powMonoidHom n` equals `(n : ℚ) ^ Module.finrank ℤ (Additive G)`. -/
theorem indexRatio_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] {n : ℕ}
    (hn : n ≠ 0) :
    (powMonoidHom (α := G) n).indexRatio = (n : ℚ) ^ Module.finrank ℤ (Additive G) := by
  have hf := hasFiniteKerCoker_powMonoidHom_of_fg G hn
  have hker : (Nat.card (powMonoidHom (α := G) n).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hf.card_ker_ne_zero
  rw [indexRatio_def, Subgroup.index_range_powMonoidHom_of_fg G n]
  push_cast
  exact mul_div_cancel_right₀ _ hker

end MonoidHom

/-! ### Local primary-component ratio for homomorphisms invertible up to `n` -/

namespace AddMonoidHom

section PrimaryComponent

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- If `f : A →+ B` and `g : B →+ A` satisfy `g ∘ f = n • id` and `f ∘ g = n • id`, and `A` and
`B` admit finite-index subgroups `UA` and `UB` on which multiplication by `n` is injective on `UA`
and bijective on `UB`, then `f` has finite kernel and finite-index range. -/
theorem hasFiniteKerCoker_of_comp_eq_nsmul (f : A →+ B) (g : B →+ A) {n : ℕ}
    (hgf : ∀ a, g (f a) = n • a) (hfg : ∀ b, f (g b) = n • b) (UA : AddSubgroup A)
    [UA.FiniteIndex] (hUA : Function.Injective (fun x : UA ↦ n • x)) (UB : AddSubgroup B)
    [UB.FiniteIndex] (hUB : Function.Bijective (fun x : UB ↦ n • x)) :
    f.HasFiniteKerCoker := by
  have hfinA : Finite (AddCommGroup.primaryComponent A n) :=
    UA.finite_primaryComponent_of_injective hUA
  have hfinB : Finite (AddCommGroup.primaryComponent B n) :=
    UB.finite_primaryComponent_of_injective hUB.injective
  have hker_le : f.ker ≤ AddCommGroup.primaryComponent A n := fun a ha ↦
    AddCommGroup.mem_primaryComponent.mpr ⟨1, by rw [pow_one, ← hgf a, mem_ker.mp ha, map_zero]⟩
  have hfinKer : Finite f.ker :=
    Finite.of_injective (AddSubgroup.inclusion hker_le) (AddSubgroup.inclusion_injective hker_le)
  have hid := index_range_mul_card_primaryComponent f g hgf hfg UB hUB.surjective
  refine ⟨hfinKer, ⟨fun hidx0 ↦ ?_⟩⟩
  rw [hidx0, zero_mul] at hid
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne' hid.symm

/-- **Primary-component formula for `indexRatio`**: if `f : A →+ B` and `g : B →+ A` satisfy
`g ∘ f = n • id` and `f ∘ g = n • id`, and `A`, `B` admit finite-index subgroups `UA`, `UB` on
which multiplication by `n` is injective on `UA` and bijective on `UB`, then
`f.indexRatio = #B[n^∞] / #A[n^∞]` in `ℚ`. -/
theorem indexRatio_eq_div_card_primaryComponent (f : A →+ B) (g : B →+ A) {n : ℕ}
    (hgf : ∀ a, g (f a) = n • a) (hfg : ∀ b, f (g b) = n • b) (UA : AddSubgroup A)
    [UA.FiniteIndex] (hUA : Function.Injective (fun x : UA ↦ n • x)) (UB : AddSubgroup B)
    [UB.FiniteIndex] (hUB : Function.Bijective (fun x : UB ↦ n • x)) :
    f.indexRatio =
      (Nat.card (AddCommGroup.primaryComponent B n) : ℚ) /
        (Nat.card (AddCommGroup.primaryComponent A n) : ℚ) := by
  have hf := hasFiniteKerCoker_of_comp_eq_nsmul f g hgf hfg UA hUA UB hUB
  have hfinA : Finite (AddCommGroup.primaryComponent A n) :=
    UA.finite_primaryComponent_of_injective hUA
  have hker : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.card_ker_ne_zero
  have hcardA : (Nat.card (AddCommGroup.primaryComponent A n) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hid : (f.range.index : ℚ) * (Nat.card (AddCommGroup.primaryComponent A n) : ℚ) =
      (Nat.card (AddCommGroup.primaryComponent B n) : ℚ) * (Nat.card f.ker : ℚ) := by
    exact_mod_cast index_range_mul_card_primaryComponent f g hgf hfg UB hUB.surjective
  exact (div_eq_div_iff hker hcardA).mpr hid

end PrimaryComponent

/-! ### `[Nontrivial]` positive and negative witnesses -/

/-- Positive `[Nontrivial]` witness: on `ℤ × ZMod 2` (which has free rank `1` and nontrivial
`2`-torsion), multiplication by `2` satisfies `HasFiniteKerCoker` with kernel order `2`, range
index `4`, and `indexRatio = 2`. -/
theorem int_prod_zmod_two_nsmul_indexRatio_witness :
    Nontrivial (ℤ × ZMod 2) ∧
      (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).HasFiniteKerCoker ∧
      Nat.card (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).ker = 2 ∧
      (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).range.index = 4 ∧
      (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).indexRatio = 2 := by
  have hprod : nsmulAddMonoidHom (α := ℤ × ZMod 2) 2 =
      (nsmulAddMonoidHom (α := ℤ) 2).prodMap (nsmulAddMonoidHom (α := ZMod 2) 2) := by
    ext x <;> simp
  have hz2 : nsmulAddMonoidHom (α := ZMod 2) 2 = 0 := by
    ext x
    fin_cases x <;> decide
  have hkerZ : (nsmulAddMonoidHom (α := ℤ) 2).ker = ⊥ :=
    (ker_eq_bot_iff _).mpr (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (by decide))
  have hker : Nat.card (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).ker = 2 := by
    rw [hprod, ker_prodMap, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      hkerZ, hz2, ker_zero, AddSubgroup.card_bot,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
  have hidx : (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).range.index = 4 := by
    rw [hprod, range_prodMap, AddSubgroup.index_prod, AddSubgroup.index_range_nsmul,
      Module.finrank_self, hz2, range_zero, AddSubgroup.index_bot, Nat.card_zmod]
    rfl
  have hratio : (nsmulAddMonoidHom (α := ℤ × ZMod 2) 2).indexRatio = 2 := by
    rw [indexRatio_def, hidx, hker]
    norm_num
  exact ⟨inferInstance, ⟨Nat.finite_of_card_ne_zero (by omega), ⟨by omega⟩⟩, hker, hidx, hratio⟩

/-- Negative `[Nontrivial]` witness: on `ℤ`, the zero homomorphism `(0 : ℤ →+ ℤ)` fails
`HasFiniteKerCoker` and evaluates `indexRatio` to `0`. -/
theorem int_zero_not_hasFiniteKerCoker_witness :
    Nontrivial ℤ ∧
      ¬ (0 : ℤ →+ ℤ).HasFiniteKerCoker ∧
      (0 : ℤ →+ ℤ).indexRatio = 0 := by
  have hnot : ¬ (0 : ℤ →+ ℤ).HasFiniteKerCoker := by
    intro h
    have hfin : Finite (0 : ℤ →+ ℤ).ker := h.finite_ker
    rw [ker_zero] at hfin
    have : Finite ℤ := Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
    exact not_finite ℤ
  exact ⟨inferInstance, hnot, (indexRatio_eq_zero_iff _).mpr hnot⟩

end AddMonoidHom

