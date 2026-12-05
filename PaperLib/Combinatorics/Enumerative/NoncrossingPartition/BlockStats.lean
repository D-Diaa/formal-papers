module

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Interval
public import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
public import TauCeti.Combinatorics.NoncrossingPartition.Interlace

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Left Kreweras Complementation, Even–Odd Interlacing, and Block-Size Statistics

Rotation conjugation (`formPerm_rotate`, `formPerm_rotate_symm`) and left Kreweras complementation
(`leftKreweras`, `leftKrewerasOrderIso`); even–odd interlacing (`evenOddEquiv`, `evenOddInterlace`)
characterizing Kreweras pairings (`isPairing_kreweras_iff_exists_evenOddInterlace`) and
pure-parity partitions (`mem_evenOddInterlace_of_pure_parity`); and Arizmendi's block-size
enumeration (`sum_card_parts_filter_card_eq`), quadratic block-pair sum (`sum_sum_choose_two_eq`),
and weighted Kreweras identity (`sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras`,
`..._kreweras`) with `Fin 3` and `Fin 4` witnesses.

## Main declarations

* `PaperLib.NoncrossingPartition.formPerm_rotate`, `formPerm_rotate_symm`, `leftKreweras`,
  `formPerm_leftKreweras`, `kreweras_leftKreweras`, `leftKreweras_kreweras`,
  `card_parts_leftKreweras`, `leftKrewerasOrderIso`.
* `PaperLib.NoncrossingPartition.evenOddEquiv`, `evenOddInterlaceIso`, `evenOddInterlace`,
  `parts_evenOddInterlace`, `card_parts_evenOddInterlace`, `evenOddInterlace_injective`,
  `isPairing_kreweras_evenOddInterlace`, `mem_evenOddInterlace_of_pure_parity`,
  `isPairing_kreweras_iff_exists_evenOddInterlace`.
* `PaperLib.NoncrossingPartition.sum_card_parts_filter_card_eq`, `sum_sum_choose_two_eq`,
  `sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras`,
  `sum_pow_card_parts_sub_one_mul_sum_choose_two_kreweras`.
-/

public section

open Equiv Equiv.Perm Finset

namespace PaperLib.NoncrossingPartition

open TauCeti TauCeti.NoncrossingPartition

private abbrev NC (n : ℕ) := NoncrossingPartition (univ : Finset (Fin n))

/-! ### Rotation conjugation and the left Kreweras complement -/

section LeftKreweras
variable {n : ℕ}

/-- Inverse cyclic rotation conjugates `π.1.formPerm` by `(finRotate n)⁻¹`. -/
theorem formPerm_rotate_symm (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ((rotate n).symm π).1.formPerm = (finRotate n)⁻¹ * π.1.formPerm * finRotate n := by
  rw [← kreweras_kreweras, formPerm_kreweras, formPerm_kreweras, mul_inv_rev, inv_inv, mul_assoc]

/-- Cyclic rotation conjugates `π.1.formPerm` by `finRotate n`. -/
theorem formPerm_rotate (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (rotate n π).1.formPerm = finRotate n * π.1.formPerm * (finRotate n)⁻¹ := by
  have h := formPerm_rotate_symm (rotate n π)
  rw [OrderIso.symm_apply_apply] at h
  calc (rotate n π).1.formPerm
      = finRotate n * ((finRotate n)⁻¹ * (rotate n π).1.formPerm * finRotate n) *
          (finRotate n)⁻¹ := by group
    _ = finRotate n * π.1.formPerm * (finRotate n)⁻¹ := by rw [← h]

/-- The **left Kreweras complement** `rotate n (kreweras π)` on `NC(Fin n)`. -/
noncomputable def leftKreweras (π : NoncrossingPartition (univ : Finset (Fin n))) :
    NoncrossingPartition (univ : Finset (Fin n)) := rotate n (kreweras π)

/-- Definitional formula for `leftKreweras π`. -/
theorem leftKreweras_def (π : NoncrossingPartition (univ : Finset (Fin n))) :
    leftKreweras π = rotate n (kreweras π) := (rfl)

/-- The cyclic block permutation of `leftKreweras π` is `finRotate n * π.1.formPerm⁻¹`. -/
theorem formPerm_leftKreweras (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (leftKreweras π).1.formPerm = finRotate n * π.1.formPerm⁻¹ := by
  rw [leftKreweras_def, formPerm_rotate, formPerm_kreweras]; group

/-- The right Kreweras complement is left inverse to `leftKreweras`. -/
@[simp, grind =] theorem kreweras_leftKreweras
    (π : NoncrossingPartition (univ : Finset (Fin n))) : kreweras (leftKreweras π) = π := by
  rw [leftKreweras_def, kreweras_rotate, kreweras_kreweras, OrderIso.apply_symm_apply]

/-- The left Kreweras complement is left inverse to `kreweras`. -/
@[simp, grind =] theorem leftKreweras_kreweras
    (π : NoncrossingPartition (univ : Finset (Fin n))) : leftKreweras (kreweras π) = π := by
  rw [leftKreweras_def, kreweras_kreweras, OrderIso.apply_symm_apply]

/-- The left Kreweras complement of `⊥` is `⊤`. -/
@[simp] theorem leftKreweras_bot :
    leftKreweras (⊥ : NoncrossingPartition (univ : Finset (Fin n))) = ⊤ := by
  rw [leftKreweras_def, kreweras_bot, OrderIso.map_top]

/-- The left Kreweras complement of `⊤` is `⊥`. -/
@[simp] theorem leftKreweras_top :
    leftKreweras (⊤ : NoncrossingPartition (univ : Finset (Fin n))) = ⊥ := by
  rw [leftKreweras_def, kreweras_top, OrderIso.map_bot]

/-- For `n ≠ 0`, `#(leftKreweras π).1.parts + #π.1.parts = n + 1`. -/
theorem card_parts_leftKreweras (hn : n ≠ 0)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    #(leftKreweras π).1.parts + #π.1.parts = n + 1 := by
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [leftKreweras_def, parts_rotate, card_image_of_injective _ (Finset.map_injective _)]
  have hc := card_parts_add_card_parts_kreweras π hne
  rw [card_univ, Fintype.card_fin] at hc; omega

/-- The left Kreweras complement reverses and reflects refinement in both directions. -/
@[simp, grind =] theorem leftKreweras_le_leftKreweras_iff
    {π σ : NoncrossingPartition (univ : Finset (Fin n))} :
    leftKreweras π ≤ leftKreweras σ ↔ σ ≤ π := by
  rw [leftKreweras_def, leftKreweras_def, (rotate n).le_iff_le, kreweras_le_kreweras_iff]

/-- The left Kreweras complement is a bijection on `NC(Fin n)`. -/
theorem leftKreweras_bijective :
    Function.Bijective (leftKreweras : NoncrossingPartition (univ : Finset (Fin n)) → _) :=
  ⟨fun _ _ h ↦ le_antisymm (leftKreweras_le_leftKreweras_iff.1 h.ge)
      (leftKreweras_le_leftKreweras_iff.1 h.le), fun σ ↦ ⟨kreweras σ, leftKreweras_kreweras σ⟩⟩

/-- The left Kreweras complement is injective on `NC(Fin n)`. -/
@[simp] theorem leftKreweras_inj {π σ : NoncrossingPartition (univ : Finset (Fin n))} :
    leftKreweras π = leftKreweras σ ↔ π = σ := leftKreweras_bijective.1.eq_iff

/-- The left Kreweras complement commutes with cyclic rotation `rotate n`. -/
theorem leftKreweras_rotate (π : NoncrossingPartition (univ : Finset (Fin n))) :
    leftKreweras (rotate n π) = rotate n (leftKreweras π) := by
  rw [leftKreweras_def, kreweras_rotate, leftKreweras_def]

variable (n) in
/-- The left Kreweras complement bundled as `NC(Fin n) ≃o NC(Fin n)ᵒᵈ`. -/
noncomputable def leftKrewerasOrderIso :
    NoncrossingPartition (univ : Finset (Fin n)) ≃o
      (NoncrossingPartition (univ : Finset (Fin n)))ᵒᵈ where
  toFun π := OrderDual.toDual (leftKreweras π)
  invFun σ := kreweras (OrderDual.ofDual σ)
  left_inv := kreweras_leftKreweras
  right_inv σ := OrderDual.ofDual.injective (leftKreweras_kreweras (OrderDual.ofDual σ))
  map_rel_iff' := leftKreweras_le_leftKreweras_iff

/-- Application formula for `leftKrewerasOrderIso n`. -/
@[simp] theorem leftKrewerasOrderIso_apply (π : NoncrossingPartition (univ : Finset (Fin n))) :
    leftKrewerasOrderIso n π = OrderDual.toDual (leftKreweras π) := (rfl)

/-- Inverse formula for `leftKrewerasOrderIso n`. -/
@[simp] theorem leftKrewerasOrderIso_symm_apply
    (σ : (NoncrossingPartition (univ : Finset (Fin n)))ᵒᵈ) :
    (leftKrewerasOrderIso n).symm σ = kreweras (OrderDual.ofDual σ) := (rfl)

/-- The left Kreweras complement maps joins to meets. -/
@[simp] theorem leftKreweras_sup (π σ : NoncrossingPartition (univ : Finset (Fin n))) :
    leftKreweras (π ⊔ σ) = leftKreweras π ⊓ leftKreweras σ :=
  congrArg OrderDual.ofDual ((leftKrewerasOrderIso n).map_sup π σ)

/-- The left Kreweras complement maps meets to joins. -/
@[simp] theorem leftKreweras_inf (π σ : NoncrossingPartition (univ : Finset (Fin n))) :
    leftKreweras (π ⊓ σ) = leftKreweras π ⊔ leftKreweras σ :=
  congrArg OrderDual.ofDual ((leftKrewerasOrderIso n).map_inf π σ)

/-- A noncrossing partition meets its right Kreweras complement at `⊥`. -/
@[simp] theorem inf_kreweras_eq_bot (π : NoncrossingPartition (univ : Finset (Fin n))) :
    π ⊓ kreweras π = ⊥ := by
  refine Subtype.ext ?_; rw [coe_inf, coe_bot]
  refine le_bot_iff.1 (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ ?_)
  rw [Finpartition.part_bot (mem_univ x), mem_singleton]
  have hyπ := Finpartition.part_mono inf_le_left x hy
  have hyK := Finpartition.part_mono inf_le_right x hy
  rw [coe_kreweras] at hyK
  have hK := (Finpartition.mem_part_kreweras_iff.1 hyK).2.2
  by_contra hyx; rcases lt_or_gt_of_ne hyx with hyx | hxy
  · exact hyx.not_gt (Set.right_mem_uIoc.1 (hK x y hyπ (Set.left_mem_uIoc.2 hyx)))
  · exact hxy.not_gt (Set.left_mem_uIoc.1
      (hK y x (Finpartition.mem_part_comm.1 hyπ) (Set.right_mem_uIoc.2 hxy)))

/-- Every noncrossing partition joins with its left Kreweras complement to `⊤`. -/
@[simp] theorem sup_leftKreweras_eq_top (π : NoncrossingPartition (univ : Finset (Fin n))) :
    π ⊔ leftKreweras π = ⊤ := by
  have h := congrArg leftKreweras (inf_kreweras_eq_bot π)
  rwa [leftKreweras_inf, leftKreweras_kreweras, leftKreweras_bot, sup_comm] at h

/-- Sums over blocks of `leftKreweras π` of a function of block size equal those of `kreweras π`. -/
theorem sum_parts_leftKreweras_card {M : Type*} [AddCommMonoid M]
    (π : NoncrossingPartition (univ : Finset (Fin n))) (f : ℕ → M) :
    ∑ A ∈ (leftKreweras π).1.parts, f #A = ∑ A ∈ (kreweras π).1.parts, f #A := by
  rw [leftKreweras_def, parts_rotate, sum_image fun _ _ _ _ h ↦ Finset.map_injective _ h]
  exact sum_congr rfl fun A _ ↦ by rw [card_map]

end LeftKreweras

/-! ### Even–odd interlacing on `Fin (2 * q)` -/

section EvenOddInterlace
variable {q : ℕ}

/-- Order isomorphism `Fin q ×ₗ Bool ≃o Fin (2 * q)` via `(j, false) ↦ 2 * j`,
`(j, true) ↦ 2 * j + 1`. -/
def evenOddEquiv (q : ℕ) : Fin q ×ₗ Bool ≃o Fin (2 * q) where
  toFun p := ⟨2 * (ofLex p).1.1 + (ofLex p).2.toNat, by
    have hp := (ofLex p).1.isLt; cases (ofLex p).2
    · simp [Bool.toNat_false]
    · simp [Bool.toNat_true]; omega⟩
  invFun x := toLex (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
  left_inv p := by
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective p; dsimp only [ofLex_toLex]; cases b
    · exact congrArg toLex (Prod.ext (Fin.ext (by simp [Bool.toNat]))
        (decide_eq_false (by simp [Bool.toNat])))
    · exact congrArg toLex (Prod.ext (Fin.ext (by simp [Bool.toNat]; omega))
        (decide_eq_true (by simp [Bool.toNat])))
  right_inv x := by
    apply Fin.ext; have _hx := x.isLt; by_cases h1 : x.1 % 2 = 1 <;> simp [h1, Bool.toNat] <;> omega
  map_rel_iff' {p₁ p₂} := by
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := toLex.surjective p₁; obtain ⟨⟨j₂, b₂⟩, rfl⟩ := toLex.surjective p₂
    rw [Fin.le_def, Prod.Lex.toLex_le_toLex, Fin.lt_def]; dsimp only [ofLex_toLex]
    cases b₁ <;> cases b₂ <;> simp [Bool.toNat] <;> omega

/-- Definitional underlying-value formula for `evenOddEquiv q`. -/
theorem evenOddEquiv_def (q : ℕ) (p : Fin q ×ₗ Bool) :
    (evenOddEquiv q p).1 = 2 * (ofLex p).1.1 + (ofLex p).2.toNat := (rfl)

/-- Evaluation of `evenOddEquiv q` at `toLex (j, false)`. -/
@[simp, grind =] theorem evenOddEquiv_apply_false (j : Fin q) :
    evenOddEquiv q (toLex (j, false)) = ⟨2 * j.1, by omega⟩ := (rfl)

/-- Evaluation of `evenOddEquiv q` at `toLex (j, true)`. -/
@[simp, grind =] theorem evenOddEquiv_apply_true (j : Fin q) :
    evenOddEquiv q (toLex (j, true)) = ⟨2 * j.1 + 1, by omega⟩ := (rfl)

/-- Inverse evaluation formula for `evenOddEquiv q`. -/
theorem evenOddEquiv_symm_apply (x : Fin (2 * q)) :
    (evenOddEquiv q).symm x = toLex (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1)) := (rfl)

/-- An element of `Fin (2 * q)` has even coordinate value iff its preimage lies on `false`. -/
theorem even_val_iff_ofLex_snd_eq_false (p : Fin q ×ₗ Bool) :
    Even (evenOddEquiv q p).1 ↔ (ofLex p).2 = false := by
  obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective p; cases b <;> simp

/-- Restricted order isomorphism
`(univ : Finset (Fin q)).interlace ≃o (univ : Finset (Fin (2 * q)))`. -/
def evenOddInterlaceIso (q : ℕ) :
    ↥(Finset.interlace (univ : Finset (Fin q))) ≃o ↥(univ : Finset (Fin (2 * q))) where
  toFun p := ⟨evenOddEquiv q p.1, mem_univ _⟩
  invFun x := ⟨(evenOddEquiv q).symm x.1, Finset.mem_interlace.2 (mem_univ _)⟩
  left_inv p := Subtype.ext ((evenOddEquiv q).left_inv p.1)
  right_inv x := Subtype.ext ((evenOddEquiv q).right_inv x.1)
  map_rel_iff' := (evenOddEquiv q).map_rel_iff

/-- Underlying value of `evenOddInterlaceIso q`. -/
@[simp] theorem val_evenOddInterlaceIso_apply (p : ↥(Finset.interlace (univ : Finset (Fin q)))) :
    (evenOddInterlaceIso q p).1 = evenOddEquiv q p.1 := (rfl)

/-- **Even–odd interlacing** `NC(Fin q) → NC(Fin (2 * q))`: places `leftKreweras σ` on `2 * j`
and `σ` on `2 * j + 1`. -/
noncomputable def evenOddInterlace (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    NoncrossingPartition (univ : Finset (Fin (2 * q))) :=
  mapOrderIso (evenOddInterlaceIso q)
    ⟨(leftKreweras σ).1.interlace σ.1, Finpartition.isNoncrossing_interlace_iff.2
      ⟨(leftKreweras σ).2, σ.2, by rw [← coe_kreweras, kreweras_leftKreweras]⟩⟩

/-- Definitional formula for the underlying `Finpartition` of `evenOddInterlace σ`. -/
theorem evenOddInterlace_def (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    (evenOddInterlace σ : Finpartition (univ : Finset (Fin (2 * q)))) =
      Finpartition.mapOrderIso (evenOddInterlaceIso q) ((leftKreweras σ).1.interlace σ.1) :=
  coe_mapOrderIso_apply _ _

private theorem image_map_evenOddInterlaceIso (B : Finset (Fin q)) (b : Bool) :
    (((Finset.interlace (univ : Finset (Fin q))).attach.filter fun p ↦
        p.1 ∈ B.image fun x ↦ toLex (x, b)).image fun p ↦ (evenOddInterlaceIso q p).1) =
      B.image fun j : Fin q ↦ evenOddEquiv q (toLex (j, b)) := by
  ext y; simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists,
    Finset.mem_interlace, mem_univ, val_evenOddInterlaceIso_apply]
  exact ⟨fun ⟨_, _, ⟨j, hjB, rfl⟩, hy⟩ ↦ ⟨j, hjB, hy⟩,
    fun ⟨j, hjB, hy⟩ ↦ ⟨toLex (j, b), trivial, ⟨j, hjB, rfl⟩, hy⟩⟩

/-- The parts of `evenOddInterlace σ` are the `2 * j`-images of `leftKreweras σ` and the
`(2 * j + 1)`-images of `σ`. -/
@[simp, grind =] theorem parts_evenOddInterlace
    (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    (evenOddInterlace σ).1.parts =
      ((leftKreweras σ).1.parts.image fun B ↦
        B.image fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q))) ∪
      (σ.1.parts.image fun B ↦
        B.image fun j : Fin q ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * q))) := by
  rw [evenOddInterlace_def, Finpartition.parts_mapOrderIso, Finpartition.parts_interlace,
    image_union, image_image, image_image]
  congr 1 <;> refine image_congr fun B _ ↦ image_map_evenOddInterlaceIso B _

/-- For `1 ≤ q`, `evenOddInterlace σ` always has `q + 1` blocks. -/
theorem card_parts_evenOddInterlace (hq : 1 ≤ q)
    (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    #(evenOddInterlace σ).1.parts = q + 1 := by
  have hdisj : Disjoint
      ((leftKreweras σ).1.parts.image fun B ↦
        B.image fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q)))
      (σ.1.parts.image fun B ↦
        B.image fun j : Fin q ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * q))) := by
    rw [disjoint_left]; intro C hC₁ hC₂
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hC₁; obtain ⟨B₂, _, hB₁₂⟩ := mem_image.1 hC₂
    obtain ⟨j₁, hj₁⟩ := (leftKreweras σ).1.nonempty_of_mem_parts hB₁
    obtain ⟨j₂, -, hj₁₂⟩ := mem_image.1
      (hB₁₂ ▸ mem_image_of_mem (fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q))) hj₁)
    have hval := congrArg Fin.val hj₁₂; dsimp at hval; omega
  rw [parts_evenOddInterlace, card_union_of_disjoint hdisj,
    card_image_of_injective _ (image_injective fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
    card_image_of_injective _ (image_injective fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  exact card_parts_leftKreweras (by omega) σ

/-- Even–odd interlacing `evenOddInterlace` is injective. -/
theorem evenOddInterlace_injective : Function.Injective (evenOddInterlace (q := q)) := fun _ _ h ↦
  Subtype.ext (Finpartition.interlace_inj.1
    (Subtype.mk_eq_mk.1 ((mapOrderIso (evenOddInterlaceIso q)).injective h))).2

/-- Even–odd interlacing equality reduces to equality of inputs. -/
@[simp] theorem evenOddInterlace_inj {σ τ : NoncrossingPartition (univ : Finset (Fin q))} :
    evenOddInterlace σ = evenOddInterlace τ ↔ σ = τ := evenOddInterlace_injective.eq_iff

private theorem formPerm_evenOddInterlace_apply (σ : NC q) (j : Fin q) (b : Bool) :
    (evenOddInterlace σ).1.formPerm (evenOddEquiv q (toLex (j, b))) =
      evenOddEquiv q (toLex ((bif b then σ else leftKreweras σ).1.formPerm j, b)) := by
  let f : Fin q → Fin (2 * q) := fun x ↦ evenOddEquiv q (toLex (x, b))
  have hf : StrictMono f := fun _ _ h ↦
    (evenOddEquiv q).strictMono (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  let Q := bif b then σ else leftKreweras σ
  have hpart_mem : (Q.1.part j).image f ∈ (evenOddInterlace σ).1.parts := by
    rw [parts_evenOddInterlace, mem_union]; cases b
    · exact Or.inl (mem_image.2 ⟨(leftKreweras σ).1.part j,
        (leftKreweras σ).1.part_mem.2 (mem_univ j), by ext; simp [f, Q]⟩)
    · exact Or.inr (mem_image.2 ⟨σ.1.part j, σ.1.part_mem.2 (mem_univ j), by ext; simp [f, Q]⟩)
  have hpart : (evenOddInterlace σ).1.part (f j) = (Q.1.part j).image f :=
    (evenOddInterlace σ).1.part_eq_of_mem hpart_mem
      (mem_image_of_mem _ (Q.1.mem_part_self.2 (mem_univ j)))
  obtain ⟨hmem, hlt, hle⟩ := (Q.1.formPerm_apply_eq_iff (mem_univ j)).1 rfl
  refine ((evenOddInterlace σ).1.formPerm_apply_eq_iff (mem_univ (f j))).2
    ⟨?_, fun hlt' w hw hfw ↦ ?_, fun hle' w hw ↦ ?_⟩
  · rw [hpart]; exact mem_image_of_mem _ hmem
  · rw [hpart, mem_image] at hw; obtain ⟨y, hy, rfl⟩ := hw
    exact hf.le_iff_le.2 (hlt (hf.lt_iff_lt.1 hlt') y hy (hf.lt_iff_lt.1 hfw))
  · rw [hpart, mem_image] at hw; obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := hle (hf.le_iff_le.1 hle') y hy; exact ⟨hf.le_iff_le.2 h1, hf.le_iff_le.2 h2⟩

private theorem finRotate_two_mul_apply (j : Fin q) (b : Bool) :
    finRotate (2 * q) (evenOddEquiv q (toLex (j, b))) =
      bif b then evenOddEquiv q (toLex (finRotate q j, false))
      else evenOddEquiv q (toLex (j, true)) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := j.pos; omega⟩
  have hval2 (i : Fin (2 * (k + 1))) :
      (finRotate (2 * (k + 1)) i : ℕ) = if i.1 = 2 * k + 1 then 0 else i.1 + 1 := by
    change (finRotate (2 * k + 1 + 1) i : ℕ) = _; rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
  have hval1 (i : Fin (k + 1)) : (finRotate (k + 1) i : ℕ) = if i.1 = k then 0 else i.1 + 1 := by
    rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]
  have hj := j.isLt; cases b <;> apply Fin.ext
  · simp only [Bool.cond_false, evenOddEquiv_apply_false, evenOddEquiv_apply_true]
    change (finRotate (2 * (k + 1)) ⟨2 * j.1, by omega⟩ : ℕ) = 2 * j.1 + 1
    rw [hval2]; dsimp; split_ifs <;> omega
  · simp only [Bool.cond_true, evenOddEquiv_apply_true, evenOddEquiv_apply_false]
    change (finRotate (2 * (k + 1)) ⟨2 * j.1 + 1, by omega⟩ : ℕ) = 2 * (finRotate (k + 1) j).1
    rw [hval2, hval1]; dsimp; split_ifs <;> omega

private theorem formPerm_kreweras_evenOddInterlace (σ : NC q) (j : Fin q) (b : Bool) :
    (kreweras (evenOddInterlace σ)).1.formPerm (evenOddEquiv q (toLex (j, b))) =
      bif b then evenOddEquiv q (toLex (σ.1.formPerm j, false))
      else evenOddEquiv q (toLex (σ.1.formPerm⁻¹ j, true)) := by
  rw [coe_kreweras, (evenOddInterlace σ).2.formPerm_kreweras,
    Finpartition.formPerm_top_eq_finRotate, Perm.mul_apply, finRotate_two_mul_apply]
  cases b
  · have hinv := formPerm_evenOddInterlace_apply σ (σ.1.formPerm⁻¹ j) true
    rw [Bool.cond_true, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at hinv
    exact Perm.inv_eq_iff_eq.2 hinv.symm
  · have hinv := formPerm_evenOddInterlace_apply σ (σ.1.formPerm j) false
    rw [Bool.cond_false, formPerm_leftKreweras, Perm.mul_apply,
      ← Perm.mul_apply (σ.1.formPerm⁻¹), inv_mul_cancel, Perm.one_apply] at hinv
    exact Perm.inv_eq_iff_eq.2 hinv.symm

private theorem isPairing_of_formPerm_sq_eq_self {α : Type*} [Fintype α] [LinearOrder α]
    {P : Finpartition (univ : Finset α)} (hne : ∀ x, P.formPerm x ≠ x)
    (hsq : ∀ x, P.formPerm (P.formPerm x) = x) : P.IsPairing := by
  rw [Finpartition.isPairing_iff]; intro B hB; obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
  have hinv (z : α) : P.formPerm⁻¹ z = P.formPerm z := Perm.inv_eq_iff_eq.2 (hsq z).symm
  have hpow : ∀ k : ℤ, (P.formPerm ^ k) x = x ∨ (P.formPerm ^ k) x = P.formPerm x := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with h | h <;> rw [h]; exacts [Or.inr rfl, Or.inl (hsq x)]
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
      rcases ih with h | h <;> rw [h]; exacts [Or.inr rfl, Or.inl (hsq x)]
  have hBeq : B = {x, P.formPerm x} := by
    ext y; rw [← P.part_eq_of_mem hB hxB, mem_insert, mem_singleton]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ P.mem_part_self.2 (mem_univ _))
      (fun e ↦ e ▸ P.formPerm_apply_mem_part (mem_univ x))⟩
    obtain ⟨k, rfl⟩ := (P.sameCycle_formPerm_iff (mem_univ x)).2 hy; exact hpow k
  rw [hBeq, card_pair (hne x).symm]

/-- The Kreweras complement of `evenOddInterlace σ` is always a noncrossing pairing of
`Fin (2 * q)`. -/
theorem isPairing_kreweras_evenOddInterlace
    (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    (kreweras (evenOddInterlace σ)).1.IsPairing := by
  refine isPairing_of_formPerm_sq_eq_self (fun x ↦ ?_) (fun x ↦ ?_) <;>
    (obtain ⟨⟨j, b⟩, hp⟩ := toLex.surjective ((evenOddEquiv q).symm x)
     have hx : x = evenOddEquiv q (toLex (j, b)) := by
       simpa using congrArg (evenOddEquiv q) hp.symm
     subst hx)
  · rw [formPerm_kreweras_evenOddInterlace]; cases b <;> intro h <;>
      have h' := Prod.mk.inj (toLex.injective ((evenOddEquiv q).injective h)) <;> cases h'.2
  · cases b <;> simp only [formPerm_kreweras_evenOddInterlace, Bool.cond_false, Bool.cond_true,
      ← Perm.mul_apply, mul_inv_cancel, inv_mul_cancel, Perm.one_apply]

@[simp] theorem isPairing_finpartition_kreweras_evenOddInterlace
    (σ : NoncrossingPartition (univ : Finset (Fin q))) :
    (evenOddInterlace σ).1.kreweras.IsPairing := by
  rw [← coe_kreweras]; exact isPairing_kreweras_evenOddInterlace σ

/-- For `1 ≤ q`, any noncrossing partition `π` of `Fin (2 * q)` with `q + 1` blocks, each of pure
parity, equals `evenOddInterlace σ` for a unique `σ`. -/
theorem mem_evenOddInterlace_of_pure_parity (hq : 1 ≤ q)
    {π : NoncrossingPartition (univ : Finset (Fin (2 * q)))}
    (hpar : ∀ B ∈ π.1.parts, (∀ x ∈ B, Even x.1) ∨ (∀ x ∈ B, Odd x.1))
    (hcard : #π.1.parts = q + 1) :
    ∃! σ : NoncrossingPartition (univ : Finset (Fin q)), evenOddInterlace σ = π := by
  let π' := mapOrderIso (evenOddInterlaceIso q).symm π
  have hππ' : mapOrderIso (evenOddInterlaceIso q) π' = π := by
    simp only [π', ← symm_mapOrderIso, OrderIso.apply_symm_apply]
  have hsame : ∀ p ∈ Finset.interlace (univ : Finset (Fin q)),
      ∀ r ∈ π'.1.part p, (ofLex r).2 = (ofLex p).2 := fun p hp r hr ↦ by
    have hr' : evenOddEquiv q r ∈ π.1.part (evenOddEquiv q p) := by
      have hrp := (Finpartition.apply_mem_part_mapOrderIso_iff (evenOddInterlaceIso q) π'
        ⟨p, hp⟩ ⟨r, π'.1.part_subset p hr⟩).2 hr
      rwa [← coe_mapOrderIso_apply, hππ'] at hrp
    have hp_mem := π.1.mem_part_self.2 (mem_univ (evenOddEquiv q p))
    have hev : Even (evenOddEquiv q p).1 ↔ Even (evenOddEquiv q r).1 := by
      rcases hpar _ (π.1.part_mem.2 (mem_univ (evenOddEquiv q p))) with hE | hO
      · exact iff_of_true (hE _ hp_mem) (hE _ hr')
      · exact iff_of_false (Nat.not_even_iff_odd.2 (hO _ hp_mem))
          (Nat.not_even_iff_odd.2 (hO _ hr'))
    rw [even_val_iff_ofLex_snd_eq_false, even_val_iff_ofLex_snd_eq_false] at hev
    cases hp2 : (ofLex p).2 <;> cases hr2 : (ofLex r).2 <;>
      simp only [hp2, hr2, Bool.false_eq_true, Bool.true_eq_false] at hev ⊢ <;> simp at hev
  obtain ⟨P, Q, hPQ⟩ := Finpartition.exists_eq_interlace hsame
  have hnc := Finpartition.isNoncrossing_interlace_iff.1 (hPQ ▸ π'.2)
  let P' : NC q := ⟨P, hnc.1⟩; let Q' : NC q := ⟨Q, hnc.2.1⟩
  have hQK : Q' ≤ kreweras P' := by rw [Subtype.coe_le_coe.symm, coe_kreweras]; exact hnc.2.2
  have hcard_inter : #(P.interlace Q).parts = #P.parts + #Q.parts := by
    have hdisj : Disjoint (P.parts.image (image fun x ↦ toLex (x, false)))
        (Q.parts.image (image fun x ↦ toLex (x, true))) := by
      rw [disjoint_left]; intro C hC₁ hC₂
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hC₁; obtain ⟨B₂, _, hB₁₂⟩ := mem_image.1 hC₂
      obtain ⟨j₁, hj₁⟩ := P.nonempty_of_mem_parts hB₁
      obtain ⟨j₂, -, hj₁₂⟩ := mem_image.1 (hB₁₂ ▸ mem_image_of_mem _ hj₁)
      exact Bool.noConfusion (Prod.mk.inj (toLex.injective hj₁₂)).2
    have hinj (b : Bool) : Function.Injective (image fun x : Fin q ↦ toLex (x, b)) :=
      image_injective fun _ _ h ↦ (Prod.mk.inj (toLex.injective h)).1
    rw [Finpartition.parts_interlace, card_union_of_disjoint hdisj,
      card_image_of_injective _ (hinj false), card_image_of_injective _ (hinj true)]
  have hcP : #P.parts + #(kreweras P').1.parts = q + 1 := by
    simpa [card_univ, Fintype.card_fin] using
      card_parts_add_card_parts_kreweras P' (univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩)
  have hcπ' : #P.parts + #Q.parts = q + 1 := by
    have h0 : #π'.1.parts = q + 1 := (card_parts_mapOrderIso _ π).trans hcard
    rwa [hPQ, hcard_inter] at h0
  have hPeq : P' = leftKreweras Q' := by
    rw [Subtype.ext (Finpartition.eq_of_le_of_card_parts_le hQK (by change #Q.parts ≤ _; omega)),
      leftKreweras_kreweras]
  have hres : evenOddInterlace Q' = π := by
    rw [← hππ']
    exact Subtype.ext (by rw [evenOddInterlace_def, coe_mapOrderIso_apply, ← hPeq, hPQ])
  exact ⟨Q', hres, fun σ hσ ↦ evenOddInterlace_injective (hσ.trans hres.symm)⟩

/-- Characterization of noncrossing partitions whose Kreweras complement is a pairing:
`(kreweras π).1.IsPairing ↔ ∃ σ, evenOddInterlace σ = π`. -/
theorem isPairing_kreweras_iff_exists_evenOddInterlace
    (π : NoncrossingPartition (univ : Finset (Fin (2 * q)))) :
    (kreweras π).1.IsPairing ↔
      ∃ σ : NoncrossingPartition (univ : Finset (Fin q)), evenOddInterlace σ = π := by
  let S : Finset (NC (2 * q)) := univ.filter fun π ↦ (kreweras π).1.IsPairing
  have hS_card : #S = catalan q := by
    have hbij : #S = #{τ : NC (2 * q) | τ.1.IsPairing} :=
      card_bij (fun π _ ↦ kreweras π) (fun _ h ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩)
        (fun _ _ _ _ h ↦ kreweras_inj.1 h) fun τ hτ ↦ by
          obtain ⟨π, rfl⟩ := kreweras_bijective.2 τ
          exact ⟨π, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2⟩, rfl⟩
    rw [hbij, ← Fintype.card_subtype, card_isPairing_fin_eq_catalan]
  have himg_eq : univ.image (evenOddInterlace (q := q)) = S :=
    eq_of_subset_of_card_le (fun π hπ ↦ by
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hπ
      exact mem_filter.2 ⟨mem_univ _, isPairing_kreweras_evenOddInterlace σ⟩)
      (by rw [card_image_of_injective _ evenOddInterlace_injective, card_univ,
        card_fin_eq_catalan, hS_card])
  have hmem : (kreweras π).1.IsPairing ↔ π ∈ univ.image (evenOddInterlace (q := q)) := by
    rw [himg_eq]; simp [S]
  simpa [mem_image] using hmem

/-- A noncrossing partition `π` of `Fin (2 * q)` whose Kreweras complement is a pairing
equals `evenOddInterlace σ` for a unique `σ ∈ NC(Fin q)`. -/
theorem existsUnique_evenOddInterlace_of_isPairing_kreweras
    {π : NoncrossingPartition (univ : Finset (Fin (2 * q)))} (hK : (kreweras π).1.IsPairing) :
    ∃! σ : NoncrossingPartition (univ : Finset (Fin q)), evenOddInterlace σ = π := by
  obtain ⟨σ, hσ⟩ := (isPairing_kreweras_iff_exists_evenOddInterlace π).1 hK
  exact ⟨σ, hσ, fun τ hτ ↦ evenOddInterlace_injective (hτ.trans hσ.symm)⟩

end EvenOddInterlace

/-! ### Arizmendi's block-size enumeration and weighted Kreweras identity -/

section BlockStats

local notation "τ" => (Polynomial.X : Polynomial ℚ)

private theorem finRotate_pow_zero {q : ℕ} (hq : 1 ≤ q) (x : Fin q) :
    (finRotate q ^ x.1) ⟨0, hq⟩ = x := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hval (i : Fin (k + 1)) :
      (finRotate (k + 1) i : ℕ) = if (i : ℕ) = k then 0 else (i : ℕ) + 1 := by
    rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]
  have h : ∀ m (hm : m < k + 1), (finRotate (k + 1) ^ m) ⟨0, hq⟩ = ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [pow_succ', Perm.mul_apply, ih (by omega)]
      exact Fin.ext (by rw [hval, ite_eq_right (by dsimp; omega)])
  exact h x.1 x.isLt

private theorem card_filter_card_part_finRotate (q k t : ℕ) (x : Fin q) :
    #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part (finRotate q x)) = t} =
      #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part x) = t} := by
  have hpart (π : NC q) (y : Fin q) :
      (rotate q π).1.part (finRotate q y) = (π.1.part y).map (finRotate q).toEmbedding := by
    ext z; rw [mem_part_rotate, Equiv.symm_apply_apply, mem_map_equiv]
  refine Finset.card_bij (fun σ _ ↦ (rotate q).symm σ) (fun σ hσ ↦ ?_)
    (fun _ _ _ _ h ↦ (rotate q).symm.injective h) (fun σ hσ ↦ ?_) <;>
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  · have hp := congrArg Finset.card (hpart ((rotate q).symm σ) x)
    rw [OrderIso.apply_symm_apply, card_map] at hp
    have hparts : #((rotate q).symm σ).1.parts = #σ.1.parts := by
      rw [parts_rotate_symm, card_image_of_injective _ (Finset.map_injective _)]
    exact ⟨hparts.trans hσ.1, hp.symm.trans hσ.2⟩
  · have hp := congrArg Finset.card (hpart σ x); rw [card_map] at hp
    have hparts : #(rotate q σ).1.parts = #σ.1.parts := by
      rw [parts_rotate, card_image_of_injective _ (Finset.map_injective _)]
    exact ⟨rotate q σ, ⟨hparts.trans hσ.1, hp.trans hσ.2⟩, (rotate q).symm_apply_apply σ⟩

private theorem mul_sum_card_parts_filter_card_eq {q k t : ℕ} (hq : 1 ≤ q) :
    t * ∑ σ : NC q with #σ.1.parts = k, #{A ∈ σ.1.parts | #A = t} =
      q * #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ⟨0, hq⟩) = t} := by
  have hzero (x : Fin q) : #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part x) = t} =
      #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ⟨0, hq⟩) = t} := by
    have hpow : ∀ m, #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ((finRotate q ^ m) ⟨0, hq⟩)) = t} =
        #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ⟨0, hq⟩) = t} := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, card_filter_card_part_finRotate, ih]
    rw [← finRotate_pow_zero hq x]; exact hpow x.1
  have hinner (σ : NC q) :
      t * #{A ∈ σ.1.parts | #A = t} = ∑ x : Fin q, if #(σ.1.part x) = t then 1 else 0 := by
    have hsum : ∑ x : Fin q, (if #(σ.1.part x) = t then (1 : ℕ) else 0) =
        ∑ A ∈ σ.1.parts, #A * if #A = t then 1 else 0 := by
      simpa [smul_eq_mul] using σ.1.sum_apply_part (fun A ↦ if #A = t then (1 : ℕ) else 0)
    have hmul : t * #{A ∈ σ.1.parts | #A = t} =
        ∑ A ∈ σ.1.parts, #A * if #A = t then 1 else 0 := by
      rw [card_filter, mul_sum]; exact sum_congr rfl fun A _ ↦ by split_ifs with h <;> simp [h]
    exact hmul.trans hsum.symm
  calc t * ∑ σ : NC q with #σ.1.parts = k, #{A ∈ σ.1.parts | #A = t}
      = ∑ σ : NC q with #σ.1.parts = k, ∑ x : Fin q, if #(σ.1.part x) = t then 1 else 0 := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ ↦ hinner σ
    _ = ∑ x : Fin q, ∑ σ : NC q with #σ.1.parts = k, if #(σ.1.part x) = t then 1 else 0 :=
        sum_comm
    _ = ∑ x : Fin q, #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part x) = t} :=
        sum_congr rfl fun x _ ↦ by rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one]
    _ = q * #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ⟨0, hq⟩) = t} := by
        rw [sum_congr rfl fun x _ ↦ hzero x]; simp [sum_const]

/-! #### Generating series for Narayana counts and first-block sizes -/

private noncomputable def narayanaPoly (n : ℕ) : Polynomial ℚ := ∑ π : NC n, τ ^ #π.1.parts

private theorem sum_pow_card_parts_eq_narayanaPoly {α : Type*} [LinearOrder α] (s : Finset α) :
    ∑ π : NoncrossingPartition s, τ ^ #π.1.parts = narayanaPoly #s :=
  sum_comp_card_parts_eq_of_card_eq (by rw [card_univ, Fintype.card_fin]) (fun k ↦ τ ^ k)

private noncomputable def narayanaSeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else narayanaPoly n

local notation "𝔸" => narayanaSeries

private theorem coeff_narayanaSeries (n : ℕ) :
    PowerSeries.coeff n 𝔸 = if n = 0 then 0 else narayanaPoly n := by simp [narayanaSeries]

private theorem coeff_one_add_narayanaSeries (n : ℕ) :
    PowerSeries.coeff n (1 + 𝔸) = narayanaPoly n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : narayanaPoly 0 = 1 := by
      rw [narayanaPoly, sum_eq_single (⊥ : NC 0)
        (fun L _ hL ↦ absurd (eq_bot_of_eq_empty (by simp) L) hL) (fun h ↦ absurd (mem_univ _) h)]
      simp
    rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, coeff_narayanaSeries, ite_eq_left rfl,
      add_zero, h0]
  · simp [coeff_narayanaSeries, hn, PowerSeries.coeff_one]

private theorem sum_X_mul_prod_filter {α : Type*} [LinearOrder α] (t : Finset α) (m : α)
    (hm : t.Nonempty → m ∈ t) :
    ∑ P : NoncrossingPartition t, τ * ∏ B ∈ P.1.parts with m ∉ B, τ =
      if #t = 0 then τ else narayanaPoly #t := by
  by_cases ht : #t = 0
  · obtain h0 := card_eq_zero.1 ht
    rw [ite_eq_left ht, sum_eq_single ⊥ (fun L _ hL ↦ absurd (eq_bot_of_eq_empty h0 L) hL)
      (fun h ↦ absurd (mem_univ ⊥) h)]; simp [Finpartition.parts_eq_empty_iff.2 h0]
  · rw [ite_eq_right ht, ← sum_pow_card_parts_eq_narayanaPoly]; refine sum_congr rfl fun P _ ↦ ?_
    have h := P.1.prod_parts_eq_mul_prod_filter_notMem
      (hm (nonempty_of_ne_empty fun h ↦ ht (by simp [h]))) fun _ ↦ τ
    rw [prod_const] at h; exact h.symm

private theorem narayanaSeries_eq : 𝔸 = PowerSeries.X * (PowerSeries.C τ + 𝔸) * (1 + 𝔸) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [coeff_narayanaSeries]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_narayanaSeries,
      ite_eq_right n.succ_ne_zero]
    let s : Finset (Fin (n + 1)) := univ; have hs : s.Nonempty := univ_nonempty
    have hrec := sum_mul_prod_eq_sum_mul_sum (M := Polynomial ℚ) hs (fun _ ↦ τ) (fun _ ↦ τ)
    have hL := sum_X_mul_prod_filter s (s.min' hs) fun _ ↦ s.min'_mem hs
    rw [ite_eq_right hs.card_pos.ne', card_univ, Fintype.card_fin] at hL; rw [hL] at hrec; rw [hrec]
    have hL_term : ∀ x ∈ s, (∑ L : NoncrossingPartition {y ∈ s | y < x},
        τ * ∏ B ∈ L.1.parts with s.min' hs ∉ B, τ) *
        (∑ R : NoncrossingPartition {y ∈ s | x < y}, ∏ _B ∈ R.1.parts, τ) =
        (if #{y ∈ s | y < x} = 0 then τ else narayanaPoly #{y ∈ s | y < x}) *
          narayanaPoly #{y ∈ s | x < y} := fun x _ ↦ by
      rw [sum_X_mul_prod_filter _ _ fun hne ↦ by
        obtain ⟨y, hy⟩ := hne
        exact mem_filter.2 ⟨s.min'_mem hs,
          (s.min'_le y (mem_filter.1 hy).1).trans_lt (mem_filter.1 hy).2⟩]
      simp_rw [prod_const, sum_pow_card_parts_eq_narayanaPoly]
    rw [sum_congr rfl hL_term, sum_card_filter_lt_card_filter_gt s (fun i j ↦
      (if i = 0 then τ else narayanaPoly i) * narayanaPoly j), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [coeff_one_add_narayanaSeries, map_add, PowerSeries.coeff_C, coeff_narayanaSeries]
    by_cases hi : i = 0 <;> simp [hi]

private noncomputable def firstBlockPoly {α : Type*} [LinearOrder α]
    (t : ℕ) (s : Finset α) : Polynomial ℚ :=
  if hs : s.Nonempty then
    ∑ π : NoncrossingPartition s, if #(π.1.part (s.min' hs)) = t then τ ^ #π.1.parts else 0
  else 0

private theorem firstBlockPoly_rec {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty)
    {t : ℕ} (ht : 1 ≤ t) :
    firstBlockPoly t s = if t = 1 then τ * narayanaPoly (#s - 1)
      else ∑ x ∈ s, firstBlockPoly (t - 1) {y ∈ s | y < x} * narayanaPoly #{y ∈ s | x < y} := by
  have hLHS : firstBlockPoly t s = ∑ P : NoncrossingPartition s, (if #(P.1.part (s.min' hs)) = t
      then τ else 0) * ∏ B ∈ P.1.parts with s.min' hs ∉ B, τ := by
    rw [firstBlockPoly, dite_eq_left hs]; refine sum_congr rfl fun P _ ↦ ?_
    split_ifs with h
    · have hm := P.1.prod_parts_eq_mul_prod_filter_notMem (s.min'_mem hs) fun _ ↦ τ
      rw [prod_const] at hm; exact hm
    · exact (zero_mul _).symm
  rw [hLHS, sum_mul_prod_eq_sum_mul_sum (M := Polynomial ℚ) hs
    (fun B ↦ if #B = t then τ else 0) (fun _ ↦ τ)]
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [ite_eq_left rfl]
    have hRHS : ∀ x ∈ s, (∑ L : NoncrossingPartition {y ∈ s | y < x},
          (if #(insert x (L.1.part (s.min' hs))) = 1 then τ else 0) *
            ∏ B ∈ L.1.parts with s.min' hs ∉ B, τ) *
          (∑ R : NoncrossingPartition {y ∈ s | x < y}, ∏ _B ∈ R.1.parts, τ) =
          if x = s.min' hs then τ * narayanaPoly (#s - 1) else 0 := fun x hx ↦ by
      by_cases hxm : x = s.min' hs
      · subst hxm
        have hL0 : {y ∈ s | y < s.min' hs} = ∅ :=
          filter_eq_empty_iff.2 fun y hy ↦ not_lt.2 (s.min'_le y hy)
        have hnotm : s.min' hs ∉ {y ∈ s | y < s.min' hs} := by rw [hL0]; exact notMem_empty _
        have hR : {y ∈ s | s.min' hs < y} = s.erase (s.min' hs) := by
          ext y; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hy, h⟩ ↦ ⟨h.ne', hy⟩,
            fun ⟨hne, hy⟩ ↦ ⟨hy, (s.min'_le y hy).lt_of_ne hne.symm⟩⟩
        rw [ite_eq_left rfl, sum_eq_single ⊥ (fun L _ hL ↦ absurd (eq_bot_of_eq_empty hL0 L) hL)
          (fun h ↦ absurd (mem_univ ⊥) h), coe_bot, (Finpartition.part_eq_empty _).2 hnotm,
          insert_empty_eq, card_singleton, ite_eq_left rfl, Finpartition.parts_eq_empty_iff.2 hL0,
          filter_empty, prod_empty, mul_one]
        simp_rw [prod_const, sum_pow_card_parts_eq_narayanaPoly, hR,
          card_erase_of_mem (s.min'_mem hs)]
      · have hmL : s.min' hs ∈ {y ∈ s | y < x} :=
          mem_filter.2 ⟨s.min'_mem hs, (s.min'_le x hx).lt_of_ne (Ne.symm hxm)⟩
        have hzero : ∀ L : NoncrossingPartition {y ∈ s | y < x},
            #(insert x (L.1.part (s.min' hs))) ≠ 1 := fun L ↦ by
          rw [card_insert_of_notMem fun h ↦ (mem_filter.1 (L.1.part_subset _ h)).2.false]
          have hpos := (L.1.nonempty_of_mem_parts (L.1.part_mem.2 hmL)).card_pos; omega
        rw [ite_eq_right hxm]; simp [ite_eq_right (hzero _)]
    rw [sum_congr rfl hRHS, sum_ite_eq' s (s.min' hs) (fun _ ↦ τ * narayanaPoly (#s - 1)),
      ite_eq_left (s.min'_mem hs)]
  · rw [ite_eq_right (by omega)]; refine sum_congr rfl fun x _ ↦ ?_; congr 1
    · by_cases hsL : ({y ∈ s | y < x}).Nonempty
      · have hmL : s.min' hs ∈ {y ∈ s | y < x} := by
          obtain ⟨y, hy⟩ := hsL
          exact mem_filter.2 ⟨s.min'_mem hs,
            (s.min'_le y (mem_filter.1 hy).1).trans_lt (mem_filter.1 hy).2⟩
        have hminL : ({y ∈ s | y < x}).min' hsL = s.min' hs :=
          le_antisymm (min'_le _ _ hmL) (le_min' _ _ _ fun y hy ↦ s.min'_le y (mem_filter.1 hy).1)
        rw [firstBlockPoly, dite_eq_left hsL, hminL]; refine sum_congr rfl fun L _ ↦ ?_
        rw [card_insert_of_notMem fun h ↦ (mem_filter.1 (L.1.part_subset _ h)).2.false]
        by_cases hcard : #(L.1.part (s.min' hs)) = t - 1
        · rw [ite_eq_left (by omega), ite_eq_left hcard]
          have hm := L.1.prod_parts_eq_mul_prod_filter_notMem hmL fun _ ↦ τ
          rw [prod_const] at hm; exact hm.symm
        · rw [ite_eq_right (by omega), ite_eq_right hcard, zero_mul]
      · have hL0 := Finset.not_nonempty_iff_eq_empty.1 hsL
        have hnotm : s.min' hs ∉ {y ∈ s | y < x} := by rw [hL0]; exact notMem_empty _
        rw [firstBlockPoly, dite_eq_right hsL, sum_eq_single ⊥
          (fun L _ hL ↦ absurd (eq_bot_of_eq_empty hL0 L) hL) (fun h ↦ absurd (mem_univ ⊥) h),
          coe_bot, (Finpartition.part_eq_empty _).2 hnotm, insert_empty_eq, card_singleton,
          ite_eq_right (by omega), zero_mul]
    · simp_rw [prod_const, sum_pow_card_parts_eq_narayanaPoly]

private theorem firstBlockPoly_of_not_nonempty {α : Type*} [LinearOrder α] (u : ℕ) {s : Finset α}
    (hs : ¬ s.Nonempty) :
    firstBlockPoly (u + 1) s =
      PowerSeries.coeff #s (PowerSeries.C τ * PowerSeries.X ^ (u + 1) * (1 + 𝔸) ^ (u + 1)) := by
  have h0 : #s = 0 := card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hs)
  rw [firstBlockPoly, dite_eq_right hs, h0, mul_comm (PowerSeries.C τ), mul_assoc,
    PowerSeries.coeff_X_pow_mul']
  simp

private theorem firstBlockPoly_eq_coeff {t : ℕ} (ht : 1 ≤ t) :
    ∀ {α : Type*} [LinearOrder α] (s : Finset α),
      firstBlockPoly t s =
        PowerSeries.coeff #s (PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro α _ s; by_cases hs : s.Nonempty
    · rw [firstBlockPoly_rec hs le_rfl, ite_eq_left rfl]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hs.card_pos.ne'
      rw [hm, Nat.add_sub_cancel, ← coeff_one_add_narayanaSeries, ← PowerSeries.coeff_C_mul,
        ← PowerSeries.coeff_succ_X_mul]; congr 1; ring
    · exact firstBlockPoly_of_not_nonempty 0 hs
  | succ t ht ih =>
    intro α _ s; by_cases hs : s.Nonempty
    · rw [firstBlockPoly_rec hs (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
      simp_rw [ih]; rw [sum_card_filter_lt_card_filter_gt s (fun i j ↦
        PowerSeries.coeff i (PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) * narayanaPoly j)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hs.card_pos.ne'
      rw [hm, Nat.add_sub_cancel]
      have hmul :=
        PowerSeries.coeff_mul m (PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) (1 + 𝔸)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
      have hprod : ∑ i ∈ range (m + 1), PowerSeries.coeff i
            (PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) * narayanaPoly (m - i) =
          PowerSeries.coeff m ((PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) * (1 + 𝔸)) := by
        rw [hmul]; exact sum_congr rfl fun i _ ↦ by rw [coeff_one_add_narayanaSeries]
      rw [hprod, ← PowerSeries.coeff_succ_X_mul]; congr 1; ring
    · exact firstBlockPoly_of_not_nonempty t hs

/-! #### Closed form for powers of `narayanaSeries` -/

private def bin (n : ℕ) (r : ℤ) : ℚ := if 0 ≤ r then (n.choose r.toNat : ℚ) else 0

private theorem bin_natCast (n m : ℕ) : bin n (m : ℤ) = n.choose m := by simp [bin]

private theorem bin_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) : bin n r = 0 := by simp [bin, not_le.2 hr]

private theorem bin_succ (n : ℕ) (r : ℤ) : bin (n + 1) r = bin n r + bin n (r - 1) := by
  rcases lt_or_ge r 0 with h | h
  · rw [bin_of_neg _ h, bin_of_neg _ h, bin_of_neg _ (by omega)]; simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases m with
    | zero => simp [bin]
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, bin_natCast, bin_natCast,
        bin_natCast, Nat.choose_succ_succ', add_comm]; push_cast; ring

private theorem bin_ratio (n : ℕ) (r : ℤ) :
    ((r : ℚ) + 1) * bin n (r + 1) = ((n : ℚ) - r) * bin n r := by
  rcases lt_or_ge r (-1) with h | h
  · rw [bin_of_neg _ (by omega), bin_of_neg _ (by omega)]; simp
  · rcases eq_or_lt_of_le h with rfl | h
    · rw [bin_of_neg n (by omega : (-1 : ℤ) < 0)]; simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
      rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, bin_natCast, bin_natCast]
      rcases le_or_gt m n with hmn | hmn
      · have hq := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n m)
        push_cast [Nat.cast_sub hmn] at hq; push_cast; linarith
      · rw [Nat.choose_eq_zero_of_lt hmn, Nat.choose_eq_zero_of_lt (by omega)]; simp

private theorem key_identity (n : ℕ) (hn : 1 ≤ n) (K : ℕ) (M : ℤ) :
    (K : ℚ) / (n + 1) * bin (n + 1) M * bin (n + 1) (M - K) =
      ((K : ℚ) - 1) / n * bin n (M - 1) * bin n (M - K) + K / n * bin n M * bin n (M - K) +
        K / n * bin n (M - 1) * bin n (M - K - 1) +
        (K + 1) / n * bin n M * bin n (M - K - 1) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have R1 := bin_ratio n (M - 1); have R2 := bin_ratio n (M - K - 1)
  rw [sub_add_cancel] at R1 R2; push_cast at R1 R2; rw [bin_succ n M, bin_succ n (M - K)]
  have hD : (n : ℚ) * K * (bin n M + bin n (M - 1)) * (bin n (M - K) + bin n (M - K - 1)) =
      (n + 1) * ((K - 1) * bin n (M - 1) * bin n (M - K) + K * bin n M * bin n (M - K) +
        K * bin n (M - 1) * bin n (M - K - 1) + (K + 1) * bin n M * bin n (M - K - 1)) := by
    linear_combination (-bin n (M - K) - bin n (M - K - 1)) * R1 +
      (bin n M + bin n (M - 1)) * R2
  field_simp; linear_combination hD

private theorem coeff_zero_pow (k : ℕ) : PowerSeries.coeff 0 (𝔸 ^ k) = if k = 0 then 1 else 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_narayanaSeries, ite_eq_left rfl]
  cases k <;> simp

private theorem coeff_succ_pow (k n : ℕ) :
    PowerSeries.coeff (n + 1) (𝔸 ^ (k + 1)) = τ * PowerSeries.coeff n (𝔸 ^ k) +
      (PowerSeries.coeff n (𝔸 ^ (k + 1)) + τ * PowerSeries.coeff n (𝔸 ^ (k + 1))) +
        PowerSeries.coeff n (𝔸 ^ (k + 2)) := by
  have h : 𝔸 ^ (k + 1) = PowerSeries.X * (PowerSeries.C τ * 𝔸 ^ k +
      (𝔸 ^ (k + 1) + PowerSeries.C τ * 𝔸 ^ (k + 1)) + 𝔸 ^ (k + 2)) := by
    calc 𝔸 ^ (k + 1) = 𝔸 * 𝔸 ^ k := pow_succ' _ _
      _ = (PowerSeries.X * (PowerSeries.C τ + 𝔸) * (1 + 𝔸)) * 𝔸 ^ k := by rw [← narayanaSeries_eq]
      _ = _ := by ring
  conv_lhs => rw [h]; simp only [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul]

private theorem coeff_coeff_pow {n : ℕ} (hn : 1 ≤ n) (k m : ℕ) :
    (PowerSeries.coeff n (𝔸 ^ k)).coeff m = (k : ℚ) / n * bin n m * bin n ((m : ℤ) - k) := by
  induction n, hn using Nat.le_induction generalizing k m with
  | base =>
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_succ_pow, coeff_zero_pow, coeff_zero_pow, coeff_zero_pow]
      cases k with
      | zero => rcases m with _ | _ | m <;> simp [bin, Polynomial.coeff_X, Nat.choose_eq_zero_of_lt]
      | succ k =>
        have hR : ((k + 1 + 1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) * bin 1 m *
            bin 1 ((m : ℤ) - ((k + 1 + 1 : ℕ) : ℤ)) = 0 := by
          rcases lt_or_ge m 2 with hm | hm
          · rw [bin_of_neg 1 (by omega : (m : ℤ) - ((k + 1 + 1 : ℕ) : ℤ) < 0)]; simp
          · rw [bin_natCast, Nat.choose_eq_zero_of_lt (by omega)]; simp
        exact Eq.trans (by simp) hR.symm
  | succ n hn ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_succ_pow, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add]
      rcases m with _ | m
      · have h0 : ∀ (j i : ℕ), bin j (((0 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) = 0 := fun j i ↦
          bin_of_neg _ (by omega)
        rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, ih (k + 1) 0, ih (k + 2) 0,
          h0, h0, h0]; simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, ih k m, ih (k + 1) m,
          ih (k + 1) (m + 1), ih (k + 2) (m + 1)]
        have key := key_identity n hn (k + 1) ((m : ℤ) + 1); push_cast at key ⊢
        rw [show (m : ℤ) + 1 - ((k : ℤ) + 1) - 1 = m - ((k : ℤ) + 1) by ring,
          show (m : ℤ) + 1 - 1 = m by ring,
          show (m : ℤ) + 1 - ((k : ℤ) + 1) = m - k by ring] at key
        rw [show (m : ℤ) + 1 - ((k : ℤ) + 1) = m - k by ring,
          show (m : ℤ) + 1 - ((k : ℤ) + 2) = m - ((k : ℤ) + 1) by ring]
        linear_combination -key

/-! #### Arizmendi (2012, Proposition 2.1) block-size enumeration -/

private theorem vandermonde_bin_sum (t m j : ℕ) (ht : 1 ≤ t) :
    ∑ r ∈ range t, ((t - 1).choose r : ℚ) * bin m ((j : ℤ) - r) =
      ((t - 1 + m).choose j : ℚ) := by
  have hterm (r : ℕ) : ((t - 1).choose r : ℚ) * bin m ((j : ℤ) - r) =
      (((t - 1).choose r * (if r ≤ j then m.choose (j - r) else 0) : ℕ) : ℚ) := by
    by_cases hr : r ≤ j
    · rw [ite_eq_left hr, show (j : ℤ) - r = ((j - r : ℕ) : ℤ) by omega, bin_natCast]
      push_cast; rfl
    · rw [ite_eq_right hr, bin_of_neg _ (by omega)]; simp
  simp_rw [hterm, ← Nat.cast_sum]; congr 1
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_subset (range_subset_range.2 (le_max_left t (j + 1))) (fun r _ hr ↦ by
      simp only [mem_range, not_lt] at hr; rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]),
    ← sum_subset (range_subset_range.2 (le_max_right t (j + 1))) (fun r _ hr ↦ by
      simp only [mem_range, not_lt] at hr; rw [ite_eq_right (by omega), mul_zero])]
  exact sum_congr rfl fun r hr ↦ by rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hr))]

/-- **Arizmendi (2012, Proposition 2.1) block-size enumeration**: for `1 ≤ q`, `2 ≤ k ≤ q - 1`,
and `1 ≤ t ≤ q - k + 1`, the total number of blocks of size `t` across all `k`-block noncrossing
partitions of `Fin q` equals `\binom{q}{k - 1} \binom{q - t - 1}{k - 2}`. -/
theorem sum_card_parts_filter_card_eq {q k t : ℕ}
    (hq : 1 ≤ q) (hk2 : 2 ≤ k) (hkq : k ≤ q - 1) (ht1 : 1 ≤ t) (htq : t ≤ q - k + 1) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)) with #σ.1.parts = k,
        #{A ∈ σ.1.parts | #A = t} =
      q.choose (k - 1) * (q - t - 1).choose (k - 2) := by
  set m := q - t
  have hm : 1 ≤ m := by omega
  have hqt : q = m + t := by omega
  let N := #{σ : NC q | #σ.1.parts = k ∧ #(σ.1.part ⟨0, hq⟩) = t}
  have hcyc : t * ∑ σ : NC q with #σ.1.parts = k, #{A ∈ σ.1.parts | #A = t} = q * N :=
    mul_sum_card_parts_filter_card_eq hq
  have hpoly : (firstBlockPoly t (univ : Finset (Fin q))).coeff k = (N : ℚ) := by
    have hne : (univ : Finset (Fin q)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩
    have hmin : (univ : Finset (Fin q)).min' hne = ⟨0, hq⟩ :=
      le_antisymm (min'_le _ _ (mem_univ _))
        (le_min' _ _ _ fun y _ ↦ Fin.mk_le_mk.2 (Nat.zero_le y.1))
    simp only [N, firstBlockPoly, dite_eq_left hne, hmin, Polynomial.finsetSum_coeff, card_filter]
    push_cast; refine sum_congr rfl fun σ _ ↦ ?_
    by_cases ht0 : #(σ.1.part ⟨0, hq⟩) = t <;> by_cases hk0 : #σ.1.parts = k <;>
      simp [ht0, hk0, Polynomial.coeff_X_pow, Ne.symm]
  have hser := congrArg (fun p : Polynomial ℚ ↦ p.coeff k)
    (firstBlockPoly_eq_coeff ht1 (univ : Finset (Fin q)))
  rw [hpoly, card_univ, Fintype.card_fin] at hser
  have hcoeff_m : PowerSeries.coeff q (PowerSeries.C τ * PowerSeries.X ^ t * (1 + 𝔸) ^ t) =
      τ * PowerSeries.coeff m ((1 + 𝔸) ^ t) := by
    rw [mul_comm (PowerSeries.C τ), mul_assoc, hqt, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_C_mul]
  have hkeq : k = k - 2 + 1 + 1 := by omega
  rw [hcoeff_m, hkeq, Polynomial.coeff_X_mul] at hser
  have hpow : PowerSeries.coeff m ((1 + 𝔸) ^ t) =
      ∑ r ∈ range (t + 1), PowerSeries.coeff m (𝔸 ^ r) * ((t.choose r : ℕ) : Polynomial ℚ) := by
    rw [add_comm 1 𝔸, add_pow, map_sum]
    exact sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, PowerSeries.coeff_mul_natCast]
  rw [hpow, Polynomial.finsetSum_coeff, sum_range_succ'] at hser
  have hr0 :
      ((PowerSeries.coeff m (𝔸 ^ 0) * ((t.choose 0 : ℕ) : Polynomial ℚ))).coeff (k - 2 + 1) =
        0 := by
    rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, PowerSeries.coeff_one,
      ite_eq_right (by omega), Polynomial.coeff_zero]
  rw [hr0, add_zero] at hser
  have hsum_q : ∑ r ∈ range t,
        ((PowerSeries.coeff m (𝔸 ^ (r + 1)) * ((t.choose (r + 1) : ℕ) : Polynomial ℚ))).coeff
          (k - 2 + 1) = (t : ℚ) / m * (m.choose (k - 1) : ℚ) * ((q - 1).choose (k - 2) : ℚ) := by
    have hterm (r : ℕ) :
        ((PowerSeries.coeff m (𝔸 ^ (r + 1)) * ((t.choose (r + 1) : ℕ) : Polynomial ℚ))).coeff
            (k - 2 + 1) = (t : ℚ) / m * (m.choose (k - 1) : ℚ) *
            (((t - 1).choose r : ℚ) * bin m ((k - 2 : ℕ) - r)) := by
      rw [Polynomial.coeff_mul_natCast, coeff_coeff_pow hm (r + 1) (k - 2 + 1), bin_natCast]
      have habs : (t.choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
          (t : ℚ) * ((t - 1).choose r : ℚ) := by
        have hnat := Nat.add_one_mul_choose_eq (t - 1) r; rw [Nat.sub_add_cancel ht1] at hnat
        exact_mod_cast (by linarith : t.choose (r + 1) * (r + 1) = t * (t - 1).choose r)
      rw [show ((k - 2 + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) - r by
          push_cast; ring, show k - 2 + 1 = k - 1 by omega]
      calc ((r + 1 : ℕ) : ℚ) / m * (m.choose (k - 1) : ℚ) * bin m ((k - 2 : ℕ) - r) *
            (t.choose (r + 1) : ℚ)
          = ((t.choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ)) / m * (m.choose (k - 1) : ℚ) *
              bin m ((k - 2 : ℕ) - r) := by ring
        _ = (t : ℚ) / m * (m.choose (k - 1) : ℚ) *
              (((t - 1).choose r : ℚ) * bin m ((k - 2 : ℕ) - r)) := by rw [habs]; ring
    simp_rw [hterm, ← mul_sum, vandermonde_bin_sum t m (k - 2) ht1, show t - 1 + m = q - 1 by omega]
  rw [hsum_q] at hser
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  have hnat_part : m * N = t * m.choose (k - 1) * (q - 1).choose (k - 2) := by
    have hq' : ((m * N : ℕ) : ℚ) = ((t * m.choose (k - 1) * (q - 1).choose (k - 2) : ℕ) : ℚ) := by
      push_cast; rw [hser]; field_simp
    exact_mod_cast hq'
  have habs_q : q * (q - 1).choose (k - 2) = (k - 1) * q.choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (q - 1) (k - 2)
    rw [Nat.sub_add_cancel hq, show k - 2 + 1 = k - 1 by omega] at h; linarith
  have habs_m : (k - 1) * m.choose (k - 1) = m * (m - 1).choose (k - 2) := by
    have h := Nat.add_one_mul_choose_eq (m - 1) (k - 2)
    rw [Nat.sub_add_cancel hm, show k - 2 + 1 = k - 1 by omega] at h; linarith
  have hfinal := congrArg (m * ·) hcyc; rw [← mul_assoc] at hfinal
  have hfinal2 : (m * t) * ∑ σ : NC q with #σ.1.parts = k, #{A ∈ σ.1.parts | #A = t} =
      (m * t) * (q.choose (k - 1) * (q - t - 1).choose (k - 2)) := by
    calc (m * t) * ∑ σ : NC q with #σ.1.parts = k, #{A ∈ σ.1.parts | #A = t}
        = q * (m * N) := by rw [hfinal]; ring
      _ = t * m.choose (k - 1) * (q * (q - 1).choose (k - 2)) := by rw [hnat_part]; ring
      _ = t * (q.choose (k - 1) * ((k - 1) * m.choose (k - 1))) := by rw [habs_q]; ring
      _ = (m * t) * (q.choose (k - 1) * (m - 1).choose (k - 2)) := by rw [habs_m]; ring
  exact Nat.mul_left_cancel (Nat.mul_pos hm ht1) hfinal2

private theorem sum_choose_two_mul_choose_eq (q r : ℕ) :
    ∑ t ∈ range q, t.choose 2 * (q - t - 1).choose r = q.choose (r + 3) := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]; cases r with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one]; have hsub := ih 0
      simp only [Nat.choose_zero_right, mul_one, zero_add] at hsub
      rw [hsub, add_comm (q.choose 3), Nat.choose_succ_succ']
    | succ r =>
      have h0 : q + 1 - q - 1 = 0 := by omega
      rw [h0, Nat.choose_zero_succ, mul_zero, add_zero]
      have hterm (t : ℕ) (ht : t ∈ range q) : t.choose 2 * (q + 1 - t - 1).choose (r + 1) =
          t.choose 2 * (q - t - 1).choose r + t.choose 2 * (q - t - 1).choose (r + 1) := by
        have ht' := mem_range.1 ht
        rw [show q + 1 - t - 1 = (q - t - 1) + 1 by omega, Nat.choose_succ_succ', mul_add]
      rw [sum_congr rfl hterm, sum_add_distrib, ih r, ih (r + 1), Nat.choose_succ_succ']

/-- Quadratic block-pair sum across `k`-block noncrossing partitions of `Fin q`: for `1 ≤ q` and
`1 ≤ k ≤ q`, `∑_{σ ∈ NC_k(q)} ∑_{A ∈ σ} \binom{|A|}{2} = \binom{q}{k - 1} \binom{q}{k + 1}`. -/
theorem sum_sum_choose_two_eq {q k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)) with #σ.1.parts = k,
        ∑ A ∈ σ.1.parts, (#A).choose 2 = q.choose (k - 1) * q.choose (k + 1) := by
  have hne : (univ : Finset (Fin q)) ≠ ∅ := (univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩).ne_empty
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have htop : (univ.filter fun σ : NC q ↦ #σ.1.parts = 1) = {⊤} := by
      ext σ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [Finpartition.card_parts_eq_one_iff hne]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h, coe_top]⟩
    rw [htop, sum_singleton, coe_top, Finpartition.parts_top hne, sum_singleton, card_univ,
      Fintype.card_fin, Nat.sub_self, Nat.choose_zero_right, one_mul]
  rcases eq_or_lt_of_le hkq with heq | hkq'
  · subst heq
    have hzero : ∀ σ ∈ univ.filter fun σ : NC k ↦ #σ.1.parts = k,
        ∑ A ∈ σ.1.parts, (#A).choose 2 = 0 := fun σ hσ ↦ by
      have hc := (mem_filter.1 hσ).2
      have hsum : ∑ A ∈ σ.1.parts, #A = k := by
        simpa [card_univ, Fintype.card_fin] using σ.1.sum_card_parts
      have hle1 : ∀ A ∈ σ.1.parts, #A ≤ 1 := fun A hA ↦ by
        by_contra! h2
        have hgt : k < ∑ B ∈ σ.1.parts, #B := calc
          k = ∑ _B ∈ σ.1.parts, 1 := by simp [hc]
          _ < ∑ B ∈ σ.1.parts, #B :=
              sum_lt_sum (fun B hB ↦ (σ.1.nonempty_of_mem_parts hB).card_pos) ⟨A, hA, h2⟩
        omega
      exact sum_eq_zero fun A hA ↦ Nat.choose_eq_zero_of_lt (by have := hle1 A hA; omega)
    rw [sum_eq_zero hzero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero]
  have hkq1 : k ≤ q - 1 := by omega
  have hbound : ∀ σ ∈ univ.filter fun σ : NC q ↦ #σ.1.parts = k,
      ∀ A ∈ σ.1.parts, #A ≤ q - k + 1 := fun σ hσ A hA ↦ by
    have hc := (mem_filter.1 hσ).2
    have hsum : ∑ B ∈ σ.1.parts, #B = q := by
      simpa [card_univ, Fintype.card_fin] using σ.1.sum_card_parts
    rw [← add_sum_erase _ _ hA] at hsum
    have hge : k - 1 ≤ ∑ B ∈ σ.1.parts.erase A, #B := calc
      k - 1 = #(σ.1.parts.erase A) := by rw [card_erase_of_mem hA, hc]
      _ = ∑ _B ∈ σ.1.parts.erase A, 1 := by simp
      _ ≤ ∑ B ∈ σ.1.parts.erase A, #B :=
          sum_le_sum fun B hB ↦ (σ.1.nonempty_of_mem_parts (mem_erase.1 hB).2).card_pos
    omega
  have hexp (σ : NC q) (hσ : σ ∈ univ.filter fun σ : NC q ↦ #σ.1.parts = k) :
      ∑ A ∈ σ.1.parts, (#A).choose 2 =
        ∑ t ∈ Icc 2 (q - k + 1), t.choose 2 * #{A ∈ σ.1.parts | #A = t} := by
    have hA (A : Finset (Fin q)) (hA : A ∈ σ.1.parts) :
        (#A).choose 2 = ∑ t ∈ Icc 2 (q - k + 1), if #A = t then t.choose 2 else 0 := by
      by_cases h2 : 2 ≤ #A
      · have hmem : #A ∈ Icc 2 (q - k + 1) := mem_Icc.2 ⟨h2, hbound σ hσ A hA⟩
        rw [sum_eq_single #A (fun t _ ht ↦ ite_eq_right ht.symm) (fun h ↦ absurd hmem h),
          ite_eq_left rfl]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact (sum_eq_zero fun t ht ↦ ite_eq_right (by have := (mem_Icc.1 ht).1; omega)).symm
    rw [sum_congr rfl hA, sum_comm]; refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
  rw [sum_congr rfl hexp, sum_comm]
  have hterm (t : ℕ) (ht : t ∈ Icc 2 (q - k + 1)) :
      ∑ σ : NC q with #σ.1.parts = k, t.choose 2 * #{A ∈ σ.1.parts | #A = t} =
        q.choose (k - 1) * (t.choose 2 * (q - t - 1).choose (k - 2)) := by
    rw [← mul_sum, sum_card_parts_filter_card_eq hq hk2 hkq1 (by have := (mem_Icc.1 ht).1; omega)
      (mem_Icc.1 ht).2]; ring
  rw [sum_congr rfl hterm, ← mul_sum]; congr 1
  have hsub : Icc 2 (q - k + 1) ⊆ range q := fun t ht ↦ by
    have := mem_Icc.1 ht; exact mem_range.2 (by omega)
  rw [sum_subset hsub fun t ht hnot ↦ by
      rw [mem_range] at ht; simp only [mem_Icc, not_and, not_le] at hnot
      rcases lt_or_ge t 2 with ht2 | ht2
      · rw [Nat.choose_eq_zero_of_lt (n := t) (k := 2) ht2, zero_mul]
      · have hqlt := hnot ht2
        rw [Nat.choose_eq_zero_of_lt (n := q - t - 1) (k := k - 2) (by omega), mul_zero],
    sum_choose_two_mul_choose_eq q (k - 2), show k - 2 + 3 = k + 1 by omega]

/-- Extended form of `sum_sum_choose_two_eq` valid for every `k : ℕ` (including `k = 0` and
`k > q`). -/
theorem sum_sum_choose_two_eq_ite {q k : ℕ} (hq : 1 ≤ q) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)) with #σ.1.parts = k,
        ∑ A ∈ σ.1.parts, (#A).choose 2 =
      if k = 0 then 0 else q.choose (k - 1) * q.choose (k + 1) := by
  split_ifs with hk0
  · subst hk0
    have h0 : (univ.filter fun σ : NC q ↦ #σ.1.parts = 0) = ∅ := by
      rw [← card_eq_zero, card_filter_card_parts_eq_zero, card_univ, Fintype.card_fin]
      exact ite_eq_right (by omega)
    rw [h0, sum_empty]
  · rcases le_or_gt k q with hkq | hqk
    · exact sum_sum_choose_two_eq hq (Nat.pos_of_ne_zero hk0) hkq
    · have h0 : (univ.filter fun σ : NC q ↦ #σ.1.parts = k) = ∅ :=
        filter_eq_empty_iff.2 fun σ _ hσ ↦ by
          have hle := σ.1.card_parts_le_card; rw [card_univ, Fintype.card_fin] at hle; omega
      rw [h0, sum_empty, Nat.choose_eq_zero_of_lt (n := q) (k := k + 1) (by omega), mul_zero]

private theorem sum_mul_sum_choose_two_eq {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 ≤ q)
    (f : ℕ → R) :
    ∑ π : NC q, f #π.1.parts * ∑ A ∈ π.1.parts, ((#A).choose 2 : R) =
      ∑ k ∈ Icc 1 q, f k * ((q.choose (k - 1) * q.choose (k + 1) : ℕ) : R) := by
  have hmaps : ∀ π ∈ (univ : Finset (NC q)), #π.1.parts ∈ Icc 1 q := fun π _ ↦ by
    have hpos := (π.1.parts_nonempty (univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩).ne_empty).card_pos
    have hle := π.1.card_parts_le_card; rw [card_univ, Fintype.card_fin] at hle
    exact mem_Icc.2 ⟨hpos, hle⟩
  rw [← sum_fiberwise_of_maps_to hmaps]; refine sum_congr rfl fun k hk ↦ ?_
  have hcongr : ∑ π : NC q with #π.1.parts = k,
        f #π.1.parts * ∑ A ∈ π.1.parts, ((#A).choose 2 : R) =
      f k * ((∑ π : NC q with #π.1.parts = k, ∑ A ∈ π.1.parts, (#A).choose 2 : ℕ) : R) := by
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun π hπ ↦ by rw [(mem_filter.1 hπ).2, Nat.cast_sum]
  rw [hcongr, sum_sum_choose_two_eq hq (mem_Icc.1 hk).1 (mem_Icc.1 hk).2]

/-- **Weighted Kreweras block-pair identity** (left Kreweras form): for any commutative semiring
`R`, `1 ≤ q`, and `c : R`,
`∑_{σ ∈ NC(q)} c^{|σ| - 1} ∑_{A ∈ K_L(σ)} \binom{|A|}{2} =
 ∑_{σ ∈ NC(q)} c^{|σ|} ∑_{A ∈ σ} \binom{|A|}{2}`. -/
theorem sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras
    {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 ≤ q) (c : R) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
        c ^ (#σ.1.parts - 1) * ∑ A ∈ (leftKreweras σ).1.parts, ((#A).choose 2 : R) =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
        c ^ #σ.1.parts * ∑ A ∈ σ.1.parts, ((#A).choose 2 : R) := by
  have hLHS_bij :
      ∑ σ : NC q, c ^ (#σ.1.parts - 1) * ∑ A ∈ (leftKreweras σ).1.parts, ((#A).choose 2 : R) =
        ∑ π : NC q, c ^ (q - #π.1.parts) * ∑ A ∈ π.1.parts, ((#A).choose 2 : R) := by
    refine Fintype.sum_bijective leftKreweras leftKreweras_bijective _ _ fun σ ↦ ?_
    have hc := card_parts_leftKreweras (by omega) σ
    rw [show #σ.1.parts - 1 = q - #(leftKreweras σ).1.parts by omega]
  have hdrop (f : ℕ → R) :
      ∑ k ∈ Icc 1 q, f k * ((q.choose (k - 1) * q.choose (k + 1) : ℕ) : R) =
        ∑ k ∈ Icc 1 (q - 1), f k * ((q.choose (k - 1) * q.choose (k + 1) : ℕ) : R) := by
    refine (sum_subset (Icc_subset_Icc_right (Nat.sub_le q 1)) fun k hk hnot ↦ ?_).symm
    obtain ⟨hk1, hkq⟩ := mem_Icc.1 hk; simp only [mem_Icc, not_and, not_le] at hnot
    have hkeq : k = q := by have := hnot hk1; omega
    rw [hkeq, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), mul_zero, Nat.cast_zero, mul_zero]
  rw [hLHS_bij, sum_mul_sum_choose_two_eq hq (fun k ↦ c ^ (q - k)),
    sum_mul_sum_choose_two_eq hq (fun k ↦ c ^ k), hdrop, hdrop]
  refine sum_bij' (fun k _ ↦ q - k) (fun k _ ↦ q - k)
    (fun k hk ↦ by have := mem_Icc.1 hk; exact mem_Icc.2 ⟨by omega, by omega⟩)
    (fun k hk ↦ by have := mem_Icc.1 hk; exact mem_Icc.2 ⟨by omega, by omega⟩)
    (fun k hk ↦ by have := mem_Icc.1 hk; omega) (fun k hk ↦ by have := mem_Icc.1 hk; omega)
    fun k hk ↦ ?_
  obtain ⟨hk1, hkq⟩ := mem_Icc.1 hk
  rw [show q - k - 1 = q - (k + 1) by omega, Nat.choose_symm (by omega : k + 1 ≤ q),
    show q - k + 1 = q - (k - 1) by omega, Nat.choose_symm (by omega : k - 1 ≤ q),
    mul_comm (q.choose (k + 1))]

/-- **Weighted Kreweras block-pair identity** (right Kreweras form): for any commutative semiring
`R`, `1 ≤ q`, and `c : R`,
`∑_{σ ∈ NC(q)} c^{|σ| - 1} ∑_{A ∈ K(σ)} \binom{|A|}{2} =
 ∑_{σ ∈ NC(q)} c^{|σ|} ∑_{A ∈ σ} \binom{|A|}{2}`. -/
theorem sum_pow_card_parts_sub_one_mul_sum_choose_two_kreweras
    {R : Type*} [CommSemiring R] {q : ℕ} (hq : 1 ≤ q) (c : R) :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
        c ^ (#σ.1.parts - 1) * ∑ A ∈ (kreweras σ).1.parts, ((#A).choose 2 : R) =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin q)),
        c ^ #σ.1.parts * ∑ A ∈ σ.1.parts, ((#A).choose 2 : R) := by
  simp_rw [← sum_parts_leftKreweras_card _ fun t ↦ (t.choose 2 : R)]
  exact sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras hq c

/-! #### Concrete `Fin 3` and `Fin 4` verification witnesses -/

private noncomputable def pairNCP3 (a b : Fin 3) : NC 3 :=
  ⟨Finpartition.pairPartition univ a b (by simp), Finpartition.isNoncrossing_pairPartition _⟩

private theorem parts_pairNCP3 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pairNCP3 a b).1.parts = {{a, b}, {c}} := by
  have hsdiff : (univ : Finset (Fin 3)) \ {a, b} = {c} := by
    ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    fin_cases z <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  ext B; simp only [pairNCP3, Finpartition.mem_parts_pairPartition, hsdiff, mem_insert,
    mem_singleton]
  exact ⟨fun h ↦ h.imp id fun ⟨k, hkc, hkB⟩ ↦ by rw [← hkB, hkc],
    fun h ↦ h.imp id fun hBc ↦ ⟨c, rfl, hBc.symm⟩⟩

private theorem pairNCP3_stats (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(pairNCP3 a b).1.parts = 2 ∧ #{A ∈ (pairNCP3 a b).1.parts | #A = 2} = 1 := by
  rw [parts_pairNCP3 a b c hab hac hbc]
  have hne : ({a, b} : Finset (Fin 3)) ≠ {c} := fun h ↦
    hac (mem_singleton.1 (h ▸ mem_insert_self a _))
  refine ⟨card_pair hne, ?_⟩
  rw [filter_insert, ite_eq_left (card_pair hab), filter_singleton,
    ite_eq_right (by rw [card_singleton]; omega)]; simp

private theorem pairNCP3_ne (c f : Fin 3) {a b d e : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hne : ({a, b} : Finset (Fin 3)) ≠ {d, e}) : pairNCP3 a b ≠ pairNCP3 d e := by
  intro h; have hp := congrArg (fun p : NC 3 ↦ p.1.parts) h
  rw [parts_pairNCP3 a b c hab hac hbc, parts_pairNCP3 d e f hde hdf hef] at hp
  rcases mem_insert.1 (hp ▸ mem_insert_self _ _ :
      ({a, b} : Finset (Fin 3)) ∈ ({{d, e}, {f}} : Finset (Finset (Fin 3)))) with h1 | h1
  · exact hne h1
  · have := congrArg Finset.card (mem_singleton.1 h1); rw [card_pair hab, card_singleton] at this
    omega

/-- Concrete `Fin 3` verification of `sum_card_parts_filter_card_eq` (`k = 2, t = 2`):
both sides equal `3`, checked by explicit enumeration of the three `2`-block partitions of
`Fin 3`. -/
theorem sum_card_parts_filter_card_eq_fin_three :
    ∑ σ : NoncrossingPartition (univ : Finset (Fin 3)) with #σ.1.parts = 2,
        #{A ∈ σ.1.parts | #A = 2} = 3 := by
  let p₁ := pairNCP3 0 1
  let p₂ := pairNCP3 1 2
  let p₃ := pairNCP3 0 2
  have h12 : p₁ ≠ p₂ := pairNCP3_ne 2 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h13 : p₁ ≠ p₃ := pairNCP3_ne 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h23 : p₂ ≠ p₃ := pairNCP3_ne 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h1 := pairNCP3_stats 0 1 2 (by decide) (by decide) (by decide)
  have h2 := pairNCP3_stats 1 2 0 (by decide) (by decide) (by decide)
  have h3 := pairNCP3_stats 0 2 1 (by decide) (by decide) (by decide)
  have hcard_f :
      #{σ : NoncrossingPartition (univ : Finset (Fin 3)) | #σ.1.parts = 2} = 3 := by
    have hmul := card_fin_mul_card_parts_eq 3 1
    simp only [Nat.reduceAdd, show (3 : ℕ).choose 2 = 3 by decide,
      show (3 : ℕ).choose 1 = 3 by decide] at hmul; omega
  have hnot1 : p₁ ∉ ({p₂, p₃} : Finset (NoncrossingPartition (univ : Finset (Fin 3)))) := by
    rw [mem_insert, mem_singleton]; exact not_or.2 ⟨h12, h13⟩
  have hnot2 : p₂ ∉ ({p₃} : Finset (NoncrossingPartition (univ : Finset (Fin 3)))) := by
    rw [mem_singleton]; exact h23
  have heq :
      univ.filter (fun σ : NoncrossingPartition (univ : Finset (Fin 3)) ↦ #σ.1.parts = 2) =
        {p₁, p₂, p₃} :=
    (Finset.eq_of_subset_of_card_le (fun σ hσ ↦ by
      rcases mem_insert.1 hσ with rfl | hσ
      · exact mem_filter.2 ⟨mem_univ _, h1.1⟩
      · rcases mem_insert.1 hσ with rfl | hσ
        · exact mem_filter.2 ⟨mem_univ _, h2.1⟩
        · rw [mem_singleton.1 hσ]; exact mem_filter.2 ⟨mem_univ _, h3.1⟩)
      (by rw [hcard_f, card_insert_of_notMem hnot1, card_insert_of_notMem hnot2,
        card_singleton])).symm
  rw [heq, sum_insert hnot1, sum_insert hnot2, sum_singleton, h1.2, h2.2, h3.2]; rfl

/-- Concrete `Fin 4` verification of `sum_card_parts_filter_card_eq` (`k = 2, t = 2` and
`k = 3, t = 2`). -/
theorem sum_card_parts_filter_card_eq_fin_four :
    (∑ σ : NoncrossingPartition (univ : Finset (Fin 4)) with #σ.1.parts = 2,
        #{A ∈ σ.1.parts | #A = 2} = 4) ∧
      (∑ σ : NoncrossingPartition (univ : Finset (Fin 4)) with #σ.1.parts = 3,
        #{A ∈ σ.1.parts | #A = 2} = 6) := by
  refine ⟨?_, ?_⟩
  · simpa [show (4 : ℕ).choose 1 = 4 by decide] using
      @sum_card_parts_filter_card_eq 4 2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [show (4 : ℕ).choose 2 = 6 by decide] using
      @sum_card_parts_filter_card_eq 4 3 2 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Concrete `Fin 3` and `Fin 4` polynomial evaluation witnesses for
`sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras`. -/
theorem sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras_fin_three_four
    {R : Type*} [CommSemiring R] (c : R) :
    (∑ σ : NoncrossingPartition (univ : Finset (Fin 3)),
        c ^ (#σ.1.parts - 1) * ∑ A ∈ (leftKreweras σ).1.parts, ((#A).choose 2 : R) =
      3 * c + 3 * c ^ 2) ∧
    (∑ σ : NoncrossingPartition (univ : Finset (Fin 4)),
        c ^ (#σ.1.parts - 1) * ∑ A ∈ (leftKreweras σ).1.parts, ((#A).choose 2 : R) =
      6 * c + 16 * c ^ 2 + 6 * c ^ 3) := by
  constructor
  · rw [sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras (by omega) c,
      sum_mul_sum_choose_two_eq (by omega) (fun k ↦ c ^ k), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      show (3 : ℕ).choose 2 = 3 by decide, show (3 : ℕ).choose 3 = 1 by decide,
      show (3 : ℕ).choose 4 = 0 by decide]
    simp; ring
  · rw [sum_pow_card_parts_sub_one_mul_sum_choose_two_leftKreweras (by omega) c,
      sum_mul_sum_choose_two_eq (by omega) (fun k ↦ c ^ k), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), show (4 : ℕ).choose 2 = 6 by decide,
      show (4 : ℕ).choose 3 = 4 by decide, show (4 : ℕ).choose 4 = 1 by decide,
      show (4 : ℕ).choose 5 = 0 by decide]
    simp; ring

end BlockStats

end PaperLib.NoncrossingPartition
