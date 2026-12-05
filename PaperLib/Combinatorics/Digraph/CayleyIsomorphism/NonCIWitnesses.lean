module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Non-CI Counterexamples on `C_8 × C_3`, `C_9 × C_4`, and `Alt(5)`

This module constructs explicit non-CI Cayley graph pairs demonstrating that the CI property is
not preserved under coprime direct products and fails for the alternating group `Alt(5)`:

1. **Coprime direct products of cyclic CI-groups**: explicit involutive switching bijections show
   that `Multiplicative (ZMod 24) ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 3)` and
   `Multiplicative (ZMod 36) ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 4)` are not
   CI-groups, even though each direct factor is a CI-group of coprime order.
2. **Alternating group of degree `5`**: Klein-four double-coset switching
   (`Digraph.cayleyKleinFourSwitchIso`) yields isomorphic symmetric valency-`5` Cayley graphs on
   `alternatingGroup (Fin 5)` whose connection sets cannot be mapped onto each other by any group
   automorphism because one contains two involutions whose product has order `3` while the other
   does not.

## Main declarations

- `Group.not_isCIGroup_multiplicative_zmod_twentyFour`,
  `Group.not_isCIGroup_prod_zmod_eight_three`,
  `Group.not_isCIGroup_multiplicative_zmod_thirtySix`,
  `Group.not_isCIGroup_prod_zmod_nine_four`,
  `Group.not_isCIGroup_alternatingGroup_fin_five`,
  `Group.not_isDCIGroup_alternatingGroup_fin_five`
-/

public section

open scoped Pointwise

namespace Group

section NonCICounterexamples

private lemma mem_ofAdd_image_inv_mul_iff {A : Type*} [AddCommGroup A] (S : Set A)
    (x y : Multiplicative A) :
    x⁻¹ * y ∈ Multiplicative.ofAdd '' S ↔ y.toAdd - x.toAdd ∈ S := by
  have hxy : x⁻¹ * y = Multiplicative.ofAdd (y.toAdd - x.toAdd) :=
    Multiplicative.toAdd.injective (by simp [sub_eq_add_neg, add_comm])
  rw [hxy, Multiplicative.ofAdd.injective.mem_set_image]

private lemma toAdd_mem_of_mem_ofAdd_image {A : Type*} {S : Set A} {x : Multiplicative A}
    (hx : x ∈ Multiplicative.ofAdd '' S) : x.toAdd ∈ S := by
  rcases hx with ⟨a, ha, rfl⟩; simpa using ha

private lemma mulAut_zmod_apply_nat {n : ℕ} (α : MulAut (Multiplicative (ZMod n))) (k : ℕ) :
    (α (Multiplicative.ofAdd (k : ZMod n))).toAdd =
      k • (α (Multiplicative.ofAdd (1 : ZMod n))).toAdd := by
  have h1 : (Multiplicative.ofAdd (k : ZMod n)) = (Multiplicative.ofAdd (1 : ZMod n)) ^ k :=
    Multiplicative.toAdd.injective (by simp)
  rw [h1, map_pow, toAdd_pow]

private def zmod24Switch (x : ZMod 24) : ZMod 24 :=
  x + 12 * (((x.val % 12) / 2) % 2 : ℕ)

private lemma zmod24Switch_invol (x : ZMod 24) : zmod24Switch (zmod24Switch x) = x := by
  revert x; decide

private lemma zmod24Switch_fwd : ∀ x : ZMod 24, ∀ d ∈ ([1, 13, 11, 23, 2, 22] : List (ZMod 24)),
    zmod24Switch (x + d) - zmod24Switch x ∈ ([1, 13, 11, 23, 14, 10] : List (ZMod 24)) := by decide

private lemma zmod24Switch_bwd : ∀ x : ZMod 24, ∀ d ∈ ([1, 13, 11, 23, 14, 10] : List (ZMod 24)),
    zmod24Switch (x + d) - zmod24Switch x ∈ ([1, 13, 11, 23, 2, 22] : List (ZMod 24)) := by decide

/-- The cyclic group `Multiplicative (ZMod 24)` is not a CI-group. -/
theorem not_isCIGroup_multiplicative_zmod_twentyFour :
    ¬ IsCIGroup (Multiplicative (ZMod 24)) := by
  let L₁ : List (ZMod 24) := [1, 13, 11, 23, 2, 22]
  let L₂ : List (ZMod 24) := [1, 13, 11, 23, 14, 10]
  let S₁ : Set (Multiplicative (ZMod 24)) := Multiplicative.ofAdd '' {x | x ∈ L₁}
  let S₂ : Set (Multiplicative (ZMod 24)) := Multiplicative.ofAdd '' {x | x ∈ L₂}
  have hneg₁ : ∀ z : ZMod 24, -z ∈ L₁ ↔ z ∈ L₁ := by decide
  have hneg₂ : ∀ z : ZMod 24, -z ∈ L₂ ↔ z ∈ L₂ := by decide
  have hinv₁ : S₁⁻¹ = S₁ := by
    ext x; rw [Set.mem_inv, ← ofAdd_toAdd x, show (Multiplicative.ofAdd x.toAdd)⁻¹ =
      Multiplicative.ofAdd (-x.toAdd) from Multiplicative.toAdd.injective (by simp)]
    simp [S₁, hneg₁]
  have hinv₂ : S₂⁻¹ = S₂ := by
    ext x; rw [Set.mem_inv, ← ofAdd_toAdd x, show (Multiplicative.ofAdd x.toAdd)⁻¹ =
      Multiplicative.ofAdd (-x.toAdd) from Multiplicative.toAdd.injective (by simp)]
    simp [S₂, hneg₂]
  let φ : (Digraph.cayley (Multiplicative (ZMod 24)) S₁).Iso
      (Digraph.cayley (Multiplicative (ZMod 24)) S₂) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (zmod24Switch x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (zmod24Switch x.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (zmod24Switch_invol x.toAdd)
      right_inv := fun x ↦ Multiplicative.toAdd.injective (zmod24Switch_invol x.toAdd)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, S₁, S₂, mem_ofAdd_image_inv_mul_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by
          have hb := zmod24Switch_bwd (zmod24Switch x.toAdd)
            (zmod24Switch y.toAdd - zmod24Switch x.toAdd) h
          rw [add_sub_cancel, zmod24Switch_invol, zmod24Switch_invol] at hb; exact hb,
          fun h ↦ by
            have hf := zmod24Switch_fwd x.toAdd (y.toAdd - x.toAdd) h
            rw [add_sub_cancel] at hf; exact hf⟩ }
  intro hCI
  obtain ⟨α, hα⟩ := hCI S₁ S₂ hinv₁ hinv₂ ⟨φ⟩
  have hm1 : α (Multiplicative.ofAdd (1 : ZMod 24)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 1, ⟨1, by decide, rfl⟩, rfl⟩
  have hm2 : α (Multiplicative.ofAdd (2 : ZMod 24)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 2, ⟨2, by decide, rfl⟩, rfl⟩
  have hu1 : (α (Multiplicative.ofAdd (1 : ZMod 24))).toAdd ∈ L₂ :=
    toAdd_mem_of_mem_ofAdd_image hm1
  have hu2 : 2 • (α (Multiplicative.ofAdd (1 : ZMod 24))).toAdd ∈ L₂ := by
    have h2 : (α (Multiplicative.ofAdd ((2 : ℕ) : ZMod 24))).toAdd =
        2 • (α (Multiplicative.ofAdd (1 : ZMod 24))).toAdd := mulAut_zmod_apply_nat α 2
    rw [← h2]; exact toAdd_mem_of_mem_ofAdd_image hm2
  have hno : ∀ u : ZMod 24, u ∈ L₂ → 2 • u ∈ L₂ → False := by decide
  exact hno _ hu1 hu2

/-- The direct product `Multiplicative (ZMod 8) × Multiplicative (ZMod 3)` is not a CI-group. -/
theorem not_isCIGroup_prod_zmod_eight_three :
    ¬ IsCIGroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 3)) := by
  let e : Multiplicative (ZMod 24) ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 3) :=
    (AddEquiv.toMultiplicative
      (ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)).toAddEquiv).trans
      (MulEquiv.prodMultiplicative (ZMod 8) (ZMod 3))
  exact fun h ↦ not_isCIGroup_multiplicative_zmod_twentyFour ((MulEquiv.isCIGroup_iff e).mpr h)

private def zmod36Switch (x : ZMod 36) : ZMod 36 :=
  ((x.val % 3 + 15 * (x.val / 3) : ℕ) : ZMod 36)

private lemma zmod36Switch_invol (x : ZMod 36) : zmod36Switch (zmod36Switch x) = x := by
  revert x; decide

private lemma zmod36Switch_fwd_pos : ∀ x : ZMod 36, ∀ d ∈ ([1, 13, 25, 3] : List (ZMod 36)),
    zmod36Switch (x + d) - zmod36Switch x ∈
      ([1, 13, 25, 11, 23, 35, 15, 21] : List (ZMod 36)) := by decide

private lemma zmod36Switch_bwd_pos : ∀ x : ZMod 36, ∀ d ∈ ([1, 13, 25, 15] : List (ZMod 36)),
    zmod36Switch (x + d) - zmod36Switch x ∈
      ([1, 13, 25, 11, 23, 35, 3, 33] : List (ZMod 36)) := by decide

/-- The cyclic group `Multiplicative (ZMod 36)` is not a CI-group. -/
theorem not_isCIGroup_multiplicative_zmod_thirtySix :
    ¬ IsCIGroup (Multiplicative (ZMod 36)) := by
  let L₁ : List (ZMod 36) := [1, 13, 25, 11, 23, 35, 3, 33]
  let L₂ : List (ZMod 36) := [1, 13, 25, 11, 23, 35, 15, 21]
  let S₁ : Set (Multiplicative (ZMod 36)) := Multiplicative.ofAdd '' {x | x ∈ L₁}
  let S₂ : Set (Multiplicative (ZMod 36)) := Multiplicative.ofAdd '' {x | x ∈ L₂}
  have hneg₁ : ∀ z : ZMod 36, -z ∈ L₁ ↔ z ∈ L₁ := by decide
  have hneg₂ : ∀ z : ZMod 36, -z ∈ L₂ ↔ z ∈ L₂ := by decide
  have hinv₁ : S₁⁻¹ = S₁ := by
    ext x; rw [Set.mem_inv, ← ofAdd_toAdd x, show (Multiplicative.ofAdd x.toAdd)⁻¹ =
      Multiplicative.ofAdd (-x.toAdd) from Multiplicative.toAdd.injective (by simp)]
    simp [S₁, hneg₁]
  have hinv₂ : S₂⁻¹ = S₂ := by
    ext x; rw [Set.mem_inv, ← ofAdd_toAdd x, show (Multiplicative.ofAdd x.toAdd)⁻¹ =
      Multiplicative.ofAdd (-x.toAdd) from Multiplicative.toAdd.injective (by simp)]
    simp [S₂, hneg₂]
  have hpos₁ : ∀ d ∈ L₁, d ∈ ([1, 13, 25, 3] : List (ZMod 36)) ∨
      -d ∈ ([1, 13, 25, 3] : List (ZMod 36)) := by decide
  have hpos₂ : ∀ d ∈ L₂, d ∈ ([1, 13, 25, 15] : List (ZMod 36)) ∨
      -d ∈ ([1, 13, 25, 15] : List (ZMod 36)) := by decide
  have hstep (A B : List (ZMod 36)) (hnegB : ∀ z, -z ∈ B ↔ z ∈ B)
      (hp : ∀ x : ZMod 36, ∀ d ∈ A, zmod36Switch (x + d) - zmod36Switch x ∈ B)
      {x y : ZMod 36} (hd : y - x ∈ A ∨ -(y - x) ∈ A) :
      zmod36Switch y - zmod36Switch x ∈ B := by
    rcases hd with h | h
    · simpa using hp x (y - x) h
    · have := hp y (-(y - x)) h
      have hxy : y + -(y - x) = x := by ring
      rw [hxy, ← hnegB, neg_sub] at this; exact this
  let φ : (Digraph.cayley (Multiplicative (ZMod 36)) S₁).Iso
      (Digraph.cayley (Multiplicative (ZMod 36)) S₂) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (zmod36Switch x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (zmod36Switch x.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (zmod36Switch_invol x.toAdd)
      right_inv := fun x ↦ Multiplicative.toAdd.injective (zmod36Switch_invol x.toAdd)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, S₁, S₂, mem_ofAdd_image_inv_mul_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by
          simpa [zmod36Switch_invol] using
            hstep _ L₁ hneg₁ zmod36Switch_bwd_pos (hpos₂ _ h),
          fun h ↦ hstep _ L₂ hneg₂ zmod36Switch_fwd_pos (hpos₁ _ h)⟩ }
  intro hCI
  obtain ⟨α, hα⟩ := hCI S₁ S₂ hinv₁ hinv₂ ⟨φ⟩
  have hm1 : α (Multiplicative.ofAdd (1 : ZMod 36)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 1, ⟨1, by decide, rfl⟩, rfl⟩
  have hm3 : α (Multiplicative.ofAdd (3 : ZMod 36)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 3, ⟨3, by decide, rfl⟩, rfl⟩
  have hu1 : (α (Multiplicative.ofAdd (1 : ZMod 36))).toAdd ∈ L₂ :=
    toAdd_mem_of_mem_ofAdd_image hm1
  have hu3 : 3 • (α (Multiplicative.ofAdd (1 : ZMod 36))).toAdd ∈ L₂ := by
    have h3 : (α (Multiplicative.ofAdd ((3 : ℕ) : ZMod 36))).toAdd =
        3 • (α (Multiplicative.ofAdd (1 : ZMod 36))).toAdd := mulAut_zmod_apply_nat α 3
    rw [← h3]; exact toAdd_mem_of_mem_ofAdd_image hm3
  have hno : ∀ u : ZMod 36, u ∈ L₂ → 3 • u ∈ L₂ → False := by decide
  exact hno _ hu1 hu3

/-- The direct product `Multiplicative (ZMod 9) × Multiplicative (ZMod 4)` is not a CI-group. -/
theorem not_isCIGroup_prod_zmod_nine_four :
    ¬ IsCIGroup (Multiplicative (ZMod 9) × Multiplicative (ZMod 4)) := by
  let e : Multiplicative (ZMod 36) ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 4) :=
    (AddEquiv.toMultiplicative
      (ZMod.chineseRemainder (by decide : Nat.Coprime 9 4)).toAddEquiv).trans
      (MulEquiv.prodMultiplicative (ZMod 9) (ZMod 4))
  exact fun h ↦ not_isCIGroup_multiplicative_zmod_thirtySix ((MulEquiv.isCIGroup_iff e).mpr h)

private def alt5U : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 4 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def alt5T : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def alt5A : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 3 4, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def alt5B : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- The alternating group `alternatingGroup (Fin 5)` is not a CI-group. -/
theorem not_isCIGroup_alternatingGroup_fin_five :
    ¬ IsCIGroup (alternatingGroup (Fin 5)) := by
  have hu_sq : alt5U ^ 2 = 1 := Subtype.ext (by decide)
  have ht_sq : alt5T ^ 2 = 1 := Subtype.ext (by decide)
  have ha_sq : alt5A ^ 2 = 1 := Subtype.ext (by decide)
  have hb_sq : alt5B ^ 2 = 1 := Subtype.ext (by decide)
  have hu_ord : orderOf alt5U = 2 := orderOf_eq_prime hu_sq (by decide)
  have ht_ord : orderOf alt5T = 2 := orderOf_eq_prime ht_sq (by decide)
  have hut_comm : Commute alt5U alt5T := Subtype.ext (by decide)
  have hut_ne : alt5U ≠ alt5T := by decide
  have hu_a_u : alt5U * alt5A * alt5U = alt5B := Subtype.ext (by decide)
  have hu_u : alt5U * alt5U = 1 := by simpa [sq] using hu_sq
  have ha_inv : alt5A⁻¹ = alt5A := (eq_inv_of_mul_eq_one_left (by simpa [sq] using ha_sq)).symm
  have hb_inv : alt5B⁻¹ = alt5B := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hb_sq)).symm
  have hu_inv : alt5U⁻¹ = alt5U := (eq_inv_of_mul_eq_one_left hu_u).symm
  have hua_inv : (alt5U * alt5A)⁻¹ = alt5A * alt5U := by rw [mul_inv_rev, ha_inv, hu_inv]
  have hau_inv : (alt5A * alt5U)⁻¹ = alt5U * alt5A := by rw [← hua_inv, inv_inv]
  let D : Set (alternatingGroup (Fin 5)) := {alt5A, alt5U * alt5A, alt5A * alt5U, alt5B}
  have hD_inv : D⁻¹ = D := by
    ext x; rw [Set.mem_inv]; simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (h | h | h | h)
      · exact .inl ((inv_eq_iff_eq_inv.mp h).trans ha_inv)
      · exact .inr (.inr (.inl ((inv_eq_iff_eq_inv.mp h).trans hua_inv)))
      · exact .inr (.inl ((inv_eq_iff_eq_inv.mp h).trans hau_inv))
      · exact .inr (.inr (.inr ((inv_eq_iff_eq_inv.mp h).trans hb_inv)))
    · rintro (rfl | rfl | rfl | rfl) <;> simp [ha_inv, hb_inv, hua_inv, hau_inv]
  let fix2 : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := {g | g.1 2 = 2}, one_mem' := rfl
      mul_mem' := fun {x y} hx hy ↦ by change x.1 (y.1 2) = 2; rw [hy, hx]
      inv_mem' := fun {x} hx ↦ x.1.symm_apply_eq.mpr hx.symm }
  have hV_le : Subgroup.closure ({alt5U, alt5T} : Set (alternatingGroup (Fin 5))) ≤ fix2 := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact (by decide : alt5U.1 2 = 2)
    · exact (by decide : alt5T.1 2 = 2)
  have hdisj : Disjoint D (Subgroup.closure ({alt5U, alt5T} : Set (alternatingGroup (Fin 5))) :
      Set _) := by
    rw [Set.disjoint_left]
    rintro d (rfl | rfl | rfl | rfl) hd
    · exact absurd (hV_le hd) (by decide : alt5A.1 2 ≠ 2)
    · exact absurd (hV_le hd) (by decide : (alt5U * alt5A).1 2 ≠ 2)
    · exact absurd (hV_le hd) (by decide : (alt5A * alt5U).1 2 ≠ 2)
    · exact absurd (hV_le hd) (by decide : alt5B.1 2 ≠ 2)
  have hleft : ∀ d ∈ D, alt5U * d ∈ D := by
    rintro d (rfl | rfl | rfl | rfl)
    · simp [D]
    · exact .inl (by rw [← mul_assoc, hu_u, one_mul])
    · exact .inr (.inr (.inr (by rw [← mul_assoc, hu_a_u]; rfl)))
    · exact .inr (.inr (.inl (by rw [← hu_a_u, ← mul_assoc, ← mul_assoc, hu_u, one_mul])))
  have hright : ∀ d ∈ D, d * alt5U ∈ D := by
    rintro d (rfl | rfl | rfl | rfl)
    · simp [D]
    · exact .inr (.inr (.inr (by rw [hu_a_u]; rfl)))
    · exact .inl (by rw [mul_assoc, hu_u, mul_one])
    · exact .inr (.inl (by rw [← hu_a_u, mul_assoc, hu_u, mul_one]))
  let S₁ : Set (alternatingGroup (Fin 5)) := D ∪ {alt5T}
  let S₂ : Set (alternatingGroup (Fin 5)) := D ∪ {alt5U * alt5T}
  have hinv₁ : S₁⁻¹ = S₁ := by
    have ht_inv : alt5T⁻¹ = alt5T := (eq_inv_of_mul_eq_one_left (by simpa [sq] using ht_sq)).symm
    ext x; rw [Set.mem_inv]; simp only [S₁, Set.mem_union, Set.mem_singleton_iff]
    rw [← Set.mem_inv, hD_inv]
    exact or_congr_right ⟨fun h ↦ (inv_eq_iff_eq_inv.mp h).trans ht_inv,
      fun h ↦ by simp [h, ht_inv]⟩
  have hinv₂ : S₂⁻¹ = S₂ := by
    have hut_sq : (alt5U * alt5T) ^ 2 = 1 := by rw [hut_comm.mul_pow, hu_sq, ht_sq, mul_one]
    have hut_inv : (alt5U * alt5T)⁻¹ = alt5U * alt5T :=
      (eq_inv_of_mul_eq_one_left (by simpa [sq] using hut_sq)).symm
    ext x; rw [Set.mem_inv]; simp only [S₂, Set.mem_union, Set.mem_singleton_iff]
    rw [← Set.mem_inv, hD_inv]
    exact or_congr_right ⟨fun h ↦ (inv_eq_iff_eq_inv.mp h).trans hut_inv,
      fun h ↦ by simp [h, hut_inv]⟩
  intro hCI
  obtain ⟨α, hα⟩ := hCI S₁ S₂ hinv₁ hinv₂
    ⟨Digraph.cayleyKleinFourSwitchIso hu_ord ht_ord hut_comm hut_ne hdisj hleft hright⟩
  have ha_mem : α alt5A ∈ S₂ := by rw [← hα]; exact ⟨alt5A, .inl (by simp [D]), rfl⟩
  have ht_mem : α alt5T ∈ S₂ := by rw [← hα]; exact ⟨alt5T, .inr rfl, rfl⟩
  have hat_ne : α alt5A ≠ α alt5T := fun h ↦ absurd (α.injective h) (by decide)
  have hαa_sq : (α alt5A) ^ 2 = 1 := by rw [← map_pow, ha_sq, map_one]
  have hαt_sq : (α alt5T) ^ 2 = 1 := by rw [← map_pow, ht_sq, map_one]
  have hat3 : (α alt5A * α alt5T) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, show (alt5A * alt5T) ^ 3 = 1 from Subtype.ext (by decide), map_one]
  have honly : ∀ x ∈ S₂, x ^ 2 = 1 → x = alt5A ∨ x = alt5B ∨ x = alt5U * alt5T := by
    rintro x ((rfl | rfl | rfl | rfl) | rfl) hx2
    · exact .inl rfl
    · exact absurd hx2 (by decide)
    · exact absurd hx2 (by decide)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  rcases honly _ ha_mem hαa_sq with h1 | h1 | h1 <;>
    rcases honly _ ht_mem hαt_sq with h2 | h2 | h2 <;>
    rw [h1, h2] at hat_ne hat3
  · exact hat_ne rfl
  · exact absurd hat3 (by decide)
  · exact absurd hat3 (by decide)
  · exact absurd hat3 (by decide)
  · exact hat_ne rfl
  · exact absurd hat3 (by decide)
  · exact absurd hat3 (by decide)
  · exact absurd hat3 (by decide)
  · exact hat_ne rfl

/-- The alternating group `alternatingGroup (Fin 5)` is not a DCI-group. -/
theorem not_isDCIGroup_alternatingGroup_fin_five :
    ¬ IsDCIGroup (alternatingGroup (Fin 5)) := fun h ↦
  not_isCIGroup_alternatingGroup_fin_five h.isCIGroup

end NonCICounterexamples

end Group
