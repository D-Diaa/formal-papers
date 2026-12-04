module

public import PaperLib.Combinatorics.BlockDesign.QuadrupleTripling
public import PaperLib.Combinatorics.BlockDesign.QuadrupleSubFour

/-!
# Lenz's Inductive Existence Theorem for Steiner Quadruple Systems

Self-contained inductive proof of the Hanani (1960) / Lenz (1985) existence theorem for Steiner
quadruple systems `S(3, 4, v)` (`PaperLib.BlockDesign.IsSteinerQuadruple`) for all `v ≥ 4` with
`v % 6 = 2 ∨ v % 6 = 4`, proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **General `(v, u) ↦ 3 * v - 2 * u` Existence Transfer
   (`Finset.exists_isSteinerQuadruple_three_mul_sub_two_mul`)**:
   transports `Finset.isSteinerQuadruple_sqsGeneralTriplingBlocks` to `Fin` ground sets for
   arbitrary `u = 2 * (h₀ + 1)` and `v - u = 2 * (3 * k + h₀ + 1)` (covering `3 * v - 4` for
   `u = 2`, `3 * v - 8` for `u = 4`, and `3 * v - 16` for `u = 8`).
2. **`8`-Point Subdesign Creation at `v = 12 * t + 14 ↦ 36 * t + 34`
   (`Finset.exists_isSteinerQuadruple_sub_eight_with_eight_carrier`)**:
   aligns a second block `β₁ = {u₀, u₁, a₀, b₀}` intersecting a `4`-point carrier `U` in `{u₀, u₁}`
   with `{(0, 0), (0, 1)}` under unit coset shift `sh = 1` and `Finset.oddResidualFactorPack`,
   embedding an explicit `14`-block `SQS(8)` on `{u₀, u₁} ∪ ({(0, 0), (0, 1)} × ZMod 3)`.
3. **Complete Strong Induction with Subdesign Invariant
   (`Finset.exists_isSteinerQuadruple_with_subdesign_of_mod_six`)**:
   proves simultaneously for all `v ≥ 4` with `v % 6 = 2 ∨ v % 6 = 4` that `Fin v` admits an
   `SQS(v)` and, whenever `((v % 12 = 4 ∨ v % 12 = 8) ∧ 8 ≤ v) ∨ (v % 12 = 10 ∧ 22 ≤ v)`, an
   `8`-element subdesign carrier `U₈`.

## Main declarations

- `Finset.exists_isSteinerQuadruple_three_mul_sub_two_mul`: `(v, u) ↦ 3 * v - 2 * u` on `Fin`.
- `Finset.exists_isSteinerQuadruple_sub_eight_with_eight_carrier`: `12 * t + 14 ↦ 36 * t + 34`
  creating an `8`-element subdesign carrier.
- `Finset.exists_isSteinerQuadruple_with_subdesign_of_mod_six`: complete strong-induction theorem
  for all `v ≥ 4` with `v % 6 = 2 ∨ v % 6 = 4`.
-/

@[expose] public section

namespace Finset

open PaperLib.BlockDesign

/-! ### Section 1: General `(v, u) ↦ 3 * v - 2 * u` Existence Transfer on `Fin` -/

section SubdesignTransfers

private def subtypeSumEquiv {α : Type*} [DecidableEq α] (U : Finset α) :
    α ≃ {x : α // x ∈ U} ⊕ {x : α // x ∉ U} where
  toFun x := if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  invFun
    | Sum.inl u => u.1
    | Sum.inr w => w.1
  left_inv x := by by_cases hx : x ∈ U <;> simp [hx]
  right_inv
    | Sum.inl u => by simp [u.2]
    | Sum.inr w => by simp [w.2]

/-- **General Existence Transfer `(v, u) ↦ 3 * v - 2 * u`**: if `u = 2 * (h₀ + 1)`,
`v = u + 2 * (3 * k + h₀ + 1)`, and `Fin v` admits an `SQS(v)` `B` with a `u`-element subdesign
carrier `U`, then `Fin (u + 6 * (3 * k + h₀ + 1))` admits an `SQS(u + 6 * (3 * k + h₀ + 1))`. -/
theorem exists_isSteinerQuadruple_three_mul_sub_two_mul {h₀ k v n : ℕ}
    (hv : v = 2 * (h₀ + 1) + 2 * (3 * k + h₀ + 1))
    (hn : n = 2 * (h₀ + 1) + 6 * (3 * k + h₀ + 1))
    {B : Finset (Finset (Fin v))} (hB : IsSteinerQuadruple v B)
    {U : Finset (Fin v)} (hU_card : #U = 2 * (h₀ + 1)) (hU : IsSQSSubdesignCarrier B U) :
    ∃ B' : Finset (Finset (Fin n)), IsSteinerQuadruple n B' := by
  subst hv hn
  let u := 2 * (h₀ + 1)
  let M := 3 * k + h₀
  let v₀ := u + 2 * (M + 1)
  have hUc_card : #(univ \ U) = 2 * (M + 1) := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
    omega
  let eU : {x : Fin v₀ // x ∈ U} ≃ Fin u :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hU_card, Fintype.card_fin])
  let eW : {x : Fin v₀ // x ∉ U} ≃ ZMod (M + 1) × ZMod 2 :=
    Fintype.equivOfCardEq (by
      have hc : Fintype.card {x : Fin v₀ // x ∉ U} = #(univ \ U) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
      rw [hc, hUc_card, Fintype.card_prod, ZMod.card, ZMod.card]
      ring)
  let e_in : Fin v₀ ≃ Fin u ⊕ (ZMod (M + 1) × ZMod 2) :=
    (subtypeSumEquiv U).trans (Equiv.sumCongr eU eW)
  have hmap_U : U.map e_in.toEmbedding = (univ : Finset (Fin u)).map Function.Embedding.inl := by
    ext q
    simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨x, hxU, rfl⟩
      exact ⟨eU ⟨x, hxU⟩, mem_univ _, by simp [e_in, subtypeSumEquiv, hxU]⟩
    · rintro ⟨a, _, rfl⟩
      let x := eU.symm a
      exact ⟨x.1, x.2, by simp [e_in, subtypeSumEquiv, x.2, x]⟩
  let B₀ := B.map (Finset.mapEmbedding e_in.toEmbedding).toEmbedding
  have hB₀ : IsSteinerQuadruple v₀ B₀ := isSteinerQuadruple_map e_in hB
  have hU₀ : IsSQSSubdesignCarrier B₀ ((univ : Finset (Fin u)).map Function.Embedding.inl) := by
    rw [← hmap_U]
    exact e_in.isSQSSubdesignCarrier_map_iff.mpr hU
  let remCosets : Finset (ZMod (M + 1) × ZMod 2) := univ \ sqsUsedCosets M k 0
  have hrem_card : #remCosets = u := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
      card_sqsUsedCosets_eq (by dsimp only [M]; omega)]
    dsimp only [M, u]
    omega
  let eCos : Fin u ≃ {cs : ZMod (M + 1) × ZMod 2 // cs ∈ remCosets} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hrem_card])
  let cosetMap : Fin u → ZMod (M + 1) × ZMod 2 := fun a ↦ (eCos a).1
  have hsurj : ∀ cs : ZMod (M + 1) × ZMod 2, cs ∉ sqsUsedCosets M k 0 → ∃ a, cosetMap a = cs := by
    intro cs hnot
    have hmem : cs ∈ remCosets := mem_sdiff.mpr ⟨mem_univ cs, hnot⟩
    exact ⟨eCos.symm ⟨cs, hmem⟩, by simp [cosetMap]⟩
  let pack := anyResidualFactorPack M k (by dsimp only [M]; omega)
  have hmain := isSteinerQuadruple_sqsGeneralTriplingBlocks (sh := 0) hB₀ hU₀ hsurj pack
  exact (exists_isSteinerQuadruple_iff_fin (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ZMod.card, ZMod.card]
    ring)).mp ⟨_, hmain⟩

/-! ### Section 2: `12 * t + 14 ↦ 36 * t + 34` Tripling Creating an `8`-Point Subdesign Carrier -/

private def sub8Quads : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7),
   (0, 2, 4, 6), (0, 2, 5, 7), (0, 3, 4, 7), (0, 3, 5, 6),
   (1, 2, 4, 7), (1, 2, 5, 6), (1, 3, 4, 6), (1, 3, 5, 7),
   (2, 3, 4, 5), (4, 5, 6, 7), (6, 7, 2, 3)]

private def sub8QuadSet (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Finset (Fin 8) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private def sub8ModelBlocks : Finset (Finset (Fin 8)) :=
  (sub8Quads.map sub8QuadSet).toFinset

private lemma isSteinerQuadruple_sub8ModelBlocks : IsSteinerQuadruple 8 sub8ModelBlocks := by
  refine isSteinerQuadruple_of_card_le_and_exists_block (Fintype.card_fin 8) ?_ ?_ ?_
  · have hall : sub8Quads.all (fun q ↦
        (q.1 != q.2.1) && (q.1 != q.2.2.1) && (q.1 != q.2.2.2) &&
        (q.2.1 != q.2.2.1) && (q.2.1 != q.2.2.2) && (q.2.2.1 != q.2.2.2)) = true := by decide
    intro β hβ
    rw [sub8ModelBlocks, List.mem_toFinset, List.mem_map] at hβ
    rcases hβ with ⟨q, hq, rfl⟩
    have hq_ok := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true, bne_iff_ne] at hq_ok
    rcases hq_ok with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    rw [sub8QuadSet, card_insert_of_notMem, card_insert_of_notMem, card_pair h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  · have hle : #sub8ModelBlocks ≤ sub8Quads.length :=
      (List.toFinset_card_le _).trans (by simp)
    have hlen : sub8Quads.length = 14 := by decide
    omega
  · have hcov : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
        ∃ q ∈ sub8Quads, x ∈ sub8QuadSet q ∧ y ∈ sub8QuadSet q ∧ z ∈ sub8QuadSet q := by
      intro x
      fin_cases x <;> decide
    intro x y z hxy hxz hyz
    obtain ⟨q, hq, hx, hy, hz⟩ := hcov x y z hxy hxz hyz
    exact ⟨sub8QuadSet q, List.mem_toFinset.mpr (List.mem_map_of_mem hq), hx, hy, hz⟩

private def sub8TargetEmb (M : ℕ) :
    Fin 8 ↪ Fin 4 ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3) where
  toFun a :=
    match a.1 with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr ((0, 0), 0)
    | 3 => Sum.inr ((0, 1), 0)
    | 4 => Sum.inr ((0, 0), 1)
    | 5 => Sum.inr ((0, 1), 1)
    | 6 => Sum.inr ((0, 0), 2)
    | _ => Sum.inr ((0, 1), 2)
  inj' a b hab := by
    have hz2 : (0 : ZMod 2) ≠ 1 ∧ (1 : ZMod 2) ≠ 0 := by decide
    have hz3 : (0 : ZMod 3) ≠ 1 ∧ (1 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) ≠ 2 ∧
        (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 1 := by decide
    fin_cases a <;> fin_cases b <;>
      simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]

private lemma exists_second_block_on_pair (t : ℕ)
    {B : Finset (Finset (Fin (12 * t + 14)))} (hB : IsSteinerQuadruple (12 * t + 14) B) :
    ∃ (U β₁ : Finset (Fin (12 * t + 14))) (u₀ u₁ a₀ b₀ : Fin (12 * t + 14)),
      U ∈ B ∧ β₁ ∈ B ∧ u₀ ∈ U ∧ u₁ ∈ U ∧ u₀ ≠ u₁ ∧ a₀ ∉ U ∧ b₀ ∉ U ∧ a₀ ≠ b₀ ∧
        β₁ = {u₀, u₁, a₀, b₀} := by
  obtain ⟨U, hUB⟩ := hB.nonempty_of_three_le (by omega)
  have hU4 : #U = 4 := hB.card_block hUB
  let fU := U.orderEmbOfFin hU4
  let u₀ := fU 0
  let u₁ := fU 1
  have hu01 : u₀ ≠ u₁ := fU.injective.ne (by decide)
  have hu0U : u₀ ∈ U := orderEmbOfFin_mem U hU4 0
  have hu1U : u₁ ∈ U := orderEmbOfFin_mem U hU4 1
  have hpair_pos : 0 < #((B.filter ({u₀, u₁} ⊆ ·)).erase U) := by
    have hU_in : U ∈ B.filter ({u₀, u₁} ⊆ ·) := by
      rw [mem_filter, insert_subset_iff, singleton_subset_iff]
      exact ⟨hUB, hu0U, hu1U⟩
    rw [card_erase_of_mem hU_in, hB.card_filter_pair_eq hu01]
    omega
  obtain ⟨β₁, hβ₁_er⟩ := card_pos.mp hpair_pos
  rw [mem_erase, mem_filter, insert_subset_iff, singleton_subset_iff] at hβ₁_er
  obtain ⟨hβ₁_ne_U, hβ₁B, hu0β₁, hu1β₁⟩ := hβ₁_er
  have hinter_eq : β₁ ∩ U = {u₀, u₁} := by
    refine (eq_of_subset_of_card_le (by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨hu0β₁, hu0U⟩, mem_inter.mpr ⟨hu1β₁, hu1U⟩⟩) ?_).symm
    by_contra hgt
    have hge3 : 3 ≤ #(β₁ ∩ U) := by rw [card_pair hu01] at hgt; omega
    obtain ⟨T, hT_sub, hT3⟩ := exists_subset_card_eq hge3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT3
    have hx := mem_inter.mp (hT_sub (mem_insert_self x _))
    have hy := mem_inter.mp (hT_sub (mem_insert_of_mem (mem_insert_self y _)))
    have hz := mem_inter.mp (hT_sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))
    exact hβ₁_ne_U (hB.eq_of_mem_of_mem hβ₁B hUB hxy hxz hyz hx.1 hy.1 hz.1 hx.2 hy.2 hz.2)
  have hdiff2 : #(β₁ \ U) = 2 := by
    have hadd := card_sdiff_add_card_inter β₁ U
    rw [hinter_eq, card_pair hu01, hB.card_block hβ₁B] at hadd
    omega
  obtain ⟨a₀, b₀, hab₀, hdiff_eq⟩ := card_eq_two.mp hdiff2
  have ha₀_mem := mem_sdiff.mp (hdiff_eq ▸ mem_insert_self a₀ {b₀})
  have hb₀_mem := mem_sdiff.mp (hdiff_eq ▸ mem_insert_of_mem (mem_singleton_self b₀))
  refine ⟨U, β₁, u₀, u₁, a₀, b₀, hUB, hβ₁B, hu0U, hu1U, hu01, ha₀_mem.2, hb₀_mem.2, hab₀, ?_⟩
  ext x
  by_cases hxU : x ∈ U
  · have hiff : x ∈ β₁ ↔ x ∈ β₁ ∩ U := ⟨fun h ↦ mem_inter.mpr ⟨h, hxU⟩, fun h ↦ (mem_inter.mp h).1⟩
    rw [hiff, hinter_eq]
    simp only [mem_insert, mem_singleton]
    exact ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl), fun h ↦ by
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxU ha₀_mem.2
      · exact absurd hxU hb₀_mem.2⟩
  · have hiff : x ∈ β₁ ↔ x ∈ β₁ \ U := ⟨fun h ↦ mem_sdiff.mpr ⟨h, hxU⟩, fun h ↦ (mem_sdiff.mp h).1⟩
    rw [hiff, hdiff_eq]
    simp only [mem_insert, mem_singleton]
    exact ⟨fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr), fun h ↦ by
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd hu0U hxU
      · exact absurd hu1U hxU
      · exact Or.inl rfl
      · exact Or.inr rfl⟩

private lemma exists_sub8_input_equiv {t M : ℕ} (hM : M = 6 * t + 4)
    {U : Finset (Fin (12 * t + 14))} (hU4 : #U = 4)
    {u₀ u₁ a₀ b₀ : Fin (12 * t + 14)}
    (hu0U : u₀ ∈ U) (hu1U : u₁ ∈ U) (hu01 : u₀ ≠ u₁)
    (ha₀U : a₀ ∉ U) (hb₀U : b₀ ∉ U) (hab₀ : a₀ ≠ b₀) :
    ∃ e_in : Fin (12 * t + 14) ≃ Fin 4 ⊕ (ZMod (M + 1) × ZMod 2),
      e_in u₀ = Sum.inl 0 ∧ e_in u₁ = Sum.inl 1 ∧
        e_in a₀ = Sum.inr (0, 0) ∧ e_in b₀ = Sum.inr (0, 1) ∧
        U.map e_in.toEmbedding = (univ : Finset (Fin 4)).map Function.Embedding.inl := by
  have hU_rest2 : #(U \ {u₀, u₁}) = 2 := by
    have hsub : ({u₀, u₁} : Finset _) ⊆ U := by
      rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hu0U, hu1U⟩
    rw [card_sdiff_of_subset hsub, hU4, card_pair hu01]
  obtain ⟨u₂, u₃, hu23, hU_rest_eq⟩ := card_eq_two.mp hU_rest2
  have hu2_mem := mem_sdiff.mp (hU_rest_eq ▸ mem_insert_self u₂ {u₃})
  have hu3_mem := mem_sdiff.mp (hU_rest_eq ▸ mem_insert_of_mem (mem_singleton_self u₃))
  let toU : Fin 4 → {x : Fin (12 * t + 14) // x ∈ U}
    | 0 => ⟨u₀, hu0U⟩
    | 1 => ⟨u₁, hu1U⟩
    | 2 => ⟨u₂, hu2_mem.1⟩
    | 3 => ⟨u₃, hu3_mem.1⟩
  have htoU_bij : Function.Bijective toU := by
    refine (Fintype.bijective_iff_surjective_and_card toU).mpr
      ⟨?_, by rw [Fintype.card_coe, hU4]; rfl⟩
    rintro ⟨x, hxU⟩
    by_cases hx0 : x = u₀
    · exact ⟨0, Subtype.ext hx0.symm⟩
    · by_cases hx1 : x = u₁
      · exact ⟨1, Subtype.ext hx1.symm⟩
      · have hx_rest : x ∈ U \ {u₀, u₁} := by simp [hxU, hx0, hx1]
        rw [hU_rest_eq, mem_insert, mem_singleton] at hx_rest
        rcases hx_rest with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  let eU_symm := Equiv.ofBijective toU htoU_bij
  let W_rest : Finset (Fin (12 * t + 14)) := (univ \ U) \ {a₀, b₀}
  let Z_rest : Finset (ZMod (M + 1) × ZMod 2) := univ \ {(0, 0), (0, 1)}
  have hW_rest_card : #W_rest = #Z_rest := by
    have hsub_ab : ({a₀, b₀} : Finset _) ⊆ univ \ U := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_sdiff.mpr ⟨mem_univ _, ha₀U⟩, mem_sdiff.mpr ⟨mem_univ _, hb₀U⟩⟩
    rw [card_sdiff_of_subset hsub_ab, card_sdiff_of_subset (subset_univ U),
      card_sdiff_of_subset (subset_univ _), card_pair hab₀,
      card_pair (by simp [(by decide : (0 : ZMod 2) ≠ 1)]), card_univ, Fintype.card_fin, hU4,
      card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  let eRest : {x : Fin (12 * t + 14) // x ∈ W_rest} ≃ {p : ZMod (M + 1) × ZMod 2 // p ∈ Z_rest} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hW_rest_card])
  let eW_to : {x : Fin (12 * t + 14) // x ∉ U} → ZMod (M + 1) × ZMod 2 := fun x ↦
    if hx0 : x.1 = a₀ then (0, 0)
    else if hx1 : x.1 = b₀ then (0, 1)
    else (eRest ⟨x.1, by simp [W_rest, x.2, hx0, hx1]⟩).1
  have heW_bij : Function.Bijective eW_to := by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    refine (Fintype.bijective_iff_injective_and_card eW_to).mpr ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only [eW_to] at hxy
      by_cases hx0 : x.1 = a₀ <;> by_cases hy0 : y.1 = a₀ <;>
        simp only [hx0, hy0, ↓reduceDIte] at hxy
      · exact Subtype.ext (hx0.trans hy0.symm)
      · by_cases hy1 : y.1 = b₀
        · simp only [hy1, ↓reduceDIte] at hxy
          exact absurd (congrArg Prod.snd hxy) h01
        · simp only [hy1, ↓reduceDIte] at hxy
          exfalso
          have hm := (eRest ⟨y.1, by simp [W_rest, y.2, hy0, hy1]⟩).2
          rw [← hxy] at hm; simp [Z_rest] at hm
      · by_cases hx1 : x.1 = b₀
        · simp only [hx1, ↓reduceDIte] at hxy
          exact absurd (congrArg Prod.snd hxy).symm h01
        · simp only [hx1, ↓reduceDIte] at hxy
          exfalso
          have hm := (eRest ⟨x.1, by simp [W_rest, x.2, hx0, hx1]⟩).2
          rw [hxy] at hm; simp [Z_rest] at hm
      · by_cases hx1 : x.1 = b₀ <;> by_cases hy1 : y.1 = b₀ <;>
          simp only [hx1, hy1, ↓reduceDIte] at hxy
        · exact Subtype.ext (hx1.trans hy1.symm)
        · exfalso
          have hm := (eRest ⟨y.1, by simp [W_rest, y.2, hy0, hy1]⟩).2
          rw [← hxy] at hm; simp [Z_rest] at hm
        · exfalso
          have hm := (eRest ⟨x.1, by simp [W_rest, x.2, hx0, hx1]⟩).2
          rw [hxy] at hm; simp [Z_rest] at hm
        · injection eRest.injective (Subtype.ext hxy) with hval
          exact Subtype.ext hval
    · have hc : Fintype.card {x : Fin (12 * t + 14) // x ∉ U} = #(univ \ U) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
      rw [hc, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU4,
        Fintype.card_prod, ZMod.card, ZMod.card]
      omega
  let e_in : Fin (12 * t + 14) ≃ Fin 4 ⊕ (ZMod (M + 1) × ZMod 2) :=
    (subtypeSumEquiv U).trans
      (Equiv.sumCongr eU_symm.symm (Equiv.ofBijective eW_to heW_bij))
  refine ⟨e_in, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e_in, Equiv.trans_apply, subtypeSumEquiv, Equiv.coe_fn_mk, hu0U, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact congrArg Sum.inl (eU_symm.injective (by simp [eU_symm, toU]))
  · simp only [e_in, Equiv.trans_apply, subtypeSumEquiv, Equiv.coe_fn_mk, hu1U, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact congrArg Sum.inl (eU_symm.injective (by simp [eU_symm, toU]))
  · simp [e_in, subtypeSumEquiv, ha₀U, eW_to]
  · simp [e_in, subtypeSumEquiv, hb₀U, eW_to, hab₀.symm]
  · ext q
    simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.inl_apply]
    exact ⟨fun ⟨x, hxU, hq⟩ ↦ ⟨eU_symm.symm ⟨x, hxU⟩, mem_univ _,
        by simpa [e_in, subtypeSumEquiv, hxU] using hq⟩,
      fun ⟨r, _, hq⟩ ↦ ⟨(eU_symm r).1, (eU_symm r).2,
        by simpa [e_in, subtypeSumEquiv, (eU_symm r).2] using hq⟩⟩

private lemma exists_odd_pack_with_zero_vert {M k s : ℕ} (hMs : M = 2 * s) (h2k : 2 * k ≤ M) :
    ∃ pack : ResidualFactorPack M k,
      ∃ F₀ ∈ pack.factors,
        ({((0 : ZMod (M + 1)), (0 : ZMod 2)), (0, 1)} : Finset (ZMod (M + 1) × ZMod 2)) ∈ F₀ := by
  subst hMs
  exact ⟨oddResidualFactorPack h2k, oddSymOneFactor s 0,
    oddSymOneFactor_zero_mem_oddResidualFactorPack h2k, zero_vert_mem_oddSymOneFactor s⟩

private lemma sub8ModelBlocks_map_mem {M k : ℕ}
    {B₀ : Finset (Finset (Fin 4 ⊕ (ZMod (M + 1) × ZMod 2)))}
    (hβ₁ : ({Sum.inl 0, Sum.inl 1, Sum.inr (0, 0), Sum.inr (0, 1)} :
      Finset (Fin 4 ⊕ (ZMod (M + 1) × ZMod 2))) ∈ B₀)
    {cosetMap : Fin 4 → ZMod (M + 1) × ZMod 2}
    (hcos0 : cosetMap 0 = (0, 0)) (hcos1 : cosetMap 1 = (0, 1))
    {pack : ResidualFactorPack M k}
    {F₀ : Finset (Finset (ZMod (M + 1) × ZMod 2))} (hF₀ : F₀ ∈ pack.factors)
    (he₀ : ({((0 : ZMod (M + 1)), (0 : ZMod 2)), (0, 1)} : Finset (ZMod (M + 1) × ZMod 2)) ∈ F₀)
    {β_m : Finset (Fin 8)} (hβ_m : β_m ∈ sub8ModelBlocks) :
    β_m.map (sub8TargetEmb M) ∈ sqsGeneralTriplingBlocks 1 B₀ cosetMap pack := by
  have hz0 : (0 : ZMod (M + 1)) - 0 - 0 = 0 := by ring
  have h2_000 : (0 : ZMod 2) - 0 - 0 = 0 := by decide
  have h2_001 : (0 : ZMod 2) - 0 - 1 = 1 := by decide
  have h2_010 : (0 : ZMod 2) - 1 - 0 = 1 := by decide
  have h2_011 : (0 : ZMod 2) - 1 - 1 = 0 := by decide
  have h2_100 : (1 : ZMod 2) - 0 - 0 = 1 := by decide
  have h2_101 : (1 : ZMod 2) - 0 - 1 = 0 := by decide
  have h2_110 : (1 : ZMod 2) - 1 - 0 = 0 := by decide
  have h2_111 : (1 : ZMod 2) - 1 - 1 = 1 := by decide
  have h3_21 : (2 + 1 : ZMod 3) = 0 := by decide
  have of_quad_eq : ∀ (q : Fin 8 × Fin 8 × Fin 8 × Fin 8)
      {γ : Finset (Fin 4 ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))},
      γ ∈ sqsGeneralTriplingBlocks 1 B₀ cosetMap pack →
      γ = {sub8TargetEmb M q.1, sub8TargetEmb M q.2.1,
           sub8TargetEmb M q.2.2.1, sub8TargetEmb M q.2.2.2} →
      (sub8QuadSet q).map (sub8TargetEmb M) ∈ sqsGeneralTriplingBlocks 1 B₀ cosetMap pack := by
    intro q γ hγ hγ_eq
    have hmap : (sub8QuadSet q).map (sub8TargetEmb M) = γ := by
      rw [hγ_eq]
      ext x
      simp [sub8QuadSet]
    rwa [hmap]
  rw [sub8ModelBlocks, List.mem_toFinset, List.mem_map] at hβ_m
  rcases hβ_m with ⟨q, hq, rfl⟩
  simp only [sub8Quads, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_quad_eq _ (level_mem_sqsGeneralTriplingBlocks 0 hβ₁)
      (by simp only [map_insert, map_singleton]; rfl)
  · exact of_quad_eq _ (level_mem_sqsGeneralTriplingBlocks 1 hβ₁)
      (by simp only [map_insert, map_singleton]; rfl)
  · exact of_quad_eq _ (level_mem_sqsGeneralTriplingBlocks 2 hβ₁)
      (by simp only [map_insert, map_singleton]; rfl)
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 0 (0, 0) (0, 0)
    rw [hcos0] at hm; dsimp only at hm; rw [hz0, h2_000] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 0 (0, 0) (0, 1)
    rw [hcos0] at hm; dsimp only at hm; rw [hz0, h2_001] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 0 (0, 1) (0, 0)
    rw [hcos0] at hm; dsimp only at hm; rw [hz0, h2_010] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 0 (0, 1) (0, 1)
    rw [hcos0] at hm; dsimp only at hm; rw [hz0, h2_011] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 1 (0, 0) (0, 0)
    rw [hcos1] at hm; dsimp only at hm; rw [hz0, h2_100] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 1 (0, 0) (0, 1)
    rw [hcos1] at hm; dsimp only at hm; rw [hz0, h2_101] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 1 (0, 1) (0, 0)
    rw [hcos1] at hm; dsimp only at hm; rw [hz0, h2_110] at hm
    exact of_quad_eq _ hm rfl
  · have hm := fam2_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      (pack := pack) 1 (0, 1) (0, 1)
    rw [hcos1] at hm; dsimp only at hm; rw [hz0, h2_111] at hm
    exact of_quad_eq _ hm rfl
  · exact of_quad_eq _ (fam4_mem_sqsGeneralTriplingBlocks 0 hF₀ he₀ he₀)
      (by simp only [image_insert, image_singleton, insert_union, singleton_union, zero_add]; rfl)
  · have hm := fam4_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      1 hF₀ he₀ he₀
    rw [(by decide : (1 + 1 : ZMod 3) = 2)] at hm
    exact of_quad_eq _ hm
      (by simp only [image_insert, image_singleton, insert_union, singleton_union]; rfl)
  · have hm := fam4_mem_sqsGeneralTriplingBlocks (sh := 1) (B₀ := B₀) (cosetMap := cosetMap)
      2 hF₀ he₀ he₀
    rw [h3_21] at hm
    exact of_quad_eq _ hm
      (by simp only [image_insert, image_singleton, insert_union, singleton_union]; rfl)

/-- **`v = 12t + 14 ↦ 36t + 34` Tripling Creating an `8`-Point Subdesign Carrier**:
given any `SQS(12 * t + 14)` on `Fin (12 * t + 14)`, constructs an `SQS(36 * t + 34)` on
`Fin (36 * t + 34)` admitting an `8`-element subdesign carrier `U₈`. -/
theorem exists_isSteinerQuadruple_sub_eight_with_eight_carrier (t : ℕ)
    {B : Finset (Finset (Fin (12 * t + 14)))} (hB : IsSteinerQuadruple (12 * t + 14) B) :
    ∃ B' : Finset (Finset (Fin (36 * t + 34))), IsSteinerQuadruple (36 * t + 34) B' ∧
      ∃ U₈ : Finset (Fin (36 * t + 34)), #U₈ = 8 ∧ IsSQSSubdesignCarrier B' U₈ := by
  let k := 2 * t + 1
  let M := 3 * k + 1
  obtain ⟨U, β₁, u₀, u₁, a₀, b₀, hUB, hβ₁B, hu0U, hu1U, hu01, ha₀U, hb₀U, hab₀, hβ₁_eq⟩ :=
    exists_second_block_on_pair t hB
  obtain ⟨e_in, he_u0, he_u1, he_a0, he_b0, hmap_U⟩ :=
    exists_sub8_input_equiv (t := t) (M := M) (by dsimp only [M, k]; ring) (hB.card_block hUB)
      hu0U hu1U hu01 ha₀U hb₀U hab₀
  let B₀ := B.map (Finset.mapEmbedding e_in.toEmbedding).toEmbedding
  have hB₀ : IsSteinerQuadruple (2 * (1 + 1) + 2 * (3 * k + 1 + 1)) B₀ := by
    have hv : 2 * (1 + 1) + 2 * (3 * k + 1 + 1) = 12 * t + 14 := by dsimp only [k]; ring
    rw [hv]
    exact isSteinerQuadruple_map e_in hB
  have hU₀ : IsSQSSubdesignCarrier B₀ ((univ : Finset (Fin 4)).map Function.Embedding.inl) := by
    rw [← hmap_U]
    exact e_in.isSQSSubdesignCarrier_map_iff.mpr
      (IsSteinerQuadruple.isSQSSubdesignCarrier_of_mem hB hUB)
  have hβ₁_B₀ : ({Sum.inl 0, Sum.inl 1, Sum.inr (0, 0), Sum.inr (0, 1)} :
      Finset (Fin 4 ⊕ (ZMod (M + 1) × ZMod 2))) ∈ B₀ := by
    rw [mem_map]
    exact ⟨β₁, hβ₁B, by rw [hβ₁_eq]; simp [he_u0, he_u1, he_a0, he_b0]⟩
  have hbound1 : 3 * k + 1 ≤ M := le_rfl
  let rem2 : Finset (ZMod (M + 1) × ZMod 2) :=
    (univ \ sqsUsedCosets M k 1) \ {(0, 0), (0, 1)}
  have hrem2_card : #rem2 = 2 := by
    have hsub01 : ({(0, 0), (0, 1)} : Finset (ZMod (M + 1) × ZMod 2)) ⊆
        univ \ sqsUsedCosets M k 1 := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_sdiff.mpr ⟨mem_univ _, zero_notMem_sqsUsedCosets_of_shift_one hbound1 0⟩,
        mem_sdiff.mpr ⟨mem_univ _, zero_notMem_sqsUsedCosets_of_shift_one hbound1 1⟩⟩
    rw [card_sdiff_of_subset hsub01, card_sdiff_of_subset (subset_univ _),
      card_pair (by simp [(by decide : (0 : ZMod 2) ≠ 1)]),
      card_univ, Fintype.card_prod, ZMod.card, ZMod.card, card_sqsUsedCosets_eq hbound1]
    dsimp only [M, k]; omega
  let eRem2 : Fin 2 ≃ {cs : ZMod (M + 1) × ZMod 2 // cs ∈ rem2} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hrem2_card])
  let cosetMap : Fin 4 → ZMod (M + 1) × ZMod 2 := fun r ↦
    if r = 0 then (0, 0) else if r = 1 then (0, 1) else if r = 2 then (eRem2 0).1 else (eRem2 1).1
  have hsurj : ∀ cs : ZMod (M + 1) × ZMod 2, cs ∉ sqsUsedCosets M k 1 → ∃ a, cosetMap a = cs := by
    intro cs hnot
    by_cases hc0 : cs = (0, 0)
    · exact ⟨0, by simp [cosetMap, hc0]⟩
    · by_cases hc1 : cs = (0, 1)
      · exact ⟨1, by simp [cosetMap, hc1]⟩
      · have hmem2 : cs ∈ rem2 := by simp [rem2, hnot, hc0, hc1]
        have hidx : (eRem2.symm ⟨cs, hmem2⟩).1 = 0 ∨ (eRem2.symm ⟨cs, hmem2⟩).1 = 1 := by
          have := (eRem2.symm ⟨cs, hmem2⟩).2; omega
        rcases hidx with hi0 | hi1
        · have he : eRem2 0 = ⟨cs, hmem2⟩ :=
            (congrArg eRem2 (Fin.ext hi0.symm)).trans (eRem2.apply_symm_apply _)
          exact ⟨2, by simp [cosetMap, he]⟩
        · have he : eRem2 1 = ⟨cs, hmem2⟩ :=
            (congrArg eRem2 (Fin.ext hi1.symm)).trans (eRem2.apply_symm_apply _)
          exact ⟨3, by simp [cosetMap, he]⟩
  obtain ⟨pack, F₀, hF₀, he₀⟩ := exists_odd_pack_with_zero_vert (M := M) (k := k) (s := 3 * t + 2)
    (by dsimp only [M, k]; ring) (by dsimp only [M, k]; omega)
  let B_out := sqsGeneralTriplingBlocks 1 B₀ cosetMap pack
  have hB_out : IsSteinerQuadruple (36 * t + 34) B_out := by
    have hmain := isSteinerQuadruple_sqsGeneralTriplingBlocks (h₀ := 1) (k := k) (sh := 1)
      hB₀ hU₀ hsurj pack
    have hv_out : 2 * (1 + 1) + 6 * (3 * k + 1 + 1) = 36 * t + 34 := by dsimp only [k]; ring
    rwa [hv_out] at hmain
  have hU8_out : IsSQSSubdesignCarrier B_out ((univ : Finset (Fin 8)).map (sub8TargetEmb M)) :=
    IsSteinerQuadruple.isSQSSubdesignCarrier_map_of_subset
      isSteinerQuadruple_sub8ModelBlocks hB_out
      (sub8TargetEmb M)
      (fun _ hβ_m ↦ sub8ModelBlocks_map_mem hβ₁_B₀ rfl rfl hF₀ he₀ hβ_m)
      (by
        intro _ hβ h3
        rw [inter_univ, isSteinerQuadruple_sub8ModelBlocks.card_block hβ] at h3
        exact absurd h3 (by decide))
  have hcard_out : Fintype.card (Fin 4 ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)) =
      Fintype.card (Fin (36 * t + 34)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ZMod.card, ZMod.card, Fintype.card_fin]
    dsimp only [M, k]; ring
  let e_out : (Fin 4 ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)) ≃ Fin (36 * t + 34) :=
    Fintype.equivOfCardEq hcard_out
  refine ⟨B_out.map (Finset.mapEmbedding e_out.toEmbedding).toEmbedding,
    isSteinerQuadruple_map e_out hB_out,
    ((univ : Finset (Fin 8)).map (sub8TargetEmb M)).map e_out.toEmbedding,
    by rw [card_map, card_map, card_univ, Fintype.card_fin],
    e_out.isSQSSubdesignCarrier_map_iff.mpr hU8_out⟩

end SubdesignTransfers

/-! ### Section 3: Complete Strong Induction for `v % 6 = 2 ∨ v % 6 = 4` (`v ≥ 4`) -/

section StrongInduction

private def NeedsEightSubdesign (v : ℕ) : Prop :=
  ((v % 12 = 4 ∨ v % 12 = 8) ∧ 8 ≤ v) ∨ (v % 12 = 10 ∧ 22 ≤ v)

private lemma cast_fin_sqs_with_subdesign {n v : ℕ} (hnv : n = v) {P : Prop}
    (h : ∃ B : Finset (Finset (Fin n)), IsSteinerQuadruple n B ∧
      (P → ∃ U₈ : Finset (Fin n), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈)) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
      (P → ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  subst hnv
  exact h

private lemma cast_fin_sqs_no_subdesign {n v : ℕ} (hnv : n = v) {P : Prop} (hP : ¬ P)
    (h : ∃ B : Finset (Finset (Fin n)), IsSteinerQuadruple n B) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
      (P → ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  subst hnv
  obtain ⟨B, hB⟩ := h
  exact ⟨B, hB, fun hp ↦ absurd hp hP⟩

private lemma branch_mod12_four_or_eight {v : ℕ} (hv : 4 ≤ v) (hm12 : v % 12 = 4 ∨ v % 12 = 8)
    (ih : ∀ u < v, 4 ≤ u → (u % 6 = 2 ∨ u % 6 = 4) →
      ∃ B : Finset (Finset (Fin u)), IsSteinerQuadruple u B ∧
        (NeedsEightSubdesign u → ∃ U₈ : Finset (Fin u), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈)) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
      (NeedsEightSubdesign v → ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  by_cases hv4 : v = 4
  · refine cast_fin_sqs_no_subdesign hv4.symm (by simp [NeedsEightSubdesign, hv4])
      ⟨(univ : Finset (Fin 4)).powersetCard 4, isSteinerQuadruple_four_univ⟩
  · have hv8 : 8 ≤ v := by omega
    let u := v / 2
    have hv_eq : 2 * u = v := by omega
    obtain ⟨B_u, hB_u, _⟩ := ih u (by omega) (by omega) (by omega)
    obtain ⟨U₈, hU8_card, hU8⟩ :=
      IsSteinerQuadruple.exists_isSQSSubdesignCarrier_eight_sqsDoubleBlocks hB_u (by omega)
    have hcard : Fintype.card (Fin u × ZMod 2) = Fintype.card (Fin (2 * u)) := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin, mul_comm]
    let e : (Fin u × ZMod 2) ≃ Fin (2 * u) := Fintype.equivOfCardEq hcard
    refine cast_fin_sqs_with_subdesign hv_eq ⟨(sqsDoubleBlocks B_u).map
        (Finset.mapEmbedding e.toEmbedding).toEmbedding,
      isSteinerQuadruple_map e hB_u.isSteinerQuadruple_sqsDoubleBlocks,
      fun _ ↦ ⟨U₈.map e.toEmbedding, by rw [card_map, hU8_card],
        e.isSQSSubdesignCarrier_map_iff.mpr hU8⟩⟩

private lemma branch_mod12_ten {v : ℕ} (hm12 : v % 12 = 10)
    (ih : ∀ u < v, 4 ≤ u → (u % 6 = 2 ∨ u % 6 = 4) →
      ∃ B : Finset (Finset (Fin u)), IsSteinerQuadruple u B ∧
        (NeedsEightSubdesign u → ∃ U₈ : Finset (Fin u), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈)) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
      (NeedsEightSubdesign v → ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  let k := v / 36
  have hm36 : v % 36 = 10 ∨ v % 36 = 22 ∨ v % 36 = 34 := by omega
  rcases hm36 with h10 | h22 | h34
  · by_cases hk0 : k = 0
    · have hv10 : 10 = v := by omega
      exact cast_fin_sqs_no_subdesign hv10 (by simp [NeedsEightSubdesign, ← hv10])
        exists_isSteinerQuadruple_fin_ten
    · let u := 12 * k + 4
      obtain ⟨B_u, hB_u, hsub_u⟩ := ih u (by omega) (by omega) (by omega)
      have hneed : NeedsEightSubdesign u := Or.inl ⟨Or.inl (by omega), by omega⟩
      obtain ⟨B', hB', hsub'⟩ := exists_isSteinerQuadruple_three_mul_sub_two (by omega) hB_u True
        (fun _ ↦ hsub_u hneed)
      exact cast_fin_sqs_with_subdesign (by omega : 3 * u - 2 = v)
        ⟨B', hB', fun _ ↦ hsub' trivial⟩
  · let u := 12 * k + 8
    obtain ⟨B_u, hB_u, hsub_u⟩ := ih u (by omega) (by omega) (by omega)
    have hneed : NeedsEightSubdesign u := Or.inl ⟨Or.inr (by omega), by omega⟩
    obtain ⟨B', hB', hsub'⟩ := exists_isSteinerQuadruple_three_mul_sub_two (by omega) hB_u True
      (fun _ ↦ hsub_u hneed)
    exact cast_fin_sqs_with_subdesign (by omega : 3 * u - 2 = v)
      ⟨B', hB', fun _ ↦ hsub' trivial⟩
  · let u := 12 * k + 14
    obtain ⟨B_u, hB_u, _⟩ := ih u (by omega) (by omega) (by omega)
    obtain ⟨B', hB', hU8⟩ := exists_isSteinerQuadruple_sub_eight_with_eight_carrier k hB_u
    exact cast_fin_sqs_with_subdesign (by omega : 36 * k + 34 = v)
      ⟨B', hB', fun _ ↦ hU8⟩

private lemma branch_mod12_two {v : ℕ} (hv : 4 ≤ v) (hm12 : v % 12 = 2)
    (ih : ∀ u < v, 4 ≤ u → (u % 6 = 2 ∨ u % 6 = 4) →
      ∃ B : Finset (Finset (Fin u)), IsSteinerQuadruple u B ∧
        (NeedsEightSubdesign u → ∃ U₈ : Finset (Fin u), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈)) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
      (NeedsEightSubdesign v → ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  have hno_need : ¬ NeedsEightSubdesign v := by simp [NeedsEightSubdesign, hm12]
  let k := v / 36
  have hm36 : v % 36 = 14 ∨ v % 36 = 26 ∨ (v % 36 = 2 ∧ 1 ≤ k) := by omega
  rcases hm36 with h14 | h26 | ⟨h2, hk1⟩
  · by_cases hk0 : k = 0
    · exact cast_fin_sqs_no_subdesign (by omega : 14 = v) hno_need
        exists_isSteinerQuadruple_fin_fourteen
    · let s := k - 1
      let u := 12 * k + 10
      obtain ⟨B_u, hB_u, hsub_u⟩ := ih u (by omega) (by omega) (by omega)
      obtain ⟨U₈, hU8_card, hU8⟩ := hsub_u (Or.inr ⟨by omega, by omega⟩)
      exact cast_fin_sqs_no_subdesign
        (by omega : 2 * (3 + 1) + 6 * (3 * (2 * s + 1) + 3 + 1) = v) hno_need
        (exists_isSteinerQuadruple_three_mul_sub_two_mul (h₀ := 3) (k := 2 * s + 1)
          (by omega) rfl hB_u (by simpa using hU8_card) hU8)
  · let u := 12 * k + 10
    obtain ⟨B_u, hB_u, _⟩ := ih u (by omega) (by omega) (by omega)
    let U₂ : Finset (Fin u) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hU2_card : #U₂ = 2 := card_pair (by simp)
    exact cast_fin_sqs_no_subdesign
      (by omega : 2 * (0 + 1) + 6 * (3 * (2 * k + 1) + 0 + 1) = v) hno_need
      (exists_isSteinerQuadruple_three_mul_sub_two_mul (h₀ := 0) (k := 2 * k + 1)
        (by omega) rfl hB_u hU2_card (isSQSSubdesignCarrier_of_card_le_two hU2_card.le))
  · by_cases hk_one : k = 1
    · exact cast_fin_sqs_no_subdesign (by omega : 38 = v) hno_need
        exists_isSteinerQuadruple_fin_thirtyEight
    · let s := k - 2
      have hks : k = s + 2 := by omega
      let u := 12 * (s + 2) + 2
      obtain ⟨B_u, hB_u, _⟩ := ih u (by omega) (by omega) (by omega)
      exact cast_fin_sqs_no_subdesign (by omega : 36 * (s + 2) + 2 = v) hno_need
        (exists_isSteinerQuadruple_twelve_mul_add_two_triple s hB_u)

/-- **Complete Hanani–Lenz Strong Induction Theorem**: for every `v ≥ 4` with
`v % 6 = 2 ∨ v % 6 = 4`, `Fin v` admits a Steiner quadruple system `SQS(v)`, together with an
`8`-element subdesign carrier whenever
`((v % 12 = 4 ∨ v % 12 = 8) ∧ 8 ≤ v) ∨ (v % 12 = 10 ∧ 22 ≤ v)`. -/
theorem exists_isSteinerQuadruple_with_subdesign_of_mod_six :
    ∀ v : ℕ, 4 ≤ v → (v % 6 = 2 ∨ v % 6 = 4) →
      ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B ∧
        ((((v % 12 = 4 ∨ v % 12 = 8) ∧ 8 ≤ v) ∨ (v % 12 = 10 ∧ 22 ≤ v)) →
          ∃ U₈ : Finset (Fin v), #U₈ = 8 ∧ IsSQSSubdesignCarrier B U₈) := by
  intro v
  refine Nat.strongRecOn v fun n ih hn hmod ↦ ?_
  have hm12 : (n % 12 = 4 ∨ n % 12 = 8) ∨ n % 12 = 10 ∨ n % 12 = 2 := by omega
  rcases hm12 with h48 | h10 | h2
  · exact branch_mod12_four_or_eight hn h48 ih
  · exact branch_mod12_ten h10 ih
  · exact branch_mod12_two hn h2 ih

end StrongInduction

end Finset
