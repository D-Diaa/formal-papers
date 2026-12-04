module

public import PaperLib.Combinatorics.BlockDesign.QuadrupleSmallOrders

/-!
# The `3v - 2` Quadruple Construction and Explicit `1`-Factorizations

Reusable `v ↦ 3 * v - 2` tripling construction for Steiner quadruple systems (preserving `8`-point
subdesign carriers) together with explicit `1`-factorizations of even-order complete graphs and
symmetric `1`-factor families on `ZMod (2 * s + 1) × ZMod 2`, proved completely under standard Lean
axioms:

1. **Recursive `v ↦ 3 * v - 2` Construction (`Finset.sqsTripleSubTwoBlocks`)**:
   plugging the `27` non-vertical blocks of `SQS(10)` along each derived triple of an `SQS(w + 1)`
   at `none` together with `w` vertical fibers and `27` zero-sum `ZMod 3` lifts on each block
   avoiding `none`, yielding an `SQS(3 * w + 1)` on `Option (Fin w × ZMod 3)` and preserving any
   `8`-element subdesign carrier via the level-`0` embedding.
2. **Explicit `1`-Factorizations (`Finset.circleOneFactor`, `Finset.oddSymOneFactor`)**:
   - `Finset.circleOneFactor`: standard `1`-factorization of `K_{2 * n}` (`1 ≤ n`) on
     `Option (ZMod (2 * n - 1))` into `2 * n - 1` `1`-factors of size `≤ n` covering every pair of
     distinct vertices, transported to `ZMod (2 * n)` via `Finset.zmodEvenOneFactor`.
   - `Finset.oddSymOneFactor`: `2 * s + 1` explicit `1`-factors of size `≤ 2 * s + 1` on
     `ZMod (2 * s + 1) × ZMod 2` covering every vertical pair `{(x, 0), (x, 1)}` (with
     `{(0, 0), (0, 1)} ∈ oddSymOneFactor s 0`) and every same-side pair `{(x, e), (y, e)}`
     (`x ≠ y`).

## Main declarations

- `Finset.sqsTripleSubTwoBlocks`,
  `Finset.IsSteinerQuadruple.isSteinerQuadruple_sqsTripleSubTwoBlocks`,
  `Finset.exists_isSteinerQuadruple_three_mul_sub_two`: `v ↦ 3 * v - 2` construction preserving
  `8`-point subdesign carriers.
- `Finset.circleOneFactor`, `Finset.zmodEvenOneFactor`, `Finset.card_zmodEvenOneFactor_le`,
  `Finset.card_mem_zmodEvenOneFactor`, `Finset.exists_mem_zmodEvenOneFactor`: `1`-factorization of
  `K_{2 * n}` on `ZMod (2 * n)`.
- `Finset.oddSymOneFactor`, `Finset.card_oddSymOneFactor_le`, `Finset.card_mem_oddSymOneFactor`,
  `Finset.zero_vert_mem_oddSymOneFactor`, `Finset.exists_mem_oddSymOneFactor_vert`,
  `Finset.exists_mem_oddSymOneFactor_same`: odd-`m` `1`-factors on `ZMod (2 * s + 1) × ZMod 2`.
-/

@[expose] public section

namespace Finset

open PaperLib.BlockDesign

/-! ### Section 1: Recursive `v ↦ 3 * v - 2` Construction Preserving `8`-Point Subdesigns -/

section TripleSubTwo

private lemma zmod3_cases : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin4_cases : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

/-- Preimage of `some` on `Fin w` for a block `β : Finset (Option (Fin w))`. -/
def optSomePreimage {w : ℕ} (β : Finset (Option (Fin w))) : Finset (Fin w) :=
  (univ : Finset (Fin w)).filter (fun x ↦ some x ∈ β)

/-- Membership characterization for `Finset.optSomePreimage`. -/
@[simp]
lemma mem_optSomePreimage_iff {w : ℕ} {β : Finset (Option (Fin w))} {x : Fin w} :
    x ∈ optSomePreimage β ↔ some x ∈ β := by
  simp [optSomePreimage]

private lemma image_some_optSomePreimage_of_notMem {w : ℕ} {β : Finset (Option (Fin w))}
    (hnot : none ∉ β) : (optSomePreimage β).image some = β := by
  ext p
  cases p with
  | none => simp [hnot]
  | some x => simp

private lemma insert_none_image_some_optSomePreimage {w : ℕ} {β : Finset (Option (Fin w))}
    (hmem : none ∈ β) : insert none ((optSomePreimage β).image some) = β := by
  ext p
  cases p with
  | none => simp [hmem]
  | some x => simp

/-- Canonical plug-in map `Option (Fin 3 × ZMod 3) → Option (Fin w × ZMod 3)` along an ordered
`3`-subset `T` of `Fin w`. -/
def triplePlugMap {w : ℕ} (T : Finset (Fin w)) :
    Option (Fin 3 × ZMod 3) → Option (Fin w × ZMod 3) :=
  if hT : #T = 3 then
    Option.map (fun ri ↦ (T.orderEmbOfFin hT ri.1, ri.2))
  else
    fun _ ↦ none

private lemma triplePlugMap_apply_none {w : ℕ} {T : Finset (Fin w)} (hT : #T = 3) :
    triplePlugMap T none = none := by
  simp [triplePlugMap, hT]

private lemma triplePlugMap_apply_some {w : ℕ} {T : Finset (Fin w)} (hT : #T = 3)
    (r : Fin 3) (i : ZMod 3) :
    triplePlugMap T (some (r, i)) = some (T.orderEmbOfFin hT r, i) := by
  simp [triplePlugMap, hT]

private lemma triplePlugMap_injective {w : ℕ} {T : Finset (Fin w)} (hT : #T = 3) :
    Function.Injective (triplePlugMap T) := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some ri =>
      rw [triplePlugMap_apply_none hT, triplePlugMap_apply_some hT] at hpq
      exact absurd hpq (by simp)
  | some ri =>
    cases q with
    | none =>
      rw [triplePlugMap_apply_some hT, triplePlugMap_apply_none hT] at hpq
      exact absurd hpq (by simp)
    | some qj =>
      rw [triplePlugMap_apply_some hT, triplePlugMap_apply_some hT, Option.some.injEq,
        Prod.mk.injEq] at hpq
      exact congrArg some (Prod.ext ((T.orderEmbOfFin hT).injective hpq.1) hpq.2)

/-- Zero-sum `ZMod 3` lift of a `4`-element subset `S ⊆ Fin w` indexed by `(i₀, i₁, i₂)`. -/
def zmod3ZeroSumLift {w : ℕ} (S : Finset (Fin w))
    (idx : ZMod 3 × ZMod 3 × ZMod 3) : Finset (Option (Fin w × ZMod 3)) :=
  if hS : #S = 4 then
    let f := S.orderEmbOfFin hS
    {some (f 0, idx.1), some (f 1, idx.2.1), some (f 2, idx.2.2),
     some (f 3, -idx.1 - idx.2.1 - idx.2.2)}
  else
    ∅

private lemma zmod3ZeroSumLift_of_card_four {w : ℕ} {S : Finset (Fin w)} (hS : #S = 4)
    (idx : ZMod 3 × ZMod 3 × ZMod 3) :
    zmod3ZeroSumLift S idx =
      {some (S.orderEmbOfFin hS 0, idx.1), some (S.orderEmbOfFin hS 1, idx.2.1),
       some (S.orderEmbOfFin hS 2, idx.2.2),
       some (S.orderEmbOfFin hS 3, -idx.1 - idx.2.1 - idx.2.2)} := by
  simp [zmod3ZeroSumLift, hS]

private lemma card_zmod3ZeroSumLift {w : ℕ} {S : Finset (Fin w)} (hS : #S = 4)
    (idx : ZMod 3 × ZMod 3 × ZMod 3) : #(zmod3ZeroSumLift S idx) = 4 := by
  rw [zmod3ZeroSumLift_of_card_four hS]
  let f := S.orderEmbOfFin hS
  have hne : ∀ a b : Fin 4, a ≠ b → ∀ i j : ZMod 3,
      (some (f a, i) : Option (Fin w × ZMod 3)) ≠ some (f b, j) := by
    intro a b hab i j heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    exact hab (f.injective heq.1)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hne 2 3 (by decide) _ _)]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne 1 2 (by decide) _ _, hne 1 3 (by decide) _ _⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne 0 1 (by decide) _ _, hne 0 2 (by decide) _ _, hne 0 3 (by decide) _ _⟩

/-- **Recursive `v ↦ 3 * v - 2` block family (`Finset.sqsTripleSubTwoBlocks`)**: given an
`SQS(w + 1)` `B` on `Option (Fin w)`, constructs an `SQS(3 * w + 1)` on `Option (Fin w × ZMod 3)`
combining `w` vertical fibers, `27` non-vertical `SQS(10)` blocks on each derived triple at `none`,
and `27` zero-sum `ZMod 3` lifts on each block avoiding `none`. -/
def sqsTripleSubTwoBlocks {w : ℕ} (B : Finset (Finset (Option (Fin w)))) :
    Finset (Finset (Option (Fin w × ZMod 3))) :=
  ((univ : Finset (Fin w)).image fun x ↦ {none, some (x, 0), some (x, 1), some (x, 2)}) ∪
  ((B.filter (none ∈ ·)).biUnion fun β ↦
    sqsTenNonVertBlocks.image fun δ ↦ δ.image (triplePlugMap (optSomePreimage β))) ∪
  ((B.filter (none ∉ ·)).biUnion fun β ↦
    (univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).image (zmod3ZeroSumLift (optSomePreimage β)))

/-- Definitional unfolding of `Finset.sqsTripleSubTwoBlocks`. -/
lemma sqsTripleSubTwoBlocks_def {w : ℕ} (B : Finset (Finset (Option (Fin w)))) :
    sqsTripleSubTwoBlocks B =
      ((univ : Finset (Fin w)).image fun x ↦ {none, some (x, 0), some (x, 1), some (x, 2)}) ∪
      ((B.filter (none ∈ ·)).biUnion fun β ↦
        sqsTenNonVertBlocks.image fun δ ↦ δ.image (triplePlugMap (optSomePreimage β))) ∪
      ((B.filter (none ∉ ·)).biUnion fun β ↦
        (univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).image (zmod3ZeroSumLift (optSomePreimage β))) :=
  rfl

private def sqsLevelZeroEmb (w : ℕ) : Option (Fin w) ↪ Option (Fin w × ZMod 3) where
  toFun
    | none => none
    | some x => some (x, 0)
  inj' p q hpq := by
    cases p <;> cases q
    · rfl
    · simp at hpq
    · simp at hpq
    · simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hpq
      exact congrArg some hpq

private lemma map_sqsLevelZeroEmb_mem {w : ℕ} {B : Finset (Finset (Option (Fin w)))}
    (hB : IsSteinerQuadruple (w + 1) B) {β : Finset (Option (Fin w))} (hβ : β ∈ B) :
    β.map (sqsLevelZeroEmb w) ∈ sqsTripleSubTwoBlocks B := by
  rw [sqsTripleSubTwoBlocks_def, mem_union, mem_union]
  by_cases hnone : none ∈ β
  · left; right
    rw [mem_biUnion]
    have hT3 : #(optSomePreimage β) = 3 := by
      have heq := insert_none_image_some_optSomePreimage hnone
      have hc := congrArg card heq
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _),
        hB.card_block hβ] at hc
      omega
    refine ⟨β, mem_filter.mpr ⟨hβ, hnone⟩, mem_image.mpr
      ⟨{none, some (0, 0), some (1, 0), some (2, 0)}, horiz_zero_mem_sqsTenNonVertBlocks, ?_⟩⟩
    ext q
    simp only [mem_image, mem_insert, mem_singleton, mem_map]
    constructor
    · rintro ⟨u, rfl | rfl | rfl | rfl, rfl⟩
      · rw [triplePlugMap_apply_none hT3]
        exact ⟨none, hnone, rfl⟩
      · rw [triplePlugMap_apply_some hT3]
        exact ⟨some ((optSomePreimage β).orderEmbOfFin hT3 0),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
      · rw [triplePlugMap_apply_some hT3]
        exact ⟨some ((optSomePreimage β).orderEmbOfFin hT3 1),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
      · rw [triplePlugMap_apply_some hT3]
        exact ⟨some ((optSomePreimage β).orderEmbOfFin hT3 2),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | none => exact ⟨none, Or.inl rfl, triplePlugMap_apply_none hT3⟩
      | some x =>
        have hx : x ∈ optSomePreimage β := mem_optSomePreimage_iff.mpr hp
        have hsurj : x ∈ (univ : Finset (Fin 3)).image ((optSomePreimage β).orderEmbOfFin hT3) := by
          rwa [image_orderEmbOfFin_univ]
        rcases mem_image.mp hsurj with ⟨r, _, rfl⟩
        fin_cases r
        · exact ⟨some (0, 0), Or.inr (Or.inl rfl), triplePlugMap_apply_some hT3 0 0⟩
        · exact ⟨some (1, 0), Or.inr (Or.inr (Or.inl rfl)), triplePlugMap_apply_some hT3 1 0⟩
        · exact ⟨some (2, 0), Or.inr (Or.inr (Or.inr rfl)), triplePlugMap_apply_some hT3 2 0⟩
  · right
    rw [mem_biUnion]
    have hS4 : #(optSomePreimage β) = 4 := by
      have heq := image_some_optSomePreimage_of_notMem hnone
      have hc := congrArg card heq
      rwa [card_image_of_injective _ (Option.some_injective _), hB.card_block hβ] at hc
    refine ⟨β, mem_filter.mpr ⟨hβ, hnone⟩, mem_image.mpr ⟨(0, 0, 0), mem_univ _, ?_⟩⟩
    rw [zmod3ZeroSumLift_of_card_four hS4]
    have h0 : (-(0 : ZMod 3) - 0 - 0) = 0 := by ring
    rw [h0]
    ext q
    simp only [mem_insert, mem_singleton, mem_map]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨some ((optSomePreimage β).orderEmbOfFin hS4 0),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
      · exact ⟨some ((optSomePreimage β).orderEmbOfFin hS4 1),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
      · exact ⟨some ((optSomePreimage β).orderEmbOfFin hS4 2),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
      · exact ⟨some ((optSomePreimage β).orderEmbOfFin hS4 3),
          mem_optSomePreimage_iff.mp (orderEmbOfFin_mem _ _ _), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | none => exact absurd hp hnone
      | some x =>
        have hx : x ∈ optSomePreimage β := mem_optSomePreimage_iff.mpr hp
        have hsurj : x ∈ (univ : Finset (Fin 4)).image ((optSomePreimage β).orderEmbOfFin hS4) := by
          rwa [image_orderEmbOfFin_univ]
        rcases mem_image.mp hsurj with ⟨r, _, rfl⟩
        rcases fin4_cases r with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

private lemma exists_plug_cover {w : ℕ} {B : Finset (Finset (Option (Fin w)))}
    (hB : IsSteinerQuadruple (w + 1) B) {β : Finset (Option (Fin w))}
    (hβ : β ∈ B) (hnone : none ∈ β) {p q s : Option (Fin w × ZMod 3)}
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hp : ∀ x i, p = some (x, i) → some x ∈ β)
    (hq : ∀ x i, q = some (x, i) → some x ∈ β)
    (hs : ∀ x i, s = some (x, i) → some x ∈ β)
    (hnot_vert : ¬ ∃ x : Fin w,
      p ∈ ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3))) ∧
      q ∈ ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3))) ∧
      s ∈ ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3)))) :
    ∃ γ ∈ sqsTripleSubTwoBlocks B, p ∈ γ ∧ q ∈ γ ∧ s ∈ γ := by
  have hT3 : #(optSomePreimage β) = 3 := by
    have heq := insert_none_image_some_optSomePreimage hnone
    have hc := congrArg card heq
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _),
      hB.card_block hβ] at hc
    omega
  let f := (optSomePreimage β).orderEmbOfFin hT3
  have liftPt : ∀ u : Option (Fin w × ZMod 3),
      (∀ x i, u = some (x, i) → some x ∈ β) →
      ∃ u₀ : Option (Fin 3 × ZMod 3), triplePlugMap (optSomePreimage β) u₀ = u := by
    intro u hu
    cases u with
    | none => exact ⟨none, triplePlugMap_apply_none hT3⟩
    | some xi =>
      have hxi : xi.1 ∈ (univ : Finset (Fin 3)).image f := by
        rw [image_orderEmbOfFin_univ]
        exact mem_optSomePreimage_iff.mpr (hu xi.1 xi.2 rfl)
      rcases mem_image.mp hxi with ⟨r, _, hr⟩
      refine ⟨some (r, xi.2), ?_⟩
      rw [triplePlugMap_apply_some hT3]
      exact congrArg some (Prod.ext hr rfl)
  obtain ⟨p₀, hp₀⟩ := liftPt p hp
  obtain ⟨q₀, hq₀⟩ := liftPt q hq
  obtain ⟨s₀, hs₀⟩ := liftPt s hs
  have hpq₀ : p₀ ≠ q₀ := fun h ↦ hpq (hp₀ ▸ hq₀ ▸ congrArg _ h)
  have hps₀ : p₀ ≠ s₀ := fun h ↦ hps (hp₀ ▸ hs₀ ▸ congrArg _ h)
  have hqs₀ : q₀ ≠ s₀ := fun h ↦ hqs (hq₀ ▸ hs₀ ▸ congrArg _ h)
  obtain ⟨δ, ⟨hδ, hpδ, hqδ, hsδ⟩, _⟩ :=
    isSteinerQuadruple_sqsTenOptionBlocks.existsUnique_block hpq₀ hps₀ hqs₀
  rcases mem_sqsTenNonVertBlocks_or_vert hδ with hδ_nv | ⟨r, rfl⟩
  · refine ⟨δ.image (triplePlugMap (optSomePreimage β)), ?_,
      mem_image.mpr ⟨p₀, hpδ, hp₀⟩, mem_image.mpr ⟨q₀, hqδ, hq₀⟩, mem_image.mpr ⟨s₀, hsδ, hs₀⟩⟩
    rw [sqsTripleSubTwoBlocks_def, mem_union, mem_union]
    exact Or.inl (Or.inr
      (mem_biUnion.mpr ⟨β, mem_filter.mpr ⟨hβ, hnone⟩, mem_image_of_mem _ hδ_nv⟩))
  · exfalso
    have hmem_vert : ∀ {u₀ : Option (Fin 3 × ZMod 3)} {u : Option (Fin w × ZMod 3)},
        triplePlugMap (optSomePreimage β) u₀ = u →
        u₀ ∈ ({none, some (r, 0), some (r, 1), some (r, 2)} : Finset (Option (Fin 3 × ZMod 3))) →
        u ∈ ({none, some (f r, 0), some (f r, 1), some (f r, 2)} :
          Finset (Option (Fin w × ZMod 3))) := by
      intro u₀ u hu₀ hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [← hu₀, triplePlugMap_apply_none hT3]; simp
      · rw [← hu₀, triplePlugMap_apply_some hT3]; simp [f]
      · rw [← hu₀, triplePlugMap_apply_some hT3]; simp [f]
      · rw [← hu₀, triplePlugMap_apply_some hT3]; simp [f]
    exact hnot_vert ⟨f r, hmem_vert hp₀ hpδ, hmem_vert hq₀ hqδ, hmem_vert hs₀ hsδ⟩

private lemma fst_eq_of_mem_vert {w : ℕ} {x u : Fin w} {i : ZMod 3}
    (h : some (x, i) ∈
      ({none, some (u, 0), some (u, 1), some (u, 2)} : Finset (Option (Fin w × ZMod 3)))) :
    x = u := by
  simp only [mem_insert, mem_singleton, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq, false_or] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private lemma card_block_sqsTripleSubTwoBlocks {w : ℕ} {B : Finset (Finset (Option (Fin w)))}
    (hB : IsSteinerQuadruple (w + 1) B) {γ : Finset (Option (Fin w × ZMod 3))}
    (hγ : γ ∈ sqsTripleSubTwoBlocks B) : #γ = 4 := by
  rw [sqsTripleSubTwoBlocks_def, mem_union, mem_union] at hγ
  rcases hγ with (hvert | hplug) | hlift
  · rcases mem_image.mp hvert with ⟨x, _, rfl⟩
    have h12 : (some (x, (1 : ZMod 3)) : Option (Fin w × ZMod 3)) ≠ some (x, 2) := by
      simp [(by decide : (1 : ZMod 3) ≠ 2)]
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem, card_pair h12]
    simp [(by decide : (0 : ZMod 3) ≠ 1), (by decide : (0 : ZMod 3) ≠ 2)]
  · rcases mem_biUnion.mp hplug with ⟨β, hβ, hmem⟩
    rw [mem_filter] at hβ
    rcases mem_image.mp hmem with ⟨δ, hδ, rfl⟩
    have hT3 : #(optSomePreimage β) = 3 := by
      have heq := insert_none_image_some_optSomePreimage hβ.2
      have hc := congrArg card heq
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _),
        hB.card_block hβ.1] at hc
      omega
    rw [card_image_of_injective _ (triplePlugMap_injective hT3)]
    exact card_mem_sqsTenNonVertBlocks hδ
  · rcases mem_biUnion.mp hlift with ⟨β, hβ, hmem⟩
    rw [mem_filter] at hβ
    rcases mem_image.mp hmem with ⟨idx, _, rfl⟩
    have hS4 : #(optSomePreimage β) = 4 := by
      have heq := image_some_optSomePreimage_of_notMem hβ.2
      have hc := congrArg card heq
      rwa [card_image_of_injective _ (Option.some_injective _), hB.card_block hβ.1] at hc
    exact card_zmod3ZeroSumLift hS4 idx

private lemma twentyFour_mul_card_sqsTripleSubTwoBlocks_le {w : ℕ}
    {B : Finset (Finset (Option (Fin w)))} (hB : IsSteinerQuadruple (w + 1) B) :
    24 * #(sqsTripleSubTwoBlocks B) ≤ (3 * w + 1) * (3 * w + 1 - 1) * (3 * w + 1 - 2) := by
  have hc_vert : #((univ : Finset (Fin w)).image fun x ↦
      ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3)))) ≤ w :=
    card_image_le.trans (by simp)
  have hc_plug : #((B.filter (none ∈ ·)).biUnion fun β ↦
      sqsTenNonVertBlocks.image fun δ ↦ δ.image (triplePlugMap (optSomePreimage β))) ≤
      #(B.filter (none ∈ ·)) * 27 := by
    refine card_biUnion_le.trans ?_
    calc ∑ β ∈ B.filter (none ∈ ·),
          #(sqsTenNonVertBlocks.image fun δ ↦ δ.image (triplePlugMap (optSomePreimage β)))
        ≤ ∑ _β ∈ B.filter (none ∈ ·), 27 :=
          sum_le_sum fun _ _ ↦ card_image_le.trans card_sqsTenNonVertBlocks_le
      _ = #(B.filter (none ∈ ·)) * 27 := by simp
  have hc_lift : #((B.filter (none ∉ ·)).biUnion fun β ↦
      (univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).image
        (zmod3ZeroSumLift (optSomePreimage β))) ≤ #(B.filter (none ∉ ·)) * 27 := by
    refine card_biUnion_le.trans ?_
    have h27 : #(univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)) = 27 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    calc ∑ β ∈ B.filter (none ∉ ·),
          #((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).image
            (zmod3ZeroSumLift (optSomePreimage β)))
        ≤ ∑ _β ∈ B.filter (none ∉ ·), 27 :=
          sum_le_sum fun _ _ ↦ card_image_le.trans h27.le
      _ = #(B.filter (none ∉ ·)) * 27 := by simp
  have hpart : #(B.filter (none ∈ ·)) + #(B.filter (none ∉ ·)) = #B :=
    card_filter_add_card_filter_not (p := (none ∈ ·))
  have htot : #(sqsTripleSubTwoBlocks B) ≤ w + 27 * #B := by
    rw [sqsTripleSubTwoBlocks_def]
    calc #(((univ : Finset (Fin w)).image _) ∪ _ ∪ _)
        ≤ #(((univ : Finset (Fin w)).image _) ∪ _) + _ := card_union_le _ _
      _ ≤ #((univ : Finset (Fin w)).image _) + _ + _ := add_le_add (card_union_le _ _) le_rfl
      _ ≤ w + #(B.filter (none ∈ ·)) * 27 + #(B.filter (none ∉ ·)) * 27 :=
        add_le_add (add_le_add hc_vert hc_plug) hc_lift
      _ = w + (#(B.filter (none ∈ ·)) + #(B.filter (none ∉ ·))) * 27 := by ring
      _ = w + 27 * #B := by rw [hpart, mul_comm]
  have h24B := hB.twentyFour_mul_card_eq
  have hpoly : 24 * w + 27 * ((w + 1) * w * (w - 1)) =
      (3 * w + 1) * (3 * w) * (3 * w + 1 - 2) := by
    cases w with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 3 * (m + 1) + 1 - 2 = 3 * m + 2 := by omega
      rw [h1, h2]
      ring
  calc 24 * #(sqsTripleSubTwoBlocks B)
      ≤ 24 * (w + 27 * #B) := Nat.mul_le_mul_left 24 htot
    _ = 24 * w + 27 * (24 * #B) := by ring
    _ = 24 * w + 27 * ((w + 1) * (w + 1 - 1) * (w + 1 - 2)) := by rw [h24B]
    _ = 24 * w + 27 * ((w + 1) * w * (w - 1)) := by
        have hw1 : w + 1 - 1 = w := by omega
        have hw2 : w + 1 - 2 = w - 1 := by omega
        rw [hw1, hw2]
    _ = (3 * w + 1) * (3 * w + 1 - 1) * (3 * w + 1 - 2) := by
        have hw3 : 3 * w + 1 - 1 = 3 * w := by omega
        rw [hw3, hpoly]

private lemma zmod3_coord_sum_zero (i j k : ZMod 3) {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let coord : Fin 4 → ZMod 3 := fun r ↦
      if r == a then i else if r == b then j else if r == c then k else -i - j - k
    coord 0 + coord 1 + coord 2 + coord 3 = 0 := by
  intro coord
  have hcard3 : #({a, b, c} : Finset (Fin 4)) = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have hrem1 : #(univ \ ({a, b, c} : Finset (Fin 4))) = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard3]
  obtain ⟨d, hd_eq⟩ := card_eq_one.mp hrem1
  have hd_not : d ∉ ({a, b, c} : Finset (Fin 4)) :=
    (mem_sdiff.mp (hd_eq ▸ mem_singleton_self d)).2
  have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
  have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
  have hdc : d ≠ c := fun h ↦ hd_not (by simp [h])
  have huniv1 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have huniv2 : (univ : Finset (Fin 4)) = {a, b, c, d} := by
    ext r
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases hr : r ∈ ({a, b, c} : Finset (Fin 4))
    · simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hrd : r ∈ ({d} : Finset (Fin 4)) := hd_eq ▸ mem_sdiff.mpr ⟨mem_univ r, hr⟩
      exact Or.inr (Or.inr (Or.inr (mem_singleton.mp hrd)))
  have hsum1 : ∑ r ∈ (univ : Finset (Fin 4)), coord r =
      coord 0 + coord 1 + coord 2 + coord 3 := by
    rw [huniv1, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    ring
  have hsum2 : ∑ r ∈ (univ : Finset (Fin 4)), coord r =
      coord a + coord b + coord c + coord d := by
    rw [huniv2, sum_insert (by simp [hab, hac, hda.symm]), sum_insert (by simp [hbc, hdb.symm]),
      sum_insert (by simp [hdc.symm]), sum_singleton]
    ring
  have hca : coord a = i := by simp [coord]
  have hcb : coord b = j := by simp [coord, beq_iff_eq, hab.symm]
  have hcc : coord c = k := by simp [coord, beq_iff_eq, hac.symm, hbc.symm]
  have hcd : coord d = -i - j - k := by simp [coord, beq_iff_eq, hda, hdb, hdc]
  rw [← hsum1, hsum2, hca, hcb, hcc, hcd]
  ring

/-- **Theorem (`v ↦ 3 * v - 2`)**: if `B` is an `SQS(w + 1)` on `Option (Fin w)`, then
`Finset.sqsTripleSubTwoBlocks B` is an `SQS(3 * w + 1)` on `Option (Fin w × ZMod 3)`. -/
theorem IsSteinerQuadruple.isSteinerQuadruple_sqsTripleSubTwoBlocks {w : ℕ}
    {B : Finset (Finset (Option (Fin w)))} (hB : IsSteinerQuadruple (w + 1) B) :
    IsSteinerQuadruple (3 * w + 1) (sqsTripleSubTwoBlocks B) := by
  have hcard : Fintype.card (Option (Fin w × ZMod 3)) = 3 * w + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm w 3]
  refine isSteinerQuadruple_of_card_le_and_exists_block hcard
    (fun _ hγ ↦ card_block_sqsTripleSubTwoBlocks hB hγ)
    (twentyFour_mul_card_sqsTripleSubTwoBlocks_le hB) ?_
  intro p q s hpq hps hqs
  have hvert_mem : ∀ x : Fin w,
      ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3))) ∈
        sqsTripleSubTwoBlocks B := fun x ↦ by
    rw [sqsTripleSubTwoBlocks_def, mem_union, mem_union]
    exact Or.inl (Or.inl (mem_image_of_mem _ (mem_univ x)))
  have hsome_mem_vert : ∀ (x : Fin w) (i : ZMod 3),
      some (x, i) ∈
        ({none, some (x, 0), some (x, 1), some (x, 2)} : Finset (Option (Fin w × ZMod 3))) := by
    intro x i
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp
  have hinf_pair : ∀ (x y : Fin w) (i j : ZMod 3), (x, i) ≠ (y, j) →
      ∃ γ ∈ sqsTripleSubTwoBlocks B, none ∈ γ ∧ some (x, i) ∈ γ ∧ some (y, j) ∈ γ := by
    intro x y i j hne
    by_cases hxy : x = y
    · subst hxy
      exact ⟨{none, some (x, 0), some (x, 1), some (x, 2)}, hvert_mem x,
        by simp, hsome_mem_vert x i, hsome_mem_vert x j⟩
    · obtain ⟨β, ⟨hβ, hnone, hxβ, hyβ⟩, _⟩ := hB.existsUnique_block
        (Option.some_ne_none x).symm (Option.some_ne_none y).symm
        ((Option.some_injective _).ne hxy)
      refine exists_plug_cover hB hβ hnone (Option.some_ne_none _).symm
        (Option.some_ne_none _).symm ((Option.some_injective _).ne hne) (by simp)
        (fun x' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hxβ)
        (fun y' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hyβ)
        fun ⟨z, _, hxz, hyz⟩ ↦ hxy ((fst_eq_of_mem_vert hxz).trans (fst_eq_of_mem_vert hyz).symm)
  cases p with
  | none =>
    cases q with
    | none => exact absurd rfl hpq
    | some xi =>
      cases s with
      | none => exact absurd rfl hps
      | some yj => exact hinf_pair xi.1 yj.1 xi.2 yj.2 (fun h ↦ hqs (congrArg some h))
  | some xi =>
    cases q with
    | none =>
      cases s with
      | none => exact absurd rfl hqs
      | some yj =>
        obtain ⟨γ, hγ, hn, hx, hy⟩ := hinf_pair xi.1 yj.1 xi.2 yj.2 (fun h ↦ hps (congrArg some h))
        exact ⟨γ, hγ, hx, hn, hy⟩
    | some yj =>
      cases s with
      | none =>
        obtain ⟨γ, hγ, hn, hx, hy⟩ := hinf_pair xi.1 yj.1 xi.2 yj.2 (fun h ↦ hpq (congrArg some h))
        exact ⟨γ, hγ, hx, hy, hn⟩
      | some zk =>
        rcases xi with ⟨x, i⟩
        rcases yj with ⟨y, j⟩
        rcases zk with ⟨z, k⟩
        by_cases h12 : x = y
        · subst h12
          by_cases h13 : x = z
          · subst h13
            exact ⟨{none, some (x, 0), some (x, 1), some (x, 2)}, hvert_mem x,
              hsome_mem_vert x i, hsome_mem_vert x j, hsome_mem_vert x k⟩
          · obtain ⟨β, ⟨hβ, hnone, hxβ, hzβ⟩, _⟩ := hB.existsUnique_block
              (Option.some_ne_none x).symm (Option.some_ne_none z).symm
              ((Option.some_injective _).ne h13)
            exact exists_plug_cover hB hβ hnone hpq hps hqs
              (fun x' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hxβ)
              (fun y' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hxβ)
              (fun z' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hzβ)
              fun ⟨u, hxu, _, hzu⟩ ↦
                h13 ((fst_eq_of_mem_vert hxu).trans (fst_eq_of_mem_vert hzu).symm)
        · by_cases h_two : x = z ∨ y = z
          · obtain ⟨β, ⟨hβ, hnone, hxβ, hyβ⟩, _⟩ := hB.existsUnique_block
              (Option.some_ne_none x).symm (Option.some_ne_none y).symm
              ((Option.some_injective _).ne h12)
            refine exists_plug_cover hB hβ hnone hpq hps hqs
              (fun x' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hxβ)
              (fun y' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hyβ)
              (fun z' _ h ↦ by
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h_two with rfl | rfl
                · exact h.1 ▸ hxβ
                · exact h.1 ▸ hyβ)
              fun ⟨u, hxu, hyu, _⟩ ↦
                h12 ((fst_eq_of_mem_vert hxu).trans (fst_eq_of_mem_vert hyu).symm)
          · push Not at h_two
            obtain ⟨β, ⟨hβ, hxβ, hyβ, hzβ⟩, _⟩ := hB.existsUnique_block
              ((Option.some_injective _).ne h12) ((Option.some_injective _).ne h_two.1)
              ((Option.some_injective _).ne h_two.2)
            by_cases hnone : none ∈ β
            · exact exists_plug_cover hB hβ hnone hpq hps hqs
                (fun x' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hxβ)
                (fun y' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hyβ)
                (fun z' _ h ↦ by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hzβ)
                fun ⟨u, hxu, hyu, _⟩ ↦
                  h12 ((fst_eq_of_mem_vert hxu).trans (fst_eq_of_mem_vert hyu).symm)
            · have hS4 : #(optSomePreimage β) = 4 := by
                have heq := image_some_optSomePreimage_of_notMem hnone
                have hc := congrArg card heq
                rwa [card_image_of_injective _ (Option.some_injective _),
                  hB.card_block hβ] at hc
              let f := (optSomePreimage β).orderEmbOfFin hS4
              have hxf : x ∈ (univ : Finset (Fin 4)).image f := by
                rw [image_orderEmbOfFin_univ]; exact mem_optSomePreimage_iff.mpr hxβ
              have hyf : y ∈ (univ : Finset (Fin 4)).image f := by
                rw [image_orderEmbOfFin_univ]; exact mem_optSomePreimage_iff.mpr hyβ
              have hzf : z ∈ (univ : Finset (Fin 4)).image f := by
                rw [image_orderEmbOfFin_univ]; exact mem_optSomePreimage_iff.mpr hzβ
              rcases mem_image.mp hxf with ⟨a, _, ha⟩
              rcases mem_image.mp hyf with ⟨b, _, hb⟩
              rcases mem_image.mp hzf with ⟨c, _, hc⟩
              have hab : a ≠ b := fun h ↦ h12 (ha ▸ hb ▸ congrArg f h)
              have hac : a ≠ c := fun h ↦ h_two.1 (ha ▸ hc ▸ congrArg f h)
              have hbc : b ≠ c := fun h ↦ h_two.2 (hb ▸ hc ▸ congrArg f h)
              let coord : Fin 4 → ZMod 3 := fun r ↦
                if r == a then i else if r == b then j else if r == c then k else -i - j - k
              have hsum0 : coord 0 + coord 1 + coord 2 + coord 3 = 0 :=
                zmod3_coord_sum_zero i j k hab hac hbc
              have h3eq : coord 3 = -coord 0 - coord 1 - coord 2 := by
                calc coord 3
                    = (coord 0 + coord 1 + coord 2 + coord 3) -
                        coord 0 - coord 1 - coord 2 := by ring
                  _ = -coord 0 - coord 1 - coord 2 := by rw [hsum0]; ring
              let idx : ZMod 3 × ZMod 3 × ZMod 3 := (coord 0, coord 1, coord 2)
              refine ⟨zmod3ZeroSumLift (optSomePreimage β) idx, ?_, ?_, ?_, ?_⟩
              · rw [sqsTripleSubTwoBlocks_def, mem_union, mem_union]
                exact Or.inr (mem_biUnion.mpr
                  ⟨β, mem_filter.mpr ⟨hβ, hnone⟩, mem_image_of_mem _ (mem_univ idx)⟩)
              · rw [zmod3ZeroSumLift_of_card_four hS4]
                simp only [idx, ← h3eq]
                have hca : coord a = i := by simp [coord]
                rw [← ha, ← hca]
                rcases fin4_cases a with rfl | rfl | rfl | rfl <;> simp [f]
              · rw [zmod3ZeroSumLift_of_card_four hS4]
                simp only [idx, ← h3eq]
                have hcb : coord b = j := by simp [coord, beq_iff_eq, hab.symm]
                rw [← hb, ← hcb]
                rcases fin4_cases b with rfl | rfl | rfl | rfl <;> simp [f]
              · rw [zmod3ZeroSumLift_of_card_four hS4]
                simp only [idx, ← h3eq]
                have hcc : coord c = k := by simp [coord, beq_iff_eq, hac.symm, hbc.symm]
                rw [← hc, ← hcc]
                rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [f]

/-- **Existence transfer `v ↦ 3 * v - 2` preserving `8`-point subdesign carriers**: if `4 ≤ v` and
`Fin v` admits an `SQS(v)` `B` (optionally with an `8`-point subdesign carrier), then
`Fin (3 * v - 2)` admits an `SQS(3 * v - 2)` preserving the existence of an `8`-point subdesign
carrier. -/
theorem exists_isSteinerQuadruple_three_mul_sub_two {v : ℕ} (hv : 4 ≤ v)
    {B : Finset (Finset (Fin v))} (hB : IsSteinerQuadruple v B) (P : Prop)
    (hsub : P → ∃ U : Finset (Fin v), #U = 8 ∧ IsSQSSubdesignCarrier B U) :
    ∃ B' : Finset (Finset (Fin (3 * v - 2))), IsSteinerQuadruple (3 * v - 2) B' ∧
      (P → ∃ U' : Finset (Fin (3 * v - 2)), #U' = 8 ∧ IsSQSSubdesignCarrier B' U') := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have heq_v : 3 * (w + 1) - 2 = 3 * w + 1 := by omega
  rw [heq_v]
  let e_in : Fin (w + 1) ≃ Option (Fin w) := finSuccEquiv w
  let B₀ : Finset (Finset (Option (Fin w))) :=
    B.map (Finset.mapEmbedding e_in.toEmbedding).toEmbedding
  have hB₀ : IsSteinerQuadruple (w + 1) B₀ := isSteinerQuadruple_map e_in hB
  have hcard_out : Fintype.card (Option (Fin w × ZMod 3)) = Fintype.card (Fin (3 * w + 1)) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin,
      mul_comm w 3]
  let e_out : Option (Fin w × ZMod 3) ≃ Fin (3 * w + 1) := Fintype.equivOfCardEq hcard_out
  let B_mid := sqsTripleSubTwoBlocks B₀
  have hB_mid : IsSteinerQuadruple (3 * w + 1) B_mid :=
    IsSteinerQuadruple.isSteinerQuadruple_sqsTripleSubTwoBlocks hB₀
  refine ⟨B_mid.map (Finset.mapEmbedding e_out.toEmbedding).toEmbedding,
    isSteinerQuadruple_map e_out hB_mid, fun hP ↦ ?_⟩
  obtain ⟨U, hU8, hU_sub⟩ := hsub hP
  have hU₀_sub : IsSQSSubdesignCarrier B₀ (U.map e_in.toEmbedding) :=
    (e_in.isSQSSubdesignCarrier_map_iff).mpr hU_sub
  have hmid_sub : IsSQSSubdesignCarrier B_mid
      ((U.map e_in.toEmbedding).map (sqsLevelZeroEmb w)) :=
    IsSteinerQuadruple.isSQSSubdesignCarrier_map_of_subset hB₀ hB_mid (sqsLevelZeroEmb w)
      (fun _ hβ ↦ map_sqsLevelZeroEmb_mem hB₀ hβ) hU₀_sub
  refine ⟨((U.map e_in.toEmbedding).map (sqsLevelZeroEmb w)).map e_out.toEmbedding, ?_,
    (e_out.isSQSSubdesignCarrier_map_iff).mpr hmid_sub⟩
  rw [card_map, card_map, card_map, hU8]

end TripleSubTwo

/-! ### Section 2: Explicit `1`-Factorizations for Even and Odd Components -/

section ExplicitOneFactors

private lemma two_mul_inv_odd (s : ℕ) :
    (2 : ZMod (2 * s + 1)) * ((s + 1 : ℕ) : ZMod (2 * s + 1)) = 1 := by
  have hn : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
  have hc : ((2 * (s + 1) : ℕ) : ZMod (2 * s + 1)) = (((2 * s + 1) + 1 : ℕ) : ZMod (2 * s + 1)) :=
    congrArg Nat.cast hn
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hc

private lemma zmod_odd_sub_ne_add {s : ℕ} (z : ZMod (2 * s + 1)) (d : Fin s) :
    z - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) ≠ z + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) := by
  intro heq
  let c : ZMod (2 * s + 1) := ((d.1 + 1 : ℕ) : ZMod (2 * s + 1))
  have h2c : (2 : ZMod (2 * s + 1)) * c = 0 := by
    calc (2 : ZMod (2 * s + 1)) * c
        = (z + c) - (z - c) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm
  have hc0 : c = 0 := by
    calc c = 1 * c := (one_mul c).symm
      _ = ((2 : ZMod (2 * s + 1)) * ((s + 1 : ℕ) : ZMod (2 * s + 1))) * c := by
          rw [two_mul_inv_odd s]
      _ = ((s + 1 : ℕ) : ZMod (2 * s + 1)) * ((2 : ZMod (2 * s + 1)) * c) := by ring
      _ = 0 := by rw [h2c, mul_zero]
  have hlt : d.1 + 1 < 2 * s + 1 := by have := d.2; omega
  have hval : c.val = d.1 + 1 := ZMod.val_natCast_of_lt hlt
  rw [hc0, ZMod.val_zero] at hval
  omega

private lemma exists_zmod_odd_chord {s : ℕ} {x y : ZMod (2 * s + 1)} (hxy : x ≠ y) :
    ∃ (z : ZMod (2 * s + 1)) (d : Fin s),
      ({x, y} : Finset (ZMod (2 * s + 1))) =
        {z - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)), z + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1))} := by
  let inv2 : ZMod (2 * s + 1) := ((s + 1 : ℕ) : ZMod (2 * s + 1))
  have h2 : (2 : ZMod (2 * s + 1)) * inv2 = 1 := two_mul_inv_odd s
  let z : ZMod (2 * s + 1) := inv2 * (x + y)
  let δ : ZMod (2 * s + 1) := inv2 * (y - x)
  have hz_sub : z - δ = x := by
    calc z - δ = (2 * inv2) * x := by dsimp only [z, δ]; ring
      _ = x := by rw [h2, one_mul]
  have hz_add : z + δ = y := by
    calc z + δ = (2 * inv2) * y := by dsimp only [z, δ]; ring
      _ = y := by rw [h2, one_mul]
  have hδ_ne : δ ≠ 0 := fun h0 ↦ hxy <| by
    rw [← hz_sub, ← hz_add, h0, sub_zero, add_zero]
  have hδ_pos : 0 < δ.val := Nat.pos_of_ne_zero fun hv ↦ hδ_ne ((ZMod.val_eq_zero δ).mp hv)
  have hδ_lt : δ.val < 2 * s + 1 := δ.val_lt
  by_cases hle : δ.val ≤ s
  · let d : Fin s := ⟨δ.val - 1, by omega⟩
    have hd_eq : ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) = δ := by
      have h1 : d.1 + 1 = δ.val := by dsimp only [d]; omega
      rw [h1, ZMod.natCast_zmod_val]
    exact ⟨z, d, by rw [hd_eq, hz_sub, hz_add]⟩
  · let m := 2 * s + 1 - δ.val
    let d : Fin s := ⟨m - 1, by omega⟩
    have hd_eq : ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) = -δ := by
      have h1 : d.1 + 1 = m := by dsimp only [d, m]; omega
      have hsum : m + δ.val = 2 * s + 1 := by dsimp only [m]; omega
      have hc : (m : ZMod (2 * s + 1)) + δ = 0 := by
        calc (m : ZMod (2 * s + 1)) + δ
            = (m : ZMod (2 * s + 1)) + (δ.val : ZMod (2 * s + 1)) := by rw [ZMod.natCast_zmod_val]
          _ = ((m + δ.val : ℕ) : ZMod (2 * s + 1)) := (Nat.cast_add m δ.val).symm
          _ = ((2 * s + 1 : ℕ) : ZMod (2 * s + 1)) := by rw [hsum]
          _ = 0 := ZMod.natCast_self (2 * s + 1)
      rw [h1, add_eq_zero_iff_eq_neg.mp hc]
    refine ⟨z, d, ?_⟩
    rw [hd_eq, sub_neg_eq_add, ← sub_eq_add_neg, hz_add, hz_sub, pair_comm]

private lemma exists_zmod_odd_step {s : ℕ} {x r : ZMod (2 * s + 1)} (hxr : x ≠ r) :
    ∃ d : Fin s, x ∈ ({r - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)),
      r + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1))} : Finset (ZMod (2 * s + 1))) := by
  let δ : ZMod (2 * s + 1) := x - r
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hxr
  have hδ_pos : 0 < δ.val := Nat.pos_of_ne_zero fun hv ↦ hδ0 ((ZMod.val_eq_zero δ).mp hv)
  have hδ_lt : δ.val < 2 * s + 1 := δ.val_lt
  by_cases hle : δ.val ≤ s
  · let d : Fin s := ⟨δ.val - 1, by omega⟩
    have hd_eq : ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) = δ := by
      have h1 : d.1 + 1 = δ.val := by dsimp only [d]; omega
      rw [h1, ZMod.natCast_zmod_val]
    exact ⟨d, by simp [hd_eq, δ]⟩
  · let m := 2 * s + 1 - δ.val
    let d : Fin s := ⟨m - 1, by omega⟩
    have hd_eq : ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)) = -δ := by
      have h1 : d.1 + 1 = m := by dsimp only [d, m]; omega
      have hsum : m + δ.val = 2 * s + 1 := by dsimp only [m]; omega
      have hc : (m : ZMod (2 * s + 1)) + δ = 0 := by
        calc (m : ZMod (2 * s + 1)) + δ
            = (m : ZMod (2 * s + 1)) + (δ.val : ZMod (2 * s + 1)) := by rw [ZMod.natCast_zmod_val]
          _ = ((m + δ.val : ℕ) : ZMod (2 * s + 1)) := (Nat.cast_add m δ.val).symm
          _ = ((2 * s + 1 : ℕ) : ZMod (2 * s + 1)) := by rw [hsum]
          _ = 0 := ZMod.natCast_self (2 * s + 1)
      rw [h1, add_eq_zero_iff_eq_neg.mp hc]
    have hrx : r - -δ = x := by dsimp only [δ]; ring
    exact ⟨d, by simp [hd_eq, hrx]⟩

/-- Standard circle `1`-factor `r` (`r : ZMod (2 * s + 1)`) of `K_{2 * (s + 1)}` on
`Option (ZMod (2 * s + 1))`. -/
def circleOneFactor (s : ℕ) (r : ZMod (2 * s + 1)) :
    Finset (Finset (Option (ZMod (2 * s + 1)))) :=
  insert {none, some r}
    ((univ : Finset (Fin s)).image fun d ↦
      {some (r - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1))),
       some (r + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)))})

/-- Explicit bijection `Option (ZMod (2 * s + 1)) ≃ ZMod (2 * (s + 1))`. -/
noncomputable def optionZModOddEquivZModEven (s : ℕ) :
    Option (ZMod (2 * s + 1)) ≃ ZMod (2 * (s + 1)) := by
  have : NeZero (2 * (s + 1)) := ⟨by omega⟩
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_option, ZMod.card, ZMod.card]
  omega

/-- Transported `1`-factor `r` (`r : Fin (2 * s + 1)`) of `K_{2 * (s + 1)}` on
`ZMod (2 * (s + 1))`. -/
noncomputable def zmodEvenOneFactor (s : ℕ) (r : Fin (2 * s + 1)) :
    Finset (Finset (ZMod (2 * (s + 1)))) :=
  (circleOneFactor s (r.1 : ZMod (2 * s + 1))).map
    (Finset.mapEmbedding (optionZModOddEquivZModEven s).toEmbedding).toEmbedding

/-- Each `1`-factor `Finset.zmodEvenOneFactor s r` has at most `s + 1` edges. -/
theorem card_zmodEvenOneFactor_le (s : ℕ) (r : Fin (2 * s + 1)) :
    #(zmodEvenOneFactor s r) ≤ s + 1 := by
  rw [zmodEvenOneFactor, card_map, circleOneFactor]
  calc #(insert _ ((univ : Finset (Fin s)).image _))
      ≤ #((univ : Finset (Fin s)).image _) + 1 := card_insert_le _ _
    _ ≤ #(univ : Finset (Fin s)) + 1 := Nat.add_le_add_right card_image_le 1
    _ = s + 1 := by simp

/-- Every edge in `Finset.zmodEvenOneFactor s r` has cardinality `2`. -/
theorem card_mem_zmodEvenOneFactor {s : ℕ} {r : Fin (2 * s + 1)}
    {e : Finset (ZMod (2 * (s + 1)))} (he : e ∈ zmodEvenOneFactor s r) : #e = 2 := by
  rw [zmodEvenOneFactor, mem_map] at he
  rcases he with ⟨e₀, he₀, rfl⟩
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
  rw [circleOneFactor, mem_insert] at he₀
  rcases he₀ with rfl | hchord
  · exact card_pair (Option.some_ne_none _).symm
  · rcases mem_image.mp hchord with ⟨d, _, rfl⟩
    exact card_pair ((Option.some_injective _).ne (zmod_odd_sub_ne_add _ d))

/-- Every `2`-element subset `{x, y}` (`x ≠ y`) of `ZMod (2 * (s + 1))` belongs to at least one
`Finset.zmodEvenOneFactor s r`. -/
theorem exists_mem_zmodEvenOneFactor {s : ℕ} {x y : ZMod (2 * (s + 1))} (hxy : x ≠ y) :
    ∃ r : Fin (2 * s + 1), ({x, y} : Finset (ZMod (2 * (s + 1)))) ∈ zmodEvenOneFactor s r := by
  let eqv := optionZModOddEquivZModEven s
  let p := eqv.symm x
  let q := eqv.symm y
  have hpq : p ≠ q := eqv.symm.injective.ne hxy
  have hpair_map : ∀ r₀ : ZMod (2 * s + 1),
      ({p, q} : Finset (Option (ZMod (2 * s + 1)))) ∈ circleOneFactor s r₀ →
      ∃ r : Fin (2 * s + 1), ({x, y} : Finset (ZMod (2 * (s + 1)))) ∈
        zmodEvenOneFactor s r := by
    intro r₀ hmem
    let r : Fin (2 * s + 1) := ⟨r₀.val, r₀.val_lt⟩
    have hr : (r.1 : ZMod (2 * s + 1)) = r₀ := by
      dsimp only [r]; exact ZMod.natCast_zmod_val r₀
    refine ⟨r, ?_⟩
    rw [zmodEvenOneFactor, hr, mem_map]
    refine ⟨{p, q}, hmem, ?_⟩
    simp [p, q, eqv]
  cases hp : p with
  | none =>
    cases hq : q with
    | none => exact absurd (hp.trans hq.symm) hpq
    | some z =>
      exact hpair_map z (by rw [hp, hq, circleOneFactor]; exact mem_insert_self _ _)
  | some u =>
    cases hq : q with
    | none =>
      refine hpair_map u ?_
      rw [hp, hq, pair_comm, circleOneFactor]
      exact mem_insert_self _ _
    | some v =>
      have huv : u ≠ v := fun h ↦ hpq (hp.trans (congrArg some h |>.trans hq.symm))
      obtain ⟨r₀, d, hpair⟩ := exists_zmod_odd_chord huv
      refine hpair_map r₀ ?_
      rw [hp, hq, circleOneFactor, mem_insert]
      right
      refine mem_image.mpr ⟨d, mem_univ d, ?_⟩
      have himg := congrArg (Finset.image some) hpair
      simpa using himg.symm

/-- Explicit `1`-factor `z` (`z : ZMod (2 * s + 1)`) on `ZMod (2 * s + 1) × ZMod 2`, combining the
vertical edge `{(z, 0), (z, 1)}` with the `2 * s` same-side chords
`{(z - d, e), (z + d, e)}` (`1 ≤ d ≤ s`, `e ∈ ZMod 2`). -/
def oddSymOneFactor (s : ℕ) (z : ZMod (2 * s + 1)) :
    Finset (Finset (ZMod (2 * s + 1) × ZMod 2)) :=
  insert {(z, 0), (z, 1)}
    (((univ : Finset (Fin s)) ×ˢ (univ : Finset (ZMod 2))).image fun de ↦
      {(z - ((de.1.1 + 1 : ℕ) : ZMod (2 * s + 1)), de.2),
       (z + ((de.1.1 + 1 : ℕ) : ZMod (2 * s + 1)), de.2)})

/-- Each `Finset.oddSymOneFactor s z` has cardinality at most `2 * s + 1`. -/
theorem card_oddSymOneFactor_le (s : ℕ) (z : ZMod (2 * s + 1)) :
    #(oddSymOneFactor s z) ≤ 2 * s + 1 := by
  rw [oddSymOneFactor]
  calc #(insert _ (((univ : Finset (Fin s)) ×ˢ (univ : Finset (ZMod 2))).image _))
      ≤ #(((univ : Finset (Fin s)) ×ˢ (univ : Finset (ZMod 2))).image _) + 1 := card_insert_le _ _
    _ ≤ #((univ : Finset (Fin s)) ×ˢ (univ : Finset (ZMod 2))) + 1 :=
        Nat.add_le_add_right card_image_le 1
    _ = s * 2 + 1 := by rw [card_product, card_univ, Fintype.card_fin, card_univ, ZMod.card]
    _ = 2 * s + 1 := by ring

/-- Every edge in `Finset.oddSymOneFactor s z` has cardinality `2`. -/
theorem card_mem_oddSymOneFactor {s : ℕ} {z : ZMod (2 * s + 1)}
    {e : Finset (ZMod (2 * s + 1) × ZMod 2)} (he : e ∈ oddSymOneFactor s z) : #e = 2 := by
  rw [oddSymOneFactor, mem_insert] at he
  rcases he with rfl | hchord
  · exact card_pair (by simp [(by decide : (0 : ZMod 2) ≠ 1)])
  · rcases mem_image.mp hchord with ⟨⟨d, eps⟩, _, rfl⟩
    refine card_pair fun heq ↦ zmod_odd_sub_ne_add z d (congrArg Prod.fst heq)

/-- At `z = 0`, `{(0, 0), (0, 1)}` belongs to `Finset.oddSymOneFactor s 0`. -/
@[simp]
theorem zero_vert_mem_oddSymOneFactor (s : ℕ) :
    ({((0 : ZMod (2 * s + 1)), (0 : ZMod 2)), (0, 1)} :
      Finset (ZMod (2 * s + 1) × ZMod 2)) ∈ oddSymOneFactor s 0 := by
  rw [oddSymOneFactor]
  exact mem_insert_self _ _

/-- Every vertical pair `{(x, 0), (x, 1)}` lies in `Finset.oddSymOneFactor s x`. -/
theorem exists_mem_oddSymOneFactor_vert (s : ℕ) (x : ZMod (2 * s + 1)) :
    ∃ z : ZMod (2 * s + 1),
      ({(x, (0 : ZMod 2)), (x, 1)} : Finset (ZMod (2 * s + 1) × ZMod 2)) ∈
        oddSymOneFactor s z :=
  ⟨x, mem_insert_self _ _⟩

/-- Every same-side pair `{(x, eps), (y, eps)}` (`x ≠ y`) lies in some `Finset.oddSymOneFactor s z`.
-/
theorem exists_mem_oddSymOneFactor_same {s : ℕ} {x y : ZMod (2 * s + 1)} (hxy : x ≠ y)
    (eps : ZMod 2) :
    ∃ z : ZMod (2 * s + 1),
      ({(x, eps), (y, eps)} : Finset (ZMod (2 * s + 1) × ZMod 2)) ∈ oddSymOneFactor s z := by
  obtain ⟨z, d, hpair⟩ := exists_zmod_odd_chord hxy
  refine ⟨z, ?_⟩
  rw [oddSymOneFactor, mem_insert]
  right
  refine mem_image.mpr ⟨(d, eps), mem_product.mpr ⟨mem_univ d, mem_univ eps⟩, ?_⟩
  have himg := congrArg (Finset.image (fun w ↦ (w, eps))) hpair
  simpa using himg.symm

/-- Every vertex `x : ZMod (2 * (s + 1))` belongs to at least one edge of
`Finset.zmodEvenOneFactor s r`. -/
theorem exists_mem_zmodEvenOneFactor_of_point (s : ℕ) (r : Fin (2 * s + 1))
    (x : ZMod (2 * (s + 1))) :
    ∃ e ∈ zmodEvenOneFactor s r, x ∈ e := by
  let eqv := optionZModOddEquivZModEven s
  let r₀ : ZMod (2 * s + 1) := (r.1 : ZMod (2 * s + 1))
  cases hp : eqv.symm x with
  | none =>
    refine ⟨({none, some r₀} : Finset _).map eqv.toEmbedding, ?_, ?_⟩
    · rw [zmodEvenOneFactor, mem_map]
      exact ⟨{none, some r₀}, by rw [circleOneFactor]; exact mem_insert_self _ _, rfl⟩
    · rw [mem_map]
      exact ⟨none, by simp, by simp [← hp, eqv]⟩
  | some u =>
    by_cases hur : u = r₀
    · refine ⟨({none, some r₀} : Finset _).map eqv.toEmbedding, ?_, ?_⟩
      · rw [zmodEvenOneFactor, mem_map]
        exact ⟨{none, some r₀}, by rw [circleOneFactor]; exact mem_insert_self _ _, rfl⟩
      · rw [mem_map]
        exact ⟨some r₀, by simp, by simp [← hur, ← hp, eqv]⟩
    · obtain ⟨d, hd_mem⟩ := exists_zmod_odd_step hur
      let e₀ : Finset (Option (ZMod (2 * s + 1))) :=
        {some (r₀ - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1))),
         some (r₀ + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)))}
      refine ⟨e₀.map eqv.toEmbedding, ?_, ?_⟩
      · rw [zmodEvenOneFactor, mem_map]
        refine ⟨e₀, ?_, rfl⟩
        rw [circleOneFactor]
        exact mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ d, rfl⟩)
      · rw [mem_map]
        refine ⟨some u, ?_, by simp [← hp, eqv]⟩
        rcases mem_insert.mp hd_mem with rfl | h2
        · simp [e₀]
        · simp [e₀, mem_singleton.mp h2]

/-- Every vertex `p : ZMod (2 * s + 1) × ZMod 2` belongs to at least one edge of
`Finset.oddSymOneFactor s z`. -/
theorem exists_mem_oddSymOneFactor_of_point (s : ℕ) (z : ZMod (2 * s + 1))
    (p : ZMod (2 * s + 1) × ZMod 2) :
    ∃ e ∈ oddSymOneFactor s z, p ∈ e := by
  have hz2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases p with ⟨x, eps⟩
  by_cases hxz : x = z
  · subst hxz
    refine ⟨{(x, 0), (x, 1)}, by rw [oddSymOneFactor]; exact mem_insert_self _ _, ?_⟩
    rcases hz2 eps with rfl | rfl <;> simp
  · obtain ⟨d, hd_mem⟩ := exists_zmod_odd_step hxz
    refine ⟨{(z - ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)), eps),
        (z + ((d.1 + 1 : ℕ) : ZMod (2 * s + 1)), eps)}, ?_, ?_⟩
    · rw [oddSymOneFactor]
      exact mem_insert_of_mem
        (mem_image.mpr ⟨(d, eps), mem_product.mpr ⟨mem_univ d, mem_univ eps⟩, rfl⟩)
    · rcases mem_insert.mp hd_mem with rfl | h2
      · simp
      · simp [mem_singleton.mp h2]

end ExplicitOneFactors

end Finset
