module

public import PaperLib.Combinatorics.BlockDesign.QuadrupleSubTwo

/-!
# General `(v, u) ↦ 3v - 2u` Tripling Construction for Steiner Quadruple Systems

Lenz's general recursive subdesign-tripling construction `(v, u) ↦ 3 * v - 2 * u` for Steiner
quadruple systems (`PaperLib.BlockDesign.IsSteinerQuadruple`) when `u = 2 * (h₀ + 1)` is
positive even and `v - u = 2 * (3 * k + h₀ + 1)` satisfies `v - 2 * u = 6 * k`, proved
completely under standard Lean axioms:

1. **Wrap-Free Coset and Bipartite Shift Pairing (`Finset.cosetPairNat`)**:
   explicit natural-number bijection pairing `3 * k` `0`-cosets and `3 * k` `1`-cosets in
   `ZMod (M + 1) × ZMod 2` (`M ≥ 3 * k`, or `M ≥ 3 * k + 1` with unit shift) with the `2 * k`
   bipartite `1`-factors of nonzero step `±1, ..., ±k` across the three levels of `ZMod 3`.
2. **Residual `1`-Factor Packs (`Finset.ResidualFactorPack`)**:
   unified spanning `1`-factor decomposition of the remaining `2 * (M + 1) - 1 - 2 * k` `1`-factors
   of `K_{2 * (M + 1)}` on `ZMod (M + 1) × ZMod 2` in both the even-`m` and odd-`m` regimes.
3. **General `(v, u) ↦ 3 * v - 2 * u` Block Family (`Finset.sqsGeneralTriplingBlocks`)**:
   explicit block family on `Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)` together with
   `Finset.isSteinerQuadruple_sqsGeneralTriplingBlocks`.

## Main declarations

- `Finset.cosetPairNat`, `Finset.sqsUsedCosets`: wrap-free coset pairing and shifted coset subset.
- `Finset.ResidualFactorPack`, `Finset.evenResidualFactorPack`, `Finset.oddResidualFactorPack`,
  `Finset.anyResidualFactorPack`: residual `1`-factor packages for both parities of `M + 1`.
- `Finset.sqsGeneralTriplingBlocks`, `Finset.isSteinerQuadruple_sqsGeneralTriplingBlocks`: general
  `(v, u) ↦ 3 * v - 2 * u` block family and `SQS` theorem.
-/

@[expose] public section

namespace Finset

open PaperLib.BlockDesign

/-! ### Section 1: Wrap-Free Coset Pairing and Residual `1`-Factor Packs -/

section CosetPairingAndPacks

/-- Wrap-free natural-number coset pairing `(s₀, posSgn, t₀)` for `i : Fin 3` and `r : Fin k`,
covering `3 * k` distinct `0`-cosets in `0 .. 3 * k - 1` and `3 * k` distinct `1`-cosets in
`(0 .. 3 * k) \ {2 * k + k / 2}`. -/
def cosetPairNat (k : ℕ) (i : Fin 3) (r : Fin k) : ℕ × Bool × ℕ :=
  if i.1 = 0 then
    (r.1, true, 2 * r.1 + 1)
  else if i.1 = 1 then
    (2 * k - 1 - r.1, false, 2 * k - 2 - 2 * r.1)
  else
    let q := k - 1 - r.1
    let a := q / 2
    if q % 2 = 0 then
      (2 * k + a, true, 3 * k - a)
    else
      (2 * k + (k - 1 - a), false, 2 * k + a)

private lemma cosetPairNat_bounds (k : ℕ) (i : Fin 3) (r : Fin k) :
    let p := cosetPairNat k i r
    p.1 < 3 * k ∧ p.2.2 ≤ 3 * k ∧
      (if p.2.1 then p.1 + (r.1 + 1) = p.2.2 else p.2.2 + (r.1 + 1) = p.1) := by
  have hr : r.1 < k := r.2
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
  dsimp only
  rcases hi with h0 | h1 | h2
  · simp only [cosetPairNat, h0, ↓reduceIte]
    omega
  · simp only [cosetPairNat, h1, (by decide : (1 : ℕ) ≠ 0), Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [cosetPairNat, h2, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
    by_cases hq : (k - 1 - r.1) % 2 = 0
    · simp only [hq, ↓reduceIte]
      omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma cosetPairNat_fst_injective (k : ℕ) :
    Function.Injective (fun ir : Fin 3 × Fin k ↦ (cosetPairNat k ir.1 ir.2).1) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
  have hr₁ := r₁.2
  have hr₂ := r₂.2
  dsimp only [cosetPairNat] at heq
  fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at heq ⊢ <;>
    simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      ↓reduceIte] at heq
  · exact congrArg _ (Fin.ext heq)
  · omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> exact congrArg _ (Fin.ext (by omega))

private lemma cosetPairNat_thd_injective (k : ℕ) :
    Function.Injective (fun ir : Fin 3 × Fin k ↦ (cosetPairNat k ir.1 ir.2).2.2) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
  have hr₁ := r₁.2
  have hr₂ := r₂.2
  dsimp only [cosetPairNat] at heq
  fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at heq ⊢ <;>
    simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      ↓reduceIte] at heq
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> omega
  · split_ifs at heq <;> dsimp only at heq <;> exact congrArg _ (Fin.ext (by omega))

/-- Used coset subset of `ZMod (M + 1) × ZMod 2` of cardinality `6 * k` shifted by `sh : ℕ`. -/
def sqsUsedCosets (M k sh : ℕ) : Finset (ZMod (M + 1) × ZMod 2) :=
  ((univ : Finset (Fin 3 × Fin k)).image fun ir ↦
    ((((cosetPairNat k ir.1 ir.2).1 + sh : ℕ) : ZMod (M + 1)), (0 : ZMod 2))) ∪
  ((univ : Finset (Fin 3 × Fin k)).image fun ir ↦
    ((((cosetPairNat k ir.1 ir.2).2.2 + sh : ℕ) : ZMod (M + 1)), (1 : ZMod 2)))

/-- When `3 * k + sh ≤ M`, `Finset.sqsUsedCosets M k sh` has cardinality `6 * k`. -/
theorem card_sqsUsedCosets_eq {M k sh : ℕ} (hbound : 3 * k + sh ≤ M) :
    #(sqsUsedCosets M k sh) = 6 * k := by
  rw [sqsUsedCosets, card_union_of_disjoint]
  · have hinj0 : Function.Injective (fun ir : Fin 3 × Fin k ↦
        ((((cosetPairNat k ir.1 ir.2).1 + sh : ℕ) : ZMod (M + 1)), (0 : ZMod 2))) := by
      intro a b hab
      simp only [Prod.mk.injEq, and_true] at hab
      have ha : (cosetPairNat k a.1 a.2).1 + sh < M + 1 := by
        have := (cosetPairNat_bounds k a.1 a.2).1; omega
      have hb : (cosetPairNat k b.1 b.2).1 + sh < M + 1 := by
        have := (cosetPairNat_bounds k b.1 b.2).1; omega
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      exact cosetPairNat_fst_injective k (by dsimp only; omega)
    have hinj1 : Function.Injective (fun ir : Fin 3 × Fin k ↦
        ((((cosetPairNat k ir.1 ir.2).2.2 + sh : ℕ) : ZMod (M + 1)), (1 : ZMod 2))) := by
      intro a b hab
      simp only [Prod.mk.injEq, and_true] at hab
      have ha : (cosetPairNat k a.1 a.2).2.2 + sh < M + 1 := by
        have := (cosetPairNat_bounds k a.1 a.2).2.1; omega
      have hb : (cosetPairNat k b.1 b.2).2.2 + sh < M + 1 := by
        have := (cosetPairNat_bounds k b.1 b.2).2.1; omega
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      exact cosetPairNat_thd_injective k (by dsimp only; omega)
    rw [card_image_of_injective _ hinj0, card_image_of_injective _ hinj1, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · rw [disjoint_left]
    rintro p hp0 hp1
    rcases mem_image.mp hp0 with ⟨_, _, rfl⟩
    rcases mem_image.mp hp1 with ⟨_, _, heq⟩
    have h01 : (1 : ZMod 2) = 0 := congrArg Prod.snd heq
    exact absurd h01 (by decide)

/-- Under unit shift `sh = 1` (`3 * k + 1 ≤ M`), neither `(0, 0)` nor `(0, 1)` belongs to
`Finset.sqsUsedCosets M k 1`. -/
theorem zero_notMem_sqsUsedCosets_of_shift_one {M k : ℕ} (hbound : 3 * k + 1 ≤ M)
    (eps : ZMod 2) : ((0 : ZMod (M + 1)), eps) ∉ sqsUsedCosets M k 1 := by
  rw [sqsUsedCosets, mem_union]
  rintro (h0 | h1)
  · rcases mem_image.mp h0 with ⟨ir, _, heq⟩
    have hv := congrArg (fun p ↦ p.1.val) heq
    have hlt : (cosetPairNat k ir.1 ir.2).1 + 1 < M + 1 := by
      have := (cosetPairNat_bounds k ir.1 ir.2).1; omega
    simp only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  · rcases mem_image.mp h1 with ⟨ir, _, heq⟩
    have hv := congrArg (fun p ↦ p.1.val) heq
    have hlt : (cosetPairNat k ir.1 ir.2).2.2 + 1 < M + 1 := by
      have := (cosetPairNat_bounds k ir.1 ir.2).2.1; omega
    simp only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega

/-- Bipartite shift predicate on unordered pairs of `ZMod (M + 1) × ZMod 2`: `{p, q}` is a
bipartite edge of step `± (r + 1)` (`r : Fin k`). -/
def IsUsedBipartitePair (M k : ℕ) (p q : ZMod (M + 1) × ZMod 2) : Prop :=
  ∃ (x : ZMod (M + 1)) (r : Fin k) (posSgn : Bool),
    let c : ZMod (M + 1) :=
      if posSgn then ((r.1 + 1 : ℕ) : ZMod (M + 1)) else -((r.1 + 1 : ℕ) : ZMod (M + 1))
    ({p, q} : Finset (ZMod (M + 1) × ZMod 2)) = {(x, 0), (x + c, 1)}

/-- Bundle of spanning `1`-factors on `ZMod (M + 1) × ZMod 2` covering all pairs outside the
`2 * k` bipartite shifts `±1, ..., ±k`. -/
structure ResidualFactorPack (M k : ℕ) where
  /-- Family of `1`-factors, each a `Finset` of `2`-element subsets of `ZMod (M + 1) × ZMod 2`. -/
  factors : Finset (Finset (Finset (ZMod (M + 1) × ZMod 2)))
  /-- Upper bound `2 * (M + 1) - 1 - 2 * k` on the number of `1`-factors. -/
  card_factors_le : #factors ≤ 2 * (M + 1) - 1 - 2 * k
  /-- Each `1`-factor has at most `M + 1` edges. -/
  card_factor_le : ∀ F ∈ factors, #F ≤ M + 1
  /-- Every edge in every `1`-factor has cardinality `2`. -/
  card_edge : ∀ F ∈ factors, ∀ e ∈ F, #e = 2
  /-- Every `1`-factor spans every vertex of `ZMod (M + 1) × ZMod 2`. -/
  spanning : ∀ F ∈ factors, ∀ p : ZMod (M + 1) × ZMod 2, ∃ e ∈ F, p ∈ e
  /-- Every distinct pair `{p, q}` is either a used bipartite shift or lies in some `F ∈ factors`.
  -/
  cover : ∀ p q : ZMod (M + 1) × ZMod 2, p ≠ q →
    IsUsedBipartitePair M k p q ∨
      ∃ F ∈ factors, ({p, q} : Finset (ZMod (M + 1) × ZMod 2)) ∈ F

/-- Used nonzero shifts `{±1, ..., ±k}` in `ZMod (M + 1)`. -/
def sqsUsedShifts (M k : ℕ) : Finset (ZMod (M + 1)) :=
  ((univ : Finset (Fin k)).image fun r ↦ ((r.1 + 1 : ℕ) : ZMod (M + 1))) ∪
    ((univ : Finset (Fin k)).image fun r ↦ -((r.1 + 1 : ℕ) : ZMod (M + 1)))

/-- When `2 * k ≤ M`, `Finset.sqsUsedShifts M k` has cardinality `2 * k` and avoids `0`. -/
lemma card_sqsUsedShifts_and_zero_notMem {M k : ℕ} (h2k : 2 * k ≤ M) :
    #(sqsUsedShifts M k) = 2 * k ∧ (0 : ZMod (M + 1)) ∉ sqsUsedShifts M k := by
  have val_pos_shift : ∀ r : Fin k, (((r.1 + 1 : ℕ) : ZMod (M + 1))).val = r.1 + 1 := by
    intro r
    exact ZMod.val_natCast_of_lt (by have := r.2; omega)
  have val_neg_shift : ∀ r : Fin k, (-(((r.1 + 1 : ℕ) : ZMod (M + 1)))).val =
      (M + 1) - (r.1 + 1) := by
    intro r
    have hr := r.2
    have hsum : ((M + 1) - (r.1 + 1)) + (r.1 + 1) = M + 1 := by omega
    have hc : (((M + 1) - (r.1 + 1) : ℕ) : ZMod (M + 1)) + ((r.1 + 1 : ℕ) : ZMod (M + 1)) = 0 := by
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    rw [← add_eq_zero_iff_eq_neg.mp hc]
    exact ZMod.val_natCast_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · rw [sqsUsedShifts, card_union_of_disjoint]
    · have hinj1 : Function.Injective (fun r : Fin k ↦ ((r.1 + 1 : ℕ) : ZMod (M + 1))) := by
        intro a b hab
        have hv := congrArg ZMod.val hab
        rw [val_pos_shift a, val_pos_shift b] at hv
        exact Fin.ext (by omega)
      have hinj2 : Function.Injective (fun r : Fin k ↦ -((r.1 + 1 : ℕ) : ZMod (M + 1))) := by
        intro a b hab
        exact hinj1 (neg_inj.mp hab)
      rw [card_image_of_injective _ hinj1, card_image_of_injective _ hinj2, card_univ,
        Fintype.card_fin]
      ring
    · rw [disjoint_left]
      rintro c hc1 hc2
      rcases mem_image.mp hc1 with ⟨r₁, _, rfl⟩
      rcases mem_image.mp hc2 with ⟨r₂, _, heq⟩
      have hv := congrArg ZMod.val heq
      rw [val_neg_shift r₂, val_pos_shift r₁] at hv
      have := r₁.2; have := r₂.2; omega
  · rw [sqsUsedShifts, mem_union]
    rintro (h1 | h2)
    · rcases mem_image.mp h1 with ⟨r, _, heq⟩
      have hv := congrArg ZMod.val heq
      rw [val_pos_shift r, ZMod.val_zero] at hv
      omega
    · rcases mem_image.mp h2 with ⟨r, _, heq⟩
      have hv := congrArg ZMod.val heq
      rw [val_neg_shift r, ZMod.val_zero] at hv
      have := r.2; omega

/-- Bipartite `1`-factor `{(x, 0), (x + c, 1)}` of shift `c : ZMod (M + 1)`. -/
def sqsBipOneFactor (M : ℕ) (c : ZMod (M + 1)) : Finset (Finset (ZMod (M + 1) × ZMod 2)) :=
  (univ : Finset (ZMod (M + 1))).image fun x ↦ {(x, 0), (x + c, 1)}

private lemma zmod2_dich : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

/-- Size, edge-size, and spanning properties of `Finset.sqsBipOneFactor`. -/
lemma sqsBipOneFactor_props (M : ℕ) (c : ZMod (M + 1)) :
    #(sqsBipOneFactor M c) ≤ M + 1 ∧
      (∀ e ∈ sqsBipOneFactor M c, #e = 2) ∧
      (∀ p : ZMod (M + 1) × ZMod 2, ∃ e ∈ sqsBipOneFactor M c, p ∈ e) := by
  refine ⟨card_image_le.trans (by rw [card_univ, ZMod.card]), ?_, ?_⟩
  · intro e he
    rcases mem_image.mp he with ⟨x, _, rfl⟩
    exact card_pair (by simp [(by decide : (0 : ZMod 2) ≠ 1)])
  · rintro ⟨x, eps⟩
    rcases zmod2_dich eps with rfl | rfl
    · exact ⟨{(x, 0), (x + c, 1)}, mem_image_of_mem _ (mem_univ x), by simp⟩
    · refine ⟨{(x - c, 0), (x - c + c, 1)}, mem_image_of_mem _ (mem_univ (x - c)), ?_⟩
      simp [sub_add_cancel]

/-- Every bipartite edge `{(x, 0), (y, 1)}` is either a used shift or lies in an unused
`Finset.sqsBipOneFactor`. -/
lemma bipartite_cover_or_unused {M k : ℕ} (x y : ZMod (M + 1)) :
    IsUsedBipartitePair M k (x, 0) (y, 1) ∨
      (y - x ∈ (univ : Finset (ZMod (M + 1))) \ sqsUsedShifts M k ∧
        ({(x, (0 : ZMod 2)), (y, 1)} : Finset (ZMod (M + 1) × ZMod 2)) ∈
          sqsBipOneFactor M (y - x)) := by
  have hxy : x + (y - x) = y := by ring
  by_cases hmem : y - x ∈ sqsUsedShifts M k
  · left
    rw [sqsUsedShifts, mem_union] at hmem
    rcases hmem with hp | hn
    · rcases mem_image.mp hp with ⟨r, _, hr⟩
      refine ⟨x, r, true, ?_⟩
      simp only [↓reduceIte]
      rw [hr, hxy]
    · rcases mem_image.mp hn with ⟨r, _, hr⟩
      refine ⟨x, r, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr, hxy]
  · right
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, hmem⟩, ?_⟩
    rw [sqsBipOneFactor]
    exact mem_image.mpr ⟨x, mem_univ x, by rw [hxy]⟩

/-- Residual `1`-factor pack when `M + 1 = 2 * (s + 1)` is even (`2 * k ≤ 2 * s + 1`). -/
noncomputable def evenResidualFactorPack {s k : ℕ}
    (h2k : 2 * k ≤ 2 * s + 1) : ResidualFactorPack (2 * s + 1) k := by
  let hM : 2 * s + 1 + 1 = 2 * (s + 1) := by ring
  let eZ : ZMod (2 * (s + 1)) ≃ ZMod (2 * s + 1 + 1) := finCongr hM.symm
  let sameFactor : Fin (2 * s + 1) → Finset (Finset (ZMod (2 * s + 1 + 1) × ZMod 2)) := fun r ↦
    ((zmodEvenOneFactor s r).image fun d ↦ d.image fun x ↦ (eZ x, (0 : ZMod 2))) ∪
      ((zmodEvenOneFactor s r).image fun d ↦ d.image fun x ↦ (eZ x, (1 : ZMod 2)))
  let remShifts : Finset (ZMod (2 * s + 1 + 1)) := univ \ sqsUsedShifts (2 * s + 1) k
  refine
    { factors := (univ : Finset (Fin (2 * s + 1))).image sameFactor ∪
        remShifts.image (sqsBipOneFactor (2 * s + 1))
      card_factors_le := ?_
      card_factor_le := ?_
      card_edge := ?_
      spanning := ?_
      cover := ?_ }
  · have hsh := (card_sqsUsedShifts_and_zero_notMem h2k).1
    have hrem : #remShifts = (2 * s + 1 + 1) - 2 * k := by
      dsimp only [remShifts]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hsh]
    calc #((univ : Finset (Fin (2 * s + 1))).image sameFactor ∪
            remShifts.image (sqsBipOneFactor (2 * s + 1)))
        ≤ #((univ : Finset (Fin (2 * s + 1))).image sameFactor) +
            #(remShifts.image (sqsBipOneFactor (2 * s + 1))) := card_union_le _ _
      _ ≤ #(univ : Finset (Fin (2 * s + 1))) + #remShifts := add_le_add card_image_le card_image_le
      _ = (2 * s + 1) + ((2 * s + 1 + 1) - 2 * k) := by rw [card_univ, Fintype.card_fin, hrem]
      _ ≤ 2 * (2 * s + 1 + 1) - 1 - 2 * k := by omega
  · intro F hF
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨r, _, rfl⟩
      calc #(sameFactor r)
          ≤ #((zmodEvenOneFactor s r).image _) + #((zmodEvenOneFactor s r).image _) :=
            card_union_le _ _
        _ ≤ #(zmodEvenOneFactor s r) + #(zmodEvenOneFactor s r) :=
            add_le_add card_image_le card_image_le
        _ ≤ (s + 1) + (s + 1) :=
            add_le_add (card_zmodEvenOneFactor_le s r) (card_zmodEvenOneFactor_le s r)
        _ = 2 * s + 1 + 1 := by ring
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s + 1) c).1
  · intro F hF e he
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨r, _, rfl⟩
      simp only [sameFactor, mem_union, mem_image] at he
      rcases he with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · rw [card_image_of_injective _ (fun a b h ↦ eZ.injective (congrArg Prod.fst h))]
        exact card_mem_zmodEvenOneFactor hd
      · rw [card_image_of_injective _ (fun a b h ↦ eZ.injective (congrArg Prod.fst h))]
        exact card_mem_zmodEvenOneFactor hd
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s + 1) c).2.1 e he
  · intro F hF ⟨x, eps⟩
    rw [mem_union] at hF
    rcases hF with hsame | hbip
    · rcases mem_image.mp hsame with ⟨r, _, rfl⟩
      obtain ⟨d, hd, hxd⟩ := exists_mem_zmodEvenOneFactor_of_point s r (eZ.symm x)
      have hz2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
      rcases hz2 eps with rfl | rfl
      · refine ⟨d.image (fun y ↦ (eZ y, 0)),
          mem_union_left _ (mem_image_of_mem _ hd), ?_⟩
        exact mem_image.mpr ⟨eZ.symm x, hxd, by simp⟩
      · refine ⟨d.image (fun y ↦ (eZ y, 1)),
          mem_union_right _ (mem_image_of_mem _ hd), ?_⟩
        exact mem_image.mpr ⟨eZ.symm x, hxd, by simp⟩
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s + 1) c).2.2 (x, eps)
  · rintro ⟨x, e₁⟩ ⟨y, e₂⟩ hne
    have hz2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases hz2 e₁ with rfl | rfl <;> rcases hz2 e₂ with rfl | rfl
    · right
      have hxy : eZ.symm x ≠ eZ.symm y := fun h ↦ hne (Prod.ext (eZ.symm.injective h) rfl)
      obtain ⟨r, hr⟩ := exists_mem_zmodEvenOneFactor hxy
      refine ⟨sameFactor r, mem_union_left _ (mem_image_of_mem _ (mem_univ r)), ?_⟩
      refine mem_union_left _ (mem_image.mpr ⟨{eZ.symm x, eZ.symm y}, hr, ?_⟩)
      simp
    · rcases bipartite_cover_or_unused (k := k) x y with hused | ⟨hc, hmem⟩
      · exact Or.inl hused
      · exact Or.inr ⟨sqsBipOneFactor (2 * s + 1) (y - x),
          mem_union_right _ (mem_image_of_mem _ hc), hmem⟩
    · rcases bipartite_cover_or_unused (k := k) y x with hused | ⟨hc, hmem⟩
      · left
        rcases hused with ⟨x₀, r, sgn, hpair⟩
        exact ⟨x₀, r, sgn, by rwa [pair_comm]⟩
      · refine Or.inr ⟨sqsBipOneFactor (2 * s + 1) (x - y),
          mem_union_right _ (mem_image_of_mem _ hc), ?_⟩
        rwa [pair_comm]
    · right
      have hxy : eZ.symm x ≠ eZ.symm y := fun h ↦ hne (Prod.ext (eZ.symm.injective h) rfl)
      obtain ⟨r, hr⟩ := exists_mem_zmodEvenOneFactor hxy
      refine ⟨sameFactor r, mem_union_left _ (mem_image_of_mem _ (mem_univ r)), ?_⟩
      refine mem_union_right _ (mem_image.mpr ⟨{eZ.symm x, eZ.symm y}, hr, ?_⟩)
      simp

/-- Residual `1`-factor pack when `M + 1 = 2 * s + 1` is odd (`M = 2 * s`, `2 * k ≤ 2 * s`). -/
def oddResidualFactorPack {s k : ℕ} (h2k : 2 * k ≤ 2 * s) :
    ResidualFactorPack (2 * s) k := by
  let remShifts : Finset (ZMod (2 * s + 1)) :=
    ((univ : Finset (ZMod (2 * s + 1))).erase 0) \ sqsUsedShifts (2 * s) k
  refine
    { factors := (univ : Finset (ZMod (2 * s + 1))).image (oddSymOneFactor s) ∪
        remShifts.image (sqsBipOneFactor (2 * s))
      card_factors_le := ?_
      card_factor_le := ?_
      card_edge := ?_
      spanning := ?_
      cover := ?_ }
  · obtain ⟨hsh, h0_not⟩ := card_sqsUsedShifts_and_zero_notMem h2k
    have hsub : sqsUsedShifts (2 * s) k ⊆ (univ : Finset (ZMod (2 * s + 1))).erase 0 := by
      intro c hc
      exact mem_erase.mpr ⟨fun h0 ↦ h0_not (h0 ▸ hc), mem_univ c⟩
    have hrem : #remShifts = 2 * s - 2 * k := by
      dsimp only [remShifts]
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, hsh]
      omega
    calc #((univ : Finset (ZMod (2 * s + 1))).image (oddSymOneFactor s) ∪
            remShifts.image (sqsBipOneFactor (2 * s)))
        ≤ #((univ : Finset (ZMod (2 * s + 1))).image (oddSymOneFactor s)) +
            #(remShifts.image (sqsBipOneFactor (2 * s))) := card_union_le _ _
      _ ≤ #(univ : Finset (ZMod (2 * s + 1))) + #remShifts := add_le_add card_image_le card_image_le
      _ = (2 * s + 1) + (2 * s - 2 * k) := by rw [card_univ, ZMod.card, hrem]
      _ ≤ 2 * (2 * s + 1) - 1 - 2 * k := by omega
  · intro F hF
    rw [mem_union] at hF
    rcases hF with hsym | hbip
    · rcases mem_image.mp hsym with ⟨z, _, rfl⟩
      exact card_oddSymOneFactor_le s z
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s) c).1
  · intro F hF e he
    rw [mem_union] at hF
    rcases hF with hsym | hbip
    · rcases mem_image.mp hsym with ⟨z, _, rfl⟩
      exact card_mem_oddSymOneFactor he
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s) c).2.1 e he
  · intro F hF p
    rw [mem_union] at hF
    rcases hF with hsym | hbip
    · rcases mem_image.mp hsym with ⟨z, _, rfl⟩
      exact exists_mem_oddSymOneFactor_of_point s z p
    · rcases mem_image.mp hbip with ⟨c, _, rfl⟩
      exact (sqsBipOneFactor_props (2 * s) c).2.2 p
  · rintro ⟨x, e₁⟩ ⟨y, e₂⟩ hne
    have hz2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases hz2 e₁ with rfl | rfl <;> rcases hz2 e₂ with rfl | rfl
    · right
      have hxy : x ≠ y := fun h ↦ hne (Prod.ext h rfl)
      obtain ⟨z, hz⟩ := exists_mem_oddSymOneFactor_same hxy 0
      exact ⟨oddSymOneFactor s z, mem_union_left _ (mem_image_of_mem _ (mem_univ z)), hz⟩
    · by_cases hxy : x = y
      · subst hxy
        right
        obtain ⟨z, hz⟩ := exists_mem_oddSymOneFactor_vert s x
        exact ⟨oddSymOneFactor s z, mem_union_left _ (mem_image_of_mem _ (mem_univ z)), hz⟩
      · rcases bipartite_cover_or_unused (k := k) x y with hused | ⟨hc, hmem⟩
        · exact Or.inl hused
        · right
          rw [mem_sdiff] at hc
          have hne0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          exact ⟨sqsBipOneFactor (2 * s) (y - x),
            mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
              ⟨mem_erase.mpr ⟨hne0, mem_univ _⟩, hc.2⟩)), hmem⟩
    · by_cases hxy : y = x
      · subst hxy
        right
        obtain ⟨z, hz⟩ := exists_mem_oddSymOneFactor_vert s y
        refine ⟨oddSymOneFactor s z, mem_union_left _ (mem_image_of_mem _ (mem_univ z)), ?_⟩
        rwa [pair_comm]
      · rcases bipartite_cover_or_unused (k := k) y x with hused | ⟨hc, hmem⟩
        · left
          rcases hused with ⟨x₀, r, sgn, hpair⟩
          exact ⟨x₀, r, sgn, by rwa [pair_comm]⟩
        · right
          rw [mem_sdiff] at hc
          have hne0 : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          refine ⟨sqsBipOneFactor (2 * s) (x - y),
            mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
              ⟨mem_erase.mpr ⟨hne0, mem_univ _⟩, hc.2⟩)), ?_⟩
          rwa [pair_comm]
    · right
      have hxy : x ≠ y := fun h ↦ hne (Prod.ext h rfl)
      obtain ⟨z, hz⟩ := exists_mem_oddSymOneFactor_same hxy 1
      exact ⟨oddSymOneFactor s z, mem_union_left _ (mem_image_of_mem _ (mem_univ z)), hz⟩

/-- `Finset.oddSymOneFactor s 0` belongs to `(Finset.oddResidualFactorPack h2k).factors`. -/
@[simp]
theorem oddSymOneFactor_zero_mem_oddResidualFactorPack {s k : ℕ} (h2k : 2 * k ≤ 2 * s) :
    oddSymOneFactor s 0 ∈ (oddResidualFactorPack h2k).factors :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ 0))

/-- Residual `1`-factor pack for any `M, k` with `2 * k ≤ M`, dispatching on the parity of `M`. -/
noncomputable def anyResidualFactorPack (M k : ℕ) (h2k : 2 * k ≤ M) :
    ResidualFactorPack M k :=
  if hpar : M % 2 = 0 then
    have hMs : M = 2 * (M / 2) := by omega
    hMs ▸ oddResidualFactorPack (s := M / 2) (by omega)
  else
    have hMs : M = 2 * (M / 2) + 1 := by omega
    hMs ▸ evenResidualFactorPack (s := M / 2) (by omega)

end CosetPairingAndPacks

/-! ### Section 2: General `(v, u) ↦ 3v - 2u` Block Family and `SQS` Proof -/

section GeneralTripling

/-- Level-`i` embedding from `Fin u ⊕ (ZMod (M + 1) × ZMod 2)` into
`Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)`. -/
def sqsTriplingLevelEmb (u M : ℕ) (i : ZMod 3) :
    Fin u ⊕ (ZMod (M + 1) × ZMod 2) ↪ Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3) where
  toFun
    | Sum.inl a => Sum.inl a
    | Sum.inr p => Sum.inr (p, i)
  inj'
    | Sum.inl _, Sum.inl _, hxy => congrArg Sum.inl (Sum.inl.inj hxy)
    | Sum.inl _, Sum.inr _, hxy => nomatch hxy
    | Sum.inr _, Sum.inl _, hxy => nomatch hxy
    | Sum.inr _, Sum.inr _, hxy => congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj hxy)).1

/-- First paired coset-bipartite block constructor on `Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)`.
-/
def sqsTriplingCosetB1 {u M k sh : ℕ} (ir : Fin 3 × Fin k)
    (xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2)) :
    Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)) :=
  let cp := cosetPairNat k ir.1 ir.2
  let s : ZMod (M + 1) := ((cp.1 + sh : ℕ) : ZMod (M + 1))
  let c₁ : ZMod (M + 1) :=
    if cp.2.1 then ((ir.2.1 + 1 : ℕ) : ZMod (M + 1)) else -((ir.2.1 + 1 : ℕ) : ZMod (M + 1))
  let i : ZMod 3 := (ir.1.1 : ZMod 3)
  let x := xp.1
  let x₁ := xp.2.1
  let e₁ := xp.2.2
  {Sum.inr ((x, 0), i), Sum.inr ((x + c₁, 1), i),
   Sum.inr ((x₁, e₁), i + 1), Sum.inr ((s - x - x₁, -e₁), i + 2)}

/-- Second paired coset-bipartite block constructor on `Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)`.
-/
def sqsTriplingCosetB2 {u M k sh : ℕ} (ir : Fin 3 × Fin k)
    (xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2)) :
    Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)) :=
  let cp := cosetPairNat k ir.1 ir.2
  let s : ZMod (M + 1) := ((cp.1 + sh : ℕ) : ZMod (M + 1))
  let c₁ : ZMod (M + 1) :=
    if cp.2.1 then ((ir.2.1 + 1 : ℕ) : ZMod (M + 1)) else -((ir.2.1 + 1 : ℕ) : ZMod (M + 1))
  let i : ZMod 3 := (ir.1.1 : ZMod 3)
  let x := xp.1
  let x₁ := xp.2.1
  let e₁ := xp.2.2
  {Sum.inr ((x, 0), i), Sum.inr ((x - c₁, 1), i),
   Sum.inr ((x₁, e₁), i + 1), Sum.inr ((s - (x - c₁) - x₁, 1 - e₁), i + 2)}

/-- **General `(v, u) ↦ 3 * v - 2 * u` block family (`Finset.sqsGeneralTriplingBlocks`)** on
`Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)`. -/
def sqsGeneralTriplingBlocks {u M k : ℕ} (sh : ℕ)
    (B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2))))
    (cosetMap : Fin u → ZMod (M + 1) × ZMod 2)
    (pack : ResidualFactorPack M k) :
    Finset (Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))) :=
  let U_set : Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)) :=
    (univ : Finset (Fin u)).map Function.Embedding.inl
  let fam1U := (B₀.filter (· ⊆ U_set)).image fun β ↦ β.map (sqsTriplingLevelEmb u M 0)
  let fam1W := (univ : Finset (ZMod 3)).biUnion fun i ↦
    (B₀.filter (¬ · ⊆ U_set)).image fun β ↦ β.map (sqsTriplingLevelEmb u M i)
  let fam2 := ((univ : Finset (Fin u)) ×ˢ
      ((univ : Finset (ZMod (M + 1) × ZMod 2)) ×ˢ
        (univ : Finset (ZMod (M + 1) × ZMod 2)))).image fun apq ↦
    let a := apq.1
    let p₀ := apq.2.1
    let p₁ := apq.2.2
    let cs := cosetMap a
    ({Sum.inl a, Sum.inr (p₀, 0), Sum.inr (p₁, 1),
      Sum.inr ((cs.1 - p₀.1 - p₁.1, cs.2 - p₀.2 - p₁.2), 2)} :
      Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)))
  let fam3 := (univ : Finset (Fin 3 × Fin k)).biUnion fun ir ↦
    ((univ : Finset (ZMod (M + 1) × (ZMod (M + 1) × ZMod 2))).image
      (sqsTriplingCosetB1 (u := u) (sh := sh) ir)) ∪
    ((univ : Finset (ZMod (M + 1) × (ZMod (M + 1) × ZMod 2))).image
      (sqsTriplingCosetB2 (u := u) (sh := sh) ir))
  let fam4 := (univ : Finset (ZMod 3)).biUnion fun i ↦
    pack.factors.biUnion fun F ↦
      (F ×ˢ F).image fun ee ↦
        (ee.1.image fun p ↦ (Sum.inr (p, i) : Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))) ∪
          (ee.2.image fun q ↦ Sum.inr (q, i + 1))
  fam1U ∪ fam1W ∪ fam2 ∪ fam3 ∪ fam4

/-- Every level-`i` copy of a block `β ∈ B₀` belongs to `Finset.sqsGeneralTriplingBlocks`. -/
theorem level_mem_sqsGeneralTriplingBlocks {u M k sh : ℕ}
    {B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)))}
    {cosetMap : Fin u → ZMod (M + 1) × ZMod 2}
    {pack : ResidualFactorPack M k} (i : ZMod 3)
    {β : Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2))} (hβ : β ∈ B₀) :
    β.map (sqsTriplingLevelEmb u M i) ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack := by
  let U_set : Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)) :=
    (univ : Finset (Fin u)).map Function.Embedding.inl
  dsimp only [sqsGeneralTriplingBlocks]
  by_cases hsub : β ⊆ U_set
  · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)))
    have heq : β.map (sqsTriplingLevelEmb u M i) = β.map (sqsTriplingLevelEmb u M 0) := by
      ext q
      simp only [mem_map]
      refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
      rcases mem_map.mp (hsub hp) with ⟨a, _, rfl⟩
      rfl
    rw [heq]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hβ, hsub⟩)
  · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)))
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ (mem_filter.mpr ⟨hβ, hsub⟩)⟩

/-- Every `U`-coset transversal quadruple belongs to `Finset.sqsGeneralTriplingBlocks`. -/
theorem fam2_mem_sqsGeneralTriplingBlocks {u M k sh : ℕ}
    {B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)))}
    {cosetMap : Fin u → ZMod (M + 1) × ZMod 2}
    {pack : ResidualFactorPack M k}
    (a : Fin u) (p₀ p₁ : ZMod (M + 1) × ZMod 2) :
    ({Sum.inl a, Sum.inr (p₀, 0), Sum.inr (p₁, 1),
      Sum.inr (((cosetMap a).1 - p₀.1 - p₁.1, (cosetMap a).2 - p₀.2 - p₁.2), 2)} :
      Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))) ∈
      sqsGeneralTriplingBlocks sh B₀ cosetMap pack := by
  dsimp only [sqsGeneralTriplingBlocks]
  refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
  exact mem_image.mpr
    ⟨(a, p₀, p₁), mem_product.mpr ⟨mem_univ a, mem_product.mpr ⟨mem_univ p₀, mem_univ p₁⟩⟩, rfl⟩

/-- Every `2 + 2` residual `1`-factor quadruple belongs to `Finset.sqsGeneralTriplingBlocks`. -/
theorem fam4_mem_sqsGeneralTriplingBlocks {u M k sh : ℕ}
    {B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)))}
    {cosetMap : Fin u → ZMod (M + 1) × ZMod 2}
    {pack : ResidualFactorPack M k}
    (i : ZMod 3) {F : Finset (Finset (ZMod (M + 1) × ZMod 2))} (hF : F ∈ pack.factors)
    {e₁ e₂ : Finset (ZMod (M + 1) × ZMod 2)} (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) :
    ((e₁.image fun p ↦ (Sum.inr (p, i) : Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))) ∪
      (e₂.image fun q ↦ Sum.inr (q, i + 1))) ∈
      sqsGeneralTriplingBlocks sh B₀ cosetMap pack := by
  dsimp only [sqsGeneralTriplingBlocks]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
    mem_biUnion.mpr ⟨F, hF, mem_image.mpr ⟨(e₁, e₂), mem_product.mpr ⟨he₁, he₂⟩, rfl⟩⟩⟩)

private lemma zmod3_level_ne : ∀ i : ZMod 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide

private lemma four_distinct_levels_card {u M : ℕ} (p₀ p₁ : ZMod (M + 1) × ZMod 2)
    (hp : p₀ ≠ p₁) (q₁ q₂ : ZMod (M + 1) × ZMod 2) (i : ZMod 3) :
    #({Sum.inr (p₀, i), Sum.inr (p₁, i), Sum.inr (q₁, i + 1), Sum.inr (q₂, i + 2)} :
      Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))) = 4 := by
  obtain ⟨hi01, hi02, hi12⟩ := zmod3_level_ne i
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · simp [hi12]
  · simp [hi01, hi02]
  · simp [hp, hi01, hi02]

private lemma card_block_sqsGeneralTriplingBlocks {u M k sh : ℕ}
    {B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2)))}
    (hB₀ : IsSteinerQuadruple (u + 2 * (M + 1)) B₀)
    (cosetMap : Fin u → ZMod (M + 1) × ZMod 2)
    (pack : ResidualFactorPack M k)
    {γ : Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))}
    (hγ : γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack) : #γ = 4 := by
  simp only [sqsGeneralTriplingBlocks, mem_union] at hγ
  rcases hγ with (((h1U | h1W) | h2) | h3) | h4
  · rcases mem_image.mp h1U with ⟨β, hβ, rfl⟩
    rw [card_map]
    exact hB₀.card_block (mem_filter.mp hβ).1
  · rcases mem_biUnion.mp h1W with ⟨i, _, hi⟩
    rcases mem_image.mp hi with ⟨β, hβ, rfl⟩
    rw [card_map]
    exact hB₀.card_block (mem_filter.mp hβ).1
  · rcases mem_image.mp h2 with ⟨⟨a, p₀, p₁⟩, _, rfl⟩
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem, card_pair]
    · simp [(by decide : (1 : ZMod 3) ≠ 2)]
    · simp [(by decide : (0 : ZMod 3) ≠ 1), (by decide : (0 : ZMod 3) ≠ 2)]
  · rcases mem_biUnion.mp h3 with ⟨ir, _, hir⟩
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [mem_union] at hir
    rcases hir with hb1 | hb2
    · rcases mem_image.mp hb1 with ⟨xp, _, rfl⟩
      dsimp only [sqsTriplingCosetB1]
      exact four_distinct_levels_card _ _ (fun h ↦ h01 (congrArg Prod.snd h)) _ _ _
    · rcases mem_image.mp hb2 with ⟨xp, _, rfl⟩
      dsimp only [sqsTriplingCosetB2]
      exact four_distinct_levels_card _ _ (fun h ↦ h01 (congrArg Prod.snd h)) _ _ _
  · rcases mem_biUnion.mp h4 with ⟨i, _, hi⟩
    rcases mem_biUnion.mp hi with ⟨F, hF, hmem⟩
    rcases mem_image.mp hmem with ⟨⟨e₁, e₂⟩, hee, rfl⟩
    rw [mem_product] at hee
    obtain ⟨hi01, _, _⟩ := zmod3_level_ne i
    rw [card_union_of_disjoint]
    · rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        pack.card_edge F hF e₁ hee.1, pack.card_edge F hF e₂ hee.2]
    · rw [disjoint_left]
      rintro q hq1 hq2
      rcases mem_image.mp hq1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hq2 with ⟨_, _, heq⟩
      exact hi01 (Prod.mk.inj (Sum.inr.inj heq)).2.symm

private lemma twentyFour_mul_card_sqsGeneralTriplingBlocks_le {h₀ k sh : ℕ}
    {B₀ : Finset (Finset (Fin (2 * (h₀ + 1)) ⊕ (ZMod (3 * k + h₀ + 1) × ZMod 2)))}
    (hB₀ : IsSteinerQuadruple (2 * (h₀ + 1) + 2 * (3 * k + h₀ + 1)) B₀)
    (hU : IsSQSSubdesignCarrier B₀
      ((univ : Finset (Fin (2 * (h₀ + 1)))).map Function.Embedding.inl))
    (cosetMap : Fin (2 * (h₀ + 1)) → ZMod (3 * k + h₀ + 1) × ZMod 2)
    (pack : ResidualFactorPack (3 * k + h₀) k) :
    let u := 2 * (h₀ + 1)
    let m := 3 * k + h₀ + 1
    24 * #(sqsGeneralTriplingBlocks sh B₀ cosetMap pack) ≤
      (u + 6 * m) * (u + 6 * m - 1) * (u + 6 * m - 2) := by
  let u := 2 * (h₀ + 1)
  let M := 3 * k + h₀
  let m := M + 1
  let U_set : Finset (Fin u ⊕ (ZMod m × ZMod 2)) :=
    (univ : Finset (Fin u)).map Function.Embedding.inl
  have hU_card : #U_set = u := by rw [card_map, card_univ, Fintype.card_fin]
  have h24_B₀ : 24 * #B₀ = (u + 2 * m) * (u + 2 * m - 1) * (u + 2 * m - 2) :=
    hB₀.twentyFour_mul_card_eq
  have h24_BU : 24 * #(B₀.filter (· ⊆ U_set)) = u * (u - 1) * (u - 2) := by
    have h := IsSteinerQuadruple.twentyFour_mul_card_filter_subset_eq hB₀ hU
    rwa [hU_card] at h
  have hpart : #(B₀.filter (· ⊆ U_set)) + #(B₀.filter (¬ · ⊆ U_set)) = #B₀ :=
    card_filter_add_card_filter_not (p := (· ⊆ U_set))
  have hc1U : #((B₀.filter (· ⊆ U_set)).image fun β ↦ β.map (sqsTriplingLevelEmb u M 0)) ≤
      #(B₀.filter (· ⊆ U_set)) := card_image_le
  have hc1W : #((univ : Finset (ZMod 3)).biUnion fun i ↦
      (B₀.filter (¬ · ⊆ U_set)).image fun β ↦ β.map (sqsTriplingLevelEmb u M i)) ≤
      3 * #(B₀.filter (¬ · ⊆ U_set)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i ∈ (univ : Finset (ZMod 3)),
          #((B₀.filter (¬ · ⊆ U_set)).image fun β ↦ β.map (sqsTriplingLevelEmb u M i))
        ≤ ∑ _i ∈ (univ : Finset (ZMod 3)), #(B₀.filter (¬ · ⊆ U_set)) :=
          sum_le_sum fun _ _ ↦ card_image_le
      _ = 3 * #(B₀.filter (¬ · ⊆ U_set)) := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hc2 : #(((univ : Finset (Fin u)) ×ˢ
      ((univ : Finset (ZMod m × ZMod 2)) ×ˢ (univ : Finset (ZMod m × ZMod 2)))).image fun apq ↦
        ({Sum.inl apq.1, Sum.inr (apq.2.1, 0), Sum.inr (apq.2.2, 1),
          Sum.inr (((cosetMap apq.1).1 - apq.2.1.1 - apq.2.2.1,
            (cosetMap apq.1).2 - apq.2.1.2 - apq.2.2.2), 2)} :
          Finset (Fin u ⊕ ((ZMod m × ZMod 2) × ZMod 3)))) ≤ 4 * u * m ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_univ, Fintype.card_fin, card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card]
    ring_nf
    exact le_rfl
  have hc3 : #((univ : Finset (Fin 3 × Fin k)).biUnion fun ir ↦
      ((univ : Finset (ZMod m × (ZMod m × ZMod 2))).image
        (sqsTriplingCosetB1 (u := u) (sh := sh) ir)) ∪
      ((univ : Finset (ZMod m × (ZMod m × ZMod 2))).image
        (sqsTriplingCosetB2 (u := u) (sh := sh) ir))) ≤ 12 * k * m ^ 2 := by
    refine card_biUnion_le.trans ?_
    have hdom : #(univ : Finset (ZMod m × (ZMod m × ZMod 2))) = 2 * m ^ 2 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
      ring
    calc ∑ ir ∈ (univ : Finset (Fin 3 × Fin k)), _
        ≤ ∑ _ir ∈ (univ : Finset (Fin 3 × Fin k)), (2 * m ^ 2 + 2 * m ^ 2) :=
          sum_le_sum fun _ _ ↦ (card_union_le _ _).trans
            (add_le_add (card_image_le.trans hdom.le) (card_image_le.trans hdom.le))
      _ = 12 * k * m ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hc4 : #((univ : Finset (ZMod 3)).biUnion fun i ↦
      pack.factors.biUnion fun F ↦
        (F ×ˢ F).image fun ee ↦
          (ee.1.image fun p ↦ (Sum.inr (p, i) : Fin u ⊕ ((ZMod m × ZMod 2) × ZMod 3))) ∪
            (ee.2.image fun q ↦ Sum.inr (q, i + 1))) ≤
      3 * (2 * m - 1 - 2 * k) * m ^ 2 := by
    refine card_biUnion_le.trans ?_
    have hF_sum : ∀ i : ZMod 3,
        #(pack.factors.biUnion fun F ↦
          (F ×ˢ F).image fun ee ↦
            (ee.1.image fun p ↦ (Sum.inr (p, i) : Fin u ⊕ ((ZMod m × ZMod 2) × ZMod 3))) ∪
              (ee.2.image fun q ↦ Sum.inr (q, i + 1))) ≤
          (2 * m - 1 - 2 * k) * m ^ 2 := by
      intro i
      refine card_biUnion_le.trans ?_
      calc ∑ F ∈ pack.factors, #((F ×ˢ F).image _)
          ≤ ∑ F ∈ pack.factors, m ^ 2 := sum_le_sum fun F hF ↦ by
            refine card_image_le.trans ?_
            rw [card_product, sq]
            exact Nat.mul_le_mul (pack.card_factor_le F hF) (pack.card_factor_le F hF)
        _ = #pack.factors * m ^ 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 * m - 1 - 2 * k) * m ^ 2 := Nat.mul_le_mul_right _ pack.card_factors_le
    calc ∑ i ∈ (univ : Finset (ZMod 3)), _
        ≤ ∑ _i ∈ (univ : Finset (ZMod 3)), (2 * m - 1 - 2 * k) * m ^ 2 :=
          sum_le_sum fun i _ ↦ hF_sum i
      _ = 3 * (2 * m - 1 - 2 * k) * m ^ 2 := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
          ring
  let R := 4 * u * m ^ 2 + 12 * k * m ^ 2 + 3 * (2 * m - 1 - 2 * k) * m ^ 2
  have htot : #(sqsGeneralTriplingBlocks sh B₀ cosetMap pack) ≤
      #(B₀.filter (· ⊆ U_set)) + 3 * #(B₀.filter (¬ · ⊆ U_set)) + R := by
    dsimp only [sqsGeneralTriplingBlocks, R]
    refine (card_union_le _ _).trans ?_
    rw [← add_assoc, ← add_assoc]
    refine add_le_add ?_ hc4
    refine (card_union_le _ _).trans (add_le_add ?_ hc3)
    refine (card_union_le _ _).trans (add_le_add ?_ hc2)
    exact (card_union_le _ _).trans (add_le_add hc1U hc1W)
  have h24_tot := Nat.mul_le_mul_left 24 htot
  have hpoly : 3 * (24 * #B₀) - 2 * (24 * #(B₀.filter (· ⊆ U_set))) + 24 * R =
      (u + 6 * m) * (u + 6 * m - 1) * (u + 6 * m - 2) := by
    rw [h24_B₀, h24_BU]
    have hle_sub : 2 * (u * (u - 1) * (u - 2)) ≤
        3 * ((u + 2 * m) * (u + 2 * m - 1) * (u + 2 * m - 2)) :=
      Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hs1 : u + 2 * m - 1 = 4 * h₀ + 6 * k + 3 := by dsimp only [u, m, M]; omega
    have hs2 : u + 2 * m - 2 = 4 * h₀ + 6 * k + 2 := by dsimp only [u, m, M]; omega
    have hs3 : u - 1 = 2 * h₀ + 1 := by dsimp only [u]; omega
    have hs4 : u - 2 = 2 * h₀ := by dsimp only [u]; omega
    have hs5 : 2 * m - 1 - 2 * k = 4 * k + 2 * h₀ + 1 := by dsimp only [m, M]; omega
    have hs6 : u + 6 * m - 1 = 18 * k + 8 * h₀ + 7 := by dsimp only [u, m, M]; omega
    have hs7 : u + 6 * m - 2 = 18 * k + 8 * h₀ + 6 := by dsimp only [u, m, M]; omega
    dsimp only [R]
    rw [hs1, hs2, hs3, hs4] at hle_sub
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    dsimp only [u, m, M] at hle_sub ⊢
    zify [hle_sub]
    ring
  have hlin : 24 * (#(B₀.filter (· ⊆ U_set)) + 3 * #(B₀.filter (¬ · ⊆ U_set)) + R) =
      3 * (24 * #B₀) - 2 * (24 * #(B₀.filter (· ⊆ U_set))) + 24 * R := by omega
  exact h24_tot.trans (hlin.trans hpoly).le

private lemma zmod2_neg_eq_self : ∀ e : ZMod 2, -e = e := by decide

private lemma two_one_w_cover {u M k sh : ℕ}
    (B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2))))
    (cosetMap : Fin u → ZMod (M + 1) × ZMod 2)
    (pack : ResidualFactorPack M k)
    {l l' : ZMod 3} (hll' : l' ≠ l)
    {p q : ZMod (M + 1) × ZMod 2} (hpq : p ≠ q) (s : ZMod (M + 1) × ZMod 2) :
    ∃ γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack,
      Sum.inr (p, l) ∈ γ ∧ Sum.inr (q, l) ∈ γ ∧ Sum.inr (s, l') ∈ γ := by
  have hl_dich : l' = l + 1 ∨ l' = l + 2 := by
    have h : ∀ a b : ZMod 3, b ≠ a → b = a + 1 ∨ b = a + 2 := by decide
    exact h l l' hll'
  rcases pack.cover p q hpq with ⟨x, r, posSgn, hpair⟩ | ⟨F, hF, hmemF⟩
  · let l_fin : Fin 3 := ⟨l.val, l.val_lt⟩
    have hl_eq : (l_fin.1 : ZMod 3) = l := by
      dsimp only [l_fin]; exact ZMod.natCast_zmod_val l
    let ir : Fin 3 × Fin k := (l_fin, r)
    let cp := cosetPairNat k l_fin r
    let s_c : ZMod (M + 1) := ((cp.1 + sh : ℕ) : ZMod (M + 1))
    let c₁ : ZMod (M + 1) :=
      if cp.2.1 then ((r.1 + 1 : ℕ) : ZMod (M + 1)) else -((ir.2.1 + 1 : ℕ) : ZMod (M + 1))
    let c : ZMod (M + 1) :=
      if posSgn then ((r.1 + 1 : ℕ) : ZMod (M + 1)) else -((r.1 + 1 : ℕ) : ZMod (M + 1))
    have hc_dich : c = c₁ ∨ c = -c₁ := by
      dsimp only [c, c₁, ir]
      cases posSgn <;> cases cp.2.1 <;> simp
    have hp_in : p = (x, 0) ∧ q = (x + c, 1) ∨ p = (x + c, 1) ∧ q = (x, 0) := by
      have hp_mem : p ∈ ({(x, 0), (x + c, 1)} : Finset _) := hpair ▸ mem_insert_self p {q}
      have hq_mem : q ∈ ({(x, 0), (x + c, 1)} : Finset _) :=
        hpair ▸ mem_insert_of_mem (mem_singleton_self q)
      simp only [mem_insert, mem_singleton] at hp_mem hq_mem
      rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hpq
    have hcov_b1 : ∀ q' : ZMod (M + 1) × ZMod 2,
        ∃ xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2),
          Sum.inr ((x, 0), l) ∈ sqsTriplingCosetB1 (u := u) (sh := sh) ir xp ∧
          Sum.inr ((x + c₁, 1), l) ∈ sqsTriplingCosetB1 (u := u) (sh := sh) ir xp ∧
          Sum.inr (q', l') ∈ sqsTriplingCosetB1 (u := u) (sh := sh) ir xp := by
      intro ⟨xs, es⟩
      rcases hl_dich with rfl | rfl
      · refine ⟨(x, (xs, es)), ?_⟩
        dsimp only [sqsTriplingCosetB1, ir, cp, c₁]
        rw [hl_eq]
        simp
      · refine ⟨(x, (s_c - x - xs, -es)), ?_⟩
        have h1 : s_c - x - (s_c - x - xs) = xs := by ring
        have h2 : - -es = es := neg_neg es
        dsimp only [sqsTriplingCosetB1, ir, cp, s_c, c₁]
        dsimp only [s_c, cp] at h1
        rw [hl_eq, h1, h2]
        simp
    have hcov_b2 : ∀ q' : ZMod (M + 1) × ZMod 2,
        ∃ xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2),
          Sum.inr ((x, 0), l) ∈ sqsTriplingCosetB2 (u := u) (sh := sh) ir xp ∧
          Sum.inr ((x - c₁, 1), l) ∈ sqsTriplingCosetB2 (u := u) (sh := sh) ir xp ∧
          Sum.inr (q', l') ∈ sqsTriplingCosetB2 (u := u) (sh := sh) ir xp := by
      intro ⟨xs, es⟩
      rcases hl_dich with rfl | rfl
      · refine ⟨(x, (xs, es)), ?_⟩
        dsimp only [sqsTriplingCosetB2, ir, cp, c₁]
        rw [hl_eq]
        simp
      · refine ⟨(x, (s_c - (x - c₁) - xs, 1 - es)), ?_⟩
        have h1 : s_c - (x - c₁) - (s_c - (x - c₁) - xs) = xs := by ring
        have h2 : (1 : ZMod 2) - (1 - es) = es := by ring
        dsimp only [sqsTriplingCosetB2, ir, cp, s_c, c₁]
        dsimp only [s_c, c₁, cp, ir] at h1
        rw [hl_eq, h1, h2]
        simp
    rcases hc_dich with hc_eq | hc_neg
    · obtain ⟨xp, hx1, hx2, hs'⟩ := hcov_b1 s
      refine ⟨sqsTriplingCosetB1 (u := u) (sh := sh) ir xp, ?_, ?_⟩
      · dsimp only [sqsGeneralTriplingBlocks]
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨ir, mem_univ ir, mem_union_left _ (mem_image_of_mem _ (mem_univ xp))⟩))
      · rw [← hc_eq] at hx2
        rcases hp_in with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx1, hx2, hs'⟩
        · exact ⟨hx2, hx1, hs'⟩
    · obtain ⟨xp, hx1, hx2, hs'⟩ := hcov_b2 s
      refine ⟨sqsTriplingCosetB2 (u := u) (sh := sh) ir xp, ?_, ?_⟩
      · dsimp only [sqsGeneralTriplingBlocks]
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨ir, mem_univ ir, mem_union_right _ (mem_image_of_mem _ (mem_univ xp))⟩))
      · have hsub : x - c₁ = x + c := by rw [hc_neg, sub_eq_add_neg]
        rw [hsub] at hx2
        rcases hp_in with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx1, hx2, hs'⟩
        · exact ⟨hx2, hx1, hs'⟩
  · obtain ⟨e₂, he₂F, hs_e₂⟩ := pack.spanning F hF s
    rcases hl_dich with rfl | rfl
    · exact ⟨(({p, q} : Finset _).image fun w ↦ Sum.inr (w, l)) ∪
          (e₂.image fun w ↦ Sum.inr (w, l + 1)),
        fam4_mem_sqsGeneralTriplingBlocks l hF hmemF he₂F,
        mem_union_left _ (mem_image_of_mem _ (by simp)),
        mem_union_left _ (mem_image_of_mem _ (by simp)),
        mem_union_right _ (mem_image_of_mem _ hs_e₂)⟩
    · have hl2 : (l + 2) + 1 = l := by
        have h3 : (2 + 1 : ZMod 3) = 0 := by decide
        rw [add_assoc, h3, add_zero]
      exact ⟨(e₂.image fun w ↦ Sum.inr (w, l + 2)) ∪
          (({p, q} : Finset _).image fun w ↦ Sum.inr (w, (l + 2) + 1)),
        fam4_mem_sqsGeneralTriplingBlocks (l + 2) hF he₂F hmemF,
        mem_union_right _ (by rw [hl2]; exact mem_image_of_mem _ (by simp)),
        mem_union_right _ (by rw [hl2]; exact mem_image_of_mem _ (by simp)),
        mem_union_left _ (mem_image_of_mem _ hs_e₂)⟩

private lemma transversal_w_cover {u M k sh : ℕ}
    (B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2))))
    {cosetMap : Fin u → ZMod (M + 1) × ZMod 2}
    (hsurj : ∀ cs : ZMod (M + 1) × ZMod 2,
      cs ∉ sqsUsedCosets M k sh → ∃ a : Fin u, cosetMap a = cs)
    (pack : ResidualFactorPack M k)
    (q₀ q₁ q₂ : ZMod (M + 1) × ZMod 2) :
    ∃ γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack,
      Sum.inr (q₀, 0) ∈ γ ∧ Sum.inr (q₁, 1) ∈ γ ∧ Sum.inr (q₂, 2) ∈ γ := by
  let pt : ZMod 3 → ZMod (M + 1) × ZMod 2 := fun l ↦
    if l == 0 then q₀ else if l == 1 then q₁ else q₂
  let cs : ZMod (M + 1) × ZMod 2 := (q₀.1 + q₁.1 + q₂.1, q₀.2 + q₁.2 + q₂.2)
  by_cases hused : cs ∈ sqsUsedCosets M k sh
  · rw [sqsUsedCosets, mem_union] at hused
    have hcyc_sum : ∀ i : ZMod 3,
        (pt i).1 + (pt (i + 1)).1 + (pt (i + 2)).1 = cs.1 ∧
          (pt i).2 + (pt (i + 1)).2 + (pt (i + 2)).2 = cs.2 := by
      have hz3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      intro i
      rcases hz3 i with rfl | rfl | rfl
      · exact ⟨by change q₀.1 + q₁.1 + q₂.1 = cs.1; rfl,
          by change q₀.2 + q₁.2 + q₂.2 = cs.2; rfl⟩
      · exact ⟨by change q₁.1 + q₂.1 + q₀.1 = q₀.1 + q₁.1 + q₂.1; ring,
          by change q₁.2 + q₂.2 + q₀.2 = q₀.2 + q₁.2 + q₂.2; ring⟩
      · exact ⟨by change q₂.1 + q₀.1 + q₁.1 = q₀.1 + q₁.1 + q₂.1; ring,
          by change q₂.2 + q₀.2 + q₁.2 = q₀.2 + q₁.2 + q₂.2; ring⟩
    have hmem_all : ∀ {γ : Finset (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3))} (i : ZMod 3),
        Sum.inr (pt i, i) ∈ γ → Sum.inr (pt (i + 1), i + 1) ∈ γ →
        Sum.inr (pt (i + 2), i + 2) ∈ γ →
        Sum.inr (q₀, 0) ∈ γ ∧ Sum.inr (q₁, 1) ∈ γ ∧ Sum.inr (q₂, 2) ∈ γ := by
      have hz3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      intro γ i h0 h1 h2
      rcases hz3 i with rfl | rfl | rfl
      · exact ⟨h0, h1, h2⟩
      · have h12 : (1 + 2 : ZMod 3) = 0 := by decide
        have h11 : (1 + 1 : ZMod 3) = 2 := by decide
        rw [h12] at h2; rw [h11] at h1
        exact ⟨h2, h0, h1⟩
      · have h21 : (2 + 1 : ZMod 3) = 0 := by decide
        have h22 : (2 + 2 : ZMod 3) = 1 := by decide
        rw [h21] at h1; rw [h22] at h2
        exact ⟨h1, h2, h0⟩
    rcases hused with h0 | h1
    · rcases mem_image.mp h0 with ⟨ir, _, hcs0⟩
      let i : ZMod 3 := (ir.1.1 : ZMod 3)
      let cp := cosetPairNat k ir.1 ir.2
      let s : ZMod (M + 1) := ((cp.1 + sh : ℕ) : ZMod (M + 1))
      let c₁ : ZMod (M + 1) :=
        if cp.2.1 then ((ir.2.1 + 1 : ℕ) : ZMod (M + 1)) else -((ir.2.1 + 1 : ℕ) : ZMod (M + 1))
      obtain ⟨hsum_x, hsum_e⟩ := hcyc_sum i
      have hs_eq : cs.1 = s := (congrArg Prod.fst hcs0).symm
      have he_eq : cs.2 = 0 := (congrArg Prod.snd hcs0).symm
      rw [hs_eq] at hsum_x
      rw [he_eq] at hsum_e
      rcases zmod2_dich (pt i).2 with hfi0 | hfi1
      · let xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2) := ((pt i).1, pt (i + 1))
        refine ⟨sqsTriplingCosetB1 (u := u) (sh := sh) ir xp, ?_, hmem_all i ?_ ?_ ?_⟩
        · dsimp only [sqsGeneralTriplingBlocks]
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨ir, mem_univ ir, mem_union_left _ (mem_image.mpr ⟨xp, mem_univ xp, rfl⟩)⟩))
        · have hpti : pt i = ((pt i).1, (0 : ZMod 2)) := Prod.ext rfl hfi0
          rw [hpti]
          simp [sqsTriplingCosetB1, xp, i]
        · simp [sqsTriplingCosetB1, xp, i]
        · have hx2 : (pt (i + 2)).1 = s - (pt i).1 - (pt (i + 1)).1 := by rw [← hsum_x]; ring
          have he2 : (pt (i + 2)).2 = -(pt (i + 1)).2 := by
            rcases zmod2_dich (pt (i + 1)).2 with h1 | h1 <;>
              rcases zmod2_dich (pt (i + 2)).2 with h2 | h2 <;>
              (rw [hfi0, h1, h2] at hsum_e; rw [h1, h2]) <;>
              first | decide | exact absurd hsum_e (by decide)
          have hpt2 : pt (i + 2) = (s - (pt i).1 - (pt (i + 1)).1, -(pt (i + 1)).2) :=
            Prod.ext hx2 he2
          rw [hpt2]
          simp [sqsTriplingCosetB1, xp, s, cp, i]
      · let xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2) := ((pt i).1 + c₁, pt (i + 1))
        refine ⟨sqsTriplingCosetB2 (u := u) (sh := sh) ir xp, ?_, hmem_all i ?_ ?_ ?_⟩
        · dsimp only [sqsGeneralTriplingBlocks]
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨ir, mem_univ ir, mem_union_right _ (mem_image.mpr ⟨xp, mem_univ xp, rfl⟩)⟩))
        · have hpti : pt i = ((pt i).1 + c₁ - c₁, (1 : ZMod 2)) :=
            Prod.ext (add_sub_cancel_right _ _).symm hfi1
          rw [hpti]
          simp [sqsTriplingCosetB2, xp, c₁, cp, i]
        · simp [sqsTriplingCosetB2, xp, i]
        · have hx2 : (pt (i + 2)).1 = s - ((pt i).1 + c₁ - c₁) - (pt (i + 1)).1 := by
            rw [add_sub_cancel_right, ← hsum_x]; ring
          have he2 : (pt (i + 2)).2 = 1 - (pt (i + 1)).2 := by
            rcases zmod2_dich (pt (i + 1)).2 with h1 | h1 <;>
              rcases zmod2_dich (pt (i + 2)).2 with h2 | h2 <;>
              (rw [hfi1, h1, h2] at hsum_e; rw [h1, h2]) <;>
              first | decide | exact absurd hsum_e (by decide)
          have hpt2 :
              pt (i + 2) = (s - ((pt i).1 + c₁ - c₁) - (pt (i + 1)).1, 1 - (pt (i + 1)).2) :=
            Prod.ext hx2 he2
          rw [hpt2]
          simp [sqsTriplingCosetB2, xp, s, c₁, cp, i]
    · rcases mem_image.mp h1 with ⟨ir, _, hcs1⟩
      let i : ZMod 3 := (ir.1.1 : ZMod 3)
      let cp := cosetPairNat k ir.1 ir.2
      let s : ZMod (M + 1) := ((cp.1 + sh : ℕ) : ZMod (M + 1))
      let t : ZMod (M + 1) := ((cp.2.2 + sh : ℕ) : ZMod (M + 1))
      let c₁ : ZMod (M + 1) :=
        if cp.2.1 then ((ir.2.1 + 1 : ℕ) : ZMod (M + 1)) else -((ir.2.1 + 1 : ℕ) : ZMod (M + 1))
      have hst : s + c₁ = t := by
        have hb := (cosetPairNat_bounds k ir.1 ir.2).2.2
        dsimp only [s, t, c₁, cp]
        cases hpos : (cosetPairNat k ir.1 ir.2).2.1
        · rw [hpos] at hb
          simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
          have hn : (cosetPairNat k ir.1 ir.2).2.2 + sh + (ir.2.1 + 1) =
              (cosetPairNat k ir.1 ir.2).1 + sh := by omega
          have hc := congrArg (Nat.cast (R := ZMod (M + 1))) hn
          rw [Nat.cast_add] at hc
          rw [← hc]; ring
        · rw [hpos] at hb
          simp only [↓reduceIte] at hb ⊢
          have hn : (cosetPairNat k ir.1 ir.2).1 + sh + (ir.2.1 + 1) =
              (cosetPairNat k ir.1 ir.2).2.2 + sh := by omega
          have hc := congrArg (Nat.cast (R := ZMod (M + 1))) hn
          rwa [Nat.cast_add] at hc
      obtain ⟨hsum_x, hsum_e⟩ := hcyc_sum i
      have ht_eq : cs.1 = s + c₁ := (congrArg Prod.fst hcs1).symm.trans hst.symm
      have he_eq : cs.2 = 1 := (congrArg Prod.snd hcs1).symm
      rw [ht_eq] at hsum_x
      rw [he_eq] at hsum_e
      rcases zmod2_dich (pt i).2 with hfi0 | hfi1
      · let xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2) := ((pt i).1, pt (i + 1))
        refine ⟨sqsTriplingCosetB2 (u := u) (sh := sh) ir xp, ?_, hmem_all i ?_ ?_ ?_⟩
        · dsimp only [sqsGeneralTriplingBlocks]
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨ir, mem_univ ir, mem_union_right _ (mem_image.mpr ⟨xp, mem_univ xp, rfl⟩)⟩))
        · have hpti : pt i = ((pt i).1, (0 : ZMod 2)) := Prod.ext rfl hfi0
          rw [hpti]
          simp [sqsTriplingCosetB2, xp, i]
        · simp [sqsTriplingCosetB2, xp, i]
        · have hx2 : (pt (i + 2)).1 = s - ((pt i).1 - c₁) - (pt (i + 1)).1 := by
            calc (pt (i + 2)).1 = (s + c₁) - (pt i).1 - (pt (i + 1)).1 := by rw [← hsum_x]; ring
              _ = s - ((pt i).1 - c₁) - (pt (i + 1)).1 := by ring
          have he2 : (pt (i + 2)).2 = 1 - (pt (i + 1)).2 := by
            rcases zmod2_dich (pt (i + 1)).2 with h1 | h1 <;>
              rcases zmod2_dich (pt (i + 2)).2 with h2 | h2 <;>
              (rw [hfi0, h1, h2] at hsum_e; rw [h1, h2]) <;>
              first | decide | exact absurd hsum_e (by decide)
          have hpt2 : pt (i + 2) = (s - ((pt i).1 - c₁) - (pt (i + 1)).1, 1 - (pt (i + 1)).2) :=
            Prod.ext hx2 he2
          rw [hpt2]
          simp [sqsTriplingCosetB2, xp, s, c₁, cp, i]
      · let xp : ZMod (M + 1) × (ZMod (M + 1) × ZMod 2) := ((pt i).1 - c₁, pt (i + 1))
        refine ⟨sqsTriplingCosetB1 (u := u) (sh := sh) ir xp, ?_, hmem_all i ?_ ?_ ?_⟩
        · dsimp only [sqsGeneralTriplingBlocks]
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨ir, mem_univ ir, mem_union_left _ (mem_image.mpr ⟨xp, mem_univ xp, rfl⟩)⟩))
        · have hpti : pt i = ((pt i).1 - c₁ + c₁, (1 : ZMod 2)) :=
            Prod.ext (sub_add_cancel _ _).symm hfi1
          rw [hpti]
          simp [sqsTriplingCosetB1, xp, c₁, cp, i]
        · simp [sqsTriplingCosetB1, xp, i]
        · have hx2 : (pt (i + 2)).1 = s - ((pt i).1 - c₁) - (pt (i + 1)).1 := by
            calc (pt (i + 2)).1 = (s + c₁) - (pt i).1 - (pt (i + 1)).1 := by rw [← hsum_x]; ring
              _ = s - ((pt i).1 - c₁) - (pt (i + 1)).1 := by ring
          have he2 : (pt (i + 2)).2 = -(pt (i + 1)).2 := by
            rcases zmod2_dich (pt (i + 1)).2 with h1 | h1 <;>
              rcases zmod2_dich (pt (i + 2)).2 with h2 | h2 <;>
              (rw [hfi1, h1, h2] at hsum_e; rw [h1, h2]) <;>
              first | decide | exact absurd hsum_e (by decide)
          have hpt2 : pt (i + 2) = (s - ((pt i).1 - c₁) - (pt (i + 1)).1, -(pt (i + 1)).2) :=
            Prod.ext hx2 he2
          rw [hpt2]
          simp [sqsTriplingCosetB1, xp, s, cp, i]
  · obtain ⟨a, ha⟩ := hsurj cs hused
    refine ⟨{Sum.inl a, Sum.inr (q₀, 0), Sum.inr (q₁, 1),
        Sum.inr (((cosetMap a).1 - q₀.1 - q₁.1, (cosetMap a).2 - q₀.2 - q₁.2), 2)},
      fam2_mem_sqsGeneralTriplingBlocks a q₀ q₁, by simp, by simp, ?_⟩
    have hx2 : (cosetMap a).1 - q₀.1 - q₁.1 = q₂.1 := by rw [ha]; dsimp only [cs]; ring
    have he2 : (cosetMap a).2 - q₀.2 - q₁.2 = q₂.2 := by rw [ha]; dsimp only [cs]; ring
    simp [hx2, he2]

private lemma u_two_levels_cover {u M k sh : ℕ}
    (B₀ : Finset (Finset (Fin u ⊕ (ZMod (M + 1) × ZMod 2))))
    (cosetMap : Fin u → ZMod (M + 1) × ZMod 2)
    (pack : ResidualFactorPack M k)
    (a : Fin u) (p q : ZMod (M + 1) × ZMod 2) {l₁ l₂ : ZMod 3} (hne : l₁ ≠ l₂) :
    ∃ γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack,
      Sum.inl a ∈ γ ∧ Sum.inr (p, l₁) ∈ γ ∧ Sum.inr (q, l₂) ∈ γ := by
  have hz3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  let cs := cosetMap a
  rcases hz3 l₁ with rfl | rfl | rfl <;> rcases hz3 l₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨_, fam2_mem_sqsGeneralTriplingBlocks a p q, by simp, by simp, by simp⟩
  · refine ⟨_, fam2_mem_sqsGeneralTriplingBlocks a p (cs.1 - p.1 - q.1, cs.2 - p.2 - q.2),
      by simp, by simp, ?_⟩
    have hx : cs.1 - p.1 - (cs.1 - p.1 - q.1) = q.1 := by ring
    have he : cs.2 - p.2 - (cs.2 - p.2 - q.2) = q.2 := by ring
    simp [cs, hx, he]
  · exact ⟨_, fam2_mem_sqsGeneralTriplingBlocks a q p, by simp, by simp, by simp⟩
  · exact absurd rfl hne
  · refine ⟨_, fam2_mem_sqsGeneralTriplingBlocks a (cs.1 - p.1 - q.1, cs.2 - p.2 - q.2) p,
      by simp, by simp, ?_⟩
    have hx : cs.1 - (cs.1 - p.1 - q.1) - p.1 = q.1 := by ring
    have he : cs.2 - (cs.2 - p.2 - q.2) - p.2 = q.2 := by ring
    simp [cs, hx, he]
  · refine ⟨_, fam2_mem_sqsGeneralTriplingBlocks a q (cs.1 - q.1 - p.1, cs.2 - q.2 - p.2),
      by simp, ?_, by simp⟩
    have hx : cs.1 - q.1 - (cs.1 - q.1 - p.1) = p.1 := by ring
    have he : cs.2 - q.2 - (cs.2 - q.2 - p.2) = p.2 := by ring
    simp [cs, hx, he]
  · refine ⟨_, fam2_mem_sqsGeneralTriplingBlocks a (cs.1 - q.1 - p.1, cs.2 - q.2 - p.2) q,
      by simp, ?_, by simp⟩
    have hx : cs.1 - (cs.1 - q.1 - p.1) - q.1 = p.1 := by ring
    have he : cs.2 - (cs.2 - q.2 - p.2) - q.2 = p.2 := by ring
    simp [cs, hx, he]
  · exact absurd rfl hne

/-- **Main `(v, u) ↦ 3v - 2u` Theorem (`Finset.isSteinerQuadruple_sqsGeneralTriplingBlocks`)**:
for `u = 2 * (h₀ + 1)` and `M = 3 * k + h₀`, if `B₀` is an `SQS(u + 2 * (M + 1))` on
`Fin u ⊕ (ZMod (M + 1) × ZMod 2)` with subdesign carrier `univ.map Sum.inl` and `cosetMap` surjects
onto the `u` unused cosets, then `sqsGeneralTriplingBlocks sh B₀ cosetMap pack` is an
`SQS(u + 6 * (M + 1))`. -/
theorem isSteinerQuadruple_sqsGeneralTriplingBlocks {h₀ k sh : ℕ}
    {B₀ : Finset (Finset (Fin (2 * (h₀ + 1)) ⊕ (ZMod (3 * k + h₀ + 1) × ZMod 2)))}
    (hB₀ : IsSteinerQuadruple (2 * (h₀ + 1) + 2 * (3 * k + h₀ + 1)) B₀)
    (hU : IsSQSSubdesignCarrier B₀
      ((univ : Finset (Fin (2 * (h₀ + 1)))).map Function.Embedding.inl))
    {cosetMap : Fin (2 * (h₀ + 1)) → ZMod (3 * k + h₀ + 1) × ZMod 2}
    (hsurj : ∀ cs : ZMod (3 * k + h₀ + 1) × ZMod 2,
      cs ∉ sqsUsedCosets (3 * k + h₀) k sh → ∃ a, cosetMap a = cs)
    (pack : ResidualFactorPack (3 * k + h₀) k) :
    IsSteinerQuadruple (2 * (h₀ + 1) + 6 * (3 * k + h₀ + 1))
      (sqsGeneralTriplingBlocks sh B₀ cosetMap pack) := by
  let u := 2 * (h₀ + 1)
  let M := 3 * k + h₀
  have hcard : Fintype.card (Fin u ⊕ ((ZMod (M + 1) × ZMod 2) × ZMod 3)) = u + 6 * (M + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ZMod.card, ZMod.card]
    ring
  refine isSteinerQuadruple_of_card_le_and_exists_block hcard
    (fun _ hγ ↦ card_block_sqsGeneralTriplingBlocks hB₀ cosetMap pack hγ)
    (twentyFour_mul_card_sqsGeneralTriplingBlocks_le hB₀ hU cosetMap pack) ?_
  have hcov_same_level : ∀ (i : ZMod 3) (x₀ y₀ z₀ : Fin u ⊕ (ZMod (M + 1) × ZMod 2)),
      x₀ ≠ y₀ → x₀ ≠ z₀ → y₀ ≠ z₀ →
      ∃ γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack,
        sqsTriplingLevelEmb u M i x₀ ∈ γ ∧ sqsTriplingLevelEmb u M i y₀ ∈ γ ∧
          sqsTriplingLevelEmb u M i z₀ ∈ γ := by
    intro i x₀ y₀ z₀ hxy hxz hyz
    obtain ⟨β, ⟨hβ, hx, hy, hz⟩, _⟩ := hB₀.existsUnique_block hxy hxz hyz
    exact ⟨β.map (sqsTriplingLevelEmb u M i), level_mem_sqsGeneralTriplingBlocks i hβ,
      mem_map_of_mem _ hx, mem_map_of_mem _ hy, mem_map_of_mem _ hz⟩
  have hcov_three_w : ∀ (p₁ p₂ p₃ : (ZMod (M + 1) × ZMod 2) × ZMod 3),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ∃ γ ∈ sqsGeneralTriplingBlocks sh B₀ cosetMap pack,
        Sum.inr p₁ ∈ γ ∧ Sum.inr p₂ ∈ γ ∧ Sum.inr p₃ ∈ γ := by
    intro ⟨q₁, l₁⟩ ⟨q₂, l₂⟩ ⟨q₃, l₃⟩ h12 h13 h23
    by_cases hl12 : l₁ = l₂
    · subst hl12
      have hq12 : q₁ ≠ q₂ := fun h ↦ h12 (Prod.ext h rfl)
      by_cases hl13 : l₁ = l₃
      · subst hl13
        exact hcov_same_level l₁ (Sum.inr q₁) (Sum.inr q₂) (Sum.inr q₃)
          (Sum.inr_injective.ne hq12)
          (Sum.inr_injective.ne fun h ↦ h13 (Prod.ext h rfl))
          (Sum.inr_injective.ne fun h ↦ h23 (Prod.ext h rfl))
      · exact two_one_w_cover B₀ cosetMap pack (Ne.symm hl13) hq12 q₃
    · by_cases hl13 : l₁ = l₃
      · subst hl13
        have hq13 : q₁ ≠ q₃ := fun h ↦ h13 (Prod.ext h rfl)
        obtain ⟨γ, hγ, h1, h3, h2⟩ := two_one_w_cover B₀ cosetMap pack (Ne.symm hl12) hq13 q₂
        exact ⟨γ, hγ, h1, h2, h3⟩
      · by_cases hl23 : l₂ = l₃
        · subst hl23
          have hq23 : q₂ ≠ q₃ := fun h ↦ h23 (Prod.ext h rfl)
          obtain ⟨γ, hγ, h2, h3, h1⟩ := two_one_w_cover B₀ cosetMap pack hl12 hq23 q₁
          exact ⟨γ, hγ, h1, h2, h3⟩
        · have hz3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
          let f : ZMod 3 → ZMod (M + 1) × ZMod 2 := fun l ↦
            if l == l₁ then q₁ else if l == l₂ then q₂ else q₃
          obtain ⟨γ, hγ, h0, h1, h2⟩ := transversal_w_cover B₀ hsurj pack (f 0) (f 1) (f 2)
          have hfl : ∀ l : ZMod 3, Sum.inr (f l, l) ∈ γ := fun l ↦ by
            rcases hz3 l with rfl | rfl | rfl
            · exact h0
            · exact h1
            · exact h2
          have hf1 : f l₁ = q₁ := by simp [f]
          have hf2 : f l₂ = q₂ := by simp [f, beq_iff_eq, Ne.symm hl12]
          have hf3 : f l₃ = q₃ := by simp [f, beq_iff_eq, Ne.symm hl13, Ne.symm hl23]
          exact ⟨γ, hγ, hf1 ▸ hfl l₁, hf2 ▸ hfl l₂, hf3 ▸ hfl l₃⟩
  intro x y z hxy hxz hyz
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        exact hcov_same_level 0 (Sum.inl a) (Sum.inl b) (Sum.inl c)
          (fun h ↦ hxy (congrArg Sum.inl (Sum.inl.inj h)))
          (fun h ↦ hxz (congrArg Sum.inl (Sum.inl.inj h)))
          (fun h ↦ hyz (congrArg Sum.inl (Sum.inl.inj h)))
      | inr pl =>
        exact hcov_same_level pl.2 (Sum.inl a) (Sum.inl b) (Sum.inr pl.1)
          (fun h ↦ hxy (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
    | inr pl =>
      cases z with
      | inl c =>
        obtain ⟨γ, hγ, ha, hc, hp⟩ := hcov_same_level pl.2 (Sum.inl a) (Sum.inl c) (Sum.inr pl.1)
          (fun h ↦ hxz (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
        exact ⟨γ, hγ, ha, hp, hc⟩
      | inr qm =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hyz (congrArg Sum.inr (Prod.ext h rfl))
          exact hcov_same_level pl.2 (Sum.inl a) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
        · exact u_two_levels_cover B₀ cosetMap pack a pl.1 q hlm
  | inr pl =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        obtain ⟨γ, hγ, hb, hc, hp⟩ := hcov_same_level pl.2 (Sum.inl b) (Sum.inl c) (Sum.inr pl.1)
          (fun h ↦ hyz (congrArg Sum.inl (Sum.inl.inj h))) Sum.inl_ne_inr Sum.inl_ne_inr
        exact ⟨γ, hγ, hp, hb, hc⟩
      | inr qm =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hxz (congrArg Sum.inr (Prod.ext h rfl))
          obtain ⟨γ, hγ, hb, hp, hq⟩ := hcov_same_level pl.2 (Sum.inl b) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
          exact ⟨γ, hγ, hp, hb, hq⟩
        · obtain ⟨γ, hγ, hb, hp, hq⟩ := u_two_levels_cover B₀ cosetMap pack b pl.1 q hlm
          exact ⟨γ, hγ, hp, hb, hq⟩
    | inr qm =>
      cases z with
      | inl c =>
        rcases qm with ⟨q, m'⟩
        by_cases hlm : pl.2 = m'
        · subst hlm
          have hpq : pl.1 ≠ q := fun h ↦ hxy (congrArg Sum.inr (Prod.ext h rfl))
          obtain ⟨γ, hγ, hc, hp, hq⟩ := hcov_same_level pl.2 (Sum.inl c) (Sum.inr pl.1)
            (Sum.inr q) Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne hpq)
          exact ⟨γ, hγ, hp, hq, hc⟩
        · obtain ⟨γ, hγ, hc, hp, hq⟩ := u_two_levels_cover B₀ cosetMap pack c pl.1 q hlm
          exact ⟨γ, hγ, hp, hq, hc⟩
      | inr rn =>
        exact hcov_three_w pl qm rn (fun h ↦ hxy (congrArg Sum.inr h))
          (fun h ↦ hxz (congrArg Sum.inr h)) (fun h ↦ hyz (congrArg Sum.inr h))

end GeneralTripling

end Finset
