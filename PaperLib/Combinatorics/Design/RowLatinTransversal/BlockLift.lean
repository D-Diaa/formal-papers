/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.RowLatinTransversal.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.Sylow

/-!
# Block Decompositions and Quotient Coset Lifting for `p`-Group Actions

This module establishes the subgroup-chain block decompositions, fixed-point congruences, and
central-quotient coset-lifting lemmas for finite `p`-group actions that drive Drisko's prime-power
group-action transversal theorems.

## Main declarations

- `PaperLib.MulAction.hasNonidTransversal_of_le_of_eq`: adjoining global fixed points reduces
  `Fintype.card ι ≤ N` to `Fintype.card ι = N` for `PaperLib.MulAction.HasNonidTransversal`.
- `PaperLib.MulAction.exists_central_order_eq_prime`,
  `PaperLib.MulAction.pGroup_fixedPoints_card_ge_pred`,
  `PaperLib.MulAction.exists_invariant_p_blocks_of_dvd`: central prime-order elements, existence of
  at least `p - 1` global fixed points when `|Q| = p ^ (a + 1)` and `|α| = p ^ (a + 1) - 1`, and
  `Q`-equivariant partitions of finite `Q`-sets of cardinality divisible by `p` into blocks of
  cardinality `p`.
- `PaperLib.MulAction.exists_lift_fixed_block`, `PaperLib.MulAction.exists_lift_free_orbit_odd`,
  `PaperLib.MulAction.hasNonidTransversal_of_block_lift`: coset lifting across `Z`-fixed `p`-blocks
  (for all primes `p`), across free `Z`-orbits (for odd primes `p`), and the full inductive pasting
  step from `Q ⧸ Z` to `Q`.

## References

- A. A. Drisko, *On the Number of Even and Odd Latin Squares of Order `p + 1`*, Adv. Math. **128**
  (1997), 20–35.
- A. A. Drisko, *Transversals in Row-Latin Rectangles*, J. Combin. Theory Ser. A **84** (1998),
  181–195.
-/

public section

namespace PaperLib.MulAction

section PGroupBlocks

open scoped Pointwise

/-- Adjoining global `Q`-fixed points reduces `Fintype.card ι ≤ N` to `Fintype.card ι = N` for
`PaperLib.MulAction.HasNonidTransversal`. -/
theorem hasNonidTransversal_of_le_of_eq {Q : Type*} [Group Q] {N : ℕ}
    (heq : ∀ (α : Type) [Fintype α] [_root_.MulAction Q α], Fintype.card α = N →
      HasNonidTransversal Q α)
    {ι : Type*} [Fintype ι] [_root_.MulAction Q ι] (hle : Fintype.card ι ≤ N) :
    HasNonidTransversal Q ι := by
  classical
  let d := N - Fintype.card ι
  let Δ := Fin d
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let instFin : _root_.MulAction Q (Fin (Fintype.card ι)) :=
    { smul := fun q x ↦ eFin (q • eFin.symm x)
      one_smul := fun x ↦ by
        change eFin ((1 : Q) • eFin.symm x) = x
        rw [one_smul, eFin.apply_symm_apply]
      mul_smul := fun q₁ q₂ x ↦ by
        change eFin ((q₁ * q₂) • eFin.symm x) = eFin (q₁ • eFin.symm (eFin (q₂ • eFin.symm x)))
        rw [mul_smul, eFin.symm_apply_apply] }
  let X : Type := Fin (Fintype.card ι) ⊕ Δ
  let instSum : _root_.MulAction Q X :=
    { smul := fun q x ↦ match x with
        | Sum.inl i => Sum.inl (eFin (q • eFin.symm i))
        | Sum.inr j => Sum.inr j
      one_smul := fun x ↦ by
        cases x with
        | inl i => exact congr_arg Sum.inl (instFin.one_smul i)
        | inr j => rfl
      mul_smul := fun q₁ q₂ x ↦ by
        cases x with
        | inl i => exact congr_arg Sum.inl (instFin.mul_smul q₁ q₂ i)
        | inr j => rfl }
  have hcardX : Fintype.card X = N := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hle]
  obtain ⟨fX, hfX⟩ := @heq X inferInstance instSum hcardX
  let f0 : Fin (Fintype.card ι) ↪ {q : Q // q ≠ 1} :=
    (Function.Embedding.inl).trans fX
  have hf0 : @Function.Bijective (Fin (Fintype.card ι)) (Fin (Fintype.card ι))
      (fun x ↦ @SMul.smul Q _ instFin.toSMul (f0 x : Q) x) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro x y hxy
    have hsum : @SMul.smul Q X instSum.toSMul (fX (Sum.inl x) : Q) (Sum.inl x) =
        @SMul.smul Q X instSum.toSMul (fX (Sum.inl y) : Q) (Sum.inl y) :=
      congr_arg Sum.inl hxy
    exact Sum.inl.inj (hfX.injective hsum)
  have hfin_trans : @HasNonidTransversal Q (Fin (Fintype.card ι)) _ instFin :=
    ⟨f0, hf0⟩
  exact @HasNonidTransversal.congr Q Q (Fin (Fintype.card ι)) ι _ _ instFin _
    (MulEquiv.refl Q) eFin.symm
    (fun q x ↦ by change eFin.symm (eFin (q • eFin.symm x)) = q • eFin.symm x; simp) hfin_trans

/-- Any finite `Q`-set of cardinality `p * m` whose elements are all fixed by `Q` admits a
`Q`-invariant partition into `m` blocks of cardinality `p`. -/
private lemma exists_fixed_blocks_of_mul {Q α : Type*} [Group Q] [_root_.MulAction Q α] [Fintype α]
    [DecidableEq α] {p m : ℕ} (hp : 0 < p) (hfix : ∀ (q : Q) (x : α), q • x = x)
    (hcard : Fintype.card α = p * m) :
    ∃ B : Finset (Finset α),
      (∀ b ∈ B, b.card = p) ∧
      (B : Set (Finset α)).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧
      ∀ (q : Q) (b : Finset α), b ∈ B → q • b = b := by
  have hequiv : Fin m × Fin p ≃ α := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, hcard]
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let block : Fin m → Finset α := fun j ↦
    Finset.univ.image (fun t : Fin p ↦ hequiv (j, t))
  have hblock_card : ∀ j : Fin m, (block j).card = p := by
    intro j
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ (Prod.mk.inj (hequiv.injective h)).2),
      Finset.card_fin]
  let B : Finset (Finset α) := Finset.univ.image block
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact hblock_card j
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hb₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp hx₂
    rw [(Prod.mk.inj (hequiv.injective ht₂)).1]
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, B, Finset.mem_image]
    obtain ⟨⟨j, t⟩, rfl⟩ := hequiv.surjective x
    exact ⟨block j, ⟨j, trivial, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  · intro q b _
    ext x
    simp only [Finset.mem_smul_finset]
    refine ⟨?_, fun hx ↦ ⟨x, hx, hfix q x⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [hfix q y]

/-- Every non-fixed orbit `O` of a finite `p`-group `Q` (`|Q| = p ^ a`) admits a `Q`-invariant
partition into blocks of cardinality `p`. -/
private lemma exists_imprimitive_blocks_of_orbit {Q α : Type*} [Group Q] [Fintype Q]
    [_root_.MulAction Q α] [DecidableEq α] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (x₀ : α)
    (hnotfix : ∃ q : Q, q • x₀ ≠ x₀) :
    ∃ B : Finset (Finset α),
      (∀ b ∈ B, b.card = p) ∧
      (B : Set (Finset α)).PairwiseDisjoint id ∧
      (B.biUnion id : Set α) = _root_.MulAction.orbit Q x₀ ∧
      ∀ (q : Q) (b : Finset α), b ∈ B → q • b ∈ B := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p Q := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hQ])
  let H : Subgroup Q := _root_.MulAction.stabilizer Q x₀
  obtain ⟨c, hc⟩ := (hP.to_subgroup H).exists_card_eq
  have hH_lt : Nat.card H < p ^ a := by
    have hmul := H.card_mul_index
    rw [Nat.card_eq_fintype_card (α := Q), hQ] at hmul
    have hidx_gt : 1 < H.index := by
      by_contra hle
      have hidx1 : H.index = 1 := le_antisymm (not_lt.mp hle) H.index_pos
      have htop : H = ⊤ := Subgroup.index_eq_one.mp hidx1
      obtain ⟨q, hq⟩ := hnotfix
      have hqmem : q ∈ H := htop ▸ Subgroup.mem_top q
      exact hq hqmem
    nlinarith [Nat.card_pos (α := H)]
  have hc_lt : c < a := by
    by_contra hge
    have hle_pow : p ^ a ≤ p ^ c := Nat.pow_le_pow_right hp.pos (not_lt.mp hge)
    omega
  have hdvd : p ^ (c + 1) ∣ Nat.card Q := by
    rw [Nat.card_eq_fintype_card, hQ]
    exact Nat.pow_dvd_pow p (Nat.succ_le_of_lt hc_lt)
  obtain ⟨K, hKcard, hHK⟩ := Sylow.exists_subgroup_card_pow_succ hdvd hc
  let ψ : Q ⧸ H ↪ α :=
    (_root_.MulAction.orbitEquivQuotientStabilizer Q x₀).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  have hψ_smul : ∀ (q : Q) (u : Q ⧸ H), ψ (q • u) = q • ψ u := by
    intro q u
    induction u using QuotientGroup.induction_on with
    | H g =>
      change ((_root_.MulAction.orbitEquivQuotientStabilizer Q x₀).symm (↑(q * g) : Q ⧸ H) : α) =
        q • ((_root_.MulAction.orbitEquivQuotientStabilizer Q x₀).symm (g : Q ⧸ H) : α)
      rw [_root_.MulAction.orbitEquivQuotientStabilizer_symm_apply,
        _root_.MulAction.orbitEquivQuotientStabilizer_symm_apply, mul_smul]
  let proj : Q ⧸ H → Q ⧸ K := Quotient.map' id fun a b hab ↦
    QuotientGroup.leftRel_apply.mpr (hHK (QuotientGroup.leftRel_apply.mp hab))
  have hproj_smul : ∀ (q : Q) (u : Q ⧸ H), proj (q • u) = q • proj u := by
    intro q u
    induction u using QuotientGroup.induction_on with
    | H g => rfl
  let fiberBlock : Q ⧸ K → Finset α := fun w ↦
    (Finset.univ.filter fun u : Q ⧸ H ↦ proj u = w).map ψ
  have hfiber_smul : ∀ (q : Q) (w : Q ⧸ K), q • fiberBlock w = fiberBlock (q • w) := by
    intro q w
    ext x
    simp only [Finset.mem_smul_finset, fiberBlock, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, rfl, rfl⟩, rfl⟩
      exact ⟨q • u, hproj_smul q u, hψ_smul q u⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨ψ (q⁻¹ • u), ⟨q⁻¹ • u, ?_, rfl⟩, ?_⟩
      · rw [hproj_smul, hu, inv_smul_smul]
      · rw [← hψ_smul, smul_inv_smul]
  have hfiber_one_card : (fiberBlock ((1 : Q) : Q ⧸ K)).card = p := by
    rw [Finset.card_map]
    let invKFun : Q → K ⧸ H.subgroupOf K := fun g ↦
      if hg : g ∈ K then ((⟨g, hg⟩ : K) : K ⧸ H.subgroupOf K)
      else ((1 : K) : K ⧸ H.subgroupOf K)
    have hinvK : ∀ g₁ g₂ : Q, (QuotientGroup.leftRel H) g₁ g₂ → invKFun g₁ = invKFun g₂ := by
      intro g₁ g₂ hg
      have hrel : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hg
      have hgK : g₁ ∈ K ↔ g₂ ∈ K :=
        ⟨fun h1 ↦ by simpa using K.mul_mem h1 (hHK hrel),
         fun h2 ↦ by simpa using K.mul_mem h2 (K.inv_mem (hHK hrel))⟩
      by_cases h1 : g₁ ∈ K
      · have h2 : g₂ ∈ K := hgK.mp h1
        simp only [invKFun, h1, h2, ↓reduceDIte]
        exact QuotientGroup.eq.mpr hrel
      · have h2 : g₂ ∉ K := mt hgK.mpr h1
        simp only [invKFun, h1, h2, ↓reduceDIte]
    let eK : K ⧸ H.subgroupOf K ≃ {u : Q ⧸ H // proj u = ((1 : Q) : Q ⧸ K)} :=
      { toFun := fun z ↦ Quotient.liftOn' z
          (fun k ↦ ⟨(k.1 : Q ⧸ H), by
            change ((k.1 : Q) : Q ⧸ K) = ((1 : Q) : Q ⧸ K)
            rw [QuotientGroup.eq, mul_one]
            exact K.inv_mem k.2⟩)
          (fun k₁ k₂ hk ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
            have hrel := QuotientGroup.leftRel_apply.mp hk
            change (k₁ : Q)⁻¹ * (k₂ : Q) ∈ H
            exact hrel)
        invFun := fun u ↦ Quotient.liftOn' u.1 invKFun hinvK
        left_inv := fun z ↦ by
          induction z using QuotientGroup.induction_on with
          | H k =>
            change invKFun k.1 = (k : K ⧸ H.subgroupOf K)
            simp only [invKFun, k.2, ↓reduceDIte]
        right_inv := fun ⟨u, hu⟩ ↦ by
          induction u using QuotientGroup.induction_on with
          | H g =>
            have hgK : g ∈ K := by
              have h1 : (g : Q ⧸ K) = ((1 : Q) : Q ⧸ K) := hu
              have h2 := QuotientGroup.eq.mp h1
              simpa using K.inv_mem h2
            refine Subtype.ext ?_
            have hstep1 : Quotient.liftOn' ((g : Q ⧸ H)) invKFun hinvK =
                ((⟨g, hgK⟩ : K) : K ⧸ H.subgroupOf K) := by
              change invKFun g = _
              simp only [invKFun, hgK, ↓reduceDIte]
            dsimp only
            rw [hstep1]
            rfl }
    rw [← Fintype.card_coe, Fintype.card_congr
      ((Equiv.subtypeEquivRight fun u ↦
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))).trans eK.symm)]
    rw [← Nat.card_eq_fintype_card]
    have hmulK := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf K)
    have hsub_card : Nat.card (H.subgroupOf K) = p ^ c := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv, hc]
    rw [hKcard, hsub_card, pow_succ'] at hmulK
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos c) hmulK.symm
  have hfiber_card : ∀ w : Q ⧸ K, (fiberBlock w).card = p := by
    intro w
    induction w using QuotientGroup.induction_on with
    | H g =>
      have hsmul : g • fiberBlock ((1 : Q) : Q ⧸ K) = fiberBlock (g : Q ⧸ K) := by
        rw [hfiber_smul]
        change fiberBlock (↑(g * 1) : Q ⧸ K) = _
        rw [mul_one]
      rw [← hsmul, Finset.card_smul_finset, hfiber_one_card]
  let B : Finset (Finset α) := Finset.univ.image fiberBlock
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
    exact hfiber_card w
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hb₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨u₂, hu₂, hψeq⟩ := Finset.mem_map.mp hx₂
    cases ψ.injective hψeq
    rw [← (Finset.mem_filter.mp hu₁).2, ← (Finset.mem_filter.mp hu₂).2]
  · ext x
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, id_eq, B, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hx⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
      exact ((_root_.MulAction.orbitEquivQuotientStabilizer Q x₀).symm u).2
    · intro hx
      let u : Q ⧸ H := _root_.MulAction.orbitEquivQuotientStabilizer Q x₀ ⟨x, hx⟩
      refine ⟨fiberBlock (proj u), ⟨proj u, rfl⟩, Finset.mem_map.mpr ⟨u, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
      · exact congr_arg Subtype.val
          ((_root_.MulAction.orbitEquivQuotientStabilizer Q x₀).symm_apply_apply ⟨x, hx⟩)
  · intro q b hb
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hb
    rw [hfiber_smul]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- A finite `Q`-set `α` (`Fintype.card Q = p ^ a`) with `p ∣ Fintype.card α` admits a `Q`-invariant
partition into blocks of cardinality `p`. -/
theorem exists_invariant_p_blocks_of_dvd {Q α : Type*} [Group Q] [Fintype Q]
    [_root_.MulAction Q α] [Fintype α] [DecidableEq α] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (hdvd : p ∣ Fintype.card α) :
    ∃ B : Finset (Finset α),
      (∀ b ∈ B, b.card = p) ∧
      (B : Set (Finset α)).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧
      ∀ (q : Q) (b : Finset α), b ∈ B → q • b ∈ B := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Fset : Finset α := Finset.univ.filter fun x ↦ ∀ q : Q, q • x = x
  let Nset : Finset α := Finset.univ.filter fun x ↦ ∃ q : Q, q • x ≠ x
  have hFN_disj : Disjoint Fset Nset := by
    rw [Finset.disjoint_left]
    intro x hxF hxN
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hxN).2
    exact hq ((Finset.mem_filter.mp hxF).2 q)
  have hFN_union : Fset ∪ Nset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fset, Nset]
    by_cases h : ∀ q : Q, q • x = x
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  let nonfixOrbits : Finset (Quotient (_root_.MulAction.orbitRel Q α)) :=
    Finset.univ.filter fun o ↦ Quotient.liftOn' o (fun x ↦ ∃ q : Q, q • x ≠ x)
      (fun x y ⟨q₀, hq₀⟩ ↦ propext ⟨fun ⟨q, hq⟩ ↦ ⟨q₀⁻¹ * q * q₀, fun heq ↦ by
          apply hq
          change q₀ • y = x at hq₀
          have h1 := congr_arg (fun t ↦ q₀ • t) heq
          simp only [mul_smul, smul_inv_smul, hq₀] at h1
          exact h1⟩,
        fun ⟨q, hq⟩ ↦ ⟨q₀ * q * q₀⁻¹, fun heq ↦ by
          apply hq
          change q₀ • y = x at hq₀
          have h1 := congr_arg (fun t ↦ q₀⁻¹ • t) heq
          simp only [mul_smul, inv_smul_smul, ← hq₀] at h1
          exact h1⟩⟩)
  have horbit_blocks : ∀ o ∈ nonfixOrbits, ∃ Bo : Finset (Finset α),
      (∀ b ∈ Bo, b.card = p) ∧
      (Bo : Set (Finset α)).PairwiseDisjoint id ∧
      (Bo.biUnion id : Set α) = {x : α | Quotient.mk'' x = o} ∧
      ∀ (q : Q) (b : Finset α), b ∈ Bo → q • b ∈ Bo := by
    intro o ho
    induction o using Quotient.inductionOn' with
    | h x₀ =>
      have hnotfix : ∃ q : Q, q • x₀ ≠ x₀ := (Finset.mem_filter.mp ho).2
      obtain ⟨Bo, hcard, hdisj, hsupp, hinv⟩ :=
        exists_imprimitive_blocks_of_orbit hp hQ x₀ hnotfix
      refine ⟨Bo, hcard, hdisj, ?_, hinv⟩
      rw [hsupp]
      ext y
      simp only [_root_.MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨g, hg⟩ ↦ Quotient.sound' ⟨g, hg⟩, fun h ↦ Quotient.exact' h⟩
  choose Bo hBo_card hBo_disj hBo_supp hBo_inv using fun (o : nonfixOrbits) ↦ horbit_blocks o.1 o.2
  have hN_dvd : p ∣ Nset.card := by
    have hN_eq : Nset = Finset.univ.biUnion (fun o : nonfixOrbits ↦ (Bo o).biUnion id) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq, true_and, Nset, Finset.mem_filter]
      constructor
      · intro hx
        let o : nonfixOrbits := ⟨Quotient.mk'' x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have hxmem : x ∈ (Bo o).biUnion id := by
          rw [← Finset.mem_coe, hBo_supp o]
          rfl
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxmem
        exact ⟨o, b, hb, hxb⟩
      · rintro ⟨o, b, hb, hxb⟩
        have hxmem : x ∈ ((Bo o).biUnion id : Set α) := Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩
        rw [hBo_supp o] at hxmem
        have ho_eq : Quotient.mk'' x = o.1 := hxmem
        have ho_mem := (Finset.mem_filter.mp o.2).2
        rw [← ho_eq] at ho_mem
        exact ho_mem
    rw [hN_eq, Finset.card_biUnion]
    · apply Finset.dvd_sum
      intro o _
      rw [Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hBo_disj o hb₁ hb₂ hne)]
      apply Finset.dvd_sum
      intro b hb
      change p ∣ b.card
      rw [hBo_card o b hb]
    · intro o₁ _ o₂ _ hne
      change Disjoint ((Bo o₁).biUnion id) ((Bo o₂).biUnion id)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 : x ∈ ((Bo o₁).biUnion id : Set α) := hx₁
      have h2 : x ∈ ((Bo o₂).biUnion id : Set α) := hx₂
      rw [hBo_supp o₁] at h1
      rw [hBo_supp o₂] at h2
      exact hne (Subtype.ext (h1.symm.trans h2))
  have hF_dvd : p ∣ Fset.card := by
    have hsum : Fset.card + Nset.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hFN_disj, hFN_union, Finset.card_univ]
    exact (Nat.dvd_add_left hN_dvd).mp (hsum.symm ▸ hdvd)
  obtain ⟨m, hm⟩ := hF_dvd
  let instFset : _root_.MulAction Q Fset :=
    { smul := fun _ x ↦ ⟨x.1, x.2⟩
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hF_card : @Fintype.card Fset inferInstance = p * m := by
    rw [Fintype.card_coe, hm]
  obtain ⟨BF_sub, hBF_card, hBF_disj, hBF_union, _⟩ :=
    @exists_fixed_blocks_of_mul Q Fset _ instFset inferInstance inferInstance p m hp.pos
      (fun _ _ ↦ rfl) hF_card
  let liftF : Finset Fset → Finset α := fun s ↦ s.map (Function.Embedding.subtype _)
  let BF : Finset (Finset α) := BF_sub.image liftF
  let BN : Finset (Finset α) := Finset.univ.biUnion (fun o : nonfixOrbits ↦ Bo o)
  refine ⟨BF ∪ BN, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hbF | hbN
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hbF
      rw [Finset.card_map, hBF_card s hs]
    · obtain ⟨o, -, hbo⟩ := Finset.mem_biUnion.mp hbN
      exact hBo_card o b hbo
  · intro b₁ hb₁ b₂ hb₂ hne
    rcases Finset.mem_union.mp hb₁ with hb₁F | hb₁N <;>
      rcases Finset.mem_union.mp hb₂ with hb₂F | hb₂N
    · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb₁F
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb₂F
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_map.mp hx₂
      have hy : y₁ = y₂ := by simpa using hy_eq.symm
      subst hy
      have hs_eq : s₁ = s₂ := by
        by_contra hsne
        exact Finset.disjoint_left.mp (hBF_disj hs₁ hs₂ hsne) hy₁ hy₂
      rw [hs_eq]
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hb₁F
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨o, -, hbo⟩ := Finset.mem_biUnion.mp hb₂N
      have hmem2 : (y : α) ∈ ((Bo o).biUnion id : Set α) := Finset.mem_biUnion.mpr ⟨b₂, hbo, hx₂⟩
      rw [hBo_supp o] at hmem2
      have ho_mem := (Finset.mem_filter.mp o.2).2
      have hEq : Quotient.mk'' (y : α) = o.1 := hmem2
      rw [← hEq] at ho_mem
      exact Finset.disjoint_left.mp hFN_disj y.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_mem⟩)
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hb₂F
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨o, -, hbo⟩ := Finset.mem_biUnion.mp hb₁N
      have hmem1 : (y : α) ∈ ((Bo o).biUnion id : Set α) := Finset.mem_biUnion.mpr ⟨b₁, hbo, hx₁⟩
      rw [hBo_supp o] at hmem1
      have ho_mem := (Finset.mem_filter.mp o.2).2
      have hEq : Quotient.mk'' (y : α) = o.1 := hmem1
      rw [← hEq] at ho_mem
      exact Finset.disjoint_left.mp hFN_disj y.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_mem⟩)
    · obtain ⟨o₁, -, hbo₁⟩ := Finset.mem_biUnion.mp hb₁N
      obtain ⟨o₂, -, hbo₂⟩ := Finset.mem_biUnion.mp hb₂N
      by_cases ho : o₁ = o₂
      · subst ho
        exact hBo_disj o₁ hbo₁ hbo₂ hne
      · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ho ?_
        have h1 : x ∈ ((Bo o₁).biUnion id : Set α) := Finset.mem_biUnion.mpr ⟨b₁, hbo₁, hx₁⟩
        have h2 : x ∈ ((Bo o₂).biUnion id : Set α) := Finset.mem_biUnion.mpr ⟨b₂, hbo₂, hx₂⟩
        rw [hBo_supp o₁] at h1
        rw [hBo_supp o₂] at h2
        exact Subtype.ext (h1.symm.trans h2)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hxF : x ∈ Fset
    · have hx_sub : (⟨x, hxF⟩ : Fset) ∈ BF_sub.biUnion id := by
        rw [hBF_union]
        exact Finset.mem_univ _
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx_sub
      refine ⟨liftF s, Or.inl (Finset.mem_image_of_mem _ hs),
        Finset.mem_map.mpr ⟨⟨x, hxF⟩, hxs, rfl⟩⟩
    · have hxN : ∃ q : Q, q • x ≠ x := by
        have hmem : x ∈ Fset ∪ Nset := hFN_union ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp ((Finset.mem_union.mp hmem).resolve_left hxF)).2
      let o : nonfixOrbits := ⟨Quotient.mk'' x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxN⟩⟩
      have hx_mem : x ∈ ((Bo o).biUnion id : Set α) := by
        rw [hBo_supp o]
        rfl
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx_mem
      exact ⟨b, Or.inr (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, hb⟩), hxb⟩
  · intro q b hb
    rcases Finset.mem_union.mp hb with hbF | hbN
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hbF
      have hfix_b : q • liftF s = liftF s := by
        ext x
        rw [Finset.mem_smul_finset]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨⟨y', hyF⟩, hy's, rfl⟩ := Finset.mem_map.mp hy
          have hqy : q • y' = y' := (Finset.mem_filter.mp hyF).2 q
          change q • y' ∈ liftF s
          rw [hqy]
          exact Finset.mem_map.mpr ⟨⟨y', hyF⟩, hy's, rfl⟩
        · intro hx
          obtain ⟨⟨x', hxF⟩, hx's, rfl⟩ := Finset.mem_map.mp hx
          exact ⟨x', Finset.mem_map.mpr ⟨⟨x', hxF⟩, hx's, rfl⟩, (Finset.mem_filter.mp hxF).2 q⟩
      rw [hfix_b]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    · obtain ⟨o, -, hbo⟩ := Finset.mem_biUnion.mp hbN
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, hBo_inv o q b hbo⟩)

/-- Coset lifting on a `z`-fixed block `B` of cardinality `p` (`orderOf z = p`): for any coset
representative `r : Q` there exists a bijection
`β : B ≃ {q : Q // (q : Q ⧸ Subgroup.zpowers z) = (r : Q ⧸ Subgroup.zpowers z)}` such that
`x ↦ β x • x` maps `B` bijectively onto `r • B`. -/
theorem exists_lift_fixed_block {Q α : Type*} [Group Q] [Finite Q] [_root_.MulAction Q α]
    [DecidableEq α] {p : ℕ} {z : Q} (hz_ord : orderOf z = p)
    (B : Finset α) (hBcard : B.card = p) (hBfix : ∀ x ∈ B, z • x = x)
    (r : Q) :
    ∃ β : B ≃ {q : Q // (q : Q ⧸ Subgroup.zpowers z) = (r : Q ⧸ Subgroup.zpowers z)},
      Set.BijOn (fun x : B ↦ (β x : Q) • (x : α)) Set.univ (r • B : Finset α) := by
  classical
  have := Fintype.ofFinite Q
  let Z := Subgroup.zpowers z
  have hZcard : Fintype.card Z = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz_ord]
  let fiberEquiv : Z ≃ {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} :=
    { toFun := fun u ↦ ⟨r * u.1, by
        rw [QuotientGroup.eq]
        simp [Z.inv_mem u.2]⟩
      invFun := fun q ↦ ⟨r⁻¹ * q.1, QuotientGroup.eq.mp q.2.symm⟩
      left_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left r u.1)
      right_inv := fun q ↦ Subtype.ext (mul_inv_cancel_left r q.1) }
  have hfiber_card : Fintype.card {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} = p := by
    rw [← Fintype.card_congr fiberEquiv, hZcard]
  have hB_eq : Fintype.card B = Fintype.card {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} := by
    rw [Fintype.card_coe, hBcard, hfiber_card]
  let β : B ≃ {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} := Fintype.equivOfCardEq hB_eq
  have heval : ∀ x : B, (β x : Q) • (x : α) = r • (x : α) := by
    intro x
    have hq : (β x : Q ⧸ Z) = (r : Q ⧸ Z) := (β x).2
    have hmem : r⁻¹ * (β x : Q) ∈ Z := QuotientGroup.eq.mp hq.symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpow : (β x : Q) = r * z ^ k := by rw [hk, mul_inv_cancel_left]
    rw [hpow, mul_smul]
    have hzpow : (z ^ k) • (x : α) = (x : α) := by
      clear hk hpow hmem hq
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, hBfix x.1 x.2, ih]
      | pred k ih =>
        have hinv : z⁻¹ • (x : α) = (x : α) := by
          calc z⁻¹ • (x : α) = z⁻¹ • (z • (x : α)) := by rw [hBfix x.1 x.2]
            _ = (x : α) := inv_smul_smul z x.1
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
    rw [hzpow]
  refine ⟨β, ?_, ?_, ?_⟩
  · intro x _
    change (β x : Q) • (x : α) ∈ (r • B : Finset α)
    rw [heval x]
    exact Finset.mem_smul_finset.mpr ⟨x.1, x.2, rfl⟩
  · intro x₁ _ x₂ _ h12
    change (β x₁ : Q) • (x₁ : α) = (β x₂ : Q) • (x₂ : α) at h12
    rw [heval x₁, heval x₂] at h12
    exact Subtype.ext (_root_.MulAction.injective r h12)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hy
    exact ⟨⟨x, hx⟩, Set.mem_univ _, heval ⟨x, hx⟩⟩

/-- Coset lifting on a free `Z`-orbit `B` of odd prime cardinality `p` (`orderOf z = p`, `Odd p`):
there exists a bijection
`β : B ≃ {q : Q // (q : Q ⧸ Subgroup.zpowers z) = (r : Q ⧸ Subgroup.zpowers z)}` such that
`x ↦ β x • x` maps `B` bijectively onto `r • B`. -/
theorem exists_lift_free_orbit_odd {Q α : Type*} [Group Q] [Finite Q] [_root_.MulAction Q α]
    [DecidableEq α] {p : ℕ} (hp : p.Prime) (hodd : Odd p) {z : Q}
    (hz_ord : orderOf z = p)
    (B : Finset α) (y₀ : α) (hB_eq : B = Finset.univ.image (fun t : Fin p ↦ (z ^ t.val) • y₀))
    (hB_card : B.card = p) (r : Q) :
    ∃ β : B ≃ {q : Q // (q : Q ⧸ Subgroup.zpowers z) = (r : Q ⧸ Subgroup.zpowers z)},
      Set.BijOn (fun x : B ↦ (β x : Q) • (x : α)) Set.univ (r • B : Finset α) := by
  classical
  have := Fintype.ofFinite Q
  let Z := Subgroup.zpowers z
  have hz_pow_zmod : ∀ k : ℕ, z ^ (k % p) = z ^ k := fun k ↦ by
    rw [← hz_ord, pow_mod_orderOf]
  have hinj_orb : Function.Injective (fun t : Fin p ↦ (z ^ t.val) • y₀) := by
    have hcard_img : (Finset.univ.image (fun t : Fin p ↦ (z ^ t.val) • y₀)).card =
        (Finset.univ : Finset (Fin p)).card := by
      rw [← hB_eq, hB_card, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.card_image_iff.mp hcard_img
    exact fun a b hab ↦ hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hsurj_B : ∀ x ∈ B, ∃ t : Fin p, (z ^ t.val) • y₀ = x := by
    intro x hx
    rw [hB_eq, Finset.mem_image] at hx
    obtain ⟨t, -, rfl⟩ := hx
    exact ⟨t, rfl⟩
  have hmem_orb : ∀ t : Fin p, (z ^ t.val) • y₀ ∈ B := fun t ↦ by
    rw [hB_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  let orbEquiv : Fin p ≃ B :=
    { toFun := fun t ↦ ⟨(z ^ t.val) • y₀, hmem_orb t⟩
      invFun := fun x ↦ Classical.choose (hsurj_B x.1 x.2)
      left_inv := fun t ↦ hinj_orb (Classical.choose_spec (hsurj_B ((z ^ t.val) • y₀) (hmem_orb t)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hsurj_B x.1 x.2)) }
  let mul2Fin : Fin p → Fin p := fun t ↦ ⟨(2 * t.val) % p, Nat.mod_lt _ hp.pos⟩
  have h_fin2_bij : Function.Bijective mul2Fin := by
    have hnotdvd : ¬ p ∣ 2 := fun h2 ↦ by
      have hle := Nat.le_of_dvd (by decide) h2
      have hge := hp.two_le
      have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have haux : ∀ a b : Fin p, a.val ≤ b.val → mul2Fin a = mul2Fin b → a = b := by
      intro a b hab heq
      have hmod : (2 * a.val) % p = (2 * b.val) % p := congr_arg Fin.val heq
      have hdvd_diff : p ∣ 2 * (b.val - a.val) := by
        rw [Nat.mul_sub]
        exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
      have hdvd : p ∣ b.val - a.val := (hp.dvd_mul.mp hdvd_diff).resolve_left hnotdvd
      have hzero : b.val - a.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      exact Fin.ext (by omega)
    refine Finite.injective_iff_bijective.mp fun t₁ t₂ h12 ↦ ?_
    rcases le_total t₁.val t₂.val with h | h
    · exact haux t₁ t₂ h h12
    · exact (haux t₂ t₁ h h12.symm).symm
  have hZcard : Fintype.card Z = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz_ord]
  let zEquiv : Z ≃ {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} :=
    { toFun := fun u ↦ ⟨r * u.1, QuotientGroup.eq.mpr (by
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact Z.inv_mem u.2)⟩
      invFun := fun q ↦ ⟨r⁻¹ * q.1, QuotientGroup.eq.mp q.2.symm⟩
      left_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left r u.1)
      right_inv := fun q ↦ Subtype.ext (mul_inv_cancel_left r q.1) }
  have hfiber_card : Fintype.card {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} = p := by
    rw [← Fintype.card_congr zEquiv, hZcard]
  let toFiber : Fin p → {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} :=
    fun t ↦ ⟨r * z ^ t.val, QuotientGroup.eq.mpr (by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact Z.inv_mem (Subgroup.mem_zpowers_iff.mpr ⟨(t.val : ℤ), zpow_natCast z t.val⟩))⟩
  have htoFiber_inj : Function.Injective toFiber := by
    intro t₁ t₂ h12
    have hq : r * z ^ t₁.val = r * z ^ t₂.val := congr_arg Subtype.val h12
    have hz : z ^ t₁.val = z ^ t₂.val := mul_left_cancel hq
    exact hinj_orb (by dsimp only; rw [hz])
  let fiberEquiv : Fin p ≃ {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} :=
    Equiv.ofBijective toFiber
      ((Fintype.bijective_iff_injective_and_card toFiber).mpr
        ⟨htoFiber_inj, by rw [Fintype.card_fin, hfiber_card]⟩)
  let β : B ≃ {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} := orbEquiv.symm.trans fiberEquiv
  refine ⟨β, ?_⟩
  have heval : ∀ t : Fin p,
      (β (orbEquiv t) : Q) • (orbEquiv t : α) = r • (z ^ (mul2Fin t).val) • y₀ := by
    intro t
    have hβt : (β (orbEquiv t) : Q) = r * z ^ t.val := by
      simp [β, fiberEquiv, toFiber]
    rw [hβt]
    change (r * z ^ t.val) • ((z ^ t.val) • y₀) = r • (z ^ ((2 * t.val) % p)) • y₀
    rw [mul_smul, ← mul_smul (z ^ t.val), ← pow_add, ← two_mul, hz_pow_zmod]
  have hmaps : Set.MapsTo (fun x : B ↦ (β x : Q) • (x : α)) Set.univ (r • B : Finset α) := by
    intro x _
    obtain ⟨t, rfl⟩ := orbEquiv.surjective x
    change (β (orbEquiv t) : Q) • (orbEquiv t : α) ∈ (r • B : Finset α)
    rw [heval t, Finset.mem_smul_finset]
    exact ⟨(z ^ (mul2Fin t).val) • y₀, hmem_orb (mul2Fin t), rfl⟩
  have hinj : Set.InjOn (fun x : B ↦ (β x : Q) • (x : α)) Set.univ := by
    intro x₁ _ x₂ _ h12
    obtain ⟨t₁, rfl⟩ := orbEquiv.surjective x₁
    obtain ⟨t₂, rfl⟩ := orbEquiv.surjective x₂
    change (β (orbEquiv t₁) : Q) • (orbEquiv t₁ : α) =
      (β (orbEquiv t₂) : Q) • (orbEquiv t₂ : α) at h12
    rw [heval t₁, heval t₂] at h12
    exact congrArg orbEquiv (h_fin2_bij.injective (hinj_orb (_root_.MulAction.injective r h12)))
  have hsurj : Set.SurjOn (fun x : B ↦ (β x : Q) • (x : α)) Set.univ (r • B : Finset α) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_smul_finset] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hB_eq, Finset.mem_image] at hw
    obtain ⟨s, -, rfl⟩ := hw
    obtain ⟨t, rfl⟩ := h_fin2_bij.surjective s
    exact ⟨orbEquiv t, Set.mem_univ _, heval t⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- Every nontrivial finite `p`-group of order `p ^ (a + 1)` has a central element of order `p`. -/
theorem exists_central_order_eq_prime {Q : Type*} [Group Q] [Fintype Q]
    {p a : ℕ} (hp : p.Prime) (hQ : Fintype.card Q = p ^ (a + 1)) :
    ∃ z ∈ Subgroup.center Q, orderOf z = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p Q := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hQ])
  have hnt : Nontrivial Q :=
    Fintype.one_lt_card_iff_nontrivial.mp (hQ.symm ▸ one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a))
  have hc_nt : Nontrivial (Subgroup.center Q) := hpg.center_nontrivial
  have hc_pg : IsPGroup p (Subgroup.center Q) := IsPGroup.to_subgroup hpg _
  have hdvd : p ∣ Fintype.card (Subgroup.center Q) := by
    obtain ⟨k, hkpos, hk⟩ := hc_pg.nontrivial_iff_card.mp hc_nt
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk]
    exact dvd_pow_self p hkpos.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center Q) p hdvd
  exact ⟨z.1, z.2, by rwa [Subgroup.orderOf_coe]⟩

/-- For a finite `p`-group `Q` of order `p ^ (a + 1)` acting on `α` of size `p ^ (a + 1) - 1`,
there are at least `p - 1` global `Q`-fixed points. -/
theorem pGroup_fixedPoints_card_ge_pred {Q α : Type*} [Group Q] [Fintype Q]
    [_root_.MulAction Q α] [Fintype α] [DecidableEq α]
    {p a : ℕ} (hp : p.Prime) (hQ : Fintype.card Q = p ^ (a + 1))
    (hα : Fintype.card α = p ^ (a + 1) - 1) :
    p - 1 ≤ (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p Q := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hQ])
  have hcongr := hpg.card_modEq_card_fixedPoints α
  have hfix_card : (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card =
      Nat.card (_root_.MulAction.fixedPoints Q α) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmod_pred : Nat.card α ≡ p - 1 [MOD p] := by
    rw [Nat.card_eq_fintype_card, hα, Nat.ModEq]
    have hpow : p ^ (a + 1) = p * p ^ a := by rw [pow_succ']
    have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hsub : p ^ (a + 1) - 1 = p * (p ^ a - 1) + (p - 1) := by
      rw [hpow]
      have hp1 : 1 ≤ p := hp.pos
      zify [hp1, hpos, show 1 ≤ p * p ^ a from Nat.mul_pos hp.pos hpos]
      ring
    rw [hsub, Nat.mul_add_mod]
  have hmod_fix : (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card ≡ p - 1 [MOD p] := by
    rw [hfix_card]
    exact hcongr.symm.trans hmod_pred
  have hmod_eq : (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card % p = p - 1 := by
    rw [Nat.ModEq] at hmod_fix
    rw [hmod_fix, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
  calc p - 1 = (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card % p := hmod_eq.symm
    _ ≤ (Finset.univ.filter fun x : α ↦ ∀ q : Q, q • x = x).card := Nat.mod_le _ p

/-- Inductive step assembler: given a `Q`-invariant `p`-block partition `J` of `α \ B₀` (`Z`
fixes every block setwise, `Q ⧸ Z` has a non-identity transversal on `J`, and each block lifts),
builds a non-identity transversal of `Q` on `α`. -/
theorem hasNonidTransversal_of_block_lift {Q α : Type*} [Group Q] [Finite Q]
    [_root_.MulAction Q α] [Fintype α] [DecidableEq α]
    {p : ℕ} {z : Q} (hz_ord : orderOf z = p)
    [(Subgroup.zpowers z).Normal]
    (B₀ : Finset α) (hB₀_card : B₀.card = p - 1) (hB₀_fix : ∀ x ∈ B₀, ∀ q : Q, q • x = x)
    (J : Finset (Finset α)) (hJ_disj : (J : Set (Finset α)).PairwiseDisjoint id)
    (hJ_supp : J.biUnion id = Finset.univ \ B₀)
    (hJ_inv : ∀ (q : Q) (b : Finset α), b ∈ J → q • b ∈ J)
    (hJ_zfix : ∀ b ∈ J, z • b = b)
    (hIH : ∀ [_root_.MulAction (Q ⧸ Subgroup.zpowers z) J],
      (∀ (q : Q) (b : J), ((q : Q ⧸ Subgroup.zpowers z) • b : J).1 = q • b.1) →
      HasNonidTransversal (Q ⧸ Subgroup.zpowers z) J)
    (hlift : ∀ b ∈ J, ∀ r : Q,
      ∃ β : b ≃ {q : Q // (q : Q ⧸ Subgroup.zpowers z) = (r : Q ⧸ Subgroup.zpowers z)},
        Set.BijOn (fun x : b ↦ (β x : Q) • (x : α)) Set.univ (r • b : Finset α)) :
    HasNonidTransversal Q α := by
  classical
  have := Fintype.ofFinite Q
  let Z := Subgroup.zpowers z
  have hZ_sub : ∀ b ∈ J, ∀ u ∈ Z, u • b = b := by
    intro b hb u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    clear hu
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, mul_smul, hJ_zfix b hb, ih]
    | pred k ih =>
      have hinv : z⁻¹ • b = b := by
        calc z⁻¹ • b = z⁻¹ • (z • b) := by rw [hJ_zfix b hb]
          _ = b := inv_smul_smul z b
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
  have hQbar_well : ∀ (q₁ q₂ : Q), (q₁ : Q ⧸ Z) = (q₂ : Q ⧸ Z) →
      ∀ b ∈ J, q₁ • b = q₂ • b := by
    intro q₁ q₂ hq b hb
    have hmem : q₁⁻¹ * q₂ ∈ Z := QuotientGroup.eq.mp hq
    have hinv : (q₁⁻¹ * q₂) • b = b := hZ_sub b hb _ hmem
    calc q₁ • b = q₁ • ((q₁⁻¹ * q₂) • b) := by rw [hinv]
      _ = q₂ • b := by rw [← mul_smul, mul_inv_cancel_left]
  let instQbarJ : _root_.MulAction (Q ⧸ Z) J :=
    { smul := fun qb b ↦ Quotient.liftOn' qb
        (fun q ↦ ⟨q • b.1, hJ_inv q b.1 b.2⟩)
        (fun q₁ q₂ hrel ↦ Subtype.ext <| hQbar_well q₁ q₂
          (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hrel)) b.1 b.2)
      one_smul := fun b ↦ Subtype.ext (one_smul Q b.1)
      mul_smul := fun qb₁ qb₂ b ↦ by
        induction qb₁ using QuotientGroup.induction_on with
        | H q₁ =>
          induction qb₂ using QuotientGroup.induction_on with
          | H q₂ =>
            exact Subtype.ext (mul_smul q₁ q₂ b.1) }
  obtain ⟨c, hc_bij⟩ := @hIH instQbarJ (fun _ _ ↦ rfl)
  have hZcard : Fintype.card Z = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz_ord]
  let Znonid := {q : Q // q ∈ Z ∧ q ≠ 1}
  have hZnonid_card : Fintype.card Znonid = p - 1 := by
    let e : Znonid ≃ {u : Z // u ≠ 1} :=
      { toFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, fun h ↦ q.2.2 (congr_arg Subtype.val h)⟩
        invFun := fun u ↦ ⟨u.1.1, u.1.2, fun h ↦ u.2 (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hZcard]
  let β₀ : B₀ ≃ Znonid := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hB₀_card, hZnonid_card])
  have hlift_spec : ∀ b : J,
      ∃ (r : Q) (β : b.1 ≃ {q : Q // (q : Q ⧸ Z) = (c b : Q ⧸ Z)}),
        (r : Q ⧸ Z) = (c b : Q ⧸ Z) ∧
        Set.BijOn (fun x : b.1 ↦ (β x : Q) • (x : α)) Set.univ (r • b.1 : Finset α) := by
    intro b
    obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (c b : Q ⧸ Z)
    obtain ⟨β, hβ⟩ := hlift b.1 b.2 r
    let eqv : {q : Q // (q : Q ⧸ Z) = (r : Q ⧸ Z)} ≃ {q : Q // (q : Q ⧸ Z) = (c b : Q ⧸ Z)} :=
      Equiv.subtypeEquivRight fun q ↦ by rw [hr]
    refine ⟨r, β.trans eqv, hr, ?_⟩
    simpa [eqv] using hβ
  choose rOf βOf hrOf hβOf using hlift_spec
  have hx_mem_J : ∀ x : α, x ∉ B₀ → ∃ b ∈ J, x ∈ b := by
    intro x hx
    have hx' : x ∈ Finset.univ \ B₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [← hJ_supp] at hx'
    exact Finset.mem_biUnion.mp hx'
  let bOf : ∀ x : α, x ∉ B₀ → J := fun x hx ↦
    ⟨Classical.choose (hx_mem_J x hx), (Classical.choose_spec (hx_mem_J x hx)).1⟩
  have hx_in_bOf : ∀ (x : α) (hx : x ∉ B₀), x ∈ (bOf x hx : Finset α) :=
    fun x hx ↦ (Classical.choose_spec (hx_mem_J x hx)).2
  let fFun : α → Q := fun x ↦
    if hx : x ∈ B₀ then (β₀ ⟨x, hx⟩ : Q)
    else (βOf (bOf x hx) ⟨x, hx_in_bOf x hx⟩ : Q)
  have hf_ne : ∀ x : α, fFun x ≠ 1 := by
    intro x
    by_cases hx : x ∈ B₀
    · simp only [fFun, hx, ↓reduceDIte]
      exact (β₀ ⟨x, hx⟩).2.2
    · simp only [fFun, hx, ↓reduceDIte]
      intro h1
      have hq : ((βOf (bOf x hx) ⟨x, hx_in_bOf x hx⟩ : Q) : Q ⧸ Z) = (c (bOf x hx) : Q ⧸ Z) :=
        (βOf (bOf x hx) ⟨x, hx_in_bOf x hx⟩).2
      rw [h1, QuotientGroup.mk_one] at hq
      exact (c (bOf x hx)).2 hq.symm
  have hf_inj : Function.Injective fFun := by
    intro x₁ x₂ h12
    by_cases h1 : x₁ ∈ B₀ <;> by_cases h2 : x₂ ∈ B₀
    · simp only [fFun, h1, h2, ↓reduceDIte] at h12
      exact congr_arg Subtype.val (β₀.injective (Subtype.ext h12))
    · simp only [fFun, h1, h2, ↓reduceDIte] at h12
      exfalso
      have hmemZ : (βOf (bOf x₂ h2) ⟨x₂, hx_in_bOf x₂ h2⟩ : Q) ∈ Z := by
        rw [← h12]
        exact (β₀ ⟨x₁, h1⟩).2.1
      have hq1 : ((βOf (bOf x₂ h2) ⟨x₂, hx_in_bOf x₂ h2⟩ : Q) : Q ⧸ Z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmemZ
      have hq2 := (βOf (bOf x₂ h2) ⟨x₂, hx_in_bOf x₂ h2⟩).2
      exact (c (bOf x₂ h2)).2 (hq2.symm.trans hq1)
    · simp only [fFun, h1, h2, ↓reduceDIte] at h12
      exfalso
      have hmemZ : (βOf (bOf x₁ h1) ⟨x₁, hx_in_bOf x₁ h1⟩ : Q) ∈ Z := by
        rw [h12]
        exact (β₀ ⟨x₂, h2⟩).2.1
      have hq1 : ((βOf (bOf x₁ h1) ⟨x₁, hx_in_bOf x₁ h1⟩ : Q) : Q ⧸ Z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmemZ
      have hq2 := (βOf (bOf x₁ h1) ⟨x₁, hx_in_bOf x₁ h1⟩).2
      exact (c (bOf x₁ h1)).2 (hq2.symm.trans hq1)
    · simp only [fFun, h1, h2, ↓reduceDIte] at h12
      have hq1 := (βOf (bOf x₁ h1) ⟨x₁, hx_in_bOf x₁ h1⟩).2
      have hq2 := (βOf (bOf x₂ h2) ⟨x₂, hx_in_bOf x₂ h2⟩).2
      have hc_eq : c (bOf x₁ h1) = c (bOf x₂ h2) := Subtype.ext (by rw [← hq1, ← hq2, h12])
      have hb_eq : bOf x₁ h1 = bOf x₂ h2 := c.injective hc_eq
      have hblk_inj : ∀ {b₁ b₂ : J} {y₁ : b₁.1} {y₂ : b₂.1}, b₁ = b₂ →
          (βOf b₁ y₁ : Q) = (βOf b₂ y₂ : Q) → (y₁ : α) = (y₂ : α) := by
        intro b₁ b₂ y₁ y₂ hbe heq
        subst hbe
        exact congr_arg Subtype.val ((βOf b₁).injective (Subtype.ext heq))
      exact hblk_inj hb_eq h12
  have heq_img : ∀ b : J, rOf b • (b : Finset α) = ((c b : Q ⧸ Z) • b : J).1 := by
    intro b
    have hr := hrOf b
    change rOf b • b.1 = (Quotient.liftOn' (c b : Q ⧸ Z)
      (fun q ↦ (⟨q • b.1, hJ_inv q b.1 b.2⟩ : J)) _).1
    rw [← hr]
    rfl
  have heval_bij : Function.Bijective (fun x : α ↦ fFun x • x) := by
    refine Finite.injective_iff_bijective.mp fun x₁ x₂ h12 ↦ ?_
    by_cases h1 : x₁ ∈ B₀ <;> by_cases h2 : x₂ ∈ B₀
    · simp only [fFun, h1, h2, ↓reduceDIte] at h12
      rw [hB₀_fix x₁ h1 _, hB₀_fix x₂ h2 _] at h12
      exact h12
    · exfalso
      have hlhs : fFun x₁ • x₁ = x₁ := by
        simp only [fFun, h1, ↓reduceDIte]
        exact hB₀_fix x₁ h1 _
      have hrhs_mem : fFun x₂ • x₂ ∈ rOf (bOf x₂ h2) • (bOf x₂ h2 : Finset α) := by
        simp only [fFun, h2, ↓reduceDIte]
        exact (hβOf (bOf x₂ h2)).1 (Set.mem_univ _)
      rw [heq_img] at hrhs_mem
      have hx1_in_J : x₁ ∈ J.biUnion id :=
        Finset.mem_biUnion.mpr ⟨_, ((c (bOf x₂ h2) : Q ⧸ Z) • bOf x₂ h2).2,
          hlhs ▸ h12 ▸ hrhs_mem⟩
      rw [hJ_supp, Finset.mem_sdiff] at hx1_in_J
      exact hx1_in_J.2 h1
    · exfalso
      have hrhs : fFun x₂ • x₂ = x₂ := by
        simp only [fFun, h2, ↓reduceDIte]
        exact hB₀_fix x₂ h2 _
      have hlhs_mem : fFun x₁ • x₁ ∈ rOf (bOf x₁ h1) • (bOf x₁ h1 : Finset α) := by
        simp only [fFun, h1, ↓reduceDIte]
        exact (hβOf (bOf x₁ h1)).1 (Set.mem_univ _)
      rw [heq_img] at hlhs_mem
      have hx2_in_J : x₂ ∈ J.biUnion id :=
        Finset.mem_biUnion.mpr ⟨_, ((c (bOf x₁ h1) : Q ⧸ Z) • bOf x₁ h1).2,
          hrhs ▸ h12.symm ▸ hlhs_mem⟩
      rw [hJ_supp, Finset.mem_sdiff] at hx2_in_J
      exact hx2_in_J.2 h2
    · have hmem1 : fFun x₁ • x₁ ∈ rOf (bOf x₁ h1) • (bOf x₁ h1 : Finset α) := by
        simp only [fFun, h1, ↓reduceDIte]
        exact (hβOf (bOf x₁ h1)).1 (Set.mem_univ _)
      have hmem2 : fFun x₂ • x₂ ∈ rOf (bOf x₂ h2) • (bOf x₂ h2 : Finset α) := by
        simp only [fFun, h2, ↓reduceDIte]
        exact (hβOf (bOf x₂ h2)).1 (Set.mem_univ _)
      rw [heq_img] at hmem1 hmem2
      have hdisj_or_eq : (c (bOf x₁ h1) : Q ⧸ Z) • bOf x₁ h1 =
          (c (bOf x₂ h2) : Q ⧸ Z) • bOf x₂ h2 := by
        by_contra hne
        have hd := hJ_disj ((c (bOf x₁ h1) : Q ⧸ Z) • bOf x₁ h1).2
          ((c (bOf x₂ h2) : Q ⧸ Z) • bOf x₂ h2).2 (fun h ↦ hne (Subtype.ext h))
        exact Finset.disjoint_left.mp hd hmem1 (h12 ▸ hmem2)
      have hb_eq : bOf x₁ h1 = bOf x₂ h2 := hc_bij.injective hdisj_or_eq
      simp only [fFun, h1, h2, ↓reduceDIte] at h12
      have hblk_eval_inj : ∀ {b₁ b₂ : J} {y₁ : b₁.1} {y₂ : b₂.1}, b₁ = b₂ →
          (βOf b₁ y₁ : Q) • (y₁ : α) = (βOf b₂ y₂ : Q) • (y₂ : α) → (y₁ : α) = (y₂ : α) := by
        intro b₁ b₂ y₁ y₂ hbe heq
        subst hbe
        exact congr_arg Subtype.val ((hβOf b₁).2.1 (Set.mem_univ y₁) (Set.mem_univ y₂) heq)
      exact hblk_eval_inj hb_eq h12
  exact ⟨⟨fun x ↦ ⟨fFun x, hf_ne x⟩, fun x₁ x₂ h ↦ hf_inj (congr_arg Subtype.val h)⟩,
    heval_bij⟩

end PGroupBlocks

end PaperLib.MulAction
