module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Sequenceable.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.Sequenceable.SmallGroups

/-!
# Base-Case Terraces for Cyclic, Symmetric, Dihedral, and Even Abelian Groups

Explicit terrace constructions for the four base-case group families arising in the inductive
proof that central quotients of finite solvable binary groups not isomorphic to `Q₈` are terraced:
finite cyclic groups `ZMod n`, subgroups of `Equiv.Perm (Fin 4)` of order `≥ 8`, dihedral groups
`DihedralGroup (4 * k)` and `DihedralGroup (2 ^ r)`, and even products `ZMod 2 × ZMod (2 * m)` and
`DihedralGroup m × Multiplicative (ZMod 2) ≃* DihedralGroup (2 * m)` for odd `m ≥ 3`.

## Main definitions

- `PaperLib.AndersonIhrig.dihedralGroupProdZModTwoMulEquiv`: explicit multiplicative isomorphism
  `(DihedralGroup m × Multiplicative (ZMod 2)) ≃* DihedralGroup (2 * m)` for odd `m`.

## Main results

- `PaperLib.AndersonIhrig.isAddTerraced_zmod`, `PaperLib.AndersonIhrig.isTerraced_zmod`:
  every finite cyclic group `ZMod n` (`[NeZero n]`) is terraced.
- `PaperLib.AndersonIhrig.isTerraced_alternatingGroup_fin_four`,
  `PaperLib.AndersonIhrig.isTerraced_perm_fin_four`,
  `PaperLib.AndersonIhrig.isTerraced_of_subgroup_perm_fin_four_of_eight_le`:
  `A₄`, `S₄`, and every finite group of order `≥ 8` embedding into `S₄` are terraced.
- `PaperLib.AndersonIhrig.isTerraced_dihedralGroup_four_mul`,
  `PaperLib.AndersonIhrig.isTerraced_dihedralGroup_two_pow`:
  `DihedralGroup (4 * k)` (`k ≥ 1`) and `DihedralGroup (2 ^ r)` (`r ≥ 2`) are terraced.
- `PaperLib.AndersonIhrig.isAddTerraced_zmod_two_prod_two_mul_odd`,
  `PaperLib.AndersonIhrig.isTerraced_dihedralGroup_two_mul_odd`,
  `PaperLib.AndersonIhrig.isTerraced_dihedralGroup_odd_prod_zmod_two`:
  `ZMod 2 × ZMod (2 * m)`, `DihedralGroup (2 * m)`, and `DihedralGroup m × Multiplicative (ZMod 2)`
  are terraced for odd `m ≥ 3`.

## References

- E. J. Williams (1949), *Experimental designs balanced for the estimation of residual effects of
  treatments*, Austral. J. Sci. Res. Ser. A **2**, 149–168.
- R. A. Bailey (1984), *Quasi-complete Latin squares: construction and randomization*,
  J. Roy. Statist. Soc. Ser. B **46**(2), 323–334.
- B. A. Anderson and E. C. Ihrig (1993), *Symmetric sequencings of non-solvable groups*,
  J. Combin. Des. **1**(1), 3–14.
-/

public section

namespace PaperLib.AndersonIhrig

/-! ### 1. Williams's Alternating Bijection and Cyclic Terraces -/

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by split_ifs; rfl

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by split_ifs; rfl

private lemma mod_eq_ite_sub {x M : ℕ} (hx : x < 2 * M) :
    x % M = if x < M then x else x - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show x = x - M + M by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def zAlt (L j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else L - 1 - j / 2
private def zAltInv (L y : ℕ) : ℕ := if 2 * y < L then 2 * y else 2 * (L - 1 - y) + 1

private lemma zAlt_lt {L j : ℕ} (hj : j < L) : zAlt L j < L := by
  dsimp only [zAlt]; split_ifs <;> omega

private lemma zAltInv_zAlt {L j : ℕ} (hj : j < L) : zAltInv L (zAlt L j) = j := by
  dsimp only [zAlt, zAltInv]; split_ifs <;> omega

private lemma zAlt_sub_pred {L k : ℕ} (hk1 : 1 ≤ k) (hkL : k < L) :
    (zAlt L k : ℤ) - (zAlt L (k - 1) : ℤ) =
      if k % 2 = 1 then ((L - k : ℕ) : ℤ) else -((L - k : ℕ) : ℤ) := by
  dsimp only [zAlt]; split_ifs <;> omega

private lemma zAlt_cast_sub_pred {N L k : ℕ} (hk1 : 1 ≤ k) (hkL : k < L) :
    (zAlt L k : ZMod N) - (zAlt L (k - 1) : ZMod N) = ((L - k : ℕ) : ZMod N) ∨
      (zAlt L k : ZMod N) - (zAlt L (k - 1) : ZMod N) = -((L - k : ℕ) : ZMod N) := by
  have hz := congr_arg (Int.cast : ℤ → ZMod N) (zAlt_sub_pred hk1 hkL); push_cast at hz
  by_cases hp : k % 2 = 1
  · left; simpa [hp] using hz
  · right; simpa [hp] using hz

private lemma bijective_fin_to_zmod_of_leftInv {M : ℕ} [NeZero M] (f g : ℕ → ℕ)
    (hf_lt : ∀ a < M, f a < M) (hleft : ∀ a < M, g (f a) = a) :
    Function.Bijective (fun i : Fin M ↦ (f i.1 : ZMod M)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
  have hval_at : ∀ u : Fin M, ((f u.1 : ZMod M)).val = f u.1 := fun u ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hf_lt u.1 u.2)]
  have hval : f i.1 = f j.1 := hval_at i ▸ hval_at j ▸ congr_arg ZMod.val hij
  exact Fin.ext (by rw [← hleft i.1 i.2, ← hleft j.1 j.2, hval])

private lemma eq_or_eq_inv_of_pair {G : Type*} [Group G] {q u : G} (hq : q = u ∨ q = u⁻¹)
    (a : G) : (q = a ∨ q = a⁻¹) ↔ (u = a ∨ u = a⁻¹) := by
  rcases hq with rfl | rfl
  · rfl
  · exact ⟨fun h ↦ h.elim (Or.inr ∘ inv_eq_iff_eq_inv.mp) (fun h2 ↦ Or.inl (inv_injective h2)),
      fun h ↦ h.elim (Or.inr ∘ congr_arg Inv.inv) (Or.inl ∘ inv_eq_iff_eq_inv.mpr)⟩

private lemma eq_of_pair_of_sq_eq_one {G : Type*} [Group G] {q u a : G} (hq : q = u ∨ q = u⁻¹)
    (ha : a ^ 2 = 1) : q = a ↔ u = a := by
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using ha)
  rcases hq with rfl | rfl
  · rfl
  · rw [inv_eq_iff_eq_inv, hainv]

private lemma eq_or_eq_neg_of_pair {A : Type*} [AddGroup A] {d u : A} (hd : d = u ∨ d = -u)
    (a : A) : (d = a ∨ d = -a) ↔ (u = a ∨ u = -a) := by
  rcases hd with rfl | rfl
  · rfl
  · exact ⟨fun h ↦ h.elim (Or.inr ∘ neg_eq_iff_eq_neg.mp) (fun h2 ↦ Or.inl (neg_injective h2)),
      fun h ↦ h.elim (Or.inr ∘ congr_arg Neg.neg) (Or.inl ∘ neg_eq_iff_eq_neg.mpr)⟩

private lemma eq_of_pair_of_two_nsmul_eq_zero {A : Type*} [AddGroup A] {d u a : A}
    (hd : d = u ∨ d = -u) (ha : 2 • a = 0) : d = a ↔ u = a := by
  have haneg : -a = a := neg_eq_of_add_eq_zero_left (by simpa [two_nsmul] using ha)
  rcases hd with rfl | rfl
  · rfl
  · rw [neg_eq_iff_eq_neg, haneg]

private def zmodWilliamsSeq (n : ℕ) (i : Fin n) : ZMod n := (zAlt n i.1 : ZMod n)

private lemma addConsecutiveDiff_zmodWilliamsSeq {n : ℕ} (i : Fin n) (hi : 1 ≤ i.1) :
    addConsecutiveDiff (zmodWilliamsSeq n) i = ((n - i.1 : ℕ) : ZMod n) ∨
      addConsecutiveDiff (zmodWilliamsSeq n) i = -((n - i.1 : ℕ) : ZMod n) := by
  rw [addConsecutiveDiff_of_pos _ (by omega), neg_add_eq_sub]; exact zAlt_cast_sub_pred hi i.2

/-- Every finite cyclic additive group `ZMod n` (`[NeZero n]`) is additively terraced via
Williams's alternating sequence. -/
theorem isAddTerraced_zmod (n : ℕ) [NeZero n] : IsAddTerraced (ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨n, zmodWilliamsSeq n, (isAddTerrace_iff _).mpr ⟨?_, ?_, ?_⟩⟩
  · exact bijective_fin_to_zmod_of_leftInv (zAlt n) (zAltInv n)
      (fun _ hj ↦ zAlt_lt hj) (fun _ hj ↦ zAltInv_zAlt hj)
  · intro a ha
    have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
    have haneg0 : -a ≠ 0 := neg_ne_zero.mpr ha0
    have hane : a ≠ -a := fun h ↦ ha (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel a)
    have haval : 0 < a.val ∧ a.val < n :=
      ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha0), a.val_lt⟩
    have hnaval : 0 < (-a).val ∧ (-a).val < n :=
      ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero (-a)).not.mpr haneg0), (-a).val_lt⟩
    let i₁ : Fin n := ⟨n - a.val, by omega⟩
    let i₂ : Fin n := ⟨n - (-a).val, by omega⟩
    have hne : i₁ ≠ i₂ := fun heq ↦ hane <| ZMod.val_injective n <| by
      have hsub : n - a.val = n - (-a).val := congr_arg Fin.val heq; omega
    have hset : {i : Fin n | addConsecutiveDiff (zmodWilliamsSeq n) i = a ∨
          addConsecutiveDiff (zmodWilliamsSeq n) i = -a} = {i₁, i₂} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, addConsecutiveDiff_mk_zero]
        refine ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0.symm ha0) (fun h0 ↦ absurd h0.symm haneg0), ?_⟩
        rintro (h1 | h2) <;> [have hv := congr_arg Fin.val h1; have hv := congr_arg Fin.val h2] <;>
          dsimp [i₁, i₂] at hv <;> omega
      · rw [eq_or_eq_neg_of_pair (addConsecutiveDiff_zmodWilliamsSeq i hipos) a]
        have hcv : (((n - i.1 : ℕ) : ZMod n)).val = n - i.1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, fun h ↦ ?_⟩
        · rintro (h | h) <;> [left; right] <;> apply Fin.ext <;> dsimp [i₁, i₂] <;>
            (have hv := congr_arg ZMod.val h; rw [hcv] at hv; omega)
        · rcases h with rfl | rfl <;> [left; right] <;> apply ZMod.val_injective <;>
            rw [hcv] <;> dsimp [i₁, i₂] <;> omega
    rw [hset, Set.ncard_pair hne]
  · intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      have hset : {i : Fin n | addConsecutiveDiff (zmodWilliamsSeq n) i = 0} = {⟨0, hn⟩} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · exact ⟨fun _ ↦ Fin.ext hi0, fun h ↦ by rw [h, addConsecutiveDiff_mk_zero]⟩
        · rw [eq_of_pair_of_two_nsmul_eq_zero (addConsecutiveDiff_zmodWilliamsSeq i hipos) ha]
          refine ⟨fun h ↦ ?_, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
          have hv := congr_arg ZMod.val h
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
          have hlt := i.2; omega
      rw [hset, Set.ncard_singleton]
    · have haval : 0 < a.val ∧ a.val < n :=
        ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha0), a.val_lt⟩
      let i₀ : Fin n := ⟨n - a.val, by omega⟩
      have hset : {i : Fin n | addConsecutiveDiff (zmodWilliamsSeq n) i = a} = {i₀} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, addConsecutiveDiff_mk_zero]
          exact ⟨fun h ↦ absurd h.symm ha0,
            fun h ↦ by have hv := congr_arg Fin.val h; dsimp [i₀] at hv; omega⟩
        · rw [eq_of_pair_of_two_nsmul_eq_zero (addConsecutiveDiff_zmodWilliamsSeq i hipos) ha]
          have hcv : (((n - i.1 : ℕ) : ZMod n)).val = n - i.1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact ⟨fun h ↦ Fin.ext (by dsimp [i₀]; have hv := congr_arg ZMod.val h; omega),
            fun h ↦ by apply ZMod.val_injective; rw [hcv, h]; dsimp [i₀]; omega⟩
      rw [hset, Set.ncard_singleton]

/-- Every finite multiplicative cyclic group `Multiplicative (ZMod n)` (`[NeZero n]`) is
terraced. -/
theorem isTerraced_zmod (n : ℕ) [NeZero n] : IsTerraced (Multiplicative (ZMod n)) :=
  (isTerraced_multiplicative_iff (ZMod n)).mpr (isAddTerraced_zmod n)

/-! ### 2. Terraces on `A₄`, `S₄`, and Subgroups of `S₄` of Order `≥ 8` -/

private lemma isNormalizedTerrace_of_decide_local {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} {g : Fin n → G} (hn : 0 < n) (hg0 : g ⟨0, hn⟩ = 1)
    (hinj : Function.Injective g) (hcard : n = Fintype.card G)
    (h2 : ∀ a : G, a ^ 2 ≠ 1 → (Finset.univ.filter
      (fun i : Fin n ↦ consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹)).card = 2)
    (h1 : ∀ a : G, a ^ 2 = 1 →
      (Finset.univ.filter (fun i : Fin n ↦ consecutiveQuotient g i = a)).card = 1) :
    IsNormalizedTerrace g :=
  ⟨hn, hg0, (isTerrace_iff_card_filter g).mpr
    ⟨(Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, (Fintype.card_fin n).trans hcard⟩,
      h2, h1⟩⟩

private def sw4 (a b : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap a b

private def mkAlt4Pair (a b c d : Fin 4) (hab : a ≠ b := by decide)
    (hcd : c ≠ d := by decide) : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap a b * Equiv.swap c d,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩⟩

private def altFinFourTerrace : Fin 12 → alternatingGroup (Fin 4) :=
  ![1, mkAlt4Pair 1 2 2 3, mkAlt4Pair 1 2 1 3, mkAlt4Pair 0 1 2 3,
    mkAlt4Pair 0 1 0 2, mkAlt4Pair 0 1 1 3, mkAlt4Pair 0 1 0 3, mkAlt4Pair 0 1 1 2,
    mkAlt4Pair 0 2 1 3, mkAlt4Pair 0 3 1 2, mkAlt4Pair 0 2 2 3, mkAlt4Pair 0 2 0 3]

/-- The alternating group `alternatingGroup (Fin 4)` of order `12` is terraced. -/
theorem isTerraced_alternatingGroup_fin_four : IsTerraced (alternatingGroup (Fin 4)) :=
  ⟨12, altFinFourTerrace, (isNormalizedTerrace_of_decide_local (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).isTerrace⟩

private def permFinFourTerrace : Fin 24 → Equiv.Perm (Fin 4) :=
  ![1, sw4 2 3, sw4 1 2, sw4 1 2 * sw4 1 3, sw4 1 2 * sw4 2 3, sw4 1 3,
    sw4 0 1, sw4 0 1 * sw4 0 2, sw4 0 1 * sw4 2 3, sw4 0 1 * sw4 0 2 * sw4 2 3,
    sw4 0 1 * sw4 1 2, sw4 0 2, sw4 0 1 * sw4 0 2 * sw4 0 3, sw4 0 2 * sw4 2 3,
    sw4 0 1 * sw4 0 3, sw4 0 1 * sw4 1 2 * sw4 2 3, sw4 0 3, sw4 0 2 * sw4 1 3,
    sw4 0 1 * sw4 1 3, sw4 0 3 * sw4 1 2, sw4 0 1 * sw4 1 2 * sw4 1 3,
    sw4 0 1 * sw4 0 3 * sw4 1 2, sw4 0 1 * sw4 0 2 * sw4 1 3, sw4 0 2 * sw4 0 3]

/-- The symmetric group `Equiv.Perm (Fin 4)` of order `24` is terraced. -/
theorem isTerraced_perm_fin_four : IsTerraced (Equiv.Perm (Fin 4)) :=
  ⟨24, permFinFourTerrace, (isNormalizedTerrace_of_decide_local (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).isTerrace⟩

private def d4RotGen : Equiv.Perm (Fin 4) := sw4 0 1 * sw4 1 2 * sw4 2 3
private def d4ReflGen : Equiv.Perm (Fin 4) := sw4 1 3

private def dihedralFourToPerm : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun | .r i => d4RotGen ^ i.val | .sr i => d4ReflGen * d4RotGen ^ i.val
  map_one' := by decide
  map_mul' := by decide
private lemma dihedralFourToPerm_injective : Function.Injective dihedralFourToPerm := by decide

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFiniteSylowTwoPermFour : Finite (Sylow 2 (Equiv.Perm (Fin 4))) :=
  Finite.of_injective (fun P : Sylow 2 (Equiv.Perm (Fin 4)) ↦ (P : Set (Equiv.Perm (Fin 4))))
    SetLike.coe_injective

/-- Every group `G` of finite cardinality `|G| ≥ 8` admitting an injective homomorphism into
`Equiv.Perm (Fin 4)` is terraced. -/
theorem isTerraced_of_subgroup_perm_fin_four_of_eight_le {G : Type*} [Group G]
    (f : G →* Equiv.Perm (Fin 4)) (hf : Function.Injective f) (hcard : 8 ≤ Nat.card G) :
    IsTerraced G := by
  let K : Subgroup (Equiv.Perm (Fin 4)) := f.range
  have eGK : G ≃* K := MonoidHom.ofInjective hf
  rw [eGK.isTerraced_iff]
  have hcardK : 8 ≤ Nat.card K := by rw [Nat.card_congr eGK.symm.toEquiv]; exact hcard
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have hmul : Nat.card K * K.index = 24 := by rw [← hcardS4]; exact Subgroup.card_mul_index K
  have hidx_le : K.index ≤ 3 := by
    by_contra hgt; have := Nat.mul_le_mul hcardK (by omega : 4 ≤ K.index); omega
  have hidx_ne0 : K.index ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  rcases (by omega : K.index = 1 ∨ K.index = 2 ∨ K.index = 3) with h1 | h2 | h3
  · rw [Subgroup.index_eq_one.mp h1]
    exact Subgroup.topEquiv.isTerraced_iff.mpr isTerraced_perm_fin_four
  · rw [Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2]
    exact isTerraced_alternatingGroup_fin_four
  · have h8 : Nat.card K = 2 ^ 3 := by rw [h3] at hmul; omega
    let L : Subgroup (Equiv.Perm (Fin 4)) := dihedralFourToPerm.range
    have eD4L : DihedralGroup 4 ≃* L := MonoidHom.ofInjective dihedralFourToPerm_injective
    have hcardL : Nat.card L = 2 ^ 3 := by
      rw [Nat.card_congr eD4L.symm.toEquiv, DihedralGroup.nat_card]; rfl
    have hidxL : L.index = 3 := by
      have hmulL := Subgroup.card_mul_index L; rw [hcardS4, hcardL] at hmulL; omega
    let sylK : Sylow 2 (Equiv.Perm (Fin 4)) := (IsPGroup.of_card h8).toSylow (by rw [h3]; decide)
    let sylL : Sylow 2 (Equiv.Perm (Fin 4)) :=
      (IsPGroup.of_card hcardL).toSylow (by rw [hidxL]; decide)
    exact (eD4L.trans (Sylow.equiv sylK sylL).symm).isTerraced_iff.mp isTerraced_dihedralGroup_four

/-! ### 3. Shared Magnitude and Coset-Pattern Helpers on `ZMod (2 * m)` -/

private def zmodMag (m : ℕ) (v : ZMod (2 * m)) : ℕ :=
  if v.val < m then v.val else 2 * m - v.val

private lemma zmodMag_bounds {m : ℕ} [NeZero (2 * m)] {v : ZMod (2 * m)} (hv0 : v ≠ 0)
    (hvm : v ≠ (m : ZMod (2 * m))) : 1 ≤ zmodMag m v ∧ zmodMag m v < m := by
  have hvpos : 0 < v.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero v).not.mpr hv0)
  have hvlt : v.val < 2 * m := v.val_lt
  have hvne : v.val ≠ m := fun heq ↦ hvm (by rw [← ZMod.natCast_zmod_val v, heq])
  dsimp only [zmodMag]; split_ifs <;> omega

private lemma neg_natCast_val_of_pos_le {N s : ℕ} (hs1 : 1 ≤ s) (hslt : s < N) :
    (-(s : ZMod N)).val = N - s := by
  have hsum : (((N - s : ℕ) : ZMod N)) + (s : ZMod N) = 0 := by
    rw [← Nat.cast_add, show N - s + s = N by omega, ZMod.natCast_self]
  rw [neg_eq_of_add_eq_zero_left hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma natCast_eq_or_eq_neg_iff_eq_zmodMag {m s : ℕ} [NeZero (2 * m)]
    (hs1 : 1 ≤ s) (hsm : s ≤ m) {v : ZMod (2 * m)} (hv0 : v ≠ 0)
    (hvm : v ≠ (m : ZMod (2 * m))) :
    ((s : ZMod (2 * m)) = v ∨ (s : ZMod (2 * m)) = -v) ↔ s = zmodMag m v := by
  have hvpos : 0 < v.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero v).not.mpr hv0)
  have hvlt : v.val < 2 * m := v.val_lt
  have hvne : v.val ≠ m := fun heq ↦ hvm (by rw [← ZMod.natCast_zmod_val v, heq])
  have hsval : ((s : ZMod (2 * m))).val = s := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hnsval : (-(s : ZMod (2 * m))).val = 2 * m - s := neg_natCast_val_of_pos_le hs1 (by omega)
  have hiff1 : (s : ZMod (2 * m)) = v ↔ s = v.val := by
    rw [← (ZMod.val_injective (2 * m)).eq_iff, hsval]
  have hiff2 : (s : ZMod (2 * m)) = -v ↔ 2 * m - s = v.val := by
    rw [← neg_inj, neg_neg, ← (ZMod.val_injective (2 * m)).eq_iff, hnsval]
  rw [hiff1, hiff2]; dsimp only [zmodMag]; split_ifs <;> omega

private lemma val_eq_zero_or_eq_of_add_self_eq_zero {m : ℕ} [NeZero (2 * m)] {v : ZMod (2 * m)}
    (hv : v + v = 0) : v = 0 ∨ v = (m : ZMod (2 * m)) := by
  have hvlt : v.val < 2 * m := v.val_lt
  have hmod : (v.val + v.val) % (2 * m) = 0 := by
    simpa [ZMod.val_add] using congr_arg ZMod.val hv
  rw [mod_eq_ite_sub (by omega)] at hmod
  rcases (by split_ifs at hmod <;> omega : v.val = 0 ∨ v.val = m) with h0 | hm
  · exact Or.inl ((ZMod.val_eq_zero v).mp h0)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val v, hm])

private def crossStepIdx (m : ℕ) (hm3 : 3 ≤ m) (k : Fin (2 * m)) : Fin (4 * m) :=
  if k.1 < 2 * m - 1 then ⟨k.1 + 1, by omega⟩ else ⟨3 * m, by omega⟩

private lemma crossStepIdx_injective {m : ℕ} (hm3 : 3 ≤ m) :
    Function.Injective (crossStepIdx m hm3) := by
  intro a b hab; have hv := congr_arg Fin.val hab; dsimp only [crossStepIdx] at hv
  have ha := a.2; have hb := b.2; apply Fin.ext; split_ifs at hv <;> simp only at hv <;> omega

private lemma eq_crossStepIdx_of_le {m : ℕ} (hm3 : 3 ≤ m) (i : Fin (4 * m)) (h0 : i.1 ≠ 0)
    (hc1 : i.1 ≤ 2 * m - 1) : i = crossStepIdx m hm3 ⟨i.1 - 1, by omega⟩ := by
  apply Fin.ext; dsimp only [crossStepIdx]; rw [ite_pos (by omega)]; dsimp; omega

private lemma eq_crossStepIdx_of_eq {m : ℕ} (hm3 : 3 ≤ m) (i : Fin (4 * m)) (h3m : i.1 = 3 * m) :
    i = crossStepIdx m hm3 ⟨2 * m - 1, by omega⟩ := by
  apply Fin.ext; dsimp only [crossStepIdx]; rw [ite_neg (by omega)]; exact h3m

/-! ### 4. Generic Dihedral Coset-Pattern Terrace Engine -/

private def dhSeq (m : ℕ) (c0Lin c1Lin : ℕ → ℕ) (i : Fin (4 * m)) : DihedralGroup (2 * m) :=
  if i.1 < 2 * m - 1 then
    if i.1 % 2 = 0 then .r (c0Lin (i.1 / 2) : ZMod (2 * m))
    else .sr (c1Lin (i.1 / 2) : ZMod (2 * m))
  else if i.1 < 3 * m then .sr (zAlt (m + 1) (3 * m - 1 - i.1) : ZMod (2 * m))
  else .r ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m))

private def dhSeqInv (m : ℕ) (c0Inv c1Inv : ℕ → ℕ) : DihedralGroup (2 * m) → ℕ
  | .r x => if x.val < m then 2 * c0Inv x.val else 3 * m + zAltInv m (x.val - m)
  | .sr y => if m + 1 ≤ y.val then 2 * c1Inv y.val + 1 else 3 * m - 1 - zAltInv (m + 1) y.val

private lemma dhSeq_bijective {m : ℕ} (hm3 : 3 ≤ m) [NeZero (2 * m)]
    (c0Lin c0Inv c1Lin c1Inv : ℕ → ℕ)
    (hc0_lt : ∀ j < m, c0Lin j < m) (hc0_inv : ∀ j < m, c0Inv (c0Lin j) = j)
    (hc1_lo : ∀ j < m - 1, m + 1 ≤ c1Lin j) (hc1_hi : ∀ j < m - 1, c1Lin j < 2 * m)
    (hc1_inv : ∀ j < m - 1, c1Inv (c1Lin j) = j) :
    Function.Bijective (dhSeq m c0Lin c1Lin) := by
  have hcard : Fintype.card (Fin (4 * m)) = Fintype.card (DihedralGroup (2 * m)) := by
    rw [Fintype.card_fin, DihedralGroup.card]; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, hcard⟩
  suffices hleft : ∀ p : Fin (4 * m), dhSeqInv m c0Inv c1Inv (dhSeq m c0Lin c1Lin p) = p.1 from
    Fin.ext (by rw [← hleft i, ← hleft j, hij])
  intro p; have hp := p.2; dsimp only [dhSeq]
  split_ifs with h1 h2 h3
  · have hj : p.1 / 2 < m := by omega
    have hlt := hc0_lt (p.1 / 2) hj
    have hv : ((c0Lin (p.1 / 2) : ZMod (2 * m))).val = c0Lin (p.1 / 2) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dhSeqInv]; rw [hv, ite_pos hlt, hc0_inv _ hj]; omega
  · have hj : p.1 / 2 < m - 1 := by omega
    have hv : ((c1Lin (p.1 / 2) : ZMod (2 * m))).val = c1Lin (p.1 / 2) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hc1_hi _ hj)]
    dsimp only [dhSeqInv]; rw [hv, ite_pos (hc1_lo _ hj), hc1_inv _ hj]; omega
  · have hk : 3 * m - 1 - p.1 < m + 1 := by omega
    have hzlt : zAlt (m + 1) (3 * m - 1 - p.1) < m + 1 := zAlt_lt hk
    have hv : ((zAlt (m + 1) (3 * m - 1 - p.1) : ZMod (2 * m))).val =
        zAlt (m + 1) (3 * m - 1 - p.1) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dhSeqInv]; rw [hv, ite_neg (by omega), zAltInv_zAlt hk]; omega
  · have ht : p.1 - 3 * m < m := by omega
    have hzlt : zAlt m (p.1 - 3 * m) < m := zAlt_lt ht
    have hv : (((m + zAlt m (p.1 - 3 * m) : ℕ) : ZMod (2 * m))).val =
        m + zAlt m (p.1 - 3 * m) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dhSeqInv]; rw [hv, ite_neg (by omega),
      show m + zAlt m (p.1 - 3 * m) - m = zAlt m (p.1 - 3 * m) by omega, zAltInv_zAlt ht]; omega

private lemma dhSeq_quot_cross {m : ℕ} (hm3 : 3 ≤ m) (c0Lin c1Lin reflVal : ℕ → ℕ)
    (hrefl_even : ∀ j < m - 1, (c0Lin j + c1Lin j) % (2 * m) = reflVal (2 * j))
    (hrefl_odd : ∀ j < m - 1, (c1Lin j + c0Lin (j + 1)) % (2 * m) = reflVal (2 * j + 1))
    (hrefl_b1 : (c0Lin (m - 1) + zAlt (m + 1) m) % (2 * m) = reflVal (2 * m - 2))
    (hrefl_b2 : m = reflVal (2 * m - 1)) (k : Fin (2 * m)) :
    consecutiveQuotient (dhSeq m c0Lin c1Lin) (crossStepIdx m hm3 k) =
      .sr (reflVal k.1 : ZMod (2 * m)) := by
  have hk := k.2
  by_cases hk1 : k.1 < 2 * m - 2
  · rw [show crossStepIdx m hm3 k = ⟨k.1 + 1, by omega⟩ from ite_pos (by omega),
      consecutiveQuotient_mk_succ]
    by_cases hpar : k.1 % 2 = 0
    · have hj : k.1 / 2 < m - 1 := by omega
      have hprev : dhSeq m c0Lin c1Lin ⟨k.1, by omega⟩ = .r (c0Lin (k.1 / 2) : ZMod (2 * m)) := by
        dsimp only [dhSeq]; rw [ite_pos (by omega), ite_pos hpar]
      have hcur : dhSeq m c0Lin c1Lin ⟨k.1 + 1, by omega⟩ =
          .sr (c1Lin (k.1 / 2) : ZMod (2 * m)) := by
        dsimp only [dhSeq]
        rw [ite_pos (by omega), ite_neg (by omega), show (k.1 + 1) / 2 = k.1 / 2 by omega]
      rw [hprev, hcur, DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_neg_eq_add, add_comm,
        ← Nat.cast_add, ← ZMod.natCast_mod, hrefl_even _ hj, show 2 * (k.1 / 2) = k.1 by omega]
    · have hj : k.1 / 2 < m - 1 := by omega
      have hprev : dhSeq m c0Lin c1Lin ⟨k.1, by omega⟩ =
          .sr (c1Lin (k.1 / 2) : ZMod (2 * m)) := by
        dsimp only [dhSeq]; rw [ite_pos (by omega), ite_neg hpar]
      have hcur : dhSeq m c0Lin c1Lin ⟨k.1 + 1, by omega⟩ =
          .r (c0Lin (k.1 / 2 + 1) : ZMod (2 * m)) := by
        dsimp only [dhSeq]
        rw [ite_pos (by omega), ite_pos (by omega), show (k.1 + 1) / 2 = k.1 / 2 + 1 by omega]
      rw [hprev, hcur, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, ← Nat.cast_add,
        ← ZMod.natCast_mod, hrefl_odd _ hj, show 2 * (k.1 / 2) + 1 = k.1 by omega]
  · by_cases hk2 : k.1 = 2 * m - 2
    · have hcs : crossStepIdx m hm3 k = ⟨2 * m - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [crossStepIdx]; rw [ite_pos (by omega)]; dsimp; omega
      rw [hcs, consecutiveQuotient_of_pos _ (by dsimp; omega)]
      have hprev : dhSeq m c0Lin c1Lin ⟨2 * m - 1 - 1, by omega⟩ =
          .r (c0Lin (m - 1) : ZMod (2 * m)) := by
        dsimp only [dhSeq]
        rw [ite_pos (by omega), ite_pos (by omega), show (2 * m - 1 - 1) / 2 = m - 1 by omega]
      have hcur : dhSeq m c0Lin c1Lin ⟨2 * m - 1, by omega⟩ =
          .sr (zAlt (m + 1) m : ZMod (2 * m)) := by
        dsimp only [dhSeq]
        rw [ite_neg (by omega), ite_pos (by omega), show 3 * m - 1 - (2 * m - 1) = m by omega]
      rw [hprev, hcur, DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_neg_eq_add, add_comm,
        ← Nat.cast_add, ← ZMod.natCast_mod, hrefl_b1, hk2]
    · have hk3 : k.1 = 2 * m - 1 := by omega
      rw [show crossStepIdx m hm3 k = ⟨3 * m, by omega⟩ from ite_neg (by omega),
        consecutiveQuotient_of_pos _ (by dsimp; omega)]
      have hprev : dhSeq m c0Lin c1Lin ⟨3 * m - 1, by omega⟩ = .sr 0 := by
        dsimp only [dhSeq]
        rw [ite_neg (by omega), ite_pos (by omega), Nat.sub_self]; simp [zAlt]
      have hcur : dhSeq m c0Lin c1Lin ⟨3 * m, by omega⟩ = .r (m : ZMod (2 * m)) := by
        dsimp only [dhSeq]; rw [ite_neg (by omega), ite_neg (by omega), Nat.sub_self]; simp [zAlt]
      rw [hprev, hcur, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, zero_add]
      exact congr_arg (DihedralGroup.sr ∘ Nat.cast)
        (hrefl_b2.trans (congr_arg reflVal hk3.symm))

private lemma dhSeq_quot_mid {m : ℕ} (c0Lin c1Lin : ℕ → ℕ) (i : Fin (4 * m))
    (hi_lo : 2 * m ≤ i.1) (hi_hi : i.1 < 3 * m) :
    consecutiveQuotient (dhSeq m c0Lin c1Lin) i =
        .r ((i.1 - (2 * m - 1) : ℕ) : ZMod (2 * m)) ∨
      consecutiveQuotient (dhSeq m c0Lin c1Lin) i =
        (.r ((i.1 - (2 * m - 1) : ℕ) : ZMod (2 * m)))⁻¹ := by
  rw [consecutiveQuotient_of_pos _ (by omega)]
  have hprev : dhSeq m c0Lin c1Lin ⟨i.1 - 1, by omega⟩ =
      .sr (zAlt (m + 1) (3 * m - i.1) : ZMod (2 * m)) := by
    dsimp only [dhSeq]
    rw [ite_neg (by omega), ite_pos (by omega), show 3 * m - 1 - (i.1 - 1) = 3 * m - i.1 by omega]
  have hcur : dhSeq m c0Lin c1Lin i = .sr (zAlt (m + 1) (3 * m - 1 - i.1) : ZMod (2 * m)) := by
    dsimp only [dhSeq]; rw [ite_neg (by omega), ite_pos hi_hi]
  rw [hprev, hcur, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r]
  have hstep := zAlt_cast_sub_pred (N := 2 * m) (L := m + 1) (k := 3 * m - i.1) (by omega)
    (by omega)
  rw [show 3 * m - i.1 - 1 = 3 * m - 1 - i.1 by omega,
    show m + 1 - (3 * m - i.1) = i.1 - (2 * m - 1) by omega] at hstep
  rcases hstep with h1 | h2
  · right; rw [← neg_sub, h1]
  · left; rw [← neg_sub, h2, neg_neg]

private lemma dhSeq_quot_end {m : ℕ} (c0Lin c1Lin : ℕ → ℕ) (i : Fin (4 * m))
    (hi_lo : 3 * m + 1 ≤ i.1) :
    consecutiveQuotient (dhSeq m c0Lin c1Lin) i = .r ((4 * m - i.1 : ℕ) : ZMod (2 * m)) ∨
      consecutiveQuotient (dhSeq m c0Lin c1Lin) i = (.r ((4 * m - i.1 : ℕ) : ZMod (2 * m)))⁻¹ := by
  have hi_hi := i.2; rw [consecutiveQuotient_of_pos _ (by omega)]
  have hprev : dhSeq m c0Lin c1Lin ⟨i.1 - 1, by omega⟩ =
      .r ((m + zAlt m (i.1 - 3 * m - 1) : ℕ) : ZMod (2 * m)) := by
    dsimp only [dhSeq]
    rw [ite_neg (by omega), ite_neg (by omega), show i.1 - 1 - 3 * m = i.1 - 3 * m - 1 by omega]
  have hcur : dhSeq m c0Lin c1Lin i = .r ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m)) := by
    dsimp only [dhSeq]; rw [ite_neg (by omega), ite_neg (by omega)]
  rw [hprev, hcur, DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.inv_r]
  have hsub : -(((m + zAlt m (i.1 - 3 * m - 1) : ℕ) : ZMod (2 * m))) +
      ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m)) =
      (zAlt m (i.1 - 3 * m) : ZMod (2 * m)) - (zAlt m (i.1 - 3 * m - 1) : ZMod (2 * m)) := by
    push_cast; ring
  rw [hsub]
  have hstep := zAlt_cast_sub_pred (N := 2 * m) (L := m) (k := i.1 - 3 * m) (by omega) (by omega)
  rw [show m - (i.1 - 3 * m) = 4 * m - i.1 by omega] at hstep
  rcases hstep with h1 | h2 <;> [left; right] <;> [rw [h1]; rw [h2]]

private lemma dhSeq_quot_sr_iff {m : ℕ} (hm3 : 3 ≤ m) (c0Lin c1Lin reflVal : ℕ → ℕ)
    (hcross : ∀ k : Fin (2 * m), consecutiveQuotient (dhSeq m c0Lin c1Lin) (crossStepIdx m hm3 k) =
      .sr (reflVal k.1 : ZMod (2 * m))) (d : ZMod (2 * m)) (i : Fin (4 * m)) :
    consecutiveQuotient (dhSeq m c0Lin c1Lin) i = .sr d ↔
      ∃ k : Fin (2 * m), i = crossStepIdx m hm3 k ∧ (reflVal k.1 : ZMod (2 * m)) = d := by
  have hi := i.2
  refine ⟨fun hq ↦ ?_, fun ⟨k, hik, hkd⟩ ↦ by rw [hik, hcross, hkd]⟩
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, consecutiveQuotient_mk_zero, DihedralGroup.one_def]
      at hq; nomatch hq
  · by_cases hc1 : i.1 ≤ 2 * m - 1
    · have hik := eq_crossStepIdx_of_le hm3 i h0 hc1
      rw [hik, hcross, DihedralGroup.sr.injEq] at hq; exact ⟨_, hik, hq⟩
    · by_cases hm_mid : i.1 < 3 * m
      · rcases dhSeq_quot_mid c0Lin c1Lin i (by omega) hm_mid with h | h
        · rw [h] at hq; nomatch hq
        · rw [h, DihedralGroup.inv_r] at hq; nomatch hq
      · by_cases h3m : i.1 = 3 * m
        · have hik := eq_crossStepIdx_of_eq hm3 i h3m
          rw [hik, hcross, DihedralGroup.sr.injEq] at hq; exact ⟨_, hik, hq⟩
        · rcases dhSeq_quot_end c0Lin c1Lin i (by omega) with h | h
          · rw [h] at hq; nomatch hq
          · rw [h, DihedralGroup.inv_r] at hq; nomatch hq

private lemma dhSeq_quot_r_iff {m : ℕ} (hm3 : 3 ≤ m) (c0Lin c1Lin reflVal : ℕ → ℕ)
    (hcross : ∀ k : Fin (2 * m), consecutiveQuotient (dhSeq m c0Lin c1Lin) (crossStepIdx m hm3 k) =
      .sr (reflVal k.1 : ZMod (2 * m)))
    {v : ZMod (2 * m)} (hv0 : v ≠ 0) (i : Fin (4 * m)) :
    (consecutiveQuotient (dhSeq m c0Lin c1Lin) i = .r v ∨
      consecutiveQuotient (dhSeq m c0Lin c1Lin) i = (.r v)⁻¹) ↔
      (2 * m ≤ i.1 ∧ i.1 < 3 * m ∧
        (((i.1 - (2 * m - 1) : ℕ) : ZMod (2 * m)) = v ∨
          ((i.1 - (2 * m - 1) : ℕ) : ZMod (2 * m)) = -v)) ∨
      (3 * m + 1 ≤ i.1 ∧
        (((4 * m - i.1 : ℕ) : ZMod (2 * m)) = v ∨
          ((4 * m - i.1 : ℕ) : ZMod (2 * m)) = -v)) := by
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, consecutiveQuotient_mk_zero, DihedralGroup.one_def,
      DihedralGroup.inv_r]
    constructor
    · rintro (h | h) <;> injection h with h'
      · exact absurd h'.symm hv0
      · exact absurd (neg_eq_zero.mp h'.symm) hv0
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp at h1 <;> omega
  · by_cases hc1 : i.1 ≤ 2 * m - 1
    · have hqi : consecutiveQuotient (dhSeq m c0Lin c1Lin) i =
          .sr (reflVal (i.1 - 1) : ZMod (2 * m)) := by
        conv_lhs => rw [eq_crossStepIdx_of_le hm3 i h0 hc1, hcross]
      rw [hqi, DihedralGroup.inv_r]
      exact ⟨(by rintro (h | h) <;> nomatch h), by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega⟩
    · by_cases hm_mid : i.1 < 3 * m
      · rw [eq_or_eq_inv_of_pair (dhSeq_quot_mid c0Lin c1Lin i (by omega) hm_mid),
          DihedralGroup.inv_r, DihedralGroup.r.injEq, DihedralGroup.r.injEq]
        exact ⟨fun h ↦ Or.inl ⟨by omega, hm_mid, h⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ by omega)⟩
      · by_cases h3m : i.1 = 3 * m
        · have hqi : consecutiveQuotient (dhSeq m c0Lin c1Lin) i =
              .sr (reflVal (2 * m - 1) : ZMod (2 * m)) := by
            conv_lhs => rw [eq_crossStepIdx_of_eq hm3 i h3m, hcross]
          rw [hqi, DihedralGroup.inv_r]
          exact ⟨(by rintro (h | h) <;> nomatch h), by rintro (⟨_, h2, _⟩ | ⟨h1, _⟩) <;> omega⟩
        · rw [eq_or_eq_inv_of_pair (dhSeq_quot_end c0Lin c1Lin i (by omega)),
            DihedralGroup.inv_r, DihedralGroup.r.injEq, DihedralGroup.r.injEq]
          exact ⟨fun h ↦ Or.inr ⟨by omega, h⟩,
            fun h ↦ h.elim (fun h1 ↦ by omega) (fun h2 ↦ h2.2)⟩

private lemma isTerrace_dihedral_of_lin_chains {m : ℕ} (hm3 : 3 ≤ m) [NeZero (2 * m)]
    (c0Lin c0Inv c1Lin c1Inv reflVal reflInv : ℕ → ℕ)
    (hc0_lt : ∀ j < m, c0Lin j < m) (hc0_inv : ∀ j < m, c0Inv (c0Lin j) = j)
    (hc1_lo : ∀ j < m - 1, m + 1 ≤ c1Lin j) (hc1_hi : ∀ j < m - 1, c1Lin j < 2 * m)
    (hc1_inv : ∀ j < m - 1, c1Inv (c1Lin j) = j)
    (hrefl_lt : ∀ s < 2 * m, reflVal s < 2 * m)
    (hrefl_inv : ∀ s < 2 * m, reflInv (reflVal s) = s)
    (hrefl_even : ∀ j < m - 1, (c0Lin j + c1Lin j) % (2 * m) = reflVal (2 * j))
    (hrefl_odd : ∀ j < m - 1, (c1Lin j + c0Lin (j + 1)) % (2 * m) = reflVal (2 * j + 1))
    (hrefl_b1 : (c0Lin (m - 1) + zAlt (m + 1) m) % (2 * m) = reflVal (2 * m - 2))
    (hrefl_b2 : m = reflVal (2 * m - 1)) :
    IsTerrace (dhSeq m c0Lin c1Lin) := by
  let g := dhSeq m c0Lin c1Lin
  have hbij := dhSeq_bijective hm3 c0Lin c0Inv c1Lin c1Inv hc0_lt hc0_inv hc1_lo hc1_hi hc1_inv
  have hrefl_bij := bijective_fin_to_zmod_of_leftInv (M := 2 * m) reflVal reflInv hrefl_lt hrefl_inv
  have hcross := dhSeq_quot_cross hm3 c0Lin c1Lin reflVal hrefl_even hrefl_odd hrefl_b1 hrefl_b2
  refine (isTerrace_iff g).mpr ⟨hbij, ?_, ?_⟩
  · intro a ha; rcases a with v | d
    · have hv2 : v + v ≠ 0 := fun hvv ↦ ha (by rw [sq, DihedralGroup.r_mul_r, hvv]; rfl)
      have hv0 : v ≠ 0 := fun h0 ↦ hv2 (by simp [h0])
      have hvm : v ≠ (m : ZMod (2 * m)) := fun hm ↦ hv2 (by
        rw [hm, ← Nat.cast_add, show m + m = 2 * m by omega, ZMod.natCast_self])
      have hbnd := zmodMag_bounds hv0 hvm
      let i₁ : Fin (4 * m) := ⟨2 * m - 1 + zmodMag m v, by omega⟩
      let i₂ : Fin (4 * m) := ⟨4 * m - zmodMag m v, by omega⟩
      have hne : i₁ ≠ i₂ := fun heq ↦ by
        have hv := congr_arg Fin.val heq; dsimp [i₁, i₂] at hv; omega
      have hset : {i : Fin (4 * m) | consecutiveQuotient g i = .r v ∨
            consecutiveQuotient g i = (.r v)⁻¹} = {i₁, i₂} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [dhSeq_quot_r_iff hm3 c0Lin c1Lin reflVal hcross hv0 i]; have hi := i.2
        constructor
        · rintro (⟨hlo, hhi, hm1⟩ | ⟨hlo, hm2⟩)
          · have hu := (natCast_eq_or_eq_neg_iff_eq_zmodMag (by omega) (by omega) hv0 hvm).mp hm1
            left; apply Fin.ext; dsimp [i₁]; omega
          · have hu := (natCast_eq_or_eq_neg_iff_eq_zmodMag (by omega) (by omega) hv0 hvm).mp hm2
            right; apply Fin.ext; dsimp [i₂]; omega
        · rintro (rfl | rfl)
          · exact Or.inl ⟨by dsimp [i₁]; omega, by dsimp [i₁]; omega,
              (natCast_eq_or_eq_neg_iff_eq_zmodMag (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
                hv0 hvm).mpr (by dsimp [i₁]; omega)⟩
          · exact Or.inr ⟨by dsimp [i₂]; omega,
              (natCast_eq_or_eq_neg_iff_eq_zmodMag (by dsimp [i₂]; omega) (by dsimp [i₂]; omega)
                hv0 hvm).mpr (by dsimp [i₂]; omega)⟩
      rw [hset, Set.ncard_pair hne]
    · exact absurd (by rw [sq, DihedralGroup.sr_mul_self] :
        (.sr d : DihedralGroup (2 * m)) ^ 2 = 1) ha
  · intro a ha; rcases a with v | d
    · have hvv : v + v = 0 := by
        have h1 := ha; rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def] at h1; injection h1
      rcases val_eq_zero_or_eq_of_add_self_eq_zero hvv with rfl | rfl
      · have hset : {i : Fin (4 * m) | consecutiveQuotient g i = .r 0} = {⟨0, by omega⟩} := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; have hi := i.2
          by_cases h0 : i.1 = 0
          · exact ⟨fun _ ↦ Fin.ext h0, fun h ↦ by
              rw [h, consecutiveQuotient_mk_zero, DihedralGroup.one_def]⟩
          · refine ⟨fun hq ↦ ?_, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
            by_cases hc1 : i.1 ≤ 2 * m - 1
            · have hsr := (dhSeq_quot_sr_iff hm3 c0Lin c1Lin reflVal hcross _ i).mpr
                ⟨⟨i.1 - 1, by omega⟩, eq_crossStepIdx_of_le hm3 i h0 hc1, rfl⟩
              rw [hsr] at hq; nomatch hq
            · by_cases hm_mid : i.1 < 3 * m
              · rw [eq_of_pair_of_sq_eq_one (dhSeq_quot_mid c0Lin c1Lin i (by omega) hm_mid) ha,
                  DihedralGroup.r.injEq] at hq
                have hv := congr_arg ZMod.val hq
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
              · by_cases h3m : i.1 = 3 * m
                · have hsr := (dhSeq_quot_sr_iff hm3 c0Lin c1Lin reflVal hcross _ i).mpr
                    ⟨⟨2 * m - 1, by omega⟩, eq_crossStepIdx_of_eq hm3 i h3m, rfl⟩
                  rw [hsr] at hq; nomatch hq
                · rw [eq_of_pair_of_sq_eq_one (dhSeq_quot_end c0Lin c1Lin i (by omega)) ha,
                    DihedralGroup.r.injEq] at hq
                  have hv := congr_arg ZMod.val hq
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        rw [hset, Set.ncard_singleton]
      · have hm0 : (m : ZMod (2 * m)) ≠ 0 := fun h0 ↦ by
          have hv := congr_arg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        have hainv : (DihedralGroup.r (m : ZMod (2 * m)))⁻¹ = DihedralGroup.r (m : ZMod (2 * m)) :=
          inv_eq_of_mul_eq_one_left (by simpa [sq] using ha)
        have hnegm : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := neg_eq_of_add_eq_zero_left hvv
        let i₀ : Fin (4 * m) := ⟨3 * m - 1, by omega⟩
        have hset : {i : Fin (4 * m) | consecutiveQuotient g i = .r (m : ZMod (2 * m))} =
            {i₀} := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          have hpair : consecutiveQuotient g i = .r (m : ZMod (2 * m)) ↔
              consecutiveQuotient g i = .r (m : ZMod (2 * m)) ∨
                consecutiveQuotient g i = (DihedralGroup.r (m : ZMod (2 * m)))⁻¹ := by
            rw [hainv, or_self]
          rw [hpair, dhSeq_quot_r_iff hm3 c0Lin c1Lin reflVal hcross hm0 i, hnegm, or_self, or_self]
          have hi := i.2; refine ⟨?_, ?_⟩
          · rintro (⟨hlo, hhi, hm1⟩ | ⟨hlo, hm2⟩)
            · have hv := congr_arg ZMod.val hm1
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega)] at hv; apply Fin.ext; dsimp [i₀]; omega
            · have hv := congr_arg ZMod.val hm2
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rintro rfl; exact Or.inl ⟨by dsimp [i₀]; omega, by dsimp [i₀]; omega,
              congr_arg Nat.cast (by dsimp [i₀]; omega)⟩
        rw [hset, Set.ncard_singleton]
    · obtain ⟨k₀, hk₀⟩ := hrefl_bij.2 d
      have hset : {i : Fin (4 * m) | consecutiveQuotient g i = .sr d} =
          {crossStepIdx m hm3 k₀} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rw [dhSeq_quot_sr_iff hm3 c0Lin c1Lin reflVal hcross d i]
        exact ⟨fun ⟨k, hi, hkd⟩ ↦ hi.trans (congr_arg _ (hrefl_bij.1 (hkd.trans hk₀.symm))),
          fun h ↦ ⟨k₀, h, hk₀⟩⟩
      rw [hset, Set.ncard_singleton]

/-! ### 5. Terraces on `DihedralGroup (4 * k)` and `DihedralGroup (2 ^ r)` -/

private def d4kC0 (k j : ℕ) : ℕ := if j < k then k + j else j - k
private def d4kC1 (k j : ℕ) : ℕ := if j < k then 3 * k + j else k + 1 + j
private def d4kC1Inv (k v : ℕ) : ℕ := if 3 * k ≤ v then v - 3 * k else v - (k + 1)

private def d4kRefl (k s : ℕ) : ℕ :=
  if s < 2 * k - 1 then s else if s = 2 * k - 1 then 4 * k - 1
  else if s < 4 * k - 2 then s + 1 else if s = 4 * k - 2 then 2 * k - 1 else 2 * k

private def d4kReflInv (k v : ℕ) : ℕ :=
  if v < 2 * k - 1 then v else if v = 2 * k - 1 then 4 * k - 2
  else if v = 2 * k then 4 * k - 1 else if v < 4 * k - 1 then v - 1 else 2 * k - 1

/-- For every integer `k ≥ 1`, `DihedralGroup (4 * k)` is terraced. -/
theorem isTerraced_dihedralGroup_four_mul {k : ℕ} (hk : 1 ≤ k) :
    IsTerraced (DihedralGroup (4 * k)) := by
  by_cases hk1 : k = 1
  · subst hk1; simpa using isTerraced_dihedralGroup_four
  · have hk2 : 2 ≤ k := by omega
    rw [show 4 * k = 2 * (2 * k) by omega]
    refine ⟨4 * (2 * k), _, @isTerrace_dihedral_of_lin_chains (2 * k) (by omega) ⟨by omega⟩
      (d4kC0 k) (d4kC0 k) (d4kC1 k) (d4kC1Inv k) (d4kRefl k) (d4kReflInv k)
      (fun j hj ↦ by dsimp [d4kC0]; split_ifs <;> omega)
      (fun j hj ↦ by dsimp [d4kC0]; split_ifs <;> omega)
      (fun j hj ↦ by dsimp [d4kC1]; split_ifs <;> omega)
      (fun j hj ↦ by dsimp [d4kC1]; split_ifs <;> omega)
      (fun j hj ↦ by dsimp [d4kC1, d4kC1Inv]; split_ifs <;> omega)
      (fun s hs ↦ by dsimp [d4kRefl]; split_ifs <;> omega)
      (fun s hs ↦ by dsimp [d4kRefl, d4kReflInv]; split_ifs <;> omega)
      (fun j hj ↦ by
        rw [mod_eq_ite_sub (by dsimp [d4kC0, d4kC1]; split_ifs <;> omega)]
        dsimp [d4kC0, d4kC1, d4kRefl]; split_ifs <;> omega)
      (fun j hj ↦ by
        rw [mod_eq_ite_sub (by dsimp [d4kC0, d4kC1]; split_ifs <;> omega)]
        dsimp [d4kC0, d4kC1, d4kRefl]; split_ifs <;> omega)
      (by
        rw [mod_eq_ite_sub (by dsimp [d4kC0, zAlt]; split_ifs <;> omega)]
        dsimp [d4kC0, zAlt, d4kRefl]; split_ifs <;> omega)
      (by dsimp [d4kRefl]; split_ifs <;> omega)⟩

/-- For every integer `r ≥ 2`, `DihedralGroup (2 ^ r)` is terraced. -/
theorem isTerraced_dihedralGroup_two_pow {r : ℕ} (hr : 2 ≤ r) :
    IsTerraced (DihedralGroup (2 ^ r)) := by
  have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
    (conv_lhs => rw [show r = 2 + (r - 2) by omega, pow_add]); rfl
  rw [hpow]; exact isTerraced_dihedralGroup_four_mul Nat.one_le_two_pow

/-! ### 6. Additive Terraces on `ZMod 2 × ZMod (2 * m)` for Odd `m ≥ 3` -/

private def abSeq (m sh rot0 : ℕ) (i : Fin (4 * m)) : ZMod 2 × ZMod (2 * m) :=
  if i.1 < 2 * m - 1 then
    if i.1 % 2 = 0 then (0, (((i.1 / 2 + rot0) % m : ℕ) : ZMod (2 * m)))
    else (1, -((m + 1 + i.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m)))
  else if i.1 < 3 * m then
    (1, -((zAlt (m + 1) (i.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m)))
  else (0, ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m)))

private def abSeqInv (m sh rot0 : ℕ) (p : ZMod 2 × ZMod (2 * m)) : ℕ :=
  if p.1 = 0 then
    if p.2.val < m then 2 * ((p.2.val + m - rot0) % m) else 3 * m + zAltInv m (p.2.val - m)
  else
    let w := ((sh : ZMod (2 * m)) - p.2).val
    if m + 1 ≤ w then 2 * (w - (m + 1)) + 1 else (2 * m - 1) + zAltInv (m + 1) w

private lemma abSeq_bijective {m sh rot0 : ℕ} (hm3 : 3 ≤ m) [NeZero (2 * m)] (hrot : rot0 < m) :
    Function.Bijective (abSeq m sh rot0) := by
  have hcard : Fintype.card (Fin (4 * m)) = Fintype.card (ZMod 2 × ZMod (2 * m)) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, ZMod.card]; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, hcard⟩
  suffices hleft : ∀ p : Fin (4 * m), abSeqInv m sh rot0 (abSeq m sh rot0 p) = p.1 from
    Fin.ext (by rw [← hleft i, ← hleft j, hij])
  intro p; have hp := p.2; dsimp only [abSeq]
  split_ifs with h1 h2 h3
  · have hj : p.1 / 2 < m := by omega
    have hlt : (p.1 / 2 + rot0) % m < m := Nat.mod_lt _ (by omega)
    have hv : ((((p.1 / 2 + rot0) % m : ℕ) : ZMod (2 * m))).val = (p.1 / 2 + rot0) % m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hrec : ((p.1 / 2 + rot0) % m + m - rot0) % m = p.1 / 2 := by
      rw [mod_eq_ite_sub (x := p.1 / 2 + rot0) (by omega),
        mod_eq_ite_sub (by split_ifs <;> omega)]; split_ifs <;> omega
    dsimp only [abSeqInv]; rw [ite_pos rfl, hv, ite_pos hlt, hrec]; omega
  · have hj : p.1 / 2 < m - 1 := by omega
    have hsub : (sh : ZMod (2 * m)) -
        (-((m + 1 + p.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) =
        ((m + 1 + p.1 / 2 : ℕ) : ZMod (2 * m)) := by ring
    have hv : (((m + 1 + p.1 / 2 : ℕ) : ZMod (2 * m))).val = m + 1 + p.1 / 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [abSeqInv]; rw [ite_neg one_ne_zero, hsub, hv, ite_pos (by omega)]; omega
  · have hs : p.1 - (2 * m - 1) < m + 1 := by omega
    have hzlt : zAlt (m + 1) (p.1 - (2 * m - 1)) < m + 1 := zAlt_lt hs
    have hsub : (sh : ZMod (2 * m)) -
        (-((zAlt (m + 1) (p.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) =
        ((zAlt (m + 1) (p.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) := by ring
    have hv : (((zAlt (m + 1) (p.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m))).val =
        zAlt (m + 1) (p.1 - (2 * m - 1)) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [abSeqInv]; rw [ite_neg one_ne_zero, hsub, hv, ite_neg (by omega), zAltInv_zAlt hs]
    omega
  · have ht : p.1 - 3 * m < m := by omega
    have hzlt : zAlt m (p.1 - 3 * m) < m := zAlt_lt ht
    have hv : (((m + zAlt m (p.1 - 3 * m) : ℕ) : ZMod (2 * m))).val =
        m + zAlt m (p.1 - 3 * m) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [abSeqInv]; rw [ite_pos rfl, hv, ite_neg (by omega),
      show m + zAlt m (p.1 - 3 * m) - m = zAlt m (p.1 - 3 * m) by omega, zAltInv_zAlt ht]; omega

private lemma zmod_two_neg_one : -(1 : ZMod 2) = 1 := rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private def abCrossInt (m sh rot0 k : ℕ) : ℤ :=
  if k < 2 * m - 2 then
    if k % 2 = 0 then
      -(((k / 2 + rot0) % m : ℕ) : ℤ) - ((m + 1 + k / 2 : ℕ) : ℤ) + (sh : ℤ)
    else
      ((m + 1 + k / 2 : ℕ) : ℤ) - (sh : ℤ) + (((k / 2 + 1 + rot0) % m : ℕ) : ℤ)
  else if k = 2 * m - 2 then -(((m - 1 + rot0) % m : ℕ) : ℤ) + (sh : ℤ)
  else ((zAlt (m + 1) m : ℕ) : ℤ) - (sh : ℤ) + (m : ℤ)

private lemma abSeq_diff_cross {m sh rot0 : ℕ} (hm3 : 3 ≤ m) (k : Fin (2 * m)) :
    addConsecutiveDiff (abSeq m sh rot0) (crossStepIdx m hm3 k) =
      (1, (abCrossInt m sh rot0 k.1 : ZMod (2 * m))) := by
  have hk := k.2
  by_cases hk1 : k.1 < 2 * m - 2
  · rw [show crossStepIdx m hm3 k = ⟨k.1 + 1, by omega⟩ from ite_pos (by omega),
      addConsecutiveDiff_mk_succ]
    by_cases hpar : k.1 % 2 = 0
    · have hprev : abSeq m sh rot0 ⟨k.1, by omega⟩ =
          (0, (((k.1 / 2 + rot0) % m : ℕ) : ZMod (2 * m))) := by
        dsimp only [abSeq]; rw [ite_pos (by omega), ite_pos hpar]
      have hcur : abSeq m sh rot0 ⟨k.1 + 1, by omega⟩ =
          (1, -((m + 1 + k.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) := by
        dsimp only [abSeq]
        rw [ite_pos (by omega), ite_neg (by omega), show (k.1 + 1) / 2 = k.1 / 2 by omega]
      rw [hprev, hcur]; refine Prod.ext (by simp) ?_
      dsimp only [abCrossInt]; rw [ite_pos hk1, ite_pos hpar]
      change -(((k.1 / 2 + rot0) % m : ℕ) : ZMod (2 * m)) +
        (-((m + 1 + k.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) = _
      simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]; ring
    · have hprev : abSeq m sh rot0 ⟨k.1, by omega⟩ =
          (1, -((m + 1 + k.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) := by
        dsimp only [abSeq]; rw [ite_pos (by omega), ite_neg hpar]
      have hcur : abSeq m sh rot0 ⟨k.1 + 1, by omega⟩ =
          (0, (((k.1 / 2 + 1 + rot0) % m : ℕ) : ZMod (2 * m))) := by
        dsimp only [abSeq]
        rw [ite_pos (by omega), ite_pos (by omega), show (k.1 + 1) / 2 = k.1 / 2 + 1 by omega]
      rw [hprev, hcur]; refine Prod.ext (by simp) ?_
      dsimp only [abCrossInt]; rw [ite_pos hk1, ite_neg hpar]
      change -(-((m + 1 + k.1 / 2 : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) +
        (((k.1 / 2 + 1 + rot0) % m : ℕ) : ZMod (2 * m)) = _
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
  · by_cases hk2 : k.1 = 2 * m - 2
    · have hcs : crossStepIdx m hm3 k = ⟨2 * m - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [crossStepIdx]; rw [ite_pos (by omega)]; dsimp; omega
      rw [hcs, addConsecutiveDiff_of_pos _ (by dsimp; omega)]
      have hprev : abSeq m sh rot0 ⟨2 * m - 1 - 1, by omega⟩ =
          (0, (((m - 1 + rot0) % m : ℕ) : ZMod (2 * m))) := by
        dsimp only [abSeq]
        rw [ite_pos (by omega), ite_pos (by omega), show (2 * m - 1 - 1) / 2 = m - 1 by omega]
      have hcur : abSeq m sh rot0 ⟨2 * m - 1, by omega⟩ = (1, (sh : ZMod (2 * m))) := by
        dsimp only [abSeq]; rw [ite_neg (by omega), ite_pos (by omega), Nat.sub_self]; simp [zAlt]
      rw [hprev, hcur]; refine Prod.ext (by simp) ?_
      dsimp only [abCrossInt]; rw [ite_neg hk1, ite_pos hk2]
      change -(((m - 1 + rot0) % m : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m)) = _
      simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]
    · rw [show crossStepIdx m hm3 k = ⟨3 * m, by omega⟩ from ite_neg (by omega),
        addConsecutiveDiff_of_pos _ (by dsimp; omega)]
      have hprev : abSeq m sh rot0 ⟨3 * m - 1, by omega⟩ =
          (1, -((zAlt (m + 1) m : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) := by
        dsimp only [abSeq]
        rw [ite_neg (by omega), ite_pos (by omega), show 3 * m - 1 - (2 * m - 1) = m by omega]
      have hcur : abSeq m sh rot0 ⟨3 * m, by omega⟩ = (0, (m : ZMod (2 * m))) := by
        dsimp only [abSeq]; rw [ite_neg (by omega), ite_neg (by omega), Nat.sub_self]; simp [zAlt]
      rw [hprev, hcur]; refine Prod.ext (by simp) ?_
      dsimp only [abCrossInt]; rw [ite_neg hk1, ite_neg hk2]
      change -(-((zAlt (m + 1) m : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) +
        (m : ZMod (2 * m)) = _
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring

private lemma abSeq_diff_mid {m sh rot0 : ℕ} (i : Fin (4 * m)) (hi_lo : 2 * m ≤ i.1)
    (hi_hi : i.1 < 3 * m) :
    addConsecutiveDiff (abSeq m sh rot0) i = (0, ((3 * m - i.1 : ℕ) : ZMod (2 * m))) ∨
      addConsecutiveDiff (abSeq m sh rot0) i = -(0, ((3 * m - i.1 : ℕ) : ZMod (2 * m))) := by
  rw [addConsecutiveDiff_of_pos _ (by omega)]
  have hprev : abSeq m sh rot0 ⟨i.1 - 1, by omega⟩ =
      (1, -((zAlt (m + 1) (i.1 - 2 * m) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) := by
    dsimp only [abSeq]
    rw [ite_neg (by omega), ite_pos (by omega), show i.1 - 1 - (2 * m - 1) = i.1 - 2 * m by omega]
  have hcur : abSeq m sh rot0 i =
      (1, -((zAlt (m + 1) (i.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) := by
    dsimp only [abSeq]; rw [ite_neg (by omega), ite_pos hi_hi]
  rw [hprev, hcur]
  have hstep := zAlt_cast_sub_pred (N := 2 * m) (L := m + 1) (k := i.1 - (2 * m - 1))
    (by omega) (by omega)
  rw [show i.1 - (2 * m - 1) - 1 = i.1 - 2 * m by omega,
    show m + 1 - (i.1 - (2 * m - 1)) = 3 * m - i.1 by omega] at hstep
  have hfst0 : -(1 : ZMod 2) + 1 = 0 := by decide
  rcases hstep with hp | hn
  · right; refine Prod.ext (by simpa using hfst0) ?_
    change -(-((zAlt (m + 1) (i.1 - 2 * m) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) +
      (-((zAlt (m + 1) (i.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) =
      -((3 * m - i.1 : ℕ) : ZMod (2 * m))
    rw [← hp]; ring
  · left; refine Prod.ext hfst0 ?_
    change -(-((zAlt (m + 1) (i.1 - 2 * m) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) +
      (-((zAlt (m + 1) (i.1 - (2 * m - 1)) : ℕ) : ZMod (2 * m)) + (sh : ZMod (2 * m))) =
      ((3 * m - i.1 : ℕ) : ZMod (2 * m))
    rw [← neg_neg ((3 * m - i.1 : ℕ) : ZMod (2 * m)), ← hn]; ring

private lemma abSeq_diff_end {m sh rot0 : ℕ} (i : Fin (4 * m)) (hi_lo : 3 * m + 1 ≤ i.1) :
    addConsecutiveDiff (abSeq m sh rot0) i = (0, ((4 * m - i.1 : ℕ) : ZMod (2 * m))) ∨
      addConsecutiveDiff (abSeq m sh rot0) i = -(0, ((4 * m - i.1 : ℕ) : ZMod (2 * m))) := by
  have hi_hi := i.2; rw [addConsecutiveDiff_of_pos _ (by omega)]
  have hprev : abSeq m sh rot0 ⟨i.1 - 1, by omega⟩ =
      (0, ((m + zAlt m (i.1 - 3 * m - 1) : ℕ) : ZMod (2 * m))) := by
    dsimp only [abSeq]
    rw [ite_neg (by omega), ite_neg (by omega), show i.1 - 1 - 3 * m = i.1 - 3 * m - 1 by omega]
  have hcur : abSeq m sh rot0 i = (0, ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m))) := by
    dsimp only [abSeq]; rw [ite_neg (by omega), ite_neg (by omega)]
  rw [hprev, hcur]
  have hstep := zAlt_cast_sub_pred (N := 2 * m) (L := m) (k := i.1 - 3 * m) (by omega) (by omega)
  rw [show m - (i.1 - 3 * m) = 4 * m - i.1 by omega] at hstep
  rcases hstep with hp | hn
  · left; refine Prod.ext (by simp) ?_
    change -(((m + zAlt m (i.1 - 3 * m - 1) : ℕ) : ZMod (2 * m))) +
      ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m)) = ((4 * m - i.1 : ℕ) : ZMod (2 * m))
    rw [← hp]; push_cast; ring
  · right; refine Prod.ext (by simp) ?_
    change -(((m + zAlt m (i.1 - 3 * m - 1) : ℕ) : ZMod (2 * m))) +
      ((m + zAlt m (i.1 - 3 * m) : ℕ) : ZMod (2 * m)) = -((4 * m - i.1 : ℕ) : ZMod (2 * m))
    rw [← hn]; push_cast; ring

private lemma abSeq_diff_zero_iff {m sh rot0 : ℕ} (hm3 : 3 ≤ m) {v : ZMod (2 * m)} (hv0 : v ≠ 0)
    (i : Fin (4 * m)) :
    (addConsecutiveDiff (abSeq m sh rot0) i = (0, v) ∨
      addConsecutiveDiff (abSeq m sh rot0) i = -(0, v)) ↔
      (2 * m ≤ i.1 ∧ i.1 < 3 * m ∧
        (((3 * m - i.1 : ℕ) : ZMod (2 * m)) = v ∨
          ((3 * m - i.1 : ℕ) : ZMod (2 * m)) = -v)) ∨
      (3 * m + 1 ≤ i.1 ∧
        (((4 * m - i.1 : ℕ) : ZMod (2 * m)) = v ∨
          ((4 * m - i.1 : ℕ) : ZMod (2 * m)) = -v)) := by
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, addConsecutiveDiff_mk_zero]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (congr_arg Prod.snd h1).symm hv0)
        (fun h2 ↦ absurd (neg_eq_zero.mp (congr_arg Prod.snd h2).symm) hv0),
      by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp at h1 <;> omega⟩
  · by_cases hc1 : i.1 ≤ 2 * m - 1
    · have hdi : addConsecutiveDiff (abSeq m sh rot0) i =
          (1, (abCrossInt m sh rot0 (i.1 - 1) : ZMod (2 * m))) := by
        conv_lhs => rw [eq_crossStepIdx_of_le hm3 i h0 hc1, abSeq_diff_cross]
      rw [hdi]
      exact ⟨fun h ↦ by rcases h with h | h <;> (have hf := congr_arg Prod.fst h; simp at hf),
        by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega⟩
    · by_cases hm_mid : i.1 < 3 * m
      · rw [eq_or_eq_neg_of_pair (abSeq_diff_mid i (by omega) hm_mid)]
        simp only [Prod.neg_mk, neg_zero, Prod.mk.injEq, true_and]
        exact ⟨fun h ↦ Or.inl ⟨by omega, hm_mid, h⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ by omega)⟩
      · by_cases h3m : i.1 = 3 * m
        · have hdi : addConsecutiveDiff (abSeq m sh rot0) i =
              (1, (abCrossInt m sh rot0 (2 * m - 1) : ZMod (2 * m))) := by
            conv_lhs => rw [eq_crossStepIdx_of_eq hm3 i h3m, abSeq_diff_cross]
          rw [hdi]
          exact ⟨fun h ↦ by rcases h with h | h <;> (have hf := congr_arg Prod.fst h; simp at hf),
            by rintro (⟨_, h2, _⟩ | ⟨h1, _⟩) <;> omega⟩
        · rw [eq_or_eq_neg_of_pair (abSeq_diff_end i (by omega))]
          simp only [Prod.neg_mk, neg_zero, Prod.mk.injEq, true_and]
          exact ⟨fun h ↦ Or.inr ⟨by omega, h⟩,
            fun h ↦ h.elim (fun h1 ↦ by omega) (fun h2 ↦ h2.2)⟩

private lemma abSeq_fst_eq_one_iff {m sh rot0 : ℕ} (hm3 : 3 ≤ m) (i : Fin (4 * m)) :
    (addConsecutiveDiff (abSeq m sh rot0) i).1 = 1 ↔
      ∃ k : Fin (2 * m), i = crossStepIdx m hm3 k := by
  have hi := i.2
  refine ⟨fun hfst ↦ ?_, fun ⟨k, hik⟩ ↦ by rw [hik, abSeq_diff_cross]⟩
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, addConsecutiveDiff_mk_zero] at hfst
    exact absurd hfst zero_ne_one
  · by_cases hc1 : i.1 ≤ 2 * m - 1
    · exact ⟨⟨i.1 - 1, by omega⟩, eq_crossStepIdx_of_le hm3 i h0 hc1⟩
    · by_cases hm_mid : i.1 < 3 * m
      · rcases abSeq_diff_mid (m := m) (sh := sh) (rot0 := rot0) i (by omega) hm_mid with
          h | h <;> (rw [h] at hfst; simp at hfst)
      · by_cases h3m : i.1 = 3 * m
        · exact ⟨⟨2 * m - 1, by omega⟩, eq_crossStepIdx_of_eq hm3 i h3m⟩
        · rcases abSeq_diff_end (m := m) (sh := sh) (rot0 := rot0) i (by omega) with
            h | h <;> (rw [h] at hfst; simp at hfst)

private lemma isAddTerrace_abSeq {m sh rot0 : ℕ} (hm3 : 3 ≤ m) [NeZero (2 * m)] (hrot : rot0 < m)
    (fk fkInv : ℕ → ℕ) (hfk_lt : ∀ k < 2 * m, fk k < 2 * m)
    (hfk_inv : ∀ k < 2 * m, fkInv (fk k) = k)
    (hfk_diff : ∀ k : Fin (2 * m),
      (abCrossInt m sh rot0 k.1 : ZMod (2 * m)) = (fk k.1 : ZMod (2 * m)) ∨
        (abCrossInt m sh rot0 k.1 : ZMod (2 * m)) = -(fk k.1 : ZMod (2 * m))) :
    IsAddTerrace (abSeq m sh rot0) := by
  let g := abSeq m sh rot0
  have hbij := abSeq_bijective (sh := sh) hm3 hrot
  have hfk_bij := bijective_fin_to_zmod_of_leftInv (M := 2 * m) fk fkInv hfk_lt hfk_inv
  have hcs_inj := crossStepIdx_injective hm3
  have hpair_cross : ∀ k : Fin (2 * m),
      addConsecutiveDiff g (crossStepIdx m hm3 k) = (1, (fk k.1 : ZMod (2 * m))) ∨
        addConsecutiveDiff g (crossStepIdx m hm3 k) = -(1, (fk k.1 : ZMod (2 * m))) := by
    intro k; rw [abSeq_diff_cross]
    exact (hfk_diff k).elim (fun h1 ↦ Or.inl (Prod.ext rfl h1)) fun h2 ↦ Or.inr <| by
      rw [Prod.neg_mk, zmod_two_neg_one]; exact Prod.ext rfl h2
  refine (isAddTerrace_iff g).mpr ⟨hbij, ?_, ?_⟩
  · intro a ha
    have hv2 : a.2 + a.2 ≠ 0 := fun hvv ↦ ha <| by
      rw [two_nsmul]; refine Prod.ext ?_ hvv; change a.1 + a.1 = 0
      rcases zmod_two_eq_zero_or_one a.1 with hx | hx <;> rw [hx] <;> decide
    have hv0 : a.2 ≠ 0 := fun h0 ↦ hv2 (by simp [h0])
    have hvm : a.2 ≠ (m : ZMod (2 * m)) := fun hm ↦ hv2 (by
      rw [hm, ← Nat.cast_add, show m + m = 2 * m by omega, ZMod.natCast_self])
    by_cases ha1 : a.1 = 0
    · rw [show a = (0, a.2) from Prod.ext ha1 rfl]
      have hbnd := zmodMag_bounds hv0 hvm
      let i₁ : Fin (4 * m) := ⟨3 * m - zmodMag m a.2, by omega⟩
      let i₂ : Fin (4 * m) := ⟨4 * m - zmodMag m a.2, by omega⟩
      have hne : i₁ ≠ i₂ := fun heq ↦ by
        have hv := congr_arg Fin.val heq; dsimp [i₁, i₂] at hv; omega
      have hset : {i : Fin (4 * m) | addConsecutiveDiff g i = (0, a.2) ∨
            addConsecutiveDiff g i = -(0, a.2)} = {i₁, i₂} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [abSeq_diff_zero_iff hm3 hv0 i]; have hi := i.2
        constructor
        · rintro (⟨hlo, hhi, hm1⟩ | ⟨hlo, hm2⟩)
          · have hu := (natCast_eq_or_eq_neg_iff_eq_zmodMag (by omega) (by omega) hv0 hvm).mp hm1
            left; apply Fin.ext; dsimp [i₁]; omega
          · have hu := (natCast_eq_or_eq_neg_iff_eq_zmodMag (by omega) (by omega) hv0 hvm).mp hm2
            right; apply Fin.ext; dsimp [i₂]; omega
        · rintro (rfl | rfl)
          · exact Or.inl ⟨by dsimp [i₁]; omega, by dsimp [i₁]; omega,
              (natCast_eq_or_eq_neg_iff_eq_zmodMag (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
                hv0 hvm).mpr (by dsimp [i₁]; omega)⟩
          · exact Or.inr ⟨by dsimp [i₂]; omega,
              (natCast_eq_or_eq_neg_iff_eq_zmodMag (by dsimp [i₂]; omega) (by dsimp [i₂]; omega)
                hv0 hvm).mpr (by dsimp [i₂]; omega)⟩
      rw [hset, Set.ncard_pair hne]
    · rw [show a = (1, a.2) from Prod.ext ((zmod_two_eq_zero_or_one a.1).resolve_left ha1) rfl]
      obtain ⟨k₁, hk₁⟩ := hfk_bij.2 a.2
      obtain ⟨k₂, hk₂⟩ := hfk_bij.2 (-a.2)
      have hne : crossStepIdx m hm3 k₁ ≠ crossStepIdx m hm3 k₂ := fun h ↦ hv2 <|
        add_eq_zero_iff_eq_neg.mpr (hk₁.symm.trans (hcs_inj h ▸ hk₂))
      have hset : {i : Fin (4 * m) | addConsecutiveDiff g i = (1, a.2) ∨
            addConsecutiveDiff g i = -(1, a.2)} =
          {crossStepIdx m hm3 k₁, crossStepIdx m hm3 k₂} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hd
          have hfst1 : (addConsecutiveDiff g i).1 = 1 := hd.elim (congr_arg Prod.fst) fun h ↦ by
            rw [h, Prod.fst_neg, zmod_two_neg_one]
          obtain ⟨k, rfl⟩ := (abSeq_fst_eq_one_iff hm3 i).mp hfst1
          rw [eq_or_eq_neg_of_pair (hpair_cross k)] at hd
          simp only [Prod.neg_mk, zmod_two_neg_one, Prod.mk.injEq, true_and] at hd
          exact hd.elim (fun h ↦ Or.inl (congr_arg _ (hfk_bij.1 (h.trans hk₁.symm))))
            (fun h ↦ Or.inr (congr_arg _ (hfk_bij.1 (h.trans hk₂.symm))))
        · rintro (rfl | rfl)
          · rw [eq_or_eq_neg_of_pair (hpair_cross k₁)]; exact Or.inl (Prod.ext rfl hk₁)
          · rw [eq_or_eq_neg_of_pair (hpair_cross k₂), Prod.neg_mk, zmod_two_neg_one]
            exact Or.inr (Prod.ext rfl hk₂)
      rw [hset, Set.ncard_pair hne]
  · intro a ha
    have hvv : a.2 + a.2 = 0 := by
      have ha' := ha; rw [two_nsmul] at ha'; exact congr_arg Prod.snd ha'
    by_cases ha1 : a.1 = 0
    · rw [show a = (0, a.2) from Prod.ext ha1 rfl] at ha ⊢
      rcases val_eq_zero_or_eq_of_add_self_eq_zero hvv with hv0 | hvm
      · rw [hv0] at ha ⊢
        have hset : {i : Fin (4 * m) | addConsecutiveDiff g i = (0, 0)} = {⟨0, by omega⟩} := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; have hi := i.2
          by_cases h0 : i.1 = 0
          · exact ⟨fun _ ↦ Fin.ext h0, fun h ↦ by rw [h, addConsecutiveDiff_mk_zero]; rfl⟩
          · refine ⟨fun hd ↦ ?_, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
            by_cases hc1 : i.1 ≤ 2 * m - 1
            · have hfst1 := (abSeq_fst_eq_one_iff (sh := sh) (rot0 := rot0) hm3 i).mpr
                ⟨⟨i.1 - 1, by omega⟩, eq_crossStepIdx_of_le hm3 i h0 hc1⟩
              rw [hd] at hfst1; exact absurd hfst1 zero_ne_one
            · by_cases hm_mid : i.1 < 3 * m
              · rw [eq_of_pair_of_two_nsmul_eq_zero (abSeq_diff_mid i (by omega) hm_mid) ha] at hd
                have hv := congr_arg (fun p : ZMod 2 × ZMod (2 * m) ↦ p.2.val) hd; dsimp at hv
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
              · by_cases h3m : i.1 = 3 * m
                · have hfst1 := (abSeq_fst_eq_one_iff (sh := sh) (rot0 := rot0) hm3 i).mpr
                    ⟨⟨2 * m - 1, by omega⟩, eq_crossStepIdx_of_eq hm3 i h3m⟩
                  rw [hd] at hfst1; exact absurd hfst1 zero_ne_one
                · rw [eq_of_pair_of_two_nsmul_eq_zero (abSeq_diff_end i (by omega)) ha] at hd
                  have hv := congr_arg (fun p : ZMod 2 × ZMod (2 * m) ↦ p.2.val) hd; dsimp at hv
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        rw [hset, Set.ncard_singleton]
      · rw [hvm] at ha ⊢
        have hm0 : (m : ZMod (2 * m)) ≠ 0 := fun h0 ↦ by
          have hv := congr_arg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        have haneg : -((0 : ZMod 2), (m : ZMod (2 * m))) = (0, (m : ZMod (2 * m))) :=
          neg_eq_of_add_eq_zero_left (by rw [← two_nsmul]; exact ha)
        have hnegm : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := congr_arg Prod.snd haneg
        let i₀ : Fin (4 * m) := ⟨2 * m, by omega⟩
        have hset : {i : Fin (4 * m) | addConsecutiveDiff g i = (0, (m : ZMod (2 * m)))} =
            {i₀} := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          have hp : addConsecutiveDiff g i = (0, (m : ZMod (2 * m))) ↔
              addConsecutiveDiff g i = (0, (m : ZMod (2 * m))) ∨
                addConsecutiveDiff g i = -(0, (m : ZMod (2 * m))) := by rw [haneg, or_self]
          rw [hp, abSeq_diff_zero_iff hm3 hm0 i, hnegm, or_self, or_self]
          have hi := i.2; refine ⟨?_, ?_⟩
          · rintro (⟨hlo, hhi, hm1⟩ | ⟨hlo, hm2⟩)
            · have hv := congr_arg ZMod.val hm1
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega)] at hv; apply Fin.ext; dsimp [i₀]; omega
            · have hv := congr_arg ZMod.val hm2
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rintro rfl; exact Or.inl ⟨by dsimp [i₀]; omega, by dsimp [i₀]; omega,
              congr_arg Nat.cast (by dsimp [i₀]; omega)⟩
        rw [hset, Set.ncard_singleton]
    · rw [show a = (1, a.2) from Prod.ext ((zmod_two_eq_zero_or_one a.1).resolve_left ha1) rfl]
        at ha ⊢
      obtain ⟨k₀, hk₀⟩ := hfk_bij.2 a.2
      have hset : {i : Fin (4 * m) | addConsecutiveDiff g i = (1, a.2)} =
          {crossStepIdx m hm3 k₀} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun hd ↦ by
            obtain ⟨k, rfl⟩ := (abSeq_fst_eq_one_iff hm3 i).mp (congr_arg Prod.fst hd)
            rw [eq_of_pair_of_two_nsmul_eq_zero (hpair_cross k) ha, Prod.mk.injEq] at hd
            exact congr_arg _ (hfk_bij.1 (hd.2.trans hk₀.symm)),
          fun h ↦ by
            rw [h, eq_of_pair_of_two_nsmul_eq_zero (hpair_cross k₀) ha]; exact Prod.ext rfl hk₀⟩
      rw [hset, Set.ncard_singleton]

private lemma zmod_intCast_eq_or_eq_neg {N : ℕ} {a b : ℤ}
    (h : (a - b = 0 ∨ a - b = (N : ℤ) ∨ a - b = -(N : ℤ) ∨ a - b = 2 * (N : ℤ) ∨
      a - b = -(2 * (N : ℤ))) ∨ (a + b = 0 ∨ a + b = (N : ℤ) ∨ a + b = -(N : ℤ) ∨
      a + b = 2 * (N : ℤ) ∨ a + b = -(2 * (N : ℤ)))) :
    (a : ZMod N) = (b : ZMod N) ∨ (a : ZMod N) = -(b : ZMod N) := by
  rcases h with (h0 | h0 | h0 | h0 | h0) | (h0 | h0 | h0 | h0 | h0)
  all_goals first
    | (left; rw [← sub_eq_zero, ← Int.cast_sub, h0]; simp)
    | (right; rw [← add_eq_zero_iff_eq_neg, ← Int.cast_add, h0]; simp)

private def abFk3 (m sh k : ℕ) : ℕ :=
  if m + 1 - sh + k < 2 * m then m + 1 - sh + k else m + 1 - sh + k - 2 * m

private def abFk3Inv (m sh v : ℕ) : ℕ :=
  if m + 1 - sh ≤ v then v - (m + 1 - sh) else v + 2 * m - (m + 1 - sh)

private def abFk1 (m k : ℕ) : ℕ :=
  if k < m then m + k else if k ≤ m + 1 then k - m else if k ≤ 2 * m - 2 then 2 * m - k else m - 1

private def abFk1Inv (m v : ℕ) : ℕ :=
  if m ≤ v then v - m else if v ≤ 1 then v + m else if v = m - 1 then 2 * m - 1 else 2 * m - v

/-- For every odd integer `m ≥ 3`, the additive group `ZMod 2 × ZMod (2 * m)` is additively
terraced. -/
theorem isAddTerraced_zmod_two_prod_two_mul_odd {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    IsAddTerraced (ZMod 2 × ZMod (2 * m)) := by
  rcases hm with ⟨u, rfl⟩
  rcases (by omega : (2 * u + 1) % 4 = 3 ∨ (2 * u + 1) % 4 = 1) with h3 | h1
  · obtain ⟨t, ht⟩ : ∃ t, 2 * u + 1 = 4 * t + 3 := ⟨u / 2, by omega⟩
    rw [ht]; let m0 := 4 * t + 3; let sh := t + 1
    refine ⟨4 * m0, _, @isAddTerrace_abSeq m0 sh 0 (by omega) ⟨by omega⟩ (by omega)
      (abFk3 m0 sh) (abFk3Inv m0 sh)
      (fun k hk ↦ by dsimp [abFk3, m0, sh] at hk ⊢; split_ifs <;> omega)
      (fun k hk ↦ by dsimp [abFk3, abFk3Inv, m0, sh] at hk ⊢; split_ifs <;> omega)
      (fun k ↦ ?_)⟩
    have hk := k.2; rw [← Int.cast_natCast (abFk3 m0 sh k.1)]
    refine zmod_intCast_eq_or_eq_neg ?_; dsimp only [abCrossInt, abFk3, zAlt]
    by_cases hk1 : k.1 < 2 * m0 - 2
    · rw [ite_pos hk1, Nat.add_zero, Nat.mod_eq_of_lt (by omega : k.1 / 2 < m0),
        Nat.mod_eq_of_lt (by omega : k.1 / 2 + 1 < m0)]
      dsimp only [m0, sh] at hk hk1 ⊢; split_ifs <;> omega
    · rw [ite_neg hk1, Nat.add_zero, Nat.mod_eq_of_lt (by omega : m0 - 1 < m0)]
      dsimp only [m0, sh] at hk hk1 ⊢; split_ifs <;> omega
  · obtain ⟨t, ht⟩ : ∃ t, 2 * u + 1 = 4 * t + 1 := ⟨u / 2, by omega⟩
    have ht1 : 1 ≤ t := by omega
    rw [ht]; let m0 := 4 * t + 1; let sh := 2 * t; let rot0 := 2 * t - 1
    refine ⟨4 * m0, _, @isAddTerrace_abSeq m0 sh rot0 (by omega) ⟨by omega⟩ (by omega)
      (abFk1 m0) (abFk1Inv m0)
      (fun k hk ↦ by dsimp [abFk1, m0] at hk ⊢; split_ifs <;> omega)
      (fun k hk ↦ by dsimp [abFk1, abFk1Inv, m0] at hk ⊢; split_ifs <;> omega)
      (fun k ↦ ?_)⟩
    have hk := k.2; rw [← Int.cast_natCast (abFk1 m0 k.1)]
    refine zmod_intCast_eq_or_eq_neg ?_; dsimp only [abCrossInt, abFk1, zAlt]
    by_cases hk1 : k.1 < 2 * m0 - 2
    · rw [ite_pos hk1,
        mod_eq_ite_sub (x := k.1 / 2 + rot0) (by dsimp [m0, rot0] at hk1 ⊢; omega),
        mod_eq_ite_sub (x := k.1 / 2 + 1 + rot0) (by dsimp [m0, rot0] at hk1 ⊢; omega)]
      dsimp only [m0, sh, rot0] at hk hk1 ⊢; split_ifs <;> omega
    · rw [ite_neg hk1, mod_eq_ite_sub (x := m0 - 1 + rot0) (by dsimp [m0, rot0]; omega)]
      dsimp only [m0, sh, rot0] at hk hk1 ⊢; split_ifs <;> omega

/-! ### 7. Terraces on `DihedralGroup (2 * m)` and `D_{2m} × ZMod 2` for Odd `m` -/

private def d10C0 (j : ℕ) : ℕ :=
  if j = 0 then 3 else if j = 1 then 4 else if j = 2 then 2 else if j = 3 then 0 else 1
private def d10C0Inv (v : ℕ) : ℕ :=
  if v = 3 then 0 else if v = 4 then 1 else if v = 2 then 2 else if v = 0 then 3 else 4
private def d10C1 (j : ℕ) : ℕ := if j = 0 then 9 else if j = 1 then 7 else if j = 2 then 8 else 6
private def d10C1Inv (v : ℕ) : ℕ := if v = 9 then 0 else if v = 7 then 1 else if v = 8 then 2 else 3
private def d10Refl (s : ℕ) : ℕ :=
  if s = 0 then 2 else if s = 1 then 3 else if s = 2 then 1 else if s = 3 then 9
  else if s = 4 then 0 else if s = 5 then 8 else if s = 6 then 6 else if s = 7 then 7
  else if s = 8 then 4 else 5
private def d10ReflInv (v : ℕ) : ℕ :=
  if v = 2 then 0 else if v = 3 then 1 else if v = 1 then 2 else if v = 9 then 3
  else if v = 0 then 4 else if v = 8 then 5 else if v = 6 then 6 else if v = 7 then 7
  else if v = 4 then 8 else 9

private def oddX (k j : ℕ) : ℕ :=
  if j < k then k + 1 + j else if j = k then 1 else if j = k + 1 then 0
  else if k % 2 = 1 then if (j - k) % 2 = 0 then j - k + 1 else j - k - 1
  else if j - k < 5 then if j - k = 2 then 2 else 7 - (j - k)
  else if (j - k) % 2 = 1 then j - k + 1 else j - k - 1
private def oddXInv (k v : ℕ) : ℕ :=
  if k + 1 ≤ v then v - (k + 1) else if v = 1 then k else if v = 0 then k + 1
  else if k % 2 = 1 then if v % 2 = 1 then k + v - 1 else k + v + 1
  else if v < 5 then if v = 2 then k + 2 else k + (7 - v)
  else if v % 2 = 0 then k + v - 1 else k + v + 1
private def oddY (k j : ℕ) : ℕ :=
  if j < k then k + 1 + j else if j = k then 1
  else if k % 2 = 1 then if (j - k) % 2 = 1 then j - k + 2 else j - k
  else if j - k < 4 then if j - k = 1 then 3 else if j - k = 2 then 2 else 4
  else if (j - k) % 2 = 0 then j - k + 2 else j - k
private def oddYInv (k v : ℕ) : ℕ :=
  if k + 1 ≤ v then v - (k + 1) else if v = 1 then k
  else if k % 2 = 1 then if v % 2 = 1 then k + v - 2 else k + v
  else if v < 5 then if v = 3 then k + 1 else if v = 2 then k + 2 else k + 3
  else if v % 2 = 0 then k + v - 2 else k + v
private def oddSum (k s : ℕ) : ℕ :=
  if s < 2 * k - 1 then 2 * k + 2 + s else if s = 2 * k - 1 then 2 * k + 1
  else if s = 2 * k then 2 else if s = 2 * k + 1 then 1
  else
    let u := s - (2 * k + 2)
    if k % 2 = 1 then if u % 2 = 0 then u + 3 else if u % 4 = 1 then u + 5 else u + 1
    else if u < 6 then if u % 3 = 0 then u + 3 else if u % 3 = 1 then u + 4 else u + 2
    else if (u - 6) % 2 = 0 then u + 3 else if (u - 6) % 4 = 1 then u + 5 else u + 1
private def oddSumInv (k v : ℕ) : ℕ :=
  if 2 * k + 2 ≤ v then v - (2 * k + 2) else if v = 2 * k + 1 then 2 * k - 1
  else if v = 2 then 2 * k else if v = 1 then 2 * k + 1
  else if k % 2 = 1 then
    if (v - 3) % 2 = 0 then 2 * k + 2 + (v - 3)
    else if (v - 3) % 4 = 1 then 2 * k + 2 + (v - 1) else 2 * k + 2 + (v - 5)
  else if v < 9 then
    if v % 3 = 0 then 2 * k + 2 + (v - 3)
    else if v % 3 = 1 then 2 * k + 2 + (v - 2) else 2 * k + 2 + (v - 4)
  else if (v - 9) % 2 = 0 then 2 * k + 8 + (v - 9)
  else if (v - 9) % 4 = 1 then 2 * k + 8 + (v - 7) else 2 * k + 8 + (v - 11)
private def oddRefl (k s : ℕ) : ℕ :=
  if s < 4 * k then
    if oddSum k s ≤ 2 * k then 2 * k + 1 + oddSum k s else oddSum k s - (2 * k + 1)
  else if s = 4 * k then 2 * k else 2 * k + 1
private def oddReflInv (k v : ℕ) : ℕ :=
  if v < 2 * k then oddSumInv k (v + (2 * k + 1)) else if v = 2 * k then 4 * k
  else if v = 2 * k + 1 then 4 * k + 1 else oddSumInv k (v - (2 * k + 1))

private lemma oddX_lt {k j : ℕ} (hk : k = 1 ∨ 3 ≤ k) (hj : j < 2 * k + 1) :
    oddX k j < 2 * k + 1 := by dsimp only [oddX]; split_ifs <;> omega

private lemma oddXInv_oddX {k j : ℕ} (hj : j < 2 * k + 1) : oddXInv k (oddX k j) = j := by
  generalize hv : oddX k j = v
  by_cases hp : k % 2 = 1
  · dsimp only [oddX] at hv; dsimp only [oddXInv]; split_ifs at hv ⊢ <;> omega
  · dsimp only [oddX] at hv; dsimp only [oddXInv]; split_ifs at hv ⊢ <;> omega

private lemma oddY_bounds {k j : ℕ} (hj : j < 2 * k) : 1 ≤ oddY k j ∧ oddY k j ≤ 2 * k := by
  dsimp only [oddY]; split_ifs <;> omega

private lemma oddYInv_oddY {k j : ℕ} (hk : k = 1 ∨ 3 ≤ k) (hj : j < 2 * k) :
    oddYInv k (oddY k j) = j := by
  generalize hv : oddY k j = v
  by_cases hp : k % 2 = 1
  · dsimp only [oddY] at hv; dsimp only [oddYInv]; split_ifs at hv ⊢ <;> omega
  · dsimp only [oddY] at hv; dsimp only [oddYInv]; split_ifs at hv ⊢ <;> omega

private lemma oddSum_bounds {k s : ℕ} (hs : s < 4 * k) : 1 ≤ oddSum k s ∧ oddSum k s ≤ 4 * k := by
  dsimp only [oddSum]; split_ifs <;> omega

private lemma oddSumInv_oddSum_even_ge {k s : ℕ} (hk : k = 1 ∨ 3 ≤ k) (hs : s < 4 * k)
    (hs1 : ¬ s < 2 * k + 2) (hp : ¬ k % 2 = 1) : oddSumInv k (oddSum k s) = s := by
  generalize hv : oddSum k s = v
  by_cases hu6 : s - (2 * k + 2) < 6
  · have hu : v = (if (s - (2 * k + 2)) % 3 = 0 then s - (2 * k + 2) + 3
        else if (s - (2 * k + 2)) % 3 = 1 then s - (2 * k + 2) + 4
        else s - (2 * k + 2) + 2) := by rw [← hv]; dsimp only [oddSum]; split_ifs <;> omega
    dsimp only [oddSumInv]; split_ifs at hu ⊢ <;> omega
  · have hu : v = (if (s - (2 * k + 2) - 6) % 2 = 0 then s - (2 * k + 2) + 3
        else if (s - (2 * k + 2) - 6) % 4 = 1 then s - (2 * k + 2) + 5
        else s - (2 * k + 2) + 1) := by rw [← hv]; dsimp only [oddSum]; split_ifs <;> omega
    dsimp only [oddSumInv]; split_ifs at hu ⊢ <;> omega

private lemma oddSumInv_oddSum {k s : ℕ} (hk : k = 1 ∨ 3 ≤ k) (hs : s < 4 * k) :
    oddSumInv k (oddSum k s) = s := by
  by_cases hs1 : s < 2 * k + 2
  · generalize hv : oddSum k s = v
    have hu : v = (if s < 2 * k - 1 then 2 * k + 2 + s
        else if s = 2 * k - 1 then 2 * k + 1 else if s = 2 * k then 2 else 1) := by
      rw [← hv]; dsimp only [oddSum]; split_ifs <;> omega
    dsimp only [oddSumInv]; split_ifs at hu ⊢ <;> omega
  · by_cases hp : k % 2 = 1
    · generalize hv : oddSum k s = v
      have hu : v = (if (s - (2 * k + 2)) % 2 = 0 then s - (2 * k + 2) + 3
          else if (s - (2 * k + 2)) % 4 = 1 then s - (2 * k + 2) + 5
          else s - (2 * k + 2) + 1) := by rw [← hv]; dsimp only [oddSum]; split_ifs <;> omega
      dsimp only [oddSumInv]; split_ifs at hu ⊢ <;> omega
    · exact oddSumInv_oddSum_even_ge hk hs hs1 hp

private lemma oddX_add_oddY {k j : ℕ} (hj : j < 2 * k) :
    oddX k j + oddY k j = oddSum k (2 * j) := by
  by_cases h1 : j ≤ k + 1
  · have hx : oddX k j = if j < k then k + 1 + j else if j = k then 1 else 0 := by
      dsimp only [oddX]; split_ifs <;> omega
    have hy : oddY k j = if j < k then k + 1 + j else if j = k then 1 else 3 := by
      dsimp only [oddY]; split_ifs <;> omega
    have hs : oddSum k (2 * j) = if j < k then 2 * k + 2 + 2 * j else if j = k then 2 else 3 := by
      dsimp only [oddSum]; split_ifs <;> omega
    rw [hx, hy, hs]; split_ifs <;> omega
  · by_cases hp : k % 2 = 1
    · have hx : oddX k j = (if (j - k) % 2 = 0 then j - k + 1 else j - k - 1) := by
        dsimp only [oddX]; split_ifs <;> omega
      have hy : oddY k j = (if (j - k) % 2 = 1 then j - k + 2 else j - k) := by
        dsimp only [oddY]; split_ifs <;> omega
      have hs : oddSum k (2 * j) = 2 * j - (2 * k + 2) + 3 := by
        dsimp only [oddSum]; split_ifs <;> omega
      rw [hx, hy, hs]; split_ifs <;> omega
    · have hx : oddX k j = (if j - k < 5 then if j - k = 2 then 2 else 7 - (j - k)
          else if (j - k) % 2 = 1 then j - k + 1 else j - k - 1) := by
        dsimp only [oddX]; split_ifs <;> omega
      have hy : oddY k j = (if j - k < 4 then if j - k = 1 then 3 else if j - k = 2 then 2 else 4
          else if (j - k) % 2 = 0 then j - k + 2 else j - k) := by
        dsimp only [oddY]; split_ifs <;> omega
      have hs : oddSum k (2 * j) = (if 2 * j - (2 * k + 2) < 6 then
          if (2 * j - (2 * k + 2)) % 3 = 0 then 2 * j - (2 * k + 2) + 3
          else if (2 * j - (2 * k + 2)) % 3 = 1 then 2 * j - (2 * k + 2) + 4
          else 2 * j - (2 * k + 2) + 2
        else 2 * j - (2 * k + 2) + 3) := by dsimp only [oddSum]; split_ifs <;> omega
      rw [hx, hy, hs]; split_ifs <;> omega

private lemma oddY_add_oddX_succ_even_gt {k j : ℕ} (hj : j < 2 * k)
    (h1 : ¬ j ≤ k) (hp : ¬ k % 2 = 1) : oddY k j + oddX k (j + 1) = oddSum k (2 * j + 1) := by
  rcases (by omega : j = k + 1 ∨ j = k + 2 ∨ j = k + 3 ∨ k + 4 ≤ j) with rfl | rfl | rfl | hj4
  · have hy : oddY k (k + 1) = 3 := by dsimp only [oddY]; split_ifs <;> omega
    have hx : oddX k (k + 1 + 1) = 2 := by dsimp only [oddX]; split_ifs <;> omega
    have hs : oddSum k (2 * (k + 1) + 1) = 5 := by dsimp only [oddSum]; split_ifs <;> omega
    omega
  · have hy : oddY k (k + 2) = 2 := by dsimp only [oddY]; split_ifs <;> omega
    have hx : oddX k (k + 2 + 1) = 4 := by dsimp only [oddX]; split_ifs <;> omega
    have hs : oddSum k (2 * (k + 2) + 1) = 6 := by dsimp only [oddSum]; split_ifs <;> omega
    omega
  · have hy : oddY k (k + 3) = 4 := by dsimp only [oddY]; split_ifs <;> omega
    have hx : oddX k (k + 3 + 1) = 3 := by dsimp only [oddX]; split_ifs <;> omega
    have hs : oddSum k (2 * (k + 3) + 1) = 7 := by dsimp only [oddSum]; split_ifs <;> omega
    omega
  · have hy : oddY k j = (if (j - k) % 2 = 0 then j - k + 2 else j - k) := by
      dsimp only [oddY]; split_ifs <;> omega
    have hx : oddX k (j + 1) = (if (j + 1 - k) % 2 = 1 then j + 2 - k else j - k) := by
      dsimp only [oddX]; split_ifs <;> omega
    have hs : oddSum k (2 * j + 1) = (if (2 * j + 1 - (2 * k + 2) - 6) % 4 = 1 then
        2 * j + 1 - (2 * k + 2) + 5 else 2 * j + 1 - (2 * k + 2) + 1) := by
      dsimp only [oddSum]; split_ifs <;> omega
    rw [hy, hx, hs]; split_ifs <;> omega

private lemma oddY_add_oddX_succ {k j : ℕ} (hj : j < 2 * k) :
    oddY k j + oddX k (j + 1) = oddSum k (2 * j + 1) := by
  by_cases h1 : j ≤ k
  · have hy : oddY k j = if j < k then k + 1 + j else 1 := by dsimp only [oddY]; split_ifs <;> omega
    have hx : oddX k (j + 1) = if j + 1 < k then k + 2 + j else if j + 1 = k then 1 else 0 := by
      dsimp only [oddX]; split_ifs <;> omega
    have hs : oddSum k (2 * j + 1) =
        if j + 1 < k then 2 * k + 3 + 2 * j else if j + 1 = k then 2 * k + 1 else 1 := by
      dsimp only [oddSum]; split_ifs <;> omega
    rw [hy, hx, hs]; split_ifs <;> omega
  · by_cases hp : k % 2 = 1
    · have hy : oddY k j = (if (j - k) % 2 = 1 then j - k + 2 else j - k) := by
        dsimp only [oddY]; split_ifs <;> omega
      have hx : oddX k (j + 1) = (if (j + 1 - k) % 2 = 0 then j + 2 - k else j - k) := by
        dsimp only [oddX]; split_ifs <;> omega
      have hs : oddSum k (2 * j + 1) = (if (2 * j + 1 - (2 * k + 2)) % 4 = 1 then
          2 * j + 1 - (2 * k + 2) + 5 else 2 * j + 1 - (2 * k + 2) + 1) := by
        dsimp only [oddSum]; split_ifs <;> omega
      rw [hy, hx, hs]; split_ifs <;> omega
    · exact oddY_add_oddX_succ_even_gt hj h1 hp

/-- For every odd integer `m ≥ 3`, `DihedralGroup (2 * m)` is terraced. -/
theorem isTerraced_dihedralGroup_two_mul_odd {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    IsTerraced (DihedralGroup (2 * m)) := by
  by_cases hm5 : m = 5
  · subst hm5
    have h4 : ∀ (P : ℕ → Prop) [DecidablePred P], (P 0 ∧ P 1 ∧ P 2 ∧ P 3) → ∀ j < 4, P j :=
      fun _ _ h j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
    have h5 : ∀ (P : ℕ → Prop) [DecidablePred P], (P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4) → ∀ j < 5, P j :=
      fun _ _ h j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
    have h10 : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ j < 5, P j ∧ P (j + 5)) → ∀ s < 10, P s :=
      fun _ _ h s hs ↦ if hs5 : s < 5 then (h s hs5).1 else by
        simpa [show s - 5 + 5 = s by omega] using (h (s - 5) (by omega)).2
    exact ⟨20, _, @isTerrace_dihedral_of_lin_chains 5 (by decide) ⟨by decide⟩
      d10C0 d10C0Inv d10C1 d10C1Inv d10Refl d10ReflInv
      (h5 _ (by decide)) (h5 _ (by decide)) (h4 _ (by decide)) (h4 _ (by decide))
      (h4 _ (by decide)) (h10 _ (h5 _ (by decide))) (h10 _ (h5 _ (by decide)))
      (h4 _ (by decide)) (h4 _ (by decide)) (by decide) (by decide)⟩
  · rcases hm with ⟨k, rfl⟩
    have hk : k = 1 ∨ 3 ≤ k := by omega
    let m0 := 2 * k + 1; let c1 := fun j ↦ m0 + oddY k j; let c1Inv := fun v ↦ oddYInv k (v - m0)
    refine ⟨4 * m0, _, @isTerrace_dihedral_of_lin_chains m0 (by omega) ⟨by omega⟩
      (oddX k) (oddXInv k) c1 c1Inv (oddRefl k) (oddReflInv k)
      (fun j hj ↦ oddX_lt hk hj) (fun _ hj ↦ oddXInv_oddX hj)
      (fun j hj ↦ by have hb := oddY_bounds (by dsimp [m0] at hj; omega); dsimp [c1]; omega)
      (fun j hj ↦ by have hb := oddY_bounds (by dsimp [m0] at hj; omega); dsimp [c1, m0]; omega)
      (fun j hj ↦ by
        dsimp [c1, c1Inv]; rw [Nat.add_sub_cancel_left]
        exact oddYInv_oddY hk (by dsimp [m0] at hj; omega))
      (fun s hs ↦ by
        dsimp only [oddRefl, m0] at hs ⊢
        split_ifs with hlt <;> [have := oddSum_bounds hlt; have := oddSum_bounds hlt; skip; skip]
          <;> omega)
      (fun s hs ↦ by
        dsimp only [oddRefl, oddReflInv, m0] at hs ⊢
        by_cases hlt : s < 4 * k
        · have hb := oddSum_bounds hlt; have hinv := oddSumInv_oddSum hk hlt; rw [ite_pos hlt]
          by_cases hle : oddSum k s ≤ 2 * k
          · rw [ite_pos hle, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
              show 2 * k + 1 + oddSum k s - (2 * k + 1) = oddSum k s by omega, hinv]
          · rw [ite_neg hle, ite_pos (by omega),
              show oddSum k s - (2 * k + 1) + (2 * k + 1) = oddSum k s by omega, hinv]
        · rw [ite_neg hlt]; split_ifs <;> omega)
      (fun j hj ↦ by
        have hj' : j < 2 * k := by dsimp [m0] at hj; omega
        have hsum := oddX_add_oddY hj'; have hb := oddSum_bounds (show 2 * j < 4 * k by omega)
        dsimp only [c1, oddRefl, m0]
        rw [ite_pos (by omega), show oddX k j + (2 * k + 1 + oddY k j) =
          2 * k + 1 + (oddX k j + oddY k j) by omega, hsum, mod_eq_ite_sub (by omega)]
        split_ifs <;> omega)
      (fun j hj ↦ by
        have hj' : j < 2 * k := by dsimp [m0] at hj; omega
        have hsum := oddY_add_oddX_succ hj'
        have hb := oddSum_bounds (show 2 * j + 1 < 4 * k by omega)
        dsimp only [c1, oddRefl, m0]
        rw [ite_pos (by omega), show 2 * k + 1 + oddY k j + oddX k (j + 1) =
          2 * k + 1 + (oddY k j + oddX k (j + 1)) by omega, hsum, mod_eq_ite_sub (by omega)]
        split_ifs <;> omega)
      (by
        have hzx : oddX k (m0 - 1) = k - 1 := by dsimp [oddX, m0]; split_ifs <;> omega
        have hzz : zAlt (m0 + 1) m0 = k + 1 := by dsimp [zAlt, m0]; split_ifs <;> omega
        rw [hzx, hzz, Nat.mod_eq_of_lt (by dsimp [m0]; omega)]
        dsimp [oddRefl, m0]; split_ifs <;> omega)
      (by dsimp [oddRefl, m0]; split_ifs <;> omega)⟩

private lemma zmod_two_sub_eq_add (a b : ZMod 2) : b - a = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private def dihedralTwoMulToProdHom (m : ℕ) :
    DihedralGroup (2 * m) →* DihedralGroup m × Multiplicative (ZMod 2) where
  toFun
    | .r j => (.r (ZMod.castHom (dvd_mul_left m 2) (ZMod m) j),
        Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) j))
    | .sr j => (.sr (ZMod.castHom (dvd_mul_left m 2) (ZMod m) j),
        Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) j))
  map_one' := Prod.ext (by rw [DihedralGroup.one_def]; simp) (by rw [DihedralGroup.one_def]; simp)
  map_mul' := by
    rintro (i | i) (j | j) <;> refine Prod.ext (by simp [map_add, map_sub]) ?_
    · simp only [DihedralGroup.r_mul_r, Prod.snd_mul, map_add, ofAdd_add]
    · simp only [DihedralGroup.r_mul_sr, Prod.snd_mul, map_sub, zmod_two_sub_eq_add, ofAdd_add]
    · simp only [DihedralGroup.sr_mul_r, Prod.snd_mul, map_add, ofAdd_add]
    · simp only [DihedralGroup.sr_mul_sr, Prod.snd_mul, map_sub, zmod_two_sub_eq_add, ofAdd_add]

/-- Explicit multiplicative isomorphism
`(DihedralGroup m × Multiplicative (ZMod 2)) ≃* DihedralGroup (2 * m)` for odd `m`. -/
noncomputable def dihedralGroupProdZModTwoMulEquiv {m : ℕ} (hm : Odd m) :
    (DihedralGroup m × Multiplicative (ZMod 2)) ≃* DihedralGroup (2 * m) := by
  have hm_pos : 0 < m := hm.pos
  have hinj : Function.Injective (dihedralTwoMulToProdHom m) := by
    rw [injective_iff_map_eq_one]; rintro (j | j) hg
    · have h1 : ZMod.castHom (dvd_mul_left m 2) (ZMod m) j = 0 := by
        have hf := congr_arg Prod.fst hg; change DihedralGroup.r _ = (1 : DihedralGroup m) at hf
        rw [DihedralGroup.one_def] at hf; injection hf
      have h2 : ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) j = 0 := by
        simpa [dihedralTwoMulToProdHom] using congr_arg (Multiplicative.toAdd ∘ Prod.snd) hg
      have hj_eq : j = (@ZMod.val (2 * m) j : ZMod (2 * m)) :=
        (@ZMod.natCast_zmod_val (2 * m) ⟨by omega⟩ j).symm
      rw [hj_eq, map_natCast, ZMod.natCast_eq_zero_iff] at h1 h2
      have hdvd : 2 * m ∣ j.val := (Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd h2 h1
      rw [hj_eq, Nat.eq_zero_of_dvd_of_lt hdvd (@ZMod.val_lt (2 * m) ⟨by omega⟩ j),
        Nat.cast_zero, DihedralGroup.r_zero]
    · have hf := congr_arg Prod.fst hg; change DihedralGroup.sr _ = (1 : DihedralGroup m) at hf
      rw [DihedralGroup.one_def] at hf; nomatch hf
  have hfinD : Finite (DihedralGroup m) :=
    Nat.finite_of_card_ne_zero (by rw [DihedralGroup.nat_card]; omega)
  have hcard : Nat.card (DihedralGroup (2 * m)) =
      Nat.card (DihedralGroup m × Multiplicative (ZMod 2)) := by
    rw [DihedralGroup.nat_card, Nat.card_prod, DihedralGroup.nat_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; omega
  exact (MulEquiv.ofBijective (dihedralTwoMulToProdHom m)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)).symm

/-- For every odd integer `m ≥ 3`, `DihedralGroup m × Multiplicative (ZMod 2)` is terraced. -/
theorem isTerraced_dihedralGroup_odd_prod_zmod_two {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    IsTerraced (DihedralGroup m × Multiplicative (ZMod 2)) :=
  (dihedralGroupProdZModTwoMulEquiv hm).isTerraced_iff.mpr
    (isTerraced_dihedralGroup_two_mul_odd hm hm3)

end PaperLib.AndersonIhrig
