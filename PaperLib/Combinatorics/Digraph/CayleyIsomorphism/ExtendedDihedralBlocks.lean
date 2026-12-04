module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedral

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Sylow

/-!
# Block Translations and Sylow Subgroup Reductions in Extended Dihedral Groups

Auxiliary block-permutation and Sylow-subgroup lemmas for `ExtendedDihedralGroup p` (`p` prime)
supporting the DCI-group classification for extended dihedral groups of order `4 * p`:
- `ExtendedDihedralGroup.blockPerm` and `ExtendedDihedralGroup.blockHom`: the elementary abelian
  subgroup `M ≅ (ZMod p)^4` translating the cyclic `ZMod p`-fibers independently;
- `ExtendedDihedralGroup.isPGroup_le_blockRange`: every `p`-subgroup of
  `Equiv.Perm (ExtendedDihedralGroup p)` containing `Equiv.mulLeft (a p)` lies inside
  `(blockHom p).range` when `5 ≤ p`;
- `ExtendedDihedralGroup.sliceSet`, `ExtendedDihedralGroup.blockHom_range_of_slices`, and
  `ExtendedDihedralGroup.blockHom_subspace_trichotomy`: invariance of the `ZMod 4`-indexed
  connection-set slices under block translations;
- `ExtendedDihedralGroup.exists_conj_leftMulSubgroup_of_conj_zpowers_a`: conjugating a regular
  copy of `ExtendedDihedralGroup p` into `Group.leftMulSubgroup (ExtendedDihedralGroup p)` once
  the generator `a p` has been conjugated into `Subgroup.zpowers (Equiv.mulLeft (a p))`.

## Main declarations
- `ExtendedDihedralGroup.blockPerm`, `ExtendedDihedralGroup.blockHom`
- `ExtendedDihedralGroup.isPGroup_le_blockRange`
- `ExtendedDihedralGroup.sliceSet`, `ExtendedDihedralGroup.blockHom_range_of_slices`,
  `ExtendedDihedralGroup.blockHom_subspace_trichotomy`
- `ExtendedDihedralGroup.fiberPerm`, `ExtendedDihedralGroup.piecewiseStepPerm`,
  `ExtendedDihedralGroup.mem_autSubgroup_of_offDiag_const`,
  `ExtendedDihedralGroup.exists_conj_leftMulSubgroup_of_conj_zpowers_a`
-/

@[expose] public section

namespace ExtendedDihedralGroup

open scoped Nat

/-- Fiberwise rotation translation on `ExtendedDihedralGroup p` indexed by `c : ZMod 4 → ZMod p`. -/
def blockPerm (p : ℕ) (c : ZMod 4 → ZMod p) : Equiv.Perm (ExtendedDihedralGroup p) where
  toFun g := ⟨g.rotExp + c g.stepExp, g.stepExp⟩
  invFun g := ⟨g.rotExp - c g.stepExp, g.stepExp⟩
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp

/-- Group homomorphism embedding `Multiplicative (ZMod 4 → ZMod p)` as fiberwise translations
in `Equiv.Perm (ExtendedDihedralGroup p)`. -/
def blockHom (p : ℕ) :
    Multiplicative (ZMod 4 → ZMod p) →* Equiv.Perm (ExtendedDihedralGroup p) where
  toFun c := blockPerm p (Multiplicative.toAdd c)
  map_one' := by ext g <;> simp [blockPerm]
  map_mul' c₁ c₂ := by
    ext g
    · change g.rotExp + (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) g.stepExp =
        g.rotExp + Multiplicative.toAdd c₂ g.stepExp + Multiplicative.toAdd c₁ g.stepExp
      simp only [Pi.add_apply]; ring
    · rfl

@[simp] lemma blockHom_apply (p : ℕ) (c : ZMod 4 → ZMod p)
    (g : ExtendedDihedralGroup p) :
    blockHom p (Multiplicative.ofAdd c) g = ⟨g.rotExp + c g.stepExp, g.stepExp⟩ := rfl

lemma mulLeft_a_eq_blockHom (p : ℕ) :
    Equiv.mulLeft (a p) = blockHom p (Multiplicative.ofAdd fun _ ↦ 1) := by
  ext ⟨i, j⟩ <;> simp [a_def, add_comm]

lemma mulLeft_b_conj_blockHom (p : ℕ) (c : ZMod 4 → ZMod p) :
    Equiv.mulLeft (b p) * blockHom p (Multiplicative.ofAdd c) * (Equiv.mulLeft (b p))⁻¹ =
      blockHom p (Multiplicative.ofAdd fun j ↦ -c (j - 1)) := by
  ext ⟨i, j⟩ <;> simp [b_def, signAct_neg_left, sub_eq_add_neg, add_comm]

lemma blockHom_nsmul (p : ℕ) (c : ZMod 4 → ZMod p) (n : ℕ) :
    (blockHom p (Multiplicative.ofAdd c)) ^ n = blockHom p (Multiplicative.ofAdd (n • c)) := by
  rw [← map_pow]; congr 1

lemma blockHom_zsmul (p : ℕ) (c : ZMod 4 → ZMod p) (n : ℤ) :
    (blockHom p (Multiplicative.ofAdd c)) ^ n = blockHom p (Multiplicative.ofAdd (n • c)) := by
  rw [← map_zpow]; congr 1

lemma mulLeft_a_zpow_apply (p : ℕ) (k : ℤ) (g : ExtendedDihedralGroup p) :
    ((Equiv.mulLeft (a p)) ^ k) g = ⟨g.rotExp + k, g.stepExp⟩ := by
  rw [mulLeft_a_eq_blockHom, blockHom_zsmul]; ext <;> simp

lemma orbit_zpowers_a_eq {p : ℕ} [Fact p.Prime] (g : ExtendedDihedralGroup p) :
    MulAction.orbit (Subgroup.zpowers (Equiv.mulLeft (a p))) g =
      {x : ExtendedDihedralGroup p | x.stepExp = g.stepExp} := by
  ext x; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨⟨_, k, rfl⟩, rfl⟩; simp
  · intro hx; refine ⟨⟨(Equiv.mulLeft (a p)) ^ (ZMod.cast (x.rotExp - g.rotExp) : ℤ),
      ⟨_, rfl⟩⟩, ?_⟩
    ext <;> simp [hx.symm]

lemma natCard_fiber {p : ℕ} (j : ZMod 4) :
    Nat.card {x : ExtendedDihedralGroup p | x.stepExp = j} = p := by
  let e : ZMod p ≃ {x : ExtendedDihedralGroup p | x.stepExp = j} :=
    { toFun := fun i ↦ ⟨⟨i, j⟩, rfl⟩
      invFun := fun x ↦ x.1.rotExp
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, r⟩, hx⟩ ↦ Subtype.ext (by dsimp at hx; subst hx; rfl) }
  rw [← Nat.card_congr e, Nat.card_zmod]

/-- For a prime `p ≥ 5`, every `p`-subgroup of `Equiv.Perm (ExtendedDihedralGroup p)` containing
`Equiv.mulLeft (a p)` lies inside the elementary abelian block-translation group
`(blockHom p).range`. -/
lemma isPGroup_le_blockRange {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Subgroup (Equiv.Perm (ExtendedDihedralGroup p))} (hK : IsPGroup p K)
    (ha : Equiv.mulLeft (a p) ∈ K) : K ≤ (blockHom p).range := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have horb_step (τ : K) (g : ExtendedDihedralGroup p) : (τ.1 g).stepExp = g.stepExp := by
    let P₁ := Subgroup.zpowers (Equiv.mulLeft (a p))
    have hP₁_le : P₁ ≤ K := Subgroup.zpowers_le.mpr ha
    have hcard_P₁ : Nat.card (MulAction.orbit P₁ g) = p := by rw [orbit_zpowers_a_eq, natCard_fiber]
    have hsub : MulAction.orbit P₁ g ⊆ MulAction.orbit K g :=
      fun _ ⟨⟨f, hf⟩, hx⟩ ↦ ⟨⟨f, hP₁_le hf⟩, hx⟩
    have hdvd_K : Nat.card (MulAction.orbit K g) ∣ Nat.card K := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K g), ← Subgroup.index_eq_card]
      exact Subgroup.index_dvd_card _
    obtain ⟨m, hmK⟩ := IsPGroup.iff_card.mp hK
    have hcard_ge : p ≤ Nat.card (MulAction.orbit K g) := by
      have hle := Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_P₁] at hle
    have hlt_p2 : Nat.card (MulAction.orbit K g) < p ^ 2 := by
      calc Nat.card (MulAction.orbit K g) ≤ Nat.card (ExtendedDihedralGroup p) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 4 * p := nat_card p
        _ < p ^ 2 := by nlinarith
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (hmK ▸ hdvd_K)
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk_eq, hk0, pow_zero] at hcard_ge; omega
    have hk_lt2 : k < 2 := by
      by_contra hge2; push Not at hge2
      exact Nat.not_le_of_lt hlt_p2 (Nat.le_of_dvd (by rw [hk_eq]; exact pow_pos hp.pos k)
        (hk_eq ▸ Nat.pow_dvd_pow p hge2))
    have hk1 : k = 1 := by omega
    have heq_orb : MulAction.orbit P₁ g = MulAction.orbit K g :=
      Set.eq_of_subset_of_card_le hsub
        (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk_eq, hk1, pow_one,
          hcard_P₁])
    have hmem : τ.1 g ∈ MulAction.orbit P₁ g := heq_orb.symm ▸ ⟨τ, rfl⟩
    rw [orbit_zpowers_a_eq] at hmem; exact hmem
  intro τ hτ
  have hfix_step (f : K) (i : ZMod p) (j : ZMod 4) :
      f.1 ⟨i, j⟩ = ⟨(f.1 ⟨i, j⟩).rotExp, j⟩ :=
    ExtendedDihedralGroup.ext rfl (horb_step f ⟨i, j⟩)
  let restrictHom (j : ZMod 4) : K →* Equiv.Perm (ZMod p) :=
    { toFun := fun f ↦
        { toFun := fun i ↦ (f.1 ⟨i, j⟩).rotExp
          invFun := fun i ↦ ((f⁻¹).1 ⟨i, j⟩).rotExp
          left_inv := fun i ↦ by
            have hinv : f.1⁻¹ (f.1 ⟨i, j⟩) = ⟨i, j⟩ := Equiv.symm_apply_apply f.1 _
            rw [hfix_step f i j] at hinv; exact congrArg rotExp hinv
          right_inv := fun i ↦ by
            have hinv : f.1 ((f⁻¹).1 ⟨i, j⟩) = ⟨i, j⟩ := Equiv.apply_symm_apply f.1 _
            rw [hfix_step f⁻¹ i j] at hinv; exact congrArg rotExp hinv }
      map_one' := by ext i; rfl
      map_mul' := fun f₁ f₂ ↦ by
        ext i; dsimp
        change (f₁.1 (f₂.1 ⟨i, j⟩)).rotExp = (f₁.1 ⟨(f₂.1 ⟨i, j⟩).rotExp, j⟩).rotExp
        rw [← hfix_step f₂ i j] }
  have hsingle (j : ZMod 4) : ∃ c : ZMod p, restrictHom j ⟨τ, hτ⟩ = Equiv.addRight c := by
    let Kj := (restrictHom j).range
    have hadd1 : Equiv.addRight (1 : ZMod p) ∈ Kj :=
      ⟨⟨Equiv.mulLeft (a p), ha⟩, by ext i; simp [restrictHom, a_def, add_comm]⟩
    have hpow_ar (n : ℕ) (i : ZMod p) :
        ((Equiv.addRight (1 : ZMod p)) ^ n) i = i + (n : ZMod p) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]
    have hord : orderOf (Equiv.addRight (1 : ZMod p)) = p := by
      refine orderOf_eq_prime (by ext i; rw [hpow_ar]; simp) ?_
      intro h1; have := DFunLike.congr_fun h1 0; simp at this
    have hcard_ge : p ≤ Nat.card Kj := by
      have hdvd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hadd1)
      rw [Nat.card_zpowers, hord] at hdvd; exact Nat.le_of_dvd Nat.card_pos hdvd
    have hKj : IsPGroup p Kj := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK
      have hdvd : Nat.card Kj ∣ p ^ n := by
        rw [← hn, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange (restrictHom j)).toEquiv]
        exact Subgroup.card_quotient_dvd_card (restrictHom j).ker
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact IsPGroup.iff_card.mpr ⟨m, hm⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hKj
    have hcard_perm : Nat.card (Equiv.Perm (ZMod p)) = p ! := by rw [Nat.card_perm, Nat.card_zmod]
    have hdvd_fact : Nat.card Kj ∣ p ! := by
      have h := Subgroup.card_subgroup_dvd_card Kj; rwa [hcard_perm] at h
    rw [hm] at hdvd_fact
    have hm_lt2 : m < 2 := by
      by_contra hge2; push Not at hge2
      have hp2 : p ^ 2 ∣ p ! := (Nat.pow_dvd_pow p hge2).trans hdvd_fact
      have hp2' : p * p ∣ p * (p - 1)! := by simpa [sq, Nat.mul_factorial_pred hp.ne_zero] using hp2
      have hle_pred : p ≤ p - 1 := hp.dvd_factorial.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp2')
      omega
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm, hm0, pow_zero] at hcard_ge; omega
    have heq : Subgroup.zpowers (Equiv.addRight (1 : ZMod p)) = Kj :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hadd1)
        (by rw [hm, show m = 1 by omega, pow_one, Nat.card_zpowers, hord])
    have hmem : restrictHom j ⟨τ, hτ⟩ ∈ Subgroup.zpowers (Equiv.addRight (1 : ZMod p)) := by
      rw [heq]; exact ⟨⟨τ, hτ⟩, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    refine ⟨(k : ZMod p), ?_⟩; rw [← hk]; ext i; cases k with
    | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, hpow_ar]; simp
    | negSucc n =>
      rw [zpow_negSucc]; apply (Equiv.addRight (1 : ZMod p) ^ (n + 1)).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hpow_ar]
      simp [add_assoc]
  choose c hc using hsingle
  refine ⟨Multiplicative.ofAdd c, ?_⟩
  ext ⟨i, j⟩
  · simpa [restrictHom, add_comm] using (DFunLike.congr_fun (hc j) i).symm
  · exact (horb_step ⟨τ, hτ⟩ ⟨i, j⟩).symm

/-- Slice of a connection set `S ⊆ ExtendedDihedralGroup p` at step difference `j₀ - j₁`. -/
def sliceSet {p : ℕ} (S : Set (ExtendedDihedralGroup p)) (j₀ j₁ : ZMod 4) : Set (ZMod p) :=
  {d : ZMod p | (⟨d, j₀ - j₁⟩ : ExtendedDihedralGroup p) ∈ S}

@[simp] lemma mem_sliceSet {p : ℕ} {S : Set (ExtendedDihedralGroup p)} {j₀ j₁ : ZMod 4}
    {d : ZMod p} :
    d ∈ sliceSet S j₀ j₁ ↔ (⟨d, j₀ - j₁⟩ : ExtendedDihedralGroup p) ∈ S := Iff.rfl

private lemma zmod_prime_eq_empty_or_univ_of_add_mem_iff {p : ℕ} [Fact p.Prime]
    {E : Set (ZMod p)} {δ : ZMod p} (hδ : δ ≠ 0) (hinv : ∀ d : ZMod p, d + δ ∈ E ↔ d ∈ E) :
    E = ∅ ∨ E = Set.univ := by
  by_cases hemp : E = ∅
  · exact .inl hemp
  · right; obtain ⟨d₀, hd₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hnat (n : ℕ) : d₀ + (n : ZMod p) * δ ∈ E := by
      induction n with
      | zero => simpa using hd₀
      | succ n ih => push_cast; rw [add_mul, one_mul, ← add_assoc]; exact (hinv _).mpr ih
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    let n : ℕ := ((x - d₀) * δ⁻¹).val
    have hx : d₀ + (n : ZMod p) * δ = x := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ, mul_one, add_sub_cancel]
    exact hx ▸ hnat n

/-- If `blockHom p c` preserves `Cay(ExtendedDihedralGroup p, S)` with `c j₀ ≠ c j₁`,
then `sliceSet S j₀ j₁` is either empty or `Set.univ`. -/
lemma sliceSet_eq_empty_or_univ_of_ne {p : ℕ} [Fact p.Prime]
    {S : Set (ExtendedDihedralGroup p)} {c : ZMod 4 → ZMod p}
    (hmem : blockHom p (Multiplicative.ofAdd c) ∈
      Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {j₀ j₁ : ZMod 4} (hne : c j₀ ≠ c j₁) :
    sliceSet S j₀ j₁ = ∅ ∨ sliceSet S j₀ j₁ = Set.univ := by
  have hdiff : c j₀ - c j₁ ≠ 0 := sub_ne_zero.mpr hne
  have hδ : signAct j₁ (c j₀ - c j₁) ≠ 0 := by
    by_cases h : j₁ = 0 ∨ j₁ = 2 <;> simp [signAct_def, h, hdiff, sub_ne_zero.mpr hne.symm]
  refine zmod_prime_eq_empty_or_univ_of_add_mem_iff hδ fun d ↦ ?_
  have hadj := hmem ⟨0, j₁⟩ ⟨signAct j₁ d, j₀⟩
  simp only [Digraph.cayley_adj, blockHom_apply] at hadj
  have h1 : ((⟨0, j₁⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨signAct j₁ d, j₀⟩) = ⟨d, j₀ - j₁⟩ := by
    ext <;> simp [signAct_neg_left, sub_eq_add_neg, add_comm]
  have h2 : ((⟨0 + c j₁, j₁⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨signAct j₁ d + c j₀, j₀⟩) =
      ⟨d + signAct j₁ (c j₀ - c j₁), j₀ - j₁⟩ := by
    ext
    · simp only [zero_add, inv_mk, mk_mul_mk, signAct_neg_left, signAct_add, signAct_self,
        sub_eq_add_neg, signAct_neg]
      ring
    · simp [sub_eq_add_neg, add_comm]
  rw [h1, h2] at hadj; exact hadj

/-- If `blockHom p c` preserves `Cay(ExtendedDihedralGroup p, S)` with `c j₀ ≠ 0` and `c j₁ = 0`,
then `sliceSet S j₀ j₁` is either empty or `Set.univ`. -/
lemma sliceSet_eq_empty_or_univ_of_zero {p : ℕ} [Fact p.Prime]
    {S : Set (ExtendedDihedralGroup p)} {c : ZMod 4 → ZMod p}
    (hmem : blockHom p (Multiplicative.ofAdd c) ∈
      Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {j₀ j₁ : ZMod 4} (hj₀ : c j₀ ≠ 0) (hj₁ : c j₁ = 0) :
    sliceSet S j₀ j₁ = ∅ ∨ sliceSet S j₀ j₁ = Set.univ :=
  sliceSet_eq_empty_or_univ_of_ne hmem (by rw [hj₁]; exact hj₀)

/-- If `p` is odd, `blockHom p c` preserves `Cay(ExtendedDihedralGroup p, S)`, `j₁ ∈ {0, 2}`,
and `c j₀ = -c j₁ ≠ 0`, then `sliceSet S j₀ j₁` is either empty or `Set.univ`. -/
lemma sliceSet_eq_empty_or_univ_of_opp_two {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {S : Set (ExtendedDihedralGroup p)} {c : ZMod 4 → ZMod p}
    (hmem : blockHom p (Multiplicative.ofAdd c) ∈
      Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {j₀ j₁ : ZMod 4} (hj₁ : j₁ = 0 ∨ j₁ = 2) (hopp : c j₀ = -c j₁) (hj₀ : c j₀ ≠ 0) :
    sliceSet S j₀ j₁ = ∅ ∨ sliceSet S j₀ j₁ = Set.univ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩; intro h0
    have hprime : (2 * k + 1).Prime := Fact.out
    have hdvd : (2 * k + 1) ∣ 2 :=
      (ZMod.natCast_eq_zero_iff (2 : ℕ) (2 * k + 1)).mp (by simpa using h0)
    have hle : 2 * k + 1 ≤ 2 := Nat.le_of_dvd Nat.zero_lt_two hdvd
    have := hprime.two_le; omega
  refine zmod_prime_eq_empty_or_univ_of_add_mem_iff (mul_ne_zero h2 hj₀) fun d ↦ ?_
  have hadj := hmem ⟨0, j₁⟩ ⟨d, j₀⟩
  simp only [Digraph.cayley_adj, blockHom_apply, zero_add] at hadj
  have h1 : ((⟨0, j₁⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨d, j₀⟩) = ⟨d, j₀ - j₁⟩ := by
    rcases hj₁ with rfl | rfl
    · ext <;> simp [sub_eq_add_neg]
    · have hneg2 : -(2 : ZMod 4) = (2 : ZMod 4) := by decide
      ext <;> simp [signAct_def, hneg2, sub_eq_add_neg, add_comm]
  have h2' : ((⟨c j₁, j₁⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨d + c j₀, j₀⟩) =
      ⟨d + (2 : ZMod p) * c j₀, j₀ - j₁⟩ := by
    rcases hj₁ with rfl | rfl
    · ext <;> simp [signAct_def, hopp, sub_eq_add_neg, add_comm]; ring
    · have hneg2 : -(2 : ZMod 4) = (2 : ZMod 4) := by decide
      ext <;> simp [signAct_def, hneg2, hopp, sub_eq_add_neg, add_comm]; ring
  rw [h1, h2'] at hadj; exact hadj

private lemma blockHom_single_mem_of_slices {p : ℕ} {S : Set (ExtendedDihedralGroup p)}
    (j₀ : ZMod 4)
    (hslices : ∀ a b : ZMod 4, a ≠ b → sliceSet S a b = ∅ ∨ sliceSet S a b = Set.univ) :
    blockHom p (Multiplicative.ofAdd (Pi.single j₀ (1 : ZMod p))) ∈
      Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S := by
  have hdiff_slice {r₁ r₂ : ZMod 4} (hne : r₂ ≠ r₁) (x₁ x₂ : ZMod p) :
      ((⟨x₁, r₁⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨x₂, r₂⟩) ∈ S ↔
        (-signAct r₁ x₁ + signAct r₁ x₂) ∈ sliceSet S r₂ r₁ := by
    simp only [sliceSet, Set.mem_ofPred_eq, inv_mk, mk_mul_mk, signAct_neg_left,
      sub_eq_add_neg, add_comm]
  intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩; simp only [Digraph.cayley_adj, blockHom_apply]
  by_cases h1 : r₁ = j₀ <;> by_cases h2 : r₂ = j₀
  · subst r₁ r₂
    have heq : ((⟨i₁ + (Pi.single j₀ (1 : ZMod p) : ZMod 4 → ZMod p) j₀, j₀⟩ :
        ExtendedDihedralGroup p)⁻¹ *
        ⟨i₂ + (Pi.single j₀ (1 : ZMod p) : ZMod 4 → ZMod p) j₀, j₀⟩) =
        (⟨i₁, j₀⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨i₂, j₀⟩ := by
      ext <;> simp [signAct_neg_left, signAct_add, add_comm, add_left_comm]
    rw [heq]
  · have hne : r₂ ≠ r₁ := fun h ↦ h2 (h.trans h1); rw [hdiff_slice hne, hdiff_slice hne]
    rcases hslices r₂ r₁ hne with h | h <;> rw [h] <;> simp
  · have hne : r₂ ≠ r₁ := fun h ↦ h1 (h ▸ h2); rw [hdiff_slice hne, hdiff_slice hne]
    rcases hslices r₂ r₁ hne with h | h <;> rw [h] <;> simp
  · simp [h1, h2]

private lemma zmod4_cases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

/-- If every off-diagonal slice `sliceSet S a b` (`a ≠ b`) is empty or `Set.univ`, then the full
elementary abelian block-translation group `(blockHom p).range` lies in
`Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S`. -/
lemma blockHom_range_of_slices {p : ℕ} [Fact p.Prime] {S : Set (ExtendedDihedralGroup p)}
    (hslices : ∀ a b : ZMod 4, a ≠ b → sliceSet S a b = ∅ ∨ sliceSet S a b = Set.univ) :
    (blockHom p).range ≤ Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S := by
  let A := Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S
  have hadd {d₁ d₂ : ZMod 4 → ZMod p}
      (h1 : blockHom p (Multiplicative.ofAdd d₁) ∈ A)
      (h2 : blockHom p (Multiplicative.ofAdd d₂) ∈ A) :
      blockHom p (Multiplicative.ofAdd (d₁ + d₂)) ∈ A := by
    rw [ofAdd_add, map_mul]; exact A.mul_mem h1 h2
  have hsmul (r : ZMod p) {d : ZMod 4 → ZMod p}
      (h : blockHom p (Multiplicative.ofAdd d) ∈ A) :
      blockHom p (Multiplicative.ofAdd (r • d)) ∈ A := by
    have hrc : r • d = r.val • d := by ext j; simp
    rw [hrc, ← blockHom_nsmul]; exact A.pow_mem h r.val
  rintro _ ⟨c_in, rfl⟩
  have hdecomp : c_in = Multiplicative.ofAdd
      (c_in.toAdd 0 • Pi.single 0 1 + c_in.toAdd 1 • Pi.single 1 1 +
        c_in.toAdd 2 • Pi.single 2 1 + c_in.toAdd 3 • Pi.single 3 1) := by
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h02 : (0 : ZMod 4) ≠ 2 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    apply Multiplicative.toAdd.injective; ext j
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm]
  rw [hdecomp]
  exact hadd (hadd (hadd
    (hsmul _ (blockHom_single_mem_of_slices 0 hslices))
    (hsmul _ (blockHom_single_mem_of_slices 1 hslices)))
    (hsmul _ (blockHom_single_mem_of_slices 2 hslices)))
    (hsmul _ (blockHom_single_mem_of_slices 3 hslices))

/-- Shift-invariant subspace trichotomy for `blockHom p` inside
`Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S`: either only constant vectors occur,
or only parity-constant vectors `(u, v, u, v)` occur (and all such vectors occur), or the
entire 4-dimensional space `(blockHom p).range` lies in the automorphism group. -/
lemma blockHom_subspace_trichotomy {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (S : Set (ExtendedDihedralGroup p)) :
    let A := Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S
    (∀ c : ZMod 4 → ZMod p, blockHom p (Multiplicative.ofAdd c) ∈ A → ∀ j, c j = c 0) ∨
      ((∀ c : ZMod 4 → ZMod p, blockHom p (Multiplicative.ofAdd c) ∈ A →
          c 0 = c 2 ∧ c 1 = c 3) ∧
        ∀ u v : ZMod p,
          blockHom p (Multiplicative.ofAdd fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then u else v) ∈ A) ∨
      (blockHom p).range ≤ A := by
  intro A
  let inV (c : ZMod 4 → ZMod p) : Prop := blockHom p (Multiplicative.ofAdd c) ∈ A
  have hV_add {c₁ c₂ : ZMod 4 → ZMod p} (h1 : inV c₁) (h2 : inV c₂) : inV (c₁ + c₂) := by
    change blockHom p (Multiplicative.ofAdd (c₁ + c₂)) ∈ A
    rw [ofAdd_add, map_mul]; exact A.mul_mem h1 h2
  have hV_neg {c : ZMod 4 → ZMod p} (h : inV c) : inV (-c) := by
    change blockHom p (Multiplicative.ofAdd (-c)) ∈ A; rw [ofAdd_neg, map_inv]; exact A.inv_mem h
  have hV_sub {c₁ c₂ : ZMod 4 → ZMod p} (h1 : inV c₁) (h2 : inV c₂) : inV (c₁ - c₂) := by
    rw [sub_eq_add_neg]; exact hV_add h1 (hV_neg h2)
  have hV_smul (r : ZMod p) {c : ZMod 4 → ZMod p} (h : inV c) : inV (r • c) := by
    have hrc : r • c = r.val • c := by ext j; simp
    change blockHom p (Multiplicative.ofAdd (r • c)) ∈ A
    rw [hrc, ← blockHom_nsmul]; exact A.pow_mem h r.val
  have hV_one : inV (fun _ ↦ 1) := by
    change blockHom p (Multiplicative.ofAdd fun _ ↦ 1) ∈ A
    rw [← mulLeft_a_eq_blockHom]; exact Group.leftMulSubgroup_le_cayleyAutSubgroup _ S ⟨a p, rfl⟩
  have hV_ext {c₁ c₂ : ZMod 4 → ZMod p} (h : inV c₁) (heq : ∀ j : ZMod 4, c₁ j = c₂ j) :
      inV c₂ := by
    have hfun : c₁ = c₂ := funext heq
    rwa [← hfun]
  have hV_shift {c : ZMod 4 → ZMod p} (h : inV c) : inV (fun j ↦ c (j - 1)) := by
    have hy1 : Equiv.mulLeft (b p) ∈ A := Group.leftMulSubgroup_le_cayleyAutSubgroup _ S ⟨b p, rfl⟩
    have hconj : blockHom p (Multiplicative.ofAdd fun j ↦ -c (j - 1)) ∈ A := by
      rw [← mulLeft_b_conj_blockHom]; exact A.mul_mem (A.mul_mem hy1 h) (A.inv_mem hy1)
    exact hV_ext (hV_neg hconj) fun j ↦ neg_neg _
  have hz4_10 : (1 : ZMod 4) ≠ 0 := by decide
  have hz4_12 : (1 : ZMod 4) ≠ 2 := by decide
  have hz4_30 : (3 : ZMod 4) ≠ 0 := by decide
  have hz4_32 : (3 : ZMod 4) ≠ 2 := by decide
  have hz4_20 : (2 : ZMod 4) ≠ 0 := by decide
  have hz4_31 : (3 : ZMod 4) ≠ 1 := by decide
  by_cases hconst : ∀ c : ZMod 4 → ZMod p, inV c → ∀ j, c j = c 0
  · exact .inl hconst
  · by_cases heven : ∀ c : ZMod 4 → ZMod p, inV c → c 0 = c 2 ∧ c 1 = c 3
    · right; left; refine ⟨heven, fun u v ↦ ?_⟩
      push Not at hconst; obtain ⟨c, hcV, j, hj⟩ := hconst; obtain ⟨hc02, hc13⟩ := heven c hcV
      have hne : c 0 ≠ c 1 := fun h01 ↦ by
        rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> simp_all
      let e0 : ZMod 4 → ZMod p := fun r ↦ if r = 0 ∨ r = 2 then 1 else 0
      have he0 : inV e0 := by
        refine hV_ext (hV_smul (c 0 - c 1)⁻¹ (hV_sub hcV (hV_smul (c 1) hV_one))) fun r ↦ ?_
        rcases zmod4_cases r with rfl | rfl | rfl | rfl <;>
          simp [e0, hz4_10, hz4_12, hz4_30, hz4_32, ← hc02, ← hc13,
            inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
      have he1 : inV (fun r ↦ if r = 0 ∨ r = 2 then 0 else 1) := by
        refine hV_ext (hV_shift he0) fun r ↦ ?_
        rcases zmod4_cases r with rfl | rfl | rfl | rfl <;>
          simp [e0, show (0 : ZMod 4) - 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
            show (3 : ZMod 4) - 1 = 2 by decide, hz4_10, hz4_12, hz4_30, hz4_32]
      refine hV_ext (hV_add (hV_smul u he0) (hV_smul v he1)) fun r ↦ ?_
      rcases zmod4_cases r with rfl | rfl | rfl | rfl <;>
        simp [e0, hz4_10, hz4_12, hz4_30, hz4_32]
    · right; right; push Not at heven; obtain ⟨c₀, hc₀V, hnot2⟩ := heven
      obtain ⟨c, hcV, hc02⟩ : ∃ c : ZMod 4 → ZMod p, inV c ∧ c 0 ≠ c 2 := by
        by_cases h02 : c₀ 0 ≠ c₀ 2; · exact ⟨c₀, hc₀V, h02⟩
        · push Not at h02
          exact ⟨fun j ↦ c₀ (j - 1), hV_shift hc₀V, fun (h : c₀ ((0 : ZMod 4) - 1) =
              c₀ ((2 : ZMod 4) - 1)) ↦ (hnot2 h02) (by
            rw [show (0 : ZMod 4) - 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide] at h
            exact h.symm)⟩
      let d : ZMod 4 → ZMod p := c - fun j ↦ c (j - 2)
      have hdV : inV d := by
        refine hV_sub hcV (hV_ext (hV_shift (hV_shift hcV)) fun j ↦ ?_)
        congr 1; ring
      let td : ZMod 4 → ZMod p := fun j ↦ d (j - 1); have htdV : inV td := hV_shift hdV
      let u : ZMod p := c 0 - c 2; let v : ZMod p := c 1 - c 3
      have hu : u ≠ 0 := sub_ne_zero.mpr hc02
      have hd0 : d 0 = u := rfl; have hd1 : d 1 = v := rfl
      have hd2 : d 2 = -u := by change c 2 - c (2 - 2) = -(c 0 - c 2); simp
      have hd3 : d 3 = -v := by
        change c 3 - c (3 - 2) = -(c 1 - c 3); rw [show (3 : ZMod 4) - 2 = 1 by decide]; simp
      have htd0 : td 0 = -v := by
        change d ((0 : ZMod 4) - 1) = -v
        rw [show (0 : ZMod 4) - 1 = 3 by decide]; exact hd3
      have htd1 : td 1 = u := rfl
      have htd2 : td 2 = v := by
        change d ((2 : ZMod 4) - 1) = v
        rw [show (2 : ZMod 4) - 1 = 1 by decide]; exact hd1
      have htd3 : td 3 = -u := by
        change d ((3 : ZMod 4) - 1) = -u
        rw [show (3 : ZMod 4) - 1 = 2 by decide]; exact hd2
      have h2 : (2 : ZMod p) ≠ 0 := by
        rcases hodd with ⟨k, rfl⟩; intro h0
        have hprime : (2 * k + 1).Prime := Fact.out
        have hdvd : (2 * k + 1) ∣ 2 :=
          (ZMod.natCast_eq_zero_iff (2 : ℕ) (2 * k + 1)).mp (by simpa using h0)
        have hle : 2 * k + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have := hprime.two_le; omega
      have hsl20 : sliceSet S 2 0 = ∅ ∨ sliceSet S 2 0 = Set.univ :=
        sliceSet_eq_empty_or_univ_of_ne hdV (by
          rw [hd2, hd0]; intro h; apply hu
          have h2u : (2 : ZMod p) * u = 0 := by
            calc (2 : ZMod p) * u = u + u := two_mul u
              _ = -u + u := by rw [h]
              _ = 0 := neg_add_cancel u
          exact (mul_eq_zero.mp h2u).resolve_left h2)
      have hsl13 : (sliceSet S 1 0 = ∅ ∨ sliceSet S 1 0 = Set.univ) ∧
          (sliceSet S 3 0 = ∅ ∨ sliceSet S 3 0 = Set.univ) := by
        by_cases huv : u ^ 2 - v ^ 2 ≠ 0
        · refine ⟨sliceSet_eq_empty_or_univ_of_ne hdV ?_, sliceSet_eq_empty_or_univ_of_ne hdV ?_⟩
          · rw [hd1, hd0]; intro h; apply huv
            calc u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
              _ = (u + v) * 0 := by rw [sub_eq_zero.mpr h.symm]
              _ = 0 := mul_zero _
          · rw [hd3, hd0]; intro h; apply huv
            calc u ^ 2 - v ^ 2 = -(u - v) * (-v - u) := by ring
              _ = -(u - v) * 0 := by rw [sub_eq_zero.mpr h]
              _ = 0 := mul_zero _
        · push Not at huv
          let w0 : ZMod 4 → ZMod p :=
            ((2 : ZMod p) * u ^ 2)⁻¹ • (u • d - v • td)
          have hw0V : inV w0 := hV_smul _ (hV_sub (hV_smul u hdV) (hV_smul v htdV))
          have h2u2 : (2 : ZMod p) * u ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hu)
          have hw0_0 : w0 0 = 1 := by
            dsimp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [hd0, htd0]
            calc ((2 : ZMod p) * u ^ 2)⁻¹ * (u * u - v * -v) =
                  ((2 : ZMod p) * u ^ 2)⁻¹ * ((2 : ZMod p) * u ^ 2 - (u ^ 2 - v ^ 2)) := by ring
              _ = ((2 : ZMod p) * u ^ 2)⁻¹ * ((2 : ZMod p) * u ^ 2) := by rw [huv, sub_zero]
              _ = 1 := inv_mul_cancel₀ h2u2
          have hw0_1 : w0 1 = 0 := by
            dsimp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [hd1, htd1]; ring
          have hw0_3 : w0 3 = 0 := by
            dsimp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [hd3, htd3]; ring
          exact ⟨sliceSet_eq_empty_or_univ_of_ne hw0V (by rw [hw0_1, hw0_0]; exact zero_ne_one),
            sliceSet_eq_empty_or_univ_of_ne hw0V (by rw [hw0_3, hw0_0]; exact zero_ne_one)⟩
      rcases hsl13 with ⟨hsl10, hsl30⟩
      apply blockHom_range_of_slices; intro a b hab
      have hdiff_eq (a' b' : ZMod 4) (h : a - b = a' - b') :
          sliceSet S a b = sliceSet S a' b' := by ext x; simp [sliceSet, h]
      rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod4_cases b with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · rw [hdiff_eq 3 0 (by decide)]; exact hsl30
      · rw [hdiff_eq 2 0 (by decide)]; exact hsl20
      · rw [hdiff_eq 1 0 (by decide)]; exact hsl10
      · rw [hdiff_eq 1 0 (by decide)]; exact hsl10
      · exact absurd rfl hab
      · rw [hdiff_eq 3 0 (by decide)]; exact hsl30
      · rw [hdiff_eq 2 0 (by decide)]; exact hsl20
      · rw [hdiff_eq 2 0 (by decide)]; exact hsl20
      · rw [hdiff_eq 1 0 (by decide)]; exact hsl10
      · exact absurd rfl hab
      · rw [hdiff_eq 3 0 (by decide)]; exact hsl30
      · rw [hdiff_eq 3 0 (by decide)]; exact hsl30
      · rw [hdiff_eq 2 0 (by decide)]; exact hsl20
      · rw [hdiff_eq 1 0 (by decide)]; exact hsl10
      · exact absurd rfl hab

private lemma perm_zmod4_to_fin4 (π : Equiv.Perm (ZMod 4)) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ x : ZMod 4, (π x).val = (![a, b, c, d] ⟨x.val, x.val_lt⟩).val :=
  ⟨⟨(π 0).val, (π 0).val_lt⟩, ⟨(π 1).val, (π 1).val_lt⟩,
   ⟨(π 2).val, (π 2).val_lt⟩, ⟨(π 3).val, (π 3).val_lt⟩,
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun h ↦ absurd (ZMod.val_injective 4 (congrArg Fin.val h)) (π.injective.ne (by decide)),
   fun x ↦ by rcases zmod4_cases x with rfl | rfl | rfl | rfl <;> rfl⟩

private lemma perm_zmod4_iter_fin4 {π : Equiv.Perm (ZMod 4)} {f : Fin 4 → Fin 4}
    (hf : ∀ x : ZMod 4, (π x).val = (f ⟨x.val, x.val_lt⟩).val) (n : ℕ) (x : ZMod 4) :
    ((π ^ n) x).val = (f^[n] ⟨x.val, x.val_lt⟩).val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hf]
    have hfin : (⟨((π ^ n) x).val, ((π ^ n) x).val_lt⟩ : Fin 4) = f^[n] ⟨x.val, x.val_lt⟩ :=
      Fin.ext (ih x)
    exact (congrArg (fun a : Fin 4 ↦ (f a).val) hfin).trans
      (congrArg Fin.val (Function.iterate_succ_apply' f n ⟨x.val, x.val_lt⟩).symm)

lemma perm_zmod4_pow_four_of_pow_eight (σ : Equiv.Perm (ZMod 4)) (h : σ ^ 8 = 1) :
    σ ^ 4 = 1 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hf⟩ := perm_zmod4_to_fin4 σ
  have hcheck : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ i : Fin 4, (![a, b, c, d])^[8] i = i) → ∀ i : Fin 4, (![a, b, c, d])^[4] i = i := by
    decide
  have h8 : ∀ i : Fin 4, (![a, b, c, d])^[8] i = i := fun i ↦ by
    have hi := congrArg (fun τ : Equiv.Perm (ZMod 4) ↦ (τ (i.val : ZMod 4)).val) h
    have hi2 := perm_zmod4_iter_fin4 hf 8 (i.val : ZMod 4)
    have hval : ((![a, b, c, d])^[8] i).val = i.val := by
      have hi1 := hi2.symm.trans hi
      simpa [Equiv.Perm.one_apply, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] using hi1
    exact Fin.ext hval
  ext x; apply ZMod.val_injective 4; rw [perm_zmod4_iter_fin4 hf 4]
  have h4 := hcheck a b c d hab hac had hbc hbd hcd h8 ⟨x.val, x.val_lt⟩
  change ((![a, b, c, d])^[4] ⟨x.val, x.val_lt⟩).val = x.val; rw [h4]

lemma perm_zmod4_addRight_one_eq_or_eq_inv (σ₂ : Equiv.Perm (ZMod 4)) (h2 : σ₂ ^ 4 = 1)
    (h2' : σ₂ ^ 2 ≠ 1) (h12 : (Equiv.addRight (1 : ZMod 4) * σ₂) ^ 4 = 1) :
    σ₂ = Equiv.addRight (1 : ZMod 4) ∨ σ₂ = (Equiv.addRight (1 : ZMod 4))⁻¹ := by revert σ₂; decide

lemma perm_zmod4_surj_zero (π : Equiv.Perm (ZMod 4)) (h1 : π ^ 4 = 1) (h2 : π ^ 2 ≠ 1)
    (j : ZMod 4) : ∃ m : Fin 4, (π ^ m.val) 0 = j := by revert π j; decide

lemma perm_zmod4_swap_parity_or_cross (π : Equiv.Perm (ZMod 4))
    (h1 : π ^ 4 = 1) (h2 : π ^ 2 ≠ 1) :
    ((π 0 = 1 ∧ π 2 = 3 ∧ π 1 = 2 ∧ π 3 = 0) ∨ (π 0 = 3 ∧ π 2 = 1 ∧ π 3 = 2 ∧ π 1 = 0)) ∨
    ((π 0 = 0 ∨ π 0 = 2) ↔ ¬(π 2 = 0 ∨ π 2 = 2)) := by revert π; decide

lemma perm_zmod4_reach_pair (π : Equiv.Perm (ZMod 4)) (h1 : π ^ 4 = 1) (h2 : π ^ 2 ≠ 1)
    (hnot : ¬((π 0 = 1 ∧ π 2 = 3 ∧ π 1 = 2 ∧ π 3 = 0) ∨ (π 0 = 3 ∧ π 2 = 1 ∧ π 3 = 2 ∧ π 1 = 0)))
    (a b : ZMod 4) (hab : a ≠ b) : ∃ k₁ m₁ k₂ m₂ : Fin 4,
      (π ^ m₂.val) ((π ^ m₁.val) ((0 : ZMod 4) + (k₁.val : ZMod 4)) + (k₂.val : ZMod 4)) = a ∧
      (π ^ m₂.val) ((π ^ m₁.val) ((1 : ZMod 4) + (k₁.val : ZMod 4)) + (k₂.val : ZMod 4)) = b := by
  revert π a b; decide

lemma perm_zmod4_even_of_swap (π : Equiv.Perm (ZMod 4))
    (hswap : (π 0 = 1 ∧ π 2 = 3 ∧ π 1 = 2 ∧ π 3 = 0) ∨ (π 0 = 3 ∧ π 2 = 1 ∧ π 3 = 2 ∧ π 1 = 0))
    (m : Fin 4) : ((π ^ m.val) 0 = 0 ∨ (π ^ m.val) 0 = 2) ↔ Even m.val := by revert π m; decide

lemma perm_zmod4_non_swap_branches (π : Equiv.Perm (ZMod 4)) (h1 : π ^ 4 = 1)
    (h2 : π ^ 2 ≠ 1) (hnot : ¬((π 0 = 1 ∧ π 2 = 3 ∧ π 1 = 2 ∧ π 3 = 0) ∨
      (π 0 = 3 ∧ π 2 = 1 ∧ π 3 = 2 ∧ π 1 = 0))) :
    ((π 0 = 2 ∧ π 2 = 1 ∧ π 1 = 3 ∧ π 3 = 0) ∨ (π 0 = 3 ∧ π 3 = 1 ∧ π 1 = 2 ∧ π 2 = 0)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∧ π 3 = 2 ∧ π 2 = 0) ∨ (π 0 = 2 ∧ π 2 = 3 ∧ π 3 = 1 ∧ π 1 = 0)) := by
  revert π; decide

/-- Induced permutation on `ZMod 4`-fibers of a fiber-preserving permutation `f` of
`ExtendedDihedralGroup p`. -/
def fiberPerm {p : ℕ} (f : Equiv.Perm (ExtendedDihedralGroup p))
    (hf : ∀ i j, (f ⟨i, j⟩).stepExp = (f ⟨0, j⟩).stepExp)
    (hfinv : ∀ i j, (f⁻¹ ⟨i, j⟩).stepExp = (f⁻¹ ⟨0, j⟩).stepExp) :
    Equiv.Perm (ZMod 4) where
  toFun j := (f ⟨0, j⟩).stepExp
  invFun j := (f⁻¹ ⟨0, j⟩).stepExp
  left_inv j := by
    dsimp only; rw [← hfinv (f ⟨0, j⟩).rotExp (f ⟨0, j⟩).stepExp]
    exact congrArg stepExp (Equiv.symm_apply_apply f ⟨0, j⟩)
  right_inv j := by
    dsimp only; rw [← hf (f⁻¹ ⟨0, j⟩).rotExp (f⁻¹ ⟨0, j⟩).stepExp]
    exact congrArg stepExp (Equiv.apply_symm_apply f ⟨0, j⟩)

/-- Piecewise permutation on `ExtendedDihedralGroup p` acting on fiber `j` by `w j` when `w j`
sends fiber `j` into fiber `π j` for a permutation `π` of `ZMod 4`. -/
noncomputable def piecewiseStepPerm {p : ℕ} [NeZero p]
    (w : ZMod 4 → Equiv.Perm (ExtendedDihedralGroup p)) (π : Equiv.Perm (ZMod 4))
    (hw : ∀ (j : ZMod 4) (g : ExtendedDihedralGroup p), g.stepExp = j → (w j g).stepExp = π j) :
    Equiv.Perm (ExtendedDihedralGroup p) :=
  Equiv.ofBijective (fun g : ExtendedDihedralGroup p ↦ w g.stepExp g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun g₁ g₂ heq ↦ by
      dsimp only at heq
      have hstep : g₁.stepExp = g₂.stepExp :=
        π.injective (by rw [← hw g₁.stepExp g₁ rfl, ← hw g₂.stepExp g₂ rfl, heq])
      exact (w g₂.stepExp).injective ((DFunLike.congr_fun (congrArg w hstep) g₁).symm.trans heq),
      rfl⟩)

@[simp] lemma piecewiseStepPerm_apply {p : ℕ} [NeZero p]
    (w : ZMod 4 → Equiv.Perm (ExtendedDihedralGroup p)) (π : Equiv.Perm (ZMod 4))
    (hw : ∀ (j : ZMod 4) (g : ExtendedDihedralGroup p), g.stepExp = j → (w j g).stepExp = π j)
    (g : ExtendedDihedralGroup p) :
    piecewiseStepPerm w π hw g = w g.stepExp g := rfl

/-- If `(blockHom p).range` lies in `Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S` and all
off-diagonal base-point adjacencies have uniform truth value, then any permutation `τ` preserving
diagonal adjacencies and distinct fibers is a Cayley digraph automorphism. -/
lemma mem_autSubgroup_of_offDiag_const {p : ℕ} [Fact p.Prime]
    {S : Set (ExtendedDihedralGroup p)}
    (hoff : ∀ a b a' b' : ZMod 4, a ≠ b → a' ≠ b' →
      ((⟨0, a⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨0, b⟩ ∈ S ↔
        (⟨0, a'⟩ : ExtendedDihedralGroup p)⁻¹ * ⟨0, b'⟩ ∈ S))
    (hblock : (blockHom p).range ≤ Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {τ : Equiv.Perm (ExtendedDihedralGroup p)}
    (hdiag : ∀ (j : ZMod 4) (i₁ i₂ : ZMod p),
      (Digraph.cayley (ExtendedDihedralGroup p) S).Adj (τ ⟨i₁, j⟩) (τ ⟨i₂, j⟩) ↔
        (Digraph.cayley (ExtendedDihedralGroup p) S).Adj ⟨i₁, j⟩ ⟨i₂, j⟩)
    (hstep : ∀ x y : ExtendedDihedralGroup p,
      x.stepExp ≠ y.stepExp → (τ x).stepExp ≠ (τ y).stepExp) :
    τ ∈ Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S := by
  let A := Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S
  have hdiff (a b : ZMod 4) (hab : a ≠ b) (i₁ i₂ : ZMod p) :
      (Digraph.cayley (ExtendedDihedralGroup p) S).Adj ⟨i₁, a⟩ ⟨i₂, b⟩ ↔
        (Digraph.cayley (ExtendedDihedralGroup p) S).Adj ⟨0, a⟩ ⟨0, b⟩ := by
    let σ := blockHom p
      (Multiplicative.ofAdd fun r : ZMod 4 ↦ if r = a then -i₁ else if r = b then -i₂ else 0)
    have hσA : σ ∈ A := hblock ⟨_, rfl⟩
    rw [← show σ ⟨i₁, a⟩ = ⟨0, a⟩ by ext <;> simp [σ],
      ← show σ ⟨i₂, b⟩ = ⟨0, b⟩ by ext <;> simp [σ, hab.symm]]
    exact (hσA ⟨i₁, a⟩ ⟨i₂, b⟩).symm
  intro ⟨x1, x2⟩ ⟨y1, y2⟩
  by_cases hxy : x2 = y2
  · subst hxy; exact hdiag x2 x1 y1
  · have htxy := hstep ⟨x1, x2⟩ ⟨y1, y2⟩ hxy
    rw [show τ ⟨x1, x2⟩ = ⟨(τ ⟨x1, x2⟩).rotExp, (τ ⟨x1, x2⟩).stepExp⟩ from rfl,
      show τ ⟨y1, y2⟩ = ⟨(τ ⟨y1, y2⟩).rotExp, (τ ⟨y1, y2⟩).stepExp⟩ from rfl,
      hdiff _ _ htxy, hdiff _ _ hxy]; exact hoff _ _ _ _ htxy hxy

private def mulEquivSubgroupMap {G H : Type*} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    K ≃* K.map e.toMonoidHom where
  toFun x := ⟨e x.1, Subgroup.mem_map_of_mem _ x.2⟩
  invFun y := ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.1 x₂.1)

lemma forward_conj_inv_of_backward {G : Type*} [Group G] {y x : G}
    (h : y⁻¹ * x * y = x⁻¹) : y * x * y⁻¹ = x⁻¹ := by
  have h1 : x = y * x⁻¹ * y⁻¹ := by calc x = y * (y⁻¹ * x * y) * y⁻¹ := by simp [mul_assoc]
    _ = y * x⁻¹ * y⁻¹ := by rw [h]
  calc y * x * y⁻¹ = (y * x⁻¹ * y⁻¹)⁻¹ := by simp [mul_assoc]
    _ = x⁻¹ := congrArg Inv.inv h1.symm

/-- Once `f_iso⁻¹ * Equiv.mulLeft (a p) * f_iso` is conjugated into
`Subgroup.zpowers (Equiv.mulLeft (a p))` inside
`Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S`,
a further conjugation inside `Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S` maps the full
regular subgroup `(Group.leftMulSubgroup (ExtendedDihedralGroup p)).map (MulAut.conj f_iso⁻¹)` onto
`Group.leftMulSubgroup (ExtendedDihedralGroup p)`. -/
lemma exists_conj_leftMulSubgroup_of_conj_zpowers_a {p : ℕ} (hp : p.Prime) (hp2_ne : p ≠ 2)
    {S : Set (ExtendedDihedralGroup p)} {f_iso : Equiv.Perm (ExtendedDihedralGroup p)}
    (hle : (Group.leftMulSubgroup (ExtendedDihedralGroup p)).map (MulAut.conj f_iso⁻¹).toMonoidHom ≤
      Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)
    {ψ₁ : Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S}
    (hconj_x : ψ₁.1 * (f_iso⁻¹ * Equiv.mulLeft (a p) * f_iso) * ψ₁.1⁻¹ ∈
      Subgroup.zpowers (Equiv.mulLeft (a p))) :
    ∃ ψ : Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S,
      (((Group.leftMulSubgroup (ExtendedDihedralGroup p)).map
        (MulAut.conj f_iso⁻¹).toMonoidHom).subgroupOf
        (Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S)).map
        (MulAut.conj ψ).toMonoidHom =
        (Group.leftMulSubgroup (ExtendedDihedralGroup p)).subgroupOf
          (Digraph.cayleyAutSubgroup (ExtendedDihedralGroup p) S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let G := ExtendedDihedralGroup p; let A := Digraph.cayleyAutSubgroup G S
  let R₁ := Group.leftMulSubgroup G; let R₂ := R₁.map (MulAut.conj f_iso⁻¹).toMonoidHom
  have hR₁A : R₁ ≤ A := Group.leftMulSubgroup_le_cayleyAutSubgroup G S
  let x₁ : Equiv.Perm G := Equiv.mulLeft (a p); let y₁ : Equiv.Perm G := Equiv.mulLeft (b p)
  have hx₁R₁ : x₁ ∈ R₁ := ⟨a p, rfl⟩; have hy₁R₁ : y₁ ∈ R₁ := ⟨b p, rfl⟩
  have hx₁A : x₁ ∈ A := hR₁A hx₁R₁; have hy₁A : y₁ ∈ A := hR₁A hy₁R₁
  have hx₁_ord : orderOf x₁ = p := by
    change orderOf (Group.mulLeftPermHom G (a p)) = p
    rw [orderOf_injective _ (Group.mulLeftPermHom_injective G), orderOf_a]
  have hy₁_ord : orderOf y₁ = 4 := by
    change orderOf (Group.mulLeftPermHom G (b p)) = 4
    rw [orderOf_injective _ (Group.mulLeftPermHom_injective G), orderOf_b]
  have hconj₁ : y₁⁻¹ * x₁ * y₁ = x₁⁻¹ := by
    have hab_c : (b p)⁻¹ * a p * b p = (a p)⁻¹ := b_inv_mul_a_mul_b p
    change (Group.mulLeftPermHom G (b p))⁻¹ * Group.mulLeftPermHom G (a p) *
      Group.mulLeftPermHom G (b p) = (Group.mulLeftPermHom G (a p))⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, hab_c, map_inv]
  let τ : Equiv.Perm G := ψ₁.1 * f_iso⁻¹
  let x₃ : Equiv.Perm G := MulAut.conj τ x₁; let y₃ : Equiv.Perm G := MulAut.conj τ y₁
  have hx₃_eq : x₃ = ψ₁.1 * (f_iso⁻¹ * x₁ * f_iso) * ψ₁.1⁻¹ := by
    simp [x₃, τ, MulAut.conj_apply, mul_assoc]
  have hy₃_eq : y₃ = ψ₁.1 * (f_iso⁻¹ * y₁ * f_iso) * ψ₁.1⁻¹ := by
    simp [y₃, τ, MulAut.conj_apply, mul_assoc]
  have hx₃A : x₃ ∈ A := hx₃_eq ▸ A.mul_mem (A.mul_mem ψ₁.2 (hle ⟨x₁, hx₁R₁, rfl⟩)) (A.inv_mem ψ₁.2)
  have hy₃A : y₃ ∈ A := hy₃_eq ▸ A.mul_mem (A.mul_mem ψ₁.2 (hle ⟨y₁, hy₁R₁, rfl⟩)) (A.inv_mem ψ₁.2)
  have hx₃_ord : orderOf x₃ = p := by dsimp only [x₃]; rw [MulEquiv.orderOf_eq, hx₁_ord]
  have hy₃_ord : orderOf y₃ = 4 := by dsimp only [y₃]; rw [MulEquiv.orderOf_eq, hy₁_ord]
  have hconj₃ : y₃⁻¹ * x₃ * y₃ = x₃⁻¹ := by
    dsimp only [x₃, y₃]; rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, hconj₁]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx₃_eq ▸ hconj_x)
  have hp_x₁ : (x₁ ^ (p : ℤ)) = 1 := by rw [← hx₁_ord, zpow_natCast, pow_orderOf_eq_one]
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
    have h1 : x₃ = 1 := by
      rw [← hk, zpow_mul]
      change ((Equiv.mulLeft (a p)) ^ (p : ℤ)) ^ q = 1; rw [hp_x₁, one_zpow]
    rw [h1, orderOf_one] at hx₃_ord; exact hp.ne_one hx₃_ord.symm
  have hconj₃_x₁ : y₃⁻¹ * x₁ * y₃ = x₁⁻¹ := by
    let m : ℕ := ((k : ZMod p)⁻¹).val
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m : ℤ) * k - 1) p).mp (by
      push_cast; rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk_ne, sub_self])
    have hx₁_pow : x₃ ^ m = x₁ := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k (m : ℤ),
        show (m : ℤ) * k = 1 + (p : ℤ) * q by omega, zpow_add, zpow_one, zpow_mul]
      change x₁ * (x₁ ^ (p : ℤ)) ^ q = x₁; rw [hp_x₁, one_zpow, mul_one]
    calc y₃⁻¹ * x₁ * y₃ = (y₃⁻¹ * x₃ * y₃) ^ m := by
          rw [← hx₁_pow]; change MulAut.conj y₃⁻¹ (x₃ ^ m) = (MulAut.conj y₃⁻¹ x₃) ^ m
          exact map_pow _ _ _
      _ = x₁⁻¹ := by rw [hconj₃, inv_pow, hx₁_pow]
  let N₁ : Subgroup A :=
    { carrier := {g : A | MulAut.conj g.1 x₁ = x₁ ∨ MulAut.conj g.1 x₁ = x₁⁻¹}
      one_mem' := .inl (by simp)
      mul_mem' := fun {a b} ha hb ↦ by
        change MulAut.conj (a.1 * b.1) x₁ = x₁ ∨ MulAut.conj (a.1 * b.1) x₁ = x₁⁻¹
        rw [map_mul, MulAut.mul_apply]; rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact .inl (by rw [hb, ha])
        · exact .inr (by rw [hb, map_inv, ha])
        · exact .inr (by rw [hb, ha])
        · exact .inl (by rw [hb, map_inv, ha, inv_inv])
      inv_mem' := fun {a} ha ↦ by
        change MulAut.conj a.1⁻¹ x₁ = x₁ ∨ MulAut.conj a.1⁻¹ x₁ = x₁⁻¹
        rw [map_inv]; rcases ha with ha | ha
        · exact .inl ((MulAut.conj a.1).symm_apply_eq.mpr ha.symm)
        · exact .inr ((MulAut.conj a.1).symm_apply_eq.mpr (by rw [map_inv, ha, inv_inv])) }
  let u₁ : N₁ := ⟨⟨y₁, hy₁A⟩, .inr (forward_conj_inv_of_backward hconj₁)⟩
  let u₂ : N₁ := ⟨⟨y₃, hy₃A⟩, .inr (forward_conj_inv_of_backward hconj₃_x₁)⟩
  let valHom : N₁ →* Equiv.Perm G := A.subtype.comp N₁.subtype
  have hu₁_ord : orderOf u₁ = 4 :=
    (orderOf_injective valHom (Subtype.val_injective.comp Subtype.val_injective) u₁).symm.trans
      (by change orderOf y₁ = 4; exact hy₁_ord)
  have hu₂_ord : orderOf u₂ = 4 :=
    (orderOf_injective valHom (Subtype.val_injective.comp Subtype.val_injective) u₂).symm.trans
      (by change orderOf y₃ = 4; exact hy₃_ord)
  obtain ⟨W, hW₁⟩ :=
    (IsPGroup.of_card (G := Subgroup.zpowers u₁) (p := 2) (n := 2)
      (by rw [Nat.card_zpowers, hu₁_ord]; rfl)).exists_le_sylow
  obtain ⟨W₂, hW₂⟩ :=
    (IsPGroup.of_card (G := Subgroup.zpowers u₂) (p := 2) (n := 2)
      (by rw [Nat.card_zpowers, hu₂_ord]; rfl)).exists_le_sylow
  have : Finite (Sylow 2 N₁) :=
    Finite.of_injective (fun Q : Sylow 2 N₁ ↦ (Q : Set N₁)) SetLike.coe_injective
  obtain ⟨w₀, hw₀⟩ := MulAction.exists_smul_eq N₁ W₂ W
  let u₂' : N₁ := w₀ * u₂ * w₀⁻¹
  have hu₂'W : u₂' ∈ W := by rw [← hw₀]; exact ⟨u₂, hW₂ (Subgroup.mem_zpowers u₂), rfl⟩
  have hN₁_step (g : N₁) (i : ZMod p) (j : ZMod 4) :
      (g.1.1 ⟨i, j⟩).stepExp = (g.1.1 ⟨0, j⟩).stepExp := by
    have hi : (⟨i, j⟩ : G) = (x₁ ^ i.val) ⟨0, j⟩ := by
      dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_nsmul]
      ext
      · change i = 0 + i.val • (1 : ZMod p); simp
      · rfl
    have hconj_pow : g.1.1 * x₁ ^ i.val = (MulAut.conj g.1.1 x₁) ^ i.val * g.1.1 := by
      have hp1 : MulAut.conj g.1.1 (x₁ ^ i.val) = (MulAut.conj g.1.1 x₁) ^ i.val := map_pow _ _ _
      calc g.1.1 * x₁ ^ i.val = MulAut.conj g.1.1 (x₁ ^ i.val) * g.1.1 := by
            simp [MulAut.conj_apply, mul_assoc]
        _ = (MulAut.conj g.1.1 x₁) ^ i.val * g.1.1 := by rw [hp1]
    rw [hi, ← Equiv.Perm.mul_apply, hconj_pow, Equiv.Perm.mul_apply]
    rcases g.2 with hc | hc
    · rw [hc]; dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_nsmul]; rfl
    · rw [hc]; dsimp only [x₁]
      rw [mulLeft_a_eq_blockHom, ← map_inv, ← ofAdd_neg, blockHom_nsmul]; rfl
  let qHom : N₁ →* Equiv.Perm (ZMod 4) :=
    { toFun := fun g ↦ fiberPerm g.1.1 (hN₁_step g) (hN₁_step g⁻¹)
      map_one' := by ext j; rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext j; dsimp [fiberPerm]
        exact hN₁_step g₁ (g₂.1.1 ⟨0, j⟩).rotExp (g₂.1.1 ⟨0, j⟩).stepExp }
  have hW_pow4 (w : N₁) (hw : w ∈ W) : (qHom w) ^ 4 = 1 := by
    apply perm_zmod4_pow_four_of_pow_eight
    obtain ⟨k₂, hr⟩ := IsPGroup.iff_orderOf.mp W.isPGroup ⟨w, hw⟩
    have hord_w : orderOf w = 2 ^ k₂ :=
      (orderOf_injective (W : Subgroup N₁).subtype Subtype.val_injective ⟨w, hw⟩).trans hr
    have hdvd24 : orderOf (qHom w) ∣ 24 := by
      have h := orderOf_dvd_natCard (qHom w); rwa [Nat.card_perm, Nat.card_zmod] at h
    have hdvd8 : orderOf (qHom w) ∣ 8 := by
      have hdvd := orderOf_map_dvd qHom w; rw [hord_w] at hdvd
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rw [ht] at hdvd24 ⊢
      have ht_le3 : t ≤ 3 := by
        by_contra hgt
        have h4 : 4 ≤ t := Nat.succ_le_of_lt (Nat.not_le.mp hgt)
        have h16 : 2 ^ 4 ∣ 24 := (Nat.pow_dvd_pow 2 h4).trans hdvd24
        revert h16; decide
      exact Nat.pow_dvd_pow 2 ht_le3
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd8
  have hq₁ : qHom u₁ = Equiv.addRight (1 : ZMod 4) := by
    ext j; simp [qHom, fiberPerm, u₁, y₁, b_def, add_comm]
  have hq₂'_four : (qHom u₂') ^ 4 = 1 := hW_pow4 u₂' hu₂'W
  have hq₂'_two : (qHom u₂') ^ 2 ≠ 1 := fun h2 ↦ by
    have hq_eq : qHom u₂' = MulAut.conj (qHom w₀) (qHom u₂) := by
      dsimp only [u₂']; rw [map_mul, map_mul, map_inv]; rfl
    have hq₂_two : (qHom u₂) ^ 2 = 1 := by
      apply (MulAut.conj (qHom w₀)).injective; rw [map_pow, ← hq_eq, h2, map_one]
    have hy₃_surj (j : ZMod 4) : ∃ m : Fin 4, ((qHom u₂) ^ m.val) 0 = j := by
      let g : ExtendedDihedralGroup p := (τ⁻¹ ⟨0, j⟩) * (τ⁻¹ ⟨0, 0⟩)⁻¹
      have hrg : Equiv.mulLeft g (τ⁻¹ ⟨0, 0⟩) = τ⁻¹ ⟨0, j⟩ := inv_mul_cancel_right _ _
      have hrg' : MulAut.conj τ (Equiv.mulLeft g) ⟨0, 0⟩ = ⟨0, j⟩ := by
        simpa [MulAut.conj_apply] using congrArg τ hrg
      have hg_decomp : g = a p ^ g.rotExp.val * b p ^ g.stepExp.val := by
        rw [a_pow p g.rotExp.val, b_pow p g.stepExp.val]; ext <;> simp
      have hmul : MulAut.conj τ (Equiv.mulLeft g) = x₃ ^ g.rotExp.val * y₃ ^ g.stepExp.val := by
        have h1 : Equiv.mulLeft g = x₁ ^ g.rotExp.val * y₁ ^ g.stepExp.val := by
          change Group.mulLeftPermHom G g =
            (Group.mulLeftPermHom G (a p)) ^ g.rotExp.val *
            (Group.mulLeftPermHom G (b p)) ^ g.stepExp.val
          conv_lhs => rw [hg_decomp]
          rw [map_mul, map_pow, map_pow]
        rw [h1, map_mul, map_pow, map_pow]
      have hstep := congrArg stepExp hrg'
      rw [hmul, Equiv.Perm.mul_apply, ← hk, mulLeft_a_eq_blockHom, blockHom_zsmul,
        blockHom_nsmul, blockHom_apply] at hstep
      have hpow (m : ℕ) (r₀ : ZMod 4) : ((y₃ ^ m) ⟨0, r₀⟩).stepExp = ((qHom u₂) ^ m) r₀ := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          rcases h : (y₃ ^ m) ⟨0, r₀⟩ with ⟨r1, s1⟩
          rw [h] at ih; dsimp only at ih
          rw [ih, hN₁_step u₂]; rfl
      rw [hpow g.stepExp.val 0] at hstep
      exact ⟨⟨g.stepExp.val, g.stepExp.val_lt⟩, hstep⟩
    rcases zmod4_cases (qHom u₂ 0) with hq0 | hq0 | hq0 | hq0
    · obtain ⟨m, hm⟩ := hy₃_surj 1
      fin_cases m <;>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one,
          show (qHom u₂) ^ 3 = (qHom u₂) ^ 2 * qHom u₂ from rfl,
          Equiv.Perm.mul_apply, hq₂_two, hq0] at hm <;>
        exact absurd (congrArg ZMod.val hm) (by decide)
    · obtain ⟨m, hm⟩ := hy₃_surj 2
      fin_cases m <;>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one,
          show (qHom u₂) ^ 3 = (qHom u₂) ^ 2 * qHom u₂ from rfl,
          Equiv.Perm.mul_apply, hq₂_two, hq0] at hm <;>
        exact absurd (congrArg ZMod.val hm) (by decide)
    · obtain ⟨m, hm⟩ := hy₃_surj 1
      fin_cases m <;>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one,
          show (qHom u₂) ^ 3 = (qHom u₂) ^ 2 * qHom u₂ from rfl,
          Equiv.Perm.mul_apply, hq₂_two, hq0] at hm <;>
        exact absurd (congrArg ZMod.val hm) (by decide)
    · obtain ⟨m, hm⟩ := hy₃_surj 1
      fin_cases m <;>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, pow_one,
          show (qHom u₂) ^ 3 = (qHom u₂) ^ 2 * qHom u₂ from rfl,
          Equiv.Perm.mul_apply, hq₂_two, hq0] at hm <;>
        exact absurd (congrArg ZMod.val hm) (by decide)
  have h12 : (Equiv.addRight (1 : ZMod 4) * qHom u₂') ^ 4 = 1 := by
    rw [← hq₁, ← map_mul]; exact hW_pow4 _ (W.mul_mem (hW₁ (Subgroup.mem_zpowers u₁)) hu₂'W)
  let u₂'' : N₁ := if qHom u₂' = qHom u₁ then u₂' else u₂'⁻¹
  have hu₂''W : u₂'' ∈ W := by
    dsimp only [u₂'']; split_ifs
    · exact hu₂'W
    · exact W.inv_mem hu₂'W
  have hq_eq : qHom u₂'' = qHom u₁ := by
    dsimp only [u₂'']; split_ifs with h
    · exact h
    · rw [hq₁] at h ⊢
      rcases perm_zmod4_addRight_one_eq_or_eq_inv (qHom u₂') hq₂'_four hq₂'_two h12 with h1 | h2
      · exact absurd h1 h
      · rw [map_inv, h2, inv_inv]
  have hx₁_ne_inv : x₁ ≠ x₁⁻¹ := fun h ↦ by
    have hdvd : p ∣ 2 := hx₁_ord ▸ orderOf_dvd_of_pow_eq_one
      (by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel x₁)
    have := hp.one_lt; have := Nat.le_of_dvd (by decide) hdvd; omega
  have hu₂''_inv_x₁ : MulAut.conj u₂''.1.1 x₁ = x₁⁻¹ := by
    rcases u₂''.2 with hc | hc
    · exfalso
      have hcomm : MulAut.conj u₂'.1.1 x₁ = x₁ := by
        dsimp only [u₂''] at hc; split_ifs at hc
        · exact hc
        · rw [Subgroup.coe_inv, Subgroup.coe_inv, map_inv] at hc
          exact ((MulAut.conj u₂'.1.1).symm_apply_eq.mp hc).symm
      have hcomm_y₃ : MulAut.conj y₃ x₁ = x₁ := by
        have hw_step1 : MulAut.conj y₃ (MulAut.conj w₀.1.1⁻¹ x₁) = MulAut.conj w₀.1.1⁻¹ x₁ := by
          have hc1 : MulAut.conj w₀.1.1 (MulAut.conj y₃ (MulAut.conj w₀.1.1⁻¹ x₁)) = x₁ := by
            simpa only [u₂', Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
              MulAut.mul_apply] using hcomm
          have hc2 : MulAut.conj w₀.1.1 (MulAut.conj w₀.1.1⁻¹ x₁) = x₁ := by
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          exact (MulAut.conj w₀.1.1).injective (hc1.trans hc2.symm)
        rcases w₀⁻¹.2 with h | h
        · rw [Subgroup.coe_inv, Subgroup.coe_inv] at h; rwa [h] at hw_step1
        · exfalso; rw [Subgroup.coe_inv, Subgroup.coe_inv] at h; rw [h, map_inv] at hw_step1
          exact hx₁_ne_inv ((inv_injective hw_step1).symm.trans
            (forward_conj_inv_of_backward hconj₃_x₁))
      exact hx₁_ne_inv (hcomm_y₃.symm.trans (forward_conj_inv_of_backward hconj₃_x₁))
    · exact hc
  let k_el : N₁ := u₁⁻¹ * u₂''
  have hk_W : k_el ∈ W := W.mul_mem (W.inv_mem (hW₁ (Subgroup.mem_zpowers u₁))) hu₂''W
  have hk_ker : qHom k_el = 1 := by simp [k_el, map_mul, map_inv, hq_eq]
  have hk_comm : MulAut.conj k_el.1.1 x₁ = x₁ := by
    have hu₁_inv : MulAut.conj u₁⁻¹.1.1 x₁ = x₁⁻¹ :=
      u₁⁻¹.2.resolve_left fun h ↦ hx₁_ne_inv (by
        rw [Subgroup.coe_inv, Subgroup.coe_inv, map_inv] at h
        exact ((MulAut.conj u₁.1.1).symm_apply_eq.mp h).trans (forward_conj_inv_of_backward hconj₁))
    change MulAut.conj (u₁⁻¹.1.1 * u₂''.1.1) x₁ = x₁
    rw [map_mul, MulAut.mul_apply, hu₂''_inv_x₁, map_inv, hu₁_inv, inv_inv]
  have hk_block : k_el.1.1 ∈ (blockHom p).range := by
    refine ⟨Multiplicative.ofAdd fun j ↦ (k_el.1.1 ⟨0, j⟩).rotExp, ?_⟩
    ext ⟨i, j⟩
    · have hi : (⟨i, j⟩ : G) = (x₁ ^ i.val) ⟨0, j⟩ := by
        dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_nsmul]
        ext
        · change i = 0 + i.val • (1 : ZMod p); simp
        · rfl
      have hkx : k_el.1.1 * x₁ ^ i.val = x₁ ^ i.val * k_el.1.1 := by
        have hp1 : MulAut.conj k_el.1.1 (x₁ ^ i.val) = x₁ ^ i.val := by rw [map_pow, hk_comm]
        calc k_el.1.1 * x₁ ^ i.val = MulAut.conj k_el.1.1 (x₁ ^ i.val) * k_el.1.1 := by
              simp [MulAut.conj_apply, mul_assoc]
          _ = x₁ ^ i.val * k_el.1.1 := by rw [hp1]
      conv_rhs => rw [hi, ← Equiv.Perm.mul_apply, hkx, Equiv.Perm.mul_apply]
      dsimp only [x₁]; rw [mulLeft_a_eq_blockHom, blockHom_nsmul]
      simp only [blockHom_apply]
      have hival : (i.val • fun _ : ZMod 4 ↦ (1 : ZMod p)) (k_el.1.1 ⟨0, j⟩).stepExp = i := by
        simp
      rw [hival]
      exact add_comm _ _
    · change j = (k_el.1.1 ⟨i, j⟩).stepExp
      rw [hN₁_step k_el]; exact (DFunLike.congr_fun hk_ker j).symm
  have hk_one : k_el = 1 := by
    obtain ⟨c, hc⟩ := hk_block
    have hk_pow_p : k_el ^ p = 1 := by
      apply Subtype.ext; apply Subtype.ext
      simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hc, ← map_pow, ← map_one (blockHom p)]
      congr 1; apply Multiplicative.toAdd.injective; ext j; simp
    obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.mp W.isPGroup ⟨k_el, hk_W⟩
    have hord_k : orderOf k_el = 2 ^ r :=
      (orderOf_injective (W : Subgroup N₁).subtype Subtype.val_injective ⟨k_el, hk_W⟩).trans hr
    have hcop : Nat.Coprime p (2 ^ r) :=
      (hp.coprime_iff_not_dvd.mpr fun h2p ↦ hp2_ne
        (Nat.le_antisymm (Nat.le_of_dvd (by decide) h2p) hp.two_le)).pow_right r
    exact orderOf_eq_one_iff.mp (hord_k.trans
      (Nat.Coprime.eq_one_of_dvd hcop.symm (hord_k ▸ orderOf_dvd_of_pow_eq_one hk_pow_p)))
  have hu₂''_eq_u₁ : u₂'' = u₁ := by
    have h1 : u₁ * k_el = u₂'' := by simp [k_el]
    rw [hk_one, mul_one] at h1; exact h1.symm
  let ψ : A := w₀.1 * ψ₁; refine ⟨ψ, ?_⟩
  have hle_R₁ : (R₂.subgroupOf A).map (MulAut.conj ψ).toMonoidHom ≤ R₁.subgroupOf A := by
    rintro _ ⟨⟨f, hfA⟩, ⟨_, ⟨(g : ExtendedDihedralGroup p), rfl⟩, hgf⟩, rfl⟩
    have hg_decomp : g = a p ^ g.rotExp.val * b p ^ g.stepExp.val := by
      rw [a_pow p g.rotExp.val, b_pow p g.stepExp.val]; ext <;> simp
    have hf_eq : f = (f_iso⁻¹ * x₁ * f_iso) ^ g.rotExp.val *
        (f_iso⁻¹ * y₁ * f_iso) ^ g.stepExp.val := by
      have hmul_g : Equiv.mulLeft g = x₁ ^ g.rotExp.val * y₁ ^ g.stepExp.val := by
        change Group.mulLeftPermHom G g =
          (Group.mulLeftPermHom G (a p)) ^ g.rotExp.val *
          (Group.mulLeftPermHom G (b p)) ^ g.stepExp.val
        conv_lhs => rw [hg_decomp]
        rw [map_mul, map_pow, map_pow]
      change MulAut.conj f_iso⁻¹ (Equiv.mulLeft g) = f at hgf
      rw [← hgf, hmul_g, map_mul, map_pow, map_pow]; rfl
    have hx : w₀.1.1 * x₃ * w₀.1.1⁻¹ = ψ.1 * (f_iso⁻¹ * x₁ * f_iso) * ψ.1⁻¹ := by
      simp [ψ, x₃, τ, MulAut.conj_apply, mul_assoc]
    have hy : w₀.1.1 * y₃ * w₀.1.1⁻¹ = ψ.1 * (f_iso⁻¹ * y₁ * f_iso) * ψ.1⁻¹ := by
      simp [ψ, y₃, τ, MulAut.conj_apply, mul_assoc]
    have hconj_f : ψ.1 * f * ψ.1⁻¹ =
        (w₀.1.1 * x₃ * w₀.1.1⁻¹) ^ g.rotExp.val * (w₀.1.1 * y₃ * w₀.1.1⁻¹) ^ g.stepExp.val := by
      rw [hf_eq]
      have hm1 : ψ.1 * ((f_iso⁻¹ * x₁ * f_iso) ^ g.rotExp.val *
          (f_iso⁻¹ * y₁ * f_iso) ^ g.stepExp.val) * ψ.1⁻¹ =
          (MulAut.conj ψ.1 (f_iso⁻¹ * x₁ * f_iso)) ^ g.rotExp.val *
          (MulAut.conj ψ.1 (f_iso⁻¹ * y₁ * f_iso)) ^ g.stepExp.val := by
        change MulAut.conj ψ.1 (_ * _) = _; rw [map_mul, map_pow, map_pow]
      rw [hm1]; change (ψ.1 * (f_iso⁻¹ * x₁ * f_iso) * ψ.1⁻¹) ^ _ *
        (ψ.1 * (f_iso⁻¹ * y₁ * f_iso) * ψ.1⁻¹) ^ _ = _; rw [← hx, ← hy]
    have hy_conj : w₀.1.1 * y₃ * w₀.1.1⁻¹ ∈ R₁ := by
      have h := congrArg (fun z : N₁ ↦ z.1.1) hu₂''_eq_u₁; dsimp only [u₂''] at h; split_ifs at h
      · change w₀.1.1 * y₃ * w₀.1.1⁻¹ = y₁ at h; rw [h]; exact hy₁R₁
      · change (w₀.1.1 * y₃ * w₀.1.1⁻¹)⁻¹ = y₁ at h
        rw [show w₀.1.1 * y₃ * w₀.1.1⁻¹ = y₁⁻¹ by rw [← h, inv_inv]]; exact R₁.inv_mem hy₁R₁
    have hx_conj : w₀.1.1 * x₃ * w₀.1.1⁻¹ ∈ R₁ := by
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx₃_eq ▸ hconj_x)
      change MulAut.conj w₀.1.1 x₃ ∈ R₁; rw [← hz, map_zpow]
      have hw_x₁ : MulAut.conj w₀.1.1 x₁ ∈ Subgroup.zpowers x₁ := by
        rcases w₀.2 with h | h
        · rw [h]; exact Subgroup.mem_zpowers x₁
        · rw [h]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x₁)
      exact (Subgroup.zpowers_le.mpr hx₁R₁) (Subgroup.zpow_mem _ hw_x₁ z)
    change ψ.1 * f * ψ.1⁻¹ ∈ R₁; rw [hconj_f]
    exact R₁.mul_mem (R₁.pow_mem hx_conj _) (R₁.pow_mem hy_conj _)
  apply Subgroup.eq_of_le_of_card_ge hle_R₁
  rw [Nat.card_congr (mulEquivSubgroupMap (MulAut.conj ψ) (R₂.subgroupOf A)).toEquiv.symm,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR₁A).toEquiv,
    Nat.card_congr (mulEquivSubgroupMap (MulAut.conj f_iso⁻¹) R₁).toEquiv.symm]

end ExtendedDihedralGroup
