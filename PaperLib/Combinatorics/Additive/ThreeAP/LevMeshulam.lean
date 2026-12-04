module

public import PaperLib.Combinatorics.Additive.Bohr
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Lev's and Meshulam's Bounds on Three-Term Arithmetic Progressions

This module formalizes the canonical invariant-factor rank of a finite abelian group, Lev's (2004)
Fourier-analytic upper bound for `3`-AP-free subsets in arbitrary finite abelian groups, and
Meshulam's (1995) and Lev's (2012) specializations to `(ℤ / pℤ)^n` and `(ℤ / 4ℤ)^n`.

## Main definitions

* `PaperLib.AddCommGroup.abelianRank`: the canonical invariant-factor rank of a finite abelian
  group `H`, defined as the maximum over prime factors `p` of `#H` of the `p`-rank
  `v_p(#{h ∈ H | p • h = 0})`.

## Main results

* `PaperLib.AddCommGroup.abelianRank_def`, `PaperLib.AddCommGroup.abelianRank_eq_sup_card`,
  `PaperLib.AddCommGroup.abelianRank_congr`, `PaperLib.AddCommGroup.abelianRank_le_of_injective`,
  `PaperLib.AddCommGroup.two_pow_abelianRank_le_natCard`,
  `PaperLib.AddCommGroup.two_pow_abelianRank_le_card`,
  `PaperLib.AddCommGroup.abelianRank_zmod_pi`,
  `PaperLib.AddCommGroup.exists_equiv_pi_zmod_invariantFactors`,
  `PaperLib.AddCommGroup.abelianRank_eq_of_equiv_pi_zmod`,
  `PaperLib.AddCommGroup.abelianRank_eq_zero_iff`,
  `PaperLib.AddCommGroup.abelianRank_le_add_one_of_quotient_cyclic`: structure theory and
  cyclic-quotient rank inequality.
* `PaperLib.AddCommGroup.card_lt_two_mul_card_div_abelianRank_twoSMul`: Lev's (2004) bound
  `#S < 2 * #G / abelianRank ↥(2 • (⊤ : AddSubgroup G))` for `3`-AP-free `S ⊆ G`.
* `PaperLib.ZMod.card_lt_two_mul_pow_div_dim`: Meshulam's (1995) bound `#S < 2 * p ^ n / n`
  for odd primes `p ≥ 3`.
* `PaperLib.ZMod.card_lt_two_mul_four_pow_div_dim`: Lev's (2012) bound `#S < 2 * 4 ^ n / n`
  in `(ℤ / 4ℤ)^n`.
* `PaperLib.AddCommGroup.abelianRank_fin_two_zmod_three`,
  `PaperLib.ZMod.threeAPFree_finTwo_unitSquare`,
  `PaperLib.ZMod.two_smul_top_fin_zmod_two`,
  `PaperLib.ZMod.not_card_lt_two_mul_card_div_abelianRank_twoSMul_zmod_two`: non-vacuity and
  sharpness witnesses.

## References

* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A **71** (1995), 168–172.
* V. F. Lev, *Progression-free sets in finite abelian groups*, J. Number Theory **104** (2004),
  162–169.
* V. F. Lev, *Progression-free sets in `ℤ_4^n`*, Electron. J. Combin. **19** (2012), #P10.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace PaperLib.AddCommGroup

/-! ### 1. Canonical Invariant-Factor Rank and Structure Theory -/

section AbelianRank

private def pTorsion (H : Type*) [AddCommGroup H] (p : ℕ) : AddSubgroup H :=
  (nsmulAddMonoidHom (α := H) p).ker

private lemma natCard_pTorsion_dvd (H : Type*) [AddCommGroup H] (p : ℕ) :
    Nat.card {h : H // p • h = 0} ∣ Nat.card H :=
  AddSubgroup.card_addSubgroup_dvd_card (pTorsion H p)

private lemma padicValNat_le_of_dvd {p a b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb]
  exact (pow_multiplicity_dvd p a).trans hab

/-- The canonical invariant-factor rank of a finite abelian group `H`, defined as the maximum
over prime factors `p` of `#H` of the `p`-rank `v_p(#{h ∈ H | p • h = 0})`. -/
noncomputable def abelianRank (H : Type*) [AddCommGroup H] : ℕ :=
  ((Nat.card H).primeFactors).sup fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0})

/-- Definitional unfolding of `PaperLib.AddCommGroup.abelianRank`. -/
theorem abelianRank_def (H : Type*) [AddCommGroup H] :
    abelianRank H =
      ((Nat.card H).primeFactors).sup fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0}) := by
  rw [abelianRank]

/-- Formulation of `PaperLib.AddCommGroup.abelianRank` using `Fintype.card` when `[Fintype H]` is
available. -/
theorem abelianRank_eq_sup_card (H : Type*) [AddCommGroup H] [Fintype H] :
    abelianRank H = ((Fintype.card H).primeFactors).sup
      fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0}) := by
  rw [abelianRank_def, Nat.card_eq_fintype_card]

/-- Invariant-factor rank is invariant under additive group isomorphisms. -/
theorem abelianRank_congr {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (e : H₁ ≃+ H₂) : abelianRank H₁ = abelianRank H₂ := by
  have hcard : Nat.card H₁ = Nat.card H₂ := Nat.card_congr e.toEquiv
  have htor : ∀ p : ℕ, Nat.card {h : H₁ // p • h = 0} = Nat.card {h : H₂ // p • h = 0} :=
    fun p ↦ Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun h ↦ by
      simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul,
        map_eq_zero_iff e e.injective])
  simp_rw [abelianRank_def, hcard, htor]

/-- Invariant-factor rank is monotone under injective additive group homomorphisms. -/
theorem abelianRank_le_of_injective {H₁ H₂ : Type*} [AddCommGroup H₁]
    [AddCommGroup H₂] [Finite H₂] (f : H₁ →+ H₂) (hf : Function.Injective f) :
    abelianRank H₁ ≤ abelianRank H₂ := by
  rw [abelianRank_def, abelianRank_def]; refine Finset.sup_le fun p hp ↦ ?_
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpMem : p ∈ (Nat.card H₂).primeFactors :=
    Nat.primeFactors_mono (AddSubgroup.card_dvd_of_injective f hf) Nat.card_pos.ne' hp
  let g : pTorsion H₁ p →+ pTorsion H₂ p :=
    { toFun := fun x ↦ ⟨f x.1, by
        change p • f x.1 = 0; have hx : p • x.1 = 0 := x.2; rw [← map_nsmul, hx, map_zero]⟩
      map_zero' := Subtype.ext f.map_zero, map_add' := fun x y ↦ Subtype.ext (f.map_add x.1 y.1) }
  have hdvdTor : Nat.card {h : H₁ // p • h = 0} ∣ Nat.card {h : H₂ // p • h = 0} := by
    change Nat.card (pTorsion H₁ p) ∣ Nat.card (pTorsion H₂ p)
    exact AddSubgroup.card_dvd_of_injective g
      fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))
  have : Nonempty {h : H₂ // p • h = 0} := ⟨⟨0, smul_zero p⟩⟩
  exact (padicValNat_le_of_dvd hpPrime Nat.card_pos.ne' hdvdTor).trans
    (Finset.le_sup (f := fun q ↦ padicValNat q (Nat.card {h : H₂ // q • h = 0})) hpMem)

/-- Exponential lower bound `2 ^ abelianRank H ≤ Nat.card H` for any finite abelian group `H`. -/
theorem two_pow_abelianRank_le_natCard (H : Type*) [AddCommGroup H] [Finite H] :
    2 ^ abelianRank H ≤ Nat.card H := by
  rcases eq_or_ne (abelianRank H) 0 with hr0 | hr_ne
  · rw [hr0, pow_zero]; exact Nat.card_pos
  have hne : (Nat.card H).primeFactors.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hr_ne (by rw [abelianRank_def, hemp, Finset.sup_empty]; rfl)
  obtain ⟨p, hpMem, hpEq⟩ := Finset.exists_mem_eq_sup (Nat.card H).primeFactors hne
    fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0})
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpMem
  have hpPowDvd : p ^ abelianRank H ∣ Nat.card {h : H // p • h = 0} := by
    rw [abelianRank_def, hpEq, Nat.padicValNat_def]; exact pow_multiplicity_dvd p _
  exact (Nat.pow_le_pow_left hpPrime.two_le (abelianRank H)).trans
    (Nat.le_of_dvd Nat.card_pos (hpPowDvd.trans (natCard_pTorsion_dvd H p)))

/-- Exponential lower bound `2 ^ abelianRank H ≤ Fintype.card H` for any finite abelian
group `H`. -/
theorem two_pow_abelianRank_le_card (H : Type*) [AddCommGroup H] [Fintype H] :
    2 ^ abelianRank H ≤ Fintype.card H := by
  rw [← Nat.card_eq_fintype_card]; exact two_pow_abelianRank_le_natCard H

private lemma card_nsmul_eq_zero_zmod (m p : ℕ) [NeZero m] (hp : p.Prime) :
    Nat.card {x : ZMod m // p • x = 0} = if p ∣ m then p else 1 := by
  by_cases hdiv : p ∣ m
  · simp only [hdiv, ↓reduceIte]; obtain ⟨k, hk⟩ := hdiv
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ NeZero.ne m (by simp [hk, hk0])
    let e : Fin p ≃ {x : ZMod m // p • x = 0} :=
      { toFun := fun j ↦ ⟨((j.val * k : ℕ) : ZMod m), by
          rw [nsmul_eq_mul, ← Nat.cast_mul, show p * (j.val * k) = m * j.val by rw [hk]; ring,
            Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
        invFun := fun x ↦ ⟨x.1.val / k,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hk]; exact ZMod.val_lt x.1)⟩
        left_inv := fun j ↦ by
          ext; dsimp only
          rw [ZMod.val_natCast_of_lt (hk ▸ Nat.mul_lt_mul_of_pos_right j.2 hk_pos),
            Nat.mul_div_cancel _ hk_pos]
        right_inv := fun x ↦ by
          apply Subtype.ext; dsimp only
          have hpx : ((p * x.1.val : ℕ) : ZMod m) = 0 := by
            simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using x.2
          have hkd : p * k ∣ p * x.1.val := hk ▸ (ZMod.natCast_eq_zero_iff _ _).mp hpx
          rw [mul_dvd_mul_iff_left hp.pos.ne'] at hkd
          rw [Nat.div_mul_cancel hkd, ZMod.natCast_zmod_val] }
    exact (Nat.card_congr e.symm).trans (Nat.card_fin p)
  · simp only [hdiv, ↓reduceIte]
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hdiv
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
    have hu : (u : ZMod m) = (p : ZMod m) := ZMod.coe_unitOfCoprime p hcop
    have : Subsingleton {x : ZMod m // p • x = 0} := ⟨fun x y ↦ Subtype.ext <| by
      have hx : (u : ZMod m) * x.1 = 0 := by simpa [hu, nsmul_eq_mul] using x.2
      have hy : (u : ZMod m) * y.1 = 0 := by simpa [hu, nsmul_eq_mul] using y.2
      have hx0 : x.1 = 0 := by simpa using congrArg (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ·) hx
      have hy0 : y.1 = 0 := by simpa using congrArg (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ·) hy
      exact hx0.trans hy0.symm⟩
    have : Unique {x : ZMod m // p • x = 0} := ⟨⟨0, smul_zero p⟩, fun x ↦ Subsingleton.elim x _⟩
    exact Nat.card_unique

private lemma padicValNat_card_nsmul_pi_zmod {ι : Type*} [Fintype ι] (d : ι → ℕ)
    [∀ i, NeZero (d i)] {p : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.card {x : (i : ι) → ZMod (d i) // p • x = 0}) = #{i : ι | p ∣ d i} := by
  classical
  let e : {x : (i : ι) → ZMod (d i) // p • x = 0} ≃ ((i : ι) → {y : ZMod (d i) // p • y = 0}) :=
    { toFun := fun x i ↦ ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, funext fun i ↦ (y i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hprod : Nat.card {x : (i : ι) → ZMod (d i) // p • x = 0} = p ^ #{i : ι | p ∣ d i} := by
    rw [Nat.card_congr e, Nat.card_pi]; simp_rw [card_nsmul_eq_zero_zmod _ p hp]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have : Fact p.Prime := ⟨hp⟩; rw [hprod, Nat.padicValNat_def]; exact Nat.multiplicity_prime_pow _

private lemma neZero_of_finite_pi_zmod {r : ℕ} (d : Fin r → ℕ)
    [Finite ((i : Fin r) → ZMod (d i))] (i : Fin r) : d i ≠ 0 := by
  classical
  intro h0; have hfin : Finite (ZMod (d i)) := Finite.of_injective
    (fun y ↦ Function.update (0 : (j : Fin r) → ZMod (d j)) i y)
    fun _ _ hy ↦ by simpa using congrFun hy i
  rw [h0] at hfin; exact @not_finite ℤ Int.infinite hfin

private lemma dvd_of_succ_dvd {r : ℕ} {d : Fin r → ℕ}
    (hd_dvd : ∀ (i : ℕ) (hi : i + 1 < r), d ⟨i, Nat.lt_of_succ_lt hi⟩ ∣ d ⟨i + 1, hi⟩)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : d ⟨i, Nat.lt_of_le_of_lt hij hj⟩ ∣ d ⟨j, hj⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; induction k with
  | zero => simp
  | succ k ih => exact (ih (by omega) (by omega)).trans (hd_dvd (i + k) hj)

/-- Uniqueness of the invariant-factor rank: if `H ≃+ ((i : Fin r) → ZMod (d i))` with `1 < d 0`
(when `0 < r`) and consecutive divisibility `d i ∣ d (i + 1)`, then `r = abelianRank H`. -/
theorem abelianRank_eq_of_equiv_pi_zmod {H : Type*} [AddCommGroup H] [Finite H]
    {r : ℕ} {d : Fin r → ℕ} (hd_gt : ∀ h : 0 < r, 1 < d ⟨0, h⟩)
    (hd_dvd : ∀ (i : ℕ) (hi : i + 1 < r), d ⟨i, Nat.lt_of_succ_lt hi⟩ ∣ d ⟨i + 1, hi⟩)
    (e : H ≃+ ((i : Fin r) → ZMod (d i))) : r = abelianRank H := by
  classical
  have hfinPi : Finite ((i : Fin r) → ZMod (d i)) := Finite.of_equiv H e.toEquiv
  rw [abelianRank_congr e]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [abelianRank_def, show Nat.card ((i : Fin 0) → ZMod (d i)) = 1 by simp,
      Nat.primeFactors_one, Finset.sup_empty]; rfl
  have hne : ∀ i : Fin r, NeZero (d i) := fun i ↦ ⟨neZero_of_finite_pi_zmod d i⟩
  obtain ⟨p₀, hp₀Prime, hp₀Dvd⟩ := Nat.exists_prime_and_dvd (hd_gt hr_pos).ne'
  have hp₀DvdAll : ∀ i : Fin r, p₀ ∣ d i := fun ⟨i, hi⟩ ↦
    hp₀Dvd.trans (dvd_of_succ_dvd hd_dvd (Nat.zero_le i) hi)
  have hcardEq : Nat.card ((i : Fin r) → ZMod (d i)) = ∏ i : Fin r, d i :=
    (Nat.card_pi).trans (Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.card_eq_fintype_card, ZMod.card])
  have hp₀Mem : p₀ ∈ (Nat.card ((i : Fin r) → ZMod (d i))).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀Prime, hcardEq ▸ (hp₀DvdAll ⟨0, hr_pos⟩).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)), Nat.card_pos.ne'⟩
  have hge : r ≤ abelianRank ((i : Fin r) → ZMod (d i)) := by
    rw [abelianRank_def]
    have hval : padicValNat p₀ (Nat.card {x : (i : Fin r) → ZMod (d i) // p₀ • x = 0}) = r := by
      rw [padicValNat_card_nsmul_pi_zmod d hp₀Prime,
        Finset.filter_eq_self.mpr fun i _ ↦ hp₀DvdAll i, Finset.card_univ, Fintype.card_fin]
    exact hval.symm.trans_le (Finset.le_sup (f := fun p ↦
      padicValNat p (Nat.card {x : (i : Fin r) → ZMod (d i) // p • x = 0})) hp₀Mem)
  have hle : abelianRank ((i : Fin r) → ZMod (d i)) ≤ r := by
    rw [abelianRank_def]; refine Finset.sup_le fun p hp ↦ ?_
    rw [padicValNat_card_nsmul_pi_zmod d (Nat.prime_of_mem_primeFactors hp)]
    exact (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  exact (le_antisymm hle hge).symm

/-- Exact invariant-factor rank of a finite product `(Fin n → ZMod m)` for `1 < m`. -/
@[simp]
theorem abelianRank_zmod_pi (n m : ℕ) [NeZero m] (hm : 1 < m) :
    abelianRank (Fin n → ZMod m) = n :=
  (abelianRank_eq_of_equiv_pi_zmod (d := fun _ ↦ m) (fun _ ↦ hm) (fun _ _ ↦ dvd_refl m)
    (AddEquiv.refl _)).symm

private def piSubsingletonEquiv {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    (s : Set ι) [DecidablePred (· ∈ s)] (hs : ∀ i, i ∉ s → Subsingleton (M i)) :
    (∀ i, M i) ≃+ (∀ i : s, M i.1) :=
  { toFun := fun f i ↦ f i.1, invFun := fun g i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else 0
    left_inv := fun f ↦ by ext i; dsimp only; split_ifs with hi <;> [rfl; exact (hs i hi).elim _ _]
    right_inv := fun g ↦ by ext ⟨i, hi⟩; simp [hi]
    map_add' := fun _ _ ↦ rfl }

private def piCongrLeftAddEquiv {ι ι' : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    (e : ι' ≃ ι) : (∀ i', M (e i')) ≃+ (∀ i, M i) where
  __ := Equiv.piCongrLeft M e
  map_add' g₁ g₂ := by
    ext i; obtain ⟨j, rfl⟩ := e.surjective i; simp [Equiv.piCongrLeft_apply_apply]

private def piCommAddEquiv {α β : Type*} (M : α → β → Type*) [∀ a b, AddCommMonoid (M a b)] :
    (∀ a b, M a b) ≃+ (∀ b a, M a b) :=
  { toFun := fun f b a ↦ f a b, invFun := fun g a b ↦ g b a
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- **Existence and rank uniqueness of the invariant-factor decomposition**: every finite abelian
group `H` is isomorphic to `((i : Fin r) → ZMod (d i))` with `1 < d i`, `d i ∣ d j` for
`i ≤ j`, and `r = abelianRank H`. -/
theorem exists_equiv_pi_zmod_invariantFactors (H : Type*) [AddCommGroup H] [Finite H] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i : Fin r, 1 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (H ≃+ ((i : Fin r) → ZMod (d i))) ∧ r = abelianRank H := by
  classical
  rcases subsingleton_or_nontrivial H with _ | hnt
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩, ?_⟩
    rw [abelianRank_def, Nat.card_unique, Nat.primeFactors_one, Finset.sup_empty]; rfl
  obtain ⟨ι, _, p, hp, e, ⟨isoDS⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  let ιnz := {i : ι // e i ≠ 0}
  let isoNz : H ≃+ ((i : ιnz) → ZMod (p i.1 ^ e i.1)) :=
    (isoDS.trans (DirectSum.addEquivProd fun i ↦ ZMod (p i ^ e i))).trans
      (piSubsingletonEquiv (fun i ↦ ZMod (p i ^ e i)) {i : ι | e i ≠ 0} fun i hi ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hi; rw [hi, pow_zero]; infer_instance)
  have hneNz : ∀ i : ιnz, NeZero (p i.1 ^ e i.1) := fun i ↦ ⟨pow_ne_zero _ (hp i.1).ne_zero⟩
  let P : Finset ℕ := (Nat.card H).primeFactors
  have hcardH : Nat.card H = ∏ i : ιnz, p i.1 ^ e i.1 := by
    rw [Nat.card_congr isoNz.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hpMemP : ∀ i : ιnz, p i.1 ∈ P := fun i ↦ Nat.mem_primeFactors.mpr
    ⟨hp i.1, hcardH ▸ (dvd_pow_self (p i.1) i.2).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), Nat.card_pos.ne'⟩
  let ιq (q : P) := {i : ιnz // p i.1 = q.1}
  let isoSigma : H ≃+ ((q : P) → (i : ιq q) → ZMod (q.1 ^ e i.1.1)) := isoNz.trans
    { toFun := fun f q i ↦ (ZMod.ringEquivCongr (congrArg (· ^ e i.1.1) i.2)).toAddEquiv (f i.1)
      invFun := fun g i ↦ g ⟨p i.1, hpMemP i⟩ ⟨i, rfl⟩, left_inv := fun f ↦ by ext i; simp
      right_inv := fun g ↦ by
        ext q ⟨i, hi⟩; have hq : (⟨p i.1, hpMemP i⟩ : P) = q := Subtype.ext hi
        dsimp only; generalize_proofs; cases hq; simp
      map_add' := fun f₁ f₂ ↦ by ext q i; simp }
  let r : ℕ := abelianRank H; let m (q : P) : ℕ := Fintype.card (ιq q)
  have hm_val : ∀ q : P, padicValNat q.1 (Nat.card {h : H // q.1 • h = 0}) = m q := fun q ↦ by
    have htor : Nat.card {h : H // q.1 • h = 0} =
        Nat.card {x : (i : ιnz) → ZMod (p i.1 ^ e i.1) // q.1 • x = 0} :=
      Nat.card_congr (Equiv.subtypeEquiv isoNz.toEquiv fun h ↦ by
        simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul,
          map_eq_zero_iff isoNz isoNz.injective])
    have hqPrime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    rw [htor, padicValNat_card_nsmul_pi_zmod (fun i : ιnz ↦ p i.1 ^ e i.1) hqPrime]
    have hfil : ∀ i : ιnz, q.1 ∣ p i.1 ^ e i.1 ↔ p i.1 = q.1 := fun i ↦
      ⟨fun hdvd ↦ ((Nat.prime_dvd_prime_iff_eq hqPrime (hp i.1)).mp
        (hqPrime.dvd_of_dvd_pow hdvd)).symm, fun h ↦ h ▸ dvd_pow_self q.1 i.2⟩
    simp_rw [hfil]; exact (Fintype.card_subtype _).symm
  have hm_le : ∀ q : P, m q ≤ r := fun q ↦ (hm_val q) ▸ Finset.le_sup
    (f := fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0})) q.2
  obtain ⟨q₀, hq₀Mem, hq₀Sup⟩ := Finset.exists_mem_eq_sup P
    (Nat.nonempty_primeFactors.mpr (Finite.one_lt_card_iff_nontrivial.mpr hnt))
    fun p ↦ padicValNat p (Nat.card {h : H // p • h = 0})
  have hm_q₀ : m ⟨q₀, hq₀Mem⟩ = r := by rw [← hm_val ⟨q₀, hq₀Mem⟩, ← hq₀Sup]; rfl
  let rawExp (q : P) (j : Fin (m q)) : ℕ := e ((Fintype.equivFin (ιq q)).symm j).1.1
  let padExp (q : P) (k : Fin r) : ℕ := if h : k.1 < r - m q then 0
    else (rawExp q ∘ Tuple.sort (rawExp q)) ⟨k.1 - (r - m q), by have := hm_le q; omega⟩
  have hpadMono : ∀ q : P, Monotone (padExp q) := fun q k₁ k₂ hk ↦ by
    dsimp only [padExp]; split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Tuple.monotone_sort (rawExp q) (by change k₁.1 - (r - m q) ≤ k₂.1 - (r - m q); omega)
  let d : Fin r → ℕ := fun k ↦ ∏ q : P, q.1 ^ padExp q k
  have hd_gt : ∀ k : Fin r, 1 < d k := fun k ↦ by
    let q₀' : P := ⟨q₀, hq₀Mem⟩
    have hpad_q₀ : 1 ≤ padExp q₀' k := by
      dsimp only [padExp]; split_ifs with hlt
      · rw [hm_q₀] at hlt; omega
      · exact Nat.pos_of_ne_zero ((Fintype.equivFin (ιq q₀')).symm (Tuple.sort (rawExp q₀') _)).1.2
    have hdvd : q₀ ∣ d k := (dvd_pow_self q₀ (by omega)).trans
      (Finset.dvd_prod_of_mem (fun q : P ↦ q.1 ^ padExp q k) (Finset.mem_univ q₀'))
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hq₀Mem).one_lt (Nat.le_of_dvd
      (Finset.prod_pos fun q _ ↦ pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _) hdvd)
  have hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j := fun i j hij ↦
    Finset.prod_dvd_prod_of_dvd (fun q : P ↦ q.1 ^ padExp q i)
      (fun q : P ↦ q.1 ^ padExp q j) fun q _ ↦ Nat.pow_dvd_pow q.1 (hpadMono q hij)
  have hcop : ∀ k : Fin r, Pairwise fun q₁ q₂ : P ↦
      Nat.Coprime (q₁.1 ^ padExp q₁ k) (q₂.1 ^ padExp q₂ k) :=
    fun k q₁ q₂ hne ↦ Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors q₁.2)
      (Nat.prime_of_mem_primeFactors q₂.2) (fun heq ↦ hne (Subtype.ext heq))
  let eTail (q : P) : {k : Fin r // r - m q ≤ k.1} ≃ ιq q :=
    { toFun := fun k ↦ (Fintype.equivFin (ιq q)).symm
        (Tuple.sort (rawExp q) ⟨k.1.1 - (r - m q), by have := hm_le q; omega⟩)
      invFun := fun i ↦ ⟨⟨r - m q + ((Tuple.sort (rawExp q)).symm (Fintype.equivFin (ιq q) i)).1,
        by have := hm_le q; omega⟩, Nat.le_add_right _ _⟩
      left_inv := fun ⟨⟨k, _⟩, hk⟩ ↦ by
        ext; dsimp only; simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact Nat.add_sub_of_le hk
      right_inv := fun _ ↦ by
        simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply] }
  have heTailExp : ∀ (q : P) (k : {k : Fin r // r - m q ≤ k.1}),
      q.1 ^ padExp q k.1 = q.1 ^ e (eTail q k).1.1 := fun q ⟨k, hk⟩ ↦ by
    dsimp only [padExp, eTail, rawExp, Function.comp_apply]
    split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hk); rfl]
  let isoQ (q : P) : ((k : Fin r) → ZMod (q.1 ^ padExp q k)) ≃+
      ((i : ιq q) → ZMod (q.1 ^ e i.1.1)) :=
    (piSubsingletonEquiv (fun k ↦ ZMod (q.1 ^ padExp q k)) {k : Fin r | r - m q ≤ k.1}
      (fun k hk ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hk; dsimp only [padExp]
        split_ifs with hlt
        · rw [pow_zero]; infer_instance
        · exact absurd hk hlt)).trans <|
      (AddEquiv.piCongrRight fun k ↦ (ZMod.ringEquivCongr (heTailExp q k)).toAddEquiv).trans <|
        piCongrLeftAddEquiv (fun i ↦ ZMod (q.1 ^ e i.1.1)) (eTail q)
  let isoCRT : ((k : Fin r) → ZMod (d k)) ≃+ ((k : Fin r) → (q : P) → ZMod (q.1 ^ padExp q k)) :=
    AddEquiv.piCongrRight fun k ↦ (ZMod.prodEquivPi _ (hcop k)).toAddEquiv
  exact ⟨r, d, hd_gt, hd_dvd, ⟨isoSigma.trans <| (AddEquiv.piCongrRight fun q ↦
    (isoQ q).symm).trans <| (piCommAddEquiv _).symm.trans isoCRT.symm⟩, rfl⟩

/-- A finite abelian group has invariant-factor rank `0` if and only if it is trivial. -/
@[simp, grind =]
theorem abelianRank_eq_zero_iff (H : Type*) [AddCommGroup H] [Finite H] :
    abelianRank H = 0 ↔ Subsingleton H := by
  constructor
  · intro hr0
    obtain ⟨r, d, _, _, ⟨e⟩, hr⟩ := exists_equiv_pi_zmod_invariantFactors H
    rw [hr0] at hr; subst hr; exact e.toEquiv.subsingleton
  · intro _; rw [abelianRank_def, Nat.card_unique, Nat.primeFactors_one, Finset.sup_empty]; rfl

/-- **Quotient-cyclic rank inequality**: if `K ≤ H` and `H ⧸ K` is cyclic, then
`abelianRank H ≤ abelianRank K + 1`. -/
theorem abelianRank_le_add_one_of_quotient_cyclic {H : Type*} [AddCommGroup H] [Finite H]
    (K : AddSubgroup H) [IsAddCyclic (H ⧸ K)] :
    abelianRank H ≤ abelianRank K + 1 := by
  classical
  rw [abelianRank_def]; refine Finset.sup_le fun p hp ↦ ?_
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  let φ : pTorsion H p →+ (H ⧸ K) := (QuotientAddGroup.mk' K).comp (pTorsion H p).subtype
  have hcardEq : Nat.card {h : H // p • h = 0} = Nat.card φ.range * Nat.card φ.ker :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).trans
      (congrArg (· * Nat.card φ.ker)
        (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv))
  have hkerEquiv : φ.ker ≃+ pTorsion K p :=
    { toFun := fun ⟨⟨h, hh⟩, hker⟩ ↦ ⟨⟨h, (QuotientAddGroup.eq_zero_iff h).mp hker⟩, Subtype.ext hh⟩
      invFun := fun ⟨⟨k, hkK⟩, hk⟩ ↦
        ⟨⟨k, congrArg Subtype.val hk⟩, (QuotientAddGroup.eq_zero_iff k).mpr hkK⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hkerCard : Nat.card φ.ker = Nat.card {k : K // p • k = 0} :=
    Nat.card_congr hkerEquiv.toEquiv
  have hrangeSub : φ.range ≤ pTorsion (H ⧸ K) p := by
    rintro y ⟨⟨h, hh⟩, rfl⟩; change p • (QuotientAddGroup.mk' K h) = 0
    have hh' : p • h = 0 := hh; rw [← map_nsmul, hh', map_zero]
  have hfinQ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  have htorQ : Nat.card (pTorsion (H ⧸ K) p) ≤ p := by
    have hcardQ : Nat.card {a : H ⧸ K // p • a = 0} = #{a : H ⧸ K | p • a = 0} := by
      rw [Nat.card_eq_fintype_card]; convert Fintype.card_subtype fun a : H ⧸ K ↦ p • a = 0
    exact hcardQ ▸ IsAddCyclic.card_nsmul_eq_zero_le (α := H ⧸ K) hpPrime.pos
  have hrangeVal : padicValNat p (Nat.card φ.range) ≤ 1 := by
    have hlt : Nat.card φ.range < p ^ 2 := lt_of_le_of_lt
      ((AddSubgroup.card_le_of_le hrangeSub).trans htorQ) (by nlinarith [hpPrime.two_le])
    have : Fact p.Prime := ⟨hpPrime⟩; rw [Nat.padicValNat_def]
    by_contra hgt; push Not at hgt
    exact Nat.not_dvd_of_pos_of_lt Nat.card_pos hlt
      ((Nat.pow_dvd_iff_le_multiplicity hpPrime.ne_one Nat.card_pos.ne').mpr hgt)
  have hkerVal : padicValNat p (Nat.card φ.ker) ≤ abelianRank K := by
    rw [hkerCard]
    by_cases hpK : p ∈ (Nat.card K).primeFactors
    · exact Finset.le_sup (f := fun q ↦ padicValNat q (Nat.card {k : K // q • k = 0})) hpK
    · have hndvdTor : ¬ p ∣ Nat.card {k : K // p • k = 0} := fun hdvd ↦
        hpK (Nat.mem_primeFactors.mpr ⟨hpPrime, hdvd.trans (natCard_pTorsion_dvd K p),
          Nat.card_pos.ne'⟩)
      rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvdTor]; exact Nat.zero_le _
  have : Fact p.Prime := ⟨hpPrime⟩
  rw [hcardEq, Nat.padicValNat_def,
    Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne', ← Nat.padicValNat_def,
    ← Nat.padicValNat_def]
  omega

end AbelianRank

/-! ### 2. Lev's Theorem (2004) -/

section LevTheorem

private lemma mem_two_smul_top_iff {G : Type*} [AddCommGroup G] {x : G} :
    x ∈ (2 • (⊤ : AddSubgroup G)) ↔ ∃ g : G, 2 • g = x := by
  rw [AddSubgroup.mem_smul_pointwise_iff_exists]; simp

private def twoSMulHom (G : Type*) [AddCommGroup G] : G →+ ↥(2 • (⊤ : AddSubgroup G)) :=
  { toFun := fun g ↦ ⟨2 • g, mem_two_smul_top_iff.mpr ⟨g, rfl⟩⟩
    map_zero' := Subtype.ext (smul_zero 2), map_add' := fun a b ↦ Subtype.ext (smul_add 2 a b) }

private lemma twoSMulHom_surjective (G : Type*) [AddCommGroup G] :
    Function.Surjective (twoSMulHom G) := fun ⟨_, hx⟩ ↦
  let ⟨g, hg⟩ := mem_two_smul_top_iff.mp hx; ⟨g, Subtype.ext hg⟩

private def addCharKer {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) : AddSubgroup G :=
  ψ.toAddMonoidHom.ker

private lemma mem_addCharKer_iff {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (g : G) :
    g ∈ addCharKer ψ ↔ ψ g = 1 := AddMonoidHom.mem_ker

private noncomputable def quotientAddChar {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) :
    AddChar (G ⧸ addCharKer ψ) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift (addCharKer ψ) ψ.toAddMonoidHom le_rfl)

private lemma quotientAddChar_mk {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (g : G) :
    quotientAddChar ψ (QuotientAddGroup.mk g) = ψ g := rfl

private lemma quotientAddChar_ne_zero {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ)
    (hψ : ψ ≠ 0) : quotientAddChar ψ ≠ 0 :=
  let ⟨g, hg⟩ := AddChar.ne_zero_iff.mp hψ; AddChar.ne_zero_iff.mpr ⟨QuotientAddGroup.mk g, hg⟩

private lemma isAddCyclic_quotient_addCharKer {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) : IsAddCyclic (G ⧸ addCharKer ψ) := by
  refine isCyclic_multiplicative_iff.mp
    (isCyclic_of_injective_ringHom (quotientAddChar ψ).toMonoidHom fun a b hab ↦ ?_)
  change quotientAddChar ψ a.toAdd = quotientAddChar ψ b.toAdd at hab
  obtain ⟨ga, ha⟩ := QuotientAddGroup.mk_surjective a.toAdd
  obtain ⟨gb, hb⟩ := QuotientAddGroup.mk_surjective b.toAdd
  rw [← ha, ← hb, quotientAddChar_mk, quotientAddChar_mk] at hab
  have hker : ga - gb ∈ addCharKer ψ := by
    rw [mem_addCharKer_iff, AddChar.map_sub_eq_div, hab, div_self]
    intro h0; have hnorm := ψ.norm_apply gb; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hquot : (QuotientAddGroup.mk ga : G ⧸ addCharKer ψ) = QuotientAddGroup.mk gb := by
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]; exact hker
  exact Multiplicative.toAdd.injective (ha.symm.trans (hquot.trans hb))

private lemma sq_lt_two_pow_succ (r : ℕ) (hr : 1 ≤ r) : r ^ 2 < 2 ^ (r + 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rcases le_or_gt k 2 with hk2 | hk3
    · interval_cases k <;> decide
    · calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ < 2 * k ^ 2 := by nlinarith
        _ < 2 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (k + 1 + 1) := by ring

private def twoSMulSubEquivKer {G : Type*} [AddCommGroup G]
    (ψ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ) :
    ↥(2 • (⊤ : AddSubgroup ↥(addCharKer (ψ.compAddMonoidHom (twoSMulHom G))))) ≃+
      ↥(addCharKer ψ) where
  toFun x := ⟨⟨x.1.1, by
    rcases mem_two_smul_top_iff.mp x.2 with ⟨h, hh⟩
    exact mem_two_smul_top_iff.mpr ⟨h.1, by simpa using congrArg Subtype.val hh⟩⟩, by
    rcases mem_two_smul_top_iff.mp x.2 with ⟨h, hh⟩
    have hx : (x.1 : G) = 2 • (h : G) := by simpa using congrArg Subtype.val hh.symm
    have hker : (ψ.compAddMonoidHom (twoSMulHom G)) h.1 = 1 := (mem_addCharKer_iff _ _).mp h.2
    have hEq : (⟨(x.1 : G), mem_two_smul_top_iff.mpr ⟨h.1, hx.symm⟩⟩ :
        ↥(2 • (⊤ : AddSubgroup G))) = twoSMulHom G h.1 := Subtype.ext hx
    rw [mem_addCharKer_iff]; simpa [hEq] using hker⟩
  invFun y := ⟨⟨y.1.1, by
    rcases mem_two_smul_top_iff.mp y.1.2 with ⟨g, hg⟩
    have hg_mem : g ∈ addCharKer (ψ.compAddMonoidHom (twoSMulHom G)) := by
      rw [mem_addCharKer_iff, AddChar.compAddMonoidHom_apply,
        show twoSMulHom G g = y.1 from Subtype.ext hg]; exact (mem_addCharKer_iff _ _).mp y.2
    rw [← hg]; exact AddSubgroup.nsmul_mem _ hg_mem 2⟩, by
    rcases mem_two_smul_top_iff.mp y.1.2 with ⟨g, hg⟩
    have hg_mem : g ∈ addCharKer (ψ.compAddMonoidHom (twoSMulHom G)) := by
      rw [mem_addCharKer_iff, AddChar.compAddMonoidHom_apply,
        show twoSMulHom G g = y.1 from Subtype.ext hg]; exact (mem_addCharKer_iff _ _).mp y.2
    exact mem_two_smul_top_iff.mpr ⟨⟨g, hg_mem⟩, Subtype.ext hg⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := rfl

private lemma lev_fourier_eq {G : Type*} [AddCommGroup G] [Finite G]
    [Fintype ↥(2 • (⊤ : AddSubgroup G))]
    {S : Finset G} (hS : ThreeAPFree (S : Set G)) (t : G)
    (A : Finset ↥(2 • (⊤ : AddSubgroup G))) (hA : ∀ y, y ∈ A ↔ t + (y : G) ∈ S) :
    (#A : ℂ) * (Fintype.card ↥(2 • (⊤ : AddSubgroup G)) : ℂ) =
      ∑ ψ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ, (ψ.charSum A) ^ 2 * ψ (twoSMulHom G t) *
        star ((ψ.compAddMonoidHom (twoSMulHom G)).charSum S) := by
  classical
  let φ := twoSMulHom G; let T := ((A ×ˢ A) ×ˢ S).filter fun p ↦ p.1.1 + p.1.2 + φ t = φ p.2
  have hT_card : #A = #T := by
    refine Finset.card_bij (fun a _ ↦ ((a, a), t + (a : G))) (fun a ha ↦ ?_)
      (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1) ?_
    · refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, (hA a).mp ha⟩, ?_⟩
      ext; change (a : G) + (a : G) + 2 • t = 2 • (t + (a : G))
      rw [smul_add, two_nsmul, two_nsmul]; abel
    · rintro ⟨⟨a, c⟩, y⟩ hp
      have hp' := Finset.mem_filter.mp hp; have hacS := Finset.mem_product.mp hp'.1
      have hac := Finset.mem_product.mp hacS.1
      have heqG : (t + (a : G)) + (t + (c : G)) = y + y := by
        have hval : (a : G) + (c : G) + 2 • t = 2 • y := congrArg Subtype.val hp'.2
        rw [two_nsmul, two_nsmul] at hval
        calc (t + (a : G)) + (t + (c : G)) = (a : G) + (c : G) + (t + t) := by abel
          _ = y + y := hval
      have hya : t + (a : G) = y := hS ((hA a).mp hac.1) hacS.2 ((hA c).mp hac.2) heqG
      have hac_eq : a = c := (Subtype.ext (add_left_cancel (add_left_cancel
        (by rw [heqG, hya] :
          (t + (a : G)) + (t + (c : G)) = (t + (a : G)) + (t + (a : G)))))).symm
      subst hac_eq; exact ⟨a, hac.1, Prod.ext rfl hya⟩
  have hT_filt : ((A ×ˢ A) ×ˢ S).filter (fun p ↦ p.1.1 + p.1.2 + φ t - φ p.2 = 0) = T := by
    ext p; simp [T, sub_eq_zero]
  calc (#A : ℂ) * (Fintype.card ↥(2 • (⊤ : AddSubgroup G)) : ℂ)
      = (#T : ℂ) * (Fintype.card ↥(2 • (⊤ : AddSubgroup G)) : ℂ) := by rw [hT_card]
    _ = ∑ p ∈ (A ×ˢ A) ×ˢ S, if p.1.1 + p.1.2 + φ t - φ p.2 = 0
          then (Fintype.card ↥(2 • (⊤ : AddSubgroup G)) : ℂ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero,
          add_zero, hT_filt]
    _ = ∑ p ∈ (A ×ˢ A) ×ˢ S, ∑ ψ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ,
          ψ (p.1.1 + p.1.2 + φ t - φ p.2) :=
        Finset.sum_congr rfl fun p _ ↦ (AddChar.sum_apply_eq_ite _).symm
    _ = ∑ ψ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ, ∑ p ∈ (A ×ˢ A) ×ˢ S,
          ψ (p.1.1 + p.1.2 + φ t - φ p.2) := Finset.sum_comm
    _ = ∑ ψ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ,
          (ψ.charSum A) ^ 2 * ψ (φ t) * star ((ψ.compAddMonoidHom φ).charSum S) := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hAA : (ψ.charSum A) ^ 2 = ∑ ac ∈ A ×ˢ A, ψ ac.1 * ψ ac.2 := by
          rw [sq, AddChar.charSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
        have hAAS : (ψ.charSum A) ^ 2 * ψ (φ t) * star ((ψ.compAddMonoidHom φ).charSum S) =
            ∑ p ∈ (A ×ˢ A) ×ˢ S, ψ p.1.1 * ψ p.1.2 * ψ (φ t) * star (ψ (φ p.2)) := by
          rw [hAA, AddChar.charSum_def, star_sum, Finset.sum_mul, Finset.sum_mul]
          simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          exact Finset.sum_congr rfl fun p _ ↦ by simp only [AddChar.compAddMonoidHom_apply]
        rw [hAAS]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        change ψ (p.1.1 + p.1.2 + φ t - φ p.2) =
          ψ p.1.1 * ψ p.1.2 * ψ (φ t) * (starRingEnd ℂ) (ψ (φ p.2))
        rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_add_eq_mul, ψ.map_add_eq_mul,
          ψ.map_neg_eq_conj]

private lemma lev_fourier_lb {G : Type*} [AddCommGroup G] [Fintype G]
    (hr2 : 2 ≤ abelianRank ↥(2 • (⊤ : AddSubgroup G)))
    {S : Finset G} (hS : ThreeAPFree (S : Set G))
    (hα_lb : 2 / (abelianRank ↥(2 • (⊤ : AddSubgroup G)) : ℝ) ≤ (S.card : ℝ) / (Fintype.card G : ℝ))
    (hα_lt : (S.card : ℝ) / (Fintype.card G : ℝ) < 1) :
    ∃ ψ₀ : AddChar ↥(2 • (⊤ : AddSubgroup G)) ℂ, ψ₀ ≠ 0 ∧
      ((S.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 /
          (2 * (1 - (S.card : ℝ) / (Fintype.card G : ℝ))) * (Fintype.card G : ℝ) <
        ‖(ψ₀.compAddMonoidHom (twoSMulHom G)).charSum S‖ := by
  classical
  have hfinG₂ : Fintype ↥(2 • (⊤ : AddSubgroup G)) := Fintype.ofFinite _
  let G₂ := ↥(2 • (⊤ : AddSubgroup G)); set r := abelianRank ↥(2 • (⊤ : AddSubgroup G))
  let α : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ)
  have hr_pos : (0 : ℝ) < r := by have : 2 ≤ r := hr2; positivity
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hG₂pos : (0 : ℝ) < Fintype.card G₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : 0 < S.card := Nat.pos_of_ne_zero fun h0 ↦ by
    have hα0 : α = 0 := by simp [α, h0]
    have : 0 < 2 / (r : ℝ) := by positivity
    linarith
  let A_of : G → Finset G₂ := fun t ↦ Finset.univ.filter fun y ↦ t + (y : G) ∈ S
  have hsumA : ∑ t : G, #(A_of t) = Fintype.card G₂ * S.card := by
    simp_rw [show ∀ t : G, #(A_of t) = ∑ y : G₂, if t + (y : G) ∈ S then 1 else 0 from
      fun _ ↦ Finset.card_filter _ _]; rw [Finset.sum_comm]
    have hinner : ∀ y : G₂, (∑ t : G, if t + (y : G) ∈ S then 1 else 0) = S.card := fun y ↦
      (Fintype.sum_equiv (Equiv.addRight (y : G)) (fun t ↦ if t + (y : G) ∈ S then 1 else 0)
        (fun x ↦ if x ∈ S then 1 else 0) fun _ ↦ rfl).trans (by simp)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨t, ht⟩ : ∃ t : G, Fintype.card G₂ * S.card ≤ Fintype.card G * #(A_of t) := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hno t
    rw [← Finset.mul_sum, hsumA, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt; omega
  set A : Finset G₂ := A_of t; set β : ℝ := (#A : ℝ) / (Fintype.card G₂ : ℝ)
  have hα_le_β : α ≤ β := by
    dsimp only [α, β]; rw [div_le_div_iff₀ hGpos hG₂pos]
    exact_mod_cast (by linarith : S.card * Fintype.card G₂ ≤ #A * Fintype.card G)
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp
    (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.mul_pos Fintype.card_pos hS_pos) ht))).2
  have h0term : (#A : ℂ) ^ 2 * (#S : ℂ) + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ),
      (ψ.charSum A) ^ 2 * ψ (twoSMulHom G t) *
        star ((ψ.compAddMonoidHom (twoSMulHom G)).charSum S) =
      (#A : ℂ) * (Fintype.card G₂ : ℂ) := by
    rw [lev_fourier_eq hS t A fun y ↦ by simp [A, A_of],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G₂ ℂ))]
    congr 1; have h0comp : (0 : AddChar G₂ ℂ).compAddMonoidHom (twoSMulHom G) = 0 := by ext; simp
    rw [AddChar.zero_charSum, AddChar.zero_apply, mul_one, h0comp, AddChar.zero_charSum]; simp
  have hFourSplit : (#A : ℝ) ^ 2 * (#S : ℝ) - (#A : ℝ) * (Fintype.card G₂ : ℝ) ≤
      ∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ),
        ‖ψ.charSum A‖ ^ 2 * ‖(ψ.compAddMonoidHom (twoSMulHom G)).charSum S‖ := by
    have h0 := congrArg Complex.re h0term; rw [Complex.add_re, Complex.re_sum] at h0
    rw [show ((#A : ℂ) ^ 2 * (#S : ℂ)).re = (#A : ℝ) ^ 2 * (#S : ℝ) by norm_cast,
      show ((#A : ℂ) * (Fintype.card G₂ : ℂ)).re = (#A : ℝ) * (Fintype.card G₂ : ℝ) by
        norm_cast] at h0
    have hre : (#A : ℝ) ^ 2 * (#S : ℝ) - (#A : ℝ) * (Fintype.card G₂ : ℝ) =
        -(∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ), ((ψ.charSum A) ^ 2 * ψ (twoSMulHom G t) *
          star ((ψ.compAddMonoidHom (twoSMulHom G)).charSum S)).re) := by linarith
    rw [hre, ← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun ψ _ ↦
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans_eq (Finset.sum_congr rfl fun ψ _ ↦ by
        rw [norm_mul, norm_mul, norm_pow, ψ.norm_apply, mul_one, norm_star])
  have hEraseNe : (Finset.univ.erase (0 : AddChar G₂ ℂ)).Nonempty := by
    have h2pow : 2 ^ r ≤ Fintype.card G₂ := by
      rw [← Nat.card_eq_fintype_card]; exact two_pow_abelianRank_le_natCard G₂
    have h4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr2
    have : 1 < Fintype.card (AddChar G₂ ℂ) := by rw [AddChar.card_eq]; omega
    exact Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  obtain ⟨ψ₀, hψ₀Mem, hψ₀Max⟩ := Finset.exists_max_image (Finset.univ.erase (0 : AddChar G₂ ℂ))
    (fun ψ ↦ ‖(ψ.compAddMonoidHom (twoSMulHom G)).charSum S‖) hEraseNe
  set M : ℝ := ‖(ψ₀.compAddMonoidHom (twoSMulHom G)).charSum S‖
  have hM_ineq : β * (#S : ℝ) - 1 ≤ M * (1 - α) := by
    have hParseval : ∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ), ‖ψ.charSum A‖ ^ 2 =
        (Fintype.card G₂ : ℝ) * #A - (#A : ℝ) ^ 2 := by
      have hP := AddChar.sum_norm_charSum_sq A
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G₂ ℂ)),
        AddChar.zero_charSum, Complex.norm_natCast] at hP; linarith
    have hSumLe : (#A : ℝ) ^ 2 * (#S : ℝ) - (#A : ℝ) * (Fintype.card G₂ : ℝ) ≤
        M * ((Fintype.card G₂ : ℝ) * #A - (#A : ℝ) ^ 2) := hFourSplit.trans <| calc
      ∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ),
          ‖ψ.charSum A‖ ^ 2 * ‖(ψ.compAddMonoidHom (twoSMulHom G)).charSum S‖
        ≤ ∑ ψ ∈ Finset.univ.erase (0 : AddChar G₂ ℂ), ‖ψ.charSum A‖ ^ 2 * M :=
          Finset.sum_le_sum fun ψ hψ ↦ mul_le_mul_of_nonneg_left (hψ₀Max ψ hψ) (sq_nonneg _)
      _ = M * ((Fintype.card G₂ : ℝ) * #A - (#A : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, mul_comm, hParseval]
    have h2 := div_le_div_of_nonneg_right hSumLe (mul_pos (Nat.cast_pos.mpr hA_pos) hG₂pos).le
    rw [show ((#A : ℝ) ^ 2 * (#S : ℝ) - (#A : ℝ) * (Fintype.card G₂ : ℝ)) /
          ((#A : ℝ) * (Fintype.card G₂ : ℝ)) = β * (#S : ℝ) - 1 by dsimp only [β]; field_simp,
        show (M * ((Fintype.card G₂ : ℝ) * #A - (#A : ℝ) ^ 2)) /
          ((#A : ℝ) * (Fintype.card G₂ : ℝ)) = M * (1 - β) by dsimp only [β]; field_simp] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have hα2G_gt : 2 < α ^ 2 * (Fintype.card G : ℝ) := by
    have h2pow_le_G : (2 ^ r : ℝ) ≤ (Fintype.card G : ℝ) := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast (two_pow_abelianRank_le_natCard G₂).trans
        (Nat.card_le_card_of_injective (2 • (⊤ : AddSubgroup G)).subtype Subtype.val_injective)
    have hsq : (r : ℝ) ^ 2 < (2 ^ (r + 1) : ℝ) := by exact_mod_cast sq_lt_two_pow_succ r (by omega)
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    calc (2 : ℝ) < (2 ^ (r + 1) : ℝ) / (r : ℝ) ^ 2 * 2 := by
          rw [← mul_div_right_comm, lt_div_iff₀ hr2_pos]; nlinarith
      _ = (4 / (r : ℝ) ^ 2) * (2 ^ r : ℝ) := by rw [pow_succ]; ring
      _ ≤ α ^ 2 * (Fintype.card G : ℝ) := mul_le_mul (by
          rw [show (4 : ℝ) / (r : ℝ) ^ 2 = (2 / (r : ℝ)) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) hα_lb 2) h2pow_le_G (by positivity) (sq_nonneg α)
  have hS_eq : (#S : ℝ) = α * (Fintype.card G : ℝ) := by dsimp only [α]; field_simp
  have hαβ : α ^ 2 * (Fintype.card G : ℝ) ≤ β * (#S : ℝ) := by rw [hS_eq, sq]; nlinarith [hGpos]
  have : 0 < 1 - α := sub_pos.mpr hα_lt
  have : (1 / 2 : ℝ) * α ^ 2 * (Fintype.card G : ℝ) < M * (1 - α) := by linarith
  refine ⟨ψ₀, (Finset.mem_erase.mp hψ₀Mem).1, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith

private lemma lev_coset_ub {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (hχNe : χ ≠ 0) (S : Finset G) :
    let H := addCharKer χ
    ∃ (S' : Finset ↥H) (g₀ : G), (∀ h : ↥H, h ∈ S' ↔ g₀ + (h : G) ∈ S) ∧
      ‖χ.charSum S‖ ≤ ((#S' : ℝ) / (Nat.card ↥H : ℝ) - (#S : ℝ) / (Fintype.card G : ℝ)) *
        (Fintype.card G : ℝ) := by
  classical
  intro H; have hfinH : Fintype ↥H := Fintype.ofFinite ↥H
  have hfinQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let χbar : AddChar (G ⧸ H) ℂ := quotientAddChar χ
  have hχbarNe : χbar ≠ 0 := quotientAddChar_ne_zero χ hχNe
  let Sq : (G ⧸ H) → Finset G := fun q ↦ S.filter fun x ↦ QuotientAddGroup.mk x = q
  obtain ⟨q₀, _, hq₀Max⟩ := Finset.exists_max_image (Finset.univ : Finset (G ⧸ H))
    (fun q ↦ #(Sq q)) Finset.univ_nonempty
  obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk_surjective q₀
  let S' : Finset ↥H := Finset.univ.filter fun h : ↥H ↦ g₀ + (h : G) ∈ S
  have hS'_card : #S' = #(Sq q₀) := by
    refine Finset.card_bij (fun h _ ↦ g₀ + (h : G)) (fun h hh ↦ ?_)
      (fun _ _ _ _ heq ↦ Subtype.ext (add_left_cancel heq)) fun x hx ↦ ?_
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).2, ?_⟩
      rw [← hg₀, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff (h : G)).mpr h.2, add_zero]
    · have hx' := Finset.mem_filter.mp hx
      have hxH : x - g₀ ∈ H := by
        have hmk : QuotientAddGroup.mk x = QuotientAddGroup.mk g₀ := hx'.2.trans hg₀.symm
        rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub] at hmk; exact hmk
      exact ⟨⟨x - g₀, hxH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx'.1⟩,
        by simp⟩
  have hsum_chi : χ.charSum S = ∑ q : G ⧸ H, (#(Sq q) : ℂ) * χbar q := by
    rw [AddChar.charSum_def,
      ← Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (G ⧸ H)))
        (g := fun x ↦ (QuotientAddGroup.mk x : G ⧸ H)) (f := fun x ↦ χ x)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hterm : ∀ x ∈ Sq q, χ x = χbar q := fun x hx ↦ by
      rw [← (Finset.mem_filter.mp hx).2]; exact (quotientAddChar_mk χ x).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hzero_bar : ∑ q : G ⧸ H, (#S' : ℂ) * χbar q = 0 := by
    rw [← Finset.mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hχbarNe, mul_zero]
  have hdiff : χ.charSum S = ∑ q : G ⧸ H, ((#(Sq q) : ℂ) - (#S' : ℂ)) * χbar q := by
    rw [hsum_chi]; conv_lhs => rw [← sub_zero (∑ q : G ⧸ H, (#(Sq q) : ℂ) * χbar q), ← hzero_bar]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hnorm : ‖χ.charSum S‖ ≤ ∑ q : G ⧸ H, ((#S' : ℝ) - (#(Sq q) : ℝ)) := by
    rw [hdiff]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul, χbar.norm_apply, mul_one]
    have hsub_le : (#(Sq q) : ℝ) ≤ (#S' : ℝ) := by
      exact_mod_cast hS'_card.symm ▸ hq₀Max q (Finset.mem_univ q)
    rw [show ((#(Sq q) : ℂ) - (#S' : ℂ)) = ((((#(Sq q) : ℝ) - (#S' : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring_nf; exact le_rfl
  have hsum_Sq : ∑ q : G ⧸ H, (#(Sq q) : ℝ) = (#S : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := fun x ↦ (QuotientAddGroup.mk x : G ⧸ H))
      (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hcard_prod : (Fintype.card (G ⧸ H) : ℝ) * (Nat.card ↥H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm)
  have hH_pos : (0 : ℝ) < Nat.card ↥H := Nat.cast_pos.mpr Nat.card_pos
  have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨S', g₀, fun h ↦ by simp [S'], ?_⟩
  calc ‖χ.charSum S‖ ≤ ∑ q : G ⧸ H, ((#S' : ℝ) - (#(Sq q) : ℝ)) := hnorm
    _ = (Fintype.card (G ⧸ H) : ℝ) * (#S' : ℝ) - (#S : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_Sq]
    _ = ((#S' : ℝ) / (Nat.card ↥H : ℝ) - (#S : ℝ) / (Fintype.card G : ℝ)) *
          (Fintype.card G : ℝ) := by rw [← hcard_prod]; field_simp

private lemma lev_density_increment {G : Type*} [AddCommGroup G] [Fintype G]
    (hr2 : 2 ≤ abelianRank ↥(2 • (⊤ : AddSubgroup G)))
    {S : Finset G} (hS : ThreeAPFree (S : Set G))
    (hα_lb : 2 / (abelianRank ↥(2 • (⊤ : AddSubgroup G)) : ℝ) ≤ (S.card : ℝ) / (Fintype.card G : ℝ))
    (hα_lt : (S.card : ℝ) / (Fintype.card G : ℝ) < 1) :
    ∃ (H : AddSubgroup G) (S' : Finset ↥H), ThreeAPFree (S' : Set ↥H) ∧
      Nat.card ↥H < Nat.card G ∧ 1 ≤ abelianRank ↥(2 • (⊤ : AddSubgroup ↥H)) ∧
      abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≤ abelianRank ↥(2 • (⊤ : AddSubgroup ↥H)) + 1 ∧
      (S.card : ℝ) / (Fintype.card G : ℝ) + ((S.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 /
        (2 * (1 - (S.card : ℝ) / (Fintype.card G : ℝ))) < (S'.card : ℝ) / (Nat.card ↥H : ℝ) := by
  classical
  obtain ⟨ψ₀, hψ₀Ne, hM_lb⟩ := lev_fourier_lb hr2 hS hα_lb hα_lt
  let χ : AddChar G ℂ := ψ₀.compAddMonoidHom (twoSMulHom G)
  have hχNe : χ ≠ 0 := fun h0 ↦ hψ₀Ne <| by
    ext y; obtain ⟨g, rfl⟩ := twoSMulHom_surjective G y; simpa [χ] using DFunLike.congr_fun h0 g
  let H := addCharKer χ; obtain ⟨S', g₀, hS'mem, hM_ub⟩ := lev_coset_ub χ hχNe S
  have hS'_3ap : ThreeAPFree (S' : Set ↥H) := fun a ha b hb c hc habc ↦ by
    have hval : (a : G) + (c : G) = (b : G) + (b : G) := congrArg Subtype.val habc
    have heqG : (g₀ + (a : G)) + (g₀ + (c : G)) = (g₀ + (b : G)) + (g₀ + (b : G)) := by
      calc (g₀ + (a : G)) + (g₀ + (c : G)) = g₀ + g₀ + ((a : G) + (c : G)) := by abel
        _ = g₀ + g₀ + ((b : G) + (b : G)) := by rw [hval]
        _ = (g₀ + (b : G)) + (g₀ + (b : G)) := by abel
    exact Subtype.ext (add_left_cancel
      (hS ((hS'mem a).mp ha) ((hS'mem b).mp hb) ((hS'mem c).mp hc) heqG))
  have hH_lt : Nat.card ↥H < Nat.card G := by
    obtain ⟨g, hg⟩ := AddChar.ne_zero_iff.mp hχNe
    have hH_ne : H ≠ ⊤ := fun htop ↦ (by rwa [mem_addCharKer_iff] : g ∉ H)
      (htop ▸ AddSubgroup.mem_top g)
    simpa [AddSubgroup.card_top] using AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hH_ne)
  have hCyc : IsAddCyclic (↥(2 • (⊤ : AddSubgroup G)) ⧸ addCharKer ψ₀) :=
    isAddCyclic_quotient_addCharKer ψ₀
  have hr_le : abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≤
      abelianRank ↥(2 • (⊤ : AddSubgroup ↥H)) + 1 := by
    rw [abelianRank_congr (twoSMulSubEquivKer ψ₀)]
    exact abelianRank_le_add_one_of_quotient_cyclic (addCharKer ψ₀)
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hlt2 := lt_of_mul_lt_mul_right (lt_of_lt_of_le hM_lb hM_ub) hGpos.le
  exact ⟨H, S', hS'_3ap, hH_lt, by omega, hr_le, by linarith⟩

private lemma lev_bound_natCard :
    ∀ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G],
      Nat.card G = N → abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≠ 0 →
      ∀ S : Finset G, ThreeAPFree (S : Set G) →
        (S.card : ℝ) < 2 * (Nat.card G : ℝ) / (abelianRank ↥(2 • (⊤ : AddSubgroup G)) : ℝ) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ hN hr_ne S hS; classical
    have hfinG : Fintype G := Fintype.ofFinite G
    set r : ℕ := abelianRank ↥(2 • (⊤ : AddSubgroup G))
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hr2
    · exact absurd (Nat.lt_one_iff.mp hr0) hr_ne
    · rw [hr1, Nat.cast_one, div_one, Nat.card_eq_fintype_card]
      have hSle : (S.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast S.card_le_univ
      linarith
    · by_contra hge; push Not at hge; rw [Nat.card_eq_fintype_card] at hge
      set α : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ)
      have hrpos : (0 : ℝ) < r := by have : 2 ≤ r := hr2; positivity
      have hα_lb : 2 / (r : ℝ) ≤ α := by
        dsimp only [α]; rw [div_le_div_iff₀ hrpos hGpos]; rw [div_le_iff₀ hrpos] at hge; linarith
      have hα_lt : α < 1 := by
        have hneUniv : S.card ≠ Fintype.card G := fun heq ↦ by
          have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S heq
          have hnt : Nontrivial ↥(2 • (⊤ : AddSubgroup G)) :=
            not_subsingleton_iff_nontrivial.mp (by rw [← abelianRank_eq_zero_iff]; exact hr_ne)
          obtain ⟨⟨x, hx⟩, hne0⟩ := exists_ne (0 : ↥(2 • (⊤ : AddSubgroup G)))
          obtain ⟨a, ha⟩ := mem_two_smul_top_iff.mp hx
          have ha_ne : a ≠ 0 := by
            rintro rfl; rw [smul_zero] at ha; exact hne0 (Subtype.ext ha.symm)
          exact ha_ne (hS (hS_univ ▸ Finset.mem_univ 0) (hS_univ ▸ Finset.mem_univ a)
            (hS_univ ▸ Finset.mem_univ (2 • a)) (by rw [zero_add, two_nsmul])).symm
        exact (div_lt_one hGpos).mpr (by exact_mod_cast Nat.lt_of_le_of_ne S.card_le_univ hneUniv)
      obtain ⟨H, S', hS'_3ap, hH_lt, hr'_ge1, hr_le, hα'_lt⟩ :=
        lev_density_increment hr2 hS hα_lb hα_lt
      have hIH := ih (Nat.card ↥H) (hN ▸ hH_lt) ↥H rfl (by omega) S' hS'_3ap
      set r' : ℕ := abelianRank ↥(2 • (⊤ : AddSubgroup ↥H))
      set α' : ℝ := (S'.card : ℝ) / (Nat.card ↥H : ℝ)
      have hHpos : (0 : ℝ) < Nat.card ↥H := Nat.cast_pos.mpr Nat.card_pos
      have hr'pos : (0 : ℝ) < r' := by have : 1 ≤ r' := hr'_ge1; positivity
      have hα'_ub : α' < 2 / (r' : ℝ) := (div_lt_div_iff₀ hHpos hr'pos).mpr
        (by rw [lt_div_iff₀ hr'pos] at hIH; linarith)
      have : 0 < 1 - α := sub_pos.mpr hα_lt
      have hid : α + α ^ 2 / (2 * (1 - α)) = α * (2 - α) / (2 * (1 - α)) := by field_simp; ring
      have hcross : (r' : ℝ) * (α * (2 - α)) < 4 * (1 - α) := by
        have hlt : α * (2 - α) / (2 * (1 - α)) < 2 / (r' : ℝ) := by linarith
        rw [div_lt_div_iff₀ (by positivity) hr'pos] at hlt; linarith
      have hmono : (2 / (r : ℝ)) * (2 - 2 / (r : ℝ)) ≤ α * (2 - α) := by
        have : α * (2 - α) - (2 / (r : ℝ)) * (2 - 2 / (r : ℝ)) =
            (α - 2 / (r : ℝ)) * (2 - α - 2 / (r : ℝ)) := by ring
        nlinarith
      have hr_real : (r : ℝ) ≤ (r' : ℝ) + 1 := by exact_mod_cast hr_le
      have hpoly : ((r : ℝ) - 1) * ((2 / (r : ℝ)) * (2 - 2 / (r : ℝ))) < 4 * (1 - 2 / (r : ℝ)) := by
        have h1 : 0 ≤ (2 / (r : ℝ)) * (2 - 2 / (r : ℝ)) := by
          have : 2 / (r : ℝ) ≤ 1 := by rw [div_le_one hrpos]; exact_mod_cast hr2
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hrpos]
        nlinarith
      have hmul := mul_lt_mul_of_pos_right hpoly (pow_pos hrpos 2)
      rw [show ((r : ℝ) - 1) * (2 / (r : ℝ) * (2 - 2 / (r : ℝ))) * (r : ℝ) ^ 2 =
            4 * ((r : ℝ) - 1) ^ 2 by field_simp; ring,
          show 4 * (1 - 2 / (r : ℝ)) * (r : ℝ) ^ 2 = 4 * (r : ℝ) * ((r : ℝ) - 2) by
            field_simp] at hmul
      linarith

/-- **Lev's Theorem (2004)**: for any finite abelian group `G` with
`abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≠ 0` and any `3`-AP-free subset `S : Finset G`,
`(S.card : ℝ) < 2 * (Fintype.card G : ℝ) / (abelianRank ↥(2 • (⊤ : AddSubgroup G)) : ℝ)`. -/
theorem card_lt_two_mul_card_div_abelianRank_twoSMul {G : Type*} [AddCommGroup G] [Fintype G]
    (hr : abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≠ 0) {S : Finset G}
    (hS : ThreeAPFree (S : Set G)) :
    (S.card : ℝ) < 2 * (Fintype.card G : ℝ) / (abelianRank ↥(2 • (⊤ : AddSubgroup G)) : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using lev_bound_natCard (Nat.card G) G rfl hr S hS

end LevTheorem
end PaperLib.AddCommGroup

/-! ### 3. Meshulam's Theorem (1995) and Lev's `(ℤ / 4ℤ)^n` Theorem (2012) -/

namespace PaperLib.ZMod
section MeshulamAndLevFour

/-- **Meshulam's Theorem (1995)**: for any odd prime `p` (`3 ≤ p`), `1 ≤ n`, and any `3`-AP-free
subset `S : Finset (Fin n → ZMod p)`, `(S.card : ℝ) < 2 * (p : ℝ) ^ n / (n : ℝ)`. -/
theorem card_lt_two_mul_pow_div_dim {p n : ℕ} [hpPrime : Fact p.Prime] (hp : 3 ≤ p) (hn : 1 ≤ n)
    {S : Finset (Fin n → _root_.ZMod p)} (hS : ThreeAPFree (S : Set (Fin n → _root_.ZMod p))) :
    (S.card : ℝ) < 2 * (p : ℝ) ^ n / (n : ℝ) := by
  have hcop : Nat.Coprime 2 p := Nat.coprime_comm.mp <| hpPrime.out.coprime_iff_not_dvd.mpr
    fun hdvd ↦ by have := Nat.le_of_dvd (by decide) hdvd; omega
  let u : (_root_.ZMod p)ˣ := _root_.ZMod.unitOfCoprime 2 hcop
  have hu : (u : _root_.ZMod p) = (2 : _root_.ZMod p) := _root_.ZMod.coe_unitOfCoprime 2 hcop
  have htop : (2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod p))) = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [AddSubgroup.mem_smul_pointwise_iff_exists]
    refine ⟨fun i ↦ (u⁻¹ : (_root_.ZMod p)ˣ) * x i, AddSubgroup.mem_top _, ?_⟩; ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  let eTop : ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod p))) ≃+ (Fin n → _root_.ZMod p) :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, by rw [htop]; exact AddSubgroup.mem_top x⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hr_eq :
      PaperLib.AddCommGroup.abelianRank ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod p))) = n :=
    (PaperLib.AddCommGroup.abelianRank_congr eTop).trans
      (PaperLib.AddCommGroup.abelianRank_zmod_pi n p (by omega))
  have hbound := PaperLib.AddCommGroup.card_lt_two_mul_card_div_abelianRank_twoSMul
    (G := Fin n → _root_.ZMod p) (by rw [hr_eq]; omega) hS
  rw [hr_eq, Fintype.card_fun, Fintype.card_fin, _root_.ZMod.card] at hbound; simpa using hbound

/-- **Lev's Theorem in `(ℤ / 4ℤ)^n` (2012)**: for `1 ≤ n` and any `3`-AP-free subset
`S : Finset (Fin n → ZMod 4)`, `(S.card : ℝ) < 2 * (4 : ℝ) ^ n / (n : ℝ)`. -/
theorem card_lt_two_mul_four_pow_div_dim {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → _root_.ZMod 4)} (hS : ThreeAPFree (S : Set (Fin n → _root_.ZMod 4))) :
    (S.card : ℝ) < 2 * (4 : ℝ) ^ n / (n : ℝ) := by
  let dbl : _root_.ZMod 2 →+ _root_.ZMod 4 :=
    { toFun := fun x ↦ if x = 0 then 0 else 2
      map_zero' := rfl
      map_add' := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }
  have hdbl_inj : Function.Injective dbl := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      [rfl; exact absurd hab (by decide); exact absurd hab (by decide); rfl]
  have hdbl_mem : ∀ x : _root_.ZMod 2, ∃ y : _root_.ZMod 4, 2 • y = dbl x := fun x ↦ by
    fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  have h2_mem : ∀ y : _root_.ZMod 4, ∃ x : _root_.ZMod 2, dbl x = 2 • y := fun y ↦ by
    fin_cases y <;>
      [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  let f : (Fin n → _root_.ZMod 2) →+ ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 4))) :=
    { toFun := fun v ↦ ⟨fun i ↦ dbl (v i), by
        rw [AddSubgroup.mem_smul_pointwise_iff_exists]
        exact ⟨fun i ↦ (hdbl_mem (v i)).choose, AddSubgroup.mem_top _,
          funext fun i ↦ (hdbl_mem (v i)).choose_spec⟩⟩
      map_zero' := Subtype.ext (funext fun _ ↦ dbl.map_zero)
      map_add' := fun u v ↦ Subtype.ext (funext fun i ↦ dbl.map_add (u i) (v i)) }
  let e : (Fin n → _root_.ZMod 2) ≃+ ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 4))) :=
    AddEquiv.ofBijective f
      ⟨fun u v huv ↦ funext fun i ↦ hdbl_inj (congrFun (congrArg Subtype.val huv) i), by
        rintro ⟨w, hw⟩; rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hw
        obtain ⟨g, _, rfl⟩ := hw; exact ⟨fun i ↦ (h2_mem (g i)).choose,
          Subtype.ext (funext fun i ↦ (h2_mem (g i)).choose_spec)⟩⟩
  have hr_eq :
      PaperLib.AddCommGroup.abelianRank ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 4))) = n :=
    (PaperLib.AddCommGroup.abelianRank_congr e.symm).trans
      (PaperLib.AddCommGroup.abelianRank_zmod_pi n 2 (by decide))
  have hbound := PaperLib.AddCommGroup.card_lt_two_mul_card_div_abelianRank_twoSMul
    (G := Fin n → _root_.ZMod 4) (by rw [hr_eq]; omega) hS
  rw [hr_eq, Fintype.card_fun, Fintype.card_fin, _root_.ZMod.card] at hbound; simpa using hbound

end MeshulamAndLevFour
end PaperLib.ZMod

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace PaperLib
section Witnesses

/-- Concrete rank witness: `PaperLib.AddCommGroup.abelianRank (Fin 2 → ZMod 3) = 2`. -/
theorem AddCommGroup.abelianRank_fin_two_zmod_three :
    PaperLib.AddCommGroup.abelianRank (Fin 2 → _root_.ZMod 3) = 2 :=
  PaperLib.AddCommGroup.abelianRank_zmod_pi 2 3 (by decide)

/-- Non-vacuity witness for Meshulam's bound: the unit square
`{(0, 0), (0, 1), (1, 0), (1, 1)} ⊆ Fin 2 → ZMod 3` is `3`-AP-free of cardinality `4`. -/
theorem ZMod.threeAPFree_finTwo_unitSquare :
    ThreeAPFree (({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → _root_.ZMod 3)) :
      Set (Fin 2 → _root_.ZMod 3)) ∧
      ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → _root_.ZMod 3)).card = 4 := by
  have hM : ∀ v ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → _root_.ZMod 3)),
      (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hc : ∀ a b c : _root_.ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      a + c = b + b → a = b := by decide
  refine ⟨fun x hx y hy z hz hxyz ↦ funext fun i ↦ ?_, by decide⟩
  fin_cases i <;> [exact hc _ _ _ (hM x hx).1 (hM y hy).1 (hM z hz).1 (congrFun hxyz 0);
    exact hc _ _ _ (hM x hx).2 (hM y hy).2 (hM z hz).2 (congrFun hxyz 1)]

/-- Elementary `2`-group degeneracy witness: in `Fin n → ZMod 2`, `2 • ⊤ = ⊥` and
`abelianRank ↥(2 • ⊤) = 0`, whereas `abelianRank (Fin n → ZMod 2) = n`. -/
theorem ZMod.two_smul_top_fin_zmod_two (n : ℕ) :
    (2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 2))) = ⊥ ∧
    PaperLib.AddCommGroup.abelianRank ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 2))) = 0 ∧
    PaperLib.AddCommGroup.abelianRank (Fin n → _root_.ZMod 2) = n := by
  have hbot : (2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 2))) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨g, _, rfl⟩ := hx; rw [AddSubgroup.mem_bot]; ext i
    exact (by decide : ∀ z : _root_.ZMod 2, 2 • z = 0) (g i)
  refine ⟨hbot, ?_, PaperLib.AddCommGroup.abelianRank_zmod_pi n 2 (by decide)⟩
  rw [hbot, PaperLib.AddCommGroup.abelianRank_eq_zero_iff]; infer_instance

/-- Sharpness witness for `abelianRank ↥(2 • (⊤ : AddSubgroup G)) ≠ 0` in
`PaperLib.AddCommGroup.card_lt_two_mul_card_div_abelianRank_twoSMul` on `Fin n → ZMod 2`. -/
theorem ZMod.not_card_lt_two_mul_card_div_abelianRank_twoSMul_zmod_two (n : ℕ) :
    ThreeAPFree (({0} : Finset (Fin n → _root_.ZMod 2)) : Set (Fin n → _root_.ZMod 2)) ∧
      ¬ (({0} : Finset (Fin n → _root_.ZMod 2)).card : ℝ) <
        2 * (Fintype.card (Fin n → _root_.ZMod 2) : ℝ) /
        (PaperLib.AddCommGroup.abelianRank ↥(2 • (⊤ : AddSubgroup (Fin n → _root_.ZMod 2))) :
          ℝ) := by
  refine ⟨by rw [Finset.coe_singleton]; exact threeAPFree_singleton 0, ?_⟩
  rw [(PaperLib.ZMod.two_smul_top_fin_zmod_two n).2.1, Nat.cast_zero, div_zero,
    Finset.card_singleton]
  norm_num

end Witnesses
end PaperLib
