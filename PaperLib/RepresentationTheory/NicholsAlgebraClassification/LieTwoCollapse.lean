module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoArithmetic
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoObstructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Unipotent Nichols Algebra Collapse over $\mathrm{SL}_2(q)$ and $\mathrm{PSL}_2(q)$

Pure-proof under standard Lean axioms of the Freyre–Graña–Vendramin unipotent Nichols algebra
collapse theorem for
$\mathrm{SL}_2(\mathbb{F}_{p^m})$ and $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ whenever
$q = p^m \notin \{2, 3\}$ (`IsLieTwoCollapseFieldParam p m`).

## Main declarations

- `NicholsAlgebra.not_finite_inducedYD_sl2_unipotent`: $p$-unipotent collapse for
  $\mathrm{SL}_2(\mathbb{F}_{p^m})$ ($p^m \notin \{2, 3\}$).
- `NicholsAlgebra.not_finite_inducedYD_psl2_unipotent`: $p$-unipotent collapse for
  $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ ($p^m \notin \{2, 3\}$).
-/

@[expose] public section

open scoped Matrix Quandles TensorProduct

namespace NicholsAlgebra

/-! ### 1. Finite-Field and Quadratic-Residue Arithmetic (Cases B, C, D) -/

section ArithmeticCases

/-- **Case B arithmetic**: in characteristic `2` with `|F| ≥ 4`, any additive homomorphism
`ℓ : F →+ ZMod 2` with `ℓ 1 = 1` attains `ℓ (b + b⁻¹) = 1` at some `b ∈ Fˣ \ {1}`. -/
private theorem exists_unit_ne_one_add_inv_eq_one_charTwo {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hcard : 4 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (hℓ1 : ℓ 1 = 1) :
    ∃ b : Fˣ, b ≠ 1 ∧ ℓ ((b : F) + ((b⁻¹ : Fˣ) : F)) = 1 := by
  classical
  have hchar2 : ∀ x : F, x + x = 0 := fun x ↦ by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination x * h2
  by_contra hno
  push Not at hno
  have hinv_eq : ∀ x : F, x ≠ 0 → ℓ x⁻¹ = ℓ x := by
    intro x hx
    by_cases hx1 : x = 1
    · rw [hx1, inv_one]
    · let b : Fˣ := Units.mk0 x hx
      have hb1 : b ≠ 1 := fun h ↦ hx1 (congrArg Units.val h)
      have hne1 : ℓ (x + x⁻¹) ≠ 1 := by simpa [b] using hno b hb1
      have h0 : ℓ (x + x⁻¹) = 0 := by
        have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (hcases _).resolve_right hne1
      rw [map_add] at h0
      have hz2 : ∀ a c : ZMod 2, a + c = 0 → c = a := by decide
      exact hz2 (ℓ x) (ℓ x⁻¹) h0
  let H : AddSubgroup F := AddMonoidHom.ker ℓ
  have hcardH : Fintype.card H * 2 = Fintype.card F := by
    have hsurj : Function.Surjective ℓ := fun z ↦ by
      have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      rcases hcases z with rfl | rfl
      · exact ⟨0, map_zero ℓ⟩
      · exact ⟨1, hℓ1⟩
    have hrange_mem : ∀ z : ZMod 2, z ∈ ℓ.range := fun z ↦ by
      rw [AddMonoidHom.range_eq_top.mpr hsurj]; trivial
    have hcard_range : Fintype.card ℓ.range = 2 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hrange_mem)]
      decide
    have hq : Fintype.card (F ⧸ H) = Fintype.card ℓ.range :=
      Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange ℓ).toEquiv
    have h1 : Nat.card H * Nat.card (F ⧸ H) = Nat.card F := by
      simpa [AddSubgroup.index_eq_card] using AddSubgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      hq, hcard_range] at h1
    exact h1
  have hH_ge2 : 2 ≤ Fintype.card H := by omega
  have hsq_add : ∀ x : F, x ∈ H → x ≠ 0 → ℓ (x ^ 2 + x) = 1 := by
    intro x hx hx0
    have hx1 : x ≠ 1 := fun h ↦ by
      have hm : ℓ x = 0 := AddMonoidHom.mem_ker.mp hx
      rw [h, hℓ1] at hm; exact one_ne_zero hm
    have hx1_ne : x + 1 ≠ 0 := fun h ↦ hx1 (by linear_combination h - hchar2 1)
    have hx2x_ne : x ^ 2 + x ≠ 0 := by
      rw [show x ^ 2 + x = x * (x + 1) by ring]
      exact mul_ne_zero hx0 hx1_ne
    have hpf : (x ^ 2 + x)⁻¹ = x⁻¹ + (x + 1)⁻¹ := by
      have hmul : (x ^ 2 + x) * (x⁻¹ + (x + 1)⁻¹) = 1 := by
        calc (x ^ 2 + x) * (x⁻¹ + (x + 1)⁻¹)
            = (x + 1) * (x * x⁻¹) + x * ((x + 1) * (x + 1)⁻¹) := by ring
          _ = (x + 1) + x := by
              rw [mul_inv_cancel₀ hx0, mul_inv_cancel₀ hx1_ne, mul_one, mul_one]
          _ = 1 := by linear_combination hchar2 x
      exact inv_eq_of_mul_eq_one_right hmul
    rw [← hinv_eq _ hx2x_ne, hpf, map_add, hinv_eq _ hx0, hinv_eq _ hx1_ne, map_add,
      AddMonoidHom.mem_ker.mp hx, hℓ1, zero_add, zero_add]
  by_cases hH2 : Fintype.card H = 2
  · have hHgt1 : 1 < Fintype.card H := by omega
    obtain ⟨⟨u, huH⟩, hu0⟩ := Fintype.exists_ne_of_one_lt_card hHgt1 (0 : H)
    have hu_ne0 : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have huinv_H : u⁻¹ ∈ H :=
      AddMonoidHom.mem_ker.mpr (by rw [hinv_eq u hu_ne0]; exact AddMonoidHom.mem_ker.mp huH)
    have huinv_ne0 : u⁻¹ ≠ 0 := inv_ne_zero hu_ne0
    have hH_eq : ∀ y : H, y = 0 ∨ y = ⟨u, huH⟩ := by
      have hfin2 : (Finset.univ : Finset H) = {0, ⟨u, huH⟩} := by
        refine (Finset.eq_of_subset_of_card_le (fun _ _ ↦ Finset.mem_univ _) ?_).symm
        rw [Finset.card_pair hu0.symm, Finset.card_univ, hH2]
      intro y
      have hy : y ∈ ({0, ⟨u, huH⟩} : Finset H) := hfin2 ▸ Finset.mem_univ y
      simpa using hy
    rcases hH_eq ⟨u⁻¹, huinv_H⟩ with h0 | heq
    · exact huinv_ne0 (congrArg Subtype.val h0)
    · have hu2 : u ^ 2 = 1 := by
        have h : u⁻¹ = u := congrArg Subtype.val heq
        calc u ^ 2 = u * u := sq u
          _ = u * u⁻¹ := by rw [h]
          _ = 1 := mul_inv_cancel₀ hu_ne0
      have hu1 : u = 1 := by
        have hfac : (u + 1) * (u + 1) = 0 := by linear_combination hu2 + u * hchar2 1 + hchar2 1
        have hadd : u + 1 = 0 := mul_self_eq_zero.mp hfac
        linear_combination hadd - hchar2 1
      have h0 : ℓ u = 0 := AddMonoidHom.mem_ker.mp huH
      rw [hu1, hℓ1] at h0; exact one_ne_zero h0
  · have hH_ge3 : 3 ≤ Fintype.card H := by omega
    have hfin_erase : 2 ≤ (Finset.univ.erase (0 : H)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase (0 : H)).card)
    have ha0 : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h)
    have hb0 : b.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)
    have hab0 : a.1 + b.1 ≠ 0 := fun h ↦ hab (Subtype.ext (by linear_combination h - hchar2 b.1))
    have hsum_sq : (a.1 + b.1) ^ 2 + (a.1 + b.1) = (a.1 ^ 2 + a.1) + (b.1 ^ 2 + b.1) := by
      linear_combination a.1 * b.1 * hchar2 1
    have h1 := hsq_add (a.1 + b.1) (H.add_mem a.2 b.2) hab0
    rw [hsum_sq, map_add, hsq_add a.1 a.2 ha0, hsq_add b.1 b.2 hb0] at h1
    exact absurd h1 (by decide)

/-- **Case C arithmetic**: in characteristic `3` with `|F| = 3 ^ m` (`m ≥ 3`), the square
subgroup `Q = (Fˣ)²` has cardinality `≥ 13`, and any additive homomorphism `ℓ : F →+ ZMod 3`
with `ℓ 1 = 1` attains `ℓ (s + s⁻¹) ≠ 0` at some `s ∈ Q \ {1}`. -/
private theorem exists_sq_ne_one_add_inv_ne_zero_charThree {F : Type*} [Field F] [Fintype F]
    [CharP F 3] {m : ℕ} (hm3 : 3 ≤ m) (hcard : Fintype.card F = 3 ^ m)
    (ℓ : F →+ ZMod 3) (hℓ1 : ℓ 1 = 1) :
    ∃ s : Fˣ, IsSquare s ∧ s ≠ 1 ∧ ℓ ((s : F) + ((s⁻¹ : Fˣ) : F)) ≠ 0 := by
  classical
  let sqHom : Fˣ →* Fˣ :=
    { toFun := fun x ↦ x ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2 }
  have hneg1_ne : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h1 := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at h1
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have h2 : (2 : F) = 0 := by linear_combination -h1
    exact one_ne_zero (α := F) (by linear_combination h3 - h2)
  have hker_iff : ∀ x : Fˣ, x ∈ sqHom.ker ↔ x = 1 ∨ x = -1 := fun x ↦ by
    simp only [MonoidHom.mem_ker, sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hx
      have hx' : ((x : F) - 1) * ((x : F) + 1) = 0 := by
        have h := congrArg Units.val hx
        simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
        linear_combination h
      rcases mul_eq_zero.mp hx' with h | h
      · exact Or.inl (Units.ext (sub_eq_zero.mp h))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl) <;> simp
  have hcard_ker : Fintype.card sqHom.ker = 2 := by
    have hset : (Finset.univ.filter (fun x : Fˣ ↦ x ∈ sqHom.ker)) = {1, -1} := by
      ext x
      simp [hker_iff]
    rw [Fintype.card_subtype, hset, Finset.card_pair hneg1_ne.symm]
  have hcardQ_mul : Fintype.card sqHom.range * 2 = 3 ^ m - 1 := by
    have h1 := Subgroup.card_mul_index sqHom.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_ker, Fintype.card_units, hcard]
      at h1
    have hidx : sqHom.ker.index = Fintype.card sqHom.range := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hidx] at h1
    omega
  have h3m : 27 ≤ 3 ^ m := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm3
  have hcardQ_ge : 13 ≤ Fintype.card sqHom.range := by omega
  obtain ⟨⟨c, hcQ⟩, hc1⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card sqHom.range) (1 : sqHom.range)
  have hc_ne1 : (c : F) ≠ 1 := fun h ↦ hc1 (Subtype.ext (Units.ext h))
  let Qfin : Finset Fˣ := Finset.univ.filter (fun x : Fˣ ↦ x ∈ sqHom.range)
  have hsumQ : ∑ s ∈ Qfin, (s : F) = 0 := by
    have hmul : (c : F) * ∑ s ∈ Qfin, (s : F) = ∑ s ∈ Qfin, (s : F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ c * s) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact sqHom.range.mul_mem hcQ hs
      · intro s₁ _ s₂ _ h; exact mul_left_cancel h
      · intro t ht
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨c⁻¹ * t, ?_, mul_inv_cancel_left c t⟩
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact sqHom.range.mul_mem (sqHom.range.inv_mem hcQ) ht
      · intro s _; simp
    have hzero : ((c : F) - 1) * ∑ s ∈ Qfin, (s : F) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc_ne1)
  have hsum_inv : ∑ s ∈ Qfin, ((s⁻¹ : Fˣ) : F) = 0 := by
    have heq : ∑ s ∈ Qfin, ((s⁻¹ : Fˣ) : F) = ∑ s ∈ Qfin, (s : F) := by
      refine Finset.sum_bij (fun s _ ↦ s⁻¹) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact sqHom.range.inv_mem hs
      · intro _ _ _ _ h; exact inv_injective h
      · intro t ht
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t⁻¹, ?_, inv_inv t⟩
        simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact sqHom.range.inv_mem ht
      · intro _ _; rfl
    rw [heq, hsumQ]
  have hsum_ℓ : ∑ s ∈ Qfin, ℓ ((s : F) + ((s⁻¹ : Fˣ) : F)) = 0 := by
    rw [← map_sum, Finset.sum_add_distrib, hsumQ, hsum_inv, add_zero, map_zero]
  by_contra hno
  push Not at hno
  have h1mem : (1 : Fˣ) ∈ Qfin := by
    simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact sqHom.range.one_mem
  rw [Finset.sum_eq_single (1 : Fˣ) (fun s hs hs1 ↦ by
      simp only [Qfin, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨t, rfl⟩
      exact hno (sqHom t) ⟨t, by simp [sqHom, sq]⟩ hs1)
    (fun h ↦ False.elim (h h1mem))] at hsum_ℓ
  rw [inv_one, Units.val_one, map_add, hℓ1] at hsum_ℓ
  exact absurd hsum_ℓ (by decide)

/-- In characteristic `3` with `|F| = 3 ^ m` and `Odd m`, every non-identity square `s ∈ (Fˣ)²`
has odd order `≥ 3`. -/
private theorem three_le_orderOf_of_isSquare_charThree {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm_odd : Odd m) (hcard : Fintype.card F = 3 ^ m)
    {s : Fˣ} (hs_sq : IsSquare s) (hs1 : s ≠ 1) : 3 ≤ orderOf s := by
  classical
  obtain ⟨t, rfl⟩ := hs_sq
  have hpow : (t * t) ^ ((3 ^ m - 1) / 2) = 1 := by
    have h2 : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by
      have h3odd : Odd (3 ^ m) := Odd.pow (by decide)
      rcases h3odd with ⟨k, hk⟩; omega
    rw [← sq, ← pow_mul, h2, ← hcard, ← Fintype.card_units, pow_card_eq_one]
  have hdvd : orderOf (t * t) ∣ (3 ^ m - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow
  have hodd_half : Odd ((3 ^ m - 1) / 2) := by
    rcases hm_odd with ⟨k, rfl⟩
    have hmod : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hge3 : 3 ≤ 3 ^ (2 * k + 1) := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    generalize 3 ^ (2 * k + 1) = N at hmod hge3 ⊢
    rw [Nat.odd_iff]; omega
  have hodd_ord : Odd (orderOf (t * t)) := hodd_half.of_dvd_nat hdvd
  have hne1 : orderOf (t * t) ≠ 1 := fun h1 ↦ hs1 (orderOf_eq_one_iff.mp h1)
  have hpos : 0 < orderOf (t * t) := orderOf_pos (t * t)
  rcases hodd_ord with ⟨r, hr⟩
  omega

/-- **Case D arithmetic (`p ≥ 11`, `p % 4 = 3`)**: using the least quadratic nonresidue `r` modulo
`p` and quadratic reciprocity at `3`, construct a non-identity square `s ∈ (ZMod p)ˣ` and a rank-2
root-vector parameter `1 ≤ a ≤ (-v).val` with `v = s + s⁻¹` and `a² + v a + 1 = 0`. -/
private theorem exists_rankTwo_param_of_prime_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp11 : 11 ≤ p) :
    ∃ (s : (ZMod p)ˣ) (a : ℕ) (v : ZMod p), IsSquare s ∧ s ≠ 1 ∧
      (s : ZMod p) + ((s⁻¹ : (ZMod p)ˣ) : ZMod p) = v ∧ 1 ≤ a ∧
      a ≤ (-v : ZMod p).val ∧ (a : ZMod p) ^ 2 + v * (a : ZMod p) + 1 = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hneg1_nsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hp4
  have hex_nsq : ∃ n : ℕ, 0 < n ∧ n < p ∧ ¬ IsSquare (n : ZMod p) := by
    refine ⟨p - 1, by omega, by omega, ?_⟩
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add_one, show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rwa [hcast]
  let r : ℕ := Nat.find hex_nsq
  have hr_spec : 0 < r ∧ r < p ∧ ¬ IsSquare (r : ZMod p) := Nat.find_spec hex_nsq
  obtain ⟨hr0, hrp, hr_nsq⟩ := hr_spec
  have hr_min : ∀ n : ℕ, 0 < n → n < r → IsSquare (n : ZMod p) := fun n hn0 hnr ↦ by
    by_contra hnsq
    exact Nat.find_min hex_nsq hnr ⟨hn0, by omega, hnsq⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    exact hr_nsq (by rw [hr1, Nat.cast_one]; exact IsSquare.one)
  have hr_ndvd : ¬ r ∣ p := fun hdvd ↦ by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  have hq0_bound : r * (r - 1) < p := by
    let q0 : ℕ := p / r + 1
    have hq0_pos : 0 < q0 := Nat.succ_pos _
    have hq0_lt : q0 < p := by
      have hdiv : p / r ≤ p / 2 := Nat.div_le_div_left hr2 (by omega)
      omega
    have hrem_pos : 0 < p % r :=
      Nat.pos_of_ne_zero (fun h0 ↦ hr_ndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : p % r < r := Nat.mod_lt p hr0
    have hq0r_eq : q0 * r = p + (r - p % r) := by
      have hdiv_mod := Nat.div_add_mod p r
      dsimp [q0]
      zify [le_of_lt hrem_lt]
      linarith
    have hdiff_sq : IsSquare (((r - p % r : ℕ) : ZMod p)) := hr_min _ (by omega) (by omega)
    have hq0_nsq : ¬ IsSquare (q0 : ZMod p) := by
      intro ⟨c, hc⟩
      have hq0_ne : (q0 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd ↦ by have := Nat.le_of_dvd hq0_pos hd; omega
      have hprod_eq : (q0 : ZMod p) * (r : ZMod p) = ((r - p % r : ℕ) : ZMod p) := by
        rw [← Nat.cast_mul, hq0r_eq, Nat.cast_add, ZMod.natCast_self, zero_add]
      obtain ⟨d, hd⟩ := hdiff_sq
      refine hr_nsq ⟨c⁻¹ * d, ?_⟩
      have hsq : (c⁻¹ * d) * (c⁻¹ * d) = (c * c)⁻¹ * (d * d) := by ring
      rw [hsq, ← hc, ← hd, ← hprod_eq, inv_mul_cancel_left₀ hq0_ne]
    have hr_le_q0 : r ≤ q0 := by
      by_contra hlt
      exact Nat.find_min hex_nsq (by omega : q0 < r) ⟨hq0_pos, hq0_lt, hq0_nsq⟩
    have hmul_le : r * (r - 1) ≤ p := by
      have h1 : r - 1 ≤ p / r := by omega
      calc r * (r - 1) ≤ r * (p / r) := Nat.mul_le_mul_left r h1
        _ ≤ p := Nat.mul_div_le p r
    have hmul_ne : r * (r - 1) ≠ p := fun heq ↦ hr_ndvd ⟨r - 1, heq.symm⟩
    omega
  have hr_ne0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ by have := Nat.le_of_dvd hr0 hd; omega
  have hs1_val_sq : IsSquare (-(r : ZMod p)) := by
    have hleg_neg1 : legendreSym p (-1) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hneg1_nsq)
    have hleg_r : legendreSym p (r : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff' p).mpr hr_nsq
    have hleg_prod : legendreSym p (-(r : ℤ)) = 1 := by
      rw [show (-(r : ℤ)) = (-1) * (r : ℤ) by ring, legendreSym.mul, hleg_neg1, hleg_r]
      norm_num
    have hne : ((-(r : ℤ) : ℤ) : ZMod p) ≠ 0 := by simpa using neg_ne_zero.mpr hr_ne0
    simpa using (legendreSym.eq_one_iff p hne).mp hleg_prod
  have hs1_ne0 : -(r : ZMod p) ≠ 0 := neg_ne_zero.mpr hr_ne0
  let s : (ZMod p)ˣ := Units.mk0 (-(r : ZMod p)) hs1_ne0
  have hs_sq : IsSquare s := by
    obtain ⟨c, hc⟩ := hs1_val_sq
    have hc0 : c ≠ 0 := fun h0 ↦ hs1_ne0 (by rw [hc, h0, mul_zero])
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa [s] using hc)⟩
  have hr_lt_pm1 : r < p - 1 := by
    by_contra hge
    have hreq : r = p - 1 := by omega
    have hbig : p ≤ (p - 1) * (p - 2) := by
      have h4 : 4 ≤ p - 2 := by omega
      have hmul : (p - 1) * 4 ≤ (p - 1) * (p - 2) := Nat.mul_le_mul_left _ h4
      omega
    rw [hreq, show p - 1 - 1 = p - 2 by omega] at hq0_bound
    omega
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by
    have hv := congrArg Units.val h1
    dsimp [s] at hv
    have hr_eq : (r : ZMod p) = -1 := by linear_combination -hv
    have hval := congrArg ZMod.val hr_eq
    have hneg1_val : (-1 : ZMod p).val = p - 1 := by
      have hcast : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        symm
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add_one, show p - 1 + 1 = p by omega, ZMod.natCast_self]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [ZMod.val_natCast_of_lt hrp, hneg1_val] at hval
    omega
  let t1 : ℕ := ((s⁻¹ : (ZMod p)ˣ) : ZMod p).val
  have ht1_lt : t1 < p := ZMod.val_lt _
  have ht1_cast : (t1 : ZMod p) = ((s⁻¹ : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
  have ht1_pos : 0 < t1 := by
    by_contra h0
    have ht0 : t1 = 0 := by omega
    rw [ht0, Nat.cast_zero] at ht1_cast
    exact Units.ne_zero s⁻¹ ht1_cast.symm
  have hdvd_rt1 : p ∣ r * t1 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ht1_cast]
    have hmul : (s : ZMod p) * ((s⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    dsimp [s] at hmul
    linear_combination -hmul
  have hr_lt_t1 : r < t1 := by
    by_contra hle
    have hne : t1 ≠ r := fun heq ↦ by
      have hsq : (r : ZMod p) * (r : ZMod p) = -1 := by
        have hmul : (s : ZMod p) * ((s⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [← ht1_cast, heq] at hmul
        dsimp [s] at hmul
        linear_combination -hmul
      exact hneg1_nsq ⟨(r : ZMod p), hsq.symm⟩
    have ht1_le : t1 ≤ r - 1 := by omega
    have hle_p : r * t1 + 1 ≤ p := by
      have : r * t1 ≤ r * (r - 1) := Nat.mul_le_mul_left r ht1_le
      omega
    have heq_p : r * t1 + 1 = p := le_antisymm hle_p (Nat.le_of_dvd (by omega) hdvd_rt1)
    have hrt_eq : r * t1 = r * (r - 1) := by
      have : r * t1 ≤ r * (r - 1) := Nat.mul_le_mul_left r ht1_le
      omega
    have hp_eq : p = r * (r - 1) + 1 := by omega
    have hr_ge5 : 5 ≤ r := by
      by_contra hlt5
      have hr_ne4 : r ≠ 4 := fun h4 ↦
        hr_nsq ⟨2, by rw [h4]; norm_num⟩
      have hcases : r = 2 ∨ r = 3 := by omega
      rcases hcases with hr2' | hr3'
      · rw [hr2'] at hp_eq; omega
      · rw [hr3'] at hp_eq; omega
    have hr_mod3_ne0 : r % 3 ≠ 0 := by
      intro h3
      have h3dvd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h3
      have hsq3 : IsSquare (3 : ZMod p) := hr_min 3 (by omega) (by omega)
      have hsqd : IsSquare ((r / 3 : ℕ) : ZMod p) := hr_min (r / 3) (by omega) (by omega)
      obtain ⟨c1, hc1⟩ := hsq3
      obtain ⟨c2, hc2⟩ := hsqd
      refine hr_nsq ⟨c1 * c2, ?_⟩
      rw [show (c1 * c2) * (c1 * c2) = (c1 * c1) * (c2 * c2) by ring, ← hc1, ← hc2,
        show (3 : ZMod p) = ((3 : ℕ) : ZMod p) from rfl, ← Nat.cast_mul, Nat.mul_div_cancel' h3dvd]
    have hr_mod3_ne2 : r % 3 ≠ 2 := by
      intro h3
      have h3p : 3 ∣ p := by
        rw [hp_eq]
        have : (r * (r - 1) + 1) % 3 = 0 := by
          have hr1 : (r - 1) % 3 = 1 := by omega
          rw [Nat.add_mod, Nat.mul_mod, h3, hr1]
        exact Nat.dvd_of_mod_eq_zero this
      rcases (Nat.dvd_prime hp).mp h3p with h1 | h2 <;> omega
    have hr_mod3 : r % 3 = 1 := by omega
    have hp_mod3 : p % 3 = 1 := by
      rw [hp_eq]
      have hr1 : (r - 1) % 3 = 0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, hr_mod3, hr1]
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hqr : legendreSym 3 p = -legendreSym p 3 :=
      legendreSym.quadratic_reciprocity_three_mod_four hp4 (by decide)
    have hleg3p : legendreSym 3 p = 1 := by
      have hcast : ((p : ℤ) : ZMod 3) = 1 := by
        rw [Int.cast_natCast, ← Nat.mod_add_div p 3, hp_mod3]
        push_cast
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul, add_zero]
      rw [legendreSym.eq_one_iff 3 (by rw [hcast]; exact one_ne_zero), hcast]
      exact IsSquare.one
    have hlegp3 : legendreSym p 3 = -1 := by linarith
    have h3_nsq : ¬ IsSquare (3 : ZMod p) := (legendreSym.eq_neg_one_iff' p).mp hlegp3
    exact h3_nsq (hr_min 3 (by omega) (by omega))
  let v : ZMod p := (s : ZMod p) + ((s⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hv_eq : v = ((t1 - r : ℕ) : ZMod p) := by
    dsimp [v, s]
    rw [← ht1_cast, Nat.cast_sub (le_of_lt hr_lt_t1)]
    ring
  have hnegv_val : (-v : ZMod p).val = p - (t1 - r) := by
    have hcast : (-v : ZMod p) = ((p - (t1 - r) : ℕ) : ZMod p) := by
      symm
      apply eq_neg_of_add_eq_zero_left
      rw [hv_eq, ← Nat.cast_add, show p - (t1 - r) + (t1 - r) = p by omega, ZMod.natCast_self]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨s, r, v, hs_sq, hs_ne1, rfl, by omega, by rw [hnegv_val]; omega, ?_⟩
  have hmul : (s : ZMod p) * ((s⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  dsimp [v, s] at hmul ⊢
  linear_combination -hmul

end ArithmeticCases

/-! ### 2. Diagonal Subrack Obstruction Cases (Cases B, C, D) -/

section DiagonalCaseDispatches

private theorem false_of_charTwo_diagonal_family {K F : Type*} [Field K] [CharZero K]
    [Field F] [Fintype F] [CharP F 2] {m : ℕ} (hm1 : 1 ≤ m) (hcardF : Fintype.card F = 2 ^ m)
    (h4 : 4 ≤ 2 ^ m) {ζ : K} (hζ_prim : IsPrimitiveRoot ζ 2) (hζ1 : ζ ≠ 1)
    (ℓ : F →+ ZMod 2) (hℓ1 : ℓ 1 = 1)
    (hmutual : ∀ {n : ℕ} (t : Fin n → Fˣ) (i j : Fin n),
      mutualBraiding (Matrix.of fun r s ↦
        ζ ^ (ℓ (((t r ^ 2 : Fˣ) : F) * (((t s ^ 2)⁻¹ : Fˣ) : F))).val) i j =
      ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
        ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val)
    (hdiag_sub : ∀ {n : ℕ} (t : Fin n → Fˣ), Function.Injective (fun i ↦ t i ^ 2) →
      ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
        ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) → False) :
    False := by
  classical
  have hζ0 : ζ ≠ 0 := hζ_prim.ne_zero (by decide)
  have hF4 : 4 ≤ Fintype.card F := by rw [hcardF]; exact h4
  obtain ⟨b, hb1, hℓb⟩ := exists_unit_ne_one_add_inv_eq_one_charTwo hF4 ℓ hℓ1
  have hord_ge3 : 3 ≤ orderOf b := by
    have hodd_u : Odd (Fintype.card Fˣ) := by
      rw [Fintype.card_units, hcardF]
      have hpow_even : Even (2 ^ m) := Even.pow_of_ne_zero (by decide) (by omega)
      rcases hpow_even with ⟨r, hr⟩
      rw [Nat.odd_iff]; omega
    have hodd_ord : Odd (orderOf b) := hodd_u.of_dvd_nat orderOf_dvd_card
    have hne1 : orderOf b ≠ 1 := fun h1 ↦ hb1 (orderOf_eq_one_iff.mp h1)
    rcases hodd_ord with ⟨r, hr⟩; omega
  let adj : Fˣ → Fˣ → Prop := fun x y ↦
    ℓ ((x : F) * ((y⁻¹ : Fˣ) : F) + (y : F) * ((x⁻¹ : Fˣ) : F)) = 1
  have hsym : ∀ x y, adj x y → adj y x := fun x y h ↦ by simpa [adj, add_comm] using h
  let f : Fin (orderOf b) → Fˣ := fun i ↦ b ^ i.val
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hmod := pow_eq_pow_iff_modEq.mp hij
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  have hfadj : ∀ i : Fin (orderOf b),
      adj (f i) (f ⟨(i.val + 1) % orderOf b, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
    have hstep : f ⟨(i.val + 1) % orderOf b, Nat.mod_lt _ (by omega)⟩ = f i * b := by
      dsimp [f]; rw [pow_mod_orderOf, pow_succ]
    have h1 : (f i : F) * (((f i * b)⁻¹ : Fˣ) : F) = ((b⁻¹ : Fˣ) : F) := by
      rw [← Units.val_mul, mul_inv_rev, mul_comm b⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    have h2 : ((f i * b : Fˣ) : F) * (((f i)⁻¹ : Fˣ) : F) = (b : F) := by
      rw [← Units.val_mul, mul_comm (f i), mul_assoc, mul_inv_cancel, mul_one]
    dsimp only [adj]; rw [hstep, h1, h2, add_comm]
    exact hℓb
  obtain ⟨k, hk3, g, hginj, hgedge, hgnon⟩ :=
    exists_induced_cycle_of_cycle hsym hord_ge3 f hfinj hfadj
  have hsq_all : ∀ x : Fˣ, ∃ y : Fˣ, y ^ 2 = x := fun x ↦ by
    have hsqF : IsSquare (x : F) := FiniteField.isSquare_of_char_two (ringChar.eq F 2) (x : F)
    obtain ⟨y, hy⟩ := hsqF
    have hy0 : y ≠ 0 := fun h0 ↦ x.ne_zero (by rw [hy, h0, mul_zero])
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa [sq] using hy.symm)⟩
  choose t ht using fun i : Fin k ↦ hsq_all (g i)
  have htinj : Function.Injective (fun i ↦ t i ^ 2) := fun i j hij ↦ by
    dsimp only at hij
    exact hginj (by rw [← ht i, ← ht j, hij])
  refine hdiag_sub t htinj ?_
  have hζ_neg1 : ζ = -1 := by
    have hsq : ζ ^ 2 = 1 := hζ_prim.pow_eq_one
    have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hsq
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ1))
  have hζinv : ζ⁻¹ = ζ := by rw [hζ_neg1, inv_neg, inv_one]
  refine not_finite_diagonal_of_induced_cycle hk3 hζ0 hζ1 (fun i ↦ ?_) (fun i j hij ↦ ?_)
      (fun i j hij h1 h2 ↦ ?_)
  · simp [hℓ1, ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)]
  · rw [hmutual t i j, ht i, ht j, hgedge i j hij]
    rw [ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1), pow_one, hζinv]
  · rw [hmutual t i j, ht i, ht j]
    have h0 : ℓ ((g i : F) * (((g j)⁻¹ : Fˣ) : F) + (g j : F) * (((g i)⁻¹ : Fˣ) : F)) = 0 := by
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hcases _).resolve_right (hgnon i j hij h1 h2)
    rw [h0, ZMod.val_zero, pow_zero]

private theorem false_of_charThree_diagonal_family {K F : Type*} [Field K] [CharZero K]
    [Field F] [Fintype F] [CharP F 3] {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hcardF : Fintype.card F = 3 ^ m) {ζ : K} (hζ_prim : IsPrimitiveRoot ζ 3) (hζ1 : ζ ≠ 1)
    (ℓ : F →+ ZMod 3) (hℓ1 : ℓ 1 = 1)
    (hmutual : ∀ {n : ℕ} (t : Fin n → Fˣ) (i j : Fin n),
      mutualBraiding (Matrix.of fun r s ↦
        ζ ^ (ℓ (((t r ^ 2 : Fˣ) : F) * (((t s ^ 2)⁻¹ : Fˣ) : F))).val) i j =
      ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
        ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val)
    (hdiag_sub : ∀ {n : ℕ} (t : Fin n → Fˣ), Function.Injective (fun i ↦ t i ^ 2) →
      ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
        ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) → False) :
    False := by
  classical
  have hζ0 : ζ ≠ 0 := hζ_prim.ne_zero (by decide)
  by_cases hhit1 : ∃ s : Fˣ, IsSquare s ∧ s ≠ 1 ∧ ℓ ((s : F) + ((s⁻¹ : Fˣ) : F)) = 1
  · obtain ⟨s, ⟨t₁, ht₁⟩, hs1, hℓs1⟩ := hhit1
    let t : Fin 2 → Fˣ := ![1, t₁]
    have htinj : Function.Injective (fun i : Fin 2 ↦ t i ^ 2) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hs1 (by simpa [t, sq, ← ht₁] using hij.symm)
      · exfalso; exact hs1 (by simpa [t, sq, ← ht₁] using hij)
      · rfl
    refine hdiag_sub t htinj ?_
    have h00 : (Matrix.of fun i j : Fin 2 ↦
        ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val) 0 0 = ζ := by
      simp [hℓ1, ZMod.val_one'' (by decide : (3 : ℕ) ≠ 1)]
    refine not_finite_diagonal_of_cartanA11_ne_sq_one (by simp [hℓ1]) ?_ ?_
    · intro hsq
      have hd := (hζ_prim.pow_eq_one_iff_dvd 2).mp (by rwa [h00] at hsq)
      exact absurd hd (by decide)
    · have hm01 := hmutual t 0 1
      rw [mutualBraiding_def] at hm01
      rw [h00, hm01]
      have harg : ((t 0 ^ 2 : Fˣ) : F) * (((t 1 ^ 2)⁻¹ : Fˣ) : F) +
          ((t 1 ^ 2 : Fˣ) : F) * (((t 0 ^ 2)⁻¹ : Fˣ) : F) = (s : F) + ((s⁻¹ : Fˣ) : F) := by
        simp [t, sq, ← ht₁, add_comm]
      rw [harg, hℓs1, ZMod.val_one'' (by decide : (3 : ℕ) ≠ 1), pow_one, ← pow_succ]
      exact hζ_prim.pow_eq_one
  · push Not at hhit1
    obtain ⟨s, hs_sq, hs1, hℓs_ne0⟩ :=
      exists_sq_ne_one_add_inv_ne_zero_charThree hm3 hcardF ℓ hℓ1
    have hℓs2 : ℓ ((s : F) + ((s⁻¹ : Fˣ) : F)) = 2 := by
      have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      rcases hcases (ℓ ((s : F) + ((s⁻¹ : Fˣ) : F))) with h0 | h1 | h2
      · exact absurd h0 hℓs_ne0
      · exact absurd h1 (hhit1 s hs_sq hs1)
      · exact h2
    have hord_ge3 : 3 ≤ orderOf s :=
      three_le_orderOf_of_isSquare_charThree hm_odd hcardF hs_sq hs1
    let adj : Fˣ → Fˣ → Prop := fun x y ↦
      ℓ ((x : F) * ((y⁻¹ : Fˣ) : F) + (y : F) * ((x⁻¹ : Fˣ) : F)) = 2
    have hsym : ∀ x y, adj x y → adj y x := fun x y h ↦ by simpa [adj, add_comm] using h
    let f : Fin (orderOf s) → Fˣ := fun i ↦ s ^ i.val
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hmod := pow_eq_pow_iff_modEq.mp hij
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact Fin.ext hmod
    have hfadj : ∀ i : Fin (orderOf s),
        adj (f i) (f ⟨(i.val + 1) % orderOf s, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
      have hstep : f ⟨(i.val + 1) % orderOf s, Nat.mod_lt _ (by omega)⟩ = f i * s := by
        dsimp [f]; rw [pow_mod_orderOf, pow_succ]
      have h1 : (f i : F) * (((f i * s)⁻¹ : Fˣ) : F) = ((s⁻¹ : Fˣ) : F) := by
        rw [← Units.val_mul, mul_inv_rev, mul_comm s⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      have h2 : ((f i * s : Fˣ) : F) * (((f i)⁻¹ : Fˣ) : F) = (s : F) := by
        rw [← Units.val_mul, mul_comm (f i), mul_assoc, mul_inv_cancel, mul_one]
      dsimp only [adj]; rw [hstep, h1, h2, add_comm]
      exact hℓs2
    have hfsq : ∀ i : Fin (orderOf s), IsSquare (f i) := fun i ↦ by
      obtain ⟨t₀, ht₀⟩ := hs_sq
      let n : ℕ := i.val
      exact ⟨t₀ ^ n, by change s ^ n = t₀ ^ n * t₀ ^ n; rw [ht₀, mul_pow]⟩
    let adjQ : {x : Fˣ // IsSquare x} → {x : Fˣ // IsSquare x} → Prop := fun x y ↦ adj x.1 y.1
    have hsymQ : ∀ x y, adjQ x y → adjQ y x := fun x y h ↦ hsym x.1 y.1 h
    let fQ : Fin (orderOf s) → {x : Fˣ // IsSquare x} := fun i ↦ ⟨f i, hfsq i⟩
    have hfQinj : Function.Injective fQ := fun i j h ↦ hfinj (congrArg Subtype.val h)
    obtain ⟨k, hk3, gQ, hgQinj, hgQedge, hgQnon⟩ :=
      exists_induced_cycle_of_cycle hsymQ hord_ge3 fQ hfQinj hfadj
    choose t ht using fun i : Fin k ↦ (gQ i).2
    have ht_sq : ∀ i : Fin k, t i ^ 2 = (gQ i).1 := fun i ↦ by rw [sq, ← ht i]
    have htinj : Function.Injective (fun i ↦ t i ^ 2) := fun i j hij ↦ by
      dsimp only at hij
      exact hgQinj (Subtype.ext (by rw [← ht_sq i, ← ht_sq j, hij]))
    refine hdiag_sub t htinj ?_
    have hζ2_eq_inv : ζ ^ 2 = ζ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hζ_prim.pow_eq_one]
    refine not_finite_diagonal_of_induced_cycle hk3 hζ0 hζ1 (fun i ↦ ?_)
        (fun i j hij ↦ ?_) (fun i j hij h1 h2 ↦ ?_)
    · simp [hℓ1, ZMod.val_one'' (by decide : (3 : ℕ) ≠ 1)]
    · rw [hmutual t i j, ht_sq i, ht_sq j, hgQedge i j hij]
      rw [show (2 : ZMod 3).val = 2 by decide, hζ2_eq_inv]
    · rw [hmutual t i j, ht_sq i, ht_sq j]
      let d : Fˣ := (gQ i).1 * ((gQ j).1)⁻¹
      have hd_sq : IsSquare d := by
        refine ⟨t i * (t j)⁻¹, ?_⟩
        rw [← sq, mul_pow, inv_pow, ht_sq i, ht_sq j]
      have hd_ne1 : d ≠ 1 := fun h1' ↦ hij (hgQinj (Subtype.ext (mul_inv_eq_one.mp h1')))
      have harg : ((gQ i).1 : F) * (((gQ j).1⁻¹ : Fˣ) : F) +
          ((gQ j).1 : F) * (((gQ i).1⁻¹ : Fˣ) : F) = (d : F) + ((d⁻¹ : Fˣ) : F) := by
        have hdinv : d⁻¹ = (gQ j).1 * ((gQ i).1)⁻¹ := by dsimp [d]; group
        rw [hdinv]; simp [d]
      have hne1 : ℓ ((gQ i).1 * (((gQ j).1⁻¹ : Fˣ) : F) +
          ((gQ j).1 : F) * (((gQ i).1⁻¹ : Fˣ) : F)) ≠ 1 := by
        rw [harg]; exact hhit1 d hd_sq hd_ne1
      have hne2 : ℓ ((gQ i).1 * (((gQ j).1⁻¹ : Fˣ) : F) +
          ((gQ j).1 : F) * (((gQ i).1⁻¹ : Fˣ) : F)) ≠ 2 := hgQnon i j hij h1 h2
      have h0 : ℓ ((gQ i).1 * (((gQ j).1⁻¹ : Fˣ) : F) +
          ((gQ j).1 : F) * (((gQ i).1⁻¹ : Fˣ) : F)) = 0 := by
        have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        rcases hcases _ with h0 | h1' | h2'
        · exact h0
        · exact absurd h1' hne1
        · exact absurd h2' hne2
      rw [h0, ZMod.val_zero, pow_zero]

private theorem false_of_primeSeven_diagonal_family {K F : Type*} [Field K] [CharZero K]
    [Field F] [Algebra (ZMod 7) F] {ζ : K} (hζ_prim : IsPrimitiveRoot ζ 7) (hζ1 : ζ ≠ 1)
    (ℓ : F →ₗ[ZMod 7] ZMod 7) (hℓ1 : ℓ 1 = 1)
    (hmutual : ∀ {n : ℕ} (t : Fin n → Fˣ) (i j : Fin n),
      mutualBraiding (Matrix.of fun r s ↦
        ζ ^ (ℓ (((t r ^ 2 : Fˣ) : F) * (((t s ^ 2)⁻¹ : Fˣ) : F))).val) i j =
      ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
        ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val)
    (hdiag_sub : ∀ {n : ℕ} (t : Fin n → Fˣ), Function.Injective (fun i ↦ t i ^ 2) →
      ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
        ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) → False) :
    False := by
  have hζ0 : ζ ≠ 0 := hζ_prim.ne_zero (by decide)
  have hℓ_alg : ∀ x : ZMod 7, ℓ (algebraMap (ZMod 7) F x) = x := fun x ↦ by
    have h := ℓ.map_smul x (1 : F)
    rw [Algebra.smul_def, mul_one, hℓ1, smul_eq_mul, mul_one] at h
    exact h
  let embU : (ZMod 7)ˣ →* Fˣ := Units.map (algebraMap (ZMod 7) F).toMonoidHom
  have hembU_inj : Function.Injective embU := by
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact fun u₁ u₂ h ↦
      Units.ext (RingHom.injective (algebraMap (ZMod 7) F) (congrArg Units.val h))
  let tZ : Fin 3 → (ZMod 7)ˣ :=
    ![1, ⟨3, 5, by decide, by decide⟩, ⟨2, 4, by decide, by decide⟩]
  let t : Fin 3 → Fˣ := fun i ↦ embU (tZ i)
  have htZ_inj : Function.Injective (fun i : Fin 3 ↦ tZ i ^ 2) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (congrArg Units.val hij) (by decide)
  have htinj : Function.Injective (fun i : Fin 3 ↦ t i ^ 2) := fun i j hij ↦
    htZ_inj (hembU_inj (by simpa [t, map_pow] using hij))
  refine hdiag_sub t htinj ?_
  have hζ6_eq_inv : ζ ^ 6 = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hζ_prim.pow_eq_one]
  refine not_finite_diagonal_of_induced_cycle (le_refl 3) hζ0 hζ1 (fun i ↦ ?_)
      (fun i j hij ↦ ?_) (fun i j hij h1 h2 ↦ ?_)
  · simp [hℓ1, ZMod.val_one'' (by decide : (7 : ℕ) ≠ 1)]
  · rw [hmutual t i j]
    have hval : ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
        ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F)) = 6 := by
      have hcast : ((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
          ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F) =
          algebraMap (ZMod 7) F (((tZ i ^ 2 : (ZMod 7)ˣ) : ZMod 7) *
            (((tZ j ^ 2)⁻¹ : (ZMod 7)ˣ) : ZMod 7) +
            ((tZ j ^ 2 : (ZMod 7)ˣ) : ZMod 7) * (((tZ i ^ 2)⁻¹ : (ZMod 7)ˣ) : ZMod 7)) := by
        simp [t, embU, map_add, map_mul, map_pow]
      rw [hcast, hℓ_alg]
      have hne : i ≠ j := by
        intro h; subst h; rcases hij with h | h <;> fin_cases i <;> simp at h
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    rw [hval, show (6 : ZMod 7).val = 6 by decide, hζ6_eq_inv]
  · exfalso
    fin_cases i <;> fin_cases j <;> simp at hij h1 h2

private theorem false_of_primeGeEleven_diagonal_family {K F : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp11 : 11 ≤ p)
    [Field F] [Algebra (ZMod p) F] {ζ : K} (hζ_prim : IsPrimitiveRoot ζ p)
    (ℓ : F →ₗ[ZMod p] ZMod p) (hℓ1 : ℓ 1 = 1)
    (hmutual : ∀ {n : ℕ} (t : Fin n → Fˣ) (i j : Fin n),
      mutualBraiding (Matrix.of fun r s ↦
        ζ ^ (ℓ (((t r ^ 2 : Fˣ) : F) * (((t s ^ 2)⁻¹ : Fˣ) : F))).val) i j =
      ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
        ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val)
    (hdiag_sub : ∀ {n : ℕ} (t : Fin n → Fˣ), Function.Injective (fun i ↦ t i ^ 2) →
      ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
        ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) → False) :
    False := by
  have hℓ_alg : ∀ x : ZMod p, ℓ (algebraMap (ZMod p) F x) = x := fun x ↦ by
    have h := ℓ.map_smul x (1 : F)
    rw [Algebra.smul_def, mul_one, hℓ1, smul_eq_mul, mul_one] at h
    exact h
  let embU : (ZMod p)ˣ →* Fˣ := Units.map (algebraMap (ZMod p) F).toMonoidHom
  have hembU_inj : Function.Injective embU := fun u₁ u₂ h ↦
    Units.ext (RingHom.injective (algebraMap (ZMod p) F) (congrArg Units.val h))
  obtain ⟨sZ, a0, vZ, ⟨tZ1, htZ1⟩, hsZ_ne1, hvZ_eq, ha1, ha_le, ha_eq⟩ :=
    exists_rankTwo_param_of_prime_mod_four_eq_three hp4 hp11
  let t : Fin 2 → Fˣ := ![1, embU tZ1]
  have htinj : Function.Injective (fun i : Fin 2 ↦ t i ^ 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1 : embU (tZ1 ^ 2) = embU 1 := by simpa [t, map_pow, map_one] using hij.symm
      exact hsZ_ne1 (by rw [htZ1, ← sq]; exact hembU_inj h1)
    · exfalso
      have h1 : embU (tZ1 ^ 2) = embU 1 := by simpa [t, map_pow, map_one] using hij
      exact hsZ_ne1 (by rw [htZ1, ← sq]; exact hembU_inj h1)
    · rfl
  refine hdiag_sub t htinj ?_
  have hv1 : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  refine not_finite_diagonal_of_rankTwo_rootVector hζ_prim (by simp [hℓ1, hv1]) (by simp [hℓ1, hv1])
    ?_ ha1 ha_le ha_eq
  rw [hmutual t 0 1]
  have harg : ((t 0 ^ 2 : Fˣ) : F) * (((t 1 ^ 2)⁻¹ : Fˣ) : F) +
      ((t 1 ^ 2 : Fˣ) : F) * (((t 0 ^ 2)⁻¹ : Fˣ) : F) = algebraMap (ZMod p) F vZ := by
    have hs_sq : tZ1 ^ 2 = sZ := by rw [sq, ← htZ1]
    have hval1 : embU tZ1 ^ 2 = embU sZ := by rw [← map_pow, hs_sq]
    change ((1 ^ 2 : Fˣ) : F) * (((embU tZ1 ^ 2)⁻¹ : Fˣ) : F) +
      ((embU tZ1 ^ 2 : Fˣ) : F) * (((1 ^ 2)⁻¹ : Fˣ) : F) = _
    rw [one_pow, inv_one, Units.val_one, one_mul, mul_one, hval1, ← map_inv]
    change algebraMap (ZMod p) F ((sZ⁻¹ : (ZMod p)ˣ) : ZMod p) +
      algebraMap (ZMod p) F (sZ : ZMod p) = _
    rw [← map_add, add_comm, hvZ_eq]
  rw [harg, hℓ_alg]

end DiagonalCaseDispatches

/-! ### 3. $\mathrm{SL}_2(\mathbb{F}_q)$ Unipotent Structure and Diagonal Collapse -/

section SL2UnipotentCollapse

private def transv {F : Type*} [CommRing F] (x : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1,
   by simp [Matrix.det_fin_two]⟩

private def diagMat {F : Type*} [CommRing F] (t : Fˣ) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (t : F) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => ((t⁻¹ : Fˣ) : F),
   by simp [Matrix.det_fin_two]⟩

private lemma transv_zero {F : Type*} [CommRing F] : transv (0 : F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transv]

private lemma transv_mul {F : Type*} [CommRing F] (x y : F) :
    transv x * transv y = transv (x + y) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [transv, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma transv_pow {F : Type*} [CommRing F] (x : F) (n : ℕ) :
    transv x ^ n = transv ((n : F) * x) := by
  induction n with
  | zero => simp [transv_zero]
  | succ n ih =>
    rw [pow_succ, ih, transv_mul, Nat.cast_succ]
    congr 1; ring

private lemma transv_inv {F : Type*} [CommRing F] (x : F) : (transv x)⁻¹ = transv (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [transv_mul, add_neg_cancel, transv_zero])

private lemma transv_injective {F : Type*} [CommRing F] :
    Function.Injective (transv (F := F)) := fun x y h ↦ by
  simpa [transv] using congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) h

private lemma conjAct_diagMat_transv {F : Type*} [Field F] (t : Fˣ) (x : F) :
    conjAct (diagMat t) (transv x) = transv ((t : F) ^ 2 * x) := by
  rw [conjAct_apply]
  apply mul_inv_eq_iff_eq_mul.mpr
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j
  · simp [diagMat, transv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, diagMat, transv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, mul_zero, add_zero, zero_add, mul_one]
    have hinv : (t : F) * ((t⁻¹ : Fˣ) : F) = 1 := t.mul_inv
    linear_combination -((t : F) * x) * hinv
  · simp [diagMat, transv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [diagMat, transv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_conj_eq_transv {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {u : Matrix.SpecialLinearGroup (Fin 2) F} (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1) :
    ∃ (P : Matrix.SpecialLinearGroup (Fin 2) F) (a : Fˣ), conjAct P⁻¹ u = transv (a : F) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := (isPUnipotentElem_iff_exists_pow_eq_one (p := p) (u := u)).mp hu
  have hdet_u : u.1 0 0 * u.1 1 1 - u.1 0 1 * u.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact u.2
  have htr : u.1 0 0 + u.1 1 1 = 2 := by
    have hpow0 : (u.1 - 1) ^ p ^ k = 0 := by
      have hcomm : Commute u.1 (-1 : Matrix (Fin 2) (Fin 2) F) :=
        Commute.neg_right (Commute.one_right _)
      obtain ⟨rM, hrM⟩ := hcomm.exists_add_pow_prime_pow_eq hp k
      have hpM : (p : Matrix (Fin 2) (Fin 2) F) = 0 := by
        ext i j; simp [Matrix.natCast_apply]
      rw [sub_eq_add_neg, hrM, hpM, zero_mul, zero_mul, zero_mul, add_zero]
      have hupow : u.1 ^ p ^ k = 1 := by
        have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1) hk
        simpa [Matrix.SpecialLinearGroup.coe_pow] using this
      rw [hupow]
      by_cases hp2 : p = 2
      · subst hp2
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have h11 : (1 : F) + 1 = 0 := by linear_combination h2
        have hneg1 : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> linear_combination -h2
        rw [hneg1, one_pow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h11]
      · have hodd : Odd (p ^ k) := Odd.pow (hp.odd_of_ne_two hp2)
        rw [Odd.neg_one_pow hodd, add_neg_cancel]
    have hdet0 : (u.1 - 1).det = 0 := by
      have h := congrArg Matrix.det hpow0
      rw [Matrix.det_pow, Matrix.det_zero] at h
      exact eq_zero_of_pow_eq_zero h
    rw [Matrix.det_fin_two] at hdet0
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hdet0
    linear_combination hdet_u - hdet0
  by_cases hc0 : u.1 1 0 = 0
  · have ha1 : u.1 0 0 = 1 := by
      have hsq : (u.1 0 0 - 1) ^ 2 = 0 := by
        linear_combination u.1 0 0 * htr - hdet_u - u.1 0 1 * hc0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hd1 : u.1 1 1 = 1 := by linear_combination htr - ha1
    have hb0 : u.1 0 1 ≠ 0 := fun h0 ↦ hu1 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc0, h0])
    refine ⟨1, Units.mk0 (u.1 0 1) hb0, ?_⟩
    rw [inv_one, conjAct_apply, inv_one, one_mul, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [transv, ha1, hd1, hc0]
  · let P : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => u.1 0 0 - 1 | 0, 1 => -(u.1 1 0)⁻¹ | 1, 0 => u.1 1 0 | 1, 1 => 0,
       by simp [Matrix.det_fin_two, hc0]⟩
    refine ⟨P, Units.mk0 (-(u.1 1 0)⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc0)), ?_⟩
    rw [conjAct_apply, inv_inv, mul_assoc]
    apply inv_mul_eq_iff_eq_mul.mpr
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [P, transv, Units.val_mk0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one]
    · linear_combination u.1 0 0 * htr - hdet_u
    · ring
    · linear_combination u.1 1 0 * htr
    · ring

private lemma centralizer_transv_comm {F : Type*} [Field F] (a : Fˣ)
    (c₁ c₂ : Subgroup.centralizer ({transv (a : F)} : Set (Matrix.SpecialLinearGroup (Fin 2) F))) :
    c₁ * c₂ = c₂ * c₁ := by
  have hshape : ∀ c : Subgroup.centralizer ({transv (a : F)} :
      Set (Matrix.SpecialLinearGroup (Fin 2) F)),
      c.1.1 1 0 = 0 ∧ c.1.1 0 0 = c.1.1 1 1 := fun c ↦ by
    have hcomm : transv (a : F) * c.1 = c.1 * transv (a : F) :=
      Subgroup.mem_centralizer_iff.mp c.2 (transv (a : F)) rfl
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) hcomm
    have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) hcomm
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00 h01
    simp only [transv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, one_mul, mul_one,
      mul_zero, add_zero] at h00 h01
    have hc10 : c.1.1 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h00 : (a : F) * c.1.1 1 0 = 0)).resolve_left a.ne_zero
    have hdiag : c.1.1 0 0 = c.1.1 1 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h01 :
        (a : F) * (c.1.1 0 0 - c.1.1 1 1) = 0)).resolve_left a.ne_zero)
    exact ⟨hc10, hdiag⟩
  obtain ⟨h10₁, hd₁⟩ := hshape c₁
  obtain ⟨h10₂, hd₂⟩ := hshape c₂
  apply Subtype.ext
  ext i j
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10₁, h10₂, hd₁, hd₂] <;> ring

private lemma exists_scalar_char_of_irreducible_comm {K G W : Type*} [Field K] [IsAlgClosed K]
    [Group G] [AddCommGroup W] [Module K W] [Module.Finite K W] {g : G}
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hcomm : ∀ c₁ c₂ : Subgroup.centralizer ({g} : Set G), c₁ * c₂ = c₂ * c₁) :
    ∃ χ : Subgroup.centralizer ({g} : Set G) →* Kˣ,
      ∀ (c : Subgroup.centralizer ({g} : Set G)) (w : W), ρ c w = (χ c : K) • w := by
  have _ : Nontrivial W := hirr.1
  have hex : ∀ c : Subgroup.centralizer ({g} : Set G),
      ∃ r : K, ∀ w : W, ρ c w = r • w := fun c ↦ by
    obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (ρ c).toLinearMap
    let E : Submodule K W := Module.End.eigenspace (ρ c).toLinearMap r
    have hEne : E ≠ ⊥ := hr
    have hEinv : ∀ (d : Subgroup.centralizer ({g} : Set G)) {w : W}, w ∈ E → ρ d w ∈ E := by
      intro d w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      change ρ c (ρ d w) = r • ρ d w
      have hcd : ρ c (ρ d w) = ρ d (ρ c w) := by
        calc ρ c (ρ d w) = (ρ (c * d)) w := by rw [map_mul]; rfl
          _ = (ρ (d * c)) w := by rw [hcomm c d]
          _ = ρ d (ρ c w) := by rw [map_mul]; rfl
      rw [hcd, show ρ c w = r • w from hw, map_smul]
    have hEtop : E = ⊤ := (hirr.2 E hEinv).resolve_left hEne
    refine ⟨r, fun w ↦ ?_⟩
    have hw : w ∈ E := hEtop ▸ Submodule.mem_top
    simpa [E, Module.End.mem_eigenspace_iff] using hw
  choose f hf using hex
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hf_one : f 1 = 1 := by
    have h := hf 1 w₀
    rw [map_one] at h
    change w₀ = f 1 • w₀ at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, one_smul, ← h, sub_self])).resolve_right hw₀)
  have hf_mul : ∀ c₁ c₂, f (c₁ * c₂) = f c₁ * f c₂ := fun c₁ c₂ ↦ by
    have h1 := hf (c₁ * c₂) w₀
    rw [map_mul] at h1
    change ρ c₁ (ρ c₂ w₀) = f (c₁ * c₂) • w₀ at h1
    rw [hf c₂ w₀, map_smul, hf c₁ w₀, smul_smul, mul_comm (f c₂) (f c₁)] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, ← h1, sub_self])).resolve_right hw₀)
  have hf_ne0 : ∀ c, f c ≠ 0 := fun c h0 ↦ by
    have h := hf_mul c c⁻¹
    rw [mul_inv_cancel, hf_one, h0, zero_mul] at h
    exact one_ne_zero h
  refine ⟨{ toFun := fun c ↦ Units.mk0 (f c) (hf_ne0 c)
            map_one' := Units.ext hf_one
            map_mul' := fun c₁ c₂ ↦ Units.ext (hf_mul c₁ c₂) },
          fun c w ↦ hf c w⟩

private theorem not_finite_inducedYD_sl2_transv.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] [CharP F p]
    (hcardF : Fintype.card F = p ^ m)
    (a : Fˣ)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer ({transv (a : F)} :
      Set (Matrix.SpecialLinearGroup (Fin 2) F)) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) F) (transv (a : F)) ρ)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have _ : Nontrivial W := hirr.1
  have hord_transv : orderOf (transv (a : F)) = p := by
    refine orderOf_eq_prime ?_ ?_
    · rw [transv_pow, CharP.cast_eq_zero F p, zero_mul, transv_zero]
    · intro h1
      have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) h1
      simp [transv] at h01
  by_cases hcaseA : Odd p ∧ p ^ m % 4 = 1
  · have hsq_neg1 : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcardF]; omega
    obtain ⟨t, ht⟩ := hsq_neg1
    have ht0 : t ≠ 0 :=
      fun h0 ↦ neg_ne_zero.mpr (one_ne_zero (α := F)) (by rw [ht, h0, mul_zero])
    let tU : Fˣ := Units.mk0 t ht0
    have hreal : ∃ g : Matrix.SpecialLinearGroup (Fin 2) F,
        conjAct g (transv (a : F)) = (transv (a : F))⁻¹ :=
      ⟨diagMat tU, by
        rw [conjAct_diagMat_transv, transv_inv, sq]
        change transv (t * t * (a : F)) = _
        rw [← ht, neg_one_mul]⟩
    have hne1 : transv (a : F) ≠ 1 := fun h1 ↦ by
      have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) h1
      simp [transv] at this
    exact not_finite_inducedYDModule_of_odd_orderOf_real hne1
      (by rw [hord_transv]; exact hcaseA.1) hreal ρ
  · obtain ⟨χ, hχ⟩ := exists_scalar_char_of_irreducible_comm ρ hirr (centralizer_transv_comm a)
    let transvC : F → Subgroup.centralizer ({transv (a : F)} :
        Set (Matrix.SpecialLinearGroup (Fin 2) F)) := fun x ↦
      ⟨transv ((a : F) * x), Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm, transv_mul, transv_mul, add_comm]⟩
    have htransvC_add : ∀ x y : F, transvC (x + y) = transvC x * transvC y := fun x y ↦
      Subtype.ext (by simp [transvC, mul_add, transv_mul])
    have htransvC_pow : ∀ (x : F) (n : ℕ), transvC x ^ n = transvC ((n : F) * x) := fun x n ↦
      Subtype.ext (by
        simp only [Subgroup.coe_pow, transvC, transv_pow]
        congr 1; ring)
    let φ : F → Kˣ := fun x ↦ χ (transvC x)
    have hφ_add : ∀ x y : F, φ (x + y) = φ x * φ y := fun x y ↦ by
      simp [φ, htransvC_add, map_mul]
    have hφ_pow_p : ∀ x : F, (φ x : K) ^ p = 1 := fun x ↦ by
      have hp1 : transvC x ^ p = 1 := by
        rw [htransvC_pow, CharP.cast_eq_zero F p, zero_mul]
        exact Subtype.ext (by simp [transvC, transv_zero])
      have h := congrArg (fun c ↦ (χ c : K)) hp1
      simpa [φ, map_pow] using h
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    let x₀ : conjClass (Matrix.SpecialLinearGroup (Fin 2) F) (transv (a : F)) :=
      ⟨transv (a : F), self_mem_conjClass _⟩
    let v₀ : InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) F) (transv (a : F)) ρ :=
      InducedYDModule.single ρ x₀ w₀
    have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K _ _ (transv (a : F)) :=
      InducedYDModule.single_mem_weightSpace x₀ w₀
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
      hw₀ (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
    have htransv_smul_v₀ : ∀ x : F,
        MonoidAlgebra.single (transv ((a : F) * x)) (1 : K) • v₀ = (φ x : K) • v₀ := fun x ↦ by
      rw [InducedYDModule.single_one_smul_single]
      have hact : conjAct (transv ((a : F) * x)) (transv (a : F)) = transv (a : F) := by
        rw [conjAct_apply, transv_mul, transv_inv, transv_mul]
        congr 1; ring
      have hcoc : conjActionCocycle (transv (a : F)) (transv ((a : F) * x)) x₀ = transvC x := by
        apply Subtype.ext
        rw [conjActionCocycle_coe, show (⟨conjAct (transv ((a : F) * x)) x₀.1, _⟩ :
            conjClass _ _) = x₀ from Subtype.ext hact, conjSection_self, inv_one, one_mul, mul_one]
      rw [show (⟨conjAct (transv ((a : F) * x)) x₀.1, _⟩ : conjClass _ _) = x₀ from
          Subtype.ext hact, hcoc, hχ]
      exact (InducedYDModule.lsingle ρ x₀).map_smul _ _
    let ζ : K := (φ 1 : K)
    by_cases hζ1 : ζ = 1
    · refine not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne ?_
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hv₀_wt]
      have h1 := htransv_smul_v₀ 1
      rw [mul_one] at h1
      rw [h1, show (φ 1 : K) = 1 from hζ1, one_smul]
    · have hφ1_ne : φ 1 ≠ 1 := fun h ↦ hζ1 (congrArg Units.val h)
      have hφ1_p : (φ 1) ^ p = 1 :=
        Units.ext (by simpa [Units.val_pow_eq_pow_val] using hφ_pow_p 1)
      have hφ1_ord : orderOf (φ 1) = p := orderOf_eq_prime hφ1_p hφ1_ne
      have hζ_pow_eq : ∀ i j : ℕ, ζ ^ i = ζ ^ j ↔ i ≡ j [MOD p] := fun i j ↦ by
        rw [← hφ1_ord, ← pow_eq_pow_iff_modEq (x := φ 1)]
        exact ⟨fun h ↦ Units.ext (by simpa [ζ] using h),
          fun h ↦ by simpa [ζ] using congrArg Units.val h⟩
      have hζ_prim : IsPrimitiveRoot ζ p := by
        refine ⟨hφ_pow_p 1, fun l hl ↦ ?_⟩
        have h1 : (φ 1) ^ l = 1 := Units.ext (by simpa [ζ] using hl)
        have hd := orderOf_dvd_of_pow_eq_one h1
        rwa [hφ1_ord] at hd
      have hζ0 : ζ ≠ 0 := hζ_prim.ne_zero hp_prime.ne_zero
      have hφ_ex : ∀ x : F, ∃ k < p, ζ ^ k = (φ x : K) := fun x ↦
        hζ_prim.eq_pow_of_pow_eq_one (hφ_pow_p x)
      choose exp hexp_lt hexp_eq using hφ_ex
      have hℓ_add : ∀ x y : F, ((exp (x + y) : ℕ) : ZMod p) =
          ((exp x : ℕ) : ZMod p) + ((exp y : ℕ) : ZMod p) := fun x y ↦ by
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
        have hpow : ζ ^ exp (x + y) = ζ ^ (exp x + exp y) := by
          rw [pow_add, hexp_eq, hexp_eq, hexp_eq, hφ_add, Units.val_mul]
        exact (hζ_pow_eq _ _).mp hpow
      have hℓ_smul : ∀ (r : ZMod p) (x : F), ((exp (r • x) : ℕ) : ZMod p) =
          r * ((exp x : ℕ) : ZMod p) := fun r x ↦ by
        have hnat : ∀ (n : ℕ), ((exp ((n : F) * x) : ℕ) : ZMod p) =
            (n : ZMod p) * ((exp x : ℕ) : ZMod p) := fun n ↦ by
          induction n with
          | zero =>
            have h0 : exp 0 = 0 := by
              have h1 : ζ ^ exp 0 = 1 := by
                rw [hexp_eq 0]
                have hφ0 : φ 0 = 1 := by
                  have h := hφ_add 0 0
                  rw [add_zero] at h
                  exact mul_left_cancel (by rw [mul_one]; exact h.symm)
                rw [hφ0, Units.val_one]
              have hd := (hζ_prim.pow_eq_one_iff_dvd _).mp h1
              exact Nat.eq_zero_of_dvd_of_lt hd (hexp_lt 0)
            simp [h0]
          | succ n ih =>
            rw [Nat.cast_succ, add_mul, one_mul, hℓ_add, ih, Nat.cast_succ, add_mul, one_mul]
        have hsmul : r • x = ((r.val : ℕ) : F) * x := by
          rw [Algebra.smul_def]
          congr 1
          rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]
        rw [hsmul, hnat, ZMod.natCast_zmod_val]
      let ℓ : F →ₗ[ZMod p] ZMod p :=
        { toFun := fun x ↦ ((exp x : ℕ) : ZMod p)
          map_add' := hℓ_add
          map_smul' := fun r x ↦ by simpa using hℓ_smul r x }
      have hℓ_pow : ∀ x : F, (φ x : K) = ζ ^ (ℓ x).val := fun x ↦ by
        have hval : (ℓ x).val = exp x := ZMod.val_natCast_of_lt (hexp_lt x)
        rw [hval, hexp_eq]
      have hℓ1 : ℓ 1 = 1 := by
        have h1 : ζ ^ (ℓ 1).val = ζ ^ 1 := by rw [← hℓ_pow 1, pow_one]
        have hmod := (hζ_pow_eq _ _).mp h1
        have hlt : (ℓ 1).val < p := ZMod.val_lt _
        have heq : (ℓ 1).val = 1 := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp_prime.one_lt] at hmod
          exact hmod
        rw [← ZMod.natCast_zmod_val (ℓ 1), heq, Nat.cast_one]
      have hdiag_sub : ∀ {n : ℕ} (t : Fin n → Fˣ),
          Function.Injective (fun i ↦ t i ^ 2) →
          ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
            ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) →
          ¬ Module.Finite K (BraidedNicholsAlgebra K
            (InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) F) (transv (a : F)) ρ)) := by
        intro n t htinj hinf
        let q : Matrix (Fin n) (Fin n) K :=
          Matrix.of fun i j ↦ ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val
        let s : Fin n → Fˣ := fun i ↦ t i ^ 2
        let e : Fin n →
            InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) F) (transv (a : F)) ρ :=
          fun i ↦ MonoidAlgebra.single (diagMat (t i)) (1 : K) • v₀
        have he_wt : ∀ i : Fin n,
            e i ∈ TauCeti.Comodule.weightSpace K _ _ (transv ((a : F) * (s i : F))) := by
          intro i
          have h := ydAct_mem_weightSpace (diagMat (t i)) (transv (a : F)) hv₀_wt
          rw [conjAct_diagMat_transv] at h
          have heq : (t i : F) ^ 2 * (a : F) = (a : F) * (s i : F) := by
            dsimp [s]; rw [mul_comm]
          rwa [heq] at h
        have he_ne : ∀ i : Fin n, e i ≠ 0 := fun i h0 ↦
          hv₀_ne ((ydActEquiv K _ _ (diagMat (t i))).injective (by simpa [e] using h0))
        have hli : LinearIndependent K e := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have hpj := congrArg
            (TauCeti.Comodule.weightProj K _ _ (transv ((a : F) * (s i : F)))) hc
          rw [map_sum, map_zero] at hpj
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
              rw [map_smul, TauCeti.Comodule.weightProj_of_mem_of_ne _ (he_wt j), smul_zero]
              intro heq
              apply hji
              have hmul := transv_injective heq
              have hsq : (s i : F) = (s j : F) := mul_left_cancel₀ a.ne_zero hmul
              exact (htinj (Units.ext hsq)).symm)
            (fun h ↦ False.elim (h (Finset.mem_univ i))),
            map_smul, TauCeti.Comodule.weightProj_of_mem (he_wt i)] at hpj
          exact (smul_eq_zero.mp hpj).resolve_right (he_ne i)
        have hbraid : ∀ i j : Fin n,
            BraidedVectorSpace.braid (e i ⊗ₜ[K] e j) = q i j • (e j ⊗ₜ[K] e i) := fun i j ↦ by
          rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace (he_wt i)]
          have hconj : transv ((a : F) * (s i : F)) * diagMat (t j) =
              diagMat (t j) * transv ((a : F) * ((s i : F) * (((s j)⁻¹ : Fˣ) : F))) := by
            have hinv : (diagMat (t j))⁻¹ = diagMat (t j)⁻¹ := by
              apply inv_eq_of_mul_eq_one_right
              ext r' s'
              rw [Matrix.SpecialLinearGroup.coe_mul]
              fin_cases r' <;> fin_cases s' <;>
                simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]
            have h := conjAct_diagMat_transv (t j)⁻¹ ((a : F) * (s i : F))
            rw [conjAct_apply, ← hinv, inv_inv, mul_assoc] at h
            have hmul := eq_mul_of_inv_mul_eq h
            rw [hmul]
            congr 2
            dsimp [s]
            rw [← Units.val_pow_eq_pow_val, inv_pow]
            ring
          have hact :
              MonoidAlgebra.single (transv ((a : F) * (s i : F))) (1 : K) • e j =
                q i j • e j := by
            dsimp only [e]
            have hsplit : MonoidAlgebra.single (diagMat (t j)) (1 : K) *
                MonoidAlgebra.single (transv ((a : F) * ((s i : F) * (((s j)⁻¹ : Fˣ) : F)))) 1 =
                MonoidAlgebra.single (transv ((a : F) * (s i : F)) * diagMat (t j)) 1 := by
              rw [MonoidAlgebra.single_mul_single, one_mul, hconj]
            rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, ← hsplit, mul_smul,
              htransv_smul_v₀, single_one_smul_smul, hℓ_pow]
            rfl
          rw [hact, TensorProduct.smul_tmul']
        exact not_finite_of_diagonal_family hli q
          (fun i j ↦ by simp only [q, Matrix.of_apply]; exact pow_ne_zero _ hζ0) hbraid hinf
      have hmutual : ∀ {n : ℕ} (t : Fin n → Fˣ) (i j : Fin n),
          mutualBraiding (Matrix.of fun r s ↦
            ζ ^ (ℓ (((t r ^ 2 : Fˣ) : F) * (((t s ^ 2)⁻¹ : Fˣ) : F))).val) i j =
          ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F) +
            ((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val := by
        intro n t i j
        rw [mutualBraiding_def]
        simp only [Matrix.of_apply, ← pow_add, map_add]
        have hmod : (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val +
            (ℓ (((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val ≡
            (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F)) +
              ℓ (((t j ^ 2 : Fˣ) : F) * (((t i ^ 2)⁻¹ : Fˣ) : F))).val [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp
        exact (hζ_pow_eq _ _).mpr hmod
      intro hfin
      have hdiag_false : ∀ {n : ℕ} (t : Fin n → Fˣ),
          Function.Injective (fun i ↦ t i ^ 2) →
          ¬ Module.Finite K (NicholsAlgebra (Matrix.of fun i j ↦
            ζ ^ (ℓ (((t i ^ 2 : Fˣ) : F) * (((t j ^ 2)⁻¹ : Fˣ) : F))).val)) → False :=
        fun t ht hinf ↦ hdiag_sub t ht hinf hfin
      by_cases hp2 : p = 2
      · subst hp2
        exact false_of_charTwo_diagonal_family hp.2.1 hcardF hp.four_le hζ_prim hζ1
          ℓ.toAddMonoidHom hℓ1 hmutual hdiag_false
      · have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
        have hp4 : p % 4 = 3 := by
          have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨r, rfl⟩; omega
          rcases hpmod with h1 | h3
          · exfalso
            exact hcaseA ⟨hp_odd, by rw [Nat.pow_mod, h1, one_pow]; norm_num⟩
          · exact h3
        have hm_odd : Odd m := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
          · exfalso
            have hpm : p ^ (k + k) % 4 = 1 := by
              rw [← two_mul, pow_mul, Nat.pow_mod, sq, Nat.mul_mod, hp4]; norm_num
            exact hcaseA ⟨hp_odd, hpm⟩
          · exact hodd
        by_cases hp3 : p = 3
        · subst hp3
          have hm3 : 3 ≤ m := by
            rcases hm_odd with ⟨k, rfl⟩
            by_contra hlt
            have hm_eq : 2 * k + 1 = 1 := by omega
            exact hp.2.2.2 (by rw [hm_eq, pow_one])
          exact false_of_charThree_diagonal_family hm_odd hm3 hcardF hζ_prim hζ1
            ℓ.toAddMonoidHom hℓ1 hmutual hdiag_false
        · by_cases hp7 : p = 7
          · subst hp7
            exact false_of_primeSeven_diagonal_family hζ_prim hζ1 ℓ hℓ1 hmutual hdiag_false
          · have hp11 : 11 ≤ p := by
              by_contra hlt
              have hcases : p = 3 ∨ p = 7 := by omega
              rcases hcases with rfl | rfl <;> contradiction
            exact false_of_primeGeEleven_diagonal_family hp4 hp11 hζ_prim ℓ hℓ1 hmutual hdiag_false

/-- standard Lean axioms $p$-unipotent Nichols algebra collapse for
$\mathrm{SL}_2(\mathbb{F}_{p^m})$
whenever $p^m \notin \{2, 3\}$. -/
theorem not_finite_inducedYD_sl2_unipotent.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {u : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)}
    (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({u} : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) u ρ)) := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  let _ : CharP (GaloisField p m) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p m) p).mp inferInstance
  have hm1 : 1 ≤ m := hp.2.1
  have hcardF : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
  obtain ⟨P, a, hPa⟩ := exists_conj_eq_transv hu hu1
  let e : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) := MulAut.conj P⁻¹
  have heu : e u = transv (a : GaloisField p m) := hPa
  let ρ' : Subgroup.centralizer ({e u} :
      Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W) :=
    ρ.comp (centralizerSymmMulEquiv e u)
  have hirr' : IsIrreducibleCentralizerRep ρ' := by
    refine ⟨hirr.1, fun S hS ↦ hirr.2 S fun c w hw ↦ ?_⟩
    let c' : Subgroup.centralizer ({e u} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) :=
      ⟨e c.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm, ← map_mul, ← map_mul,
          Subgroup.mem_centralizer_iff.mp c.2 u rfl]⟩
    have hc : centralizerSymmMulEquiv e u c' = c := Subtype.ext (e.symm_apply_apply c.1)
    simpa [ρ', hc] using hS c' hw
  have htr : ∀ (v : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)),
      v = transv (a : GaloisField p m) →
      ∀ (ρ₁ : Subgroup.centralizer ({v} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W)),
      IsIrreducibleCentralizerRep ρ₁ →
      ¬ Module.Finite K (BraidedNicholsAlgebra K
        (InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) v ρ₁)) := by
    rintro _ rfl ρ₁ hirr₁
    exact not_finite_inducedYD_sl2_transv K p m hp (GaloisField p m) hcardF a W ρ₁ hirr₁
  rw [finite_inducedYDModule_of_mulEquiv_iff e u ρ]
  exact htr (e u) heu ρ' hirr'

end SL2UnipotentCollapse

/-! ### 4. $\mathrm{PSL}_2(\mathbb{F}_q)$ Reduction from $\mathrm{SL}_2(\mathbb{F}_q)$ -/

section PSL2Reduction

private def centralizerHom {G H : Type*} [Group G] [Group H] (π : G →* H) (g : G) :
    Subgroup.centralizer ({g} : Set G) →* Subgroup.centralizer ({π g} : Set H) where
  toFun c := ⟨π c.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
    rw [Set.mem_singleton_iff.mp hm, ← map_mul, ← map_mul,
      Subgroup.mem_centralizer_iff.mp c.2 g rfl]⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' a b := Subtype.ext (map_mul π a.1 b.1)

private theorem not_finite_inducedYD_of_hom_inj_conjClass.{u}
    {K : Type u} [Field K] {G H : Type*} [Group G] [Group H]
    (π : G →* H) (g : G) (hf_inj : Function.Injective (conjClassMapHom π g))
    {W : Type u} [AddCommGroup W] [Module K W]
    (ρ : Subgroup.centralizer ({π g} : Set H) →* (W ≃ₗ[K] W))
    (hinf : ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K G g (ρ.comp (centralizerHom π g))))) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K H (π g) ρ)) := by
  let f : conjClass G g →◃ conjClass H (π g) := conjClassMapHom π g
  let gaugeC : conjClass G g → Subgroup.centralizer ({π g} : Set H) := fun x ↦
    ⟨(conjSection H (π g) (f x))⁻¹ * π (conjSection G g x),
      Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        exact ((conjAct_eq_self_iff_commute _ _).mp (by
          rw [conjAct_mul_left, show conjAct (π (conjSection G g x)) (π g) = (f x).1 by
            rw [conjAct_apply, ← map_inv, ← map_mul, ← map_mul, ← conjAct_apply, conjSection_spec]
            rfl,
            ← conjSection_spec (π g) (f x), conjAct_inv_cancel])).symm⟩
  refine not_finite_of_injective_braided
    (RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge
      (q := conjCocycle (ρ.comp (centralizerHom π g))) (q' := conjCocycle ρ) f
      (fun x ↦ (ρ (gaugeC x)).toLinearMap) fun x y w ↦ ?_)
    (RackModuleBraidedSpace.mapShelfGauge_injective hf_inj
      (fun x ↦ (ρ (gaugeC x)).injective) _ _) hinf
  have hc : conjCocycleAux (π g) (f x) (f y) * gaugeC y =
      gaugeC (x ◃ y) * centralizerHom π g (conjCocycleAux g x y) := Subtype.ext (by
    have hfx : (f x : H) = π x.1 := rfl
    have hact : f x ◃ f y = f (x ◃ y) := f.map_act.symm
    simp only [Subgroup.coe_mul, conjCocycleAux_coe, gaugeC, centralizerHom, MonoidHom.coe_mk,
      OneHom.coe_mk, map_mul, map_inv, hfx, hact]
    group)
  simpa only [conjCocycle_def, MonoidHom.comp_apply, LinearEquiv.coe_coe, map_mul,
    mul_apply_eq_comp] using congrArg (fun c ↦ ρ c w) hc

private theorem not_finite_inducedYD_psl2_of_lift.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {g : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)} {k : ℕ}
    (hgpow : g ^ p ^ k = 1)
    (hπg1 : QuotientGroup.mk' (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) g ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({QuotientGroup.mk' (Subgroup.center
        (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) g} :
        Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))
        (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) g) ρ)) := by
  let _ : CharP (GaloisField p m) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p m) p).mp inferInstance
  let π : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m) :=
    QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)))
  have hg_uni : IsPUnipotentElem p g :=
    (isPUnipotentElem_iff_exists_pow_eq_one (p := p) (u := g)).mpr ⟨k, hgpow⟩
  have hg1 : g ≠ 1 := fun h1 ↦ hπg1 (by rw [h1, map_one])
  have hf_inj : Function.Injective (conjClassMapHom π g) := by
    intro x y hxy
    have hπxy : π x.1 = π y.1 := congrArg Subtype.val hxy
    let z : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) := y.1 * x.1⁻¹
    have hzZ : z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) := by
      rw [← QuotientGroup.eq_one_iff]
      change π (y.1 * x.1⁻¹) = 1
      rw [map_mul, map_inv, hπxy, mul_inv_cancel]
    have hz_reg : MonoidAlgebra.IsPRegularElem p z := isPRegularElem_of_mem_center_sl2 hzZ
    have hpow_conj : ∀ w : conjClass (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) g,
        w.1 ^ p ^ k = 1 := fun w ↦ by
      obtain ⟨h, hh⟩ := w.2
      rw [← hh, conjAct_apply, conj_pow, hgpow, mul_one, mul_inv_cancel]
    have hcomm_zx : Commute z x.1 := (Subgroup.mem_center_iff.mp hzZ x.1).symm
    have hz_pow : z ^ p ^ k = 1 := by
      have hyx : z * x.1 = y.1 := inv_mul_cancel_right y.1 x.1
      have hmul := congrArg (· ^ p ^ k) hyx
      rw [hcomm_zx.mul_pow, hpow_conj x, hpow_conj y, mul_one] at hmul
      exact hmul
    have hz_uni : IsPUnipotentElem p z :=
      (isPUnipotentElem_iff_exists_pow_eq_one (p := p) (u := z)).mpr ⟨k, hz_pow⟩
    have hz1 : z = 1 := eq_one_of_isPUnipotentElem_of_isPRegularElem hz_uni hz_reg
    exact Subtype.ext (mul_inv_eq_one.mp hz1).symm
  have hπC_surj : Function.Surjective (centralizerHom π g) := fun c ↦ by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective c.1
    let z : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) := h * g * h⁻¹ * g⁻¹
    have hzZ : z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) := by
      rw [← QuotientGroup.eq_one_iff]
      change π (h * g * h⁻¹ * g⁻¹) = 1
      have hcomm : π g * c.1 = c.1 * π g := Subgroup.mem_centralizer_iff.mp c.2 (π g) rfl
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, show π h = c.1 from hh, ← hcomm,
        mul_inv_cancel_right, mul_inv_cancel]
    have hz_reg : MonoidAlgebra.IsPRegularElem p z := isPRegularElem_of_mem_center_sl2 hzZ
    have hcomm_zg : Commute z g := (Subgroup.mem_center_iff.mp hzZ g).symm
    have hz_pow : z ^ p ^ k = 1 := by
      have hzg : z * g = h * g * h⁻¹ := inv_mul_cancel_right (h * g * h⁻¹) g
      have hmul := congrArg (· ^ p ^ k) hzg
      rw [hcomm_zg.mul_pow, hgpow, mul_one, conj_pow, hgpow, mul_one, mul_inv_cancel] at hmul
      exact hmul
    have hz1 : z = 1 := eq_one_of_isPUnipotentElem_of_isPRegularElem
      ((isPUnipotentElem_iff_exists_pow_eq_one (p := p) (u := z)).mpr ⟨k, hz_pow⟩) hz_reg
    have hhg : g * h = h * g := by
      have h1 : h * g * h⁻¹ = g := mul_inv_eq_one.mp hz1
      calc g * h = (h * g * h⁻¹) * h := by rw [h1]
        _ = h * g := inv_mul_cancel_right (h * g) h
    refine ⟨⟨h, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]; exact hhg⟩, Subtype.ext hh⟩
  have hirr_pull : IsIrreducibleCentralizerRep (ρ.comp (centralizerHom π g)) :=
    ⟨hirr.1, fun S hS ↦ hirr.2 S fun d w hw ↦ by
      obtain ⟨c, rfl⟩ := hπC_surj d
      exact hS c hw⟩
  exact not_finite_inducedYD_of_hom_inj_conjClass π g hf_inj ρ
    (not_finite_inducedYD_sl2_unipotent K p m hp hg_uni hg1 W _ hirr_pull)

/-- standard Lean axioms $p$-unipotent Nichols algebra collapse for
$\mathrm{PSL}_2(\mathbb{F}_{p^m})$
whenever $p^m \notin \{2, 3\}$, deduced from $\mathrm{SL}_2(\mathbb{F}_{p^m})$ via central
$p$-regularity. -/
theorem not_finite_inducedYD_psl2_unipotent.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)}
    (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({u} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) u ρ)) := by
  let _ : CharP (GaloisField p m) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p m) p).mp inferInstance
  have hp_prime : p.Prime := Fact.out
  let π : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m) :=
    QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)))
  obtain ⟨k, hk⟩ := (isPUnipotentElem_iff_exists_pow_eq_one (p := p) (u := u)).mp hu
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective u
  have hlift : ∃ g : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m),
      π g = u ∧ g ^ p ^ k = 1 := by
    have hpow_Z : g₀ ^ p ^ k ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact (congrArg (· ^ p ^ k) hg₀).trans hk
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hpow_Z with h1 | hneg
    · exact ⟨g₀, hg₀, h1⟩
    · by_cases hp2 : p = 2
      · subst hp2
        have hneg1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 m)) = 1 := by
          ext i j
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
            Matrix.neg_apply]
          have h2 : (2 : GaloisField 2 m) = 0 := CharP.cast_eq_zero _ 2
          fin_cases i <;> fin_cases j <;> simp <;> linear_combination -h2
        exact ⟨g₀, hg₀, hneg.trans hneg1⟩
      · refine ⟨-g₀, ?_, ?_⟩
        · have hnegZ : (-1 : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) ∈
              Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) :=
            Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
          have hmk : π (-1) = 1 :=
            (QuotientGroup.eq_one_iff (-1 :
              Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))).mpr hnegZ
          calc π (-g₀) = π ((-1) * g₀) := by rw [neg_one_mul]
            _ = π (-1) * π g₀ := map_mul π _ _
            _ = u := by rw [hmk, one_mul]; exact hg₀
        · have hodd : Odd (p ^ k) := Odd.pow (hp_prime.odd_of_ne_two hp2)
          rw [show (-g₀ : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) = (-1) * g₀ by
              rw [neg_one_mul],
            (Commute.neg_one_left g₀).mul_pow, Odd.neg_one_pow hodd, hneg, neg_one_mul, neg_neg]
  obtain ⟨g, hπg, hgpow⟩ := hlift
  have htr : ∀ (v : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)),
      v = π g → v ≠ 1 →
      ∀ (ρ₁ : Subgroup.centralizer ({v} :
        Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W)),
      IsIrreducibleCentralizerRep ρ₁ →
      ¬ Module.Finite K (BraidedNicholsAlgebra K
        (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))
          v ρ₁)) := by
    rintro _ rfl hv1 ρ₁ hirr₁
    exact not_finite_inducedYD_psl2_of_lift K p m hp hgpow hv1 W ρ₁ hirr₁
  exact htr u hπg.symm hu1 ρ hirr

end PSL2Reduction

end NicholsAlgebra
