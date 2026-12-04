module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import TauCeti.GroupTheory.ExponentPrime

/-!
# Cyclic Order Obstructions and Classification of Finite Primary DCI-Groups

This module establishes the element-order obstructions for finite DCI-groups and classifies all
finite primary DCI-groups:

1. **Element-order and cyclic DCI obstructions**: explicit non-DCI Cayley digraph pairs on
   `Multiplicative (ZMod 8)` and `Multiplicative (ZMod (m ^ 2))` for odd `m ≥ 3` (including `m = 3`
   and `ZMod 18`), implying that no element of a finite DCI-group has order divisible by `8` or
   `p ^ 2` for an odd prime `p`, and that every finite cyclic DCI-group has order `2 ^ k * m` with
   `k ∈ {0, 1, 2}` and `m` odd and square-free.
2. **Classification of finite primary DCI-groups**: every odd-order finite `p`-group that is DCI
   is elementary abelian (`Fin r → ZMod p` written multiplicatively), while every finite `2`-group
   that is DCI is elementary abelian, cyclic of order `4`, or isomorphic to `QuaternionGroup 2`.

## Main declarations

- `Group.not_isDCIGroup_multiplicative_zmod_eight`,
  `Group.not_isDCIGroup_multiplicative_zmod_sq_of_odd`,
  `Group.not_isDCIGroup_multiplicative_zmod_nine`,
  `Group.not_isDCIGroup_multiplicative_zmod_eighteen`,
  `Group.IsDCIGroup.not_eight_dvd_orderOf`,
  `Group.IsDCIGroup.not_odd_prime_sq_dvd_orderOf`,
  `Group.IsDCIGroup.exists_card_eq_two_pow_mul_odd_squarefree_of_isCyclic`
- `Group.IsDCIGroup.isMulCommutative_and_pow_eq_one_of_isPGroup_of_odd`,
  `Group.isMulCommutative_and_pow_eq_one_and_nontrivial_iff_exists_mulEquiv_pi_zmod`,
  `Group.IsDCIGroup.exists_mulEquiv_pi_zmod_of_isPGroup_of_odd`,
  `Group.IsDCIGroup.isElementaryAbelian_or_zmod_four_or_quaternion_of_isPGroup_two`
-/

@[expose] public section

namespace Group

/-! ### 1. Element-Order & Cyclic Obstructions -/

section CyclicObstructions

private def zmodEightSwitch (x : ZMod 8) : ZMod 8 :=
  x + 4 * (((x.val % 4) / 2 : ℕ) : ZMod 8)

private lemma zmodEightSwitch_invol (x : ZMod 8) : zmodEightSwitch (zmodEightSwitch x) = x := by
  revert x; decide

private lemma zmodEightSwitch_adj_iff (x y : ZMod 8) :
    y - x ∈ ({1, 5, 2} : Set (ZMod 8)) ↔
      zmodEightSwitch y - zmodEightSwitch x ∈ ({1, 5, 6} : Set (ZMod 8)) := by
  revert x y; decide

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

/-- The cyclic group `Multiplicative (ZMod 8)` is not a DCI-group. -/
theorem not_isDCIGroup_multiplicative_zmod_eight :
    ¬ IsDCIGroup (Multiplicative (ZMod 8)) := by
  let S₁ : Set (Multiplicative (ZMod 8)) := Multiplicative.ofAdd '' ({1, 5, 2} : Set (ZMod 8))
  let S₂ : Set (Multiplicative (ZMod 8)) := Multiplicative.ofAdd '' ({1, 5, 6} : Set (ZMod 8))
  let φ : (Digraph.cayley (Multiplicative (ZMod 8)) S₁).Iso
      (Digraph.cayley (Multiplicative (ZMod 8)) S₂) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (zmodEightSwitch x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (zmodEightSwitch x.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (zmodEightSwitch_invol x.toAdd)
      right_inv := fun x ↦ Multiplicative.toAdd.injective (zmodEightSwitch_invol x.toAdd)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, S₁, S₂, mem_ofAdd_image_inv_mul_iff]
        exact (zmodEightSwitch_adj_iff x.toAdd y.toAdd).symm }
  intro hDCI
  obtain ⟨α, hα⟩ := hDCI S₁ S₂ ⟨φ⟩
  have hm1 : α (Multiplicative.ofAdd (1 : ZMod 8)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 1, ⟨1, by simp, rfl⟩, rfl⟩
  have hm2 : α (Multiplicative.ofAdd (2 : ZMod 8)) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 2, ⟨2, by simp, rfl⟩, rfl⟩
  have hu1 : (α (Multiplicative.ofAdd (1 : ZMod 8))).toAdd ∈ ({1, 5, 6} : Set (ZMod 8)) :=
    toAdd_mem_of_mem_ofAdd_image hm1
  have hu2 : 2 • (α (Multiplicative.ofAdd (1 : ZMod 8))).toAdd ∈ ({1, 5, 6} : Set (ZMod 8)) := by
    have h2 : (α (Multiplicative.ofAdd ((2 : ℕ) : ZMod 8))).toAdd =
        2 • (α (Multiplicative.ofAdd (1 : ZMod 8))).toAdd := mulAut_zmod_apply_nat α 2
    rw [← h2]; exact toAdd_mem_of_mem_ofAdd_image hm2
  have hno : ∀ u : ZMod 8,
      u ∈ ({1, 5, 6} : Set (ZMod 8)) → 2 • u ∈ ({1, 5, 6} : Set (ZMod 8)) → False := by decide
  exact hno _ hu1 hu2

private lemma natCast_mul_eq_mod_mul_zmod_sq (m a : ℕ) :
    (a : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) =
      ((a % m : ℕ) : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) := by
  conv_lhs => rw [← Nat.div_add_mod a m]
  have hm2 : (m : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  push_cast
  calc ((m : ZMod (m ^ 2)) * (a / m : ZMod (m ^ 2)) + (a % m : ZMod (m ^ 2))) * m
      = ((m : ZMod (m ^ 2)) * m) * (a / m : ZMod (m ^ 2)) + (a % m : ZMod (m ^ 2)) * m := by ring
    _ = ((a % m : ℕ) : ZMod (m ^ 2)) * m := by rw [hm2, zero_mul, zero_add]

private lemma zmod_mul_m_eq_of_eq {m : ℕ} {a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) :
    (a : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) = (b : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) := by
  have hmod : a % m = b % m := (ZMod.natCast_eq_natCast_iff a b m).mp h
  rw [natCast_mul_eq_mod_mul_zmod_sq m a, natCast_mul_eq_mod_mul_zmod_sq m b, hmod]

private lemma zmod_sq_not_dvd_self {m : ℕ} (hm : 1 < m) : (m : ZMod (m ^ 2)) ≠ 0 := by
  have hm_pos : 0 < m := lt_trans Nat.zero_lt_one hm
  intro h0
  have hle : m ^ 2 ≤ m := Nat.le_of_dvd hm_pos ((ZMod.natCast_eq_zero_iff m (m ^ 2)).mp h0)
  nlinarith

private def zmodSqDecomp (m : ℕ) (hm_pos : 0 < m) :
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : NeZero (m ^ 2) := ⟨(Nat.pow_pos hm_pos).ne'⟩
    ZMod (m ^ 2) ≃ Fin m × ZMod m :=
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (m ^ 2) := ⟨(Nat.pow_pos hm_pos).ne'⟩
  { toFun := fun x ↦ (⟨x.val % m, Nat.mod_lt _ hm_pos⟩, (x.val / m : ZMod m))
    invFun := fun p ↦ ((p.1.val + p.2.val * m : ℕ) : ZMod (m ^ 2))
    left_inv := fun x ↦ by
      dsimp only
      have hdiv_lt : x.val / m < m := Nat.div_lt_of_lt_mul (by simpa [sq] using x.val_lt)
      rw [ZMod.val_natCast_of_lt hdiv_lt]
      conv_rhs => rw [← ZMod.natCast_zmod_val x]
      congr 1; rw [mul_comm, add_comm, Nat.div_add_mod]
    right_inv := fun ⟨r, q⟩ ↦ by
      dsimp only
      have hbound : r.val + q.val * m < m ^ 2 := by
        have hr : r.val < m := r.isLt
        have hq : q.val ≤ m - 1 := Nat.le_pred_of_lt (ZMod.val_lt q)
        calc r.val + q.val * m < m + q.val * m := by omega
          _ = (q.val + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
          _ = m ^ 2 := (sq m).symm
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [ZMod.val_natCast_of_lt hbound, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      · dsimp only
        rw [ZMod.val_natCast_of_lt hbound, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt r.isLt, zero_add, ZMod.natCast_zmod_val] }

/-- For every odd integer `m ≥ 3`, `Multiplicative (ZMod (m ^ 2))` is not a DCI-group. -/
theorem not_isDCIGroup_multiplicative_zmod_sq_of_odd {m : ℕ} (hm_odd : Odd m) (hm_ge : 3 ≤ m) :
    ¬ IsDCIGroup (Multiplicative (ZMod (m ^ 2))) := by
  have hm_pos : 0 < m := by omega
  have hm2_pos : 0 < m ^ 2 := Nat.pow_pos hm_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (m ^ 2) := ⟨hm2_pos.ne'⟩
  let H : Set (ZMod (m ^ 2)) := {z : ZMod (m ^ 2) | m • z = 0}
  let S₁' : Set (ZMod (m ^ 2)) := (fun h ↦ (1 : ZMod (m ^ 2)) + h) '' H ∪ {(m : ZMod (m ^ 2))}
  let S₂' : Set (ZMod (m ^ 2)) :=
    (fun h ↦ (1 : ZMod (m ^ 2)) + h) '' H ∪ {(2 * m : ZMod (m ^ 2))}
  let S₁ : Set (Multiplicative (ZMod (m ^ 2))) := Multiplicative.ofAdd '' S₁'
  let S₂ : Set (Multiplicative (ZMod (m ^ 2))) := Multiplicative.ofAdd '' S₂'
  let π : ZMod (m ^ 2) →+* ZMod m := ZMod.castHom (dvd_pow_self m two_ne_zero) (ZMod m)
  have hpi_cast : ∀ a : ℕ, π (a : ZMod (m ^ 2)) = (a : ZMod m) := fun a ↦ by simp [π]
  have hmem_H_iff : ∀ z : ZMod (m ^ 2), z ∈ H ↔ π z = 0 := by
    intro z
    have hdvd_iff (k : ℕ) : m ^ 2 ∣ m * k ↔ m ∣ k := by rw [sq, Nat.mul_dvd_mul_iff_left hm_pos]
    change m • z = 0 ↔ π z = 0
    have hz : π z = (z.val : ZMod m) := by conv_lhs => rw [← ZMod.natCast_zmod_val z, hpi_cast]
    rw [hz]; conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    exact hdvd_iff z.val
  have hcop2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat
  let u2 : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu2 : (u2 : ZMod m) = 2 := by simp [u2]
  let mulU2 : ZMod m ≃ ZMod m :=
    { toFun := fun q ↦ (u2 : ZMod m) * q
      invFun := fun q ↦ (u2⁻¹ : (ZMod m)ˣ) * q
      left_inv := fun q ↦ by simp [← mul_assoc]
      right_inv := fun q ↦ by simp [← mul_assoc] }
  let e : ZMod (m ^ 2) ≃ Fin m × ZMod m := zmodSqDecomp m hm_pos
  let φAdd : ZMod (m ^ 2) ≃ ZMod (m ^ 2) :=
    (e.trans ((Equiv.refl (Fin m)).prodCongr mulU2)).trans e.symm
  have hφ_def (x : ZMod (m ^ 2)) : φAdd x = e.symm ((e x).1, mulU2 (e x).2) := rfl
  have hpi_φ : ∀ x : ZMod (m ^ 2), π (φAdd x) = π x := fun x ↦ by
    rw [hφ_def]
    change π (((x.val % m + (mulU2 (x.val / m : ZMod m)).val * m : ℕ) : ZMod (m ^ 2))) = π x
    rw [hpi_cast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have hx_mod : (x.val : ZMod m) = ((x.val % m : ℕ) : ZMod m) := by
      conv_lhs => rw [← Nat.div_add_mod x.val m]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hpx : π x = (x.val : ZMod m) := by conv_lhs => rw [← ZMod.natCast_zmod_val x, hpi_cast]
    rw [hpx, hx_mod]
  have he_add_m : ∀ x : ZMod (m ^ 2), e (x + (m : ZMod (m ^ 2))) = ((e x).1, (e x).2 + 1) := by
    intro x; apply e.symm.injective; rw [e.symm_apply_apply]
    change x + (m : ZMod (m ^ 2)) =
      (((x.val % m + ((x.val / m : ZMod m) + 1).val * m : ℕ) : ZMod (m ^ 2)))
    have hmod_eq : (((x.val / m : ZMod m) + 1).val : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) =
        ((x.val / m + 1 : ℕ) : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) :=
      zmod_mul_m_eq_of_eq (by simp)
    have h0 : ((x.val % m : ℕ) : ZMod (m ^ 2)) + ((x.val / m : ℕ) : ZMod (m ^ 2)) * m = x := by
      have hnat : x.val % m + x.val / m * m = x.val := by rw [mul_comm, add_comm, Nat.div_add_mod]
      have hcast : ((x.val % m + x.val / m * m : ℕ) : ZMod (m ^ 2)) = x := by
        rw [hnat, ZMod.natCast_zmod_val]
      simpa [Nat.cast_add, Nat.cast_mul] using hcast
    rw [Nat.cast_add, Nat.cast_mul, hmod_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← add_assoc, h0]
  have hmul_two_m : ∀ (r : Fin m) (q : ZMod m),
      e.symm (r, q + 2) - e.symm (r, q) = (2 * m : ZMod (m ^ 2)) := fun r q ↦ by
    have hq_eq : ((q + 2).val : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) =
        ((q.val + 2 : ℕ) : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) :=
      zmod_mul_m_eq_of_eq (by simp)
    change ((r.val + (q + 2).val * m : ℕ) : ZMod (m ^ 2)) -
      ((r.val + q.val * m : ℕ) : ZMod (m ^ 2)) = 2 * m
    push_cast; rw [hq_eq]; push_cast; ring
  have hφ_shift_m : ∀ x : ZMod (m ^ 2),
      φAdd (x + (m : ZMod (m ^ 2))) - φAdd x = (2 * m : ZMod (m ^ 2)) := fun x ↦ by
    rw [hφ_def, hφ_def, he_add_m]
    simp only [mulU2, Equiv.coe_fn_mk, mul_add, mul_one, hu2]
    exact hmul_two_m (e x).1 (2 * (e x).2)
  have hφ_adj_iff : ∀ x y : ZMod (m ^ 2), y - x ∈ S₁' ↔ φAdd y - φAdd x ∈ S₂' := by
    intro x y
    have h1H : ∀ z : ZMod (m ^ 2), z ∈ (fun h ↦ (1 : ZMod (m ^ 2)) + h) '' H ↔ π z = 1 :=
      fun z ↦ ⟨fun ⟨h, hh, hz⟩ ↦ by rw [← hz, map_add, map_one, (hmem_H_iff h).mp hh, add_zero],
        fun hpi ↦ ⟨z - 1, (hmem_H_iff _).mpr (by simp [hpi]), by ring⟩⟩
    have hpi_diff : π (φAdd y - φAdd x) = π (y - x) := by rw [map_sub, map_sub, hpi_φ, hpi_φ]
    have h2_iff : y - x = (m : ZMod (m ^ 2)) ↔ φAdd y - φAdd x = (2 * m : ZMod (m ^ 2)) := by
      refine ⟨fun h ↦ by rw [eq_add_of_sub_eq' h]; exact hφ_shift_m x, fun h ↦ ?_⟩
      have hpi0 : π y = π x := sub_eq_zero.mp (by
        rw [← map_sub, ← hpi_diff, h, map_mul, hpi_cast, ZMod.natCast_self, mul_zero])
      have he_eq : (e y).1 = (e x).1 := by
        ext; change y.val % m = x.val % m
        apply (ZMod.natCast_eq_natCast_iff y.val x.val m).mp
        rw [← hpi_cast y.val, ZMod.natCast_zmod_val y, ← hpi_cast x.val, ZMod.natCast_zmod_val x]
        exact hpi0
      have hdiff : e.symm ((e y).1, mulU2 (e y).2) - e.symm ((e x).1, mulU2 (e x).2) =
          e.symm ((e x).1, mulU2 (e x).2 + 2) - e.symm ((e x).1, mulU2 (e x).2) := by
        rw [hmul_two_m, ← hφ_def, ← hφ_def]; exact h
      rw [he_eq] at hdiff
      have hq_eq : mulU2 (e y).2 = mulU2 (e x).2 + 2 :=
        congrArg Prod.snd (e.symm.injective (sub_left_inj.mp hdiff))
      have hq_eq' : (e y).2 = (e x).2 + 1 := mulU2.injective (by
        dsimp [mulU2]; rw [mul_add, mul_one, hu2]; exact hq_eq)
      have hy' : y = x + m := e.injective (by rw [he_add_m]; exact Prod.ext he_eq hq_eq')
      rw [hy']; ring
    simp only [S₁', S₂', Set.mem_union, Set.mem_singleton_iff, h1H, hpi_diff, h2_iff]
  let φ : (Digraph.cayley (Multiplicative (ZMod (m ^ 2))) S₁).Iso
      (Digraph.cayley (Multiplicative (ZMod (m ^ 2))) S₂) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (φAdd x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (φAdd.symm x.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (φAdd.symm_apply_apply x.toAdd)
      right_inv := fun x ↦ Multiplicative.toAdd.injective (φAdd.apply_symm_apply x.toAdd)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, S₁, S₂, mem_ofAdd_image_inv_mul_iff]
        exact (hφ_adj_iff x.toAdd y.toAdd).symm }
  intro hDCI
  obtain ⟨α, hα⟩ := hDCI S₁ S₂ ⟨φ⟩
  let u : ZMod (m ^ 2) := (α (Multiplicative.ofAdd (1 : ZMod (m ^ 2)))).toAdd
  have hm1 : α (Multiplicative.ofAdd (1 : ZMod (m ^ 2))) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd 1, ⟨1, .inl ⟨0, by simp [H], by simp⟩, rfl⟩, rfl⟩
  have hmm : α (Multiplicative.ofAdd (m : ZMod (m ^ 2))) ∈ S₂ := by
    rw [← hα]; exact ⟨Multiplicative.ofAdd (m : ZMod (m ^ 2)), ⟨m, .inr rfl, rfl⟩, rfl⟩
  have hu_mem : u ∈ S₂' := toAdd_mem_of_mem_ofAdd_image hm1
  have hum_mem : m • u ∈ S₂' := by
    have := toAdd_mem_of_mem_ofAdd_image hmm
    simpa [u, mulAut_zmod_apply_nat α m] using this
  rcases hu_mem with ⟨h, hh, hu_eq⟩ | hu_2m
  · have hum_eq : m • u = (m : ZMod (m ^ 2)) := by
      rw [← hu_eq, smul_add, hh, add_zero, nsmul_one]
    rcases hum_mem with ⟨h', hh', h1'⟩ | h2m'
    · have hpi1 : π (m : ZMod (m ^ 2)) = 1 := by
        rw [← hum_eq, ← h1', map_add, (hmem_H_iff h').mp hh', add_zero, map_one]
      rw [hpi_cast, ZMod.natCast_self] at hpi1
      have h10 : ((1 : ℕ) : ZMod m) = 0 := by simpa using hpi1.symm
      have hdvd1 : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp h10
      exact (Nat.le_of_dvd Nat.one_pos hdvd1).not_gt (by omega)
    · rw [hum_eq] at h2m'
      exact zmod_sq_not_dvd_self (by omega : 1 < m)
        (by calc (m : ZMod (m ^ 2)) = 2 * (m : ZMod (m ^ 2)) - m := by ring
          _ = 0 := by rw [← h2m', sub_self])
  · have h0 : m • u = 0 := by
      rw [hu_2m, nsmul_eq_mul, ← mul_assoc, mul_comm (m : ZMod (m ^ 2)) 2, mul_assoc, ← sq,
        ← Nat.cast_pow, ZMod.natCast_self, mul_zero]
    rw [h0] at hum_mem
    rcases hum_mem with ⟨h, hh, h1⟩ | h2m'
    · have h0' : m • ((1 : ZMod (m ^ 2)) + h) = 0 := by
        rw [show (1 : ZMod (m ^ 2)) + h = (fun x ↦ 1 + x) h from rfl, h1, nsmul_zero]
      rw [smul_add, hh, add_zero, nsmul_one] at h0'
      exact zmod_sq_not_dvd_self (by omega) h0'
    · have hdvd : m ^ 2 ∣ 2 * m :=
        (ZMod.natCast_eq_zero_iff (2 * m) (m ^ 2)).mp (by simpa using h2m'.symm)
      have hdvd' : m ∣ 2 := (Nat.mul_dvd_mul_iff_right hm_pos).mp (by simpa [sq] using hdvd)
      exact (Nat.le_of_dvd (by decide) hdvd').not_gt (by omega)

/-- The cyclic group `Multiplicative (ZMod 9)` is not a DCI-group. -/
theorem not_isDCIGroup_multiplicative_zmod_nine :
    ¬ IsDCIGroup (Multiplicative (ZMod 9)) :=
  not_isDCIGroup_multiplicative_zmod_sq_of_odd (by decide : Odd 3) (by omega)

/-- The cyclic group `Multiplicative (ZMod 18)` is not a DCI-group. -/
theorem not_isDCIGroup_multiplicative_zmod_eighteen :
    ¬ IsDCIGroup (Multiplicative (ZMod 18)) := by
  intro h18
  let f : Multiplicative (ZMod 9) →* Multiplicative (ZMod 18) :=
    AddMonoidHom.toMultiplicative
      { toFun := fun x ↦ ((2 * x.val : ℕ) : ZMod 18)
        map_zero' := by simp
        map_add' := fun a b ↦ by
          have h : (a + b).val = (a.val + b.val) % 9 := by
            rw [← ZMod.val_natCast 9 (a.val + b.val)]; simp
          have hdiv : 2 * (a.val + b.val) = 18 * ((a.val + b.val) / 9) + 2 * (a + b).val := by
            have := Nat.div_add_mod (a.val + b.val) 9; omega
          have hcast : ((2 * (a.val + b.val) : ℕ) : ZMod 18) =
              ((2 * (a + b).val : ℕ) : ZMod 18) := by
            rw [hdiv, Nat.cast_add, Nat.cast_mul, show ((18 : ℕ) : ZMod 18) = 0 by decide,
              zero_mul, zero_add]
          push_cast at hcast ⊢; rw [← hcast]; ring }
  have hfinj : Function.Injective f := by
    intro a b hab
    have hab' : ((2 * a.toAdd.val : ℕ) : ZMod 18) = ((2 * b.toAdd.val : ℕ) : ZMod 18) :=
      congrArg Multiplicative.toAdd hab
    have hmod : 2 * a.toAdd.val % 18 = 2 * b.toAdd.val % 18 :=
      (ZMod.natCast_eq_natCast_iff _ _ 18).mp hab'
    have hmod9 : a.toAdd.val = b.toAdd.val := by
      have ha : a.toAdd.val < 9 := a.toAdd.val_lt
      have hb : b.toAdd.val < 9 := b.toAdd.val_lt
      omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective 9 hmod9)
  let e : Multiplicative (ZMod 9) ≃* f.range :=
    MulEquiv.ofBijective f.rangeRestrict
      ⟨fun a b h ↦ hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact not_isDCIGroup_multiplicative_zmod_nine
    ((MulEquiv.isDCIGroup_iff e).mpr (h18.subgroup f.range))

private lemma not_isDCIGroup_of_orderOf_dvd {G : Type*} [Group G] [Finite G]
    (hG : IsDCIGroup G) {n : ℕ} (hn_pos : 0 < n) (hn_not : ¬ IsDCIGroup (Multiplicative (ZMod n)))
    {g : G} (hdvd : n ∣ orderOf g) : False := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  let q := orderOf g / n
  have hord : orderOf (g ^ q) = n := by
    rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
      Nat.div_div_self hdvd (orderOf_pos g).ne']
  let H := Subgroup.zpowers (g ^ q)
  have hcardH : Nat.card H = n := by rw [Nat.card_zpowers, hord]
  have hgen : ∀ x : H, x ∈ Subgroup.zpowers (⟨g ^ q, Subgroup.mem_zpowers (g ^ q)⟩ : H) := by
    rintro ⟨_, k, rfl⟩; exact ⟨k, Subtype.ext (by simp)⟩
  exact hn_not ((MulEquiv.isDCIGroup_iff (zmodMulEquivOfGenerator hgen hcardH)).mpr (hG.subgroup H))

/-- In a finite DCI-group `G`, no element has order divisible by `8`. -/
theorem IsDCIGroup.not_eight_dvd_orderOf {G : Type*} [Group G] [Finite G]
    (hG : IsDCIGroup G) (g : G) : ¬ (8 ∣ orderOf g) := fun hdvd ↦
  not_isDCIGroup_of_orderOf_dvd hG (by omega) not_isDCIGroup_multiplicative_zmod_eight hdvd

/-- In a finite DCI-group `G`, no element has order divisible by `p ^ 2` for an odd prime `p`. -/
theorem IsDCIGroup.not_odd_prime_sq_dvd_orderOf {G : Type*} [Group G] [Finite G]
    (hG : IsDCIGroup G) {p : ℕ} (hp : p.Prime) (hodd : Odd p) (g : G) :
    ¬ (p ^ 2 ∣ orderOf g) := fun hdvd ↦
  not_isDCIGroup_of_orderOf_dvd hG (Nat.pow_pos hp.pos)
    (not_isDCIGroup_multiplicative_zmod_sq_of_odd hodd (hp.odd_iff.mp hodd)) hdvd

/-- The order of a finite cyclic DCI-group has the form `2 ^ k * m` with `k ∈ {0, 1, 2}` and `m`
odd and square-free. -/
theorem IsDCIGroup.exists_card_eq_two_pow_mul_odd_squarefree_of_isCyclic {G : Type*} [Group G]
    [Finite G] [IsCyclic G] (hG : IsDCIGroup G) :
    ∃ k ∈ ({0, 1, 2} : Set ℕ), ∃ m : ℕ, Odd m ∧ Squarefree m ∧ Nat.card G = 2 ^ k * m := by
  obtain ⟨k, m, hm_odd, hcard⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := G)).ne'
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have hk_lt : k < 3 := by
    by_contra hge; push Not at hge
    have h8 : 8 ∣ 2 ^ k := show 2 ^ 3 ∣ 2 ^ k from Nat.pow_dvd_pow 2 hge
    exact hG.not_eight_dvd_orderOf g (by rw [hord, hcard]; exact dvd_mul_of_dvd_left h8 m)
  have hk_mem : k ∈ ({0, 1, 2} : Set ℕ) := by
    rcases k with _ | _ | _ | _
    · simp
    · simp
    · simp
    · omega
  have hm_sqf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_odd : Odd p := hp.odd_of_ne_two fun h2 ↦ by
      subst h2
      exact Nat.not_even_iff_odd.mpr hm_odd
        (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_left 2 2) hpp))
    exact hG.not_odd_prime_sq_dvd_orderOf hp hp_odd g
      (by rw [hord, hcard, sq]; exact dvd_mul_of_dvd_right hpp (2 ^ k))
  exact ⟨k, hk_mem, m, hm_odd, hm_sqf, hcard⟩

end CyclicObstructions

/-! ### 2. Classification of Finite Primary DCI-Groups -/

section PrimaryDCI

private lemma exists_central_involution_of_isPGroup_two {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) [Nontrivial P] :
    ∃ z₀ ∈ Subgroup.center P, z₀ ≠ 1 ∧ z₀ ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcent : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨⟨c, hc⟩, hc1⟩ := exists_ne (1 : Subgroup.center P)
  have hc_ne : c ≠ 1 := fun h ↦ hc1 (Subtype.ext h)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP c
  have hk0 : k ≠ 0 := fun h ↦ hc_ne (by rw [← orderOf_eq_one_iff, hk, h, pow_zero])
  let z₀ := c ^ (2 ^ (k - 1))
  refine ⟨z₀, Subgroup.pow_mem _ hc _, fun h0 ↦ ?_, ?_⟩
  · have hdvd : 2 ^ k ∣ 2 ^ (k - 1) := hk ▸ orderOf_dvd_of_pow_eq_one h0
    have hle : k ≤ k - 1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hdvd)
    omega
  · dsimp [z₀]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), ← hk,
      pow_orderOf_eq_one]

private lemma mem_center_of_orderOf_eq_prime_of_isDCI {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hDCI : IsDCIGroup P) {z₀ : P} (hz₀_cent : z₀ ∈ Subgroup.center P) (hz₀_ord : orderOf z₀ = p)
    {x : P} (hx_ord : orderOf x = p) : x ∈ Subgroup.center P := by
  have hcard : Nat.card (Subgroup.zpowers z₀) = Nat.card (Subgroup.zpowers x) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hz₀_ord, hx_ord]
  obtain ⟨α, hα⟩ := hDCI.exists_mulAut_map_subgroup_eq_of_natCard_eq hcard
  have hmap : Subgroup.zpowers x ≤ (Subgroup.center P).map α.toMonoidHom :=
    hα ▸ Subgroup.map_mono (Subgroup.zpowers_le.mpr hz₀_cent)
  have hchar : (Subgroup.center P).map α.toMonoidHom = Subgroup.center P :=
    Subgroup.characteristic_iff_map_eq.mp (inferInstance : (Subgroup.center P).Characteristic) α
  exact hchar ▸ hmap (Subgroup.mem_zpowers x)

/-- Every finite `p`-group of odd prime power order that is a DCI-group is elementary abelian. -/
theorem IsDCIGroup.isMulCommutative_and_pow_eq_one_of_isPGroup_of_odd {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) (hDCI : IsDCIGroup P) :
    IsMulCommutative P ∧ ∀ x : P, x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ x : P, x ^ p = 1 := fun x ↦ by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP x
    have hk_lt : k < 2 := by
      by_contra hge; push Not at hge
      exact hDCI.not_odd_prime_sq_dvd_orderOf hp hodd x (hk ▸ Nat.pow_dvd_pow p hge)
    refine orderOf_dvd_iff_pow_eq_one.mp (hk ▸ ?_)
    rcases k with _ | _ | _
    · simp
    · simp
    · omega
  refine ⟨?_, hpow⟩
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · have hcent : Nontrivial (Subgroup.center P) := hP.center_nontrivial
    obtain ⟨⟨z, hz_cent⟩, hz1⟩ := exists_ne (1 : Subgroup.center P)
    have hz_ord : orderOf z = p := orderOf_eq_prime (hpow z) (fun h ↦ hz1 (Subtype.ext h))
    exact Subgroup.center_eq_top_iff.mp ((Subgroup.eq_top_iff' _).mpr fun x ↦ by
      by_cases hx1 : x = 1
      · subst hx1; exact Subgroup.one_mem _
      · exact mem_center_of_orderOf_eq_prime_of_isDCI hDCI hz_cent hz_ord
          (orderOf_eq_prime (hpow x) hx1))

/-- A finite nontrivial group is an elementary abelian `p`-group if and only if it is isomorphic
to `Multiplicative (Fin r → ZMod p)` for some `r ≥ 1`. -/
theorem isMulCommutative_and_pow_eq_one_and_nontrivial_iff_exists_mulEquiv_pi_zmod {p : ℕ}
    (hp : p.Prime) (P : Type*) [Group P] [Finite P] :
    ((IsMulCommutative P ∧ ∀ x : P, x ^ p = 1) ∧ Nontrivial P) ↔
      ∃ r : ℕ, 1 ≤ r ∧ Nonempty (P ≃* Multiplicative (Fin r → ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨⟨hcomm, hpow⟩, hnt⟩
    have hP : IsPGroup p P := fun x ↦ ⟨1, by simpa using hpow x⟩
    obtain ⟨r, hcard⟩ := IsPGroup.iff_card.mp hP
    have hr_pos : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      subst hr0; rw [pow_zero] at hcard
      exact (Finite.one_lt_card (α := P)).ne' hcard
    exact ⟨r, hr_pos, TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow) hcard⟩
  · rintro ⟨r, hr, ⟨e⟩⟩
    refine ⟨⟨⟨⟨fun a b ↦ e.injective (by simp [mul_comm])⟩⟩, fun x ↦ e.injective (by
      rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; ext i; simp)⟩, ?_⟩
    refine ⟨⟨e.symm (Multiplicative.ofAdd (Pi.single ⟨0, hr⟩ 1)), 1, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun x ↦ (Multiplicative.toAdd (e x)) ⟨0, hr⟩) h
    simp [one_ne_zero] at h1

/-- Every finite nontrivial odd-order `p`-group that is a DCI-group is isomorphic to
`Multiplicative (Fin r → ZMod p)` for some `r ≥ 1`. -/
theorem IsDCIGroup.exists_mulEquiv_pi_zmod_of_isPGroup_of_odd {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {P : Type*} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P)
    (hDCI : IsDCIGroup P) :
    ∃ r : ℕ, 1 ≤ r ∧ Nonempty (P ≃* Multiplicative (Fin r → ZMod p)) :=
  (isMulCommutative_and_pow_eq_one_and_nontrivial_iff_exists_mulEquiv_pi_zmod hp P).mp
    ⟨hDCI.isMulCommutative_and_pow_eq_one_of_isPGroup_of_odd hp hodd hP, inferInstance⟩

private lemma isMulCommutative_of_sq_eq_one {G : Type*} [Group G] (hsq : ∀ x : G, x ^ 2 = 1) :
    IsMulCommutative G := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hinv (w : G) : w⁻¹ = w := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq w)).symm
  calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv x, hinv y]

private lemma card_kleinFour_subgroup {P : Type*} [Group P] {z t : P}
    (hz1 : z ≠ 1) (ht1 : t ≠ 1) (htz : t ≠ z) (hz2 : z ^ 2 = 1) (ht2 : t ^ 2 = 1)
    (hcomm : z * t = t * z) :
    ∃ K : Subgroup P, Nat.card K = 4 ∧ ∀ x : K, x ^ 2 = 1 := by
  classical
  have hz_sq : z * z = 1 := by simpa [sq] using hz2
  have ht_sq : t * t = 1 := by simpa [sq] using ht2
  have hz_inv : z⁻¹ = z := (eq_inv_of_mul_eq_one_left hz_sq).symm
  have ht_inv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht_sq).symm
  have hzt_sq : (z * t) * (z * t) = 1 := by
    calc (z * t) * (z * t) = z * (t * z) * t := by group
      _ = (z * z) * (t * t) := by rw [← hcomm]; group
      _ = 1 := by rw [hz_sq, ht_sq, mul_one]
  have hzt_z_eq : (z * t) * z = t := by rw [mul_assoc, ← hcomm, ← mul_assoc, hz_sq, one_mul]
  have hzt_t_eq : (z * t) * t = z := by rw [mul_assoc, ht_sq, mul_one]
  have hz_zt_eq : z * (z * t) = t := by rw [← mul_assoc, hz_sq, one_mul]
  have ht_zt_eq : t * (z * t) = z := by rw [← mul_assoc, ← hcomm, mul_assoc, ht_sq, mul_one]
  have hzt1 : z * t ≠ 1 := fun h ↦ htz ((eq_inv_of_mul_eq_one_right h).trans hz_inv)
  have hzt_z : z * t ≠ z := fun h ↦ ht1 (mul_left_cancel (h.trans (mul_one z).symm))
  have hzt_t : z * t ≠ t := fun h ↦ hz1 (mul_right_cancel (h.trans (one_mul t).symm))
  let K : Subgroup P :=
    { carrier := {x : P | x = 1 ∨ x = z ∨ x = t ∨ x = z * t}
      one_mem' := .inl rfl
      mul_mem' := fun {x y} hx hy ↦ by
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy]
        · exact .inl (mul_one 1)
        · exact .inr (.inl (one_mul z))
        · exact .inr (.inr (.inl (one_mul t)))
        · exact .inr (.inr (.inr (one_mul (z * t))))
        · exact .inr (.inl (mul_one z))
        · exact .inl hz_sq
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inr (.inl hz_zt_eq))
        · exact .inr (.inr (.inl (mul_one t)))
        · exact .inr (.inr (.inr hcomm.symm))
        · exact .inl ht_sq
        · exact .inr (.inl ht_zt_eq)
        · exact .inr (.inr (.inr (mul_one (z * t))))
        · exact .inr (.inr (.inl hzt_z_eq))
        · exact .inr (.inl hzt_t_eq)
        · exact .inl hzt_sq
      inv_mem' := fun {x} hx ↦ by
        have hzt_inv : (z * t)⁻¹ = z * t := by rw [mul_inv_rev, ht_inv, hz_inv, ← hcomm]
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp only [Set.mem_ofPred_eq, inv_one, hz_inv, ht_inv, hzt_inv, true_or, or_true] }
  let g : Fin 4 → K
    | 0 => ⟨1, .inl rfl⟩
    | 1 => ⟨z, .inr (.inl rfl)⟩
    | 2 => ⟨t, .inr (.inr (.inl rfl))⟩
    | 3 => ⟨z * t, .inr (.inr (.inr rfl))⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hv : (g i).1 = (g j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp only [g] at hv <;> first
        | rfl | exact absurd hv hz1.symm | exact absurd hv ht1.symm | exact absurd hv hzt1.symm
        | exact absurd hv hz1 | exact absurd hv ht1 | exact absurd hv hzt1
        | exact absurd hv htz.symm | exact absurd hv htz | exact absurd hv hzt_z.symm
        | exact absurd hv hzt_z | exact absurd hv hzt_t.symm | exact absurd hv hzt_t
    · rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  refine ⟨K, by rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_fin],
    fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  rcases hx with rfl | rfl | rfl | rfl <;> simp [sq, hz_sq, ht_sq, hzt_sq]

private lemma quaternion_mul_a_comm_b {P : Type*} [Group P] {a b : P}
    (hconj : b * a * b⁻¹ = a⁻¹) (k : ℕ) : a ^ k * b = b * a⁻¹ ^ k := by
  have h1 : a * b = b * a⁻¹ := by
    have hinv : b * a⁻¹ * b⁻¹ = a := by
      calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
        _ = a := by rw [hconj, inv_inv]
    calc a * b = (b * a⁻¹ * b⁻¹) * b := by rw [hinv]
      _ = b * a⁻¹ := by group
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * b = a ^ k * (a * b) := by rw [pow_succ, mul_assoc]
      _ = a ^ k * b * a⁻¹ := by rw [h1, mul_assoc]
      _ = b * a⁻¹ ^ k * a⁻¹ := by rw [ih]
      _ = b * a⁻¹ ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

private lemma quaternion_iso_from_presentation {P : Type*} [Group P] {a b : P}
    (ha_ord : orderOf a = 4) (hb2 : b ^ 2 = a ^ 2) (hconj : b * a * b⁻¹ = a⁻¹)
    (hb_not : b ∉ Subgroup.zpowers a) :
    ∃ toP : QuaternionGroup 2 →* P, Function.Injective toP ∧
      toP (.a 1) = a ∧ toP (.xa 0) = b := by
  have ha4 : a ^ 4 = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have ha_pow_mod (k : ℕ) : a ^ (k % 4) = a ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, ha4, one_pow, one_mul]
  have ha_inv_pow (k : ℕ) : a⁻¹ ^ k = a ^ ((4 - k % 4) % 4) := by
    have h1 : a ^ (k % 4) * a ^ (4 - k % 4) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.mod_lt k (by omega)).le]; exact ha4
    calc a⁻¹ ^ k = (a ^ k)⁻¹ := inv_pow a k
      _ = (a ^ (k % 4))⁻¹ := by rw [ha_pow_mod]
      _ = a ^ (4 - k % 4) := (eq_inv_of_mul_eq_one_right h1).symm
      _ = a ^ ((4 - k % 4) % 4) := (ha_pow_mod (4 - k % 4)).symm
  have hadd_v : ∀ i j : ZMod 4, (i + j).val = (i.val + j.val) % 4 := by decide
  have hsub_v : ∀ i j : ZMod 4, (j - i).val = (j.val + (4 - i.val % 4)) % 4 := by decide
  have h2_v : ∀ i j : ZMod 4, ((2 : ZMod 4) + j - i).val = (2 + j.val + (4 - i.val % 4)) % 4 := by
    decide
  let toP : QuaternionGroup 2 →* P :=
    { toFun := fun | .a i => a ^ i.val | .xa i => b * a ^ i.val
      map_one' := by change a ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun x y ↦ by
        rcases x with i | i <;> rcases y with j | j
        · simp only [QuaternionGroup.a_mul_a, hadd_v, ha_pow_mod, pow_add]
        · change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
          symm
          calc a ^ i.val * (b * a ^ j.val) = (a ^ i.val * b) * a ^ j.val := by group
            _ = b * (a ^ ((4 - i.val % 4) % 4) * a ^ j.val) := by
                rw [quaternion_mul_a_comm_b hconj, ha_inv_pow, mul_assoc]
            _ = b * a ^ (j - i).val := by
                rw [ha_pow_mod, ← pow_add, add_comm, ← ha_pow_mod, ← hsub_v]
        · simp only [QuaternionGroup.xa_mul_a, hadd_v, ha_pow_mod, pow_add, mul_assoc]
        · change a ^ ((2 : ZMod 4) + j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
          symm
          calc (b * a ^ i.val) * (b * a ^ j.val) = b * (a ^ i.val * b) * a ^ j.val := by group
            _ = b ^ 2 * a⁻¹ ^ i.val * a ^ j.val := by
                rw [quaternion_mul_a_comm_b hconj, sq]; group
            _ = a ^ ((2 : ZMod 4) + j - i).val := by
                rw [hb2, ha_inv_pow, ha_pow_mod, ← pow_add, ← pow_add, h2_v, ha_pow_mod]
                congr 1; omega }
  refine ⟨toP, ?_, by change a ^ (1 : ZMod 4).val = a
                      rw [show (1 : ZMod 4).val = 1 by decide, pow_one], by simp [toP]⟩
  rw [injective_iff_map_eq_one]
  rintro (i | i) hi
  · change a ^ i.val = 1 at hi
    have hdvd : 4 ∣ i.val := by rw [← ha_ord]; exact orderOf_dvd_of_pow_eq_one hi
    have hi0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt
    have : i = 0 := ZMod.val_injective 4 (by simpa using hi0)
    subst this; rfl
  · change b * a ^ i.val = 1 at hi
    have hb_eq : b = (a ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left hi
    exact absurd (hb_eq ▸ Subgroup.inv_mem _
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)) hb_not

/-- Classification of finite `2`-groups that are DCI-groups: every finite DCI `2`-group is
elementary abelian, cyclic of order `4`, or isomorphic to `QuaternionGroup 2`. -/
theorem IsDCIGroup.isElementaryAbelian_or_zmod_four_or_quaternion_of_isPGroup_two
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) (hDCI : IsDCIGroup P) :
    (IsMulCommutative P ∧ ∀ x : P, x ^ 2 = 1) ∨ Nonempty (P ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (P ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow4 : ∀ x : P, x ^ 4 = 1 := fun x ↦ by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP x
    have hk_lt : k < 3 := by
      by_contra hge; push Not at hge
      have h8 : 8 ∣ 2 ^ k := show 2 ^ 3 ∣ 2 ^ k from Nat.pow_dvd_pow 2 hge
      exact hDCI.not_eight_dvd_orderOf x (hk ▸ h8)
    refine orderOf_dvd_iff_pow_eq_one.mp (hk ▸ ?_)
    rcases k with _ | _ | _ | _
    · simp
    · simp
    · simp
    · omega
  by_cases hsq : ∀ x : P, x ^ 2 = 1
  · exact Or.inl ⟨isMulCommutative_of_sq_eq_one hsq, hsq⟩
  · push Not at hsq
    obtain ⟨a, ha2⟩ := hsq
    have ha_ord : orderOf a = 4 := by
      have h4 : a ^ (2 ^ 2) = 1 := hpow4 a
      have h2 : a ^ (2 ^ 1) ≠ 1 := by simpa using ha2
      simpa using orderOf_eq_prime_pow h2 h4
    let z : P := a ^ 2
    have hz1 : z ≠ 1 := ha2
    have hz2 : z ^ 2 = 1 := by dsimp [z]; rw [← pow_mul]; exact hpow4 a
    have : Nontrivial P := ⟨⟨a, 1, fun h ↦ ha2 (by simp [h])⟩⟩
    obtain ⟨z₀, hz₀_cent, hz₀_ne, hz₀_sq⟩ := exists_central_involution_of_isPGroup_two hP
    have hmem_cent : ∀ t : P, t ≠ 1 → t ^ 2 = 1 → t ∈ Subgroup.center P := fun t ht1 ht2 ↦
      mem_center_of_orderOf_eq_prime_of_isDCI hDCI hz₀_cent (orderOf_eq_prime hz₀_sq hz₀_ne)
        (orderOf_eq_prime ht2 ht1)
    have hz_cent : z ∈ Subgroup.center P := hmem_cent z hz1 hz2
    have huniq_inv : ∀ t : P, t ≠ 1 → t ^ 2 = 1 → t = z := fun t ht1 ht2 ↦ by
      by_contra htz
      obtain ⟨K, hcardK, hK2⟩ := card_kleinFour_subgroup hz1 ht1 htz hz2 ht2
        (Subgroup.mem_center_iff.mp hz_cent t).symm
      obtain ⟨e⟩ := hDCI.nonempty_mulEquiv_of_natCard_eq
        (show Nat.card (Subgroup.zpowers a) = Nat.card K by rw [Nat.card_zpowers, ha_ord, hcardK])
      have ha2' : (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) ^ 2 = 1 :=
        e.injective (by rw [map_pow, map_one]; exact hK2 _)
      exact ha2 (congrArg Subtype.val ha2')
    have hx_sq : ∀ x : P, x ^ 2 = 1 ∨ x ^ 2 = z := fun x ↦ by
      by_cases hx2 : x ^ 2 = 1
      · exact .inl hx2
      · exact .inr (huniq_inv (x ^ 2) hx2 (by rw [← pow_mul]; exact hpow4 x))
    have hzp_norm : (Subgroup.zpowers z).Normal :=
      Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_cent)
    have hcomm_quot : IsMulCommutative (P ⧸ Subgroup.zpowers z) :=
      isMulCommutative_of_sq_eq_one fun w ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        rcases hx_sq x with h | h <;> simp [h, Subgroup.mem_zpowers]
    have hcomm_mem : ∀ x y : P, x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = z := fun x y ↦ by
      have hc : (x * y)⁻¹ * (y * x) ∈ Subgroup.zpowers z :=
        QuotientGroup.eq.mp (hcomm_quot.1.1 (QuotientGroup.mk x) (QuotientGroup.mk y))
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z := by
        have hconj_eq : x * y * x⁻¹ * y⁻¹ = (x * y) * ((x * y)⁻¹ * (y * x))⁻¹ * (x * y)⁻¹ := by
          group
        rw [hconj_eq]
        exact hzp_norm.conj_mem _ (Subgroup.inv_mem _ hc) _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← hk]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← two_mul, zpow_mul, show z ^ (2 : ℤ) = 1 by simpa using hz2, one_zpow]
      · right; rw [zpow_add, zpow_mul, show z ^ (2 : ℤ) = 1 by simpa using hz2,
          one_zpow, one_mul, zpow_one]
    have hcomm_zpowers : ∀ x y : P, x ^ 2 = z → y ^ 2 = z → Commute x y →
        y ∈ Subgroup.zpowers x := fun x y hx hy hxy ↦ by
      have hsq1 : (x * y) ^ 2 = 1 := by rw [hxy.mul_pow, hx, hy, ← sq, hz2]
      rcases eq_or_ne (x * y) 1 with h1 | hne1
      · refine ⟨(-1 : ℤ), ?_⟩
        change x ^ (-1 : ℤ) = y
        rw [zpow_neg, zpow_one]; exact (eq_inv_of_mul_eq_one_right h1).symm
      · have hyx : y = x := mul_left_cancel ((huniq_inv _ hne1 hsq1).trans (by rw [← hx, sq]))
        rw [hyx]; exact Subgroup.mem_zpowers x
    by_cases htop : Subgroup.zpowers a = ⊤
    · refine Or.inr (Or.inl ⟨(zmodMulEquivOfGenerator (fun x ↦ htop ▸ Subgroup.mem_top x) ?_).symm⟩)
      rw [← ha_ord, ← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
    · obtain ⟨b, hb_not⟩ : ∃ b : P, b ∉ Subgroup.zpowers a := by
        by_contra hall; push Not at hall; exact htop ((Subgroup.eq_top_iff' _).mpr hall)
      have hb2 : b ^ 2 = z := (hx_sq b).resolve_left fun h ↦ by
        rcases eq_or_ne b 1 with rfl | hb1
        · exact hb_not (Subgroup.one_mem _)
        · exact hb_not (huniq_inv b hb1 h ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers a) 2)
      have hcomm_ab : a * b * a⁻¹ * b⁻¹ = z := (hcomm_mem a b).resolve_left fun h1 ↦
        hb_not (hcomm_zpowers a b rfl hb2 (by
          calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [h1, one_mul]))
      have hconj : b * a * b⁻¹ = a⁻¹ := by
        have ha_inv : a⁻¹ = a * z :=
          (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hpow4 a)).symm.trans
            (by dsimp [z]; rw [pow_succ', sq])
        have hconj1 : b * a⁻¹ * b⁻¹ = a := by
          calc b * a⁻¹ * b⁻¹ = a⁻¹ * (a * b * a⁻¹ * b⁻¹) := by group
            _ = a * z ^ 2 := by rw [hcomm_ab, ha_inv, sq, mul_assoc]
            _ = a := by rw [hz2, mul_one]
        calc b * a * b⁻¹ = (b * a⁻¹ * b⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [hconj1]
      obtain ⟨toP, htoP_inj, htoP_a, htoP_b⟩ :=
        quaternion_iso_from_presentation ha_ord hb2 hconj hb_not
      have htoP_surj : Function.Surjective toP := fun c ↦ by
        by_cases hc : c ∈ toP.range
        · exact hc
        · exfalso
          have ha_mem : a ∈ toP.range := ⟨.a 1, htoP_a⟩
          have hb_mem : b ∈ toP.range := ⟨.xa 0, htoP_b⟩
          have hc_not_a : c ∉ Subgroup.zpowers a := fun h ↦ hc ((Subgroup.zpowers_le.mpr ha_mem) h)
          have hc2 : c ^ 2 = z := (hx_sq c).resolve_left fun h ↦ by
            rcases eq_or_ne c 1 with rfl | hc1
            · exact hc toP.range.one_mem
            · exact hc_not_a (huniq_inv c hc1 h ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers a) 2)
          have hca_eq : c * a = z * a * c := by
            have hca_z : c * a * c⁻¹ * a⁻¹ = z := (hcomm_mem c a).resolve_left fun h1 ↦
              hc_not_a (hcomm_zpowers a c rfl hc2 (by
                calc a * c = (c * a * c⁻¹ * a⁻¹)⁻¹ * (c * a) := by group
                  _ = c * a := by rw [h1, inv_one, one_mul]))
            calc c * a = (c * a * c⁻¹ * a⁻¹) * (a * c) := by group
              _ = z * a * c := by rw [hca_z, mul_assoc]
          have hcb_eq : c * b = z * b * c := by
            have hcb_z : c * b * c⁻¹ * b⁻¹ = z := (hcomm_mem c b).resolve_left fun h1 ↦
              hc ((Subgroup.zpowers_le.mpr hb_mem) (hcomm_zpowers b c hb2 hc2 (by
                calc b * c = (c * b * c⁻¹ * b⁻¹)⁻¹ * (c * b) := by group
                  _ = c * b := by rw [h1, inv_one, one_mul])))
            calc c * b = (c * b * c⁻¹ * b⁻¹) * (b * c) := by group
              _ = z * b * c := by rw [hcb_z, mul_assoc]
          have hcab_comm : Commute (a * b) c := by
            have hza : a * z = z * a := Subgroup.mem_center_iff.mp hz_cent a
            have hzc : z * (a * z) = a * z ^ 2 := by
              calc z * (a * z) = z * (z * a) := by rw [hza]
                _ = (z * z) * a := (mul_assoc _ _ _).symm
                _ = z * (a * z) := by rw [mul_assoc, ← hza]
                _ = a * z ^ 2 := by rw [← mul_assoc, ← hza, mul_assoc, ← sq]
            symm
            calc c * (a * b) = z * (a * (c * b)) := by rw [← mul_assoc, hca_eq]; group
              _ = (z * (a * z)) * b * c := by rw [hcb_eq]; group
              _ = (a * b) * c := by rw [hzc, hz2, mul_one, mul_assoc]
          have hab2 : (a * b) ^ 2 = z := by
            have h1 : a * b * a = b := by
              calc a * b * a = a * (b * a * b⁻¹) * b := by group
                _ = b := by rw [hconj]; group
            calc (a * b) ^ 2 = (a * b) * (a * b) := sq _
              _ = (a * b * a) * b := by rw [← mul_assoc]
              _ = z := by rw [h1, ← sq, hb2]
          exact hc ((Subgroup.zpowers_le.mpr (toP.range.mul_mem ha_mem hb_mem))
            (hcomm_zpowers (a * b) c hab2 hc2 hcab_comm))
      exact Or.inr (Or.inr ⟨(MulEquiv.ofBijective toP ⟨htoP_inj, htoP_surj⟩).symm⟩)

end PrimaryDCI

end Group
