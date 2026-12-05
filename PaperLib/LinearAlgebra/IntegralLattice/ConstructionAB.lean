module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Pi
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Dual
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum

/-!
# Generalized Construction A and Construction B on Type `A` Root Lattices

Fundamental weights, Weyl vectors, Coxeter isometries, and Generalized Construction A/B on
orthogonal sums of type `A` root lattices (`typeAPiLattice`).

## Main declarations
* `typeAFundamentalWeightAt`, `typeAWeylVector`, `typeACoxeterIsometry`,
  `orderOf_typeACoxeterIsometry`, `typeACoxeterIsometry_pow_fixed_iff`,
  `typeACoxeterNegEigenIsometry`, `half_sum_typeACoxeterNegEigenVec_sub_mem`.
* `typeAPiLattice`, `piFundamentalWeight`, `piChiVector`, `typeAPiDiscriminantEquiv`,
  `genConstACarrier`, `genConstBCarrier`, `piCoxeterMap`, `genConstACarrier_eq_sup_span`,
  `form_piFundamentalWeight_self_mem_even_iff`, `relIndex_genConstBCarrier_eq_lcm_iff`,
  `piCoxeterMap_preserves_genConstBCarrier_iff`, `piCoxeterMap_fixedPointFree_and_order_iff`,
  `a1EightGlueCode`, `a1EightConstB_spec`.
-/
public section
namespace TauCeti.IntegralLattice
open Finset
private noncomputable abbrev toZS (m : ℕ) := typeAIsometryZeroSumLattice m

/-! ## Fundamental weights and Weyl vector of type `A` -/

/-- The `j`-th fundamental weight of `typeARootLattice m` (`1 ≤ j ≤ m`, and `0` otherwise). -/
@[expose] noncomputable def typeAFundamentalWeightAt (m j : ℕ) : Fin m → ℚ := fun r ↦
  if j = 0 ∨ m < j then 0
  else ((min (r.1 + 1) j * (m + 1 - max (r.1 + 1) j) : ℕ) : ℚ) / ((m : ℚ) + 1)

theorem typeAFundamentalWeightAt_def (m j : ℕ) (r : Fin m) :
    typeAFundamentalWeightAt m j r = if j = 0 ∨ m < j then 0
      else ((min (r.1 + 1) j * (m + 1 - max (r.1 + 1) j) : ℕ) : ℚ) / ((m : ℚ) + 1) := rfl

@[simp] theorem typeAFundamentalWeightAt_zero (m : ℕ) : typeAFundamentalWeightAt m 0 = 0 :=
  funext fun _ ↦ by simp [typeAFundamentalWeightAt]

@[simp] theorem typeAFundamentalWeightAt_one (m : ℕ) :
    typeAFundamentalWeightAt m 1 = typeAFundamentalWeight m := funext fun r ↦ by
  have hm : ¬ m < 1 := by have := r.isLt; omega
  simp [typeAFundamentalWeightAt, typeAFundamentalWeight_apply, hm, Nat.cast_sub r.isLt.le]

private theorem toZS_apply (m : ℕ) (x : Fin m → ℚ) (k : Fin (m + 1)) :
    (toZS m x : Fin (m + 1) → ℚ) k = (if h : k.1 < m then x ⟨k.1, h⟩ else 0) -
      if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0 := by
  conv_lhs => rw [← sum_smul_typeASimpleRoot x, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toZS, typeAIsometryZeroSumLattice_typeASimpleRoot, zeroSumSimpleRoot_apply,
    mul_sub, sum_sub_distrib]; congr 1 <;> split_ifs with h
  · rw [sum_eq_single ⟨k.1, h⟩ (fun _ _ hr ↦ by simp [Fin.ext_iff, Ne.symm (Fin.val_ne_of_ne hr)])
      (by simp)]; simp
  · exact sum_eq_zero fun r _ ↦ by simp [Fin.ext_iff, show k.1 ≠ r.1 by omega]
  · rw [sum_eq_single ⟨k.1 - 1, by omega⟩ (fun r _ hr ↦ by
      have : k.1 ≠ r.1 + 1 := fun e ↦ hr (Fin.ext (by dsimp; omega))
      simp [Fin.ext_iff, this]) (by simp)]; simp [Nat.sub_add_cancel h]
  · exact sum_eq_zero fun r _ ↦ by simp [Fin.ext_iff, show k.1 ≠ r.1 + 1 by omega]

private theorem toZS_fw_apply {m j : ℕ} (hjm : j ≤ m) (k : Fin (m + 1)) :
    (toZS m (typeAFundamentalWeightAt m j) : Fin (m + 1) → ℚ) k =
      (if k.1 < j then (1 : ℚ) else 0) - (j : ℚ) / ((m : ℚ) + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos; · simp
  let f (t : ℕ) : ℚ := ((min t j * (m + 1 - max t j) : ℕ) : ℚ) / ((m : ℚ) + 1)
  have hnot : ¬ (j = 0 ∨ m < j) := by omega
  have hf (t : ℕ) (ht : t ≤ m + 1) :
      f t = ((min t j : ℕ) : ℚ) * ((m : ℚ) + 1 - ((max t j : ℕ) : ℚ)) / ((m : ℚ) + 1) := by
    simp only [f]; rw [Nat.cast_mul, Nat.cast_sub (max_le ht (by omega))]; push_cast; rfl
  rw [toZS_apply, show (if h : k.1 < m then typeAFundamentalWeightAt m j ⟨k.1, h⟩ else 0) =
      f (k.1 + 1) by split_ifs with h; · simp [f, typeAFundamentalWeightAt, hnot]
                     · simp [f, show k.1 = m by omega, max_eq_left (by omega : j ≤ m + 1)],
    show (if h : 0 < k.1 then typeAFundamentalWeightAt m j ⟨k.1 - 1, by omega⟩ else 0) = f k.1 by
      split_ifs with h; · simp [f, typeAFundamentalWeightAt, hnot, Nat.sub_add_cancel h]
      · simp [f, show k.1 = 0 by omega], hf _ k.isLt, hf _ k.isLt.le]
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  split_ifs with hlt
  · simp only [min_eq_left (by omega : k.1 + 1 ≤ j), max_eq_right (by omega : k.1 + 1 ≤ j),
      min_eq_left hlt.le, max_eq_right hlt.le]; push_cast; field_simp; ring
  · simp only [min_eq_right (by omega : j ≤ k.1 + 1), max_eq_left (by omega : j ≤ k.1 + 1),
      min_eq_right (by omega : j ≤ k.1), max_eq_left (by omega : j ≤ k.1)]
    push_cast; field_simp; ring

private theorem sum_fin_ite_lt {n j : ℕ} (hjn : j ≤ n) (f : ℕ → ℚ) :
    ∑ k : Fin n, (if k.1 < j then f k.1 else 0) = ∑ x ∈ range j, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x < j then f x else 0) n, ← sum_filter,
    show (range n).filter (· < j) = range j by ext x; simp [mem_filter, mem_range]; omega]

/-- For `j ≤ m`, `ω_j` pairs to `1` with `α_{j-1}` (when `1 ≤ j`) and to `0` otherwise. -/
theorem form_typeAFundamentalWeightAt_simpleRoot {m j : ℕ} (hjm : j ≤ m) (r : Fin m) :
    (typeARootLattice m).form (typeAFundamentalWeightAt m j) (typeASimpleRoot m r) =
      if r.1 + 1 = j then 1 else 0 := by
  rw [← (toZS m).map_app, zeroSumLattice_form, zeroSumForm_apply, toZS,
    typeAIsometryZeroSumLattice_typeASimpleRoot, dotProduct]
  simp only [zeroSumSimpleRoot_apply, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true]
  change (toZS m _ : Fin (m + 1) → ℚ) r.castSucc - (toZS m _ : Fin (m + 1) → ℚ) r.succ = _
  rw [toZS_fw_apply hjm, toZS_fw_apply hjm]; simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Every fundamental weight `typeAFundamentalWeightAt m j` lies in the dual lattice. -/
theorem typeAFundamentalWeightAt_mem_dualCarrier (m j : ℕ) :
    typeAFundamentalWeightAt m j ∈ (typeARootLattice m).dualCarrier := by
  by_cases hjm : j ≤ m
  · rw [mem_dualCarrier_typeARootLattice_iff]; intro a b
    change ∃ z : ℤ, (toZS m _ : Fin (m + 1) → ℚ) a - (toZS m _ : Fin (m + 1) → ℚ) b = z
    rw [toZS_fw_apply hjm, toZS_fw_apply hjm]
    exact ⟨(if a.1 < j then 1 else 0) - if b.1 < j then 1 else 0, by
      split_ifs <;> push_cast <;> ring⟩
  · exact (funext fun _ ↦ by simp [typeAFundamentalWeightAt, Nat.lt_of_not_ge hjm] :
      typeAFundamentalWeightAt m j = 0) ▸ zero_mem _

/-- The discriminant class of `ω_j` (`j ≤ m`) is `typeADiscriminantGroupEquiv m j`. -/
theorem typeAFundamentalWeightAt_class_eq {m j : ℕ} (hjm : j ≤ m) :
    (Submodule.Quotient.mk ⟨typeAFundamentalWeightAt m j,
        typeAFundamentalWeightAt_mem_dualCarrier m j⟩ : (typeARootLattice m).DiscriminantGroup) =
      typeADiscriminantGroupEquiv m (j : ZMod (m + 1)) := by
  rw [typeADiscriminantGroupEquiv_apply, ZMod.val_natCast_of_lt (by omega), ← natCast_zsmul]
  exact (mk_eq_zsmul_typeAFundamentalWeightClass_iff_forall_exists_intCast_sub _ j).mpr fun k ↦
    ⟨if k.1 < j then 1 else 0, by simpa [toZS] using toZS_fw_apply hjm k⟩

/-- The self-pairing of `ω_j` (`j ≤ m`) is `j (m + 1 - j) / (m + 1)`. -/
theorem form_typeAFundamentalWeightAt_self {m j : ℕ} (hjm : j ≤ m) :
    (typeARootLattice m).form (typeAFundamentalWeightAt m j) (typeAFundamentalWeightAt m j) =
      (j : ℚ) * ((m : ℚ) + 1 - (j : ℚ)) / ((m : ℚ) + 1) := by
  rw [← (toZS m).map_app, zeroSumLattice_form, zeroSumForm_apply, dotProduct]
  set c : ℚ := (j : ℚ) / ((m : ℚ) + 1)
  rw [sum_congr rfl fun k _ ↦ show (toZS m _ : Fin (m + 1) → ℚ) k * (toZS m _ : Fin (m + 1) → ℚ) k
      = (if k.1 < j then 1 - 2 * c else 0) + c * c by rw [toZS_fw_apply hjm]; split_ifs <;> ring,
    sum_add_distrib, sum_fin_ite_lt (by omega) (fun _ ↦ 1 - 2 * c), sum_const, sum_const,
    card_range, card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ]
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  simp only [c]; field_simp; ring

/-- The Weyl vector `ρ = ∑ j, ω_{j+1}` of `typeARootLattice m`. -/
@[expose] noncomputable def typeAWeylVector (m : ℕ) : Fin m → ℚ :=
  ∑ j : Fin m, typeAFundamentalWeightAt m (j.1 + 1)

theorem typeAWeylVector_def (m : ℕ) :
    typeAWeylVector m = ∑ j : Fin m, typeAFundamentalWeightAt m (j.1 + 1) := rfl

/-- The Weyl vector pairs to `1` with every simple root. -/
@[simp] theorem form_typeAWeylVector_simpleRoot (m : ℕ) (r : Fin m) :
    (typeARootLattice m).form (typeAWeylVector m) (typeASimpleRoot m r) = 1 := by
  rw [typeAWeylVector_def, LinearMap.BilinForm.sum_left, sum_eq_single r (fun b _ hbr ↦ by
      rw [form_typeAFundamentalWeightAt_simpleRoot b.isLt]
      exact ite_eq_right fun h ↦ hbr (Fin.ext (by omega)).symm) (by simp),
    form_typeAFundamentalWeightAt_simpleRoot r.isLt]; simp

private theorem two_mul_sum_range_rat (k : ℕ) :
    (2 : ℚ) * ∑ x ∈ range k, (x : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
  induction k with | zero => simp | succ d ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem toZS_weyl_apply (m : ℕ) (k : Fin (m + 1)) :
    (toZS m (typeAWeylVector m) : Fin (m + 1) → ℚ) k = (m : ℚ) / 2 - (k.1 : ℚ) := by
  rw [typeAWeylVector_def, map_sum, Submodule.coe_sum, Finset.sum_apply]
  simp_rw [fun j : Fin m ↦ toZS_fw_apply j.isLt k]
  rw [sum_sub_distrib, sum_congr rfl fun j _ ↦ show (if k.1 < j.1 + 1 then (1 : ℚ) else 0) =
      1 - if j.1 < k.1 then 1 else 0 by split_ifs <;> first | (exfalso; omega) | ring,
    sum_sub_distrib, sum_fin_ite_lt (Nat.lt_succ_iff.mp k.isLt) (fun _ ↦ 1), sum_const, sum_const,
    card_fin, card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ← sum_div,
    Fin.sum_univ_eq_sum_range (fun x ↦ ((x + 1 : ℕ) : ℚ)) m,
    show ∑ x ∈ range m, ((x + 1 : ℕ) : ℚ) = (∑ x ∈ range m, (x : ℚ)) + m by simp [sum_add_distrib]]
  have := two_mul_sum_range_rat m; have : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

/-- Pairing `ω_j` (`j ≤ m`) with `(m + 1)⁻¹ • ρ` equals half its self-pairing. -/
theorem form_typeAFundamentalWeightAt_weylVector {m j : ℕ} (hjm : j ≤ m) :
    (typeARootLattice m).form (typeAFundamentalWeightAt m j)
        (((m : ℚ) + 1)⁻¹ • typeAWeylVector m) =
      (1 / 2 : ℚ) * (typeARootLattice m).form
        (typeAFundamentalWeightAt m j) (typeAFundamentalWeightAt m j) := by
  rw [map_smul, smul_eq_mul, form_typeAFundamentalWeightAt_self hjm, ← (toZS m).map_app,
    zeroSumLattice_form, zeroSumForm_apply, dotProduct]
  have h0 : ∑ k : Fin (m + 1), ((m : ℚ) / 2 - (k.1 : ℚ)) = 0 := by
    simpa only [toZS_weyl_apply] using
      (mem_singleParityCheckCode _ _).mp (toZS m (typeAWeylVector m)).2
  simp only [toZS_fw_apply hjm, toZS_weyl_apply, sub_mul, sum_sub_distrib, ← mul_sum, h0, mul_zero,
    sub_zero, ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_lt (by omega) (fun x ↦ (m : ℚ) / 2 - (x : ℚ)), sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]
  have := two_mul_sum_range_rat j; have : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

/-! ## Coxeter isometry of type `A` and its `(-1)`-eigenlattice -/

private def shiftEquiv (m : ℕ) (e : ZMod (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) := Equiv.subRight e

private noncomputable def zeroSumCyclicShift (m : ℕ) :
    Isometry (zeroSumLattice m) (zeroSumLattice m) :=
  let mk (σ : Fin (m + 1) ≃ Fin (m + 1)) (y : singleParityCheckCode ℚ (Fin (m + 1))) :
      singleParityCheckCode ℚ (Fin (m + 1)) := ⟨fun k ↦ (y : Fin (m + 1) → ℚ) (σ k),
    (mem_singleParityCheckCode _ _).mpr <| (Equiv.sum_comp σ _).trans
      ((mem_singleParityCheckCode _ _).mp y.2)⟩
  ⟨⟨⟨⟨⟨mk (shiftEquiv m 1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk (shiftEquiv m 1).symm,
    fun _ ↦ Subtype.ext <| funext fun k ↦ congrArg _ ((shiftEquiv m 1).apply_symm_apply k),
    fun _ ↦ Subtype.ext <| funext fun k ↦ congrArg _ ((shiftEquiv m 1).symm_apply_apply k)⟩,
    fun x y ↦ by simp only [zeroSumLattice_form, zeroSumForm_apply, dotProduct]
                 exact Equiv.sum_comp (shiftEquiv m 1) fun k ↦
                   (x : Fin (m + 1) → ℚ) k * (y : Fin (m + 1) → ℚ) k⟩, by
    ext y; rw [Submodule.mem_map_equiv, mem_zeroSumLattice_carrier_iff,
      mem_zeroSumLattice_carrier_iff]
    exact Equiv.forall_congr_right (q := fun k ↦ ∃ z : ℤ, (y : Fin (m + 1) → ℚ) k = z)
      (shiftEquiv m 1).symm⟩

/-- The Coxeter isometry of `typeARootLattice m` (`α_r ↦ α_{r+1}`, `α_{m-1} ↦ - ∑ r, α_r`). -/
noncomputable def typeACoxeterIsometry (m : ℕ) :
    Isometry (typeARootLattice m) (typeARootLattice m) :=
  ((toZS m).trans (zeroSumCyclicShift m)).trans (toZS m).symm

private theorem toZS_coxeter_pow (m e : ℕ) (x : Fin m → ℚ) (k : Fin (m + 1)) :
    (toZS m (((typeACoxeterIsometry m) ^ e) x) : Fin (m + 1) → ℚ) k =
      (toZS m x : Fin (m + 1) → ℚ) (shiftEquiv m (e : ZMod (m + 1)) k) := by
  have h1 (v : Fin m → ℚ) (l : Fin (m + 1)) : (toZS m (typeACoxeterIsometry m v) :
      Fin (m + 1) → ℚ) l = (toZS m v : Fin (m + 1) → ℚ) (shiftEquiv m 1 l) := by
    simp only [typeACoxeterIsometry, Isometry.trans_apply, Isometry.apply_symm_apply]; rfl
  induction e generalizing k with
  | zero => rw [pow_zero, Isometry.one_apply, Nat.cast_zero]
            exact congrArg (toZS m x : Fin (m + 1) → ℚ) (sub_zero (k : ZMod (m + 1))).symm
  | succ d ih =>
    rw [pow_succ', Isometry.mul_apply, h1, ih]; exact congrArg (toZS m x : Fin (m + 1) → ℚ) (by
      let k' : ZMod (m + 1) := k
      change (k' - 1) - (d : ZMod (m + 1)) = k' - ((d + 1 : ℕ) : ZMod (m + 1)); push_cast; ring)

private theorem shift_symm_val (m : ℕ) (k : Fin (m + 1)) (e : ℕ) :
    ((shiftEquiv m (e : ZMod (m + 1))).symm k).1 = (k.1 + e) % (m + 1) := by
  let k' : ZMod (m + 1) := k; change (k' + (e : ZMod (m + 1))).val = (k'.val + e) % (m + 1)
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

private theorem shift_nat_val {m e : ℕ} (he : e ≤ m + 1) (k : Fin (m + 1)) :
    (shiftEquiv m (e : ZMod (m + 1)) k).1 = if e ≤ k.1 then k.1 - e else k.1 + (m + 1) - e := by
  have h := shift_symm_val m (shiftEquiv m (e : ZMod (m + 1)) k) e
  rw [Equiv.symm_apply_apply] at h; set v := (shiftEquiv m (e : ZMod (m + 1)) k).1
  have hv := (shiftEquiv m (e : ZMod (m + 1)) k).isLt
  by_cases hlt : v + e < m + 1
  · rw [Nat.mod_eq_of_lt hlt] at h; rw [ite_eq_left (by omega : e ≤ k.1)]; omega
  · rw [show v + e = (v + e - (m + 1)) + (m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h; rw [ite_eq_right (by omega : ¬ e ≤ k.1)]; omega

/-- The Coxeter isometry sends `α_r` to `α_{r+1}` when `r + 1 < m`. -/
theorem typeACoxeterIsometry_simpleRoot_of_lt {m : ℕ} (r : Fin m) (hr : r.1 + 1 < m) :
    typeACoxeterIsometry m (typeASimpleRoot m r) = typeASimpleRoot m ⟨r.1 + 1, hr⟩ := by
  apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
  rw [← pow_one (typeACoxeterIsometry m), toZS_coxeter_pow, toZS,
    typeAIsometryZeroSumLattice_typeASimpleRoot, typeAIsometryZeroSumLattice_typeASimpleRoot,
    zeroSumSimpleRoot_apply, zeroSumSimpleRoot_apply]
  simp only [Fin.ext_iff, shift_nat_val (Nat.succ_le_succ (Nat.zero_le m)), Fin.val_castSucc,
    Fin.val_succ]; split_ifs <;> first | (exfalso; omega) | ring

/-- The Coxeter isometry sends the last simple root `α_{m-1}` to `- ∑ r, α_r`. -/
theorem typeACoxeterIsometry_simpleRoot_last {m : ℕ} (hm : 0 < m) :
    typeACoxeterIsometry m (typeASimpleRoot m ⟨m - 1, Nat.sub_lt hm one_pos⟩) =
      -∑ r : Fin m, typeASimpleRoot m r := by
  apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
  have hsum : ∑ r : Fin m, typeASimpleRoot m r = fun _ ↦ 1 := by
    simpa only [one_smul] using sum_smul_typeASimpleRoot (fun _ : Fin m ↦ (1 : ℚ))
  rw [← pow_one (typeACoxeterIsometry m), toZS_coxeter_pow, hsum, map_neg, Submodule.coe_neg,
    Pi.neg_apply, toZS, typeAIsometryZeroSumLattice_typeASimpleRoot, zeroSumSimpleRoot_apply,
    show (typeAIsometryZeroSumLattice m (fun _ ↦ 1) : Fin (m + 1) → ℚ) k = _ from toZS_apply ..]
  simp only [Fin.ext_iff, shift_nat_val (Nat.succ_le_succ (Nat.zero_le m)), Fin.val_castSucc,
    Fin.val_succ]; split_ifs <;> first | (exfalso; omega) | ring

/-- The `(m + 1)`-th power of `typeACoxeterIsometry m` is the identity. -/
theorem typeACoxeterIsometry_pow_succ_eq_one (m : ℕ) : (typeACoxeterIsometry m) ^ (m + 1) = 1 := by
  apply Isometry.ext; intro x; apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
  rw [toZS_coxeter_pow, Isometry.one_apply, ZMod.natCast_self]
  exact congrArg (toZS m x : Fin (m + 1) → ℚ) (sub_zero (k : ZMod (m + 1)))

/-- The Coxeter isometry of `typeARootLattice m` has exact order `m + 1`. -/
@[simp] theorem orderOf_typeACoxeterIsometry (m : ℕ) :
    orderOf (typeACoxeterIsometry m) = m + 1 := by
  refine (orderOf_eq_iff (Nat.succ_pos m)).mpr ⟨typeACoxeterIsometry_pow_succ_eq_one m,
    fun d hlt hpos hpow ↦ ?_⟩
  have h := congrArg (fun f : Isometry (typeARootLattice m) (typeARootLattice m) ↦
    (toZS m (f (typeASimpleRoot m ⟨0, by omega⟩)) : Fin (m + 1) → ℚ) ⟨d, hlt⟩) hpow
  rw [toZS_coxeter_pow, Isometry.one_apply, toZS, typeAIsometryZeroSumLattice_typeASimpleRoot,
    zeroSumSimpleRoot_apply, zeroSumSimpleRoot_apply] at h
  simp only [Fin.ext_iff, shift_nat_val hlt.le, Fin.val_castSucc, Fin.val_succ] at h
  split_ifs at h <;> first | omega | norm_num at h

/-- `(typeACoxeterIsometry m) ^ e` is fixed-point free iff `Nat.Coprime e (m + 1)`. -/
theorem typeACoxeterIsometry_pow_fixed_iff (m e : ℕ) :
    (∀ x : Fin m → ℚ, ((typeACoxeterIsometry m) ^ e) x = x → x = 0) ↔
      Nat.Coprime e (m + 1) := by
  refine ⟨fun hfix ↦ by_contra fun hnc ↦ ?_, fun hcop x hx ↦ ?_⟩
  · set d := Nat.gcd e (m + 1); have hd_m : d ∣ m + 1 := Nat.gcd_dvd_right e (m + 1)
    have hd_gt : 1 < d := by
      have := Nat.gcd_pos_of_pos_right e (by positivity : 0 < m + 1); have : d ≠ 1 := hnc; omega
    let f (k : Fin (m + 1)) : ℚ := if k.1 % d = 0 then 1 else 0
    let y : singleParityCheckCode ℚ (Fin (m + 1)) := ⟨fun k ↦ f k - f (shiftEquiv m 1 k),
      (mem_singleParityCheckCode _ _).mpr <| by
        rw [sum_sub_distrib, Equiv.sum_comp (shiftEquiv m 1) f, sub_self]⟩
    have hf (k : Fin (m + 1)) : f (shiftEquiv m (e : ZMod (m + 1)) k) = f k := by
      have h := congrArg (· % d) (shift_symm_val m (shiftEquiv m (e : ZMod (m + 1)) k) e)
      rw [Equiv.symm_apply_apply, Nat.mod_mod_of_dvd _ hd_m, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left e (m + 1)), add_zero, Nat.mod_mod] at h
      simp [f, h]
    have hx_fix : ((typeACoxeterIsometry m) ^ e) ((toZS m).symm y) = (toZS m).symm y := by
      apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
      rw [toZS_coxeter_pow, Isometry.apply_symm_apply]
      have hc : shiftEquiv m 1 (shiftEquiv m (e : ZMod (m + 1)) k) =
          shiftEquiv m (e : ZMod (m + 1)) (shiftEquiv m 1 k) := by
        let k' : ZMod (m + 1) := k; exact sub_right_comm k' _ _
      change f _ - f (shiftEquiv m 1 (shiftEquiv m _ k)) = f k - f (shiftEquiv m 1 k)
      rw [hf, hc, hf]
    have hy0 := congrFun (congrArg Subtype.val (congrArg (toZS m) (hfix _ hx_fix))) 0
    rw [Isometry.apply_symm_apply, map_zero, Submodule.coe_zero, Pi.zero_apply] at hy0
    have h1 : (shiftEquiv m 1 0).1 = m := by simpa using shift_nat_val (Nat.le_add_left 1 m) 0
    have hmd : (shiftEquiv m 1 0).1 % d ≠ 0 := fun h0 ↦ by
      rw [h1] at h0
      have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h0)).mp hd_m); omega
    change f 0 - f (shiftEquiv m 1 0) = 0 at hy0; simp [f, hmd] at hy0
  · apply EquivLike.injective (toZS m); apply Subtype.ext
    let y : ZMod (m + 1) → ℚ := (toZS m x : Fin (m + 1) → ℚ)
    have hconst (t : ℕ) : y ((t : ZMod (m + 1)) * (e : ZMod (m + 1))) = y 0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := toZS_coxeter_pow m e x
          ((((t + 1 : ℕ) : ZMod (m + 1)) * (e : ZMod (m + 1))) : Fin (m + 1))
        rw [hx] at h1
        exact h1.trans ((congrArg y (by
          change ((t + 1 : ℕ) : ZMod (m + 1)) * e - e = _; push_cast; ring)).trans ih)
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime e (m + 1)).mpr hcop
    have hall (k : ZMod (m + 1)) : y k = y 0 := by
      rw [← show ((k * (u⁻¹ : (ZMod (m + 1))ˣ)).val : ZMod (m + 1)) * (e : ZMod (m + 1)) = k by
        rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]]; exact hconst _
    have hy0 : y 0 = 0 := (mul_eq_zero.mp (by
      have hsum : ∑ k : Fin (m + 1), y k = 0 := (mem_singleParityCheckCode _ _).mp (toZS m x).2
      rwa [show ∑ k : Fin (m + 1), y k = ((m : ℚ) + 1) * y 0 by
        calc ∑ k : Fin (m + 1), y k = ∑ _k : Fin (m + 1), y 0 := sum_congr rfl fun k _ ↦ hall k
          _ = ((m : ℚ) + 1) * y 0 := by simp] at hsum)).resolve_left (by positivity)
    funext k; rw [map_zero, Submodule.coe_zero, Pi.zero_apply]; exact (hall k).trans hy0

/-- `typeACoxeterIsometry m` has no nonzero fixed points. -/
theorem typeACoxeterIsometry_fixed_iff (m : ℕ) (x : Fin m → ℚ) :
    typeACoxeterIsometry m x = x ↔ x = 0 :=
  ⟨fun hx ↦ ((typeACoxeterIsometry_pow_fixed_iff m 1).mpr (Nat.coprime_one_left (m + 1))) x
    (by simpa using hx), fun hx ↦ by simp [hx]⟩

/-- Action of `typeACoxeterIsometry m` on the `j`-th fundamental weight (`j ≤ m`). -/
theorem typeACoxeterIsometry_fundamentalWeightAt {m j : ℕ} (hjm : j ≤ m) :
    typeACoxeterIsometry m (typeAFundamentalWeightAt m j) =
      typeAFundamentalWeightAt m j - ∑ r : Fin m, if r.1 < j then typeASimpleRoot m r else 0 := by
  apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
  have hsum : (∑ r : Fin m, if r.1 < j then typeASimpleRoot m r else 0) =
      fun r : Fin m ↦ if r.1 < j then (1 : ℚ) else 0 := by
    simpa only [ite_smul, one_smul, zero_smul] using
      sum_smul_typeASimpleRoot (fun r : Fin m ↦ if r.1 < j then (1 : ℚ) else 0)
  rw [← pow_one (typeACoxeterIsometry m), toZS_coxeter_pow, hsum, map_sub, Submodule.coe_sub,
    Pi.sub_apply, toZS_fw_apply hjm, toZS_fw_apply hjm, toZS_apply,
    shift_nat_val (Nat.succ_le_succ (Nat.zero_le m))]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Action of `typeACoxeterIsometry m` on the Weyl vector: `g(ρ) = ρ - (m + 1) ω₁`. -/
theorem typeACoxeterIsometry_weylVector (m : ℕ) :
    typeACoxeterIsometry m (typeAWeylVector m) =
      typeAWeylVector m - ((m : ℚ) + 1) • typeAFundamentalWeight m := by
  apply EquivLike.injective (toZS m); apply Subtype.ext; funext k
  rw [← pow_one (typeACoxeterIsometry m), toZS_coxeter_pow, map_sub, map_smul, Submodule.coe_sub,
    Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toZS_weyl_apply, toZS_weyl_apply,
    toZS, typeAIsometryZeroSumLattice_typeAFundamentalWeight_apply,
    shift_nat_val (Nat.succ_le_succ (Nat.zero_le m))]
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  by_cases hk : 1 ≤ k.1
  · rw [ite_eq_left hk, ite_eq_right fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega, Nat.cast_sub hk, Nat.cast_one]
    field_simp; ring
  · have hk0 : k.1 = 0 := by omega
    rw [ite_eq_right hk, ite_eq_left (Fin.ext hk0), hk0]; simp; field_simp; ring

/-- The Coxeter isometry acts trivially on the discriminant group of `typeARootLattice m`. -/
theorem typeACoxeterIsometry_discriminantGroupEquiv (m : ℕ)
    (c : (typeARootLattice m).DiscriminantGroup) :
    (typeACoxeterIsometry m).discriminantGroupEquiv c = c := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((zmultiples_typeAFundamentalWeightClass m).symm ▸ AddSubgroup.mem_top c)
  rw [map_zsmul]; congr 1
  rw [← mk_typeAFundamentalWeightDual, Isometry.discriminantGroupEquiv_mk,
    discriminantGroup_mk_eq_iff, Submodule.coe_sub, Isometry.coe_dualCarrierEquiv_apply,
    coe_typeAFundamentalWeightDual, ← typeAFundamentalWeightAt_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (typeACoxeterIsometry 0 _ - _) 0]; exact zero_mem _
  · rw [typeACoxeterIsometry_fundamentalWeightAt hm, sub_sub_cancel_left, neg_mem_iff]
    exact Submodule.sum_mem _ fun r _ ↦ by
      split_ifs; · rw [← coe_typeASimpleRootBasis_apply]; exact (typeASimpleRootBasis m r).2
      · exact zero_mem _

/-- `g^{-e}((m + 1)⁻¹ • ρ) - (m + 1)⁻¹ • ρ - ω_e ∈ A_m`. -/
theorem typeACoxeterIsometry_pow_inv_chi_sub_mem (m : ℕ) (e : ZMod (m + 1)) :
    ((typeACoxeterIsometry m) ^ e.val).symm (((m : ℚ) + 1)⁻¹ • typeAWeylVector m) -
        ((m : ℚ) + 1)⁻¹ • typeAWeylVector m - typeAFundamentalWeightAt m e.val ∈
      (typeARootLattice m).carrier := by
  rw [← (toZS m).apply_mem_carrier_iff, mem_zeroSumLattice_carrier_iff]; intro k
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hsymm := toZS_coxeter_pow m e.val
    (((typeACoxeterIsometry m) ^ e.val).symm (((m : ℚ) + 1)⁻¹ • typeAWeylVector m))
    ((shiftEquiv m (e.val : ZMod (m + 1))).symm k)
  rw [Isometry.apply_symm_apply, Equiv.apply_symm_apply] at hsymm
  rw [map_sub, map_sub, Submodule.coe_sub, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, ← hsymm,
    map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
    toZS_weyl_apply, toZS_weyl_apply, toZS_fw_apply (Nat.lt_succ_iff.mp e.val_lt), shift_symm_val]
  refine ⟨(((k.1 + e.val) / (m + 1) : ℕ) : ℤ) - if k.1 < e.val then 1 else 0, ?_⟩
  have hdiv := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod (k.1 + e.val) (m + 1))
  push_cast at hdiv; simp only [Int.cast_sub, Int.cast_natCast, apply_ite Int.cast, Int.cast_one,
    Int.cast_zero]; field_simp; linarith
/-! ### The `(-1)`-eigenlattice of `g^{s+1}` on `A_{2s+1}` -/

/-- The `(-1)`-eigensubmodule of `(typeACoxeterIsometry (2 * s + 1)) ^ (s + 1)` in `A_{2s+1}`. -/
noncomputable def typeACoxeterNegEigenSubmodule (s : ℕ) :
    Submodule ℤ (typeARootLattice (2 * s + 1)) :=
  LinearMap.ker ((((typeACoxeterIsometry (2 * s + 1)) ^ (s + 1)).carrierEquiv :
    typeARootLattice (2 * s + 1) →ₗ[ℤ] typeARootLattice (2 * s + 1)) + LinearMap.id)

@[simp] theorem mem_typeACoxeterNegEigenSubmodule_iff (s : ℕ) (x : typeARootLattice (2 * s + 1)) :
    x ∈ typeACoxeterNegEigenSubmodule s ↔
      ((typeACoxeterIsometry (2 * s + 1)) ^ (s + 1)) (x : Fin (2 * s + 1) → ℚ) =
        -(x : Fin (2 * s + 1) → ℚ) := by
  rw [typeACoxeterNegEigenSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, ← Subtype.coe_inj, Submodule.coe_add, Submodule.coe_zero,
    Isometry.coe_carrierEquiv_apply, add_eq_zero_iff_eq_neg]

/-- The `j`-th orthogonal basis vector `x_j` of the `(-1)`-eigenlattice on `A_{2s+1}`. -/
noncomputable def typeACoxeterNegEigenVec (s : ℕ) (j : Fin (s + 1)) : Fin (2 * s + 1) → ℚ :=
  (toZS (2 * s + 1)).symm ⟨Pi.single (⟨j.1, by omega⟩ : Fin (2 * s + 2)) 1 -
    Pi.single (⟨j.1 + (s + 1), by omega⟩ : Fin (2 * s + 2)) 1, by
    rw [mem_singleParityCheckCode]; simp [sum_sub_distrib]⟩

private theorem toZS_negEigenVec (s : ℕ) (j : Fin (s + 1)) (k : Fin (2 * s + 2)) :
    (toZS (2 * s + 1) (typeACoxeterNegEigenVec s j) : Fin (2 * s + 2) → ℚ) k =
      (if k.1 = j.1 then (1 : ℚ) else 0) - if k.1 = j.1 + (s + 1) then 1 else 0 := by
  rw [typeACoxeterNegEigenVec, Isometry.apply_symm_apply]; simp [Pi.single_apply, Fin.ext_iff]

theorem typeACoxeterNegEigenVec_mem_carrier (s : ℕ) (j : Fin (s + 1)) :
    typeACoxeterNegEigenVec s j ∈ (typeARootLattice (2 * s + 1)).carrier := by
  rw [← (toZS (2 * s + 1)).apply_mem_carrier_iff, mem_zeroSumLattice_carrier_iff]; intro k
  rw [toZS_negEigenVec]
  exact ⟨(if k.1 = j.1 then 1 else 0) - if k.1 = j.1 + (s + 1) then 1 else 0, by split_ifs <;> simp⟩

theorem typeACoxeterIsometry_pow_negEigenVec (s : ℕ) (j : Fin (s + 1)) :
    ((typeACoxeterIsometry (2 * s + 1)) ^ (s + 1)) (typeACoxeterNegEigenVec s j) =
      -typeACoxeterNegEigenVec s j := by
  apply EquivLike.injective (toZS (2 * s + 1)); apply Subtype.ext; funext k
  rw [toZS_coxeter_pow, map_neg, Submodule.coe_neg, Pi.neg_apply, toZS_negEigenVec,
    toZS_negEigenVec, shift_nat_val (by omega)]
  have := j.isLt; split_ifs <;> first | (exfalso; omega) | ring

theorem form_typeACoxeterNegEigenVec (s : ℕ) (i j : Fin (s + 1)) :
    (typeARootLattice (2 * s + 1)).form (typeACoxeterNegEigenVec s i)
        (typeACoxeterNegEigenVec s j) = if i = j then 2 else 0 := by
  rw [← (toZS (2 * s + 1)).map_app, zeroSumLattice_form, zeroSumForm_apply,
    typeACoxeterNegEigenVec, typeACoxeterNegEigenVec, Isometry.apply_symm_apply,
    Isometry.apply_symm_apply, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  have := i.isLt; have := j.isLt
  simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | norm_num

private theorem sum_smul_negEigenVec_eval (s : ℕ) (c : Fin (s + 1) → ℚ) (k : Fin (2 * s + 2)) :
    ∑ j : Fin (s + 1), c j *
        (toZS (2 * s + 1) (typeACoxeterNegEigenVec s j) : Fin (2 * s + 2) → ℚ) k =
      if hk : k.1 < s + 1 then c ⟨k.1, hk⟩ else -c ⟨k.1 - (s + 1), by omega⟩ := by
  simp_rw [toZS_negEigenVec]; split_ifs with hk
  · rw [sum_eq_single (⟨k.1, hk⟩ : Fin (s + 1)) (fun b _ hb ↦ by
      simp [Ne.symm (Fin.val_ne_of_ne hb), show k.1 ≠ b.1 + (s + 1) by omega]) (by simp)]; simp
  · rw [sum_eq_single (⟨k.1 - (s + 1), by omega⟩ : Fin (s + 1)) (fun b _ hb ↦ by
      have := b.isLt; have : b.1 ≠ k.1 - (s + 1) := Fin.val_ne_of_ne hb
      simp [show k.1 ≠ b.1 by omega, show k.1 ≠ b.1 + (s + 1) by omega]) (by simp),
      ite_eq_right (by omega : k.1 ≠ k.1 - (s + 1)),
      ite_eq_left (by omega : k.1 = k.1 - (s + 1) + (s + 1))]; ring

private noncomputable def negEigenCarrierEquiv (s : ℕ) :
    (pi fun _ : Fin (s + 1) ↦ typeARootLattice 1) ≃ₗ[ℤ] typeACoxeterNegEigenSubmodule s := by
  let φ (v : Fin (s + 1) → Fin 1 → ℚ) := ∑ j : Fin (s + 1), v j 0 • typeACoxeterNegEigenVec s j
  have hφ (v : Fin (s + 1) → Fin 1 → ℚ) (k : Fin (2 * s + 2)) :
      (toZS (2 * s + 1) (φ v) : Fin (2 * s + 2) → ℚ) k =
        if hk : k.1 < s + 1 then v ⟨k.1, hk⟩ 0 else -v ⟨k.1 - (s + 1), by omega⟩ 0 := by
    simp only [φ, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]; exact sum_smul_negEigenVec_eval s (fun j ↦ v j 0) k
  exact ⟨⟨⟨fun x ↦ ⟨⟨φ x.1, ((toZS (2 * s + 1)).apply_mem_carrier_iff _).mp <|
      (mem_zeroSumLattice_carrier_iff _ _).mpr fun k ↦ by
        have hx j := (mem_typeARootLattice_carrier_iff 1 _).mp ((mem_pi_carrier_iff _ _).mp x.2 j)
        rw [hφ]; split_ifs with hk
        · obtain ⟨z, hz⟩ := hx ⟨k.1, hk⟩ 0; exact ⟨z, hz.symm⟩
        · obtain ⟨z, hz⟩ := hx ⟨k.1 - (s + 1), by omega⟩ 0; exact ⟨-z, by simp [← hz]⟩⟩,
      (mem_typeACoxeterNegEigenSubmodule_iff s _).mpr <| by
        simp only [φ, map_sum, map_smul, typeACoxeterIsometry_pow_negEigenVec, smul_neg,
          sum_neg_distrib]⟩,
    fun _ _ ↦ Subtype.ext <| Subtype.ext <| by simp [φ, add_smul, sum_add_distrib]⟩,
    fun _ _ ↦ Subtype.ext <| Subtype.ext <| by
      simp only [φ, RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, smul_sum, smul_smul]⟩,
    fun y ↦ ⟨fun j _ ↦ (toZS (2 * s + 1) y.1 : Fin (2 * s + 2) → ℚ) ⟨j.1, by omega⟩,
      (mem_pi_carrier_iff _ _).mpr fun j ↦ (mem_typeARootLattice_carrier_iff 1 _).mpr fun _ ↦ by
        obtain ⟨z, hz⟩ := (mem_zeroSumLattice_carrier_iff (2 * s + 1) _).mp
          (((toZS (2 * s + 1)).apply_mem_carrier_iff _).mpr y.1.2) ⟨j.1, by omega⟩
        exact ⟨z, hz.symm⟩⟩,
    fun _ ↦ Subtype.ext <| funext fun j ↦ funext fun r ↦ by fin_cases r; simp [hφ, j.isLt],
    fun y ↦ Subtype.ext <| Subtype.ext <| EquivLike.injective (toZS (2 * s + 1)) <|
      Subtype.ext <| funext fun k ↦ by
        rw [hφ]; split_ifs with hk; · rfl
        · have hneg := congrFun (congrArg Subtype.val (congrArg (toZS (2 * s + 1))
            ((mem_typeACoxeterNegEigenSubmodule_iff s y.1).mp y.2))) k
          rw [toZS_coxeter_pow, map_neg, Submodule.coe_neg, Pi.neg_apply,
            show shiftEquiv (2 * s + 1) ((s + 1 : ℕ) : ZMod (2 * s + 2)) k =
              ⟨k.1 - (s + 1), by omega⟩ from
              Fin.ext (by rw [shift_nat_val (by omega), ite_eq_left (by omega)])] at hneg
          linarith⟩

/-- The `(-1)`-eigenlattice of `g^{s+1}` on `A_{2s+1}` is isometric to `A_1^{s+1}`. -/
noncomputable def typeACoxeterNegEigenIsometry (s : ℕ) :
    Isometry (pi fun _ : Fin (s + 1) ↦ typeARootLattice 1)
      ((typeARootLattice (2 * s + 1)).restrict (typeACoxeterNegEigenSubmodule s)) := by
  refine Isometry.ofCarrierEquiv ((negEigenCarrierEquiv s).trans
      ((typeARootLattice (2 * s + 1)).restrictCarrierEquiv _))
    fun x y ↦ Int.cast_injective (α := ℚ) ?_
  have hres := integralForm_restrictCarrierEquiv (L := typeARootLattice (2 * s + 1))
    (S := typeACoxeterNegEigenSubmodule s) (negEigenCarrierEquiv s x) (negEigenCarrierEquiv s y)
  simp only [LinearEquiv.trans_apply, hres, integralForm_cast]
  have hval (z : pi fun _ : Fin (s + 1) ↦ typeARootLattice 1) :
      ((negEigenCarrierEquiv s z).1 : Fin (2 * s + 1) → ℚ) =
        ∑ j : Fin (s + 1), z.1 j 0 • typeACoxeterNegEigenVec s j := rfl
  rw [hval, hval]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, form_typeACoxeterNegEigenVec, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    pi_form, piForm_apply]; refine sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← sum_smul_typeASimpleRoot (x.1 j), ← sum_smul_typeASimpleRoot (y.1 j)]
  simp [CartanMatrix.A]

/-- Half the sum of `typeACoxeterNegEigenVec s j` equals `ω_{s+1}`. -/
theorem half_sum_typeACoxeterNegEigenVec_eq (s : ℕ) :
    (1 / 2 : ℚ) • ∑ j : Fin (s + 1), typeACoxeterNegEigenVec s j =
      typeAFundamentalWeightAt (2 * s + 1) (s + 1) := by
  apply EquivLike.injective (toZS (2 * s + 1)); apply Subtype.ext; funext k
  rw [map_smul, map_sum, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, toZS_fw_apply (by omega)]
  have hev := sum_smul_negEigenVec_eval s (fun _ ↦ (1 : ℚ)) k; simp only [one_mul] at hev
  rw [hev, show ((s + 1 : ℕ) : ℚ) / (((2 * s + 1 : ℕ) : ℚ) + 1) = 1 / 2 by
    push_cast; rw [div_eq_div_iff (by positivity) two_ne_zero]; ring]; split_ifs <;> ring

/-- Half the sum of the `(-1)`-eigenlattice basis vectors lies in `(s + 1) ω₁ + A_{2s+1}`. -/
theorem half_sum_typeACoxeterNegEigenVec_sub_mem (s : ℕ) :
    (1 / 2 : ℚ) • ∑ j : Fin (s + 1), typeACoxeterNegEigenVec s j -
        (s + 1 : ℕ) • typeAFundamentalWeight (2 * s + 1) ∈
      (typeARootLattice (2 * s + 1)).carrier := by
  rw [half_sum_typeACoxeterNegEigenVec_eq, ← natCast_zsmul]
  have hcl := typeAFundamentalWeightAt_class_eq (m := 2 * s + 1) (j := s + 1) (by omega)
  rwa [typeADiscriminantGroupEquiv_apply, ZMod.val_natCast_of_lt (by omega), ← natCast_zsmul,
    mk_eq_zsmul_typeAFundamentalWeightClass_iff] at hcl
/-! ## Generalized Construction A and Construction B -/
section ConstructionAB
variable {ι : Type*}
/-- The fundamental weight representative `λ_x` attached to `x : ∀ i, ZMod (n i + 1)`. -/
@[expose] noncomputable def piFundamentalWeight (n : ι → ℕ) (x : ∀ i, ZMod (n i + 1)) :
    ∀ i, Fin (n i) → ℚ := fun i ↦ typeAFundamentalWeightAt (n i) (x i).val

@[simp] theorem piFundamentalWeight_apply (n : ι → ℕ) (x : ∀ i, ZMod (n i + 1)) (i : ι) :
    piFundamentalWeight n x i = typeAFundamentalWeightAt (n i) (x i).val := rfl

@[simp] theorem piFundamentalWeight_zero (n : ι → ℕ) : piFundamentalWeight n 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [piFundamentalWeight]

/-- The scaled Weyl vector `χ_Δ = (ρ_i / (n i + 1))_i`. -/
@[expose] noncomputable def piChiVector (n : ι → ℕ) : ∀ i, Fin (n i) → ℚ :=
  fun i ↦ ((n i : ℚ) + 1)⁻¹ • typeAWeylVector (n i)

@[simp] theorem piChiVector_apply (n : ι → ℕ) (i : ι) :
    piChiVector n i = ((n i : ℚ) + 1)⁻¹ • typeAWeylVector (n i) := rfl
variable [Fintype ι] (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) (e : ∀ i, ZMod (n i + 1))
/-- The orthogonal sum of type `A` root lattices with component ranks `n : ι → ℕ`. -/
noncomputable abbrev typeAPiLattice : IntegralLattice (∀ i, Fin (n i) → ℚ) :=
  IntegralLattice.pi fun i ↦ typeARootLattice (n i)

/-- The least common multiple of the Coxeter numbers `n i + 1`. -/
def piCoxeterLcm : ℕ := Finset.univ.lcm fun i ↦ n i + 1

theorem piCoxeterLcm_pos : 0 < piCoxeterLcm n :=
  Nat.pos_of_ne_zero (mt Finset.lcm_eq_zero_iff.mp (by simp))

theorem piFundamentalWeight_mem_dualCarrier (x : ∀ i, ZMod (n i + 1)) :
    piFundamentalWeight n x ∈ (typeAPiLattice n).dualCarrier :=
  (mem_dualCarrier_pi_iff _ _).mpr fun i ↦ typeAFundamentalWeightAt_mem_dualCarrier (n i) (x i).val

/-- The canonical isomorphism `(∀ i, ZMod (n i + 1)) ≃+ (typeAPiLattice n).DiscriminantGroup`. -/
noncomputable def typeAPiDiscriminantEquiv :
    (∀ i, ZMod (n i + 1)) ≃+ (typeAPiLattice n).DiscriminantGroup :=
  (AddEquiv.piCongrRight fun i ↦ typeADiscriminantGroupEquiv (n i)).trans
    (discriminantGroupPiEquiv fun i ↦ typeARootLattice (n i)).symm.toAddEquiv

@[simp] theorem mk_piFundamentalWeight (x : ∀ i, ZMod (n i + 1)) :
    (Submodule.Quotient.mk ⟨piFundamentalWeight n x, piFundamentalWeight_mem_dualCarrier n x⟩ :
        (typeAPiLattice n).DiscriminantGroup) = typeAPiDiscriminantEquiv n x := by
  let e := discriminantGroupPiEquiv fun i ↦ typeARootLattice (n i)
  apply e.injective; funext i
  rw [discriminantGroupPiEquiv_mk, typeAPiDiscriminantEquiv, AddEquiv.trans_apply]
  change _ = e (e.symm _) i; rw [LinearEquiv.apply_symm_apply, AddEquiv.piCongrRight_apply]
  have hcl := typeAFundamentalWeightAt_class_eq (m := n i) (j := (x i).val)
    (Nat.lt_succ_iff.mp (x i).isLt); rw [ZMod.natCast_zmod_val] at hcl
  exact (congrArg Submodule.Quotient.mk
    (Subtype.ext (coe_piDualCarrierEquiv_apply _ _ i))).trans hcl

/-- The Generalized Construction A carrier `L_A(C)` attached to `C ≤ ∀ i, ZMod (n i + 1)`. -/
noncomputable def genConstACarrier : Submodule ℤ (∀ i, Fin (n i) → ℚ) :=
  ((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup
    (C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom)).1

theorem mem_genConstACarrier_iff (x : ∀ i, Fin (n i) → ℚ) :
    x ∈ genConstACarrier n C ↔ ∃ hx : x ∈ (typeAPiLattice n).dualCarrier,
      (typeAPiDiscriminantEquiv n).symm (Submodule.Quotient.mk ⟨x, hx⟩) ∈ C := by
  rw [genConstACarrier, (typeAPiLattice n).mem_intermediateCarrierOfDiscriminantSubgroup_iff]
  exact exists_congr fun hx ↦
    ⟨fun ⟨_, hc, heq⟩ ↦ by rwa [← heq, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply],
      fun hmem ↦ ⟨_, hmem, AddEquiv.apply_symm_apply _ _⟩⟩

@[simp] theorem genConstACarrier_bot : genConstACarrier n ⊥ = (typeAPiLattice n).carrier := by
  rw [genConstACarrier, AddSubgroup.map_bot,
    (typeAPiLattice n).coe_intermediateCarrierOfDiscriminantSubgroup_bot]

theorem piFundamentalWeight_mem_genConstACarrier_iff (x : ∀ i, ZMod (n i + 1)) :
    piFundamentalWeight n x ∈ genConstACarrier n C ↔ x ∈ C := by
  rw [mem_genConstACarrier_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by rwa [mk_piFundamentalWeight, AddEquiv.symm_apply_apply] at hx,
    fun hx ↦ ⟨piFundamentalWeight_mem_dualCarrier n x, by
      rwa [mk_piFundamentalWeight, AddEquiv.symm_apply_apply]⟩⟩

private theorem sub_piFundamentalWeight_mem_carrier {x : ∀ i, Fin (n i) → ℚ}
    (hx : x ∈ (typeAPiLattice n).dualCarrier) :
    x - piFundamentalWeight n ((typeAPiDiscriminantEquiv n).symm (Submodule.Quotient.mk ⟨x, hx⟩)) ∈
      (typeAPiLattice n).carrier :=
  ((typeAPiLattice n).discriminantGroup_mk_eq_iff ⟨x, hx⟩
    ⟨_, piFundamentalWeight_mem_dualCarrier n _⟩).mp
    (by rw [mk_piFundamentalWeight, AddEquiv.apply_symm_apply])

/-- **Lemma `L:genA`**: if `S` generates `C`, then `L_A(C) = R ⊔ span ℤ {λ_c | c ∈ S}`. -/
theorem genConstACarrier_eq_sup_span (S : Set (∀ i, ZMod (n i + 1)))
    (hS : AddSubgroup.closure S = C) :
    genConstACarrier n C =
      (typeAPiLattice n).carrier ⊔ Submodule.span ℤ (piFundamentalWeight n '' S) := by
  set M := (typeAPiLattice n).carrier ⊔ Submodule.span ℤ (piFundamentalWeight n '' S)
  refine le_antisymm ?_ (sup_le ((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup _).2.1
    (Submodule.span_le.mpr fun _ ⟨s, hs, h⟩ ↦ h ▸
      (piFundamentalWeight_mem_genConstACarrier_iff n C s).mpr
        (hS ▸ AddSubgroup.subset_closure hs)))
  intro x hx; obtain ⟨hxd, hxc⟩ := (mem_genConstACarrier_iff n C x).mp hx; rw [← hS] at hxc
  let hd (a : ∀ i, ZMod (n i + 1)) : (typeAPiLattice n).dualCarrier :=
    ⟨piFundamentalWeight n a, piFundamentalWeight_mem_dualCarrier n a⟩
  have hmod (a) (v : (typeAPiLattice n).dualCarrier)
      (heq : (Submodule.Quotient.mk (hd a) : (typeAPiLattice n).DiscriminantGroup) =
        Submodule.Quotient.mk v) (hv : (v : ∀ i, Fin (n i) → ℚ) ∈ M) :
      piFundamentalWeight n a ∈ M := by
    simpa only [hd, Submodule.coe_sub, sub_add_cancel] using add_mem
      (Submodule.mem_sup_left (((typeAPiLattice n).discriminantGroup_mk_eq_iff _ _).mp heq)) hv
  simpa only [sub_add_cancel] using add_mem
    (Submodule.mem_sup_left (sub_piFundamentalWeight_mem_carrier n hxd))
    (AddSubgroup.closure_induction (p := fun a _ ↦ piFundamentalWeight n a ∈ M)
      (fun s hs ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨s, hs, rfl⟩))
      (by rw [piFundamentalWeight_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ hmod (a + b) (hd a + hd b)
        (by rw [Submodule.Quotient.mk_add]; simp [hd, map_add]) (add_mem ha hb))
      (fun a _ ha ↦ hmod (-a) (-hd a) (by rw [Submodule.Quotient.mk_neg]; simp [hd, map_neg])
        (neg_mem ha)) hxc)

/-- The Generalized Construction B carrier `L_B(C) = {α ∈ L_A(C) | (α | χ_Δ) ∈ ℤ}`. -/
noncomputable def genConstBCarrier : Submodule ℤ (∀ i, Fin (n i) → ℚ) where
  carrier := {α | α ∈ genConstACarrier n C ∧
    ∃ z : ℤ, (z : ℚ) = (typeAPiLattice n).form α (piChiVector n)}
  add_mem' := fun ⟨haA, za, hza⟩ ⟨hbA, zb, hzb⟩ ↦
    ⟨add_mem haA hbA, za + zb, by rw [map_add, LinearMap.add_apply, Int.cast_add, hza, hzb]⟩
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  smul_mem' := fun c _ ⟨haA, za, hza⟩ ↦ ⟨Submodule.smul_mem _ c haA, c * za, by
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul, hza]⟩

@[simp] theorem mem_genConstBCarrier_iff (α : ∀ i, Fin (n i) → ℚ) :
    α ∈ genConstBCarrier n C ↔ α ∈ genConstACarrier n C ∧
      ∃ z : ℤ, (z : ℚ) = (typeAPiLattice n).form α (piChiVector n) := Iff.rfl

/-- Pairing `λ_x` with `χ_Δ` equals half the self-pairing `(λ_x | λ_x)`. -/
theorem form_piFundamentalWeight_piChiVector (x : ∀ i, ZMod (n i + 1)) :
    (typeAPiLattice n).form (piFundamentalWeight n x) (piChiVector n) = (1 / 2 : ℚ) *
      (typeAPiLattice n).form (piFundamentalWeight n x) (piFundamentalWeight n x) := by
  simp only [pi_form, piForm_apply, piFundamentalWeight_apply, piChiVector_apply, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦
    form_typeAFundamentalWeightAt_weylVector (Nat.lt_succ_iff.mp (x i).isLt)

/-- **Lemma `Lem:enorm`**: `(λ_x | λ_x) ∈ 2ℤ` if and only if `(λ_x | χ_Δ) ∈ ℤ`. -/
theorem form_piFundamentalWeight_self_mem_even_iff (x : ∀ i, ZMod (n i + 1)) :
    (∃ z : ℤ, (2 * z : ℚ) =
        (typeAPiLattice n).form (piFundamentalWeight n x) (piFundamentalWeight n x)) ↔
      (∃ z : ℤ, (z : ℚ) = (typeAPiLattice n).form (piFundamentalWeight n x) (piChiVector n)) := by
  rw [form_piFundamentalWeight_piChiVector]
  exact exists_congr fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private noncomputable abbrev invCircle (k : ℕ) : AddCircle (1 : ℚ) := (((k : ℚ)⁻¹ : ℚ) : _)

private noncomputable def chiModIntHom : genConstACarrier n C →+ AddCircle (1 : ℚ) where
  toFun α := (((typeAPiLattice n).form α.1 (piChiVector n) : ℚ) : AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' _ _ := by simp only [Submodule.coe_add, map_add, LinearMap.add_apply, AddCircle.coe_add]

private theorem addOrderOf_invCircle {k : ℕ} (hk : 0 < k) : addOrderOf (invCircle k) = k := by
  simpa only [Rat.cast_id, mul_one, Rat.inv_natCast_den_of_pos hk] using
    AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := (k : ℚ)⁻¹)

private theorem finite_zmultiples_invCircle {k : ℕ} (hk : 0 < k) :
    Finite (AddSubgroup.zmultiples (invCircle k)) :=
  Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, addOrderOf_invCircle hk]; exact hk.ne')

private theorem nsmul_chiModIntHom_eq_zero_iff (k : ℕ) (α : genConstACarrier n C) :
    k • chiModIntHom n C α = 0 ↔
      (typeAPiLattice n).form ((k : ℚ) • piChiVector n) α.1 ∈ (1 : Submodule ℤ ℚ) := by
  change k • (((typeAPiLattice n).form α.1 (piChiVector n) : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff_mem_one,
    LinearMap.BilinForm.smul_left, (typeAPiLattice n).isSymm.eq]

private theorem piCoxeterLcm_smul_piChiVector_mem_dual_carrier {r : ∀ i, Fin (n i) → ℚ}
    (hr : r ∈ (typeAPiLattice n).carrier) :
    (typeAPiLattice n).form ((piCoxeterLcm n : ℚ) • piChiVector n) r ∈ (1 : Submodule ℤ ℚ) := by
  rw [LinearMap.BilinForm.smul_left, (typeAPiLattice n).isSymm.eq, pi_form, piForm_apply,
    Finset.mul_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨q, hq⟩ := Finset.dvd_lcm (mem_univ i) (f := fun j ↦ n j + 1)
  have hq' : (piCoxeterLcm n : ℚ) * ((n i : ℚ) + 1)⁻¹ = q := by
    have : (piCoxeterLcm n : ℚ) = ((n i : ℚ) + 1) * q := by exact_mod_cast hq
    rw [this]; field_simp [(by positivity : ((n i : ℚ) + 1) ≠ 0)]
  rw [piChiVector_apply, map_smul, smul_eq_mul, ← mul_assoc, hq', ← sum_smul_typeASimpleRoot (r i),
    LinearMap.BilinForm.sum_left, Finset.mul_sum]; refine Submodule.sum_mem _ fun s _ ↦ ?_
  obtain ⟨z, hz⟩ :=
    (mem_typeARootLattice_carrier_iff (n i) _).mp ((mem_pi_carrier_iff _ _).mp hr i) s
  rw [LinearMap.BilinForm.smul_left, (typeARootLattice (n i)).isSymm.eq,
    form_typeAWeylVector_simpleRoot, mul_one, ← hz]
  exact Submodule.mem_one.mpr ⟨(q : ℤ) * z, by simp⟩

private theorem nsmul_eq_zero_iff_mem_zmultiples_inv {k : ℕ} (hk : 0 < k)
    (y : AddCircle (1 : ℚ)) : k • y = 0 ↔ y ∈ AddSubgroup.zmultiples (invCircle k) := by
  induction y using QuotientAddGroup.induction_on with | _ q =>
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    rw [AddSubgroup.mem_zmultiples_iff]; refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff_mem_one,
        Submodule.mem_one] at h; obtain ⟨z, hz⟩ := h
      exact ⟨z, by rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; congr 1
                   simp only [eq_intCast] at hz; field_simp; linarith⟩
    · rw [← hz, smul_comm, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hk0,
        (AddCircle.coe_eq_zero_iff_mem_one _).mpr (Submodule.mem_one.mpr ⟨1, by simp⟩), smul_zero]

private theorem zmultiples_inv_lcm_le_range_chiModIntHom :
    AddSubgroup.zmultiples (invCircle (piCoxeterLcm n)) ≤ (chiModIntHom n C).range := by
  classical
  set N := piCoxeterLcm n; have hNpos : 0 < N := piCoxeterLcm_pos n
  set H := AddSubgroup.zmultiples (invCircle N)
  set K := AddSubgroup.closure {y : AddCircle (1 : ℚ) | ∃ i : ι, y = invCircle (n i + 1)}
  have hK_le_range : K ≤ (chiModIntHom n C).range := (AddSubgroup.closure_le _).mpr <| by
    rintro _ ⟨i, rfl⟩; rcases Nat.eq_zero_or_pos (n i) with hni | hni
    · exact ⟨0, by rw [map_zero, hni]; exact ((AddCircle.coe_eq_zero_iff_mem_one _).mpr
        (Submodule.mem_one.mpr ⟨1, by simp⟩)).symm⟩
    · refine ⟨⟨Pi.single i (typeASimpleRoot (n i) ⟨0, hni⟩),
        ((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup _).2.1 (single_mem_pi_carrier
          _ i (by rw [← coe_typeASimpleRootBasis_apply]; exact (typeASimpleRootBasis _ _).2))⟩, ?_⟩
      change (((typeAPiLattice n).form _ (piChiVector n) : ℚ) : AddCircle (1 : ℚ)) = _
      rw [pi_form, piForm_single_left, piChiVector_apply, map_smul, smul_eq_mul,
        (typeARootLattice (n i)).isSymm.eq, form_typeAWeylVector_simpleRoot, mul_one]
      simp [invCircle]
  have hK_le_H : K ≤ H := (AddSubgroup.closure_le _).mpr <| by
    rintro _ ⟨i, rfl⟩; obtain ⟨q, hq⟩ := Finset.dvd_lcm (mem_univ i) (f := fun j ↦ n j + 1)
    have hq' : (N : ℚ) = ((n i : ℚ) + 1) * q := by exact_mod_cast hq
    have hq0 : (q : ℚ) ≠ 0 := right_ne_zero_of_mul (hq' ▸ (by positivity : (N : ℚ) ≠ 0))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q, by
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; congr 1; push_cast; rw [hq']; field_simp⟩
  have : Finite H := finite_zmultiples_invCircle hNpos
  have : Finite K := Finite.of_injective _ (AddSubgroup.inclusion_injective hK_le_H)
  have hN_dvd_K : N ∣ Nat.card K := Finset.lcm_dvd fun i _ ↦ by
    let y : K := ⟨invCircle (n i + 1), AddSubgroup.subset_closure ⟨i, rfl⟩⟩
    exact (by rw [← addOrderOf_injective K.subtype Subtype.coe_injective y]
              exact addOrderOf_invCircle (by positivity) : addOrderOf y = n i + 1) ▸
      addOrderOf_dvd_natCard y
  exact (AddSubgroup.eq_of_le_of_card_ge hK_le_H <| by
    rw [Nat.card_zmultiples, addOrderOf_invCircle hNpos]
    exact Nat.le_of_dvd Nat.card_pos hN_dvd_K) ▸ hK_le_range

/-- **Lemma `L:indexn`**: `[L_A(C) : L_B(C)] = lcm_i (n i + 1)` iff
`lcm_i (n i + 1) • χ_Δ ∈ L_A(C)^*`. -/
theorem relIndex_genConstBCarrier_eq_lcm_iff :
    (genConstBCarrier n C).toAddSubgroup.relIndex (genConstACarrier n C).toAddSubgroup =
        piCoxeterLcm n ↔
      (piCoxeterLcm n : ℚ) • piChiVector n ∈
        (typeAPiLattice n).form.dualSubmodule (genConstACarrier n C) := by
  set N := piCoxeterLcm n; have hNpos : 0 < N := piCoxeterLcm_pos n
  have hidx : (genConstBCarrier n C).toAddSubgroup.relIndex (genConstACarrier n C).toAddSubgroup =
      Nat.card (chiModIntHom n C).range := by
    have hker : (chiModIntHom n C).ker =
        (genConstBCarrier n C).toAddSubgroup.addSubgroupOf (genConstACarrier n C).toAddSubgroup :=
      AddSubgroup.ext fun ⟨α, hα⟩ ↦ by
        change ((typeAPiLattice n).form α (piChiVector n) : AddCircle (1 : ℚ)) = 0 ↔ _
        rw [AddCircle.coe_eq_zero_iff_mem_one, Submodule.mem_one, AddSubgroup.mem_addSubgroupOf]
        exact ⟨fun ⟨z, hz⟩ ↦ ⟨hα, z, by simpa using hz⟩, fun ⟨_, z, hz⟩ ↦ ⟨z, by simpa using hz⟩⟩
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, ← hker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (chiModIntHom n C)).toEquiv
  set H := AddSubgroup.zmultiples (invCircle N)
  have hH_le : H ≤ (chiModIntHom n C).range := zmultiples_inv_lcm_le_range_chiModIntHom n C
  have hcardH : Nat.card H = N := by rw [Nat.card_zmultiples, addOrderOf_invCircle hNpos]
  have hNN_le : (chiModIntHom n C).range ≤ AddSubgroup.zmultiples (invCircle (N * N)) := by
    rintro _ ⟨⟨α, hα⟩, rfl⟩
    rw [← nsmul_eq_zero_iff_mem_zmultiples_inv (Nat.mul_pos hNpos hNpos),
      nsmul_chiModIntHom_eq_zero_iff]
    have hαd := ((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup _).2.2 hα
    have hNα : N • α ∈ (typeAPiLattice n).carrier := by
      have hmk : N • (Submodule.Quotient.mk ⟨α, hαd⟩ : (typeAPiLattice n).DiscriminantGroup) =
          0 := (typeAPiDiscriminantEquiv n).symm.injective <| funext fun i ↦ by
        simp only [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
          (ZMod.natCast_eq_zero_iff N (n i + 1)).mpr (Finset.dvd_lcm (mem_univ i)), zero_mul]
      rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, discriminantGroup_mk_eq_zero_iff] at hmk
      simpa only [Submodule.coe_smul_of_tower, natCast_zsmul] using hmk
    have h := piCoxeterLcm_smul_piChiVector_mem_dual_carrier n hNα
    rw [LinearMap.BilinForm.smul_left, (typeAPiLattice n).isSymm.eq, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul] at h
    rw [LinearMap.BilinForm.smul_left, (typeAPiLattice n).isSymm.eq]
    convert h using 1; push_cast; ring
  have : Finite (chiModIntHom n C).range :=
    @Finite.of_injective _ _ (finite_zmultiples_invCircle (Nat.mul_pos hNpos hNpos)) _
      (AddSubgroup.inclusion_injective hNN_le)
  rw [hidx, LinearMap.BilinForm.mem_dualSubmodule]; refine ⟨fun hcard α hα ↦ ?_, fun hdual ↦ ?_⟩
  · have hmem : chiModIntHom n C ⟨α, hα⟩ ∈ H :=
      (AddSubgroup.eq_of_le_of_card_ge hH_le (hcardH ▸ hcard).le) ▸ ⟨⟨α, hα⟩, rfl⟩
    exact (nsmul_chiModIntHom_eq_zero_iff n C N ⟨α, hα⟩).mp
      ((nsmul_eq_zero_iff_mem_zmultiples_inv hNpos _).mpr hmem)
  · rw [le_antisymm (fun _ ⟨⟨α, hα⟩, h⟩ ↦ h ▸ (nsmul_eq_zero_iff_mem_zmultiples_inv hNpos _).mp
      ((nsmul_chiModIntHom_eq_zero_iff n C N ⟨α, hα⟩).mpr (hdual α hα))) hH_le, hcardH]

/-- The componentwise Coxeter isometry `g_{Δ, e} = (g_{Δ_i}^{e_i})_i` of `typeAPiLattice n`. -/
noncomputable def piCoxeterMap : Isometry (typeAPiLattice n) (typeAPiLattice n) :=
  Isometry.pi fun i ↦ (typeACoxeterIsometry (n i)) ^ (e i).val

@[simp] theorem piCoxeterMap_apply (x : ∀ i, Fin (n i) → ℚ) (i : ι) :
    piCoxeterMap n e x i = ((typeACoxeterIsometry (n i)) ^ (e i).val) (x i) := Isometry.pi_apply ..

/-- `piCoxeterMap n e` acts trivially on the discriminant group of `typeAPiLattice n`. -/
theorem piCoxeterMap_discriminantGroupEquiv (c : (typeAPiLattice n).DiscriminantGroup) :
    (piCoxeterMap n e).discriminantGroupEquiv c = c := by
  apply (discriminantGroupPiEquiv _).injective; funext i
  rw [piCoxeterMap, discriminantGroupPiEquiv_discriminantGroupEquiv_pi]
  have hp (k : ℕ) (d : (typeARootLattice (n i)).DiscriminantGroup) :
      ((typeACoxeterIsometry (n i)) ^ k).discriminantGroupEquiv d = d := by
    induction k generalizing d with
    | zero => simp [Isometry.one_def]
    | succ _ ih => rw [pow_succ', Isometry.mul_def, Isometry.discriminantGroupEquiv_trans,
        LinearEquiv.trans_apply, ih, typeACoxeterIsometry_discriminantGroupEquiv]
  exact hp (e i).val _

/-- `piCoxeterMap n e` always preserves `genConstACarrier n C`. -/
theorem piCoxeterMap_mem_genConstACarrier_iff (x : ∀ i, Fin (n i) → ℚ) :
    piCoxeterMap n e x ∈ genConstACarrier n C ↔ x ∈ genConstACarrier n C := by
  have hmk {hx} {hxd} : (Submodule.Quotient.mk ⟨piCoxeterMap n e x, hxd⟩ :
      (typeAPiLattice n).DiscriminantGroup) = Submodule.Quotient.mk ⟨x, hx⟩ := by
    have h1 := piCoxeterMap_discriminantGroupEquiv n e (Submodule.Quotient.mk ⟨x, hx⟩)
    rwa [Isometry.discriminantGroupEquiv_mk, show (piCoxeterMap n e).dualCarrierEquiv ⟨x, hx⟩ =
      ⟨_, hxd⟩ from Subtype.ext (Isometry.coe_dualCarrierEquiv_apply _ _)] at h1
  rw [mem_genConstACarrier_iff, mem_genConstACarrier_iff]
  exact ⟨fun ⟨hxd, hxc⟩ ↦ ⟨((piCoxeterMap n e).apply_mem_dualCarrier_iff x).mp hxd, hmk ▸ hxc⟩,
    fun ⟨hx, hxc⟩ ↦ ⟨((piCoxeterMap n e).apply_mem_dualCarrier_iff x).mpr hx, hmk.symm ▸ hxc⟩⟩

/-- Unconditionally, `piCoxeterMap n e` preserves `genConstBCarrier n C` iff `λ_e ∈ L_B(C)^*`. -/
theorem piCoxeterMap_preserves_genConstBCarrier_iff_mem_dual :
    (∀ x ∈ genConstBCarrier n C, piCoxeterMap n e x ∈ genConstBCarrier n C) ↔
      piFundamentalWeight n e ∈ (typeAPiLattice n).form.dualSubmodule (genConstBCarrier n C) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  have hshift : (piCoxeterMap n e).symm (piChiVector n) - piChiVector n - piFundamentalWeight n e ∈
      (typeAPiLattice n).carrier := (mem_pi_carrier_iff _ _).mpr fun i ↦ by
    simpa [piCoxeterMap, Isometry.pi_symm, Isometry.pi_apply] using
      typeACoxeterIsometry_pow_inv_chi_sub_mem (n i) (e i)
  refine forall₂_congr fun x hx ↦ ?_
  have hform : (typeAPiLattice n).form (piCoxeterMap n e x) (piChiVector n) =
      (typeAPiLattice n).form x (piChiVector n) +
        (typeAPiLattice n).form x (piFundamentalWeight n e) + (typeAPiLattice n).form x
          ((piCoxeterMap n e).symm (piChiVector n) - piChiVector n - piFundamentalWeight n e) := by
    rw [show (typeAPiLattice n).form (piCoxeterMap n e x) (piChiVector n) =
        (typeAPiLattice n).form x ((piCoxeterMap n e).symm (piChiVector n)) by
      conv_lhs => rw [← (piCoxeterMap n e).apply_symm_apply (piChiVector n)]
      exact (piCoxeterMap n e).map_app x _, map_sub, map_sub]; ring
  obtain ⟨zr, hzr⟩ := Submodule.mem_one.mp
    (((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup _).2.2 hx.1 _ hshift)
  obtain ⟨zx, hzx⟩ := hx.2; simp only [eq_intCast] at hzr
  rw [mem_genConstBCarrier_iff, and_iff_right ((piCoxeterMap_mem_genConstACarrier_iff n C e x).mpr
    hx.1), hform, ← hzx, ← hzr, (typeAPiLattice n).isSymm.eq, Submodule.mem_one]
  simp only [eq_intCast]
  exact ⟨fun ⟨z, _⟩ ↦ ⟨z - zx - zr, by push_cast; linarith⟩,
    fun ⟨z, _⟩ ↦ ⟨zx + z + zr, by push_cast; linarith⟩⟩

/-- **Lemma `L:gNc`**: assuming `lcm_i (n i + 1) • χ_Δ ∈ L_A(C)^*`, `piCoxeterMap n e` preserves
`genConstBCarrier n C` if and only if `λ_e ∈ L_A(C)^*`. -/
theorem piCoxeterMap_preserves_genConstBCarrier_iff
    (hχ : (piCoxeterLcm n : ℚ) • piChiVector n ∈
      (typeAPiLattice n).form.dualSubmodule (genConstACarrier n C)) :
    (∀ x ∈ genConstBCarrier n C, piCoxeterMap n e x ∈ genConstBCarrier n C) ↔
      piFundamentalWeight n e ∈ (typeAPiLattice n).form.dualSubmodule (genConstACarrier n C) := by
  rw [piCoxeterMap_preserves_genConstBCarrier_iff_mem_dual]
  refine ⟨fun hB α hα ↦ ?_, fun hA b hb ↦ hA b hb.1⟩
  obtain ⟨⟨r, hr⟩, hr_eq⟩ := zmultiples_inv_lcm_le_range_chiModIntHom n ⊥
    ((nsmul_eq_zero_iff_mem_zmultiples_inv (piCoxeterLcm_pos n) _).mp
      ((nsmul_chiModIntHom_eq_zero_iff n C (piCoxeterLcm n) ⟨α, hα⟩).mpr (hχ α hα)))
  rw [genConstACarrier_bot] at hr
  have hαr_B : α - r ∈ genConstBCarrier n C :=
    ⟨sub_mem hα (((typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup _).2.1 hr), by
      simpa only [eq_intCast] using Submodule.mem_one.mp ((AddCircle.coe_eq_zero_iff_mem_one _).mp
        (show ((typeAPiLattice n).form (α - r) (piChiVector n) : AddCircle (1 : ℚ)) = 0 by
          rw [map_sub, LinearMap.sub_apply, AddCircle.coe_sub]; exact sub_eq_zero.mpr hr_eq.symm))⟩
  simpa only [← map_add, add_sub_cancel] using
    add_mem (piFundamentalWeight_mem_dualCarrier n e r hr) (hB (α - r) hαr_B)

/-- If every `c ∈ C` has `(λ_c | λ_c) ∈ 2ℤ`, then `lcm_i (n i + 1) • χ_Δ ∈ L_A(C)^*`. -/
theorem piCoxeterLcm_smul_piChiVector_mem_dual_of_even
    (heven : ∀ c ∈ C, ∃ z : ℤ, (2 * z : ℚ) =
      (typeAPiLattice n).form (piFundamentalWeight n c) (piFundamentalWeight n c)) :
    (piCoxeterLcm n : ℚ) • piChiVector n ∈
      (typeAPiLattice n).form.dualSubmodule (genConstACarrier n C) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]; intro α hα
  obtain ⟨hαd, hαC⟩ := (mem_genConstACarrier_iff n C α).mp hα
  obtain ⟨z, hz⟩ := (form_piFundamentalWeight_self_mem_even_iff n _).mp (heven _ hαC)
  have hc : (typeAPiLattice n).form ((piCoxeterLcm n : ℚ) • piChiVector n)
      (piFundamentalWeight n ((typeAPiDiscriminantEquiv n).symm (Submodule.Quotient.mk ⟨α, hαd⟩))) ∈
      (1 : Submodule ℤ ℚ) := by
    rw [LinearMap.BilinForm.smul_left, (typeAPiLattice n).isSymm.eq, ← hz]
    exact Submodule.mem_one.mpr ⟨(piCoxeterLcm n : ℤ) * z, by simp⟩
  simpa only [← map_add, sub_add_cancel] using add_mem
    (piCoxeterLcm_smul_piChiVector_mem_dual_carrier n
      (sub_piFundamentalWeight_mem_carrier n hαd)) hc

/-- **Lemma `L:fpf2`**: `piCoxeterMap n e` is fixed-point free of order `piCoxeterLcm n` iff
`Nat.Coprime (e i).val (n i + 1)` for every `i`. -/
theorem piCoxeterMap_fixedPointFree_and_order_iff :
    ((∀ x : ∀ i, Fin (n i) → ℚ, piCoxeterMap n e x = x → x = 0) ∧
        orderOf (piCoxeterMap n e) = piCoxeterLcm n) ↔
      ∀ i, Nat.Coprime (e i).val (n i + 1) := by
  classical
  have hfpf : (∀ x : ∀ i, Fin (n i) → ℚ, piCoxeterMap n e x = x → x = 0) ↔
      ∀ i, Nat.Coprime (e i).val (n i + 1) :=
    ⟨fun h i ↦ (typeACoxeterIsometry_pow_fixed_iff (n i) (e i).val).mp fun v hv ↦ by
      have h1 : piCoxeterMap n e (Pi.single i v) = Pi.single i v := funext fun j ↦ by
        rw [piCoxeterMap_apply]; by_cases hji : j = i
        · subst hji; simp [hv]
        · simp [hji]
      simpa using congrFun (h _ h1) i,
    fun h x hx ↦ funext fun i ↦ ((typeACoxeterIsometry_pow_fixed_iff (n i) (e i).val).mpr (h i))
      (x i) (by simpa [piCoxeterMap_apply] using congrFun hx i)⟩
  refine ⟨fun ⟨h, _⟩ ↦ hfpf.mp h, fun h ↦ ⟨hfpf.mpr h, ?_⟩⟩
  have hpow (d : ℕ) (x : ∀ i, Fin (n i) → ℚ) (i : ι) :
      ((piCoxeterMap n e) ^ d) x i = (((typeACoxeterIsometry (n i)) ^ (e i).val) ^ d) (x i) := by
    induction d generalizing x with
    | zero => simp [Isometry.one_apply]
    | succ _ ih => rw [pow_succ', Isometry.mul_apply, piCoxeterMap_apply, ih, pow_succ',
        Isometry.mul_apply]
  have hord (d : ℕ) : (piCoxeterMap n e) ^ d = 1 ↔ piCoxeterLcm n ∣ d :=
    ⟨fun hd ↦ Finset.lcm_dvd fun i _ ↦ (h i).symm.dvd_of_dvd_mul_left <| by
        conv_lhs => rw [← orderOf_typeACoxeterIsometry (n i)]
        refine orderOf_dvd_of_pow_eq_one (by
          rw [pow_mul]; apply Isometry.ext; intro v
          simpa [hpow, Isometry.one_apply] using congrFun (congrArg
            (fun f : Isometry (typeAPiLattice n) (typeAPiLattice n) ↦ f (Pi.single i v)) hd) i),
    fun hd ↦ Isometry.ext fun x ↦ funext fun i ↦ by
      rw [hpow, Isometry.one_apply, ← pow_mul, orderOf_dvd_iff_pow_eq_one.mp (by
        rw [orderOf_typeACoxeterIsometry]
        exact dvd_mul_of_dvd_right ((Finset.dvd_lcm (mem_univ i)).trans hd) _), Isometry.one_apply]⟩
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hord _).mpr dvd_rfl))
    ((hord _).mp (pow_orderOf_eq_one _))
end ConstructionAB
/-! ## Concrete `[Nontrivial]` non-vacuity witness on `A_1^8` -/
/-- The all-ones glue code `C = ⟨(1, ..., 1)⟩ ≤ (ZMod 2)^8` on `A_1^8`. -/
def a1EightGlueCode : AddSubgroup (Fin 8 → ZMod 2) :=
  AddSubgroup.zmultiples (fun _ : Fin 8 ↦ (1 : ZMod 2))

/-- Non-vacuity witness on `A_1^8`: `L_B(C)` is nontrivial, has index `2` in `L_A(C)`, and
`piCoxeterMap` for `(1, ..., 1)` preserves `L_B(C)` and is fixed-point free of order `2`. -/
theorem a1EightConstB_spec :
    let n : Fin 8 → ℕ := fun _ ↦ 1
    let c : ∀ i : Fin 8, ZMod (n i + 1) := fun _ ↦ 1
    Nontrivial (genConstBCarrier n a1EightGlueCode) ∧
      (genConstBCarrier n a1EightGlueCode).toAddSubgroup.relIndex
          (genConstACarrier n a1EightGlueCode).toAddSubgroup = 2 ∧
      (∀ x ∈ genConstBCarrier n a1EightGlueCode,
          piCoxeterMap n c x ∈ genConstBCarrier n a1EightGlueCode) ∧
      (∀ x, piCoxeterMap n c x = x → x = 0) ∧ orderOf (piCoxeterMap n c) = 2 := by
  intro n c
  have hlcm : piCoxeterLcm n = 2 :=
    Nat.dvd_antisymm (Finset.lcm_dvd fun _ _ ↦ dvd_rfl) (Finset.dvd_lcm (mem_univ (0 : Fin 8)))
  have hcc : (typeAPiLattice n).form (piFundamentalWeight n c) (piFundamentalWeight n c) = 4 := by
    simp only [pi_form, piForm_apply, piFundamentalWeight_apply, show ∀ i, (c i).val = 1 from
      fun _ ↦ rfl]; change ∑ _ : Fin 8, (typeARootLattice 1).form
      (typeAFundamentalWeightAt 1 1) (typeAFundamentalWeightAt 1 1) = 4
    rw [form_typeAFundamentalWeightAt_self (m := 1) (j := 1) le_rfl]; norm_num
  have hcB : piFundamentalWeight n c ∈ genConstBCarrier n a1EightGlueCode :=
    ⟨(piFundamentalWeight_mem_genConstACarrier_iff n _ c).mpr (AddSubgroup.mem_zmultiples c), 2,
      by rw [form_piFundamentalWeight_piChiVector, hcc]; norm_num⟩
  have hne : piFundamentalWeight n c ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp only [piFundamentalWeight_apply, show (c 0).val = 1 from rfl, typeAFundamentalWeightAt_one,
      typeAFundamentalWeight_apply, Pi.zero_apply] at this; norm_num at this
  have hc_dual : piFundamentalWeight n c ∈
      (typeAPiLattice n).form.dualSubmodule (genConstACarrier n a1EightGlueCode) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule, show genConstACarrier n a1EightGlueCode =
      (typeAPiLattice n).carrier ⊔ Submodule.span ℤ {piFundamentalWeight n c} by
      simpa [Set.image_singleton] using genConstACarrier_eq_sup_span n a1EightGlueCode {c}
        (by rw [a1EightGlueCode, AddSubgroup.zmultiples_eq_closure])]
    intro _ hy; obtain ⟨r, hr, _, hs, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [map_add, map_zsmul, zsmul_eq_mul, hcc]
    exact add_mem (piFundamentalWeight_mem_dualCarrier n c r hr)
      (Submodule.mem_one.mpr ⟨k * 4, by simp⟩)
  have hχ := piCoxeterLcm_smul_piChiVector_mem_dual_of_even n a1EightGlueCode fun _ hx ↦ by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (k : ZMod 2) with h | h
    · exact ⟨0, by rw [show k • c = 0 from funext fun _ ↦ by simp [c, zsmul_eq_mul, h]]; simp⟩
    · exact ⟨2, by
        rw [show k • c = c from funext fun _ ↦ by simp [c, zsmul_eq_mul, h], hcc]; norm_num⟩
  have hfpf := (piCoxeterMap_fixedPointFree_and_order_iff n c).mpr fun _ ↦ Nat.coprime_one_left 2
  exact ⟨⟨⟨⟨piFundamentalWeight n c, hcB⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩,
    hlcm ▸ (relIndex_genConstBCarrier_eq_lcm_iff n a1EightGlueCode).mpr hχ,
    (piCoxeterMap_preserves_genConstBCarrier_iff n a1EightGlueCode c hχ).mpr hc_dual,
    hfpf.1, hlcm ▸ hfpf.2⟩
end TauCeti.IntegralLattice
