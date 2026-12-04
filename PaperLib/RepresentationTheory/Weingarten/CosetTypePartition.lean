module

public import PaperLib.RepresentationTheory.Weingarten.WeingartenSeries

import Mathlib.Data.Finset.Card

/-!
# Double-Coset Partition Realization and Low-Degree Weingarten Evaluations

Realizes every integer partition `α : d.Partition` as a hyperoctahedral double-coset type
`Weingarten.pairCosetType σ`, defines the partition-indexed orthogonal monotone-walk count
`Weingarten.orthoPartitionWalkCount`, and records concrete $d = 1, 2$ orthogonal and symplectic
Weingarten evaluations:

- **Partition realization and walk invariance**: `Weingarten.exists_perm_pairCosetType_eq`,
  `Weingarten.orthoPartitionWalkCount`, `Weingarten.orthoPartitionWalkCount_pairCosetType`.
- **Concrete evaluations ($d = 1, 2$)**: `Weingarten.orthoWeingartenComplex_one`,
  `Weingarten.sympWeingartenComplex_one`, `Weingarten.orthoMonotoneWalkCount_zero_one`,
  `Weingarten.orthoMonotoneWalkCount_zero_swap_zero_two`.

## Main declarations

- `Weingarten.exists_perm_pairCosetType_eq`, `Weingarten.orthoPartitionWalkCount`,
  `Weingarten.orthoPartitionWalkCount_pairCosetType`.
- `Weingarten.orthoWeingartenComplex_one`, `Weingarten.sympWeingartenComplex_one`,
  `Weingarten.orthoMonotoneWalkCount_zero_one`,
  `Weingarten.orthoMonotoneWalkCount_zero_swap_zero_two`.
-/

public section

namespace Weingarten

open TauCeti
open scoped Matrix BigOperators

private def oddCycleShiftPerm (p : ℕ) : Equiv.Perm (Fin (2 * p)) where
  toFun x :=
    if x.1 % 2 = 0 then x else ⟨2 * ((x.1 / 2 + 1) % p) + 1, by
      have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by subst hp0; exact Fin.elim0 x
      have hmod := Nat.mod_lt (x.1 / 2 + 1) hp; omega⟩
  invFun x :=
    if x.1 % 2 = 0 then x else ⟨2 * ((x.1 / 2 + (p - 1)) % p) + 1, by
      have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by subst hp0; exact Fin.elim0 x
      have hmod := Nat.mod_lt (x.1 / 2 + (p - 1)) hp; omega⟩
  left_inv x := by
    by_cases hx : x.1 % 2 = 0
    · apply Fin.ext; simp [hx]
    · have hp : 0 < p := by omega
      have hx2 : x.1 / 2 < p := by omega
      have hmod : (2 * ((x.1 / 2 + 1) % p) + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * ((x.1 / 2 + 1) % p) + 1) / 2 = (x.1 / 2 + 1) % p := by omega
      apply Fin.ext
      simp only [hx, ↓reduceIte]
      have hmod' : (2 * ((x.1 / 2 + 1) % p) + 1) % 2 = 1 := by omega
      simp only [hmod', one_ne_zero, ↓reduceIte, hdiv]
      rw [Nat.mod_add_mod, add_assoc, show 1 + (p - 1) = p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hx2]
      omega
  right_inv x := by
    by_cases hx : x.1 % 2 = 0
    · apply Fin.ext; simp [hx]
    · have hp : 0 < p := by omega
      have hx2 : x.1 / 2 < p := by omega
      have hmod : (2 * ((x.1 / 2 + (p - 1)) % p) + 1) % 2 = 1 := by omega
      have hdiv : (2 * ((x.1 / 2 + (p - 1)) % p) + 1) / 2 = (x.1 / 2 + (p - 1)) % p := by omega
      apply Fin.ext
      simp only [hx, ↓reduceIte, hmod, one_ne_zero, hdiv]
      rw [Nat.mod_add_mod, add_assoc, show (p - 1) + 1 = p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hx2]
      omega

private lemma oddCycleShiftPerm_even {p : ℕ} (r : Fin p) :
    oddCycleShiftPerm p ⟨2 * r.1, by omega⟩ = ⟨2 * r.1, by omega⟩ := by
  apply Fin.ext
  have h0 : (2 * r.1) % 2 = 0 := by omega
  change (if (2 * r.1) % 2 = 0 then (⟨2 * r.1, _⟩ : Fin (2 * p)) else _).1 = 2 * r.1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

private lemma oddCycleShiftPerm_inv_even {p : ℕ} (r : Fin p) :
    (oddCycleShiftPerm p)⁻¹ ⟨2 * r.1, by omega⟩ = ⟨2 * r.1, by omega⟩ := by
  apply Fin.ext
  have h0 : (2 * r.1) % 2 = 0 := by omega
  change (if (2 * r.1) % 2 = 0 then (⟨2 * r.1, _⟩ : Fin (2 * p)) else _).1 = 2 * r.1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

private lemma oddCycleShiftPerm_odd {p : ℕ} (r : Fin p) :
    oddCycleShiftPerm p ⟨2 * r.1 + 1, by omega⟩ =
      ⟨2 * ((r.1 + 1) % p) + 1, by
        have hp : 0 < p := Fin.pos r
        have := Nat.mod_lt (r.1 + 1) hp; omega⟩ := by
  apply Fin.ext
  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
  change (if (2 * r.1 + 1) % 2 = 0 then _ else
    (⟨2 * (((2 * r.1 + 1) / 2 + 1) % p) + 1, _⟩ : Fin (2 * p))).1 = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  exact congrArg (fun k ↦ 2 * ((k + 1) % p) + 1) hd

private lemma oddCycleShiftPerm_inv_odd {p : ℕ} (r : Fin p) :
    (oddCycleShiftPerm p)⁻¹ ⟨2 * r.1 + 1, by omega⟩ =
      ⟨2 * ((r.1 + (p - 1)) % p) + 1, by
        have hp : 0 < p := Fin.pos r
        have := Nat.mod_lt (r.1 + (p - 1)) hp; omega⟩ := by
  apply Fin.ext
  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
  dsimp only [Inv.inv]
  change (if (2 * r.1 + 1) % 2 = 0 then _ else
    (⟨2 * (((2 * r.1 + 1) / 2 + (p - 1)) % p) + 1, _⟩ : Fin (2 * p))).1 = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  exact congrArg (fun k ↦ 2 * ((k + (p - 1)) % p) + 1) hd

private lemma cosetLoopPerm_oddCycleShiftPerm_even {p : ℕ} (r : Fin p) :
    cosetLoopPerm (oddCycleShiftPerm p) ⟨2 * r.1, by omega⟩ =
      ⟨2 * ((r.1 + (p - 1)) % p), by
        have hp : 0 < p := Fin.pos r
        have := Nat.mod_lt (r.1 + (p - 1)) hp; omega⟩ := by
  have hp : 0 < p := Fin.pos r
  rw [cosetLoopPerm_def]
  simp only [Equiv.Perm.mul_apply, basePairing_two_mul, oddCycleShiftPerm_inv_odd]
  have hr' : (r.1 + (p - 1)) % p < p := Nat.mod_lt _ hp
  rw [basePairing_two_mul_add_one p ⟨(r.1 + (p - 1)) % p, hr'⟩]
  exact oddCycleShiftPerm_even ⟨(r.1 + (p - 1)) % p, hr'⟩

private lemma cosetLoopPerm_oddCycleShiftPerm_odd {p : ℕ} (r : Fin p) :
    cosetLoopPerm (oddCycleShiftPerm p) ⟨2 * r.1 + 1, by omega⟩ =
      ⟨2 * ((r.1 + 1) % p) + 1, by
        have hp : 0 < p := Fin.pos r
        have := Nat.mod_lt (r.1 + 1) hp; omega⟩ := by
  rw [cosetLoopPerm_def]
  simp only [Equiv.Perm.mul_apply, basePairing_two_mul_add_one, oddCycleShiftPerm_inv_even,
    basePairing_two_mul]
  exact oddCycleShiftPerm_odd r

private lemma cosetLoopPerm_oddCycleShiftPerm_pow_even {p : ℕ} (hp : 0 < p) (r : Fin p) :
    ∀ k : ℕ, (cosetLoopPerm (oddCycleShiftPerm p) ^ k) ⟨2 * r.1, by omega⟩ =
      ⟨2 * ((r.1 + k * (p - 1)) % p), by have := Nat.mod_lt (r.1 + k * (p - 1)) hp; omega⟩
  | 0 => by ext; simp [Nat.mod_eq_of_lt r.2]
  | k + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cosetLoopPerm_oddCycleShiftPerm_pow_even hp r k,
      cosetLoopPerm_oddCycleShiftPerm_even ⟨(r.1 + k * (p - 1)) % p, Nat.mod_lt _ hp⟩]
    ext; simp [Nat.mod_add_mod, add_assoc, Nat.add_mul, mul_comm, one_mul]

private lemma cosetLoopPerm_oddCycleShiftPerm_pow_odd {p : ℕ} (hp : 0 < p) (r : Fin p) :
    ∀ k : ℕ, (cosetLoopPerm (oddCycleShiftPerm p) ^ k) ⟨2 * r.1 + 1, by omega⟩ =
      ⟨2 * ((r.1 + k) % p) + 1, by have := Nat.mod_lt (r.1 + k) hp; omega⟩
  | 0 => by ext; simp [Nat.mod_eq_of_lt r.2]
  | k + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cosetLoopPerm_oddCycleShiftPerm_pow_odd hp r k,
      cosetLoopPerm_oddCycleShiftPerm_odd ⟨(r.1 + k) % p, Nat.mod_lt _ hp⟩]
    ext; simp [Nat.mod_add_mod, add_assoc]

private lemma oddCycleShiftPerm_cosetLoopPerm_fullCycleType {p : ℕ} (hp : 0 < p) :
    (cosetLoopPerm (oddCycleShiftPerm p)).fullCycleType = {p, p} := by
  classical
  let w := cosetLoopPerm (oddCycleShiftPerm p)
  have hstep_par (z : Fin (2 * p)) : (w z).1 % 2 = z.1 % 2 := by
    by_cases hze : z.1 % 2 = 0
    · have hz_eq : z = ⟨2 * (z.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hz_eq, cosetLoopPerm_oddCycleShiftPerm_even ⟨z.1 / 2, by omega⟩]; simp
    · have hz_eq : z = ⟨2 * (z.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hz_eq, cosetLoopPerm_oddCycleShiftPerm_odd ⟨z.1 / 2, by omega⟩]; simp
  have hsc (x y : Fin (2 * p)) : w.SameCycle x y ↔ x.1 % 2 = y.1 % 2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      have hcomm_succ (a : Fin (2 * p)) (k : ℕ) : (w ^ (k : ℤ)) (w a) = w ((w ^ (k : ℤ)) a) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
        exact Equiv.Perm.congr_fun (Commute.eq (Commute.zpow_left rfl (k : ℤ))) a
      have hcomm_pred (a : Fin (2 * p)) (k : ℕ) :
          (w ^ (-(k : ℤ))) (w⁻¹ a) = w⁻¹ ((w ^ (-(k : ℤ))) a) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
        exact Equiv.Perm.congr_fun
          (Commute.eq (Commute.zpow_left (Commute.refl w).inv_right (-(k : ℤ)))) a
      have hparity : ∀ (n : ℤ) (a : Fin (2 * p)), ((w ^ n) a).1 % 2 = a.1 % 2 := by
        intro n a
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [zpow_add_one, Equiv.Perm.mul_apply, hcomm_succ, hstep_par, ih]
        | pred k ih =>
          rw [zpow_sub_one, Equiv.Perm.mul_apply, hcomm_pred]
          have hz_inv : ∀ q : Fin (2 * p), (w⁻¹ q).1 % 2 = q.1 % 2 := fun q ↦ by
            have := hstep_par (w⁻¹ q)
            have hinv : w (w⁻¹ q) = q := by
              change (w * w⁻¹) q = q
              rw [mul_inv_cancel, Equiv.Perm.one_apply]
            rw [hinv] at this
            exact this.symm
          rw [hz_inv, ih]
      exact (hparity k x).symm
    · intro hpar
      by_cases hxe : x.1 % 2 = 0
      · have hye : y.1 % 2 = 0 := hpar.symm.trans hxe
        let rx : Fin p := ⟨x.1 / 2, by omega⟩; let ry : Fin p := ⟨y.1 / 2, by omega⟩
        let k : ℕ := (rx.1 + (p - ry.1)) % p
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast, show x = ⟨2 * rx.1, by omega⟩ from Fin.ext (by simp [rx]; omega),
          cosetLoopPerm_oddCycleShiftPerm_pow_even hp rx k]
        apply Fin.ext; dsimp only
        have hmod : (rx.1 + k * (p - 1)) % p = ry.1 := by
          have hk1 : (rx.1 + (p - ry.1)) % p * (p - 1) ≡ (rx.1 + (p - ry.1)) * (p - 1) [MOD p] :=
            Nat.ModEq.mul_right (p - 1) (Nat.mod_modEq _ p)
          have hadd : (rx.1 + k * (p - 1)) % p = (rx.1 + (rx.1 + (p - ry.1)) * (p - 1)) % p :=
            Nat.ModEq.add_left rx.1 hk1
          rw [hadd]
          have hlt_ry : ry.1 < p := ry.2
          have hy_le : ry.1 ≤ p - 1 := Nat.le_pred_of_lt hlt_ry
          have hcalcZ : (rx.1 : ℤ) + (rx.1 + ((p : ℤ) - ry.1)) * ((p : ℤ) - 1) =
              ry.1 + (rx.1 + ((p : ℤ) - 1 - ry.1)) * p := by ring
          have hcalc : rx.1 + (rx.1 + (p - ry.1)) * (p - 1) =
              ry.1 + (rx.1 + (p - 1 - ry.1)) * p := by
            zify [hlt_ry.le, hp, hy_le]
            exact hcalcZ
          rw [hcalc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ry.2]
        rw [hmod]
        have : 2 * ry.1 = y.1 := by simp only [ry]; omega
        exact this
      · have hyo : y.1 % 2 ≠ 0 := fun h ↦ hxe (hpar.trans h)
        let rx : Fin p := ⟨x.1 / 2, by omega⟩; let ry : Fin p := ⟨y.1 / 2, by omega⟩
        let k : ℕ := (ry.1 + (p - rx.1)) % p
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast, show x = ⟨2 * rx.1 + 1, by omega⟩ from Fin.ext (by simp [rx]; omega),
          cosetLoopPerm_oddCycleShiftPerm_pow_odd hp rx k]
        apply Fin.ext; dsimp only
        have hmod : (rx.1 + k) % p = ry.1 := by
          rw [Nat.add_mod_mod]
          have hcalc : rx.1 + (ry.1 + (p - rx.1)) = ry.1 + p := by
            have hx_le : rx.1 ≤ p := rx.2.le; omega
          rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt ry.2]
        rw [hmod]
        have : 2 * ry.1 + 1 = y.1 := by simp only [ry]; omega
        exact this
  have hfull := Equiv.Perm.fullCycleType_eq_map_card_filter w (fun x : Fin (2 * p) ↦ x.1 % 2)
    (fun x y ↦ hsc x y)
  have himg : (Finset.univ : Finset (Fin (2 * p))).image (fun x : Fin (2 * p) ↦ x.1 % 2) =
      {0, 1} := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
  have hcard0 : (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 % 2 = 0).card = p := by
    let e : Fin p ≃ {x : Fin (2 * p) // x.1 % 2 = 0} :=
      { toFun := fun r ↦ ⟨⟨2 * r.1, by omega⟩, by simp⟩
        invFun := fun x ↦ ⟨x.1.1 / 2, by omega⟩
        left_inv := fun r ↦ by ext; simp
        right_inv := fun x ↦ by ext; simp; have := x.2; omega }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard1 : (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 % 2 = 1).card = p := by
    let e : Fin p ≃ {x : Fin (2 * p) // x.1 % 2 = 1} :=
      { toFun := fun r ↦ ⟨⟨2 * r.1 + 1, by omega⟩, by simp⟩
        invFun := fun x ↦ ⟨x.1.1 / 2, by omega⟩
        left_inv := fun r ↦ by ext; simp; omega
        right_inv := fun x ↦ by ext; simp; have := x.2; omega }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfull' : w.fullCycleType = (({0, 1} : Finset ℕ).val).map
      (fun c ↦ (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 % 2 = c).card) := by
    rw [hfull]
    convert congrArg (fun S : Finset ℕ ↦
      S.val.map (fun c ↦ (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 % 2 = c).card)) himg
  rw [hfull', Finset.insert_val_of_notMem (by decide), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton, hcard0, hcard1]
  rfl

private def blockSumFinEquiv (a b : ℕ) : Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (a + b)) :=
  finSumFinEquiv.trans (finCongr (by ring))

private lemma basePairing_blockSumFinEquiv (a b : ℕ) :
    (blockSumFinEquiv a b).permCongr (Equiv.Perm.sumCongr (basePairing a) (basePairing b)) =
      basePairing (a + b) := by
  have h_bp : ∀ (m : ℕ) (z : Fin (2 * m)),
      (basePairing m z).1 = if z.1 % 2 = 0 then z.1 + 1 else z.1 - 1 := by
    intro m z
    rcases Nat.mod_two_eq_zero_or_one z.1 with hzm | hzm
    · have hz_eq : z = ⟨2 * (z.1 / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hz_eq, basePairing_two_mul m ⟨z.1 / 2, by omega⟩]
      have h2e : (2 * (z.1 / 2)) % 2 = 0 := by omega
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd h2e h]
    · have hz_eq : z = ⟨2 * (z.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hz_eq, basePairing_two_mul_add_one m ⟨z.1 / 2, by omega⟩]
      have h2o : (2 * (z.1 / 2) + 1) % 2 ≠ 0 := by omega
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2o]; omega
  ext x
  rw [Equiv.permCongr_apply]
  by_cases hx : x.1 < 2 * a
  · let r : Fin (2 * a) := ⟨x.1, hx⟩
    have hxr : x = blockSumFinEquiv a b (Sum.inl r) := by
      ext; simp [blockSumFinEquiv, r]
    conv_lhs => rw [hxr]
    rw [Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    simp only [blockSumFinEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd, h_bp a r]
    rw [h_bp (a + b) x, show r.1 = x.1 from rfl]
  · let r : Fin (2 * b) := ⟨x.1 - 2 * a, by omega⟩
    have hxr : x = blockSumFinEquiv a b (Sum.inr r) := by
      ext; simp [blockSumFinEquiv, r]; omega
    conv_lhs => rw [hxr]
    rw [Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr]
    simp only [blockSumFinEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, h_bp b r]
    rw [h_bp (a + b) x]
    have hmod : r.1 % 2 = x.1 % 2 := by simp only [r]; omega
    rw [hmod]
    split_ifs <;> simp only [r] <;> omega

private lemma cosetLoopPerm_sumCongr (a b : ℕ) (σ₁ : Equiv.Perm (Fin (2 * a)))
    (σ₂ : Equiv.Perm (Fin (2 * b))) :
    cosetLoopPerm ((blockSumFinEquiv a b).permCongr (Equiv.Perm.sumCongr σ₁ σ₂)) =
      (blockSumFinEquiv a b).permCongr
        (Equiv.Perm.sumCongr (cosetLoopPerm σ₁) (cosetLoopPerm σ₂)) := by
  let e := blockSumFinEquiv a b
  have hb := (basePairing_blockSumFinEquiv a b).symm
  rw [cosetLoopPerm_def, cosetLoopPerm_def, cosetLoopPerm_def, hb]
  have hinv_perm : (e.permCongr (Equiv.Perm.sumCongr σ₁ σ₂))⁻¹ =
      e.permCongr (Equiv.Perm.sumCongr σ₁⁻¹ σ₂⁻¹) := by
    apply mul_left_cancel (a := e.permCongr (Equiv.Perm.sumCongr σ₁ σ₂))
    rw [mul_inv_cancel, ← Equiv.permCongr_mul]
    ext x
    simp
  rw [hinv_perm, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
  congr 1
  ext x
  cases x with
  | inl u => simp
  | inr v => simp

private lemma fullCycleType_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr π₁ π₂).fullCycleType = π₁.fullCycleType + π₂.fullCycleType := by
  classical
  have hdisj : ∀ x : α ⊕ β,
      Sum.isLeft ((Equiv.Perm.sumCongr π₁ π₂) x) = Sum.isLeft x := by
    rintro (a | b) <;> rfl
  have hadd := Equiv.Perm.fullCycleType_eq_add_subtypePerm (Equiv.Perm.sumCongr π₁ π₂)
    (fun x : α ⊕ β ↦ Sum.isLeft x = true) fun x ↦ by rw [hdisj x]
  let eL : {x : α ⊕ β // Sum.isLeft x = true} ≃ α :=
    { toFun := fun x ↦ match hx : x.1 with
        | Sum.inl a => a
        | Sum.inr _ => False.elim (by have h := x.2; simp [hx] at h)
      invFun := fun a ↦ ⟨Sum.inl a, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
      right_inv := fun _ ↦ rfl }
  let eR : {x : α ⊕ β // ¬ (Sum.isLeft x = true)} ≃ β :=
    { toFun := fun x ↦ match hx : x.1 with
        | Sum.inr b => b
        | Sum.inl _ => False.elim (by have h := x.2; simp [hx] at h)
      invFun := fun b ↦ ⟨Sum.inr b, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
      right_inv := fun _ ↦ rfl }
  have hL : eL.permCongr ((Equiv.Perm.sumCongr π₁ π₂).subtypePerm fun x ↦ by rw [hdisj x]) =
      π₁ := by
    ext a
    rw [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, ← Equiv.eq_symm_apply]
    apply Subtype.ext
    dsimp only [eL, Equiv.symm_mk]
    rfl
  have hR : eR.permCongr ((Equiv.Perm.sumCongr π₁ π₂).subtypePerm
      fun x ↦ not_congr (by rw [hdisj x])) = π₂ := by
    ext b
    rw [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, ← Equiv.eq_symm_apply]
    apply Subtype.ext
    dsimp only [eR, Equiv.symm_mk]
    rfl
  rw [hadd, ← Equiv.Perm.fullCycleType_permCongr eL, ← Equiv.Perm.fullCycleType_permCongr eR,
    hL, hR]

private noncomputable def blockLoopPerm : (ps : List ℕ) → Equiv.Perm (Fin (2 * ps.sum))
  | [] => 1
  | p :: ps =>
    (blockSumFinEquiv p ps.sum).permCongr
      (Equiv.Perm.sumCongr (oddCycleShiftPerm p) (blockLoopPerm ps))

private lemma blockLoopPerm_fullCycleType (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    (cosetLoopPerm (blockLoopPerm ps)).fullCycleType =
      (ps : Multiset ℕ).bind fun p ↦ ({p, p} : Multiset ℕ) := by
  induction ps with
  | nil =>
    have hf : IsEmpty (Fin (2 * ([] : List ℕ).sum)) := ⟨fun x ↦ Fin.elim0 x⟩
    rw [Subsingleton.elim (cosetLoopPerm (blockLoopPerm [])) 1, Equiv.Perm.fullCycleType_one]
    simp [Fintype.card_eq_zero]
  | cons p ps ih =>
    have hp : 0 < p := hpos p List.mem_cons_self
    have hps : ∀ q ∈ ps, 0 < q := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    have hsum : (p :: ps).sum = p + ps.sum := List.sum_cons
    let e := finCongr (by rw [hsum] : 2 * (p + ps.sum) = 2 * (p :: ps).sum)
    have hloop : cosetLoopPerm (blockLoopPerm (p :: ps)) =
        e.permCongr (cosetLoopPerm ((blockSumFinEquiv p ps.sum).permCongr
          (Equiv.Perm.sumCongr (oddCycleShiftPerm p) (blockLoopPerm ps)))) := by
      rw [cosetLoopPerm_def, cosetLoopPerm_def]
      ext z
      cases hsum
      rfl
    rw [hloop, Equiv.Perm.fullCycleType_permCongr, cosetLoopPerm_sumCongr,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_sumCongr,
      oddCycleShiftPerm_cosetLoopPerm_fullCycleType hp, ih hps,
      show ((p :: ps : List ℕ) : Multiset ℕ) = p ::ₘ (ps : Multiset ℕ) from rfl,
      Multiset.cons_bind]

private lemma multiset_bind_pair_inj : ∀ {s t : Multiset ℕ},
    s.bind (fun m ↦ ({m, m} : Multiset ℕ)) = t.bind (fun m ↦ ({m, m} : Multiset ℕ)) → s = t := by
  intro s t h
  ext m
  have hc := congrArg (Multiset.count m) h
  have hcount : ∀ (u : Multiset ℕ),
      Multiset.count m (u.bind fun k ↦ ({k, k} : Multiset ℕ)) = 2 * Multiset.count m u := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      simp only [Multiset.cons_bind, Multiset.count_add, ih]
      by_cases ham : a = m
      · subst ham; simp [Multiset.insert_eq_cons]; omega
      · simp [Multiset.insert_eq_cons, Ne.symm ham]
  rw [hcount s, hcount t] at hc
  omega

private lemma cosetLoopPerm_mul_mem_left' {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) (τ : Equiv.Perm (Fin (2 * d))) :
    cosetLoopPerm (ζ * τ) = ζ * cosetLoopPerm τ * ζ⁻¹ := by
  have hcomm : ζ * basePairing d * ζ⁻¹ = basePairing d := by
    have hc := (mem_hyperoctahedralPairSubgroup_iff).mp hζ
    rw [← hc.eq, mul_inv_cancel_right]
  have hconj_b_inv (y : Fin (2 * d)) : ζ⁻¹ (basePairing d y) = basePairing d (ζ⁻¹ y) := by
    have h1 := Equiv.Perm.congr_fun hcomm y
    simp only [Equiv.Perm.mul_apply] at h1
    have h2 := congrArg (fun z : Fin (2 * d) ↦ ζ⁻¹ z) h1
    have h3 : ∀ z, ζ⁻¹ (ζ z) = z := fun z ↦ by
      change (ζ⁻¹ * ζ) z = z; rw [inv_mul_cancel, Equiv.Perm.one_apply]
    rw [h3] at h2
    exact h2.symm
  ext x
  simp only [cosetLoopPerm_def, mul_inv_rev, Equiv.Perm.mul_apply, hconj_b_inv]

private lemma cosetLoopPerm_mul_mem_right' {d : ℕ} (τ : Equiv.Perm (Fin (2 * d)))
    {ζ : Equiv.Perm (Fin (2 * d))} (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    cosetLoopPerm (τ * ζ) = cosetLoopPerm τ := by
  have hcomm : ζ * basePairing d * ζ⁻¹ = basePairing d := by
    have hc := (mem_hyperoctahedralPairSubgroup_iff).mp hζ
    rw [← hc.eq, mul_inv_cancel_right]
  ext x
  simp only [cosetLoopPerm_def, mul_inv_rev, Equiv.Perm.mul_apply]
  have h1 : (ζ * basePairing d * ζ⁻¹) (τ⁻¹ (basePairing d x)) =
      basePairing d (τ⁻¹ (basePairing d x)) := by rw [hcomm]
  simp only [Equiv.Perm.mul_apply] at h1
  exact congrArg (fun z : Fin (2 * d) ↦ (τ z).1) h1

private lemma basePairing_finCongr {m n : ℕ} (h : m = n) :
    (finCongr (by rw [h] : 2 * m = 2 * n)).permCongr (basePairing m) = basePairing n := by
  subst h
  ext x; rfl

private noncomputable def partPerm {d : ℕ} (α : d.Partition) : Equiv.Perm (Fin (2 * d)) :=
  (finCongr (congrArg (2 * ·) (by
    have h1 := α.parts_sum
    rwa [← Multiset.coe_toList α.parts, Multiset.sum_coe] at h1))).permCongr
    (blockLoopPerm α.parts.toList)

private lemma partPerm_fullCycleType {d : ℕ} (α : d.Partition) :
    (cosetLoopPerm (partPerm α)).fullCycleType =
      α.parts.bind fun p ↦ ({p, p} : Multiset ℕ) := by
  classical
  set ps := α.parts.toList
  have hps_coe : (ps : Multiset ℕ) = α.parts := Multiset.coe_toList α.parts
  have hsum : ps.sum = d := by
    have h1 := α.parts_sum
    rwa [← hps_coe, Multiset.sum_coe] at h1
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp ↦ by
    apply α.parts_pos
    rw [← hps_coe, Multiset.mem_coe]
    exact hp
  let e := finCongr (by rw [hsum] : 2 * ps.sum = 2 * d)
  have hloop : cosetLoopPerm (partPerm α) = e.permCongr (cosetLoopPerm (blockLoopPerm ps)) := by
    change cosetLoopPerm (e.permCongr (blockLoopPerm ps)) = _
    rw [cosetLoopPerm_def, cosetLoopPerm_def]
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    have hbx : basePairing d x = e (basePairing ps.sum (e.symm x)) := by
      have h1 := Equiv.Perm.congr_fun (basePairing_finCongr hsum) x
      exact h1.symm
    have hby (y : Fin (2 * ps.sum)) : basePairing d (e y) = e (basePairing ps.sum y) := by
      have h1 := Equiv.Perm.congr_fun (basePairing_finCongr hsum) (e y)
      simpa [e] using h1.symm
    have hinv_e (y : Fin (2 * ps.sum)) :
        ((e.permCongr (blockLoopPerm ps))⁻¹) (e y) = e ((blockLoopPerm ps)⁻¹ y) := by
      apply (e.permCongr (blockLoopPerm ps)).injective
      change ((e.permCongr (blockLoopPerm ps)) *
        (e.permCongr (blockLoopPerm ps))⁻¹) (e y) = _
      rw [mul_inv_cancel, Equiv.Perm.one_apply, Equiv.permCongr_apply, e.symm_apply_apply]
      change e y = e (((blockLoopPerm ps) * (blockLoopPerm ps)⁻¹) y)
      rw [mul_inv_cancel, Equiv.Perm.one_apply]
    have he_inv : ∀ z : Fin (2 * ps.sum), e.symm (e z) = z := e.symm_apply_apply
    rw [hbx]
    change (e (blockLoopPerm ps (e.symm (basePairing d
        ((e.permCongr (blockLoopPerm ps))⁻¹ (e (basePairing ps.sum (e.symm x)))))))).1 = _
    rw [hinv_e, hby, he_inv]
  rw [hloop, Equiv.Perm.fullCycleType_permCongr, blockLoopPerm_fullCycleType ps hpos, hps_coe]

/-- Every partition `α : d.Partition` is realized as `pairCosetType σ` for some
`σ : Equiv.Perm (Fin (2 * d))`. -/
theorem exists_perm_pairCosetType_eq {d : ℕ} (α : d.Partition) :
    ∃ σ : Equiv.Perm (Fin (2 * d)), pairCosetType σ = α := by
  classical
  let f : d.Partition → d.Partition := fun γ ↦ pairCosetType (partPerm γ)
  have hinj : Function.Injective f := by
    intro γ₁ γ₂ h
    have hdc := (pairCosetType_eq_iff_mem_doubleCoset (partPerm γ₁) (partPerm γ₂)).mp h
    rw [DoubleCoset.mem_doubleCoset] at hdc
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, h_eq⟩ := hdc
    have hloop : cosetLoopPerm (partPerm γ₁) = ζ₁ * cosetLoopPerm (partPerm γ₂) * ζ₁⁻¹ := by
      rw [h_eq, cosetLoopPerm_mul_mem_right' _ hζ₂, cosetLoopPerm_mul_mem_left' hζ₁]
    have hft : (cosetLoopPerm (partPerm γ₁)).fullCycleType =
        (cosetLoopPerm (partPerm γ₂)).fullCycleType := by
      rw [hloop, Equiv.Perm.fullCycleType_conj]
    rw [partPerm_fullCycleType, partPerm_fullCycleType] at hft
    exact Nat.Partition.ext (multiset_bind_pair_inj hft)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  obtain ⟨γ, hγ⟩ := hsurj α
  exact ⟨partPerm γ, hγ⟩

/-- Monotone walk count $\vec{W}'_k(\alpha)$ indexed by a partition `α : d.Partition`. -/
noncomputable def orthoPartitionWalkCount {d : ℕ} (k : ℕ) (α : d.Partition) : ℕ :=
  orthoMonotoneWalkCount k (Classical.choose (exists_perm_pairCosetType_eq α))

/-- On any permutation `σ` of coset-type `α`,
`orthoPartitionWalkCount k α = orthoMonotoneWalkCount k σ`. -/
theorem orthoPartitionWalkCount_pairCosetType {d : ℕ} (k : ℕ)
    (σ : Equiv.Perm (Fin (2 * d))) :
    orthoPartitionWalkCount k (pairCosetType σ) = orthoMonotoneWalkCount k σ :=
  orthoMonotoneWalkCount_eq_of_pairCosetType_eq k
    (Classical.choose_spec (exists_perm_pairCosetType_eq (pairCosetType σ)))

/-- Explicit $d = 1$ evaluation of `Weingarten.orthoWeingartenComplex`:
`orthoWeingartenComplex 1 z π = z⁻¹`. -/
theorem orthoWeingartenComplex_one (z : ℂ) (π : Equiv.Perm (Fin 2)) :
    orthoWeingartenComplex 1 z π = z⁻¹ := by
  have huniq : Unique (CanonicalPairing 1) :=
    { default := ⟨1, isCanonicalPairing_one 1⟩
      uniq := fun ⟨σ, hσ⟩ ↦ CanonicalPairing.ext (by
        have hlt := ((isCanonicalPairing_def σ).mp hσ).1 0
        have hdec : ∀ q : Equiv.Perm (Fin 2), q 0 < q 1 → q = 1 := by decide
        exact hdec σ hlt) }
  have hG : orthoPairingGramMatrix 1 z = Matrix.of (fun _ _ ↦ z) := by
    ext σ τ
    have hσ := huniq.uniq σ; have hτ := huniq.uniq τ
    rw [hσ, hτ, orthoPairingGramMatrix_apply]
    simp [cosetComponentCount_one]
  rw [orthoWeingartenComplex_def, hG, huniq.uniq (canonicalPairingOfPerm π),
    huniq.uniq ⟨1, isCanonicalPairing_one 1⟩]
  by_cases hz : z = 0
  · subst hz
    have hG0 : (Matrix.of (fun _ _ : CanonicalPairing 1 ↦ (0 : ℂ))) = 0 := rfl
    rw [hG0, Matrix.inv_zero, Matrix.zero_apply, inv_zero]
  · have hmul : Matrix.of (fun _ _ : CanonicalPairing 1 ↦ z) *
        Matrix.of (fun _ _ : CanonicalPairing 1 ↦ z⁻¹) = 1 := by
      ext σ τ
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.of_apply,
        mul_inv_cancel₀ hz, huniq.uniq σ, huniq.uniq τ, Matrix.one_apply_eq]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]

/-- Explicit $d = 1$ evaluation of `Weingarten.sympWeingartenComplex`:
`sympWeingartenComplex 1 z π = sign π * (2 * z)⁻¹`. -/
theorem sympWeingartenComplex_one (z : ℂ) (π : Equiv.Perm (Fin 2)) :
    sympWeingartenComplex 1 z π = ((Equiv.Perm.sign π : ℤ) : ℂ) * (2 * z)⁻¹ := by
  let huniq : Unique (CanonicalPairing 1) :=
    { default := ⟨1, isCanonicalPairing_one 1⟩
      uniq := fun ⟨σ, hσ⟩ ↦ CanonicalPairing.ext (by
        have hlt := ((isCanonicalPairing_def σ).mp hσ).1 0
        have hdec : ∀ q : Equiv.Perm (Fin 2), q 0 < q 1 → q = 1 := by decide
        exact hdec σ hlt) }
  have hG : sympPairingGramMatrix 1 z = Matrix.of (fun _ _ ↦ 2 * z) := by
    ext σ τ
    have hσ := huniq.uniq σ; have hτ := huniq.uniq τ
    rw [hσ, hτ, sympPairingGramMatrix_apply]
    simp [cosetComponentCount_one]
  rw [sympWeingartenComplex_def, hG, huniq.uniq (canonicalPairingOfPerm π),
    huniq.uniq ⟨1, isCanonicalPairing_one 1⟩]
  have hd_one : ((@default (CanonicalPairing 1) huniq.toInhabited : CanonicalPairing 1) :
      Equiv.Perm (Fin 2)) = 1 := rfl
  rw [hd_one, inv_one, one_mul]
  by_cases hz : z = 0
  · subst hz
    have hG0 : (Matrix.of (fun _ _ : CanonicalPairing 1 ↦ (2 * (0 : ℂ)))) = 0 := by
      ext _ _; simp
    rw [hG0, Matrix.inv_zero, Matrix.zero_apply]
    simp
  · have h2z : (2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
    have hmul : Matrix.of (fun _ _ : CanonicalPairing 1 ↦ 2 * z) *
        Matrix.of (fun _ _ : CanonicalPairing 1 ↦ (2 * z)⁻¹) = 1 := by
      ext σ τ
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.of_apply,
        mul_inv_cancel₀ h2z, huniq.uniq σ, huniq.uniq τ, Matrix.one_apply_eq]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]

/-- Concrete base evaluation: for $d = 1$ and $\sigma = 1$, $\vec{W}'_0(1) = 1$. -/
theorem orthoMonotoneWalkCount_zero_one :
    orthoMonotoneWalkCount (d := 1) 0 1 = 1 := by
  rw [orthoMonotoneWalkCount_def, cosetComponentCount_one, Nat.sub_self, Nat.add_zero]
  have huniq : Unique { L : List (Fin (2 * 1) × Fin (2 * 1)) //
      IsEvenMonotoneWalk L ∧ L.length = 0 ∧
        (1 : Equiv.Perm (Fin (2 * 1)))⁻¹ *
          (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup 1 } :=
    { default := ⟨[], by
        refine ⟨(isEvenMonotoneWalk_iff _).mpr ⟨fun _ hp ↦ False.elim (List.not_mem_nil hp),
          List.Pairwise.nil⟩, rfl, by simp [one_mem]⟩⟩
      uniq := fun ⟨L, _, hlen, _⟩ ↦ Subtype.ext (List.length_eq_zero_iff.mp hlen) }
  exact Nat.card_unique

/-- Concrete sharpness evaluation: for $d = 2$ and $\sigma = (0\;2)$ (coset-type $(2)$),
$\vec{W}'_0((0\;2)) = 1$. -/
theorem orthoMonotoneWalkCount_zero_swap_zero_two :
    orthoMonotoneWalkCount (d := 2) 0 (Equiv.swap 0 2) = 1 := by
  have hbp : ∀ x : Fin 4, basePairing 2 x = ![1, 0, 3, 2] x := by
    intro x; fin_cases x
    · exact basePairing_two_mul 2 ⟨0, by omega⟩
    · exact basePairing_two_mul_add_one 2 ⟨0, by omega⟩
    · exact basePairing_two_mul 2 ⟨1, by omega⟩
    · exact basePairing_two_mul_add_one 2 ⟨1, by omega⟩
  have hc : cosetComponentCount (d := 2) (Equiv.swap 0 2) = 1 := by
    have h2c := two_mul_cosetComponentCount (d := 2) (Equiv.swap 0 2)
    let w := cosetLoopPerm (d := 2) (Equiv.swap 0 2)
    have hw_apply (x : Fin 4) :
        w x = Equiv.swap (0 : Fin 4) 2 (basePairing 2 (Equiv.swap 0 2 (basePairing 2 x))) := by
      simp [w, cosetLoopPerm_def, Equiv.Perm.mul_apply, Equiv.swap_inv]
    have hw0 : w 0 = 2 := by rw [hw_apply]; simp only [hbp, Equiv.swap_apply_def]; decide
    have hw2 : w 2 = 0 := by rw [hw_apply]; simp only [hbp, Equiv.swap_apply_def]; decide
    have hw1 : w 1 = 3 := by rw [hw_apply]; simp only [hbp, Equiv.swap_apply_def]; decide
    have hw3 : w 3 = 1 := by rw [hw_apply]; simp only [hbp, Equiv.swap_apply_def]; decide
    have hw_sq : w * w = 1 := by
      ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, hw0, hw1, hw2, hw3]
    have hw_inv : w⁻¹ = w := inv_eq_iff_mul_eq_one.mpr hw_sq
    have hstep (z : Fin 4) : decide (w z = 0 ∨ w z = 2) = decide (z = 0 ∨ z = 2) := by
      fin_cases z <;> simp [hw0, hw1, hw2, hw3]
    have hpow_par (n : ℤ) (a : Fin 4) :
        decide ((w ^ n) a = 0 ∨ (w ^ n) a = 2) = decide (a = 0 ∨ a = 2) := by
      have hcomm_succ : ∀ k : ℕ, (w ^ (k : ℤ)) (w a) = w ((w ^ (k : ℤ)) a) := fun k ↦ by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
        exact Equiv.Perm.congr_fun (Commute.eq (Commute.zpow_left rfl (k : ℤ))) a
      have hcomm_pred : ∀ k : ℕ, (w ^ (-(k : ℤ))) (w a) = w ((w ^ (-(k : ℤ))) a) := fun k ↦ by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
        exact Equiv.Perm.congr_fun (Commute.eq (Commute.zpow_left rfl (-(k : ℤ)))) a
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply, hcomm_succ, hstep, ih]
      | pred k ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hw_inv, hcomm_pred, hstep, ih]
    have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid w)) = 2 := by
      let e : Quotient (Equiv.Perm.SameCycle.setoid w) ≃ Bool :=
        { toFun := Quotient.lift (fun x : Fin 4 ↦ decide (x = 0 ∨ x = 2)) fun x y hxy ↦ by
            obtain ⟨k, rfl⟩ := hxy
            exact (hpow_par k x).symm
          invFun b := Quotient.mk _ (if b then 0 else 1)
          left_inv C := by
            induction C using Quotient.inductionOn' with
            | h x =>
              fin_cases x
              · rfl
              · rfl
              · exact Quotient.sound ⟨1, by simpa using hw0⟩
              · exact Quotient.sound ⟨1, by simpa using hw1⟩
          right_inv b := by cases b <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
    have hcard' : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid w)) = 2 := hcard
    change 2 * cosetComponentCount (d := 2) (Equiv.swap 0 2) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid w)) at h2c
    omega
  rw [orthoMonotoneWalkCount_def, hc, show (2 : ℕ) - 1 + 0 = 1 by omega]
  have hmem02 : (Equiv.swap (0 : Fin 4) 2)⁻¹ * (Equiv.swap (0 : Fin 4) 2) ∈
      hyperoctahedralPairSubgroup 2 := by
    rw [inv_mul_cancel]; exact one_mem _
  have huniq : Unique { L : List (Fin (2 * 2) × Fin (2 * 2)) //
      IsEvenMonotoneWalk (d := 2) L ∧ L.length = 1 ∧
        (Equiv.swap (0 : Fin (2 * 2)) 2)⁻¹ *
          (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup 2 } :=
    { default := ⟨[(0, 2)], by
        refine ⟨(isEvenMonotoneWalk_iff (d := 2) _).mpr ⟨fun p hp ↦ ?_,
          List.pairwise_singleton _ _⟩, rfl, by simp⟩
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨by decide, ⟨1, by decide⟩⟩⟩
      uniq := fun ⟨L, hwalk, hlen, hmem⟩ ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
        have hab := ((isEvenMonotoneWalk_iff (d := 2) _).mp hwalk).1 (a, b) List.mem_cons_self
        have hmem_comm := mem_hyperoctahedralPairSubgroup_iff.mp hmem
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Equiv.swap_inv] at hmem_comm
        have hcomm_fn := Equiv.Perm.ext_iff.mp hmem_comm
        have hfin : a = 0 ∧ b = 2 := by
          have hb_even : b = 2 := by
            rcases hab.2 with ⟨k, hk⟩
            have hlt : a.1 < b.1 := hab.1
            fin_cases b
            · simp at hlt
            · exfalso; have h1 : (1 : ℕ) = k + k := hk; omega
            · rfl
            · exfalso; have h3 : (3 : ℕ) = k + k := hk; omega
          subst hb_even
          fin_cases a
          · exact ⟨rfl, rfl⟩
          · exfalso
            have hc1 := hcomm_fn 1
            simp [Equiv.Perm.mul_apply, hbp, Equiv.swap_apply_def] at hc1
          · exfalso; have := hab.1; revert this; decide
          · exfalso; have := hab.1; revert this; decide
        exact Subtype.ext (by simp [hfin.1, hfin.2]) }
  exact Nat.card_unique

end Weingarten
