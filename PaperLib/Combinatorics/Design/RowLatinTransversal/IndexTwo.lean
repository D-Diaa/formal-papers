/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.PGroup

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Data.ZMod.MulCastHom

/-!
# Non-Cyclic Index-`2` Subgroups of Finite Non-Cyclic `2`-Groups of Order `≥ 16`

This module proves that every finite non-cyclic group `Q` of order `2 ^ k` with `k ≥ 4` (`|Q| ≥ 16`)
contains a non-cyclic subgroup `N ≤ Q` of index `2`.

## Proof overview

Let `|Q| = 2 ^ k` (`k ≥ 4`) with `¬ IsCyclic Q`:
- If `Q` possesses **no** cyclic subgroup of index `2`, Sylow's subgroup-existence theorem yields an
  index-`2` subgroup `N ≤ Q` (`|N| = 2 ^ (k - 1)`), which is automatically non-cyclic.
- If `Q` possesses a cyclic subgroup `A ≤ Q` of index `2`, Suzuki's classification
  (`IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two`) identifies `Q` with one of the five
  canonical families at `k ≥ 4`:
  1. `Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (k - 1)))`,
  2. `ModularMaximalCyclicGroup 2 (k - 3)`,
  3. `DihedralGroup (2 ^ (k - 1))`,
  4. `QuaternionGroup (2 ^ (k - 2))`,
  5. `SemidihedralGroup (k - 4)`.
  In each family, the kernel of the parity character on the cyclic base factor has index `2` and
  contains either two distinct involutions (families 1, 2, 3, 5) or two non-commuting elements
  (family 4, `Q_{2^(k-3)}` with `2 ^ (k - 3) ≥ 2`), so it is non-cyclic.

## Main declarations

- `PaperLib.IsPGroup.exists_not_isCyclic_index_eq_two`: every non-cyclic group `Q` of order `2 ^ k`
  (`k ≥ 4`) admits a subgroup `N ≤ Q` with `N.index = 2` and `¬ IsCyclic N`.

## References

- A. A. Drisko, *Transversals in Row-Latin Rectangles*, J. Combin. Theory Ser. A **84** (1998),
  181–195.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996.
-/

public section

namespace PaperLib.IsPGroup

section NonCyclicIndexTwo

private lemma not_isCyclic_of_two_involutions {H : Type*} [Group H] [Finite H]
    {x y : H} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) (hy1 : y ≠ 1) (hy2 : y ^ 2 = 1) (hxy : x ≠ y) :
    ¬ IsCyclic H := by
  intro hcyc
  have : Fintype H := Fintype.ofFinite H
  have hox : orderOf x = 2 := orderOf_eq_prime hx2 hx1
  have hoy : orderOf y = 2 := orderOf_eq_prime hy2 hy1
  have hle : Subgroup.zpowers x ≤ Subgroup.zpowers y := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, hox, hoy]
  have hxmem : x ∈ Subgroup.zpowers y := hle (Subgroup.mem_zpowers x)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxmem
  have hm_even_or_odd := Int.even_or_odd m
  rcases hm_even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · apply hx1
    have hyz : y ^ (2 : ℤ) = 1 := by simpa using hy2
    calc y ^ (t + t) = (y ^ (2 : ℤ)) ^ t := by rw [← two_mul, zpow_mul]
      _ = 1 := by rw [hyz, one_zpow]
  · apply hxy
    have hyz : y ^ (2 : ℤ) = 1 := by simpa using hy2
    calc y ^ (2 * t + 1) = (y ^ (2 : ℤ)) ^ t * y := by rw [zpow_add, zpow_mul, zpow_one]
      _ = y := by rw [hyz, one_zpow, one_mul]

private lemma index_ker_eq_two_of_surjective {G : Type*} [Group G]
    (π : G →* Multiplicative (ZMod 2)) (hsurj : Function.Surjective π) :
    π.ker.index = 2 := by
  have hq := QuotientGroup.quotientKerEquivOfSurjective π hsurj
  rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

private lemma prod_two_pow_exists_not_isCyclic_index_two {m : ℕ} (hm : 3 ≤ m) :
    ∃ N : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))),
      ¬ IsCyclic N ∧ N.index = 2 := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  let π : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m)) →* Multiplicative (ZMod 2) :=
    ((ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom.toMultiplicative).comp
      (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 ^ m))))
  have hπ_surj : Function.Surjective π := fun z ↦ by
    refine ⟨(1, Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ZMod (2 ^ m))), ?_⟩
    apply Multiplicative.toAdd.injective
    change ZMod.castHom hdvd (ZMod 2) ((Multiplicative.toAdd z).val : ZMod (2 ^ m)) =
      Multiplicative.toAdd z
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨π.ker, ?_, index_ker_eq_two_of_surjective π hπ_surj⟩
  let x₀ : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m)) :=
    (Multiplicative.ofAdd 1, 1)
  let y₀ : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m)) :=
    (1, Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)))
  have hx_mem : x₀ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    change ZMod.castHom hdvd (ZMod 2) (0 : ZMod (2 ^ m)) = 0
    exact map_zero _
  have hy_mem : y₀ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    change ZMod.castHom hdvd (ZMod 2) ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0
    rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 2 (by omega))]
  let x : π.ker := ⟨x₀, hx_mem⟩
  let y : π.ker := ⟨y₀, hy_mem⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hx1 : x ≠ 1 := fun h ↦
    h10 (Multiplicative.ofAdd.injective (congr_arg (Prod.fst ∘ Subtype.val) h))
  have hy1 : y ≠ 1 := fun h ↦ by
    have h1 : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 :=
      Multiplicative.ofAdd.injective (congr_arg (Prod.snd ∘ Subtype.val) h)
    have hdvd' := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle := Nat.le_of_dvd (by positivity) hdvd'
    have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    apply Prod.ext
    · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
      decide
    · exact mul_one 1
  have hy2 : y ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    apply Prod.ext
    · exact mul_one 1
    · change Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) *
        Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 1
      rw [← ofAdd_add]
      have hsum : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) +
          ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
        rw [← Nat.cast_add, ← mul_two, ← pow_succ, show m - 1 + 1 = m by omega, ZMod.natCast_self]
      rw [hsum, ofAdd_zero]
  have hxy : x ≠ y := fun h ↦
    h10 (Multiplicative.ofAdd.injective (congr_arg (Prod.fst ∘ Subtype.val) h))
  exact not_isCyclic_of_two_involutions hx1 hx2 hy1 hy2 hxy

private lemma splitMetacyclic_two_pow_exists_not_isCyclic_index_two {m : ℕ} (hm : 3 ≤ m)
    (u : (ZMod (2 ^ m))ˣ) (hu : u ^ 2 = 1) :
    ∃ N : Subgroup (SplitMetacyclicGroup (2 ^ m) 2 u hu),
      ¬ IsCyclic N ∧ N.index = 2 := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  let c : ZMod (2 ^ m) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
  have hc_unit : ∀ w : (ZMod (2 ^ m))ˣ, c (w : ZMod (2 ^ m)) = 1 := fun w ↦ by
    have h1 : c (w : ZMod (2 ^ m)) * c ((w⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcases (c (w : ZMod (2 ^ m))) with h0 | h1'
    · rw [h0, zero_mul] at h1
      exact absurd h1 zero_ne_one
    · exact h1'
  let π : SplitMetacyclicGroup (2 ^ m) 2 u hu →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (c (Multiplicative.toAdd g.left))
      map_one' := by simp [map_zero]
      map_mul' := fun g₁ g₂ ↦ by
        rw [SemidirectProduct.mul_left, toAdd_mul, map_add,
          SplitMetacyclicGroup.action_apply_toAdd, map_mul, hc_unit, one_mul, ofAdd_add] }
  have hπ_surj : Function.Surjective π := fun z ↦ by
    refine ⟨SemidirectProduct.inl
      (Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ZMod (2 ^ m))), ?_⟩
    apply Multiplicative.toAdd.injective
    change c ((Multiplicative.toAdd z).val : ZMod (2 ^ m)) = Multiplicative.toAdd z
    rw [map_natCast, ZMod.natCast_zmod_val]
  have : Finite (SplitMetacyclicGroup (2 ^ m) 2 u hu) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; positivity)
  refine ⟨π.ker, ?_, index_ker_eq_two_of_surjective π hπ_surj⟩
  let x₀ : SplitMetacyclicGroup (2 ^ m) 2 u hu :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)))
  let y₀ : SplitMetacyclicGroup (2 ^ m) 2 u hu := SplitMetacyclicGroup.s _ _ _ _
  have hx_mem : x₀ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    change c ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0
    rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 2 (by omega))]
  have hy_mem : y₀ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    change c 0 = 0
    exact map_zero c
  let x : π.ker := ⟨x₀, hx_mem⟩
  let y : π.ker := ⟨y₀, hy_mem⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hx1 : x ≠ 1 := fun h ↦ by
    have h1 : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 :=
      Multiplicative.ofAdd.injective (congr_arg (SemidirectProduct.left ∘ Subtype.val) h)
    have hdvd' := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle := Nat.le_of_dvd (by positivity) hdvd'
    have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hy1 : y ≠ 1 := fun h ↦
    h10 (Multiplicative.ofAdd.injective (congr_arg (SemidirectProduct.right ∘ Subtype.val) h))
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    change x₀ * x₀ = 1
    rw [← SemidirectProduct.inl.map_mul, ← ofAdd_add]
    have hsum : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) +
        ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [← Nat.cast_add, ← mul_two, ← pow_succ, show m - 1 + 1 = m by omega, ZMod.natCast_self]
    rw [hsum, ofAdd_zero, map_one]
  have hy2 : y ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    change SplitMetacyclicGroup.s _ _ _ _ * SplitMetacyclicGroup.s _ _ _ _ = 1
    rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_mul, ← ofAdd_add,
      show ((1 : ZMod 2) + 1) = 0 by decide, ofAdd_zero, map_one]
  have hxy : x ≠ y := fun h ↦
    h10 (Multiplicative.ofAdd.injective
      (congr_arg (SemidirectProduct.right ∘ Subtype.val) h).symm)
  exact not_isCyclic_of_two_involutions hx1 hx2 hy1 hy2 hxy

private lemma dihedral_two_pow_exists_not_isCyclic_index_two {m : ℕ} (hm : 3 ≤ m) :
    ∃ N : Subgroup (DihedralGroup (2 ^ m)),
      ¬ IsCyclic N ∧ N.index = 2 := by
  have hev : Even (2 ^ m) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  let π : DihedralGroup (2 ^ m) →* Multiplicative (ZMod 2) :=
    (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp
      (DihedralGroup.evenParityHom hev)
  have hπ_surj : Function.Surjective π :=
    (Prod.fst_surjective).comp (DihedralGroup.evenParityHom_surjective hev)
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  refine ⟨π.ker, ?_, index_ker_eq_two_of_surjective π hπ_surj⟩
  have hx_mem : DihedralGroup.sr 0 ∈ π.ker := by
    simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, DihedralGroup.evenParityHom_sr,
      MonoidHom.coe_fst, map_zero, ofAdd_zero]
  have hy_mem : DihedralGroup.sr 2 ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    simp only [π, MonoidHom.comp_apply, DihedralGroup.evenParityHom_sr, MonoidHom.coe_fst,
      map_ofNat]
    decide
  let x : π.ker := ⟨DihedralGroup.sr 0, hx_mem⟩
  let y : π.ker := ⟨DihedralGroup.sr 2, hy_mem⟩
  have hx1 : x ≠ 1 := fun h ↦ by
    have h1 : DihedralGroup.sr (0 : ZMod (2 ^ m)) = DihedralGroup.r 0 :=
      (congr_arg Subtype.val h).trans DihedralGroup.one_def
    nomatch h1
  have hy1 : y ≠ 1 := fun h ↦ by
    have h1 : DihedralGroup.sr (2 : ZMod (2 ^ m)) = DihedralGroup.r 0 :=
      (congr_arg Subtype.val h).trans DihedralGroup.one_def
    nomatch h1
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    change DihedralGroup.sr 0 * DihedralGroup.sr 0 = 1
    rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
  have hy2 : y ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, sq]
    change DihedralGroup.sr 2 * DihedralGroup.sr 2 = 1
    rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
  have hxy : x ≠ y := fun h ↦ by
    have h1 : (0 : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) :=
      DihedralGroup.sr.inj (congr_arg Subtype.val h)
    have h20 : ((2 : ℕ) : ZMod (2 ^ m)) = 0 := by simpa using h1.symm
    have hdvd' : 2 ^ m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 ^ m)).mp h20
    have hge : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hle : 2 ^ m ≤ 2 := Nat.le_of_dvd Nat.two_pos hdvd'
    omega
  exact not_isCyclic_of_two_involutions hx1 hx2 hy1 hy2 hxy

private lemma quaternion_two_pow_exists_not_isCyclic_index_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ N : Subgroup (QuaternionGroup (2 ^ m)),
      ¬ IsCyclic N ∧ N.index = 2 := by
  have hev : Even (2 ^ m) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  let π : QuaternionGroup (2 ^ m) →* Multiplicative (ZMod 2) :=
    ((MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp
      (DihedralGroup.evenParityHom hev)).comp (QuaternionGroup.toDihedralHom (2 ^ m))
  have hπ_surj : Function.Surjective π :=
    ((Prod.fst_surjective).comp (DihedralGroup.evenParityHom_surjective hev)).comp
      (QuaternionGroup.toDihedralHom_surjective (2 ^ m))
  refine ⟨π.ker, ?_, index_ker_eq_two_of_surjective π hπ_surj⟩
  intro hcyc
  have hx_mem : QuaternionGroup.xa 0 ∈ π.ker := by
    simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, QuaternionGroup.toDihedralHom_xa,
      DihedralGroup.evenParityHom_sr, MonoidHom.coe_fst, map_zero, ofAdd_zero]
  have hy_mem : QuaternionGroup.xa 2 ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    simp only [π, MonoidHom.comp_apply, QuaternionGroup.toDihedralHom_xa,
      DihedralGroup.evenParityHom_sr, MonoidHom.coe_fst, map_ofNat]
    decide
  let x : π.ker := ⟨QuaternionGroup.xa 0, hx_mem⟩
  let y : π.ker := ⟨QuaternionGroup.xa 2, hy_mem⟩
  have hcomm : x * y = y * x := (IsCyclic.commGroup (α := π.ker)).mul_comm x y
  have hval := congr_arg Subtype.val hcomm
  change QuaternionGroup.xa 0 * QuaternionGroup.xa 2 =
    QuaternionGroup.xa 2 * QuaternionGroup.xa 0 at hval
  rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa] at hval
  have hinj := QuaternionGroup.a.inj hval
  have h4 : ((4 : ℕ) : ZMod (2 * 2 ^ m)) = 0 := by
    have hdiff := sub_eq_zero.mpr hinj
    have hring : ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) + 2 - 0 -
        (((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) + 0 - 2) =
        ((4 : ℕ) : ZMod (2 * 2 ^ m)) := by push_cast; ring
    exact hring ▸ hdiff
  have hdvd : 2 * 2 ^ m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (2 * 2 ^ m)).mp h4
  have hge : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hle : 2 * 2 ^ m ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma transport_not_isCyclic_index_two {Q H : Type*} [Group Q] [Group H]
    (e : Q ≃* H) (h : ∃ N : Subgroup H, ¬ IsCyclic N ∧ N.index = 2) :
    ∃ N : Subgroup Q, ¬ IsCyclic N ∧ N.index = 2 := by
  obtain ⟨N, hnc, hidx⟩ := h
  refine ⟨N.comap e.toMonoidHom, fun hcyc ↦ hnc ?_, ?_⟩
  · let eN : N.comap e.toMonoidHom ≃* N :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
    exact isCyclic_of_surjective eN eN.surjective
  · rw [Subgroup.index_comap_of_surjective N e.surjective, hidx]

/-- Every finite non-cyclic group `Q` of order `2 ^ k` with `k ≥ 4` (`|Q| ≥ 16`) possesses a
non-cyclic subgroup `N ≤ Q` of index `2`. -/
theorem exists_not_isCyclic_index_eq_two {Q : Type*} [Group Q] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Nat.card Q = 2 ^ k) (hnc : ¬ IsCyclic Q) :
    ∃ N : Subgroup Q, ¬ IsCyclic N ∧ N.index = 2 := by
  classical
  by_cases hex : ∃ A : Subgroup Q, IsCyclic A ∧ A.index = 2
  · obtain ⟨A, hA_cyc, hA_idx⟩ := hex
    rcases _root_.IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA_idx with
      h1 | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
    · obtain ⟨e⟩ := h1
      exact transport_not_isCyclic_index_two e
        (prod_two_pow_exists_not_isCyclic_index_two (by omega))
    · have hm : 3 ≤ k - 3 + 2 := by omega
      exact transport_not_isCyclic_index_two e
        (splitMetacyclic_two_pow_exists_not_isCyclic_index_two hm _ _)
    · exact transport_not_isCyclic_index_two e
        (dihedral_two_pow_exists_not_isCyclic_index_two (by omega))
    · exact transport_not_isCyclic_index_two e
        (quaternion_two_pow_exists_not_isCyclic_index_two (by omega))
    · have hm : 3 ≤ k - 4 + 3 := by omega
      exact transport_not_isCyclic_index_two e
        (splitMetacyclic_two_pow_exists_not_isCyclic_index_two hm _ _)
  · push Not at hex
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    have hdvd : 2 ^ (k - 1) ∣ Nat.card Q := by
      rw [hcard]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
    have hidx : N.index = 2 := by
      have hm := N.card_mul_index
      rw [hN_card, hcard, show 2 ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hm
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k - 1)) hm
    exact ⟨N, fun hcyc ↦ hex N hcyc hidx, hidx⟩

end NonCyclicIndexTwo

end PaperLib.IsPGroup
