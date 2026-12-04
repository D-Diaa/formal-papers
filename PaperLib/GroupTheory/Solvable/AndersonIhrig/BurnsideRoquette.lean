module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.PGroup
public import PaperLib.GroupTheory.Solvable.AndersonIhrig.SymmetricLift

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Burnside–Roquette Classification of Finite Binary Two-Groups

This module establishes universal presentation and central-quotient helpers for generalized
quaternion / dicyclic groups `QuaternionGroup n` together with the Burnside–Roquette classification
of finite `2`-groups possessing a unique element of order `2`: every finite binary `2`-group is
either cyclic or isomorphic to a generalized quaternion group `QuaternionGroup (2 ^ (m - 2))` of
cardinality `2 ^ m` (`m ≥ 3`).

## Main definitions

- `PaperLib.AndersonIhrig.qLiftFun`, `PaperLib.AndersonIhrig.qLiftHom`: universal group homomorphism
  `QuaternionGroup n →* G` from a pair of generators `(c, x)` satisfying the dicyclic relations.
- `PaperLib.AndersonIhrig.quaternionQuotientCenterEquiv`: central quotient isomorphism
  `QuaternionGroup n ⧸ Subgroup.center (QuaternionGroup n) ≃* DihedralGroup n` for `n ≥ 2`.

## Main results

- `PaperLib.AndersonIhrig.qLiftFun_a`, `PaperLib.AndersonIhrig.qLiftFun_xa`,
  `PaperLib.AndersonIhrig.qLiftHom_bijective`: evaluation simp lemmas and bijectivity criterion for
  `qLiftHom`.
- `PaperLib.AndersonIhrig.quaternionGroup_center_eq`,
  `PaperLib.AndersonIhrig.quaternionGroup_natCard_center`: explicit generator and cardinality `2` of
  `Subgroup.center (QuaternionGroup n)` (`n ≥ 2`).
- `PaperLib.AndersonIhrig.isBinaryGroup_subgroup`,
  `PaperLib.AndersonIhrig.exists_lt_pow_eq_of_mem_zpowers`: binary-subgroup inheritance and bounded
  exponent representation in finite cyclic subgroups.
- `PaperLib.AndersonIhrig.isCyclic_or_quaternionGroup_of_isPGroup_two_of_isBinaryGroup`: the
  Burnside–Roquette theorem classifying finite binary `2`-groups.

## References

- W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press (1911), §104.
- P. Roquette, *Realisierung von Darstellungen endlicher nilpotenter Gruppen*, Arch. Math. **9**
  (1958), 241–250.
- D. Gorenstein, *Finite Groups*, Harper & Row (1968), Theorem 5.4.10.
- B. A. Anderson and E. C. Ihrig, *Every finite solvable group with a unique element of order two,
  except the quaternion group, has a symmetric sequencing*, J. Combin. Des. **1**(1) (1993), 3–14.
-/

public section

namespace PaperLib.AndersonIhrig

section QuaternionHelpers

/-- Underlying map from `QuaternionGroup n` to a group `G` sending `.a i` to `c ^ (ZMod.cast i : ℤ)`
and `.xa i` to `x * c ^ (ZMod.cast i : ℤ)`. -/
@[expose]
def qLiftFun {G : Type*} [Group G] {n : ℕ} (c x : G) : QuaternionGroup n → G
  | .a i => c ^ (ZMod.cast i : ℤ)
  | .xa i => x * c ^ (ZMod.cast i : ℤ)

/-- `qLiftFun c x` evaluates on a rotation `.a i` as `c ^ (ZMod.cast i : ℤ)`. -/
@[simp]
theorem qLiftFun_a {G : Type*} [Group G] {n : ℕ} (c x : G) (i : ZMod (2 * n)) :
    qLiftFun c x (.a i) = c ^ (ZMod.cast i : ℤ) := rfl

/-- `qLiftFun c x` evaluates on `.xa i` as `x * c ^ (ZMod.cast i : ℤ)`. -/
@[simp]
theorem qLiftFun_xa {G : Type*} [Group G] {n : ℕ} (c x : G) (i : ZMod (2 * n)) :
    qLiftFun c x (.xa i) = x * c ^ (ZMod.cast i : ℤ) := rfl

/-- Group homomorphism `QuaternionGroup n →* G` induced by elements `c, x : G` satisfying the
dicyclic presentation relations `c ^ (2 * n) = 1`, `x ^ 2 = c ^ n`, and `x * c * x⁻¹ = c⁻¹`. -/
@[expose]
def qLiftHom {G : Type*} [Group G] {n : ℕ} {c x : G}
    (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    QuaternionGroup n →* G where
  toFun := qLiftFun c x
  map_one' := by rw [QuaternionGroup.one_def]; simp [qLiftFun]
  map_mul' := by
    let m : ℕ := 2 * n
    let p : {f : ℤ →+ Additive G // f (m : ℤ) = 0} :=
      ⟨zmultiplesHom (Additive G) (Additive.ofMul c), by simpa using congrArg Additive.ofMul hc⟩
    let f := (ZMod.lift m p).toMultiplicativeLeft
    have hf_int (z : ℤ) : f (Multiplicative.ofAdd (z : ZMod (2 * n))) = c ^ z := by
      have h := ZMod.lift_coe m p z
      simpa only [f, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
        toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using congrArg Additive.toMul h
    have hf (i : ZMod (2 * n)) : f (Multiplicative.ofAdd i) = c ^ (ZMod.cast i : ℤ) := by
      simpa only [ZMod.intCast_zmod_cast] using hf_int (ZMod.cast i : ℤ)
    have hadd (i j : ZMod (2 * n)) :
        c ^ (ZMod.cast (i + j) : ℤ) = c ^ (ZMod.cast i : ℤ) * c ^ (ZMod.cast j : ℤ) := by
      simpa only [← ofAdd_add, hf] using f.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
    have hneg (i : ZMod (2 * n)) :
        c ^ (ZMod.cast (-i) : ℤ) = (c ^ (ZMod.cast i : ℤ))⁻¹ := by
      simpa only [← ofAdd_neg, hf] using f.map_inv (Multiplicative.ofAdd i)
    have hcn : c ^ (ZMod.cast (n : ZMod (2 * n)) : ℤ) = c ^ n := by
      rw [← hf, ← Int.cast_natCast n, hf_int, zpow_natCast]
    have hcx : c * x = x * c⁻¹ := by
      have h2 : x ^ 2 * c = c * x ^ 2 := by rw [hx]; exact ((Commute.refl c).pow_left n).eq
      calc c * x = c * x ^ 2 * x⁻¹ := by rw [sq, ← mul_assoc c x x, mul_inv_cancel_right]
        _ = x ^ 2 * c * x⁻¹ := by rw [h2]
        _ = x * (x * c * x⁻¹) := by simp [sq, mul_assoc]
        _ = x * c⁻¹ := by rw [hconj]
    have hconj' : x⁻¹ * c * x = c⁻¹ := by rw [mul_assoc, inv_mul_eq_iff_eq_mul, hcx]
    have hmove (i : ZMod (2 * n)) :
        c ^ (ZMod.cast i : ℤ) * x = x * c ^ (ZMod.cast (-i) : ℤ) := by
      rw [hneg]
      have hcz := map_zpow (MulAut.conj x⁻¹) c (ZMod.cast i : ℤ)
      simp only [MulAut.conj_apply, inv_inv, hconj', inv_zpow] at hcz
      rw [← hcz]; simp [mul_assoc]
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a, qLiftFun, hadd]
    · simp only [QuaternionGroup.a_mul_xa, qLiftFun]
      rw [← mul_assoc, hmove, mul_assoc, ← hadd, neg_add_eq_sub]
    · simp only [QuaternionGroup.xa_mul_a, qLiftFun, hadd, mul_assoc]
    · simp only [QuaternionGroup.xa_mul_xa, qLiftFun]
      rw [show (n : ZMod (2 * n)) + j - i = (n : ZMod (2 * n)) + (-i + j) by ring, hadd, hcn, ← hx,
        sq, hadd, mul_assoc x x, ← mul_assoc x (c ^ (ZMod.cast (-i) : ℤ)), ← hmove]
      simp [mul_assoc]

/-- Recognition criterion for `QuaternionGroup n`: if `orderOf c = 2 * n`, `x ^ 2 = c ^ n`,
`x * c * x⁻¹ = c⁻¹`, `x ∉ Subgroup.zpowers c`, and `{c, x}` generates `G`, then `qLiftHom` is
bijective. -/
theorem qLiftHom_bijective {G : Type*} [Group G] {n : ℕ} {c x : G}
    (hord : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹)
    (hx_notMem : x ∉ Subgroup.zpowers c) (hgen : Subgroup.closure ({c, x} : Set G) = ⊤) :
    Function.Bijective (qLiftHom (hord ▸ pow_orderOf_eq_one c) hx hconj) := by
  have hc : c ^ (2 * n) = 1 := hord ▸ pow_orderOf_eq_one c
  have ha1 : qLiftHom hc hx hconj (.a 1) = c := by
    change c ^ (ZMod.cast (1 : ZMod (2 * n)) : ℤ) = c
    conv_rhs => rw [← zpow_one c]
    rw [zpow_eq_zpow_iff_modEq]
    apply Int.ModEq.of_dvd ((orderOf_dvd_of_pow_eq_one hc).natCast)
    rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_one]
  have hxa0 : qLiftHom hc hx hconj (.xa 0) = x := by simp [qLiftHom, qLiftFun]
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, MonoidHom.range_eq_top.mp ?_⟩
  · rintro (i | i) hi
    · change c ^ (ZMod.cast i : ℤ) = 1 at hi
      rw [← zpow_zero c, zpow_eq_zpow_iff_modEq, hord,
        ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_zero] at hi
      rw [hi, QuaternionGroup.a_zero]
    · change x * c ^ (ZMod.cast i : ℤ) = 1 at hi
      exact absurd (Subgroup.mem_zpowers_iff.mpr
        ⟨-(ZMod.cast i : ℤ), by rw [zpow_neg, inv_eq_of_mul_eq_one_left hi]⟩) hx_notMem
  · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨.a 1, ha1⟩
    · exact ⟨.xa 0, hxa0⟩

/-- For `n ≥ 2`, the center of `QuaternionGroup n` is generated by the unique involution `.a n`. -/
theorem quaternionGroup_center_eq {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.center (QuaternionGroup n) =
      Subgroup.zpowers (QuaternionGroup.a (n : ZMod (2 * n))) := by
  have : NeZero n := ⟨by omega⟩
  have han_sq : (QuaternionGroup.a (n : ZMod (2 * n))) ^ 2 = 1 := by
    rw [sq, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
      QuaternionGroup.a_zero]
  have hne2 : (2 : ZMod (2 * n)) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 * n)).mp h0); omega
  ext g
  simp only [Subgroup.mem_center_iff, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ y ↦ ?_⟩
    · have hi : i + i = 0 := by
        have h := hx (.xa 0)
        rw [QuaternionGroup.xa_mul_a, zero_add, QuaternionGroup.a_mul_xa, zero_sub] at h
        exact add_eq_zero_iff_eq_neg.mpr (QuaternionGroup.xa.inj h)
      by_cases hi0 : i = 0
      · exact ⟨0, by rw [zpow_zero, hi0, QuaternionGroup.a_zero]⟩
      · have hiv : i.val = n := by
          have hdvd : 2 * n ∣ i.val + i.val :=
            (ZMod.natCast_eq_zero_iff _ _).mp
              (by rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact hi)
          rw [← two_mul] at hdvd
          obtain ⟨q, hq⟩ : n ∣ i.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          have hi_lt : i.val < 2 * n := i.val_lt
          have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hv0 ↦
            hi0 (by rw [← ZMod.natCast_zmod_val i, hv0, Nat.cast_zero])
          have hq1 : q = 1 := by nlinarith
          rw [hq, hq1, mul_one]
        exact ⟨1, by rw [zpow_one, ← ZMod.natCast_zmod_val i, hiv]⟩
    · rw [← hk]
      have h2n : ∀ m : ℤ, (QuaternionGroup.a (n : ZMod (2 * n))) ^ m =
          if Even m then 1 else QuaternionGroup.a n := fun m ↦ by
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · split_ifs with he
          · rw [← two_mul, zpow_mul, zpow_two, ← sq, han_sq, one_zpow]
          · exact absurd ⟨r, rfl⟩ he
        · split_ifs with he
          · exact absurd he (Int.not_even_iff_odd.mpr ⟨r, rfl⟩)
          · rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, han_sq, one_zpow, one_mul]
      rw [h2n k]
      split_ifs
      · simp
      · rcases y with j | j
        · simp [QuaternionGroup.a_mul_a, add_comm]
        · simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq]
          have h20 : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
            rw [show (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by
              push_cast; ring, ZMod.natCast_self]
          calc j + (n : ZMod (2 * n))
              = j - (n : ZMod (2 * n)) + (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) := by ring
            _ = j - (n : ZMod (2 * n)) := by rw [h20, add_zero]
  · refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have h := hx (.a 1)
      rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at h
      exact absurd (by simpa [sub_eq_add_neg, add_assoc, one_add_one_eq_two] using
        (congrArg (fun t ↦ t - i + 1) (QuaternionGroup.xa.inj h)).symm) hne2
    · exfalso
      have hmem : (QuaternionGroup.a (n : ZMod (2 * n))) ^ k ∈ TauCeti.quaternionRotations n :=
        zpow_mem (TauCeti.a_mem_quaternionRotations n) k
      rw [hk] at hmem
      exact TauCeti.xa_notMem_quaternionRotations i hmem

/-- For `n ≥ 2`, the center of `QuaternionGroup n` has cardinality `2`. -/
theorem quaternionGroup_natCard_center {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Subgroup.center (QuaternionGroup n)) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have han_ord : orderOf (QuaternionGroup.a (n : ZMod (2 * n))) = 2 := by
    rw [orderOf_eq_two_iff_ne_one_and_sq_eq_one]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [QuaternionGroup.one_def] at h
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : n < 2 * n)] at hv
      omega
    · rw [sq, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
        QuaternionGroup.a_zero]
  rw [quaternionGroup_center_eq hn, Nat.card_zpowers, han_ord]

private def qToDihedralHom (n : ℕ) : QuaternionGroup n →* DihedralGroup n where
  toFun
    | .a i => DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
    | .xa i => DihedralGroup.sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
  map_one' := by rw [QuaternionGroup.one_def]; simp
  map_mul' := by
    let π := ZMod.castHom (dvd_mul_left n 2) (ZMod n)
    have hπn : π (n : ZMod (2 * n)) = 0 := by simp [π]
    rintro (i | i) (j | j)
    · simp [map_add]
    · simp [map_sub]
    · simp [map_add]
    · simp only [QuaternionGroup.xa_mul_xa, DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
      change π ((n : ZMod (2 * n)) + j - i) = π j - π i
      rw [map_sub, map_add, hπn, zero_add]

/-- For `n ≥ 2`, the central quotient of `QuaternionGroup n` is isomorphic to `DihedralGroup n`. -/
noncomputable def quaternionQuotientCenterEquiv {n : ℕ} (hn : 2 ≤ n) :
    QuaternionGroup n ⧸ Subgroup.center (QuaternionGroup n) ≃* DihedralGroup n := by
  have : NeZero n := ⟨by omega⟩
  have hsurj : Function.Surjective (qToDihedralHom n) := by
    rintro (j | j)
    · refine ⟨.a (j.val : ZMod (2 * n)), ?_⟩
      change DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) (j.val : ZMod (2 * n))) = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    · refine ⟨.xa (j.val : ZMod (2 * n)), ?_⟩
      change DihedralGroup.sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) (j.val : ZMod (2 * n))) = _
      rw [map_natCast, ZMod.natCast_zmod_val]
  have hker : (qToDihedralHom n).ker = Subgroup.center (QuaternionGroup n) := by
    rw [quaternionGroup_center_eq hn]
    have han_sq : (QuaternionGroup.a (n : ZMod (2 * n))) ^ 2 = 1 := by
      rw [sq, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
        QuaternionGroup.a_zero]
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    rcases g with i | i
    · change DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i) = 1 ↔ _
      rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
      refine ⟨fun hi ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hdvd : n ∣ i.val := by
          rw [← ZMod.natCast_zmod_val i, map_natCast] at hi
          exact (ZMod.natCast_eq_zero_iff i.val n).mp hi
        obtain ⟨q, hq⟩ := hdvd
        have hi_lt : i.val < 2 * n := i.val_lt
        have hq_le : q ≤ 1 := by nlinarith
        interval_cases q
        · rw [mul_zero] at hq
          exact ⟨0, by rw [zpow_zero, ← ZMod.natCast_zmod_val i, hq, Nat.cast_zero]; rfl⟩
        · rw [mul_one] at hq
          exact ⟨1, by rw [zpow_one, ← ZMod.natCast_zmod_val i, hq]⟩
      · rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have h1 : (QuaternionGroup.a (n : ZMod (2 * n))) ^ (r + r) = .a 0 := by
            rw [← two_mul, zpow_mul, zpow_two, ← sq, han_sq, one_zpow]; rfl
          have hi : i = 0 := QuaternionGroup.a.inj (hk.symm.trans h1)
          rw [hi, map_zero]
        · have h1 : (QuaternionGroup.a (n : ZMod (2 * n))) ^ (2 * r + 1) = .a n := by
            rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, han_sq, one_zpow, one_mul]
          have hi : i = n := QuaternionGroup.a.inj (hk.symm.trans h1)
          rw [hi, map_natCast, ZMod.natCast_self]
    · change DihedralGroup.sr _ = 1 ↔ _
      rw [DihedralGroup.one_def]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · cases h
      · have hmem := zpow_mem (TauCeti.a_mem_quaternionRotations (n := n) (n : ZMod (2 * n))) k
        rw [hk] at hmem
        exact absurd hmem (TauCeti.xa_notMem_quaternionRotations i)
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (qToDihedralHom n) hsurj)

end QuaternionHelpers

/-! ### 2. Burnside–Roquette Theorem -/

section BurnsideRoquette

/-- Any subgroup `H` of a binary group `G` containing `binaryInvolution hbin` is itself binary. -/
theorem isBinaryGroup_subgroup {G : Type*} [Group G] (hbin : IsBinaryGroup G)
    (H : Subgroup G) (hz : binaryInvolution hbin ∈ H) : IsBinaryGroup H := by
  let zH : H := ⟨binaryInvolution hbin, hz⟩
  have hord : orderOf zH = 2 := by rw [← Subgroup.orderOf_coe, orderOf_binaryInvolution hbin]
  refine ⟨zH, hord, fun y hy ↦ Subtype.ext ?_⟩
  have hy' : orderOf (y : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hy
  exact eq_binaryInvolution_of_orderOf_eq_two hbin hy'

/-- Every element of `Subgroup.zpowers c` when `orderOf c = N > 0` equals `c ^ v` for some
`v < N`. -/
theorem exists_lt_pow_eq_of_mem_zpowers {G : Type*} [Group G] {c g : G} {N : ℕ}
    (hc : orderOf c = N) (hN : 0 < N) (hg : g ∈ Subgroup.zpowers c) :
    ∃ v < N, c ^ v = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  let r : ℤ := k % (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hrlt : r < (N : ℤ) := Int.emod_lt_of_pos k (by omega)
  refine ⟨r.toNat, by omega, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0, zpow_eq_zpow_iff_modEq, hc]
  exact Int.mod_modEq k N

private lemma isCyclic_of_comm_two_pow_binary :
    ∀ (m : ℕ) {G : Type*} [CommGroup G],
      Nat.card G = 2 ^ m → IsBinaryGroup G → IsCyclic G
  | 0, G, _, hcard, hbin => by
    exfalso
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact binaryInvolution_ne_one hbin (Subsingleton.elim _ _)
  | 1, G, _, hcard, _ => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card (by simpa using hcard)
  | m + 2, G, _, hcard, hbin => by
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    let Z := binaryInvolutionSubgroup hbin
    let π := QuotientGroup.mk' Z
    have hZcard : Nat.card Z = 2 := natCard_binaryInvolutionSubgroup hbin
    have hQcard : Nat.card (G ⧸ Z) = 2 ^ (m + 1) := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hcard, hZcard, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul.symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨w₀, hw₀⟩ := exists_prime_orderOf_dvd_card' 2
      (G := G ⧸ Z) (by rw [hQcard, pow_succ]; exact dvd_mul_left 2 _)
    have hQbin : IsBinaryGroup (G ⧸ Z) := by
      refine ⟨w₀, hw₀, fun y hy ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective Z w₀
      have hxz : x ^ 2 = binaryInvolution hbin := by
        have hx_not : x ∉ Z := fun hxZ ↦ by
          have h1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hxZ
          rw [h1, orderOf_one] at hy; omega
        have hx2Z : x ^ 2 ∈ Z := (QuotientGroup.eq_one_iff (x ^ 2)).mp <| by
          change π (x ^ 2) = 1
          rw [map_pow]; exact ((orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mp hy).2
        rcases (mem_binaryInvolutionSubgroup_iff hbin).mp hx2Z with h1 | hz
        · exfalso
          have ho : orderOf x = 2 := (orderOf_eq_two_iff_ne_one_and_sq_eq_one x).mpr
            ⟨fun hx1 ↦ hx_not (hx1 ▸ one_mem Z), h1⟩
          exact hx_not (eq_binaryInvolution_of_orderOf_eq_two hbin ho ▸ Subgroup.mem_zpowers _)
        · exact hz
      have hwz : w ^ 2 = binaryInvolution hbin := by
        have hw_not : w ∉ Z := fun hwZ ↦ by
          have h1 : π w = 1 := (QuotientGroup.eq_one_iff w).mpr hwZ
          rw [h1, orderOf_one] at hw₀; omega
        have hw2Z : w ^ 2 ∈ Z := (QuotientGroup.eq_one_iff (w ^ 2)).mp <| by
          change π (w ^ 2) = 1
          rw [map_pow]; exact ((orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mp hw₀).2
        rcases (mem_binaryInvolutionSubgroup_iff hbin).mp hw2Z with h1 | hz
        · exfalso
          have ho : orderOf w = 2 := (orderOf_eq_two_iff_ne_one_and_sq_eq_one w).mpr
            ⟨fun hw1 ↦ hw_not (hw1 ▸ one_mem Z), h1⟩
          exact hw_not (eq_binaryInvolution_of_orderOf_eq_two hbin ho ▸ Subgroup.mem_zpowers _)
        · exact hz
      have hdiff : (x * w⁻¹) ^ 2 = 1 := by
        rw [mul_pow, inv_pow, hxz, hwz, mul_inv_cancel]
      have hmemZ : x * w⁻¹ ∈ Z := by
        by_cases h1 : x * w⁻¹ = 1
        · exact h1 ▸ one_mem Z
        · have ho : orderOf (x * w⁻¹) = 2 :=
            (orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mpr ⟨h1, hdiff⟩
          exact eq_binaryInvolution_of_orderOf_eq_two hbin ho ▸ Subgroup.mem_zpowers _
      have hq1 : π (x * w⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmemZ
      rw [map_mul, map_inv] at hq1
      exact mul_inv_eq_one.mp hq1
    have hQcyc : IsCyclic (G ⧸ Z) := isCyclic_of_comm_two_pow_binary (m + 1) hQcard hQbin
    obtain ⟨cbar, hcbar⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hQcyc
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective Z cbar
    refine isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨c, ?_⟩
    have hc_pow_Z : c ^ (2 ^ (m + 1)) ∈ Z := (QuotientGroup.eq_one_iff _).mp <| by
      change π (c ^ (2 ^ (m + 1))) = 1
      rw [map_pow, ← hQcard]
      exact orderOf_dvd_iff_pow_eq_one.mp (hcbar ▸ dvd_rfl)
    rcases (mem_binaryInvolutionSubgroup_iff hbin).mp hc_pow_Z with h1 | hz
    · exfalso
      let u := c ^ (2 ^ m)
      have hu2 : u ^ 2 = 1 := by
        dsimp only [u]; rw [← pow_mul, ← pow_succ, h1]
      have hu_notZ : u ∉ Z := fun huZ ↦ by
        have hπu : (π c) ^ (2 ^ m) = 1 := by
          rw [← map_pow]; exact (QuotientGroup.eq_one_iff u).mpr huZ
        have hdvd : 2 ^ (m + 1) ∣ 2 ^ m := by
          rw [← hQcard, ← hcbar]; exact orderOf_dvd_of_pow_eq_one hπu
        have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
        omega
      have hu_ne1 : u ≠ 1 := fun h0 ↦ hu_notZ (h0 ▸ one_mem Z)
      have ho : orderOf u = 2 := (orderOf_eq_two_iff_ne_one_and_sq_eq_one u).mpr ⟨hu_ne1, hu2⟩
      exact hu_notZ (eq_binaryInvolution_of_orderOf_eq_two hbin ho ▸ Subgroup.mem_zpowers _)
    · have hc_pow_top : c ^ (2 ^ (m + 2)) = 1 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ, pow_mul, hz, binaryInvolution_sq]
      have hdvd_up : orderOf c ∣ 2 ^ (m + 2) := orderOf_dvd_of_pow_eq_one hc_pow_top
      obtain ⟨r, _, hord_c⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_up
      have hr_eq : r = m + 2 := by
        by_contra hne
        have hr_le' : r ≤ m + 1 := by omega
        have hc1 : c ^ (2 ^ (m + 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hord_c ▸ Nat.pow_dvd_pow 2 hr_le')
        exact binaryInvolution_ne_one hbin (hz.symm.trans hc1)
      rw [hord_c, hr_eq, hcard]

private lemma isCyclic_of_isBinaryGroup_of_natCard_four {G : Type*} [Group G]
    (hbin : IsBinaryGroup G) (hcard : Nat.card G = 4) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_cases hsq : ∀ g : G, g ^ 2 = 1
  · have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by rw [← sq, hsq])
    let _ : CommGroup G :=
      { ‹Group G› with
        mul_comm := fun x y ↦ by
          calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
            _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
            _ = y * x := by rw [hinv, hinv] }
    exact isCyclic_of_comm_two_pow_binary 2 hcard hbin
  · push Not at hsq
    obtain ⟨x, hx2⟩ := hsq
    refine isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, ?_⟩
    have hdvd : orderOf x ∣ 4 := hcard ▸ orderOf_dvd_natCard x
    have hndvd2 : ¬ orderOf x ∣ 2 := fun h ↦ hx2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf x := orderOf_pos x
    interval_cases orderOf x <;> omega

private lemma quaternion_of_cyclic_index_two {P : Type*} [Group P] {m : ℕ} (hm3 : 3 ≤ m)
    (hcard : Nat.card P = 2 ^ m) (hbin : IsBinaryGroup P) (hnc : ¬ IsCyclic P)
    (M : Subgroup P) (hMcyc : IsCyclic M) (hMidx : M.index = 2) :
    Nonempty (P ≃* QuaternionGroup (2 ^ (m - 2))) := by
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hMnorm : M.Normal := Subgroup.normal_of_index_eq_two hMidx
  let N : ℕ := 2 ^ (m - 1)
  have hN_ge4 : 4 ≤ N := by
    dsimp [N]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMcard : Nat.card M = N := by
    have hmul := M.card_mul_index
    rw [hMidx, hcard, show 2 ^ m = N * 2 by dsimp [N]; rw [← pow_succ]; congr 1; omega] at hmul
    omega
  obtain ⟨c₀, hc₀_ord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hMcyc
  let c : P := c₀.1
  have hc_ord : orderOf c = N := by rw [Subgroup.orderOf_coe, hc₀_ord, hMcard]
  have hM_eq : M = Subgroup.zpowers c := by
    refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr c₀.2) ?_).symm
    rw [Nat.card_zpowers, hc_ord, hMcard]
  have hz_eq : c ^ (2 ^ (m - 2)) = binaryInvolution hbin := by
    have hsq : (c ^ (2 ^ (m - 2))) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
      change c ^ N = 1
      rw [← hc_ord, pow_orderOf_eq_one]
    have hne : c ^ (2 ^ (m - 2)) ≠ 1 := fun h1 ↦ by
      have hdvd : N ∣ 2 ^ (m - 2) := hc_ord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      omega
    exact eq_binaryInvolution_of_orderOf_eq_two hbin
      ((orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mpr ⟨hne, hsq⟩)
  have hz_mem_M : binaryInvolution hbin ∈ M := by
    rw [hM_eq, ← hz_eq]; exact pow_mem (Subgroup.mem_zpowers c) _
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ by rw [htop, Subgroup.index_top] at hMidx; omega
  have hex_x : ∃ x : P, x ∉ M := by
    by_contra hall; push Not at hall
    exact hM_ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨x, hx_notM⟩ := hex_x
  have hgen : Subgroup.closure ({c, x} : Set P) = ⊤ := by
    let L := Subgroup.closure ({c, x} : Set P)
    have hML : M ≤ L := by
      rw [hM_eq, Subgroup.zpowers_le]; exact Subgroup.subset_closure (Set.mem_insert c _)
    have hmul := Subgroup.relIndex_mul_index hML
    rw [hMidx] at hmul
    have hL0 : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hLle : L.index ≤ 2 := Nat.le_of_dvd (by decide) ⟨M.relIndex L, by linarith⟩
    interval_cases hLi : L.index
    · omega
    · exact Subgroup.index_eq_one.mp hLi
    · exfalso
      have hcardL : Nat.card L = Nat.card M := by
        have h1 := L.card_mul_index
        have h2 := M.card_mul_index
        rw [hLi] at h1; rw [hMidx] at h2; omega
      have hML_eq : M = L := Subgroup.eq_of_le_of_card_ge hML (le_of_eq hcardL)
      exact hx_notM (hML_eq ▸ Subgroup.subset_closure (Set.mem_insert_of_mem c (by simp)))
  have hx2_mem : x ^ 2 ∈ M := by
    have hQ2 : Nat.card (P ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hMidx]
    refine (QuotientGroup.eq_one_iff (x ^ 2)).mp ?_
    change (QuotientGroup.mk' M) (x ^ 2) = 1
    rw [map_pow, ← hQ2]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard _)
  obtain ⟨v, hv_lt, hv_eq⟩ := exists_lt_pow_eq_of_mem_zpowers hc_ord (by omega)
    (hM_eq ▸ hMnorm.conj_mem c (hM_eq ▸ Subgroup.mem_zpowers c) x)
  obtain ⟨w, hw_lt, hw_eq⟩ := exists_lt_pow_eq_of_mem_zpowers hc_ord (by omega) (hM_eq ▸ hx2_mem)
  have hx2_comm_c : x ^ 2 * c = c * x ^ 2 := by
    rw [← hw_eq]; exact ((Commute.refl c).pow_left w).eq
  have hconj_pow : ∀ k : ℕ, x * c ^ k * x⁻¹ = c ^ (v * k) := fun k ↦ by
    have hmap := map_pow (MulAut.conj x) c k
    simp only [MulAut.conj_apply, ← hv_eq, ← pow_mul] at hmap
    exact hmap
  have hvv_mod : v * v ≡ 1 [MOD N] := by
    rw [← hc_ord, ← pow_eq_pow_iff_modEq]
    calc c ^ (v * v) = x * c ^ v * x⁻¹ := (hconj_pow v).symm
      _ = x * (x * c * x⁻¹) * x⁻¹ := by rw [hv_eq]
      _ = x ^ 2 * c * (x ^ 2)⁻¹ := by simp [sq, mul_assoc]
      _ = c * x ^ 2 * (x ^ 2)⁻¹ := by rw [hx2_comm_c]
      _ = c ^ 1 := by simp
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz, zero_mul] at hvv_mod
    have hdvd : N ∣ 1 := (Nat.modEq_iff_dvd' (by decide)).mp hvv_mod
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hdvd_vv : N ∣ v * v - 1 := (Nat.modEq_iff_dvd' (by nlinarith)).mp hvv_mod.symm
  have hv_odd : Odd v := by
    rcases Nat.even_or_odd v with ⟨u, rfl⟩ | hodd
    · exfalso
      have hN_ev : 2 ∣ N := ⟨2 ^ (m - 2), by
        dsimp [N]; rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]⟩
      obtain ⟨a, ha⟩ := dvd_trans hN_ev hdvd_vv
      have hsq_eq : (u + u) * (u + u) = 2 * (2 * (u * u)) := by ring
      have hge1 : 1 ≤ 2 * (2 * (u * u)) := by rw [← hsq_eq]; nlinarith
      omega
    · exact hodd
  have hvw_dvd : N ∣ (v - 1) * w := by
    have hmod : w ≡ v * w [MOD N] := by
      rw [← hc_ord, ← pow_eq_pow_iff_modEq]
      calc c ^ w = x ^ 2 := hw_eq
        _ = x * x ^ 2 * x⁻¹ := by simp [sq, mul_assoc]
        _ = x * c ^ w * x⁻¹ := by rw [← hw_eq]
        _ = c ^ (v * w) := hconj_pow w
    have hd := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left w hv_pos)).mp hmod
    rwa [show v * w - w = (v - 1) * w by rw [Nat.sub_mul, one_mul]] at hd
  have hno_sq : ∀ t : ℕ, ¬ (N ∣ w + (v + 1) * t) := fun t hdvd ↦ by
    have hsq1 : (x * c ^ t) ^ 2 = 1 := by
      calc (x * c ^ t) ^ 2
          = (x * c ^ t * x⁻¹) * (x ^ 2 * c ^ t) := by simp [sq, mul_assoc]
        _ = c ^ (v * t) * (c ^ w * c ^ t) := by rw [hconj_pow, ← hw_eq]
        _ = c ^ (v * t + (w + t)) := by rw [← pow_add, ← pow_add]
        _ = c ^ (w + (v + 1) * t) := by congr 1; ring
        _ = 1 := orderOf_dvd_iff_pow_eq_one.mp (hc_ord ▸ hdvd)
    have hnotM : x * c ^ t ∉ M := fun hmem ↦ by
      have hct : c ^ t ∈ M := pow_mem c₀.2 t
      have hx_in := M.mul_mem hmem (M.inv_mem hct)
      rw [mul_inv_cancel_right] at hx_in
      exact hx_notM hx_in
    have hne1 : x * c ^ t ≠ 1 := fun h1 ↦ hnotM (h1 ▸ one_mem M)
    have ho2 : orderOf (x * c ^ t) = 2 :=
      (orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mpr ⟨hne1, hsq1⟩
    exact hnotM (eq_binaryInvolution_of_orderOf_eq_two hbin ho2 ▸ hz_mem_M)
  obtain ⟨u, rfl⟩ := hv_odd
  have hu_lt : u < 2 ^ (m - 2) := by
    have : N = 2 * 2 ^ (m - 2) := by
      dsimp [N]; rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
    omega
  have hu_dvd : 2 ^ (m - 3) ∣ u * (u + 1) := by
    have h1 : (2 * u + 1) * (2 * u + 1) - 1 = 4 * (u * (u + 1)) := by
      have : (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by ring
      omega
    have h2 : N = 4 * 2 ^ (m - 3) := by
      dsimp [N]; rw [show m - 1 = 2 + (m - 3) by omega, pow_add]; norm_num
    rw [h1, h2] at hdvd_vv
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd_vv
  have hu_cases : u = 0 ∨ u = 2 ^ (m - 3) ∨
      (4 ≤ m ∧ u + 1 = 2 ^ (m - 3)) ∨ u + 1 = 2 ^ (m - 2) := by
    rcases Nat.even_or_odd u with ⟨r, hr⟩ | hu_odd
    · have hcop : Nat.Coprime (2 ^ (m - 3)) (u + 1) :=
        (Nat.coprime_two_left.mpr ⟨r, by omega⟩).pow_left (m - 3)
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_right hu_dvd
      have h2pow : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
        rw [show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]
      have hq_le : q ≤ 1 := by nlinarith [ Nat.one_le_two_pow (n := m - 3) ]
      interval_cases q
      · left; omega
      · right; left; omega
    · have hcop : Nat.Coprime (2 ^ (m - 3)) u :=
        (Nat.coprime_two_left.mpr hu_odd).pow_left (m - 3)
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hu_dvd
      have h2pow : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
        rw [show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]
      have hq_pos : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | h0
        · simp at hq
        · omega
      have hq_le : q ≤ 2 := by nlinarith [ Nat.one_le_two_pow (n := m - 3) ]
      interval_cases q
      · by_cases hm4 : 4 ≤ m
        · right; right; left; exact ⟨hm4, by omega⟩
        · have hm_eq3 : m = 3 := by omega
          subst hm_eq3; norm_num at hq hu_odd; omega
      · right; right; right; linarith
  rcases hu_cases with rfl | hu_mid | ⟨hm4, hu_sub⟩ | hu_top
  · -- Case 1: u = 0, so v = 1 and P is commutative, contradicting ¬ IsCyclic P
    exfalso
    have hxc : Commute x c := by
      rw [commute_iff_eq]
      have h := hv_eq.symm
      simpa using mul_inv_eq_iff_eq_mul.mp h
    have hcent_c : c ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      have hle : (⊤ : Subgroup P) ≤ Subgroup.centralizer ({c} : Set P) := by
        rw [← hgen, Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff] at hz; subst hz; rfl
        · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff] at hz; subst hz; exact hxc.symm.eq
      intro g
      exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top g)) c rfl).symm
    have hcent_x : x ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      have hle : (⊤ : Subgroup P) ≤ Subgroup.centralizer ({x} : Set P) := by
        rw [← hgen, Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff] at hz; subst hz; exact hxc.eq
        · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff] at hz; subst hz; rfl
      intro g
      exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top g)) x rfl).symm
    have hcent_top : Subgroup.center P = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hcent_c
      · exact hcent_x
    let _ : CommGroup P :=
      { ‹Group P› with
        mul_comm := fun a b ↦ by
          have hb : b ∈ Subgroup.center P := hcent_top ▸ Subgroup.mem_top b
          exact Subgroup.mem_center_iff.mp hb a }
    exact hnc (isCyclic_of_comm_two_pow_binary m hcard hbin)
  · -- Case 2: u = 2 ^ (m - 3) (impossible for m ≥ 4; reduces to m = 3 otherwise).
    by_cases hm4 : 4 ≤ m
    · exfalso
      have hv1 : 2 * u + 1 - 1 = 2 ^ (m - 2) := by
        rw [hu_mid, show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]; omega
      rw [hv1] at hvw_dvd
      have hN2 : N = 2 ^ (m - 2) * 2 := by
        dsimp [N]; rw [show m - 1 = (m - 2) + 1 by omega, pow_add, pow_one]
      rw [hN2] at hvw_dvd
      obtain ⟨w₀, hw₀⟩ : 2 ∣ w :=
        (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (m - 2))).mp hvw_dvd
      let q : ℕ := 2 ^ (m - 3) + 1
      have hq_odd : Odd q := ⟨2 ^ (m - 4), by
        dsimp [q]; rw [show m - 3 = 1 + (m - 4) by omega, pow_add, pow_one]⟩
      have hcop : Nat.Coprime q (2 ^ (m - 2)) :=
        (Nat.coprime_two_right.mpr hq_odd).pow_right (m - 2)
      let K := 2 ^ (m - 2)
      have : NeZero K := ⟨by positivity⟩
      let uq : (ZMod K)ˣ := ZMod.unitOfCoprime q hcop
      let zt : ZMod K := -(w₀ : ZMod K) * ↑uq⁻¹
      have hzt : (w₀ : ZMod K) + (q : ZMod K) * (zt.val : ZMod K) = 0 := by
        rw [ZMod.natCast_zmod_val]
        change (w₀ : ZMod K) + (uq : ZMod K) * (-(w₀ : ZMod K) * ↑uq⁻¹) = 0
        rw [← mul_assoc, mul_comm (uq : ZMod K) _, mul_assoc, Units.mul_inv, mul_one,
          add_neg_cancel]
      have hdvdK : K ∣ w₀ + q * zt.val :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hzt)
      refine hno_sq zt.val ?_
      obtain ⟨s, hs⟩ := hdvdK
      use s
      have hv_plus : 2 * u + 1 + 1 = 2 * q := by dsimp [q]; rw [hu_mid]; ring
      rw [hw₀, hv_plus, show N = 2 * K by dsimp [K]; linarith]
      calc 2 * w₀ + 2 * q * zt.val = 2 * (w₀ + q * zt.val) := by ring
        _ = 2 * (K * s) := by rw [hs]
        _ = 2 * K * s := by ring
    · have hm3_eq : m = 3 := by omega
      subst hm3_eq
      norm_num at hu_mid
      subst hu_mid
      -- Here m = 3, N = 4, v = 3, c ^ 3 = c⁻¹
      have hconj_inv : x * c * x⁻¹ = c⁻¹ := by
        rw [← hv_eq]
        apply mul_eq_one_iff_eq_inv'.mp
        rw [← pow_succ', show 2 * 1 + 1 + 1 = N from rfl, ← hc_ord, pow_orderOf_eq_one]
      have hw_eq2 : w = 2 := by
        have h0 := hno_sq 0
        have h1 := hno_sq 1
        dsimp [N] at hw_lt hvw_dvd h0 h1
        interval_cases w <;> omega
      have hx2_eq : x ^ 2 = c ^ (2 ^ (3 - 2)) := by
        norm_num; exact hw_eq.symm.trans (by rw [hw_eq2])
      have hord_c' : orderOf c = 2 * 2 ^ (3 - 2) := by norm_num; exact hc_ord
      exact ⟨(MulEquiv.ofBijective _ (qLiftHom_bijective hord_c' hx2_eq hconj_inv
        (hM_eq ▸ hx_notM) hgen)).symm⟩
  · -- Case 3: 4 ≤ m and u + 1 = 2 ^ (m - 3)
    exfalso
    let r : ℕ := 2 ^ (m - 3) - 1
    have hr_odd : Odd r := ⟨2 ^ (m - 4) - 1, by
      dsimp [r]
      have hpow : 2 ^ (m - 3) = 2 * 2 ^ (m - 4) := by
        rw [show m - 3 = 1 + (m - 4) by omega, pow_add, pow_one]
      have hpos : 1 ≤ 2 ^ (m - 4) := Nat.one_le_two_pow
      omega⟩
    have hv_minus : 2 * u + 1 - 1 = 2 * r := by dsimp [r]; omega
    have hN2 : N = 2 * 2 ^ (m - 2) := by
      dsimp [N]; rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
    rw [hv_minus, hN2, mul_assoc] at hvw_dvd
    have hdvd2 : 2 ^ (m - 2) ∣ r * w := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hvw_dvd
    have hcop : Nat.Coprime (2 ^ (m - 2)) r :=
      (Nat.coprime_two_left.mpr hr_odd).pow_left (m - 2)
    obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd2
    have hq_le : q ≤ 1 := by nlinarith [ Nat.one_le_two_pow (n := m - 2) ]
    interval_cases q
    · refine hno_sq 0 ?_; simp [hq]
    · refine hno_sq 1 ?_
      have hv_plus : 2 * u + 1 + 1 = 2 ^ (m - 2) := by
        have : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
          rw [show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]
        omega
      rw [hq, mul_one, hv_plus, mul_one, ← two_mul, ← hN2]
  · -- Case 4: u + 1 = 2 ^ (m - 2), so v = 2 ^ (m - 1) - 1 and P ≃* QuaternionGroup (2 ^ (m - 2))
    let r : ℕ := 2 ^ (m - 2) - 1
    have hr_odd : Odd r := ⟨2 ^ (m - 3) - 1, by
      dsimp [r]
      have hpow : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
        rw [show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]
      have hpos : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
      omega⟩
    have hv_minus : 2 * u + 1 - 1 = 2 * r := by dsimp [r]; omega
    have hN2 : N = 2 * 2 ^ (m - 2) := by
      dsimp [N]; rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
    have hvw_dvd' := hvw_dvd
    rw [hv_minus, hN2, mul_assoc] at hvw_dvd'
    have hdvd2 : 2 ^ (m - 2) ∣ r * w := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hvw_dvd'
    have hcop : Nat.Coprime (2 ^ (m - 2)) r :=
      (Nat.coprime_two_left.mpr hr_odd).pow_left (m - 2)
    obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd2
    have hq_le : q ≤ 1 := by nlinarith [ Nat.one_le_two_pow (n := m - 2) ]
    have hw_eq_half : w = 2 ^ (m - 2) := by
      interval_cases q
      · exfalso; exact hno_sq 0 (by simp [hq])
      · omega
    have hconj_inv : x * c * x⁻¹ = c⁻¹ := by
      rw [← hv_eq]
      apply mul_eq_one_iff_eq_inv'.mp
      rw [← pow_succ', show 2 * u + 1 + 1 = N by omega, ← hc_ord, pow_orderOf_eq_one]
    have hx2_eq : x ^ 2 = c ^ (2 ^ (m - 2)) := hw_eq.symm.trans (by rw [hw_eq_half])
    have hord_c' : orderOf c = 2 * 2 ^ (m - 2) := hc_ord.trans hN2
    exact ⟨(MulEquiv.ofBijective _ (qLiftHom_bijective hord_c' hx2_eq hconj_inv
      (hM_eq ▸ hx_notM) hgen)).symm⟩

private lemma burnside_roquette_aux :
    ∀ (m : ℕ) {P : Type*} [Group P],
      Nat.card P = 2 ^ m → IsBinaryGroup P →
      IsCyclic P ∨ (3 ≤ m ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (m - 2))))
  | 0, P, _, hcard, hbin => by
    exfalso
    have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact binaryInvolution_ne_one hbin (Subsingleton.elim _ _)
  | 1, P, _, hcard, _ => by
    left
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card (by simpa using hcard)
  | 2, P, _, hcard, hbin => Or.inl (isCyclic_of_isBinaryGroup_of_natCard_four hbin hcard)
  | m + 3, P, _, hcard, hbin => by
    by_cases hcyc : IsCyclic P
    · exact Or.inl hcyc
    · right
      refine ⟨by omega, ?_⟩
      have : Finite P := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let Z := binaryInvolutionSubgroup hbin
      let π := QuotientGroup.mk' Z
      have hQcard : Nat.card (P ⧸ Z) = 2 ^ (m + 2) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [hcard, natCard_binaryInvolutionSubgroup, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul.symm
      have hQ2 : IsPGroup 2 (P ⧸ Z) := IsPGroup.of_card hQcard
      have hQnt : Nontrivial (P ⧸ Z) := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hQcard]; exact one_lt_pow₀ (by decide) (by omega))
      have hZnt : Nontrivial (Subgroup.center (P ⧸ Z)) := hQ2.center_nontrivial
      have h2dvdZ : 2 ∣ Nat.card (Subgroup.center (P ⧸ Z)) := by
        have hdvd : Nat.card (Subgroup.center (P ⧸ Z)) ∣ 2 ^ (m + 2) :=
          hQcard ▸ Subgroup.card_subgroup_dvd_card _
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        have hgt1 : 1 < Nat.card (Subgroup.center (P ⧸ Z)) := Finite.one_lt_card
        rcases k with _ | k
        · omega
        · rw [hk, pow_succ']; exact dvd_mul_right 2 _
      obtain ⟨w₀, hw₀⟩ := exists_prime_orderOf_dvd_card' 2 h2dvdZ
      let abar : P ⧸ Z := w₀.1
      have habar_ord : orderOf abar = 2 := by rw [Subgroup.orderOf_coe]; exact hw₀
      let Bbar : Subgroup (P ⧸ Z) := Subgroup.zpowers abar
      have hBbar_norm : Bbar.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr w₀.2)
      have hBbar_card : Nat.card Bbar = 2 := by rw [Nat.card_zpowers, habar_ord]
      let A : Subgroup P := Bbar.comap π
      have hA_norm : A.Normal := hBbar_norm.comap π
      have hZA : Z ≤ A := by
        intro z hz
        have h1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        rw [Subgroup.mem_comap, h1]
        exact one_mem Bbar
      have hA_card : Nat.card A = 4 := by
        have hAidx : A.index = 2 ^ (m + 1) := by
          rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)]
          have hmul := Bbar.card_mul_index
          rw [hBbar_card, hQcard, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
        have hmul := A.card_mul_index
        rw [hAidx, hcard, show m + 3 = 2 + (m + 1) by omega, pow_add 2 2 (m + 1)] at hmul
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) hmul
      have hA_bin : IsBinaryGroup A :=
        isBinaryGroup_subgroup hbin A (hZA (Subgroup.mem_zpowers _))
      have hA_cyc : IsCyclic A := isCyclic_of_isBinaryGroup_of_natCard_four hA_bin hA_card
      obtain ⟨a₀, ha₀_ord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hA_cyc
      let a : P := a₀.1
      have ha_ord : orderOf a = 4 := by rw [Subgroup.orderOf_coe, ha₀_ord, hA_card]
      have hA_eq : A = Subgroup.zpowers a := by
        refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a₀.2) ?_).symm
        rw [Nat.card_zpowers, ha_ord, hA_card]
      let C : Subgroup P := Subgroup.centralizer ({a} : Set P)
      have hconj_a : ∀ g : P, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ := fun g ↦ by
        obtain ⟨v, hv_lt, hv_eq⟩ := exists_lt_pow_eq_of_mem_zpowers ha_ord (by decide)
          (hA_eq ▸ hA_norm.conj_mem a a₀.2 g)
        have hord4 : orderOf (g * a * g⁻¹) = 4 := by
          rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ha_ord]
        rw [← hv_eq] at hord4
        interval_cases v
        · simp at hord4
        · left; rw [pow_one] at hv_eq; exact hv_eq.symm
        · exfalso
          have hsq : (a ^ 2) ^ 2 = 1 := by
            rw [← pow_mul, show 2 * 2 = 4 from rfl, ← ha_ord, pow_orderOf_eq_one]
          have hdvd := orderOf_dvd_of_pow_eq_one hsq
          rw [hord4] at hdvd
          norm_num at hdvd
        · right
          rw [← hv_eq]
          apply mul_eq_one_iff_eq_inv'.mp
          rw [← pow_succ', show (3 : ℕ) + 1 = 4 from rfl, ← ha_ord, pow_orderOf_eq_one]
      have hex_M : ∃ M : Subgroup P, M.index = 2 ∧ a ∈ M ∧
          ∀ x ∈ M, a * x = x * a := by
        by_cases hCtop : C = ⊤
        · have ha_cent : ∀ x : P, a * x = x * a := fun x ↦ by
            have hxC : x ∈ C := hCtop ▸ Subgroup.mem_top x
            exact Subgroup.mem_centralizer_iff.mp hxC a (Set.mem_singleton a)
          have hPA_card : Nat.card (P ⧸ A) = 2 ^ (m + 1) := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
            rw [hcard, hA_card, show m + 3 = (m + 1) + 2 by omega, pow_add] at hmul
            exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hmul.symm
          obtain ⟨Kbar, hKbar_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := P ⧸ A) 2
            (n := m) (by rw [hPA_card, pow_succ]; exact dvd_mul_right _ _)
          let M : Subgroup P := Kbar.comap (QuotientGroup.mk' A)
          have hMidx : M.index = 2 := by
            rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A)]
            have hmul := Kbar.card_mul_index
            rw [hKbar_card, hPA_card, pow_succ] at hmul
            exact Nat.eq_of_mul_eq_mul_left
              (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) hmul
          have haM : a ∈ M := by
            have h1 : (QuotientGroup.mk' A) a = 1 := (QuotientGroup.eq_one_iff a).mpr a₀.2
            rw [Subgroup.mem_comap, h1]
            exact one_mem Kbar
          exact ⟨M, hMidx, haM, fun x _ ↦ ha_cent x⟩
        · have hex_out : ∃ g : P, g ∉ C := by
            by_contra hall; push Not at hall
            exact hCtop (eq_top_iff.mpr fun g _ ↦ hall g)
          obtain ⟨g₀, hg₀⟩ := hex_out
          have hCidx : C.index = 2 := by
            have hne1 : C.index ≠ 1 := mt Subgroup.index_eq_one.mp hCtop
            have hle2 : C.index ≤ 2 := by
              classical
              rw [Subgroup.index]
              let f : P ⧸ C → Bool := fun q ↦
                if q = QuotientGroup.mk (s := C) 1 then false else true
              have hf_inj : Function.Injective f := by
                intro q₁ q₂ hfeq
                obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
                obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
                dsimp only [f] at hfeq
                by_cases h1 : (QuotientGroup.mk x₁ : P ⧸ C) = QuotientGroup.mk 1 <;>
                  by_cases h2 : (QuotientGroup.mk x₂ : P ⧸ C) = QuotientGroup.mk 1
                · exact h1.trans h2.symm
                · simp [h1, h2] at hfeq
                · simp [h1, h2] at hfeq
                · rw [QuotientGroup.eq] at h1 h2 ⊢
                  rw [mul_one] at h1 h2
                  have hx1 : x₁ * a * x₁⁻¹ = a⁻¹ := (hconj_a x₁).resolve_left fun hc1 ↦
                    h1 <| C.inv_mem (Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
                      rw [Set.mem_singleton_iff] at hz; subst hz
                      exact (mul_inv_eq_iff_eq_mul.mp hc1).symm)
                  have hx2 : x₂ * a * x₂⁻¹ = a⁻¹ := (hconj_a x₂).resolve_left fun hc2 ↦
                    h2 <| C.inv_mem (Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
                      rw [Set.mem_singleton_iff] at hz; subst hz
                      exact (mul_inv_eq_iff_eq_mul.mp hc2).symm)
                  refine Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_
                  rw [Set.mem_singleton_iff] at hz; subst hz
                  have hprod : (x₁⁻¹ * x₂) * a * (x₁⁻¹ * x₂)⁻¹ = a := by
                    have hx1' : x₁⁻¹ * a⁻¹ * x₁ = a := by
                      rw [← hx1]; group
                    calc (x₁⁻¹ * x₂) * a * (x₁⁻¹ * x₂)⁻¹
                        = x₁⁻¹ * (x₂ * a * x₂⁻¹) * x₁ := by group
                      _ = x₁⁻¹ * a⁻¹ * x₁ := by rw [hx2]
                      _ = a := hx1'
                  exact (mul_inv_eq_iff_eq_mul.mp hprod).symm
              simpa using Nat.card_le_card_of_injective f hf_inj
            have h0 : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
            omega
          refine ⟨C, hCidx, Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_,
            fun x hx ↦ Subgroup.mem_centralizer_iff.mp hx a (Set.mem_singleton a)⟩
          rw [Set.mem_singleton_iff] at hz; subst hz; rfl
      obtain ⟨M, hMidx, haM, ha_centM⟩ := hex_M
      have hMcard : Nat.card M = 2 ^ (m + 2) := by
        have hmul := M.card_mul_index
        rw [hMidx, hcard, pow_succ] at hmul
        omega
      have hAM : A ≤ M := by rw [hA_eq, Subgroup.zpowers_le]; exact haM
      have hMbin : IsBinaryGroup M :=
        isBinaryGroup_subgroup hbin M (hAM (hZA (Subgroup.mem_zpowers _)))
      have hMcyc : IsCyclic M := by
        rcases burnside_roquette_aux (m + 2) hMcard hMbin with hcycM | ⟨hm_ge, ⟨eM⟩⟩
        · exact hcycM
        · exfalso
          have hm_pos : 1 ≤ m := by omega
          have h2m : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
          let aM : M := ⟨a, haM⟩
          have haM_cent : aM ∈ Subgroup.center M :=
            Subgroup.mem_center_iff.mpr fun x ↦ Subtype.ext (ha_centM x.1 x.2).symm
          have haM_ord : orderOf aM = 4 := by rw [← Subgroup.orderOf_coe, ha_ord]
          have h4_le : 4 ≤ Nat.card (Subgroup.center M) := by
            have hdvd : 4 ∣ Nat.card (Subgroup.center M) := by
              have hle : Subgroup.zpowers aM ≤ Subgroup.center M := Subgroup.zpowers_le.mpr haM_cent
              have hc := Subgroup.card_dvd_of_le hle
              rwa [Nat.card_zpowers, haM_ord] at hc
            exact Nat.le_of_dvd (Nat.card_pos) hdvd
          have hcent_eq : Nat.card (Subgroup.center M) =
              Nat.card (Subgroup.center (QuaternionGroup (2 ^ m))) := by
            refine Nat.card_congr
              { toFun := fun z ↦ ⟨eM z.1, Subgroup.mem_center_iff.mpr fun y ↦ by
                  obtain ⟨x, rfl⟩ := eM.surjective y
                  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 x]⟩
                invFun := fun w ↦ ⟨eM.symm w.1, Subgroup.mem_center_iff.mpr fun x ↦ by
                  apply eM.injective
                  rw [map_mul, map_mul, eM.apply_symm_apply, Subgroup.mem_center_iff.mp w.2 (eM x)]⟩
                left_inv := fun z ↦ Subtype.ext (eM.symm_apply_apply z.1)
                right_inv := fun w ↦ Subtype.ext (eM.apply_symm_apply w.1) }
          have hqcent := quaternionGroup_natCard_center h2m
          rw [hcent_eq, hqcent] at h4_le
          omega
      exact quaternion_of_cyclic_index_two (by omega : 3 ≤ m + 3) hcard hbin hcyc M hMcyc hMidx

/-- **Burnside–Roquette Lemma**: every finite `2`-group with a unique element of order `2` is
either cyclic or isomorphic to a generalized quaternion group `QuaternionGroup (2 ^ (m - 2))` of
order `2 ^ m` (`m ≥ 3`). -/
theorem isCyclic_or_quaternionGroup_of_isPGroup_two_of_isBinaryGroup {P : Type*} [Group P]
    [Finite P] (hP2 : IsPGroup 2 P) (hbin : IsBinaryGroup P) :
    IsCyclic P ∨ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (m - 2))) := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP2
  rcases burnside_roquette_aux m hm hbin with hcyc | ⟨hm3, heq⟩
  · exact Or.inl hcyc
  · exact Or.inr ⟨m, hm3, heq⟩

end BurnsideRoquette

end PaperLib.AndersonIhrig
