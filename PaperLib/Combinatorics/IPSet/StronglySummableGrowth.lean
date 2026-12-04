module

public import PaperLib.Combinatorics.IPSet.StronglyProductive

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Defs

/-!
# Equivalence of Strongly Summable Existence on `ℤ` and `ℕ+` and Exponential FS-Growth

This module proves two fundamental structural properties of strongly summable ultrafilters on
`ℕ+` and `ℤ` (Hindman--Protasov--Strauss 1998; Hindman--Strauss, Chapter 12):

1. **Existence equivalence between `ℤ` and `ℕ+`**:
   A strongly summable ultrafilter exists on `ℤ` if and only if one exists on `ℕ+`
   (`Ultrafilter.stronglySummableExists_pnat_of_int`,
   `Ultrafilter.stronglySummableExists_int_of_pnat`,
   `Ultrafilter.stronglySummableExists_int_iff_pnat`).
2. **Exponentially growing `FS`-streams**:
   Every strongly summable ultrafilter `U` on `ℕ+` (respectively `ℤ`) concentrates on `FS x`
   and every tail `FS (x.drop m)` inside any `A ∈ U` for a stream `x` whose terms (respectively
   absolute values) grow faster than `k` times the sum of all preceding terms
   (`Ultrafilter.IsStronglySummable.exists_fs_exponential_growth_pnat`,
   `Ultrafilter.IsStronglySummable.exists_fs_exponential_growth_int`).

## Main declarations

- `Ultrafilter.stronglySummableExists_pnat_of_int`
- `Ultrafilter.stronglySummableExists_int_of_pnat`
- `Ultrafilter.stronglySummableExists_int_iff_pnat`
- `Ultrafilter.IsStronglySummable.exists_fs_exponential_growth_pnat`
- `Ultrafilter.IsStronglySummable.exists_fs_exponential_growth_int`
-/

public section

open Filter
open scoped Finset PaperLib.UltrafilterSemigroup

namespace Ultrafilter

section PNatIntTransport

private def toPNat (z : ℤ) : ℕ+ :=
  ⟨max z.toNat 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

private lemma toPNat_coe_nat_eq {z : ℤ} (hz : 0 < z) : (toPNat z : ℕ) = z.toNat :=
  max_eq_left (Int.lt_toNat.mpr hz)

private lemma toPNat_coe_eq {z : ℤ} (hz : 0 < z) : ((toPNat z : ℕ+) : ℤ) = z := by
  rw [toPNat_coe_nat_eq hz]
  exact Int.toNat_of_nonneg hz.le

private lemma toPNat_natCast (n : ℕ+) : toPNat (n : ℤ) = n := by
  have hz : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr n.pos
  apply PNat.coe_inj.mp
  rw [toPNat_coe_nat_eq hz]
  exact Int.toNat_natCast (n : ℕ)

private def pnatToIntHom : ℕ+ →ₙ+ ℤ where
  toFun n := (n : ℤ)
  map_add' a b := by simp only [PNat.add_coe, Nat.cast_add]

private lemma pnatToIntHom_injective : Function.Injective pnatToIntHom :=
  fun _ _ h ↦ PNat.coe_inj.mp (Int.ofNat.inj h)

private lemma fs_get_mem {S : Type*} [AddSemigroup S] (x : Stream' S) (n : ℕ) :
    Hindman.FS x (x.get n) := by
  induction n generalizing x with
  | zero => exact Hindman.FS.head x
  | succ n ih => exact Hindman.FS.of_tail x (x.get (n + 1)) (ih x.tail)

private lemma fs_pair_mem {S : Type*} [AddSemigroup S] (x : Stream' S) {i j : ℕ} (hij : i < j) :
    Hindman.FS x (x.get i + x.get j) := by
  induction i generalizing x j with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact Hindman.FS.cons x (x.tail.get k) (fs_get_mem x.tail k)
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact Hindman.FS.of_tail x _ (ih x.tail (by omega))

private lemma isStronglySummable_map_toPNat {V : Ultrafilter ℤ} (hV : V.IsStronglySummable)
    (hpos : Set.Ici (1 : ℤ) ∈ V) : (V.map toPNat).IsStronglySummable := by
  rw [isStronglySummable_iff]
  intro A hA
  let B : Set ℤ := (toPNat ⁻¹' A) ∩ Set.Ici (1 : ℤ)
  have hB : B ∈ V := Filter.inter_mem (Ultrafilter.mem_map.mp hA) hpos
  obtain ⟨y, hy_inj, hy_sub, hy_mem⟩ := (isStronglySummable_iff.mp hV) B hB
  let x : Stream' ℕ+ := y.map toPNat
  have hy_pos : ∀ t : ℕ, 0 < y.get t := fun t ↦ by
    have ht : y.get t ∈ B := hy_sub _ (fs_get_mem y t)
    exact lt_of_lt_of_le zero_lt_one ht.2
  refine ⟨x, ?_, ?_, ?_⟩
  · intro m n hmn
    have hm : ((x.get m : ℕ+) : ℤ) = y.get m := toPNat_coe_eq (hy_pos m)
    have hn : ((x.get n : ℕ+) : ℤ) = y.get n := toPNat_coe_eq (hy_pos n)
    apply hy_inj
    dsimp only at hmn ⊢
    rw [← hm, ← hn, hmn]
  · intro s hs
    obtain ⟨H, hH_ne, hH_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    have hs_int : (s : ℤ) = ∑ t ∈ H, y.get t := by
      calc (s : ℤ) = ((s : ℕ) : ℤ) := rfl
        _ = ((∑ t ∈ H, (x.get t : ℕ) : ℕ) : ℤ) := by rw [hH_sum]
        _ = ∑ t ∈ H, ((x.get t : ℕ) : ℤ) := by rw [Nat.cast_sum]
        _ = ∑ t ∈ H, y.get t := by
          refine Finset.sum_congr rfl fun t _ ↦ toPNat_coe_eq (hy_pos t)
    have hys : Hindman.FS y (s : ℤ) :=
      Hindman.fs_iff_exists_finsetSum.mpr ⟨H, hH_ne, hs_int.symm⟩
    have hsB : (s : ℤ) ∈ B := hy_sub (s : ℤ) hys
    have hmem : toPNat (s : ℤ) ∈ A := hsB.1
    rwa [toPNat_natCast] at hmem
  · have hsub : {z : ℤ | Hindman.FS y z} ⊆ toPNat ⁻¹' {s : ℕ+ | Hindman.FS x s} := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (hy_sub z hz).2
      obtain ⟨H, hH_ne, hH_sum⟩ := Hindman.fs_iff_exists_finsetSum.mp hz
      have hsum_nat : ∑ t ∈ H, (x.get t : ℕ) = (toPNat z : ℕ) := by
        apply Int.ofNat.inj
        calc ((∑ t ∈ H, (x.get t : ℕ) : ℕ) : ℤ)
            = ∑ t ∈ H, ((x.get t : ℕ) : ℤ) := Nat.cast_sum _ _
          _ = ∑ t ∈ H, y.get t := Finset.sum_congr rfl fun t _ ↦ toPNat_coe_eq (hy_pos t)
          _ = z := hH_sum
          _ = ((toPNat z : ℕ) : ℤ) := (toPNat_coe_eq hz_pos).symm
      exact Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hsum_nat⟩
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hy_mem hsub)

private lemma ici_one_mem_map_neg {U : Ultrafilter ℤ} (hneg : Set.Iic (-1 : ℤ) ∈ U) :
    Set.Ici (1 : ℤ) ∈ U.map (- ·) := by
  rw [Ultrafilter.mem_map]
  refine Filter.mem_of_superset hneg fun z hz ↦ ?_
  change (1 : ℤ) ≤ -z
  have hz' : z ≤ -1 := hz
  omega

/-- If a strongly summable ultrafilter exists on `ℤ`, then one exists on `ℕ+`. -/
theorem stronglySummableExists_pnat_of_int :
    StronglySummableExists ℤ → StronglySummableExists ℕ+ := by
  rw [stronglySummableExists_iff, stronglySummableExists_iff]
  rintro ⟨U, hU⟩
  rcases hU.ici_one_or_iic_neg_one_mem with hpos | hneg
  · exact ⟨U.map toPNat, isStronglySummable_map_toPNat hU hpos⟩
  · exact ⟨(U.map (- ·)).map toPNat,
      isStronglySummable_map_toPNat hU.map_neg (ici_one_mem_map_neg hneg)⟩

/-- If a strongly summable ultrafilter exists on `ℕ+`, then one exists on `ℤ`. -/
theorem stronglySummableExists_int_of_pnat :
    StronglySummableExists ℕ+ → StronglySummableExists ℤ := by
  rw [stronglySummableExists_iff, stronglySummableExists_iff]
  rintro ⟨U, hU⟩
  exact ⟨U.map pnatToIntHom, hU.map_of_injective pnatToIntHom pnatToIntHom_injective⟩

/-- A strongly summable ultrafilter exists on `ℤ` if and only if one exists on `ℕ+`. -/
theorem stronglySummableExists_int_iff_pnat :
    StronglySummableExists ℤ ↔ StronglySummableExists ℕ+ :=
  ⟨stronglySummableExists_pnat_of_int, stronglySummableExists_int_of_pnat⟩

end PNatIntTransport

section ExponentialGrowth

private lemma twoVal_factorization_eq {n : ℕ} (hn : 0 < n) :
    n = 2 ^ (n.factorization 2) * (n / 2 ^ (n.factorization 2)) ∧
      ¬ 2 ∣ (n / 2 ^ (n.factorization 2)) := by
  have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
  refine ⟨(Nat.mul_div_cancel' hdvd).symm, ?_⟩
  exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne'

private lemma factorization_two_mul_pow {v q : ℕ} (hq : 0 < q) (hndvd : ¬ 2 ∣ q) :
    (2 ^ v * q).factorization 2 = v := by
  have hpow : (2 ^ v).factorization 2 = v := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hq0 : q.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [Nat.factorization_mul (pow_ne_zero v two_ne_zero) hq.ne', Finsupp.coe_add, Pi.add_apply,
    hpow, hq0, add_zero]

private lemma twoVal_add_ne_of_same_color {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : a.factorization 2 = b.factorization 2)
    (hmod : (a / 2 ^ (a.factorization 2)) % 4 = (b / 2 ^ (b.factorization 2)) % 4) :
    (a + b).factorization 2 % 2 ≠ a.factorization 2 % 2 := by
  set v := a.factorization 2
  set p := a / 2 ^ v
  set q := b / 2 ^ v
  obtain ⟨ha_eq, hpa⟩ := twoVal_factorization_eq ha
  obtain ⟨hb_eq, hqb⟩ := twoVal_factorization_eq hb
  rw [← hv] at hb_eq hqb hmod
  change a = 2 ^ v * p at ha_eq
  change b = 2 ^ v * q at hb_eq
  change p % 4 = q % 4 at hmod
  have hp_mod2 : p % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦ hpa (Nat.dvd_of_mod_eq_zero h0)
  have hsum_mod4 : (p + q) % 4 = 2 := by omega
  have h2dvd : 2 ∣ p + q := by omega
  set m := (p + q) / 2
  have hm_eq : p + q = 2 * m := (Nat.mul_div_cancel' h2dvd).symm
  have hm_pos : 0 < m := by omega
  have hm_ndvd : ¬ 2 ∣ m := by
    intro hm2
    have h4 : 4 ∣ 2 * m := mul_dvd_mul_left 2 hm2
    rw [← hm_eq, Nat.dvd_iff_mod_eq_zero] at h4
    omega
  have hab_eq : a + b = 2 ^ (v + 1) * m := by
    calc
      a + b = 2 ^ v * p + 2 ^ v * q := by rw [ha_eq, hb_eq]
      _ = 2 ^ v * (p + q) := by ring
      _ = 2 ^ v * (2 * m) := by rw [hm_eq]
      _ = 2 ^ (v + 1) * m := by rw [pow_succ]; ring
  have hfac : (a + b).factorization 2 = v + 1 := by
    rw [hab_eq]
    exact factorization_two_mul_pow hm_pos hm_ndvd
  rw [hfac]
  omega

private lemma twoVal_add_eq_min {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a.factorization 2 ≠ b.factorization 2) :
    (a + b).factorization 2 = min (a.factorization 2) (b.factorization 2) := by
  suffices h : ∀ x y : ℕ, 0 < x → 0 < y → x.factorization 2 < y.factorization 2 →
      (x + y).factorization 2 = x.factorization 2 by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le]; exact h a b ha hb hlt
    · rw [min_eq_right hlt.le, add_comm]; exact h b a hb ha hlt
  intro x y hx hy hxy
  set vx := x.factorization 2
  set vy := y.factorization 2
  obtain ⟨hx_eq, hx_ndvd⟩ := twoVal_factorization_eq hx
  obtain ⟨hy_eq, _⟩ := twoVal_factorization_eq hy
  set px := x / 2 ^ vx
  set py := y / 2 ^ vy
  have hpow : 2 ^ vy = 2 ^ vx * 2 ^ (vy - vx) := by
    rw [← pow_add, Nat.add_sub_of_le hxy.le]
  have heven : 2 ∣ 2 ^ (vy - vx) * py := by
    have h2 : 2 ∣ 2 ^ (vy - vx) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2 py
  have hsum_eq : x + y = 2 ^ vx * (px + 2 ^ (vy - vx) * py) := by
    calc
      x + y = 2 ^ vx * px + 2 ^ vy * py := by rw [hx_eq, hy_eq]
      _ = 2 ^ vx * px + 2 ^ vx * (2 ^ (vy - vx) * py) := by rw [hpow]; ring
      _ = 2 ^ vx * (px + 2 ^ (vy - vx) * py) := by ring
  have hq_pos : 0 < px + 2 ^ (vy - vx) * py := by
    have hpx : 0 < px := Nat.div_pos (Nat.le_of_dvd hx (Nat.ordProj_dvd x 2)) (by positivity)
    omega
  have hq_ndvd : ¬ 2 ∣ (px + 2 ^ (vy - vx) * py) := by
    intro hd
    exact hx_ndvd ((Nat.dvd_add_left heven).mp hd)
  rw [hsum_eq]
  exact factorization_two_mul_pow hq_pos hq_ndvd

private def growthColor (b : ℕ) (hb : 0 < b) (n : ℕ+) : Fin b × Fin 2 × Fin 4 :=
  (⟨Nat.log 2 (n : ℕ) % b, Nat.mod_lt _ hb⟩,
    ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨((n : ℕ) / 2 ^ ((n : ℕ).factorization 2)) % 4, Nat.mod_lt _ (by decide)⟩)

private lemma finset_sum_twoVal_eq_inf' {y : Stream' ℕ+}
    (hinj : Function.Injective (fun t : ℕ ↦ (y.get t : ℕ).factorization 2)) :
    ∀ {F : Finset ℕ} (hF : F.Nonempty),
      (∑ t ∈ F, (y.get t : ℕ)).factorization 2 =
        F.inf' hF (fun t ↦ (y.get t : ℕ).factorization 2) := by
  intro F hF
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · rw [Finset.sum_insert ha, Finset.inf'_insert hs_ne]
      have ih_s := ih hs_ne
      obtain ⟨t₀, ht₀, ht₀_eq⟩ :=
        Finset.exists_mem_eq_inf' hs_ne (fun t ↦ (y.get t : ℕ).factorization 2)
      have hat₀ : a ≠ t₀ := fun h ↦ ha (h ▸ ht₀)
      have hne : (y.get a : ℕ).factorization 2 ≠
          (∑ t ∈ s, (y.get t : ℕ)).factorization 2 := by
        rw [ih_s, ht₀_eq]
        exact fun h ↦ hat₀ (hinj h)
      have hs_pos : 0 < ∑ t ∈ s, (y.get t : ℕ) :=
        Finset.sum_pos (fun t _ ↦ (y.get t).pos) hs_ne
      rw [twoVal_add_eq_min (y.get a).pos hs_pos hne, ih_s]

private lemma log_two_add_eq_succ_of_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlog : Nat.log 2 a = Nat.log 2 b) : Nat.log 2 (a + b) = Nat.log 2 a + 1 := by
  set e := Nat.log 2 a
  have ha_lo : 2 ^ e ≤ a := Nat.pow_log_le_self 2 ha.ne'
  have hb_lo : 2 ^ e ≤ b := hlog ▸ Nat.pow_log_le_self 2 hb.ne'
  have ha_hi : a < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hb_hi : b < 2 ^ (e + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hsum_lo : 2 ^ (e + 1) ≤ a + b := by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add ha_lo hb_lo
  have hsum_hi : a + b < 2 ^ (e + 2) := by
    rw [pow_succ, mul_two]
    exact Nat.add_lt_add ha_hi hb_hi
  have hlo : e + 1 ≤ Nat.log 2 (a + b) := by
    calc e + 1 = Nat.log 2 (2 ^ (e + 1)) := (Nat.log_pow (by decide : 1 < 2) (e + 1)).symm
      _ ≤ Nat.log 2 (a + b) := Nat.log_mono_right hsum_lo
  have hhi : Nat.log 2 (a + b) < e + 2 := by
    by_contra hge
    push Not at hge
    have hpow : 2 ^ (e + 2) ≤ 2 ^ Nat.log 2 (a + b) := Nat.pow_le_pow_right (by decide) hge
    have hle : 2 ^ Nat.log 2 (a + b) ≤ a + b := Nat.pow_log_le_self 2 (by omega)
    exact absurd (lt_of_le_of_lt (hpow.trans hle) hsum_hi) (lt_irrefl _)
  omega

private lemma add_mod_ne_of_three_le {e b : ℕ} (hb : 3 ≤ b) : (e + 1) % b ≠ e % b := by
  intro heq
  have h1 : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
  have hlt : e % b < b := Nat.mod_lt e (by omega)
  rw [Nat.add_mod, h1] at heq
  by_cases hwrap : e % b + 1 < b
  · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
  · have htop : e % b + 1 = b := by omega
    rw [htop, Nat.mod_self] at heq
    omega

private lemma add_le_of_lt_of_mod_eq {u v b : ℕ} (hb : 0 < b) (huv : u < v)
    (hmod : u % b = v % b) : u + b ≤ v := by
  have hdiv_u := Nat.div_add_mod u b
  have hdiv_v := Nat.div_add_mod v b
  have hmul : b * (u / b) < b * (v / b) := by omega
  have hq : u / b + 1 ≤ v / b := (Nat.mul_lt_mul_left hb).mp hmul
  have hmul_le : b * (u / b + 1) ≤ b * (v / b) := Nat.mul_le_mul_left b hq
  rw [mul_add, mul_one] at hmul_le
  omega

private lemma sum_range_pow_two_succ_lt (M : ℕ) :
    ∑ j ∈ Finset.range M, 2 ^ (j + 1) < 2 ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (M + 1)]
    omega

/-- Every strongly summable ultrafilter `U` on `ℕ+` concentrates on `FS x` and every tail
`FS (x.drop m)` inside any `A ∈ U` for a strictly increasing stream `x` satisfying arbitrary
multiplicative exponential growth. -/
theorem IsStronglySummable.exists_fs_exponential_growth_pnat
    {U : Ultrafilter ℕ+} (hU : U.IsStronglySummable) (k : ℕ) {A : Set ℕ+} (hA : A ∈ U) :
    ∃ x : Stream' ℕ+,
      StrictMono (fun n : ℕ ↦ x.get n) ∧
      (∀ s : ℕ+, Hindman.FS x s → s ∈ A) ∧
      (∀ m : ℕ, {s : ℕ+ | Hindman.FS (x.drop m) s} ∈ U) ∧
      ∀ n : ℕ, k * ∑ i ∈ Finset.range (n + 1), (x.get i : ℕ) < (x.get (n + 1) : ℕ) := by
  classical
  let b : ℕ := Nat.log 2 (k + 1) + 3
  have hb3 : 3 ≤ b := Nat.le_add_left 3 _
  have hb_pos : 0 < b := by omega
  have hcov_col : (⋃ i ∈ (Finset.univ : Finset (Fin b × Fin 2 × Fin 4)),
      {s : ℕ+ | growthColor b hb_pos s = i}) ∈ U :=
    Filter.mem_of_superset Filter.univ_mem fun s _ ↦
      Set.mem_iUnion₂.mpr ⟨growthColor b hb_pos s, Finset.mem_univ _, rfl⟩
  obtain ⟨col, _, hcol⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hcov_col
  obtain ⟨y, hy_inj, hy_sub, hy_mem⟩ :=
    (isStronglySummable_iff.mp hU) (A ∩ {s : ℕ+ | growthColor b hb_pos s = col})
      (Filter.inter_mem hA hcol)
  have hcol_y : ∀ s : ℕ+, Hindman.FS y s → growthColor b hb_pos s = col :=
    fun s hs ↦ (hy_sub s hs).2
  have hinj_val : Function.Injective (fun t : ℕ ↦ (y.get t : ℕ).factorization 2) := by
    intro i j hij
    by_contra hne
    suffices hlt_impl : ∀ a c : ℕ, a < c →
        (y.get a : ℕ).factorization 2 = (y.get c : ℕ).factorization 2 → False by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_impl i j hlt hij
      · exact hlt_impl j i hlt hij.symm
    intro a c hac hac_val
    have hca : growthColor b hb_pos (y.get a) = col := hcol_y _ (fs_get_mem y a)
    have hcb : growthColor b hb_pos (y.get c) = col := hcol_y _ (fs_get_mem y c)
    have hcac : growthColor b hb_pos (y.get a + y.get c) = col := hcol_y _ (fs_pair_mem y hac)
    have hmod : ((y.get a : ℕ) / 2 ^ ((y.get a : ℕ).factorization 2)) % 4 =
        ((y.get c : ℕ) / 2 ^ ((y.get c : ℕ).factorization 2)) % 4 := by
      have h1 := congrArg (fun p : Fin b × Fin 2 × Fin 4 ↦ p.2.2) (hca.trans hcb.symm)
      simpa [growthColor, Fin.ext_iff] using h1
    have hne_mod : ((y.get a + y.get c : ℕ+) : ℕ).factorization 2 % 2 ≠
        (y.get a : ℕ).factorization 2 % 2 := by
      rw [PNat.add_coe]
      exact twoVal_add_ne_of_same_color (y.get a).pos (y.get c).pos hac_val hmod
    have heq_mod : ((y.get a + y.get c : ℕ+) : ℕ).factorization 2 % 2 =
        (y.get a : ℕ).factorization 2 % 2 := by
      have h2 := congrArg (fun p : Fin b × Fin 2 × Fin 4 ↦ p.2.1) (hcac.trans hca.symm)
      simpa [growthColor, Fin.ext_iff] using h2
    exact hne_mod heq_mod
  have hy_drop_mem : ∀ M : ℕ, {s : ℕ+ | Hindman.FS (y.drop M) s} ∈ U := by
    intro M
    let K : ℕ := 1 + (Finset.range M).sup (fun i ↦ (y.get i : ℕ).factorization 2)
    let modK : ℕ+ := ⟨2 ^ K, pow_pos (by decide) K⟩
    let f : ℕ+ →ₙ+ ZMod modK :=
      { toFun := fun n ↦ ((n : ℕ) : ZMod modK)
        map_add' := fun u v ↦ by
          rw [PNat.add_coe, Nat.cast_add] }
    have hker : {s : ℕ+ | f s = 0} ∈ U := hU.ker_mem_of_finite f
    refine Filter.mem_of_superset (Filter.inter_mem hy_mem hker) fun s ⟨hs_fs, hs_ker⟩ ↦ ?_
    have hdvd : 2 ^ K ∣ (s : ℕ) := (ZMod.natCast_eq_zero_iff (s : ℕ) modK).mp hs_ker
    have hK_le : K ≤ (s : ℕ).factorization 2 := by
      have hk_pow : K ≤ (2 ^ K).factorization 2 := by
        rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      exact hk_pow.trans ((Nat.factorization_le_iff_dvd (pow_ne_zero K two_ne_zero)
        (PNat.ne_zero s)).mpr hdvd 2)
    obtain ⟨F, hF_ne, hF_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs_fs
    have hval_s : (s : ℕ).factorization 2 =
        F.inf' hF_ne (fun t ↦ (y.get t : ℕ).factorization 2) := by
      rw [← hF_sum]
      exact finset_sum_twoVal_eq_inf' hinj_val hF_ne
    have hge_M : ∀ t ∈ F, M ≤ t := by
      intro t ht
      by_contra ht_lt
      push Not at ht_lt
      have hle_sup : (y.get t : ℕ).factorization 2 ≤
          (Finset.range M).sup (fun i ↦ (y.get i : ℕ).factorization 2) :=
        Finset.le_sup (f := fun i ↦ (y.get i : ℕ).factorization 2) (Finset.mem_range.mpr ht_lt)
      have hinf_le : F.inf' hF_ne (fun u ↦ (y.get u : ℕ).factorization 2) ≤
          (y.get t : ℕ).factorization 2 :=
        Finset.inf'_le (fun u ↦ (y.get u : ℕ).factorization 2) ht
      omega
    let F' : Finset ℕ := F.image (fun t ↦ t - M)
    have hF'_ne : F'.Nonempty := hF_ne.image _
    refine Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨F', hF'_ne, ?_⟩
    rw [Finset.sum_image (fun u hu v hv huv ↦ by
      have hu' := hge_M u hu
      have hv' := hge_M v hv
      omega)]
    rw [← hF_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Stream'.get_drop, Nat.add_sub_of_le (hge_M t ht)]
  have hinj_log : Function.Injective (fun t : ℕ ↦ Nat.log 2 (y.get t : ℕ)) := by
    intro i j hij
    by_contra hne
    suffices hlt_impl : ∀ a c : ℕ, a < c →
        Nat.log 2 (y.get a : ℕ) = Nat.log 2 (y.get c : ℕ) → False by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_impl i j hlt hij
      · exact hlt_impl j i hlt hij.symm
    intro a c hac hac_log
    have hca : growthColor b hb_pos (y.get a) = col := hcol_y _ (fs_get_mem y a)
    have hcac : growthColor b hb_pos (y.get a + y.get c) = col := hcol_y _ (fs_pair_mem y hac)
    have hmod_eq : Nat.log 2 ((y.get a + y.get c : ℕ+) : ℕ) % b =
        Nat.log 2 (y.get a : ℕ) % b := by
      have h1 := congrArg (fun p : Fin b × Fin 2 × Fin 4 ↦ p.1) (hcac.trans hca.symm)
      simpa [growthColor, Fin.ext_iff] using h1
    rw [PNat.add_coe, log_two_add_eq_succ_of_eq (y.get a).pos (y.get c).pos hac_log] at hmod_eq
    exact add_mod_ne_of_three_le hb3 hmod_eq
  let f : ℕ → ℕ := fun t ↦ (y.get t : ℕ)
  have hf_inj : Function.Injective f := fun i j hij ↦ hy_inj (PNat.coe_inj.mp hij)
  let R : Set ℕ := Set.range f
  have hR_inf : R.Infinite := Set.infinite_range_of_injective hf_inj
  have hR_pred_inf : (Set.ofPred (· ∈ R)).Infinite := hR_inf
  have hseq_mem : ∀ n : ℕ, Nat.nth (· ∈ R) n ∈ R :=
    fun n ↦ Nat.nth_mem_of_infinite hR_pred_inf n
  have hseq_pos : ∀ n : ℕ, 0 < Nat.nth (· ∈ R) n := fun n ↦ by
    obtain ⟨t, ht⟩ := hseq_mem n
    rw [← ht]
    exact (y.get t).pos
  let x : Stream' ℕ+ := fun n ↦ ⟨Nat.nth (· ∈ R) n, hseq_pos n⟩
  have hx_coe : ∀ n : ℕ, (x.get n : ℕ) = Nat.nth (· ∈ R) n := fun _ ↦ rfl
  have hx_mono : StrictMono (fun n : ℕ ↦ x.get n) := by
    intro m n hmn
    change (x.get m : ℕ) < (x.get n : ℕ)
    rw [hx_coe, hx_coe]
    exact Nat.nth_strictMono hR_pred_inf hmn
  have h_ex_t : ∀ n : ℕ, ∃ t : ℕ, f t = Nat.nth (· ∈ R) n := fun n ↦ hseq_mem n
  let σ : ℕ ≃ ℕ :=
    { toFun := fun n ↦ Classical.choose (h_ex_t n)
      invFun := fun t ↦ Nat.count (· ∈ R) (f t)
      left_inv := fun n ↦ by
        dsimp only
        rw [Classical.choose_spec (h_ex_t n)]
        exact Nat.count_nth_of_infinite hR_pred_inf n
      right_inv := fun t ↦ by
        apply hf_inj
        dsimp only
        rw [Classical.choose_spec (h_ex_t _)]
        exact Nat.nth_count (Set.mem_range_self t) }
  have hx_eq_y : ∀ n : ℕ, x.get n = y.get (σ n) := fun n ↦ by
    apply PNat.coe_inj.mp
    rw [hx_coe]
    exact (Classical.choose_spec (h_ex_t n)).symm
  have hx_fs_sub : ∀ s : ℕ+, Hindman.FS x s → Hindman.FS y s := by
    intro s hs
    obtain ⟨H, hH_ne, hH_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    refine Hindman.fs_pnat_iff_exists_finsetSum.mpr
      ⟨H.map σ.toEmbedding, hH_ne.map, ?_⟩
    rw [Finset.sum_map, ← hH_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact congrArg (fun p : ℕ+ ↦ (p : ℕ)) (hx_eq_y n).symm
  refine ⟨x, hx_mono, fun s hs ↦ (hy_sub s (hx_fs_sub s hs)).1, fun m ↦ ?_, fun n ↦ ?_⟩
  · let M : ℕ := (Finset.range m).sup (fun n ↦ σ n + 1)
    refine Filter.mem_of_superset (hy_drop_mem M) fun s hs ↦ ?_
    obtain ⟨H, hH_ne, hH_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    have hm_le : ∀ j : ℕ, M ≤ j → m ≤ σ.symm j := by
      intro j hj
      by_contra hlt
      push Not at hlt
      have hle_M : σ (σ.symm j) + 1 ≤ M :=
        Finset.le_sup (f := fun n ↦ σ n + 1) (Finset.mem_range.mpr hlt)
      rw [σ.apply_symm_apply] at hle_M
      omega
    let u : ℕ → ℕ := fun t ↦ σ.symm (M + t) - m
    have hu_inj : ∀ a ∈ H, ∀ c ∈ H, u a = u c → a = c := by
      intro a _ c _ hac
      have ha' : m ≤ σ.symm (M + a) := hm_le (M + a) (Nat.le_add_right M a)
      have hc' : m ≤ σ.symm (M + c) := hm_le (M + c) (Nat.le_add_right M c)
      have hsymm : σ.symm (M + a) = σ.symm (M + c) := by
        dsimp only [u] at hac
        omega
      have hadd : M + a = M + c := σ.symm.injective hsymm
      omega
    refine Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H.image u, hH_ne.image u, ?_⟩
    rw [Finset.sum_image hu_inj, ← hH_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Stream'.get_drop, Stream'.get_drop]
    have hmt : m ≤ σ.symm (M + t) := hm_le (M + t) (Nat.le_add_right M t)
    have hadd : m + u t = σ.symm (M + t) := by dsimp only [u]; omega
    rw [hadd, hx_eq_y, σ.apply_symm_apply]
  · let e : ℕ → ℕ := fun i ↦ Nat.log 2 (x.get i : ℕ)
    have he_inj : Function.Injective e := fun i j hij ↦ by
      apply σ.injective
      apply hinj_log
      change Nat.log 2 (y.get (σ i) : ℕ) = Nat.log 2 (y.get (σ j) : ℕ)
      rw [← hx_eq_y i, ← hx_eq_y j]
      exact hij
    have he_mono : StrictMono e := by
      intro i j hij
      have hle : e i ≤ e j := Nat.log_mono_right (hx_mono hij).le
      exact lt_of_le_of_ne hle fun heq ↦ hij.ne (he_inj heq)
    have he_mod : e n % b = e (n + 1) % b := by
      have hcn : growthColor b hb_pos (x.get n) = col :=
        hcol_y _ (hx_fs_sub _ (fs_get_mem x n))
      have hcn1 : growthColor b hb_pos (x.get (n + 1)) = col :=
        hcol_y _ (hx_fs_sub _ (fs_get_mem x (n + 1)))
      have h1 := congrArg (fun p : Fin b × Fin 2 × Fin 4 ↦ p.1) (hcn.trans hcn1.symm)
      simpa [growthColor, Fin.ext_iff] using h1
    have he_step : e n + b ≤ e (n + 1) :=
      add_le_of_lt_of_mod_eq hb_pos (he_mono (Nat.lt_succ_self n)) he_mod
    have hS_lt_pow : ∑ i ∈ Finset.range (n + 1), (x.get i : ℕ) <
        ∑ i ∈ Finset.range (n + 1), 2 ^ (e i + 1) :=
      Finset.sum_lt_sum
        (fun i _ ↦ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x.get i : ℕ)).le)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x.get 0 : ℕ)⟩
    have hpow_le_range : ∑ i ∈ Finset.range (n + 1), 2 ^ (e i + 1) ≤
        ∑ j ∈ Finset.range (e n + 1), 2 ^ (j + 1) := by
      have himg : ∑ i ∈ Finset.range (n + 1), 2 ^ (e i + 1) =
          ∑ j ∈ (Finset.range (n + 1)).image e, 2 ^ (j + 1) :=
        (Finset.sum_image (f := fun j ↦ 2 ^ (j + 1)) (fun a _ c _ hac ↦ he_inj hac)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset ?_
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hi ⊢
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      exact Nat.lt_succ_of_le (he_mono.monotone hi_le)
    have hS_lt : ∑ i ∈ Finset.range (n + 1), (x.get i : ℕ) < 2 ^ (e n + 2) :=
      lt_of_lt_of_le hS_lt_pow (le_trans hpow_le_range
        (Nat.le_of_lt (sum_range_pow_two_succ_lt (e n + 1))))
    have hk_le : k ≤ 2 ^ (b - 2) := by
      have hk1 : k + 1 < 2 ^ (Nat.log 2 (k + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
      have hb2 : b - 2 = Nat.log 2 (k + 1) + 1 := by dsimp only [b]; omega
      rw [hb2]
      omega
    by_cases hk : k = 0
    · rw [hk, zero_mul]
      exact (x.get (n + 1)).pos
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      calc k * ∑ i ∈ Finset.range (n + 1), (x.get i : ℕ)
          < k * 2 ^ (e n + 2) := Nat.mul_lt_mul_of_pos_left hS_lt hk_pos
        _ ≤ 2 ^ (b - 2) * 2 ^ (e n + 2) := Nat.mul_le_mul_right _ hk_le
        _ = 2 ^ (b - 2 + (e n + 2)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (e (n + 1)) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          omega
        _ ≤ (x.get (n + 1) : ℕ) := Nat.pow_log_le_self 2 (PNat.ne_zero (x.get (n + 1)))

private lemma exists_fs_exponential_growth_int_of_pos
    {U : Ultrafilter ℤ} (hU : U.IsStronglySummable) (hpos : Set.Ici (1 : ℤ) ∈ U)
    (k : ℕ) {A : Set ℤ} (hA : A ∈ U) :
    ∃ x : Stream' ℤ,
      Function.Injective (fun n : ℕ ↦ x.get n) ∧
      StrictMono (fun n : ℕ ↦ (x.get n).natAbs) ∧
      (∀ s : ℤ, Hindman.FS x s → s ∈ A) ∧
      (∀ m : ℕ, {s : ℤ | Hindman.FS (x.drop m) s} ∈ U) ∧
      ∀ n : ℕ, k * ∑ i ∈ Finset.range (n + 1), (x.get i).natAbs < (x.get (n + 1)).natAbs := by
  let W : Ultrafilter ℕ+ := U.map toPNat
  have hW : W.IsStronglySummable := isStronglySummable_map_toPNat hU hpos
  let A' : Set ℕ+ := {n : ℕ+ | (n : ℤ) ∈ A}
  have hA' : A' ∈ W := by
    rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem hA hpos) fun z ⟨hzA, hz1⟩ ↦ ?_
    change (toPNat z : ℤ) ∈ A
    rwa [toPNat_coe_eq (lt_of_lt_of_le zero_lt_one hz1)]
  obtain ⟨xp, hxp_mono, hxp_sub, hxp_drop, hxp_growth⟩ :=
    hW.exists_fs_exponential_growth_pnat k hA'
  let x : Stream' ℤ := xp.map pnatToIntHom
  have hx_natAbs : ∀ n : ℕ, (x.get n).natAbs = (xp.get n : ℕ) := fun n ↦ by
    change ((xp.get n : ℤ)).natAbs = (xp.get n : ℕ)
    exact Int.natAbs_natCast (xp.get n : ℕ)
  refine ⟨x, pnatToIntHom_injective.comp hxp_mono.injective, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [hx_natAbs m, hx_natAbs n]
    exact hxp_mono hmn
  · intro s hs
    obtain ⟨H, hH_ne, hH_sum⟩ := Hindman.fs_iff_exists_finsetSum.mp hs
    have hsum_pos : 0 < ∑ t ∈ H, (xp.get t : ℕ) :=
      Finset.sum_pos (fun t _ ↦ (xp.get t).pos) hH_ne
    let sp : ℕ+ := ⟨∑ t ∈ H, (xp.get t : ℕ), hsum_pos⟩
    have hsp_fs : Hindman.FS xp sp :=
      Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩
    have hs_eq : (sp : ℤ) = s := by
      change ((∑ t ∈ H, (xp.get t : ℕ) : ℕ) : ℤ) = s
      rw [Nat.cast_sum, ← hH_sum]
      rfl
    rw [← hs_eq]
    exact hxp_sub sp hsp_fs
  · intro m
    have hm_mem : toPNat ⁻¹' {sp : ℕ+ | Hindman.FS (xp.drop m) sp} ∈ U :=
      Ultrafilter.mem_map.mp (hxp_drop m)
    refine Filter.mem_of_superset (Filter.inter_mem hm_mem hpos) fun s ⟨hs_fs, hs1⟩ ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hmap : Hindman.FS ((xp.drop m).map pnatToIntHom) (pnatToIntHom (toPNat s)) :=
      Hindman.FS.map pnatToIntHom hs_fs
    have hs_eq : pnatToIntHom (toPNat s) = s := toPNat_coe_eq hs_pos
    rw [hs_eq] at hmap
    exact hmap
  · intro n
    simpa only [hx_natAbs] using hxp_growth n

/-- Every strongly summable ultrafilter `U` on `ℤ` concentrates on `FS x` and every tail
`FS (x.drop m)` inside any `A ∈ U` for an injective stream `x` whose absolute values are strictly
increasing and satisfy arbitrary multiplicative exponential growth. -/
theorem IsStronglySummable.exists_fs_exponential_growth_int
    {U : Ultrafilter ℤ} (hU : U.IsStronglySummable) (k : ℕ) {A : Set ℤ} (hA : A ∈ U) :
    ∃ x : Stream' ℤ,
      Function.Injective (fun n : ℕ ↦ x.get n) ∧
      StrictMono (fun n : ℕ ↦ (x.get n).natAbs) ∧
      (∀ s : ℤ, Hindman.FS x s → s ∈ A) ∧
      (∀ m : ℕ, {s : ℤ | Hindman.FS (x.drop m) s} ∈ U) ∧
      ∀ n : ℕ, k * ∑ i ∈ Finset.range (n + 1), (x.get i).natAbs < (x.get (n + 1)).natAbs := by
  rcases hU.ici_one_or_iic_neg_one_mem with hpos | hneg
  · exact exists_fs_exponential_growth_int_of_pos hU hpos k hA
  · let V : Ultrafilter ℤ := U.map (- ·)
    have hV_pos : Set.Ici (1 : ℤ) ∈ V := ici_one_mem_map_neg hneg
    let B : Set ℤ := (- ·) ⁻¹' A
    have hB : B ∈ V := by
      rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset hA fun z hz ↦ by simpa [B] using hz
    obtain ⟨y, hy_inj, hy_mono, hy_sub, hy_drop, hy_growth⟩ :=
      exists_fs_exponential_growth_int_of_pos hU.map_neg hV_pos k hB
    let negHom : ℤ →ₙ+ ℤ :=
      { toFun := (- ·)
        map_add' := fun a b ↦ neg_add a b }
    let x : Stream' ℤ := y.map negHom
    have hx_natAbs : ∀ n : ℕ, (x.get n).natAbs = (y.get n).natAbs := fun n ↦ by
      change (-y.get n).natAbs = (y.get n).natAbs
      exact Int.natAbs_neg (y.get n)
    refine ⟨x, neg_injective.comp hy_inj, ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      dsimp only
      rw [hx_natAbs m, hx_natAbs n]
      exact hy_mono hmn
    · intro s hs
      have hmap : Hindman.FS (x.map negHom) (negHom s) := Hindman.FS.map negHom hs
      have hxy : x.map negHom = y := by
        ext n
        change -(-y.get n) = y.get n
        exact neg_neg (y.get n)
      rw [hxy] at hmap
      have hsB : (-s) ∈ B := hy_sub (-s) hmap
      simpa [B] using hsB
    · intro m
      have hm_mem : (- ·) ⁻¹' {s : ℤ | Hindman.FS (y.drop m) s} ∈ U :=
        Ultrafilter.mem_map.mp (hy_drop m)
      refine Filter.mem_of_superset hm_mem fun s hs ↦ ?_
      have hmap : Hindman.FS ((y.drop m).map negHom) (negHom (-s)) :=
        Hindman.FS.map negHom hs
      have hneg_s : negHom (-s) = s := neg_neg s
      rw [hneg_s] at hmap
      exact hmap
    · intro n
      simpa only [hx_natAbs] using hy_growth n

end ExponentialGrowth

end Ultrafilter
