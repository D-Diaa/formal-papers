module

public import PaperLib.Combinatorics.Additive.CapSetExact.Defs
public import PaperLib.Combinatorics.Additive.ZeroSumConstants.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.Additive.CapSetExact.RankFour
import PaperLib.Combinatorics.Additive.CapSetExact.SmallRanks
import PaperLib.Combinatorics.Additive.ZeroSumConstants.Basic
import PaperLib.Combinatorics.Additive.ZeroSumConstants.Harborth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete `m`-Good Integer Sets (`T_0`, `V_4`, `{0, 1} × V_4`) and Cap-Set Bridges

This module defines the `9`-point Elsholtz set `Finset.elsholtzSet3` (`T_0 ⊆ ℤ³`), the `20`-point
quadratic cone `Finset.elsholtzCone4` (`V_4 ⊆ {-1, 0, 1}⁴`), and the `40`-point product cone
`Finset.elsholtzCone5` (`{0, 1} × V_4 ⊆ ℤ⁵`), proves that for every odd `m ≥ 3` their reductions
modulo `m` have cardinalities `9`, `20`, and `40` and are `m`-good (`Finset.IsMGood`), and
establishes the bridge between `3`-good sets, cap sets (`Finset.IsCapSet`), `M_m(r)` / `N_m(r)`,
and exact values of `s(C_3^r)` and `η(C_3^r)` for `r ∈ {3, 4}`.

## Main declarations

* `Finset.elsholtzSet3`, `Finset.elsholtzSet3_def`, `Finset.card_elsholtzSet3`,
  `Finset.elsholtzSet3_card_image`, `Finset.elsholtzSet3_good`: `T_0` and its `m`-goodness for all
  odd `m ≥ 3`.
* `Finset.elsholtzCone4`, `Finset.elsholtzCone4_def`, `Finset.mem_elsholtzCone4`,
  `Finset.card_elsholtzCone4`, `Finset.elsholtzCone4_card_image`, `Finset.elsholtzCone4_good`:
  `V_4` and its `m`-goodness for all odd `m ≥ 3`.
* `Finset.elsholtzCone5`, `Finset.elsholtzCone5_def`, `Finset.mem_elsholtzCone5`,
  `Finset.card_elsholtzCone5`, `Finset.elsholtzCone5_card_image`, `Finset.elsholtzCone5_good`:
  `{0, 1} × V_4` and its `m`-goodness for all odd `m ≥ 3`.
* `Finset.isMGood_three_iff_isCapSet`, `AddCommGroup.goodSetMaxCard_three_eq_capSetMaxCard`,
  `AddCommGroup.goodShortMaxCard_three_eq_capSetMaxCard_sub_one`,
  `AddCommGroup.goodSetMaxCard_le_capSetMaxCard_of_dvd`,
  `AddCommGroup.goodShortMaxCard_le_capSetMaxCard_sub_one_of_dvd`: bridge between `m`-good sets
  and cap sets (`a_3(r)`).
* `Finset.isMGood_elsholtzSet3`, `Finset.isMGood_elsholtzCone4`, `Finset.isMGood_elsholtzCone5`,
  `AddCommGroup.goodSetMaxCard_three_of_dvd_odd`, `AddCommGroup.goodSetMaxCard_four_of_dvd_odd`,
  `AddCommGroup.goodShortMaxCard_three_of_dvd_odd`,
  `AddCommGroup.goodShortMaxCard_four_of_dvd_odd`: `Finset.IsMGood` wrappers and exact
  evaluations `M_m(3) = 9`, `M_m(4) = 20`, `N_m(3) = 8`, `N_m(4) = 19` for odd `m` with `3 ∣ m`.
* `AddCommGroup.egzConstant_fin_three_zmod_three`, `AddCommGroup.etaConstant_fin_three_zmod_three`,
  `AddCommGroup.egzConstant_fin_four_zmod_three`, `AddCommGroup.etaConstant_fin_four_zmod_three`:
  exact values `s(C_3^3) = 19`, `η(C_3^3) = 17`, `s(C_3^4) = 41`, and `η(C_3^4) = 39`.
-/

@[expose] public section

open scoped BigOperators

section Helpers

private lemma multiset_sum_eq_sum_count_smul {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (U : Finset α) (S : Multiset α) (hmem : ∀ v ∈ S, v ∈ U) :
    ∑ v ∈ U, S.count v • v = S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have ha : a ∈ U := hmem a (Multiset.mem_cons_self a S)
    have hih := ih fun v hv ↦ hmem v (Multiset.mem_cons_of_mem hv)
    simp [Multiset.count_cons, add_smul, Finset.sum_add_distrib, ha, hih, add_comm]

private lemma multiset_card_eq_sum_count {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Multiset α) (hmem : ∀ v ∈ S, v ∈ U) :
    ∑ v ∈ U, S.count v = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have ha : a ∈ U := hmem a (Multiset.mem_cons_self a S)
    have hih := ih fun v hv ↦ hmem v (Multiset.mem_cons_of_mem hv)
    simp [Multiset.count_cons, Finset.sum_add_distrib, ha, hih]

private lemma intFinset_zeroSum_lift {r m : ℕ} (T : Finset (Fin r → ℤ))
    (hinj : Set.InjOn (fun (x : Fin r → ℤ) (i : Fin r) ↦ (x i : ZMod m)) T)
    (S : Multiset (Fin r → ZMod m))
    (hmem : ∀ v ∈ S, v ∈ T.image (fun x i ↦ (x i : ZMod m)))
    (hcnt : ∀ v, S.count v ≤ m - 1) (hcard : S.card = m) (hsum : S.sum = 0) :
    ∃ c : (Fin r → ℤ) → ℕ, (∀ x ∈ T, c x ≤ m - 1) ∧ ∑ x ∈ T, c x = m ∧
      ∃ y : Fin r → ℤ, ∑ x ∈ T, (c x : ℤ) • x = (m : ℤ) • y := by
  classical
  let red : (Fin r → ℤ) →+ (Fin r → ZMod m) :=
    { toFun := fun x i ↦ (x i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  let c : (Fin r → ℤ) → ℕ := fun x ↦ S.count (red x)
  have hmem' : ∀ v ∈ S, v ∈ T.image red := hmem
  refine ⟨c, fun x _ ↦ hcnt _, ?_, ?_⟩
  · have hc_sum : ∑ x ∈ T, c x = ∑ v ∈ T.image red, S.count v := by
      refine (Finset.sum_image (f := S.count) (g := red) ?_).symm
      intro x hx y hy h
      exact hinj hx hy h
    rw [hc_sum, multiset_card_eq_sum_count _ S hmem', hcard]
  · have hred_sum : red (∑ x ∈ T, (c x : ℤ) • x) = 0 := by
      rw [map_sum]
      have hterm : ∀ x ∈ T, red ((c x : ℤ) • x) = c x • red x := fun x _ ↦ by
        ext i; simp [red]
      rw [Finset.sum_congr rfl hterm]
      have himg : ∑ v ∈ T.image red, S.count v • v = ∑ x ∈ T, c x • red x :=
        Finset.sum_image (f := fun v ↦ S.count v • v) (g := red) fun x hx y hy h ↦ hinj hx hy h
      rw [← himg, multiset_sum_eq_sum_count_smul _ S hmem', hsum]
    have hdvd : ∀ i : Fin r, (m : ℤ) ∣ (∑ x ∈ T, (c x : ℤ) • x) i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hred_sum i
    choose y hy using hdvd
    exact ⟨y, funext fun i ↦ by simpa [Finset.sum_apply] using hy i⟩

private lemma not_sum_eq_smul_of_unique_max {r m : ℕ} (hm : 1 ≤ m)
    {T : Finset (Fin r → ℤ)} {c : (Fin r → ℤ) → ℕ} {y₀ : Fin r → ℤ}
    (hy₀ : y₀ ∈ T) (hc_le : ∀ x ∈ T, c x ≤ m - 1) (hc_sum : ∑ x ∈ T, c x = m)
    (hsum : ∑ x ∈ T, (c x : ℤ) • x = (m : ℤ) • y₀)
    (φ : (Fin r → ℤ) →+ ℤ) (hmax : ∀ x ∈ T, φ x ≤ φ y₀)
    (huniq : ∀ x ∈ T, φ x = φ y₀ → x = y₀) : False := by
  have hφ_sum : ∑ x ∈ T, (c x : ℤ) * (φ y₀ - φ x) = 0 := by
    have h1 : ∑ x ∈ T, (c x : ℤ) * φ x = (m : ℤ) * φ y₀ := by
      have hmap := congrArg φ hsum
      simp only [map_sum, map_zsmul, smul_eq_mul] at hmap
      exact hmap
    have h2 : ∑ x ∈ T, (c x : ℤ) * φ y₀ = (m : ℤ) * φ y₀ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h2, h1, sub_self]
  have hnonneg : ∀ x ∈ T, (0 : ℤ) ≤ (c x : ℤ) * (φ y₀ - φ x) := fun x hx ↦
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hmax x hx))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hφ_sum
  have hc0 : ∀ x ∈ T, x ≠ y₀ → c x = 0 := fun x hx hne ↦ by
    have hz := mul_eq_zero.mp (hall0 x hx)
    rcases hz with hcx | hdiff
    · exact Int.natCast_eq_zero.mp hcx
    · exact absurd (huniq x hx (eq_of_sub_eq_zero hdiff).symm) hne
  have hcy : c y₀ = m := by
    rw [← hc_sum, Finset.sum_eq_single y₀ (fun x hx hne ↦ hc0 x hx hne)
      (fun h ↦ absurd hy₀ h)]
  have hle := hc_le y₀ hy₀
  omega

private lemma count_map_tail_le {r : ℕ} {α : Type*} [DecidableEq α]
    (a₀ : α) (v : Fin r → α) (S : Multiset (Fin (r + 1) → α))
    (hall : ∀ w ∈ S, w 0 = a₀) :
    (S.map Fin.tail).count v ≤ S.count (Fin.cons a₀ v) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons w S ih =>
    have hall' : ∀ u ∈ S, u 0 = a₀ := fun u hu ↦ hall u (Multiset.mem_cons_of_mem hu)
    have hw0 : w 0 = a₀ := hall w (Multiset.mem_cons_self w S)
    simp only [Multiset.map_cons, Multiset.count_cons]
    by_cases htv : Fin.tail w = v
    · have hweq : w = Fin.cons a₀ v := by rw [← hw0, ← htv, Fin.cons_self_tail]
      have h1 : (if v = Fin.tail w then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd htv.symm h
      have h2 : (if Fin.cons a₀ v = w then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hweq.symm h
      rw [h1, h2]
      exact Nat.add_le_add_right (ih hall') 1
    · have hne : w ≠ Fin.cons a₀ v := fun h ↦ htv (by simp [h])
      have h1 : (if v = Fin.tail w then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm htv
      have h2 : (if Fin.cons a₀ v = w then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      rw [h1, h2, add_zero, add_zero]
      exact ih hall'

private lemma multiset_map_zero_sum {r : ℕ} {α : Type*} [AddCommMonoid α]
    (S : Multiset (Fin (r + 1) → α)) :
    (S.map fun w ↦ w 0).sum = S.sum 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons w S ih => simp [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]

private lemma multiset_map_tail_sum {r : ℕ} {α : Type*} [AddCommMonoid α]
    (S : Multiset (Fin (r + 1) → α)) (j : Fin r) :
    (S.map Fin.tail).sum j = S.sum j.succ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons w S ih => simp [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Fin.tail, ih]

private lemma multiset_cons_good {r m : ℕ} (hm : 2 ≤ m)
    (A₁ : Finset (ZMod m)) (hA₁ : ∀ S₁ : Multiset (ZMod m),
      (∀ a ∈ S₁, a ∈ A₁) → (∀ a, S₁.count a ≤ m - 1) → S₁.card = m → S₁.sum ≠ 0)
    (A₂ : Finset (Fin r → ZMod m)) (hA₂ : ∀ S₂ : Multiset (Fin r → ZMod m),
      (∀ v ∈ S₂, v ∈ A₂) → (∀ v, S₂.count v ≤ m - 1) → S₂.card = m → S₂.sum ≠ 0)
    (S : Multiset (Fin (r + 1) → ZMod m))
    (hmem : ∀ w ∈ S, w ∈ (A₁ ×ˢ A₂).image fun p ↦ Fin.cons p.1 p.2)
    (hcnt : ∀ w, S.count w ≤ m - 1) (hcard : S.card = m) : S.sum ≠ 0 := by
  classical
  intro hsum
  let S₁ : Multiset (ZMod m) := S.map fun w ↦ w 0
  have hS₁_mem : ∀ a ∈ S₁, a ∈ A₁ := fun a ha ↦ by
    rcases Multiset.mem_map.mp ha with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp (hmem w hw) with ⟨p, hp, rfl⟩
    simpa using (Finset.mem_product.mp hp).1
  have hS₁_card : S₁.card = m := by simp [S₁, hcard]
  have hS₁_sum : S₁.sum = 0 := (multiset_map_zero_sum S).trans (congrFun hsum 0)
  by_cases h1 : ∀ a, S₁.count a ≤ m - 1
  · exact hA₁ S₁ hS₁_mem h1 hS₁_card hS₁_sum
  · push Not at h1
    rcases h1 with ⟨a₀, ha₀⟩
    have hm_le : m ≤ S₁.count a₀ := by omega
    have hall_a0 : ∀ w ∈ S, w 0 = a₀ := fun w hw ↦ by
      by_contra hne
      have hle : S₁.count a₀ ≤ (S₁.erase (w 0)).card := by
        rw [← Multiset.count_erase_of_ne (Ne.symm hne)]
        exact Multiset.count_le_card _ _
      rw [Multiset.card_erase_of_mem (Multiset.mem_map.mpr ⟨w, hw, rfl⟩), hS₁_card,
        Nat.pred_eq_sub_one] at hle
      omega
    let S₂ : Multiset (Fin r → ZMod m) := S.map Fin.tail
    have hS₂_mem : ∀ v ∈ S₂, v ∈ A₂ := fun v hv ↦ by
      rcases Multiset.mem_map.mp hv with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hmem w hw) with ⟨p, hp, rfl⟩
      simpa using (Finset.mem_product.mp hp).2
    have hS₂_cnt : ∀ v, S₂.count v ≤ m - 1 := fun v ↦
      (count_map_tail_le a₀ v S hall_a0).trans (hcnt _)
    have hS₂_card : S₂.card = m := by simp [S₂, hcard]
    have hS₂_sum : S₂.sum = 0 := funext fun j ↦
      (multiset_map_tail_sum S j).trans (congrFun hsum j.succ)
    exact hA₂ S₂ hS₂_mem hS₂_cnt hS₂_card hS₂_sum

private lemma zmod_binary_good {m : ℕ} (hm : 2 ≤ m) :
    ∀ S₁ : Multiset (ZMod m),
      (∀ a ∈ S₁, a ∈ ({(0 : ZMod m), 1} : Finset (ZMod m))) →
      (∀ a, S₁.count a ≤ m - 1) → S₁.card = m → S₁.sum ≠ 0 := by
  intro S₁ hmem hcnt hcard hsum
  have htot := multiset_card_eq_sum_count {(0 : ZMod m), 1} S₁ hmem
  have h01 : (0 : ZMod m) ≠ 1 := fun h ↦ by
    have hd := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h.symm)
    have := Nat.le_of_dvd (by decide) hd
    omega
  rw [Finset.sum_pair h01, hcard] at htot
  have hpos : 0 < S₁.count 1 := by have := hcnt 0; omega
  have hlt : S₁.count 1 < m := by have := hcnt 1; omega
  have hSsum : S₁.sum = (S₁.count 1 : ZMod m) := by
    rw [← multiset_sum_eq_sum_count_smul {(0 : ZMod m), 1} S₁ hmem, Finset.sum_pair h01]
    simp [nsmul_eq_mul]
  rw [hSsum, ZMod.natCast_eq_zero_iff] at hsum
  have hdvd := Nat.le_of_dvd hpos hsum
  omega

end Helpers

/-! ### 1. The `9`-Point Elsholtz Set `T_0` -/

namespace Finset

section ElsholtzSet3

/-- The `9`-point Elsholtz set `T_0 ⊆ Fin 3 → ℤ`. -/
def elsholtzSet3 : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1],
    ![0, 1, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]}

theorem elsholtzSet3_def :
    elsholtzSet3 = ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1],
      ![0, 1, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]} : Finset (Fin 3 → ℤ)) :=
  rfl

/-- `elsholtzSet3` has cardinality `9`. -/
@[simp]
theorem card_elsholtzSet3 : elsholtzSet3.card = 9 := by
  decide

private lemma elsholtzSet3_forall {P : (Fin 3 → ℤ) → Prop}
    (h1 : P ![0, 0, 0]) (h2 : P ![1, 0, 0]) (h3 : P ![0, 1, 0])
    (h4 : P ![0, 0, 1]) (h5 : P ![1, 0, 1]) (h6 : P ![0, 1, 1])
    (h7 : P ![1, 1, 2]) (h8 : P ![1, 2, 2]) (h9 : P ![2, 1, 2]) :
    ∀ x ∈ elsholtzSet3, P x := by
  intro x hx
  simp only [elsholtzSet3_def, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma elsholtzSet3_bounds {x : Fin 3 → ℤ} (hx : x ∈ elsholtzSet3) (i : Fin 3) :
    0 ≤ x i ∧ x i ≤ 2 := by
  refine elsholtzSet3_forall (P := fun x ↦ 0 ≤ x i ∧ x i ≤ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x hx
  all_goals fin_cases i <;> decide

private lemma elsholtzSet3_injOn (m : ℕ) (hm : 3 ≤ m) :
    Set.InjOn (fun (x : Fin 3 → ℤ) (i : Fin 3) ↦ (x i : ZMod m)) elsholtzSet3 := by
  intro x hx y hy hxy
  ext i
  have hxi := elsholtzSet3_bounds hx i
  have hyi := elsholtzSet3_bounds hy i
  have hdvd : (m : ℤ) ∣ x i - y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun hxy i
  rcases hdvd with ⟨k, hk⟩
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  rcases lt_trichotomy k 0 with hk' | rfl | hk' <;> nlinarith

/-- For every `m ≥ 3`, the reduction of `elsholtzSet3` modulo `m` has cardinality `9`. -/
theorem elsholtzSet3_card_image {m : ℕ} (hm : 3 ≤ m) :
    (elsholtzSet3.image (fun x i ↦ (x i : ZMod m))).card = 9 := by
  rw [Finset.card_image_of_injOn (elsholtzSet3_injOn m hm), card_elsholtzSet3]

private def linForm3 (a b c : ℤ) : (Fin 3 → ℤ) →+ ℤ where
  toFun x := a * x 0 + b * x 1 + c * x 2
  map_zero' := by simp
  map_add' x y := by simp; ring

private lemma elsholtzSet3_vertex_elim {m : ℕ} (hm : 3 ≤ m) {c : (Fin 3 → ℤ) → ℕ}
    (hc_le : ∀ x ∈ elsholtzSet3, c x ≤ m - 1) (hc_sum : ∑ x ∈ elsholtzSet3, c x = m)
    {y : Fin 3 → ℤ} (hsum : ∑ x ∈ elsholtzSet3, (c x : ℤ) • x = (m : ℤ) • y)
    (hy : y ∈ elsholtzSet3) : False := by
  have hm1 : 1 ≤ m := by omega
  have hcheck : ∀ y₀ ∈ elsholtzSet3, ∃ a b c' : ℤ,
      (∀ x ∈ elsholtzSet3, linForm3 a b c' x ≤ linForm3 a b c' y₀) ∧
      (∀ x ∈ elsholtzSet3, linForm3 a b c' x = linForm3 a b c' y₀ → x = y₀) := by
    intro y₀ hy₀
    simp only [elsholtzSet3_def, Finset.mem_insert, Finset.mem_singleton] at hy₀
    rcases hy₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨-1, -1, -1, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨1, 0, -1, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨0, 1, -1, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨-1, -1, 1, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨1, -4, 2, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨-4, 1, 2, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨-1, -1, 3, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨0, 1, 0, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨1, 0, 0, elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  rcases hcheck y hy with ⟨a, b, c', hmax, huniq⟩
  exact not_sum_eq_smul_of_unique_max hm1 hy hc_le hc_sum hsum (linForm3 a b c') hmax huniq

/-- For every odd `m ≥ 3`, `elsholtzSet3` reduced modulo `m` has no `m`-term zero-sum multiset
with multiplicities at most `m - 1`. -/
theorem elsholtzSet3_good {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∀ S : Multiset (Fin 3 → ZMod m),
      (∀ v ∈ S, v ∈ elsholtzSet3.image (fun x i ↦ (x i : ZMod m))) →
      (∀ v, S.count v ≤ m - 1) → S.card = m → S.sum ≠ 0 := by
  intro S hmem hcnt hcard hsum
  obtain ⟨c, hc_le, hc_sum, y, hy_sum⟩ :=
    intFinset_zeroSum_lift elsholtzSet3 (elsholtzSet3_injOn m hm) S hmem hcnt hcard hsum
  have hy_bounds : ∀ i : Fin 3, 0 ≤ y i ∧ y i ≤ 2 := fun i ↦ by
    have hlow : (0 : ℤ) ≤ ∑ x ∈ elsholtzSet3, (c x : ℤ) * x i :=
      Finset.sum_nonneg fun x hx ↦ mul_nonneg (Int.natCast_nonneg _) (elsholtzSet3_bounds hx i).1
    have hupp : ∑ x ∈ elsholtzSet3, (c x : ℤ) * x i ≤ (m : ℤ) * 2 := by
      calc ∑ x ∈ elsholtzSet3, (c x : ℤ) * x i
          ≤ ∑ x ∈ elsholtzSet3, (c x : ℤ) * 2 :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (elsholtzSet3_bounds hx i).2 (Int.natCast_nonneg _)
        _ = (m : ℤ) * 2 := by rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    have hi := congrFun hy_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi] at hlow hupp
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    exact ⟨by nlinarith, by nlinarith⟩
  have hlin_bd : ∀ a b c' M : ℤ, (∀ x ∈ elsholtzSet3, linForm3 a b c' x ≤ M) →
      linForm3 a b c' y ≤ M := fun a b c' M hM ↦ by
    have hmap := congrArg (linForm3 a b c') hy_sum
    rw [map_sum, map_zsmul, smul_eq_mul] at hmap
    have hle : ∑ x ∈ elsholtzSet3, (c x : ℤ) * linForm3 a b c' x ≤ (m : ℤ) * M := by
      calc ∑ x ∈ elsholtzSet3, (c x : ℤ) * linForm3 a b c' x
          ≤ ∑ x ∈ elsholtzSet3, (c x : ℤ) * M :=
            Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hM x hx) (Int.natCast_nonneg _)
        _ = (m : ℤ) * M := by rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    simp only [map_zsmul, smul_eq_mul] at hmap
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  have hy_eq : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
  have h0 := hy_bounds 0; have h1 := hy_bounds 1; have h2 := hy_bounds 2
  have hz0 : y 2 = 0 → y 0 + y 1 ≤ 1 := fun hy2 ↦ by
    have h := hlin_bd 1 1 (-3) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simp only [linForm3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy2] at h
    omega
  have hz2 : y 2 = 2 → 1 ≤ y 0 ∧ 1 ≤ y 1 ∧ y 0 + y 1 ≤ 3 := fun hy2 ↦ by
    have ha := hlin_bd (-2) 0 1 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hb := hlin_bd 0 (-2) 1 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hc := hlin_bd 1 1 (-1) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simp only [linForm3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy2] at ha hb hc
    omega
  have hx2 : y 0 = 2 → y = ![2, 1, 2] := fun hy0 ↦ by
    have ha := hlin_bd 1 (-1) 0 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hb := hlin_bd 1 1 (-1) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hc := hlin_bd 1 0 (-1) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simp only [linForm3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy0] at ha hb hc
    rw [hy_eq]; ext i; fin_cases i <;> simp <;> omega
  have hy_2 : y 1 = 2 → y = ![1, 2, 2] := fun hy1 ↦ by
    have ha := hlin_bd (-1) 1 0 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hb := hlin_bd 1 1 (-1) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hc := hlin_bd 0 1 (-1) 1 (elsholtzSet3_forall (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simp only [linForm3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy1] at ha hb hc
    rw [hy_eq]; ext i; fin_cases i <;> simp <;> omega
  rcases h0 with ⟨h0l, h0u⟩; rcases h1 with ⟨h1l, h1u⟩; rcases h2 with ⟨h2l, h2u⟩
  by_cases h20 : y 2 = 0
  · have := hz0 h20
    have hyT : y ∈ elsholtzSet3 := by
      rw [hy_eq, h20]
      interval_cases y0 : y 0 <;> interval_cases y1 : y 1 <;>
        first | omega | (simp only [elsholtzSet3_def, Finset.mem_insert,
          Finset.mem_singleton]; simp)
    exact elsholtzSet3_vertex_elim hm hc_le hc_sum hy_sum hyT
  · by_cases h22 : y 2 = 2
    · have := hz2 h22
      have hyT : y ∈ elsholtzSet3 := by
        rw [hy_eq, h22]
        interval_cases y0 : y 0 <;> interval_cases y1 : y 1 <;>
          first | omega | (simp only [elsholtzSet3_def, Finset.mem_insert,
            Finset.mem_singleton]; simp)
      exact elsholtzSet3_vertex_elim hm hc_le hc_sum hy_sum hyT
    · have hy2_1 : y 2 = 1 := by omega
      by_cases hx2' : y 0 = 2
      · exact elsholtzSet3_vertex_elim hm hc_le hc_sum hy_sum
          (by rw [hx2 hx2']; simp only [elsholtzSet3_def, Finset.mem_insert,
            Finset.mem_singleton]; simp)
      · by_cases hy2' : y 1 = 2
        · exact elsholtzSet3_vertex_elim hm hc_le hc_sum hy_sum
            (by rw [hy_2 hy2']; simp only [elsholtzSet3_def, Finset.mem_insert,
              Finset.mem_singleton]; simp)
        · by_cases h111 : y 0 = 1 ∧ y 1 = 1
          · have hface : ∀ x ∈ elsholtzSet3, x 0 + x 1 - x 2 ≤ 1 :=
              elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
            have hdiff0 : ∑ x ∈ elsholtzSet3, (c x : ℤ) * (1 - (x 0 + x 1 - x 2)) = 0 := by
              have h1 : ∑ x ∈ elsholtzSet3, (c x : ℤ) * (x 0 + x 1 - x 2) = (m : ℤ) := by
                have hmap := congrArg (linForm3 1 1 (-1)) hy_sum
                simp only [linForm3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
                  smul_eq_mul] at hmap
                have hyval : 1 * y 0 + 1 * y 1 + (-1) * y 2 = 1 := by omega
                rw [hyval, mul_one] at hmap
                simpa [sub_eq_add_neg] using hmap
              have h2 : ∑ x ∈ elsholtzSet3, (c x : ℤ) * 1 = (m : ℤ) := by
                rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum, mul_one]
              rw [Finset.sum_congr rfl fun x _ ↦ mul_sub (c x : ℤ) 1 (x 0 + x 1 - x 2),
                Finset.sum_sub_distrib, h2, h1, sub_self]
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
              mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hface x hx))).mp hdiff0
            have heven_x2 : ∀ x ∈ elsholtzSet3, c x ≠ 0 → (2 : ℤ) ∣ x 2 := fun x hx hcx ↦ by
              have hz := (mul_eq_zero.mp (hall0 x hx)).resolve_left (Int.natCast_ne_zero.mpr hcx)
              have heq : x 0 + x 1 - x 2 = 1 := by linarith
              have h2d : ∀ u ∈ elsholtzSet3, u 0 + u 1 - u 2 = 1 → (2 : ℤ) ∣ u 2 :=
                elsholtzSet3_forall (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
              exact h2d x hx heq
            have hdvd_m : (2 : ℤ) ∣ (m : ℤ) := by
              have hz2_sum := congrFun hy_sum 2
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy2_1, mul_one] at hz2_sum
              rw [← hz2_sum]
              refine Finset.dvd_sum fun x hx ↦ ?_
              by_cases hcx : c x = 0
              · simp [hcx]
              · exact dvd_mul_of_dvd_right (heven_x2 x hx hcx) _
            exact (Nat.not_odd_iff_even.mpr
              (even_iff_two_dvd.mpr (Int.ofNat_dvd.mp hdvd_m))) hodd
          · have hyT : y ∈ elsholtzSet3 := by
              rw [hy_eq, hy2_1]
              interval_cases y0 : y 0 <;> interval_cases y1 : y 1 <;>
                first | omega | (simp only [elsholtzSet3_def, Finset.mem_insert,
                  Finset.mem_singleton]; simp)
            exact elsholtzSet3_vertex_elim hm hc_le hc_sum hy_sum hyT

end ElsholtzSet3

/-! ### 2. The `20`-Point Quadratic Cone `V_4` and `{0, 1} × V_4` -/

section ElsholtzCone

/-- The `20`-point integer quadratic cone
`V_4 = {z ∈ {-1, 0, 1}⁴ \ {0} : z₀² + z₁² + z₂² ≡ z₃² (mod 3)}`. -/
def elsholtzCone4 : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ ({-1, 0, 1} : Finset ℤ)).filter fun z ↦
    z ≠ 0 ∧ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2) % 3 = 0

theorem elsholtzCone4_def :
    elsholtzCone4 =
      (Fintype.piFinset fun _ : Fin 4 ↦ ({-1, 0, 1} : Finset ℤ)).filter fun z ↦
        z ≠ 0 ∧ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2) % 3 = 0 :=
  rfl

@[simp, grind =]
theorem mem_elsholtzCone4 {z : Fin 4 → ℤ} :
    z ∈ elsholtzCone4 ↔ (∀ i, z i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ z ≠ 0 ∧
      (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2) % 3 = 0 := by
  simp [elsholtzCone4_def, Fintype.mem_piFinset]

/-- `elsholtzCone4` has cardinality `20`. -/
@[simp]
theorem card_elsholtzCone4 : elsholtzCone4.card = 20 := by
  let S : Finset (ℤ × ℤ × ℤ × ℤ) :=
    ({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ
      ({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ)
  let F := S.filter fun q ↦
    (q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) ∧
    (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 - q.2.2.2 ^ 2) % 3 = 0
  have hbij : elsholtzCone4.card = F.card := by
    refine Finset.card_bij (fun z _ ↦ (z 0, z 1, z 2, z 3))
      (fun z hz ↦ by
        rcases mem_elsholtzCone4.mp hz with ⟨hmem, hne, hmod⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem 0, Finset.mem_product.mpr
          ⟨hmem 1, Finset.mem_product.mpr ⟨hmem 2, hmem 3⟩⟩⟩, ?_, hmod⟩
        by_contra h0
        push Not at h0
        exact hne (funext fun i ↦ by
          fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2.1; exact h0.2.2.2]))
      (fun u _ v _ heq ↦ by
        ext i; fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg (fun q ↦ q.2.1) heq
        · exact congrArg (fun q ↦ q.2.2.1) heq
        · exact congrArg (fun q ↦ q.2.2.2) heq)
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hne, hmod⟩
        rcases Finset.mem_product.mp hqS with ⟨h0, hqS1⟩
        rcases Finset.mem_product.mp hqS1 with ⟨h1, hqS2⟩
        rcases Finset.mem_product.mp hqS2 with ⟨h2, h3⟩
        refine ⟨![q.1, q.2.1, q.2.2.1, q.2.2.2], mem_elsholtzCone4.mpr ⟨fun i ↦ by
          fin_cases i <;> assumption, fun h0' ↦ ?_, hmod⟩, rfl⟩
        rcases hne with h | h | h | h
        · exact h (congrFun h0' 0)
        · exact h (congrFun h0' 1)
        · exact h (congrFun h0' 2)
        · exact h (congrFun h0' 3))
  rw [hbij]
  decide

private lemma elsholtzCone4_bounds {x : Fin 4 → ℤ} (hx : x ∈ elsholtzCone4) (i : Fin 4) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have hi := (mem_elsholtzCone4.mp hx).1 i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

private lemma elsholtzCone4_cases {x : Fin 4 → ℤ} (hx : x ∈ elsholtzCone4) :
    (x 3 = 0 ∧ (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1) ∧ (x 2 = 1 ∨ x 2 = -1)) ∨
    ((x 3 = 1 ∨ x 3 = -1) ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) := by
  rcases mem_elsholtzCone4.mp hx with ⟨hmem, hne, hmod⟩
  have hx_eq : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1 := fun i ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem i
  have hsq_mem : ∀ i, x i ^ 2 = 0 ∨ x i ^ 2 = 1 := fun i ↦ by
    rcases hx_eq i with h | h | h <;> simp [h]
  rcases hx_eq 3 with h3 | h3 | h3
  · right; refine ⟨Or.inr h3, ?_⟩
    rcases hsq_mem 0 with h0 | h0 <;> rcases hsq_mem 1 with h1 | h1 <;>
      rcases hsq_mem 2 with h2 | h2 <;> simp_all
  · have h012 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 := by
      rcases hsq_mem 0 with h0 | h0 <;> rcases hsq_mem 1 with h1 | h1 <;>
        rcases hsq_mem 2 with h2 | h2
      · exfalso
        have hz0 : x 0 = 0 := by rcases hx_eq 0 with h | h | h <;> simp_all
        have hz1 : x 1 = 0 := by rcases hx_eq 1 with h | h | h <;> simp_all
        have hz2 : x 2 = 0 := by rcases hx_eq 2 with h | h | h <;> simp_all
        exact hne (funext fun i ↦ by fin_cases i <;> assumption)
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · exfalso; rw [h0, h1, h2, h3] at hmod; norm_num at hmod
      · rw [h0, h1, h2]; norm_num
    have hle1 : ∀ k : Fin 4, x k ^ 2 ≤ 1 := fun k ↦ by rcases hsq_mem k with h | h <;> linarith
    have hsq0 : x 0 ^ 2 = 1 := by linarith [hle1 0, hle1 1, hle1 2]
    have hsq1' : x 1 ^ 2 = 1 := by linarith [hle1 0, hle1 1, hle1 2]
    have hsq2 : x 2 ^ 2 = 1 := by linarith [hle1 0, hle1 1, hle1 2]
    have hpm0 : x 0 = 1 ∨ x 0 = -1 := by rcases hx_eq 0 with h | h | h <;> simp_all
    have hpm1 : x 1 = 1 ∨ x 1 = -1 := by rcases hx_eq 1 with h | h | h <;> simp_all
    have hpm2 : x 2 = 1 ∨ x 2 = -1 := by rcases hx_eq 2 with h | h | h <;> simp_all
    exact Or.inl ⟨h3, hpm0, hpm1, hpm2⟩
  · right; refine ⟨Or.inl h3, ?_⟩
    rcases hsq_mem 0 with h0 | h0 <;> rcases hsq_mem 1 with h1 | h1 <;>
      rcases hsq_mem 2 with h2 | h2 <;> simp_all

private lemma elsholtzCone4_injOn (m : ℕ) (hm : 3 ≤ m) :
    Set.InjOn (fun (x : Fin 4 → ℤ) (i : Fin 4) ↦ (x i : ZMod m)) elsholtzCone4 := by
  intro x hx y hy hxy
  ext i
  have hxi := elsholtzCone4_bounds hx i
  have hyi := elsholtzCone4_bounds hy i
  have hdvd : (m : ℤ) ∣ x i - y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun hxy i
  rcases hdvd with ⟨k, hk⟩
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  rcases lt_trichotomy k 0 with hk' | rfl | hk' <;> nlinarith

/-- For every `m ≥ 3`, the reduction of `elsholtzCone4` modulo `m` has cardinality `20`. -/
theorem elsholtzCone4_card_image {m : ℕ} (hm : 3 ≤ m) :
    (elsholtzCone4.image (fun x i ↦ (x i : ZMod m))).card = 20 := by
  rw [Finset.card_image_of_injOn (elsholtzCone4_injOn m hm), card_elsholtzCone4]

private def linForm4 (a₀ a₁ a₂ a₃ : ℤ) : (Fin 4 → ℤ) →+ ℤ where
  toFun x := a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + a₃ * x 3
  map_zero' := by simp
  map_add' x y := by simp; ring

private lemma elsholtzCone4_dot_unique {x y : Fin 4 → ℤ}
    (hx : x ∈ elsholtzCone4) (hy : y ∈ elsholtzCone4) :
    linForm4 (y 0) (y 1) (y 2) (y 3) x ≤ linForm4 (y 0) (y 1) (y 2) (y 3) y ∧
      (linForm4 (y 0) (y 1) (y 2) (y 3) x = linForm4 (y 0) (y 1) (y 2) (y 3) y → x = y) := by
  have hx_eq : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1 := fun i ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using (mem_elsholtzCone4.mp hx).1 i
  have hy_eq : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1 := fun i ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using (mem_elsholtzCone4.mp hy).1 i
  have hxy_le : ∀ i, y i * x i ≤ y i * y i := fun i ↦ by
    rcases hy_eq i with h | h | h <;> rcases hx_eq i with h' | h' | h' <;> simp [h, h']
  have hxy_eq : ∀ i, y i ≠ 0 → y i * x i = y i * y i → x i = y i := fun i hnz heq ↦ by
    rcases hy_eq i with h | h | h <;> rcases hx_eq i with h' | h' | h' <;> simp_all
  simp only [linForm4, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine ⟨by linarith [hxy_le 0, hxy_le 1, hxy_le 2, hxy_le 3], fun heq ↦ ?_⟩
  have he0 : y 0 * x 0 = y 0 * y 0 := by linarith [hxy_le 0, hxy_le 1, hxy_le 2, hxy_le 3]
  have he1 : y 1 * x 1 = y 1 * y 1 := by linarith [hxy_le 0, hxy_le 1, hxy_le 2, hxy_le 3]
  have he2 : y 2 * x 2 = y 2 * y 2 := by linarith [hxy_le 0, hxy_le 1, hxy_le 2, hxy_le 3]
  have he3 : y 3 * x 3 = y 3 * y 3 := by linarith [hxy_le 0, hxy_le 1, hxy_le 2, hxy_le 3]
  rcases elsholtzCone4_cases hy with ⟨hy3, hy0, hy1, hy2⟩ | ⟨hy3, hy012⟩
  · have hx0 : x 0 = y 0 := hxy_eq 0 (by rcases hy0 with h | h <;> omega) he0
    have hx1 : x 1 = y 1 := hxy_eq 1 (by rcases hy1 with h | h <;> omega) he1
    have hx2 : x 2 = y 2 := hxy_eq 2 (by rcases hy2 with h | h <;> omega) he2
    have hx3 : x 3 = 0 := by
      rcases elsholtzCone4_cases hx with ⟨hx3', _⟩ | ⟨_, hx012⟩
      · exact hx3'
      · exfalso
        have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 := by
          rw [hx0, hx1, hx2]
          rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2 <;>
            norm_num [h0, h1, h2]
        omega
    ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hy3]
  · have hx3 : x 3 = y 3 := hxy_eq 3 (by rcases hy3 with h | h <;> omega) he3
    rcases elsholtzCone4_cases hx with ⟨hx3', _⟩ | ⟨_, hx012⟩
    · exfalso; rcases hy3 with h | h <;> omega
    · have h012_eq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx012
      have hk_match : ∀ k : Fin 3, y k.castSucc ≠ 0 → x k.castSucc = y k.castSucc ∧
          (∀ j : Fin 3, j ≠ k → x j.castSucc = 0 ∧ y j.castSucc = 0) := by
        intro k hyk
        have hxk : x k.castSucc = y k.castSucc := by
          fin_cases k
          · exact hxy_eq 0 hyk he0
          · exact hxy_eq 1 hyk he1
          · exact hxy_eq 2 hyk he2
        have hyk_sq : y k.castSucc ^ 2 = 1 := by
          have := hy_eq k.castSucc
          rcases this with h | h | h <;> simp_all
        have hxk_sq : x k.castSucc ^ 2 = 1 := by rw [hxk, hyk_sq]
        refine ⟨hxk, fun j hjk ↦ ?_⟩
        have hsq_sum : ∀ a b : ℤ, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b hs ↦ by
          have ha : a = 0 := by
            by_contra ha; have : 1 ≤ a * a := by rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
            nlinarith [sq_nonneg b]
          have hb : b = 0 := by
            by_contra hb; have : 1 ≤ b * b := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
            nlinarith [sq_nonneg a]
          exact ⟨ha, hb⟩
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · have hx0sq : x 0 ^ 2 = 1 := hxk_sq
          have hy0sq : y 0 ^ 2 = 1 := hyk_sq
          have hx12 := hsq_sum (x 1) (x 2) (by linarith)
          have hy12 := hsq_sum (y 1) (y 2) (by linarith)
          fin_cases j
          · exact absurd rfl hjk
          · exact ⟨hx12.1, hy12.1⟩
          · exact ⟨hx12.2, hy12.2⟩
        · have hx1sq : x 1 ^ 2 = 1 := hxk_sq
          have hy1sq : y 1 ^ 2 = 1 := hyk_sq
          have hx02 := hsq_sum (x 0) (x 2) (by linarith)
          have hy02 := hsq_sum (y 0) (y 2) (by linarith)
          fin_cases j
          · exact ⟨hx02.1, hy02.1⟩
          · exact absurd rfl hjk
          · exact ⟨hx02.2, hy02.2⟩
        · have hx2sq : x 2 ^ 2 = 1 := hxk_sq
          have hy2sq : y 2 ^ 2 = 1 := hyk_sq
          have hx01 := hsq_sum (x 0) (x 1) (by linarith)
          have hy01 := hsq_sum (y 0) (y 1) (by linarith)
          fin_cases j
          · exact ⟨hx01.1, hy01.1⟩
          · exact ⟨hx01.2, hy01.2⟩
          · exact absurd rfl hjk
      have hex : ∃ k : Fin 3, y k.castSucc ≠ 0 := by
        by_contra h0; push Not at h0
        have h00 : y 0 = 0 := h0 0
        have h01 : y 1 = 0 := h0 1
        have h02 : y 2 = 0 := h0 2
        norm_num [h00, h01, h02] at hy012
      rcases hex with ⟨k, hyk⟩
      obtain ⟨hxk, hoth⟩ := hk_match k hyk
      ext i; fin_cases i
      · by_cases hk0 : (0 : Fin 3) = k
        · subst hk0; exact hxk
        · exact (hoth 0 hk0).1.trans (hoth 0 hk0).2.symm
      · by_cases hk1 : (1 : Fin 3) = k
        · subst hk1; exact hxk
        · exact (hoth 1 hk1).1.trans (hoth 1 hk1).2.symm
      · by_cases hk2 : (2 : Fin 3) = k
        · subst hk2; exact hxk
        · exact (hoth 2 hk2).1.trans (hoth 2 hk2).2.symm
      · exact hx3

private lemma elsholtzCone4_axis_elim {m : ℕ} (hodd : Odd m) {c : (Fin 4 → ℤ) → ℕ}
    (hc_sum : ∑ x ∈ elsholtzCone4, c x = m)
    {y : Fin 4 → ℤ} (hsum : ∑ x ∈ elsholtzCone4, (c x : ℤ) • x = (m : ℤ) • y)
    {k : Fin 3} {s : ℤ} (hs : s = 1 ∨ s = -1) (hyk : y k.castSucc = s)
    (hy_other : ∀ j : Fin 3, j ≠ k → y j.castSucc = 0) (hy3 : y 3 = 0) : False := by
  have hface : ∀ x ∈ elsholtzCone4, s * x k.castSucc ≤ 1 := fun x hx ↦ by
    have hb := elsholtzCone4_bounds hx k.castSucc
    rcases hs with rfl | rfl <;> omega
  have hdiff0 : ∑ x ∈ elsholtzCone4, (c x : ℤ) * (1 - s * x k.castSucc) = 0 := by
    have h1 : ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s * x k.castSucc) = (m : ℤ) := by
      have hk_sum := congrFun hsum k.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hyk] at hk_sum
      calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s * x k.castSucc)
          = s * ∑ x ∈ elsholtzCone4, (c x : ℤ) * x k.castSucc := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = s * ((m : ℤ) * s) := by rw [hk_sum]
        _ = (m : ℤ) * (s * s) := by ring
        _ = (m : ℤ) := by rcases hs with rfl | rfl <;> ring
    have h2 : ∑ x ∈ elsholtzCone4, (c x : ℤ) * 1 = (m : ℤ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, h2, h1, sub_self]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hface x hx))).mp hdiff0
  have hxk_eq : ∀ x ∈ elsholtzCone4, c x ≠ 0 → x k.castSucc = s := fun x hx hcx ↦ by
    have hz := (mul_eq_zero.mp (hall0 x hx)).resolve_left (Int.natCast_ne_zero.mpr hcx)
    have hmul : s * x k.castSucc = 1 := by linarith
    rcases hs with rfl | rfl <;> linarith
  have hj1_ex : ∃ j₁ : Fin 3, j₁ ≠ k :=
    ⟨⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩, by fin_cases k <;> decide⟩
  rcases hj1_ex with ⟨j₁, hjk1⟩
  have hpar_sum : ∀ x ∈ elsholtzCone4, c x ≠ 0 → (2 : ℤ) ∣ (1 + x j₁.castSucc + x 3) := by
    intro x hx hcx
    have hxk := hxk_eq x hx hcx
    rcases elsholtzCone4_cases hx with ⟨hx3, hx0, hx1, hx2⟩ | ⟨hx3, hx012⟩
    · have hxj1 : x j₁.castSucc = 1 ∨ x j₁.castSucc = -1 := by
        fin_cases j₁
        · exact hx0
        · exact hx1
        · exact hx2
      rcases hxj1 with h | h <;> simp [h, hx3]
    · have hxk_sq : x k.castSucc ^ 2 = 1 := by rcases hs with rfl | rfl <;> simp [hxk]
      have hxj1_sq : x j₁.castSucc ^ 2 = 0 := by
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases j₁ <;> simp : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) with rfl | rfl | rfl
        · exact absurd rfl hjk1
        · change x 1 ^ 2 = 0; change x 0 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · change x 2 ^ 2 = 0; change x 0 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · change x 0 ^ 2 = 0; change x 1 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        · exact absurd rfl hjk1
        · change x 2 ^ 2 = 0; change x 1 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        · change x 0 ^ 2 = 0; change x 2 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        · change x 1 ^ 2 = 0; change x 2 ^ 2 = 1 at hxk_sq
          linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        · exact absurd rfl hjk1
      have hxj1_0 : x j₁.castSucc = 0 := by
        by_contra h
        have : 1 ≤ x j₁.castSucc * x j₁.castSucc := by
          rcases lt_or_gt_of_ne h with h' | h' <;> nlinarith
        nlinarith
      rcases hx3 with h3 | h3 <;> simp [hxj1_0, h3]
  have hm_even : (2 : ℤ) ∣ (m : ℤ) := by
    have hsum_j1 := congrFun hsum j₁.castSucc
    have hsum_3 := congrFun hsum 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy_other j₁ hjk1, hy3,
      mul_zero] at hsum_j1 hsum_3
    have htot : (m : ℤ) =
        ∑ x ∈ elsholtzCone4, (c x : ℤ) * (1 + x j₁.castSucc + x 3) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_j1, hsum_3, add_zero, mul_one,
        ← Nat.cast_sum, hc_sum]
    rw [htot]
    refine Finset.dvd_sum fun x hx ↦ ?_
    by_cases hcx : c x = 0
    · simp [hcx]
    · exact dvd_mul_of_dvd_right (hpar_sum x hx hcx) _
  have hm_even2 : 2 ∣ m := Int.ofNat_dvd.mp (by simpa using hm_even)
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hm_even2)) hodd

/-- For every odd `m ≥ 3`, `elsholtzCone4` reduced modulo `m` has no `m`-term zero-sum multiset
with multiplicities at most `m - 1`. -/
theorem elsholtzCone4_good {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∀ S : Multiset (Fin 4 → ZMod m),
      (∀ v ∈ S, v ∈ elsholtzCone4.image (fun x i ↦ (x i : ZMod m))) →
      (∀ v, S.count v ≤ m - 1) → S.card = m → S.sum ≠ 0 := by
  intro S hmem hcnt hcard hsum
  obtain ⟨c, hc_le, hc_sum, y, hy_sum⟩ :=
    intFinset_zeroSum_lift elsholtzCone4 (elsholtzCone4_injOn m hm) S hmem hcnt hcard hsum
  have hy_bounds : ∀ i : Fin 4, -1 ≤ y i ∧ y i ≤ 1 := fun i ↦ by
    have hlow : (m : ℤ) * (-1) ≤ ∑ x ∈ elsholtzCone4, (c x : ℤ) * x i := by
      calc (m : ℤ) * (-1) = ∑ x ∈ elsholtzCone4, (c x : ℤ) * (-1) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
        _ ≤ ∑ x ∈ elsholtzCone4, (c x : ℤ) * x i :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (elsholtzCone4_bounds hx i).1 (Int.natCast_nonneg _)
    have hupp : ∑ x ∈ elsholtzCone4, (c x : ℤ) * x i ≤ (m : ℤ) * 1 := by
      calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * x i
          ≤ ∑ x ∈ elsholtzCone4, (c x : ℤ) * 1 :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (elsholtzCone4_bounds hx i).2 (Int.natCast_nonneg _)
        _ = (m : ℤ) * 1 := by rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    have hi := congrFun hy_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi] at hlow hupp
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    exact ⟨by nlinarith, by nlinarith⟩
  have hodd_sum : ¬ (2 : ℤ) ∣ (y 0 + y 1 + y 2) := by
    intro hdvd
    have hpar : ∀ x ∈ elsholtzCone4, (2 : ℤ) ∣ (x 0 + x 1 + x 2 - 1) := fun x hx ↦ by
      rcases elsholtzCone4_cases hx with ⟨_, h0, h1, h2⟩ | ⟨_, h012⟩
      · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          exact ⟨(x 0 + x 1 + x 2 - 1) / 2, by omega⟩
      · have hx_eq : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1 := fun i ↦ by
          simpa [Finset.mem_insert, Finset.mem_singleton] using (mem_elsholtzCone4.mp hx).1 i
        rcases hx_eq 0 with h0 | h0 | h0 <;> rcases hx_eq 1 with h1 | h1 | h1 <;>
          rcases hx_eq 2 with h2 | h2 | h2
        all_goals simp only [h0, h1, h2] at h012 ⊢
        all_goals first | decide | norm_num at h012
    have hsub : (2 : ℤ) ∣ (m : ℤ) * (y 0 + y 1 + y 2) - (m : ℤ) := by
      have hmap := congrArg (linForm4 1 1 1 0) hy_sum
      simp only [linForm4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
        smul_eq_mul, one_mul, zero_mul, add_zero] at hmap
      have hm1 : (m : ℤ) = ∑ x ∈ elsholtzCone4, (c x : ℤ) * 1 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]; ring
      rw [← hmap, hm1, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x hx ↦ ?_
      have heq : (c x : ℤ) * (x 0 + x 1 + x 2) - (c x : ℤ) * 1 =
          (c x : ℤ) * (x 0 + x 1 + x 2 - 1) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_right (hpar x hx) _
    have hdvd_m : (2 : ℤ) ∣ (m : ℤ) := by
      have h1 : (2 : ℤ) ∣ (m : ℤ) * (y 0 + y 1 + y 2) := dvd_mul_of_dvd_right hdvd _
      exact (dvd_sub_right h1).mp hsub
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (Int.ofNat_dvd.mp hdvd_m))) hodd
  have htri_bd : ∀ i j : Fin 3, i ≠ j → ∀ s₁ s₂ s₃ : ℤ,
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → (s₃ = 1 ∨ s₃ = -1) →
      s₁ * y i.castSucc + s₂ * y j.castSucc + s₃ * y 3 ≤ 2 := by
    intro i j hij s₁ s₂ s₃ hs₁ hs₂ hs₃
    have hx_bd : ∀ x ∈ elsholtzCone4, s₁ * x i.castSucc + s₂ * x j.castSucc + s₃ * x 3 ≤ 2 := by
      intro x hx
      have hb := elsholtzCone4_bounds hx
      rcases elsholtzCone4_cases hx with ⟨hx3, _⟩ | ⟨_, hx012⟩
      · have h1 := hb i.castSucc; have h2 := hb j.castSucc
        rw [hx3, mul_zero, add_zero]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
      · have : x i.castSucc ^ 2 + x j.castSucc ^ 2 ≤ 1 := by
          have : 0 ≤ x 0 ^ 2 ∧ 0 ≤ x 1 ^ 2 ∧ 0 ≤ x 2 ^ 2 := ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
          fin_cases i <;> fin_cases j <;> simp_all <;> omega
        have hi_0_or : x i.castSucc = 0 ∨ x j.castSucc = 0 := by
          by_contra hboth; push Not at hboth
          have h1 := hb i.castSucc; have h2 := hb j.castSucc
          have h1' : x i.castSucc = -1 ∨ x i.castSucc = 1 := by omega
          have h2' : x j.castSucc = -1 ∨ x j.castSucc = 1 := by omega
          have hsq1 : x i.castSucc ^ 2 = 1 := by rcases h1' with h | h <;> simp [h]
          have hsq2 : x j.castSucc ^ 2 = 1 := by rcases h2' with h | h <;> simp [h]
          omega
        have h1 := hb i.castSucc; have h2 := hb j.castSucc; have h3 := hb 3
        rcases hi_0_or with h | h <;> rw [h] <;>
          (rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
            rcases hs₃ with rfl | rfl <;> omega)
    have hsum_le : ∑ x ∈ elsholtzCone4,
          (c x : ℤ) * (s₁ * x i.castSucc + s₂ * x j.castSucc + s₃ * x 3) ≤ (m : ℤ) * 2 := by
      calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₁ * x i.castSucc + s₂ * x j.castSucc + s₃ * x 3)
          ≤ ∑ x ∈ elsholtzCone4, (c x : ℤ) * 2 :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (hx_bd x hx) (Int.natCast_nonneg _)
        _ = (m : ℤ) * 2 := by rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum]
    have hi := congrFun hy_sum i.castSucc
    have hj := congrFun hy_sum j.castSucc
    have h3 := congrFun hy_sum 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi hj h3
    have hcomb : ∑ x ∈ elsholtzCone4,
          (c x : ℤ) * (s₁ * x i.castSucc + s₂ * x j.castSucc + s₃ * x 3) =
        (m : ℤ) * (s₁ * y i.castSucc + s₂ * y j.castSucc + s₃ * y 3) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hmi : ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₁ * x i.castSucc) =
          (m : ℤ) * (s₁ * y i.castSucc) := by
        calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₁ * x i.castSucc)
            = s₁ * ∑ x ∈ elsholtzCone4, (c x : ℤ) * x i.castSucc := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (m : ℤ) * (s₁ * y i.castSucc) := by rw [hi]; ring
      have hmj : ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₂ * x j.castSucc) =
          (m : ℤ) * (s₂ * y j.castSucc) := by
        calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₂ * x j.castSucc)
            = s₂ * ∑ x ∈ elsholtzCone4, (c x : ℤ) * x j.castSucc := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (m : ℤ) * (s₂ * y j.castSucc) := by rw [hj]; ring
      have hm3 : ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₃ * x 3) =
          (m : ℤ) * (s₃ * y 3) := by
        calc ∑ x ∈ elsholtzCone4, (c x : ℤ) * (s₃ * x 3)
            = s₃ * ∑ x ∈ elsholtzCone4, (c x : ℤ) * x 3 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (m : ℤ) * (s₃ * y 3) := by rw [h3]; ring
      rw [hmi, hmj, hm3]
    rw [hcomb] at hsum_le
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  have hy_in_or_axis : y ∈ elsholtzCone4 ∨
      ∃ (k : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧ y k.castSucc = s ∧
        (∀ j : Fin 3, j ≠ k → y j.castSucc = 0) ∧ y 3 = 0 := by
    have b0 := hy_bounds 0; have b1 := hy_bounds 1; have b2 := hy_bounds 2; have b3 := hy_bounds 3
    have h01_p : ∀ s₁ s₂ s₃ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        (s₃ = 1 ∨ s₃ = -1) → s₁ * y 0 + s₂ * y 1 + s₃ * y 3 ≤ 2 := htri_bd 0 1 (by decide)
    have h02_p : ∀ s₁ s₂ s₃ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        (s₃ = 1 ∨ s₃ = -1) → s₁ * y 0 + s₂ * y 2 + s₃ * y 3 ≤ 2 := htri_bd 0 2 (by decide)
    have h12_p : ∀ s₁ s₂ s₃ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        (s₃ = 1 ∨ s₃ = -1) → s₁ * y 1 + s₂ * y 2 + s₃ * y 3 ≤ 2 := htri_bd 1 2 (by decide)
    rcases b0 with ⟨b0l, b0u⟩; rcases b1 with ⟨b1l, b1u⟩
    rcases b2 with ⟨b2l, b2u⟩; rcases b3 with ⟨b3l, b3u⟩
    have hy3_pm : ∀ (s₃ : ℤ), y 3 = s₃ → (s₃ = -1 ∨ s₃ = 1) →
        y ∈ elsholtzCone4 := fun s₃ hy3 hs3 ↦ by
      rw [mem_elsholtzCone4]
      refine ⟨fun i ↦ ?_, fun h ↦ by
        have h3z : y 3 = 0 := by simpa using congrFun h 3
        rcases hs3 with rfl | rfl <;> omega, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; have hbi := hy_bounds i; omega
      have h_pair_false : ∀ (a b : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
          1 * a + 1 * b + s₃ * y 3 ≤ 2 → 1 * a + (-1) * b + s₃ * y 3 ≤ 2 →
          (-1) * a + 1 * b + s₃ * y 3 ≤ 2 → (-1) * a + (-1) * b + s₃ * y 3 ≤ 2 → False := by
        intro a b ha hb h1 h2 h3 h4
        rw [hy3] at h1 h2 h3 h4
        rcases hs3 with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          omega
      have h01_s : y 0 = 0 ∨ y 1 = 0 := by
        by_contra h01'; push Not at h01'
        exact h_pair_false (y 0) (y 1) (by omega) (by omega)
          (h01_p 1 1 s₃ (Or.inl rfl) (Or.inl rfl) hs3.symm)
          (h01_p 1 (-1) s₃ (Or.inl rfl) (Or.inr rfl) hs3.symm)
          (h01_p (-1) 1 s₃ (Or.inr rfl) (Or.inl rfl) hs3.symm)
          (h01_p (-1) (-1) s₃ (Or.inr rfl) (Or.inr rfl) hs3.symm)
      have h02_s : y 0 = 0 ∨ y 2 = 0 := by
        by_contra h02'; push Not at h02'
        exact h_pair_false (y 0) (y 2) (by omega) (by omega)
          (h02_p 1 1 s₃ (Or.inl rfl) (Or.inl rfl) hs3.symm)
          (h02_p 1 (-1) s₃ (Or.inl rfl) (Or.inr rfl) hs3.symm)
          (h02_p (-1) 1 s₃ (Or.inr rfl) (Or.inl rfl) hs3.symm)
          (h02_p (-1) (-1) s₃ (Or.inr rfl) (Or.inr rfl) hs3.symm)
      have h12_s : y 1 = 0 ∨ y 2 = 0 := by
        by_contra h12'; push Not at h12'
        exact h_pair_false (y 1) (y 2) (by omega) (by omega)
          (h12_p 1 1 s₃ (Or.inl rfl) (Or.inl rfl) hs3.symm)
          (h12_p 1 (-1) s₃ (Or.inl rfl) (Or.inr rfl) hs3.symm)
          (h12_p (-1) 1 s₃ (Or.inr rfl) (Or.inl rfl) hs3.symm)
          (h12_p (-1) (-1) s₃ (Or.inr rfl) (Or.inr rfl) hs3.symm)
      rcases h01_s with h0z | h1z
      · rcases h12_s with h1z | h2z
        · have hy2' : y 2 = 1 ∨ y 2 = -1 := by
            have : y 2 ≠ 0 := fun h ↦ hodd_sum ⟨0, by omega⟩
            omega
          rcases hy2' with h | h <;> rcases hs3 with rfl | rfl <;> simp [h0z, h1z, h, hy3]
        · have hy1' : y 1 = 1 ∨ y 1 = -1 := by
            have : y 1 ≠ 0 := fun h ↦ hodd_sum ⟨0, by omega⟩
            omega
          rcases hy1' with h | h <;> rcases hs3 with rfl | rfl <;> simp [h0z, h, h2z, hy3]
      · rcases h02_s with h0z | h2z
        · have hy2' : y 2 = 1 ∨ y 2 = -1 := by
            have : y 2 ≠ 0 := fun h ↦ hodd_sum ⟨0, by omega⟩
            omega
          rcases hy2' with h | h <;> rcases hs3 with rfl | rfl <;> simp [h0z, h1z, h, hy3]
        · have hy0' : y 0 = 1 ∨ y 0 = -1 := by
            have : y 0 ≠ 0 := fun h ↦ hodd_sum ⟨0, by omega⟩
            omega
          rcases hy0' with h | h <;> rcases hs3 with rfl | rfl <;> simp [h, h1z, h2z, hy3]
    have hy3_cases : y 3 = -1 ∨ y 3 = 0 ∨ y 3 = 1 := by omega
    rcases hy3_cases with y3 | y3 | y3
    · exact Or.inl (hy3_pm (-1) y3 (Or.inl rfl))
    · by_cases h00 : y 0 = 0
      · by_cases h10 : y 1 = 0
        · have hy2_ne : y 2 = 1 ∨ y 2 = -1 := by
            have : y 2 ≠ 0 := fun h ↦ hodd_sum ⟨0, by omega⟩
            omega
          right; refine ⟨2, y 2, hy2_ne, rfl, fun j hj ↦ ?_, y3⟩
          fin_cases j
          · exact h00
          · exact h10
          · exact absurd rfl hj
        · have hy1_ne : y 1 = 1 ∨ y 1 = -1 := by omega
          by_cases h20 : y 2 = 0
          · right; refine ⟨1, y 1, hy1_ne, rfl, fun j hj ↦ ?_, y3⟩
            fin_cases j
            · exact h00
            · exact absurd rfl hj
            · exact h20
          · have hy2_ne : y 2 = 1 ∨ y 2 = -1 := by omega
            exfalso
            rcases hy1_ne with h1' | h1' <;> rcases hy2_ne with h2' | h2'
            · exact hodd_sum ⟨1, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨-1, by omega⟩
      · have hy0_ne : y 0 = 1 ∨ y 0 = -1 := by omega
        by_cases h10 : y 1 = 0
        · by_cases h20 : y 2 = 0
          · right; refine ⟨0, y 0, hy0_ne, rfl, fun j hj ↦ ?_, y3⟩
            fin_cases j
            · exact absurd rfl hj
            · exact h10
            · exact h20
          · have hy2_ne : y 2 = 1 ∨ y 2 = -1 := by omega
            exfalso
            rcases hy0_ne with h0' | h0' <;> rcases hy2_ne with h2' | h2'
            · exact hodd_sum ⟨1, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨-1, by omega⟩
        · by_cases h20 : y 2 = 0
          · have hy1_ne : y 1 = 1 ∨ y 1 = -1 := by omega
            exfalso
            rcases hy0_ne with h0' | h0' <;> rcases hy1_ne with h1' | h1'
            · exact hodd_sum ⟨1, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨0, by omega⟩
            · exact hodd_sum ⟨-1, by omega⟩
          · left; rw [mem_elsholtzCone4]
            refine ⟨fun i ↦ ?_, fun h ↦ h00 (congrFun h 0), ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]; have hbi := hy_bounds i; omega
            have hy1_ne : y 1 = 1 ∨ y 1 = -1 := by omega
            have hy2_ne : y 2 = 1 ∨ y 2 = -1 := by omega
            rcases hy0_ne with h0' | h0' <;> rcases hy1_ne with h1' | h1' <;>
              rcases hy2_ne with h2' | h2' <;> simp [h0', h1', h2', y3]
    · exact Or.inl (hy3_pm 1 y3 (Or.inr rfl))
  rcases hy_in_or_axis with hyV | ⟨k, s, hs, hyk, hy_other, hy3⟩
  · exact not_sum_eq_smul_of_unique_max (by omega) hyV hc_le hc_sum hy_sum
      (linForm4 (y 0) (y 1) (y 2) (y 3)) (fun x hx ↦ (elsholtzCone4_dot_unique hx hyV).1)
      (fun x hx ↦ (elsholtzCone4_dot_unique hx hyV).2)
  · exact elsholtzCone4_axis_elim hodd hc_sum hy_sum hs hyk hy_other hy3

/-- The `40`-point set `{0, 1} × V_4 ⊆ Fin 5 → ℤ`. -/
def elsholtzCone5 : Finset (Fin 5 → ℤ) :=
  (({(0 : ℤ), 1} : Finset ℤ) ×ˢ elsholtzCone4).image fun p ↦ Fin.cons p.1 p.2

theorem elsholtzCone5_def :
    elsholtzCone5 =
      ((({(0 : ℤ), 1} : Finset ℤ) ×ˢ elsholtzCone4).image fun p ↦ Fin.cons p.1 p.2) :=
  rfl

@[simp, grind =]
theorem mem_elsholtzCone5 {w : Fin 5 → ℤ} :
    w ∈ elsholtzCone5 ↔ (w 0 = 0 ∨ w 0 = 1) ∧ Fin.tail w ∈ elsholtzCone4 := by
  simp only [elsholtzCone5_def, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, v, ⟨ha, hv⟩, rfl⟩
    exact ⟨ha, by simpa using hv⟩
  · rintro ⟨h0, hv⟩
    exact ⟨w 0, Fin.tail w, ⟨h0, hv⟩, Fin.cons_self_tail w⟩

/-- `elsholtzCone5` has cardinality `40`. -/
@[simp]
theorem card_elsholtzCone5 : elsholtzCone5.card = 40 := by
  rw [elsholtzCone5_def, Finset.card_image_of_injective _ fun p q h ↦
    Prod.ext (by simpa using congrFun h 0) (by ext i; simpa using congrFun h i.succ)]
  rw [Finset.card_product, Finset.card_pair (by decide), card_elsholtzCone4]

/-- For every `m ≥ 3`, the reduction of `elsholtzCone5` modulo `m` has cardinality `40`. -/
theorem elsholtzCone5_card_image {m : ℕ} (hm : 3 ≤ m) :
    (elsholtzCone5.image (fun w i ↦ (w i : ZMod m))).card = 40 := by
  have : NeZero m := ⟨by omega⟩
  have hinj : Set.InjOn (fun (w : Fin 5 → ℤ) (i : Fin 5) ↦ (w i : ZMod m)) elsholtzCone5 := by
    intro u hu v hv huv
    rcases mem_elsholtzCone5.mp hu with ⟨hu0, hut⟩
    rcases mem_elsholtzCone5.mp hv with ⟨hv0, hvt⟩
    have h0 : u 0 = v 0 := by
      have hu0' : (u 0 : ZMod m) = (v 0 : ZMod m) := congrFun huv 0
      have h01_ne : (0 : ZMod m) ≠ 1 := fun h ↦ by
        have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h.symm)
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      rcases hu0 with h | h <;> rcases hv0 with h' | h'
      · exact h.trans h'.symm
      · exfalso; simp only [h, h', Int.cast_zero, Int.cast_one] at hu0'; exact h01_ne hu0'
      · exfalso; simp only [h, h', Int.cast_zero, Int.cast_one] at hu0'; exact h01_ne hu0'.symm
      · exact h.trans h'.symm
    have ht : Fin.tail u = Fin.tail v :=
      elsholtzCone4_injOn m hm hut hvt (funext fun i ↦ congrFun huv i.succ)
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h0, ht]
  rw [Finset.card_image_of_injOn hinj, card_elsholtzCone5]

/-- For every odd `m ≥ 3`, `elsholtzCone5` reduced modulo `m` has no `m`-term zero-sum multiset
with multiplicities at most `m - 1`. -/
theorem elsholtzCone5_good {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∀ S : Multiset (Fin 5 → ZMod m),
      (∀ w ∈ S, w ∈ elsholtzCone5.image (fun x i ↦ (x i : ZMod m))) →
      (∀ w, S.count w ≤ m - 1) → S.card = m → S.sum ≠ 0 := by
  intro S hmem hcnt hcard
  let A₁ : Finset (ZMod m) := {(0 : ZMod m), 1}
  let A₂ : Finset (Fin 4 → ZMod m) := elsholtzCone4.image fun v i ↦ (v i : ZMod m)
  have himg : elsholtzCone5.image (fun x i ↦ (x i : ZMod m)) =
      (A₁ ×ˢ A₂).image fun p ↦ Fin.cons p.1 p.2 := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, mem_elsholtzCone5, A₁, A₂]
    constructor
    · rintro ⟨x, ⟨hx0, hxt⟩, rfl⟩
      refine ⟨(x 0 : ZMod m), (fun i ↦ (Fin.tail x i : ZMod m)),
        ⟨by rcases hx0 with h | h <;> simp [h], Fin.tail x, hxt, rfl⟩, ?_⟩
      ext j; induction j using Fin.cases <;> simp [Fin.tail]
    · rintro ⟨a, v, ⟨ha, u, hu, rfl⟩, rfl⟩
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · refine ⟨Fin.cons 0 u, ⟨Or.inl rfl, by simpa using hu⟩, ?_⟩
        ext j; induction j using Fin.cases <;> simp
      · obtain rfl := Finset.mem_singleton.mp ha1
        refine ⟨Fin.cons 1 u, ⟨Or.inr rfl, by simpa using hu⟩, ?_⟩
        ext j; induction j using Fin.cases <;> simp
  rw [himg] at hmem
  exact multiset_cons_good (by omega) A₁ (zmod_binary_good (by omega))
    A₂ (elsholtzCone4_good hm hodd) S hmem hcnt hcard

end ElsholtzCone

/-! ### 3. Bridge to `Finset.IsCapSet`, `M_m(r)` / `N_m(r)`, and Zero-Sum Constants -/

end Finset

section CapSetBridge

namespace Finset

/-- A finite subset `T ⊆ Fin r → ZMod 3` is `3`-good if and only if it is a cap set. -/
theorem isMGood_three_iff_isCapSet {r : ℕ} (T : Finset (Fin r → ZMod 3)) :
    T.IsMGood ↔ T.IsCapSet := by
  classical
  have h3x : ∀ u : Fin r → ZMod 3, u + u + u = 0 := fun u ↦ by
    ext i
    have h3 : (3 : ZMod 3) = 0 := rfl
    calc u i + u i + u i = (3 : ZMod 3) * u i := by ring
      _ = 0 := by rw [h3, zero_mul]
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff, isCapSet_iff]
  constructor
  · intro hno x hx y hy z hz hxyz
    by_contra hnot
    have hxy : x ≠ y := by
      intro h
      subst h
      exact hnot ⟨rfl, (add_left_cancel (hxyz.trans (h3x x).symm)).symm⟩
    have hyz : y ≠ z := by
      intro h
      subst h
      have h1 : x + y = y + y := add_right_cancel (hxyz.trans (h3x y).symm)
      exact hnot ⟨add_right_cancel h1, rfl⟩
    have hxz : x ≠ z := by
      intro h
      subst h
      have hyx : y = x := add_left_cancel (add_right_cancel (hxyz.trans (h3x x).symm))
      exact hnot ⟨hyx.symm, hyx⟩
    let W : Multiset (Fin r → ZMod 3) := {x, y, z}
    have hnd : W.Nodup := by
      simp [W, Multiset.insert_eq_cons, hxy, hxz, hyz]
    refine hno ⟨W, ?_, by simp [W], ?_⟩
    · rw [le_repeatElem_iff]
      refine ⟨fun w hw ↦ ?_,
        fun w ↦ (Multiset.nodup_iff_count_le_one.mp hnd w).trans (by decide)⟩
      simp only [W, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · simp only [W, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      simpa [add_assoc] using hxyz
  · rintro hcap ⟨W, hWle, hWc, hWsum⟩
    rw [le_repeatElem_iff] at hWle
    obtain ⟨l, rfl⟩ := Quot.exists_rep W
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩
    · simp at hWc
    · simp at hWc
    · simp at hWc
    · have hx : x ∈ T := hWle.1 x (by simp)
      have hy : y ∈ T := hWle.1 y (by simp)
      have hz : z ∈ T := hWle.1 z (by simp)
      have hsum : x + y + z = 0 := by simpa [add_assoc] using hWsum
      obtain ⟨rfl, rfl⟩ := hcap x hx y hy z hz hsum
      have hcnt := hWle.2 x
      simp at hcnt
    · simp at hWc

/-- For every odd `m ≥ 3`, the reduction of `elsholtzSet3` modulo `m` is `m`-good. -/
theorem isMGood_elsholtzSet3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (elsholtzSet3.image (fun x i ↦ (x i : ZMod m))).IsMGood := by
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨S, hSle, hScard, hSsum⟩
  rw [le_repeatElem_iff] at hSle
  exact elsholtzSet3_good hm hodd S hSle.1 hSle.2 hScard hSsum

/-- For every odd `m ≥ 3`, the reduction of `elsholtzCone4` modulo `m` is `m`-good. -/
theorem isMGood_elsholtzCone4 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (elsholtzCone4.image (fun x i ↦ (x i : ZMod m))).IsMGood := by
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨S, hSle, hScard, hSsum⟩
  rw [le_repeatElem_iff] at hSle
  exact elsholtzCone4_good hm hodd S hSle.1 hSle.2 hScard hSsum

/-- For every odd `m ≥ 3`, the reduction of `elsholtzCone5` modulo `m` is `m`-good. -/
theorem isMGood_elsholtzCone5 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (elsholtzCone5.image (fun x i ↦ (x i : ZMod m))).IsMGood := by
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨S, hSle, hScard, hSsum⟩
  rw [le_repeatElem_iff] at hSle
  exact elsholtzCone5_good hm hodd S hSle.1 hSle.2 hScard hSsum

end Finset

namespace AddCommGroup

open PaperLib.AddCommGroup

/-- The `3`-good maximum cardinality `M_3(r)` equals the cap-set maximum `a_3(r)`. -/
theorem goodSetMaxCard_three_eq_capSetMaxCard (r : ℕ) :
    goodSetMaxCard 3 r = Finset.capSetMaxCard r := by
  simp_rw [goodSetMaxCard_def, Finset.capSetMaxCard_def, Finset.isMGood_three_iff_isCapSet]

/-- The short `3`-good maximum cardinality `N_3(r)` equals `a_3(r) - 1`. -/
theorem goodShortMaxCard_three_eq_capSetMaxCard_sub_one (r : ℕ) :
    goodShortMaxCard 3 r = Finset.capSetMaxCard r - 1 := by
  rw [goodShortMaxCard_three_eq, goodSetMaxCard_three_eq_capSetMaxCard]

/-- If `3 ∣ m` (`m ≠ 0`), then `M_m(r) ≤ a_3(r)`. -/
theorem goodSetMaxCard_le_capSetMaxCard_of_dvd {m r : ℕ} [NeZero m] (hm : 3 ∣ m) :
    goodSetMaxCard m r ≤ Finset.capSetMaxCard r :=
  (goodSetMaxCard_le_of_dvd hm (by decide)).trans_eq (goodSetMaxCard_three_eq_capSetMaxCard r)

/-- If `3 ∣ m` (`m ≠ 0`), then `N_m(r) ≤ a_3(r) - 1`. -/
theorem goodShortMaxCard_le_capSetMaxCard_sub_one_of_dvd {m r : ℕ} [NeZero m] (hm : 3 ∣ m) :
    goodShortMaxCard m r ≤ Finset.capSetMaxCard r - 1 :=
  (goodShortMaxCard_le_of_dvd hm (by decide)).trans_eq
    (goodShortMaxCard_three_eq_capSetMaxCard_sub_one r)

/-- For every odd `m` divisible by `3`, `M_m(3) = 9`. -/
theorem goodSetMaxCard_three_of_dvd_odd {m : ℕ} (hm3 : 3 ∣ m) (hodd : Odd m) :
    goodSetMaxCard m 3 = 9 := by
  have : NeZero m := ⟨Nat.ne_of_gt hodd.pos⟩
  have hm3_le : 3 ≤ m := Nat.le_of_dvd hodd.pos hm3
  have hub : goodSetMaxCard m 3 ≤ 9 :=
    (goodSetMaxCard_le_capSetMaxCard_of_dvd hm3).trans_eq Finset.capSetMaxCard_three
  have hlb : 9 ≤ goodSetMaxCard m 3 := by
    simpa only [Finset.elsholtzSet3_card_image hm3_le] using
      (Finset.isMGood_elsholtzSet3 hm3_le hodd).le_goodSetMaxCard
  exact le_antisymm hub hlb

/-- For every odd `m` divisible by `3`, `M_m(4) = 20`. -/
theorem goodSetMaxCard_four_of_dvd_odd {m : ℕ} (hm3 : 3 ∣ m) (hodd : Odd m) :
    goodSetMaxCard m 4 = 20 := by
  have : NeZero m := ⟨Nat.ne_of_gt hodd.pos⟩
  have hm3_le : 3 ≤ m := Nat.le_of_dvd hodd.pos hm3
  have hub : goodSetMaxCard m 4 ≤ 20 :=
    (goodSetMaxCard_le_capSetMaxCard_of_dvd hm3).trans_eq Finset.capSetMaxCard_four
  have hlb : 20 ≤ goodSetMaxCard m 4 := by
    simpa only [Finset.elsholtzCone4_card_image hm3_le] using
      (Finset.isMGood_elsholtzCone4 hm3_le hodd).le_goodSetMaxCard
  exact le_antisymm hub hlb

/-- For every odd `m` divisible by `3`, `N_m(3) = 8`. -/
theorem goodShortMaxCard_three_of_dvd_odd {m : ℕ} (hm3 : 3 ∣ m) (hodd : Odd m) :
    goodShortMaxCard m 3 = 8 := by
  have : NeZero m := ⟨Nat.ne_of_gt hodd.pos⟩
  have hub : goodShortMaxCard m 3 ≤ 8 := by
    simpa [Finset.capSetMaxCard_three] using
      goodShortMaxCard_le_capSetMaxCard_sub_one_of_dvd (r := 3) hm3
  have hlb : 8 ≤ goodShortMaxCard m 3 := by
    have h := goodSetMaxCard_sub_one_le_goodShortMaxCard m 3
    rwa [goodSetMaxCard_three_of_dvd_odd hm3 hodd] at h
  exact le_antisymm hub hlb

/-- For every odd `m` divisible by `3`, `N_m(4) = 19`. -/
theorem goodShortMaxCard_four_of_dvd_odd {m : ℕ} (hm3 : 3 ∣ m) (hodd : Odd m) :
    goodShortMaxCard m 4 = 19 := by
  have : NeZero m := ⟨Nat.ne_of_gt hodd.pos⟩
  have hub : goodShortMaxCard m 4 ≤ 19 := by
    simpa [Finset.capSetMaxCard_four] using
      goodShortMaxCard_le_capSetMaxCard_sub_one_of_dvd (r := 4) hm3
  have hlb : 19 ≤ goodShortMaxCard m 4 := by
    have h := goodSetMaxCard_sub_one_le_goodShortMaxCard m 4
    rwa [goodSetMaxCard_four_of_dvd_odd hm3 hodd] at h
  exact le_antisymm hub hlb

/-- Exact Erdős–Ginzburg–Ziv constant `s(C_3^3) = 19`. -/
theorem egzConstant_fin_three_zmod_three : egzConstant (Fin 3 → ZMod 3) = 19 := by
  rw [egzConstant_pi_zmod_three 3, goodSetMaxCard_three_eq_capSetMaxCard,
    Finset.capSetMaxCard_three]

/-- Exact short zero-sum constant `η(C_3^3) = 17`. -/
theorem etaConstant_fin_three_zmod_three : etaConstant (Fin 3 → ZMod 3) = 17 := by
  rw [etaConstant_pi_zmod_three 3, goodShortMaxCard_three_eq_capSetMaxCard_sub_one,
    Finset.capSetMaxCard_three]

/-- Exact Erdős–Ginzburg–Ziv constant `s(C_3^4) = 41`. -/
theorem egzConstant_fin_four_zmod_three : egzConstant (Fin 4 → ZMod 3) = 41 := by
  rw [egzConstant_pi_zmod_three 4, goodSetMaxCard_three_eq_capSetMaxCard,
    Finset.capSetMaxCard_four]

/-- Exact short zero-sum constant `η(C_3^4) = 39`. -/
theorem etaConstant_fin_four_zmod_three : etaConstant (Fin 4 → ZMod 3) = 39 := by
  rw [etaConstant_pi_zmod_three 4, goodShortMaxCard_three_eq_capSetMaxCard_sub_one,
    Finset.capSetMaxCard_four]

end AddCommGroup

end CapSetBridge
