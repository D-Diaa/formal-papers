module

public import PaperLib.NumberTheory.ClassFieldHecke.CubicGeometryCount

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

/-!
# Elementary Cusp Bound and Fixed-Cutoff Davenport–Heilbronn Density

This module establishes the uniform cusp upper bound for binary cubic forms in the fundamental
region and combines it with `CubicGeometryCount.tendsto_symCubicLocalBody_div` to obtain the
full fixed-cutoff Davenport–Heilbronn asymptotic:

1. Elementary cusp bound `card_symCubicPosCusp_le`:
   `#(symCubicPosCusp M N) ≤ 1400 * N / M` uniformly for all `1 ≤ M` and all `N : ℕ`, proved via
   a 2-regime dyadic shell decomposition using the pure ring identities
   `4 A² c = 2 B (2 A b - B a) + (B² - Δ) a` and `(a² d + 2 b³ - 3 a b c)² + a² Δ = 4 A³`.
2. Global linear upper bound `card_symCubicPosSet_le`:
   `#(symCubicPosSet N) ≤ 102000 * N` for all `N : ℕ`.
3. Fixed-cutoff asymptotic `tendsto_symCubicLocalSet_div`:
   `#(symCubicLocalSet Y N) / N → (π² / 12) * ∏_{p ≤ Y} (1 - 1 / p²)²` for all `2 ≤ Y`.

## Main declarations

* `TauCeti.CubicCuspBound.card_symCubicPosCusp_le`
* `TauCeti.CubicCuspBound.card_symCubicPosBody_one_le`
* `TauCeti.CubicCuspBound.card_symCubicPosSet_le`
* `TauCeti.CubicCuspBound.tendsto_symCubicLocalSet_div`
-/

public section

open Filter Set
open scoped BigOperators Real

namespace TauCeti.CubicCuspBound

open TauCeti.CubicTorsionAlgebra TauCeti.CubicTorsionAlgebra.SymCubic
open TauCeti.CubicLocalDensity TauCeti.CubicGeometryCount

/-! ### Part 1: Elementary Counting Helpers and Pure Ring Identities -/

private theorem card_int_Icc_real_le {u v : ℝ} (huv : u ≤ v) :
    {k : ℤ | u ≤ (k : ℝ) ∧ (k : ℝ) ≤ v}.Finite ∧
    ({k : ℤ | u ≤ (k : ℝ) ∧ (k : ℝ) ≤ v}.ncard : ℝ) ≤ v - u + 1 := by
  let a : ℤ := ⌈u⌉
  let b : ℤ := ⌊v⌋
  have hsub : {k : ℤ | u ≤ (k : ℝ) ∧ (k : ℝ) ≤ v} ⊆ (Finset.Icc a b : Set ℤ) := by
    intro k ⟨h1, h2⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  refine ⟨(Finset.Icc a b).finite_toSet.subset hsub, ?_⟩
  have hnc : ({k : ℤ | u ≤ (k : ℝ) ∧ (k : ℝ) ≤ v}.ncard : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    have h1 : {k : ℤ | u ≤ (k : ℝ) ∧ (k : ℝ) ≤ v}.ncard ≤ (Finset.Icc a b).card := by
      have h2 := Set.ncard_le_ncard hsub (Finset.Icc a b).finite_toSet
      rwa [Set.ncard_coe_finset] at h2
    exact_mod_cast h1
  refine hnc.trans ?_
  by_cases hab : a ≤ b
  · have hcard : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ b + 1 - a := by omega
      have hcast : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]; push_cast; ring
    rw [hcard]
    linarith [Int.le_ceil u, Int.floor_le v]
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

private theorem card_int_abs_le {R : ℝ} (hR : 0 ≤ R) :
    {k : ℤ | |(k : ℝ)| ≤ R}.Finite ∧ ({k : ℤ | |(k : ℝ)| ≤ R}.ncard : ℝ) ≤ 2 * R + 1 := by
  have heq : {k : ℤ | |(k : ℝ)| ≤ R} = {k : ℤ | -R ≤ (k : ℝ) ∧ (k : ℝ) ≤ R} := by
    ext k; simp only [Set.mem_ofPred_eq, abs_le]
  rw [heq]
  have h := card_int_Icc_real_le (by linarith : -R ≤ R)
  refine ⟨h.1, h.2.trans_eq (by ring)⟩

private theorem ncard_biUnion_le_sum {α ι : Type*} (I : Finset ι) (F : ι → Set α)
    (hfin : ∀ i ∈ I, (F i).Finite) :
    (⋃ i ∈ I, F i).Finite ∧ ((⋃ i ∈ I, F i).ncard : ℝ) ≤ ∑ i ∈ I, ((F i).ncard : ℝ) := by
  classical
  refine ⟨I.finite_toSet.biUnion hfin, ?_⟩
  have hle : (⋃ i ∈ I, F i).ncard ≤ ∑ i ∈ I, (F i).ncard := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      have hbi : (⋃ i ∈ insert x s, F i) = F x ∪ ⋃ i ∈ s, F i := by ext y; simp
      rw [hbi, Finset.sum_insert hxs]
      exact (Set.ncard_union_le _ _).trans
        (Nat.add_le_add_left (ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)) _)
  exact_mod_cast hle

private theorem ncard_fiber_bound {α β : Type*} {S : Set α} {T : Set β} (proj : α → β)
    (hmap : ∀ x ∈ S, proj x ∈ T) (hT : T.Finite) {B : ℝ} (_hB : 0 ≤ B)
    (hfib : ∀ y ∈ T, ({x ∈ S | proj x = y}).Finite ∧ (({x ∈ S | proj x = y}).ncard : ℝ) ≤ B) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (T.ncard : ℝ) * B := by
  let TF : Finset β := hT.toFinset
  have hsub : S ⊆ ⋃ y ∈ TF, {x ∈ S | proj x = y} := fun x hx ↦
    Set.mem_biUnion (hT.mem_toFinset.mpr (hmap x hx)) ⟨hx, rfl⟩
  have hbi := ncard_biUnion_le_sum TF (fun y ↦ {x ∈ S | proj x = y})
    (fun y hy ↦ (hfib y (hT.mem_toFinset.mp hy)).1)
  refine ⟨hbi.1.subset hsub, ?_⟩
  have h1 : (S.ncard : ℝ) ≤ ((⋃ y ∈ TF, {x ∈ S | proj x = y}).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hbi.1
  have h2 : ∑ y ∈ TF, (({x ∈ S | proj x = y}).ncard : ℝ) ≤ ∑ _y ∈ TF, B :=
    Finset.sum_le_sum fun y hy ↦ (hfib y (hT.mem_toFinset.mp hy)).2
  have hcard : (TF.card : ℝ) = (T.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset TF, Set.Finite.coe_toFinset]
  calc (S.ncard : ℝ) ≤ ∑ y ∈ TF, (({x ∈ S | proj x = y}).ncard : ℝ) := h1.trans hbi.2
    _ ≤ (TF.card : ℝ) * B := by simpa [Finset.sum_const, nsmul_eq_mul] using h2
    _ = (T.ncard : ℝ) * B := by rw [hcard]

private theorem sum_rpow_neg_one_third_le (K : ℕ) :
    ∑ a ∈ Finset.Icc 1 K, ((a : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 3 * (K : ℝ) ^ ((2 : ℝ) / 3) := by
  have hstep : ∀ a : ℕ, 1 ≤ a →
      (a : ℝ) ^ (-(1 : ℝ) / 3) ≤
        3 * ((a : ℝ) ^ ((2 : ℝ) / 3) - ((a - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro a ha
    set x : ℝ := (a : ℝ) ^ ((1 : ℝ) / 3)
    set y : ℝ := ((a - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have hxpos : 0 < x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) _
    have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx3 : x ^ 3 = (a : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a),
        show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hy3 : y ^ 3 = (a : ℝ) - 1 := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        Nat.cast_sub ha, Nat.cast_one]
    have hxy : y ≤ x := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.sub_le a 1) (by norm_num)
    have hx2 : x ^ 2 = (a : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
      congr 1; norm_num
    have hy2 : y ^ 2 = ((a - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; norm_num
    have hinv : (a : ℝ) ^ (-(1 : ℝ) / 3) = x⁻¹ := by
      dsimp only [x]; rw [← Real.rpow_neg (Nat.cast_nonneg a)]; congr 1; ring
    rw [hinv, ← hx2, ← hy2]
    have hcube : (x - y) * (x ^ 2 + x * y + y ^ 2) = 1 := by linarith [hx3, hy3]
    have hquad : x ^ 2 + x * y + y ^ 2 ≤ 3 * x * (x + y) := by nlinarith
    have hmul : (x - y) * (x ^ 2 + x * y + y ^ 2) ≤ (x - y) * (3 * x * (x + y)) :=
      mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hxy)
    have h1 : 1 ≤ 3 * x * (x ^ 2 - y ^ 2) := by
      linarith [show (x - y) * (3 * x * (x + y)) = 3 * x * (x ^ 2 - y ^ 2) by ring]
    rw [inv_le_iff_one_le_mul₀' hxpos]
    linarith
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hs := hstep (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hs
    linarith

/-- Pure ring identity for `c`: `4 A² c = 2 B (2 A b - B a) + (B² - Δ) a`. -/
private theorem ring_id_c (v : SymCubic ℝ) :
    4 * v.hessianForm.a ^ 2 * v.c =
      2 * v.hessianForm.b * (2 * v.hessianForm.a * v.b - v.hessianForm.b * v.a) +
        (v.hessianForm.b ^ 2 - v.cubicDisc) * v.a := by
  rw [cubicDisc_eq_four_mul_sub_sq, hessianForm_a, hessianForm_b, hessianForm_c]
  ring

/-- Pure ring identity for `d`: `(a² d + 2 b³ - 3 a b c)² + a² Δ = 4 A³`. -/
private theorem ring_id_d (v : SymCubic ℝ) :
    (v.a ^ 2 * v.d + 2 * v.b ^ 3 - 3 * v.a * v.b * v.c) ^ 2 + v.a ^ 2 * v.cubicDisc =
      4 * v.hessianForm.a ^ 3 := by
  rw [cubicDisc_eq, hessianForm_a]
  ring

/-! ### Part 2: Pointwise Cusp Inequalities and Two-Regime Fiber Bounds -/

private theorem cusp_basic_bounds {M N : ℕ} (hM : 1 ≤ M) {v : SymCubic ℤ}
    (hv : v ∈ symCubicPosCusp M N) :
    let vr : SymCubic ℝ := v.map (Int.castRingHom ℝ)
    let A := vr.hessianForm.a
    0 < A ∧
    (M : ℝ) ^ 2 * (v.a : ℝ) ^ 2 < A ∧
    4 * (M : ℝ) ^ 2 * A ^ 2 < (N : ℝ) ∧
    4 * (M : ℝ) ^ 6 * (v.a : ℝ) ^ 4 < (N : ℝ) ∧
    |(v.b : ℝ)| ≤ (3 / 2 : ℝ) * Real.sqrt A ∧
    |(v.c : ℝ)| ≤ Real.sqrt A + (N : ℝ) * (v.a : ℝ) / (4 * A ^ 2) := by
  obtain ⟨⟨ha, hred, hΔ0, hΔN⟩, hΔM⟩ := hv
  rw [isReducedForm_iff] at hred
  set vr : SymCubic ℝ := v.map (Int.castRingHom ℝ)
  set A := vr.hessianForm.a
  set B := vr.hessianForm.b
  set C := vr.hessianForm.c
  set Δ := vr.cubicDisc
  have haR : (0 : ℝ) < (v.a : ℝ) := Int.cast_pos.mpr ha
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hAcast : A = (v.hessianForm.a : ℝ) := by
    simp [A, vr, hessianForm_a]
  have hBcast : B = (v.hessianForm.b : ℝ) := by
    simp [B, vr, hessianForm_b]
  have hCcast : C = (v.hessianForm.c : ℝ) := by
    simp [C, vr, hessianForm_c]
  have hΔcast : Δ = (v.cubicDisc : ℝ) := by
    simp [Δ, vr, cubicDisc_map]
  have hBA : |B| ≤ A := by rw [hAcast, hBcast]; exact_mod_cast hred.1
  have hΔpos : 0 < Δ := by rw [hΔcast]; exact Int.cast_pos.mpr hΔ0
  have hΔltN : Δ < (N : ℝ) := by rw [hΔcast]; exact_mod_cast hΔN
  have hΔgtM : 4 * (M : ℝ) ^ 2 * A ^ 2 < Δ := by
    rw [hΔcast, hAcast]; exact_mod_cast hΔM
  have hApos : 0 < A := by
    have hA0 : 0 ≤ A := le_trans (abs_nonneg B) hBA
    rcases eq_or_lt_of_le hA0 with h0 | hpos
    · have hB0 : B = 0 := abs_eq_zero.mp (le_antisymm (h0 ▸ hBA) (abs_nonneg B))
      have hΔeq := cubicDisc_eq_four_mul_sub_sq vr
      change Δ = 4 * A * C - B ^ 2 at hΔeq
      rw [← h0, hB0] at hΔeq; linarith
    · exact hpos
  have hsyz := four_mul_hessian_a_cube vr
  have hMa : (M : ℝ) ^ 2 * (v.a : ℝ) ^ 2 < A := by
    have h1 : Δ * (v.a : ℝ) ^ 2 ≤ 4 * A ^ 3 := by
      have : vr.a = (v.a : ℝ) := by simp [vr]
      rw [this] at hsyz
      change 4 * A ^ 3 = (2 * A * vr.b - B * (v.a : ℝ)) ^ 2 + Δ * (v.a : ℝ) ^ 2 at hsyz
      linarith [sq_nonneg (2 * A * vr.b - B * (v.a : ℝ))]
    have h2 : 4 * (M : ℝ) ^ 2 * A ^ 2 * (v.a : ℝ) ^ 2 < 4 * A ^ 3 := by
      have hmul : 4 * (M : ℝ) ^ 2 * A ^ 2 * (v.a : ℝ) ^ 2 < Δ * (v.a : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hΔgtM (sq_pos_of_pos haR)
      linarith
    have h3 : 4 * A ^ 2 * ((M : ℝ) ^ 2 * (v.a : ℝ) ^ 2) < 4 * A ^ 2 * A := by
      linarith [show 4 * A ^ 2 * ((M : ℝ) ^ 2 * (v.a : ℝ) ^ 2) =
        4 * (M : ℝ) ^ 2 * A ^ 2 * (v.a : ℝ) ^ 2 by ring,
        show 4 * A ^ 2 * A = 4 * A ^ 3 by ring]
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hM2A2 : 4 * (M : ℝ) ^ 2 * A ^ 2 < (N : ℝ) := lt_trans hΔgtM hΔltN
  have hM6a4 : 4 * (M : ℝ) ^ 6 * (v.a : ℝ) ^ 4 < (N : ℝ) := by
    have h1 : ((M : ℝ) ^ 2 * (v.a : ℝ) ^ 2) ^ 2 < A ^ 2 :=
      pow_lt_pow_left₀ hMa (by positivity) two_ne_zero
    have h2 : 4 * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (v.a : ℝ) ^ 2) ^ 2 < 4 * (M : ℝ) ^ 2 * A ^ 2 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    linarith [show 4 * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (v.a : ℝ) ^ 2) ^ 2 =
      4 * (M : ℝ) ^ 6 * (v.a : ℝ) ^ 4 by ring]
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR
  have ha_le_sqA : (v.a : ℝ) ≤ Real.sqrt A := by
    have h1 : (v.a : ℝ) ^ 2 ≤ A := by
      have : (v.a : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (v.a : ℝ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg (v.a : ℝ)) hM2
      linarith
    exact Real.le_sqrt_of_sq_le h1
  have hXabs : |2 * A * (v.b : ℝ) - B * (v.a : ℝ)| ≤ 2 * A * Real.sqrt A := by
    have hX2 : (2 * A * (v.b : ℝ) - B * (v.a : ℝ)) ^ 2 ≤ (2 * A * Real.sqrt A) ^ 2 := by
      have hae : vr.a = (v.a : ℝ) := by simp [vr]
      have hbe : vr.b = (v.b : ℝ) := by simp [vr]
      rw [hae, hbe] at hsyz
      change 4 * A ^ 3 = (2 * A * (v.b : ℝ) - B * (v.a : ℝ)) ^ 2 + Δ * (v.a : ℝ) ^ 2 at hsyz
      have hsq : (2 * A * Real.sqrt A) ^ 2 = 4 * A ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hApos.le]; ring
      have hΔa : 0 ≤ Δ * (v.a : ℝ) ^ 2 := by positivity
      linarith
    have := sq_le_sq.mp hX2
    rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * A * Real.sqrt A)] at this
  have hb_bound : |(v.b : ℝ)| ≤ (3 / 2 : ℝ) * Real.sqrt A := by
    have hBa : |B * (v.a : ℝ)| ≤ A * Real.sqrt A := by
      rw [abs_mul, abs_of_pos haR]
      exact mul_le_mul hBA ha_le_sqA haR.le hApos.le
    have h2Ab : |2 * A * (v.b : ℝ)| ≤ 3 * A * Real.sqrt A := by
      have htri := abs_add_le (2 * A * (v.b : ℝ) - B * (v.a : ℝ)) (B * (v.a : ℝ))
      simpa only [sub_add_cancel] using htri.trans (by linarith)
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * A)] at h2Ab
    have hmul : 2 * A * |(v.b : ℝ)| ≤ 2 * A * ((3 / 2 : ℝ) * Real.sqrt A) := by
      linarith [show 2 * A * ((3 / 2 : ℝ) * Real.sqrt A) = 3 * A * Real.sqrt A by ring]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hc_bound : |(v.c : ℝ)| ≤ Real.sqrt A + (N : ℝ) * (v.a : ℝ) / (4 * A ^ 2) := by
    have hrc := ring_id_c vr
    have hae : vr.a = (v.a : ℝ) := by simp [vr]
    have hbe : vr.b = (v.b : ℝ) := by simp [vr]
    have hce : vr.c = (v.c : ℝ) := by simp [vr]
    rw [hae, hbe, hce] at hrc
    change 4 * A ^ 2 * (v.c : ℝ) =
      2 * B * (2 * A * (v.b : ℝ) - B * (v.a : ℝ)) + (B ^ 2 - Δ) * (v.a : ℝ) at hrc
    have hB2 : B ^ 2 ≤ A ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hApos]; exact hBA)
    have hB2ltΔ : B ^ 2 < Δ := by
      have : A ^ 2 ≤ 4 * (M : ℝ) ^ 2 * A ^ 2 := by
        have h4M2 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by linarith
        exact le_mul_of_one_le_left (sq_nonneg A) h4M2
      linarith
    have hΔB : |B ^ 2 - Δ| ≤ (N : ℝ) := by
      rw [abs_of_neg (by linarith)]; linarith [sq_nonneg B]
    have h4A2c : 4 * A ^ 2 * |(v.c : ℝ)| ≤ 4 * A ^ 2 * Real.sqrt A + (N : ℝ) * (v.a : ℝ) := by
      have h1 : |4 * A ^ 2 * (v.c : ℝ)| = 4 * A ^ 2 * |(v.c : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [← h1, hrc]
      have htri := abs_add_le (2 * B * (2 * A * (v.b : ℝ) - B * (v.a : ℝ)))
        ((B ^ 2 - Δ) * (v.a : ℝ))
      have hterm1 : |2 * B * (2 * A * (v.b : ℝ) - B * (v.a : ℝ))| ≤ 4 * A ^ 2 * Real.sqrt A := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |B| * |2 * A * (v.b : ℝ) - B * (v.a : ℝ)|
            ≤ 2 * A * (2 * A * Real.sqrt A) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hBA (by norm_num)) hXabs (abs_nonneg _)
                (by positivity)
          _ = 4 * A ^ 2 * Real.sqrt A := by ring
      have hterm2 : |(B ^ 2 - Δ) * (v.a : ℝ)| ≤ (N : ℝ) * (v.a : ℝ) := by
        rw [abs_mul, abs_of_pos haR]
        exact mul_le_mul_of_nonneg_right hΔB haR.le
      linarith
    have hpos4A2 : 0 < 4 * A ^ 2 := by positivity
    have hdiv := (le_div_iff₀' hpos4A2).mpr h4A2c
    refine hdiv.trans_eq ?_
    field_simp [hApos.ne']
  exact ⟨hApos, hMa, hM2A2, hM6a4, hb_bound, hc_bound⟩

/-- Given `a, b, c : ℤ` with `0 < a`, bound `#d` in `{v | v.a = a, v.b = b, v.c = c, |B| ≤ A < U}`
by `2 * U / a + 1`. -/
private theorem card_d_from_B {a b c : ℤ} (ha : 0 < a) {U : ℝ} (hU : 0 ≤ U) :
    let S : Set (SymCubic ℤ) :=
      {v | v.a = a ∧ v.b = b ∧ v.c = c ∧ |(v.hessianForm.b : ℝ)| ≤ U}
    S.Finite ∧ (S.ncard : ℝ) ≤ 2 * U / (a : ℝ) + 1 := by
  intro S
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  let I : Set ℤ := {d | ((b * c : ℤ) - U) / (a : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ ((b * c : ℤ) + U) / (a : ℝ)}
  have hI := card_int_Icc_real_le
    (div_le_div_of_nonneg_right (by linarith : ((b * c : ℤ) : ℝ) - U ≤ ((b * c : ℤ) : ℝ) + U)
      haR.le)
  have hmap : ∀ v ∈ S, v.d ∈ I := fun v ⟨hva, hvb, hvc, hB⟩ ↦ by
    have hBeq : (v.hessianForm.b : ℝ) = ((b * c : ℤ) : ℝ) - (a : ℝ) * (v.d : ℝ) := by
      simp [hessianForm_b, hva, hvb, hvc]
    rw [hBeq, abs_le] at hB
    exact ⟨(div_le_iff₀ haR).mpr (by linarith), (le_div_iff₀ haR).mpr (by linarith)⟩
  have hinj : Set.InjOn SymCubic.d S := fun v₁ hv₁ v₂ hv₂ hd ↦ by
    ext
    · exact hv₁.1.trans hv₂.1.symm
    · exact hv₁.2.1.trans hv₂.2.1.symm
    · exact hv₁.2.2.1.trans hv₂.2.2.1.symm
    · exact hd
  have hfin : S.Finite :=
    Set.Finite.of_finite_image (hI.1.subset (fun d ⟨v, hv, hd⟩ ↦ hd ▸ hmap v hv)) hinj
  refine ⟨hfin, ?_⟩
  have hnc : (S.ncard : ℝ) ≤ (I.ncard : ℝ) := by
    have h1 : (SymCubic.d '' S).ncard = S.ncard := (Set.ncard_image_iff hfin).mpr hinj
    have h2 : (SymCubic.d '' S).ncard ≤ I.ncard :=
      Set.ncard_le_ncard (fun d ⟨v, hv, hd⟩ ↦ hd ▸ hmap v hv) hI.1
    exact_mod_cast h1.symm.le.trans h2
  refine hnc.trans (hI.2.trans_eq ?_)
  field_simp [haR.ne']
  ring

/-- Given `a, b, c : ℤ` with `0 < a`, `A₀ ≤ A`, `4 A³ > N a²`, and `4 A₀² < N`, bound `#d` via
`4 A³ - N a² < X² < 4 A³` by `2 * N / A₀^(3/2)`. -/
private theorem card_d_from_disc {a b c : ℤ} {N : ℕ} (ha : 0 < a) (hN : 1 ≤ N) {A₀ : ℝ}
    (hA₀pos : 0 < A₀) (hA₀_le : A₀ ≤ ((b ^ 2 - a * c : ℤ) : ℝ))
    (h4A3 : (N : ℝ) * (a : ℝ) ^ 2 < 4 * ((b ^ 2 - a * c : ℤ) : ℝ) ^ 3)
    (h4A02 : 4 * A₀ ^ 2 < (N : ℝ)) :
    let S : Set (SymCubic ℤ) :=
      {v | v.a = a ∧ v.b = b ∧ v.c = c ∧ 0 < v.cubicDisc ∧ v.cubicDisc < (N : ℤ)}
    S.Finite ∧ (S.ncard : ℝ) ≤ 2 * (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2)) := by
  intro S
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set A : ℝ := ((b ^ 2 - a * c : ℤ) : ℝ)
  have hApos : 0 < A := lt_of_lt_of_le hA₀pos hA₀_le
  set t₀ : ℝ := 3 * (a : ℝ) * (b : ℝ) * (c : ℝ) - 2 * (b : ℝ) ^ 3
  set R₁ : ℝ := Real.sqrt (4 * A ^ 3 - (N : ℝ) * (a : ℝ) ^ 2)
  set R₂ : ℝ := Real.sqrt (4 * A ^ 3)
  have hR1leR2 : R₁ ≤ R₂ := Real.sqrt_le_sqrt (by nlinarith)
  have hR2pos : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
  let Ipos : Set ℤ := {d | (t₀ + R₁) / (a : ℝ) ^ 2 ≤ (d : ℝ) ∧
    (d : ℝ) ≤ (t₀ + R₂) / (a : ℝ) ^ 2}
  let Ineg : Set ℤ := {d | (t₀ - R₂) / (a : ℝ) ^ 2 ≤ (d : ℝ) ∧
    (d : ℝ) ≤ (t₀ - R₁) / (a : ℝ) ^ 2}
  have hIpos := card_int_Icc_real_le
    (u := (t₀ + R₁) / (a : ℝ) ^ 2) (v := (t₀ + R₂) / (a : ℝ) ^ 2)
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hIneg := card_int_Icc_real_le
    (u := (t₀ - R₂) / (a : ℝ) ^ 2) (v := (t₀ - R₁) / (a : ℝ) ^ 2)
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hmap : ∀ v ∈ S, v.d ∈ Ipos ∪ Ineg := fun v ⟨hva, hvb, hvc, hΔ0, hΔN⟩ ↦ by
    set vr : SymCubic ℝ := v.map (Int.castRingHom ℝ)
    have hrid := ring_id_d vr
    have havr : vr.a = (a : ℝ) := by simp [vr, hva]
    have hAvr : vr.hessianForm.a = A := by simp [vr, A, hessianForm_a, hva, hvb, hvc]
    have hΔvr : vr.cubicDisc = (v.cubicDisc : ℝ) := by simp [vr, cubicDisc_map]
    set X : ℝ := (a : ℝ) ^ 2 * (v.d : ℝ) - t₀
    have hXeq : vr.a ^ 2 * vr.d + 2 * vr.b ^ 3 - 3 * vr.a * vr.b * vr.c = X := by
      simp only [vr, map_a, map_b, map_c, map_d, eq_intCast, hva, hvb, hvc, X, t₀]; ring
    rw [hXeq, havr, hAvr, hΔvr] at hrid
    have hΔpos : (0 : ℝ) < (v.cubicDisc : ℝ) := Int.cast_pos.mpr hΔ0
    have hΔltN : (v.cubicDisc : ℝ) < (N : ℝ) := by exact_mod_cast hΔN
    have hXlo : R₁ ^ 2 ≤ X ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_pos_of_pos haR]
    have hXhi : X ^ 2 ≤ R₂ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos haR]
    have hR10 : 0 ≤ R₁ := Real.sqrt_nonneg _
    have hXabs_lo : R₁ ≤ |X| := by
      have := sq_le_sq.mp hXlo; rwa [abs_of_nonneg hR10] at this
    have hXabs_hi : |X| ≤ R₂ := by
      have := sq_le_sq.mp hXhi; rwa [abs_of_pos hR2pos] at this
    rcases le_or_gt 0 X with hX0 | hX0
    · rw [abs_of_nonneg hX0] at hXabs_lo hXabs_hi
      exact Or.inl ⟨(div_le_iff₀ (sq_pos_of_pos haR)).mpr (by linarith),
        (le_div_iff₀ (sq_pos_of_pos haR)).mpr (by linarith)⟩
    · rw [abs_of_neg hX0] at hXabs_lo hXabs_hi
      exact Or.inr ⟨(div_le_iff₀ (sq_pos_of_pos haR)).mpr (by linarith),
        (le_div_iff₀ (sq_pos_of_pos haR)).mpr (by linarith)⟩
  have hinj : Set.InjOn SymCubic.d S := fun v₁ hv₁ v₂ hv₂ hd ↦ by
    ext
    · exact hv₁.1.trans hv₂.1.symm
    · exact hv₁.2.1.trans hv₂.2.1.symm
    · exact hv₁.2.2.1.trans hv₂.2.2.1.symm
    · exact hd
  have hUfin : (Ipos ∪ Ineg).Finite := hIpos.1.union hIneg.1
  have hfin : S.Finite :=
    Set.Finite.of_finite_image (hUfin.subset (fun d ⟨v, hv, hd⟩ ↦ hd ▸ hmap v hv)) hinj
  refine ⟨hfin, ?_⟩
  have hnc : (S.ncard : ℝ) ≤ (Ipos.ncard : ℝ) + (Ineg.ncard : ℝ) := by
    have h1 : (SymCubic.d '' S).ncard = S.ncard := (Set.ncard_image_iff hfin).mpr hinj
    have h2 : (SymCubic.d '' S).ncard ≤ (Ipos ∪ Ineg).ncard :=
      Set.ncard_le_ncard (fun d ⟨v, hv, hd⟩ ↦ hd ▸ hmap v hv) hUfin
    have h3 : (Ipos ∪ Ineg).ncard ≤ Ipos.ncard + Ineg.ncard := Set.ncard_union_le _ _
    exact_mod_cast (h1.symm.le.trans h2).trans h3
  have hA3 : (A₀ ^ ((3 : ℝ) / 2)) ^ 2 = A₀ ^ 3 := by
    rw [← Real.rpow_natCast (A₀ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hA₀pos.le,
      show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hRdiff : R₂ - R₁ ≤ (N : ℝ) * (a : ℝ) ^ 2 / (2 * A₀ ^ ((3 : ℝ) / 2)) := by
    have hRdiff_eq : (R₂ - R₁) * (R₂ + R₁) = (N : ℝ) * (a : ℝ) ^ 2 := by
      have : (R₂ - R₁) * (R₂ + R₁) = R₂ ^ 2 - R₁ ^ 2 := by ring
      rw [this, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; ring
    have hR2ge : 2 * A₀ ^ ((3 : ℝ) / 2) ≤ R₂ + R₁ := by
      have hsq : (2 * A₀ ^ ((3 : ℝ) / 2)) ^ 2 ≤ R₂ ^ 2 := by
        rw [mul_pow, hA3, Real.sq_sqrt (by positivity)]
        have : A₀ ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hA₀pos.le hA₀_le 3
        linarith
      have hle : 2 * A₀ ^ ((3 : ℝ) / 2) ≤ R₂ := by
        nlinarith [Real.rpow_pos_of_pos hA₀pos ((3 : ℝ) / 2)]
      linarith [Real.sqrt_nonneg (4 * A ^ 3 - (N : ℝ) * (a : ℝ) ^ 2)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sub_nonneg.mpr hR1leR2]
  have htwo_le : (2 : ℝ) ≤ (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (2 * A₀ ^ ((3 : ℝ) / 2)) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [mul_pow, hA3]
      have hA0leN : A₀ ≤ (N : ℝ) / 2 := by nlinarith
      have hA03 : 4 * A₀ ^ 3 ≤ (N : ℝ) * A₀ := by nlinarith
      nlinarith
    nlinarith [Real.rpow_pos_of_pos hA₀pos ((3 : ℝ) / 2)]
  have hlen1 : (t₀ + R₂) / (a : ℝ) ^ 2 - (t₀ + R₁) / (a : ℝ) ^ 2 = (R₂ - R₁) / (a : ℝ) ^ 2 := by
    ring
  have hlen2 : (t₀ - R₁) / (a : ℝ) ^ 2 - (t₀ - R₂) / (a : ℝ) ^ 2 = (R₂ - R₁) / (a : ℝ) ^ 2 := by
    ring
  have hdivR : (R₂ - R₁) / (a : ℝ) ^ 2 ≤ (N : ℝ) / (2 * A₀ ^ ((3 : ℝ) / 2)) := by
    have := div_le_div_of_nonneg_right hRdiff (sq_pos_of_pos haR).le
    refine this.trans_eq ?_
    field_simp [haR.ne']
  have hsum_le : (Ipos.ncard : ℝ) + (Ineg.ncard : ℝ) ≤
      (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2)) + 2 := by
    have h1 := hIpos.2; rw [hlen1] at h1
    have h2 := hIneg.2; rw [hlen2] at h2
    have : 2 * ((N : ℝ) / (2 * A₀ ^ ((3 : ℝ) / 2))) = (N : ℝ) / A₀ ^ ((3 : ℝ) / 2) := by ring
    linarith
  have h2N : 2 * (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2)) = 2 * ((N : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) := by ring
  linarith

private theorem cusp_fixed_a_bound {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {a : ℤ} (ha : 0 < a)
    (ha_ub : 4 * (M : ℝ) ^ 6 * (a : ℝ) ^ 4 < (N : ℝ)) :
    let Sa : Set (SymCubic ℤ) := {v ∈ symCubicPosCusp M N | v.a = a}
    Sa.Finite ∧ (Sa.ncard : ℝ) ≤ 400 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by
  intro Sa
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set A₁ : ℝ := ((N : ℝ) * (a : ℝ) ^ 2 / 4) ^ ((1 : ℝ) / 3)
  have hA₁pos : 0 < A₁ := Real.rpow_pos_of_pos (by positivity) _
  have hA₁cube : A₁ ^ 3 = (N : ℝ) * (a : ℝ) ^ 2 / 4 := by
    dsimp only [A₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hA₁_gt_a2 : (a : ℝ) ^ 2 < A₁ := by
    have h1 : ((a : ℝ) ^ 2) ^ 3 < A₁ ^ 3 := by
      rw [hA₁cube]
      have hM6 : (1 : ℝ) ≤ (M : ℝ) ^ 6 := one_le_pow₀ hMR
      have ha4 : 4 * (a : ℝ) ^ 4 < (N : ℝ) := by nlinarith [pow_pos haR 4]
      have ha6 : ((a : ℝ) ^ 2) ^ 3 = (a : ℝ) ^ 4 * (a : ℝ) ^ 2 := by ring
      rw [ha6]
      nlinarith [sq_pos_of_pos haR]
    exact lt_of_pow_lt_pow_left₀ 3 hA₁pos.le h1
  have hA₁_gt_1 : 1 < A₁ := lt_of_le_of_lt (by nlinarith) hA₁_gt_a2
  have hsqA₁_gt_1 : 1 < Real.sqrt A₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hA₁_gt_1
  -- Split `Sa` into Reg1 (`A ≤ A₁`) and Reg2 (`A₁ < A`, covered by dyadic shells `2^k A₁`).
  let Reg1 : Set (SymCubic ℤ) := {v ∈ Sa | (v.hessianForm.a : ℝ) ≤ A₁}
  let Shell (k : ℕ) : Set (SymCubic ℤ) :=
    {v ∈ Sa | (2 : ℝ) ^ k * A₁ < (v.hessianForm.a : ℝ) ∧
      (v.hessianForm.a : ℝ) ≤ (2 : ℝ) ^ (k + 1) * A₁}
  have hReg1 : Reg1.Finite ∧ (Reg1.ncard : ℝ) ≤ 24 * A₁ ^ ((5 : ℝ) / 2) / (a : ℝ) ^ 2 := by
    let Tb : Set ℤ := {b | |(b : ℝ)| ≤ (3 / 2 : ℝ) * Real.sqrt A₁}
    have hTb := card_int_abs_le (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt A₁)
    have hTb_le : (Tb.ncard : ℝ) ≤ 4 * Real.sqrt A₁ := by linarith [hTb.2]
    have hstep_b := ncard_fiber_bound (S := Reg1) (T := Tb) SymCubic.b
      (fun v ⟨⟨hv, hva⟩, hA⟩ ↦ by
        obtain ⟨hApos, _, _, _, hb, _⟩ := cusp_basic_bounds hM hv
        have hAv : (v.map (Int.castRingHom ℝ)).hessianForm.a = (v.hessianForm.a : ℝ) := by
          simp [hessianForm_a]
        rw [hAv] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (by norm_num)))
      hTb.1 (by positivity : 0 ≤ (2 * A₁ / (a : ℝ)) * (3 * A₁ / (a : ℝ))) fun b _ ↦ by
        let Tc : Set ℤ := {c | ((b : ℝ) ^ 2 - A₁) / (a : ℝ) ≤ (c : ℝ) ∧
          (c : ℝ) ≤ (b : ℝ) ^ 2 / (a : ℝ)}
        have hTc := card_int_Icc_real_le
          (div_le_div_of_nonneg_right (by linarith : (b : ℝ) ^ 2 - A₁ ≤ (b : ℝ) ^ 2) haR.le)
        have hTc_le : (Tc.ncard : ℝ) ≤ 2 * A₁ / (a : ℝ) := by
          have hsub : (b : ℝ) ^ 2 / (a : ℝ) - ((b : ℝ) ^ 2 - A₁) / (a : ℝ) = A₁ / (a : ℝ) := by ring
          have h1le : 1 ≤ A₁ / (a : ℝ) := (one_le_div haR).mpr (by nlinarith)
          have h2eq : 2 * A₁ / (a : ℝ) = A₁ / (a : ℝ) + A₁ / (a : ℝ) := by ring
          linarith [hTc.2]
        have hstep_c := ncard_fiber_bound (S := {v ∈ Reg1 | v.b = b}) (T := Tc) SymCubic.c
          (fun v ⟨⟨⟨hv, hva⟩, hA⟩, hvb⟩ ↦ by
            obtain ⟨hApos, _, _, _, _, _⟩ := cusp_basic_bounds hM hv
            have hAeq : (v.hessianForm.a : ℝ) = (b : ℝ) ^ 2 - (a : ℝ) * (v.c : ℝ) := by
              simp [hessianForm_a, hva, hvb]
            have hApos' : 0 < (v.hessianForm.a : ℝ) := by
              simpa [hessianForm_a] using hApos
            rw [hAeq] at hApos' hA
            exact ⟨(div_le_iff₀ haR).mpr (by linarith), (le_div_iff₀ haR).mpr (by linarith)⟩)
          hTc.1 (by positivity : 0 ≤ 3 * A₁ / (a : ℝ)) fun c _ ↦ by
            have hd := card_d_from_B (b := b) (c := c) ha hA₁pos.le
            have hsub : {v ∈ {v ∈ Reg1 | v.b = b} | v.c = c} ⊆
                {v | v.a = a ∧ v.b = b ∧ v.c = c ∧ |(v.hessianForm.b : ℝ)| ≤ A₁} := by
              intro v ⟨⟨⟨⟨hv, hva⟩, hA⟩, hvb⟩, hvc⟩
              refine ⟨hva, hvb, hvc, ?_⟩
              have hBA : |(v.hessianForm.b : ℝ)| ≤ (v.hessianForm.a : ℝ) := by
                exact_mod_cast (isReducedForm_iff.mp hv.1.2.1).1
              exact hBA.trans hA
            refine ⟨hd.1.subset hsub, ?_⟩
            have hle : ({v ∈ {v ∈ Reg1 | v.b = b} | v.c = c}.ncard : ℝ) ≤
                2 * A₁ / (a : ℝ) + 1 :=
              (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hd.1)).trans hd.2
            have h1le : 1 ≤ A₁ / (a : ℝ) := (one_le_div haR).mpr (by nlinarith)
            have h3eq : 3 * A₁ / (a : ℝ) = 2 * A₁ / (a : ℝ) + A₁ / (a : ℝ) := by ring
            linarith
        exact ⟨hstep_c.1, hstep_c.2.trans (mul_le_mul_of_nonneg_right hTc_le (by positivity))⟩
    refine ⟨hstep_b.1, hstep_b.2.trans ?_⟩
    have hsqA₁ : Real.sqrt A₁ * A₁ ^ 2 = A₁ ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hA₁pos]
      congr 1; norm_num
    calc (Tb.ncard : ℝ) * (2 * A₁ / (a : ℝ) * (3 * A₁ / (a : ℝ)))
        ≤ (4 * Real.sqrt A₁) * (2 * A₁ / (a : ℝ) * (3 * A₁ / (a : ℝ))) :=
          mul_le_mul_of_nonneg_right hTb_le (by positivity)
      _ = 24 * (Real.sqrt A₁ * A₁ ^ 2) / (a : ℝ) ^ 2 := by ring
      _ = 24 * A₁ ^ ((5 : ℝ) / 2) / (a : ℝ) ^ 2 := by rw [hsqA₁]
  have hShell : ∀ k : ℕ, (Shell k).Finite ∧
      ((Shell k).ncard : ℝ) ≤ 63 * (N : ℝ) / Real.sqrt ((2 : ℝ) ^ k * A₁) := by
    intro k
    set A₀ : ℝ := (2 : ℝ) ^ k * A₁
    have hA₀ge : A₁ ≤ A₀ :=
      le_mul_of_one_le_left hA₁pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hA₀pos : 0 < A₀ := lt_of_lt_of_le hA₁pos hA₀ge
    have hsqA₀_gt_1 : 1 < Real.sqrt A₀ := lt_of_lt_of_le hsqA₁_gt_1 (Real.sqrt_le_sqrt hA₀ge)
    by_cases hA₀big : (N : ℝ) ≤ 4 * A₀ ^ 2
    · have hemp : Shell k = ∅ := by
        ext v
        simp only [Shell, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hv, _⟩, hgt, _⟩
        obtain ⟨_, _, hM2A2, _, _, _⟩ := cusp_basic_bounds hM hv
        have hAv : (v.map (Int.castRingHom ℝ)).hessianForm.a = (v.hessianForm.a : ℝ) := by
          simp [hessianForm_a]
        rw [hAv] at hM2A2
        have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR
        nlinarith
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
      exact ⟨Set.finite_empty, by positivity⟩
    · have h4A02 : 4 * A₀ ^ 2 < (N : ℝ) := not_le.mp hA₀big
      have h2A0_eq : (2 : ℝ) ^ (k + 1) * A₁ = 2 * A₀ := by dsimp only [A₀]; ring
      let Tb : Set ℤ := {b | |(b : ℝ)| ≤ (5 / 2 : ℝ) * Real.sqrt A₀}
      have hTb := card_int_abs_le (by positivity : 0 ≤ (5 / 2 : ℝ) * Real.sqrt A₀)
      have hTb_le : (Tb.ncard : ℝ) ≤ 6 * Real.sqrt A₀ := by linarith [hTb.2]
      let Tc : Set ℤ := {c | |(c : ℝ)| ≤ (3 / 2 : ℝ) * Real.sqrt A₀ +
        (N : ℝ) * (a : ℝ) / (4 * A₀ ^ 2)}
      have hTc := card_int_abs_le
        (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (4 * A₀ ^ 2))
      have hTc_le : (Tc.ncard : ℝ) ≤ 4 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2) := by
        have h2eq : 2 * ((3 / 2 : ℝ) * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (4 * A₀ ^ 2)) =
            3 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2) := by ring
        linarith [hTc.2]
      set Dmax : ℝ := min (5 * A₀ / (a : ℝ)) (2 * (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2)))
      have hDmax0 : 0 ≤ Dmax := le_min (by positivity) (by positivity)
      have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hstep_b := ncard_fiber_bound (S := Shell k) (T := Tb) SymCubic.b
        (fun v ⟨⟨hv, _⟩, _, hle⟩ ↦ by
          obtain ⟨_, _, _, _, hb, _⟩ := cusp_basic_bounds hM hv
          have hAv : (v.map (Int.castRingHom ℝ)).hessianForm.a = (v.hessianForm.a : ℝ) := by
            simp [hessianForm_a]
          rw [hAv] at hb
          rw [h2A0_eq] at hle
          have h1 : Real.sqrt (v.hessianForm.a : ℝ) ≤ Real.sqrt 2 * Real.sqrt A₀ := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt hle
          have h2 : (3 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt A₀) ≤ (5 / 2 : ℝ) * Real.sqrt A₀ := by
            calc (3 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt A₀)
                = ((3 / 2 : ℝ) * Real.sqrt 2) * Real.sqrt A₀ := by ring
              _ ≤ ((3 / 2 : ℝ) * (3 / 2 : ℝ)) * Real.sqrt A₀ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsq2_le (by norm_num)) (Real.sqrt_nonneg _)
              _ ≤ (5 / 2 : ℝ) * Real.sqrt A₀ :=
                  mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
          exact hb.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2))
        hTb.1 (mul_nonneg (by positivity : 0 ≤ 4 * Real.sqrt A₀ +
          (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2)) hDmax0) fun b _ ↦ by
          have hstep_c := ncard_fiber_bound (S := {v ∈ Shell k | v.b = b}) (T := Tc) SymCubic.c
            (fun v ⟨⟨⟨hv, hva⟩, hgt, hle⟩, _⟩ ↦ by
              obtain ⟨hApos, _, _, _, _, hc⟩ := cusp_basic_bounds hM hv
              have hAv : (v.map (Int.castRingHom ℝ)).hessianForm.a = (v.hessianForm.a : ℝ) := by
                simp [hessianForm_a]
              rw [hAv, hva] at hc
              rw [h2A0_eq] at hle
              have h1 : Real.sqrt (v.hessianForm.a : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt A₀ := by
                calc Real.sqrt (v.hessianForm.a : ℝ) ≤ Real.sqrt (2 * A₀) := Real.sqrt_le_sqrt hle
                  _ = Real.sqrt 2 * Real.sqrt A₀ := Real.sqrt_mul (by norm_num) A₀
                  _ ≤ (3 / 2 : ℝ) * Real.sqrt A₀ :=
                      mul_le_mul_of_nonneg_right hsq2_le (Real.sqrt_nonneg _)
              have h2 : (N : ℝ) * (a : ℝ) / (4 * (v.hessianForm.a : ℝ) ^ 2) ≤
                  (N : ℝ) * (a : ℝ) / (4 * A₀ ^ 2) := by
                refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hA₀pos.le hgt.le 2) (by norm_num)
              exact hc.trans (add_le_add h1 h2))
            hTc.1 hDmax0 fun c _ ↦ by
              let F := {v ∈ {v ∈ Shell k | v.b = b} | v.c = c}
              by_cases hne : F.Nonempty
              · obtain ⟨v0, ⟨⟨⟨_, hva0⟩, hgt0, _⟩, hvb0⟩, hvc0⟩ := hne
                have hA0eq : ((b ^ 2 - a * c : ℤ) : ℝ) = (v0.hessianForm.a : ℝ) := by
                  simp [hessianForm_a, hva0, hvb0, hvc0]
                have hA₀_le : A₀ ≤ ((b ^ 2 - a * c : ℤ) : ℝ) := by linarith
                have h4A3 : (N : ℝ) * (a : ℝ) ^ 2 < 4 * ((b ^ 2 - a * c : ℤ) : ℝ) ^ 3 := by
                  have hlt : A₁ < ((b ^ 2 - a * c : ℤ) : ℝ) := lt_of_le_of_lt hA₀ge (by linarith)
                  have hpow : A₁ ^ 3 < ((b ^ 2 - a * c : ℤ) : ℝ) ^ 3 :=
                    pow_lt_pow_left₀ hlt hA₁pos.le (by norm_num)
                  linarith [hA₁cube]
                have hd1 := card_d_from_B (b := b) (c := c) ha (by positivity : 0 ≤ 2 * A₀)
                have hd2 := card_d_from_disc ha hN hA₀pos hA₀_le h4A3 h4A02
                have hsub1 : F ⊆ {v | v.a = a ∧ v.b = b ∧ v.c = c ∧
                    |(v.hessianForm.b : ℝ)| ≤ 2 * A₀} := by
                  intro v ⟨⟨⟨⟨hv, hva⟩, _, hle⟩, hvb⟩, hvc⟩
                  refine ⟨hva, hvb, hvc, ?_⟩
                  have hBA : |(v.hessianForm.b : ℝ)| ≤ (v.hessianForm.a : ℝ) := by
                    exact_mod_cast (isReducedForm_iff.mp hv.1.2.1).1
                  linarith [h2A0_eq]
                have hsub2 : F ⊆ {v | v.a = a ∧ v.b = b ∧ v.c = c ∧
                    0 < v.cubicDisc ∧ v.cubicDisc < (N : ℤ)} := by
                  intro v ⟨⟨⟨⟨hv, hva⟩, _, _⟩, hvb⟩, hvc⟩
                  exact ⟨hva, hvb, hvc, hv.1.2.2.1, hv.1.2.2.2⟩
                refine ⟨hd1.1.subset hsub1, le_min ?_ ?_⟩
                · have hle1 : (F.ncard : ℝ) ≤ 2 * (2 * A₀) / (a : ℝ) + 1 :=
                    (Nat.cast_le.mpr (Set.ncard_le_ncard hsub1 hd1.1)).trans hd1.2
                  have ha_le_a2 : (a : ℝ) ≤ (a : ℝ) ^ 2 := by
                    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
                      _ ≤ (a : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_right ha1 haR.le
                      _ = (a : ℝ) ^ 2 := (sq _).symm
                  have h1le : 1 ≤ A₀ / (a : ℝ) := (one_le_div haR).mpr (by linarith)
                  have h5eq : 5 * A₀ / (a : ℝ) = 2 * (2 * A₀) / (a : ℝ) + A₀ / (a : ℝ) := by ring
                  linarith
                · exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub2 hd2.1)).trans hd2.2
              · change F.Finite ∧ (F.ncard : ℝ) ≤ Dmax
                rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]
                exact ⟨Set.finite_empty, hDmax0⟩
          exact ⟨hstep_c.1, hstep_c.2.trans (mul_le_mul_of_nonneg_right hTc_le hDmax0)⟩
      refine ⟨hstep_b.1, hstep_b.2.trans ?_⟩
      have hprod_trick :
          (24 * A₀ + 3 * (N : ℝ) * (a : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) * Dmax ≤
            63 * (N : ℝ) / Real.sqrt A₀ := by
        have hA032 : A₀ ^ ((3 : ℝ) / 2) = A₀ * Real.sqrt A₀ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA₀pos.le (by norm_num)]
          congr 1; norm_num
        have h1 : (24 * A₀) * Dmax ≤ 48 * (N : ℝ) / Real.sqrt A₀ := by
          calc (24 * A₀) * Dmax
              ≤ (24 * A₀) * (2 * (N : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = 48 * (N : ℝ) / Real.sqrt A₀ := by
                rw [hA032]; field_simp [hA₀pos.ne', (Real.sqrt_pos.mpr hA₀pos).ne']; ring
        have h2 : (3 * (N : ℝ) * (a : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) * Dmax ≤
            15 * (N : ℝ) / Real.sqrt A₀ := by
          calc (3 * (N : ℝ) * (a : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) * Dmax
              ≤ (3 * (N : ℝ) * (a : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) * (5 * A₀ / (a : ℝ)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = 15 * (N : ℝ) / Real.sqrt A₀ := by
                rw [hA032]; field_simp [haR.ne', hA₀pos.ne', (Real.sqrt_pos.mpr hA₀pos).ne']; ring
        have hsum63 : 48 * (N : ℝ) / Real.sqrt A₀ + 15 * (N : ℝ) / Real.sqrt A₀ =
            63 * (N : ℝ) / Real.sqrt A₀ := by ring
        rw [add_mul]
        linarith
      have hsq_A₀ : Real.sqrt A₀ * (4 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2)) =
          4 * A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ ((3 : ℝ) / 2)) := by
        have hA032 : A₀ ^ ((3 : ℝ) / 2) = A₀ * Real.sqrt A₀ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA₀pos.le (by norm_num)]
          congr 1; norm_num
        rw [mul_add, ← mul_assoc,
          show Real.sqrt A₀ * 4 * Real.sqrt A₀ = 4 * Real.sqrt A₀ ^ 2 by ring,
          Real.sq_sqrt hA₀pos.le, hA032]
        congr 1
        have hsq : A₀ ^ 2 = A₀ * (Real.sqrt A₀ * Real.sqrt A₀) := by
          rw [Real.mul_self_sqrt hA₀pos.le]; ring
        rw [hsq]
        field_simp [hA₀pos.ne', (Real.sqrt_pos.mpr hA₀pos).ne']
      calc (Tb.ncard : ℝ) * ((4 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2)) * Dmax)
          ≤ (6 * Real.sqrt A₀) * ((4 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2)) * Dmax) :=
            mul_le_mul_of_nonneg_right hTb_le (by positivity)
        _ = (6 * (Real.sqrt A₀ * (4 * Real.sqrt A₀ + (N : ℝ) * (a : ℝ) / (2 * A₀ ^ 2)))) * Dmax :=
            by ring
        _ = (24 * A₀ + 3 * (N : ℝ) * (a : ℝ) / (A₀ ^ ((3 : ℝ) / 2))) * Dmax := by
            rw [hsq_A₀]; ring
        _ ≤ 63 * (N : ℝ) / Real.sqrt A₀ := hprod_trick
  -- Cover `Sa` by `Reg1 ∪ ⋃ k ∈ range N, Shell k`.
  have hcover : Sa ⊆ Reg1 ∪ ⋃ k ∈ Finset.range N, Shell k := by
    intro v hv
    by_cases h1 : (v.hessianForm.a : ℝ) ≤ A₁
    · exact Or.inl ⟨hv, h1⟩
    · right
      have hgt : A₁ < (v.hessianForm.a : ℝ) := not_le.mp h1
      obtain ⟨_, _, hM2A2, _, _, _⟩ := cusp_basic_bounds hM hv.1
      have hAv : (v.map (Int.castRingHom ℝ)).hessianForm.a = (v.hessianForm.a : ℝ) := by
        simp [hessianForm_a]
      rw [hAv] at hM2A2
      have hA_gt_1 : (1 : ℝ) < (v.hessianForm.a : ℝ) := hA₁_gt_1.trans hgt
      have hAltN : (v.hessianForm.a : ℝ) < (N : ℝ) := by
        have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR
        have hA2 : (v.hessianForm.a : ℝ) ≤ (v.hessianForm.a : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left (by linarith) hA_gt_1.le
        have hle : (v.hessianForm.a : ℝ) ≤ 4 * (M : ℝ) ^ 2 * (v.hessianForm.a : ℝ) ^ 2 :=
          calc (v.hessianForm.a : ℝ)
              ≤ (v.hessianForm.a : ℝ) ^ 2 := hA2
            _ ≤ (4 * (M : ℝ) ^ 2) * (v.hessianForm.a : ℝ) ^ 2 :=
                le_mul_of_one_le_left (sq_nonneg _) (by linarith)
            _ = 4 * (M : ℝ) ^ 2 * (v.hessianForm.a : ℝ) ^ 2 := by ring
        exact lt_of_le_of_lt hle hM2A2
      have h2N : (v.hessianForm.a : ℝ) ≤ (2 : ℝ) ^ N * A₁ := by
        have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        calc (v.hessianForm.a : ℝ)
            ≤ (N : ℝ) := hAltN.le
          _ ≤ (2 : ℝ) ^ N := hpow.le
          _ ≤ (2 : ℝ) ^ N * A₁ := le_mul_of_one_le_right (by positivity) hA₁_gt_1.le
      let S_k : Finset ℕ := (Finset.range (N + 1)).filter
        fun k ↦ (2 : ℝ) ^ k * A₁ < (v.hessianForm.a : ℝ)
      have hSne : S_k.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa using hgt⟩⟩
      let k := S_k.max' hSne
      have hk_mem : k ∈ S_k := Finset.max'_mem S_k hSne
      have hk_lt : (2 : ℝ) ^ k * A₁ < (v.hessianForm.a : ℝ) := (Finset.mem_filter.mp hk_mem).2
      have hk_leN : k < N := by
        have hkN1 : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
        by_contra hge
        have hkeq : k = N := by omega
        rw [hkeq] at hk_lt
        linarith
      have hk_ub : (v.hessianForm.a : ℝ) ≤ (2 : ℝ) ^ (k + 1) * A₁ := by
        by_contra hnot
        have hk1_mem : k + 1 ∈ S_k := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), not_le.mp hnot⟩
        have := Finset.le_max' S_k (k + 1) hk1_mem
        omega
      exact Set.mem_biUnion (Finset.mem_range.mpr hk_leN) ⟨hv, hk_lt, hk_ub⟩
  have hbi := ncard_biUnion_le_sum (Finset.range N) Shell (fun k _ ↦ (hShell k).1)
  have hfin : Sa.Finite := (hReg1.1.union hbi.1).subset hcover
  refine ⟨hfin, ?_⟩
  have htot : (Sa.ncard : ℝ) ≤
      24 * A₁ ^ ((5 : ℝ) / 2) / (a : ℝ) ^ 2 +
        ∑ k ∈ Finset.range N, 63 * (N : ℝ) / Real.sqrt ((2 : ℝ) ^ k * A₁) := by
    have h1 : (Sa.ncard : ℝ) ≤ ((Reg1 ∪ ⋃ k ∈ Finset.range N, Shell k).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hcover (hReg1.1.union hbi.1)
    have h2 : ((Reg1 ∪ ⋃ k ∈ Finset.range N, Shell k).ncard : ℝ) ≤
        (Reg1.ncard : ℝ) + ((⋃ k ∈ Finset.range N, Shell k).ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le _ _
    have h3 : ∑ k ∈ Finset.range N, ((Shell k).ncard : ℝ) ≤
        ∑ k ∈ Finset.range N, 63 * (N : ℝ) / Real.sqrt ((2 : ℝ) ^ k * A₁) :=
      Finset.sum_le_sum fun k _ ↦ (hShell k).2
    linarith [hReg1.2, hbi.2]
  have hgeom : ∑ k ∈ Finset.range N, 63 * (N : ℝ) / Real.sqrt ((2 : ℝ) ^ k * A₁) ≤
      252 * (N : ℝ) / Real.sqrt A₁ := by
    set r : ℝ := (Real.sqrt 2)⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [inv_lt_one_iff₀]; right
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have hsq2k : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    have hterm : ∀ k : ℕ, 63 * (N : ℝ) / Real.sqrt ((2 : ℝ) ^ k * A₁) =
        (63 * (N : ℝ) / Real.sqrt A₁) * r ^ k := fun k ↦ by
      rw [Real.sqrt_mul (by positivity), hsq2k k, div_mul_eq_div_div]
      dsimp only [r]
      rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le : ∑ k ∈ Finset.range N, r ^ k ≤ 4 := by
      rw [geom_sum_eq hr1.ne]
      have h1r : 1 / 4 ≤ 1 - r := by
        dsimp only [r]
        have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
          rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
        linarith
      have hnum : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg hr0 N]
      have hdiv : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hdiv, div_le_iff₀ (by linarith)]
      linarith
    have hfac : 0 ≤ 63 * (N : ℝ) / Real.sqrt A₁ := by positivity
    calc 63 * (N : ℝ) / Real.sqrt A₁ * ∑ k ∈ Finset.range N, r ^ k
        ≤ 63 * (N : ℝ) / Real.sqrt A₁ * 4 := mul_le_mul_of_nonneg_left hsum_le hfac
      _ = 252 * (N : ℝ) / Real.sqrt A₁ := by ring
  -- Rewrite both `A₁^(5/2)/a²` and `N/√A₁` in terms of `N^(5/6) * a^(-1/3)`.
  have hterm1 : 24 * A₁ ^ ((5 : ℝ) / 2) / (a : ℝ) ^ 2 ≤
      24 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hA1_52 : A₁ ^ ((5 : ℝ) / 2) =
        ((N : ℝ) * (a : ℝ) ^ 2 / 4) ^ ((5 : ℝ) / 6) := by
      dsimp only [A₁]
      rw [← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    have hNa2pos : (0 : ℝ) < (N : ℝ) * (a : ℝ) ^ 2 := by positivity
    have hle4 : ((N : ℝ) * (a : ℝ) ^ 2 / 4) ^ ((5 : ℝ) / 6) ≤
        ((N : ℝ) * (a : ℝ) ^ 2) ^ ((5 : ℝ) / 6) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hsplit : ((N : ℝ) * (a : ℝ) ^ 2) ^ ((5 : ℝ) / 6) / (a : ℝ) ^ 2 =
        (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_div_assoc]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul haR.le, ← Real.rpow_sub haR]
      congr 1; norm_num
    rw [hA1_52, mul_div_assoc, mul_assoc]
    have hdiv := div_le_div_of_nonneg_right hle4 (sq_pos_of_pos haR).le
    rw [hsplit] at hdiv
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hterm2 : 252 * (N : ℝ) / Real.sqrt A₁ ≤
      376 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hsqA1 : Real.sqrt A₁ = ((N : ℝ) * (a : ℝ) ^ 2 / 4) ^ ((1 : ℝ) / 6) := by
      dsimp only [A₁]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    have h4pow : (4 : ℝ) ^ ((1 : ℝ) / 6) ≤ 13 / 10 := by
      have h1 : ((4 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 ≤ ((13 : ℝ) / 10) ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((1 : ℝ) / 6) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
    have hsplit : (N : ℝ) / ((N : ℝ) * (a : ℝ) ^ 2 / 4) ^ ((1 : ℝ) / 6) =
        (4 : ℝ) ^ ((1 : ℝ) / 6) * ((N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3)) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) (by positivity),
        div_div_eq_mul_div, mul_comm (N : ℝ), mul_div_assoc]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul haR.le,
        div_eq_mul_inv, mul_inv, ← mul_assoc, ← Real.rpow_neg (by positivity),
        ← Real.rpow_neg haR.le, ← Real.rpow_one_add' (by positivity) (by norm_num)]
      congr 1 <;> [congr 1; congr 1] <;> norm_num
    rw [hsqA1, mul_div_assoc, hsplit]
    have hpos : 0 ≤ (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
    calc 252 * ((4 : ℝ) ^ ((1 : ℝ) / 6) *
            ((N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3)))
        ≤ 252 * ((13 / 10 : ℝ) *
            ((N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4pow hpos) (by norm_num)
      _ = (252 * (13 / 10 : ℝ)) *
            ((N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
      _ ≤ 376 * ((N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = 376 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by ring
  linarith

/-! ### Part 3: Main Cusp Bound, Global Bound, and Full Fixed-Cutoff Density -/

/-- Uniform elementary cusp bound: `#(symCubicPosCusp M N) ≤ 1400 * N / M` for all `1 ≤ M` and
all `N : ℕ`. -/
theorem card_symCubicPosCusp_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    (symCubicPosCusp M N).Finite ∧
    ((symCubicPosCusp M N).ncard : ℝ) ≤ 1400 * (N : ℝ) / (M : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : symCubicPosCusp M 0 = ∅ := by
      ext v; simp only [symCubicPosCusp_def, symCubicPosSet_def, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, Nat.cast_zero]
      rintro ⟨⟨_, _, h0, hlt⟩, _⟩; omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    exact ⟨Set.finite_empty, by simp⟩
  · have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    set X : ℝ := ((N : ℝ) / (4 * (M : ℝ) ^ 6)) ^ ((1 : ℝ) / 4)
    set K : ℕ := ⌊X⌋₊
    let F (a : ℕ) : Set (SymCubic ℤ) := {v ∈ symCubicPosCusp M N | v.a = (a : ℤ)}
    have hcover : symCubicPosCusp M N ⊆ ⋃ a ∈ Finset.Icc 1 K, F a := by
      intro v hv
      obtain ⟨_, _, _, hM6a4, _, _⟩ := cusp_basic_bounds hM hv
      have ha_pos : 0 < v.a := hv.1.1
      set a : ℕ := v.a.toNat
      have ha_cast : (a : ℤ) = v.a := Int.toNat_of_nonneg ha_pos.le
      have ha1 : 1 ≤ a := by omega
      have ha_le_X : (a : ℝ) ≤ X := by
        have h4 : (a : ℝ) ^ 4 ≤ (N : ℝ) / (4 * (M : ℝ) ^ 6) := by
          rw [le_div_iff₀ (by positivity)]
          have : (a : ℝ) = (v.a : ℝ) := by exact_mod_cast ha_cast
          rw [this]; linarith
        have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a),
          show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hr
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor ha_le_X⟩) ⟨hv, ha_cast.symm⟩
    have hFa : ∀ a ∈ Finset.Icc 1 K, (F a).Finite ∧
        ((F a).ncard : ℝ) ≤ 400 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
      by_cases hub : 4 * (M : ℝ) ^ 6 * ((a : ℤ) : ℝ) ^ 4 < (N : ℝ)
      · have h := cusp_fixed_a_bound hM hN (Int.natCast_pos.mpr ha1) hub
        simpa only [Int.cast_natCast] using h
      · have hemp : F a = ∅ := by
          ext v; simp only [F, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hv, hva⟩
          obtain ⟨_, _, _, hM6a4, _, _⟩ := cusp_basic_bounds hM hv
          rw [hva] at hM6a4; exact hub hM6a4
        rw [hemp, Set.ncard_empty, Nat.cast_zero]
        exact ⟨Set.finite_empty, by positivity⟩
    have hbi := ncard_biUnion_le_sum (Finset.Icc 1 K) F (fun a ha ↦ (hFa a ha).1)
    refine ⟨hbi.1.subset hcover, ?_⟩
    have hsum_le : ((symCubicPosCusp M N).ncard : ℝ) ≤
        400 * (N : ℝ) ^ ((5 : ℝ) / 6) * ∑ a ∈ Finset.Icc 1 K, ((a : ℝ) ^ (-(1 : ℝ) / 3)) := by
      have h1 : ((symCubicPosCusp M N).ncard : ℝ) ≤
          ((⋃ a ∈ Finset.Icc 1 K, F a).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hcover hbi.1
      have h2 : ∑ a ∈ Finset.Icc 1 K, ((F a).ncard : ℝ) ≤
          ∑ a ∈ Finset.Icc 1 K, 400 * (N : ℝ) ^ ((5 : ℝ) / 6) * (a : ℝ) ^ (-(1 : ℝ) / 3) :=
        Finset.sum_le_sum fun a ha ↦ (hFa a ha).2
      rw [← Finset.mul_sum] at h2
      linarith [hbi.2]
    have hK_le : (K : ℝ) ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) (by norm_num)
    have hX_23 : (N : ℝ) ^ ((5 : ℝ) / 6) * X ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / (M : ℝ) := by
      have hXeq : X ^ ((2 : ℝ) / 3) = ((N : ℝ) / (4 * (M : ℝ) ^ 6)) ^ ((1 : ℝ) / 6) := by
        dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; congr 1; norm_num
      have hle4 : ((N : ℝ) / (4 * (M : ℝ) ^ 6)) ^ ((1 : ℝ) / 6) ≤
          ((N : ℝ) / (M : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) ?_
        nlinarith [pow_pos hMR 6]
      have hsplit : ((N : ℝ) / (M : ℝ) ^ 6) ^ ((1 : ℝ) / 6) =
          (N : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) := by
        rw [Real.div_rpow (Nat.cast_nonneg N) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hMR.le, show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num,
          Real.rpow_one]
      have hNpow : (N : ℝ) ^ ((5 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6) = (N : ℝ) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hN), show (5 : ℝ) / 6 + 1 / 6 = 1 by norm_num,
          Real.rpow_one]
      calc (N : ℝ) ^ ((5 : ℝ) / 6) * X ^ ((2 : ℝ) / 3)
          ≤ (N : ℝ) ^ ((5 : ℝ) / 6) * ((N : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ)) := by
            rw [hXeq, ← hsplit]
            exact mul_le_mul_of_nonneg_left hle4 (by positivity)
        _ = (N : ℝ) / (M : ℝ) := by rw [← mul_div_assoc, hNpow]
    have hsumK := sum_rpow_neg_one_third_le K
    calc ((symCubicPosCusp M N).ncard : ℝ)
        ≤ 400 * (N : ℝ) ^ ((5 : ℝ) / 6) * (3 * (K : ℝ) ^ ((2 : ℝ) / 3)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hsumK (by positivity))
      _ ≤ 1200 * ((N : ℝ) ^ ((5 : ℝ) / 6) * X ^ ((2 : ℝ) / 3)) := by
          have : 0 ≤ (N : ℝ) ^ ((5 : ℝ) / 6) := by positivity
          nlinarith
      _ ≤ 1200 * ((N : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hX_23 (by norm_num)
      _ ≤ 1400 * (N : ℝ) / (M : ℝ) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Uniform linear upper bound on the `M = 1` main body: `#(symCubicPosBody 1 N) ≤ 200000 * N`. -/
theorem card_symCubicPosBody_one_le (N : ℕ) :
    (symCubicPosBody 1 N).Finite ∧ ((symCubicPosBody 1 N).ncard : ℝ) ≤ 200000 * (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : symCubicPosBody 1 0 = ∅ := by
      ext v; simp only [symCubicPosBody_def, symCubicPosSet_def, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, Nat.cast_zero]
      rintro ⟨⟨_, _, h0, hlt⟩, _⟩; omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero, mul_zero]
    exact ⟨Set.finite_empty, le_rfl⟩
  · set L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
    have hLpos : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    have hL1 : 1 ≤ L := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    have hL4 : L ^ 4 = (N : ℝ) := by
      dsimp only [L]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
        show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    let B : ℤ := ⌊10 * L⌋
    have hB0 : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
    let Box : Set (Fin 4 → ℤ) := {z | ∀ i, z i ∈ Finset.Icc (-B) B}
    have hsub : symCubicPosBody 1 N ⊆ vecToCubic '' Box := by
      intro v hv
      have hreal := scaled_mem_realBody_of_mem_symCubicPosBody hN hv
      have hbd := coord_abs_le_of_mem_realBody (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)) hreal
      refine ⟨cubicToVec v, fun i ↦ ?_, vecToCubic_cubicToVec v⟩
      have hi := hbd i
      rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos] at hi
      have hi' : |((cubicToVec v i : ℤ) : ℝ)| ≤ 10 * L := by
        simpa [Nat.cast_one] using hi
      have h1 : (-(B : ℝ)) ≤ ((cubicToVec v i : ℤ) : ℝ) ∧ ((cubicToVec v i : ℤ) : ℝ) ≤ (B : ℝ) := by
        have hlo : -(10 * L) ≤ ((cubicToVec v i : ℤ) : ℝ) := (abs_le.mp hi').1
        have hhi : ((cubicToVec v i : ℤ) : ℝ) ≤ 10 * L := (abs_le.mp hi').2
        have hhiZ : cubicToVec v i ≤ B := Int.le_floor.mpr hhi
        have hloZ : -B ≤ cubicToVec v i := by
          have : -(cubicToVec v i) ≤ B := Int.le_floor.mpr (by push_cast; linarith)
          omega
        exact ⟨by exact_mod_cast hloZ, by exact_mod_cast hhiZ⟩
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    let BoxFin : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-B) B
    have hBox_eq : Box = (BoxFin : Set (Fin 4 → ℤ)) := by
      ext z; simp only [Box, BoxFin, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset]
    have hBox_fin : Box.Finite := by rw [hBox_eq]; exact BoxFin.finite_toSet
    refine ⟨(hBox_fin.image vecToCubic).subset hsub, ?_⟩
    have hcard_le : ((symCubicPosBody 1 N).ncard : ℝ) ≤ (BoxFin.card : ℝ) := by
      have h1 : (symCubicPosBody 1 N).ncard ≤ (vecToCubic '' Box).ncard :=
        Set.ncard_le_ncard hsub (hBox_fin.image vecToCubic)
      have h2 : (vecToCubic '' Box).ncard ≤ Box.ncard := Set.ncard_image_le hBox_fin
      have h3 : Box.ncard = BoxFin.card := by rw [hBox_eq, Set.ncard_coe_finset]
      exact_mod_cast (h1.trans h2).trans h3.le
    have hBoxCard : (BoxFin.card : ℝ) = ((2 * (B : ℝ) + 1) ^ 4) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
      congr 1
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ B + 1 - -B := by omega
      have hcast : (((B + 1 - -B).toNat : ℕ) : ℝ) = ((B + 1 - -B : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]; push_cast; ring
    have hBle : (B : ℝ) ≤ 10 * L := Int.floor_le (10 * L)
    have h2B1 : 2 * (B : ℝ) + 1 ≤ 21 * L := by linarith
    have hpow : (2 * (B : ℝ) + 1) ^ 4 ≤ (21 * L) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2B1 4
    have h21 : (21 * L) ^ 4 = 194481 * (N : ℝ) := by rw [mul_pow, hL4]; norm_num
    linarith [hcard_le, hBoxCard]

/-- Uniform global linear upper bound: `#(symCubicPosSet N) ≤ 202000 * N` for all `N : ℕ`. -/
theorem card_symCubicPosSet_le (N : ℕ) :
    (symCubicPosSet N).Finite ∧ ((symCubicPosSet N).ncard : ℝ) ≤ 202000 * (N : ℝ) := by
  have hunion : symCubicPosSet N ⊆ symCubicPosBody 1 N ∪ symCubicPosCusp 1 N := by
    intro v hv
    by_cases h : v.cubicDisc ≤ 4 * (1 : ℤ) ^ 2 * v.hessianForm.a ^ 2
    · exact Or.inl ⟨hv, by simpa using h⟩
    · exact Or.inr ⟨hv, by simpa using not_le.mp h⟩
  obtain ⟨hfB, hB⟩ := card_symCubicPosBody_one_le N
  obtain ⟨hfC, hC⟩ := card_symCubicPosCusp_le (M := 1) le_rfl N
  refine ⟨(hfB.union hfC).subset hunion, ?_⟩
  have hle : ((symCubicPosSet N).ncard : ℝ) ≤
      ((symCubicPosBody 1 N).ncard : ℝ) + ((symCubicPosCusp 1 N).ncard : ℝ) := by
    have h1 := (Set.ncard_le_ncard hunion (hfB.union hfC)).trans (Set.ncard_union_le _ _)
    exact_mod_cast h1
  simp only [Nat.cast_one, div_one] at hC
  linarith

/-- Full fixed-cutoff Davenport–Heilbronn density: for every `2 ≤ Y`,
`#(symCubicLocalSet Y N) / N → (π² / 12) * ∏_{p ≤ Y} (1 - 1 / p²)²` as `N → ∞`. -/
theorem tendsto_symCubicLocalSet_div {Y : ℕ} (hY : 2 ≤ Y) :
    (∀ N : ℕ, (symCubicLocalSet Y N).Finite) ∧
    Tendsto (fun N : ℕ ↦ ((symCubicLocalSet Y N).ncard : ℝ) / (N : ℝ)) atTop
      (nhds ((Real.pi ^ 2 / 12) * ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2)) := by
  have hfin : ∀ N : ℕ, (symCubicLocalSet Y N).Finite := fun N ↦
    (card_symCubicPosSet_le N).1.subset fun v hv ↦ hv.1
  refine ⟨hfin, ?_⟩
  set P : ℝ := ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hP1 : P ≤ 1 := by
    have hprod_le_one : ∀ (S : Finset ℕ) (f : ℕ → ℝ),
        (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) → ∏ x ∈ S, f x ≤ 1 := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q s hqs ih =>
        rw [Finset.prod_insert hqs]
        have hq := hf q (Finset.mem_insert_self q s)
        have hs0 : 0 ≤ ∏ x ∈ s, f x :=
          Finset.prod_nonneg fun x hx ↦ (hf x (Finset.mem_insert_of_mem hx)).1
        have hs1 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
        nlinarith
    refine hprod_le_one (primesUpTo Y) (fun p ↦ (1 - 1 / (p : ℝ) ^ 2) ^ 2) fun p hp ↦ ?_
    refine ⟨sq_nonneg _, ?_⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      change p ∈ (Finset.Icc 2 Y).filter Nat.Prime at hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact_mod_cast hp.1.1
    have hfac0 : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
      have : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      linarith
    have hfac1 : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ 2 by positivity]
    nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := Nat.ceil (3000 / ε) + 1
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hMbig : 3000 / ε < (M : ℝ) := by
    have hceil : 3000 / ε ≤ (Nat.ceil (3000 / ε) : ℝ) := Nat.le_ceil _
    have hcast : (M : ℝ) = (Nat.ceil (3000 / ε) : ℝ) + 1 := by simp [M]
    linarith
  have h1400 : 1400 / (M : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hMpos]
    have h1 : 3000 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hMbig
    linarith
  have hpiM : Real.pi / (4 * (M : ℝ)) < ε / 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have : Real.pi / (4 * (M : ℝ)) < 4 / (4 * (M : ℝ)) :=
      div_lt_div_of_pos_right hpi4 (by positivity)
    have h2 : 4 / (4 * (M : ℝ)) ≤ 1400 / (M : ℝ) := by
      rw [show (4 : ℝ) / (4 * (M : ℝ)) = 1 / (M : ℝ) by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right (by norm_num) hMpos.le
    linarith
  obtain ⟨_, htend_body⟩ := tendsto_symCubicLocalBody_div hY hM1
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_body (ε / 2) (half_pos hε)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_left 1 N₀) hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hbody_dist := hN₀ N (le_trans (le_max_right 1 N₀) hN)
  rw [Real.dist_eq, abs_lt] at hbody_dist
  have hsub_lo : symCubicLocalBody Y M N ⊆ symCubicLocalSet Y N :=
    fun v ⟨⟨hv, _⟩, hloc⟩ ↦ ⟨hv, hloc⟩
  have hsub_hi : symCubicLocalSet Y N ⊆ symCubicLocalBody Y M N ∪ symCubicPosCusp M N := by
    intro v ⟨hv, hloc⟩
    by_cases h : v.cubicDisc ≤ 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2
    · exact Or.inl ⟨⟨hv, h⟩, hloc⟩
    · exact Or.inr ⟨hv, not_le.mp h⟩
  obtain ⟨hfC, hC⟩ := card_symCubicPosCusp_le hM1 N
  have hlo : ((symCubicLocalBody Y M N).ncard : ℝ) / (N : ℝ) ≤
      ((symCubicLocalSet Y N).ncard : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard hsub_lo (hfin N))) hNR.le
  have hhi : ((symCubicLocalSet Y N).ncard : ℝ) / (N : ℝ) ≤
      ((symCubicLocalBody Y M N).ncard : ℝ) / (N : ℝ) + 1400 / (M : ℝ) := by
    have hnc : ((symCubicLocalSet Y N).ncard : ℝ) ≤
        ((symCubicLocalBody Y M N).ncard : ℝ) + ((symCubicPosCusp M N).ncard : ℝ) := by
      have hfB : (symCubicLocalBody Y M N).Finite := (hfin N).subset hsub_lo
      have h1 := (Set.ncard_le_ncard hsub_hi (hfB.union hfC)).trans (Set.ncard_union_le _ _)
      exact_mod_cast h1
    have hdiv := div_le_div_of_nonneg_right (hnc.trans (add_le_add le_rfl hC)) hNR.le
    refine hdiv.trans_eq ?_
    rw [add_div]
    congr 1
    field_simp [hNR.ne', hMpos.ne']
  rw [Real.dist_eq, abs_lt]
  have hPpi : Real.pi / (4 * (M : ℝ)) * P ≤ Real.pi / (4 * (M : ℝ)) :=
    mul_le_of_le_one_right (by positivity) hP1
  have hPpi0 : 0 ≤ Real.pi / (4 * (M : ℝ)) * P := by positivity
  have hexp : (Real.pi ^ 2 / 12 - Real.pi / (4 * (M : ℝ))) * P =
      Real.pi ^ 2 / 12 * P - Real.pi / (4 * (M : ℝ)) * P := by ring
  rw [hexp] at hbody_dist
  exact ⟨by linarith, by linarith⟩

end TauCeti.CubicCuspBound

end
