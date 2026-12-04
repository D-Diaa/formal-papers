module

public import PaperLib.InformationTheory.Coding.AffineCartesian.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Affine Cartesian Codes: Degree Decomposition and Minimum Hamming Distance

Unique greedy degree decomposition and the López–Rentería-Márquez–Villarreal recursive and
closed-form minimum Hamming distance formulas for affine Cartesian codes
$\mathrm{AC}_q(u, \mathcal{A})$.

## Main declarations

* `InformationTheory.exists_unique_gridDegreeDecomp`: unique representation
  $u = \sum_{i < k} (d_i - 1) + \ell$ for $1 \le u \le \sum_i (d_i - 1)$.
* `InformationTheory.affineCartesianMinDist`, `InformationTheory.affineCartesianMinDist_zero`,
  `InformationTheory.affineCartesianMinDist_pos`,
  `InformationTheory.affineCartesianMinDist_of_sum_lt`,
  `InformationTheory.affineCartesianMinDist_eq_of_decomp`,
  `InformationTheory.affineCartesianMinDist_sub_mul_ge`: recursive minimum distance function and
  its closed-form product evaluation and step inequality.
* `InformationTheory.hammingMinDist_affineCartesianCode_zero`,
  `InformationTheory.hammingMinDist_affineCartesianCode`,
  `InformationTheory.hammingMinDist_affineCartesianCode_of_decomp`: exact minimum Hamming distance
  of `affineCartesianCode F (u : ℤ) A`.
-/

namespace InformationTheory

public section

noncomputable section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators

section MinimumDistance

private lemma sum_filter_lt_castSucc {m : ℕ} (d : Fin (m + 1) → ℕ) (k : Fin m) :
    (∑ i ∈ Finset.univ.filter (· < k.castSucc), (d i - 1)) =
      ∑ i ∈ Finset.univ.filter (· < k), (Fin.init d i - 1) :=
  Finset.sum_bij (fun i hi ↦ ⟨i.1, lt_trans (Finset.mem_filter.mp hi).2 k.isLt⟩)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩,
      Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_filter_lt_last {m : ℕ} (d : Fin (m + 1) → ℕ) :
    (∑ i ∈ Finset.univ.filter (· < Fin.last m), (d i - 1)) = ∑ i : Fin m, (Fin.init d i - 1) :=
  Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j _ ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩,
      Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_filter_lt_add_le {m : ℕ} (d : Fin m → ℕ) (k : Fin m) {s : Finset (Fin m)}
    (hs : insert k (Finset.univ.filter (· < k)) ⊆ s) :
    (∑ i ∈ Finset.univ.filter (· < k), (d i - 1)) + (d k - 1) ≤ ∑ i ∈ s, (d i - 1) := by
  rw [add_comm, ← Finset.sum_insert (f := fun i ↦ d i - 1)
    (by simp : k ∉ Finset.univ.filter (· < k))]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.zero_le _)

private lemma sum_filter_lt_sub_le {m : ℕ} (d : Fin m → ℕ) {k₁ k₂ : Fin m} (hk : k₁ < k₂) :
    (∑ i ∈ Finset.univ.filter (· < k₁), (d i - 1)) + (d k₁ - 1) ≤
      ∑ i ∈ Finset.univ.filter (· < k₂), (d i - 1) :=
  sum_filter_lt_add_le d k₁ fun i hi ↦ by
    rw [Finset.mem_insert] at hi; rw [Finset.mem_filter]
    exact hi.elim (fun h ↦ ⟨Finset.mem_univ _, h ▸ hk⟩)
      fun hi' ↦ ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.trans hk⟩

/-- **Unique degree decomposition** for `1 ≤ u ≤ ∑ i, (d i - 1)` when `∀ i, 1 < d i`. -/
theorem exists_unique_gridDegreeDecomp {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 1 < d i) {u : ℕ}
    (hu1 : 1 ≤ u) (huK : u ≤ ∑ i, (d i - 1)) :
    ∃! p : Fin m × ℕ,
      1 ≤ p.2 ∧ p.2 ≤ d p.1 - 1 ∧ u = (∑ i ∈ Finset.univ.filter (· < p.1), (d i - 1)) + p.2 := by
  have hex : ∃ p : Fin m × ℕ,
      1 ≤ p.2 ∧ p.2 ≤ d p.1 - 1 ∧ u = (∑ i ∈ Finset.univ.filter (· < p.1), (d i - 1)) + p.2 := by
    induction m generalizing u with
    | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty] at huK; omega
    | succ m ih =>
      let K' := ∑ i : Fin m, (Fin.init d i - 1)
      have hsplit : ∑ i : Fin (m + 1), (d i - 1) = K' + (d (Fin.last m) - 1) :=
        Fin.sum_univ_castSucc _
      by_cases hu' : u ≤ K'
      · obtain ⟨p', hp1, hp2, hpu⟩ := ih (fun i ↦ hd i.castSucc) hu1 hu'
        exact ⟨(p'.1.castSucc, p'.2), hp1, hp2, by rw [sum_filter_lt_castSucc]; exact hpu⟩
      · refine ⟨(Fin.last m, u - K'), by omega, by dsimp only; omega, ?_⟩
        rw [sum_filter_lt_last]; dsimp only; omega
  refine existsUnique_of_exists_of_unique hex ?_
  rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ ⟨hl1₁, hl2₁, hu₁⟩ ⟨hl1₂, hl2₂, hu₂⟩
  dsimp only at hl1₁ hl2₁ hu₁ hl1₂ hl2₂ hu₂
  have hk_eq : k₁ = k₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := sum_filter_lt_sub_le d hlt; omega
    · have := sum_filter_lt_sub_le d hlt; omega
  subst hk_eq; have hl_eq : l₁ = l₂ := by omega
  subst hl_eq; rfl

/-- Recursive minimum distance formula for affine Cartesian codes. -/
def affineCartesianMinDist : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | m + 1, d, u =>
    let d' := Fin.init d; let K' := ∑ i, (d' i - 1)
    if u ≤ K' then affineCartesianMinDist d' u * d (Fin.last m)
    else let ℓ := u - K'; if ℓ ≤ d (Fin.last m) - 1 then d (Fin.last m) - ℓ else 1

/-- At `u = 0`, `affineCartesianMinDist d 0 = ∏ i, d i`. -/
@[simp] theorem affineCartesianMinDist_zero : ∀ {m : ℕ} (d : Fin m → ℕ),
    affineCartesianMinDist d 0 = ∏ i, d i
  | 0, _ => by simp [affineCartesianMinDist]
  | m + 1, d => by
    rw [affineCartesianMinDist, ite_eq_left (Nat.zero_le _), affineCartesianMinDist_zero,
      Fin.prod_univ_castSucc]; rfl

/-- Whenever `∀ i, 0 < d i`, `0 < affineCartesianMinDist d u`. -/
theorem affineCartesianMinDist_pos : ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, 0 < d i) →
    ∀ u : ℕ, 0 < affineCartesianMinDist d u
  | 0, _, _, _ => by simp [affineCartesianMinDist]
  | m + 1, d, hd, u => by
    rw [affineCartesianMinDist]; dsimp only
    split_ifs with h1 h2
    · exact Nat.mul_pos (affineCartesianMinDist_pos (fun i ↦ hd i.castSucc) u) (hd (Fin.last m))
    · have := hd (Fin.last m); have : ∑ i : Fin m, (Fin.init d i - 1) < u := lt_of_not_ge h1; omega
    · exact Nat.zero_lt_one

/-- Above `∑ i, (d i - 1)`, `affineCartesianMinDist d u = 1`. -/
theorem affineCartesianMinDist_of_sum_lt {m : ℕ} {d : Fin m → ℕ} {u : ℕ}
    (hu : ∑ i, (d i - 1) < u) : affineCartesianMinDist d u = 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [affineCartesianMinDist]; dsimp only; rw [Fin.sum_univ_castSucc] at hu
    change ∑ i : Fin m, (Fin.init d i - 1) + (d (Fin.last m) - 1) < u at hu
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma prod_filter_gt_castSucc {m : ℕ} (d : Fin (m + 1) → ℕ) (k : Fin m) :
    (∏ i ∈ Finset.univ.filter (k.castSucc < ·), d i) =
      (∏ i ∈ Finset.univ.filter (k < ·), Fin.init d i) * d (Fin.last m) := by
  have hlast : Fin.last m ∈ Finset.univ.filter (k.castSucc < ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last k⟩
  rw [← Finset.mul_prod_erase _ d hlast, mul_comm (d (Fin.last m))]
  congr 1
  refine Finset.prod_bij (fun i hi ↦ ⟨i.1, ?_⟩) (fun _ hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j hj ↦ ⟨j.castSucc, Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)
  · have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
    have hlt := i.isLt; have hne' : i.1 ≠ m := fun h ↦ hne (Fin.ext h); omega

/-- Closed-form product evaluation of `affineCartesianMinDist d u`. -/
theorem affineCartesianMinDist_eq_of_decomp : ∀ {m : ℕ} {d : Fin m → ℕ},
    (∀ i, 1 < d i) → ∀ {u : ℕ} {p : Fin m × ℕ},
    1 ≤ p.2 → p.2 ≤ d p.1 - 1 →
    u = (∑ i ∈ Finset.univ.filter (· < p.1), (d i - 1)) + p.2 →
    affineCartesianMinDist d u = (d p.1 - p.2) * ∏ i ∈ Finset.univ.filter (p.1 < ·), d i
  | 0, _, _, _, p, _, _, _ => p.1.elim0
  | m + 1, d, hd, u, ⟨k, l⟩, hl1, hl2, hdecomp => by
    dsimp only at hl1 hl2 hdecomp ⊢
    obtain ⟨k', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last k
    · rw [sum_filter_lt_castSucc] at hdecomp
      change l ≤ Fin.init d k' - 1 at hl2
      have hleK : u ≤ ∑ i : Fin m, (Fin.init d i - 1) := by
        have := sum_filter_lt_add_le (Fin.init d) k' (Finset.subset_univ _); omega
      rw [affineCartesianMinDist]; dsimp only
      rw [ite_eq_left hleK,
        affineCartesianMinDist_eq_of_decomp (d := Fin.init d) (p := (k', l))
          (fun i ↦ hd i.castSucc) hl1 hl2 hdecomp, prod_filter_gt_castSucc, mul_assoc]; rfl
    · rw [sum_filter_lt_last] at hdecomp
      rw [affineCartesianMinDist]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hemp : Finset.univ.filter (Fin.last m < ·) = ∅ := by ext j; simp [Fin.le_last j]
      rw [hemp, Finset.prod_empty, mul_one]; omega

private lemma add_one_le_affineCartesianMinDist_sub : ∀ {m : ℕ} {d : Fin m → ℕ},
    (∀ i, 1 < d i) → ∀ {s : ℕ}, s ≤ ∑ i, (d i - 1) →
    s + 1 ≤ affineCartesianMinDist d ((∑ i, (d i - 1)) - s)
  | 0, _, _, s, hs => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs; simp [show s = 0 by omega]
  | m + 1, d, hd, s, hs => by
    have hdm : 1 < d (Fin.last m) := hd (Fin.last m)
    have hsplit : ∑ i : Fin (m + 1), (d i - 1) =
        ∑ i : Fin m, (Fin.init d i - 1) + (d (Fin.last m) - 1) := Fin.sum_univ_castSucc _
    rw [hsplit] at hs ⊢
    by_cases hs_lt : s < d (Fin.last m) - 1
    · rw [affineCartesianMinDist]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [affineCartesianMinDist]; dsimp only; rw [ite_eq_left (by omega)]
      let s' := s - (d (Fin.last m) - 1)
      have hIH := add_one_le_affineCartesianMinDist_sub (d := Fin.init d)
        (fun i ↦ hd i.castSucc) (s := s') (by omega)
      rw [show ∑ i : Fin m, (Fin.init d i - 1) + (d (Fin.last m) - 1) - s =
          ∑ i : Fin m, (Fin.init d i - 1) - s' by omega]
      calc s + 1 = s' + d (Fin.last m) := by omega
        _ ≤ s' * d (Fin.last m) + d (Fin.last m) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right s' (by omega)) _
        _ = (s' + 1) * d (Fin.last m) := by ring
        _ ≤ affineCartesianMinDist (Fin.init d) (∑ i : Fin m, (Fin.init d i - 1) - s') *
              d (Fin.last m) := Nat.mul_le_mul_right _ hIH

private lemma sub_le_mul_sub_of_add_lt {dm ℓ s : ℕ} (hs : ℓ + s + 1 ≤ dm) :
    dm - ℓ ≤ (s + 1) * (dm - (ℓ + s)) := by
  zify [show ℓ ≤ dm by omega, show ℓ + s ≤ dm by omega]
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _
  have h1 : (ℓ : ℤ) + s + 1 ≤ dm := by exact_mod_cast hs
  nlinarith

private lemma mul_sub_le_sub_mul {b ℓ dm t : ℕ} (hb : b ≤ dm) (hℓ : ℓ ≤ b) (ht : t < ℓ) :
    (b - ℓ) * dm ≤ (b - (ℓ - t)) * (dm - t) := by
  zify [hℓ, ht.le, show ℓ - t ≤ b by omega, show ℓ ≤ dm by omega, show t ≤ dm by omega]
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
  nlinarith

private lemma mul_sub_le_mul_sub {b ℓ dm : ℕ} (hb : b ≤ dm) (hℓ : ℓ ≤ b) :
    (b - ℓ) * dm ≤ b * (dm - ℓ) := by
  zify [hℓ, show ℓ ≤ dm by omega]; nlinarith

private lemma affineCartesianMinDist_mul_le_mul_sub :
    ∀ {m : ℕ} {d : Fin m → ℕ} {dm u t : ℕ}, (∀ i, 1 < d i) → Monotone d → (∀ i, d i ≤ dm) →
      1 < dm → u ≤ ∑ i, (d i - 1) → t ≤ min u (dm - 1) →
      affineCartesianMinDist d u * dm ≤ affineCartesianMinDist d (u - t) * (dm - t)
  | 0, _, dm, u, t, _, _, _, _, hu, ht => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hu
    have ht0 : t = 0 := by have := ht.trans (min_le_left _ _); omega
    subst ht0; simp [show u = 0 by omega]
  | m + 1, d, dm, u, t, hd, hmono, hle, hdm, hu, ht => by
    have ht_u : t ≤ u := ht.trans (min_le_left _ _)
    have ht_dm : t ≤ dm - 1 := ht.trans (min_le_right _ _)
    have hb_le : d (Fin.last m) ≤ dm := hle (Fin.last m)
    have hb_gt : 1 < d (Fin.last m) := hd (Fin.last m)
    rw [Fin.sum_univ_castSucc] at hu
    let K' := ∑ i : Fin m, (Fin.init d i - 1); let b := d (Fin.last m)
    change u ≤ K' + (b - 1) at hu
    by_cases huK' : u ≤ K'
    · have hutK' : u - t ≤ K' := (Nat.sub_le u t).trans huK'
      rw [affineCartesianMinDist, ite_eq_left huK', affineCartesianMinDist, ite_eq_left hutK']
      have hIH := affineCartesianMinDist_mul_le_mul_sub (d := Fin.init d) (dm := dm) (u := u)
        (t := t) (fun i ↦ hd i.castSucc)
        (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i ↦ hle i.castSucc) hdm huK' ht
      calc (affineCartesianMinDist (Fin.init d) u * b) * dm
          = b * (affineCartesianMinDist (Fin.init d) u * dm) := by ring
        _ ≤ b * (affineCartesianMinDist (Fin.init d) (u - t) * (dm - t)) :=
            Nat.mul_le_mul_left _ hIH
        _ = (affineCartesianMinDist (Fin.init d) (u - t) * b) * (dm - t) := by ring
    · let ℓ := u - K'
      have hℓ_le_b : ℓ ≤ b := by dsimp only [ℓ]; omega
      have hval_u : affineCartesianMinDist d u = b - ℓ := by
        rw [affineCartesianMinDist]; dsimp only
        rw [ite_eq_right huK', ite_eq_left (by omega)]
      rw [hval_u]
      by_cases hutK' : K' < u - t
      · have hval_ut : affineCartesianMinDist d (u - t) = b - (ℓ - t) := by
          rw [affineCartesianMinDist]; dsimp only
          rw [ite_eq_right (not_le_of_gt hutK'), show (u - t) - K' = ℓ - t by omega,
            ite_eq_left (by omega)]
        rw [hval_ut]
        exact mul_sub_le_sub_mul hb_le hℓ_le_b (by have : K' < u - t := hutK'; omega)
      · have hut_le_K' : u - t ≤ K' := le_of_not_gt hutK'
        rw [affineCartesianMinDist, ite_eq_left hut_le_K']
        let s := K' - (u - t)
        have hlb := add_one_le_affineCartesianMinDist_sub (d := Fin.init d)
          (fun i ↦ hd i.castSucc) (s := s) (Nat.sub_le _ _)
        change s + 1 ≤ affineCartesianMinDist (Fin.init d) (K' - s) at hlb
        rw [show K' - s = u - t by omega] at hlb
        have hts : t = ℓ + s := by dsimp only [s, ℓ]; omega
        have hprod2 := sub_le_mul_sub_of_add_lt (dm := dm) (ℓ := ℓ) (s := s) (by omega)
        rw [← hts] at hprod2
        calc (b - ℓ) * dm ≤ b * (dm - ℓ) := mul_sub_le_mul_sub hb_le hℓ_le_b
          _ ≤ b * ((s + 1) * (dm - t)) := Nat.mul_le_mul_left b hprod2
          _ = (s + 1) * b * (dm - t) := by ring
          _ ≤ (affineCartesianMinDist (Fin.init d) (u - t) * b) * (dm - t) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b hlb)

/-- Step monotonicity inequality for `affineCartesianMinDist`. -/
theorem affineCartesianMinDist_sub_mul_ge {m : ℕ} {d : Fin (m + 1) → ℕ}
    (hd : ∀ i, 1 < d i) (hmono : Monotone d) {u t : ℕ} (ht : t ≤ min u (d (Fin.last m) - 1)) :
    affineCartesianMinDist d u ≤
      affineCartesianMinDist (Fin.init d) (u - t) * (d (Fin.last m) - t) := by
  have ht_u : t ≤ u := ht.trans (min_le_left _ _)
  have ht_dm : t ≤ d (Fin.last m) - 1 := ht.trans (min_le_right _ _)
  have hdm_gt : 1 < d (Fin.last m) := hd (Fin.last m)
  have hfac_pos : 0 < affineCartesianMinDist (Fin.init d) (u - t) :=
    affineCartesianMinDist_pos (fun i ↦ lt_trans Nat.zero_lt_one (hd i.castSucc)) _
  have hdm_sub_pos : 0 < d (Fin.last m) - t := by omega
  by_cases huK' : u ≤ ∑ i : Fin m, (Fin.init d i - 1)
  · rw [affineCartesianMinDist]; dsimp only; rw [ite_eq_left huK']
    exact affineCartesianMinDist_mul_le_mul_sub (fun i ↦ hd i.castSucc)
      (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun i ↦ hmono (Fin.le_last _)) hdm_gt huK' ht
  · rw [affineCartesianMinDist]; dsimp only; rw [ite_eq_right huK']
    by_cases huK : u ≤ (∑ i : Fin m, (Fin.init d i - 1)) + (d (Fin.last m) - 1)
    · rw [ite_eq_left (by omega)]
      let ℓ := u - ∑ i : Fin m, (Fin.init d i - 1)
      by_cases htℓ : t ≤ ℓ
      · calc d (Fin.last m) - ℓ ≤ d (Fin.last m) - t := by dsimp only [ℓ]; omega
          _ = 1 * (d (Fin.last m) - t) := (one_mul _).symm
          _ ≤ affineCartesianMinDist (Fin.init d) (u - t) * (d (Fin.last m) - t) :=
              Nat.mul_le_mul_right _ hfac_pos
      · let s := t - ℓ
        have hlb := add_one_le_affineCartesianMinDist_sub (d := Fin.init d)
          (fun i ↦ hd i.castSucc) (s := s) (by dsimp only [s, ℓ]; omega)
        rw [show (∑ i : Fin m, (Fin.init d i - 1)) - s = u - t by dsimp only [s, ℓ]; omega] at hlb
        have hts : t = ℓ + s := by dsimp only [s, ℓ]; omega
        have hcalc := sub_le_mul_sub_of_add_lt (dm := d (Fin.last m)) (ℓ := ℓ) (s := s)
          (by dsimp only [s, ℓ] at *; omega)
        rw [← hts] at hcalc
        exact hcalc.trans (Nat.mul_le_mul_right _ hlb)
    · rw [ite_eq_right (by omega)]; exact Nat.mul_pos hfac_pos hdm_sub_pos

private def finInitOptionEquiv (m : ℕ) : Fin (m + 1) ≃ Option (Fin m) where
  toFun := Fin.lastCases none some
  invFun o := Option.elim o (Fin.last m) Fin.castSucc
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv o := Option.casesOn o (by simp) (fun _ ↦ by simp)

private lemma mem_support_coeff_last {F : Type*} [Field F] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) F} {t : ℕ} {d' : Fin m →₀ ℕ}
    (hd' : d' ∈ ((MvPolynomial.optionEquivLeft F (Fin m)
      (MvPolynomial.rename (finInitOptionEquiv m) f)).coeff t).support) :
    ∃ d ∈ f.support, (∀ i : Fin m, d' i = d i.castSucc) ∧ t = d (Fin.last m) := by
  rw [MvPolynomial.mem_support_coeff_optionEquivLeft, MvPolynomial.support_rename_of_injective
    (finInitOptionEquiv m).injective, Finset.mem_image] at hd'
  obtain ⟨d, hd_supp, hd_eq⟩ := hd'
  have hval : ∀ o, d'.optionElim t o = d ((finInitOptionEquiv m).symm o) := fun o ↦ by
    have := DFunLike.congr_fun hd_eq o; simpa [Finsupp.mapDomain_equiv_apply] using this.symm
  exact ⟨d, hd_supp, fun i ↦ by simpa [finInitOptionEquiv] using hval (some i),
    by simpa [finInitOptionEquiv] using hval none⟩

private lemma affineCartesianMinDist_le_hammingNorm_gridEvalLinearMap :
    ∀ {m : ℕ} {F : Type*} [Field F] [DecidableEq F] {A : Fin m → Finset F},
      (∀ i, 1 < #(A i)) → Monotone (fun i ↦ #(A i)) → ∀ {u : ℕ} {f : MvPolynomial (Fin m) F},
      f ∈ gridReducedMvPolyDegLE F (u : ℤ) A → f ≠ 0 →
      affineCartesianMinDist (fun i ↦ #(A i)) u ≤ hammingNorm (gridEvalLinearMap F A f)
  | 0, F, _, _, A, _, _, u, f, hf, hf0 => by
    have hev_ne : gridEvalLinearMap F A f ≠ 0 := fun h0 ↦ by
      have hev : gridReducedMvPolyEvalEquiv F A
          ⟨f, gridReducedMvPolyDegLE_le_gridReducedMvPolySubmodule F (u : ℤ) A hf⟩ = 0 := by
        ext x; rw [gridReducedMvPolyEvalEquiv_apply, ← gridEvalLinearMap_apply]; exact congrFun h0 x
      have heq0 : (⟨f, gridReducedMvPolyDegLE_le_gridReducedMvPolySubmodule F (u : ℤ) A hf⟩ :
          gridReducedMvPolySubmodule F A) = 0 :=
        (gridReducedMvPolyEvalEquiv F A).injective (by simpa using hev)
      exact hf0 (congrArg Subtype.val heq0)
    rw [affineCartesianMinDist, Nat.succ_le_iff, hammingNorm_pos_iff]; exact hev_ne
  | m + 1, F, _, _, A, hA_gt, hA_mono, u, f, hf, hf0 => by
    let e := finInitOptionEquiv m
    let P := MvPolynomial.optionEquivLeft F (Fin m) (MvPolynomial.rename e f)
    have hP_ne : P ≠ 0 := (MvPolynomial.optionEquivLeft F (Fin m)).injective.ne fun h ↦
      hf0 ((MvPolynomial.rename_injective e e.injective) (by simpa using h))
    let t := P.natDegree; let ft := P.leadingCoeff; let A' := Fin.init A
    have hft_ne : ft ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hft_mem : ft ∈ gridReducedMvPolyDegLE F ((u - t : ℕ) : ℤ) A' :=
      mem_gridReducedMvPolyDegLE_iff.mpr fun d' hd' ↦ by
        obtain ⟨d, hd_supp, hd_i, hd_last⟩ := mem_support_coeff_last hd'
        have hd_cond := mem_gridReducedMvPolyDegLE_iff.mp hf d hd_supp
        have hsum_d : (∑ i : Fin m, d' i) + t = ∑ j : Fin (m + 1), d j := by
          rw [Fin.sum_univ_castSucc, ← hd_last]
          exact congrArg (· + t) (Finset.sum_congr rfl fun i _ ↦ hd_i i)
        have hd_sum_le : ∑ j : Fin (m + 1), d j ≤ u := by
          have := hd_cond.2; rw [← Nat.cast_sum] at this; exact Nat.cast_le.mp this
        rw [← Nat.cast_sum]
        exact ⟨fun i ↦ hd_i i ▸ hd_cond.1 i.castSucc, Nat.cast_le.mpr (by omega)⟩
    have ht_le_min : t ≤ min u (#(A (Fin.last m)) - 1) := by
      obtain ⟨d', hd'⟩ := MvPolynomial.support_nonempty.mpr hft_ne
      obtain ⟨d, hd_supp, -, hd_last⟩ := mem_support_coeff_last hd'
      have hd_cond := mem_gridReducedMvPolyDegLE_iff.mp hf d hd_supp
      have hd_sum_le : ∑ j : Fin (m + 1), d j ≤ u := by
        have := hd_cond.2; rw [← Nat.cast_sum] at this; exact Nat.cast_le.mp this
      have ht_le_sum : t ≤ ∑ j : Fin (m + 1), d j := by
        dsimp only [t]; rw [hd_last]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      have ht_lt_last : t < #(A (Fin.last m)) := by
        dsimp only [t]; rw [hd_last]; exact hd_cond.1 (Fin.last m)
      exact le_min (ht_le_sum.trans hd_sum_le) (Nat.le_sub_one_of_lt ht_lt_last)
    have hIH := affineCartesianMinDist_le_hammingNorm_gridEvalLinearMap (A := A')
      (fun i ↦ hA_gt i.castSucc) (fun i j hij ↦ hA_mono (Fin.castSucc_le_castSucc_iff.mpr hij))
      hft_mem hft_ne
    let gridEquiv : ↥(cartesianGrid A') × ↥(A (Fin.last m)) ≃ ↥(cartesianGrid A) :=
      { toFun := fun p ↦ ⟨Fin.snoc p.1.1 p.2.1, mem_cartesianGrid_iff.mpr
          (Fin.lastCases (by simp [p.2.2]) (fun i ↦ by
            simpa [A', Fin.init_def] using (mem_cartesianGrid_iff.mp p.1.2) i))⟩
        invFun := fun x ↦ (⟨Fin.init x.1, mem_cartesianGrid_iff.mpr fun i ↦
          (mem_cartesianGrid_iff.mp x.2) i.castSucc⟩,
          ⟨x.1 (Fin.last m), (mem_cartesianGrid_iff.mp x.2) (Fin.last m)⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext i <;> simp
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext <|
          Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init_def])) }
    have hwt_eq : hammingNorm (gridEvalLinearMap F A f) =
        ∑ x' : ↥(cartesianGrid A'), #(Finset.univ.filter fun y : ↥(A (Fin.last m)) ↦
          MvPolynomial.eval (Fin.snoc x'.1 y.1) f ≠ 0) := by
      have hcard_eq : hammingNorm (gridEvalLinearMap F A f) =
          #(Finset.univ.filter fun p : ↥(cartesianGrid A') × ↥(A (Fin.last m)) ↦
            MvPolynomial.eval (Fin.snoc p.1.1 p.2.1) f ≠ 0) := by
        rw [hammingNorm]
        refine Finset.card_bij (fun x _ ↦ gridEquiv.symm x) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ gridEquiv.symm.injective h)
          (fun p hp ↦ ⟨gridEquiv p, by simpa [gridEquiv] using hp, gridEquiv.left_inv p⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEvalLinearMap_apply] at hx ⊢
        have hsnoc : Fin.snoc (Fin.init x.1) (x.1 (Fin.last m)) = x.1 :=
          funext <| Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init_def])
        simpa [gridEquiv, hsnoc] using hx
      rw [hcard_eq, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x' _ ↦ (Finset.card_filter _ _).symm
    have hfiber_lb : ∀ x' : ↥(cartesianGrid A'), gridEvalLinearMap F A' ft x' ≠ 0 →
        #(A (Fin.last m)) - t ≤ #(Finset.univ.filter fun y : ↥(A (Fin.last m)) ↦
          MvPolynomial.eval (Fin.snoc x'.1 y.1) f ≠ 0) := fun x' hx' ↦ by
      let q : Polynomial F := Polynomial.map (MvPolynomial.eval x'.1) P
      have hq_coeff : q.coeff t = gridEvalLinearMap F A' ft x' := by
        rw [Polynomial.coeff_map, gridEvalLinearMap_apply]; rfl
      have hq_ne : q ≠ 0 := fun h0 ↦ hx' (by rw [← hq_coeff, h0, Polynomial.coeff_zero])
      have heval_q : ∀ y : F, MvPolynomial.eval (Fin.snoc x'.1 y) f = q.eval y := fun y ↦ by
        have hcomp : Fin.snoc x'.1 y = (fun o ↦ Option.elim o y x'.1) ∘ e :=
          funext <| Fin.lastCases (by simp [e, finInitOptionEquiv])
            (fun i ↦ by simp [e, finInitOptionEquiv])
        rw [hcomp, ← MvPolynomial.eval_rename, MvPolynomial.optionEquivLeft_elim_eval]
      let Z := Finset.univ.filter fun y : ↥(A (Fin.last m)) ↦ q.eval y.1 = 0
      have hZ_card : #Z ≤ t := by
        have himg : Z.image (Subtype.val : ↥(A (Fin.last m)) → F) ⊆ q.roots.toFinset := by
          intro a ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
          exact (Finset.mem_filter.mp hy).2
        calc #Z = #(Z.image (Subtype.val : ↥(A (Fin.last m)) → F)) :=
              (Finset.card_image_of_injective Z Subtype.val_injective).symm
          _ ≤ #q.roots.toFinset := Finset.card_le_card himg
          _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
          _ ≤ q.natDegree := Polynomial.card_roots' q
          _ ≤ t := Polynomial.natDegree_map_le
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ↥(A (Fin.last m)))) (fun y ↦ q.eval y.1 = 0)
      rw [Finset.card_univ, Fintype.card_coe] at hpart
      have hfilt_eq : (Finset.univ.filter fun y : ↥(A (Fin.last m)) ↦
          MvPolynomial.eval (Fin.snoc x'.1 y.1) f ≠ 0) =
          Finset.univ.filter fun y : ↥(A (Fin.last m)) ↦ ¬ q.eval y.1 = 0 := by
        ext y; simp [heval_q y.1]
      rw [hfilt_eq]; change #Z + _ = #(A (Fin.last m)) at hpart; omega
    have hprod_lb : hammingNorm (gridEvalLinearMap F A' ft) * (#(A (Fin.last m)) - t) ≤
        hammingNorm (gridEvalLinearMap F A f) := by
      rw [hwt_eq]
      have hsupp_eq : hammingNorm (gridEvalLinearMap F A' ft) =
          #(Finset.univ.filter fun x' : ↥(cartesianGrid A') ↦ gridEvalLinearMap F A' ft x' ≠ 0) :=
        (rfl)
      rw [hsupp_eq, ← smul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun x' hx' ↦ hfiber_lb x' (Finset.mem_filter.mp hx').2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _)
    exact (affineCartesianMinDist_sub_mul_ge hA_gt hA_mono ht_le_min).trans
      (le_trans (Nat.mul_le_mul_right _ hIH) hprod_lb)

private lemma degreeOf_sub_le {R σ : Type*} [CommRing R] (k : σ) (p q : MvPolynomial σ R) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [MvPolynomial.degreeOf_le_iff]; intro d hd
  classical
  rw [sub_eq_add_neg] at hd
  exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim
    (fun h ↦ le_max_of_le_left (MvPolynomial.degreeOf_le_iff.mp le_rfl d h))
    (fun h ↦ le_max_of_le_right (MvPolynomial.degreeOf_le_iff.mp le_rfl d (by simpa using h)))

private lemma degreeOf_prod_le_sum {R σ ι : Type*} [CommRing R] (k : σ)
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).degreeOf k ≤ ∑ i ∈ s, (f i).degreeOf k := by
  classical
  rw [MvPolynomial.degreeOf_def]
  refine (Multiset.count_le_of_le k MvPolynomial.degrees_prod_le).trans ?_
  rw [Multiset.count_sum']
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (MvPolynomial.degreeOf_def k (f i)).symm)

private lemma degreeOf_X_sub_C_le {R : Type*} [CommRing R] {m : ℕ} (k i : Fin m) (γ : R) :
    (MvPolynomial.X i - MvPolynomial.C γ).degreeOf k ≤ if i = k then 1 else 0 := by
  refine (degreeOf_sub_le k (MvPolynomial.X i) (MvPolynomial.C γ)).trans ?_
  rw [MvPolynomial.degreeOf_C, Nat.max_zero, MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hsub := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset (s := Finsupp.single i 1) (a := (1 : R)) hd)
  subst hsub; split_ifs with hik
  · subst hik; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm hik)]

private lemma exists_witness_gridEval_of_decomp {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {A : Fin m → Finset F} (hA : ∀ i, 1 < #(A i)) {u : ℕ} {p : Fin m × ℕ}
    (hp1 : 1 ≤ p.2) (hp2 : p.2 ≤ #(A p.1) - 1)
    (hdecomp : u = (∑ i ∈ Finset.univ.filter (· < p.1), (#(A i) - 1)) + p.2) :
    ∃ f ∈ gridReducedMvPolyDegLE F (u : ℤ) A,
      gridEvalLinearMap F A f ≠ 0 ∧
        hammingNorm (gridEvalLinearMap F A f) =
          (#(A p.1) - p.2) * ∏ i ∈ Finset.univ.filter (p.1 < ·), #(A i) := by
  classical
  choose a ha using fun i ↦ Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hA i))
  obtain ⟨Sk, hSk_sub, hSk_card⟩ := Finset.exists_subset_card_eq (hp2.trans (Nat.sub_le _ _))
  let S : Fin m → Finset F := fun i ↦
    if i < p.1 then (A i).erase (a i) else if i = p.1 then Sk else ∅
  let f : MvPolynomial (Fin m) F :=
    ∏ i : Fin m, ∏ γ ∈ S i, (MvPolynomial.X i - MvPolynomial.C γ)
  have hpart : (Finset.univ : Finset (Fin m)) =
      insert p.1 (Finset.univ.filter (· < p.1)) ∪ Finset.univ.filter (p.1 < ·) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy i p.1 with h' | rfl | h' <;> simp [*]
  have hdisj :
      Disjoint (insert p.1 (Finset.univ.filter (· < p.1))) (Finset.univ.filter (p.1 < ·)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_insert.mp hi1 with rfl | hi1'
    · exact lt_irrefl _ (Finset.mem_filter.mp hi2).2
    · exact lt_irrefl _ ((Finset.mem_filter.mp hi1').2.trans (Finset.mem_filter.mp hi2).2)
  have hf_mem : f ∈ gridReducedMvPolyDegLE F (u : ℤ) A := by
    refine mem_gridReducedMvPolyDegLE_iff_totalDegree_le.mpr ⟨?_, ?_⟩
    · rw [mem_gridReducedMvPolySubmodule_iff_degreeOf_lt fun i ↦ lt_trans Nat.zero_lt_one (hA i)]
      intro k
      have hfac : ∀ i : Fin m, (∏ γ ∈ S i, (MvPolynomial.X i - MvPolynomial.C γ)).degreeOf k ≤
          if i = k then #(S k) else 0 := fun i ↦ (degreeOf_prod_le_sum k _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ if i = k then 1 else 0) fun γ _ ↦
          degreeOf_X_sub_C_le k i γ).trans <| by split_ifs with hik <;> simp [hik]
      have hdeg_k : f.degreeOf k ≤ #(S k) := (degreeOf_prod_le_sum k Finset.univ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hfac i).trans (by simp))
      refine hdeg_k.trans_lt ?_
      dsimp only [S]; split_ifs with h1 h2
      · rw [Finset.card_erase_of_mem (ha k)]; have := hA k; omega
      · rw [h2, hSk_card]; have := hA p.1; omega
      · exact lt_trans Nat.zero_lt_one (hA k)
    · refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
      have hfac_tot : ∀ i : Fin m,
          (∏ γ ∈ S i, (MvPolynomial.X i - MvPolynomial.C γ)).totalDegree ≤ #(S i) := fun i ↦
        (MvPolynomial.totalDegree_finsetProd _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ 1) fun γ _ ↦ (MvPolynomial.totalDegree_sub _ _).trans
            (by simp [MvPolynomial.totalDegree_X])).trans (by simp))
      refine (Finset.sum_le_sum fun i _ ↦ hfac_tot i).trans ?_
      conv_lhs => rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have h1 : #(S p.1) = p.2 := by simp [S, hSk_card]
      have h2 : ∑ i ∈ Finset.univ.filter (· < p.1), #(S i) =
          ∑ i ∈ Finset.univ.filter (· < p.1), (#(A i) - 1) := Finset.sum_congr rfl fun i hi ↦ by
        simp [S, (Finset.mem_filter.mp hi).2, Finset.card_erase_of_mem (ha i)]
      have h3 : ∑ i ∈ Finset.univ.filter (p.1 < ·), #(S i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hg := (Finset.mem_filter.mp hi).2; simp [S, not_lt_of_gt hg, hg.ne']
      rw [h1, h2, h3, add_zero, add_comm, ← hdecomp]
  let B : Fin m → Finset F := fun i ↦
    if i < p.1 then {a i} else if i = p.1 then A p.1 \ Sk else A i
  have hsupp_eq : (Finset.univ.filter fun x : ↥(cartesianGrid A) ↦
      gridEvalLinearMap F A f x ≠ 0) = Finset.univ.filter fun x ↦ x.1 ∈ cartesianGrid B := by
    ext x; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, gridEvalLinearMap_apply, mem_cartesianGrid_iff]
    rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff]
    constructor
    · intro h i; have hi_mem := (mem_cartesianGrid_iff.mp x.2) i
      have hi' := h i (Finset.mem_univ i)
      rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hi'
      dsimp only [B]; split_ifs with h1 h2
      · rw [Finset.mem_singleton]; by_contra hneq
        have hne := hi' (x.1 i) (by simpa [S, h1] using Finset.mem_erase.mpr ⟨hneq, hi_mem⟩)
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_ne_zero] at hne
        exact hne rfl
      · subst h2; refine Finset.mem_sdiff.mpr ⟨hi_mem, fun hs ↦ ?_⟩
        have hne := hi' (x.1 p.1) (by simp [S, hs])
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_ne_zero] at hne
        exact hne rfl
      · exact hi_mem
    · intro h i _; rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro γ hγ; rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
      intro heq; have hBi := h i; dsimp only [B] at hBi; dsimp only [S] at hγ
      split_ifs at hBi hγ with h1 h2
      · rw [Finset.mem_singleton] at hBi; rw [Finset.mem_erase] at hγ
        exact hγ.1 (heq.symm.trans hBi)
      · exact (Finset.mem_sdiff.mp hBi).2 (heq ▸ hγ)
      · exact absurd hγ (Finset.notMem_empty _)
  have hwt_val : hammingNorm (gridEvalLinearMap F A f) =
      (#(A p.1) - p.2) * ∏ i ∈ Finset.univ.filter (p.1 < ·), #(A i) := by
    have hcard_B : #(Finset.univ.filter fun x : ↥(cartesianGrid A) ↦ x.1 ∈ cartesianGrid B) =
        #(cartesianGrid B) := Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h) fun b hb ↦
      ⟨⟨b, mem_cartesianGrid_iff.mpr fun i ↦ by
        have hbi := (mem_cartesianGrid_iff.mp hb) i; dsimp only [B] at hbi
        split_ifs at hbi with h1 h2
        · rw [Finset.mem_singleton] at hbi; exact hbi ▸ ha i
        · subst h2; exact (Finset.mem_sdiff.mp hbi).1
        · exact hbi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    change #(Finset.univ.filter fun x : ↥(cartesianGrid A) ↦ gridEvalLinearMap F A f x ≠ 0) = _
    rw [hsupp_eq, hcard_B, card_cartesianGrid]
    conv_lhs => rw [hpart, Finset.prod_union hdisj, Finset.prod_insert (by simp)]
    have h1 : #(B p.1) = #(A p.1) - p.2 := by
      simp [B, Finset.card_sdiff_of_subset hSk_sub, hSk_card]
    have h2 : ∏ i ∈ Finset.univ.filter (· < p.1), #(B i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [B, (Finset.mem_filter.mp hi).2]
    have h3 : ∏ i ∈ Finset.univ.filter (p.1 < ·), #(B i) =
        ∏ i ∈ Finset.univ.filter (p.1 < ·), #(A i) := Finset.prod_congr rfl fun i hi ↦ by
      have hg := (Finset.mem_filter.mp hi).2; simp [B, not_lt_of_gt hg, hg.ne']
    rw [h1, h2, h3, mul_one]
  have hne0 : gridEvalLinearMap F A f ≠ 0 := by
    rw [← hammingNorm_pos_iff, hwt_val]
    exact Nat.mul_pos (by omega) (Finset.prod_pos fun i _ ↦ lt_trans Nat.zero_lt_one (hA i))
  exact ⟨f, hf_mem, hne0, hwt_val⟩

/-- At `u = 0`, whenever `∀ i, (A i).Nonempty`, `hammingMinDist = ∏ i, #(A i)`. -/
@[simp] theorem hammingMinDist_affineCartesianCode_zero (F : Type*) [Field F] [DecidableEq F]
    {m : ℕ} {A : Fin m → Finset F} (hA : ∀ i, (A i).Nonempty) :
    (affineCartesianCode F 0 A : Set (↥(cartesianGrid A) → F)).hammingMinDist = ∏ i, #(A i) := by
  rw [affineCartesianCode_zero F hA, hammingMinDist_repetitionCode, Fintype.card_coe,
    card_cartesianGrid]

/-- **López–Rentería-Márquez–Villarreal minimum distance theorem**. -/
theorem hammingMinDist_affineCartesianCode (F : Type*) [Field F] [DecidableEq F] {m : ℕ}
    {A : Fin m → Finset F} (hA_gt : ∀ i, 1 < #(A i)) (hA_mono : Monotone fun i ↦ #(A i))
    {u : ℕ} (huK : u ≤ ∑ i, (#(A i) - 1)) :
    (affineCartesianCode F (u : ℤ) A : Set (↥(cartesianGrid A) → F)).hammingMinDist =
      affineCartesianMinDist (fun i ↦ #(A i)) u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hA : ∀ i, (A i).Nonempty := fun i ↦ Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hA_gt i))
    rw [Nat.cast_zero, hammingMinDist_affineCartesianCode_zero F hA, affineCartesianMinDist_zero]
  · have hne : affineCartesianCode F (u : ℤ) A ≠ ⊥ := fun hbot ↦ by
      have hdim := finrank_affineCartesianCode F (u : ℤ) A; rw [hbot, finrank_bot] at hdim
      have h0 : (0 : Fin m → ℕ) ∈ gridReducedExponentsLE A (u : ℤ) :=
        mem_gridReducedExponentsLE_iff.mpr ⟨fun i ↦ lt_trans Nat.zero_lt_one (hA_gt i), by simp⟩
      have hpos : 0 < #(gridReducedExponentsLE A (u : ℤ)) := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    have hlb : affineCartesianMinDist (fun i ↦ #(A i)) u ≤
        ((affineCartesianCode F (u : ℤ) A).toAddSubgroup :
          Set (↥(cartesianGrid A) → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ hne (Submodule.toAddSubgroup_injective h))]
      intro x hx hx0
      obtain ⟨f, hf, rfl⟩ := mem_affineCartesianCode_iff.mp hx
      exact affineCartesianMinDist_le_hammingNorm_gridEvalLinearMap hA_gt hA_mono hf
        (fun h ↦ hx0 (by simp [h]))
    obtain ⟨p, hp1, hp2, hdecomp⟩ :=
      (exists_unique_gridDegreeDecomp hA_gt (Nat.one_le_iff_ne_zero.mpr hu0) huK).exists
    obtain ⟨f, hf, hfev, hwt⟩ := exists_witness_gridEval_of_decomp hA_gt hp1 hp2 hdecomp
    have hub : (affineCartesianCode F (u : ℤ) A :
        Set (↥(cartesianGrid A) → F)).hammingMinDist ≤
        affineCartesianMinDist (fun i ↦ #(A i)) u := by
      rw [affineCartesianMinDist_eq_of_decomp hA_gt hp1 hp2 hdecomp, ← hwt]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
        (mem_affineCartesianCode_iff.mpr ⟨f, hf, rfl⟩) hfev
    exact le_antisymm hub (by simpa only [Submodule.coe_toAddSubgroup] using hlb)

/-- Closed-form minimum distance of `affineCartesianCode F (u : ℤ) A` at `u` decomposed as
`(∑ i < p.1, (#(A i) - 1)) + p.2`. -/
theorem hammingMinDist_affineCartesianCode_of_decomp (F : Type*) [Field F] [DecidableEq F]
    {m : ℕ} {A : Fin m → Finset F} (hA_gt : ∀ i, 1 < #(A i))
    (hA_mono : Monotone fun i ↦ #(A i)) {u : ℕ} {p : Fin m × ℕ} (hp1 : 1 ≤ p.2)
    (hp2 : p.2 ≤ #(A p.1) - 1)
    (hdecomp : u = (∑ i ∈ Finset.univ.filter (· < p.1), (#(A i) - 1)) + p.2) :
    (affineCartesianCode F (u : ℤ) A : Set (↥(cartesianGrid A) → F)).hammingMinDist =
      (#(A p.1) - p.2) * ∏ i ∈ Finset.univ.filter (p.1 < ·), #(A i) := by
  have huK : u ≤ ∑ i, (#(A i) - 1) := by
    have := sum_filter_lt_add_le (fun i ↦ #(A i)) p.1 (Finset.subset_univ _); omega
  rw [hammingMinDist_affineCartesianCode F hA_gt hA_mono huK,
    affineCartesianMinDist_eq_of_decomp hA_gt hp1 hp2 hdecomp]

end MinimumDistance

end

end

end InformationTheory
