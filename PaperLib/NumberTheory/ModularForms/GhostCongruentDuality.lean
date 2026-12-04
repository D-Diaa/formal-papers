/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostPuncturedSteps
public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDualityPairing
import PaperLib.NumberTheory.ModularForms.GhostGouveaBound
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Congruent-Weight Ghost Slopes, Atkin–Lehner Pairing, and Theta-Shift Identity

This module proves unconditionally under standard Lean axioms the three remaining structural parts
of Proposition 4.18 of Liu–Truong–Xiao–Zhao for Bergdall–Pollack ghost series:

1. **Newform slopes at congruent classical weights** (`ghostNewformClassicalSlope`): for `7 ≤ p`,
   `1 ≤ a ≤ p - 4`, `s < p - 1`, and `d_k^ur ≤ i < d_k^Iw - d_k^ur` at a congruent weight
   `k = ghostWeight p a s k_bullet`, every newform classical ghost slope equals `(k - 2) / 2`.
2. **Atkin–Lehner slope pairing at congruent classical weights**
   (`ghostCongruentAtkinLehnerPairing`): for `i < d_k^ur` at a congruent weight `k`, the `i`-th
   unramified ghost slope and the `(d_k^Iw - 1 - i)`-th anti-unramified ghost slope sum to
   `k - 1`.
3. **General theta-shift slope identity** (`ghostThetaShift`): for every classical weight `k₀ ≥ 2`
   (both congruent and non-congruent), shifting the index by `d_{k₀}^Iw` satisfies
   `ghostClassicalSlope p a s k₀ (d_{k₀}^Iw + i) =`
   `(k₀ - 1) + ghostClassicalSlope p a s' (2 - k₀) i` where `s' = modSubOne p (s + 1 - k₀)`.

## Main definitions

None; this module proves theorems on the canonical carriers
`ModularForm.GhostSeries.ghostClassicalSlope`, `ModularForm.GhostSeries.ghostWeight`,
`ModularForm.GhostSeries.unramifiedClassicalRank`, `ModularForm.GhostSeries.iwahoriClassicalRank`,
`ModularForm.GhostSeries.deltaShift`, and `ModularForm.GhostSeries.modSubOne`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostNewformClassicalSlope`
* `PaperLib.ModularForm.GhostSeries.ghostCongruentAtkinLehnerPairing`
* `PaperLib.ModularForm.GhostSeries.ghostThetaShift`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 4.18.
-/

public section

open ModularForm.GhostSeries Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Congruent Atkin–Lehner identities on `ghostHatVal` -/

private lemma congruent_al_hatVal_identities {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    let H : ℕ → ℝ := ghostHatVal p a s {k_bullet} k₀
    (∀ n ≤ d_ur, H (d - n) - H d = H n - (n : ℝ) * ((k₀ : ℝ) - 1)) ∧
      2 * H d = (d : ℝ) * ((k₀ : ℝ) - 1) - (newClassicalRank p a s k_bullet : ℝ) ∧
      (∀ n ≤ d_ur,
        H n - H d - ((n : ℝ) - (d : ℝ)) * ((k₀ : ℝ) - 1) =
          H (d - n) + (newClassicalRank p a s k_bullet : ℝ)) := by
  intro k₀ d_ur d H
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hdnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
  have hdur_cast : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet :=
    Int.toNat_of_nonneg hdur_nn
  have hd_cast : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by
    rw [newClassicalRank_eq] at hdnew_nn; dsimp [d]; omega
  have h2dur_le_d : 2 * d_ur ≤ d := by rw [newClassicalRank_eq] at hdnew_nn; omega
  have hal_id : ∀ n ≤ d_ur, H (d - n) - H d = H n - (n : ℝ) * ((k₀ : ℝ) - 1) := by
    intro n; induction n with
    | zero => intro _; simp [H, ghostHatVal_zero]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hs' := ghostHatVal_congruent_al_step hp ha1 ha2 hs (n := n) (k_bullet := k_bullet)
        (by omega)
      change (H (n + 1) - H n) + (H (d - n) - H (d - 1 - n)) = (k₀ : ℝ) - 1 at hs'
      rw [show d - 1 - n = d - (n + 1) by omega] at hs'; push_cast; linarith
  have hpd := ghostPuncturedDuality p hp ha1 ha2 hs k_bullet 0 (by simpa using hdnew_nn)
  have hidx1 : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k_bullet - ((0 : ℕ) : ℤ)).toNat = d - d_ur := by omega
  have hidx2 : (unramifiedClassicalRank p a s k_bullet + ((0 : ℕ) : ℤ)).toNat = d_ur := by omega
  rw [hidx1, hidx2] at hpd
  have hval_eq : ∀ r, (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s r {k_bullet}).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀ =
      H r := fun r ↦ by
    dsimp [H, k₀]; rw [ghostHatVal_eval_congruent (by omega) r k_bullet, WithTop.untop₀_coe]
  have hpd' : H (d - d_ur) - H d_ur =
      ((k₀ : ℝ) - 2) * ((newClassicalRank p a s k_bullet : ℝ) / 2) := by
    rw [hval_eq, hval_eq] at hpd; simp only [Nat.cast_zero, sub_zero] at hpd
    dsimp [k₀]; exact hpd
  have hd_new_real : (newClassicalRank p a s k_bullet : ℝ) = (d : ℝ) - 2 * (d_ur : ℝ) := by
    rw [newClassicalRank_eq]
    exact_mod_cast (show 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      2 * unramifiedClassicalRank p a s k_bullet = (d : ℤ) - 2 * (d_ur : ℤ) by omega)
  have h2Hd : 2 * H d = (d : ℝ) * ((k₀ : ℝ) - 1) - (newClassicalRank p a s k_bullet : ℝ) := by
    have := hal_id d_ur le_rfl; rw [hd_new_real] at hpd' ⊢; linarith
  exact ⟨hal_id, h2Hd, fun n hn ↦ by linarith [hal_id n hn, h2Hd]⟩

/-! ### 2. Convex sequence helpers and supporting-line reductions -/

private lemma isConvexSeq_affine (a b : ℝ) :
    TauCeti.IsConvexSeq (fun n : ℕ ↦ WithTop.some (a + b * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le]
  refine ⟨by rw [show {n : ℕ | WithTop.some (a + b * (n : ℝ)) ≠ ⊤} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]; exact Set.ordConnected_univ,
    fun n _ _ ↦ by
      change 2 * (a + b * ((n + 1 : ℕ) : ℝ)) ≤ (a + b * (n : ℝ)) + (a + b * ((n + 2 : ℕ) : ℝ))
      push_cast; linarith⟩

private lemma isConvexSeq_add_affine {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h) (α β : ℝ) :
    TauCeti.IsConvexSeq (fun n ↦ h n + WithTop.some (α + β * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le] at hh ⊢
  have hne : ∀ n, h n + WithTop.some (α + β * (n : ℝ)) ≠ ⊤ ↔ h n ≠ ⊤ := fun n ↦ by
    cases h n with
    | top => simp
    | coe r => exact ⟨fun _ ↦ WithTop.coe_ne_top, fun _ ↦ WithTop.coe_ne_top⟩
  refine ⟨by convert hh.1 using 1; ext n; exact hne n, fun n hn0 hn2 ↦ ?_⟩
  rw [hne] at hn0 hn2; have hn1 : h (n + 1) ≠ ⊤ := hh.1.out hn0 hn2 ⟨by omega, by omega⟩
  have hun : ∀ m, h m ≠ ⊤ → (h m + WithTop.some (α + β * (m : ℝ))).untop₀ =
      (h m).untop₀ + (α + β * (m : ℝ)) := fun m hm ↦ by
    cases hm_eq : h m with
    | top => exact (hm hm_eq).elim
    | coe r => rfl
  rw [hun n hn0, hun (n + 1) hn1, hun (n + 2) hn2]; have := hh.2 n hn0 hn2; push_cast; linarith

private lemma lce_add_affine {A : ℕ → WithTop ℝ} (hA : TauCeti.IsAdmissible A) (α β : ℝ) :
    TauCeti.lowerConvexEnvelope (fun n ↦ A n + WithTop.some (α + β * (n : ℝ))) =
      fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ)) := by
  let B : ℕ → WithTop ℝ := fun n ↦ A n + WithTop.some (α + β * (n : ℝ))
  have hadd : ∀ x y : ℝ, WithTop.some x + WithTop.some y = WithTop.some (x + y) := fun _ _ ↦ rfl
  have hB : TauCeti.IsAdmissible B := by
    rw [TauCeti.isAdmissible_iff] at hA ⊢; obtain ⟨c, m, hcm⟩ := hA
    refine ⟨c + α, m + β, fun n ↦ ?_⟩
    change WithTop.some (c + α + (m + β) * (n : ℝ)) ≤ A n + WithTop.some (α + β * (n : ℝ))
    rw [show c + α + (m + β) * (n : ℝ) = c + m * (n : ℝ) + (α + β * (n : ℝ)) by ring, ← hadd]
    exact add_le_add (hcm n) le_rfl
  have hle1 : (fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope B := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope A) α β)
    fun n ↦ add_le_add (TauCeti.lowerConvexEnvelope_le hA n) le_rfl
  have hle2' : (fun n ↦ TauCeti.lowerConvexEnvelope B n + WithTop.some (-α + (-β) * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope A := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope B) (-α) (-β)) fun n ↦ by
      have h1 := add_le_add (TauCeti.lowerConvexEnvelope_le hB n)
        (le_rfl : WithTop.some (-α + (-β) * (n : ℝ)) ≤ _)
      change _ ≤ A n + WithTop.some (α + β * (n : ℝ)) + WithTop.some (-α + (-β) * (n : ℝ)) at h1
      rw [add_assoc, hadd, show α + β * (n : ℝ) + (-α + (-β) * (n : ℝ)) = 0 by ring] at h1
      exact h1.trans_eq (add_zero _)
  ext n; refine le_antisymm ?_ (hle1 n)
  have h2 := add_le_add (hle2' n) (le_rfl : WithTop.some (α + β * (n : ℝ)) ≤ _)
  rw [add_assoc, hadd, show -α + (-β) * (n : ℝ) + (α + β * (n : ℝ)) = 0 by ring] at h2
  exact (add_zero _).symm.trans_le h2

private lemma lce_truncate_of_supporting_line {v : ℕ → WithTop ℝ} {d : ℕ} {vd c : ℝ}
    (hv0 : v 0 ≠ ⊤) (hvd : v d = WithTop.some vd)
    (hsupp : ∀ n : ℕ, WithTop.some (vd + ((n : ℝ) - (d : ℝ)) * c) ≤ v n) :
    ∀ n ≤ d, TauCeti.lowerConvexEnvelope v n =
      TauCeti.lowerConvexEnvelope (fun m ↦ if m ≤ d then v m else ⊤) n := by
  let trunc : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then v m else ⊤
  let L : ℕ → WithTop ℝ := fun m ↦ WithTop.some (vd - (d : ℝ) * c + c * (m : ℝ))
  have hL_eq : ∀ m : ℕ, L m = WithTop.some (vd + ((m : ℝ) - (d : ℝ)) * c) := fun m ↦
    congrArg WithTop.some (by ring)
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_iff.mpr ⟨vd - (d : ℝ) * c, c, fun n ↦ (hL_eq n).trans_le (hsupp n)⟩
  have htr_adm : TauCeti.IsAdmissible trunc :=
    TauCeti.isAdmissible_of_forall_gt (p := d) fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]
  have hle1 : TauCeti.lowerConvexEnvelope v ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.lowerConvexEnvelope_mono hv_adm fun m ↦ by dsimp [trunc]; split_ifs <;> simp
  have hL_le_lce : L ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.le_lowerConvexEnvelope (isConvexSeq_affine (vd - (d : ℝ) * c) c) fun m ↦ by
      change L m ≤ if m ≤ d then v m else ⊤
      split_ifs <;> [exact (hL_eq m).trans_le (hsupp m); exact le_top]
  have hlce_d : TauCeti.lowerConvexEnvelope trunc d = WithTop.some vd := by
    rw [TauCeti.lowerConvexEnvelope_eq_of_forall_gt (a := trunc) (p := d)
      fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]]; dsimp [trunc]; simp [hvd]
  have hlce_ne : ∀ m ≤ d, TauCeti.lowerConvexEnvelope trunc m ≠ ⊤ := fun m hm ↦
    (TauCeti.lowerConvexEnvelope_ne_top_iff htr_adm).mpr
      ⟨0, Nat.zero_le m, d, hm, by dsimp [trunc]; simp [hv0], by dsimp [trunc]; simp [hvd]⟩
  let g : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m
  have hg_ne : ∀ m, g m ≠ ⊤ := fun m ↦ by
    dsimp [g]; split_ifs with hm <;> [exact hlce_ne m hm; exact WithTop.coe_ne_top]
  have hg_conv : TauCeti.IsConvexSeq g := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨(by rw [show {n : ℕ | g n ≠ ⊤} = Set.univ from Set.eq_univ_of_forall hg_ne]
                exact Set.ordConnected_univ), fun n _ _ ↦ ?_⟩
    by_cases h1 : n + 2 ≤ d
    · dsimp [g]; simp only [show n ≤ d by omega, show n + 1 ≤ d by omega, h1, ↓reduceIte]
      exact (TauCeti.isConvexSeq_iff_two_mul_le.mp
        (TauCeti.isConvexSeq_lowerConvexEnvelope trunc)).2 n (hlce_ne n (by omega))
        (hlce_ne (n + 2) h1)
    · by_cases h2 : d ≤ n
      · dsimp [g]; simp only [show ¬ n + 1 ≤ d by omega, show ¬ n + 2 ≤ d by omega, ↓reduceIte]
        by_cases hdn : n = d
        · rw [hdn, ite_eq_left le_rfl, hlce_d]
          change 2 * (vd - (d : ℝ) * c + c * ((d + 1 : ℕ) : ℝ)) ≤
            vd + (vd - (d : ℝ) * c + c * ((d + 2 : ℕ) : ℝ)); push_cast; linarith
        · rw [ite_eq_right (by omega)]
          change 2 * (vd - (d : ℝ) * c + c * ((n + 1 : ℕ) : ℝ)) ≤
            (vd - (d : ℝ) * c + c * (n : ℝ)) + (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
          push_cast; linarith
      · have hnd : n + 1 = d := by omega
        dsimp [g]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), hnd, hlce_d]
        have hprev := hL_le_lce n
        rw [← WithTop.coe_untop₀_of_ne_top (hlce_ne n (by omega))] at hprev
        have hprev' := WithTop.coe_le_coe.mp hprev
        change 2 * vd ≤ (TauCeti.lowerConvexEnvelope trunc n).untop₀ +
          (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
        have hcd : c * ((n : ℝ) + 1) = c * (d : ℝ) := congrArg (c * ·) (by exact_mod_cast hnd)
        push_cast; linarith
  have hle2 := TauCeti.le_lowerConvexEnvelope hg_conv fun m ↦ by
    change (if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m) ≤ v m
    split_ifs with hm
    · exact (TauCeti.lowerConvexEnvelope_le htr_adm m).trans (by dsimp [trunc]; simp [hm])
    · exact hL_eq m ▸ hsupp m
  intro n hn; exact le_antisymm (hle1 n) (by simpa [g, hn] using hle2 n)

private lemma isConvexSeq_shift {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h) (k : ℕ) :
    TauCeti.IsConvexSeq (fun m ↦ h (k + m)) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le] at hh ⊢
  refine ⟨⟨fun i hi j hj m hm ↦
    hh.1.out hi hj ⟨Nat.add_le_add_left hm.1 k, Nat.add_le_add_left hm.2 k⟩⟩, fun m hm0 hm2 ↦ ?_⟩
  have h2 := hh.2 (k + m) hm0 (by rw [show k + m + 2 = k + (m + 2) by omega]; exact hm2)
  simpa [show k + (m + 1) = k + m + 1 by omega, show k + (m + 2) = k + m + 2 by omega] using h2

private lemma lce_theta_shift_eq {v w : ℕ → WithTop ℝ} {d : ℕ} {hd_val c : ℝ}
    (hw0 : w 0 = 0) (hw_nn : ∀ m, (0 : WithTop ℝ) ≤ w m) (hw_fin : ∀ m, w m ≠ ⊤)
    (hv_shift : ∀ m, v (d + m) = WithTop.some (hd_val + (m : ℝ) * c) + w m)
    (hv_left : ∀ n ≤ d, WithTop.some (hd_val + ((n : ℝ) - (d : ℝ)) * c) ≤ v n) :
    ∀ m : ℕ, (TauCeti.lowerConvexEnvelope v (d + m)).untop₀ =
      hd_val + (m : ℝ) * c + (TauCeti.lowerConvexEnvelope w m).untop₀ := by
  set h_v := TauCeti.lowerConvexEnvelope v; set h_w := TauCeti.lowerConvexEnvelope w
  have hw_adm : TauCeti.IsAdmissible w := TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun m ↦ by
    simpa using hw_nn m⟩
  have hhw_nn : ∀ m : ℕ, (0 : WithTop ℝ) ≤ h_w m := fun m ↦
    TauCeti.le_lowerConvexEnvelope (by simpa using isConvexSeq_affine 0 0) hw_nn m
  have hhw_le_w : h_w ≤ w := TauCeti.lowerConvexEnvelope_le hw_adm
  have hhw_ne : ∀ m : ℕ, h_w m ≠ ⊤ := fun m ↦ ne_top_of_le_ne_top (hw_fin m) (hhw_le_w m)
  have hhw0 : h_w 0 = 0 := le_antisymm ((hhw_le_w 0).trans_eq hw0) (hhw_nn 0)
  let g : ℕ → WithTop ℝ := fun n ↦
    if n < d then WithTop.some (hd_val + ((n : ℝ) - (d : ℝ)) * c)
    else WithTop.some (hd_val + ((n - d : ℕ) : ℝ) * c) + h_w (n - d)
  have hg_ne : ∀ n, g n ≠ ⊤ := fun n ↦ by
    dsimp [g]; split_ifs with hn
    · exact WithTop.coe_ne_top
    · rw [← WithTop.coe_untop₀_of_ne_top (hhw_ne (n - d))]; exact WithTop.coe_ne_top
  have hg_d : g d = WithTop.some hd_val := by
    dsimp [g]; rw [ite_eq_right (lt_irrefl _), Nat.sub_self, hhw0]; simp
  have hg_conv : TauCeti.IsConvexSeq g := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨(by rw [show {n : ℕ | g n ≠ ⊤} = Set.univ from Set.eq_univ_of_forall hg_ne]
                exact Set.ordConnected_univ), fun n _ _ ↦ ?_⟩
    have hhw_conv := TauCeti.isConvexSeq_lowerConvexEnvelope w
    by_cases h1 : n + 2 ≤ d
    · have g0 : g n = WithTop.some (hd_val + ((n : ℝ) - (d : ℝ)) * c) := by
        dsimp [g]; rw [ite_eq_left (by omega)]
      have g1 : g (n + 1) = WithTop.some (hd_val + (((n + 1 : ℕ) : ℝ) - (d : ℝ)) * c) := by
        dsimp [g]; rw [ite_eq_left (by omega)]
      have g2 : g (n + 2) = WithTop.some (hd_val + (((n + 2 : ℕ) : ℝ) - (d : ℝ)) * c) := by
        rcases eq_or_lt_of_le h1 with heq | hlt
        · rw [heq, hg_d]; simp
        · dsimp [g]; rw [ite_eq_left hlt]
      rw [g0, g1, g2, WithTop.untop₀_coe, WithTop.untop₀_coe,
        WithTop.untop₀_coe]; push_cast; linarith
    · by_cases h2 : d ≤ n
      · have hr : ∀ k, d ≤ n + k →
            (g (n + k)).untop₀ = hd_val + ((n - d + k : ℕ) : ℝ) * c + (h_w (n - d + k)).untop₀ :=
          fun k hk ↦ by
            dsimp [g]; rw [ite_eq_right (by omega), show n + k - d = n - d + k by omega,
              ← WithTop.coe_untop₀_of_ne_top (hhw_ne (n - d + k))]; rfl
        have hw2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp hhw_conv).2 (n - d)
          (hhw_ne (n - d)) (hhw_ne (n - d + 2))
        have hr0 : (g n).untop₀ = hd_val + ((n - d : ℕ) : ℝ) * c + (h_w (n - d)).untop₀ := by
          simpa using hr 0 (by omega)
        rw [hr0, hr 1 (by omega), hr 2 (by omega)]
        dsimp [h_w] at hw2 ⊢; push_cast; linarith
      · have hnd : n + 1 = d := by omega
        have g0 : g n = WithTop.some (hd_val + ((n : ℝ) - (d : ℝ)) * c) := by
          dsimp [g]; rw [ite_eq_left (by omega)]
        have g1 : g (n + 1) = WithTop.some hd_val := hnd ▸ hg_d
        have g2 : (g (n + 2)).untop₀ = hd_val + c + (h_w 1).untop₀ := by
          dsimp [g]; rw [ite_eq_right (by omega), show n + 2 - d = 1 by omega,
            ← WithTop.coe_untop₀_of_ne_top (hhw_ne 1)]; simp [WithTop.untop₀_coe]
        have h1_nn : 0 ≤ (h_w 1).untop₀ := by
          have := hhw_nn 1
          rwa [← WithTop.coe_untop₀_of_ne_top (hhw_ne 1), ← WithTop.coe_zero,
            WithTop.coe_le_coe] at this
        rw [g0, g1, g2, WithTop.untop₀_coe, WithTop.untop₀_coe]
        have hnd_r : (n : ℝ) - (d : ℝ) = -1 := by
          have : (n : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hnd
          linarith
        rw [hnd_r]; linarith
  have hg_le_v : g ≤ v := fun n ↦ by
    dsimp [g]; split_ifs with hn
    · exact hv_left n (by omega)
    · have hnd : d + (n - d) = n := by omega
      calc WithTop.some (hd_val + ((n - d : ℕ) : ℝ) * c) + h_w (n - d)
          ≤ WithTop.some (hd_val + ((n - d : ℕ) : ℝ) * c) + w (n - d) :=
            add_le_add le_rfl (hhw_le_w (n - d))
        _ = v (d + (n - d)) := (hv_shift (n - d)).symm
        _ = v n := by rw [hnd]
  have hv_adm : TauCeti.IsAdmissible v := TauCeti.isAdmissible_iff.mpr ⟨hd_val - (d : ℝ) * c, c,
    fun n ↦ by
      have hg_n := hg_le_v n; dsimp [g] at hg_n; split_ifs at hg_n with hn
      · simpa [show (hd_val - (d : ℝ) * c) + c * (n : ℝ) =
          hd_val + ((n : ℝ) - (d : ℝ)) * c by ring] using hg_n
      · have h1 : WithTop.some (hd_val + ((n - d : ℕ) : ℝ) * c) ≤
            WithTop.some (hd_val + ((n - d : ℕ) : ℝ) * c) + h_w (n - d) := by
          simpa using add_le_add le_rfl (hhw_nn (n - d))
        have h2 := h1.trans hg_n
        rwa [show hd_val + ((n - d : ℕ) : ℝ) * c = (hd_val - (d : ℝ) * c) + c * (n : ℝ) by
          rw [Nat.cast_sub (by omega : d ≤ n)]; ring] at h2⟩
  have hhv_shift_le : (fun m ↦ h_v (d + m) + WithTop.some (-hd_val + (-c) * (m : ℝ))) ≤ h_w := by
    refine TauCeti.le_lowerConvexEnvelope
      (isConvexSeq_add_affine (isConvexSeq_shift (TauCeti.isConvexSeq_lowerConvexEnvelope v) d)
        (-hd_val) (-c)) fun m ↦ ?_
    have h1 := add_le_add (TauCeti.lowerConvexEnvelope_le hv_adm (d + m))
      (le_rfl : WithTop.some (-hd_val + (-c) * (m : ℝ)) ≤ _)
    rw [hv_shift m, add_comm (WithTop.some (hd_val + (m : ℝ) * c)), add_assoc] at h1
    change w m + (WithTop.some (hd_val + (m : ℝ) * c) + WithTop.some (-hd_val + (-c) * (m : ℝ))) ≥
      _ at h1
    rw [show WithTop.some (hd_val + (m : ℝ) * c) + WithTop.some (-hd_val + (-c) * (m : ℝ)) =
      (0 : WithTop ℝ) by change WithTop.some _ = WithTop.some 0; congr 1; ring, add_zero] at h1
    exact h1
  intro m
  have hg_dm : g (d + m) = WithTop.some (hd_val + (m : ℝ) * c) + h_w m := by
    dsimp [g]; rw [ite_eq_right (by omega)]; simp
  have hle2 : h_v (d + m) ≤ WithTop.some (hd_val + (m : ℝ) * c) + h_w m := by
    have h2 := add_le_add (hhv_shift_le m) (le_rfl : WithTop.some (hd_val + (m : ℝ) * c) ≤ _)
    rw [add_assoc, show WithTop.some (-hd_val + (-c) * (m : ℝ)) +
        WithTop.some (hd_val + (m : ℝ) * c) = (0 : WithTop ℝ) by
      change WithTop.some _ = WithTop.some 0; congr 1; ring, add_zero] at h2
    rwa [add_comm (h_w m)] at h2
  have heq : h_v (d + m) = WithTop.some (hd_val + (m : ℝ) * c) + h_w m :=
    le_antisymm hle2 (hg_dm ▸ TauCeti.le_lowerConvexEnvelope hg_conv hg_le_v (d + m))
  rw [heq, ← WithTop.coe_untop₀_of_ne_top (hhw_ne m)]; rfl

private lemma ghostNewtonPolygon_at_weightPoint {p : ℕ} [Fact p.Prime] (a s : ℕ) (k₀ : ℤ) :
    ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) =
      TauCeti.lowerConvexEnvelope fun n ↦ padicNormAddVal p ℚ_[p]
        (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) := by
  rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]; congr 1; ext n
  rw [coeff_evalGhostSeries]; congr 1
  exact (Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
    PadicInt.Coe.ringHom (weightPoint p k₀)).symm

private lemma ghostCoeffPoly_eq_ghostHatFactor_of_exp_zero {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 2 < p) (ha : a < p - 1) (hs : s < p - 1) (n k_bullet : ℕ)
    (hexp : ghostExp p a s n k_bullet = 0) :
    ghostCoeffPoly p a s n = ghostHatFactor p a s n {k_bullet} := by
  rw [ghostCoeffPoly_eq_ghostHatFactor_mul hp ha hs n {k_bullet}, Finset.prod_singleton, hexp,
    pow_zero, mul_one]

private lemma congruent_supporting_lines {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    let H : ℕ → ℝ := ghostHatVal p a s {k_bullet} k₀
    let c : ℝ := ((k₀ : ℝ) - 2) / 2
    let v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
      (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
    (∀ n ≤ d_ur, v n = WithTop.some (H n)) ∧
    (∀ n, d - d_ur ≤ n → v n = WithTop.some (H n)) ∧
    (∀ m : ℕ, H (d + m) = H d + (m : ℝ) * ((k₀ : ℝ) - 1) +
      ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m) ∧
    (∀ n : ℕ, WithTop.some (H d + ((n : ℝ) - (d : ℝ)) * ((k₀ : ℝ) - 1)) ≤ v n) ∧
    (0 < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s →
      (∀ n : ℕ, WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) ≤ v n) ∧
      H (d - d_ur) = H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c) := by
  intro k₀ d_ur d H c v
  have hp2 : 2 < p := by omega
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hdnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
  have hdur_cast : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet :=
    Int.toNat_of_nonneg hdur_nn
  have hd_cast : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by
    rw [newClassicalRank_eq] at hdnew_nn; dsimp [d]; omega
  have h2dur_le_d : 2 * d_ur ≤ d := by rw [newClassicalRank_eq] at hdnew_nn; omega
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  have hv_hat_eq : ∀ n, ghostExp p a s n k_bullet = 0 → v n = WithTop.some (H n) := fun n hexp ↦ by
    have hpoly := ghostCoeffPoly_eq_ghostHatFactor_of_exp_zero hp2 (by omega) hs n k_bullet hexp
    dsimp [v, H]; rw [hpoly]; exact ghostHatVal_eval_congruent hp2.ne' n k_bullet
  have hv_le_dur : ∀ n ≤ d_ur, v n = WithTop.some (H n) := fun n hn ↦
    hv_hat_eq n (by rw [ghostExp_eq]; dsimp only; split_ifs <;> first | rfl | omega)
  have hv_ge_diff : ∀ n, d - d_ur ≤ n → v n = WithTop.some (H n) := fun n hn ↦
    hv_hat_eq n (by rw [ghostExp_eq]; dsimp only; split_ifs <;> first | rfl | omega)
  have hv_top : ∀ n, d_ur < n → n < d - d_ur → v n = ⊤ := fun n hn1 hn2 ↦ by
    have hexp : 0 < ghostExp p a s n k_bullet := by
      rw [ghostExp_eq]; dsimp only
      have hcond : unramifiedClassicalRank p a s k_bullet < (n : ℤ) ∧
          (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet := by omega
      rw [ite_eq_right (by omega : n ≠ 0), ite_eq_left hcond]; omega
    have hzero := eval₂_ghostCoeffPoly_eq_zero_of_pos_exp hp2 (by omega) hs hexp
      ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
    have hev : (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) = 0 := by
      rw [← hzero]; exact Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
        PadicInt.Coe.ringHom (weightPoint p k₀)
    dsimp [v]; rw [hev, (padicNormAddVal p ℚ_[p]).map_zero]
  have htheta : ∀ m : ℕ, H (d + m) = H d + (m : ℝ) * ((k₀ : ℝ) - 1) +
      ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m :=
    ghostHatVal_congruent_theta_eq hp ha1 ha2 hs
  obtain ⟨hal_id, _, hleft_id⟩ := congruent_al_hatVal_identities hp ha1 ha2 hs k_bullet
  have hsupp_M : ∀ n : ℕ, WithTop.some (H d + ((n : ℝ) - (d : ℝ)) * ((k₀ : ℝ) - 1)) ≤ v n := by
    intro n
    rcases le_or_gt n d_ur with h1 | h1
    · rw [hv_le_dur n h1, WithTop.coe_le_coe]
      have hnn := ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' (d - n) k_bullet
      have hdn_nn : (0 : ℝ) ≤ (newClassicalRank p a s k_bullet : ℝ) := by exact_mod_cast hdnew_nn
      linarith [hleft_id n h1]
    · rcases lt_or_ge n (d - d_ur) with h2 | h2
      · rw [hv_top n h1 h2]; exact le_top
      · rcases le_or_gt n d with h3 | h3
        · rw [hv_ge_diff n h2, WithTop.coe_le_coe]
          set m : ℕ := d - n
          have hmn : (n : ℝ) - (d : ℝ) = -(m : ℝ) := by dsimp [m]; rw [Nat.cast_sub h3]; ring
          have hnn := ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' m k_bullet
          have hal' := hal_id m (by omega); rw [show d - m = n by omega] at hal'; rw [hmn]; linarith
        · set m : ℕ := n - d; have hnm : d + m = n := by omega
          have hnn := ghostHatVal_nonneg_of_two_sub (a := a)
            (s := ghostThetaShiftChar p s k₀) hp2.ne' m hk₀_ge
          rw [hv_ge_diff n h2, WithTop.coe_le_coe, ← hnm, htheta m, Nat.cast_add]; linarith
  refine ⟨hv_le_dur, hv_ge_diff, htheta, hsupp_M, fun hpos ↦ ?_⟩
  have hk₀_ge3 : 3 ≤ k₀ := three_le_ghostWeight_of_pos_iwahori hp ha1 ha2 hs hpos
  have hpd := ghostPuncturedDuality p hp ha1 ha2 hs k_bullet 0 (by simpa using hdnew_nn)
  have hidx1 : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k_bullet - ((0 : ℕ) : ℤ)).toNat = d - d_ur := by omega
  have hidx2 : (unramifiedClassicalRank p a s k_bullet + ((0 : ℕ) : ℤ)).toNat = d_ur := by omega
  rw [hidx1, hidx2] at hpd
  have hdnew_r : (newClassicalRank p a s k_bullet : ℝ) = ((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ) := by
    rw [newClassicalRank_eq]
    exact_mod_cast (show 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      2 * unramifiedClassicalRank p a s k_bullet = ((d - d_ur : ℕ) : ℤ) - (d_ur : ℤ) by omega)
  have hH_end : H (d - d_ur) = H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c := by
    have hval_eq : ∀ r, (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s r {k_bullet}).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀ =
        H r := fun r ↦ by
      dsimp [H, k₀]; rw [ghostHatVal_eval_congruent (by omega) r k_bullet, WithTop.untop₀_coe]
    have hpd' : H (d - d_ur) - H d_ur =
        ((k₀ : ℝ) - 2) * ((newClassicalRank p a s k_bullet : ℝ) / 2) := by
      rw [hval_eq, hval_eq] at hpd; simp only [Nat.cast_zero, sub_zero] at hpd
      dsimp [k₀]; exact hpd
    have h2 : H (d - d_ur) - H d_ur = (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c := by
      rw [hpd', hdnew_r]; dsimp [c]; ring
    linarith
  set B_int : ℤ := (k₀ - 1 - min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1)
  have hB_le : (B_int : ℝ) ≤ c := by
    have hmin : 2 ≤ min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ)) := le_min (by omega) (by omega)
    have hdiv : B_int * ((p : ℤ) + 1) ≤ k₀ - 1 - min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ)) :=
      Int.ediv_mul_le _ (by omega)
    have h2B : 2 * B_int ≤ k₀ - 2 := by rcases le_or_gt 0 B_int with _h0 | _h0 <;> nlinarith
    have : (2 * B_int : ℝ) ≤ (k₀ - 2 : ℝ) := by exact_mod_cast h2B
    dsimp [c]; linarith
  have hsec : ∀ j ≤ d_ur, H d_ur - H j ≤ (B_int : ℝ) * ((d_ur - j : ℕ) : ℝ) := fun j hj ↦ by
    have hgv := (ghostVal_unramified_secant_le p hp ha1 ha2 hs k_bullet j (by omega)).2
    have hval_eq : ∀ r ≤ d_ur, (padicNormAddVal p ℚ_[p] (Polynomial.eval₂
        ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
        ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (ghostCoeffPoly p a s r))).untop₀ = H r := by
      intro r hr
      have hev : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
          ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (ghostCoeffPoly p a s r) =
          (((ghostCoeffPoly p a s r).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) := by
        change Polynomial.eval₂ (PadicInt.Coe.ringHom.comp (RingHom.id ℤ_[p]))
          (PadicInt.Coe.ringHom (weightPoint p k₀)) (ghostCoeffPoly p a s r) = _
        exact (Polynomial.hom_eval₂ (ghostCoeffPoly p a s r) (RingHom.id ℤ_[p])
          PadicInt.Coe.ringHom (weightPoint p k₀)).symm
      rw [hev]; change (v r).untop₀ = H r; rw [hv_le_dur r hr, WithTop.untop₀_coe]
    dsimp [k₀, d_ur, B_int] at hval_eq hgv ⊢
    rw [hval_eq d_ur le_rfl, hval_eq j hj] at hgv
    linarith
  have hsupp_left : ∀ j ≤ d_ur, H d_ur + ((j : ℝ) - (d_ur : ℝ)) * c ≤ H j := fun j hj ↦ by
    have hjc : ((d_ur - j : ℕ) : ℝ) = (d_ur : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hj]
    have h1 : (B_int : ℝ) * ((d_ur - j : ℕ) : ℝ) ≤ c * ((d_ur - j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg _)
    have hsecj := hsec j hj; rw [hjc] at h1 hsecj; linarith
  have hsupp_right : ∀ n, d - d_ur ≤ n → n ≤ d → H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c ≤ H n := by
    intro n hn1 hn2; set m : ℕ := d - n; have hm : m ≤ d_ur := by omega
    have h1 : H n - H d = H m - (m : ℝ) * ((k₀ : ℝ) - 1) := by
      simpa [H, k₀, d, show d - m = n by omega] using hal_id m hm
    have h2 : H (d - d_ur) - H d = H d_ur - (d_ur : ℝ) * ((k₀ : ℝ) - 1) := by
      simpa [H, k₀, d, d_ur] using hal_id d_ur le_rfl
    have hsub : ((d_ur : ℝ) - (m : ℝ)) = (n : ℝ) - ((d - d_ur : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : d_ur ≤ d)]; dsimp [m]; rw [Nat.cast_sub hn2]; ring
    have hc_le : c ≤ ((k₀ : ℝ) - 1) - (B_int : ℝ) := by
      have _h3 : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge3
      dsimp [c] at hB_le ⊢; linarith
    have hmul : c * ((d_ur : ℝ) - (m : ℝ)) ≤
        (((k₀ : ℝ) - 1) - (B_int : ℝ)) * ((d_ur : ℝ) - (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr (by exact_mod_cast hm))
    have hsecm := hsec m hm; rw [Nat.cast_sub hm] at hsecm
    have halg : (((k₀ : ℝ) - 1) - (B_int : ℝ)) * ((d_ur : ℝ) - (m : ℝ)) =
        ((d_ur : ℝ) * ((k₀ : ℝ) - 1) - (m : ℝ) * ((k₀ : ℝ) - 1)) -
          (B_int : ℝ) * ((d_ur : ℝ) - (m : ℝ)) := by ring
    have hL_eq : (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) - H d_ur =
        (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c + ((d_ur : ℝ) - (m : ℝ)) * c := by
      rw [hsub]; ring
    linarith [hsecm, h1, h2, hH_end, hmul, halg, hL_eq]
  refine ⟨fun n ↦ ?_, hH_end⟩
  rcases le_or_gt n d_ur with h1 | h1
  · rw [hv_le_dur n h1, WithTop.coe_le_coe]; exact hsupp_left n h1
  · rcases lt_or_ge n (d - d_ur) with h2 | h2
    · rw [hv_top n h1 h2]; exact le_top
    · rcases le_or_gt n d with h3 | h3
      · rw [hv_ge_diff n h2, WithTop.coe_le_coe]; exact hsupp_right n h2 h3
      · set m : ℕ := n - d; have hnm : d + m = n := by omega
        have hd_supp := hsupp_right d (by omega) le_rfl
        have hV'_nn := ghostHatVal_nonneg_of_two_sub (a := a)
          (s := ghostThetaShiftChar p s k₀) hp2.ne' m hk₀_ge
        have hck : c ≤ (k₀ : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge3
          dsimp [c]; linarith
        have hm_mul : (m : ℝ) * c ≤ (m : ℝ) * ((k₀ : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hck (Nat.cast_nonneg _)
        rw [hv_ge_diff n h2, WithTop.coe_le_coe, ← hnm, htheta m, Nat.cast_add]; linarith

/-! ### 3. Main theorems: Newform slopes, congruent Atkin–Lehner pairing, and theta-shift -/

/-- **Newform ghost slopes at congruent classical weights** (`[LTXZ24]`, Proposition 4.18(1),
proved unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`,
and `d_k^ur ≤ i < d_k^Iw - d_k^ur` at `k = ghostWeight p a s k_bullet`, the `i`-th classical
ghost slope equals `(k - 2) / 2`. -/
theorem ghostNewformClassicalSlope
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet i : ℕ)
    (hi1 : unramifiedClassicalRank p a s k_bullet ≤ (i : ℤ))
    (hi2 : (i : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k_bullet) :
    ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i =
      ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 := by
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  set k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
  set d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
  set d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
  have hdur_cast : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet :=
    Int.toNat_of_nonneg hdur_nn
  have hpos : 0 < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by omega
  have hd_cast : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s :=
    Int.toNat_of_nonneg hpos.le
  have hi_ge : d_ur ≤ i := by omega
  have hi_lt : i < d - d_ur := by omega
  obtain ⟨hv_le, hv_ge, _, _, hlines⟩ := congruent_supporting_lines hp ha1 ha2 hs k_bullet
  obtain ⟨hsupp, hH_end⟩ := hlines hpos
  set H : ℕ → ℝ := ghostHatVal p a s {k_bullet} k₀; set c : ℝ := ((k₀ : ℝ) - 2) / 2
  set v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
  set h : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v
  have hL_conv : TauCeti.IsConvexSeq (fun n : ℕ ↦ WithTop.some ((H d_ur - (d_ur : ℝ) * c) +
      c * (n : ℝ))) := isConvexSeq_affine (H d_ur - (d_ur : ℝ) * c) c
  have hL_le_h : ∀ n : ℕ, WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) ≤ h n := fun n ↦ by
    have := TauCeti.le_lowerConvexEnvelope hL_conv (fun m ↦ by
      simpa [show (H d_ur - (d_ur : ℝ) * c) + c * (m : ℝ) = H d_ur + ((m : ℝ) - (d_ur : ℝ)) * c
        by ring] using hsupp m) n
    simpa [show (H d_ur - (d_ur : ℝ) * c) + c * (n : ℝ) = H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c
      by ring] using this
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_iff.mpr ⟨H d_ur - (d_ur : ℝ) * c, c, fun m ↦ by
      simpa [show (H d_ur - (d_ur : ℝ) * c) + c * (m : ℝ) = H d_ur + ((m : ℝ) - (d_ur : ℝ)) * c
        by ring] using hsupp m⟩
  have hh_le_v : h ≤ v := TauCeti.lowerConvexEnvelope_le hv_adm
  have hh_dur : h d_ur = WithTop.some (H d_ur) :=
    le_antisymm ((hh_le_v d_ur).trans_eq (hv_le d_ur le_rfl)) (by simpa using hL_le_h d_ur)
  have hh_end : h (d - d_ur) = WithTop.some (H (d - d_ur)) := by
    have h1 := hL_le_h (d - d_ur)
    rw [show H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c = H (d - d_ur) from hH_end.symm]
      at h1
    exact le_antisymm ((hh_le_v (d - d_ur)).trans_eq (hv_ge (d - d_ur) le_rfl)) h1
  have hh_conv : TauCeti.IsConvexSeq h := TauCeti.isConvexSeq_lowerConvexEnvelope v
  have hh_ne : ∀ n, d_ur ≤ n → n ≤ d - d_ur → h n ≠ ⊤ := fun n hn1 hn2 ↦
    hh_conv.ne_top_of_le_of_le (by rw [hh_dur]; exact WithTop.coe_ne_top)
      (by rw [hh_end]; exact WithTop.coe_ne_top) hn1 hn2
  have hslope_mono : ∀ j k, d_ur ≤ j → j ≤ k → k < d - d_ur →
      TauCeti.unitSlope h j ≤ TauCeti.unitSlope h k := by
    intro j k hj hjk hk_lt
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk' ih =>
      have h2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp hh_conv).2 k
        (hh_ne k (by omega) (by omega)) (hh_ne (k + 2) (by omega) (by omega))
      have hstep : TauCeti.unitSlope h k ≤ TauCeti.unitSlope h (k + 1) := by
        rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]; linarith
      exact (ih (by omega)).trans hstep
  have hc_le_first : c ≤ TauCeti.unitSlope h d_ur := by
    have h1 := hL_le_h (d_ur + 1)
    rw [← WithTop.coe_untop₀_of_ne_top (hh_ne (d_ur + 1) (by omega) (by omega)),
      WithTop.coe_le_coe] at h1
    rw [TauCeti.unitSlope_def, hh_dur, WithTop.untop₀_coe]; push_cast at h1; linarith
  have hlast_le_c : TauCeti.unitSlope h (d - d_ur - 1) ≤ c := by
    have h1 := hL_le_h (d - d_ur - 1)
    rw [← WithTop.coe_untop₀_of_ne_top (hh_ne (d - d_ur - 1) (by omega) (by omega)),
      WithTop.coe_le_coe, Nat.cast_sub (by omega : 1 ≤ d - d_ur)] at h1
    rw [TauCeti.unitSlope_def, show d - d_ur - 1 + 1 = d - d_ur by omega, hh_end,
      WithTop.untop₀_coe, hH_end]
    push_cast at h1; linarith
  rw [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint]
  change TauCeti.unitSlope h i = c
  exact le_antisymm
    ((hslope_mono i (d - d_ur - 1) hi_ge (by omega) (by omega)).trans hlast_le_c)
    (hc_le_first.trans (hslope_mono d_ur i le_rfl hi_ge hi_lt))

/-- **Congruent-weight Atkin–Lehner slope pairing** (`[LTXZ24]`, Proposition 4.18(2), proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and
`i < unramifiedClassicalRank p a s k_bullet` at `k = ghostWeight p a s k_bullet`,
`s_i(k) + s_{d_k^Iw - 1 - i}(k) = k - 1`. -/
theorem ghostCongruentAtkinLehnerPairing
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet i : ℕ) (hi : (i : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i +
      ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ)
        ((2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat - 1 - i) =
      (ghostWeight p a s k_bullet : ℝ) - 1 := by
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hdnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
  set k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
  set d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
  set d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
  have hdur_cast : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet :=
    Int.toNat_of_nonneg hdur_nn
  have hi_lt : i < d_ur := by omega
  have hpos : 0 < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by
    rw [newClassicalRank_eq] at hdnew_nn; omega
  have hd_cast : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s :=
    Int.toNat_of_nonneg hpos.le
  have h2dur_le_d : 2 * d_ur ≤ d := by rw [newClassicalRank_eq] at hdnew_nn; omega
  obtain ⟨hv_le, hv_ge, _, hsupp_M, hlines⟩ := congruent_supporting_lines hp ha1 ha2 hs k_bullet
  obtain ⟨hsupp_L, hH_end⟩ := hlines hpos
  obtain ⟨hal_id, _, _⟩ := congruent_al_hatVal_identities hp ha1 ha2 hs k_bullet
  set H : ℕ → ℝ := ghostHatVal p a s {k_bullet} k₀; set c : ℝ := ((k₀ : ℝ) - 2) / 2
  set v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
  set h : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v
  let tr_L : ℕ → WithTop ℝ := fun m ↦ if m ≤ d_ur then v m else ⊤
  let tr_d : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then v m else ⊤
  let v_ref : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then tr_d (d - m) else ⊤
  have hv0_ne : v 0 ≠ ⊤ := by rw [hv_le 0 (Nat.zero_le _)]; exact WithTop.coe_ne_top
  have htrunc_L : ∀ n ≤ d_ur, h n = TauCeti.lowerConvexEnvelope tr_L n :=
    lce_truncate_of_supporting_line hv0_ne (hv_le d_ur le_rfl) hsupp_L
  have htrunc_d : ∀ n ≤ d, h n = TauCeti.lowerConvexEnvelope tr_d n :=
    lce_truncate_of_supporting_line hv0_ne (hv_ge d (by omega)) hsupp_M
  have hvref_0 : v_ref 0 ≠ ⊤ := by
    dsimp [v_ref, tr_d]; simp [hv_ge d (by omega)]
  have hvref_dur : v_ref d_ur = WithTop.some (H (d - d_ur)) := by
    dsimp [v_ref, tr_d]; simp [show d_ur ≤ d by omega, hv_ge (d - d_ur) le_rfl]
  have hvref_supp : ∀ m : ℕ,
      WithTop.some (H (d - d_ur) + ((m : ℝ) - (d_ur : ℝ)) * (-c)) ≤ v_ref m := fun m ↦ by
    dsimp [v_ref, tr_d]; split_ifs with hm1 hm2
    · have heq : H (d - d_ur) + ((m : ℝ) - (d_ur : ℝ)) * (-c) =
          H d_ur + (((d - m : ℕ) : ℝ) - (d_ur : ℝ)) * c := by
        rw [hH_end, Nat.cast_sub (by omega : d_ur ≤ d), Nat.cast_sub hm1]; ring
      have hle := hsupp_L (d - m)
      rw [← heq] at hle; exact hle
    · exact absurd (Nat.sub_le d m) hm2
    · exact le_top
  have htrunc_ref : ∀ m ≤ d_ur, TauCeti.lowerConvexEnvelope v_ref m =
      TauCeti.lowerConvexEnvelope (fun r ↦ if r ≤ d_ur then v_ref r else ⊤) m :=
    lce_truncate_of_supporting_line hvref_0 hvref_dur hvref_supp
  have href_left_eq : (fun r ↦ if r ≤ d_ur then v_ref r else ⊤) =
      fun r ↦ tr_L r + WithTop.some (H d + (-((k₀ : ℝ) - 1)) * (r : ℝ)) := by
    ext r; dsimp [v_ref, tr_d, tr_L]; split_ifs with hr1 hr2 hr3
    · rw [hv_ge (d - r) (by omega), hv_le r hr1]
      exact congrArg WithTop.some (by linarith [hal_id r hr1])
    · omega
    · omega
    · simp
  have htrL_adm : TauCeti.IsAdmissible tr_L :=
    TauCeti.isAdmissible_of_forall_gt (p := d_ur) fun m hm ↦ by dsimp [tr_L]; simp [not_le.mpr hm]
  have hNP_pair : ∀ m ≤ d_ur,
      (h (d - m)).untop₀ = (h m).untop₀ + H d - ((k₀ : ℝ) - 1) * (m : ℝ) := fun m hm ↦ by
    have htrd_gt : ∀ n, d < n → tr_d n = ⊤ := fun n hn ↦ by dsimp [tr_d]; simp [not_le.mpr hn]
    have h1 : TauCeti.lowerConvexEnvelope v_ref m =
        if m ≤ d then TauCeti.lowerConvexEnvelope tr_d (d - m) else ⊤ :=
      congrFun (TauCeti.lowerConvexEnvelope_reflect htrd_gt) m
    rw [ite_eq_left (by omega : m ≤ d), ← htrunc_d (d - m) (Nat.sub_le d m)] at h1
    have h2 := htrunc_ref m hm
    rw [href_left_eq, lce_add_affine htrL_adm (H d) (-((k₀ : ℝ) - 1))] at h2
    dsimp only at h2
    rw [← htrunc_L m hm] at h2
    have hm_ne : h m ≠ ⊤ := by
      rw [htrunc_L m hm]
      exact (TauCeti.lowerConvexEnvelope_ne_top_iff htrL_adm).mpr
        ⟨0, Nat.zero_le m, d_ur, hm, by dsimp [tr_L]; simp [hv0_ne],
          by dsimp [tr_L]; simp [hv_le d_ur le_rfl]⟩
    rw [← h1, h2, ← WithTop.coe_untop₀_of_ne_top hm_ne]
    change (WithTop.some ((h m).untop₀ + (H d + (-((k₀ : ℝ) - 1)) * (m : ℝ)))).untop₀ = _
    rw [WithTop.untop₀_coe, WithTop.untop₀_coe]; ring
  rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
    TauCeti.unitSlope_def, TauCeti.unitSlope_def]
  change (h (i + 1)).untop₀ - (h i).untop₀ +
    ((h (d - 1 - i + 1)).untop₀ - (h (d - 1 - i)).untop₀) = (k₀ : ℝ) - 1
  rw [show d - 1 - i + 1 = d - i by omega, show d - 1 - i = d - (i + 1) by omega,
    hNP_pair i hi_lt.le, hNP_pair (i + 1) (by omega)]
  push_cast; ring

/-- **General theta-shift slope identity** (`[LTXZ24]`, Proposition 4.18(3), proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and ANY
integer `k₀ ≥ 2` (both congruent and non-congruent),
`s_{d_{k₀}^Iw + i}(p, a, s, k₀) = (k₀ - 1) + s_i(p, a, {s + 1 - k₀}, 2 - k₀)`. -/
theorem ghostThetaShift
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k₀ : ℤ) (i : ℕ) (hk : 2 ≤ k₀) :
    ghostClassicalSlope p a s k₀ ((iwahoriClassicalRank p a s k₀).toNat + i) =
      (k₀ : ℝ) - 1 + ghostClassicalSlope p a (modSubOne p ((s : ℤ) + 1 - k₀)) (2 - k₀) i := by
  have hp2 : 2 < p := by omega
  have hd_nn := (ghostAlChar_iwahoriClassicalRank_eq (a := a) hp hs hk).2
  set d : ℕ := (iwahoriClassicalRank p a s k₀).toNat
  have hd_cast : (d : ℤ) = iwahoriClassicalRank p a s k₀ := Int.toNat_of_nonneg hd_nn
  set s' : ℕ := ghostThetaShiftChar p s k₀
  set v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
  set w : ℕ → WithTop ℝ := fun m ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s' m).eval (weightPoint p (2 - k₀)) : ℤ_[p]) : ℚ_[p])
  have hw_eq : ∀ m, w m = WithTop.some (ghostHatVal p a s' ∅ (2 - k₀) m) := fun m ↦ by
    have hpoly : ghostCoeffPoly p a s' m = ghostHatFactor p a s' m ∅ := by
      rw [ghostCoeffPoly_eq, ghostHatFactor_eq, Finset.sdiff_empty]
    dsimp [w]; rw [hpoly]; exact ghostHatVal_eval_two_sub hp2.ne' m hk
  have hw_nn : ∀ m, (0 : WithTop ℝ) ≤ w m := fun m ↦ by
    rw [hw_eq m]
    exact WithTop.coe_le_coe.mpr (ghostHatVal_nonneg_of_two_sub hp2.ne' m hk)
  have hw0 : w 0 = 0 := by rw [hw_eq 0, ghostHatVal_zero]; rfl
  have hkey : ∃ hd_val : ℝ,
      (∀ m : ℕ, v (d + m) = WithTop.some (hd_val + (m : ℝ) * ((k₀ : ℝ) - 1)) + w m) ∧
      (∀ n ≤ d, WithTop.some (hd_val + ((n : ℝ) - (d : ℝ)) * ((k₀ : ℝ) - 1)) ≤ v n) := by
    by_cases hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0
    · refine ⟨ghostHatVal p a s ∅ k₀ d, fun m ↦ ?_, fun n hn ↦ ?_⟩
      · have hpoly : ghostCoeffPoly p a s (d + m) = ghostHatFactor p a s (d + m) ∅ := by
          rw [ghostCoeffPoly_eq, ghostHatFactor_eq, Finset.sdiff_empty]
        have hv_dm : v (d + m) = WithTop.some (ghostHatVal p a s ∅ k₀ (d + m)) := by
          dsimp [v]; rw [hpoly]; exact ghostHatVal_eval_noncong hp2.ne' (d + m) hcong
        have hth := ghostHatVal_noncong_theta_eq hp ha1 ha2 hs hk hcong m
        rw [hv_dm, hw_eq m]; exact congrArg WithTop.some (by dsimp [s', d]; exact hth)
      · set s₂ := ghostAlChar p a s k₀; have hcong₂ := noncong_ghostAlChar hp2 hcong
        have hstep : ∀ r < d,
            (ghostHatVal p a s ∅ k₀ (r + 1) - ghostHatVal p a s ∅ k₀ r) +
              (ghostHatVal p a s₂ ∅ k₀ (d - r) - ghostHatVal p a s₂ ∅ k₀ (d - 1 - r)) =
              (k₀ : ℝ) - 1 := fun r hr ↦ by
          set r₂ : ℕ := d - 1 - r
          have hr₂ : (r₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (r : ℤ) := by
            rw [← hd_cast]; dsimp [r₂]; omega
          rw [show d - r = r₂ + 1 by dsimp [r₂]; omega]
          exact ghostHatVal_noncong_al_step hp ha1 ha2 hs hk hcong hr₂
        have hal : ∀ r ≤ d, ghostHatVal p a s ∅ k₀ r =
            ghostHatVal p a s₂ ∅ k₀ (d - r) + (r : ℝ) * ((k₀ : ℝ) - 1) -
              ghostHatVal p a s₂ ∅ k₀ d := by
          intro r; induction r with
          | zero => intro _; simp [ghostHatVal_zero]
          | succ r ih =>
            intro hr; have ih' := ih (by omega); have hs' := hstep r (by omega)
            rw [show d - 1 - r = d - (r + 1) by omega] at hs'; push_cast; linarith
        have hsd : ghostHatVal p a s ∅ k₀ d + ghostHatVal p a s₂ ∅ k₀ d =
            (d : ℝ) * ((k₀ : ℝ) - 1) := by
          have hd1 := hal d le_rfl; rw [Nat.sub_self, ghostHatVal_zero] at hd1; linarith
        have hpoly : ghostCoeffPoly p a s n = ghostHatFactor p a s n ∅ := by
          rw [ghostCoeffPoly_eq, ghostHatFactor_eq, Finset.sdiff_empty]
        have hv_n : v n = WithTop.some (ghostHatVal p a s ∅ k₀ n) := by
          dsimp [v]; rw [hpoly]; exact ghostHatVal_eval_noncong hp2.ne' n hcong
        have hnn := ghostHatVal_nonneg_of_noncong (a := a) (s := s₂) hp2.ne' (d - n) hcong₂
        rw [hv_n, WithTop.coe_le_coe]; linarith [hal n hn, hsd]
    · push Not at hcong
      have hbw_lt : (ghostBaseWeight p a s : ℤ) < 2 + ((p : ℤ) - 1) := by
        rw [ghostBaseWeight_eq]; have := modSubOne_lt hp2 ((a : ℤ) + 2 * (s : ℤ)); omega
      have hdiv_eq : ((p : ℤ) - 1) * ((k₀ - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1)) =
          k₀ - (ghostBaseWeight p a s : ℤ) := by
        have hmod := Int.emod_def (k₀ - (ghostBaseWeight p a s : ℤ)) ((p : ℤ) - 1)
        rw [hcong] at hmod; linarith
      have hq_nn : 0 ≤ (k₀ - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1) := by
        by_contra hlt
        have _hle1 : (k₀ - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1) ≤ -1 := by omega
        nlinarith
      set k_bullet : ℕ := ((k₀ - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1)).toNat
      have hk₀_eq : k₀ = (ghostWeight p a s k_bullet : ℤ) := by
        rw [ghostWeight_eq]; push_cast
        have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have h2 : (k_bullet : ℤ) = (k₀ - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1) := by
          dsimp [k_bullet]; omega
        rw [h1, h2]; linarith
      obtain ⟨_, hv_ge, htheta, hsupp_M, _⟩ := congruent_supporting_lines hp ha1 ha2 hs k_bullet
      have hd_eq : d = (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat := by
        dsimp [d]; rw [hk₀_eq, iwahoriClassicalRank_at_ghostWeight hp2 hs k_bullet]
      have hdnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
      have hd_ge_dur : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat -
          (unramifiedClassicalRank p a s k_bullet).toNat ≤ d := by
        rw [newClassicalRank_eq] at hdnew_nn; rw [hd_eq]; omega
      refine ⟨ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ) d, fun m ↦ ?_,
        fun n _ ↦ ?_⟩
      · have hv_dm : v (d + m) = WithTop.some
            (ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ) (d + m)) := by
          simpa [v, hk₀_eq] using hv_ge (d + m) (by omega)
        rw [hv_dm, hw_eq m, hd_eq]
        exact congrArg WithTop.some (by dsimp [s']; rw [htheta m, hk₀_eq])
      · simpa [v, hk₀_eq, hd_eq] using hsupp_M n
  obtain ⟨hd_val, hv_shift, hv_left⟩ := hkey
  have hNP_shift := lce_theta_shift_eq hw0 hw_nn (fun m ↦ by rw [hw_eq m]; exact WithTop.coe_ne_top)
    hv_shift hv_left
  rw [← ghostThetaShiftChar_eq p s k₀,
    ghostClassicalSlope_eq, ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
    ghostNewtonPolygon_at_weightPoint, TauCeti.unitSlope_def, TauCeti.unitSlope_def]
  change (TauCeti.lowerConvexEnvelope v (d + i + 1)).untop₀ -
      (TauCeti.lowerConvexEnvelope v (d + i)).untop₀ =
    (k₀ : ℝ) - 1 + ((TauCeti.lowerConvexEnvelope w (i + 1)).untop₀ -
      (TauCeti.lowerConvexEnvelope w i).untop₀)
  rw [show d + i + 1 = d + (i + 1) by omega, hNP_shift (i + 1), hNP_shift i]
  push_cast; ring

/-- For `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, `d > 0`, and `n ≥ d - d_ur`, the punctured valuation
`H n = ghostHatVal p a s {k_bullet} k₀ n` lies on or above the newform line of slope
`(k₀ - 2) / 2` through `(d_ur, H d_ur)`. -/
theorem ghostHatVal_ge_newform_line
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet n : ℕ)
    (hpos : 0 < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s)
    (hn : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat -
        (unramifiedClassicalRank p a s k_bullet).toNat ≤ n) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    ghostHatVal p a s {k_bullet} k₀ d_ur +
        ((n : ℝ) - (d_ur : ℝ)) * (((k₀ : ℝ) - 2) / 2) ≤
      ghostHatVal p a s {k_bullet} k₀ n := by
  intro k₀ d_ur
  obtain ⟨_, hv_ge, _, _, hlines⟩ := congruent_supporting_lines hp ha1 ha2 hs k_bullet
  have h1 := (hlines hpos).1 n
  rw [hv_ge n hn, WithTop.coe_le_coe] at h1
  exact h1

/-! ### 4. Non-degeneracy witnesses at `(p, a, s) = (7, 2, 0)` -/

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 (ghostWeight 7 2 0 1 : ℤ) 1 =
      ((ghostWeight 7 2 0 1 : ℝ) - 2) / 2 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostNewformClassicalSlope 7 (a := 2) (s := 0) (by decide) (by decide) (by decide)
    (by decide) 1 1 (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq,
      deltaShift_eq, modSubOne_eq]; decide)
    (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]; decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 (ghostWeight 7 2 0 1 : ℤ) 0 +
      ghostClassicalSlope 7 2 0 (ghostWeight 7 2 0 1 : ℤ)
        ((2 * ((1 : ℕ) : ℤ) + 2 - 2 * deltaShift 7 2 0).toNat - 1 - 0) =
      (ghostWeight 7 2 0 1 : ℝ) - 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostCongruentAtkinLehnerPairing 7 (a := 2) (s := 0) (by decide) (by decide) (by decide)
    (by decide) 1 0 (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq,
      deltaShift_eq, modSubOne_eq]; decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 10 ((iwahoriClassicalRank 7 2 0 10).toNat + 0) =
      (10 : ℝ) - 1 + ghostClassicalSlope 7 2 (modSubOne 7 ((0 : ℤ) + 1 - 10)) (2 - 10) 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostThetaShift 7 (a := 2) (s := 0) (by decide) (by decide) (by decide) (by decide) 10 0
    (by decide)

end PaperLib.ModularForm.GhostSeries
