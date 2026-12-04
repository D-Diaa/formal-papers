module

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.Combinatorics.Additive.SmallEntropicDoubling
public import PaperLib.Combinatorics.Additive.WeakIntPFR

import PaperLib.Combinatorics.Additive.EntropicSetExtraction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Entropic Subgroup Approximation and Iterative Quotient Reduction from Marton PFR

This module deduces linear entropic subgroup approximation and iterative quotient entropy reduction
over `Fin D → ZMod 2` from a Marton polynomial Freiman–Ruzsa exponent (`ZMod.IsMartonPFRExponent`),
proved under standard Lean axioms:

1. **Entropic subgroup approximation over `Fin D → ZMod 2`**: given `ZMod.IsMartonPFRExponent C`,
   combining the unconditional `12 * k` subgroup theorem below `smallEntropicDoublingThreshold`
   with constant-threshold (`C = 4`) set extraction and Marton coset covering above
   `smallEntropicDoublingThreshold` shows that any `p, q : PMF (Fin D → ZMod 2)` lie within
   `martonSubgroupDistConst C * entropicRuzsaDist p q` of the uniform distribution on a subgroup
   `H ≤ Fin D → ZMod 2`.
2. **Single-step and iterative quotient entropy reduction**: whenever
   `8 * martonSubgroupDistConst C * entropicRuzsaDist X Y < pmfEntropy X + pmfEntropy Y`, passing
   to the quotient by `H` halves `pmfEntropy X + pmfEntropy Y` while `H ≠ ⊥` and
   `Real.log (Nat.card H) ≤ pmfEntropy X + pmfEntropy Y`. Iterating on quotient vector spaces over
   `ZMod 2` produces `H ≤ Fin D → ZMod 2` with
   `Real.log (Nat.card H) ≤ 2 * (pmfEntropy X + pmfEntropy Y)` and
   `pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
   8 * martonSubgroupDistConst C * entropicRuzsaDist (X.map ψ) (Y.map ψ)`.

## Main declarations

- `InformationTheory.martonSubgroupDistConst`, `InformationTheory.martonSubgroupDistConst_def`,
  `InformationTheory.one_le_martonSubgroupDistConst`,
  `InformationTheory.martonSubgroupDistConst_pos`: explicit linear subgroup-approximation constant
  associated with a Marton PFR exponent `C`.
- `InformationTheory.exists_subgroup_entropicRuzsaDist_le_of_isMartonPFRExponent`: linear entropic
  subgroup approximation over `Fin D → ZMod 2` from `ZMod.IsMartonPFRExponent C`.
- `InformationTheory.exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half` and
  `InformationTheory.exists_addSubgroup_quotient_pmfEntropy_le_of_isMartonPFRExponent`: single-step
  and iterative quotient entropy-reduction lemmas over `Fin D → ZMod 2`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set

namespace InformationTheory

section SubgroupApproximation

/-- Explicit constant `C' ≥ 12` governing linear entropic subgroup approximation over
`Fin D → ZMod 2` from a Marton PFR exponent `C`. -/
def martonSubgroupDistConst (C : ℝ) : ℝ :=
  max 12 (7 + 12 * max C 0 + (2 + 2 * max C 0) * Real.log 2 / smallEntropicDoublingThreshold)

/-- Definitional unfolding of `InformationTheory.martonSubgroupDistConst`. -/
theorem martonSubgroupDistConst_def (C : ℝ) :
    martonSubgroupDistConst C =
      max 12 (7 + 12 * max C 0 + (2 + 2 * max C 0) * Real.log 2 / smallEntropicDoublingThreshold) :=
  by rfl

/-- `InformationTheory.martonSubgroupDistConst C` is always at least `1`. -/
theorem one_le_martonSubgroupDistConst (C : ℝ) : 1 ≤ martonSubgroupDistConst C :=
  (by norm_num : (1 : ℝ) ≤ 12).trans (le_max_left _ _)

/-- `InformationTheory.martonSubgroupDistConst C` is strictly positive. -/
theorem martonSubgroupDistConst_pos (C : ℝ) : 0 < martonSubgroupDistConst C :=
  lt_of_lt_of_le zero_lt_one (one_le_martonSubgroupDistConst C)

private lemma neg_eq_self_zmod2 {D : ℕ} (x : Fin D → ZMod 2) : -x = x := by
  ext i
  rw [Pi.neg_apply, ← add_eq_zero_iff_neg_eq, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma addSubgroup_finset_eq {D : ℕ} (H : AddSubgroup (Fin D → ZMod 2)) :
    ∃ (H_fin : Finset (Fin D → ZMod 2)),
      (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2)) ∧ H_fin.Nonempty := by
  classical
  let H_fin : Finset (Fin D → ZMod 2) := Finset.univ.filter (· ∈ H)
  have hcoe : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2)) := by
    ext x; simp [H_fin]
  exact ⟨H_fin, hcoe, ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, H.zero_mem⟩⟩⟩

private lemma natCard_addSubgroup_eq_card_finset {G : Type*} [AddGroup G] (H : AddSubgroup G)
    (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G)) : Nat.card H = #H_fin := by
  classical
  let _ : Fintype H := Fintype.subtype H_fin fun x ↦ by
    rw [← Finset.mem_coe, ← hH, SetLike.mem_coe]
  have h1 : Fintype.card H = Fintype.card H_fin :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hH]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by rw [← SetLike.mem_coe, hH, Finset.mem_coe]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, h1, Fintype.card_coe]

private lemma exists_subgroup_entropicRuzsaDist_le_of_large_dist {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {D : ℕ} (p q : PMF (Fin D → ZMod 2))
    (hk_ge : smallEntropicDoublingThreshold ≤ entropicRuzsaDist p q) :
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
      (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
      entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤
        martonSubgroupDistConst C * entropicRuzsaDist p q ∧
      entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤
        martonSubgroupDistConst C * entropicRuzsaDist p q := by
  classical
  have hC_nn : 0 ≤ C := hPFR.nonneg
  have hmaxC : max C 0 = C := max_eq_left hC_nn
  let ε₀ := smallEntropicDoublingThreshold
  have hε₀ : 0 < ε₀ := smallEntropicDoublingThreshold_pos
  let k := entropicRuzsaDist p q
  have hk_pos : 0 < k := hε₀.trans_le hk_ge
  have hp : p.support.Finite := Set.toFinite _
  have hq : q.support.Finite := Set.toFinite _
  obtain ⟨S, hS, hUS_p, _, hSS_card⟩ :=
    exists_finset_entropicRuzsaDist_le_six_mul_add_log_two hq hp
  rw [entropicRuzsaDist_comm q p] at hUS_p hSS_card
  have hSS_eq : S - S = S + S := by
    ext z; simp only [Finset.mem_sub, Finset.mem_add]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦
        ⟨a, ha, b, hb, by simpa [sub_eq_add_neg, neg_eq_self_zmod2] using hz⟩,
      fun ⟨a, ha, b, hb, hz⟩ ↦
        ⟨a, ha, b, hb, by simpa [sub_eq_add_neg, neg_eq_self_zmod2] using hz⟩⟩
  rw [hSS_eq] at hSS_card
  let K : ℝ := 4 * Real.exp (12 * k)
  have hK_pos : 0 < K := mul_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨Hsub, F, hH_le, hF_le, hS_cov⟩ := (ZMod.isMartonPFRExponent_iff.mp hPFR) hS hSS_card
  let H : AddSubgroup (Fin D → ZMod 2) := Hsub.toAddSubgroup
  obtain ⟨H_fin, hH_coe, hH_ne⟩ := addSubgroup_finset_eq H
  have hH_le_S : #H_fin ≤ #S :=
    (natCard_addSubgroup_eq_card_finset H H_fin hH_coe).symm.trans_le hH_le
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨f, hf, _⟩ := Set.mem_add.mp (hS_cov (Finset.mem_coe.mpr hs))
    exact ⟨f, Finset.mem_coe.mp hf⟩
  have hSH_sub : S - H_fin ⊆ F + H_fin := by
    intro z hz
    obtain ⟨s, hs, h, hh, rfl⟩ := Finset.mem_sub.mp hz
    obtain ⟨f, hf, h', hh', hfh'⟩ := Set.mem_add.mp (hS_cov (Finset.mem_coe.mpr hs))
    have hh_H : h ∈ H := by
      change h ∈ (H : Set (Fin D → ZMod 2)); rw [hH_coe]; exact Finset.mem_coe.mpr hh
    have hdiff_fin : h' - h ∈ H_fin := by
      rw [← Finset.mem_coe, ← hH_coe]; exact H.sub_mem hh' hh_H
    refine Finset.mem_add.mpr ⟨f, Finset.mem_coe.mp hf, h' - h, hdiff_fin, ?_⟩
    rw [← hfh']; abel
  have hSH_card : #(S - H_fin) ≤ #F * #H_fin :=
    (Finset.card_le_card hSH_sub).trans Finset.card_add_le
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hH_pos : (0 : ℝ) < #H_fin := Nat.cast_pos.mpr hH_ne.card_pos
  have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.mpr hF_ne.card_pos
  have hSH_pos : (0 : ℝ) < #(S - H_fin) := Nat.cast_pos.mpr (hS.sub hH_ne).card_pos
  have hH_le_sqrt : (#H_fin : ℝ) ≤ Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) := by
    have hH_S : (#H_fin : ℝ) ≤ #S := by exact_mod_cast hH_le_S
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hdiv_le_F : (#(S - H_fin) : ℝ) / Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) ≤ (#F : ℝ) := by
    have h1 : (#(S - H_fin) : ℝ) ≤ (#F : ℝ) * (#H_fin : ℝ) := by exact_mod_cast hSH_card
    have h2 : (#(S - H_fin) : ℝ) ≤ (#F : ℝ) * Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hH_le_sqrt hF_pos.le)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hH_pos))).mpr h2
  have hdUS_H : entropicRuzsaDist (PMF.uniformFinset S hS) (PMF.uniformFinset H_fin hH_ne) ≤
      (1 + 2 * C) * Real.log 2 + 12 * C * k := by
    have h1 := entropicRuzsaDist_uniformFinset_le_addRuzsaDist hS hH_ne
    rw [Finset.addRuzsaDist_def] at h1
    have hlog_le : Real.log ((#(S - H_fin) : ℝ) / Real.sqrt ((#S : ℝ) * (#H_fin : ℝ))) ≤
        Real.log (#F : ℝ) :=
      Real.log_le_log (div_pos hSH_pos (Real.sqrt_pos.mpr (mul_pos hS_pos hH_pos))) hdiv_le_F
    have hlogF : Real.log (#F : ℝ) ≤ Real.log 2 + C * Real.log K := by
      have h := Real.log_le_log hF_pos hF_le
      rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hK_pos C).ne',
        Real.log_rpow hK_pos] at h
    have hlogK_eq : Real.log K = 2 * Real.log 2 + 12 * k := by
      dsimp [K]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    calc entropicRuzsaDist (PMF.uniformFinset S hS) (PMF.uniformFinset H_fin hH_ne)
        ≤ Real.log 2 + C * Real.log K := h1.trans (hlog_le.trans hlogF)
      _ = (1 + 2 * C) * Real.log 2 + 12 * C * k := by rw [hlogK_eq]; ring
  have hd_pH : entropicRuzsaDist p (PMF.uniformFinset H_fin hH_ne) ≤
      (6 + 12 * C) * k + (2 + 2 * C) * Real.log 2 := by
    have htri := entropicRuzsaDist_triangle hp (PMF.finite_support_uniformFinset S hS)
      (PMF.finite_support_uniformFinset H_fin hH_ne)
    rw [entropicRuzsaDist_comm p (PMF.uniformFinset S hS)] at htri
    linarith
  have hd_qH : entropicRuzsaDist q (PMF.uniformFinset H_fin hH_ne) ≤
      (7 + 12 * C) * k + (2 + 2 * C) * Real.log 2 := by
    have htri := entropicRuzsaDist_triangle hq hp (PMF.finite_support_uniformFinset H_fin hH_ne)
    rw [entropicRuzsaDist_comm q p] at htri
    linarith
  have hconst_k : (2 + 2 * C) * Real.log 2 ≤ ((2 + 2 * C) * Real.log 2 / ε₀) * k := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnum_nn : 0 ≤ (2 + 2 * C) * Real.log 2 / ε₀ := by positivity
    calc (2 + 2 * C) * Real.log 2 = ((2 + 2 * C) * Real.log 2 / ε₀) * ε₀ := by
          field_simp [hε₀.ne']
      _ ≤ ((2 + 2 * C) * Real.log 2 / ε₀) * k := mul_le_mul_of_nonneg_left hk_ge hnum_nn
  have hM_ge : 7 + 12 * C + (2 + 2 * C) * Real.log 2 / ε₀ ≤ martonSubgroupDistConst C := by
    dsimp only [ε₀]
    rw [martonSubgroupDistConst_def, hmaxC]
    exact le_max_right (12 : ℝ) _
  have hrhs_le : (7 + 12 * C) * k + (2 + 2 * C) * Real.log 2 ≤ martonSubgroupDistConst C * k := by
    calc (7 + 12 * C) * k + (2 + 2 * C) * Real.log 2
        ≤ (7 + 12 * C) * k + ((2 + 2 * C) * Real.log 2 / ε₀) * k := by linarith [hconst_k]
      _ = (7 + 12 * C + (2 + 2 * C) * Real.log 2 / ε₀) * k := by ring
      _ ≤ martonSubgroupDistConst C * k := mul_le_mul_of_nonneg_right hM_ge hk_pos.le
  exact ⟨H, H_fin, hH_coe, hH_ne, (by linarith : entropicRuzsaDist p _ ≤
    (7 + 12 * C) * k + (2 + 2 * C) * Real.log 2).trans hrhs_le, hd_qH.trans hrhs_le⟩

/-- **Linear entropic subgroup approximation from Marton PFR**: if `ZMod.IsMartonPFRExponent C`,
then for every `D : ℕ` and any `p, q : PMF (Fin D → ZMod 2)`, there exists a subgroup
`H ≤ Fin D → ZMod 2` with finset carrier `H_fin` such that both
`entropicRuzsaDist p (PMF.uniformFinset H_fin hH)` and
`entropicRuzsaDist q (PMF.uniformFinset H_fin hH)` are bounded above by
`martonSubgroupDistConst C * entropicRuzsaDist p q`, proved under standard Lean axioms. -/
theorem exists_subgroup_entropicRuzsaDist_le_of_isMartonPFRExponent {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {D : ℕ} (p q : PMF (Fin D → ZMod 2)) :
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
      (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
      entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤
        martonSubgroupDistConst C * entropicRuzsaDist p q ∧
      entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤
        martonSubgroupDistConst C * entropicRuzsaDist p q := by
  let k := entropicRuzsaDist p q
  have hp : p.support.Finite := Set.toFinite _
  have hq : q.support.Finite := Set.toFinite _
  have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hp hq
  rcases le_or_gt k smallEntropicDoublingThreshold with hk_le | hk_gt
  · obtain ⟨H, H_fin, hH_coe, hH_ne, hpH, hqH⟩ :=
      exists_subgroup_entropicRuzsaDist_le_twelve_mul hp hq hk_le
    have h12 : 12 * k ≤ martonSubgroupDistConst C * k :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hk_nn
    exact ⟨H, H_fin, hH_coe, hH_ne, hpH.trans h12, hqH.trans h12⟩
  · exact exists_subgroup_entropicRuzsaDist_le_of_large_dist hPFR p q hk_gt.le

end SubgroupApproximation

section QuotientIteration

/-- **Single-step quotient entropy-halving lemma**: if `ZMod.IsMartonPFRExponent C` and
`8 * martonSubgroupDistConst C * entropicRuzsaDist X Y < pmfEntropy X + pmfEntropy Y` for
`X, Y : PMF (Fin n → ZMod 2)`, then there exists a nontrivial subgroup `H ≤ Fin n → ZMod 2` such
that `Real.log (Nat.card H) ≤ pmfEntropy X + pmfEntropy Y` and
`pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤ (1 / 2) * (pmfEntropy X + pmfEntropy Y)` for
`ψ = QuotientAddGroup.mk' H`, proved under standard Lean axioms. -/
theorem exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {n : ℕ} (X Y : PMF (Fin n → ZMod 2))
    (h_hyp : 8 * martonSubgroupDistConst C * entropicRuzsaDist X Y <
      pmfEntropy X + pmfEntropy Y) :
    ∃ H : AddSubgroup (Fin n → ZMod 2), H ≠ ⊥ ∧
      let ψ := QuotientAddGroup.mk' H
      Real.log (Nat.card H : ℝ) ≤ pmfEntropy X + pmfEntropy Y ∧
      pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
        (1 / 2 : ℝ) * (pmfEntropy X + pmfEntropy Y) := by
  let M := martonSubgroupDistConst C
  let k := entropicRuzsaDist X Y
  have hX_fin : X.support.Finite := Set.toFinite _
  have hY_fin : Y.support.Finite := Set.toFinite _
  obtain ⟨H, H_fin, hH_coe, hH_ne, hdX, hdY⟩ :=
    exists_subgroup_entropicRuzsaDist_le_of_isMartonPFRExponent hPFR X Y
  let ψ := QuotientAddGroup.mk' H
  have hqX_le : pmfEntropy (X.map ψ) ≤ 2 * (M * k) :=
    (pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hX_fin H H_fin hH_coe hH_ne).trans
      (mul_le_mul_of_nonneg_left hdX (by norm_num))
  have hqY_le : pmfEntropy (Y.map ψ) ≤ 2 * (M * k) :=
    (pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hY_fin H H_fin hH_coe hH_ne).trans
      (mul_le_mul_of_nonneg_left hdY (by norm_num))
  have h_hyp' : 8 * (M * k) < pmfEntropy X + pmfEntropy Y := by
    dsimp only [M, k]; linarith
  have hq_sum_le : pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
      (1 / 2 : ℝ) * (pmfEntropy X + pmfEntropy Y) := by linarith
  have hcard_H : Nat.card H = #H_fin := natCard_addSubgroup_eq_card_finset H H_fin hH_coe
  have hlogX : Real.log #H_fin - pmfEntropy X ≤ 2 * (M * k) := by
    have heq := entropicRuzsaDist_uniformOfSubgroup hX_fin H H_fin hH_coe hH_ne
    have hnn := pmfEntropy_nonneg (X.map ψ)
    change entropicRuzsaDist X (PMF.uniformFinset H_fin hH_ne) =
      pmfEntropy (X.map ψ) + (Real.log #H_fin - pmfEntropy X) / 2 at heq
    linarith
  have hlogY : Real.log #H_fin - pmfEntropy Y ≤ 2 * (M * k) := by
    have heq := entropicRuzsaDist_uniformOfSubgroup hY_fin H H_fin hH_coe hH_ne
    have hnn := pmfEntropy_nonneg (Y.map ψ)
    change entropicRuzsaDist Y (PMF.uniformFinset H_fin hH_ne) =
      pmfEntropy (Y.map ψ) + (Real.log #H_fin - pmfEntropy Y) / 2 at heq
    linarith
  have hMk_nn : 0 ≤ M * k :=
    mul_nonneg (martonSubgroupDistConst_pos C).le (entropicRuzsaDist_nonneg hX_fin hY_fin)
  have hlog_le : Real.log (Nat.card H : ℝ) ≤ pmfEntropy X + pmfEntropy Y := by
    rw [hcard_H]; linarith
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
      have hsub : -x + y ∈ (⊥ : AddSubgroup (Fin n → ZMod 2)) :=
        hbot ▸ (QuotientAddGroup.eq.mp hxy)
      rwa [AddSubgroup.mem_bot, neg_add_eq_zero] at hsub
    rw [pmfEntropy_map_of_injOn hψ_inj.injOn, pmfEntropy_map_of_injOn hψ_inj.injOn] at hq_sum_le
    linarith [add_nonneg (pmfEntropy_nonneg X) (pmfEntropy_nonneg Y)]
  exact ⟨H, hH_ne_bot, hlog_le, hq_sum_le⟩

private lemma exists_quotient_fin_addEquiv {D : ℕ} (H : AddSubgroup (Fin D → ZMod 2)) :
    ∃ (d : ℕ), Nonempty (((Fin D → ZMod 2) ⧸ H) ≃+ (Fin d → ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Hsub : Submodule (ZMod 2) (Fin D → ZMod 2) :=
    { carrier := (H : Set (Fin D → ZMod 2))
      add_mem' := fun ha hb ↦ H.add_mem ha hb
      zero_mem' := H.zero_mem
      smul_mem' := fun a x hx ↦ by
        fin_cases a
        · change (0 : ZMod 2) • x ∈ H; rw [zero_smul]; exact H.zero_mem
        · change (1 : ZMod 2) • x ∈ H; rw [one_smul]; exact hx }
  let d : ℕ := Module.finrank (ZMod 2) ((Fin D → ZMod 2) ⧸ Hsub)
  let eB := (Module.finBasis (ZMod 2) ((Fin D → ZMod 2) ⧸ Hsub)).equivFun
  let fQ : (Fin D → ZMod 2) →+ (Fin d → ZMod 2) := (eB.toLinearMap.comp Hsub.mkQ).toAddMonoidHom
  have hfQ_surj : Function.Surjective fQ := eB.surjective.comp (Submodule.mkQ_surjective Hsub)
  have hfQ_ker : fQ.ker = H := by
    ext x
    simp only [AddMonoidHom.mem_ker, fQ, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, EmbeddingLike.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨d, ⟨(QuotientAddGroup.quotientAddEquivOfEq hfQ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fQ hfQ_surj)⟩⟩

private lemma exists_addSubgroup_quotient_pmfEntropy_le_aux {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {D : ℕ} (X Y : PMF (Fin D → ZMod 2)) :
    ∀ (N : ℕ) (H : AddSubgroup (Fin D → ZMod 2)),
      Nat.card ((Fin D → ZMod 2) ⧸ H) ≤ N →
      ∃ H' : AddSubgroup (Fin D → ZMod 2), H ≤ H' ∧
        let ψ := QuotientAddGroup.mk' H
        let ψ' := QuotientAddGroup.mk' H'
        Real.log ((Nat.card H' : ℝ) / (Nat.card H : ℝ)) ≤
          2 * (pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ)) ∧
        pmfEntropy (X.map ψ') + pmfEntropy (Y.map ψ') ≤
          8 * martonSubgroupDistConst C * entropicRuzsaDist (X.map ψ') (Y.map ψ') := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro H hN
    let ψ := QuotientAddGroup.mk' H
    let k := entropicRuzsaDist (X.map ψ) (Y.map ψ)
    by_cases hstop :
        pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤ 8 * martonSubgroupDistConst C * k
    · refine ⟨H, le_rfl, ?_, hstop⟩
      have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      rw [div_self hH_pos.ne', Real.log_one]
      exact mul_nonneg (by norm_num) (add_nonneg (pmfEntropy_nonneg _) (pmfEntropy_nonneg _))
    · push Not at hstop
      obtain ⟨d, ⟨e⟩⟩ := exists_quotient_fin_addEquiv H
      let Xbar : PMF (Fin d → ZMod 2) := (X.map ψ).map e
      let Ybar : PMF (Fin d → ZMod 2) := (Y.map ψ).map e
      have hXbar_ent : pmfEntropy Xbar = pmfEntropy (X.map ψ) :=
        pmfEntropy_map_of_injOn e.injective.injOn
      have hYbar_ent : pmfEntropy Ybar = pmfEntropy (Y.map ψ) :=
        pmfEntropy_map_of_injOn e.injective.injOn
      have hdist_bar : entropicRuzsaDist Xbar Ybar = k := by
        dsimp only [Xbar, Ybar, k]
        rw [entropicRuzsaDist_def, entropicRuzsaDist_def,
          ← PMF.map_subConv_hom (fun x y ↦ map_sub e x y),
          pmfEntropy_map_of_injOn e.injective.injOn,
          pmfEntropy_map_of_injOn e.injective.injOn,
          pmfEntropy_map_of_injOn e.injective.injOn]
      have h_hyp_bar : 8 * martonSubgroupDistConst C * entropicRuzsaDist Xbar Ybar <
          pmfEntropy Xbar + pmfEntropy Ybar := by
        rw [hXbar_ent, hYbar_ent, hdist_bar]; exact hstop
      obtain ⟨Kbar, hKbar_ne_bot, hlog_Kbar, hq_Kbar_le⟩ :=
        exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half hPFR Xbar Ybar h_hyp_bar
      let φ₁ : (Fin D → ZMod 2) →+ (Fin d → ZMod 2) := e.toAddMonoidHom.comp ψ
      have hφ₁_surj : Function.Surjective φ₁ :=
        e.surjective.comp (QuotientAddGroup.mk'_surjective H)
      let H₁ : AddSubgroup (Fin D → ZMod 2) := Kbar.comap φ₁
      have hH_le_H₁ : H ≤ H₁ := fun x hx ↦ by
        change e (ψ x) ∈ Kbar
        dsimp only [ψ]
        rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]
        exact Kbar.zero_mem
      let πK : (Fin d → ZMod 2) →+ ((Fin d → ZMod 2) ⧸ Kbar) := QuotientAddGroup.mk' Kbar
      let g : (Fin D → ZMod 2) →+ ((Fin d → ZMod 2) ⧸ Kbar) := πK.comp φ₁
      have hg_surj : Function.Surjective g := (QuotientAddGroup.mk'_surjective Kbar).comp hφ₁_surj
      have hg_ker : g.ker = H₁ := by
        ext x
        simp only [AddMonoidHom.mem_ker, g, AddMonoidHom.comp_apply, πK,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        rfl
      let qEquiv : ((Fin D → ZMod 2) ⧸ H₁) ≃+ ((Fin d → ZMod 2) ⧸ Kbar) :=
        (QuotientAddGroup.quotientAddEquivOfEq hg_ker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj)
      have hq₁_map_X : (X.map (QuotientAddGroup.mk' H₁)).map qEquiv = Xbar.map πK := by
        dsimp only [Xbar]; rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
      have hq₁_map_Y : (Y.map (QuotientAddGroup.mk' H₁)).map qEquiv = Ybar.map πK := by
        dsimp only [Ybar]; rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
      have hH₁_ent : pmfEntropy (X.map (QuotientAddGroup.mk' H₁)) +
          pmfEntropy (Y.map (QuotientAddGroup.mk' H₁)) ≤
          (1 / 2 : ℝ) * (pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ)) := by
        rw [← pmfEntropy_map_of_injOn qEquiv.injective.injOn (p := X.map (QuotientAddGroup.mk' H₁)),
          ← pmfEntropy_map_of_injOn qEquiv.injective.injOn (p := Y.map (QuotientAddGroup.mk' H₁)),
          hq₁_map_X, hq₁_map_Y]
        rw [hXbar_ent, hYbar_ent] at hq_Kbar_le
        exact hq_Kbar_le
      have hKbar_gt1 : 1 < Nat.card Kbar := by
        have hpos : 0 < Nat.card Kbar := Nat.card_pos
        have hne1 : Nat.card Kbar ≠ 1 := fun h1 ↦ by
          have hsub : Subsingleton Kbar := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hKbar_ne_bot (eq_bot_iff.mpr fun w hw ↦
            congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : Kbar) (0 : Kbar)))
        omega
      have hcard_q1 : Nat.card ((Fin D → ZMod 2) ⧸ H₁) =
          Nat.card ((Fin d → ZMod 2) ⧸ Kbar) := Nat.card_congr qEquiv.toEquiv
      have hcard_q : Nat.card ((Fin D → ZMod 2) ⧸ H) = Nat.card (Fin d → ZMod 2) :=
        Nat.card_congr e.toEquiv
      have hprod_d : Nat.card (Fin d → ZMod 2) =
          Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Kbar
      have hq1_pos : 0 < Nat.card ((Fin d → ZMod 2) ⧸ Kbar) := Nat.card_pos
      have hcard_lt : Nat.card ((Fin D → ZMod 2) ⧸ H₁) < N := by
        have hlt_d : Nat.card ((Fin d → ZMod 2) ⧸ Kbar) < Nat.card (Fin d → ZMod 2) := by
          calc Nat.card ((Fin d → ZMod 2) ⧸ Kbar)
              = Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * 1 := (mul_one _).symm
            _ < Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar :=
                Nat.mul_lt_mul_of_pos_left hKbar_gt1 hq1_pos
            _ = Nat.card (Fin d → ZMod 2) := hprod_d.symm
        rw [hcard_q1]; linarith [hcard_q]
      have hcard_H₁_eq : Nat.card H₁ = Nat.card Kbar * Nat.card H := by
        have hprod_D := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
        have hprod_D1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H₁
        have heq_mul : Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card H₁ =
            Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * (Nat.card Kbar * Nat.card H) := by
          calc Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card H₁
              = Nat.card ((Fin D → ZMod 2) ⧸ H₁) * Nat.card H₁ := by rw [hcard_q1]
            _ = Nat.card (Fin D → ZMod 2) := hprod_D1.symm
            _ = Nat.card ((Fin D → ZMod 2) ⧸ H) * Nat.card H := hprod_D
            _ = Nat.card (Fin d → ZMod 2) * Nat.card H := by rw [hcard_q]
            _ = (Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar) * Nat.card H := by
                rw [hprod_d]
            _ = Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * (Nat.card Kbar * Nat.card H) := by ring
        exact Nat.mul_left_cancel hq1_pos heq_mul
      obtain ⟨H', hH₁_le_H', hlog_H', hstop_H'⟩ :=
        ih (Nat.card ((Fin D → ZMod 2) ⧸ H₁)) hcard_lt H₁ le_rfl
      refine ⟨H', hH_le_H₁.trans hH₁_le_H', ?_, hstop_H'⟩
      have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hH₁_pos : (0 : ℝ) < (Nat.card H₁ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hH'_pos : (0 : ℝ) < (Nat.card H' : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hlog_step1 : Real.log ((Nat.card H₁ : ℝ) / (Nat.card H : ℝ)) ≤
          pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) := by
        rw [hcard_H₁_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hH_pos.ne']
        rw [hXbar_ent, hYbar_ent] at hlog_Kbar
        exact hlog_Kbar
      have hlog_add : Real.log ((Nat.card H' : ℝ) / (Nat.card H : ℝ)) =
          Real.log ((Nat.card H' : ℝ) / (Nat.card H₁ : ℝ)) +
            Real.log ((Nat.card H₁ : ℝ) / (Nat.card H : ℝ)) := by
        rw [Real.log_div hH'_pos.ne' hH_pos.ne', Real.log_div hH'_pos.ne' hH₁_pos.ne',
          Real.log_div hH₁_pos.ne' hH_pos.ne']; ring
      linarith

/-- **Iterative quotient entropy reduction from Marton PFR**: if `ZMod.IsMartonPFRExponent C`, then
for any `X, Y : PMF (Fin D → ZMod 2)`, there exists `H ≤ Fin D → ZMod 2` such that for
`ψ = QuotientAddGroup.mk' H`, `Real.log (Nat.card H) ≤ 2 * (pmfEntropy X + pmfEntropy Y)` and
`pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
8 * martonSubgroupDistConst C * entropicRuzsaDist (X.map ψ) (Y.map ψ)`, proved under standard Lean
axioms. -/
theorem exists_addSubgroup_quotient_pmfEntropy_le_of_isMartonPFRExponent {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {D : ℕ} (X Y : PMF (Fin D → ZMod 2)) :
    ∃ H : AddSubgroup (Fin D → ZMod 2),
      let ψ := QuotientAddGroup.mk' H
      Real.log (Nat.card H : ℝ) ≤ 2 * (pmfEntropy X + pmfEntropy Y) ∧
      pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
        8 * martonSubgroupDistConst C * entropicRuzsaDist (X.map ψ) (Y.map ψ) := by
  obtain ⟨H', _, hlog, hstop⟩ :=
    exists_addSubgroup_quotient_pmfEntropy_le_aux hPFR X Y
      (Nat.card ((Fin D → ZMod 2) ⧸ (⊥ : AddSubgroup (Fin D → ZMod 2)))) ⊥ le_rfl
  have hbot_card : Nat.card (⊥ : AddSubgroup (Fin D → ZMod 2)) = 1 := by simp
  have hψbot_inj : Function.Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup (Fin D → ZMod 2))) :=
    fun x y hxy ↦ by
      have hsub := QuotientAddGroup.eq.mp hxy
      rwa [AddSubgroup.mem_bot, neg_add_eq_zero] at hsub
  rw [hbot_card, Nat.cast_one, div_one,
    pmfEntropy_map_of_injOn hψbot_inj.injOn, pmfEntropy_map_of_injOn hψbot_inj.injOn] at hlog
  exact ⟨H', hlog, hstop⟩

end QuotientIteration

end InformationTheory

end
