module

public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Admissible Potential Continuity and Weak-to-Dual Compactness

Global $L^q$ bilinear boundedness and weak-to-dual compactness for admissible nonnegative
potentials $V \in L^q(\mathbb{R}^N)$ on $H^1(\mathbb{R}^N) = W_0^{1,2}(\mathbb{R}^N)$,
proved under standard Lean axioms:

* `SemilinearEllipticSplitting.PotentialCompactness.exists_potential_mul_bound`:
  $(u, v) \mapsto V u v \in L^1(\mathbb{R}^N)$ with a uniform $H^1(\mathbb{R}^N)$ bilinear bound.
* `SemilinearEllipticSplitting.PotentialCompactness.exists_potential_weak_null_dual_bound`:
  if $v_n \rightharpoonup 0$ weakly in $H^1(\mathbb{R}^N)$, then
  $\sup_{\|w\| \le 1} \int_{\mathbb{R}^N} |V v_n w| \to 0$.
-/

public section
noncomputable section

namespace SemilinearEllipticSplitting.PotentialCompactness

open Bornology Filter _root_.MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section PotentialCompactness

private lemma aestronglyMeasurable_val {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N]))) volume :=
  (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).mono_measure
    (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl)

private lemma eLpNorm_two_val_le {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) 2 volume ≤ ENNReal.ofReal ‖u‖ := by
  have h1 : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) 2 volume =
      ENNReal.ofReal ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
    have hdef : ‖W1p.value (u : H¹(⊤Ω[N]))‖ =
        (eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) 2 volume).toReal := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.norm_def (W1p.value (u : H¹(⊤Ω[N])))
    have hfin : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) 2 volume ≠ ∞ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.eLpNorm_ne_top (W1p.value (u : H¹(⊤Ω[N])))
    exact (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal hdef.symm)
  have h2 : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ≤ ‖u‖ :=
    (W1p.norm_value_le (u : H¹(⊤Ω[N]))).trans_eq (Submodule.norm_coe u)
  exact h1.trans_le (ENNReal.ofReal_le_ofReal h2)

private lemma lintegral_enorm_sq_eq_ofReal_ball {N : ℕ} (u : H₀¹(⊤Ω[N])) (R : ℝ) :
    (∫⁻ x in ball (0 : ℝ^[N]) R, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) := by
  have hmem := Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hmem
  have hint : IntegrableOn (fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2)
      (ball (0 : ℝ^[N]) R) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq.integrableOn
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, sq_abs]

private lemma setIntegral_abs_mul_le_sqrt_mul_norm {N : ℕ} (u v : H₀¹(⊤Ω[N])) (R : ℝ) :
    IntegrableOn (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|)
      (ball (0 : ℝ^[N]) R) volume ∧
    (∫ x in ball (0 : ℝ^[N]) R, |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) ≤
      Real.sqrt (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) * ‖v‖ := by
  have hu_m := (aestronglyMeasurable_val u).restrict (s := ball (0 : ℝ^[N]) R)
  have hv_m := (aestronglyMeasurable_val v).restrict (s := ball (0 : ℝ^[N]) R)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : ℝ^[N]) R))
    Real.HolderConjugate.two_two hu_m.eNorm hv_m.eNorm
  have hmul : (fun x ↦ ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ) =
      (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ) * (fun x ↦ ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ) := by
    funext x
    simp only [Pi.mul_apply, ← ofReal_norm, Real.norm_eq_abs, abs_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _)]
  have hv_ball : (∫⁻ x in ball (0 : ℝ^[N]) R, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal ‖v‖ := by
    have hmono : (∫⁻ x in ball (0 : ℝ^[N]) R, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ) :=
      setLIntegral_le_lintegral (ball (0 : ℝ^[N]) R) _
    have he2 : (∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        eLpNorm (W1p.value (v : H¹(⊤Ω[N]))) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aestronglyMeasurable_val v)]
      simp
    exact ((ENNReal.rpow_le_rpow hmono (by positivity)).trans_eq he2).trans (eLpNorm_two_val_le v)
  have hu_nn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) R, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hu_ball : (∫⁻ x in ball (0 : ℝ^[N]) R, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) =
      ENNReal.ofReal
        (Real.sqrt (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2)) := by
    rw [lintegral_enorm_sq_eq_ofReal_ball u R,
      ENNReal.ofReal_rpow_of_nonneg hu_nn (by positivity), ← Real.sqrt_eq_rpow]
  have hlint : (∫⁻ x in ball (0 : ℝ^[N]) R,
        ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ) ≤
      ENNReal.ofReal
        (Real.sqrt (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) * ‖v‖) := by
    have h1 := (congrArg (lintegral (volume.restrict (ball (0 : ℝ^[N]) R))) hmul).trans_le
      (hcs.trans (mul_le_mul' hu_ball.le hv_ball))
    exact h1.trans_eq (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  have hint : IntegrableOn (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|)
      (ball (0 : ℝ^[N]) R) volume :=
    ⟨continuous_abs.comp_aestronglyMeasurable (hu_m.mul hv_m), hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have heq : ENNReal.ofReal (∫ x in ball (0 : ℝ^[N]) R,
        |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) =
      ∫⁻ x in ball (0 : ℝ^[N]) R,
        ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
    (heq.trans_le hlint)

private lemma integral_abs_mul_le_norm_mul_norm {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) volume ∧
    (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) ≤ ‖u‖ * ‖v‖ := by
  have hu_m := aestronglyMeasurable_val u
  have hv_m := aestronglyMeasurable_val v
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hu_m.eNorm hv_m.eNorm
  have hmul : (fun x ↦ ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ) =
      (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ) * (fun x ↦ ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ) := by
    funext x
    simp only [Pi.mul_apply, ← ofReal_norm, Real.norm_eq_abs, abs_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _)]
  have hu2 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖u‖ := by
    have he : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_m]; simp
    exact he.trans_le (eLpNorm_two_val_le u)
  have hv2 : (∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖v‖ := by
    have he : (∫⁻ x, ‖W1p.value (v : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        eLpNorm (W1p.value (v : H¹(⊤Ω[N]))) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv_m]; simp
    exact he.trans_le (eLpNorm_two_val_le v)
  have hlint : (∫⁻ x, ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ) ≤
      ENNReal.ofReal (‖u‖ * ‖v‖) :=
    ((congrArg (lintegral volume) hmul).trans_le (hcs.trans (mul_le_mul' hu2 hv2))).trans_eq
      (ENNReal.ofReal_mul (norm_nonneg u)).symm
  have hint : Integrable
      (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) volume :=
    ⟨continuous_abs.comp_aestronglyMeasurable (hu_m.mul hv_m), hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have heq : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) =
      ∫⁻ x, ‖|W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp
    (heq.trans_le hlint)

private lemma exists_r_embedding_for_potential {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    (hq1 : max (ENNReal.ofReal ((N : ℝ) / 2)) 1 ≤ q) (hq2 : N = 2 → q ≠ 1) :
    ∃ (r : ℝ≥0∞) (C : ℝ≥0), (∀ u : H₀¹(⊤Ω[N]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) r volume ≤ C * ENNReal.ofReal ‖u‖) ∧
      (q = ∞ ∧ r = 2 ∨ q = 1 ∧ r = ∞ ∨
        ∃ q_r r_r : ℝ, 1 < q_r ∧ 2 < r_r ∧ q = ENNReal.ofReal q_r ∧ r = ENNReal.ofReal r_r ∧
          q_r⁻¹ + 2 * r_r⁻¹ = 1) := by
  have h1q : 1 ≤ q := (le_max_right _ _).trans hq1
  have hNq : ENNReal.ofReal ((N : ℝ) / 2) ≤ q := (le_max_left _ _).trans hq1
  by_cases hqtop : q = ∞
  · refine ⟨2, 1, fun u ↦ ?_, Or.inl ⟨hqtop, rfl⟩⟩
    exact (eLpNorm_two_val_le u).trans_eq (by rw [ENNReal.coe_one, one_mul])
  · by_cases hqone : q = 1
    · have hN1 : N = 1 := by
        have hle : ENNReal.ofReal ((N : ℝ) / 2) ≤ ENNReal.ofReal 1 := by
          simpa only [hqone, ENNReal.ofReal_one] using hNq
        have hNle2 : (N : ℝ) / 2 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
        have hNle2' : N ≤ 2 := by exact_mod_cast (show (N : ℝ) ≤ 2 by linarith)
        have hne2 : N ≠ 2 := fun h2 ↦ hq2 h2 hqone
        omega
      subst hN1
      have hmor := exists_global_morrey_eLpNorm_top_le
      exact ⟨∞, hmor.choose, hmor.choose_spec, Or.inr (Or.inl ⟨hqone, rfl⟩)⟩
    · have hq_gt1 : 1 < q := lt_of_le_of_ne h1q (Ne.symm hqone)
      let q_r : ℝ := q.toReal
      have hqr_gt1 : 1 < q_r := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).mpr hq_gt1
      have hq_eq : q = ENNReal.ofReal q_r := (ENNReal.ofReal_toReal hqtop).symm
      let r_r : ℝ := 2 * q_r / (q_r - 1)
      have hrr_gt2 : 2 < r_r := by
        dsimp [r_r]
        rw [lt_div_iff₀ (by linarith)]
        linarith
      have hconj_eq : q_r⁻¹ + 2 * r_r⁻¹ = 1 := by
        dsimp [r_r]
        field_simp [(by linarith : q_r ≠ 0), (by linarith : q_r - 1 ≠ 0)]
        ring
      have hN_le_qr : (N : ℝ) / 2 ≤ q_r := by
        have h1 : ENNReal.ofReal ((N : ℝ) / 2) ≤ ENNReal.ofReal q_r := hq_eq ▸ hNq
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h1
      rcases eq_or_lt_of_le hN_le_qr with hNeq | hNlt
      · have hN3 : 3 ≤ N := by
          have : (2 : ℝ) < N := by linarith
          exact_mod_cast (show (2 : ℕ) < N by exact_mod_cast this)
        have hrr_crit : r_r = sobolevCriticalExp N := by
          rw [sobolevCriticalExp_def]; dsimp [r_r]; rw [← hNeq]
          have hN2 : (N : ℝ) - 2 ≠ 0 := by
            have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3; linarith
          field_simp [hN2]
        have hcrit := exists_global_critical_eLpNorm_le hN3
        refine ⟨ENNReal.ofReal r_r, hcrit.choose, fun u ↦ ?_,
          Or.inr (Or.inr ⟨q_r, r_r, hqr_gt1, hrr_gt2, hq_eq, rfl, hconj_eq⟩)⟩
        exact hrr_crit.symm ▸ hcrit.choose_spec u
      · have hgap : (2 : ℝ)⁻¹ - r_r⁻¹ < (N : ℝ)⁻¹ := by
          have h1 : (2 : ℝ)⁻¹ - r_r⁻¹ = (2 * q_r)⁻¹ := by
            dsimp [r_r]; field_simp [(by linarith : q_r ≠ 0), (by linarith : q_r - 1 ≠ 0)]; ring
          rw [h1]
          exact inv_strictAnti₀ (by positivity) (by linarith)
        have hsub := exists_global_subcritical_eLpNorm_le hN hrr_gt2.le hgap
        exact ⟨ENNReal.ofReal r_r, hsub.choose, hsub.choose_spec,
          Or.inr (Or.inr ⟨q_r, r_r, hqr_gt1, hrr_gt2, hq_eq, rfl, hconj_eq⟩)⟩

private lemma ennreal_pot_rhs_eq {w : ℝ≥0∞} (hw : w ≠ ∞) (C : ℝ≥0) {a b : ℝ}
    (ha : 0 ≤ a) :
    w * ((C : ℝ≥0∞) * ENNReal.ofReal a) * ((C : ℝ≥0∞) * ENNReal.ofReal b) =
      ENNReal.ofReal ((C : ℝ) ^ 2 * w.toReal * a * b) := by
  nth_rw 1 [← ENNReal.ofReal_toReal hw]
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg C.coe_nonneg ha))]
  congr 1; ring

private lemma lintegral_mul3_le_of_cases {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q r : ℝ≥0∞} {C : ℝ≥0} {a b : ℝ} {W f g : α → ℝ}
    (hW : MemLp W q μ) (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : eLpNorm f r μ ≤ C * ENNReal.ofReal a) (hg : eLpNorm g r μ ≤ C * ENNReal.ofReal b)
    (hcases : q = ∞ ∧ r = 2 ∨ q = 1 ∧ r = ∞ ∨
      ∃ q_r r_r : ℝ, 1 < q_r ∧ 2 < r_r ∧ q = ENNReal.ofReal q_r ∧ r = ENNReal.ofReal r_r ∧
        q_r⁻¹ + 2 * r_r⁻¹ = 1) :
    (∫⁻ x, ‖W x * f x * g x‖ₑ ∂μ) ≤
      eLpNorm W q μ * ((C : ℝ≥0∞) * ENNReal.ofReal a) * ((C : ℝ≥0∞) * ENNReal.ofReal b) := by
  have hmul_enorm : (fun x ↦ ‖W x * f x * g x‖ₑ) =
      fun x ↦ ‖W x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ :=
    funext fun x ↦ by simp only [eNorm_mul]
  rw [hmul_enorm]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q_r, r_r, hqr1, hrr2, rfl, rfl, hsum⟩
  · have hWae : ∀ᵐ x ∂μ, ‖W x‖ₑ ≤ eLpNorm W ∞ μ := by
      simpa only [eLpNorm_exponent_top hW.aestronglyMeasurable] using
        ae_le_eLpNormEssSup (f := W) (μ := μ)
    have hle1 : (∫⁻ x, ‖W x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
        eLpNorm W ∞ μ * ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := by
      rw [← lintegral_const_mul' _ _ hW.eLpNorm_lt_top.ne]
      refine lintegral_mono_ae (hWae.mono fun x hx ↦ ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (mul_le_mul' hx le_rfl) le_rfl
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hf_m.eNorm hg_m.eNorm
    have hf2 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm f 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf_m]; simp
    have hg2 : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm g 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_m]; simp
    have hcs' : (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal a) * ((C : ℝ≥0∞) * ENNReal.ofReal b) :=
      (hcs.trans_eq (congrArg₂ (· * ·) hf2 hg2)).trans (mul_le_mul' hf hg)
    exact (hle1.trans (mul_le_mul' le_rfl hcs')).trans_eq (mul_assoc _ _ _).symm
  · have hfae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ (C : ℝ≥0∞) * ENNReal.ofReal a := by
      have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
        simpa only [eLpNorm_exponent_top hf_m] using ae_le_eLpNormEssSup (f := f) (μ := μ)
      exact h1.mono fun x hx ↦ hx.trans hf
    have hgae : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ (C : ℝ≥0∞) * ENNReal.ofReal b := by
      have h1 : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
        simpa only [eLpNorm_exponent_top hg_m] using ae_le_eLpNormEssSup (f := g) (μ := μ)
      exact h1.mono fun x hx ↦ hx.trans hg
    have hle : (∫⁻ x, ‖W x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
        ∫⁻ x, ‖W x‖ₑ * (((C : ℝ≥0∞) * ENNReal.ofReal a) * ((C : ℝ≥0∞) * ENNReal.ofReal b)) ∂μ := by
      refine lintegral_mono_ae (hfae.mp (hgae.mono fun x hgx hfx ↦ ?_))
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' hfx hgx)
    refine hle.trans_eq ?_
    rw [lintegral_mul_const' _ _ (by finiteness),
      ← eLpNorm_one_eq_lintegral_eNorm hW.aestronglyMeasurable, ← mul_assoc]
  · have hqr0 : 0 < q_r := by linarith
    have hrr0 : 0 < r_r := by linarith
    let s : ℝ := r_r / 2
    have hconj1 : q_r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨hqr1, ?_⟩
      dsimp [s]
      have : (r_r / 2)⁻¹ = 2 * r_r⁻¹ := by field_simp [hrr0.ne']
      rw [this]; exact hsum
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj1
      hW.aestronglyMeasurable.eNorm (hf_m.eNorm.mul hg_m.eNorm)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hf_m.eNorm.pow_const s) (hg_m.eNorm.pow_const s)
    have hpow_fg : (fun x ↦ (‖f x‖ₑ * ‖g x‖ₑ) ^ s) =
        (fun x ↦ ‖f x‖ₑ ^ s) * (fun x ↦ ‖g x‖ₑ ^ s) :=
      funext fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ (by dsimp [s]; positivity)
    have hf_s2 : (fun x ↦ (‖f x‖ₑ ^ s) ^ (2 : ℝ)) = fun x ↦ ‖f x‖ₑ ^ r_r :=
      funext fun x ↦ by rw [← ENNReal.rpow_mul]; congr 1; dsimp [s]; ring
    have hg_s2 : (fun x ↦ (‖g x‖ₑ ^ s) ^ (2 : ℝ)) = fun x ↦ ‖g x‖ₑ ^ r_r :=
      funext fun x ↦ by rw [← ENNReal.rpow_mul]; congr 1; dsimp [s]; ring
    have h2' : (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ s ∂μ) ^ (1 / s) ≤
        eLpNorm f (ENNReal.ofReal r_r) μ * eLpNorm g (ENNReal.ofReal r_r) μ := by
      have h2a := ENNReal.rpow_le_rpow
        ((congrArg (lintegral μ) hpow_fg).trans_le
          (h2.trans_eq (congrArg₂ (fun u v : ℝ≥0∞ ↦ u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ))
            (congrArg (lintegral μ) hf_s2) (congrArg (lintegral μ) hg_s2))))
        (by dsimp [s]; positivity : 0 ≤ 1 / s)
      have hexp : (1 / 2 : ℝ) * (1 / s) = 1 / r_r := by dsimp [s]; field_simp [hrr0.ne']
      have hmul_rpow :
          ((∫⁻ x, ‖f x‖ₑ ^ r_r ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖g x‖ₑ ^ r_r ∂μ) ^ (1 / 2 : ℝ)) ^
            (1 / s) =
          (∫⁻ x, ‖f x‖ₑ ^ r_r ∂μ) ^ (1 / r_r) * (∫⁻ x, ‖g x‖ₑ ^ r_r ∂μ) ^ (1 / r_r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by dsimp [s]; positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp]
      have hfr : (∫⁻ x, ‖f x‖ₑ ^ r_r ∂μ) ^ (1 / r_r) = eLpNorm f (ENNReal.ofReal r_r) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hrr0).ne'
          ENNReal.ofReal_ne_top hf_m, ENNReal.toReal_ofReal hrr0.le]
      have hgr : (∫⁻ x, ‖g x‖ₑ ^ r_r ∂μ) ^ (1 / r_r) = eLpNorm g (ENNReal.ofReal r_r) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hrr0).ne'
          ENNReal.ofReal_ne_top hg_m, ENNReal.toReal_ofReal hrr0.le]
      exact h2a.trans_eq (hmul_rpow.trans (congrArg₂ (· * ·) hfr hgr))
    have hWq : (∫⁻ x, ‖W x‖ₑ ^ q_r ∂μ) ^ (1 / q_r) = eLpNorm W (ENNReal.ofReal q_r) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hqr0).ne'
        ENNReal.ofReal_ne_top hW.aestronglyMeasurable, ENNReal.toReal_ofReal hqr0.le]
    have h1a : (∫⁻ x, ‖W x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
        eLpNorm W (ENNReal.ofReal q_r) μ * (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ s ∂μ) ^ (1 / s) := by
      have hre : (fun x ↦ ‖W x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ) =
          (fun x ↦ ‖W x‖ₑ) * (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) :=
        funext fun x ↦ by simp only [Pi.mul_apply, mul_assoc]
      exact (congrArg (lintegral μ) hre).trans_le (h1.trans_eq (congrArg (· * _) hWq))
    exact (h1a.trans (mul_le_mul' le_rfl (h2'.trans (mul_le_mul' hf hg)))).trans_eq
      (mul_assoc _ _ _).symm

private lemma integrable_mul3_and_bound_of_cases {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q r : ℝ≥0∞} {C : ℝ≥0} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {W f g : α → ℝ}
    (hW : MemLp W q μ) (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : eLpNorm f r μ ≤ C * ENNReal.ofReal a) (hg : eLpNorm g r μ ≤ C * ENNReal.ofReal b)
    (hcases : q = ∞ ∧ r = 2 ∨ q = 1 ∧ r = ∞ ∨
      ∃ q_r r_r : ℝ, 1 < q_r ∧ 2 < r_r ∧ q = ENNReal.ofReal q_r ∧ r = ENNReal.ofReal r_r ∧
        q_r⁻¹ + 2 * r_r⁻¹ = 1) :
    Integrable (fun x ↦ W x * f x * g x) μ ∧
      (∫ x, |W x * f x * g x| ∂μ) ≤ (C : ℝ) ^ 2 * (eLpNorm W q μ).toReal * a * b := by
  have hprod_m : AEStronglyMeasurable (fun x ↦ W x * f x * g x) μ :=
    (hW.aestronglyMeasurable.mul hf_m).mul hg_m
  have hlint_le := lintegral_mul3_le_of_cases hW hf_m hg_m hf hg hcases
  have hfin : (∫⁻ x, ‖W x * f x * g x‖ₑ ∂μ) < ∞ :=
    hlint_le.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hW.eLpNorm_lt_top (by finiteness))
      (by finiteness))
  have hint : Integrable (fun x ↦ W x * f x * g x) μ := ⟨hprod_m, hfin⟩
  refine ⟨hint, ?_⟩
  have hlhs : ENNReal.ofReal (∫ x, |W x * f x * g x| ∂μ) = ∫⁻ x, ‖W x * f x * g x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
  have hle_ofReal : ENNReal.ofReal (∫ x, |W x * f x * g x| ∂μ) ≤
      ENNReal.ofReal ((C : ℝ) ^ 2 * (eLpNorm W q μ).toReal * a * b) :=
    (hlhs.trans_le hlint_le).trans_eq (ennreal_pot_rhs_eq hW.eLpNorm_lt_top.ne C ha)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal

private lemma exists_mul_bound_of_memLp_potential {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    (hq1 : max (ENNReal.ofReal ((N : ℝ) / 2)) 1 ≤ q) (hq2 : N = 2 → q ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ^[N] → ℝ), MemLp W q volume → ∀ u v : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ W x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |W x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) ≤
        C * (eLpNorm W q volume).toReal * ‖u‖ * ‖v‖ := by
  have hemb := exists_r_embedding_for_potential hN hq1 hq2
  have hemb2 := hemb.choose_spec
  exact ⟨(hemb2.choose : ℝ) ^ 2, sq_nonneg _, fun W hW u v ↦
    integrable_mul3_and_bound_of_cases (norm_nonneg u) (norm_nonneg v) hW
      (aestronglyMeasurable_val u) (aestronglyMeasurable_val v)
      (hemb2.choose_spec.1 u) (hemb2.choose_spec.1 v) hemb2.choose_spec.2⟩

/-- Admissible potential continuity: `V * u * v ∈ L¹(ℝ^N)` with uniform bilinear `H¹` bound. -/
theorem exists_potential_mul_bound {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |V x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x|) ≤
        C * ‖u‖ * ‖v‖ := by
  have hV' := isAdmissiblePotential_iff.mp hV
  have hmul := exists_mul_bound_of_memLp_potential hN hV'.1 hV'.2.1
  exact ⟨hmul.choose * (eLpNorm V q volume).toReal,
    mul_nonneg hmul.choose_spec.1 ENNReal.toReal_nonneg,
    fun u v ↦ hmul.choose_spec.2 V hV.memLp u v⟩

private lemma abs_sub_clamp_le {a t : ℝ} (ha : 0 ≤ a) :
    |t - max (-a) (min a t)| ≤ |t| := by
  rcases le_total t (-a) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t a with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
      exact abs_nonneg t
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

private lemma abs_clamp_le {a t : ℝ} (ha : 0 ≤ a) :
    |max (-a) (min a t)| ≤ a :=
  abs_le.mpr ⟨le_max_left (-a) _, max_le (by linarith) (min_le_left a t)⟩

private lemma tendsto_setIntegral_sq_zero_of_weak_zero {N : ℕ} {v : ℕ → H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0))) (R : ℝ) :
    Tendsto (fun n ↦ ∫ x in ball (0 : ℝ^[N]) R, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2)
      atTop (𝓝 0) := by
  refine (tendsto_setIntegral_sq_sub_zero_of_weak hw R).congr fun n ↦ integral_congr_ae ?_
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hz
  filter_upwards [ae_restrict_of_ae hz] with x hx
  rw [Submodule.coe_zero, W1p.value_zero, hx, Pi.zero_apply, sub_zero]

private lemma exists_trunc_eLpNorm_lt {N : ℕ} {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) (hV : MemLp V q volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let W : ℝ^[N] → ℝ := (ball (0 : ℝ^[N]) (k : ℝ)).indicator
        (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))
      MemLp (V - W) q volume ∧ (eLpNorm (V - W) q volume).toReal < ε := by
  let q_r : ℝ := q.toReal
  have hq_eq : q = ENNReal.ofReal q_r := (ENNReal.ofReal_toReal hqtop).symm
  have hqr_ge1 : 1 ≤ q_r := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hqtop hq1
  have hqr_pos : 0 < q_r := by linarith
  let W : ℕ → ℝ^[N] → ℝ := fun k ↦
    (ball (0 : ℝ^[N]) (k : ℝ)).indicator (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))
  have hWm : ∀ k, AEStronglyMeasurable (W k) volume := fun k ↦
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hV.aestronglyMeasurable).indicator isOpen_ball.measurableSet
  have hdiff_le : ∀ k x, |V x - W k x| ≤ |V x| := by
    intro k x
    dsimp [W]
    by_cases hx : x ∈ ball (0 : ℝ^[N]) (k : ℝ)
    · rw [indicator_of_mem hx]
      exact abs_sub_clamp_le (Nat.cast_nonneg k)
    · rw [indicator_of_notMem hx, sub_zero]
  have hmem_diff : ∀ k, MemLp (V - W k) q volume := fun k ↦
    hV.mono (hV.aestronglyMeasurable.sub (hWm k)) (Eventually.of_forall fun x ↦ by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hdiff_le k x)
  have hVq_int : Integrable (fun x ↦ |V x| ^ q_r) volume := by
    have h1 := hV.integrable_norm_rpow (hq_eq ▸ (ENNReal.ofReal_pos.mpr hqr_pos).ne') hqtop
    simpa only [Real.norm_eq_abs, hq_eq, ENNReal.toReal_ofReal hqr_pos.le] using h1
  have hdiff_int : ∀ k, Integrable (fun x ↦ |V x - W k x| ^ q_r) volume := fun k ↦ by
    have h1 := (hmem_diff k).integrable_norm_rpow
      (hq_eq ▸ (ENNReal.ofReal_pos.mpr hqr_pos).ne') hqtop
    simpa only [Pi.sub_apply, Real.norm_eq_abs, hq_eq, ENNReal.toReal_ofReal hqr_pos.le] using h1
  have hlim_int : Tendsto (fun k ↦ ∫ x, |V x - W k x| ^ q_r) atTop (𝓝 0) := by
    have hdom : Tendsto (fun k ↦ ∫ x, |V x - W k x| ^ q_r) atTop
        (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |V x| ^ q_r)
        (fun k ↦ (hdiff_int k).aestronglyMeasurable) hVq_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q_r)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hdiff_le k x) hqr_pos.le)
        (Eventually.of_forall fun x ↦ by
          obtain ⟨K, hK⟩ := exists_nat_gt (max ‖x‖ |V x|)
          refine (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
          have hK_le : max ‖x‖ |V x| < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
          have hx_ball : x ∈ ball (0 : ℝ^[N]) (k : ℝ) := by
            rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (le_max_left _ _) hK_le
          have hVx_le : |V x| ≤ (k : ℝ) := (le_max_right _ _).trans hK_le.le
          have hW_eq : W k x = V x := by
            dsimp [W]
            rw [indicator_of_mem hx_ball, min_eq_right (le_of_abs_le hVx_le),
              max_eq_right (neg_le_of_abs_le hVx_le)]
          dsimp only
          rw [hW_eq, sub_self, abs_zero, Real.zero_rpow hqr_pos.ne'])
    rwa [integral_zero] at hdom
  have htoReal_eq : ∀ k, (eLpNorm (V - W k) q volume).toReal =
      (∫ x, |V x - W k x| ^ q_r) ^ (1 / q_r) := by
    intro k
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (hq_eq ▸ (ENNReal.ofReal_pos.mpr hqr_pos).ne')
      hqtop (hV.aestronglyMeasurable.sub (hWm k))
    have h2 : (∫⁻ x, ‖(V - W k) x‖ₑ ^ q_r) = ENNReal.ofReal (∫ x, |V x - W k x| ^ q_r) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdiff_int k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q_r)]
      refine lintegral_congr fun x ↦ ?_
      rw [Pi.sub_apply, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr_pos.le]
    have hnn : 0 ≤ ∫ x, |V x - W k x| ^ q_r :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q_r
    rw [hq_eq, ENNReal.toReal_ofReal hqr_pos.le, h2,
      ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)] at h1
    rw [hq_eq, h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]
  have hlim : Tendsto (fun k ↦ (eLpNorm (V - W k) q volume).toReal) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ (∫ x, |V x - W k x| ^ q_r) ^ (1 / q_r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hqr_pos).ne'] using
        ((Real.continuous_rpow_const (one_div_pos.mpr hqr_pos).le).tendsto 0).comp hlim_int
    exact hpow.congr fun k ↦ (htoReal_eq k).symm
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  refine ⟨k, hmem_diff k, ?_⟩
  have h1 := hk k le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1

private lemma exists_norm_le_of_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {v : ℕ → H} {v₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H v₀))) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖v n‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  refine ⟨max M 0 + 1, by positivity, fun n ↦ ?_⟩
  linarith [hM (v n) (mem_range_self n), le_max_left M 0]

private lemma exists_delta_of_eventually_dual_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (F : ℕ → H → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF_zero : ∀ n, F n 0 = 0)
    (hF_bd : ∀ n w, F n w ≤ K * ‖w‖)
    (hF_scale : ∀ (n : ℕ) (w : H) {t : ℝ}, 0 < t → F n (t • w) = t * F n w)
    (heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : H, F n w ≤ ε * ‖w‖) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ (n : ℕ) (w : H), F n w ≤ δ n * ‖w‖ := by
  let S : ℕ → Set ℝ := fun n ↦ {r : ℝ | ∃ w : H, ‖w‖ ≤ 1 ∧ r = F n w}
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨0, 0, by simp, (hF_zero n).symm⟩
  have hS_bdd : ∀ n, BddAbove (S n) := fun n ↦ ⟨K, by
    rintro _ ⟨w, hw1, rfl⟩
    exact (hF_bd n w).trans (mul_le_of_le_one_right hK hw1)⟩
  let δ : ℕ → ℝ := fun n ↦ sSup (S n)
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ le_csSup (hS_bdd n) ⟨0, by simp, (hF_zero n).symm⟩
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (heps (ε / 2) (half_pos hε))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn n)]
    have hle : δ n ≤ ε / 2 := csSup_le (hS_ne n) (by
      rintro _ ⟨w, hw1, rfl⟩
      exact (hN₀ n hn w).trans (mul_le_of_le_one_right (half_pos hε).le hw1))
    linarith
  refine ⟨δ, hδ_lim, fun n w ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; rw [hF_zero n, norm_zero, mul_zero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw₁_norm : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hle : F n (‖w‖⁻¹ • w) ≤ δ n := le_csSup (hS_bdd n) ⟨‖w‖⁻¹ • w, hw₁_norm, rfl⟩
    rw [hF_scale n w (inv_pos.mpr hw_pos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hw_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, mul_comm] at hmul
    exact hmul

private lemma exists_potential_weak_null_eps_top {N : ℕ} {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) (hqtop : q = ∞) {v : ℕ → H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)))
    {M' : ℝ} (hM'_pos : 0 < M') (hM' : ∀ n, ‖v n‖ ≤ M')
    (hVint : ∀ u w : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : H₀¹(⊤Ω[N]),
      (∫ x, |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤ ε * ‖w‖ := by
  have hdecay := (isAdmissiblePotential_iff_forall_norm_ge.mp hV).2.2.2.2 hqtop
  have hR_ex := hdecay (ε / (2 * M')) (by positivity)
  let R₀ : ℝ := hR_ex.choose
  have hR₀ := hR_ex.choose_spec
  let R : ℝ := max R₀ 1
  have hVinf : ∀ᵐ x ∂volume, |V x| ≤ (eLpNorm V ∞ volume).toReal := by
    have h1 : ∀ᵐ x ∂volume, ‖V x‖ₑ ≤ eLpNorm V ∞ volume := by
      simpa only [eLpNorm_exponent_top hV.memLp.aestronglyMeasurable] using
        ae_le_eLpNormEssSup (f := V) (μ := volume)
    have hfin : eLpNorm V ∞ volume ≠ ∞ := hqtop ▸ hV.memLp.eLpNorm_lt_top.ne
    filter_upwards [h1] with x hx
    simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hfin hx
  let L : ℝ := (eLpNorm V ∞ volume).toReal + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hloc0 := tendsto_setIntegral_sq_zero_of_weak_zero hw R
  have hN_ex := Metric.tendsto_atTop.mp hloc0 ((ε / (2 * L)) ^ 2) (by positivity)
  refine eventually_atTop.mpr ⟨hN_ex.choose, fun n hn w ↦ ?_⟩
  have hball_le : (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2) ≤
      (ε / (2 * L)) ^ 2 := by
    have hnn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) R, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2 :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have h1 := hN_ex.choose_spec n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact h1.le
  have hint := (hVint (v n) w).abs
  have hball_meas : MeasurableSet (ball (0 : ℝ^[N]) R) := isOpen_ball.measurableSet
  have hpart1 : (∫ x in ball (0 : ℝ^[N]) R,
      |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
      (ε / 2) * ‖w‖ := by
    have hcs := setIntegral_abs_mul_le_sqrt_mul_norm (v n) w R
    have hmono : (∫ x in ball (0 : ℝ^[N]) R,
        |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
        ∫ x in ball (0 : ℝ^[N]) R,
          L * |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x| := by
      refine setIntegral_mono_ae_restrict hint.integrableOn (hcs.1.const_mul L) ?_
      filter_upwards [ae_restrict_of_ae hVinf] with x hx
      rw [mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
    have hsqrt : Real.sqrt (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2) ≤
        ε / (2 * L) :=
      (Real.sqrt_le_sqrt hball_le).trans_eq (Real.sqrt_sq (by positivity))
    calc (∫ x in ball (0 : ℝ^[N]) R,
          |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|)
        ≤ L * ∫ x in ball (0 : ℝ^[N]) R,
            |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x| := by
          rwa [integral_const_mul] at hmono
      _ ≤ L * (Real.sqrt (∫ x in ball (0 : ℝ^[N]) R, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2) *
            ‖w‖) := mul_le_mul_of_nonneg_left hcs.2 hL.le
      _ ≤ L * ((ε / (2 * L)) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg w)) hL.le
      _ = (ε / 2) * ‖w‖ := by field_simp [hL.ne']
  have hpart2 : (∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
      |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
      (ε / 2) * ‖w‖ := by
    have hall := integral_abs_mul_le_norm_mul_norm (v n) w
    have hmono : (∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
        |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
        ∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
          (ε / (2 * M')) * |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x| := by
      refine setIntegral_mono_on hint.integrableOn (hall.1.const_mul _).integrableOn
        isOpen_ball.measurableSet.compl fun x hx ↦ ?_
      have hRx : R₀ ≤ ‖x‖ := (le_max_left R₀ 1).trans (by
        have hnot : ¬ ‖x‖ < R := by simpa only [mem_compl_iff, mem_ball_zero_iff] using hx
        linarith)
      rw [mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hR₀ x hRx).le (abs_nonneg _)
    have hsub : (∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
        |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
        ∫ x, |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x| :=
      setIntegral_le_integral hall.1 (Eventually.of_forall fun _ ↦ abs_nonneg _)
    calc (∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
          |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|)
        ≤ (ε / (2 * M')) * ∫ x in (ball (0 : ℝ^[N]) R)ᶜ,
            |W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x| := by
          rwa [integral_const_mul] at hmono
      _ ≤ (ε / (2 * M')) * (‖v n‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hsub.trans hall.2) (by positivity)
      _ ≤ (ε / (2 * M')) * (M' * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM' n) (norm_nonneg w))
            (by positivity)
      _ = (ε / 2) * ‖w‖ := by field_simp [hM'_pos.ne']
  exact (integral_add_compl hball_meas hint).symm.trans_le (by linarith [hpart1, hpart2])

private lemma integral_abs_pot_le_of_split {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V W f g : α → ℝ} {a b c : ℝ}
    (hV : Integrable (fun x ↦ V x * f x * g x) μ)
    (hVW : Integrable (fun x ↦ (V - W) x * f x * g x) μ)
    (hW : Integrable (fun x ↦ W x * f x * g x) μ)
    (h1 : (∫ x, |(V - W) x * f x * g x| ∂μ) ≤ a)
    (h2 : (∫ x, |W x * f x * g x| ∂μ) ≤ b) (hab : a + b ≤ c) :
    (∫ x, |V x * f x * g x| ∂μ) ≤ c := by
  have hsplit : (∫ x, |V x * f x * g x| ∂μ) ≤
      (∫ x, |(V - W) x * f x * g x| ∂μ) + ∫ x, |W x * f x * g x| ∂μ := by
    rw [← integral_add hVW.abs hW.abs]
    refine integral_mono hV.abs (hVW.abs.add hW.abs) fun x ↦ ?_
    have hsum : V x * f x * g x = (V - W) x * f x * g x + W x * f x * g x := by
      simp only [Pi.sub_apply]; ring
    rw [hsum]
    exact abs_add_le _ _
  linarith

private lemma pot_part1_alg {C₀ wnorm vnorm w2 M' ε : ℝ}
    (hC₀ : 0 ≤ C₀) (hM'_pos : 0 < M') (hε : 0 < ε) (hwnorm_nn : 0 ≤ wnorm)
    (hwnorm_lt : wnorm < ε / (2 * (C₀ + 1) * M'))
    (hv_nn : 0 ≤ vnorm) (hv_le : vnorm ≤ M') (hw2_nn : 0 ≤ w2) :
    C₀ * wnorm * vnorm * w2 ≤ (ε / 2) * w2 := by
  have h1 : C₀ * wnorm ≤ (C₀ + 1) * (ε / (2 * (C₀ + 1) * M')) :=
    mul_le_mul (by linarith) hwnorm_lt.le hwnorm_nn (by linarith)
  have h2 : C₀ * wnorm * vnorm ≤ (C₀ + 1) * (ε / (2 * (C₀ + 1) * M')) * M' :=
    mul_le_mul h1 hv_le hv_nn (by positivity)
  have h3 : (C₀ + 1) * (ε / (2 * (C₀ + 1) * M')) * M' = ε / 2 := by
    field_simp [(by linarith : C₀ + 1 ≠ 0), hM'_pos.ne']
  exact mul_le_mul_of_nonneg_right (h2.trans_eq h3) hw2_nn

private lemma le_of_dist_zero_lt {x r : ℝ} (hx : 0 ≤ x) (h : dist x 0 < r) : x ≤ r := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at h
  exact h.le

private lemma integral_abs_trunc_le {N : ℕ} {V f g : ℝ^[N] → ℝ} {k : ℕ} {b ε : ℝ}
    (hb : 0 ≤ b) (hε : 0 < ε)
    (hW_int : Integrable (fun x ↦
      ((ball (0 : ℝ^[N]) (k : ℝ)).indicator (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))) x *
        f x * g x) volume)
    (hcs1 : IntegrableOn (fun x ↦ |f x * g x|) (ball (0 : ℝ^[N]) (k : ℝ)) volume)
    (hcs2 : (∫ x in ball (0 : ℝ^[N]) (k : ℝ), |f x * g x|) ≤
      Real.sqrt (∫ x in ball (0 : ℝ^[N]) (k : ℝ), (f x) ^ 2) * b)
    (hball_le : (∫ x in ball (0 : ℝ^[N]) (k : ℝ), (f x) ^ 2) ≤
      (ε / (2 * ((k : ℝ) + 1))) ^ 2) :
    (∫ x, |((ball (0 : ℝ^[N]) (k : ℝ)).indicator
        (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))) x * f x * g x|) ≤ (ε / 2) * b := by
  let W : ℝ^[N] → ℝ := (ball (0 : ℝ^[N]) (k : ℝ)).indicator
    (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))
  let L : ℝ := (k : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hzero : ∫ x in (ball (0 : ℝ^[N]) (k : ℝ))ᶜ, |W x * f x * g x| = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    dsimp [W]
    rw [indicator_of_notMem hx, zero_mul, zero_mul, abs_zero]
  have hred : (∫ x, |W x * f x * g x|) = ∫ x in ball (0 : ℝ^[N]) (k : ℝ), |W x * f x * g x| := by
    rw [← integral_add_compl isOpen_ball.measurableSet hW_int.abs, hzero, add_zero]
  have hmono : (∫ x in ball (0 : ℝ^[N]) (k : ℝ), |W x * f x * g x|) ≤
      ∫ x in ball (0 : ℝ^[N]) (k : ℝ), L * |f x * g x| := by
    refine setIntegral_mono_on hW_int.abs.integrableOn (hcs1.const_mul L)
      isOpen_ball.measurableSet fun x hx ↦ ?_
    rw [mul_assoc, abs_mul]
    have hWx : |W x| ≤ L := by
      dsimp [W, L]
      rw [indicator_of_mem hx]
      linarith [abs_clamp_le (t := V x) (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_right hWx (abs_nonneg _)
  have hsqrt : Real.sqrt (∫ x in ball (0 : ℝ^[N]) (k : ℝ), (f x) ^ 2) ≤ ε / (2 * L) :=
    (Real.sqrt_le_sqrt hball_le).trans_eq (Real.sqrt_sq (by positivity))
  calc (∫ x, |W x * f x * g x|)
      = ∫ x in ball (0 : ℝ^[N]) (k : ℝ), |W x * f x * g x| := hred
    _ ≤ L * ∫ x in ball (0 : ℝ^[N]) (k : ℝ), |f x * g x| := by
        rwa [integral_const_mul] at hmono
    _ ≤ L * (Real.sqrt (∫ x in ball (0 : ℝ^[N]) (k : ℝ), (f x) ^ 2) * b) :=
        mul_le_mul_of_nonneg_left hcs2 hL.le
    _ ≤ L * ((ε / (2 * L)) * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hb) hL.le
    _ = (ε / 2) * b := by field_simp [hL.ne']

private lemma exists_potential_weak_null_eps_lt_top {N : ℕ} {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) (hqtop : q ≠ ∞) {v : ℕ → H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)))
    {M' C₀ : ℝ} (hM'_pos : 0 < M') (hM' : ∀ n, ‖v n‖ ≤ M') (hC₀ : 0 ≤ C₀)
    (hmem_bd : ∀ (W : ℝ^[N] → ℝ), MemLp W q volume → ∀ u w : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ W x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |W x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
        C₀ * (eLpNorm W q volume).toReal * ‖u‖ * ‖w‖)
    (hVint : ∀ u w : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : H₀¹(⊤Ω[N]),
      (∫ x, |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤ ε * ‖w‖ := by
  let δ₁ : ℝ := ε / (2 * (C₀ + 1) * M')
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have htr := exists_trunc_eLpNorm_lt hV.one_le hqtop hV.memLp hδ₁
  let k : ℕ := htr.choose
  have hmem_diff := htr.choose_spec.1
  have hnorm_lt := htr.choose_spec.2
  let W : ℝ^[N] → ℝ := (ball (0 : ℝ^[N]) (k : ℝ)).indicator
    (fun y ↦ max (-(k : ℝ)) (min (k : ℝ) (V y)))
  have hW_mem : MemLp W q volume := by
    have heq : W = V - (V - W) := by funext x; simp
    rw [heq]; exact hV.memLp.sub hmem_diff
  have hloc0 := tendsto_setIntegral_sq_zero_of_weak_zero hw (k : ℝ)
  have hN_ex := Metric.tendsto_atTop.mp hloc0 ((ε / (2 * ((k : ℝ) + 1))) ^ 2) (by positivity)
  refine eventually_atTop.mpr ⟨hN_ex.choose, fun n hn w ↦ ?_⟩
  have hball_le : (∫ x in ball (0 : ℝ^[N]) (k : ℝ), (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2) ≤
      (ε / (2 * ((k : ℝ) + 1))) ^ 2 :=
    le_of_dist_zero_lt (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      (hN_ex.choose_spec n hn)
  have hdiff := hmem_bd (V - W) hmem_diff (v n) w
  have hW_int := (hmem_bd W hW_mem (v n) w).1
  have hcs := setIntegral_abs_mul_le_sqrt_mul_norm (v n) w (k : ℝ)
  have hpart1 : (∫ x, |(V - W) x * W1p.value (v n : H¹(⊤Ω[N])) x *
      W1p.value (w : H¹(⊤Ω[N])) x|) ≤ (ε / 2) * ‖w‖ :=
    hdiff.2.trans (pot_part1_alg hC₀ hM'_pos hε ENNReal.toReal_nonneg hnorm_lt
      (norm_nonneg (v n)) (hM' n) (norm_nonneg w))
  have hpart2 : (∫ x, |W x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤
      (ε / 2) * ‖w‖ :=
    integral_abs_trunc_le (norm_nonneg w) hε hW_int hcs.1 hcs.2 hball_le
  exact integral_abs_pot_le_of_split (hVint (v n) w) hdiff.1 hW_int hpart1 hpart2
    (by linarith)

private lemma integral_abs_mul3_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V f g : α → ℝ} (hae : ∀ᵐ x ∂μ, g x = 0) :
    (∫ x, |V x * f x * g x| ∂μ) = 0 :=
  integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
    dsimp only; rw [hx, mul_zero, abs_zero, Pi.zero_apply])

private lemma integral_abs_mul3_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V f g h : α → ℝ} {t : ℝ} (ht : 0 < t) (hae : ∀ᵐ x ∂μ, h x = t * g x) :
    (∫ x, |V x * f x * h x| ∂μ) = t * ∫ x, |V x * f x * g x| ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, show V x * f x * (t * g x) = t * (V x * f x * g x) by ring, abs_mul, abs_of_pos ht]

private lemma value_zero_ae_univ {N : ℕ} :
    ∀ᵐ x ∂volume, W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x = 0 := by
  have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h0
  refine h0.mono fun x hx ↦ ?_
  rw [Submodule.coe_zero, W1p.value_zero, hx, Pi.zero_apply]

private lemma value_smul_ae_univ {N : ℕ} (t : ℝ) (w : H₀¹(⊤Ω[N])) :
    ∀ᵐ x ∂volume, W1p.value ((t • w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x =
      t * W1p.value (w : H¹(⊤Ω[N])) x := by
  have hs := W1p.value_smul_ae t (w : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs
  refine hs.mono fun x hx ↦ ?_
  exact (congrFun (congrArg (fun u : H¹(⊤Ω[N]) ↦ (W1p.value u : ℝ^[N] → ℝ))
    (Submodule.coe_smul t w)) x).trans (hx.trans (smul_eq_mul t _))

/-- Admissible potential weak-to-dual compactness: if `v_n ⇀ 0` in `H¹(ℝ^N)`, then
`sup_{‖w‖ ≤ 1} ∫ |V v_n w| → 0`. -/
theorem exists_potential_weak_null_dual_bound {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) {v : ℕ → H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0))) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ (n : ℕ) (w : H₀¹(⊤Ω[N])),
      (∫ x, |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤ δ n * ‖w‖ := by
  have hV' := isAdmissiblePotential_iff.mp hV
  have hmem := exists_mul_bound_of_memLp_potential hN hV'.1 hV'.2.1
  have hVex := exists_potential_mul_bound hN hV
  have hMex := exists_norm_le_of_tendsto_toWeakSpace (H := H₀¹(⊤Ω[N])) hw
  let M' : ℝ := hMex.choose
  have hM'_pos : 0 < M' := hMex.choose_spec.1
  have hM' : ∀ n, ‖v n‖ ≤ M' := hMex.choose_spec.2
  have heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : H₀¹(⊤Ω[N]),
      (∫ x, |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|) ≤ ε * ‖w‖ := by
    intro ε hε
    by_cases hqtop : q = ∞
    · exact exists_potential_weak_null_eps_top hV hqtop hw hM'_pos hM'
        (fun u w ↦ (hVex.choose_spec.2 u w).1) hε
    · exact exists_potential_weak_null_eps_lt_top hV hqtop hw hM'_pos hM'
        hmem.choose_spec.1 hmem.choose_spec.2 (fun u w ↦ (hVex.choose_spec.2 u w).1) hε
  exact exists_delta_of_eventually_dual_le
    (H := H₀¹(⊤Ω[N]))
    (fun n w ↦ ∫ x, |V x * W1p.value (v n : H¹(⊤Ω[N])) x * W1p.value (w : H¹(⊤Ω[N])) x|)
    (K := hVex.choose * M') (mul_nonneg hVex.choose_spec.1 hM'_pos.le)
    (fun _ ↦ integral_abs_mul3_zero value_zero_ae_univ)
    (fun n w ↦ (hVex.choose_spec.2 (v n) w).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM' n) hVex.choose_spec.1)
        (norm_nonneg w)))
    (fun _ w _ ht ↦ integral_abs_mul3_smul ht (value_smul_ae_univ _ w))
    heps

end PotentialCompactness

end SemilinearEllipticSplitting.PotentialCompactness
