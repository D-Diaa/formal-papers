module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHilbert

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuity of the Discrete Hilbert Transform on $H^p(\mathbb{Z})$

This module specializes the discrete Calderón–Zygmund continuity theory on $H^p(\mathbb{Z}^N)$ to
the one-dimensional discrete Hilbert transform `DiscreteHilbert.hilbertTransform`. It verifies that
`discreteHilbertKernel` is a one-dimensional discrete Calderón–Zygmund kernel with smoothness
exponent `γ = 1` and constant `C = 1`, verifies the $T^* 1 = 0$ dipole cancellation by exact
telescoping, and deduces boundedness of the real discrete Hilbert transform from
`MemDiscreteAtomicHardy p q 0` (`2 ≤ q`, `1 / 2 < p ≤ 1`) to
`MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0`.

## Main definitions

* `PaperLib.DiscreteHardy.discreteHilbertKernel`: the 1D discrete Hilbert kernel
  `K(m, k) = (π (m - k))⁻¹` for `m ≠ k` (`0` on the diagonal).

## Main results

* `PaperLib.DiscreteHardy.isDiscreteCalderonZygmundKernel_discreteHilbert`: verification that
  `discreteHilbertKernel` is a discrete Calderón–Zygmund kernel with `γ = 1` and `C = 1`.
* `PaperLib.DiscreteHardy.discreteHilbert_memDiscreteAtomicHardy`: continuity of the real
  discrete Hilbert transform on $H^p(\mathbb{Z})$ for `1 / 2 < p ≤ 1`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Mathematica **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on $\mathbb{Z}^N$*, Proceedings of the Royal Society of
  Edinburgh Section A **132** (2002), 25–43.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bulletin of
  the American Mathematical Society **83** (1977), 569–645.
-/

open MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace PaperLib.DiscreteHardy

public section

private lemma real_abs_int_eq_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma ellInfDist_fin1 (k m : Fin 1 → ℤ) :
    (ellInfDist k m : ℝ) = |(k 0 : ℝ) - (m 0 : ℝ)| := by
  rw [ellInfDist_fin1_eq_natAbs, ← Int.cast_sub, real_abs_int_eq_natAbs]

/-- The 1D discrete Hilbert kernel `K(m, k) = (π (m - k))⁻¹` for `m ≠ k` (`0` on the diagonal). -/
noncomputable def discreteHilbertKernel (m k : Fin 1 → ℤ) : ℝ :=
  if m = k then 0 else (Real.pi * ((m 0 : ℝ) - (k 0 : ℝ)))⁻¹

/-- `discreteHilbertKernel` is a 1D discrete Calderón–Zygmund kernel with smoothness order `γ = 1`
and kernel constant `C = 1`. -/
theorem isDiscreteCalderonZygmundKernel_discreteHilbert :
    IsDiscreteCalderonZygmundKernel discreteHilbertKernel 1 1 := by
  refine ⟨one_pos, one_pos, le_rfl, zero_le_one, ?_, ?_⟩
  · intro m k hmk
    have hdist_eq : (ellInfDist m k : ℝ) = |(m 0 : ℝ) - (k 0 : ℝ)| := ellInfDist_fin1 m k
    rw [discreteHilbertKernel, ite_eq_right hmk, abs_inv, abs_mul,
      abs_of_pos Real.pi_pos, pow_one, hdist_eq, one_div]
    have hmk0 : (m 0 : ℝ) - (k 0 : ℝ) ≠ 0 := by
      intro h
      apply hmk
      ext i; fin_cases i
      exact Int.cast_injective (sub_eq_zero.1 h)
    have hpos : 0 < |(m 0 : ℝ) - (k 0 : ℝ)| := abs_pos.2 hmk0
    rw [inv_le_inv₀ (mul_pos Real.pi_pos hpos) hpos]
    exact le_mul_of_one_le_left hpos.le (by linarith [Real.two_le_pi])
  · intro m k k₀ hm_pos h2k
    have hdist : ∀ x y : Fin 1 → ℤ, (ellInfDist x y : ℝ) = |(x 0 : ℝ) - (y 0 : ℝ)| :=
      ellInfDist_fin1
    have h2k_nat : 2 * (k 0 - k₀ 0).natAbs ≤ (m 0 - k₀ 0).natAbs := by
      simpa [ellInfDist_fin1_eq_natAbs] using h2k
    have hm_pos_nat : 0 < (m 0 - k₀ 0).natAbs := by
      simpa [ellInfDist_fin1_eq_natAbs] using hm_pos
    have hmk₀ : m ≠ k₀ := fun h => by subst h; simp at hm_pos_nat
    have hmk : m ≠ k := fun h => by
      subst h
      have h1 : (m 0 - k₀ 0).natAbs = (k₀ 0 - m 0).natAbs := by
        rw [← Int.natAbs_neg, neg_sub]
      omega
    have hmk₀_r : (m 0 : ℝ) - (k₀ 0 : ℝ) ≠ 0 := fun h => hmk₀ (by
      ext i; fin_cases i; exact Int.cast_injective (sub_eq_zero.1 h))
    have hmk_r : (m 0 : ℝ) - (k 0 : ℝ) ≠ 0 := fun h => hmk (by
      ext i; fin_cases i; exact Int.cast_injective (sub_eq_zero.1 h))
    rw [discreteHilbertKernel, discreteHilbertKernel, ite_eq_right hmk, ite_eq_right hmk₀]
    have hdiff : (Real.pi * ((m 0 : ℝ) - (k 0 : ℝ)))⁻¹ -
        (Real.pi * ((m 0 : ℝ) - (k₀ 0 : ℝ)))⁻¹ =
        ((k 0 : ℝ) - (k₀ 0 : ℝ)) /
          (Real.pi * ((m 0 : ℝ) - (k 0 : ℝ)) * ((m 0 : ℝ) - (k₀ 0 : ℝ))) := by
      field_simp [Real.pi_pos.ne', hmk_r, hmk₀_r]; ring
    rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have hlow : |(m 0 : ℝ) - (k₀ 0 : ℝ)| / 2 ≤ |(m 0 : ℝ) - (k 0 : ℝ)| := by
      have h2r : 2 * |(k 0 : ℝ) - (k₀ 0 : ℝ)| ≤ |(m 0 : ℝ) - (k₀ 0 : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_sub, real_abs_int_eq_natAbs, real_abs_int_eq_natAbs]
        exact_mod_cast h2k_nat
      have htr : |(m 0 : ℝ) - (k₀ 0 : ℝ)| ≤ |(m 0 : ℝ) - (k 0 : ℝ)| + |(k 0 : ℝ) - (k₀ 0 : ℝ)| :=
        abs_sub_le _ _ _
      linarith
    have hm₀_pos : 0 < |(m 0 : ℝ) - (k₀ 0 : ℝ)| := abs_pos.2 hmk₀_r
    have hm_r_pos : 0 < |(m 0 : ℝ) - (k 0 : ℝ)| := abs_pos.2 hmk_r
    rw [hdist k k₀, hdist m k₀, Real.rpow_one, one_mul,
      show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    calc |(k 0 : ℝ) - (k₀ 0 : ℝ)| /
          (Real.pi * |(m 0 : ℝ) - (k 0 : ℝ)| * |(m 0 : ℝ) - (k₀ 0 : ℝ)|)
        ≤ |(k 0 : ℝ) - (k₀ 0 : ℝ)| /
            (Real.pi * (|(m 0 : ℝ) - (k₀ 0 : ℝ)| / 2) * |(m 0 : ℝ) - (k₀ 0 : ℝ)|) := by
          gcongr
      _ = (2 / Real.pi) * (|(k 0 : ℝ) - (k₀ 0 : ℝ)| / |(m 0 : ℝ) - (k₀ 0 : ℝ)| ^ 2) := by
          field_simp [Real.pi_pos.ne', hm₀_pos.ne']
      _ ≤ 1 * (|(k 0 : ℝ) - (k₀ 0 : ℝ)| / |(m 0 : ℝ) - (k₀ 0 : ℝ)| ^ 2) := by
          gcongr
          rw [div_le_one Real.pi_pos]
          exact Real.two_le_pi
      _ = |(k 0 : ℝ) - (k₀ 0 : ℝ)| / |(m 0 : ℝ) - (k₀ 0 : ℝ)| ^ 2 := one_mul _

private noncomputable def embedReal1DToComplex :
    lp (fun _ : Fin 1 → ℤ => ℝ) 2 →L[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => (u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ), by
        change Memℓp (fun n : ℤ => (u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hs : Summable fun k : Fin 1 → ℤ => ‖u k‖ ^ (2 : ℝ≥0∞).toReal :=
          (lp.memℓp u).summable (by norm_num)
        have heq : (fun n : ℤ =>
            ‖(u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
            fun n => ‖u ((Equiv.funUnique (Fin 1) ℤ).symm n)‖ ^ (2 : ℝ≥0∞).toReal := by
          ext n; simp [Complex.norm_real]
        rw [heq]
        exact hs.comp_injective (Equiv.funUnique (Fin 1) ℤ).symm.injective⟩
      map_add' := fun u v => by
        ext n
        change ((u + v : lp (fun _ : Fin 1 → ℤ => ℝ) 2)
          ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ) =
          (u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ) +
          (v ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ)
        rw [lp.coeFn_add, Pi.add_apply, Complex.ofReal_add]
      map_smul' := fun c u => by
        ext n
        change ((c • u : lp (fun _ : Fin 1 → ℤ => ℝ) 2)
          ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ) =
          c • (u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℂ)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul] }
    1 fun u => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      congr 1
      have heq : (fun n : ℤ =>
          ‖((u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
          fun n => ‖u ((Equiv.funUnique (Fin 1) ℤ).symm n)‖ ^ (2 : ℝ≥0∞).toReal := by
        ext n; simp [Complex.norm_real]
      change ∑' n : ℤ,
          ‖((u ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑' k : Fin 1 → ℤ, ‖u k‖ ^ (2 : ℝ≥0∞).toReal
      rw [heq]
      exact (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq
        (fun k => ‖u k‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def projectComplexToReal1D :
    lp (fun _ : ℤ => ℂ) 2 →L[ℝ] lp (fun _ : Fin 1 → ℤ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun m => (v (m 0)).re, by
        change Memℓp (fun m : Fin 1 → ℤ => (v (m 0)).re) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hs : Summable fun n : ℤ => ‖v n‖ ^ (2 : ℝ≥0∞).toReal :=
          (lp.memℓp v).summable (by norm_num)
        have hcomp : Summable fun m : Fin 1 → ℤ => ‖v (m 0)‖ ^ (2 : ℝ≥0∞).toReal :=
          hs.comp_injective (Equiv.funUnique (Fin 1) ℤ).injective
        refine hcomp.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2⟩
      map_add' := fun u v => by
        ext m
        change ((u + v : lp (fun _ : ℤ => ℂ) 2) (m 0)).re = (u (m 0)).re + (v (m 0)).re
        rw [lp.coeFn_add, Pi.add_apply, Complex.add_re]
      map_smul' := fun c u => by
        ext m
        change ((c • u : lp (fun _ : ℤ => ℂ) 2) (m 0)).re = c • (u (m 0)).re
        rw [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul] }
    1 fun v => by
      rw [one_mul]
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hcomp : Summable fun m : Fin 1 → ℤ => ‖v (m 0)‖ ^ (2 : ℝ≥0∞).toReal :=
        ((lp.memℓp v).summable (by norm_num)).comp_injective (Equiv.funUnique (Fin 1) ℤ).injective
      have hsumm : Summable fun m : Fin 1 → ℤ => ‖(v (m 0)).re‖ ^ (2 : ℝ≥0∞).toReal :=
        hcomp.of_nonneg_of_le (fun _ => by positivity) fun m => by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hle : ∑' m : Fin 1 → ℤ, ‖(v (m 0)).re‖ ^ (2 : ℝ≥0∞).toReal ≤
          ∑' m : Fin 1 → ℤ, ‖v (m 0)‖ ^ (2 : ℝ≥0∞).toReal :=
        hsumm.tsum_le_tsum (fun m => by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) hcomp
      exact hle.trans_eq ((Equiv.funUnique (Fin 1) ℤ).tsum_eq
        (fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal))

private noncomputable def discreteHilbertRealCLM :
    lp (fun _ : Fin 1 → ℤ => ℝ) 2 →L[ℝ] lp (fun _ : Fin 1 → ℤ => ℝ) 2 :=
  projectComplexToReal1D.comp
    ((DiscreteHilbert.hilbertTransform.restrictScalars ℝ).comp embedReal1DToComplex)

private lemma discreteHilbertRealCLM_single (k m : Fin 1 → ℤ) :
    discreteHilbertRealCLM (lp.single 2 k (1 : ℝ)) m = discreteHilbertKernel m k := by
  have hemb : embedReal1DToComplex (lp.single 2 k (1 : ℝ)) =
      lp.single (E := fun _ : ℤ => ℂ) 2 (k 0) (1 : ℂ) := by
    ext n
    change ((lp.single (E := fun _ : Fin 1 → ℤ => ℝ) 2 k (1 : ℝ)
        ((Equiv.funUnique (Fin 1) ℤ).symm n) : ℝ) : ℂ) =
      lp.single (E := fun _ : ℤ => ℂ) 2 (k 0) (1 : ℂ) n
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by rw [← h1]; rfl) h2
    · exact absurd (by ext i; fin_cases i; exact h2) h1
    · simp
  change (DiscreteHilbert.hilbertTransform
      (embedReal1DToComplex (lp.single 2 k (1 : ℝ))) (m 0)).re =
    discreteHilbertKernel m k
  rw [hemb, DiscreteHilbert.hilbertTransform_single, discreteHilbertKernel]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hm0 : m 0 ≠ k 0 := fun h => hmk (by ext i; fin_cases i; exact h)
    simp only [hm0, hmk, ↓reduceIte, one_div]
    rw [← Complex.ofReal_intCast (m 0), ← Complex.ofReal_intCast (k 0),
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma tsum_hilbert_dipole (d : ℤ) (hd : d ≠ 0) :
    ∑' n : ℤ, ((if n = 0 then (0 : ℝ) else (Real.pi * (n : ℝ))⁻¹) -
      (if n - d = 0 then (0 : ℝ) else (Real.pi * ((n - d : ℤ) : ℝ))⁻¹)) = 0 := by
  let g : ℤ → ℝ := fun n => if n = 0 then 0 else (Real.pi * (n : ℝ))⁻¹
  let D : ℕ := d.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.2 hd
  have hd_cases : d = (D : ℤ) ∨ d = -(D : ℤ) := Int.natAbs_eq d
  have hsumm : Summable fun n : ℤ => g n - g (n - d) := by
    have h2 : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (2 : ℝ)) :=
      (Real.summable_one_div_nat_rpow (p := 2)).2 one_lt_two
    let S_ex : Finset ℤ := Finset.Icc (-(2 * (D : ℤ))) (2 * (D : ℤ))
    have h0_mem : (0 : ℤ) ∈ S_ex := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    let C_ex : ℝ := S_ex.sup' ⟨0, h0_mem⟩ (fun n => |g n - g (n - d)|)
    have hdiff_le : ∀ n : ℤ, 2 * D + 1 ≤ n.natAbs →
        |g n - g (n - d)| ≤ (2 * (D : ℝ) / Real.pi) * (1 / (n.natAbs : ℝ) ^ (2 : ℝ)) := by
      intro n hn
      have hn0 : n ≠ 0 := fun h0 => by subst h0; simp at hn
      have hnd0 : n - d ≠ 0 := fun h0 => by
        have hnd : n = d := sub_eq_zero.1 h0
        subst hnd; dsimp [D] at hn; omega
      have hgn : g n = (Real.pi * (n : ℝ))⁻¹ := ite_eq_right hn0
      have hgnd : g (n - d) = (Real.pi * ((n : ℝ) - (d : ℝ)))⁻¹ := by
        dsimp [g]; rw [ite_eq_right hnd0, Int.cast_sub]
      rw [hgn, hgnd]
      have h1 : (Real.pi * (n : ℝ))⁻¹ - (Real.pi * ((n : ℝ) - (d : ℝ)))⁻¹ =
          -(d : ℝ) / (Real.pi * (n : ℝ) * ((n : ℝ) - (d : ℝ))) := by
        have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn0
        have hnd_r : (n : ℝ) - (d : ℝ) ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne (sub_ne_zero.1 hnd0))
        field_simp [Real.pi_pos.ne', hn_r, hnd_r]; ring
      rw [h1, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      have hlow : (n.natAbs : ℝ) / 2 ≤ |(n : ℝ) - (d : ℝ)| := by
        have hle : 2 * (D : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast (by omega : 2 * D ≤ n.natAbs)
        have htr : |(n : ℝ)| - |(d : ℝ)| ≤ |(n : ℝ) - (d : ℝ)| :=
          abs_sub_abs_le_abs_sub (n : ℝ) (d : ℝ)
        rw [real_abs_int_eq_natAbs, real_abs_int_eq_natAbs] at htr
        change (n.natAbs : ℝ) - (D : ℝ) ≤ |(n : ℝ) - (d : ℝ)| at htr
        linarith
      have hn_pos : (0 : ℝ) < n.natAbs := by exact_mod_cast (by omega : 0 < n.natAbs)
      rw [real_abs_int_eq_natAbs, real_abs_int_eq_natAbs]
      change (D : ℝ) / (Real.pi * (n.natAbs : ℝ) * |(n : ℝ) - (d : ℝ)|) ≤ _
      calc (D : ℝ) / (Real.pi * (n.natAbs : ℝ) * |(n : ℝ) - (d : ℝ)|)
          ≤ (D : ℝ) / (Real.pi * (n.natAbs : ℝ) * ((n.natAbs : ℝ) / 2)) := by gcongr
        _ = (2 * (D : ℝ) / Real.pi) * (1 / (n.natAbs : ℝ) ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; field_simp [Real.pi_pos.ne', hn_pos.ne']
    have hsumm_tail : Summable fun n : ℤ =>
        (2 * (D : ℝ) / Real.pi) * (1 / (n.natAbs : ℝ) ^ (2 : ℝ)) := by
      have hz : Summable fun n : ℤ => (1 : ℝ) / (n.natAbs : ℝ) ^ (2 : ℝ) :=
        summable_int_iff_summable_nat_and_neg.2 ⟨h2, by simp⟩
      exact hz.mul_left _
    have hsumm_ex : Summable fun n : ℤ => if n ∈ S_ex then C_ex else 0 :=
      summable_of_ne_finset_zero (s := S_ex) fun _ hn => ite_eq_right hn
    refine Summable.of_norm_bounded (hsumm_ex.add hsumm_tail) fun n => ?_
    rw [Real.norm_eq_abs]
    by_cases hn : n ∈ S_ex
    · have hle_C : |g n - g (n - d)| ≤ C_ex := Finset.le_sup' (fun m => |g m - g (m - d)|) hn
      have htail_nn : 0 ≤ (2 * (D : ℝ) / Real.pi) * (1 / (n.natAbs : ℝ) ^ (2 : ℝ)) := by
        positivity
      rw [ite_eq_left hn]
      linarith
    · have hn_ge : 2 * D + 1 ≤ n.natAbs := by
        simp only [S_ex, Finset.mem_Icc, not_and, not_le] at hn
        rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega
      rw [ite_eq_right hn, zero_add]
      exact hdiff_le n hn_ge
  have htend_sum : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (g n - g (n - d))) Filter.atTop (𝓝 (∑' n : ℤ, (g n - g (n - d)))) := by
    have hs := hsumm.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hs
    refine hs.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro s
    by_cases hs0 : s.Nonempty
    · let M : ℕ := s.sup (fun n => n.natAbs)
      refine ⟨M, fun k hk n hn => ?_⟩
      have hle : n.natAbs ≤ M := Finset.le_sup hn
      rw [Finset.mem_Icc]
      rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega
    · refine ⟨0, fun k _ n hn => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hs0] at hn
      exact absurd hn (Finset.notMem_empty n)
  have htend_tel : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (g n - g (n - d))) Filter.atTop (𝓝 0) := by
    have htel_eq : ∀ M : ℕ, M ≥ D →
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (g n - g (n - d)) =
          if 0 ≤ d then
            (∑ n ∈ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ), g n) -
              (∑ n ∈ Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1), g n)
          else
            (∑ n ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1), g n) -
              (∑ n ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d), g n) := by
      intro M hM
      rw [Finset.sum_sub_distrib]
      have hshift : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g (n - d) =
          ∑ n ∈ Finset.Icc (-(M : ℤ) - d) ((M : ℤ) - d), g n := by
        refine Finset.sum_bij (fun n _ => n - d) (fun n hn => ?_) (fun a _ b _ h => by omega)
          (fun b hb => ⟨b + d, ?_, by ring⟩) (fun _ _ => rfl)
        · rw [Finset.mem_Icc] at hn ⊢; omega
        · rw [Finset.mem_Icc] at hb ⊢; omega
      rw [hshift]
      split_ifs with hd_pos
      · have h1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
            Finset.Icc (-(M : ℤ)) ((M : ℤ) - d) ∪ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have h2 : Finset.Icc (-(M : ℤ) - d) ((M : ℤ) - d) =
            Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1) ∪ Finset.Icc (-(M : ℤ)) ((M : ℤ) - d) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc (-(M : ℤ)) ((M : ℤ) - d))
            (Finset.Icc ((M : ℤ) - d + 1) (M : ℤ)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1))
            (Finset.Icc (-(M : ℤ)) ((M : ℤ) - d)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
        ring
      · have h1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
            Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1) ∪ Finset.Icc (-(M : ℤ) - d) (M : ℤ) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have h2 : Finset.Icc (-(M : ℤ) - d) ((M : ℤ) - d) =
            Finset.Icc (-(M : ℤ) - d) (M : ℤ) ∪ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1))
            (Finset.Icc (-(M : ℤ) - d) (M : ℤ)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Icc (-(M : ℤ) - d) (M : ℤ))
            (Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
        ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (D : ℝ) + 1) / (Real.pi * ε))
    refine ⟨D + K + 1, fun M hM => ?_⟩
    rw [htel_eq M (by omega), Real.dist_eq, sub_zero]
    have hMD_pos : (0 : ℝ) < (M : ℝ) - D := by
      have : (D : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : D < M)
      linarith
    have hterm_bound : ∀ n : ℤ, (M : ℤ) - (D : ℤ) ≤ n ∨ n ≤ -((M : ℤ) - (D : ℤ)) →
        |g n| ≤ (Real.pi * ((M : ℝ) - D))⁻¹ := by
      intro n hn
      have hn0 : n ≠ 0 := by rcases hn with h | h <;> omega
      rw [show g n = (Real.pi * (n : ℝ))⁻¹ from ite_eq_right hn0,
        abs_inv, abs_mul, abs_of_pos Real.pi_pos, real_abs_int_eq_natAbs]
      have hn_pos : (0 : ℝ) < n.natAbs := by exact_mod_cast (by omega : 0 < n.natAbs)
      rw [inv_le_inv₀ (mul_pos Real.pi_pos hn_pos) (mul_pos Real.pi_pos hMD_pos)]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have hMD_le_nat : M - D ≤ n.natAbs := by
        rcases Int.natAbs_eq n with hn_eq | hn_eq <;> rcases hn with h | h <;> omega
      have hMD_r : ((M - D : ℕ) : ℝ) ≤ n.natAbs := by exact_mod_cast hMD_le_nat
      rwa [Nat.cast_sub (by omega : D ≤ M)] at hMD_r
    have h_small : (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ < ε / 2 := by
      have h1 : (2 * (D : ℝ) + 1) / (Real.pi * ε) < K := hK
      have h2 : (D : ℝ) * 2 / (Real.pi * ε) ≤ (2 * (D : ℝ) + 1) / (Real.pi * ε) := by
        gcongr; linarith
      have h3 : (D : ℝ) * 2 / (Real.pi * ε) < (M : ℝ) - D := by
        have : (K : ℝ) < (M : ℝ) - D := by
          have : (K : ℝ) < ((M - D : ℕ) : ℝ) := by exact_mod_cast (by omega : K < M - D)
          rwa [Nat.cast_sub (by omega : D ≤ M)] at this
        linarith
      rw [div_lt_iff₀ (mul_pos Real.pi_pos hε)] at h3
      calc (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹
          = (D : ℝ) / (Real.pi * ((M : ℝ) - D)) := by rw [div_eq_mul_inv]
        _ < ε / 2 := by
            rw [div_lt_div_iff₀ (mul_pos Real.pi_pos hMD_pos) two_pos]
            linarith
    split_ifs with hd_pos
    · have hd_eq : d = (D : ℤ) := by omega
      have hcard1 : (Finset.Icc ((M : ℤ) - d + 1) (M : ℤ)).card ≤ D := by
        rw [Int.card_Icc]; omega
      have hcard2 : (Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1)).card ≤ D := by
        rw [Int.card_Icc]; omega
      have hs1 : |∑ n ∈ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ), g n| ≤
          (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by
        calc |∑ n ∈ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ), g n|
            ≤ ∑ n ∈ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ), |g n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc ((M : ℤ) - d + 1) (M : ℤ), (Real.pi * ((M : ℝ) - D))⁻¹ :=
              Finset.sum_le_sum fun n hn => hterm_bound n (Or.inl (by
                rw [Finset.mem_Icc] at hn; omega))
          _ = ((Finset.Icc ((M : ℤ) - d + 1) (M : ℤ)).card : ℝ) *
                (Real.pi * ((M : ℝ) - D))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by gcongr
      have hs2 : |∑ n ∈ Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1), g n| ≤
          (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by
        calc |∑ n ∈ Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1), g n|
            ≤ ∑ n ∈ Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1), |g n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1), (Real.pi * ((M : ℝ) - D))⁻¹ :=
              Finset.sum_le_sum fun n hn => hterm_bound n (Or.inr (by
                rw [Finset.mem_Icc] at hn; omega))
          _ = ((Finset.Icc (-(M : ℤ) - d) (-(M : ℤ) - 1)).card : ℝ) *
                (Real.pi * ((M : ℝ) - D))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by gcongr
      exact (abs_sub _ _).trans_lt (by linarith)
    · have hd_eq : d = -(D : ℤ) := by omega
      have hcard1 : (Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1)).card ≤ D := by
        rw [Int.card_Icc]; omega
      have hcard2 : (Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d)).card ≤ D := by
        rw [Int.card_Icc]; omega
      have hs1 : |∑ n ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1), g n| ≤
          (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by
        calc |∑ n ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1), g n|
            ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1), |g n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1), (Real.pi * ((M : ℝ) - D))⁻¹ :=
              Finset.sum_le_sum fun n hn => hterm_bound n (Or.inr (by
                rw [Finset.mem_Icc] at hn; omega))
          _ = ((Finset.Icc (-(M : ℤ)) (-(M : ℤ) - d - 1)).card : ℝ) *
                (Real.pi * ((M : ℝ) - D))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by gcongr
      have hs2 : |∑ n ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d), g n| ≤
          (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by
        calc |∑ n ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d), g n|
            ≤ ∑ n ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d), |g n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d), (Real.pi * ((M : ℝ) - D))⁻¹ :=
              Finset.sum_le_sum fun n hn => hterm_bound n (Or.inl (by
                rw [Finset.mem_Icc] at hn; omega))
          _ = ((Finset.Icc ((M : ℤ) + 1) ((M : ℤ) - d)).card : ℝ) *
                (Real.pi * ((M : ℝ) - D))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (Real.pi * ((M : ℝ) - D))⁻¹ := by gcongr
      exact (abs_sub _ _).trans_lt (by linarith)
  exact tendsto_nhds_unique htend_sum htend_tel

private noncomputable def discreteHilbertCZOperator :
    DiscreteCZOperator 1 discreteHilbertKernel 1 1 where
  toCLM := discreteHilbertRealCLM
  isCZ :=
    { kernel_valid := isDiscreteCalderonZygmundKernel_discreteHilbert
      kernel_repr := fun m k _ => discreteHilbertRealCLM_single k m
      cancel_zero := fun k₁ k₂ => by
        by_cases h12 : k₁ 0 = k₂ 0
        · have hk : k₁ = k₂ := by ext i; fin_cases i; exact h12
          simp [hk]
        · have hd : k₂ 0 - k₁ 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
          let e : (Fin 1 → ℤ) ≃ ℤ :=
            (Equiv.funUnique (Fin 1) ℤ).trans (Equiv.subRight (k₁ 0))
          have h_eq : ∀ m : Fin 1 → ℤ,
              (discreteHilbertRealCLM (lp.single 2 k₁ (1 : ℝ) - lp.single 2 k₂ (1 : ℝ)) :
                (Fin 1 → ℤ) → ℝ) m =
              (if e m = 0 then (0 : ℝ) else (Real.pi * (e m : ℝ))⁻¹) -
                (if e m - (k₂ 0 - k₁ 0) = 0 then (0 : ℝ) else
                  (Real.pi * ((e m - (k₂ 0 - k₁ 0) : ℤ) : ℝ))⁻¹) := by
            intro m
            rw [map_sub, lp.coeFn_sub, Pi.sub_apply, discreteHilbertRealCLM_single,
              discreteHilbertRealCLM_single, discreteHilbertKernel, discreteHilbertKernel]
            have he_val : e m = m 0 - k₁ 0 := rfl
            have heq1 : m = k₁ ↔ e m = 0 := by
              rw [he_val]
              constructor
              · intro h; subst h; simp
              · intro h; ext i; fin_cases i; exact sub_eq_zero.1 h
            have heq2 : m = k₂ ↔ e m - (k₂ 0 - k₁ 0) = 0 := by
              rw [he_val]
              constructor
              · intro h; subst h; ring
              · intro h; ext i; fin_cases i; dsimp; omega
            simp only [heq1, heq2, he_val, Int.cast_sub, sub_sub_sub_cancel_right]
          simp_rw [h_eq]
          rw [e.tsum_eq (fun n : ℤ =>
            (if n = 0 then (0 : ℝ) else (Real.pi * (n : ℝ))⁻¹) -
              (if n - (k₂ 0 - k₁ 0) = 0 then (0 : ℝ) else
                (Real.pi * ((n - (k₂ 0 - k₁ 0) : ℤ) : ℝ))⁻¹))]
          exact tsum_hilbert_dipole (k₂ 0 - k₁ 0) hd }

/-- Continuity of the 1D discrete Hilbert transform on `H^p(ℤ)` for `1 / 2 < p ≤ 1` and
`2 ≤ q`: for every `f ∈ MemDiscreteAtomicHardy p q 0`, the real part of
`DiscreteHilbert.hilbertTransform` lies in `MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0` with
uniform `eDiscreteHardyPNorm` bound. -/
theorem discreteHilbert_memDiscreteAtomicHardy {p : ℝ} {q : ℝ≥0∞}
    (hp_gt : (1 / 2 : ℝ) < p) (hp1 : p ≤ 1) (hq2 : ENNReal.ofReal 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin 1 → ℤ) → ℝ}, MemDiscreteAtomicHardy p q 0 f →
      ∀ (hfC : Memℓp (fun n : ℤ => (f (fun _ => n) : ℂ)) 2),
      MemDiscreteAtomicHardy p (ENNReal.ofReal 2) 0
        (fun m : Fin 1 → ℤ => (DiscreteHilbert.hilbertTransform ⟨_, hfC⟩ (m 0)).re) ∧
      eDiscreteHardyPNorm p (ENNReal.ofReal 2) 0
        (fun m : Fin 1 → ℤ => (DiscreteHilbert.hilbertTransform ⟨_, hfC⟩ (m 0)).re) ≤
          ENNReal.ofReal C * eDiscreteHardyPNorm p q 0 f := by
  have hp_gt' : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) < p := by norm_num; exact hp_gt
  obtain ⟨C, hC_pos, hCZ⟩ :=
    discreteCZOperator_eDiscreteHardyPNorm_le discreteHilbertCZOperator hp_gt' hp1 hq2
  refine ⟨C, hC_pos, fun {f} hf hfC => ?_⟩
  have hfun_eq : (fun m : Fin 1 → ℤ => (DiscreteHilbert.hilbertTransform ⟨_, hfC⟩ (m 0)).re) =
      (discreteHilbertCZOperator ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ :
        (Fin 1 → ℤ) → ℝ) := by
    ext m
    have hemb : embedReal1DToComplex ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩ =
        ⟨fun n : ℤ => (f (fun _ => n) : ℂ), hfC⟩ := by
      ext n; rfl
    change (DiscreteHilbert.hilbertTransform ⟨_, hfC⟩ (m 0)).re =
      (DiscreteHilbert.hilbertTransform
        (embedReal1DToComplex ⟨f, MemDiscreteAtomicHardy.memℓp_two hf⟩) (m 0)).re
    rw [hemb]
  rw [hfun_eq]
  exact hCZ hf

end

end PaperLib.DiscreteHardy
