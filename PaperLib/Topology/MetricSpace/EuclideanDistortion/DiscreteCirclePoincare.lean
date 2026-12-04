module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.OrbitDistortion
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Discrete-Circle Fourier Poincaré Inequalities and Cyclic Quotient Lower Bounds

This module proves the discrete-circle Fourier Poincaré inequality on $\mathbb{Z}/2m\mathbb{Z}$
and deduces quantitative Hilbertian bi-Lipschitz distortion lower bounds for cyclic roots-of-unity
quotients $\mathbb{C}/C_r$ under standard Lean axioms:

1. **Discrete-circle Fourier Poincaré inequality** (`Metric.discreteCircle_sum_norm_sub_half_sq_le`,
   `Metric.le_hilbertDistortion_of_discreteCircle`,
   `Metric.le_hilbertDistortion_of_tendsto_discreteCircle`): for every $m \ge 1$ and every map
   $z \colon \mathbb{Z}/2m\mathbb{Z} \to H$ into a real inner product space,
   $\sin^2(\frac{\pi}{2m}) \sum_j \|z(j+m) - z(j)\|^2 \le \sum_j \|z(j+1) - z(j)\|^2$.
2. **Cyclic roots-of-unity lower bounds** (`Metric.instIsIsometricSMulRootsOfUnity`,
   `Metric.le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_complex`,
   `Metric.sqrt_two_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_two`,
   `Metric.three_halves_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_three`):
   for every $r \ge 2$, $r \sin(\frac{\pi}{2r}) \le c_2(\mathbb{C}/C_r)$, yielding $\sqrt{2}$ for
   $r = 2$ and $3/2$ for $r = 3$.
-/

public section

open Filter Function Set
open scoped ENNReal InnerProductSpace MulAction NNReal Topology

namespace Metric

universe u

/-! ### Discrete-Circle Fourier Poincaré Inequality on `ZMod (2 * m)` -/

section DiscreteCircle

private noncomputable def cosMode {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (k : Fin (2 * m)) (z : ZMod (2 * m) → H) : H :=
  have : NeZero (2 * m) := ⟨by have := k.isLt; omega⟩
  ∑ j : ZMod (2 * m),
    Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) • z j

private noncomputable def sinMode {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (k : Fin (2 * m)) (z : ZMod (2 * m) → H) : H :=
  have : NeZero (2 * m) := ⟨by have := k.isLt; omega⟩
  ∑ j : ZMod (2 * m),
    Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) • z j

private lemma sum_cos_zmod_sub {m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    (j l : ZMod (2 * m)) :
    ∑ k : Fin (2 * m),
      Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ)) =
      if j = l then (2 * m : ℝ) else 0 := by
  have h2m : (0 : ℝ) < (2 * m : ℝ) := by positivity
  by_cases hjl : j = l
  · subst hjl
    simp [sub_self]
  · rw [ite_eq_right hjl]
    set a : ℝ := 2 * Real.pi * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ)
    have hmul : (∑ k : Fin (2 * m),
        Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ))) =
        ∑ k ∈ Finset.range (2 * m), Real.cos (a * (k : ℝ) + 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.cos (a * (k : ℝ) + 0))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, add_zero]
      congr 1
      ring
    rw [hmul]
    have ha_ne : ∀ k : ℤ, a ≠ (k : ℝ) * (2 * Real.pi) := by
      intro k hk
      have hdiff : ((j.val : ℤ) - (l.val : ℤ) : ℝ) = (k : ℝ) * (2 * m : ℝ) := by
        have h1 : 2 * Real.pi * ((j.val : ℝ) - (l.val : ℝ)) =
            (k : ℝ) * (2 * Real.pi) * (2 * m : ℝ) := (div_eq_iff h2m.ne').mp hk
        have h2 : (j.val : ℝ) - (l.val : ℝ) = (k : ℝ) * (2 * m : ℝ) := by
          nlinarith [Real.pi_pos]
        exact_mod_cast h2
      have hdiff_int : (j.val : ℤ) - (l.val : ℤ) = k * (2 * m : ℤ) := by exact_mod_cast hdiff
      have hj_lt : j.val < 2 * m := ZMod.val_lt j
      have hl_lt : l.val < 2 * m := ZMod.val_lt l
      have hk0 : k = 0 := by
        by_contra hkn
        rcases le_or_gt k (-1) with hk1 | hk1
        · have : k * (2 * m : ℤ) ≤ -(2 * m : ℤ) := by nlinarith
          linarith
        · have hk_pos : (1 : ℤ) ≤ k := by omega
          have : (2 * m : ℤ) ≤ k * (2 * m : ℤ) := by nlinarith
          linarith
      subst hk0
      have hv : j.val = l.val := by omega
      exact hjl (ZMod.val_injective (2 * m) hv)
    have hsum := Real.sum_cos (2 * m) ha_ne 0
    simp only [add_zero] at hsum
    have hsin_top : Real.sin (((2 * m : ℕ) : ℝ) * a / 2) = 0 := by
      have harg : ((2 * m : ℕ) : ℝ) * a / 2 =
          (((j.val : ℤ) - (l.val : ℤ)) : ℝ) * Real.pi := by
        simp only [a]
        push_cast
        field_simp [h2m.ne']
      rw [harg]
      have hsin_int := Real.sin_int_mul_pi ((j.val : ℤ) - (l.val : ℤ))
      push_cast at hsin_int
      exact hsin_int
    push_cast at hsin_top
    simpa [hsin_top] using hsum

private lemma discreteCircle_parseval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    (z : ZMod (2 * m) → H) :
    ∑ k : Fin (2 * m), (‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2) =
      (2 * m : ℝ) * ∑ j : ZMod (2 * m), ‖z j‖ ^ 2 := by
  have hterm : ∀ k : Fin (2 * m),
      ‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2 =
        ∑ j : ZMod (2 * m), ∑ l : ZMod (2 * m),
          Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ)) *
            ⟪z j, z l⟫_ℝ := by
    intro k
    have hc_sq : ‖cosMode m k z‖ ^ 2 =
        ∑ j : ZMod (2 * m), ∑ l : ZMod (2 * m),
          (Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) * (l.val : ℝ) / (2 * m : ℝ))) * ⟪z j, z l⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, cosMode, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hs_sq : ‖sinMode m k z‖ ^ 2 =
        ∑ j : ZMod (2 * m), ∑ l : ZMod (2 * m),
          (Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
            Real.sin (2 * Real.pi * (k : ℝ) * (l.val : ℝ) / (2 * m : ℝ))) * ⟪z j, z l⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sinMode, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hc_sq, hs_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcos_sub :
        Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ)) =
          Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) * (l.val : ℝ) / (2 * m : ℝ)) +
          Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
            Real.sin (2 * Real.pi * (k : ℝ) * (l.val : ℝ) / (2 * m : ℝ)) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    rw [hcos_sub]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc ∑ j : ZMod (2 * m), ∑ k : Fin (2 * m), ∑ l : ZMod (2 * m),
        Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ)) *
          ⟪z j, z l⟫_ℝ
      = ∑ j : ZMod (2 * m), ∑ l : ZMod (2 * m),
          (∑ k : Fin (2 * m),
            Real.cos (2 * Real.pi * (k : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (2 * m : ℝ))) *
            ⟪z j, z l⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ j : ZMod (2 * m), ∑ l : ZMod (2 * m),
          (if j = l then (2 * m : ℝ) else 0) * ⟪z j, z l⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_cos_zmod_sub hm j l]
    _ = (2 * m : ℝ) * ∑ j : ZMod (2 * m), ‖z j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          real_inner_self_eq_norm_sq]

private lemma zmod_sub_val_mul_cos_sin {m : ℕ} [NeZero (2 * m)]
    (k : Fin (2 * m)) (j t : ZMod (2 * m)) :
    Real.cos (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
        Real.cos (2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) +
      Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
        Real.sin (2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) ∧
    Real.sin (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) =
      Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
        Real.cos (2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) -
      Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) *
        Real.sin (2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) := by
  have h2m_pos : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne (2 * m))
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have h2m_ne : (2 * m : ℝ) ≠ 0 := by positivity
  have hmod : ((j - t).val : ℤ) ≡ (j.val : ℤ) - (t.val : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hval : ((j - t).val : ℝ) =
      (j.val : ℝ) - (t.val : ℝ) + (q : ℝ) * (2 * m : ℝ) := by
    push_cast at hq
    have hq' : ((j - t).val : ℤ) = (j.val : ℤ) - (t.val : ℤ) + q * (2 * (m : ℤ)) := by
      linarith
    exact_mod_cast hq'
  have harg : 2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ) =
      (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ) -
        2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) +
      ((k : ℤ) * q : ℤ) * (2 * Real.pi) := by
    rw [hval]
    push_cast
    field_simp [hm_ne]
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_sub, Real.sin_sub]
  exact ⟨rfl, rfl⟩

private lemma discreteCircle_shift_mode_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} [NeZero (2 * m)]
    (k : Fin (2 * m)) (t : ZMod (2 * m)) (z : ZMod (2 * m) → H) :
    ‖cosMode m k (fun j ↦ z (j + t) - z j)‖ ^ 2 +
        ‖sinMode m k (fun j ↦ z (j + t) - z j)‖ ^ 2 =
      4 * Real.sin (Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) ^ 2 *
        (‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2) := by
  set θ : ℝ := 2 * Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)
  set a : ℝ := Real.cos θ - 1
  set b : ℝ := Real.sin θ
  have hc_shift : cosMode m k (fun j ↦ z (j + t)) =
      Real.cos θ • cosMode m k z + Real.sin θ • sinMode m k z := by
    rw [cosMode]
    have hreindex : (∑ j : ZMod (2 * m),
        Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) • z (j + t)) =
        ∑ j : ZMod (2 * m),
          Real.cos (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) • z j :=
      Fintype.sum_equiv (Equiv.addRight t) _ _ fun j ↦ by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hreindex]
    have hsum : (∑ j : ZMod (2 * m),
        Real.cos (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) • z j) =
        ∑ j : ZMod (2 * m),
          ((Real.cos θ • (Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) • z j)) +
            (Real.sin θ • (Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) •
              z j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcs := (zmod_sub_val_mul_cos_sin k j t).1
      rw [hcs, add_smul, smul_smul, smul_smul]
      simp only [θ, mul_comm]
    rw [hsum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, cosMode, sinMode]
  have hs_shift : sinMode m k (fun j ↦ z (j + t)) =
      (-Real.sin θ) • cosMode m k z + Real.cos θ • sinMode m k z := by
    rw [sinMode]
    have hreindex : (∑ j : ZMod (2 * m),
        Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) • z (j + t)) =
        ∑ j : ZMod (2 * m),
          Real.sin (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) • z j :=
      Fintype.sum_equiv (Equiv.addRight t) _ _ fun j ↦ by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hreindex]
    have hsum : (∑ j : ZMod (2 * m),
        Real.sin (2 * Real.pi * (k : ℝ) * ((j - t).val : ℝ) / (2 * m : ℝ)) • z j) =
        ∑ j : ZMod (2 * m),
          (((-Real.sin θ) • (Real.cos (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) •
              z j)) +
            (Real.cos θ • (Real.sin (2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (2 * m : ℝ)) •
              z j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hss := (zmod_sub_val_mul_cos_sin k j t).2
      rw [hss]
      simp only [θ]
      module
    rw [hsum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, cosMode, sinMode]
  have hc_diff : cosMode m k (fun j ↦ z (j + t) - z j) =
      a • cosMode m k z + b • sinMode m k z := by
    have : cosMode m k (fun j ↦ z (j + t) - z j) =
        cosMode m k (fun j ↦ z (j + t)) - cosMode m k z := by
      simp only [cosMode, smul_sub, Finset.sum_sub_distrib]
    rw [this, hc_shift]
    simp only [a, b, sub_smul, one_smul]
    abel
  have hs_diff : sinMode m k (fun j ↦ z (j + t) - z j) =
      (-b) • cosMode m k z + a • sinMode m k z := by
    have : sinMode m k (fun j ↦ z (j + t) - z j) =
        sinMode m k (fun j ↦ z (j + t)) - sinMode m k z := by
      simp only [sinMode, smul_sub, Finset.sum_sub_distrib]
    rw [this, hs_shift]
    simp only [a, b, sub_smul, one_smul]
    abel
  rw [hc_diff, hs_diff, norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have htrig : a ^ 2 + b ^ 2 =
      4 * Real.sin (Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) ^ 2 := by
    have hcos2 : Real.cos θ =
        1 - 2 * Real.sin (Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) ^ 2 := by
      have harg : θ = 2 * (Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) := by
        simp only [θ]; ring
      rw [harg, Real.sin_sq_eq_half_sub]
      ring
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc a ^ 2 + b ^ 2 = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := rfl
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 1 - 2 * Real.cos θ := by ring
      _ = 2 - 2 * Real.cos θ := by rw [hcs]; ring
      _ = 4 * Real.sin (Real.pi * (k : ℝ) * (t.val : ℝ) / (2 * m : ℝ)) ^ 2 := by
        rw [hcos2]; ring
  rw [← htrig]
  ring

/-- **Discrete-circle Fourier Poincaré inequality**: for every `m ≥ 1` and every map
`z : ZMod (2 * m) → H` into a real inner product space `H`,
`Real.sin (Real.pi / (2 * m)) ^ 2 * ∑ j, ‖z (j + m) - z j‖ ^ 2 ≤ ∑ j, ‖z (j + 1) - z j‖ ^ 2`. -/
theorem discreteCircle_sum_norm_sub_half_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    (z : ZMod (2 * m) → H) :
    Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
        ∑ j : ZMod (2 * m), ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2 ≤
      ∑ j : ZMod (2 * m), ‖z (j + 1) - z j‖ ^ 2 := by
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ h2m_pos
  have hmul : (2 * m : ℝ) * (Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
      ∑ j : ZMod (2 * m), ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2) =
      Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
        ((2 * m : ℝ) * ∑ j : ZMod (2 * m), ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2) := by ring
  rw [hmul, ← discreteCircle_parseval hm, ← discreteCircle_parseval hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [discreteCircle_shift_mode_norm_sq k (m : ZMod (2 * m)) z,
    discreteCircle_shift_mode_norm_sq k 1 z]
  have hm_val : ((m : ZMod (2 * m)).val : ℝ) = (m : ℝ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h1_val : ((1 : ZMod (2 * m)).val : ℝ) = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    norm_num
  rw [hm_val, h1_val, mul_one]
  have hcoeff : Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
      (4 * Real.sin (Real.pi * (k : ℝ) * (m : ℝ) / (2 * m : ℝ)) ^ 2) ≤
      4 * Real.sin (Real.pi * (k : ℝ) / (2 * m : ℝ)) ^ 2 := by
    have harg_m : Real.pi * (k : ℝ) * (m : ℝ) / (2 * m : ℝ) = (k : ℝ) * (Real.pi / 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [harg_m]
    rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | ⟨p, hp⟩
    · have hsin0 : Real.sin ((k : ℝ) * (Real.pi / 2)) = 0 := by
        have hpk : (k : ℝ) * (Real.pi / 2) = (p : ℝ) * Real.pi := by
          have : (k : ℕ) = 2 * p := by omega
          rw [this]
          push_cast
          ring
        rw [hpk, Real.sin_nat_mul_pi]
      rw [hsin0]
      norm_num
      positivity
    · have hk1 : 1 ≤ k.1 := by omega
      have hk_le : k.1 ≤ 2 * m - 1 := Nat.le_sub_one_of_lt k.isLt
      have hsin_m : Real.sin ((k : ℝ) * (Real.pi / 2)) ^ 2 = 1 := by
        have hpk : (k : ℝ) * (Real.pi / 2) = (p : ℝ) * Real.pi + Real.pi / 2 := by
          rw [hp]
          push_cast
          ring
        rw [hpk, Real.sin_add, Real.sin_nat_mul_pi, Real.sin_pi_div_two, Real.cos_nat_mul_pi]
        have hsq : ((-1 : ℝ) ^ p) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm p 2, pow_mul, neg_one_sq, one_pow]
        nlinarith [hsq]
      rw [hsin_m, mul_one]
      have ha_nonneg : 0 ≤ Real.pi / (2 * m : ℝ) := by positivity
      have ha_le : Real.pi / (2 * m : ℝ) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith)
      have hx_lo : Real.pi / (2 * m : ℝ) ≤ Real.pi * (k : ℝ) / (2 * m : ℝ) := by
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left hk1_r Real.pi_pos.le) (by positivity)
      have hx_hi : Real.pi * (k : ℝ) / (2 * m : ℝ) ≤ Real.pi - Real.pi / (2 * m : ℝ) := by
        have hk_real : (k : ℝ) ≤ (2 * m : ℝ) - 1 := by
          have hk_sub : (k.1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
          have hsub : ((2 * m - 1 : ℕ) : ℝ) = (2 * m : ℝ) - 1 := by
            have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ 2 * m)
            push_cast at this ⊢
            exact this
          linarith
        have h1 : Real.pi * (k : ℝ) / (2 * m : ℝ) ≤
            Real.pi * ((2 * m : ℝ) - 1) / (2 * m : ℝ) := by
          gcongr
        refine h1.trans_eq ?_
        field_simp [h2m_pos.ne']
      have hsin_le : Real.sin (Real.pi / (2 * m : ℝ)) ≤
          Real.sin (Real.pi * (k : ℝ) / (2 * m : ℝ)) := by
        rcases le_or_gt (Real.pi * (k : ℝ) / (2 * m : ℝ)) (Real.pi / 2) with hleft | hright
        · exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], ha_le⟩
            ⟨by linarith [Real.pi_pos, hx_lo], hleft⟩ hx_lo
        · rw [← Real.sin_pi_sub (Real.pi * (k : ℝ) / (2 * m : ℝ))]
          refine Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], ha_le⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      have hsin_a0 : 0 ≤ Real.sin (Real.pi / (2 * m : ℝ)) :=
        Real.sin_nonneg_of_mem_Icc ⟨ha_nonneg, ha_le.trans (by linarith [Real.pi_pos])⟩
      have hsq : Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 ≤
          Real.sin (Real.pi * (k : ℝ) / (2 * m : ℝ)) ^ 2 :=
        (sq_le_sq₀ hsin_a0 (hsin_a0.trans hsin_le)).mpr hsin_le
      nlinarith
  have hsum_nonneg : 0 ≤ ‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2 := by positivity
  calc Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
        (4 * Real.sin (Real.pi * (k : ℝ) * (m : ℝ) / (2 * m : ℝ)) ^ 2 *
          (‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2))
      = (Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
          (4 * Real.sin (Real.pi * (k : ℝ) * (m : ℝ) / (2 * m : ℝ)) ^ 2)) *
          (‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2) := by ring
    _ ≤ (4 * Real.sin (Real.pi * (k : ℝ) / (2 * m : ℝ)) ^ 2) *
          (‖cosMode m k z‖ ^ 2 + ‖sinMode m k z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hsum_nonneg

/-- Quantitative Hilbertian distortion lower bound from a discrete `2m`-cycle inside a
pseudometric space `X`. -/
theorem le_hilbertDistortion_of_discreteCircle {X : Type u} [PseudoMetricSpace X]
    {m : ℕ} (hm : 0 < m) [NeZero (2 * m)] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (q : ZMod (2 * m) → X)
    (hstep : ∀ j : ZMod (2 * m), dist (q (j + 1)) (q j) ≤ β)
    (hanti : ∀ j : ZMod (2 * m), α ≤ dist (q (j + (m : ZMod (2 * m)))) (q j)) :
    ENNReal.ofReal (Real.sin (Real.pi / (2 * m : ℝ)) * α / β) ≤ hilbertDistortion X := by
  refine le_iInf fun H ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦ ?_
  by_cases htop : semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f = ⊤
  · simp [htop]
  · set C : ℝ := (semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f).toReal
    have hC1 : 1 ≤ C := by
      simpa only [C, ENNReal.toReal_one] using
        ENNReal.toReal_mono htop (one_le_semimetricDistortion _ _ f)
    have hofReal : ENNReal.ofReal C =
        semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f :=
      ENNReal.ofReal_toReal htop
    rw [← hofReal]
    apply ENNReal.ofReal_le_ofReal
    have hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) C f :=
      hasSemimetricDistortion_toReal_semimetricDistortion
        (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) htop
    obtain ⟨c, hc, hbounds⟩ := hasSemimetricDistortion_iff.mp hdist
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    let z : ZMod (2 * m) → H := fun j ↦ f (q j)
    have hpoinc := discreteCircle_sum_norm_sub_half_sq_le hm z
    have hlhs : Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 * ((2 * m : ℝ) * (c * α) ^ 2) ≤
        Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 *
          ∑ j : ZMod (2 * m), ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hterm : ∀ j : ZMod (2 * m),
          (c * α) ^ 2 ≤ ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2 := fun j ↦ by
        rw [← dist_eq_norm]
        refine (sq_le_sq₀ (mul_nonneg hc.le hα) dist_nonneg).mpr ?_
        exact (mul_le_mul_of_nonneg_left (hanti j) hc.le).trans (hbounds _ _).1
      calc (2 * m : ℝ) * (c * α) ^ 2
          = ∑ _j : ZMod (2 * m), (c * α) ^ 2 := by
              simp [ZMod.card, nsmul_eq_mul]
        _ ≤ ∑ j : ZMod (2 * m), ‖z (j + (m : ZMod (2 * m))) - z j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hterm j
    have hrhs : ∑ j : ZMod (2 * m), ‖z (j + 1) - z j‖ ^ 2 ≤
        (2 * m : ℝ) * (C * c * β) ^ 2 := by
      have hterm : ∀ j : ZMod (2 * m),
          ‖z (j + 1) - z j‖ ^ 2 ≤ (C * c * β) ^ 2 := fun j ↦ by
        rw [← dist_eq_norm]
        refine (sq_le_sq₀ dist_nonneg (mul_nonneg (mul_nonneg hC0 hc.le) hβ.le)).mpr ?_
        have hup : dist (z (j + 1)) (z j) ≤ C * c * dist (q (j + 1)) (q j) := by
          simpa only [mul_comm C c] using (hbounds (q (j + 1)) (q j)).2
        exact hup.trans (mul_le_mul_of_nonneg_left (hstep j) (mul_nonneg hC0 hc.le))
      calc ∑ j : ZMod (2 * m), ‖z (j + 1) - z j‖ ^ 2
          ≤ ∑ _j : ZMod (2 * m), (C * c * β) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (2 * m : ℝ) * (C * c * β) ^ 2 := by simp [ZMod.card, nsmul_eq_mul]
    have hcomb : (2 * m : ℝ) * c ^ 2 * (Real.sin (Real.pi / (2 * m : ℝ)) * α) ^ 2 ≤
        (2 * m : ℝ) * c ^ 2 * (C * β) ^ 2 := by
      have h1 : (2 * m : ℝ) * c ^ 2 * (Real.sin (Real.pi / (2 * m : ℝ)) * α) ^ 2 =
          Real.sin (Real.pi / (2 * m : ℝ)) ^ 2 * ((2 * m : ℝ) * (c * α) ^ 2) := by ring
      have h2 : (2 * m : ℝ) * c ^ 2 * (C * β) ^ 2 = (2 * m : ℝ) * (C * c * β) ^ 2 := by ring
      linarith [hlhs, hpoinc, hrhs]
    have hmc_pos : 0 < (2 * m : ℝ) * c ^ 2 := by positivity
    have hsq : (Real.sin (Real.pi / (2 * m : ℝ)) * α) ^ 2 ≤ (C * β) ^ 2 :=
      le_of_mul_le_mul_left hcomb hmc_pos
    have hsin0 : 0 ≤ Real.sin (Real.pi / (2 * m : ℝ)) := by
      refine Real.sin_nonneg_of_mem_Icc ⟨by positivity, ?_⟩
      refine div_le_self Real.pi_pos.le ?_
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlin : Real.sin (Real.pi / (2 * m : ℝ)) * α ≤ C * β :=
      (sq_le_sq₀ (mul_nonneg hsin0 hα) (mul_nonneg hC0 hβ.le)).mp hsq
    exact (div_le_iff₀ hβ).mpr hlin

/-- Asymptotic Hilbertian distortion lower bound from discrete `2m`-cycles as `m → ∞`. -/
theorem le_hilbertDistortion_of_tendsto_discreteCircle {X : Type u} [PseudoMetricSpace X]
    {L : ℝ} {α β : ℕ → ℝ}
    (hcyc : ∀ (m : ℕ) (hm : 0 < m),
      have : NeZero (2 * m) := ⟨by omega⟩
      0 ≤ α m ∧ 0 < β m ∧ ∃ q : ZMod (2 * m) → X,
        (∀ j : ZMod (2 * m), dist (q (j + 1)) (q j) ≤ β m) ∧
        (∀ j : ZMod (2 * m), α m ≤ dist (q (j + (m : ZMod (2 * m)))) (q j)))
    (hlim : Tendsto (fun m : ℕ ↦ Real.sin (Real.pi / (2 * m : ℝ)) * α m / β m)
      atTop (𝓝 L)) :
    ENNReal.ofReal L ≤ hilbertDistortion X := by
  by_cases htop : hilbertDistortion X = ⊤
  · simp [htop]
  · set C : ℝ := (hilbertDistortion X).toReal
    have hC1 : 1 ≤ C := by
      simpa only [C, ENNReal.toReal_one] using
        ENNReal.toReal_mono htop (one_le_hilbertDistortion X)
    have hofReal : ENNReal.ofReal C = hilbertDistortion X := ENNReal.ofReal_toReal htop
    rw [← hofReal]
    apply ENNReal.ofReal_le_ofReal
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have : NeZero (2 * m) := ⟨by omega⟩
    obtain ⟨hα, hβ, q, hstep, hanti⟩ := hcyc m hm
    have hbound := le_hilbertDistortion_of_discreteCircle hm hα hβ q hstep hanti
    rw [← hofReal] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hC1)).mp hbound

end DiscreteCircle

end Metric

namespace MulAction

/-- Scoped isometric scalar action of `rootsOfUnity r ℂ` on any complex normed space. -/
scoped instance instIsIsometricSMulRootsOfUnity {r : ℕ} [NeZero r] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsIsometricSMul (rootsOfUnity r ℂ) E where
  isometry_smul ζ := Isometry.of_dist_eq fun x y ↦ by
    have hpow : ((ζ : ℂˣ) : ℂ) ^ r = 1 := by
      have hmem : (ζ : ℂˣ) ^ r = 1 := (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2
      have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hmem
      simpa using hval
    have hnorm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
      have hr : r ≠ 0 := NeZero.ne r
      have hpow_n : ‖((ζ : ℂˣ) : ℂ)‖ ^ r = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have h1 : ‖((ζ : ℂˣ) : ℂ)‖ ^ r = (1 : ℝ) ^ r := by simp [hpow_n]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hr).mp h1
    change dist (((ζ : ℂˣ) : ℂ) • x) (((ζ : ℂˣ) : ℂ) • y) = dist x y
    rw [dist_smul₀, hnorm, one_mul]

end MulAction

namespace Metric

open scoped MulAction

/-! ### Cyclic Roots-of-Unity Lower Bounds on `ℂ / rootsOfUnity r ℂ` -/

section CyclicComplexLowerBound

private lemma norm_exp_ofReal_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 1 - 2 * Real.cos θ := by ring
      _ = 2 - 2 * Real.cos θ := by rw [hcs]; ring
      _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by
        rw [hcos, mul_pow, sq_abs]
        ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For every `r ≥ 2`, the Hilbertian distortion of `ℂ / rootsOfUnity r ℂ` is at least
`r * Real.sin (Real.pi / (2 * r))`. -/
theorem le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_complex {r : ℕ} [NeZero r]
    (hr : 2 ≤ r) :
    ENNReal.ofReal (r * Real.sin (Real.pi / (2 * r : ℝ))) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity r ℂ) ℂ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let ω₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hprim : IsPrimitiveRoot ω₀ r := Complex.isPrimitiveRoot_exp r (by omega)
  let ω_u : rootsOfUnity r ℂ := hprim.toRootsOfUnity
  have hω_val : ((ω_u : ℂˣ) : ℂ) = ω₀ := rfl
  have hω_inv_val : (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ) =
      Complex.exp (-(2 * Real.pi * Complex.I / r)) := by
    have hmul : ((ω_u : ℂˣ) : ℂ) * (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ) = 1 := by
      have h1 : (ω_u * ω_u⁻¹ : rootsOfUnity r ℂ) = 1 := mul_inv_cancel ω_u
      have h2 := congrArg (fun u : rootsOfUnity r ℂ ↦ ((u : ℂˣ) : ℂ)) h1
      simpa only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one] using h2
    rw [hω_val] at hmul
    have hexp := Complex.exp_neg (2 * Real.pi * Complex.I / r)
    calc (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ)
        = ω₀⁻¹ * (ω₀ * (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ)) := by
            have : ω₀ ≠ 0 := Complex.exp_ne_zero _
            field_simp [this]
      _ = ω₀⁻¹ := by rw [hmul, mul_one]
      _ = Complex.exp (-(2 * Real.pi * Complex.I / r)) := hexp.symm
  refine le_hilbertDistortion_of_tendsto_discreteCircle
    (α := fun _ ↦ 2 * Real.sin (Real.pi / (2 * r : ℝ)))
    (β := fun m ↦ 2 * Real.sin (Real.pi / (2 * r * m : ℝ))) ?_ ?_
  · intro m hm
    have : NeZero (2 * m) := ⟨by omega⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsin_α_pos : 0 < Real.sin (Real.pi / (2 * r : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      refine div_lt_self Real.pi_pos ?_
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hsin_β_pos : 0 < Real.sin (Real.pi / (2 * r * m : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      refine div_lt_self Real.pi_pos ?_
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    refine ⟨by positivity, by positivity, ?_⟩
    let θ : ZMod (2 * m) → ℝ := fun j ↦ Real.pi * (j.val : ℝ) / ((r : ℝ) * (m : ℝ))
    let q : ZMod (2 * m) → MulAction.orbitRel.Quotient (rootsOfUnity r ℂ) ℂ :=
      fun j ↦ Quotient.mk (MulAction.orbitRel (rootsOfUnity r ℂ) ℂ)
        (Complex.exp ((θ j : ℂ) * Complex.I))
    refine ⟨q, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hq_shift : q (j + 1) =
          Quotient.mk (MulAction.orbitRel (rootsOfUnity r ℂ) ℂ)
            (Complex.exp (((θ j + Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
        have h1_val : (1 : ZMod (2 * m)).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp (ZMod.val_lt j)) with hlt | heq
        · have hv : (j + 1).val = j.val + 1 := by
            rw [ZMod.val_add, h1_val, Nat.mod_eq_of_lt hlt]
          dsimp only [q]
          have harg : θ (j + 1) = θ j + Real.pi / ((r : ℝ) * (m : ℝ)) := by
            simp only [θ, hv]
            push_cast
            ring
          rw [harg]
        · have hv : (j + 1).val = 0 := by
            rw [ZMod.val_add, h1_val, heq, Nat.mod_self]
          have hθ0 : θ (j + 1) = 0 := by
            simp only [θ, hv, Nat.cast_zero, mul_zero, zero_div]
          have hθj : θ j + Real.pi / ((r : ℝ) * (m : ℝ)) = 2 * Real.pi / (r : ℝ) := by
            have hj_real : (j.val : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast heq
            calc θ j + Real.pi / ((r : ℝ) * (m : ℝ))
                = Real.pi * ((j.val : ℝ) + 1) / ((r : ℝ) * (m : ℝ)) := by
                  simp only [θ]; ring
              _ = Real.pi * (2 * (m : ℝ)) / ((r : ℝ) * (m : ℝ)) := by rw [hj_real]
              _ = 2 * Real.pi / (r : ℝ) := by field_simp [hm_pos.ne']
          refine Quotient.sound (s := MulAction.orbitRel (rootsOfUnity r ℂ) ℂ) ⟨ω_u⁻¹, ?_⟩
          change (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ) *
              Complex.exp (((θ j + Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ (j + 1) : ℂ) * Complex.I)
          rw [hθ0, hθj, hω_inv_val, ← Complex.exp_add]
          push_cast
          rw [show -(2 * (Real.pi : ℂ) * Complex.I / r) + 2 * Real.pi / r * Complex.I = 0 by ring,
            zero_mul, Complex.exp_zero]
      rw [hq_shift]
      calc dist (Quotient.mk (MulAction.orbitRel (rootsOfUnity r ℂ) ℂ)
              (Complex.exp (((θ j + Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I)))
            (q j)
          ≤ dist (Complex.exp (((θ j + Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I))
              (Complex.exp ((θ j : ℂ) * Complex.I)) :=
            PaperLib.MulAction.orbitDist_mk_le_dist _ _
        _ = ‖Complex.exp (((θ j + Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I) -
              Complex.exp ((θ j : ℂ) * Complex.I)‖ := dist_eq_norm _ _
        _ = ‖Complex.exp ((θ j : ℂ) * Complex.I) *
              (Complex.exp (((Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I) - 1)‖ := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            congr 3
            push_cast
            ring
        _ = ‖Complex.exp (((Real.pi / ((r : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I) - 1‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ = 2 * |Real.sin (Real.pi / (2 * r * m : ℝ))| := by
            rw [norm_exp_ofReal_mul_I_sub_one]
            congr 3
            ring
        _ = 2 * Real.sin (Real.pi / (2 * r * m : ℝ)) := by
            rw [abs_of_pos hsin_β_pos]
    · have hm_val : (m : ZMod (2 * m)).val = m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hq_half : q (j + (m : ZMod (2 * m))) =
          Quotient.mk (MulAction.orbitRel (rootsOfUnity r ℂ) ℂ)
            (Complex.exp (((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I)) := by
        rcases lt_or_ge j.val m with hjlt | hjge
        · have hv : (j + (m : ZMod (2 * m))).val = j.val + m := by
            rw [ZMod.val_add, hm_val, Nat.mod_eq_of_lt (by omega)]
          have harg : θ (j + (m : ZMod (2 * m))) = θ j + Real.pi / (r : ℝ) := by
            simp only [θ, hv]
            push_cast
            field_simp [hm_pos.ne']
          dsimp only [q]
          rw [harg]
        · have hv : (j + (m : ZMod (2 * m))).val = j.val - m := by
            rw [ZMod.val_add, hm_val]
            have hj_lt : j.val < 2 * m := ZMod.val_lt j
            have hsub : j.val + m = (j.val - m) + 2 * m := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have harg : θ (j + (m : ZMod (2 * m))) + 2 * Real.pi / (r : ℝ) =
              θ j + Real.pi / (r : ℝ) := by
            have hj_real : ((j.val - m : ℕ) : ℝ) = (j.val : ℝ) - (m : ℝ) := by
              exact_mod_cast Int.ofNat_sub hjge
            simp only [θ, hv, hj_real]
            field_simp [hm_pos.ne']
            ring
          refine Quotient.sound (s := MulAction.orbitRel (rootsOfUnity r ℂ) ℂ) ⟨ω_u⁻¹, ?_⟩
          change (((ω_u⁻¹ : rootsOfUnity r ℂ) : ℂˣ) : ℂ) *
              Complex.exp (((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ (j + (m : ZMod (2 * m))) : ℂ) * Complex.I)
          rw [← harg, hω_inv_val, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      rw [hq_half]
      change 2 * Real.sin (Real.pi / (2 * r : ℝ)) ≤
        PaperLib.MulAction.orbitDist (rootsOfUnity r ℂ)
          (Quotient.mk (MulAction.orbitRel (rootsOfUnity r ℂ) ℂ)
            (Complex.exp (((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I)))
          (q j)
      rw [PaperLib.MulAction.orbitDist_mk]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨ζ, rfl⟩
      have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ r = 1 := by
        have hmem : (ζ : ℂˣ) ^ r = 1 := (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2
        have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hmem
        simpa using hval
      obtain ⟨k, hk_lt, hk_eq⟩ := hprim.eq_pow_of_pow_eq_one hζ_pow
      have hζ_exp : ((ζ : ℂˣ) : ℂ) =
          Complex.exp (((2 * Real.pi * (k : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← hk_eq, show ω₀ = Complex.exp (2 * Real.pi * Complex.I / r) from rfl,
          ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hdist_eq : dist (ζ • Complex.exp (((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I))
            (Complex.exp ((θ j : ℂ) * Complex.I)) =
          2 * |Real.sin (Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ)))| := by
        rw [dist_eq_norm]
        change ‖((ζ : ℂˣ) : ℂ) * Complex.exp (((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((θ j : ℂ) * Complex.I)‖ = _
        rw [hζ_exp, ← Complex.exp_add]
        have hfact : Complex.exp (((2 * Real.pi * (k : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I +
              ((θ j + Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) -
              Complex.exp ((θ j : ℂ) * Complex.I) =
            Complex.exp ((θ j : ℂ) * Complex.I) *
              (Complex.exp (((2 * Real.pi * (k : ℝ) / (r : ℝ) + Real.pi / (r : ℝ) : ℝ) : ℂ) *
                Complex.I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_ofReal_mul_I_sub_one]
        congr 3
        ring
      dsimp only
      rw [hdist_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have ha_pos : 0 ≤ Real.pi / (2 * r : ℝ) := by positivity
      have ha_le : Real.pi / (2 * r : ℝ) ≤ Real.pi / 2 := by
        refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rcases le_or_gt (2 * k + 1) r with hle | hgt
      · have hx_lo : Real.pi / (2 * r : ℝ) ≤
            Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ)) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]
          exact le_mul_of_one_le_right Real.pi_pos.le (by linarith)
        have hx_hi : Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ)) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hle_r : 2 * (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ))) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith, hx_hi.trans (by linarith [Real.pi_pos])⟩
        rw [abs_of_nonneg hsin_nonneg]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], ha_le⟩ ⟨by linarith [Real.pi_pos], hx_hi⟩ hx_lo
      · have hk_hi : 2 * k + 1 ≤ 2 * r - 1 := by omega
        have hle_s : 1 ≤ 2 * r - (2 * k + 1) := by omega
        have hlt_s : 2 * r - (2 * k + 1) < r := by omega
        have hx_sym :
            Real.pi - Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ)) =
              Real.pi * ((2 * r - (2 * k + 1) : ℕ) : ℝ) / (2 * (r : ℝ)) := by
          have hsub : ((2 * r - (2 * k + 1) : ℕ) : ℝ) =
              2 * (r : ℝ) - (2 * (k : ℝ) + 1) := by
            exact_mod_cast Int.ofNat_sub (by omega)
          rw [hsub]
          field_simp [hr_pos.ne']
        have hy_lo : Real.pi / (2 * r : ℝ) ≤
            Real.pi * ((2 * r - (2 * k + 1) : ℕ) : ℝ) / (2 * (r : ℝ)) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]
          exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hle_s)
        have hy_hi : Real.pi * ((2 * r - (2 * k + 1) : ℕ) : ℝ) / (2 * (r : ℝ)) ≤
            Real.pi / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hle_r : ((2 * r - (2 * k + 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast hlt_s.le
          nlinarith [Real.pi_pos]
        have hsin_eq :
            Real.sin (Real.pi * (2 * (k : ℝ) + 1) / (2 * (r : ℝ))) =
              Real.sin (Real.pi * ((2 * r - (2 * k + 1) : ℕ) : ℝ) / (2 * (r : ℝ))) := by
          rw [← hx_sym, Real.sin_pi_sub]
        have hsin_nonneg :
            0 ≤ Real.sin (Real.pi * ((2 * r - (2 * k + 1) : ℕ) : ℝ) / (2 * (r : ℝ))) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith, hy_hi.trans (by linarith [Real.pi_pos])⟩
        rw [hsin_eq, abs_of_nonneg hsin_nonneg]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], ha_le⟩ ⟨by linarith [Real.pi_pos], hy_hi⟩ hy_lo
  · have hsin_div_1 : Tendsto (fun m : ℕ ↦ Real.sin (Real.pi / (2 * m : ℝ)) /
        (Real.pi / (2 * m : ℝ))) atTop (𝓝 1) := by
      refine Real.tendsto_sin_div_nhdsNE_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : (fun m : ℕ ↦ Real.pi / (2 * m : ℝ)) =
            fun m : ℕ ↦ (Real.pi / 2) * ((m : ℝ)⁻¹) := by
          ext m; ring
        rw [this]
        simpa only [mul_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := Real.pi / 2)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact ne_of_gt (by positivity)
    have hsin_div_2 : Tendsto (fun m : ℕ ↦ Real.sin (Real.pi / (2 * r * m : ℝ)) /
        (Real.pi / (2 * r * m : ℝ))) atTop (𝓝 1) := by
      refine Real.tendsto_sin_div_nhdsNE_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : (fun m : ℕ ↦ Real.pi / (2 * r * m : ℝ)) =
            fun m : ℕ ↦ (Real.pi / (2 * r : ℝ)) * ((m : ℝ)⁻¹) := by
          ext m; ring
        rw [this]
        simpa only [mul_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := Real.pi / (2 * r : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact ne_of_gt (by positivity)
    have hquot := (hsin_div_1.div hsin_div_2 one_ne_zero).const_mul
      ((r : ℝ) * Real.sin (Real.pi / (2 * r : ℝ)))
    simp only [div_one, mul_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [Pi.div_apply]
    field_simp [hm_pos.ne', hr_pos.ne', hpi]

/-- Lower bound $\sqrt{2} \le c_2(\mathbb{C}/C_2)$. -/
theorem sqrt_two_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_two :
    ENNReal.ofReal (Real.sqrt 2) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 2 ℂ) ℂ) := by
  have h := le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_complex (r := 2) le_rfl
  have heq : ((2 : ℕ) : ℝ) * Real.sin (Real.pi / (2 * (2 : ℕ) : ℝ)) = Real.sqrt 2 := by
    norm_num [Real.sin_pi_div_four]
    ring
  rwa [heq] at h

/-- Lower bound $3/2 \le c_2(\mathbb{C}/C_3)$. -/
theorem three_halves_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_three :
    (3 / 2 : ℝ≥0∞) ≤
      hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ) ℂ) := by
  have h := le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_complex (r := 3) (by decide)
  have heq : ((3 : ℕ) : ℝ) * Real.sin (Real.pi / (2 * (3 : ℕ) : ℝ)) = 3 / 2 := by
    norm_num [Real.sin_pi_div_six]
  rw [heq] at h
  simpa [ENNReal.ofReal_div_of_pos] using h

end CyclicComplexLowerBound

end Metric
