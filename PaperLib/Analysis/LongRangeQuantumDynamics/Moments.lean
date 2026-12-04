module

public import PaperLib.Analysis.LongRangeQuantumDynamics.Basic
public import PaperLib.Analysis.Spectral.DynamicalTightness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Schrödinger Exponential Bridge, Position Moments, and Unconditional Ballistic Bounds

Under standard Lean axioms, dynamical moment theory for bounded self-adjoint multidimensional
long-range lattice
Hamiltonians $H = A + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$:
1. **Schrödinger exponential bridge & differentiation**: identification of the Borel-PVM unitary
   Schrödinger group `T.schrodingerGroup hT t` with the Banach-algebra exponential
   `NormedSpace.exp ((-i * t) • T)` and its strong time derivative
   `-i • T (T.schrodingerGroup hT t ψ)`.
2. **Spatial position moments & Laplace time-averages**: `positionMoment`
   $\langle |X|^p \rangle_\varphi(t)$ and `timeAvgPositionMoment`
   $\langle\langle |X|^p \rangle\rangle_\varphi(T)$, together with unconditional summability,
   continuity in time, Laplace integrability on $(0, \infty)$ for every $T > 0$, and the
   unconditional ballistic upper bound
   $\langle |X|^p \rangle_\varphi(t) \le C_{\mathrm{ball}} (1 + |t|)^p$.

## Main declarations

- **Schrödinger exponential bridge**: `ContinuousLinearMap.schrodingerGroup_eq_exp`,
  `ContinuousLinearMap.hasDerivAt_schrodingerGroup`.
- **Position moments & Laplace time-averages**: `positionMoment`, `positionMoment_def`,
  `positionMoment_zero_state`, `positionMoment_at_zero`, `positionMoment_nonneg`,
  `timeAvgPositionMoment`, `timeAvgPositionMoment_def`, `timeAvgPositionMoment_zero_state`,
  `timeAvgPositionMoment_nonneg`.
- **Summability, ballistic bound, continuity & integrability**:
  `summable_positionMoment_of_longRangeOp`, `exists_ballistic_bound_positionMoment_uniform`,
  `exists_ballistic_bound_positionMoment`, `continuous_positionMoment_of_longRangeOp`,
  `integrableOn_timeAvgPositionMoment_of_longRangeOp`,
  and `[Nontrivial]` zero and positive witnesses (`positionMoment_zero_single_zero`,
  `timeAvgPositionMoment_zero_single_zero`, `positionMoment_zero_single_one`,
  `timeAvgPositionMoment_zero_single_one`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

section SchrodingerBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Bridge between the Borel-PVM Schrödinger group and the Banach-algebra exponential**:
for any bounded self-adjoint operator `T` on a complex Hilbert space `H` and any `t : ℝ`,
`T.schrodingerGroup hT t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • T)`. -/
theorem schrodingerGroup_eq_exp (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    T.schrodingerGroup hT t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • T) := by
  have := hT.isStarNormal
  rw [ContinuousLinearMap.schrodingerGroup_def, ContinuousLinearMap.integral_realSpectralPVM]
  have hcont : ContinuousOn (fun w : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * w))
      (spectrum ℂ T) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hfn : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : spectrum ℂ T ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe)
      (TauCeti.BoundedBorelFunction.schrodingerSymbol t) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ⟨(spectrum ℂ T).domRestrict (fun w : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * w)),
          hcont.domRestrict⟩ := by
    ext z
    simp [TauCeti.BoundedBorelFunction.schrodingerSymbol_apply, ← hT.mem_spectrum_eq_re z.2]
  rw [hfn, T.borelCalculus_ofContinuousMap_domRestrict
    (fun w : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * w)) hcont,
    cfc_comp_const_mul (-Complex.I * (t : ℂ)) Complex.exp T
      Complex.continuous_exp.continuousOn,
    CFC.complex_exp_eq_normedSpace_exp]

/-- Time-differentiation of the Schrödinger evolution:
`d/dt (T.schrodingerGroup hT t ψ) = -i • T (T.schrodingerGroup hT t ψ)`. -/
theorem hasDerivAt_schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ T.schrodingerGroup hT s ψ)
      (-Complex.I • T (T.schrodingerGroup hT t ψ)) t := by
  have hsmul (s : ℝ) : (-Complex.I * (s : ℂ)) • T = s • (-Complex.I • T) := by
    rw [mul_comm, mul_smul, Complex.coe_smul]
  have hop : HasDerivAt (fun s : ℝ ↦ T.schrodingerGroup hT s)
      ((-Complex.I • T) * T.schrodingerGroup hT t) t := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Complex.I • T) t
    simpa only [← hsmul, ← T.schrodingerGroup_eq_exp hT] using h
  have happ := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t hop
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, mul_apply_eq_comp, Function.comp_apply,
    smul_apply] using happ

end SchrodingerBridge

end ContinuousLinearMap

namespace Dynamics

/-! ### 1. Spatial Position Moments and Laplace Time-Averages -/

/-- The `p`-th spatial position moment `⟨|X|^p⟩_φ(t) = ∑' n, ‖n‖ ^ p * ‖(e^{-itH} φ) n‖ ^ 2`. -/
def positionMoment {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (t : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, ‖n‖ ^ p * ‖(H.schrodingerGroup hH t φ) n‖ ^ 2

/-- Definitional equality for `positionMoment`. -/
lemma positionMoment_def {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (t : ℝ) :
    positionMoment H hH p φ t =
      ∑' n : Fin d → ℤ, ‖n‖ ^ p * ‖(H.schrodingerGroup hH t φ) n‖ ^ 2 := by rfl

@[simp, grind =]
theorem positionMoment_zero_state {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p t : ℝ) :
    positionMoment H hH p 0 t = 0 := by
  simp [positionMoment_def]

@[simp, grind =]
theorem positionMoment_at_zero {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    positionMoment H hH p φ 0 = ∑' n : Fin d → ℤ, ‖n‖ ^ p * ‖φ n‖ ^ 2 := by
  simp [positionMoment_def]

/-- Nonnegativity of `positionMoment`. -/
theorem positionMoment_nonneg {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (t : ℝ) :
    0 ≤ positionMoment H hH p φ t :=
  tsum_nonneg fun _ ↦ by positivity

/-- Laplace time-averaged `p`-th position moment
`⟨⟨|X|^p⟩⟩_φ(T) = (2 / T) * ∫_{t > 0} exp (-2 t / T) * positionMoment H hH p φ t dt`. -/
def timeAvgPositionMoment {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (T : ℝ) : ℝ :=
  (2 / T) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t / T) * positionMoment H hH p φ t

/-- Definitional equality for `timeAvgPositionMoment`. -/
lemma timeAvgPositionMoment_def {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (T : ℝ) :
    timeAvgPositionMoment H hH p φ T =
      (2 / T) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t / T) * positionMoment H hH p φ t := by rfl

@[simp, grind =]
theorem timeAvgPositionMoment_zero_state {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p T : ℝ) :
    timeAvgPositionMoment H hH p 0 T = 0 := by
  simp [timeAvgPositionMoment_def]

/-- Nonnegativity of `timeAvgPositionMoment` for `0 ≤ T`. -/
theorem timeAvgPositionMoment_nonneg {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (p : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ timeAvgPositionMoment H hH p φ T := by
  rw [timeAvgPositionMoment_def]
  exact mul_nonneg (div_nonneg zero_le_two hT)
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (positionMoment_nonneg H hH p φ _))

/-! ### 2. Commutator Growth, Summability, Continuity, and Ballistic Upper Bound -/

private lemma summable_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖u i‖ ^ 2 := by
  have hs := u.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hs.congr fun i ↦ by simp

private lemma tsum_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    ∑' i : ι, ‖u i‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.symm

private lemma truncWeight_abs_le {d : ℕ} (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (n : Fin d → ℤ) :
    |(1 + min ‖n‖ R) ^ m| ≤ (1 + R) ^ m := by
  have h0 : 0 ≤ 1 + min ‖n‖ R := by linarith [le_min (norm_nonneg n) hR]
  rw [abs_of_nonneg (pow_nonneg h0 m)]
  exact pow_le_pow_left₀ h0 (by linarith [min_le_right ‖n‖ R]) m

private lemma truncWeight_pow_sub_le {d : ℕ} (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (n n' : Fin d → ℤ) :
    |(1 + min ‖n‖ R) ^ (m + 1) - (1 + min ‖n'‖ R) ^ (m + 1)| ≤
      ((m + 1 : ℕ) : ℝ) * 2 ^ m * (‖n - n'‖ + ‖n - n'‖ ^ (m + 1)) * (1 + min ‖n'‖ R) ^ m := by
  set a : ℝ := 1 + min ‖n‖ R
  set b : ℝ := 1 + min ‖n'‖ R
  set δ : ℝ := ‖n - n'‖
  have ha1 : 1 ≤ a := by linarith [le_min (norm_nonneg n) hR]
  have hb1 : 1 ≤ b := by linarith [le_min (norm_nonneg n') hR]
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hab : |a - b| ≤ δ := by
    have h1 : |min ‖n‖ R - min ‖n'‖ R| ≤ |‖n‖ - ‖n'‖| := by
      rw [abs_le]
      have hsub := abs_le.1 (le_rfl : |‖n‖ - ‖n'‖| ≤ |‖n‖ - ‖n'‖|)
      rcases le_total ‖n‖ R with h1 | h1 <;> rcases le_total ‖n'‖ R with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; exact ⟨hsub.1, hsub.2⟩
      · rw [min_eq_left h1, min_eq_right h2]; constructor <;> linarith
      · rw [min_eq_right h1, min_eq_left h2]; constructor <;> linarith
      · rw [min_eq_right h1, min_eq_right h2]
        constructor <;> linarith [abs_nonneg (‖n‖ - ‖n'‖)]
    simpa only [a, b, add_sub_add_left_eq_sub] using h1.trans (abs_norm_sub_norm_le n n')
  have hmax : max a b ≤ b + δ := by
    refine max_le ?_ (by linarith)
    linarith [(abs_le.1 hab).2]
  have hgeom : |a ^ (m + 1) - b ^ (m + 1)| ≤
      |a - b| * (((m + 1 : ℕ) : ℝ) * (max a b) ^ m) := by
    rw [← geom_sum₂_mul a b (m + 1), Nat.add_sub_cancel, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i)|
        ≤ ∑ i ∈ Finset.range (m + 1), |a ^ i * b ^ (m - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (m + 1), (max a b) ^ m := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))]
          calc a ^ i * b ^ (m - i)
              ≤ (max a b) ^ i * (max a b) ^ (m - i) := mul_le_mul
                (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
                (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _)
                (pow_nonneg (by linarith) _) (pow_nonneg (by linarith [le_max_left a b]) _)
            _ = (max a b) ^ m := by rw [← pow_add, Nat.add_sub_of_le hi']
      _ = ((m + 1 : ℕ) : ℝ) * (max a b) ^ m := by simp
  have hadd_pow : (b + δ) ^ m ≤ 2 ^ m * (b ^ m + δ ^ m) := by
    have hle : b + δ ≤ 2 * max b δ := by linarith [le_max_left b δ, le_max_right b δ]
    calc (b + δ) ^ m ≤ (2 * max b δ) ^ m := pow_le_pow_left₀ (by linarith) hle m
      _ = 2 ^ m * (max b δ) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (b ^ m + δ ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total b δ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (by linarith : 0 ≤ b) m]
          · rw [max_eq_left h]; linarith [pow_nonneg hδ0 m]
  have hbm : 1 ≤ b ^ m := one_le_pow₀ hb1
  calc |a ^ (m + 1) - b ^ (m + 1)|
      ≤ |a - b| * (((m + 1 : ℕ) : ℝ) * (max a b) ^ m) := hgeom
    _ ≤ δ * (((m + 1 : ℕ) : ℝ) * (b + δ) ^ m) := mul_le_mul hab
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [le_max_left a b]) hmax m)
          (Nat.cast_nonneg _)) (by positivity) hδ0
    _ ≤ δ * (((m + 1 : ℕ) : ℝ) * (2 ^ m * (b ^ m + δ ^ m))) := by gcongr
    _ = ((m + 1 : ℕ) : ℝ) * 2 ^ m * (δ * b ^ m + δ ^ (m + 1)) := by ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * 2 ^ m * (δ * b ^ m + δ ^ (m + 1) * b ^ m) := by
        gcongr; exact le_mul_of_one_le_right (pow_nonneg hδ0 _) hbm
    _ = ((m + 1 : ℕ) : ℝ) * 2 ^ m * (δ + δ ^ (m + 1)) * b ^ m := by ring

private lemma norm_commutator_truncWeight_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) (m : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    let W1 := potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ (m + 1))
    let W0 := potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ m)
    let Bm : ℝ := C₁ * ((m + 1 : ℕ) : ℝ) * 2 ^ m *
      ((∑' k : Fin d → ℤ, ‖k‖ ^ 1 * Real.exp (-c₁ * ‖k‖)) +
       (∑' k : Fin d → ℤ, ‖k‖ ^ (m + 1) * Real.exp (-c₁ * ‖k‖)))
    ‖W1 (longRangeHoppingOp A u) - longRangeHoppingOp A (W1 u)‖ ≤ Bm * ‖W0 u‖ := by
  intro W1 W0 Bm
  obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  let w1 : (Fin d → ℤ) → ℝ := fun n ↦ (1 + min ‖n‖ R) ^ (m + 1)
  let w0 : (Fin d → ℤ) → ℝ := fun n ↦ (1 + min ‖n‖ R) ^ m
  have hw0_pos (n : Fin d → ℤ) : 0 < w0 n := pow_pos (by linarith [le_min (norm_nonneg n) hR]) m
  let K : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
    fun n n' ↦ (((w1 n - w1 n') / w0 n' : ℝ) : ℂ) * A n n'
  have hK_bound (n n' : Fin d → ℤ) : ‖K n n'‖ ≤ C₁ * ((m + 1 : ℕ) : ℝ) * 2 ^ m *
      ((‖n - n'‖ ^ 1 + ‖n - n'‖ ^ (m + 1)) * Real.exp (-c₁ * ‖n - n'‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hw0_pos n')]
    have h1 := truncWeight_pow_sub_le m hR n n'
    have hdiv : |w1 n - w1 n'| / w0 n' ≤
        ((m + 1 : ℕ) : ℝ) * 2 ^ m * (‖n - n'‖ + ‖n - n'‖ ^ (m + 1)) :=
      (div_le_iff₀ (hw0_pos n')).2 h1
    calc |w1 n - w1 n'| / w0 n' * ‖A n n'‖
        ≤ (((m + 1 : ℕ) : ℝ) * 2 ^ m * (‖n - n'‖ + ‖n - n'‖ ^ (m + 1))) *
            (C₁ * Real.exp (-c₁ * ‖n - n'‖)) :=
          mul_le_mul hdiv (hdec n n') (norm_nonneg _) (by positivity)
      _ = C₁ * ((m + 1 : ℕ) : ℝ) * 2 ^ m *
            ((‖n - n'‖ ^ 1 + ‖n - n'‖ ^ (m + 1)) * Real.exp (-c₁ * ‖n - n'‖)) := by ring
  have hs1 := summable_norm_pow_mul_exp_neg_mul_norm (d := d) hc₁ 1
  have hsm := summable_norm_pow_mul_exp_neg_mul_norm (d := d) hc₁ (m + 1)
  have hK_schur : HasSchurBound K Bm := by
    rw [hasSchurBound_iff]
    let g : (Fin d → ℤ) → ℝ := fun k ↦ C₁ * ((m + 1 : ℕ) : ℝ) * 2 ^ m *
      (‖k‖ ^ 1 * Real.exp (-c₁ * ‖k‖) + ‖k‖ ^ (m + 1) * Real.exp (-c₁ * ‖k‖))
    have hg_sum : Summable g := (hs1.add hsm).mul_left _
    have hg_tsum : ∑' k, g k = Bm := by
      dsimp only [g, Bm]; rw [tsum_mul_left, hs1.tsum_add hsm]
    refine ⟨hg_tsum ▸ tsum_nonneg fun k ↦ by positivity, fun n ↦ ?_, fun n' ↦ ?_⟩
    · have hrow : Summable fun n' ↦ g (n - n') := (Equiv.subLeft n).summable_iff.2 hg_sum
      refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n' ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring)) hrow, ?_⟩
      calc ∑' n', ‖K n n'‖ ≤ ∑' n', g (n - n') := Summable.tsum_le_tsum
            (fun n' ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring))
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun n' ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring)) hrow) hrow
        _ = Bm := ((Equiv.subLeft n).tsum_eq g).trans hg_tsum
    · have hcol : Summable fun n ↦ g (n - n') := (Equiv.subRight n').summable_iff.2 hg_sum
      refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring)) hcol, ?_⟩
      calc ∑' n, ‖K n n'‖ ≤ ∑' n, g (n - n') := Summable.tsum_le_tsum
            (fun n ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring))
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun n ↦ (hK_bound n n').trans_eq (by dsimp only [g]; ring)) hcol) hcol
        _ = Bm := ((Equiv.subRight n').tsum_eq g).trans hg_tsum
  have hcomm_eq : W1 (longRangeHoppingOp A u) - longRangeHoppingOp A (W1 u) =
      longRangeHoppingOp K (W0 u) := by
    ext n
    rw [lp.coeFn_sub, Pi.sub_apply,
      potentialOp_apply_of_forall_abs_le (truncWeight_abs_le (m + 1) hR),
      longRangeHoppingOp_apply hA, longRangeHoppingOp_apply hA,
      longRangeHoppingOp_apply_of_hasSchurBound hK_schur, ← tsum_mul_left,
      ← (summable_longRangeKernel_mul hA u n |>.mul_left _).tsum_sub
        (summable_longRangeKernel_mul hA (W1 u) n)]
    refine tsum_congr fun n' ↦ ?_
    rw [potentialOp_apply_of_forall_abs_le (truncWeight_abs_le (m + 1) hR),
      potentialOp_apply_of_forall_abs_le (truncWeight_abs_le m hR)]
    dsimp only [K, w1, w0]
    have hne : ((1 + min ‖n'‖ R) ^ m : ℂ) ≠ 0 := by exact_mod_cast (hw0_pos n').ne'
    push_cast
    field_simp [hne]
  rw [hcomm_eq]
  exact ((longRangeHoppingOp K).le_opNorm (W0 u)).trans
    (mul_le_mul_of_nonneg_right (norm_longRangeHoppingOp_le_of_hasSchurBound hK_schur)
      (norm_nonneg _))

private lemma hasDerivAt_norm_sq_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℝ → H} {f' : H} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hinner : HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℂ) (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) t := by
    have h := (hf.hasFDerivAt.inner ℂ hf.hasFDerivAt).hasDerivAt
    simpa using h
  have hre : HasDerivAt (fun s ↦ (⟪f s, f s⟫_ℂ).re) (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hval : (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re = 2 * (⟪f t, f'⟫_ℂ).re := by
    rw [Complex.add_re, ← inner_conj_symm f' (f t), Complex.conj_re]; ring
  rw [hval] at hre
  exact hre.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simpa only [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) (f s)))

private lemma truncWeight_norm_bound {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) :
    ∀ m : ℕ, ∃ C > 0, ∀ (V : (Fin d → ℤ) → ℝ), BddAbove (Set.range fun n ↦ |V n|) →
      ∀ R : ℝ, 0 ≤ R → ∀ t : ℝ,
        ‖potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ m)
          ((longRangeOp A V).schrodingerGroup (isSelfAdjoint_longRangeOp hA V) t φ)‖ ≤
          C * (1 + |t|) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨‖φ‖ + 1, by positivity, fun V _hV R hR t ↦ ?_⟩
    set H := longRangeOp A V
    set hH := isSelfAdjoint_longRangeOp hA V
    set ψ : ℝ → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := fun s ↦ H.schrodingerGroup hH s φ
    have hW0 : potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ 0) (ψ t) = ψ t := by
      ext n; rw [potentialOp_apply_of_forall_abs_le (truncWeight_abs_le 0 hR)]; simp
    rw [hW0, pow_zero, mul_one, H.norm_schrodingerGroup_apply hH t φ]; linarith
  | succ m ih =>
    obtain ⟨Cm, hCm_pos, hCm⟩ := ih
    let Bm : ℝ := C₁ * ((m + 1 : ℕ) : ℝ) * 2 ^ m *
      ((∑' k : Fin d → ℤ, ‖k‖ ^ 1 * Real.exp (-c₁ * ‖k‖)) +
       (∑' k : Fin d → ℤ, ‖k‖ ^ (m + 1) * Real.exp (-c₁ * ‖k‖)))
    have hBm0 : 0 ≤ Bm := by
      have hC₁ : 0 ≤ C₁ := (isLongRangeKernel_iff.1 hA).1.le
      dsimp only [Bm]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₁ (Nat.cast_nonneg _)) (by positivity))
        (add_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity))
    refine ⟨(1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖ + 1 + Bm * Cm, by positivity,
      fun V hV R hR t ↦ ?_⟩
    set H := longRangeOp A V
    set hH := isSelfAdjoint_longRangeOp hA V
    set ψ : ℝ → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := fun s ↦ H.schrodingerGroup hH s φ
    let W1 := potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ (m + 1))
    let W0 := potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ m)
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (‖W1 (ψ s)‖ ^ 2 + 1)
    have hg_pos (s : ℝ) : 1 ≤ g s := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖W1 (ψ s)‖])
    have hg_deriv (s : ℝ) :
        HasDerivAt g (((⟪W1 (ψ s), -Complex.I • W1 (H (ψ s))⟫_ℂ).re) / g s) s := by
      have hψs : HasDerivAt ψ (-Complex.I • H (ψ s)) s :=
        H.hasDerivAt_schrodingerGroup hH φ s
      have hWψ : HasDerivAt (fun r ↦ W1 (ψ r)) (-Complex.I • W1 (H (ψ s))) s := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_smul] using
          (W1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hψs
      have hsq : HasDerivAt (fun r ↦ ‖W1 (ψ r)‖ ^ 2 + 1)
          (2 * (⟪W1 (ψ s), -Complex.I • W1 (H (ψ s))⟫_ℂ).re) s := by
        simpa using (hasDerivAt_norm_sq_complex hWψ).add_const (1 : ℝ)
      have hsqrt := hsq.sqrt (by positivity : ‖W1 (ψ s)‖ ^ 2 + 1 ≠ 0)
      convert hsqrt using 1
      have hne : g s ≠ 0 := by linarith [hg_pos s]
      dsimp only [g]; field_simp [hne]
    have hre_eq (s : ℝ) : (⟪W1 (ψ s), -Complex.I • W1 (H (ψ s))⟫_ℂ).re =
        (⟪W1 (ψ s), W1 (longRangeHoppingOp A (ψ s)) -
          longRangeHoppingOp A (W1 (ψ s))⟫_ℂ).im := by
      have hre_negI (x y : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
          (⟪x, -Complex.I • y⟫_ℂ).re = (⟪x, y⟫_ℂ).im := by
        rw [inner_smul_right, neg_mul, Complex.neg_re, Complex.I_mul_re]; ring
      have hcommV : W1 (potentialOp V (ψ s)) = potentialOp V (W1 (ψ s)) := by
        ext n
        rw [potentialOp_apply_of_forall_abs_le (truncWeight_abs_le (m + 1) hR),
          potentialOp_apply hV, potentialOp_apply hV,
          potentialOp_apply_of_forall_abs_le (truncWeight_abs_le (m + 1) hR)]
        ring
      have him_sa (T : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
          (hT : IsSelfAdjoint T) (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
          (⟪x, T x⟫_ℂ).im = 0 := by
        have hsym : ⟪x, T x⟫_ℂ = starRingEnd ℂ ⟪x, T x⟫_ℂ := by
          rw [inner_conj_symm]
          exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) x x).symm
        have h2 := congrArg Complex.im hsym
        rw [Complex.conj_im] at h2; linarith
      have hH_add : H (ψ s) = longRangeHoppingOp A (ψ s) + potentialOp V (ψ s) := by
        dsimp only [H]; rw [longRangeOp_def, add_apply]
      rw [hre_negI, hH_add, map_add, inner_add_right, Complex.add_im, hcommV,
        him_sa (potentialOp V) (isSelfAdjoint_potentialOp V), add_zero, inner_sub_right,
        Complex.sub_im, him_sa (longRangeHoppingOp A) (isSelfAdjoint_longRangeHoppingOp hA),
        sub_zero]
    have hderiv_le (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
        ‖((⟪W1 (ψ s), -Complex.I • W1 (H (ψ s))⟫_ℂ).re) / g s‖ ≤
          Bm * Cm * (1 + |t|) ^ m := by
      have habs_s : |s| ≤ |t| := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hg_abs : |g s| = g s := abs_of_pos (by linarith [hg_pos s])
      rw [hre_eq s, Real.norm_eq_abs, abs_div, hg_abs]
      have hcs : |(⟪W1 (ψ s), W1 (longRangeHoppingOp A (ψ s)) -
            longRangeHoppingOp A (W1 (ψ s))⟫_ℂ).im| ≤
          ‖W1 (ψ s)‖ * ‖W1 (longRangeHoppingOp A (ψ s)) - longRangeHoppingOp A (W1 (ψ s))‖ :=
        (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
      have hWg : ‖W1 (ψ s)‖ ≤ g s := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hcomm := norm_commutator_truncWeight_le hA m hR (ψ s)
      have hW0_le : ‖W0 (ψ s)‖ ≤ Cm * (1 + |t|) ^ m :=
        (hCm V hV R hR s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) m) hCm_pos.le)
      calc |(⟪W1 (ψ s), W1 (longRangeHoppingOp A (ψ s)) -
              longRangeHoppingOp A (W1 (ψ s))⟫_ℂ).im| / g s
          ≤ (g s * (Bm * (Cm * (1 + |t|) ^ m))) / g s := by
            gcongr
            exact hcs.trans (mul_le_mul hWg (hcomm.trans
              (mul_le_mul_of_nonneg_left hW0_le hBm0)) (norm_nonneg _) (by linarith [hg_pos s]))
        _ = Bm * Cm * (1 + |t|) ^ m := by
            have hne : g s ≠ 0 := by linarith [hg_pos s]
            field_simp [hne]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) hderiv_le (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    have hg0 : g 0 ≤ (1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖ + 1 := by
      have hW1_0 : ‖W1 (ψ 0)‖ ≤ (1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖ := by
        have hψ0 : ψ 0 = φ := by simp [ψ]
        rw [hψ0]
        refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        calc ∑ n ∈ s, ‖W1 φ n‖ ^ 2
            ≤ ∑ n ∈ s, ((1 + (M_φ : ℝ)) ^ (m + 1)) ^ 2 * ‖φ n‖ ^ 2 := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [potentialOp_apply_of_forall_abs_le (truncWeight_abs_le (m + 1) hR), norm_mul,
                Complex.norm_real, Real.norm_eq_abs, mul_pow]
              by_cases hn : n ∈ latticeBox d M_φ
              · have hnorm : ‖n‖ ≤ (M_φ : ℝ) := mem_latticeBox_iff_norm_le.1 hn
                have hw_le : |(1 + min ‖n‖ R) ^ (m + 1)| ≤ (1 + (M_φ : ℝ)) ^ (m + 1) := by
                  rw [abs_of_nonneg (pow_nonneg (by linarith [le_min (norm_nonneg n) hR]) _)]
                  exact pow_le_pow_left₀ (by linarith [le_min (norm_nonneg n) hR])
                    (by linarith [min_le_left ‖n‖ R]) _
                gcongr
              · rw [hφ n hn, norm_zero]; simp
          _ = ((1 + (M_φ : ℝ)) ^ (m + 1)) ^ 2 * ∑ n ∈ s, ‖φ n‖ ^ 2 := (Finset.mul_sum ..).symm
          _ ≤ ((1 + (M_φ : ℝ)) ^ (m + 1)) ^ 2 * ‖φ‖ ^ 2 := by
              gcongr
              exact ((summable_lp_norm_sq φ).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq
                (tsum_lp_norm_sq φ)
          _ = ((1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖) ^ 2 := (mul_pow ..).symm
      calc g 0 ≤ Real.sqrt ((‖W1 (ψ 0)‖ + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (W1 (ψ 0))])
        _ = ‖W1 (ψ 0)‖ + 1 := Real.sqrt_sq (by positivity)
        _ ≤ (1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖ + 1 := by linarith
    have hgt : ‖W1 (ψ t)‖ ≤ g t := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
    have h1t : 1 ≤ (1 + |t|) ^ (m + 1) := one_le_pow₀ (by linarith [abs_nonneg t])
    have h1tm : |t| * (1 + |t|) ^ m ≤ (1 + |t|) ^ (m + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ 1 + |t|) m]
    have hgt_le : g t ≤ g 0 + Bm * Cm * (1 + |t|) ^ m * |t| := by linarith [(abs_le.1 hmvt).2]
    nlinarith [hgt, hgt_le, hg0, h1t, h1tm,
      mul_nonneg hBm0 hCm_pos.le,
      show (0 : ℝ) ≤ (1 + (M_φ : ℝ)) ^ (m + 1) * ‖φ‖ + 1 by positivity]

private lemma summable_pow_two_mul_positionMoment {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) (m : ℕ) :
    ∃ C > 0, ∀ (V : (Fin d → ℤ) → ℝ), BddAbove (Set.range fun n ↦ |V n|) →
      ∀ t : ℝ,
        Summable (fun n : Fin d → ℤ ↦
          ‖n‖ ^ (2 * m) * ‖((longRangeOp A V).schrodingerGroup
            (isSelfAdjoint_longRangeOp hA V) t φ) n‖ ^ 2) ∧
        (∑' n : Fin d → ℤ, ‖n‖ ^ (2 * m) * ‖((longRangeOp A V).schrodingerGroup
          (isSelfAdjoint_longRangeOp hA V) t φ) n‖ ^ 2) ≤ C * (1 + |t|) ^ (2 * m) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := truncWeight_norm_bound hA hφ m
  refine ⟨Cm ^ 2, sq_pos_of_pos hCm_pos, fun V hV t ↦ ?_⟩
  set ψt := (longRangeOp A V).schrodingerGroup (isSelfAdjoint_longRangeOp hA V) t φ
  have hfin (s : Finset (Fin d → ℤ)) :
      ∑ n ∈ s, ‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2 ≤ Cm ^ 2 * (1 + |t|) ^ (2 * m) := by
    let R : ℝ := ∑ n ∈ s, ‖n‖
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let W := potentialOp (fun n : Fin d → ℤ ↦ (1 + min ‖n‖ R) ^ m)
    have hW_le : ‖W ψt‖ ^ 2 ≤ Cm ^ 2 * (1 + |t|) ^ (2 * m) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hCm V hV R hR t) 2
      simpa only [mul_pow, ← pow_mul, mul_comm m 2] using h1
    calc ∑ n ∈ s, ‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2
        ≤ ∑ n ∈ s, ‖W ψt n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [potentialOp_apply_of_forall_abs_le (truncWeight_abs_le m hR), norm_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow,
            abs_of_nonneg (pow_nonneg (by linarith [le_min (norm_nonneg n) hR]) m),
            ← pow_mul, mul_comm m 2]
          have hle : ‖n‖ ≤ R :=
            Finset.single_le_sum (f := fun x : Fin d → ℤ ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hn
          rw [min_eq_left hle]
          gcongr
          linarith
      _ ≤ ∑' n, ‖W ψt n‖ ^ 2 := (summable_lp_norm_sq (W ψt)).sum_le_tsum s fun _ _ ↦ sq_nonneg _
      _ = ‖W ψt‖ ^ 2 := tsum_lp_norm_sq (W ψt)
      _ ≤ Cm ^ 2 * (1 + |t|) ^ (2 * m) := hW_le
  have hsum : Summable fun n : Fin d → ℤ ↦ ‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Unconditional summability of the `p`-th position moment** for `longRangeOp A V` and any
compactly supported initial state `φ` (`0 < p`). -/
theorem summable_positionMoment_of_longRangeOp {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Summable fun n : Fin d → ℤ ↦
      ‖n‖ ^ p * ‖((longRangeOp A V).schrodingerGroup
        (isSelfAdjoint_longRangeOp hA V) t φ) n‖ ^ 2 := by
  let m : ℕ := Nat.ceil (p / 2)
  have hpm : p ≤ (2 * m : ℕ) := by
    have h1 : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
    push_cast; linarith
  obtain ⟨_, _, hsum⟩ := summable_pow_two_mul_positionMoment hA hφ m
  set ψt := (longRangeOp A V).schrodingerGroup (isSelfAdjoint_longRangeOp hA V) t φ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_lp_norm_sq ψt).add (hsum V hV t).1)
  have hnp : ‖n‖ ^ p ≤ 1 + ‖n‖ ^ (2 * m) := by
    rcases le_total ‖n‖ 1 with h1 | h1
    · linarith [Real.rpow_le_one (norm_nonneg n) h1 hp.le, pow_nonneg (norm_nonneg n) (2 * m)]
    · have h2 := Real.rpow_le_rpow_of_exponent_le h1 hpm
      rw [Real.rpow_natCast] at h2; linarith
  calc ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤ (1 + ‖n‖ ^ (2 * m)) * ‖ψt n‖ ^ 2 := by gcongr
    _ = ‖ψt n‖ ^ 2 + ‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2 := by ring

/-- **Uniform unconditional ballistic upper bound**: for `H = longRangeOp A V`, compactly
supported `φ`, and `p > 0`, there exists `C_ball > 0` independent of `V` such that
`positionMoment H hH p φ t ≤ C_ball * (1 + |t|) ^ p` for every bounded potential `V` and
`t : ℝ`. -/
theorem exists_ballistic_bound_positionMoment_uniform {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {p : ℝ} (hp : 0 < p) :
    ∃ C_ball > 0, ∀ (V : (Fin d → ℤ) → ℝ), BddAbove (Set.range fun n ↦ |V n|) →
      ∀ t : ℝ, positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ t ≤
        C_ball * (1 + |t|) ^ p := by
  let m : ℕ := Nat.ceil (p / 2)
  have hpm : p ≤ (2 * m : ℕ) := by
    have h1 : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
    push_cast; linarith
  obtain ⟨Cm, hCm_pos, hCm⟩ := summable_pow_two_mul_positionMoment hA hφ m
  refine ⟨‖φ‖ ^ 2 + Cm, by positivity, fun V hV t ↦ ?_⟩
  set ψt := (longRangeOp A V).schrodingerGroup (isSelfAdjoint_longRangeOp hA V) t φ
  set L : ℝ := 1 + |t|
  have hL : 0 < L := by positivity
  have hle_pt (n : Fin d → ℤ) : ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤
      L ^ p * ‖ψt n‖ ^ 2 + L ^ (p - ((2 * m : ℕ) : ℝ)) * (‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2) := by
    have hx : (‖n‖ / L) ^ p ≤ 1 + (‖n‖ / L) ^ (2 * m) := by
      rcases le_total (‖n‖ / L) 1 with h1 | h1
      · linarith [Real.rpow_le_one (div_nonneg (norm_nonneg n) hL.le) h1 hp.le,
          pow_nonneg (div_nonneg (norm_nonneg n) hL.le) (2 * m)]
      · have h2 := Real.rpow_le_rpow_of_exponent_le h1 hpm
        rw [Real.rpow_natCast] at h2; linarith
    have hmul := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hL.le p)
    have hL_eq1 : L ^ p * (‖n‖ / L) ^ p = ‖n‖ ^ p := by
      rw [Real.div_rpow (norm_nonneg n) hL.le]; field_simp [(Real.rpow_pos_of_pos hL p).ne']
    have hL_eq2 : L ^ p * (‖n‖ / L) ^ (2 * m) = L ^ (p - ((2 * m : ℕ) : ℝ)) * ‖n‖ ^ (2 * m) := by
      rw [div_pow, Real.rpow_sub hL, Real.rpow_natCast]; ring
    rw [hL_eq1, mul_add, mul_one, hL_eq2] at hmul
    calc ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤ (L ^ p + L ^ (p - ((2 * m : ℕ) : ℝ)) * ‖n‖ ^ (2 * m)) *
          ‖ψt n‖ ^ 2 := by gcongr
      _ = L ^ p * ‖ψt n‖ ^ 2 + L ^ (p - ((2 * m : ℕ) : ℝ)) * (‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2) := by
          ring
  have hs_rhs : Summable fun n : Fin d → ℤ ↦
      L ^ p * ‖ψt n‖ ^ 2 + L ^ (p - ((2 * m : ℕ) : ℝ)) * (‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2) :=
    ((summable_lp_norm_sq ψt).mul_left _).add ((hCm V hV t).1.mul_left _)
  rw [positionMoment_def]
  calc ∑' n : Fin d → ℤ, ‖n‖ ^ p * ‖ψt n‖ ^ 2
      ≤ ∑' n : Fin d → ℤ, (L ^ p * ‖ψt n‖ ^ 2 +
          L ^ (p - ((2 * m : ℕ) : ℝ)) * (‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2)) :=
        Summable.tsum_le_tsum hle_pt (summable_positionMoment_of_longRangeOp hA hV hφ hp t) hs_rhs
    _ = L ^ p * (∑' n, ‖ψt n‖ ^ 2) +
          L ^ (p - ((2 * m : ℕ) : ℝ)) * (∑' n, ‖n‖ ^ (2 * m) * ‖ψt n‖ ^ 2) := by
        rw [((summable_lp_norm_sq ψt).mul_left _).tsum_add ((hCm V hV t).1.mul_left _),
          tsum_mul_left, tsum_mul_left]
    _ ≤ L ^ p * ‖φ‖ ^ 2 + L ^ (p - ((2 * m : ℕ) : ℝ)) * (Cm * L ^ (2 * m)) := by
        rw [tsum_lp_norm_sq, (longRangeOp A V).norm_schrodingerGroup_apply
          (isSelfAdjoint_longRangeOp hA V) t φ]
        gcongr
        exact (hCm V hV t).2
    _ = (‖φ‖ ^ 2 + Cm) * L ^ p := by
        have hpow : L ^ (p - ((2 * m : ℕ) : ℝ)) * L ^ (2 * m) = L ^ p := by
          rw [← Real.rpow_natCast L (2 * m), ← Real.rpow_add hL, sub_add_cancel]
        calc L ^ p * ‖φ‖ ^ 2 + L ^ (p - ((2 * m : ℕ) : ℝ)) * (Cm * L ^ (2 * m))
            = L ^ p * ‖φ‖ ^ 2 + Cm * (L ^ (p - ((2 * m : ℕ) : ℝ)) * L ^ (2 * m)) := by ring
          _ = (‖φ‖ ^ 2 + Cm) * L ^ p := by rw [hpow]; ring

/-- **Unconditional ballistic upper bound**: for `H = longRangeOp A V`, compactly supported `φ`,
and `p > 0`, there exists `C_ball > 0` such that
`positionMoment H hH p φ t ≤ C_ball * (1 + |t|) ^ p` for all `t : ℝ`. -/
theorem exists_ballistic_bound_positionMoment {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {p : ℝ} (hp : 0 < p) :
    ∃ C_ball > 0, ∀ t : ℝ,
      positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ t ≤
        C_ball * (1 + |t|) ^ p := by
  obtain ⟨C_ball, hC, h⟩ := exists_ballistic_bound_positionMoment_uniform hA hφ hp
  exact ⟨C_ball, hC, h V hV⟩

/-- Continuity of `t ↦ positionMoment (longRangeOp A V) hH p φ t` for compactly supported `φ`
and `p > 0`. -/
theorem continuous_positionMoment_of_longRangeOp {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {p : ℝ} (hp : 0 < p) :
    Continuous (positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ) := by
  set H := longRangeOp A V
  set hH := isSelfAdjoint_longRangeOp hA V
  set ψ : ℝ → lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := fun t ↦ H.schrodingerGroup hH t φ
  let m : ℕ := Nat.ceil ((p + 2) / 2)
  have hpm : p + 2 ≤ (2 * m : ℕ) := by
    have h1 : (p + 2) / 2 ≤ (m : ℝ) := Nat.le_ceil ((p + 2) / 2)
    push_cast; linarith
  obtain ⟨Cm, hCm_pos, hCm⟩ := summable_pow_two_mul_positionMoment hA hφ m
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set B : ℝ := Cm * (1 + (|t₀| + 1)) ^ (2 * m)
  have hB_pos : 0 < B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (Real.sqrt (3 * B / ε)))
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_bound : B / (N : ℝ) ^ 2 < ε / 3 := by
    have hlt : Real.sqrt (3 * B / ε) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hsq : 3 * B / ε < (N : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    rw [div_lt_iff₀ hε] at hsq
    linarith
  let boxC : Set (Fin d → ℤ) := (latticeBox d N : Set (Fin d → ℤ))ᶜ
  have htail (s : ℝ) (hs : |s - t₀| < 1) :
      |positionMoment H hH p φ s -
        ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2| < ε / 3 := by
    have hsum_s : Summable fun n : Fin d → ℤ ↦ ‖n‖ ^ p * ‖ψ s n‖ ^ 2 :=
      summable_positionMoment_of_longRangeOp hA hV hφ hp s
    have habs_s : |s| ≤ |t₀| + 1 := by
      have h1 : |s| - |t₀| ≤ |s - t₀| := abs_sub_abs_le_abs_sub s t₀
      linarith
    have hsplit : positionMoment H hH p φ s - ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2 =
        ∑' n : boxC, ‖n.1‖ ^ p * ‖ψ s n.1‖ ^ 2 := by
      rw [positionMoment_def]
      exact (eq_sub_of_add_eq' (hsum_s.sum_add_tsum_compl (s := latticeBox d N))).symm
    rw [hsplit, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hdom (n : boxC) :
        ‖n.1‖ ^ p * ‖ψ s n.1‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * (‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2) := by
      have hn_not : n.1 ∉ latticeBox d N := fun h ↦ n.2 (Finset.mem_coe.2 h)
      have hNlt : (N : ℝ) < ‖n.1‖ := not_le.1 (mt mem_latticeBox_iff_norm_le.2 hn_not)
      have hn1 : 1 ≤ ‖n.1‖ := by linarith
      have h1 : ‖n.1‖ ^ (p + 2) ≤ ‖n.1‖ ^ (2 * m) := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 hpm
      have h2 : (N : ℝ) ^ 2 * ‖n.1‖ ^ p ≤ ‖n.1‖ ^ (p + 2) := by
        rw [Real.rpow_add (by linarith), Real.rpow_two, mul_comm]
        gcongr
      have h3 : ‖n.1‖ ^ p ≤ ((N : ℝ) ^ 2)⁻¹ * ‖n.1‖ ^ (2 * m) := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      calc ‖n.1‖ ^ p * ‖ψ s n.1‖ ^ 2
          ≤ (((N : ℝ) ^ 2)⁻¹ * ‖n.1‖ ^ (2 * m)) * ‖ψ s n.1‖ ^ 2 := by gcongr
        _ = ((N : ℝ) ^ 2)⁻¹ * (‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2) := by ring
    have hsub_sum : Summable fun n : boxC ↦ ‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2 :=
      (hCm V hV s).1.subtype _
    have htsum_le : (∑' n : boxC, ‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2) ≤ B := by
      have h1 := (hCm V hV s).1.tsum_subtype_le _ boxC (fun _ ↦ by positivity)
      exact h1.trans ((hCm V hV s).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hCm_pos.le))
    calc ∑' n : boxC, ‖n.1‖ ^ p * ‖ψ s n.1‖ ^ 2
        ≤ ∑' n : boxC, ((N : ℝ) ^ 2)⁻¹ * (‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2) :=
          Summable.tsum_le_tsum hdom (hsum_s.subtype _) (hsub_sum.mul_left _)
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑' n : boxC, ‖n.1‖ ^ (2 * m) * ‖ψ s n.1‖ ^ 2 := tsum_mul_left
      _ ≤ B / (N : ℝ) ^ 2 := by rw [div_eq_inv_mul]; gcongr
      _ < ε / 3 := hN_bound
  have hfin_cont : Continuous fun s : ℝ ↦ ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2 := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    have hcoord : Continuous fun s : ℝ ↦ ψ s n :=
      (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 n).continuous.comp
        (H.continuous_schrodingerGroup_apply hH φ)
    exact continuous_const.mul (hcoord.norm.pow 2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hfin_cont.continuousAt (ε / 3) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs1 : |s - t₀| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsδ : dist s t₀ < δ := by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _)
  have hfin_diff : |∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2 -
      ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ t₀ n‖ ^ 2| < ε / 3 := by
    simpa only [Real.dist_eq] using hδ hsδ
  have ht1 := htail s hs1
  have ht0 := htail t₀ (by simp)
  linarith [abs_sub_le (positionMoment H hH p φ s) (∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2)
      (positionMoment H hH p φ t₀),
    abs_sub_le (∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ s n‖ ^ 2)
      (∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ t₀ n‖ ^ 2) (positionMoment H hH p φ t₀),
    abs_sub_comm (positionMoment H hH p φ t₀) (∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψ t₀ n‖ ^ 2)]

/-- **Explicit integrability guard for `timeAvgPositionMoment`**: for `H = longRangeOp A V`,
compactly supported `φ`, `p > 0`, and every `T > 0`, the Laplace integrand
`t ↦ exp (-2 * t / T) * positionMoment H hH p φ t` is integrable on `(0, ∞)`. -/
theorem integrableOn_timeAvgPositionMoment_of_longRangeOp {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {p : ℝ} (hp : 0 < p) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t / T) *
      positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ t)
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C_ball, _, hball⟩ := exists_ballistic_bound_positionMoment hA hV hφ hp
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-2 * t / T) *
      positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ t) (Set.Ici 0) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const T)).mul
      (continuous_positionMoment_of_longRangeOp hA hV hφ hp)).continuousOn
  refine integrable_of_isBigO_exp_neg (a := 0) (b := 1 / T) (div_pos zero_lt_one hT) hcont ?_
  have hpow : (fun t : ℝ ↦ (1 + t) ^ p) =o[atTop] (fun t : ℝ ↦ Real.exp (t / T)) := by
    have h1 := (isLittleO_rpow_exp_atTop p).comp_tendsto
      (tendsto_id.const_mul_atTop (div_pos zero_lt_one hT))
    have h2 : (fun t : ℝ ↦ (1 + t) ^ p) =O[atTop] (fun t : ℝ ↦ ((1 / T) * t) ^ p) := by
      refine Asymptotics.IsBigO.of_bound ((2 * T) ^ p) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) p),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) p),
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp.le
      have hEq : 2 * T * ((1 / T) * t) = 2 * t := by field_simp [hT.ne']
      linarith
    exact (h2.trans_isLittleO h1).congr_right fun t ↦ by
      simp only [Function.comp_def, id_eq]; congr 1; ring
  have hbig : (fun t : ℝ ↦ positionMoment (longRangeOp A V)
      (isSelfAdjoint_longRangeOp hA V) p φ t) =O[atTop] (fun t : ℝ ↦ Real.exp (t / T)) := by
    have h1 : (fun t : ℝ ↦ positionMoment (longRangeOp A V)
        (isSelfAdjoint_longRangeOp hA V) p φ t) =O[atTop] (fun t : ℝ ↦ (1 + t) ^ p) := by
      refine Asymptotics.IsBigO.of_bound C_ball ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) p)]
      simpa only [abs_of_nonneg ht] using hball t
    exact h1.trans hpow.isBigO
  exact ((Asymptotics.isBigO_refl (fun t : ℝ ↦ Real.exp (-2 * t / T)) atTop).mul hbig).congr_right
    fun t ↦ by rw [← Real.exp_add]; congr 1; ring

/-! ### 3. Non-Vacuity Witnesses -/

private lemma schrodingerGroup_longRangeOp_zero_eq_one (d : ℕ) (t : ℝ) :
    (longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0)).schrodingerGroup
      (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0)) t = 1 := by
  have hHop : longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0) = 0 := by
    ext u n
    rw [longRangeOp_apply (isLongRangeKernel_zero d) ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩]
    simp
  rw [ContinuousLinearMap.schrodingerGroup_eq_exp, hHop, smul_zero, NormedSpace.exp_zero]

/-- Witness: for `A = 0`, `V = 0`, and `φ = lp.single 2 0 1`, the `p`-th position moment is
identically `0` for every `p > 0` and every `t : ℝ`. -/
theorem positionMoment_zero_single_zero (d : ℕ) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    positionMoment (longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0))
      (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0))
      p (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 1) t = 0 := by
  classical
  rw [positionMoment_def, schrodingerGroup_longRangeOp_zero_eq_one, one_apply_eq_self]
  have hzero (n : Fin d → ℤ) :
      ‖n‖ ^ p * ‖(lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 (1 : ℂ)) n‖ ^ 2 = 0 := by
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow hp.ne']
    · simp [hn]
  simp_rw [hzero]
  exact tsum_zero

/-- Witness: for `A = 0`, `V = 0`, and `φ = lp.single 2 0 1`, the Laplace time-averaged `p`-th
position moment is `0` for every `p > 0` and `T : ℝ`. -/
theorem timeAvgPositionMoment_zero_single_zero (d : ℕ) {p : ℝ} (hp : 0 < p) (T : ℝ) :
    timeAvgPositionMoment (longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0))
      (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0))
      p (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 0 1) T = 0 := by
  simp [timeAvgPositionMoment_def, positionMoment_zero_single_zero d hp]

/-- Strictly positive `[Nontrivial]` witness (`[NeZero d]`): for `A = 0`, `V = 0`, and the unit
state `φ = lp.single 2 (fun _ ↦ 1) 1`, `positionMoment` equals `1` for every `p : ℝ` and `t : ℝ`.
-/
theorem positionMoment_zero_single_one {d : ℕ} [NeZero d] (p t : ℝ) :
    positionMoment (longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0))
      (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0))
      p (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (fun _ ↦ 1) 1) t = 1 := by
  classical
  let e₁ : Fin d → ℤ := fun _ ↦ 1
  have he₁_norm : ‖e₁‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have hmem : e₁ ∈ latticeBox d 1 := mem_latticeBox_iff.2 fun _ ↦ by simp [e₁]
      simpa using mem_latticeBox_iff_norm_le.1 hmem
    · have hle := norm_le_pi_norm e₁ ⟨0, NeZero.pos d⟩
      simpa only [e₁, Int.norm_eq_abs, abs_one, Int.cast_one] using hle
  rw [positionMoment_def, schrodingerGroup_longRangeOp_zero_eq_one, one_apply_eq_self]
  have hfn : (fun n : Fin d → ℤ ↦
      ‖n‖ ^ p * ‖(lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 e₁ (1 : ℂ)) n‖ ^ 2) =
      fun n ↦ if n = e₁ then (1 : ℝ) else 0 := by
    ext n
    by_cases hn : n = e₁
    · subst hn; simp [he₁_norm]
    · simp [hn]
  rw [hfn, tsum_ite_eq]

/-- Strictly positive `[Nontrivial]` witness (`[NeZero d]`): for `A = 0`, `V = 0`, and the unit
state `φ = lp.single 2 (fun _ ↦ 1) 1`, `timeAvgPositionMoment` equals `1` for every `p : ℝ` and
`T > 0`. -/
theorem timeAvgPositionMoment_zero_single_one {d : ℕ} [NeZero d] (p : ℝ) {T : ℝ} (hT : 0 < T) :
    timeAvgPositionMoment (longRangeOp (fun _ _ : Fin d → ℤ ↦ (0 : ℂ)) (fun _ ↦ 0))
      (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0))
      p (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (fun _ ↦ 1) 1) T = 1 := by
  let b : ℝ := 2 / T
  have hb : 0 < b := div_pos zero_lt_two hT
  rw [timeAvgPositionMoment_def]
  simp_rw [positionMoment_zero_single_one p, mul_one]
  have hexp_eq : (fun t : ℝ ↦ Real.exp (-2 * t / T)) = fun t : ℝ ↦ Real.exp (-b * t) := by
    ext t; dsimp only [b]; congr 1; ring
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-b * x) / b) atTop (𝓝 (-0 / b)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hb))).neg
      |>.div_const b
  have hint : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t) = (-0 / b) - (-Real.exp (-b * 0) / b) :=
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ ↦ by simpa [hb.ne'] using ((hasDerivAt_id x).const_mul b).neg.exp.neg.div_const b)
      (fun _ _ ↦ (Real.exp_pos _).le) hlim
  rw [hexp_eq, hint]
  dsimp only [b]
  rw [mul_zero, Real.exp_zero]
  field_simp [hT.ne']
  norm_num

end Dynamics
