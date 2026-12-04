module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Regularized Bessel Multipliers and Iterated Commutators on Schwartz Space

This module provides the first half of the (under standard Lean axioms) harmonic-analysis engine for
Kohn's
subelliptic commutator proof of Hörmander's sum-of-squares hypoellipticity theorem:

1. **Multiplier derivative bounds** (`MultiplierBound`) and **regularized Bessel weights**
   `besselRegWeight s M τ ξ = ⟨ξ⟩^s (1 + τ² ‖ξ‖²)^{-M/2}` for `τ ∈ [0, 1]`, with uniform
   symbol derivative bounds `‖D^k m(ξ)‖ ≤ C ⟨ξ⟩^{s - k}` independent of `τ ∈ [0, 1]`, as well
   as fixed-`τ > 0` smoothing of order `s - M`.
2. **Iterated multiplication commutators** `iterCommSchwartz m k f` on `𝓢(E, ℂ)`, their
   recursive Fourier representation `iterCommFourier`, parametric continuity, and the exact
   Fourier identity `𝓕 (iterCommSchwartz m k f u) ξ = iterCommFourier k m f (𝓕 u) ξ`.
-/

public section

noncomputable section

universe u

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff Topology

namespace Hormander

/-! ### Section 1: Multiplier derivative bounds and regularized Bessel weights -/

section MultiplierAlgebra

variable {E : Type u} [NormedAddCommGroup E]

/-- The regularized Bessel weight `⟨ξ⟩^s (1 + τ² ‖ξ‖²)^{-M/2}` on `E`.
At `τ = 0` this is the exact Bessel potential weight `⟨ξ⟩^s`; for `τ ∈ (0, 1]` it satisfies
uniform `S^s` derivative bounds independent of `τ` and decays like `⟨ξ⟩^{s - M}` for fixed `τ`. -/
@[expose] def besselRegWeight (s : ℝ) (M : ℕ) (τ : ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ)

theorem besselRegWeight_def (s : ℝ) (M : ℕ) (τ : ℝ) (ξ : E) :
    besselRegWeight s M τ ξ =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) := rfl

@[simp]
theorem besselRegWeight_zero_tau (s : ℝ) (M : ℕ) (ξ : E) :
    besselRegWeight s M 0 ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
  simp [besselRegWeight]

theorem besselRegWeight_neg (s : ℝ) (M : ℕ) (τ : ℝ) (ξ : E) :
    besselRegWeight s M τ (-ξ) = besselRegWeight s M τ ξ := by
  simp [besselRegWeight]

theorem besselRegWeight_mul_besselWeight (s₁ s₂ : ℝ) (M : ℕ) (τ : ℝ) (ξ : E) :
    (((1 + ‖ξ‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ) * besselRegWeight s₂ M τ ξ =
      besselRegWeight (s₁ + s₂) M τ ξ := by
  simp only [besselRegWeight, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  ring_nf

end MultiplierAlgebra

section MultiplierBounds

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar frequency multiplier `m : E → ℂ` satisfies a `k`-th order symbol bound of order `s`
with constant `C` if it has temperate growth and `‖D^k m(ξ)‖ ≤ C ⟨ξ⟩^{s - k}` for all `ξ`. -/
structure MultiplierBound (m : E → ℂ) (s : ℝ) (k : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  hasTemperateGrowth : m.HasTemperateGrowth
  deriv_le : ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2)

private lemma one_add_tau_sq_norm_sq_eq (τ : ℝ) (ξ : E) :
    1 + τ ^ 2 * ‖ξ‖ ^ 2 = 1 + ‖τ • ξ‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end MultiplierBounds

section MultiplierSmooth

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasTemperateGrowth_one_add_tau_sq_rpow (M : ℕ) (τ : ℝ) :
    (fun ξ : E ↦ (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)).HasTemperateGrowth := by
  have hpow : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)).HasTemperateGrowth := by fun_prop
  have hcomp : (fun ξ : E ↦ (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)) =
      (fun η : E ↦ (1 + ‖η‖ ^ 2) ^ (-(M : ℝ) / 2)) ∘ (τ • ContinuousLinearMap.id ℝ E) := by
    ext ξ
    simp [one_add_tau_sq_norm_sq_eq]
  rw [hcomp]
  exact hpow.comp (τ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth

theorem besselRegWeight_hasTemperateGrowth (s : ℝ) (M : ℕ) (τ : ℝ) :
    (besselRegWeight (E := E) s M τ).HasTemperateGrowth := by
  have h1 : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by fun_prop
  have h2 := hasTemperateGrowth_one_add_tau_sq_rpow (E := E) M τ
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (h1.mul h2)

/-- Uniform derivative bounds for `(1 + τ² ‖ξ‖²)^{-M/2}` over all `τ ∈ [0, 1]`. -/
private lemma exists_norm_iteratedFDeriv_regFactor_le (M k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + τ ^ 2 * ‖x‖ ^ 2) ^ (-(M : ℝ) / 2)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E)
    (-(M : ℝ) / 2) k
  refine ⟨max C₀ 1, by positivity, fun τ hτ ξ ↦ ?_⟩
  set g : E →L[ℝ] E := τ • ContinuousLinearMap.id ℝ E
  set f : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(M : ℝ) / 2)
  have hf : ContDiff ℝ k f :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
  have hcomp : (fun x : E ↦ (1 + τ ^ 2 * ‖x‖ ^ 2) ^ (-(M : ℝ) / 2)) = f ∘ g := by
    ext x
    simp [f, g, one_add_tau_sq_norm_sq_eq]
  rw [hcomp, g.iteratedFDeriv_comp_right hf ξ le_rfl]
  have hgnorm : ‖g‖ ≤ τ := by
    calc ‖g‖ = ‖τ‖ * ‖ContinuousLinearMap.id ℝ E‖ := norm_smul τ _
      _ ≤ ‖τ‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = τ := by rw [mul_one, Real.norm_of_nonneg hτ.1]
  have hstep1 : ‖(iteratedFDeriv ℝ k f (g ξ)).compContinuousLinearMap (fun _ ↦ g)‖ ≤
      max C₀ 1 * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2 - k / 2) * τ ^ k := by
    calc ‖(iteratedFDeriv ℝ k f (g ξ)).compContinuousLinearMap (fun _ ↦ g)‖
        ≤ ‖iteratedFDeriv ℝ k f (g ξ)‖ * ∏ _ : Fin k, ‖g‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k f (g ξ)‖ * ‖g‖ ^ k := by simp
      _ ≤ (max C₀ 1 * (1 + ‖g ξ‖ ^ 2) ^ (-(M : ℝ) / 2 - k / 2)) * τ ^ k := by
          gcongr
          exact (hC₀ (g ξ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = max C₀ 1 * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2 - k / 2) * τ ^ k := by
          simp [g, one_add_tau_sq_norm_sq_eq]
  refine hstep1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases hτ.1.eq_or_lt with rfl | hτpos
  · cases k with
    | zero => simp
    | succ k' =>
      simp only [zero_pow (Nat.succ_ne_zero k'), mul_zero]
      positivity
  · have hMnonpos : -(M : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hknonpos : -(k : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hMle : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ hMnonpos
      nlinarith [sq_nonneg τ, sq_nonneg ‖ξ‖]
    have hsplit : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2 - (k : ℝ) / 2) =
        (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + τ ^ 2 * ‖ξ‖ ^ 2)]
      congr 1
      ring
    have hτpow : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) * τ ^ k ≤
        (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      have hτ2 : (τ ^ 2) ^ ((k : ℝ) / 2) = τ ^ k := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτpos.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
      have hbase : τ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + τ ^ 2 * ‖ξ‖ ^ 2 := by
        have hτle1 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
        nlinarith [sq_nonneg ‖ξ‖]
      have hle : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) ≤
          (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase hknonpos
      calc (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) * τ ^ k
          ≤ (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(k : ℝ) / 2) * τ ^ k := by gcongr
        _ = ((τ ^ 2) ^ (-(k : ℝ) / 2) * (τ ^ 2) ^ ((k : ℝ) / 2)) *
              (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), hτ2]
            ring
        _ = (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < τ ^ 2),
              show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    calc (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2 - k / 2) * τ ^ k
        = (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) *
            ((1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) * τ ^ k) := by rw [hsplit, mul_assoc]
      _ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by gcongr
      _ = (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := one_mul _

/-- **Uniform symbol derivative bounds for `besselRegWeight s M τ`.** For every `s : ℝ` and
`M, k : ℕ`, there is a constant `C` independent of `τ ∈ [0, 1]` such that `besselRegWeight s M τ`
satisfies `MultiplierBound _ s k C` for all `τ ∈ [0, 1]`. -/
theorem exists_multiplierBound_besselRegWeight (s : ℝ) (M k : ℕ) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, MultiplierBound (besselRegWeight (E := E) s M τ) s k C := by
  have h1 : ∀ i ≤ k, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ξ : E,
      ‖iteratedFDeriv ℝ i (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖ ≤
        C₁ * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) := fun i _ ↦ by
    obtain ⟨C₁, hC₁⟩ :=
      TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) i
    refine ⟨max C₁ 0, le_max_right _ _, fun ξ ↦ ?_⟩
    calc ‖iteratedFDeriv ℝ i (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖
        ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ (s / 2 - i / 2) := hC₁ ξ
      _ ≤ max C₁ 0 * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) := by
          rw [sub_div]
          gcongr
          exact le_max_left _ _
  have h2 : ∀ j ≤ k, ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ξ : E,
      ‖iteratedFDeriv ℝ j (fun x : E ↦ (1 + τ ^ 2 * ‖x‖ ^ 2) ^ (-(M : ℝ) / 2)) ξ‖ ≤
        C₂ * (1 + ‖ξ‖ ^ 2) ^ (-(j : ℝ) / 2) := fun j _ ↦
    exists_norm_iteratedFDeriv_regFactor_le (E := E) M j
  choose! C₁ hC₁0 hC₁ using h1
  choose! C₂ hC₂0 hC₂ using h2
  set C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₁ i * C₂ (k - i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₁0 i hik)) (hC₂0 (k - i) (Nat.sub_le k i))
  refine ⟨C, fun τ hτ ↦ ⟨hC0, besselRegWeight_hasTemperateGrowth s M τ, fun ξ ↦ ?_⟩⟩
  set f₁ : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)
  set f₂ : E → ℝ := fun x ↦ (1 + τ ^ 2 * ‖x‖ ^ 2) ^ (-(M : ℝ) / 2)
  have hf₁ : ContDiff ℝ k f₁ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
  have hf₂ : ContDiff ℝ k f₂ :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).rpow_const_of_ne
      fun x ↦ by positivity)
  have hbw : besselRegWeight (E := E) s M τ = Complex.ofRealLI ∘ (fun x ↦ f₁ x * f₂ x) := rfl
  rw [hbw, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf₁.mul hf₂).contDiffAt le_rfl]
  refine (norm_iteratedFDeriv_mul_le hf₁ hf₂ ξ le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hexp : (1 + ‖ξ‖ ^ 2) ^ ((s - (i : ℝ)) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
    rw [← Real.rpow_add hpos, Nat.cast_sub hik]
    ring_nf
  have hterm1 : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ ξ‖ ≤
      (k.choose i : ℝ) * (C₁ i * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2)) :=
    mul_le_mul_of_nonneg_left (hC₁ i hik ξ) (Nat.cast_nonneg _)
  have hterm2 : ‖iteratedFDeriv ℝ (k - i) f₂ ξ‖ ≤
      C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2) :=
    hC₂ (k - i) (Nat.sub_le k i) τ hτ ξ
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ ξ‖ * ‖iteratedFDeriv ℝ (k - i) f₂ ξ‖
      ≤ (k.choose i : ℝ) * (C₁ i * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2)) *
          (C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2)) :=
        mul_le_mul hterm1 hterm2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC₁0 i hik) (by positivity)))
    _ = (k.choose i : ℝ) * C₁ i * C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
        rw [← hexp]
        ring

/-- For fixed `τ ∈ (0, 1]`, `besselRegWeight s M τ` satisfies a 0th-order bound of order `s - M`. -/
theorem multiplierBound_besselRegWeight_fixed (s : ℝ) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    MultiplierBound (besselRegWeight (E := E) s M τ) (s - M) 0 (τ ^ (-(M : ℝ))) := by
  refine ⟨by positivity, besselRegWeight_hasTemperateGrowth s M τ, fun ξ ↦ ?_⟩
  rw [norm_iteratedFDeriv_zero, besselRegWeight, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hMnonpos : -(M : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hbase : τ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + τ ^ 2 * ‖ξ‖ ^ 2 := by
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖ξ‖]
  have hle : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) ≤
      (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(M : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase hMnonpos
  have hτpow : (τ ^ 2) ^ (-(M : ℝ) / 2) = τ ^ (-(M : ℝ)) := by
    rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]
    ring_nf
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)
      ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(M : ℝ) / 2) := by gcongr
    _ = (τ ^ 2) ^ (-(M : ℝ) / 2) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) hpos.le]
        ring
    _ = τ ^ (-(M : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ ((s - M - (0 : ℕ)) / 2) := by
        rw [hτpow, ← Real.rpow_add hpos]
        congr 2
        simp only [Nat.cast_zero, sub_zero]
        ring

end MultiplierSmooth

/-! ### Section 2: Iterated commutators on Schwartz space and Fourier representation -/

section IterComm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `k`-fold iterated commutator `[⋯[[m(D), M_{f_{k-1}}], ⋯], M_{f_0}]` on `𝓢(E, ℂ)`,
defined recursively by `T₀ = m(D)` and `T_{k+1}(f) = [T_k(tail f), M_{f 0}]`. -/
@[expose] def iterCommSchwartz (m : E → ℂ) :
    ∀ k : ℕ, (Fin k → 𝓢(E, ℂ)) → 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)
  | 0, _ => SchwartzMap.fourierMultiplierCLM ℂ m
  | k + 1, f =>
      iterCommSchwartz m k (Fin.tail f) ∘L SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) ∘L iterCommSchwartz m k (Fin.tail f)

@[simp]
theorem iterCommSchwartz_zero (m : E → ℂ) (f : Fin 0 → 𝓢(E, ℂ)) :
    iterCommSchwartz m 0 f = SchwartzMap.fourierMultiplierCLM ℂ m :=
  rfl

@[simp]
theorem iterCommSchwartz_succ (m : E → ℂ) (k : ℕ) (f : Fin (k + 1) → 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) :
    iterCommSchwartz m (k + 1) f u =
      iterCommSchwartz m k (Fin.tail f) (SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) u) -
        SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) (iterCommSchwartz m k (Fin.tail f) u) :=
  rfl

/-- Recursive Fourier-side formula for `iterCommSchwartz m k f u`. -/
@[expose] def iterCommFourier :
    ∀ k : ℕ, (E → ℂ) → (Fin k → 𝓢(E, ℂ)) → (E → ℂ) → E → ℂ
  | 0, m, _, v, ξ => m ξ * v ξ
  | k + 1, m, f, v, ξ =>
      ∫ h : E, 𝓕 (f 0) h *
        iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ

theorem iterCommFourier_zero (m : E → ℂ) (f : Fin 0 → 𝓢(E, ℂ)) (v : E → ℂ) (ξ : E) :
    iterCommFourier 0 m f v ξ = m ξ * v ξ := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem diff_bracket_bound {m : E → ℂ} {C : ℝ} {r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hm : ∀ ζ, ‖m ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) (h ζ : E) :
    ‖m ζ - m (ζ - h)‖ ≤
      (C * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := by
  have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
  rw [norm_neg, abs_of_nonneg hr] at hP
  have hsub : ζ + -h = ζ - h := (sub_eq_add_neg ζ h).symm
  rw [hsub] at hP
  calc ‖m ζ - m (ζ - h)‖ ≤ ‖m ζ‖ + ‖m (ζ - h)‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2) + C * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) :=
        add_le_add (hm ζ) (hm (ζ - h))
    _ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2) +
          C * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by
        gcongr
    _ = (C * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := by
        ring

/-- Pointwise polynomial bound for `iterCommFourier`. -/
private lemma iterCommFourier_poly_bound :
    ∀ (k : ℕ) (f : Fin k → 𝓢(E, ℂ)) (r : ℝ), 0 ≤ r →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ (m : E → ℂ) (C : ℝ), 0 ≤ C → (∀ ζ, ‖m ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) →
        ∀ (v : E → ℂ) (M : ℝ), 0 ≤ M → (∀ ζ, ‖v ζ‖ ≤ M) →
          ∀ ξ, ‖iterCommFourier k m f v ξ‖ ≤ B * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  intro k
  induction k with
  | zero =>
    intro f r _
    refine ⟨1, zero_le_one, fun m C hC hm v M hM hv ξ ↦ ?_⟩
    calc ‖m ξ * v ξ‖ = ‖m ξ‖ * ‖v ξ‖ := norm_mul _ _
      _ ≤ (C * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) * M :=
          mul_le_mul (hm ξ) (hv ξ) (norm_nonneg _) (by positivity)
      _ = 1 * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by ring
  | succ k ih =>
    intro f r hr
    obtain ⟨B', hB'0, hB'⟩ := ih (Fin.tail f) r hr
    have hI0 : Integrable (fun h : E ↦ ‖𝓕 (f 0) h‖) := (𝓕 (f 0)).integrable.norm
    have hIr : Integrable (fun h : E ↦ (1 + ‖h‖ ^ 2) ^ (r / 2) * ‖𝓕 (f 0) h‖) :=
      (𝓕 (f 0)).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (r / 2)
    set I := ∫ h : E, (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * ‖𝓕 (f 0) h‖
    have hI_int : Integrable (fun h : E ↦
        (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * ‖𝓕 (f 0) h‖) := by
      have : (fun h : E ↦ (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * ‖𝓕 (f 0) h‖) =
          (fun h ↦ ‖𝓕 (f 0) h‖ + 2 ^ (r / 2) * ((1 + ‖h‖ ^ 2) ^ (r / 2) * ‖𝓕 (f 0) h‖)) := by
        ext h; ring
      rw [this]
      exact hI0.add (hIr.const_mul _)
    have hI0_nonneg : 0 ≤ I := integral_nonneg fun h ↦ by positivity
    refine ⟨B' * I, mul_nonneg hB'0 hI0_nonneg, fun m C hC hm v M hM hv ξ ↦ ?_⟩
    calc ‖iterCommFourier (k + 1) m f v ξ‖
        ≤ ∫ h : E, ‖𝓕 (f 0) h *
            iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ h : E, ((1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * ‖𝓕 (f 0) h‖) *
            (B' * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hI_int.mul_const _) (.of_forall fun h ↦ ?_)
          dsimp only
          rw [norm_mul]
          have hstep := hB' (fun ζ ↦ m ζ - m (ζ - h))
            (C * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) (by positivity)
            (diff_bracket_bound hC hr hm h) (fun ζ ↦ v (ζ - h)) M hM (fun ζ ↦ hv (ζ - h)) ξ
          calc ‖𝓕 (f 0) h‖ * ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f)
                  (fun ζ ↦ v (ζ - h)) ξ‖
              ≤ ‖𝓕 (f 0) h‖ * (B' * (C * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) *
                  M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) :=
                mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
            _ = ((1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * ‖𝓕 (f 0) h‖) *
                  (B' * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := by ring
      _ = B' * I * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
          rw [integral_mul_const]
          ring

/-- Parametric joint continuity of `iterCommFourier` under locally uniform polynomial bounds. -/
theorem continuous_iterCommFourier_param :
    ∀ (k : ℕ) {P : Type u} [TopologicalSpace P] [FirstCountableTopology P]
      (f : Fin k → 𝓢(E, ℂ)) (r : ℝ), 0 ≤ r →
      ∀ (M : P → E → ℂ) (V : P → E → ℂ),
        Continuous (Function.uncurry M) → Continuous (Function.uncurry V) →
        (∀ p₀ : P, ∃ U ∈ 𝓝 p₀, ∃ C₀ M₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ M₀ ∧
          (∀ p ∈ U, ∀ ζ, ‖M p ζ‖ ≤ C₀ * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) ∧
          (∀ p ∈ U, ∀ ζ, ‖V p ζ‖ ≤ M₀)) →
        Continuous (fun q : P × E ↦ iterCommFourier k (M q.1) f (V q.1) q.2) := by
  intro k
  induction k with
  | zero =>
    intro P _ _ f r _ M V hM hV _
    exact hM.mul hV
  | succ k ih =>
    intro P _ _ f r hr M V hM hV hloc
    obtain ⟨B', hB'0, hB'⟩ := iterCommFourier_poly_bound (E := E) k (Fin.tail f) r hr
    let M' : (P × E) → E → ℂ := fun ph ζ ↦ M ph.1 ζ - M ph.1 (ζ - ph.2)
    let V' : (P × E) → E → ℂ := fun ph ζ ↦ V ph.1 (ζ - ph.2)
    have hM' : Continuous (Function.uncurry M') := by
      have h1 : Continuous (fun q : (P × E) × E ↦ M q.1.1 q.2) :=
        hM.comp (continuous_fst.fst.prodMk continuous_snd)
      have h2 : Continuous (fun q : (P × E) × E ↦ M q.1.1 (q.2 - q.1.2)) :=
        hM.comp (continuous_fst.fst.prodMk (continuous_snd.sub continuous_fst.snd))
      exact h1.sub h2
    have hV' : Continuous (Function.uncurry V') :=
      hV.comp (continuous_fst.fst.prodMk (continuous_snd.sub continuous_fst.snd))
    have hloc' : ∀ ph₀ : P × E, ∃ U' ∈ 𝓝 ph₀, ∃ C₀ M₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ M₀ ∧
        (∀ ph ∈ U', ∀ ζ, ‖M' ph ζ‖ ≤ C₀ * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) ∧
        (∀ ph ∈ U', ∀ ζ, ‖V' ph ζ‖ ≤ M₀) := by
      intro ⟨p₀, h₀⟩
      obtain ⟨U, hU, C₀, M₀, hC₀, hM₀, hMC, hVM⟩ := hloc p₀
      refine ⟨U ×ˢ Metric.ball h₀ 1, prod_mem_nhds hU (Metric.ball_mem_nhds h₀ one_pos),
        C₀ * (1 + 2 ^ (r / 2) * (1 + (‖h₀‖ + 1) ^ 2) ^ (r / 2)), M₀, by positivity, hM₀,
        fun ⟨p, h⟩ ⟨hp, hh⟩ ζ ↦ ?_, fun ⟨p, h⟩ ⟨hp, _⟩ ζ ↦ hVM p hp (ζ - h)⟩
      have hhle : ‖h‖ ≤ ‖h₀‖ + 1 := by
        have := Metric.mem_ball.mp hh
        have htri := norm_sub_norm_le h h₀
        rw [dist_eq_norm] at this
        linarith
      refine (diff_bracket_bound hC₀ hr (hMC p hp) h ζ).trans ?_
      gcongr
    have hcont_inner : Continuous (fun q : (P × E) × E ↦
        iterCommFourier k (M' q.1) (Fin.tail f) (V' q.1) q.2) :=
      ih (Fin.tail f) r hr M' V' hM' hV' hloc'
    rw [continuous_iff_continuousAt]
    intro ⟨p₀, ξ₀⟩
    obtain ⟨U, hU, C₀, M₀, hC₀, hM₀, hMC, hVM⟩ := hloc p₀
    let W := U ×ˢ Metric.ball ξ₀ 1
    have hW : W ∈ 𝓝 (p₀, ξ₀) := prod_mem_nhds hU (Metric.ball_mem_nhds ξ₀ one_pos)
    let bound : E → ℝ := fun h ↦
      ‖𝓕 (f 0) h‖ * (B' * (C₀ * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) *
        M₀ * (1 + (‖ξ₀‖ + 1) ^ 2) ^ (r / 2))
    have hbound_int : Integrable bound := by
      have h0 : Integrable (fun h : E ↦ ‖𝓕 (f 0) h‖) := (𝓕 (f 0)).integrable.norm
      have hr' : Integrable (fun h : E ↦ (1 + ‖h‖ ^ 2) ^ (r / 2) * ‖𝓕 (f 0) h‖) :=
        (𝓕 (f 0)).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (r / 2)
      have heq : bound = fun h ↦
          (B' * C₀ * M₀ * (1 + (‖ξ₀‖ + 1) ^ 2) ^ (r / 2)) *
            (‖𝓕 (f 0) h‖ + 2 ^ (r / 2) * ((1 + ‖h‖ ^ 2) ^ (r / 2) * ‖𝓕 (f 0) h‖)) := by
        ext h; dsimp [bound]; ring
      rw [heq]
      exact (h0.add (hr'.const_mul _)).const_mul _
    refine continuousAt_of_dominated (F := fun (q : P × E) (h : E) ↦
        𝓕 (f 0) h * iterCommFourier k (M' (q.1, h)) (Fin.tail f) (V' (q.1, h)) q.2)
      (bound := bound) ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun q ↦ ?_
      have hc : Continuous (fun h : E ↦
          𝓕 (f 0) h * iterCommFourier k (M' (q.1, h)) (Fin.tail f) (V' (q.1, h)) q.2) :=
        (𝓕 (f 0)).continuous.mul (hcont_inner.comp
          ((continuous_const.prodMk continuous_id).prodMk continuous_const))
      exact hc.aestronglyMeasurable
    · refine Filter.eventually_of_mem hW fun ⟨p, ξ⟩ ⟨hp, hξ⟩ ↦
        Filter.Eventually.of_forall fun h ↦ ?_
      rw [norm_mul]
      have hξle : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
        have := Metric.mem_ball.mp hξ
        have htri := norm_sub_norm_le ξ ξ₀
        rw [dist_eq_norm] at this
        linarith
      have hstep := hB' (M' (p, h)) (C₀ * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)))
        (by positivity) (diff_bracket_bound hC₀ hr (hMC p hp) h) (V' (p, h)) M₀ hM₀
        (fun ζ ↦ hVM p hp (ζ - h)) ξ
      calc ‖𝓕 (f 0) h‖ * ‖iterCommFourier k (M' (p, h)) (Fin.tail f) (V' (p, h)) ξ‖
          ≤ ‖𝓕 (f 0) h‖ * (B' * (C₀ * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) *
              M₀ * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
        _ ≤ bound h := by
            dsimp [bound]
            gcongr
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      have hc : Continuous (fun q : P × E ↦
          𝓕 (f 0) h * iterCommFourier k (M' (q.1, h)) (Fin.tail f) (V' (q.1, h)) q.2) :=
        continuous_const.mul (hcont_inner.comp
          ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      exact hc.continuousAt

/-- Joint integrability of the `h`-integrand defining `iterCommFourier (k + 1)`. -/
private lemma integrable_iterCommFourier_step {k : ℕ} {f : Fin k → 𝓢(E, ℂ)} {g : 𝓢(E, ℂ)}
    {r : ℝ} (hr : 0 ≤ r) {m : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (hmc : Continuous m)
    (hm : ∀ ζ, ‖m ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2))
    {v : E → ℂ} {M : ℝ} (hM : 0 ≤ M) (hvc : Continuous v) (hv : ∀ ζ, ‖v ζ‖ ≤ M) (ξ : E) :
    Integrable (fun h : E ↦ 𝓕 g h * iterCommFourier k m f (fun ζ ↦ v (ζ - h)) ξ) ∧
    Integrable (fun h : E ↦ 𝓕 g h *
      iterCommFourier k (fun ζ ↦ m (ζ - h)) f (fun ζ ↦ v (ζ - h)) ξ) := by
  obtain ⟨B, hB0, hB⟩ := iterCommFourier_poly_bound (E := E) k f r hr
  have hc1 : Continuous (fun h : E ↦ iterCommFourier k m f (fun ζ ↦ v (ζ - h)) ξ) := by
    have hc := continuous_iterCommFourier_param (E := E) k (P := E) f r hr
      (fun _ ζ ↦ m ζ) (fun h ζ ↦ v (ζ - h))
      (hmc.comp continuous_snd) (hvc.comp (continuous_snd.sub continuous_fst))
      (fun h₀ ↦ ⟨univ, univ_mem, C, M, hC, hM, fun _ _ ↦ hm, fun h _ ζ ↦ hv (ζ - h)⟩)
    exact hc.comp (continuous_id.prodMk continuous_const)
  have hc2 : Continuous (fun h : E ↦
      iterCommFourier k (fun ζ ↦ m (ζ - h)) f (fun ζ ↦ v (ζ - h)) ξ) := by
    have hc := continuous_iterCommFourier_param (E := E) k (P := E) f r hr
      (fun h ζ ↦ m (ζ - h)) (fun h ζ ↦ v (ζ - h))
      (hmc.comp (continuous_snd.sub continuous_fst)) (hvc.comp (continuous_snd.sub continuous_fst))
      (fun h₀ ↦ ⟨Metric.ball h₀ 1, Metric.ball_mem_nhds h₀ one_pos,
        C * 2 ^ (r / 2) * (1 + (‖h₀‖ + 1) ^ 2) ^ (r / 2), M, by positivity, hM,
        fun h hh ζ ↦ by
          have hhle : ‖h‖ ≤ ‖h₀‖ + 1 := by
            have := Metric.mem_ball.mp hh
            have htri := norm_sub_norm_le h h₀
            rw [dist_eq_norm] at this
            linarith
          have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
          rw [norm_neg, abs_of_nonneg hr, ← sub_eq_add_neg] at hP
          calc ‖m (ζ - h)‖ ≤ C * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) := hm _
            _ ≤ C * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by gcongr
            _ ≤ C * 2 ^ (r / 2) * (1 + (‖h₀‖ + 1) ^ 2) ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := by
                have : (1 + ‖h‖ ^ 2) ^ (r / 2) ≤ (1 + (‖h₀‖ + 1) ^ 2) ^ (r / 2) := by gcongr
                nlinarith [mul_nonneg (mul_nonneg hC (by positivity : (0 : ℝ) ≤ 2 ^ (r / 2)))
                  (by positivity : (0 : ℝ) ≤ (1 + ‖ζ‖ ^ 2) ^ (r / 2))],
        fun h _ ζ ↦ hv (ζ - h)⟩)
    exact hc.comp (continuous_id.prodMk continuous_const)
  constructor
  · refine ((𝓕 g).integrable.norm.mul_const (B * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2))).mono'
      ((𝓕 g).continuous.mul hc1).aestronglyMeasurable (.of_forall fun h ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hB m C hC hm (fun ζ ↦ v (ζ - h)) M hM (fun ζ ↦ hv _) ξ) (norm_nonneg _)
  · have hIr := (𝓕 g).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (r / 2)
    refine (hIr.mul_const (B * C * 2 ^ (r / 2) * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2))).mono'
      ((𝓕 g).continuous.mul hc2).aestronglyMeasurable (.of_forall fun h ↦ ?_)
    rw [norm_mul]
    have hm_shift : ∀ ζ, ‖m (ζ - h)‖ ≤
        (C * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := fun ζ ↦ by
      have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
      rw [norm_neg, abs_of_nonneg hr, ← sub_eq_add_neg] at hP
      calc ‖m (ζ - h)‖ ≤ C * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) := hm _
        _ ≤ C * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by gcongr
        _ = (C * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := by ring
    have hstep := hB (fun ζ ↦ m (ζ - h)) (C * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))
      (by positivity) hm_shift (fun ζ ↦ v (ζ - h)) M hM (fun ζ ↦ hv _) ξ
    calc ‖𝓕 g h‖ * ‖iterCommFourier k (fun ζ ↦ m (ζ - h)) f (fun ζ ↦ v (ζ - h)) ξ‖
        ≤ ‖𝓕 g h‖ * (B * (C * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) *
            M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
      _ = (1 + ‖h‖ ^ 2) ^ (r / 2) * ‖𝓕 g h‖ *
            (B * C * 2 ^ (r / 2) * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := by ring

private lemma iterCommFourier_shift :
    ∀ (k : ℕ) (m : E → ℂ) (f : Fin k → 𝓢(E, ℂ)) (v : E → ℂ) (h ξ : E),
      iterCommFourier k (fun ζ ↦ m (ζ - h)) f (fun ζ ↦ v (ζ - h)) ξ =
        iterCommFourier k m f v (ξ - h) := by
  intro k
  induction k with
  | zero => intro m f v h ξ; rfl
  | succ k ih =>
    intro m f v h ξ
    simp only [iterCommFourier]
    refine integral_congr_ae (.of_forall fun h' ↦ ?_)
    dsimp only
    congr 1
    have hsub : (fun ζ ↦ m (ζ - h) - m (ζ - h' - h)) =
        (fun ζ ↦ (fun w ↦ m w - m (w - h')) (ζ - h)) := by
      ext ζ; simp [sub_right_comm]
    have hvsub : (fun ζ ↦ v (ζ - h' - h)) = (fun ζ ↦ (fun w ↦ v (w - h')) (ζ - h)) := by
      ext ζ; simp [sub_right_comm]
    rw [hsub, hvsub]
    exact ih (fun w ↦ m w - m (w - h')) (Fin.tail f) (fun w ↦ v (w - h')) h ξ

private lemma iterCommFourier_sub_left :
    ∀ (k : ℕ) (f : Fin k → 𝓢(E, ℂ)) {r : ℝ}, 0 ≤ r →
      ∀ (m₁ m₂ : E → ℂ) (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → Continuous m₁ → Continuous m₂ →
        (∀ ζ, ‖m₁ ζ‖ ≤ C₁ * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) →
        (∀ ζ, ‖m₂ ζ‖ ≤ C₂ * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) →
      ∀ (v : E → ℂ) (M : ℝ), 0 ≤ M → Continuous v → (∀ ζ, ‖v ζ‖ ≤ M) →
      ∀ ξ, iterCommFourier k (fun ζ ↦ m₁ ζ - m₂ ζ) f v ξ =
        iterCommFourier k m₁ f v ξ - iterCommFourier k m₂ f v ξ := by
  intro k
  induction k with
  | zero => intro f r _ m₁ m₂ _ _ _ _ _ _ _ _ v _ _ _ _ ξ; simp [iterCommFourier, sub_mul]
  | succ k ih =>
    intro f r hr m₁ m₂ C₁ C₂ hC₁ hC₂ hm₁c hm₂c hm₁ hm₂ v M hM hvc hv ξ
    simp only [iterCommFourier]
    have h1 := integrable_iterCommFourier_step (f := Fin.tail f) (g := f 0) hr hC₁ hm₁c hm₁
      hM hvc hv ξ
    have h2 := integrable_iterCommFourier_step (f := Fin.tail f) (g := f 0) hr hC₂ hm₂c hm₂
      hM hvc hv ξ
    have hint1 : Integrable (fun h : E ↦ 𝓕 (f 0) h *
        iterCommFourier k (fun ζ ↦ m₁ ζ - m₁ (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ) := by
      have heq : (fun h : E ↦ 𝓕 (f 0) h *
          iterCommFourier k (fun ζ ↦ m₁ ζ - m₁ (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ) =
        (fun h ↦ 𝓕 (f 0) h * iterCommFourier k m₁ (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ -
          𝓕 (f 0) h * iterCommFourier k (fun ζ ↦ m₁ (ζ - h)) (Fin.tail f)
            (fun ζ ↦ v (ζ - h)) ξ) := by
        ext h
        rw [ih (Fin.tail f) hr m₁ (fun ζ ↦ m₁ (ζ - h)) C₁
          (C₁ * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) hC₁ (by positivity) hm₁c
          (hm₁c.comp (continuous_id.sub continuous_const)) hm₁ (fun ζ ↦ by
            have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
            rw [norm_neg, abs_of_nonneg hr, ← sub_eq_add_neg] at hP
            calc ‖m₁ (ζ - h)‖ ≤ C₁ * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) := hm₁ _
              _ ≤ C₁ * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by
                  gcongr
              _ = _ := by ring)
          (fun ζ ↦ v (ζ - h)) M hM (hvc.comp (continuous_id.sub continuous_const))
          (fun ζ ↦ hv _) ξ, mul_sub]
      rw [heq]
      exact h1.1.sub h1.2
    have hint2 : Integrable (fun h : E ↦ 𝓕 (f 0) h *
        iterCommFourier k (fun ζ ↦ m₂ ζ - m₂ (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ) := by
      have heq : (fun h : E ↦ 𝓕 (f 0) h *
          iterCommFourier k (fun ζ ↦ m₂ ζ - m₂ (ζ - h)) (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ) =
        (fun h ↦ 𝓕 (f 0) h * iterCommFourier k m₂ (Fin.tail f) (fun ζ ↦ v (ζ - h)) ξ -
          𝓕 (f 0) h * iterCommFourier k (fun ζ ↦ m₂ (ζ - h)) (Fin.tail f)
            (fun ζ ↦ v (ζ - h)) ξ) := by
        ext h
        rw [ih (Fin.tail f) hr m₂ (fun ζ ↦ m₂ (ζ - h)) C₂
          (C₂ * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) hC₂ (by positivity) hm₂c
          (hm₂c.comp (continuous_id.sub continuous_const)) hm₂ (fun ζ ↦ by
            have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
            rw [norm_neg, abs_of_nonneg hr, ← sub_eq_add_neg] at hP
            calc ‖m₂ (ζ - h)‖ ≤ C₂ * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) := hm₂ _
              _ ≤ C₂ * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by
                  gcongr
              _ = _ := by ring)
          (fun ζ ↦ v (ζ - h)) M hM (hvc.comp (continuous_id.sub continuous_const))
          (fun ζ ↦ hv _) ξ, mul_sub]
      rw [heq]
      exact h2.1.sub h2.2
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    have hsplit : (fun ζ ↦ m₁ ζ - m₂ ζ - (m₁ (ζ - h) - m₂ (ζ - h))) =
        (fun ζ ↦ (m₁ ζ - m₁ (ζ - h)) - (m₂ ζ - m₂ (ζ - h))) := by ext ζ; ring
    rw [hsplit, ih (Fin.tail f) hr (fun ζ ↦ m₁ ζ - m₁ (ζ - h)) (fun ζ ↦ m₂ ζ - m₂ (ζ - h))
      (C₁ * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)))
      (C₂ * (1 + 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2))) (by positivity) (by positivity)
      (hm₁c.sub (hm₁c.comp (continuous_id.sub continuous_const)))
      (hm₂c.sub (hm₂c.comp (continuous_id.sub continuous_const)))
      (diff_bracket_bound hC₁ hr hm₁ h) (diff_bracket_bound hC₂ hr hm₂ h)
      (fun ζ ↦ v (ζ - h)) M hM (hvc.comp (continuous_id.sub continuous_const))
      (fun ζ ↦ hv _) ξ, mul_sub]

/-- Swapping convolution with `𝓕 g` into `iterCommFourier k` via Fubini's theorem. -/
private lemma integral_mul_iterCommFourier_eq :
    ∀ (k : ℕ) (f : Fin k → 𝓢(E, ℂ)) (g : 𝓢(E, ℂ)) {r : ℝ}, 0 ≤ r →
      ∀ (m : E → ℂ) (C : ℝ), 0 ≤ C → Continuous m → (∀ ζ, ‖m ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2)) →
      ∀ (v : E → ℂ) (M : ℝ), 0 ≤ M → Continuous v → (∀ ζ, ‖v ζ‖ ≤ M) →
      ∀ ξ, ∫ h : E, 𝓕 g h * iterCommFourier k m f (fun ζ ↦ v (ζ - h)) ξ =
        iterCommFourier k m f (fun ζ ↦ ∫ h : E, 𝓕 g h * v (ζ - h)) ξ := by
  intro k
  induction k with
  | zero =>
    intro f g r _ m C _ _ _ v M _ _ _ ξ
    simp only [iterCommFourier]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    ring
  | succ k ih =>
    intro f g r hr m C hC hmc hm v M hM hvc hv ξ
    obtain ⟨B, hB0, hB⟩ := iterCommFourier_poly_bound (E := E) k (Fin.tail f) r hr
    let F : E × E → ℂ := fun p ↦
      𝓕 g p.1 * (𝓕 (f 0) p.2 *
        iterCommFourier k (fun ζ ↦ m ζ - m (ζ - p.2)) (Fin.tail f)
          (fun ζ ↦ v (ζ - p.2 - p.1)) ξ)
    have hF_cont : Continuous F := by
      have hc := continuous_iterCommFourier_param (E := E) k (P := E × E) (Fin.tail f) r hr
        (fun p ζ ↦ m ζ - m (ζ - p.2)) (fun p ζ ↦ v (ζ - p.2 - p.1))
        ((hmc.comp continuous_snd).sub
          (hmc.comp (continuous_snd.sub continuous_fst.snd)))
        (hvc.comp ((continuous_snd.sub continuous_fst.snd).sub continuous_fst.fst))
        (fun ⟨h₁, h₂⟩ ↦ ⟨univ ×ˢ Metric.ball h₂ 1,
          prod_mem_nhds univ_mem (Metric.ball_mem_nhds h₂ one_pos),
          C * (1 + 2 ^ (r / 2) * (1 + (‖h₂‖ + 1) ^ 2) ^ (r / 2)), M, by positivity, hM,
          fun ⟨_, h'⟩ ⟨_, hh'⟩ ζ ↦ by
            have hle : ‖h'‖ ≤ ‖h₂‖ + 1 := by
              have := Metric.mem_ball.mp hh'
              have htri := norm_sub_norm_le h' h₂
              rw [dist_eq_norm] at this
              linarith
            refine (diff_bracket_bound hC hr hm h' ζ).trans ?_
            gcongr,
          fun _ _ _ ↦ hv _⟩)
      exact ((𝓕 g).continuous.comp continuous_fst).mul
        (((𝓕 (f 0)).continuous.comp continuous_snd).mul
          (hc.comp (continuous_id.prodMk continuous_const)))
    have hF_int : Integrable F (volume.prod volume) := by
      have hg_int : Integrable (fun h : E ↦ ‖𝓕 g h‖) := (𝓕 g).integrable.norm
      have hf0_int : Integrable (fun h' : E ↦
          ‖𝓕 (f 0) h'‖ * (B * (C * (1 + 2 ^ (r / 2) * (1 + ‖h'‖ ^ 2) ^ (r / 2))) *
            M * (1 + ‖ξ‖ ^ 2) ^ (r / 2))) := by
        have h0 : Integrable (fun h' : E ↦ ‖𝓕 (f 0) h'‖) := (𝓕 (f 0)).integrable.norm
        have hr' := (𝓕 (f 0)).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (r / 2)
        have heq : (fun h' : E ↦
            ‖𝓕 (f 0) h'‖ * (B * (C * (1 + 2 ^ (r / 2) * (1 + ‖h'‖ ^ 2) ^ (r / 2))) *
              M * (1 + ‖ξ‖ ^ 2) ^ (r / 2))) =
          (fun h' ↦ (B * C * M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) *
            (‖𝓕 (f 0) h'‖ + 2 ^ (r / 2) * ((1 + ‖h'‖ ^ 2) ^ (r / 2) * ‖𝓕 (f 0) h'‖))) := by
          ext h'; ring
        rw [heq]
        exact (h0.add (hr'.const_mul _)).const_mul _
      refine (hg_int.mul_prod hf0_int).mono' hF_cont.aestronglyMeasurable
        (.of_forall fun ⟨h, h'⟩ ↦ ?_)
      simp only [F, norm_mul]
      have hstep := hB (fun ζ ↦ m ζ - m (ζ - h'))
        (C * (1 + 2 ^ (r / 2) * (1 + ‖h'‖ ^ 2) ^ (r / 2))) (by positivity)
        (diff_bracket_bound hC hr hm h') (fun ζ ↦ v (ζ - h' - h)) M hM (fun _ ↦ hv _) ξ
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hstep (norm_nonneg _)) (norm_nonneg _)
    simp only [iterCommFourier]
    calc ∫ h : E, 𝓕 g h * ∫ h' : E, 𝓕 (f 0) h' *
            iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h')) (Fin.tail f)
              (fun ζ ↦ v (ζ - h' - h)) ξ
        = ∫ h : E, ∫ h' : E, F (h, h') := by
          refine integral_congr_ae (.of_forall fun h ↦ ?_)
          dsimp only
          rw [← integral_const_mul]
      _ = ∫ h' : E, ∫ h : E, F (h, h') := integral_integral_swap hF_int
      _ = ∫ h' : E, 𝓕 (f 0) h' *
            ∫ h : E, 𝓕 g h * iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h')) (Fin.tail f)
              (fun ζ ↦ (fun w ↦ v (w - h')) (ζ - h)) ξ := by
          refine integral_congr_ae (.of_forall fun h' ↦ ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun h ↦ ?_)
          simp only [F, sub_right_comm]
          ring
      _ = ∫ h' : E, 𝓕 (f 0) h' *
            iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h')) (Fin.tail f)
              (fun ζ ↦ ∫ h : E, 𝓕 g h * v (ζ - h - h')) ξ := by
          refine integral_congr_ae (.of_forall fun h' ↦ ?_)
          dsimp only
          congr 1
          rw [ih (Fin.tail f) g hr (fun ζ ↦ m ζ - m (ζ - h'))
            (C * (1 + 2 ^ (r / 2) * (1 + ‖h'‖ ^ 2) ^ (r / 2))) (by positivity)
            (hmc.sub (hmc.comp (continuous_id.sub continuous_const)))
            (diff_bracket_bound hC hr hm h')
            (fun w ↦ v (w - h')) M hM (hvc.comp (continuous_id.sub continuous_const))
            (fun _ ↦ hv _) ξ]
      _ = ∫ h' : E, 𝓕 (f 0) h' *
            iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h')) (Fin.tail f)
              (fun ζ ↦ ∫ h : E, 𝓕 g h * v (ζ - h' - h)) ξ := by
          refine integral_congr_ae (.of_forall fun h' ↦ ?_)
          dsimp only
          congr 2
          ext ζ
          refine integral_congr_ae (.of_forall fun h ↦ ?_)
          dsimp only
          rw [sub_right_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_bracket_bound_of_hasTemperateGrowth {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    ∃ (r : ℝ) (C : ℝ), 0 ≤ r ∧ 0 ≤ C ∧ ∀ ζ : E, ‖m ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (r / 2) := by
  obtain ⟨N, C, hC⟩ := hm.2 0
  refine ⟨N, max C 0 * 2 ^ ((N : ℝ) / 2), Nat.cast_nonneg N, by positivity, fun ζ ↦ ?_⟩
  have h0 : ‖m ζ‖ ≤ C * (1 + ‖ζ‖) ^ N := by
    simpa [norm_iteratedFDeriv_zero] using hC ζ
  have h1 : (1 + ‖ζ‖) ^ N ≤ 2 ^ ((N : ℝ) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((N : ℝ) / 2) := by
    have hsq : (1 + ‖ζ‖) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ζ‖)]
    calc (1 + ‖ζ‖) ^ N = ((1 + ‖ζ‖) ^ 2) ^ ((N : ℝ) / 2) := by
            rw [← Real.rpow_natCast (1 + ‖ζ‖) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
              show (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by ring, Real.rpow_natCast]
      _ ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ ((N : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = 2 ^ ((N : ℝ) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((N : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
  calc ‖m ζ‖ ≤ C * (1 + ‖ζ‖) ^ N := h0
    _ ≤ max C 0 * (2 ^ ((N : ℝ) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((N : ℝ) / 2)) :=
        mul_le_mul (le_max_left _ _) h1 (by positivity) (le_max_right _ _)
    _ = max C 0 * 2 ^ ((N : ℝ) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((N : ℝ) / 2) := by ring

/-- **Fourier representation of iterated commutators**: for every temperate-growth multiplier `m`,
`𝓕 (iterCommSchwartz m k f u) ξ = iterCommFourier k m f (𝓕 u) ξ`. -/
theorem fourier_iterCommSchwartz_apply {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    ∀ (k : ℕ) (f : Fin k → 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) (ξ : E),
      𝓕 (iterCommSchwartz m k f u) ξ = iterCommFourier k m f ⇑(𝓕 u : 𝓢(E, ℂ)) ξ := by
  intro k
  induction k with
  | zero =>
    intro f u ξ
    rw [iterCommSchwartz_zero, SchwartzMap.fourierMultiplierCLM_apply,
      fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
    rfl
  | succ k ih =>
    intro f u ξ
    obtain ⟨r, C, hr, hC, hmb⟩ := exists_bracket_bound_of_hasTemperateGrowth hm
    have hmc : Continuous m := hm.1.continuous
    have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ, ‖𝓕 u ζ‖ ≤ M := by
      refine ⟨SchwartzMap.seminorm ℂ 0 0 (𝓕 u), apply_nonneg _ _, fun ζ ↦ ?_⟩
      simpa using SchwartzMap.le_seminorm ℂ 0 0 (𝓕 u) ζ
    obtain ⟨M, hM, hvb⟩ := hv_bdd
    have hvc : Continuous ⇑(𝓕 u : 𝓢(E, ℂ)) := (𝓕 u).continuous
    have hint := integrable_iterCommFourier_step (f := Fin.tail f) (g := f 0) hr hC hmc hmb
      hM hvc hvb ξ
    have hconv_u : (fun ζ ↦ 𝓕 (SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) u) ζ) =
        (fun ζ ↦ ∫ h : E, 𝓕 (f 0) h * 𝓕 u (ζ - h)) := by
      ext ζ
      exact SchwartzMap.fourier_smulLeftCLM_apply (f 0) u ζ
    have hsubF : 𝓕 (iterCommSchwartz m (k + 1) f u) =
        𝓕 (iterCommSchwartz m k (Fin.tail f) (SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) u)) -
          𝓕 (SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) (iterCommSchwartz m k (Fin.tail f) u)) :=
      map_sub (SchwartzMap.fourierTransformCLM ℂ) _ _
    rw [hsubF, sub_apply, ih (Fin.tail f),
      SchwartzMap.fourier_smulLeftCLM_apply (f 0)]
    simp only [smul_eq_mul]
    have hconv_eq : ⇑(𝓕 (SchwartzMap.smulLeftCLM ℂ (f 0 : E → ℂ) u) : 𝓢(E, ℂ)) =
        fun ζ ↦ ∫ h : E, 𝓕 (f 0) h * 𝓕 u (ζ - h) := hconv_u
    rw [hconv_eq]
    have hterm2 : ∫ h : E, 𝓕 (f 0) h * 𝓕 (iterCommSchwartz m k (Fin.tail f) u) (ξ - h) =
        ∫ h : E, 𝓕 (f 0) h *
          iterCommFourier k (fun ζ ↦ m (ζ - h)) (Fin.tail f) (fun ζ ↦ 𝓕 u (ζ - h)) ξ := by
      refine integral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only
      rw [ih (Fin.tail f) u (ξ - h), iterCommFourier_shift]
    rw [hterm2, ← integral_mul_iterCommFourier_eq k (Fin.tail f) (f 0) hr m C hC hmc hmb
      ⇑(𝓕 u : 𝓢(E, ℂ)) M hM hvc hvb ξ, ← integral_sub hint.1 hint.2]
    simp only [iterCommFourier]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [← mul_sub, ← iterCommFourier_sub_left k (Fin.tail f) hr m (fun ζ ↦ m (ζ - h)) C
      (C * 2 ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) hC (by positivity) hmc
      (hmc.comp (continuous_id.sub continuous_const)) hmb (fun ζ ↦ by
        have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul r ζ (-h)
        rw [norm_neg, abs_of_nonneg hr, ← sub_eq_add_neg] at hP
        calc ‖m (ζ - h)‖ ≤ C * (1 + ‖ζ - h‖ ^ 2) ^ (r / 2) := hmb _
          _ ≤ C * (2 ^ (r / 2) * (1 + ‖ζ‖ ^ 2) ^ (r / 2) * (1 + ‖h‖ ^ 2) ^ (r / 2)) := by gcongr
          _ = _ := by ring)
      (fun ζ ↦ 𝓕 u (ζ - h)) M hM (hvc.comp (continuous_id.sub continuous_const))
      (fun ζ ↦ hvb _) ξ]

end IterComm

end Hormander
