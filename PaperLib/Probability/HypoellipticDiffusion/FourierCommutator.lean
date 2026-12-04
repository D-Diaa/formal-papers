module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Fourier Multiplier Commutators and Regularized Bessel Weights

This module develops the Sobolev-space Fourier multiplier and iterated commutator estimates used in
Kohn's subelliptic proof of Hörmander's hypoellipticity theorem:

- `ProbabilityTheory.besselWeight` and `ProbabilityTheory.regBesselWeight`: the Bessel weight
  $\langle \xi \rangle^s = (1 + \|\xi\|^2)^{s/2}$ and its regularized family
  $\langle \xi \rangle^s (1 + \delta^2 \|\xi\|^2)^{-N/2}$ with derivative bounds uniform in
  $\delta \in (0, 1]$.
- `ProbabilityTheory.iterComm`: iterated commutators of a Schwartz-space operator with
  multiplication by Schwartz functions, together with the $K$-fold Sobolev mapping estimate
  `ProbabilityTheory.exists_norm_iterComm_fourierMultiplierCLM_le` (bounded by the $K$-th
  derivative constant of the multiplier symbol).
- `ProbabilityTheory.smulLeftCLM_comp_one_sub_eq_iterComm`: disjoint-support smoothing identity
  expressing $\chi_0 \circ T \circ (1 - \psi_K)$ via $K$-fold commutators along a nested cutoff
  chain.
- Elementary Schwartz-space Sobolev identities: Plancherel duality pairing, monotonicity in the
  Sobolev index, and exact derivative decomposition
  $\|u\|_{H^s}^2 = \|u\|_{H^{s-1}}^2 + (2\pi)^{-2} \sum_j \|\partial_j u\|_{H^{s-1}}^2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution Filter Topology Set
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff LineDeriv

namespace ProbabilityTheory

section BesselWeights

section BasicWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- The standard Japanese-bracket Bessel weight $\xi \mapsto (1 + \|\xi\|^2)^{s/2}$ as a
complex-valued function on `E`. -/
def besselWeight (s : ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- Pointwise evaluation of `ProbabilityTheory.besselWeight`. -/
@[simp]
lemma besselWeight_apply (s : ℝ) (ξ : E) :
    besselWeight s ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := rfl

lemma besselWeight_neg (s : ℝ) (ξ : E) :
    besselWeight s (-ξ) = besselWeight s ξ := by
  simp [besselWeight]

lemma norm_besselWeight (s : ℝ) (ξ : E) :
    ‖besselWeight s ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  rw [besselWeight_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end BasicWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularized Bessel multiplier weight
$\xi \mapsto (1 + \|\xi\|^2)^{s/2} (1 + \delta^2 \|\xi\|^2)^{-N/2}$ for smoothing parameter
$\delta > 0$ and regularization order $N \in \mathbb{N}$. -/
def regBesselWeight (s : ℝ) (N : ℕ) (δ : ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)

/-- Pointwise evaluation of `ProbabilityTheory.regBesselWeight`. -/
@[simp]
lemma regBesselWeight_apply (s : ℝ) (N : ℕ) (δ : ℝ) (ξ : E) :
    regBesselWeight s N δ ξ =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := rfl

lemma regBesselWeight_neg (s : ℝ) (N : ℕ) (δ : ℝ) (ξ : E) :
    regBesselWeight s N δ (-ξ) = regBesselWeight s N δ ξ := by
  simp [regBesselWeight, smul_neg]

lemma hasTemperateGrowth_besselWeight (s : ℝ) :
    (besselWeight (E := E) s).HasTemperateGrowth := by
  change (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth
  fun_prop

lemma hasTemperateGrowth_regBesselWeight (s : ℝ) (N : ℕ) (δ : ℝ) :
    (regBesselWeight (E := E) s N δ).HasTemperateGrowth := by
  have h1 : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by fun_prop
  have h2 : (fun ξ : E ↦ (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow δ (-(N : ℝ) / 2)
  have hprod : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
      (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2)).HasTemperateGrowth := h1.mul h2
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hprod

lemma norm_regBesselWeight_le (s : ℝ) (N : ℕ) (δ : ℝ) (ξ : E) :
    ‖regBesselWeight s N δ ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  rw [regBesselWeight_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle : (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖δ • ξ‖])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) zero_le_two)
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2)
      ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * 1 := by gcongr
    _ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) := mul_one _

lemma exists_norm_regBesselWeight_le_order_sub (s : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, 0 ≤ M ∧ ∀ ξ : E, ‖regBesselWeight s N δ ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ ((s - N) / 2) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_smul_sq_rpow_le (E := E) hδ.ne' (-(N : ℝ) / 2)
  refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
  rw [regBesselWeight_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ max C 0 * (1 + ‖ξ‖ ^ 2) ^ (-(N : ℝ) / 2) :=
    (hC ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2)
      ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (max C 0 * (1 + ‖ξ‖ ^ 2) ^ (-(N : ℝ) / 2)) := by gcongr
    _ = max C 0 * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(N : ℝ) / 2)) := by ring
    _ = max C 0 * (1 + ‖ξ‖ ^ 2) ^ ((s - N) / 2) := by
        rw [← Real.rpow_add (by positivity)]
        congr 2
        ring

lemma tendsto_regBesselWeight (s : ℝ) (N : ℕ) (ξ : E) :
    Tendsto (fun δ : ℝ ↦ regBesselWeight s N δ ξ) (𝓝 0) (𝓝 (besselWeight s ξ)) := by
  have hcont : Continuous (fun δ : ℝ ↦ regBesselWeight s N δ ξ) := by
    unfold regBesselWeight
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    exact (continuous_const.add ((continuous_id.smul continuous_const).norm.pow 2)).rpow_const
      fun δ ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖δ • ξ‖ ^ 2))
  simpa [regBesselWeight, besselWeight] using hcont.tendsto 0

/-- Derivative bounds for `besselWeight s` of every order `k`. -/
lemma exists_norm_iteratedFDeriv_besselWeight_le (s : ℝ) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (besselWeight (E := E) s) ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) k
  refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
  have hnorm : ‖iteratedFDeriv ℝ k (besselWeight (E := E) s) ξ‖ =
      ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖ := by
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖ = _
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm.contDiffAt (mod_cast le_top)
  rw [hnorm]
  calc ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) ξ‖
      ≤ C * (1 + ‖ξ‖ ^ 2) ^ (s / 2 - k / 2) := hC ξ
    _ ≤ max C 0 * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
        rw [sub_div]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Uniform-in-`δ ∈ (0, 1]` derivative bounds for the damping factor
`ξ ↦ (1 + ‖δ • ξ‖ ^ 2) ^ (-N / 2)`. -/
private lemma exists_norm_iteratedFDeriv_damping_le (N : ℕ) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖δ • x‖ ^ 2) ^ (-(N : ℝ) / 2)) ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (-(N : ℝ) / 2) k
  refine ⟨max C 0, le_max_right _ _, fun δ hδ ξ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := hδ.1.le
  let g : E → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) ^ (-(N : ℝ) / 2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
  let L : E →L[ℝ] E := δ • ContinuousLinearMap.id ℝ E
  have hcomp : (fun x : E ↦ (1 + ‖δ • x‖ ^ 2) ^ (-(N : ℝ) / 2)) = g ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hg ξ (mod_cast le_top)]
  have hLnorm : ‖L‖ ≤ δ := ContinuousLinearMap.opNorm_le_bound _ hδ0 fun v ↦ by
    simp [L, norm_smul, Real.norm_of_nonneg hδ0]
  have hcomp_le : ‖(iteratedFDeriv ℝ k g (L ξ)).compContinuousLinearMap fun _ ↦ L‖ ≤
      ‖iteratedFDeriv ℝ k g (L ξ)‖ * δ ^ k := by
    calc ‖(iteratedFDeriv ℝ k g (L ξ)).compContinuousLinearMap fun _ ↦ L‖
        ≤ ‖iteratedFDeriv ℝ k g (L ξ)‖ * ∏ _i : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k g (L ξ)‖ * ‖L‖ ^ k := by simp
      _ ≤ ‖iteratedFDeriv ℝ k g (L ξ)‖ * δ ^ k := by gcongr
  have hδ_ratio : δ ^ k * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2) ≤
      (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
    have h1 : (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖δ • ξ‖])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) zero_le_two)
    have hsplit : (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2) =
        (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) * (1 + ‖δ • ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), ← neg_div]
    have hδ2 : δ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖δ • ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ0, mul_pow]
      nlinarith [hδ.1, hδ.2, sq_nonneg ‖ξ‖]
    have hbase : δ ^ 2 / (1 + ‖δ • ξ‖ ^ 2) ≤ 1 / (1 + ‖ξ‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have hlhs : (δ ^ 2 / (1 + ‖δ • ξ‖ ^ 2)) ^ ((k : ℝ) / 2) =
        δ ^ k * (1 + ‖δ • ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ0, show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring,
        Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_div]
    have hrhs : (1 / (1 + ‖ξ‖ ^ 2)) ^ ((k : ℝ) / 2) = (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
    rw [hlhs, hrhs] at hpow
    calc δ ^ k * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2)
        = (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) *
            (δ ^ k * (1 + ‖δ • ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) := by rw [hsplit]; ring
      _ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by gcongr
      _ = (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := one_mul _
  have hCg : ‖iteratedFDeriv ℝ k g (L ξ)‖ ≤
      max C 0 * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2) :=
    (hC (δ • ξ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖(iteratedFDeriv ℝ k g (L ξ)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ k g (L ξ)‖ * δ ^ k := hcomp_le
    _ ≤ (max C 0 * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2)) * δ ^ k := by gcongr
    _ = max C 0 * (δ ^ k * (1 + ‖δ • ξ‖ ^ 2) ^ (-(N : ℝ) / 2 - (k : ℝ) / 2)) := by ring
    _ ≤ max C 0 * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by gcongr

/-- **Uniform-in-`δ ∈ (0, 1]` derivative bounds for `regBesselWeight s N δ`.** Every derivative
order `k` has a constant `M` independent of `δ ∈ (0, 1]` such that
`‖D^k (regBesselWeight s N δ)(ξ)‖ ≤ M ⟨ξ⟩^{s - k}`. -/
theorem exists_norm_iteratedFDeriv_regBesselWeight_le (s : ℝ) (N : ℕ) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (regBesselWeight (E := E) s N δ) ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
  choose C₁ hC₁ using fun j : ℕ ↦
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) j
  choose C₂ hC₂0 hC₂ using fun j : ℕ ↦ exists_norm_iteratedFDeriv_damping_le (E := E) N j
  let M : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (C₁ i) 0 * C₂ (k - i)
  refine ⟨M, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hC₂0 _), fun δ hδ ξ ↦ ?_⟩
  let f₁ : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)
  let f₂ : E → ℝ := fun x ↦ (1 + ‖δ • x‖ ^ 2) ^ (-(N : ℝ) / 2)
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
  have hf₂ : ContDiff ℝ ∞ f₂ :=
    (contDiff_const.add
      ((contDiff_norm_sq ℝ).comp (contDiff_const.smul contDiff_id))).rpow_const_of_ne
      fun x ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖δ • x‖ ^ 2)
  have hnorm : ‖iteratedFDeriv ℝ k (regBesselWeight (E := E) s N δ) ξ‖ =
      ‖iteratedFDeriv ℝ k (f₁ * f₂) ξ‖ := by
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f₁ * f₂)) ξ‖ = _
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf₁.mul hf₂).contDiffAt (mod_cast le_top)
  rw [hnorm]
  refine (norm_iteratedFDeriv_mul_le hf₁ hf₂ ξ (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ‖iteratedFDeriv ℝ i f₁ ξ‖ ≤ max (C₁ i) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) := by
    rw [sub_div]
    exact (hC₁ i ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : ‖iteratedFDeriv ℝ (k - i) f₂ ξ‖ ≤
      C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2) := hC₂ (k - i) δ hδ ξ
  have hexp : (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [Nat.cast_sub hik]; ring
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ ξ‖ * ‖iteratedFDeriv ℝ (k - i) f₂ ξ‖
      ≤ (k.choose i : ℝ) * (max (C₁ i) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2)) *
          (C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2)) := by gcongr
    _ = ((k.choose i : ℝ) * max (C₁ i) 0 * C₂ (k - i)) *
          ((1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-((k - i : ℕ) : ℝ) / 2)) := by ring
    _ = (k.choose i : ℝ) * max (C₁ i) 0 * C₂ (k - i) * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by rw [hexp]

end BesselWeights

section SchwartzSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of a Schwartz-space Fourier multiplier: `𝓕 (m(D) u) ξ = m ξ * 𝓕 u ξ`. -/
lemma fourier_fourierMultiplierCLM_apply {m : E → ℂ} (hm : m.HasTemperateGrowth)
    (u : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m u) ξ = m ξ * 𝓕 u ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]

/-- Monotonicity of the `H^s` norm on Schwartz functions: `s₁ ≤ s₂` implies
`‖u‖_{H^{s₁}} ≤ ‖u‖_{H^{s₂}}`. -/
lemma norm_toBesselPotentialSpaceCLM_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 u‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s₂ 2 u‖ := by
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM h]
  exact BesselPotentialSpace.norm_inclusion_apply_le h _

/-- Mapping bound for a Fourier multiplier `m(D)` on Schwartz functions:
if `‖m ξ‖ ≤ M ⟨ξ⟩^r`, then `‖m(D) u‖_{H^{t - r}} ≤ M ‖u‖_{H^t}`. -/
lemma norm_toBesselPotentialSpaceCLM_fourierMultiplierCLM_le {m : E → ℂ}
    (hm : m.HasTemperateGrowth) {r t M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ξ : E, ‖m ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
        (SchwartzMap.fourierMultiplierCLM ℂ m u)‖ ≤
      M * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t u 2).eLpNorm_ne_top) ?_
  have hle : eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) : ℝ) : ℂ) •
        𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m u) ξ) 2 volume ≤
      eLpNorm ((M : ℂ) • fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
    refine eLpNorm_mono
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (t - r) _ 2).aestronglyMeasurable
      fun ξ ↦ ?_
    rw [Pi.smul_apply, fourier_fourierMultiplierCLM_apply hm, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hM, Real.norm_of_nonneg (by positivity)]
    have hexp : (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (1 + ‖ξ‖ ^ 2) ^ (r / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (‖m ξ‖ * ‖𝓕 u ξ‖)
        ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (M * (1 + ‖ξ‖ ^ 2) ^ (r / 2) * ‖𝓕 u ξ‖) := by
          gcongr; exact hbound ξ
      _ = M * (((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) * ‖𝓕 u ξ‖) := by ring
      _ = M * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) := by rw [hexp]
  refine hle.trans_eq ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM]

/-- Exact norm shift for the Bessel multiplier `besselWeight s` on Schwartz functions:
`‖Λ^s u‖_{H^t} = ‖u‖_{H^{t + s}}`. -/
lemma norm_toBesselPotentialSpaceCLM_besselMultiplier (s t : ℝ) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM t 2
        (SchwartzMap.fourierMultiplierCLM ℂ (besselWeight s) u)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t + s) 2 u‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  congr 2; ext ξ
  rw [fourier_fourierMultiplierCLM_apply (hasTemperateGrowth_besselWeight s), besselWeight_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  congr 3; ring

/-- Directional derivative mapping bound on Schwartz functions:
`‖∂_v u‖_{H^{t - 1}} ≤ 2 π ‖v‖ ‖u‖_{H^t}`. -/
lemma norm_toBesselPotentialSpaceCLM_lineDerivOp_le (t : ℝ) (v : E) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2 (∂_{v} u)‖ ≤
      (2 * π * ‖v‖) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  have hcoeff : 0 ≤ 2 * π * ‖v‖ := by positivity
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    ← ENNReal.toReal_ofReal hcoeff, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t u 2).eLpNorm_ne_top) ?_
  have hle : eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) : ℝ) : ℂ) •
        𝓕 (∂_{v} u) ξ) 2 volume ≤
      eLpNorm (((2 * π * ‖v‖ : ℝ) : ℂ) •
        fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
    refine eLpNorm_mono
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (t - 1) _ 2).aestronglyMeasurable
      fun ξ ↦ ?_
    rw [Pi.smul_apply, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2)),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2)),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖v‖),
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    have hcs : |⟪ξ, v⟫| ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖v‖ := by
      calc |⟪ξ, v⟫| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖v‖ := by
            gcongr; rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hexp : (1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc (1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (2 * π * |⟪ξ, v⟫| * ‖𝓕 u ξ‖)
        ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) *
            (2 * π * ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖v‖) * ‖𝓕 u ξ‖) := by gcongr
      _ = 2 * π * ‖v‖ *
            (((1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) * ‖𝓕 u ξ‖) := by ring
      _ = 2 * π * ‖v‖ * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) := by rw [hexp]
  refine hle.trans_eq ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcoeff]

/-- Multiplication by a Schwartz function is bounded on `H^t` on Schwartz inputs. -/
lemma exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t : ℝ) (f : 𝓢(E, ℂ)) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(E, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  refine ⟨‖BesselPotentialSpace.smulLeftCLM (E := E) (F := ℂ) t f‖, norm_nonneg _, fun u ↦ ?_⟩
  have hEq : SchwartzMap.toBesselPotentialSpaceCLM t 2 (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u) =
      BesselPotentialSpace.smulLeftCLM t f (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) := by
    refine BesselPotentialSpace.ext ?_; ext φ
    rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_smulLeftCLM,
      TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.coe_apply, SchwartzMap.coe_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]; ring
  rw [hEq]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **Plancherel duality pairing in `H^s × H^{-s}` on Schwartz functions.** -/
lemma norm_integral_inner_le_sobolev (s : ℝ) (u v : 𝓢(E, ℂ)) :
    ‖∫ x, inner ℂ (u x) (v x)‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 v‖ := by
  rw [← SchwartzMap.integral_inner_fourier_fourier]
  let fu : Lp ℂ 2 (volume : Measure E) :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).toLp _
  let fv : Lp ℂ 2 (volume : Measure E) :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-s) v 2).toLp _
  have hinner : ∫ ξ, inner ℂ (𝓕 u ξ) (𝓕 v ξ) = inner ℂ fu fv := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).coeFn_toLp,
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-s) v 2).coeFn_toLp] with ξ hξu hξv
    rw [hξu, hξv, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hinner]
  refine (norm_inner_le_norm fu fv).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    SchwartzMap.norm_toBesselPotentialSpaceCLM]

/-- For a real-valued temperate multiplier `m`, `m(D)` is symmetric with respect to the
complex `L²` inner product on Schwartz functions. -/
lemma integral_inner_fourierMultiplierCLM_real_even {m : E → ℝ} (hm : m.HasTemperateGrowth)
    (u v : 𝓢(E, ℂ)) :
    ∫ x, inner ℂ (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (m ξ : ℂ)) u x) (v x) =
      ∫ x, inner ℂ (u x) (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (m ξ : ℂ)) v x) := by
  have hmC : (fun ξ : E ↦ (m ξ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hm
  conv_lhs => rw [← SchwartzMap.integral_inner_fourier_fourier]
  conv_rhs => rw [← SchwartzMap.integral_inner_fourier_fourier]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_fourierMultiplierCLM_apply hmC, fourier_fourierMultiplierCLM_apply hmC,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The `L²` inner product `⟨Λ^{2s} u, u⟩` equals `‖u‖_{H^s}^2` on Schwartz functions. -/
lemma integral_inner_besselMultiplier_self (s : ℝ) (u : 𝓢(E, ℂ)) :
    ∫ x, inner ℂ (SchwartzMap.fourierMultiplierCLM ℂ (besselWeight (2 * s)) u x) (u x) =
      ((‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 : ℝ) : ℂ) := by
  rw [← SchwartzMap.integral_inner_fourier_fourier]
  let fu : Lp ℂ 2 (volume : Measure E) :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).toLp _
  have h1 : ∫ ξ, inner ℂ (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (besselWeight (2 * s)) u) ξ)
      (𝓕 u ξ) = inner ℂ fu fu := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).coeFn_toLp]
      with ξ hξ
    rw [hξ, fourier_fourierMultiplierCLM_apply (hasTemperateGrowth_besselWeight (2 * s)),
      besselWeight_apply, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, map_mul,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (2 * s / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [← hpow, Complex.ofReal_mul]; ring
  rw [h1, inner_self_eq_norm_sq_to_K, Lp.norm_toLp, ← SchwartzMap.norm_toBesselPotentialSpaceCLM,
    Complex.ofReal_pow]; rfl

/-- `L²` norm of a Schwartz function equals its `H^0` norm. -/
lemma integral_inner_self_eq_norm_sobolev_zero (u : 𝓢(E, ℂ)) :
    ∫ x, inner ℂ (u x) (u x) = ((‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ ^ 2 : ℝ) : ℂ) := by
  have h0 := integral_inner_besselMultiplier_self 0 u
  have hbw : besselWeight (E := E) (2 * 0) = fun _ ↦ 1 := by ext ξ; simp [besselWeight]
  rw [hbw, SchwartzMap.fourierMultiplierCLM_const, one_smul] at h0
  exact h0

/-- Exact Fourier-side decomposition of the `H^s` norm on `EuclideanSpace ℝ (Fin n)` into
the `H^{s - 1}` norms of `u` and its coordinate derivatives `∂_j u`. -/
theorem norm_toBesselPotentialSpaceCLM_sq_eq_sum_lineDerivOp {n : ℕ} (s : ℝ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u‖ ^ 2 +
        (2 * π) ^ (-2 : ℤ) * ∑ j : Fin n,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)} u)‖ ^ 2 := by
  have hpt_sq : ∀ (r : ℝ) (v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)),
      ‖(((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 v ξ‖ ^ 2 =
        (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 v ξ‖ ^ 2 := by
    intro r v ξ
    rw [smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2)), mul_pow,
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (r / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  have hsq : ∀ (r : ℝ) (v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 v‖ ^ 2 =
        ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 v ξ‖ ^ 2 := by
    intro r v
    let fv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r v 2).toLp _
    have hL2 : ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 v ξ‖ ^ 2 = ‖fv‖ ^ 2 := by
      have hre : ‖fv‖ ^ 2 = (inner ℂ fv fv).re := by
        rw [inner_self_eq_norm_sq_to_K, ← map_pow, ← RCLike.re_eq_complex_re, RCLike.ofReal_re]
      rw [hre, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner fv fv)]
      refine integral_congr_ae ?_
      filter_upwards [(SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r v 2).coeFn_toLp]
        with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, hpt_sq]
    rw [hL2, Lp.norm_toLp, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  have hint_fn : ∀ (r : ℝ) (v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 v ξ‖ ^ 2) :=
    fun r v ↦ ((SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r v 2).norm.integrable_sq).congr
      (.of_forall fun ξ ↦ hpt_sq r v ξ)
  rw [hsq s u, hsq (s - 1) u]
  simp_rw [hsq (s - 1)]
  have hint_u := hint_fn (s - 1) u
  have hint_j : ∀ j : Fin n, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2) :=
    fun j ↦ hint_fn (s - 1) _
  rw [← integral_finsetSum _ (fun j _ ↦ hint_j j), ← integral_const_mul,
    ← integral_add hint_u ((integrable_finsetSum _ (fun j _ ↦ hint_j j)).const_mul _)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin n, (ξ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ j : Fin n,
      ‖𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ξ‖ ^ 2 =
        (2 * π) ^ 2 * (ξ j) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    intro j
    rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
  simp_rw [hterm]
  have hpi : (2 * π) ^ (-2 : ℤ) * (2 * π) ^ 2 = 1 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      inv_mul_cancel₀ (by positivity)]
  have hsum : (2 * π) ^ (-2 : ℤ) *
      ∑ j : Fin n, (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ((2 * π) ^ 2 * ξ j ^ 2 * ‖𝓕 u ξ‖ ^ 2) =
      (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    calc (2 * π) ^ (-2 : ℤ) *
          ∑ j : Fin n, (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ((2 * π) ^ 2 * ξ j ^ 2 * ‖𝓕 u ξ‖ ^ 2)
        = ((2 * π) ^ (-2 : ℤ) * (2 * π) ^ 2) *
            ((1 + ‖ξ‖ ^ 2) ^ (s - 1) * (∑ j : Fin n, ξ j ^ 2) * ‖𝓕 u ξ‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
          rw [hpi, one_mul, hnorm_sq]
  rw [hsum]
  have hexp : (1 + ‖ξ‖ ^ 2) ^ s = (1 + ‖ξ‖ ^ 2) ^ (s - 1) * (1 + ‖ξ‖ ^ 2) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hexp]; ring

end SchwartzSobolev

section IteratedCommutators

section IterCommDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated commutator of an operator `T` on `𝓢(E, ℂ)` with multiplication by a list of
Schwartz functions:
`iterComm [] T = T`, and `iterComm (f :: fs) T = [iterComm fs T, M_f]`. -/
def iterComm : List 𝓢(E, ℂ) → (𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) → (𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
  | [], T => T
  | f :: fs, T =>
      iterComm fs T ∘L SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) ∘L iterComm fs T

@[simp]
lemma iterComm_nil (T : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) : iterComm [] T = T := rfl

@[simp]
lemma iterComm_cons (f : 𝓢(E, ℂ)) (fs : List 𝓢(E, ℂ)) (T : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) :
    iterComm (f :: fs) T =
      iterComm fs T ∘L SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) ∘L iterComm fs T := rfl

/-- Finite difference shift `ζ ↦ m (ζ + η) - m ζ` in frequency space. -/
private def shiftDiff (η : E) (m : E → ℂ) (ζ : E) : ℂ :=
  m (ζ + η) - m ζ

private lemma hasTemperateGrowth_shiftDiff (η : E) {m : E → ℂ} (hm : m.HasTemperateGrowth) :
    (shiftDiff η m).HasTemperateGrowth := by
  have h1 : (fun ζ : E ↦ m (ζ + η)).HasTemperateGrowth := by
    have hadd : (fun ζ : E ↦ ζ + η).HasTemperateGrowth := by fun_prop
    exact hm.comp hadd
  exact h1.sub hm

omit [NormedSpace ℝ E] in
private lemma shiftDiff_comm (η ζ : E) (m : E → ℂ) :
    shiftDiff η (shiftDiff ζ m) = shiftDiff ζ (shiftDiff η m) := by
  ext z
  simp only [shiftDiff]
  rw [add_right_comm z η ζ]
  ring

omit [NormedSpace ℝ E] in
private lemma shiftDiff_norm_bound {m : E → ℂ} {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ z : E, ‖m z‖ ≤ C * (1 + ‖z‖) ^ d) (η z : E) :
    ‖shiftDiff η m z‖ ≤ (2 * C * (1 + ‖η‖) ^ d) * (1 + ‖z‖) ^ d := by
  have htri : 1 + ‖z + η‖ ≤ (1 + ‖η‖) * (1 + ‖z‖) := by
    have := norm_add_le z η
    nlinarith [norm_nonneg z, norm_nonneg η]
  calc ‖m (z + η) - m z‖ ≤ ‖m (z + η)‖ + ‖m z‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖z + η‖) ^ d + C * (1 + ‖z‖) ^ d := add_le_add (hm _) (hm _)
    _ ≤ C * ((1 + ‖η‖) * (1 + ‖z‖)) ^ d + C * (1 + ‖η‖) ^ d * (1 + ‖z‖) ^ d := by
          gcongr
          exact le_mul_of_one_le_right hC (one_le_pow₀ (by linarith [norm_nonneg η]))
    _ = (2 * C * (1 + ‖η‖) ^ d) * (1 + ‖z‖) ^ d := by rw [mul_pow]; ring

end IterCommDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Recursive Fourier representation of `iterComm fs (fourierMultiplierCLM ℂ m) u`. -/
private def iterConv : List 𝓢(E, ℂ) → (E → ℂ) → 𝓢(E, ℂ) → E → ℂ
  | [], m, u, ξ => m ξ * 𝓕 u ξ
  | f :: fs, m, u, ξ => ∫ η, 𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)

private lemma integrable_one_add_norm_pow_mul_fourier (f : 𝓢(E, ℂ)) (d : ℕ) :
    Integrable (fun η : E ↦ (1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by
  have h1 := (𝓕 f).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (d : ℝ)
  refine (h1.const_mul (2 ^ d : ℝ)).mono' (by fun_prop) (.of_forall fun η ↦ ?_)
  have hle : (1 + ‖η‖) ^ (2 * d) ≤ 2 ^ d * (1 + ‖η‖ ^ 2) ^ d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (1 - ‖η‖)]) d
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
  calc (1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖
      ≤ (2 ^ d * (1 + ‖η‖ ^ 2) ^ d) * ‖𝓕 f η‖ := by gcongr
    _ = 2 ^ d * ((1 + ‖η‖ ^ 2) ^ d * ‖𝓕 f η‖) := by ring

/-- Polynomial growth bound propagated across `iterConv`. -/
private lemma exists_bound_iterConv (fs : List 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) (d : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (m : E → ℂ) (C : ℝ), 0 ≤ C →
      (∀ z : E, ‖m z‖ ≤ C * (1 + ‖z‖) ^ d) →
      ∀ ξ : E, ‖iterConv fs m u ξ‖ ≤ B * C * (1 + ‖ξ‖) ^ d := by
  induction fs with
  | nil =>
    obtain ⟨Cu, hCu⟩ := (𝓕 u).decay' 0 0
    refine ⟨max Cu 0, le_max_right _ _, fun m C hC hm ξ ↦ ?_⟩
    simp only [iterConv, norm_mul]
    have hu : ‖𝓕 u ξ‖ ≤ max Cu 0 := by
      have h0 := hCu ξ
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
    calc ‖m ξ‖ * ‖𝓕 u ξ‖ ≤ (C * (1 + ‖ξ‖) ^ d) * max Cu 0 := by gcongr; exact hm ξ
      _ = max Cu 0 * C * (1 + ‖ξ‖) ^ d := by ring
  | cons f fs ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    have hint := integrable_one_add_norm_pow_mul_fourier f d
    refine ⟨2 * B * ∫ η, (1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖,
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity),
      fun m C hC hm ξ ↦ ?_⟩
    simp only [iterConv]
    have hpt : ∀ η : E, ‖𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)‖ ≤
        (2 * B * C * (1 + ‖ξ‖) ^ d) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by
      intro η
      have hrec := hB (shiftDiff η m) (2 * C * (1 + ‖η‖) ^ d) (by positivity)
        (shiftDiff_norm_bound hC hm η) (ξ - η)
      have hsub : 1 + ‖ξ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ξ‖) := by
        have := norm_sub_le ξ η
        nlinarith [norm_nonneg ξ, norm_nonneg η]
      rw [norm_mul]
      calc ‖𝓕 f η‖ * ‖iterConv fs (shiftDiff η m) u (ξ - η)‖
          ≤ ‖𝓕 f η‖ * (B * (2 * C * (1 + ‖η‖) ^ d) * (1 + ‖ξ - η‖) ^ d) := by gcongr
        _ ≤ ‖𝓕 f η‖ * (B * (2 * C * (1 + ‖η‖) ^ d) * ((1 + ‖η‖) * (1 + ‖ξ‖)) ^ d) := by gcongr
        _ = (2 * B * C * (1 + ‖ξ‖) ^ d) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by
            rw [mul_pow, show 2 * d = d + d by ring, pow_add]; ring
    calc ‖∫ η, 𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)‖
        ≤ ∫ η, ‖𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η, (2 * B * C * (1 + ‖ξ‖) ^ d) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hint.const_mul _) (.of_forall hpt)
      _ = (2 * B * C * (1 + ‖ξ‖) ^ d) * ∫ η, (1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖ :=
          integral_const_mul _ _
      _ = 2 * B * (∫ η, (1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) * C * (1 + ‖ξ‖) ^ d := by ring

/-- Joint continuity in `(shift, ξ)` and linearity in `m` of `iterConv`, proved simultaneously
by induction on `fs`. -/
private lemma iterConv_props (fs : List 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) :
    (∀ {m : E → ℂ}, m.HasTemperateGrowth →
      Continuous (fun p : E × E ↦ iterConv fs (fun ζ ↦ m (ζ + p.1)) u p.2)) ∧
    (∀ {m₁ m₂ : E → ℂ}, m₁.HasTemperateGrowth → m₂.HasTemperateGrowth → ∀ ξ : E,
      iterConv fs (fun ζ ↦ m₁ ζ - m₂ ζ) u ξ = iterConv fs m₁ u ξ - iterConv fs m₂ u ξ) := by
  induction fs with
  | nil =>
    refine ⟨fun {m} hm ↦ ?_, fun {m₁ m₂} _ _ ξ ↦ ?_⟩
    · simp only [iterConv]
      exact (hm.1.continuous.comp (continuous_snd.add continuous_fst)).mul
        ((𝓕 u).continuous.comp continuous_snd)
    · simp only [iterConv]; ring
  | cons f fs ih =>
    obtain ⟨ih_cont, ih_sub⟩ := ih
    have hstep_meas : ∀ {m : E → ℂ}, m.HasTemperateGrowth → ∀ p : E × E,
        Continuous (fun η : E ↦
          𝓕 f η * iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + p.1))) u (p.2 - η)) := by
      intro m hm p
      have hrew : ∀ η : E,
          iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + p.1))) u (p.2 - η) =
            iterConv fs (fun ζ ↦ m (ζ + (p.1 + η))) u (p.2 - η) -
              iterConv fs (fun ζ ↦ m (ζ + p.1)) u (p.2 - η) := by
        intro η
        have h1 : (fun ζ : E ↦ m (ζ + (p.1 + η))).HasTemperateGrowth :=
          hm.comp (by fun_prop)
        have h2 : (fun ζ : E ↦ m (ζ + p.1)).HasTemperateGrowth :=
          hm.comp (by fun_prop)
        have hsd : shiftDiff η (fun ζ ↦ m (ζ + p.1)) =
            fun ζ ↦ m (ζ + (p.1 + η)) - m (ζ + p.1) := by
          ext ζ; simp [shiftDiff, add_assoc, add_comm η p.1]
        rw [hsd, ih_sub h1 h2]
      simp_rw [hrew]
      have hc1 : Continuous (fun η : E ↦ iterConv fs (fun ζ ↦ m (ζ + (p.1 + η))) u (p.2 - η)) :=
        (ih_cont hm).comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.sub continuous_id))
      have hc2 : Continuous (fun η : E ↦ iterConv fs (fun ζ ↦ m (ζ + p.1)) u (p.2 - η)) :=
        (ih_cont hm).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact (𝓕 f).continuous.mul (hc1.sub hc2)
    have hstep_bound : ∀ {m : E → ℂ}, m.HasTemperateGrowth →
        ∃ (d : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (p : E × E) (η : E),
          ‖𝓕 f η * iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + p.1))) u (p.2 - η)‖ ≤
            (K * (1 + ‖p.1‖) ^ d * (1 + ‖p.2‖) ^ d) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by
      intro m hm
      obtain ⟨d, C, hC, hpoly⟩ := hm.norm_iteratedFDeriv_le_uniform 0
      obtain ⟨B, hB0, hB⟩ := exists_bound_iterConv fs u d
      refine ⟨d, 2 * B * C, by positivity, fun p η ↦ ?_⟩
      have hm_shift : ∀ z : E, ‖m (z + p.1)‖ ≤ (C * (1 + ‖p.1‖) ^ d) * (1 + ‖z‖) ^ d := by
        intro z
        have h0 := hpoly 0 le_rfl (z + p.1)
        rw [norm_iteratedFDeriv_zero] at h0
        have htri : 1 + ‖z + p.1‖ ≤ (1 + ‖p.1‖) * (1 + ‖z‖) := by
          have := norm_add_le z p.1
          nlinarith [norm_nonneg z, norm_nonneg p.1]
        calc ‖m (z + p.1)‖ ≤ C * (1 + ‖z + p.1‖) ^ d := h0
          _ ≤ C * ((1 + ‖p.1‖) * (1 + ‖z‖)) ^ d := by gcongr
          _ = (C * (1 + ‖p.1‖) ^ d) * (1 + ‖z‖) ^ d := by rw [mul_pow]; ring
      have hrec := hB (shiftDiff η (fun ζ ↦ m (ζ + p.1)))
        (2 * (C * (1 + ‖p.1‖) ^ d) * (1 + ‖η‖) ^ d) (by positivity)
        (shiftDiff_norm_bound (by positivity) hm_shift η) (p.2 - η)
      have hsub : 1 + ‖p.2 - η‖ ≤ (1 + ‖η‖) * (1 + ‖p.2‖) := by
        have := norm_sub_le p.2 η
        nlinarith [norm_nonneg p.2, norm_nonneg η]
      rw [norm_mul]
      calc ‖𝓕 f η‖ * ‖iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + p.1))) u (p.2 - η)‖
          ≤ ‖𝓕 f η‖ * (B * (2 * (C * (1 + ‖p.1‖) ^ d) * (1 + ‖η‖) ^ d) * (1 + ‖p.2 - η‖) ^ d) := by
            gcongr
        _ ≤ ‖𝓕 f η‖ * (B * (2 * (C * (1 + ‖p.1‖) ^ d) * (1 + ‖η‖) ^ d) *
              ((1 + ‖η‖) * (1 + ‖p.2‖)) ^ d) := by gcongr
        _ = (2 * B * C * (1 + ‖p.1‖) ^ d * (1 + ‖p.2‖) ^ d) *
              ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by
            rw [mul_pow, show 2 * d = d + d by ring, pow_add]; ring
    have hstep_int : ∀ {m : E → ℂ}, m.HasTemperateGrowth → ∀ ξ : E,
        Integrable (fun η : E ↦ 𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)) := by
      intro m hm ξ
      obtain ⟨d, K, hK, hbd⟩ := hstep_bound hm
      have h0 : (fun η : E ↦ 𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η)) =
          fun η ↦ 𝓕 f η * iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + 0))) u (ξ - η) := by
        ext η; simp
      rw [h0]
      refine ((integrable_one_add_norm_pow_mul_fourier f d).const_mul
        (K * (1 + ‖(0 : E)‖) ^ d * (1 + ‖ξ‖) ^ d)).mono'
        (hstep_meas hm (0, ξ)).aestronglyMeasurable (.of_forall fun η ↦ hbd (0, ξ) η)
    refine ⟨fun {m} hm ↦ ?_, fun {m₁ m₂} hm₁ hm₂ ξ ↦ ?_⟩
    · simp only [iterConv]
      obtain ⟨d, K, hK, hbd⟩ := hstep_bound hm
      refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
      let R : ℝ := 1 + ‖p₀.1‖ + ‖p₀.2‖ + 2
      have hR : 0 ≤ R := by positivity
      refine continuousAt_of_dominated (μ := volume)
        (bound := fun η ↦ (K * R ^ d * R ^ d) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖))
        (.of_forall fun p ↦ (hstep_meas hm p).aestronglyMeasurable) ?_
        ((integrable_one_add_norm_pow_mul_fourier f d).const_mul _) (.of_forall fun η ↦ ?_)
      · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
        refine .of_forall fun η ↦ (hbd p η).trans ?_
        have hp1 : 1 + ‖p.1‖ ≤ R := by
          have hdist : ‖p.1 - p₀.1‖ < 1 := by
            have := Metric.mem_ball.mp hp
            rw [Prod.dist_eq, max_lt_iff] at this
            simpa [dist_eq_norm] using this.1
          have := norm_le_norm_sub_add p.1 p₀.1
          linarith [norm_nonneg p₀.2]
        have hp2 : 1 + ‖p.2‖ ≤ R := by
          have hdist : ‖p.2 - p₀.2‖ < 1 := by
            have := Metric.mem_ball.mp hp
            rw [Prod.dist_eq, max_lt_iff] at this
            simpa [dist_eq_norm] using this.2
          have := norm_le_norm_sub_add p.2 p₀.2
          linarith [norm_nonneg p₀.1]
        gcongr
      · have hrew : ∀ p : E × E,
            iterConv fs (shiftDiff η (fun ζ ↦ m (ζ + p.1))) u (p.2 - η) =
              iterConv fs (fun ζ ↦ shiftDiff η m (ζ + p.1)) u (p.2 - η) := by
          intro p; congr 1; ext ζ; simp [shiftDiff, add_right_comm]
        simp_rw [hrew]
        exact (continuous_const.mul ((ih_cont (hasTemperateGrowth_shiftDiff η hm)).comp
          (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).continuousAt
    · simp only [iterConv]
      have hsub_pt : ∀ η : E,
          𝓕 f η * iterConv fs (shiftDiff η (fun ζ ↦ m₁ ζ - m₂ ζ)) u (ξ - η) =
            𝓕 f η * iterConv fs (shiftDiff η m₁) u (ξ - η) -
              𝓕 f η * iterConv fs (shiftDiff η m₂) u (ξ - η) := by
        intro η
        have hsd : shiftDiff η (fun ζ ↦ m₁ ζ - m₂ ζ) =
            fun ζ ↦ shiftDiff η m₁ ζ - shiftDiff η m₂ ζ := by
          ext ζ; simp [shiftDiff]; ring
        rw [hsd, ih_sub (hasTemperateGrowth_shiftDiff η hm₁) (hasTemperateGrowth_shiftDiff η hm₂),
          mul_sub]
      simp_rw [hsub_pt]
      exact integral_sub (hstep_int hm₁ ξ) (hstep_int hm₂ ξ)

/-- Commutation relation of `iterConv` with Schwartz multiplication `f • u`. -/
private lemma iterConv_smulLeftCLM (fs : List 𝓢(E, ℂ)) (f : 𝓢(E, ℂ)) :
    ∀ {m : E → ℂ}, m.HasTemperateGrowth → ∀ (u : 𝓢(E, ℂ)) (ξ : E),
      iterConv fs m (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u) ξ =
        (∫ η, 𝓕 f η * iterConv fs m u (ξ - η)) +
          ∫ η, 𝓕 f η * iterConv fs (shiftDiff η m) u (ξ - η) := by
  induction fs with
  | nil =>
    intro m hm u ξ
    simp only [iterConv]
    rw [SchwartzMap.fourier_smulLeftCLM_apply]
    simp_rw [smul_eq_mul]
    rw [← integral_const_mul]
    obtain ⟨d, C, hC, hpoly⟩ := hm.norm_iteratedFDeriv_le_uniform 0
    obtain ⟨Cu, hCu⟩ := (𝓕 u).decay' 0 0
    have hu_bd : ∀ z : E, ‖𝓕 u z‖ ≤ max Cu 0 := fun z ↦ by
      have h0 := hCu z
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
    have hint1 : Integrable (fun η : E ↦ 𝓕 f η * (m (ξ - η) * 𝓕 u (ξ - η))) := by
      have hint := integrable_one_add_norm_pow_mul_fourier f d
      refine (hint.const_mul (C * (1 + ‖ξ‖) ^ d * max Cu 0)).mono'
        ((𝓕 f).continuous.mul ((hm.1.continuous.comp (continuous_const.sub continuous_id)).mul
          ((𝓕 u).continuous.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (.of_forall fun η ↦ ?_)
      have h0 := hpoly 0 le_rfl (ξ - η)
      rw [norm_iteratedFDeriv_zero] at h0
      have hsub : 1 + ‖ξ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ξ‖) := by
        have := norm_sub_le ξ η
        nlinarith [norm_nonneg ξ, norm_nonneg η]
      have h1 : (1 + ‖η‖) ^ d ≤ (1 + ‖η‖) ^ (2 * d) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg η]) (by omega)
      rw [norm_mul, norm_mul]
      calc ‖𝓕 f η‖ * (‖m (ξ - η)‖ * ‖𝓕 u (ξ - η)‖)
          ≤ ‖𝓕 f η‖ * ((C * (1 + ‖ξ - η‖) ^ d) * max Cu 0) := by gcongr; exact hu_bd _
        _ ≤ ‖𝓕 f η‖ * ((C * ((1 + ‖η‖) * (1 + ‖ξ‖)) ^ d) * max Cu 0) := by gcongr
        _ = (C * (1 + ‖ξ‖) ^ d * max Cu 0) * ((1 + ‖η‖) ^ d * ‖𝓕 f η‖) := by rw [mul_pow]; ring
        _ ≤ (C * (1 + ‖ξ‖) ^ d * max Cu 0) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖) := by gcongr
    have hint2 : Integrable (fun η : E ↦ 𝓕 f η * (shiftDiff η m (ξ - η) * 𝓕 u (ξ - η))) := by
      have heq : (fun η : E ↦ 𝓕 f η * (shiftDiff η m (ξ - η) * 𝓕 u (ξ - η))) =
          fun η ↦ m ξ * (𝓕 f η * 𝓕 u (ξ - η)) - 𝓕 f η * (m (ξ - η) * 𝓕 u (ξ - η)) := by
        ext η; simp [shiftDiff]; ring
      rw [heq]
      have hfst : Integrable (fun η : E ↦ m ξ * (𝓕 f η * 𝓕 u (ξ - η))) := by
        have hint0 := integrable_one_add_norm_pow_mul_fourier f 0
        refine (hint0.const_mul (‖m ξ‖ * max Cu 0)).mono'
          (continuous_const.mul ((𝓕 f).continuous.mul
            ((𝓕 u).continuous.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
          (.of_forall fun η ↦ ?_)
        simp only [mul_zero, pow_zero, one_mul, norm_mul]
        calc ‖m ξ‖ * (‖𝓕 f η‖ * ‖𝓕 u (ξ - η)‖)
            ≤ ‖m ξ‖ * (‖𝓕 f η‖ * max Cu 0) := by gcongr; exact hu_bd _
          _ = ‖m ξ‖ * max Cu 0 * ‖𝓕 f η‖ := by ring
      exact hfst.sub hint1
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [shiftDiff, sub_add_cancel]
    ring
  | cons g gs ih =>
    intro m hm u ξ
    simp only [iterConv]
    have hpt : ∀ ζ : E,
        𝓕 g ζ * iterConv gs (shiftDiff ζ m) (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u) (ξ - ζ) =
          (∫ η, 𝓕 g ζ * (𝓕 f η * iterConv gs (shiftDiff ζ m) u (ξ - ζ - η))) +
            ∫ η, 𝓕 g ζ * (𝓕 f η * iterConv gs (shiftDiff η (shiftDiff ζ m)) u (ξ - ζ - η)) := by
      intro ζ
      rw [ih (hasTemperateGrowth_shiftDiff ζ hm) u (ξ - ζ), mul_add,
        ← integral_const_mul, ← integral_const_mul]
    simp_rw [hpt]
    obtain ⟨d, C, hC, hpoly⟩ := hm.norm_iteratedFDeriv_le_uniform 0
    obtain ⟨B, hB0, hB⟩ := exists_bound_iterConv gs u d
    have hm_bd : ∀ z : E, ‖m z‖ ≤ C * (1 + ‖z‖) ^ d := fun z ↦ by
      simpa [norm_iteratedFDeriv_zero] using hpoly 0 le_rfl z
    have hsh : ∀ a : E, (fun z : E ↦ m (z + a)).HasTemperateGrowth :=
      fun a ↦ hm.comp (by fun_prop)
    have hcont_prod1 : Continuous (fun p : E × E ↦
        𝓕 g p.1 * (𝓕 f p.2 * iterConv gs (shiftDiff p.1 m) u (ξ - p.1 - p.2))) := by
      have hrew : ∀ p : E × E,
          iterConv gs (shiftDiff p.1 m) u (ξ - p.1 - p.2) =
            iterConv gs (fun z ↦ m (z + p.1)) u (ξ - p.1 - p.2) -
              iterConv gs (fun z ↦ m (z + 0)) u (ξ - p.1 - p.2) := by
        intro p
        have hsd : shiftDiff p.1 m = fun z ↦ m (z + p.1) - m (z + 0) := by
          ext z; simp [shiftDiff]
        rw [hsd, (iterConv_props gs u).2 (hsh p.1) (hsh 0)]
      simp_rw [hrew]
      have harg : Continuous (fun p : E × E ↦ ξ - p.1 - p.2) :=
        (continuous_const.sub continuous_fst).sub continuous_snd
      have hzero : Continuous (fun _ : E × E ↦ (0 : E)) := continuous_const
      have hc1 := ((iterConv_props gs u).1 hm).comp (continuous_fst.prodMk harg)
      have hc2 := ((iterConv_props gs u).1 hm).comp (hzero.prodMk harg)
      exact ((𝓕 g).continuous.comp continuous_fst).mul
        (((𝓕 f).continuous.comp continuous_snd).mul (hc1.sub hc2))
    have hcont_prod2 : Continuous (fun p : E × E ↦
        𝓕 g p.1 * (𝓕 f p.2 *
          iterConv gs (shiftDiff p.2 (shiftDiff p.1 m)) u (ξ - p.1 - p.2))) := by
      have hrew : ∀ p : E × E,
          iterConv gs (shiftDiff p.2 (shiftDiff p.1 m)) u (ξ - p.1 - p.2) =
            (iterConv gs (fun z ↦ m (z + (p.1 + p.2))) u (ξ - p.1 - p.2) -
              iterConv gs (fun z ↦ m (z + p.1)) u (ξ - p.1 - p.2)) -
            (iterConv gs (fun z ↦ m (z + p.2)) u (ξ - p.1 - p.2) -
              iterConv gs (fun z ↦ m (z + 0)) u (ξ - p.1 - p.2)) := by
        intro p
        have hsd : shiftDiff p.2 (shiftDiff p.1 m) =
            fun z ↦ (m (z + (p.1 + p.2)) - m (z + p.1)) - (m (z + p.2) - m (z + 0)) := by
          ext z; simp [shiftDiff, add_assoc, add_comm p.2 p.1]; ring
        have h12 : (fun z : E ↦ m (z + (p.1 + p.2)) - m (z + p.1)).HasTemperateGrowth :=
          (hsh (p.1 + p.2)).sub (hsh p.1)
        have h20 : (fun z : E ↦ m (z + p.2) - m (z + 0)).HasTemperateGrowth :=
          (hsh p.2).sub (hsh 0)
        rw [hsd, (iterConv_props gs u).2 h12 h20,
          (iterConv_props gs u).2 (hsh (p.1 + p.2)) (hsh p.1),
          (iterConv_props gs u).2 (hsh p.2) (hsh 0)]
      simp_rw [hrew]
      have harg : Continuous (fun p : E × E ↦ ξ - p.1 - p.2) :=
        (continuous_const.sub continuous_fst).sub continuous_snd
      have hzero : Continuous (fun _ : E × E ↦ (0 : E)) := continuous_const
      have hc12 := ((iterConv_props gs u).1 hm).comp
        ((continuous_fst.add continuous_snd).prodMk harg)
      have hc1 := ((iterConv_props gs u).1 hm).comp (continuous_fst.prodMk harg)
      have hc2 := ((iterConv_props gs u).1 hm).comp (continuous_snd.prodMk harg)
      have hc0 := ((iterConv_props gs u).1 hm).comp (hzero.prodMk harg)
      exact ((𝓕 g).continuous.comp continuous_fst).mul
        (((𝓕 f).continuous.comp continuous_snd).mul ((hc12.sub hc1).sub (hc2.sub hc0)))
    have hint_prod1 : Integrable (fun p : E × E ↦
        𝓕 g p.1 * (𝓕 f p.2 * iterConv gs (shiftDiff p.1 m) u (ξ - p.1 - p.2)))
        (volume.prod volume) := by
      have hprod := (integrable_one_add_norm_pow_mul_fourier g d).mul_prod
        (integrable_one_add_norm_pow_mul_fourier f d)
      refine (hprod.const_mul (2 * B * C * (1 + ‖ξ‖) ^ d)).mono'
        hcont_prod1.aestronglyMeasurable (.of_forall fun ⟨ζ, η⟩ ↦ ?_)
      have hrec := hB (shiftDiff ζ m) (2 * C * (1 + ‖ζ‖) ^ d) (by positivity)
        (shiftDiff_norm_bound hC hm_bd ζ) (ξ - ζ - η)
      have hsub1 : 1 + ‖ξ - ζ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ξ - ζ‖) := by
        have := norm_sub_le (ξ - ζ) η
        nlinarith [norm_nonneg (ξ - ζ), norm_nonneg η]
      have hsub2 : 1 + ‖ξ - ζ‖ ≤ (1 + ‖ζ‖) * (1 + ‖ξ‖) := by
        have := norm_sub_le ξ ζ
        nlinarith [norm_nonneg ξ, norm_nonneg ζ]
      have hsub : 1 + ‖ξ - ζ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ζ‖) * (1 + ‖ξ‖) := by
        nlinarith [norm_nonneg η, norm_nonneg ζ, norm_nonneg ξ]
      have hηd : (1 + ‖η‖) ^ d ≤ (1 + ‖η‖) ^ (2 * d) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg η]) (by omega)
      rw [norm_mul, norm_mul]
      calc ‖𝓕 g ζ‖ * (‖𝓕 f η‖ * ‖iterConv gs (shiftDiff ζ m) u (ξ - ζ - η)‖)
          ≤ ‖𝓕 g ζ‖ * (‖𝓕 f η‖ * (B * (2 * C * (1 + ‖ζ‖) ^ d) * (1 + ‖ξ - ζ - η‖) ^ d)) := by
            gcongr
        _ ≤ ‖𝓕 g ζ‖ * (‖𝓕 f η‖ * (B * (2 * C * (1 + ‖ζ‖) ^ d) *
              ((1 + ‖η‖) * (1 + ‖ζ‖) * (1 + ‖ξ‖)) ^ d)) := by gcongr
        _ = (2 * B * C * (1 + ‖ξ‖) ^ d) *
              (((1 + ‖ζ‖) ^ (2 * d) * ‖𝓕 g ζ‖) * ((1 + ‖η‖) ^ d * ‖𝓕 f η‖)) := by
            rw [mul_pow, mul_pow, show 2 * d = d + d by ring, pow_add]; ring
        _ ≤ (2 * B * C * (1 + ‖ξ‖) ^ d) *
              (((1 + ‖ζ‖) ^ (2 * d) * ‖𝓕 g ζ‖) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖)) := by gcongr
    have hint_prod2 : Integrable (fun p : E × E ↦
        𝓕 g p.1 * (𝓕 f p.2 *
          iterConv gs (shiftDiff p.2 (shiftDiff p.1 m)) u (ξ - p.1 - p.2)))
        (volume.prod volume) := by
      have hprod := (integrable_one_add_norm_pow_mul_fourier g d).mul_prod
        (integrable_one_add_norm_pow_mul_fourier f d)
      refine (hprod.const_mul (4 * B * C * (1 + ‖ξ‖) ^ d)).mono'
        hcont_prod2.aestronglyMeasurable (.of_forall fun ⟨ζ, η⟩ ↦ ?_)
      have hrec := hB (shiftDiff η (shiftDiff ζ m))
        (2 * (2 * C * (1 + ‖ζ‖) ^ d) * (1 + ‖η‖) ^ d) (by positivity)
        (shiftDiff_norm_bound (by positivity) (shiftDiff_norm_bound hC hm_bd ζ) η) (ξ - ζ - η)
      have hsub1 : 1 + ‖ξ - ζ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ξ - ζ‖) := by
        have := norm_sub_le (ξ - ζ) η
        nlinarith [norm_nonneg (ξ - ζ), norm_nonneg η]
      have hsub2 : 1 + ‖ξ - ζ‖ ≤ (1 + ‖ζ‖) * (1 + ‖ξ‖) := by
        have := norm_sub_le ξ ζ
        nlinarith [norm_nonneg ξ, norm_nonneg ζ]
      have hsub : 1 + ‖ξ - ζ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ζ‖) * (1 + ‖ξ‖) := by
        nlinarith [norm_nonneg η, norm_nonneg ζ, norm_nonneg ξ]
      rw [norm_mul, norm_mul]
      calc ‖𝓕 g ζ‖ * (‖𝓕 f η‖ * ‖iterConv gs (shiftDiff η (shiftDiff ζ m)) u (ξ - ζ - η)‖)
          ≤ ‖𝓕 g ζ‖ * (‖𝓕 f η‖ *
              (B * (2 * (2 * C * (1 + ‖ζ‖) ^ d) * (1 + ‖η‖) ^ d) * (1 + ‖ξ - ζ - η‖) ^ d)) := by
            gcongr
        _ ≤ ‖𝓕 g ζ‖ * (‖𝓕 f η‖ *
              (B * (2 * (2 * C * (1 + ‖ζ‖) ^ d) * (1 + ‖η‖) ^ d) *
                ((1 + ‖η‖) * (1 + ‖ζ‖) * (1 + ‖ξ‖)) ^ d)) := by gcongr
        _ = (4 * B * C * (1 + ‖ξ‖) ^ d) *
              (((1 + ‖ζ‖) ^ (2 * d) * ‖𝓕 g ζ‖) * ((1 + ‖η‖) ^ (2 * d) * ‖𝓕 f η‖)) := by
            rw [mul_pow, mul_pow, show 2 * d = d + d by ring, pow_add, pow_add]; ring
    rw [integral_add hint_prod1.integral_prod_left hint_prod2.integral_prod_left]
    conv_lhs => arg 1; rw [integral_integral_swap hint_prod1]
    conv_lhs => arg 2; rw [integral_integral_swap hint_prod2]
    congr 1
    · refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only; rw [sub_right_comm ξ ζ η]; ring
    · refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only; rw [shiftDiff_comm η ζ m, sub_right_comm ξ ζ η]; ring

/-- Exact Fourier representation of `iterComm fs (fourierMultiplierCLM ℂ m) u`. -/
private lemma fourier_iterComm_fourierMultiplierCLM_apply (fs : List 𝓢(E, ℂ)) {m : E → ℂ}
    (hm : m.HasTemperateGrowth) (u : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (iterComm fs (SchwartzMap.fourierMultiplierCLM ℂ m) u) ξ = iterConv fs m u ξ := by
  induction fs generalizing u ξ with
  | nil =>
    exact fourier_fourierMultiplierCLM_apply hm u ξ
  | cons f fs ih =>
    simp only [iterComm_cons, ContinuousLinearMap.comp_apply, sub_apply]
    rw [← FourierTransform.fourierCLM_apply (R := ℂ), map_sub,
      FourierTransform.fourierCLM_apply, FourierTransform.fourierCLM_apply, sub_apply,
      ih (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) u), SchwartzMap.fourier_smulLeftCLM_apply]
    simp_rw [smul_eq_mul, ih u]
    rw [iterConv_smulLeftCLM fs f hm u ξ, add_sub_cancel_left]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Mean value theorem + Peetre bound on the `k`-th derivative of the frequency shift difference
`shiftDiff η m`. -/
private lemma norm_iteratedFDeriv_shiftDiff_le {m : E → ℂ} (hm : ContDiff ℝ ∞ m)
    {k : ℕ} {r M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ξ : E, ‖iteratedFDeriv ℝ (k + 1) m ξ‖ ≤
      M * (1 + ‖ξ‖ ^ 2) ^ ((r - (k + 1 : ℕ)) / 2))
    (η ζ : E) :
    ‖iteratedFDeriv ℝ k (shiftDiff η m) ζ‖ ≤
      (M * 2 ^ |((r - (k + 1 : ℕ)) / 2)| * ‖η‖ *
        (1 + ‖η‖ ^ 2) ^ |((r - (k + 1 : ℕ)) / 2)|) *
        (1 + ‖ζ‖ ^ 2) ^ ((r - 1 - (k : ℕ)) / 2) := by
  have hm_shift : ContDiff ℝ ∞ (fun z : E ↦ m (z + η)) :=
    hm.comp (contDiff_id.add contDiff_const)
  have hsd_deriv : iteratedFDeriv ℝ k (shiftDiff η m) ζ =
      iteratedFDeriv ℝ k m (ζ + η) - iteratedFDeriv ℝ k m ζ := by
    change iteratedFDeriv ℝ k ((fun z ↦ m (z + η)) - m) ζ = _
    rw [iteratedFDeriv_sub_apply (hm_shift.contDiffAt.of_le (mod_cast le_top))
      (hm.contDiffAt.of_le (mod_cast le_top)), iteratedFDeriv_comp_add_right]
  rw [hsd_deriv]
  set g := iteratedFDeriv ℝ k m
  set q : ℝ := (r - (k + 1 : ℕ)) / 2
  have hg_diff : Differentiable ℝ g :=
    (hm.iteratedFDeriv_right (m := 1) (mod_cast le_top)).differentiable one_ne_zero
  have hseg : ∀ z ∈ segment ℝ ζ (ζ + η),
      ‖fderiv ℝ g z‖ ≤ M * 2 ^ |q| * (1 + ‖η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q := by
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ ζ (ζ + η)).subset hz
    have hpt : (1 - t) • ζ + t • (ζ + η) = ζ + t • η := by
      rw [smul_add, sub_smul, one_smul]; abel
    dsimp only
    rw [hpt]
    have hpeetre : (1 + ‖ζ + t • η‖ ^ 2) ^ q ≤
        2 ^ |q| * (1 + ‖t • η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q := by
      have hp := TauCeti.one_add_norm_add_sq_rpow_le_mul (2 * q) ζ (t • η)
      rw [mul_div_cancel_left₀ q two_ne_zero, abs_mul, abs_of_pos zero_lt_two,
        mul_div_cancel_left₀ |q| two_ne_zero] at hp
      exact hp.trans_eq (by ring)
    have htnorm : ‖t • η‖ ≤ ‖η‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg η) ht.2
    have htpow : (1 + ‖t • η‖ ^ 2) ^ |q| ≤ (1 + ‖η‖ ^ 2) ^ |q| := by
      gcongr
    calc ‖iteratedFDeriv ℝ (k + 1) m (ζ + t • η)‖
        ≤ M * (1 + ‖ζ + t • η‖ ^ 2) ^ q := hbound _
      _ ≤ M * (2 ^ |q| * (1 + ‖t • η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q) := by gcongr
      _ ≤ M * (2 ^ |q| * (1 + ‖η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q) := by gcongr
      _ = M * 2 ^ |q| * (1 + ‖η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg_diff z).hasFDerivAt.hasFDerivWithinAt) hseg
    (convex_segment ζ (ζ + η)) (left_mem_segment ℝ ζ (ζ + η)) (right_mem_segment ℝ ζ (ζ + η))
  have hexp : q = (r - 1 - (k : ℕ)) / 2 := by
    dsimp [q]; push_cast; ring
  rw [add_sub_cancel_left] at hmvt
  calc ‖g (ζ + η) - g ζ‖
      ≤ (M * 2 ^ |q| * (1 + ‖η‖ ^ 2) ^ |q| * (1 + ‖ζ‖ ^ 2) ^ q) * ‖η‖ := hmvt
    _ = (M * 2 ^ |q| * ‖η‖ * (1 + ‖η‖ ^ 2) ^ |q|) * (1 + ‖ζ‖ ^ 2) ^ ((r - 1 - (k : ℕ)) / 2) := by
        rw [hexp]; ring

/-- Weighted Cauchy–Schwarz inequality for Lebesgue integrals in `ℝ≥0∞`. -/
private lemma lintegral_mul_rpow_two_le {w : E → ℝ} {G : E → ℝ≥0∞}
    (hw_cont : Continuous w) (hw_nn : ∀ η, 0 ≤ w η) (hw_int : Integrable w)
    (hG_meas : Measurable G) :
    (∫⁻ η, ENNReal.ofReal (w η) * G η) ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ η, w η) * ∫⁻ η, ENNReal.ofReal (w η) * G η ^ (2 : ℝ) := by
  have hsqrt_meas : AEMeasurable (fun η : E ↦ ENNReal.ofReal (Real.sqrt (w η))) volume :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp hw_cont)).aemeasurable
  have hfac : ∀ η, ENNReal.ofReal (w η) * G η =
      ENNReal.ofReal (Real.sqrt (w η)) * (ENNReal.ofReal (Real.sqrt (w η)) * G η) := fun η ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hw_nn η)]
  simp_rw [hfac]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hsqrt_meas (hsqrt_meas.mul hG_meas.aemeasurable)
  have hA : ∫⁻ η, ENNReal.ofReal (Real.sqrt (w η)) ^ (2 : ℝ) = ENNReal.ofReal (∫ η, w η) := by
    have hrew : ∀ η, ENNReal.ofReal (Real.sqrt (w η)) ^ (2 : ℝ) = ENNReal.ofReal (w η) := fun η ↦ by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hw_nn η)]
    simp_rw [hrew]
    exact (ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall hw_nn)).symm
  have hB : ∫⁻ η, (ENNReal.ofReal (Real.sqrt (w η)) * G η) ^ (2 : ℝ) =
      ∫⁻ η, ENNReal.ofReal (w η) * G η ^ (2 : ℝ) := by
    refine lintegral_congr fun η ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hw_nn η)]
  calc (∫⁻ η, ENNReal.ofReal (Real.sqrt (w η)) *
        (ENNReal.ofReal (Real.sqrt (w η)) * G η)) ^ (2 : ℝ)
      ≤ ((∫⁻ η, ENNReal.ofReal (Real.sqrt (w η)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ η, (ENNReal.ofReal (Real.sqrt (w η)) * G η) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
          (2 : ℝ) := ENNReal.rpow_le_rpow hcs zero_le_two
    _ = (∫⁻ η, ENNReal.ofReal (Real.sqrt (w η)) ^ (2 : ℝ)) *
          (∫⁻ η, (ENNReal.ofReal (Real.sqrt (w η)) * G η) ^ (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = ENNReal.ofReal (∫ η, w η) * ∫⁻ η, ENNReal.ofReal (w η) * G η ^ (2 : ℝ) := by
        rw [hA, hB]

/-- Pointwise Peetre + Cauchy–Schwarz bound for weighted `L²` convolution with `𝓕 f`. -/
private lemma lintegral_peetre_conv_sq_le (f : 𝓢(E, ℂ)) (s_out : ℝ)
    (g : E → ℂ) (ξ : E)
    (hG_meas : Measurable fun η : E ↦
      ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ) :
    (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖∫ η, 𝓕 f η * g η‖ₑ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 ^ |s_out|) *
        ENNReal.ofReal (∫ η, (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
        ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
          (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ) ^ (2 : ℝ) := by
  have hw_cont : Continuous (fun η : E ↦ (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2))).mul (𝓕 f).continuous.norm
  have h1 : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖∫ η, 𝓕 f η * g η‖ₑ ≤
      ENNReal.ofReal (2 ^ (|s_out| / 2)) *
        ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
          (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ) := by
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖∫ η, 𝓕 f η * g η‖ₑ
        ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ∫⁻ η, ‖𝓕 f η * g η‖ₑ := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ η, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * (‖𝓕 f η‖ₑ * ‖g η‖ₑ) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun η ↦ by rw [eNorm_mul]
      _ ≤ ∫⁻ η, ENNReal.ofReal (2 ^ (|s_out| / 2)) *
            (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
              (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ)) := by
          refine lintegral_mono fun η ↦ ?_
          have hpeetre : (1 + ‖ξ‖ ^ 2) ^ (s_out / 2) ≤
              2 ^ (|s_out| / 2) * (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) *
                (1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2) := by
            have hp := TauCeti.one_add_norm_sq_rpow_le_mul_sub s_out ξ (ξ - η)
            rwa [sub_sub_cancel] at hp
          have hcoeff : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖𝓕 f η‖ₑ ≤
              ENNReal.ofReal (2 ^ (|s_out| / 2)) *
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
                ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal <|
              (mul_le_mul_of_nonneg_right hpeetre (norm_nonneg _)).trans_eq (by ring)
          rw [← mul_assoc]
          calc (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖𝓕 f η‖ₑ) * ‖g η‖ₑ
              ≤ (ENNReal.ofReal (2 ^ (|s_out| / 2)) *
                  ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
                  ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2))) * ‖g η‖ₑ := by gcongr
            _ = _ := by simp only [mul_assoc]
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcs2 := lintegral_mul_rpow_two_le hw_cont (fun η ↦ by positivity)
    ((𝓕 f).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (|s_out| / 2)) hG_meas
  have h2 : ((2 : ℝ) ^ (|s_out| / 2)) ^ (2 : ℕ) = (2 : ℝ) ^ |s_out| := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (|s_out| / 2)) 2, ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have htwo : ENNReal.ofReal ((2 : ℝ) ^ (|s_out| / 2)) ^ (2 : ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ |s_out|) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), h2]
  calc (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) * ‖∫ η, 𝓕 f η * g η‖ₑ) ^ (2 : ℝ)
      ≤ (ENNReal.ofReal (2 ^ (|s_out| / 2)) *
          ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
            (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 zero_le_two
    _ = ENNReal.ofReal (2 ^ |s_out|) *
          (∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
            (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ)) ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, htwo]
    _ ≤ ENNReal.ofReal (2 ^ |s_out|) *
          (ENNReal.ofReal (∫ η, (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
            ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖) *
              (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) * ‖g η‖ₑ) ^ (2 : ℝ)) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- Squared weighted `L²` bound on `iterConv fs m u`, proved by induction on `fs` using
Peetre's inequality, Cauchy–Schwarz, Tonelli, and translation invariance. -/
private lemma exists_lintegral_iterConv_le (fs : List 𝓢(E, ℂ)) :
    ∀ (r t : ℝ), ∃ C, 0 ≤ C ∧ ∀ {m : E → ℂ} {M : ℝ},
      m.HasTemperateGrowth → 0 ≤ M →
      (∀ ξ : E, ‖iteratedFDeriv ℝ fs.length m ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ ((r - (fs.length : ℕ)) / 2)) →
      ∀ u : 𝓢(E, ℂ),
        ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - (r - (fs.length : ℕ))) / 2)) *
            ‖iterConv fs m u ξ‖ₑ) ^ (2 : ℝ) ≤
          ENNReal.ofReal ((C * M) ^ 2) *
            ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ) := by
  induction fs with
  | nil =>
    intro r t
    refine ⟨1, zero_le_one, fun {m M} _ hM hbd u ↦ ?_⟩
    simp only [List.length_nil, Nat.cast_zero, sub_zero, one_mul, iterConv]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    have h0 : ‖m ξ‖ ≤ M * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
      simpa [norm_iteratedFDeriv_zero] using hbd ξ
    have hpt : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2)) * ‖m ξ * 𝓕 u ξ‖ₑ ≤
        ENNReal.ofReal M * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) := by
      rw [eNorm_mul, ← mul_assoc, ← ofReal_norm]
      have h1 : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2)) * ENNReal.ofReal ‖m ξ‖ ≤
          ENNReal.ofReal M * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (1 + ‖ξ‖ ^ 2) ^ (r / 2) =
            (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * ‖m ξ‖
            ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (M * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := by gcongr
          _ = M * ((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2) * (1 + ‖ξ‖ ^ 2) ^ (r / 2)) := by ring
          _ = M * (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by rw [hexp]
      rw [← mul_assoc]; gcongr
    calc (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - r) / 2)) * ‖m ξ * 𝓕 u ξ‖ₑ) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal M * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ)) ^
            (2 : ℝ) := ENNReal.rpow_le_rpow hpt zero_le_two
      _ = ENNReal.ofReal M ^ (2 : ℝ) *
            (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
      _ = ENNReal.ofReal (M ^ 2) *
            (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hM]
  | cons f fs ih =>
    intro r t
    obtain ⟨C₀, hC₀0, hC₀⟩ := ih (r - 1) t
    set k : ℕ := fs.length
    set s_out : ℝ := t - (r - ((k + 1 : ℕ) : ℝ))
    set q : ℝ := (r - ((k + 1 : ℕ) : ℝ)) / 2
    have hs_eq : s_out = t - (r - 1 - (k : ℝ)) := by dsimp [s_out]; push_cast; ring
    let w : E → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖𝓕 f η‖
    let α : E → ℝ := fun η ↦ ‖η‖ * (1 + ‖η‖ ^ 2) ^ |q|
    have hw_cont : Continuous w :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + _ ^ 2))).mul (𝓕 f).continuous.norm
    have hα_cont : Continuous α :=
      continuous_norm.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + _ ^ 2)))
    have hwα_int : Integrable (fun η ↦ w η * α η ^ 2) := by
      have h1 := (𝓕 f).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume)
        (|s_out| / 2 + 1 + 2 * |q|)
      refine h1.mono' (hw_cont.mul (hα_cont.pow 2)).aestronglyMeasurable (.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hη2 : ‖η‖ ^ 2 ≤ 1 + ‖η‖ ^ 2 := by linarith
      have hexp : (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * (1 + ‖η‖ ^ 2) *
          ((1 + ‖η‖ ^ 2) ^ |q|) ^ 2 = (1 + ‖η‖ ^ 2) ^ (|s_out| / 2 + 1 + 2 * |q|) := by
        calc (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * (1 + ‖η‖ ^ 2) * ((1 + ‖η‖ ^ 2) ^ |q|) ^ 2
            = (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * (1 + ‖η‖ ^ 2) ^ (1 : ℝ) *
                (1 + ‖η‖ ^ 2) ^ (|q| * (2 : ℕ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ |q|) 2,
                ← Real.rpow_mul (by positivity)]
          _ = (1 + ‖η‖ ^ 2) ^ (|s_out| / 2 + 1 + 2 * |q|) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
              congr 1; push_cast; ring
      calc w η * α η ^ 2
          = (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * ‖η‖ ^ 2 * ((1 + ‖η‖ ^ 2) ^ |q|) ^ 2 * ‖𝓕 f η‖ := by
            dsimp [w, α]; rw [mul_pow]; ring
        _ ≤ (1 + ‖η‖ ^ 2) ^ (|s_out| / 2) * (1 + ‖η‖ ^ 2) *
              ((1 + ‖η‖ ^ 2) ^ |q|) ^ 2 * ‖𝓕 f η‖ := by gcongr
        _ = (1 + ‖η‖ ^ 2) ^ (|s_out| / 2 + 1 + 2 * |q|) * ‖𝓕 f η‖ := by rw [hexp]
    let I₁ : ℝ := ∫ η, w η
    let I₂ : ℝ := ∫ η, w η * α η ^ 2
    have hI₁ : 0 ≤ I₁ := integral_nonneg fun η ↦ by dsimp [w]; positivity
    have hI₂ : 0 ≤ I₂ := integral_nonneg fun η ↦ by dsimp [w, α]; positivity
    let C : ℝ := Real.sqrt (2 ^ |s_out| * 2 ^ (2 * |q|) * I₁ * I₂) * C₀
    refine ⟨C, by positivity, fun {m M} hm hM hbd u ↦ ?_⟩
    have hC_sq : (C * M) ^ 2 = 2 ^ |s_out| * I₁ * (2 ^ (2 * |q|) * (C₀ * M) ^ 2 * I₂) := by
      dsimp [C]; rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hcont : Continuous (fun p : E × E ↦ iterConv fs (shiftDiff p.2 m) u (p.1 - p.2)) := by
      have hsh : ∀ a : E, (fun ζ : E ↦ m (ζ + a)).HasTemperateGrowth :=
        fun a ↦ hm.comp (by fun_prop)
      have hrew : ∀ p : E × E,
          iterConv fs (shiftDiff p.2 m) u (p.1 - p.2) =
            iterConv fs (fun ζ ↦ m (ζ + p.2)) u (p.1 - p.2) -
              iterConv fs (fun ζ ↦ m (ζ + 0)) u (p.1 - p.2) := by
        intro p
        have hsd : shiftDiff p.2 m = fun ζ ↦ m (ζ + p.2) - m (ζ + 0) := by
          ext ζ; simp [shiftDiff]
        rw [hsd, (iterConv_props fs u).2 (hsh p.2) (hsh 0)]
      simp_rw [hrew]
      have hzero : Continuous (fun _ : E × E ↦ (0 : E)) := continuous_const
      exact (((iterConv_props fs u).1 hm).comp
        (continuous_snd.prodMk (continuous_fst.sub continuous_snd))).sub
        (((iterConv_props fs u).1 hm).comp
          (hzero.prodMk (continuous_fst.sub continuous_snd)))
    have hF_meas : Measurable (Function.uncurry fun ξ η : E ↦
        ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
          ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) :=
      (ENNReal.continuous_ofReal.comp
        (((continuous_const.add ((continuous_fst.sub continuous_snd).norm.pow 2)).rpow_const
          fun p ↦ Or.inl (ne_of_gt
            (by positivity : (0 : ℝ) < 1 + ‖p.1 - p.2‖ ^ 2))))).measurable.mul
        (continuous_eNorm.comp hcont).measurable
    have hG_meas : ∀ ξ : E, Measurable (fun η : E ↦
        ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
          ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) := fun ξ ↦
      (ENNReal.continuous_ofReal.comp
        (((continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2)).rpow_const
          fun η ↦ Or.inl (ne_of_gt
            (by positivity : (0 : ℝ) < 1 + ‖ξ - η‖ ^ 2))))).measurable.mul
        (continuous_eNorm.comp
          (hcont.comp
            ((continuous_const : Continuous fun _ : E ↦ ξ).prodMk continuous_id))).measurable
    have hton_meas : AEMeasurable (Function.uncurry fun ξ η : E ↦
        ENNReal.ofReal (w η) * (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
          ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ)) (volume.prod volume) :=
      (((ENNReal.continuous_ofReal.comp hw_cont).measurable.comp measurable_snd).mul
        (hF_meas.pow_const (2 : ℝ))).aemeasurable
    have hlen : t - (r - (((f :: fs).length : ℕ) : ℝ)) = s_out := by simp [s_out, k]
    rw [hlen]
    calc ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) *
            ‖iterConv (f :: fs) m u ξ‖ₑ) ^ (2 : ℝ)
        ≤ ∫⁻ ξ, ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ∫⁻ η, ENNReal.ofReal (w η) *
              (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ) :=
          lintegral_mono fun ξ ↦
            lintegral_peetre_conv_sq_le f s_out (fun η ↦ iterConv fs (shiftDiff η m) u (ξ - η)) ξ
              (hG_meas ξ)
      _ = ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (w η) *
              (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ∫⁻ η, ∫⁻ ξ, ENNReal.ofReal (w η) *
              (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ) := by
          rw [lintegral_lintegral_swap hton_meas]
      _ = ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ∫⁻ η, ENNReal.ofReal (w η) *
              ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ) := by
          congr 1; refine lintegral_congr fun η ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ∫⁻ η, ENNReal.ofReal (w η) *
              (ENNReal.ofReal ((C₀ * (M * 2 ^ |q| * α η)) ^ 2) *
                ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ)) := by
          gcongr with η
          have htr : ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u (ξ - η)‖ₑ) ^ (2 : ℝ) =
              ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u ξ‖ₑ) ^ (2 : ℝ) :=
            lintegral_sub_right_eq_self (fun ζ ↦
              (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s_out / 2)) *
                ‖iterConv fs (shiftDiff η m) u ζ‖ₑ) ^ (2 : ℝ)) η
          rw [htr, hs_eq]
          exact hC₀ (hasTemperateGrowth_shiftDiff η hm) (by positivity)
            (fun ζ ↦ (norm_iteratedFDeriv_shiftDiff_le hm.1 hM hbd η ζ).trans_eq
              (by dsimp [q, α]; ring)) u
      _ = ENNReal.ofReal (2 ^ |s_out|) * ENNReal.ofReal I₁ *
            ((∫⁻ η, ENNReal.ofReal (2 ^ (2 * |q|) * (C₀ * M) ^ 2 * (w η * α η ^ 2))) *
              ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ)) := by
          congr 1
          simp_rw [← mul_assoc]
          have hmeas_lhs : Measurable fun η : E ↦
              ENNReal.ofReal (w η) * ENNReal.ofReal ((C₀ * M * 2 ^ |q| * α η) ^ 2) :=
            (ENNReal.continuous_ofReal.comp hw_cont).measurable.mul
              (ENNReal.continuous_ofReal.comp ((continuous_const.mul hα_cont).pow 2)).measurable
          rw [lintegral_mul_const _ hmeas_lhs]
          congr 1
          refine lintegral_congr fun η ↦ ?_
          rw [← ENNReal.ofReal_mul (by dsimp [w]; positivity)]
          congr 1
          have h2q : ((2 : ℝ) ^ |q|) ^ 2 = (2 : ℝ) ^ (2 * |q|) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ |q|) 2, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          calc w η * (C₀ * M * 2 ^ |q| * α η) ^ 2
              = (2 ^ |q|) ^ 2 * (C₀ * M) ^ 2 * w η * α η ^ 2 := by ring
            _ = 2 ^ (2 * |q|) * (C₀ * M) ^ 2 * w η * α η ^ 2 := by rw [h2q]
      _ = ENNReal.ofReal ((C * M) ^ 2) *
            ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ) := by
          have hint_eq : ∫⁻ η, ENNReal.ofReal (2 ^ (2 * |q|) * (C₀ * M) ^ 2 * (w η * α η ^ 2)) =
              ENNReal.ofReal (2 ^ (2 * |q|) * (C₀ * M) ^ 2 * I₂) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hwα_int.const_mul _)
              (.of_forall fun η ↦ by dsimp [w, α]; positivity), integral_const_mul]
          rw [hint_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← hC_sq]

/-- **Master $K$-fold Fourier multiplier commutator estimate.**
For any list `fs : List 𝓢(E, ℂ)` of length `K` and any `r, t : ℝ`, there exists `C ≥ 0`
(independent of `m` and `u`) such that whenever `m` has temperate growth and satisfies the
`K`-th derivative bound `‖D^K m(ξ)‖ ≤ M ⟨ξ⟩^{r - K}`, the iterated commutator satisfies
`‖iterComm fs (m(D)) u‖_{H^{t - (r - K)}} ≤ C * M * ‖u‖_{H^t}`. -/
theorem exists_norm_iterComm_fourierMultiplierCLM_le (fs : List 𝓢(E, ℂ)) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {m : E → ℂ} {M : ℝ}, m.HasTemperateGrowth → 0 ≤ M →
      (∀ ξ : E, ‖iteratedFDeriv ℝ fs.length m ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ ((r - (fs.length : ℕ)) / 2)) →
      ∀ u : 𝓢(E, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - (r - (fs.length : ℕ))) 2
            (iterComm fs (SchwartzMap.fourierMultiplierCLM ℂ m) u)‖ ≤
          C * M * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_iterConv_le fs r t
  refine ⟨C, hC0, fun {m M} hm hM hbd u ↦ ?_⟩
  have hnorm_eq : ∀ (s : ℝ) (v : 𝓢(E, ℂ)),
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 v ξ) 2 volume =
        (∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖𝓕 v ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro s v
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s v 2).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; refine lintegral_congr fun ξ ↦ ?_
    rw [smul_eq_mul, eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    hnorm_eq, hnorm_eq, ← ENNReal.toReal_ofReal (mul_nonneg hC0 hM), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ?_ ?_
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← hnorm_eq t u]
    exact (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t u 2).eLpNorm_ne_top
  · simp_rw [fourier_iterComm_fourierMultiplierCLM_apply fs hm u]
    calc (∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - (r - (fs.length : ℕ))) / 2)) *
            ‖iterConv fs m u ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((C * M) ^ 2) *
            ∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hC hm hM hbd u) (by positivity)
      _ = ENNReal.ofReal ((C * M) ^ 2) ^ (1 / 2 : ℝ) *
            (∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (C * M) *
            (∫⁻ ξ, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖𝓕 u ξ‖ₑ) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_pow (mul_nonneg hC0 hM), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Disjoint-support smoothing via $K$-fold commutators.**
If `χ` and a nested cutoff chain `ψ :: fs` satisfy `χ * ψ = χ`, `χ * f = χ` for all `f ∈ fs`,
and `b * a = b` for every adjacent pair `(a, b)` in `ψ :: fs`, then
`M_χ ∘ T ∘ (1 - M_ψ) = (-1)^(fs.length + 1) • (M_χ ∘ iterComm (ψ :: fs) T)`. -/
theorem smulLeftCLM_comp_one_sub_eq_iterComm (χ : 𝓢(E, ℂ)) :
    ∀ (fs : List 𝓢(E, ℂ)) (ψ : 𝓢(E, ℂ)) (T : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)),
      (∀ x, χ x * ψ x = χ x) → (∀ f ∈ fs, ∀ x, χ x * f x = χ x) →
      List.IsChain (fun a b ↦ ∀ x, b x * a x = b x) (ψ :: fs) →
      SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L T ∘L
          (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ)) =
        ((-1 : ℂ) ^ (fs.length + 1)) •
          (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L iterComm (ψ :: fs) T) := by
  have hmul : ∀ (a b : 𝓢(E, ℂ)), (∀ x, a x * b x = a x) →
      SchwartzMap.smulLeftCLM ℂ (a : E → ℂ) ∘L SchwartzMap.smulLeftCLM ℂ (b : E → ℂ) =
        SchwartzMap.smulLeftCLM ℂ (a : E → ℂ) := fun a b hab ↦ by
    ext u x
    simp only [ContinuousLinearMap.comp_apply,
      SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul, ← mul_assoc, hab]
  intro fs
  induction fs with
  | nil =>
    intro ψ T hχψ _ _
    ext u x
    simp only [List.length_nil, zero_add, pow_one, neg_smul, one_smul, iterComm_cons, iterComm_nil,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_apply, neg_apply, map_sub]
    have hcomp := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦ L (T u) x) (hmul χ ψ hχψ)
    simp only [ContinuousLinearMap.comp_apply] at hcomp; rw [hcomp]; ring
  | cons ψ' fs ih =>
    intro ψ T hχψ hχfs hchain
    have hψ'ψ : ∀ x, ψ' x * ψ x = ψ' x := (List.isChain_cons_cons.mp hchain).1
    have hih := ih ψ' T (hχfs ψ' (by simp)) (fun f hf ↦ hχfs f (by simp [hf]))
      (List.isChain_cons_cons.mp hchain).2
    have honesub : (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ' : E → ℂ)) ∘L
        (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ)) =
        ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ) := by
      ext u x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_apply,
        SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply ψ'.hasTemperateGrowth, smul_eq_mul]
      calc u x - ψ x * u x - ψ' x * (u x - ψ x * u x)
          = u x - ψ x * u x - (ψ' x * u x - (ψ' x * ψ x) * u x) := by ring
        _ = u x - ψ x * u x := by rw [hψ'ψ]; ring
    have hstep : SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L iterComm (ψ :: ψ' :: fs) T =
        -(SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L iterComm (ψ' :: fs) T ∘L
          (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ))) := by
      ext u x; conv_lhs => rw [iterComm_cons]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        sub_apply, neg_apply, map_sub]
      have hcomp := congrArg (fun L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) ↦
        L (iterComm (ψ' :: fs) T u) x) (hmul χ ψ hχψ)
      simp only [ContinuousLinearMap.comp_apply] at hcomp; rw [hcomp]; ring
    calc SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L T ∘L
            (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ))
        = (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L T ∘L
            (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ' : E → ℂ))) ∘L
            (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ)) := by
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, honesub]
      _ = ((-1 : ℂ) ^ (fs.length + 1)) •
            (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L iterComm (ψ' :: fs) T ∘L
              (ContinuousLinearMap.id ℂ 𝓢(E, ℂ) - SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ))) := by
          rw [hih, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
      _ = ((-1 : ℂ) ^ ((ψ' :: fs).length + 1)) •
            (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ∘L iterComm (ψ :: ψ' :: fs) T) := by
          rw [hstep, smul_neg, List.length_cons, pow_succ (a := (-1 : ℂ)) (fs.length + 1),
            mul_neg_one, neg_smul, neg_neg]

end IteratedCommutators

end ProbabilityTheory
