module

public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.LightConeGeometry

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Bourgain–Demeter / Pramanik–Seeger $\ell^2(L^p)$ Decoupling for the Truncated Light Cone

Full $(\ell^2, L^p)$ decoupling for the truncated light cone in all ambient dimensions
$\mathbb{R}^{d+2}$ ($d \ge 1$, $2 \le p \le 2(d + 2)/d$) unconditionally under standard Lean axioms,
via Pramanik–Seeger $K$-adic induction on `LightConeGeometry`:

1. **Base case and $K$-adic slab induction**: single-sector decoupling (`N = 1`) and $m$-step
   $K$-adic Lorentz-rescaling induction (`hasLpDecoupling_nullConeSlab_kadic`) combining
   `hasLpDecoupling_nullConeSlab`, `hasLpDecoupling_of_lightConeLorentzMap`,
   `coneGridCenter_refine`, and `HasLpDecoupling.biUnion`.
2. **Smooth radial-$v$ slab partition of unity and $K^m$-scale decoupling**: Schwartz Fourier
   multiplier decomposition into $O(K^2)$ narrow $v$-slabs (`eLpNorm_conv_le_of_integrable`,
   `integral_norm_fourierInv_schwartzAffine`, `ae_eq_convolution_of_fourier_eq_one`).
3. **Full null-cone and Euclidean light-cone decoupling**: general $N \ge 1$ reduction
   (`bourgainDemeter_nullCone_decoupling`) and Euclidean light-cone decoupling over a finite
   rotated sector cover (`bourgainDemeter_euclidCone_decoupling`).

## Main definitions

* None (all decoupling theorems operate on `nullConeSectorNbhd`, `euclidConeNbhd`,
  `HasLpDecoupling`, and `fourierSupportedIn` from `LightConeGeometry`).

## Main results

* `DecouplingOscillatoryCore.bourgainDemeter_nullCone_decoupling_one`
* `DecouplingOscillatoryCore.bourgainDemeter_nullCone_decoupling`
* `DecouplingOscillatoryCore.bourgainDemeter_euclidCone_decoupling`

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Annals of
  Mathematics **182** (2015), 351–389.
* M. Pramanik and A. Seeger, *$L^p$ regularity of averages over curves and bounds for associated
  maximal operators*, American Journal of Mathematics **129** (2007), 61–103.
-/

open Set Function Finset Filter MeasureTheory
open scoped BigOperators ENNReal NNReal FourierTransform ContDiff SchwartzMap Convolution
open scoped Topology

public section

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.MeasureTheory

/-! ### Section 1: Base Case and Convolution-Multiplier Decomposition Algebra -/

section BaseAndMultipliers

/-- Base case `N = 1` of Bourgain–Demeter `(ℓ^2, L^p)` decoupling for the truncated null cone in
`ℝ^{d + 2}`: a single sector decouples with constant `1` for every `p`. -/
theorem bourgainDemeter_nullCone_decoupling_one (d : ℕ) (p A : ℝ) :
    HasLpDecoupling Finset.univ
      (fun a : Fin d → Fin 1 ↦ fourierSupportedIn
        (nullConeSectorNbhd d (coneGridCenter d 1 a) (2 / (1 : ℝ)) (((1 : ℝ)⁻¹) ^ 2) A))
      2 (ENNReal.ofReal p) 1 volume := by
  let a₀ : Fin d → Fin 1 := fun _ ↦ 0
  rw [show (Finset.univ : Finset (Fin d → Fin 1)) = {a₀} by
    ext a; exact ⟨fun _ ↦ Finset.mem_singleton.2 (Subsingleton.elim a a₀),
      fun _ ↦ Finset.mem_univ _⟩]
  exact hasLpDecoupling_singleton a₀ _ two_ne_zero (ENNReal.ofReal p) volume

private lemma hasLpDecoupling_of_ae_sum_decomp {ι κ : Type*} {n : ℕ}
    (s : Finset ι) (J : Finset κ)
    {S : ι → Set (EuclideanSpace ℝ (Fin n))}
    {W : κ → ι → Set (EuclideanSpace ℝ (Fin n))}
    {p C M : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hdec : ∀ k ∈ J, HasLpDecoupling s (fun i ↦ fourierSupportedIn (W k i))
      2 (ENNReal.ofReal p) (ENNReal.ofReal C) volume)
    (hdecomp : ∀ f : ι → EuclideanSpace ℝ (Fin n) → ℂ,
      (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) volume) →
      (∀ i ∈ s, f i ∈ fourierSupportedIn (S i)) →
      ∃ h : κ → ι → EuclideanSpace ℝ (Fin n) → ℂ,
        (∀ i ∈ s, f i =ᵐ[volume] ∑ k ∈ J, h k i) ∧
        (∀ k ∈ J, ∀ i ∈ s, MemLp (h k i) (ENNReal.ofReal p) volume) ∧
        (∀ k ∈ J, ∀ i ∈ s, h k i ∈ fourierSupportedIn (W k i)) ∧
        (∀ k ∈ J, ∀ i ∈ s,
          eLpNorm (h k i) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal M * eLpNorm (f i) (ENNReal.ofReal p) volume)) :
    HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i))
      2 (ENNReal.ofReal p) (ENNReal.ofReal ((J.card : ℝ) * C * M)) volume := by
  intro f hfLp hfS
  obtain ⟨h, hae, hMem, hW, hNorm⟩ := hdecomp f hfLp hfS
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hsum_ae : (∑ i ∈ s, f i) =ᵐ[volume] ∑ k ∈ J, ∑ i ∈ s, h k i := by
    have hball : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ i ∈ (s : Set ι), f i x = (∑ k ∈ J, h k i) x :=
      (ae_ball_iff s.countable_toSet).2 hae
    filter_upwards [hball] with x hx
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hx i hi, Finset.sum_apply]
  have hterm : ∀ k ∈ J,
      eLpNorm (∑ i ∈ s, h k i) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * M) * finsetLpMixedNorm s 2 (ENNReal.ofReal p) f volume :=
    fun k hk ↦ by
      have h1 := hdec k hk (h k) (hMem k hk) (hW k hk)
      have hmix : finsetLpMixedNorm s 2 (ENNReal.ofReal p) (h k) volume ≤
          ENNReal.ofReal M * finsetLpMixedNorm s 2 (ENNReal.ofReal p) f volume := by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
        simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
        calc (∑ i ∈ s, eLpNorm (h k i) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            ≤ (∑ i ∈ s, (ENNReal.ofReal M *
                eLpNorm (f i) (ENNReal.ofReal p) volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow
                (Finset.sum_le_sum fun i hi ↦ ENNReal.rpow_le_rpow (hNorm k hk i hi) (by norm_num))
                (by norm_num)
          _ = ENNReal.ofReal M *
                (∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
              rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / (2 : ℝ)) = 1 by norm_num, ENNReal.rpow_one]
      refine h1.trans ((mul_le_mul_right hmix _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  calc eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal p) volume
      = eLpNorm (∑ k ∈ J, ∑ i ∈ s, h k i) (ENNReal.ofReal p) volume := eLpNorm_congr_ae hsum_ae
    _ ≤ ∑ k ∈ J, eLpNorm (∑ i ∈ s, h k i) (ENNReal.ofReal p) volume := eLpNorm_sum_le hp_ge1
    _ ≤ ∑ _k ∈ J, ENNReal.ofReal (C * M) * finsetLpMixedNorm s 2 (ENNReal.ofReal p) f volume :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((J.card : ℝ) * C * M) *
          finsetLpMixedNorm s 2 (ENNReal.ofReal p) f volume := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

private noncomputable def schwartzConvMult {n : ℕ}
    (m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ] (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))

private lemma schwartzConvMult_mem_fourierSupportedIn {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : f ∈ fourierSupportedIn S) :
    schwartzConvMult m f ∈
      fourierSupportedIn (S ∩ tsupport (m : EuclideanSpace ℝ (Fin n) → ℂ)) := by
  have hψ : Integrable ((𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) volume :=
    (𝓕⁻ m).integrable
  have hint : Integrable (schwartzConvMult m f) volume :=
    hf.1.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hψ
  refine ⟨hint, fun ξ hξ ↦ ?_⟩
  change 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ((𝓕⁻ m : 𝓢(_, ℂ)) : _ → ℂ)) ξ = 0
  rw [Real.fourier_mul_convolution_eq hf.1 hψ]
  have hFm : 𝓕 ((𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) ξ = m ξ := by
    rw [← SchwartzMap.fourier_coe]
    exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq m)) ξ
  rw [hFm]
  by_cases hS : ξ ∈ S
  · have hm0 : m ξ = 0 := by
      by_contra hne
      exact hξ ⟨hS, subset_tsupport _ hne⟩
    rw [hm0, mul_zero]
  · rw [hf.2 ξ hS, zero_mul]

private lemma eLpNorm_schwartzConvMult_le {n : ℕ}
    (m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (schwartzConvMult m f) p volume ≤
      ENNReal.ofReal (∫ z, ‖(𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖) *
        eLpNorm f p volume := by
  have heq : schwartzConvMult m f =
      fun x ↦ ∫ y, (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) * f y := by
    ext x
    simp only [schwartzConvMult, convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  rw [heq]
  exact eLpNorm_conv_le_of_integrable (𝓕⁻ m).integrable hf hp

private lemma ae_eq_sum_schwartzConvMult_of_sum_eq_one {κ : Type*} {n : ℕ}
    (J : Finset κ) (m : κ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : f ∈ fourierSupportedIn S)
    (hpart : ∀ ξ ∈ S, ∑ k ∈ J, m k ξ = 1) :
    f =ᵐ[volume] ∑ k ∈ J, schwartzConvMult (m k) f := by
  let M : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := ∑ k ∈ J, m k
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ M
  have hΨ_one : ∀ ξ ∈ S, 𝓕 (Ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 1 := fun ξ hξ ↦ by
    rw [← SchwartzMap.fourier_coe]
    have hF : 𝓕 Ψ = M := FourierTransform.fourier_fourierInv_eq M
    rw [hF]
    change (∑ k ∈ J, m k) ξ = 1
    rw [sum_apply]
    exact hpart ξ hξ
  have hae := ae_eq_convolution_of_fourier_eq_one hS hf Ψ hΨ_one
  refine hae.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  have hΨ_sum : (Ψ : EuclideanSpace ℝ (Fin n) → ℂ) =
      ∑ k ∈ J, ((𝓕⁻ (m k) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) := by
    ext z
    dsimp only [Ψ, M]
    rw [FourierTransform.fourierInv_sum, sum_apply, Finset.sum_apply]
  rw [Finset.sum_apply]
  change (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (Ψ : _ → ℂ)) x =
    ∑ k ∈ J, (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ((𝓕⁻ (m k) : 𝓢(_, ℂ)) : _ → ℂ)) x
  simp only [convolution_def, ContinuousLinearMap.mul_apply', hΨ_sum, Finset.sum_apply,
    Finset.mul_sum]
  refine integral_finsetSum J fun k _ ↦ ?_
  have hint_k : Integrable (fun t ↦ f t * (𝓕⁻ (m k) : 𝓢(_, ℂ)) (x - t)) volume := by
    let Ck : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ (m k))
    refine (hf.1.norm.mul_const Ck).mono'
      (hf.1.aestronglyMeasurable.mul
        ((𝓕⁻ (m k)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ (𝓕⁻ (m k)) (x - t))
      (norm_nonneg _)
  exact hint_k

end BaseAndMultipliers

/-! ### Section 2: $m$-Step $K$-Adic Induction on a Fixed Radial Slab -/

section KAdicSlabInduction

private def kadicEmb {d K j : ℕ} (a : Fin d → Fin K) (b : Fin d → Fin (K ^ j)) :
    Fin d → Fin (K ^ (j + 1)) :=
  fun i ↦ ⟨(a i).1 * K ^ j + (b i).1, by
    calc (a i).1 * K ^ j + (b i).1 < (a i).1 * K ^ j + K ^ j := Nat.add_lt_add_left (b i).isLt _
      _ = ((a i).1 + 1) * K ^ j := by ring
      _ ≤ K * K ^ j := Nat.mul_le_mul_right _ (a i).isLt
      _ = K ^ (j + 1) := by rw [pow_succ']⟩

private lemma coneGridCenter_kadicEmb {d K j : ℕ} (hK : 1 ≤ K)
    (a : Fin d → Fin K) (b : Fin d → Fin (K ^ j)) (i : Fin d) :
    coneGridCenter d K a i + (K : ℝ)⁻¹ * coneGridCenter d (K ^ j) b i =
      coneGridCenter d (K ^ (j + 1)) (kadicEmb a b) i := by
  have hKj_pos : 1 ≤ K ^ j := Nat.one_le_pow j K hK
  rw [coneGridCenter_refine hK hKj_pos a b i]
  simp only [coneGridCenter_def, kadicEmb, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, pow_succ']

private lemma hasLpDecoupling_nullConeSlab_kadic {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε' A : ℝ} (hε' : 0 < ε') (hA : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (K : ℕ), 2 ≤ K → ∀ v₀ ∈ Set.Icc (1 / 8 : ℝ) 5,
      ∀ j : ℕ,
        HasLpDecoupling Finset.univ
          (fun idx : Fin d → Fin (K ^ j) ↦ fourierSupportedIn
            (nullConeSectorNbhd d (coneGridCenter d (K ^ j) idx)
              (3 / ((K ^ j : ℕ) : ℝ)) ((((K ^ j : ℕ) : ℝ)⁻¹) ^ 2) A ∩
              {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}))
          2 (ENNReal.ofReal p) (ENNReal.ofReal ((C_step * (K : ℝ) ^ ε') ^ j)) volume := by
  obtain ⟨C_step, hC_step, hstep⟩ := hasLpDecoupling_nullConeSlab hd hp₂ hpp hε' hA
  refine ⟨C_step, hC_step, fun K hK v₀ hv₀ j ↦ ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK1
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  induction j with
  | zero =>
    let a₀ : Fin d → Fin (K ^ 0) := fun _ ↦ ⟨0, by simp⟩
    have huniv : (Finset.univ : Finset (Fin d → Fin (K ^ 0))) = {a₀} := by
      ext a
      refine ⟨fun _ ↦ Finset.mem_singleton.2 ?_, fun _ ↦ Finset.mem_univ _⟩
      ext i
      have h0 : (a i).1 = 0 := Nat.lt_one_iff.mp ((a i).isLt.trans_eq (pow_zero K))
      exact h0
    have hsing := hasLpDecoupling_singleton a₀
      (fun idx ↦ fourierSupportedIn
        (nullConeSectorNbhd d (coneGridCenter d (K ^ 0) idx)
          (3 / ((K ^ 0 : ℕ) : ℝ)) ((((K ^ 0 : ℕ) : ℝ)⁻¹) ^ 2) A ∩
          {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}))
      two_ne_zero (ENNReal.ofReal p) volume
    rw [← huniv] at hsing
    refine hsing.mono_const (le_of_eq ?_)
    rw [pow_zero, ENNReal.ofReal_one]
  | succ j ih =>
    have hKj_pos : 0 < K ^ j := pow_pos hK1 j
    let φ : (Fin d → Fin (K ^ (j + 1))) → (Fin d → Fin K) := fun idx i ↦
      ⟨(idx i).1 / K ^ j, Nat.div_lt_of_lt_mul (by
        have hlt : (idx i).1 < K ^ j * K := by simpa [pow_succ] using (idx i).isLt
        linarith)⟩
    let ψ : (Fin d → Fin (K ^ (j + 1))) → (Fin d → Fin (K ^ j)) := fun idx i ↦
      ⟨(idx i).1 % K ^ j, Nat.mod_lt _ hKj_pos⟩
    let T : (Fin d → Fin K) → Finset (Fin d → Fin (K ^ (j + 1))) :=
      fun a ↦ Finset.univ.filter (fun idx ↦ φ idx = a)
    let S_next : (Fin d → Fin (K ^ (j + 1))) → Set (EuclideanSpace ℝ (Fin (d + 2))) :=
      fun idx ↦
        nullConeSectorNbhd d (coneGridCenter d (K ^ (j + 1)) idx)
          (3 / ((K ^ (j + 1) : ℕ) : ℝ)) ((((K ^ (j + 1) : ℕ) : ℝ)⁻¹) ^ 2) A ∩
          {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}
    let S_outer : (Fin d → Fin K) → Set (EuclideanSpace ℝ (Fin (d + 2))) :=
      fun a ↦
        nullConeSectorNbhd d (coneGridCenter d K a) (3 / (K : ℝ)) (((K : ℝ)⁻¹) ^ 2) A ∩
          {ζ | |nullConeV d ζ - v₀| ≤ ((K : ℝ)⁻¹) ^ 2}
    have hdisj : ((Finset.univ : Finset (Fin d → Fin K)) : Set (Fin d →
      Fin K)).PairwiseDisjoint T :=
      fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.2 fun idx h₁ h₂ ↦ hne (by
        rw [← (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2])
    have hbiU : (Finset.univ : Finset (Fin d → Fin K)).biUnion T = Finset.univ := by
      ext idx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨φ idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hidx_eq : ∀ (a : Fin d → Fin K) (idx : Fin d → Fin (K ^ (j + 1))),
        φ idx = a → idx = kadicEmb a (ψ idx) := fun a idx hφ ↦ by
      ext i
      have hdiv : (idx i).1 / K ^ j = (a i).1 := congrArg Fin.val (congrFun hφ i)
      change (idx i).1 = (a i).1 * K ^ j + (idx i).1 % K ^ j
      rw [← hdiv, mul_comm, Nat.div_add_mod]
    have hsum_mem : ∀ a ∈ (Finset.univ : Finset (Fin d → Fin K)),
        ∀ g : (Fin d → Fin (K ^ (j + 1))) → EuclideanSpace ℝ (Fin (d + 2)) → ℂ,
        (∀ idx ∈ T a, MemLp (g idx) (ENNReal.ofReal p) volume) →
        (∀ idx ∈ T a, g idx ∈ fourierSupportedIn (S_next idx)) →
        (∑ idx ∈ T a, g idx) ∈ fourierSupportedIn (S_outer a) := by
      intro a _ g _ hgS
      refine sum_mem_fourierSupportedIn fun idx hidx ↦
        fourierSupportedIn_mono (fun ζ hζ ↦ ?_) (hgS idx hidx)
      have hφ : φ idx = a := (Finset.mem_filter.1 hidx).2
      have hid := hidx_eq a idx hφ
      rcases hζ with ⟨hcone, hslab⟩
      rw [mem_nullConeSectorNbhd_iff] at hcone
      refine ⟨mem_nullConeSectorNbhd_iff.2 ⟨hcone.1, fun i ↦ ?_, ?_⟩, hslab⟩
      · have hcenter := coneGridCenter_kadicEmb hK1 a (ψ idx) i
        rw [← hid] at hcenter
        have htri : |nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i| ≤
            |nullConeU d ζ i / nullConeV d ζ - coneGridCenter d (K ^ (j + 1)) idx i| +
              |(K : ℝ)⁻¹ * coneGridCenter d (K ^ j) (ψ idx) i| := by
          have : nullConeU d ζ i / nullConeV d ζ - coneGridCenter d K a i =
              (nullConeU d ζ i / nullConeV d ζ - coneGridCenter d (K ^ (j + 1)) idx i) +
                (K : ℝ)⁻¹ * coneGridCenter d (K ^ j) (ψ idx) i := by linarith
          rw [this]
          exact abs_add_le _ _
        rcases j with _ | j'
        · have hb0 : coneGridCenter d (K ^ 0) (ψ idx) i = 0 := by
            have h0 : (ψ idx i).1 = 0 :=
              Nat.lt_one_iff.mp (by simpa [pow_zero] using (ψ idx i).isLt)
            rw [coneGridCenter_def]
            dsimp only
            rw [h0]
            norm_num
          rw [hb0, mul_zero, abs_zero, add_zero] at htri
          simpa [pow_one] using htri.trans (hcone.2.1 i)
        · have hb_le : |coneGridCenter d (K ^ (j' + 1)) (ψ idx) i| ≤ 1 :=
            abs_coneGridCenter_le_one (Nat.one_le_pow _ K hK1) _ i
          have h2 : |(K : ℝ)⁻¹ * coneGridCenter d (K ^ (j' + 1)) (ψ idx) i| ≤ 1 / (K : ℝ) := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos), one_div]
            nlinarith [inv_pos.mpr hKpos]
          have h2le : (2 : ℝ) ≤ (K : ℝ) ^ (j' + 1) :=
            hK_ge2.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
          have h1 : 3 / ((K ^ (j' + 1 + 1) : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
            rw [Nat.cast_pow, pow_succ', div_le_div_iff₀ (by positivity) hKpos]
            nlinarith
          have h21 : 2 / (K : ℝ) + 1 / (K : ℝ) = 3 / (K : ℝ) := by ring
          linarith [hcone.2.1 i]
      · refine hcone.2.2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have hle : (K : ℝ) ≤ ((K ^ (j + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow]
          exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero j)
        exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity) hKpos).2 hle) 2
    have hinner : ∀ a ∈ (Finset.univ : Finset (Fin d → Fin K)),
        HasLpDecoupling (T a) (fun idx ↦ fourierSupportedIn (S_next idx))
          2 (ENNReal.ofReal p) (ENNReal.ofReal ((C_step * (K : ℝ) ^ ε') ^ j)) volume := by
      intro a _
      have he_inj : Set.InjOn ψ (T a) := fun idx₁ h₁ idx₂ h₂ heq ↦ by
        have hφ₁ : φ idx₁ = a := (Finset.mem_filter.1 h₁).2
        have hφ₂ : φ idx₂ = a := (Finset.mem_filter.1 h₂).2
        rw [hidx_eq a idx₁ hφ₁, hidx_eq a idx₂ hφ₂, heq]
      refine hasLpDecoupling_of_lightConeLorentzMap (coneGridCenter d K a)
        (inv_ne_zero hKpos.ne') ψ he_inj (fun _ _ ↦ Finset.mem_univ _) ?_ two_ne_zero ih
      intro idx hidx ζ hζ
      have hid := hidx_eq a idx (Finset.mem_filter.1 hidx).2
      rcases hζ with ⟨hcone, hslab⟩
      rw [mem_nullConeSectorNbhd_iff] at hcone
      have hv_pos : 0 < nullConeV d ζ := by linarith [hcone.1.1]
      refine ⟨mem_nullConeSectorNbhd_iff.2 ⟨?_, fun i ↦ ?_, ?_⟩, ?_⟩
      · simpa only [nullConeV_lightConeFreqMap] using hcone.1
      · rw [lightConeFreqMap_slope_sub d (coneGridCenter d K a) (coneGridCenter d (K ^ j) (ψ idx))
          (inv_ne_zero hKpos.ne') hv_pos.ne' i, inv_inv,
          coneGridCenter_kadicEmb hK1 a (ψ idx) i, ← hid, abs_mul, abs_of_pos hKpos]
        have hbound := mul_le_mul_of_nonneg_left (hcone.2.1 i) hKpos.le
        have heq : (K : ℝ) * (3 / ((K ^ (j + 1) : ℕ) : ℝ)) = 3 / ((K ^ j : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_pow, pow_succ']
          field_simp [hKpos.ne', (pow_ne_zero j hKpos.ne')]
        linarith
      · rw [lightConeFreqMap_height d (coneGridCenter d K a)
          (inv_ne_zero hKpos.ne') hv_pos.ne', inv_pow, inv_inv, abs_mul,
          abs_of_pos (sq_pos_of_pos hKpos)]
        have hbound := mul_le_mul_of_nonneg_left hcone.2.2 (sq_nonneg (K : ℝ))
        have heq : (K : ℝ) ^ 2 * (A * ((((K ^ (j + 1) : ℕ) : ℝ)⁻¹) ^ 2)) =
            A * ((((K ^ j : ℕ) : ℝ)⁻¹) ^ 2) := by
          rw [Nat.cast_pow, Nat.cast_pow]
          field_simp [hKpos.ne']
          rw [pow_succ']
          ring
        linarith
      · change |nullConeV d (lightConeFreqMap d (coneGridCenter d K a) (K : ℝ)⁻¹ ζ) - v₀| ≤
          ((K : ℝ)⁻¹) ^ 2
        rw [nullConeV_lightConeFreqMap]
        exact hslab
    have hcomb := HasLpDecoupling.biUnion hp_ge1 two_ne_zero hdisj hsum_mem
      (hstep K hK1 v₀ hv₀) hinner
    rw [hbiU] at hcomb
    refine hcomb.mono_const (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg hC_step.le (Real.rpow_nonneg hKpos.le ε')), pow_succ']

end KAdicSlabInduction

/-! ### Section 3: Smooth Radial-$v$ Partition of Unity and $K^m$-Scale Decoupling -/

section RadialSlabPartition

private noncomputable def aux1DBump : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def smoothUnitPart1D (t : ℝ) : ℝ :=
  std1DBump t / (std1DBump (t + 1) + std1DBump t + std1DBump (t - 1) + (1 - aux1DBump t))

private lemma std1DBump_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) :
    (std1DBump t : ℝ) = 0 := by
  by_contra hne
  have hlt : ‖t‖ < 3 / 4 := by
    simpa [std1DBump, Metric.mem_ball] using
      std1DBump.support_eq.subset (Function.mem_support.mpr hne)
  rw [Real.norm_eq_abs] at hlt
  linarith

private lemma std1DBump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (std1DBump t : ℝ) = 1 :=
  std1DBump.one_of_mem_closedBall
    (by simpa [std1DBump, Metric.mem_closedBall, Real.norm_eq_abs, one_div] using ht)

private lemma smoothUnitPart1D_denom_ge_one (t : ℝ) :
    1 ≤ std1DBump (t + 1) + std1DBump t + std1DBump (t - 1) + (1 - aux1DBump t) := by
  have h0 : 0 ≤ (std1DBump (t + 1) : ℝ) := std1DBump.nonneg
  have h1 : 0 ≤ (std1DBump t : ℝ) := std1DBump.nonneg
  have h2 : 0 ≤ (std1DBump (t - 1) : ℝ) := std1DBump.nonneg
  have h3 : 0 ≤ 1 - (aux1DBump t : ℝ) := sub_nonneg.mpr aux1DBump.le_one
  by_cases ht1 : |t| ≤ 1
  · by_cases hmid : |t| ≤ 1 / 2
    · rw [std1DBump_eq_one_of_abs_le hmid]; linarith
    · push Not at hmid
      rcases le_or_gt 0 t with hpos | hneg
      · rw [abs_of_nonneg hpos] at ht1 hmid
        rw [std1DBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |t - 1| ≤ 1 / 2)]
        linarith
      · rw [abs_of_neg hneg] at ht1 hmid
        rw [std1DBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |t + 1| ≤ 1 / 2)]
        linarith
  · push Not at ht1
    have haux0 : (aux1DBump t : ℝ) = 0 := by
      by_contra hne
      have hlt : ‖t‖ < 7 / 8 := by
        simpa [aux1DBump, Metric.mem_ball] using
          aux1DBump.support_eq.subset (Function.mem_support.mpr hne)
      rw [Real.norm_eq_abs] at hlt
      linarith
    rw [haux0]; linarith

private lemma smoothUnitPart1D_contDiff : ContDiff ℝ ∞ smoothUnitPart1D := by
  unfold smoothUnitPart1D
  have hstd : ContDiff ℝ ∞ (fun t : ℝ ↦ (std1DBump t : ℝ)) := std1DBump.contDiff
  have haux : ContDiff ℝ ∞ (fun t : ℝ ↦ (aux1DBump t : ℝ)) := aux1DBump.contDiff
  exact hstd.div
    ((((hstd.comp (contDiff_id.add contDiff_const)).add hstd).add
      (hstd.comp (contDiff_id.sub contDiff_const))).add (contDiff_const.sub haux))
    (fun t ↦ (lt_of_lt_of_le zero_lt_one (smoothUnitPart1D_denom_ge_one t)).ne')

private lemma smoothUnitPart1D_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) :
    smoothUnitPart1D t = 0 := by
  simp [smoothUnitPart1D, std1DBump_eq_zero_of_abs_ge ht]

private lemma smoothUnitPart1D_sum_eq_one (t : ℝ) (J : Finset ℤ)
    (hJ : ∀ n : ℤ, |t - (n : ℝ)| ≤ 3 / 4 → n ∈ J) :
    ∑ n ∈ J, smoothUnitPart1D (t - (n : ℝ)) = 1 := by
  set S : ℝ := ∑ m ∈ J, (std1DBump (t - (m : ℝ)) : ℝ)
  have hS_ge_one : 1 ≤ S := by
    let k : ℤ := ⌊t + 1 / 2⌋
    have hk_le : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
    have hk_gt : t + 1 / 2 - 1 < (k : ℝ) := Int.sub_one_lt_floor (t + 1 / 2)
    have hk_abs : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (1 : ℝ) = (std1DBump (t - (k : ℝ)) : ℝ) := (std1DBump_eq_one_of_abs_le hk_abs).symm
      _ ≤ S := Finset.single_le_sum (f := fun m : ℤ ↦ (std1DBump (t - (m : ℝ)) : ℝ))
          (fun _ _ ↦ std1DBump.nonneg) (hJ k (by linarith))
  have hterm : ∀ n ∈ J,
      smoothUnitPart1D (t - (n : ℝ)) = (std1DBump (t - (n : ℝ)) : ℝ) / S := fun n _ ↦ by
    by_cases hn : 3 / 4 ≤ |t - (n : ℝ)|
    · rw [smoothUnitPart1D_eq_zero_of_abs_ge hn, std1DBump_eq_zero_of_abs_ge hn, zero_div]
    · push Not at hn
      have haux1 : (aux1DBump (t - (n : ℝ)) : ℝ) = 1 :=
        aux1DBump.one_of_mem_closedBall (by
          simpa [aux1DBump, Metric.mem_closedBall, Real.norm_eq_abs] using hn.le)
      have hden_eq :
          (std1DBump (t - (n : ℝ) + 1) : ℝ) + std1DBump (t - (n : ℝ)) +
              std1DBump (t - (n : ℝ) - 1) + (1 - aux1DBump (t - (n : ℝ))) = S := by
        rw [haux1, sub_self, add_zero]
        have hrew : (std1DBump (t - (n : ℝ) + 1) : ℝ) + std1DBump (t - (n : ℝ)) +
            std1DBump (t - (n : ℝ) - 1) =
            ∑ m ∈ ({n - 1, n, n + 1} : Finset ℤ), (std1DBump (t - (m : ℝ)) : ℝ) := by
          have h1 : n - 1 ≠ n := by omega
          have h2 : n - 1 ≠ n + 1 := by omega
          have h3 : n ≠ n + 1 := by omega
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3,
            or_self, not_false_eq_true, Finset.sum_singleton, Int.cast_sub, Int.cast_add,
            Int.cast_one]
          ring_nf
        rw [hrew]
        let U : Finset ℤ := J ∪ {n - 1, n, n + 1}
        have hSJ : S = ∑ m ∈ U, (std1DBump (t - (m : ℝ)) : ℝ) :=
          Finset.sum_subset Finset.subset_union_left fun m _ hmJ ↦
            std1DBump_eq_zero_of_abs_ge (by
              by_contra hlt; push Not at hlt; exact hmJ (hJ m hlt.le))
        have hS3 : ∑ m ∈ ({n - 1, n, n + 1} : Finset ℤ), (std1DBump (t - (m : ℝ)) : ℝ) =
            ∑ m ∈ U, (std1DBump (t - (m : ℝ)) : ℝ) :=
          Finset.sum_subset Finset.subset_union_right fun m _ hm3 ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
            have hge2 : (2 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
              have hdist : (2 : ℤ) ≤ |m - n| := by
                rcases le_or_gt 0 (m - n) with h | h
                · rw [abs_of_nonneg h]; omega
                · rw [abs_of_neg h]; omega
              exact_mod_cast hdist
            have htri : |(m : ℝ) - (n : ℝ)| ≤ |t - (n : ℝ)| + |t - (m : ℝ)| := by
              have : (m : ℝ) - (n : ℝ) = (t - (n : ℝ)) - (t - (m : ℝ)) := by ring
              rw [this]
              exact abs_sub _ _
            exact std1DBump_eq_zero_of_abs_ge (by linarith)
        rw [hSJ, hS3]
      unfold smoothUnitPart1D; rw [hden_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self (by linarith)]

private lemma slabMotherMult_hasCompactSupport (d : ℕ) :
    HasCompactSupport (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (∏ i : Fin d, ((std1DBump (nullConeU d ζ i) : ℝ) : ℂ)) *
        ((smoothUnitPart1D (nullConeV d ζ) : ℝ) : ℂ) *
        ((std1DBump (nullConeW d ζ) : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 2)))
      (Real.sqrt ((d + 2 : ℕ) : ℝ))).of_isClosed_subset
      (isClosed_hypersurfaceCube 0 (3 / 2)) fun x hx ↦ ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) ?_
    rw [← sq, Real.mul_self_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin (d + 2), ‖x j‖ ^ 2 ≤ ∑ _ : Fin (d + 2), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj : |x j| ≤ 3 / 4 := by
              simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hx j
            rw [Real.norm_eq_abs]
            nlinarith [abs_nonneg (x j)]
      _ = ((d + 2 : ℕ) : ℝ) := by simp
  · intro x hx j
    rw [Function.mem_support] at hx
    simp only [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
    change |x j - 0| ≤ 3 / 4
    rw [sub_zero]
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun i ↦ ?_)) j
    · by_contra hgt; push Not at hgt
      exact hx (by simp [std1DBump_eq_zero_of_abs_ge (show 3 / 4 ≤ |nullConeW d x| from
        by simpa [nullConeW_apply] using hgt.le)])
    · by_contra hgt; push Not at hgt
      exact hx (by simp [smoothUnitPart1D_eq_zero_of_abs_ge (show 3 / 4 ≤ |nullConeV d x| from
        by simpa [nullConeV_apply] using hgt.le)])
    · by_contra hgt; push Not at hgt
      have hi0 : ((std1DBump (nullConeU d x i) : ℝ) : ℂ) = 0 := by
        simp [std1DBump_eq_zero_of_abs_ge (show 3 / 4 ≤ |nullConeU d x i| from
          by simpa [nullConeU_apply] using hgt.le)]
      have hprod : (∏ k : Fin d, ((std1DBump (nullConeU d x k) : ℝ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi0
      exact hx (by simp [hprod])

private lemma slabMotherMult_contDiff (d : ℕ) :
    ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (∏ i : Fin d, ((std1DBump (nullConeU d ζ i) : ℝ) : ℂ)) *
        ((smoothUnitPart1D (nullConeV d ζ) : ℝ) : ℂ) *
        ((std1DBump (nullConeW d ζ) : ℝ) : ℂ)) := by
  have hU_cont : ∀ i : Fin d, ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      nullConeU d ζ i) := fun i ↦ by
    have hcoord : (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦ nullConeU d ζ i) =
        (EuclideanSpace.proj (Fin.castSucc (Fin.castSucc i)) :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
      funext fun ζ ↦ nullConeU_apply d ζ i
    exact hcoord ▸ (EuclideanSpace.proj (Fin.castSucc (Fin.castSucc i)) :
      EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).contDiff
  have hV_cont : ContDiff ℝ ∞ (nullConeV d) := by
    have hcoord : nullConeV d =
        (EuclideanSpace.proj (Fin.castSucc (Fin.last d)) :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
      funext fun ζ ↦ nullConeV_apply d ζ
    exact hcoord ▸ (EuclideanSpace.proj (Fin.castSucc (Fin.last d)) :
      EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).contDiff
  have hW_cont : ContDiff ℝ ∞ (nullConeW d) := by
    have hcoord : nullConeW d =
        (EuclideanSpace.proj (Fin.last (d + 1)) :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
      funext fun ζ ↦ nullConeW_apply d ζ
    exact hcoord ▸ (EuclideanSpace.proj (Fin.last (d + 1)) :
      EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ∏ i : Fin d, ((std1DBump (nullConeU d ζ i) : ℝ) : ℂ)) :=
    contDiff_prod fun i _ ↦ Complex.ofRealCLM.contDiff.comp
      ((std1DBump.contDiff (n := (⊤ : ℕ∞))).comp (hU_cont i))
  have hv : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ((smoothUnitPart1D (nullConeV d ζ) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (smoothUnitPart1D_contDiff.comp hV_cont)
  have hw : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ((std1DBump (nullConeW d ζ) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((std1DBump.contDiff (n := (⊤ : ℕ∞))).comp hW_cont)
  exact (hu.mul hv).mul hw

private noncomputable def slabMotherMult (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) :=
  (slabMotherMult_hasCompactSupport d).toSchwartzMap (slabMotherMult_contDiff d)

private lemma nullCone_ext {d : ℕ} {x y : EuclideanSpace ℝ (Fin (d + 2))}
    (hu : nullConeU d x = nullConeU d y) (hv : nullConeV d x = nullConeV d y)
    (hw : nullConeW d x = nullConeW d y) : x = y := by
  rw [← nullConeVec_eta d x, ← nullConeVec_eta d y, hu, hv, hw]

private lemma nullConeU_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d (x + y) i = nullConeU d x i + nullConeU d y i := by
  simp [nullConeU_apply]

private lemma nullConeV_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d (x + y) = nullConeV d x + nullConeV d y := by
  simp [nullConeV_apply]

private lemma nullConeW_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d (x + y) = nullConeW d x + nullConeW d y := by
  simp [nullConeW_apply]

private lemma nullConeU_smul (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    nullConeU d (c • x) i = c * nullConeU d x i := by
  simp [nullConeU_apply]

private lemma nullConeV_smul (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeV d (c • x) = c * nullConeV d x := by
  simp [nullConeV_apply]

private lemma nullConeW_smul (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    nullConeW d (c • x) = c * nullConeW d x := by
  simp [nullConeW_apply]

private noncomputable def slabScaleCLE (d : ℕ) (hd : 1 ≤ d) (A : ℝ) (hA : 1 ≤ A)
    (K : ℕ) (hK : 100 ≤ K) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hKpos.ne'
  have hR : 0 < 2 * (128 * (d : ℝ) + A) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let R : ℝ := 2 * (128 * (d : ℝ) + A)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ nullConeVec d ((1 / 32 : ℝ) • nullConeU d ζ)
        ((K : ℝ) ^ 2 * nullConeV d ζ) (R⁻¹ * nullConeW d ζ),
      invFun := fun η ↦ nullConeVec d ((32 : ℝ) • nullConeU d η)
        (((K : ℝ) ^ 2)⁻¹ * nullConeV d η) (R * nullConeW d η),
      map_add' := fun x y ↦ nullCone_ext
        (by ext i; simp [nullConeU_add]; ring)
        (by simp [nullConeV_add, mul_add])
        (by simp [nullConeW_add, mul_add]),
      map_smul' := fun c x ↦ nullCone_ext
        (by ext i; simp [nullConeU_smul]; ring)
        (by simp [nullConeV_smul]; ring)
        (by simp [nullConeW_smul]; ring),
      left_inv := fun ζ ↦ nullCone_ext
        (by ext i; simp)
        (by rw [nullConeV_nullConeVec, nullConeV_nullConeVec, ← mul_assoc,
          inv_mul_cancel₀ hK2, one_mul])
        (by rw [nullConeW_nullConeVec, nullConeW_nullConeVec, ← mul_assoc,
          mul_inv_cancel₀ hR.ne', one_mul]),
      right_inv := fun η ↦ nullCone_ext
        (by ext i; simp)
        (by rw [nullConeV_nullConeVec, nullConeV_nullConeVec, ← mul_assoc,
          mul_inv_cancel₀ hK2, one_mul])
        (by rw [nullConeW_nullConeVec, nullConeW_nullConeVec, ← mul_assoc,
          inv_mul_cancel₀ hR.ne', one_mul]) }

private noncomputable def slabMult (d : ℕ) (hd : 1 ≤ d) (A : ℝ) (hA : 1 ≤ A)
    (K : ℕ) (hK : 100 ≤ K) (n : ℤ) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) :=
  schwartzAffine (slabScaleCLE d hd A hA K hK) (nullConeVec d 0 (-(n : ℝ)) 0)
    (slabMotherMult d)

private lemma slabMult_apply (d : ℕ) (hd : 1 ≤ d) (A : ℝ) (hA : 1 ≤ A)
    (K : ℕ) (hK : 100 ≤ K) (n : ℤ) (ζ : EuclideanSpace ℝ (Fin (d + 2))) :
    slabMult d hd A hA K hK n ζ =
      (∏ i : Fin d, ((std1DBump (nullConeU d ζ i / 32) : ℝ) : ℂ)) *
        ((smoothUnitPart1D ((K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ)) : ℝ) : ℂ) *
        ((std1DBump (nullConeW d ζ / (2 * (128 * (d : ℝ) + A))) : ℝ) : ℂ) := by
  simp only [slabMult, schwartzAffine_apply]
  change (∏ i : Fin d, ((std1DBump (nullConeU d (slabScaleCLE d hd A hA K hK ζ +
      nullConeVec d 0 (-(n : ℝ)) 0) i) : ℝ) : ℂ)) *
    ((smoothUnitPart1D (nullConeV d (slabScaleCLE d hd A hA K hK ζ +
      nullConeVec d 0 (-(n : ℝ)) 0)) : ℝ) : ℂ) *
    ((std1DBump (nullConeW d (slabScaleCLE d hd A hA K hK ζ +
      nullConeVec d 0 (-(n : ℝ)) 0)) : ℝ) : ℂ) = _
  have hu : ∀ i : Fin d,
      nullConeU d (slabScaleCLE d hd A hA K hK ζ + nullConeVec d 0 (-(n : ℝ)) 0) i =
        nullConeU d ζ i / 32 := fun i ↦ by
    rw [nullConeU_add, show slabScaleCLE d hd A hA K hK ζ = nullConeVec d
      ((1 / 32 : ℝ) • nullConeU d ζ) ((K : ℝ) ^ 2 * nullConeV d ζ)
      ((2 * (128 * (d : ℝ) + A))⁻¹ * nullConeW d ζ) from rfl]
    simp; ring
  have hv :
      nullConeV d (slabScaleCLE d hd A hA K hK ζ + nullConeVec d 0 (-(n : ℝ)) 0) =
        (K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ) := by
    rw [nullConeV_add, show slabScaleCLE d hd A hA K hK ζ = nullConeVec d
      ((1 / 32 : ℝ) • nullConeU d ζ) ((K : ℝ) ^ 2 * nullConeV d ζ)
      ((2 * (128 * (d : ℝ) + A))⁻¹ * nullConeW d ζ) from rfl]
    simp [sub_eq_add_neg]
  have hw :
      nullConeW d (slabScaleCLE d hd A hA K hK ζ + nullConeVec d 0 (-(n : ℝ)) 0) =
        nullConeW d ζ / (2 * (128 * (d : ℝ) + A)) := by
    rw [nullConeW_add, show slabScaleCLE d hd A hA K hK ζ = nullConeVec d
      ((1 / 32 : ℝ) • nullConeU d ζ) ((K : ℝ) ^ 2 * nullConeV d ζ)
      ((2 * (128 * (d : ℝ) + A))⁻¹ * nullConeW d ζ) from rfl]
    simp [div_eq_inv_mul]
  simp_rw [hu, hv, hw]

private lemma tsupport_slabMult_subset_slab (d : ℕ) (hd : 1 ≤ d) (A : ℝ) (hA : 1 ≤ A)
    (K : ℕ) (hK : 100 ≤ K) (n : ℤ) {ζ : EuclideanSpace ℝ (Fin (d + 2))}
    (hζ : ζ ∈ tsupport (slabMult d hd A hA K hK n : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) :
    |nullConeV d ζ - (n : ℝ) / (K : ℝ) ^ 2| ≤ ((K : ℝ)⁻¹) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hsub : tsupport (slabMult d hd A hA K hK n : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ⊆
      {x : EuclideanSpace ℝ (Fin (d + 2)) | |(K : ℝ) ^ 2 * nullConeV d x - (n : ℝ)| ≤ 3 / 4} := by
    refine closure_minimal (fun x hx ↦ ?_)
      (isClosed_Iic.preimage (continuous_abs.comp
        ((continuous_const.mul (continuous_nullConeV d)).sub continuous_const)))
    rw [Function.mem_support, slabMult_apply] at hx
    change |(K : ℝ) ^ 2 * nullConeV d x - (n : ℝ)| ≤ 3 / 4
    by_contra hgt; push Not at hgt
    exact hx (by simp [smoothUnitPart1D_eq_zero_of_abs_ge hgt.le])
  have h1 : |(K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ)| ≤ 3 / 4 := hsub hζ
  have heq : nullConeV d ζ - (n : ℝ) / (K : ℝ) ^ 2 =
      ((K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ)) / (K : ℝ) ^ 2 := by
    field_simp [hK2.ne']
  rw [heq, abs_div, abs_of_pos hK2, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) hK2.le

private lemma hasLpDecoupling_nullCone_kadic_pow {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε' A : ℝ} (hε' : 0 < ε') (hA : 1 ≤ A)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (K : ℕ), 100 ≤ K →
      HasLpDecoupling Finset.univ
        (fun idx : Fin d → Fin (K ^ m) ↦ fourierSupportedIn
          (nullConeSectorNbhd d (coneGridCenter d (K ^ m) idx)
            (3 / ((K ^ m : ℕ) : ℝ)) ((((K ^ m : ℕ) : ℝ)⁻¹) ^ 2) A))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C₄ * (K : ℝ) ^ (2 + (m : ℝ) * ε'))) volume := by
  obtain ⟨C_step, hC_step, hslab⟩ := hasLpDecoupling_nullConeSlab_kadic hd hp₂ hpp hε' hA
  let C_mult : ℝ := max 1 (∫ z, ‖(𝓕⁻ (slabMotherMult d) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) z‖)
  have hC_mult : 0 < C_mult := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨5 * C_step ^ m * C_mult, by positivity, fun K hK ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  let n_lo : ℤ := (K : ℤ) ^ 2 / 4 - 1
  let n_hi : ℤ := 4 * (K : ℤ) ^ 2 + 1
  let J : Finset ℤ := Finset.Icc n_lo n_hi
  have hJ_card : (J.card : ℝ) ≤ 5 * (K : ℝ) ^ 2 := by
    have hnat : J.card ≤ 5 * K ^ 2 := by
      rw [Int.card_Icc]
      have _hK_le : (100 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
      have hdiv : 0 ≤ (K : ℤ) ^ 2 / 4 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
      have hbound : n_hi + 1 - n_lo ≤ (5 * K ^ 2 : ℕ) := by dsimp [n_lo, n_hi]; nlinarith
      omega
    exact_mod_cast hnat
  have hvn_mem : ∀ n ∈ J, (n : ℝ) / (K : ℝ) ^ 2 ∈ Set.Icc (1 / 8 : ℝ) 5 := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
    have hlo_r : (K : ℝ) ^ 2 - 7 ≤ 4 * (n : ℝ) := by
      have : (K : ℤ) ^ 2 - 7 ≤ 4 * n := by dsimp [n_lo] at hlo; omega
      exact_mod_cast this
    have hhi_r : (n : ℝ) ≤ 4 * (K : ℝ) ^ 2 + 1 := by exact_mod_cast hhi
    exact ⟨(le_div_iff₀ hK2).mpr (by nlinarith), (div_le_iff₀ hK2).mpr (by nlinarith)⟩
  let S_cone : (Fin d → Fin (K ^ m)) → Set (EuclideanSpace ℝ (Fin (d + 2))) := fun idx ↦
    nullConeSectorNbhd d (coneGridCenter d (K ^ m) idx)
      (3 / ((K ^ m : ℕ) : ℝ)) ((((K ^ m : ℕ) : ℝ)⁻¹) ^ 2) A
  let W_slab : ℤ → (Fin d → Fin (K ^ m)) → Set (EuclideanSpace ℝ (Fin (d + 2))) :=
    fun n idx ↦ S_cone idx ∩ {ζ | |nullConeV d ζ - (n : ℝ) / (K : ℝ) ^ 2| ≤ ((K : ℝ)⁻¹) ^ 2}
  have hdec_n : ∀ n ∈ J,
      HasLpDecoupling Finset.univ (fun idx ↦ fourierSupportedIn (W_slab n idx))
        2 (ENNReal.ofReal p) (ENNReal.ofReal ((C_step * (K : ℝ) ^ ε') ^ m)) volume :=
    fun n hn ↦ hslab K (by omega) ((n : ℝ) / (K : ℝ) ^ 2) (hvn_mem n hn) m
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hC_step_m : 0 ≤ (C_step * (K : ℝ) ^ ε') ^ m :=
    pow_nonneg (mul_nonneg hC_step.le (Real.rpow_nonneg hKpos.le ε')) m
  have hmain := hasLpDecoupling_of_ae_sum_decomp (Finset.univ : Finset (Fin d → Fin (K ^ m))) J
    (S := S_cone) (W := W_slab) (by linarith : 1 ≤ p) hC_step_m hC_mult.le hdec_n
    fun g hgLp hgS ↦ by
      let h : ℤ → (Fin d → Fin (K ^ m)) → EuclideanSpace ℝ (Fin (d + 2)) → ℂ :=
        fun n idx ↦ schwartzConvMult (slabMult d hd A hA K hK n) (g idx)
      refine ⟨h, fun idx _ ↦ ?_, fun n _ idx _ ↦ ?_, fun n _ idx _ ↦ ?_, fun n _ idx _ ↦ ?_⟩
      · refine ae_eq_sum_schwartzConvMult_of_sum_eq_one J
          (fun n ↦ slabMult d hd A hA K hK n) (isBounded_nullConeSectorNbhd d _ _ _ _)
          (hgS idx (Finset.mem_univ idx)) fun ζ hζ ↦ ?_
        rw [mem_nullConeSectorNbhd_iff] at hζ
        rcases hζ with ⟨⟨hv_lo, hv_hi⟩, hslope, hvert⟩
        have hv_pos : 0 < nullConeV d ζ := by linarith
        have hKm_ge : (100 : ℝ) ≤ ((K ^ m : ℕ) : ℝ) := by
          rw [Nat.cast_pow]
          exact hK100.trans (le_self_pow₀ (by linarith) (by omega))
        have hu_le : ∀ i : Fin d, |nullConeU d ζ i| ≤ 8 := fun i ↦ by
          have hs_le : |coneGridCenter d (K ^ m) idx i| ≤ 1 :=
            abs_coneGridCenter_le_one (Nat.one_le_pow m K (by omega)) idx i
          have h3 : 3 / ((K ^ m : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have htri := abs_add_le (nullConeU d ζ i / nullConeV d ζ -
            coneGridCenter d (K ^ m) idx i) (coneGridCenter d (K ^ m) idx i)
          simp only [sub_add_cancel] at htri
          have h1 : |nullConeU d ζ i| = |nullConeU d ζ i / nullConeV d ζ| * nullConeV d ζ := by
            rw [abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']
          nlinarith [hslope i]
        have hu_sq : ‖nullConeU d ζ‖ ^ 2 ≤ (d : ℝ) * 64 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact (Finset.sum_le_sum (g := fun _ : Fin d ↦ (8 : ℝ) ^ 2) fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, ← sq_abs (nullConeU d ζ i)]
            exact sq_le_sq' (by linarith [abs_nonneg (nullConeU d ζ i)]) (hu_le i)).trans_eq
            (by simp; norm_num)
        have hw_le : |nullConeW d ζ| ≤ 128 * (d : ℝ) + A := by
          have htri := abs_add_le (nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ))
            (‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ))
          simp only [sub_add_cancel] at htri
          have hinv1 : ((((K ^ m : ℕ) : ℝ)⁻¹) ^ 2) ≤ 1 := by
            have : (((K ^ m : ℕ) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            nlinarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ ((K ^ m : ℕ) : ℝ))]
          have hterm2 : |‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)| ≤ 128 * (d : ℝ) := by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)),
              div_le_iff₀ (by linarith)]
            nlinarith
          nlinarith [hvert]
        have hu_one : ∀ i : Fin d, (std1DBump (nullConeU d ζ i / 32) : ℝ) = 1 := fun i ↦
          std1DBump_eq_one_of_abs_le
            (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith [hu_le i])
        have hw_one : (std1DBump (nullConeW d ζ / (2 * (128 * (d : ℝ) + A))) : ℝ) = 1 :=
          std1DBump_eq_one_of_abs_le (by
            have hR : 0 < 2 * (128 * (d : ℝ) + A) := by
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith
            rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
            linarith)
        have hterm_eq : ∀ n ∈ J, slabMult d hd A hA K hK n ζ =
            ((smoothUnitPart1D ((K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ)) : ℝ) : ℂ) :=
          fun n _ ↦ by
            rw [slabMult_apply, hw_one]
            simp only [hu_one, Complex.ofReal_one, Finset.prod_const_one, one_mul, mul_one]
        rw [Finset.sum_congr rfl hterm_eq, ← Complex.ofReal_sum]
        have hpart : ∑ n ∈ J, smoothUnitPart1D ((K : ℝ) ^ 2 * nullConeV d ζ - (n : ℝ)) = 1 := by
          refine smoothUnitPart1D_sum_eq_one ((K : ℝ) ^ 2 * nullConeV d ζ) J fun n hn ↦ ?_
          rw [abs_le] at hn
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · have h1r : 4 * (((K : ℤ) ^ 2 / 4 : ℤ) : ℝ) ≤ (K : ℝ) ^ 2 := by
              have h1z : 4 * ((K : ℤ) ^ 2 / 4) ≤ (K : ℤ) ^ 2 := by omega
              exact_mod_cast h1z
            have hint : n_lo < n + 1 := by
              exact_mod_cast (by dsimp [n_lo]; push_cast; nlinarith :
                ((n_lo : ℤ) : ℝ) < (n : ℝ) + 1)
            omega
          · have hint : n < n_hi + 1 := by
              exact_mod_cast (by dsimp [n_hi]; push_cast; nlinarith :
                (n : ℝ) < ((n_hi : ℤ) : ℝ) + 1)
            omega
        rw [hpart, Complex.ofReal_one]
      · exact memLp_of_fourierSupportedIn_bounded
          ((isBounded_nullConeSectorNbhd d _ _ _ _).subset Set.inter_subset_left)
          (schwartzConvMult_mem_fourierSupportedIn (slabMult d hd A hA K hK n)
            (hgS idx (Finset.mem_univ idx))) hp_ge1
      · have hsub : S_cone idx ∩
            tsupport (slabMult d hd A hA K hK n : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ⊆
              W_slab n idx :=
          fun ζ hζ ↦ ⟨hζ.1, tsupport_slabMult_subset_slab d hd A hA K hK n hζ.2⟩
        exact fourierSupportedIn_mono hsub
          (schwartzConvMult_mem_fourierSupportedIn (slabMult d hd A hA K hK n)
            (hgS idx (Finset.mem_univ idx)))
      · have h1 := eLpNorm_schwartzConvMult_le (slabMult d hd A hA K hK n)
          (hgLp idx (Finset.mem_univ idx)).aestronglyMeasurable hp_ge1
        have hker :
            ∫ z, ‖(𝓕⁻ (slabMult d hd A hA K hK n) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) z‖ =
              ∫ z, ‖(𝓕⁻ (slabMotherMult d) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) z‖ :=
          integral_norm_fourierInv_schwartzAffine (slabScaleCLE d hd A hA K hK) _
            (slabMotherMult d)
        rw [hker] at h1
        exact h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  refine hmain.mono_const (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (C_step * (K : ℝ) ^ ε') ^ m = C_step ^ m * (K : ℝ) ^ ((m : ℝ) * ε') := by
    rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ ε') m, ← Real.rpow_mul hKpos.le,
      mul_comm ε' (m : ℝ)]
  rw [hpow, Real.rpow_add hKpos, Real.rpow_two]
  have hpos_rhs : 0 ≤ C_step ^ m * (K : ℝ) ^ ((m : ℝ) * ε') * C_mult := by positivity
  calc (J.card : ℝ) * (C_step ^ m * (K : ℝ) ^ ((m : ℝ) * ε')) * C_mult
      = (J.card : ℝ) * (C_step ^ m * (K : ℝ) ^ ((m : ℝ) * ε') * C_mult) := by ring
    _ ≤ (5 * (K : ℝ) ^ 2) * (C_step ^ m * (K : ℝ) ^ ((m : ℝ) * ε') * C_mult) :=
        mul_le_mul_of_nonneg_right hJ_card hpos_rhs
    _ = 5 * C_step ^ m * C_mult * ((K : ℝ) ^ 2 * (K : ℝ) ^ ((m : ℝ) * ε')) := by ring

end RadialSlabPartition

/-! ### Section 4: General $N \ge 1$ Null-Cone Decoupling Theorem -/

section NullConeDecoupling

private lemma card_univ_fin_fun_rpow_half (d N : ℕ) (hN : 0 < N) :
    ((Finset.univ : Finset (Fin d → Fin N)).card : ℝ≥0∞) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2)) := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.2 hN)]

/-- **Bourgain–Demeter / Pramanik–Seeger `(ℓ^2, L^p)` decoupling for the truncated null cone**:
for every `1 ≤ d`, `2 ≤ p ≤ 2(d + 2) / d`, `ε > 0`, and `A ≥ 1`, there exists `C > 0` such that
for all `N ≥ 1`, the `N^d` null-cone sectors
`nullConeSectorNbhd d (coneGridCenter d N a) (2 / N) (N⁻²) A` satisfy `(ℓ^2, L^p)` decoupling
with constant `C * N ^ (2 * ε)`. -/
theorem bourgainDemeter_nullCone_decoupling {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun a : Fin d → Fin N ↦ fourierSupportedIn
          (nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C * (N : ℝ) ^ (2 * ε))) volume := by
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by positivity
  let m : ℕ := Nat.ceil (2 / ε) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp_le : 2 / (m : ℝ) + ε' ≤ 2 * ε := by
    have hm_ge : 2 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : 2 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
    have h2m : 2 / (m : ℝ) ≤ ε := (div_le_iff₀ hm_pos).mpr (by linarith)
    dsimp [ε']; linarith
  obtain ⟨C₄, hC₄, hkadic⟩ := hasLpDecoupling_nullCone_kadic_pow hd hp₂ hpp hε' hA hm
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  refine ⟨max ((10 : ℝ) ^ (d * m)) (C₄ * Real.sqrt ((2 : ℝ) ^ (d * m))), by positivity,
    fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hsmall : N < 100 ^ m
  · have htriv : HasLpDecoupling Finset.univ
        (fun a : Fin d → Fin N ↦ fourierSupportedIn
          (nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A))
        2 (ENNReal.ofReal p) (ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2))) volume := by
      intro f _ _
      refine (eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm Finset.univ hp_ge1 one_le_two
        ENNReal.ofNat_ne_top f volume).trans_eq ?_
      rw [card_univ_fin_fun_rpow_half d N hN]
    refine htriv.mono_const (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (N : ℝ) ^ ((d : ℝ) / 2) ≤ (10 : ℝ) ^ (d * m) := by
      have hNlt : (N : ℝ) ^ d ≤ ((10 : ℝ) ^ (d * m)) ^ 2 := by
        have h100 : ((10 : ℝ) ^ (d * m)) ^ 2 = ((100 ^ m : ℕ) : ℝ) ^ d := by
          rw [Nat.cast_pow, ← pow_mul, ← pow_mul,
            show ((100 : ℕ) : ℝ) = (10 : ℝ) ^ 2 by norm_num, ← pow_mul]
          congr 1; ring
        rw [h100]
        exact pow_le_pow_left₀ hNpos.le (by exact_mod_cast hsmall.le) d
      rw [show ((d : ℝ) / 2) = (d : ℝ) * (1 / 2) by ring, Real.rpow_mul hNpos.le,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hNlt⟩
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ε) := Real.one_le_rpow hN1 (by positivity)
    nlinarith [le_max_left ((10 : ℝ) ^ (d * m)) (C₄ * Real.sqrt ((2 : ℝ) ^ (d * m))),
      show (0 : ℝ) ≤ (10 : ℝ) ^ (d * m) by positivity]
  · push Not at hsmall
    let K : ℕ := Nat.floor ((N : ℝ) ^ (1 / (m : ℝ)))
    have hK_ge100 : 100 ≤ K := Nat.le_floor (by
      have hpow := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hsmall : ((100 : ℝ) ^ m) ≤ (N : ℝ)) (by positivity : 0 ≤ 1 / (m : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
    have hKm_le : K ^ m ≤ N := by
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg K)
        (Nat.floor_le (by positivity) : (K : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ))) (Nat.cast_nonneg m)
      rw [Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h2
      exact_mod_cast h2
    have hN_lt_2Km : N < 2 ^ m * K ^ m := by
      have h3 : (N : ℝ) ^ (1 / (m : ℝ)) < 2 * (K : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega : 1 ≤ K)])
      have h4 := Real.rpow_lt_rpow (by positivity) h3 hm_pos
      rw [← Real.rpow_mul hNpos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        Real.rpow_natCast, mul_pow] at h4
      exact_mod_cast h4
    set M : ℕ := K ^ m
    have hM_pos : 0 < M := pow_pos (by omega) m
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
    let β₁ : Fin N → Fin M := fun i ↦
      ⟨((2 * i.1 + 1) * M) / (2 * N), Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right
        (by omega : 2 * i.1 + 1 < 2 * N) hM_pos)⟩
    let β : (Fin d → Fin N) → (Fin d → Fin M) := fun idx r ↦ β₁ (idx r)
    let T : (Fin d → Fin M) → Finset (Fin d → Fin N) :=
      fun j ↦ Finset.univ.filter (fun idx ↦ β idx = j)
    let S_fine : (Fin d → Fin N) → Set (EuclideanSpace ℝ (Fin (d + 2))) := fun idx ↦
      nullConeSectorNbhd d (coneGridCenter d N idx) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A
    let S_coarse : (Fin d → Fin M) → Set (EuclideanSpace ℝ (Fin (d + 2))) := fun j ↦
      nullConeSectorNbhd d (coneGridCenter d M j) (3 / (M : ℝ)) (((M : ℝ)⁻¹) ^ 2) A
    have hdisj :
        ((Finset.univ : Finset (Fin d → Fin M)) : Set (Fin d → Fin M)).PairwiseDisjoint T :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.2 fun idx h₁ h₂ ↦ hne (by
        rw [← (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2])
    have hbiU : (Finset.univ : Finset (Fin d → Fin M)).biUnion T = Finset.univ := by
      ext idx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨β idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum_mem : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin M)),
        ∀ f : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 2)) → ℂ,
        (∀ idx ∈ T j, MemLp (f idx) (ENNReal.ofReal p) volume) →
        (∀ idx ∈ T j, f idx ∈ fourierSupportedIn (S_fine idx)) →
        (∑ idx ∈ T j, f idx) ∈ fourierSupportedIn (S_coarse j) := by
      intro j _ f _ hfS
      refine sum_mem_fourierSupportedIn fun idx hidx ↦
        fourierSupportedIn_mono (fun ζ hζ ↦ ?_) (hfS idx hidx)
      have hβ : β idx = j := (Finset.mem_filter.1 hidx).2
      rw [mem_nullConeSectorNbhd_iff] at hζ ⊢
      have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKm_le
      refine ⟨hζ.1, fun r ↦ ?_, ?_⟩
      · have hβr : ((2 * (idx r).1 + 1) * M) / (2 * N) = (j r).1 :=
          congrArg Fin.val (congrFun hβ r)
        have hlo_r : 2 * ((j r).1 : ℝ) * (N : ℝ) ≤ (2 * ((idx r).1 : ℝ) + 1) * (M : ℝ) := by
          have := Nat.div_mul_le_self ((2 * (idx r).1 + 1) * M) (2 * N)
          rw [hβr] at this
          exact_mod_cast (by linarith : 2 * (j r).1 * N ≤ (2 * (idx r).1 + 1) * M)
        have hhi_r : (2 * ((idx r).1 : ℝ) + 1) * (M : ℝ) ≤ 2 * (((j r).1 : ℝ) + 1) * (N : ℝ) := by
          have := Nat.lt_mul_div_succ ((2 * (idx r).1 + 1) * M) (by omega : 0 < 2 * N)
          rw [hβr] at this
          exact_mod_cast (by linarith : (2 * (idx r).1 + 1) * M ≤ 2 * ((j r).1 + 1) * N)
        have hcenter_diff : |coneGridCenter d N idx r - coneGridCenter d M j r| ≤ 1 / (M : ℝ) := by
          rw [coneGridCenter_def, coneGridCenter_def, abs_le]
          have hNM : 0 < (N : ℝ) * (M : ℝ) := mul_pos hNpos hM_rpos
          constructor
          · have h1 : -(1 / (M : ℝ)) ≤
                (2 * ((idx r).1 : ℝ) + 1) / (N : ℝ) - (2 * ((j r).1 : ℝ) + 1) / (M : ℝ) := by
              rw [div_sub_div _ _ hNpos.ne' hM_rpos.ne', ← neg_div,
                div_le_div_iff₀ hM_rpos hNM]
              nlinarith
            linarith
          · have h1 : (2 * ((idx r).1 : ℝ) + 1) / (N : ℝ) - (2 * ((j r).1 : ℝ) + 1) / (M : ℝ) ≤
                1 / (M : ℝ) := by
              rw [div_sub_div _ _ hNpos.ne' hM_rpos.ne', div_le_div_iff₀ hNM hM_rpos]
              nlinarith
            linarith
        have htri : |nullConeU d ζ r / nullConeV d ζ - coneGridCenter d M j r| ≤
            |nullConeU d ζ r / nullConeV d ζ - coneGridCenter d N idx r| +
              |coneGridCenter d N idx r - coneGridCenter d M j r| := by
          simpa using abs_add_le (nullConeU d ζ r / nullConeV d ζ - coneGridCenter d N idx r)
            (coneGridCenter d N idx r - coneGridCenter d M j r)
        have h2NM : 2 / (N : ℝ) ≤ 2 / (M : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hM_rpos hM_le_N
        have h21M : 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
        linarith [hζ.2.1 r]
      · exact hζ.2.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hNpos hM_rpos).2 hM_le_N) 2)
          (by linarith))
    have hinner : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin M)),
        HasLpDecoupling (T j) (fun idx ↦ fourierSupportedIn (S_fine idx))
          2 (ENNReal.ofReal p) (ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (d * m)))) volume := by
      intro j _ f _ _
      have hcoord_card : ∀ q : Fin M,
          (Finset.univ.filter fun i : Fin N ↦ β₁ i = q).card ≤ 2 ^ m := fun q ↦ by
        let B₁ := Finset.univ.filter fun i : Fin N ↦ β₁ i = q
        by_cases hne : B₁.Nonempty
        · let i₀ : Fin N := B₁.min' hne
          have hβ₀ : ((2 * i₀.1 + 1) * M) / (2 * N) = q.1 :=
            congrArg Fin.val (Finset.mem_filter.mp (B₁.min'_mem hne)).2
          have hsub : B₁.image Fin.val ⊆ Finset.Ico i₀.1 (i₀.1 + 2 ^ m) := fun k hk ↦ by
            obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hk
            have hge : i₀.1 ≤ i.1 := B₁.min'_le i hiB
            have hβi : ((2 * i.1 + 1) * M) / (2 * N) = q.1 :=
              congrArg Fin.val (Finset.mem_filter.mp hiB).2
            have hlo0 : 2 * q.1 * N ≤ (2 * i₀.1 + 1) * M := by
              have := Nat.div_mul_le_self ((2 * i₀.1 + 1) * M) (2 * N)
              rw [hβ₀] at this; linarith
            have hhi1 : (2 * i.1 + 1) * M < 2 * (q.1 + 1) * N := by
              have := Nat.lt_mul_div_succ ((2 * i.1 + 1) * M) (by omega : 0 < 2 * N)
              rw [hβi] at this; linarith
            have h1 : 2 * (i.1 - i₀.1) * M < 2 * N := by
              have hadd : (2 * i₀.1 + 1) * M + 2 * (i.1 - i₀.1) * M = (2 * i.1 + 1) * M := by
                have hs : i₀.1 + (i.1 - i₀.1) = i.1 := Nat.add_sub_cancel' hge
                nlinarith
              nlinarith
            have hlt : i.1 - i₀.1 < 2 ^ m := Nat.lt_of_mul_lt_mul_right (by
              calc (i.1 - i₀.1) * (2 * M) = 2 * (i.1 - i₀.1) * M := by ring
                _ < 2 * N := h1
                _ < 2 * (2 ^ m * M) := Nat.mul_lt_mul_of_pos_left hN_lt_2Km (by norm_num)
                _ = 2 ^ m * (2 * M) := by ring)
            exact Finset.mem_Ico.mpr ⟨hge, by omega⟩
          calc B₁.card = (B₁.image Fin.val).card :=
                (Finset.card_image_of_injective B₁ Fin.val_injective).symm
            _ ≤ (Finset.Ico i₀.1 (i₀.1 + 2 ^ m)).card := Finset.card_le_card hsub
            _ = 2 ^ m := by simp
        · change B₁.card ≤ 2 ^ m
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hcard : (T j).card ≤ 2 ^ (d * m) := by
        let Bprod : Finset (Fin d → Fin N) :=
          Fintype.piFinset fun r ↦ Finset.univ.filter fun i : Fin N ↦ β₁ i = j r
        have hsub : T j ⊆ Bprod := fun idx hidx ↦ by
          rw [Fintype.mem_piFinset]
          intro r
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.1 hidx).2 r⟩
        calc (T j).card ≤ Bprod.card := Finset.card_le_card hsub
          _ = ∏ r : Fin d, (Finset.univ.filter fun i : Fin N ↦ β₁ i = j r).card :=
              Fintype.card_piFinset _
          _ ≤ ∏ _r : Fin d, 2 ^ m := Finset.prod_le_prod fun r _ ↦ hcoord_card (j r)
          _ = 2 ^ (d * m) := by simp [pow_mul']
      refine (eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (T j) hp_ge1 one_le_two
        ENNReal.ofNat_ne_top f volume).trans (mul_le_mul_left ?_ _)
      rw [show (2 : ℝ≥0∞).toReal = 2 by simp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast hcard))
    have hcomb := HasLpDecoupling.biUnion hp_ge1 two_ne_zero hdisj hsum_mem
      (hkadic K hK_ge100) hinner
    rw [hbiU] at hcomb
    refine hcomb.mono_const ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hKpow : (K : ℝ) ^ (2 + (m : ℝ) * ε') ≤ (N : ℝ) ^ (2 * ε) := by
      have h1 : (K : ℝ) ^ (2 + (m : ℝ) * ε') = ((K : ℝ) ^ m) ^ (2 / (m : ℝ) + ε') := by
        rw [← Real.rpow_natCast (K : ℝ) m, ← Real.rpow_mul hKpos.le]
        congr 1; field_simp [hm_pos.ne']
      rw [h1]
      exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKm_le)
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le)
    calc C₄ * (K : ℝ) ^ (2 + (m : ℝ) * ε') * Real.sqrt ((2 : ℝ) ^ (d * m))
        = (C₄ * Real.sqrt ((2 : ℝ) ^ (d * m))) * (K : ℝ) ^ (2 + (m : ℝ) * ε') := by ring
      _ ≤ max ((10 : ℝ) ^ (d * m)) (C₄ * Real.sqrt ((2 : ℝ) ^ (d * m))) *
            (N : ℝ) ^ (2 * ε) :=
          mul_le_mul (le_max_right _ _) hKpow (Real.rpow_nonneg hKpos.le _) (by positivity)

end NullConeDecoupling

/-! ### Section 5: Euclidean Light-Cone Decoupling via Finite Rotated Cover -/

section EuclidConeDecoupling

private lemma nullConeSectorNbhd_grid_cover (d : ℕ) {N : ℕ} (hN : 1 ≤ N) (δ A : ℝ) :
    nullConeSectorNbhd d 0 1 δ A ⊆
      ⋃ a : Fin d → Fin N,
        nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) δ A := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hcoord : ∀ x : ℝ, |x| ≤ 1 →
      ∃ k : Fin N, |x - (-1 + (2 * ((k : ℕ) : ℝ) + 1) / (N : ℝ))| ≤ 2 / (N : ℝ) := fun x hx ↦ by
    rw [abs_le] at hx
    let m : ℕ := min (Nat.floor ((N : ℝ) * (x + 1) / 2)) (N - 1)
    have hm_lt : m < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    by_cases hle : Nat.floor ((N : ℝ) * (x + 1) / 2) ≤ N - 1
    · have hm_eq : m = Nat.floor ((N : ℝ) * (x + 1) / 2) := min_eq_left hle
      have harg_nn : 0 ≤ (N : ℝ) * (x + 1) / 2 := by
        have hx1 : 0 ≤ x + 1 := by linarith
        positivity
      have hm1 : (m : ℝ) ≤ (N : ℝ) * (x + 1) / 2 := by
        rw [hm_eq]; exact Nat.floor_le harg_nn
      have hm2 : (N : ℝ) * (x + 1) / 2 < (m : ℝ) + 1 := by
        rw [hm_eq]; exact Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le]
        have h3 : 2 * (m : ℝ) ≤ (x + 1) * (N : ℝ) := by linarith
        have h4 : 2 * (m : ℝ) / (N : ℝ) ≤ x + 1 := (div_le_iff₀ hNpos).mpr h3
        have h5 : -(2 / (N : ℝ)) + (-1 + (2 * (m : ℝ) + 1) / (N : ℝ)) ≤
            -1 + 2 * (m : ℝ) / (N : ℝ) := by
          have : -(2 / (N : ℝ)) + (2 * (m : ℝ) + 1) / (N : ℝ) - 2 * (m : ℝ) / (N : ℝ) =
              -(1 / (N : ℝ)) := by ring
          linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
        linarith
      · have h3 : (x + 1) * (N : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith
        have h4 : x + 1 ≤ 2 * ((m : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hNpos).mpr h3
        have h5 : -1 + 2 * ((m : ℝ) + 1) / (N : ℝ) ≤
            -1 + (2 * (m : ℝ) + 1) / (N : ℝ) + 2 / (N : ℝ) := by
          have : -1 + (2 * (m : ℝ) + 1) / (N : ℝ) + 2 / (N : ℝ) -
              (-1 + 2 * ((m : ℝ) + 1) / (N : ℝ)) = 1 / (N : ℝ) := by ring
          linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
        linarith
    · push Not at hle
      have hm_eq : m = N - 1 := min_eq_right hle.le
      have hfl : N ≤ Nat.floor ((N : ℝ) * (x + 1) / 2) := by omega
      have harg_nn : 0 ≤ (N : ℝ) * (x + 1) / 2 := by
        have hx1 : 0 ≤ x + 1 := by linarith
        positivity
      have harg_ge : (N : ℝ) ≤ (N : ℝ) * (x + 1) / 2 :=
        (by exact_mod_cast hfl : (N : ℝ) ≤ (Nat.floor ((N : ℝ) * (x + 1) / 2) : ℝ)).trans
          (Nat.floor_le harg_nn)
      have hx1 : x = 1 := by
        have : (N : ℝ) * 2 ≤ (N : ℝ) * (x + 1) := by linarith
        have : 2 ≤ x + 1 := le_of_mul_le_mul_left this hNpos
        linarith
      have hm_real : (m : ℝ) = (N : ℝ) - 1 := by
        rw [hm_eq, Nat.cast_sub hN, Nat.cast_one]
      rw [hx1, hm_real, show 1 - (-1 + (2 * ((N : ℝ) - 1) + 1) / (N : ℝ)) = 1 / (N : ℝ) by
        field_simp [hNpos.ne']; ring, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
  intro ζ hζ
  rw [mem_nullConeSectorNbhd_iff] at hζ
  have hex : ∀ i : Fin d, ∃ k : Fin N,
      |nullConeU d ζ i / nullConeV d ζ -
        (-1 + (2 * ((k : ℕ) : ℝ) + 1) / (N : ℝ))| ≤ 2 / (N : ℝ) := fun i ↦
    hcoord _ (by simpa using hζ.2.1 i)
  choose a ha using hex
  exact Set.mem_iUnion.2 ⟨a, mem_nullConeSectorNbhd_iff.2 ⟨hζ.1,
    fun i ↦ by simpa [coneGridCenter_def] using ha i, hζ.2.2⟩⟩

private lemma hasLpDecoupling_rotated_nullCone_cover {d : ℕ} (_ : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (_ : p ≤ lightConeCriticalExp d) {ε : ℝ} (_ : 0 < ε)
    (Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))))
    (hΘ : ∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {C₀ : ℝ} (_ : 0 < C₀)
    (hnull : ∀ (N : ℕ), 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun a : Fin d → Fin N ↦ fourierSupportedIn
          (nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C₀ * (N : ℝ) ^ (2 * ε))) volume)
    {N : ℕ} (hN : 1 ≤ N) :
    HasLpDecoupling (Finset.univ : Finset (Θ × (Fin d → Fin N)))
      (fun idx ↦ fourierSupportedIn
        ((euclidToNullConeCLE d idx.1.1 (hΘ idx.1.1 idx.1.2)) ⁻¹'
          nullConeSectorNbhd d (coneGridCenter d N idx.2) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9))
      2 (ENNReal.ofReal p)
      (ENNReal.ofReal (Real.sqrt Θ.card * C₀ * (N : ℝ) ^ (2 * ε))) volume := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  let T : Θ → Finset (Θ × (Fin d → Fin N)) :=
    fun θ ↦ Finset.univ.filter (fun idx ↦ idx.1 = θ)
  have hdisj : ((Finset.univ : Finset Θ) : Set Θ).PairwiseDisjoint T :=
    fun θ₁ _ θ₂ _ hne ↦ Finset.disjoint_left.2 fun idx h₁ h₂ ↦ hne (by
      rw [← (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2])
  have hbiU : (Finset.univ : Finset Θ).biUnion T = Finset.univ := by
    ext idx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨idx.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have houter : HasLpDecoupling (Finset.univ : Finset Θ)
      (fun _ ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin (d + 2)) → ℂ)))
      2 (ENNReal.ofReal p) (ENNReal.ofReal (Real.sqrt Θ.card)) volume := by
    intro f _ _
    refine (eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm Finset.univ hp_ge1 one_le_two
      ENNReal.ofNat_ne_top f volume).trans_eq ?_
    congr 1
    rw [Finset.card_univ, Fintype.card_coe, show (2 : ℝ≥0∞).toReal = 2 by simp,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity), ← Real.sqrt_eq_rpow]
  have hinner : ∀ θ ∈ (Finset.univ : Finset Θ),
      HasLpDecoupling (T θ)
        (fun idx ↦ fourierSupportedIn
          ((euclidToNullConeCLE d idx.1.1 (hΘ idx.1.1 idx.1.2)) ⁻¹'
            nullConeSectorNbhd d (coneGridCenter d N idx.2) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9))
        2 (ENNReal.ofReal p) (ENNReal.ofReal (C₀ * (N : ℝ) ^ (2 * ε))) volume := by
    intro θ _
    refine hasLpDecoupling_of_freqCLE (euclidToNullConeCLE d θ.1 (hΘ θ.1 θ.2)) Prod.snd
      (fun idx₁ h₁ idx₂ h₂ heq ↦ Prod.ext ((Finset.mem_filter.1 h₁).2.trans
        (Finset.mem_filter.1 h₂).2.symm) heq)
      (fun _ _ ↦ Finset.mem_univ _) ?_ two_ne_zero (hnull N hN)
    intro idx hidx ξ hξ
    have hθ_eq : idx.1 = θ := (Finset.mem_filter.1 hidx).2
    rw [hθ_eq] at hξ
    exact hξ
  have hcomb := HasLpDecoupling.biUnion hp_ge1 two_ne_zero hdisj (fun _ _ _ _ _ ↦ Set.mem_univ _)
    houter hinner
  rw [hbiU] at hcomb
  refine hcomb.mono_const (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc]

/-- **Bourgain–Demeter `(ℓ^2, L^p)` decoupling for the truncated Euclidean light cone**:
for every `1 ≤ d`, `2 ≤ p ≤ 2(d + 2) / d`, and `ε > 0`, there exist `C > 0` and a finite unit-sphere
cover `Θ ⊆ S^d` (independent of `N`) such that for every `N ≥ 2`:
1. `euclidConeNbhd d (N⁻²)` is covered by the rotated null-cone sectors
   `(euclidToNullConeCLE d θ hθ)⁻¹' nullConeSectorNbhd d (coneGridCenter d N a) (2/N) (N⁻²) 9`,
2. these rotated sectors satisfy `(ℓ^2, L^p)` decoupling with constant `C * N ^ (2 * ε)`. -/
theorem bourgainDemeter_euclidCone_decoupling {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))))
      (hΘ : ∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
        euclidConeNbhd d (((N : ℝ)⁻¹) ^ 2) ⊆
          ⋃ (θ : Θ) (a : Fin d → Fin N),
            (euclidToNullConeCLE d θ.1 (hΘ θ.1 θ.2)) ⁻¹'
              nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9 ∧
        HasLpDecoupling (Finset.univ : Finset (Θ × (Fin d → Fin N)))
          (fun idx ↦ fourierSupportedIn
            ((euclidToNullConeCLE d idx.1.1 (hΘ idx.1.1 idx.1.2)) ⁻¹'
              nullConeSectorNbhd d (coneGridCenter d N idx.2) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9))
          2 (ENNReal.ofReal p) (ENNReal.ofReal (C * (N : ℝ) ^ (2 * ε))) volume := by
  obtain ⟨C₀, hC₀, hnull⟩ :=
    bourgainDemeter_nullCone_decoupling hd hp₂ hpp hε (by norm_num : (1 : ℝ) ≤ 9)
  obtain ⟨Θ, hΘ_sph, hΘ_cov⟩ := exists_finset_sphere_cover d (by norm_num : (0 : ℝ) < 1 / 4)
  have hΘ_ne : Θ.Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      simp [e₀]
    obtain ⟨θ, hθ, _⟩ := Set.mem_iUnion₂.1 (hΘ_cov he₀)
    exact ⟨θ, hθ⟩
  have hΘ_card_pos : (0 : ℝ) < Θ.card := Nat.cast_pos.2 hΘ_ne.card_pos
  refine ⟨Real.sqrt Θ.card * C₀, Θ, hΘ_sph, mul_pos (Real.sqrt_pos.2 hΘ_card_pos) hC₀,
    fun N hN ↦ ⟨?_, ?_⟩⟩
  · have hN1 : 1 ≤ N := by omega
    have hδ_nn : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
    have hδ_le : ((N : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hN2
      nlinarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ (N : ℝ))]
    intro ξ hξ
    rw [mem_euclidConeNbhd_iff] at hξ
    have hr_pos : 0 < ‖euclidSpatial d ξ‖ := by linarith [hξ.1.1]
    obtain ⟨θ, hθ, hball⟩ := Set.mem_iUnion₂.1 (hΘ_cov (show (‖euclidSpatial d ξ‖)⁻¹ •
        euclidSpatial d ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 from by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr_pos), inv_mul_cancel₀ hr_pos.ne']))
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hsec : ξ ∈ euclidConeSectorNbhd d θ (1 / 4) (((N : ℝ)⁻¹) ^ 2) :=
      mem_euclidConeSectorNbhd_iff.2 ⟨hξ.1, hball, hξ.2⟩
    have hnull_mem := euclidToNullConeCLE_mem_nullConeSectorNbhd d θ (hΘ_sph θ hθ)
      (by norm_num) le_rfl hδ_nn hδ_le hsec
    obtain ⟨a, ha⟩ :=
      Set.mem_iUnion.1 (nullConeSectorNbhd_grid_cover d hN1 (((N : ℝ)⁻¹) ^ 2) 9 hnull_mem)
    exact Set.mem_iUnion.2 ⟨⟨θ, hθ⟩, Set.mem_iUnion.2 ⟨a, ha⟩⟩
  · exact hasLpDecoupling_rotated_nullCone_cover hd hp₂ hpp hε Θ hΘ_sph hC₀ hnull (by omega)

/-- Per-scale Euclidean light-cone decoupling directly using the finite rotated cover from
`euclidConeNbhd_subset_iUnion_rotated_nullConeSectorNbhd`. -/
theorem bourgainDemeter_euclidCone_decoupling_at_scale {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {p : ℝ} (hp₂ : 2 ≤ p) (hpp : p ≤ lightConeCriticalExp d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (Θ : Finset (EuclideanSpace ℝ (Fin (d + 1))))
      (hΘ : ∀ θ ∈ Θ, θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      0 < C ∧
        euclidConeNbhd d (((N : ℝ)⁻¹) ^ 2) ⊆
          ⋃ (θ : Θ) (a : Fin d → Fin N),
            (euclidToNullConeCLE d θ.1 (hΘ θ.1 θ.2)) ⁻¹'
              nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9 ∧
        HasLpDecoupling (Finset.univ : Finset (Θ × (Fin d → Fin N)))
          (fun idx ↦ fourierSupportedIn
            ((euclidToNullConeCLE d idx.1.1 (hΘ idx.1.1 idx.1.2)) ⁻¹'
              nullConeSectorNbhd d (coneGridCenter d N idx.2) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) 9))
          2 (ENNReal.ofReal p) (ENNReal.ofReal (C * (N : ℝ) ^ (2 * ε))) volume := by
  have hN1 : 1 ≤ N := by omega
  have hδ_nn : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
  have hδ_le : ((N : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hN2
    nlinarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ (N : ℝ))]
  obtain ⟨C₀, hC₀, hnull⟩ :=
    bourgainDemeter_nullCone_decoupling hd hp₂ hpp hε (by norm_num : (1 : ℝ) ≤ 9)
  obtain ⟨Θ, hΘ, hcov⟩ := euclidConeNbhd_subset_iUnion_rotated_nullConeSectorNbhd d hδ_nn hδ_le
  have hΘ_ne : Θ.Nonempty := by
    let ξ₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
      euclidVec d (EuclideanSpace.single (Fin.last d) 1) 1
    have hξ₀ : ξ₀ ∈ euclidConeNbhd d (((N : ℝ)⁻¹) ^ 2) := by
      rw [mem_euclidConeNbhd_iff, euclidSpatial_euclidVec, euclidTime_euclidVec]
      have hnorm : ‖EuclideanSpace.single (Fin.last d) (1 : ℝ)‖ = 1 := by simp
      rw [hnorm]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      simp
    obtain ⟨θ, _⟩ := Set.mem_iUnion.1 (hcov hξ₀)
    exact ⟨θ.1, θ.2⟩
  refine ⟨Real.sqrt Θ.card * C₀, Θ, hΘ,
    mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hΘ_ne.card_pos)) hC₀, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨θ, hθ⟩ := Set.mem_iUnion.1 (hcov hξ)
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (nullConeSectorNbhd_grid_cover d hN1 (((N : ℝ)⁻¹) ^ 2) 9 hθ)
    exact Set.mem_iUnion.2 ⟨θ, Set.mem_iUnion.2 ⟨a, ha⟩⟩
  · exact hasLpDecoupling_rotated_nullCone_cover hd hp₂ hpp hε Θ hΘ hC₀ hnull hN1

end EuclidConeDecoupling

/-! ### Section 6: Non-Vacuity Witness -/

section NonVacuity

private lemma exists_nonzero_mem_fourierSupportedIn_nullConeSectorNbhd (d : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {p A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (a : Fin d → Fin N) :
    ∃ f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ,
      MemLp f (ENNReal.ofReal p) volume ∧
      f ∈ fourierSupportedIn
        (nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A) ∧
      eLpNorm f (ENNReal.ofReal p) volume ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (coneGridCenter d N a)
  let ζ₀ : EuclideanSpace ℝ (Fin (d + 2)) := nullConeVec d u₀ 1 (‖u₀‖ ^ 2 / 2)
  have _hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hcontV : Continuous (nullConeV d) := continuous_nullConeV d
  have hcontS : ∀ i : Fin d, ContinuousAt (fun ζ ↦ |nullConeU d ζ i / nullConeV d ζ -
      coneGridCenter d N a i|) ζ₀ := fun i ↦
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (continuous_nullConeU d)).continuousAt).div
      (hcontV.continuousAt) (by simp [ζ₀])).sub continuousAt_const |>.abs
  have hcontW : ContinuousAt (fun ζ ↦ |nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 /
      (2 * nullConeV d ζ)|) ζ₀ :=
    ((continuous_nullConeW d).continuousAt.sub
      (((continuous_nullConeU d).continuousAt.norm.pow 2).div
        (continuousAt_const.mul hcontV.continuousAt) (by simp [ζ₀]))).abs
  have hnhds : ∀ᶠ ζ in 𝓝 ζ₀,
      ζ ∈ nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A := by
    have hv_nhds : ∀ᶠ ζ in 𝓝 ζ₀, nullConeV d ζ ∈ Set.Ioo (1 / 4 : ℝ) 4 :=
      (hcontV.continuousAt).eventually (isOpen_Ioo.mem_nhds (by
        rw [show nullConeV d ζ₀ = 1 from by simp [ζ₀]]; norm_num))
    have hs_nhds : ∀ᶠ ζ in 𝓝 ζ₀, ∀ i : Fin d,
        |nullConeU d ζ i / nullConeV d ζ - coneGridCenter d N a i| < 2 / (N : ℝ) :=
      Filter.eventually_all.2 fun i ↦ (hcontS i).eventually (isOpen_Iio.mem_nhds (by
        change |nullConeU d ζ₀ i / nullConeV d ζ₀ - coneGridCenter d N a i| < 2 / (N : ℝ)
        rw [show |nullConeU d ζ₀ i / nullConeV d ζ₀ - coneGridCenter d N a i| = 0 from by
          simp [ζ₀, u₀]]
        positivity))
    have hw_nhds : ∀ᶠ ζ in 𝓝 ζ₀,
        |nullConeW d ζ - ‖nullConeU d ζ‖ ^ 2 / (2 * nullConeV d ζ)| < A * ((N : ℝ)⁻¹) ^ 2 :=
      (hcontW.eventually (isOpen_Iio.mem_nhds (by
        change |nullConeW d ζ₀ - ‖nullConeU d ζ₀‖ ^ 2 / (2 * nullConeV d ζ₀)| <
          A * ((N : ℝ)⁻¹) ^ 2
        rw [show |nullConeW d ζ₀ - ‖nullConeU d ζ₀‖ ^ 2 / (2 * nullConeV d ζ₀)| = 0 from by
          simp [ζ₀]]
        positivity)))
    filter_upwards [hv_nhds, hs_nhds, hw_nhds] with ζ hv hs hw
    exact mem_nullConeSectorNbhd_iff.2 ⟨⟨hv.1.le, hv.2.le⟩, fun i ↦ (hs i).le, hw.le⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1 hnhds
  let bump : ContDiffBump ζ₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let Φ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) :=
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp bump.contDiff)
  let f : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) := 𝓕⁻ Φ
  have hf_supp : (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ∈
      fourierSupportedIn
        (nullConeSectorNbhd d (coneGridCenter d N a) (2 / (N : ℝ)) (((N : ℝ)⁻¹) ^ 2) A) := by
    refine ⟨f.integrable, fun ξ hξ ↦ ?_⟩
    rw [← SchwartzMap.fourier_coe]
    have hF : 𝓕 f = Φ := FourierTransform.fourier_fourierInv_eq Φ
    rw [hF]
    change ((bump ξ : ℝ) : ℂ) = 0
    have h0 : bump ξ = 0 := by
      by_contra hne
      have hmem : ξ ∈ Metric.ball ζ₀ r := bump.support_eq ▸ Function.mem_support.2 hne
      exact hξ (hr_sub (Metric.mem_ball.1 hmem))
    simp [h0]
  have hf_ne0 : eLpNorm (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) (ENNReal.ofReal p) volume ≠ 0 := by
    intro h0
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hzero : (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) = 0 :=
      (f.continuous.ae_eq_iff_eq volume continuous_const).1 ((eLpNorm_eq_zero_iff hp0).1 h0)
    have hF0 : 𝓕 (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ζ₀ = 0 := by
      rw [hzero]; simp [Real.fourier_eq]
    have hF1 : 𝓕 (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ζ₀ = 1 := by
      rw [← SchwartzMap.fourier_coe]
      have hF : 𝓕 f = Φ := FourierTransform.fourier_fourierInv_eq Φ
      rw [hF]
      change ((bump ζ₀ : ℝ) : ℂ) = 1
      have h1 : bump ζ₀ = 1 :=
        bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      simp [h1]
    exact one_ne_zero (hF1.symm.trans hF0)
  exact ⟨f, f.memLp (ENNReal.ofReal p) volume, hf_supp, hf_ne0⟩

example :
    ∃ (C : ℝ) (f : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3) → ℂ),
      0 < C ∧
      (∀ a, MemLp (f a) (ENNReal.ofReal (lightConeCriticalExp 1)) volume) ∧
      (∀ a, f a ∈ fourierSupportedIn
        (nullConeSectorNbhd 1 (coneGridCenter 1 2 a) (2 / (2 : ℝ)) (((2 : ℝ)⁻¹) ^ 2) 1)) ∧
      (∀ a, eLpNorm (f a) (ENNReal.ofReal (lightConeCriticalExp 1)) volume ≠ 0) ∧
      eLpNorm (∑ a : Fin 1 → Fin 2, f a) (ENNReal.ofReal (lightConeCriticalExp 1)) volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (2 * (1 / 4 : ℝ))) *
          finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal (lightConeCriticalExp 1)) f volume := by
  have h2lt := two_lt_lightConeCriticalExp (d := 1) le_rfl
  obtain ⟨C, hC, hdec⟩ := bourgainDemeter_nullCone_decoupling (d := 1) le_rfl
    (p := lightConeCriticalExp 1) h2lt.le le_rfl (ε := 1 / 4) (A := 1) (by norm_num) le_rfl
  choose f hfLp hfS hfne using fun a : Fin 1 → Fin 2 ↦
    exists_nonzero_mem_fourierSupportedIn_nullConeSectorNbhd 1 (by norm_num)
      (by linarith : 1 ≤ lightConeCriticalExp 1) le_rfl a
  exact ⟨C, f, hC, hfLp, hfS, hfne, hdec 2 (by norm_num) f (fun a _ ↦ hfLp a) (fun a _ ↦ hfS a)⟩

end NonVacuity

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore
