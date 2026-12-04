module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussTail

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Dyadic Orthogonality and Cancellation Helpers for Anisotropic Gaussian–Dyadic Operators

This module defines the anisotropic Gaussian–dyadic square function `anisoGaussDyadicSq`, its
finite-scale cutoff `anisoGaussDyadicSqFin`, and the Rademacher-signed finite-scale operator
`signedGaussDyadicOp`, and provides:
1. Measurability, `MemLp` stability, and $d = 0$ degeneracy.
2. Finite dyadic box partitions, the dyadic tower property `anisoDyadicAvg_anisoDyadicAvg_of_le`,
   and $L^2$ martingale-difference orthogonality `sum_lintegral_enorm_dyadicDiff_sq_le`.
3. Shared $L^2$ cancellation, Schur decay, self-adjointness, and martingale-telescope decomposition
   lemmas for `G_k - E_k`.
-/

namespace MeasureTheory.ContinuousPolyVar

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-! ### 1. Core Definitions -/

@[expose] public section

/-- The anisotropic Gaussian–dyadic square function on $\mathbb{R}^d$:
$S_{\mathrm{GD}}(f)(x) = \left(\sum_{k \in \mathbb{N}} \|G_k f(x) - E_k f(x)\|_e^2\right)^{1/2}$. -/
noncomputable def anisoGaussDyadicSq (d : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (∑' k : ℕ, ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Finite-scale cutoff of the anisotropic Gaussian–dyadic square function. -/
noncomputable def anisoGaussDyadicSqFin (d K : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (∑ k : Fin (K + 1), ‖anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x‖ₑ ^ (2 : ℝ)) ^
    (1 / 2 : ℝ)

/-- Rademacher-signed finite-scale Gaussian–dyadic difference operator
$T_\varepsilon^{(K)} f(x) = \sum_{k=0}^K \varepsilon_k (G_k f(x) - E_k f(x))$. -/
noncomputable def signedGaussDyadicOp (d K : ℕ) (ε : Fin (K + 1) → ℝ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ k : Fin (K + 1), (ε k : ℂ) * (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x)

theorem anisoGaussDyadicSq_def (d : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    anisoGaussDyadicSq d f x =
      (∑' k : ℕ, ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := rfl

theorem anisoGaussDyadicSqFin_def (d K : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    anisoGaussDyadicSqFin d K f x =
      (∑ k : Fin (K + 1), ‖anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) := rfl

theorem signedGaussDyadicOp_def (d K : ℕ) (ε : Fin (K + 1) → ℝ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    signedGaussDyadicOp d K ε f x =
      ∑ k : Fin (K + 1), (ε k : ℂ) * (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) := rfl

@[simp]
theorem anisoGaussDyadicSq_zero (d : ℕ) (x : Fin d → ℝ) :
    anisoGaussDyadicSq d 0 x = 0 := by
  simp [anisoGaussDyadicSq_def, anisoDyadicAvg_def]

@[simp]
theorem anisoGaussDyadicSqFin_zero (d K : ℕ) (x : Fin d → ℝ) :
    anisoGaussDyadicSqFin d K 0 x = 0 := by
  simp [anisoGaussDyadicSqFin_def, anisoDyadicAvg_def]

@[simp]
theorem signedGaussDyadicOp_zero (d K : ℕ) (ε : Fin (K + 1) → ℝ) (x : Fin d → ℝ) :
    signedGaussDyadicOp d K ε 0 x = 0 := by
  simp [signedGaussDyadicOp_def, anisoDyadicAvg_def]

end

/-! ### 2. Measurability, $L^p$ Helpers, Dyadic Tower, and Orthogonality -/

section DyadicTower

public theorem measurable_anisoGaussDyadicSq (d : ℕ) {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (anisoGaussDyadicSq d f) := by
  refine Measurable.pow_const ?_ _
  exact Measurable.tsum fun k ↦
    ((measurable_anisoGaussAvg d k hf).sub (measurable_anisoDyadicAvg d k f)).eNorm.pow_const _

public theorem measurable_anisoGaussDyadicSqFin (d K : ℕ) {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) : Measurable (anisoGaussDyadicSqFin d K f) := by
  refine Measurable.pow_const ?_ _
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_anisoGaussAvg d k.1 hf).sub (measurable_anisoDyadicAvg d k.1 f)).eNorm.pow_const _

public theorem measurable_signedGaussDyadicOp (d K : ℕ) (ε : Fin (K + 1) → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (signedGaussDyadicOp d K ε f) :=
  Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul
      ((measurable_anisoGaussAvg d k.1 hf).sub (measurable_anisoDyadicAvg d k.1 f))

/-- On `Fin 0 → ℝ`, both `anisoGaussAvg` and `anisoDyadicAvg` are the identity operator. -/
public theorem anisoGaussAvg_sub_anisoDyadicAvg_zero_dim (k : ℕ) (f : (Fin 0 → ℝ) → ℂ)
    (x : Fin 0 → ℝ) : anisoGaussAvg 0 k f x - anisoDyadicAvg 0 k f x = 0 := by
  have huniq : ∀ y : Fin 0 → ℝ, y = x := fun y ↦ Subsingleton.elim y x
  have hbox : anisoBox 0 k (anisoBoxIndex 0 k x) = Set.univ := by
    ext y; simp [mem_anisoBox_iff, huniq y]
  have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    rw [← hbox, volume_anisoBox, anisoDim_def]; simp
  have hG : anisoGaussAvg 0 k f x = f x := by
    rw [anisoGaussAvg_def]
    have hK : ∀ y : Fin 0 → ℝ, anisoGaussKernel 0 k y = 1 := fun y ↦ by
      rw [anisoGaussKernel_eq_anisoGaussKernelZ, anisoGaussKernelZ_def]; simp
    simp_rw [hK, Complex.ofReal_one, one_mul, huniq]
    rw [integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
  have hE : anisoDyadicAvg 0 k f x = f x := by
    rw [anisoDyadicAvg_def, hbox, setAverage_eq, Measure.real_def, hvol, ENNReal.toReal_one,
      inv_one, one_smul, Measure.restrict_univ]
    have : (fun y : Fin 0 → ℝ ↦ f y) = fun _ ↦ f x := funext fun y ↦ congrArg f (huniq y)
    rw [this, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
  rw [hG, hE, sub_self]

/-- `anisoDyadicAvg d k f` lies in `MemLp · p` whenever `f` does (`1 ≤ p`). -/
public theorem memLp_anisoDyadicAvg (d k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hfLp : MemLp f p volume) :
    MemLp (anisoDyadicAvg d k f) p volume :=
  (eLpNorm_anisoDyadicAvg_le d k hp hf).trans_lt hfLp

/-- `anisoGaussAvg d k f` lies in `MemLp · p` whenever `f` does (`1 ≤ p < ∞`). -/
public theorem memLp_anisoGaussAvg (d k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hfLp : MemLp f p volume) :
    MemLp (anisoGaussAvg d k f) p volume := by
  have heq : anisoGaussAvg d k f = anisoGaussAvgZ d (k : ℤ) f :=
    funext (anisoGaussAvg_eq_anisoGaussAvgZ d k f)
  rw [heq]
  exact (eLpNorm_anisoGaussAvgZ_le d (k : ℤ) hp hpt hf).trans_lt hfLp

/-- `G_k f - E_k f` lies in `MemLp · p` whenever `f` does (`1 ≤ p < ∞`). -/
public theorem memLp_gaussSubDyadic (d k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hfLp : MemLp f p volume) :
    MemLp (fun x ↦ anisoGaussAvg d k f x - anisoDyadicAvg d k f x) p volume :=
  (memLp_anisoGaussAvg d k hp hpt hf hfLp).sub (memLp_anisoDyadicAvg d k hp hf hfLp)

/-- Finiteness of the squared $L^2$ Lebesgue integral for `MemLp · 2`. -/
public theorem lintegral_enorm_sq_ne_top {d : ℕ} {u : (Fin d → ℝ) → ℂ} (hu : MemLp u 2 volume) :
    ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
  have hlt : eLpNorm' u 2 volume < ⊤ := by
    have h := hu
    rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hu.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
    exact h
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne).ne

/-- Real $L^2$ norm identity `(eLpNorm u 2).toReal = √(∫⁻ ‖u‖ₑ²).toReal`. -/
public theorem eLpNorm_two_toReal_eq_sqrt {d : ℕ} {u : (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    (eLpNorm u 2 volume).toReal = Real.sqrt (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hu, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]

/-- Integrability of `‖u‖²` for `u ∈ L²`. -/
public theorem integrable_sq_of_memLp_two {d : ℕ} {u : (Fin d → ℝ) → ℂ} (hu : MemLp u 2 volume) :
    Integrable (fun x : Fin d → ℝ ↦ ‖u x‖ ^ 2) volume := by
  refine ⟨hu.aestronglyMeasurable.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∀ x, ‖‖u x‖ ^ 2‖ₑ = ‖u x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [heq]
  exact (lintegral_enorm_sq_ne_top hu).lt_top

/-- Squared $L^2$ contraction for `anisoDyadicAvg d k`. -/
public theorem lintegral_enorm_anisoDyadicAvg_sq_le (d k : ℕ) {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) :
    ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  have h := eLpNorm_anisoDyadicAvg_le d k one_le_two hf
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (measurable_anisoDyadicAvg d k f).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat] at h
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- On an `m`-box, `anisoDyadicAvg d m f` is constant. -/
public theorem anisoDyadicAvg_const_on_box (d m : ℕ) (f : (Fin d → ℝ) → ℂ)
    (n : Fin d → ℤ) {x y : Fin d → ℝ} (hx : x ∈ anisoBox d m n) (hy : y ∈ anisoBox d m n) :
    anisoDyadicAvg d m f x = anisoDyadicAvg d m f y := by
  rw [anisoDyadicAvg_def, anisoDyadicAvg_def, mem_anisoBox_iff.mp hx, mem_anisoBox_iff.mp hy]

/-- `anisoDyadicAvg d k` fixes any function that is constant on every `m`-box when `k ≤ m`. -/
public theorem anisoDyadicAvg_eq_self_of_box_const {d k m : ℕ} (hkm : k ≤ m)
    {h : (Fin d → ℝ) → ℂ}
    (hconst : ∀ n : Fin d → ℤ, ∀ x ∈ anisoBox d m n, ∀ y ∈ anisoBox d m n, h x = h y)
    (x : Fin d → ℝ) : anisoDyadicAvg d k h x = h x := by
  have hsub : anisoBox d k (anisoBoxIndex d k x) ⊆ anisoBox d m (anisoBoxIndex d m x) :=
    anisoBox_subset_of_le hkm (mem_anisoBox_self d k x) (mem_anisoBox_self d m x)
  rw [anisoDyadicAvg_def, setAverage_eq]
  have heq : ∫ y in anisoBox d k (anisoBoxIndex d k x), h y =
      ∫ _y in anisoBox d k (anisoBoxIndex d k x), h x :=
    setIntegral_congr_fun (measurableSet_anisoBox d k _) fun y hy ↦
      hconst _ y (hsub hy) x (mem_anisoBox_self d m x)
  rw [heq, setIntegral_const, smul_smul, inv_mul_cancel₀, one_smul]
  exact ENNReal.toReal_ne_zero.mpr
    ⟨(volume_anisoBox_pos d k _).ne', volume_anisoBox_ne_top d k _⟩

/-- Every `k₂`-box is a finite disjoint union of `k₁`-boxes when `k₁ ≤ k₂`. -/
public theorem exists_finset_anisoBox_eq_biUnion {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : Fin d → ℤ) :
    ∃ S : Finset (Fin d → ℤ), anisoBox d k₂ m = ⋃ n ∈ S, anisoBox d k₁ n := by
  classical
  let coords : ∀ j : Fin d, Finset ℤ := fun j ↦
    Finset.Ico (m j * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)))
      ((m j + 1) * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)))
  refine ⟨Fintype.piFinset coords, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Fintype.mem_piFinset, coords, Finset.mem_Ico]
  have hsc : ∀ j : Fin d,
      anisoScale j k₂ = anisoScale j k₁ * (2 : ℝ) ^ ((j.1 + 1) * (k₂ - k₁)) := fun j ↦ by
    simp only [anisoScale_def]
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le hk]
  constructor
  · intro hx
    refine ⟨anisoBoxIndex d k₁ x, fun j ↦ ?_, mem_anisoBox_self d k₁ x⟩
    have hxj := (anisoBox_def d k₂ m ▸ hx) j (Set.mem_univ j)
    have hxk := (anisoBox_def d k₁ (anisoBoxIndex d k₁ x) ▸ mem_anisoBox_self d k₁ x)
      j (Set.mem_univ j)
    simp only [Set.mem_Ico] at hxj hxk
    rw [hsc j] at hxj
    have hpos := anisoScale_pos j k₁
    constructor
    · have h1 : ((m j * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)) : ℤ) : ℝ) <
          ((anisoBoxIndex d k₁ x j : ℝ) + 1) := by
        push_cast; nlinarith [hxj.1, hxk.2]
      have h2 : (m j * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)) : ℤ) < anisoBoxIndex d k₁ x j + 1 := by
        exact_mod_cast h1
      omega
    · have h1 : (anisoBoxIndex d k₁ x j : ℝ) <
          (((m j + 1) * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)) : ℤ) : ℝ) := by
        push_cast; nlinarith [hxj.2, hxk.1]
      exact_mod_cast h1
  · rintro ⟨n, hn, hxn⟩
    rw [anisoBox_def]
    intro j _
    have hxj := (anisoBox_def d k₁ n ▸ hxn) j (Set.mem_univ j)
    simp only [Set.mem_Ico] at hxj ⊢
    have hpos := anisoScale_pos j k₁
    have h1 : (m j : ℝ) * (2 : ℝ) ^ ((j.1 + 1) * (k₂ - k₁)) ≤ (n j : ℝ) := by
      have := (hn j).1; exact_mod_cast this
    have h2 : ((n j : ℝ) + 1) ≤ ((m j : ℝ) + 1) * (2 : ℝ) ^ ((j.1 + 1) * (k₂ - k₁)) := by
      have hlt : n j + 1 ≤ (m j + 1) * (2 : ℤ) ^ ((j.1 + 1) * (k₂ - k₁)) := by
        have := (hn j).2; omega
      exact_mod_cast hlt
    rw [hsc j]
    constructor <;> nlinarith

/-- Integral of `anisoDyadicAvg d k₁ f` over a `k₂`-box equals that of `f` when `k₁ ≤ k₂`. -/
public theorem setIntegral_anisoDyadicAvg_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {f : (Fin d → ℝ) → ℂ} (hfloc : ∀ n : Fin d → ℤ, IntegrableOn f (anisoBox d k₁ n) volume)
    (m : Fin d → ℤ) :
    ∫ x in anisoBox d k₂ m, anisoDyadicAvg d k₁ f x = ∫ x in anisoBox d k₂ m, f x := by
  obtain ⟨S, hS⟩ := exists_finset_anisoBox_eq_biUnion hk m
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℤ)) (fun n ↦ anisoBox d k₁ n) :=
    fun n₁ _ n₂ _ hne ↦ pairwiseDisjoint_anisoBox d k₁ hne
  have hE_int : ∀ n ∈ S, IntegrableOn (anisoDyadicAvg d k₁ f) (anisoBox d k₁ n) volume := by
    intro n _
    refine IntegrableOn.congr_fun
      (integrableOn_const (C := ⨍ y in anisoBox d k₁ n, f y) (hs := volume_anisoBox_ne_top d k₁ n))
      (fun x hx ↦ by rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx])
      (measurableSet_anisoBox d k₁ n)
  rw [hS, integral_biUnion_finset S (fun n _ ↦ measurableSet_anisoBox d k₁ n) hdisj hE_int,
    integral_biUnion_finset S (fun n _ ↦ measurableSet_anisoBox d k₁ n) hdisj (fun n _ ↦ hfloc n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have heq : ∫ x in anisoBox d k₁ n, anisoDyadicAvg d k₁ f x =
      ∫ _x in anisoBox d k₁ n, (⨍ y in anisoBox d k₁ n, f y) :=
    setIntegral_congr_fun (measurableSet_anisoBox d k₁ n) fun x hx ↦ by
      rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx]
  rw [heq, setIntegral_const, setAverage_eq, smul_smul, mul_inv_cancel₀, one_smul]
  exact ENNReal.toReal_ne_zero.mpr
    ⟨(volume_anisoBox_pos d k₁ n).ne', volume_anisoBox_ne_top d k₁ n⟩

/-- Tower property `E_{k₂} (E_{k₁} f) = E_{k₂} f` for `k₁ ≤ k₂`. -/
public theorem anisoDyadicAvg_anisoDyadicAvg_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {f : (Fin d → ℝ) → ℂ} (hfloc : ∀ n : Fin d → ℤ, IntegrableOn f (anisoBox d k₁ n) volume)
    (x : Fin d → ℝ) :
    anisoDyadicAvg d k₂ (anisoDyadicAvg d k₁ f) x = anisoDyadicAvg d k₂ f x := by
  rw [anisoDyadicAvg_def, anisoDyadicAvg_def, setAverage_eq, setAverage_eq,
    setIntegral_anisoDyadicAvg_of_le hk hfloc]

/-- Martingale difference $\Delta_m f = E_m f - E_{m+1} f$ has integral $0$ on every $(m+1)$-box. -/
public theorem setIntegral_dyadicDiff_eq_zero {d m : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hfloc : ∀ n : Fin d → ℤ, IntegrableOn f (anisoBox d m n) volume)
    (hfloc1 : ∀ n : Fin d → ℤ, IntegrableOn f (anisoBox d (m + 1) n) volume)
    (n : Fin d → ℤ) :
    ∫ x in anisoBox d (m + 1) n, (anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x) = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_anisoBox_eq_biUnion (Nat.le_succ m) n
  have hE0 : ∀ q : Fin d → ℤ, IntegrableOn (anisoDyadicAvg d m f) (anisoBox d m q) volume :=
    fun q ↦ IntegrableOn.congr_fun
      (integrableOn_const (C := ⨍ y in anisoBox d m q, f y) (hs := volume_anisoBox_ne_top d m q))
      (fun x hx ↦ by rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx])
      (measurableSet_anisoBox d m q)
  have h1 : IntegrableOn (anisoDyadicAvg d m f) (anisoBox d (m + 1) n) volume := by
    rw [hS]
    exact integrableOn_finset_iUnion.mpr fun q _ ↦ hE0 q
  have h2 : IntegrableOn (anisoDyadicAvg d (m + 1) f) (anisoBox d (m + 1) n) volume :=
    IntegrableOn.congr_fun
      (integrableOn_const (C := ⨍ y in anisoBox d (m + 1) n, f y)
        (hs := volume_anisoBox_ne_top d (m + 1) n))
      (fun x hx ↦ by rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx])
      (measurableSet_anisoBox d (m + 1) n)
  rw [integral_sub h1 h2,
    setIntegral_anisoDyadicAvg_of_le (Nat.le_succ m) hfloc n,
    setIntegral_anisoDyadicAvg_of_le le_rfl hfloc1 n, sub_self]

/-- One-step $L^2$ Pythagoras identity:
`∫⁻ ‖E_m f‖ₑ² = ∫⁻ ‖E_{m+1} f‖ₑ² + ∫⁻ ‖E_m f - E_{m+1} f‖ₑ²`. -/
public theorem lintegral_enorm_anisoDyadicAvg_sq_eq_add_diff {d m : ℕ}
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d m f x‖ₑ ^ (2 : ℝ) =
      (∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)) +
        ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) := by
  have hfloc : ∀ n, IntegrableOn f (anisoBox d m n) volume :=
    fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hf2
  have hfloc1 : ∀ n, IntegrableOn f (anisoBox d (m + 1) n) volume :=
    fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hf2
  have hEm2 := memLp_anisoDyadicAvg d m one_le_two hf hf2
  have hEm12 := memLp_anisoDyadicAvg d (m + 1) one_le_two hf hf2
  have hbox_eq : ∀ n : Fin d → ℤ,
      ∫⁻ x in anisoBox d (m + 1) n, ‖anisoDyadicAvg d m f x‖ₑ ^ (2 : ℝ) =
        (∫⁻ x in anisoBox d (m + 1) n, ‖anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)) +
          ∫⁻ x in anisoBox d (m + 1) n,
            ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) := by
    intro n
    let c : ℂ := ⨍ y in anisoBox d (m + 1) n, f y
    let δ : (Fin d → ℝ) → ℂ := fun x ↦ anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x
    have hδ_int : IntegrableOn δ (anisoBox d (m + 1) n) volume :=
      (integrableOn_anisoBox_of_memLp n one_le_two hEm2).sub
        (integrableOn_anisoBox_of_memLp n one_le_two hEm12)
    have hδ_zero : ∫ x in anisoBox d (m + 1) n, δ x = 0 :=
      setIntegral_dyadicDiff_eq_zero hfloc hfloc1 n
    have hsq_Em : IntegrableOn (fun x ↦ ‖anisoDyadicAvg d m f x‖ ^ 2)
        (anisoBox d (m + 1) n) volume := (integrable_sq_of_memLp_two hEm2).integrableOn
    have hsq_Em1 : IntegrableOn (fun x ↦ ‖anisoDyadicAvg d (m + 1) f x‖ ^ 2)
        (anisoBox d (m + 1) n) volume := (integrable_sq_of_memLp_two hEm12).integrableOn
    have hsq_δ : IntegrableOn (fun x ↦ ‖δ x‖ ^ 2) (anisoBox d (m + 1) n) volume :=
      (integrable_sq_of_memLp_two (hEm2.sub hEm12)).integrableOn
    have hsq_sum : IntegrableOn (fun x ↦ ‖anisoDyadicAvg d (m + 1) f x‖ ^ 2 + ‖δ x‖ ^ 2)
        (anisoBox d (m + 1) n) volume := hsq_Em1.add hsq_δ
    have hcross_int : IntegrableOn (fun x ↦ 2 * (starRingEnd ℂ c * δ x).re)
        (anisoBox d (m + 1) n) volume :=
      ((hδ_int.const_mul (starRingEnd ℂ c)).re).const_mul 2
    have hcross_zero : ∫ x in anisoBox d (m + 1) n, 2 * (starRingEnd ℂ c * δ x).re = 0 := by
      have hre : ∫ x in anisoBox d (m + 1) n, (starRingEnd ℂ c * δ x).re =
          (∫ x in anisoBox d (m + 1) n, starRingEnd ℂ c * δ x).re :=
        ContinuousLinearMap.integral_comp_comm Complex.reCLM (hδ_int.const_mul _)
      rw [integral_const_mul, hre, integral_const_mul, hδ_zero, mul_zero, Complex.zero_re, mul_zero]
    have hpt : ∀ x ∈ anisoBox d (m + 1) n,
        ‖anisoDyadicAvg d m f x‖ ^ 2 =
          (‖anisoDyadicAvg d (m + 1) f x‖ ^ 2 + ‖δ x‖ ^ 2) +
            2 * (starRingEnd ℂ c * δ x).re := by
      intro x hx
      have hc : anisoDyadicAvg d (m + 1) f x = c := by
        rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx]
      have hdecomp : anisoDyadicAvg d m f x = c + δ x := by dsimp [δ]; rw [hc]; ring
      rw [hdecomp, hc]
      simp only [Complex.sq_norm, Complex.normSq_add, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hreal : ∫ x in anisoBox d (m + 1) n, ‖anisoDyadicAvg d m f x‖ ^ 2 =
        (∫ x in anisoBox d (m + 1) n, ‖anisoDyadicAvg d (m + 1) f x‖ ^ 2) +
          ∫ x in anisoBox d (m + 1) n, ‖δ x‖ ^ 2 := by
      rw [setIntegral_congr_fun (measurableSet_anisoBox d (m + 1) n) hpt,
        integral_add hsq_sum hcross_int, integral_add hsq_Em1 hsq_δ, hcross_zero, add_zero]
    have hconv : ∀ (g : (Fin d → ℝ) → ℂ),
        IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (anisoBox d (m + 1) n) volume →
        ∫⁻ x in anisoBox d (m + 1) n, ‖g x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x in anisoBox d (m + 1) n, ‖g x‖ ^ 2) := by
      intro g hg
      rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun (measurableSet_anisoBox d (m + 1) n) fun x _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hconv (anisoDyadicAvg d m f) hsq_Em,
      hconv (anisoDyadicAvg d (m + 1) f) hsq_Em1, hconv δ hsq_δ, hreal,
      ENNReal.ofReal_add (setIntegral_nonneg (measurableSet_anisoBox d (m + 1) n)
        fun _ _ ↦ sq_nonneg _) (setIntegral_nonneg (measurableSet_anisoBox d (m + 1) n)
        fun _ _ ↦ sq_nonneg _)]
  have hpart : ∀ (g : (Fin d → ℝ) → ℝ≥0∞),
      ∫⁻ x : Fin d → ℝ, g x = ∑' n : Fin d → ℤ, ∫⁻ x in anisoBox d (m + 1) n, g x := by
    intro g
    rw [← lintegral_iUnion (fun n ↦ measurableSet_anisoBox d (m + 1) n)
      (pairwiseDisjoint_anisoBox d (m + 1)), iUnion_anisoBox, Measure.restrict_univ]
  rw [hpart, hpart, hpart, ← tsum_add]
  exact tsum_congr hbox_eq

/-- Telescoping $L^2$ martingale-difference bound:
`∑ m < M, ∫⁻ ‖E_m f - E_{m+1} f‖ₑ² ≤ ∫⁻ ‖f‖ₑ²`. -/
public theorem sum_lintegral_enorm_dyadicDiff_sq_le {d : ℕ} (M : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    ∑ m ∈ Finset.range M,
        ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  have htele : ∀ M : ℕ,
      ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d 0 f x‖ₑ ^ (2 : ℝ) =
        (∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d M f x‖ₑ ^ (2 : ℝ)) +
          ∑ m ∈ Finset.range M,
            ∫⁻ x : Fin d → ℝ,
              ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [ih, lintegral_enorm_anisoDyadicAvg_sq_eq_add_diff (m := M) hf hf2,
        Finset.sum_range_succ, add_assoc]
      congr 1
      exact add_comm _ _
  calc ∑ m ∈ Finset.range M,
          ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)
      ≤ (∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d M f x‖ₑ ^ (2 : ℝ)) +
          ∑ m ∈ Finset.range M,
            ∫⁻ x : Fin d → ℝ,
              ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) :=
        le_add_self
    _ = ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d 0 f x‖ₑ ^ (2 : ℝ) := (htele M).symm
    _ ≤ ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := lintegral_enorm_anisoDyadicAvg_sq_le d 0 hf

end DyadicTower

/-! ### 3. Shared $L^2$ Cancellation, Schur Decay, and Self-Adjointness Helpers -/

section SharedCancellation

/-- Unified $L^2$ decay bound for `(G_k - E_k)` acting on `Δ_m f = E_m f - E_{m+1} f`. -/
public theorem lintegral_enorm_gaussSubDyadic_dyadicDiff_sq_le {d k m : ℕ}
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    let B : ℝ := 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + 3 * Real.sqrt (d : ℝ)
    let δ : (Fin d → ℝ) → ℂ := fun x ↦ anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k δ x - anisoDyadicAvg d k δ x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((B * (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2)) ^ 2) *
        ∫⁻ x : Fin d → ℝ, ‖δ x‖ₑ ^ (2 : ℝ) := by
  intro B δ
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hfloc : ∀ n, IntegrableOn f (anisoBox d m n) volume :=
    fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hf2
  have hfloc1 : ∀ n, IntegrableOn f (anisoBox d (m + 1) n) volume :=
    fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hf2
  have hδ_meas : Measurable δ :=
    (measurable_anisoDyadicAvg d m f).sub (measurable_anisoDyadicAvg d (m + 1) f)
  have hδ2 : MemLp δ 2 volume :=
    (memLp_anisoDyadicAvg d m one_le_two hf hf2).sub
      (memLp_anisoDyadicAvg d (m + 1) one_le_two hf hf2)
  by_cases hkm : k ≤ m
  · have hconst : ∀ n : Fin d → ℤ, ∀ x ∈ anisoBox d m n, ∀ y ∈ anisoBox d m n, δ x = δ y := by
      intro n x hx y hy
      have hx1 : x ∈ anisoBox d (m + 1) (anisoBoxIndex d (m + 1) x) := mem_anisoBox_self d (m + 1) x
      have hsub : anisoBox d m n ⊆ anisoBox d (m + 1) (anisoBoxIndex d (m + 1) x) :=
        anisoBox_subset_of_le (Nat.le_succ m) hx hx1
      dsimp [δ]
      rw [anisoDyadicAvg_const_on_box d m f n hx hy,
        anisoDyadicAvg_const_on_box d (m + 1) f _ hx1 (hsub hy)]
    have hEk : ∀ x, anisoDyadicAvg d k δ x = δ x :=
      anisoDyadicAvg_eq_self_of_box_const hkm hconst
    simp_rw [hEk]
    refine (lintegral_anisoGaussAvg_sub_self_sq_le_of_box_const hkm hδ_meas hδ2 hconst).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have habs : (|(k : ℤ) - m| : ℝ) = (m - k : ℕ) := by
      have hle : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      rw [Int.cast_natCast, abs_of_nonpos (by linarith), neg_sub, Nat.cast_sub hkm]
    have hpow_eq : ((2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(m - k : ℤ)) := by
      rw [habs, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_intCast]
      congr 1; push_cast [Nat.cast_sub hkm]; ring
    rw [mul_pow, hpow_eq]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (by norm_num) _)
    have h1 : 3 * Real.sqrt (d : ℝ) ≤ B := by
      dsimp [B]; linarith [show (0 : ℝ) ≤ 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d by
        positivity]
    calc 8 * (d : ℝ) ≤ 9 * (d : ℝ) := by linarith
      _ = (3 * Real.sqrt (d : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
      _ ≤ B ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (d : ℝ)]) h1
  · have hmk : m + 1 ≤ k := by omega
    have hzero : ∀ n : Fin d → ℤ, ∫ y in anisoBox d (m + 1) n, δ y = 0 :=
      setIntegral_dyadicDiff_eq_zero hfloc hfloc1
    have hEk : ∀ x, anisoDyadicAvg d k δ x = 0 := by
      intro x
      have hsub := setIntegral_anisoDyadicAvg_of_le (d := d) (k₁ := m + 1) (k₂ := k) hmk
        (f := δ) (fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hδ2) (anisoBoxIndex d k x)
      have hzero_avg : ∀ y, anisoDyadicAvg d (m + 1) δ y = 0 := fun y ↦ by
        rw [anisoDyadicAvg_def, setAverage_eq, hzero, smul_zero]
      rw [anisoDyadicAvg_def, setAverage_eq, ← hsub]
      simp_rw [hzero_avg]; simp
    simp_rw [hEk, sub_zero]
    refine (lintegral_enorm_anisoGaussAvg_sq_le_of_box_mean_zero hmk hδ_meas hδ2 hzero).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have habs : (|(k : ℤ) - m| : ℝ) = (k - m : ℕ) := by
      have hle : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Int.cast_natCast, abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]
    have hexp : (6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
        (2 : ℝ) ^ (-(k - (m + 1) : ℤ))) ≤ B * (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) := by
      have hshift : (2 : ℝ) ^ (-(k - (m + 1) : ℤ)) = 2 * (2 : ℝ) ^ (-((k - m : ℕ) : ℤ)) := by
        rw [show -(k - (m + 1) : ℤ) = 1 + -((k - m : ℕ) : ℤ) by omega,
          zpow_add₀ (by norm_num), zpow_one]
      rw [hshift, habs]
      have hpow_le : (2 : ℝ) ^ (-((k - m : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((k - m : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (k - m)])
      have hC_le : 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d ≤ B := by
        dsimp [B]; linarith [Real.sqrt_nonneg (d : ℝ)]
      calc 6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 * (2 : ℝ) ^ (-((k - m : ℕ) : ℤ)))
          = 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-((k - m : ℕ) : ℤ)) := by
            ring
        _ ≤ B * (2 : ℝ) ^ (-((k - m : ℕ) : ℝ) / 2) :=
          mul_le_mul hC_le hpow_le (zpow_nonneg (by norm_num) _) hB_nn
    have hnn1 : 0 ≤ 6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
        (2 : ℝ) ^ (-(k - (m + 1) : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _)
    have hnn2 : 0 ≤ B * (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) :=
      mul_nonneg hB_nn (Real.rpow_nonneg (by norm_num) _)
    exact sq_le_sq' ((neg_nonpos.mpr hnn2).trans hnn1) hexp

/-- Two-sided geometric sum bound: `∑ m < M, 2^{-|k - m| * c} ≤ 2 / (1 - 2^{-c})` for `c > 0`. -/
public theorem sum_two_rpow_neg_abs_le (k M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ m ∈ Finset.range M, (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) * c) ≤ 2 / (1 - (2 : ℝ) ^ (-c)) := by
  set r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hc)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hterm : ∀ m : ℕ, (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) * c) = r ^ Int.natAbs ((k : ℤ) - m) := by
    intro m
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    have hnat : ((Int.natAbs ((k : ℤ) - m) : ℕ) : ℝ) = (|(k : ℤ) - m| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
        Int.cast_natCast, Int.cast_natCast]
    rw [hnat]; ring
  simp_rw [hterm]
  have hsplit : ∑ m ∈ Finset.range M, r ^ Int.natAbs ((k : ℤ) - m) ≤
      ∑ m ∈ (Finset.range M).filter (· ≤ k), r ^ (k - m) +
        ∑ m ∈ (Finset.range M).filter (k < ·), r ^ (m - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (· ≤ k)]
    have hfilt : (Finset.range M).filter (fun x ↦ ¬ x ≤ k) = (Finset.range M).filter (k < ·) :=
      Finset.filter_congr fun _ _ ↦ not_le
    rw [hfilt]
    refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_) (Finset.sum_le_sum fun m hm ↦ ?_)
    · have hle : m ≤ k := (Finset.mem_filter.mp hm).2
      rw [show Int.natAbs ((k : ℤ) - m) = k - m by omega]
    · have hgt : k < m := (Finset.mem_filter.mp hm).2
      rw [show Int.natAbs ((k : ℤ) - m) = m - k by omega]
  have hgeom : ∀ N : ℕ, ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := fun N ↦ by
    rw [geom_sum_eq hr1.ne, div_eq_mul_inv,
      show (r ^ N - 1) * (r - 1)⁻¹ = (1 - r ^ N) * (1 - r)⁻¹ by
        rw [← neg_sub 1 (r ^ N), ← neg_sub 1 r, inv_neg]; ring]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1r.le) (by linarith [pow_nonneg hr0 N])
  have hleft : ∑ m ∈ (Finset.range M).filter (· ≤ k), r ^ (k - m) ≤ (1 - r)⁻¹ := by
    have hinj : ∀ a ∈ (Finset.range M).filter (· ≤ k),
        ∀ b ∈ (Finset.range M).filter (· ≤ k), k - a = k - b → a = b := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    rw [← Finset.sum_image (f := fun j : ℕ ↦ r ^ j) (g := fun m : ℕ ↦ k - m) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      (fun _ _ _ ↦ pow_nonneg hr0 _)).trans (hgeom (k + 1))
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hright : ∑ m ∈ (Finset.range M).filter (k < ·), r ^ (m - k) ≤ (1 - r)⁻¹ := by
    have hinj : ∀ a ∈ (Finset.range M).filter (k < ·),
        ∀ b ∈ (Finset.range M).filter (k < ·), a - k = b - k → a = b := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    rw [← Finset.sum_image (f := fun j : ℕ ↦ r ^ j) (g := fun m : ℕ ↦ m - k) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      (fun _ _ _ ↦ pow_nonneg hr0 _)).trans (hgeom (M + 1))
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have hm' : m < M := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_range.mpr (by omega)
  have h2 : (1 - r)⁻¹ + (1 - r)⁻¹ = 2 / (1 - r) := by ring
  linarith

/-- Self-adjointness of `D_k = G_k - E_k` on $L^2(\mathbb{R}^d)$. -/
public theorem integral_gaussSubDyadic_mul {d k : ℕ} {f g : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume) :
    ∫ x : Fin d → ℝ, (anisoGaussAvg d k f x - anisoDyadicAvg d k f x) * g x =
      ∫ x : Fin d → ℝ, f x * (anisoGaussAvg d k g x - anisoDyadicAvg d k g x) := by
  have hGf2 := memLp_anisoGaussAvg d k one_le_two ENNReal.ofNat_ne_top hf hf2
  have hEf2 := memLp_anisoDyadicAvg d k one_le_two hf hf2
  have hGg2 := memLp_anisoGaussAvg d k one_le_two ENNReal.ofNat_ne_top hg hg2
  have hEg2 := memLp_anisoDyadicAvg d k one_le_two hg hg2
  have h1 : Integrable (fun x ↦ anisoGaussAvg d k f x * g x) volume :=
    memLp_one_iff_integrable.mp (hGf2.mul hg2)
  have h2 : Integrable (fun x ↦ anisoDyadicAvg d k f x * g x) volume :=
    memLp_one_iff_integrable.mp (hEf2.mul hg2)
  have h3 : Integrable (fun x ↦ f x * anisoGaussAvg d k g x) volume :=
    memLp_one_iff_integrable.mp (hf2.mul hGg2)
  have h4 : Integrable (fun x ↦ f x * anisoDyadicAvg d k g x) volume :=
    memLp_one_iff_integrable.mp (hf2.mul hEg2)
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h1 h2, integral_sub h3 h4]
  have hG : ∫ x, anisoGaussAvg d k f x * g x = ∫ x, f x * anisoGaussAvg d k g x := by
    simp_rw [anisoGaussAvg_eq_anisoGaussAvgZ]
    exact integral_anisoGaussAvgZ_mul d (k : ℤ) ENNReal.HolderConjugate.instTwoTwo hf hg hf2 hg2
  have hE : ∫ x, anisoDyadicAvg d k f x * g x = ∫ x, f x * anisoDyadicAvg d k g x :=
    integral_anisoDyadicAvg_mul d k ENNReal.HolderConjugate.instTwoTwo hf hg hf2 hg2
  rw [hG, hE]

/-- Decomposition of `(G_k - E_k) f` along the dyadic martingale telescope up to scale `M`. -/
public theorem gaussSubDyadic_decomp_ae {d k M : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      anisoGaussAvg d k f x - anisoDyadicAvg d k f x =
        (anisoGaussAvg d k (fun y ↦ f y - anisoDyadicAvg d 0 f y) x -
          anisoDyadicAvg d k (fun y ↦ f y - anisoDyadicAvg d 0 f y) x) +
        (∑ m ∈ Finset.range M,
          (anisoGaussAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x -
            anisoDyadicAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x)) +
        (anisoGaussAvg d k (anisoDyadicAvg d M f) x -
          anisoDyadicAvg d k (anisoDyadicAvg d M f) x) := by
  have hEm2 : ∀ m, MemLp (anisoDyadicAvg d m f) 2 volume :=
    fun m ↦ memLp_anisoDyadicAvg d m one_le_two hf hf2
  have hadd_D : ∀ {u v : (Fin d → ℝ) → ℂ}, Measurable u → Measurable v →
      MemLp u 2 volume → MemLp v 2 volume →
      ∀ᵐ x ∂volume,
        anisoGaussAvg d k (u + v) x - anisoDyadicAvg d k (u + v) x =
          (anisoGaussAvg d k u x - anisoDyadicAvg d k u x) +
            (anisoGaussAvg d k v x - anisoDyadicAvg d k v x) := by
    intro u v hu hv hu2 hv2
    filter_upwards [anisoGaussAvgZ_add_ae d (k : ℤ) one_le_two ENNReal.ofNat_ne_top hu hv hu2 hv2]
      with x hx
    have hE := anisoDyadicAvg_add (d := d) (k := k)
      (fun m ↦ integrableOn_anisoBox_of_memLp m one_le_two hu2)
      (fun m ↦ integrableOn_anisoBox_of_memLp m one_le_two hv2) x
    simp only [anisoGaussAvg_eq_anisoGaussAvgZ] at hx ⊢
    rw [hx, hE]; ring
  have hsum_ae : ∀ M : ℕ, ∀ᵐ x ∂volume,
      anisoGaussAvg d k (anisoDyadicAvg d 0 f) x - anisoDyadicAvg d k (anisoDyadicAvg d 0 f) x =
        (∑ m ∈ Finset.range M,
          (anisoGaussAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x -
            anisoDyadicAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x)) +
        (anisoGaussAvg d k (anisoDyadicAvg d M f) x -
          anisoDyadicAvg d k (anisoDyadicAvg d M f) x) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep := hadd_D
        (u := fun y ↦ anisoDyadicAvg d M f y - anisoDyadicAvg d (M + 1) f y)
        (v := anisoDyadicAvg d (M + 1) f)
        ((measurable_anisoDyadicAvg d M f).sub (measurable_anisoDyadicAvg d (M + 1) f))
        (measurable_anisoDyadicAvg d (M + 1) f)
        ((hEm2 M).sub (hEm2 (M + 1))) (hEm2 (M + 1))
      have heq_fn : (fun y ↦ anisoDyadicAvg d M f y - anisoDyadicAvg d (M + 1) f y) +
          anisoDyadicAvg d (M + 1) f = anisoDyadicAvg d M f := by ext y; simp
      rw [heq_fn] at hstep
      filter_upwards [ih, hstep] with x h1 h2
      rw [h1, h2, Finset.sum_range_succ]; ring
  have htop := hadd_D
    (u := fun y ↦ f y - anisoDyadicAvg d 0 f y) (v := anisoDyadicAvg d 0 f)
    (hf.sub (measurable_anisoDyadicAvg d 0 f)) (measurable_anisoDyadicAvg d 0 f)
    (hf2.sub (hEm2 0)) (hEm2 0)
  have htop_fn : (fun y ↦ f y - anisoDyadicAvg d 0 f y) + anisoDyadicAvg d 0 f = f := by
    ext y; simp
  rw [htop_fn] at htop
  filter_upwards [htop, hsum_ae M] with x h1 h2
  rw [h1, h2]; ring

/-- $L^2$ bound for `(G_k - E_k)(f - E_0 f)`. -/
public theorem lintegral_enorm_gaussSubDyadic_fine_sq_le {d k : ℕ}
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    let h : (Fin d → ℝ) → ℂ := fun y ↦ f y - anisoDyadicAvg d 0 f y
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k h x - anisoDyadicAvg d k h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k : ℤ))) ^ 2) *
        ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  intro h
  have hE02 := memLp_anisoDyadicAvg d 0 one_le_two hf hf2
  have hh_meas : Measurable h := hf.sub (measurable_anisoDyadicAvg d 0 f)
  have hh2 : MemLp h 2 volume := hf2.sub hE02
  have hfloc : ∀ n, IntegrableOn f (anisoBox d 0 n) volume :=
    fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hf2
  have hzero : ∀ n : Fin d → ℤ, ∫ y in anisoBox d 0 n, h y = 0 := by
    intro n
    have hE0_int : IntegrableOn (anisoDyadicAvg d 0 f) (anisoBox d 0 n) volume :=
      integrableOn_anisoBox_of_memLp n one_le_two hE02
    dsimp [h]
    rw [integral_sub (hfloc n) hE0_int, setIntegral_anisoDyadicAvg_of_le le_rfl hfloc n, sub_self]
  have hEk : ∀ x, anisoDyadicAvg d k h x = 0 := by
    intro x
    have hsub := setIntegral_anisoDyadicAvg_of_le (d := d) (k₁ := 0) (k₂ := k) (Nat.zero_le k)
      (f := h) (fun n ↦ integrableOn_anisoBox_of_memLp n one_le_two hh2) (anisoBoxIndex d k x)
    have h0 : ∀ y, anisoDyadicAvg d 0 h y = 0 := fun y ↦ by
      rw [anisoDyadicAvg_def, setAverage_eq, hzero, smul_zero]
    rw [anisoDyadicAvg_def, setAverage_eq, ← hsub]
    simp_rw [h0]; simp
  simp_rw [hEk, sub_zero]
  have hbase :=
    lintegral_enorm_anisoGaussAvg_sq_le_of_box_mean_zero (Nat.zero_le k) hh_meas hh2 hzero
  have hh_le : ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal 4 * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
    have hpt : ∀ x, ‖h x‖ₑ ^ (2 : ℝ) ≤
        2 * ‖f x‖ₑ ^ (2 : ℝ) + 2 * ‖anisoDyadicAvg d 0 f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      have h1 : ‖h x‖ₑ ≤ ‖f x‖ₑ + ‖anisoDyadicAvg d 0 f x‖ₑ := eNorm_sub_le
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
        ENNReal.rpow_natCast, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      set a : NNReal := ‖f x‖₊
      set b : NNReal := ‖anisoDyadicAvg d 0 f x‖₊
      have hcoe : ((a + b : NNReal) ^ 2 : NNReal) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
      simpa [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr hcoe
    have hm1 : Measurable fun x : Fin d → ℝ ↦ 2 * ‖f x‖ₑ ^ (2 : ℝ) :=
      measurable_const.mul (hf.eNorm.pow_const 2)
    calc ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, (2 * ‖f x‖ₑ ^ (2 : ℝ) + 2 * ‖anisoDyadicAvg d 0 f x‖ₑ ^ (2 : ℝ)) :=
          lintegral_mono hpt
      _ = (2 * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) + 2 * ∫⁻ x, ‖anisoDyadicAvg d 0 f x‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ (2 * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) + 2 * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_enorm_anisoDyadicAvg_sq_le d 0 hf))
      _ = ENNReal.ofReal 4 * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
          rw [← add_mul, show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num]
  refine hbase.trans ((mul_le_mul' le_rfl hh_le).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  simp only [Nat.cast_zero, sub_zero]
  ring_nf; exact le_rfl

/-- $L^2$ bound for `(G_k - E_k)(E_M f)` when `k ≤ M`. -/
public theorem lintegral_enorm_gaussSubDyadic_coarse_sq_le {d k M : ℕ} (hkM : k ≤ M)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    ∫⁻ x : Fin d → ℝ,
        ‖anisoGaussAvg d k (anisoDyadicAvg d M f) x -
          anisoDyadicAvg d k (anisoDyadicAvg d M f) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (8 * (d : ℝ) * (2 : ℝ) ^ (-(M - k : ℤ))) *
        ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  have hEM_meas : Measurable (anisoDyadicAvg d M f) := measurable_anisoDyadicAvg d M f
  have hEM2 := memLp_anisoDyadicAvg d M one_le_two hf hf2
  have hconst : ∀ n : Fin d → ℤ, ∀ x ∈ anisoBox d M n, ∀ y ∈ anisoBox d M n,
      anisoDyadicAvg d M f x = anisoDyadicAvg d M f y :=
    fun n _ hx _ hy ↦ anisoDyadicAvg_const_on_box d M f n hx hy
  have hEk : ∀ x, anisoDyadicAvg d k (anisoDyadicAvg d M f) x = anisoDyadicAvg d M f x :=
    anisoDyadicAvg_eq_self_of_box_const hkM hconst
  simp_rw [hEk]
  exact (lintegral_anisoGaussAvg_sub_self_sq_le_of_box_const hkM hEM_meas hEM2 hconst).trans
    (mul_le_mul' le_rfl (lintegral_enorm_anisoDyadicAvg_sq_le d M hf))

end SharedCancellation

end MeasureTheory.ContinuousPolyVar
